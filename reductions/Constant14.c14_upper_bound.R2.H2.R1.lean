import OMAReductions.R_Constant14_c14_upper_bound_R2
import Mathlib

/-!
# A fixed computation for every finite fragment

Use Glazer's K230 table at every fragment, and transfer its behavior to
the indexed-history sentence. The interpretation must also handle models
with nonstandard time.
-/
-- Credit: @oneski
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e0d97c12a9535acee375e6bfb1407b9826c6d029/reductions/Constant14.c14_upper_bound.R1.H2.R2.H1.R1.H2.R1.lean

-- Credit: @oneski
-- The Henkin argument, evaluation rules and elementary ZF constructions below
-- are adapted from the sibling reduction by @bigdegenenergy.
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

lemma ev_existsUnique {V : Type} (mem : V → V → Prop) {ξ : Type} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    exEv.choose mem e ε (∃¹! φ) ↔ ∃! d : V, exEv.choose mem (d :> e) ε φ := by
  unfold Semiformula.existsUnique; rw [ev_exs]
  refine exists_congr fun y => ?_; rw [ev_and, ev_subst, ev_all]
  have h1 : (fun i : Fin (n + 1) => exTv.choose (y :> e) ε
      ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) i)) = y :> e := by
    funext i; cases i using Fin.cases with
    | zero => exact tv_bvar (y :> e) ε 0
    | succ j => exact tv_bvar (y :> e) ε j.succ
  rw [h1]; refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [ev_imp, ev_subst, ev_eq_op, tv_bvar, tv_bvar]
  have h2 : (fun i : Fin (n + 1) => exTv.choose (z :> y :> e) ε
      ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) i)) = z :> e := by
    funext i; cases i using Fin.cases with
    | zero => exact tv_bvar (z :> y :> e) ε 0
    | succ j => exact tv_bvar (z :> y :> e) ε j.succ.succ
  rw [h2]; rfl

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

lemma kpair_uniq {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) {a b p₁ p₂ : V}
    (h1 : exEv.choose mem ![p₁, a, b] Empty.elim SetTheory.kpair.dfn)
    (h2 : exEv.choose mem ![p₂, a, b] Empty.elim SetTheory.kpair.dfn) : p₁ = p₂ := by
  have hExt := zf_ext hZF
  obtain ⟨s₁, d₁, hs₁, hd₁, hp₁⟩ := (kpair_eval_iff hZF p₁ a b).mp h1
  obtain ⟨s₂, d₂, hs₂, hd₂, hp₂⟩ := (kpair_eval_iff hZF p₂ a b).mp h2
  have hs : s₁ = s₂ := (hExt s₁ s₂).mpr fun w => (hs₁ w).trans (hs₂ w).symm
  have hd : d₁ = d₂ := (hExt d₁ d₂).mpr fun w => (hd₁ w).trans (hd₂ w).symm
  subst hs hd; exact (hExt p₁ p₂).mpr fun w => (hp₁ w).trans (hp₂ w).symm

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

lemma nestF2 {V : Type} (mem : V → V → Prop) {m : ℕ} (φ : SetTheorySemisentence 3)
    (e : Fin m → V) (Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)) (y : V) :
    exEv.choose mem (y :> e) Empty.elim (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) ↔
      ∀ b a : V, exEv.choose mem (a :> e) Empty.elim Ψ₀ → exEv.choose mem (b :> e) Empty.elim Ψ₁ →
        exEv.choose mem ![y, a, b] Empty.elim φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [ev_all]
  refine forall_congr' fun b => ?_
  rw [ev_all]
  refine forall_congr' fun a => ?_
  refine (ev_imp mem _ _ _ _).trans (Iff.trans (imp_congr
    ((ev_and mem _ _ _ _).trans (and_congr (ev_subst mem _ _ _ _) ((ev_and mem _ _ _ _).trans
      (and_congr (ev_subst mem _ _ _ _) Iff.rfl)))) (ev_subst mem _ _ _ _)) ?_)
  refine Iff.trans (imp_congr (and_congr (ev_congr mem _ (e₂ := a :> e) ?_ rfl)
    (and_congr (ev_congr mem _ (e₂ := b :> e) ?_ rfl) (iff_true_intro ((ev_verum mem _ _).2 trivial))))
    (ev_congr mem _ (e₂ := ![y, a, b]) ?_ rfl)) ?_
  · funext k; refine Fin.cases ?_ (fun j => ?_) k <;> exact tv_bvar _ _ _
  · funext k; refine Fin.cases ?_ (fun j => ?_) k <;> exact tv_bvar _ _ _
  · funext k; fin_cases k <;> exact tv_bvar _ _ _
  · exact ⟨fun h h1 h2 => h ⟨h1, h2, trivial⟩, fun h h1 => h h1.1 h1.2.1⟩

lemma nest2 {V : Type} (mem : V → V → Prop) {m : ℕ} (φ : SetTheorySemisentence 2)
    (e : Fin m → V) (Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)) :
    exEv.choose mem e Empty.elim (Semiformula.nestFormulae φ ![Ψ₀, Ψ₁]) ↔
      ∀ b a : V, exEv.choose mem (a :> e) Empty.elim Ψ₀ → exEv.choose mem (b :> e) Empty.elim Ψ₁ →
        exEv.choose mem ![a, b] Empty.elim φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj]
  rw [ev_all]
  refine forall_congr' fun b => ?_
  rw [ev_all]
  refine forall_congr' fun a => ?_
  refine (ev_imp mem _ _ _ _).trans (Iff.trans (imp_congr
    ((ev_and mem _ _ _ _).trans (and_congr (ev_subst mem _ _ _ _) ((ev_and mem _ _ _ _).trans
      (and_congr (ev_subst mem _ _ _ _) Iff.rfl)))) (ev_subst mem _ _ _ _)) ?_)
  refine Iff.trans (imp_congr (and_congr (ev_congr mem _ (e₂ := a :> e) ?_ rfl)
    (and_congr (ev_congr mem _ (e₂ := b :> e) ?_ rfl) (iff_true_intro ((ev_verum mem _ _).2 trivial))))
    (ev_congr mem _ (e₂ := ![a, b]) ?_ rfl)) ?_
  · funext k; refine Fin.cases ?_ (fun j => ?_) k <;> exact tv_bvar _ _ _
  · funext k; refine Fin.cases ?_ (fun j => ?_) k <;> exact tv_bvar _ _ _
  · funext k; fin_cases k <;> exact tv_bvar _ _ _
  · exact ⟨fun h h1 h2 => h ⟨h1, h2, trivial⟩, fun h h1 => h h1.1 h1.2.1⟩

lemma nestE {V : Type} (mem : V → V → Prop) {m : ℕ} (φ : SetTheorySemisentence 3)
    (e : Fin m → V) (y : V) (i j : Fin m) :
    exEv.choose mem (y :> e) Empty.elim (Semiformula.nestFormulaeFunc φ
      ![Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #i.succ],
        Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#0, #j.succ]]) ↔
      exEv.choose mem ![y, e i, e j] Empty.elim φ := by
  rw [nestF2]
  simp only [ev_eq_op, tv_bvar]
  exact ⟨fun h => h _ _ rfl rfl, fun h b a ha hb => by
    have ha' : a = e i := ha
    have hb' : b = e j := hb
    rw [ha', hb']; exact h⟩

lemma e_sem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (x y E : V) :
    exEv.choose mem ![x, y, E] Empty.elim (f“x y E. !kpair.dfn x y ∈ E” : Semisentence ℒₛₑₜ 3) ↔
      ∃ p, mem p E ∧ exEv.choose mem ![p, x, y] Empty.elim kpair.dfn := by
  rw [ev_all]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := kpair_exists hZF x y
    have h1 := (ev_imp mem _ _ _ _).1 (h p) ((nestE mem kpair.dfn ![x, y, E] p 0 1).2 hp)
    have h2 := (ev_imp mem _ _ _ _).1 ((ev_all mem _ _ _).1 h1 E) ((ev_eq_op mem _ _ _ _).2 (by
      rw [tv_bvar, tv_bvar]; rfl))
    rw [ev_mem_op, tv_bvar, tv_bvar] at h2
    exact ⟨p, h2, hp⟩
  · rintro ⟨p, hpE, hp⟩ q
    refine (ev_imp mem _ _ _ _).2 fun hq => (ev_all mem _ _ _).2 fun E' => (ev_imp mem _ _ _ _).2 fun hE => ?_
    have hq' := (nestE mem kpair.dfn ![x, y, E] q 0 1).1 hq
    rw [ev_eq_op, tv_bvar, tv_bvar] at hE
    rw [ev_mem_op, tv_bvar, tv_bvar]
    have hE' : E' = E := hE
    have hpq : q = p := kpair_uniq hZF hq' hp
    subst hE' hpq
    exact hpE

lemma sub_sem {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) (A E S C : V)
    (h : exEv.choose mem ![A, E, S, C] Empty.elim
      (f“A E S C. E ⊆ !prod.dfn A A” : Semisentence ℒₛₑₜ 4))
    (hprod : ∃ Q, ∀ z, mem z Q ↔ ∃ x, mem x A ∧ ∃ y, mem y A ∧
      exEv.choose mem ![z, x, y] Empty.elim kpair.dfn) (p x y : V) (hp : mem p E)
    (hk : exEv.choose mem ![p, x, y] Empty.elim kpair.dfn) : mem x A ∧ mem y A := by
  obtain ⟨Q, hQ⟩ := hprod
  have h1 := (nest2 mem isSubsetOf ![A, E, S, C] _ _).1 h Q E
    ((ev_eq_op mem _ _ _ _).2 (by rw [tv_bvar, tv_bvar]; rfl))
    ((nestE mem prod.dfn ![A, E, S, C] Q 0 0).2 (by
      unfold SetTheory.prod.dfn
      rw [ev_all]; intro z
      rw [ev_iff, ev_mem_op, tv_bvar, tv_bvar, ev_bexsMem]
      refine (hQ z).trans (exists_congr fun x => and_congr (by rw [tv_bvar]; rfl) ?_)
      rw [ev_bexsMem]
      refine exists_congr fun y => and_congr (by rw [tv_bvar]; rfl) ?_
      rw [ev_subst]
      refine ev_congr mem _ ?_ rfl
      funext k; fin_cases k <;> (symm; exact tv_bvar _ _ _)))
  unfold isSubsetOf at h1
  rw [ev_ballMem] at h1
  have h2 := h1 p (by rw [tv_bvar]; exact hp)
  rw [ev_mem_op, tv_bvar, tv_bvar] at h2
  obtain ⟨x', hx, y', hy, hk'⟩ := (hQ p).1 h2
  obtain ⟨rfl, rfl⟩ := kpair_inj hZF hk hk'
  exact ⟨hx, hy⟩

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
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver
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

lemma call5 {V ξ : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 5) (t0 t1 t2 t3 t4 : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose m e ε (φ ⇜ ![t0, t1, t2, t3, t4]) ↔
      exEv.choose m ![exTv.choose e ε t0, exTv.choose e ε t1, exTv.choose e ε t2, exTv.choose e ε t3, exTv.choose e ε t4] ε φ := by
  rw [ev_subst]; refine ev_congr m φ ?_ rfl
  funext i; fin_cases i <;> rfl

lemma nestF0 {V : Type} (m : V → V → Prop) {n : ℕ} (φ : SetTheorySemisentence 1)
    (e : Fin n → V) (y : V) :
    exEv.choose m (y :> e) Empty.elim (Semiformula.nestFormulaeFunc φ ![]) ↔
      exEv.choose m ![y] Empty.elim φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [ev_imp, ev_verum, true_implies, ev_subst]
  refine ev_congr m φ ?_ rfl
  funext i; fin_cases i; exact tv_bvar _ _ _

lemma nestF1 {V : Type} (m : V → V → Prop) {n : ℕ} (φ : SetTheorySemisentence 2)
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

lemma nest3 {V : Type} (m : V → V → Prop) {n : ℕ} (φ : SetTheorySemisentence 3)
    (e : Fin n → V) (P Q R : SetTheorySemisentence (n + 1)) :
    exEv.choose m e Empty.elim (Semiformula.nestFormulae φ ![P,Q,R]) ↔
      ∀ c b a : V, exEv.choose m (a :> e) Empty.elim P →
        exEv.choose m (b :> e) Empty.elim Q → exEv.choose m (c :> e) Empty.elim R →
        exEv.choose m ![a,b,c] Empty.elim φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj, Matrix.vecTail, Function.comp_apply]
  rw [ev_all]; refine forall_congr' fun c => ?_
  rw [ev_all]; refine forall_congr' fun b => ?_
  rw [ev_all]; refine forall_congr' fun a => ?_
  rw [ev_imp, ev_and, ev_and, ev_and, ev_verum, and_true, ev_subst, ev_subst, ev_subst, ev_subst]
  refine Iff.trans (imp_congr (and_congr (ev_congr m P (e₂ := a :> e) ?_ rfl)
    (and_congr (ev_congr m Q (e₂ := b :> e) ?_ rfl) (ev_congr m R (e₂ := c :> e) ?_ rfl)))
    (ev_congr m φ (e₂ := ![a,b,c]) ?_ rfl)) ?_
  · funext k; cases k using Fin.cases <;> exact tv_bvar _ _ _
  · funext k; cases k using Fin.cases <;> exact tv_bvar _ _ _
  · funext k; cases k using Fin.cases <;> exact tv_bvar _ _ _
  · funext k; fin_cases k <;> exact tv_bvar _ _ _
  · exact ⟨fun h u v w => h ⟨u,v,w⟩, fun h u => h u.1 u.2.1 u.2.2⟩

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

lemma ev_isSubsetOf {V : Type} (mem : V → V → Prop) : ∀ {n : ℕ} (e : Fin n → V) (t u : Semiterm ℒₛₑₜ Empty n),
      exEv.choose mem e Empty.elim (isSubsetOf ⇜ ![t, u]) ↔
        ∀ z, mem z (exTv.choose e Empty.elim t) → mem z (exTv.choose e Empty.elim u) := by
    intro n e t u
    rw [ev_subst]; unfold isSubsetOf; rw [ev_ballMem]
    refine forall_congr' fun z => ?_
    rw [ev_mem_op, tv_bvar, tv_bvar, tv_bvar]; rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5dfc339dcea0c21f1dbbb7929338923da412da9b/reductions/Constant14.c14_le_20.R1.H1.R1.H1.R1.lean#L1012-L1026 (via LTS Wiki)
lemma zf_power {V : Type} {mem : V → V → Prop}
    (hZF : ∀ ψ ∈ 𝗭𝗙, exEv.choose mem Fin.elim0 Empty.elim ψ) :
    ∀ x : V, ∃ y : V, ∀ z : V, mem z y ↔ ∀ u : V, mem u z → mem u x := by
  have h := hZF Axiom.power ZermeloFraenkel.axiom_of_power_set
  unfold Axiom.power at h
  rw [ev_all] at h
  intro x
  have hx := h x
  rw [ev_exs] at hx
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, fun z => ?_⟩
  rw [ev_all] at hy
  have hz := hy z
  rw [ev_iff, ev_mem_op, ev_isSubsetOf, tv_bvar, tv_bvar, tv_bvar] at hz
  exact hz

/-- The exact nonexistence sentence in the parent. -/
lemma exNo : ∃ N : SetTheorySentence, N = (
    let edgeF : SetTheorySemisentence 3 := f“x y E. !kpair.dfn x y ∈ E”

    let sliceF : SetTheorySemisentence 5 :=
      let v := value.dfn
      let W := isω
      let K := Constant14.numeral
      f“x y X f S. ∃ g ∈ X, g ∈ S ∧ !v g (!(K 0)) = x ∧
     !v g (!(K 1)) = y ∧ ∀ j ∈ !W, j ≠ !(K 0) → j ≠ !(K 1) → !v g j = !v f j”

    let closedF : SetTheorySemisentence 4 :=
      let v := value.dfn
      let W := isω
      let e := edgeF
      f“A E S C. E ⊆ !prod.dfn A A ∧ S = !function.dfn A (!W) ∧
     (∀ i ∈ !W, ∀ j ∈ !W, (∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !v f i = !v f j) ∧
     ∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !e (!v f i) (!v f j) E) ∧
     (∀ X ∈ C, ∀ Y ∈ C, ∃ Z ∈ C, ∀ f ∈ S, f ∈ Z ↔ ¬(f ∈ X ∧ f ∈ Y)) ∧
     ∀ X ∈ C, ∀ i ∈ !W, ∃ Y ∈ C, ∀ f ∈ S, f ∈ Y ↔ ∃ g ∈ X, g ∈ S ∧
     ∀ j ∈ !W, j ≠ i → !v g j = !v f j”

    let replaceF : SetTheorySemisentence 4 :=
      let e := edgeF
      let r := sliceF
      “A E S C. ∀ X ∈ C, ∀ f ∈ S,
     (∀ x ∈ A, ∃! y, y ∈ A ∧ !r x y X f S) →
     ∀ a ∈ A, ∃ b ∈ A, ∀ y ∈ A, !e y b E ↔ ∃ x, !e x a E ∧ !r x y X f S”

    let stdF : SetTheorySemisentence 2 :=
      let e := edgeF
      “A E. (∀ x ∈ A, ∀ y ∈ A, (∀ z, !e z x E ↔ !e z y E) → x = y) ∧
       (∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, ∀ t, !e t z E ↔ t = x ∨ t = y) ∧
       (∀ x ∈ A, ∃ y ∈ A, ∀ z, !e z y E ↔ ∃ t, !e t x E ∧ !e z t E) ∧
       (∀ x ∈ A, ∃ y ∈ A, ∀ z ∈ A, !e z y E ↔ ∀ t, !e t z E → !e t x E) ∧
       (∃ I ∈ A, (∃ x, !e x I E ∧ ∀ z, ¬!e z x E) ∧ ∀ x, !e x I E →
       ∀ y ∈ A, (∀ z, !e z y E ↔ z = x ∨ !e z x E) → !e y I E) ∧
       (∀ x t, !e t x E → ∃ y, !e y x E ∧ ∀ z, !e z x E → ¬!e z y E) ∧
       ∀ F ∈ A, (∀ x, !e x F E → ∃ y, !e y x E) →
       (∀ x y z, !e x F E → !e y F E → !e z x E → !e z y E → x = y) →
       ∃ c ∈ A, ∀ x, !e x F E → ∃! y, !e y c E ∧ !e y x E”

    let noF : SetTheorySentence :=
      let D := closedF
      let R := replaceF
      let Z := stdF
      “∀ A E S C, !D A E S C → !R A E S C → ¬!Z A E”
    noF) := ⟨_, rfl⟩
/-- A pair of projections, a collection of unary maps and a collection of
unary predicates. The maps carry a test index to the individual assignment
coordinates. The image law reads a binary relation on pairs. -/
lemma exLaws : ∃ Laws : ∀ {V : Type}, (V → V → Prop) → Prop,
    ∀ {V : Type} (m : V → V → Prop), Laws m ↔
      let Eval (m : V → V → Prop) {n : ℕ} (e : Fin n → V)
          (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ

      let edge (m : V → V → Prop) (E x y : V) :=
        ∃ p, m p E ∧ Eval m ![p, x, y] kpair.dfn

      let productRel (m : V → V → Prop) (W A p : V) :=
        ∃ i, m i W ∧ ∃ x, m x A ∧ Eval m ![p,i,x] kpair.dfn

      let Func (m : V → V → Prop) (W A f : V) :=
        (∀ p, m p f → productRel m W A p) ∧
          ∀ i, m i W → ∃! x, edge m f i x

      let edgeF : SetTheorySemisentence 3 := f“x y E. !kpair.dfn x y ∈ E”

      let stdF : SetTheorySemisentence 2 :=
        let e := edgeF
        “A E. (∀ x ∈ A, ∀ y ∈ A, (∀ z, !e z x E ↔ !e z y E) → x = y) ∧
         (∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, ∀ t, !e t z E ↔ t = x ∨ t = y) ∧
         (∀ x ∈ A, ∃ y ∈ A, ∀ z, !e z y E ↔ ∃ t, !e t x E ∧ !e z t E) ∧
         (∀ x ∈ A, ∃ y ∈ A, ∀ z ∈ A, !e z y E ↔ ∀ t, !e t z E → !e t x E) ∧
         (∃ I ∈ A, (∃ x, !e x I E ∧ ∀ z, ¬!e z x E) ∧ ∀ x, !e x I E →
         ∀ y ∈ A, (∀ z, !e z y E ↔ z = x ∨ !e z x E) → !e y I E) ∧
         (∀ x t, !e t x E → ∃ y, !e y x E ∧ ∀ z, !e z x E → ¬!e z y E) ∧
         ∀ F ∈ A, (∀ x, !e x F E → ∃ y, !e y x E) →
         (∀ x y z, !e x F E → !e y F E → !e z x E → !e z y E → x = y) →
         ∃ c ∈ A, ∀ x, !e x F E → ∃! y, !e y c E ∧ !e y x E”

      let atmLaw (m : V → V → Prop) (A E F B : V) :=
        ∀ u, m u F → ∀ v, m v F →
          (∃ U, m U B ∧ ∀ b, m b A → (m b U ↔ ∃ x, edge m u b x ∧ edge m v b x)) ∧
          ∃ U, m U B ∧ ∀ b, m b A → (m b U ↔ ∃ x y, edge m u b x ∧ edge m v b y ∧ edge m E x y)

      let nandLaw (m : V → V → Prop) (A B : V) :=
        ∀ U, m U B → ∀ T, m T B → ∃ D, m D B ∧ ∀ b, m b A → (m b D ↔ ¬(m b U ∧ m b T))

      let projLaw (m : V → V → Prop) (A L B : V) :=
        ∀ U, m U B → ∃ D, m D B ∧ ∀ b, m b A → (m b D ↔ ∃ c, m c A ∧ m c U ∧ edge m L c b)

      let constLaw (m : V → V → Prop) (A F : V) :=
        ∀ x, m x A → ∃ u, m u F ∧ ∀ b, m b A → ∀ y, edge m u b y ↔ y = x

      let compLaw (m : V → V → Prop) (A L F : V) :=
        ∀ u, m u F → ∃ v, m v F ∧ ∀ c, m c A → ∀ b, m b A → edge m L c b →
          ∀ y, edge m v c y ↔ edge m u b y

      let ontoLaw (m : V → V → Prop) (A L R : V) :=
        ∀ b, m b A → ∀ x, m x A → ∃ c, m c A ∧ edge m L c b ∧ edge m R c x

      let binRel (m : V → V → Prop) (A L R U x y : V) :=
        ∃ c, m c A ∧ m c U ∧ edge m L c x ∧ edge m R c y

      let imgLaw (m : V → V → Prop) (A E L R B : V) :=
        ∀ U, m U B → (∀ x, m x A → ∃! y, m y A ∧ binRel m A L R U x y) →
          ∀ a, m a A → ∃ b, m b A ∧ ∀ y, m y A →
            (edge m E y b ↔ ∃ x, edge m E x a ∧ binRel m A L R U x y)

      let finiteLaws (m : V → V → Prop) (A E L R F B : V) :=
        (∀ p, m p E → productRel m A A p) ∧ Eval m ![A,E] stdF ∧
        Func m A A L ∧ Func m A A R ∧ m L F ∧ m R F ∧ ontoLaw m A L R ∧
        constLaw m A F ∧ compLaw m A L F ∧ atmLaw m A E F B ∧ nandLaw m A B ∧
        projLaw m A L B ∧ imgLaw m A E L R B
      ∃ A E L R F B, finiteLaws m A E L R F B :=
  ⟨_, fun _ => Iff.rfl⟩

/- In an arbitrary model, a set of assignments is admitted if every
coordinatewise test pulls it back to a predicate in B. A test may be
partial. To project at i, test on pairs (old index, new value at i).
To read a binary relation, vary coordinates zero and one together and
freeze the rest. No external finiteness assumption on omega enters. -/
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8000 in
lemma testsSuffice {V : Type} (m : V → V → Prop)
    (hZF : ∀ φ ∈ 𝗭𝗙, exEv.choose m ![] Empty.elim φ) (hlaws : exLaws.choose m) :
    ¬ exEv.choose m ![] Empty.elim exNo.choose := by
  let Sat (m : V → V → Prop) (φ : SetTheorySentence) :=
    exEv.choose m Fin.elim0 Empty.elim φ

  let ZFM (m : V → V → Prop) := ∀ ψ ∈ 𝗭𝗙, Sat m ψ

  let Eval (m : V → V → Prop) {n : ℕ} (e : Fin n → V)
      (φ : SetTheorySemisentence n) := exEv.choose m e Empty.elim φ

  let edge (m : V → V → Prop) (E x y : V) :=
    ∃ p, m p E ∧ Eval m ![p, x, y] kpair.dfn

  let qForm : SetTheorySemisentence 3 := “x y E. ∃ p ∈ E, !kpair.dfn p x y”

  -- Basic graph evaluation and separation.
  have qEval (m : V → V → Prop) (x y E : V) :
      Eval m ![x,y,E] qForm ↔ edge m E x y := by
    unfold Eval qForm edge
    simp only [ev_bexsMem, tv_bvar, call3]
    rfl

  have cut {m : V → V → Prop} (h : ZFM m) (a : V) {n : ℕ} (p : Fin n → V) (φ : SetTheorySemisentence (n+1)) :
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

  let IndexOK (m : V → V → Prop) (W z o : V) :=
    (∀ w, Eval m ![w] isω ↔ w = W) ∧
    (∀ x, Eval m ![x] (Constant14.numeral 0) ↔ x = z) ∧
    (∀ y, Eval m ![y] (Constant14.numeral 1) ↔ y = o) ∧
    m z W ∧ m o W ∧ z ≠ o ∧
    ∀ i, m i W → ¬m i i ∧ ∃ j, m j W ∧ m i j ∧ ∀ k, m k i → m k j

  let IndSet (m : V → V → Prop) (I : V) :=
    (∀ e, (∀ y, ¬m y e) → m e I) ∧
      ∀ x, m x I → ∀ y, (∀ z, m z y ↔ z = x ∨ m z x) → m y I

  -- Construct omega and its first two elements.
  have indEval (m : V → V → Prop) (I : V) :
      Eval m ![I] IsInductive.dfn ↔ IndSet m I := by
    unfold Eval IsInductive.dfn IndSet
    simp only [ev_and, ev_all, ev_imp, ev_ballMem, ev_mem_op, ev_isEmpty, ev_isSucc,
      succ.dfn, tv_bvar, Matrix.cons_val]

  have omegaEval (m : V → V → Prop) (W : V) :
      Eval m ![W] isω ↔ ∀ x, m x W ↔ ∀ I, IndSet m I → m x I := by
    unfold Eval isω
    simp only [ev_all,ev_iff,ev_imp,ev_mem_op,call1,tv_bvar,Matrix.cons_val]
    exact forall_congr' fun x => iff_congr Iff.rfl (forall_congr' fun I => imp_congr (indEval m I) Iff.rfl)

  have omegaSet {m : V → V → Prop} (h : ZFM m) :
      ∃ W, ∀ x, m x W ↔ ∀ I, IndSet m I → m x I := by
    have hi := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
    unfold Sat Axiom.infinity at hi
    simp only [ev_exs, ev_and, ev_all, ev_imp, ev_ballMem, ev_mem_op, ev_isEmpty, ev_isSucc,
      tv_bvar, Matrix.cons_val] at hi
    obtain ⟨D,hD⟩ := hi
    let φ : SetTheorySemisentence 1 := “x. ∀ I, !IsInductive.dfn I → x ∈ I”
    obtain ⟨W,hw⟩ := cut h D ![] φ
    refine ⟨W,fun x => ?_⟩
    have he : Eval m ![x] φ ↔ ∀ I, IndSet m I → m x I := by
      unfold Eval φ
      simp only [ev_all,ev_imp,call1,ev_mem_op,tv_bvar,Matrix.cons_val]
      exact forall_congr' fun I => imp_congr (indEval m I) Iff.rfl
    rw [hw,he]
    exact ⟨And.right,fun hx => ⟨hx D hD,hx⟩⟩

  have indexSet {m : V → V → Prop} (h : ZFM m) : ∃ W z o, IndexOK m W z o := by
    obtain ⟨W,hw⟩ := omegaSet h
    obtain ⟨z,hz⟩ := zf_empty h
    obtain ⟨o,ho⟩ := exists_succ h z
    have h0 : ∀ x, Eval m ![x] (Constant14.numeral 0) ↔ x = z := by
      intro x
      change Eval m ![x] (“x. !isEmpty x” : SetTheorySemisentence 1) ↔ _
      unfold Eval; rw [ev_isEmpty,tv_bvar]
      exact ⟨fun hx => (zf_ext h _ _).mpr (fun y => iff_of_false (hx y) (hz y)),by rintro rfl; exact hz⟩
    have h1 : ∀ x, Eval m ![x] (Constant14.numeral 1) ↔ x = o := by
      intro x
      change Eval m ![x] (Semiformula.nestFormulaeFunc isSucc ![Constant14.numeral 0]) ↔ _
      have hsucc : Eval m ![x,z] isSucc ↔ x = o := by
        unfold Eval isSucc
        simp only [ev_all,ev_iff,ev_mem_op,ev_or,ev_eq_op,tv_bvar,Matrix.cons_val]
        exact ⟨fun hx => (zf_ext h _ _).mpr (fun y => (hx y).trans (ho y).symm),by rintro rfl; exact ho⟩
      refine (nestF1 m isSucc ![] _ x).trans ?_
      unfold Eval at h0
      simp only [h0,forall_eq]
      exact hsucc
    have hzw : m z W := (hw z).mpr fun I hI => hI.1 z hz
    have hs : ∀ i, m i W → ∀ j, (∀ x, m x j ↔ x = i ∨ m x i) → m j W :=
      fun i hi j hj => (hw j).mpr fun I hI => hI.2 i ((hw i).mp hi I hI) j hj
    refine ⟨W,z,o,?_,h0,h1,hzw,hs z hzw o ho,?_,?_⟩
    · intro w
      rw [omegaEval]
      exact ⟨fun hh => (zf_ext h _ _).mpr fun x => (hh x).trans (hw x).symm, by rintro rfl; exact hw⟩
    · intro he
      have hzo := (ho z).mpr (Or.inl rfl)
      exact hz z (he.symm ▸ hzo)
    · intro i hi
      obtain ⟨j,hj⟩ := exists_succ h i
      exact ⟨no_self_mem h _,j,hs i hi j hj,(hj i).mpr (Or.inl rfl),fun k hk => (hj k).mpr (Or.inr hk)⟩

  -- Products, functions and their values.
  let productRel (m : V → V → Prop) (W A p : V) :=
    ∃ i, m i W ∧ ∃ x, m x A ∧ Eval m ![p,i,x] kpair.dfn

  have productEval (m : V → V → Prop) (P W A : V) :
      Eval m ![P,W,A] prod.dfn ↔ ∀ p, m p P ↔ productRel m W A p := by
    unfold productRel Eval prod.dfn
    simp only [ev_all,ev_iff,ev_mem_op,ev_bexsMem,call3,tv_bvar,Matrix.cons_val]

  have productSet {m : V → V → Prop} (h : ZFM m) (W A : V) :
      ∃ P, ∀ p, m p P ↔ productRel m W A p := by
    obtain ⟨d,hd⟩ := zf_pair h W A
    obtain ⟨u,hu⟩ := zf_union h d
    obtain ⟨q,hq⟩ := prod_ex h u
    let φ : SetTheorySemisentence 3 := “p W A. ∃ i ∈ W, ∃ x ∈ A, !kpair.dfn p i x”
    obtain ⟨P,hP⟩ := cut h q ![W,A] φ
    refine ⟨P,fun p => ?_⟩
    have he : Eval m ![p,W,A] φ ↔ productRel m W A p := by
      unfold productRel Eval φ
      simp only [ev_bexsMem,call3,tv_bvar,Matrix.cons_val]
    rw [hP,he]
    refine ⟨And.right,fun hp => ⟨(hq p).mpr ?_,hp⟩⟩
    obtain ⟨i,hi,x,hx,hk⟩ := hp
    exact ⟨i,(hu i).mpr ⟨W,(hd W).mpr (Or.inl rfl),hi⟩,
      x,(hu x).mpr ⟨A,(hd A).mpr (Or.inr rfl),hx⟩,hk⟩

  have universalEdge {m : V → V → Prop} (h : ZFM m) (E x y : V) :
      (∀ p, Eval m ![p,x,y] kpair.dfn → m p E) ↔ edge m E x y := by
    constructor
    · intro H
      obtain ⟨p,hp⟩ := kpair_exists h x y
      exact ⟨p,H p hp,hp⟩
    · rintro ⟨p,hp,hk⟩ q hq
      rwa [kpair_uniq h hq hk]

  let Func (m : V → V → Prop) (W A f : V) :=
    (∀ p, m p f → productRel m W A p) ∧
      ∀ i, m i W → ∃! x, edge m f i x

  have typed {m : V → V → Prop} (h : ZFM m) {W A f i x : V} (hf : Func m W A f)
      (hx : edge m f i x) : m i W ∧ m x A := by
    obtain ⟨p,hp,hk⟩ := hx
    obtain ⟨j,hj,y,hy,hk'⟩ := hf.1 _ hp
    obtain ⟨rfl,rfl⟩ := kpair_inj h hk hk'
    exact ⟨hj,hy⟩

  have funcEval {m : V → V → Prop} (h : ZFM m) (S W A : V) :
      Eval m ![S,A,W] function.dfn ↔ ∀ f, m f S ↔ Func m W A f := by
    unfold Eval function.dfn
    simp only [ev_all,ev_imp,ev_iff,ev_and,ev_mem_op,ev_eq_op,ev_ballMem,
      ev_existsUnique,nest2,nestF2,tv_bvar,Matrix.cons_val,forall_eq]
    refine forall_congr' fun f => iff_congr Iff.rfl (and_congr ?_ ?_)
    · have hsub : ∀ P, Eval m ![f,P] isSubsetOf ↔ ∀ p, m p f → m p P := by
        intro P; unfold Eval isSubsetOf
        simp only [ev_ballMem,ev_mem_op,tv_bvar,Matrix.cons_val]
      constructor
      · intro H p hp
        obtain ⟨P,hP⟩ := productSet h W A
        exact (hP p).mp ((hsub P).mp (H P ((productEval m P W A).mpr hP)) p hp)
      · intro H P hP
        exact (hsub P).mpr fun p hp => ((productEval m P W A).mp hP p).mpr (H p hp)
    · refine forall_congr' fun i => imp_congr Iff.rfl ?_
      have he := universalEdge h f i
      unfold Eval at he
      simp only [he]

  have funcSet {m : V → V → Prop} (h : ZFM m) (W A : V) : ∃ S, Eval m ![S,A,W] function.dfn := by
    obtain ⟨P,hP⟩ := productSet h W A
    obtain ⟨Q,hQ⟩ := zf_power h P
    let φ : SetTheorySemisentence 2 := “f W. ∀ i ∈ W, ∃! x, !qForm i x f”
    obtain ⟨S,hS⟩ := cut h Q ![W] φ
    refine ⟨S,(funcEval h S W A).mpr fun f => ?_⟩
    rw [hS,hQ]
    refine and_congr (forall_congr' fun p => imp_congr Iff.rfl (hP p)) ?_
    unfold Eval φ
    simp only [ev_ballMem,ev_existsUnique,call3,tv_bvar,Matrix.cons_val]
    have he := qEval m
    unfold Eval at he
    simp only [he]

  have rangeEval {m : V → V → Prop} (h : ZFM m) (r f : V) :
      Eval m ![r,f] SetTheory.range.dfn ↔ ∀ y, m y r ↔ ∃ i, edge m f i y := by
    unfold Eval SetTheory.range.dfn
    have he := universalEdge h f
    unfold Eval at he
    simp only [ev_all,ev_imp,ev_iff,ev_mem_op,ev_eq_op,ev_exs,nestF2,tv_bvar,
      Matrix.cons_val,forall_eq,he]

  have rangeSet {m : V → V → Prop} (h : ZFM m) {W A f : V} (hf : Func m W A f) :
      ∃ r, Eval m ![r,f] SetTheory.range.dfn := by
    let φ : SetTheorySemisentence 2 := “y f. ∃ i, !qForm i y f”
    obtain ⟨r,hr⟩ := cut h A ![f] φ
    have he : ∀ y, Eval m ![y,f] φ ↔ ∃ i, edge m f i y := by
      intro y; unfold Eval φ
      simp only [ev_exs,call3,tv_bvar,Matrix.cons_val]
      exact exists_congr fun i => qEval m i y f
    refine ⟨r,(rangeEval h r f).mpr fun y => ?_⟩
    rw [hr,he]
    refine ⟨And.right,fun hy => ⟨?_,hy⟩⟩
    obtain ⟨i,hi⟩ := hy
    exact (typed h hf hi).2

  have unionEval (m : V → V → Prop) (u r : V) :
      Eval m ![u,r] sUnion.dfn ↔ ∀ z, m z u ↔ ∃ x, m x r ∧ m z x := by
    unfold Eval sUnion.dfn
    simp only [ev_all,ev_iff,ev_bexsMem,ev_mem_op,tv_bvar,Matrix.cons_val]

  have valueEval {m : V → V → Prop} (h : ZFM m) {W A f i x : V} (hf : Func m W A f)
      (hx : edge m f i x) (y : V) : Eval m ![y,f,i] value.dfn ↔ y = x := by
    obtain ⟨r,hr⟩ := rangeSet h hf
    have hrx := (rangeEval h r f).mp hr x |>.mpr ⟨i,hx⟩
    have he := universalEdge h f i
    unfold Eval at he
    unfold Eval value.dfn
    simp only [ev_all,ev_imp,ev_iff,ev_and,ev_mem_op,ev_eq_op,ev_exs,nestF1,nestF2,
      tv_bvar,Matrix.cons_val,forall_eq,he]
    have hi := (typed h hf hx).1
    rw [zf_ext h y x]
    refine forall_congr' fun z => iff_congr Iff.rfl ?_
    constructor
    · rintro ⟨_,t,hzt,ht⟩
      have et := (hf.2 i hi).unique ht hx
      rwa [← et]
    · intro hz
      refine ⟨fun u hu => ?_,x,hz,hx⟩
      exact ((unionEval m u r).mp (hu r hr) z).mpr ⟨x,hrx,hz⟩

  -- Update one coordinate.
  let edited (m : V → V → Prop) (W j x f i y : V) :=
    ((¬m j W ∨ i = j) ∧ y = x) ∨ (m j W ∧ i ≠ j ∧ edge m f i y)

  have editGraph {m : V → V → Prop} (h : ZFM m) (W A j x f : V) :
      ∃ g, (∀ p, m p g → productRel m W A p) ∧
        ∀ i y, edge m g i y ↔ m i W ∧ m y A ∧ edited m W j x f i y := by
    obtain ⟨P,hP⟩ := productSet h W A
    let φ : SetTheorySemisentence 6 :=
      “p W A j x f. ∃ i ∈ W, ∃ y ∈ A, !kpair.dfn p i y ∧
        (((j ∉ W ∨ i = j) ∧ y = x) ∨ (j ∈ W ∧ i ≠ j ∧ !qForm i y f))”
    obtain ⟨g,hg⟩ := cut h P ![W,A,j,x,f] φ
    have hf : ∀ p, Eval m ![p,W,A,j,x,f] φ ↔ ∃ i, m i W ∧ ∃ y, m y A ∧
        Eval m ![p,i,y] kpair.dfn ∧ edited m W j x f i y := by
      intro p
      have he := qEval m
      unfold Eval at he
      unfold Eval φ edited
      simp only [ev_bexsMem,ev_and,ev_or,ev_neg,ev_eq_op,ev_mem_op,call3,tv_bvar,Matrix.cons_val,he]
    refine ⟨g,fun p hp => (hP p).mp ((hg p).mp hp).1,fun i y => ?_⟩
    constructor
    · rintro ⟨p,hp,hk⟩
      obtain ⟨i',hi,y',hy,hk',he⟩ := (hf p).mp ((hg p).mp hp).2
      obtain ⟨rfl,rfl⟩ := kpair_inj h hk hk'
      exact ⟨hi,hy,he⟩
    · rintro ⟨hi,hy,he⟩
      obtain ⟨p,hk⟩ := kpair_exists h i y
      exact ⟨p,(hg p).mpr ⟨(hP p).mpr ⟨i,hi,y,hy,hk⟩,
        (hf p).mpr ⟨i,hi,y,hy,hk,he⟩⟩,hk⟩

  have assignment {m : V → V → Prop} (h : ZFM m) {W A j x f : V} (hx : m x A)
      (hf : m j W → Func m W A f) :
      ∃ g, Func m W A g ∧ ∀ i, m i W → ∀ y, edge m g i y ↔ edited m W j x f i y := by
    obtain ⟨g,hg,he⟩ := editGraph h W A j x f
    have hval : ∀ i, m i W → ∀ y, edge m g i y ↔ edited m W j x f i y := by
      intro i hi y
      rw [he]
      refine ⟨fun h' => h'.2.2,fun h' => ⟨hi,?_,h'⟩⟩
      rcases h' with ⟨_,rfl⟩ | ⟨hj,_,hy⟩
      · exact hx
      · exact (typed h (hf hj) hy).2
    refine ⟨g,⟨hg,fun i hi => ?_⟩,hval⟩
    simp only [hval i hi,edited]
    by_cases hj : m j W
    · by_cases heq : i = j
      · simp [heq]
      · simpa [hj,heq]
          using (show ∃! y, edge m f i y from (hf hj).2 i hi)
    · simp [hj]

  -- The formulas of the parent.
  let edgeF : SetTheorySemisentence 3 := f“x y E. !kpair.dfn x y ∈ E”

  let sliceF : SetTheorySemisentence 5 :=
    let v := value.dfn
    let W := isω
    let K := Constant14.numeral
    f“x y X f S. ∃ g ∈ X, g ∈ S ∧ !v g (!(K 0)) = x ∧
   !v g (!(K 1)) = y ∧ ∀ j ∈ !W, j ≠ !(K 0) → j ≠ !(K 1) → !v g j = !v f j”

  let closedF : SetTheorySemisentence 4 :=
    let v := value.dfn
    let W := isω
    let e := edgeF
    f“A E S C. E ⊆ !prod.dfn A A ∧ S = !function.dfn A (!W) ∧
   (∀ i ∈ !W, ∀ j ∈ !W, (∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !v f i = !v f j) ∧
   ∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !e (!v f i) (!v f j) E) ∧
   (∀ X ∈ C, ∀ Y ∈ C, ∃ Z ∈ C, ∀ f ∈ S, f ∈ Z ↔ ¬(f ∈ X ∧ f ∈ Y)) ∧
   ∀ X ∈ C, ∀ i ∈ !W, ∃ Y ∈ C, ∀ f ∈ S, f ∈ Y ↔ ∃ g ∈ X, g ∈ S ∧
   ∀ j ∈ !W, j ≠ i → !v g j = !v f j”

  let replaceF : SetTheorySemisentence 4 :=
    let e := edgeF
    let r := sliceF
    “A E S C. ∀ X ∈ C, ∀ f ∈ S,
   (∀ x ∈ A, ∃! y, y ∈ A ∧ !r x y X f S) →
   ∀ a ∈ A, ∃ b ∈ A, ∀ y ∈ A, !e y b E ↔ ∃ x, !e x a E ∧ !r x y X f S”

  let stdF : SetTheorySemisentence 2 :=
    let e := edgeF
    “A E. (∀ x ∈ A, ∀ y ∈ A, (∀ z, !e z x E ↔ !e z y E) → x = y) ∧
     (∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, ∀ t, !e t z E ↔ t = x ∨ t = y) ∧
     (∀ x ∈ A, ∃ y ∈ A, ∀ z, !e z y E ↔ ∃ t, !e t x E ∧ !e z t E) ∧
     (∀ x ∈ A, ∃ y ∈ A, ∀ z ∈ A, !e z y E ↔ ∀ t, !e t z E → !e t x E) ∧
     (∃ I ∈ A, (∃ x, !e x I E ∧ ∀ z, ¬!e z x E) ∧ ∀ x, !e x I E →
     ∀ y ∈ A, (∀ z, !e z y E ↔ z = x ∨ !e z x E) → !e y I E) ∧
     (∀ x t, !e t x E → ∃ y, !e y x E ∧ ∀ z, !e z x E → ¬!e z y E) ∧
     ∀ F ∈ A, (∀ x, !e x F E → ∃ y, !e y x E) →
     (∀ x y z, !e x F E → !e y F E → !e z x E → !e z y E → x = y) →
     ∃ c ∈ A, ∀ x, !e x F E → ∃! y, !e y c E ∧ !e y x E”

  let noF : SetTheorySentence :=
    let D := closedF
    let R := replaceF
    let Z := stdF
    “∀ A E S C, !D A E S C → !R A E S C → ¬!Z A E”

  let sameAt (m : V → V → Prop) (g f j : V) :=
    ∀ y, edge m g j y ↔ edge m f j y

  let cyl (m : V → V → Prop) (W S X i f : V) :=
    ∃ g, m g X ∧ m g S ∧ ∀ j, m j W → j ≠ i → sameAt m g f j

  let sliced (m : V → V → Prop) (W z o S X f x y : V) :=
    ∃ g, m g X ∧ m g S ∧ edge m g z x ∧ edge m g o y ∧
      ∀ j, m j W → j ≠ z → j ≠ o → sameAt m g f j

  let cylClosed (m : V → V → Prop) (A E W S C : V) :=
    (∀ i, m i W → ∀ j, m j W →
      (∃ X, m X C ∧ ∀ f, m f S → (m f X ↔ ∃ x, edge m f i x ∧ edge m f j x)) ∧
       ∃ X, m X C ∧ ∀ f, m f S → (m f X ↔ ∃ x y, edge m f i x ∧ edge m f j y ∧ edge m E x y)) ∧
    (∀ X, m X C → ∀ Y, m Y C → ∃ Z, m Z C ∧ ∀ f, m f S → (m f Z ↔ ¬(m f X ∧ m f Y))) ∧
    ∀ X, m X C → ∀ i, m i W → ∃ Y, m Y C ∧ ∀ f, m f S → (m f Y ↔ cyl m W S X i f)

  let replaceClosed (m : V → V → Prop) (A E W z o S C : V) :=
    ∀ X, m X C → ∀ f, m f S →
      (∀ x, m x A → ∃! y, m y A ∧ sliced m W z o S X f x y) →
      ∀ a, m a A → ∃ b, m b A ∧ ∀ y, m y A →
        (edge m E y b ↔ ∃ x, edge m E x a ∧ sliced m W z o S X f x y)

  -- Interpret the formulas using graphs.
  have semSame {m : V → V → Prop} {A W : V} (h : ZFM m) {g f j : V} (hg : Func m W A g) (hf : Func m W A f)
      (hj : m j W) :
      (∀ x, Eval m ![x,g,j] value.dfn → ∀ y, Eval m ![y,f,j] value.dfn → x = y) ↔
        sameAt m g f j := by
    obtain ⟨a,ha,ua⟩ := hg.2 j hj
    obtain ⟨b,hb,ub⟩ := hf.2 j hj
    simp only [valueEval h hg ha,valueEval h hf hb,forall_eq]
    constructor
    · rintro rfl y
      exact ⟨fun hy => (ua y hy).symm ▸ hb,fun hy => (ub y hy).symm ▸ ha⟩
    · exact fun H => ub a ((H a).mp ha)

  have semSlice {m : V → V → Prop} {A S W z o : V} (h : ZFM m) (hi : IndexOK m W z o)
      (hs : ∀ f, m f S ↔ Func m W A f) {f : V} (hf : m f S) (x y X : V) :
      Eval m ![x,y,X,f,S] sliceF ↔ sliced m W z o S X f x y := by
    obtain ⟨hw,hz,ho,hzW,hoW,_⟩ := hi
    unfold Eval at hw hz ho
    unfold Eval sliceF
    simp only [ev_all,ev_imp,ev_and,ev_neg,ev_mem_op,ev_eq_op,ev_bexsMem,
      ev_ballMem,nestF2,nestF0,tv_bvar,Matrix.cons_val,hw,hz,ho,forall_eq]
    constructor
    · rintro ⟨g,hg,ht,hx,hy,hj⟩
      have H := (hs g).mp ht
      obtain ⟨a,ha,_⟩ := H.2 z hzW
      obtain ⟨b,hb,_⟩ := H.2 o hoW
      refine ⟨g,hg,ht,?_,?_,fun j hjW h0 h1 =>
        (semSame h H ((hs f).mp hf) hjW).mp (hj j hjW h0 h1)⟩
      · exact (hx a ((valueEval h H ha a).mpr rfl)) ▸ ha
      · exact (hy b ((valueEval h H hb b).mpr rfl)) ▸ hb
    · rintro ⟨g,hg,ht,hx,hy,hj⟩
      have H := (hs g).mp ht
      exact ⟨g,hg,ht,fun a => (valueEval h H hx a).mp,fun b => (valueEval h H hy b).mp,
        fun j hjW h0 h1 => (semSame h H ((hs f).mp hf) hjW).mpr (hj j hjW h0 h1)⟩

  have semClosed {m : V → V → Prop} {A E S W z o C : V} (h : ZFM m) (hi : IndexOK m W z o) (he : ∀ p, m p E → productRel m A A p)
      (hs : ∀ f, m f S ↔ Func m W A f) (hd : cylClosed m A E W S C) :
      Eval m ![A,E,S,C] closedF := by
    have hw := hi.1
    unfold Eval at hw
    unfold Eval closedF
    rw [ev_and,ev_and,ev_and,ev_and]
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp only [ev_eq_op,nest2,nestF2,tv_bvar,Matrix.cons_val,forall_eq]
      intro P hP
      unfold isSubsetOf
      simp only [ev_ballMem,ev_mem_op,tv_bvar,Matrix.cons_val]
      exact fun p hp => ((productEval m P A A).mp hP p).mpr (he p hp)
    · simp only [ev_all,ev_imp,ev_eq_op,nestF2,nestF0,tv_bvar,Matrix.cons_val,hw,forall_eq]
      intro T hT
      exact (zf_ext h S T).mpr fun f => (hs f).trans (((funcEval h T W A).mp hT) f).symm
    · simp only [ev_all,ev_imp,ev_iff,ev_and,ev_mem_op,ev_eq_op,ev_bexsMem,
        ev_ballMem,nest3,nestF2,nestF0,tv_bvar,Matrix.cons_val,hw,forall_eq]
      intro i hiW j hjW
      obtain ⟨⟨X,hX,hx⟩,Y,hY,hy⟩ := hd.1 i hiW j hjW
      refine ⟨⟨X,hX,fun f hf => (hx f hf).trans ?_⟩,Y,hY,fun f hf => (hy f hf).trans ?_⟩
      · have H := (hs f).mp hf
        constructor
        · rintro ⟨a,ha,hb⟩ x hxi y hyj
          exact ((valueEval h H ha x).mp hxi).trans ((valueEval h H hb y).mp hyj).symm
        · intro heq
          obtain ⟨a,ha,_⟩ := H.2 i hiW
          obtain ⟨b,hb,_⟩ := H.2 j hjW
          have e := heq a ((valueEval h H ha a).mpr rfl) b ((valueEval h H hb b).mpr rfl)
          exact ⟨a,ha,e.symm ▸ hb⟩
      · have H := (hs f).mp hf
        constructor
        · rintro ⟨a,b,ha,hb,hab⟩ c y x hxi hyj rfl
          obtain rfl := (valueEval h H ha x).mp hxi
          obtain rfl := (valueEval h H hb y).mp hyj
          exact (e_sem h _ _ _).mpr hab
        · intro hv
          obtain ⟨a,ha,_⟩ := H.2 i hiW
          obtain ⟨b,hb,_⟩ := H.2 j hjW
          exact ⟨a,b,ha,hb,(e_sem h a b E).mp (hv E b a
            ((valueEval h H ha a).mpr rfl) ((valueEval h H hb b).mpr rfl) rfl)⟩
    · simp only [ev_all,ev_imp,ev_eq_op,ev_ballMem,ev_bexsMem,ev_iff,ev_neg,ev_and,ev_mem_op,tv_bvar,Matrix.cons_val,forall_eq]
      exact hd.2.1
    · simp only [ev_all,ev_imp,ev_iff,ev_and,ev_neg,ev_mem_op,ev_eq_op,ev_bexsMem,
        ev_ballMem,nestF2,nestF0,tv_bvar,Matrix.cons_val,hw,forall_eq]
      intro X hX i hiW
      obtain ⟨Y,hY,hy⟩ := hd.2.2 X hX i hiW
      refine ⟨Y,hY,fun f hf => (hy f hf).trans ?_⟩
      constructor
      · rintro ⟨g,hg,ht,hj⟩
        exact ⟨g,hg,ht,fun j hjW hji =>
          (semSame h ((hs g).mp ht) ((hs f).mp hf) hjW).mpr (hj j hjW hji)⟩
      · rintro ⟨g,hg,ht,hj⟩
        exact ⟨g,hg,ht,fun j hjW hji =>
          (semSame h ((hs g).mp ht) ((hs f).mp hf) hjW).mp (hj j hjW hji)⟩

  have semReplace {m : V → V → Prop} {A E S W z o C : V} (h : ZFM m) (hi : IndexOK m W z o)
      (hs : ∀ f, m f S ↔ Func m W A f) (hr : replaceClosed m A E W z o S C) :
      Eval m ![A,E,S,C] replaceF := by
    unfold Eval replaceF
    simp only [ev_ballMem,ev_bexsMem,ev_existsUnique,ev_and,ev_imp,ev_iff,
      ev_exs,ev_mem_op,call5,call3,tv_bvar,Matrix.cons_val]
    intro X hX f hf
    have se := fun x y => semSlice h hi hs hf x y X
    have ee : ∀ x y, Eval m ![x,y,E] edgeF ↔ edge m E x y := fun x y => e_sem h x y E
    unfold Eval at se ee
    simp only [se,ee]
    exact hr X hX f hf

  have refuteNo {m : V → V → Prop} {A E S W z o C : V} (h : ZFM m) (hi : IndexOK m W z o) (he : ∀ p, m p E → productRel m A A p)
      (hs : ∀ f, m f S ↔ Func m W A f) (hd : cylClosed m A E W S C)
      (hr : replaceClosed m A E W z o S C) (hz : Eval m ![A,E] stdF) : ¬ Sat m noF := by
    intro hn
    unfold Sat noF at hn
    simp only [ev_all,ev_imp,ev_neg,call4,call2,tv_bvar,Matrix.cons_val] at hn
    exact hn A E S C (semClosed h hi he hs hd) (semReplace h hi hs hr) hz

  -- Build the class of predicates passing all tests.
  let test (m : V → V → Prop) (A W S F Q : V) :=
    ∀ i, m i W → ∃ u, m u F ∧ ∀ b, m b A → ∀ f, m f S →
      edge m Q b f → ∀ y, edge m f i y ↔ edge m u b y

  let pulls (m : V → V → Prop) (A W S F B X : V) :=
    ∀ Q, test m A W S F Q → ∃ U, m U B ∧ ∀ b, m b A → ∀ f, m f S →
      edge m Q b f → (m f X ↔ m b U)

  let admissible (m : V → V → Prop) (A W S F B C : V) :=
    ∀ X, m X C ↔ (∀ g, m g X → m g S) ∧ pulls m A W S F B X

  have classSet {m : V → V → Prop} (h : ZFM m) (A W S F B : V) : ∃ C, admissible m A W S F B C := by
    obtain ⟨P,hP⟩ := zf_power h S
    let φ : SetTheorySemisentence 6 :=
      “X A W S F B. ∀ Q, (∀ i ∈ W, ∃ u ∈ F, ∀ b ∈ A, ∀ f ∈ S, !qForm b f Q →
          ∀ y, !qForm i y f ↔ !qForm b y u) →
        ∃ U ∈ B, ∀ b ∈ A, ∀ f ∈ S, !qForm b f Q → (f ∈ X ↔ b ∈ U)”
    obtain ⟨C,hC⟩ := cut h P ![A,W,S,F,B] φ
    refine ⟨C,fun X => (hC X).trans (and_congr (hP X) ?_)⟩
    have he := qEval m
    unfold Eval at he
    unfold Eval φ pulls test
    simp only [ev_all,ev_ballMem,ev_bexsMem,ev_imp,ev_iff,ev_mem_op,call3,tv_bvar,Matrix.cons_val,he]

  have graphByCut {m : V → V → Prop} (h : ZFM m) {n : ℕ} (A S : V) (p : Fin n → V)
      (φ : SetTheorySemisentence (n+1)) (q : V → V → Prop)
      (hq : ∀ k b f, Eval m ![k,b,f] kpair.dfn → (Eval m (k :> p) φ ↔ q b f)) :
      ∃ Q, ∀ b f, m b A → m f S → (edge m Q b f ↔ q b f) := by
    obtain ⟨P,hP⟩ := productSet h A S
    obtain ⟨Q,hQ⟩ := cut h P p φ
    refine ⟨Q,fun b f hb hf => ⟨?_,?_⟩⟩
    · rintro ⟨k,hk,hp⟩
      exact (hq _ _ _ hp).mp ((hQ k).mp hk).2
    · intro ht
      obtain ⟨k,hk⟩ := kpair_exists h b f
      exact ⟨k,(hQ k).mpr ⟨(hP k).mpr ⟨b,hb,f,hf,hk⟩,(hq _ _ _ hk).mpr ht⟩,hk⟩

  have eqSet {m : V → V → Prop} (h : ZFM m) (S i j : V) :
      ∃ X, ∀ f, m f X ↔ m f S ∧ ∃ x, edge m f i x ∧ edge m f j x := by
    let φ : SetTheorySemisentence 3 := “f i j. ∃ x, !qForm i x f ∧ !qForm j x f”
    obtain ⟨X,hX⟩ := cut h S ![i,j] φ
    refine ⟨X,fun f => (hX f).trans (and_congr Iff.rfl ?_)⟩
    have he := qEval m
    unfold Eval at he
    unfold Eval φ
    simp only [ev_exs,ev_and,call3,tv_bvar,Matrix.cons_val,he]

  have relSet {m : V → V → Prop} (h : ZFM m) (S E i j : V) :
      ∃ X, ∀ f, m f X ↔ m f S ∧ ∃ x y, edge m f i x ∧ edge m f j y ∧ edge m E x y := by
    let φ : SetTheorySemisentence 4 := “f E i j. ∃ x y, !qForm i x f ∧ !qForm j y f ∧ !qForm x y E”
    obtain ⟨X,hX⟩ := cut h S ![E,i,j] φ
    refine ⟨X,fun f => (hX f).trans (and_congr Iff.rfl ?_)⟩
    have he := qEval m
    unfold Eval at he
    unfold Eval φ
    simp only [ev_exs,ev_and,call3,tv_bvar,Matrix.cons_val,he]

  have nandSet {m : V → V → Prop} (h : ZFM m) (S X Y : V) :
      ∃ Z, ∀ f, m f Z ↔ m f S ∧ ¬(m f X ∧ m f Y) := by
    let φ : SetTheorySemisentence 3 := “f X Y. ¬(f ∈ X ∧ f ∈ Y)”
    obtain ⟨Z,hZ⟩ := cut h S ![X,Y] φ
    refine ⟨Z,fun f => (hZ f).trans (and_congr Iff.rfl ?_)⟩
    unfold Eval φ
    simp only [ev_neg,ev_and,ev_mem_op,tv_bvar,Matrix.cons_val]

  have cylSet {m : V → V → Prop} (h : ZFM m) (W S X i : V) :
      ∃ Y, ∀ f, m f Y ↔ m f S ∧ cyl m W S X i f := by
    let φ : SetTheorySemisentence 5 :=
      “f W S X i. ∃ g ∈ X, g ∈ S ∧ ∀ j ∈ W, j ≠ i → ∀ y, !qForm j y g ↔ !qForm j y f”
    obtain ⟨Y,hY⟩ := cut h S ![W,S,X,i] φ
    refine ⟨Y,fun f => (hY f).trans (and_congr Iff.rfl ?_)⟩
    have he := qEval m
    unfold Eval at he
    unfold Eval φ cyl sameAt
    simp only [ev_bexsMem,ev_and,ev_mem_op,ev_ballMem,ev_imp,ev_neg,ev_eq_op,ev_all,ev_iff,
      call3,tv_bvar,Matrix.cons_val,he]

  -- Lift tests to pairs and isolate a slice.
  let agrees (m : V → V → Prop) (g i u b : V) :=
    ∀ y, edge m g i y ↔ edge m u b y

  let liftedQ (m : V → V → Prop) (A W S L R Q i c g : V) :=
    ∃ b, m b A ∧ ∃ f, m f S ∧ edge m L c b ∧ edge m Q b f ∧
      agrees m g i R c ∧ ∀ j, m j W → j ≠ i → sameAt m g f j

  let slicedQ (m : V → V → Prop) (W z o L R f c g : V) :=
    agrees m g z L c ∧ agrees m g o R c ∧
      ∀ j, m j W → j ≠ z → j ≠ o → sameAt m g f j

  have pairCut {m : V → V → Prop} (h : ZFM m) {k c g : V} (hk : Eval m ![k,c,g] kpair.dfn) (P : V → V → Prop) :
      (∃ a b, Eval m ![k,a,b] kpair.dfn ∧ P a b) ↔ P c g := by
    refine ⟨?_, fun hp => ⟨c,g,hk,hp⟩⟩
    rintro ⟨a,b,he,hp⟩
    obtain ⟨rfl,rfl⟩ := kpair_inj h hk he
    exact hp

  have liftGraph {m : V → V → Prop} (h : ZFM m) (A W S L R Q i : V) :
      ∃ T, ∀ c g, m c A → m g S → (edge m T c g ↔ liftedQ m A W S L R Q i c g) := by
    let φ : SetTheorySemisentence 8 :=
      “k A W S L R Q i. ∃ c g, !kpair.dfn k c g ∧
        ∃ b ∈ A, ∃ f ∈ S, !qForm c b L ∧ !qForm b f Q ∧
          (∀ y, !qForm i y g ↔ !qForm c y R) ∧
          ∀ j ∈ W, j ≠ i → ∀ y, !qForm j y g ↔ !qForm j y f”
    refine graphByCut h A S ![A,W,S,L,R,Q,i] φ _ fun k c g hk => ?_
    refine Iff.trans ?_ (pairCut h hk (liftedQ m A W S L R Q i))
    have he := qEval m
    unfold Eval at he
    unfold Eval φ liftedQ agrees sameAt
    simp only [ev_exs,ev_bexsMem,ev_and,ev_ballMem,ev_imp,ev_neg,ev_eq_op,ev_all,ev_iff,
      call3,tv_bvar,Matrix.cons_val,he]

  have sliceGraph {m : V → V → Prop} (h : ZFM m) (A W z o S L R f : V) :
      ∃ T, ∀ c g, m c A → m g S → (edge m T c g ↔ slicedQ m W z o L R f c g) := by
    let φ : SetTheorySemisentence 7 :=
      “k W z o L R f. ∃ c g, !kpair.dfn k c g ∧
        (∀ y, !qForm z y g ↔ !qForm c y L) ∧ (∀ y, !qForm o y g ↔ !qForm c y R) ∧
        ∀ j ∈ W, j ≠ z → j ≠ o → ∀ y, !qForm j y g ↔ !qForm j y f”
    refine graphByCut h A S ![W,z,o,L,R,f] φ _ fun k c g hk => ?_
    refine Iff.trans ?_ (pairCut h hk (slicedQ m W z o L R f))
    have he := qEval m
    unfold Eval at he
    unfold Eval φ slicedQ agrees sameAt
    simp only [ev_exs,ev_and,ev_ballMem,ev_imp,ev_neg,ev_eq_op,ev_all,ev_iff,
      call3,tv_bvar,Matrix.cons_val,he]

  have editOne {m : V → V → Prop} {A W S i x f : V} (h : ZFM m) (hs : ∀ g, m g S ↔ Func m W A g)
      (hf : m f S) (hi : m i W) (hx : m x A) :
      ∃ g, m g S ∧ edge m g i x ∧ ∀ j, m j W → j ≠ i → sameAt m g f j := by
    obtain ⟨g,hg,ht⟩ := assignment h hx (fun _ => (hs _).mp hf) (j := i)
    refine ⟨g,(hs _).mpr hg,(ht i hi x).mpr (Or.inl ⟨Or.inr rfl,rfl⟩),fun j hj hn y => ?_⟩
    exact (ht _ hj y).trans (by simp [edited,hi,hn])

  -- The laws on unary maps and predicates.
  let atmLaw (m : V → V → Prop) (A E F B : V) :=
    ∀ u, m u F → ∀ v, m v F →
      (∃ U, m U B ∧ ∀ b, m b A → (m b U ↔ ∃ x, edge m u b x ∧ edge m v b x)) ∧
      ∃ U, m U B ∧ ∀ b, m b A → (m b U ↔ ∃ x y, edge m u b x ∧ edge m v b y ∧ edge m E x y)

  let nandLaw (m : V → V → Prop) (A B : V) :=
    ∀ U, m U B → ∀ T, m T B → ∃ D, m D B ∧ ∀ b, m b A → (m b D ↔ ¬(m b U ∧ m b T))

  let projLaw (m : V → V → Prop) (A L B : V) :=
    ∀ U, m U B → ∃ D, m D B ∧ ∀ b, m b A → (m b D ↔ ∃ c, m c A ∧ m c U ∧ edge m L c b)

  let constLaw (m : V → V → Prop) (A F : V) :=
    ∀ x, m x A → ∃ u, m u F ∧ ∀ b, m b A → ∀ y, edge m u b y ↔ y = x

  let compLaw (m : V → V → Prop) (A L F : V) :=
    ∀ u, m u F → ∃ v, m v F ∧ ∀ c, m c A → ∀ b, m b A → edge m L c b →
      ∀ y, edge m v c y ↔ edge m u b y

  let ontoLaw (m : V → V → Prop) (A L R : V) :=
    ∀ b, m b A → ∀ x, m x A → ∃ c, m c A ∧ edge m L c b ∧ edge m R c x

  let binRel (m : V → V → Prop) (A L R U x y : V) :=
    ∃ c, m c A ∧ m c U ∧ edge m L c x ∧ edge m R c y

  let imgLaw (m : V → V → Prop) (A E L R B : V) :=
    ∀ U, m U B → (∀ x, m x A → ∃! y, m y A ∧ binRel m A L R U x y) →
      ∀ a, m a A → ∃ b, m b A ∧ ∀ y, m y A →
        (edge m E y b ↔ ∃ x, edge m E x a ∧ binRel m A L R U x y)

  let finiteLaws (m : V → V → Prop) (A E L R F B : V) :=
    (∀ p, m p E → productRel m A A p) ∧ Eval m ![A,E] stdF ∧
    Func m A A L ∧ Func m A A R ∧ m L F ∧ m R F ∧ ontoLaw m A L R ∧
    constLaw m A F ∧ compLaw m A L F ∧ atmLaw m A E F B ∧ nandLaw m A B ∧
    projLaw m A L B ∧ imgLaw m A E L R B

  -- Pullbacks commute with both atomic predicates and NAND.
  have atomRule {m : V → V → Prop} {A E W S F B C i j : V} (h : ZFM m) (hc : admissible m A W S F B C) (ha : atmLaw m A E F B)
      (hi : m i W) (hj : m j W) :
      (∃ X, m X C ∧ ∀ f, m f S → (m f X ↔ ∃ x, edge m f i x ∧ edge m f j x)) ∧
       ∃ X, m X C ∧ ∀ f, m f S → (m f X ↔ ∃ x y, edge m f i x ∧ edge m f j y ∧ edge m E x y) := by
    obtain ⟨X,hX⟩ := eqSet h S i j
    obtain ⟨Y,hY⟩ := relSet h S E i j
    constructor
    · refine ⟨X,(hc X).mpr ⟨fun f hx => ((hX f).mp hx).1,?_⟩,
        fun f hf => (hX f).trans (and_iff_right hf)⟩
      intro Q hQ
      obtain ⟨u,hu,he⟩ := hQ i hi
      obtain ⟨v,hv,hd⟩ := hQ j hj
      obtain ⟨U,hU,hb⟩ := (ha _ hu _ hv).1
      refine ⟨U,hU,fun b hba f hf hq => ?_⟩
      simp only [hX,hb b hba,hf,true_and,he b hba f hf hq,hd b hba f hf hq]
    · refine ⟨Y,(hc Y).mpr ⟨fun f hy => ((hY f).mp hy).1,?_⟩,
        fun f hf => (hY f).trans (and_iff_right hf)⟩
      intro Q hQ
      obtain ⟨u,hu,he⟩ := hQ i hi
      obtain ⟨v,hv,hd⟩ := hQ j hj
      obtain ⟨U,hU,hb⟩ := (ha _ hu _ hv).2
      refine ⟨U,hU,fun b hba f hf hq => ?_⟩
      simp only [hY,hb b hba,hf,true_and,he b hba f hf hq,hd b hba f hf hq]

  have nandRule {m : V → V → Prop} {A W S F B C : V} (h : ZFM m) (hc : admissible m A W S F B C) (hn : nandLaw m A B)
      {X Y : V} (hx : m X C) (hy : m Y C) :
      ∃ Z, m Z C ∧ ∀ f, m f S → (m f Z ↔ ¬(m f X ∧ m f Y)) := by
    obtain ⟨Z,hZ⟩ := nandSet h S X Y
    refine ⟨Z,(hc Z).mpr ⟨fun f hz => ((hZ f).mp hz).1,?_⟩,
      fun f hf => (hZ f).trans (and_iff_right hf)⟩
    intro Q hQ
    obtain ⟨U,hU,hu⟩ := ((hc _).mp hx).2 Q hQ
    obtain ⟨T,hT,ht⟩ := ((hc _).mp hy).2 Q hQ
    obtain ⟨D,hD,hd⟩ := hn _ hU _ hT
    refine ⟨D,hD,fun b hb f hf hq => ?_⟩
    rw [hZ,and_iff_right hf,hu b hb f hf hq,ht b hb f hf hq,hd b hb]

  -- A projected predicate is tested on both components of a pair.
  have liftTest {m : V → V → Prop} {A W S F L R i : V} (hR : m R F) (hcp : compLaw m A L F)
      {Q T : V} (hQ : test m A W S F Q)
      (hT : ∀ c g, m c A → m g S → (edge m T c g ↔ liftedQ m A W S L R Q i c g)) :
      test m A W S F T := by
    intro j hj
    by_cases eq : j = i
    · subst j
      exact ⟨R,hR,fun c hc g hg hq => by
        obtain ⟨_,_,_,_,_,_,hr,_⟩ := (hT c g hc hg).mp hq
        exact hr⟩
    obtain ⟨u,hu,he⟩ := hQ j hj
    obtain ⟨v,hv,hv'⟩ := hcp u hu
    refine ⟨v,hv,fun c hc g hg hq y => ?_⟩
    obtain ⟨b,hb,f,hf,hl,hq',_,hs⟩ := (hT c g hc hg).mp hq
    exact (hs j hj eq y).trans ((he b hb f hf hq' y).trans (hv' c hc b hb hl y).symm)

  have projectRule {m : V → V → Prop} {A W S F B C L R i : V} (h : ZFM m) (hs : ∀ g, m g S ↔ Func m W A g)
      (hc : admissible m A W S F B C) (hR : m R F) (hr : Func m A A R)
      (hp : projLaw m A L B) (hcp : compLaw m A L F) (ho : ontoLaw m A L R)
      {X : V} (hx : m X C) (hi : m i W) :
      ∃ Y, m Y C ∧ ∀ f, m f S → (m f Y ↔ cyl m W S X i f) := by
    obtain ⟨Y,hY⟩ := cylSet h W S X i
    refine ⟨Y,(hc Y).mpr ⟨fun f hy => ((hY f).mp hy).1,?_⟩,
      fun f hf => (hY f).trans (and_iff_right hf)⟩
    intro Q hQ
    obtain ⟨T,hT⟩ := liftGraph h A W S L R Q i
    obtain ⟨U,hU,hu⟩ := ((hc X).mp hx).2 T (liftTest hR hcp hQ hT)
    obtain ⟨D,hD,hd⟩ := hp U hU
    refine ⟨D,hD,fun b hb f hf hq => ?_⟩
    rw [hY,and_iff_right hf,hd b hb]
    constructor
    · rintro ⟨g,hxg,hg,hagree⟩
      obtain ⟨x,hx',_⟩ := ((hs _).mp hg).2 i hi
      obtain ⟨c,hcv,hl,hr'⟩ := ho b hb x (typed h ((hs _).mp hg) hx').2
      have ha : agrees m g i R c := fun y =>
        ⟨fun hy => (((hs _).mp hg).2 i hi).unique hx' hy ▸ hr',
         fun hy => (hr.2 c hcv).unique hr' hy ▸ hx'⟩
      exact ⟨c,hcv,(hu c hcv g hg ((hT _ _ hcv hg).mpr ⟨b,hb,f,hf,hl,hq,ha,hagree⟩)).mp hxg,hl⟩
    · rintro ⟨c,hcv,hcu,hl⟩
      obtain ⟨x,hr',_⟩ := hr.2 c hcv
      obtain ⟨g,hg,hx',hagree⟩ := editOne h hs hf hi (typed h hr hr').2
      have ha : agrees m g i R c := fun y =>
        ⟨fun hy => (((hs _).mp hg).2 i hi).unique hx' hy ▸ hr',
         fun hy => (hr.2 c hcv).unique hr' hy ▸ hx'⟩
      exact ⟨g,(hu c hcv g hg ((hT _ _ hcv hg).mpr ⟨b,hb,f,hf,hl,hq,ha,hagree⟩)).mpr hcu,hg,hagree⟩

  -- The first two coordinates encode a binary relation.
  have sliceTest {m : V → V → Prop} {A W z o S F L R f : V} (h : ZFM m) (hl : m L F) (hr : m R F) (hconst : constLaw m A F)
      (hf : Func m W A f) {Q : V}
      (hQ : ∀ c g, m c A → m g S → (edge m Q c g ↔ slicedQ m W z o L R f c g)) :
      test m A W S F Q := by
    intro j hj
    by_cases hz : j = z
    · subst j
      exact ⟨L,hl,fun c hc g hg hq => ((hQ c g hc hg).mp hq).1⟩
    by_cases ho : j = o
    · subst j
      exact ⟨R,hr,fun c hc g hg hq => ((hQ c g hc hg).mp hq).2.1⟩
    obtain ⟨x,hx,_⟩ := hf.2 j hj
    obtain ⟨u,hu,he⟩ := hconst x (typed h hf hx).2
    refine ⟨u,hu,fun c hc g hg hq y => ?_⟩
    have ha := ((hQ c g hc hg).mp hq).2.2 j hj hz ho y
    rw [ha,he c hc y]
    exact ⟨fun hy => (hf.2 j hj).unique hy hx,by rintro rfl; exact hx⟩

  have sliceCode {m : V → V → Prop} {A W z o S F B C L R X f : V} (h : ZFM m) (hs : ∀ g, m g S ↔ Func m W A g) (hi : IndexOK m W z o)
      (hc : admissible m A W S F B C) (hl : Func m A A L) (hr : Func m A A R)
      (hL : m L F) (hR : m R F) (honto : ontoLaw m A L R) (hconst : constLaw m A F)
      (hx : m X C) (hf : m f S) :
      ∃ U, m U B ∧ ∀ x y, sliced m W z o S X f x y ↔ binRel m A L R U x y := by
    obtain ⟨_,_,_,hz,ho,hne,_⟩ := hi
    obtain ⟨Q,hQ⟩ := sliceGraph h A W z o S L R f
    obtain ⟨U,hU,hu⟩ := ((hc _).mp hx).2 Q (sliceTest h hL hR hconst ((hs _).mp hf) hQ)
    refine ⟨U,hU,fun x y => ⟨?_,?_⟩⟩
    · rintro ⟨g,hgX,hg,hgx,hgy,hagree⟩
      have hgf := (hs _).mp hg
      obtain ⟨c,hcA,hcx,hcy⟩ := honto x (typed h hgf hgx).2 y (typed h hgf hgy).2
      have hl' : agrees m g z L c := fun v =>
        ⟨fun hv => (hgf.2 z hz).unique hgx hv ▸ hcx,fun hv => (hl.2 c hcA).unique hcx hv ▸ hgx⟩
      have hr' : agrees m g o R c := fun v =>
        ⟨fun hv => (hgf.2 o ho).unique hgy hv ▸ hcy,fun hv => (hr.2 c hcA).unique hcy hv ▸ hgy⟩
      exact ⟨c,hcA,(hu c hcA g hg ((hQ _ _ hcA hg).mpr ⟨hl',hr',hagree⟩)).mp hgX,hcx,hcy⟩
    · rintro ⟨c,hcA,hcU,hcx,hcy⟩
      obtain ⟨t,ht,htx,hta⟩ := editOne h hs hf hz (typed h hl hcx).2
      obtain ⟨g,hg,hgy,hga⟩ := editOne h hs ht ho (typed h hr hcy).2
      have hgx := (hga z hz hne x).mpr htx
      have hgf := (hs _).mp hg
      have hl' : agrees m g z L c := fun v =>
        ⟨fun hv => (hgf.2 z hz).unique hgx hv ▸ hcx,fun hv => (hl.2 c hcA).unique hcx hv ▸ hgx⟩
      have hr' : agrees m g o R c := fun v =>
        ⟨fun hv => (hgf.2 o ho).unique hgy hv ▸ hcy,fun hv => (hr.2 c hcA).unique hcy hv ▸ hgy⟩
      have hagree : ∀ j, m j W → j ≠ z → j ≠ o → sameAt m g f j :=
        fun j hj hjz hjo v => (hga j hj hjo v).trans (hta j hj hjz v)
      exact ⟨g,(hu c hcA g hg ((hQ _ _ hcA hg).mpr ⟨hl',hr',hagree⟩)).mpr hcU,hg,hgx,hgy,hagree⟩

  have modelByTests {m : V → V → Prop} {A E F B L R : V} (h : ZFM m) (laws : finiteLaws m A E L R F B) : ¬ Sat m noF := by
    obtain ⟨he,hz,hl,hr,hL,hR,ho,hk,hcp,ha,hn,hp,him⟩ := laws
    obtain ⟨W,z,o,hi⟩ := indexSet h
    obtain ⟨S,hS⟩ := funcSet h W A
    have hs := (funcEval h S W A).mp hS
    obtain ⟨C,hc⟩ := classSet h A W S F B
    refine refuteNo h hi he hs ⟨fun _ h1 _ h2 => atomRule h hc ha h1 h2,
      fun _ h1 _ h2 => nandRule h hc hn h1 h2,
      fun _ h1 _ h2 => projectRule h hs hc hR hr hp hcp ho h1 h2⟩ ?_ hz
    intro X hx f hf ht a haa
    obtain ⟨U,hU,hu⟩ := sliceCode h hs hi hc hl hr hL hR ho hk hx hf
    simp only [hu] at ht ⊢
    exact him U hU ht a haa

  rw [exNo.choose_spec]
  obtain ⟨A,E,L,R,F,B,hl⟩ := (exLaws.choose_spec m).mp hlaws
  exact modelByTests hZF hl

end C14Cert

namespace OMA.R_Constant14_c14_upper_bound_R2_H2_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver
open C14Cert
open scoped Classical

-- The table, natural numbers and proof system are from @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R1.H2.R1.H2.R1.H1.R1.lean#L27-L62 (via LTS Wiki)
/-- Glazer's 230-state machine. -/
lemma exTab : ∃ M : Machine (Fin 2) (Fin 230), M = fun q b =>
    let w := 0xe4f31e3f4de2f7de1f81c1e1d9fe6ddef51ddf6ddce75c8f21daf59d9f5da7f61b2e759ee4dd5d6993ef9bde99d2f3dd1eb9d0e15c7ed9cef35c7ee986d8dcbdcdcae1197f2596e55a7e75a6ed171b1a82db57ad35c5f1189845c4f0dc2eb1b6e99bdc319ca55bea0cb7ee956e4db8d695aebd62e593dd31b0d8d99ee180f09bdef5bce99afef13dd3077e5db6e65b9ee195edd9dea594d8db5ec5b4eb1b3c4d13e9962d351ce491b01d204c563d8d76e99b0ec556d69b0eadafd55abe79ac959abe6da8d695ad69a6c319ae21a6d895ad894ee9530461a4e8da2c4510285304c5102818289d46c7975c3164efdb7ed9bbd31a3a4d92e4514a418fe398dc558ac39102318bcf98acf949c9d012243fc7d0a0b565e61ade6dadee9c0eb183d156be09610a081d7180da108dfd2acf9280557ec557dce93bd217cded341e979de1aae6574e653dcf572c4d619c670dbd6ec6d005096ddb16bda151d496ada551da167cb566c5563d6941c4d60d7d2a175214c539d702a16d3ed495ad6558d5d56d5554d2d40c0353d49518e150c554fca51fd38e6d35e5d3136b1b0cdc940d29374c549870194c53ccdd48cf947d19100f53342c37c59368a045d111b10d33c410292c4048c30c65100fd3ecf5374613bce939ce11003519461368102442c35c3534c4524ccd0188f028c821c8120cc12fc552ecb52ccad2aca52809d26c9519c910048c0288816c853c4611fc791dc711b06920461010060285c1642c1f96c14c4d12c680a4400283c0dc390cc2d0a419028240401b028140280c0280400d7b >>> (10 * (2 * q.val + b.val)) % 1024
    some (if h : w / 4 % 231 < 230 then some ⟨_, h⟩ else none,
      .write (Fin.ofNat 2 (w / 2)) (if w % 2 = 0 then .left else .right)) := ⟨_, rfl⟩

/-- The natural numbers of a structure: the elements of each inductive set. -/
lemma exN : ∃ N : ∀ {V : Type}, (V → V → Prop) → V → Prop, ∀ {V : Type} (m : V → V → Prop) (x : V),
    N m x ↔ ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I :=
  ⟨fun m x => ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I, fun _ _ => Iff.rfl⟩

/-- The calculus. `g 0`, `g 1`, `g 2`, `g 3` are the codes of implication, membership, quantification and
equality, and `D` is the class of the derivable codes. Variables are arbitrary numbers. -/
lemma exCal : ∃ C : ∀ {W : Type}, (W → W → Prop) → (Fin 4 → W → W → W) → (W → Prop) → Prop,
    ∀ {W : Type} (lt : W → W → Prop) (g : Fin 4 → W → W → W) (D : W → Prop), C lt g D ↔
      ∃ o, (∀ x, ¬ lt x o) ∧
        (∀ i a b, (lt a (g i a b) ∧ lt b (g i a b)) ∨ (i = 0 ∧ a = o ∧ b = o ∧ g i a b = o)) ∧
        (∀ x, ∃ i a b, g i a b = x) ∧
        let im := g 0; let el := g 1; let al := g 2; let eq := g 3
        let f := el o o; let n := fun x => im x f
        let an := fun x y => n (im x (n y)); let ex := fun v x => n (al v (n x))
        D o ∧ ¬ D f ∧ (∀ a b, D (im a b) → D a → D b) ∧ (∀ a b, D b → D (al a b)) ∧
        (∀ a b, D (n (al a (n (eq a b))))) ∧
        (∀ a b c, D (im (al a (im b c)) (im (al a b) (al a c)))) ∧
        (∀ a b c, D (im (eq a b) (im (el c a) (el c b)))) ∧
        (∀ a b c, D (im (al a (al b c)) (al b (al a c)))) ∧
        (∀ a b c, D (im (eq c a) (im (el c b) (el a b)))) ∧
        (∀ a c, D (im (n (al a (n (al a c)))) c)) ∧
        (∀ a b c, D (im (eq c a) (im (eq c b) (eq a b)))) ∧
        (∀ a b c u, D (im (im (im c u) a) (im (im a c) (im b c)))) ∧
        ∀ a b c, c ≠ a → c ≠ b → D (an (ex c (an (im c (el b c)) (al b (im (el b c) (ex a (an c (al a (im (al c (im (el c a) (el c b)))
          (al b (im c (ex b (an c (el b c)))))))))))))
          (an (im (el a b) (al c (el a b))) (im (eq a b) (al c (eq a b))))) :=
  ⟨_, fun _ _ _ => Iff.rfl⟩

/-- The class model of the K schema. G consists of finitary relations
on the domain, with parameters. The unary and binary families have
codes in the ambient universe. This last condition allows separation
in that universe even when its natural numbers are nonstandard. -/
lemma exWorld : ∃ K : ∀ {V : Type}, (V → V → Prop) → Prop,
    ∀ {V : Type} (m : V → V → Prop), K m ↔
      let pair := fun (p x y : V) => exEv.choose m ![p,x,y] Empty.elim kpair.dfn
      ∃ A E : V, let D := {x // m x A}
      let R (x y : D) := ∃ p, m p E ∧ pair p x.val y.val
      Nonempty D ∧ (∀ x, ¬R x x) ∧
      ∃ G : ∀ n : ℕ, ((Fin n → D) → Prop) → Prop,
        (∀ n (i j : Fin n), G n (fun e => e i = e j) ∧ G n (fun e => R (e i) (e j))) ∧
        (∀ n (P Q : (Fin n → D) → Prop), G n P → G n Q → G n (fun e => ¬(P e ∧ Q e))) ∧
        (∀ n (P : (Fin (n + 1) → D) → Prop), G (n + 1) P →
          G n (fun e => ∃ x, P (x :> e))) ∧
        (∀ n k (P : (Fin n → D) → Prop), G n P → ∀ s : Fin n → Fin k ⊕ D,
          G k (fun e => P (fun i => Sum.elim e id (s i)))) ∧
        (∃ B, ∀ P, G 1 P ↔ ∃ u, m u B ∧ ∀ x : D, P ![x] ↔ m x.val u) ∧
        (∃ F, ∀ P, G 2 P ↔ ∃ u, m u F ∧ ∀ x y : D, P ![x,y] ↔ ∃ p, m p u ∧ pair p x.val y.val) ∧
        ∀ P, G 2 P → ∀ a b : D, let F := fun x y => P ![x,y]
          ∃ C, (F a b → R b C) ∧ ∀ u, R u C → (∃ x, F x u) ∧
            ∀ x, (∀ z, R z x → R z u) → ∀ y, F x y → ∃ z, F x z ∧ R z C :=
  ⟨_, fun _ => Iff.rfl⟩


-- Credit: @treybeathard-jpg
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.lean (via LTS Wiki)
section Helpers

lemma zfc_soundness_zfset :
    ∃ tr : ∀ (m : ℕ), (Fin m → ZFSet.{0}) → FFL.FirstOrder.Semisentence ℒₛₑₜ m → Prop,
      (∀ m e, tr m e .verum ↔ True) ∧
      (∀ m e, tr m e .falsum ↔ False) ∧
      (∀ m e (v : Fin 2 → FFL.FirstOrder.Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
        v 0 = FFL.FirstOrder.Semiterm.bvar i → v 1 = FFL.FirstOrder.Semiterm.bvar j →
        (tr m e (.rel .eq v) ↔ e i = e j)) ∧
      (∀ m e (v : Fin 2 → FFL.FirstOrder.Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
        v 0 = FFL.FirstOrder.Semiterm.bvar i → v 1 = FFL.FirstOrder.Semiterm.bvar j →
        (tr m e (.rel .mem v) ↔ e i ∈ e j)) ∧
      (∀ m e (v : Fin 2 → FFL.FirstOrder.Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
        v 0 = FFL.FirstOrder.Semiterm.bvar i → v 1 = FFL.FirstOrder.Semiterm.bvar j →
        (tr m e (.nrel .eq v) ↔ e i ≠ e j)) ∧
      (∀ m e (v : Fin 2 → FFL.FirstOrder.Semiterm ℒₛₑₜ Empty m) (i j : Fin m),
        v 0 = FFL.FirstOrder.Semiterm.bvar i → v 1 = FFL.FirstOrder.Semiterm.bvar j →
        (tr m e (.nrel .mem v) ↔ e i ∉ e j)) ∧
      (∀ m e φ ψ, tr m e (.and φ ψ) ↔ tr m e φ ∧ tr m e ψ) ∧
      (∀ m e φ ψ, tr m e (.or φ ψ) ↔ tr m e φ ∨ tr m e ψ) ∧
      (∀ m e φ, tr m e (.all φ) ↔ ∀ x : ZFSet.{0}, tr (m + 1) (Matrix.vecCons x e) φ) ∧
      (∀ m e φ, tr m e (.exs φ) ↔ ∃ x : ZFSet.{0}, tr (m + 1) (Matrix.vecCons x e) φ) ∧
      (∀ σ : FFL.FirstOrder.Sentence ℒₛₑₜ,
        FFL.Entailment.Provable 𝗭𝗙𝗖 σ → tr 0 Fin.elim0 σ) := by
  let evalT : ∀ {ξ : Type} {m : ℕ},
      (Fin m → ZFSet.{0}) → (ξ → ZFSet.{0}) → Semiterm ℒₛₑₜ ξ m → ZFSet.{0} :=
    fun b f t =>
      match t with
      | .bvar i => b i
      | .fvar x => f x
      | .func fn _ => Empty.elim fn
  let evalRel : ∀ {k : ℕ}, Language.Set.Rel k → (Fin k → ZFSet.{0}) → Prop :=
    fun r v =>
      match r with
      | .eq => v 0 = v 1
      | .mem => v 0 ∈ v 1
  let evalF : ∀ {ξ : Type} {m : ℕ},
      (Fin m → ZFSet.{0}) → (ξ → ZFSet.{0}) → Semiformula ℒₛₑₜ ξ m → Prop :=
    fun {ξ} {m} b f φ =>
      @Semiformula.rec ℒₛₑₜ ξ
        (fun n _ => (Fin n → ZFSet.{0}) → (ξ → ZFSet.{0}) → Prop)
        (fun _ _ => True)
        (fun _ _ => False)
        (fun r v b f => evalRel r (fun i => evalT b f (v i)))
        (fun r v b f => ¬ evalRel r (fun i => evalT b f (v i)))
        (fun _ _ ihφ ihψ b f => ihφ b f ∧ ihψ b f)
        (fun _ _ ihφ ihψ b f => ihφ b f ∨ ihψ b f)
        (fun _ ihφ b f => ∀ x : ZFSet.{0}, ihφ (Matrix.vecCons x b) f)
        (fun _ ihφ b f => ∃ x : ZFSet.{0}, ihφ (Matrix.vecCons x b) f)
        m φ b f
  have evalT_bvar : ∀ {ξ : Type} {m : ℕ} (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}) (i : Fin m),
      evalT b f (.bvar i) = b i := fun _ _ _ => rfl
  have evalF_verum : ∀ {ξ : Type} {m : ℕ} (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}),
      evalF b f (⊤ : Semiformula ℒₛₑₜ ξ m) ↔ True := fun _ _ => Iff.rfl
  have evalF_and : ∀ {ξ : Type} {m : ℕ} (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0})
      (φ ψ : Semiformula ℒₛₑₜ ξ m),
      evalF b f (φ ⋏ ψ) ↔ evalF b f φ ∧ evalF b f ψ := fun _ _ _ _ => Iff.rfl
  have evalF_or : ∀ {ξ : Type} {m : ℕ} (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0})
      (φ ψ : Semiformula ℒₛₑₜ ξ m),
      evalF b f (φ ⋎ ψ) ↔ evalF b f φ ∨ evalF b f ψ := fun _ _ _ _ => Iff.rfl
  have evalF_all : ∀ {ξ : Type} {m : ℕ} (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0})
      (φ : Semiformula ℒₛₑₜ ξ (m + 1)),
      evalF b f (∀¹ φ) ↔ ∀ x : ZFSet.{0}, evalF (Matrix.vecCons x b) f φ := fun _ _ _ => Iff.rfl
  have evalF_exs : ∀ {ξ : Type} {m : ℕ} (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0})
      (φ : Semiformula ℒₛₑₜ ξ (m + 1)),
      evalF b f (∃¹ φ) ↔ ∃ x : ZFSet.{0}, evalF (Matrix.vecCons x b) f φ := fun _ _ _ => Iff.rfl
  have evalT_rew : ∀ {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
      (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁)
      (b₂ : Fin n₂ → ZFSet.{0}) (f₂ : ξ₂ → ZFSet.{0}),
      evalT b₂ f₂ (ω t) =
        evalT (fun i => evalT b₂ f₂ (ω (.bvar i))) (fun x => evalT b₂ f₂ (ω (.fvar x))) t := by
    intro ξ₁ ξ₂ n₁ n₂ ω t b₂ f₂
    cases t with
    | bvar i => rfl
    | fvar x => rfl
    | func fn _ => exact Empty.elim fn
  have evalT_bShift : ∀ {ξ : Type} {m : ℕ} (t : Semiterm ℒₛₑₜ ξ m)
      (x : ZFSet.{0}) (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}),
      evalT (Matrix.vecCons x b) f (Rew.bShift t) = evalT b f t := by
    intro ξ m t x b f
    cases t with
    | bvar i => rfl
    | fvar y => rfl
    | func fn _ => exact Empty.elim fn
  have evalF_rewAux : ∀ {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
      (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁)
      (b₂ : Fin n₂ → ZFSet.{0}) (f₂ : ξ₂ → ZFSet.{0}),
      evalF b₂ f₂ (Semiformula.rewAux ω φ) ↔
        evalF (fun i => evalT b₂ f₂ (ω (.bvar i))) (fun x => evalT b₂ f₂ (ω (.fvar x))) φ := by
    intro ξ₁ ξ₂ n₁ n₂ ω φ
    induction φ generalizing n₂ with
    | verum => intro _ _; exact Iff.rfl
    | falsum => intro _ _; exact Iff.rfl
    | rel r v =>
      intro b₂ f₂
      have hv : (fun i => evalT b₂ f₂ (ω (v i))) =
          (fun i => evalT (fun j => evalT b₂ f₂ (ω (.bvar j)))
            (fun x => evalT b₂ f₂ (ω (.fvar x))) (v i)) :=
        funext fun i => evalT_rew ω (v i) b₂ f₂
      change evalRel r (fun i => evalT b₂ f₂ (ω (v i))) ↔ _
      rw [hv]
    | nrel r v =>
      intro b₂ f₂
      have hv : (fun i => evalT b₂ f₂ (ω (v i))) =
          (fun i => evalT (fun j => evalT b₂ f₂ (ω (.bvar j)))
            (fun x => evalT b₂ f₂ (ω (.fvar x))) (v i)) :=
        funext fun i => evalT_rew ω (v i) b₂ f₂
      change ¬ evalRel r (fun i => evalT b₂ f₂ (ω (v i))) ↔ _
      rw [hv]
    | and φ ψ ihφ ihψ =>
      intro b₂ f₂
      exact and_congr (ihφ ω b₂ f₂) (ihψ ω b₂ f₂)
    | or φ ψ ihφ ihψ =>
      intro b₂ f₂
      exact or_congr (ihφ ω b₂ f₂) (ihψ ω b₂ f₂)
    | all φ ih =>
      intro b₂ f₂
      refine forall_congr' fun x => ?_
      refine (ih ω.q (Matrix.vecCons x b₂) f₂).trans ?_
      have hb : (fun i => evalT (Matrix.vecCons x b₂) f₂ (ω.q (.bvar i))) =
          Matrix.vecCons x (fun i => evalT b₂ f₂ (ω (.bvar i))) := by
        funext i
        refine Fin.cases rfl (fun j => evalT_bShift (ω (.bvar j)) x b₂ f₂) i
      have hf : (fun y => evalT (Matrix.vecCons x b₂) f₂ (ω.q (.fvar y))) =
          (fun y => evalT b₂ f₂ (ω (.fvar y))) := by
        funext y
        exact evalT_bShift (ω (.fvar y)) x b₂ f₂
      rw [hb, hf]
    | exs φ ih =>
      intro b₂ f₂
      refine exists_congr fun x => ?_
      refine (ih ω.q (Matrix.vecCons x b₂) f₂).trans ?_
      have hb : (fun i => evalT (Matrix.vecCons x b₂) f₂ (ω.q (.bvar i))) =
          Matrix.vecCons x (fun i => evalT b₂ f₂ (ω (.bvar i))) := by
        funext i
        refine Fin.cases rfl (fun j => evalT_bShift (ω (.bvar j)) x b₂ f₂) i
      have hf : (fun y => evalT (Matrix.vecCons x b₂) f₂ (ω.q (.fvar y))) =
          (fun y => evalT b₂ f₂ (ω (.fvar y))) := by
        funext y
        exact evalT_bShift (ω (.fvar y)) x b₂ f₂
      rw [hb, hf]
  have evalF_app : ∀ {ξ₁ ξ₂ : Type} {n₁ n₂ : ℕ}
      (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁)
      (b₂ : Fin n₂ → ZFSet.{0}) (f₂ : ξ₂ → ZFSet.{0}),
      evalF b₂ f₂ (ω ▹ φ) ↔
        evalF (fun i => evalT b₂ f₂ (ω (.bvar i))) (fun x => evalT b₂ f₂ (ω (.fvar x))) φ :=
    fun ω φ b₂ f₂ => evalF_rewAux ω φ b₂ f₂
  have evalF_subst : ∀ {ξ : Type} {n₁ n₂ : ℕ}
      (φ : Semiformula ℒₛₑₜ ξ n₁) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
      (b : Fin n₂ → ZFSet.{0}) (f : ξ → ZFSet.{0}),
      evalF b f (φ ⇜ v) ↔ evalF (fun i => evalT b f (v i)) f φ :=
    fun φ v b f => evalF_rewAux (Rew.subst v) φ b f
  have evalF_neg : ∀ {ξ : Type} {m : ℕ}
      (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}) (φ : Semiformula ℒₛₑₜ ξ m),
      evalF b f (∼φ) ↔ ¬ evalF b f φ := by
    intro ξ m b f φ
    induction φ with
    | verum => exact not_true.symm
    | falsum => exact not_false_iff.symm
    | rel r v => exact Iff.rfl
    | nrel r v => exact not_not.symm
    | and φ ψ ihφ ihψ =>
      exact (or_congr (ihφ b) (ihψ b)).trans not_and_or.symm
    | or φ ψ ihφ ihψ =>
      exact (and_congr (ihφ b) (ihψ b)).trans not_or.symm
    | all φ ih =>
      exact (exists_congr fun x => ih (Matrix.vecCons x b)).trans not_forall.symm
    | exs φ ih =>
      exact (forall_congr' fun x => ih (Matrix.vecCons x b)).trans not_exists.symm
  have evalF_imp : ∀ {ξ : Type} {m : ℕ}
      (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}) (φ ψ : Semiformula ℒₛₑₜ ξ m),
      evalF b f (φ 🡒 ψ) ↔ (evalF b f φ → evalF b f ψ) := by
    intro ξ m b f φ ψ
    change evalF b f ((∼φ) ⋎ ψ) ↔ _
    rw [evalF_or, evalF_neg, imp_iff_not_or]
  have evalF_iff : ∀ {ξ : Type} {m : ℕ}
      (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}) (φ ψ : Semiformula ℒₛₑₜ ξ m),
      evalF b f (φ 🡘 ψ) ↔ (evalF b f φ ↔ evalF b f ψ) := by
    intro ξ m b f φ ψ
    change evalF b f ((φ 🡒 ψ) ⋏ (ψ 🡒 φ)) ↔ _
    rw [evalF_and, evalF_imp, evalF_imp]
    exact iff_iff_implies_and_implies.symm
  have evalF_eq : ∀ {ξ : Type} {m : ℕ}
      (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}) (t u : Semiterm ℒₛₑₜ ξ m),
      evalF b f (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![t, u]) ↔
        evalT b f t = evalT b f u := by
    intro ξ m b f t u
    unfold Semiformula.Operator.operator
    rw [evalF_subst, evalF_app]
    exact Iff.rfl
  have evalF_mem : ∀ {ξ : Type} {m : ℕ}
      (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}) (t u : Semiterm ℒₛₑₜ ξ m),
      evalF b f (Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![t, u]) ↔
        evalT b f t ∈ evalT b f u := by
    intro ξ m b f t u
    unfold Semiformula.Operator.operator
    rw [evalF_subst, evalF_app]
    exact Iff.rfl
  have evalF_ballMem : ∀ {ξ : Type} {m : ℕ}
      (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0})
      (t : Semiterm ℒₛₑₜ ξ m) (φ : Semiformula ℒₛₑₜ ξ (m + 1)),
      evalF b f (Semiformula.ballMem t φ) ↔
        ∀ x ∈ evalT b f t, evalF (Matrix.vecCons x b) f φ := by
    intro ξ m b f t φ
    unfold Semiformula.ballMem ball
    rw [evalF_all]
    refine forall_congr' fun x => ?_
    rw [evalF_imp, evalF_mem, evalT_bShift t x b f]
    exact Iff.rfl
  have evalF_bexsMem : ∀ {ξ : Type} {m : ℕ}
      (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0})
      (t : Semiterm ℒₛₑₜ ξ m) (φ : Semiformula ℒₛₑₜ ξ (m + 1)),
      evalF b f (Semiformula.bexsMem t φ) ↔
        ∃ x ∈ evalT b f t, evalF (Matrix.vecCons x b) f φ := by
    intro ξ m b f t φ
    unfold Semiformula.bexsMem bexs
    rw [evalF_exs]
    refine exists_congr fun x => ?_
    rw [evalF_and, evalF_mem, evalT_bShift t x b f]
    exact Iff.rfl
  have evalF_existsUnique : ∀ {ξ : Type} {m : ℕ}
      (b : Fin m → ZFSet.{0}) (f : ξ → ZFSet.{0}) (φ : Semiformula ℒₛₑₜ ξ (m + 1)),
      evalF b f (∃¹! φ) ↔ ∃! y : ZFSet.{0}, evalF (Matrix.vecCons y b) f φ := by
    intro ξ m b f φ
    unfold Semiformula.existsUnique
    rw [evalF_exs]
    refine exists_congr fun y => ?_
    rw [evalF_and, evalF_subst, evalF_all]
    have h1 : (fun i : Fin (m + 1) =>
        evalT (Matrix.vecCons y b) f
          (Matrix.vecCons (.bvar 0) (fun x : Fin m => .bvar (BinderNotation.finSuccItr x 1)) i)) =
        Matrix.vecCons y b := by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    rw [h1]
    refine and_congr Iff.rfl (forall_congr' fun z => ?_)
    rw [evalF_imp, evalF_subst, evalF_eq]
    have h2 : (fun i : Fin (m + 1) =>
        evalT (Matrix.vecCons z (Matrix.vecCons y b)) f
          (Matrix.vecCons (.bvar 0) (fun x : Fin m => .bvar (BinderNotation.finSuccItr x 2)) i)) =
        Matrix.vecCons z b := by
      funext i
      refine Fin.cases rfl (fun j => rfl) i
    rw [h2]
    exact Iff.rfl
  have evalF_isSubsetOf : ∀ {m : ℕ} (b : Fin m → ZFSet.{0})
      (t u : Semiterm ℒₛₑₜ Empty m),
      evalF b Empty.elim (isSubsetOf ⇜ ![t, u]) ↔ evalT b Empty.elim t ⊆ evalT b Empty.elim u := by
    intro m b t u
    rw [evalF_subst]
    unfold isSubsetOf
    rw [evalF_ballMem]
    refine forall_congr' fun z => imp_congr Iff.rfl ?_
    rw [evalF_mem]
    exact Iff.rfl
  have evalF_isEmpty : ∀ {m : ℕ} (b : Fin m → ZFSet.{0})
      (t : Semiterm ℒₛₑₜ Empty m),
      evalF b Empty.elim (isEmpty ⇜ ![t]) ↔ ∀ y : ZFSet.{0}, y ∉ evalT b Empty.elim t := by
    intro m b t
    rw [evalF_subst]
    unfold isEmpty
    rw [evalF_all]
    refine forall_congr' fun y => ?_
    rw [evalF_neg, evalF_mem]
    exact Iff.rfl
  have evalF_isNonempty : ∀ {m : ℕ} (b : Fin m → ZFSet.{0})
      (t : Semiterm ℒₛₑₜ Empty m),
      evalF b Empty.elim (isNonempty ⇜ ![t]) ↔ ∃ y : ZFSet.{0}, y ∈ evalT b Empty.elim t := by
    intro m b t
    rw [evalF_subst]
    unfold isNonempty
    rw [evalF_exs]
    refine exists_congr fun y => ?_
    rw [evalF_mem]
    exact Iff.rfl
  have evalF_isSucc : ∀ {m : ℕ} (b : Fin m → ZFSet.{0})
      (t u : Semiterm ℒₛₑₜ Empty m),
      evalF b Empty.elim (isSucc ⇜ ![t, u]) ↔
        ∀ z : ZFSet.{0}, z ∈ evalT b Empty.elim t ↔
          z = evalT b Empty.elim u ∨ z ∈ evalT b Empty.elim u := by
    intro m b t u
    rw [evalF_subst]
    unfold isSucc
    rw [evalF_all]
    refine forall_congr' fun z => ?_
    rw [evalF_iff, evalF_mem, evalF_or, evalF_eq, evalF_mem]
    exact Iff.rfl
  have evalT_toEmpty : ∀ {m : ℕ} (t : Semiterm ℒₛₑₜ ℕ m) (ht : t.freeVariables = ∅)
      (b : Fin m → ZFSet.{0}) (f : ℕ → ZFSet.{0}),
      evalT b Empty.elim (t.toEmpty ht) = evalT b f t := by
    intro m t ht b f
    cases t with
    | bvar i => rfl
    | fvar x => exact False.elim (by simp [Semiterm.freeVariables] at ht)
    | func fn _ => exact Empty.elim fn
  have evalF_toEmpty : ∀ {m : ℕ} (φ : Semiproposition ℒₛₑₜ m) (h : φ.freeVariables = ∅)
      (b : Fin m → ZFSet.{0}) (f : ℕ → ZFSet.{0}),
      evalF b Empty.elim (φ.toEmpty h) ↔ evalF b f φ := by
    intro m φ
    induction φ with
    | verum => intro _ _ _; exact Iff.rfl
    | falsum => intro _ _ _; exact Iff.rfl
    | rel r v =>
      intro h b f
      have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
        Finset.subset_empty.mp
          (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
      have hv : (fun i => evalT b Empty.elim ((v i).toEmpty (hvi i))) =
          (fun i => evalT b f (v i)) :=
        funext fun i => evalT_toEmpty (v i) (hvi i) b f
      change evalRel r (fun i => evalT b Empty.elim ((v i).toEmpty (hvi i))) ↔ _
      rw [hv]
    | nrel r v =>
      intro h b f
      have hvi : ∀ i, (v i).freeVariables = ∅ := fun i =>
        Finset.subset_empty.mp
          (h ▸ Finset.subset_biUnion_of_mem (fun j => (v j).freeVariables) (Finset.mem_univ i))
      have hv : (fun i => evalT b Empty.elim ((v i).toEmpty (hvi i))) =
          (fun i => evalT b f (v i)) :=
        funext fun i => evalT_toEmpty (v i) (hvi i) b f
      change ¬ evalRel r (fun i => evalT b Empty.elim ((v i).toEmpty (hvi i))) ↔ _
      rw [hv]
    | and φ ψ ihφ ihψ =>
      intro h b f
      exact and_congr (ihφ (Finset.union_eq_empty.mp h).1 b f)
        (ihψ (Finset.union_eq_empty.mp h).2 b f)
    | or φ ψ ihφ ihψ =>
      intro h b f
      exact or_congr (ihφ (Finset.union_eq_empty.mp h).1 b f)
        (ihψ (Finset.union_eq_empty.mp h).2 b f)
    | all φ ih =>
      intro h b f
      exact forall_congr' fun x => ih h (Matrix.vecCons x b) f
    | exs φ ih =>
      intro h b f
      exact exists_congr fun x => ih h (Matrix.vecCons x b) f
  have evalF_allClosure : ∀ {ξ : Type} {k : ℕ}
      (φ : Semiformula ℒₛₑₜ ξ k) (f : ξ → ZFSet.{0}),
      (∀ b : Fin k → ZFSet.{0}, evalF b f φ) → evalF Fin.elim0 f (∀¹* φ) := by
    intro ξ k
    induction k with
    | zero =>
      intro φ f h
      exact h Fin.elim0
    | succ k ih =>
      intro φ f h
      exact ih (∀¹ φ) f fun b x => h (Matrix.vecCons x b)
  have evalF_univCl : ∀ (φ : Proposition ℒₛₑₜ),
      (∀ f : ℕ → ZFSet.{0}, evalF Fin.elim0 f φ) → evalF Fin.elim0 Empty.elim φ.univCl := by
    intro φ h
    unfold Semiformula.univCl
    rw [evalF_toEmpty (f := fun _ => ∅)]
    unfold Semiformula.univCl'
    refine evalF_allClosure _ (fun _ => ∅) fun b => ?_
    rw [evalF_app]
    have hb0 : (fun i : Fin 0 => evalT b (fun _ => ∅) (Rew.fixitr 0 φ.fvSup (.bvar i))) =
        Fin.elim0 := funext fun i => i.elim0
    rw [hb0]
    exact h _
  have derivation_sound : ∀ {Γ : Sequent ℒₛₑₜ}, Derivation Γ →
      ∀ f : ℕ → ZFSet.{0}, ∃ φ ∈ Γ, evalF Fin.elim0 f φ := by
    intro Γ d
    induction d with
    | identity r v =>
      intro f
      by_cases h : evalRel r (fun i => evalT Fin.elim0 f (v i))
      · exact ⟨.rel r v, by simp [Multiset.atom], h⟩
      · exact ⟨.nrel r v, by simp [Multiset.atom], h⟩
    | @cut Γ φ Δ _ _ ih₁ ih₂ =>
      intro f
      obtain ⟨ψ, hψ, hvψ⟩ := ih₁ f
      rcases Multiset.mem_add.mp hψ with hψΓ | hψφ
      · exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hψΓ), hvψ⟩
      · have heq : ψ = φ := by simpa [Multiset.atom] using hψφ
        rw [heq] at hvψ
        obtain ⟨χ, hχ, hvχ⟩ := ih₂ f
        rcases Multiset.mem_add.mp hχ with hχΔ | hχnφ
        · exact ⟨χ, Multiset.mem_add.mpr (Or.inr hχΔ), hvχ⟩
        · have heq2 : χ = ∼φ := by simpa [Multiset.atom] using hχnφ
          rw [heq2] at hvχ
          exact ((evalF_neg Fin.elim0 f φ).mp hvχ hvψ).elim
    | contraction _ hsub ih =>
      intro f
      obtain ⟨ψ, hψ, hvψ⟩ := ih f
      exact ⟨ψ, hsub hψ, hvψ⟩
    | verum =>
      intro _
      exact ⟨⊤, by simp [Multiset.atom], trivial⟩
    | @or Γ φ ψ _ ih =>
      intro f
      obtain ⟨χ, hχ, hvχ⟩ := ih f
      rcases Multiset.mem_add.mp hχ with hχΓ | hχpair
      · exact ⟨χ, Multiset.mem_add.mpr (Or.inl hχΓ), hvχ⟩
      · have hor_mem : χ = φ ∨ χ = ψ := by simpa [Multiset.atom] using hχpair
        rcases hor_mem with h1 | h2
        · rw [h1] at hvχ
          exact ⟨φ ⋎ ψ, Multiset.mem_add.mpr (Or.inr (by simp [Multiset.atom])), Or.inl hvχ⟩
        · rw [h2] at hvχ
          exact ⟨φ ⋎ ψ, Multiset.mem_add.mpr (Or.inr (by simp [Multiset.atom])), Or.inr hvχ⟩
    | @and Γ φ ψ _ _ ih₁ ih₂ =>
      intro f
      obtain ⟨χ₁, hχ₁, hv₁⟩ := ih₁ f
      rcases Multiset.mem_add.mp hχ₁ with hχ₁Γ | hχ₁φ
      · exact ⟨χ₁, Multiset.mem_add.mpr (Or.inl hχ₁Γ), hv₁⟩
      · have heq₁ : χ₁ = φ := by simpa [Multiset.atom] using hχ₁φ
        rw [heq₁] at hv₁
        obtain ⟨χ₂, hχ₂, hv₂⟩ := ih₂ f
        rcases Multiset.mem_add.mp hχ₂ with hχ₂Γ | hχ₂ψ
        · exact ⟨χ₂, Multiset.mem_add.mpr (Or.inl hχ₂Γ), hv₂⟩
        · have heq₂ : χ₂ = ψ := by simpa [Multiset.atom] using hχ₂ψ
          rw [heq₂] at hv₂
          exact ⟨φ ⋏ ψ, Multiset.mem_add.mpr (Or.inr (by simp [Multiset.atom])), ⟨hv₁, hv₂⟩⟩
    | @all Γ φ _ ih =>
      intro f
      by_cases hΓ : ∃ ψ ∈ Γ, evalF Fin.elim0 f ψ
      · obtain ⟨ψ, hψΓ, hvψ⟩ := hΓ
        exact ⟨ψ, Multiset.mem_add.mpr (Or.inl hψΓ), hvψ⟩
      · refine ⟨∀¹ φ, Multiset.mem_add.mpr (Or.inr (by simp [Multiset.atom])), ?_⟩
        rw [evalF_all]
        intro x
        let f' : ℕ → ZFSet.{0} := fun
          | 0 => x
          | m + 1 => f m
        obtain ⟨χ, hχ, hvχ⟩ := ih f'
        rcases Multiset.mem_add.mp hχ with hχs | hχf
        · obtain ⟨ψ, hψΓ, rfl⟩ := Multiset.mem_map.mp hχs
          have hsh : evalF Fin.elim0 f' (Rewriting.shift ψ) ↔ evalF Fin.elim0 f ψ := by
            rw [evalF_app]
            have hb0 : (fun i : Fin 0 => evalT Fin.elim0 f' (Rew.shift (.bvar i))) = Fin.elim0 :=
              funext fun i => i.elim0
            have hf0 : (fun m : ℕ => evalT Fin.elim0 f' (Rew.shift (.fvar m))) = f := by
              funext m; rfl
            rw [hb0, hf0]
          exact (hΓ ⟨ψ, hψΓ, hsh.mp hvχ⟩).elim
        · have heq : χ = φ.free := by simpa [Multiset.atom] using hχf
          subst heq
          rw [evalF_app] at hvχ
          have hb1 : (fun i : Fin 1 => evalT Fin.elim0 f' (Rew.free (.bvar i))) =
              Matrix.vecCons x Fin.elim0 := by
            funext i
            refine Fin.cases rfl (fun j => j.elim0) i
          have hf1 : (fun m : ℕ => evalT Fin.elim0 f' (Rew.free (.fvar m))) = f := by
            funext m; rfl
          rwa [hb1, hf1] at hvχ
    | @exs Γ φ t _ ih =>
      intro f
      obtain ⟨χ, hχ, hvχ⟩ := ih f
      rcases Multiset.mem_add.mp hχ with hχΓ | hχt
      · exact ⟨χ, Multiset.mem_add.mpr (Or.inl hχΓ), hvχ⟩
      · have heq : χ = φ/[t] := by simpa [Multiset.atom] using hχt
        subst heq
        refine ⟨∃¹ φ, Multiset.mem_add.mpr (Or.inr (by simp [Multiset.atom])), ?_⟩
        rw [evalF_exs]
        refine ⟨evalT Fin.elim0 f t, ?_⟩
        rw [evalF_subst] at hvχ
        have hb1 : (fun i : Fin 1 => evalT Fin.elim0 f (![t] i)) =
            Matrix.vecCons (evalT Fin.elim0 f t) Fin.elim0 := by
          funext i
          refine Fin.cases rfl (fun j => j.elim0) i
        rwa [hb1] at hvχ
  have zfc_axioms_valid : ∀ ψ ∈ 𝗭𝗙𝗖, evalF Fin.elim0 Empty.elim ψ := by
    intro ψ hψ
    rcases hψ with hZF | hAC
    · cases hZF with
      | axiom_of_equality φ hEQ =>
        cases hEQ with
        | refl =>
          unfold Theory.Eq.refl
          rw [evalF_all]
          intro x
          rw [evalF_eq]
        | symm =>
          unfold Theory.Eq.symm
          rw [evalF_all]
          intro x
          rw [evalF_all]
          intro y
          rw [evalF_imp, evalF_eq, evalF_eq]
          exact Eq.symm
        | trans =>
          unfold Theory.Eq.trans
          rw [evalF_all]
          intro x
          rw [evalF_all]
          intro y
          rw [evalF_all]
          intro z
          rw [evalF_imp, evalF_imp, evalF_eq, evalF_eq, evalF_eq]
          exact Eq.trans
        | funcExt fn =>
          exact Empty.elim fn
        | relExt r =>
          unfold Theory.Eq.relExt
          refine evalF_allClosure _ Empty.elim fun b => ?_
          cases r with
          | eq =>
            rw [evalF_imp, evalF_imp]
            intro hconj hrel
            simp only [Matrix.conj, Matrix.vecTail, Function.comp_apply, evalF_and, evalF_verum,
              evalF_eq, evalT_bvar] at hconj
            change b ((0 : Fin 2).addCast 2) = b ((1 : Fin 2).addCast 2) at hrel
            change b ((0 : Fin 2).addNat 2) = b ((1 : Fin 2).addNat 2)
            exact hconj.1.symm.trans (hrel.trans hconj.2.1)
          | mem =>
            rw [evalF_imp, evalF_imp]
            intro hconj hrel
            simp only [Matrix.conj, Matrix.vecTail, Function.comp_apply, evalF_and, evalF_verum,
              evalF_eq, evalT_bvar] at hconj
            change b ((0 : Fin 2).addCast 2) ∈ b ((Fin.succ 0 : Fin 2).addCast 2) at hrel
            change b ((0 : Fin 2).addNat 2) ∈ b ((Fin.succ 0 : Fin 2).addNat 2)
            rwa [← hconj.1, ← hconj.2.1]
      | axiom_of_empty_set =>
        unfold Axiom.empty
        rw [evalF_exs]
        refine ⟨∅, ?_⟩
        rw [evalF_all]
        intro y
        rw [evalF_neg, evalF_mem]
        exact ZFSet.notMem_empty y
      | axiom_of_extentionality =>
        unfold Axiom.extentionality
        rw [evalF_all]
        intro x
        rw [evalF_all]
        intro y
        rw [evalF_iff, evalF_eq, evalF_all]
        refine ZFSet.ext_iff.trans (forall_congr' fun z => ?_)
        rw [evalF_iff, evalF_mem, evalF_mem]
        exact Iff.rfl
      | axiom_of_pairing =>
        unfold Axiom.pairing
        rw [evalF_all]
        intro x
        rw [evalF_all]
        intro y
        rw [evalF_exs]
        refine ⟨{x, y}, ?_⟩
        rw [evalF_all]
        intro w
        rw [evalF_iff, evalF_mem, evalF_or, evalF_eq, evalF_eq]
        exact ZFSet.mem_pair
      | axiom_of_union =>
        unfold Axiom.union
        rw [evalF_all]
        intro x
        rw [evalF_exs]
        refine ⟨ZFSet.sUnion x, ?_⟩
        rw [evalF_all]
        intro z
        rw [evalF_iff, evalF_mem, evalF_bexsMem]
        refine ZFSet.mem_sUnion.trans (exists_congr fun w => and_congr Iff.rfl ?_)
        rw [evalF_mem]
        exact Iff.rfl
      | axiom_of_power_set =>
        unfold Axiom.power
        rw [evalF_all]
        intro x
        rw [evalF_exs]
        refine ⟨ZFSet.powerset x, ?_⟩
        rw [evalF_all]
        intro z
        rw [evalF_iff, evalF_mem, evalF_isSubsetOf]
        exact ZFSet.mem_powerset
      | axiom_of_infinity =>
        unfold Axiom.infinity
        rw [evalF_exs]
        refine ⟨ZFSet.omega, ?_⟩
        rw [evalF_and]
        constructor
        · rw [evalF_all]
          intro e
          rw [evalF_imp, evalF_isEmpty, evalF_mem]
          intro hempty
          have he : e = ∅ := (ZFSet.eq_empty e).mpr hempty
          rw [he]
          exact ZFSet.omega_zero
        · rw [evalF_ballMem]
          intro x hx
          rw [evalF_all]
          intro x'
          rw [evalF_imp, evalF_isSucc, evalF_mem]
          intro hsucc
          have hx' : x' = insert x x := by
            ext z
            exact (hsucc z).trans ZFSet.mem_insert_iff.symm
          rw [hx']
          exact ZFSet.omega_succ hx
      | axiom_of_foundation =>
        unfold Axiom.foundation
        rw [evalF_all]
        intro x
        rw [evalF_imp, evalF_isNonempty]
        rintro ⟨y₀, hy₀⟩
        have hxne : x ≠ ∅ := fun h => ZFSet.notMem_empty y₀ (h ▸ hy₀)
        obtain ⟨y, hyx, hxy⟩ := ZFSet.regularity x hxne
        rw [evalF_bexsMem]
        refine ⟨y, hyx, ?_⟩
        rw [evalF_ballMem]
        intro z hzx
        rw [evalF_neg, evalF_mem]
        intro hzy
        exact ZFSet.notMem_empty z (hxy ▸ ZFSet.mem_inter.mpr ⟨hzx, hzy⟩)
      | axiom_of_separation φ =>
        unfold Axiom.separationSchema
        refine evalF_univCl _ fun f => ?_
        rw [evalF_all]
        intro x
        rw [evalF_exs]
        refine ⟨x.sep fun z => evalF ![z] f φ, ?_⟩
        rw [evalF_all]
        intro z
        rw [evalF_iff, evalF_mem, evalF_and, evalF_mem, evalF_subst]
        change z ∈ (x.sep fun z => evalF ![z] f φ) ↔
          z ∈ x ∧ evalF (fun i : Fin 1 =>
            evalT (Matrix.vecCons z (Matrix.vecCons (x.sep fun z => evalF ![z] f φ)
              (Matrix.vecCons x Fin.elim0))) f (![.bvar 0] i)) f φ
        refine ZFSet.mem_sep.trans (and_congr Iff.rfl ?_)
        have hb : (fun i : Fin 1 =>
            evalT (Matrix.vecCons z (Matrix.vecCons (x.sep fun z => evalF ![z] f φ)
              (Matrix.vecCons x Fin.elim0))) f (![.bvar 0] i)) = ![z] := by
          funext i
          refine Fin.cases rfl (fun j => j.elim0) i
        rw [hb]
      | axiom_of_replacement φ =>
        unfold Axiom.replacementSchema
        refine evalF_univCl _ fun f => ?_
        rw [evalF_imp]
        intro hfunc
        rw [evalF_all] at hfunc ⊢
        intro X
        have hfunc' : ∀ x : ZFSet.{0}, ∃! y : ZFSet.{0}, evalF ![x, y] f φ := by
          intro x
          have hx := (evalF_existsUnique (Matrix.vecCons x Fin.elim0) f _).mp (hfunc x)
          rcases hx with ⟨y, hy, huniq⟩
          refine ⟨y, ?_, fun z hz => huniq z ?_⟩
          · rw [evalF_subst] at hy
            have hb : (fun i : Fin 2 =>
                evalT (Matrix.vecCons y (Matrix.vecCons x Fin.elim0)) f
                  (![.bvar 1, .bvar 0] i)) = ![x, y] := by
              funext i
              refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
            rwa [hb] at hy
          · dsimp only at hz ⊢
            rw [evalF_subst]
            have hb : (fun i : Fin 2 =>
                evalT (Matrix.vecCons z (Matrix.vecCons x Fin.elim0)) f
                  (![.bvar 1, .bvar 0] i)) = ![x, z] := by
              funext i
              refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
            rwa [hb]
        let g : ZFSet.{0} → ZFSet.{0} := fun x => (hfunc' x).choose
        have hg_spec : ∀ x, evalF ![x, g x] f φ := fun x => (hfunc' x).choose_spec.1
        have hg_uniq : ∀ x y, evalF ![x, y] f φ → y = g x := fun x y h =>
          (hfunc' x).choose_spec.2 y h
        let Y : ZFSet.{0} := ZFSet.range fun a : X => g a.1
        rw [evalF_exs]
        refine ⟨Y, ?_⟩
        rw [evalF_all]
        intro y
        rw [evalF_iff, evalF_mem, evalF_bexsMem]
        constructor
        · intro hyY
          obtain ⟨⟨x, hxX⟩, rfl⟩ := ZFSet.mem_range.mp hyY
          refine ⟨x, hxX, ?_⟩
          rw [evalF_subst]
          have hb : (fun i : Fin 2 =>
              evalT (Matrix.vecCons x (Matrix.vecCons (g x) (Matrix.vecCons Y (Matrix.vecCons X Fin.elim0)))) f
                (![.bvar 0, .bvar 1] i)) = ![x, g x] := by
            funext i
            refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
          rw [hb]
          exact hg_spec x
        · rintro ⟨x, hxX, hP⟩
          rw [evalF_subst] at hP
          have hb : (fun i : Fin 2 =>
              evalT (Matrix.vecCons x (Matrix.vecCons y (Matrix.vecCons Y (Matrix.vecCons X Fin.elim0)))) f
                (![.bvar 0, .bvar 1] i)) = ![x, y] := by
            funext i
            refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
          rw [hb] at hP
          exact ZFSet.mem_range.mpr ⟨⟨x, hxX⟩, (hg_uniq x y hP).symm⟩
    · classical
      have hψ_eq : ψ = Axiom.choice := hAC
      subst hψ_eq
      unfold Axiom.choice
      rw [evalF_all]
      intro 𝓧
      rw [evalF_imp, evalF_and]
      rintro ⟨hne_raw, hdisj_raw⟩
      have hne : ∀ X ∈ 𝓧, ∃ y : ZFSet.{0}, y ∈ X := by
        rw [evalF_ballMem] at hne_raw
        intro X hX
        have h1 := hne_raw X hX
        rwa [evalF_isNonempty] at h1
      have hdisj : ∀ X ∈ 𝓧, ∀ Y ∈ 𝓧, (∃ z : ZFSet.{0}, z ∈ X ∧ z ∈ Y) → X = Y := by
        rw [evalF_ballMem] at hdisj_raw
        intro X hX Y hY hz
        have h1 := hdisj_raw X hX
        rw [evalF_ballMem] at h1
        have h2 := h1 Y hY
        rw [evalF_imp, evalF_eq, evalF_exs] at h2
        apply h2
        obtain ⟨z, hzX, hzY⟩ := hz
        refine ⟨z, ?_⟩
        rw [evalF_and, evalF_mem, evalF_mem]
        exact ⟨hzX, hzY⟩
      let g : ZFSet.{0} → ZFSet.{0} := fun X =>
        if h : ∃ y : ZFSet.{0}, y ∈ X then h.choose else ∅
      have hg_mem : ∀ X ∈ 𝓧, g X ∈ X := by
        intro X hX
        have h : ∃ y : ZFSet.{0}, y ∈ X := hne X hX
        simp only [g, dif_pos h]
        exact h.choose_spec
      let C : ZFSet.{0} := (ZFSet.sUnion 𝓧).sep fun z => ∃ X ∈ 𝓧, z = g X
      rw [evalF_exs]
      refine ⟨C, ?_⟩
      rw [evalF_ballMem]
      intro X hX
      change X ∈ 𝓧 at hX
      rw [evalF_existsUnique]
      refine ⟨g X, ?_, ?_⟩
      · dsimp only
        rw [evalF_and, evalF_mem, evalF_mem]
        change g X ∈ C ∧ g X ∈ X
        exact ⟨ZFSet.mem_sep.mpr ⟨ZFSet.mem_sUnion.mpr ⟨X, hX, hg_mem X hX⟩, ⟨X, hX, rfl⟩⟩,
          hg_mem X hX⟩
      · intro z hz
        rw [evalF_and, evalF_mem, evalF_mem] at hz
        rcases hz with ⟨hzC, hzX⟩
        change z ∈ C at hzC
        change z ∈ X at hzX
        obtain ⟨_, Y, hY, rfl⟩ := ZFSet.mem_sep.mp hzC
        have hXY : X = Y := hdisj X hX Y hY ⟨g Y, hzX, hg_mem Y hY⟩
        rw [hXY]
  refine ⟨fun m e φ => evalF e Empty.elim φ,
    fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl,
    ?_, ?_, ?_, ?_,
    fun _ _ _ _ => Iff.rfl,
    fun _ _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,
    fun _ _ _ => Iff.rfl,
    ?_⟩
  · intro m e v i j h0 h1
    change evalT e Empty.elim (v 0) = evalT e Empty.elim (v 1) ↔ e i = e j
    rw [h0, h1]
  · intro m e v i j h0 h1
    change evalT e Empty.elim (v 0) ∈ evalT e Empty.elim (v 1) ↔ e i ∈ e j
    rw [h0, h1]
  · intro m e v i j h0 h1
    change ¬ (evalT e Empty.elim (v 0) = evalT e Empty.elim (v 1)) ↔ e i ≠ e j
    rw [h0, h1]
  · intro m e v i j h0 h1
    change ¬ (evalT e Empty.elim (v 0) ∈ evalT e Empty.elim (v 1)) ↔ e i ∉ e j
    rw [h0, h1]
  · intro σ hprov
    obtain ⟨⟨axs, hmem, hderiv⟩⟩ := hprov
    obtain ⟨χ, hχ, hvχ⟩ := derivation_sound hderiv (fun _ => ∅)
    obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hχ
    have hemb : evalF Fin.elim0 (fun _ : ℕ => ∅) (Rewriting.emb (ξ := ℕ) τ) ↔
        evalF Fin.elim0 Empty.elim τ := by
      rw [evalF_app]
      have hb0 : (fun i : Fin 0 => evalT Fin.elim0 (fun _ : ℕ => ∅)
          (Rew.emb (o := Empty) (ξ := ℕ) (.bvar i))) = Fin.elim0 :=
        funext fun i => i.elim0
      have hf0 : (fun x : Empty => evalT Fin.elim0 (fun _ : ℕ => ∅)
          (Rew.emb (o := Empty) (ξ := ℕ) (.fvar x))) = Empty.elim :=
        funext fun x => x.elim
      rw [hb0, hf0]
    have hvτ : evalF Fin.elim0 Empty.elim τ := hemb.mp hvχ
    rcases Multiset.mem_add.mp hτ with hτσ | hτax
    · have heq : τ = σ := by simpa [Multiset.atom] using hτσ
      exact heq ▸ hvτ
    · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hτax
      exact ((evalF_neg Fin.elim0 Empty.elim α).mp hvτ (zfc_axioms_valid α (hmem α hα))).elim

end Helpers

/- The one-sided calculus and the fixed-point form of second incompleteness. -/
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/881c7ef338b220fdd3c1e5b675d73c907bf9c5b8/reductions/Constant14.c14_upper_bound.R1.H2.R2.lean (via LTS Wiki)
namespace Logic
lemma neg_neg_sf {L : FFL.FirstOrder.Language} {ξ : Type*} :
    ∀ {n : ℕ} (φ : Semiformula L ξ n), ∼(∼φ) = φ
  | _, .verum => rfl
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .nrel _ _ => rfl
  | _, .and φ ψ => by
    change Semiformula.and (∼(∼φ)) (∼(∼ψ)) = Semiformula.and φ ψ
    rw [neg_neg_sf φ, neg_neg_sf ψ]
  | _, .or φ ψ => by
    change Semiformula.or (∼(∼φ)) (∼(∼ψ)) = Semiformula.or φ ψ
    rw [neg_neg_sf φ, neg_neg_sf ψ]
  | _, .all φ => by
    change Semiformula.all (∼(∼φ)) = Semiformula.all φ
    rw [neg_neg_sf φ]
  | _, .exs φ => by
    change Semiformula.exs (∼(∼φ)) = Semiformula.exs φ
    rw [neg_neg_sf φ]

lemma rew_func {L : FFL.FirstOrder.Language} {ξ₁ ξ₂ : Type*} {n₁ n₂ k : ℕ}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (f : L.Func k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω (Semiterm.func f v) = Semiterm.func f (fun i => ω (v i)) :=
  ω.func'' f v

lemma rewAux_comp {L : FFL.FirstOrder.Language} {n₁ n₂ n₃ : ℕ}
    (ω₂ : SyntacticRew L n₂ n₃) (ω₁ : SyntacticRew L n₁ n₂)
    (φ : Semiproposition L n₁) :
    Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ) =
      Semiformula.rewAux (ω₂.comp ω₁) φ := by
  have hq : ∀ {m₁ m₂ m₃ : ℕ} (τ₂ : SyntacticRew L m₂ m₃) (τ₁ : SyntacticRew L m₁ m₂),
      τ₂.q.comp τ₁.q = (τ₂.comp τ₁).q := by
    intro m₁ m₂ m₃ τ₂ τ₁
    have hterm : ∀ t : Semiterm L ℕ (m₁ + 1),
        (τ₂.q.comp τ₁.q) t = (τ₂.comp τ₁).q t := by
      have hbshift : ∀ {k₁ k₂ : ℕ} (σ : SyntacticRew L k₁ k₂) (s : Semiterm L ℕ k₁),
          σ.q (Rew.bShift s) = Rew.bShift (σ s) := by
        intro k₁ k₂ σ s
        induction s with
        | bvar x => rfl
        | fvar x => rfl
        | func f v ih =>
          rw [rew_func Rew.bShift, rew_func σ.q, rew_func σ, rew_func Rew.bShift]
          congr 1; funext i; exact ih i
      intro t
      induction t with
      | bvar x =>
        cases x using Fin.cases with
        | zero => rfl
        | succ i =>
          change τ₂.q (Rew.bShift (τ₁ (Semiterm.bvar i))) = Rew.bShift (τ₂ (τ₁ (Semiterm.bvar i)))
          exact hbshift τ₂ (τ₁ (Semiterm.bvar i))
      | fvar x =>
        change τ₂.q (Rew.bShift (τ₁ (Semiterm.fvar x))) = Rew.bShift (τ₂ (τ₁ (Semiterm.fvar x)))
        exact hbshift τ₂ (τ₁ (Semiterm.fvar x))
      | func f v ih =>
        rw [rew_func (τ₂.q.comp τ₁.q), rew_func (τ₂.comp τ₁).q]
        congr 1; funext i; exact ih i
    exact DFunLike.coe_injective (funext hterm)
  induction φ generalizing n₂ n₃ with
  | verum => rfl
  | falsum => rfl
  | rel r v => rfl
  | nrel r v => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    change Semiformula.and (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₁))
        (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₂)) =
      Semiformula.and (Semiformula.rewAux (ω₂.comp ω₁) φ₁) (Semiformula.rewAux (ω₂.comp ω₁) φ₂)
    rw [ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    change Semiformula.or (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₁))
        (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₂)) =
      Semiformula.or (Semiformula.rewAux (ω₂.comp ω₁) φ₁) (Semiformula.rewAux (ω₂.comp ω₁) φ₂)
    rw [ih₁, ih₂]
  | all φ ih =>
    change Semiformula.all (Semiformula.rewAux ω₂.q (Semiformula.rewAux ω₁.q φ)) =
      Semiformula.all (Semiformula.rewAux (ω₂.comp ω₁).q φ)
    rw [ih, hq]
  | exs φ ih =>
    change Semiformula.exs (Semiformula.rewAux ω₂.q (Semiformula.rewAux ω₁.q φ)) =
      Semiformula.exs (Semiformula.rewAux (ω₂.comp ω₁).q φ)
    rw [ih, hq]

lemma subst_zero_shift_q_eq_free {L : FFL.FirstOrder.Language} (φ : Semiproposition L 1) :
    (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) ▹ (Rew.shift.q ▹ φ)) = φ.free := by
  have heq :
      (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0)).comp
        (Rew.shift (L := L) (n := 0)).q =
      Rew.free (L := L) (n := 0) := by
    apply DFunLike.coe_injective
    funext t
    induction t with
    | bvar x =>
      fin_cases x
      rfl
    | fvar m => rfl
    | func f v ih =>
      rw [rew_func ((Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0)).comp
        (Rew.shift (L := L) (n := 0)).q), rew_func (Rew.free (L := L) (n := 0))]
      congr 1; funext i; exact ih i
  change Semiformula.rewAux _ (Semiformula.rewAux _ φ) = Semiformula.rewAux _ φ
  rw [rewAux_comp, heq]

lemma neg_em {L : FFL.FirstOrder.Language} (φ : Proposition L) :
    Nonempty (Derivation ⦃φ, ∼φ⦄) := by
  let fSize : {n : ℕ} → Semiproposition L n → ℕ :=
    fun {n} ψ =>
      @Semiformula.rec L ℕ (fun _ _ => ℕ)
        0 0 (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ a b => a + b + 1) (fun _ _ a b => a + b + 1)
        (fun _ a => a + 1) (fun _ a => a + 1) n ψ
  have fSize_rewAux : ∀ {n₁ n₂ : ℕ} (ω : SyntacticRew L n₁ n₂) (ψ : Semiproposition L n₁),
      fSize (Semiformula.rewAux ω ψ) = fSize ψ := by
    intro n₁ n₂ ω ψ
    induction ψ generalizing n₂ with
    | verum => rfl
    | falsum => rfl
    | rel _ _ => rfl
    | nrel _ _ => rfl
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (Semiformula.rewAux ω ψ₁) + fSize (Semiformula.rewAux ω ψ₂) + 1 =
        fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (Semiformula.rewAux ω ψ₁) + fSize (Semiformula.rewAux ω ψ₂) + 1 =
        fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | all ψ₁ ih =>
      change fSize (Semiformula.rewAux ω.q ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
    | exs ψ₁ ih =>
      change fSize (Semiformula.rewAux ω.q ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
  have fSize_neg : ∀ {n : ℕ} (ψ : Semiproposition L n), fSize (∼ψ) = fSize ψ := by
    intro n ψ
    induction ψ with
    | verum => rfl
    | falsum => rfl
    | rel _ _ => rfl
    | nrel _ _ => rfl
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (∼ψ₁) + fSize (∼ψ₂) + 1 = fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (∼ψ₁) + fSize (∼ψ₂) + 1 = fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | all ψ₁ ih =>
      change fSize (∼ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
    | exs ψ₁ ih =>
      change fSize (∼ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
  have aux : ∀ (k : ℕ) (ψ : Proposition L), fSize ψ ≤ k → Nonempty (Derivation ⦃ψ, ∼ψ⦄) := by
    intro k
    induction k with
    | zero =>
      intro ψ h
      cases ψ with
      | verum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inl hx)⟩
      | falsum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inr hx)⟩
      | rel r v => exact ⟨Derivation.identity r v⟩
      | nrel r v =>
        exact ⟨Derivation.contraction (Derivation.identity r v) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | and ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ 0 at h; omega
      | or ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ 0 at h; omega
      | all ψ₁ =>
        change fSize ψ₁ + 1 ≤ 0 at h; omega
      | exs ψ₁ =>
        change fSize ψ₁ + 1 ≤ 0 at h; omega
    | succ k ih =>
      intro ψ h
      cases ψ with
      | verum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inl hx)⟩
      | falsum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inr hx)⟩
      | rel r v => exact ⟨Derivation.identity r v⟩
      | nrel r v =>
        exact ⟨Derivation.contraction (Derivation.identity r v) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | and ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ k + 1 at h
        obtain ⟨d1⟩ := ih ψ₁ (by omega)
        obtain ⟨d2⟩ := ih ψ₂ (by omega)
        have dφ : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₁⦄) :=
          Derivation.contraction d1 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (Or.inl rfl))
        have dψ : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₂⦄) :=
          Derivation.contraction d2 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (Or.inr rfl))
        have dand : Derivation (⦃ψ₁ ⋏ ψ₂⦄ + ⦃∼ψ₁, ∼ψ₂⦄) :=
          Derivation.contraction (Derivation.and dφ dψ) (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with (rfl | rfl) | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact ⟨Derivation.or dand⟩
      | or ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ k + 1 at h
        obtain ⟨d1⟩ := ih ψ₁ (by omega)
        obtain ⟨d2⟩ := ih ψ₂ (by omega)
        have dφ : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₁⦄) :=
          Derivation.contraction d1 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl)
        have dψ : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₂⦄) :=
          Derivation.contraction d2 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl)
        have dand : Derivation (⦃∼ψ₁ ⋏ ∼ψ₂⦄ + ⦃ψ₁, ψ₂⦄) :=
          Derivation.contraction (Derivation.and dφ dψ) (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with (rfl | rfl) | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact ⟨Derivation.contraction (Derivation.or dand) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | all ψ₁ =>
        change fSize ψ₁ + 1 ≤ k + 1 at h
        have hψ : fSize ψ₁.free ≤ k := by
          have hsz : fSize ψ₁.free = fSize ψ₁ := fSize_rewAux _ ψ₁
          omega
        obtain ⟨d0⟩ := ih ψ₁.free hψ
        have hneg_eq :
            Rewriting.subst (Rew.shift.q ▹ ∼ψ₁) (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) =
              ∼ψ₁.free := by
          have h1 : (Rew.shift.q ▹ ∼ψ₁) = ∼(Rew.shift.q ▹ ψ₁) :=
            (Rewriting.app Rew.shift.q).map_neg' ψ₁
          rw [h1]
          have h2 :
              (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) ▹ ∼(Rew.shift.q ▹ ψ₁)) =
              ∼(Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) ▹ (Rew.shift.q ▹ ψ₁)) :=
            (Rewriting.app (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0))).map_neg' _
          change (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) ▹
            ∼(Rew.shift.q ▹ ψ₁)) = _
          rw [h2, subst_zero_shift_q_eq_free]
        have d1 : Derivation (⦃ψ₁.free⦄ +
            ⦃Rewriting.subst (Rew.shift.q ▹ ∼ψ₁) (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0)⦄) := by
          rw [hneg_eq]; exact d0
        have dexs : Derivation (⦃ψ₁.free⦄ + ⦃∃¹ (Rew.shift.q ▹ ∼ψ₁)⦄) :=
          Derivation.exs (t := Semiterm.fvar 0) d1
        have hsh : (⦃∃¹ (∼ψ₁)⦄ : Sequent L)⁺ = ⦃∃¹ (Rew.shift.q ▹ ∼ψ₁)⦄ := by
          change Multiset.map Rewriting.shift {∃¹ (∼ψ₁)} = {∃¹ (Rew.shift.q ▹ ∼ψ₁)}
          simp [Rewriting.app_exs]
        have d2 : Derivation ((⦃∃¹ (∼ψ₁)⦄ : Sequent L)⁺ + ⦃ψ₁.free⦄) := by
          rw [hsh]
          exact Derivation.contraction dexs (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            exact hx.symm)
        have dall : Derivation (⦃∃¹ (∼ψ₁)⦄ + ⦃∀¹ ψ₁⦄) := Derivation.all d2
        exact ⟨Derivation.contraction dall (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | exs ψ₁ =>
        change fSize ψ₁ + 1 ≤ k + 1 at h
        have hψ : fSize (∼ψ₁).free ≤ k := by
          have hsz : fSize (∼ψ₁).free = fSize (∼ψ₁) := fSize_rewAux _ (∼ψ₁)
          have hnsz : fSize (∼ψ₁) = fSize ψ₁ := fSize_neg ψ₁
          omega
        obtain ⟨d0⟩ := ih (∼ψ₁).free hψ
        have hpos_eq :
            Rewriting.subst (Rew.shift.q ▹ ψ₁) (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) =
              ∼(∼ψ₁).free := by
          have hfree_neg : (∼ψ₁).free = ∼(ψ₁.free) := (Rewriting.app Rew.free).map_neg' ψ₁
          rw [hfree_neg, neg_neg_sf]
          exact subst_zero_shift_q_eq_free ψ₁
        have d1 : Derivation (⦃(∼ψ₁).free⦄ +
            ⦃Rewriting.subst (Rew.shift.q ▹ ψ₁) (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0)⦄) := by
          rw [hpos_eq]; exact d0
        have dexs : Derivation (⦃(∼ψ₁).free⦄ + ⦃∃¹ (Rew.shift.q ▹ ψ₁)⦄) :=
          Derivation.exs (t := Semiterm.fvar 0) d1
        have hsh : (⦃∃¹ ψ₁⦄ : Sequent L)⁺ = ⦃∃¹ (Rew.shift.q ▹ ψ₁)⦄ := by
          change Multiset.map Rewriting.shift {∃¹ ψ₁} = {∃¹ (Rew.shift.q ▹ ψ₁)}
          simp [Rewriting.app_exs]
        have d2 : Derivation ((⦃∃¹ ψ₁⦄ : Sequent L)⁺ + ⦃(∼ψ₁).free⦄) := by
          rw [hsh]
          exact Derivation.contraction dexs (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            exact hx.symm)
        exact ⟨Derivation.all d2⟩
  exact aux (fSize φ) φ le_rfl

lemma deriv_or_inv {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋎ ψ⦄)) : Nonempty (Derivation (Γ + ⦃φ, ψ⦄)) := by
  obtain ⟨emφ⟩ := neg_em φ
  obtain ⟨emψ⟩ := neg_em ψ
  have dφ : Derivation (⦃φ, ψ⦄ + ⦃∼φ⦄) :=
    Derivation.contraction emφ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr rfl)
  have dψ : Derivation (⦃φ, ψ⦄ + ⦃∼ψ⦄) :=
    Derivation.contraction emψ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  exact ⟨Derivation.cut d (Derivation.and dφ dψ)⟩

lemma deriv_and_left {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋏ ψ⦄)) : Nonempty (Derivation (Γ + ⦃φ⦄)) := by
  obtain ⟨emφ⟩ := neg_em φ
  have d1 : Derivation (⦃φ⦄ + ⦃∼φ, ∼ψ⦄) :=
    Derivation.contraction emφ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  exact ⟨Derivation.cut d (Derivation.or d1)⟩

lemma deriv_and_right {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋏ ψ⦄)) : Nonempty (Derivation (Γ + ⦃ψ⦄)) := by
  obtain ⟨emψ⟩ := neg_em ψ
  have d1 : Derivation (⦃ψ⦄ + ⦃∼φ, ∼ψ⦄) :=
    Derivation.contraction emψ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl))
  exact ⟨Derivation.cut d (Derivation.or d1)⟩

lemma emb_neg (φ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (∼φ) : Proposition ℒₛₑₜ) = ∼(Rewriting.emb φ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_neg' φ

lemma emb_and (φ ψ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (φ ⋏ ψ) : Proposition ℒₛₑₜ) =
      (Rewriting.emb φ : Proposition ℒₛₑₜ) ⋏ (Rewriting.emb ψ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_and' φ ψ

lemma emb_imp (φ ψ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (φ 🡒 ψ) : Proposition ℒₛₑₜ) =
      ∼(Rewriting.emb φ : Proposition ℒₛₑₜ) ⋎ (Rewriting.emb ψ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_imply' φ ψ

lemma emb_bot :
    (Rewriting.emb (⊥ : Sentence ℒₛₑₜ) : Proposition ℒₛₑₜ) = ⊥ :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_bot'

lemma pullback_of_deriv {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ} {A : Multiset (Sentence ℒₛₑₜ)}
    (hA : ∀ ψ ∈ A, ψ ∈ T)
    (d : Derivation ((∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) + ⦃Rewriting.emb σ⦄)) :
    Entailment.Provable T σ := by
  refine ⟨⟨A, hA, ?_⟩⟩
  change Derivation ((⦃σ⦄ + ∼A).map Rewriting.emb)
  have heq : (⦃σ⦄ + ∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      ⦃Rewriting.emb σ⦄ + (∼A).map Rewriting.emb := by
    simp [Multiset.atom]
  rw [heq]
  exact Derivation.contraction d (by
    intro x hx
    simp only [Multiset.mem_add] at hx ⊢
    exact hx.symm)

lemma deriv_of_raw {σ : Sentence ℒₛₑₜ} {A : Multiset (Sentence ℒₛₑₜ)}
    (d : OneSidedLK.Pullback Derivation Rewriting.emb (⦃σ⦄ + ∼A)) :
    Nonempty (Derivation ((∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) +
      ⦃Rewriting.emb σ⦄)) := by
  have d' : Derivation ((⦃σ⦄ + ∼A).map Rewriting.emb) := d
  have heq : (⦃σ⦄ + ∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      ⦃Rewriting.emb σ⦄ + (∼A).map Rewriting.emb := by
    simp [Multiset.atom]
  rw [heq] at d'
  exact ⟨Derivation.contraction d' (by
    intro x hx
    simp only [Multiset.mem_add] at hx ⊢
    exact hx.symm)⟩

lemma neg_ax_add (A B : Multiset (Sentence ℒₛₑₜ)) :
    (∼(A + B)).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      (∼A).map Rewriting.emb + (∼B).map Rewriting.emb := by
  change ((A + B).map (∼·)).map Rewriting.emb =
    (A.map (∼·)).map Rewriting.emb + (B.map (∼·)).map Rewriting.emb
  rw [Multiset.map_add, Multiset.map_add]

lemma provable_cut_bot {T : Theory ℒₛₑₜ} {φ : Sentence ℒₛₑₜ}
    (h₁ : Entailment.Provable T φ) (h₂ : Entailment.Provable T (∼φ)) :
    Entailment.Provable T ⊥ := by
  rcases h₁ with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases h₂ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁⟩ := deriv_of_raw d₁_raw
  obtain ⟨d₂⟩ := deriv_of_raw d₂_raw
  rw [emb_neg] at d₂
  have dcut : Derivation ((∼A₁).map Rewriting.emb + (∼A₂).map Rewriting.emb) :=
    Derivation.cut d₁ d₂
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro ψ hψ
    rcases Multiset.mem_add.mp hψ with h | h
    · exact hA₁ ψ h
    · exact hA₂ ψ h
  · rw [neg_ax_add]
    exact Derivation.contraction dcut (by
      intro x hx
      exact Multiset.mem_add.mpr (Or.inl hx))

lemma provable_mp {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (himp : Entailment.Provable T (φ 🡒 ψ)) (hφ : Entailment.Provable T φ) :
    Entailment.Provable T ψ := by
  rcases himp with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases hφ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁0⟩ := deriv_of_raw d₁_raw
  have d₁ : Derivation ((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d₁0
  obtain ⟨d₁_inv⟩ := deriv_or_inv d₁
  have d₁' : Derivation (((∼A₁).map Rewriting.emb + ⦃Rewriting.emb ψ⦄) + ⦃∼(Rewriting.emb φ)⦄) :=
    Derivation.contraction d₁_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl))
  obtain ⟨d₂⟩ := deriv_of_raw d₂_raw
  have dcut := Derivation.cut d₂ d₁'
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro χ hχ
    rcases Multiset.mem_add.mp hχ with h | h
    · exact hA₁ χ h
    · exact hA₂ χ h
  · rw [neg_ax_add]
    exact Derivation.contraction dcut (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h2 | (h1 | rfl)
      · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr rfl)

lemma provable_iff_mp {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h : Entailment.Provable T (φ 🡘 ψ)) : Entailment.Provable T (φ 🡒 ψ) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  obtain ⟨d⟩ := deriv_of_raw d_raw
  rw [LogicalConnective.iff, emb_and] at d
  obtain ⟨dl⟩ := deriv_and_left d
  exact pullback_of_deriv hA dl

lemma provable_iff_mpr {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h : Entailment.Provable T (φ 🡘 ψ)) : Entailment.Provable T (ψ 🡒 φ) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  obtain ⟨d⟩ := deriv_of_raw d_raw
  rw [LogicalConnective.iff, emb_and] at d
  obtain ⟨dr⟩ := deriv_and_right d
  exact pullback_of_deriv hA dr

lemma provable_imp_trans {T : Theory ℒₛₑₜ} {φ ψ χ : Sentence ℒₛₑₜ}
    (h₁ : Entailment.Provable T (φ 🡒 ψ)) (h₂ : Entailment.Provable T (ψ 🡒 χ)) :
    Entailment.Provable T (φ 🡒 χ) := by
  rcases h₁ with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases h₂ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁0⟩ := deriv_of_raw d₁_raw
  have d₁ : Derivation ((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d₁0
  obtain ⟨d₂0⟩ := deriv_of_raw d₂_raw
  have d₂ : Derivation ((∼A₂).map Rewriting.emb + ⦃∼(Rewriting.emb ψ) ⋎ Rewriting.emb χ⦄) := by
    rwa [emb_imp] at d₂0
  obtain ⟨d₁_inv⟩ := deriv_or_inv d₁
  obtain ⟨d₂_inv⟩ := deriv_or_inv d₂
  have d₁' : Derivation (((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ)⦄) + ⦃Rewriting.emb ψ⦄) :=
    Derivation.contraction d₁_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  have d₂' : Derivation (((∼A₂).map Rewriting.emb + ⦃Rewriting.emb χ⦄) + ⦃∼(Rewriting.emb ψ)⦄) :=
    Derivation.contraction d₂_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl))
  have dcut := Derivation.cut d₁' d₂'
  have dor : Derivation (((∼A₁).map Rewriting.emb + (∼A₂).map Rewriting.emb) +
      ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb χ⦄) :=
    Derivation.or (Derivation.contraction dcut (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with (h1 | rfl) | (h2 | rfl)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inr rfl)))
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · exact hA₁ a h
    · exact hA₂ a h
  · rw [neg_ax_add, emb_imp]
    exact dor

lemma provable_imp_neg_to_imp_bot {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h : Entailment.Provable T (φ 🡒 ∼ψ)) : Entailment.Provable T (φ 🡒 (ψ 🡒 ⊥)) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  obtain ⟨d0⟩ := deriv_of_raw d_raw
  have d : Derivation ((∼A).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ ∼(Rewriting.emb ψ)⦄) := by
    rwa [emb_imp, emb_neg] at d0
  obtain ⟨d_inv⟩ := deriv_or_inv d
  have d1 : Derivation (((∼A).map Rewriting.emb + ⦃∼(Rewriting.emb φ)⦄) +
      ⦃∼(Rewriting.emb ψ), ⊥⦄) :=
    Derivation.contraction d_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with ha | (rfl | rfl)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl))
  have d2 : Derivation ((∼A).map Rewriting.emb +
      ⦃∼(Rewriting.emb φ), ∼(Rewriting.emb ψ) ⋎ ⊥⦄) :=
    Derivation.contraction (Derivation.or d1) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with (ha | rfl) | rfl
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
  refine pullback_of_deriv hA ?_
  rw [emb_imp, emb_imp, emb_bot]
  exact Derivation.or d2

lemma provable_s_comb {T : Theory ℒₛₑₜ} {φ ψ χ : Sentence ℒₛₑₜ}
    (h₁ : Entailment.Provable T (φ 🡒 (ψ 🡒 χ))) (h₂ : Entailment.Provable T (φ 🡒 ψ)) :
    Entailment.Provable T (φ 🡒 χ) := by
  rcases h₁ with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases h₂ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁0⟩ := deriv_of_raw d₁_raw
  have d₁ : Derivation ((∼A₁).map Rewriting.emb +
      ⦃∼(Rewriting.emb φ) ⋎ (∼(Rewriting.emb ψ) ⋎ Rewriting.emb χ)⦄) := by
    rwa [emb_imp, emb_imp] at d₁0
  obtain ⟨d₁_inv⟩ := deriv_or_inv d₁
  have d₁a : Derivation (((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ)⦄) +
      ⦃∼(Rewriting.emb ψ) ⋎ Rewriting.emb χ⦄) :=
    Derivation.contraction d₁_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  obtain ⟨d₁a_inv⟩ := deriv_or_inv d₁a
  have d₁b : Derivation (((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ), Rewriting.emb χ⦄) +
      ⦃∼(Rewriting.emb ψ)⦄) :=
    Derivation.contraction d₁a_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with (h | rfl) | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨d₂0⟩ := deriv_of_raw d₂_raw
  have d₂ : Derivation ((∼A₂).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d₂0
  obtain ⟨d₂_inv⟩ := deriv_or_inv d₂
  have d₂' : Derivation (((∼A₂).map Rewriting.emb + ⦃∼(Rewriting.emb φ)⦄) + ⦃Rewriting.emb ψ⦄) :=
    Derivation.contraction d₂_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  have dcut := Derivation.cut d₂' d₁b
  have dor : Derivation (((∼A₁).map Rewriting.emb + (∼A₂).map Rewriting.emb) +
      ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb χ⦄) :=
    Derivation.or (Derivation.contraction dcut (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with (h2 | rfl) | (h1 | (rfl | rfl))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)))
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · exact hA₁ a h
    · exact hA₂ a h
  · rw [neg_ax_add, emb_imp]
    exact dor

lemma provable_contrapose {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h : Entailment.Provable T (φ 🡒 ψ)) : Entailment.Provable T (∼ψ 🡒 ∼φ) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  obtain ⟨d0⟩ := deriv_of_raw d_raw
  have d : Derivation ((∼A).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d0
  obtain ⟨d_inv⟩ := deriv_or_inv d
  have d1 : Derivation ((∼A).map Rewriting.emb + ⦃∼(∼(Rewriting.emb ψ)), ∼(Rewriting.emb φ)⦄) :=
    Derivation.contraction d_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with ha | (rfl | rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (neg_neg_sf _).symm))
  refine pullback_of_deriv hA ?_
  rw [emb_imp, emb_neg, emb_neg]
  exact Derivation.or d1

lemma godel_second_incompleteness {T : Theory ℒₛₑₜ}
    (P : SetTheorySentence → SetTheorySentence)
    (hCon : ¬ Entailment.Provable T ⊥)
    (hD1 : ∀ φ, Entailment.Provable T φ → Entailment.Provable T (P φ))
    (hD2 : ∀ φ ψ, Entailment.Provable T (P (φ 🡒 ψ) 🡒 (P φ 🡒 P ψ)))
    (hD3 : ∀ φ, Entailment.Provable T (P φ 🡒 P (P φ)))
    {G : SetTheorySentence} (hDiag : Entailment.Provable T (G 🡘 ∼P G)) :
    ¬ Entailment.Provable T (∼P ⊥) := by
  intro hNotPBot
  have hG_to_nPG : Entailment.Provable T (G 🡒 ∼P G) := provable_iff_mp hDiag
  have hnPG_to_G : Entailment.Provable T (∼P G 🡒 G) := provable_iff_mpr hDiag
  have h1 : Entailment.Provable T (G 🡒 (P G 🡒 ⊥)) := provable_imp_neg_to_imp_bot hG_to_nPG
  have h2 : Entailment.Provable T (P (G 🡒 (P G 🡒 ⊥))) := hD1 _ h1
  have h3 : Entailment.Provable T (P G 🡒 P (P G 🡒 ⊥)) := provable_mp (hD2 _ _) h2
  have h4 : Entailment.Provable T (P G 🡒 (P (P G) 🡒 P ⊥)) :=
    provable_imp_trans h3 (hD2 _ _)
  have h5 : Entailment.Provable T (P G 🡒 P ⊥) := provable_s_comb h4 (hD3 G)
  have h6 : Entailment.Provable T (∼P ⊥ 🡒 ∼P G) := provable_contrapose h5
  have h7 : Entailment.Provable T (∼P ⊥ 🡒 G) := provable_imp_trans h6 hnPG_to_G
  have hG : Entailment.Provable T G := provable_mp h7 hNotPBot
  have hPG : Entailment.Provable T (P G) := hD1 G hG
  have hnPG : Entailment.Provable T (∼P G) := provable_mp hG_to_nPG hG
  exact hCon (provable_cut_bot hPG hnPG)

end Logic

/- Discharge one extra hypothesis, preserving the multiset of other axioms. -/
namespace Fragment
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem discharge {T U : SetTheory} {σ : SetTheorySentence} (sub : T ⊆ U)
    (bad : Entailment.Provable (insert σ T) ⊥) :
    Entailment.Provable U (∼σ) := by
  classical
  obtain ⟨⟨A, hA, d⟩⟩ := bad
  let B := A.filter (fun ψ => ψ ≠ σ)
  have hB : ∀ ψ ∈ B, ψ ∈ U := by
    intro ψ hp
    obtain ⟨h, ne⟩ := Multiset.mem_filter.mp hp
    exact sub ((Set.mem_insert_iff.mp (hA ψ h)).resolve_left ne)
  refine ⟨⟨B, hB, ?_⟩⟩
  let Γ : Sequent ℒₛₑₜ := (⦃∼σ⦄ + ∼B).map Rewriting.emb
  change Derivation Γ
  have db : Derivation (Γ + ⦃(⊥ : Proposition ℒₛₑₜ)⦄) := by
    refine Derivation.contraction d ?_
    intro x hx
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hx
    rcases Multiset.mem_add.mp hφ with h | h
    · have e : φ = ⊥ := Multiset.mem_singleton.mp h
      subst φ
      exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton.mpr rfl))
    · obtain ⟨ψ, hψ, rfl⟩ := Multiset.mem_map.mp h
      refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨∼ψ, ?_, rfl⟩))
      apply Multiset.mem_add.mpr
      by_cases heq : ψ = σ
      · exact Or.inl (Multiset.mem_singleton.mpr (congrArg (∼·) heq))
      · exact Or.inr (Multiset.mem_map.mpr ⟨ψ, Multiset.mem_filter.mpr ⟨hψ, heq⟩, rfl⟩)
  have dt : Derivation ((0 : Sequent ℒₛₑₜ) + ⦃∼(⊥ : Proposition ℒₛₑₜ)⦄) := by
    rw [zero_add]
    exact Derivation.verum
  exact (add_zero Γ) ▸ Derivation.cut db dt

end Fragment


open Constant14

/-- The halting history is unprovable, and halting entails that history internally. -/
def H1 : Prop :=
  let history (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)) : SetTheorySentence :=
    f“∃ r ∈ !function.dfn (!(configSet (n + 1))) (!isω),
      !value.dfn r (!zero) = (!initialConfig) ∧
      (∀ t ∈ !isω, !value.dfn r (!succ.dfn t) =
        !value.dfn (!(nextStep (n + 1) (instructionTable M))) (!value.dfn r t)) ∧
      ∃ t ∈ !isω, ∃ m ∈ !integers, ∃ g ∈ !function.dfn (!(numeral 2)) (!integers),
        !value.dfn r t = !kpair.dfn (!(numeral n)) (!kpair.dfn m g)”
  (𝗭𝗙𝗖 ⊬ history 230 exTab.choose) ∧
  Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts exTab.choose 🡒 history 230 exTab.choose)
/-- Nonhalting inside an arbitrary model supplies the K proof system
over that model's own naturals. The four operations and the class of
derivable codes are definable, so internal induction is available. -/
def H2 : Prop :=
  let T {V : Type} {n : ℕ} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) :=
    exEv.choose m e Empty.elim φ
  ∀ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙𝗖, T m ![] φ) →
    T m ![] (∼Constant14.halts exTab.choose) →
    ∃ (κ : Fin 4 → SetTheorySemisentence 3) (θ : SetTheorySemisentence 1)
      (g : Fin 4 → {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x}),
      (∀ i a b c, g i a b = c ↔ T m ![a.1,b.1,c.1] (κ i)) ∧
      exCal.choose (fun x y => m x.1 y.1) g (fun x => T m ![x.1] θ)

/-- Realize each theorem in a universe with no internal coded model of ZFC.
A consistent definable K calculus there would give a structure with classes. -/
def H3 : Prop :=
  let T {V : Type} {n : ℕ} (m : V → V → Prop) (e : Fin n → V) (φ : SetTheorySemisentence n) :=
    exEv.choose m e Empty.elim φ
  ∀ σ : SetTheorySentence, Entailment.Provable 𝗭𝗙𝗖 σ →
    ∃ (V : Type) (m : V → V → Prop),
      (∀ φ ∈ 𝗭𝗙𝗖, T m ![] φ) ∧ T m ![] exNo.choose ∧ T m ![] σ ∧
      ∀ (κ : Fin 4 → SetTheorySemisentence 3) (θ : SetTheorySemisentence 1)
        (g : Fin 4 → {x // exN.choose m x} → {x // exN.choose m x} → {x // exN.choose m x}),
        (∀ i a b c, g i a b = c ↔ T m ![a.1,b.1,c.1] (κ i)) →
        exCal.choose (fun x y => m x.1 y.1) g (fun x => T m ![x.1] θ) →
        exWorld.choose m

/-- The set-theoretic part. From a K structure with classes obtain
a structure satisfying the single axioms including choice, with unary
classes and maps closed under the operations in exLaws. -/
def H4 : Prop :=
  ∀ (V : Type) (m : V → V → Prop), (∀ φ ∈ 𝗭𝗙𝗖, exEv.choose m ![] Empty.elim φ) →
    exWorld.choose m → exLaws.choose m


/-- The machine is fixed, and even an infinite subtheory is allowed. -/
theorem uniform : H1 → H2 → H3 → H4 →
  let history (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)) : SetTheorySentence :=
    f“∃ r ∈ !function.dfn (!(configSet (n + 1))) (!isω),
      !value.dfn r (!zero) = (!initialConfig) ∧
      (∀ t ∈ !isω, !value.dfn r (!succ.dfn t) =
        !value.dfn (!(nextStep (n + 1) (instructionTable M))) (!value.dfn r t)) ∧
      ∃ t ∈ !isω, ∃ m ∈ !integers, ∃ g ∈ !function.dfn (!(numeral 2)) (!integers),
        !value.dfn r t = !kpair.dfn (!(numeral n)) (!kpair.dfn m g)”
  ∀ T : SetTheory, T ⊆ 𝗭𝗙𝗖 →
    (insert (history 230 exTab.choose) T ⊬ ⊥) ∧
    (insert (∼history 230 exTab.choose) T ⊬ ⊥) := by
  intro hhistory hmachine hmodel hsets history T sub
  obtain ⟨hunprovable, hforward⟩ := hhistory
  constructor
  · intro hbad
    have hnothalt := Logic.provable_mp (Logic.provable_contrapose hforward)
      (Fragment.discharge sub hbad)
    obtain ⟨V,m,hv,hn,hnot,henkin⟩ := hmodel _ hnothalt
    obtain ⟨κ,θ,g,hg,hcal⟩ := hmachine V m hv hnot
    exact testsSuffice m (fun p hp => hv p (Or.inl hp))
      (hsets V m hv (henkin κ θ g hg hcal)) hn
  · intro hbad
    have h := Fragment.discharge sub hbad
    rw [Logic.neg_neg_sf] at h
    exact hunprovable h

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_upper_bound_R2.H2 := by
  intro hhistory hmachine hmodel hsets F sub
  exact ⟨⟨⟨229,by decide⟩,exTab.choose⟩,uniform hhistory hmachine hmodel hsets _ sub⟩

end OMA.R_Constant14_c14_upper_bound_R2_H2_R1
