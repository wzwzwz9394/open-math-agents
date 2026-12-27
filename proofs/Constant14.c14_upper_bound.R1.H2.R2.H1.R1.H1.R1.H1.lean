import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H1_R1
/-!
# A presentation-stable model predicate for ZFC

Use a certificate recording an infinite supply of coordinate names and a nonempty
space of assignments admitting one-coordinate edits. The cylindric operations in
the hypothesis represent the truth set of every standard formula, since only
finitely many names occur free. The image clause then gives replacement, and
separation follows by sending failed tests to a fixed successful value.

For iteration, allow a certificate to be presented inside an arbitrary coded graph.
Decoding a further graph takes only separation on the ambient domain and its square.
This avoids requiring internal sequences to exhaust an external function space.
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
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

/-- Only finite changes of assignments are needed, even for nonstandard models. -/
structure Frame {X : Type} (M : X → X → Prop) where
  I : Type
  S : Type
  inf : Infinite I
  z : I
  o : I
  ne : z ≠ o
  start : S
  v : S → I → X
  edit : ∀ s i x, ∃ t, v t i = x ∧ ∀ j, j ≠ i → v t j = v s j
  real : (S → Prop) → Prop
  eq : ∀ i j, real (fun s => v s i = v s j)
  mem : ∀ i j, real (fun s => M (v s i) (v s j))
  nand : ∀ {p q}, real p → real q → real (fun s => ¬(p s ∧ q s))
  project : ∀ {p}, real p → ∀ i, real (fun s => ∃ t, p t ∧ ∀ j, j ≠ i → v t j = v s j)
  image : ∀ {p}, real p → ∀ s,
    let R := fun x y => ∃ t, p t ∧ v t z = x ∧ v t o = y ∧
      ∀ j, j ≠ z → j ≠ o → v t j = v s j
    (∀ x, ∃! y, R x y) → ∀ a, ∃ b, ∀ y, M y b ↔ ∃ x, M x a ∧ R x y

namespace Frame
variable {X : Type} {M : X → X → Prop} (F : Frame M)

lemma extReal {p q : F.S → Prop} (h : F.real p) (e : ∀ s, p s ↔ q s) : F.real q :=
  (show p = q from funext fun s => propext (e s)) ▸ h

lemma negR {p : F.S → Prop} (h : F.real p) : F.real (fun s => ¬p s) :=
  F.extReal (F.nand h h) fun _ => not_congr and_self_iff

lemma andR {p q : F.S → Prop} (a : F.real p) (b : F.real q) :
    F.real (fun s => p s ∧ q s) :=
  F.extReal (F.negR (F.nand a b)) fun _ => not_not

lemma orR {p q : F.S → Prop} (a : F.real p) (b : F.real q) :
    F.real (fun s => p s ∨ q s) :=
  F.extReal (F.nand (F.negR a) (F.negR b)) fun s => by tauto

lemma existsR {p : X → F.S → Prop} (i : F.I)
    (hp : F.real (fun t => p (F.v t i) t))
    (he : ∀ t s, (∀ j, j ≠ i → F.v t j = F.v s j) → ∀ x, p x t ↔ p x s) :
    F.real (fun s => ∃ x, p x s) := by
  refine F.extReal (F.project hp i) fun s => ?_
  constructor
  · rintro ⟨t, h, ht⟩
    exact ⟨_, (he t s ht _).mp h⟩
  · rintro ⟨x, hx⟩
    obtain ⟨t, h, ht⟩ := F.edit s i x
    exact ⟨t, by rw [h]; exact (he t s ht _).mpr hx, ht⟩

lemma termIndex {n : ℕ} (b : Fin n → F.I) (a : ℕ → F.I)
    (t : Semiterm ℒₛₑₜ ℕ n) :
    ∃ i, ∀ s, exTv.choose (F.v s ∘ b) (F.v s ∘ a) t = F.v s i := by
  cases t with
  | bvar i => exact ⟨b i, fun s => tv_bvar _ _ _⟩
  | fvar i => exact ⟨a i, fun s => tv_fvar _ _ _⟩
  | func f _ => exact f.elim

lemma bindR {n : ℕ} (φ : Semiproposition ℒₛₑₜ (n+1)) (a : ℕ → F.I)
    (ih : ∀ c : Fin (n+1) → F.I, F.real fun s => exEv.choose M (F.v s ∘ c) (F.v s ∘ a) φ)
    (b : Fin n → F.I) :
    F.real (fun s => ∃ x, exEv.choose M (x :> F.v s ∘ b) (F.v s ∘ a) φ) := by
  let := F.inf
  obtain ⟨i, hi⟩ := ((Set.finite_range b).union (φ.freeVariables.finite_toSet.image a)).exists_notMem
  refine F.existsR (p := fun x s => exEv.choose M (x :> F.v s ∘ b) (F.v s ∘ a) φ) i ?_ ?_
  · refine F.extReal (ih (i :> b)) fun s => ev_congr M φ ?_ rfl
    funext k; cases k using Fin.cases <;> rfl
  · intro t s h x
    have hb : F.v t ∘ b = F.v s ∘ b := funext fun k =>
      h (b k) fun e => hi (Or.inl ⟨k, e⟩)
    rw [hb]
    exact ev_congr_fv M φ _ _ _ fun k hk => h (a k) fun e => hi (Or.inr ⟨k, hk, e⟩)

lemma formulaR {n : ℕ} (φ : Semiproposition ℒₛₑₜ n) (a : ℕ → F.I) :
    ∀ b : Fin n → F.I, F.real fun s => exEv.choose M (F.v s ∘ b) (F.v s ∘ a) φ := by
  induction φ with
  | verum =>
    intro b; refine F.extReal (F.eq F.z F.z) fun s => ?_
    rw [ev_verum_raw]; simp
  | falsum =>
    intro b; refine F.extReal (F.negR (F.eq F.z F.z)) fun s => ?_
    rw [ev_falsum_raw]; simp
  | rel r w =>
    intro b; cases r with
    | eq =>
      obtain ⟨i, hi⟩ := F.termIndex b a (w 0)
      obtain ⟨j, hj⟩ := F.termIndex b a (w 1)
      refine F.extReal (F.eq i j) fun s => ?_
      rw [ev_rel_eq, hi, hj]
    | mem =>
      obtain ⟨i, hi⟩ := F.termIndex b a (w 0)
      obtain ⟨j, hj⟩ := F.termIndex b a (w 1)
      refine F.extReal (F.mem i j) fun s => ?_
      rw [ev_rel_mem, hi, hj]
  | nrel r w =>
    intro b; cases r with
    | eq =>
      obtain ⟨i, hi⟩ := F.termIndex b a (w 0)
      obtain ⟨j, hj⟩ := F.termIndex b a (w 1)
      refine F.extReal (F.negR (F.eq i j)) fun s => ?_
      rw [ev_nrel_eq, hi, hj]
    | mem =>
      obtain ⟨i, hi⟩ := F.termIndex b a (w 0)
      obtain ⟨j, hj⟩ := F.termIndex b a (w 1)
      refine F.extReal (F.negR (F.mem i j)) fun s => ?_
      rw [ev_nrel_mem, hi, hj]
  | and _ _ h k => exact fun b => F.extReal (F.andR (h b) (k b)) fun s => (ev_and_raw M _ _ _ _).symm
  | or _ _ h k => exact fun b => F.extReal (F.orR (h b) (k b)) fun s => (ev_or_raw M _ _ _ _).symm
  | exs φ h => exact fun b => F.extReal (F.bindR φ a h b) fun s => (ev_exs_raw M _ _ _).symm
  | all φ h =>
    intro b
    have h' : ∀ c : Fin _ → F.I, F.real fun s => exEv.choose M (F.v s ∘ c) (F.v s ∘ a) (∼φ) :=
      fun c => F.extReal (F.negR (h c)) fun s => (ev_neg M _ _ _).symm
    refine F.extReal (F.negR (F.bindR (∼φ) a h' b)) fun s => ?_
    simp only [ev_all_raw, ev_neg, not_exists, not_not]

end Frame
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

namespace Frame
variable {X : Type} {M : X → X → Prop} (F : Frame M)

lemma params (ε : ℕ → X) (u : Finset ℕ) :
    ∃ (a : ℕ → F.I) (s : F.S), ∀ t,
      (∀ j, j ≠ F.z → j ≠ F.o → F.v t j = F.v s j) →
      ∀ k ∈ u, F.v t (a k) = ε k := by
  letI := F.inf
  let A : Set F.I := {F.z, F.o}
  have hA : A.Finite := Set.Finite.insert _ (Set.finite_singleton _)
  let e := Set.Infinite.natEmbedding Aᶜ hA.infinite_compl
  let a : ℕ → F.I := fun i => (e i).val
  have inj : Function.Injective a := fun _ _ h => e.injective (Subtype.ext h)
  have fill : ∃ s, ∀ k ∈ u, F.v s (a k) = ε k := by
    induction u using Finset.induction_on with
    | empty => exact ⟨F.start, by simp⟩
    | @insert k u h ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, ht, ht'⟩ := F.edit s (a k) (ε k)
      refine ⟨t, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ht
      · exact (ht' _ fun he => h (inj he ▸ hj)).trans (hs j hj)
  obtain ⟨s, hs⟩ := fill
  refine ⟨a, s, fun t ht k hk => ?_⟩
  have h : a k ∉ A := (e k).property
  exact (ht _ (fun e => h (Or.inl e)) (fun e => h (Or.inr e))).trans (hs k hk)

lemma rangeOf {p : F.S → Prop} (hp : F.real p) (s : F.S) (R : X → X → Prop)
    (he : ∀ t, (∀ j, j ≠ F.z → j ≠ F.o → F.v t j = F.v s j) →
      (p t ↔ R (F.v t F.z) (F.v t F.o))) (hr : ∀ x, ∃! y, R x y) :
    ∀ a, ∃ b, ∀ y, M y b ↔ ∃ x, M x a ∧ R x y := by
  have eqr : (fun x y => ∃ t, p t ∧ F.v t F.z = x ∧ F.v t F.o = y ∧
      ∀ j, j ≠ F.z → j ≠ F.o → F.v t j = F.v s j) = R := by
    funext x y; apply propext
    constructor
    · rintro ⟨t, h, rfl, rfl, ht⟩; exact (he t ht).mp h
    · intro h
      obtain ⟨u, hu, hu'⟩ := F.edit s F.z x
      obtain ⟨t, hy, ht⟩ := F.edit u F.o y
      have hx := (ht F.z F.ne).trans hu
      have hrest := fun j hz ho => (ht j ho).trans (hu' j hz)
      refine ⟨t, (he t hrest).mpr ?_, hx, hy, hrest⟩
      rwa [hx, hy]
  rw [← eqr] at hr ⊢
  exact F.image hp s hr

include F
lemma replaceR (φ : SetTheorySemiproposition 2) (ε : ℕ → X)
    (hr : ∀ x, ∃! y, exEv.choose M ![x, y] ε φ) :
    ∀ a, ∃ b, ∀ y, M y b ↔ ∃ x, M x a ∧ exEv.choose M ![x, y] ε φ := by
  obtain ⟨a, s, hs⟩ := F.params ε φ.freeVariables
  refine F.rangeOf (F.formulaR φ a ![F.z,F.o]) s
    (fun x y => exEv.choose M ![x,y] ε φ) ?_ hr
  intro t ht
  refine (ev_congr M φ ?_ rfl).trans (ev_congr_fv M φ _ _ ε (hs t ht))
  funext i; fin_cases i <;> rfl

lemma separateR (empty : ∃ b, ∀ y, ¬M y b) (φ : SetTheorySemiproposition 1)
    (ε : ℕ → X) (b : X) :
    ∃ c, ∀ y, M y c ↔ M y b ∧ exEv.choose M ![y] ε φ := by
  let P := fun x => exEv.choose M ![x] ε φ
  by_cases h : ∃ x, M x b ∧ P x
  · obtain ⟨w, hw, hp⟩ := h
    obtain ⟨a, s, hs⟩ := F.params (Nat.casesOn · w ε) (insert 0 (φ.freeVariables.image Nat.succ))
    let l := fun k => a (k+1)
    let R := fun x y => (P x ∧ y = x) ∨ (¬P x ∧ y = w)
    have hr : ∀ x, ∃! y, R x y := by
      intro x; by_cases hx : P x
      · simp [R, hx]
      · simp [R, hx]
    have p := F.formulaR φ l ![F.z]
    have q := F.orR (F.andR p (F.eq F.o F.z)) (F.andR (F.negR p) (F.eq F.o (a 0)))
    have hq : ∃ c, ∀ y, M y c ↔ ∃ x, M x b ∧ R x y := by
      refine F.rangeOf q s R ?_ hr b
      intro t ht
      have hw' : F.v t (a 0) = w := hs t ht 0 (Finset.mem_insert_self _ _)
      have he : exEv.choose M (F.v t ∘ ![F.z]) (F.v t ∘ l) φ ↔ P (F.v t F.z) := by
        refine (ev_congr M φ ?_ rfl).trans (ev_congr_fv M φ _ _ ε ?_)
        · funext i; fin_cases i; rfl
        · exact fun k hk => hs t ht (k+1) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Nat.succ hk))
      dsimp only [R]; rw [he, hw']
    obtain ⟨c, hc⟩ := hq
    refine ⟨c, fun y => (hc y).trans ?_⟩
    constructor
    · rintro ⟨x, hx, (⟨hpx, rfl⟩ | ⟨_, rfl⟩)⟩
      · exact ⟨hx, hpx⟩
      · exact ⟨hw, hp⟩
    · exact fun hy => ⟨y, hy.1, Or.inl ⟨hy.2, rfl⟩⟩
  · obtain ⟨c, hc⟩ := empty
    exact ⟨c, fun y => iff_of_false (hc y) fun h' => h ⟨y, h'⟩⟩

end Frame
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

lemma call1 {V ξ : Type} (m : V → V → Prop) {n : ℕ} (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ 1) (t0 : Semiterm ℒₛₑₜ ξ n) :
    exEv.choose m e ε (φ ⇜ ![t0]) ↔
      exEv.choose m ![exTv.choose e ε t0] ε φ := by
  rw [ev_subst]; refine ev_congr m φ ?_ rfl
  funext i; fin_cases i <;> rfl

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

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

def singles : SetTheorySentence := Axiom.empty ⋏ Axiom.extentionality ⋏
    Axiom.pairing ⋏ Axiom.union ⋏ Axiom.power ⋏ Axiom.infinity ⋏ Axiom.foundation ⋏ Axiom.choice

abbrev Sat {V : Type} (m : V → V → Prop) (φ : SetTheorySentence) :=
  exEv.choose m Fin.elim0 Empty.elim φ
abbrev Models {V : Type} (m : V → V → Prop) := ∀ ψ ∈ 𝗭𝗙𝗖, Sat m ψ
abbrev ZFM {V : Type} (m : V → V → Prop) := ∀ ψ ∈ 𝗭𝗙, Sat m ψ

-- Adapted from the equality cases of the root reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a4d127c85296f6f4d1f327c0abb9aac6ec19418/reductions/Constant14.c14_upper_bound.R1.lean#L538-L582 (via LTS Wiki)
lemma equalitySat {X : Type} (M : X → X → Prop) (ψ : SetTheorySentence)
    (h : ψ ∈ 𝗘𝗤 ℒₛₑₜ) : Sat M ψ := by
  unfold Sat
  cases h with
  | refl => unfold Theory.Eq.refl; simp only [ev_all, ev_eq_op, tv_bvar]; exact fun _ => trivial
  | symm =>
    unfold Theory.Eq.symm
    simp only [ev_all, ev_imp, ev_eq_op, tv_bvar]
    exact fun _ _ => Eq.symm
  | trans =>
    unfold Theory.Eq.trans
    simp only [ev_all, ev_imp, ev_eq_op, tv_bvar]
    exact fun _ _ _ => Eq.trans
  | funcExt f => exact f.elim
  | relExt r =>
    unfold Theory.Eq.relExt
    rw [ev_allClosure_iff]; intro b
    cases r with
    | eq =>
      rw [ev_imp, ev_imp, ev_rel_eq, ev_rel_eq]
      intro hc hr
      simp only [Matrix.conj, Matrix.vecTail, Function.comp_apply, ev_and, ev_verum,
        ev_eq_op, tv_bvar] at hc
      simp only [tv_bvar] at hr ⊢
      exact hc.1.symm.trans (hr.trans hc.2.1)
    | mem =>
      rw [ev_imp, ev_imp, ev_rel_mem, ev_rel_mem]
      intro hc hr
      simp only [Matrix.conj, Matrix.vecTail, Function.comp_apply, ev_and, ev_verum,
        ev_eq_op, tv_bvar] at hc
      simp only [tv_bvar] at hr ⊢
      exact (congrArg₂ M hc.1 hc.2.1).mp hr

lemma Frame.models {X : Type} {M : X → X → Prop} (F : Frame M) (h : Sat M singles) :
    Models M := by
  unfold Sat singles at h
  simp only [ev_and] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have empty := h0
  unfold Axiom.empty at empty
  simp only [ev_exs, ev_all, ev_neg, ev_mem_op, tv_bvar] at empty
  intro ψ hψ
  rcases hψ with hψ | hψ
  · cases hψ with
    | axiom_of_equality ψ h => exact equalitySat M ψ h
    | axiom_of_empty_set => exact h0
    | axiom_of_extentionality => exact h1
    | axiom_of_pairing => exact h2
    | axiom_of_union => exact h3
    | axiom_of_power_set => exact h4
    | axiom_of_infinity => exact h5
    | axiom_of_foundation => exact h6
    | axiom_of_separation φ =>
      unfold Sat Axiom.separationSchema
      rw [ev_univCl_iff M (F.v F.start F.z)]
      intro ε
      simp only [ev_all, ev_exs, ev_iff, ev_mem_op, ev_and, call1, tv_bvar]
      exact F.separateR empty φ ε
    | axiom_of_replacement φ =>
      unfold Sat Axiom.replacementSchema
      rw [ev_univCl_iff M (F.v F.start F.z)]
      intro ε
      simp only [ev_imp, ev_all, ev_existsUnique, ev_exs, ev_iff, ev_mem_op,
        ev_bexsMem, call2, tv_bvar]
      exact F.replaceR φ ε
  · change ψ = Axiom.choice at hψ
    subst ψ; exact h7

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

lemma relTwo {V : Type} (m : V → V → Prop) (A E : V) (a : SetTheorySemisentence 2)
    (x y : Dom m A) :
    Eval m ![x.val,y.val,A,E] (rel a) ↔ Eval (graph m A E) ![x,y] a := by
  have h := relEval m A E a ![x,y]
  have he : extendEnv m A E ![x,y] = ![x.val,y.val,A,E] := by funext i; fin_cases i <;> rfl
  rw [he] at h; exact h

lemma relEdge {V : Type} (m : V → V → Prop) (A E : V) (x y e : Dom m A) :
    Eval m ![x.val,y.val,e.val,A,E] (rel qForm) ↔ edge (graph m A E) e x y := by
  have h := relEval m A E qForm ![x,y,e]
  have he : extendEnv m A E ![x,y,e] = ![x.val,y.val,e.val,A,E] := by funext i; fin_cases i <;> rfl
  rw [he] at h; exact h.trans (qEval _ _ _ _)

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

/-- A bijection preserving the membership relation transports every formula. -/
structure Matches {X V : Type} (M : X → X → Prop) (m : V → V → Prop) (f : X → V) : Prop where
  bij : Function.Bijective f
  obs : ∀ x y, M x y ↔ m (f x) (f y)

namespace Matches
variable {X V : Type} {M : X → X → Prop} {m : V → V → Prop} {f : X → V}
    (h : Matches M m f)
include h

lemma eval {n : ℕ} (e : Fin n → X) (φ : SetTheorySemisentence n) :
    Eval M e φ ↔ Eval m (f ∘ e) φ := by
  have tv : ∀ {k} (d : Fin k → X) (t : Semiterm ℒₛₑₜ Empty k),
      exTv.choose (f ∘ d) Empty.elim t = f (exTv.choose d Empty.elim t) := by
    intro k d t; cases t with
    | bvar i => rw [tv_bvar, tv_bvar]; rfl
    | fvar x => exact x.elim
    | func g _ => exact g.elim
  have push : ∀ {k} (d : Fin k → X) (x : X), (f x :> f ∘ d) = f ∘ (x :> d) := by
    intro k d x; funext i; cases i using Fin.cases <;> rfl
  unfold Eval
  induction φ with
  | verum => rw [ev_verum_raw, ev_verum_raw]
  | falsum => rw [ev_falsum_raw, ev_falsum_raw]
  | rel r v => cases r with
    | eq => rw [ev_rel_eq, ev_rel_eq, tv, tv, h.bij.1.eq_iff]
    | mem => rw [ev_rel_mem, ev_rel_mem, tv, tv]; exact h.obs _ _
  | nrel r v => cases r with
    | eq => rw [ev_nrel_eq, ev_nrel_eq, tv, tv, ne_eq, ne_eq, h.bij.1.eq_iff]
    | mem => rw [ev_nrel_mem, ev_nrel_mem, tv, tv]; exact not_congr (h.obs _ _)
  | and φ ψ ih ik => rw [ev_and_raw, ev_and_raw]; exact and_congr (ih e) (ik e)
  | or φ ψ ih ik => rw [ev_or_raw, ev_or_raw]; exact or_congr (ih e) (ik e)
  | all φ ih =>
    rw [ev_all_raw, ev_all_raw, h.bij.2.forall]
    exact forall_congr' fun x => by rw [push]; exact ih _
  | exs φ ih =>
    rw [ev_exs_raw, ev_exs_raw, h.bij.2.exists]
    exact exists_congr fun x => by rw [push]; exact ih _

lemma sentence (φ : SetTheorySentence) : Sat M φ ↔ Sat m φ :=
  (h.eval Fin.elim0 φ).trans (ev_congr m φ (Subsingleton.elim _ _) rfl)

lemma two (x y : X) (φ : SetTheorySemisentence 2) :
    Eval M ![x,y] φ ↔ Eval m ![f x, f y] φ := by
  refine (h.eval ![x,y] φ).trans (ev_congr m φ ?_ rfl)
  funext i; fin_cases i <;> rfl

lemma edges (e x y : X) : edge M e x y ↔ edge m (f e) (f x) (f y) := by
  rw [← qEval, ← qEval]
  refine (h.eval ![x,y,e] qForm).trans (ev_congr m qForm ?_ rfl)
  funext i; fin_cases i <;> rfl

end Matches

/-- The decoded domain is the direct image of the smaller domain. Only the
edges between its members matter. -/
structure Copy {X V : Type} (M : X → X → Prop) (m : V → V → Prop)
    (f : X → V) (a e : X) (A E : V) : Prop where
  inj : Function.Injective f
  dom : ∀ z, m z A ↔ ∃ x, M x a ∧ f x = z
  obs : ∀ x y, M x a → M y a → (edge M e x y ↔ edge m E (f x) (f y))

namespace Copy
variable {X V : Type} {M : X → X → Prop} {m : V → V → Prop} {f : X → V}
  {a e : X} {A E : V}

def lift (h : Copy M m f a e A E) (x : Dom M a) : Dom m A :=
  ⟨f x.val, (h.dom _).mpr ⟨x.val, x.property, rfl⟩⟩

lemma matchLift (h : Copy M m f a e A E) : Matches (graph M a e) (graph m A E) h.lift := by
  refine ⟨⟨fun x y he => Subtype.ext (h.inj (congrArg Subtype.val he)), ?_⟩,
    fun x y => h.obs _ _ x.property y.property⟩
  intro z
  obtain ⟨x, hx, he⟩ := (h.dom z.val).mp z.property
  exact ⟨⟨x,hx⟩, Subtype.ext he⟩

lemma through {b g : X} {B G : V} {u v : Dom M b}
    (h : Copy M m f a e A E) (k : Copy M m f b g B G)
    (w : Copy (graph M b g) M Subtype.val u v a e) :
    Copy (graph m B G) m Subtype.val (k.lift u) (k.lift v) A E := by
  refine ⟨Subtype.val_injective, fun z => ?_, fun x y hx hy => ?_⟩
  · rw [h.dom]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨t,ht,rfl⟩ := (w.dom x).mp hx
      exact ⟨k.lift t, (k.matchLift.obs t u).mp ht, rfl⟩
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨s,rfl⟩ := k.matchLift.bij.2 t
      exact ⟨s.val, (w.dom _).mpr ⟨s, (k.matchLift.obs _ _).mpr ht, rfl⟩, rfl⟩
  · obtain ⟨s,rfl⟩ := k.matchLift.bij.2 x
    obtain ⟨t,rfl⟩ := k.matchLift.bij.2 y
    have hs := (k.matchLift.obs _ _).mpr hx
    have ht := (k.matchLift.obs _ _).mpr hy
    exact (k.matchLift.edges v s t).symm.trans ((w.obs s t hs ht).trans
      (h.obs _ _ ((w.dom _).mpr ⟨s, hs, rfl⟩) ((w.dom _).mpr ⟨t, ht, rfl⟩)))

end Copy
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

noncomputable def relQ : SetTheorySemisentence 5 := rel qForm

lemma uncode (h : ZFM m) (A E : V) (a e : Dom m A) :
    ∃ B F, Copy (graph m A E) m Subtype.val a e B F := by
  obtain ⟨B,hB⟩ := cut h A ![a.val,E] qForm
  obtain ⟨P,hP⟩ := prod_ex h A
  let φ : SetTheorySemisentence 4 :=
    “p b D R. ∃ x ∈ D, ∃ y ∈ D, !kpair.dfn p x y ∧ !relQ x y b D R”
  obtain ⟨F,hF⟩ := cut h P ![e.val,A,E] φ
  refine ⟨B,F,Subtype.val_injective, fun z => ?_, fun x y _ _ => ?_⟩
  · rw [hB, qEval]
    constructor
    · rintro ⟨hz,he⟩; exact ⟨⟨z,hz⟩,he,rfl⟩
    · rintro ⟨x,he,rfl⟩; exact ⟨x.property,he⟩
  · have hf : ∀ p, m p F ↔ m p P ∧ ∃ x, m x A ∧ ∃ y, m y A ∧
        Eval m ![p,x,y] kpair.dfn ∧ Eval m ![x,y,e.val,A,E] (rel qForm) := by
      intro p; rw [hF]; unfold Eval φ
      simp only [ev_bexsMem, ev_and, call3, call5, tv_bvar]
      rfl
    rw [← relEdge]
    constructor
    · intro he
      obtain ⟨p,hp⟩ := kpair_exists h x.val y.val
      exact ⟨p, (hf p).mpr ⟨(hP p).mpr ⟨_,x.property,_,y.property,hp⟩,
        _,x.property,_,y.property,hp,he⟩, hp⟩
    · rintro ⟨p,hp,hk⟩
      obtain ⟨_,u,_,v,_,huv,he⟩ := (hf p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_inj h huv hk
      exact he

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

/-- A certificate may be presented directly, or in an arbitrary coded
ambient structure. This second choice makes the assertion stable under
nesting. It requires no correctness assumption on the ambient structure. -/
noncomputable def liftP (p : SetTheorySemisentence 2) : SetTheorySemisentence 4 := rel p

noncomputable def wrapped (p : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  p ⋎ “A E. ∃ B F, ∃ a ∈ B, ∃ e ∈ B, !(liftP p) a e B F ∧
    (∀ x, x ∈ A ↔ x ∈ B ∧ !qForm x a F) ∧
    ∀ x ∈ A, ∀ y ∈ A, !qForm x y E ↔ !relQ x y e B F”

def WSat {V : Type} (p : SetTheorySemisentence 2) (m : V → V → Prop) (A E : V) :=
  Eval m ![A,E] p ∨ ∃ (B F : V) (a e : Dom m B), Eval (graph m B F) ![a,e] p ∧
    Copy (graph m B F) m Subtype.val a e A E

lemma wrappedEval {V : Type} (p : SetTheorySemisentence 2) (m : V → V → Prop) (A E : V) :
    Eval m ![A,E] (wrapped p) ↔ WSat p m A E := by
  unfold Eval wrapped WSat
  rw [ev_or]
  refine or_congr Iff.rfl ?_
  simp only [ev_exs, ev_bexsMem, ev_and, ev_all, ev_ballMem, ev_iff, ev_mem_op,
    call3, call4, call5, tv_bvar]
  change (∃ B F a, m a B ∧ ∃ e, m e B ∧ Eval m ![a,e,B,F] (rel p) ∧
      (∀ x, m x A ↔ m x B ∧ Eval m ![x,a,F] qForm) ∧
      ∀ x, m x A → ∀ y, m y A → (Eval m ![x,y,E] qForm ↔ Eval m ![x,y,e,B,F] (rel qForm))) ↔ _
  constructor
  · rintro ⟨B,F,a,ha,e,he,hp,hd,hq⟩
    let u : Dom m B := ⟨a,ha⟩
    let v : Dom m B := ⟨e,he⟩
    refine ⟨B,F,u,v,(relTwo m B F p u v).mp hp,Subtype.val_injective,?_,?_⟩
    · intro z; rw [hd, qEval]
      constructor
      · rintro ⟨hz,h⟩; exact ⟨⟨z,hz⟩,h,rfl⟩
      · rintro ⟨x,h,rfl⟩; exact ⟨x.property,h⟩
    · intro x y hx hy
      have h := hq x.val ((hd _).mpr ⟨x.property,(qEval _ _ _ _).mpr hx⟩)
        y.val ((hd _).mpr ⟨y.property,(qEval _ _ _ _).mpr hy⟩)
      exact (relEdge m B F x y v).symm.trans (h.symm.trans (qEval _ _ _ _))
  · rintro ⟨B,F,a,e,hp,h⟩
    refine ⟨B,F,a.val,a.property,e.val,e.property,(relTwo m B F p a e).mpr hp,?_,?_⟩
    · intro x; rw [h.dom, qEval]
      constructor
      · rintro ⟨y,hy,rfl⟩; exact ⟨y.property,hy⟩
      · rintro ⟨hx,hy⟩; exact ⟨⟨x,hx⟩,hy,rfl⟩
    · intro x hx y hy
      obtain ⟨s,hs,rfl⟩ := (h.dom x).mp hx
      obtain ⟨t,ht,rfl⟩ := (h.dom y).mp hy
      exact (qEval _ _ _ _).trans ((h.obs s t hs ht).symm.trans (relEdge m B F s t e).symm)

lemma nest {V : Type} {m : V → V → Prop} (h : ZFM m) (A E : V)
    (p : SetTheorySemisentence 2) (a e : Dom m A)
    (hw : WSat p (graph m A E) a e) :
    ∃ B F, WSat p m B F ∧ ∃ f, Matches (graph (graph m A E) a e) (graph m B F) f := by
  obtain ⟨B,F,hc⟩ := uncode h A E a e
  refine ⟨B,F,?_,hc.lift,hc.matchLift⟩
  rcases hw with hp | ⟨b,g,u,v,hp,hw⟩
  · exact Or.inr ⟨A,E,a,e,hp,hc⟩
  · obtain ⟨D,G,hk⟩ := uncode h A E b g
    exact Or.inr ⟨D,G,hk.lift u,hk.lift v,(hk.matchLift.two u v p).mp hp,hc.through hk hw⟩

noncomputable def box (p : SetTheorySemisentence 2) (a : SetTheorySentence) : SetTheorySentence :=
  ∀¹ ∀¹ (wrapped p 🡒 rel a)

lemma boxEval {V : Type} (m : V → V → Prop) (p : SetTheorySemisentence 2) (a : SetTheorySentence) :
    Sat m (box p a) ↔ ∀ E A, WSat p m A E → Sat (graph m A E) a := by
  unfold Sat box; rw [ev_all]
  refine forall_congr' fun E => ?_
  rw [ev_all]; refine forall_congr' fun A => ?_
  rw [ev_imp]
  have he : (A :> E :> (Fin.elim0 : Fin 0 → V)) = ![A,E] := by funext i; fin_cases i <;> rfl
  rw [he]
  exact imp_congr (wrappedEval p m A E) (relZero m A E a)

lemma iteration (p : SetTheorySemisentence 2) (a : SetTheorySentence) :
    Entailment.Provable 𝗭𝗙𝗖 (box p a 🡒 box p (box p a)) := by
  refine complete _ fun V m h => (ev_imp m _ _ _ _).mpr fun ha => ?_
  refine (boxEval _ _ _).mpr fun E A _ => (boxEval _ _ _).mpr fun e b hb => ?_
  obtain ⟨B,F,hw,f,hf⟩ := nest (m := m) (fun ψ hψ => h ψ (Or.inl hψ)) A E p b e hb
  exact (hf.sentence a).mpr ((boxEval _ _ _).mp ha F B hw)

lemma valid (p : SetTheorySemisentence 2)
    (hp : ∀ (V : Type) (m : V → V → Prop) (A E : V), Eval m ![A,E] p → Models (graph m A E))
    (a : SetTheorySentence) (ha : a ∈ 𝗭𝗙𝗖) : Entailment.Provable 𝗭𝗙𝗖 (box p a) := by
  refine complete _ fun V m _ => (boxEval m p a).mpr fun E A hw => ?_
  rcases hw with hw | ⟨B,F,b,e,hb,hc⟩
  · exact hp V m A E hw a ha
  · exact (hc.matchLift.sentence a).mp (hp _ _ _ _ hb a ha)

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

def edgeF : SetTheorySemisentence 3 := f“x y E. !kpair.dfn x y ∈ E”
def sliceF : SetTheorySemisentence 5 :=
  let v := value.dfn
  let W := isω
  let K := Constant14.numeral
  f“x y X f S. ∃ g ∈ X, g ∈ S ∧ !v g (!(K 0)) = x ∧
 !v g (!(K 1)) = y ∧ ∀ j ∈ !W, j ≠ !(K 0) → j ≠ !(K 1) → !v g j = !v f j”

def closedF : SetTheorySemisentence 4 :=
  let v := value.dfn
  let W := isω
  let e := edgeF
  f“A E S C. E ⊆ !prod.dfn A A ∧ S = !function.dfn A (!W) ∧
 (∀ i ∈ !W, ∀ j ∈ !W, (∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !v f i = !v f j) ∧
 ∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !e (!v f i) (!v f j) E) ∧
 (∀ X ∈ C, ∀ Y ∈ C, ∃ Z ∈ C, ∀ f ∈ S, f ∈ Z ↔ ¬(f ∈ X ∧ f ∈ Y)) ∧
 ∀ X ∈ C, ∀ i ∈ !W, ∃ Y ∈ C, ∀ f ∈ S, f ∈ Y ↔ ∃ g ∈ X, g ∈ S ∧
 ∀ j ∈ !W, j ≠ i → !v g j = !v f j”

def replaceF : SetTheorySemisentence 4 :=
  let e := edgeF
  let r := sliceF
  “A E S C. ∀ X ∈ C, ∀ f ∈ S,
 (∀ x ∈ A, ∃! y, y ∈ A ∧ !r x y X f S) →
 ∀ a ∈ A, ∃ b ∈ A, ∀ y ∈ A, !e y b E ↔ ∃ x, !e x a E ∧ !r x y X f S”

def premise : SetTheorySemisentence 2 := “A E. ∃ S C, !closedF A E S C ∧ !replaceF A E S C”

def indexF : SetTheorySemisentence 3 :=
  “W z o. (∀ w, !isω w ↔ w = W) ∧
    (∀ x, !(Constant14.numeral 0) x ↔ x = z) ∧
    (∀ y, !(Constant14.numeral 1) y ↔ y = o) ∧
    z ∈ W ∧ o ∈ W ∧ z ≠ o ∧
    ∀ i ∈ W, i ∉ i ∧ ∃ j ∈ W, i ∈ j ∧ ∀ k ∈ i, k ∈ j”

def pairF : SetTheorySemisentence 2 :=
  “A E. ∀ x y, (!edgeF x y E ↔ !qForm x y E) ∧ (!edgeF x y E → x ∈ A)”

def statesF : SetTheorySemisentence 3 :=
  “A W S. (∃ f, f ∈ S) ∧
    (∀ f ∈ S, ∀ i ∈ W, ∃ x ∈ A, ∀ y, !value.dfn y f i ↔ y = x) ∧
    ∀ f ∈ S, ∀ i ∈ W, ∀ x ∈ A, ∃ g ∈ S, !value.dfn x g i ∧
      ∀ j ∈ W, j ≠ i → ∀ y, !value.dfn y f j → !value.dfn y g j”

/-- The additional finite clauses allow the certificate to be checked even
in a presentation whose ambient membership need not satisfy ZF. -/
noncomputable def cert : SetTheorySemisentence 2 :=
  rel singles ⋏ pairF ⋏ “A E. ∃ S C, !closedF A E S C ∧ !replaceF A E S C ∧
    ∃ W z o, !indexF W z o ∧ !statesF A W S”

variable {V : Type} (m : V → V → Prop)

def IndexOK (W z o : V) :=
  (∀ w, Eval m ![w] isω ↔ w = W) ∧
  (∀ x, Eval m ![x] (Constant14.numeral 0) ↔ x = z) ∧
  (∀ y, Eval m ![y] (Constant14.numeral 1) ↔ y = o) ∧
  m z W ∧ m o W ∧ z ≠ o ∧
  ∀ i, m i W → ¬m i i ∧ ∃ j, m j W ∧ m i j ∧ ∀ k, m k i → m k j

def PairOK (A E : V) :=
  ∀ x y, (Eval m ![x,y,E] edgeF ↔ edge m E x y) ∧ (Eval m ![x,y,E] edgeF → m x A)

def StatesOK (A W S : V) :=
  (∃ f, m f S) ∧
  (∀ f, m f S → ∀ i, m i W → ∃ x, m x A ∧ ∀ y, Eval m ![y,f,i] value.dfn ↔ y = x) ∧
  ∀ f, m f S → ∀ i, m i W → ∀ x, m x A → ∃ g, m g S ∧ Eval m ![x,g,i] value.dfn ∧
    ∀ j, m j W → j ≠ i → ∀ y, Eval m ![y,f,j] value.dfn → Eval m ![y,g,j] value.dfn

lemma indexEval (W z o : V) : Eval m ![W,z,o] indexF ↔ IndexOK m W z o := by
  unfold Eval indexF IndexOK
  simp only [ev_and, ev_all, ev_iff, ev_neg, ev_ballMem, ev_bexsMem, call1, ev_eq_op, ev_mem_op, tv_bvar]
  rfl

lemma pairEval (A E : V) : Eval m ![A,E] pairF ↔ PairOK m A E := by
  unfold Eval pairF PairOK
  simp only [ev_all, ev_and, ev_iff, ev_imp, call3, ev_mem_op, tv_bvar]
  exact forall_congr' fun x => forall_congr' fun y => and_congr (iff_congr Iff.rfl (qEval m x y E)) Iff.rfl

lemma statesEval (A W S : V) : Eval m ![A,W,S] statesF ↔ StatesOK m A W S := by
  unfold Eval statesF StatesOK
  simp only [ev_and, ev_all, ev_exs, ev_imp, ev_iff, ev_neg, ev_ballMem, ev_bexsMem,
    call3, ev_eq_op, ev_mem_op, tv_bvar]
  rfl

lemma premiseEval (A E : V) : Eval m ![A,E] premise ↔
    ∃ S C, Eval m ![A,E,S,C] closedF ∧ Eval m ![A,E,S,C] replaceF := by
  unfold Eval premise
  simp only [ev_exs, ev_and, call4, tv_bvar]; rfl

lemma certEval (A E : V) : Eval m ![A,E] cert ↔
    Sat (graph m A E) singles ∧ PairOK m A E ∧
    ∃ S C, Eval m ![A,E,S,C] closedF ∧ Eval m ![A,E,S,C] replaceF ∧
      ∃ W z o, IndexOK m W z o ∧ StatesOK m A W S := by
  unfold Eval cert
  rw [ev_and,ev_and]
  refine and_congr (relZero m A E singles) (and_congr (pairEval m A E) ?_)
  simp only [ev_exs, ev_and, call4, call3, tv_bvar]
  exact exists_congr fun S => exists_congr fun C => and_congr Iff.rfl (and_congr Iff.rfl
    (exists_congr fun W => exists_congr fun z => exists_congr fun o =>
      and_congr (indexEval m W z o) (statesEval m A W S)))

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

-- Variants of the parent reduction's nestF2 and nest2, at the other
-- arities used by the function-as-formula notation.
variable {V : Type} (m : V → V → Prop) {n : ℕ}

lemma nestF0 (φ : SetTheorySemisentence 1)
    (e : Fin n → V) (y : V) :
    exEv.choose m (y :> e) Empty.elim (Semiformula.nestFormulaeFunc φ ![]) ↔
      exEv.choose m ![y] Empty.elim φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [ev_imp, ev_verum, true_implies, ev_subst]
  refine ev_congr m φ ?_ rfl
  funext i; fin_cases i; exact tv_bvar _ _ _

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

lemma nest3 (φ : SetTheorySemisentence 3)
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

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

variable {V : Type} {m : V → V → Prop} {A E S C W z o : V}

lemma indexInfinite (h : IndexOK m W z o) : Infinite (Dom m W) := by
  obtain ⟨_,_,_,hz,_,_,h⟩ := h
  have step : ∀ i : Dom m W, ∃ j : Dom m W,
      {x | m x i.val} ⊂ {x | m x j.val} := by
    intro i
    obtain ⟨hi,j,hj,hij,hsub⟩ := h _ i.property
    exact ⟨⟨j,hj⟩, fun _ hx => hsub _ hx, fun back => hi (back hij)⟩
  choose next hn using step
  let u := fun n : ℕ => next^[n] (⟨z,hz⟩ : Dom m W)
  have mono : StrictMono (fun n => {x | m x (u n).val}) := by
    apply strictMono_nat_of_lt_succ
    intro n
    dsimp only [u]; rw [Function.iterate_succ_apply']; exact hn _
  exact Infinite.of_injective u (fun i j he => mono.injective (congrArg (fun t : Dom m W => {x | m x t.val}) he))

structure Env (m : V → V → Prop) (A E S C W z o : V) where
  idx : IndexOK m W z o
  pair : PairOK m A E
  states : StatesOK m A W S
  closed : Eval m ![A,E,S,C] closedF
  repl : Eval m ![A,E,S,C] replaceF
  v : Dom m S → Dom m W → Dom m A
  val : ∀ f i y, Eval m ![y,f.val,i.val] value.dfn ↔ y = (v f i).val

namespace Env
variable (H : Env m A E S C W z o)

def zero (H : Env m A E S C W z o) : Dom m W := ⟨z,H.idx.2.2.2.1⟩
def one (H : Env m A E S C W z o) : Dom m W := ⟨o,H.idx.2.2.2.2.1⟩

def Real (m : V → V → Prop) (S C : V) (p : Dom m S → Prop) :=
  ∃ X, m X C ∧ ∀ f : Dom m S, m f.val X ↔ p f

lemma edit (s : Dom m S) (i : Dom m W) (x : Dom m A) :
    ∃ t, H.v t i = x ∧ ∀ j, j ≠ i → H.v t j = H.v s j := by
  obtain ⟨g,hg,hx,he⟩ := H.states.2.2 _ s.property _ i.property _ x.property
  let t : Dom m S := ⟨g,hg⟩
  refine ⟨t,Subtype.ext ((H.val t i _).mp hx).symm,fun j hj => ?_⟩
  exact Subtype.ext ((H.val t j _).mp (he _ j.property (fun e => hj (Subtype.ext e))
    _ ((H.val s j _).mpr rfl))).symm

end Env
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
namespace Env
variable {V : Type} {m : V → V → Prop} {A E S C W z o : V} (H : Env m A E S C W z o)

def same (m : V → V → Prop) (f i g j : V) :=
  ∀ x, Eval m ![x,f,i] value.dfn → ∀ y, Eval m ![y,g,j] value.dfn → x = y

lemma sameEval (f g : Dom m S) (i j : Dom m W) :
    same m f.val i.val g.val j.val ↔ H.v f i = H.v g j := by
  constructor
  · exact fun h => Subtype.ext (h _ ((H.val f i _).mpr rfl) _ ((H.val g j _).mpr rfl))
  · intro h x hx y hy
    exact ((H.val f i x).mp hx).trans ((congrArg Subtype.val h).trans ((H.val g j y).mp hy).symm)

set_option maxHeartbeats 1000000 in
lemma closedRules :
    (∀ i j, Real m S C (fun s => H.v s i = H.v s j) ∧
      Real m S C (fun s => graph m A E (H.v s i) (H.v s j))) ∧
    (∀ {p q}, Real m S C p → Real m S C q → Real m S C (fun s => ¬(p s ∧ q s))) ∧
    (∀ {p}, Real m S C p → ∀ i, Real m S C (fun s => ∃ t, p t ∧
      ∀ j, j ≠ i → H.v t j = H.v s j)) := by
  have h := H.closed
  have hw := H.idx.1
  unfold Eval closedF at h
  unfold Eval at hw
  rw [ev_and] at h
  obtain ⟨_,h⟩ := h
  rw [ev_and,ev_and,ev_and] at h
  obtain ⟨_,ha,hn,hp⟩ := h
  simp only [ev_all, ev_imp, ev_iff, ev_and, ev_neg, ev_mem_op, ev_eq_op, ev_bexsMem,
    ev_ballMem, nest3, nestF2, nestF0, tv_bvar, Matrix.cons_val, hw, forall_eq] at ha hn hp
  refine ⟨?_,?_,?_⟩
  · intro i j
    obtain ⟨⟨X,hX,hx⟩,⟨Y,hY,hy⟩⟩ := ha i.val i.property j.val j.property
    refine ⟨⟨X,hX,fun s => (hx _ s.property).trans (H.sameEval s s i j)⟩,Y,hY,fun s => ?_⟩
    refine (hy _ s.property).trans ?_
    constructor
    · intro hv
      exact (H.pair _ _).1.mp (hv E _ _ ((H.val s i _).mpr rfl) ((H.val s j _).mpr rfl) rfl)
    · intro hv c b a hae hbe hc
      have h1 := (H.val s i a).mp hae
      have h2 := (H.val s j b).mp hbe
      subst a b c
      exact (H.pair _ _).1.mpr hv
  · rintro p q ⟨X,hX,hx⟩ ⟨Y,hY,hy⟩
    obtain ⟨Z,hZ,hz⟩ := hn X hX Y hY
    exact ⟨Z,hZ,fun s => (hz _ s.property).trans (not_congr (and_congr (hx s) (hy s)))⟩
  · rintro p ⟨X,hX,hx⟩ i
    obtain ⟨Y,hY,hy⟩ := hp X hX i.val i.property
    refine ⟨Y,hY,fun s => (hy _ s.property).trans ?_⟩
    constructor
    · rintro ⟨g,hg,hs,hj⟩
      let t : Dom m S := ⟨g,hs⟩
      exact ⟨t,(hx t).mp hg,fun j hji => (H.sameEval t s j j).mp
        (hj _ j.property fun e => hji (Subtype.ext e))⟩
    · rintro ⟨t,ht,hj⟩
      refine ⟨t.val,(hx t).mpr ht,t.property,fun j h jn => ?_⟩
      exact (H.sameEval t s ⟨j,h⟩ ⟨j,h⟩).mpr (hj _ fun e => jn (congrArg Subtype.val e))

end Env
end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
namespace Env
variable {V : Type} {m : V → V → Prop} {A E S C W z o : V} (H : Env m A E S C W z o)

def slice (p : Dom m S → Prop) (s : Dom m S) (x y : Dom m A) :=
  ∃ t, p t ∧ H.v t H.zero = x ∧ H.v t H.one = y ∧
    ∀ j, j ≠ H.zero → j ≠ H.one → H.v t j = H.v s j

lemma sliceEval {p : Dom m S → Prop} {X : V} (hx : ∀ t : Dom m S, m t.val X ↔ p t)
    (s : Dom m S) (x y : Dom m A) :
    Eval m ![x.val,y.val,X,s.val,S] sliceF ↔ H.slice p s x y := by
  obtain ⟨hw,hz,ho,_⟩ := H.idx
  unfold Eval at hw hz ho
  unfold Eval sliceF
  simp only [ev_all, ev_imp, ev_and, ev_neg, ev_mem_op, ev_eq_op, ev_bexsMem,
    ev_ballMem, nestF2, nestF0, tv_bvar, Matrix.cons_val, hw, hz, ho, forall_eq]
  constructor
  · rintro ⟨g,hg,hs,ha,hb,hj⟩
    let t : Dom m S := ⟨g,hs⟩
    refine ⟨t,(hx t).mp hg,Subtype.ext (ha _ ((H.val t H.zero _).mpr rfl)),
      Subtype.ext (hb _ ((H.val t H.one _).mpr rfl)),fun j h0 h1 => ?_⟩
    exact (H.sameEval t s j j).mp (hj _ j.property (fun e => h0 (Subtype.ext e))
      (fun e => h1 (Subtype.ext e)))
  · rintro ⟨t,ht,ha,hb,hj⟩
    refine ⟨t.val,(hx t).mpr ht,t.property,fun a h => ?_, fun b h => ?_,fun j h h0 h1 => ?_⟩
    · exact ((H.val t H.zero _).mp h).trans (congrArg Subtype.val ha)
    · exact ((H.val t H.one _).mp h).trans (congrArg Subtype.val hb)
    · exact (H.sameEval t s ⟨j,h⟩ ⟨j,h⟩).mpr
        (hj _ (fun e => h0 (congrArg Subtype.val e)) (fun e => h1 (congrArg Subtype.val e)))

lemma image {p : Dom m S → Prop} (hp : Real m S C p) (s : Dom m S)
    (hr : ∀ x, ∃! y, H.slice p s x y) (a : Dom m A) :
    ∃ b, ∀ y, graph m A E y b ↔ ∃ x, graph m A E x a ∧ H.slice p s x y := by
  obtain ⟨X,hX,hx⟩ := hp
  have h := H.repl
  unfold Eval replaceF at h
  simp only [ev_ballMem,ev_bexsMem,ev_existsUnique,ev_and,ev_imp,ev_iff,
    ev_exs,ev_mem_op,call5,call3,tv_bvar,Matrix.cons_val] at h
  have ht : ∀ x, m x A → ∃! y, m y A ∧ Eval m ![x,y,X,s.val,S] sliceF := by
    intro x ha
    let u : Dom m A := ⟨x,ha⟩
    obtain ⟨y,hy,hu⟩ := hr u
    refine ⟨y.val,⟨y.property,(H.sliceEval hx s u y).mpr hy⟩,fun w hw => ?_⟩
    exact congrArg Subtype.val (hu ⟨w,hw.1⟩ ((H.sliceEval hx s u _).mp hw.2))
  obtain ⟨b,hb,he⟩ := h X hX s.val s.property ht a.val a.property
  refine ⟨⟨b,hb⟩,fun y => (H.pair y.val b).1.symm.trans ((he _ y.property).trans ?_)⟩
  constructor
  · rintro ⟨x,hx',hy⟩
    let u : Dom m A := ⟨x,(H.pair x a.val).2 hx'⟩
    exact ⟨u,(H.pair _ _).1.mp hx',(H.sliceEval hx s u y).mp hy⟩
  · rintro ⟨u,hu,hy⟩
    exact ⟨u.val,(H.pair _ _).1.mpr hu,(H.sliceEval hx s u y).mpr hy⟩

include H
lemma build : Nonempty (Frame (graph m A E)) := by
  obtain ⟨h1,h2,h3⟩ := H.closedRules
  exact ⟨⟨Dom m W, Dom m S, indexInfinite H.idx, H.zero, H.one,
    fun e => H.idx.2.2.2.2.2.1 (congrArg Subtype.val e),
    ⟨H.states.1.choose,H.states.1.choose_spec⟩,H.v,H.edit,Real m S C,
    fun i j => (h1 i j).1,fun i j => (h1 i j).2,h2,h3,fun hp s => H.image hp s⟩⟩

end Env

lemma certModels (V : Type) (m : V → V → Prop) (A E : V) (hp : Eval m ![A,E] cert) :
    Models (graph m A E) := by
  obtain ⟨hs,he,S,C,hd,hr,W,z,o,hi,hv⟩ := (certEval m A E).mp hp
  have hval : ∀ (f : Dom m S) (i : Dom m W), ∃ x : Dom m A,
      ∀ y, Eval m ![y,f.val,i.val] value.dfn ↔ y = x.val := by
    intro f i
    obtain ⟨x,hx,h⟩ := hv.2.1 _ f.property _ i.property
    exact ⟨⟨x,hx⟩,h⟩
  choose v h using hval
  let H : Env m A E S C W z o := ⟨hi,he,hv,hd,hr,v,h⟩
  obtain ⟨F⟩ := H.build
  exact F.models hs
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

variable {V : Type} {m : V → V → Prop}

def IndSet (m : V → V → Prop) (I : V) :=
  (∀ e, (∀ y, ¬m y e) → m e I) ∧
    ∀ x, m x I → ∀ y, (∀ z, m z y ↔ z = x ∨ m z x) → m y I

lemma indEval (m : V → V → Prop) (I : V) :
    Eval m ![I] IsInductive.dfn ↔ IndSet m I := by
  unfold Eval IsInductive.dfn IndSet
  simp only [ev_and, ev_all, ev_imp, ev_ballMem, ev_mem_op, ev_isEmpty, ev_isSucc,
    succ.dfn, tv_bvar, Matrix.cons_val]

lemma omegaEval (m : V → V → Prop) (W : V) :
    Eval m ![W] isω ↔ ∀ x, m x W ↔ ∀ I, IndSet m I → m x I := by
  unfold Eval isω
  simp only [ev_all,ev_iff,ev_imp,ev_mem_op,call1,tv_bvar,Matrix.cons_val]
  exact forall_congr' fun x => iff_congr Iff.rfl (forall_congr' fun I => imp_congr (indEval m I) Iff.rfl)

lemma omegaSet (h : ZFM m) :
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

lemma indexSet (h : ZFM m) : ∃ W z o, IndexOK m W z o := by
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

lemma universalEdge (h : ZFM m) (E x y : V) :
    (∀ p, Eval m ![p,x,y] kpair.dfn → m p E) ↔ edge m E x y := by
  constructor
  · intro H
    obtain ⟨p,hp⟩ := kpair_exists h x y
    exact ⟨p,H p hp,hp⟩
  · rintro ⟨p,hp,hk⟩ q hq
    rwa [kpair_uniq h hq hk]

def Func (m : V → V → Prop) (W A f : V) :=
  (∀ p, m p f → productRel m W A p) ∧
    ∀ i, m i W → ∃! x, edge m f i x

lemma Func.typed (h : ZFM m) {W A f i x : V} (hf : Func m W A f)
    (hx : edge m f i x) : m i W ∧ m x A := by
  obtain ⟨p,hp,hk⟩ := hx
  obtain ⟨j,hj,y,hy,hk'⟩ := hf.1 _ hp
  obtain ⟨rfl,rfl⟩ := kpair_inj h hk hk'
  exact ⟨hj,hy⟩

lemma funcEval (h : ZFM m) (S W A : V) :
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

lemma funcSet (h : ZFM m) (W A : V) : ∃ S, Eval m ![S,A,W] function.dfn := by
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

lemma closedFunc (h : ZFM m) {A E S C W z o : V} (hw : IndexOK m W z o)
    (hd : Eval m ![A,E,S,C] closedF) : ∀ f, m f S ↔ Func m W A f := by
  obtain ⟨D,hD⟩ := funcSet h W A
  have hω := hw.1
  unfold Eval at hω
  unfold Eval closedF at hd
  rw [ev_and] at hd
  have ht := hd.2
  rw [ev_and] at ht
  have hs := ht.1
  simp only [ev_all,ev_imp,ev_eq_op,nestF2,nestF0,tv_bvar,Matrix.cons_val,hω,forall_eq] at hs
  rw [hs D hD]
  exact (funcEval h D W A).mp hD

lemma closedPair (h : ZFM m) {A E S C : V} (hd : Eval m ![A,E,S,C] closedF) : PairOK m A E := by
  unfold Eval closedF at hd; rw [ev_and] at hd
  intro x y
  refine ⟨e_sem h _ _ _,fun he => ?_⟩
  obtain ⟨p,hp,hk⟩ := (e_sem h x y E).mp he
  exact (sub_sem h A E S C hd.1 (prod_ex h A) p x y hp hk).1

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

lemma rangeEval (h : ZFM m) (r f : V) :
    Eval m ![r,f] SetTheory.range.dfn ↔ ∀ y, m y r ↔ ∃ i, edge m f i y := by
  unfold Eval SetTheory.range.dfn
  have he := universalEdge h f
  unfold Eval at he
  simp only [ev_all,ev_imp,ev_iff,ev_mem_op,ev_eq_op,ev_exs,nestF2,tv_bvar,
    Matrix.cons_val,forall_eq,he]

lemma rangeSet (h : ZFM m) {W A f : V} (hf : Func m W A f) :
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
  exact (hf.typed h hi).2

lemma unionEval (m : V → V → Prop) (u r : V) :
    Eval m ![u,r] sUnion.dfn ↔ ∀ z, m z u ↔ ∃ x, m x r ∧ m z x := by
  unfold Eval sUnion.dfn
  simp only [ev_all,ev_iff,ev_bexsMem,ev_mem_op,tv_bvar,Matrix.cons_val]

lemma valueEval (h : ZFM m) {W A f i x : V} (hf : Func m W A f)
    (hx : edge m f i x) (y : V) : Eval m ![y,f,i] value.dfn ↔ y = x := by
  obtain ⟨r,hr⟩ := rangeSet h hf
  have hrx := (rangeEval h r f).mp hr x |>.mpr ⟨i,hx⟩
  have he := universalEdge h f i
  unfold Eval at he
  unfold Eval value.dfn
  simp only [ev_all,ev_imp,ev_iff,ev_and,ev_mem_op,ev_eq_op,ev_exs,nestF1,nestF2,
    tv_bvar,Matrix.cons_val,forall_eq,he]
  have hi := (hf.typed h hx).1
  rw [zf_ext h y x]
  refine forall_congr' fun z => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨_,t,hzt,ht⟩
    have et := (hf.2 i hi).unique ht hx
    rwa [← et]
  · intro hz
    refine ⟨fun u hu => ?_,x,hz,hx⟩
    exact ((unionEval m u r).mp (hu r hr) z).mpr ⟨x,hrx,hz⟩

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
variable {V : Type} {m : V → V → Prop}

/-- When j is outside W the construction gives a constant assignment. -/
def edited (m : V → V → Prop) (W j x f i y : V) :=
  ((¬m j W ∨ i = j) ∧ y = x) ∨ (m j W ∧ i ≠ j ∧ edge m f i y)

lemma editGraph (h : ZFM m) (W A j x f : V) :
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

lemma assignment (h : ZFM m) {W A j x f : V} (hx : m x A)
    (hf : m j W → Func m W A f) :
    ∃ g, Func m W A g ∧ ∀ i, m i W → ∀ y, edge m g i y ↔ edited m W j x f i y := by
  obtain ⟨g,hg,he⟩ := editGraph h W A j x f
  have hval : ∀ i, m i W → ∀ y, edge m g i y ↔ edited m W j x f i y := by
    intro i hi y
    rw [he]
    refine ⟨fun h' => h'.2.2,fun h' => ⟨hi,?_,h'⟩⟩
    rcases h' with ⟨_,rfl⟩ | ⟨hj,_,hy⟩
    · exact hx
    · exact ((hf hj).typed h hy).2
  refine ⟨g,⟨hg,fun i hi => ?_⟩,hval⟩
  simp only [hval i hi,edited]
  by_cases hj : m j W
  · by_cases heq : i = j
    · simp [heq]
    · simpa [hj,heq]
        using (show ∃! y, edge m f i y from (hf hj).2 i hi)
  · simp [hj]

lemma statesSet (h : ZFM m) {A E S C W z o : V} (hi : IndexOK m W z o)
    (hd : Eval m ![A,E,S,C] closedF) (hs : Sat (graph m A E) singles) :
    StatesOK m A W S := by
  have hS := closedFunc h hi hd
  refine ⟨?_,?_,?_⟩
  · unfold Sat singles at hs
    rw [ev_and] at hs
    have h0 := hs.1
    unfold Axiom.empty at h0; rw [ev_exs] at h0
    obtain ⟨x,_⟩ := h0
    obtain ⟨g,hg,_⟩ := assignment (W := W) (j := W) (f := W) h x.property
      (fun hw => (no_self_mem h W hw).elim)
    exact ⟨g,(hS g).mpr hg⟩
  · intro f hf i hi
    have hf' := (hS f).mp hf
    obtain ⟨x,hx,_⟩ := hf'.2 i hi
    exact ⟨x,(hf'.typed h hx).2,valueEval h hf' hx⟩
  · intro f hf i hi x hx
    have hf' := (hS f).mp hf
    obtain ⟨g,hg,he⟩ := assignment (j := i) h hx (fun _ => hf')
    have hxg := (he i hi x).mpr (Or.inl ⟨Or.inr rfl,rfl⟩)
    refine ⟨g,(hS g).mpr hg,(valueEval h hg hxg x).mpr rfl,fun j hj hn y hy => ?_⟩
    obtain ⟨u,hu,_⟩ := hf'.2 j hj
    have hug := (he j hj u).mpr (Or.inr ⟨hi,hn,hu⟩)
    exact (valueEval h hg hug y).mpr ((valueEval h hf' hu y).mp hy)

end C14Cert

namespace C14Cert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

lemma initial : Entailment.Provable 𝗭𝗙𝗖 (∀¹ ∀¹ (premise 🡒 rel singles 🡒 wrapped cert)) := by
  refine complete _ fun V m h => ?_
  have hz : ZFM m := fun ψ hψ => h ψ (Or.inl hψ)
  rw [ev_all]; intro E
  rw [ev_all]; intro A
  have he : (A :> E :> (Fin.elim0 : Fin 0 → V)) = ![A,E] := by funext i; fin_cases i <;> rfl
  rw [he, ev_imp, ev_imp]
  intro hd hs
  obtain ⟨S,C,hD,hR⟩ := (premiseEval m A E).mp hd
  obtain ⟨W,z,o,hi⟩ := indexSet hz
  have ha := (relZero m A E singles).mp hs
  exact (wrappedEval cert m A E).mpr (Or.inl ((certEval m A E).mpr
    ⟨ha,closedPair hz hD,S,C,hD,hR,W,z,o,hi,statesSet hz hi hD ha⟩))

def Package (r : SetTheorySentence → SetTheorySemisentence 2) (d : SetTheorySemisentence 2) :=
  ∃ G, let U a := ∀¹ ∀¹ (G 🡒 r a)
    (∀ a ∈ 𝗭𝗙𝗖, Entailment.Provable 𝗭𝗙𝗖 (U a)) ∧
    (∀ a, Entailment.Provable 𝗭𝗙𝗖 (U a 🡒 U (U a))) ∧
    Entailment.Provable 𝗭𝗙𝗖 (∀¹ ∀¹ (d 🡒 r singles 🡒 G))

lemma unpack (r : SetTheorySentence → SetTheorySemisentence 2) (d : SetTheorySemisentence 2)
    (hr : r = @rel 0) (hd : d = premise) : Package r d := by
  subst r d
  exact ⟨wrapped cert, valid cert certModels, iteration cert, initial⟩
end C14Cert
open C14Cert FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1_H1_R1.H1
  extract_lets v W K e r D R c q m ρ T
  exact unpack ρ (“A E. ∃ S C, !D A E S C ∧ !R A E S C”) rfl rfl
