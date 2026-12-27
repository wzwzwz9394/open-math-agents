import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H4_R1
import Mathlib.Tactic

/-!
Five-state machines that never halt, proved in ZFC: Finned 1 to 5 and Skelet 17.
For every model of ZFC we give a definable set of configurations that contains the start, is closed under the step
function and contains no halted configuration. Models need not be standard, so the integers of the model are made an ordered
ring inside the model, and lists of counters are functions that belong to the model.
Finned machines: one linear relation between three lengths. Skelet 17: a list of counters that carries one pulse.
-/
-- Credit: @KevinBigham (completeness theorem and model invariants, from the proofs of Constant14.c14_ge_4)
-- Credit: @steveDOTdigital (machine tables, from proofs/BusyBeaver.BB_3.lean)
-- Credit: @aliuyar1234 (BB(4) in ZFC, Constant14.c14_ge_5.R1.H3)
-- Credit: Chris Xu (arXiv:2407.02426) and savask, analysis of Skelet 17; Blanchard et al. (arXiv:2509.12337), BB(5) and the list of special machines

/-!
# Stage 1: Gödel's Completeness Theorem for `FFL.FirstOrder.Derivation` over `ℒₛₑₜ`
-/

namespace Completeness14

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical

/- ## 1. Direct Tarski semantics on arbitrary `(V, req, rmem)` -/

def tvRaw {V : Type} {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm ℒₛₑₜ ξ n → V
  | Semiterm.bvar i => e i
  | Semiterm.fvar x => ε x
  | Semiterm.func f _ => (f : Empty).elim

def evalRaw {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ}, (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜ ξ n → Prop
  | _, _, _, Semiformula.verum => True
  | _, _, _, Semiformula.falsum => False
  | _, e, ε, Semiformula.rel Language.Set.Rel.eq v => req (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.rel Language.Set.Rel.mem v => rmem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.eq v => ¬ req (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.nrel Language.Set.Rel.mem v => ¬ rmem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
  | _, e, ε, Semiformula.and φ ψ => evalRaw req rmem e ε φ ∧ evalRaw req rmem e ε ψ
  | _, e, ε, Semiformula.or φ ψ => evalRaw req rmem e ε φ ∨ evalRaw req rmem e ε ψ
  | _, e, ε, Semiformula.all φ => ∀ d : V, evalRaw req rmem (d :> e) ε φ
  | _, e, ε, Semiformula.exs φ => ∃ d : V, evalRaw req rmem (d :> e) ε φ

abbrev evalM {V : Type} (mem : V → V → Prop) {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) : Prop :=
  evalRaw (V := V) Eq mem e ε φ

lemma evalRaw_neg {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n),
      evalRaw req rmem e ε (∼φ) ↔ ¬ evalRaw req rmem e ε φ
  | _, _, _, Semiformula.verum => by simp [evalRaw, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, Semiformula.falsum => by simp [evalRaw, HTilde.hTilde, Tilde.tilde, Semiformula.neg]
  | _, _, _, Semiformula.rel Language.Set.Rel.eq _ => Iff.rfl
  | _, _, _, Semiformula.rel Language.Set.Rel.mem _ => Iff.rfl
  | _, _, _, Semiformula.nrel Language.Set.Rel.eq _ => by
      change _ ↔ ¬ ¬ _; exact not_not.symm
  | _, _, _, Semiformula.nrel Language.Set.Rel.mem _ => by
      change _ ↔ ¬ ¬ _; exact not_not.symm
  | _, e, ε, Semiformula.and φ ψ => by
      change evalRaw req rmem e ε (∼φ) ∨ evalRaw req rmem e ε (∼ψ) ↔
        ¬ (evalRaw req rmem e ε φ ∧ evalRaw req rmem e ε ψ)
      rw [evalRaw_neg req rmem e ε φ, evalRaw_neg req rmem e ε ψ, not_and_or]
  | _, e, ε, Semiformula.or φ ψ => by
      change evalRaw req rmem e ε (∼φ) ∧ evalRaw req rmem e ε (∼ψ) ↔
        ¬ (evalRaw req rmem e ε φ ∨ evalRaw req rmem e ε ψ)
      rw [evalRaw_neg req rmem e ε φ, evalRaw_neg req rmem e ε ψ, not_or]
  | _, e, ε, Semiformula.all φ => by
      change (∃ d, evalRaw req rmem (d :> e) ε (∼φ)) ↔ ¬ ∀ d, evalRaw req rmem (d :> e) ε φ
      simp_rw [evalRaw_neg req rmem _ ε φ]
      exact not_forall.symm
  | _, e, ε, Semiformula.exs φ => by
      change (∀ d, evalRaw req rmem (d :> e) ε (∼φ)) ↔ ¬ ∃ d, evalRaw req rmem (d :> e) ε φ
      simp_rw [evalRaw_neg req rmem _ ε φ]
      exact not_exists.symm

lemma tvRaw_rew {V : Type} {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (t : Semiterm ℒₛₑₜ ξ₁ n₁) :
    tvRaw e ε (ω t) = tvRaw (fun i => tvRaw e ε (ω #i)) (fun x => tvRaw e ε (ω &x)) t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact (f : Empty).elim

lemma tvRaw_bShift {V : Type} {ξ : Type*} {n : ℕ} (d : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    tvRaw (d :> e) ε (Rew.bShift t) = tvRaw e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func f _ => exact (f : Empty).elim

lemma evalRaw_congr {V : Type} (req rmem : V → V → Prop) {ξ : Type*} :
    ∀ {n : ℕ} {e₁ e₂ : Fin n → V} {ε₁ ε₂ : ξ → V} (φ : Semiformula ℒₛₑₜ ξ n),
      e₁ = e₂ → ε₁ = ε₂ → (evalRaw req rmem e₁ ε₁ φ ↔ evalRaw req rmem e₂ ε₂ φ) := by
  intro n e₁ e₂ ε₁ ε₂ φ he hε
  subst he hε; rfl

lemma evalRaw_rew {V : Type} (req rmem : V → V → Prop) {ξ₁ ξ₂ : Type*} :
    ∀ {n₁ n₂ : ℕ} (e : Fin n₂ → V) (ε : ξ₂ → V) (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂)
      (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      evalRaw req rmem e ε (ω ▹ φ) ↔
        evalRaw req rmem (fun i => tvRaw e ε (ω #i)) (fun x => tvRaw e ε (ω &x)) φ
  | _, _, _, _, _, Semiformula.verum => Iff.rfl
  | _, _, _, _, _, Semiformula.falsum => Iff.rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.eq v => by
      change req (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.rel Language.Set.Rel.mem v => by
      change rmem (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.eq v => by
      change ¬ req (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.nrel Language.Set.Rel.mem v => by
      change ¬ rmem (tvRaw e ε (ω (v 0))) (tvRaw e ε (ω (v 1))) ↔ _
      rw [tvRaw_rew e ε ω (v 0), tvRaw_rew e ε ω (v 1)]; rfl
  | _, _, e, ε, ω, Semiformula.and φ ψ =>
      and_congr (evalRaw_rew req rmem e ε ω φ) (evalRaw_rew req rmem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.or φ ψ =>
      or_congr (evalRaw_rew req rmem e ε ω φ) (evalRaw_rew req rmem e ε ω ψ)
  | _, _, e, ε, ω, Semiformula.all φ => by
      change (∀ d, evalRaw req rmem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine forall_congr' fun d => (evalRaw_rew req rmem (d :> e) ε ω.q φ).trans ?_
      refine evalRaw_congr req rmem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          change tvRaw (d :> e) ε (Rew.bShift (ω #i)) = tvRaw e ε (ω #i)
          exact tvRaw_bShift d e ε _
      · funext x
        change tvRaw (d :> e) ε (Rew.bShift (ω &x)) = tvRaw e ε (ω &x)
        exact tvRaw_bShift d e ε _
  | _, _, e, ε, ω, Semiformula.exs φ => by
      change (∃ d, evalRaw req rmem (d :> e) ε (ω.q ▹ φ)) ↔ _
      refine exists_congr fun d => (evalRaw_rew req rmem (d :> e) ε ω.q φ).trans ?_
      refine evalRaw_congr req rmem φ ?_ ?_
      · funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          change tvRaw (d :> e) ε (Rew.bShift (ω #i)) = tvRaw e ε (ω #i)
          exact tvRaw_bShift d e ε _
      · funext x
        change tvRaw (d :> e) ε (Rew.bShift (ω &x)) = tvRaw e ε (ω &x)
        exact tvRaw_bShift d e ε _

/- ## 2. Basic syntactic properties of `Semiformula` and `Rew` -/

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

def complexity {ξ : Type*} : ∀ {n : ℕ}, Semiformula ℒₛₑₜ ξ n → ℕ
  | _, Semiformula.verum => 0
  | _, Semiformula.falsum => 0
  | _, Semiformula.rel _ _ => 0
  | _, Semiformula.nrel _ _ => 0
  | _, Semiformula.and φ ψ => complexity φ + complexity ψ + 1
  | _, Semiformula.or φ ψ => complexity φ + complexity ψ + 1
  | _, Semiformula.all φ => complexity φ + 1
  | _, Semiformula.exs φ => complexity φ + 1

lemma complexity_neg {ξ : Type*} : ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n),
    complexity (∼φ) = complexity φ
  | _, Semiformula.verum => rfl
  | _, Semiformula.falsum => rfl
  | _, Semiformula.rel _ _ => rfl
  | _, Semiformula.nrel _ _ => rfl
  | _, Semiformula.and φ ψ => by
      change complexity (∼φ) + complexity (∼ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_neg φ, complexity_neg ψ]
  | _, Semiformula.or φ ψ => by
      change complexity (∼φ) + complexity (∼ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_neg φ, complexity_neg ψ]
  | _, Semiformula.all φ => by
      change complexity (∼φ) + 1 = complexity φ + 1
      rw [complexity_neg φ]
  | _, Semiformula.exs φ => by
      change complexity (∼φ) + 1 = complexity φ + 1
      rw [complexity_neg φ]

lemma complexity_rew {ξ₁ ξ₂ : Type*} :
    ∀ {n₁ n₂ : ℕ} (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁),
      complexity (ω ▹ φ) = complexity φ
  | _, _, _, Semiformula.verum => rfl
  | _, _, _, Semiformula.falsum => rfl
  | _, _, _, Semiformula.rel _ _ => rfl
  | _, _, _, Semiformula.nrel _ _ => rfl
  | _, _, ω, Semiformula.and φ ψ => by
      change complexity (ω ▹ φ) + complexity (ω ▹ ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_rew ω φ, complexity_rew ω ψ]
  | _, _, ω, Semiformula.or φ ψ => by
      change complexity (ω ▹ φ) + complexity (ω ▹ ψ) + 1 = complexity φ + complexity ψ + 1
      rw [complexity_rew ω φ, complexity_rew ω ψ]
  | _, _, ω, Semiformula.all φ => by
      change complexity (ω.q ▹ φ) + 1 = complexity φ + 1
      rw [complexity_rew ω.q φ]
  | _, _, ω, Semiformula.exs φ => by
      change complexity (ω.q ▹ φ) + 1 = complexity φ + 1
      rw [complexity_rew ω.q φ]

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
/- ## 3. Derivation constructors: renaming, fresh universal generalization, excluded middle -/

def fvarMap (f : ℕ → ℕ) {n : ℕ} : SyntacticRew ℒₛₑₜ n n :=
  Rew.map id f

lemma fvarMap_q (f : ℕ → ℕ) (n : ℕ) : (fvarMap f (n := n)).q = fvarMap f (n := n + 1) := by
  apply rew_ext
  · intro i; cases i using Fin.cases <;> rfl
  · intro x; rfl

noncomputable def deriv_fvarMap (f : ℕ → ℕ) {Γ : Sequent ℒₛₑₜ} (d : Derivation Γ) :
    Derivation (Γ.map (fvarMap f ▹ ·)) := by
  induction d generalizing f with
  | identity r v =>
    have heq : (⦃Semiformula.rel r v, Semiformula.nrel r v⦄ : Sequent ℒₛₑₜ).map (fvarMap f ▹ ·) =
        ⦃Semiformula.rel r (fvarMap f ∘ v), Semiformula.nrel r (fvarMap f ∘ v)⦄ := by
      simp [atom_eq]; rfl
    rw [heq]
    exact Derivation.identity r (fvarMap f ∘ v)
  | @cut Γ φ Δ d1 d2 ih1 ih2 =>
    have h1 := ih1 f
    have h2 := ih2 f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h1 h2 ⊢
    have hneg : fvarMap f ▹ (∼φ) = ∼(fvarMap f ▹ φ) := (Semiformula.rew (fvarMap f)).map_neg' φ
    rw [hneg] at h2
    exact Derivation.cut h1 h2
  | contraction d hsub ih =>
    exact Derivation.contraction (ih f) (Multiset.map_subset_map hsub)
  | verum =>
    have heq : (⦃⊤⦄ : Sequent ℒₛₑₜ).map (fvarMap f ▹ ·) = ⦃⊤⦄ := by simp [atom_eq]; rfl
    rw [heq]
    exact Derivation.verum
  | or d ih =>
    have h := ih f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    exact Derivation.or h
  | and d1 d2 ih1 ih2 =>
    have h1 := ih1 f
    have h2 := ih2 f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h1 h2 ⊢
    exact Derivation.and h1 h2
  | @all Γ φ d ih =>
    let f' : ℕ → ℕ := Nat.cases 0 (fun k => f k + 1)
    have h := ih f'
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    have hshift : Γ⁺.map (fvarMap f' ▹ ·) = Rewriting.shifts (Γ.map (fvarMap f ▹ ·)) := by
      simp only [Rewriting.shifts, Multiset.map_map]
      congr 1; funext ψ
      change fvarMap f' ▹ (Rew.shift ▹ ψ) = Rew.shift ▹ (fvarMap f ▹ ψ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 0 0 => ω ▹ ψ)
        (rew_ext (fun i => Fin.elim0 i) (fun _ => rfl))
    have hfree : fvarMap f' ▹ φ.free = (fvarMap f ▹ φ).free := by
      change fvarMap f' ▹ (Rew.free ▹ φ) = Rew.free ▹ (fvarMap f ▹ φ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ φ) (rew_ext (fun i => by
        have hi : i = 0 := Fin.ext (by omega); subst hi; rfl) (fun _ => rfl))
    rw [hshift, hfree] at h
    have hall : fvarMap f ▹ (∀¹ φ) = ∀¹ (fvarMap f ▹ φ) := by
      change ∀¹ ((fvarMap f).q ▹ φ) = ∀¹ (fvarMap f ▹ φ)
      rw [fvarMap_q]
    rw [hall]
    exact Derivation.all h
  | @exs Γ φ t d ih =>
    have h := ih f
    simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at h ⊢
    have hsubst : fvarMap f ▹ (φ/[t]) = (fvarMap f ▹ φ)/[fvarMap f t] := by
      change fvarMap f ▹ (Rew.subst ![t] ▹ φ) = Rew.subst ![fvarMap f t] ▹ (fvarMap f ▹ φ)
      rw [rew_comp, rew_comp]
      exact congrArg (fun ω : SyntacticRew ℒₛₑₜ 1 0 => ω ▹ φ) (rew_ext (fun i => by
        have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl) (fun _ => rfl))
    rw [hsubst] at h
    have hexs : fvarMap f ▹ (∃¹ φ) = ∃¹ (fvarMap f ▹ φ) := by
      change ∃¹ ((fvarMap f).q ▹ φ) = ∃¹ (fvarMap f ▹ φ)
      rw [fvarMap_q]
    rw [hexs]
    exact Derivation.exs h

noncomputable def deriv_all_of_fresh {Γ : Sequent ℒₛₑₜ} {φ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hΓ : ∀ ψ ∈ Γ, c ∉ ψ.freeVariables) (hφ : c ∉ φ.freeVariables)
    (d : Derivation (Γ + ⦃φ/[&c]⦄)) : Derivation (Γ + ⦃∀¹ φ⦄) := by
  let f : ℕ → ℕ := fun k => if k = c then 0 else k + 1
  have hd := deriv_fvarMap f d
  simp only [Multiset.map_add, atom_eq, Multiset.map_singleton] at hd
  have hΓ' : Γ.map (fvarMap f ▹ ·) = Γ⁺ := by
    unfold Rewriting.shifts
    apply Multiset.map_congr rfl
    intro ψ hψ
    refine rew_congr_fv ψ (fun i => Fin.elim0 i) ?_
    intro x hx
    have hxc : x ≠ c := fun h => hΓ ψ hψ (h ▸ hx)
    change &(if x = c then 0 else x + 1) = &(x + 1)
    rw [if_neg hxc]
  have hφ' : fvarMap f ▹ (φ/[&c]) = φ.free := by
    change fvarMap f ▹ (Rew.subst ![&c] ▹ φ) = Rew.free ▹ φ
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
  exact Derivation.all hd

noncomputable def deriv_em : ∀ (φ : Proposition ℒₛₑₜ), Derivation ⦃∼φ, φ⦄ := by
  intro φ
  suffices h : ∀ k : ℕ, ∀ φ : Proposition ℒₛₑₜ, complexity φ ≤ k → Derivation ⦃∼φ, φ⦄ from
    h (complexity φ) φ le_rfl
  intro k
  induction k with
  | zero =>
    intro φ hk
    cases φ with
    | verum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inr hx)
    | falsum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inl hx)
    | rel r v =>
      exact Derivation.contraction (Derivation.identity r v) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | nrel r v =>
      exact Derivation.identity r v
    | and _ _ => simp [complexity] at hk
    | or _ _ => simp [complexity] at hk
    | all _ => simp [complexity] at hk
    | exs _ => simp [complexity] at hk
  | succ k ih =>
    intro φ hk
    cases φ with
    | verum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inr hx)
    | falsum =>
      exact Derivation.contraction Derivation.verum (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact Or.inl hx)
    | rel r v =>
      exact Derivation.contraction (Derivation.identity r v) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | nrel r v => exact Derivation.identity r v
    | and ψ₁ ψ₂ =>
      simp only [complexity] at hk
      have d1 : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₁⦄) :=
        Derivation.contraction (ih ψ₁ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr rfl)
      have d2 : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₂⦄) :=
        Derivation.contraction (ih ψ₂ (by omega)) (by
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
      exact Derivation.contraction dor (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)
    | or ψ₁ ψ₂ =>
      simp only [complexity] at hk
      have d1 : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₁⦄) :=
        Derivation.contraction (ih ψ₁ (by omega)) (by
          intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (Or.inl rfl))
      have d2 : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₂⦄) :=
        Derivation.contraction (ih ψ₂ (by omega)) (by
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
      exact Derivation.or dand
    | all ψ =>
      simp only [complexity] at hk
      have hcomp : complexity ψ.free ≤ k := by
        change complexity (Rew.free ▹ ψ) ≤ k
        rw [complexity_rew]; omega
      have d0 : Derivation ⦃∼ψ.free, ψ.free⦄ := ih ψ.free hcomp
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
      exact Derivation.all d3
    | exs ψ =>
      simp only [complexity] at hk
      have hcomp : complexity (∼ψ).free ≤ k := by
        change complexity (Rew.free ▹ (∼ψ)) ≤ k
        rw [complexity_rew, complexity_neg]; omega
      have d0 : Derivation ⦃∼(∼ψ).free, (∼ψ).free⦄ := ih (∼ψ).free hcomp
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
      exact Derivation.contraction d4 (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl)

/- ## 4. Countability of `Proposition ℒₛₑₜ` -/

def encodeTerm {n : ℕ} : Semiterm ℒₛₑₜ ℕ n → ℕ
  | Semiterm.bvar i => Nat.pair 0 i.val
  | Semiterm.fvar x => Nat.pair 1 x
  | Semiterm.func f _ => (f : Empty).elim

lemma encodeTerm_injective {n : ℕ} : Function.Injective (encodeTerm (n := n)) := by
  intro t₁ t₂ h
  cases t₁ with
  | func f _ => exact (f : Empty).elim
  | bvar i =>
    cases t₂ with
    | func f _ => exact (f : Empty).elim
    | bvar j =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [Nat.unpair_pair] at h1
      exact congrArg Semiterm.bvar (Fin.ext h1)
    | fvar y =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).1) h
      simp only [Nat.unpair_pair] at h1
      omega
  | fvar x =>
    cases t₂ with
    | func f _ => exact (f : Empty).elim
    | bvar j =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).1) h
      simp only [Nat.unpair_pair] at h1
      omega
    | fvar y =>
      simp only [encodeTerm] at h
      have h1 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [Nat.unpair_pair] at h1
      exact congrArg Semiterm.fvar h1

def encodeFormula : ∀ {n : ℕ}, Semiformula ℒₛₑₜ ℕ n → ℕ
  | _, Semiformula.verum => Nat.pair 0 0
  | _, Semiformula.falsum => Nat.pair 1 0
  | _, Semiformula.rel Language.Set.Rel.eq v => Nat.pair 2 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.rel Language.Set.Rel.mem v => Nat.pair 3 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.nrel Language.Set.Rel.eq v => Nat.pair 4 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.nrel Language.Set.Rel.mem v => Nat.pair 5 (Nat.pair (encodeTerm (v 0)) (encodeTerm (v 1)))
  | _, Semiformula.and φ ψ => Nat.pair 6 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | _, Semiformula.or φ ψ => Nat.pair 7 (Nat.pair (encodeFormula φ) (encodeFormula ψ))
  | _, Semiformula.all φ => Nat.pair 8 (encodeFormula φ)
  | _, Semiformula.exs φ => Nat.pair 9 (encodeFormula φ)

lemma vec2_eq_of_encode {n : ℕ} {v₁ v₂ : Fin 2 → Semiterm ℒₛₑₜ ℕ n}
    (h : Nat.pair (encodeTerm (v₁ 0)) (encodeTerm (v₁ 1)) =
      Nat.pair (encodeTerm (v₂ 0)) (encodeTerm (v₂ 1))) : v₁ = v₂ := by
  have h0 : encodeTerm (v₁ 0) = encodeTerm (v₂ 0) := by
    have := congrArg (fun k => (Nat.unpair k).1) h; simpa [Nat.unpair_pair] using this
  have h1 : encodeTerm (v₁ 1) = encodeTerm (v₂ 1) := by
    have := congrArg (fun k => (Nat.unpair k).2) h; simpa [Nat.unpair_pair] using this
  funext i
  fin_cases i
  · exact encodeTerm_injective h0
  · exact encodeTerm_injective h1

def formulaTag {n : ℕ} : Semiformula ℒₛₑₜ ℕ n → ℕ
  | Semiformula.verum => 0
  | Semiformula.falsum => 1
  | Semiformula.rel Language.Set.Rel.eq _ => 2
  | Semiformula.rel Language.Set.Rel.mem _ => 3
  | Semiformula.nrel Language.Set.Rel.eq _ => 4
  | Semiformula.nrel Language.Set.Rel.mem _ => 5
  | Semiformula.and _ _ => 6
  | Semiformula.or _ _ => 7
  | Semiformula.all _ => 8
  | Semiformula.exs _ => 9

lemma unpair_fst_encodeFormula {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n) :
    (Nat.unpair (encodeFormula φ)).1 = formulaTag φ := by
  cases φ with
  | rel r _ => cases r <;> simp [encodeFormula, formulaTag]
  | nrel r _ => cases r <;> simp [encodeFormula, formulaTag]
  | _ => simp [encodeFormula, formulaTag]

lemma encodeFormula_injective : ∀ {n : ℕ}, Function.Injective (encodeFormula (n := n)) := by
  intro n φ₁ φ₂ h
  induction φ₁ with
  | verum =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | verum => rfl
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | falsum =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | falsum => rfl
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | rel r₁ v₁ =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases r₁ with
    | eq =>
      cases φ₂ with
      | rel r₂ v₂ =>
        cases r₂ with
        | eq =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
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
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
      | nrel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
  | nrel r₁ v₁ =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases r₁ with
    | eq =>
      cases φ₂ with
      | nrel r₂ v₂ =>
        cases r₂ with
        | eq =>
          have h2 := congrArg (fun k => (Nat.unpair k).2) h
          simp only [encodeFormula, Nat.unpair_pair] at h2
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
          simp only [encodeFormula, Nat.unpair_pair] at h2
          rw [vec2_eq_of_encode h2]
      | rel r₂ _ => cases r₂ <;> simp [formulaTag] at ht
      | _ => simp [formulaTag] at ht
  | and φ₁ ψ₁ ih1 ih2 =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | and φ₂ ψ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      have ha : encodeFormula φ₁ = encodeFormula φ₂ := by
        have := congrArg (fun k => (Nat.unpair k).1) h2; simpa [Nat.unpair_pair] using this
      have hb : encodeFormula ψ₁ = encodeFormula ψ₂ := by
        have := congrArg (fun k => (Nat.unpair k).2) h2; simpa [Nat.unpair_pair] using this
      rw [ih1 ha, ih2 hb]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | or φ₁ ψ₁ ih1 ih2 =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | or φ₂ ψ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      have ha : encodeFormula φ₁ = encodeFormula φ₂ := by
        have := congrArg (fun k => (Nat.unpair k).1) h2; simpa [Nat.unpair_pair] using this
      have hb : encodeFormula ψ₁ = encodeFormula ψ₂ := by
        have := congrArg (fun k => (Nat.unpair k).2) h2; simpa [Nat.unpair_pair] using this
      rw [ih1 ha, ih2 hb]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | all φ₁ ih =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | all φ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      rw [ih h2]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht
  | exs φ₁ ih =>
    have ht := congrArg (fun k => (Nat.unpair k).1) h
    rw [unpair_fst_encodeFormula, unpair_fst_encodeFormula] at ht
    cases φ₂ with
    | exs φ₂ =>
      have h2 := congrArg (fun k => (Nat.unpair k).2) h
      simp only [encodeFormula, Nat.unpair_pair] at h2
      rw [ih h2]
    | rel r _ => cases r <;> simp [formulaTag] at ht
    | nrel r _ => cases r <;> simp [formulaTag] at ht
    | _ => simp [formulaTag] at ht

lemma exists_enum_prop : ∃ enum : ℕ → Proposition ℒₛₑₜ, Function.Surjective enum := by
  have : Countable (Proposition ℒₛₑₜ) := Function.Injective.countable encodeFormula_injective
  have : Nonempty (Proposition ℒₛₑₜ) := ⟨Semiformula.verum⟩
  exact exists_surjective_nat (Proposition ℒₛₑₜ)

/- ## 5. Henkin maximal consistent set construction -/

def Consistent (S : Set (Proposition ℒₛₑₜ)) : Prop :=
  ∀ A : Multiset (Proposition ℒₛₑₜ), (∀ φ ∈ A, φ ∈ S) → ¬ Nonempty (Derivation (∼A))

lemma consistent_mono {S₁ S₂ : Set (Proposition ℒₛₑₜ)} (h : S₁ ⊆ S₂) (h2 : Consistent S₂) :
    Consistent S₁ :=
  fun A hA => h2 A (fun φ hφ => h (hA φ hφ))

lemma consistent_base {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hnp : ¬ FFL.Entailment.Provable T σ) :
    Consistent ({∼(Rewriting.emb σ)} ∪ {p | ∃ ψ ∈ T, p = Rewriting.emb ψ}) := by
  intro A hA ⟨d⟩
  have hsplit : ∃ axms : Multiset (Sentence ℒₛₑₜ),
      (∀ ψ ∈ axms, ψ ∈ T) ∧ ∼A ⊆ (⦃σ⦄ + ∼axms).map Rewriting.emb := by
    clear d
    induction A using Multiset.induction_on with
    | empty =>
      refine ⟨0, by simp, by simp [neg_map]⟩
    | cons a s ih =>
      obtain ⟨axms, hax, hsub⟩ := ih (fun φ hφ => hA φ (Multiset.mem_cons_of_mem hφ))
      have ha := hA a (Multiset.mem_cons_self a s)
      rcases ha with rfl | ⟨ψ, hψT, rfl⟩
      · refine ⟨axms, hax, ?_⟩
        intro x hx
        rw [neg_map, Multiset.map_cons, Multiset.mem_cons] at hx
        rcases hx with rfl | hxs
        · rw [neg_neg_formula]
          rw [Multiset.map_add, atom_eq, Multiset.map_singleton, Multiset.mem_add]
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

lemma consistent_union_witness {S : Set (Proposition ℒₛₑₜ)} {ψ : Semiproposition ℒₛₑₜ 1} {c : ℕ}
    (hcon : Consistent (S ∪ {∃¹ ψ}))
    (hfreshS : ∀ φ ∈ S, c ∉ φ.freeVariables)
    (hfreshψ : c ∉ ψ.freeVariables) :
    Consistent (S ∪ {∃¹ ψ, ψ/[&c]}) := by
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
  have d2 : Derivation ((∼B + ⦃∀¹ (∼ψ)⦄) + ⦃∀¹ (∼ψ)⦄) :=
    deriv_all_of_fresh hfresh_ctx hfresh_negψ d1
  have d3 : Derivation (∼((∃¹ ψ) ::ₘ B)) := by
    refine Derivation.contraction d2 ?_
    intro x hx
    simp only [Multiset.mem_add, atom_eq, Multiset.mem_singleton] at hx
    rw [neg_map, Multiset.map_cons, Multiset.mem_cons]
    rcases hx with (h1 | rfl) | rfl
    · exact Or.inr h1
    · exact Or.inl (neg_exs ψ).symm
    · exact Or.inl (neg_exs ψ).symm
  refine hcon ((∃¹ ψ) ::ₘ B) ?_ ⟨d3⟩
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hxB
  · exact Or.inr rfl
  · exact Or.inl (hB_mem x hxB)

noncomputable def henkinExtra (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ) :
    ℕ → Finset (Proposition ℒₛₑₜ)
  | 0 => ∅
  | k + 1 =>
    let E := henkinExtra S₀ enum k
    let φ := enum k
    if Consistent (S₀ ∪ (E : Set (Proposition ℒₛₑₜ)) ∪ {φ}) then
      match φ with
      | Semiformula.exs ψ =>
        let c := max ψ.fvSup (E.sup Semiformula.fvSup)
        insert (ψ/[&c]) (insert (Semiformula.exs ψ) E)
      | _ => insert φ E
    else E

lemma henkinExtra_mono (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ) (k : ℕ) :
    henkinExtra S₀ enum k ⊆ henkinExtra S₀ enum (k + 1) := by
  rw [henkinExtra]
  dsimp only
  split_ifs
  · intro x hx
    cases enum k <;> simp [hx]
  · exact Finset.Subset.refl _

lemma henkinExtra_mono_le (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ)
    {j k : ℕ} (h : j ≤ k) :
    henkinExtra S₀ enum j ⊆ henkinExtra S₀ enum k := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (henkinExtra_mono S₀ enum _)

lemma henkin_consistent (S₀ : Set (Proposition ℒₛₑₜ)) (enum : ℕ → Proposition ℒₛₑₜ)
    (hS₀_con : Consistent S₀) (hS₀_closed : ∀ φ ∈ S₀, φ.freeVariables = ∅) :
    ∀ k : ℕ, Consistent (S₀ ∪ (henkinExtra S₀ enum k : Set (Proposition ℒₛₑₜ))) := by
  intro k
  induction k with
  | zero =>
    simpa [henkinExtra] using hS₀_con
  | succ k ih =>
    unfold henkinExtra
    dsimp only
    split_ifs with hcon
    · cases hφ : enum k with
      | exs ψ =>
        rw [hφ] at hcon
        set E := henkinExtra S₀ enum k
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

/- ## 6. Properties of the maximal consistent Henkin set `S` and Term/Quotient Model -/

lemma deriv_neg_elim {S : Set (Proposition ℒₛₑₜ)} (hcon : Consistent S)
    {φ : Proposition ℒₛₑₜ} (hmax : ∀ ψ, Consistent (S ∪ {ψ}) → ψ ∈ S) :
    φ ∈ S ↔ ∼φ ∉ S := by
  constructor
  · intro hφ hnφ
    exact hcon ⦃∼φ, φ⦄ (by
      intro x hx
      simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption)
      ⟨Derivation.contraction (deriv_em φ) (by
        intro x hx
        simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton,
          neg_map, Multiset.map_add, Multiset.map_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg_formula _).symm)⟩
  · intro hnφ
    by_contra hφ
    have h1 : ¬ Consistent (S ∪ {φ}) := fun hc => hφ (hmax φ hc)
    have h2 : ¬ Consistent (S ∪ {∼φ}) := fun hc => hnφ (hmax (∼φ) hc)
    unfold Consistent at h1 h2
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
    refine hcon (B₂ + B₁) ?_ ⟨by simpa [neg_map] using dcut⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact (Multiset.mem_filter.mp h).2
    · exact (Multiset.mem_filter.mp h).2

lemma mem_of_deriv {S : Set (Proposition ℒₛₑₜ)} (hcon : Consistent S)
    (hmax : ∀ ψ, Consistent (S ∪ {ψ}) → ψ ∈ S)
    {A : Multiset (Proposition ℒₛₑₜ)} (hA : ∀ ψ ∈ A, ψ ∈ S)
    {φ : Proposition ℒₛₑₜ} (d : Derivation (∼A + ⦃φ⦄)) : φ ∈ S := by
  rw [deriv_neg_elim hcon hmax]
  intro hnφ
  refine hcon ((∼φ) ::ₘ A) ?_ ⟨?_⟩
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

theorem completeness_raw {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ}
    (hnp : ¬ FFL.Entailment.Provable T σ) :
    ∃ (req rmem : ℕ → ℕ → Prop),
      (∀ ψ ∈ T, evalRaw req rmem Fin.elim0 id (Rewriting.emb ψ)) ∧
      ¬ evalRaw req rmem Fin.elim0 id (Rewriting.emb σ) := by
  let S₀ : Set (Proposition ℒₛₑₜ) :=
    {∼(Rewriting.emb σ)} ∪ {p | ∃ ψ ∈ T, p = Rewriting.emb ψ}
  have hS₀_con : Consistent S₀ := consistent_base hnp
  have hS₀_closed : ∀ φ ∈ S₀, φ.freeVariables = ∅ := by
    intro φ hφ
    rcases hφ with rfl | ⟨ψ, _, rfl⟩
    · rw [freeVariables_neg]; exact freeVariables_emb σ
    · exact freeVariables_emb ψ
  obtain ⟨enum, henum⟩ := exists_enum_prop
  let Sk : ℕ → Set (Proposition ℒₛₑₜ) := fun k => S₀ ∪ (henkinExtra S₀ enum k : Set _)
  let S : Set (Proposition ℒₛₑₜ) := ⋃ k : ℕ, Sk k
  have hSk_con : ∀ k, Consistent (Sk k) := henkin_consistent S₀ enum hS₀_con hS₀_closed
  have hS_con : Consistent S := by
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
    exact hSk_con N A hN hd
  have hS_max : ∀ φ : Proposition ℒₛₑₜ, Consistent (S ∪ {φ}) → φ ∈ S := by
    intro φ hcon
    obtain ⟨k, rfl⟩ := henum φ
    have hsub : Sk k ∪ {enum k} ⊆ S ∪ {enum k} := by
      intro x hx
      rcases hx with h | h
      · exact Or.inl (Set.mem_iUnion.mpr ⟨k, h⟩)
      · exact Or.inr h
    have hconk : Consistent (Sk k ∪ {enum k}) := consistent_mono hsub hcon
    refine Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩
    show enum k ∈ henkinExtra S₀ enum (k + 1)
    unfold henkinExtra
    dsimp only
    rw [if_pos hconk]
    cases enum k <;> simp
  have hS_witness : ∀ ψ : Semiproposition ℒₛₑₜ 1, (∃¹ ψ) ∈ S → ∃ c : ℕ, ψ/[&c] ∈ S := by
    intro ψ hmem
    obtain ⟨k, hk⟩ := henum (∃¹ ψ)
    have hconk : Consistent (Sk k ∪ {enum k}) := by
      rw [hk]
      refine consistent_mono ?_ hS_con
      intro x hx
      rcases hx with h | rfl
      · exact Set.mem_iUnion.mpr ⟨k, h⟩
      · exact hmem
    refine ⟨max ψ.fvSup ((henkinExtra S₀ enum k).sup Semiformula.fvSup),
      Set.mem_iUnion.mpr ⟨k + 1, Or.inr ?_⟩⟩
    show ψ/[&_] ∈ henkinExtra S₀ enum (k + 1)
    rw [henkinExtra]
    dsimp only
    rw [if_pos hconk, hk]
    simp
  have hS_neg : ∀ φ, φ ∈ S ↔ ∼φ ∉ S := fun _ => deriv_neg_elim hS_con hS_max
  have hS_verum : (⊤ : Proposition ℒₛₑₜ) ∈ S :=
    mem_of_deriv hS_con hS_max (A := 0) (by simp) (by
      have h0 : ∼(0 : Multiset (Proposition ℒₛₑₜ)) + ⦃⊤⦄ = ⦃⊤⦄ := by simp [neg_map]
      rw [h0]; exact Derivation.verum)
  have hS_falsum : (⊥ : Proposition ℒₛₑₜ) ∉ S := by
    intro h
    exact (hS_neg ⊤).mp hS_verum h
  have hS_and : ∀ φ ψ : Proposition ℒₛₑₜ, (φ ⋏ ψ) ∈ S ↔ φ ∈ S ∧ ψ ∈ S := by
    intro φ ψ
    constructor
    · intro h
      have h1 : φ ∈ S := mem_of_deriv hS_con hS_max (A := ⦃φ ⋏ ψ⦄) (by simpa [atom_eq]) (by
        have d : Derivation (⦃φ⦄ + ⦃∼φ, ∼ψ⦄) :=
          Derivation.contraction (deriv_em φ) (by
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
          Derivation.contraction (deriv_em ψ) (by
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
      exact mem_of_deriv hS_con hS_max (A := ⦃φ, ψ⦄) (by
        intro x hx; simp only [atom_eq, Multiset.mem_add, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption) (by
        have d1 : Derivation (∼⦃φ, ψ⦄ + ⦃φ⦄) :=
          Derivation.contraction (deriv_em φ) (by
            intro x hx; simp only [atom_eq, neg_map, Multiset.mem_add, Multiset.map_add,
              Multiset.map_singleton, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl)
        have d2 : Derivation (∼⦃φ, ψ⦄ + ⦃ψ⦄) :=
          Derivation.contraction (deriv_em ψ) (by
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
      exact mem_of_deriv hS_con hS_max (A := ⦃ψ/[&c]⦄) (by simpa [atom_eq]) (by
        have d0 : Derivation (∼⦃ψ/[&c]⦄ + ⦃ψ/[&c]⦄) :=
          Derivation.contraction (deriv_em (ψ/[&c])) (by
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
        ![(&(tvRaw e id (v 0)) : Semiterm ℒₛₑₜ ℕ 0), (&(tvRaw e id (v 1)) : Semiterm ℒₛₑₜ ℕ 0)] := by
    intro n e v
    funext i; fin_cases i
    · change Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v 0) = &(tvRaw e id (v 0))
      cases v 0 with | bvar _ => rfl | fvar _ => rfl | func f _ => exact (f : Empty).elim
    · change Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v 1) = &(tvRaw e id (v 1))
      cases v 1 with | bvar _ => rfl | fvar _ => rfl | func f _ => exact (f : Empty).elim
  have htruth : ∀ (k : ℕ) {n : ℕ} (φ : Semiproposition ℒₛₑₜ n), complexity φ ≤ k →
      ∀ (e : Fin n → ℕ),
        evalRaw req rmem e id φ ↔ (Rew.subst (fun i => &(e i)) ▹ φ) ∈ S := by
    intro k
    induction k with
    | zero =>
      intro n φ hk e
      cases φ with
      | verum => exact ⟨fun _ => hS_verum, fun _ => trivial⟩
      | falsum => exact ⟨False.elim, fun h => (hS_falsum h).elim⟩
      | rel r v =>
        cases r with
        | eq =>
          change req (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.rel Language.Set.Rel.eq
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v]
        | mem =>
          change rmem (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.rel Language.Set.Rel.mem
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v]
      | nrel r v =>
        cases r with
        | eq =>
          change ¬ req (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.nrel Language.Set.Rel.eq
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v, hS_neg]; rfl
        | mem =>
          change ¬ rmem (tvRaw e id (v 0)) (tvRaw e id (v 1)) ↔
            Semiformula.nrel Language.Set.Rel.mem
              (fun i => Rew.subst (n' := 0) (fun j => (&(e j) : Semiterm ℒₛₑₜ ℕ 0)) (v i)) ∈ S
          rw [hvec_subst e v, hS_neg]; rfl
      | and _ _ => simp [complexity] at hk
      | or _ _ => simp [complexity] at hk
      | all _ => simp [complexity] at hk
      | exs _ => simp [complexity] at hk
    | succ k ih =>
      intro n φ hk e
      cases φ with
      | verum => exact ⟨fun _ => hS_verum, fun _ => trivial⟩
      | falsum => exact ⟨False.elim, fun h => (hS_falsum h).elim⟩
      | rel r v => exact ih (Semiformula.rel r v) (by simp [complexity]) e
      | nrel r v => exact ih (Semiformula.nrel r v) (by simp [complexity]) e
      | and φ₁ φ₂ =>
        simp only [complexity] at hk
        change (evalRaw req rmem e id φ₁ ∧ evalRaw req rmem e id φ₂) ↔
          ((Rew.subst (fun i => &(e i)) ▹ φ₁) ⋏ (Rew.subst (fun i => &(e i)) ▹ φ₂)) ∈ S
        rw [hS_and, ih φ₁ (by omega) e, ih φ₂ (by omega) e]
      | or φ₁ φ₂ =>
        simp only [complexity] at hk
        change (evalRaw req rmem e id φ₁ ∨ evalRaw req rmem e id φ₂) ↔
          ((Rew.subst (fun i => &(e i)) ▹ φ₁) ⋎ (Rew.subst (fun i => &(e i)) ▹ φ₂)) ∈ S
        rw [hS_or, ih φ₁ (by omega) e, ih φ₂ (by omega) e]
      | all φ =>
        simp only [complexity] at hk
        change (∀ d : ℕ, evalRaw req rmem (d :> e) id φ) ↔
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
        simp only [complexity] at hk
        change (∃ d : ℕ, evalRaw req rmem (d :> e) id φ) ↔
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
    rw [htruth (complexity (Rewriting.emb ψ)) (Rewriting.emb ψ) le_rfl Fin.elim0, hsubst0]
    exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inr ⟨ψ, hψ, rfl⟩)⟩
  · rw [htruth (complexity (Rewriting.emb σ)) (Rewriting.emb σ) le_rfl Fin.elim0, hsubst0, hS_neg]
    push Not
    exact Set.mem_iUnion.mpr ⟨0, Or.inl (Or.inl rfl)⟩

/- ## 7. Quotienting by `req` to obtain a normal model `(V, mem) ⊨ 𝗭𝗙𝗖` -/

lemma evalRaw_quotient {req rmem : ℕ → ℕ → Prop} (heqv : Equivalence req)
    (hresp : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → (rmem a₁ b₁ ↔ rmem a₂ b₂)) :
    let s : Setoid ℕ := ⟨req, heqv⟩
    let V := Quotient s
    let mem : V → V → Prop := Quotient.lift₂ rmem (fun a₁ b₁ a₂ b₂ h1 h2 => propext (hresp a₁ b₁ a₂ b₂ h1 h2))
    ∀ {ξ : Type*} {n : ℕ} (e : Fin n → ℕ) (ε : ξ → ℕ) (φ : Semiformula ℒₛₑₜ ξ n),
      evalM mem (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) φ ↔ evalRaw req rmem e ε φ := by
  intro s V mem ξ n e ε φ
  have htv : ∀ (m : ℕ) (e : Fin m → ℕ) (ε : ξ → ℕ) (t : Semiterm ℒₛₑₜ ξ m),
      tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) t = Quotient.mk s (tvRaw e ε t) := by
    intro m e ε t
    cases t with
    | bvar i => rfl
    | fvar x => rfl
    | func f _ => exact (f : Empty).elim
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r with
    | eq =>
      change tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0) =
          tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1) ↔ _
      rw [htv, htv, Quotient.eq]; rfl
    | mem =>
      change mem (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0))
          (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv]; rfl
  | nrel r v =>
    cases r with
    | eq =>
      change ¬ (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0) =
          tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv, Quotient.eq]; rfl
    | mem =>
      change ¬ mem (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 0))
          (tvRaw (Quotient.mk s ∘ e) (Quotient.mk s ∘ ε) (v 1)) ↔ _
      rw [htv, htv]; rfl
  | and φ ψ ih1 ih2 => exact and_congr (ih1 e) (ih2 e)
  | or φ ψ ih1 ih2 => exact or_congr (ih1 e) (ih2 e)
  | all φ ih =>
    change (∀ d : V, evalM mem (d :> (Quotient.mk s ∘ e)) (Quotient.mk s ∘ ε) φ) ↔
      ∀ d : ℕ, evalRaw req rmem (d :> e) ε φ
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
    change (∃ d : V, evalM mem (d :> (Quotient.mk s ∘ e)) (Quotient.mk s ∘ ε) φ) ↔
      ∃ d : ℕ, evalRaw req rmem (d :> e) ε φ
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

theorem zfc_complete (σ : SetTheorySentence)
    (h : ∀ (V : Type) (mem : V → V → Prop),
      (∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ) →
      evalM mem Fin.elim0 Empty.elim σ) :
    FFL.Entailment.Provable 𝗭𝗙𝗖 σ := by
  by_contra hnp
  obtain ⟨req, rmem, hT, hnσ⟩ := completeness_raw hnp
  have hemb : ∀ (ψ : SetTheorySentence),
      evalRaw req rmem Fin.elim0 Empty.elim ψ ↔
        evalRaw req rmem Fin.elim0 id (Rewriting.emb ψ) := by
    intro ψ
    symm
    refine (evalRaw_rew req rmem Fin.elim0 id Rew.emb ψ).trans ?_
    exact evalRaw_congr req rmem ψ (Subsingleton.elim _ _) (funext fun x => x.elim)
  have hT0 : ∀ ψ ∈ 𝗭𝗙𝗖, evalRaw req rmem Fin.elim0 Empty.elim ψ :=
    fun ψ hψ => (hemb ψ).mpr (hT ψ hψ)
  have hrefl : ∀ a, req a a :=
    hT0 (Theory.Eq.refl ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.refl))
  have hsymm : ∀ {a b}, req a b → req b a := by
    have h1 := hT0 (Theory.Eq.symm ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.symm))
    intro a b hab
    have h2 := h1 a b
    change ¬ req a b ∨ req b a at h2
    exact h2.resolve_left (not_not.mpr hab)
  have htrans : ∀ {a b c}, req a b → req b c → req a c := by
    have h1 := hT0 (Theory.Eq.trans ℒₛₑₜ) (Or.inl (ZermeloFraenkel.axiom_of_equality _ Theory.eqAxiom.trans))
    intro a b c hab hbc
    have h2 := h1 a b c
    change ¬ req a b ∨ (¬ req b c ∨ req a c) at h2
    exact (h2.resolve_left (not_not.mpr hab)).resolve_left (not_not.mpr hbc)
  have heqv : Equivalence req := ⟨hrefl, hsymm, htrans⟩
  have hmem_fwd : ∀ a₁ b₁ a₂ b₂, req a₁ a₂ → req b₁ b₂ → rmem a₁ b₁ → rmem a₂ b₂ := by
    have hax : @Theory.Eq.relExt ℒₛₑₜ _ 2 Language.Set.Rel.mem ∈ 𝗭𝗙𝗖 :=
      Or.inl (ZermeloFraenkel.axiom_of_equality _ (@Theory.eqAxiom.relExt ℒₛₑₜ _ 2 Language.Set.Rel.mem))
    have h1 := hT0 _ hax
    intro a₁ b₁ a₂ b₂ h12 h34 hm
    have h2 := h1 b₂ a₂ b₁ a₁
    change ((¬ req a₁ a₂ ∨ (¬ req b₁ b₂ ∨ False)) ∨ (¬ rmem a₁ b₁ ∨ rmem a₂ b₂)) at h2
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
  have hV_zfc : ∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ := by
    intro ψ hψ
    have hq := (evalRaw_quotient heqv hresp Fin.elim0 Empty.elim ψ).mpr (hT0 ψ hψ)
    exact (evalRaw_congr Eq mem ψ (Subsingleton.elim _ _) (funext fun x => x.elim)).mp hq
  have hV_σ := h V mem hV_zfc
  have hraw_σ : evalRaw req rmem Fin.elim0 Empty.elim σ := by
    have hq : evalM mem (Quotient.mk s ∘ Fin.elim0) (Quotient.mk s ∘ Empty.elim) σ :=
      (evalRaw_congr Eq mem σ (Subsingleton.elim _ _) (funext fun x => x.elim)).mp hV_σ
    exact (evalRaw_quotient heqv hresp Fin.elim0 Empty.elim σ).mp hq
  exact hnσ ((hemb σ).mp hraw_σ)

end Completeness14

namespace StageTwo

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14
open scoped Classical

/- ## Section 1: `evalM` Connective Rules and `univCl` Elimination -/

lemma evalM_eq {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t₁ t₂ : Semiterm ℒₛₑₜ ξ n) :
    evalM mem e ε (op(=).operator ![t₁, t₂]) ↔ tvRaw e ε t₁ = tvRaw e ε t₂ := Iff.rfl

lemma evalM_mem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t₁ t₂ : Semiterm ℒₛₑₜ ξ n) :
    evalM mem e ε (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔
      mem (tvRaw e ε t₁) (tvRaw e ε t₂) := Iff.rfl

lemma evalM_not {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (∼φ) ↔ ¬ evalM mem e ε φ :=
  evalRaw_neg Eq mem e ε φ

lemma evalM_and {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ ⋏ ψ) ↔ evalM mem e ε φ ∧ evalM mem e ε ψ := Iff.rfl

lemma evalM_or {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ ⋎ ψ) ↔ evalM mem e ε φ ∨ evalM mem e ε ψ := Iff.rfl

lemma evalM_imp {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ 🡒 ψ) ↔ (evalM mem e ε φ → evalM mem e ε ψ) := by
  change evalM mem e ε (∼φ) ∨ evalM mem e ε ψ ↔ _
  rw [evalM_not, imp_iff_not_or]

lemma evalM_iff {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    evalM mem e ε (φ 🡘 ψ) ↔ (evalM mem e ε φ ↔ evalM mem e ε ψ) := by
  change evalM mem e ε (φ 🡒 ψ) ∧ evalM mem e ε (ψ 🡒 φ) ↔ _
  rw [evalM_imp, evalM_imp]
  exact iff_iff_implies_and_implies.symm

lemma evalM_all {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∀¹ φ) ↔ ∀ d : V, evalM mem (d :> e) ε φ := Iff.rfl

lemma evalM_exs {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∃¹ φ) ↔ ∃ d : V, evalM mem (d :> e) ε φ := Iff.rfl

lemma evalM_ballMem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (Semiformula.ballMem t φ) ↔
      ∀ d : V, mem d (tvRaw e ε t) → evalM mem (d :> e) ε φ := by
  change (∀ d : V, evalM mem (d :> e) ε
    (Semiformula.Operator.Mem.mem.operator ![#0, Rew.bShift t] 🡒 φ)) ↔ _
  refine forall_congr' fun d => ?_
  rw [evalM_imp, evalM_mem]
  change (mem d (tvRaw (d :> e) ε (Rew.bShift t)) → _) ↔ _
  rw [tvRaw_bShift]

lemma evalM_bexsMem {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (Semiformula.bexsMem t φ) ↔
      ∃ d : V, mem d (tvRaw e ε t) ∧ evalM mem (d :> e) ε φ := by
  change (∃ d : V, evalM mem (d :> e) ε
    (Semiformula.Operator.Mem.mem.operator ![#0, Rew.bShift t] ⋏ φ)) ↔ _
  refine exists_congr fun d => ?_
  rw [evalM_and, evalM_mem]
  change (mem d (tvRaw (d :> e) ε (Rew.bShift t)) ∧ _) ↔ _
  rw [tvRaw_bShift]

lemma evalM_subst {V : Type} {mem : V → V → Prop} {ξ : Type*} {n₁ n₂ : ℕ}
    (e : Fin n₂ → V) (ε : ξ → V) (v : Fin n₁ → Semiterm ℒₛₑₜ ξ n₂)
    (φ : Semiformula ℒₛₑₜ ξ n₁) :
    evalM mem e ε (φ ⇜ v) ↔ evalM mem (fun i => tvRaw e ε (v i)) ε φ := by
  exact evalRaw_rew Eq mem e ε (Rew.subst v) φ

lemma evalM_emb {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semisentence ℒₛₑₜ n) :
    evalM mem e ε (Rewriting.emb φ) ↔ evalM mem e Empty.elim φ := by
  refine (evalRaw_rew Eq mem e ε Rew.emb φ).trans ?_
  exact evalRaw_congr Eq mem φ rfl (funext fun x => x.elim)

lemma evalM_existsUnique {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalM mem e ε (∃¹! φ) ↔ ∃! y : V, evalM mem (y :> e) ε φ := by
  unfold Semiformula.existsUnique ExistsUnique
  rw [evalM_exs]
  refine exists_congr fun y => ?_
  rw [evalM_and, evalM_subst, evalM_all]
  have he1 : (fun k : Fin (n + 1) =>
      tvRaw (y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 1)) k)) =
      (y :> e) := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    simp [BinderNotation.finSuccItr, tvRaw]
  rw [he1]
  refine and_congr Iff.rfl (forall_congr' fun z => ?_)
  rw [evalM_imp, evalM_subst, evalM_eq]
  have he2 : (fun k : Fin (n + 1) =>
      tvRaw (z :> y :> e) ε ((#0 :> fun x : Fin n => #(BinderNotation.finSuccItr x 2)) k)) =
      (z :> e) := by
    funext k
    refine Fin.cases rfl (fun j => ?_) k
    simp [BinderNotation.finSuccItr, tvRaw]
  rw [he2]
  rfl

lemma tvRaw_toEmpty {V : Type} {n : ℕ} (e : Fin n → V) (ε : ℕ → V) (ε0 : Empty → V)
    (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅) :
    tvRaw e ε0 (t.toEmpty h) = tvRaw e ε t := by
  cases t with
  | bvar i => rfl
  | fvar x => exact absurd h (by simp [Semiterm.freeVariables])
  | func f _ => exact (f : Empty).elim

lemma evalM_toEmpty {V : Type} {mem : V → V → Prop} :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ℕ n) (h : φ.freeVariables = ∅)
      (e : Fin n → V) (ε : ℕ → V) (ε0 : Empty → V),
      evalM mem e ε0 (φ.toEmpty h) ↔ evalM mem e ε φ
  | _, Semiformula.verum, _, _, _, _ => Iff.rfl
  | _, Semiformula.falsum, _, _, _, _ => Iff.rfl
  | _, Semiformula.rel Language.Set.Rel.eq v, h, e, ε, ε0 => by
      change tvRaw e ε0 ((v 0).toEmpty _) = tvRaw e ε0 ((v 1).toEmpty _) ↔
        tvRaw e ε (v 0) = tvRaw e ε (v 1)
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.rel Language.Set.Rel.mem v, h, e, ε, ε0 => by
      change mem (tvRaw e ε0 ((v 0).toEmpty _)) (tvRaw e ε0 ((v 1).toEmpty _)) ↔
        mem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.nrel Language.Set.Rel.eq v, h, e, ε, ε0 => by
      change ¬ tvRaw e ε0 ((v 0).toEmpty _) = tvRaw e ε0 ((v 1).toEmpty _) ↔
        ¬ tvRaw e ε (v 0) = tvRaw e ε (v 1)
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.nrel Language.Set.Rel.mem v, h, e, ε, ε0 => by
      change ¬ mem (tvRaw e ε0 ((v 0).toEmpty _)) (tvRaw e ε0 ((v 1).toEmpty _)) ↔
        ¬ mem (tvRaw e ε (v 0)) (tvRaw e ε (v 1))
      rw [tvRaw_toEmpty, tvRaw_toEmpty]
  | _, Semiformula.and φ ψ, h, e, ε, ε0 =>
      and_congr (evalM_toEmpty φ _ e ε ε0) (evalM_toEmpty ψ _ e ε ε0)
  | _, Semiformula.or φ ψ, h, e, ε, ε0 =>
      or_congr (evalM_toEmpty φ _ e ε ε0) (evalM_toEmpty ψ _ e ε ε0)
  | _, Semiformula.all φ, h, e, ε, ε0 =>
      forall_congr' fun d => evalM_toEmpty φ h (d :> e) ε ε0
  | _, Semiformula.exs φ, h, e, ε, ε0 =>
      exists_congr fun d => evalM_toEmpty φ h (d :> e) ε ε0

lemma evalM_allClosure_elim {V : Type} {mem : V → V → Prop} :
    ∀ {m : ℕ} (ψ : Semiformula ℒₛₑₜ ℕ m) (ε : ℕ → V),
      evalM mem (Fin.elim0 : Fin 0 → V) ε (∀¹* ψ) →
        ∀ w : Fin m → V, evalM mem w ε ψ
  | 0, ψ, ε, h, w => by
      have hw : w = Fin.elim0 := Subsingleton.elim _ _
      rwa [hw]
  | m + 1, ψ, ε, h, w => by
      have h1 := evalM_allClosure_elim (m := m) (∀¹ ψ) ε h (fun i => w i.succ)
      have h2 := h1 (w 0)
      have hw : (w 0 :> fun i : Fin m => w i.succ) = w := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hw] at h2

lemma fixitr_fvar_aux (n m x : ℕ) :
    Rew.fixitr n m (Semiterm.fvar x : Semiterm ℒₛₑₜ ℕ n) =
      if h : x < m then Semiterm.bvar (Fin.natAdd n ⟨x, h⟩) else Semiterm.fvar (x - m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Rew.fix (Rew.fixitr n m (Semiterm.fvar x)) = _
    rw [ih]
    by_cases hx : x < m
    · have hx' : x < m + 1 := by omega
      simp only [dif_pos hx, dif_pos hx']
      rfl
    · by_cases hx' : x < m + 1
      · have he : x = m := by omega
        subst x
        simp only [dif_neg (Nat.lt_irrefl m), dif_pos (Nat.lt_succ_self m), Nat.sub_self]
        rfl
      · have he : x - m = x - (m + 1) + 1 := by omega
        simp only [dif_neg hx, dif_neg hx', he]
        rfl

lemma evalM_univCl_elim {V : Type} {mem : V → V → Prop} (ψ : Proposition ℒₛₑₜ)
    (h : evalM mem Fin.elim0 Empty.elim (Semiformula.univCl ψ)) (ε : ℕ → V) :
    evalM mem Fin.elim0 ε ψ := by
  let m := ψ.fvSup
  let εOuter : ℕ → V := fun k => ε (k + m)
  unfold Semiformula.univCl at h
  rw [evalM_toEmpty _ _ Fin.elim0 εOuter Empty.elim] at h
  unfold Semiformula.univCl' at h
  have h1 := evalM_allClosure_elim (Rew.fixitr 0 m ▹ ψ) εOuter h (fun i => ε i.val)
  have h2 := (evalRaw_rew Eq mem (fun i : Fin (0 + m) => ε i.val) εOuter (Rew.fixitr 0 m) ψ).mp h1
  refine (evalRaw_congr Eq mem ψ (Subsingleton.elim _ _) ?_).mp h2
  funext x
  rw [fixitr_fvar_aux 0 m x]
  by_cases hx : x < m
  · simp only [dif_pos hx, tvRaw, Fin.natAdd]
    simp
  · simp only [dif_neg hx, tvRaw, εOuter]
    congr 1
    omega

/- ## Section 2: Arbitrary Model of ZFC Toolkit -/

structure ZFCModel where
  V : Type
  mem : V → V → Prop
  sat : ∀ ψ ∈ 𝗭𝗙𝗖, evalM mem Fin.elim0 Empty.elim ψ

section WithModel

variable (M0 : ZFCModel)

def mEv {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence n) : Prop :=
  evalM M0.mem e Empty.elim φ

lemma mEv_top {n : ℕ} (e : Fin n → M0.V) : mEv M0 e (⊤ : SetTheorySemisentence n) ↔ True := Iff.rfl
lemma mEv_bot {n : ℕ} (e : Fin n → M0.V) : mEv M0 e (⊥ : SetTheorySemisentence n) ↔ False := Iff.rfl
lemma mEv_eq {n : ℕ} (e : Fin n → M0.V) (t₁ t₂ : Semiterm ℒₛₑₜ Empty n) :
    mEv M0 e (op(=).operator ![t₁, t₂]) ↔ tvRaw e Empty.elim t₁ = tvRaw e Empty.elim t₂ := Iff.rfl
lemma mEv_mem {n : ℕ} (e : Fin n → M0.V) (t₁ t₂ : Semiterm ℒₛₑₜ Empty n) :
    mEv M0 e (Semiformula.Operator.Mem.mem.operator ![t₁, t₂]) ↔
      M0.mem (tvRaw e Empty.elim t₁) (tvRaw e Empty.elim t₂) := Iff.rfl
lemma mEv_not {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence n) :
    mEv M0 e (∼φ) ↔ ¬ mEv M0 e φ := evalM_not e Empty.elim φ
lemma mEv_and {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ ⋏ ψ) ↔ mEv M0 e φ ∧ mEv M0 e ψ := Iff.rfl
lemma mEv_or {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ ⋎ ψ) ↔ mEv M0 e φ ∨ mEv M0 e ψ := Iff.rfl
lemma mEv_imp {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ 🡒 ψ) ↔ (mEv M0 e φ → mEv M0 e ψ) := evalM_imp e Empty.elim φ ψ
lemma mEv_iff {n : ℕ} (e : Fin n → M0.V) (φ ψ : SetTheorySemisentence n) :
    mEv M0 e (φ 🡘 ψ) ↔ (mEv M0 e φ ↔ mEv M0 e ψ) := evalM_iff e Empty.elim φ ψ
lemma mEv_all {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∀¹ φ) ↔ ∀ d : M0.V, mEv M0 (d :> e) φ := Iff.rfl
lemma mEv_exs {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∃¹ φ) ↔ ∃ d : M0.V, mEv M0 (d :> e) φ := Iff.rfl
lemma mEv_ballMem {n : ℕ} (e : Fin n → M0.V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (Semiformula.ballMem t φ) ↔
      ∀ d : M0.V, M0.mem d (tvRaw e Empty.elim t) → mEv M0 (d :> e) φ :=
  evalM_ballMem e Empty.elim t φ
lemma mEv_bexsMem {n : ℕ} (e : Fin n → M0.V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (Semiformula.bexsMem t φ) ↔
      ∃ d : M0.V, M0.mem d (tvRaw e Empty.elim t) ∧ mEv M0 (d :> e) φ :=
  evalM_bexsMem e Empty.elim t φ
lemma mEv_subst {n₁ n₂ : ℕ} (e : Fin n₂ → M0.V) (v : Fin n₁ → Semiterm ℒₛₑₜ Empty n₂)
    (φ : SetTheorySemisentence n₁) :
    mEv M0 e (φ ⇜ v) ↔ mEv M0 (fun i => tvRaw e Empty.elim (v i)) φ :=
  evalM_subst e Empty.elim v φ
lemma mEv_existsUnique {n : ℕ} (e : Fin n → M0.V) (φ : SetTheorySemisentence (n + 1)) :
    mEv M0 e (∃¹! φ) ↔ ∃! y : M0.V, mEv M0 (y :> e) φ :=
  evalM_existsUnique e Empty.elim φ

lemma extV {x y : M0.V} (h : ∀ z : M0.V, M0.mem z x ↔ M0.mem z y) : x = y := by
  have hax : mEv M0 Fin.elim0 Axiom.extentionality :=
    M0.sat Axiom.extentionality (Or.inl ZermeloFraenkel.axiom_of_extentionality)
  unfold Axiom.extentionality at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_all] at h1
  have h2 := h1 y
  rw [mEv_iff, mEv_eq, mEv_all] at h2
  refine h2.mpr fun z => ?_
  rw [mEv_iff, mEv_mem, mEv_mem]
  exact h z

lemma exists_emptyV : ∃ e : M0.V, ∀ y : M0.V, ¬ M0.mem y e := by
  have hax : mEv M0 Fin.elim0 Axiom.empty :=
    M0.sat Axiom.empty (Or.inl ZermeloFraenkel.axiom_of_empty_set)
  unfold Axiom.empty at hax
  rw [mEv_exs] at hax
  obtain ⟨e, he⟩ := hax
  rw [mEv_all] at he
  refine ⟨e, fun y => ?_⟩
  have hy := he y
  rw [mEv_not, mEv_mem] at hy
  exact hy

noncomputable def emptyV : M0.V := (exists_emptyV M0).choose

lemma not_mem_emptyV (y : M0.V) : ¬ M0.mem y (emptyV M0) :=
  (exists_emptyV M0).choose_spec y

lemma exists_doubletonV (x y : M0.V) :
    ∃ p : M0.V, ∀ z : M0.V, M0.mem z p ↔ z = x ∨ z = y := by
  have hax : mEv M0 Fin.elim0 Axiom.pairing :=
    M0.sat Axiom.pairing (Or.inl ZermeloFraenkel.axiom_of_pairing)
  unfold Axiom.pairing at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_all] at h1
  have h2 := h1 y
  rw [mEv_exs] at h2
  obtain ⟨p, hp⟩ := h2
  rw [mEv_all] at hp
  refine ⟨p, fun z => ?_⟩
  have hz := hp z
  rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_eq] at hz
  exact hz

noncomputable def doubletonV (x y : M0.V) : M0.V := (exists_doubletonV M0 x y).choose

lemma mem_doubletonV {z x y : M0.V} :
    M0.mem z (doubletonV M0 x y) ↔ z = x ∨ z = y :=
  (exists_doubletonV M0 x y).choose_spec z

noncomputable def singletonV (x : M0.V) : M0.V := doubletonV M0 x x

lemma mem_singletonV {z x : M0.V} :
    M0.mem z (singletonV M0 x) ↔ z = x := by
  unfold singletonV
  rw [mem_doubletonV, or_self]

lemma exists_sUnionV (x : M0.V) :
    ∃ u : M0.V, ∀ z : M0.V, M0.mem z u ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w := by
  have hax : mEv M0 Fin.elim0 Axiom.union :=
    M0.sat Axiom.union (Or.inl ZermeloFraenkel.axiom_of_union)
  unfold Axiom.union at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_exs] at h1
  obtain ⟨u, hu⟩ := h1
  rw [mEv_all] at hu
  refine ⟨u, fun z => ?_⟩
  have hz := hu z
  rw [mEv_iff, mEv_mem, mEv_bexsMem] at hz
  exact hz

noncomputable def sUnionV (x : M0.V) : M0.V := (exists_sUnionV M0 x).choose

lemma mem_sUnionV {z x : M0.V} :
    M0.mem z (sUnionV M0 x) ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w :=
  (exists_sUnionV M0 x).choose_spec z

noncomputable def unionV (x y : M0.V) : M0.V := sUnionV M0 (doubletonV M0 x y)

lemma mem_unionV {z x y : M0.V} :
    M0.mem z (unionV M0 x y) ↔ M0.mem z x ∨ M0.mem z y := by
  unfold unionV
  rw [mem_sUnionV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (mem_doubletonV M0).mp hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨x, (mem_doubletonV M0).mpr (Or.inl rfl), hz⟩
    · exact ⟨y, (mem_doubletonV M0).mpr (Or.inr rfl), hz⟩

noncomputable def insertV (x y : M0.V) : M0.V := unionV M0 (singletonV M0 x) y

lemma mem_insertV {z x y : M0.V} :
    M0.mem z (insertV M0 x y) ↔ z = x ∨ M0.mem z y := by
  unfold insertV
  rw [mem_unionV, mem_singletonV]

lemma sUnionV_singletonV (x : M0.V) : sUnionV M0 (singletonV M0 x) = x := by
  apply extV M0
  intro z
  rw [mem_sUnionV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rwa [(mem_singletonV M0).mp hw] at hz
  · intro hz
    exact ⟨x, (mem_singletonV M0).mpr rfl, hz⟩

lemma exists_powersetV (x : M0.V) :
    ∃ P : M0.V, ∀ z : M0.V, M0.mem z P ↔ ∀ w : M0.V, M0.mem w z → M0.mem w x := by
  have hax : mEv M0 Fin.elim0 Axiom.power :=
    M0.sat Axiom.power (Or.inl ZermeloFraenkel.axiom_of_power_set)
  unfold Axiom.power at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_exs] at h1
  obtain ⟨P, hP⟩ := h1
  rw [mEv_all] at hP
  refine ⟨P, fun z => ?_⟩
  have hz := hP z
  rw [mEv_iff, mEv_mem, mEv_subst] at hz
  refine hz.trans ?_
  unfold SetTheory.isSubsetOf
  rw [mEv_ballMem]
  rfl

noncomputable def powersetV (x : M0.V) : M0.V := (exists_powersetV M0 x).choose

lemma mem_powersetV {z x : M0.V} :
    M0.mem z (powersetV M0 x) ↔ ∀ w : M0.V, M0.mem w z → M0.mem w x :=
  (exists_powersetV M0 x).choose_spec z

lemma foundationV (x : M0.V) (hne : ∃ y : M0.V, M0.mem y x) :
    ∃ y : M0.V, M0.mem y x ∧ ∀ z : M0.V, M0.mem z x → ¬ M0.mem z y := by
  have hax : mEv M0 Fin.elim0 Axiom.foundation :=
    M0.sat Axiom.foundation (Or.inl ZermeloFraenkel.axiom_of_foundation)
  unfold Axiom.foundation at hax
  rw [mEv_all] at hax
  have h1 := hax x
  rw [mEv_imp, mEv_subst, mEv_bexsMem] at h1
  have hne' : mEv M0 ![x] SetTheory.isNonempty := hne
  have h2 := h1 (by
    unfold mEv at hne' ⊢
    refine (evalRaw_congr Eq M0.mem SetTheory.isNonempty ?_ rfl).mpr hne'
    funext i; fin_cases i; rfl)
  obtain ⟨y, hyx, hymin⟩ := h2
  rw [mEv_ballMem] at hymin
  refine ⟨y, hyx, fun z hzx => ?_⟩
  have hz := hymin z hzx
  rw [mEv_not, mEv_mem] at hz
  exact hz

lemma irreflV (x : M0.V) : ¬ M0.mem x x := by
  intro hxx
  obtain ⟨y, hy, hmin⟩ := foundationV M0 (singletonV M0 x) ⟨x, (mem_singletonV M0).mpr rfl⟩
  have hyx : y = x := (mem_singletonV M0).mp hy
  subst y
  exact hmin x ((mem_singletonV M0).mpr rfl) hxx

lemma asymmV {x y : M0.V} (hxy : M0.mem x y) (hyx : M0.mem y x) : False := by
  obtain ⟨u, hu, hmin⟩ := foundationV M0 (doubletonV M0 x y) ⟨x, (mem_doubletonV M0).mpr (Or.inl rfl)⟩
  rcases (mem_doubletonV M0).mp hu with rfl | rfl
  · exact hmin y ((mem_doubletonV M0).mpr (Or.inr rfl)) hyx
  · exact hmin x ((mem_doubletonV M0).mpr (Or.inl rfl)) hxy

lemma succV_inj {a b : M0.V} (h : insertV M0 a a = insertV M0 b b) : a = b := by
  by_contra hne
  have ha : M0.mem a (insertV M0 b b) := h ▸ (mem_insertV M0).mpr (Or.inl rfl)
  have hb : M0.mem b (insertV M0 a a) := h.symm ▸ (mem_insertV M0).mpr (Or.inl rfl)
  have hab : M0.mem a b := ((mem_insertV M0).mp ha).resolve_left hne
  have hba : M0.mem b a := ((mem_insertV M0).mp hb).resolve_left (Ne.symm hne)
  exact asymmV M0 hab hba

lemma sepV (X : M0.V) (φ : SetTheorySemiproposition 1) (ε : ℕ → M0.V) :
    ∃ Y : M0.V, ∀ z : M0.V, M0.mem z Y ↔ M0.mem z X ∧ evalM M0.mem ![z] ε φ := by
  have hax := M0.sat (Axiom.separationSchema φ) (Or.inl (ZermeloFraenkel.axiom_of_separation φ))
  have hinst := evalM_univCl_elim _ hax ε
  rw [evalM_all] at hinst
  have h1 := hinst X
  rw [evalM_exs] at h1
  obtain ⟨Y, hY⟩ := h1
  rw [evalM_all] at hY
  refine ⟨Y, fun z => ?_⟩
  have hz := hY z
  rw [evalM_iff, evalM_mem, evalM_and, evalM_mem, evalM_subst] at hz
  refine hz.trans (and_congr Iff.rfl ?_)
  refine evalRaw_congr Eq M0.mem φ ?_ rfl
  funext i; fin_cases i; rfl

lemma exists_sInterV (x : M0.V) :
    ∃ u : M0.V, ∀ z : M0.V, M0.mem z u ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y := by
  by_cases hne : ∃ w₀ : M0.V, M0.mem w₀ x
  · obtain ⟨w₀, hw₀⟩ := hne
    let φ : SetTheorySemiproposition 1 :=
      Semiformula.ballMem (&0) (Semiformula.rel Language.Set.Rel.mem ![#1, #0])
    obtain ⟨Y, hY⟩ := sepV M0 w₀ φ (fun _ => x)
    refine ⟨Y, fun z => ?_⟩
    rw [hY z]
    have hφ : evalM M0.mem ![z] (fun _ => x) φ ↔ ∀ y : M0.V, M0.mem y x → M0.mem z y := by
      dsimp only [φ]
      rw [evalM_ballMem]
      rfl
    rw [hφ]
    exact ⟨fun ⟨_, hall⟩ => ⟨⟨w₀, hw₀⟩, hall⟩, fun ⟨_, hall⟩ => ⟨hall w₀ hw₀, hall⟩⟩
  · refine ⟨emptyV M0, fun z => ?_⟩
    simp only [not_mem_emptyV, hne, false_and]

noncomputable def sInterV (x : M0.V) : M0.V := (exists_sInterV M0 x).choose

lemma mem_sInterV {z x : M0.V} :
    M0.mem z (sInterV M0 x) ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y :=
  (exists_sInterV M0 x).choose_spec z

noncomputable def kpairV (a b : M0.V) : M0.V :=
  doubletonV M0 (singletonV M0 a) (doubletonV M0 a b)

lemma kpairV_inj {a b c d : M0.V} (h : kpairV M0 a b = kpairV M0 c d) : a = c ∧ b = d := by
  have hc_mem : M0.mem (singletonV M0 c) (kpairV M0 a b) :=
    h ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
  have hac : a = c := by
    have ha_mem : M0.mem (singletonV M0 a) (kpairV M0 c d) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
    rcases (mem_doubletonV M0).mp ha_mem with h1 | h1
    · have : M0.mem c (singletonV M0 a) := h1 ▸ (mem_singletonV M0).mpr rfl
      exact ((mem_singletonV M0).mp this).symm
    · have : M0.mem c (singletonV M0 a) := h1 ▸ (mem_doubletonV M0).mpr (Or.inl rfl)
      exact ((mem_singletonV M0).mp this).symm
  subst hac
  refine ⟨rfl, ?_⟩
  by_cases hab : a = b
  · subst hab
    have hd_mem : M0.mem (doubletonV M0 a d) (kpairV M0 a a) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    have hdaa : doubletonV M0 a d = singletonV M0 a := by
      rcases (mem_doubletonV M0).mp hd_mem with h1 | h1
      · exact h1
      · exact h1
    have : M0.mem d (singletonV M0 a) := hdaa ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    exact ((mem_singletonV M0).mp this).symm
  · have hne : doubletonV M0 a b ≠ singletonV M0 a := by
      intro heq
      have : M0.mem b (singletonV M0 a) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
      exact hab ((mem_singletonV M0).mp this).symm
    have hab_mem : M0.mem (doubletonV M0 a b) (kpairV M0 a d) :=
      h ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    have heq : doubletonV M0 a b = doubletonV M0 a d :=
      ((mem_doubletonV M0).mp hab_mem).resolve_left hne
    have : M0.mem b (doubletonV M0 a d) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
    exact ((mem_doubletonV M0).mp this).resolve_left (Ne.symm hab)

lemma sInterV_kpairV (a b : M0.V) : sInterV M0 (kpairV M0 a b) = singletonV M0 a := by
  apply extV M0
  intro z
  rw [mem_sInterV, mem_singletonV]
  constructor
  · rintro ⟨_, hall⟩
    exact (mem_singletonV M0).mp (hall (singletonV M0 a) ((mem_doubletonV M0).mpr (Or.inl rfl)))
  · rintro rfl
    refine ⟨⟨singletonV M0 z, (mem_doubletonV M0).mpr (Or.inl rfl)⟩, fun y hy => ?_⟩
    rcases (mem_doubletonV M0).mp hy with rfl | rfl
    · exact (mem_singletonV M0).mpr rfl
    · exact (mem_doubletonV M0).mpr (Or.inl rfl)

lemma sUnionV_kpairV (a b : M0.V) : sUnionV M0 (kpairV M0 a b) = doubletonV M0 a b := by
  apply extV M0
  intro z
  rw [mem_sUnionV, mem_doubletonV]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases (mem_doubletonV M0).mp hw with rfl | rfl
    · exact Or.inl ((mem_singletonV M0).mp hz)
    · exact (mem_doubletonV M0).mp hz
  · rintro (rfl | rfl)
    · exact ⟨singletonV M0 z, (mem_doubletonV M0).mpr (Or.inl rfl), (mem_singletonV M0).mpr rfl⟩
    · exact ⟨doubletonV M0 a z, (mem_doubletonV M0).mpr (Or.inr rfl), (mem_doubletonV M0).mpr (Or.inr rfl)⟩

noncomputable def pi1V (w : M0.V) : M0.V := sUnionV M0 (sInterV M0 w)

lemma pi1V_kpairV (a b : M0.V) : pi1V M0 (kpairV M0 a b) = a := by
  unfold pi1V
  rw [sInterV_kpairV, sUnionV_singletonV]

lemma exists_pi2SepV (w : M0.V) :
    ∃ s : M0.V, ∀ z : M0.V, M0.mem z s ↔
      M0.mem z (sUnionV M0 w) ∧ (M0.mem z (sInterV M0 w) → sUnionV M0 w = sInterV M0 w) := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.mem ![#0, &0] 🡒
      Semiformula.rel Language.Set.Rel.eq ![&1, &0]
  let ε : ℕ → M0.V := fun k => if k = 0 then sInterV M0 w else sUnionV M0 w
  obtain ⟨s, hs⟩ := sepV M0 (sUnionV M0 w) φ ε
  refine ⟨s, fun z => ?_⟩
  rw [hs z]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_imp]
  rfl

noncomputable def pi2SepV (w : M0.V) : M0.V := (exists_pi2SepV M0 w).choose

lemma mem_pi2SepV {z w : M0.V} :
    M0.mem z (pi2SepV M0 w) ↔
      M0.mem z (sUnionV M0 w) ∧ (M0.mem z (sInterV M0 w) → sUnionV M0 w = sInterV M0 w) :=
  (exists_pi2SepV M0 w).choose_spec z

noncomputable def pi2V (w : M0.V) : M0.V := sUnionV M0 (pi2SepV M0 w)

lemma pi2V_kpairV (a b : M0.V) : pi2V M0 (kpairV M0 a b) = b := by
  unfold pi2V
  have hsep : pi2SepV M0 (kpairV M0 a b) = singletonV M0 b := by
    apply extV M0
    intro z
    rw [mem_pi2SepV, sUnionV_kpairV, sInterV_kpairV, mem_doubletonV, mem_singletonV, mem_singletonV]
    by_cases hab : a = b
    · subst hab
      have hdd : doubletonV M0 a a = singletonV M0 a := rfl
      simp [hdd]
    · have hne : doubletonV M0 a b ≠ singletonV M0 a := by
        intro heq
        have : M0.mem b (singletonV M0 a) := heq ▸ (mem_doubletonV M0).mpr (Or.inr rfl)
        exact hab ((mem_singletonV M0).mp this).symm
      constructor
      · rintro ⟨rfl | rfl, h2⟩
        · exact (hne (h2 rfl)).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, fun hba => (hab hba.symm).elim⟩
  rw [hsep, sUnionV_singletonV]

/- ## Section 3: Basic `mEv` Evaluations & Remaining ZFC Set Constructors -/

lemma mEv_e0 (e1 e2 : Fin 0 → M0.V) (φ : SetTheorySemisentence 0) :
    mEv M0 e1 φ ↔ mEv M0 e2 φ := by
  rw [Subsingleton.elim e1 e2]

lemma mEv_e1 (y : M0.V) (e : Fin 0 → M0.V) (φ : SetTheorySemisentence 1) :
    mEv M0 (y :> e) φ ↔ mEv M0 ![y] φ := by
  rw [Subsingleton.elim e ![]]

lemma mEv_congr {n : ℕ} {e₁ e₂ : Fin n → M0.V} (φ : SetTheorySemisentence n) (he : e₁ = e₂) :
    mEv M0 e₁ φ ↔ mEv M0 e₂ φ := by
  subst he; rfl

lemma mEv_subst1 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 1) (i₀ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀]) ↔ mEv M0 ![e i₀] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k; rfl

lemma mEv_subst2 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 2) (i₀ i₁ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀, #i₁]) ↔ mEv M0 ![e i₀, e i₁] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k <;> rfl

lemma mEv_subst3 {m : ℕ} (e : Fin m → M0.V) (φ : SetTheorySemisentence 3) (i₀ i₁ i₂ : Fin m) :
    mEv M0 e (φ ⇜ ![#i₀, #i₁, #i₂]) ↔ mEv M0 ![e i₀, e i₁, e i₂] φ := by
  rw [mEv_subst]
  refine mEv_congr M0 φ ?_
  funext k; fin_cases k <;> rfl

lemma ev_isEmpty (x : M0.V) : mEv M0 ![x] SetTheory.isEmpty ↔ x = emptyV M0 := by
  unfold SetTheory.isEmpty
  rw [mEv_all]
  constructor
  · intro h
    apply extV M0
    intro z
    have hz := h z
    rw [mEv_not, mEv_mem] at hz
    exact ⟨fun hzx => (hz hzx).elim, fun hze => (not_mem_emptyV M0 z hze).elim⟩
  · rintro rfl y
    rw [mEv_not, mEv_mem]
    exact not_mem_emptyV M0 y

lemma ev_isNonempty (x : M0.V) : mEv M0 ![x] SetTheory.isNonempty ↔ ∃ y : M0.V, M0.mem y x := Iff.rfl

lemma ev_isSubsetOf (x y : M0.V) :
    mEv M0 ![x, y] SetTheory.isSubsetOf ↔ ∀ z : M0.V, M0.mem z x → M0.mem z y := by
  unfold SetTheory.isSubsetOf
  rw [mEv_ballMem]
  rfl

lemma ev_doubleton (p x y : M0.V) :
    mEv M0 ![p, x, y] SetTheory.doubleton.dfn ↔ p = doubletonV M0 x y := by
  unfold SetTheory.doubleton.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z p ↔ z = x ∨ z = y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_eq]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_doubletonV]
    · rintro rfl z
      rw [mem_doubletonV]

lemma ev_singleton (p x : M0.V) :
    mEv M0 ![p, x] SetTheory.singleton.dfn ↔ p = singletonV M0 x := by
  unfold SetTheory.singleton.dfn
  exact (mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 p x x)

lemma ev_sUnion (u x : M0.V) :
    mEv M0 ![u, x] SetTheory.sUnion.dfn ↔ u = sUnionV M0 x := by
  unfold SetTheory.sUnion.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z u ↔ ∃ w : M0.V, M0.mem w x ∧ M0.mem z w).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_bexsMem]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_sUnionV]
    · rintro rfl z
      rw [mem_sUnionV]

lemma ev_union (u x y : M0.V) :
    mEv M0 ![u, x, y] SetTheory.union.dfn ↔ u = unionV M0 x y := by
  unfold SetTheory.union.dfn unionV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d : M0.V, d = doubletonV M0 x y → u = sUnionV M0 d).trans
    ⟨fun h => h (doubletonV M0 x y) rfl, fun h d hd => hd ▸ h⟩
  refine forall_congr' fun d => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 d x y))
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 u d))

lemma ev_insert (u x y : M0.V) :
    mEv M0 ![u, x, y] SetTheory.insert.dfn ↔ u = insertV M0 x y := by
  unfold SetTheory.insert.dfn insertV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ s : M0.V, s = singletonV M0 x → u = unionV M0 s y).trans
    ⟨fun h => h (singletonV M0 x) rfl, fun h s hs => hs ▸ h⟩
  refine forall_congr' fun s => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst2 M0 _ _ _ _).trans (ev_singleton M0 s x))
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_union M0 u s y))

lemma ev_sInter (u x : M0.V) :
    mEv M0 ![u, x] SetTheory.sInter.dfn ↔ u = sInterV M0 x := by
  unfold SetTheory.sInter.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V,
      M0.mem z u ↔ (∃ y : M0.V, M0.mem y x) ∧ ∀ y : M0.V, M0.mem y x → M0.mem z y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_and, mEv_ballMem]
    exact iff_congr Iff.rfl (and_congr ((mEv_subst1 M0 _ _ _).trans (ev_isNonempty M0 x)) Iff.rfl)
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_sInterV]
    · rintro rfl z
      rw [mem_sInterV]

lemma ev_kpair (k x y : M0.V) :
    mEv M0 ![k, x, y] SetTheory.kpair.dfn ↔ k = kpairV M0 x y := by
  unfold SetTheory.kpair.dfn kpairV
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ x' : M0.V, x' = singletonV M0 x →
      ∀ z : M0.V, z = doubletonV M0 x y → k = doubletonV M0 x' z).trans
    ⟨fun h => h (singletonV M0 x) rfl (doubletonV M0 x y) rfl,
     fun h x' hx' z hz => by subst hx' hz; exact h⟩
  refine forall_congr' fun x' => ?_
  rw [mEv_imp, mEv_all]
  refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_singleton M0 x' x)) (forall_congr' fun z => ?_)
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 z x y))
    ((mEv_subst3 M0 _ _ _ _ _).trans (ev_doubleton M0 k x' z))

lemma ev_pi1 (p w : M0.V) :
    mEv M0 ![p, w] SetTheory.kpair.π₁.dfn ↔ p = pi1V M0 w := by
  unfold SetTheory.kpair.π₁.dfn pi1V
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ i : M0.V, i = sInterV M0 w → p = sUnionV M0 i).trans
    ⟨fun h => h (sInterV M0 w) rfl, fun h i hi => hi ▸ h⟩
  refine forall_congr' fun i => ?_
  rw [mEv_imp]
  exact imp_congr
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sInter M0 i w))
    ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 p i))

lemma ev_pi2 (p w : M0.V) :
    mEv M0 ![p, w] SetTheory.kpair.π₂.dfn ↔ p = pi2V M0 w := by
  unfold SetTheory.kpair.π₂.dfn pi2V
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ u : M0.V, u = sUnionV M0 w → ∀ i : M0.V, i = sInterV M0 w →
      ∀ s : M0.V, (∀ z : M0.V, M0.mem z s ↔ M0.mem z u ∧ (M0.mem z i → u = i)) →
        p = sUnionV M0 s).trans ?_
  · refine forall_congr' fun u => ?_
    rw [mEv_imp, mEv_all]
    refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 u w)) (forall_congr' fun i => ?_)
    rw [mEv_imp, mEv_all]
    refine imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_sInter M0 i w)) (forall_congr' fun s => ?_)
    rw [mEv_imp, mEv_all]
    refine imp_congr (forall_congr' fun z => ?_) ((mEv_subst2 M0 _ _ _ _).trans (ev_sUnion M0 p s))
    rw [mEv_iff, mEv_mem, mEv_and, mEv_mem, mEv_imp, mEv_mem, mEv_eq]
    rfl
  · constructor
    · intro h
      exact h (sUnionV M0 w) rfl (sInterV M0 w) rfl (pi2SepV M0 w) (fun z => mem_pi2SepV M0)
    · intro hp u hu i hi s hs
      subst hu hi
      have hseq : s = pi2SepV M0 w := extV M0 fun z => (hs z).trans (mem_pi2SepV M0).symm
      rw [hseq, hp]

lemma ev_succ (y x : M0.V) :
    mEv M0 ![y, x] SetTheory.succ.dfn ↔ y = insertV M0 x x := by
  unfold SetTheory.succ.dfn SetTheory.isSucc
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z y ↔ z = x ∨ M0.mem z x).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_or, mEv_eq, mEv_mem]
    rfl
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_insertV]
    · rintro rfl z
      rw [mem_insertV]

lemma ev_IsInductive (I : M0.V) :
    mEv M0 ![I] SetTheory.IsInductive.dfn ↔
      (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) := by
  unfold SetTheory.IsInductive.dfn
  rw [mEv_and, mEv_all, mEv_ballMem]
  refine and_congr ?_ ?_
  · refine (?_ : _ ↔ ∀ e : M0.V, e = emptyV M0 → M0.mem e I).trans
      ⟨fun h => h (emptyV M0) rfl, fun h e he => he.symm ▸ h⟩
    refine forall_congr' fun e => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_isEmpty M0 e)) Iff.rfl
  · refine forall₂_congr fun y _ => ?_
    rw [mEv_all]
    refine (?_ : _ ↔ ∀ y' : M0.V, y' = insertV M0 y y → M0.mem y' I).trans
      ⟨fun h => h (insertV M0 y y) rfl, fun h y' hy' => hy'.symm ▸ h⟩
    refine forall_congr' fun y' => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst2 M0 _ _ _ _).trans (ev_succ M0 y' y)) Iff.rfl

/- Product, Von Neumann numerals, `vnOmegaV`, `relRangeV`, `funsV`, `zfcAppV` -/

lemma exists_prodV (X Y : M0.V) :
    ∃ P : M0.V, ∀ z : M0.V, M0.mem z P ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y := by
  let ambient := powersetV M0 (powersetV M0 (unionV M0 X Y))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&0)
      (Semiformula.bexsMem (&1)
        (Rew.subst ![#2, #1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))
  let ε : ℕ → M0.V := fun k => if k = 0 then X else Y
  obtain ⟨P, hP⟩ := sepV M0 ambient φ ε
  refine ⟨P, fun z => ?_⟩
  rw [hP z]
  have hφ : evalM M0.mem ![z] ε φ ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y := by
    dsimp only [φ]
    rw [evalM_bexsMem]
    refine exists_congr fun x => and_congr Iff.rfl ?_
    rw [evalM_bexsMem]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    change evalM M0.mem (y :> x :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#2, #1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 z x y)
    funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨x, hx, y, hy, rfl⟩
  rw [mem_powersetV]
  intro w hw
  rw [mem_powersetV]
  intro u hu
  rw [mem_unionV]
  rcases (mem_doubletonV M0).mp hw with rfl | rfl
  · rw [(mem_singletonV M0).mp hu]; exact Or.inl hx
  · rcases (mem_doubletonV M0).mp hu with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hy

noncomputable def prodV (X Y : M0.V) : M0.V := (exists_prodV M0 X Y).choose

lemma mem_prodV {z X Y : M0.V} :
    M0.mem z (prodV M0 X Y) ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y :=
  (exists_prodV M0 X Y).choose_spec z

lemma kpairV_mem_prodV {x y X Y : M0.V} :
    M0.mem (kpairV M0 x y) (prodV M0 X Y) ↔ M0.mem x X ∧ M0.mem y Y := by
  rw [mem_prodV]
  constructor
  · rintro ⟨a, ha, b, hb, heq⟩
    obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
    exact ⟨ha, hb⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl⟩

lemma ev_prod (p X Y : M0.V) :
    mEv M0 ![p, X, Y] SetTheory.prod.dfn ↔ p = prodV M0 X Y := by
  unfold SetTheory.prod.dfn
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z p ↔
      ∃ x : M0.V, M0.mem x X ∧ ∃ y : M0.V, M0.mem y Y ∧ z = kpairV M0 x y).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff, mEv_mem, mEv_bexsMem]
    refine iff_congr Iff.rfl (exists_congr fun x => and_congr_right fun _ => ?_)
    rw [mEv_bexsMem]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    exact (mEv_subst3 M0 _ _ _ _ _).trans (ev_kpair M0 z x y)
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_prodV]
    · rintro rfl z
      rw [mem_prodV]

noncomputable def vnNatV : ℕ → M0.V
  | 0 => emptyV M0
  | k + 1 => insertV M0 (vnNatV k) (vnNatV k)

lemma mem_vnNatV_iff {x : M0.V} {m : ℕ} :
    M0.mem x (vnNatV M0 m) ↔ ∃ k < m, x = vnNatV M0 k := by
  induction m with
  | zero =>
    simp [vnNatV, not_mem_emptyV]
  | succ m ih =>
    simp only [vnNatV, mem_insertV, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨m, Nat.lt_succ_self m, rfl⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, hlt, rfl⟩

lemma vnNatV_lt_mem {a b : ℕ} (h : a < b) : M0.mem (vnNatV M0 a) (vnNatV M0 b) :=
  (mem_vnNatV_iff M0).mpr ⟨a, h, rfl⟩

lemma vnNatV_inj : Function.Injective (vnNatV M0) := by
  intro a b hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hm := vnNatV_lt_mem M0 hlt
    rw [← hab] at hm
    exact (irreflV M0 _ hm).elim
  · rfl
  · have hm := vnNatV_lt_mem M0 hgt
    rw [hab] at hm
    exact (irreflV M0 _ hm).elim

lemma exists_inductiveV :
    ∃ I : M0.V, M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I := by
  have hax : mEv M0 Fin.elim0 Axiom.infinity :=
    M0.sat Axiom.infinity (Or.inl ZermeloFraenkel.axiom_of_infinity)
  unfold Axiom.infinity at hax
  rw [mEv_exs] at hax
  obtain ⟨I, hI⟩ := hax
  refine ⟨I, (ev_IsInductive M0 I).mp ?_⟩
  exact (mEv_congr M0 SetTheory.IsInductive.dfn (by funext i; fin_cases i; rfl)).mp hI

lemma exists_vnOmegaV :
    ∃ ω : M0.V, ∀ x : M0.V, M0.mem x ω ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I := by
  obtain ⟨I₀, hI₀⟩ := exists_inductiveV M0
  let φ : SetTheorySemiproposition 1 :=
    Rewriting.emb “x. ∀ I, !SetTheory.IsInductive.dfn I → x ∈ I”
  obtain ⟨ω, hω⟩ := sepV M0 I₀ φ (fun _ => emptyV M0)
  refine ⟨ω, fun x => ?_⟩
  rw [hω x]
  have hφ : evalM M0.mem ![x] (fun _ => emptyV M0) φ ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I := by
    dsimp only [φ]
    rw [evalM_emb]
    change mEv M0 ![x] “x. ∀ I, !SetTheory.IsInductive.dfn I → x ∈ I” ↔ _
    rw [mEv_all]
    refine forall_congr' fun I => ?_
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_IsInductive M0 I)) Iff.rfl
  rw [hφ]
  exact ⟨And.right, fun hall => ⟨hall I₀ hI₀, hall⟩⟩

noncomputable def vnOmegaV : M0.V := (exists_vnOmegaV M0).choose

lemma mem_vnOmegaV_iff {x : M0.V} :
    M0.mem x (vnOmegaV M0) ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I :=
  (exists_vnOmegaV M0).choose_spec x

lemma vnNatV_mem_vnOmegaV (k : ℕ) : M0.mem (vnNatV M0 k) (vnOmegaV M0) := by
  rw [mem_vnOmegaV_iff]
  intro I ⟨h0, hs⟩
  induction k with
  | zero => exact h0
  | succ k ih => exact hs (vnNatV M0 k) ih

lemma exists_relRangeV (R : M0.V) :
    ∃ r : M0.V, ∀ y : M0.V, M0.mem y r ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R := by
  let ambient := sUnionV M0 (sUnionV M0 R)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (∃¹
        ((Rew.subst ![#0, #1, #2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
          Semiformula.rel Language.Set.Rel.mem ![#0, &0]))
  obtain ⟨r, hr⟩ := sepV M0 ambient φ (fun _ => R)
  refine ⟨r, fun y => ?_⟩
  rw [hr y]
  have hφ : evalM M0.mem ![y] (fun _ => R) φ ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun x => ?_
    rw [evalM_exs]
    constructor
    · rintro ⟨p, hp1, hp2⟩
      change evalM M0.mem (p :> x :> y :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2]) at hp1
      rw [evalM_subst, evalM_emb] at hp1
      have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
        refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
        funext i; fin_cases i <;> rfl)
      subst hpeq
      exact hp2
    · intro hxy
      refine ⟨kpairV M0 x y, ?_, hxy⟩
      change evalM M0.mem (kpairV M0 x y :> x :> y :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #1, #2])
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
      funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun ⟨x, hx⟩ => ⟨?_, x, hx⟩⟩
  rw [mem_sUnionV]
  refine ⟨doubletonV M0 x y, ?_, (mem_doubletonV M0).mpr (Or.inr rfl)⟩
  rw [mem_sUnionV]
  exact ⟨kpairV M0 x y, hx, (mem_doubletonV M0).mpr (Or.inr rfl)⟩

noncomputable def relRangeV (R : M0.V) : M0.V := (exists_relRangeV M0 R).choose

lemma mem_relRangeV {y R : M0.V} :
    M0.mem y (relRangeV M0 R) ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R :=
  (exists_relRangeV M0 R).choose_spec y

lemma exists_funsV (X Y : M0.V) :
    ∃ F : M0.V, ∀ f : M0.V, M0.mem f F ↔
      (∀ p : M0.V, M0.mem p f → M0.mem p (prodV M0 X Y)) ∧
      ∀ x : M0.V, M0.mem x X → ∃! y : M0.V, M0.mem (kpairV M0 x y) f := by
  let ambient := powersetV M0 (prodV M0 X Y)
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (&0)
      (Semiformula.existsUnique
        (∃¹
          ((Rew.subst ![#0, #2, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
            Semiformula.rel Language.Set.Rel.mem ![#0, #3])))
  obtain ⟨F, hF⟩ := sepV M0 ambient φ (fun _ => X)
  refine ⟨F, fun f => ?_⟩
  rw [hF f, mem_powersetV]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_ballMem]
  refine forall₂_congr fun x _ => ?_
  rw [evalM_existsUnique]
  refine existsUnique_congr fun y => ?_
  rw [evalM_exs]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    change evalM M0.mem (p :> y :> x :> f :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1]) at hp1
    rw [evalM_subst, evalM_emb] at hp1
    have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
      funext i; fin_cases i <;> rfl)
    subst hpeq
    exact hp2
  · intro hxy
    refine ⟨kpairV M0 x y, ?_, hxy⟩
    change evalM M0.mem (kpairV M0 x y :> y :> x :> f :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, #2, #1])
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
    funext i; fin_cases i <;> rfl

noncomputable def funsV (X Y : M0.V) : M0.V := (exists_funsV M0 X Y).choose

lemma mem_funsV {f X Y : M0.V} :
    M0.mem f (funsV M0 X Y) ↔
      (∀ p : M0.V, M0.mem p f → M0.mem p (prodV M0 X Y)) ∧
      ∀ x : M0.V, M0.mem x X → ∃! y : M0.V, M0.mem (kpairV M0 x y) f :=
  (exists_funsV M0 X Y).choose_spec f

lemma exists_zfcAppV (f x : M0.V) :
    ∃ v : M0.V, ∀ z : M0.V, M0.mem z v ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f := by
  let ambient := sUnionV M0 (relRangeV M0 f)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋏
        (∃¹ ((Rew.subst ![#0, &1, #1] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
            Semiformula.rel Language.Set.Rel.mem ![#0, &0])))
  let ε : ℕ → M0.V := fun k => if k = 0 then f else x
  obtain ⟨v, hv⟩ := sepV M0 ambient φ ε
  refine ⟨v, fun z => ?_⟩
  rw [hv z]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_exs]
  refine exists_congr fun y => ?_
  rw [evalM_and]
  refine and_congr Iff.rfl ?_
  rw [evalM_exs]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    change evalM M0.mem (p :> y :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, #1]) at hp1
    rw [evalM_subst, evalM_emb] at hp1
    have hpeq : p = kpairV M0 x y := (ev_kpair M0 p x y).mp (by
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mp hp1
      funext i; fin_cases i <;> rfl)
    subst hpeq
    exact hp2
  · intro hxy
    refine ⟨kpairV M0 x y, ?_, hxy⟩
    change evalM M0.mem (kpairV M0 x y :> y :> z :> ![]) ε
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, #1])
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).mpr ((ev_kpair M0 _ x y).mpr rfl)
    funext i; fin_cases i <;> rfl

noncomputable def zfcAppV (f x : M0.V) : M0.V := (exists_zfcAppV M0 f x).choose

lemma mem_zfcAppV {z f x : M0.V} :
    M0.mem z (zfcAppV M0 f x) ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f :=
  (exists_zfcAppV M0 f x).choose_spec z

lemma zfcAppV_of_unique {f x y : M0.V} (huniq : ∀ y' : M0.V, M0.mem (kpairV M0 x y') f ↔ y' = y) :
    zfcAppV M0 f x = y := by
  apply extV M0
  intro z
  rw [mem_zfcAppV]
  constructor
  · rintro ⟨_, y', hzy', hp⟩
    rw [(huniq y').mp hp] at hzy'
    exact hzy'
  · intro hzy
    have hmem : M0.mem (kpairV M0 x y) f := (huniq y).mpr rfl
    refine ⟨?_, y, hzy, hmem⟩
    rw [mem_sUnionV]
    exact ⟨y, (mem_relRangeV M0).mpr ⟨x, hmem⟩, hzy⟩

lemma zfcAppV_of_mem_funs {X Y f x y : M0.V}
    (hf : M0.mem f (funsV M0 X Y)) (hx : M0.mem x X) (hp : M0.mem (kpairV M0 x y) f) :
    zfcAppV M0 f x = y := by
  obtain ⟨_, huniq⟩ := (mem_funsV M0).mp hf
  obtain ⟨y0, hy0, hyeq⟩ := huniq x hx
  have hy : y = y0 := hyeq y hp
  subst hy
  exact zfcAppV_of_unique M0 fun y' => ⟨fun h => hyeq y' h, fun h => h ▸ hy0⟩

lemma zfcAppV_mem_codomain {X Y f x : M0.V}
    (hf : M0.mem f (funsV M0 X Y)) (hx : M0.mem x X) :
    M0.mem (zfcAppV M0 f x) Y := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hf
  obtain ⟨y, hy, _⟩ := huniq x hx
  rw [zfcAppV_of_mem_funs M0 hf hx hy]
  exact ((kpairV_mem_prodV M0).mp (hsub _ hy)).2

lemma funsV_ext {X Y f1 f2 : M0.V}
    (hf1 : M0.mem f1 (funsV M0 X Y)) (hf2 : M0.mem f2 (funsV M0 X Y))
    (heq : ∀ x : M0.V, M0.mem x X → zfcAppV M0 f1 x = zfcAppV M0 f2 x) : f1 = f2 := by
  obtain ⟨hsub1, huniq1⟩ := (mem_funsV M0).mp hf1
  obtain ⟨hsub2, huniq2⟩ := (mem_funsV M0).mp hf2
  apply extV M0
  intro p
  constructor
  · intro hp1
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodV M0).mp (hsub1 p hp1)
    have ha1 := zfcAppV_of_mem_funs M0 hf1 hx hp1
    obtain ⟨y2, hy2, _⟩ := huniq2 x hx
    have ha2 := zfcAppV_of_mem_funs M0 hf2 hx hy2
    have hy : y = y2 := by rw [← ha1, heq x hx, ha2]
    rwa [hy]
  · intro hp2
    obtain ⟨x, hx, y, _, rfl⟩ := (mem_prodV M0).mp (hsub2 p hp2)
    have ha2 := zfcAppV_of_mem_funs M0 hf2 hx hp2
    obtain ⟨y1, hy1, _⟩ := huniq1 x hx
    have ha1 := zfcAppV_of_mem_funs M0 hf1 hx hy1
    have hy : y = y1 := by rw [← ha2, ← heq x hx, ha1]
    rwa [hy]

/- Encoded integers, finite lists, configurations, and tapes inside `M0` -/

noncomputable def intSetV : M0.V := prodV M0 (vnNatV M0 2) (vnOmegaV M0)

noncomputable def encodeIntV : ℤ → M0.V
  | Int.ofNat k => kpairV M0 (vnNatV M0 0) (vnNatV M0 k)
  | Int.negSucc k => kpairV M0 (vnNatV M0 1) (vnNatV M0 k)

lemma encodeIntV_mem (z : ℤ) : M0.mem (encodeIntV M0 z) (intSetV M0) := by
  unfold intSetV
  cases z with
  | ofNat k =>
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), vnNatV_mem_vnOmegaV M0 k⟩
  | negSucc k =>
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), vnNatV_mem_vnOmegaV M0 k⟩

noncomputable def listToV : List M0.V → M0.V
  | [] => emptyV M0
  | x :: xs => insertV M0 x (listToV xs)

lemma mem_listToV {z : M0.V} {xs : List M0.V} :
    M0.mem z (listToV M0 xs) ↔ z ∈ xs := by
  induction xs with
  | nil => simp [listToV, not_mem_emptyV]
  | cons x xs ih => simp [listToV, mem_insertV, ih]

noncomputable def cfgSetV (N : ℕ) : M0.V :=
  prodV M0 (vnNatV M0 N) (prodV M0 (intSetV M0) (funsV M0 (intSetV M0) (vnNatV M0 2)))

lemma exists_emptyTapeV :
    ∃ g : M0.V, ∀ p : M0.V, M0.mem p g ↔ ∃ u : M0.V, M0.mem u (intSetV M0) ∧ p = kpairV M0 u (vnNatV M0 0) := by
  let ambient := prodV M0 (intSetV M0) (vnNatV M0 2)
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Rew.subst ![#1, #0, &0] ▹ Rewriting.emb SetTheory.kpair.dfn)
  obtain ⟨g, hg⟩ := sepV M0 ambient φ (fun _ => vnNatV M0 0)
  refine ⟨g, fun p => ?_⟩
  rw [hg p]
  have hφ : evalM M0.mem ![p] (fun _ => vnNatV M0 0) φ ↔ ∃ u : M0.V, p = kpairV M0 u (vnNatV M0 0) := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun u => ?_
    change evalM M0.mem (u :> p :> ![]) _
      ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, #0, &0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p u (vnNatV M0 0))
    funext i; fin_cases i <;> rfl
  rw [hφ]
  constructor
  · rintro ⟨hp, u, rfl⟩
    exact ⟨u, ((kpairV_mem_prodV M0).mp hp).1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(kpairV_mem_prodV M0).mpr ⟨hu, vnNatV_lt_mem M0 (by decide : 0 < 2)⟩, u, rfl⟩

noncomputable def emptyTapeV : M0.V := (exists_emptyTapeV M0).choose

lemma mem_emptyTapeV {p : M0.V} :
    M0.mem p (emptyTapeV M0) ↔ ∃ u : M0.V, M0.mem u (intSetV M0) ∧ p = kpairV M0 u (vnNatV M0 0) :=
  (exists_emptyTapeV M0).choose_spec p

lemma emptyTapeV_mem_funs : M0.mem (emptyTapeV M0) (funsV M0 (intSetV M0) (vnNatV M0 2)) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := (mem_emptyTapeV M0).mp hp
    exact (kpairV_mem_prodV M0).mpr ⟨hu, vnNatV_lt_mem M0 (by decide : 0 < 2)⟩
  · intro u hu
    refine ⟨vnNatV M0 0, (mem_emptyTapeV M0).mpr ⟨u, hu, rfl⟩, fun y hy => ?_⟩
    obtain ⟨u', _, heq⟩ := (mem_emptyTapeV M0).mp hy
    exact (kpairV_inj M0 heq).2

lemma emptyTapeV_app {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    zfcAppV M0 (emptyTapeV M0) u = vnNatV M0 0 :=
  zfcAppV_of_mem_funs M0 (emptyTapeV_mem_funs M0) hu ((mem_emptyTapeV M0).mpr ⟨u, hu, rfl⟩)

lemma exists_updateTapeV (g pos val : M0.V) :
    ∃ g' : M0.V, ∀ p : M0.V, M0.mem p g' ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) := by
  let ambient := prodV M0 (intSetV M0) (vnNatV M0 2)
  let φ : SetTheorySemiproposition 1 :=
    (Rew.subst ![#0, &1, &2] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋎
      (Semiformula.rel Language.Set.Rel.mem ![#0, &0] ⋏
        (∀¹ (∼(Rew.subst ![#1, &1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn))))
  let ε : ℕ → M0.V := fun k => if k = 0 then g else if k = 1 then pos else val
  obtain ⟨g', hg'⟩ := sepV M0 ambient φ ε
  refine ⟨g', fun p => ?_⟩
  rw [hg' p]
  refine and_congr Iff.rfl ?_
  dsimp only [φ]
  rw [evalM_or, evalM_and, evalM_all]
  refine or_congr ?_ (and_congr Iff.rfl (forall_congr' fun v => ?_))
  · change evalM M0.mem ![p] ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#0, &1, &2]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos val)
    funext i; fin_cases i <;> rfl
  · rw [evalM_not]
    refine not_congr ?_
    change evalM M0.mem (v :> p :> ![]) ε ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, &1, #0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p pos v)
    funext i; fin_cases i <;> rfl

noncomputable def updateTapeV (g pos val : M0.V) : M0.V := (exists_updateTapeV M0 g pos val).choose

lemma mem_updateTapeV {p g pos val : M0.V} :
    M0.mem p (updateTapeV M0 g pos val) ↔
      M0.mem p (prodV M0 (intSetV M0) (vnNatV M0 2)) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) :=
  (exists_updateTapeV M0 g pos val).choose_spec p

lemma updateTapeV_mem_funs {g pos val : M0.V}
    (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (hpos : M0.mem pos (intSetV M0)) (hval : M0.mem val (vnNatV M0 2)) :
    M0.mem (updateTapeV M0 g pos val) (funsV M0 (intSetV M0) (vnNatV M0 2)) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  rw [mem_funsV]
  refine ⟨fun p hp => ((mem_updateTapeV M0).mp hp).1, fun u hu => ?_⟩
  by_cases hup : u = pos
  · subst hup
    refine ⟨val, (mem_updateTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩, ?_⟩
    intro y hy
    rcases ((mem_updateTapeV M0).mp hy).2 with heq | ⟨_, hne⟩
    · exact (kpairV_inj M0 heq).2
    · exact (hne y rfl).elim
  · obtain ⟨y0, hy0, hyeq⟩ := huniq u hu
    refine ⟨y0, ?_, ?_⟩
    · exact (mem_updateTapeV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩
    · intro y hy
      rcases ((mem_updateTapeV M0).mp hy).2 with heq | ⟨hyg, _⟩
      · exact (hup (kpairV_inj M0 heq).1).elim
      · exact hyeq y hyg

lemma updateTapeV_app {g pos val u : M0.V}
    (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (hpos : M0.mem pos (intSetV M0)) (hval : M0.mem val (vnNatV M0 2))
    (hu : M0.mem u (intSetV M0)) :
    zfcAppV M0 (updateTapeV M0 g pos val) u =
      if u = pos then val else zfcAppV M0 g u := by
  have hf := updateTapeV_mem_funs M0 hg hpos hval
  by_cases hup : u = pos
  · subst hup
    rw [if_pos rfl]
    exact zfcAppV_of_mem_funs M0 hf hpos
      ((mem_updateTapeV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩)
  · rw [if_neg hup]
    obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
    obtain ⟨y0, hy0, _⟩ := huniq u hu
    have happ_g : zfcAppV M0 g u = y0 := zfcAppV_of_mem_funs M0 hg hu hy0
    rw [happ_g]
    exact zfcAppV_of_mem_funs M0 hf hu
      ((mem_updateTapeV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩)

/- ## Section 4: `EvalTermAt` Combinators and `Constant14` Evaluations in `M0` -/

def EvalTermAt {m : ℕ} (e : Fin m → M0.V) (Ψ : SetTheorySemisentence (m + 1)) (val : M0.V) : Prop :=
  ∀ y : M0.V, mEv M0 (y :> e) Ψ ↔ y = val

def DefinesConst (Ψ : SetTheorySemisentence 1) (c : M0.V) : Prop :=
  ∀ y : M0.V, mEv M0 ![y] Ψ ↔ y = c

lemma et_bvar_succ {m : ℕ} (e : Fin m → M0.V) (i : Fin m) :
    EvalTermAt M0 e (op(=).operator (#0 :> #(i.succ) :> ![])) (e i) := by
  intro y
  change y = (y :> e) i.succ ↔ y = e i
  rfl

lemma et_bvar1 {m : ℕ} (a : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> e) (op(=).operator (#0 :> #1 :> ![])) a :=
  et_bvar_succ M0 (a :> e) 0

lemma et_bvar2 {m : ℕ} (a b : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> e) (op(=).operator (#0 :> #2 :> ![])) b :=
  et_bvar_succ M0 (a :> b :> e) 1

lemma et_bvar3 {m : ℕ} (a b c : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> e) (op(=).operator (#0 :> #3 :> ![])) c :=
  et_bvar_succ M0 (a :> b :> c :> e) 2

lemma et_bvar4 {m : ℕ} (a b c d : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> e) (op(=).operator (#0 :> #4 :> ![])) d :=
  et_bvar_succ M0 (a :> b :> c :> d :> e) 3

lemma et_bvar5 {m : ℕ} (a b c d f : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> f :> e) (op(=).operator (#0 :> #5 :> ![])) f :=
  et_bvar_succ M0 (a :> b :> c :> d :> f :> e) 4

lemma et_bvar6 {m : ℕ} (a b c d f g : M0.V) (e : Fin m → M0.V) :
    EvalTermAt M0 (a :> b :> c :> d :> f :> g :> e) (op(=).operator (#0 :> #6 :> ![])) g :=
  et_bvar_succ M0 (a :> b :> c :> d :> f :> g :> e) 5

lemma ev_nestFunc0_raw {m : ℕ} (φ : SetTheorySemisentence 1) (y : M0.V) (e : Fin m → M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![]) ↔ mEv M0 ![y] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_imp, mEv_top, mEv_subst]
  simp only [true_imp_iff]
  refine mEv_congr M0 φ ?_
  funext i; fin_cases i; rfl

lemma et_const0 {m : ℕ} {Ψ : SetTheorySemisentence 1} {c : M0.V}
    (hΨ : DefinesConst M0 Ψ c) (e : Fin m → M0.V) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc Ψ ![]) c := by
  intro y
  rw [ev_nestFunc0_raw]
  exact hΨ y

lemma ev_nestFunc1_raw {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (y : M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀]) ↔ mEv M0 ![y, v₀] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₀ : M0.V, d₀ = v₀ → mEv M0 ![y, d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [mEv_imp, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin 1).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · rfl
    · rfl
  have he1 : (fun k : Fin 2 =>
      tvRaw (d₀ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 1) :> fun i : Fin 1 => #(i.addCast m.succ)) k)) =
      ![y, d₀] := by
    funext k; fin_cases k <;> rfl
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

lemma et_comp1 {m : ℕ} {φ : SetTheorySemisentence 2} {G : M0.V → M0.V}
    (hφ : ∀ y x₀ : M0.V, mEv M0 ![y, x₀] φ ↔ y = G x₀)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc φ ![Ψ₀]) (G v₀) := by
  intro y
  rw [ev_nestFunc1_raw M0 φ h₀ y, hφ y v₀]

lemma ev_nestFunc2_raw {m : ℕ} (φ : SetTheorySemisentence 3)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) (y : M0.V) :
    mEv M0 (y :> e) (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) ↔ mEv M0 ![y, v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulaeFunc, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₁ d₀ : M0.V, (d₀ = v₀ ∧ d₁ = v₁) → mEv M0 ![y, d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [mEv_all]
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [mEv_imp, mEv_and, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst, mEv_subst]
  have he_psi0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases rfl (fun j => rfl) k
  have he_psi1 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((1 : Fin 2).addCast m.succ) :> fun j : Fin m => #(j.succ.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => rfl) k
    simp [h1, tvRaw]
  have he_phi : (fun k : Fin 3 =>
      tvRaw (d₀ :> d₁ :> y :> e) Empty.elim
        ((#((0 : Fin (m + 1)).addNat 2) :> fun i : Fin 2 => #(i.addCast m.succ)) k)) =
      ![y, d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m.succ) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · rfl
    · rfl
    · change tvRaw (d₀ :> d₁ :> y :> e) Empty.elim (#((1 : Fin 2).addCast m.succ)) = d₁
      simp [h1, tvRaw]
  rw [he_psi0, he_psi1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

lemma et_comp2 {m : ℕ} {φ : SetTheorySemisentence 3} {G : M0.V → M0.V → M0.V}
    (hφ : ∀ y x₀ x₁ : M0.V, mEv M0 ![y, x₀, x₁] φ ↔ y = G x₀ x₁)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) :
    EvalTermAt M0 e (Semiformula.nestFormulaeFunc φ ![Ψ₀, Ψ₁]) (G v₀ v₁) := by
  intro y
  rw [ev_nestFunc2_raw M0 φ h₀ h₁ y, hφ y v₀ v₁]

lemma ev_nest1 {m : ℕ} (φ : SetTheorySemisentence 1)
    {e : Fin m → M0.V} {Ψ₀ : SetTheorySemisentence (m + 1)} {v₀ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) :
    mEv M0 e (Semiformula.nestFormulae φ ![Ψ₀]) ↔ mEv M0 ![v₀] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₀ : M0.V, d₀ = v₀ → mEv M0 ![d₀] φ).trans
    ⟨fun h => h v₀ rfl, fun h d₀ hd => hd ▸ h⟩
  refine forall_congr' fun d₀ => ?_
  rw [mEv_imp, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> e) Empty.elim
        ((#((0 : Fin 1).addCast m) :> fun j : Fin m => #(j.addNat 1)) k)) =
      (d₀ :> e) := by
    funext k
    refine Fin.cases rfl (fun j => rfl) k
  have he1 : (fun k : Fin 1 =>
      tvRaw (d₀ :> e) Empty.elim (#(k.addCast m))) = ![d₀] := by
    funext k; fin_cases k; rfl
  rw [he0, he1]
  exact imp_congr (h₀ d₀) Iff.rfl

lemma ev_nest2 {m : ℕ} (φ : SetTheorySemisentence 2)
    {e : Fin m → M0.V} {Ψ₀ Ψ₁ : SetTheorySemisentence (m + 1)} {v₀ v₁ : M0.V}
    (h₀ : EvalTermAt M0 e Ψ₀ v₀) (h₁ : EvalTermAt M0 e Ψ₁ v₁) :
    mEv M0 e (Semiformula.nestFormulae φ ![Ψ₀, Ψ₁]) ↔ mEv M0 ![v₀, v₁] φ := by
  dsimp only [Semiformula.nestFormulae, FFL.FirstOrder.allItr, Matrix.conj]
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ d₁ d₀ : M0.V, (d₀ = v₀ ∧ d₁ = v₁) → mEv M0 ![d₀, d₁] φ).trans
    ⟨fun h => h v₁ v₀ ⟨rfl, rfl⟩, fun h d₁ d₀ ⟨hd0, hd1⟩ => by subst hd0 hd1; exact h⟩
  refine forall_congr' fun d₁ => ?_
  rw [mEv_all]
  refine forall_congr' fun d₀ => ?_
  dsimp only [Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  rw [mEv_imp, mEv_and, mEv_and, mEv_top, and_true, mEv_subst, mEv_subst, mEv_subst]
  have he0 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim
        ((#((0 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₀ :> e) := by
    funext k; refine Fin.cases rfl (fun j => rfl) k
  have he1 : (fun k : Fin (m + 1) =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim
        ((#((1 : Fin 2).addCast m) :> fun j : Fin m => #(j.addNat 2)) k)) =
      (d₁ :> e) := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    refine Fin.cases ?_ (fun j => rfl) k
    simp [h1, tvRaw]
  have he_phi : (fun k : Fin 2 =>
      tvRaw (d₀ :> d₁ :> e) Empty.elim (#(k.addCast m))) = ![d₀, d₁] := by
    have h1 : ((1 : Fin 2).addCast m) = Fin.succ 0 := Fin.ext (by simp [Fin.addCast])
    funext k
    fin_cases k
    · rfl
    · change tvRaw (d₀ :> d₁ :> e) Empty.elim (#((1 : Fin 2).addCast m)) = d₁
      simp [h1, tvRaw]
  rw [he0, he1, he_phi]
  exact imp_congr (and_congr (h₀ d₀) (h₁ d₁)) Iff.rfl

lemma ev_faf_eq {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ = v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    exact (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
  · intro heq d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    exact heq

lemma ev_faf_ne {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼op(=).operator (#1 :> #0 :> ![])))) ↔ v₁ ≠ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    have hv2 := (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rwa [mEv_not, mEv_eq] at hv2
  · intro hne d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [mEv_not, mEv_eq]
    exact hne

lemma ev_faf_mem {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      M0.mem v₁ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    exact (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
  · intro hmem d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    exact hmem

lemma ev_faf_notMem {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {T₂ : SetTheorySemisentence (m + 2)}
    {v₁ v₂ : M0.V} (h₁ : EvalTermAt M0 e T₁ v₁) (h₂ : EvalTermAt M0 (v₁ :> e) T₂ v₂) :
    mEv M0 e (∀¹ (T₁ 🡒 ∀¹ (T₂ 🡒 ∼Semiformula.Operator.Mem.mem.operator (#1 :> #0 :> ![])))) ↔
      ¬ M0.mem v₁ v₂ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_all] at hv1
    have hv2 := (mEv_imp M0 _ _ _).mp (hv1 v₂) ((h₂ v₂).mpr rfl)
    rwa [mEv_not, mEv_mem] at hv2
  · intro hnm d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_all]
    intro d₂
    rw [mEv_imp]
    intro hd2
    have rfl2 : d₂ = v₂ := (h₂ d₂).mp hd2
    subst rfl2
    rw [mEv_not, mEv_mem]
    exact hnm

lemma ev_faf_ball {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : M0.V}
    (h₁ : EvalTermAt M0 e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    mEv M0 e (∀¹ (T₁ 🡒 Semiformula.ballMem (#0) φ)) ↔
      ∀ x : M0.V, M0.mem x v₁ → mEv M0 (x :> v₁ :> e) φ := by
  rw [mEv_all]
  constructor
  · intro h x hx
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_ballMem] at hv1
    exact hv1 x hx
  · intro h d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_ballMem]
    exact h

lemma ev_faf_bexs {m : ℕ} {e : Fin m → M0.V}
    {T₁ : SetTheorySemisentence (m + 1)} {v₁ : M0.V}
    (h₁ : EvalTermAt M0 e T₁ v₁) (φ : SetTheorySemisentence (m + 2)) :
    mEv M0 e (∀¹ (T₁ 🡒 Semiformula.bexsMem (#0) φ)) ↔
      ∃ x : M0.V, M0.mem x v₁ ∧ mEv M0 (x :> v₁ :> e) φ := by
  rw [mEv_all]
  constructor
  · intro h
    have hv1 := (mEv_imp M0 _ _ _).mp (h v₁) ((h₁ v₁).mpr rfl)
    rw [mEv_bexsMem] at hv1
    exact hv1
  · intro h d₁
    rw [mEv_imp]
    intro hd1
    have rfl1 : d₁ = v₁ := (h₁ d₁).mp hd1
    subst rfl1
    rw [mEv_bexsMem]
    exact h

lemma dc_isω : DefinesConst M0 SetTheory.isω (vnOmegaV M0) := by
  intro w
  unfold SetTheory.isω
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ x : M0.V, M0.mem x w ↔
      ∀ I : M0.V, (M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I) →
        M0.mem x I).trans ?_
  · refine forall_congr' fun x => ?_
    rw [mEv_iff, mEv_mem, mEv_all]
    refine iff_congr Iff.rfl (forall_congr' fun I => ?_)
    rw [mEv_imp, mEv_mem]
    exact imp_congr ((mEv_subst1 M0 _ _ _).trans (ev_IsInductive M0 I)) Iff.rfl
  · constructor
    · intro h
      apply extV M0
      intro x
      rw [h x, mem_vnOmegaV_iff]
    · rintro rfl x
      rw [mem_vnOmegaV_iff]

lemma ev_range (r R : M0.V) :
    mEv M0 ![r, R] SetTheory.range.dfn ↔ r = relRangeV M0 R := by
  unfold SetTheory.range.dfn
  change mEv M0 ![r, R] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ y : M0.V, M0.mem y r ↔ ∃ x : M0.V, M0.mem (kpairV M0 x y) R).trans ?_
  · refine forall_congr' fun y => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 y _) (et_bvar3 M0 _ y r _)) ?_
    rw [mEv_exs]
    refine exists_congr fun x => ?_
    exact ev_faf_mem M0
      (et_comp2 M0 (ev_kpair M0) (et_bvar1 M0 x _) (et_bvar2 M0 x y _))
      (et_bvar5 M0 _ x y r R _)
  · constructor
    · intro h
      apply extV M0
      intro y
      rw [h y, mem_relRangeV]
    · rintro rfl y
      rw [mem_relRangeV]

lemma ev_function (F Y X : M0.V) :
    mEv M0 ![F, Y, X] SetTheory.function.dfn ↔ F = funsV M0 X Y := by
  unfold SetTheory.function.dfn
  change mEv M0 ![F, Y, X] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ f : M0.V, M0.mem f F ↔ M0.mem f (funsV M0 X Y)).trans ?_
  · refine forall_congr' fun f => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 f _) (et_bvar3 M0 _ f F _)) ?_
    rw [mEv_and, mem_funsV]
    refine and_congr ?_ ?_
    · rw [ev_nest2 M0 SetTheory.isSubsetOf (et_bvar1 M0 f _)
        (et_comp2 M0 (ev_prod M0) (et_bvar4 M0 f F Y X _) (et_bvar3 M0 f F Y _)), ev_isSubsetOf]
    · rw [ev_faf_ball M0 (et_bvar4 M0 f F Y X _)]
      refine forall₂_congr fun x _ => ?_
      rw [mEv_existsUnique]
      refine existsUnique_congr fun y => ?_
      exact ev_faf_mem M0
        (et_comp2 M0 (ev_kpair M0) (et_bvar2 M0 y x _) (et_bvar1 M0 y _))
        (et_bvar5 M0 _ y x _ f _)
  · constructor
    · intro h; exact extV M0 h
    · rintro rfl f; rfl

lemma ev_value (v f x : M0.V) :
    mEv M0 ![v, f, x] SetTheory.value.dfn ↔ v = zfcAppV M0 f x := by
  unfold SetTheory.value.dfn
  change mEv M0 ![v, f, x] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ z : M0.V, M0.mem z v ↔
      M0.mem z (sUnionV M0 (relRangeV M0 f)) ∧ ∃ y : M0.V, M0.mem z y ∧ M0.mem (kpairV M0 x y) f).trans ?_
  · refine forall_congr' fun z => ?_
    rw [mEv_iff]
    refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 z _) (et_bvar3 M0 _ z v _)) ?_
    rw [mEv_and]
    refine and_congr ?_ ?_
    · exact ev_faf_mem M0 (et_bvar1 M0 z _)
        (et_comp1 M0 (ev_sUnion M0) (et_comp1 M0 (ev_range M0) (et_bvar4 M0 _ z v f _)))
    · rw [mEv_exs]
      refine exists_congr fun y => ?_
      rw [mEv_and]
      refine and_congr
        (ev_faf_mem M0 (et_bvar2 M0 y z _) (et_bvar2 M0 _ y _))
        (ev_faf_mem M0 (et_comp2 M0 (ev_kpair M0) (et_bvar5 M0 y z v f x _) (et_bvar1 M0 y _))
          (et_bvar5 M0 _ y z v f _))
  · constructor
    · intro h
      apply extV M0
      intro z
      rw [h z, mem_zfcAppV]
    · rintro rfl z
      rw [mem_zfcAppV]

/- `Constant14` evaluations -/

lemma dc_zero : DefinesConst M0 Constant14.zero (emptyV M0) := by
  intro z
  unfold Constant14.zero
  exact (mEv_subst1 M0 _ _ _).trans (ev_isEmpty M0 z)

lemma dc_numeral (k : ℕ) : DefinesConst M0 (Constant14.numeral k) (vnNatV M0 k) := by
  induction k with
  | zero => exact dc_zero M0
  | succ k ih =>
    intro y
    unfold Constant14.numeral vnNatV
    exact et_comp1 M0 (ev_succ M0) ih y

lemma dc_setPair {Ψ₁ Ψ₂ : SetTheorySemisentence 1} {v₁ v₂ : M0.V}
    (h₁ : DefinesConst M0 Ψ₁ v₁) (h₂ : DefinesConst M0 Ψ₂ v₂) :
    DefinesConst M0 (Constant14.setPair Ψ₁ Ψ₂) (kpairV M0 v₁ v₂) := by
  intro y
  unfold Constant14.setPair
  have h := et_comp2 M0 (ev_kpair M0) (h₁ ·) (h₂ ·) y
  rwa [mEv_e1] at h

lemma dc_setTriple {Ψ₁ Ψ₂ Ψ₃ : SetTheorySemisentence 1} {v₁ v₂ v₃ : M0.V}
    (h₁ : DefinesConst M0 Ψ₁ v₁) (h₂ : DefinesConst M0 Ψ₂ v₂) (h₃ : DefinesConst M0 Ψ₃ v₃) :
    DefinesConst M0 (Constant14.setTriple Ψ₁ Ψ₂ Ψ₃) (kpairV M0 v₁ (kpairV M0 v₂ v₃)) :=
  dc_setPair M0 h₁ (dc_setPair M0 h₂ h₃)

lemma dc_finiteSet_map {α : Type*} (l : List α)
    (fForm : α → SetTheorySemisentence 1) (fVal : α → M0.V)
    (hf : ∀ a, DefinesConst M0 (fForm a) (fVal a)) :
    DefinesConst M0 (Constant14.finiteSet (l.map fForm)) (listToV M0 (l.map fVal)) := by
  induction l with
  | nil => exact dc_zero M0
  | cons a as ih =>
    intro y
    simp only [List.map_cons, Constant14.finiteSet, listToV]
    have h := et_comp2 M0 (ev_insert M0) (hf a ·) (ih ·) y
    rwa [mEv_e1] at h

lemma dc_integers : DefinesConst M0 Constant14.integers (intSetV M0) := by
  intro y
  unfold Constant14.integers intSetV
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_isω M0) _))

lemma dc_integerZero : DefinesConst M0 Constant14.integerZero (encodeIntV M0 0) := by
  intro y
  unfold Constant14.integerZero
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _) (et_const0 M0 (dc_numeral M0 0) _))

lemma ev_integerSucc_of_mem {w : M0.V} (hw : M0.mem w (intSetV M0)) (w' : M0.V) :
    mEv M0 ![w', w] Constant14.integerSucc.dfn ↔
      ((pi1V M0 w = vnNatV M0 0 ∧
          w' = kpairV M0 (vnNatV M0 0) (insertV M0 (pi2V M0 w) (pi2V M0 w))) ∨
        (pi1V M0 w = vnNatV M0 1 ∧
          ((pi2V M0 w = vnNatV M0 0 ∧ w' = encodeIntV M0 0) ∨
            ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ pi2V M0 w = insertV M0 m m ∧
              w' = kpairV M0 (vnNatV M0 1) m))) := by
  unfold Constant14.integerSucc.dfn
  rw [mEv_or, mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 w' w _) (et_const0 M0 (dc_integers M0) _),
      ev_faf_notMem M0 (et_bvar2 M0 w' w _) (et_const0 M0 (dc_integers M0) _)]
  simp only [hw, not_true_eq_false, false_and, or_false, true_and]
  rw [mEv_or, mEv_and, mEv_and, mEv_or, mEv_and]
  refine or_congr
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 0) _))
      (ev_faf_eq M0 (et_bvar1 M0 w' _)
        (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _)
          (et_comp1 M0 (ev_succ M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 _ w' w _))))))
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 1) _))
      (or_congr
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 w' w _)) (et_const0 M0 (dc_numeral M0 0) _))
          (ev_faf_eq M0 (et_bvar1 M0 w' _) (et_const0 M0 (dc_integerZero M0) _)))
        ?_))
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_isω M0) _)]
  refine exists_congr fun m => and_congr_right fun _ => ?_
  rw [mEv_and]
  exact and_congr
    (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 m (vnOmegaV M0) w' w _))
      (et_comp1 M0 (ev_succ M0) (et_bvar2 M0 _ m _)))
    (ev_faf_eq M0 (et_bvar3 M0 m (vnOmegaV M0) w' _)
      (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 1) _) (et_bvar2 M0 _ m _)))

lemma ev_integerSucc_encode (z : ℤ) (w' : M0.V) :
    mEv M0 ![w', encodeIntV M0 z] Constant14.integerSucc.dfn ↔ w' = encodeIntV M0 (z + 1) := by
  rw [ev_integerSucc_of_mem M0 (encodeIntV_mem M0 z)]
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  have h10 : vnNatV M0 1 ≠ vnNatV M0 0 := h01.symm
  cases z with
  | ofNat k =>
    simp only [encodeIntV, pi1V_kpairV, pi2V_kpairV, h01, false_and, or_false, true_and]
    rfl
  | negSucc k =>
    simp only [encodeIntV, pi1V_kpairV, pi2V_kpairV, h10, false_and, false_or, true_and]
    cases k with
    | zero =>
      have hno : ¬ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧
          vnNatV M0 0 = insertV M0 m m ∧ w' = kpairV M0 (vnNatV M0 1) m := by
        rintro ⟨m, _, hm, _⟩
        have : M0.mem m (vnNatV M0 0) := hm ▸ (mem_insertV M0).mpr (Or.inl rfl)
        exact not_mem_emptyV M0 m this
      simp only [true_and, hno, or_false]
      rfl
    | succ k =>
      have hne0 : vnNatV M0 (k + 1) ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by omega)
      simp only [hne0, false_and, false_or]
      constructor
      · rintro ⟨m, _, hsucc, rfl⟩
        have hm : vnNatV M0 k = m := succV_inj M0 hsucc
        subst hm
        rfl
      · rintro rfl
        exact ⟨vnNatV M0 k, vnNatV_mem_vnOmegaV M0 k, rfl, rfl⟩

lemma dc_configSet (N : ℕ) : DefinesConst M0 (Constant14.configSet N) (cfgSetV M0 N) := by
  intro y
  unfold Constant14.configSet cfgSetV
  exact ev_faf_eq M0 (et_bvar1 M0 y _)
    (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_numeral M0 N) _)
      (et_comp2 M0 (ev_prod M0) (et_const0 M0 (dc_integers M0) _)
        (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _))))

def entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) : SetTheorySemisentence 1 :=
  Constant14.transitionEntry t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

noncomputable def entryVal (t : ℕ × ℕ × ℕ × ℕ × ℕ) : M0.V :=
  kpairV M0 (kpairV M0 (vnNatV M0 t.1) (vnNatV M0 t.2.1))
    (kpairV M0 (vnNatV M0 t.2.2.1) (kpairV M0 (vnNatV M0 t.2.2.2.1) (vnNatV M0 t.2.2.2.2)))

lemma dc_entryForm (t : ℕ × ℕ × ℕ × ℕ × ℕ) :
    DefinesConst M0 (entryForm t) (entryVal M0 t) := by
  unfold entryForm Constant14.transitionEntry entryVal
  exact dc_setPair M0 (dc_setPair M0 (dc_numeral M0 _) (dc_numeral M0 _))
    (dc_setTriple M0 (dc_numeral M0 _) (dc_numeral M0 _) (dc_numeral M0 _))

def transTuples {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.ofFn fun q : Fin n =>
    List.ofFn fun sym : Fin 2 =>
      let o := Constant14.transitionCode M q sym
      (q.val, sym.val, o.1, o.2.1, o.2.2)).flatten ++
  List.ofFn fun sym : Fin 2 =>
    (n, sym.val, n, sym.val, Constant14.directionCode none)

noncomputable def instrTableV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : M0.V :=
  listToV M0 ((transTuples M).map (entryVal M0))

lemma dc_instructionTable {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 (Constant14.instructionTable M) (instrTableV M0 M) := by
  unfold Constant14.instructionTable instrTableV
  have hmap : (transTuples M).map entryForm = Constant14.transitionEntries M := by
    simp [transTuples, Constant14.transitionEntries, entryForm, List.map_flatten,
      List.map_ofFn, Function.comp_def]
  rw [← hmap]
  exact dc_finiteSet_map M0 (transTuples M) entryForm (entryVal M0) (dc_entryForm M0)

def transLookup {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (qCode symCode : ℕ) :
    ℕ × ℕ × ℕ :=
  if hq : qCode < n then
    if hs : symCode < 2 then
      Constant14.transitionCode M ⟨qCode, hq⟩ ⟨symCode, hs⟩
    else (n, 0, 1)
  else (n, symCode, 1)

lemma transitionCode_bounds {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (q : Fin n) (sym : Fin 2) :
    let o := Constant14.transitionCode M q sym
    o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
  dsimp only [Constant14.transitionCode]
  cases M q sym with
  | none =>
    dsimp only [Constant14.directionCode]
    exact ⟨Nat.lt_succ_self n, sym.isLt, by decide⟩
  | some p =>
    rcases p with ⟨q', ⟨sym', d⟩⟩
    dsimp only
    refine ⟨?_, sym'.isLt, ?_⟩
    · cases q' with
      | none => exact Nat.lt_succ_self n
      | some qv => exact Nat.lt_succ_of_lt qv.isLt
    · cases d <;> decide

lemma instrTableV_app {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode symCode : ℕ) (hq : qCode < n + 1) (hs : symCode < 2) :
    zfcAppV M0 (instrTableV M0 M) (kpairV M0 (vnNatV M0 qCode) (vnNatV M0 symCode)) =
      let o := transLookup M qCode symCode
      kpairV M0 (vnNatV M0 o.1) (kpairV M0 (vnNatV M0 o.2.1) (vnNatV M0 o.2.2)) := by
  have hmem_iff : ∀ p : M0.V, M0.mem p (instrTableV M0 M) ↔
      (∃ (q : Fin n) (sym : Fin 2),
        let o := Constant14.transitionCode M q sym
        p = entryVal M0 (q.val, sym.val, o.1, o.2.1, o.2.2)) ∨
      (∃ sym : Fin 2, p = entryVal M0 (n, sym.val, n, sym.val, 1)) := by
    intro p
    unfold instrTableV
    rw [mem_listToV, List.mem_map]
    simp only [transTuples, List.mem_append, List.mem_flatten, List.mem_ofFn, Constant14.directionCode]
    constructor
    · rintro ⟨t, (⟨l, ⟨q, rfl⟩, ht⟩ | ⟨sym, rfl⟩), rfl⟩
      · obtain ⟨sym, rfl⟩ := List.mem_ofFn.mp ht
        exact Or.inl ⟨q, sym, rfl⟩
      · exact Or.inr ⟨sym, rfl⟩
    · rintro (⟨q, sym, rfl⟩ | ⟨sym, rfl⟩)
      · exact ⟨_, Or.inl ⟨_, ⟨q, rfl⟩, List.mem_ofFn.mpr ⟨sym, rfl⟩⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨sym, rfl⟩, rfl⟩
  let o := transLookup M qCode symCode
  apply zfcAppV_of_unique M0
  intro y
  rw [hmem_iff]
  constructor
  · rintro (⟨q, sym, heq⟩ | ⟨sym, heq⟩)
    · obtain ⟨h1, rfl⟩ := kpairV_inj M0 heq
      obtain ⟨hq1, hs1⟩ := kpairV_inj M0 h1
      have hqc : qCode = q.val := vnNatV_inj M0 hq1
      have hsc : symCode = sym.val := vnNatV_inj M0 hs1
      subst hqc hsc
      dsimp only [o, transLookup]
      rw [dif_pos q.isLt, dif_pos sym.isLt]
    · obtain ⟨h1, rfl⟩ := kpairV_inj M0 heq
      obtain ⟨hq1, hs1⟩ := kpairV_inj M0 h1
      have hqc : qCode = n := vnNatV_inj M0 hq1
      have hsc : symCode = sym.val := vnNatV_inj M0 hs1
      subst qCode symCode
      dsimp only [o, transLookup]
      rw [dif_neg (Nat.lt_irrefl n)]
  · rintro rfl
    by_cases hqn : qCode < n
    · left
      refine ⟨⟨qCode, hqn⟩, ⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]
      rw [dif_pos hqn, dif_pos hs]; rfl
    · have hqe : qCode = n := by omega
      subst qCode
      right
      refine ⟨⟨symCode, hs⟩, ?_⟩
      dsimp only [o, transLookup]
      rw [dif_neg (Nat.lt_irrefl n)]; rfl

lemma dc_emptyTape : DefinesConst M0 Constant14.emptyTape (emptyTapeV M0) := by
  intro f
  unfold Constant14.emptyTape
  rw [mEv_and]
  rw [ev_faf_mem M0 (et_bvar1 M0 f _)
        (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _)),
      ev_faf_ball M0 (et_const0 M0 (dc_integers M0) _)]
  refine (and_congr Iff.rfl (forall₂_congr fun i _ =>
      (?_ : _ ↔ zfcAppV M0 f i = vnNatV M0 0))).trans ?_
  · exact ev_faf_eq M0
      (et_comp2 M0 (ev_value M0) (et_bvar3 M0 i (intSetV M0) f _) (et_bvar1 M0 i _))
      (et_const0 M0 (dc_numeral M0 0) _)
  · constructor
    · rintro ⟨hf, hall⟩
      refine funsV_ext M0 hf (emptyTapeV_mem_funs M0) fun u hu => ?_
      rw [hall u hu, emptyTapeV_app M0 hu]
    · rintro rfl
      exact ⟨emptyTapeV_mem_funs M0, fun u hu => emptyTapeV_app M0 hu⟩

/- ## Section 5: `nextStepV`, Halting Trace Simulation, and `model_satisfies_halts` -/

lemma exists_nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    ∃ F : M0.V, ∀ e : M0.V, M0.mem e F ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) := by
  let ambient := prodV M0 (cfgSetV M0 (n + 1)) (cfgSetV M0 (n + 1))
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.bexsMem (&0)
      (Semiformula.bexsMem (&0)
        ((Rew.subst ![#2, #1, #0] ▹ Rewriting.emb SetTheory.kpair.dfn) ⋏
          (Rew.subst ![#0, #1] ▹
            Rewriting.emb (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)))))
  obtain ⟨F, hF⟩ := sepV M0 ambient φ (fun _ => cfgSetV M0 (n + 1))
  refine ⟨F, fun e => ?_⟩
  rw [hF e]
  have hφ : evalM M0.mem ![e] (fun _ => cfgSetV M0 (n + 1)) φ ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) := by
    dsimp only [φ]
    rw [evalM_bexsMem]
    refine exists_congr fun z => and_congr Iff.rfl ?_
    rw [evalM_bexsMem]
    refine exists_congr fun z' => and_congr Iff.rfl ?_
    rw [evalM_and]
    refine and_congr ?_ ?_
    · change evalM M0.mem (z' :> z :> e :> ![]) _
        ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#2, #1, #0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 e z z')
      funext i; fin_cases i <;> rfl
    · change evalM M0.mem (z' :> z :> e :> ![]) _
        ((Rewriting.emb (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))) ⇜ ![#0, #1]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine evalRaw_congr Eq M0.mem _ ?_ rfl
      funext i; fin_cases i <;> rfl
  rw [hφ]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rcases h with ⟨z, hz, z', hz', rfl, _⟩
  exact (kpairV_mem_prodV M0).mpr ⟨hz, hz'⟩

noncomputable def nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : M0.V :=
  (exists_nextStepV M0 M).choose

lemma mem_nextStepV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) {e : M0.V} :
    M0.mem e (nextStepV M0 M) ↔
      ∃ z : M0.V, M0.mem z (cfgSetV M0 (n + 1)) ∧
        ∃ z' : M0.V, M0.mem z' (cfgSetV M0 (n + 1)) ∧
          e = kpairV M0 z z' ∧
          mEv M0 ![z', z] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) :=
  (exists_nextStepV M0 M).choose_spec e

lemma dc_nextStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) (nextStepV M0 M) := by
  intro p
  unfold Constant14.nextStep
  change mEv M0 ![p] (∀¹ _) ↔ _
  rw [mEv_all]
  refine (?_ : _ ↔ ∀ e : M0.V, M0.mem e p ↔ M0.mem e (nextStepV M0 M)).trans
    ⟨fun h => extV M0 h, fun h e => by rw [h]⟩
  refine forall_congr' fun e => ?_
  rw [mEv_iff, mem_nextStepV]
  refine iff_congr (ev_faf_mem M0 (et_bvar1 M0 e _) (et_bvar3 M0 _ e p _)) ?_
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  refine exists_congr fun z' => and_congr_right fun _ => ?_
  rw [mEv_and]
  exact and_congr
    (ev_faf_eq M0 (et_bvar5 M0 z' _ z _ e _)
      (et_comp2 M0 (ev_kpair M0) (et_bvar4 M0 _ z' _ z _) (et_bvar2 M0 _ z' _)))
    (ev_nest2 M0 (Constant14.nextConfig (n + 1) (Constant14.instructionTable M))
      (et_bvar1 M0 z' _) (et_bvar3 M0 z' _ z _))

abbrev ExtCfg (n : ℕ) := Option (Fin n) × ℤ × Tape (Fin 2)

def extInit (n : ℕ) [NeZero n] : ExtCfg n := (some 0, 0, Tape.mk₁ [])

def extStep {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ExtCfg n → ExtCfg n
  | (none, pos, T) => (none, pos, T)
  | (some q, pos, T) =>
    match M q T.head with
    | none => (none, pos, T)
    | some (q', Stmt.write sym d) =>
      let pos' := match d with
        | Dir.left => pos - 1
        | Dir.right => pos + 1
      (q', pos', (T.write sym).move d)

noncomputable def simStepTape {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (c : ExtCfg n) (g : M0.V) : M0.V :=
  match c with
  | (none, _, _) => g
  | (some q, pos, T) =>
    match M q T.head with
    | none => g
    | some (_, Stmt.write sym _) =>
      updateTapeV M0 g (encodeIntV M0 pos) (vnNatV M0 sym.val)

noncomputable def simTape {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : ℕ → M0.V
  | 0 => emptyTapeV M0
  | k + 1 => simStepTape M0 M ((extStep M)^[k] (extInit n)) (simTape M k)

noncomputable def simCfgV {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) (k : ℕ) : M0.V :=
  let c := (extStep M)^[k] (extInit n)
  kpairV M0 (vnNatV M0 (Constant14.stateCode c.1))
    (kpairV M0 (encodeIntV M0 c.2.1) (simTape M0 M k))

lemma dc_initialConfig {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    DefinesConst M0 Constant14.initialConfig (simCfgV M0 M 0) := by
  intro z
  unfold Constant14.initialConfig
  rw [ev_faf_eq M0 (et_bvar1 M0 z _)
    (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 0) _)
      (et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_integerZero M0) _) (et_const0 M0 (dc_emptyTape M0) _)))]
  rfl

end WithModel

end StageTwo

namespace BeaverBound

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev Key (n : ℕ) := Fin n × Symbol
abbrev MachineOf (n : ℕ) [NeZero n] := Machine Symbol (Fin n)

structure Move (n : ℕ) where
  state : Fin n
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Position (n : ℕ) where
  state : Fin n
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def start (n : ℕ) [NeZero n] : Position n := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  if a = 0 ∧ xs = [] then [] else a :: xs

def Position.move (c : Position n) (m : Move n) : Position n :=
  if m.left then ⟨m.state, c.ls.tail, c.ls.headI, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, c.rs.headI, c.rs.tail⟩

def Move.flip (m : Move n) : Move n := { m with left := !m.left }

def Position.flip (c : Position n) : Position n := ⟨c.state, c.rs, c.head, c.ls⟩

def Move.command (m : Move n) : Option (Option (Fin n) × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def ongoing [NeZero n] (M : MachineOf n) (k : Key n) : Option (Move n) :=
  match M k.1 k.2 with
  | some (some q, ⟨b, .left⟩) => some ⟨q, b, true⟩
  | some (some q, ⟨b, .right⟩) => some ⟨q, b, false⟩
  | _ => none

theorem ongoing_command [NeZero n] (M : MachineOf n) (k : Key n) (m : Move n)
    (h : ongoing M k = some m) : M k.1 k.2 = m.command := by
  rcases m with ⟨q, a, d⟩
  unfold ongoing at h
  split at h <;> simp_all [Move.command, Move.mk.injEq]

abbrev Program (n : ℕ) := List (Key n × Move n)

def Program.get : Program n → Key n → Option (Move n)
  | [], _ => none
  | (a, m) :: rest, k => if k = a then some m else Program.get rest k

def Program.flip (tb : Program n) : Program n := tb.map fun (k, m) => (k, m.flip)

def Matches [NeZero n] (M : MachineOf n) (tb : Program n) : Prop :=
  ∀ k m, tb.get k = some m → ongoing M k = some m

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

structure Certificate (n : ℕ) where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

section Symmetry

variable {n : ℕ} [NeZero n]

end Symmetry

end BeaverBound

namespace C14H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo
open scoped Classical

/- ## Part 1: Finite Conjunction Helper and `vnOmegaV` Ordinal Theory -/

section ModelBridge

variable (M0 : ZFCModel)

lemma vnOmegaV_inductive :
    M0.mem (emptyV M0) (vnOmegaV M0) ∧
      ∀ y : M0.V, M0.mem y (vnOmegaV M0) → M0.mem (insertV M0 y y) (vnOmegaV M0) := by
  constructor
  · rw [mem_vnOmegaV_iff]; exact fun _ hI => hI.1
  · intro y hy
    rw [mem_vnOmegaV_iff] at hy ⊢
    exact fun I hI => hI.2 y (hy I hI)

lemma vnOmegaV_ind (φ : SetTheorySemiproposition 1) (ε : ℕ → M0.V)
    (h0 : evalM M0.mem ![emptyV M0] ε φ)
    (hs : ∀ y : M0.V, M0.mem y (vnOmegaV M0) → evalM M0.mem ![y] ε φ →
      evalM M0.mem ![insertV M0 y y] ε φ) :
    ∀ x : M0.V, M0.mem x (vnOmegaV M0) → evalM M0.mem ![x] ε φ := by
  obtain ⟨I, hI⟩ := sepV M0 (vnOmegaV M0) φ ε
  have hI_ind : M0.mem (emptyV M0) I ∧ ∀ y : M0.V, M0.mem y I → M0.mem (insertV M0 y y) I := by
    refine ⟨(hI _).mpr ⟨(vnOmegaV_inductive M0).1, h0⟩, fun y hy => ?_⟩
    obtain ⟨hyω, hyφ⟩ := (hI y).mp hy
    exact (hI _).mpr ⟨(vnOmegaV_inductive M0).2 y hyω, hs y hyω hyφ⟩
  intro x hx
  exact ((hI x).mp ((mem_vnOmegaV_iff M0).mp hx I hI_ind)).2

lemma vnOmegaV_zero_or_succ {r : M0.V} (hr : M0.mem r (vnOmegaV M0)) :
    r = emptyV M0 ∨ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ r = insertV M0 m m := by
  let φ : SetTheorySemiproposition 1 :=
    (Rew.subst ![#0] ▹ Rewriting.emb SetTheory.isEmpty) ⋎
      Semiformula.bexsMem (&0) (Rew.subst ![#1, #0] ▹ Rewriting.emb SetTheory.succ.dfn)
  have hφ : ∀ x : M0.V, evalM M0.mem ![x] (fun _ => vnOmegaV M0) φ ↔
      x = emptyV M0 ∨ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧ x = insertV M0 m m := by
    intro x
    dsimp only [φ]
    rw [evalM_or, evalM_bexsMem]
    refine or_congr ?_ (exists_congr fun m => and_congr Iff.rfl ?_)
    · change evalM M0.mem ![x] _ ((Rewriting.emb SetTheory.isEmpty) ⇜ ![#0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.isEmpty ?_ rfl).trans (ev_isEmpty M0 x)
      funext i; fin_cases i; rfl
    · change evalM M0.mem (m :> x :> ![]) _ ((Rewriting.emb SetTheory.succ.dfn) ⇜ ![#1, #0]) ↔ _
      rw [evalM_subst, evalM_emb]
      refine (evalRaw_congr Eq M0.mem SetTheory.succ.dfn ?_ rfl).trans (ev_succ M0 x m)
      funext i; fin_cases i <;> rfl
  exact (hφ r).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr (Or.inl rfl))
    (fun y hy _ => (hφ _).mpr (Or.inr ⟨y, hy, rfl⟩))
    r hr)

lemma vnOmegaV_trans_mem {x y : M0.V} (hx : M0.mem x (vnOmegaV M0)) (hyx : M0.mem y x) :
    M0.mem y (vnOmegaV M0) ∧ ∀ z : M0.V, M0.mem z y → M0.mem z x := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (#0)
      (Semiformula.rel Language.Set.Rel.mem ![#0, &0] ⋏
        Semiformula.ballMem (#0) (Semiformula.rel Language.Set.Rel.mem ![#0, #2]))
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => vnOmegaV M0) φ ↔
      ∀ y : M0.V, M0.mem y u → M0.mem y (vnOmegaV M0) ∧ ∀ z : M0.V, M0.mem z y → M0.mem z u := by
    intro u
    dsimp only [φ]
    rw [evalM_ballMem]
    refine forall₂_congr fun y _ => ?_
    rw [evalM_and, evalM_ballMem]
    rfl
  have hall := (hφ x).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr fun y hy => (not_mem_emptyV M0 y hy).elim)
    (fun u hu ih => (hφ _).mpr fun y hy => by
      rcases (mem_insertV M0).mp hy with rfl | hyu
      · exact ⟨hu, fun z hz => (mem_insertV M0).mpr (Or.inr hz)⟩
      · obtain ⟨hyω, htrans⟩ := ((hφ u).mp ih) y hyu
        exact ⟨hyω, fun z hz => (mem_insertV M0).mpr (Or.inr (htrans z hz))⟩)
    x hx)
  exact hall y hyx

lemma vnOmegaV_zero_le {y : M0.V} (hy : M0.mem y (vnOmegaV M0)) :
    y = emptyV M0 ∨ M0.mem (emptyV M0) y := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.eq ![#0, &0] ⋎
      Semiformula.rel Language.Set.Rel.mem ![&0, #0]
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => emptyV M0) φ ↔
      u = emptyV M0 ∨ M0.mem (emptyV M0) u := by
    intro u; dsimp only [φ]; rw [evalM_or]; rfl
  exact (hφ y).mp (vnOmegaV_ind M0 φ (fun _ => emptyV M0)
    ((hφ _).mpr (Or.inl rfl))
    (fun u _ ih => (hφ _).mpr (Or.inr ((mem_insertV M0).mpr
      (by rcases (hφ u).mp ih with rfl | h0; exact Or.inl rfl; exact Or.inr h0))))
    y hy)

lemma vnOmegaV_succ_le_of_mem {x y : M0.V}
    (_hx : M0.mem x (vnOmegaV M0)) (hy : M0.mem y (vnOmegaV M0)) (hxy : M0.mem x y) :
    M0.mem (insertV M0 x x) y ∨ insertV M0 x x = y := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.rel Language.Set.Rel.mem ![&0, #0] 🡒
      (Semiformula.rel Language.Set.Rel.mem ![&1, #0] ⋎
        Semiformula.rel Language.Set.Rel.eq ![&1, #0])
  let ε : ℕ → M0.V := fun k => if k = 0 then x else insertV M0 x x
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] ε φ ↔
      (M0.mem x u → M0.mem (insertV M0 x x) u ∨ insertV M0 x x = u) := by
    intro u; dsimp only [φ]; rw [evalM_imp, evalM_or]; rfl
  exact ((hφ y).mp (vnOmegaV_ind M0 φ ε
    ((hφ _).mpr fun h => (not_mem_emptyV M0 x h).elim)
    (fun u _ ih => (hφ _).mpr fun hxu => by
      rcases (mem_insertV M0).mp hxu with rfl | hxu'
      · exact Or.inr rfl
      · left
        rcases ((hφ u).mp ih) hxu' with h1 | h2
        · exact (mem_insertV M0).mpr (Or.inr h1)
        · exact (mem_insertV M0).mpr (Or.inl h2))
    y hy)) hxy

lemma vnOmegaV_trichotomy {x y : M0.V}
    (hx : M0.mem x (vnOmegaV M0)) (hy : M0.mem y (vnOmegaV M0)) :
    M0.mem x y ∨ x = y ∨ M0.mem y x := by
  let φ : SetTheorySemiproposition 1 :=
    Semiformula.ballMem (&0)
      (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
        Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
        Semiformula.rel Language.Set.Rel.mem ![#0, #1])
  have hφ : ∀ u : M0.V, evalM M0.mem ![u] (fun _ => vnOmegaV M0) φ ↔
      ∀ v : M0.V, M0.mem v (vnOmegaV M0) → M0.mem u v ∨ u = v ∨ M0.mem v u := by
    intro u; dsimp only [φ]; rw [evalM_ballMem]
    refine forall₂_congr fun v _ => ?_
    rw [evalM_or, evalM_or]; rfl
  exact ((hφ x).mp (vnOmegaV_ind M0 φ (fun _ => vnOmegaV M0)
    ((hφ _).mpr fun v hv => by
      rcases vnOmegaV_zero_le M0 hv with rfl | h0
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl h0)
    (fun u hu ih => (hφ _).mpr fun v hv => by
      rcases ((hφ u).mp ih) v hv with huv | rfl | hvu
      · rcases vnOmegaV_succ_le_of_mem M0 hu hv huv with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ((mem_insertV M0).mpr (Or.inl rfl)))
      · exact Or.inr (Or.inr ((mem_insertV M0).mpr (Or.inr hvu))))
    x hx)) y hy

/- ## Part 2: Total `intSuccV`, `intPredV`, `intLtV`, `intNegV` on `intSetV M0` -/

lemma exists_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    ∃ u' : M0.V, M0.mem u' (intSetV M0) ∧
      ∀ w : M0.V, mEv M0 ![w, u] Constant14.integerSucc.dfn ↔ w = u' := by
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨s, hs, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  interval_cases s
  · refine ⟨kpairV M0 (vnNatV M0 0) (insertV M0 r r),
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), (vnOmegaV_inductive M0).2 r hr⟩,
      fun w => ?_⟩
    rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
    simp [h01]
  · rcases vnOmegaV_zero_or_succ M0 hr with rfl | ⟨m, hm, rfl⟩
    · refine ⟨encodeIntV M0 0, encodeIntV_mem M0 0, fun w => ?_⟩
      rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
      have hno : ¬ ∃ m : M0.V, M0.mem m (vnOmegaV M0) ∧
          emptyV M0 = insertV M0 m m ∧ w = kpairV M0 (vnNatV M0 1) m := by
        rintro ⟨m, _, hm, _⟩
        exact not_mem_emptyV M0 m (hm ▸ (mem_insertV M0).mpr (Or.inl rfl))
      have h0eq : (emptyV M0 = vnNatV M0 0) ↔ True := iff_true_intro rfl
      simp only [eq_false h01.symm, h0eq, false_and, false_or, true_and, hno, or_false]
    · refine ⟨kpairV M0 (vnNatV M0 1) m,
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), hm⟩, fun w => ?_⟩
      rw [ev_integerSucc_of_mem M0 hu, pi1V_kpairV, pi2V_kpairV]
      have hne0 : insertV M0 m m ≠ vnNatV M0 0 := by
        intro h
        change insertV M0 m m = emptyV M0 at h
        exact not_mem_emptyV M0 m (h ▸ (mem_insertV M0).mpr (Or.inl rfl))
      simp only [h01.symm, false_and, false_or, true_and, hne0]
      constructor
      · rintro ⟨m', _, hsucc, rfl⟩
        have hmm : m = m' := succV_inj M0 hsucc
        subst hmm; rfl
      · rintro rfl
        exact ⟨m, hm, rfl, rfl⟩

noncomputable def intSuccV (u : M0.V) : M0.V :=
  if hu : M0.mem u (intSetV M0) then (exists_intSuccV M0 hu).choose else emptyV M0

lemma intSuccV_mem {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    M0.mem (intSuccV M0 u) (intSetV M0) := by
  unfold intSuccV; rw [dif_pos hu]; exact (exists_intSuccV M0 hu).choose_spec.1

lemma ev_integerSucc_iff {u : M0.V} (hu : M0.mem u (intSetV M0)) (w : M0.V) :
    mEv M0 ![w, u] Constant14.integerSucc.dfn ↔ w = intSuccV M0 u := by
  unfold intSuccV; rw [dif_pos hu]; exact (exists_intSuccV M0 hu).choose_spec.2 w

lemma exists_intPredV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    ∃ u' : M0.V, M0.mem u' (intSetV M0) ∧ intSuccV M0 u' = u := by
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨s, hs, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  interval_cases s
  · rcases vnOmegaV_zero_or_succ M0 hr with rfl | ⟨m, hm, rfl⟩
    · refine ⟨encodeIntV M0 (-1), encodeIntV_mem M0 (-1), ?_⟩
      symm
      rw [← ev_integerSucc_iff M0 (encodeIntV_mem M0 (-1)), ev_integerSucc_encode]
      rfl
    · let u' := kpairV M0 (vnNatV M0 0) m
      have hu' : M0.mem u' (intSetV M0) :=
        (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 0 < 2), hm⟩
      refine ⟨u', hu', ?_⟩
      symm
      rw [← ev_integerSucc_iff M0 hu', ev_integerSucc_of_mem M0 hu']
      left
      simp [u', pi1V_kpairV, pi2V_kpairV]
  · let u' := kpairV M0 (vnNatV M0 1) (insertV M0 r r)
    have hu' : M0.mem u' (intSetV M0) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (by decide : 1 < 2), (vnOmegaV_inductive M0).2 r hr⟩
    refine ⟨u', hu', ?_⟩
    symm
    rw [← ev_integerSucc_iff M0 hu', ev_integerSucc_of_mem M0 hu']
    right
    refine ⟨by simp [u', pi1V_kpairV], Or.inr ⟨r, hr, by simp [u', pi2V_kpairV], rfl⟩⟩

lemma intSuccV_inj {u₁ u₂ : M0.V} (h₁ : M0.mem u₁ (intSetV M0)) (h₂ : M0.mem u₂ (intSetV M0))
    (heq : intSuccV M0 u₁ = intSuccV M0 u₂) : u₁ = u₂ := by
  have hs1 : mEv M0 ![intSuccV M0 u₂, u₁] Constant14.integerSucc.dfn :=
    (ev_integerSucc_iff M0 h₁ _).mpr heq.symm
  have hs2 : mEv M0 ![intSuccV M0 u₂, u₂] Constant14.integerSucc.dfn :=
    (ev_integerSucc_iff M0 h₂ _).mpr rfl
  rw [ev_integerSucc_of_mem M0 h₁] at hs1
  rw [ev_integerSucc_of_mem M0 h₂] at hs2
  obtain ⟨a₁, ha₁, r₁, hr₁, rfl⟩ := (mem_prodV M0).mp h₁
  obtain ⟨a₂, ha₂, r₂, hr₂, rfl⟩ := (mem_prodV M0).mp h₂
  rw [pi1V_kpairV, pi2V_kpairV] at hs1 hs2
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases hs1 with ⟨rfl, hw1⟩ | ⟨rfl, ⟨rfl, hw1⟩ | ⟨m₁, _, hr1, hw1⟩⟩ <;>
    rcases hs2 with ⟨rfl, hw2⟩ | ⟨rfl, ⟨rfl, hw2⟩ | ⟨m₂, _, hr2, hw2⟩⟩
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    rw [succV_inj M0 hsucc]
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    change insertV M0 r₁ r₁ = emptyV M0 at hsucc
    exact (not_mem_emptyV M0 r₁ (hsucc ▸ (mem_insertV M0).mpr (Or.inl rfl))).elim
  · exact (h01 (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · have hsucc := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    change emptyV M0 = insertV M0 r₂ r₂ at hsucc
    exact (not_mem_emptyV M0 r₂ (hsucc.symm ▸ (mem_insertV M0).mpr (Or.inl rfl))).elim
  · rfl
  · exact (h01 (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · exact (h01.symm (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · exact (h01.symm (kpairV_inj M0 (hw1.symm.trans hw2)).1).elim
  · have hm : m₁ = m₂ := (kpairV_inj M0 (hw1.symm.trans hw2)).2
    subst hm; rw [hr1, hr2]

noncomputable def intPredV (u : M0.V) : M0.V :=
  if hu : M0.mem u (intSetV M0) then (exists_intPredV M0 hu).choose else emptyV M0

lemma intPredV_mem {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    M0.mem (intPredV M0 u) (intSetV M0) := by
  unfold intPredV; rw [dif_pos hu]; exact (exists_intPredV M0 hu).choose_spec.1

lemma intSuccV_intPredV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intSuccV M0 (intPredV M0 u) = u := by
  unfold intPredV; rw [dif_pos hu]; exact (exists_intPredV M0 hu).choose_spec.2

lemma intPredV_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intPredV M0 (intSuccV M0 u) = u :=
  intSuccV_inj M0 (intPredV_mem M0 (intSuccV_mem M0 hu)) hu (intSuccV_intPredV M0 (intSuccV_mem M0 hu))

lemma ev_integerPred_iff {u : M0.V} (hu : M0.mem u (intSetV M0)) (w : M0.V) :
    mEv M0 ![w, u] Constant14.integerPred.dfn ↔ w = intPredV M0 u := by
  unfold Constant14.integerPred.dfn
  rw [mEv_or, mEv_and, mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 w u _) (et_const0 M0 (dc_integers M0) _),
      ev_faf_mem M0 (et_bvar1 M0 w _) (et_const0 M0 (dc_integers M0) _),
      ev_nest2 M0 Constant14.integerSucc.dfn (et_bvar2 M0 w u _) (et_bvar1 M0 w _),
      ev_faf_notMem M0 (et_bvar2 M0 w u _) (et_const0 M0 (dc_integers M0) _)]
  simp only [hu, not_true_eq_false, false_and, or_false, true_and]
  constructor
  · rintro ⟨hw, hsucc⟩
    rw [ev_integerSucc_iff M0 hw] at hsucc
    exact intSuccV_inj M0 hw (intPredV_mem M0 hu) (hsucc.symm.trans (intSuccV_intPredV M0 hu).symm)
  · rintro rfl
    refine ⟨intPredV_mem M0 hu, ?_⟩
    rw [ev_integerSucc_iff M0 (intPredV_mem M0 hu), intSuccV_intPredV M0 hu]

/- ## Part 3: Order `intLtV`, Negation `intNegV`, Total `nextStepV`, and `not_halts_of_invariant` -/

def intLtV (u v : M0.V) : Prop :=
  (pi1V M0 u = vnNatV M0 1 ∧ pi1V M0 v = vnNatV M0 0) ∨
  (pi1V M0 u = vnNatV M0 0 ∧ pi1V M0 v = vnNatV M0 0 ∧ M0.mem (pi2V M0 u) (pi2V M0 v)) ∨
  (pi1V M0 u = vnNatV M0 1 ∧ pi1V M0 v = vnNatV M0 1 ∧ M0.mem (pi2V M0 v) (pi2V M0 u))

def intLeV (u v : M0.V) : Prop := u = v ∨ intLtV M0 u v

def intLtFormula : SetTheorySemisentence 2 :=
  f“u v. (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 0)) ∨
         (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 0) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 0) ∧
          !SetTheory.kpair.π₂.dfn u ∈ !SetTheory.kpair.π₂.dfn v) ∨
         (!SetTheory.kpair.π₁.dfn u = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₁.dfn v = !(Constant14.numeral 1) ∧
          !SetTheory.kpair.π₂.dfn v ∈ !SetTheory.kpair.π₂.dfn u)”

lemma ev_intLt (u v : M0.V) : mEv M0 ![u, v] intLtFormula ↔ intLtV M0 u v := by
  unfold intLtFormula intLtV
  rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and, mEv_and, mEv_and]
  refine or_congr
    (and_congr
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 1) _))
      (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 0) _)))
    (or_congr
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 0) _))
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 0) _))
          (ev_faf_mem M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 u _))
            (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 _ u v _)))))
      (and_congr
        (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar1 M0 u _)) (et_const0 M0 (dc_numeral M0 1) _))
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 u v _)) (et_const0 M0 (dc_numeral M0 1) _))
          (ev_faf_mem M0 (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 u v _))
            (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 _ u _))))))

lemma intLtV_irrefl (u : M0.V) : ¬ intLtV M0 u u := by
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rintro (⟨h1, h0⟩ | ⟨_, _, hm⟩ | ⟨_, _, hm⟩)
  · exact h01 (h0.symm.trans h1)
  · exact irreflV M0 _ hm
  · exact irreflV M0 _ hm

lemma intLtV_asymm {u v : M0.V} (huv : intLtV M0 u v) (hvu : intLtV M0 v u) : False := by
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ <;>
    rcases hvu with ⟨g1, g2⟩ | ⟨g1, g2, gm⟩ | ⟨g1, g2, gm⟩
  · exact h01 (h2.symm.trans g1)
  · exact h01 (g2.symm.trans h1)
  · exact h01 (h2.symm.trans g1)
  · exact h01 (h2.symm.trans g1)
  · exact asymmV M0 hm gm
  · exact h01 (h1.symm.trans g2)
  · exact h01 (g2.symm.trans h1)
  · exact h01 (g1.symm.trans h2)
  · exact asymmV M0 hm gm

lemma intLtV_trans {u v w : M0.V} (hu : M0.mem u (intSetV M0))
    (hv : M0.mem v (intSetV M0)) (hw : M0.mem w (intSetV M0))
    (huv : intLtV M0 u v) (hvw : intLtV M0 v w) : intLtV M0 u w := by
  obtain ⟨_, _, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨_, _, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
  obtain ⟨_, _, rw_, hrw, rfl⟩ := (mem_prodV M0).mp hw
  simp only [intLtV, pi1V_kpairV, pi2V_kpairV] at huv hvw ⊢
  have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2, hm⟩ | ⟨h1, h2, hm⟩ <;>
    rcases hvw with ⟨g1, g2⟩ | ⟨g1, g2, gm⟩ | ⟨g1, g2, gm⟩
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inl ⟨h1, g2⟩
  · exact (h01 (h2.symm.trans g1)).elim
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inr (Or.inl ⟨h1, g2, (vnOmegaV_trans_mem M0 hrw gm).2 _ hm⟩)
  · exact (h01 (h2.symm.trans g1)).elim
  · exact Or.inl ⟨h1, g2⟩
  · exact (h01 (g1.symm.trans h2)).elim
  · exact Or.inr (Or.inr ⟨h1, g2, (vnOmegaV_trans_mem M0 hru hm).2 _ gm⟩)

lemma intLtV_trichotomy {u v : M0.V} (hu : M0.mem u (intSetV M0)) (hv : M0.mem v (intSetV M0)) :
    intLtV M0 u v ∨ u = v ∨ intLtV M0 v u := by
  obtain ⟨au, hau, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
  obtain ⟨av, hav, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
  obtain ⟨su, hsu, rfl⟩ := (mem_vnNatV_iff M0).mp hau
  obtain ⟨sv, hsv, rfl⟩ := (mem_vnNatV_iff M0).mp hav
  simp only [intLtV, pi1V_kpairV, pi2V_kpairV]
  interval_cases su <;> interval_cases sv
  · rcases vnOmegaV_trichotomy M0 hru hrv with h | rfl | h
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl, h⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  · rcases vnOmegaV_trichotomy M0 hru hrv with h | rfl | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, h⟩)))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl, h⟩))

lemma intLtV_self_intSuccV {u : M0.V} (hu : M0.mem u (intSetV M0)) :
    intLtV M0 u (intSuccV M0 u) := by
  have hs := (ev_integerSucc_iff M0 hu (intSuccV M0 u)).mpr rfl
  rw [ev_integerSucc_of_mem M0 hu] at hs
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hu
  rw [pi1V_kpairV, pi2V_kpairV] at hs
  rcases hs with ⟨rfl, heq⟩ | ⟨rfl, ⟨rfl, heq⟩ | ⟨m, _, rfl, heq⟩⟩
  · rw [heq]; right; left
    simp only [pi1V_kpairV, pi2V_kpairV, true_and]
    exact (mem_insertV M0).mpr (Or.inl rfl)
  · rw [heq]; left
    simp only [encodeIntV, pi1V_kpairV, and_self]
  · rw [heq]; right; right
    simp only [pi1V_kpairV, pi2V_kpairV, true_and]
    exact (mem_insertV M0).mpr (Or.inl rfl)

lemma intLtV_iff_intLeV_intSuccV {u v : M0.V}
    (hu : M0.mem u (intSetV M0)) (hv : M0.mem v (intSetV M0)) :
    intLtV M0 u v ↔ intLeV M0 (intSuccV M0 u) v := by
  constructor
  · intro huv
    have hsu := intSuccV_mem M0 hu
    rcases intLtV_trichotomy M0 hsu hv with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl heq
    · exfalso
      have hs := (ev_integerSucc_iff M0 hu (intSuccV M0 u)).mpr rfl
      rw [ev_integerSucc_of_mem M0 hu] at hs
      obtain ⟨au, hau, ru, hru, rfl⟩ := (mem_prodV M0).mp hu
      obtain ⟨av, hav, rv, hrv, rfl⟩ := (mem_prodV M0).mp hv
      rw [pi1V_kpairV, pi2V_kpairV] at hs
      have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
      rcases hs with ⟨rfl, heq⟩ | ⟨rfl, ⟨rfl, heq⟩ | ⟨m, hm, rfl, heq⟩⟩
      · rw [heq] at hgt
        simp only [intLtV, pi1V_kpairV, pi2V_kpairV, eq_false h01, false_and, and_false,
          or_false, false_or, true_and] at huv hgt
        obtain ⟨hav0, h1⟩ := huv
        rw [hav0] at hgt
        simp only [eq_false h01, false_and, false_or, true_and] at hgt
        rcases (mem_insertV M0).mp hgt with rfl | h3
        · exact irreflV M0 _ h1
        · exact asymmV M0 h1 h3
      · rw [heq] at hgt
        simp only [intLtV, encodeIntV, pi1V_kpairV, pi2V_kpairV, eq_false h01, eq_false h01.symm,
          false_and, and_false, or_false, false_or, true_and] at huv hgt
        rcases huv with hav0 | ⟨hav1, h1⟩
        · rw [hav0] at hgt
          simp only [eq_false h01, false_and, false_or, true_and] at hgt
          exact not_mem_emptyV M0 _ hgt
        · exact not_mem_emptyV M0 _ h1
      · rw [heq] at hgt
        simp only [intLtV, pi1V_kpairV, pi2V_kpairV, eq_false h01.symm, false_and,
          and_false, false_or, true_and] at huv hgt
        rcases huv with hav0 | ⟨hav1, h1⟩
        · rw [hav0] at hgt
          simp only [eq_false h01, false_and] at hgt
        · rw [hav1] at hgt
          simp only [true_and] at hgt
          rcases (mem_insertV M0).mp h1 with rfl | h3
          · exact irreflV M0 _ hgt
          · exact asymmV M0 hgt h3
  · rintro (rfl | hlt)
    · exact intLtV_self_intSuccV M0 hu
    · exact intLtV_trans M0 hu (intSuccV_mem M0 hu) hv (intLtV_self_intSuccV M0 hu) hlt

/- Generic `constFunV` and `updateFunV` on arbitrary `(X, Y)` -/

/- ## Part 4: `intNegV`, `flipTapeV`, Total `nextStepV`, and `HasNonHaltingInvariant` -/

/- Total `nextStepV` on ALL of `cfgSetV M0 (n + 1)` and `not_halts_of_invariant` -/

lemma ev_nextConfig_total {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (hq : qCode < n + 1) (pos g : M0.V)
    (hpos : M0.mem pos (intSetV M0)) (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcAppV M0 g pos = vnNatV M0 symCode)
    (z' : M0.V) :
    let z0 := kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)
    let o := transLookup M qCode symCode
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    let g' := updateTapeV M0 g pos (vnNatV M0 o.2.1)
    mEv M0 ![z', z0] (Constant14.nextConfig (n + 1) (Constant14.instructionTable M)) ↔
      z' = kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g') := by
  intro z0 o pos' g'
  have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
    dsimp only [o, transLookup]
    by_cases hqn : qCode < n
    · rw [dif_pos hqn, dif_pos hs]
      exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
    · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hs, by decide⟩
  have hz0 : M0.mem z0 (cfgSetV M0 (n + 1)) :=
    (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hq, (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
  have hpos' : M0.mem pos' (intSetV M0) := by
    dsimp only [pos']; split_ifs
    · exact intPredV_mem M0 hpos
    · exact hpos
    · exact intSuccV_mem M0 hpos
  have hg' : M0.mem g' (funsV M0 (intSetV M0) (vnNatV M0 2)) :=
    updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
  have hz1 : M0.mem (kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g')) (cfgSetV M0 (n + 1)) :=
    (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨hpos', hg'⟩⟩
  let tVal := kpairV M0 (vnNatV M0 o.1) (kpairV M0 (vnNatV M0 o.2.1) (vnNatV M0 o.2.2))
  have htVal_eq : zfcAppV M0 (instrTableV M0 M)
      (kpairV M0 (pi1V M0 z0) (zfcAppV M0 (pi2V M0 (pi2V M0 z0)) (pi1V M0 (pi2V M0 z0)))) = tVal := by
    dsimp only [z0, tVal]
    rw [pi1V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, hsym]
    exact instrTableV_app M0 M qCode symCode hq hs
  unfold Constant14.nextConfig
  rw [mEv_and, mEv_and]
  rw [ev_faf_mem M0 (et_bvar2 M0 z' z0 _) (et_const0 M0 (dc_configSet M0 (n + 1)) _),
      ev_faf_mem M0 (et_bvar1 M0 z' _) (et_const0 M0 (dc_configSet M0 (n + 1)) _)]
  simp only [hz0, true_and]
  rw [mEv_exs]
  refine (and_congr Iff.rfl (exists_congr fun t => (?_ : _ ↔
      (t = tVal ∧
       pi1V M0 z' = pi1V M0 t ∧
       ((pi2V M0 (pi2V M0 t) = vnNatV M0 0 ∧
           mEv M0 ![pi1V M0 (pi2V M0 z'), pi1V M0 (pi2V M0 z0)] Constant14.integerPred.dfn) ∨
         (pi2V M0 (pi2V M0 t) = vnNatV M0 1 ∧ pi1V M0 (pi2V M0 z') = pi1V M0 (pi2V M0 z0)) ∨
         (pi2V M0 (pi2V M0 t) = vnNatV M0 2 ∧
           mEv M0 ![pi1V M0 (pi2V M0 z'), pi1V M0 (pi2V M0 z0)] Constant14.integerSucc.dfn)) ∧
       zfcAppV M0 (pi2V M0 (pi2V M0 z')) (pi1V M0 (pi2V M0 z0)) = pi1V M0 (pi2V M0 t) ∧
       ∀ u : M0.V, M0.mem u (intSetV M0) → u ≠ pi1V M0 (pi2V M0 z0) →
         zfcAppV M0 (pi2V M0 (pi2V M0 z')) u = zfcAppV M0 (pi2V M0 (pi2V M0 z0)) u)))).trans ?_
  · rw [mEv_and, mEv_and, mEv_and, mEv_and]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · rw [ev_faf_eq M0 (et_bvar1 M0 t _)
        (et_comp2 M0 (ev_value M0) (et_const0 M0 (dc_instructionTable M0 M) _)
          (et_comp2 M0 (ev_kpair M0)
            (et_comp1 M0 (ev_pi1 M0) (et_bvar4 M0 _ t z' z0 _))
            (et_comp2 M0 (ev_value M0)
              (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))))),
        htVal_eq]
    · exact ev_faf_eq M0
        (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 t z' _))
        (et_comp1 M0 (ev_pi1 M0) (et_bvar2 M0 _ t _))
    · rw [mEv_or, mEv_or, mEv_and, mEv_and, mEv_and]
      refine or_congr
        (and_congr
          (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
            (et_const0 M0 (dc_numeral M0 0) _))
          (ev_nest2 M0 Constant14.integerPred.dfn
            (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
            (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _)))))
        (or_congr
          (and_congr
            (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
              (et_const0 M0 (dc_numeral M0 1) _))
            (ev_faf_eq M0
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 _ t z' z0 _)))))
          (and_congr
            (ev_faf_eq M0 (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar1 M0 t _)))
              (et_const0 M0 (dc_numeral M0 2) _))
            (ev_nest2 M0 Constant14.integerSucc.dfn
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
              (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _))))))
    · exact ev_faf_eq M0
        (et_comp2 M0 (ev_value M0)
          (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 t z' _)))
          (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar3 M0 t z' z0 _))))
        (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar2 M0 _ t _)))
    · rw [ev_faf_ball M0 (et_const0 M0 (dc_integers M0) _)]
      refine forall₂_congr fun u _ => ?_
      rw [mEv_imp]
      exact imp_congr
        (ev_faf_ne M0 (et_bvar1 M0 u _)
          (et_comp1 M0 (ev_pi1 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar6 M0 _ u (intSetV M0) t z' z0 _))))
        (ev_faf_eq M0
          (et_comp2 M0 (ev_value M0)
            (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar4 M0 u (intSetV M0) t z' _)))
            (et_bvar1 M0 u _))
          (et_comp2 M0 (ev_value M0)
            (et_comp1 M0 (ev_pi2 M0) (et_comp1 M0 (ev_pi2 M0) (et_bvar6 M0 _ u (intSetV M0) t z' z0 _)))
            (et_bvar2 M0 _ u _)))
  · constructor
    · rintro ⟨hz', t, rfl, hq_eq, hdir, hwr, hrest⟩
      obtain ⟨s2, _, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hz'
      obtain ⟨p2, _, g2, hg2, rfl⟩ := (mem_prodV M0).mp hp_tail
      dsimp only [z0, tVal] at hq_eq hdir hwr hrest
      rw [pi1V_kpairV, pi1V_kpairV] at hq_eq
      rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV] at hdir
      rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV] at hwr
      simp only [pi2V_kpairV, pi1V_kpairV] at hrest
      rw [hq_eq]
      congr 1; congr 1
      · have hd2 := hob.2.2
        interval_cases hdv : o.2.2
        · have h01 : vnNatV M0 0 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h02 : vnNatV M0 0 ≠ vnNatV M0 2 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h01, h02, false_and, or_false] at hdir
          rw [ev_integerPred_iff M0 hpos] at hdir
          simpa [pos', hdv] using hdir
        · have h10 : vnNatV M0 1 ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h12 : vnNatV M0 1 ≠ vnNatV M0 2 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h10, h12, false_and, false_or, or_false] at hdir
          simpa [pos', hdv] using hdir
        · have h20 : vnNatV M0 2 ≠ vnNatV M0 0 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          have h21 : vnNatV M0 2 ≠ vnNatV M0 1 := fun h => absurd (vnNatV_inj M0 h) (by decide)
          simp only [true_and, h20, h21, false_and, false_or] at hdir
          rw [ev_integerSucc_iff M0 hpos] at hdir
          simpa [pos', hdv] using hdir
      · refine funsV_ext M0 hg2 hg' fun u hu => ?_
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hu]
        by_cases hup : u = pos
        · subst hup; rw [if_pos rfl, hwr]
        · rw [if_neg hup, hrest u hu hup]
    · rintro rfl
      refine ⟨hz1, tVal, rfl, ?_, ?_, ?_, ?_⟩
      · dsimp only [tVal]; rw [pi1V_kpairV, pi1V_kpairV]
      · dsimp only [z0, tVal]
        rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV]
        have hd2 := hob.2.2
        interval_cases hdv : o.2.2
        · left; refine ⟨rfl, ?_⟩
          rw [ev_integerPred_iff M0 hpos]; simp [pos', hdv]
        · right; left; refine ⟨rfl, ?_⟩
          simp [pos', hdv]
        · right; right; refine ⟨rfl, ?_⟩
          rw [ev_integerSucc_iff M0 hpos]; simp [pos', hdv]
      · dsimp only [z0, tVal]
        rw [pi2V_kpairV, pi2V_kpairV, pi2V_kpairV, pi1V_kpairV, pi2V_kpairV, pi1V_kpairV]
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hpos, if_pos rfl]
      · intro u hu hne
        dsimp only [z0] at hne ⊢
        rw [pi2V_kpairV, pi1V_kpairV] at hne
        simp only [pi2V_kpairV]
        rw [updateTapeV_app M0 hg hpos (vnNatV_lt_mem M0 hob.2.1) hu, if_neg hne]

lemma nextStepV_mem_funs {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) :
    M0.mem (nextStepV M0 M) (funsV M0 (cfgSetV M0 (n + 1)) (cfgSetV M0 (n + 1))) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨z, hz, z', hz', rfl, _⟩ := (mem_nextStepV M0 M).mp he
    exact (kpairV_mem_prodV M0).mpr ⟨hz, hz'⟩
  · intro z hz
    obtain ⟨s, hs, p_tail, hp_tail, rfl⟩ := (mem_prodV M0).mp hz
    obtain ⟨qCode, hq, rfl⟩ := (mem_vnNatV_iff M0).mp hs
    obtain ⟨pos, hpos, g, hg, rfl⟩ := (mem_prodV M0).mp hp_tail
    obtain ⟨symCode, hsym_lt, hsym⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hg hpos)
    let o := transLookup M qCode symCode
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hsym_lt]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hsym_lt⟩
      · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hsym_lt, by decide⟩
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    let g' := updateTapeV M0 g pos (vnNatV M0 o.2.1)
    let z' := kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' g')
    have hz' : M0.mem z' (cfgSetV M0 (n + 1)) := by
      refine (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨?_, ?_⟩⟩
      · dsimp only [pos']; split_ifs
        · exact intPredV_mem M0 hpos
        · exact hpos
        · exact intSuccV_mem M0 hpos
      · exact updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
    refine ⟨z', ?_, ?_⟩
    · exact (mem_nextStepV M0 M).mpr ⟨_, hz, z', hz', rfl,
        (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hsym_lt hsym z').mpr rfl⟩
    · intro y hy
      obtain ⟨z1, _, z2, _, heq, hnc⟩ := (mem_nextStepV M0 M).mp hy
      obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
      exact (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hsym_lt hsym y).mp hnc

lemma zfcAppV_nextStepV_cfg {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (qCode : ℕ) (hq : qCode < n + 1) (pos g : M0.V)
    (hpos : M0.mem pos (intSetV M0)) (hg : M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)))
    (symCode : ℕ) (hs : symCode < 2) (hsym : zfcAppV M0 g pos = vnNatV M0 symCode) :
    let o := transLookup M qCode symCode
    let pos' := if o.2.2 = 0 then intPredV M0 pos else if o.2.2 = 1 then pos else intSuccV M0 pos
    zfcAppV M0 (nextStepV M0 M) (kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)) =
      kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' (updateTapeV M0 g pos (vnNatV M0 o.2.1))) := by
  intro o pos'
  apply zfcAppV_of_unique M0
  intro y
  rw [mem_nextStepV]
  constructor
  · rintro ⟨z, _, z', _, heq, hnc⟩
    obtain ⟨rfl, rfl⟩ := kpairV_inj M0 heq
    exact (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hs hsym y).mp hnc
  · rintro rfl
    have hob : o.1 < n + 1 ∧ o.2.1 < 2 ∧ o.2.2 < 3 := by
      dsimp only [o, transLookup]
      by_cases hqn : qCode < n
      · rw [dif_pos hqn, dif_pos hs]
        exact transitionCode_bounds M ⟨qCode, hqn⟩ ⟨symCode, hs⟩
      · rw [dif_neg hqn]; dsimp only; exact ⟨Nat.lt_succ_self n, hs, by decide⟩
    have hz0 : M0.mem (kpairV M0 (vnNatV M0 qCode) (kpairV M0 pos g)) (cfgSetV M0 (n + 1)) :=
      (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hq, (kpairV_mem_prodV M0).mpr ⟨hpos, hg⟩⟩
    have hz1 : M0.mem (kpairV M0 (vnNatV M0 o.1) (kpairV M0 pos' (updateTapeV M0 g pos (vnNatV M0 o.2.1))))
        (cfgSetV M0 (n + 1)) := by
      refine (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hob.1, (kpairV_mem_prodV M0).mpr ⟨?_, ?_⟩⟩
      · dsimp only [pos']; split_ifs
        · exact intPredV_mem M0 hpos
        · exact hpos
        · exact intSuccV_mem M0 hpos
      · exact updateTapeV_mem_funs M0 hg hpos (vnNatV_lt_mem M0 hob.2.1)
    exact ⟨_, hz0, _, hz1, rfl,
      (ev_nextConfig_total M0 M qCode hq pos g hpos hg symCode hs hsym _).mpr rfl⟩

lemma ev_IsFunction (f : M0.V) :
    mEv M0 ![f] SetTheory.IsFunction.dfn ↔ ∃ X Y : M0.V, M0.mem f (funsV M0 X Y) := by
  unfold SetTheory.IsFunction.dfn
  change mEv M0 ![f] (∃¹ ∃¹ _) ↔ _
  rw [mEv_exs]
  refine exists_congr fun X => ?_
  rw [mEv_exs]
  refine exists_congr fun Y => ?_
  exact ev_faf_mem M0 (et_bvar3 M0 Y X f _)
    (et_comp2 M0 (ev_function M0) (et_bvar2 M0 _ Y _) (et_bvar3 M0 _ Y X _))

def HasNonHaltingInvariant {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)) : Prop :=
  ∃ A : M0.V,
    M0.mem (simCfgV M0 M 0) A ∧
    (∀ y : M0.V, M0.mem y A → M0.mem (zfcAppV M0 (nextStepV M0 M) y) A) ∧
    (∀ y : M0.V, M0.mem y A → pi1V M0 y ≠ vnNatV M0 n)

lemma not_halts_of_invariant {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n))
    (hInv : HasNonHaltingInvariant M0 M) :
    ¬ evalM M0.mem Fin.elim0 Empty.elim (Constant14.halts M) := by
  obtain ⟨A, hA0, hAstep, hAnohalt⟩ := hInv
  let Fstep := nextStepV M0 M
  let x0 := simCfgV M0 M 0
  -- Construct `O` by separation on `A`
  let φO : SetTheorySemiproposition 1 :=
    ∀¹ ((Semiformula.rel Language.Set.Rel.mem ![&1, #0] ⋏
         Semiformula.ballMem (#0)
           (∃¹ ((Rew.subst ![#0, &0, #1] ▹ Rewriting.emb SetTheory.value.dfn) ⋏
             Semiformula.rel Language.Set.Rel.mem ![#0, #2]))) 🡒
        Semiformula.rel Language.Set.Rel.mem ![#1, #0])
  let ε : ℕ → M0.V := fun k => if k = 0 then Fstep else x0
  obtain ⟨O, hO⟩ := sepV M0 A φO ε
  have hO_iff : ∀ z : M0.V, M0.mem z O ↔
      ∀ B : M0.V, (M0.mem x0 B ∧ ∀ y : M0.V, M0.mem y B → M0.mem (zfcAppV M0 Fstep y) B) →
        M0.mem z B := by
    intro z
    rw [hO z]
    have hφ : evalM M0.mem ![z] ε φO ↔
        ∀ B : M0.V, (M0.mem x0 B ∧ ∀ y : M0.V, M0.mem y B → M0.mem (zfcAppV M0 Fstep y) B) →
          M0.mem z B := by
      dsimp only [φO]
      rw [evalM_all]
      refine forall_congr' fun B => ?_
      rw [evalM_imp, evalM_and, evalM_ballMem]
      refine imp_congr (and_congr Iff.rfl (forall₂_congr fun y _ => ?_)) Iff.rfl
      rw [evalM_exs]
      constructor
      · rintro ⟨v, hv1, hv2⟩
        change evalM M0.mem (v :> y :> B :> z :> ![]) ε
          ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, &0, #1]) at hv1
        rw [evalM_subst, evalM_emb] at hv1
        have hveq : v = zfcAppV M0 Fstep y := (ev_value M0 v Fstep y).mp (by
          refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mp hv1
          funext i; fin_cases i <;> rfl)
        rwa [hveq] at hv2
      · intro hmem
        refine ⟨zfcAppV M0 Fstep y, ?_, hmem⟩
        change evalM M0.mem (zfcAppV M0 Fstep y :> y :> B :> z :> ![]) ε
          ((Rewriting.emb SetTheory.value.dfn) ⇜ ![#0, &0, #1])
        rw [evalM_subst, evalM_emb]
        refine (evalRaw_congr Eq M0.mem SetTheory.value.dfn ?_ rfl).mpr ((ev_value M0 _ Fstep y).mpr rfl)
        funext i; fin_cases i <;> rfl
    rw [hφ]
    exact ⟨And.right, fun hall => ⟨hall A ⟨hA0, hAstep⟩, hall⟩⟩
  have hO_orbit : mEv M0 ![O, Fstep, x0] Constant14.orbit := by
    unfold Constant14.orbit
    rw [mEv_and]
    refine ⟨?_, ?_⟩
    · rw [ev_nest1 M0 SetTheory.IsFunction.dfn (et_bvar2 M0 O Fstep _), ev_IsFunction]
      exact ⟨cfgSetV M0 (n + 1), cfgSetV M0 (n + 1), nextStepV_mem_funs M0 M⟩
    · rw [mEv_all]
      intro z
      rw [mEv_iff, ev_faf_mem M0 (et_bvar1 M0 z _) (et_bvar3 M0 _ z O _), mEv_all, hO_iff z]
      refine forall_congr' fun B => ?_
      rw [mEv_imp, mEv_and]
      refine imp_congr (and_congr ?_ ?_) (ev_faf_mem M0 (et_bvar2 M0 B z _) (et_bvar2 M0 _ B _)).symm
      · exact (ev_faf_mem M0 (et_bvar5 M0 B z O Fstep x0 _) (et_bvar2 M0 _ B _)).symm
      · rw [ev_faf_ball M0 (et_bvar1 M0 B _)]
        refine forall₂_congr fun y _ => ?_
        exact (ev_faf_mem M0
          (et_comp2 M0 (ev_value M0) (et_bvar6 M0 y B B z O Fstep _) (et_bvar1 M0 y _))
          (et_bvar4 M0 _ y B B _)).symm
  intro hhalts
  change mEv M0 (Fin.elim0 : Fin 0 → M0.V) (Constant14.halts M) at hhalts
  rw [mEv_e0 M0 (Fin.elim0 : Fin 0 → M0.V) ![]] at hhalts
  unfold Constant14.halts at hhalts
  rw [ev_faf_bexs M0 (et_const0 M0 (dc_integers M0) ![])] at hhalts
  obtain ⟨m, _, hm_body⟩ := hhalts
  rw [ev_faf_bexs M0
    (et_comp2 M0 (ev_function M0) (et_const0 M0 (dc_numeral M0 2) _) (et_const0 M0 (dc_integers M0) _))] at hm_body
  obtain ⟨g, _, hg_body⟩ := hm_body
  let target := kpairV M0 (vnNatV M0 n) (kpairV M0 m g)
  have htarget : EvalTermAt M0 (g :> funsV M0 (intSetV M0) (vnNatV M0 2) :> m :> intSetV M0 :> ![])
      (Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
        (Semiformula.nestFormulaeFunc (Constant14.numeral n) ![] :>
          Semiformula.nestFormulaeFunc SetTheory.kpair.dfn
            (op(=).operator (#0 :> #3 :> ![]) :> op(=).operator (#0 :> #1 :> ![]) :> ![]) :> ![]))
      target :=
    et_comp2 M0 (ev_kpair M0) (et_const0 M0 (dc_numeral M0 n) _)
      (et_comp2 M0 (ev_kpair M0) (et_bvar3 M0 g _ m _) (et_bvar1 M0 g _))
  rw [mEv_all] at hg_body
  have hv1 := (mEv_imp M0 _ _ _).mp (hg_body target) ((htarget target).mpr rfl)
  rw [mEv_all] at hv1
  have hO_nest : mEv M0 (O :> target :> g :> funsV M0 (intSetV M0) (vnNatV M0 2) :> m :> intSetV M0 :> ![])
      (Semiformula.nestFormulaeFunc Constant14.orbit
        (Semiformula.nestFormulaeFunc (Constant14.nextStep (n + 1) (Constant14.instructionTable M)) ![] :>
          Semiformula.nestFormulaeFunc Constant14.initialConfig ![] :> ![])) := by
    rw [ev_nestFunc2_raw M0 Constant14.orbit
      (et_const0 M0 (dc_nextStep M0 M) _) (et_const0 M0 (dc_initialConfig M0 M) _) O]
    exact hO_orbit
  have hmem_O : M0.mem target O := (mEv_imp M0 _ _ _).mp (hv1 O) hO_nest
  have hmem_A : M0.mem target A := ((hO target).mp hmem_O).1
  exact hAnohalt target hmem_A (pi1V_kpairV M0 _ _)

end ModelBridge

end C14H2

namespace C14H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound
open scoped Classical

/- ## Part 5: Formula Helpers and the 4 `BeaverBound` ZFC-Invariant Bridges -/

section Bridges

variable (M0 : ZFCModel)

lemma transLookup_of_ongoing {n : ℕ} [NeZero n] {M : Machine (Fin 2) (Fin n)}
    {q : Fin n} {a : Fin 2} {m : Move n} (h : ongoing M (q, a) = some m) :
    transLookup M q.val a.val = (m.state.val, m.write.val, if m.left then 0 else 2) := by
  have hc := ongoing_command M (q, a) m h
  dsimp only [transLookup, Constant14.transitionCode]
  rw [dif_pos q.isLt, dif_pos a.isLt]
  change (match M q a with
    | some (q', stmt) => (Constant14.stateCode q', stmt.symbol.val, Constant14.directionCode (some stmt.dir))
    | none => (n, a.val, Constant14.directionCode none)) = _
  rw [hc]
  rcases m with ⟨qm, wm, dm⟩
  cases dm <;> rfl

/- Bridge 1: No holes -/

/- Bridge 2: `BeaverBound.Certificate` (non-mirrored) -/

/- Bridge 3: `reindex` pullback -/

end Bridges

end C14H2

namespace BeaverBound

open Turing Turing.BusyBeaver

end BeaverBound

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2
open scoped Classical

namespace C14W

/- Definability inside a model of ZFC, without parameters. -/
section Definability

variable (M0 : ZFCModel)

def Dfn {m : ℕ} (P : (Fin m → M0.V) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence m, ∀ e, mEv M0 e φ ↔ P e

variable {M0}

lemma Dfn.congr {m : ℕ} {P Q : (Fin m → M0.V) → Prop} (h : Dfn M0 P) (hpq : ∀ e, P e ↔ Q e) :
    Dfn M0 Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun e => (hφ e).trans (hpq e)⟩

lemma Dfn.and {m : ℕ} {P Q : (Fin m → M0.V) → Prop} (h : Dfn M0 P) (g : Dfn M0 Q) :
    Dfn M0 (fun e => P e ∧ Q e) := by
  obtain ⟨φ, hφ⟩ := h; obtain ⟨ψ, hψ⟩ := g
  exact ⟨φ ⋏ ψ, fun e => and_congr (hφ e) (hψ e)⟩

lemma Dfn.or {m : ℕ} {P Q : (Fin m → M0.V) → Prop} (h : Dfn M0 P) (g : Dfn M0 Q) :
    Dfn M0 (fun e => P e ∨ Q e) := by
  obtain ⟨φ, hφ⟩ := h; obtain ⟨ψ, hψ⟩ := g
  exact ⟨φ ⋎ ψ, fun e => or_congr (hφ e) (hψ e)⟩

lemma Dfn.not {m : ℕ} {P : (Fin m → M0.V) → Prop} (h : Dfn M0 P) : Dfn M0 (fun e => ¬ P e) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨∼φ, fun e => (mEv_not M0 e φ).trans (not_congr (hφ e))⟩

lemma Dfn.imp {m : ℕ} {P Q : (Fin m → M0.V) → Prop} (h : Dfn M0 P) (g : Dfn M0 Q) :
    Dfn M0 (fun e => P e → Q e) :=
  (h.not.or g).congr fun _ => imp_iff_not_or.symm

lemma Dfn.const {m : ℕ} (p : Prop) : Dfn M0 (fun _ : Fin m → M0.V => p) := by
  by_cases h : p
  · exact ⟨⊤, fun e => (mEv_top M0 e).trans (iff_of_true trivial h)⟩
  · exact ⟨⊥, fun e => (mEv_bot M0 e).trans (iff_of_false id h)⟩

lemma Dfn.all {m : ℕ} {P : M0.V → (Fin m → M0.V) → Prop}
    (h : Dfn M0 (fun e : Fin (m + 1) → M0.V => P (e 0) (fun i => e i.succ))) :
    Dfn M0 (fun e => ∀ x, P x e) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨∀¹ φ, fun e => (mEv_all M0 e φ).trans (forall_congr' fun x => hφ (x :> e))⟩

lemma Dfn.ex {m : ℕ} {P : M0.V → (Fin m → M0.V) → Prop}
    (h : Dfn M0 (fun e : Fin (m + 1) → M0.V => P (e 0) (fun i => e i.succ))) :
    Dfn M0 (fun e => ∃ x, P x e) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨∃¹ φ, fun e => (mEv_exs M0 e φ).trans (exists_congr fun x => hφ (x :> e))⟩

lemma Dfn.sub {k m : ℕ} {P : (Fin k → M0.V) → Prop} (h : Dfn M0 P) (ρ : Fin k → Fin m) :
    Dfn M0 (fun e => P (fun i => e (ρ i))) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ ⇜ (fun i => (#(ρ i) : Semiterm ℒₛₑₜ Empty m)), fun e =>
    (evalM_subst e Empty.elim _ φ).trans (hφ _)⟩

variable (M0) in
/-- definable functions -/
def DFun {m : ℕ} (f : (Fin m → M0.V) → M0.V) : Prop :=
  Dfn M0 (fun e : Fin (m + 1) → M0.V => e 0 = f (fun i => e i.succ))

lemma DFun.wk {m : ℕ} {f : (Fin m → M0.V) → M0.V} (h : DFun M0 f) :
    DFun M0 (fun e : Fin (m + 1) → M0.V => f (fun i => e i.succ)) :=
  Dfn.sub (k := m + 1) (m := m + 2) h (fun j => Fin.cases (motive := fun _ => Fin (m + 2)) 0 (fun i => i.succ.succ) j)

lemma Dfn.comp2 {m : ℕ} {R : M0.V → M0.V → Prop} {f g : (Fin m → M0.V) → M0.V}
    (hR : Dfn M0 (fun e : Fin 2 → M0.V => R (e 0) (e 1))) (hf : DFun M0 f) (hg : DFun M0 g) :
    Dfn M0 (fun e => R (f e) (g e)) :=
  (Dfn.ex (P := fun x e => x = f e ∧ ∃ y, y = g e ∧ R x y)
    (Dfn.and hf (Dfn.ex (P := fun y (e : Fin (m + 1) → M0.V) => y = g (fun i => e i.succ) ∧ R (e 0) y)
      (Dfn.and hg.wk (hR.sub ![1, 0]))))).congr fun _ => by simp

lemma DFun.comp2 {m : ℕ} {F : M0.V → M0.V → M0.V} {f g : (Fin m → M0.V) → M0.V}
    (hF : Dfn M0 (fun e : Fin 3 → M0.V => e 0 = F (e 1) (e 2))) (hf : DFun M0 f) (hg : DFun M0 g) :
    DFun M0 (fun e => F (f e) (g e)) :=
  (Dfn.ex (P := fun x (e : Fin (m + 1) → M0.V) => x = f (fun i => e i.succ) ∧
      ∃ y, y = g (fun i => e i.succ) ∧ e 0 = F x y)
    (Dfn.and hf.wk (Dfn.ex (P := fun y (e : Fin (m + 2) → M0.V) =>
        y = g (fun i => e i.succ.succ) ∧ e 1 = F (e 0) y)
      (Dfn.and hg.wk.wk (hF.sub ![2, 1, 0]))))).congr fun _ => by simp

lemma Dfn.eqBase : Dfn M0 (fun e : Fin 2 → M0.V => e 0 = e 1) :=
  ⟨op(=).operator ![#0, #1], fun _ => Iff.rfl⟩

lemma Dfn.memBase : Dfn M0 (fun e : Fin 2 → M0.V => M0.mem (e 0) (e 1)) :=
  ⟨Semiformula.Operator.Mem.mem.operator ![#0, #1], fun _ => Iff.rfl⟩

lemma vec2 {V : Type} (e : Fin 2 → V) : e = ![e 0, e 1] := by funext i; fin_cases i <;> rfl
lemma vec3 {V : Type} (e : Fin 3 → V) : e = ![e 0, e 1, e 2] := by funext i; fin_cases i <;> rfl

lemma Dfn.ltBase : Dfn M0 (fun e : Fin 2 → M0.V => intLtV M0 (e 0) (e 1)) :=
  ⟨intLtFormula, fun e => by rw [vec2 e]; exact ev_intLt M0 _ _⟩

lemma Dfn.kpairBase : Dfn M0 (fun e : Fin 3 → M0.V => e 0 = kpairV M0 (e 1) (e 2)) :=
  ⟨SetTheory.kpair.dfn, fun e => by rw [vec3 e]; exact ev_kpair M0 _ _ _⟩

lemma Dfn.valueBase : Dfn M0 (fun e : Fin 3 → M0.V => e 0 = zfcAppV M0 (e 1) (e 2)) :=
  ⟨SetTheory.value.dfn, fun e => by rw [vec3 e]; exact ev_value M0 _ _ _⟩

lemma DFun.var {m : ℕ} (i : Fin m) : DFun M0 (fun e : Fin m → M0.V => e i) :=
  Dfn.eqBase.sub ![0, i.succ]

lemma DFun.cst {m : ℕ} {Ψ : SetTheorySemisentence 1} {c : M0.V} (h : DefinesConst M0 Ψ c) :
    DFun M0 (fun _ : Fin m → M0.V => c) :=
  Dfn.sub (k := 1) (P := fun e => e 0 = c)
    ⟨Ψ, fun e => by
      have he : e = ![e 0] := by funext i; fin_cases i; rfl
      rw [he]; exact h _⟩ fun _ => 0

lemma DFun.int {m : ℕ} : DFun M0 (fun _ : Fin m → M0.V => intSetV M0) := DFun.cst (dc_integers M0)

lemma Dfn.eq {m : ℕ} {f g : (Fin m → M0.V) → M0.V} (hf : DFun M0 f) (hg : DFun M0 g) :
    Dfn M0 (fun e => f e = g e) := Dfn.comp2 (R := fun x y => x = y) Dfn.eqBase hf hg
lemma Dfn.mem {m : ℕ} {f g : (Fin m → M0.V) → M0.V} (hf : DFun M0 f) (hg : DFun M0 g) :
    Dfn M0 (fun e => M0.mem (f e) (g e)) := Dfn.comp2 (R := fun x y => M0.mem x y) Dfn.memBase hf hg
lemma Dfn.lt {m : ℕ} {f g : (Fin m → M0.V) → M0.V} (hf : DFun M0 f) (hg : DFun M0 g) :
    Dfn M0 (fun e => intLtV M0 (f e) (g e)) := Dfn.comp2 (R := fun x y => intLtV M0 x y) Dfn.ltBase hf hg
lemma DFun.kpair {m : ℕ} {f g : (Fin m → M0.V) → M0.V} (hf : DFun M0 f) (hg : DFun M0 g) :
    DFun M0 (fun e => kpairV M0 (f e) (g e)) := DFun.comp2 (F := kpairV M0) Dfn.kpairBase hf hg
lemma DFun.app {m : ℕ} {f g : (Fin m → M0.V) → M0.V} (hf : DFun M0 f) (hg : DFun M0 g) :
    DFun M0 (fun e => zfcAppV M0 (f e) (g e)) := DFun.comp2 (F := zfcAppV M0) Dfn.valueBase hf hg
end Definability

/- Integers of the model as a type with the successor as a permutation; `Sh c y x` means `y = x + c`. -/
section Shift

variable (M0 : ZFCModel)

abbrev ZZ := {x : M0.V // M0.mem x (intSetV M0)}

noncomputable def sE : Equiv.Perm (ZZ M0) where
  toFun x := ⟨intSuccV M0 x.1, intSuccV_mem M0 x.2⟩
  invFun x := ⟨intPredV M0 x.1, intPredV_mem M0 x.2⟩
  left_inv x := Subtype.ext (intPredV_intSuccV M0 x.2)
  right_inv x := Subtype.ext (intSuccV_intPredV M0 x.2)

def Sh (c : ℤ) (y x : M0.V) : Prop := ∃ (hy : M0.mem y (intSetV M0)) (hx : M0.mem x (intSetV M0)),
  (⟨y, hy⟩ : ZZ M0) = (sE M0 ^ c) ⟨x, hx⟩

variable {M0}

lemma Sh.memL {c : ℤ} {y x : M0.V} (h : Sh M0 c y x) : M0.mem y (intSetV M0) := h.1
lemma Sh.memR {c : ℤ} {y x : M0.V} (h : Sh M0 c y x) : M0.mem x (intSetV M0) := h.2.1

lemma Sh.zero {x : M0.V} (hx : M0.mem x (intSetV M0)) : Sh M0 0 x x := ⟨hx, hx, by simp⟩

lemma Sh.trans {c d : ℤ} {x y z : M0.V} (h : Sh M0 c y x) (g : Sh M0 d z y) : Sh M0 (c + d) z x := by
  obtain ⟨hy, hx, e⟩ := h; obtain ⟨hz, hy', e'⟩ := g
  exact ⟨hz, hx, by rw [e', e, add_comm, zpow_add, Equiv.Perm.mul_apply]⟩

lemma Sh.symm {c : ℤ} {x y : M0.V} (h : Sh M0 c y x) : Sh M0 (-c) x y := by
  obtain ⟨hy, hx, e⟩ := h
  exact ⟨hx, hy, by rw [e, ← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩

lemma Sh.exists (c : ℤ) {x : M0.V} (hx : M0.mem x (intSetV M0)) : ∃ y, Sh M0 c y x :=
  ⟨((sE M0 ^ c) ⟨x, hx⟩).1, ((sE M0 ^ c) ⟨x, hx⟩).2, hx, rfl⟩

lemma Sh.unique {c : ℤ} {x y z : M0.V} (h : Sh M0 c y x) (g : Sh M0 c z x) : y = z := by
  obtain ⟨hy, hx, e⟩ := h; obtain ⟨hz, _, e'⟩ := g
  exact congrArg Subtype.val (e.trans e'.symm)

lemma sh_one {y x : M0.V} (hx : M0.mem x (intSetV M0)) : Sh M0 1 y x ↔ y = intSuccV M0 x := by
  constructor
  · rintro ⟨_, _, e⟩
    rw [zpow_one] at e
    exact congrArg Subtype.val e
  · rintro rfl
    exact ⟨intSuccV_mem M0 hx, hx, by rw [zpow_one]; rfl⟩

lemma Dfn.shOne : Dfn M0 (fun e : Fin 2 → M0.V => Sh M0 1 (e 0) (e 1)) := by
  have h : Dfn M0 (fun e : Fin 2 → M0.V => mEv M0 ![e 0, e 1] Constant14.integerSucc.dfn) :=
    ⟨Constant14.integerSucc.dfn, fun e =>
      iff_of_eq (congrArg (fun x => mEv M0 x Constant14.integerSucc.dfn) (vec2 e))⟩
  refine (Dfn.and (Dfn.mem (DFun.var 1) DFun.int) h).congr fun e => ?_
  constructor
  · rintro ⟨hx, hs⟩
    exact (sh_one hx).mpr ((ev_integerSucc_iff M0 hx _).mp hs)
  · intro hs
    exact ⟨hs.memR, (ev_integerSucc_iff M0 hs.memR _).mpr ((sh_one hs.memR).mp hs)⟩

lemma Dfn.shBase (c : ℤ) : Dfn M0 (fun e : Fin 2 → M0.V => Sh M0 c (e 0) (e 1)) := by
  induction c using Int.induction_on with
  | zero =>
    refine (Dfn.and (Dfn.mem (DFun.var 1) DFun.int) (Dfn.eq (DFun.var 0) (DFun.var 1))).congr fun e => ?_
    constructor
    · rintro ⟨h, e'⟩; rw [e']; exact Sh.zero h
    · intro h; exact ⟨h.memR, h.unique (Sh.zero h.memR)⟩
  | succ i ih =>
    refine (Dfn.ex (P := fun w (e : Fin 2 → M0.V) => Sh M0 i w (e 1) ∧ Sh M0 1 (e 0) w)
      (Dfn.and (ih.sub ![0, 2]) (Dfn.shOne.sub ![1, 0]))).congr fun e => ?_
    constructor
    · rintro ⟨w, h, g⟩; exact h.trans g
    · intro h
      obtain ⟨w, hw⟩ := Sh.exists (i : ℤ) h.memR
      exact ⟨w, hw, by have := hw.symm.trans h; simpa using this⟩
  | pred i ih =>
    refine (Dfn.ex (P := fun w (e : Fin 2 → M0.V) => Sh M0 (-i) w (e 1) ∧ Sh M0 1 w (e 0))
      (Dfn.and (ih.sub ![0, 2]) (Dfn.shOne.sub ![0, 1]))).congr fun e => ?_
    constructor
    · rintro ⟨w, h, g⟩; exact h.trans g.symm
    · intro h
      obtain ⟨w, hw⟩ := Sh.exists (-(i : ℤ)) h.memR
      refine ⟨w, hw, ?_⟩
      have := h.symm.trans hw
      have e' : -(-(i : ℤ) - 1) + -(i : ℤ) = 1 := by ring
      rwa [e'] at this

lemma Dfn.sh {m : ℕ} (c : ℤ) {f g : (Fin m → M0.V) → M0.V} (hf : DFun M0 f) (hg : DFun M0 g) :
    Dfn M0 (fun e => Sh M0 c (f e) (g e)) := Dfn.comp2 (R := fun x y => Sh M0 c x y) (Dfn.shBase c) hf hg

end Shift

end C14W
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2
open scoped Classical

namespace C14W

/- Order facts for shifts. -/
section Order

variable {M0 : ZFCModel}

lemma le_step {u v u' v' : M0.V} (h : intLeV M0 u v) (hu : Sh M0 1 u' u) (hv : Sh M0 1 v' v) :
    intLeV M0 u' v' := by
  have eu := (sh_one hu.memR).mp hu
  have ev := (sh_one hv.memR).mp hv
  rcases h with rfl | h
  · exact Or.inl (hu.unique hv)
  · subst eu ev
    have h1 := (intLtV_iff_intLeV_intSuccV M0 hu.memR hv.memR).mp h
    have h2 := intLtV_self_intSuccV M0 hv.memR
    rcases h1 with h1 | h1
    · rw [h1]; exact Or.inr h2
    · exact Or.inr (intLtV_trans M0 hu.memL hv.memR hv.memL h1 h2)

lemma lt_step {u v u' v' : M0.V} (h : intLtV M0 u v) (hu : Sh M0 1 u' u) (hv : Sh M0 1 v' v) :
    intLtV M0 u' v' := by
  rcases le_step (Or.inr h) hu hv with e | e
  · subst e
    exact absurd ((hu.symm).unique hv.symm ▸ h) (intLtV_irrefl M0 _)
  · exact e

lemma le_step_back {u v u' v' : M0.V} (h : intLeV M0 u v) (hu : Sh M0 1 u u') (hv : Sh M0 1 v v') :
    intLeV M0 u' v' := by
  rcases intLtV_trichotomy M0 hu.memR hv.memR with g | g | g
  · exact Or.inr g
  · exact Or.inl g
  · have g' := lt_step g hv hu
    rcases h with rfl | h
    · exact absurd g' (intLtV_irrefl M0 _)
    · exact (intLtV_asymm M0 h g').elim

lemma le_shift (c : ℤ) : ∀ {u v u' v' : M0.V}, intLeV M0 u v → Sh M0 c u' u → Sh M0 c v' v →
    intLeV M0 u' v' := by
  induction c using Int.induction_on with
  | zero =>
    intro u v u' v' h hu hv
    rw [hu.unique (Sh.zero hu.memR), hv.unique (Sh.zero hv.memR)]; exact h
  | succ i ih =>
    intro u v u' v' h hu hv
    obtain ⟨a, ha⟩ := Sh.exists (i : ℤ) hu.memR
    obtain ⟨b, hb⟩ := Sh.exists (i : ℤ) hv.memR
    exact le_step (ih h ha hb) (by simpa using ha.symm.trans hu) (by simpa using hb.symm.trans hv)
  | pred i ih =>
    intro u v u' v' h hu hv
    obtain ⟨a, ha⟩ := Sh.exists (-(i : ℤ)) hu.memR
    obtain ⟨b, hb⟩ := Sh.exists (-(i : ℤ)) hv.memR
    have e : -(-(i : ℤ) - 1) + -(i : ℤ) = 1 := by ring
    exact le_step_back (ih h ha hb) (e ▸ hu.symm.trans ha) (e ▸ hv.symm.trans hb)

lemma le_trans' {u v w : M0.V} (hu : M0.mem u (intSetV M0)) (hv : M0.mem v (intSetV M0))
    (hw : M0.mem w (intSetV M0)) (h : intLeV M0 u v) (g : intLeV M0 v w) : intLeV M0 u w := by
  rcases h with rfl | h
  · exact g
  · rcases g with rfl | g
    · exact Or.inr h
    · exact Or.inr (intLtV_trans M0 hu hv hw h g)

lemma le_of_nat (k : ℕ) : ∀ {u v : M0.V}, Sh M0 (k : ℤ) v u → intLeV M0 u v := by
  induction k with
  | zero => intro u v h; exact Or.inl (Sh.unique (Sh.zero h.memR) (by simpa using h))
  | succ k ih =>
    intro u v h
    obtain ⟨w, hw⟩ := Sh.exists (k : ℤ) h.memR
    have h1 : Sh M0 1 v w := by have := hw.symm.trans h; simpa using this
    have h2 : intLtV M0 w v := by rw [(sh_one h1.memR).mp h1]; exact intLtV_self_intSuccV M0 h1.memR
    exact le_trans' h.memR hw.memL h.memL (ih hw) (Or.inr h2)

/-- `lo ≤ X - Y ≤ hi`, where `none` means no bound. -/
def Btw (M0 : ZFCModel) (I : Option ℤ × Option ℤ) (X Y : M0.V) : Prop :=
  (∀ c, I.1 = some c → ∃ W, Sh M0 c W Y ∧ intLeV M0 W X) ∧
  (∀ c, I.2 = some c → ∃ W, Sh M0 c W Y ∧ intLeV M0 X W)

lemma Btw.shift {I : Option ℤ × Option ℤ} {X Y X' Y' : M0.V} {α β : ℤ} (h : Btw M0 I X Y)
    (hX : Sh M0 α X' X) (hY : Sh M0 β Y' Y) :
    Btw M0 (I.1.map (· + (α - β)), I.2.map (· + (α - β))) X' Y' := by
  constructor
  · intro c hc
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨W, hW, hle⟩ := h.1 c0 h0
    obtain ⟨W', hW'⟩ := Sh.exists α hW.memL
    refine ⟨W', ?_, le_shift α hle hW' hX⟩
    have := (hY.symm.trans hW).trans hW'
    rwa [show -β + c0 + α = c0 + (α - β) by ring] at this
  · intro c hc
    obtain ⟨c0, h0, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨W, hW, hle⟩ := h.2 c0 h0
    obtain ⟨W', hW'⟩ := Sh.exists α hW.memL
    refine ⟨W', ?_, le_shift α hle hX hW'⟩
    have := (hY.symm.trans hW).trans hW'
    rwa [show -β + c0 + α = c0 + (α - β) by ring] at this

def loLe : Option ℤ → Option ℤ → Bool
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (a ≤ b)

def hiLe : Option ℤ → Option ℤ → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

lemma Btw.weaken {I J : Option ℤ × Option ℤ} {X Y : M0.V} (h : Btw M0 I X Y)
    (hY : M0.mem Y (intSetV M0)) (hlo : loLe J.1 I.1 = true) (hhi : hiLe I.2 J.2 = true)
    (hX : M0.mem X (intSetV M0)) : Btw M0 J X Y := by
  obtain ⟨i1, i2⟩ := I; obtain ⟨j1, j2⟩ := J
  constructor
  · rintro c rfl
    cases i1 with
    | none => simp [loLe] at hlo
    | some b =>
      have hcb : c ≤ b := by simpa [loLe] using hlo
      obtain ⟨W, hW, hle⟩ := h.1 b rfl
      obtain ⟨W', hW'⟩ := Sh.exists c hY
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hcb)
      have h1 := hW'.symm.trans hW
      rw [show -c + b = (k : ℤ) by rw [← hk]; ring] at h1
      exact ⟨W', hW', le_trans' hW'.memL hW.memL hX (le_of_nat k h1) hle⟩
  · rintro c rfl
    cases i2 with
    | none => simp [hiLe] at hhi
    | some b =>
      have hcb : b ≤ c := by simpa [hiLe] using hhi
      obtain ⟨W, hW, hle⟩ := h.2 b rfl
      obtain ⟨W', hW'⟩ := Sh.exists c hY
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hcb)
      have h1 := hW.symm.trans hW'
      rw [show -b + c = (k : ℤ) by rw [← hk]; ring] at h1
      exact ⟨W', hW', le_trans' hX hW.memL hW'.memL hle (le_of_nat k h1)⟩

end Order

/- Certificates: two weighted automata, one per half tape, and an interval for the weight difference. -/

structure WAut where
  extra : ℕ
  tab : ℕ → ℕ → ℕ
  wt : ℕ → ℕ → ℤ

abbrev WAut.size (D : WAut) : ℕ := D.extra + 1

def WAut.next (D : WAut) (a : Fin 2) (l : Fin D.size) : Fin D.size :=
  ⟨D.tab a.val l.val % D.size, Nat.mod_lt _ (Nat.succ_pos _)⟩

def WAut.w (D : WAut) (a : Fin 2) (l : Fin D.size) : ℤ := D.wt a.val l.val

abbrev Ival := Option ℤ × Option ℤ

structure WCert (n : ℕ) where
  L : WAut
  R : WAut
  acc : ℕ → ℕ → ℕ → ℕ → Option Ival

def WCert.at (C : WCert n) (q : Fin n) (a : Fin 2) (l : Fin C.L.size) (r : Fin C.R.size) : Option Ival :=
  C.acc q.val a.val l.val r.val

end C14W
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel}

/- Part 1: predicates on tuples of sets, definable with parameters. -/

def Dp {m : ℕ} (P : (Fin m → M0.V) → Prop) : Prop :=
  ∃ (φ : SetTheorySemiproposition m) (ε : ℕ → M0.V), ∀ e, evalM M0.mem e ε φ ↔ P e

lemma eval_fvarMap {m : ℕ} (φ : SetTheorySemiproposition m) (f : ℕ → ℕ) (e : Fin m → M0.V) (ε : ℕ → M0.V) :
    evalM M0.mem e ε (fvarMap f ▹ φ) ↔ evalM M0.mem e (fun k => ε (f k)) φ :=
  evalRaw_rew Eq M0.mem e ε (fvarMap f) φ

lemma Dp.join {m k : ℕ} {P : (Fin m → M0.V) → Prop} {Q : (Fin k → M0.V) → Prop} (h : Dp P) (g : Dp Q) :
    ∃ (φ : SetTheorySemiproposition m) (ψ : SetTheorySemiproposition k) (ε : ℕ → M0.V),
      (∀ e, evalM M0.mem e ε φ ↔ P e) ∧ ∀ e, evalM M0.mem e ε ψ ↔ Q e := by
  obtain ⟨φ, ε, hφ⟩ := h; obtain ⟨ψ, δ, hψ⟩ := g
  refine ⟨fvarMap (fun k => 2 * k) ▹ φ, fvarMap (fun k => 2 * k + 1) ▹ ψ,
    fun k => if k % 2 = 0 then ε (k / 2) else δ (k / 2), fun e => ?_, fun e => ?_⟩
  · refine (eval_fvarMap φ _ e _).trans (Iff.trans ?_ (hφ e))
    refine evalRaw_congr Eq M0.mem φ rfl (funext fun k => ?_)
    simp
  · refine (eval_fvarMap ψ _ e _).trans (Iff.trans ?_ (hψ e))
    refine evalRaw_congr Eq M0.mem ψ rfl (funext fun k => ?_)
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2]

lemma Dp.congr {m : ℕ} {P Q : (Fin m → M0.V) → Prop} (h : Dp P) (hpq : ∀ e, P e ↔ Q e) : Dp Q := by
  obtain ⟨φ, ε, hφ⟩ := h
  exact ⟨φ, ε, fun e => (hφ e).trans (hpq e)⟩

lemma Dp.ofDfn {m : ℕ} {P : (Fin m → M0.V) → Prop} (h : Dfn M0 P) : Dp P := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨Rewriting.emb φ, fun _ => emptyV M0, fun e => (evalM_emb _ _ _).trans (hφ e)⟩

lemma Dp.and {m : ℕ} {P Q : (Fin m → M0.V) → Prop} (h : Dp P) (g : Dp Q) : Dp (fun e => P e ∧ Q e) := by
  obtain ⟨φ, ψ, ε, h1, h2⟩ := h.join g
  exact ⟨φ ⋏ ψ, ε, fun e => and_congr (h1 e) (h2 e)⟩

lemma Dp.or {m : ℕ} {P Q : (Fin m → M0.V) → Prop} (h : Dp P) (g : Dp Q) : Dp (fun e => P e ∨ Q e) := by
  obtain ⟨φ, ψ, ε, h1, h2⟩ := h.join g
  exact ⟨φ ⋎ ψ, ε, fun e => or_congr (h1 e) (h2 e)⟩

lemma Dp.not {m : ℕ} {P : (Fin m → M0.V) → Prop} (h : Dp P) : Dp (fun e => ¬ P e) := by
  obtain ⟨φ, ε, hφ⟩ := h
  exact ⟨∼φ, ε, fun e => (evalM_not e ε φ).trans (not_congr (hφ e))⟩

lemma Dp.ex {m : ℕ} {R : (Fin (m + 1) → M0.V) → Prop} (h : Dp R) : Dp (fun e : Fin m → M0.V => ∃ x, R (x :> e)) := by
  obtain ⟨φ, ε, hφ⟩ := h
  exact ⟨∃¹ φ, ε, fun e => (evalM_exs e ε φ).trans (exists_congr fun x => hφ (x :> e))⟩

lemma Dp.sub {k m : ℕ} {P : (Fin k → M0.V) → Prop} (h : Dp P) (ρ : Fin k → Fin m) : Dp (fun e => P (fun i => e (ρ i))) := by
  obtain ⟨φ, ε, hφ⟩ := h
  exact ⟨φ ⇜ (fun i => (#(ρ i) : Semiterm ℒₛₑₜ ℕ m)), ε, fun e => (evalM_subst e ε _ φ).trans (hφ _)⟩

lemma Dp.eqc {m : ℕ} (i : Fin m) (c : M0.V) : Dp (fun e => e i = c) :=
  ⟨op(=).operator ![#i, &0], fun _ => c, fun _ => Iff.rfl⟩

lemma Dp.memc {m : ℕ} (i : Fin m) (c : M0.V) : Dp (fun e => M0.mem (e i) c) :=
  ⟨Semiformula.Operator.Mem.mem.operator ![#i, &0], fun _ => c, fun _ => Iff.rfl⟩

lemma Dp.eqv {m : ℕ} (i j : Fin m) : Dp (M0 := M0) (fun e => e i = e j) :=
  ⟨op(=).operator ![#i, #j], fun _ => emptyV M0, fun _ => Iff.rfl⟩

lemma Dp.kp {m : ℕ} (i j k : Fin m) : Dp (M0 := M0) (fun e => e i = kpairV M0 (e j) (e k)) :=
  (Dp.ofDfn (Dfn.kpairBase (M0 := M0))).sub ![i, j, k]

lemma Dp.ap {m : ℕ} (i j k : Fin m) : Dp (M0 := M0) (fun e => e i = zfcAppV M0 (e j) (e k)) :=
  (Dp.ofDfn (Dfn.valueBase (M0 := M0))).sub ![i, j, k]

lemma sep_dp (X : M0.V) {P : (Fin 1 → M0.V) → Prop} (h : Dp P) : ∃ A : M0.V, ∀ z, M0.mem z A ↔ M0.mem z X ∧ P ![z] := by
  obtain ⟨φ, ε, hφ⟩ := h
  obtain ⟨A, hA⟩ := sepV M0 X φ ε
  exact ⟨A, fun z => (hA z).trans (and_congr Iff.rfl (hφ ![z]))⟩

/- Part 2: types represented by a set of the model. -/

class Rep (M0 : ZFCModel) (α : Type) where
  dom : M0.V
  toV : α → M0.V
  inj : ∀ {a b : α}, toV a = toV b → a = b
  mem_dom : ∀ v, M0.mem v dom ↔ ∃ a, toV a = v

export Rep (toV)

variable {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

lemma toV_mem (a : α) : M0.mem (toV a : M0.V) (Rep.dom α) := (Rep.mem_dom _).mpr ⟨a, rfl⟩

noncomputable instance instRepProd : Rep M0 (α × β) where
  dom := prodV M0 (Rep.dom α) (Rep.dom β)
  toV p := kpairV M0 (toV p.1) (toV p.2)
  inj h := Prod.ext (Rep.inj (kpairV_inj M0 h).1) (Rep.inj (kpairV_inj M0 h).2)
  mem_dom v := by
    rw [mem_prodV]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := (Rep.mem_dom _).mp hx
      obtain ⟨b, rfl⟩ := (Rep.mem_dom _).mp hy
      exact ⟨(a, b), rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, toV_mem p.1, _, toV_mem p.2, rfl⟩

noncomputable instance instRepFin (k : ℕ) : Rep M0 (Fin k) where
  dom := vnNatV M0 k
  toV i := vnNatV M0 i.val
  inj h := Fin.ext (vnNatV_inj M0 h)
  mem_dom v := by
    rw [mem_vnNatV_iff]
    exact ⟨fun ⟨c, hc, h⟩ => ⟨⟨c, hc⟩, h.symm⟩, fun ⟨i, h⟩ => ⟨i.val, i.isLt, h.symm⟩⟩

variable (M0) in
/-- definable predicates (parameters allowed) -/
def Def (P : α → Prop) : Prop := Dp (M0 := M0) (m := 1) (fun e => ∃ a : α, toV a = e 0 ∧ P a)

variable (M0) in
/-- definable functions -/
def DefF (f : α → β) : Prop := Dp (M0 := M0) (m := 2) (fun e => ∃ a : α, toV a = e 1 ∧ toV (f a) = e 0)

lemma Def.congr {P Q : α → Prop} (h : Def M0 P) (hpq : ∀ a, P a ↔ Q a) : Def M0 Q :=
  Dp.congr h fun _ => exists_congr fun a => and_congr Iff.rfl (hpq a)

lemma Def.and {P Q : α → Prop} (h : Def M0 P) (g : Def M0 Q) : Def M0 (fun a => P a ∧ Q a) :=
  (Dp.and h g).congr fun e => by
    constructor
    · rintro ⟨⟨a, h1, h2⟩, b, h3, h4⟩
      obtain rfl : a = b := Rep.inj (h1.trans h3.symm)
      exact ⟨a, h1, h2, h4⟩
    · rintro ⟨a, h1, h2, h3⟩; exact ⟨⟨a, h1, h2⟩, a, h1, h3⟩

lemma Def.not {P : α → Prop} (h : Def M0 P) : Def M0 (fun a => ¬ P a) :=
  (Dp.and (Dp.memc 0 (Rep.dom α)) (Dp.not h)).congr fun e => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha⟩ := (Rep.mem_dom _).mp h1
      exact ⟨a, ha, fun h => h2 ⟨a, ha, h⟩⟩
    · rintro ⟨a, h1, h2⟩
      refine ⟨h1 ▸ toV_mem a, ?_⟩
      rintro ⟨b, h3, h4⟩
      obtain rfl : a = b := Rep.inj (h1.trans h3.symm)
      exact h2 h4

lemma Def.or {P Q : α → Prop} (h : Def M0 P) (g : Def M0 Q) : Def M0 (fun a => P a ∨ Q a) :=
  (h.not.and g.not).not.congr fun a => by tauto

lemma Def.imp {P Q : α → Prop} (h : Def M0 P) (g : Def M0 Q) : Def M0 (fun a => P a → Q a) :=
  (h.not.or g).congr fun a => by tauto

lemma Def.true : Def M0 (fun _ : α => True) :=
  (Dp.memc 0 (Rep.dom α)).congr fun e => by simp [Rep.mem_dom]

lemma Def.const (p : Prop) : Def M0 (fun _ : α => p) := by
  by_cases h : p
  · exact Def.true.congr fun _ => iff_of_true trivial h
  · exact (Def.true.not).congr fun _ => iff_of_false (fun h => h trivial) h

lemma Def.ex {P : α → β → Prop} (h : Def M0 (fun p : α × β => P p.1 p.2)) : Def M0 (fun a => ∃ b, P a b) := by
  have h1 := (Dp.kp (M0 := M0) (m := 3) 0 2 1).and (Dp.sub h (m := 3) fun _ => 0)
  refine h1.ex.ex.congr fun e => ?_
  constructor
  · rintro ⟨y, w, (hw : w = kpairV M0 (e 0) y), ⟨a, b⟩, (hp : kpairV M0 (toV a) (toV b) = w), hP⟩
    exact ⟨a, (kpairV_inj M0 (hp.trans hw)).1, b, hP⟩
  · rintro ⟨a, ha, b, hP⟩
    exact ⟨toV b, toV (a, b), congrArg (kpairV M0 · (toV b)) ha, (a, b), rfl, hP⟩

lemma Def.all {P : α → β → Prop} (h : Def M0 (fun p : α × β => P p.1 p.2)) : Def M0 (fun a => ∀ b, P a b) :=
  (Def.ex (P := fun a b => ¬ P a b) h.not).not.congr fun a => by push Not; rfl

lemma Def.comp {P : β → Prop} {f : α → β} (h : Def M0 P) (hf : DefF M0 f) : Def M0 (fun a => P (f a)) := by
  refine ((Dp.sub hf (m := 2) ![0, 1]).and (Dp.sub h (m := 2) fun _ => 0)).ex.congr fun e => ?_
  constructor
  · rintro ⟨y, ⟨a, (h1 : toV a = e 0), (h2 : toV (f a) = y)⟩, b, (h3 : toV b = y), hP⟩
    obtain rfl : f a = b := Rep.inj (h2.trans h3.symm)
    exact ⟨a, h1, hP⟩
  · rintro ⟨a, h1, hP⟩
    exact ⟨toV (f a), ⟨a, h1, rfl⟩, f a, rfl, hP⟩

lemma DefF.congr {f g : α → β} (h : DefF M0 f) (hfg : ∀ a, f a = g a) : DefF M0 g := by
  obtain rfl : f = g := funext hfg
  exact h

lemma DefF.id : DefF M0 (fun a : α => a) :=
  ((Dp.eqv 1 0).and (Dp.memc 1 (Rep.dom α))).congr fun e => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha⟩ := (Rep.mem_dom _).mp h2
      exact ⟨a, ha, ha.trans h1⟩
    · rintro ⟨a, h1, h2⟩; exact ⟨h1.symm.trans h2, h1 ▸ toV_mem a⟩

lemma DefF.const (b : β) : DefF M0 (fun _ : α => b) :=
  ((Dp.eqc 0 (toV b)).and (Dp.memc 1 (Rep.dom α))).congr fun e => by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨a, ha⟩ := (Rep.mem_dom _).mp h2
      exact ⟨a, ha, h1.symm⟩
    · rintro ⟨a, h1, h2⟩; exact ⟨h2.symm, h1 ▸ toV_mem a⟩

lemma DefF.comp {g : β → γ} {f : α → β} (hg : DefF M0 g) (hf : DefF M0 f) : DefF M0 (fun a => g (f a)) := by
  refine ((Dp.sub hf (m := 3) ![0, 2]).and (Dp.sub hg (m := 3) ![1, 0])).ex.congr fun e => ?_
  constructor
  · rintro ⟨y, ⟨a, (h1 : toV a = e 1), (h2 : toV (f a) = y)⟩, b, (h3 : toV b = y), (h4 : toV (g b) = e 0)⟩
    obtain rfl : f a = b := Rep.inj (h2.trans h3.symm)
    exact ⟨a, h1, h4⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨toV (f a), ⟨a, h1, rfl⟩, f a, rfl, h2⟩

lemma DefF.pair {f : α → β} {g : α → γ} (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun a => (f a, g a)) := by
  refine ((Dp.kp (M0 := M0) (m := 4) 2 1 0).and ((Dp.sub hf (m := 4) ![1, 3]).and (Dp.sub hg (m := 4) ![0, 3]))).ex.ex.congr fun e => ?_
  constructor
  · rintro ⟨y, z, (h0 : e 0 = kpairV M0 y z), ⟨a, (h1 : toV a = e 1), (h2 : toV (f a) = y)⟩, b, (h3 : toV b = e 1), (h4 : toV (g b) = z)⟩
    obtain rfl : a = b := Rep.inj (h1.trans h3.symm)
    exact ⟨a, h1, by rw [h0, ← h2, ← h4]; rfl⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨toV (f a), toV (g a), h2.symm, ⟨a, h1, rfl⟩, a, h1, rfl⟩

lemma DefF.fst : DefF M0 (fun p : α × β => p.1) := by
  refine ((Dp.kp (M0 := M0) (m := 3) 2 1 0).and ((Dp.memc 1 (Rep.dom α)).and (Dp.memc 0 (Rep.dom β)))).ex.congr fun e => ?_
  constructor
  · rintro ⟨y, (h0 : e 1 = kpairV M0 (e 0) y), (h1 : M0.mem (e 0) _), (h2 : M0.mem y _)⟩
    obtain ⟨a, ha⟩ := (Rep.mem_dom _).mp h1
    obtain ⟨b, hb⟩ := (Rep.mem_dom _).mp h2
    exact ⟨(a, b), by rw [h0, ← ha, ← hb]; rfl, ha⟩
  · rintro ⟨⟨a, b⟩, h1, h2⟩
    refine ⟨toV b, h1.symm.trans (congrArg (kpairV M0 · (toV b)) h2), ?_, toV_mem b⟩
    change M0.mem (e 0) _
    rw [← h2]; exact toV_mem a

lemma DefF.snd : DefF M0 (fun p : α × β => p.2) := by
  refine ((Dp.kp (M0 := M0) (m := 3) 2 0 1).and ((Dp.memc 0 (Rep.dom α)).and (Dp.memc 1 (Rep.dom β)))).ex.congr fun e => ?_
  constructor
  · rintro ⟨y, (h0 : e 1 = kpairV M0 y (e 0)), (h1 : M0.mem y _), (h2 : M0.mem (e 0) _)⟩
    obtain ⟨a, ha⟩ := (Rep.mem_dom _).mp h1
    obtain ⟨b, hb⟩ := (Rep.mem_dom _).mp h2
    exact ⟨(a, b), by rw [h0, ← ha, ← hb]; rfl, hb⟩
  · rintro ⟨⟨a, b⟩, h1, h2⟩
    refine ⟨toV a, h1.symm.trans (congrArg (kpairV M0 (toV a) ·) h2), toV_mem a, ?_⟩
    change M0.mem (e 0) _
    rw [← h2]; exact toV_mem b

lemma Def.eq {f g : α → β} (hf : DefF M0 f) (hg : DefF M0 g) : Def M0 (fun a => f a = g a) := by
  refine ((Dp.sub hf (m := 2) ![0, 1]).and (Dp.sub hg (m := 2) ![0, 1])).ex.congr fun e => ?_
  constructor
  · rintro ⟨y, ⟨a, (h1 : toV a = e 0), (h2 : toV (f a) = y)⟩, b, (h3 : toV b = e 0), (h4 : toV (g b) = y)⟩
    obtain rfl : a = b := Rep.inj (h1.trans h3.symm)
    exact ⟨a, h1, Rep.inj (h2.trans h4.symm)⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨toV (f a), ⟨a, h1, rfl⟩, a, h1, congrArg toV h2.symm⟩

/-- a function with a definable graph is definable -/
lemma DefF.of_graph {f : α → β} (h : Def M0 (fun p : α × β => p.2 = f p.1)) : DefF M0 f := by
  refine ((Dp.kp (M0 := M0) (m := 3) 0 2 1).and (Dp.sub h (m := 3) fun _ => 0)).ex.congr fun e => ?_
  constructor
  · rintro ⟨w, (hw : w = kpairV M0 (e 1) (e 0)), ⟨a, b⟩, (hp : kpairV M0 (toV a) (toV b) = w), hP⟩
    obtain ⟨h1, h2⟩ := kpairV_inj M0 (hp.trans hw)
    exact ⟨a, h1, by rw [← h2]; exact congrArg toV hP.symm⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨toV (a, f a), congrArg₂ (kpairV M0) h1 h2, (a, f a), rfl, rfl⟩

lemma Def.fin_all {ι : Type} [Fintype ι] {P : ι → α → Prop} (h : ∀ i, Def M0 (P i)) : Def M0 (fun a => ∀ i, P i a) := by
  have key : ∀ s : Finset ι, Def M0 (fun a => ∀ i ∈ s, P i a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Def.true.congr fun a => by simp
    | insert i s _ ih => exact ((h i).and ih).congr fun a => by simp
  exact (key Finset.univ).congr fun a => by simp

lemma Def.fin_ex {ι : Type} [Fintype ι] {P : ι → α → Prop} (h : ∀ i, Def M0 (P i)) : Def M0 (fun a => ∃ i, P i a) :=
  (Def.fin_all fun i => (h i).not).not.congr fun a => by push Not; rfl

lemma DefF.ite {P : α → Prop} {f g : α → β} (h : Def M0 P) (hf : DefF M0 f) (hg : DefF M0 g) :
    DefF M0 (fun a => if P a then f a else g a) := by
  refine DefF.of_graph ?_
  refine (((h.comp DefF.fst).and (Def.eq DefF.snd (hf.comp DefF.fst))).or
    ((h.comp DefF.fst).not.and (Def.eq DefF.snd (hg.comp DefF.fst)))).congr fun p => ?_
  by_cases hp : P p.1 <;> simp [hp]

/-- every function on a finite type is definable -/
lemma DefF.ofFin {ι : Type} [Fintype ι] [Rep M0 ι] (f : ι → β) : DefF M0 f :=
  DefF.of_graph ((Def.fin_ex fun i => (Def.eq DefF.fst (DefF.const i)).and (Def.eq DefF.snd (DefF.const (f i)))).congr fun p => by
    constructor
    · rintro ⟨i, h1, h2⟩; rw [h1, h2]
    · intro h; exact ⟨p.1, rfl, h⟩)

/- Part 3: functions that belong to the model. -/

variable (M0) in
def IFun (α β : Type) [Rep M0 α] [Rep M0 β] : Type := {f : M0.V // M0.mem f (funsV M0 (Rep.dom α) (Rep.dom β))}

lemma IFun.ex (F : IFun M0 α β) (a : α) : ∃ b : β, toV b = zfcAppV M0 F.1 (toV a) :=
  (Rep.mem_dom _).mp (zfcAppV_mem_codomain M0 F.2 (toV_mem a))

noncomputable def IFun.ap (F : IFun M0 α β) (a : α) : β := (F.ex a).choose

noncomputable instance : CoeFun (IFun M0 α β) (fun _ => α → β) := ⟨IFun.ap⟩

lemma IFun.toV_ap (F : IFun M0 α β) (a : α) : (toV (F a) : M0.V) = zfcAppV M0 F.1 (toV a) := (F.ex a).choose_spec

lemma IFun.ext {F G : IFun M0 α β} (h : ∀ a, F a = G a) : F = G := by
  refine Subtype.ext (funsV_ext M0 F.2 G.2 fun x hx => ?_)
  obtain ⟨a, rfl⟩ := (Rep.mem_dom _).mp hx
  rw [← F.toV_ap, ← G.toV_ap, h a]

noncomputable instance : Rep M0 (IFun M0 α β) where
  dom := funsV M0 (Rep.dom α) (Rep.dom β)
  toV F := F.1
  inj h := Subtype.ext h
  mem_dom v := ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨F, h⟩ => h ▸ F.2⟩

lemma DefF.app {f : γ → IFun M0 α β} {g : γ → α} (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun c => f c (g c)) := by
  refine ((Dp.ap (M0 := M0) (m := 4) 2 1 0).and ((Dp.sub hf (m := 4) ![1, 3]).and (Dp.sub hg (m := 4) ![0, 3]))).ex.ex.congr fun e => ?_
  constructor
  · rintro ⟨y, z, (h0 : e 0 = zfcAppV M0 y z), ⟨a, (h1 : toV a = e 1), (h2 : toV (f a) = y)⟩, b, (h3 : toV b = e 1), (h4 : toV (g b) = z)⟩
    obtain rfl : a = b := Rep.inj (h1.trans h3.symm)
    exact ⟨a, h1, by rw [h0, ← h2, ← h4]; exact IFun.toV_ap _ _⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨toV (f a), toV (g a), h2.symm.trans (IFun.toV_ap _ _), ⟨a, h1, rfl⟩, a, h1, rfl⟩

/-- comprehension: a definable function belongs to the model -/
lemma exists_lam {f : α → β} (hf : DefF M0 f) : ∃ F : IFun M0 α β, ∀ a, F a = f a := by
  obtain ⟨A, hA⟩ := sep_dp (prodV M0 (Rep.dom α) (Rep.dom β))
    ((Dp.kp (M0 := M0) (m := 3) 2 0 1).and (Dp.sub hf (m := 3) ![1, 0])).ex.ex
  have hA' : ∀ x y, M0.mem (kpairV M0 x y) A ↔ ∃ a, toV a = x ∧ toV (f a) = y := by
    intro x y
    rw [hA]
    constructor
    · rintro ⟨-, y', x', (h0 : kpairV M0 x y = kpairV M0 x' y'), a, (h1 : toV a = x'), (h2 : toV (f a) = y')⟩
      obtain ⟨rfl, rfl⟩ := kpairV_inj M0 h0
      exact ⟨a, h1, h2⟩
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨(kpairV_mem_prodV M0).mpr ⟨toV_mem a, toV_mem _⟩, toV (f a), toV a, rfl, a, rfl, rfl⟩
  have hm : M0.mem A (funsV M0 (Rep.dom α) (Rep.dom β)) := by
    refine (mem_funsV M0).mpr ⟨fun p hp => ((hA p).mp hp).1, fun x hx => ?_⟩
    obtain ⟨a, rfl⟩ := (Rep.mem_dom _).mp hx
    refine ⟨toV (f a), (hA' _ _).mpr ⟨a, rfl, rfl⟩, fun y hy => ?_⟩
    obtain ⟨b, h1, h2⟩ := (hA' _ _).mp hy
    rw [← h2, Rep.inj h1]
  let F : IFun M0 α β := ⟨A, hm⟩
  exact ⟨F, fun a => Rep.inj (M0 := M0) ((F.toV_ap a).trans
    (zfcAppV_of_mem_funs M0 hm (toV_mem a) ((hA' _ _).mpr ⟨a, rfl, rfl⟩)))⟩

/-- the internal copy of a definable function; a junk value if it is not definable -/
noncomputable def lam [Nonempty (IFun M0 α β)] (f : α → β) : IFun M0 α β :=
  if h : DefF M0 f then (exists_lam h).choose else Classical.arbitrary _

lemma lam_app [Nonempty (IFun M0 α β)] {f : α → β} (hf : DefF M0 f) (a : α) : lam (M0 := M0) f a = f a := by
  unfold lam; rw [dif_pos hf]; exact (exists_lam hf).choose_spec a

lemma ifun_nonempty (b : β) : Nonempty (IFun M0 α β) := ⟨(exists_lam (DefF.const b)).choose⟩

/-- a function into internal functions is definable if it is definable pointwise -/
lemma DefF.of_pointwise {f : γ → IFun M0 α β} (h : DefF M0 (fun p : γ × α => f p.1 p.2)) : DefF M0 f := by
  refine DefF.of_graph (Def.congr (Def.all (P := fun (p : γ × IFun M0 α β) a => p.2 a = f p.1 a) ?_) fun p => ?_)
  · exact Def.eq (DefF.app (DefF.snd.comp DefF.fst) DefF.snd) (h.comp ((DefF.fst.comp DefF.fst).pair DefF.snd))
  · exact ⟨fun h => IFun.ext h, fun h a => by rw [h]⟩

/-- change one value -/
noncomputable def IFun.upd (F : IFun M0 α β) (a : α) (b : β) : IFun M0 α β :=
  haveI : Nonempty (IFun M0 α β) := ⟨F⟩
  lam (fun x => if x = a then b else F x)

lemma IFun.upd_app (F : IFun M0 α β) (a : α) (b : β) (x : α) : F.upd a b x = if x = a then b else F x := by
  have : Nonempty (IFun M0 α β) := ⟨F⟩
  exact lam_app (DefF.ite (Def.eq DefF.id (DefF.const a)) (DefF.const b) (DefF.app (DefF.const F) DefF.id)) x

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

lemma DefF.fst' {f : γ → α × β} (h : DefF M0 f) : DefF M0 (fun c => (f c).1) := DefF.fst.comp h
lemma DefF.snd' {f : γ → α × β} (h : DefF M0 f) : DefF M0 (fun c => (f c).2) := DefF.snd.comp h

/- Part 4: the integers of the model as an ordered commutative ring. -/

variable (M0) in
def Zi : Type := {x : M0.V // M0.mem x (intSetV M0)}

noncomputable instance : Rep M0 (Zi M0) where
  dom := intSetV M0
  toV x := x.1
  inj h := Subtype.ext h
  mem_dom v := ⟨fun h => ⟨⟨v, h⟩, rfl⟩, fun ⟨F, h⟩ => h ▸ F.2⟩

namespace Zi

def mk (v : M0.V) (h : M0.mem v (intSetV M0)) : Zi M0 := ⟨v, h⟩

noncomputable def sc (x : Zi M0) : Zi M0 := ⟨intSuccV M0 x.1, intSuccV_mem M0 x.2⟩
noncomputable def pd (x : Zi M0) : Zi M0 := ⟨intPredV M0 x.1, intPredV_mem M0 x.2⟩
variable (M0) in
noncomputable def ze : Zi M0 := ⟨encodeIntV M0 0, encodeIntV_mem M0 0⟩

lemma sc_pd (x : Zi M0) : sc (pd x) = x := Subtype.ext (intSuccV_intPredV M0 x.2)
lemma pd_sc (x : Zi M0) : pd (sc x) = x := Subtype.ext (intPredV_intSuccV M0 x.2)

lemma defF_sc {f : γ → Zi M0} (h : DefF M0 f) : DefF M0 (fun c => sc (f c)) := by
  have key : DefF M0 (sc : Zi M0 → Zi M0) := (Dp.ofDfn (Dfn.shOne (M0 := M0))).congr fun e => by
    constructor
    · intro hs; exact ⟨⟨e 1, hs.memR⟩, rfl, ((sh_one hs.memR).mp hs).symm⟩
    · rintro ⟨a, h1, h2⟩
      have ha : M0.mem (e 1) (intSetV M0) := by rw [← h1]; exact a.2
      exact (sh_one ha).mpr (by rw [← h1, ← h2]; rfl)
  exact key.comp h

lemma defF_pd {f : γ → Zi M0} (h : DefF M0 f) : DefF M0 (fun c => pd (f c)) := by
  have key : DefF M0 (pd : Zi M0 → Zi M0) := DefF.of_graph
    ((Def.eq DefF.fst (defF_sc DefF.snd)).congr fun p => by
      constructor
      · intro h; rw [h, pd_sc]
      · intro h; rw [h, sc_pd])
  exact key.comp h

lemma om_ind {P : (Fin 1 → M0.V) → Prop} (hd : Dp P) (h0 : P ![emptyV M0])
    (hs : ∀ y, M0.mem y (vnOmegaV M0) → P ![y] → P ![insertV M0 y y]) (x : M0.V) (hx : M0.mem x (vnOmegaV M0)) : P ![x] := by
  obtain ⟨φ, ε, hφ⟩ := hd
  exact (hφ _).mp (vnOmegaV_ind M0 φ ε ((hφ _).mpr h0) (fun y hy h => (hφ _).mpr (hs y hy ((hφ _).mp h))) x hx)

/-- induction over the integers of the model, for definable predicates only -/
lemma ind {P : Zi M0 → Prop} (hd : Def M0 P) (h0 : P (ze M0)) (hs : ∀ x, P x → P (sc x)) (hp : ∀ x, P x → P (pd x)) :
    ∀ x, P x := by
  obtain ⟨A, hA⟩ := sep_dp (intSetV M0) hd
  have hA' : ∀ x : Zi M0, M0.mem x.1 A ↔ P x := fun x => (hA _).trans
    ⟨fun ⟨_, a, h1, h2⟩ => (Subtype.ext h1 : a = x) ▸ h2, fun h => ⟨x.2, x, rfl, h⟩⟩
  have hD : ∀ c : M0.V, Dp (M0 := M0) (m := 1) (fun e => ∃ c' w, c' = c ∧ w = kpairV M0 c' (e 0) ∧ M0.mem w A) := fun c =>
    ((Dp.eqc (M0 := M0) (m := 3) 1 c).and ((Dp.kp (M0 := M0) (m := 3) 0 1 2).and (Dp.memc (m := 3) 0 A))).ex.ex
  rintro ⟨x, hx⟩
  obtain ⟨a, ha, r, hr, rfl⟩ := (mem_prodV M0).mp hx
  obtain ⟨s, hs2, rfl⟩ := (mem_vnNatV_iff M0).mp ha
  have m2 : ∀ s < 2, ∀ y, M0.mem y (vnOmegaV M0) → M0.mem (kpairV M0 (vnNatV M0 s) y) (intSetV M0) :=
    fun s hs y hy => (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 hs, hy⟩
  have key : ∃ c' w, c' = vnNatV M0 s ∧ w = kpairV M0 c' r ∧ M0.mem w A := by
    refine om_ind (hD (vnNatV M0 s)) ⟨_, _, rfl, rfl, ?_⟩ ?_ r hr
    · interval_cases s
      · exact (hA' (ze M0)).mpr h0
      · have h1 : M0.mem (kpairV M0 (vnNatV M0 1) (emptyV M0)) (intSetV M0) := m2 1 (by decide) _ (vnOmegaV_inductive M0).1
        have h2 : sc (mk _ h1) = ze M0 := Subtype.ext ((ev_integerSucc_iff M0 h1 (encodeIntV M0 0)).mp
          ((ev_integerSucc_of_mem M0 h1 _).mpr (Or.inr ⟨pi1V_kpairV M0 _ _, Or.inl ⟨pi2V_kpairV M0 _ _, rfl⟩⟩))).symm
        have h3 := hp _ h0
        rw [← h2, pd_sc] at h3
        exact (hA' (mk _ h1)).mpr h3
    · rintro y hy ⟨_, _, rfl, rfl, hyA⟩
      refine ⟨_, _, rfl, rfl, ?_⟩
      have hy' := (vnOmegaV_inductive M0).2 y hy
      interval_cases s
      · have h1 := m2 0 (by decide) y hy
        have h2 : (sc ⟨_, h1⟩).1 = kpairV M0 (vnNatV M0 0) (insertV M0 y y) := ((ev_integerSucc_iff M0 h1 _).mp
          ((ev_integerSucc_of_mem M0 h1 _).mpr (Or.inl ⟨pi1V_kpairV M0 _ _, by rw [pi2V_kpairV]⟩))).symm
        change M0.mem (kpairV M0 (vnNatV M0 0) (insertV M0 y y)) A
        rw [← h2]
        exact (hA' _).mpr (hs _ ((hA' ⟨_, h1⟩).mp hyA))
      · have h1 := m2 1 (by decide) y hy
        have h1' := m2 1 (by decide) _ hy'
        have h2 : sc (mk _ h1') = mk _ h1 := Subtype.ext ((ev_integerSucc_iff M0 h1' _).mp
          ((ev_integerSucc_of_mem M0 h1' _).mpr (Or.inr ⟨pi1V_kpairV M0 _ _, Or.inr ⟨y, hy, pi2V_kpairV M0 _ _, rfl⟩⟩))).symm
        have h3 := hp _ ((hA' (mk _ h1)).mp hyA)
        rw [← h2, pd_sc] at h3
        exact (hA' (mk _ h1')).mpr h3
  obtain ⟨_, _, rfl, rfl, h⟩ := key
  exact (hA' ⟨_, hx⟩).mp h

/- order -/

lemma lt_sc (x : Zi M0) : intLtV M0 x.1 (sc x).1 := intLtV_self_intSuccV M0 x.2

noncomputable instance : LinearOrder (Zi M0) where
  le x y := x = y ∨ intLtV M0 x.1 y.1
  lt x y := intLtV M0 x.1 y.1
  le_refl x := Or.inl rfl
  le_trans x y z := by
    rintro (rfl | h) (rfl | g)
    · exact Or.inl rfl
    · exact Or.inr g
    · exact Or.inr h
    · exact Or.inr (intLtV_trans M0 x.2 y.2 z.2 h g)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | g)
      · exact intLtV_irrefl M0 _ h
      · exact intLtV_asymm M0 h g
    · rintro ⟨rfl | h, g⟩
      · exact absurd (Or.inl rfl) g
      · exact h
  le_antisymm x y := by
    rintro (rfl | h) (g | g)
    · rfl
    · rfl
    · exact g.symm
    · exact (intLtV_asymm M0 h g).elim
  le_total x y := by
    rcases intLtV_trichotomy M0 x.2 y.2 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr h)
  toDecidableLE := Classical.decRel _

lemma lt_iff_sc_le {x y : Zi M0} : x < y ↔ sc x ≤ y :=
  (intLtV_iff_intLeV_intSuccV M0 x.2 y.2).trans (or_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩ Iff.rfl)

lemma sc_lt_sc {x y : Zi M0} (h : x < y) : sc x < sc y := lt_of_le_of_lt (lt_iff_sc_le.mp h) (lt_sc y)

lemma pd_lt_pd {x y : Zi M0} (h : x < y) : pd x < pd y := by
  rcases lt_trichotomy (pd x) (pd y) with g | g | g
  · exact g
  · rw [← sc_pd x, ← sc_pd y, g] at h; exact absurd h (lt_irrefl _)
  · have := sc_lt_sc g
    rw [sc_pd, sc_pd] at this
    exact absurd h (lt_asymm this)

lemma def_lt {f g : γ → Zi M0} (hf : DefF M0 f) (hg : DefF M0 g) : Def M0 (fun c => f c < g c) := by
  refine (((Dp.ofDfn (Dfn.ltBase (M0 := M0))).sub (m := 3) ![1, 0]).and
    ((Dp.sub hf (m := 3) ![1, 2]).and (Dp.sub hg (m := 3) ![0, 2]))).ex.ex.congr fun e => ?_
  constructor
  · rintro ⟨y, z, (h0 : intLtV M0 y z), ⟨a, (h1 : toV a = e 0), (h2 : toV (f a) = y)⟩, b, (h3 : toV b = e 0), (h4 : toV (g b) = z)⟩
    obtain rfl : a = b := Rep.inj (h1.trans h3.symm)
    rw [← h2, ← h4] at h0
    exact ⟨a, h1, h0⟩
  · rintro ⟨a, h1, h2⟩
    exact ⟨toV (f a), toV (g a), h2, ⟨a, h1, rfl⟩, a, h1, rfl⟩

lemma def_le {f g : γ → Zi M0} (hf : DefF M0 f) (hg : DefF M0 g) : Def M0 (fun c => f c ≤ g c) :=
  ((def_lt hg hf).not).congr fun _ => not_lt

/- addition: the maps that commute with the successor -/

noncomputable instance : Nonempty (IFun M0 α (Zi M0)) := ifun_nonempty (ze M0)

def Tr (F : IFun M0 (Zi M0) (Zi M0)) : Prop := ∀ x, F (sc x) = sc (F x)

lemma Tr.pd {F : IFun M0 (Zi M0) (Zi M0)} (h : Tr F) (x : Zi M0) : F (Zi.pd x) = Zi.pd (F x) := by
  have := h (Zi.pd x)
  rw [sc_pd] at this
  rw [this, pd_sc]

lemma Tr.ext {F G : IFun M0 (Zi M0) (Zi M0)} (hF : Tr F) (hG : Tr G) (h : F (ze M0) = G (ze M0)) : F = G :=
  IFun.ext (ind (Def.eq (DefF.app (DefF.const F) DefF.id) (DefF.app (DefF.const G) DefF.id)) h
    (fun x hx => by rw [hF, hG, hx]) (fun x hx => by rw [hF.pd, hG.pd, hx]))

lemma def_tr {f : γ → IFun M0 (Zi M0) (Zi M0)} (h : DefF M0 f) : Def M0 (fun c => Tr (f c)) :=
  Def.all (P := fun c x => f c (sc x) = sc (f c x)) (Def.eq (DefF.app (h.comp DefF.fst) (defF_sc DefF.snd))
    (defF_sc (DefF.app (h.comp DefF.fst) DefF.snd)))

lemma exists_tr (a : Zi M0) : ∃ F : IFun M0 (Zi M0) (Zi M0), Tr F ∧ F (ze M0) = a := by
  refine ind (P := fun a => ∃ F : IFun M0 (Zi M0) (Zi M0), Tr F ∧ F (ze M0) = a) ?_ ?_ ?_ ?_ a
  · exact Def.ex (P := fun a (F : IFun M0 (Zi M0) (Zi M0)) => Tr F ∧ F (ze M0) = a)
      ((def_tr DefF.snd).and (Def.eq (DefF.app DefF.snd (DefF.const _)) DefF.fst))
  · have h : DefF M0 (fun x : Zi M0 => x) := DefF.id
    exact ⟨lam (fun x => x), fun x => by rw [lam_app h, lam_app h], lam_app h _⟩
  · rintro x ⟨F, hF, rfl⟩
    have h : DefF M0 (fun x : Zi M0 => sc (F x)) := defF_sc (DefF.app (DefF.const F) DefF.id)
    exact ⟨lam (fun x => sc (F x)), fun x => by rw [lam_app h, lam_app h, hF], lam_app h _⟩
  · rintro x ⟨F, hF, rfl⟩
    have h : DefF M0 (fun x : Zi M0 => Zi.pd (F x)) := defF_pd (DefF.app (DefF.const F) DefF.id)
    exact ⟨lam (fun x => Zi.pd (F x)), fun x => by rw [lam_app h, lam_app h, hF, sc_pd, pd_sc], lam_app h _⟩

noncomputable instance : Zero (Zi M0) := ⟨ze M0⟩
noncomputable instance : One (Zi M0) := ⟨sc (ze M0)⟩
noncomputable instance : Add (Zi M0) := ⟨fun a b => (exists_tr a).choose b⟩

lemma add_ze (a : Zi M0) : a + 0 = a := (exists_tr a).choose_spec.2
lemma add_sc (a b : Zi M0) : a + sc b = sc (a + b) := (exists_tr a).choose_spec.1 b
lemma add_pd (a b : Zi M0) : a + pd b = pd (a + b) := (exists_tr a).choose_spec.1.pd b

lemma add_graph (a b c : Zi M0) : c = a + b ↔ ∃ F : IFun M0 (Zi M0) (Zi M0), Tr F ∧ F (ze M0) = a ∧ c = F b := by
  constructor
  · rintro rfl; exact ⟨_, (exists_tr a).choose_spec.1, (exists_tr a).choose_spec.2, rfl⟩
  · rintro ⟨F, h1, h2, rfl⟩
    rw [h1.ext (exists_tr a).choose_spec.1 (h2.trans (exists_tr a).choose_spec.2.symm)]; rfl

lemma defF_add {f g : γ → Zi M0} (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun c => f c + g c) := by
  refine DefF.of_graph (Def.congr (Def.ex (P := fun (p : γ × Zi M0) (F : IFun M0 (Zi M0) (Zi M0)) =>
    Tr F ∧ F (ze M0) = f p.1 ∧ p.2 = F (g p.1)) ?_) fun p => (add_graph _ _ _).symm)
  exact (def_tr DefF.snd).and ((Def.eq (DefF.app DefF.snd (DefF.const _)) (hf.comp DefF.fst.fst')).and
    (Def.eq DefF.fst.snd' (DefF.app DefF.snd (hg.comp DefF.fst.fst'))))

lemma ze_add (a : Zi M0) : 0 + a = a :=
  ind (P := fun a => 0 + a = a) (Def.eq (defF_add (DefF.const _) DefF.id) DefF.id) (add_ze _)
    (fun x h => by rw [add_sc, h]) (fun x h => by rw [add_pd, h]) a

lemma sc_add (a b : Zi M0) : sc a + b = sc (a + b) :=
  ind (P := fun b => sc a + b = sc (a + b)) (Def.eq (defF_add (DefF.const _) DefF.id) (defF_sc (defF_add (DefF.const _) DefF.id)))
    ((add_ze _).trans (congrArg sc (add_ze a)).symm)
    (fun x h => by rw [add_sc, h, add_sc]) (fun x h => by rw [add_pd, h, add_pd, sc_pd, pd_sc]) b

lemma pd_add (a b : Zi M0) : pd a + b = pd (a + b) := by
  have := sc_add (pd a) b
  rw [sc_pd] at this
  rw [this, pd_sc]

lemma add_comm' (a b : Zi M0) : a + b = b + a :=
  ind (P := fun b => a + b = b + a) (Def.eq (defF_add (DefF.const _) DefF.id) (defF_add DefF.id (DefF.const _)))
    ((add_ze a).trans (ze_add a).symm) (fun x h => by rw [add_sc, h, sc_add]) (fun x h => by rw [add_pd, h, pd_add]) b

lemma add_assoc' (a b c : Zi M0) : a + b + c = a + (b + c) :=
  ind (P := fun c => a + b + c = a + (b + c)) (Def.eq (defF_add (DefF.const _) DefF.id) (defF_add (DefF.const _) (defF_add (DefF.const _) DefF.id)))
    ((add_ze _).trans (congrArg (a + ·) (add_ze b)).symm) (fun x h => by rw [add_sc, h, add_sc, add_sc])
    (fun x h => by rw [add_pd, h, add_pd, add_pd]) c

lemma exists_neg (a : Zi M0) : ∃ b, b + a = 0 :=
  ind (P := fun a => ∃ b, b + a = 0) (Def.ex (P := fun a b : Zi M0 => b + a = 0) (Def.eq (defF_add DefF.snd DefF.fst) (DefF.const _)))
    ⟨0, add_ze _⟩ (fun x ⟨b, h⟩ => ⟨pd b, by rw [add_sc, pd_add, sc_pd, h]⟩)
    (fun x ⟨b, h⟩ => ⟨sc b, by rw [add_pd, sc_add, pd_sc, h]⟩) a

noncomputable instance : Neg (Zi M0) := ⟨fun a => (exists_neg a).choose⟩

lemma neg_add' (a : Zi M0) : -a + a = 0 := (exists_neg a).choose_spec

noncomputable abbrev addCG : AddCommGroup (Zi M0) :=
  { AddGroup.ofLeftAxioms add_assoc' ze_add neg_add' with add_comm := add_comm' }

lemma sc_eq (a : Zi M0) : sc a = a + 1 := by
  change _ = a + sc 0
  rw [add_sc, add_ze]

lemma defF_neg {f : γ → Zi M0} (hf : DefF M0 f) : DefF M0 (fun c => -(f c)) := by
  refine DefF.of_graph ((Def.eq (defF_add DefF.snd (hf.comp DefF.fst)) (DefF.const (0 : Zi M0))).congr fun p => ?_)
  letI := addCG (M0 := M0)
  exact eq_neg_iff_add_eq_zero.symm

/- multiplication -/

def Mu (a : Zi M0) (F : IFun M0 (Zi M0) (Zi M0)) : Prop := F 0 = 0 ∧ ∀ x, F (sc x) = F x + a

lemma Mu.pd {a : Zi M0} {F : IFun M0 (Zi M0) (Zi M0)} (h : Mu a F) (x : Zi M0) : F (Zi.pd x) = F x + -a := by
  letI := addCG (M0 := M0)
  have := h.2 (Zi.pd x)
  rw [sc_pd] at this
  rw [this]; abel

lemma Mu.ext {a : Zi M0} {F G : IFun M0 (Zi M0) (Zi M0)} (hF : Mu a F) (hG : Mu a G) : F = G :=
  IFun.ext (ind (Def.eq (DefF.app (DefF.const F) DefF.id) (DefF.app (DefF.const G) DefF.id)) (hF.1.trans hG.1.symm)
    (fun x hx => by rw [hF.2, hG.2, hx]) (fun x hx => by rw [hF.pd, hG.pd, hx]))

lemma def_mu {f : γ → IFun M0 (Zi M0) (Zi M0)} {a : γ → Zi M0} (ha : DefF M0 a) (h : DefF M0 f) : Def M0 (fun c => Mu (a c) (f c)) :=
  (Def.eq (DefF.app h (DefF.const _)) (DefF.const _)).and
    (Def.all (P := fun c x => f c (sc x) = f c x + a c) (Def.eq (DefF.app (h.comp DefF.fst) (defF_sc DefF.snd))
      (defF_add (DefF.app (h.comp DefF.fst) DefF.snd) (ha.comp DefF.fst))))

lemma exists_mu (a : Zi M0) : ∃ F : IFun M0 (Zi M0) (Zi M0), Mu a F := by
  letI := addCG (M0 := M0)
  refine ind (P := fun a => ∃ F : IFun M0 (Zi M0) (Zi M0), Mu a F) ?_ ?_ ?_ ?_ a
  · exact Def.ex (P := fun a (F : IFun M0 (Zi M0) (Zi M0)) => Mu a F) (def_mu DefF.fst DefF.snd)
  · have h : DefF M0 (fun _ : Zi M0 => (0 : Zi M0)) := DefF.const _
    exact ⟨lam (fun _ => 0), lam_app h _, fun x => by rw [lam_app h, lam_app h]; exact (add_ze 0).symm⟩
  · rintro x ⟨F, h1, h2⟩
    have h : DefF M0 (fun x : Zi M0 => F x + x) := defF_add (DefF.app (DefF.const F) DefF.id) DefF.id
    exact ⟨lam (fun x => F x + x), by rw [lam_app h, h1, add_zero], fun y => by rw [lam_app h, lam_app h, h2, sc_eq, sc_eq]; abel⟩
  · rintro x ⟨F, h1, h2⟩
    have h : DefF M0 (fun x : Zi M0 => F x + -x) := defF_add (DefF.app (DefF.const F) DefF.id) (defF_neg DefF.id)
    refine ⟨lam (fun x => F x + -x), by rw [lam_app h, h1]; abel, fun y => ?_⟩
    have hx : x = Zi.pd x + 1 := by rw [← sc_eq, sc_pd]
    rw [lam_app h, lam_app h, h2, sc_eq]
    nth_rewrite 1 [hx]; abel

noncomputable instance : Mul (Zi M0) := ⟨fun a b => (exists_mu a).choose b⟩

lemma mul_ze (a : Zi M0) : a * 0 = 0 := (exists_mu a).choose_spec.1
lemma mul_sc (a b : Zi M0) : a * sc b = a * b + a := (exists_mu a).choose_spec.2 b
lemma mul_pd (a b : Zi M0) : a * pd b = a * b + -a := (exists_mu a).choose_spec.pd b

lemma mul_graph (a b c : Zi M0) : c = a * b ↔ ∃ F : IFun M0 (Zi M0) (Zi M0), Mu a F ∧ c = F b := by
  constructor
  · rintro rfl; exact ⟨_, (exists_mu a).choose_spec, rfl⟩
  · rintro ⟨F, h1, rfl⟩
    rw [h1.ext (exists_mu a).choose_spec]; rfl

lemma defF_mul {f g : γ → Zi M0} (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun c => f c * g c) := by
  refine DefF.of_graph (Def.congr (Def.ex (P := fun (p : γ × Zi M0) (F : IFun M0 (Zi M0) (Zi M0)) =>
    Mu (f p.1) F ∧ p.2 = F (g p.1)) ?_) fun p => (mul_graph _ _ _).symm)
  exact (def_mu (hf.comp DefF.fst.fst') DefF.snd).and (Def.eq DefF.fst.snd' (DefF.app DefF.snd (hg.comp DefF.fst.fst')))

lemma ze_mul (b : Zi M0) : 0 * b = 0 :=
  letI := addCG (M0 := M0)
  ind (P := fun b => 0 * b = 0) (Def.eq (defF_mul (DefF.const _) DefF.id) (DefF.const _)) (mul_ze _)
    (fun x h => by rw [mul_sc, h, add_zero]) (fun x h => by rw [mul_pd, h]; abel) b

lemma sc_mul (a b : Zi M0) : sc a * b = a * b + b :=
  letI := addCG (M0 := M0)
  ind (P := fun b => sc a * b = a * b + b) (Def.eq (defF_mul (DefF.const _) DefF.id) (defF_add (defF_mul (DefF.const _) DefF.id) DefF.id))
    (by change sc a * 0 = a * 0 + 0; rw [mul_ze, mul_ze, add_zero])
    (fun x h => by rw [mul_sc, h, mul_sc, sc_eq, sc_eq]; abel)
    (fun x h => by
      have hx : x = pd x + 1 := by rw [← sc_eq, sc_pd]
      rw [mul_pd, h, mul_pd, sc_eq]; nth_rewrite 2 [hx]; abel) b

lemma pd_mul (a b : Zi M0) : pd a * b = a * b + -b := by
  letI := addCG (M0 := M0)
  have := sc_mul (pd a) b
  rw [sc_pd] at this
  rw [this]; abel

lemma mul_comm' (a b : Zi M0) : a * b = b * a :=
  ind (P := fun b => a * b = b * a) (Def.eq (defF_mul (DefF.const _) DefF.id) (defF_mul DefF.id (DefF.const _)))
    ((mul_ze a).trans (ze_mul a).symm) (fun x h => by rw [mul_sc, h, sc_mul]) (fun x h => by rw [mul_pd, h, pd_mul]) b

lemma mul_add' (a b c : Zi M0) : a * (b + c) = a * b + a * c :=
  letI := addCG (M0 := M0)
  ind (P := fun c => a * (b + c) = a * b + a * c) (Def.eq (defF_mul (DefF.const _) (defF_add (DefF.const _) DefF.id))
      (defF_add (DefF.const _) (defF_mul (DefF.const _) DefF.id)))
    (by change a * (b + 0) = a * b + a * 0; rw [mul_ze, add_zero, add_zero])
    (fun x h => by rw [add_sc, mul_sc, h, mul_sc]; abel) (fun x h => by rw [add_pd, mul_pd, h, mul_pd]; abel) c

lemma mul_neg' (a b : Zi M0) : a * -b = -(a * b) := by
  letI := addCG (M0 := M0)
  have h := mul_add' a (-b) b
  rw [neg_add', mul_ze] at h
  exact eq_neg_of_add_eq_zero_left h.symm

lemma mul_assoc' (a b c : Zi M0) : a * b * c = a * (b * c) :=
  ind (P := fun c => a * b * c = a * (b * c)) (Def.eq (defF_mul (DefF.const _) DefF.id) (defF_mul (DefF.const _) (defF_mul (DefF.const _) DefF.id)))
    ((mul_ze _).trans (by change _ = a * (b * 0); rw [mul_ze, mul_ze])) (fun x h => by rw [mul_sc, h, mul_sc, mul_add'])
    (fun x h => by rw [mul_pd, h, mul_pd, mul_add', mul_neg']) c

lemma one_mul' (a : Zi M0) : 1 * a = a := by
  change sc (ze M0) * a = a
  rw [sc_mul]
  change 0 * a + a = a
  rw [ze_mul, ze_add]

noncomputable instance : CommRing (Zi M0) :=
  CommRing.ofMinimalAxioms add_assoc' ze_add neg_add' mul_assoc' mul_comm' one_mul' mul_add'

lemma pd_eq (a : Zi M0) : pd a = a - 1 := by
  have := sc_pd a
  rw [sc_eq] at this
  exact eq_sub_of_add_eq this

lemma lt_iff_add_one_le {x y : Zi M0} : x < y ↔ x + 1 ≤ y := by rw [← sc_eq]; exact lt_iff_sc_le

/-- two-sided induction for definable predicates -/
lemma induction {P : Zi M0 → Prop} (hd : Def M0 P) (h0 : P 0) (hs : ∀ x, P x → P (x + 1)) (hp : ∀ x, P x → P (x - 1)) (x : Zi M0) : P x :=
  ind hd h0 (fun x h => sc_eq x ▸ hs x h) (fun x h => pd_eq x ▸ hp x h) x

lemma add_lt_add_right' {a b : Zi M0} (h : a < b) (c : Zi M0) : a + c < b + c :=
  ind (P := fun c => a + c < b + c) (def_lt (defF_add (DefF.const _) DefF.id) (defF_add (DefF.const _) DefF.id))
    (by change a + 0 < b + 0; rwa [add_ze, add_ze]) (fun x h => by rw [add_sc, add_sc]; exact sc_lt_sc h)
    (fun x h => by rw [add_pd, add_pd]; exact pd_lt_pd h) c

instance : IsOrderedAddMonoid (Zi M0) where
  add_le_add_left a b h c := by
    have key : ∀ c, a + c ≤ b + c := fun c => by
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (add_lt_add_right' h c).le
    exact key c

lemma zero_lt_one' : (0 : Zi M0) < 1 := lt_iff_add_one_le.mpr (by rw [zero_add])

/-- induction upwards from 0 for definable predicates -/
lemma nonneg_induction {P : Zi M0 → Prop} (hd : Def M0 P) (h0 : P 0) (hs : ∀ x, 0 ≤ x → P x → P (x + 1)) (x : Zi M0) (hx : 0 ≤ x) : P x := by
  have key : ∀ x : Zi M0, ∀ y : Zi M0, 0 ≤ y → y ≤ x → P y := by
    refine induction (Def.all (P := fun x y : Zi M0 => 0 ≤ y → y ≤ x → P y) ?_) ?_ ?_ ?_
    · exact (def_le (DefF.const _) DefF.snd).imp ((def_le DefF.snd DefF.fst).imp (hd.comp DefF.snd))
    · intro y h1 h2; rwa [le_antisymm h2 h1]
    · intro x ih y h1 h2
      rcases h2.lt_or_eq with h | rfl
      · refine ih y h1 ?_
        have := lt_iff_add_one_le.mp h
        exact le_of_add_le_add_right this
      · by_cases hx : 0 ≤ x
        · exact hs x hx (ih x hx le_rfl)
        · have h3 := lt_iff_add_one_le.mp (not_le.mp hx)
          rwa [le_antisymm h3 h1]
    · intro x ih y h1 h2
      exact ih y h1 (h2.trans (sub_le_self _ zero_lt_one'.le))
  exact key x x hx le_rfl

lemma mul_pos' {a b : Zi M0} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 : 0 ≤ b - 1 := by
    have := lt_iff_add_one_le.mp hb
    rw [zero_add] at this
    exact sub_nonneg.mpr this
  have key : ∀ x : Zi M0, 0 ≤ x → 0 < a * (x + 1) := by
    refine nonneg_induction (def_lt (DefF.const _) (defF_mul (DefF.const _) (defF_add DefF.id (DefF.const _)))) ?_ ?_
    · rwa [zero_add, mul_one]
    · intro x _ h
      rw [mul_add, mul_one]
      exact add_pos h ha
  have := key _ h1
  rwa [sub_add_cancel] at this

instance : Nontrivial (Zi M0) := ⟨0, 1, zero_lt_one'.ne⟩
instance : ZeroLEOneClass (Zi M0) := ⟨zero_lt_one'.le⟩
instance : IsStrictOrderedRing (Zi M0) := IsStrictOrderedRing.of_mul_pos fun _ _ h g => mul_pos' h g

lemma defF_sub {f g : γ → Zi M0} (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun c => f c - g c) :=
  (defF_add hf (defF_neg hg)).congr fun _ => (sub_eq_add_neg _ _).symm

example (a b c : Zi M0) (h : a < b) (h2 : b ≤ 2 * c + 1) : a < 2 * c + 2 := by linarith
example (a b : Zi M0) : (a + b) * (a - b) = a * a - b * b := by ring

end Zi

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Part 5: machines. A definable, step-closed predicate on (state, position, tape) is an invariant. -/

variable (M0) in
abbrev Tp : Type := IFun M0 (Zi M0) (Fin 2)

variable (M0) in
noncomputable def blank : Tp M0 := ⟨emptyTapeV M0, emptyTapeV_mem_funs M0⟩

lemma blank_app (u : Zi M0) : blank M0 u = 0 :=
  Rep.inj (M0 := M0) ((IFun.toV_ap _ _).trans (emptyTapeV_app M0 u.2))

lemma upd_val (T : Tp M0) (p : Zi M0) (w : Fin 2) : (T.upd p w).1 = updateTapeV M0 T.1 p.1 (vnNatV M0 w.val) := by
  have hw := vnNatV_lt_mem M0 w.isLt
  refine funsV_ext M0 (T.upd p w).2 (updateTapeV_mem_funs M0 T.2 p.2 hw) fun x hx => ?_
  let y : Zi M0 := ⟨x, hx⟩
  have h1 := IFun.toV_ap (T.upd p w) y
  rw [IFun.upd_app] at h1
  refine h1.symm.trans ?_
  rw [updateTapeV_app M0 T.2 p.2 hw hx]
  by_cases h : y = p
  · have h' : x = p.1 := congrArg Subtype.val h
    simp only [h, h', if_true]; rfl
  · have h' : ¬ x = p.1 := fun e => h (Subtype.ext e)
    simp only [h, h', if_false]
    exact IFun.toV_ap T y

theorem invariant_of_good {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} (hm : Matches M tb)
    (G : Fin n → Zi M0 → Tp M0 → Prop) (hd : Def M0 (fun c : Fin n × Zi M0 × Tp M0 => G c.1 c.2.1 c.2.2))
    (h0 : G 0 0 (blank M0))
    (hs : ∀ q p T, G q p T → ∃ m, tb.get (q, T p) = some m ∧
      G m.state (if m.left then p - 1 else p + 1) (T.upd p m.write)) : HasNonHaltingInvariant M0 M := by
  obtain ⟨A, hA⟩ := sep_dp (cfgSetV M0 (n + 1)) hd
  have hmem : ∀ q p T, G q p T → M0.mem (kpairV M0 (vnNatV M0 q.val) (kpairV M0 p.1 T.1)) A := by
    intro q p T h
    refine (hA _).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt q.isLt),
      (kpairV_mem_prodV M0).mpr ⟨p.2, T.2⟩⟩, (q, p, T), rfl, h⟩
  have hget : ∀ y, M0.mem y A → ∃ q p T, y = kpairV M0 (vnNatV M0 q.val) (kpairV M0 p.1 T.1) ∧ G q p T := by
    intro y hy
    obtain ⟨-, ⟨q, p, T⟩, h1, h2⟩ := (hA y).mp hy
    exact ⟨q, p, T, h1.symm, h2⟩
  refine ⟨A, hmem _ _ _ h0, fun y hy => ?_, fun y hy heq => ?_⟩
  · obtain ⟨q, p, T, rfl, hG⟩ := hget y hy
    obtain ⟨m, hm1, hG'⟩ := hs q p T hG
    have hstep := zfcAppV_nextStepV_cfg M0 M q.val (Nat.lt_succ_of_lt q.isLt) p.1 T.1 p.2 T.2 (T p).val (T p).isLt (IFun.toV_ap T p).symm
    rw [transLookup_of_ongoing (hm _ m hm1)] at hstep
    have h2 := hmem _ _ _ hG'
    rw [upd_val] at h2
    have h3 : (if m.left then p - 1 else p + 1).1 = (if (if m.left then 0 else 2) = 0 then intPredV M0 p.1
        else if (if m.left then 0 else 2) = 1 then p.1 else intSuccV M0 p.1) := by
      cases m.left
      · exact (congrArg Subtype.val (Zi.sc_eq p)).symm
      · exact (congrArg Subtype.val (Zi.pd_eq p)).symm
    rw [h3] at h2
    rw [hstep]
    exact h2
  · obtain ⟨q, p, T, rfl, -⟩ := hget y hy
    rw [pi1V_kpairV] at heq
    exact Nat.ne_of_lt q.isLt (vnNatV_inj M0 heq)

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Rules for the integers, stated the way lemmas over an abstract ordered ring print them. -/
section
variable {Z : Type}
abbrev rAdd [CommRing Z] (a b : Z) : Z := a + b
abbrev rSub [CommRing Z] (a b : Z) : Z := a - b
abbrev rMul [CommRing Z] (a b : Z) : Z := a * b
abbrev rNeg [CommRing Z] (a : Z) : Z := -a
abbrev rLe [LinearOrder Z] (a b : Z) : Prop := a ≤ b
end

variable {f g : γ → Zi M0}

lemma Zi.dAdd (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun c => rAdd (f c) (g c)) := Zi.defF_add hf hg
lemma Zi.dMul (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun c => rMul (f c) (g c)) := Zi.defF_mul hf hg
lemma Zi.dNeg (hf : DefF M0 f) : DefF M0 (fun c => rNeg (f c)) := Zi.defF_neg hf
lemma Zi.dSub (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun c => rSub (f c) (g c)) := Zi.defF_sub hf hg
lemma Zi.dLe (hf : DefF M0 f) (hg : DefF M0 g) : Def M0 (fun c => rLe (f c) (g c)) := Zi.def_le hf hg
lemma Zi.disc (a b : Zi M0) : a ≤ b ∨ b + 1 ≤ a := (le_or_gt a b).imp id Zi.lt_iff_add_one_le.mp

end C14I
end

section
namespace C14A

/- Finned machines over any discretely ordered ring: plain linear arithmetic, no set theory. -/

variable {Z : Type} [CommRing Z] [LinearOrder Z] [IsStrictOrderedRing Z]

/-- ones on `[L, h)` and `(h, k)`, then `c` pairs `01` from `k`, zeros elsewhere; the cell `h` is left open -/
def Fin3 (T : Z → Fin 2) (L h k c : Z) : Prop :=
  (∀ u, L ≤ u → u + 1 ≤ h → T u = 1) ∧ (∀ u, h + 1 ≤ u → u + 1 ≤ k → T u = 1) ∧
  (∀ j, 0 ≤ j → j + 1 ≤ c → T (k + 2 * j) = 0 ∧ T (k + 2 * j + 1) = 1) ∧
  (∀ u, u + 1 ≤ L → T u = 0) ∧ (∀ u, k + 2 * c ≤ u → T u = 0) ∧ L ≤ h ∧ h + 1 ≤ k ∧ 0 ≤ c

abbrev up (T : Z → Fin 2) (p : Z) (w : Fin 2) : Z → Fin 2 := fun u => if u = p then w else T u

omit [CommRing Z] [IsStrictOrderedRing Z] in
lemma up_same {T : Z → Fin 2} {p : Z} {w : Fin 2} (h : T p = w) : up T p w = T := by
  funext u; by_cases e : u = p <;> simp [up, e, h]

section
variable (disc : ∀ a b : Z, a ≤ b ∨ b + 1 ≤ a)
include disc

/-- the last pair boundary moves two cells to the left -/
lemma fin3_eat {T : Z → Fin 2} {L h k c : Z} (H : Fin3 T L h k c) (hk : h + 1 ≤ k - 2) : Fin3 (up T (k - 2) 0) L h (k - 2) (c + 1) := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u h1 h2
    have : u ≠ k - 2 := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H1 u h1 h2
  · intro u h1 h2
    have : u ≠ k - 2 := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H2 u h1 (by linarith)
  · intro j h1 h2
    have h3 : k - 2 + 2 * j + 1 ≠ k - 2 := by intro h; linarith
    simp only [up, if_neg h3]
    rcases disc j 0 with g | g
    · obtain rfl : j = 0 := le_antisymm g h1
      refine ⟨by simp, ?_⟩
      have := H2 (k - 1) (by linarith) (by linarith)
      rwa [show k - 2 + 2 * 0 + 1 = k - 1 by ring]
    · have h4 : k - 2 + 2 * j ≠ k - 2 := by intro h; linarith
      rw [if_neg h4]
      have := H3 (j - 1) (by linarith) (by linarith)
      rwa [show k + 2 * (j - 1) = k - 2 + 2 * j by ring] at this
  · intro u h1
    have : u ≠ k - 2 := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H4 u h1
  · intro u h1
    have : u ≠ k - 2 := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H5 u (by linarith)
  all_goals linarith

/-- the pair boundary moves two cells to the right -/
lemma fin3_fill {T : Z → Fin 2} {L h k c : Z} (H : Fin3 T L h k c) (hc : 0 + 1 ≤ c) : Fin3 (up T k 1) L h (k + 2) (c - 1) := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u h1 h2
    have : u ≠ k := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H1 u h1 h2
  · intro u h1 h2
    by_cases e : u = k
    · simp [up, e]
    · simp only [up, if_neg e]
      rcases disc k u with g | g
      · have h3 := (H3 0 le_rfl hc).2
        rcases disc u k with g' | g'
        · exact absurd (le_antisymm g' g) e
        · obtain rfl : u = k + 2 * 0 + 1 := le_antisymm (by linarith) (by linarith)
          exact h3
      · exact H2 u h1 g
  · intro j h1 h2
    have h3 : k + 2 + 2 * j ≠ k := by intro h; linarith
    have h4 : k + 2 + 2 * j + 1 ≠ k := by intro h; linarith
    simp only [up, if_neg h3, if_neg h4]
    have := H3 (j + 1) (by linarith) (by linarith)
    rwa [show k + 2 * (j + 1) = k + 2 + 2 * j by ring] at this
  · intro u h1
    have : u ≠ k := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H4 u h1
  · intro u h1
    have : u ≠ k := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H5 u (by linarith)
  all_goals linarith

/-- a new one at the right end -/
lemma fin3_grow {T : Z → Fin 2} {L h k : Z} (H : Fin3 T L h k 0) : Fin3 (up T k 1) L h (k + 1) 0 := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u h1 h2
    have : u ≠ k := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H1 u h1 h2
  · intro u h1 h2
    by_cases e : u = k
    · simp [up, e]
    · simp only [up, if_neg e]
      rcases disc k u with g | g
      · exact absurd (le_antisymm (by linarith) g) e
      · exact H2 u h1 g
  · intro j h1 h2; linarith
  · intro u h1
    have : u ≠ k := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H4 u h1
  · intro u h1
    have : u ≠ k := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H5 u (by linarith)
  all_goals linarith

omit disc in
/-- the open cell may hold anything -/
lemma fin3_hole {T : Z → Fin 2} {L h k c : Z} (H : Fin3 T L h k c) (w : Fin 2) : Fin3 (up T h w) L h k c := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := H
  refine ⟨?_, ?_, ?_, ?_, ?_, H6, H7, H8⟩
  · intro u h1 h2
    have : u ≠ h := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H1 u h1 h2
  · intro u h1 h2
    have : u ≠ h := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H2 u h1 h2
  · intro j h1 h2
    have h3 : k + 2 * j ≠ h := by intro h; linarith
    have h4 : k + 2 * j + 1 ≠ h := by intro h; linarith
    simp only [up, if_neg h3, if_neg h4]; exact H3 j h1 h2
  · intro u h1
    have : u ≠ h := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H4 u h1
  · intro u h1
    have : u ≠ h := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H5 u h1

/-- a filled open cell joins the left block -/
lemma fin3_join {T : Z → Fin 2} {L h k c : Z} (H : Fin3 T L h k c) (hh : T h = 1) (hk : h + 1 + 1 ≤ k) : Fin3 T L (h + 1) k c := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := H
  refine ⟨?_, fun u h1 h2 => H2 u (by linarith) h2, H3, H4, H5, by linarith, by linarith, H8⟩
  intro u h1 h2
  rcases disc h u with g | g
  · obtain rfl : u = h := le_antisymm (by linarith) g
    exact hh
  · exact H1 u h1 g

/-- a filled open cell joins both blocks; the new open cell is the blank left of everything -/
lemma fin3_merge {T : Z → Fin 2} {L h k c : Z} (H : Fin3 T L h k c) (hh : T h = 1) : Fin3 T (L - 1) (L - 1) k c := by
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := H
  refine ⟨fun u h1 h2 => by linarith, ?_, H3, fun u h1 => H4 u (by linarith), H5, le_rfl, by linarith, H8⟩
  intro u h1 h2
  rcases disc h u with g | g
  · rcases disc u h with g' | g'
    · obtain rfl : u = h := le_antisymm g' g
      exact hh
    · exact H2 u g' h2
  · exact H1 u (by linarith) g

omit disc in
lemma fin3_left {T : Z → Fin 2} {L h k c : Z} (H : Fin3 T L h k c) : T (L - 1) = 0 := H.2.2.2.1 _ (by linarith)

omit disc in
lemma fin3_end {T : Z → Fin 2} {L h k : Z} (H : Fin3 T L h k 0) : T k = 0 := H.2.2.2.2.1 _ (by linarith)

omit disc in
lemma fin3_pair {T : Z → Fin 2} {L h k c : Z} (H : Fin3 T L h k c) (hc : 0 + 1 ≤ c) : T k = 0 := by
  have := (H.2.2.1 0 le_rfl hc).1
  rwa [show k + 2 * 0 = k by ring] at this

/-- start of the run: one cell written on the blank tape -/
lemma fin3_start {T : Z → Fin 2} (H : ∀ u, T u = 0) : Fin3 (up T 0 1) (-1) (-1) 1 0 := by
  refine ⟨fun u h1 h2 => by linarith, ?_, fun j h1 h2 => by linarith, ?_, ?_, le_rfl, by linarith, le_rfl⟩
  · intro u h1 h2
    obtain rfl : u = 0 := le_antisymm (by linarith) (by linarith)
    simp [up]
  · intro u h1
    have : u ≠ 0 := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H u
  · intro u h1
    have : u ≠ 0 := by rintro rfl; linarith
    simp only [up, if_neg this]; exact H u

end

/-- the invariant of Finned 1, `1RB0LE_1RC1RB_1RD1LC_0LE0RB_---1LA` -/
def G1 (q : Fin 5) (p : Z) (T : Z → Fin 2) : Prop :=
  (q = 0 ∧ p = 0 ∧ ∀ u, T u = 0) ∨ ∃ L h k c, Fin3 T L h k c ∧
    ((q = 0 ∧ T h = 0 ∧ p = k - 2 ∧ ∃ i, 0 ≤ i ∧ k = h + 2 + 2 * i ∧ c = h - L + 1 - i) ∨
     (q = 1 ∧ T h = 0 ∧ h + 1 ≤ p ∧ p ≤ k ∧ k - h - 1 = 2 * (h - L) + c + 1) ∨
     (q = 2 ∧ T h = 0 ∧ h ≤ p ∧ ((p + 1 ≤ k ∧ k - h - 1 = 2 * (h - L) + c + 4) ∨ (p = k ∧ c = 0 ∧ k - h - 1 = 2 * (h - L) + 2))) ∨
     (q = 3 ∧ ((p = h ∧ T h = 1 ∧ L + 1 ≤ h ∧ k - h - 1 = 2 * (h - L) + c + 1) ∨
       (T h = 0 ∧ p = k ∧ c = 0 ∧ k - h - 1 = 2 * (h - L) + 3))) ∨
     (q = 4 ∧ T h = 0 ∧ p = k - 1 ∧ ∃ i, 0 ≤ i ∧ k = h + 2 + 2 * i ∧ c = h - L + 1 - i))

/-- transitions of Finned 1 as (next state, written symbol, left move) -/
def d1 : Fin 5 → Fin 2 → Option (Fin 5 × Fin 2 × Bool)
  | 0, 0 => some (1, 1, false) | 0, 1 => some (4, 0, true)
  | 1, 0 => some (2, 1, false) | 1, 1 => some (1, 1, false)
  | 2, 0 => some (3, 1, false) | 2, 1 => some (2, 1, true)
  | 3, 0 => some (4, 0, true) | 3, 1 => some (1, 0, false)
  | 4, 0 => none | 4, 1 => some (0, 1, true)

theorem G1_step (disc : ∀ a b : Z, a ≤ b ∨ b + 1 ≤ a) {q : Fin 5} {p : Z} {T : Z → Fin 2} (H : G1 q p T) :
    ∃ m, d1 q (T p) = some m ∧ G1 m.1 (if m.2.2 then p - 1 else p + 1) (up T p m.2.1) := by
  rcases H with ⟨rfl, rfl, H⟩ | ⟨L, h, k, c, F, H⟩
  · refine ⟨(1, 1, false), by rw [H]; rfl, Or.inr ⟨-1, -1, 1, 0, fin3_start disc H, Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩)⟩⟩
    · have : (-1 : Z) ≠ 0 := by intro h; linarith
      simp only [up, if_neg this]; exact H _
    · simp
    · simp
    · ring
  have F' := F
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8⟩ := F'
  rcases H with ⟨rfl, Th, rfl, i, hi, hk, hc⟩ | ⟨rfl, Th, h1, h2, hb⟩ | ⟨rfl, Th, h1, H⟩ | ⟨rfl, H⟩ | ⟨rfl, Th, rfl, i, hi, hk, hc⟩
  · -- state A
    rcases disc i 0 with g | g
    · obtain rfl : i = 0 := le_antisymm g hi
      obtain rfl : k = h + 2 := by linarith
      have e : h + 2 - 2 = h := by ring
      rw [e]
      have F2 := fin3_merge disc (fin3_hole F 1) (by simp [up])
      refine ⟨(1, 1, false), by rw [Th]; rfl, Or.inr ⟨_, _, _, _, F2, Or.inr (Or.inl ⟨rfl, fin3_left (fin3_hole F 1), ?_, ?_, ?_⟩)⟩⟩
      · simp only [Bool.false_eq_true, if_false]; linarith
      · simp only [Bool.false_eq_true, if_false]; linarith
      · rw [hc]; ring
    · have Tp : T (k - 2) = 1 := F2 _ (by linarith) (by linarith)
      have hne : h ≠ k - 2 := by intro h; linarith
      refine ⟨(4, 0, true), by rw [Tp]; rfl, Or.inr ⟨_, _, _, _, fin3_eat disc F (by linarith), Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, by simp only [up, if_neg hne]; exact Th, by simp, i - 1, by linarith, by linarith, by linarith⟩)))⟩⟩
  · -- state B
    rcases disc k p with g | g
    · obtain rfl : p = k := le_antisymm h2 g
      have hne : h ≠ p := by intro h; linarith
      rcases disc c 0 with g' | g'
      · obtain rfl : c = 0 := le_antisymm g' F8
        refine ⟨(2, 1, false), by rw [fin3_end F]; rfl, Or.inr ⟨_, _, _, _, fin3_grow disc F, Or.inr (Or.inr (Or.inl
          ⟨rfl, by simp only [up, if_neg hne]; exact Th, ?_, Or.inr ⟨by simp, rfl, by linarith⟩⟩))⟩⟩
        simp only [Bool.false_eq_true, if_false]; linarith
      · refine ⟨(2, 1, false), by rw [fin3_pair F g']; rfl, Or.inr ⟨_, _, _, _, fin3_fill disc F g', Or.inr (Or.inr (Or.inl
          ⟨rfl, by simp only [up, if_neg hne]; exact Th, ?_, Or.inl ⟨?_, by linarith⟩⟩))⟩⟩ <;>
        · simp only [Bool.false_eq_true, if_false]; linarith
    · have Tp : T p = 1 := F2 _ h1 g
      refine ⟨(1, 1, false), by rw [Tp]; rfl, ?_⟩
      rw [up_same Tp]
      refine Or.inr ⟨_, _, _, _, F, Or.inr (Or.inl ⟨rfl, Th, ?_, ?_, hb⟩)⟩ <;>
      · simp only [Bool.false_eq_true, if_false]; linarith
  · -- state C
    rcases H with ⟨h2, hb⟩ | ⟨rfl, rfl, hb⟩
    · rcases disc p h with g | g
      · obtain rfl : p = h := le_antisymm g h1
        refine ⟨(3, 1, false), by rw [Th]; rfl, Or.inr ⟨_, _, _, _, fin3_join disc (fin3_hole F 1) (by simp [up]) (by linarith),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨by simp, ?_, by linarith, by linarith⟩⟩)))⟩⟩
        have hne : p + 1 ≠ p := by intro h; linarith
        simp only [up, if_neg hne]
        exact F2 _ le_rfl (by linarith)
      · have Tp : T p = 1 := F2 _ g h2
        refine ⟨(2, 1, true), by rw [Tp]; rfl, ?_⟩
        rw [up_same Tp]
        refine Or.inr ⟨_, _, _, _, F, Or.inr (Or.inr (Or.inl ⟨rfl, Th, ?_, Or.inl ⟨?_, hb⟩⟩))⟩ <;>
        · simp only [if_true]; linarith
    · have hne : h ≠ p := by intro h; linarith
      exact ⟨(3, 1, false), by rw [fin3_end F]; rfl, Or.inr ⟨_, _, _, _, fin3_grow disc F, Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, Or.inr ⟨by simp only [up, if_neg hne]; exact Th, by simp, rfl, by linarith⟩⟩)))⟩⟩
  · -- state D
    rcases H with ⟨rfl, Th, h1, hb⟩ | ⟨Th, rfl, rfl, hb⟩
    · refine ⟨(1, 0, false), by rw [Th]; rfl, Or.inr ⟨_, _, _, _, fin3_hole F 0, Or.inr (Or.inl ⟨rfl, by simp [up], ?_, ?_, hb⟩)⟩⟩ <;>
      · simp only [Bool.false_eq_true, if_false]; linarith
    · refine ⟨(4, 0, true), by rw [fin3_end F]; rfl, ?_⟩
      rw [up_same (fin3_end F)]
      exact Or.inr ⟨_, _, _, _, F, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Th, by simp, h - L + 1, by linarith, by linarith, by ring⟩)))⟩
  · -- state E
    have Tp : T (k - 1) = 1 := F2 _ (by linarith) (by linarith)
    refine ⟨(0, 1, true), by rw [Tp]; rfl, ?_⟩
    rw [up_same Tp]
    exact Or.inr ⟨_, _, _, _, F, Or.inl ⟨rfl, Th, by simp only [if_true]; ring, i, hi, hk, hc⟩⟩

end C14A
end

section
namespace C14A

/- All five Finned machines are one machine up to renaming, mirroring and an offset.
States: 0 sweeps right, 1 sweeps left, 2 turns, 3 and 4 eat the block from the right.
`o`: which of 3, 4 meets the open cell; `t`: whether the sweep to the right follows; `l`: direction after filling. -/

def dc (o t l : Bool) : Fin 5 → Fin 2 → Option (Fin 5 × Fin 2 × Bool)
  | 0, 0 => some (1, 1, false) | 0, 1 => some (0, 1, false)
  | 1, 0 => some (2, 1, false) | 1, 1 => some (1, 1, true)
  | 2, 0 => some (3, 0, true) | 2, 1 => some (0, 0, false)
  | 3, 0 => if o then none else some (if t then (0, 1, false) else (1, 1, l))
  | 3, 1 => some (4, 1, true)
  | 4, 0 => if o then some (if t then (0, 1, false) else (1, 1, l)) else none
  | 4, 1 => some (3, 0, true)

variable {Z : Type} [CommRing Z] [LinearOrder Z] [IsStrictOrderedRing Z]

def bz (Z : Type) [CommRing Z] (b : Bool) : Z := if b then 1 else 0

/-- the common invariant; `e` is `2 t - 2 + o` -/
def Gc (o t e : Z) (q : Fin 5) (p : Z) (T : Z → Fin 2) : Prop :=
  ∃ L h k c, Fin3 T L h k c ∧
    ((q = 0 ∧ T h = 0 ∧ h + 1 ≤ p ∧ p ≤ k ∧ k - h - 1 = 2 * (h - L) + c + e) ∨
     (q = 1 ∧ T h = 0 ∧ h ≤ p ∧ ((p + 1 ≤ k ∧ k - h - 1 = 2 * (h - L) + c + e + 3) ∨ (p = k ∧ c = 0 ∧ k - h - 1 = 2 * (h - L) + e + 1))) ∨
     (q = 2 ∧ ((p = h ∧ T h = 1 ∧ L + 1 ≤ h ∧ k - h - 1 = 2 * (h - L) + c + e) ∨
       (T h = 0 ∧ p = k ∧ c = 0 ∧ k - h - 1 = 2 * (h - L) + e + 2))) ∨
     (q = 3 ∧ T h = 0 ∧ p = k - 1 ∧ ∃ i, 0 ≤ i ∧ k = h + 1 + 2 * i + o ∧ c = h - L + t - i) ∨
     (q = 4 ∧ T h = 0 ∧ p = k - 2 ∧ h + 2 ≤ k ∧ ∃ i, 0 ≤ i ∧ k = h + 1 + 2 * i + o ∧ c = h - L + t - i))

theorem Gc_step (disc : ∀ a b : Z, a ≤ b ∨ b + 1 ≤ a) (o t l : Bool) (hl : t = false → l = false → o = true) {e : Z}
    (he : e = 2 * bz Z t - 2 + bz Z o) {q : Fin 5} {p : Z} {T : Z → Fin 2} (H : Gc (bz Z o) (bz Z t) e q p T) :
    ∃ m, dc o t l q (T p) = some m ∧ Gc (bz Z o) (bz Z t) e m.1 (if m.2.2 then p - 1 else p + 1) (up T p m.2.1) := by
  have ho : (0 : Z) ≤ bz Z o ∧ bz Z o ≤ 1 := by cases o <;> simp [bz]
  have ht : (0 : Z) ≤ bz Z t ∧ bz Z t ≤ 1 := by cases t <;> simp [bz]
  obtain ⟨ho1, ho2⟩ := ho
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨L, h, k, c, F, H⟩ := H
  have F' := F
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8⟩ := F'
  -- the open cell is filled: both blocks join
  have fill : ∀ i : Z, i = 0 → T h = 0 → k = h + 1 + 2 * i + bz Z o → c = h - L + bz Z t - i →
      Gc (bz Z o) (bz Z t) e (if t then ((0, 1, false) : Fin 5 × Fin 2 × Bool) else (1, 1, l)).1
        (if (if t then ((0, 1, false) : Fin 5 × Fin 2 × Bool) else (1, 1, l)).2.2 then h - 1 else h + 1)
        (up T h (if t then ((0, 1, false) : Fin 5 × Fin 2 × Bool) else (1, 1, l)).2.1) := by
    intro i hi Th hk hc
    subst hi
    have M := fin3_merge disc (fin3_hole F 1) (by simp [up])
    have M0 := fin3_left (fin3_hole F 1)
    cases t with
    | true =>
      refine ⟨_, _, _, _, M, Or.inl ⟨rfl, M0, ?_, ?_, ?_⟩⟩
      · simp only [if_true, Bool.false_eq_true, if_false]; linarith
      · simp only [if_true, Bool.false_eq_true, if_false]; linarith
      · rw [he, hc]; simp only [bz, if_true]; simp only [bz] at hk; linarith
    | false =>
      have e1 : bz Z false = 0 := by simp [bz]
      rw [e1] at hc he
      refine ⟨_, _, _, _, M, Or.inr (Or.inl ⟨rfl, M0, ?_, Or.inl ⟨?_, by linarith⟩⟩)⟩
      · simp only [Bool.false_eq_true, if_false]; cases l <;> simp <;> linarith
      · simp only [Bool.false_eq_true, if_false]
        cases l with
        | true => simp only [if_true]; linarith
        | false =>
          have := hl rfl rfl
          subst this
          have e2 : bz Z true = 1 := by simp [bz]
          rw [e2] at hk
          simp only [Bool.false_eq_true, if_false]; linarith
  rcases H with ⟨rfl, Th, h1, h2, hb⟩ | ⟨rfl, Th, h1, H⟩ | ⟨rfl, H⟩ | ⟨rfl, Th, rfl, i, hi, hk, hc⟩ | ⟨rfl, Th, rfl, hk2, i, hi, hk, hc⟩
  · -- sweep right
    rcases disc k p with g | g
    · obtain rfl : p = k := le_antisymm h2 g
      have hne : h ≠ p := by intro h; linarith
      rcases disc c 0 with g' | g'
      · obtain rfl : c = 0 := le_antisymm g' F8
        refine ⟨(1, 1, false), by rw [fin3_end F]; rfl, _, _, _, _, fin3_grow disc F, Or.inr (Or.inl
          ⟨rfl, by simp only [up, if_neg hne]; exact Th, ?_, Or.inr ⟨by simp, rfl, by linarith⟩⟩)⟩
        simp only [Bool.false_eq_true, if_false]; linarith
      · refine ⟨(1, 1, false), by rw [fin3_pair F g']; rfl, _, _, _, _, fin3_fill disc F g', Or.inr (Or.inl
          ⟨rfl, by simp only [up, if_neg hne]; exact Th, ?_, Or.inl ⟨?_, by linarith⟩⟩)⟩ <;>
        · simp only [Bool.false_eq_true, if_false]; linarith
    · have Tp : T p = 1 := F2 _ h1 g
      refine ⟨(0, 1, false), by rw [Tp]; rfl, ?_⟩
      rw [up_same Tp]
      refine ⟨_, _, _, _, F, Or.inl ⟨rfl, Th, ?_, ?_, hb⟩⟩ <;>
      · simp only [Bool.false_eq_true, if_false]; linarith
  · -- sweep left
    rcases H with ⟨h2, hb⟩ | ⟨rfl, rfl, hb⟩
    · rcases disc p h with g | g
      · obtain rfl : p = h := le_antisymm g h1
        refine ⟨(2, 1, false), by rw [Th]; rfl, _, _, _, _, fin3_join disc (fin3_hole F 1) (by simp [up]) (by linarith),
          Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨by simp, ?_, by linarith, by linarith⟩⟩))⟩
        have hne : p + 1 ≠ p := by intro h; linarith
        simp only [up, if_neg hne]
        exact F2 _ le_rfl (by linarith)
      · have Tp : T p = 1 := F2 _ g h2
        refine ⟨(1, 1, true), by rw [Tp]; rfl, ?_⟩
        rw [up_same Tp]
        refine ⟨_, _, _, _, F, Or.inr (Or.inl ⟨rfl, Th, ?_, Or.inl ⟨?_, hb⟩⟩)⟩ <;>
        · simp only [if_true]; linarith
    · have hne : h ≠ p := by intro h; linarith
      exact ⟨(2, 1, false), by rw [fin3_end F]; rfl, _, _, _, _, fin3_grow disc F, Or.inr (Or.inr (Or.inl
          ⟨rfl, Or.inr ⟨by simp only [up, if_neg hne]; exact Th, by simp, rfl, by linarith⟩⟩))⟩
  · -- turn
    rcases H with ⟨rfl, Th, h1, hb⟩ | ⟨Th, rfl, rfl, hb⟩
    · refine ⟨(0, 0, false), by rw [Th]; rfl, _, _, _, _, fin3_hole F 0, Or.inl ⟨rfl, by simp [up], ?_, ?_, hb⟩⟩ <;>
      · simp only [Bool.false_eq_true, if_false]; linarith
    · refine ⟨(3, 0, true), by rw [fin3_end F]; rfl, ?_⟩
      rw [up_same (fin3_end F)]
      exact ⟨_, _, _, _, F, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Th, by simp, h - L + bz Z t, by linarith, by linarith, by ring⟩)))⟩
  · -- eat, right end of the block
    rcases disc k (h + 1) with g | g
    · have i0 : i = 0 := le_antisymm (by linarith) hi
      have o0 : o = false := by
        cases o with
        | false => rfl
        | true => exfalso; simp only [bz, if_true] at hk; linarith
      have e1 : k - 1 = h := by
        subst i0 o0; simp only [bz, Bool.false_eq_true, if_false] at hk; linarith
      rw [e1]
      exact ⟨_, by rw [Th]; simp only [dc, o0]; rfl, fill i i0 Th hk hc⟩
    · have Tp : T (k - 1) = 1 := F2 _ (by linarith) (by linarith)
      refine ⟨(4, 1, true), by rw [Tp]; rfl, ?_⟩
      rw [up_same Tp]
      exact ⟨_, _, _, _, F, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Th, by simp only [if_true]; ring, by linarith, i, hi, hk, hc⟩)))⟩
  · -- eat, second cell of the block
    rcases disc k (h + 2) with g | g
    · have ek : k = h + 2 := le_antisymm g hk2
      have i0 : i = 0 := by
        rcases disc i 0 with g' | g'
        · exact le_antisymm g' hi
        · exfalso; linarith
      have o1 : o = true := by
        cases o with
        | true => rfl
        | false => exfalso; subst i0; simp only [bz, Bool.false_eq_true, if_false] at hk; linarith
      have e1 : k - 2 = h := by linarith
      rw [e1]
      exact ⟨_, by rw [Th]; simp only [dc, o1]; rfl, fill i i0 Th hk hc⟩
    · have Tp : T (k - 2) = 1 := F2 _ (by linarith) (by linarith)
      have hne : h ≠ k - 2 := by intro h; linarith
      have i1 : 0 + 1 ≤ i := by
        rcases disc i 0 with g' | g'
        · exfalso; linarith
        · exact g'
      exact ⟨(3, 0, true), by rw [Tp]; rfl, _, _, _, _, fin3_eat disc F (by linarith), Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, by simp only [up, if_neg hne]; exact Th, (by simp only [if_true]; try ring), i - 1, by linarith, by linarith, by linarith⟩)))⟩

/-- a blank tape has the shape with empty blocks -/
lemma fin3_blank {T : Z → Fin 2} (H : ∀ u, T u = 0) (h : Z) : Fin3 T h h (h + 1) 0 :=
  ⟨fun u h1 h2 => by linarith, fun u h1 h2 => by linarith, fun j h1 h2 => by linarith, fun u _ => H u, fun u _ => H u,
    le_rfl, le_rfl, le_rfl⟩

end C14A
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W C14A
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

lemma upd_eq_up (T : Tp M0) (p : Zi M0) (w : Fin 2) : ⇑(T.upd p w) = up T p w := by
  funext u; rw [IFun.upd_app]; by_cases h : u = p <;> simp [up, h]

lemma def_fin3 {T : γ → Tp M0} {L h k c : γ → Zi M0} (hT : DefF M0 T) (hL : DefF M0 L) (hh : DefF M0 h)
    (hk : DefF M0 k) (hc : DefF M0 c) : Def M0 (fun x => Fin3 (T x) (L x) (h x) (k x) (c x)) := by
  unfold Fin3
  repeat' with_reducible first
    | apply hT.comp
    | apply hL.comp
    | apply hh.comp
    | apply hk.comp
    | apply hc.comp
    | exact DefF.const _
    | exact DefF.id
    | exact DefF.fst
    | exact DefF.snd
    | apply Zi.dLe
    | apply Def.eq
    | apply Def.and
    | apply Def.or
    | apply Def.imp
    | apply Def.all
    | apply Def.ex
    | apply DefF.app
    | apply Zi.dAdd
    | apply Zi.dSub
    | apply Zi.dMul
    | apply DefF.fst'
    | apply DefF.snd'

lemma def_G1 : Def M0 (fun c : Fin 5 × Zi M0 × Tp M0 => G1 c.1 c.2.1 c.2.2) := by
  unfold G1
  repeat' with_reducible first
    | apply def_fin3
    | exact DefF.const _
    | exact DefF.id
    | exact DefF.fst
    | exact DefF.snd
    | apply Zi.dLe
    | apply Def.eq
    | apply Def.and
    | apply Def.or
    | apply Def.imp
    | apply Def.all
    | apply Def.ex
    | apply DefF.app
    | apply Zi.dAdd
    | apply Zi.dSub
    | apply Zi.dMul
    | apply DefF.fst'
    | apply DefF.snd'

/-- Finned 1, `1RB0LE_1RC1RB_1RD1LC_0LE0RB_---1LA` -/
def fin1Prog : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨4, 0, true⟩), ((1, 0), ⟨2, 1, false⟩), ((1, 1), ⟨1, 1, false⟩),
  ((2, 0), ⟨3, 1, false⟩), ((2, 1), ⟨2, 1, true⟩), ((3, 0), ⟨4, 0, true⟩), ((3, 1), ⟨1, 0, false⟩), ((4, 1), ⟨0, 1, true⟩)]

lemma fin1_tab : ∀ q a, fin1Prog.get (q, a) = (d1 q a).map fun m => ⟨m.1, m.2.1, m.2.2⟩ := by decide

/-- Finned 1 has a non-halting invariant in every model of ZFC, whatever stands in the missing entry. -/
theorem fin1_invariant {M : MachineOf 5} (hm : Matches M fin1Prog) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := by
  refine invariant_of_good hm (fun q p T => G1 q p T) def_G1 (Or.inl ⟨rfl, rfl, blank_app⟩) fun q p T H => ?_
  obtain ⟨m, h1, h2⟩ := G1_step Zi.disc H
  exact ⟨⟨m.1, m.2.1, m.2.2⟩, by rw [fin1_tab, h1]; rfl, by rw [upd_eq_up]; exact h2⟩

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W C14A
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {γ : Type} [Rep M0 γ]

/-- composition rule for a definable two-argument function -/
lemma DefF.uncurry {α β : Type} [Rep M0 α] [Rep M0 β] {T : γ → α → β} (hT : DefF M0 (fun x : γ × α => T x.1 x.2))
    {δ : Type} [Rep M0 δ] {a : δ → γ} {u : δ → α} (ha : DefF M0 a) (hu : DefF M0 u) : DefF M0 (fun d => T (a d) (u d)) :=
  hT.comp (ha.pair hu)

lemma def_fin3' {T : γ → Zi M0 → Fin 2} {L h k c : γ → Zi M0} (hT : DefF M0 (fun x : γ × Zi M0 => T x.1 x.2))
    (hL : DefF M0 L) (hh : DefF M0 h) (hk : DefF M0 k) (hc : DefF M0 c) :
    Def M0 (fun x => Fin3 (T x) (L x) (h x) (k x) (c x)) := by
  unfold Fin3
  repeat' with_reducible first
    | apply hT.uncurry
    | apply hL.comp
    | apply hh.comp
    | apply hk.comp
    | apply hc.comp
    | exact DefF.const _
    | exact DefF.id
    | exact DefF.fst
    | exact DefF.snd
    | apply Zi.dLe
    | apply Def.eq
    | apply Def.and
    | apply Def.or
    | apply Def.imp
    | apply Def.all
    | apply Def.ex
    | apply DefF.app
    | apply Zi.dAdd
    | apply Zi.dSub
    | apply Zi.dMul
    | apply DefF.fst'
    | apply DefF.snd'

lemma def_Gc (o t e : Zi M0) {q : γ → Fin 5} {p : γ → Zi M0} {T : γ → Zi M0 → Fin 2} (hq : DefF M0 q) (hp : DefF M0 p)
    (hT : DefF M0 (fun x : γ × Zi M0 => T x.1 x.2)) : Def M0 (fun x => Gc o t e (q x) (p x) (T x)) := by
  unfold Gc
  repeat' with_reducible first
    | apply def_fin3'
    | apply hT.uncurry
    | apply hq.comp
    | apply hp.comp
    | exact DefF.const _
    | exact DefF.id
    | exact DefF.fst
    | exact DefF.snd
    | apply Zi.dLe
    | apply Def.eq
    | apply Def.and
    | apply Def.or
    | apply Def.imp
    | apply Def.all
    | apply Def.ex
    | apply DefF.app
    | apply Zi.dAdd
    | apply Zi.dSub
    | apply Zi.dMul
    | apply DefF.fst'
    | apply DefF.snd'

/-- sign of the mirroring -/
noncomputable def sg (M0 : ZFCModel) (m : Bool) : Zi M0 := if m then -1 else 1

lemma sg_sq (m : Bool) (u : Zi M0) : sg M0 m * (sg M0 m * u) = u := by cases m <;> simp [sg]

/-- One theorem for all Finned machines: a table that is `dc o t l` up to renaming of states and mirroring has an invariant. -/
theorem finned_invariant {tb : Program 5} (o t l m : Bool) (hl : t = false → l = false → o = true) (π ρ : Fin 5 → Fin 5)
    (hπ : ∀ q, π (ρ q) = q)
    (ht : ∀ q a, tb.get (q, a) = (dc o t l (π q) a).map fun r => ⟨ρ r.1, r.2.1, xor m r.2.2⟩)
    (hs : ∀ {Z : Type} [CommRing Z] [LinearOrder Z] [IsStrictOrderedRing Z] (T : Z → Fin 2), (∀ u, T u = 0) →
      Gc (bz Z o) (bz Z t) (2 * bz Z t - 2 + bz Z o) (π 0) 0 T)
    {M : MachineOf 5} (hm : Matches M tb) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := by
  refine invariant_of_good hm (fun q p T => Gc (bz (Zi M0) o) (bz (Zi M0) t) (2 * bz (Zi M0) t - 2 + bz (Zi M0) o)
    (π q) (sg M0 m * p) (fun u => T (sg M0 m * u))) ?_ ?_ fun q p T H => ?_
  · refine def_Gc _ _ _ ((DefF.ofFin π).comp DefF.fst) (Zi.dMul (DefF.const _) DefF.snd.fst') ?_
    exact DefF.app DefF.fst.snd'.snd' (Zi.dMul (DefF.const _) DefF.snd)
  · rw [mul_zero]
    exact hs _ fun u => blank_app _
  · obtain ⟨r, h1, h2⟩ := Gc_step Zi.disc o t l hl rfl H
    rw [sg_sq] at h1
    refine ⟨⟨ρ r.1, r.2.1, xor m r.2.2⟩, by rw [ht, h1]; rfl, ?_⟩
    dsimp only
    rw [hπ]
    have e1 : sg M0 m * (if xor m r.2.2 = true then p - 1 else p + 1) = if r.2.2 = true then sg M0 m * p - 1 else sg M0 m * p + 1 := by
      cases m <;> cases r.2.2 <;> simp [sg] <;> ring
    have e2 : (fun u => (T.upd p r.2.1) (sg M0 m * u)) = up (fun u => T (sg M0 m * u)) (sg M0 m * p) r.2.1 := by
      funext u
      rw [IFun.upd_app]
      by_cases h : u = sg M0 m * p
      · subst h; simp [up, sg_sq]
      · have h' : ¬ sg M0 m * u = p := fun e => h (by rw [← e, sg_sq])
        simp [up, h, h']
    rw [e1, e2]
    exact h2

/-- Finned 2, `1RB1RA_1RC1LB_0LD0RA_1RA1LE_---0LD` -/
def fin2Prog : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, false⟩), ((1, 1), ⟨1, 1, true⟩),
  ((2, 0), ⟨3, 0, true⟩), ((2, 1), ⟨0, 0, false⟩), ((3, 0), ⟨0, 1, false⟩), ((3, 1), ⟨4, 1, true⟩), ((4, 1), ⟨3, 0, true⟩)]

/-- Finned 3, `1RB1RE_1LC1RB_0RA0LD_1LB1LD_---0RA` -/
def fin3Prog : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨4, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨1, 1, false⟩),
  ((2, 0), ⟨0, 0, false⟩), ((2, 1), ⟨3, 0, true⟩), ((3, 0), ⟨1, 1, true⟩), ((3, 1), ⟨3, 1, true⟩), ((4, 1), ⟨0, 0, false⟩)]

/-- Finned 4, `1RB1LA_0LC0RE_---1LD_1RA0LC_1RA1RE` -/
def fin4Prog : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨0, 1, true⟩), ((1, 0), ⟨2, 0, true⟩), ((1, 1), ⟨4, 0, false⟩),
  ((2, 1), ⟨3, 1, true⟩), ((3, 0), ⟨0, 1, false⟩), ((3, 1), ⟨2, 0, true⟩), ((4, 0), ⟨0, 1, false⟩), ((4, 1), ⟨4, 1, false⟩)]

/-- Finned 5, `1RB1LA_0LC0RE_---1LD_1LA0LC_1RA1RE` -/
def fin5Prog : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨0, 1, true⟩), ((1, 0), ⟨2, 0, true⟩), ((1, 1), ⟨4, 0, false⟩),
  ((2, 1), ⟨3, 1, true⟩), ((3, 0), ⟨0, 1, true⟩), ((3, 1), ⟨2, 0, true⟩), ((4, 0), ⟨0, 1, false⟩), ((4, 1), ⟨4, 1, false⟩)]

theorem fin2_invariant {M : MachineOf 5} (hm : Matches M fin2Prog) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M :=
  finned_invariant false true false false (by decide) ![0, 1, 2, 3, 4] ![0, 1, 2, 3, 4] (by decide) (by decide)
    (fun T hT => ⟨-1, -1, 0, 0, by simpa using fin3_blank hT (-1), Or.inl ⟨rfl, hT _, by simp, le_rfl, by simp [bz]⟩⟩) hm M0

theorem fin3_invariant {M : MachineOf 5} (hm : Matches M fin3Prog) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M :=
  finned_invariant false false true true (by decide) ![3, 1, 2, 0, 4] ![3, 1, 2, 0, 4] (by decide) (by decide)
    (fun T hT => ⟨0, 0, 1, 0, by simpa using fin3_blank hT 0, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, hT _, by simp, 0, le_rfl, by simp [bz], by simp [bz]⟩)))⟩) hm M0

theorem fin4_invariant {M : MachineOf 5} (hm : Matches M fin4Prog) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M :=
  finned_invariant true false false false (by decide) ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3] (by decide) (by decide)
    (fun T hT => ⟨-1, -1, 0, 0, by simpa using fin3_blank hT (-1), Or.inr (Or.inl
      ⟨rfl, hT _, by simp, Or.inr ⟨rfl, rfl, by simp [bz]; norm_num⟩⟩)⟩) hm M0

theorem fin5_invariant {M : MachineOf 5} (hm : Matches M fin5Prog) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M :=
  finned_invariant true false true false (by decide) ![1, 2, 3, 4, 0] ![4, 0, 1, 2, 3] (by decide) (by decide)
    (fun T hT => ⟨-1, -1, 0, 0, by simpa using fin3_blank hT (-1), Or.inr (Or.inl
      ⟨rfl, hT _, by simp, Or.inr ⟨rfl, rfl, by simp [bz]; norm_num⟩⟩)⟩) hm M0

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Part 6: recursion over the integers `≥ 0` of the model. -/

/-- `F` follows the recursion below `N` -/
def Rec (x : α) (G : Zi M0 → α → α) (F : IFun M0 (Zi M0) α) (N : Zi M0) : Prop :=
  F 0 = x ∧ ∀ n, 0 ≤ n → n + 1 ≤ N → F (n + 1) = G n (F n)

lemma def_rec {x : δ → α} {G : δ → Zi M0 → α → α} {F : δ → IFun M0 (Zi M0) α} {N : δ → Zi M0} (hx : DefF M0 x)
    (hG : DefF M0 (fun p : δ × Zi M0 × α => G p.1 p.2.1 p.2.2)) (hF : DefF M0 F) (hN : DefF M0 N) :
    Def M0 (fun d => Rec (x d) (G d) (F d) (N d)) := by
  have hG' : ∀ {ε : Type} [Rep M0 ε] {a : ε → δ} {u : ε → Zi M0} {v : ε → α}, DefF M0 a → DefF M0 u → DefF M0 v →
      DefF M0 (fun e => G (a e) (u e) (v e)) := fun ha hu hv => hG.comp (ha.pair (hu.pair hv))
  unfold Rec
  repeat' with_reducible first
    | exact DefF.const _
    | exact DefF.id
    | exact DefF.fst
    | exact DefF.snd
    | apply hG'
    | apply hx.comp
    | apply hF.comp
    | apply hN.comp
    | apply Zi.dLe
    | apply Def.eq
    | apply Def.and
    | apply Def.imp
    | apply Def.all
    | apply DefF.app
    | apply Zi.dAdd
    | apply DefF.fst'
    | apply DefF.snd'
    | assumption

lemma Rec.mono {x : α} {G : Zi M0 → α → α} {F : IFun M0 (Zi M0) α} {N N' : Zi M0} (h : Rec x G F N) (hN : N' ≤ N) : Rec x G F N' :=
  ⟨h.1, fun n h1 h2 => h.2 n h1 (h2.trans hN)⟩

lemma Rec.unique {x : α} {G : Zi M0 → α → α} {F F' : IFun M0 (Zi M0) α} {N : Zi M0} (h : Rec x G F N) (h' : Rec x G F' N)
    (n : Zi M0) (h0 : 0 ≤ n) : n ≤ N → F n = F' n := by
  refine Zi.nonneg_induction (P := fun n => n ≤ N → F n = F' n) ?_ ?_ ?_ n h0
  · exact (Zi.dLe DefF.id (DefF.const _)).imp (Def.eq (DefF.app (DefF.const F) DefF.id) (DefF.app (DefF.const F') DefF.id))
  · intro _; rw [h.1, h'.1]
  · intro y hy ih h1
    rw [h.2 y hy h1, h'.2 y hy h1, ih (by linarith)]

lemma exists_rec (x : α) {G : Zi M0 → α → α} (hG : DefF M0 (fun p : Zi M0 × α => G p.1 p.2)) (N : Zi M0) (hN : 0 ≤ N) :
    ∃ F : IFun M0 (Zi M0) α, Rec x G F N := by
  refine Zi.nonneg_induction (P := fun N => ∃ F : IFun M0 (Zi M0) α, Rec x G F N) ?_ ?_ ?_ N hN
  · exact Def.ex (P := fun N (F : IFun M0 (Zi M0) α) => Rec x G F N) (def_rec (DefF.const x) (hG.comp DefF.snd) DefF.snd DefF.fst)
  · obtain ⟨F, hF⟩ := exists_lam (M0 := M0) (DefF.const (α := Zi M0) x)
    exact ⟨F, hF 0, fun n h1 h2 => by linarith⟩
  · rintro y hy ⟨F, h1, h2⟩
    refine ⟨F.upd (y + 1) (G y (F y)), ?_, ?_⟩
    · rw [IFun.upd_app, if_neg (by intro h; linarith), h1]
    · intro n hn hn2
      rw [IFun.upd_app, IFun.upd_app]
      have hne : ¬ n = y + 1 := by rintro rfl; linarith
      rw [if_neg hne]
      by_cases e : n = y
      · subst e; rw [if_pos rfl]
      · rw [if_neg (fun h => e (by linarith))]
        refine h2 n hn ?_
        rcases Zi.disc y n with g | g
        · exact absurd (le_antisymm (by linarith) g) e
        · exact g

/-- the function defined by recursion, constant below 0 -/
noncomputable def recF (x : α) (G : Zi M0 → α → α) (n : Zi M0) : α :=
  if h : 0 ≤ n ∧ ∃ F : IFun M0 (Zi M0) α, Rec x G F n then h.2.choose n else x

lemma recF_neg (x : α) (G : Zi M0 → α → α) {n : Zi M0} (hn : ¬ 0 ≤ n) : recF x G n = x := by
  unfold recF; rw [dif_neg fun h => hn h.1]

lemma recF_eq {x : α} {G : Zi M0 → α → α} {F : IFun M0 (Zi M0) α} {n : Zi M0} (h : Rec x G F n) (hn : 0 ≤ n) : recF x G n = F n := by
  have h' : 0 ≤ n ∧ ∃ F : IFun M0 (Zi M0) α, Rec x G F n := ⟨hn, F, h⟩
  unfold recF; rw [dif_pos h']
  exact h'.2.choose_spec.unique h n hn le_rfl

lemma recF_zero (x : α) (G : Zi M0 → α → α) : recF x G 0 = x := by
  obtain ⟨F, hF⟩ := exists_lam (M0 := M0) (DefF.const (α := Zi M0) x)
  rw [recF_eq (F := F) ⟨hF 0, fun n h1 h2 => by linarith⟩ le_rfl, hF]

lemma recF_succ (x : α) {G : Zi M0 → α → α} (hG : DefF M0 (fun p : Zi M0 × α => G p.1 p.2)) {n : Zi M0} (hn : 0 ≤ n) :
    recF x G (n + 1) = G n (recF x G n) := by
  obtain ⟨F, hF⟩ := exists_rec x hG (n + 1) (by linarith)
  rw [recF_eq hF (by linarith), recF_eq (hF.mono (by linarith)) hn, hF.2 n hn le_rfl]

/-- recursion with definable data is definable, jointly in all parameters -/
lemma def_recF {x : δ → α} {G : δ → Zi M0 → α → α} {n : δ → Zi M0} (hx : DefF M0 x)
    (hG : DefF M0 (fun p : δ × Zi M0 × α => G p.1 p.2.1 p.2.2)) (hn : DefF M0 n) :
    DefF M0 (fun d => recF (x d) (G d) (n d)) := by
  have h0 : Def M0 (fun p : δ × α => 0 ≤ n p.1) := Zi.dLe (DefF.const _) (hn.comp DefF.fst)
  refine DefF.of_graph (Def.congr ((h0.and (Def.ex (P := fun (p : δ × α) (F : IFun M0 (Zi M0) α) =>
    Rec (x p.1) (G p.1) F (n p.1) ∧ p.2 = F (n p.1)) ?_)).or (h0.not.and (Def.eq DefF.snd (hx.comp DefF.fst)))) fun p => ?_)
  · exact (def_rec (hx.comp DefF.fst.fst') (hG.comp (DefF.fst.fst'.fst'.pair DefF.snd)) DefF.snd (hn.comp DefF.fst.fst')).and
      (Def.eq DefF.fst.snd' (DefF.app DefF.snd (hn.comp DefF.fst.fst')))
  · by_cases hp : 0 ≤ n p.1
    · constructor
      · rintro (⟨_, F, h1, h2⟩ | ⟨h, _⟩)
        · rw [h2, recF_eq h1 hp]
        · exact absurd hp h
      · intro h
        obtain ⟨F, hF⟩ := exists_rec (x p.1) (G := G p.1) (hG.comp ((DefF.const p.1).pair DefF.id)) (n p.1) hp
        exact Or.inl ⟨hp, F, hF, by rw [h, recF_eq hF hp]⟩
    · rw [recF_neg _ _ hp]
      exact ⟨fun h => h.elim (fun h => absurd h.1 hp) And.right, fun h => Or.inr ⟨hp, h⟩⟩

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Part 8: more induction, halves, recursion over binary digits. -/

lemma Zi.strong {P : Zi M0 → Prop} (hd : Def M0 P) (hs : ∀ x, 0 ≤ x → (∀ y, 0 ≤ y → y + 1 ≤ x → P y) → P x) (x : Zi M0) (hx : 0 ≤ x) : P x := by
  have key : ∀ N : Zi M0, 0 ≤ N → ∀ y, 0 ≤ y → y + 1 ≤ N → P y := by
    refine Zi.nonneg_induction (Def.all (P := fun N y : Zi M0 => 0 ≤ y → y + 1 ≤ N → P y)
      ((Zi.dLe (DefF.const _) DefF.snd).imp ((Zi.dLe (Zi.dAdd DefF.snd (DefF.const _)) DefF.fst).imp (hd.comp DefF.snd)))) ?_ ?_
    · intro y h1 h2; exfalso; linarith
    · intro N _ ih y h1 h2
      refine hs y h1 fun z h3 h4 => ih z h3 (by linarith)
  exact key (x + 1) (by linarith) x hx le_rfl

lemma Zi.parity (x : Zi M0) : ∃ q, x = 2 * q ∨ x = 2 * q + 1 := by
  refine Zi.induction (P := fun x => ∃ q, x = 2 * q ∨ x = 2 * q + 1) ?_ ⟨0, Or.inl (by ring)⟩ ?_ ?_ x
  · exact Def.ex (P := fun x q : Zi M0 => x = 2 * q ∨ x = 2 * q + 1) ((Def.eq DefF.fst (Zi.dMul (DefF.const _) DefF.snd)).or
      (Def.eq DefF.fst (Zi.dAdd (Zi.dMul (DefF.const _) DefF.snd) (DefF.const _))))
  · rintro x ⟨q, rfl | rfl⟩
    · exact ⟨q, Or.inr rfl⟩
    · exact ⟨q + 1, Or.inl (by ring)⟩
  · rintro x ⟨q, rfl | rfl⟩
    · exact ⟨q - 1, Or.inr (by ring)⟩
    · exact ⟨q, Or.inl (by ring)⟩

lemma Zi.even_ne_odd {a b : Zi M0} : 2 * a ≠ 2 * b + 1 := by
  intro h
  rcases Zi.disc a b with g | g <;> linarith

lemma Zi.half_inj {a b : Zi M0} (h : 2 * a = 2 * b) : a = b := by linarith

/-- induction over binary digits -/
lemma Zi.bin_induction {P : Zi M0 → Prop} (hd : Def M0 P) (h1 : P 1) (h0 : ∀ n, 1 ≤ n → P n → P (2 * n))
    (h2 : ∀ n, 1 ≤ n → P n → P (2 * n + 1)) (n : Zi M0) (hn : 1 ≤ n) : P n := by
  refine Zi.strong (P := fun n => 1 ≤ n → P n) ((Zi.dLe (DefF.const _) DefF.id).imp hd) ?_ n (by linarith) hn
  intro x hx ih h
  obtain ⟨q, rfl | rfl⟩ := Zi.parity x
  · have hq : 1 ≤ q := by rcases Zi.disc 1 q with g | g <;> linarith
    exact h0 q hq (ih q (by linarith) (by linarith) hq)
  · rcases Zi.disc 1 q with g | g
    · exact h2 q g (ih q (by linarith) (by linarith) g)
    · obtain rfl : q = 0 := le_antisymm (by linarith) (by linarith)
      rwa [mul_zero, zero_add]

/-- `F` follows the digit recursion up to `N` -/
def BRec (x : α) (G0 G1 : α → α) (F : IFun M0 (Zi M0) α) (N : Zi M0) : Prop :=
  F 1 = x ∧ ∀ n, 1 ≤ n → (2 * n ≤ N → F (2 * n) = G0 (F n)) ∧ (2 * n + 1 ≤ N → F (2 * n + 1) = G1 (F n))

lemma BRec.unique {x : α} {G0 G1 : α → α} {F F' : IFun M0 (Zi M0) α} {N : Zi M0} (h : BRec x G0 G1 F N) (h' : BRec x G0 G1 F' N)
    (n : Zi M0) (hn : 1 ≤ n) : n ≤ N → F n = F' n := by
  refine Zi.bin_induction (P := fun n => n ≤ N → F n = F' n) ?_ ?_ ?_ ?_ n hn
  · exact (Zi.dLe DefF.id (DefF.const _)).imp (Def.eq (DefF.app (DefF.const F) DefF.id) (DefF.app (DefF.const F') DefF.id))
  · intro _; rw [h.1, h'.1]
  · intro n hn ih h2; rw [(h.2 n hn).1 h2, (h'.2 n hn).1 h2, ih (by linarith)]
  · intro n hn ih h2; rw [(h.2 n hn).2 h2, (h'.2 n hn).2 h2, ih (by linarith)]

lemma BRec.mono {x : α} {G0 G1 : α → α} {F : IFun M0 (Zi M0) α} {N N' : Zi M0} (h : BRec x G0 G1 F N) (hN : N' ≤ N) :
    BRec x G0 G1 F N' := ⟨h.1, fun n hn => ⟨fun h2 => (h.2 n hn).1 (h2.trans hN), fun h2 => (h.2 n hn).2 (h2.trans hN)⟩⟩

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/-- `DefF.ite` for any choice of decidability -/
lemma DefF.ite' {P : α → Prop} [DecidablePred P] {f g : α → β} (h : Def M0 P) (hf : DefF M0 f) (hg : DefF M0 g) :
    DefF M0 (fun a => if P a then f a else g a) := (DefF.ite h hf hg).congr fun a => by by_cases hp : P a <;> simp [hp]

/- Part 9: half tapes. -/

variable (M0) in
/-- the integers `≥ 0` of the model -/
def Nn : Type := {x : Zi M0 // 0 ≤ x}

lemma exists_nnDom : ∃ A : M0.V, ∀ v, M0.mem v A ↔ ∃ x : Nn M0, x.1.1 = v := by
  obtain ⟨A, hA⟩ := sep_dp (intSetV M0) (Zi.def_le (DefF.const (0 : Zi M0)) (DefF.id (α := Zi M0)))
  refine ⟨A, fun v => (hA v).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, a, h1, h2⟩; exact ⟨⟨a, h2⟩, h1⟩
  · rintro ⟨x, rfl⟩; exact ⟨x.1.2, x.1, rfl, x.2⟩

noncomputable instance : Rep M0 (Nn M0) where
  dom := (exists_nnDom (M0 := M0)).choose
  toV x := x.1.1
  inj h := Subtype.ext (Subtype.ext h)
  mem_dom v := (exists_nnDom (M0 := M0)).choose_spec v

lemma DefF.ofNn : DefF M0 (fun n : Nn M0 => n.1) := (DefF.id : DefF M0 (fun n : Nn M0 => n))
lemma DefF.toNn {f : γ → Nn M0} (h : DefF M0 (fun c => (f c).1)) : DefF M0 f := h

namespace Nn
noncomputable def zer : Nn M0 := ⟨0, le_rfl⟩
noncomputable def su (i : Nn M0) : Nn M0 := ⟨i.1 + 1, by have := i.2; linarith⟩
noncomputable def pr (i : Nn M0) : Nn M0 := ⟨if i.1 = 0 then 0 else i.1 - 1, by
  split_ifs with h
  · exact le_rfl
  · rcases Zi.disc 1 i.1 with g | g
    · linarith
    · exact absurd (le_antisymm (by linarith) i.2) h⟩

lemma pr_su (i : Nn M0) : pr (su i) = i := by
  refine Subtype.ext ?_
  have h : ¬ i.1 + 1 = 0 := by have := i.2; intro h; linarith
  simp [pr, su, h]

lemma su_ne (i : Nn M0) : ¬ su i = zer := fun h => by
  have h1 : i.1 + 1 = 0 := congrArg Subtype.val h
  have := i.2; linarith

lemma def_su : DefF M0 (su : Nn M0 → Nn M0) := DefF.toNn (Zi.defF_add DefF.ofNn (DefF.const _))
lemma def_pr : DefF M0 (pr : Nn M0 → Nn M0) := by
  have h : DefF M0 (fun i : Nn M0 => if i.1 = 0 then (0 : Zi M0) else i.1 - 1) :=
    DefF.ite' (Def.eq DefF.ofNn (DefF.const _)) (DefF.const _) (Zi.defF_sub DefF.ofNn (DefF.const _))
  exact DefF.toNn h
end Nn

variable (M0) in
/-- half tapes, read away from the head -/
abbrev Side : Type := IFun M0 (Nn M0) (Fin 2)

noncomputable instance : Nonempty (Side M0) := ifun_nonempty 0

variable (M0) in
noncomputable def bs : Side M0 := lam (fun _ => 0)
noncomputable def cons (w : Fin 2) (l : Side M0) : Side M0 := lam (fun i => if i = Nn.zer then w else l (Nn.pr i))
noncomputable def hd (l : Side M0) : Fin 2 := l Nn.zer
noncomputable def tl (l : Side M0) : Side M0 := lam (fun i => l (Nn.su i))

lemma bs_app (i : Nn M0) : bs M0 i = 0 := lam_app (DefF.const _) i
lemma cons_app (w : Fin 2) (l : Side M0) (i : Nn M0) : cons w l i = if i = Nn.zer then w else l (Nn.pr i) :=
  lam_app (DefF.ite (Def.eq DefF.id (DefF.const _)) (DefF.const _) (DefF.app (DefF.const l) Nn.def_pr)) i
lemma tl_app (l : Side M0) (i : Nn M0) : tl l i = l (Nn.su i) := lam_app (DefF.app (DefF.const l) Nn.def_su) i

@[simp] lemma hd_cons (w : Fin 2) (l : Side M0) : hd (cons w l) = w := by unfold hd; rw [cons_app, if_pos rfl]
@[simp] lemma tl_cons (w : Fin 2) (l : Side M0) : tl (cons w l) = l :=
  IFun.ext fun i => by rw [tl_app, cons_app, if_neg (Nn.su_ne i), Nn.pr_su]
@[simp] lemma hd_bs : hd (bs M0) = 0 := bs_app _
@[simp] lemma tl_bs : tl (bs M0) = bs M0 := IFun.ext fun i => by rw [tl_app, bs_app, bs_app]
@[simp] lemma cons_bs : cons 0 (bs M0) = bs M0 := IFun.ext fun i => by rw [cons_app, bs_app, bs_app]; simp
lemma dCons {w : γ → Fin 2} {l : γ → Side M0} (hw : DefF M0 w) (hl : DefF M0 l) : DefF M0 (fun c => cons (w c) (l c)) :=
  DefF.of_pointwise ((DefF.ite (Def.eq DefF.snd (DefF.const _)) (hw.comp DefF.fst)
    (DefF.app (hl.comp DefF.fst) (Nn.def_pr.comp DefF.snd))).congr fun _ => (cons_app _ _ _).symm)
lemma dHd {l : γ → Side M0} (hl : DefF M0 l) : DefF M0 (fun c => hd (l c)) := DefF.app hl (DefF.const _)
lemma dTl {l : γ → Side M0} (hl : DefF M0 l) : DefF M0 (fun c => tl (l c)) :=
  DefF.of_pointwise ((DefF.app (hl.comp DefF.fst) (Nn.def_su.comp DefF.snd)).congr fun _ => (tl_app _ _).symm)

/- Part 10: iterating a definable map an internal number of times. -/

section Iter
variable {f : α → α}

noncomputable def it (f : α → α) (c : α) (t : Zi M0) : α := recF c (fun _ c => f c) t

lemma it_zero (c : α) : it (M0 := M0) f c 0 = c := recF_zero _ _
lemma it_succ (hf : DefF M0 f) (c : α) {t : Zi M0} (ht : 0 ≤ t) : it f c (t + 1) = f (it f c t) :=
  recF_succ c (hf.comp DefF.snd) ht
lemma def_it (hf : DefF M0 f) {c : δ → α} {t : δ → Zi M0} (hc : DefF M0 c) (ht : DefF M0 t) : DefF M0 (fun d => it f (c d) (t d)) :=
  def_recF hc (hf.comp DefF.snd.snd') ht

lemma it_add (hf : DefF M0 f) (c : α) {s : Zi M0} (hs : 0 ≤ s) (t : Zi M0) (ht : 0 ≤ t) : it f c (s + t) = it f (it f c s) t := by
  refine Zi.nonneg_induction (P := fun t => it f c (s + t) = it f (it f c s) t) ?_ ?_ ?_ t ht
  · exact Def.eq (def_it hf (DefF.const _) (Zi.dAdd (DefF.const _) DefF.id)) (def_it hf (DefF.const _) DefF.id)
  · rw [add_zero, it_zero]
  · intro x hx ih
    rw [← add_assoc, it_succ hf c (by linarith), ih, it_succ hf _ hx]

variable (M0) in
/-- `c` reaches `c'` in at least `k` rounds of `f`, counted inside the model -/
def Rch (f : α → α) (k : Zi M0) (c c' : α) : Prop := ∃ t, 0 ≤ t ∧ k ≤ t ∧ it f c t = c'

lemma def_rch (hf : DefF M0 f) {k : δ → Zi M0} {c c' : δ → α} (hk : DefF M0 k) (hc : DefF M0 c) (hc' : DefF M0 c') :
    Def M0 (fun d => Rch M0 f (k d) (c d) (c' d)) :=
  Def.ex (P := fun d t => 0 ≤ t ∧ k d ≤ t ∧ it f (c d) t = c' d) ((Zi.dLe (DefF.const _) DefF.snd).and
    ((Zi.dLe (hk.comp DefF.fst) DefF.snd).and (Def.eq (def_it hf (hc.comp DefF.fst) DefF.snd) (hc'.comp DefF.fst))))

lemma Rch.refl (c : α) : Rch M0 f 0 c c := ⟨0, le_rfl, le_rfl, it_zero c⟩

lemma Rch.trans' (hf : DefF M0 f) {k l : Zi M0} {c d e : α} (h : Rch M0 f k c d) (g : Rch M0 f l d e) : Rch M0 f (k + l) c e := by
  obtain ⟨s, h1, h2, rfl⟩ := h; obtain ⟨t, h3, h4, rfl⟩ := g
  exact ⟨s + t, by linarith, by linarith, it_add hf c h1 t h3⟩

lemma Rch.weaken {k l : Zi M0} {c d : α} (h : Rch M0 f k c d) (hl : l ≤ k) : Rch M0 f l c d := by
  obtain ⟨s, h1, h2, h3⟩ := h; exact ⟨s, h1, hl.trans h2, h3⟩

lemma Rch.trans (hf : DefF M0 f) {c d e : α} (h : Rch M0 f 0 c d) (g : Rch M0 f 0 d e) : Rch M0 f 0 c e := by
  simpa using h.trans' hf g

/-- first round explicit, at least one round in total -/
lemma Rch.start (hf : DefF M0 f) {c d : α} (h : Rch M0 f 0 (f c) d) : Rch M0 f 1 c d := by
  have h1 : Rch M0 f 1 c (f c) := ⟨1, by linarith, le_rfl, by
    have := it_succ hf c (le_refl 0); rwa [zero_add, it_zero] at this⟩
  simpa using h1.trans' hf h

/-- first round explicit -/
lemma Rch.go (hf : DefF M0 f) {c d : α} (h : Rch M0 f 0 (f c) d) : Rch M0 f 0 c d := (Rch.start hf h).weaken (by linarith)

lemma Rch.then (hf : DefF M0 f) {c d e : α} (h : Rch M0 f 1 c d) (g : Rch M0 f 0 d e) : Rch M0 f 1 c e := by
  simpa using h.trans' hf g

lemma it_fix (hf : DefF M0 f) {c : α} (h : f c = c) (t : Zi M0) (ht : 0 ≤ t) : it f c t = c := by
  refine Zi.nonneg_induction (P := fun t => it f c t = c) (Def.eq (def_it hf (DefF.const _) DefF.id) (DefF.const _)) (it_zero c) ?_ t ht
  intro x hx ih
  rw [it_succ hf c hx, ih, h]

/-- Progress: if configurations in `P` are live and always lead to another one in `P`, the whole orbit is live. -/
lemma live_of_progress (hf : DefF M0 f) {Lv P : α → Prop} (hdead : ∀ c, ¬ Lv c → f c = c) (hd : Def M0 P) (hl : ∀ c, P c → Lv c) {s : α}
    (h0 : ∃ c, Rch M0 f 0 s c ∧ P c) (hp : ∀ c, P c → ∃ c', Rch M0 f 1 c c' ∧ P c') (t : Zi M0) (ht : 0 ≤ t) : Lv (it f s t) := by
  have late : ∀ N : Zi M0, 0 ≤ N → ∃ c, Rch M0 f N s c ∧ P c := by
    refine Zi.nonneg_induction (Def.ex (P := fun N c => Rch M0 f N s c ∧ P c)
      ((def_rch hf DefF.fst (DefF.const _) DefF.snd).and (hd.comp DefF.snd))) h0 ?_
    rintro N _ ⟨c, h1, h2⟩
    obtain ⟨c', h3, h4⟩ := hp c h2
    exact ⟨c', h1.trans' hf h3, h4⟩
  by_contra hn
  obtain ⟨c, ⟨u, hu0, hu, rfl⟩, hc⟩ := late t ht
  have e : it f s u = it f s t := by
    have := it_add hf s ht (u - t) (by linarith)
    rw [it_fix hf (hdead _ hn) _ (by linarith)] at this
    rwa [show t + (u - t) = u by ring] at this
  rw [e] at hc
  exact hn (hl _ hc)

end Iter

/- Part 11: machines on two half tapes, without head position. -/

variable (M0) in
abbrev HCf (n : ℕ) : Type := Fin n × Side M0 × Fin 2 × Side M0

noncomputable def hst {n : ℕ} (tb : Program n) (c : HCf M0 n) : HCf M0 n :=
  match tb.get (c.1, c.2.2.1) with
  | some m => if m.left then (m.state, tl c.2.1, hd c.2.1, cons m.write c.2.2.2) else (m.state, cons m.write c.2.1, hd c.2.2.2, tl c.2.2.2)
  | none => c

lemma def_hst {n : ℕ} (tb : Program n) : DefF M0 (hst (M0 := M0) tb) := by
  refine DefF.of_graph (Def.congr (Def.fin_ex (P := fun (k : Fin n × Fin 2) (c : HCf M0 n × HCf M0 n) =>
    (c.1.1, c.1.2.2.1) = k ∧ c.2 = (match tb.get k with
      | some m => if m.left then (m.state, tl c.1.2.1, hd c.1.2.1, cons m.write c.1.2.2.2) else (m.state, cons m.write c.1.2.1, hd c.1.2.2.2, tl c.1.2.2.2)
      | none => c.1)) fun k => (Def.eq (DefF.fst.fst'.pair DefF.fst.snd'.snd'.fst') (DefF.const _)).and (Def.eq DefF.snd ?_)) fun c => ?_)
  · have hl : DefF M0 (fun c : HCf M0 n × HCf M0 n => c.1.2.1) := DefF.fst.snd'.fst'
    have hr : DefF M0 (fun c : HCf M0 n × HCf M0 n => c.1.2.2.2) := DefF.fst.snd'.snd'.snd'
    cases tb.get k with
    | none => exact DefF.fst
    | some m =>
      dsimp only
      cases m.left
      · exact (DefF.const m.state).pair ((dCons (DefF.const m.write) hl).pair ((dHd hr).pair (dTl hr)))
      · exact (DefF.const m.state).pair ((dTl hl).pair ((dHd hl).pair (dCons (DefF.const m.write) hr)))
  · constructor
    · rintro ⟨k, rfl, h2⟩; exact h2
    · intro h; exact ⟨_, rfl, h⟩

/-- the two half tapes seen from position `p` -/
def View (p : Zi M0) (T : Tp M0) (l : Side M0) (s : Fin 2) (r : Side M0) : Prop :=
  T p = s ∧ (∀ i : Nn M0, T (p + 1 + i.1) = r i) ∧ ∀ i : Nn M0, T (p - 1 - i.1) = l i

lemma View.right {p : Zi M0} {T : Tp M0} {l r : Side M0} {s : Fin 2} (h : View p T l s r) (w : Fin 2) :
    View (p + 1) (T.upd p w) (cons w l) (hd r) (tl r) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [IFun.upd_app, if_neg (by intro h; linarith)]
    have := h2 Nn.zer
    rwa [show p + 1 + (Nn.zer : Nn M0).1 = p + 1 from add_zero _] at this
  · have := i.2
    rw [IFun.upd_app, if_neg (by intro h; linarith), tl_app, ← h2]
    congr 1; change _ = p + 1 + (i.1 + 1); ring
  · rw [IFun.upd_app, cons_app]
    by_cases h : i = Nn.zer
    · rw [if_pos h, if_pos (by rw [h]; change p + 1 - 1 - 0 = p; ring)]
    · have h' : ¬ i.1 = 0 := fun e => h (Subtype.ext e)
      rw [if_neg h, if_neg (fun e => h' (by linarith)), ← h3]
      congr 1; simp only [Nn.pr, h', if_false]; ring

lemma View.left {p : Zi M0} {T : Tp M0} {l r : Side M0} {s : Fin 2} (h : View p T l s r) (w : Fin 2) :
    View (p - 1) (T.upd p w) (tl l) (hd l) (cons w r) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [IFun.upd_app, if_neg (by intro h; linarith)]
    have := h3 Nn.zer
    rwa [show p - 1 - (Nn.zer : Nn M0).1 = p - 1 from sub_zero _] at this
  · rw [IFun.upd_app, cons_app]
    by_cases h : i = Nn.zer
    · rw [if_pos h, if_pos (by rw [h]; change p - 1 + 1 + 0 = p; ring)]
    · have h' : ¬ i.1 = 0 := fun e => h (Subtype.ext e)
      rw [if_neg h, if_neg (fun e => h' (by linarith)), ← h2]
      congr 1; simp only [Nn.pr, h', if_false]; ring
  · have := i.2
    rw [IFun.upd_app, if_neg (by intro h; linarith), tl_app, ← h3]
    congr 1; change _ = p - 1 - (i.1 + 1); ring

lemma def_view {p : δ → Zi M0} {T : δ → Tp M0} {l r : δ → Side M0} {s : δ → Fin 2} (hp : DefF M0 p) (hT : DefF M0 T)
    (hl : DefF M0 l) (hs : DefF M0 s) (hr : DefF M0 r) : Def M0 (fun d => View (p d) (T d) (l d) (s d) (r d)) := by
  have h2 : DefF M0 (fun x : δ × Nn M0 => x.2.1) := DefF.ofNn.comp DefF.snd
  refine (Def.eq (DefF.app hT hp) hs).and ((Def.all (P := fun d (i : Nn M0) => (T d) (p d + 1 + i.1) = (r d) i) ?_).and
    (Def.all (P := fun d (i : Nn M0) => (T d) (p d - 1 - i.1) = (l d) i) ?_))
  · exact Def.eq (DefF.app (hT.comp DefF.fst) (Zi.dAdd (Zi.dAdd (hp.comp DefF.fst) (DefF.const _)) h2)) (DefF.app (hr.comp DefF.fst) DefF.snd)
  · exact Def.eq (DefF.app (hT.comp DefF.fst) (Zi.dSub (Zi.dSub (hp.comp DefF.fst) (DefF.const _)) h2)) (DefF.app (hl.comp DefF.fst) DefF.snd)

/-- The progress argument on half tapes: the form in which published proofs for single machines are written. -/
theorem h_progress {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} (hm : Matches M tb) (P : HCf M0 n → Prop) (hdP : Def M0 P)
    (hl : ∀ c, P c → tb.get (c.1, c.2.2.1) ≠ none) (h0 : ∃ c, Rch M0 (hst tb) 0 (0, bs M0, 0, bs M0) c ∧ P c)
    (hp : ∀ c, P c → ∃ c', Rch M0 (hst tb) 1 c c' ∧ P c') : HasNonHaltingInvariant M0 M := by
  have hf := def_hst (M0 := M0) tb
  have live := live_of_progress hf (Lv := fun c => tb.get (c.1, c.2.2.1) ≠ none) (P := P)
    (fun c hc => by push Not at hc; unfold hst; rw [hc]) hdP hl h0 hp
  refine invariant_of_good hm (fun q p T => ∃ t : Zi M0, ∃ l : Side M0, ∃ s : Fin 2, ∃ r : Side M0, 0 ≤ t ∧
    it (hst tb) (0, bs M0, 0, bs M0) t = (q, l, s, r) ∧ View p T l s r) ?_ ?_ ?_
  · refine Def.ex (Def.ex (Def.ex (Def.ex ?_)))
    exact (Zi.dLe (DefF.const _) DefF.fst.fst'.fst'.snd').and ((Def.eq (def_it hf (DefF.const _) DefF.fst.fst'.fst'.snd')
      (DefF.fst.fst'.fst'.fst'.fst'.pair (DefF.fst.fst'.snd'.pair (DefF.fst.snd'.pair DefF.snd)))).and
      (def_view DefF.fst.fst'.fst'.fst'.snd'.fst' DefF.fst.fst'.fst'.fst'.snd'.snd' DefF.fst.fst'.snd' DefF.fst.snd' DefF.snd))
  · exact ⟨0, bs M0, 0, bs M0, le_rfl, it_zero _, blank_app _, fun i => (blank_app _).trans (bs_app _).symm, fun i => (blank_app _).trans (bs_app _).symm⟩
  · rintro q p T ⟨t, l, s, r, ht, e, hv⟩
    have h1 := live t ht
    rw [e] at h1
    obtain ⟨m, hm'⟩ := Option.ne_none_iff_exists'.mp h1
    refine ⟨m, by rw [hv.1]; exact hm', t + 1, ?_⟩
    have h2 : hst tb (q, l, s, r) = if m.left then (m.state, tl l, hd l, cons m.write r) else (m.state, cons m.write l, hd r, tl r) := by
      unfold hst; dsimp only at hm' ⊢; rw [hm']
    cases hml : m.left with
    | true =>
      rw [hml] at h2
      exact ⟨_, _, _, by linarith, by rw [it_succ hf _ ht, e, h2]; rfl, hv.left _⟩
    | false =>
      rw [hml] at h2
      exact ⟨_, _, _, by linarith, by rw [it_succ hf _ ht, e, h2]; rfl, hv.right _⟩

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Skelet 17, part 1: halves, powers of two, rounded quotients, 2-adic valuation inside the model. -/

noncomputable def hf (x : Zi M0) : Zi M0 := (Zi.parity x).choose

@[simp] lemma hf_even (q : Zi M0) : hf (2 * q) = q := by
  rcases (Zi.parity (2 * q)).choose_spec with h | h
  · exact (Zi.half_inj h).symm
  · exact absurd h Zi.even_ne_odd
@[simp] lemma hf_odd (q : Zi M0) : hf (2 * q + 1) = q := by
  rcases (Zi.parity (2 * q + 1)).choose_spec with h | h
  · exact absurd h.symm Zi.even_ne_odd
  · exact (Zi.half_inj (add_right_cancel h)).symm

lemma hf_of_even {x q : Zi M0} (h : x = 2 * q) : hf x = q := by rw [h, hf_even]
lemma hf_of_odd {x q : Zi M0} (h : x = 2 * q + 1) : hf x = q := by rw [h, hf_odd]

lemma dHf {f : γ → Zi M0} (hf' : DefF M0 f) : DefF M0 (fun c => hf (f c)) := by
  have key : DefF M0 (hf : Zi M0 → Zi M0) := DefF.of_graph (((Def.eq DefF.fst (Zi.dMul (DefF.const (2 : Zi M0)) DefF.snd)).or
    (Def.eq DefF.fst (Zi.dAdd (Zi.dMul (DefF.const (2 : Zi M0)) DefF.snd) (DefF.const (1 : Zi M0))))).congr fun p => by
      constructor
      · rintro (h | h)
        · exact (hf_of_even h).symm
        · exact (hf_of_odd h).symm
      · intro h; rw [h]; exact (Zi.parity p.1).choose_spec)
  exact key.comp hf'

/-- powers of two -/
noncomputable def pw (n : Zi M0) : Zi M0 := recF 1 (fun _ x => 2 * x) n
lemma dPw {f : γ → Zi M0} (hf' : DefF M0 f) : DefF M0 (fun c => pw (f c)) :=
  def_recF (DefF.const _) (Zi.dMul (DefF.const _) DefF.snd.snd') hf'
lemma pw_zero : pw (0 : Zi M0) = 1 := recF_zero _ _
lemma pw_two {m n : Zi M0} (h : m = n + 1) (hn : 0 ≤ n) : pw m = 2 * pw n := by
  rw [h]
  exact recF_succ 1 (show DefF M0 (fun p : Zi M0 × Zi M0 => 2 * p.2) from Zi.dMul (DefF.const _) DefF.snd) hn
lemma pw_pos (n : Zi M0) (hn : 0 ≤ n) : 1 ≤ pw n := by
  refine Zi.nonneg_induction (Zi.dLe (DefF.const _) (dPw DefF.id)) (by rw [pw_zero]) ?_ n hn
  intro x hx ih; rw [pw_two rfl hx]; linarith
lemma pw_mono {m n : Zi M0} (hm : 0 ≤ m) (h : m ≤ n) : pw m ≤ pw n := by
  have key : ∀ d : Zi M0, 0 ≤ d → pw m ≤ pw (m + d) := by
    refine Zi.nonneg_induction (Zi.dLe (DefF.const _) (dPw (Zi.dAdd (DefF.const _) DefF.id))) (by rw [add_zero]) ?_
    intro x hx ih
    rw [pw_two (m := m + (x + 1)) (n := m + x) (by ring) (by linarith)]
    have := pw_pos (m + x) (by linarith)
    linarith
  have := key (n - m) (by linarith)
  rwa [show m + (n - m) = n by ring] at this
lemma lt_of_pw_lt {m n : Zi M0} (hn : 0 ≤ n) (h : pw m + 1 ≤ pw n) : m + 1 ≤ n := by
  rcases Zi.disc n m with g | g
  · have := pw_mono hn g; exfalso; linarith
  · exact g

/-- `V v z`: the number `z` is `2 ^ v` times an odd number -/
def V (v z : Zi M0) : Prop := ∃ w, z = pw v * (2 * w + 1)
lemma dV {f g : γ → Zi M0} (h1 : DefF M0 f) (h2 : DefF M0 g) : Def M0 (fun c => V (f c) (g c)) :=
  Def.ex (P := fun c w => g c = pw (f c) * (2 * w + 1)) (Def.eq (h2.comp DefF.fst)
    (Zi.dMul (dPw (h1.comp DefF.fst)) (Zi.dAdd (Zi.dMul (DefF.const _) DefF.snd) (DefF.const _))))

lemma V_zero (w : Zi M0) : V 0 (2 * w + 1) := ⟨w, by rw [pw_zero, one_mul]⟩
lemma V_double {v z : Zi M0} (hv : 0 ≤ v) (h : V v z) : V (v + 1) (2 * z) := by
  obtain ⟨w, rfl⟩ := h; exact ⟨w, by rw [pw_two rfl hv]; ring⟩
lemma V_even {v z : Zi M0} (hv : 0 ≤ v) (h : V v (2 * z)) : ∃ v', 0 ≤ v' ∧ v = v' + 1 ∧ V v' z := by
  obtain ⟨w, hw⟩ := h
  rcases Zi.disc v 0 with g | g
  · obtain rfl : v = 0 := le_antisymm g hv
    rw [pw_zero, one_mul] at hw; exact absurd hw Zi.even_ne_odd
  · refine ⟨v - 1, by linarith, by ring, w, ?_⟩
    rw [pw_two (m := v) (n := v - 1) (by ring) (by linarith)] at hw
    exact Zi.half_inj (by rw [hw]; ring)
lemma V_odd {v z : Zi M0} (hv : 0 ≤ v) (h : V v (2 * z + 1)) : v = 0 := by
  obtain ⟨w, hw⟩ := h
  rcases Zi.disc v 0 with g | g
  · exact le_antisymm g hv
  · rw [pw_two (m := v) (n := v - 1) (by ring) (by linarith)] at hw
    exact absurd (by rw [hw]; ring : 2 * (pw (v - 1) * (2 * w + 1)) = 2 * z + 1) Zi.even_ne_odd
lemma V_neg {v z : Zi M0} (h : V v z) : V v (-z) := by
  obtain ⟨w, rfl⟩ := h; exact ⟨-w - 1, by ring⟩

lemma V_exists (z : Zi M0) (hz : z ≠ 0) : ∃ v, 0 ≤ v ∧ V v z := by
  have key : ∀ z : Zi M0, 1 ≤ z → ∃ v, 0 ≤ v ∧ V v z := by
    refine Zi.bin_induction (P := fun z : Zi M0 => ∃ v, 0 ≤ v ∧ V v z)
      (Def.ex (P := fun z v : Zi M0 => 0 ≤ v ∧ V v z) ((Zi.dLe (DefF.const _) DefF.snd).and (dV DefF.snd DefF.fst))) ?_ ?_ ?_
    · have := V_zero (M0 := M0) 0
      rw [mul_zero, zero_add] at this
      exact ⟨0, le_rfl, this⟩
    · rintro n _ ⟨v, h1, h2⟩; exact ⟨v + 1, by linarith, V_double h1 h2⟩
    · intro n _ _; exact ⟨0, le_rfl, V_zero n⟩
  rcases Zi.disc 1 z with g | g
  · exact key z g
  · obtain ⟨v, h1, h2⟩ := key (-z) (by
      rcases Zi.disc z (-1) with g' | g'
      · linarith
      · exact absurd (le_antisymm (by linarith) (by linarith)) hz)
    have := V_neg h2
    rw [neg_neg] at this
    exact ⟨v, h1, this⟩

lemma V_unique (v : Zi M0) (hv : 0 ≤ v) : ∀ v' z : Zi M0, 0 ≤ v' → V v z → V v' z → v = v' := by
  refine Zi.nonneg_induction (P := fun v => ∀ v' z : Zi M0, 0 ≤ v' → V v z → V v' z → v = v') ?_ ?_ ?_ v hv
  · refine Def.all (Def.all ?_)
    exact (Zi.dLe (DefF.const _) DefF.fst.snd').imp ((dV DefF.fst.fst' DefF.snd).imp ((dV DefF.fst.snd' DefF.snd).imp (Def.eq DefF.fst.fst' DefF.fst.snd')))
  · rintro v' z h0 ⟨w, hw⟩ h2
    rw [pw_zero, one_mul] at hw
    rw [hw] at h2; exact (V_odd h0 h2).symm
  · intro x hx ih v' z h0 h1 h2
    obtain ⟨q, rfl | rfl⟩ := Zi.parity z
    · obtain ⟨a, ha, e1, h3⟩ := V_even (by linarith) h1
      obtain ⟨b, hb, e2, h4⟩ := V_even h0 h2
      rw [ih b q hb (by rwa [show x = a by linarith]) h4, e2]
    · have := V_odd (by linarith) h1; exfalso; linarith

lemma V_lt {v z L : Zi M0} (hL : 0 ≤ L) (hv : 0 ≤ v) (h : V v z) (h1 : -pw L + 1 ≤ z) (h2 : z + 1 ≤ pw L) : v + 1 ≤ L := by
  refine lt_of_pw_lt hL ?_
  obtain ⟨w, rfl⟩ := h
  have hp := pw_pos v hv
  rcases Zi.disc 0 w with g | g
  · nlinarith
  · nlinarith

/-- nearest integer to `z / 2 ^ j`, for `j ≥ 1` -/
noncomputable def ro (j z : Zi M0) : Zi M0 := hf (it hf z (j - 1) + 1)

lemma dHfB : DefF M0 (hf : Zi M0 → Zi M0) := dHf DefF.id
lemma dRo {f g : γ → Zi M0} (h1 : DefF M0 f) (h2 : DefF M0 g) : DefF M0 (fun c => ro (f c) (g c)) :=
  dHf (Zi.dAdd (def_it dHfB h2 (Zi.dSub h1 (DefF.const _))) (DefF.const _))
lemma ro_one (z : Zi M0) : ro 1 z = hf (z + 1) := by unfold ro; rw [sub_self, it_zero]
lemma ro_succ {j : Zi M0} (hj : 1 ≤ j) (z : Zi M0) : ro (j + 1) z = ro j (hf z) := by
  unfold ro
  rw [show j + 1 - 1 = 1 + (j - 1) by ring, it_add dHfB z (by linarith) (j - 1) (by linarith)]
  have := it_succ dHfB z (le_refl (0 : Zi M0))
  rw [zero_add, it_zero] at this
  rw [this]

/-- induction over `j ≥ 1` -/
lemma ind1 {P : Zi M0 → Prop} (hd : Def M0 P) (h1 : P 1) (hs : ∀ j, 1 ≤ j → P j → P (j + 1)) (j : Zi M0) (hj : 1 ≤ j) : P j := by
  have := Zi.nonneg_induction (P := fun x => P (x + 1)) (hd.comp (Zi.dAdd DefF.id (DefF.const _))) (by rwa [zero_add])
    (fun x hx h => hs (x + 1) (by linarith) h) (j - 1) (by linarith)
  rwa [sub_add_cancel] at this

/-- the rounded quotient jumps exactly at `j = v + 1` -/
lemma ro_step (j : Zi M0) (hj : 1 ≤ j) : ∀ v z : Zi M0, 0 ≤ v → V v (z + 1) → ro j (z + 1) = ro j z + if j = v + 1 then 1 else 0 := by
  refine ind1 (P := fun j => ∀ v z : Zi M0, 0 ≤ v → V v (z + 1) → ro j (z + 1) = ro j z + if j = v + 1 then 1 else 0) ?_ ?_ ?_ j hj
  · refine Def.all (Def.all ?_)
    have hz1 : DefF M0 (fun c : (Zi M0 × Zi M0) × Zi M0 => c.2 + 1) := Zi.dAdd DefF.snd (DefF.const _)
    refine (Zi.dLe (DefF.const _) DefF.fst.snd').imp ((dV DefF.fst.snd' hz1).imp (Def.eq (dRo DefF.fst.fst' hz1) (Zi.dAdd (dRo DefF.fst.fst' DefF.snd) ?_)))
    exact DefF.ite' (Def.eq DefF.fst.fst' (Zi.dAdd DefF.fst.snd' (DefF.const _))) (DefF.const _) (DefF.const _)
  · intro v z hv h
    rw [ro_one, ro_one]
    obtain ⟨m, rfl | rfl⟩ := Zi.parity z
    · rw [V_odd hv h, zero_add, if_pos rfl, hf_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hf_even]
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h ⊢
      obtain ⟨v', h1, h2, _⟩ := V_even hv h
      rw [if_neg (by intro h; linarith), hf_even, hf_odd, add_zero]
  · intro j hj ih v z hv h
    rw [ro_succ hj, ro_succ hj]
    obtain ⟨m, rfl | rfl⟩ := Zi.parity z
    · rw [V_odd hv h, if_neg (by intro h; linarith), hf_odd, hf_even, add_zero]
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring] at h ⊢
      obtain ⟨v', h1, h2, h3⟩ := V_even hv h
      rw [hf_even, hf_odd, ih v' m h1 h3, h2]
      congr 1
      by_cases e : j = v' + 1
      · rw [if_pos e, if_pos (by rw [e])]
      · rw [if_neg e, if_neg fun h => e (by linarith)]

lemma ro_zero (j : Zi M0) (hj : 1 ≤ j) : ro j 0 = 0 := by
  refine ind1 (P := fun j : Zi M0 => ro j 0 = 0) (Def.eq (dRo DefF.id (DefF.const _)) (DefF.const _)) ?_ ?_ j hj
  · rw [ro_one, zero_add]; exact hf_of_odd (by ring)
  · intro j hj ih; rw [ro_succ hj, hf_of_even (q := 0) (by ring), ih]

/-- `ro j (-1 - h) = - ro j h`: the two directions of counting are one -/
lemma ro_flip (j : Zi M0) (hj : 1 ≤ j) : ∀ h : Zi M0, ro j (-1 - h) = -ro j h := by
  refine ind1 (P := fun j => ∀ h : Zi M0, ro j (-1 - h) = -ro j h) ?_ ?_ ?_ j hj
  · exact Def.all (Def.eq (dRo DefF.fst (Zi.dSub (DefF.const _) DefF.snd)) (Zi.dNeg (dRo DefF.fst DefF.snd)))
  · intro h
    rw [ro_one, ro_one]
    obtain ⟨m, rfl | rfl⟩ := Zi.parity h
    · rw [hf_odd]; exact hf_of_even (by ring)
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hf_even]; exact hf_of_odd (by ring)
  · intro j hj ih h
    rw [ro_succ hj, ro_succ hj, ← ih]
    congr 1
    obtain ⟨m, rfl | rfl⟩ := Zi.parity h
    · rw [hf_even]; exact hf_of_odd (by ring)
    · rw [hf_odd]; exact hf_of_even (by ring)

lemma ro_neg1 (j : Zi M0) (hj : 1 ≤ j) : ro j (-1) = 0 := by
  have := ro_flip j hj 0
  rwa [sub_zero, ro_zero j hj, neg_zero] at this

def Ev (x : Zi M0) : Prop := ∃ q, x = 2 * q
def Od (x : Zi M0) : Prop := ∃ q, x = 2 * q + 1
lemma dEv {f : γ → Zi M0} (h : DefF M0 f) : Def M0 (fun c => Ev (f c)) :=
  Def.ex (P := fun c q => f c = 2 * q) (Def.eq (h.comp DefF.fst) (Zi.dMul (DefF.const _) DefF.snd))
lemma dOd {f : γ → Zi M0} (h : DefF M0 f) : Def M0 (fun c => Od (f c)) :=
  Def.ex (P := fun c q => f c = 2 * q + 1) (Def.eq (h.comp DefF.fst) (Zi.dAdd (Zi.dMul (DefF.const _) DefF.snd) (DefF.const _)))

/-- parity of the rounded quotients of a number of valuation `v` -/
lemma ro_parity (j : Zi M0) (hj : 1 ≤ j) : ∀ v z : Zi M0, 0 ≤ v → V v z → (j + 1 ≤ v → Ev (ro j z)) ∧ (j = v → Od (ro j z)) := by
  refine ind1 (P := fun j => ∀ v z : Zi M0, 0 ≤ v → V v z → (j + 1 ≤ v → Ev (ro j z)) ∧ (j = v → Od (ro j z))) ?_ ?_ ?_ j hj
  · refine Def.all (Def.all ?_)
    have hr : DefF M0 (fun c : (Zi M0 × Zi M0) × Zi M0 => ro c.1.1 c.2) := dRo DefF.fst.fst' DefF.snd
    exact (Zi.dLe (DefF.const _) DefF.fst.snd').imp ((dV DefF.fst.snd' DefF.snd).imp
      (((Zi.dLe (Zi.dAdd DefF.fst.fst' (DefF.const _)) DefF.fst.snd').imp (dEv hr)).and ((Def.eq DefF.fst.fst' DefF.fst.snd').imp (dOd hr))))
  · intro v z hv h
    rw [ro_one]
    obtain ⟨m, rfl | rfl⟩ := Zi.parity z
    · obtain ⟨v', h1, h2, h3⟩ := V_even hv h
      rw [hf_odd]
      constructor
      · intro h4
        obtain ⟨q, rfl | rfl⟩ := Zi.parity m
        · exact ⟨q, rfl⟩
        · have := V_odd h1 h3; exfalso; linarith
      · intro h4
        obtain rfl : v' = 0 := by linarith
        obtain ⟨w, hw⟩ := h3
        exact ⟨w, by rw [hw, pw_zero, one_mul]⟩
    · have := V_odd hv h
      exact ⟨fun h => by exfalso; linarith, fun h => by exfalso; linarith⟩
  · intro j hj ih v z hv h
    rw [ro_succ hj]
    obtain ⟨m, rfl | rfl⟩ := Zi.parity z
    · obtain ⟨v', h1, h2, h3⟩ := V_even hv h
      rw [hf_even]
      exact ⟨fun h => (ih v' m h1 h3).1 (by linarith), fun h => (ih v' m h1 h3).2 (by linarith)⟩
    · have := V_odd hv h
      exact ⟨fun h => by exfalso; linarith, fun h => by exfalso; linarith⟩

lemma hf_add (a b : Zi M0) : hf (a + 2 * b) = hf a + b := by
  obtain ⟨m, rfl | rfl⟩ := Zi.parity a
  · rw [hf_even]; exact hf_of_even (by ring)
  · rw [hf_odd]; exact hf_of_odd (by ring)

lemma ro_shift (j : Zi M0) (hj : 1 ≤ j) : ∀ K z w : Zi M0, j ≤ K → ro j (z + w * pw K) = ro j z + w * pw (K - j) := by
  refine ind1 (P := fun j => ∀ K z w : Zi M0, j ≤ K → ro j (z + w * pw K) = ro j z + w * pw (K - j)) ?_ ?_ ?_ j hj
  · refine Def.all (Def.all (Def.all ?_))
    refine (Zi.dLe DefF.fst.fst'.fst' DefF.fst.fst'.snd').imp (Def.eq (dRo DefF.fst.fst'.fst' ?_) (Zi.dAdd (dRo DefF.fst.fst'.fst' DefF.fst.snd') ?_))
    · exact Zi.dAdd DefF.fst.snd' (Zi.dMul DefF.snd (dPw DefF.fst.fst'.snd'))
    · exact Zi.dMul DefF.snd (dPw (Zi.dSub DefF.fst.fst'.snd' DefF.fst.fst'.fst'))
  · intro K z w h
    rw [ro_one, ro_one, pw_two (m := K) (n := K - 1) (by ring) (by linarith), ← hf_add]
    congr 1; ring
  · intro j hj ih K z w h
    rw [ro_succ hj, ro_succ hj, pw_two (m := K) (n := K - 1) (by ring) (by linarith),
      show z + w * (2 * pw (K - 1)) = z + 2 * (w * pw (K - 1)) by ring, hf_add, ih (K - 1) (hf z) w (by linarith)]
    congr 3; ring

/-- small arguments round to 0 -/
lemma ro_small (j : Zi M0) (hj : 0 ≤ j) : ∀ z : Zi M0, -pw j ≤ z → z + 1 ≤ pw j → ro (j + 1) z = 0 := by
  refine Zi.nonneg_induction (P := fun j => ∀ z : Zi M0, -pw j ≤ z → z + 1 ≤ pw j → ro (j + 1) z = 0) ?_ ?_ ?_ j hj
  · refine Def.all ((Zi.dLe (Zi.dNeg (dPw DefF.fst)) DefF.snd).imp ((Zi.dLe (Zi.dAdd DefF.snd (DefF.const _)) (dPw DefF.fst)).imp
      (Def.eq (dRo (Zi.dAdd DefF.fst (DefF.const _)) DefF.snd) (DefF.const _))))
  · intro z h1 h2
    rw [pw_zero] at h1 h2
    rw [zero_add, ro_one]
    rcases Zi.disc 0 z with g | g
    · obtain rfl : z = 0 := le_antisymm (by linarith) g
      exact hf_of_odd (by ring)
    · obtain rfl : z = -1 := le_antisymm (by linarith) h1
      exact hf_of_even (by ring)
  · intro j hj ih z h1 h2
    rw [pw_two rfl hj] at h1 h2
    rw [ro_succ (by linarith)]
    obtain ⟨m, rfl | rfl⟩ := Zi.parity z
    · rw [hf_even]; refine ih m (by linarith) ?_
      rcases Zi.disc (m + 1) (pw j) with g | g
      · exact g
      · exfalso; linarith
    · rw [hf_odd]; refine ih m ?_ (by linarith)
      rcases Zi.disc (-pw j) m with g | g
      · exact g
      · exfalso; linarith

lemma ro_mono (j : Zi M0) (hj : 1 ≤ j) {z z' : Zi M0} (h : z ≤ z') : ro j z ≤ ro j z' := by
  have one : ∀ z : Zi M0, ro j z ≤ ro j (z + 1) := by
    intro z
    by_cases h0 : z + 1 = 0
    · obtain rfl : z = -1 := by linarith
      rw [neg_add_cancel, ro_zero j hj, ro_neg1 j hj]
    · obtain ⟨v, h1, h2⟩ := V_exists (z + 1) h0
      rw [ro_step j hj v z h1 h2]
      split_ifs <;> linarith
  have key : ∀ d : Zi M0, 0 ≤ d → ro j z ≤ ro j (z + d) := by
    refine Zi.nonneg_induction (Zi.dLe (DefF.const _) (dRo (DefF.const _) (Zi.dAdd (DefF.const _) DefF.id))) (by rw [add_zero]) ?_
    intro x _ ih
    rw [← add_assoc]; exact ih.trans (one _)
  have := key (z' - z) (by linarith)
  rwa [show z + (z' - z) = z' by ring] at this

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Skelet 17, part 2: the machine works on a list of unary counters. -/

def sk17Prog : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, true⟩), ((1, 1), ⟨4, 1, false⟩), ((2, 0), ⟨3, 0, true⟩),
  ((2, 1), ⟨2, 1, true⟩), ((3, 0), ⟨0, 1, false⟩), ((3, 1), ⟨1, 1, true⟩), ((4, 0), ⟨1, 0, false⟩), ((4, 1), ⟨0, 0, false⟩)]

section
variable (l r : Side M0)
lemma k_A0 : hst sk17Prog (0, l, 0, r) = (1, cons 1 l, hd r, tl r) := rfl
lemma k_B0 : hst sk17Prog (1, l, 0, r) = (2, tl l, hd l, cons 0 r) := rfl
lemma k_B1 : hst sk17Prog (1, l, 1, r) = (4, cons 1 l, hd r, tl r) := rfl
lemma k_C0 : hst sk17Prog (2, l, 0, r) = (3, tl l, hd l, cons 0 r) := rfl
lemma k_C1 : hst sk17Prog (2, l, 1, r) = (2, tl l, hd l, cons 1 r) := rfl
lemma k_D0 : hst sk17Prog (3, l, 0, r) = (0, cons 1 l, hd r, tl r) := rfl
lemma k_D1 : hst sk17Prog (3, l, 1, r) = (1, tl l, hd l, cons 1 r) := rfl
lemma k_E0 : hst sk17Prog (4, l, 0, r) = (1, cons 0 l, hd r, tl r) := rfl
lemma k_E1 : hst sk17Prog (4, l, 1, r) = (0, cons 0 l, hd r, tl r) := rfl
end

variable (M0) in
abbrev Ls : Type := IFun M0 (Zi M0) (Zi M0)

noncomputable def rp (n : Zi M0) (s : Side M0) : Side M0 := recF s (fun _ s => cons 0 (cons 1 s)) n
noncomputable def rq (n : Zi M0) (s : Side M0) : Side M0 := recF s (fun _ s => cons 1 (cons 0 s)) n

lemma dRp {n : γ → Zi M0} {s : γ → Side M0} (hn : DefF M0 n) (hs : DefF M0 s) : DefF M0 (fun c => rp (n c) (s c)) :=
  def_recF (G := fun _ _ s => cons 0 (cons 1 s)) hs (dCons (DefF.const _) (dCons (DefF.const _) DefF.snd.snd')) hn
lemma dRq {n : γ → Zi M0} {s : γ → Side M0} (hn : DefF M0 n) (hs : DefF M0 s) : DefF M0 (fun c => rq (n c) (s c)) :=
  def_recF (G := fun _ _ s => cons 1 (cons 0 s)) hs (dCons (DefF.const _) (dCons (DefF.const _) DefF.snd.snd')) hn

@[simp] lemma rp_zero (s : Side M0) : rp 0 s = s := recF_zero _ _
@[simp] lemma rq_zero (s : Side M0) : rq 0 s = s := recF_zero _ _
lemma rp_succ {n : Zi M0} (hn : 0 ≤ n) (s : Side M0) : rp (n + 1) s = cons 0 (cons 1 (rp n s)) :=
  recF_succ s (show DefF M0 (fun p : Zi M0 × Side M0 => cons 0 (cons 1 p.2)) from dCons (DefF.const _) (dCons (DefF.const _) DefF.snd)) hn
lemma rq_succ {n : Zi M0} (hn : 0 ≤ n) (s : Side M0) : rq (n + 1) s = cons 1 (cons 0 (rq n s)) :=
  recF_succ s (show DefF M0 (fun p : Zi M0 × Side M0 => cons 1 (cons 0 p.2)) from dCons (DefF.const _) (dCons (DefF.const _) DefF.snd)) hn
lemma rp_comm {n : Zi M0} (hn : 0 ≤ n) (s : Side M0) : rp n (cons 0 (cons 1 s)) = cons 0 (cons 1 (rp n s)) := by
  refine Zi.nonneg_induction (P := fun n : Zi M0 => rp n (cons 0 (cons 1 s)) = cons 0 (cons 1 (rp n s))) ?_ (by simp) ?_ n hn
  · exact Def.eq (dRp DefF.id (DefF.const _)) (dCons (DefF.const _) (dCons (DefF.const _) (dRp DefF.id (DefF.const _))))
  · intro x hx ih; rw [rp_succ hx, ih, rp_succ hx]
lemma rq_comm {n : Zi M0} (hn : 0 ≤ n) (s : Side M0) : rq n (cons 1 (cons 0 s)) = cons 1 (cons 0 (rq n s)) := by
  refine Zi.nonneg_induction (P := fun n : Zi M0 => rq n (cons 1 (cons 0 s)) = cons 1 (cons 0 (rq n s))) ?_ (by simp) ?_ n hn
  · exact Def.eq (dRq DefF.id (DefF.const _)) (dCons (DefF.const _) (dCons (DefF.const _) (dRq DefF.id (DefF.const _))))
  · intro x hx ih; rw [rq_succ hx, ih, rq_succ hx]
/-- one block taken off -/
lemma rp_pos {n : Zi M0} (hn : 1 ≤ n) (s : Side M0) : rp n s = cons 0 (cons 1 (rp (n - 1) s)) := by
  have := rp_succ (n := n - 1) (by linarith) s
  rwa [sub_add_cancel] at this
lemma rq_pos {n : Zi M0} (hn : 1 ≤ n) (s : Side M0) : rq n s = cons 1 (cons 0 (rq (n - 1) s)) := by
  have := rq_succ (n := n - 1) (by linarith) s
  rwa [sub_add_cancel] at this

/-- state C passes an even counter to the left without changing it -/
lemma sweepL {m : Zi M0} (hm : 0 ≤ m) (s : Side M0) : ∀ r : Side M0,
    Rch M0 (hst sk17Prog) 0 (2, tl (rp (2 * m) s), hd (rp (2 * m) s), r) (2, tl s, hd s, rq (2 * m) r) := by
  have hf := def_hst (M0 := M0) sk17Prog
  refine Zi.nonneg_induction (P := fun m : Zi M0 => ∀ r : Side M0,
    Rch M0 (hst sk17Prog) 0 (2, tl (rp (2 * m) s), hd (rp (2 * m) s), r) (2, tl s, hd s, rq (2 * m) r)) ?_ ?_ ?_ m hm
  · have h2 : DefF M0 (fun c : Zi M0 × Side M0 => rp (2 * c.1) s) := dRp (Zi.dMul (DefF.const _) DefF.fst) (DefF.const _)
    exact Def.all (def_rch hf (DefF.const _) ((DefF.const _).pair ((dTl h2).pair ((dHd h2).pair DefF.snd)))
      ((DefF.const _).pair ((DefF.const _).pair ((DefF.const _).pair (dRq (Zi.dMul (DefF.const _) DefF.fst) DefF.snd)))))
  · intro r; rw [mul_zero, rp_zero, rq_zero]; exact Rch.refl _
  · intro x hx ih r
    rw [show 2 * (x + 1) = 2 * x + 1 + 1 by ring, rp_succ (by linarith), rp_succ (by linarith), rq_succ (by linarith),
      rq_succ (by linarith), ← rq_comm (by linarith), ← rq_comm (by linarith)]
    simp only [hd_cons, tl_cons]
    refine Rch.go hf ?_
    simp only [k_C0, hd_cons, tl_cons]
    refine Rch.go hf ?_
    simp only [k_D1, hd_cons, tl_cons]
    refine Rch.go hf ?_
    simp only [k_B0, hd_cons, tl_cons]
    refine Rch.go hf ?_
    simp only [k_C1]
    exact ih _

/-- state B passes a counter to the right without changing it -/
lemma sweepR {n : Zi M0} (hn : 0 ≤ n) (r : Side M0) : ∀ l : Side M0,
    Rch M0 (hst sk17Prog) 0 (1, l, hd (rq n r), tl (rq n r)) (1, rp n l, hd r, tl r) := by
  have hf := def_hst (M0 := M0) sk17Prog
  refine Zi.nonneg_induction (P := fun n : Zi M0 => ∀ l : Side M0,
    Rch M0 (hst sk17Prog) 0 (1, l, hd (rq n r), tl (rq n r)) (1, rp n l, hd r, tl r)) ?_ ?_ ?_ n hn
  · have h2 : DefF M0 (fun c : Zi M0 × Side M0 => rq c.1 r) := dRq DefF.fst (DefF.const _)
    exact Def.all (def_rch hf (DefF.const _) ((DefF.const _).pair (DefF.snd.pair ((dHd h2).pair (dTl h2))))
      ((DefF.const _).pair ((dRp DefF.fst DefF.snd).pair (DefF.const _))))
  · intro l; rw [rp_zero, rq_zero]; exact Rch.refl _
  · intro x hx ih l
    rw [rq_succ hx, rp_succ hx, ← rp_comm hx]
    simp only [hd_cons, tl_cons]
    refine Rch.go hf ?_
    simp only [k_B1, hd_cons, tl_cons]
    refine Rch.go hf ?_
    simp only [k_E0]
    exact ih _

/-- counters `l - m, ..., l`, read to the left -/
noncomputable def GG (a : Ls M0) (l m : Zi M0) : Side M0 := recF (rp (a l) (bs M0)) (fun m s => rp (a (l - m - 1)) (cons 1 s)) m
/-- counters `j, ..., l`, read to the left -/
noncomputable def LL (a : Ls M0) (l j : Zi M0) : Side M0 := GG a l (l - j)
/-- what stands right of counter `j` -/
noncomputable def RS (a : Ls M0) (j : Zi M0) : Side M0 := recF (bs M0) (fun j s => cons 1 (rq (a j) s)) j

lemma dGG {a : γ → Ls M0} {l m : γ → Zi M0} (ha : DefF M0 a) (hl : DefF M0 l) (hm : DefF M0 m) : DefF M0 (fun c => GG (a c) (l c) (m c)) :=
  def_recF (x := fun c => rp (a c (l c)) (bs M0)) (G := fun c m s => rp (a c (l c - m - 1)) (cons 1 s)) (dRp (DefF.app ha hl) (DefF.const _))
    (dRp (DefF.app (ha.comp DefF.fst) (Zi.dSub (Zi.dSub (hl.comp DefF.fst) DefF.snd.fst') (DefF.const _))) (dCons (DefF.const _) DefF.snd.snd')) hm
lemma dLL {a : γ → Ls M0} {l j : γ → Zi M0} (ha : DefF M0 a) (hl : DefF M0 l) (hj : DefF M0 j) : DefF M0 (fun c => LL (a c) (l c) (j c)) :=
  dGG ha hl (Zi.dSub hl hj)
lemma dRS {a : γ → Ls M0} {j : γ → Zi M0} (ha : DefF M0 a) (hj : DefF M0 j) : DefF M0 (fun c => RS (a c) (j c)) :=
  def_recF (x := fun _ => bs M0) (G := fun c j s => cons 1 (rq (a c j) s)) (DefF.const _)
    (dCons (DefF.const _) (dRq (DefF.app (ha.comp DefF.fst) DefF.snd.fst') DefF.snd.snd')) hj

lemma GG_succ (a : Ls M0) (l : Zi M0) {m : Zi M0} (hm : 0 ≤ m) : GG a l (m + 1) = rp (a (l - m - 1)) (cons 1 (GG a l m)) :=
  recF_succ _ (show DefF M0 (fun p : Zi M0 × Side M0 => rp (a (l - p.1 - 1)) (cons 1 p.2)) from
    dRp (DefF.app (DefF.const _) (Zi.dSub (Zi.dSub (DefF.const _) DefF.fst) (DefF.const _))) (dCons (DefF.const _) DefF.snd)) hm
lemma LL_top (a : Ls M0) (l : Zi M0) : LL a l l = rp (a l) (bs M0) := by unfold LL GG; rw [sub_self]; exact recF_zero _ _
lemma LL_step (a : Ls M0) {l j : Zi M0} (h : j + 1 ≤ l) : LL a l j = rp (a j) (cons 1 (LL a l (j + 1))) := by
  unfold LL
  rw [show l - j = (l - (j + 1)) + 1 by ring, GG_succ a l (by linarith), show l - (l - (j + 1)) - 1 = j by ring]
lemma RS_zero (a : Ls M0) : RS a 0 = bs M0 := recF_zero _ _
lemma RS_succ (a : Ls M0) {j : Zi M0} (hj : 0 ≤ j) : RS a (j + 1) = cons 1 (rq (a j) (RS a j)) :=
  recF_succ _ (show DefF M0 (fun p : Zi M0 × Side M0 => cons 1 (rq (a p.1) p.2)) from
    dCons (DefF.const _) (dRq (DefF.app (DefF.const _) DefF.fst) DefF.snd)) hj

/-- only the counters `j, ..., l` matter; `d` shifts the numbering -/
lemma LL_congr {a b : Ls M0} {l j : Zi M0} (d : Zi M0) (hj : j ≤ l) (h : ∀ i, j ≤ i → i ≤ l → a i = b (i + d)) :
    LL a l j = LL b (l + d) (j + d) := by
  have key : ∀ m : Zi M0, 0 ≤ m → m ≤ l - j → GG a l m = GG b (l + d) m := by
    refine Zi.nonneg_induction ((Zi.dLe DefF.id (DefF.const _)).imp (Def.eq (dGG (DefF.const _) (DefF.const _) DefF.id)
      (dGG (DefF.const _) (DefF.const _) DefF.id))) ?_ ?_
    · intro _; unfold GG; rw [recF_zero, recF_zero, h l hj le_rfl]
    · intro m hm ih h1
      rw [GG_succ a l hm, GG_succ b _ hm, ih (by linarith), h (l - m - 1) (by linarith) (by linarith)]
      congr 2; ring
  unfold LL
  rw [show l + d - (j + d) = l - j by ring]
  exact key _ (by linarith) le_rfl

lemma RS_congr {a b : Ls M0} {j : Zi M0} (hj : 0 ≤ j) : (∀ i, 0 ≤ i → i + 1 ≤ j → a i = b i) → RS a j = RS b j := by
  refine Zi.nonneg_induction (P := fun j : Zi M0 => (∀ i, 0 ≤ i → i + 1 ≤ j → a i = b i) → RS a j = RS b j) ?_ ?_ ?_ j hj
  · refine Def.imp (Def.all ?_) (Def.eq (dRS (DefF.const _) DefF.id) (dRS (DefF.const _) DefF.id))
    exact (Zi.dLe (DefF.const _) DefF.snd).imp ((Zi.dLe (Zi.dAdd DefF.snd (DefF.const _)) DefF.fst).imp
      (Def.eq (DefF.app (DefF.const _) DefF.snd) (DefF.app (DefF.const _) DefF.snd)))
  · intro _; rw [RS_zero, RS_zero]
  · intro x hx ih h
    rw [RS_succ a hx, RS_succ b hx, ih fun i h1 h2 => h i h1 (by linarith), h x hx le_rfl]

/-- the configuration with counters `a 0, ..., a l`: state B on the blank right of them -/
noncomputable def X (a : Ls M0) (l : Zi M0) : HCf M0 5 := (1, LL a l 0, 0, bs M0)
lemma dX {a : γ → Ls M0} {l : γ → Zi M0} (ha : DefF M0 a) (hl : DefF M0 l) : DefF M0 (fun c => X (a c) (l c)) :=
  (DefF.const _).pair ((dLL ha hl (DefF.const _)).pair (DefF.const _))
lemma X_congr {a b : Ls M0} {l : Zi M0} (hl : 0 ≤ l) (h : ∀ i, 0 ≤ i → i ≤ l → a i = b i) : X a l = X b l := by
  unfold X
  have := LL_congr (a := a) (b := b) 0 hl (fun i h1 h2 => by rw [add_zero]; exact h i h1 h2)
  rw [add_zero, add_zero] at this
  rw [this]

lemma defF_ls {f : Zi M0 → Zi M0} (h : DefF M0 f) : ∀ i, (lam (M0 := M0) f) i = f i := lam_app h
noncomputable def dec (b : Ls M0) : Ls M0 := lam (fun i => if i = 0 then b 0 - 1 else b i)
noncomputable def shf (b : Ls M0) : Ls M0 := lam (fun i => b (i + 1))
lemma dec_app (b : Ls M0) (i : Zi M0) : dec b i = if i = 0 then b 0 - 1 else b i :=
  defF_ls (DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (DefF.app (DefF.const _) DefF.id)) i
lemma shf_app (b : Ls M0) (i : Zi M0) : shf b i = b (i + 1) := defF_ls (DefF.app (DefF.const _) (Zi.dAdd DefF.id (DefF.const _))) i

/-- one unit less in counter 0; if there is none, that counter disappears -/
noncomputable def Xh (b : Ls M0) (l : Zi M0) : HCf M0 5 := if 1 ≤ b 0 then X (dec b) l else X (shf b) (l - 1)

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Skelet 17, part 3: the three rules of the counter list. -/

lemma X_start (a : Ls M0) (l : Zi M0) : Rch M0 (hst sk17Prog) 1 (X a l) (2, tl (LL a l 0), hd (LL a l 0), bs M0) := by
  refine Rch.start (def_hst (M0 := M0) sk17Prog) ?_
  unfold X
  simp only [k_B0, cons_bs]
  exact Rch.refl _

/-- state C passes all even counters below `i` -/
lemma passL (a : Ls M0) (l : Zi M0) (nn : ∀ t, 0 ≤ t → t ≤ l → 0 ≤ a t) (i : Zi M0) (hi : 0 ≤ i) : i ≤ l → (∀ t, 0 ≤ t → t + 1 ≤ i → Ev (a t)) →
    Rch M0 (hst sk17Prog) 0 (2, tl (LL a l 0), hd (LL a l 0), bs M0) (2, tl (LL a l i), hd (LL a l i), RS a i) := by
  have hf := def_hst (M0 := M0) sk17Prog
  refine Zi.nonneg_induction (P := fun i : Zi M0 => i ≤ l → (∀ t, 0 ≤ t → t + 1 ≤ i → Ev (a t)) →
    Rch M0 (hst sk17Prog) 0 (2, tl (LL a l 0), hd (LL a l 0), bs M0) (2, tl (LL a l i), hd (LL a l i), RS a i)) ?_ ?_ ?_ i hi
  · refine (Zi.dLe DefF.id (DefF.const _)).imp (Def.imp (Def.all ?_) (def_rch hf (DefF.const _) (DefF.const _) ?_))
    · exact (Zi.dLe (DefF.const _) DefF.snd).imp ((Zi.dLe (Zi.dAdd DefF.snd (DefF.const _)) DefF.fst).imp (dEv (DefF.app (DefF.const _) DefF.snd)))
    · have h := dLL (DefF.const a) (DefF.const l) (DefF.id (α := Zi M0))
      exact (DefF.const _).pair ((dTl h).pair ((dHd h).pair (dRS (DefF.const _) DefF.id)))
  · intro _ _; rw [RS_zero]; exact Rch.refl _
  · intro x hx ih h1 h2
    refine Rch.trans hf (ih (by linarith) fun t h3 h4 => h2 t h3 (by linarith)) ?_
    obtain ⟨m, hm⟩ := h2 x hx le_rfl
    have h0 := nn x hx (by linarith)
    rw [LL_step a h1, RS_succ a hx, hm]
    refine Rch.trans hf (sweepL (by linarith) _ _) ?_
    simp only [hd_cons, tl_cons]
    refine Rch.go hf ?_
    simp only [k_C1]
    exact Rch.refl _

/-- state B on its way back moves one unit from each counter to the next on its left -/
lemma passR (b : Ls M0) (l : Zi M0) (h0 : 0 ≤ b 0) (j : Zi M0) (hj : 0 ≤ j) : j + 1 ≤ l → (∀ t, 1 ≤ t → t ≤ j → 1 ≤ b t) → (j = 0 → 1 ≤ b 0) →
    Rch M0 (hst sk17Prog) 0 (1, rp (b j - 1) (cons 1 (LL b l (j + 1))), hd (RS b j), tl (RS b j)) (Xh b l) := by
  have hf := def_hst (M0 := M0) sk17Prog
  refine Zi.nonneg_induction (P := fun j : Zi M0 => j + 1 ≤ l → (∀ t, 1 ≤ t → t ≤ j → 1 ≤ b t) → (j = 0 → 1 ≤ b 0) →
    Rch M0 (hst sk17Prog) 0 (1, rp (b j - 1) (cons 1 (LL b l (j + 1))), hd (RS b j), tl (RS b j)) (Xh b l)) ?_ ?_ ?_ j hj
  · have hj' : DefF M0 (fun j : Zi M0 => j) := DefF.id
    have hr := dRS (DefF.const b) hj'
    refine (Zi.dLe (Zi.dAdd hj' (DefF.const _)) (DefF.const _)).imp (Def.imp (Def.all ?_) (Def.imp ((Def.eq hj' (DefF.const _)).imp (Def.const _))
      (def_rch hf (DefF.const _) ?_ (DefF.const _))))
    · exact (Zi.dLe (DefF.const _) DefF.snd).imp ((Zi.dLe DefF.snd DefF.fst).imp (Zi.dLe (DefF.const _) (DefF.app (DefF.const _) DefF.snd)))
    · exact (DefF.const _).pair ((dRp (Zi.dSub (DefF.app (DefF.const _) hj') (DefF.const _)) (dCons (DefF.const _)
        (dLL (DefF.const _) (DefF.const _) (Zi.dAdd hj' (DefF.const _))))).pair ((dHd hr).pair (dTl hr)))
  · intro h1 _ h3
    have h4 := h3 rfl
    rw [RS_zero]
    unfold Xh; rw [if_pos h4]; unfold X
    have e : LL (dec b) l 0 = rp (b 0 - 1) (cons 1 (LL b l (0 + 1))) := by
      rw [LL_step (dec b) h1, dec_app, if_pos rfl]
      congr 2
      have := LL_congr (a := dec b) (b := b) (l := l) (j := 0 + 1) 0 h1 (fun i h5 h6 => by
        rw [dec_app, if_neg (by intro h; linarith), add_zero])
      rwa [add_zero, add_zero] at this
    rw [e]
    simp only [hd_bs, tl_bs]
    exact Rch.refl _
  · intro x hx ih h1 h2 _
    rw [RS_succ b hx]
    simp only [hd_cons, tl_cons]
    have hx1 := h2 (x + 1) (by linarith) le_rfl
    by_cases hb : 1 ≤ b x
    · rw [rq_pos hb]
      refine Rch.go hf ?_
      simp only [k_B1, hd_cons, tl_cons]
      refine Rch.go hf ?_
      simp only [k_E1, hd_cons, tl_cons]
      refine Rch.go hf ?_
      simp only [k_A0]
      refine Rch.trans hf (sweepR (by linarith) _ _) ?_
      have := ih (by linarith) (fun t h3 h4 => h2 t h3 (by linarith)) (fun e => e ▸ hb)
      rwa [LL_step b h1, rp_pos hx1] at this
    · have hx0 : x = 0 := by
        rcases Zi.disc 1 x with g | g
        · exact absurd (h2 x g (by linarith)) hb
        · exact le_antisymm (by linarith) hx
      subst hx0
      have hb0 : b 0 = 0 := by
        rcases Zi.disc 1 (b 0) with g | g
        · exact absurd g hb
        · exact le_antisymm (by linarith) h0
      rw [hb0, rq_zero, RS_zero]
      refine Rch.go hf ?_
      simp only [k_B1, hd_bs, tl_bs]
      refine Rch.go hf ?_
      simp only [k_E0, hd_bs, tl_bs]
      unfold Xh; rw [if_neg hb]; unfold X
      have e : LL (shf b) (l - 1) 0 = LL b l (0 + 1) := by
        have := LL_congr (a := shf b) (b := b) (l := l - 1) (j := 0) 1 (by linarith) (fun i _ _ => shf_app b i)
        rwa [show l - 1 + 1 = l by ring] at this
      rw [e, LL_step b h1, rp_pos hx1]
      exact Rch.refl _

/-- Increment: `i` is the least index with an odd counter, below the top -/
theorem ruleI {a b : Ls M0} {l i : Zi M0} (hi : 0 ≤ i) (hil : i + 1 ≤ l) (ev : ∀ t, 0 ≤ t → t + 1 ≤ i → Ev (a t)) (od : Od (a i))
    (nn : ∀ t, 0 ≤ t → t ≤ l → 0 ≤ a t) (pos : ∀ t, 1 ≤ t → t ≤ i → 1 ≤ a t) (hb1 : b (i + 1) = a (i + 1) + 1)
    (hb : ∀ t, 0 ≤ t → t ≤ l → t ≠ i + 1 → b t = a t) : Rch M0 (hst sk17Prog) 1 (X a l) (Xh b l) := by
  have hf := def_hst (M0 := M0) sk17Prog
  refine Rch.then hf (X_start a l) (Rch.trans hf (passL a l nn i hi (by linarith) ev) ?_)
  obtain ⟨m, hm⟩ := od
  have h0 := nn i hi (by linarith)
  have hm0 : 0 ≤ m := by rcases Zi.disc 0 m with g | g <;> linarith
  have hbi : b i = a i := hb i hi (by linarith) (by intro h; linarith)
  have e1 : LL a l i = rp (2 * m) (cons 0 (cons 1 (cons 1 (LL a l (i + 1))))) := by
    rw [LL_step a hil, hm, rp_succ (by linarith), rp_comm (by linarith)]
  have e2 : LL b l (i + 1) = cons 0 (cons 1 (LL a l (i + 1))) := by
    have h1 := nn (i + 1) (by linarith) hil
    rcases hil.eq_or_lt with e | g
    · rw [e, LL_top, LL_top, ← e, hb1, rp_succ h1]
    · have g' := Zi.lt_iff_add_one_le.mp g
      rw [LL_step a g', LL_step b g', hb1, rp_succ h1]
      have := LL_congr (a := b) (b := a) (l := l) (j := i + 1 + 1) 0 g' (fun t h5 h6 => by
        rw [add_zero]; exact hb t (by linarith) h6 (by intro h; linarith))
      rw [add_zero, add_zero] at this
      rw [this]
  have e3 : RS b i = RS a i := RS_congr hi fun t h1 h2 => hb t h1 (by linarith) (by intro h; linarith)
  rw [e1]
  refine Rch.trans hf (sweepL hm0 _ _) ?_
  simp only [hd_cons, tl_cons]
  refine Rch.go hf ?_
  simp only [k_C0, hd_cons, tl_cons]
  refine Rch.go hf ?_
  simp only [k_D1, hd_cons, tl_cons]
  refine Rch.go hf ?_
  simp only [k_B1, hd_cons, tl_cons]
  refine Rch.go hf ?_
  simp only [k_E1, hd_cons, tl_cons]
  refine Rch.go hf ?_
  simp only [k_A0]
  refine Rch.trans hf (sweepR (by linarith) _ _) ?_
  have := passR b l (by rw [hb 0 le_rfl (by linarith) (by intro h; linarith)]; exact nn 0 le_rfl (by linarith)) i hi hil
    (fun t h1 h2 => by rw [hb t (by linarith) (by linarith) (by intro h; linarith)]; exact pos t h1 h2)
    (fun e => by subst e; rw [hbi, hm]; linarith)
  rwa [hbi, hm, add_sub_cancel_right, e2, e3] at this

/-- Zero: all counters even; two new counters appear on the left -/
theorem ruleZ {a b : Ls M0} {l : Zi M0} (hl : 1 ≤ l) (ev : ∀ t, 0 ≤ t → t ≤ l → Ev (a t)) (nn : ∀ t, 0 ≤ t → t ≤ l → 0 ≤ a t)
    (pos : ∀ t, 1 ≤ t → t + 1 ≤ l → 1 ≤ a t) (hb : ∀ t, 0 ≤ t → t + 1 ≤ l → b t = a t) (h1 : b l = a l + 1) (h2 : b (l + 1) = 0)
    (h3 : b (l + 2) = 0) : Rch M0 (hst sk17Prog) 1 (X a l) (Xh b (l + 2)) := by
  have hf := def_hst (M0 := M0) sk17Prog
  refine Rch.then hf (X_start a l) (Rch.trans hf (passL a l nn l (by linarith) le_rfl fun t h1 h2 => ev t h1 (by linarith)) ?_)
  obtain ⟨m, hm⟩ := ev l (by linarith) le_rfl
  have h0 := nn l (by linarith) le_rfl
  have hm0 : 0 ≤ m := by linarith
  rw [LL_top, hm]
  refine Rch.trans hf (sweepL hm0 _ _) ?_
  simp only [hd_bs, tl_bs]
  refine Rch.go hf ?_
  simp only [k_C0, hd_bs, tl_bs]
  refine Rch.go hf ?_
  simp only [k_D0, hd_cons, tl_cons]
  refine Rch.go hf ?_
  simp only [k_A0]
  refine Rch.trans hf (sweepR (by linarith) _ _) ?_
  have e2 : LL b (l + 2) (l + 1) = cons 1 (bs M0) := by
    rw [LL_step b (by linarith), show l + 1 + 1 = l + 2 by ring, LL_top, h2, h3, rp_zero, rp_zero]
  have e3 : RS b l = RS a l := RS_congr (by linarith) hb
  have := passR b (l + 2) (by rw [hb 0 le_rfl (by linarith)]; exact nn 0 le_rfl (by linarith)) l (by linarith) (by linarith)
    (fun t h4 h5 => by
      rcases h5.eq_or_lt with e | g
      · rw [e, h1]; linarith
      · have g' := Zi.lt_iff_add_one_le.mp g
        rw [hb t (by linarith) g']; exact pos t h4 g')
    (fun e => by exfalso; linarith)
  rwa [h1, hm, add_sub_cancel_right, e2, e3] at this

/-- Overflow, followed at once by Zero: only the top counter is odd -/
theorem ruleO {a b : Ls M0} {l : Zi M0} (hl : 1 ≤ l) (ev : ∀ t, 0 ≤ t → t + 1 ≤ l → Ev (a t)) (od : Od (a l)) (nn : ∀ t, 0 ≤ t → t ≤ l → 0 ≤ a t)
    (pos : ∀ t, 1 ≤ t → t + 1 ≤ l → 1 ≤ a t) (hb : ∀ t, 0 ≤ t → t + 1 ≤ l → b t = a t) (h1 : b l = a l + 1) (h2 : b (l + 1) = 1)
    (h3 : b (l + 2) = 0) (h4 : b (l + 3) = 0) : Rch M0 (hst sk17Prog) 1 (X a l) (Xh b (l + 3)) := by
  have hf := def_hst (M0 := M0) sk17Prog
  refine Rch.then hf (X_start a l) (Rch.trans hf (passL a l nn l (by linarith) le_rfl ev) ?_)
  obtain ⟨m, hm⟩ := od
  have h0 := nn l (by linarith) le_rfl
  have hm0 : 0 ≤ m := by rcases Zi.disc 0 m with g | g <;> linarith
  rw [LL_top, hm, rp_succ (by linarith), ← rp_comm (by linarith)]
  refine Rch.trans hf (sweepL hm0 _ _) ?_
  simp only [hd_cons, tl_cons]
  iterate 15 (refine Rch.go hf ?_; simp only [k_A0, k_B0, k_B1, k_C0, k_C1, k_D0, k_D1, k_E0, k_E1, hd_cons, tl_cons, hd_bs, tl_bs])
  have e1 : cons 0 (rq (2 * m) (RS a l)) = tl (rq (a l) (RS a l)) := by rw [hm, rq_succ (by linarith), tl_cons]
  have e1' : (1 : Fin 2) = hd (rq (a l) (RS a l)) := by rw [hm, rq_succ (by linarith), hd_cons]
  have sw := sweepR h0 (RS a l) (cons 1 (cons 0 (cons 1 (cons 1 (cons 1 (bs M0))))))
  rw [← e1, ← e1'] at sw
  refine Rch.trans hf sw ?_
  have e2 : LL b (l + 3) (l + 1) = cons 0 (cons 1 (cons 1 (cons 1 (bs M0)))) := by
    rw [LL_step b (by linarith), show l + 1 + 1 = l + 2 by ring, LL_step b (by linarith), show l + 2 + 1 = l + 3 by ring, LL_top, h2, h3, h4,
      rp_zero, rp_zero, rp_pos le_rfl, sub_self, rp_zero]
  have e3 : RS b l = RS a l := RS_congr (by linarith) hb
  have := passR b (l + 3) (by rw [hb 0 le_rfl (by linarith)]; exact nn 0 le_rfl (by linarith)) l (by linarith) (by linarith)
    (fun t h4 h5 => by
      rcases h5.eq_or_lt with e | g
      · rw [e, h1]; linarith
      · have g' := Zi.lt_iff_add_one_le.mp g
        rw [hb t (by linarith) g']; exact pos t h4 g')
    (fun e => by exfalso; linarith)
  rwa [h1, add_sub_cancel_right, e2, e3] at this

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Skelet 17, part 4: phases. In a phase the counters are `c 0 - z, c 1 + ro 1 z, c 2 + ro 2 z, ...` and each round adds 1 to `z`. -/

noncomputable def ph (c : Ls M0) (z : Zi M0) : Ls M0 := lam (fun i => if i = 0 then c 0 - z else c i + ro i z)
lemma ph_app (c : Ls M0) (z i : Zi M0) : ph c z i = if i = 0 then c 0 - z else c i + ro i z :=
  defF_ls (DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (Zi.dAdd (DefF.app (DefF.const _) DefF.id) (dRo DefF.id (DefF.const _)))) i
lemma ph_0 (c : Ls M0) (z : Zi M0) : ph c z 0 = c 0 - z := by rw [ph_app, if_pos rfl]
lemma ph_1 (c : Ls M0) (z : Zi M0) {i : Zi M0} (hi : 1 ≤ i) : ph c z i = c i + ro i z := by
  rw [ph_app, if_neg (by intro h; linarith)]
lemma dPh (c : Ls M0) {z : γ → Zi M0} (hz : DefF M0 z) : DefF M0 (fun d => ph c (z d)) :=
  DefF.of_pointwise ((DefF.ite' (Def.eq DefF.snd (DefF.const (0 : Zi M0))) (Zi.dSub (DefF.const (c 0)) (hz.comp DefF.fst))
    (Zi.dAdd (DefF.app (DefF.const c) DefF.snd) (dRo DefF.snd (hz.comp DefF.fst)))).congr fun p => (ph_app c (z p.1) p.2).symm)

lemma Ev.add {x y : Zi M0} (h : Ev x) (g : Ev y) : Ev (x + y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := g; exact ⟨a + b, by ring⟩
lemma Ev.addOd {x y : Zi M0} (h : Ev x) (g : Od y) : Od (x + y) := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, rfl⟩ := g; exact ⟨a + b, by ring⟩
lemma Od.pos {x : Zi M0} (h : Od x) (g : 0 ≤ x) : 1 ≤ x := by
  obtain ⟨a, rfl⟩ := h
  rcases Zi.disc 0 a with g' | g' <;> linarith

/-- the constants of a phase: `c 0` odd, the others even -/
def GC (c : Ls M0) (l : Zi M0) : Prop := Od (c 0) ∧ ∀ t, 1 ≤ t → t ≤ l → Ev (c t)

lemma keep {b c : Ls M0} {z l : Zi M0} (hl : 0 ≤ l) (h0 : b 0 = c 0 - z + 1) (h : 0 ≤ c 0 - z)
    (hb : ∀ t, 1 ≤ t → t ≤ l → b t = c t + ro t z) : Xh b l = X (ph c z) l := by
  unfold Xh; rw [if_pos (by rw [h0]; linarith)]
  refine X_congr hl fun i h1 h2 => ?_
  rw [dec_app]
  by_cases e : i = 0
  · rw [if_pos e, e, ph_0, h0]; ring
  · have h3 : 1 ≤ i := by
      rcases Zi.disc 1 i with g | g
      · exact g
      · exact absurd (le_antisymm (by linarith) h1) e
    rw [if_neg e, ph_1 c z h3, hb i h3 h2]

/-- the last counter disappears and the direction of counting turns -/
lemma drop {b c c' : Ls M0} {h l : Zi M0} (hl : 1 ≤ l) (h0 : b 0 = 0) (hb : ∀ t, 1 ≤ t → t ≤ l → b t = c t + ro t (2 * h))
    (hc0 : c' 0 = c 1 - 1) (hc : ∀ t, 1 ≤ t → t + 1 ≤ l → c' t = c (t + 1) + 2 * ro t h) :
    Xh b l = X (ph c' (-1 - h)) (l - 1) := by
  unfold Xh; rw [if_neg (by rw [h0]; intro h; linarith)]
  refine X_congr (by linarith) fun i h1 h2 => ?_
  rw [shf_app]
  by_cases e : i = 0
  · rw [e, ph_0, zero_add, hb 1 le_rfl hl, hc0, ro_one, hf_odd]; ring
  · have h3 : 1 ≤ i := by
      rcases Zi.disc 1 i with g | g
      · exact g
      · exact absurd (le_antisymm (by linarith) h1) e
    rw [ph_1 _ _ h3, hb (i + 1) (by linarith) (by linarith), ro_succ h3, hf_even, hc i h3 (by linarith), ro_flip i h3]; ring

/-- one round -/
lemma stepS {c b : Ls M0} {z l v : Zi M0} (hv : 0 ≤ v) (hV : V v (z + 1)) (hvl : v + 1 ≤ l) (gc : GC c l) (h0 : 0 ≤ c 0 - z)
    (nn : ∀ t, 1 ≤ t → t ≤ l → 0 ≤ c t + ro t z) (pos : ∀ t, 1 ≤ t → t + 2 ≤ l → 1 ≤ c t + ro t z)
    (hb0 : b 0 = c 0 - z) (hb : ∀ t, 1 ≤ t → t ≤ l → b t = c t + ro t (z + 1)) : Rch M0 (hst sk17Prog) 1 (X (ph c z) l) (Xh b l) := by
  have ge1 : ∀ t : Zi M0, 0 ≤ t → t ≠ 0 → 1 ≤ t := fun t h1 e => by
    rcases Zi.disc 1 t with g | g
    · exact g
    · exact absurd (le_antisymm (by linarith) h1) e
  have same : ∀ t, 1 ≤ t → t ≠ v + 1 → ro t z = ro t (z + 1) := fun t h1 h2 => by
    rw [ro_step t h1 v z hv hV, if_neg h2, add_zero]
  obtain ⟨m, hm⟩ := gc.1
  have od : Od (ph c z v) := by
    by_cases e : v = 0
    · subst e
      obtain ⟨w, hw⟩ := hV
      rw [pw_zero, one_mul] at hw
      rw [ph_0, hm]; exact ⟨m - w, by linarith⟩
    · have h1 := ge1 v hv e
      rw [ph_1 c z h1, same v h1 (by intro h; linarith)]
      exact (gc.2 v h1 (by linarith)).addOd ((ro_parity v h1 v (z + 1) hv hV).2 rfl)
  have nn' : ∀ t, 0 ≤ t → t ≤ l → 0 ≤ ph c z t := fun t h1 h2 => by
    by_cases e : t = 0
    · rw [e, ph_0]; exact h0
    · rw [ph_1 c z (ge1 t h1 e)]; exact nn t (ge1 t h1 e) h2
  refine ruleI hv hvl ?_ od nn' ?_ ?_ ?_
  · intro t h1 h2
    by_cases e : t = 0
    · rw [e, ph_0, hm]
      obtain ⟨q, hq | hq⟩ := Zi.parity (z + 1)
      · exact ⟨m + 1 - q, by linarith⟩
      · rw [hq] at hV; have := V_odd hv hV; exfalso; linarith
    · have h3 := ge1 t h1 e
      rw [ph_1 c z h3, same t h3 (by intro h; linarith)]
      exact (gc.2 t h3 (by linarith)).add ((ro_parity t h3 v (z + 1) hv hV).1 h2)
  · intro t h1 h2
    rcases h2.eq_or_lt with e | g
    · rw [e]; exact od.pos (nn' v hv (by linarith))
    · have := Zi.lt_iff_add_one_le.mp g
      rw [ph_1 c z h1]; exact pos t h1 (by linarith)
  · rw [hb _ (by linarith) hvl, ph_1 c z (by linarith), ro_step (v + 1) (by linarith) v z hv hV, if_pos rfl]; ring
  · intro t h1 h2 h3
    by_cases e : t = 0
    · rw [e, ph_0, hb0]
    · have h4 := ge1 t h1 e
      rw [ph_1 c z h4, hb t h4 h2, same t h4 h3]

/-- many rounds -/
lemma bulk {c : Ls M0} {z0 l N : Zi M0} (hl : 0 ≤ l) (gc : GC c l) (h0 : 0 ≤ c 0 - (z0 + N)) (lo : -pw l ≤ z0) (up : z0 + N + 1 ≤ pw l)
    (nz : ∀ z, z0 + 1 ≤ z → z ≤ z0 + N → z ≠ 0) (nn : ∀ t, 1 ≤ t → t ≤ l → 0 ≤ c t + ro t z0)
    (pos : ∀ t, 1 ≤ t → t + 2 ≤ l → 1 ≤ c t + ro t z0) (n : Zi M0) (hn : 0 ≤ n) : n ≤ N →
    Rch M0 (hst sk17Prog) 0 (X (ph c z0) l) (X (ph c (z0 + n)) l) := by
  have hf := def_hst (M0 := M0) sk17Prog
  refine Zi.nonneg_induction (P := fun n : Zi M0 => n ≤ N → Rch M0 (hst sk17Prog) 0 (X (ph c z0) l) (X (ph c (z0 + n)) l)) ?_ ?_ ?_ n hn
  · exact (Zi.dLe DefF.id (DefF.const _)).imp (def_rch hf (DefF.const _) (DefF.const _) (dX (dPh c (Zi.dAdd (DefF.const _) DefF.id)) (DefF.const _)))
  · intro _; rw [add_zero]; exact Rch.refl _
  · intro x hx ih h
    refine Rch.trans hf (ih (by linarith)) ?_
    have hz := nz (z0 + x + 1) (by linarith) (by linarith)
    obtain ⟨v, h1, h2⟩ := V_exists _ hz
    have h3 : v + 1 ≤ l := V_lt (L := l) hl h1 h2 (by linarith) (by linarith)
    have hd : DefF M0 (fun i : Zi M0 => if i = 0 then c 0 - (z0 + x) else c i + ro i (z0 + x + 1)) :=
      DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (Zi.dAdd (DefF.app (DefF.const _) DefF.id) (dRo DefF.id (DefF.const _)))
    have b0 := defF_ls hd 0
    have b1 : ∀ t, 1 ≤ t → t ≤ l → lam (M0 := M0) (fun i : Zi M0 => if i = 0 then c 0 - (z0 + x) else c i + ro i (z0 + x + 1)) t =
        c t + ro t (z0 + x + 1) := fun t h4 _ => by rw [defF_ls hd, if_neg (by intro h; linarith)]
    rw [if_pos rfl] at b0
    have s := stepS (b := lam (fun i : Zi M0 => if i = 0 then c 0 - (z0 + x) else c i + ro i (z0 + x + 1))) h1 h2 h3 gc (by linarith)
      (fun t h4 h5 => (nn t h4 h5).trans (by have := ro_mono t h4 (show z0 ≤ z0 + x by linarith); linarith))
      (fun t h4 h5 => (pos t h4 h5).trans (by have := ro_mono t h4 (show z0 ≤ z0 + x by linarith); linarith)) b0 b1
    rw [keep hl (by rw [b0]; ring) (by linarith) b1, add_assoc] at s
    exact s.weaken (by linarith)

/-- a whole phase until the last counter disappears -/
lemma phaseB {b c c' : Ls M0} {z0 h l : Zi M0} (hl : 1 ≤ l) (gc : GC c l) (hc : c 0 + 1 = 2 * h) (hz : z0 ≤ 2 * h) (lo : -pw l ≤ z0)
    (up : 2 * h + 1 ≤ pw l) (nz : ∀ z, z0 + 1 ≤ z → z ≤ 2 * h → z ≠ 0) (nn : ∀ t, 1 ≤ t → t ≤ l → 0 ≤ c t + ro t z0)
    (pos : ∀ t, 1 ≤ t → t + 2 ≤ l → 1 ≤ c t + ro t z0) (hb0 : b 0 = c 0 - z0 + 1) (hb : ∀ t, 1 ≤ t → t ≤ l → b t = c t + ro t z0)
    (hc0 : c' 0 = c 1 - 1) (hc1 : ∀ t, 1 ≤ t → t + 1 ≤ l → c' t = c (t + 1) + 2 * ro t h) :
    Rch M0 (hst sk17Prog) 0 (Xh b l) (X (ph c' (-1 - h)) (l - 1)) := by
  have hf := def_hst (M0 := M0) sk17Prog
  rcases Zi.disc (2 * h) z0 with g | g
  · obtain rfl : z0 = 2 * h := le_antisymm hz g
    rw [drop hl (by rw [hb0]; linarith) hb hc0 hc1]; exact Rch.refl _
  · rw [keep (by linarith) hb0 (by linarith) hb]
    have s := bulk (N := c 0 - z0) (by linarith) gc (by linarith) lo (by linarith) (fun z h1 h2 => nz z h1 (by linarith)) nn pos (c 0 - z0)
      (by linarith) le_rfl
    rw [show z0 + (c 0 - z0) = c 0 by ring] at s
    refine Rch.trans hf s ?_
    obtain ⟨v, h1, h2⟩ := V_exists (c 0 + 1) (nz _ (by linarith) (by linarith))
    have h3 : v + 1 ≤ l := V_lt (L := l) (by linarith) h1 h2 (by linarith) (by linarith)
    have hd : DefF M0 (fun i : Zi M0 => if i = 0 then 0 else c i + ro i (c 0 + 1)) :=
      DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (Zi.dAdd (DefF.app (DefF.const _) DefF.id) (dRo DefF.id (DefF.const _)))
    have b0 := defF_ls hd 0
    rw [if_pos rfl] at b0
    have b1 : ∀ t, 1 ≤ t → t ≤ l → lam (M0 := M0) (fun i : Zi M0 => if i = 0 then 0 else c i + ro i (c 0 + 1)) t = c t + ro t (c 0 + 1) :=
      fun t h4 _ => by rw [defF_ls hd, if_neg (by intro h; linarith)]
    have s2 := stepS (b := lam (fun i : Zi M0 => if i = 0 then 0 else c i + ro i (c 0 + 1))) h1 h2 h3 gc (by linarith)
      (fun t h4 h5 => (nn t h4 h5).trans (by have := ro_mono t h4 (show z0 ≤ c 0 by linarith); linarith))
      (fun t h4 h5 => (pos t h4 h5).trans (by have := ro_mono t h4 (show z0 ≤ c 0 by linarith); linarith)) (by rw [b0]; ring) b1
    rw [drop hl b0 (by rw [← hc]; exact b1) hc0 hc1] at s2
    exact s2.weaken (by linarith)

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Skelet 17, part 5: from one empty state to the next, in the coordinates `u`. -/

lemma phaseX {c c' : Ls M0} {z0 h l : Zi M0} (hl : 1 ≤ l) (gc : GC c l) (hc : c 0 + 1 = 2 * h) (h0 : 0 ≤ c 0 - z0) (lo : -pw l ≤ z0)
    (up : 2 * h + 1 ≤ pw l) (nz : ∀ z, z0 + 1 ≤ z → z ≤ 2 * h → z ≠ 0) (nn : ∀ t, 1 ≤ t → t ≤ l → 0 ≤ c t + ro t z0)
    (pos : ∀ t, 1 ≤ t → t + 2 ≤ l → 1 ≤ c t + ro t z0) (hc0 : c' 0 = c 1 - 1) (hc1 : ∀ t, 1 ≤ t → t + 1 ≤ l → c' t = c (t + 1) + 2 * ro t h) :
    Rch M0 (hst sk17Prog) 0 (X (ph c z0) l) (X (ph c' (-1 - h)) (l - 1)) := by
  have hd : DefF M0 (fun i : Zi M0 => if i = 0 then c 0 - z0 + 1 else c i + ro i z0) :=
    DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (Zi.dAdd (DefF.app (DefF.const _) DefF.id) (dRo DefF.id (DefF.const _)))
  have b0 := defF_ls hd 0
  rw [if_pos rfl] at b0
  have b1 : ∀ t, 1 ≤ t → t ≤ l → lam (M0 := M0) (fun i : Zi M0 => if i = 0 then c 0 - z0 + 1 else c i + ro i z0) t = c t + ro t z0 :=
    fun t h4 _ => by rw [defF_ls hd, if_neg (by intro h; linarith)]
  rw [← keep (by linarith) b0 h0 b1]
  exact phaseB hl gc hc (by linarith) lo up nz nn pos b0 b1 hc0 hc1

/-- the counters after the rule Zero, applied to the empty state with coordinates `u` and top index `L` -/
noncomputable def bl (u : Ls M0) (L : Zi M0) : Ls M0 :=
  lam (fun i => if i = 0 then 2 * u 0 else if i + 1 ≤ L then pw (L - i) + 2 * u i else if i = L then 2 * u L + 1 else 0)
noncomputable def CP (u : Ls M0) (L : Zi M0) : HCf M0 5 := Xh (bl u L) (L + 2)

lemma bl_app (u : Ls M0) (L i : Zi M0) :
    bl u L i = if i = 0 then 2 * u 0 else if i + 1 ≤ L then pw (L - i) + 2 * u i else if i = L then 2 * u L + 1 else 0 := by
  have h1 : DefF M0 (fun i : Zi M0 => u i) := DefF.app (DefF.const _) DefF.id
  exact defF_ls (DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (DefF.ite' (Zi.dLe (Zi.dAdd DefF.id (DefF.const _)) (DefF.const _))
    (Zi.dAdd (dPw (Zi.dSub (DefF.const _) DefF.id)) (Zi.dMul (DefF.const _) h1)) (DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (DefF.const _)))) i
lemma bl_0 (u : Ls M0) (L : Zi M0) : bl u L 0 = 2 * u 0 := by rw [bl_app, if_pos rfl]
lemma bl_mid (u : Ls M0) {L i : Zi M0} (h1 : 1 ≤ i) (h2 : i + 1 ≤ L) : bl u L i = pw (L - i) + 2 * u i := by
  rw [bl_app, if_neg (by intro h; linarith), if_pos h2]
lemma bl_top (u : Ls M0) {L : Zi M0} (h1 : 1 ≤ L) : bl u L L = 2 * u L + 1 := by
  rw [bl_app, if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_pos rfl]
lemma bl_out (u : Ls M0) {L i : Zi M0} (h1 : 1 ≤ L) (h2 : L + 1 ≤ i) : bl u L i = 0 := by
  rw [bl_app, if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith)]

/-- the constants of the first phase -/
noncomputable def c1 (u : Ls M0) (L : Zi M0) : Ls M0 :=
  lam (fun i => if i = 0 then 2 * u 0 - 1 - pw L else if i + 1 ≤ L then 2 * pw (L - i) + 2 * u i else if i = L then 2 * u L + 2 else 0)
lemma c1_app (u : Ls M0) (L i : Zi M0) :
    c1 u L i = if i = 0 then 2 * u 0 - 1 - pw L else if i + 1 ≤ L then 2 * pw (L - i) + 2 * u i else if i = L then 2 * u L + 2 else 0 := by
  have h1 : DefF M0 (fun i : Zi M0 => u i) := DefF.app (DefF.const _) DefF.id
  exact defF_ls (DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (DefF.ite' (Zi.dLe (Zi.dAdd DefF.id (DefF.const _)) (DefF.const _))
    (Zi.dAdd (Zi.dMul (DefF.const _) (dPw (Zi.dSub (DefF.const _) DefF.id))) (Zi.dMul (DefF.const _) h1))
    (DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (DefF.const _)))) i
lemma c1_0 (u : Ls M0) (L : Zi M0) : c1 u L 0 = 2 * u 0 - 1 - pw L := by rw [c1_app, if_pos rfl]
lemma c1_mid (u : Ls M0) {L i : Zi M0} (h1 : 1 ≤ i) (h2 : i + 1 ≤ L) : c1 u L i = 2 * pw (L - i) + 2 * u i := by
  rw [c1_app, if_neg (by intro h; linarith), if_pos h2]
lemma c1_top (u : Ls M0) {L : Zi M0} (h1 : 1 ≤ L) : c1 u L L = 2 * u L + 2 := by
  rw [c1_app, if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_pos rfl]
lemma c1_out (u : Ls M0) {L i : Zi M0} (h1 : 1 ≤ L) (h2 : L + 1 ≤ i) : c1 u L i = 0 := by
  rw [c1_app, if_neg (by intro h; linarith), if_neg (by intro h; linarith), if_neg (by intro h; linarith)]

/-- position of an index relative to the top -/
lemma tri (t L : Zi M0) : t + 1 ≤ L ∨ t = L ∨ L + 1 ≤ t := by
  rcases Zi.disc t L with g | g
  · rcases g.eq_or_lt with e | g'
    · exact Or.inr (Or.inl e)
    · exact Or.inl (Zi.lt_iff_add_one_le.mp g')
  · exact Or.inr (Or.inr g)

lemma c1_even (u : Ls M0) {L t : Zi M0} (hL : 1 ≤ L) (ht : 1 ≤ t) : Ev (c1 u L t) := by
  rcases tri t L with g | rfl | g
  · rw [c1_mid u ht g]; exact ⟨pw (L - t) + u t, by ring⟩
  · rw [c1_top u hL]; exact ⟨u t + 1, by ring⟩
  · rw [c1_out u hL g]; exact ⟨0, by ring⟩

/-- the counters at the start of the first phase -/
lemma c1_start (u : Ls M0) {L t : Zi M0} (hL : 1 ≤ L) (ht : 1 ≤ t) (ht2 : t ≤ L + 2) : c1 u L t + ro t (-pw L) = bl u L t := by
  have sh : t ≤ L → ro t (-pw L) = -pw (L - t) := fun h => by
    have := ro_shift t ht L 0 (-1) h
    rw [ro_zero t ht] at this
    rw [show -pw L = 0 + -1 * pw L by ring, this]; ring
  have p := pw_pos L (by linarith)
  rcases tri t L with g | rfl | g
  · rw [sh (by linarith), c1_mid u ht g, bl_mid u ht g]; ring
  · rw [sh le_rfl, c1_top u hL, bl_top u hL, sub_self, pw_zero]; ring
  · have h1 := pw_mono (m := L) (n := t - 1) (by linarith) (by linarith)
    have := ro_small (t - 1) (by linarith) (-pw L) (by linarith) (by linarith)
    rw [sub_add_cancel] at this
    rw [this, c1_out u hL g, bl_out u hL g, add_zero]

/-- the constants of the next phase -/
noncomputable def nx (c : Ls M0) (h : Zi M0) : Ls M0 := lam (fun i => if i = 0 then c 1 - 1 else c (i + 1) + 2 * ro i h)
lemma nx_app (c : Ls M0) (h i : Zi M0) : nx c h i = if i = 0 then c 1 - 1 else c (i + 1) + 2 * ro i h :=
  defF_ls (DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (Zi.dAdd (DefF.app (DefF.const _) (Zi.dAdd DefF.id (DefF.const _)))
    (Zi.dMul (DefF.const _) (dRo DefF.id (DefF.const _))))) i
lemma nx_0 (c : Ls M0) (h : Zi M0) : nx c h 0 = c 1 - 1 := by rw [nx_app, if_pos rfl]
lemma nx_1 (c : Ls M0) (h : Zi M0) {i : Zi M0} (hi : 1 ≤ i) : nx c h i = c (i + 1) + 2 * ro i h := by
  rw [nx_app, if_neg (by intro h; linarith)]
/-- counters only grow, also across the change of phase -/
lemma nx_mono (c : Ls M0) {h z t : Zi M0} (ht : 1 ≤ t) (hz : z ≤ 2 * h) : c (t + 1) + ro (t + 1) z ≤ nx c h t + ro t (-1 - h) := by
  rw [nx_1 c h ht, ro_flip t ht]
  have := ro_mono (t + 1) (by linarith) hz
  rw [ro_succ ht (2 * h), hf_even] at this
  linarith
lemma nx_gc {c : Ls M0} {h l : Zi M0} (hl : 1 ≤ l) (hc : ∀ t, 1 ≤ t → t ≤ l → Ev (c t)) : GC (nx c h) (l - 1) := by
  constructor
  · obtain ⟨m, hm⟩ := hc 1 le_rfl hl
    rw [nx_0, hm]; exact ⟨m - 1, by ring⟩
  · intro t h1 h2
    rw [nx_1 c h h1]; exact (hc (t + 1) (by linarith) (by linarith)).add ⟨_, rfl⟩

section Round
variable {u : Ls M0} {L : Zi M0} (hL : 3 ≤ L) (x0 : 0 ≤ u 0) (x1 : u 0 + 1 ≤ pw (L - 1))
  (P : ∀ t, 1 ≤ t → t + 1 ≤ L → 1 ≤ pw (L - t) + 2 * u t) (uL : 0 ≤ u L)
include hL x0 x1 P uL

lemma start_nn (t : Zi M0) (h1 : 1 ≤ t) (h2 : t ≤ L + 2) : 0 ≤ c1 u L t + ro t (-pw L) := by
  rw [c1_start u (by linarith) h1 h2]
  rcases tri t L with g | rfl | g
  · rw [bl_mid u h1 g]; linarith [P t h1 g]
  · rw [bl_top u h1]; linarith
  · rw [bl_out u (by linarith) g]
lemma start_pos (t : Zi M0) (h1 : 1 ≤ t) (h2 : t ≤ L) : 1 ≤ c1 u L t + ro t (-pw L) := by
  rw [c1_start u (by linarith) h1 (by linarith)]
  rcases tri t L with g | rfl | g
  · rw [bl_mid u h1 g]; exact P t h1 g
  · rw [bl_top u h1]; linarith
  · exfalso; linarith

/-- first phase -/
lemma round1 : Rch M0 (hst sk17Prog) 0 (CP u L) (X (ph (nx (c1 u L) (u 0 - pw (L - 1))) (-1 - (u 0 - pw (L - 1)))) (L + 1)) := by
  have e1 : pw L = 2 * pw (L - 1) := pw_two (by ring) (by linarith)
  have m1 := pw_mono (m := L) (n := L + 2) (by linarith) (by linarith)
  have p1 := pw_pos (L + 2) (by linarith)
  have := phaseB (b := bl u L) (c := c1 u L) (c' := nx (c1 u L) (u 0 - pw (L - 1))) (z0 := -pw L) (h := u 0 - pw (L - 1)) (l := L + 2) (by linarith)
    ⟨by rw [c1_0]; exact ⟨u 0 - 1 - pw (L - 1), by rw [e1]; ring⟩, fun t h1 _ => c1_even u (by linarith) h1⟩ (by rw [c1_0, e1]; ring) (by linarith)
    (by linarith) (by linarith) (fun z h1 h2 h3 => by linarith) (start_nn hL x0 x1 P uL) (fun t h1 h2 => start_pos hL x0 x1 P uL t h1 (by linarith))
    (by rw [bl_0, c1_0]; ring) (fun t h1 h2 => (c1_start u (by linarith) h1 h2).symm) (nx_0 _ _) (fun t h1 _ => nx_1 _ _ h1)
  rwa [show L + 2 - 1 = L + 1 by ring] at this

lemma mid_nn (t : Zi M0) (h1 : 1 ≤ t) (h2 : t ≤ L + 1) :
    0 ≤ nx (c1 u L) (u 0 - pw (L - 1)) t + ro t (-1 - (u 0 - pw (L - 1))) := by
  have e1 : pw L = 2 * pw (L - 1) := pw_two (by ring) (by linarith)
  exact (start_nn hL x0 x1 P uL (t + 1) (by linarith) (by linarith)).trans (nx_mono _ h1 (by linarith))
lemma mid_pos (t : Zi M0) (h1 : 1 ≤ t) (h2 : t + 1 ≤ L) :
    1 ≤ nx (c1 u L) (u 0 - pw (L - 1)) t + ro t (-1 - (u 0 - pw (L - 1))) := by
  have e1 : pw L = 2 * pw (L - 1) := pw_two (by ring) (by linarith)
  exact (start_pos hL x0 x1 P uL (t + 1) (by linarith) (by linarith)).trans (nx_mono _ h1 (by linarith))

/-- One paper step `N`: an empty state leads to the next one. -/
theorem round (y1 : u 1 + 1 ≤ pw (L - 1)) {u' : Ls M0} (P' : ∀ t, 1 ≤ t → t + 1 ≤ L → 1 ≤ pw (L - t) + 2 * u' t) (x0' : 0 ≤ u' 0)
    (h0 : u' 0 = u 2 + ro 1 (u 0)) (hm : ∀ t, 1 ≤ t → t + 2 ≤ L → u' t = u (t + 2) + ro (t + 1) (u 0) + ro t (u 1))
    (ht : u' (L - 1) = ro (L - 1) (u 1)) (hT : u' L = ro L (u 1 + pw (L - 1))) (uL' : 0 ≤ u' L) :
    Rch M0 (hst sk17Prog) 1 (CP u L) (CP u' L) := by
  have hf := def_hst (M0 := M0) sk17Prog
  have e1 : pw L = 2 * pw (L - 1) := pw_two (by ring) (by linarith)
  have e2 : pw (L + 1) = 2 * pw L := pw_two rfl (by linarith)
  have e3 : pw (L - 1) = 2 * pw (L - 2) := pw_two (by ring) (by linarith)
  have P1 := P 1 le_rfl (by linarith)
  have pp := pw_pos (L - 1) (by linarith)
  have r1 := round1 hL x0 x1 P uL
  have nn2 := mid_nn hL x0 x1 P uL
  have pos2 := mid_pos hL x0 x1 P uL
  have gc2 := nx_gc (c := c1 u L) (h := u 0 - pw (L - 1)) (l := L + 2) (by linarith) (fun t h1 _ => c1_even u (by linarith) h1)
  have c11 : c1 u L 1 = 2 * (u 1 + pw (L - 1)) := by rw [c1_mid u le_rfl (by linarith)]; ring
  have c12 : c1 u L 2 = 2 * pw (L - 2) + 2 * u 2 := c1_mid u (by linarith) (by linarith)
  rw [show L + 2 - 1 = L + 1 by ring] at gc2
  generalize hh : u 0 - pw (L - 1) = h at *
  -- second phase
  have r2 := phaseX (c := nx (c1 u L) h) (c' := nx (nx (c1 u L) h) (u 1 + pw (L - 1))) (z0 := -1 - h) (h := u 1 + pw (L - 1)) (l := L + 1) (by linarith)
    gc2 (by rw [nx_0, c11]; ring) (by rw [nx_0, c11]; linarith) (by linarith) (by linarith) (fun z h1 h2 h3 => by linarith) nn2
    (fun t h1 h2 => pos2 t h1 (by linarith)) (nx_0 _ _) (fun t h1 _ => nx_1 _ _ h1)
  rw [show L + 1 - 1 = L by ring] at r2
  have c21 : nx (c1 u L) h 1 = 2 * u' 0 := by
    have := ro_shift 1 le_rfl (L - 1) (u 0) (-1) (by linarith)
    rw [show u 0 + -1 * pw (L - 1) = h by rw [← hh]; ring, show L - 1 - 1 = L - 2 by ring] at this
    rw [nx_1 _ _ le_rfl, show (1 : Zi M0) + 1 = 2 by norm_num, c12, this, h0]; ring
  -- values at the end of the third phase
  have val : ∀ t, 1 ≤ t → t + 1 ≤ L → nx (nx (c1 u L) h) (u 1 + pw (L - 1)) t = pw (L - t) + 2 * u' t := by
    intro t t1 t2
    have s2 := ro_shift t t1 (L - 1) (u 1) 1 (by linarith)
    rw [one_mul, one_mul] at s2
    have q1 : pw (L - t) = 2 * pw (L - 1 - t) := pw_two (by ring) (by linarith)
    rw [nx_1 _ _ t1, nx_1 _ _ (by linarith : (1 : Zi M0) ≤ t + 1), s2]
    rcases tri (t + 1) L with g | g | g
    · have s1 := ro_shift (t + 1) (by linarith) (L - 1) (u 0) (-1) (by linarith)
      rw [show u 0 + -1 * pw (L - 1) = h by rw [← hh]; ring] at s1
      rw [s1, hm t t1 (by linarith), show t + 1 + 1 = t + 2 by ring]
      rcases tri (t + 2) L with g' | g' | g'
      · have q2 : pw (L - 1 - t) = 2 * pw (L - (t + 2)) := pw_two (by ring) (by linarith)
        have q3 : L - 1 - (t + 1) = L - (t + 2) := by ring
        rw [c1_mid u (by linarith) g', q3]; linarith
      · have q2 : L - 1 - (t + 1) = 0 := by linarith
        have q3 : L - 1 - t = 0 + 1 := by linarith
        rw [g', c1_top u (by linarith), q2, q1, q3, pw_two rfl le_rfl, pw_zero]; ring
      · exfalso; linarith
    · have s1 := ro_small (L - 1) (by linarith) h (by linarith) (by linarith)
      rw [show L - 1 + 1 = t + 1 by linarith] at s1
      have q2 : L - 1 - t = 0 := by linarith
      have q3 : t = L - 1 := by linarith
      rw [s1, c1_out u (by linarith) (by linarith), q1, q2, pw_zero, q3, ht]; ring
    · exfalso; linarith
  have valL : nx (nx (c1 u L) h) (u 1 + pw (L - 1)) L = 2 * u' L := by
    have s1 := ro_small L (by linarith) h (by linarith) (by linarith)
    rw [nx_1 _ _ (by linarith : (1 : Zi M0) ≤ L), nx_1 _ _ (by linarith : (1 : Zi M0) ≤ L + 1), s1, c1_out u (by linarith) (by linarith), hT]; ring
  have c30 : nx (nx (c1 u L) h) (u 1 + pw (L - 1)) 0 = 2 * u' 0 - 1 := by rw [nx_0, c21]
  have gc3 := nx_gc (c := nx (c1 u L) h) (h := u 1 + pw (L - 1)) (l := L + 1) (by linarith) gc2.2
  rw [show L + 1 - 1 = L by ring] at gc3
  have nn3 : ∀ t, 1 ≤ t → t ≤ L → 0 ≤ nx (nx (c1 u L) h) (u 1 + pw (L - 1)) t + ro t (-1 - (u 1 + pw (L - 1))) := fun t t1 t2 =>
    (nn2 (t + 1) (by linarith) (by linarith)).trans (nx_mono _ t1 (by linarith))
  have pos3 : ∀ t, 1 ≤ t → t + 2 ≤ L → 1 ≤ nx (nx (c1 u L) h) (u 1 + pw (L - 1)) t + ro t (-1 - (u 1 + pw (L - 1))) := fun t t1 t2 =>
    (pos2 (t + 1) (by linarith) (by linarith)).trans (nx_mono _ t1 (by linarith))
  generalize nx (nx (c1 u L) h) (u 1 + pw (L - 1)) = c3 at *
  -- third phase
  have r3 := bulk (c := c3) (z0 := -1 - (u 1 + pw (L - 1))) (l := L) (N := u 1 + pw (L - 1)) (by linarith) gc3 (by rw [c30]; linarith) (by linarith)
    (by linarith) (fun z h1 h2 h3 => by linarith) nn3 pos3 (u 1 + pw (L - 1)) (by linarith) le_rfl
  rw [show -1 - (u 1 + pw (L - 1)) + (u 1 + pw (L - 1)) = -1 by ring] at r3
  have a0 : ph c3 (-1) 0 = 2 * u' 0 := by rw [ph_0, c30]; ring
  have a1 : ∀ t, 1 ≤ t → ph c3 (-1) t = c3 t := fun t t1 => by rw [ph_1 _ _ t1, ro_neg1 t t1, add_zero]
  have split : ∀ t : Zi M0, 0 ≤ t → t = 0 ∨ 1 ≤ t := fun t h1 => by
    rcases Zi.disc 1 t with g | g
    · exact Or.inr g
    · exact Or.inl (le_antisymm (by linarith) h1)
  have r4 := ruleZ (a := ph c3 (-1)) (b := bl u' L) (l := L) (by linarith)
    (fun t t0 t2 => by
      rcases split t t0 with rfl | t1
      · rw [a0]; exact ⟨_, rfl⟩
      · rw [a1 t t1]; exact gc3.2 t t1 t2)
    (fun t t0 t2 => by
      rcases split t t0 with rfl | t1
      · rw [a0]; linarith
      · rw [a1 t t1]
        rcases tri t L with g | rfl | g
        · rw [val t t1 g]; linarith [P' t t1 g]
        · rw [valL]; linarith
        · exfalso; linarith)
    (fun t t1 t2 => by rw [a1 t t1, val t t1 t2]; exact P' t t1 t2)
    (fun t t0 t2 => by
      rcases split t t0 with rfl | t1
      · rw [a0, bl_0]
      · rw [a1 t t1, val t t1 t2, bl_mid u' t1 t2])
    (by rw [a1 L (by linarith), valL, bl_top u' (by linarith)]) (bl_out u' (by linarith) le_rfl) (bl_out u' (by linarith) (by linarith))
  have := (Rch.trans hf r1 (Rch.trans hf r2 r3)).trans' hf r4
  rwa [zero_add] at this

/-- End of a cycle: the overflow leads to an empty state with top index `L + 2`. -/
theorem endgame (y1 : u 1 = pw (L - 1)) {w : Ls M0} (w0 : w 0 = 0)
    (hm : ∀ t, 1 ≤ t → t + 2 ≤ L → w t = u (t + 1) + ro t (u 0 - pw (L - 1)) - pw (L - 1 - t))
    (h1 : w (L - 1) = u L - 1 + ro (L - 1) (u 0 - pw (L - 1))) (h2 : w L = -1) (h3 : w (L + 1) = 0) (h4 : w (L + 2) = 0) :
    Rch M0 (hst sk17Prog) 1 (CP u L) (CP w (L + 2)) := by
  have hf := def_hst (M0 := M0) sk17Prog
  have e1 : pw L = 2 * pw (L - 1) := pw_two (by ring) (by linarith)
  have e2 : pw (L + 1) = 2 * pw L := pw_two rfl (by linarith)
  have pp := pw_pos (L - 1) (by linarith)
  have r1 := round1 hL x0 x1 P uL
  have nn2 := mid_nn hL x0 x1 P uL
  have pos2 := mid_pos hL x0 x1 P uL
  have gc2 := nx_gc (c := c1 u L) (h := u 0 - pw (L - 1)) (l := L + 2) (by linarith) (fun t h1 _ => c1_even u (by linarith) h1)
  have c11 : c1 u L 1 = pw (L + 1) := by rw [c1_mid u le_rfl (by linarith), y1]; linarith
  rw [show L + 2 - 1 = L + 1 by ring] at gc2
  generalize hh : u 0 - pw (L - 1) = h at *
  have c20 : nx (c1 u L) h 0 = pw (L + 1) - 1 := by rw [nx_0, c11]
  have r2 := bulk (c := nx (c1 u L) h) (z0 := -1 - h) (l := L + 1) (N := pw (L + 1) + h) (by linarith) gc2 (by rw [c20]; linarith) (by linarith)
    (by linarith) (fun z h1 h2 h3 => by linarith) nn2 (fun t h1 h2 => pos2 t h1 (by linarith)) (pw (L + 1) + h) (by linarith) le_rfl
  rw [show -1 - h + (pw (L + 1) + h) = pw (L + 1) - 1 by ring] at r2
  have rs : ∀ t, 1 ≤ t → t ≤ L + 1 → ro t (pw (L + 1) - 1) = pw (L + 1 - t) := fun t t1 t2 => by
    have := ro_shift t t1 (L + 1) (-1) 1 t2
    rw [ro_neg1 t t1, one_mul, one_mul, zero_add] at this
    rwa [show pw (L + 1) - 1 = -1 + pw (L + 1) by ring]
  have a0 : ph (nx (c1 u L) h) (pw (L + 1) - 1) 0 = 0 := by rw [ph_0, c20]; ring
  have a1 : ∀ t, 1 ≤ t → t ≤ L + 1 → ph (nx (c1 u L) h) (pw (L + 1) - 1) t = c1 u L (t + 1) + 2 * ro t h + pw (L + 1 - t) := fun t t1 t2 => by
    rw [ph_1 _ _ t1, rs t t1 t2, nx_1 _ _ t1]
  have big : ∀ t, 1 ≤ t → ro t (-1 - h) ≤ ro t (pw (L + 1) - 1) := fun t t1 => ro_mono t t1 (by linarith)
  have sL := ro_small (L - 1) (by linarith) h (by linarith) (by linarith)
  rw [sub_add_cancel] at sL
  have sL1 := ro_small L (by linarith) h (by linarith) (by linarith)
  have aL : ph (nx (c1 u L) h) (pw (L + 1) - 1) L = 2 := by
    rw [a1 L (by linarith) (by linarith), sL, c1_out u (by linarith) le_rfl, show L + 1 - L = 0 + 1 by ring, pw_two rfl le_rfl, pw_zero]; ring
  have aL1 : ph (nx (c1 u L) h) (pw (L + 1) - 1) (L + 1) = 1 := by
    rw [a1 (L + 1) (by linarith) le_rfl, sL1, c1_out u (by linarith) (by linarith), sub_self, pw_zero]; ring
  have split : ∀ t : Zi M0, 0 ≤ t → t = 0 ∨ 1 ≤ t := fun t h1 => by
    rcases Zi.disc 1 t with g | g
    · exact Or.inr g
    · exact Or.inl (le_antisymm (by linarith) h1)
  have r3 := ruleO (a := ph (nx (c1 u L) h) (pw (L + 1) - 1)) (b := bl w (L + 2)) (l := L + 1) (by linarith)
    (fun t t0 t2 => by
      rcases split t t0 with rfl | t1
      · rw [a0]; exact ⟨0, by ring⟩
      · rw [a1 t t1 (by linarith), pw_two (m := L + 1 - t) (n := L - t) (by ring) (by linarith)]
        exact ((c1_even u (by linarith) (by linarith)).add ⟨_, rfl⟩).add ⟨_, rfl⟩)
    (by rw [aL1]; exact ⟨0, by ring⟩)
    (fun t t0 t2 => by
      rcases split t t0 with rfl | t1
      · rw [a0]
      · rw [ph_1 _ _ t1]; linarith [nn2 t t1 t2, big t t1])
    (fun t t1 t2 => by
      rcases tri t L with g | rfl | g
      · rw [ph_1 _ _ t1]; linarith [pos2 t t1 g, big t t1]
      · rw [aL]; linarith
      · exfalso; linarith)
    (fun t t0 t2 => by
      rcases split t t0 with rfl | t1
      · rw [a0, bl_0, w0, mul_zero]
      · rw [a1 t t1 (by linarith), bl_mid w t1 (by linarith)]
        have q1 : pw (L + 2 - t) = 2 * pw (L + 1 - t) := pw_two (by ring) (by linarith)
        have q2 : pw (L + 1 - t) = 2 * pw (L - t) := pw_two (by ring) (by linarith)
        rcases tri (t + 1) L with g | g | g
        · have q3 : pw (L - t) = 2 * pw (L - 1 - t) := pw_two (by ring) (by linarith)
          have q4 : L - (t + 1) = L - 1 - t := by ring
          rw [c1_mid u (by linarith) g, hm t t1 (by linarith), q4]; linarith
        · have q3 : L - t = 0 + 1 := by linarith
          have q4 : t = L - 1 := by linarith
          have q5 : pw (L - t) = 2 := by rw [q3, pw_two rfl le_rfl, pw_zero, mul_one]
          rw [g, c1_top u (by linarith), q4, h1, ← q4]; linarith
        · obtain rfl : t = L := le_antisymm (by linarith) (by linarith)
          have q5 : pw (t - t) = 1 := by rw [sub_self, pw_zero]
          rw [c1_out u (by linarith) le_rfl, sL, h2]; linarith)
    (by rw [aL1, bl_mid w (by linarith) (by linarith), h3, show L + 2 - (L + 1) = 0 + 1 by ring, pw_two rfl le_rfl, pw_zero]; ring)
    (by rw [show L + 1 + 1 = L + 2 by ring, bl_top w (by linarith), h4]; ring)
    (bl_out w (by linarith) (by linarith)) (bl_out w (by linarith) (by linarith))
  have := (Rch.trans hf r1 r2).trans' hf r3
  rw [zero_add, show L + 1 + 3 = L + 2 + 2 by ring] at this
  exact this

end Round

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Skelet 17, part 6: the local invariant. -/

noncomputable def I (t j : Zi M0) : Zi M0 := if t = j then 1 else 0
lemma I_eq (t : Zi M0) : I t t = 1 := if_pos rfl
lemma I_ne {t j : Zi M0} (h : t ≠ j) : I t j = 0 := if_neg h
lemma I_nn (t j : Zi M0) : 0 ≤ I t j := by unfold I; split_ifs <;> linarith

/-- the 2-adic valuation is odd / even -/
def OV (z : Zi M0) : Prop := ∃ v, 0 ≤ v ∧ Od v ∧ V v z
def EV (z : Zi M0) : Prop := ∃ v, 0 ≤ v ∧ Ev v ∧ V v z
lemma Od_Ev {x : Zi M0} (h : Od x) (g : Ev x) : False := by
  obtain ⟨a, rfl⟩ := h; obtain ⟨b, hb⟩ := g; exact Zi.even_ne_odd hb.symm
lemma Od_or_Ev (x : Zi M0) : Od x ∨ Ev x := by
  obtain ⟨q, h | h⟩ := Zi.parity x
  · exact Or.inr ⟨q, h⟩
  · exact Or.inl ⟨q, h⟩
lemma OV_EV {z : Zi M0} (h : OV z) (g : EV z) : False := by
  obtain ⟨v, h1, h2, h3⟩ := h; obtain ⟨v', g1, g2, g3⟩ := g
  exact Od_Ev h2 (V_unique v h1 v' z g1 h3 g3 ▸ g2)

/-- shared part: `u` is the coordinate list of an empty state with top index `L`; one round adds 1 at the index `j` only -/
def Core (u : Ls M0) (L j : Zi M0) : Prop :=
  3 ≤ L ∧ Od L ∧ 0 ≤ u 0 ∧ 0 ≤ u L ∧ (∀ t, 1 ≤ t → t + 1 ≤ L → 1 ≤ pw (L - t) + 2 * u t) ∧
  u 2 + ro 1 (u 0) = u 0 + I 0 j ∧ (∀ t, 1 ≤ t → t + 2 ≤ L → u (t + 2) + ro (t + 1) (u 0) + ro t (u 1) = u t + I t j) ∧
  ro (L - 1) (u 1) = u (L - 1) + I (L - 1) j

def Inv (u : Ls M0) (L j : Zi M0) : Prop :=
  Core u L j ∧ ro L (u 1 + pw (L - 1)) = u L + I L j ∧ 0 ≤ j ∧ j ≤ L ∧ -2 ≤ u 1 ∧ u 1 + 1 ≤ pw (L - 1) ∧
  ((Od j ∧ (u 0 = 0 ∨ (u 0 ≤ u 1 ∧ OV (u 0))) ∧ ∀ z, u 0 + 1 ≤ z → z ≤ u 1 → EV z) ∨
   (Ev j ∧ u 0 + 1 ≤ u 1 ∧ OV (u 1) ∧ ∀ z, u 0 + 1 ≤ z → z + 1 ≤ u 1 → EV z))

/-- the state just before the overflow -/
def End (u : Ls M0) (L : Zi M0) : Prop := Core u L (-1) ∧ u L = 1 ∧ u 1 = pw (L - 1) ∧ u 0 = pw (L - 1) - 2

lemma split0 {t : Zi M0} (h1 : 0 ≤ t) : t = 0 ∨ 1 ≤ t := by
  rcases Zi.disc 1 t with g | g
  · exact Or.inr g
  · exact Or.inl (le_antisymm (by linarith) h1)

lemma top_neg {L y : Zi M0} (hL : 1 ≤ L) (h1 : -pw (L - 1) ≤ y) (h2 : y + 1 ≤ 0) : ro L (y + pw (L - 1)) = 0 := by
  have := ro_small (L - 1) (by linarith) (y + pw (L - 1)) (by linarith [pw_pos (L - 1) (by linarith)]) (by linarith)
  rwa [sub_add_cancel] at this
lemma top_nn {L y : Zi M0} (hL : 1 ≤ L) (h1 : 0 ≤ y) (h2 : y + 1 ≤ pw (L - 1)) : ro L (y + pw (L - 1)) = 1 := by
  have e1 : pw L = 2 * pw (L - 1) := pw_two (by ring) (by linarith)
  have s := ro_small (L - 1) (by linarith) (y - pw (L - 1)) (by linarith) (by linarith)
  have := ro_shift L hL L (y - pw (L - 1)) 1 le_rfl
  rw [sub_add_cancel] at s
  rw [s, sub_self, pw_zero, show y - pw (L - 1) + 1 * pw L = y + pw (L - 1) by rw [e1]; ring] at this
  rw [this]; ring

/-- the round changes exactly the entry `j` -/
lemma inv_round {u : Ls M0} {L j : Zi M0} (H : Inv u L j) : Rch M0 (hst sk17Prog) 1 (CP u L) (CP (u.upd j (u j + 1)) L) := by
  obtain ⟨⟨hL, oL, x0, uL, P, d0, dm, dt⟩, dL, j0, jL, y0, y1, AB⟩ := H
  have up : ∀ t, u.upd j (u j + 1) t = u t + I t j := fun t => by
    rw [IFun.upd_app]; unfold I
    by_cases h : t = j
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h, add_zero]
  have x1 : u 0 + 1 ≤ pw (L - 1) := by
    rcases AB with ⟨_, h | ⟨h, _⟩, _⟩ | ⟨_, h, _⟩
    · have := pw_mono (m := 1) (n := L - 1) (by linarith) (by linarith)
      rw [pw_two (m := (1 : Zi M0)) (n := 0) (by ring) le_rfl, pw_zero] at this
      linarith
    · linarith
    · linarith
  refine round hL x0 x1 P uL y1 (fun t h1 h2 => ?_) ?_ ?_ (fun t h1 h2 => ?_) ?_ ?_ ?_
  · rw [up]; linarith [P t h1 h2, I_nn t j]
  · rw [up]; linarith [I_nn 0 j]
  · rw [up, d0]
  · rw [up, dm t h1 h2]
  · rw [up, dt]
  · rw [up, dL]
  · rw [up]; linarith [I_nn L j]

lemma ev_sub2 {j : Zi M0} : (Od j → Od (j - 2)) ∧ (Ev j → Ev (j - 2)) :=
  ⟨fun ⟨q, h⟩ => ⟨q - 1, by rw [h]; ring⟩, fun ⟨q, h⟩ => ⟨q - 1, by rw [h]; ring⟩⟩

lemma inv_next {u : Ls M0} {L j : Zi M0} (H : Inv u L j) :
    (∃ j', Inv (u.upd j (u j + 1)) L j') ∨ End (u.upd j (u j + 1)) L := by
  obtain ⟨⟨hL, oL, x0, uL, P, d0, dm, dt⟩, dL, j0, jL, y0, y1, AB⟩ := H
  have up : ∀ t, u.upd j (u j + 1) t = u t + I t j := fun t => by
    rw [IFun.upd_app]; unfold I
    by_cases h : t = j
    · rw [if_pos h, if_pos h, h]
    · rw [if_neg h, if_neg h, add_zero]
  generalize u.upd j (u j + 1) = u' at up ⊢
  have P' : ∀ t, 1 ≤ t → t + 1 ≤ L → 1 ≤ pw (L - t) + 2 * u' t := fun t h1 h2 => by rw [up]; linarith [P t h1 h2, I_nn t j]
  have x0' : 0 ≤ u' 0 := by rw [up]; linarith [I_nn 0 j]
  have uL' : 0 ≤ u' L := by rw [up]; linarith [I_nn L j]
  have q2 : pw (L - 1) = 2 * pw (L - 2) := pw_two (by ring) (by linarith)
  have q3 : pw (L - 2) = 2 * pw (L - 3) := pw_two (by ring) (by linarith)
  have q4 := pw_pos (L - 3) (by linarith)
  rcases split0 j0 with rfl | j1
  · -- pulse at 0
    left
    rcases AB with ⟨h, _⟩ | ⟨_, h1, h2, h3⟩
    · exact (Od_Ev h ⟨0, by ring⟩).elim
    have e0 : u' 0 = u 0 + 1 := by rw [up, I_eq]
    have e1 : u' 1 = u 1 := by rw [up, I_ne (by norm_num), add_zero]
    have e2 : ∀ t, 1 ≤ t → u' t = u t := fun t ht => by rw [up, I_ne (by intro h; linarith), add_zero]
    obtain ⟨v, v0, hv⟩ := V_exists (u 0 + 1) (by intro h; linarith)
    have vL : v + 1 ≤ L - 1 := V_lt (by linarith) v0 hv (by linarith) (by linarith)
    have st : ∀ t, 1 ≤ t → ro t (u' 0) = ro t (u 0) + I t (v + 1) := fun t ht => by rw [e0, ro_step t ht v _ v0 hv]; rfl
    have sh : ∀ t : Zi M0, I (t + 1) (v + 1) = I t v := fun t => by
      unfold I
      by_cases h : t = v
      · rw [if_pos h, if_pos (by rw [h])]
      · rw [if_neg h, if_neg fun h' => h (add_right_cancel h')]
    refine ⟨v, ⟨hL, oL, x0', uL', P', ?_, fun t t1 t2 => ?_, ?_⟩, ?_, v0, by linarith, by rw [e1]; exact y0, by rw [e1]; exact y1, ?_⟩
    · have := sh 0
      rw [zero_add] at this
      rw [e2 2 (by linarith), st 1 le_rfl, this, e0]
      rw [I_eq] at d0; linarith
    · rw [e2 _ (by linarith), st _ (by linarith), e1, sh, e2 t t1]
      have := dm t t1 t2
      rw [I_ne (by intro h; linarith)] at this; linarith
    · rw [e1, dt, e2 _ (by linarith), I_ne (by intro h; linarith), I_ne (by intro h; linarith)]
    · rw [e1, dL, e2 _ (by linarith), I_ne (by intro h; linarith), I_ne (by intro h; linarith)]
    · rw [e0, e1]
      rcases h1.eq_or_lt with g | g
      · left
        rw [← g] at h2
        obtain ⟨v', a1, a2, a3⟩ := h2
        refine ⟨V_unique v v0 v' _ a1 hv a3 ▸ a2, Or.inr ⟨h1, v', a1, a2, a3⟩, fun z z1 z2 => by exfalso; linarith⟩
      · right
        have g' := Zi.lt_iff_add_one_le.mp g
        obtain ⟨v', a1, a2, a3⟩ := h3 _ le_rfl g'
        exact ⟨V_unique v v0 v' _ a1 hv a3 ▸ a2, g', h2, fun z z1 z2 => h3 z (by linarith) z2⟩
  rcases j1.eq_or_lt with rfl | j2
  · -- pulse at 1
    rcases AB with ⟨_, h1, h2⟩ | ⟨h, _⟩
    swap
    · exact (Od_Ev ⟨0, by ring⟩ h).elim
    have e0 : u' 0 = u 0 := by rw [up, I_ne (by norm_num), add_zero]
    have e1 : u' 1 = u 1 + 1 := by rw [up, I_eq]
    have e2 : ∀ t, 2 ≤ t → u' t = u t := fun t ht => by rw [up, I_ne (by intro h; linarith), add_zero]
    have d0' : u' 2 + ro 1 (u' 0) = u' 0 := by rw [e2 2 le_rfl, e0, d0, I_ne (by norm_num), add_zero]
    rcases y1.eq_or_lt with g | g
    · -- end of the cycle
      right
      have st : ∀ t, 1 ≤ t → t + 1 ≤ L → ro t (u' 1) = ro t (u 1) := fun t t1 t2 => by
        have hv : V (L - 1) (u 1 + 1) := ⟨0, by rw [g]; ring⟩
        rw [e1, ro_step t t1 (L - 1) _ (by linarith) hv, if_neg (by intro h; linarith), add_zero]
      have hx : u 0 = pw (L - 1) - 2 := by
        have o1 : OV (pw (L - 1) - 2) := ⟨1, by linarith, ⟨0, by ring⟩, pw (L - 3) - 1, by
          rw [pw_two (m := (1 : Zi M0)) (n := 0) (by ring) le_rfl, pw_zero, q2, q3]; ring⟩
        have lo : pw (L - 1) - 2 ≤ u 0 := by
          rcases Zi.disc (pw (L - 1) - 2) (u 0) with a | a
          · exact a
          · exact (OV_EV o1 (h2 _ a (by linarith))).elim
        rcases h1 with a | ⟨a, b⟩
        · linarith
        · rcases Zi.disc (u 0) (pw (L - 1) - 2) with a' | a'
          · exact le_antisymm a' lo
          · exfalso
            have e : u 0 = pw (L - 1) - 1 := le_antisymm (by linarith) (by linarith)
            refine OV_EV b ⟨0, le_rfl, ⟨0, by ring⟩, ?_⟩
            rw [e, q2]
            have := V_zero (M0 := M0) (pw (L - 2) - 1)
            rwa [show 2 * (pw (L - 2) - 1) + 1 = 2 * pw (L - 2) - 1 by ring] at this
      refine ⟨⟨hL, oL, x0', uL', P', ?_, fun t t1 t2 => ?_, ?_⟩, ?_, by rw [e1]; exact g, by rw [e0]; exact hx⟩
      · rw [d0', I_ne (by norm_num), add_zero]
      · rw [e2 _ (by linarith), e0, st t t1 (by linarith), dm t t1 t2, up, I_ne (show t ≠ -1 by intro h; linarith), add_zero]
      · rw [st _ (by linarith) (by linarith), dt, up, I_ne (show L - 1 ≠ -1 by intro h; linarith), add_zero]
      · rw [e2 L (by linarith)]
        rw [top_nn (by linarith) (by linarith) y1, I_ne (by intro h; linarith)] at dL
        linarith
    · left
      have g' : u 1 + 1 + 1 ≤ pw (L - 1) := Zi.lt_iff_add_one_le.mp g
      by_cases hz : u 1 + 1 = 0
      · -- the coordinate 1 passes zero: new pulse at the top
        have hu : u 1 = -1 := by linarith
        have hx : u 0 = 0 := by
          rcases h1 with a | ⟨a, _⟩
          · exact a
          · exfalso; linarith
        have st : ∀ t, 1 ≤ t → ro t (u' 1) = ro t (u 1) := fun t t1 => by rw [e1, hz, hu, ro_zero t t1, ro_neg1 t t1]
        refine ⟨L, ⟨hL, oL, x0', uL', P', ?_, fun t t1 t2 => ?_, ?_⟩, ?_, by linarith, le_rfl, by rw [e1]; linarith, by rw [e1]; exact g', Or.inl
          ⟨oL, Or.inl (by rw [e0, hx]), fun z z1 z2 => by exfalso; rw [e0, hx] at z1; rw [e1, hz] at z2; linarith⟩⟩
        · rw [d0', I_ne (by intro h; linarith), add_zero]
        · rw [e2 _ (by linarith), e0, st t t1, dm t t1 t2, up, I_ne (show t ≠ L by intro h; linarith), add_zero]
        · rw [st _ (by linarith), dt, up, I_ne (show L - 1 ≠ L by intro h; linarith), add_zero]
        · rw [e2 L (by linarith), I_eq, e1, hz, top_nn (by linarith) le_rfl (by linarith)]
          rw [hu, top_neg (by linarith) (by linarith) (by linarith), I_ne (by intro h; linarith)] at dL
          linarith
      · obtain ⟨v, v0, hv⟩ := V_exists _ hz
        have vL : v + 1 ≤ L - 1 := V_lt (by linarith) v0 hv (by linarith) (by linarith)
        have st : ∀ t, 1 ≤ t → ro t (u' 1) = ro t (u 1) + I t (v + 1) := fun t t1 => by rw [e1, ro_step t t1 v _ v0 hv]; rfl
        have xy : u 0 ≤ u 1 + 1 ∨ u 1 = -2 := by
          rcases h1 with a | ⟨a, _⟩
          · rcases Zi.disc (-1) (u 1) with b | b
            · left; linarith
            · right; exact le_antisymm (by linarith) y0
          · left; linarith
        refine ⟨v + 1, ⟨hL, oL, x0', uL', P', ?_, fun t t1 t2 => ?_, ?_⟩, ?_, by linarith, by linarith, by rw [e1]; linarith, by rw [e1]; exact g', ?_⟩
        · rw [d0', I_ne (by intro h; linarith), add_zero]
        · rw [e2 _ (by linarith), e0, st t t1, ← add_assoc, dm t t1 t2, up]
        · rw [st _ (by linarith), dt, up]
        · rw [e2 L (by linarith), I_ne (by intro h; linarith), add_zero, e1]
          rw [I_ne (by intro h; linarith), add_zero] at dL
          rw [← dL]
          rcases Zi.disc 0 (u 1) with a | a
          · rw [top_nn (by linarith) a y1, top_nn (by linarith) (by linarith) g']
          · have b : u 1 + 1 + 1 ≤ 0 := by
              rcases Zi.disc (u 1 + 1) (-1) with b | b
              · linarith
              · exact absurd (le_antisymm (by linarith) (by linarith)) hz
            rw [top_neg (by linarith) (by linarith) a, top_neg (by linarith) (by linarith) b]
        · rw [e0, e1]
          rcases Od_or_Ev v with ov | ev
          · right
            have u1 : 0 ≤ u 1 := by
              rcases Zi.disc 0 (u 1) with a | a
              · exact a
              · exfalso
                have e : u 1 + 1 = 2 * (-1) + 1 := by
                  rcases Zi.disc (u 1 + 1) (-1) with b | b
                  · linarith
                  · exact absurd (le_antisymm (by linarith) (by linarith)) hz
                rw [e] at hv
                rw [V_odd v0 hv] at ov
                exact Od_Ev ov ⟨0, by ring⟩
            refine ⟨?_, ?_, ⟨v, v0, ov, hv⟩, fun z z1 z2 => h2 z z1 (by linarith)⟩
            · obtain ⟨q, hq⟩ := ov; exact ⟨q + 1, by rw [hq]; ring⟩
            · rcases h1 with a | ⟨a, _⟩ <;> linarith
          · left
            refine ⟨?_, ?_, fun z z1 z2 => ?_⟩
            · obtain ⟨q, hq⟩ := ev; exact ⟨q, by rw [hq]⟩
            · rcases h1 with a | ⟨a, b⟩
              · exact Or.inl a
              · exact Or.inr ⟨by linarith, b⟩
            · rcases z2.eq_or_lt with a | a
              · rw [a]; exact ⟨v, v0, ev, hv⟩
              · exact h2 z z1 (by have := Zi.lt_iff_add_one_le.mp a; linarith)
  · -- pulse at `j ≥ 2`: it moves two places down
    left
    have j2' : 2 ≤ j := by have := Zi.lt_iff_add_one_le.mp j2; linarith
    have e0 : u' 0 = u 0 := by rw [up, I_ne (by intro h; linarith), add_zero]
    have e1 : u' 1 = u 1 := by rw [up, I_ne (by intro h; linarith), add_zero]
    have sh : ∀ t : Zi M0, I (t + 2) j = I t (j - 2) := fun t => by
      unfold I
      by_cases h : t + 2 = j
      · rw [if_pos h, if_pos (by linarith)]
      · rw [if_neg h, if_neg fun h' => h (by linarith)]
    refine ⟨j - 2, ⟨hL, oL, x0', uL', P', ?_, fun t t1 t2 => ?_, ?_⟩, ?_, by linarith, by linarith, by rw [e1]; exact y0, by rw [e1]; exact y1, ?_⟩
    · have := sh 0
      rw [zero_add] at this
      rw [up 2, e0, this]
      rw [I_ne (by intro h; linarith)] at d0; linarith
    · rw [up (t + 2), e0, e1, sh, up t]; linarith [dm t t1 t2]
    · rw [e1, dt, up, I_ne (show L - 1 ≠ j - 2 by intro h; linarith), add_zero]
    · rw [e1, dL, up, I_ne (show L ≠ j - 2 by intro h; linarith), add_zero]
    · rw [e0, e1]
      rcases AB with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨ev_sub2.1 a, b⟩
      · exact Or.inr ⟨ev_sub2.2 a, b⟩

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel} {α β γ δ : Type} [Rep M0 α] [Rep M0 β] [Rep M0 γ] [Rep M0 δ]

/- Skelet 17, part 7: the next cycle, the start, the theorem. -/

lemma ro_m2 {t : Zi M0} (ht : 2 ≤ t) : ro t (-2) = 0 := by
  have := ro_succ (j := t - 1) (by linarith) (-2)
  rw [sub_add_cancel] at this
  rw [this, hf_of_even (q := -1) (by ring), ro_neg1 _ (by linarith)]
lemma ro_m2_1 : ro (1 : Zi M0) (-2) = -1 := by rw [ro_one]; exact hf_of_odd (by ring)

/-- the entries of the state before the overflow, counted from the top -/
lemma end_closed {u : Ls M0} {L : Zi M0} (H : End u L) (d : Zi M0) (hd : 0 ≤ d) :
    d + 3 ≤ L → (Ev d → u (L - 1 - d) = pw (d + 1) - 1) ∧ (Od d → u (L - 1 - d) = pw (d + 1)) := by
  obtain ⟨⟨hL, oL, x0, uL0, P, d0, dm, dt⟩, uL, hy, hx⟩ := H
  have r0 : ∀ t, 2 ≤ t → t + 1 ≤ L → ro t (u 0) = pw (L - 1 - t) := fun t t1 t2 => by
    have := ro_shift t (by linarith) (L - 1) (-2) 1 (by linarith)
    rw [ro_m2 t1, one_mul, one_mul, zero_add] at this
    rw [hx, show pw (L - 1) - 2 = -2 + pw (L - 1) by ring, this]
  have r1 : ∀ t, 1 ≤ t → t + 1 ≤ L → ro t (u 1) = pw (L - 1 - t) := fun t t1 t2 => by
    have := ro_shift t t1 (L - 1) 0 1 (by linarith)
    rw [ro_zero t t1, one_mul, one_mul, zero_add, zero_add] at this
    rw [hy, this]
  have nI : ∀ t : Zi M0, 0 ≤ t → I t (-1) = 0 := fun t h => I_ne (by intro h'; linarith)
  have p1 : pw (1 : Zi M0) = 2 := by rw [pw_two (m := (1 : Zi M0)) (n := 0) (by ring) le_rfl, pw_zero, mul_one]
  refine Zi.strong (P := fun d => d + 3 ≤ L → (Ev d → u (L - 1 - d) = pw (d + 1) - 1) ∧ (Od d → u (L - 1 - d) = pw (d + 1))) ?_ ?_ d hd
  · have hu : DefF M0 (fun d : Zi M0 => u (L - 1 - d)) := DefF.app (DefF.const _) (Zi.dSub (DefF.const _) DefF.id)
    have hp : DefF M0 (fun d : Zi M0 => pw (d + 1)) := dPw (Zi.dAdd DefF.id (DefF.const _))
    exact (Zi.dLe (Zi.dAdd DefF.id (DefF.const _)) (DefF.const _)).imp (((dEv DefF.id).imp (Def.eq hu (Zi.dSub hp (DefF.const _)))).and
      ((dOd DefF.id).imp (Def.eq hu hp)))
  · intro d d0' ih h
    rcases Zi.disc d 0 with g | g
    · obtain rfl : d = 0 := le_antisymm g d0'
      rw [r1 _ (by linarith) (by linarith), nI _ (by linarith), sub_self, pw_zero] at dt
      refine ⟨fun _ => ?_, fun o => (Od_Ev o ⟨0, by ring⟩).elim⟩
      rw [sub_zero, zero_add, p1]; linarith
    · rcases Zi.disc d 1 with g' | g'
      · obtain rfl : d = 1 := le_antisymm g' (by linarith)
        have := dm (L - 1 - 1) (by linarith) (by linarith)
        rw [show L - 1 - 1 + 2 = L by ring, uL, r0 _ (by linarith) (by linarith), r1 _ (by linarith) (by linarith), nI _ (by linarith),
          show L - 1 - (L - 1 - 1 + 1) = 0 by ring, show L - 1 - (L - 1 - 1) = 1 by ring, pw_zero, p1] at this
        refine ⟨fun e => (Od_Ev ⟨0, by ring⟩ e).elim, fun _ => ?_⟩
        rw [pw_two (m := (1 : Zi M0) + 1) (n := 1) rfl (by linarith), p1]; linarith
      · have := dm (L - 1 - d) (by linarith) (by linarith)
        have q1 : pw d = 2 * pw (d - 1) := pw_two (by ring) (by linarith)
        have q2 : pw (d + 1) = 2 * pw d := pw_two rfl (by linarith)
        rw [show L - 1 - d + 2 = L - 1 - (d - 2) by ring, r0 _ (by linarith) (by linarith), r1 _ (by linarith) (by linarith), nI _ (by linarith),
          show L - 1 - (L - 1 - d + 1) = d - 1 by ring, show L - 1 - (L - 1 - d) = d by ring] at this
        have ih' := ih (d - 2) (by linarith) (by linarith) (by linarith)
        rw [show d - 2 + 1 = d - 1 by ring] at ih'
        constructor
        · intro e; linarith [ih'.1 (ev_sub2.2 e)]
        · intro e; linarith [ih'.2 (ev_sub2.1 e)]

/-- the first state of the cycle with top index `L + 2` -/
noncomputable def wl (L : Zi M0) : Ls M0 := lam (fun t => if t = 1 then -2 else if Od t ∧ 3 ≤ t ∧ t ≤ L then -1 else 0)
lemma wl_app (L t : Zi M0) : wl L t = if t = 1 then -2 else if Od t ∧ 3 ≤ t ∧ t ≤ L then -1 else 0 :=
  defF_ls (DefF.ite' (Def.eq DefF.id (DefF.const _)) (DefF.const _) (DefF.ite' ((dOd DefF.id).and ((Zi.dLe (DefF.const _) DefF.id).and
    (Zi.dLe DefF.id (DefF.const _)))) (DefF.const _) (DefF.const _))) t

set_option maxHeartbeats 1600000 in
lemma end_next {u : Ls M0} {L : Zi M0} (H : End u L) :
    Rch M0 (hst sk17Prog) 1 (CP u L) (CP (wl L) (L + 2)) ∧ Inv (wl L) (L + 2) L := by
  have cl := end_closed H
  obtain ⟨⟨hL, oL, x0, uL0, P, d0, dm, dt⟩, uL, hy, hx⟩ := H
  have w1 : wl L 1 = -2 := by rw [wl_app, if_pos rfl]
  have wo : ∀ t, 2 ≤ t → Od t → t ≤ L → wl L t = -1 := fun t t1 o t2 => by
    have t3 : 3 ≤ t := by
      rcases Zi.disc 3 t with g | g
      · exact g
      · obtain rfl : t = 2 := le_antisymm (by linarith) t1
        exact (Od_Ev o ⟨1, by ring⟩).elim
    rw [wl_app, if_neg (by intro h; linarith), if_pos ⟨o, t3, t2⟩]
  have we : ∀ t, Ev t → wl L t = 0 := fun t e => by
    rw [wl_app, if_neg (by rintro rfl; exact Od_Ev ⟨0, by ring⟩ e), if_neg fun h => Od_Ev h.1 e]
  have wb : ∀ t, L + 1 ≤ t → wl L t = 0 := fun t h => by
    rw [wl_app, if_neg (by intro h; linarith), if_neg fun h => by linarith [h.2.2]]
  obtain ⟨m, hm⟩ := oL
  have eL1 : Ev (L - 1) := ⟨m, by rw [hm]; ring⟩
  have w0 : wl L 0 = 0 := we 0 ⟨0, by ring⟩
  have hh : u 0 - pw (L - 1) = -2 := by rw [hx]; ring
  have p1 : pw (1 : Zi M0) = 2 := by rw [pw_two (m := (1 : Zi M0)) (n := 0) (by ring) le_rfl, pw_zero, mul_one]
  have p2 : pw (2 : Zi M0) = 4 := by rw [pw_two (m := (2 : Zi M0)) (n := 1) (by ring) (by linarith), p1]; norm_num
  have p3 : pw (3 : Zi M0) = 8 := by rw [pw_two (m := (3 : Zi M0)) (n := 2) (by ring) (by linarith), p2]; norm_num
  constructor
  · refine endgame hL x0 (by linarith) P uL0 hy w0 (fun t t1 t2 => ?_) ?_ (wo L (by linarith) ⟨m, hm⟩ le_rfl) (wb _ le_rfl) (wb _ (by linarith))
    · rw [hh]
      have c := cl (L - 1 - (t + 1)) (by linarith) (by linarith)
      rw [show L - 1 - (L - 1 - (t + 1)) = t + 1 by ring, show L - 1 - (t + 1) + 1 = L - 1 - t by ring] at c
      rcases Od_or_Ev t with o | e
      · have e' : Ev (L - 1 - (t + 1)) := by obtain ⟨q, hq⟩ := o; exact ⟨m - q - 1, by rw [hm, hq]; ring⟩
        rw [c.1 e']
        rcases t1.eq_or_lt with g | g
        · rw [← g, w1, ro_m2_1]; ring
        · have g' := Zi.lt_iff_add_one_le.mp g
          rw [wo t (by linarith) o (by linarith), ro_m2 (by linarith)]; ring
      · have o' : Od (L - 1 - (t + 1)) := by obtain ⟨q, hq⟩ := e; exact ⟨m - q - 1, by rw [hm, hq]; ring⟩
        have t3 : 2 ≤ t := by
          rcases Zi.disc 2 t with g | g
          · exact g
          · obtain rfl : t = 1 := le_antisymm (by linarith) t1
            exact (Od_Ev ⟨0, by ring⟩ e).elim
        rw [c.2 o', we t e, ro_m2 t3]; ring
    · rw [hh, we _ eL1, uL, ro_m2 (by linarith)]; ring
  · have r0 : ∀ t, 1 ≤ t → ro t (wl L 0) = 0 := fun t t1 => by rw [w0, ro_zero t t1]
    refine ⟨⟨by linarith, ⟨m + 1, by rw [hm]; ring⟩, by rw [w0], by rw [wb _ (by linarith)], fun t t1 t2 => ?_, ?_, fun t t1 t2 => ?_, ?_⟩, ?_,
      by linarith, by linarith, by rw [w1], ?_, Or.inl ⟨⟨m, hm⟩, Or.inl w0, fun z z1 z2 => by exfalso; rw [w0] at z1; rw [w1] at z2; linarith⟩⟩
    · rcases t1.eq_or_lt with g | g
      · rw [← g, w1]
        have := pw_mono (m := 3) (n := L + 2 - 1) (by linarith) (by linarith)
        linarith
      · have g' := Zi.lt_iff_add_one_le.mp g
        rcases Od_or_Ev t with o | e
        · rcases tri t L with a | a | a
          · rw [wo t (by linarith) o (by linarith)]
            have := pw_mono (m := 2) (n := L + 2 - t) (by linarith) (by linarith)
            linarith
          · rw [wo t (by linarith) o (by linarith), a, show L + 2 - L = 2 by ring, p2]; norm_num
          · rw [wb t a]; linarith [pw_pos (L + 2 - t) (by linarith)]
        · rw [we t e]; linarith [pw_pos (L + 2 - t) (by linarith)]
    · rw [we 2 ⟨1, by ring⟩, r0 1 le_rfl, w0, I_ne (by intro h; linarith)]
    · rw [r0 _ (by linarith), w1]
      rcases t1.eq_or_lt with g | g
      · rw [← g, w1, ro_m2_1, show (1 : Zi M0) + 2 = 3 by norm_num, wo 3 (by linarith) ⟨1, by ring⟩ hL, I_ne (by intro h; linarith)]; ring
      · have g' := Zi.lt_iff_add_one_le.mp g
        rw [ro_m2 (by linarith)]
        rcases Od_or_Ev t with o | e
        · have o2 : Od (t + 2) := by obtain ⟨q, hq⟩ := o; exact ⟨q + 1, by rw [hq]; ring⟩
          rw [wo t (by linarith) o (by linarith)]
          rcases tri t L with a | a | a
          · rcases a.eq_or_lt with a' | a'
            · exfalso; exact Od_Ev o ⟨m, by linarith⟩
            · have a2 := Zi.lt_iff_add_one_le.mp a'
              rw [wo (t + 2) (by linarith) o2 (by linarith), I_ne (by intro h; linarith)]; ring
          · rw [wb (t + 2) (by linarith), a, I_eq]; ring
          · exfalso; linarith
        · have e2 : Ev (t + 2) := by obtain ⟨q, hq⟩ := e; exact ⟨q + 1, by rw [hq]; ring⟩
          have ne : t ≠ L := fun h => Od_Ev ⟨m, hm⟩ (h ▸ e)
          rw [we t e, we _ e2, I_ne ne]; ring
    · rw [w1, ro_m2 (by linarith), wb _ (by linarith), I_ne (by intro h; linarith), add_zero]
    · have := pw_mono (m := 3) (n := L + 2 - 1) (by linarith) (by linarith)
      rw [w1, top_neg (by linarith) (by linarith) (by linarith), wb _ (by linarith), I_ne (by intro h; linarith), add_zero]
    · rw [w1]; linarith [pw_pos (L + 2 - 1) (by linarith)]

/- definability of the set of checkpoints -/

lemma dI {f g : γ → Zi M0} (hf : DefF M0 f) (hg : DefF M0 g) : DefF M0 (fun c => I (f c) (g c)) :=
  DefF.ite' (Def.eq hf hg) (DefF.const _) (DefF.const _)
lemma dOV {f : γ → Zi M0} (hf : DefF M0 f) : Def M0 (fun c => OV (f c)) :=
  Def.ex (P := fun c v => 0 ≤ v ∧ Od v ∧ V v (f c)) ((Zi.dLe (DefF.const _) DefF.snd).and ((dOd DefF.snd).and (dV DefF.snd (hf.comp DefF.fst))))
lemma dEV {f : γ → Zi M0} (hf : DefF M0 f) : Def M0 (fun c => EV (f c)) :=
  Def.ex (P := fun c v => 0 ≤ v ∧ Ev v ∧ V v (f c)) ((Zi.dLe (DefF.const _) DefF.snd).and ((dEv DefF.snd).and (dV DefF.snd (hf.comp DefF.fst))))

lemma dBl {u : γ → Ls M0} {L : γ → Zi M0} (hu : DefF M0 u) (hL : DefF M0 L) : DefF M0 (fun c => bl (u c) (L c)) := by
  refine DefF.of_pointwise (DefF.congr ?_ fun p => (bl_app (u p.1) (L p.1) p.2).symm)
  have h1 : DefF M0 (fun p : γ × Zi M0 => u p.1) := hu.comp DefF.fst
  have h2 : DefF M0 (fun p : γ × Zi M0 => L p.1) := hL.comp DefF.fst
  have h3 : DefF M0 (fun p : γ × Zi M0 => p.2) := DefF.snd
  exact DefF.ite' (Def.eq h3 (DefF.const _)) (Zi.dMul (DefF.const _) (DefF.app h1 (DefF.const _))) (DefF.ite' (Zi.dLe (Zi.dAdd h3 (DefF.const _)) h2)
    (Zi.dAdd (dPw (Zi.dSub h2 h3)) (Zi.dMul (DefF.const _) (DefF.app h1 h3))) (DefF.ite' (Def.eq h3 h2)
    (Zi.dAdd (Zi.dMul (DefF.const _) (DefF.app h1 h2)) (DefF.const _)) (DefF.const _)))
lemma dDec {b : γ → Ls M0} (hb : DefF M0 b) : DefF M0 (fun c => dec (b c)) := by
  refine DefF.of_pointwise (DefF.congr ?_ fun p => (dec_app (b p.1) p.2).symm)
  have h1 : DefF M0 (fun p : γ × Zi M0 => b p.1) := hb.comp DefF.fst
  exact DefF.ite' (Def.eq DefF.snd (DefF.const _)) (Zi.dSub (DefF.app h1 (DefF.const _)) (DefF.const _)) (DefF.app h1 DefF.snd)
lemma dShf {b : γ → Ls M0} (hb : DefF M0 b) : DefF M0 (fun c => shf (b c)) :=
  DefF.of_pointwise (DefF.congr (DefF.app (hb.comp DefF.fst) (Zi.dAdd DefF.snd (DefF.const _))) fun p => (shf_app (b p.1) p.2).symm)
lemma dCP {u : γ → Ls M0} {L : γ → Zi M0} (hu : DefF M0 u) (hL : DefF M0 L) : DefF M0 (fun c => CP (u c) (L c)) := by
  have hb := dBl hu hL
  have hl : DefF M0 (fun c => L c + 2) := Zi.dAdd hL (DefF.const _)
  exact DefF.ite' (Zi.dLe (DefF.const _) (DefF.app hb (DefF.const _))) (dX (dDec hb) hl) (dX (dShf hb) (Zi.dSub hl (DefF.const _)))

lemma dCore {u : γ → Ls M0} {L j : γ → Zi M0} (hu : DefF M0 u) (hL : DefF M0 L) (hj : DefF M0 j) : Def M0 (fun c => Core (u c) (L c) (j c)) := by
  unfold Core
  repeat' with_reducible first
    | exact DefF.const _
    | exact DefF.id
    | exact DefF.fst
    | exact DefF.snd
    | apply hu.comp
    | apply hL.comp
    | apply hj.comp
    | assumption
    | apply dOd
    | apply Zi.dLe
    | apply Def.eq
    | apply Def.and
    | apply Def.imp
    | apply Def.all
    | apply dI
    | apply dRo
    | apply dPw
    | apply DefF.app
    | apply Zi.dAdd
    | apply Zi.dSub
    | apply Zi.dMul

lemma dInv {u : γ → Ls M0} {L j : γ → Zi M0} (hu : DefF M0 u) (hL : DefF M0 L) (hj : DefF M0 j) : Def M0 (fun c => Inv (u c) (L c) (j c)) := by
  unfold Inv
  repeat' with_reducible first
    | exact DefF.const _
    | exact DefF.id
    | exact DefF.fst
    | exact DefF.snd
    | apply hu.comp
    | apply hL.comp
    | apply hj.comp
    | assumption
    | apply dCore
    | apply dOd
    | apply dEv
    | apply dOV
    | apply dEV
    | apply Zi.dLe
    | apply Def.eq
    | apply Def.and
    | apply Def.or
    | apply Def.imp
    | apply Def.all
    | apply dI
    | apply dRo
    | apply dPw
    | apply DefF.app
    | apply Zi.dAdd
    | apply Zi.dSub
    | apply Zi.dMul

lemma dEnd {u : γ → Ls M0} {L : γ → Zi M0} (hu : DefF M0 u) (hL : DefF M0 L) : Def M0 (fun c => End (u c) (L c)) :=
  (dCore hu hL (DefF.const _)).and ((Def.eq (DefF.app hu hL) (DefF.const _)).and ((Def.eq (DefF.app hu (DefF.const _))
    (dPw (Zi.dSub hL (DefF.const _)))).and (Def.eq (DefF.app hu (DefF.const _)) (Zi.dSub (dPw (Zi.dSub hL (DefF.const _))) (DefF.const _)))))

def P17 (c : HCf M0 5) : Prop :=
  (∃ u : Ls M0, ∃ L : Zi M0, ∃ j : Zi M0, c = CP u L ∧ Inv u L j) ∨ ∃ u : Ls M0, ∃ L : Zi M0, c = CP u L ∧ End u L

lemma def_P17 : Def M0 (P17 (M0 := M0)) := by
  refine Def.or (Def.ex (Def.ex (Def.ex ?_))) (Def.ex (Def.ex ?_))
  · exact (Def.eq DefF.fst.fst'.fst' (dCP DefF.fst.fst'.snd' DefF.fst.snd')).and (dInv DefF.fst.fst'.snd' DefF.fst.snd' DefF.snd)
  · exact (Def.eq DefF.fst.fst' (dCP DefF.fst.snd' DefF.snd)).and (dEnd DefF.fst.snd' DefF.snd)

lemma P17_step (c : HCf M0 5) (hc : P17 c) : ∃ c', Rch M0 (hst sk17Prog) 1 c c' ∧ P17 c' := by
  rcases hc with ⟨u, L, j, rfl, H⟩ | ⟨u, L, rfl, H⟩
  · refine ⟨_, inv_round H, ?_⟩
    rcases inv_next H with ⟨j', h⟩ | h
    · exact Or.inl ⟨_, _, j', rfl, h⟩
    · exact Or.inr ⟨_, _, rfl, h⟩
  · obtain ⟨h1, h2⟩ := end_next H
    exact ⟨_, h1, Or.inl ⟨_, _, _, rfl, h2⟩⟩

lemma CP_shape (u : Ls M0) (L : Zi M0) : ∃ l : Side M0, CP u L = (1, l, 0, bs M0) := by
  unfold CP Xh X; split_ifs <;> exact ⟨_, rfl⟩

variable (M0) in
noncomputable def z17 : Ls M0 := lam (fun _ => 0)
lemma z17_app (t : Zi M0) : z17 M0 t = 0 := defF_ls (DefF.const _) t

lemma z17_inv : Inv (z17 M0) 3 3 := by
  have p1 : pw (1 : Zi M0) = 2 := by rw [pw_two (m := (1 : Zi M0)) (n := 0) (by ring) le_rfl, pw_zero, mul_one]
  have p2 : pw (2 : Zi M0) = 4 := by rw [pw_two (m := (2 : Zi M0)) (n := 1) (by ring) (by linarith), p1]; norm_num
  have e2 : (3 : Zi M0) - 1 = 2 := by norm_num
  refine ⟨⟨le_rfl, ⟨1, by ring⟩, by rw [z17_app], by rw [z17_app], fun t t1 t2 => ?_, ?_, fun t t1 t2 => ?_, ?_⟩, ?_, by linarith, le_rfl,
    by rw [z17_app]; linarith, by rw [z17_app, e2, p2]; norm_num, Or.inl ⟨⟨1, by ring⟩, Or.inl (z17_app 0), fun z z1 z2 => by
      exfalso; rw [z17_app] at z1 z2; linarith⟩⟩
  · rw [z17_app]; linarith [pw_pos (3 - t) (by linarith)]
  · rw [z17_app, z17_app, ro_zero 1 le_rfl, I_ne (by norm_num)]
  · rw [z17_app, z17_app, z17_app, z17_app, ro_zero _ (by linarith), ro_zero t t1, I_ne (by intro h; linarith)]; ring
  · rw [z17_app, z17_app, ro_zero _ (by linarith), I_ne (by intro h; linarith), add_zero]
  · rw [z17_app, z17_app, top_nn (by linarith) le_rfl (by rw [e2, p2]; norm_num), I_eq, zero_add]

end C14I
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 C14W
open scoped Classical

namespace C14I

variable {M0 : ZFCModel}

/- Skelet 17, part 8: 239 steps from the blank tape, and the theorem. -/

lemma z17_CP : CP (z17 M0) 3 = (1, cons 0 (cons 1 (cons 0 (cons 1 (cons 0 (cons 1 (cons 0 (cons 1 (cons 1 (cons 0 (cons 1 (cons 0 (cons 1
    (cons 1 (cons 0 (cons 1 (cons 1 (cons 1 (bs M0)))))))))))))))))), 0, bs M0) := by
  have p1 : pw (1 : Zi M0) = 2 := by rw [pw_two (m := (1 : Zi M0)) (n := 0) (by ring) le_rfl, pw_zero, mul_one]
  have p2 : pw (2 : Zi M0) = 4 := by rw [pw_two (m := (2 : Zi M0)) (n := 1) (by ring) (by linarith), p1]; norm_num
  have b0 : bl (z17 M0) 3 0 = 0 := by rw [bl_0, z17_app, mul_zero]
  have b1 : bl (z17 M0) 3 (0 + 1) = 4 := by
    rw [zero_add, bl_mid _ le_rfl (by norm_num), z17_app, show (3 : Zi M0) - 1 = 2 by norm_num, p2]; ring
  have b2 : bl (z17 M0) 3 (0 + 1 + 1) = 2 := by
    rw [show (0 : Zi M0) + 1 + 1 = 2 by norm_num, bl_mid _ (by norm_num) (by norm_num), z17_app, show (3 : Zi M0) - 2 = 1 by norm_num, p1]; ring
  have b3 : bl (z17 M0) 3 (0 + 1 + 1 + 1) = 1 := by
    rw [show (0 : Zi M0) + 1 + 1 + 1 = 3 by norm_num, bl_top _ (by norm_num), z17_app]; ring
  have b4 : bl (z17 M0) 3 (0 + 1 + 1 + 1 + 1) = 0 := bl_out _ (by norm_num) (by norm_num)
  have b5 : bl (z17 M0) 3 (4 + 1) = 0 := bl_out _ (by norm_num) (by norm_num)
  unfold CP Xh
  rw [if_neg (by rw [b0]; norm_num), show (3 : Zi M0) + 2 - 1 = 4 by norm_num]
  unfold X
  rw [LL_step _ (by norm_num), LL_step _ (by norm_num), LL_step _ (by norm_num), LL_step _ (by norm_num), shf_app, shf_app, shf_app, shf_app,
    b1, b2, b3, b4, show (0 : Zi M0) + 1 + 1 + 1 + 1 = 4 by norm_num, LL_top, shf_app, b5, rp_zero, rp_zero,
    show (4 : Zi M0) = 0 + 1 + 1 + 1 + 1 by norm_num, show (2 : Zi M0) = 0 + 1 + 1 by norm_num,
    rp_succ (by norm_num), rp_succ (by norm_num), rp_succ (by norm_num), rp_succ le_rfl, rp_zero, rp_succ (by norm_num), rp_succ le_rfl, rp_zero]
  have o1 : rp (1 : Zi M0) (cons 1 (cons 1 (bs M0))) = cons 0 (cons 1 (cons 1 (cons 1 (bs M0)))) := by
    have := rp_succ (le_refl (0 : Zi M0)) (cons 1 (cons 1 (bs M0)))
    rwa [zero_add, rp_zero] at this
  rw [o1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma sk17_start : Rch M0 (hst sk17Prog) 0 (0, bs M0, 0, bs M0) (CP (z17 M0) 3) := by
  have hf := def_hst (M0 := M0) sk17Prog
  rw [z17_CP]
  iterate 239 (refine Rch.go hf ?_; simp only [k_A0, k_B0, k_B1, k_C0, k_C1, k_D0, k_D1, k_E0, k_E1, hd_cons, tl_cons, hd_bs, tl_bs, cons_bs])
  exact Rch.refl _

/-- Skelet 17, `1RB---_0LC1RE_0LD1LC_1RA1LB_0RB0RA`, has a non-halting invariant in every model of ZFC. -/
theorem sk17_invariant {M : MachineOf 5} (hm : Matches M sk17Prog) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := by
  refine h_progress hm P17 def_P17 ?_ ⟨_, sk17_start, Or.inl ⟨_, _, _, rfl, z17_inv⟩⟩ P17_step
  rintro c (⟨u, L, _, rfl, _⟩ | ⟨u, L, rfl, _⟩) <;>
  · obtain ⟨l, h⟩ := CP_shape u L
    rw [h]; dsimp only; decide

end C14I
end

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2 in
/-- A machine with an invariant in every model of ZFC provably does not halt. -/
lemma BeaverBound.provable_of_invariant {n : ℕ} [NeZero n] (P : MachineOf n)
    (h : ∀ M0 : ZFCModel, HasNonHaltingInvariant M0 P) : Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts P) := by
  apply Completeness14.zfc_complete _
  intro V mem hZFC
  exact (evalM_not Fin.elim0 Empty.elim (Constant14.halts P)).mpr (not_halts_of_invariant ⟨V, mem, hZFC⟩ P (h _))

namespace BeaverBound
open Turing Turing.BusyBeaver

lemma mem_of_get {n : ℕ} {k : Key n} {m : Move n} : ∀ {tb : Program n}, tb.get k = some m → (k, m) ∈ tb
  | [], h => by cases h
  | (a, m') :: rest, h => by
    by_cases e : k = a
    · rw [Program.get, if_pos e] at h
      cases h
      exact e ▸ List.mem_cons_self
    · rw [Program.get, if_neg e] at h
      exact List.mem_cons_of_mem _ (mem_of_get h)

/-- A machine that fits the base-21 code `c` extends the table `tb`, if every entry of `tb` is a digit of `c`. -/
lemma matches_code {c : ℕ} {P : MachineOf 5} {tb : Program 5}
    (ht : ∀ p ∈ tb, c / 21 ^ (2 * p.1.1.val + p.1.2.val) % 21 ≠ 0 ∧ p.2 =
      ⟨Fin.ofNat 5 ((c / 21 ^ (2 * p.1.1.val + p.1.2.val) % 21 - 1) / 4),
        Fin.ofNat 2 ((c / 21 ^ (2 * p.1.1.val + p.1.2.val) % 21 - 1) / 2),
        Nat.beq ((c / 21 ^ (2 * p.1.1.val + p.1.2.val) % 21 - 1) % 2) 0⟩)
    (h : ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
        P q a = some (some (Fin.ofNat 5 (x / 4)),
          Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))) : Matches P tb := by
  intro k m hm
  obtain ⟨h0, h1⟩ := ht _ (mem_of_get hm)
  have h1 : m = _ := h1
  have h2 := h k.1 k.2 (c / 21 ^ (2 * k.1.val + k.2.val) % 21 - 1) (Nat.succ_pred_eq_of_ne_zero h0).symm
  rw [h1]
  unfold ongoing
  rw [h2]
  dsimp only
  rcases Nat.mod_two_eq_zero_or_one (c / 21 ^ (2 * k.1.val + k.2.val) % 21 - 1) with e | e
  · rw [e]; rfl
  · rw [e]; rfl

end BeaverBound

theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H4_R1.H1 := by
  rintro P ⟨c, hc, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact BeaverBound.provable_of_invariant P fun M0 => C14I.fin1_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14I.fin2_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14I.fin3_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14I.fin4_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14I.fin5_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14I.sk17_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
