import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H4_R1
import Mathlib.Tactic

/-!
Seventeen five-state machines that never halt, proved in ZFC by weighted finite automata.
A certificate has one finite automaton for each half of the tape. Every transition has an integer weight, and for each
state, symbol and pair of automaton states an interval bounds the difference of the two weights. The check is a finite
computation; its soundness is proved in every model of ZFC, where only shifts of integers by constants are needed.
-/
-- Credit: @KevinBigham (completeness theorem and model invariants, from the proofs of Constant14.c14_ge_4)
-- Credit: @steveDOTdigital (machine tables, from proofs/BusyBeaver.BB_3.lean)
-- Credit: @aliuyar1234 (BB(4) in ZFC, Constant14.c14_ge_5.R1.H3)
-- Credit: Blanchard et al. (arXiv:2509.12337), BB(5) and weighted automata for these machines

/-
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

lemma evalM_top {V : Type} {mem : V → V → Prop} {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    evalM mem e ε (⊤ : Semiformula ℒₛₑₜ ξ n) ↔ True := Iff.rfl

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

structure Certificate (n : ℕ) where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

theorem allFin {n : ℕ} {p : Fin n → Bool} (h : (List.finRange n).all p = true)
    (a : Fin n) : p a = true := (List.all_eq_true.mp h) a (by simp)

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

def bigAnd {ξ : Type*} {m : ℕ} : List (Semiformula ℒₛₑₜ ξ m) → Semiformula ℒₛₑₜ ξ m
  | [] => ⊤
  | φ :: φs => φ ⋏ bigAnd φs

lemma evalM_bigAnd {V : Type} {mem : V → V → Prop} {ξ : Type*} {m : ℕ}
    (e : Fin m → V) (ε : ξ → V) (l : List (Semiformula ℒₛₑₜ ξ m)) :
    evalM mem e ε (bigAnd l) ↔ ∀ φ ∈ l, evalM mem e ε φ := by
  induction l with
  | nil => simp [bigAnd, evalM_top]
  | cons φ φs ih =>
    simp only [bigAnd, evalM_and, ih, List.mem_cons, forall_eq_or_imp]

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

lemma exists_constFunV (X Y c : M0.V) (hc : M0.mem c Y) :
    ∃ g : M0.V, ∀ p : M0.V, M0.mem p g ↔ ∃ u : M0.V, M0.mem u X ∧ p = kpairV M0 u c := by
  let ambient := prodV M0 X Y
  let φ : SetTheorySemiproposition 1 :=
    ∃¹ (Rew.subst ![#1, #0, &0] ▹ Rewriting.emb SetTheory.kpair.dfn)
  obtain ⟨g, hg⟩ := sepV M0 ambient φ (fun _ => c)
  refine ⟨g, fun p => ?_⟩
  rw [hg p]
  have hφ : evalM M0.mem ![p] (fun _ => c) φ ↔ ∃ u : M0.V, p = kpairV M0 u c := by
    dsimp only [φ]
    rw [evalM_exs]
    refine exists_congr fun u => ?_
    change evalM M0.mem (u :> p :> ![]) _ ((Rewriting.emb SetTheory.kpair.dfn) ⇜ ![#1, #0, &0]) ↔ _
    rw [evalM_subst, evalM_emb]
    refine (evalRaw_congr Eq M0.mem SetTheory.kpair.dfn ?_ rfl).trans (ev_kpair M0 p u c)
    funext i; fin_cases i <;> rfl
  rw [hφ]
  constructor
  · rintro ⟨hp, u, rfl⟩
    exact ⟨u, ((kpairV_mem_prodV M0).mp hp).1, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(kpairV_mem_prodV M0).mpr ⟨hu, hc⟩, u, rfl⟩

noncomputable def constFunV (X Y c : M0.V) (hc : M0.mem c Y) : M0.V :=
  (exists_constFunV M0 X Y c hc).choose

lemma mem_constFunV {X Y c p : M0.V} (hc : M0.mem c Y) :
    M0.mem p (constFunV M0 X Y c hc) ↔ ∃ u : M0.V, M0.mem u X ∧ p = kpairV M0 u c :=
  (exists_constFunV M0 X Y c hc).choose_spec p

lemma constFunV_mem_funs {X Y c : M0.V} (hc : M0.mem c Y) :
    M0.mem (constFunV M0 X Y c hc) (funsV M0 X Y) := by
  rw [mem_funsV]
  refine ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := (mem_constFunV M0 hc).mp hp
    exact (kpairV_mem_prodV M0).mpr ⟨hu, hc⟩
  · intro u hu
    refine ⟨c, (mem_constFunV M0 hc).mpr ⟨u, hu, rfl⟩, fun y hy => ?_⟩
    obtain ⟨_, _, heq⟩ := (mem_constFunV M0 hc).mp hy
    exact (kpairV_inj M0 heq).2

lemma constFunV_app {X Y c u : M0.V} (hc : M0.mem c Y) (hu : M0.mem u X) :
    zfcAppV M0 (constFunV M0 X Y c hc) u = c :=
  zfcAppV_of_mem_funs M0 (constFunV_mem_funs M0 hc) hu ((mem_constFunV M0 hc).mpr ⟨u, hu, rfl⟩)

lemma exists_updateFunV (X Y g pos val : M0.V) :
    ∃ g' : M0.V, ∀ p : M0.V, M0.mem p g' ↔
      M0.mem p (prodV M0 X Y) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) := by
  let ambient := prodV M0 X Y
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

noncomputable def updateFunV (X Y g pos val : M0.V) : M0.V :=
  (exists_updateFunV M0 X Y g pos val).choose

lemma mem_updateFunV {X Y p g pos val : M0.V} :
    M0.mem p (updateFunV M0 X Y g pos val) ↔
      M0.mem p (prodV M0 X Y) ∧
      (p = kpairV M0 pos val ∨ (M0.mem p g ∧ ∀ v : M0.V, p ≠ kpairV M0 pos v)) :=
  (exists_updateFunV M0 X Y g pos val).choose_spec p

lemma updateFunV_mem_funs {X Y g pos val : M0.V}
    (hg : M0.mem g (funsV M0 X Y)) (hpos : M0.mem pos X) (hval : M0.mem val Y) :
    M0.mem (updateFunV M0 X Y g pos val) (funsV M0 X Y) := by
  obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
  rw [mem_funsV]
  refine ⟨fun p hp => ((mem_updateFunV M0).mp hp).1, fun u hu => ?_⟩
  by_cases hup : u = pos
  · subst hup
    refine ⟨val, (mem_updateFunV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩, ?_⟩
    intro y hy
    rcases ((mem_updateFunV M0).mp hy).2 with heq | ⟨_, hne⟩
    · exact (kpairV_inj M0 heq).2
    · exact (hne y rfl).elim
  · obtain ⟨y0, hy0, hyeq⟩ := huniq u hu
    refine ⟨y0, ?_, ?_⟩
    · exact (mem_updateFunV M0).mpr
        ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩
    · intro y hy
      rcases ((mem_updateFunV M0).mp hy).2 with heq | ⟨hyg, _⟩
      · exact (hup (kpairV_inj M0 heq).1).elim
      · exact hyeq y hyg

lemma updateFunV_app {X Y g pos val u : M0.V}
    (hg : M0.mem g (funsV M0 X Y)) (hpos : M0.mem pos X) (hval : M0.mem val Y)
    (hu : M0.mem u X) :
    zfcAppV M0 (updateFunV M0 X Y g pos val) u = if u = pos then val else zfcAppV M0 g u := by
  have hf := updateFunV_mem_funs M0 hg hpos hval
  by_cases hup : u = pos
  · subst hup
    rw [if_pos rfl]
    exact zfcAppV_of_mem_funs M0 hf hpos
      ((mem_updateFunV M0).mpr ⟨(kpairV_mem_prodV M0).mpr ⟨hpos, hval⟩, Or.inl rfl⟩)
  · rw [if_neg hup]
    obtain ⟨hsub, huniq⟩ := (mem_funsV M0).mp hg
    obtain ⟨y0, hy0, _⟩ := huniq u hu
    have happ_g : zfcAppV M0 g u = y0 := zfcAppV_of_mem_funs M0 hg hu hy0
    rw [happ_g]
    exact zfcAppV_of_mem_funs M0 hf hu
      ((mem_updateFunV M0).mpr ⟨hsub _ hy0, Or.inr ⟨hy0, fun v heq => hup (kpairV_inj M0 heq).1⟩⟩)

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

lemma Dfn.fall {m : ℕ} {ι : Type} [Fintype ι] {P : ι → (Fin m → M0.V) → Prop}
    (h : ∀ i, Dfn M0 (P i)) : Dfn M0 (fun e => ∀ i, P i e) := by
  choose φ hφ using h
  refine ⟨bigAnd (Finset.univ.toList.map φ), fun e => ?_⟩
  refine (evalM_bigAnd e Empty.elim _).trans ?_
  constructor
  · intro h i
    exact (hφ i e).mp (h _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩))
  · intro h ψ hψ
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
    exact (hφ i e).mpr (h i)

lemma Dfn.fex {m : ℕ} {ι : Type} [Fintype ι] {P : ι → (Fin m → M0.V) → Prop}
    (h : ∀ i, Dfn M0 (P i)) : Dfn M0 (fun e => ∃ i, P i e) :=
  (Dfn.fall fun i => (h i).not).not.congr fun _ => by push Not; rfl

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

lemma Dfn.funsBase : Dfn M0 (fun e : Fin 3 → M0.V => e 0 = funsV M0 (e 1) (e 2)) :=
  Dfn.sub (k := 3) (P := fun e => e 0 = funsV M0 (e 2) (e 1))
    ⟨SetTheory.function.dfn, fun e => by rw [vec3 e]; exact ev_function M0 _ _ _⟩ ![0, 2, 1]

lemma DFun.var {m : ℕ} (i : Fin m) : DFun M0 (fun e : Fin m → M0.V => e i) :=
  Dfn.eqBase.sub ![0, i.succ]

lemma DFun.cst {m : ℕ} {Ψ : SetTheorySemisentence 1} {c : M0.V} (h : DefinesConst M0 Ψ c) :
    DFun M0 (fun _ : Fin m → M0.V => c) :=
  Dfn.sub (k := 1) (P := fun e => e 0 = c)
    ⟨Ψ, fun e => by
      have he : e = ![e 0] := by funext i; fin_cases i; rfl
      rw [he]; exact h _⟩ fun _ => 0

lemma DFun.num {m : ℕ} (k : ℕ) : DFun M0 (fun _ : Fin m → M0.V => vnNatV M0 k) := DFun.cst (dc_numeral M0 k)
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
lemma DFun.funs {m : ℕ} {f g : (Fin m → M0.V) → M0.V} (hf : DFun M0 f) (hg : DFun M0 g) :
    DFun M0 (fun e => funsV M0 (f e) (g e)) := DFun.comp2 (F := funsV M0) Dfn.funsBase hf hg

lemma sep_dfn (X : M0.V) {P : M0.V → Prop} (h : Dfn M0 (fun e : Fin 1 → M0.V => P (e 0))) :
    ∃ A : M0.V, ∀ z, M0.mem z A ↔ M0.mem z X ∧ P z := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨A, hA⟩ := sepV M0 X (Rewriting.emb φ) (fun _ => X)
  exact ⟨A, fun z => (hA z).trans (and_congr Iff.rfl ((evalM_emb _ _ _).trans (hφ ![z])))⟩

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

lemma Dfn.btw {m : ℕ} (I : Option ℤ × Option ℤ) {f g : (Fin m → M0.V) → M0.V}
    (hf : DFun M0 f) (hg : DFun M0 g) : Dfn M0 (fun e => Btw M0 I (f e) (g e)) := by
  have key : Dfn M0 (fun e : Fin 2 → M0.V => Btw M0 I (e 0) (e 1)) := by
    obtain ⟨i1, i2⟩ := I
    refine Dfn.and ?_ ?_
    · cases i1 with
      | none => exact (Dfn.const True).congr fun e => by simp
      | some c =>
        refine (Dfn.ex (P := fun W (e : Fin 2 → M0.V) => Sh M0 c W (e 1) ∧ (W = e 0 ∨ intLtV M0 W (e 0)))
          (Dfn.and (Dfn.sh c (DFun.var 0) (DFun.var 2))
            (Dfn.or (Dfn.eq (DFun.var 0) (DFun.var 1)) (Dfn.lt (DFun.var 0) (DFun.var 1))))).congr fun e => ?_
        simp [intLeV]
    · cases i2 with
      | none => exact (Dfn.const True).congr fun e => by simp
      | some c =>
        refine (Dfn.ex (P := fun W (e : Fin 2 → M0.V) => Sh M0 c W (e 1) ∧ (e 0 = W ∨ intLtV M0 (e 0) W))
          (Dfn.and (Dfn.sh c (DFun.var 0) (DFun.var 2))
            (Dfn.or (Dfn.eq (DFun.var 1) (DFun.var 0)) (Dfn.lt (DFun.var 1) (DFun.var 0))))).congr fun e => ?_
        simp [intLeV]
  exact Dfn.comp2 (R := fun x y => Btw M0 I x y) key hf hg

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

def incl (I : Ival) (d : ℤ) : Option Ival → Bool
  | none => false
  | some J => loLe J.1 (I.1.map (· + d)) && hiLe (I.2.map (· + d)) J.2

def WCert.stepOk (C : WCert n) (tb : Program n) (q : Fin n) (a : Fin 2) (l : Fin C.L.size)
    (r : Fin C.R.size) (I : Ival) : Bool :=
  match tb.get (q, a) with
  | none => false
  | some m =>
    if m.left then
      (List.finRange 2).all fun a' => (List.finRange C.L.size).all fun l' =>
        !decide (C.L.next a' l' = l) ||
          incl I (-C.L.w a' l' - C.R.w m.write r) (C.at m.state a' l' (C.R.next m.write r))
    else
      (List.finRange 2).all fun a' => (List.finRange C.R.size).all fun r' =>
        !decide (C.R.next a' r' = r) ||
          incl I (C.L.w m.write l + C.R.w a' r') (C.at m.state a' (C.L.next m.write l) r')

def WCert.check [NeZero n] (C : WCert n) (tb : Program n) : Bool :=
  decide (C.L.next 0 0 = 0) && decide (C.R.next 0 0 = 0) &&
  decide (C.L.w 0 0 = 0) && decide (C.R.w 0 0 = 0) &&
  incl (some 0, some 0) 0 (C.at 0 0 0 0) &&
  (List.finRange n).all fun q => (List.finRange 2).all fun a =>
    (List.finRange C.L.size).all fun l => (List.finRange C.R.size).all fun r =>
      match C.at q a l r with
      | none => true
      | some I => C.stepOk tb q a l r I

end C14W
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2
open scoped Classical

namespace C14W

section Bounds

variable {M0 : ZFCModel}

def osub : Option ℤ → Option ℤ → Option ℤ
  | some a, some b => some (a - b)
  | _, _ => none

def omax : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (if a ≤ b then b else a)

def omin : Option ℤ → Option ℤ → Option ℤ
  | none, b => b
  | a, none => a
  | some a, some b => some (if a ≤ b then a else b)

def oempty : Ival → Bool
  | (some a, some b) => decide (b < a)
  | _ => false

/-- bounds on `X` and on `Y` give bounds on the difference -/
lemma Btw.diff {A B : Ival} {X Y Z : M0.V} (hX : Btw M0 A X Z) (hY : Btw M0 B Y Z)
    (mX : M0.mem X (intSetV M0)) (mY : M0.mem Y (intSetV M0)) :
    Btw M0 (osub A.1 B.2, osub A.2 B.1) X Y := by
  obtain ⟨a1, a2⟩ := A; obtain ⟨b1, b2⟩ := B
  constructor
  · intro c hc
    cases a1 with
    | none => simp [osub] at hc
    | some a =>
    cases b2 with
    | none => simp [osub] at hc
    | some b =>
      obtain rfl : a - b = c := by simpa [osub] using hc
      obtain ⟨W1, s1, l1⟩ := hX.1 a rfl
      obtain ⟨W2, s2, l2⟩ := hY.2 b rfl
      obtain ⟨W, hW⟩ := Sh.exists (a - b) mY
      have h2 : Sh M0 (a - b) W1 W2 := by
        have := s2.symm.trans s1; rwa [show -b + a = a - b by ring] at this
      exact ⟨W, hW, le_trans' hW.memL h2.memL mX (le_shift _ l2 hW h2) l1⟩
  · intro c hc
    cases a2 with
    | none => simp [osub] at hc
    | some a =>
    cases b1 with
    | none => simp [osub] at hc
    | some b =>
      obtain rfl : a - b = c := by simpa [osub] using hc
      obtain ⟨W1, s1, l1⟩ := hX.2 a rfl
      obtain ⟨W2, s2, l2⟩ := hY.1 b rfl
      obtain ⟨W, hW⟩ := Sh.exists (a - b) mY
      have h2 : Sh M0 (a - b) W1 W2 := by
        have := s2.symm.trans s1; rwa [show -b + a = a - b by ring] at this
      exact ⟨W, hW, le_trans' mX h2.memL hW.memL l1 (le_shift _ l2 h2 hW)⟩

lemma Btw.meet {A B : Ival} {X Y : M0.V} (h : Btw M0 A X Y) (g : Btw M0 B X Y) :
    Btw M0 (omax A.1 B.1, omin A.2 B.2) X Y := by
  obtain ⟨a1, a2⟩ := A; obtain ⟨b1, b2⟩ := B
  constructor
  · intro c hc
    cases a1 with
    | none => exact g.1 c (by simpa [omax] using hc)
    | some a =>
      cases b1 with
      | none => exact h.1 c (by simpa [omax] using hc)
      | some b =>
        simp only [omax, Option.some.injEq] at hc
        split at hc
        · subst hc; exact g.1 _ rfl
        · subst hc; exact h.1 _ rfl
  · intro c hc
    cases a2 with
    | none => exact g.2 c (by simpa [omin] using hc)
    | some a =>
      cases b2 with
      | none => exact h.2 c (by simpa [omin] using hc)
      | some b =>
        simp only [omin, Option.some.injEq] at hc
        split at hc
        · subst hc; exact h.2 _ rfl
        · subst hc; exact g.2 _ rfl

lemma Btw.not_empty {A : Ival} {X Y : M0.V} (h : Btw M0 A X Y) (mX : M0.mem X (intSetV M0)) :
    oempty A = false := by
  obtain ⟨a1, a2⟩ := A
  cases a1 with
  | none => rfl
  | some a =>
  cases a2 with
  | none => rfl
  | some b =>
    by_contra hne
    have hlt : b < a := by simpa [oempty] using hne
    obtain ⟨W1, s1, l1⟩ := h.1 a rfl
    obtain ⟨W2, s2, l2⟩ := h.2 b rfl
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b - 1 by omega)
    obtain ⟨W3, s3⟩ := Sh.exists 1 s2.memL
    have h3 : Sh M0 (k : ℤ) W1 W3 := by
      have := s3.symm.trans (s2.symm.trans s1)
      rwa [show -1 + (-b + a) = (k : ℤ) by rw [← hk]; ring] at this
    have h4 : intLtV M0 W2 W3 := by rw [(sh_one s3.memR).mp s3]; exact intLtV_self_intSuccV M0 s3.memR
    have h5 := le_trans' s3.memL s1.memL s2.memL (le_of_nat k h3) (le_trans' s1.memL mX s2.memL l1 l2)
    rcases h5 with e | e
    · subst e; exact intLtV_irrefl M0 _ h4
    · exact intLtV_asymm M0 h4 e

end Bounds

/- Certificates with bounds: every automaton state also carries an interval for the weight itself. -/

structure BAut extends WAut where
  bd : ℕ → Ival

def BAut.ok (D : BAut) : Bool :=
  decide (D.next 0 0 = 0) && decide (D.w 0 0 = 0) && incl (some 0, some 0) 0 (some (D.bd 0)) &&
  (List.finRange 2).all fun a => (List.finRange D.size).all fun l =>
    incl (D.bd l.val) (D.w a l) (some (D.bd (D.next a l).val))

structure BCert (n : ℕ) where
  L : BAut
  R : BAut
  acc : ℕ → ℕ → ℕ → ℕ → Option Ival

def BCert.at (C : BCert n) (q : Fin n) (a : Fin 2) (l : Fin C.L.size) (r : Fin C.R.size) : Option Ival :=
  C.acc q.val a.val l.val r.val

/-- the shifted interval, cut down by the bounds `A` and `B` of the new states, fits into `o` or is empty -/
def fits (I : Ival) (d : ℤ) (A B : Ival) (o : Option Ival) : Bool :=
  let J : Ival := (omax (I.1.map (· + d)) (osub A.1 B.2), omin (I.2.map (· + d)) (osub A.2 B.1))
  oempty J || incl J 0 o

def BCert.stepOk (C : BCert n) (tb : Program n) (q : Fin n) (a : Fin 2) (l : Fin C.L.size)
    (r : Fin C.R.size) (I : Ival) : Bool :=
  match tb.get (q, a) with
  | none => false
  | some m =>
    if m.left then
      (List.finRange 2).all fun a' => (List.finRange C.L.size).all fun l' =>
        !decide (C.L.next a' l' = l) ||
          fits I (-C.L.w a' l' - C.R.w m.write r) (C.L.bd l'.val) (C.R.bd (C.R.next m.write r).val)
            (C.at m.state a' l' (C.R.next m.write r))
    else
      (List.finRange 2).all fun a' => (List.finRange C.R.size).all fun r' =>
        !decide (C.R.next a' r' = r) ||
          fits I (C.L.w m.write l + C.R.w a' r') (C.L.bd (C.L.next m.write l).val) (C.R.bd r'.val)
            (C.at m.state a' (C.L.next m.write l) r')

def BCert.check [NeZero n] (C : BCert n) (tb : Program n) : Bool :=
  C.L.ok && C.R.ok && incl (some 0, some 0) 0 (C.at 0 0 0 0) &&
  (List.finRange n).all fun q => (List.finRange 2).all fun a =>
    (List.finRange C.L.size).all fun l => (List.finRange C.R.size).all fun r =>
      match C.at q a l r with
      | none => true
      | some I => C.stepOk tb q a l r I

end C14W
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2
open scoped Classical

namespace C14W

section Main

variable (M0 : ZFCModel)

/-- the left automaton `D` runs over the cells left of `pos` -/
def RunL (D : BAut) (g L X pos : M0.V) : Prop :=
  ∀ u u' : M0.V, Sh M0 1 u' u → intLtV M0 u pos → ∀ (a : Fin 2) (l : Fin D.size),
    zfcAppV M0 g u = vnNatV M0 a.val → zfcAppV M0 L u = vnNatV M0 l.val →
      zfcAppV M0 L u' = vnNatV M0 (D.next a l).val ∧ Sh M0 (D.w a l) (zfcAppV M0 X u') (zfcAppV M0 X u)

/-- the right automaton `D` runs over the cells right of `pos` -/
def RunR (D : BAut) (g R Y pos : M0.V) : Prop :=
  ∀ u u' : M0.V, Sh M0 1 u' u → intLtV M0 pos u → ∀ (a : Fin 2) (r : Fin D.size),
    zfcAppV M0 g u = vnNatV M0 a.val → zfcAppV M0 R u' = vnNatV M0 r.val →
      zfcAppV M0 R u = vnNatV M0 (D.next a r).val ∧ Sh M0 (D.w a r) (zfcAppV M0 Y u) (zfcAppV M0 Y u')

/-- every weight in the left run respects the bound of its state -/
def BdL (D : BAut) (L X pos : M0.V) : Prop :=
  ∀ u : M0.V, M0.mem u (intSetV M0) → (u = pos ∨ intLtV M0 u pos) → ∀ l : Fin D.size,
    zfcAppV M0 L u = vnNatV M0 l.val → Btw M0 (D.bd l.val) (zfcAppV M0 X u) (encodeIntV M0 0)

def BdR (D : BAut) (R Y pos : M0.V) : Prop :=
  ∀ u : M0.V, M0.mem u (intSetV M0) → intLtV M0 pos u → ∀ r : Fin D.size,
    zfcAppV M0 R u = vnNatV M0 r.val → Btw M0 (D.bd r.val) (zfcAppV M0 Y u) (encodeIntV M0 0)

def BtwO (o : Option Ival) (X Y : M0.V) : Prop := match o with
  | none => False
  | some I => Btw M0 I X Y

def Good {n : ℕ} (C : BCert n) (z : M0.V) : Prop :=
  ∃ (q : Fin n) (a : Fin 2) (l : Fin C.L.size) (r : Fin C.R.size) (pos pos1 g L X R Y : M0.V),
    M0.mem g (funsV M0 (intSetV M0) (vnNatV M0 2)) ∧
    M0.mem L (funsV M0 (intSetV M0) (vnNatV M0 C.L.size)) ∧ M0.mem X (funsV M0 (intSetV M0) (intSetV M0)) ∧
    M0.mem R (funsV M0 (intSetV M0) (vnNatV M0 C.R.size)) ∧ M0.mem Y (funsV M0 (intSetV M0) (intSetV M0)) ∧
    Sh M0 1 pos1 pos ∧ z = kpairV M0 (vnNatV M0 q.val) (kpairV M0 pos g) ∧
    zfcAppV M0 g pos = vnNatV M0 a.val ∧ zfcAppV M0 L pos = vnNatV M0 l.val ∧
    zfcAppV M0 R pos1 = vnNatV M0 r.val ∧
    BtwO M0 (C.at q a l r) (zfcAppV M0 X pos) (zfcAppV M0 Y pos1) ∧
    RunL M0 C.L g L X pos ∧ RunR M0 C.R g R Y pos ∧ BdL M0 C.L L X pos ∧ BdR M0 C.R R Y pos

variable {M0}

lemma Dfn.runL {m : ℕ} (D : BAut) {g L X p : (Fin m → M0.V) → M0.V} (hg : DFun M0 g) (hL : DFun M0 L)
    (hX : DFun M0 X) (hp : DFun M0 p) : Dfn M0 (fun e => RunL M0 D (g e) (L e) (X e) (p e)) := by
  refine Dfn.all (P := fun u e => ∀ u', _) (Dfn.all (P := fun u' (e : Fin (m + 1) → M0.V) => _) ?_)
  refine Dfn.imp (Dfn.sh 1 (DFun.var 0) (DFun.var 1)) (Dfn.imp (Dfn.lt (DFun.var 1) hp.wk.wk) ?_)
  refine Dfn.fall fun a => Dfn.fall fun l => ?_
  refine Dfn.imp (Dfn.eq (DFun.app hg.wk.wk (DFun.var 1)) (DFun.num _))
    (Dfn.imp (Dfn.eq (DFun.app hL.wk.wk (DFun.var 1)) (DFun.num _)) ?_)
  exact Dfn.and (Dfn.eq (DFun.app hL.wk.wk (DFun.var 0)) (DFun.num _))
    (Dfn.sh _ (DFun.app hX.wk.wk (DFun.var 0)) (DFun.app hX.wk.wk (DFun.var 1)))

lemma Dfn.runR {m : ℕ} (D : BAut) {g R Y p : (Fin m → M0.V) → M0.V} (hg : DFun M0 g) (hR : DFun M0 R)
    (hY : DFun M0 Y) (hp : DFun M0 p) : Dfn M0 (fun e => RunR M0 D (g e) (R e) (Y e) (p e)) := by
  refine Dfn.all (P := fun u e => ∀ u', _) (Dfn.all (P := fun u' (e : Fin (m + 1) → M0.V) => _) ?_)
  refine Dfn.imp (Dfn.sh 1 (DFun.var 0) (DFun.var 1)) (Dfn.imp (Dfn.lt hp.wk.wk (DFun.var 1)) ?_)
  refine Dfn.fall fun a => Dfn.fall fun r => ?_
  refine Dfn.imp (Dfn.eq (DFun.app hg.wk.wk (DFun.var 1)) (DFun.num _))
    (Dfn.imp (Dfn.eq (DFun.app hR.wk.wk (DFun.var 0)) (DFun.num _)) ?_)
  exact Dfn.and (Dfn.eq (DFun.app hR.wk.wk (DFun.var 1)) (DFun.num _))
    (Dfn.sh _ (DFun.app hY.wk.wk (DFun.var 1)) (DFun.app hY.wk.wk (DFun.var 0)))

lemma Dfn.bdL {m : ℕ} (D : BAut) {L X p : (Fin m → M0.V) → M0.V} (hL : DFun M0 L)
    (hX : DFun M0 X) (hp : DFun M0 p) : Dfn M0 (fun e => BdL M0 D (L e) (X e) (p e)) := by
  refine Dfn.all (P := fun u e => _) ?_
  refine Dfn.imp (Dfn.mem (DFun.var 0) DFun.int)
    (Dfn.imp (Dfn.or (Dfn.eq (DFun.var 0) hp.wk) (Dfn.lt (DFun.var 0) hp.wk)) (Dfn.fall fun l => ?_))
  exact Dfn.imp (Dfn.eq (DFun.app hL.wk (DFun.var 0)) (DFun.num _))
    (Dfn.btw _ (DFun.app hX.wk (DFun.var 0)) (DFun.cst (dc_integerZero M0)))

lemma Dfn.bdR {m : ℕ} (D : BAut) {R Y p : (Fin m → M0.V) → M0.V} (hR : DFun M0 R)
    (hY : DFun M0 Y) (hp : DFun M0 p) : Dfn M0 (fun e => BdR M0 D (R e) (Y e) (p e)) := by
  refine Dfn.all (P := fun u e => _) ?_
  refine Dfn.imp (Dfn.mem (DFun.var 0) DFun.int)
    (Dfn.imp (Dfn.lt hp.wk (DFun.var 0)) (Dfn.fall fun l => ?_))
  exact Dfn.imp (Dfn.eq (DFun.app hR.wk (DFun.var 0)) (DFun.num _))
    (Dfn.btw _ (DFun.app hY.wk (DFun.var 0)) (DFun.cst (dc_integerZero M0)))

lemma Dfn.btwO {m : ℕ} (o : Option Ival) {f g : (Fin m → M0.V) → M0.V}
    (hf : DFun M0 f) (hg : DFun M0 g) : Dfn M0 (fun e => BtwO M0 o (f e) (g e)) := by
  cases o with
  | none => exact Dfn.const False
  | some I => exact Dfn.btw I hf hg

lemma Dfn.good {n : ℕ} (C : BCert n) : Dfn M0 (fun e : Fin 1 → M0.V => Good M0 C (e 0)) := by
  unfold Good
  refine Dfn.fex fun q => Dfn.fex fun a => Dfn.fex fun l => Dfn.fex fun r => ?_
  refine Dfn.ex (P := fun pos e => ∃ pos1 g L X R Y, _) ?_
  refine Dfn.ex (P := fun pos1 (e : Fin 2 → M0.V) => ∃ g L X R Y, _) ?_
  refine Dfn.ex (P := fun g (e : Fin 3 → M0.V) => ∃ L X R Y, _) ?_
  refine Dfn.ex (P := fun L (e : Fin 4 → M0.V) => ∃ X R Y, _) ?_
  refine Dfn.ex (P := fun X (e : Fin 5 → M0.V) => ∃ R Y, _) ?_
  refine Dfn.ex (P := fun R (e : Fin 6 → M0.V) => ∃ Y, _) ?_
  refine Dfn.ex (P := fun Y (e : Fin 7 → M0.V) => _) ?_
  -- variables now: 0 Y, 1 R, 2 X, 3 L, 4 g, 5 pos1, 6 pos, 7 z
  refine Dfn.and (Dfn.mem (DFun.var 4) (DFun.funs DFun.int (DFun.num 2))) ?_
  refine Dfn.and (Dfn.mem (DFun.var 3) (DFun.funs DFun.int (DFun.num _))) ?_
  refine Dfn.and (Dfn.mem (DFun.var 2) (DFun.funs DFun.int DFun.int)) ?_
  refine Dfn.and (Dfn.mem (DFun.var 1) (DFun.funs DFun.int (DFun.num _))) ?_
  refine Dfn.and (Dfn.mem (DFun.var 0) (DFun.funs DFun.int DFun.int)) ?_
  refine Dfn.and (Dfn.sh 1 (DFun.var 5) (DFun.var 6)) ?_
  refine Dfn.and (Dfn.eq (DFun.var 7) (DFun.kpair (DFun.num _) (DFun.kpair (DFun.var 6) (DFun.var 4)))) ?_
  refine Dfn.and (Dfn.eq (DFun.app (DFun.var 4) (DFun.var 6)) (DFun.num _)) ?_
  refine Dfn.and (Dfn.eq (DFun.app (DFun.var 3) (DFun.var 6)) (DFun.num _)) ?_
  refine Dfn.and (Dfn.eq (DFun.app (DFun.var 1) (DFun.var 5)) (DFun.num _)) ?_
  refine Dfn.and (Dfn.btwO _ (DFun.app (DFun.var 2) (DFun.var 6)) (DFun.app (DFun.var 0) (DFun.var 5))) ?_
  exact Dfn.and (Dfn.runL _ (DFun.var 4) (DFun.var 3) (DFun.var 2) (DFun.var 6))
    (Dfn.and (Dfn.runR _ (DFun.var 4) (DFun.var 1) (DFun.var 0) (DFun.var 6))
      (Dfn.and (Dfn.bdL _ (DFun.var 3) (DFun.var 2) (DFun.var 6))
        (Dfn.bdR _ (DFun.var 1) (DFun.var 0) (DFun.var 6))))

lemma app_fin {k : ℕ} {f u : M0.V} (hf : M0.mem f (funsV M0 (intSetV M0) (vnNatV M0 k)))
    (hu : M0.mem u (intSetV M0)) : ∃ i : Fin k, zfcAppV M0 f u = vnNatV M0 i.val := by
  obtain ⟨c, hc, h⟩ := (mem_vnNatV_iff M0).mp (zfcAppV_mem_codomain M0 hf hu)
  exact ⟨⟨c, hc⟩, h⟩

lemma num_inj {k : ℕ} {i j : Fin k} (h : vnNatV M0 i.val = vnNatV M0 j.val) : i = j :=
  Fin.ext (vnNatV_inj M0 h)

lemma incl_sound {I : Ival} {d : ℤ} {o : Option Ival} {X Y X' Y' : M0.V} {α β : ℤ}
    (h : incl I d o = true) (hb : Btw M0 I X Y) (hX : Sh M0 α X' X) (hY : Sh M0 β Y' Y) (hd : d = α - β) :
    BtwO M0 o X' Y' := by
  cases o with
  | none => simp [incl] at h
  | some J =>
    subst hd
    simp only [incl, Bool.and_eq_true_iff] at h
    exact (hb.shift hX hY).weaken hY.memL h.1 h.2 hX.memL

lemma fits_sound {I A B : Ival} {d : ℤ} {o : Option Ival} {X Y X' Y' : M0.V} {α β : ℤ}
    (h : fits I d A B o = true) (hb : Btw M0 I X Y) (hX : Sh M0 α X' X) (hY : Sh M0 β Y' Y) (hd : d = α - β)
    (hA : Btw M0 A X' (encodeIntV M0 0)) (hB : Btw M0 B Y' (encodeIntV M0 0)) : BtwO M0 o X' Y' := by
  subst hd
  have h1 := (hb.shift hX hY).meet (hA.diff hB hX.memL hY.memL)
  simp only [fits, Bool.or_eq_true_iff] at h
  rcases h with h | h
  · have := h1.not_empty hX.memL
    exact absurd (h.symm.trans this) (by decide)
  · exact incl_sound h h1 (Sh.zero hX.memL) (Sh.zero hY.memL) (by simp)

lemma bd_step {D : BAut} (hD : D.ok = true) (a : Fin 2) (l : Fin D.size) {X X' : M0.V}
    (h : Btw M0 (D.bd l.val) X (encodeIntV M0 0)) (hX : Sh M0 (D.w a l) X' X) :
    Btw M0 (D.bd (D.next a l).val) X' (encodeIntV M0 0) := by
  simp only [BAut.ok, Bool.and_eq_true_iff] at hD
  have h1 := allFin (allFin hD.2 a) l
  exact incl_sound h1 h hX (Sh.zero (encodeIntV_mem M0 0)) (by simp)

lemma bd_zero {D : BAut} (hD : D.ok = true) :
    Btw M0 (D.bd 0) (encodeIntV M0 0) (encodeIntV M0 0) := by
  simp only [BAut.ok, Bool.and_eq_true_iff] at hD
  have h0 := encodeIntV_mem M0 0
  refine incl_sound (I := (some 0, some 0)) hD.1.2 ?_ (Sh.zero h0) (Sh.zero h0) (by simp)
  constructor <;>
  · rintro c hc
    obtain rfl : 0 = c := by simpa using hc
    exact ⟨_, Sh.zero h0, Or.inl rfl⟩

lemma le_of_lt_succ {u p p1 : M0.V} (hp : Sh M0 1 p1 p) (hu : M0.mem u (intSetV M0))
    (h : intLtV M0 u p1) : intLeV M0 u p := by
  rcases intLtV_trichotomy M0 hu hp.memR with g | g | g
  · exact Or.inr g
  · exact Or.inl g
  · have h1 := (intLtV_iff_intLeV_intSuccV M0 hp.memR hu).mp g
    rw [← (sh_one hp.memR).mp hp] at h1
    rcases h1 with e | e
    · subst e; exact absurd h (intLtV_irrefl M0 _)
    · exact (intLtV_asymm M0 h e).elim

lemma lt_of_sh_one {p p1 : M0.V} (hp : Sh M0 1 p1 p) : intLtV M0 p p1 := by
  rw [(sh_one hp.memR).mp hp]; exact intLtV_self_intSuccV M0 hp.memR

lemma ne_of_lt' {u v : M0.V} (h : intLtV M0 u v) : u ≠ v := fun e => intLtV_irrefl M0 v (e ▸ h)

lemma good_init {n : ℕ} [NeZero n] (M : MachineOf n) {tb : Program n} (C : BCert n) (hc : C.check tb = true) :
    Good M0 C (simCfgV M0 M 0) := by
  simp only [BCert.check, Bool.and_eq_true_iff] at hc
  obtain ⟨⟨⟨okL, okR⟩, hacc⟩, -⟩ := hc
  have okL' := okL
  have okR' := okR
  simp only [BAut.ok, Bool.and_eq_true_iff, decide_eq_true_eq] at okL' okR'
  obtain ⟨⟨⟨hL0, hwL⟩, -⟩, -⟩ := okL'
  obtain ⟨⟨⟨hR0, hwR⟩, -⟩, -⟩ := okR'
  have h0 := encodeIntV_mem M0 0
  obtain ⟨p1, hp1⟩ := Sh.exists 1 h0
  have kL := vnNatV_lt_mem M0 (Nat.succ_pos C.L.extra)
  have kR := vnNatV_lt_mem M0 (Nat.succ_pos C.R.extra)
  refine ⟨0, 0, 0, 0, encodeIntV M0 0, p1, emptyTapeV M0,
    constFunV M0 (intSetV M0) (vnNatV M0 C.L.size) (vnNatV M0 0) kL,
    constFunV M0 (intSetV M0) (intSetV M0) (encodeIntV M0 0) h0,
    constFunV M0 (intSetV M0) (vnNatV M0 C.R.size) (vnNatV M0 0) kR,
    constFunV M0 (intSetV M0) (intSetV M0) (encodeIntV M0 0) h0,
    emptyTapeV_mem_funs M0, constFunV_mem_funs M0 _, constFunV_mem_funs M0 _, constFunV_mem_funs M0 _,
    constFunV_mem_funs M0 _, hp1, rfl, emptyTapeV_app M0 h0, constFunV_app M0 _ h0,
    constFunV_app M0 _ hp1.memL, ?_, ?_, ?_, ?_, ?_⟩
  · rw [constFunV_app M0 _ h0, constFunV_app M0 _ hp1.memL]
    refine incl_sound (I := (some 0, some 0)) (α := 0) (β := 0) hacc ?_ (Sh.zero h0) (Sh.zero h0) (by simp)
    constructor <;>
    · rintro c hc
      obtain rfl : 0 = c := by simpa using hc
      exact ⟨_, Sh.zero h0, Or.inl rfl⟩
  · intro u u' hu _ a l hg hl
    rw [emptyTapeV_app M0 hu.memR] at hg
    rw [constFunV_app M0 _ hu.memR] at hl
    obtain rfl : 0 = a := num_inj hg
    obtain rfl : 0 = l := num_inj hl
    rw [constFunV_app M0 _ hu.memL, constFunV_app M0 _ hu.memL, constFunV_app M0 _ hu.memR, hL0, hwL]
    exact ⟨rfl, Sh.zero h0⟩
  · intro u u' hu _ a l hg hl
    rw [emptyTapeV_app M0 hu.memR] at hg
    rw [constFunV_app M0 _ hu.memL] at hl
    obtain rfl : 0 = a := num_inj hg
    obtain rfl : 0 = l := num_inj hl
    rw [constFunV_app M0 _ hu.memR, constFunV_app M0 _ hu.memL, constFunV_app M0 _ hu.memR, hR0, hwR]
    exact ⟨rfl, Sh.zero h0⟩
  · intro u hu _ l hl
    rw [constFunV_app M0 _ hu] at hl
    obtain rfl : 0 = l := num_inj hl
    rw [constFunV_app M0 _ hu]
    exact bd_zero okL
  · intro u hu _ l hl
    rw [constFunV_app M0 _ hu] at hl
    obtain rfl : 0 = l := num_inj hl
    rw [constFunV_app M0 _ hu]
    exact bd_zero okR

lemma good_step {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} (hm : Matches M tb) (C : BCert n)
    (hc : C.check tb = true) {z : M0.V} (hz : Good M0 C z) :
    Good M0 C (zfcAppV M0 (nextStepV M0 M) z) := by
  obtain ⟨q, a, l, r, pos, pos1, g, L, X, R, Y, hg, hL, hX, hR, hY, hp, rfl, ga, Ll, Rr, hbt, runL, runR, bdL, bdR⟩ := hz
  have hpos := hp.memR
  have hpos1 := hp.memL
  have hlt := lt_of_sh_one hp
  simp only [BCert.check, Bool.and_eq_true_iff] at hc
  have hst := allFin (allFin (allFin (allFin hc.2 q) a) l) r
  have okL := hc.1.1.1
  have okR := hc.1.1.2
  have bl0 := bdL pos hpos (Or.inl rfl) l Ll
  have br0 := bdR pos1 hpos1 hlt r Rr
  cases hat : C.at q a l r with
  | none => rw [hat] at hbt; exact hbt.elim
  | some I =>
  rw [hat] at hbt hst
  replace hbt : Btw M0 I (zfcAppV M0 X pos) (zfcAppV M0 Y pos1) := hbt
  simp only [BCert.stepOk] at hst
  cases hget : tb.get (q, a) with
  | none => rw [hget] at hst; simp at hst
  | some m =>
  rw [hget] at hst
  have hlu := transLookup_of_ongoing (hm (q, a) m hget)
  have hw : M0.mem (vnNatV M0 m.write.val) (vnNatV M0 2) := vnNatV_lt_mem M0 m.write.isLt
  rw [zfcAppV_nextStepV_cfg M0 M q.val (Nat.lt_succ_of_lt q.isLt) pos g hpos hg a.val a.isLt ga, hlu]
  have hg' := updateTapeV_mem_funs M0 hg hpos hw
  have g'at : ∀ u, M0.mem u (intSetV M0) → zfcAppV M0 (updateTapeV M0 g pos (vnNatV M0 m.write.val)) u =
      if u = pos then vnNatV M0 m.write.val else zfcAppV M0 g u := fun u hu => updateTapeV_app M0 hg hpos hw hu
  cases hdir : m.left with
  | false =>
    simp only [hdir, Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one] at hst ⊢
    rw [← (sh_one hpos).mp hp]
    obtain ⟨pos2, hp2⟩ := Sh.exists 1 hpos1
    obtain ⟨a', ha'⟩ := app_fin hg hpos1
    obtain ⟨r', hr'⟩ := app_fin hR hp2.memL
    obtain ⟨hR1, hY1⟩ := runR pos1 pos2 hp2 hlt a' r' ha' hr'
    have hrr : C.R.next a' r' = r := num_inj (hR1.symm.trans Rr)
    have hin := allFin (allFin hst a') r'
    simp only [hrr, decide_true, Bool.not_true, Bool.false_or] at hin
    obtain ⟨x1, hx1⟩ := Sh.exists (C.L.w m.write l) (zfcAppV_mem_codomain M0 hX hpos)
    have hln : M0.mem (vnNatV M0 (C.L.next m.write l).val) (vnNatV M0 C.L.size) := vnNatV_lt_mem M0 (Fin.isLt _)
    have L'at := fun u (hu : M0.mem u (intSetV M0)) => updateFunV_app M0 hL hpos1 hln hu
    have X'at := fun u (hu : M0.mem u (intSetV M0)) => updateFunV_app M0 hX hpos1 hx1.memL hu
    refine ⟨m.state, a', C.L.next m.write l, r', pos1, pos2, _,
      updateFunV M0 (intSetV M0) (vnNatV M0 C.L.size) L pos1 (vnNatV M0 (C.L.next m.write l).val),
      updateFunV M0 (intSetV M0) (intSetV M0) X pos1 x1, R, Y, hg', updateFunV_mem_funs M0 hL hpos1 hln,
      updateFunV_mem_funs M0 hX hpos1 hx1.memL, hR, hY, hp2, rfl, ?_, ?_, hr', ?_, ?_, ?_, ?_, ?_⟩
    · rw [g'at pos1 hpos1, if_neg (ne_of_lt' hlt).symm, ha']
    · rw [L'at pos1 hpos1, if_pos rfl]
    · rw [X'at pos1 hpos1, if_pos rfl]
      exact fits_sound hin hbt hx1 hY1.symm (by ring) (bd_step okL _ _ bl0 hx1)
        (bdR pos2 hp2.memL (intLtV_trans M0 hpos hpos1 hp2.memL hlt (lt_of_sh_one hp2)) r' hr')
    · intro u u' hu hul b k hgu hLu
      have hule := le_of_lt_succ hp hu.memR hul
      rw [L'at u hu.memR, if_neg (ne_of_lt' hul)] at hLu
      rw [g'at u hu.memR] at hgu
      rw [L'at u' hu.memL, X'at u' hu.memL, X'at u hu.memR, if_neg (ne_of_lt' hul)]
      rcases hule with rfl | hult
      · obtain rfl : u' = pos1 := hu.unique hp
        rw [if_pos rfl] at hgu
        obtain rfl : m.write = b := num_inj hgu
        obtain rfl : l = k := num_inj (Ll.symm.trans hLu)
        rw [if_pos rfl, if_pos rfl]
        exact ⟨rfl, hx1⟩
      · have hne : u' ≠ pos1 := fun e => ne_of_lt' hult (hu.symm.unique (e ▸ hp.symm))
        rw [if_neg (ne_of_lt' hult)] at hgu
        rw [if_neg hne, if_neg hne]
        exact runL u u' hu hult b k hgu hLu
    · intro u u' hu hul b k hgu hRu
      have h2 := intLtV_trans M0 hpos hpos1 hu.memR hlt hul
      rw [g'at u hu.memR, if_neg (ne_of_lt' h2).symm] at hgu
      exact runR u u' hu h2 b k hgu hRu
    · intro u hu hul k hLu
      rw [L'at u hu] at hLu
      rw [X'at u hu]
      rcases hul with rfl | hul
      · rw [if_pos rfl] at hLu ⊢
        obtain rfl := num_inj hLu
        exact bd_step okL _ _ bl0 hx1
      · rw [if_neg (ne_of_lt' hul)] at hLu ⊢
        exact bdL u hu (le_of_lt_succ hp hu hul) k hLu
    · intro u hu hul k hRu
      exact bdR u hu (intLtV_trans M0 hpos hpos1 hu hlt hul) k hRu
  | true =>
    simp only [hdir, ↓reduceIte] at hst ⊢
    have hq : Sh M0 1 pos (intPredV M0 pos) :=
      (sh_one (intPredV_mem M0 hpos)).mpr (intSuccV_intPredV M0 hpos).symm
    generalize intPredV M0 pos = p at hq ⊢
    have hplt := lt_of_sh_one hq
    obtain ⟨a', ha'⟩ := app_fin hg hq.memR
    obtain ⟨l', hl'⟩ := app_fin hL hq.memR
    obtain ⟨hL1, hX1⟩ := runL p pos hq hplt a' l' ha' hl'
    have hll : C.L.next a' l' = l := num_inj (hL1.symm.trans Ll)
    have hin := allFin (allFin hst a') l'
    simp only [hll, decide_true, Bool.not_true, Bool.false_or] at hin
    obtain ⟨y1, hy1⟩ := Sh.exists (C.R.w m.write r) (zfcAppV_mem_codomain M0 hY hpos1)
    have hrn : M0.mem (vnNatV M0 (C.R.next m.write r).val) (vnNatV M0 C.R.size) := vnNatV_lt_mem M0 (Fin.isLt _)
    have R'at := fun u (hu : M0.mem u (intSetV M0)) => updateFunV_app M0 hR hpos hrn hu
    have Y'at := fun u (hu : M0.mem u (intSetV M0)) => updateFunV_app M0 hY hpos hy1.memL hu
    refine ⟨m.state, a', l', C.R.next m.write r, p, pos, _, L, X,
      updateFunV M0 (intSetV M0) (vnNatV M0 C.R.size) R pos (vnNatV M0 (C.R.next m.write r).val),
      updateFunV M0 (intSetV M0) (intSetV M0) Y pos y1, hg', hL, hX, updateFunV_mem_funs M0 hR hpos hrn,
      updateFunV_mem_funs M0 hY hpos hy1.memL, hq, rfl, ?_, hl', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g'at p hq.memR, if_neg (ne_of_lt' hplt), ha']
    · rw [R'at pos hpos, if_pos rfl]
    · rw [Y'at pos hpos, if_pos rfl]
      exact fits_sound hin hbt hX1.symm hy1 (by ring) (bdL p hq.memR (Or.inr hplt) l' hl') (bd_step okR _ _ br0 hy1)
    · intro u u' hu hul b k hgu hLu
      have h2 := intLtV_trans M0 hu.memR hq.memR hpos hul hplt
      rw [g'at u hu.memR, if_neg (ne_of_lt' h2)] at hgu
      exact runL u u' hu h2 b k hgu hLu
    · intro u u' hu hul b k hgu hRu
      have hule : intLeV M0 pos u := by
        have := (intLtV_iff_intLeV_intSuccV M0 hq.memR hu.memR).mp hul
        rwa [← (sh_one hq.memR).mp hq] at this
      have hul' : intLtV M0 pos u' := by
        have h3 := lt_of_sh_one hu
        rcases hule with e | e
        · rw [e]; exact h3
        · exact intLtV_trans M0 hpos hu.memR hu.memL e h3
      rw [R'at u' hu.memL, if_neg (ne_of_lt' hul').symm] at hRu
      rw [g'at u hu.memR] at hgu
      rw [R'at u hu.memR, Y'at u hu.memR, Y'at u' hu.memL, if_neg (ne_of_lt' hul').symm]
      rcases hule with rfl | hult
      · obtain rfl : u' = pos1 := hu.unique hp
        rw [if_pos rfl] at hgu
        obtain rfl : m.write = b := num_inj hgu
        obtain rfl : r = k := num_inj (Rr.symm.trans hRu)
        rw [if_pos rfl, if_pos rfl]
        exact ⟨rfl, hy1⟩
      · have hne := (ne_of_lt' hult).symm
        rw [if_neg hne] at hgu
        rw [if_neg hne, if_neg hne]
        exact runR u u' hu hult b k hgu hRu
    · intro u hu hul k hLu
      refine bdL u hu (Or.inr ?_) k hLu
      rcases hul with rfl | hul
      · exact hplt
      · exact intLtV_trans M0 hu hq.memR hpos hul hplt
    · intro u hu hul k hRu
      have hule : intLeV M0 pos u := by
        have := (intLtV_iff_intLeV_intSuccV M0 hq.memR hu).mp hul
        rwa [← (sh_one hq.memR).mp hq] at this
      rw [R'at u hu] at hRu
      rw [Y'at u hu]
      rcases hule with rfl | hult
      · rw [if_pos rfl] at hRu ⊢
        obtain rfl := num_inj hRu
        exact bd_step okR _ _ br0 hy1
      · rw [if_neg (ne_of_lt' hult).symm] at hRu ⊢
        exact bdR u hu hult k hRu

/-- A weighted certificate gives a non-halting invariant in every model of ZFC. -/
theorem bounded_invariant {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} (hm : Matches M tb)
    (C : BCert n) (hc : C.check tb = true) : HasNonHaltingInvariant M0 M := by
  obtain ⟨A, hA⟩ := sep_dfn (cfgSetV M0 (n + 1)) (Dfn.good (M0 := M0) C)
  have hmem : ∀ z, Good M0 C z → M0.mem z A := fun z hz => (hA z).mpr ⟨by
    obtain ⟨q, _, _, _, pos, pos1, g, _, _, _, _, hg, _, _, _, _, hp, rfl, _⟩ := hz
    exact (kpairV_mem_prodV M0).mpr ⟨vnNatV_lt_mem M0 (Nat.lt_succ_of_lt q.isLt),
      (kpairV_mem_prodV M0).mpr ⟨hp.memR, hg⟩⟩, hz⟩
  refine ⟨A, hmem _ (good_init M C hc), fun y hy => hmem _ (good_step hm C hc ((hA y).mp hy).2), ?_⟩
  intro y hy heq
  obtain ⟨q, _, _, _, pos, pos1, g, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := ((hA y).mp hy).2
  rw [pi1V_kpairV] at heq
  exact Nat.ne_of_lt q.isLt (vnNatV_inj M0 heq)

end Main

end C14W
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2
open scoped Classical

namespace C14W

/-- `1RB---_0RC1LC_1RD1RC_1LE1LD_0RA0LE`; the entries written `---` are free. -/
def wfarAProg : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, false⟩), ((1, 1), ⟨2, 1, true⟩), ((2, 0), ⟨3, 1, false⟩), ((2, 1), ⟨2, 1, false⟩), ((3, 0), ⟨4, 1, true⟩), ((3, 1), ⟨3, 1, true⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨4, 0, true⟩)]

def wfarATab : List (ℕ × Ival) := [(0, (some (0), some (0))), (4, (some (-1), none)), (5, (some (0), none)), (30, (some (0), some (0))), (36, (some (-1), none)), (37, (some (0), none)), (50, (some (0), none)), (51, (some (0), none)), (60, (some (0), none)), (61, (some (1), none)), (64, (some (1), none)), (65, (some (2), none)), (66, (some (0), none)), (67, (some (1), none)), (68, (some (0), none)), (69, (some (1), none)), (74, (some (1), none)), (75, (some (0), none)), (78, (some (0), none)), (79, (some (0), none)), (80, (some (0), none)), (81, (some (0), none)), (82, (some (0), none)), (83, (some (0), none)), (92, (some (0), none)), (93, (some (0), none)), (94, (some (0), none)), (95, (some (1), none)), (96, (some (0), none)), (97, (some (1), none)), (103, (some (1), none)), (106, (some (1), none)), (107, (some (1), none)), (108, (some (1), none)), (109, (some (1), none)), (110, (some (1), none)), (111, (some (1), none)), (114, (some (-1), some (0))), (120, (some (-2), none)), (130, (some (-1), none)), (131, (some (0), none)), (134, (some (-1), none)), (135, (some (0), none)), (136, (some (-1), none)), (137, (some (0), none)), (138, (some (-1), none)), (139, (some (0), none))]

def wfarACert : BCert 5 where
  L := { extra := 6, tab := fun a l => [0, 1, 2, 3, 3, 4, 3, 3, 2, 5, 3, 6, 3, 5].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), some (0)), (some (0), some (0)), (some (0), none), (some (0), none), (some (0), none), (some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  R := { extra := 1, tab := fun a l => [0, 1, 0, 1].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 1, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  acc := fun q a l r => wfarATab.lookup (((q * 2 + a) * 7 + l) * 2 + r)

theorem wfarA_check : wfarACert.check wfarAProg = true := by decide +kernel

/-- Every completion of the table has a non-halting invariant in every model of ZFC. -/
theorem wfarA_invariant {M : MachineOf 5} (hm : Matches M wfarAProg) (M0 : ZFCModel) :
    HasNonHaltingInvariant M0 M := bounded_invariant hm wfarACert wfarA_check

/-- `1RB---_0RC1RC_1RD1RC_1LE1LD_0RA0LE`; the entries written `---` are free. -/
def wfarBProg : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, false⟩), ((1, 1), ⟨2, 1, false⟩), ((2, 0), ⟨3, 1, false⟩), ((2, 1), ⟨2, 1, false⟩), ((3, 0), ⟨4, 1, true⟩), ((3, 1), ⟨3, 1, true⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨4, 0, true⟩)]

def wfarBTab : List (ℕ × Ival) := [(0, (some (0), some (0))), (4, (some (-1), none)), (5, (some (0), none)), (30, (some (0), some (0))), (36, (some (-1), none)), (37, (some (0), none)), (50, (some (0), none)), (51, (some (0), none)), (60, (some (0), none)), (61, (some (1), none)), (64, (some (1), none)), (65, (some (2), none)), (66, (some (0), none)), (67, (some (1), none)), (68, (some (0), none)), (69, (some (1), none)), (74, (some (1), none)), (75, (some (1), none)), (78, (some (1), none)), (79, (some (1), none)), (80, (some (0), none)), (81, (some (0), none)), (82, (some (0), none)), (83, (some (0), none)), (92, (some (0), none)), (93, (some (0), none)), (94, (some (0), none)), (95, (some (1), none)), (96, (some (0), none)), (97, (some (1), none)), (103, (some (1), none)), (106, (some (1), none)), (107, (some (1), none)), (108, (some (1), none)), (109, (some (1), none)), (110, (some (1), none)), (111, (some (1), none)), (114, (some (-1), some (0))), (120, (some (-2), none)), (130, (some (-1), none)), (131, (some (0), none)), (134, (some (-1), none)), (135, (some (0), none)), (136, (some (-1), none)), (137, (some (0), none)), (138, (some (-1), none)), (139, (some (0), none))]

def wfarBCert : BCert 5 where
  L := { extra := 6, tab := fun a l => [0, 1, 2, 3, 3, 4, 3, 3, 2, 5, 3, 6, 3, 5].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), some (0)), (some (0), some (0)), (some (0), none), (some (0), none), (some (0), none), (some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  R := { extra := 1, tab := fun a l => [0, 1, 0, 1].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 1, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  acc := fun q a l r => wfarBTab.lookup (((q * 2 + a) * 7 + l) * 2 + r)

theorem wfarB_check : wfarBCert.check wfarBProg = true := by decide +kernel

/-- Every completion of the table has a non-halting invariant in every model of ZFC. -/
theorem wfarB_invariant {M : MachineOf 5} (hm : Matches M wfarBProg) (M0 : ZFCModel) :
    HasNonHaltingInvariant M0 M := bounded_invariant hm wfarBCert wfarB_check

end C14W
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2
open scoped Classical

namespace C14W

/-- `1RB---_0RC1LB_1RD1RC_1LE1LD_0RA0LE`; the entries written `---` are free. -/
def wfarCProg : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, false⟩), ((1, 1), ⟨1, 1, true⟩), ((2, 0), ⟨3, 1, false⟩), ((2, 1), ⟨2, 1, false⟩), ((3, 0), ⟨4, 1, true⟩), ((3, 1), ⟨3, 1, true⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨4, 0, true⟩)]

def wfarCTab : List (ℕ × Ival) := [(0, (some (0), some (0))), (4, (some (-1), none)), (5, (some (0), none)), (30, (some (0), some (0))), (31, (some (0), some (0))), (36, (some (-1), none)), (37, (some (-1), none)), (47, (some (0), none)), (50, (some (0), none)), (51, (some (0), none)), (60, (some (0), none)), (61, (some (1), none)), (64, (some (0), none)), (65, (some (1), none)), (66, (some (0), none)), (67, (some (1), none)), (68, (some (0), none)), (69, (some (1), none)), (74, (some (0), none)), (75, (some (0), none)), (78, (some (0), none)), (79, (some (0), none)), (80, (some (0), none)), (81, (some (0), none)), (82, (some (0), none)), (83, (some (0), none)), (92, (some (0), none)), (93, (some (0), none)), (94, (some (0), none)), (95, (some (1), none)), (96, (some (0), none)), (97, (some (1), none)), (103, (some (1), none)), (106, (some (1), none)), (107, (some (1), none)), (108, (some (1), none)), (109, (some (1), none)), (110, (some (1), none)), (111, (some (1), none)), (114, (some (-1), some (0))), (120, (some (-2), none)), (130, (some (-1), none)), (131, (some (0), none)), (134, (some (-1), none)), (135, (some (0), none)), (136, (some (-1), none)), (137, (some (0), none)), (138, (some (-1), none)), (139, (some (0), none))]

def wfarCCert : BCert 5 where
  L := { extra := 6, tab := fun a l => [0, 1, 2, 3, 3, 4, 3, 3, 2, 5, 3, 6, 3, 5].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), some (0)), (some (0), some (0)), (some (0), none), (some (0), none), (some (0), none), (some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  R := { extra := 1, tab := fun a l => [0, 1, 0, 1].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 1, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  acc := fun q a l r => wfarCTab.lookup (((q * 2 + a) * 7 + l) * 2 + r)

theorem wfarC_check : wfarCCert.check wfarCProg = true := by decide +kernel

/-- Every completion of the table has a non-halting invariant in every model of ZFC. -/
theorem wfarC_invariant {M : MachineOf 5} (hm : Matches M wfarCProg) (M0 : ZFCModel) :
    HasNonHaltingInvariant M0 M := bounded_invariant hm wfarCCert wfarC_check

/-- `1RB---_0RC1LD_1RD1RC_1LE1LB_0RA0LE`; the entries written `---` are free. -/
def wfarDProg : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, false⟩), ((1, 1), ⟨3, 1, true⟩), ((2, 0), ⟨3, 1, false⟩), ((2, 1), ⟨2, 1, false⟩), ((3, 0), ⟨4, 1, true⟩), ((3, 1), ⟨1, 1, true⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨4, 0, true⟩)]

def wfarDTab : List (ℕ × Ival) := [(0, (some (0), some (0))), (4, (some (-1), none)), (5, (some (0), none)), (30, (some (0), some (0))), (31, (some (0), some (0))), (36, (some (-1), none)), (37, (some (-1), none)), (47, (some (1), none)), (50, (some (0), none)), (51, (some (0), none)), (53, (some (1), none)), (55, (some (1), none)), (60, (some (0), none)), (61, (some (1), none)), (64, (some (0), none)), (65, (some (1), none)), (66, (some (0), none)), (67, (some (1), none)), (68, (some (0), none)), (69, (some (1), none)), (74, (some (0), none)), (75, (some (0), none)), (78, (some (0), none)), (79, (some (0), none)), (80, (some (0), none)), (81, (some (0), none)), (82, (some (0), none)), (83, (some (0), none)), (92, (some (0), none)), (93, (some (0), none)), (94, (some (0), none)), (95, (some (1), none)), (96, (some (0), none)), (97, (some (1), none)), (103, (some (0), none)), (106, (some (1), none)), (107, (some (1), none)), (108, (some (1), none)), (109, (some (1), none)), (110, (some (1), none)), (111, (some (1), none)), (114, (some (-1), some (0))), (120, (some (-2), none)), (130, (some (-1), none)), (131, (some (0), none)), (134, (some (-1), none)), (135, (some (0), none)), (136, (some (-1), none)), (137, (some (0), none)), (138, (some (-1), none)), (139, (some (0), none))]

def wfarDCert : BCert 5 where
  L := { extra := 6, tab := fun a l => [0, 1, 2, 3, 3, 4, 3, 3, 2, 5, 3, 6, 3, 5].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), some (0)), (some (0), some (0)), (some (0), none), (some (0), none), (some (0), none), (some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  R := { extra := 1, tab := fun a l => [0, 1, 0, 1].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 1, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  acc := fun q a l r => wfarDTab.lookup (((q * 2 + a) * 7 + l) * 2 + r)

theorem wfarD_check : wfarDCert.check wfarDProg = true := by decide +kernel

/-- Every completion of the table has a non-halting invariant in every model of ZFC. -/
theorem wfarD_invariant {M : MachineOf 5} (hm : Matches M wfarDProg) (M0 : ZFCModel) :
    HasNonHaltingInvariant M0 M := bounded_invariant hm wfarDCert wfarD_check

/-- `1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1LA`; the entries written `---` are free. -/
def wfarEProg : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨1, 1, true⟩), ((2, 0), ⟨3, 0, false⟩), ((2, 1), ⟨2, 0, true⟩), ((3, 0), ⟨4, 1, false⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨0, 1, true⟩)]

def wfarETab : List (ℕ × Ival) := [(0, (some (0), some (0))), (4, (some (-1), none)), (5, (some (0), none)), (6, (some (0), some (0))), (10, (some (0), none)), (11, (some (1), none)), (12, (some (0), some (0))), (14, (some (-1), none)), (15, (some (0), none)), (16, (some (-1), none)), (17, (some (0), none)), (19, (some (0), some (0))), (20, (some (0), some (0))), (21, (some (0), some (0))), (22, (some (0), none)), (23, (some (-1), none)), (24, (some (0), some (0))), (25, (some (0), some (0))), (28, (some (-1), none)), (29, (some (-1), none)), (30, (some (0), some (0))), (31, (some (0), some (0))), (32, (some (-1), none)), (33, (some (-1), none)), (34, (some (-1), none)), (35, (some (-1), none)), (38, (some (0), some (0))), (39, (some (0), some (0))), (42, (some (0), some (0))), (46, (some (-1), none)), (47, (some (-1), none)), (48, (some (0), some (0))), (50, (some (-1), none)), (51, (some (0), none)), (52, (some (-1), none)), (53, (some (0), none)), (59, (some (0), none)), (64, (some (0), none)), (65, (some (0), none)), (68, (some (0), none)), (69, (some (0), none)), (70, (some (0), none)), (71, (some (0), none)), (72, (some (-1), some (-1))), (74, (some (-2), some (0))), (82, (some (-3), none)), (90, (some (-1), some (-1))), (91, (some (0), some (0))), (92, (some (-1), some (-1))), (93, (some (0), some (0))), (94, (some (-2), none)), (95, (some (-1), none)), (96, (some (-1), some (-1))), (97, (some (0), some (0))), (100, (some (-2), none)), (101, (some (-1), none)), (102, (some (-1), some (-1))), (103, (some (0), some (0))), (104, (some (-2), none)), (105, (some (-1), none)), (106, (some (-2), none)), (107, (some (-1), none)), (108, (some (-1), some (-1))), (109, (some (0), some (0))), (112, (some (-2), none)), (113, (some (-1), none)), (146, (some (-1), some (-1))), (147, (some (0), some (0))), (154, (some (-2), none)), (155, (some (-1), none)), (164, (some (0), some (0))), (165, (some (0), some (0))), (172, (some (-1), none)), (173, (some (-1), none))]

def wfarECert : BCert 5 where
  L := { extra := 8, tab := fun a l => [0, 1, 2, 3, 4, 5, 4, 6, 4, 4, 2, 7, 4, 3, 4, 8, 4, 7].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), some (0)), (some (0), some (0)), (some (0), none), (some (0), some (0)), (some (0), none), (some (0), none), (some (0), some (0)), (some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  R := { extra := 1, tab := fun a l => [0, 1, 0, 1].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 1, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  acc := fun q a l r => wfarETab.lookup (((q * 2 + a) * 9 + l) * 2 + r)

theorem wfarE_check : wfarECert.check wfarEProg = true := by decide +kernel

/-- Every completion of the table has a non-halting invariant in every model of ZFC. -/
theorem wfarE_invariant {M : MachineOf 5} (hm : Matches M wfarEProg) (M0 : ZFCModel) :
    HasNonHaltingInvariant M0 M := bounded_invariant hm wfarECert wfarE_check

/-- `1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1LE`; the entries written `---` are free. -/
def wfarFProg : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨1, 1, true⟩), ((2, 0), ⟨3, 0, false⟩), ((2, 1), ⟨2, 0, true⟩), ((3, 0), ⟨4, 1, false⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨4, 1, true⟩)]

def wfarFTab : List (ℕ × Ival) := [(0, (some (0), some (0))), (2, (some (0), some (0))), (4, (some (-1), none)), (5, (some (0), none)), (6, (some (0), some (0))), (10, (some (-1), none)), (11, (some (0), none)), (12, (some (0), some (0))), (14, (some (-1), none)), (15, (some (0), none)), (16, (some (-1), none)), (17, (some (0), none)), (18, (some (0), some (0))), (19, (some (0), some (0))), (20, (some (0), some (0))), (21, (some (0), some (0))), (22, (some (-1), none)), (23, (some (-1), none)), (24, (some (0), some (0))), (25, (some (0), some (0))), (28, (some (-1), none)), (29, (some (-1), none)), (30, (some (0), some (0))), (31, (some (0), some (0))), (32, (some (-1), none)), (33, (some (-1), none)), (34, (some (-1), none)), (35, (some (-1), none)), (38, (some (0), some (0))), (39, (some (0), some (0))), (42, (some (0), some (0))), (46, (some (-1), none)), (47, (some (-1), none)), (48, (some (0), some (0))), (50, (some (-1), none)), (51, (some (0), none)), (52, (some (-1), none)), (53, (some (0), none)), (59, (some (0), none)), (64, (some (0), none)), (65, (some (0), none)), (68, (some (0), none)), (69, (some (0), none)), (70, (some (0), none)), (71, (some (0), none)), (72, (some (-1), some (-1))), (74, (some (-2), some (0))), (82, (some (-3), none)), (90, (some (-1), some (-1))), (91, (some (0), some (0))), (92, (some (-1), some (-1))), (93, (some (0), some (0))), (94, (some (-2), none)), (95, (some (-1), none)), (96, (some (-1), some (-1))), (97, (some (0), some (0))), (100, (some (-2), none)), (101, (some (-1), none)), (102, (some (-1), some (-1))), (103, (some (0), some (0))), (104, (some (-2), none)), (105, (some (-1), none)), (106, (some (-2), none)), (107, (some (-1), none)), (108, (some (-1), some (-1))), (109, (some (0), some (0))), (112, (some (-2), none)), (113, (some (-1), none)), (145, (some (0), some (0))), (146, (some (-1), some (-1))), (147, (some (-1), some (0))), (154, (some (-2), none)), (155, (some (-2), none)), (163, (some (0), some (0))), (164, (some (0), some (0))), (165, (some (0), some (0))), (167, (some (-1), none)), (172, (some (-1), none)), (173, (some (-1), none))]

def wfarFCert : BCert 5 where
  L := { extra := 8, tab := fun a l => [0, 1, 2, 3, 4, 5, 4, 6, 4, 4, 2, 7, 4, 3, 4, 8, 4, 7].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), some (0)), (some (0), some (0)), (some (0), none), (some (0), some (0)), (some (0), none), (some (0), none), (some (0), some (0)), (some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  R := { extra := 1, tab := fun a l => [0, 1, 0, 1].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 1, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  acc := fun q a l r => wfarFTab.lookup (((q * 2 + a) * 9 + l) * 2 + r)

theorem wfarF_check : wfarFCert.check wfarFProg = true := by decide +kernel

/-- Every completion of the table has a non-halting invariant in every model of ZFC. -/
theorem wfarF_invariant {M : MachineOf 5} (hm : Matches M wfarFProg) (M0 : ZFCModel) :
    HasNonHaltingInvariant M0 M := bounded_invariant hm wfarFCert wfarF_check

/-- `1RB1RA_1LC1LB_0RD0LC_1RE---_0RA1RA`; the entries written `---` are free. -/
def wfarGProg : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨1, 1, true⟩), ((2, 0), ⟨3, 0, false⟩), ((2, 1), ⟨2, 0, true⟩), ((3, 0), ⟨4, 1, false⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨0, 1, false⟩)]

def wfarGTab : List (ℕ × Ival) := [(0, (some (0), some (0))), (4, (some (-1), none)), (5, (some (0), none)), (6, (some (0), some (0))), (10, (some (0), none)), (11, (some (1), none)), (12, (some (0), some (0))), (14, (some (-1), none)), (15, (some (0), none)), (16, (some (-1), none)), (17, (some (0), none)), (22, (some (0), none)), (23, (some (0), none)), (24, (some (0), some (0))), (25, (some (0), some (0))), (28, (some (0), none)), (29, (some (0), none)), (30, (some (0), some (0))), (31, (some (0), some (0))), (32, (some (-1), none)), (33, (some (-1), none)), (34, (some (-1), none)), (35, (some (-1), none)), (38, (some (0), some (0))), (39, (some (0), some (0))), (42, (some (0), some (0))), (46, (some (-1), none)), (47, (some (-1), none)), (48, (some (0), some (0))), (50, (some (-1), none)), (51, (some (0), none)), (52, (some (-1), none)), (53, (some (0), none)), (59, (some (0), none)), (64, (some (0), none)), (65, (some (0), none)), (68, (some (0), none)), (69, (some (0), none)), (70, (some (0), none)), (71, (some (0), none)), (72, (some (-1), some (-1))), (74, (some (-2), some (0))), (82, (some (-3), none)), (90, (some (-1), some (-1))), (91, (some (0), some (0))), (92, (some (-1), some (-1))), (93, (some (0), some (0))), (94, (some (-2), none)), (95, (some (-1), none)), (96, (some (-1), some (-1))), (97, (some (0), some (0))), (100, (some (-2), none)), (101, (some (-1), none)), (102, (some (-1), some (-1))), (103, (some (0), some (0))), (104, (some (-2), none)), (105, (some (-1), none)), (106, (some (-2), none)), (107, (some (-1), none)), (108, (some (-1), some (-1))), (109, (some (0), some (0))), (112, (some (-2), none)), (113, (some (-1), none)), (146, (some (-1), some (-1))), (147, (some (0), some (0))), (154, (some (-2), none)), (155, (some (-1), none)), (164, (some (0), some (0))), (165, (some (0), some (0))), (172, (some (-1), none)), (173, (some (-1), none))]

def wfarGCert : BCert 5 where
  L := { extra := 8, tab := fun a l => [0, 1, 2, 3, 4, 5, 4, 6, 4, 4, 2, 7, 4, 3, 4, 8, 4, 7].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), some (0)), (some (0), some (0)), (some (0), none), (some (0), some (0)), (some (0), none), (some (0), none), (some (0), some (0)), (some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  R := { extra := 1, tab := fun a l => [0, 1, 0, 1].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 1, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  acc := fun q a l r => wfarGTab.lookup (((q * 2 + a) * 9 + l) * 2 + r)

theorem wfarG_check : wfarGCert.check wfarGProg = true := by decide +kernel

/-- Every completion of the table has a non-halting invariant in every model of ZFC. -/
theorem wfarG_invariant {M : MachineOf 5} (hm : Matches M wfarGProg) (M0 : ZFCModel) :
    HasNonHaltingInvariant M0 M := bounded_invariant hm wfarGCert wfarG_check

/-- `1RB1RA_1LC1LE_0RD0LC_1RE---_0RA1LB`; the entries written `---` are free. -/
def wfarHProg : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨0, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨4, 1, true⟩), ((2, 0), ⟨3, 0, false⟩), ((2, 1), ⟨2, 0, true⟩), ((3, 0), ⟨4, 1, false⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨1, 1, true⟩)]

def wfarHTab : List (ℕ × Ival) := [(0, (some (0), some (0))), (2, (some (0), some (0))), (4, (some (-1), none)), (5, (some (0), none)), (6, (some (0), some (0))), (10, (some (-1), none)), (11, (some (0), none)), (12, (some (0), some (0))), (14, (some (-1), none)), (15, (some (0), none)), (16, (some (-1), none)), (17, (some (0), none)), (18, (some (0), some (0))), (19, (some (0), some (0))), (20, (some (0), some (0))), (21, (some (0), some (0))), (22, (some (-1), none)), (23, (some (-1), none)), (24, (some (0), some (0))), (25, (some (0), some (0))), (28, (some (-1), none)), (29, (some (-1), none)), (30, (some (0), some (0))), (31, (some (0), some (0))), (32, (some (-1), none)), (33, (some (-1), none)), (34, (some (-1), none)), (35, (some (-1), none)), (38, (some (0), some (0))), (39, (some (0), some (0))), (42, (some (0), some (0))), (46, (some (-1), none)), (47, (some (-1), none)), (48, (some (0), some (0))), (50, (some (-1), none)), (51, (some (0), none)), (52, (some (-1), none)), (53, (some (0), none)), (55, (some (0), some (0))), (59, (some (-1), none)), (64, (some (0), none)), (65, (some (0), none)), (68, (some (0), none)), (69, (some (0), none)), (70, (some (0), none)), (71, (some (0), none)), (72, (some (-1), some (-1))), (74, (some (-2), some (0))), (82, (some (-3), none)), (90, (some (-1), some (-1))), (91, (some (0), some (0))), (92, (some (-1), some (-1))), (93, (some (0), some (0))), (94, (some (-2), none)), (95, (some (-1), none)), (96, (some (-1), some (-1))), (97, (some (0), some (0))), (100, (some (-2), none)), (101, (some (-1), none)), (102, (some (-1), some (-1))), (103, (some (0), some (0))), (104, (some (-2), none)), (105, (some (-1), none)), (106, (some (-2), none)), (107, (some (-1), none)), (108, (some (-1), some (-1))), (109, (some (0), some (0))), (112, (some (-2), none)), (113, (some (-1), none)), (145, (some (0), some (0))), (146, (some (-1), some (-1))), (147, (some (-1), some (0))), (154, (some (-2), none)), (155, (some (-2), none)), (164, (some (0), some (0))), (165, (some (0), some (0))), (167, (some (0), none)), (172, (some (-1), none)), (173, (some (-1), none)), (177, (some (0), none)), (179, (some (0), none))]

def wfarHCert : BCert 5 where
  L := { extra := 8, tab := fun a l => [0, 1, 2, 3, 4, 5, 4, 6, 4, 4, 2, 7, 4, 3, 4, 8, 4, 7].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), some (0)), (some (0), some (0)), (some (0), none), (some (0), some (0)), (some (0), none), (some (0), none), (some (0), some (0)), (some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  R := { extra := 1, tab := fun a l => [0, 1, 0, 1].getD (2 * l + a) 0, wt := fun a l => ([0, 0, 1, 0] : List ℤ).getD (2 * l + a) 0, bd := fun l => ([(some (0), none), (some (0), none)] : List Ival).getD l (none, none) }
  acc := fun q a l r => wfarHTab.lookup (((q * 2 + a) * 9 + l) * 2 + r)

theorem wfarH_check : wfarHCert.check wfarHProg = true := by decide +kernel

/-- Every completion of the table has a non-halting invariant in every model of ZFC. -/
theorem wfarH_invariant {M : MachineOf 5} (hm : Matches M wfarHProg) (M0 : ZFCModel) :
    HasNonHaltingInvariant M0 M := bounded_invariant hm wfarHCert wfarH_check

end C14W
end

section

namespace BlkClo
/-- evaluate `x` before it is used -/
noncomputable def frc {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x
theorem frc_eq {α : Type} (x : ℕ) (f : ℕ → α) : frc x f = f x := by cases x <;> rfl
theorem ite2 {a b : Bool} (h : (bif a then b else false) = true) : a = true ∧ b = true := by cases a <;> simp_all
end BlkClo
end

section
/- A sparse check for weighted certificates: automata as packed numbers (last state = sink), entries as a list per left state.
It implies `BCert.check`, so `bounded_invariant` applies. -/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2

namespace C14W

/-- automaton with states `0 .. n`, `n` = sink: next states (8 bits each), weights 0 or 1, lower bounds (4 bits), exact bits -/
def mkA (n t w lo ex : ℕ) : BAut where
  extra := n
  tab := fun a l => Nat.land (Nat.shiftRight t (Nat.mul 8 (Nat.add (Nat.mul 2 l) a))) 255
  wt := fun a l => Int.ofNat (Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 2 l) a)) 1)
  bd := fun l => bif Nat.ble n l then (none, none) else
    (some (Int.ofNat (Nat.land (Nat.shiftRight lo (Nat.mul 4 l)) 15)),
      bif Nat.beq (Nat.land (Nat.shiftRight ex l) 1) 1 then some (Int.ofNat (Nat.land (Nat.shiftRight lo (Nat.mul 4 l)) 15)) else none)

/-- an entry is `1024 * key + 32 * (lo + 16) + (hi + 16)`, 0 for no bound; key = `256 * (2 * state + symbol) + right state` -/
def ib (x : ℕ) : Option ℤ := bif Nat.beq x 0 then none else some (Int.subNatNat x 16)
def iv (p : ℕ) : Ival := (ib (Nat.mod (Nat.div p 32) 32), ib (Nat.mod p 32))

def look (k : ℕ) (row : List ℕ) : Option Ival :=
  row.foldr (fun p r => bif Nat.beq (Nat.div p 1024) k then some (iv p) else r) none

theorem look_mem {k : ℕ} {I : Ival} : ∀ {row : List ℕ}, look k row = some I → ∃ p ∈ row, p / 1024 = k ∧ iv p = I := by
  intro row
  induction row with
  | nil => intro h; exact absurd h (by simp [look])
  | cons p row ih =>
    intro h
    have h : (bif Nat.beq (p/1024) k then some (iv p) else look k row) = some I := h
    cases hb : Nat.beq (p/1024) k with
    | true => rw [hb] at h; exact ⟨p, List.mem_cons_self, Nat.eq_of_beq_eq_true hb, by simpa using h⟩
    | false => rw [hb] at h; obtain ⟨p', h1, h2⟩ := ih h; exact ⟨p', List.mem_cons_of_mem _ h1, h2⟩

def nth (E : List (List ℕ)) (l : ℕ) : List ℕ := E.getD l []

def mkC (L R : BAut) (E : List (List ℕ)) : BCert 5 where
  L := L
  R := R
  acc := fun q a l r => look (Nat.add (Nat.mul 256 (Nat.add (Nat.mul 2 q) a)) r) (nth E l)

def pre (D : BAut) (l : ℕ) : List ℕ :=
  (List.range (Nat.mul 2 D.size)).filter fun e => Nat.beq (Nat.mod (D.tab (Nat.mod e 2) (Nat.div e 2)) D.size) l

theorem mem_pre {D : BAut} {l : Fin D.size} {a' : Fin 2} {l' : Fin D.size} (h : D.next a' l' = l) :
    2 * l'.val + a'.val ∈ pre D l.val := by
  have h1 := l'.isLt
  have h2 := a'.isLt
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (by change _ < 2 * D.size; omega), ?_⟩
  have e1 : Nat.mod (2 * l'.val + a'.val) 2 = a'.val := by change (2 * l'.val + a'.val) % 2 = _; omega
  have e2 : Nat.div (2 * l'.val + a'.val) 2 = l'.val := by change (2 * l'.val + a'.val) / 2 = _; omega
  rw [e1, e2, ← h]
  exact Nat.beq_refl _

noncomputable def entOk (C : BCert 5) (tb : Program 5) (l p : ℕ) : Bool :=
  BlkClo.frc (Nat.mod (Nat.div p 1024) 256) fun r => BlkClo.frc (Nat.mod (Nat.div (Nat.div p 1024) 256) 2) fun a =>
  BlkClo.frc (Nat.div (Nat.div (Nat.div p 1024) 256) 2) fun q =>
  match tb.get (Fin.ofNat 5 q, Fin.ofNat 2 a) with
  | none => false
  | some m => match m.left with
    | true => BlkClo.frc (Nat.mod (C.R.tab m.write.val r) C.R.size) fun r1 => (pre C.L l).all fun e =>
        fits (iv p) (-C.L.wt (Nat.mod e 2) (Nat.div e 2) - C.R.wt m.write.val r) (C.L.bd (Nat.div e 2)) (C.R.bd r1) (C.acc m.state.val (Nat.mod e 2) (Nat.div e 2) r1)
    | false => BlkClo.frc (Nat.mod (C.L.tab m.write.val l) C.L.size) fun l1 => (pre C.R r).all fun e =>
        fits (iv p) (C.L.wt m.write.val l + C.R.wt (Nat.mod e 2) (Nat.div e 2)) (C.L.bd l1) (C.R.bd (Nat.div e 2)) (C.acc m.state.val (Nat.mod e 2) l1 (Nat.div e 2))

noncomputable def allE (C : BCert 5) (tb : Program 5) (E : List (List ℕ)) : ℕ → Bool :=
  List.rec (fun _ => true) (fun row _ ih l => bif row.all (entOk C tb l) then BlkClo.frc (Nat.succ l) ih else false) E

theorem allE_spec {C : BCert 5} {tb : Program 5} : ∀ (E : List (List ℕ)) l0, allE C tb E l0 = true → ∀ l, ∀ p ∈ nth E l, entOk C tb (l0 + l) p = true := by
  intro E
  induction E with
  | nil => intro l0 _ l p hp; simp [nth] at hp
  | cons row E ih =>
    intro l0 h l p hp
    obtain ⟨h1, h2⟩ := BlkClo.ite2 (show (bif row.all (entOk C tb l0) then BlkClo.frc (Nat.succ l0) (allE C tb E) else false) = true from h)
    rw [BlkClo.frc_eq] at h2
    cases l with
    | zero => exact List.all_eq_true.mp h1 p hp
    | succ l => have := ih _ h2 l p hp; rwa [show l0 + (l+1) = l0.succ + l by omega]

noncomputable def fast (L R : BAut) (E : List (List ℕ)) (tb : Program 5) : Bool :=
  bif Nat.ble R.size 256 then bif L.ok then bif R.ok then bif incl (some 0, some 0) 0 ((mkC L R E).acc 0 0 0 0) then
    allE (mkC L R E) tb E 0 else false else false else false else false

theorem fast_sound {L R : BAut} {E : List (List ℕ)} {tb : Program 5} (h : fast L R E tb = true) : (mkC L R E).check tb = true := by
  unfold fast at h
  obtain ⟨h0, h⟩ := BlkClo.ite2 h
  obtain ⟨h1, h⟩ := BlkClo.ite2 h
  obtain ⟨h2, h⟩ := BlkClo.ite2 h
  obtain ⟨h3, h4⟩ := BlkClo.ite2 h
  have h0 : R.size ≤ 256 := Nat.le_of_ble_eq_true h0
  have H := allE_spec E 0 h4
  simp only [BCert.check, Bool.and_eq_true_iff]
  refine ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
  refine List.all_eq_true.mpr fun q _ => List.all_eq_true.mpr fun a _ => List.all_eq_true.mpr fun l _ => List.all_eq_true.mpr fun r _ => ?_
  cases hat : (mkC L R E).at q a l r with
  | none => rfl
  | some I =>
    obtain ⟨p, hp, hk, rfl⟩ := look_mem (show look (256 * (2 * q.val + a.val) + r.val) (nth E l.val) = some I from hat)
    have hr : r.val < R.size := r.isLt
    have ha := a.isLt
    have hq := q.isLt
    have := H _ p hp
    rw [Nat.zero_add] at this
    unfold entOk at this
    rw [BlkClo.frc_eq, BlkClo.frc_eq, BlkClo.frc_eq] at this
    have e1 : Nat.mod (Nat.div p 1024) 256 = r.val := by change p / 1024 % 256 = _; omega
    have e2 : Nat.mod (Nat.div (Nat.div p 1024) 256) 2 = a.val := by change p / 1024 / 256 % 2 = _; omega
    have e3 : Nat.div (Nat.div (Nat.div p 1024) 256) 2 = q.val := by change p / 1024 / 256 / 2 = _; omega
    have e4 : Fin.ofNat 5 q.val = q := Fin.ext (Nat.mod_eq_of_lt hq)
    have e5 : Fin.ofNat 2 a.val = a := Fin.ext (Nat.mod_eq_of_lt ha)
    rw [e1, e2, e3, e4, e5] at this
    change (mkC L R E).stepOk tb q a l r (iv p) = true
    unfold BCert.stepOk
    cases hget : tb.get (q, a) with
    | none => rw [hget] at this; exact absurd this (by simp)
    | some m =>
      rw [hget] at this
      have m2 : ∀ (b : Fin 2) (x : ℕ), Nat.mod (2 * x + b.val) 2 = b.val := fun b x => by have := b.isLt; change (2 * x + b.val) % 2 = _; omega
      have d2 : ∀ (b : Fin 2) (x : ℕ), Nat.div (2 * x + b.val) 2 = x := fun b x => by have := b.isLt; change (2 * x + b.val) / 2 = _; omega
      cases hd : m.left with
      | true =>
        simp only [hd, BlkClo.frc_eq, ↓reduceIte] at this ⊢
        refine List.all_eq_true.mpr fun a' _ => List.all_eq_true.mpr fun l' _ => ?_
        by_cases hn : (mkC L R E).L.next a' l' = l
        · have := List.all_eq_true.mp this _ (mem_pre hn)
          rw [m2, d2] at this
          rw [decide_eq_true hn, Bool.not_true, Bool.false_or]
          exact this
        · rw [decide_eq_false hn]; rfl
      | false =>
        simp only [hd, BlkClo.frc_eq, Bool.false_eq_true, ↓reduceIte] at this ⊢
        refine List.all_eq_true.mpr fun a' _ => List.all_eq_true.mpr fun r' _ => ?_
        by_cases hn : (mkC L R E).R.next a' r' = r
        · have := List.all_eq_true.mp this _ (mem_pre hn)
          rw [m2, d2] at this
          rw [decide_eq_true hn, Bool.not_true, Bool.false_or]
          exact this
        · rw [decide_eq_false hn]; rfl

theorem fast_invariant {L R : BAut} {E : List (List ℕ)} {tb : Program 5} (h : fast L R E tb = true) {M : MachineOf 5}
    (hm : Matches M tb) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := bounded_invariant hm (mkC L R E) (fast_sound h)

end C14W
end

section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Completeness14 StageTwo BeaverBound C14H2

namespace C14W

/-- `1RB---_0LC1LC_1LD1LB_1RE1RD_0LA0RE` -/
def wtP0 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, true⟩), ((1, 1), ⟨2, 1, true⟩), ((2, 0), ⟨3, 1, true⟩), ((2, 1), ⟨1, 1, true⟩), ((3, 0), ⟨4, 1, false⟩), ((3, 1), ⟨3, 1, false⟩), ((4, 0), ⟨0, 0, true⟩), ((4, 1), ⟨4, 0, false⟩)]
def wtL0 : BAut := mkA 5 0x50501040302010403020100 0xc 0x11100 0x1
def wtR0 : BAut := mkA 3 0x303010301020100 0x4 0x100 0x1
def wtE0 : List (List ℕ) := [[528, 525328, 787471, 1049615, 1050639, 1311248, 1311759, 1312783, 1573903, 1836046], [2063, 524816, 525329, 787471, 1049614, 1050638, 1311759, 1312783, 1573902, 1836046, 1837070, 2360335, 2361359], [2064, 525328, 787471, 1049615, 1050639, 1311759, 1312784, 1573903, 1836046, 2098193, 2360336, 2361360], [2064, 525329, 787472, 1049615, 1050639, 1311760, 1312784, 1573904, 1836047, 1837071, 2360336, 2361360], [2064, 525328, 787471, 1049615, 1050639, 1311759, 1312784, 1573903, 1836046, 2098193, 2360336, 2361360]]
set_option maxHeartbeats 0 in
def wtK0 : PLift (fast wtL0 wtR0 wtE0 wtP0 = true) := ⟨by decide +kernel⟩
theorem wt0_invariant {M : MachineOf 5} (hm : Matches M wtP0) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK0.down hm M0

/-- `1RB---_0RC1RC_1RD1RB_1LE1LD_0RA0LE` -/
def wtP1 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((1, 0), ⟨2, 0, false⟩), ((1, 1), ⟨2, 1, false⟩), ((2, 0), ⟨3, 1, false⟩), ((2, 1), ⟨1, 1, false⟩), ((3, 0), ⟨4, 1, true⟩), ((3, 1), ⟨3, 1, true⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨4, 0, true⟩)]
def wtL1 : BAut := mkA 5 0x50505050105010503020100 0x4 0x100 0x1
def wtR1 : BAut := mkA 5 0x50505020105010403020100 0x20 0x0 0x1
def wtE1 : List (List ℕ) := [[528], [524816, 526897, 786993, 789074, 790065, 1573425, 1575506, 1576497, 1835602, 1837683, 1838674, 2099728, 2361905], [1585, 4657, 1049137, 1050194, 1053266, 1836626, 2360881, 2363953], [1049137, 1050194, 1053266, 1312305, 1836626, 2360881, 2363953], []]
set_option maxHeartbeats 0 in
def wtK1 : PLift (fast wtL1 wtR1 wtE1 wtP1 = true) := ⟨by decide +kernel⟩
theorem wt1_invariant {M : MachineOf 5} (hm : Matches M wtP1) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK1.down hm M0

/-- `1RB1RE_1LC1LB_0RD0LC_1LE---_0RA1RA` -/
def wtP2 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨4, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨1, 1, true⟩), ((2, 0), ⟨3, 0, false⟩), ((2, 1), ⟨2, 0, true⟩), ((3, 0), ⟨4, 1, true⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨0, 1, false⟩)]
def wtL2 : BAut := mkA 5 0x50505050105010503020100 0x4 0x100 0x1
def wtR2 : BAut := mkA 5 0x50501020102010403020100 0x20 0x0 0x1
def wtE2 : List (List ℕ) := [[528, 262672, 263696, 265744, 266768, 1051152, 1312272, 1314320, 1315344, 1574416, 1576464, 1577488, 2098704, 2100752], [524800, 525824, 526880, 527872, 528896, 786976, 788000, 789056, 790048, 791072, 1051104, 1313280, 2097664, 2098656, 2099712, 2100704, 2101792, 2359808, 2360832, 2361888, 2362880, 2363904], [544, 1568, 2624, 3616, 4640, 262688, 263680, 264736, 265728, 266752, 788000, 790048, 1312256, 1314304, 1315328, 1574400, 1576448, 1577472], [512, 1568, 2560, 3616, 4640, 262656, 263680, 264736, 265728, 266752, 788000, 790048, 1312256, 1314304, 1315328], []]
set_option maxHeartbeats 0 in
def wtK2 : PLift (fast wtL2 wtR2 wtE2 wtP2 = true) := ⟨by decide +kernel⟩
theorem wt2_invariant {M : MachineOf 5} (hm : Matches M wtP2) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK2.down hm M0

/-- `1RB1RE_1LC1LB_0RD0LC_1RE---_0RA1RA` -/
def wtP3 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨4, 1, false⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨1, 1, true⟩), ((2, 0), ⟨3, 0, false⟩), ((2, 1), ⟨2, 0, true⟩), ((3, 0), ⟨4, 1, false⟩), ((4, 0), ⟨0, 0, false⟩), ((4, 1), ⟨0, 1, false⟩)]
def wtL3 : BAut := mkA 5 0x50505050105010503020100 0x4 0x100 0x1
def wtR3 : BAut := mkA 5 0x50505020105010403020100 0x4 0x10100 0x1
def wtE3 : List (List ℕ) := [[528, 1051119, 1312272, 1315311, 1574416, 1577455], [524816, 526864, 527888, 786993, 789041, 790065, 1051086, 1313263, 2099695, 2359824, 2361872, 2362896], [1585, 4624, 788017, 1312272, 1315311, 1574416, 1577455], [528, 1585, 4624, 263696, 788017, 1312272, 1315311], []]
set_option maxHeartbeats 0 in
def wtK3 : PLift (fast wtL3 wtR3 wtE3 wtP3 = true) := ⟨by decide +kernel⟩
theorem wt3_invariant {M : MachineOf 5} (hm : Matches M wtP3) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK3.down hm M0

/-- `1RB1LC_1LB1RA_0LE0LD_0RA1RD_---0LC` -/
def wtP4 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨2, 1, true⟩), ((1, 0), ⟨1, 1, true⟩), ((1, 1), ⟨0, 1, false⟩), ((2, 0), ⟨4, 0, true⟩), ((2, 1), ⟨3, 0, true⟩), ((3, 0), ⟨0, 0, false⟩), ((3, 1), ⟨3, 1, false⟩), ((4, 1), ⟨2, 0, true⟩)]
def wtL4 : BAut := mkA 4 0x4040104010302030100 0x10 0x0 0x1
def wtR4 : BAut := mkA 4 0x4040102010301020100 0x88 0x0 0x1
def wtE4 : List (List ℕ) := [[528, 1552, 3600, 787984, 1312272, 1314320, 1575440], [262672, 263729, 264720, 265777, 524816, 525873, 526864, 527921, 786960, 788017, 789008, 790065, 1050161, 1052209, 1312305, 1314353, 1574449, 1575440, 1576497, 1837584, 2361872], [528, 1552, 2609, 3600, 262705, 263762, 264753, 265810, 787984, 1050128, 1052176, 1312272, 1314320, 1574416, 1575407, 1576464, 1837617, 2361905], [1552, 2609, 3600, 262705, 263762, 264753, 265810, 787984, 1312272, 1314320, 1837617, 2361905]]
set_option maxHeartbeats 0 in
def wtK4 : PLift (fast wtL4 wtR4 wtE4 wtP4 = true) := ⟨by decide +kernel⟩
theorem wt4_invariant {M : MachineOf 5} (hm : Matches M wtP4) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK4.down hm M0

/-- `1RB1LC_1LC1RA_0LE0LD_0RA1RD_---0LC` -/
def wtP5 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨2, 1, true⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨0, 1, false⟩), ((2, 0), ⟨4, 0, true⟩), ((2, 1), ⟨3, 0, true⟩), ((3, 0), ⟨0, 0, false⟩), ((3, 1), ⟨3, 1, false⟩), ((4, 1), ⟨2, 0, true⟩)]
def wtL5 : BAut := mkA 4 0x4040104010302030100 0x10 0x0 0x1
def wtR5 : BAut := mkA 3 0x303010101020100 0x8 0x0 0x1
def wtE5 : List (List ℕ) := [[528, 1552, 1312272, 1575440], [524816, 525873, 526864, 786960, 788017, 789008, 1050161, 1312305, 1574449, 1575440, 1837584, 2361872], [528, 1552, 2609, 262705, 263762, 264753, 1050128, 1312272, 1574416, 1575407, 1837617, 2361905], [1552, 2609, 262705, 263762, 264753, 1312272, 1837617, 2361905]]
set_option maxHeartbeats 0 in
def wtK5 : PLift (fast wtL5 wtR5 wtE5 wtP5 = true) := ⟨by decide +kernel⟩
theorem wt5_invariant {M : MachineOf 5} (hm : Matches M wtP5) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK5.down hm M0

/-- `1RB0LD_1RC0RA_0RD0RB_1LE---_1LB0LC` -/
def wtP6 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨3, 0, true⟩), ((1, 0), ⟨2, 1, false⟩), ((1, 1), ⟨0, 0, false⟩), ((2, 0), ⟨3, 0, false⟩), ((2, 1), ⟨1, 0, false⟩), ((3, 0), ⟨4, 1, true⟩), ((4, 0), ⟨1, 1, true⟩), ((4, 1), ⟨2, 0, true⟩)]
def wtL6 : BAut := mkA 112 0x707070707051707070707070707070707070707061687066656a7064636770627070707070703b60705d5c5e705b70707070333770576e6f7055546c7053526d70517070704570707017707070704e4f7049484a7047464b704523146168704241697040433f70705a5f703c3b60703a707070705658703635597034707070701e3270302f6b702e70707070081d702a70704c4d7027393d50253e243337702270702d31701f7070292b701c707026287019181a70172138441523141e327012112070701b2c70707070700c0b0d700a090e081d7007060f16057010130302040100 0x8020000000000000800000008000020028 0x3333111111111113333333222233333322002222222221111133333222222111111000000033322111000000002221110011111000001100 0x300000001fc03fc0c1f3
def wtR6 : BAut := mkA 182 0xb6b6b6b6b52ab4b68c8db2b69fa9b0b6b6b6aeafadb6b6b6abacaab69798a8b6b6b6a6a7a5b63e93b6b6a2a3b6b6b6b69fa9b6b69e9d9c3db6b69aa499b6b6b69798b6b69695949bb6b692b191b6b6b68f908eb6b6b63c848bb6b6b6898a88b6b6b6868785b6343583b6b6b6818280b66a777eb6b6b67c7d7bb6b6b6797a78b6626376b6b6b6747573b6575871b621b61b5eb6b66d6eb6b6b6b66a77b6b66968671ab6b6657264b6b6b66263b6b661605f66b6b65d705cb6b6b65a5b59b6b6b6194f56b6b6b6545553b6b6b6515250b611124eb6b6b64c4d4bb60cb6b6b6484947b6b6b6454644b6a1b6a04241b68c8d3f403e93b6b63c84b6b63b3a393db6b6377f36b6b6b63435b6b633323138b6b62fb32eb6b6b62c2d2bb6b6b6b6b6286f27b6b6b6252624b6b6b6222321b66cb66b1f1eb657581c1d1b5eb6b6194fb6b61817161ab6b6144a13b6b6b61112b6b6100fb6b60d430cb6292a0a0b0930b6b607200e1506050408b6b602030100 0x4000400040000000000000000010001000100000000000000004010001000000000010040000010440 0x11144333333332222244443333322222222444444433333333222224444444433333220222244444333333332222222111111110000011111114444443333322222222111111100000000022222211111000000011111100000000 0x3800000000000000008000007ffff80000ffff03ffffff
def wtE6 : List (List ℕ) := [[528, 271855, 299536, 335343, 531984, 538095, 555470, 565776, 797167, 824848, 860655, 1054224, 1342926, 1577488, 1584623, 1612304, 1648111, 2103824, 2109935, 2137616, 2363920], [524816, 545296, 572911, 789008, 1317392, 1323503, 1340878, 1351184, 1378700, 1576464, 2106863, 2134544, 2170351, 2390478], [550416, 581103, 815599, 1049137, 1330737, 1358352, 1603055, 2098737, 2426285], [290287, 805425, 833040, 1072656, 1573425, 2122256, 2152943, 2185744], [263696, 552398, 591244, 791056, 798191, 821776, 825872, 857583, 861679, 1581551, 1609232, 1645039, 2117136, 2144751], [9711, 37392, 73199, 265744, 296464, 332271, 804368, 831983, 1591824, 1619439], [795119, 822800, 858607, 1064464, 2114064, 2141679, 2177552], [3600, 34320, 70127, 828911, 864784, 972271, 1587728, 1616367, 1652240, 2374160], [525840, 793104, 819728, 855535, 900624, 1060335, 1578512, 2107887, 2174480, 2281967], [1311281, 2101809], [524849, 789041, 1576497], [1049137, 2098737], [1573425], [263729], [6672, 12783, 40464, 266768, 807440, 835055, 1582575, 1649168, 1756655, 2369007], [279056, 306671, 342544], [16945, 44560, 80433, 840175, 872976, 1595920, 1627631, 1660432, 2382352], [801329, 829968, 865841, 1100271, 1594896, 2149871, 2182672, 2231791], [10768, 77361, 184848, 267825, 869904, 919023, 1623535, 1657360, 1706479, 2409967], [586223, 620048, 687599, 851406, 1335857, 1342893, 1366544, 1399345, 1638862, 2125328], [326094, 555437, 809521, 841232, 874033, 892465, 898576, 914993, 942608, 1108463, 1209839, 1600016, 1686032, 2158063, 2191888, 2239983, 2259439, 2277871], [52752, 85553, 126513, 134672, 154128, 172560, 284209, 367153, 373264, 879120, 927215, 965103, 1631727, 1666576, 1714671, 1733103, 1752559, 2418159, 2519535], [1337806, 1376652, 1423822, 2131472, 2167279], [546287, 588172, 635342, 794128, 800239, 827920, 1606160, 1641967, 1687056], [1054224, 1342926, 1373580, 1478028, 2103824, 2109935, 2137616], [555470, 582061, 683437, 689548, 797167, 824848, 860655, 1577488, 1584623, 1612304, 1648111], [268816, 274927, 302608], [791056, 798191, 825872, 861679, 1581551, 2117136, 2144751], [9711, 37392, 73199, 265744, 804368, 831983, 1591824, 1619439], [272879, 339472, 446959], [796176, 862769, 970256, 1622511, 2179600, 2228719], [20017, 47632, 270864, 812560, 843247, 1654288, 1703407], [314863, 347664, 396783], [837136, 870961, 911921, 920080, 938512, 957968, 1630703, 1732079, 2188816, 2236911, 2274799], [82481, 123441, 131600, 169488, 311824, 413200, 876048, 924143, 962031, 1663504, 1711599, 1749487], [628240, 674287, 1371664, 1378700, 1405489, 1453584, 1473040, 1491472, 2161135, 2390478], [591244, 845328, 880177, 928272, 946704, 952815, 966160, 1635823, 1740271, 2200080, 2246127], [91697, 139792, 177680, 320016, 421392, 427503, 887312, 933359, 1674768, 1720815], [1098190, 1199566, 1340878, 1378700, 2106863, 2134544, 2170351], [552398, 591244, 821776, 857583, 1581551, 1609232, 1645039], [271855, 299536, 335343], [795119, 822800, 858607, 1064464, 2114064, 2141679, 2177552], [3600, 34320, 70127, 828911, 864784, 972271, 1587728, 1616367, 1652240, 2374160], [279056, 306671, 342544], [282128, 309743], [805425, 833040, 1072656, 2122256, 2152943, 2185744], [16945, 44560, 80433, 840175, 872976, 1595920, 1627631, 1660432, 2382352], [801329, 829968, 865841, 1100271, 1594896, 2149871, 2182672, 2231791], [10768, 77361, 184848, 267825, 869904, 919023, 1623535, 1657360, 1706479, 2409967], [287248, 317935, 350736], [344592, 393711], [867889, 908849, 917008, 954896, 1078800, 2126352, 2213392, 2233839, 2271727], [25137, 55824, 88625, 108081, 129585, 157200, 848367, 882192, 949743, 1601040, 1688080, 1708527, 1746415, 2387472], [809521, 841232, 874033, 892465, 914993, 942608, 1108463, 1209839, 1600016, 2158063, 2191888, 2239983, 2259439, 2277871], [52752, 85553, 126513, 134672, 154128, 172560, 284209, 367153, 879120, 927215, 965103, 1631727, 1666576, 1714671, 1733103, 1752559, 2418159, 2519535], [291344, 378384, 398831, 436719], [353808, 401903, 439791], [877105, 925200, 963088, 1147408, 2197008, 2218512, 2243055], [29233, 116273, 136720, 174608, 905744, 930287, 1670672, 1693200, 1717743, 2457104], [814641, 901681, 922128, 960016, 1114607, 1669648, 2162159, 2215440, 2279919], [60944, 94769, 142864, 162320, 180752, 289329, 375345, 890384, 936431, 1636847, 1690128, 1754607, 2423279], [362000, 383504, 408047], [633360, 682479, 815599, 1413681, 1459728, 1603055, 2426285], [290287, 888369, 934416, 1155600, 2205200, 2226704, 2254319], [99889, 121393, 145936, 913936, 941551, 1678864, 1701392, 1729007, 2465296], [884273, 906801, 931344, 1201647, 1677840, 2223632, 2251247, 2269679], [65040, 118321, 182800, 358961, 910864, 956911, 1698320, 1724911, 1744367, 2511343], [586223, 620048, 687599, 851406, 1342893, 1418801, 1440305, 1467920, 1638862, 2125328], [1340845, 2208272], [552365, 896528, 1605136], [1337773, 1423789, 2128400], [629198, 635309, 815632, 1603088], [1145327, 1342893, 2125328], [555437, 898576, 1600016, 1686032], [290320], [293392], [1337806, 1376652, 1423822, 2131472, 2167279], [296464, 332271], [1340845, 2208272], [373264], [1376652, 2262511], [588172, 950767, 1640943], [1373580, 1478028, 2164207], [582061, 683437, 689548, 851439, 1638895], [1098190, 1199566, 1378700, 2161135], [591244, 952815, 1635823, 1740271], [837136, 870961, 911921, 920080, 938512, 957968, 1630703, 1732079, 2188816, 2236911, 2274799], [82481, 123441, 131600, 169488, 311824, 413200, 876048, 924143, 962031, 1663504, 1711599, 1749487], [353808, 401903, 439791], [323055, 356880, 404975, 424431, 442863], [845328, 880177, 928272, 946704, 966160, 1635823, 2200080, 2246127], [91697, 139792, 177680, 320016, 421392, 887312, 933359, 1674768, 1720815], [877105, 925200, 963088, 1147408, 2197008, 2218512, 2243055], [29233, 116273, 136720, 174608, 905744, 930287, 1670672, 1693200, 1717743, 2457104], [362000, 383504, 408047], [365072, 411119], [327151, 380432, 444911], [850448, 903729, 968208, 1723887, 2220560, 2266607], [102961, 149008, 325136, 429584, 895504, 944623, 1695248, 1741295], [888369, 934416, 1155600, 2205200, 2226704, 2254319], [99889, 121393, 145936, 913936, 941551, 1678864, 1701392, 1729007, 2465296], [884273, 906801, 931344, 1201647, 1677840, 2223632, 2251247, 2269679], [65040, 118321, 182800, 358961, 910864, 956911, 1698320, 1724911, 1744367, 2511343], [370192, 391696, 419311], [385552, 431599], [388624, 416239, 434671], [388624, 416239, 434671], [314863, 347664, 396783], [326127], [329199], [1376652, 2262511], [427503]]
set_option maxHeartbeats 0 in
def wtK6 : PLift (fast wtL6 wtR6 wtE6 wtP6 = true) := ⟨by decide +kernel⟩
theorem wt6_invariant {M : MachineOf 5} (hm : Matches M wtP6) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK6.down hm M0

/-- `1RB0RC_1LC0LE_0LD0LB_1RA---_1LB0RD` -/
def wtP7 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨2, 0, false⟩), ((1, 0), ⟨2, 1, true⟩), ((1, 1), ⟨4, 0, true⟩), ((2, 0), ⟨3, 0, true⟩), ((2, 1), ⟨1, 0, true⟩), ((3, 0), ⟨0, 1, false⟩), ((4, 0), ⟨1, 1, true⟩), ((4, 1), ⟨3, 0, false⟩)]
def wtL7 : BAut := mkA 65 0x4141343540411e1041413d3e414141413a3f394141413738364141411c2c334141413132304141412e2f2d4114152b414141292a2841090a2641020324413c413b22214134351f201e1041411c2c41411b1a191d4141172716414141141541411312111841410f250e4141410c0d0b414141414108230741090a05060410414102030100 0x10000000000000000401000100000040 0x33333333333332222222211111000033333322222111111110000000000000000 0x780000ffff
def wtR7 : BAut := mkA 79 0x4f4f4f4f4f4f3d414f4c4f4f4f4f4f4f4f4f3a1e46474f4544484f434f4f4b4d4f403f4e4f3e3d414f3c183b4f4f4f4f32394f37364a4f3534384f334f4f4f4f4f4f1b314f2e2d2f4f2c4f4f4f4f13174f284f4f4f4f4f4f03494f2322244f213239421f3a1e2b304f1c1b314f1a1d194f4f27294f16152a4f1413174f1218114f4f4f4f060f4f4f4f0c0b0d0a264f09080e4f07060f20254f04030510020100 0x200000200000000000000802000200200008 0x1111303333333111111113333333322222221111000000033322222111111110001100000000000 0x2000000007f0000e7ff
def wtE7 : List (List ℕ) := [[528, 526864, 535056, 795152, 1052176, 1060335, 1312272, 1577488, 1585647, 2106896], [3600, 11759, 524816, 2104848, 2364944, 2373136, 2434576], [789008, 797200, 822800], [793104, 1575440, 1583632, 1609232, 2382319], [1552, 35344, 271888, 808431, 1582608, 2102800, 2110992, 2359824, 2396688], [8720, 786960, 820752, 2118127, 2374160], [789008, 797200, 1057296, 1573392, 1607184], [528, 33296, 1312272, 2106896, 2397712], [524816, 791056], [794128], [806383, 1580560], [6672, 2116079, 2138607, 2375184], [792080, 800272], [804335, 826863, 1578512, 1586704], [2576, 10768, 1327599, 2120175, 2398736], [525840, 796176], [1083953, 1120817, 1594896, 1637904, 2388463], [283152, 326160, 814575, 1593872, 1636880], [1068560, 1111568], [19984, 62992, 2124271, 2144751, 2383376, 2426384], [805392, 827920, 848400, 864784], [812527, 833007, 1591824, 1614352, 1634832, 1651216], [17936, 40464, 60944, 77328, 1335791, 2142703, 2401808, 2438672], [541200, 584208, 809488, 852496], [558674, 595538, 1601040, 2391535, 2416111], [289296, 309776, 817647, 842223, 1600016, 1620496], [1074704, 1095184], [26128, 46608, 1340911, 2151919, 2407952], [549392, 832016], [1344115, 1380979, 1604112, 1628688, 2425327], [30224, 72208, 316944, 529011, 593523, 851439, 1627664, 2385457, 2432528], [53776, 811569, 857616, 2161135, 2417168], [1102352, 1314419, 1378931, 1598001, 1644048], [70160, 279122, 322130, 526963, 555635, 560755, 2433552], [1312371, 1341043, 1346163, 1383027, 1642000], [795152, 1577488], [3600, 2104848, 2364944, 2373136, 2434576], [808431, 1582608], [8720, 2118127, 2374160], [830959, 1595920, 1638928], [22032, 65040, 2126319, 2402832, 2439696], [807440, 850448], [814575, 1593872, 1636880], [19984, 62992, 2124271, 2144751, 2383376, 2426384], [840175, 1618448], [44560, 2149871, 2408976], [815632], [838127, 1602064], [28176, 2129391, 2153967, 2410000], [813584, 834064], [817647, 842223, 1600016, 1620496], [26128, 46608, 1340911, 2151919, 2407952], [839184], [849391, 1625616], [51728, 2159087, 2175471, 2418192], [818704, 843280], [847343, 863727, 1605136, 1629712], [31248, 55824, 1370607, 2163183, 2435600], [554512, 596496, 841232], [855568], [68112, 558707, 595571, 2391568], [817680], [1344115, 1380979, 1604112, 2425327], [851439, 1627664], [53776, 2161135, 2417168]]
set_option maxHeartbeats 0 in
def wtK7 : PLift (fast wtL7 wtR7 wtE7 wtP7 = true) := ⟨by decide +kernel⟩
theorem wt7_invariant {M : MachineOf 5} (hm : Matches M wtP7) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK7.down hm M0

/-- `1RB0RE_0RC0RA_1LD---_1LA0LB_1RA0LC` -/
def wtP8 : Program 5 := [((0, 0), ⟨1, 1, false⟩), ((0, 1), ⟨4, 0, false⟩), ((1, 0), ⟨2, 0, false⟩), ((1, 1), ⟨0, 0, false⟩), ((2, 0), ⟨3, 1, true⟩), ((3, 0), ⟨0, 1, true⟩), ((3, 1), ⟨1, 0, true⟩), ((4, 0), ⟨0, 1, false⟩), ((4, 1), ⟨2, 0, true⟩)]
def wtL8 : BAut := mkA 96 0x606060606057606060605e5f605b5a5c6059585d605760606060603f60606060384e605060604f51604d60603034604a6060606060146060606053546043424460414045603f2011600d3d3c60604c526039384e60376060606049556033324b6031606060601b2f602d2c48602b60606060061a6027606046476024363a56223b213034601f60602a2e601c606026286019606023256016151760141e353e1220111b2f600f0e1d600d100c60601829606060080709061a6005040a13030b020100 0x8800000000000020000000200802008 0x333333333322233333332221002222222221133333222222111111000000033322111000000002221111100110000000 0xc0000003f807f8067f
def wtR8 : BAut := mkA 115 0x737329732073357373736f706e733f7373736b6c6a737373686967735d7373736465637373736162607373735e5f5d731b7373735a5b597350155773737355565473737352537373424912134e4f0f3173734c4b4a4d7373485c477373734546737344434249737340663f7373733d3e3c7373737373396d3873737336373573737333343273737330722f7373732d2e2c7373732a2b29737373277126737373242523737373212273731f581e7373731c1d1b737373191a187373735173501514733a3b1213114173730f3173730e0d0c1073730a2809737373207307080506040b161702030100 0x4404000400000000000000000000000100400040 0x11112222222333333333300002222222232211113333333322222221111111110000000000000000000000000002222221111100000000000 0x600000f0000000001ffffffc007ff
def wtE8 : List (List ℕ) := [[528, 5648, 20942, 32272, 40464, 89550, 264720, 291344, 299536, 808398, 1052176, 1078800, 1086992, 1577488, 1604112, 1612304, 2360848, 2387472, 2395664], [10768, 29200, 49680, 524816, 791056, 793104, 806350, 817680, 825872, 874958, 902672, 1574416, 1601040, 1609232, 1855950, 1924558], [4624, 17870, 39440, 80334, 86478, 265744, 288272, 292368, 296464, 300560, 354832, 1049104, 1075728, 1083920, 1142288, 1582608, 1601040, 1621520], [269840, 288272, 308752, 354832, 1057296, 1075728, 1096208, 1142288, 2098704, 2125328, 2133520, 2384400, 2392592, 2450960], [262672, 289296, 297488, 355856, 530960, 1578512, 1597968, 1618448, 1664528], [285200, 294416, 305680, 1053200, 1072656, 1093136, 1139216, 1839632, 2097680, 2122256, 2130448, 2188816], [528, 264720, 268816, 286224, 352784, 378384, 527888, 1052176, 1575440, 1604112, 1615376], [524849, 1574449], [1049137], [272912, 291344, 311824, 1050128, 1078800, 1090064, 1165840, 1836560, 2099728, 2101776, 2128400, 2136592, 2360848], [2364944, 2384400, 2404880, 2450960], [15888, 26144, 58896, 92704, 281071, 349679, 796209, 814641, 835121, 1068527, 1137135, 1839648, 1874464], [270897, 289329, 309809, 355889, 538128, 601616, 1587728, 1597984, 1630736, 1651216, 1664544, 2377199, 2439663, 2445807], [285216, 294432, 317968, 1061392, 1072672, 1105424, 1124880, 1139232, 1847824, 1911312, 2102833, 2122272, 2142769, 2167345, 2188832, 2196017], [266801, 286240, 306737, 330289, 352800, 359985, 527904, 1060368, 1123856, 1575456, 1604128, 1627664], [291360, 314896, 376336, 1050144, 1078816, 1102352, 1163792, 1836576, 2099744, 2128416, 2139697, 2192945, 2362929, 2426417, 2440753], [23104, 32320, 66064, 264768, 299584, 801329, 808365, 811584, 844337, 864817, 878144, 1052224, 1087040, 1590800, 1653264, 1659408], [20909, 89517, 274993, 286272, 319025, 338481, 346640, 352832, 527936, 1065488, 1127952, 1134096, 1575488, 1604160, 1637904, 2360896, 2395712], [291392, 325136, 372240, 1050176, 1078848, 1112592, 1159696, 1836608, 2099776, 2128448, 2151985, 2371121, 2434609, 2442768], [790032, 803278, 824848, 865742, 871886, 1597968, 1606160, 1664528], [1552, 11759, 36368, 75247, 83406, 267792, 285200, 294416, 302608, 1055248, 1072656, 1139216, 1164816], [527888, 786960, 808398, 821776, 1575440, 1577488, 1604112, 1612304], [528, 20942, 33296, 89550, 264720, 291344, 299536, 1050128, 1052176, 1078800, 1086992], [2361872, 2363920, 2390544, 2398736], [263696, 265744, 292368, 300560, 1049104, 1582608, 1601040, 1621520], [269840, 288272, 308752, 354832, 1057296, 1075728, 1096208, 1142288, 2098704, 2125328, 2133520, 2359824], [2361872, 2390544, 2401808], [263712, 292384, 303665, 356913, 366129, 379441, 1049120, 1601056, 1624592, 1686032], [278032, 288288, 321040, 354848, 1075744, 1099280, 1142304, 1160720, 2106929, 2125344, 2145841, 2170417, 2199089, 2359840], [2361888, 2390560, 2414096], [263744, 292416, 315953, 377393, 1049152, 1601088, 1634832, 1681936], [288320, 322064, 354880, 369168, 1075776, 1109520, 1142336, 1156624, 2125376, 2148913, 2210353, 2359872], [29280, 74256, 102928, 789088, 793184, 817760, 851505, 902752, 1574496, 1609312, 1855950, 1924558], [4704, 39520, 263776, 292448, 296544, 326193, 373297, 1049184, 1084000, 1601120, 1646096, 1674768], [288352, 333328, 354912, 362000, 1075808, 1120784, 1142368, 1149456, 2125408, 2159153, 2206257, 2359904, 2392672], [524816, 793104, 806350, 874958, 902672, 1574416, 1601040, 1609232], [4624, 17870, 39440, 80334, 86478, 288272, 296464, 354832, 1049104, 1075728, 1083920, 1142288], [2360848, 2387472, 2395664], [262672, 289296, 297488, 355856, 530960, 1578512, 1597968, 1618448, 1664528], [285200, 294416, 305680, 1053200, 1072656, 1093136, 1139216, 1839632, 2097680, 2122256, 2130448, 2188816], [2364944, 2384400, 2404880, 2450960], [2369040, 2387472, 2407952], [270897, 289312, 309809, 334385, 355872, 363057, 538128, 601616, 1587728, 1597984, 1630736, 1651216, 1664544], [285216, 294432, 317968, 1061392, 1072672, 1105424, 1124880, 1139232, 1847824, 1911312, 2102833, 2122272, 2142769, 2167345, 2188832, 2196017], [266801, 286240, 306737, 330289, 352800, 359985, 527904, 1060368, 1123856, 1575456, 1604128, 1627664], [291360, 314896, 376336, 1050144, 1078816, 1102352, 1163792, 1836576, 2099744, 2128416, 2139697, 2192945, 2362929, 2426417, 2440753], [2374160, 2384416, 2417168, 2437648, 2450976], [2387488, 2411024, 2472464], [289344, 312881, 355904, 374321, 544272, 1591824, 1598016, 1664576, 1678864], [285248, 294464, 328208, 1066512, 1072704, 1128976, 1139264, 1153552, 1852944, 1915408, 2112049, 2122304, 2155057, 2175537, 2188864], [274993, 286272, 319025, 338481, 352832, 527936, 1065488, 1127952, 1575488, 1604160, 1637904], [291392, 325136, 372240, 1050176, 1078848, 1112592, 1159696, 1836608, 2099776, 2128448, 2151985, 2371121, 2434609], [2378256, 2384448, 2451008, 2465296], [2387520, 2421264, 2468368], [289376, 323121, 355936, 370225, 593424, 1598048, 1643024, 1664608, 1671696], [285280, 294496, 358928, 1072736, 1116688, 1139296, 1146384, 1903120, 2116145, 2122336, 2188896, 2203185], [280113, 286304, 342577, 352864, 367153, 527968, 1115664, 1130000, 1575520, 1604192, 1668624], [291424, 336400, 365072, 1050208, 1078880, 1143312, 1152528, 1836640, 2099808, 2128480, 2162225, 2376241, 2438705], [2384480, 2429456, 2451040, 2458128], [15888, 26144, 58896, 92704, 281071, 349679, 814720, 859697, 888369, 1068527, 1137135, 1839648, 1874464], [289408, 334385, 355968, 363057, 538128, 601616, 1587728, 1597984, 1630736, 1651216, 1664544, 2377199, 2439663, 2445807], [23104, 32320, 66064, 264768, 299584, 801329, 808365, 811584, 844337, 864817, 878144, 1052224, 1087040, 1590800, 1653264, 1659408], [806317, 874925, 1656336], [17837, 80301, 86445, 344592, 1070608], [803245, 865709, 871853, 1593872, 1662480], [11726, 75214, 83373, 281104, 349712, 1068560, 1137168], [591343, 605679, 808365, 1590800, 1653264, 1659408], [20909, 89517, 346640, 1065488, 1127952, 1134096], [2377232, 2439696, 2445840], [2380304, 2448912], [790032, 803278, 824848, 865742, 871886, 1597968, 1606160, 1664528], [2384400, 2392592, 2450960], [2361888, 2390560, 2414096], [263744, 292416, 315953, 377393, 1049152, 1601088, 1634832, 1681936], [288320, 322064, 354880, 369168, 1075776, 1109520, 1142336, 1156624, 2125376, 2148913, 2210353, 2359872], [2361920, 2390592, 2424336], [263776, 292448, 326193, 373297, 1049184, 1601120, 1646096, 1674768], [288352, 333328, 354912, 362000, 1075808, 1120784, 1142368, 1149456, 2125408, 2159153, 2206257, 2359904], [2361952, 2390624, 2455056], [289376, 323121, 355936, 370225, 593424, 1598048, 1643024, 1664608, 1671696], [285280, 294496, 358928, 1072736, 1116688, 1139296, 1146384, 1903120, 2116145, 2122336, 2188896, 2203185], [2384480, 2429456, 2451040, 2458128], [2387552, 2432528, 2461200], [806317, 874925, 1656336], [2442768], [2387520, 2421264, 2468368], [790112, 824928, 1606240], [1632, 36448, 267872, 302688, 1055328, 1164896], [787040, 821856, 1577568, 1612384], [608, 33376, 264800, 299616, 1052256, 1087072], [524896, 793184, 902752, 1574496, 1609312], [4704, 39520, 296544, 1049184, 1084000], [2360928, 2395744], [2364000, 2398816], [790112, 824928, 1606240], [2392672]]
set_option maxHeartbeats 0 in
def wtK8 : PLift (fast wtL8 wtR8 wtE8 wtP8 = true) := ⟨by decide +kernel⟩
theorem wt8_invariant {M : MachineOf 5} (hm : Matches M wtP8) (M0 : ZFCModel) : HasNonHaltingInvariant M0 M := fast_invariant wtK8.down hm M0
end C14W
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

theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H4_R1.H3 := by
  rintro P ⟨c, hc, h⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wfarA_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wfarB_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wfarC_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wfarD_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wfarE_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wfarF_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wfarG_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wfarH_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt0_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt1_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt2_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt3_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt4_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt5_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt6_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt7_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
  · exact BeaverBound.provable_of_invariant P fun M0 => C14W.wt8_invariant (BeaverBound.matches_code (by decide +kernel) h) M0
