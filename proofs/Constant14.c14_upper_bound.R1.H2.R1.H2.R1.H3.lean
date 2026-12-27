import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1

-- One-sided LK lemmas through provable_mp adapted from @Narden91’s
-- Constant14.c14_upper_bound.R1.H2.R1, based on @tkaiman’s c14_le_432.R1.
section
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace SentenceMap
noncomputable section
variable {L : FFL.FirstOrder.Language}

lemma rewFunc {ξ₁ ξ₂ : Type*} {n₁ n₂ k : ℕ} (ω : Rew L ξ₁ n₁ ξ₂ n₂) (f : L.Func k)
    (v : Fin k → Semiterm L ξ₁ n₁) : ω (Semiterm.func f v) = Semiterm.func f (fun i => ω (v i)) :=
  ω.func'' f v

/-- Composition of rewritings, from any source variable type into `ℕ`. -/
lemma rewComp {ξ : Type*} {n₁ n₂ n₃ : ℕ} (ω₂ : SyntacticRew L n₂ n₃) (ω₁ : Rew L ξ n₁ ℕ n₂)
    (φ : Semiformula L ξ n₁) : ω₂ ▹ ω₁ ▹ φ = ω₂.comp ω₁ ▹ φ := by
  have hq : ∀ {m₁ m₂ m₃ : ℕ} (τ₂ : SyntacticRew L m₂ m₃) (τ₁ : Rew L ξ m₁ ℕ m₂),
      τ₂.q.comp τ₁.q = (τ₂.comp τ₁).q := by
    intro m₁ m₂ m₃ τ₂ τ₁
    have hb : ∀ {k₁ k₂ : ℕ} (σ : SyntacticRew L k₁ k₂) (s : Semiterm L ℕ k₁),
        σ.q (Rew.bShift s) = Rew.bShift (σ s) := by
      intro k₁ k₂ σ s
      induction s with
      | func f v ih => simp only [rewFunc, ih]
      | _ => rfl
    apply DFunLike.coe_injective
    funext t
    induction t with
    | bvar x =>
      cases x using Fin.cases with
      | zero => rfl
      | succ i => exact hb τ₂ (τ₁ #i)
    | fvar x => exact hb τ₂ (τ₁ &x)
    | func f v ih => simp only [rewFunc, ih]
  induction φ generalizing n₂ n₃ with
  | and φ₁ φ₂ ih₁ ih₂ =>
    change (ω₂ ▹ ω₁ ▹ φ₁) ⋏ (ω₂ ▹ ω₁ ▹ φ₂) = (ω₂.comp ω₁ ▹ φ₁) ⋏ (ω₂.comp ω₁ ▹ φ₂)
    rw [ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    change (ω₂ ▹ ω₁ ▹ φ₁) ⋎ (ω₂ ▹ ω₁ ▹ φ₂) = (ω₂.comp ω₁ ▹ φ₁) ⋎ (ω₂.comp ω₁ ▹ φ₂)
    rw [ih₁, ih₂]
  | all φ ih =>
    change ∀¹ (ω₂.q ▹ ω₁.q ▹ φ) = ∀¹ ((ω₂.comp ω₁).q ▹ φ)
    rw [ih, hq]
  | exs φ ih =>
    change ∃¹ (ω₂.q ▹ ω₁.q ▹ φ) = ∃¹ ((ω₂.comp ω₁).q ▹ φ)
    rw [ih, hq]
  | _ => rfl

lemma substFree (φ : Semiproposition L 1) : (Rew.shift.q ▹ φ)/[&0] = φ.free := by
  have heq : (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0)).comp (Rew.shift (L := L) (n := 0)).q =
      Rew.free (L := L) (n := 0) := by
    apply DFunLike.coe_injective
    funext t
    induction t with
    | bvar x => fin_cases x; rfl
    | fvar m => rfl
    | func f v ih => simp only [rewFunc, ih]
  change Rew.subst _ ▹ Rew.shift.q ▹ φ = Rew.free ▹ φ
  rw [rewComp, heq]

/- ## One-sided sequent calculus: contraction with an automatic subset proof, and derived rules -/

def ctr {Δ Γ : Sequent L} (d : Derivation Δ) (h : Δ ⊆ Γ := by
    intro x; simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton, Multiset.map_add,
      Multiset.map_singleton] <;> tauto) : Derivation Γ :=
  d.contraction h

def swp {a b : Proposition L} (d : Derivation ⦃a, b⦄) : Derivation ⦃b, a⦄ := ctr d

def andOr {a a' b b' : Proposition L} (d : Derivation ⦃a, a'⦄) (e : Derivation ⦃b, b'⦄) :
    Derivation ⦃a ⋏ b, a' ⋎ b'⦄ :=
  .or (ctr (.and (ctr d) (ctr e) : Derivation (⦃a', b'⦄ + ⦃a ⋏ b⦄)))

def quant {ξ : Type*} {n : ℕ} (ω : Rew L ξ n ℕ 0) (a b : Semiformula L ξ (n + 1))
    (d : Derivation ⦃Rew.free.comp ω.q ▹ a, Rew.free.comp ω.q ▹ b⦄) :
    Derivation ⦃∀¹ (ω.q ▹ a), ∃¹ (ω.q ▹ b)⦄ := by
  rw [← rewComp, ← rewComp] at d
  refine swp (.all ?_)
  change Derivation (⦃∃¹ (Rew.shift.q ▹ ω.q ▹ b)⦄ + _)
  refine swp (.exs (t := &0) ?_)
  rw [substFree]
  exact d

/-- Excluded middle for every rewriting `ω ▹ φ` of a semiformula into a proposition. -/
def em {ξ : Type*} {n : ℕ} (φ : Semiformula L ξ n) (ω : Rew L ξ n ℕ 0) :
    Derivation ⦃ω ▹ φ, ω ▹ ∼φ⦄ := by
  induction φ with
  | verum => exact .contraction .verum Multiset.subset_add_left
  | falsum => exact swp (.contraction .verum Multiset.subset_add_left)
  | rel r v => exact .identity r _
  | nrel r v => exact swp (.identity r _)
  | and a b iha ihb | or a b iha ihb =>
    first | exact andOr (iha ω) (ihb ω) | exact swp (andOr (swp (iha ω)) (swp (ihb ω)))
  | all a ih | exs a ih =>
    first | exact quant ω a (∼a) (ih _) | exact swp (quant ω (∼a) a (swp (ih _)))

/- ## Hilbert-style facts for theories of set theory -/

lemma embNeg (φ : SetTheorySentence) :
    (Rewriting.emb (∼φ) : Proposition ℒₛₑₜ) = ∼(Rewriting.emb φ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : SetTheorySentence →ˡᶜ Proposition ℒₛₑₜ).map_neg' φ

lemma negAdd (A B : Multiset SetTheorySentence) : ∼(A + B) = ∼A + ∼B := Multiset.map_add _ _ _

def embEm (φ : SetTheorySentence) : Derivation ⦃Rewriting.emb φ, Rewriting.emb (∼φ)⦄ :=
  em φ Rew.emb

def raw {σ : SetTheorySentence} {A : Multiset SetTheorySentence}
    (d : OneSidedLK.Pullback Derivation Rewriting.emb (⦃σ⦄ + ∼A)) :
    Derivation ((∼A).map (Rewriting.emb : SetTheorySentence →ˡᶜ Proposition ℒₛₑₜ) +
      ⦃Rewriting.emb σ⦄) :=
  ctr d

lemma prov {T : SetTheory} {σ : SetTheorySentence} (A : Multiset SetTheorySentence)
    (hA : ∀ ψ ∈ A, ψ ∈ T) (d : Derivation ((∼A).map (Rewriting.emb : SetTheorySentence →ˡᶜ
      Proposition ℒₛₑₜ) + ⦃Rewriting.emb σ⦄)) : Entailment.Provable T σ :=
  ⟨⟨A, hA, ctr d⟩⟩

def impI {Γ : Sequent ℒₛₑₜ} {φ ψ : SetTheorySentence}
    (d : Derivation (Γ + ⦃Rewriting.emb (∼φ)⦄ + ⦃Rewriting.emb ψ⦄)) :
    Derivation (Γ + ⦃Rewriting.emb (φ 🡒 ψ)⦄) :=
  .or (ctr d : Derivation (Γ + ⦃Rewriting.emb (∼φ), Rewriting.emb ψ⦄))

def ecut {Γ Δ : Sequent ℒₛₑₜ} {χ : SetTheorySentence} (d : Derivation (Γ + ⦃Rewriting.emb χ⦄))
    (e : Derivation (Δ + ⦃Rewriting.emb (∼χ)⦄)) : Derivation (Γ + Δ) :=
  .cut d (by rw [← embNeg]; exact e)

def mpD {Γ Δ : Sequent ℒₛₑₜ} {φ ψ : SetTheorySentence}
    (d : Derivation (Γ + ⦃Rewriting.emb (φ 🡒 ψ)⦄)) (e : Derivation (Δ + ⦃Rewriting.emb φ⦄)) :
    Derivation (Γ + (Δ + ⦃Rewriting.emb ψ⦄)) :=
  ecut d (.and (φ := Rewriting.emb (∼∼φ)) (ψ := Rewriting.emb (∼ψ))
    (ctr (ecut e (swp (embEm (∼φ))))) (ctr (embEm ψ)))

lemma mp {T : SetTheory} {φ ψ : SetTheorySentence} (h₁ : Entailment.Provable T (φ 🡒 ψ))
    (h₂ : Entailment.Provable T φ) : Entailment.Provable T ψ :=
  let ⟨⟨A, hA, d⟩⟩ := h₁
  let ⟨⟨B, hB, e⟩⟩ := h₂
  prov (A + B) (fun x hx => (Multiset.mem_add.1 hx).elim (hA x) (hB x))
    (by rw [negAdd]; exact ctr (mpD (raw d) (raw e)))

lemma weaker {T : SetTheory} (φ : SetTheorySentence) {ψ : SetTheorySentence}
    (h : Entailment.Provable T ψ) : Entailment.Provable T (φ 🡒 ψ) :=
  let ⟨⟨A, hA, d⟩⟩ := h
  prov A hA (impI (ctr d))

lemma reflexive (T : SetTheory) (φ : SetTheorySentence) : Entailment.Provable T (φ 🡒 φ) :=
  prov 0 (by simp) (impI (ctr (embEm φ)))

lemma first (T : SetTheory) (φ ψ : SetTheorySentence) : Entailment.Provable T (φ 🡒 (ψ 🡒 φ)) :=
  prov 0 (by simp) (impI (impI (ctr (embEm φ))))

lemma self_iff (T : SetTheory) (φ : SetTheorySentence) : Entailment.Provable T (φ 🡘 φ) :=
  prov 0 (by simp) (.and (impI (ctr (embEm φ))) (impI (ctr (embEm φ))))

lemma explode {T : SetTheory} (h : Entailment.Provable T ⊥) (φ : SetTheorySentence) :
    Entailment.Provable T φ :=
  let ⟨⟨A, hA, d⟩⟩ := h
  prov A hA (ecut (raw d) (.contraction .verum Multiset.subset_add_right))

end
end SentenceMap

open SentenceMap

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1.H3 := by
  classical
  intro T A h
  by_cases hb : Entailment.Provable T ⊥
  · exact ⟨fun _ => A, fun _ _ => explode hb _, fun _ _ => explode hb _,
      fun _ => explode hb _, ⟨A, explode hb _⟩, explode hb _⟩
  -- This leaf asks for a sentence map, without a representability condition.
  -- Give provable sentences a fixed tautology, and all others the value A.
  let P := fun φ : SetTheorySentence => if Entailment.Provable T φ then A 🡒 A else A
  have hP (φ) (hp : Entailment.Provable T φ) : Entailment.Provable T (P φ) := by
    rw [show P φ = _ from if_pos hp]
    exact reflexive T A
  refine ⟨P, hP, ?_, ?_, ⟨∼A, ?_⟩, ?_⟩
  · intro φ ψ
    by_cases hψ : Entailment.Provable T ψ
    · exact weaker _ (weaker _ (hP ψ hψ))
    rw [show P ψ = A from if_neg hψ]
    by_cases hφ : Entailment.Provable T φ
    · rw [show P (φ 🡒 ψ) = A from if_neg fun hm => hψ (mp hm hφ)]
      exact first T A _
    rw [show P φ = A from if_neg hφ]
    exact weaker _ (reflexive T A)
  · intro φ
    by_cases hp : Entailment.Provable T (P φ)
    · exact weaker _ (hP _ hp)
    rw [show P (P φ) = A from if_neg hp, show P φ = A from if_neg fun hf => hp (hP φ hf)]
    exact reflexive T A
  · rw [show P (∼A) = A from if_neg (h hb)]
    exact self_iff T _
  · rw [show P ⊥ = A from if_neg hb]
    exact reflexive T _

end
