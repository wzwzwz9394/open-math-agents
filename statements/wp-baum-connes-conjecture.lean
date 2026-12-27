import Mathlib.Algebra.Group.Hom.Defs

namespace OMA.S_wp_baum_connes_conjecture

/-- Exactness at the middle term of a sequence of additive group homomorphisms. -/
def ExactAt {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) : Prop :=
  ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b

/-- Short Five Lemma for assembly maps between exact sequences of abelian groups
(the core permanence mechanism for the Baum–Connes assembly map under group extensions). -/
theorem main :
    ∀ {A₁ B₁ C₁ A₂ B₂ C₂ : Type}
      [AddCommGroup A₁] [AddCommGroup B₁] [AddCommGroup C₁]
      [AddCommGroup A₂] [AddCommGroup B₂] [AddCommGroup C₂]
      (i₁ : A₁ →+ B₁) (p₁ : B₁ →+ C₁)
      (i₂ : A₂ →+ B₂) (p₂ : B₂ →+ C₂)
      (μA : A₁ →+ A₂) (μB : B₁ →+ B₂) (μC : C₁ →+ C₂),
      Function.Injective i₂ →
      ExactAt i₁ p₁ → ExactAt i₂ p₂ →
      Function.Surjective p₁ →
      (∀ a : A₁, μB (i₁ a) = i₂ (μA a)) →
      (∀ b : B₁, μC (p₁ b) = p₂ (μB b)) →
      Function.Bijective μA →
      Function.Bijective μC →
      Function.Bijective μB := by
  sorry

end OMA.S_wp_baum_connes_conjecture
