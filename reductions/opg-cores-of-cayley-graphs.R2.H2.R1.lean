import OMAReductions.R_opg_cores_of_cayley_graphs_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_opg_cores_of_cayley_graphs_R2_H2_R1

open OMA.S_opg_cores_of_cayley_graphs SimpleGraph
open scoped Classical

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    (∀ g : H →g H, Function.Bijective g) →
    ∀ (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W),
    (∀ a, p (i a) = a) →
    (∀ a b, H.Adj a b → ∀ x, H.Adj (p x) (p (x+(i a+i b)))) →
    (∀ w, 8 ≤ Fintype.card {z // p z = w}) →
    (∀ B : Submodule (ZMod 2) (Fin k → ZMod 2), Fintype.card W ≤ Fintype.card B →
      ∃ z ∈ B, ¬ ∃ a b, i a + i b = z) →
    (∀ L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2), ¬ Function.Surjective L →
      ∃ a b, H.Adj a b ∧ ∃ x ∈ LinearMap.range L, ¬ H.Adj (p x) (p (x + L (i a + i b)))) →
    (∀ o, ∃ a, a ≠ o ∧ ∃ g h : H →g H, g o = a ∧ g a = o ∧ h o = a ∧
      h a = o ∧ ∃ b, g b ≠ h b) →
    ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x)

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → ∀ (W : Type) [Fintype W] (H : SimpleGraph W),
    (∀ g : H →g H, Function.Bijective g) →
    ∀ (i : W → (Fin k → ZMod 2)) (p : (Fin k → ZMod 2) → W),
    (∀ a, p (i a) = a) →
    (∀ a b, H.Adj a b → ∀ x, H.Adj (p x) (p (x+(i a+i b)))) →
    (∀ w, 8 ≤ Fintype.card {z // p z = w}) →
    (∀ B : Submodule (ZMod 2) (Fin k → ZMod 2), Fintype.card W ≤ Fintype.card B →
      ∃ z ∈ B, ¬ ∃ a b, i a + i b = z) →
    (∀ L : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2), ¬ Function.Surjective L →
      ∃ a b, H.Adj a b ∧ ∃ x ∈ LinearMap.range L, ¬ H.Adj (p x) (p (x + L (i a + i b)))) →
    (∀ o, ∃ a, a ≠ o ∧ ∃ g h : H →g H, g o = a ∧ g a = o ∧ h o = a ∧
      h a = o ∧ ∃ b, g b ≠ h b) →
    ∃ (o : W) (g : W → (H →g H)), (∀ a, g a o = a) ∧ (∀ a, g a a = o) ∧
      ∀ a b x, g a (g b x) = g b (g a x)

theorem main : H1 → H2 → OMA.R_opg_cores_of_cayley_graphs_R2.H2 := by
  intro h1 h2 k
  by_cases h : k ≤ 300
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_opg_cores_of_cayley_graphs_R2_H2_R1
