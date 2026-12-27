import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1

open Filter Asymptotics
open scoped Classical in
open scoped Classical in

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = 3) →
    (¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H) →
    (∀ x y : Fin n, x ≠ y →
      3 * (Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)).card ≤ 2 * n) →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
    (∀ e ∈ H, e.card = 3) →
    (¬ ∃ S : Finset (Fin n), S.card = 4 ∧ S.powersetCard 3 ⊆ H) →
    (∀ x y : Fin n, x ≠ y →
      3 * (Finset.univ.filter (fun z => ({x, y, z} : Finset (Fin n)) ∈ H)).card ≤ 2 * n) →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R2_H2_R1
