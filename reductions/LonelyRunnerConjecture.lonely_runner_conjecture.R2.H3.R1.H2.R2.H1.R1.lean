import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2

/-!
Split H1 at m = 300.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H1_R1

open Finset
open scoped Classical
open scoped Classical in

def H1 : Prop :=
  ∀ (m : ℕ), m ≤ 300 → 7 ≤ m → m ≤ 8 → ∀ (u : Fin m → ℕ),
    (∀ a : Fin m, 0 < u a) →
    StrictMono u →
    6 ≤ (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a))).card →
    (∃ a_hi : Fin m, 11 ∣ u a_hi) →
    (∀ d : ℕ, 2 ≤ d → d ≤ 11 → ∃ a : Fin m, d ∣ u a) →
    (∀ q : ℕ, Nat.Prime q → 2 * q < 11 →
      ∃ r : ℕ, (∃ a_hi : Fin m, q ^ (r + 1) ∣ u a_hi) ∧
        q ≤ (Finset.univ.filter (fun a : Fin m => q ^ r ∣ u a ∧ ¬ (q ^ (r + 1) ∣ u a))).card) →
    (∀ θ : ℝ, 0 ≤ θ →
      (∀ a : Fin m, 11 ∣ u a → dist ((θ * ((u a / 11 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)) →
      10 - (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a))).card ≤
        (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card) →
    (∀ q c : ℕ, 2 ≤ q → ¬ (11 ∣ q) →
      (∀ a : Fin m, 11 ∣ u a →
        dist (((c : ℝ) / (q : ℝ) * ((u a / 11 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)) →
      5 ≤ (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a) ∧ ¬ (q ∣ c * u a))).card) →
    (∃ c : Fin 2 → Fin m → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (u i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 2 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)

def H2 : Prop :=
  ∀ (m : ℕ), 300 < m → 7 ≤ m → m ≤ 8 → ∀ (u : Fin m → ℕ),
    (∀ a : Fin m, 0 < u a) →
    StrictMono u →
    6 ≤ (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a))).card →
    (∃ a_hi : Fin m, 11 ∣ u a_hi) →
    (∀ d : ℕ, 2 ≤ d → d ≤ 11 → ∃ a : Fin m, d ∣ u a) →
    (∀ q : ℕ, Nat.Prime q → 2 * q < 11 →
      ∃ r : ℕ, (∃ a_hi : Fin m, q ^ (r + 1) ∣ u a_hi) ∧
        q ≤ (Finset.univ.filter (fun a : Fin m => q ^ r ∣ u a ∧ ¬ (q ^ (r + 1) ∣ u a))).card) →
    (∀ θ : ℝ, 0 ≤ θ →
      (∀ a : Fin m, 11 ∣ u a → dist ((θ * ((u a / 11 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)) →
      10 - (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a))).card ≤
        (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a) ∧ (1 : ℝ) ≤ θ * (u a : ℝ))).card) →
    (∀ q c : ℕ, 2 ≤ q → ¬ (11 ∣ q) →
      (∀ a : Fin m, 11 ∣ u a →
        dist (((c : ℝ) / (q : ℝ) * ((u a / 11 : ℕ) : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)) →
      5 ≤ (Finset.univ.filter (fun a : Fin m => ¬ (11 ∣ u a) ∧ ¬ (q ∣ c * u a))).card) →
    (∃ c : Fin 2 → Fin m → ℤ, (∀ r i, -1 ≤ c r i ∧ c r i ≤ 1) ∧
      (∀ r, ∑ i, c r i * (u i : ℤ) = 0 ∧ Odd (∑ i, c r i)) ∧
      ∀ a : Fin 2 → ℤ, (∀ i, ∑ r, a r * c r i = 0) → ∀ r, a r = 0) →
    ∃ t : ℝ, t ≥ 0 ∧ ∀ a : Fin m, dist ((t * (u a : ℝ) : ℝ) : UnitAddCircle) 0 ≥ 1 / ((11 : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2.H1 := by
  intro h1 h2 m
  by_cases h : m ≤ 300
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H1_R1
