import OMAReductions.R_Erdos864_erdos_864_R2

/-!
Split H2 at ε = 0.
-/

namespace OMA.R_Erdos864_erdos_864_R2_H2_R1

open Finset Erdos864
open Finset Erdos864
open Finset
open Finset Erdos864
open Filter Finset Erdos864 Erdos864ParityIncidences.E864

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
    (∃ n : ℕ, 1 < (sumRepresentations A (2*n)).card) →
    (∀ n : ℕ, (sumRepresentations A (2*n+1)).card ≤ 1) →
    (∀ u w : ℕ, 1 < (sumRepresentations A (2*u)).card →
      1 < (sumRepresentations A (2*w)).card → u = w) →
    (∀ (k v : ℕ) (X Y : Finset ℕ) (W : Finset (ℕ × ℕ × ℕ × ℕ)) (x₀ y₀ : ℕ),
      1000 ≤ k → 0 < v → (∀ y ∈ Y, y < v) →
      IsSidon (X : Set ℕ) → IsSidon (Y : Set ℕ) →
      (∀ w ∈ W, w.1 ∈ X ∧ w.2.1 ∈ X ∧ w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
        w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 2*v-1) →
      13*k^2 ≤ 20*W.card →
      (∀ x ∈ X, x ≠ x₀ →
        (W.filter (fun w => w.1 = x)).card ≤ 4*k/5 ∧
        (W.filter (fun w => w.2.1 = x)).card ≤ 4*k/5) →
      (∀ y ∈ Y, y ≠ y₀ →
        (W.filter (fun w => w.2.2.1 = y)).card ≤ 4*k/5 ∧
        (W.filter (fun w => w.2.2.2 = y)).card ≤ 4*k/5) →
      ((W.filter (fun w => w.1 = x₀)).card ≤ 2*k ∧
        (W.filter (fun w => w.2.1 = x₀)).card ≤ 2*k) →
      ((W.filter (fun w => w.2.2.1 = y₀)).card ≤ 2*k ∧
        (W.filter (fun w => w.2.2.2 = y₀)).card ≤ 2*k) →
      2*k < 5*((X.filter (fun x => 2*x ∉ A)).card +
        (Y.filter (fun y => 2*v-1-2*y ∉ A)).card)) →
    (A.card : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A ⊆ Finset.Icc 1 N,
    (∃ n : ℕ, 1 < (sumRepresentations A (2*n)).card) →
    (∀ n : ℕ, (sumRepresentations A (2*n+1)).card ≤ 1) →
    (∀ u w : ℕ, 1 < (sumRepresentations A (2*u)).card →
      1 < (sumRepresentations A (2*w)).card → u = w) →
    (∀ (k v : ℕ) (X Y : Finset ℕ) (W : Finset (ℕ × ℕ × ℕ × ℕ)) (x₀ y₀ : ℕ),
      1000 ≤ k → 0 < v → (∀ y ∈ Y, y < v) →
      IsSidon (X : Set ℕ) → IsSidon (Y : Set ℕ) →
      (∀ w ∈ W, w.1 ∈ X ∧ w.2.1 ∈ X ∧ w.2.2.1 ∈ Y ∧ w.2.2.2 ∈ Y ∧
        w.1 + w.2.1 + w.2.2.1 + w.2.2.2 = 2*v-1) →
      13*k^2 ≤ 20*W.card →
      (∀ x ∈ X, x ≠ x₀ →
        (W.filter (fun w => w.1 = x)).card ≤ 4*k/5 ∧
        (W.filter (fun w => w.2.1 = x)).card ≤ 4*k/5) →
      (∀ y ∈ Y, y ≠ y₀ →
        (W.filter (fun w => w.2.2.1 = y)).card ≤ 4*k/5 ∧
        (W.filter (fun w => w.2.2.2 = y)).card ≤ 4*k/5) →
      ((W.filter (fun w => w.1 = x₀)).card ≤ 2*k ∧
        (W.filter (fun w => w.2.1 = x₀)).card ≤ 2*k) →
      ((W.filter (fun w => w.2.2.1 = y₀)).card ≤ 2*k ∧
        (W.filter (fun w => w.2.2.2 = y₀)).card ≤ 2*k) →
      2*k < 5*((X.filter (fun x => 2*x ∉ A)).card +
        (Y.filter (fun y => 2*v-1-2*y ∉ A)).card)) →
    (A.card : ℝ) ≤ (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos864_erdos_864_R2.H2 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos864_erdos_864_R2_H2_R1
