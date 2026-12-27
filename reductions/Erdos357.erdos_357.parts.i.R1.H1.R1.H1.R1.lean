import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H1_R1

/-!
Split H1 at ε = 0.
-/

namespace OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1_H1_R1

open Finset
open Finset
open Finset
open Finset Erdos357DyadicRunEndsR1Support.E357

def H1 : Prop :=
  ∀ ε : ℝ, ε ≤ 0 → 0 < ε → ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧
      (∃ h : i.val+1 < k, a ⟨i.val+1,h⟩ = a i+1) ∧
      (¬ ∃ h : i.val+1+1 < k, a ⟨i.val+1+1,h⟩ = a ⟨i.val+1,by omega⟩+1) ∧
      ¬ (0 < i.val ∧ a i = a ⟨i.val-1,by have := i.isLt; omega⟩+1))).card : ℝ) ≤ ε*c

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → 0 < ε → ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2*(c : ℤ) ∧
      (∃ h : i.val+1 < k, a ⟨i.val+1,h⟩ = a i+1) ∧
      (¬ ∃ h : i.val+1+1 < k, a ⟨i.val+1+1,h⟩ = a ⟨i.val+1,by omega⟩+1) ∧
      ¬ (0 < i.val ∧ a i = a ⟨i.val-1,by have := i.isLt; omega⟩+1))).card : ℝ) ≤ ε*c

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1.H1 := by
  intro h1 h2 ε
  rcases le_or_gt ε 0 with hle | hgt
  · exact h1 ε hle
  · exact h2 ε hgt

end OMA.R_Erdos357_erdos_357_parts_i_R1_H1_R1_H1_R1
