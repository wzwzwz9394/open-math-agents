import OMAReductions.R_OeisA4290_conjecture_R2_H2_R3

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA4290_conjecture_R2_H2_R3_H2_R1

open Finset

def H1 : Prop :=
  ∀ k c e : ℕ, k ≤ 300 → 0 < k → 0 < c → c.Coprime 10 → e ≤ 3 →
    2^e*c < 10^k-1 →
    (∀ t : ℕ, 0 < t → t+e ≤ 9*k → (e=0 → t < 9*k) → ¬ 9*c ∣ 10^t-1) →
    (∀ h : ℕ, 0 < h → c ∣ 10^h-1 → 9*k < 8*h+e) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ range (9*k-e) ∧
      (e=0 → S ⊂ range (9*k-e)) ∧ c ∣ ∑ i ∈ S, 10^i
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in

def H2 : Prop :=
  ∀ k c e : ℕ, 300 < k → 0 < k → 0 < c → c.Coprime 10 → e ≤ 3 →
    2^e*c < 10^k-1 →
    (∀ t : ℕ, 0 < t → t+e ≤ 9*k → (e=0 → t < 9*k) → ¬ 9*c ∣ 10^t-1) →
    (∀ h : ℕ, 0 < h → c ∣ 10^h-1 → 9*k < 8*h+e) →
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ range (9*k-e) ∧
      (e=0 → S ⊂ range (9*k-e)) ∧ c ∣ ∑ i ∈ S, 10^i
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in

theorem main : H1 → H2 → OMA.R_OeisA4290_conjecture_R2_H2_R3.H2 := by
  intro h1 h2 k c e
  by_cases h : k ≤ 300
  · exact h1 k c e h
  · exact h2 k c e (Nat.lt_of_not_ge h)

end OMA.R_OeisA4290_conjecture_R2_H2_R3_H2_R1
