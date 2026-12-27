import OMAReductions.R_Green14_W_3_16_R1_H1_R1

/-!
Split H4 by r (Fin.ofNat 237 1) = true vs r (Fin.ofNat 237 1) = false.
-/

namespace OMA.R_Green14_W_3_16_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ (r : Fin 237 → Bool), r (Fin.ofNat 237 1) = true → (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 →
    r (Fin.ofNat 237 236) = false →
    r (Fin.ofNat 237 235) = false →
    (∃ k : ℕ, 221 ≤ k ∧ k ≤ 234 ∧ r (Fin.ofNat 237 k) = true) →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ (r : Fin 237 → Bool), r (Fin.ofNat 237 1) = false → (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    14 ≤ ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 237)).filter (fun i => r i = true)).card ≤ 120 →
    r (Fin.ofNat 237 236) = false →
    r (Fin.ofNat 237 235) = false →
    (∃ k : ℕ, 221 ≤ k ∧ k ≤ 234 ∧ r (Fin.ofNat 237 k) = true) →
    ∃ d : Fin 119, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 237 (237 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1_H1_R1.H4 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 237 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_16_R1_H1_R1_H4_R1
