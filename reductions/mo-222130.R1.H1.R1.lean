import OMAReductions.R_mo_222130_R1

/-!
# Reduction of mo-222130.R1.H1 to nonempty prime sets `S.Nonempty` and arguments `2 ≤ b`

At `b = 1`, `((1 + 1).primeFactors.prod id)^(m + 1) = 2^(m + 1) ≥ 2^m = (1 + 1)^m`, so `b = 1`
never lies in the exceptional set. Consequently, when `S = ∅`, no `b ≥ 2` has `b.primeFactors ⊆ ∅`,
making the exceptional set empty and reducing `H1` to `S.Nonempty` and `2 ≤ b`.
-/

namespace OMA.R_mo_222130_R1_H1_R1

/-- Exclusion of `b ≤ 1` and emptiness of the exceptional set when `S = ∅`. -/
def H1 : Prop :=
  (∀ (m b : ℕ), 1 ≤ m → 0 < b →
    ((b + 1).primeFactors.prod id) ^ (m + 1) < (b + 1) ^ m → 2 ≤ b) ∧
  (∀ (m : ℕ), 1 ≤ m →
    {b : ℕ | 0 < b ∧ b.primeFactors ⊆ (∅ : Finset ℕ) ∧
      ((b + 1).primeFactors.prod id) ^ (m + 1) < (b + 1) ^ m} = ∅)

/-- Finiteness of the shifted `S`-unit radical set for nonempty prime sets `S` and `2 ≤ b`. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (m : ℕ), S.Nonempty → (∀ p ∈ S, Nat.Prime p) → 1 ≤ m →
    {b : ℕ | 2 ≤ b ∧ b.primeFactors ⊆ S ∧
      ((b + 1).primeFactors.prod id) ^ (m + 1) < (b + 1) ^ m}.Finite

theorem main : H1 → H2 → OMA.R_mo_222130_R1.H1 := by
  rintro ⟨hge2, hempty⟩ h2 S m hS hm
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [hempty m hm]
    exact Set.finite_empty
  · refine (h2 S m hne hS hm).subset ?_
    rintro b ⟨hb0, hsub, hlt⟩
    exact ⟨hge2 m b hm hb0 hlt, hsub, hlt⟩

end OMA.R_mo_222130_R1_H1_R1
