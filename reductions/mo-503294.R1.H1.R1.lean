import OMAReductions.R_mo_503294_R1

/-!
# Reduction of mo-503294.R1.H1 to color counts `r ≥ 2` by settling `1`-colorings unconditionally

For `r = 1`, `Fin 1` is a subsingleton, so for every `k ≥ 1` the two-point ruler `B = {k, k + 1}`
satisfies `(k + 1) * k ≤ k * (k + 1)` and yields monochromatic `3`-progressions in every cyclic length `p > 0`.
-/

namespace OMA.R_mo_503294_R1_H1_R1

/-- Unconditional `r = 1` cyclic ruler witness `B = {k, k + 1}` for every separation parameter `k > 0`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k →
    ∃ B : Finset ℕ, B.Nonempty ∧ (∀ b ∈ B, 0 < b) ∧
      (∀ a ∈ B, ∀ b ∈ B, a < b → (k + 1) * a ≤ k * b) ∧
      ∀ (p : ℕ) (hp : 0 < p), p ≤ 1 ^ (2 * B.sup id) → ∀ c : Fin p → Fin 1,
        ∃ x : Fin p, ∃ u ∈ B, ∃ v ∈ B, u < v ∧
          c x = c ⟨(x.val + (v - u)) % p, Nat.mod_lt _ hp⟩ ∧
          c x = c ⟨(x.val + 2 * (v - u)) % p, Nat.mod_lt _ hp⟩

/-- Finite cyclic `3`-progression rulers restricted to genuine multi-colorings `2 ≤ r`. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ r : ℕ, 2 ≤ r →
    ∃ B : Finset ℕ, B.Nonempty ∧ (∀ b ∈ B, 0 < b) ∧
      (∀ a ∈ B, ∀ b ∈ B, a < b → (k + 1) * a ≤ k * b) ∧
      ∀ (p : ℕ) (hp : 0 < p), p ≤ r ^ (2 * B.sup id) → ∀ c : Fin p → Fin r,
        ∃ x : Fin p, ∃ u ∈ B, ∃ v ∈ B, u < v ∧
          c x = c ⟨(x.val + (v - u)) % p, Nat.mod_lt _ hp⟩ ∧
          c x = c ⟨(x.val + 2 * (v - u)) % p, Nat.mod_lt _ hp⟩

theorem main : H1 → H2 → OMA.R_mo_503294_R1.H1 := by
  rintro h1 ⟨k, hk, h2⟩
  refine ⟨k, hk, fun r hr => ?_⟩
  by_cases hr1 : r = 1
  · subst hr1
    exact h1 k hk
  · exact h2 r (by omega)

end OMA.R_mo_503294_R1_H1_R1
