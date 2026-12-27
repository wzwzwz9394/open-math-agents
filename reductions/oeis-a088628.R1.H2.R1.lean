import OMAReductions.R_oeis_a088628_R1

namespace OMA.R_oeis_a088628_R1_H2_R1

/-- Units-digit decomposition for padded decimal suffixes: appending `d ∈ {1, 3, 7, 9}` to `u < 10^(10k - 1)` produces `10u + d < 10^(10k)` and inserts `d` into the `digitsAppend` multiset. -/
def H1 : Prop :=
  ∀ k d u : ℕ, 1 ≤ k → d ∈ ({1, 3, 7, 9} : Finset ℕ) → u < 10 ^ (10 * k - 1) →
    10 * u + d < 10 ^ (10 * k) ∧
    Multiset.ofList (Nat.digitsAppend 10 (10 * k) (10 * u + d)) =
      d ::ₘ Multiset.ofList (Nat.digitsAppend 10 (10 * k - 1) u)

/-- Remaining prime existence for balanced padded suffixes factored by their coprime-to-10 units digit `d ∈ {1, 3, 7, 9}`. -/
def H2 : Prop :=
  ∃ k₀ T : ℕ, 1 ≤ k₀ ∧ 0 < T ∧ ∀ k ≥ k₀, ∀ b : ℕ, 0 < b → b % 3 = 1 →
    T * (Nat.digits 10 b).length ≤ k →
      ∃ d ∈ ({1, 3, 7, 9} : Finset ℕ), ∃ u < 10 ^ (10 * k - 1),
        Nat.Prime (b * 10 ^ (10 * k) + (10 * u + d)) ∧
        d ::ₘ Multiset.ofList (Nat.digitsAppend 10 (10 * k - 1) u) =
          k • Multiset.ofList (List.range 10)

theorem main : H1 → H2 → OMA.R_oeis_a088628_R1.H2 := by
  intro h1 h2
  obtain ⟨k₀, T, hk₀, hT, hprimes⟩ := h2
  refine ⟨k₀, T, hT, ?_⟩
  intro k hk b hb hb3 hshort
  obtain ⟨d, hd, u, hu, hp, hbal⟩ := hprimes k hk b hb hb3 hshort
  obtain ⟨hlt, hms⟩ := h1 k d u (le_trans hk₀ hk) hd hu
  exact ⟨10 * u + d, hlt, hp, hms.trans hbal⟩

end OMA.R_oeis_a088628_R1_H2_R1
