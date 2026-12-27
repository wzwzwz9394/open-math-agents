import OMAReductions.R_oeis_a335214_R1

/-!
# Reduction of oeis-a335214.R1.H2 to values `m` absent from `a`, equipped with injectivity and positivity

Whenever every finite prefix of `a` extends to a `Valid` sequence, `a` is automatically positive and
injective, and any value `m` that already appears at `a i₀ = m` trivially satisfies `∃ i < max K (i₀ + 1), a i = m`.
-/

namespace OMA.R_oeis_a335214_R1_H2_R1

open OMA.S_oeis_a335214

/-- Prefix validity implies positivity and injectivity of `a`, and settles already-attained values `m`. -/
def H1 : Prop :=
  (∀ a : ℕ → ℕ, (∀ n : ℕ, ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < n, f i = a i) →
    (∀ i : ℕ, 0 < a i) ∧ Function.Injective a) ∧
  (∀ (a : ℕ → ℕ) (m K : ℕ), (∃ i : ℕ, a i = m) →
    ∃ n : ℕ, K ≤ n ∧ ∃ i < n, a i = m)

/-- Admissibility extension strictly for omitted values `∀ i, a i ≠ m` on positive injective `a`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a →
    (∀ i : ℕ, 0 < a i) → Function.Injective a →
    (∀ n : ℕ, ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < n, f i = a i) →
    ∀ m : ℕ, 0 < m → (∀ i : ℕ, a i ≠ m) → ∀ K : ℕ,
      ∃ n : ℕ, K ≤ n ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = m

theorem main : H1 → H2 → OMA.R_oeis_a335214_R1.H2 := by
  rintro ⟨hprops, hhit⟩ h2 a hlex hext m hm K
  by_cases hex : ∃ i : ℕ, a i = m
  · obtain ⟨n, hKn, hi⟩ := hhit a m K hex
    exact ⟨n, hKn, Or.inl hi⟩
  · push_neg at hex
    obtain ⟨hpos, hinj⟩ := hprops a hext
    obtain ⟨n, hKn, hf⟩ := h2 a hlex hpos hinj hext m hm hex K
    exact ⟨n, hKn, Or.inr hf⟩

end OMA.R_oeis_a335214_R1_H2_R1
