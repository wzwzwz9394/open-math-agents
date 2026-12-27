import OMAStatements.S_legendre_pair_115

/-
Reduction of `legendre-pair-115` via the two standard normalizations of Legendre pairs:
- `H1`: (a) periodic autocorrelation is symmetric, `PAF_a(ℓ - s) = PAF_a(s)` for `0 < s < ℓ`;
  (b) the row-sum identity `∑ₛ PAF_a(s) = (∑ᵢ aᵢ)²` forces every binary Legendre pair of
  length 115 to have `(∑ a)² + (∑ b)² = 2`, i.e. both sums are `±1`.
- `H2`: the equivalent search problem used in practice: a pair of `±1` sequences of length 115,
  both with sum `1` (after negating, which preserves every PAF), whose PAF condition is stated
  on the upper half of the shifts `58 ≤ s ≤ 114`.
-/

namespace OMA.R_legendre_pair_115_R1

open OMA.S_legendre_pair_115

def H1 : Prop :=
  (∀ (ℓ : ℕ) (a : Fin ℓ → ℤ) (s : ℕ), 0 < s → s < ℓ → paf a (ℓ - s) = paf a s) ∧
  (∀ a b : Fin 115 → ℤ, IsLegendrePair a b →
    ((∑ i, a i) = 1 ∨ (∑ i, a i) = -1) ∧ ((∑ i, b i) = 1 ∨ (∑ i, b i) = -1))

def H2 : Prop :=
  ∃ a b : Fin 115 → ℤ, (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
    (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧
    ∀ s, 58 ≤ s → s ≤ 114 → paf a s + paf b s = -2

theorem main : H1 → H2 → type_of% @OMA.S_legendre_pair_115.main := by
  rintro ⟨hsym, -⟩ ⟨a, b, ha, hb, -, -, h⟩
  refine ⟨a, b, ha, hb, fun s hs1 hs2 => ?_⟩
  have h' := h (115 - s) (by omega) (by omega)
  rw [hsym 115 a s (by omega) (by omega), hsym 115 b s (by omega) (by omega)] at h'
  exact h'

end OMA.R_legendre_pair_115_R1
