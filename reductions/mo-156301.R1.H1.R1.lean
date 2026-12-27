import OMAReductions.R_mo_156301_R1

/-!
# Reduction of mo-156301.R1.H1 by settling `t = 0` and `x < 0` and discretizing `0 ≤ x < t / (pq)^L`

For every `N`, `below N ≥ 0`, which settles `t = 0` and all negative thresholds `x < 0`
immediately. For `1 ≤ t` and `0 ≤ x < t / (pq)^L`, inserting a rational margin `1 / (m + 1)`
clears real division into a natural-number lower bound on matching indices.
-/

namespace OMA.R_mo_156301_R1_H1_R1

open Filter

/-- Nonnegativity of `below N` (settling `x < 0` and `t = 0`) and rational gap clearing for `1 ≤ t`. -/
def H1 : Prop :=
  (∀ (cell : ℕ → ℕ) (t : ℕ) (x : ℝ), x < 0 →
    ∀ᶠ N in atTop, x < (((Finset.range N).filter fun i => cell i < t).card : ℝ) / (N : ℝ)) ∧
  (∀ (B t : ℕ) (x : ℝ), 1 ≤ B → x < (t : ℝ) / (B : ℝ) → 0 ≤ x →
    1 ≤ t ∧ ∃ m : ℕ, 1 ≤ m ∧
      ∀ c N : ℕ, 1 ≤ N → m * t * N < m * B * c + B * N →
        x < (c : ℝ) / (N : ℝ))

/-- Natural-number lower discrepancy bound for `1 ≤ t ≤ (pq)^L` and unit-fraction margins `1 / m`. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    ∀ L t m : ℕ, 0 < L → 1 ≤ t → t ≤ (p * q) ^ L → 1 ≤ m →
      let inv (n : ℕ) := (q ^ n) ^ ((p ^ n).totient - 1) % p ^ n
      let cell (i : ℕ) := (p * q) ^ L * inv (i + L) / p ^ (i + L)
      ∀ᶠ N in atTop,
        m * t * N < m * ((p * q) ^ L) * ((Finset.range N).filter fun i => cell i < t).card +
          ((p * q) ^ L) * N

theorem main : H1 → H2 → OMA.R_mo_156301_R1.H1 := by
  rintro ⟨hneg, hrat⟩ h2 p q hp hq hpq L t hL ht
  dsimp only
  intro x hx
  set B := (p * q) ^ L
  have hB1 : 1 ≤ B := Nat.one_le_pow L (p * q) (Nat.mul_pos hp.pos hq.pos)
  by_cases hx0 : x < 0
  · exact hneg _ t x hx0
  · have hx0' : 0 ≤ x := le_of_not_gt hx0
    have hxB : x < (t : ℝ) / (B : ℝ) := by
      simpa [B] using hx
    obtain ⟨ht1, m, hm1, hstep⟩ := hrat B t x hB1 hxB hx0'
    have h2' := h2 p q hp hq hpq L t m hL ht1 ht hm1
    dsimp only at h2'
    filter_upwards [eventually_ge_atTop 1, h2'] with N hN1 hineq
    exact hstep _ N hN1 hineq

end OMA.R_mo_156301_R1_H1_R1
