import OMAReductions.R_oeis_a045637_R1

/-!
# Reduction of oeis-a045637.R1.H2 to odd arguments `n % 2 = 1` with explicit integer Euler factors

For every even `n ≥ 4`, writing `n = 2 * m` (`m ≥ 2`) gives `n ^ 2 + 4 = 4 * (m ^ 2 + 1)`, where
`m ^ 2 + 1` is either odd `≥ 5` (`m` even) or twice an odd integer `≥ 5` (`m` odd), so `n ^ 2 + 4`
always has both `2` and an odd prime factor and is never a prime power. Combined with `local_count`,
the dyadic window `(b^6, 2*b^6]` restricts strictly to odd `n` and explicit `ℕ` product weights.
-/

namespace OMA.R_oeis_a045637_R1_H2_R1

open Finset

/-- No even `n ≥ 4` makes `n ^ 2 + 4` a prime power, and the `ZMod` local count equals the mod-4 formula. -/
def H1 : Prop :=
  (∀ n : ℕ, 4 ≤ n → n % 2 = 0 → ¬ IsPrimePow (n ^ 2 + 4)) ∧
    ∀ j : ℕ,
      (∏ i ∈ (range j).filter (fun i => (i + 2).Prime),
        (((i + 2) * (univ.filter (fun t : ZMod (i + 2) => t * (t ^ 2 + 4) ≠ 0)).card : ℕ) : ℝ) /
          ((i + 1 : ℕ) : ℝ) ^ 2) =
      (∏ i ∈ (range j).filter (fun i => (i + 2).Prime),
        (((i + 2) * ((i + 2) - (if (i + 2) % 4 = 1 then 3 else 1)) : ℕ) : ℝ) /
          ((i + 1 : ℕ) : ℝ) ^ 2)

/-- Lower bound for odd joint prime-power pairs `(n, n^2 + 4)` weighted by the explicit mod-4 product. -/
def H2 : Prop :=
  ∃ J : ℕ, 1 ≤ J ∧ ∀ j ≥ J,
    let b : ℕ := 2 ^ j
    let W := ∏ i ∈ (range j).filter (fun i => (i + 2).Prime),
      (((i + 2) * ((i + 2) - (if (i + 2) % 4 = 1 then 3 else 1)) : ℕ) : ℝ) /
        ((i + 1 : ℕ) : ℝ) ^ 2
    (b : ℝ) ^ 5 * W ≤
      (((Ioc (b ^ 6) (2 * b ^ 6)).filter
        (fun n => n % 2 = 1 ∧ IsPrimePow n ∧ IsPrimePow (n ^ 2 + 4))).card : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a045637_R1.H2 := by
  rintro ⟨_, hprod⟩ ⟨J, _, hsupply⟩
  refine ⟨J, fun j hj => ?_⟩
  dsimp only
  rw [hprod j]
  refine (hsupply j hj).trans (Nat.cast_le.mpr (card_le_card fun n hn => ?_))
  simp only [mem_filter] at hn ⊢
  exact ⟨hn.1, hn.2.2.1, hn.2.2.2⟩

end OMA.R_oeis_a045637_R1_H2_R1
