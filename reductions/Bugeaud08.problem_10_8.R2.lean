import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_8

-- Reduction Bugeaud08.problem_10_8.R2 of the p-adic Littlewood conjecture (de Mathan and Teulié)
-- Eliminates sInf, padicNorm, all rational numbers, all non-badly-approximable numbers,
-- and folds ξ ∈ ℝ into the fundamental domain α ∈ (0, 1 / 2) \ ℚ via periodicity and reflection.

namespace OMA.R_Bugeaud08_problem_10_8_R2

/-- **Exact `p`-adic cancellation, upper bound, and fundamental-domain folding.**
For every prime `p`:
1. Writing `q = p ^ k * m` with `¬ p ∣ m` cancels the `p`-adic norm identically:
   `q * |q|_p = m`.
2. For every `q : ℕ` and `t : ℝ`, the term `q * |q|_p * ‖t‖` is nonnegative and bounded above
   by `q * ‖t‖` (since `|q|_p ≤ 1`).
3. Every `ξ : ℝ` is either rational (so `‖q * ξ‖ = 0` for some `q ≥ 1`), or can be folded by
   integer translation and reflection into an irrational `α ∈ (0, 1 / 2)` preserving `‖q * ·‖`
   for every `q : ℕ`. -/
def H1 : Prop :=
  (∀ (p k m : ℕ), p.Prime → ¬ p ∣ m →
    ((p ^ k * m : ℕ) : ℝ) * (padicNorm p ((p ^ k * m : ℕ) : ℚ) : ℝ) = (m : ℝ)) ∧
  (∀ (p q : ℕ) (t : ℝ), p.Prime →
    0 ≤ (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt t ∧
    (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt t ≤ (q : ℝ) * distToNearestInt t) ∧
  (∀ ξ : ℝ,
    (∃ q : ℕ, 1 ≤ q ∧ distToNearestInt ((q : ℝ) * ξ) = 0) ∨
    (∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧ Irrational α ∧
      ∀ q : ℕ, distToNearestInt ((q : ℝ) * α) = distToNearestInt ((q : ℝ) * ξ)))

/-- **Open core of the `p`-adic Littlewood conjecture on badly approximable irrationals in `(0, 1 / 2)`.**
For every prime `p`, every badly approximable irrational `α ∈ (0, 1 / 2)`, and every `ε > 0`,
there exist `k, m : ℕ` with `1 ≤ m`, `¬ p ∣ m`, and `m * ‖(p ^ k * m) * α‖ < ε`.

Given `H1`, this completely eliminates `sInf`, `padicNorm`, rationals, non-badly-approximable
reals, and translational/reflection symmetry, isolating the genuine open Diophantine core. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (α : ℝ), 0 < α → α < 1 / 2 → Irrational α →
    (∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → c ≤ (q : ℝ) * distToNearestInt ((q : ℝ) * α)) →
    ∀ ε : ℝ, 0 < ε →
      ∃ k m : ℕ, 1 ≤ m ∧ ¬ p ∣ m ∧
        (m : ℝ) * distToNearestInt (((p ^ k * m : ℕ) : ℝ) * α) < ε

theorem main : H1 → H2 → type_of% @Bugeaud08.problem_10_8 := by
  rintro ⟨hcancel, hbound, hfold⟩ h2 ξ p hp
  let S : Set ℝ :=
    {x : ℝ | ∃ q : ℕ, 1 ≤ q ∧ x = q * padicNorm p q * distToNearestInt (q * ξ)}
  change sInf S = 0
  have hnonneg : ∀ x ∈ S, 0 ≤ x := by
    rintro x ⟨q, _, rfl⟩
    exact (hbound p q ((q : ℝ) * ξ) hp).1
  have hbdd : BddBelow S := ⟨0, hnonneg⟩
  apply le_antisymm _ (Real.sInf_nonneg hnonneg)
  rcases hfold ξ with ⟨q, hq1, hq0⟩ | ⟨α, hα0, hαhalf, hαirr, hαdist⟩
  · have h0mem : (0 : ℝ) ∈ S := ⟨q, hq1, by rw [hq0, mul_zero]⟩
    exact csInf_le hbdd h0mem
  · by_contra hnotle
    have hspos : 0 < sInf S := lt_of_not_ge hnotle
    by_cases hbad :
        ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 1 ≤ q → c ≤ (q : ℝ) * distToNearestInt ((q : ℝ) * α)
    · obtain ⟨k, m, hm1, hndvd, hlt⟩ := h2 p hp α hα0 hαhalf hαirr hbad (sInf S) hspos
      have hq1 : 1 ≤ p ^ k * m :=
        Nat.succ_le_of_lt (Nat.mul_pos (pow_pos hp.pos k) (Nat.lt_of_lt_of_le Nat.zero_lt_one hm1))
      have hxmem :
          ((p ^ k * m : ℕ) : ℝ) * (padicNorm p ((p ^ k * m : ℕ) : ℚ) : ℝ) *
            distToNearestInt (((p ^ k * m : ℕ) : ℝ) * ξ) ∈ S :=
        ⟨p ^ k * m, hq1, rfl⟩
      have hle :
          sInf S ≤ ((p ^ k * m : ℕ) : ℝ) * (padicNorm p ((p ^ k * m : ℕ) : ℚ) : ℝ) *
            distToNearestInt (((p ^ k * m : ℕ) : ℝ) * ξ) :=
        csInf_le hbdd hxmem
      have hxeq :
          ((p ^ k * m : ℕ) : ℝ) * (padicNorm p ((p ^ k * m : ℕ) : ℚ) : ℝ) *
            distToNearestInt (((p ^ k * m : ℕ) : ℝ) * ξ) =
            (m : ℝ) * distToNearestInt (((p ^ k * m : ℕ) : ℝ) * α) := by
        rw [hcancel p k m hp hndvd, ← hαdist (p ^ k * m)]
      rw [hxeq] at hle
      exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl _)
    · have hex : ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) * distToNearestInt ((q : ℝ) * α) < sInf S := by
        by_contra hno
        apply hbad
        refine ⟨sInf S, hspos, fun q hq1 => ?_⟩
        by_contra hlt
        exact hno ⟨q, hq1, lt_of_not_ge hlt⟩
      obtain ⟨q, hq1, hqlt⟩ := hex
      rw [hαdist q] at hqlt
      have hxmem :
          (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt ((q : ℝ) * ξ) ∈ S :=
        ⟨q, hq1, rfl⟩
      have hle :
          sInf S ≤ (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt ((q : ℝ) * ξ) :=
        csInf_le hbdd hxmem
      have hxle :
          (q : ℝ) * (padicNorm p (q : ℚ) : ℝ) * distToNearestInt ((q : ℝ) * ξ) ≤
            (q : ℝ) * distToNearestInt ((q : ℝ) * ξ) :=
        (hbound p q ((q : ℝ) * ξ) hp).2
      exact absurd (lt_of_le_of_lt (hle.trans hxle) hqlt) (lt_irrefl _)

end OMA.R_Bugeaud08_problem_10_8_R2
