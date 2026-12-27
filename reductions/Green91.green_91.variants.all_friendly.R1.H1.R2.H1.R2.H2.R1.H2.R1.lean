import OMAReductions.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1

/-!
Pointwise reduction for the two-bisection upper bound in Green 91.
The estimate in H1 comes from Minzer, Sah and Sawhney, arXiv:2305.03543,
Section 7.1 through (7.16), with the binomial weights included.
-/

namespace OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1_H2_R1

open Green91 Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

private theorem absorb (C : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      C * (m : ℝ) ^ 2 * Real.exp (-(2 / 1000 : ℝ) * m) ≤ 1 := by
  have ht : Tendsto (fun m : ℕ => (2 / 1000 : ℝ) * m) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul
    (C / (2 / 1000 : ℝ) ^ 2)
  have h' : Tendsto (fun m : ℕ => C * (m : ℝ) ^ 2 *
      Real.exp (-(2 / 1000 : ℝ) * m)) atTop (𝓝 0) := by
    simp only [mul_zero] at h
    apply h.congr
    intro m
    dsimp
    rw [show -((2 / 1000 : ℝ) * m) = -(2 / 1000 : ℝ) * m by ring]
    ring
  exact (h'.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono fun _ h => le_of_lt h

/-- Weighted pointwise estimate from Section 7.1. The factor m allows the
O(sqrt m) prefactor from the integral bound and Stirling's formula. -/
def H1 : Prop :=
  let normalTail (x : ℝ) : ℝ :=
    (∫ u in Set.Ioi x, Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi)
  let gaussianPair (β a : ℝ) : ℝ :=
    ∫ z in Set.Ioi (0 : ℝ),
      (2 * Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)) *
        normalTail ((Real.sqrt 2 * (1 / 100 + a) + Real.sqrt (1 - β) * z) / Real.sqrt β)
  let rate (β a b : ℝ) : ℝ :=
    -2 * Real.log 2 - 2 * β * Real.log β - 2 * (1 - β) * Real.log (1 - β)
      - 2 * a ^ 2 - 2 * b ^ 2 + 2 * β * Real.log (gaussianPair β a)
      + 2 * (1 - β) * Real.log (gaussianPair (1 - β) b)
  let weightedCount (m : ℕ) (s t : Finset (Fin (2 * m))) : ℝ :=
    (m.choose (t ∩ s).card : ℝ) ^ 2 *
      ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
        (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G t v : ℝ)) ∧
        (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ)
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    ∀ s t : Finset (Fin (2 * m)), s.card = m → t.card = m →
      (m : ℝ) < 10 * |2 * ((t ∩ s).card : ℝ) - m| →
      m / 100 ≤ (t ∩ s).card → (t ∩ s).card ≤ m - m / 100 →
      ∀ r : ℝ, (∀ a b : ℝ, rate (((t ∩ s).card : ℝ) / m) a b ≤ r) →
        weightedCount m s t ≤
          ((2 * m).choose m : ℝ) * ((2 : ℝ) ^ ((2 * m).choose 2) *
            (C * m * Real.exp (r * m)))

/-- Uniform numerical inequality for the two allowed overlap intervals. -/
def H2 : Prop :=
  let normalTail (x : ℝ) : ℝ :=
    (∫ u in Set.Ioi x, Real.exp (-(u ^ 2) / 2)) / Real.sqrt (2 * Real.pi)
  let gaussianPair (β a : ℝ) : ℝ :=
    ∫ z in Set.Ioi (0 : ℝ),
      (2 * Real.exp (-(z ^ 2) / 2) / Real.sqrt (2 * Real.pi)) *
        normalTail ((Real.sqrt 2 * (1 / 100 + a) + Real.sqrt (1 - β) * z) / Real.sqrt β)
  let rate (β a b : ℝ) : ℝ :=
    -2 * Real.log 2 - 2 * β * Real.log β - 2 * (1 - β) * Real.log (1 - β)
      - 2 * a ^ 2 - 2 * b ^ 2 + 2 * β * Real.log (gaussianPair β a)
      + 2 * (1 - β) * Real.log (gaussianPair (1 - β) b)
  ∀ β : ℝ, 9 / 1000 ≤ β → β ≤ 991 / 1000 → 1 / 10 ≤ |2 * β - 1| →
    ∀ a b : ℝ, rate β a b ≤ -(2008 / 1000 : ℝ)

theorem main : H1 → H2 →
    OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1.H2 := by
  rintro ⟨C, hC, hcount⟩ hrate
  have hm : ∀ᶠ m : ℕ in atTop, 1000 ≤ m := eventually_ge_atTop 1000
  filter_upwards [hcount, absorb C, hm] with m hc ha hm
  intro s t hs ht hsep hlo hhi
  let k := (t ∩ s).card
  have hmR : (1000 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hl : m ≤ 100 * k + 99 := by dsimp [k]; omega
  have hu : 100 * k ≤ 99 * m + 99 := by dsimp [k]; omega
  have hlR : (m : ℝ) ≤ 100 * (k : ℝ) + 99 := by exact_mod_cast hl
  have huR : 100 * (k : ℝ) ≤ 99 * (m : ℝ) + 99 := by exact_mod_cast hu
  have hsR : (1 / 10 : ℝ) ≤ |2 * ((k : ℝ) / m) - 1| := by
    rw [show 2 * ((k : ℝ) / m) - 1 = (2 * (k : ℝ) - m) / m by
      field_simp]
    rw [abs_div, abs_of_pos hmpos, le_div_iff₀ hmpos]
    dsimp [k]
    linarith
  have hr := hrate ((k : ℝ) / m)
    ((le_div_iff₀ hmpos).mpr (by linarith))
    ((div_le_iff₀ hmpos).mpr (by linarith)) hsR
  have hb := hc s t hs ht hsep hlo hhi _ hr
  change (m : ℝ) * ((m.choose (t ∩ s).card : ℝ) ^ 2 *
    ((univ.filter fun G : SimpleGraph (Fin (2 * m)) =>
      (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G t v : ℝ)) ∧
      (∀ v, (1 / 100 : ℝ) * Real.sqrt m ≤ (friendliness G s v : ℝ))).card : ℝ)) ≤ _
  refine (mul_le_mul_of_nonneg_left hb hmpos.le).trans ?_
  have hexp : Real.exp (-(2008 / 1000 : ℝ) * m) =
      Real.exp (-(2006 / 1000 : ℝ) * m) * Real.exp (-(2 / 1000 : ℝ) * m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  calc
    _ = (((2 * m).choose m : ℝ) * (Real.exp (-(2006 / 1000 : ℝ) * m) *
        (2 : ℝ) ^ ((2 * m).choose 2))) *
        (C * (m : ℝ) ^ 2 * Real.exp (-(2 / 1000 : ℝ) * m)) := by ring
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ha (by positivity :
        0 ≤ ((2 * m).choose m : ℝ) * (Real.exp (-(2006 / 1000 : ℝ) * m) *
          (2 : ℝ) ^ ((2 * m).choose 2)))

end
end OMA.R_Green91_green_91_variants_all_friendly_R1_H1_R2_H1_R2_H2_R1_H2_R1
