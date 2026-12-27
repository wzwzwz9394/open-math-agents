import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped Interval

open private phase box canonical averageMode frequency horizon from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private grid microscopic_modulus from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private IsKinetic kineticMode initialDensity collision from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private Endpoint mode continuousOn_of_ordered_modulus from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def particleFree (r ε : ℝ) (n k : ℕ) (t : ℝ) : ℝ :=
  ∫ z : phase (n + 2), averageMode (frequency k) (z.1 + t • z.2)
    ∂(canonical (n + 2) (box r) ε)

private noncomputable def transportDensity (r t : ℝ) (x v : Plane) : ℝ :=
  initialDensity r (x - t • v) v

private noncomputable def transportMode (r : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  kineticMode r k (transportDensity r t)

private noncomputable def collisionDensity (c : ℝ) (F : ℝ → Plane → Plane → ℝ)
    (t : ℝ) (x v : Plane) : ℝ :=
  ∫ s in (0 : ℝ)..t, c * collision (F s (x - (t - s) • v)) v

private noncomputable def collisionMode (r c : ℝ) (k : ℕ)
    (F : ℝ → Plane → Plane → ℝ) (t : ℝ) : ℝ :=
  kineticMode r k (collisionDensity c F t)

private noncomputable def gaussianMode (k : ℕ) (t : ℝ) : ℝ :=
  -Real.exp (-(frequency k * t) ^ 2 / 2) / frequency k

/-- Free transport comparison. The particle integral uses only initial data. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ N : ℕ,
      ∀ (n : ℕ) (ε t : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        |particleFree r ε n k t - gaussianMode k t| ≤ η

/-- Apply the signed spatial mode to the mild equation and integrate over time. -/
def H2 : Prop :=
  ∀ (r c A β : ℝ), 0 < r → 0 < β →
    ∀ (k : ℕ) (F : ℝ → Plane → Plane → ℝ), IsKinetic r c A β F →
    ∀ (S T : ℝ), 0 ≤ S → S ≤ T →
      IntervalIntegrable (fun t => kineticMode r k (F t)) volume S T ∧
      IntervalIntegrable (transportMode r k) volume S T ∧
      (∫ t in S..T, kineticMode r k (F t)) =
        (∫ t in S..T, transportMode r k t) + ∫ t in S..T, collisionMode r c k F t

/-- Compare accumulated collision corrections in the observation window. -/
def H3 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k d : ℕ) (η A β ℓ : ℝ), 0 < η → 0 < β → 0 < ℓ → ℓ ≤ 1 / 2 → ∃ N : ℕ,
      ∀ (n : ℕ) (ε : ℝ) (j : ℕ) (F : ℝ → Plane → Plane → ℝ),
        N ≤ n → cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        grid d j ≤ horizon n → IsKinetic r (((n + 2 : ℕ) : ℝ) * ε) A β F →
        ∀ f : ℝ → ℝ,
          (∀ t ∈ Icc (grid d j - ℓ) (grid d j),
            ∃ Φ : phase (n + 2) → Config (n + 2), Endpoint r ε t Φ ∧ f t = mode r ε k Φ) →
          |(∫ t in (grid d j - ℓ)..(grid d j), f t - particleFree r ε n k t) -
            (∫ t in (grid d j - ℓ)..(grid d j),
              collisionMode r (((n + 2 : ℕ) : ℝ) * ε) k F t)| ≤ η * ℓ

/-- Exact free kinetic mode for the unfolded Gaussian initial data. -/
def H4 : Prop :=
  ∀ r : ℝ, 0 < r → ∀ (k : ℕ) (t : ℝ), transportMode r k t = gaussianMode k t

open private canonicalFinite averageIntegrable from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

private lemma particleFree_continuous (r ε : ℝ) (n k : ℕ) :
    Continuous (particleFree r ε n k) := by
  have := canonicalFinite (n + 2) (box r) ε
  unfold particleFree
  apply continuous_of_dominated
    (bound := fun _ : phase (n + 2) => (1 : ℝ))
  · intro t
    apply (averageIntegrable (μ := canonical (n + 2) (box r) ε)
      (f := fun z => z.1 + t • z.2) (by fun_prop) (frequency k)).aestronglyMeasurable
  · intro t
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    unfold averageMode
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 2))]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => Real.abs_sin_le_one (frequency k * (z.1 + t • z.2) (i, 0))))
  · exact integrable_const _
  · filter_upwards [] with z
    unfold averageMode
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    fun_prop

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hFree hMild hCollision hGaussian r cMin cMax hr hc hcc k d η A β ℓ hη hβ hℓ hℓhalf
  obtain ⟨N₁, h₁⟩ := hFree r cMin cMax hr hc hcc k (η / 2) (half_pos hη)
  obtain ⟨N₃, h₃⟩ := hCollision r cMin cMax hr hc hcc k d (η / 2) A β ℓ
    (half_pos hη) hβ hℓ hℓhalf
  refine ⟨max N₁ N₃, ?_⟩
  intro n ε j F hn hlo hhi hTh hF f hf
  let T := grid d j
  let S := T - ℓ
  let c := ((n + 2 : ℕ) : ℝ) * ε
  have hT : 1 ≤ T := by
    unfold T grid
    exact le_add_of_nonneg_right (by positivity)
  have hS : 0 < S := by dsimp [S]; linarith
  have hST : S ≤ T := by dsimp [S]; linarith
  have hlen : T - S = ℓ := by dsimp [S]; ring
  have hfcont : ContinuousOn f (Icc S T) := by
    apply continuousOn_of_ordered_modulus
    intro e he
    let L := frequency k * (3 / 2)
    have hL : 0 < L := by unfold L frequency; positivity
    refine ⟨e / L, div_pos he hL, ?_⟩
    intro s hs t ht hst hdist
    obtain ⟨Φ, ⟨hΦm, hΦ⟩, hΦeq⟩ := hf t ht
    obtain ⟨Ψ, ⟨hΨm, hΨ⟩, hΨeq⟩ := hf s hs
    rw [hΦeq, hΨeq]
    have h := microscopic_modulus (by omega : 0 < n + 2)
      (show 0 ≤ frequency k by unfold frequency; positivity) (hS.trans_le hs.1)
      hst hΦm hΨm hΦ hΨ
    have he' := (lt_div_iff₀ hL).mp hdist
    exact h.trans (by dsimp [L] at he'; linarith only [he'])
  have hfi := hfcont.intervalIntegrable_of_Icc (μ := volume) hST
  have hpf := (particleFree_continuous r ε n k).intervalIntegrable (μ := volume) S T
  obtain ⟨hki, htf, hsplit⟩ := hMild r c A β hr hβ k F hF S T hS.le hST
  have hfree : |∫ t in S..T, particleFree r ε n k t - transportMode r k t| ≤ η / 2 * ℓ := by
    rw [← hlen, ← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hST)]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => (Real.norm_eq_abs _).trans_le
        (by rw [hGaussian r hr k t]; exact h₁ n ε t (le_of_max_le_left hn) hlo hhi))
  have hcorr := h₃ n ε j F (le_of_max_le_right hn) hlo hhi hTh hF f hf
  change |(∫ t in S..T, f t - particleFree r ε n k t) -
    (∫ t in S..T, collisionMode r c k F t)| ≤ η / 2 * ℓ at hcorr
  change |∫ t in S..T, f t - kineticMode r k (F t)| ≤ η * ℓ
  rw [intervalIntegral.integral_sub hfi hki, hsplit]
  rw [intervalIntegral.integral_sub hfi hpf] at hcorr
  rw [intervalIntegral.integral_sub hpf htf] at hfree
  have heq : (∫ t in S..T, f t) -
      ((∫ t in S..T, transportMode r k t) + ∫ t in S..T, collisionMode r c k F t) =
      ((∫ t in S..T, f t) - (∫ t in S..T, particleFree r ε n k t) -
        (∫ t in S..T, collisionMode r c k F t)) +
      ((∫ t in S..T, particleFree r ε n k t) - ∫ t in S..T, transportMode r k t) := by ring
  rw [heq]
  exact (abs_add_le ..).trans ((add_le_add hcorr hfree).trans_eq (by ring))

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
