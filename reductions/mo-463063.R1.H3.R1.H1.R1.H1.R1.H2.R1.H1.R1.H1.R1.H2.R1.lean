import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open OMA.S_mo_463063
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

open private phase box canonical averageMode frequency horizon trajectory_distance
  average_lipschitz averageIntegrable canonicalFinite normalize_isFiniteMeasure from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private IsKinetic kineticMode from OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

private noncomputable def grid (d j : ℕ) : ℝ := 1 + (j : ℝ) * (1 / ((d : ℝ) + 1))

private lemma gaussian_energy (ι : Type*) [Fintype ι] :
    (∫ v : EuclideanSpace ℝ ι, ‖v‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι))) =
      (Fintype.card ι : ℝ) := by
  classical
  let E := EuclideanSpace ℝ ι
  let μ := stdGaussian E
  let L (i : ι) : StrongDual ℝ E := EuclideanSpace.proj i
  have hn (i : ι) : ‖L i‖ = 1 := by
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      change ‖x i‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using (PiLp.norm_apply_le (p := 2) x i)
    · have h := (L i).le_opNorm (EuclideanSpace.single i (1 : ℝ))
      change (1 : ℝ) ≤ ‖L i‖
      change ‖(EuclideanSpace.single i (1 : ℝ)) i‖ ≤
        ‖L i‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ at h
      simpa using h
  have hi (i : ι) : Integrable (fun x : E => (L i x) ^ 2) μ :=
    ((L i).comp_memLp' (IsGaussian.memLp_two_id (μ := μ))).integrable_sq
  have he (i : ι) : (∫ x : E, (L i x) ^ 2 ∂μ) = 1 := by
    have h := variance_dual_stdGaussian (L i)
    rw [variance_eq_integral ((L i).continuous.aemeasurable)] at h
    change (∫ x : E, (L i x - (∫ y : E, L i y ∂μ)) ^ 2 ∂μ) = ‖L i‖ ^ 2 at h
    rw [integral_strongDual_stdGaussian, hn] at h
    simpa using h
  change (∫ v : E, ‖v‖ ^ 2 ∂μ) = _
  have hnorm (v : E) : ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 :=
    EuclideanSpace.real_norm_sq_eq v
  simp_rw [hnorm]
  rw [integral_finsetSum]
  · simp [show ∀ i, (∫ x : E, (x i) ^ 2 ∂μ) = 1 from he]
  · exact fun i _ => hi i

private lemma normalize_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    normalize μ univ ≤ 1 := by
  change (μ univ)⁻¹ * μ univ ≤ 1
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ univ) ⊤ with ht | ht
  · simp [ht]
  rw [ENNReal.inv_mul_cancel h0 ht]

private lemma mean_speed {m : ℕ} (hm : 0 < m) (R : Fin 2 → ℝ) (ε : ℝ) :
    Integrable (fun z : phase m => ‖z.2‖ / Real.sqrt (m : ℝ)) (canonical m R ε) ∧
      (∫ z : phase m, ‖z.2‖ / Real.sqrt (m : ℝ) ∂(canonical m R ε)) ≤ 3 / 2 := by
  let μ := volume.restrict {x : Config m | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}
  let ν := stdGaussian (Config m)
  let s := Real.sqrt (m : ℝ)
  have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hss : s ^ 2 = (m : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hv : Integrable (fun v : Config m => ‖v‖ / s) ν :=
    (IsGaussian.integrable_id (μ := ν)).norm.div_const _
  have hv2 : Integrable (fun v : Config m => ‖v‖ ^ 2) ν :=
    (IsGaussian.memLp_two_id (μ := ν)).integrable_norm_pow (by decide +kernel)
  have hE : (∫ v : Config m, ‖v‖ ^ 2 ∂ν) = 2 * (m : ℝ) := by
    simpa [ν, Config, Fintype.card_prod, mul_comm] using gaussian_energy (Fin m × Fin 2)
  have hbound : (∫ v : Config m, ‖v‖ / s ∂ν) ≤ 3 / 2 := by
    calc
      _ ≤ ∫ v : Config m, ‖v‖ ^ 2 * (1 / (2 * s ^ 2)) + 1 / 2 ∂ν := by
        apply integral_mono hv ((hv2.mul_const _).add (integrable_const _))
        intro v
        change ‖v‖ / s ≤ ‖v‖ ^ 2 * (1 / (2 * s ^ 2)) + 1 / 2
        field_simp
        nlinarith [sq_nonneg (‖v‖ - s)]
      _ = 3 / 2 := by
        rw [integral_add (hv2.mul_const _) (integrable_const _), integral_mul_const, hE, hss]
        simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
        field_simp
        <;> ring
  have := normalize_isFiniteMeasure μ
  have hmass : (normalize μ).real univ ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using normalize_mass μ)
  change Integrable (fun z : phase m => ‖z.2‖ / s) ((normalize μ).prod ν) ∧
    (∫ z : phase m, ‖z.2‖ / s ∂((normalize μ).prod ν)) ≤ 3 / 2
  refine ⟨hv.comp_snd _, ?_⟩
  rw [integral_fun_snd (fun v : Config m => ‖v‖ / s), smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hbound ENNReal.toReal_nonneg).trans
    ((mul_le_mul_of_nonneg_right hmass (by norm_num)).trans_eq (one_mul _))

private lemma grid_approx {d : ℕ} {T : ℝ} (hT : 1 ≤ T) :
    ∃ j : ℕ, grid d j ≤ T ∧ T - grid d j < 1 / ((d : ℝ) + 1) := by
  let h : ℝ := 1 / ((d : ℝ) + 1)
  have hh : 0 < h := by dsimp [h]; positivity
  let j := ⌊(T - 1) / h⌋₊
  have h₁ := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hT) hh.le))
  have h₂ := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one ((T - 1) / h))
  exact ⟨j, by dsimp [grid, h, j] at h₁ ⊢; linarith,
    by dsimp [grid, h, j] at h₂ ⊢; linarith⟩

private lemma microscopic_modulus {m : ℕ} {R : Fin 2 → ℝ} {ε S T a : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (hS : 0 < S) (hST : S ≤ T)
    {Φ Ψ : phase m → Config m} (hΦm : Measurable Φ) (hΨm : Measurable Ψ)
    (hΦ : ∀ᵐ z ∂(canonical m R ε), Reaches R ε T z.1 z.2 (Φ z))
    (hΨ : ∀ᵐ z ∂(canonical m R ε), Reaches R ε S z.1 z.2 (Ψ z)) :
    |(∫ z, averageMode a (Φ z) ∂(canonical m R ε)) -
      (∫ z, averageMode a (Ψ z) ∂(canonical m R ε))| ≤ a * (T - S) * (3 / 2) := by
  let μ := canonical m R ε
  have := canonicalFinite m R ε
  have hs := mean_speed hm R ε
  have hp : ∀ᵐ z ∂μ, ‖averageMode a (Φ z) - averageMode a (Ψ z)‖ ≤
      (a * (T - S)) * (‖z.2‖ / Real.sqrt (m : ℝ)) := by
    filter_upwards [hΦ, hΨ] with z hzΦ hzΨ
    rw [Real.norm_eq_abs]
    have hd := trajectory_distance (hS.trans_le hST) hS hzΦ hzΨ
    rw [abs_of_nonneg (sub_nonneg.mpr hST)] at hd
    calc
      _ ≤ a * ‖Φ z - Ψ z‖ / Real.sqrt (m : ℝ) := average_lipschitz ha hm _ _
      _ ≤ a * ((T - S) * ‖z.2‖) / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd ha) (Real.sqrt_nonneg _)
      _ = _ := by ring
  rw [← integral_sub (averageIntegrable hΦm a) (averageIntegrable hΨm a),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hs.1.const_mul _) hp).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hs.2 (mul_nonneg ha (sub_nonneg.mpr hST))

/-- Existence of the measurable billiard endpoint under the canonical law. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∃ N : ℕ, ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
      cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax → 1 ≤ T →
      T ≤ horizon n →
      ∃ Ψ : phase (n + 2) → Config (n + 2), Measurable Ψ ∧
        ∀ᵐ z ∂(canonical (n + 2) (box r) ε), Reaches (box r) ε T z.1 z.2 (Ψ z)

/-- Kinetic comparison needs only the grid with spacing the reciprocal of a positive integer. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k d : ℕ) (η A β : ℝ), 0 < η → 0 < β → ∃ N : ℕ,
      ∀ (n : ℕ) (ε : ℝ) (j : ℕ)
        (F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ),
        N ≤ n → cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        grid d j ≤ horizon n → IsKinetic r (((n + 2 : ℕ) : ℝ) * ε) A β F →
        ∀ Ψ : phase (n + 2) → Config (n + 2), Measurable Ψ →
          (∀ᵐ z ∂(canonical (n + 2) (box r) ε),
            Reaches (box r) ε (grid d j) z.1 z.2 (Ψ z)) →
          |(∫ z, averageMode (frequency k) (Ψ z) ∂(canonical (n + 2) (box r) ε)) -
            kineticMode r k (F (grid d j))| ≤ η

/-- The Gaussian bound gives a modulus of continuity for the kinetic mode.
The modulus is uniform over solutions and over rates in the specified interval. -/
def H3 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β : ℝ), 0 < η → 0 < β → ∃ δ : ℝ, 0 < δ ∧
      ∀ c ∈ Icc cMin cMax,
        ∀ F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
          IsKinetic r c A β F →
          ∀ S T : ℝ, 1 ≤ S → S ≤ T → T - S < δ →
            |kineticMode r k (F T) - kineticMode r k (F S)| ≤ η

theorem main : H1 → H2 → H3 → OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hFlow hGrid hMode r cMin cMax hr hc hcc k η A β hη hβ
  let a := frequency k
  have ha : 0 < a := by unfold a frequency; positivity
  let e : ℝ := η / 3
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨δ, hδ, hMode⟩ := hMode r cMin cMax hr hc hcc k e A β he hβ
  obtain ⟨d, hd⟩ :=
    exists_nat_one_div_lt (lt_min hδ (show 0 < e / (a * (3 / 2)) by positivity))
  obtain ⟨N₀, hFlow⟩ := hFlow r cMin cMax hr hc hcc
  obtain ⟨N₁, hGrid⟩ := hGrid r cMin cMax hr hc hcc k d e A β he hβ
  refine ⟨max N₀ N₁, ?_⟩
  intro n ε T F hn hlo hhi hT hTh hF
  obtain ⟨j, hj, hnear⟩ := grid_approx (d := d) hT
  let S := grid d j
  have hS : 1 ≤ S := by
    unfold S grid
    have : 0 ≤ (j : ℝ) * (1 / ((d : ℝ) + 1)) := by positivity
    linarith
  have hSh := hj.trans hTh
  have hn₀ := (le_max_left N₀ N₁).trans hn
  have hn₁ := (le_max_right N₀ N₁).trans hn
  obtain ⟨Φ, hΦm, hΦ⟩ := hFlow n ε T hn₀ hlo hhi hT hTh
  obtain ⟨Ψ, hΨm, hΨ⟩ := hFlow n ε S hn₀ hlo hhi hS hSh
  refine ⟨Φ, hΦm, hΦ, ?_⟩
  have h₁ := microscopic_modulus (by omega : 0 < n + 2) ha.le (zero_lt_one.trans_le hS)
    hj hΦm hΨm hΦ hΨ
  have hmic : |(∫ z, averageMode a (Φ z) ∂(canonical (n + 2) (box r) ε)) -
      (∫ z, averageMode a (Ψ z) ∂(canonical (n + 2) (box r) ε))| ≤ e := by
    refine h₁.trans ?_
    have hh := (hnear.trans (hd.trans_le (min_le_right _ _)))
    have hb := (lt_div_iff₀ (show 0 < a * ((3 : ℝ) / 2) by positivity)).mp hh
    nlinarith only [hb]
  have hmesh := hGrid n ε j F hn₁ hlo hhi hSh hF Ψ hΨm hΨ
  have hkin := hMode _ ⟨hlo, hhi⟩ F hF S T hS hj
    (hnear.trans (hd.trans_le (min_le_left _ _)))
  have hα := abs_sub_le (∫ z, averageMode a (Φ z) ∂(canonical (n + 2) (box r) ε))
    (∫ z, averageMode a (Ψ z) ∂(canonical (n + 2) (box r) ε))
    (kineticMode r k (F T))
  have hβ' := abs_sub_le (∫ z, averageMode a (Ψ z) ∂(canonical (n + 2) (box r) ε))
    (kineticMode r k (F S)) (kineticMode r k (F T))
  rw [abs_sub_comm (kineticMode r k (F S)) (kineticMode r k (F T))] at hβ'
  change |(∫ z, averageMode a (Φ z) ∂(canonical (n + 2) (box r) ε)) -
    kineticMode r k (F T)| ≤ η
  exact (hα.trans (add_le_add hmic (hβ'.trans (add_le_add hmesh hkin)))).trans
    (by dsimp [e]; linarith)

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
