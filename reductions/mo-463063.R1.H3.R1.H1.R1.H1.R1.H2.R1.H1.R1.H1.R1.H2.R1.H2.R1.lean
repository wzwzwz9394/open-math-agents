import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_mo_463063
open MeasureTheory Set
open scoped Interval

open private phase box canonical averageMode frequency horizon from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private grid microscopic_modulus from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private IsKinetic kineticMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def Endpoint {m : ℕ} (r ε t : ℝ) (Φ : phase m → Config m) : Prop :=
  Measurable Φ ∧
    ∀ᵐ z ∂(canonical m (box r) ε), Reaches (box r) ε t z.1 z.2 (Φ z)

private noncomputable def mode {m : ℕ} (r ε : ℝ) (k : ℕ) (Φ : phase m → Config m) : ℝ :=
  ∫ z, averageMode (frequency k) (Φ z) ∂(canonical m (box r) ε)

private lemma continuousOn_of_ordered_modulus {D : ℝ → ℝ} {S T : ℝ}
    (h : ∀ e > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x ∈ Icc S T, ∀ y ∈ Icc S T, x ≤ y → y - x < δ → |D y - D x| ≤ e) :
    ContinuousOn D (Icc S T) := by
  intro x hx
  apply Metric.continuousWithinAt_iff.mpr
  intro e he
  obtain ⟨δ, hδ, hosc⟩ := h (e / 2) (half_pos he)
  refine ⟨δ, hδ, fun y hy hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    exact (hosc x hx y hy hxy hdist).trans_lt (half_lt_self he)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
    rw [abs_sub_comm]
    exact (hosc y hy x hx hyx hdist).trans_lt (half_lt_self he)

private lemma endpoint_le_average {D : ℝ → ℝ} {S T b e : ℝ} (hST : S < T)
    (hD : IntervalIntegrable D volume S T)
    (havg : |∫ s in S..T, D s| ≤ e * (T - S))
    (hnear : ∀ s ∈ Icc S T, |D s - b| ≤ 2 * e) :
    |b| ≤ 3 * e := by
  have hdiff := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => D s - b) (a := S) (b := T) (C := 2 * e) (by
      rw [uIoc_of_le hST.le]
      exact fun s hs => (Real.norm_eq_abs _).trans_le
        (hnear s (Ioc_subset_Icc_self hs)))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub hD intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, abs_of_pos (sub_pos.mpr hST)] at hdiff
  have hsum := abs_sub_le ((T - S) * b) (∫ s in S..T, D s) 0
  rw [sub_zero, sub_zero, abs_sub_comm ((T - S) * b), abs_mul,
    abs_of_pos (sub_pos.mpr hST)] at hsum
  apply (le_of_mul_le_mul_left _ (sub_pos.mpr hST))
  exact hsum.trans ((add_le_add hdiff havg).trans_eq (by ring))

/-- Compare the signed mode over an interval of fixed positive length ending at a grid time. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k d : ℕ) (η A β ℓ : ℝ), 0 < η → 0 < β → 0 < ℓ → ℓ ≤ 1 / 2 → ∃ N : ℕ,
      ∀ (n : ℕ) (ε : ℝ) (j : ℕ) (F : ℝ → Plane → Plane → ℝ),
        N ≤ n → cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        grid d j ≤ horizon n → IsKinetic r (((n + 2 : ℕ) : ℝ) * ε) A β F →
        ∀ f : ℝ → ℝ,
          (∀ t ∈ Icc (grid d j - ℓ) (grid d j),
            ∃ Φ : phase (n + 2) → Config (n + 2), Endpoint r ε t Φ ∧ f t = mode r ε k Φ) →
          |∫ t in (grid d j - ℓ)..(grid d j), f t - kineticMode r k (F t)| ≤ η * ℓ

/-- The kinetic mode has a uniform time modulus, including times below the first grid point. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β : ℝ), 0 < η → 0 < β → ∃ δ : ℝ, 0 < δ ∧
      ∀ c ∈ Icc cMin cMax,
        ∀ F : ℝ → Plane → Plane → ℝ, IsKinetic r c A β F →
          ∀ S T : ℝ, 0 ≤ S → S ≤ T → T - S < δ →
            |kineticMode r k (F T) - kineticMode r k (F S)| ≤ η

/-- A measurable canonical billiard endpoint exists at each positive time. -/
def H3 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∃ N : ℕ, ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
      cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
      0 < T → ∃ Φ : phase (n + 2) → Config (n + 2), Endpoint r ε T Φ

theorem main : H1 → H2 → H3 → OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hWindow hKinetic hFlow r cMin cMax hr hc hcc k d η A β hη hβ
  let e := η / 3
  let a := frequency k
  have he : 0 < e := by dsimp [e]; positivity
  have ha : 0 < a := by unfold a frequency; positivity
  obtain ⟨δ, hδ, hkin⟩ := hKinetic r cMin cMax hr hc hcc k e A β he hβ
  let ℓ := min (δ / 2) (min (1 / 2) (e / (a * (3 / 2))))
  have hℓ : 0 < ℓ := by
    dsimp [ℓ]
    exact lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hℓhalf : ℓ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hℓδ : ℓ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hstep : a * ℓ * (3 / 2) ≤ e := by
    have h := (min_le_right (δ / 2) _).trans
      (min_le_right ((1 : ℝ) / 2) (e / (a * (3 / 2))))
    have hh := (le_div_iff₀ (show 0 < a * (3 / 2) by positivity)).mp h
    linarith only [hh]
  obtain ⟨N₁, hN⟩ := hWindow r cMin cMax hr hc hcc k d e A β ℓ he hβ hℓ hℓhalf
  obtain ⟨N₂, hN₂⟩ := hFlow r cMin cMax hr hc hcc
  refine ⟨max N₁ N₂, ?_⟩
  intro n ε j F hn hlo hhi hTh hF Ψ hΨm hΨ
  let T := grid d j
  have hT : 1 ≤ T := by
    unfold T grid
    exact le_add_of_nonneg_right (by positivity)
  classical
  have hflow (s : ℝ) (hs : s ∈ Icc (T - ℓ) T) :
      ∃ Φ : phase (n + 2) → Config (n + 2), Endpoint r ε s Φ := by
    apply hN₂ n ε s (le_of_max_le_right hn) hlo hhi
    linarith [hs.1]
  let f (s : ℝ) :=
    if hs : s ∈ Icc (T - ℓ) T then mode r ε k (hflow s hs).choose else 0
  have hf (s : ℝ) (hs : s ∈ Icc (T - ℓ) T) :
      ∃ Φ : phase (n + 2) → Config (n + 2), Endpoint r ε s Φ ∧ f s = mode r ε k Φ := by
    exact ⟨(hflow s hs).choose, (hflow s hs).choose_spec, by simp only [f, dif_pos hs]⟩
  have hfavg := hN n ε j F (le_of_max_le_left hn) hlo hhi hTh hF f hf
  let D := fun t => f t - kineticMode r k (F t)
  let b := mode r ε k Ψ - kineticMode r k (F T)
  have hST : T - ℓ < T := by linarith
  have hmic (s : ℝ) (hs : s ∈ Icc (T - ℓ) T) (t : ℝ) (ht : t ∈ Icc (T - ℓ) T)
      (hst : s ≤ t) : |f t - f s| ≤ a * (t - s) * (3 / 2) := by
    have hs0 : 0 < s := by linarith [hs.1]
    obtain ⟨Φ, ⟨hΦm, hΦ⟩, hΦeq⟩ := hf t ht
    obtain ⟨Γ, ⟨hΓm, hΓ⟩, hΓeq⟩ := hf s hs
    rw [hΦeq, hΓeq]
    exact microscopic_modulus (by omega : 0 < n + 2) ha.le hs0 hst hΦm hΓm hΦ hΓ
  have hcont : ContinuousOn D (Icc (T - ℓ) T) := by
    apply continuousOn_of_ordered_modulus
    intro γ hγ
    obtain ⟨ρ, hρ, hreg⟩ :=
      hKinetic r cMin cMax hr hc hcc k (γ / 2) A β (half_pos hγ) hβ
    let σ := min ρ (γ / 2 / (a * (3 / 2)))
    refine ⟨σ, lt_min hρ (by positivity), ?_⟩
    intro s hs t ht hst hdist
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hsmall := hdist.trans_le (min_le_right ρ (γ / 2 / (a * (3 / 2))))
    have hprod := (lt_div_iff₀ (show 0 < a * (3 / 2) by positivity)).mp hsmall
    have hm : |f t - f s| ≤ γ / 2 := (hmic s hs t ht hst).trans (by linarith only [hprod])
    have hk := hreg _ ⟨hlo, hhi⟩ F hF s t hs0 hst (hdist.trans_le (min_le_left _ _))
    have heq : D t - D s =
        (f t - f s) - (kineticMode r k (F t) - kineticMode r k (F s)) := by
      dsimp [D]
      ring
    rw [heq]
    exact (abs_sub _ _).trans ((add_le_add hm hk).trans_eq (by ring))
  have hfi := hcont.intervalIntegrable_of_Icc (μ := volume) hST.le
  have hbound : ∀ S ∈ Icc (T - ℓ) T, |D S - b| ≤ 2 * e := by
    intro S hS
    have hS0 : 0 < S := by linarith [hS.1]
    have hTS : T - S ≤ ℓ := by linarith [hS.1]
    obtain ⟨Φ, ⟨hΦm, hΦ⟩, hmode⟩ := hf S hS
    have hterminal := microscopic_modulus (by omega : 0 < n + 2) ha.le hS0 hS.2
      hΨm hΦm hΨ hΦ
    have hm : |f S - mode r ε k Ψ| ≤ e := by
      rw [hmode, abs_sub_comm]
      refine hterminal.trans ?_
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTS ha.le)
        (by norm_num)).trans hstep
    have hk := hkin _ ⟨hlo, hhi⟩ F hF S T hS0.le hS.2 (hTS.trans_lt hℓδ)
    calc
      |D S - b| = |(f S - mode r ε k Ψ) +
          (kineticMode r k (F T) - kineticMode r k (F S))| := by
        dsimp [D, b]
        congr 1
        ring
      _ ≤ e + e := (abs_add_le ..).trans (add_le_add hm hk)
      _ = _ := by ring
  have hlen : T - (T - ℓ) = ℓ := by ring
  have hmean : |∫ s in (T - ℓ)..T, D s| ≤ e * (T - (T - ℓ)) := by
    rw [hlen]
    exact hfavg
  have hclose := endpoint_le_average hST hfi hmean hbound
  change |b| ≤ η
  exact hclose.trans_eq (by dsimp [e]; ring)

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
