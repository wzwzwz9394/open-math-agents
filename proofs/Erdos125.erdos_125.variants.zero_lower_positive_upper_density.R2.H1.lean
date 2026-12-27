import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2
import Mathlib

open Filter Nat Pointwise

theorem OMA.solution :
    OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R2.H1 := by
  rintro ⟨hlow, m, hm, hup⟩
  set S := ({ x : ℕ | (digits 3 x).toFinset ⊆ {0, 1} } +
    { x : ℕ | (digits 4 x).toFinset ⊆ {0, 1} }) with hS
  have hIio : ∀ N : ℕ, (Set.Iio N).ncard = N := by
    intro N
    rw [← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  set u : ℕ → ℝ := fun N => S.partialDensity Set.univ N with hu
  have hpd : ∀ N : ℕ, u N = ((S ∩ Set.Iio N).ncard : ℝ) / N := by
    intro N
    simp only [hu, Set.partialDensity, Set.inter_univ, Set.univ_inter, hIio]
  have hu0 : ∀ N, 0 ≤ u N := by
    intro N
    rw [hpd]
    positivity
  have hu1 : ∀ N, u N ≤ 1 := fun N => Set.partialDensity_le_one S Set.univ N
  constructor
  · have hfreq : ∀ k : ℕ, ∃ᶠ N in atTop, u N ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨N, hN, hN1, hle⟩ := hlow k N₀
      refine ⟨N, hN, ?_⟩
      rw [hpd]
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
      have hleR : ((k : ℝ) + 1) * ((S ∩ Set.Iio N).ncard : ℝ) ≤ N := by exact_mod_cast hle
      rw [div_le_div_iff₀ hNR (by positivity)]
      linarith
    have hbdd : IsBoundedUnder (· ≥ ·) atTop u :=
      ⟨0, eventually_map.mpr (Eventually.of_forall hu0)⟩
    have hcob : IsCoboundedUnder (· ≥ ·) atTop u := by
      refine ⟨1, fun a ha => ?_⟩
      have ha' : ∀ᶠ n in atTop, a ≤ u n := ha
      obtain ⟨n, h1, h2⟩ := (ha'.and_frequently (hfreq 0)).exists
      have e : (1 : ℝ) / (((0 : ℕ) : ℝ) + 1) = 1 := by norm_num
      rw [e] at h2
      show a ≤ 1
      linarith
    unfold Set.lowerDensity
    change atTop.liminf u = 0
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have := Filter.liminf_le_of_frequently_le (hfreq k) hbdd
      linarith
    · exact Filter.le_liminf_of_le hcob (Eventually.of_forall hu0)
  · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hfr : ∃ᶠ N in atTop, 1 / (m : ℝ) ≤ u N := by
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨N, hN, hN1, hle⟩ := hup N₀
      refine ⟨N, hN, ?_⟩
      rw [hpd]
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN1
      have hleR : (N : ℝ) ≤ m * ((S ∩ Set.Iio N).ncard : ℝ) := by exact_mod_cast hle
      rw [div_le_div_iff₀ hmR hNR]
      linarith
    have hbdd : IsBoundedUnder (· ≤ ·) atTop u :=
      ⟨1, eventually_map.mpr (Eventually.of_forall hu1)⟩
    have h := Filter.le_limsup_of_frequently_le hfr hbdd
    have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    unfold Set.upperDensity
    change 0 < atTop.limsup u
    linarith
