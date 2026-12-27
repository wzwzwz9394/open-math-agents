import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1

namespace OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R2

open Polynomial ENNReal Erdos1044

/-- Model calculation and a uniform upper estimate. For the estimate one can
use the beta integral and log convexity after absorbing the factor 1/n. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  let L := ENNReal.ofReal (∫ t in (-Real.pi)..Real.pi,
    ‖1 + Complex.exp (t * Complex.I)‖ ^ ((n : ℝ)⁻¹ - 1) / (n : ℝ))
  maxBoundaryLength (X ^ n - 1) ≤ L ∧ L ≤ ENNReal.ofReal (2 * Real.pi)

/-- Connected case. The exterior of a connected monic lemniscate has a
normalized inverse Riemann map with leading coefficient one. Its first
Fourier coefficient should give the perimeter bound. -/
def H2 : Prop := ∀ f : ℂ[X], IsAdmissible f → IsConnected ({w : ℂ | ‖f.eval w‖ < 1}) →
  ENNReal.ofReal (2 * Real.pi) ≤ Erdos1041.length (frontier ({w : ℂ | ‖f.eval w‖ < 1}))

/-- In the disconnected case seek a single component meeting the explicit
speed-integral threshold. No comparison of two polynomial extrema is needed. -/
def H3 : Prop := ∀ f : ℂ[X], IsAdmissible f → ¬ IsConnected ({w : ℂ | ‖f.eval w‖ < 1}) →
  ∃ z ∈ {w : ℂ | ‖f.eval w‖ < 1}, ENNReal.ofReal (∫ t in (-Real.pi)..Real.pi,
    ‖1 + Complex.exp (t * Complex.I)‖ ^ ((f.natDegree : ℝ)⁻¹ - 1) / (f.natDegree : ℝ)) ≤
    Erdos1041.length (frontier (connectedComponentIn ({w : ℂ | ‖f.eval w‖ < 1}) z))

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1.H2 := by
  rintro h1 h2 h3 n hn M ⟨f, hf, hd, rfl⟩
  obtain ⟨hmodel, hcircle⟩ := h1 n hn
  refine hmodel.trans ?_
  change ENNReal.ofReal (∫ t in (-Real.pi)..Real.pi,
    ‖1 + Complex.exp (t * Complex.I)‖ ^ ((n : ℝ)⁻¹ - 1) / (n : ℝ)) ≤ ⨆ z ∈ {w : ℂ | ‖f.eval w‖ < 1},
    Erdos1041.length (frontier (connectedComponentIn ({w : ℂ | ‖f.eval w‖ < 1}) z))
  by_cases hc : IsConnected ({w : ℂ | ‖f.eval w‖ < 1})
  · obtain ⟨z, hz⟩ := hc.nonempty
    refine le_iSup_of_le z (le_iSup_of_le hz ?_)
    rw [hc.isPreconnected.connectedComponentIn hz]
    exact hcircle.trans (h2 f hf hc)
  · obtain ⟨z, hz, hlen⟩ := h3 f hf hc
    simp only [hd] at hlen
    exact le_iSup_of_le z (le_iSup_of_le hz hlen)

end OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R2
