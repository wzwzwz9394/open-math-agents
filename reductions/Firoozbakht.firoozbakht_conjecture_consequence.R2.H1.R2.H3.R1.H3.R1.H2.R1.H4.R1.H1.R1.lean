import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-! A finite count of simple zeta zeros yields ordered Hardy sign changes. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1

open Filter Set Topology

-- The finite input is a count of distinct simple zeros in the open interval.
def H1 : Prop :=
  ∃ s : Finset ℝ, s.card = 12363153437138 ∧
    ∀ t ∈ s,
      let z : ℂ := 1 / 2 + (t : ℂ) * Complex.I
      0 < t ∧ t < 3000175332800 ∧ riemannZeta z = 0 ∧ deriv riemannZeta z ≠ 0

-- A simple zeta zero gives opposite Hardy signs at sufficiently close samples.
def H2 : Prop :=
  ∀ t : ℝ,
    let z : ℂ := 1 / 2 + (t : ℂ) * Complex.I
    let hardy : ℝ → ℝ := fun u =>
      let w : ℂ := 1 / 2 + (u : ℂ) * Complex.I
      (Complex.Gammaℝ w / ‖Complex.Gammaℝ w‖ * riemannZeta w).re
    riemannZeta z = 0 → deriv riemannZeta z ≠ 0 →
      ∀ᶠ e in 𝓝[>] (0 : ℝ), hardy (t - e) * hardy (t + e) < 0

theorem main : H1 → H2 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro hcount hsign
  obtain ⟨s, hcard, hs⟩ := hcount
  let hardy : ℝ → ℝ := fun u =>
    let w : ℂ := 1 / 2 + (u : ℂ) * Complex.I
    (Complex.Gammaℝ w / ‖Complex.Gammaℝ w‖ * riemannZeta w).re
  let t := s.orderEmbOfFin hcard
  have ht (i : Fin 12363153437138) := hs (t i) (s.orderEmbOfFin_mem hcard i)
  have small {b : ℝ} (hb : 0 < b) : ∀ᶠ e in 𝓝[>] (0 : ℝ), e < b :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)
  have hbounds : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i : Fin 12363153437138,
      0 < t i - e ∧ t i + e < 3000175332800 ∧ hardy (t i - e) * hardy (t i + e) < 0 := by
    apply Filter.eventually_all.mpr
    intro i
    obtain ⟨hlo, hhi, hz, hd⟩ := ht i
    filter_upwards [small hlo, small (sub_pos.mpr hhi), hsign (t i) hz hd] with e ha hb hc
    exact ⟨sub_pos.mpr ha, by linarith, hc⟩
  have horder : ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ i j : Fin 12363153437138,
      i < j → t i + e < t j - e := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i < j
    · have hgap : 0 < (t j - t i) / 2 := by linarith [t.strictMono hij]
      filter_upwards [small hgap] with e he
      intro _
      linarith
    · exact Filter.Eventually.of_forall (fun _ h => (hij h).elim)
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e :=
    self_mem_nhdsWithin
  obtain ⟨e, hb, ho, he⟩ := (hbounds.and (horder.and hpos)).exists
  unfold OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1.H1
  refine ⟨fun i => t i - e, fun i => t i + e, (hb _).1,
    fun i => (hb i).2.1.le, fun i => ?_, ho, fun i => (hb i).2.2⟩
  linarith

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
