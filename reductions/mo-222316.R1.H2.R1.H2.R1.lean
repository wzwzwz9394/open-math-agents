import OMAReductions.R_mo_222316_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_222316_R1_H2_R1_H2_R1

open OMA.S_mo_222316 MeasureTheory Filter Topology

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 3 ≤ n →
    ∀ (F G : OMA.S_mo_222316.E n → ℝ),
      ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
      (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      F 0 = 0 → G 0 = 0 →
      (∃ x y, ‖x‖ = ‖y‖ ∧ F x ≠ F y) →
      MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) →
      MeasureTheory.Integrable
        (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) →
      MeasureTheory.Integrable
        (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) →
      MeasureTheory.Integrable
        (fun x =>
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) →
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G (Real.exp h • x) *
              (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G (Real.exp (-h) • x) *
              (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 + ε * h ^ 2

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 3 ≤ n →
    ∀ (F G : OMA.S_mo_222316.E n → ℝ),
      ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
      (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      F 0 = 0 → G 0 = 0 →
      (∃ x y, ‖x‖ = ‖y‖ ∧ F x ≠ F y) →
      MeasureTheory.Integrable (fun x => OMA.S_mo_222316.lc F x * OMA.S_mo_222316.lc G x) →
      MeasureTheory.Integrable
        (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x * OMA.S_mo_222316.lc G x) →
      MeasureTheory.Integrable
        (fun x => OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x * OMA.S_mo_222316.lc F x) →
      MeasureTheory.Integrable
        (fun x =>
          OMA.S_mo_222316.rad (OMA.S_mo_222316.lc F) x *
            OMA.S_mo_222316.rad (OMA.S_mo_222316.lc G) x) →
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
        ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G (Real.exp h • x) *
              (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G (Real.exp (-h) • x) *
              (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
          (∫ x, OMA.S_mo_222316.lc F x *
            (OMA.S_mo_222316.lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 + ε * h ^ 2

theorem main : H1 → H2 → OMA.R_mo_222316_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_222316_R1_H2_R1_H2_R1
