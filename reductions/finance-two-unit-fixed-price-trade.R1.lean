import OMAStatements.S_finance_two_unit_fixed_price_trade

-- Credit: @bigdegenenergy
namespace OMA.R_finance_two_unit_fixed_price_trade_R1

open MeasureTheory Set
open OMA.S_finance_two_unit_fixed_price_trade

def H1 : Prop :=
  ∀ (I : Instance) (s : ℝ × ℝ), I.Valid → I.seller = Measure.dirac s →
    (3 / 4 : ℝ) ≤ I.bestRatio

def H2 : Prop :=
  ∀ I : Instance, I.Valid → (∀ s : ℝ × ℝ, I.seller ≠ Measure.dirac s) →
    rFam ≤ I.bestRatio

def H3 : Prop :=
  ∀ (θ : Params) (P : ℝ → ℝ), θ.InClass P →
    ∀ ε : ℝ, 0 < ε → ∃ I : Instance, I.Valid ∧ I.bestRatio ≤ θ.R P + ε

lemma boundary_curve :
    ∃ (θ : Params) (P : ℝ → ℝ), θ.InClass P ∧ θ.R P = (3 / 4 : ℝ) := by
  let θ : Params := ⟨1 / 3, 1, 1 / 3⟩
  let P : ℝ → ℝ := fun _ => 1
  have hc : θ.c = θ.x0 := by norm_num [θ, Params.c]
  refine ⟨θ, P, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
    · norm_num [Params.Admissible, θ, Params.c]
    · intro x hx
      norm_num [P]
    · refine ⟨convex_Icc _ _, ?_⟩
      intro x hx y hy a b ha hb hab
      simpa [P, smul_eq_mul] using hab.le
    · exact ⟨0, (LipschitzWith.const (1 : ℝ)).lipschitzOnWith⟩
    · intro x hx
      have hx' : x = θ.x0 := le_antisymm hx.2 (hc ▸ hx.1)
      subst x
      norm_num [P, θ, Params.U, Params.δ, Params.h, Params.e, le_min_iff]
  · norm_num [Params.R, Params.L, Params.G, Params.T, Params.Q, hc,
      Params.N, Params.m, Params.a, Params.c, θ]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_finance_two_unit_fixed_price_trade.main := by
  classical
  intro hDirac hNonDirac hApprox
  change r2star = rFam
  let A : Set ℝ := {r | ∃ I : Instance, I.Valid ∧ I.bestRatio = r}
  let F : Set ℝ := {r | ∃ (θ : Params) (P : ℝ → ℝ), θ.InClass P ∧ θ.R P = r}
  change sInf A = sInf F
  obtain ⟨θ, P, hP, hR⟩ := boundary_curve
  have hF : F.Nonempty := ⟨_, θ, P, hP, hR⟩
  obtain ⟨I, hI, _⟩ := hApprox θ P hP 1 zero_lt_one
  have hA : A.Nonempty := ⟨_, I, hI, rfl⟩
  have hAb : BddBelow A := by
    refine ⟨min rFam (3 / 4), ?_⟩
    rintro r ⟨J, hJ, rfl⟩
    by_cases h : ∃ s : ℝ × ℝ, J.seller = Measure.dirac s
    · obtain ⟨s, hs⟩ := h
      exact (min_le_right _ _).trans (hDirac J s hJ hs)
    · exact (min_le_left _ _).trans (hNonDirac J hJ (fun s hs => h ⟨s, hs⟩))
  have hupper : ∀ r ∈ F, sInf A ≤ r := by
    rintro r ⟨φ, Q, hQ, rfl⟩
    by_contra! hn
    obtain ⟨J, hJ, hj⟩ := hApprox φ Q hQ ((sInf A - φ.R Q) / 2) (by linarith)
    have h := csInf_le hAb (show J.bestRatio ∈ A from ⟨J, hJ, rfl⟩)
    linarith
  have hfam : rFam ≤ (3 / 4 : ℝ) :=
    csInf_le ⟨sInf A, hupper⟩ (show (3 / 4 : ℝ) ∈ F from ⟨θ, P, hP, hR⟩)
  apply le_antisymm (le_csInf hF hupper)
  apply le_csInf hA
  rintro r ⟨J, hJ, rfl⟩
  by_cases h : ∃ s : ℝ × ℝ, J.seller = Measure.dirac s
  · obtain ⟨s, hs⟩ := h
    exact hfam.trans (hDirac J s hJ hs)
  · exact hNonDirac J hJ (fun s hs => h ⟨s, hs⟩)

end OMA.R_finance_two_unit_fixed_price_trade_R1
