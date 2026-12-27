import OMAStatements.S_high_temp_ising_cardy_formula_triangular

-- Reduction high-temp-ising-cardy-formula-triangular.R1
-- Credit: @TheBeems
/-!
A temperature interpolation criterion for Cardy's formula.
The inverse temperature picked by the mean value theorem may vary with
the discretization. The energy covariance estimate allows that variation.
-/

namespace OMA.R_high_temp_ising_cardy_formula_triangular_R1

open Filter Topology OMA.S_high_temp_ising_cardy_formula_triangular
open scoped Classical

/-- Independent spins with the same boundary approximations and arcs. -/
def H1 : Prop :=
      ∀ (Ω : Set ℂ) (γ : ℝ → ℂ) (x1 b x2 x3 : ℂ) (Φ : ℂ → ℂ),
        IsJordanQuad Ω γ x1 b x2 x3 Φ →
        ∀ (δ : ℕ → ℝ) (F : ℕ → Finset TriFace) (L : ℕ → ℕ)
          (bdry : ∀ k, Fin (L k) → LatPt)
          (ib i2 i3 : ℕ → ℕ) (h : ℕ → ℝ → ℝ),
          (∀ k, 0 < δ k) →
          Tendsto δ atTop (𝓝 0) →
          (∀ k, IsDiscreteDomain (F k) (L k) (bdry k)) →
          (∀ k, 0 < ib k ∧ ib k < i2 k ∧ i2 k < i3 k ∧ i3 k < L k) →
          (∀ k, Continuous (h k) ∧ StrictMono (h k) ∧ ∀ t : ℝ, h k (t + 1) = h k t + 1) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ t : ℝ,
            ‖polyCurve (δ k) (L k) (bdry k) (h k t) - γ t‖ < ε) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) 0)) atTop (𝓝 x1) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (ib k))) atTop (𝓝 b) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i2 k))) atTop (𝓝 x2) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i3 k))) atTop (𝓝 x3) →
          Tendsto
            (fun k =>
              crossingProb (F k) 0
                (bdryArc (L k) (bdry k) 0 (ib k))
                (bdryArc (L k) (bdry k) (i2 k) (i3 k)))
            atTop (𝓝 (‖Φ b - triVert 0‖ / ‖triVert 1 - triVert 0‖))

/-- Finite-volume response formula, without a geometric limit. -/
def H2 : Prop :=
  ∀ (G : Finset TriFace) (A B : Set LatPt) (u : ℝ),
    HasDerivAt (fun s => crossingProb G s A B)
      ((∑ σ : {v // v ∈ domainVerts G} → Bool,
        isingWeight G u σ *
          ((if HasPlusCrossing G A B σ then (1 : ℝ) else 0) - crossingProb G u A B) *
          (∑ e ∈ domainEdges G, evalSpin G σ e.1 * evalSpin G σ e.2)) /
        (∑ σ : {v // v ∈ domainVerts G} → Bool, isingWeight G u σ)) u

/-- Cancellation of the covariance between the event indicator and
the total nearest-neighbor spin product at moving temperatures. -/
def H3 : Prop :=
    ∀ (β : ℝ), 0 < β → β < Real.log 3 / 4 →
      ∀ (Ω : Set ℂ) (γ : ℝ → ℂ) (x1 b x2 x3 : ℂ) (Φ : ℂ → ℂ),
        IsJordanQuad Ω γ x1 b x2 x3 Φ →
        ∀ (δ : ℕ → ℝ) (F : ℕ → Finset TriFace) (L : ℕ → ℕ)
          (bdry : ∀ k, Fin (L k) → LatPt)
          (ib i2 i3 : ℕ → ℕ) (h : ℕ → ℝ → ℝ),
          (∀ k, 0 < δ k) →
          Tendsto δ atTop (𝓝 0) →
          (∀ k, IsDiscreteDomain (F k) (L k) (bdry k)) →
          (∀ k, 0 < ib k ∧ ib k < i2 k ∧ i2 k < i3 k ∧ i3 k < L k) →
          (∀ k, Continuous (h k) ∧ StrictMono (h k) ∧ ∀ t : ℝ, h k (t + 1) = h k t + 1) →
          (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k ≥ N, ∀ t : ℝ,
            ‖polyCurve (δ k) (L k) (bdry k) (h k t) - γ t‖ < ε) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) 0)) atTop (𝓝 x1) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (ib k))) atTop (𝓝 b) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i2 k))) atTop (𝓝 x2) →
          Tendsto (fun k => latPt (δ k) (bdryPt (L k) (bdry k) (i3 k))) atTop (𝓝 x3) →
          ∀ t : ℕ → ℝ, (∀ k, t k ∈ Set.Ioo 0 β) →
            Tendsto (fun k =>
              let G := F k
              let A := bdryArc (L k) (bdry k) 0 (ib k)
              let B := bdryArc (L k) (bdry k) (i2 k) (i3 k)
              let u := t k
              (∑ σ : {v // v ∈ domainVerts G} → Bool,
                isingWeight G u σ *
                  ((if HasPlusCrossing G A B σ then (1 : ℝ) else 0) - crossingProb G u A B) *
                  (∑ e ∈ domainEdges G, evalSpin G σ e.1 * evalSpin G σ e.2)) /
                (∑ σ : {v // v ∈ domainVerts G} → Bool, isingWeight G u σ)) atTop (𝓝 0)

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_high_temp_ising_cardy_formula_triangular.main := by
  intro h1 h2 h3 β hβ hcrit Ω γ x1 b x2 x3 Φ hq δ F L bdry ib i2 i3 h
    hpos hmesh hdom hidx hparam hcurve hx1 hb hx2 hx3
  let A := fun k => bdryArc (L k) (bdry k) 0 (ib k)
  let B := fun k => bdryArc (L k) (bdry k) (i2 k) (i3 k)
  let p := fun (k : ℕ) (s : ℝ) => crossingProb (F k) s (A k) (B k)
  let a := ‖Φ b - triVert 0‖ / ‖triVert 1 - triVert 0‖
  have hzero : Tendsto (fun k => p k 0) atTop (𝓝 a) :=
    h1 Ω γ x1 b x2 x3 Φ hq δ F L bdry ib i2 i3 h
      hpos hmesh hdom hidx hparam hcurve hx1 hb hx2 hx3
  have hm (k : ℕ) : ∃ u ∈ Set.Ioo (0 : ℝ) β,
      deriv (p k) u = (p k β - p k 0) / (β - 0) := by
    have hd : Differentiable ℝ (p k) :=
      fun u => (h2 (F k) (A k) (B k) u).differentiableAt
    exact exists_deriv_eq_slope (p k) hβ hd.continuous.continuousOn hd.differentiableOn
  choose t ht heq using hm
  have hcov := h3 β hβ hcrit Ω γ x1 b x2 x3 Φ hq δ F L bdry ib i2 i3 h
    hpos hmesh hdom hidx hparam hcurve hx1 hb hx2 hx3 t ht
  have hlim : Tendsto (fun k => deriv (p k) (t k)) atTop (𝓝 0) := by
    apply hcov.congr'
    exact Eventually.of_forall fun k => (h2 (F k) (A k) (B k) (t k)).deriv.symm
  have hconst : Tendsto (fun _ : ℕ => β) atTop (𝓝 β) := tendsto_const_nhds
  have hsum : Tendsto (fun k => p k 0 + deriv (p k) (t k) * β) atTop (𝓝 a) := by
    simpa only [zero_mul, add_zero] using hzero.add (hlim.mul hconst)
  apply hsum.congr'
  refine Eventually.of_forall fun k => ?_
  change p k 0 + deriv (p k) (t k) * β = p k β
  have hstep : deriv (p k) (t k) * β = p k β - p k 0 :=
    (eq_div_iff (ne_of_gt hβ)).mp (by simpa only [sub_zero] using heq k)
  rw [hstep]
  ring

end OMA.R_high_temp_ising_cardy_formula_triangular_R1
