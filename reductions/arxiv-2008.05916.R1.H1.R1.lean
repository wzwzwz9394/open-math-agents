import OMAReductions.R_arxiv_2008_05916_R1

/-!
# Reduction of arxiv-2008.05916.R1.H1 to vanishing excess quadratic spectral energy outside the unit disk

For every `z : ℂ`, `0 ≤ max 0 (min 1 (2 - ‖z‖)) ≤ 1` and `1 - max 0 (min 1 (2 - ‖z‖)) ≤ max 0 (‖z‖^2 - 1)`.
Summing over the `n` characteristic roots over `ℂ` (`n ≥ 1`) bounds `1 - esmIntegral A cutoff` by
`esmIntegral A (fun z => max 0 (‖z‖^2 - 1))`.
-/

namespace OMA.R_arxiv_2008_05916_R1_H1_R1

open MeasureTheory ProbabilityTheory Filter OMA.S_arxiv_2008_05916

/-- Deterministic spectral-measure sandwich bounding the cutoff deficit by `max 0 (‖z‖^2 - 1)`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ,
    esmIntegral A (fun z : ℂ => max (0 : ℝ) (min 1 (2 - ‖z‖))) ≤ 1 ∧
    1 - esmIntegral A (fun z : ℂ => max (0 : ℝ) (min 1 (2 - ‖z‖))) ≤
      esmIntegral A (fun z : ℂ => max (0 : ℝ) (‖z‖ ^ 2 - 1))

/-- Almost sure vanishing of the empirical spectral excess `max 0 (‖z‖^2 - 1)` outside the unit disk. -/
def H2 : Prop :=
  ∀ (Ω : Type) [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    (x y : ℤ → Ω → ℝ),
    (∀ a, Measurable (x a)) → (∀ b, Measurable (y b)) →
    iIndepFun (fun i : ℤ ⊕ ℤ => Sum.elim x y i) volume →
    (∀ a b, IdentDistrib (x a) (x b) volume volume) →
    (∀ a b, IdentDistrib (y a) (y b) volume volume) →
    (∀ a, MemLp (x a) 2 volume ∧ ∫ ω, x a ω = 0 ∧ ∫ ω, (x a ω) ^ 2 = 1) →
    (∀ b, MemLp (y b) 2 volume ∧ ∫ ω, y b ω = 0 ∧ ∫ ω, (y b ω) ^ 2 = 1) →
    ∀ᵐ ω, Tendsto (fun n : ℕ =>
      esmIntegral (scaledM (fun a => x a ω) (fun b => y b ω) n)
        (fun z : ℂ => max (0 : ℝ) (‖z‖ ^ 2 - 1)))
        atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_arxiv_2008_05916_R1.H1 := by
  intro h1 h2 Ω _ _ x y hmx hmy hind hidx hidy hLpx hLpy
  filter_upwards [h2 Ω x y hmx hmy hind hidx hidy hLpx hLpy] with ω hω
  have hlo_lim : Tendsto (fun n : ℕ =>
      1 - esmIntegral (scaledM (fun a => x a ω) (fun b => y b ω) n)
        (fun z : ℂ => max (0 : ℝ) (‖z‖ ^ 2 - 1))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := (h1 n hn (scaledM (fun a => x a ω) (fun b => y b ω) n)).2
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (h1 n hn (scaledM (fun a => x a ω) (fun b => y b ω) n)).1

end OMA.R_arxiv_2008_05916_R1_H1_R1
