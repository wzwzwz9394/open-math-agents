-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2110_12482

namespace OMA.R_arxiv_2110_12482_R1

open MeasureTheory
open scoped BigOperators ENNReal

/-- Multilinear paraboloid Fourier extension estimate across all dimensions `d ≥ 1`,
all multilinearities `2 ≤ k ≤ d + 1`, all compact transversal caps `U`, all `2 ≤ p ≤ ⊤`,
and all finite `q` with `2 * k ≤ q < ⊤` (so `q / k ≥ 2`), including the sharp bilinear
`L² × L² → L²` endpoint `k = 2, p = 2, q = 4`. -/
def H1 : Prop :=
  ∀ (d k : ℕ), 2 ≤ k → k ≤ d + 1 →
    ∀ (U : Fin k → Set (OMA.S_arxiv_2110_12482.Point d)),
      (∀ j, IsCompact (U j)) → OMA.S_arxiv_2110_12482.Transversal U →
      ∀ (p q : ℝ≥0∞), 2 ≤ p → 2 * (k : ℝ≥0∞) ≤ q → q ≠ ⊤ →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ g : Fin k → OMA.S_arxiv_2110_12482.Point d → ℂ,
            (∀ j, MemLp (g j) p (volume.restrict (U j))) →
            eLpNorm (fun x => ∏ j, OMA.S_arxiv_2110_12482.extendCap (U j) (g j) x) (q / k) volume ≤
              C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

/-- Remaining open core of Muscalu-Oliveira Conjecture 1.11: finite exponents `q < ⊤`
in the conjectured range where either `p < 2` or `q < 2 * k`. -/
def H2 : Prop :=
  ∀ (d k : ℕ), 2 ≤ k → k ≤ d + 1 →
    ∀ (U : Fin k → Set (OMA.S_arxiv_2110_12482.Point d)),
      (∀ j, IsCompact (U j) ∧ IsConnected (U j)) → OMA.S_arxiv_2110_12482.Transversal U →
      ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → q ≠ ⊤ →
        (p < 2 ∨ q < 2 * (k : ℝ≥0∞)) →
        OMA.S_arxiv_2110_12482.InConjecturedRange d k p q →
        ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ g : Fin k → OMA.S_arxiv_2110_12482.Point d → ℂ,
            (∀ j, MemLp (g j) p (volume.restrict (U j))) →
            eLpNorm (fun x => ∏ j, OMA.S_arxiv_2110_12482.extendCap (U j) (g j) x) (q / k) volume ≤
              C * ∏ j, eLpNorm (g j) p (volume.restrict (U j))

open OMA.S_arxiv_2110_12482

private lemma one_sub_inv_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 ≤ 1 - 1 / p.toReal := by
  by_cases hptop : p = ⊤
  · subst hptop
    norm_num
  · have hp1 : (1 : ℝ) ≤ p.toReal := by
      have h := ENNReal.toReal_mono hptop hp
      simpa using h
    have hinv : 1 / p.toReal ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hp1
    linarith

private lemma enorm_extendCap_le {d : ℕ} {U : Set (Point d)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : Point d → ℂ} (hg : MemLp g p (volume.restrict U)) (x : Point d × ℝ) :
    ‖extendCap U g x‖ₑ ≤
      (volume U) ^ (1 - 1 / p.toReal) * eLpNorm g p (volume.restrict U) := by
  have h1 : ‖extendCap U g x‖ₑ ≤ ∫⁻ ξ in U, ‖g ξ‖ₑ := by
    unfold extendCap
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    refine lintegral_congr fun ξ => ?_
    rw [enorm_mul]
    have hexp : ‖Complex.exp
        ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j) ^ 2)) : ℝ) * Complex.I)‖ₑ = 1 := by
      rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
    rw [hexp, mul_one]
  have h2 : ∫⁻ ξ in U, ‖g ξ‖ₑ = eLpNorm g 1 (volume.restrict U) :=
    eLpNorm_one_eq_lintegral_enorm.symm
  have h3 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hg.aestronglyMeasurable
  rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one] at h3
  calc
    ‖extendCap U g x‖ₑ ≤ ∫⁻ ξ in U, ‖g ξ‖ₑ := h1
    _ = eLpNorm g 1 (volume.restrict U) := h2
    _ ≤ eLpNorm g p (volume.restrict U) * (volume U) ^ (1 - 1 / p.toReal) := h3
    _ = (volume U) ^ (1 - 1 / p.toReal) * eLpNorm g p (volume.restrict U) := mul_comm _ _

private lemma top_case {d k : ℕ}
    (U : Fin k → Set (Point d)) (hU : ∀ j, IsCompact (U j))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ g : Fin k → Point d → ℂ,
        (∀ j, MemLp (g j) p (volume.restrict (U j))) →
        eLpNorm (fun x => ∏ j, extendCap (U j) (g j) x) ((⊤ : ℝ≥0∞) / k) volume ≤
          C * ∏ j, eLpNorm (g j) p (volume.restrict (U j)) := by
  have hk_top : (⊤ : ℝ≥0∞) / (k : ℝ≥0∞) = ⊤ :=
    ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top k)
  rw [hk_top]
  have hexp_nonneg : 0 ≤ 1 - 1 / p.toReal := one_sub_inv_toReal_nonneg hp
  refine ⟨∏ j : Fin k, (volume (U j)) ^ (1 - 1 / p.toReal), ?_, ?_⟩
  · refine ENNReal.prod_lt_top fun j _ => ?_
    exact ENNReal.rpow_lt_top_of_nonneg hexp_nonneg (hU j).measure_lt_top.ne
  · intro g hg
    rw [eLpNorm_exponent_top, eLpNormEssSup_eq_essSup_enorm]
    refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun x => ?_)
    calc
      ‖∏ j : Fin k, extendCap (U j) (g j) x‖ₑ
          = ENNReal.ofReal ‖∏ j : Fin k, extendCap (U j) (g j) x‖ :=
            (ofReal_norm _).symm
      _ = ENNReal.ofReal (∏ j : Fin k, ‖extendCap (U j) (g j) x‖) := by
            rw [norm_prod]
      _ = ∏ j : Fin k, ‖extendCap (U j) (g j) x‖ₑ := by
            rw [ENNReal.ofReal_prod_of_nonneg (fun j _ => norm_nonneg _)]
            simp_rw [ofReal_norm]
      _ ≤ ∏ j : Fin k,
            ((volume (U j)) ^ (1 - 1 / p.toReal) * eLpNorm (g j) p (volume.restrict (U j))) :=
        Finset.prod_le_prod' fun j _ => enorm_extendCap_le hp (hg j) x
      _ = (∏ j : Fin k, (volume (U j)) ^ (1 - 1 / p.toReal)) *
            ∏ j : Fin k, eLpNorm (g j) p (volume.restrict (U j)) :=
        Finset.prod_mul_distrib

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2110_12482.main := by
  intro h1 h2 d k hk hkd U hU hT p q hp hq hrange
  by_cases hqtop : q = ⊤
  · subst hqtop
    exact top_case U (fun j => (hU j).1) hp
  · by_cases hcase : 2 ≤ p ∧ 2 * (k : ℝ≥0∞) ≤ q
    · exact h1 d k hk hkd U (fun j => (hU j).1) hT p q hcase.1 hcase.2 hqtop
    · have hlt : p < 2 ∨ q < 2 * (k : ℝ≥0∞) := by
        rw [not_and_or, not_le, not_le] at hcase
        exact hcase
      exact h2 d k hk hkd U hU hT p q hp hq hqtop hlt hrange

end OMA.R_arxiv_2110_12482_R1
