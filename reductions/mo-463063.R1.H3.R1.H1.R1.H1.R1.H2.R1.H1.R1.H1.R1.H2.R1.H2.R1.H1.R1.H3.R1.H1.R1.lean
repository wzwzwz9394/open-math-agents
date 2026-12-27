import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Fixed observation windows use a kinetic comparison with a threshold for each window.
Later windows use separate particle and kinetic decay estimates. Gaussian damping
bounds the collisionless reference uniformly in particle count. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped Interval InnerProductSpace

open private phase box canonical averageMode frequency horizon canonicalFinite averageIntegrable from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private grid from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open private IsKinetic from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
open private tuned PairJumps weakMode fin_telescope wall_jump mode_continuousOn free_continuous from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def freeMode (r ε : ℝ) (m k : ℕ) (t : ℝ) : ℝ :=
  ∫ z : phase m, averageMode (tuned k ε) (z.1 + t • z.2) ∂canonical m (box r) ε

private def ExpectedMode (r ε : ℝ) (m k : ℕ) (t u : ℝ) : Prop :=
  ∃ Φ : phase m → Config m, Measurable Φ ∧
    (∀ᵐ z ∂canonical m (box r) ε, Reaches (box r) ε t z.1 z.2 (Φ z)) ∧
    u = ∫ z, averageMode (tuned k ε) (Φ z) ∂canonical m (box r) ε

private lemma pairJumps_value {m : ℕ} {r ε T : ℝ} (hε : ε < 1) (k : ℕ)
    {x v y : Config m} {J : ℝ}
    (h : PairJumps (box r) ε (tuned k ε) T x v y J) :
    J = averageMode (tuned k ε) y - averageMode (tuned k ε) (x + T • v) := by
  classical
  obtain ⟨l, t, q, w, ⟨hmono, ht0, htT, hq0, hqy, hw0, hseg, hcol⟩, hJ⟩ := h
  rw [hJ]
  let g : Fin (l + 1) → ℝ := fun e =>
    averageMode (tuned k ε) (q e.castSucc + (T - t e.castSucc) • w e)
  have hg : ∀ e : Fin (l + 1),
      g e = averageMode (tuned k ε) (q e.succ + (T - t e.succ) • w e) := by
    intro e
    dsimp only [g]
    congr 1
    rw [(hseg e).1]
    module
  have h0 : g 0 = averageMode (tuned k ε) (x + T • v) := by
    dsimp only [g]
    rw [Fin.castSucc_zero, hq0, ht0, hw0, sub_zero]
  have hlast : g (Fin.last l) = averageMode (tuned k ε) y := by
    rw [hg, Fin.succ_last, hqy, htT, sub_self, zero_smul, add_zero]
  rw [← h0, ← hlast, ← fin_telescope g]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hjump : g e.succ - g e.castSucc =
      averageMode (tuned k ε) (q e.castSucc.succ + (T - t e.castSucc.succ) • w e.succ) -
        averageMode (tuned k ε)
          (q e.castSucc.succ + (T - t e.castSucc.succ) • w e.castSucc) := by
    rw [hg e.castSucc]
    rfl
  rw [hjump]
  split_ifs with hpair
  · rfl
  · obtain ⟨u, hu, -, -, hrefl⟩ := hcol e
    rcases hu with ⟨i, d, hwall, hu⟩ | ⟨i, j, hij, hs, -⟩
    · rw [wall_jump hε k hwall hu hrefl, sub_self]
    · exact absurd ⟨i, j, hij, hs⟩ hpair

private lemma bounded_uniform (P : ℕ → ℕ → Prop)
    (h : ∀ j, ∃ N, ∀ n ≥ N, P j n) :
    ∀ J, ∃ N, ∀ j ≤ J, ∀ n ≥ N, P j n := by
  intro J
  induction J with
  | zero =>
    obtain ⟨N, hN⟩ := h 0
    exact ⟨N, fun j hj n hn => (Nat.eq_zero_of_le_zero hj) ▸ hN n hn⟩
  | succ J ih =>
    obtain ⟨N, hN⟩ := ih
    obtain ⟨M, hM⟩ := h (J + 1)
    refine ⟨max N M, fun j hj n hn => ?_⟩
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hN j (Nat.le_of_lt_succ hj) n ((le_max_left _ _).trans hn)
    · exact hM n ((le_max_right _ _).trans hn)

private lemma window_bound {g : ℝ → ℝ} {S T C : ℝ} (hST : S ≤ T)
    (h : ∀ t ∈ Icc S T, |g t| ≤ C) :
    |∫ t in S..T, g t| ≤ C * (T - S) := by
  rw [← Real.norm_eq_abs, ← abs_of_nonneg (sub_nonneg.mpr hST)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
  rw [uIoc_of_le hST] at ht
  simpa only [Real.norm_eq_abs] using h t (Ioc_subset_Icc_self ht)

/-- Compare the particle and kinetic corrections on each fixed observation interval. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β S T : ℝ), 0 < η → 0 < β → 0 < S → S ≤ T → ∃ N : ℕ,
      ∀ (n : ℕ) (ε : ℝ) (F : ℝ → Plane → Plane → ℝ),
        N ≤ n → cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        IsKinetic r (((n + 2 : ℕ) : ℝ) * ε) A β F →
        ∀ g : ℝ → ℝ,
          (∀ t ∈ Icc S T, ExpectedMode r ε (n + 2) k t (g t + freeMode r ε (n + 2) k t)) →
          |(∫ t in S..T, g t) - ∫ t in S..T, weakMode r (((n + 2 : ℕ) : ℝ) * ε) k F t| ≤
            η * (T - S)

/-- Decay of canonical particle mode averages up to the kinetic horizon. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η ℓ : ℝ), 0 < η → 0 < ℓ → ℓ ≤ 1 / 2 → ∃ (N : ℕ) (L : ℝ), 0 ≤ L ∧
      ∀ (n : ℕ) (ε S T : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
        L ≤ S → T ≤ horizon n → T - S = ℓ →
        ∀ u : ℝ → ℝ, (∀ t ∈ Icc S T, ExpectedMode r ε (n + 2) k t (u t)) →
          |∫ t in S..T, u t| ≤ η * ℓ

/-- Decay of the accumulated weak kinetic correction on late observation intervals. -/
def H3 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η A β ℓ : ℝ), 0 < η → 0 < β → 0 < ℓ → ℓ ≤ 1 / 2 → ∃ L ≥ (0 : ℝ),
      ∀ c ∈ Icc cMin cMax, ∀ F : ℝ → Plane → Plane → ℝ, IsKinetic r c A β F →
        ∀ S T : ℝ, L ≤ S → T - S = ℓ →
          |∫ t in S..T, weakMode r c k F t| ≤ η * ℓ

/-- Uniform Gaussian damping of the tuned collisionless reference. -/
def H4 : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ L ≥ (0 : ℝ),
    ∀ (r ε : ℝ) (m : ℕ) (t : ℝ), 0 < m → 0 ≤ ε → ε ≤ 1 / 2 → L ≤ t →
      |freeMode r ε m k t| ≤ η

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro hFixed hParticle hKinetic hFree r cMin cMax hr hc hcc k d η A β ℓ hη hβ hℓ hℓhalf
  let δ := η / 3
  have hδ : 0 < δ := by positivity
  obtain ⟨Nₚ, Lₚ, hLₚ, hₚ⟩ := hParticle r cMin cMax hr hc hcc k δ ℓ hδ hℓ hℓhalf
  obtain ⟨Lₖ, hLₖ, hₖ⟩ := hKinetic r cMin cMax hr hc hcc k δ A β ℓ hδ hβ hℓ hℓhalf
  obtain ⟨L𝒻, hL𝒻, h𝒻⟩ := hFree k δ hδ
  let L := max Lₚ (max Lₖ L𝒻)
  let T := grid d
  let S (j : ℕ) := T j - ℓ
  have hT (j : ℕ) : 1 ≤ T j := by
    dsimp [T, grid]
    exact le_add_of_nonneg_right (by positivity)
  have hS (j : ℕ) : 0 < S j := by dsimp [S]; linarith [hT j]
  have hST (j : ℕ) : S j ≤ T j := by dsimp [S]; linarith
  have hlen (j : ℕ) : T j - S j = ℓ := by dsimp [S]; ring
  obtain ⟨J, hJ⟩ := exists_nat_ge ((L + ℓ) * ((d : ℝ) + 1))
  have hlate (j : ℕ) (hj : J < j) : L ≤ S j := by
    have hd : 0 < (d : ℝ) + 1 := by positivity
    have hjr : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.le
    have h := (le_div_iff₀ hd).mpr (hJ.trans hjr)
    have heq : T j = 1 + (j : ℝ) / ((d : ℝ) + 1) := by
      dsimp [T, grid]
      ring
    dsimp [S]
    linarith
  let P (j n : ℕ) : Prop :=
    ∀ (ε : ℝ) (F : ℝ → Plane → Plane → ℝ),
      cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax →
      IsKinetic r (((n + 2 : ℕ) : ℝ) * ε) A β F →
      ∀ g : ℝ → ℝ,
        (∀ t ∈ Icc (S j) (T j), ExpectedMode r ε (n + 2) k t
          (g t + freeMode r ε (n + 2) k t)) →
        |(∫ t in (S j)..(T j), g t) - ∫ t in (S j)..(T j),
          weakMode r (((n + 2 : ℕ) : ℝ) * ε) k F t| ≤ η * (T j - S j)
  have hP (j : ℕ) : ∃ N, ∀ n ≥ N, P j n := by
      obtain ⟨N, hN⟩ := hFixed r cMin cMax hr hc hcc k η A β (S j) (T j) hη hβ (hS j) (hST j)
      exact ⟨N, fun n hn ε F => hN n ε F hn⟩
  obtain ⟨N₀, h₀⟩ := bounded_uniform P hP J
  obtain ⟨Nε, hNε⟩ := exists_nat_ge (2 * cMax)
  refine ⟨max N₀ (max Nε Nₚ), ?_⟩
  intro n ε j F hn hlo hhi hTh hF g hg
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hnε : Nε ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnₚ : Nₚ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hm : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hε : 0 ≤ ε := (pos_of_mul_pos_right (hc.trans_le hlo) hm.le).le
  have hε₂ : ε ≤ 1 / 2 := by
    have hcast : (Nε : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast hnε.trans (by omega)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply le_of_mul_le_mul_left _ hm
    calc
      ((n + 2 : ℕ) : ℝ) * (ε * 2) = (((n + 2 : ℕ) : ℝ) * ε) * 2 := by ring
      _ ≤ cMax * 2 := mul_le_mul_of_nonneg_right hhi (by norm_num)
      _ ≤ ((n + 2 : ℕ) : ℝ) * 1 := by linarith [hNε.trans hcast]
  have hExpected (t : ℝ) (ht : t ∈ Icc (S j) (T j)) :
      ExpectedMode r ε (n + 2) k t (g t + freeMode r ε (n + 2) k t) := by
    obtain ⟨Φ, Jump, hΦm, _, hJump, hgEq⟩ := hg t ht
    refine ⟨Φ, hΦm, hJump.mono (fun z hz => ?_), ?_⟩
    · rcases hz with ⟨l, τ, q, w, hreach, _⟩
      exact ⟨l, τ, q, w, hreach⟩
    · have := canonicalFinite (n + 2) (box r) ε
      have hmeas : Measurable (fun z : phase (n + 2) => z.1 + t • z.2) := by fun_prop
      have heq : (∫ z, Jump z ∂canonical (n + 2) (box r) ε) =
          (∫ z, averageMode (tuned k ε) (Φ z) ∂canonical (n + 2) (box r) ε) -
            freeMode r ε (n + 2) k t := by
        unfold freeMode
        rw [← integral_sub (averageIntegrable hΦm _) (averageIntegrable hmeas _)]
        refine integral_congr_ae ?_
        filter_upwards [hJump] with z hz
        exact pairJumps_value (by linarith) k hz
      linarith only [hgEq, heq]
  change |(∫ t in (S j)..(T j), g t) - ∫ t in (S j)..(T j),
    weakMode r (((n + 2 : ℕ) : ℝ) * ε) k F t| ≤ η * ℓ
  by_cases hj : j ≤ J
  · rw [← hlen j]
    exact h₀ j hj n hn₀ ε F hlo hhi hF g hExpected
  · have hLS := hlate j (lt_of_not_ge hj)
    have hLₚS : Lₚ ≤ S j := (le_max_left _ _).trans hLS
    have hLₖS : Lₖ ≤ S j := ((le_max_left _ _).trans (le_max_right _ _)).trans hLS
    have hL𝒻S : L𝒻 ≤ S j := ((le_max_right _ _).trans (le_max_right _ _)).trans hLS
    let e (t : ℝ) := g t + freeMode r ε (n + 2) k t
    have hb : 0 < tuned k ε := div_pos (by unfold frequency; positivity) (by linarith)
    have he : |∫ t in (S j)..(T j), e t| ≤ δ * ℓ :=
      hₚ n ε (S j) (T j) hnₚ hlo hhi hLₚS hTh (hlen j) e hExpected
    have hei : IntervalIntegrable e volume (S j) (T j) :=
      (mode_continuousOn (R := box r) (ε := ε) (f := e) (by omega) hb (hS j)
        hExpected).intervalIntegrable_of_Icc (hST j)
    have hfreei : IntervalIntegrable (freeMode r ε (n + 2) k) volume (S j) (T j) :=
      (free_continuous (box r) ε (tuned k ε) (n + 2) (by omega)).intervalIntegrable _ _
    have hfree : |∫ t in (S j)..(T j), freeMode r ε (n + 2) k t| ≤ δ * ℓ := by
      rw [← hlen j]
      exact window_bound (hST j) fun t ht =>
        h𝒻 r ε (n + 2) t (by omega) hε hε₂ (hL𝒻S.trans ht.1)
    have hp : |∫ t in (S j)..(T j), g t| ≤ (δ + δ) * ℓ := by
      have hsplit : (∫ t in (S j)..(T j), g t) =
          (∫ t in (S j)..(T j), e t) - ∫ t in (S j)..(T j), freeMode r ε (n + 2) k t := by
        rw [← intervalIntegral.integral_sub hei hfreei]
        simp only [e, add_sub_cancel_right]
      rw [hsplit]
      exact (abs_sub _ _).trans ((add_le_add he hfree).trans_eq (by ring))
    have hk := hₖ _ ⟨hlo, hhi⟩ F hF (S j) (T j) hLₖS (hlen j)
    exact (abs_sub _ _).trans ((add_le_add hp hk).trans_eq (by dsimp [δ]; ring))

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
