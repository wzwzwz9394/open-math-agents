import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter MeasureTheory OMA.S_mo_485458
open scoped BigOperators Classical ENNReal Topology

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1

/-- Degree and spectral bounds imply universal rigidity for every generic placement. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ κ : ℝ, 0 < κ → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1, (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) →
    let D := (n : ℝ) * (p : ℝ)
    ∀ G : SimpleGraph (Fin n),
      (∀ i, D / 2 ≤ (G.degree i : ℝ) ∧ (G.degree i : ℝ) ≤ 2 * D) →
      (∀ z : Fin n → ℝ,
        (∑ i, (∑ j, ((if G.Adj i j then (1 : ℝ) else 0) - (p : ℝ)) * z j) ^ 2) ≤
          D ^ (3 / 2 : ℝ) * ∑ j, z j ^ 2) →
      GenericallyUniversallyRigid G d

/-- The degree and spectral bounds hold with high probability at polynomial average degree. -/
def H2 : Prop :=
  ∀ (κ δ : ℝ), 0 < κ → 0 < δ → ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1, (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) →
    let D := (n : ℝ) * (p : ℝ)
    1 - δ < (SimpleGraph.binomialRandom (Fin n) p).real
      {G | (∀ i, D / 2 ≤ (G.degree i : ℝ) ∧ (G.degree i : ℝ) ≤ 2 * D) ∧
        ∀ z : Fin n → ℝ,
          (∑ i, (∑ j, ((if G.Adj i j then (1 : ℝ) else 0) - (p : ℝ)) * z j) ^ 2) ≤
            D ^ (3 / 2 : ℝ) * ∑ j, z j ^ 2}

section

private theorem polynomial_scale (B : ℕ) (hB : 0 < B) (r : ℝ) (hr : 0 < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (p : Set.Icc (0 : ℝ) 1) (a b : ℕ),
      a < b → b ≤ B → r < (n : ℝ) ^ a * (p : ℝ) ^ b →
      (n : ℝ) ^ (-1 + 1 / (2 * (B : ℝ))) ≤ (p : ℝ) := by
  let κ : ℝ := 1 / (2 * (B : ℝ))
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκB : κ * (B : ℝ) = 1 / 2 := by dsimp [κ]; field_simp
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp tendsto_natCast_atTop_atTop
  have hEv : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (-(1 / 2 : ℝ)) < r :=
    hT.eventually (Iio_mem_nhds hr)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEv
  refine ⟨max N 1, fun n hn p a b hab hb hs => ?_⟩
  have hnOne : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnOne
  by_contra! hp
  have hGap : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (show a + 1 ≤ b by omega)
  have hκb : κ * (b : ℝ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hb) hκ.le).trans_eq hκB
  have hExp : (a : ℝ) + (-1 + κ) * b ≤ -(1 / 2 : ℝ) := by nlinarith only [hGap, hκb]
  have hSmall : (n : ℝ) ^ a * (p : ℝ) ^ b ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := calc
    _ ≤ (n : ℝ) ^ a * ((n : ℝ) ^ (-1 + κ)) ^ b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.2.1 hp.le _) (by positivity)
    _ = (n : ℝ) ^ ((a : ℝ) + (-1 + κ) * b) := by
      rw [Real.rpow_add hnPos (a : ℝ) ((-1 + κ) * (b : ℝ)), Real.rpow_natCast,
        Real.rpow_mul_natCast hnPos.le]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnOne hExp
  exact (not_lt_of_ge (hSmall.trans (hN n ((le_max_left _ _).trans hn)).le)) hs

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro hRigid hRandom d hd δ hδ _
  refine ⟨1, zero_lt_one, ?_⟩
  intro K r M hr _
  let B := 4 * d * K + 1
  let κ : ℝ := 1 / (2 * (B : ℝ))
  have hB : 0 < B := Nat.succ_pos _
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨N₁, hN₁⟩ := hRigid d hd κ hκ
  obtain ⟨N₂, hN₂⟩ := hRandom κ δ hκ hδ
  obtain ⟨N₃, hN₃⟩ := polynomial_scale B hB r hr
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn p _ _ hUpper
  dsimp only
  intro J hDense hDensity _ _ hScale _ _ _
  exfalso
  have hSize : J.1.val ≤ K := Nat.lt_succ_iff.mp J.1.isLt
  have hCount : J.2.edgeSet.ncard ≤ B :=
    hDensity.trans ((Nat.mul_le_mul_left _ hSize).trans (Nat.le_succ _))
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hp := hN₃ n hn₃ p J.1.val J.2.edgeSet.ncard hDense hCount hScale
  have hGraph := hN₂ n hn₂ p hp
  have hGood (G : SimpleGraph (Fin n)) := hN₁ n hn₁ p hp G
  have hLower : 1 - δ < (rigidityProbability n d p).toReal :=
    hGraph.trans_le (measureReal_mono (fun G hG => hGood G hG.1 hG.2))
  exact (not_le_of_gt hLower) hUpper

end

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
