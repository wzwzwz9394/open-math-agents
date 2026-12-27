import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2

open Finset Filter
open scoped Topology

theorem machin : 4 * Real.arctan (1/5 : ℝ) - Real.arctan (1/239 : ℝ) = Real.pi / 4 := by
  have h1 : Real.arctan (1/5 : ℝ) + Real.arctan (1/5 : ℝ) = Real.arctan (5/12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h2 : Real.arctan (5/12 : ℝ) + Real.arctan (5/12 : ℝ) = Real.arctan (120/119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h3 : Real.arctan (120/119 : ℝ) + Real.arctan (-(1/239 : ℝ)) = Real.arctan 1 := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  rw [Real.arctan_neg, Real.arctan_one] at h3
  linarith only [h1, h2, h3]

theorem arctan_series (k p : ℕ) (hk : 2 ≤ k) :
    (∑ i ∈ range (2*p), (-1 : ℝ)^i * ((1/(k:ℝ))^(2*i+1) / (2*i+1 : ℕ))) ≤ Real.arctan (1/(k:ℝ)) ∧
    Real.arctan (1/(k:ℝ)) ≤
      ∑ i ∈ range (2*p+1), (-1 : ℝ)^i * ((1/(k:ℝ))^(2*i+1) / (2*i+1 : ℕ)) := by
  let x : ℝ := 1/k
  have hk' : (1:ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hx : 0 < x := by dsimp [x]; positivity
  have h1 : x < 1 := (div_lt_one (by linarith : (0:ℝ)<k)).mpr hk'
  let f (i : ℕ) := x^(2*i+1)/(2*i+1 : ℕ)
  have ha : Antitone f := by
    intro i j hij
    dsimp only [f]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one hx.le h1.le (by omega)
    · exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have hconv : Tendsto (fun n => ∑ i ∈ range n, (-1)^i * f i) atTop (𝓝 (Real.arctan x)) := by
    simpa only [f, ← mul_div_assoc] using
      (Real.hasSum_arctan (by simpa [Real.norm_eq_abs, abs_of_pos hx] using h1)).tendsto_sum_nat
  exact ⟨ha.alternating_series_le_tendsto hconv p, ha.tendsto_le_alternating_series hconv p⟩

end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2

open OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  let arctanTerm (k j : ℕ) : ℚ := (-1)^j * (1/(k : ℚ))^(2*j+1) / (2*j+1 : ℕ)
  let arctanPartial (k : ℕ) : ℕ → ℚ := Nat.rec 0 (fun j v => v + arctanTerm k j)
  have hreal (k j : ℕ) :
      Rat.cast (K := ℝ) (arctanPartial k j) = ∑ i ∈ Finset.range j,
        (-1)^i * ((1/(k:ℝ))^(2*i+1) / (2*i+1 : ℕ)) := by
    induction j with
    | zero => simp [arctanPartial]
    | succ j ih =>
      change ((arctanPartial k j + arctanTerm k j : ℚ) : ℝ) = _
      rw [Rat.cast_add, ih, Finset.sum_range_succ]
      congr 1; simp [arctanTerm, mul_div_assoc]
  have h5 := arctan_series 5 34 (by decide)
  have h239 := arctan_series 239 11 (by decide)
  rw [← hreal, ← hreal] at h5 h239
  have hlo : (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280348 : ℚ) / 10^88 ≤
      4 * (4 * arctanPartial 5 68 - arctanPartial 239 23) := by
    dsimp -iota only [arctanPartial, arctanTerm]
    decide +kernel
  have hhi : 4 * (4 * arctanPartial 5 69 - arctanPartial 239 22) ≤
      (31415926535897932384626433832795028841971693993751058209749445923078164062862089986280349 : ℚ) / 10^88 := by
    dsimp -iota only [arctanPartial, arctanTerm]
    decide +kernel
  have hloR := (Rat.cast_le (K := ℝ)).mpr hlo
  have hhiR := (Rat.cast_le (K := ℝ)).mpr hhi
  push_cast at hloR hhiR
  have hm := machin
  constructor <;> linarith only [h5.1, h5.2, h239.1, h239.2, hloR, hhiR, hm]
