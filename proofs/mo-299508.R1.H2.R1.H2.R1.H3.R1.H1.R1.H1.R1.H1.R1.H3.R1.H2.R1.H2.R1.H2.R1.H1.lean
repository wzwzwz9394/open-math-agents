import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Asymptotics
open scoped Topology


namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

private noncomputable def scale (k m : ℕ) : ℝ :=
  (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))

private noncomputable def height (k m : ℕ) : ℕ := ⌊scale k m⌋₊

private noncomputable def modulus (m : ℕ) : ℕ := max 1 ⌊Real.log (m : ℝ)⌋₊

private def denominatorCap (h : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (Nat.sqrt h))

private def indices (h : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (denominatorCap h)).product (Finset.Icc 1 (denominatorCap h))

private noncomputable def center (m : ℕ) (uv : ℕ × ℕ) : ℝ :=
  Real.sqrt (Real.sqrt ((m : ℝ) * uv.2 / uv.1))

private noncomputable def radius (k m : ℕ) : ℝ :=
  let S := Real.sqrt (scale k m)
  S * Real.sqrt S / modulus m

private def window (z R : ℝ) : Set ℕ :=
  Set.Icc ⌊max 0 (z - R)⌋₊ ⌊z + R⌋₊

private def windows (k m : ℕ) : Set ℕ :=
  ⋃ uv ∈ indices (height k m), window (center m uv) (radius k m)

private lemma window_card {z R : ℝ} (hz : 0 ≤ z) (hR : 0 ≤ R) :
    ((window z R).ncard : ℝ) ≤ 2 * R + 2 := by
  unfold window
  rw [Set.ncard_Icc_nat]
  let l := ⌊max 0 (z - R)⌋₊
  let u := ⌊z + R⌋₊
  have hlu : l ≤ u := Nat.floor_mono (max_le (by positivity) (by linarith))
  have hu : (u : ℝ) ≤ z + R := Nat.floor_le (by positivity)
  have hl : z - R < (l : ℝ) + 1 :=
    (le_max_right 0 _).trans_lt (Nat.lt_floor_add_one _)
  change ((u + 1 - l : ℕ) : ℝ) ≤ _
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  linarith

private lemma radius_nonneg (k m : ℕ) : 0 ≤ radius k m := by
  unfold radius
  positivity

private lemma cast_sqrt_le (n : ℕ) : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) :=
  (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).2 (by exact_mod_cast Nat.sqrt_le' n)

private lemma index_card {k m : ℕ} :
    ((indices (height k m)).card : ℝ) ≤ Real.sqrt (Real.sqrt (scale k m)) := by
  let h := height k m
  have hh : (h : ℝ) ≤ scale k m := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hc : (denominatorCap h : ℝ) ^ 2 ≤ (Nat.sqrt (Nat.sqrt h) : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (Nat.sqrt (Nat.sqrt h))
  let s := Finset.Icc 1 (denominatorCap h)
  have hs : s.card = denominatorCap h := by simp [s]
  change ((s ×ˢ s).card : ℝ) ≤ _
  rw [Finset.card_product, hs, Nat.cast_mul, ← pow_two]
  exact hc.trans ((cast_sqrt_le _).trans (Real.sqrt_le_sqrt
    ((cast_sqrt_le h).trans (Real.sqrt_le_sqrt hh))))

private lemma count (k m : ℕ) :
    ((windows k m).ncard : ℝ) ≤
      Real.sqrt (Real.sqrt (scale k m)) * (2 * radius k m + 2) := by
  let I := indices (height k m)
  let F := fun uv => window (center m uv) (radius k m)
  calc
    _ ≤ ∑ uv ∈ I, ((F uv).ncard : ℝ) := by
      exact_mod_cast I.set_ncard_biUnion_le F
    _ ≤ ∑ _uv ∈ I, (2 * radius k m + 2) :=
      Finset.sum_le_sum fun uv _ => window_card (Real.sqrt_nonneg _) (radius_nonneg k m)
    _ = (I.card : ℝ) * (2 * radius k m + 2) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right index_card (by linarith [radius_nonneg k m])

private theorem cancellation : ∀ k : ℕ, 6 ≤ k →
    Tendsto (fun m : ℕ => ((windows k m).ncard : ℝ) / scale k m) atTop (𝓝 0) := by
  intro k hk
  have hkReal : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmod : Tendsto modulus atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) (tendsto_nat_floor_atTop.comp hlog)
  have hmodReal : Tendsto (fun m : ℕ => (modulus m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmod
  have hscale : Tendsto (scale k) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hkReal)).comp tendsto_natCast_atTop_atTop
  have hroot := Real.tendsto_sqrt_atTop.comp hscale
  have hquarter := Real.tendsto_sqrt_atTop.comp hroot
  have hdiv1 : Tendsto (fun m : ℕ => (2 : ℝ) / modulus m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hmodReal
  have hdiv2 : Tendsto
      (fun m : ℕ => (2 : ℝ) / (Real.sqrt (scale k m) * Real.sqrt (Real.sqrt (scale k m))))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hroot.atTop_mul_atTop₀ hquarter)
  have hlim := hdiv1.add hdiv2
  simp only [add_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
  let M := scale k m
  let S := Real.sqrt M
  let T := Real.sqrt S
  let w := (modulus m : ℝ)
  have hM : 1 ≤ M := Real.one_le_rpow (by exact_mod_cast hm) (by positivity)
  have hS : 1 ≤ S := Real.one_le_sqrt.mpr hM
  have hT : 1 ≤ T := Real.one_le_sqrt.mpr hS
  have hw : 1 ≤ w := by
    change (1 : ℝ) ≤ (modulus m : ℝ)
    exact_mod_cast (show 1 ≤ modulus m from le_max_left _ _)
  have hS2 : S ^ 2 = M := Real.sq_sqrt (by linarith)
  have hT2 : T ^ 2 = S := Real.sq_sqrt (by linarith)
  change ((windows k m).ncard : ℝ) / M ≤ 2 / w + 2 / (S * T)
  calc
    _ ≤ T * (2 * (S * T / w) + 2) / M :=
      div_le_div_of_nonneg_right (count k m) (by linarith)
    _ = _ := by
      field_simp [show M ≠ 0 by linarith, show S ≠ 0 by linarith,
        show T ≠ 0 by linarith, show w ≠ 0 by linarith]
      rw [← hS2, ← hT2]
      ring
end OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1.cancellation
