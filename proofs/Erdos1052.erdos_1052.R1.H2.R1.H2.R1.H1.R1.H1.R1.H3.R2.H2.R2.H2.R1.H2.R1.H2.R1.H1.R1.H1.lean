import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @huurou

open scoped BigOperators

-- 補題の著者: @bioshazard
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/29abac24ba0ec52506c8bb98e843b314a31199da/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R2.H1.R1.lean#L143-L165 (via LTS Wiki)
private theorem prime_floor (S : Finset ℕ) (hden : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {q : ℕ} (hq : q ∈ S) : 2101 * (S.card + 2) + 2097 ≤ 4 * q := by
  let f (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have h1 (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    have hp' : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hden p hp
    dsimp [f]
    rw [le_div_iff₀ (by linarith : 0 < (p : ℚ) - 2 - (S.card : ℚ)), one_mul]
    have hc : 0 ≤ (S.card : ℚ) := by positivity
    linarith
  have hqle : f q ≤ ∏ p ∈ S, f p := by
    calc
      f q = ∏ p ∈ ({q} : Finset ℕ), f p := (Finset.prod_singleton _ _).symm
      _ ≤ ∏ p ∈ S, f p := Finset.prod_le_prod_of_subset_of_one_le
        (Finset.singleton_subset_iff.mpr hq)
        (fun p hp => (h1 p ((Finset.singleton_subset_iff.mpr hq) hp)).trans' zero_le_one)
        (fun p hp _ => h1 p hp)
  have hq' : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hden q hq
  have hh := hqle.trans hcap
  dsimp [f] at hh
  rw [div_le_iff₀ (by linarith : 0 < (q : ℚ) - 2 - (S.card : ℚ))] at hh
  have hb : (2101 : ℚ) * ((S.card : ℚ) + 2) + 2097 ≤ 4 * (q : ℚ) := by linarith
  exact_mod_cast hb

-- 証明方針は別の分割での証明 (PR #377069、PR #377536) と同じく、r の上下限の矛盾を使う。
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro r hr300 _ U d
  refine ⟨0, 0, ?_⟩
  intro n _ _ S _ hden hcap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr
  -- 積の上限から得た r の下限は、仮定 r ≤ 300 と矛盾する。
  have hfloor := prime_floor S (fun z hz => (hden z hz).2) hcap hr
  have h2097 : 2097 ≤ 4 * r :=
    (Nat.le_add_left 2097 (2101 * (S.card + 2))).trans hfloor
  have h1200 : 4 * r ≤ 1200 := Nat.mul_le_mul_left 4 hr300
  exact False.elim ((by decide : ¬ 2097 ≤ 1200) (h2097.trans h1200))
