import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_density_R2
import Mathlib

open Finset

namespace OMA.P_Erdos357_R2_H1

private lemma strictMono_add_le {a : ℕ → ℕ} (ha : StrictMono a) (u d : ℕ) :
    a u + d ≤ a (u + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : a (u + d) < a (u + (d + 1)) := ha (by omega)
    omega

private lemma sqrt_jensen_gap {M : ℕ} (hM : 0 < M) {s : ℝ} (hs : 0 < s)
    {f : ℕ → ℝ} (hf : ∀ t < M, 0 ≤ f t)
    (havg : (∑ t ∈ range M, f t) / (M : ℝ) = s) :
    Real.sqrt s - (∑ t ∈ range M, Real.sqrt (f t)) / (M : ℝ) =
      (∑ t ∈ range M, (Real.sqrt (f t) - Real.sqrt s) ^ 2) / (2 * (M : ℝ) * Real.sqrt s) := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsum_f : ∑ t ∈ range M, f t = (M : ℝ) * s := by
    have := congrArg (· * (M : ℝ)) havg
    rw [div_mul_cancel₀ _ hMr.ne'] at this
    linarith
  have hterm : ∀ t ∈ range M,
      (Real.sqrt (f t) - Real.sqrt s) ^ 2 =
        f t + s - 2 * Real.sqrt s * Real.sqrt (f t) := by
    intro t ht
    have hft : 0 ≤ f t := hf t (mem_range.mp ht)
    have h1 : Real.sqrt (f t) ^ 2 = f t := Real.sq_sqrt hft
    have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    nlinarith
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum_f]
  have h2Mr : (2 * (M : ℝ) * Real.sqrt s) ≠ 0 := by positivity
  field_simp [hMr.ne', hsq.ne', h2Mr]
  nlinarith [Real.sq_sqrt hs.le]

private lemma sqrt_jensen_nonneg {M : ℕ} (hM : 0 < M) {s : ℝ} (hs : 0 < s)
    {f : ℕ → ℝ} (hf : ∀ t < M, 0 ≤ f t)
    (havg : (∑ t ∈ range M, f t) / (M : ℝ) = s) :
    0 ≤ Real.sqrt s - (∑ t ∈ range M, Real.sqrt (f t)) / (M : ℝ) := by
  rw [sqrt_jensen_gap hM hs hf havg]
  apply div_nonneg
  · exact Finset.sum_nonneg fun t _ => sq_nonneg _
  · positivity

private lemma sqrt_jensen_lower {M : ℕ} (hM : 0 < M) {s B ε : ℝ} (hs : 0 < s) (hsB : s ≤ B)
    (hε : 0 < ε) {f : ℕ → ℝ} (hf : ∀ t < M, 0 ≤ f t)
    (havg : (∑ t ∈ range M, f t) / (M : ℝ) = s)
    (hdev : ε / 2 < (∑ t ∈ range M, |f t - s|) / (M : ℝ)) :
    (ε / 2) ^ 2 / (8 * B * Real.sqrt B) <
      Real.sqrt s - (∑ t ∈ range M, Real.sqrt (f t)) / (M : ℝ) := by
  have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hB : 0 < B := lt_of_lt_of_le hs hsB
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsqB : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hsum_f : ∑ t ∈ range M, f t = (M : ℝ) * s := by
    have := congrArg (· * (M : ℝ)) havg
    rw [div_mul_cancel₀ _ hMr.ne'] at this
    linarith
  have habs_eq : ∑ t ∈ range M, |f t - s| =
      ∑ t ∈ range M, |Real.sqrt (f t) - Real.sqrt s| * (Real.sqrt (f t) + Real.sqrt s) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    have hft : 0 ≤ f t := hf t (mem_range.mp ht)
    have hdiff : f t - s = (Real.sqrt (f t) - Real.sqrt s) * (Real.sqrt (f t) + Real.sqrt s) := by
      have h1 : Real.sqrt (f t) ^ 2 = f t := Real.sq_sqrt hft
      have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      nlinarith
    rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs : (∑ t ∈ range M, |f t - s|) ^ 2 ≤
      (∑ t ∈ range M, (Real.sqrt (f t) - Real.sqrt s) ^ 2) *
      (∑ t ∈ range M, (Real.sqrt (f t) + Real.sqrt s) ^ 2) := by
    rw [habs_eq]
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range M)
      (fun t => |Real.sqrt (f t) - Real.sqrt s|)
      (fun t => Real.sqrt (f t) + Real.sqrt s)
    simpa [sq_abs] using h
  have hsum_plus : ∑ t ∈ range M, (Real.sqrt (f t) + Real.sqrt s) ^ 2 ≤ 4 * (M : ℝ) * s := by
    have hle : ∀ t ∈ range M, (Real.sqrt (f t) + Real.sqrt s) ^ 2 ≤ 2 * f t + 2 * s := by
      intro t ht
      have hft : 0 ≤ f t := hf t (mem_range.mp ht)
      have h1 : Real.sqrt (f t) ^ 2 = f t := Real.sq_sqrt hft
      have h2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
      nlinarith [sq_nonneg (Real.sqrt (f t) - Real.sqrt s)]
    calc ∑ t ∈ range M, (Real.sqrt (f t) + Real.sqrt s) ^ 2
        ≤ ∑ t ∈ range M, (2 * f t + 2 * s) := Finset.sum_le_sum hle
      _ = 2 * (∑ t ∈ range M, f t) + 2 * ((M : ℝ) * s) := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ = 4 * (M : ℝ) * s := by rw [hsum_f]; ring
  have hdev_mul : (ε / 2) * (M : ℝ) < ∑ t ∈ range M, |f t - s| := by
    exact (lt_div_iff₀ hMr).mp hdev
  have hsq_lt : ((ε / 2) * (M : ℝ)) ^ 2 < (∑ t ∈ range M, |f t - s|) ^ 2 := by
    nlinarith [hdev_mul, show (0 : ℝ) < (ε / 2) * (M : ℝ) by positivity]
  have hS_nonneg : 0 ≤ ∑ t ∈ range M, (Real.sqrt (f t) - Real.sqrt s) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have h1 : ((ε / 2) * (M : ℝ)) ^ 2 <
      (∑ t ∈ range M, (Real.sqrt (f t) - Real.sqrt s) ^ 2) * (4 * (M : ℝ) * s) := by
    calc ((ε / 2) * (M : ℝ)) ^ 2
        < (∑ t ∈ range M, |f t - s|) ^ 2 := hsq_lt
      _ ≤ (∑ t ∈ range M, (Real.sqrt (f t) - Real.sqrt s) ^ 2) *
          (∑ t ∈ range M, (Real.sqrt (f t) + Real.sqrt s) ^ 2) := hcs
      _ ≤ (∑ t ∈ range M, (Real.sqrt (f t) - Real.sqrt s) ^ 2) * (4 * (M : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hsum_plus hS_nonneg
  rw [sqrt_jensen_gap hM hs hf havg]
  have hgap_pos : (ε / 2) ^ 2 / (8 * s * Real.sqrt s) <
      (∑ t ∈ range M, (Real.sqrt (f t) - Real.sqrt s) ^ 2) / (2 * (M : ℝ) * Real.sqrt s) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [h1, show (0 : ℝ) < Real.sqrt s by positivity, show (0 : ℝ) < (M : ℝ) by positivity]
  have hmono : (ε / 2) ^ 2 / (8 * B * Real.sqrt B) ≤ (ε / 2) ^ 2 / (8 * s * Real.sqrt s) := by
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    have hsq_le : Real.sqrt s ≤ Real.sqrt B := Real.sqrt_le_sqrt hsB
    nlinarith [hsq, hsqB]
  exact lt_of_le_of_lt hmono hgap_pos

private lemma sum_range_mul {α : Type*} [AddCommMonoid α] (A M : ℕ) (g : ℕ → α) :
    ∑ k ∈ range (A * M), g k = ∑ j ∈ range A, ∑ t ∈ range M, g (j * M + t) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

end OMA.P_Erdos357_R2_H1

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R2.H1 := by
  intro C ε hε
  by_cases hC0 : C = 0
  · subst hC0
    refine ⟨1, 1, fun n hn a ha hle => ?_⟩
    have hge : n ≤ a n := ha.id_le n
    omega
  · have hC_pos : 0 < C := Nat.pos_of_ne_zero hC0
    have hCr : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
    let M : ℕ := max 2 (Nat.ceil (4 * (C : ℝ) / ε) + 1)
    have hM2 : 2 ≤ M := le_max_left _ _
    have hM_pos : 0 < M := by omega
    have hMr : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hM_ge : 4 * (C : ℝ) / ε ≤ (M : ℝ) := by
      have h1 : 4 * (C : ℝ) / ε ≤ (Nat.ceil (4 * (C : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (4 * (C : ℝ) / ε) : ℝ) ≤ (M : ℝ) := by
        dsimp [M]
        exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 2 _)
      linarith
    have h2CM : 2 * (C : ℝ) / (M : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hMr]
      have := (div_le_iff₀ hε).mp hM_ge
      linarith
    let B : ℝ := 2 * (C : ℝ)
    have hB_pos : 0 < B := by positivity
    let δ : ℝ := (ε / 2) ^ 2 / (8 * B * Real.sqrt B)
    have hδ_pos : 0 < δ := by positivity
    let R : ℕ := Nat.ceil (3 * Real.sqrt B / δ) + 1
    have hR_gt : Real.sqrt B < (R : ℝ) * (δ / 3) := by
      have h1 : 3 * Real.sqrt B / δ < (R : ℝ) := by
        have hc : 3 * Real.sqrt B / δ ≤ (Nat.ceil (3 * Real.sqrt B / δ) : ℝ) := Nat.le_ceil _
        push_cast [R]
        linarith
      have h2 : 3 * Real.sqrt B < (R : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    refine ⟨2 * M ^ R, 4 * M ^ R, ?_⟩
    intro n hn a ha hle
    let h₀ : ℕ := n / (M ^ R)
    have hMR_pos : 0 < M ^ R := pow_pos hM_pos R
    have hh₀_ge : 4 ≤ h₀ := by
      dsimp [h₀]
      exact (Nat.le_div_iff_mul_le hMR_pos).mpr hn
    have hL0_le : M ^ R * h₀ ≤ n := Nat.mul_div_le n (M ^ R)
    have hL0_ge : 3 * n ≤ 4 * (M ^ R * h₀) := by
      have hrem : n % M ^ R < M ^ R := Nat.mod_lt n hMR_pos
      have hdiv : M ^ R * h₀ + n % M ^ R = n := Nat.div_add_mod n (M ^ R)
      omega
    let L (r : ℕ) : ℕ := M ^ (R - r) * h₀
    have hL_pos : ∀ r ≤ R, 0 < L r := fun r _ =>
      Nat.mul_pos (pow_pos hM_pos _) (by omega)
    have hL_step : ∀ r < R, L r = M * L (r + 1) := by
      intro r hr
      dsimp [L]
      have hsub : R - r = (R - (r + 1)) + 1 := by omega
      rw [hsub, pow_succ']
      ring
    let slope (r j : ℕ) : ℝ :=
      ((a ((j + 1) * L r) : ℝ) - (a (j * L r) : ℝ)) / (L r : ℝ)
    have hslope_ge_one : ∀ r ≤ R, ∀ j, 1 ≤ slope r j := by
      intro r hr j
      dsimp [slope]
      have hLr : (0 : ℝ) < (L r : ℝ) := Nat.cast_pos.mpr (hL_pos r hr)
      rw [le_div_iff₀ hLr, one_mul]
      have hnat : a (j * L r) + L r ≤ a ((j + 1) * L r) := by
        have := OMA.P_Erdos357_R2_H1.strictMono_add_le ha (j * L r) (L r)
        rwa [show j * L r + L r = (j + 1) * L r by ring] at this
      have hcast : (a (j * L r) : ℝ) + (L r : ℝ) ≤ (a ((j + 1) * L r) : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hslope_avg : ∀ r < R, ∀ j,
        (∑ t ∈ range M, slope (r + 1) (j * M + t)) / (M : ℝ) = slope r j := by
      intro r hr j
      have hstep := hL_step r hr
      have hL1r : (0 : ℝ) < (L (r + 1) : ℝ) := Nat.cast_pos.mpr (hL_pos (r + 1) (by omega))
      dsimp [slope]
      rw [← Finset.sum_div]
      have htel : ∑ t ∈ range M, ((a ((j * M + t + 1) * L (r + 1)) : ℝ) -
          (a ((j * M + t) * L (r + 1)) : ℝ)) =
          (a ((j + 1) * L r) : ℝ) - (a (j * L r) : ℝ) := by
        have h := Finset.sum_range_sub (fun t => (a ((j * M + t) * L (r + 1)) : ℝ)) M
        have h1 : (j * M + M) * L (r + 1) = (j + 1) * L r := by rw [hstep]; ring
        have h0 : (j * M + 0) * L (r + 1) = j * L r := by rw [hstep]; ring
        rw [← h1, ← h0]
        simpa only [add_assoc] using h
      rw [htel, div_div, show (L (r + 1) : ℝ) * (M : ℝ) = (L r : ℝ) by rw [hstep]; push_cast; ring]
    have hslope_global : ∀ r ≤ R,
        ∑ j ∈ range (M ^ r), slope r j ≤ (4 / 3 : ℝ) * (C : ℝ) * (M ^ r : ℝ) := by
      intro r hr
      have hLr : (0 : ℝ) < (L r : ℝ) := Nat.cast_pos.mpr (hL_pos r hr)
      dsimp [slope]
      rw [← Finset.sum_div]
      have htel : ∑ j ∈ range (M ^ r), ((a ((j + 1) * L r) : ℝ) - (a (j * L r) : ℝ)) =
          (a (M ^ r * L r) : ℝ) - (a 0 : ℝ) := by
        simpa using Finset.sum_range_sub (fun j => (a (j * L r) : ℝ)) (M ^ r)
      rw [htel, div_le_iff₀ hLr]
      have hprod : M ^ r * L r = M ^ R * h₀ := by
        dsimp [L]
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr]
      rw [hprod]
      have ha_le : (a (M ^ R * h₀) : ℝ) ≤ (C : ℝ) * (n : ℝ) := by
        have h1 : a (M ^ R * h₀) ≤ a n := ha.monotone hL0_le
        exact_mod_cast le_trans h1 hle
      have hL0_cast : 3 * (n : ℝ) ≤ 4 * ((M ^ R * h₀ : ℕ) : ℝ) := by exact_mod_cast hL0_ge
      have hMR_eq : ((M ^ R * h₀ : ℕ) : ℝ) = (M ^ r : ℝ) * (L r : ℝ) := by
        rw [← hprod]; push_cast; ring
      have ha0 : (0 : ℝ) ≤ (a 0 : ℝ) := Nat.cast_nonneg _
      nlinarith
    let X (r : ℕ) : ℝ := (∑ j ∈ range (M ^ r), Real.sqrt (slope r j)) / (M ^ r : ℝ)
    have hX0 : X 0 ≤ Real.sqrt B := by
      dsimp [X]
      simp [pow_zero]
      apply Real.sqrt_le_sqrt
      have h0 := hslope_global 0 (Nat.zero_le R)
      simp [pow_zero] at h0
      dsimp [B]
      linarith
    have hXR : 0 ≤ X R := by
      dsimp [X]
      apply div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
    have hexists : ∃ r < R, ∃ j < M ^ r, slope r j ≤ B ∧
        (∑ t ∈ range M, |slope (r + 1) (j * M + t) - slope r j|) / (M : ℝ) ≤ ε / 2 := by
      by_contra hno
      push Not at hno
      have hstep_drop : ∀ r ∈ range R, δ / 3 ≤ X r - X (r + 1) := by
        intro r hr_mem
        have hr : r < R := mem_range.mp hr_mem
        have hMr_pos : (0 : ℝ) < (M ^ r : ℝ) := by positivity
        have hX_diff : X r - X (r + 1) =
            (∑ j ∈ range (M ^ r), (Real.sqrt (slope r j) -
              (∑ t ∈ range M, Real.sqrt (slope (r + 1) (j * M + t))) / (M : ℝ))) / (M ^ r : ℝ) := by
          dsimp [X]
          rw [pow_succ, OMA.P_Erdos357_R2_H1.sum_range_mul]
          rw [Finset.sum_sub_distrib, sub_div]
          congr 1
          rw [← Finset.sum_div, div_div]
          congr 1
          push_cast
          ring
        rw [hX_diff, le_div_iff₀ hMr_pos]
        let Good := (range (M ^ r)).filter (fun j => slope r j ≤ B)
        have hGood_card : (M ^ r : ℝ) / 3 ≤ (Good.card : ℝ) := by
          let Bad := (range (M ^ r)).filter (fun j => ¬ slope r j ≤ B)
          have hcard_sum : Good.card + Bad.card = M ^ r := by
            have := Finset.card_filter_add_card_filter_not (s := range (M ^ r))
              (p := fun j => slope r j ≤ B)
            simpa [Good, Bad] using this
          have hBad_sum : (Bad.card : ℝ) * B ≤ ∑ j ∈ range (M ^ r), slope r j := by
            calc (Bad.card : ℝ) * B
                = ∑ _j ∈ Bad, B := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ j ∈ Bad, slope r j := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  have := (mem_filter.mp hj).2
                  linarith
              _ ≤ ∑ j ∈ range (M ^ r), slope r j := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => ?_
                  linarith [hslope_ge_one r hr.le j]
          have hglob := hslope_global r hr.le
          have hcard_cast : (Good.card : ℝ) + (Bad.card : ℝ) = (M ^ r : ℝ) := by
            exact_mod_cast hcard_sum
          dsimp [B] at hBad_sum
          nlinarith
        have hsum_ge : (Good.card : ℝ) * δ ≤
            ∑ j ∈ range (M ^ r), (Real.sqrt (slope r j) -
              (∑ t ∈ range M, Real.sqrt (slope (r + 1) (j * M + t))) / (M : ℝ)) := by
          calc (Good.card : ℝ) * δ
              = ∑ _j ∈ Good, δ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Good, (Real.sqrt (slope r j) -
                (∑ t ∈ range M, Real.sqrt (slope (r + 1) (j * M + t))) / (M : ℝ)) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjr : j < M ^ r := mem_range.mp (mem_filter.mp hj).1
                have hjB : slope r j ≤ B := (mem_filter.mp hj).2
                have hdev := hno r hr j hjr hjB
                exact (OMA.P_Erdos357_R2_H1.sqrt_jensen_lower hM_pos
                  (by linarith [hslope_ge_one r hr.le j]) hjB hε
                  (fun t _ => by linarith [hslope_ge_one (r + 1) (by omega) (j * M + t)])
                  (hslope_avg r hr j) hdev).le
            _ ≤ ∑ j ∈ range (M ^ r), (Real.sqrt (slope r j) -
                (∑ t ∈ range M, Real.sqrt (slope (r + 1) (j * M + t))) / (M : ℝ)) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => ?_
                exact OMA.P_Erdos357_R2_H1.sqrt_jensen_nonneg hM_pos
                  (by linarith [hslope_ge_one r hr.le j])
                  (fun t _ => by linarith [hslope_ge_one (r + 1) (by omega) (j * M + t)])
                  (hslope_avg r hr j)
        nlinarith
      have htel : ∑ r ∈ range R, (X r - X (r + 1)) = X 0 - X R := by
        simpa using Finset.sum_range_sub' X R
      have hsum_drop : (R : ℝ) * (δ / 3) ≤ X 0 - X R := by
        rw [← htel]
        calc (R : ℝ) * (δ / 3)
            = ∑ _r ∈ range R, (δ / 3) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ r ∈ range R, (X r - X (r + 1)) := Finset.sum_le_sum hstep_drop
      linarith
    rcases hexists with ⟨r, hr, j, hj, hsB, hdev⟩
    refine ⟨j * L r, L r, slope r j, ?_, ?_, hslope_ge_one r hr.le j, hsB, ?_⟩
    · have hLr_ge : h₀ ≤ L r := Nat.le_mul_of_pos_left h₀ (pow_pos hM_pos _)
      have h1 : n ≤ 2 * M ^ R * h₀ := by rw [mul_assoc]; omega
      calc n ≤ 2 * M ^ R * h₀ := h1
        _ ≤ 2 * M ^ R * L r := Nat.mul_le_mul_left _ hLr_ge
    · have h1 : (j + 1) * L r ≤ M ^ r * L r := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
      have hprod : M ^ r * L r = M ^ R * h₀ := by
        dsimp [L]; rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr.le]
      have h2 : j * L r + L r = (j + 1) * L r := by ring
      omega
    · intro i hi
      let h := L (r + 1)
      have hstep : L r = M * h := hL_step r hr
      have hh_pos : 0 < h := hL_pos (r + 1) (by omega)
      have hhr : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh_pos
      have hLr_eq : (L r : ℝ) = (M : ℝ) * (h : ℝ) := by exact_mod_cast hstep
      have hgrid : ∀ m ≤ M,
          |(a (j * L r + m * h) : ℝ) - (a (j * L r) : ℝ) - slope r j * ((m * h : ℕ) : ℝ)| ≤
            (ε / 2) * (L r : ℝ) := by
        intro m hm
        have hdiff : (a (j * L r + m * h) : ℝ) - (a (j * L r) : ℝ) -
            slope r j * ((m * h : ℕ) : ℝ) =
            (h : ℝ) * ∑ t ∈ range m, (slope (r + 1) (j * M + t) - slope r j) := by
          have htel : ∑ t ∈ range m, ((a ((j * M + t + 1) * h) : ℝ) -
              (a ((j * M + t) * h) : ℝ)) =
              (a (j * L r + m * h) : ℝ) - (a (j * L r) : ℝ) := by
            have ht := Finset.sum_range_sub (fun t => (a ((j * M + t) * h) : ℝ)) m
            have h1 : (j * M + m) * h = j * L r + m * h := by rw [hstep]; ring
            have h0 : (j * M + 0) * h = j * L r := by rw [hstep]; ring
            rw [← h1, ← h0]
            simpa only [add_assoc] using ht
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp [slope]
          rw [← Finset.sum_div, htel, mul_sub, mul_div_cancel₀ _ hhr.ne']
          push_cast
          ring
        rw [hdiff, abs_mul, abs_of_pos hhr]
        calc (h : ℝ) * |∑ t ∈ range m, (slope (r + 1) (j * M + t) - slope r j)|
            ≤ (h : ℝ) * ∑ t ∈ range m, |slope (r + 1) (j * M + t) - slope r j| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hhr.le
          _ ≤ (h : ℝ) * ∑ t ∈ range M, |slope (r + 1) (j * M + t) - slope r j| := by
              apply mul_le_mul_of_nonneg_left _ hhr.le
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
                fun _ _ _ => abs_nonneg _
          _ ≤ (h : ℝ) * ((ε / 2) * (M : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ hhr.le
              exact (div_le_iff₀ hMr).mp hdev
          _ = (ε / 2) * (L r : ℝ) := by rw [hLr_eq]; ring
      by_cases hiL : i = L r
      · subst hiL
        have h0 : (a (j * L r + L r) : ℝ) - (a (j * L r) : ℝ) - slope r j * (L r : ℝ) = 0 := by
          dsimp [slope]
          have hLr_pos : (0 : ℝ) < (L r : ℝ) := Nat.cast_pos.mpr (hL_pos r hr.le)
          rw [div_mul_cancel₀ _ hLr_pos.ne']
          have : j * L r + L r = (j + 1) * L r := by ring
          rw [this]
          ring
        rw [h0, abs_zero]
        positivity
      · have hi_lt : i < L r := lt_of_le_of_ne hi hiL
        let q := i / h
        have hq_lt : q < M := (Nat.div_lt_iff_lt_mul hh_pos).mpr (by rwa [← hstep])
        have hq_le : q * h ≤ i := by simpa [q, Nat.mul_comm] using Nat.mul_div_le i h
        have hq1_ge : i ≤ (q + 1) * h := by
          have h1 : i < q * h + h := Nat.lt_div_mul_add hh_pos (a := i)
          have h2 : (q + 1) * h = q * h + h := by ring
          omega
        have ha_lo : (a (j * L r + q * h) : ℝ) ≤ (a (j * L r + i) : ℝ) := by
          exact_mod_cast ha.monotone (Nat.add_le_add_left hq_le _)
        have ha_hi : (a (j * L r + i) : ℝ) ≤ (a (j * L r + (q + 1) * h) : ℝ) := by
          exact_mod_cast ha.monotone (Nat.add_le_add_left hq1_ge _)
        have hg0 := abs_le.mp (hgrid q hq_lt.le)
        have hg1 := abs_le.mp (hgrid (q + 1) (Nat.succ_le_of_lt hq_lt))
        have hs_nonneg : 0 ≤ slope r j := by linarith [hslope_ge_one r hr.le j]
        have hsh : slope r j * (h : ℝ) ≤ (ε / 2) * (L r : ℝ) := by
          have h1 : slope r j * (h : ℝ) ≤ B * (h : ℝ) := mul_le_mul_of_nonneg_right hsB hhr.le
          have h2 : B * (h : ℝ) ≤ (ε / 2) * ((M : ℝ) * (h : ℝ)) := by
            have := (div_le_iff₀ hMr).mp h2CM
            dsimp [B]
            nlinarith
          rw [hLr_eq]
          linarith
        have hq_cast : ((q * h : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hq_le
        have hq1_cast : (i : ℝ) ≤ (((q + 1) * h : ℕ) : ℝ) := by exact_mod_cast hq1_ge
        have hdiff_cast : (((q + 1) * h : ℕ) : ℝ) - ((q * h : ℕ) : ℝ) = (h : ℝ) := by
          push_cast; ring
        have hmul1 : slope r j * ((i : ℝ) - ((q * h : ℕ) : ℝ)) ≤ slope r j * (h : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hs_nonneg
        have hmul2 : slope r j * ((((q + 1) * h : ℕ) : ℝ) - (i : ℝ)) ≤ slope r j * (h : ℝ) :=
          mul_le_mul_of_nonneg_left (by linarith) hs_nonneg
        rw [abs_le]
        constructor
        · linarith only [ha_lo, hg0.1, hsh, hmul1]
        · linarith only [ha_hi, hg1.2, hsh, hmul2]
