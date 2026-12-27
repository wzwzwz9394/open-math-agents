import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def modulus (u : Quad) : ℕ := u.1 * u.2.1 * u.2.2.1 * u.2.2.2

private noncomputable def smallDivisor (L : ℝ) (q : ℕ) : ℕ :=
  (insert 1 (q.divisors.filter (· ≤ ⌊L⌋₊))).max' (by simp)

private noncomputable def projected (n q d : ℕ) : ℝ :=
  if n.Coprime q ∧ n ≡ 1 [MOD d] then (d.totient : ℝ) / (q.totient : ℝ) else 0

private noncomputable def fineDiscrepancy (L : ℝ) (n : ℕ) (u : Quad) : ℝ :=
  (if n ≡ 1 [MOD modulus u] then (1 : ℝ) else 0) -
    projected n (modulus u) (smallDivisor L (modulus u))

private noncomputable def cell (L : ℝ) (β : ℕ → ℝ) (a : ℕ) (v : Quad × ℕ) : ℝ :=
  β v.2 * fineDiscrepancy L (a * v.2) v.1

private noncomputable def diagonal {ι : Type*} (K : Finset ℕ) (V : Finset ι)
    (f : ℕ → ι → ℝ) : ℝ :=
  ∑ a ∈ K, ∑ v ∈ V, f a v ^ 2

private def DiagonalBound : Prop :=
  ∀ (A B : ℕ), ∀ᶠ x : ℝ in atTop,
    ∀ (box : Finset Quad) (M M' N N' : ℕ) (β : ℕ → ℝ),
      (box.card : ℝ) ≤ 2 * x ^ (3 / 5 : ℝ) →
      (M' : ℝ) ≤ 2 * x ^ (3 / 5 : ℝ) →
      (N' : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) →
      (∀ u ∈ box, 2 * x ^ (1 / 2 : ℝ) < (modulus u : ℝ)) →
      (∀ b ∈ Ioc N N', |β b| ≤ 1) →
      (card (Ioc M M') : ℝ) *
        diagonal (Ioc M M') (box ×ˢ Ioc N N') (cell (log x ^ B) β) ≤
        (x / log x ^ (A + 1)) ^ 2

private theorem totient_square_parity (n : ℕ) :
    n ≤ (if 2 ∣ n then 2 else 1) * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p k hp hk =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [Nat.totient_prime_pow_succ hp, pow_succ]
    have hpow : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    by_cases h : p = 2
    · subst p
      have he : 2 ∣ 2 ^ k * 2 := dvd_mul_left _ _
      simp only [he, if_true, Nat.reduceSub, mul_one]
      nlinarith [Nat.mul_le_mul_left (2 * 2 ^ k) hpow]
    · have hn : ¬ 2 ∣ p ^ k * p := by
        intro hd
        have hh := Nat.prime_two.dvd_mul.mp hd
        have hh' : 2 ∣ p := hh.elim Nat.prime_two.dvd_of_dvd_pow id
        exact h ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hh').symm
      simp only [hn, if_false, one_mul, mul_pow]
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hs : p ≤ (p - 1) ^ 2 := by
        have hh : 2 ≤ p - 1 := by omega
        have hh' : p = p - 1 + 1 := by omega
        nlinarith [Nat.mul_le_mul_left (p - 1) hh]
      exact Nat.mul_le_mul (by nlinarith [Nat.mul_le_mul_left (p ^ k) hpow]) hs
  | coprime a b _ _ hab ha hb =>
    simp only [Nat.totient_mul hab, mul_pow, Nat.prime_two.dvd_mul]
    by_cases ha2 : 2 ∣ a
    · have hb2 : ¬ 2 ∣ b := fun h =>
        Nat.prime_two.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd ha2 h)
      simp only [ha2, hb2, true_or, if_true, if_false, one_mul] at ha hb ⊢
      simpa only [mul_assoc] using Nat.mul_le_mul ha hb
    · by_cases hb2 : 2 ∣ b
      · simp only [ha2, hb2, false_or, if_true, if_false, one_mul] at ha hb ⊢
        simpa only [mul_left_comm] using Nat.mul_le_mul ha hb
      · simp only [ha2, hb2, or_self, if_false, one_mul] at ha hb ⊢
        exact Nat.mul_le_mul ha hb

private theorem totient_square (q : ℕ) : (q : ℝ) ≤ 2 * (q.totient : ℝ) ^ 2 := by
  have h := totient_square_parity q
  by_cases hd : 2 ∣ q
  · simp only [hd, if_true] at h
    exact_mod_cast h
  · simp only [hd, if_false, one_mul] at h
    exact (show (q : ℝ) ≤ (q.totient : ℝ) ^ 2 by exact_mod_cast h).trans (by nlinarith [sq_nonneg (q.totient : ℝ)])

private theorem max_divisor_le {L : ℝ} (hL : 1 ≤ L) (q : ℕ) :
    (smallDivisor L q : ℝ) ≤ L := by
  have h := max'_mem (insert 1 (q.divisors.filter (· ≤ ⌊L⌋₊))) (by simp)
  change smallDivisor L q ∈ _ at h
  rcases mem_insert.mp h with he | hf
  · simpa [he] using hL
  · exact (Nat.cast_le.mpr (mem_filter.mp hf).2).trans (Nat.floor_le (by linarith))

private noncomputable def indicator (q a b : ℕ) : ℝ :=
  if a * b ≡ 1 [MOD q] then 1 else 0

private theorem indicator_sum {N N' q : ℕ} (hNq : N' < q) (a : ℕ) :
    ∑ b ∈ Ioc N N', indicator q a b ≤ 1 := by
  let J := (Ioc N N').filter (fun b => a * b ≡ 1 [MOD q])
  have hc : J.card ≤ 1 := by
    refine card_le_one.mpr fun b hb c hc => ?_
    obtain ⟨hbI, hb⟩ := mem_filter.mp hb
    obtain ⟨hcI, hc⟩ := mem_filter.mp hc
    have hab := Nat.coprime_of_mul_modEq_one b hb
    have hm := (hb.trans hc.symm).cancel_left_of_coprime hab.symm
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt ((mem_Ioc.mp hbI).2.trans_lt hNq),
      Nat.mod_eq_of_lt ((mem_Ioc.mp hcI).2.trans_lt hNq)] at hm
  have hsum : ∑ b ∈ Ioc N N', indicator q a b = (J.card : ℝ) := by
    simp [J, indicator]
  rw [hsum]
  exact_mod_cast hc

private theorem projection_square {L P : ℝ} {q n : ℕ}
    (hL : 1 ≤ L) (hP : 0 < P) (hq : 2 * P < (q : ℝ)) :
    projected n q (smallDivisor L q) ^ 2 ≤ L ^ 2 / P := by
  have hφ : P ≤ (q.totient : ℝ) ^ 2 := by linarith [totient_square q]
  have hq' : 0 < q := by exact_mod_cast (show (0 : ℝ) < q by linarith)
  have hφ' : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq'
  have hd : ((smallDivisor L q).totient : ℝ) ≤ L :=
    (Nat.cast_le.mpr (Nat.totient_le _)).trans (max_divisor_le hL q)
  unfold projected
  split_ifs
  · rw [div_pow]
    exact (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hP hφ)
  · simpa using div_nonneg (sq_nonneg L) hP.le

private theorem cell_square_sum {L P : ℝ} {N N' : ℕ} (β : ℕ → ℝ)
    (hL : 1 ≤ L) (hP : 0 < P) (hN' : (N' : ℝ) ≤ 2 * P)
    (hβ : ∀ b ∈ Ioc N N', |β b| ≤ 1) (a : ℕ) (u : Quad)
    (hu : 2 * P < (modulus u : ℝ)) :
    ∑ b ∈ Ioc N N', cell L β a (u, b) ^ 2 ≤ 6 * L ^ 2 := by
  have hNq : N' < modulus u := by exact_mod_cast hN'.trans_lt hu
  let J := Ioc N N'
  have hJ : (J.card : ℝ) ≤ 2 * P := by
    refine (Nat.cast_le.mpr ?_).trans hN'
    simp [J, Nat.card_Ioc]
  calc
    _ ≤ ∑ b ∈ J, 2 * (indicator (modulus u) a b + L ^ 2 / P) := by
      refine sum_le_sum fun b hb => ?_
      have hβ₂ : β b ^ 2 ≤ 1 := by
        have h := abs_le.mp (hβ b hb)
        nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (show 0 ≤ 1 + β b by linarith [h.1])]
      rw [cell, mul_pow]
      refine (mul_le_mul_of_nonneg_right hβ₂ (sq_nonneg _)).trans ?_
      rw [one_mul]
      change (indicator (modulus u) a b -
          projected (a * b) (modulus u) (smallDivisor L (modulus u))) ^ 2 ≤ _
      have hi : (indicator (modulus u) a b) ^ 2 = indicator (modulus u) a b := by
        unfold indicator
        split_ifs <;> norm_num
      have hproj := projection_square (n := a * b) hL hP hu
      nlinarith [sq_nonneg (indicator (modulus u) a b +
        projected (a * b) (modulus u) (smallDivisor L (modulus u)))]
    _ = 2 * ((∑ b ∈ J, indicator (modulus u) a b) + (J.card : ℝ) * (L ^ 2 / P)) := by
      simp_rw [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      ring
    _ ≤ 2 * (1 + (2 * P) * (L ^ 2 / P)) := by
      gcongr
      exact indicator_sum hNq a
    _ = 2 * (1 + 2 * L ^ 2) := by field_simp
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ L - 1 by linarith) (show 0 ≤ L + 1 by linarith)]

private theorem log_budget (A B : ℕ) : ∀ᶠ x : ℝ in atTop,
    48 * x ^ (9 / 5 : ℝ) * (log x ^ B) ^ 2 ≤ (x / log x ^ (A + 1)) ^ 2 := by
  let k := 2 * (B + (A + 1))
  have hlittle := (isLittleO_log_rpow_rpow_atTop (k : ℝ)
    (show (0 : ℝ) < 1 / 5 by norm_num)).def (show (0 : ℝ) < 1 / 48 by norm_num)
  filter_upwards [hlittle, tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with x h hl hx
  have hx' : 0 < x := by linarith
  have hl' : 0 < log x := by linarith
  rw [Real.norm_of_nonneg (rpow_nonneg hl'.le _),
    Real.norm_of_nonneg (rpow_nonneg hx'.le _), rpow_natCast] at h
  have hk : log x ^ k = (log x ^ B) ^ 2 * (log x ^ (A + 1)) ^ 2 := by
    dsimp [k]
    rw [mul_comm 2, pow_mul, pow_add, mul_pow]
  have hxp : x ^ (9 / 5 : ℝ) * x ^ (1 / 5 : ℝ) = x ^ (2 : ℕ) := by
    rw [← rpow_add hx', show (9 / 5 + 1 / 5 : ℝ) = (2 : ℕ) by norm_num, rpow_natCast]
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = x ^ (9 / 5 : ℝ) * (48 * log x ^ k) := by rw [hk]; ring
    _ ≤ x ^ (9 / 5 : ℝ) * x ^ (1 / 5 : ℝ) := by
      gcongr
      linarith
    _ = _ := hxp

private theorem diagonal_estimate : DiagonalBound := by
  intro A B
  filter_upwards [log_budget A B, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with x hbudget hlog hx
  intro box M M' N N' β hbox hMp hNp hq hβ
  let K := Ioc M M'
  let L := log x ^ B
  let X := x ^ (3 / 5 : ℝ)
  let P := x ^ (1 / 2 : ℝ)
  have hx' : 0 < x := by linarith
  have hX : 0 ≤ X := rpow_nonneg hx'.le _
  have hP : 0 < P := rpow_pos_of_pos hx' _
  have hL : 1 ≤ L := one_le_pow₀ hlog
  have hK : (K.card : ℝ) ≤ 2 * X := by
    refine (Nat.cast_le.mpr ?_).trans hMp
    simp [K, Nat.card_Ioc]
  have hD : diagonal K (box ×ˢ Ioc N N') (cell L β) ≤
      (K.card : ℝ) * (box.card : ℝ) * (6 * L ^ 2) := by
    unfold diagonal
    simp only [sum_product]
    calc
      _ ≤ ∑ a ∈ K, ∑ u ∈ box, 6 * L ^ 2 := by
        refine sum_le_sum fun a _ => sum_le_sum fun u hu => ?_
        exact cell_square_sum β hL hP hNp hβ a u (hq u hu)
      _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring
  change (K.card : ℝ) * diagonal K (box ×ˢ Ioc N N') (cell L β) ≤ _
  calc
    _ ≤ (K.card : ℝ) * ((K.card : ℝ) * (box.card : ℝ) * (6 * L ^ 2)) :=
      mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)
    _ ≤ (2 * X) * ((2 * X) * (2 * X) * (6 * L ^ 2)) := by gcongr
    _ = 48 * x ^ (9 / 5 : ℝ) * L ^ 2 := by
      have he : X ^ (3 : ℕ) = x ^ (9 / 5 : ℝ) := by
        dsimp [X]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx'.le]
        congr 1
        norm_num
      rw [← he]
      ring
    _ ≤ _ := hbudget

end OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1.diagonal_estimate
