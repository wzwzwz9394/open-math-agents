import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R3

/-! Gallagher's first and second moment estimates imply the mean square bound.
Assembly adapted from the goldbach-lean Gallagher 1975 entry, Apache-2.0. -/

namespace OMA.R_Erdos10_erdos_10_variants_gallagher_R3_H1_R1

open Finset Filter
open scoped Topology


def H1 : Prop :=
  let rk (k N n : ℕ) : ℕ :=
    #{x ∈ range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 (Nat.log 2 N)) |
      x.1.Prime ∧ n = x.1 + ∑ i, 2 ^ x.2 i}
  ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∃ Nk : ℕ, ∀ N : ℕ, Nk ≤ N →
    ∑ n ∈ range (N + 1), (rk k N n : ℝ) ^ 2 ≤
      2 * N * (Nat.log 2 N : ℝ) ^ (2 * k) / Real.log N ^ 2 * (1 + C * (Real.log (2 * k) ^ 2 / k))

def H2 : Prop :=
  let rk (k N n : ℕ) : ℕ :=
    #{x ∈ range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 (Nat.log 2 N)) |
      x.1.Prime ∧ n = x.1 + ∑ i, 2 ^ x.2 i}
  ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    (1 - ε) * (N * (Nat.log 2 N : ℝ) ^ k / Real.log N) ≤
      ∑ n ∈ range (N + 1) with Odd n, (rk k N n : ℝ)


theorem card_odd (N : ℕ) : #{n ∈ range (N + 1) | Odd n} = (N + 1) / 2 := by
  induction N with
  | zero => decide
  | succ n ih =>
    rw [range_add_one, filter_insert]
    by_cases h : Odd (n + 1)
    · rw [if_pos h, card_insert_of_notMem (by simp), ih]
      obtain ⟨m, hm⟩ := h; omega
    · rw [if_neg h, ih]
      rw [Nat.not_odd_iff_even] at h
      obtain ⟨m, hm⟩ := h; omega



theorem key_alg {S2 S1 c Nr Lk ℓ a ε C : ℝ} (hℓ : 0 < ℓ) (hNr : 0 < Nr) (hLk : 0 ≤ Lk)
    (h2 : S2 ≤ 2 * (Nr * Lk ^ 2 / ℓ ^ 2) * (1 + C * a))
    (h1 : (1 - ε) * (Nr * Lk / ℓ) - Lk ≤ S1)
    (hc : c ≤ (Nr + 1) / 2)
    (hε : 4 * ε ≤ a / 3) (hN1 : 2 / Nr ≤ a / 3) (hN2 : 4 * ℓ / Nr ≤ a / 3) :
    S2 - 2 * (2 * Lk / ℓ) * S1 + (2 * Lk / ℓ) ^ 2 * c ≤
      (2 * C + 1) * a * (Nr * Lk ^ 2 / ℓ ^ 2) := by
  set X := Nr * Lk ^ 2 / ℓ ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hlam : 0 ≤ 2 * Lk / ℓ := by positivity
  have e1 : 2 * (2 * Lk / ℓ) * ((1 - ε) * (Nr * Lk / ℓ) - Lk) =
      4 * X - 4 * ε * X - X * (4 * ℓ / Nr) := by
    rw [hX]; field_simp <;> ring
  have e2 : (2 * Lk / ℓ) ^ 2 * ((Nr + 1) / 2) = 2 * X + X * (2 / Nr) := by
    rw [hX]; field_simp <;> ring
  have t1 : 2 * (2 * Lk / ℓ) * ((1 - ε) * (Nr * Lk / ℓ) - Lk) ≤ 2 * (2 * Lk / ℓ) * S1 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have t2 : (2 * Lk / ℓ) ^ 2 * c ≤ (2 * Lk / ℓ) ^ 2 * ((Nr + 1) / 2) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have t3 : X * (4 * ℓ / Nr) ≤ X * (a / 3) := mul_le_mul_of_nonneg_left hN2 hX0
  have t4 : X * (2 / Nr) ≤ X * (a / 3) := mul_le_mul_of_nonneg_left hN1 hX0
  have t5 : 4 * ε * X ≤ a / 3 * X := mul_le_mul_of_nonneg_right hε hX0
  rw [e1] at t1
  rw [e2] at t2
  nlinarith



theorem X_le {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    (N : ℝ) * ((Nat.log 2 N : ℝ) ^ k) ^ 2 / Real.log N ^ 2 ≤
      3 * N * (Nat.log 2 N : ℝ) ^ (2 * k - 2) := by
  set L : ℝ := (Nat.log 2 N : ℝ) with hL
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL0 : 0 ≤ L := by positivity
  have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hLlog : L * Real.log 2 ≤ Real.log N := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have hlog2 : 0.6 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL2 : L ^ 2 ≤ 3 * Real.log N ^ 2 := by
    have h0 : 0 ≤ L * Real.log 2 := by positivity
    have : (L * Real.log 2) ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ h0 hLlog 2
    have hsq : (0.36 : ℝ) < Real.log 2 ^ 2 := by nlinarith
    have h3 : L ^ 2 * 0.36 ≤ L ^ 2 * Real.log 2 ^ 2 :=
      mul_le_mul_of_nonneg_left hsq.le (sq_nonneg L)
    rw [mul_pow] at this
    nlinarith [sq_nonneg L]
  have hk2 : (L ^ k) ^ 2 = L ^ (2 * k - 2) * L ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hk2, div_le_iff₀ (by positivity)]
  have hP : 0 ≤ L ^ (2 * k - 2) := by positivity
  have := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hNpos.le hP)
  nlinarith


theorem eventually_small {a : ℝ} (ha : 0 < a) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      2 ≤ N ∧ 2 / (N : ℝ) ≤ a / 3 ∧ 4 * Real.log N / N ≤ a / 3 := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h1' : Tendsto (fun N : ℕ => Real.log N / (N : ℝ)) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  have e1 := (tendsto_order.1 h1').2 (a / 12) (by positivity)
  have e2 := (tendsto_order.1 h2).2 (a / 3) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (e1.and (e2.and (eventually_ge_atTop 2)))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1N, h2N, h3N⟩ := hN0 N hN
  refine ⟨h3N, h2N.le, ?_⟩
  have : 4 * Real.log N / N = 4 * (Real.log N / N) := by ring
  rw [this]; linarith

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_variants_gallagher_R3.H1 := by
  intro h13 h14
  let rk (k N n : ℕ) : ℕ :=
    #{x ∈ range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 (Nat.log 2 N)) |
      x.1.Prime ∧ n = x.1 + ∑ i, 2 ^ x.2 i}
  obtain ⟨C0, hC0⟩ := h13
  set C := max C0 0 with hCdef
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨3 * (2 * C + 1), by positivity, fun k hk => ?_⟩
  set a := Real.log (2 * k) ^ 2 / k with hadef
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have ha : 0 < a := by
    have : 0 < Real.log (2 * k) :=
      Real.log_pos (by have : (1 : ℝ) ≤ k := by exact_mod_cast hk
                       linarith)
    positivity
  obtain ⟨N13, hN13⟩ := hC0 k hk
  obtain ⟨N14, hN14⟩ := h14 k hk (a / 12) (by positivity)
  obtain ⟨N0, hN0⟩ := eventually_small ha
  refine ⟨max N13 (max N14 N0), fun N hN => ?_⟩
  obtain ⟨hN2, hsm1, hsm2⟩ := hN0 N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  have hA := hN13 N (le_trans (le_max_left _ _) hN)
  have hB := hN14 N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  set L : ℝ := (Nat.log 2 N : ℝ) with hL
  set ℓ := Real.log N with hℓ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hℓpos : 0 < ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hL0 : 0 ≤ L := by positivity
  
  set S2 := ∑ n ∈ range (N + 1) with Odd n, (rk k N n : ℝ) ^ 2 with hS2
  set S1 := ∑ n ∈ range (N + 1) with Odd n, (rk k N n : ℝ) with hS1
  set c : ℝ := ((#{n ∈ range (N + 1) | Odd n} : ℕ) : ℝ) with hc
  
  have hexp : ∑ n ∈ range (N + 1) with Odd n, ((rk k N n : ℝ) - 2 * L ^ k / ℓ) ^ 2 =
      S2 - 2 * (2 * L ^ k / ℓ) * S1 + (2 * L ^ k / ℓ) ^ 2 * c := by
    have : ∀ n ∈ {n ∈ range (N + 1) | Odd n}, ((rk k N n : ℝ) - 2 * L ^ k / ℓ) ^ 2 =
        (rk k N n : ℝ) ^ 2 - 2 * (2 * L ^ k / ℓ) * (rk k N n : ℝ) + (2 * L ^ k / ℓ) ^ 2 := by
      intro n _; ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul, hc]
    ring
  
  have h2 : S2 ≤ 2 * (N * (L ^ k) ^ 2 / ℓ ^ 2) * (1 + C * a) := by
    have hsub : S2 ≤ ∑ n ∈ range (N + 1), (rk k N n : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have hCa : C0 * a ≤ C * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le
    have hX : 0 ≤ 2 * (N : ℝ) * L ^ (2 * k) / ℓ ^ 2 := by positivity
    have e : 2 * (N : ℝ) * L ^ (2 * k) / ℓ ^ 2 = 2 * (N * (L ^ k) ^ 2 / ℓ ^ 2) := by
      rw [← pow_mul, mul_comm k 2]; ring
    calc S2 ≤ _ := hsub
      _ ≤ _ := hA
      _ ≤ 2 * (N : ℝ) * L ^ (2 * k) / ℓ ^ 2 * (1 + C * a) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
      _ = _ := by rw [e]
  
  have h1 : (1 - a / 12) * (N * L ^ k / ℓ) - L ^ k ≤ S1 := by
    change (1 - a / 12) * (N * L ^ k / ℓ) ≤ S1 at hB
    linarith [show 0 ≤ L ^ k by positivity]
  have hcard : c ≤ ((N : ℝ) + 1) / 2 := by
    rw [hc, card_odd]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : 2 * ((N + 1) / 2) ≤ N + 1 := Nat.mul_div_le (N + 1) 2
    have : ((2 * ((N + 1) / 2) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hkey := key_alg (Lk := L ^ k) hℓpos hNpos (by positivity) h2 h1 hcard
    (by linarith) hsm1 (by rw [hℓ]; exact hsm2)
  change (∑ n ∈ range (N + 1) with Odd n, ((rk k N n : ℝ) - 2 * L ^ k / ℓ) ^ 2) ≤ _
  rw [hexp, mul_div_assoc (3 * (2 * C + 1))]
  calc _ ≤ (2 * C + 1) * a * (N * (L ^ k) ^ 2 / ℓ ^ 2) := hkey
    _ ≤ (2 * C + 1) * a * (3 * N * L ^ (2 * k - 2)) :=
        mul_le_mul_of_nonneg_left (X_le hk hN2) (by positivity)
    _ = 3 * (2 * C + 1) * a * N * L ^ (2 * k - 2) := by ring

end OMA.R_Erdos10_erdos_10_variants_gallagher_R3_H1_R1
