import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1_H2_R2
import Mathlib

-- Reduction Green46.green_46.improve_upper_conjectured.R1.H2.R2.H3.R1
-- Credit: @justinehler

namespace OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R2_H3_R1

open Finset

/-- Uniform progression cap in the sparse regime: no prime p in (b^m, b^(m+1)]
concentrates more than n times the expected density |S|/p of survivors in a single
residue class a p (mod p). -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n < 4 * (m + 1) → m < n →
    ∀ a : ℕ → ℕ,
    let S := (Finset.Icc 1 ((4 * b) ^ n)).filter (fun u =>
      ∀ p ≤ b ^ m, Nat.Prime p → ¬ u ≡ a p [MOD p])
    2 ^ (n - m) * (b + 1) ^ n ≤ S.card →
    n ^ 3 * S.card ^ 2 ≤ ((4 * b) ^ n) ^ 2 →
    ∀ p : ℕ, p.Prime → b ^ m < p → p ≤ b ^ (m + 1) →
      p * (S.filter (fun u => u ≡ a p [MOD p])).card ≤ n * S.card

/-- Exceptional-prime density bound in the sparse regime: at most a 1/n^2 fraction of
primes p in (b^m, b^(m+1)] exceed four times the expected density |S|/p in the
residue class a p (mod p). -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n < 4 * (m + 1) → m < n →
    ∀ a : ℕ → ℕ,
    let S := (Finset.Icc 1 ((4 * b) ^ n)).filter (fun u =>
      ∀ p ≤ b ^ m, Nat.Prime p → ¬ u ≡ a p [MOD p])
    let P := (Finset.Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime
    2 ^ (n - m) * (b + 1) ^ n ≤ S.card →
    n ^ 3 * S.card ^ 2 ≤ ((4 * b) ^ n) ^ 2 →
    n ^ 2 * (P.filter (fun p =>
      4 * S.card < p * (S.filter (fun u => u ≡ a p [MOD p])).card)).card ≤ P.card

lemma sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := h1
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h1 : ∑ i ∈ Finset.range 3, (2 : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp 2 :=
    Real.sum_le_exp_of_nonneg (by norm_num) 3
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    simp [Finset.sum_range_succ] at h1
    linarith
  calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h2
    _ = 2 := Real.log_exp 2

lemma prime_block_card_bound {b n m : ℕ} (hb : 2 ≤ b) (hn16 : 16 ≤ n)
    (h4m : n < 4 * (m + 1)) :
    n * ((Finset.Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime).card ≤ 36 * b * b ^ m := by
  have hm4 : 4 ≤ m + 1 := by omega
  set P := (Finset.Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime
  have hPsub : P ⊆ Nat.primesLE (b ^ (m + 1)) := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2⟩
  have hPcard_le : P.card ≤ Nat.primeCounting (b ^ (m + 1)) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card hPsub
  set x : ℝ := ((b ^ (m + 1) : ℕ) : ℝ)
  have hx_ge : (2 : ℝ) ≤ x := by
    have h1 : 2 ≤ b ^ (m + 1) := by
      calc 2 ≤ b := hb
        _ = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [x]
    exact_mod_cast h1
  have hpi := Chebyshev.pi_le_log4_mul_div (x := x) (by linarith)
  have hfl : ⌊x⌋₊ = b ^ (m + 1) := Nat.floor_natCast (b ^ (m + 1))
  rw [hfl] at hpi
  have hlog_sqrt : ((m + 1 : ℕ) : ℝ) / 4 ≤ Real.log (Real.sqrt x) := by
    have hx_eq : x = (b : ℝ) ^ (m + 1) := by simp [x]
    rw [Real.log_sqrt (by linarith), hx_eq, Real.log_pow]
    have hlogb : (1 / 2 : ℝ) ≤ Real.log (b : ℝ) := by
      have h2 := Real.log_two_gt_d9
      have hle : Real.log 2 ≤ Real.log (b : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hb)
      linarith
    have hm_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hterm1 : Real.log 4 * x / Real.log (Real.sqrt x) ≤ 8 * x / ((m + 1 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
    have hls_pos : 0 < Real.log (Real.sqrt x) := by linarith
    have hnum : Real.log 4 * x ≤ 2 * x := mul_le_mul_of_nonneg_right log_four_le_two (by linarith)
    calc Real.log 4 * x / Real.log (Real.sqrt x)
        ≤ (2 * x) / (((m + 1 : ℕ) : ℝ) / 4) :=
          div_le_div₀ (by linarith) hnum (by positivity) hlog_sqrt
      _ = 8 * x / ((m + 1 : ℕ) : ℝ) := by ring
  have hterm2 : Real.sqrt x ≤ x / ((m + 1 : ℕ) : ℝ) := by
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
    rw [le_div_iff₀ hm_pos]
    have hsq_nat : (m + 1) ^ 2 ≤ b ^ (m + 1) :=
      (sq_le_two_pow hm4).trans (Nat.pow_le_pow_left hb (m + 1))
    have hsqR : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ x := by
      simp only [x]; exact_mod_cast hsq_nat
    have hmul : (Real.sqrt x * ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith), sq x]
      exact mul_le_mul_of_nonneg_left hsqR (by linarith : (0 : ℝ) ≤ x)
    nlinarith [Real.sqrt_nonneg x]
  have hP_real : (P.card : ℝ) ≤ 9 * x / ((m + 1 : ℕ) : ℝ) := by
    have h1 : (P.card : ℝ) ≤ (Nat.primeCounting (b ^ (m + 1)) : ℝ) := by exact_mod_cast hPcard_le
    have h2 : 8 * x / ((m + 1 : ℕ) : ℝ) + x / ((m + 1 : ℕ) : ℝ) = 9 * x / ((m + 1 : ℕ) : ℝ) := by ring
    linarith
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + 1 by omega)
  have hmulR : ((m + 1 : ℕ) : ℝ) * (P.card : ℝ) ≤ 9 * x := by
    have := (le_div_iff₀ hm_pos).mp hP_real
    linarith
  have hmulN : (m + 1) * P.card ≤ 9 * b ^ (m + 1) := by
    have hcast : (((m + 1) * P.card : ℕ) : ℝ) ≤ ((9 * b ^ (m + 1) : ℕ) : ℝ) := by
      simpa [x] using hmulR
    exact Nat.cast_le.mp hcast
  calc n * P.card ≤ 4 * (m + 1) * P.card := Nat.mul_le_mul_right P.card (by omega)
    _ = 4 * ((m + 1) * P.card) := by ring
    _ ≤ 4 * (9 * b ^ (m + 1)) := Nat.mul_le_mul_left 4 hmulN
    _ = 36 * b * b ^ m := by rw [pow_succ]; ring

theorem main : H1 → H2 → OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R2.H3 := by
  intro hcap hexc b hb
  obtain ⟨N₁, hN₁⟩ := hcap b hb
  obtain ⟨N₂, hN₂⟩ := hexc b hb
  refine ⟨max (max N₁ N₂) (300 * b + 16), ?_⟩
  intro n hn m h4m hmn a S hlow hsparse T hTS f hf
  set P := (Finset.Ioc (b ^ m) (b ^ (m + 1))).filter Nat.Prime
  set PT := T.image f
  have hPT_sub : PT ⊆ P := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpr, hgt, hle, _⟩ := hf u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle⟩, hpr⟩
  have hPT_le_P : PT.card ≤ P.card := Finset.card_le_card hPT_sub
  have hfiber_le : ∀ p ∈ PT,
      (T.filter (fun u => f u = p)).card ≤ (S.filter (fun u => u ≡ a p [MOD p])).card := by
    intro p _
    refine Finset.card_le_card fun u hu => ?_
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨hTS hu.1, ?_⟩
    have hmod := (hf u hu.1).2.2.2
    rw [hu.2] at hmod
    exact hmod
  -- Split PT into typical primes (p * N_p ≤ 4 * |S|) and exceptional primes (4 * |S| < p * N_p)
  set Pexc := PT.filter (fun p => 4 * S.card < p * (S.filter (fun u => u ≡ a p [MOD p])).card)
  set Ptyp := PT.filter (fun p => ¬ 4 * S.card < p * (S.filter (fun u => u ≡ a p [MOD p])).card)
  have hsum_split : ∑ p ∈ PT, (T.filter (fun u => f u = p)).card ^ 2 =
      (∑ p ∈ Pexc, (T.filter (fun u => f u = p)).card ^ 2) +
        ∑ p ∈ Ptyp, (T.filter (fun u => f u = p)).card ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not PT
      (fun p => 4 * S.card < p * (S.filter (fun u => u ≡ a p [MOD p])).card) _).symm
  -- Typical prime sum: (b^m)^2 * ∑_{Ptyp} c_p^2 ≤ 16 * P.card * S.card^2
  have htyp_bound : (b ^ m) ^ 2 * ∑ p ∈ Ptyp, (T.filter (fun u => f u = p)).card ^ 2 ≤
      16 * P.card * S.card ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ Ptyp, (b ^ m) ^ 2 * (T.filter (fun u => f u = p)).card ^ 2
        ≤ ∑ _ ∈ Ptyp, 16 * S.card ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpPT : p ∈ PT := (Finset.mem_filter.mp hp).1
          have hnot : ¬ 4 * S.card < p * (S.filter (fun u => u ≡ a p [MOD p])).card :=
            (Finset.mem_filter.mp hp).2
          have hpP : p ∈ P := hPT_sub hpPT
          have hbmp : b ^ m ≤ p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1.le
          have h1 : b ^ m * (T.filter (fun u => f u = p)).card ≤ 4 * S.card := by
            calc b ^ m * (T.filter (fun u => f u = p)).card
                ≤ p * (S.filter (fun u => u ≡ a p [MOD p])).card :=
                  Nat.mul_le_mul hbmp (hfiber_le p hpPT)
              _ ≤ 4 * S.card := not_lt.mp hnot
          have h2 := Nat.pow_le_pow_left h1 2
          rw [mul_pow, mul_pow] at h2
          simpa using h2
      _ = Ptyp.card * (16 * S.card ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ P.card * (16 * S.card ^ 2) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans hPT_le_P)
      _ = 16 * P.card * S.card ^ 2 := by ring
  -- Exceptional prime sum: (b^m)^2 * ∑_{Pexc} c_p^2 ≤ P.card * S.card^2
  have hexc_bound : (b ^ m) ^ 2 * ∑ p ∈ Pexc, (T.filter (fun u => f u = p)).card ^ 2 ≤
      P.card * S.card ^ 2 := by
    have hN₁' := hN₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn) m h4m hmn a hlow hsparse
    have hN₂' := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn) m h4m hmn a hlow hsparse
    have hPexc_card : n ^ 2 * Pexc.card ≤ P.card := by
      have hsub : Pexc ⊆ P.filter (fun p => 4 * S.card < p * (S.filter (fun u => u ≡ a p [MOD p])).card) :=
        Finset.filter_subset_filter _ hPT_sub
      exact (Nat.mul_le_mul_left (n ^ 2) (Finset.card_le_card hsub)).trans hN₂'
    rw [Finset.mul_sum]
    calc ∑ p ∈ Pexc, (b ^ m) ^ 2 * (T.filter (fun u => f u = p)).card ^ 2
        ≤ ∑ _ ∈ Pexc, n ^ 2 * S.card ^ 2 := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpPT : p ∈ PT := (Finset.mem_filter.mp hp).1
          have hpP : p ∈ P := hPT_sub hpPT
          have hpIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1
          have hpPr := (Finset.mem_filter.mp hpP).2
          have hcap_p := hN₁' p hpPr hpIoc.1 hpIoc.2
          have h1 : b ^ m * (T.filter (fun u => f u = p)).card ≤ n * S.card := by
            calc b ^ m * (T.filter (fun u => f u = p)).card
                ≤ p * (S.filter (fun u => u ≡ a p [MOD p])).card :=
                  Nat.mul_le_mul hpIoc.1.le (hfiber_le p hpPT)
              _ ≤ n * S.card := hcap_p
          have h2 := Nat.pow_le_pow_left h1 2
          rw [mul_pow, mul_pow] at h2
          exact h2
      _ = Pexc.card * (n ^ 2 * S.card ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (n ^ 2 * Pexc.card) * S.card ^ 2 := by ring
      _ ≤ P.card * S.card ^ 2 := Nat.mul_le_mul_right _ hPexc_card
  -- Combine typical + exceptional and apply Chebyshev prime count bound
  have hsum_total : (b ^ m) ^ 2 * ∑ p ∈ PT, (T.filter (fun u => f u = p)).card ^ 2 ≤
      17 * P.card * S.card ^ 2 := by
    rw [hsum_split, mul_add]
    linarith
  have hcheb : n * P.card ≤ 36 * b * b ^ m :=
    prime_block_card_bound hb (by have := le_trans (le_max_right _ _) hn; omega) h4m
  have hn_ge : 300 * b ≤ n := by have := le_trans (le_max_right _ _) hn; omega
  have hbm_pos : 0 < (b ^ m) ^ 2 := by positivity
  have hn2_pos : 0 < n ^ 2 := by
    have : 0 < n := by omega
    positivity
  have hbig : n ^ 2 * ((b ^ m) ^ 2 * (4 * PT.card * ∑ p ∈ PT, (T.filter (fun u => f u = p)).card ^ 2)) ≤
      n ^ 2 * ((b ^ m) ^ 2 * S.card ^ 2) := by
    have hstep1 : (b ^ m) ^ 2 * (4 * PT.card * ∑ p ∈ PT, (T.filter (fun u => f u = p)).card ^ 2) ≤
        68 * P.card ^ 2 * S.card ^ 2 := by
      calc (b ^ m) ^ 2 * (4 * PT.card * ∑ p ∈ PT, (T.filter (fun u => f u = p)).card ^ 2)
          = 4 * PT.card * ((b ^ m) ^ 2 * ∑ p ∈ PT, (T.filter (fun u => f u = p)).card ^ 2) := by ring
        _ ≤ 4 * P.card * (17 * P.card * S.card ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 hPT_le_P) hsum_total
        _ = 68 * P.card ^ 2 * S.card ^ 2 := by ring
    have hstep2 : n ^ 2 * (68 * P.card ^ 2) ≤ n ^ 2 * (b ^ m) ^ 2 := by
      have hsq : (n * P.card) ^ 2 ≤ (36 * b * b ^ m) ^ 2 := Nat.pow_le_pow_left hcheb 2
      have h300 : (300 * b) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn_ge 2
      calc n ^ 2 * (68 * P.card ^ 2)
          = 68 * (n * P.card) ^ 2 := by ring
        _ ≤ 68 * (36 * b * b ^ m) ^ 2 := Nat.mul_le_mul_left 68 hsq
        _ = 88128 * b ^ 2 * (b ^ m) ^ 2 := by ring
        _ ≤ (300 * b) ^ 2 * (b ^ m) ^ 2 := by
            refine Nat.mul_le_mul_right _ ?_
            calc 88128 * b ^ 2 ≤ 90000 * b ^ 2 := Nat.mul_le_mul_right _ (by decide)
              _ = (300 * b) ^ 2 := by ring
        _ ≤ n ^ 2 * (b ^ m) ^ 2 := Nat.mul_le_mul_right _ h300
    calc n ^ 2 * ((b ^ m) ^ 2 * (4 * PT.card * ∑ p ∈ PT, (T.filter (fun u => f u = p)).card ^ 2))
        ≤ n ^ 2 * (68 * P.card ^ 2 * S.card ^ 2) := Nat.mul_le_mul_left _ hstep1
      _ = (n ^ 2 * (68 * P.card ^ 2)) * S.card ^ 2 := by ring
      _ ≤ (n ^ 2 * (b ^ m) ^ 2) * S.card ^ 2 := Nat.mul_le_mul_right _ hstep2
      _ = n ^ 2 * ((b ^ m) ^ 2 * S.card ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left hbig hn2_pos) hbm_pos

end OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R2_H3_R1
