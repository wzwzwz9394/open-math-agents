import OMAReductions.R_oeis_a019294_R1_H2_R1

/-!
# Static packing by large primes

Take every prime above √N up to N and use the prime itself as the label.
Chebyshev's elementary lower bound absorbs the discarded initial segment,
the exceptional set budget and any fixed power strictly below one.
-/

-- Credit: @qwe75983 with OpenAI Codex

open Filter Finset Real

namespace OMA.P_oeis_a019294_R1_H2_R1_H1

private lemma budget (N : ℕ) (hN : 1 < (N : ℝ)) (hL : 64 ≤ log N) :
    8 * (↑(N / (Nat.log 2 N)^2 : ℕ) : ℝ) * log N ≤ N := by
  have h : log N ≤ (Nat.log 2 N : ℝ) + 1 := by
    have hu : (N : ℝ) ≤ 2 ^ (Nat.log 2 N + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    have e := Real.log_le_log (by linarith : 0 < (N : ℝ)) hu
    rw [Real.log_pow] at e
    push_cast at e
    exact e.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))
  have hsq : 8 * log N ≤ (Nat.log 2 N : ℝ)^2 := by
    nlinarith [sq_nonneg ((Nat.log 2 N : ℝ)-8)]
  calc
    _ = (↑(N / (Nat.log 2 N)^2 : ℕ) : ℝ) * (8 * log N) := by ring
    _ ≤ (↑(N / (Nat.log 2 N)^2 : ℕ) : ℝ) * (Nat.log 2 N : ℝ)^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ N := by exact_mod_cast Nat.div_mul_le_self N ((Nat.log 2 N)^2)

private lemma powerBound {u : ℝ} (hu : u < 1) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ)^u * log N ≤ (N : ℝ) / 24 := by
  have hp := (isLittleO_log_rpow_atTop (sub_pos.mpr hu)).bound
    (show (0 : ℝ) < 1 / 24 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hp, eventually_gt_atTop 0] with N h hn
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  change ‖log (N : ℝ)‖ ≤ 1 / 24 * ‖(N : ℝ)^(1-u)‖ at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hN _)] at h
  calc
    _ ≤ (N : ℝ)^u * (1 / 24 * (N : ℝ)^(1-u)) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (by positivity)
    _ = (N : ℝ)^u * (N : ℝ)^(1-u) / 24 := by ring
    _ = _ := by rw [← Real.rpow_add hN, show u + (1-u) = 1 by ring, Real.rpow_one]

theorem main : OMA.R_oeis_a019294_R1_H2_R1.H1 := by
  intro s hs
  let u := max ((s : ℝ) - ((3/5 : ℚ) : ℝ)) (1/2 : ℝ)
  have hu : u < 1 := by
    unfold u
    rw [max_lt_iff]
    constructor
    · norm_num
      linarith
    · norm_num
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (64 : ℝ))
  filter_upwards [powerBound hu, hl, eventually_gt_atTop 1] with N hpow hL hn
  change 64 ≤ log (N : ℝ) at hL
  have hN : 1 < (N : ℝ) := by exact_mod_cast hn
  have hx : 0 < (N : ℝ) := by linarith
  have hlog := Real.log_pos hN
  let A := N.primesLE \ range (N.sqrt+1)
  refine ⟨A, id, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨hp, h⟩ := mem_sdiff.mp hp
    obtain ⟨hpn, ph⟩ := Nat.mem_primesLE.mp hp
    exact ⟨mem_Icc.mpr ⟨ph.one_le,hpn⟩, ph,
      Nat.sqrt_lt'.mp (Nat.le_of_not_lt (mt mem_range.mpr h)), dvd_refl p⟩
  · intro i _ j _ he
    exact congrArg Prod.snd he
  have hc : (Nat.primeCounting N : ℝ) ≤ (A.card : ℝ) + (N.sqrt : ℝ) + 1 := by
    have h : N.primesLE.card ≤ A.card + (range (N.sqrt+1)).card :=
      card_le_card_sdiff_add_card
    rw [Nat.primesLE_card_eq_primeCounting, card_range, ← add_assoc] at h
    exact_mod_cast h
  have hsqrt : (N.sqrt : ℝ) ≤ (N : ℝ)^u := by
    calc
      _ ≤ √(N : ℝ) := (Real.le_sqrt (by positivity) hx.le).mpr (by
        exact_mod_cast Nat.le_sqrt'.mp (le_refl N.sqrt))
      _ ≤ _ := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hN.le (le_max_right _ _)
  have hpi := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge N)
  have hlog' : log ((N : ℝ) + 1) ≤ 2 * log N := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    have h := Real.log_le_log (by positivity : 0 < (N : ℝ) + 1)
      (show (N : ℝ)+1 ≤ (N : ℝ)^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have h1 : (1 : ℝ) ≤ (N : ℝ)^u := Real.one_le_rpow hN.le
    (le_trans (by norm_num : (0 : ℝ) ≤ 1/2) (le_max_right _ _))
  have hbound : (N : ℝ)^u ≤ A.card - (↑(N / (Nat.log 2 N)^2 : ℕ) : ℝ) := by
    apply le_of_mul_le_mul_right _ hlog
    linarith only [hpow, hpi, hlog', budget N hN hL,
      mul_le_mul_of_nonneg_right hsqrt hlog.le, mul_le_mul_of_nonneg_right hc hlog.le,
      mul_le_mul_of_nonneg_right h1 hlog.le,
      mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9]) hx.le, hx]
  calc
    _ ≤ (N : ℝ)^(((3/5 : ℚ) : ℝ) + u) :=
      Real.rpow_le_rpow_of_exponent_le hN.le (by unfold u; exact sub_le_iff_le_add'.mp (le_max_left _ _))
    _ ≤ _ := by rw [Real.rpow_add hx]; exact mul_le_mul_of_nonneg_left hbound (by positivity)

end OMA.P_oeis_a019294_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a019294_R1_H2_R1.H1 :=
  OMA.P_oeis_a019294_R1_H2_R1_H1.main
