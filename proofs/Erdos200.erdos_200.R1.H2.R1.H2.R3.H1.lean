import OMAReductions.R_Erdos200_erdos_200_R1_H2_R1_H2_R3

-- Credit: @lee-pedri for the squaring interval argument
-- Credit: @marcusbuffett for the geometric block lemmas
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/Erdos394.erdos_394.variants.hall_bound.lean#L3826-L4133 (via LTS Wiki)
-- The auxiliary geometric block estimate and its proof below are from
-- HallBoundProof (LTS Wiki, Erdős 394), based on @williamjblair's
-- https://github.com/williamjblair/lean-proofs/tree/4f915a323443bfb1709a6805a013812016dca88a/starfleet/erdos-394
-- and https://github.com/plby/lean-proofs/tree/main/src/latest/ErdosProblems/Erdos394.
-- Use only whole blocks strictly inside the squaring interval.

open Nat Filter Finset
namespace SquaringInterval

/-- Sum of reciprocals of primes at most `N`. -/
noncomputable def primeReciprocalSum (N : ℕ) : ℝ :=
  ∑ p ∈ N.primesLE, (1 / p : ℝ)

/-- The reciprocal mass in `(a,b]` dominates the number of primes in that
interval divided by `b`. -/
theorem primeCounting_sub_div_le_primeReciprocalSum_sub
    {a b : ℕ} (hab : a ≤ b) (_hb : 0 < b) :
    ((b.primeCounting - a.primeCounting : ℕ) : ℝ) / b ≤
      primeReciprocalSum b - primeReciprocalSum a := by
  let block := b.primesLE \ a.primesLE
  have hsub : a.primesLE ⊆ b.primesLE := Nat.primesLE_mono hab
  have hcard : block.card = b.primeCounting - a.primeCounting := by
    dsimp [block]
    rw [Finset.card_sdiff_of_subset hsub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have hterm : ∀ p ∈ block, (1 / (b : ℝ)) ≤ (1 / (p : ℝ)) := by
    intro p hp
    have hp' := Finset.mem_sdiff.mp hp |>.1
    have hple : p ≤ b := (Nat.mem_primesLE.mp hp').1
    have hppos : 0 < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow
        (show p ∈ (b + 1).primesBelow by simpa [Nat.primesLE] using hp')).pos
    exact one_div_le_one_div_of_le hppos (by exact_mod_cast hple)
  have hsum : (block.card : ℝ) / b ≤ ∑ p ∈ block, (1 / p : ℝ) := by
    calc
      (block.card : ℝ) / b = ∑ _p ∈ block, (1 / (b : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ ∑ p ∈ block, (1 / p : ℝ) := Finset.sum_le_sum hterm
  have hdiff : (∑ p ∈ block, (1 / p : ℝ)) =
      primeReciprocalSum b - primeReciprocalSum a := by
    have hs := Finset.sum_sdiff hsub (f := fun p : ℕ ↦ (1 / p : ℝ))
    unfold primeReciprocalSum
    linarith
  rw [← hcard]
  exact hsum.trans_eq hdiff

/-- A convenient eventual lower Chebyshev bound for the prime-counting
function. -/
theorem eventually_log_two_half_mul_div_log_le_primeCounting :
    ∀ᶠ x : ℝ in atTop,
      (Real.log 2 / 2) * x / Real.log x ≤ (⌊x⌋₊.primeCounting : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 < Real.log 2 / 8 := div_pos hlog2 (by norm_num)
  have hsmall := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [eventually_ge_atTop (16 : ℝ), hsmall] with x hx hlog
  have hxpos : 0 < x := by linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
  simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg hxpos.le,
    abs_of_nonneg hlogxpos.le] at hlog
  have hx2pos : 0 < x + 2 := by linarith
  have h2xpos : 0 < 2 * x := mul_pos (by norm_num) hxpos
  have hlogadd : Real.log (x + 2) ≤ Real.log (2 * x) :=
    Real.strictMonoOn_log.monotoneOn hx2pos h2xpos (by linarith)
  have hlogmul : Real.log (2 * x) = Real.log 2 + Real.log x := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
  have hconst : 2 * Real.log 2 ≤ (Real.log 2 / 8) * x := by
    nlinarith
  have hnum : (Real.log 2 / 2) * x ≤
      (x - 1) * Real.log 2 - Real.log (x + 2) := by
    nlinarith
  calc
    (Real.log 2 / 2) * x / Real.log x ≤
        ((x - 1) * Real.log 2 - Real.log (x + 2)) / Real.log x :=
      (div_le_div_iff_of_pos_right hlogxpos).2 hnum
    _ ≤ (⌊x⌋₊.primeCounting : ℝ) := Chebyshev.pi_ge' (by linarith)

/-- One geometric prime block contributes a reciprocal mass comparable to
`1/log n`, assuming the standard Chebyshev upper and lower estimates at its
endpoints. -/
theorem log_two_div_sixteen_log_le_primeReciprocal_block
    {n : ℕ} (hn : 16 ≤ n)
    (hlower : (Real.log 2 / 2) * (16 * n : ℝ) / Real.log (16 * n) ≤
      ((16 * n).primeCounting : ℝ))
    (hupper : (n.primeCounting : ℝ) ≤
      (Real.log 4 + Real.log 2) * n / Real.log n) :
    Real.log 2 / (16 * Real.log n) ≤
      primeReciprocalSum (16 * n) - primeReciprocalSum n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog16n : Real.log (16 * n : ℝ) = Real.log 16 + Real.log n := by
    rw [Real.log_mul (by norm_num) (by positivity : (n : ℝ) ≠ 0)]
  have hlog16_le : Real.log (16 : ℝ) ≤ Real.log n := by
    exact Real.strictMonoOn_log.monotoneOn (by norm_num)
      (show (0 : ℝ) < n by positivity) (by exact_mod_cast hn)
  have hden : Real.log (16 * n : ℝ) ≤ 2 * Real.log n := by
    rw [hlog16n]
    linarith
  have h16n : (1 : ℝ) < 16 * n := by
    exact_mod_cast (show 1 < 16 * n by omega)
  have hendpoint : 4 * Real.log 2 * n / Real.log n ≤
      (Real.log 2 / 2) * (16 * n : ℝ) / Real.log (16 * n) := by
    rw [div_le_div_iff₀ hlogn (Real.log_pos h16n)]
    nlinarith [mul_nonneg (show 0 ≤ 4 * Real.log 2 * (n : ℝ) by positivity)
      (sub_nonneg.mpr hden)]
  have hbig := hendpoint.trans hlower
  let A : ℝ := Real.log 2 * n / Real.log n
  have hbig' : 4 * A ≤ ((16 * n).primeCounting : ℝ) := by
    calc
      4 * A = 4 * Real.log 2 * n / Real.log n := by dsimp [A]; ring
      _ ≤ ((16 * n).primeCounting : ℝ) := hbig
  have hupper' : (n.primeCounting : ℝ) ≤ 3 * A := by
    rw [hlog4] at hupper
    calc
      (n.primeCounting : ℝ) ≤
          (2 * Real.log 2 + Real.log 2) * n / Real.log n := hupper
      _ = 3 * A := by dsimp [A]; ring
  have hcountR : Real.log 2 * n / Real.log n ≤
      ((16 * n).primeCounting : ℝ) - (n.primeCounting : ℝ) := by
    change A ≤ _
    linarith
  have hpimon : n.primeCounting ≤ (16 * n).primeCounting :=
    Nat.monotone_primeCounting (by omega)
  have hcount : Real.log 2 * n / Real.log n ≤
      (((16 * n).primeCounting - n.primeCounting : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpimon]
    exact hcountR
  have hdiv := div_le_div_of_nonneg_right hcount
    (show 0 ≤ (16 * n : ℝ) by positivity)
  have hblock : (((16 * n).primeCounting - n.primeCounting : ℕ) : ℝ) /
      (16 * n : ℝ) ≤ primeReciprocalSum (16 * n) - primeReciprocalSum n := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      primeCounting_sub_div_le_primeReciprocalSum_sub
        (show n ≤ 16 * n by omega) (show 0 < 16 * n by positivity)
  calc
    Real.log 2 / (16 * Real.log n) =
        (Real.log 2 * n / Real.log n) / (16 * n : ℝ) := by field_simp
    _ ≤ (((16 * n).primeCounting - n.primeCounting : ℕ) : ℝ) /
        (16 * n : ℝ) := hdiv
    _ ≤ primeReciprocalSum (16 * n) - primeReciprocalSum n := hblock

/-- Eventually every multiplicative block `(n,16n]` contributes at least
`log 2 /(16 log n)` to the prime reciprocal sum. -/
theorem eventually_primeReciprocal_block_lower :
    ∀ᶠ n : ℕ in atTop, Real.log 2 / (16 * Real.log n) ≤
      primeReciprocalSum (16 * n) - primeReciprocalSum n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlower :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 16)).eventually
      eventually_log_two_half_mul_div_log_le_primeCounting
  have hupper := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le hlog2)
  filter_upwards [eventually_ge_atTop 16, hlower, hupper] with n hn hl hu
  apply log_two_div_sixteen_log_le_primeReciprocal_block hn
  · have hf : ⌊(16 : ℝ) * (n : ℝ)⌋₊ = 16 * n := by
      calc
        ⌊(16 : ℝ) * (n : ℝ)⌋₊ = ⌊((16 * n : ℕ) : ℝ)⌋₊ := by norm_num
        _ = 16 * n := Nat.floor_natCast _
    simpa only [Nat.cast_mul, Nat.cast_ofNat, hf] using hl
  · simpa only [Nat.floor_natCast] using hu

/-- Re-express the geometric block bound at `n=16^j`. -/
theorem one_div_sixtyfour_mul_le_primeReciprocal_pow_block
    {j : ℕ} (hj : 0 < j)
    (hblock : Real.log 2 / (16 * Real.log (16 ^ j : ℕ)) ≤
      primeReciprocalSum (16 * 16 ^ j) - primeReciprocalSum (16 ^ j)) :
    (1 : ℝ) / (64 * j) ≤
      primeReciprocalSum (16 ^ (j + 1)) - primeReciprocalSum (16 ^ j) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlogpow : Real.log ((16 ^ j : ℕ) : ℝ) = j * (4 * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    congr 1
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  rw [show 16 ^ (j + 1) = 16 * 16 ^ j by rw [pow_succ']]
  calc
    (1 : ℝ) / (64 * j) = Real.log 2 / (16 * Real.log (16 ^ j : ℕ)) := by
      rw [hlogpow]
      field_simp
      ring
    _ ≤ _ := hblock

/-- The reciprocal lower bound holds eventually on every geometric power
block `(16^j,16^(j+1)]`. -/
theorem eventually_one_div_sixtyfour_le_primeReciprocal_pow_block :
    ∀ᶠ j : ℕ in atTop, (1 : ℝ) / (64 * j) ≤
      primeReciprocalSum (16 ^ (j + 1)) - primeReciprocalSum (16 ^ j) := by
  have hblocks :=
    (tendsto_pow_atTop_atTop_of_one_lt (r := (16 : ℕ)) (by norm_num)).eventually
      eventually_primeReciprocal_block_lower
  filter_upwards [eventually_gt_atTop 0, hblocks] with j hj hblock
  exact one_div_sixtyfour_mul_le_primeReciprocal_pow_block hj hblock

/-- From exponent k+1 through 2k-2 there are k-2 blocks, each
contributing at least 1/(128k). -/
private theorem inside_blocks (k : ℕ) (hk : 4 ≤ k)
    (hb : ∀ j : ℕ, k ≤ j → (1 : ℝ) / (64 * j) ≤
      primeReciprocalSum (16 ^ (j + 1)) - primeReciprocalSum (16 ^ j)) :
    (1 : ℝ) / 256 ≤ primeReciprocalSum (16 ^ (2*k-1)) -
      primeReciprocalSum (16 ^ (k+1)) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have kp : (0 : ℝ) < k := by linarith
  calc
    (1 : ℝ) / 256 ≤ ∑ _j ∈ Ico (k+1) (2*k-1), (1 : ℝ) / (128 * k) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*k-1-(k+1) = k-2 by omega,
        Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat, ← mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).2
      linarith
    _ ≤ ∑ j ∈ Ico (k+1) (2*k-1),
          (primeReciprocalSum (16 ^ (j+1)) - primeReciprocalSum (16 ^ j)) := by
      refine sum_le_sum fun j hj => ?_
      obtain ⟨hl, hu⟩ := mem_Ico.mp hj
      have hjp : 0 < j := by omega
      have hjk : (j : ℝ) ≤ 2 * k := by exact_mod_cast (show j ≤ 2 * k by omega)
      exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (hb j (by omega))
    _ = _ := sum_Ico_sub (fun j => primeReciprocalSum (16 ^ j)) (by omega)

end SquaringInterval

open SquaringInterval

theorem OMA.solution : OMA.R_Erdos200_erdos_200_R1_H2_R1_H2_R3.H1 := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 eventually_one_div_sixtyfour_le_primeReciprocal_pow_block
  refine ⟨1 / 256, by norm_num, 16 ^ (J+4), ?_⟩
  intro x hx
  let k := Nat.log 16 x
  have hk : J+4 ≤ k := Nat.le_log_of_pow_le (by norm_num) hx
  have hx0 : x ≠ 0 := (lt_of_lt_of_le (by positivity) hx).ne'
  have lo : x < 16 ^ (k+1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have hi : 16 ^ (2*k-1) < x^2 := by
    calc
      16 ^ (2*k-1) < (16 : ℕ) ^ (k*2) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      _ ≤ x^2 := by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_log_le_self 16 hx0) 2
  have hs : (16 ^ (k+1) : ℕ).primesLE ⊆ (16 ^ (2*k-1) : ℕ).primesLE :=
    Nat.primesLE_mono (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine (inside_blocks k (by omega) (fun j hj => hJ j (by omega))).trans ?_
  unfold primeReciprocalSum
  rw [← sum_sdiff_eq_sub hs]
  refine sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
  intro p hp
  obtain ⟨hu, hl⟩ := mem_sdiff.mp hp
  obtain ⟨hpu, hprime⟩ := Nat.mem_primesLE.mp hu
  have hpl : 16 ^ (k+1) < p := lt_of_not_ge fun h => hl (Nat.mem_primesLE.mpr ⟨h, hprime⟩)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hprime⟩
