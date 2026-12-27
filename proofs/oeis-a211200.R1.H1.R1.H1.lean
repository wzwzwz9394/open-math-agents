import OMAReductions.R_oeis_a211200_R1_H1_R1
-- Credit: @tarnhold, @Pampasgras, @survexman, @justinehler
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4d72260b917098d0e812ca4d8a59c98c5503dc7/reductions/oeis-a211200.R1.lean
-- Source: https://github.com/ddanila/lefttosolve/blob/84f09ca9/proofs/oeis-a343087.R1.H2.R1.H1.R1.H1.lean

/-!
The harmonic comparison is from @tarnhold's R1 and the modular powering
and small-prime test are from the cited A343087 proof. The new comparison
uses just two divisors of k, namely k and k/p. It suffices to find a prime
q < k with p(k-q) ≤ (q-p) H(q) log H(q). We certify 320 intervals up to
2^115 using a small-prime test or a power-of-two order witness. Above
that threshold Bertrand's theorem supplies q for every p ≤ 300.
-/

namespace RecordGap

/-- The following harmonic estimates and witness comparison are adapted from @tarnhold’s R1. -/
lemma H_one : OMA.S_oeis_a211200.H 1 = 1 := by
  unfold OMA.S_oeis_a211200.H
  norm_num

lemma H_succ (n : ℕ) :
    OMA.S_oeis_a211200.H (n + 1) = OMA.S_oeis_a211200.H n + 1 / ((n + 1 : ℕ) : ℝ) := by
  unfold OMA.S_oeis_a211200.H
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert]
  · ring
  · simp only [Finset.mem_Icc]
    omega

lemma H_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ OMA.S_oeis_a211200.H n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = 1 + d := ⟨n - 1, by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, H_one]
  | succ d ih =>
    have heq : 1 + (d + 1) = (1 + d) + 1 := by omega
    rw [heq, H_succ]
    have ihd := ih (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (((1 + d) + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma H_pos {n : ℕ} (hn : 1 ≤ n) : 0 < OMA.S_oeis_a211200.H n := by
  linarith [H_ge_one hn]

lemma H_mono {m n : ℕ} (hmn : m ≤ n) :
    OMA.S_oeis_a211200.H m ≤ OMA.S_oeis_a211200.H n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have heq : m + (d + 1) = (m + d) + 1 := by omega
    rw [heq, H_succ]
    have ihd := ih (by omega)
    have hpos : (0 : ℝ) ≤ 1 / (((m + d) + 1 : ℕ) : ℝ) := by positivity
    linarith

lemma H_le_mul {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    OMA.S_oeis_a211200.H k ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hHp_ge1 : 1 ≤ OMA.S_oeis_a211200.H p := H_ge_one hp
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero =>
    simp [ne_of_gt hp_pos]
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ]
    have hle_den : (p : ℝ) ≤ (((p + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show p ≤ (p + d) + 1 by omega)
    have hinv : 1 / (((p + d) + 1 : ℕ) : ℝ) ≤ 1 / (p : ℝ) :=
      one_div_le_one_div_of_le hp_pos hle_den
    have hinv_Hp : 1 / (p : ℝ) ≤ (1 / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
      have hpos_inv : 0 ≤ 1 / (p : ℝ) := by positivity
      nlinarith
    have hcast : ((((p + d) + 1 : ℕ) : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p =
        (((p + d : ℕ) : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p +
          (1 / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
      push_cast
      ring
    linarith

lemma exp_inv_succ_le {m : ℕ} (hm : 1 ≤ m) :
    Real.exp (1 / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h1 : (- (1 / ((m + 1 : ℕ) : ℝ))) + 1 ≤ Real.exp (- (1 / ((m + 1 : ℕ) : ℝ))) :=
    Real.add_one_le_exp (- (1 / ((m + 1 : ℕ) : ℝ)))
  have hsub : (- (1 / ((m + 1 : ℕ) : ℝ))) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hsub, Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / ((m + 1 : ℕ) : ℝ)) := Real.exp_pos _
  rw [le_inv_comm₀ (by positivity) hexp_pos] at h1
  have hinv_eq : ((m : ℝ) / ((m + 1 : ℕ) : ℝ))⁻¹ = ((m + 1 : ℕ) : ℝ) / (m : ℝ) :=
    inv_div (m : ℝ) ((m + 1 : ℕ) : ℝ)
  linarith

lemma exp_H_le_mul {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    Real.exp (OMA.S_oeis_a211200.H k) ≤
      ((k : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero =>
    simp [ne_of_gt hp_pos]
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ, Real.exp_add]
    have hstep := exp_inv_succ_le (m := p + d) (by omega)
    have hexp_pos : 0 ≤ Real.exp (OMA.S_oeis_a211200.H (p + d)) := le_of_lt (Real.exp_pos _)
    have hexp_step_pos : 0 ≤ Real.exp (1 / (((p + d) + 1 : ℕ) : ℝ)) := le_of_lt (Real.exp_pos _)
    have hmul : Real.exp (OMA.S_oeis_a211200.H (p + d)) *
          Real.exp (1 / (((p + d) + 1 : ℕ) : ℝ)) ≤
        ((((p + d : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p)) *
          ((((p + d) + 1 : ℕ) : ℝ) / ((p + d : ℕ) : ℝ)) :=
      mul_le_mul ihd hstep hexp_step_pos (by positivity)
    have hpd_pos : (0 : ℝ) < ((p + d : ℕ) : ℝ) := by exact_mod_cast (show 0 < p + d by omega)
    have hsimp : ((((p + d : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p)) *
          ((((p + d) + 1 : ℕ) : ℝ) / ((p + d : ℕ) : ℝ)) =
        ((((p + d) + 1 : ℕ) : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := by
      field_simp
    linarith

lemma H_sub_le {p k : ℕ} (hpk : p ≤ k) :
    OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p ≤
      ((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
  have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨d, rfl⟩ : ∃ d, k = p + d := ⟨k - p, by omega⟩
  induction d with
  | zero => simp
  | succ d ih =>
    have ihd := ih (by omega)
    have heq : p + (d + 1) = (p + d) + 1 := by omega
    rw [heq, H_succ]
    have hsub1 : p + d - p = d := by omega
    have hsub2 : (p + d) + 1 - p = d + 1 := by omega
    rw [hsub1] at ihd
    rw [hsub2]
    have hden : ((p + 1 : ℕ) : ℝ) ≤ (((p + d) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show p + 1 ≤ (p + d) + 1 by omega)
    have hinv : 1 / (((p + d) + 1 : ℕ) : ℝ) ≤ 1 / ((p + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le hp1_pos hden
    have hadd : ((d : ℝ) / ((p + 1 : ℕ) : ℝ)) + 1 / ((p + 1 : ℕ) : ℝ) =
        ((d + 1 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
      push_cast
      ring
    linarith

lemma log_H_le {p k : ℕ} (hp : 1 ≤ p) (hpk : p ≤ k) :
    Real.log (OMA.S_oeis_a211200.H k) ≤
      Real.log (OMA.S_oeis_a211200.H p) +
        (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p := by
  have hHp : 0 < OMA.S_oeis_a211200.H p := H_pos hp
  have hHk : 0 < OMA.S_oeis_a211200.H k := H_pos (by omega)
  have hdiv : 0 < OMA.S_oeis_a211200.H k / OMA.S_oeis_a211200.H p := div_pos hHk hHp
  have hlog := Real.log_le_sub_one_of_pos hdiv
  rw [Real.log_div (ne_of_gt hHk) (ne_of_gt hHp)] at hlog
  have hsub : OMA.S_oeis_a211200.H k / OMA.S_oeis_a211200.H p - 1 =
      (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p := by
    field_simp
  linarith

lemma sigma_one_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_apply, hp.divisors, Finset.sum_pair (by exact ne_of_lt hp.one_lt)]
  ring

lemma sigma_one_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  have hmem : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hle : 1 ^ 1 ≤ ∑ d ∈ n.divisors, d ^ 1 :=
    Finset.single_le_sum (fun d _ => Nat.zero_le (d ^ 1)) hmem
  omega

lemma f_le_of_witness {p k : ℕ} {A L C : ℝ}
    (hp2 : 2 ≤ p) (hpk : p ≤ k)
    (hA1 : 1 < A) (hA_le : A ≤ OMA.S_oeis_a211200.H p)
    (hL_pos : 0 < L) (hL_le : L ≤ Real.log (OMA.S_oeis_a211200.H p))
    (hC1 : 1 ≤ C)
    (hC_log : 1 + (((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)) / (A * L) ≤ C)
    (hC_sig : C * (k : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (p : ℝ) * ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ)) :
    OMA.S_oeis_a211200.f k ≤ OMA.S_oeis_a211200.f p := by
  unfold OMA.S_oeis_a211200.f
  apply Nat.floor_mono
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hHp_pos : 0 < OMA.S_oeis_a211200.H p := by linarith
  have hlogHp_pos : 0 < Real.log (OMA.S_oeis_a211200.H p) := lt_of_lt_of_le hL_pos hL_le
  have hHk_le1 : OMA.S_oeis_a211200.H k ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p :=
    H_le_mul hp1 hpk
  have hHk_le : OMA.S_oeis_a211200.H k ≤ C * ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by
    have hprod_nonneg : 0 ≤ ((k : ℝ) / (p : ℝ)) * OMA.S_oeis_a211200.H p := by positivity
    nlinarith
  set δ : ℝ := ((k - p : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ)
  have hδ_nonneg : 0 ≤ δ := by positivity
  have hdiff_le : OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p ≤ δ := H_sub_le hpk
  have hdiff_nonneg : 0 ≤ OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p :=
    sub_nonneg.mpr (H_mono hpk)
  have hAL_le : A * L ≤ OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p) :=
    mul_le_mul hA_le hL_le (le_of_lt hL_pos) (le_of_lt hHp_pos)
  have hquot_le : (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
        (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) ≤ δ / (A * L) := by
    calc
      (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
          (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p))
        ≤ δ / (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) :=
          div_le_div_of_nonneg_right hdiff_le (by positivity)
      _ ≤ δ / (A * L) :=
          div_le_div_of_nonneg_left hδ_nonneg (by positivity) hAL_le
  have hlog_le : Real.log (OMA.S_oeis_a211200.H k) ≤ C * Real.log (OMA.S_oeis_a211200.H p) := by
    have hbase := log_H_le hp1 hpk
    have hrew : Real.log (OMA.S_oeis_a211200.H p) +
          (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) / OMA.S_oeis_a211200.H p =
        Real.log (OMA.S_oeis_a211200.H p) *
          (1 + (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
            (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p))) := by
      field_simp
    rw [hrew] at hbase
    have h1_le_C : 1 + (OMA.S_oeis_a211200.H k - OMA.S_oeis_a211200.H p) /
          (OMA.S_oeis_a211200.H p * Real.log (OMA.S_oeis_a211200.H p)) ≤ C := by
      linarith
    exact le_trans hbase (by nlinarith)
  have hexp_le : Real.exp (OMA.S_oeis_a211200.H k) ≤
      ((k : ℝ) / (p : ℝ)) * Real.exp (OMA.S_oeis_a211200.H p) := exp_H_le_mul hp1 hpk
  have hlogHk_nonneg : 0 ≤ Real.log (OMA.S_oeis_a211200.H k) :=
    Real.log_nonneg (H_ge_one (by omega))
  have hprod_le : Real.exp (OMA.S_oeis_a211200.H k) * Real.log (OMA.S_oeis_a211200.H k) ≤
      C * ((k : ℝ) / (p : ℝ)) *
        (Real.exp (OMA.S_oeis_a211200.H p) * Real.log (OMA.S_oeis_a211200.H p)) := by
    have hm := mul_le_mul hexp_le hlog_le hlogHk_nonneg (by positivity)
    linarith
  set Np : ℝ := OMA.S_oeis_a211200.H p +
    Real.exp (OMA.S_oeis_a211200.H p) * Real.log (OMA.S_oeis_a211200.H p)
  set Nk : ℝ := OMA.S_oeis_a211200.H k +
    Real.exp (OMA.S_oeis_a211200.H k) * Real.log (OMA.S_oeis_a211200.H k)
  have hNk_le : Nk ≤ C * ((k : ℝ) / (p : ℝ)) * Np := by
    dsimp [Nk, Np]
    linarith
  have hNp_pos : 0 ≤ Np := by
    dsimp [Np]
    positivity
  have hsig_p_pos : (0 : ℝ) < ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_pos hp1
  have hsig_k_pos : (0 : ℝ) < ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by
    exact_mod_cast sigma_one_pos (by omega)
  rw [div_le_div_iff₀ hsig_k_pos hsig_p_pos]
  have h1 : Nk * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) ≤
      (C * ((k : ℝ) / (p : ℝ)) * Np) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hNk_le (le_of_lt hsig_p_pos)
  have h2 : (C * ((k : ℝ) / (p : ℝ)) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) ≤
      ((ArithmeticFunction.sigma 1 k : ℕ) : ℝ) := by
    rw [div_eq_mul_inv]
    have hmul_p : (C * ((k : ℝ) * (p : ℝ)⁻¹) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) * (p : ℝ) =
        C * (k : ℝ) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) := by
      field_simp
    nlinarith
  have h3 : (C * ((k : ℝ) / (p : ℝ)) * Np) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) =
      Np * (C * ((k : ℝ) / (p : ℝ)) * ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ)) := by ring
  nlinarith

end RecordGap

namespace RecordGap

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp


/-- The order of w^s modulo any prime divisor of q is 2^(a+1). -/
theorem byOrder {q a w s : ℕ} (hq : 3 ≤ q) (hodd : q % 2 ≠ 0)
    (hsq : q < 2^(a+1) * 2^(a+1))
    (hpow : w^(s*2^a) % q = q - 1) : q.Prime := by
  by_contra hn
  let r := q.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hd : r ∣ q := Nat.minFac_dvd q
  have hr2 : r * r ≤ q := by
    simpa [r, sq] using Nat.minFac_sq_le_self (by omega : 0 < q) hn
  have hr3 : 3 ≤ r := by
    have := hr.two_le
    by_contra! h
    rw [show r = 2 by omega] at hd
    exact hodd (Nat.mod_eq_zero_of_dvd hd)
  have : Fact r.Prime := ⟨hr⟩
  let x := (w : ZMod r)^s
  have hpow' : w^(s*2^a) + 1 ≡ 0 [MOD q] := by
    show (w^(s*2^a) + 1) % q = 0 % q
    rw [Nat.add_mod, hpow, Nat.mod_eq_of_lt (by omega : 1 < q),
      show q - 1 + 1 = q by omega, Nat.mod_self, Nat.zero_mod]
  have hx : x^(2^a) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have h := (ZMod.natCast_eq_natCast_iff _ _ r).mpr (hpow'.of_dvd hd)
    simpa [x, pow_mul] using h
  have hne : x^(2^a) ≠ 1 := by
    intro he
    have h : ((2 : ℕ) : ZMod r) = 0 := by
      calc
        _ = 1 + 1 := by norm_num
        _ = x^(2^a) + 1 := by rw [he]
        _ = 0 := by rw [hx, neg_add_cancel]
    have hrd := (ZMod.natCast_eq_zero_iff 2 r).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hrd
    omega
  have he : x^(2^(a+1)) = 1 := by
    rw [pow_succ 2, pow_mul, hx]
    norm_num
  have horder : orderOf x = 2^(a+1) := orderOf_eq_prime_pow hne he
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity : 2^(a+1) ≠ 0)] at he
    exact zero_ne_one he
  have hxord := ZMod.orderOf_dvd_card_sub_one hx0
  rw [horder] at hxord
  have hl := Nat.le_of_dvd (by omega : 0 < r-1) hxord
  have := Nat.mul_le_mul (show 2^(a+1) ≤ r by omega) (show 2^(a+1) ≤ r by omega)
  omega

def primeTest (q t w : ℕ) : Bool :=
  if t == 0 then smallOK q else
  let a := t - 1
  let e := (q / 2^t) * 2^a
  decide (3 ≤ q) && (q % 2 != 0) && decide (q < 2^(a+1) * 2^(a+1)) &&
    decide (e < 2^120) && (powMod q 120 w e 1 == q - 1)

theorem primeTest_sound {q t w : ℕ} (h : primeTest q t w = true) : q.Prime := by
  unfold primeTest at h
  split at h
  · exact small_sound q h
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hq, ho⟩, hs⟩, he⟩, hp⟩ := h
    rw [powMod_eq _ _ _ _ _ he, one_mul] at hp
    exact byOrder hq ho hs hp

end RecordGap

open OMA.S_oeis_a211200

namespace RecordGap

/-- Two divisors already give the required lower bound. -/
theorem sig {p k : ℕ} (hp : 1 < p) (hk : 0 < k) (hd : p ∣ k) :
    (p+1)*k ≤ p * ArithmeticFunction.sigma 1 k := by
  obtain ⟨d,rfl⟩ := hd
  have hd : 0 < d := Nat.pos_of_mul_pos_left hk
  have hd' : d < p*d := by nlinarith
  have hsub : ({p*d,d} : Finset ℕ) ⊆ (p*d).divisors := by
    intro x hx
    rw [Nat.mem_divisors]
    refine ⟨?_, hk.ne'⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact dvd_refl _
    · exact dvd_mul_left _ _
  have hsum : p*d+d ≤ ArithmeticFunction.sigma 1 (p*d) := by
    rw [ArithmeticFunction.sigma_apply]
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => m^1) hsub
      (fun _ _ _ => Nat.zero_le _)
    simpa [Finset.sum_pair hd'.ne'] using h
  convert Nat.mul_le_mul_left p hsum using 1
  ring

theorem harmonic_bounds {q b j : ℕ} (hb : 5 ≤ b) (hbq : 2^b ≤ q)
    (hj : 3 * 11^j ≤ 2*b * 4^j) :
    (2 * (b:ℝ) / 3 ≤ H q) ∧ (j:ℝ) ≤ Real.log (H q) := by
  have hH : (2 * (b:ℝ) / 3 ≤ H q) := by
    have hc : (2:ℝ)^b ≤ ((q+1:ℕ) : ℝ) := by exact_mod_cast hbq.trans (Nat.le_succ q)
    calc
      _ ≤ (b:ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left (show 2/3 ≤ Real.log 2 by
          linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) b)
        linarith
      _ = Real.log ((2:ℝ)^b) := (Real.log_pow _ _).symm
      _ ≤ Real.log ((q+1:ℕ) : ℝ) := Real.log_le_log (by positivity) hc
      _ ≤ H q := by
        simpa only [H, harmonic_eq_sum_Icc, one_div, Rat.cast_sum, Rat.cast_inv,
          Rat.cast_natCast] using log_add_one_le_harmonic q
  refine ⟨hH, ?_⟩
  have hb' : (5:ℝ) ≤ b := by exact_mod_cast hb
  apply (Real.le_log_iff_exp_le (by linarith : 0 < H q)).mpr
  calc
    _ = Real.exp 1 ^ j := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ ((11:ℝ)/4)^j := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ 2*(b:ℝ)/3 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [mul_comm _ (3:ℝ)]
      exact_mod_cast hj
    _ ≤ H q := hH

def Good (p k : ℕ) : Prop :=
  ∃ q b j : ℕ, q.Prime ∧ q < k ∧ p ≤ q ∧ 5 ≤ b ∧ 2^b ≤ q ∧
    0 < j ∧ 3 * 11^j ≤ 2*b * 4^j ∧ 3*p*(k-q) ≤ 2*b*j*(q-p)

theorem noRecord {p k : ℕ} (hp : 1 < p) (hd : p ∣ k) (hg : Good p k) :
    ¬ IsRecordIndex k := by
  obtain ⟨q,b,j,hq,hk,hpq,hb,hbq,hj,hbj,hgap⟩ := hg
  obtain ⟨hH,hlog⟩ := harmonic_bounds hb hbq hbj
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hc : (5:ℝ) ≤ b := by exact_mod_cast hb
  have hj0 : 0 < (j:ℝ) := by exact_mod_cast hj
  have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq
  have hS : ((p:ℝ)+1)*k ≤ p * (ArithmeticFunction.sigma 1 k : ℝ) := by
    exact_mod_cast sig hp (by omega) hd
  have hg' : 3*(p:ℝ)*((k-q:ℕ):ℝ) ≤ 2*(b:ℝ)*j*((q-p:ℕ):ℝ) := by
    exact_mod_cast hgap
  let C := 1 + ((q:ℝ)-p)/(p*((q:ℝ)+1))
  intro hr
  apply (hr.2 q (by omega) hk).not_ge
  refine f_le_of_witness hq.two_le hk.le (by linarith) hH hj0 hlog
    (C := C) ?_ ?_ ?_
  · exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
  · dsimp [C]
    rw [add_le_add_iff_left]
    push_cast
    rw [Nat.cast_sub hpq] at hg'
    field_simp
    nlinarith only [hg']
  · rw [sigma_one_prime hq, Nat.cast_add, Nat.cast_one]
    dsimp [C]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α := ℝ) q)]

end RecordGap

namespace RecordGap

/-- Each row covers all k from the previous endpoint, exclusive, to hi.
The prime q is no larger than the previous endpoint. -/
structure Row where
  q : ℕ
  t : ℕ
  w : ℕ
  b : ℕ
  j : ℕ
  limit : ℕ
  hi : ℕ

def covers : ℕ → List Row → Bool
  | lo, [] => decide (2^115 ≤ lo)
  | lo, ⟨q,t,w,b,j,m,hi⟩ :: rest =>
    primeTest q t w && decide (q ≤ lo) && decide (m ≤ q) &&
    decide (5 ≤ b) && decide (2^b ≤ q) && decide (0 < j) &&
    decide (3 * 11^j ≤ 2*b * 4^j) && decide (300 ≤ m ∨ hi < (m+1)*(m+1)) &&
    decide (3*m*(hi-q) ≤ 2*b*j*(q-m)) && covers hi rest

theorem finite {p k : ℕ} (hp : p ≤ 300) (hs : p^2 ≤ k) (hk : k ≤ 2^115)
    {lo : ℕ} {rows : List Row} (hl : lo < k) (hc : covers lo rows = true) : Good p k := by
  induction rows generalizing lo with
  | nil =>
    simp only [covers, decide_eq_true_eq] at hc
    omega
  | cons r rs ih =>
    obtain ⟨q,t,w,b,j,m,hi⟩ := r
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ht,hq⟩,hm⟩,hb⟩,hbq⟩,hj⟩,hbj⟩,hu⟩,hg⟩,hr⟩ := hc
    by_cases h : k ≤ hi
    · have hpm : p ≤ m := by
        rcases hu with hu | hu
        · omega
        · by_contra! hgt
          rw [sq] at hs
          have := Nat.mul_le_mul (show m+1 ≤ p from hgt) (show m+1 ≤ p from hgt)
          omega
      refine ⟨q,b,j,primeTest_sound ht,by omega,hpm.trans hm,hb,hbq,hj,hbj,?_⟩
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hpm) (Nat.sub_le_sub_right h q)).trans
        (hg.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hpm q)))
    · exact ih (by omega) hr

/-- Past the cover the factor of two in Bertrand's theorem is sufficient. -/
theorem beyond {p k : ℕ} (hp : p ≤ 300) (hk : 2^115 < k) : Good p k := by
  obtain ⟨q,hq,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul ((k-1)/2) (by omega)
  have he : 2^114 ≤ q := by omega
  refine ⟨q,114,4,hq,by omega,by omega,by decide,he,by decide,by decide,?_⟩
  have h : 3*p*(k-q) ≤ 3*300*q :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 3 hp) (by omega)
  omega

end RecordGap

namespace RecordGap

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
def certificate : List Row := [
  ⟨53, 0, 0, 5, 1, 8, 71⟩,
  ⟨71, 0, 0, 6, 1, 9, 98⟩,
  ⟨97, 0, 0, 6, 1, 11, 128⟩,
  ⟨127, 0, 0, 6, 1, 12, 165⟩,
  ⟨163, 0, 0, 7, 1, 14, 212⟩,
  ⟨211, 0, 0, 7, 1, 16, 267⟩,
  ⟨263, 0, 0, 8, 1, 18, 335⟩,
  ⟨331, 0, 0, 8, 1, 20, 413⟩,
  ⟨409, 0, 0, 8, 1, 22, 502⟩,
  ⟨499, 0, 0, 8, 1, 24, 604⟩,
  ⟨601, 0, 0, 9, 1, 26, 728⟩,
  ⟨727, 0, 0, 9, 1, 29, 871⟩,
  ⟨863, 0, 0, 9, 1, 31, 1023⟩,
  ⟨1021, 0, 0, 9, 1, 34, 1195⟩,
  ⟨1193, 0, 0, 10, 1, 37, 1401⟩,
  ⟨1399, 0, 0, 10, 1, 40, 1625⟩,
  ⟨1621, 0, 0, 10, 1, 43, 1865⟩,
  ⟨1861, 0, 0, 10, 1, 46, 2124⟩,
  ⟨2113, 0, 0, 11, 1, 49, 2421⟩,
  ⟨2417, 0, 0, 11, 1, 52, 2750⟩,
  ⟨2749, 0, 0, 11, 1, 55, 3108⟩,
  ⟨3089, 0, 0, 11, 1, 58, 3472⟩,
  ⟨3469, 0, 0, 11, 1, 62, 3871⟩,
  ⟨3863, 0, 0, 11, 1, 65, 4291⟩,
  ⟨4289, 0, 0, 12, 2, 72, 5226⟩,
  ⟨5209, 0, 0, 12, 2, 79, 6247⟩,
  ⟨6247, 0, 0, 12, 2, 85, 7395⟩,
  ⟨7393, 0, 0, 12, 2, 92, 8648⟩,
  ⟨8647, 0, 0, 13, 2, 100, 10128⟩,
  ⟨10111, 0, 0, 13, 2, 108, 11716⟩,
  ⟨11701, 0, 0, 13, 2, 115, 13447⟩,
  ⟨13441, 0, 0, 13, 2, 123, 15317⟩,
  ⟨15313, 0, 0, 13, 2, 131, 17321⟩,
  ⟨17321, 0, 0, 14, 2, 140, 19611⟩,
  ⟨19609, 0, 0, 14, 2, 148, 22063⟩,
  ⟨22063, 0, 0, 14, 2, 157, 24667⟩,
  ⟨24659, 0, 0, 14, 2, 165, 27430⟩,
  ⟨27427, 0, 0, 14, 2, 174, 30350⟩,
  ⟨30347, 0, 0, 14, 2, 182, 33440⟩,
  ⟨33427, 0, 0, 15, 2, 192, 36888⟩,
  ⟨36887, 0, 0, 15, 2, 201, 40537⟩,
  ⟨40531, 0, 0, 15, 2, 210, 44371⟩,
  ⟨44371, 0, 0, 15, 2, 219, 48399⟩,
  ⟨48397, 0, 0, 15, 2, 229, 52603⟩,
  ⟨52583, 0, 0, 15, 2, 238, 56981⟩,
  ⟨56963, 0, 0, 15, 2, 248, 61536⟩,
  ⟨61519, 0, 0, 15, 2, 257, 66286⟩,
  ⟨66271, 0, 0, 16, 2, 267, 71544⟩,
  ⟨71537, 0, 0, 16, 2, 277, 77025⟩,
  ⟨77023, 0, 0, 16, 2, 287, 82726⟩,
  ⟨82723, 0, 0, 16, 2, 297, 88643⟩,
  ⟨88643, 0, 0, 16, 2, 300, 94925⟩,
  ⟨94907, 0, 0, 16, 2, 300, 101634⟩,
  ⟨101627, 0, 0, 16, 2, 300, 108832⟩,
  ⟨108827, 0, 0, 16, 2, 300, 116544⟩,
  ⟨116539, 0, 0, 16, 2, 300, 124804⟩,
  ⟨124799, 0, 0, 16, 2, 300, 133652⟩,
  ⟨133649, 0, 0, 17, 2, 300, 143724⟩,
  ⟨143719, 0, 0, 17, 2, 300, 154555⟩,
  ⟨154543, 0, 0, 17, 2, 300, 166196⟩,
  ⟨166189, 0, 0, 17, 2, 300, 178722⟩,
  ⟨178697, 0, 0, 17, 2, 300, 192175⟩,
  ⟨192173, 0, 0, 17, 2, 300, 206670⟩,
  ⟨206651, 0, 0, 17, 2, 300, 222241⟩,
  ⟨222199, 0, 0, 17, 2, 300, 238964⟩,
  ⟨238949, 0, 0, 17, 2, 300, 256980⟩,
  ⟨256967, 0, 0, 17, 2, 300, 276359⟩,
  ⟨276359, 0, 0, 18, 2, 300, 298443⟩,
  ⟨298427, 0, 0, 18, 2, 300, 322277⟩,
  ⟨322271, 0, 0, 18, 2, 300, 348028⟩,
  ⟨348017, 0, 0, 18, 2, 300, 375834⟩,
  ⟨375833, 0, 0, 18, 2, 300, 405875⟩,
  ⟨405871, 0, 0, 18, 2, 300, 438316⟩,
  ⟨438313, 0, 0, 18, 2, 300, 473354⟩,
  ⟨473353, 0, 0, 18, 2, 300, 511197⟩,
  ⟨511193, 0, 0, 18, 2, 300, 552064⟩,
  ⟨552059, 0, 0, 19, 2, 300, 598651⟩,
  ⟨598651, 0, 0, 19, 2, 300, 649178⟩,
  ⟨649157, 0, 0, 19, 2, 300, 703949⟩,
  ⟨703949, 0, 0, 19, 2, 300, 763368⟩,
  ⟨763349, 0, 0, 19, 2, 300, 827784⟩,
  ⟨827779, 0, 0, 19, 2, 300, 897655⟩,
  ⟨897649, 0, 0, 19, 2, 300, 973425⟩,
  ⟨973421, 0, 0, 19, 2, 300, 1055595⟩,
  ⟨1054721, 11, 3, 20, 2, 300, 1148447⟩,
  ⟨1146881, 11, 3, 20, 2, 300, 1248799⟩,
  ⟨1239041, 11, 3, 20, 2, 300, 1349151⟩,
  ⟨1345537, 11, 5, 20, 2, 300, 1465113⟩,
  ⟨1454081, 11, 3, 20, 2, 300, 1583305⟩,
  ⟨1579009, 11, 7, 20, 2, 300, 1719338⟩,
  ⟨1714177, 11, 5, 20, 2, 300, 1866521⟩,
  ⟨1865729, 11, 3, 20, 2, 300, 2031544⟩,
  ⟨2021377, 11, 5, 20, 2, 300, 2201028⟩,
  ⟨2148353, 11, 3, 21, 2, 300, 2348837⟩,
  ⟨2314241, 11, 3, 21, 2, 300, 2530208⟩,
  ⟨2516993, 11, 3, 21, 2, 300, 2751884⟩,
  ⟨2721793, 11, 5, 21, 2, 300, 2975799⟩,
  ⟨2942977, 11, 5, 21, 2, 300, 3217626⟩,
  ⟨3198977, 11, 3, 21, 2, 300, 3497520⟩,
  ⟨3489793, 11, 5, 21, 2, 300, 3815479⟩,
  ⟨3782657, 11, 3, 21, 2, 300, 4135676⟩,
  ⟨4120577, 11, 3, 21, 2, 300, 4505136⟩,
  ⟨4476929, 12, 3, 22, 2, 300, 4914643⟩,
  ⟨4907009, 12, 3, 22, 2, 300, 5386776⟩,
  ⟨5369857, 12, 5, 22, 2, 300, 5894880⟩,
  ⟨5865473, 12, 3, 22, 2, 300, 6438956⟩,
  ⟨6402049, 12, 7, 22, 2, 300, 7027997⟩,
  ⟨6955009, 12, 7, 22, 2, 300, 7635024⟩,
  ⟨7630849, 12, 11, 22, 2, 300, 8376947⟩,
  ⟨8318977, 12, 5, 22, 2, 300, 9132358⟩,
  ⟨9117697, 12, 5, 23, 2, 300, 10049697⟩,
  ⟨10039297, 12, 5, 23, 2, 300, 11065505⟩,
  ⟨11059201, 12, 7, 23, 2, 300, 12189666⟩,
  ⟨12177409, 12, 7, 23, 2, 300, 13422180⟩,
  ⟨13381633, 12, 5, 23, 2, 300, 14749502⟩,
  ⟨14684161, 12, 11, 23, 2, 300, 16185177⟩,
  ⟨16125953, 12, 3, 23, 2, 300, 17774353⟩,
  ⟨17735681, 13, 3, 24, 2, 300, 19627454⟩,
  ⟨19603457, 13, 3, 24, 2, 300, 21694460⟩,
  ⟨21676033, 13, 5, 24, 2, 300, 23988111⟩,
  ⟨23961601, 13, 7, 24, 2, 300, 26517473⟩,
  ⟨26484737, 13, 3, 24, 2, 300, 29309743⟩,
  ⟨29294593, 13, 5, 24, 2, 300, 32419317⟩,
  ⟨32284673, 13, 3, 24, 2, 300, 35728339⟩,
  ⟨35708929, 13, 29, 25, 2, 300, 39676554⟩,
  ⟨39616513, 13, 5, 25, 2, 300, 44018314⟩,
  ⟨43868161, 13, 11, 25, 2, 300, 48742367⟩,
  ⟨48701441, 13, 3, 25, 2, 300, 54112678⟩,
  ⟨54067201, 13, 7, 25, 2, 300, 60074634⟩,
  ⟨60014593, 13, 5, 25, 2, 300, 66682847⟩,
  ⟨66551809, 13, 17, 25, 2, 300, 73946421⟩,
  ⟨73695233, 14, 3, 26, 2, 300, 82211091⟩,
  ⟨82149377, 14, 3, 26, 2, 300, 91642159⟩,
  ⟨91176961, 14, 11, 26, 2, 300, 101712930⟩,
  ⟨101711873, 14, 3, 26, 2, 300, 113465210⟩,
  ⟨113246209, 14, 7, 26, 2, 300, 126332402⟩,
  ⟨126320641, 14, 7, 26, 2, 300, 140917658⟩,
  ⟨140820481, 14, 11, 27, 2, 300, 157718902⟩,
  ⟨157646849, 14, 3, 27, 2, 300, 176564434⟩,
  ⟨176455681, 14, 7, 27, 2, 300, 197630326⟩,
  ⟨197591041, 14, 11, 27, 2, 300, 221301929⟩,
  ⟨221249537, 14, 3, 27, 2, 300, 247799445⟩,
  ⟨247791617, 14, 3, 27, 2, 300, 277526575⟩,
  ⟨277086209, 15, 3, 28, 2, 300, 311568011⟩,
  ⟨311427073, 15, 5, 28, 2, 300, 350182404⟩,
  ⟨349962241, 15, 7, 28, 2, 300, 393513060⟩,
  ⟨393510913, 15, 5, 28, 2, 300, 442481122⟩,
  ⟨442073089, 15, 7, 28, 2, 300, 497086591⟩,
  ⟨495910913, 15, 3, 28, 2, 300, 557624233⟩,
  ⟨557187073, 15, 5, 29, 2, 300, 629002257⟩,
  ⟨628948993, 15, 5, 29, 2, 300, 710013491⟩,
  ⟨709328897, 15, 3, 29, 2, 300, 800753471⟩,
  ⟨800194561, 15, 7, 29, 2, 300, 903330710⟩,
  ⟨903282689, 15, 3, 29, 2, 300, 1019705752⟩,
  ⟨1019609089, 15, 13, 29, 2, 300, 1151025332⟩,
  ⟨1150550017, 16, 5, 30, 2, 300, 1303956645⟩,
  ⟨1303904257, 16, 5, 30, 2, 300, 1477758117⟩,
  ⟨1476329473, 16, 5, 30, 2, 300, 1673173362⟩,
  ⟨1672544257, 16, 5, 30, 2, 300, 1895550117⟩,
  ⟨1895104513, 16, 5, 30, 2, 300, 2147785074⟩,
  ⟨2147352577, 16, 5, 30, 2, 300, 2433666213⟩,
  ⟨2431451137, 16, 5, 31, 2, 300, 2766451030⟩,
  ⟨2766143489, 16, 3, 31, 2, 300, 3147256550⟩,
  ⟨3146907649, 16, 11, 31, 2, 300, 3580481550⟩,
  ⟨3580428289, 16, 19, 31, 2, 300, 4073731700⟩,
  ⟨4073717761, 16, 19, 31, 2, 300, 4634985500⟩,
  ⟨4634443777, 17, 5, 32, 3, 300, 5623125052⟩,
  ⟨5621809153, 17, 5, 32, 3, 300, 6821128374⟩,
  ⟨6820331521, 17, 7, 32, 3, 300, 8275335514⟩,
  ⟨8273133569, 17, 3, 32, 3, 300, 10038068666⟩,
  ⟨10033954817, 17, 3, 33, 3, 300, 12241424810⟩,
  ⟨12238716929, 17, 3, 33, 3, 300, 14931234587⟩,
  ⟨14930804737, 17, 5, 33, 3, 300, 18215581713⟩,
  ⟨18213765121, 18, 7, 34, 3, 300, 22342218480⟩,
  ⟨22342008833, 18, 3, 34, 3, 300, 27406197433⟩,
  ⟨27405844481, 18, 3, 34, 3, 300, 33617835828⟩,
  ⟨33613938689, 18, 3, 34, 3, 300, 41233098057⟩,
  ⟨41229746177, 18, 3, 35, 3, 300, 50850020214⟩,
  ⟨50843877377, 18, 3, 35, 3, 300, 62707448694⟩,
  ⟨62706941953, 18, 5, 35, 3, 300, 77338561672⟩,
  ⟨77337722881, 19, 7, 36, 3, 300, 95898776300⟩,
  ⟨95898566657, 19, 3, 36, 3, 300, 118914222582⟩,
  ⟨118895935489, 19, 13, 36, 3, 300, 147430959934⟩,
  ⟨147430309889, 19, 3, 37, 3, 300, 183796452920⟩,
  ⟨183787585537, 19, 5, 37, 3, 300, 229121856562⟩,
  ⟨229102845953, 19, 3, 37, 3, 300, 285614881214⟩,
  ⟨285614276609, 20, 3, 38, 3, 300, 357969893273⟩,
  ⟨357969166337, 20, 3, 38, 3, 300, 448654688399⟩,
  ⟨448651067393, 20, 3, 38, 3, 300, 562309337723⟩,
  ⟨562293637121, 20, 3, 39, 3, 300, 708489982694⟩,
  ⟨708478763009, 20, 3, 39, 3, 300, 892683241313⟩,
  ⟨892616048641, 20, 13, 39, 3, 300, 1124696221209⟩,
  ⟨1124658577409, 21, 3, 40, 3, 300, 1424567531304⟩,
  ⟨1424542924801, 21, 7, 40, 3, 300, 1804421038001⟩,
  ⟨1804408455169, 21, 7, 40, 3, 300, 2285584043134⟩,
  ⟨2285576912897, 21, 3, 41, 3, 300, 2910301269006⟩,
  ⟨2910249287681, 21, 3, 41, 3, 300, 3705717426231⟩,
  ⟨3705652903937, 21, 3, 41, 3, 300, 4718531364264⟩,
  ⟨4718520696833, 22, 3, 42, 3, 300, 6039706491862⟩,
  ⟨6039621599233, 22, 5, 42, 3, 300, 7730715646934⟩,
  ⟨7730689474561, 22, 19, 42, 3, 300, 9895282527354⟩,
  ⟨9895252328449, 22, 7, 43, 3, 300, 12731891329185⟩,
  ⟨12731872706561, 22, 3, 43, 3, 300, 16381676215689⟩,
  ⟨16381609246721, 22, 3, 43, 3, 300, 21077670564028⟩,
  ⟨21077434564609, 23, 7, 44, 3, 300, 27260148703472⟩,
  ⟨27260048375809, 23, 11, 44, 3, 300, 35256329232624⟩,
  ⟨35256178573313, 23, 3, 45, 3, 300, 45833032145216⟩,
  ⟨45832954970113, 23, 5, 45, 3, 300, 59582841461056⟩,
  ⟨59582730731521, 23, 11, 45, 3, 300, 77457549950887⟩,
  ⟨77457386373121, 24, 7, 46, 3, 300, 101210984860786⟩,
  ⟨101210870775809, 24, 3, 46, 3, 300, 132248871146965⟩,
  ⟨132248619712513, 24, 5, 46, 3, 300, 172804863090924⟩,
  ⟨172804569825281, 24, 3, 47, 3, 300, 226950001703775⟩,
  ⟨226949930680321, 24, 11, 47, 3, 300, 298060908960060⟩,
  ⟨298059791597569, 25, 19, 48, 3, 300, 393438924908695⟩,
  ⟨393437962567681, 25, 7, 48, 3, 300, 519338110589242⟩,
  ⟨519337714647041, 25, 3, 48, 3, 300, 685525783333998⟩,
  ⟨685525702803457, 25, 5, 49, 3, 300, 909464099052488⟩,
  ⟨909463485677569, 25, 23, 49, 3, 300, 1206554890998810⟩,
  ⟨1206553487081473, 26, 5, 50, 3, 300, 1608737982775197⟩,
  ⟨1608736976142337, 26, 5, 50, 3, 300, 2144982634856349⟩,
  ⟨2144978406998017, 26, 5, 50, 3, 300, 2859971209330589⟩,
  ⟨2859969061847041, 26, 19, 51, 3, 300, 3832358542874932⟩,
  ⟨3832357844942849, 26, 3, 51, 3, 300, 5135359512223315⟩,
  ⟨5135358043881473, 27, 3, 52, 3, 300, 6915615499093612⟩,
  ⟨6915613398138881, 27, 3, 52, 3, 300, 9313026042826922⟩,
  ⟨9313025756495873, 27, 3, 53, 3, 300, 12603628190457642⟩,
  ⟨12603627164139521, 27, 3, 53, 3, 300, 17056908762135379⟩,
  ⟨17056907491540993, 27, 5, 53, 3, 300, 23083681471885371⟩,
  ⟨23083680226344961, 28, 7, 54, 3, 300, 31393805107829038⟩,
  ⟨31393804946767873, 28, 5, 54, 3, 300, 42695574727604199⟩,
  ⟨42695574641704961, 28, 3, 55, 3, 300, 58350618676996670⟩,
  ⟨58350617692733441, 28, 3, 55, 3, 300, 79745844180068926⟩,
  ⟨79745843195805697, 29, 5, 56, 3, 300, 109517624655573045⟩,
  ⟨109517622873161729, 29, 3, 56, 3, 300, 150404202079141995⟩,
  ⟨150404200239464449, 29, 7, 57, 3, 300, 207557796330460825⟩,
  ⟨207557778334547969, 29, 3, 57, 3, 300, 286429734101676083⟩,
  ⟨286429728829603841, 29, 3, 57, 3, 300, 395273025784853186⟩,
  ⟨395273022509940737, 30, 3, 58, 3, 300, 548111924547117705⟩,
  ⟨548111923745390593, 30, 5, 58, 3, 300, 760048534260274839⟩,
  ⟨760048440028692481, 30, 11, 59, 3, 300, 1059000826439978072⟩,
  ⟨1059000825151488001, 30, 7, 59, 3, 300, 1475541149711073163⟩,
  ⟨1475541112666980353, 31, 3, 60, 3, 300, 2065757557733772374⟩,
  ⟨2065757468398452737, 31, 3, 60, 3, 300, 2892060455757833711⟩,
  ⟨2892060423975075841, 31, 7, 61, 3, 300, 4068164996391606561⟩,
  ⟨4068164965897338881, 31, 3, 61, 3, 300, 5722552052028923237⟩,
  ⟨5722551954891079681, 32, 11, 62, 3, 300, 8087873429579392491⟩,
  ⟨8087873406386569217, 32, 3, 62, 3, 300, 11430861081026351036⟩,
  ⟨11430861046609346561, 32, 3, 63, 3, 300, 16231822686185271990⟩,
  ⟨16231822657408991233, 32, 5, 63, 3, 300, 23049188173520767424⟩,
  ⟨23049188129969799169, 33, 13, 64, 3, 300, 32883508398756913353⟩,
  ⟨32883508054815932417, 33, 3, 64, 3, 300, 46913804824870730120⟩,
  ⟨46913804362617716737, 33, 5, 65, 3, 300, 67243119586418727193⟩,
  ⟨67243119377683316737, 33, 5, 65, 3, 300, 96381804441346087193⟩,
  ⟨96381804370049630209, 34, 11, 66, 3, 300, 138789798292871467368⟩,
  ⟨138789798253701365761, 34, 17, 66, 3, 300, 199857309485329966563⟩,
  ⟨199857309320403222529, 34, 7, 67, 3, 300, 289126907483516661791⟩,
  ⟨289126907058143100929, 34, 3, 67, 3, 300, 418270258877447019209⟩,
  ⟨418270258792807530497, 35, 3, 68, 3, 300, 607886109445546944186⟩,
  ⟨607886108198059376641, 35, 11, 69, 3, 300, 887513717969166689757⟩,
  ⟨887513715399058259969, 35, 3, 69, 3, 300, 1295770024482625059416⟩,
  ⟨1295770019003621179393, 36, 5, 70, 3, 300, 1900462694538644396303⟩,
  ⟨1900462693947656896513, 36, 5, 70, 3, 300, 2787345284456563448079⟩,
  ⟨2787345282972222750721, 36, 7, 71, 3, 300, 4106688716912408185920⟩,
  ⟨4106688716788713127937, 36, 3, 71, 3, 300, 6050521376068704008351⟩,
  ⟨6050521374696146993153, 37, 3, 72, 3, 300, 8954771634550297549722⟩,
  ⟨8954771627035135574017, 37, 5, 72, 3, 300, 13253062008012000649401⟩,
  ⟨13253062005615065300993, 37, 3, 73, 3, 300, 19702885515014397080663⟩,
  ⟨19702885497648527179777, 38, 5, 74, 3, 300, 29422975676488467254985⟩,
  ⟨29422975673838644232193, 38, 5, 74, 3, 300, 43938310339599042053260⟩,
  ⟨43938310330835934380033, 38, 3, 75, 3, 300, 65907465496253901569899⟩,
  ⟨65907465490893782384641, 38, 7, 75, 3, 300, 98861198236340673576811⟩,
  ⟨98861198228781531136001, 39, 3, 76, 3, 300, 148950871998030840244756⟩,
  ⟨148950871942322251104257, 39, 3, 76, 3, 300, 224419313726432191663595⟩,
  ⟨224419313714110331355137, 39, 3, 77, 3, 300, 339621228087353634783953⟩,
  ⟨339621228081786440908801, 40, 13, 78, 3, 300, 516224266684315390181221⟩,
  ⟨516224266651330041348097, 40, 5, 78, 3, 300, 784660885310021662848951⟩,
  ⟨784660885284820856340481, 40, 7, 79, 3, 300, 1197915618201493174012976⟩,
  ⟨1197915618184670646108161, 40, 3, 79, 3, 300, 1828817843761930519724967⟩,
  ⟨1828817843659382735241217, 41, 5, 80, 3, 300, 2804187360277720194036372⟩,
  ⟨2804187360140061338238977, 41, 3, 81, 3, 300, 4318448534615694460887862⟩,
  ⟨4318448534569470992056321, 41, 11, 81, 3, 300, 6650410743236985327766572⟩,
  ⟨6650410743162438439403521, 42, 11, 82, 3, 300, 10285968616091238119610615⟩,
  ⟨10285968616071886714961921, 42, 3, 83, 3, 300, 15977537916964997363907351⟩,
  ⟨15977537916503495683342337, 42, 3, 83, 3, 300, 24818442230302096628124930⟩,
  ⟨24818442230050029922418689, 43, 13, 84, 3, 300, 38716769878878046678972986⟩,
  ⟨38716769878665533071556609, 43, 3, 85, 3, 300, 60656272809909335145438517⟩,
  ⟨60656272809766545235378177, 43, 5, 85, 3, 300, 95028160735300920868758973⟩,
  ⟨95028160735179534785052673, 44, 5, 86, 4, 300, 167671910274961223598514931⟩,
  ⟨167671910274724784618078209, 44, 11, 87, 4, 300, 297338187553845284722725125⟩,
  ⟨297338187552847455930286081, 44, 11, 87, 4, 300, 527279719260382821849707084⟩,
  ⟨527279719259235811319611393, 45, 5, 88, 4, 300, 939729632990904712618507181⟩,
  ⟨939729632989050730771906561, 45, 7, 89, 4, 300, 1683160187087055308893681291⟩,
  ⟨1683160187083018488602689537, 46, 5, 90, 4, 300, 3029688336749433279484840926⟩,
  ⟨3029688336747026668433965057, 46, 5, 91, 4, 300, 5480369569137954906900549882⟩,
  ⟨5480369569136851524991844353, 47, 5, 92, 4, 300, 9962094016786543438762952378⟩,
  ⟨9962094016786352035778789377, 47, 5, 93, 4, 300, 18197425070663069718689255013⟩,
  ⟨18197425070661983225279152129, 47, 13, 93, 4, 300, 33240629795742556024843250974⟩,
  ⟨33240629795740281707031429121, 48, 11, 94, 4, 300, 61015022691736605977795467424⟩,
  ⟨61015022691735029717925888001, 48, 11, 95, 4, 300, 112538819631422388146396637615⟩,
  ⟨112538819631421074596505321473, 49, 3, 96, 4, 300, 208571945716900391585523195540⟩,
  ⟨208571945716876304833516142593, 49, 5, 97, 4, 300, 388407312246094096556636727503⟩,
  ⟨388407312246093023198725537793, 50, 3, 98, 4, 300, 726753237580467390074059783786⟩,
  ⟨726753237580457041802916003841, 50, 7, 99, 4, 300, 1366296086651259238589482086957⟩,
  ⟨1366296086651251582470115557377, 51, 3, 100, 4, 300, 2580781497007919655776884941445⟩,
  ⟨2580781497007890882779265630209, 51, 3, 101, 4, 300, 4897749774321641808652206329060⟩,
  ⟨4897749774321618369918145658881, 51, 13, 101, 4, 300, 9294840682823693528689103094584⟩,
  ⟨9294840682823453636948951826433, 52, 5, 102, 4, 300, 17722162901916718267782668148793⟩,
  ⟨17722162901916704396695815847937, 52, 3, 103, 4, 300, 33947787603227109311003985023995⟩,
  ⟨33947787603227005808276548878337, 53, 5, 104, 4, 300, 65330631254210193399927758507811⟩,
  ⟨65330631254210116778686098178049, 53, 3, 105, 4, 300, 126305887091472892438793123143948⟩,
  ⟨126305887091472702687128823267329, 54, 3, 106, 4, 300, 245314100706549204774556870078929⟩,
  ⟨245314100706549160419104540065793, 54, 3, 107, 4, 300, 478635067600778139662163969283639⟩,
  ⟨478635067600777766804146819694593, 55, 5, 108, 4, 300, 938124732497524422936127766601114⟩,
  ⟨938124732497520631265529490833409, 55, 7, 109, 4, 300, 1847063362206229509558353619729487⟩,
  ⟨1847063362206224844549715604275201, 56, 13, 110, 4, 300, 3653080871918978025887215306232881⟩,
  ⟨3653080871918977785695235179806721, 56, 3, 111, 4, 300, 7257453998879035867581200557215723⟩,
  ⟨7257453998879033268703975589281793, 57, 3, 112, 4, 300, 14482652646651937500658155731499812⟩,
  ⟨14482652646651932751902580645298177, 57, 5, 113, 4, 300, 29029672638400096316035839426797377⟩,
  ⟨29029672638400062475868143374827521, 58, 13, 114, 4, 300, 41538374868278621028243970633760768⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verified : covers 54 certificate = true := by decide +kernel

/-- This also excludes composite indices other than prime powers. -/
theorem smallDivisor {p k : ℕ} (hp : 1 < p) (hu : p ≤ 300) (hd : p ∣ k)
    (hs : p^2 ≤ k) (hk : 55 ≤ k) : ¬ OMA.S_oeis_a211200.IsRecordIndex k := by
  apply noRecord hp hd
  rcases le_or_gt k (2^115) with h | h
  · exact finite hu hs h hk verified
  · exact beyond hu h

end RecordGap

theorem OMA.solution : OMA.R_oeis_a211200_R1_H1_R1.H1 := by
  intro p a hu hp _ ha hk
  exact RecordGap.smallDivisor hp.one_lt hu (dvd_pow_self p (by omega : a ≠ 0))
    (Nat.pow_le_pow_right hp.pos ha) hk
