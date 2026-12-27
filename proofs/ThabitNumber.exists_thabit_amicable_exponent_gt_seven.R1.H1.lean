import OMAReductions.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1

/-!
# Proof of ThabitNumber.exists_thabit_amicable_exponent_gt_seven.R1.H1

Proves Riesel's unconditional Lucas–Lehmer–Riesel primality criterion for `N = k * 2 ^ m - 1`
with `1 ≤ k`, `2 ≤ m`, and `k + 2 ≤ 2 ^ m`.

If `N` were composite, its least prime factor `p = N.minFac` is an odd prime with `p ^ 2 ≤ N`.
Adjoining a root `α` of an irreducible factor of `X ^ 2 - s₀ * X + 1` over `ZMod p` produces
a field `K` of characteristic `p` in which `α + α⁻¹ = s₀`. By induction on `j`,
`α ^ (2 ^ j) + (α⁻¹) ^ (2 ^ j)` equals the `j`-th iterate of `x ↦ x ^ 2 - 2` cast to `K`.
Vanishing at `j = m - 2` forces `α ^ (2 ^ (m - 1)) = -1 ≠ 1` and `α ^ (2 ^ m) = 1`, hence
`orderOf α = 2 ^ m`. The Frobenius endomorphism `x ↦ x ^ p` fixes `s₀`, so `α ^ p` is a root
of the same quadratic `(X - α)(X - α⁻¹) = 0`, giving `α ^ (p - 1) = 1` or `α ^ (p + 1) = 1`.
Either case implies `2 ^ m - 1 ≤ p`, contradicting `p ^ 2 ≤ k * 2 ^ m - 1` since `k + 2 ≤ 2 ^ m`.
-/

theorem OMA.solution : OMA.R_ThabitNumber_exists_thabit_amicable_exponent_gt_seven_R1.H1 := by
  intro k m s₀ hk hm hkm hdvd
  set N : ℕ := k * 2 ^ m - 1 with hN_def
  have h2m_ge4 : 4 ≤ 2 ^ m :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hm)
  have hk2m : 4 ≤ k * 2 ^ m :=
    le_trans h2m_ge4 (Nat.le_mul_of_pos_left (2 ^ m) (by omega))
  have hN_pos : 0 < N := by omega
  have hN_ge3 : 3 ≤ N := by omega
  have h2_dvd_pow : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  have h2_dvd_km : 2 ∣ k * 2 ^ m := dvd_mul_of_dvd_right h2_dvd_pow k
  have hN_not_even : ¬ 2 ∣ N := by
    obtain ⟨t, ht⟩ := h2_dvd_km
    rintro ⟨u, hu⟩
    omega
  by_contra hN_not_prime
  let p : ℕ := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ N := Nat.minFac_dvd N
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self hN_pos hN_not_prime
  have hp_ne2 : p ≠ 2 := fun h => hN_not_even (h ▸ hp_dvd)
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  haveI : Fact p.Prime := ⟨hp⟩
  let f : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C (s₀ : ZMod p) * Polynomial.X + 1
  have hf_c2 : f.coeff 2 ≠ 0 := by
    simp only [f, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  have hf_pos : 0 < f.natDegree :=
    lt_of_lt_of_le (by decide : 0 < 2) (Polynomial.le_natDegree_of_ne_zero hf_c2)
  obtain ⟨g, hg_irr, hg_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hf_pos
  haveI : Fact (Irreducible g) := ⟨hg_irr⟩
  let K := AdjoinRoot g
  haveI : CharP K p := charP_of_injective_ringHom (AdjoinRoot.of g).injective p
  let α : K := AdjoinRoot.root g
  obtain ⟨q, hfg⟩ := hg_dvd
  have hroot_f : Polynomial.eval₂ (AdjoinRoot.of g) α f = 0 := by
    rw [hfg, Polynomial.eval₂_mul, AdjoinRoot.eval₂_root, zero_mul]
  have hα_eq : α ^ 2 - (s₀ : K) * α + 1 = 0 := by
    have h1 := hroot_f
    simp only [f, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h1
    simpa only [map_intCast] using h1
  have hα_ne0 : α ≠ 0 := by
    intro h0
    rw [h0] at hα_eq
    simp at hα_eq
  have hα_sum : α + α⁻¹ = (s₀ : K) := by
    have h1 : (α + α⁻¹ - (s₀ : K)) * α = 0 := by
      rw [sub_mul, add_mul, inv_mul_cancel₀ hα_ne0]
      linear_combination hα_eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hα_ne0)
  have hseq : ∀ j : ℕ,
      α ^ (2 ^ j) + (α⁻¹) ^ (2 ^ j) =
        ((Nat.iterate (fun x : ℤ => x ^ 2 - 2) j s₀ : ℤ) : K) := by
    intro j
    induction j with
    | zero =>
      simpa [Nat.iterate] using hα_sum
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      push_cast
      rw [← ih]
      have hmul : α ^ (2 ^ j) * (α⁻¹) ^ (2 ^ j) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hα_ne0, one_pow]
      have hpow1 : α ^ (2 ^ (j + 1)) = (α ^ (2 ^ j)) ^ 2 := by
        rw [pow_succ, pow_mul]
      have hpow2 : (α⁻¹) ^ (2 ^ (j + 1)) = ((α⁻¹) ^ (2 ^ j)) ^ 2 := by
        rw [pow_succ, pow_mul]
      rw [hpow1, hpow2]
      calc (α ^ (2 ^ j)) ^ 2 + ((α⁻¹) ^ (2 ^ j)) ^ 2
          = (α ^ (2 ^ j) + (α⁻¹) ^ (2 ^ j)) ^ 2 - 2 * (α ^ (2 ^ j) * (α⁻¹) ^ (2 ^ j)) := by ring
        _ = (α ^ (2 ^ j) + (α⁻¹) ^ (2 ^ j)) ^ 2 - 2 := by rw [hmul, mul_one]
  have hp_dvd_seq : (p : ℤ) ∣ Nat.iterate (fun x : ℤ => x ^ 2 - 2) (m - 2) s₀ :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hp_dvd) hdvd
  have hseq_zero : ((Nat.iterate (fun x : ℤ => x ^ 2 - 2) (m - 2) s₀ : ℤ) : K) = 0 := by
    obtain ⟨q', hq'⟩ := hp_dvd_seq
    rw [hq', Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero K p, zero_mul]
  have hsum0 : α ^ (2 ^ (m - 2)) + (α⁻¹) ^ (2 ^ (m - 2)) = 0 := by
    rw [hseq (m - 2), hseq_zero]
  have hpow_m1 : α ^ (2 ^ (m - 1)) = -1 := by
    have h2eq : 2 ^ (m - 2) + 2 ^ (m - 2) = 2 ^ (m - 1) := by
      rw [← two_mul, ← pow_succ']
      congr 1
      omega
    have hmul0 : (α ^ (2 ^ (m - 2)) + (α⁻¹) ^ (2 ^ (m - 2))) * α ^ (2 ^ (m - 2)) = 0 := by
      rw [hsum0, zero_mul]
    rw [add_mul, ← pow_add, h2eq, ← mul_pow, inv_mul_cancel₀ hα_ne0, one_pow] at hmul0
    exact eq_neg_iff_add_eq_zero.mpr hmul0
  have hpow_m : α ^ (2 ^ ((m - 1) + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow_m1]
    norm_num
  have hne1 : ¬ α ^ (2 ^ (m - 1)) = 1 := by
    rw [hpow_m1]
    intro hneg
    have h11 : (1 : K) + 1 = 0 := by
      calc (1 : K) + 1 = (-1 : K) + 1 := by rw [hneg]
        _ = 0 := neg_add_cancel 1
    have h2z : ((2 : ℕ) : K) = 0 := by
      rw [show ((2 : ℕ) : K) = (1 : K) + 1 by norm_num]
      exact h11
    have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2z
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hp2
    omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf α = 2 ^ m := by
    have h := orderOf_eq_prime_pow (x := α) (p := 2) (n := m - 1) hne1 hpow_m
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)] at h
  have hs0_pow : (s₀ : K) ^ p = (s₀ : K) := by
    have hof : (s₀ : K) = AdjoinRoot.of g (s₀ : ZMod p) := (map_intCast (AdjoinRoot.of g) s₀).symm
    rw [hof, ← map_pow, ZMod.pow_card]
  have hαp_eq : (α ^ p) ^ 2 - (s₀ : K) * (α ^ p) + 1 = 0 := by
    have hfr : (frobenius K p) (α ^ 2 - (s₀ : K) * α + 1) = 0 := by
      rw [hα_eq, map_zero]
    simp only [map_add, map_sub, map_pow, map_mul, map_one, frobenius_def, hs0_pow] at hfr
    exact hfr
  have hfac : (α ^ p - α) * (α ^ p - α⁻¹) = 0 := by
    calc (α ^ p - α) * (α ^ p - α⁻¹)
        = (α ^ p) ^ 2 - (α + α⁻¹) * (α ^ p) + α * α⁻¹ := by ring
      _ = (α ^ p) ^ 2 - (s₀ : K) * (α ^ p) + 1 := by rw [hα_sum, mul_inv_cancel₀ hα_ne0]
      _ = 0 := hαp_eq
  have h2m_le_p : 2 ^ m - 1 ≤ p := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hαp : α ^ p = α := sub_eq_zero.mp h1
      have hpm1 : α ^ (p - 1) = 1 := by
        apply mul_right_cancel₀ hα_ne0
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), hαp]
      have hd : 2 ^ m ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpm1
      have hle : 2 ^ m ≤ p - 1 := Nat.le_of_dvd (by omega) hd
      omega
    · have hαp : α ^ p = α⁻¹ := sub_eq_zero.mp h2
      have hpp1 : α ^ (p + 1) = 1 := by
        rw [pow_succ, hαp, inv_mul_cancel₀ hα_ne0]
      have hd : 2 ^ m ∣ p + 1 := hord ▸ orderOf_dvd_of_pow_eq_one hpp1
      have hle : 2 ^ m ≤ p + 1 := Nat.le_of_dvd (by omega) hd
      omega
  have hsq_le : (2 ^ m - 1) ^ 2 ≤ N := le_trans (Nat.pow_le_pow_left h2m_le_p 2) hp_sq
  have h1 : (2 ^ m - 1) ^ 2 + 1 ≤ k * 2 ^ m := by omega
  have h2 : (2 ^ m - 1) ^ 2 + 2 * 2 ^ m = 2 ^ m * 2 ^ m + 1 := by
    zify [show 1 ≤ 2 ^ m by omega]
    ring
  have h3 : k * 2 ^ m + 2 * 2 ^ m ≤ 2 ^ m * 2 ^ m := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right (2 ^ m) hkm
  omega
