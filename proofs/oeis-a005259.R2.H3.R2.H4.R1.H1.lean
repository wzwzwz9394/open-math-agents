import OMAReductions.R_oeis_a005259_R2_H3_R2_H4_R1

/-!
Irreducibility of Apery polynomials for all non-excluded n <= 301 via:
- Symbolic base-p Lucas factorization: ap (ZMod p) (q * p + r) = ap (ZMod p) r * (ap (ZMod p) q)^p
- General Schonemann-Eisenstein coprime protection modulo p^2
- Frobenius coprimality degree-exclusion and reachable degree-partition DP
-/

open Polynomial
open scoped BigOperators

namespace AperyH1

/-! ### Section 1: Basic Apery polynomial properties and symbolic Lucas theorem -/

noncomputable def ap (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k (((n.choose k : R) * ((n + k).choose k : R)) ^ 2)

theorem ap_coeff {R : Type*} [CommSemiring R] (n k : ℕ) :
    (ap R n).coeff k = ((n.choose k : R) * ((n + k).choose k : R)) ^ 2 := by
  classical
  rw [ap, finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h : k ≤ n
  · simp [h, Finset.mem_range]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h), Finset.mem_range, show ¬ k < n + 1 by omega]

theorem ap_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (n : ℕ) :
    (ap R n).map f = ap S n := by
  ext k
  simp [coeff_map, ap_coeff]

theorem ap_ne_zero (R : Type*) [CommSemiring R] [Nontrivial R] (n : ℕ) : ap R n ≠ 0 := by
  intro h
  have z := congrArg (fun f : R[X] => f.coeff 0) h
  simp [ap_coeff] at z

theorem ap_primitive (n : ℕ) : (ap ℤ n).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro c h
  apply isUnit_iff_dvd_one.mpr
  simpa [ap_coeff] using (C_dvd_iff_dvd_coeff c _).mp h 0

theorem ap_deg (n : ℕ) : (ap ℤ n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by
      simp [ap_coeff, Nat.choose_eq_zero_of_lt hk])
  · rw [ap_coeff]
    have h := Nat.choose_pos (show n ≤ n + n by omega)
    rw [Nat.choose_self, Nat.cast_one, one_mul]
    exact pow_ne_zero _ (by exact_mod_cast h.ne')

theorem ap_zero (R : Type*) [CommSemiring R] : ap R 0 = 1 := by
  ext k
  cases k <;> simp [ap_coeff, coeff_one]

theorem ap_one (R : Type*) [CommSemiring R] : ap R 1 = 1 + C 4 * X := by
  ext k
  match k with
  | 0 => simp [ap_coeff]
  | 1 => simp [ap_coeff, coeff_one]; norm_num
  | k + 2 =>
    simp [ap_coeff, coeff_one, Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]

theorem ap_deg_zmod {p n : ℕ} [Fact p.Prime] (hlc : ((2 * n).choose n : ZMod p) ≠ 0) :
    (ap (ZMod p) n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by
      simp [ap_coeff, Nat.choose_eq_zero_of_lt hk])
  · rw [ap_coeff, Nat.choose_self, Nat.cast_one, one_mul, show n + n = 2 * n by omega]
    exact pow_ne_zero _ hlc

theorem ap_deg_zmod_of_lt {p m : ℕ} [Fact p.Prime] (hm : 2 * m < p) :
    (ap (ZMod p) m).natDegree = m := by
  apply ap_deg_zmod
  intro h
  have hdvd : p ∣ (2 * m).choose m := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hfac : (2 * m).choose m ∣ (2 * m).factorial :=
    ⟨m.factorial * (2 * m - m).factorial, by
      rw [← mul_assoc]
      exact (Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)).symm⟩
  have hpf : p ∣ (2 * m).factorial := hdvd.trans hfac
  have hle : p ≤ 2 * m := (Fact.out : p.Prime).dvd_factorial.mp hpf
  omega

theorem ap_zmod_pow_coeff {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (k : ℕ) :
    (f ^ p).coeff k = if p ∣ k then f.coeff (k / p) else 0 := by
  have hexp : expand (ZMod p) p f = f ^ p := ZMod.expand_card f
  rw [← hexp, coeff_expand (Fact.out : p.Prime).pos]

theorem lucas_ap {p : ℕ} [hp : Fact p.Prime] (q r : ℕ) (hr : 2 * r < p) :
    ap (ZMod p) (q * p + r) = ap (ZMod p) r * (ap (ZMod p) q) ^ p := by
  have hp_pos : 0 < p := hp.out.pos
  ext k
  rw [coeff_mul]
  have hsum : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      (ap (ZMod p) r).coeff x.1 * ((ap (ZMod p) q) ^ p).coeff x.2 =
      if x = (k % p, k - k % p) then
        (ap (ZMod p) r).coeff (k % p) * (ap (ZMod p) q).coeff (k / p)
      else 0 := by
    intro ⟨b, m⟩ hmem
    have hbm : b + m = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    rw [ap_zmod_pow_coeff]
    split_ifs with hd heq heq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hdiv : (k - k % p) / p = k / p := by
        have := Nat.div_add_mod k p
        have h1 : k - k % p = p * (k / p) := by omega
        rw [h1, Nat.mul_div_cancel_left _ hp_pos]
      rw [hdiv]
    · by_cases hbr : b ≤ r
      · exfalso
        have hbp : b < p := by omega
        obtain ⟨a, rfl⟩ := hd
        have hmod : k % p = b := by
          rw [← hbm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbp]
        apply heq
        ext
        · simp [hmod]
        · simp [hmod]; omega
      · simp [ap_coeff, Nat.choose_eq_zero_of_lt (show r < b by omega)]
    · exfalso
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have := Nat.div_add_mod k p
      exact hd ⟨k / p, by omega⟩
    · simp
  rw [Finset.sum_congr rfl hsum]
  have hmem0 : (k % p, k - k % p) ∈ Finset.HasAntidiagonal.antidiagonal k := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    have := Nat.mod_le k p
    omega
  rw [Finset.sum_ite_eq' _ _ _, if_pos hmem0]
  rw [ap_coeff, ap_coeff, ap_coeff]
  set b := k % p
  set a := k / p
  have hk_eq : a * p + b = k := by
    rw [mul_comm]; exact Nat.div_add_mod k p
  have hb_lt : b < p := Nat.mod_lt k hp_pos
  have hc1 : ((q * p + r).choose k : ZMod p) = (r.choose b : ZMod p) * (q.choose a : ZMod p) := by
    have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := q * p + r) (k := k) (p := p)
    have hn_mod : (q * p + r) % p = r := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hn_div : (q * p + r) / p = q := by
      rw [Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt (by omega), add_zero]
    rw [hn_mod, hn_div] at hmod
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
    simpa [Nat.cast_mul, a, b] using hcast
  by_cases hbr : b ≤ r
  · have hc2 : (((q * p + r) + k).choose k : ZMod p) =
        ((r + b).choose b : ZMod p) * ((q + a).choose a : ZMod p) := by
      have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := (q * p + r) + k) (k := k) (p := p)
      have hsum_eq : (q * p + r) + k = (q + a) * p + (r + b) := by linarith
      have hrb_lt : r + b < p := by omega
      have hn_mod : ((q * p + r) + k) % p = r + b := by
        rw [hsum_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrb_lt]
      have hn_div : ((q * p + r) + k) / p = q + a := by
        rw [hsum_eq, Nat.mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hrb_lt, add_zero]
      rw [hn_mod, hn_div] at hmod
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
      simpa [Nat.cast_mul, a, b] using hcast
    rw [hc1, hc2]
    ring
  · have hrb0 : r.choose b = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hc1, hrb0]
    simp

theorem irreducible_of_no_small_factor {n : ℕ} (hn : 0 < n)
    (hno : ∀ g h : ℤ[X], ap ℤ n = g * h → 1 ≤ g.natDegree → g.natDegree ≤ n / 2 → False) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  have hnz := ap_ne_zero ℤ n
  have hunit (g h : ℤ[X]) (fac : ap ℤ n = g * h) (hd0 : g.natDegree = 0) : IsUnit g := by
    have eq := eq_C_of_natDegree_eq_zero hd0
    have dvd : C (g.coeff 0) ∣ ap ℤ n := by rw [fac, ← eq]; exact dvd_mul_right _ _
    exact eq ▸ (isPrimitive_iff_isUnit_of_C_dvd.mp (ap_primitive n) _ dvd).map C
  have hi : Irreducible (ap ℤ n) := by
    refine ⟨fun u => ?_, fun g h fac => ?_⟩
    · have z := natDegree_eq_zero_of_isUnit u
      rw [ap_deg] at z
      omega
    · have nz := fac ▸ hnz
      have hdeg := congrArg Polynomial.natDegree fac
      rw [ap_deg, natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at hdeg
      by_cases hg0 : g.natDegree = 0
      · exact Or.inl (hunit g h fac hg0)
      · by_cases hh0 : h.natDegree = 0
        · exact Or.inr (hunit h g (fac.trans (mul_comm _ _)) hh0)
        · by_cases hle : g.natDegree ≤ n / 2
          · exact False.elim (hno g h fac (by omega) hle)
          · exact False.elim (hno h g (fac.trans (mul_comm _ _)) (by omega) (by omega))
  have hq := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive n)).mp hi
  rw [ap_map] at hq
  simpa only [OMA.S_oeis_a005259.aperyPoly, ap, C_mul_X_pow_eq_monomial, mul_pow] using hq

/-! ### Section 2: General Schonemann-Eisenstein coprime protection -/

private abbrev red (m : ℕ) := Int.castRingHom (ZMod m)

private theorem dvd_C_of_map_eq_zero {m : ℕ} (f : ℤ[X]) (h : f.map (red m) = 0) :
    ∃ k : ℤ[X], f = C (m : ℤ) * k := by
  have hd : C (m : ℤ) ∣ f := by
    apply (C_dvd_iff_dvd_coeff ..).mpr
    intro i
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa only [red, coeff_map, eq_intCast, coeff_zero] using
      congrArg (fun z : (ZMod m)[X] => z.coeff i) h
  exact hd

private theorem exists_lift {m : ℕ} [NeZero m] (f : (ZMod m)[X]) : ∃ F : ℤ[X], F.map (red m) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨Q, rfl⟩ := hq
    exact ⟨P + Q, Polynomial.map_add _⟩
  | monomial n a =>
    refine ⟨monomial n (a.val : ℤ), ?_⟩
    rw [Polynomial.map_monomial]
    congr 1
    change ((a.val : ℤ) : ZMod m) = a
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem exists_monic_lift {p : ℕ} [Fact p.Prime] (u : (ZMod p)[X]) (hu : u.Monic) :
    ∃ U : ℤ[X], U.Monic ∧ U.map (red p) = u := by
  let d := u.natDegree
  let U : ℤ[X] := X ^ d + ∑ i ∈ Finset.range d, monomial i ((u.coeff i).val : ℤ)
  have hdeg_lt : (∑ i ∈ Finset.range d, monomial i ((u.coeff i).val : ℤ)).natDegree < d ∨ d = 0 := by
    by_cases hd : d = 0
    · exact Or.inr hd
    · left
      apply lt_of_le_of_lt (natDegree_sum_le _ _)
      rw [Finset.fold_max_lt]
      refine ⟨Nat.pos_of_ne_zero hd, fun i hi => ?_⟩
      exact lt_of_le_of_lt (natDegree_monomial_le _) (Finset.mem_range.mp hi)
  have hmonic : U.Monic := by
    rcases hdeg_lt with hlt | hd0
    · exact (monic_X_pow d).add_of_left (by
        rw [degree_X_pow]
        exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt))
    · simp [U, hd0]
  refine ⟨U, hmonic, ?_⟩
  ext k
  simp only [U, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
    Polynomial.map_monomial, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_monomial,
    red, eq_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]
  by_cases hkd : k < d
  · have hne : k ≠ d := by omega
    simp [hne, hkd]
  · by_cases hke : k = d
    · subst hke
      simp [show u.coeff d = 1 from hu.coeff_natDegree]
    · have hgt : d < k := by omega
      have h0 : u.coeff k = 0 := coeff_eq_zero_of_natDegree_lt hgt
      have hnot : ∀ x ∈ Finset.range d, x ≠ k := fun x hx => by
        have := Finset.mem_range.mp hx; omega
      simp [hke, h0, Finset.sum_eq_zero (fun x hx => if_neg (hnot x hx))]

private theorem common_lift {p : ℕ} [Fact p.Prime] (Q g h : ℤ[X]) (hm : Q.Monic)
    (hg : Q.map (red p) ∣ g.map (red p)) (hh : Q.map (red p) ∣ h.map (red p)) :
    Q.map (red (p ^ 2)) ∣ (g * h).map (red (p ^ 2)) := by
  let π := Polynomial.mapRingHom (red (p ^ 2))
  let ψ := AdjoinRoot.mk (Q.map (red (p ^ 2)))
  have hQ : ψ (π Q) = 0 := AdjoinRoot.mk_self
  have lift_one (f : ℤ[X]) (hf : Q.map (red p) ∣ f.map (red p)) :
      ∃ k, ψ (π f) = ψ (π (C (p : ℤ))) * ψ (π k) := by
    rw [← modByMonic_eq_zero_iff_dvd (hm.map _), ← map_modByMonic _ hm] at hf
    obtain ⟨k, hk⟩ := dvd_C_of_map_eq_zero _ hf
    have e := congrArg (fun t => ψ (π t)) (modByMonic_add_div f Q)
    rw [hk] at e
    exact ⟨k, by simpa only [map_add, map_mul, hQ, zero_mul, add_zero] using e.symm⟩
  obtain ⟨b, hb⟩ := lift_one g hg
  obtain ⟨c, hc⟩ := lift_one h hh
  have hc2 : π (C (p : ℤ)) ^ 2 = 0 := by
    have hz : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    change ((C (p : ℤ)).map (red (p ^ 2))) ^ 2 = 0
    simpa [red, ← C_pow] using congrArg (C : ZMod (p ^ 2) →+* (ZMod (p ^ 2))[X]) hz
  apply AdjoinRoot.mk_eq_zero.mp
  change ψ (π (g * h)) = 0
  rw [map_mul, map_mul, hb, hc]
  calc
    _ = ψ (π (C (p : ℤ))) ^ 2 * (ψ (π b) * ψ (π c)) := by ring
    _ = 0 := by rw [← map_pow, hc2, map_zero, zero_mul]

private theorem modByMonic_C_mul (c : ℤ) (f U : ℤ[X]) (hU : U.Monic) :
    (C c * f) %ₘ U = C c * (f %ₘ U) := by
  have hdiv : C c * f = U * (C c * (f /ₘ U)) + C c * (f %ₘ U) := by
    have h := (modByMonic_add_div f U).symm
    calc C c * f = C c * (f %ₘ U + U * (f /ₘ U)) := by rw [← h]
      _ = U * (C c * (f /ₘ U)) + C c * (f %ₘ U) := by ring
  have hdeg : (C c * (f %ₘ U)).degree < U.degree := by
    by_cases hc : c = 0
    · simp only [hc, map_zero, zero_mul, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (degree_eq_bot.not.mpr hU.ne_zero)
    · rw [degree_C_mul hc]
      exact degree_modByMonic_lt f hU
  have hzero : (U * (C c * (f /ₘ U))) %ₘ U = 0 :=
    (modByMonic_eq_zero_iff_dvd hU).mpr (dvd_mul_right U _)
  rw [hdiv, add_modByMonic, hzero, zero_add]
  exact (modByMonic_eq_self_iff hU).mpr hdeg

theorem all_factors_protected {p : ℕ} [hp : Fact p.Prime] (M A R : ℤ[X]) (hM : M.Monic)
    (hsq : M.map (red p) ^ 2 ∣ A.map (red p))
    (hrem : M.map (red (p ^ 2)) ∣ A.map (red (p ^ 2)) - C (p : ZMod (p ^ 2)) * R.map (red (p ^ 2)))
    (hcop : IsCoprime (M.map (red p)) (R.map (red p)))
    (g h : ℤ[X]) (hgh : A = g * h)
    (u : (ZMod p)[X]) (hu : Irreducible u) (huM : u ∣ M.map (red p)) :
    ¬ (u ∣ g.map (red p) ∧ u ∣ h.map (red p)) := by
  rintro ⟨hug, huh⟩
  obtain ⟨Qmod, hQmod⟩ := hrem
  obtain ⟨Q, hQ⟩ := exists_lift Qmod
  have hmap2 : (A - C (p : ℤ) * R - M * Q).map (red (p ^ 2)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, red, eq_intCast, hQ]
    rw [← hQmod]
    simp
  obtain ⟨S, hS⟩ := dvd_C_of_map_eq_zero _ hmap2
  have hA : A = M * Q + C (p : ℤ) * R + C ((p ^ 2 : ℕ) : ℤ) * S := by linear_combination hS
  have hAMQ : A.map (red p) = M.map (red p) * Q.map (red p) := by
    rw [hA]
    simp [Polynomial.map_add, Polynomial.map_mul, red]
  have hMQ : M.map (red p) ∣ Q.map (red p) := by
    rw [hAMQ, sq] at hsq
    obtain ⟨t, ht⟩ := hsq
    exact ⟨t, mul_left_cancel₀ (hM.map (red p)).ne_zero (by linear_combination ht)⟩
  have huQ : u ∣ Q.map (red p) := huM.trans hMQ
  -- Scale u to monic associate u'
  have hlc_ne : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu.ne_zero
  let u' : (ZMod p)[X] := C u.leadingCoeff⁻¹ * u
  have hu'_monic : u'.Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero hlc_ne), coeff_C_mul, ← leadingCoeff,
      inv_mul_cancel₀ hlc_ne]
  have hu'_assoc : Associated u u' :=
    ⟨(Units.mk0 u.leadingCoeff⁻¹ (inv_ne_zero hlc_ne)).map C.toMonoidHom, by simp [u', mul_comm]⟩
  have hu'_irred : Irreducible u' := hu'_assoc.irreducible hu
  have hu'M : u' ∣ M.map (red p) := hu'_assoc.symm.dvd.trans huM
  have hu'Q : u' ∣ Q.map (red p) := hu'_assoc.symm.dvd.trans huQ
  have hu'g : u' ∣ g.map (red p) := hu'_assoc.symm.dvd.trans hug
  have hu'h : u' ∣ h.map (red p) := hu'_assoc.symm.dvd.trans huh
  obtain ⟨U, hU_monic, hU_map⟩ := exists_monic_lift u' hu'_monic
  have hU_dvd_A : U.map (red (p ^ 2)) ∣ A.map (red (p ^ 2)) := by
    rw [hgh]
    exact common_lift U g h hU_monic (hU_map.symm ▸ hu'g) (hU_map.symm ▸ hu'h)
  -- Write M = U * V + C p * W and Q = U * Q1 + C p * Q2
  have ⟨v, hv⟩ := hu'M
  obtain ⟨V, hV⟩ := exists_lift v
  obtain ⟨W, hW⟩ := dvd_C_of_map_eq_zero (m := p) (M - U * V) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, hU_map, hV, ← hv, sub_self])
  have hM_eq : M = U * V + C (p : ℤ) * W := by linear_combination hW
  have ⟨q1, hq1⟩ := hu'Q
  obtain ⟨Q1, hQ1⟩ := exists_lift q1
  obtain ⟨Q2, hQ2⟩ := dvd_C_of_map_eq_zero (m := p) (Q - U * Q1) (by
    rw [Polynomial.map_sub, Polynomial.map_mul, hU_map, hQ1, ← hq1, sub_self])
  have hQ_eq : Q = U * Q1 + C (p : ℤ) * Q2 := by linear_combination hQ2
  have hA_decomp : A = U * (V * Q + C (p : ℤ) * W * Q1) +
      C (p : ℤ) * R + C ((p ^ 2 : ℕ) : ℤ) * (W * Q2 + S) := by
    rw [hA]
    have hMQ_eq : M * Q = U * (V * Q + C (p : ℤ) * W * Q1) + C ((p ^ 2 : ℕ) : ℤ) * (W * Q2) := by
      calc M * Q = (U * V + C (p : ℤ) * W) * Q := by rw [hM_eq]
        _ = U * (V * Q) + C (p : ℤ) * W * (U * Q1 + C (p : ℤ) * Q2) := by rw [← hQ_eq]; ring
        _ = U * (V * Q + C (p : ℤ) * W * Q1) + C (p : ℤ) ^ 2 * (W * Q2) := by ring
        _ = U * (V * Q + C (p : ℤ) * W * Q1) + C ((p ^ 2 : ℕ) : ℤ) * (W * Q2) := by simp
    linear_combination hMQ_eq
  have hU_dvd_pR : U.map (red (p ^ 2)) ∣ (C (p : ℤ) * R).map (red (p ^ 2)) := by
    have hA_red : A.map (red (p ^ 2)) =
        U.map (red (p ^ 2)) * (V * Q + C (p : ℤ) * W * Q1).map (red (p ^ 2)) +
        (C (p : ℤ) * R).map (red (p ^ 2)) := by
      conv_lhs => rw [hA_decomp]
      have hp20 : (C ((p ^ 2 : ℕ) : ℤ)).map (red (p ^ 2)) = 0 := by
        rw [Polynomial.map_C]
        change C (((p ^ 2 : ℕ) : ℤ) : ZMod (p ^ 2)) = 0
        rw [Int.cast_natCast, ZMod.natCast_self, map_zero]
      rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_mul, hp20, zero_mul, add_zero]
    rw [hA_red] at hU_dvd_A
    exact (dvd_add_right (dvd_mul_right _ _)).mp hU_dvd_A
  rw [← modByMonic_eq_zero_iff_dvd (hU_monic.map _), ← map_modByMonic _ hU_monic,
    modByMonic_C_mul _ _ _ hU_monic] at hU_dvd_pR
  have hR_mod : (R %ₘ U).map (red p) = 0 := by
    ext i
    simp only [coeff_map, coeff_zero, red, eq_intCast]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    have hi := congrArg (fun z : (ZMod (p ^ 2))[X] => z.coeff i) hU_dvd_pR
    simp only [coeff_map, coeff_zero, red, eq_intCast] at hi
    have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) * (R %ₘ U).coeff i :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa using hi)
    have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    push_cast at hd2
    rw [sq] at hd2
    exact (mul_dvd_mul_iff_left hp_ne).mp hd2
  have hu'R : u' ∣ R.map (red p) := by
    rw [← hU_map, ← modByMonic_eq_zero_iff_dvd (hU_monic.map _), ← map_modByMonic _ hU_monic]
    exact hR_mod
  exact hu'_irred.not_isUnit (hcop.isUnit_of_dvd' hu'M hu'R)

private theorem dvd_mul_split {K : Type*} [Field K] {g a b : K[X]}
    (hdvd : g ∣ a * b) (hcop : IsCoprime a b) :
    ∃ g1 g2 : K[X], g1 ∣ a ∧ g2 ∣ b ∧ g = g1 * g2 := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨g, 1, dvd_zero g, one_dvd b, by simp⟩
  · let g1 := EuclideanDomain.gcd g a
    have hg1_dvd_g : g1 ∣ g := EuclideanDomain.gcd_dvd_left g a
    have hg1_dvd_a : g1 ∣ a := EuclideanDomain.gcd_dvd_right g a
    obtain ⟨g2, hg2⟩ := hg1_dvd_g
    refine ⟨g1, g2, hg1_dvd_a, ?_, hg2⟩
    have hg1_ne : g1 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hg2
      subst hg2
      have h0a : g1 ∣ a := hg1_dvd_a
      rw [h0, zero_dvd_iff] at h0a
      exact ha0 h0a
    obtain ⟨a', ha'⟩ := hg1_dvd_a
    have hcop_g2_a' : IsCoprime g2 a' := by
      apply EuclideanDomain.isCoprime_of_dvd
      · intro ⟨_, h2⟩
        rw [h2, mul_zero] at ha'
        exact ha0 ha'
      · intro w hwnu _ hw2 hwa'
        have hwg : g1 * w ∣ g := by rw [hg2]; exact mul_dvd_mul_left g1 hw2
        have hwa : g1 * w ∣ a := by rw [ha']; exact mul_dvd_mul_left g1 hwa'
        have hwd : g1 * w ∣ g1 := EuclideanDomain.dvd_gcd hwg hwa
        obtain ⟨t, ht⟩ := hwd
        have hwt : w * t = 1 := mul_left_cancel₀ hg1_ne (by linear_combination -ht)
        exact hwnu (isUnit_iff_exists_inv.mpr ⟨t, hwt⟩)
    have hdvd' : g2 ∣ a' * b := by
      rw [hg2, ha'] at hdvd
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨t, mul_left_cancel₀ hg1_ne (by linear_combination ht)⟩
    exact hcop_g2_a'.dvd_of_dvd_mul_left hdvd'

private theorem protected_pow_factor {K : Type*} [Field K] {E : ℕ}
    {M0 g1 h0 : K[X]} (hM0 : M0 ≠ 0) (hg1 : g1 ∣ M0 ^ E)
    (hfull : M0 ^ E ∣ g1 * h0)
    (hprot : ∀ u : K[X], Irreducible u → u ∣ M0 → ¬ (u ∣ g1 ∧ u ∣ h0)) :
    ∃ gq : K[X], gq ∣ M0 ∧ Associated g1 (gq ^ E) := by
  induction hdeg : M0.natDegree using Nat.strong_induction_on generalizing M0 g1 h0 with
  | h d ih =>
    by_cases huM : IsUnit M0
    · refine ⟨1, one_dvd M0, ?_⟩
      rw [one_pow]
      exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_unit hg1 (huM.pow E))
    · obtain ⟨u, _, hu_irred, huM⟩ := exists_monic_irreducible_factor M0 huM
      -- Pull out maximal power of u dividing M0
      have hex_max : ∃ e : ℕ, ∃ M1 : K[X], 0 < e ∧ M0 = u ^ e * M1 ∧ ¬ u ∣ M1 := by
        have haux : ∀ k : ℕ, ∀ f : K[X], f.natDegree ≤ k → f ≠ 0 →
            ∃ e f1, f = u ^ e * f1 ∧ ¬ u ∣ f1 := by
          intro k
          induction k with
          | zero =>
            intro f hfk hf0
            refine ⟨0, f, by simp, fun hd => ?_⟩
            have hle := natDegree_le_of_dvd hd hf0
            have hpos := hu_irred.natDegree_pos
            omega
          | succ k ihk =>
            intro f hfk hf0
            by_cases huf : u ∣ f
            · obtain ⟨f', rfl⟩ := huf
              have hf'0 : f' ≠ 0 := right_ne_zero_of_mul hf0
              have hlt : f'.natDegree ≤ k := by
                rw [natDegree_mul hu_irred.ne_zero hf'0] at hfk
                have := hu_irred.natDegree_pos
                omega
              obtain ⟨e, f1, hf1, hnd⟩ := ihk f' hlt hf'0
              exact ⟨e + 1, f1, by rw [hf1, pow_succ']; ring, hnd⟩
            · exact ⟨0, f, by simp, huf⟩
        obtain ⟨e, M1, hM1_eq, hnd⟩ := haux M0.natDegree M0 le_rfl hM0
        refine ⟨e, M1, ?_, hM1_eq, hnd⟩
        by_contra he0
        have he : e = 0 := by omega
        rw [he, pow_zero, one_mul] at hM1_eq
        exact hnd (hM1_eq ▸ huM)
      obtain ⟨e, M1, he_pos, hM_eq, hu_ndvd_M1⟩ := hex_max
      have hM1_ne : M1 ≠ 0 := by
        intro h0'; rw [h0', mul_zero] at hM_eq; exact hM0 hM_eq
      have hcop_u_M1 : IsCoprime u M1 := hu_irred.coprime_iff_not_dvd.mpr hu_ndvd_M1
      have hcop_pow : IsCoprime (u ^ (e * E)) (M1 ^ E) :=
        hcop_u_M1.pow_left.pow_right
      have hME_eq : M0 ^ E = u ^ (e * E) * M1 ^ E := by
        rw [hM_eq, mul_pow, ← pow_mul]
      rw [hME_eq] at hg1 hfull
      obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul_split hg1 hcop_pow
      have hM1_lt : M1.natDegree < d := by
        rw [← hdeg, hM_eq, natDegree_mul (pow_ne_zero e hu_irred.ne_zero) hM1_ne, natDegree_pow]
        have := hu_irred.natDegree_pos
        nlinarith
      have hfull_M1 : M1 ^ E ∣ b * h0 := by
        have h1 : M1 ^ E ∣ a * (b * h0) := by
          have : M1 ^ E ∣ u ^ (e * E) * M1 ^ E := dvd_mul_left _ _
          exact this.trans (by simpa [mul_assoc] using hfull)
        have hcop_M1_a : IsCoprime (M1 ^ E) a :=
          hcop_pow.symm.of_isCoprime_of_dvd_right ha
        exact hcop_M1_a.dvd_of_dvd_mul_left h1
      have hprot_M1 : ∀ v : K[X], Irreducible v → v ∣ M1 → ¬ (v ∣ b ∧ v ∣ h0) := by
        intro v hv hvM1 ⟨hvb, hvh⟩
        exact hprot v hv (hvM1.trans (hM_eq ▸ dvd_mul_left M1 _)) ⟨hvb.trans (dvd_mul_left b a), hvh⟩
      obtain ⟨gq1, hgq1_dvd, hgq1_assoc⟩ := ih M1.natDegree hM1_lt hM1_ne hb hfull_M1 hprot_M1 rfl
      -- Now handle a | u^(e * E): either u ∤ a (so a is unit) or u ∤ h0 (so u^(e*E) | a)
      by_cases hua : u ∣ a
      · have huh0 : ¬ u ∣ h0 := fun hh =>
          hprot u hu_irred huM ⟨hua.trans (dvd_mul_right a b), hh⟩
        have hcop_ub : IsCoprime u b :=
          hu_irred.coprime_iff_not_dvd.mpr fun hub =>
            hu_ndvd_M1 (hu_irred.prime.dvd_of_dvd_pow (hub.trans hb))
        have hcop_u_bh : IsCoprime (u ^ (e * E)) (b * h0) :=
          (hcop_ub.mul_right (hu_irred.coprime_iff_not_dvd.mpr huh0)).pow_left
        have hu_dvd_a : u ^ (e * E) ∣ a := by
          have h1 : u ^ (e * E) ∣ a * (b * h0) :=
            (dvd_mul_right _ _).trans (by simpa [mul_assoc] using hfull)
          exact hcop_u_bh.dvd_of_dvd_mul_right h1
        have ha_assoc : Associated a ((u ^ e) ^ E) := by
          rw [← pow_mul]
          exact associated_of_dvd_dvd ha hu_dvd_a
        refine ⟨u ^ e * gq1, hM_eq ▸ mul_dvd_mul_left (u ^ e) hgq1_dvd, ?_⟩
        rw [mul_pow]
        exact ha_assoc.mul_mul hgq1_assoc
      · have ha_unit : IsUnit a := by
          have hcop_ua : IsCoprime (u ^ (e * E)) a :=
            (hu_irred.coprime_iff_not_dvd.mpr hua).pow_left
          exact hcop_ua.isUnit_of_dvd' ha (dvd_refl a)
        refine ⟨gq1, hgq1_dvd.trans (hM_eq ▸ dvd_mul_left M1 _), ?_⟩
        rw [mul_comm a b]
        exact (associated_mul_unit_left b a ha_unit).trans hgq1_assoc

theorem protected_pow_deg_split {p n E : ℕ} [Fact p.Prime] (hE : 2 ≤ E)
    (M R : ℤ[X]) (T : (ZMod p)[X]) (c : ZMod p) (hc : c ≠ 0) (hM : M.Monic)
    (hfac : ap (ZMod p) n = C c * M.map (red p) ^ E * T)
    (hdeg : (ap (ZMod p) n).natDegree = n)
    (hcopMT : IsCoprime (M.map (red p)) T)
    (hrem : M.map (red (p ^ 2)) ∣
      ap (ZMod (p ^ 2)) n - C (p : ZMod (p ^ 2)) * R.map (red (p ^ 2)))
    (hcopMR : IsCoprime (M.map (red p)) (R.map (red p)))
    (g h : ℤ[X]) (hgh : ap ℤ n = g * h) :
    ∃ (gq gr : (ZMod p)[X]), gq ∣ M.map (red p) ∧ gr ∣ T ∧
      g.natDegree = E * gq.natDegree + gr.natDegree := by
  have hsq : M.map (red p) ^ 2 ∣ (ap ℤ n).map (red p) := by
    rw [ap_map, hfac]
    have hpow : M.map (red p) ^ 2 ∣ M.map (red p) ^ E := pow_dvd_pow _ hE
    exact hpow.trans ⟨C c * T, by ring⟩
  have hrem' : M.map (red (p ^ 2)) ∣
      (ap ℤ n).map (red (p ^ 2)) - C (p : ZMod (p ^ 2)) * R.map (red (p ^ 2)) := by
    rwa [ap_map]
  have hprot := all_factors_protected M (ap ℤ n) R hM hsq hrem' hcopMR g h hgh
  have hmap_eq : g.map (red p) * h.map (red p) = C c * M.map (red p) ^ E * T := by
    rw [← Polynomial.map_mul, ← hgh, ap_map, hfac]
  have hnz_p : g.map (red p) * h.map (red p) ≠ 0 := by
    rw [← Polynomial.map_mul, ← hgh, ap_map]
    exact ap_ne_zero (ZMod p) n
  have hnz_z : g * h ≠ 0 := hgh ▸ ap_ne_zero ℤ n
  have hg_deg : (g.map (red p)).natDegree = g.natDegree := by
    have s1 := congrArg Polynomial.natDegree (by rw [← Polynomial.map_mul, ← hgh, ap_map] :
      g.map (red p) * h.map (red p) = ap (ZMod p) n)
    rw [hdeg, natDegree_mul (left_ne_zero_of_mul hnz_p) (right_ne_zero_of_mul hnz_p)] at s1
    have s2 := congrArg Polynomial.natDegree hgh
    rw [ap_deg, natDegree_mul (left_ne_zero_of_mul hnz_z) (right_ne_zero_of_mul hnz_z)] at s2
    have bg := natDegree_map_le (f := red p) (p := g)
    have bh := natDegree_map_le (f := red p) (p := h)
    omega
  have hg_dvd : g.map (red p) ∣ M.map (red p) ^ E * T := by
    refine ⟨C c⁻¹ * h.map (red p), ?_⟩
    have hmul : C c⁻¹ * (g.map (red p) * h.map (red p)) = M.map (red p) ^ E * T := by
      rw [hmap_eq]
      calc C c⁻¹ * (C c * M.map (red p) ^ E * T)
          = C (c⁻¹ * c) * (M.map (red p) ^ E * T) := by rw [map_mul]; ring
        _ = M.map (red p) ^ E * T := by rw [inv_mul_cancel₀ hc, map_one, one_mul]
    rw [← hmul]; ring
  obtain ⟨g1, gr, hg1, hgr, hge⟩ := dvd_mul_split hg_dvd (hcopMT.pow_left (m := E))
  have hfull : M.map (red p) ^ E ∣ g1 * h.map (red p) := by
    have h1 : M.map (red p) ^ E ∣ gr * (g1 * h.map (red p)) := by
      have : gr * (g1 * h.map (red p)) = C c * M.map (red p) ^ E * T := by
        rw [← hmap_eq, hge]; ring
      rw [this]
      exact ⟨C c * T, by ring⟩
    have hcop_gr : IsCoprime (M.map (red p) ^ E) gr :=
      (hcopMT.pow_left (m := E)).of_isCoprime_of_dvd_right hgr
    exact hcop_gr.dvd_of_dvd_mul_left h1
  have hprot1 : ∀ u : (ZMod p)[X], Irreducible u → u ∣ M.map (red p) →
      ¬ (u ∣ g1 ∧ u ∣ h.map (red p)) := by
    intro u hu huM ⟨hug1, huh⟩
    exact hprot u hu huM ⟨hge ▸ hug1.trans (dvd_mul_right g1 gr), huh⟩
  obtain ⟨gq, hgq_dvd, hgq_assoc⟩ := protected_pow_factor
    (hM.map (red p)).ne_zero hg1 hfull hprot1
  refine ⟨gq, gr, hgq_dvd, hgr, ?_⟩
  have hg1_ne : g1 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hge; exact left_ne_zero_of_mul hnz_p hge
  have hgr_ne : gr ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hge; exact left_ne_zero_of_mul hnz_p hge
  have hdg : g1.natDegree = (gq ^ E).natDegree := by
    have hgq_ne : gq ^ E ≠ 0 := by
      intro h0
      exact hg1_ne (zero_dvd_iff.mp (h0 ▸ hgq_assoc.symm.dvd))
    exact le_antisymm (natDegree_le_of_dvd hgq_assoc.dvd hgq_ne)
      (natDegree_le_of_dvd hgq_assoc.symm.dvd hg1_ne)
  rw [← hg_deg, hge, natDegree_mul hg1_ne hgr_ne, hdg, natDegree_pow]

/-! ### Section 3: Degree-partition reachability from Frobenius coprimality -/

theorem no_irred_dvd_of_coprime_frob {p k : ℕ} [Fact p.Prime] {f u : (ZMod p)[X]}
    (hcop : IsCoprime f (X ^ (p ^ k) - X)) (hu : Irreducible u) (huf : u ∣ f) :
    ¬ (u.natDegree ∣ k) := by
  intro hdvd
  have hc : Nat.card (ZMod p) = p := Nat.card_zmod p
  have hdiv : u ∣ X ^ (p ^ k) - X := by
    have := (hu.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := k)).mp hdvd
    rwa [hc] at this
  exact hu.not_isUnit (hcop.isUnit_of_dvd' huf hdiv)

def degAllowed (ks : List ℕ) (j : ℕ) : Bool :=
  j != 0 && ks.all (fun k => k % j != 0)

def reachStep (ks : List ℕ) (dp : List Bool) (i : ℕ) : Bool :=
  (List.range i).any fun idx =>
    let j := i - idx
    degAllowed ks j && dp.getD idx false

def reachDP (ks : List ℕ) : ℕ → List Bool
  | 0 => [true]
  | n + 1 =>
    let dp := reachDP ks n
    dp ++ [reachStep ks dp (n + 1)]

def degReachable (ks : List ℕ) (m d : ℕ) : Bool :=
  let dp := reachDP ks m
  d ≤ m && dp.getD d false && dp.getD (m - d) false

private theorem reachDP_len (ks : List ℕ) (n : ℕ) : (reachDP ks n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [reachDP, ih]

private theorem reachDP_getD_prefix (ks : List ℕ) (n i : ℕ) (hi : i ≤ n) :
    (reachDP ks (n + 1)).getD i false = (reachDP ks n).getD i false := by
  simp only [reachDP, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by rw [reachDP_len]; omega)]

private theorem reachDP_getD_mono (ks : List ℕ) (m n i : ℕ) (hmn : n ≤ m) (hi : i ≤ n) :
    (reachDP ks m).getD i false = (reachDP ks n).getD i false := by
  induction hmn with
  | refl => rfl
  | step hle ih => rw [reachDP_getD_prefix ks _ i (le_trans hi hle), ih]

private theorem reachDP_zero (ks : List ℕ) (m : ℕ) : (reachDP ks m).getD 0 false = true := by
  rw [reachDP_getD_mono ks m 0 0 (Nat.zero_le m) le_rfl]
  rfl

private theorem reachDP_add (ks : List ℕ) (m a b : ℕ) (hab : a + b ≤ m)
    (ha : (reachDP ks m).getD a false = true) (hb : degAllowed ks b = true) :
    (reachDP ks m).getD (a + b) false = true := by
  have hb_pos : 0 < b := by
    simp only [degAllowed, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    omega
  rw [reachDP_getD_mono ks m (a + b) (a + b) hab le_rfl]
  have hab_eq : a + b = (a + b - 1) + 1 := by omega
  conv_lhs => rw [hab_eq]
  simp only [reachDP, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by rw [reachDP_len])]
  have hidx : (a + b - 1) + 1 - (reachDP ks (a + b - 1)).length = 0 := by
    rw [reachDP_len]; omega
  rw [hidx]
  simp only [List.getElem?_cons_zero, Option.getD_some, reachStep, List.any_eq_true,
    List.mem_range, Bool.and_eq_true]
  refine ⟨a, by omega, ?_, ?_⟩
  · simpa only [show a + b - 1 + 1 - a = b by omega] using hb
  · rw [← reachDP_getD_mono ks m (a + b - 1) a (by omega) (by omega)]
    exact ha

private theorem reachDP_of_factors {p : ℕ} [Fact p.Prime] {ks : List ℕ} {m : ℕ}
    (g : (ZMod p)[X]) (hg : g ≠ 0) (hgm : g.natDegree ≤ m)
    (hirr : ∀ u : (ZMod p)[X], Irreducible u → u ∣ g → degAllowed ks u.natDegree = true) :
    (reachDP ks m).getD g.natDegree false = true := by
  induction hd : g.natDegree using Nat.strong_induction_on generalizing g with
  | h d ih =>
    by_cases hu : IsUnit g
    · have hd0 : g.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
      rw [← hd, hd0]
      exact reachDP_zero ks m
    · obtain ⟨u, _, hu_irred, hug⟩ := exists_monic_irreducible_factor g hu
      obtain ⟨g', rfl⟩ := hug
      have hg'0 : g' ≠ 0 := right_ne_zero_of_mul hg
      have hsum : (u * g').natDegree = g'.natDegree + u.natDegree := by
        rw [natDegree_mul hu_irred.ne_zero hg'0, add_comm]
      have hlt : g'.natDegree < d := by
        have := hu_irred.natDegree_pos; omega
      have hih := ih g'.natDegree hlt g' hg'0 (by omega)
        (fun v hv hvg' => hirr v hv (hvg'.trans (dvd_mul_left g' u))) rfl
      rw [← hd, hsum]
      exact reachDP_add ks m g'.natDegree u.natDegree (by omega) hih
        (hirr u hu_irred (dvd_mul_right u g'))

theorem degReachable_of_dvd {p : ℕ} [Fact p.Prime] {ks : List ℕ} {f g : (ZMod p)[X]}
    (hf : f ≠ 0) (hgf : g ∣ f)
    (hcop : ∀ k ∈ ks, IsCoprime f (X ^ (p ^ k) - X)) :
    degReachable ks f.natDegree g.natDegree = true := by
  obtain ⟨h, hgh⟩ := hgf
  have hg0 : g ≠ 0 := by intro h0; rw [h0, zero_mul] at hgh; exact hf hgh
  have hh0 : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hgh; exact hf hgh
  have hdeg : f.natDegree = g.natDegree + h.natDegree := by
    rw [hgh, natDegree_mul hg0 hh0]
  have hirr_f : ∀ u : (ZMod p)[X], Irreducible u → u ∣ f → degAllowed ks u.natDegree = true := by
    intro u hu huf
    simp only [degAllowed, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
    refine ⟨hu.natDegree_pos.ne', fun k hk => ?_⟩
    intro hmod0
    exact no_irred_dvd_of_coprime_frob (hcop k hk) hu huf (Nat.dvd_of_mod_eq_zero hmod0)
  have h1 := reachDP_of_factors (m := f.natDegree) g hg0 (by omega)
    (fun u hu hug => hirr_f u hu (hug.trans ⟨h, hgh⟩))
  have h2 := reachDP_of_factors (m := f.natDegree) h hh0 (by omega)
    (fun u hu huh => hirr_f u hu (huh.trans ⟨g, hgh.trans (mul_comm _ _)⟩))
  have hsub : f.natDegree - g.natDegree = h.natDegree := by omega
  simp only [degReachable, Bool.and_eq_true, decide_eq_true_eq, hsub]
  exact ⟨⟨by omega, h1⟩, h2⟩

/-! ### Section 4: Fast List-Nat polynomial arithmetic, Horner root test, and Kronecker witnesses -/

def isPrimeAux (p d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > p then true
    else if p % d == 0 then false
    else isPrimeAux p (d + 1) fuel

def isPrimeBool (p : ℕ) : Bool :=
  if p < 2 then false else isPrimeAux p 2 p

private theorem isPrimeAux_sound (p d fuel : ℕ) (hd : 2 ≤ d)
    (h : isPrimeAux p d fuel = true) :
    ∀ k, d ≤ k → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero => simp [isPrimeAux] at h
  | succ fuel ih =>
    unfold isPrimeAux at h
    split_ifs at h with hgt hdiv
    · intro k hdk hkp
      have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · intro k hdk hkp hk
      by_cases heq : k = d
      · subst heq
        exact hdiv (by simp [Nat.dvd_iff_mod_eq_zero.mp hk])
      · exact ih (d + 1) (by omega) h k (by omega) hkp hk

theorem isPrimeBool_sound {p : ℕ} (h : isPrimeBool p = true) : p.Prime := by
  unfold isPrimeBool at h
  split_ifs at h with hlt
  have h2 : 2 ≤ p := by omega
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun k hk2 hkp hk_dvd => ?_⟩
  have hall := isPrimeAux_sound p 2 p le_rfl h
  by_cases hsq : k * k ≤ p
  · exact hall k hk2 hsq hk_dvd
  · obtain ⟨q, hq⟩ := hk_dvd
    have hq2 : 2 ≤ q := by
      by_contra hq1
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hq_sq : q * q ≤ p := by nlinarith
    exact hall q hq2 hq_sq ⟨k, by linarith⟩

noncomputable def polyOf (m : ℕ) : List ℕ → (ZMod m)[X]
  | [] => 0
  | a :: l => C (a : ZMod m) + X * polyOf m l

noncomputable def polyOfInt : List ℕ → ℤ[X]
  | [] => 0
  | a :: l => C (a : ℤ) + X * polyOfInt l

theorem polyOfInt_map (m : ℕ) (l : List ℕ) :
    (polyOfInt l).map (red m) = polyOf m l := by
  induction l with
  | nil => simp [polyOfInt, polyOf]
  | cons a l ih => simp [polyOfInt, polyOf, red, ih]

theorem coeff_polyOf (m : ℕ) (l : List ℕ) (k : ℕ) :
    (polyOf m l).coeff k = ((l.getD k 0 : ℕ) : ZMod m) := by
  induction l generalizing k with
  | nil => simp [polyOf]
  | cons a l ih =>
    cases k with
    | zero => simp [polyOf]
    | succ k => simp [polyOf, coeff_X_mul, ih]

theorem coeff_polyOfInt (l : List ℕ) (k : ℕ) :
    (polyOfInt l).coeff k = (l.getD k 0 : ℤ) := by
  induction l generalizing k with
  | nil => simp [polyOfInt]
  | cons a l ih =>
    cases k with
    | zero => simp [polyOfInt]
    | succ k => simp [polyOfInt, coeff_X_mul, ih]

theorem polyOfInt_monic {l : List ℕ} (hne : l ≠ []) (hlast : l.getLast hne = 1) :
    (polyOfInt l).Monic := by
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hne
  have hdeg : (polyOfInt l).natDegree = l.length - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      rw [coeff_polyOfInt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]
      simp
    · rw [coeff_polyOfInt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
      have : l[l.length - 1] = l.getLast hne := (List.getLast_eq_getElem hne).symm
      rw [this, hlast]
      simp
  rw [Monic, leadingCoeff, hdeg, coeff_polyOfInt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega), Option.getD_some]
  have : l[l.length - 1] = l.getLast hne := (List.getLast_eq_getElem hne).symm
  rw [this, hlast]
  simp

private theorem getLastD_eq_getLast {α : Type*} {l : List α} (h : l ≠ []) (d : α) :
    l.getLastD d = l.getLast h := by
  cases l with
  | nil => exact absurd rfl h
  | cons x t => simp [List.getLastD]

def powModGo (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e == 0 then acc % m
    else if e % 2 == 1 then
      powModGo m fuel ((b * b) % m) (e / 2) ((acc * b) % m)
    else
      powModGo m fuel ((b * b) % m) (e / 2) acc

def powModNat (a e m : ℕ) : ℕ :=
  if m == 0 then 0 else powModGo m e (a % m) e 1

private theorem powModGo_sound (m fuel b e acc : ℕ) (he : e < 2 ^ fuel) :
    (powModGo m fuel b e acc : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModGo, ZMod.natCast_mod]
  | succ fuel ih =>
    unfold powModGo
    split_ifs with he0 hodd
    · have : e = 0 := by simpa using he0
      subst this
      simp [ZMod.natCast_mod]
    · have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      rw [ih _ _ _ hdiv]
      have hrem : e % 2 = 1 := by simpa using hodd
      have heq : e = 2 * (e / 2) + 1 := by omega
      push_cast [ZMod.natCast_mod]
      conv_rhs => rw [heq, pow_succ, pow_mul, sq]
      ring
    · have hdiv : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      rw [ih _ _ _ hdiv]
      have hrem : e % 2 = 0 := by
        have : e % 2 < 2 := Nat.mod_lt _ (by omega)
        have hne : e % 2 ≠ 1 := by simpa using hodd
        omega
      have heq : e = 2 * (e / 2) := by omega
      push_cast [ZMod.natCast_mod]
      conv_rhs => rw [heq, pow_mul, sq]

theorem powModNat_sound (a e m : ℕ) (hm : m ≠ 0) :
    (powModNat a e m : ZMod m) = (a : ZMod m) ^ e := by
  unfold powModNat
  simp [hm, powModGo_sound m e (a % m) e 1 (Nat.lt_two_pow_self), ZMod.natCast_mod]

def invMod (p a : ℕ) : ℕ := powModNat a (p - 2) p

theorem invMod_mul {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    (invMod p a : ZMod p) * (a : ZMod p) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  rw [invMod, powModNat_sound a (p - 2) p hp.out.ne_zero]
  have h1 : (a : ZMod p) ^ (p - 2) * (a : ZMod p) = (a : ZMod p) ^ (p - 1) := by
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
  rw [h1, ZMod.pow_card_sub_one_eq_one ha]

def polyTrim (m : ℕ) (a : List ℕ) : List ℕ :=
  (a.reverse.dropWhile (fun x => x % m == 0)).reverse.map (· % m)

theorem polyOf_trim (m : ℕ) (a : List ℕ) : polyOf m (polyTrim m a) = polyOf m a := by
  have hmap : ∀ l : List ℕ, polyOf m (l.map (· % m)) = polyOf m l := by
    intro l; induction l with
    | nil => simp [polyOf]
    | cons x l ih => simp [polyOf, ih, ZMod.natCast_mod]
  have hdrop : ∀ r : List ℕ, polyOf m (r.dropWhile (fun x => x % m == 0)).reverse =
      polyOf m r.reverse := by
    intro r; induction r with
    | nil => simp [polyOf]
    | cons x r ih =>
      simp only [List.dropWhile_cons]
      split_ifs with hx
      · rw [ih, List.reverse_cons]
        have hx0 : (x : ZMod m) = 0 := by
          rw [← ZMod.natCast_mod]; simp [by simpa using hx]
        have happ : ∀ u : List ℕ, polyOf m (u ++ [x]) = polyOf m u := by
          intro u; induction u with
          | nil => simp [polyOf, hx0]
          | cons y u ihu => simp [polyOf, ihu]
        exact (happ r.reverse).symm
      · rfl
  unfold polyTrim
  rw [hmap, hdrop, List.reverse_reverse]

def polySub (m : ℕ) : List ℕ → List ℕ → List ℕ
  | [], b => b.map (fun y => (m - y % m) % m)
  | a, [] => a.map (· % m)
  | x :: a, y :: b => ((x % m + m - y % m) % m) :: polySub m a b

private theorem zmod_sub_nat {m : ℕ} (hm : m ≠ 0) (x y : ℕ) :
    (((x % m + m - y % m) % m : ℕ) : ZMod m) = (x : ZMod m) - (y : ZMod m) := by
  have hy : y % m ≤ m := le_of_lt (Nat.mod_lt y (Nat.pos_of_ne_zero hm))
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    add_zero, ZMod.natCast_mod, ZMod.natCast_mod]

theorem polyOf_sub {m : ℕ} (hm : m ≠ 0) (a b : List ℕ) :
    polyOf m (polySub m a b) = polyOf m a - polyOf m b := by
  have hmap : ∀ l : List ℕ, polyOf m (l.map (· % m)) = polyOf m l := by
    intro l; induction l with
    | nil => simp [polyOf]
    | cons x l ih => simp [polyOf, ih, ZMod.natCast_mod]
  have hneg : ∀ l : List ℕ, polyOf m (l.map (fun y => (m - y % m) % m)) = -polyOf m l := by
    intro l; induction l with
    | nil => simp [polyOf]
    | cons y l ih =>
      simp only [List.map_cons, polyOf, ih]
      have h0 := zmod_sub_nat hm 0 y
      simp only [Nat.zero_mod, zero_add, Nat.cast_zero, zero_sub] at h0
      rw [h0, map_neg]
      ring
  induction a generalizing b with
  | nil => simp [polySub, polyOf, hneg]
  | cons x a ih =>
    cases b with
    | nil => simp [polySub, polyOf, hmap]
    | cons y b =>
      simp only [polySub, polyOf, ih, zmod_sub_nat hm, map_sub]
      ring

def polyScale (m c : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => (c * x) % m)

theorem polyOf_scale (m c : ℕ) (a : List ℕ) :
    polyOf m (polyScale m c a) = C (c : ZMod m) * polyOf m a := by
  induction a with
  | nil => simp [polyScale, polyOf]
  | cons x a ih =>
    simp only [polyScale, List.map_cons, polyOf, ZMod.natCast_mod, Nat.cast_mul, map_mul] at ih ⊢
    rw [ih]
    ring

def polyShift (k : ℕ) (a : List ℕ) : List ℕ :=
  List.replicate k 0 ++ a

theorem polyOf_shift (m k : ℕ) (a : List ℕ) :
    polyOf m (polyShift k a) = X ^ k * polyOf m a := by
  induction k with
  | zero => simp [polyShift]
  | succ k ih =>
    simp only [polyShift, List.replicate_succ, List.cons_append, polyOf, Nat.cast_zero,
      map_zero, zero_add] at ih ⊢
    rw [ih, pow_succ']
    ring

def polyModStep (p : ℕ) (inv : ℕ) (b : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, a => polyTrim p a
  | fuel + 1, a =>
    let a := polyTrim p a
    if a.length < b.length then a
    else
      let c := (a.getLastD 0 * inv) % p
      let sh := a.length - b.length
      polyModStep p inv b fuel (polySub p a (polyShift sh (polyScale p c b)))

def polyMod (p : ℕ) (a b : List ℕ) : List ℕ :=
  let a := polyTrim p a
  let b := polyTrim p b
  if b.isEmpty then a
  else
    let inv := invMod p (b.getLastD 0)
    polyModStep p inv b (a.length + 1) a

theorem polyModStep_dvd {p : ℕ} (hp : p ≠ 0) (inv : ℕ) (b : List ℕ) (fuel : ℕ) (a : List ℕ) :
    polyOf p b ∣ polyOf p a - polyOf p (polyModStep p inv b fuel a) := by
  induction fuel generalizing a with
  | zero => simp [polyModStep, polyOf_trim]
  | succ fuel ih =>
    unfold polyModStep
    dsimp only
    split_ifs with hlt
    · simp [polyOf_trim]
    · set a' := polyTrim p a
      set c := (a'.getLastD 0 * inv) % p
      set sh := a'.length - b.length
      set nxt := polySub p a' (polyShift sh (polyScale p c b))
      have h1 := ih nxt
      have h2 : polyOf p a - polyOf p nxt =
          (X ^ sh * C (c : ZMod p)) * polyOf p b := by
        rw [show nxt = polySub p a' (polyShift sh (polyScale p c b)) from rfl,
          polyOf_sub hp, polyOf_trim, polyOf_shift, polyOf_scale]
        ring
      have h3 : polyOf p a - polyOf p (polyModStep p inv b fuel nxt) =
          (polyOf p a - polyOf p nxt) + (polyOf p nxt - polyOf p (polyModStep p inv b fuel nxt)) := by
        ring
      rw [h3, h2]
      exact dvd_add (dvd_mul_left _ _) h1

theorem polyMod_dvd {p : ℕ} (hp : p ≠ 0) (a b : List ℕ) :
    polyOf p b ∣ polyOf p a - polyOf p (polyMod p a b) := by
  unfold polyMod
  dsimp only
  split_ifs with he
  · simp [polyOf_trim]
  · have h := polyModStep_dvd hp (invMod p ((polyTrim p b).getLastD 0))
      (polyTrim p b) ((polyTrim p a).length + 1) (polyTrim p a)
    simpa only [polyOf_trim] using h

def polyGcdAux (p : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, a, _ => polyTrim p a
  | fuel + 1, a, b =>
    let b := polyTrim p b
    if b.isEmpty then polyTrim p a
    else polyGcdAux p fuel b (polyMod p a b)

def polyCoprime (p : ℕ) (a b : List ℕ) : Bool :=
  let a := polyTrim p a
  let b := polyTrim p b
  let g := polyGcdAux p (b.length + 2) a b
  match g with
  | [c] => c % p != 0
  | _ => false

private theorem polyGcdAux_dvd {p : ℕ} (hp : p ≠ 0) (fuel : ℕ) (a b : List ℕ) (w : (ZMod p)[X])
    (ha : w ∣ polyOf p a) (hb : w ∣ polyOf p b) :
    w ∣ polyOf p (polyGcdAux p fuel a b) := by
  induction fuel generalizing a b with
  | zero => simpa [polyGcdAux, polyOf_trim] using ha
  | succ fuel ih =>
    unfold polyGcdAux
    dsimp only
    split_ifs with he
    · simpa [polyOf_trim] using ha
    · apply ih
      · simpa [polyOf_trim] using hb
      · have hb' : w ∣ polyOf p (polyTrim p b) := by rwa [polyOf_trim]
        have hmod := polyMod_dvd hp a (polyTrim p b)
        have hsub : w ∣ polyOf p a - polyOf p (polyMod p a (polyTrim p b)) := hb'.trans hmod
        have heq : polyOf p (polyMod p a (polyTrim p b)) =
            polyOf p a - (polyOf p a - polyOf p (polyMod p a (polyTrim p b))) := by ring
        rw [heq]
        exact dvd_sub ha hsub

theorem polyCoprime_sound {p : ℕ} [hp : Fact p.Prime] {a b : List ℕ}
    (h : polyCoprime p a b = true) :
    IsCoprime (polyOf p a) (polyOf p b) := by
  unfold polyCoprime at h
  dsimp only at h
  set g := polyGcdAux p ((polyTrim p b).length + 2) (polyTrim p a) (polyTrim p b)
  cases hg : g with
  | nil => rw [hg] at h; simp at h
  | cons c t =>
    cases t with
    | nil =>
      rw [hg] at h
      have hc0 : c % p ≠ 0 := by simpa using h
      have hc_ne : (c : ZMod p) ≠ 0 := by
        intro hz
        exact hc0 (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff c p).mp hz))
      have hunit_c : IsUnit (polyOf p [c]) := by
        simp only [polyOf, mul_zero, add_zero]
        exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne)
      apply EuclideanDomain.isCoprime_of_dvd
      · intro ⟨ha0, hb0⟩
        have h0 : (0 : (ZMod p)[X]) ∣ polyOf p g :=
          polyGcdAux_dvd hp.out.ne_zero ((polyTrim p b).length + 2) (polyTrim p a) (polyTrim p b) 0
            (by rw [polyOf_trim, ha0]) (by rw [polyOf_trim, hb0])
        rw [hg] at h0
        exact hunit_c.ne_zero (zero_dvd_iff.mp h0)
      · intro w hwnu _ hwa hwb
        have hwg : w ∣ polyOf p g :=
          polyGcdAux_dvd hp.out.ne_zero ((polyTrim p b).length + 2) (polyTrim p a) (polyTrim p b) w
            (by rwa [polyOf_trim]) (by rwa [polyOf_trim])
        rw [hg] at hwg
        exact hwnu (isUnit_of_dvd_unit hwg hunit_c)
    | cons _ _ => rw [hg] at h; simp at h

/-! #### Fast O(p * deg) Horner no-root test for k = 1 -/

def evalHorner (p x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => (a + x * evalHorner p x l) % p

theorem evalHorner_sound (p x : ℕ) (l : List ℕ) :
    (evalHorner p x l : ZMod p) = (polyOf p l).eval (x : ZMod p) := by
  induction l with
  | nil => simp [evalHorner, polyOf]
  | cons a l ih =>
    simp [evalHorner, polyOf, ZMod.natCast_mod, ih]

def noRootGo (p : ℕ) (f : List ℕ) : ℕ → Bool
  | 0 => true
  | x + 1 => evalHorner p x f != 0 && noRootGo p f x

def noRootBool (p : ℕ) (f : List ℕ) : Bool := noRootGo p f p

private theorem noRootGo_sound (p : ℕ) (f : List ℕ) (n : ℕ)
    (h : noRootGo p f n = true) (x : ℕ) (hx : x < n) :
    evalHorner p x f ≠ 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [noRootGo, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    by_cases hxn : x = n
    · subst hxn; exact h.1
    · exact ih h.2 (by omega)

theorem noRootBool_sound {p : ℕ} [hp : Fact p.Prime] {f : List ℕ}
    (h : noRootBool p f = true) :
    IsCoprime (polyOf p f) (X ^ (p ^ 1) - X) := by
  rw [pow_one]
  apply EuclideanDomain.isCoprime_of_dvd
  · intro ⟨hf0, _⟩
    have h0 := noRootGo_sound p f p h 0 hp.out.pos
    have hev := evalHorner_sound p 0 f
    rw [hf0, eval_zero] at hev
    have hlt : evalHorner p 0 f < p := by
      cases f with
      | nil => exact hp.out.pos
      | cons a l => exact Nat.mod_lt _ hp.out.pos
    have hval := congrArg ZMod.val hev
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    exact h0 hval
  · intro w hwnu _ hwf hwx
    obtain ⟨u, _, hu_irred, huw⟩ := exists_monic_irreducible_factor w hwnu
    have huf : u ∣ polyOf p f := huw.trans hwf
    have hux : u ∣ X ^ p - X := huw.trans hwx
    have hc : Nat.card (ZMod p) = p := Nat.card_zmod p
    have hd1 : u.natDegree ∣ 1 := by
      have := hu_irred.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
        (n := 1) (by simpa [hc] using hux)
      exact this
    have hu_deg : u.natDegree = 1 := Nat.eq_one_of_dvd_one hd1
    let r : ZMod p := -(u.coeff 0) / u.leadingCoeff
    have hu_root : u.eval r = 0 := by
      have h1 := eq_X_add_C_of_natDegree_le_one (le_of_eq hu_deg)
      have hlc : u.leadingCoeff = u.coeff 1 := by rw [leadingCoeff, hu_deg]
      have hlc_ne : u.coeff 1 ≠ 0 := by rw [← hlc]; exact leadingCoeff_ne_zero.mpr hu_irred.ne_zero
      rw [h1, eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [r, hlc]
      field_simp [hlc_ne]
      ring
    obtain ⟨t, ht⟩ := huf
    have hf_root : (polyOf p f).eval r = 0 := by
      rw [ht, eval_mul, hu_root, zero_mul]
    have hne := noRootGo_sound p f p h r.val (ZMod.val_lt r)
    have hev := evalHorner_sound p r.val f
    rw [ZMod.natCast_zmod_val, hf_root] at hev
    have hlt : evalHorner p r.val f < p := by
      cases f with
      | nil => exact hp.out.pos
      | cons a l => exact Nat.mod_lt _ hp.out.pos
    have hval := congrArg ZMod.val hev
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    exact hne hval

/-! #### Kronecker-packed polynomial congruence & Frobenius witness checker (for k >= 2) -/

def KBASE : ℕ := 4294967296

noncomputable def natPoly : List ℕ → ℕ[X]
  | [] => 0
  | a :: l => C a + X * natPoly l

def hornerNat (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => a + b * hornerNat b l

def listSum : List ℕ → ℕ
  | [] => 0
  | a :: l => a + listSum l

private theorem natPoly_eval (b : ℕ) (l : List ℕ) : (natPoly l).eval b = hornerNat b l := by
  induction l with
  | nil => simp [natPoly, hornerNat]
  | cons a l ih => simp [natPoly, hornerNat, ih]

private theorem natPoly_eval_one (l : List ℕ) : (natPoly l).eval 1 = listSum l := by
  induction l with
  | nil => simp [natPoly, listSum]
  | cons a l ih => simp [natPoly, listSum, ih]

private theorem natPoly_map (p : ℕ) (l : List ℕ) :
    (natPoly l).map (Nat.castRingHom (ZMod p)) = polyOf p l := by
  induction l with
  | nil => simp [natPoly, polyOf]
  | cons a l ih => simp [natPoly, polyOf, ih]

private def digit (b : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x % b
  | i + 1, x => digit b i (x / b)

private theorem eval_split (x : ℕ) (P : ℕ[X]) : P.eval x = x * P.divX.eval x + P.coeff 0 := by
  simpa using congrArg (Polynomial.eval x) (X_mul_divX_add P).symm

private theorem digit_eq (P : ℕ[X]) (b : ℕ) (hb : 0 < b) (h : P.eval 1 < b) (i : ℕ) :
    digit b i (P.eval b) = P.coeff i := by
  induction i generalizing P with
  | zero =>
    have h0 := eval_split 1 P
    simp only [one_mul] at h0
    have hlt : P.coeff 0 < b := by omega
    rw [digit, eval_split b P, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
  | succ i ih =>
    have h0 := eval_split 1 P
    simp only [one_mul] at h0
    have hl : P.divX.eval 1 < b := by omega
    have hc : P.coeff 0 < b := by omega
    have he : P.eval b / b = P.divX.eval b := by
      rw [eval_split b P, Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hc, zero_add]
    rw [digit, he, ih P.divX hl, coeff_divX]

def sameMod (p b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, z => a == z
  | k + 1, a, z => (a % b) % p == (z % b) % p && sameMod p b k (a / b) (z / b)

private theorem sameMod_sound (p b k a z : ℕ) (h : sameMod p b k a z = true) (i : ℕ) :
    digit b i a % p = digit b i z % p := by
  induction k generalizing a z i with
  | zero =>
    have he : a = z := by simpa [sameMod] using h
    rw [he]
  | succ k ih =>
    simp only [sameMod, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih _ _ h.2 i

private theorem pack_poly_eq {p : ℕ} (P Q : ℕ[X]) (k : ℕ)
    (hP : P.eval 1 < KBASE) (hQ : Q.eval 1 < KBASE)
    (hs : sameMod p KBASE k (P.eval KBASE) (Q.eval KBASE) = true) :
    P.map (Nat.castRingHom (ZMod p)) = Q.map (Nat.castRingHom (ZMod p)) := by
  ext i
  simp only [coeff_map, eq_natCast]
  have hb : 0 < KBASE := by decide
  have hd := sameMod_sound p KBASE k (P.eval KBASE) (Q.eval KBASE) hs i
  rw [digit_eq P KBASE hb hP i, digit_eq Q KBASE hb hQ i] at hd
  rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (Q.coeff i), hd]

def mulModOK (p : ℕ) (f a b q r : List ℕ) : Bool :=
  let sL := listSum a * listSum b
  let sR := listSum q * listSum f + listSum r
  let len := max (a.length + b.length) (max (q.length + f.length) r.length) + 1
  sL < KBASE && sR < KBASE &&
  sameMod p KBASE len
    (hornerNat KBASE a * hornerNat KBASE b)
    (hornerNat KBASE q * hornerNat KBASE f + hornerNat KBASE r)

theorem mulModOK_sound {p : ℕ} {f a b q r : List ℕ} (h : mulModOK p f a b q r = true) :
    polyOf p f ∣ polyOf p a * polyOf p b - polyOf p r := by
  simp only [mulModOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hL, hR⟩, hs⟩ := h
  have heq := pack_poly_eq (p := p) (natPoly a * natPoly b) (natPoly q * natPoly f + natPoly r)
    (max (a.length + b.length) (max (q.length + f.length) r.length) + 1)
    (by simp [eval_mul, natPoly_eval_one]; exact hL)
    (by simp [eval_add, eval_mul, natPoly_eval_one]; exact hR)
    (by simpa [eval_add, eval_mul, natPoly_eval] using hs)
  simp only [Polynomial.map_add, Polynomial.map_mul, natPoly_map] at heq
  exact ⟨polyOf p q, by linear_combination heq⟩

def bezoutOK (p : ℕ) (f r u v : List ℕ) : Bool :=
  let sL := listSum u * listSum f + listSum v * listSum r
  let sR := 1 + listSum v
  let len := max (u.length + f.length) (max (v.length + r.length) (v.length + 2)) + 1
  sL < KBASE && sR < KBASE &&
  sameMod p KBASE len
    (hornerNat KBASE u * hornerNat KBASE f + hornerNat KBASE v * hornerNat KBASE r)
    (1 + KBASE * hornerNat KBASE v)

theorem bezoutOK_sound {p : ℕ} {f r u v : List ℕ} (h : bezoutOK p f r u v = true) :
    IsCoprime (polyOf p f) (polyOf p r - X) := by
  simp only [bezoutOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hL, hR⟩, hs⟩ := h
  have heq := pack_poly_eq (p := p) (natPoly u * natPoly f + natPoly v * natPoly r)
    (1 + X * natPoly v)
    (max (u.length + f.length) (max (v.length + r.length) (v.length + 2)) + 1)
    (by simp [eval_add, eval_mul, natPoly_eval_one]; exact hL)
    (by simp [eval_add, eval_mul, natPoly_eval_one]; exact hR)
    (by simpa [eval_add, eval_mul, natPoly_eval] using hs)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, map_X, natPoly_map] at heq
  refine ⟨polyOf p u, polyOf p v, ?_⟩
  linear_combination heq

inductive FrobStep where
  | sq (q r : List ℕ)
  | mb (q r : List ℕ)

def runSteps (p : ℕ) (f base : List ℕ) : List FrobStep → ℕ → List ℕ → Option (ℕ × List ℕ)
  | [], exp, cur => some (exp, cur)
  | .sq q r :: rest, exp, cur =>
    if mulModOK p f cur cur q r then runSteps p f base rest (2 * exp) r else none
  | .mb q r :: rest, exp, cur =>
    if mulModOK p f cur base q r then runSteps p f base rest (exp + 1) r else none

private theorem runSteps_sound {p : ℕ} {f base : List ℕ} (steps : List FrobStep)
    (exp : ℕ) (cur : List ℕ) (exp' : ℕ) (cur' : List ℕ)
    (hcur : polyOf p f ∣ polyOf p base ^ exp - polyOf p cur)
    (hrun : runSteps p f base steps exp cur = some (exp', cur')) :
    polyOf p f ∣ polyOf p base ^ exp' - polyOf p cur' := by
  induction steps generalizing exp cur with
  | nil =>
    simp only [runSteps, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    exact hcur
  | cons st rest ih =>
    cases st with
    | sq q r =>
      simp only [runSteps] at hrun
      split_ifs at hrun with hok
      have hmul := mulModOK_sound hok
      have h2 : polyOf p f ∣ polyOf p base ^ (2 * exp) - polyOf p r := by
        have hsq := hcur.trans (sub_dvd_pow_sub_pow _ _ 2)
        have hsplit : polyOf p base ^ (2 * exp) - polyOf p r =
            ((polyOf p base ^ exp) ^ 2 - polyOf p cur ^ 2) +
            (polyOf p cur * polyOf p cur - polyOf p r) := by
          rw [mul_comm 2 exp, pow_mul, sq]; ring
        rw [hsplit]
        exact dvd_add hsq hmul
      exact ih (2 * exp) r h2 hrun
    | mb q r =>
      simp only [runSteps] at hrun
      split_ifs at hrun with hok
      have hmul := mulModOK_sound hok
      have h1 : polyOf p f ∣ polyOf p base ^ (exp + 1) - polyOf p r := by
        have hsplit : polyOf p base ^ (exp + 1) - polyOf p r =
            (polyOf p base ^ exp - polyOf p cur) * polyOf p base +
            (polyOf p cur * polyOf p base - polyOf p r) := by
          rw [pow_succ]; ring
        rw [hsplit]
        exact dvd_add (dvd_mul_of_dvd_left hcur _) hmul
      exact ih (exp + 1) r h1 hrun

def checkChains (p : ℕ) (f : List ℕ) (cur : List ℕ) (k : ℕ) :
    List (List FrobStep × Option (List ℕ × List ℕ)) → List ℕ → Bool
  | [], _ => true
  | (steps, bez) :: rest, ks =>
    match runSteps p f cur steps 0 [1] with
    | none => false
    | some (exp, nxt) =>
      exp == p &&
      (match bez with
       | none => !(ks.contains k)
       | some (u, v) => bezoutOK p f nxt u v) &&
      checkChains p f nxt (k + 1) rest ks

private theorem checkChains_sound {p : ℕ} {f : List ℕ}
    (chains : List (List FrobStep × Option (List ℕ × List ℕ)))
    (cur : List ℕ) (k0 : ℕ) (ks : List ℕ)
    (hcur : polyOf p f ∣ X ^ (p ^ (k0 - 1)) - polyOf p cur)
    (hk0 : 1 ≤ k0)
    (hchk : checkChains p f cur k0 chains ks = true) :
    ∀ k ∈ ks, k0 ≤ k → k < k0 + chains.length → IsCoprime (polyOf p f) (X ^ (p ^ k) - X) := by
  induction chains generalizing cur k0 with
  | nil => intro k _ hge hlt; simp at hlt; omega
  | cons ch rest ih =>
    rcases ch with ⟨steps, bez⟩
    simp only [checkChains] at hchk
    cases hrun : runSteps p f cur steps 0 [1] with
    | none => rw [hrun] at hchk; simp at hchk
    | some res =>
      rcases res with ⟨exp, nxt⟩
      rw [hrun] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨hexp, hbez⟩, hrest⟩ := hchk
      rw [hexp] at hrun
      have hstep := runSteps_sound steps 0 [1] p nxt (by simp [polyOf]) hrun
      have hnxt : polyOf p f ∣ X ^ (p ^ k0) - polyOf p nxt := by
        have hpow := hcur.trans (sub_dvd_pow_sub_pow _ _ p)
        have hsplit : X ^ (p ^ k0) - polyOf p nxt =
            ((X ^ (p ^ (k0 - 1))) ^ p - polyOf p cur ^ p) +
            (polyOf p cur ^ p - polyOf p nxt) := by
          have hk_eq : k0 = (k0 - 1) + 1 := by omega
          conv_lhs => rw [hk_eq, pow_succ, pow_mul]
          ring
        rw [hsplit]
        exact dvd_add hpow hstep
      intro k hk hge hlt
      by_cases hkeq : k = k0
      · subst hkeq
        cases bez with
        | none =>
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hbez
          exact False.elim (hbez hk)
        | some uv =>
          have hcop := bezoutOK_sound hbez
          obtain ⟨u, v, huv⟩ := hcop
          obtain ⟨w, hw⟩ := hnxt
          refine ⟨u - v * w, v, ?_⟩
          linear_combination huv + v * hw
      · apply ih nxt (k0 + 1) (by simpa using hnxt) (by omega) hrest k hk (by omega)
        simp only [List.length_cons] at hlt
        omega

/-! ### Section 5: Exact Apery coefficients and fast mod-(p^2, M) evaluators -/

def apB (n k : ℕ) : ℕ := n.choose k * (n + k).choose k
def apNext (n k b : ℕ) : ℕ := b * (n - k) * (n + k + 1) / (k + 1) ^ 2

theorem apNext_eq (n k : ℕ) : apNext n k (apB n k) = apB n (k + 1) := by
  have eq : apB n (k + 1) * (k + 1) ^ 2 = apB n k * (n - k) * (n + k + 1) := by
    unfold apB
    calc
      _ = (n.choose (k + 1) * (k + 1)) * ((n + k + 1).choose (k + 1) * (k + 1)) := by
        rw [show n + (k + 1) = n + k + 1 by omega]; ring
      _ = _ := by rw [Nat.choose_succ_right_eq, ← Nat.add_one_mul_choose_eq]; ring
  rw [apNext, ← eq, Nat.mul_div_cancel _ (by positivity)]

def apCoeffsGo (n m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | l + 1, k, b => ((b % m) ^ 2 % m) :: apCoeffsGo n m l (k + 1) (apNext n k b)

def apCoeffs (n m : ℕ) : List ℕ := apCoeffsGo n m (n + 1) 0 1

private theorem apCoeffsGo_len (n m l k b : ℕ) : (apCoeffsGo n m l k b).length = l := by
  induction l generalizing k b with
  | zero => rfl
  | succ l ih => simp [apCoeffsGo, ih]

private theorem apCoeffsGo_getD (n m l k j : ℕ) (hj : j < l) :
    (apCoeffsGo n m l k (apB n k)).getD j 0 = (apB n (k + j) % m) ^ 2 % m := by
  induction l generalizing k j with
  | zero => omega
  | succ l ih =>
    cases j with
    | zero => simp [apCoeffsGo]
    | succ j =>
      simp only [apCoeffsGo, List.getD_cons_succ, apNext_eq]
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (k + 1) j (by omega)

theorem polyOf_apCoeffs (n m : ℕ) : polyOf m (apCoeffs n m) = ap (ZMod m) n := by
  ext j
  rw [coeff_polyOf, ap_coeff, apCoeffs]
  by_cases hj : j ≤ n
  · have h := apCoeffsGo_getD n m (n + 1) 0 j (by omega)
    have hb0 : apB n 0 = 1 := by simp [apB]
    rw [hb0, Nat.zero_add] at h
    rw [h]
    simp [apB, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_mul]
  · rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [apCoeffsGo_len]; omega)]
    simp [Nat.choose_eq_zero_of_lt (show n < j by omega)]

/-! #### Fast pure-scalar evaluator for q = 1 (M = [m0, 1] = X + m0) -/

def apEval1Go (n m r0 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | l + 1, k, b, xp, acc =>
    let c := (b % m) ^ 2 % m
    apEval1Go n m r0 l (k + 1) (apNext n k b) ((xp * r0) % m) ((acc + c * xp) % m)

def apEval1P2 (n p m0 : ℕ) : ℕ :=
  let m := p ^ 2
  let r0 := (m - m0 % m) % m
  apEval1Go n m r0 (n + 1) 0 1 1 0

private theorem apEval1Go_eq (n m r0 l k xp acc : ℕ) :
    (apEval1Go n m r0 l k (apB n k) xp acc : ZMod m) =
    (acc : ZMod m) + (xp : ZMod m) *
      ∑ j ∈ Finset.range l, ((apB n (k + j) : ZMod m) ^ 2) * (r0 : ZMod m) ^ j := by
  induction l generalizing k xp acc with
  | zero => simp [apEval1Go]
  | succ l ih =>
    unfold apEval1Go
    dsimp only
    rw [apNext_eq, ih (k + 1) ((xp * r0) % m) ((acc + (apB n k % m) ^ 2 % m * xp) % m)]
    rw [Finset.sum_range_succ']
    push_cast [ZMod.natCast_mod]
    have hsum1 : ∑ j ∈ Finset.range l, (apB n (k + 1 + j) : ZMod m) ^ 2 * (r0 : ZMod m) ^ j =
        ∑ j ∈ Finset.range l, (apB n (k + (j + 1)) : ZMod m) ^ 2 * (r0 : ZMod m) ^ j := by
      apply Finset.sum_congr rfl; intro j _; rw [show k + 1 + j = k + (j + 1) by omega]
    have hsum2 : ∑ j ∈ Finset.range l, (apB n (k + (j + 1)) : ZMod m) ^ 2 * (r0 : ZMod m) ^ (j + 1) =
        (r0 : ZMod m) * ∑ j ∈ Finset.range l, (apB n (k + (j + 1)) : ZMod m) ^ 2 * (r0 : ZMod m) ^ j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [pow_succ']; ring
    rw [hsum1, hsum2, Nat.add_zero, pow_zero, mul_one]
    ring

theorem apEval1P2_dvd (n : ℕ) {p : ℕ} (hp : p ≠ 0) (m0 : ℕ) :
    polyOf (p ^ 2) [m0, 1] ∣ ap (ZMod (p ^ 2)) n - C (apEval1P2 n p m0 : ZMod (p ^ 2)) := by
  have hm : p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  set m := p ^ 2
  set r0 := (m - m0 % m) % m
  have hr0 : (r0 : ZMod m) = -(m0 : ZMod m) := by
    have h := zmod_sub_nat hm 0 m0
    simpa [r0] using h
  have hpoly : polyOf m [m0, 1] = X - C (r0 : ZMod m) := by
    simp only [polyOf, mul_zero, add_zero, Nat.cast_one, map_one, mul_one, hr0, map_neg]
    ring
  rw [hpoly, dvd_iff_isRoot, IsRoot, eval_sub, eval_C]
  have hev : (ap (ZMod m) n).eval (r0 : ZMod m) = (apEval1P2 n p m0 : ZMod m) := by
    have h1 := apEval1Go_eq n m r0 (n + 1) 0 1 0
    have hb0 : apB n 0 = 1 := by simp [apB]
    rw [hb0] at h1
    simp only [apEval1P2, m, r0, Nat.cast_zero, Nat.cast_one, zero_add, one_mul] at h1 ⊢
    rw [h1, ap, eval_finsetSum]
    apply Finset.sum_congr rfl
    intro j _
    simp [eval_monomial, apB, Nat.cast_mul]
  rw [hev, sub_self]

/-! #### Fast pure-2-scalar evaluator for q = 2 (M = [m0, m1, 1]) -/

def apEval2Go (n m m0 m1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, _, a0, a1 => (a0, a1)
  | l + 1, k, b, x0, x1, a0, a1 =>
    let c := (b % m) ^ 2 % m
    let a0' := (a0 + c * x0) % m
    let a1' := (a1 + c * x1) % m
    let x0' := (m - (x1 * m0) % m) % m
    let x1' := (x0 % m + m - (x1 * m1) % m) % m
    apEval2Go n m m0 m1 l (k + 1) (apNext n k b) x0' x1' a0' a1'

def apEval2P2 (n p m0 m1 : ℕ) : List ℕ :=
  let res := apEval2Go n (p ^ 2) m0 m1 (n + 1) 0 1 1 0 0 0
  [res.1, res.2]

private theorem apEval2Go_dvd (n : ℕ) {m : ℕ} (hm : m ≠ 0) (m0 m1 l k x0 x1 a0 a1 : ℕ)
    (hx : polyOf m [m0, m1, 1] ∣ X ^ k - polyOf m [x0, x1]) :
    let res := apEval2Go n m m0 m1 l k (apB n k) x0 x1 a0 a1
    polyOf m [m0, m1, 1] ∣
      (polyOf m [a0, a1] + ∑ j ∈ Finset.range l, monomial (k + j) ((apB n (k + j) : ZMod m) ^ 2)) -
      polyOf m [res.1, res.2] := by
  induction l generalizing k x0 x1 a0 a1 with
  | zero => simp [apEval2Go]
  | succ l ih =>
    dsimp only [apEval2Go]
    set c := (apB n k % m) ^ 2 % m
    set a0' := (a0 + c * x0) % m
    set a1' := (a1 + c * x1) % m
    set x0' := (m - (x1 * m0) % m) % m
    set x1' := (x0 % m + m - (x1 * m1) % m) % m
    have hx_step : polyOf m [m0, m1, 1] ∣ X * polyOf m [x0, x1] - polyOf m [x0', x1'] := by
      refine ⟨C (x1 : ZMod m), ?_⟩
      have h0 : (x0' : ZMod m) = -(x1 : ZMod m) * (m0 : ZMod m) := by
        have := zmod_sub_nat hm 0 (x1 * m0)
        simpa [x0', Nat.cast_mul, ZMod.natCast_mod] using this
      have h1 : (x1' : ZMod m) = (x0 : ZMod m) - (x1 : ZMod m) * (m1 : ZMod m) := by
        have := zmod_sub_nat hm x0 (x1 * m1)
        simpa [x1', Nat.cast_mul, ZMod.natCast_mod] using this
      simp only [polyOf, mul_zero, add_zero, Nat.cast_one, map_one, mul_one, h0, h1, map_neg,
        map_sub, map_mul]
      ring
    have hx' : polyOf m [m0, m1, 1] ∣ X ^ (k + 1) - polyOf m [x0', x1'] := by
      have hsp : X ^ (k + 1) - polyOf m [x0', x1'] =
          X * (X ^ k - polyOf m [x0, x1]) + (X * polyOf m [x0, x1] - polyOf m [x0', x1']) := by
        rw [pow_succ']; ring
      rw [hsp]
      exact dvd_add (dvd_mul_of_dvd_right hx X) hx_step
    rw [apNext_eq]
    have hih := ih (k + 1) x0' x1' a0' a1' hx'
    have hsum_split : ∑ j ∈ Finset.range (l + 1),
        monomial (k + j) ((apB n (k + j) : ZMod m) ^ 2) =
        monomial k ((apB n k : ZMod m) ^ 2) +
        ∑ j ∈ Finset.range l, monomial (k + 1 + j) ((apB n (k + 1 + j) : ZMod m) ^ 2) := by
      rw [Finset.sum_range_succ']
      simp [Nat.add_left_comm, add_comm]
    have hc_eq : (c : ZMod m) = (apB n k : ZMod m) ^ 2 := by
      simp [c, ZMod.natCast_mod, Nat.cast_pow]
    have hterm : polyOf m [m0, m1, 1] ∣
        (polyOf m [a0, a1] + monomial k ((apB n k : ZMod m) ^ 2)) - polyOf m [a0', a1'] := by
      have ha_eq : polyOf m [a0', a1'] = polyOf m [a0, a1] + C (c : ZMod m) * polyOf m [x0, x1] := by
        simp only [polyOf, a0', a1', mul_zero, add_zero, ZMod.natCast_mod, Nat.cast_add,
          Nat.cast_mul, map_add, map_mul]
        ring
      rw [ha_eq, hc_eq, ← C_mul_X_pow_eq_monomial]
      have : polyOf m [a0, a1] + C ((apB n k : ZMod m) ^ 2) * X ^ k -
          (polyOf m [a0, a1] + C ((apB n k : ZMod m) ^ 2) * polyOf m [x0, x1]) =
          C ((apB n k : ZMod m) ^ 2) * (X ^ k - polyOf m [x0, x1]) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right hx _
    rw [hsum_split]
    have hcomb :
        (polyOf m [a0, a1] + (monomial k ((apB n k : ZMod m) ^ 2) +
          ∑ j ∈ Finset.range l, monomial (k + 1 + j) ((apB n (k + 1 + j) : ZMod m) ^ 2))) -
        polyOf m [(apEval2Go n m m0 m1 l (k + 1) (apB n (k + 1)) x0' x1' a0' a1').1,
                  (apEval2Go n m m0 m1 l (k + 1) (apB n (k + 1)) x0' x1' a0' a1').2] =
        ((polyOf m [a0, a1] + monomial k ((apB n k : ZMod m) ^ 2)) - polyOf m [a0', a1']) +
        ((polyOf m [a0', a1'] +
          ∑ j ∈ Finset.range l, monomial (k + 1 + j) ((apB n (k + 1 + j) : ZMod m) ^ 2)) -
          polyOf m [(apEval2Go n m m0 m1 l (k + 1) (apB n (k + 1)) x0' x1' a0' a1').1,
                    (apEval2Go n m m0 m1 l (k + 1) (apB n (k + 1)) x0' x1' a0' a1').2]) := by ring
    rw [hcomb]
    exact dvd_add hterm hih

theorem apEval2P2_dvd (n : ℕ) {p : ℕ} (hp : p ≠ 0) (m0 m1 : ℕ) :
    polyOf (p ^ 2) [m0, m1, 1] ∣ ap (ZMod (p ^ 2)) n - polyOf (p ^ 2) (apEval2P2 n p m0 m1) := by
  have h := apEval2Go_dvd n (pow_ne_zero 2 hp) m0 m1 (n + 1) 0 1 0 0 0 (by simp [polyOf])
  have hb0 : apB n 0 = 1 := by simp [apB]
  rw [hb0] at h
  have hap : ∑ j ∈ Finset.range (n + 1), monomial j ((apB n j : ZMod (p ^ 2)) ^ 2) =
      ap (ZMod (p ^ 2)) n := by
    simp only [ap, apB, Nat.cast_mul]
  have h0 : polyOf (p ^ 2) [0, 0] = 0 := by simp [polyOf]
  rw [h0, zero_add] at h
  simp only [Nat.zero_add] at h
  simpa only [apEval2P2, hap] using h

/-! #### Fused single-pass evaluator for general q >= 3 -/

def zipAccMod (m c : ℕ) : List ℕ → List ℕ → List ℕ
  | [], xs => xs.map (fun x => (c * x) % m)
  | as, [] => as.map (· % m)
  | a :: as, x :: xs => ((a + c * x) % m) :: zipAccMod m c as xs

theorem polyOf_zipAccMod (m c : ℕ) (a x : List ℕ) :
    polyOf m (zipAccMod m c a x) = polyOf m a + C (c : ZMod m) * polyOf m x := by
  have hmap : ∀ l : List ℕ, polyOf m (l.map (· % m)) = polyOf m l := by
    intro l; induction l with
    | nil => simp [polyOf]
    | cons v l ih => simp [polyOf, ih, ZMod.natCast_mod]
  induction a generalizing x with
  | nil =>
    simp only [zipAccMod, polyOf, zero_add]
    exact polyOf_scale m c x
  | cons a0 as ih =>
    cases x with
    | nil => simp [zipAccMod, polyOf, hmap]
    | cons x0 xs =>
      simp only [zipAccMod, polyOf, ih, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        map_add, map_mul]
      ring

def shiftModZip (m top : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | _, [], _ => []
  | prev, x :: xs, m0 :: ms =>
    ((prev % m + m - (top * m0) % m) % m) :: shiftModZip m top x xs ms
  | _, _, [] => []

private theorem polyOf_shiftModZip {m : ℕ} (hm : m ≠ 0) (top : ℕ) :
    ∀ (prev : ℕ) (xs ms : List ℕ), xs.length + 1 = ms.length →
    ms.getLastD 0 = 1 →
    (if xs = [] then prev else xs.getLastD 0) = top →
    polyOf m (shiftModZip m top prev xs ms) + C (top : ZMod m) * polyOf m ms =
      C (prev : ZMod m) + X * polyOf m xs := by
  intro prev xs
  induction xs generalizing prev with
  | nil =>
    intro ms hlen hlast htop
    cases ms with
    | nil => simp at hlen
    | cons m0 ms' =>
      cases ms' with
      | nil =>
        have hlast1 : m0 = 1 := by simpa [List.getLastD] using hlast
        subst hlast1
        simp only [shiftModZip, polyOf, if_true] at htop ⊢
        rw [htop]
        simp
      | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro ms hlen hlast htop
    cases ms with
    | nil => simp at hlen
    | cons m0 ms' =>
      have hms'_ne : ms' ≠ [] := by
        cases ms' with
        | nil => simp at hlen
        | cons _ _ => exact List.cons_ne_nil _ _
      have hlast' : ms'.getLastD 0 = 1 := by
        rw [getLastD_eq_getLast hms'_ne]
        have hne : m0 :: ms' ≠ [] := List.cons_ne_nil _ _
        rw [getLastD_eq_getLast hne] at hlast
        simpa [List.getLast_cons hms'_ne] using hlast
      have htop' : (if xs = [] then x else xs.getLastD 0) = top := by
        simp only [List.cons_ne_nil, if_false] at htop
        cases xs with
        | nil => simpa [List.getLastD] using htop
        | cons y ys =>
          have hne1 : x :: y :: ys ≠ [] := List.cons_ne_nil _ _
          have hne2 : y :: ys ≠ [] := List.cons_ne_nil _ _
          simp only [getLastD_eq_getLast hne1, List.getLast_cons hne2,
            ← getLastD_eq_getLast hne2 0] at htop
          simpa using htop
      have hih := ih x ms' (by simpa using hlen) hlast' htop'
      simp only [shiftModZip, polyOf]
      have hsub := zmod_sub_nat hm prev (top * m0)
      simp only [Nat.cast_mul, ZMod.natCast_mod] at hsub
      rw [ZMod.natCast_mod, hsub, map_sub, map_mul]
      linear_combination X * hih

private theorem shiftModZip_len (m top : ℕ) :
    ∀ (prev : ℕ) (xs ms : List ℕ), xs.length ≤ ms.length →
    (shiftModZip m top prev xs ms).length = xs.length := by
  intro prev xs
  induction xs generalizing prev with
  | nil => intro ms _; simp [shiftModZip]
  | cons x xs ih =>
    intro ms hle
    cases ms with
    | nil => simp at hle
    | cons m0 ms' => simp [shiftModZip, ih x ms' (by simpa using hle)]

def apRemModGo (n m : ℕ) (M : List ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _, _, acc => acc
  | l + 1, k, b, xpow, acc =>
    let c := (b % m) ^ 2 % m
    let acc' := zipAccMod m c acc xpow
    let xpow' := shiftModZip m (xpow.getLastD 0) 0 xpow M
    apRemModGo n m M l (k + 1) (apNext n k b) xpow' acc'

def apRemModP2 (n p : ℕ) (M : List ℕ) : List ℕ :=
  let q := M.length - 1
  apRemModGo n (p ^ 2) M (n + 1) 0 1 (1 :: List.replicate (q - 1) 0) []

private theorem polyOf_one_zeros (m k : ℕ) : polyOf m (1 :: List.replicate k 0) = 1 := by
  have hz : ∀ j : ℕ, polyOf m (List.replicate j 0) = 0 := by
    intro j; induction j with
    | zero => simp [polyOf]
    | succ j ih => simp [List.replicate_succ, polyOf, ih]
  simp [polyOf, hz]

private theorem apRemModGo_dvd (n : ℕ) {m : ℕ} (hm : m ≠ 0) (M : List ℕ) (hM_len : 2 ≤ M.length)
    (hM_last : M.getLastD 0 = 1) (l k : ℕ) (xpow acc : List ℕ)
    (hx_len : xpow.length + 1 = M.length)
    (hx_dvd : polyOf m M ∣ X ^ k - polyOf m xpow) :
    polyOf m M ∣
      (polyOf m acc + ∑ j ∈ Finset.range l,
        monomial (k + j) (((apB n (k + j) : ZMod m)) ^ 2)) -
      polyOf m (apRemModGo n m M l k (apB n k) xpow acc) := by
  induction l generalizing k xpow acc with
  | zero => simp [apRemModGo]
  | succ l ih =>
    unfold apRemModGo
    dsimp only
    set c := (apB n k % m) ^ 2 % m
    set acc' := zipAccMod m c acc xpow
    set top := xpow.getLastD 0
    set xpow' := shiftModZip m top 0 xpow M
    have hx_ne : xpow ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hsh_eq := polyOf_shiftModZip hm top 0 xpow M hx_len hM_last (by simp [hx_ne, top])
    have hsh_dvd : polyOf m M ∣ X * polyOf m xpow - polyOf m xpow' := by
      refine ⟨C (top : ZMod m), ?_⟩
      simp only [Nat.cast_zero, map_zero, zero_add] at hsh_eq
      linear_combination -hsh_eq
    have hsh_len : xpow'.length + 1 = M.length := by
      rw [shiftModZip_len m top 0 xpow M (by omega)]; exact hx_len
    have hx'_dvd : polyOf m M ∣ X ^ (k + 1) - polyOf m xpow' := by
      have h1 : X ^ (k + 1) - polyOf m xpow' =
          X * (X ^ k - polyOf m xpow) + (X * polyOf m xpow - polyOf m xpow') := by
        rw [pow_succ']; ring
      rw [h1]
      exact dvd_add (dvd_mul_of_dvd_right hx_dvd X) hsh_dvd
    rw [apNext_eq]
    have hih := ih (k + 1) xpow' acc' hsh_len hx'_dvd
    have hsum_split : ∑ j ∈ Finset.range (l + 1),
        monomial (k + j) (((apB n (k + j) : ZMod m)) ^ 2) =
        monomial k (((apB n k : ZMod m)) ^ 2) +
        ∑ j ∈ Finset.range l, monomial (k + 1 + j) (((apB n (k + 1 + j) : ZMod m)) ^ 2) := by
      rw [Finset.sum_range_succ']
      simp [Nat.add_left_comm, add_comm]
    have hc_eq : (c : ZMod m) = ((apB n k : ZMod m)) ^ 2 := by
      simp [c, ZMod.natCast_mod, Nat.cast_pow]
    have hterm_dvd : polyOf m M ∣
        (polyOf m acc + monomial k (((apB n k : ZMod m)) ^ 2)) - polyOf m acc' := by
      rw [show acc' = zipAccMod m c acc xpow from rfl,
        polyOf_zipAccMod, hc_eq, ← C_mul_X_pow_eq_monomial]
      have : polyOf m acc + C ((apB n k : ZMod m) ^ 2) * X ^ k -
          (polyOf m acc + C ((apB n k : ZMod m) ^ 2) * polyOf m xpow) =
          C ((apB n k : ZMod m) ^ 2) * (X ^ k - polyOf m xpow) := by ring
      rw [this]
      exact dvd_mul_of_dvd_right hx_dvd _
    rw [hsum_split]
    have hcomb :
        (polyOf m acc + (monomial k ((apB n k : ZMod m) ^ 2) +
          ∑ j ∈ Finset.range l, monomial (k + 1 + j) ((apB n (k + 1 + j) : ZMod m) ^ 2))) -
        polyOf m (apRemModGo n m M l (k + 1) (apB n (k + 1)) xpow' acc') =
        ((polyOf m acc + monomial k ((apB n k : ZMod m) ^ 2)) - polyOf m acc') +
        ((polyOf m acc' +
          ∑ j ∈ Finset.range l, monomial (k + 1 + j) ((apB n (k + 1 + j) : ZMod m) ^ 2)) -
          polyOf m (apRemModGo n m M l (k + 1) (apB n (k + 1)) xpow' acc')) := by ring
    rw [hcomb]
    exact dvd_add hterm_dvd hih

theorem apRemModP2_dvd (n : ℕ) {p : ℕ} (hp : p ≠ 0) (M : List ℕ) (hM_len : 2 ≤ M.length)
    (hM_last : M.getLastD 0 = 1) :
    polyOf (p ^ 2) M ∣ ap (ZMod (p ^ 2)) n - polyOf (p ^ 2) (apRemModP2 n p M) := by
  have h := apRemModGo_dvd n (pow_ne_zero 2 hp) M hM_len hM_last (n + 1) 0
    (1 :: List.replicate (M.length - 1 - 1) 0) []
    (by simp; omega) (by rw [polyOf_one_zeros]; simp)
  have hb0 : apB n 0 = 1 := by simp [apB]
  rw [hb0] at h
  have hap : ∑ j ∈ Finset.range (n + 1), monomial j ((apB n j : ZMod (p ^ 2)) ^ 2) =
      ap (ZMod (p ^ 2)) n := by
    simp only [ap, apB, Nat.cast_mul]
  simp only [polyOf, zero_add] at h
  simpa only [apRemModP2, hap] using h

theorem polyOf_div_p (p : ℕ) (l : List ℕ) (hall : l.all (fun x => x % p == 0) = true) :
    polyOf (p ^ 2) l = C (p : ZMod (p ^ 2)) * (polyOfInt (l.map (· / p))).map (red (p ^ 2)) := by
  induction l with
  | nil => simp [polyOf, polyOfInt]
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    have ha : a = p * (a / p) := by
      have := Nat.div_add_mod a p; omega
    simp only [List.map_cons, polyOf, polyOfInt, Polynomial.map_add, Polynomial.map_mul, map_X]
    rw [Polynomial.map_C, ih hall.2]
    change C (a : ZMod (p ^ 2)) + _ = C (p : ZMod (p ^ 2)) * (C (((a / p : ℕ) : ℤ) : ZMod (p ^ 2)) + _)
    rw [Int.cast_natCast]
    conv_lhs => rw [ha]
    rw [Nat.cast_mul, map_mul]
    ring

/-! ### Section 6: Pre-verified Kronecker Frobenius table and unified rule checkers -/

def makeMonic (p : ℕ) (f : List ℕ) : List ℕ :=
  let inv := invMod p (f.getLastD 0)
  polyScale p inv f

theorem makeMonic_spec {p : ℕ} [Fact p.Prime] (q : ℕ) (hq : 2 * q < p) :
    let M := makeMonic p (apCoeffs q p)
    M.length = q + 1 ∧ M.getLastD 0 = 1 ∧
    ∃ c : ZMod p, c ≠ 0 ∧ polyOf p M = C c * ap (ZMod p) q := by
  have hlen : (apCoeffs q p).length = q + 1 := apCoeffsGo_len q p (q + 1) 0 1
  have hlc_ne : ((apCoeffs q p).getLastD 0 : ZMod p) ≠ 0 := by
    have hget : (apCoeffs q p).getLastD 0 = (apCoeffs q p).getD q 0 := by
      have hne : apCoeffs q p ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [getLastD_eq_getLast hne, List.getLast_eq_getElem hne,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      congr 1; omega
    rw [hget, ← coeff_polyOf, polyOf_apCoeffs, ap_coeff, Nat.choose_self, Nat.cast_one, one_mul,
      show q + q = 2 * q by omega]
    have hd := ap_deg_zmod_of_lt (p := p) hq
    intro hz
    have hcoeff0 : (ap (ZMod p) q).coeff q = 0 := by
      rw [ap_coeff, Nat.choose_self, Nat.cast_one, one_mul, show q + q = 2 * q by omega]
      exact hz
    have hne := leadingCoeff_ne_zero.mpr (ap_ne_zero (ZMod p) q)
    rw [leadingCoeff, hd] at hne
    exact hne hcoeff0
  have hinv := invMod_mul hlc_ne
  refine ⟨by simp [makeMonic, polyScale, hlen], ?_,
    (invMod p ((apCoeffs q p).getLastD 0) : ZMod p),
    fun hz => by rw [hz, zero_mul] at hinv; exact zero_ne_one hinv,
    by rw [makeMonic, polyOf_scale, polyOf_apCoeffs]⟩
  have hne0 : apCoeffs q p ≠ [] := List.ne_nil_of_length_pos (by omega)
  change ((apCoeffs q p).map (fun x => invMod p ((apCoeffs q p).getLastD 0) * x % p)).getLastD 0 = 1
  have hne : (apCoeffs q p).map (fun x => invMod p ((apCoeffs q p).getLastD 0) * x % p) ≠ [] :=
    by intro h; exact hne0 (List.map_eq_nil_iff.mp h)
  rw [getLastD_eq_getLast hne, List.getLast_map, ← getLastD_eq_getLast hne0 0]
  have hval : (((invMod p ((apCoeffs q p).getLastD 0) * (apCoeffs q p).getLastD 0) % p : ℕ) : ZMod p) = 1 := by
    rw [ZMod.natCast_mod, Nat.cast_mul]; exact hinv
  have hlt : (invMod p ((apCoeffs q p).getLastD 0) * (apCoeffs q p).getLastD 0) % p < p :=
    Nat.mod_lt _ (Fact.out : p.Prime).pos
  have hv := congrArg ZMod.val hval
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hv
  exact hv

structure FrobEntry where
  p : ℕ
  deg : ℕ
  ks : List ℕ
  chains : List (List FrobStep × Option (List ℕ × List ℕ))

def checkFrobEntry (e : FrobEntry) : Bool :=
  let f := apCoeffs e.deg e.p
  e.ks.all (fun k => 1 ≤ k && k ≤ e.chains.length) &&
  checkChains e.p f [0, 1] 1 e.chains e.ks

theorem checkFrobEntry_sound {e : FrobEntry} (h : checkFrobEntry e = true) :
    ∀ k ∈ e.ks, IsCoprime (ap (ZMod e.p) e.deg) (X ^ (e.p ^ k) - X) := by
  simp only [checkFrobEntry, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hks_bnd, hchains⟩ := h
  intro k hk
  have hbnd := hks_bnd k hk
  rw [← polyOf_apCoeffs]
  exact checkChains_sound e.chains [0, 1] 1 e.ks (by simp [polyOf]) le_rfl hchains k hk hbnd.1 (by omega)

private def frobE0 : FrobEntry := ⟨11, 3, [2, 5], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [7, 3] [4, 1], .mb [] [0, 4, 1], .sq [9, 3] [2, 10, 9], .mb [5] [6, 8, 9]], none),
    ([.mb [] [6, 8, 9], .sq [9, 1] [5, 9, 2], .sq [4, 1] [10, 8, 9], .mb [9, 1] [7, 8, 5], .sq [8, 9] [8, 7, 9], .mb [4, 1] [0, 2, 2]], some ([1, 6], [4, 10, 10])),
    ([.mb [] [0, 2, 2], .sq [8, 1] [3, 2, 8], .sq [5, 5] [4, 2, 2], .mb [8, 1] [3, 10, 5], .sq [2, 9] [7, 5, 4], .mb [0, 2] [0, 1]], none),
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [7, 3] [4, 1], .mb [] [0, 4, 1], .sq [9, 3] [2, 10, 9], .mb [5] [6, 8, 9]], none),
    ([.mb [] [6, 8, 9], .sq [9, 1] [5, 9, 2], .sq [4, 1] [10, 8, 9], .mb [9, 1] [7, 8, 5], .sq [8, 9] [8, 7, 9], .mb [4, 1] [0, 2, 2]], some ([1, 6], [4, 10, 10]))
  ]⟩
private def frobE1 : FrobEntry := ⟨13, 2, [3, 5], [
    ([.mb [] [0, 1], .sq [4] [9, 12], .mb [9] [4, 10], .sq [10] [6, 6], .sq [1] [9, 10], .mb [1] [12, 12]], none),
    ([.mb [] [12, 12], .sq [4] [10, 1], .mb [9] [7, 3], .sq [10] [0, 7], .sq [1] [12, 3], .mb [1] [0, 1]], none),
    ([.mb [] [0, 1], .sq [4] [9, 12], .mb [9] [4, 10], .sq [10] [6, 6], .sq [1] [9, 10], .mb [1] [12, 12]], some ([8], [7, 1])),
    ([.mb [] [12, 12], .sq [4] [10, 1], .mb [9] [7, 3], .sq [10] [0, 7], .sq [1] [12, 3], .mb [1] [0, 1]], none),
    ([.mb [] [0, 1], .sq [4] [9, 12], .mb [9] [4, 10], .sq [10] [6, 6], .sq [1] [9, 10], .mb [1] [12, 12]], some ([8], [7, 1]))
  ]⟩
private def frobE2 : FrobEntry := ⟨19, 4, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [9] [10, 10, 3, 15], .sq [16, 6, 11] [8, 7, 9, 4], .mb [17] [2, 10, 0, 12], .sq [13, 3, 4] [10, 5, 15, 16], .mb [11] [8, 18, 15, 8]], none),
    ([.mb [] [8, 18, 15, 8], .sq [5, 8, 6] [2, 9, 7, 8], .sq [4, 15, 6] [0, 17, 7, 18], .sq [12, 9, 9] [7, 17, 9, 5], .mb [9, 16, 18] [9, 9, 15, 15], .sq [16, 16, 11] [8, 16, 0, 10], .mb [13, 9, 17] [13, 3, 0, 18]], some ([0, 13, 14], [3, 0, 14, 10]))
  ]⟩
private def frobE3 : FrobEntry := ⟨29, 4, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .mb [] [0, 0, 0, 1], .sq [4, 4, 28] [25, 20, 18, 3], .mb [26] [3, 7, 18, 6], .sq [20, 15, 22] [18, 2, 16, 17], .sq [21, 3, 1] [13, 21, 2, 14], .mb [15] [14, 16, 2, 4]], none),
    ([.mb [] [14, 16, 2, 4], .sq [25, 19, 13] [26, 28, 14, 9], .mb [11, 12, 22] [5, 21, 9, 27], .sq [20, 23, 25] [5, 17, 0, 4], .mb [22, 27, 13] [19, 17, 1, 4], .sq [17, 27, 13] [25, 25, 4, 2], .sq [22, 0, 25] [23, 19, 22, 16], .mb [12, 20, 23] [20, 19, 9, 16]], some ([8, 5, 3], [4, 0, 9, 2]))
  ]⟩
private def frobE4 : FrobEntry := ⟨31, 5, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .mb [] [0, 0, 0, 1], .sq [3, 2] [28, 26, 6, 14, 2], .mb [4] [27, 24, 16, 21, 17], .sq [13, 29, 1, 20] [3, 14, 29, 5, 15], .mb [30] [1, 4, 1, 2, 12], .sq [9, 1, 1, 9] [23, 29, 9, 10, 9], .mb [18] [13, 5, 15, 30, 8]], none),
    ([.mb [] [13, 5, 15, 30, 8], .sq [21, 8, 5, 4] [24, 8, 24, 11, 26], .mb [0, 21, 4, 13] [2, 17, 5, 26, 24], .sq [26, 6, 8, 5] [9, 5, 13, 18, 30], .mb [20, 18, 18, 15] [4, 10, 26, 21, 5], .sq [8, 24, 30, 19] [8, 17, 17, 20, 22], .mb [4, 26, 29, 11] [7, 14, 20, 6, 23], .sq [11, 20, 0, 4] [7, 10, 10, 19, 16], .mb [4, 3, 5, 8] [25, 3, 19, 16, 20]], some ([2, 22, 29, 30], [26, 23, 27, 1, 7]))
  ]⟩
private def frobE5 : FrobEntry := ⟨37, 8, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .sq [36] [1, 4, 4, 26, 28, 16, 30, 21], .mb [16] [21, 11, 14, 32, 22, 31, 17, 27], .sq [25, 22, 27, 0, 35, 16, 11] [9, 7, 13, 29, 2, 31, 1, 2], .sq [1, 11, 35, 4, 16, 23, 33] [6, 0, 15, 9, 14, 3, 14, 12], .mb [25] [12, 17, 11, 31, 12, 21, 30, 7]], none),
    ([.mb [] [12, 17, 11, 31, 12, 21, 30, 7], .sq [28, 9, 24, 31, 22, 31, 25] [5, 28, 11, 5, 18, 27, 34, 6], .sq [17, 23, 13, 22, 6, 20, 1] [8, 4, 18, 21, 27, 2, 21, 35], .sq [26, 36, 9, 2, 2, 0, 33] [1, 35, 10, 29, 28, 33, 27, 35], .mb [11, 17, 8, 4, 0, 17, 14] [1, 6, 14, 26, 17, 13, 4, 30], .sq [18, 23, 15, 11, 19, 26, 25] [20, 28, 33, 33, 20, 8, 15, 4], .sq [3, 20, 34, 2, 15, 25, 21] [27, 15, 17, 23, 14, 35, 12, 12], .mb [26, 17, 33, 1, 20, 12, 27] [2, 0, 33, 24, 24, 6, 1, 3]], some ([1, 27, 36, 23, 15, 29, 28], [0, 3, 20, 32, 29, 5, 12, 34]))
  ]⟩
private def frobE6 : FrobEntry := ⟨37, 11, [2, 3], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [13, 27, 2, 29, 30, 34, 12, 10] [24, 12, 27, 0, 23, 21, 27, 27, 11, 32, 29], .sq [24, 13, 6, 29, 0, 17, 35, 35, 14, 11] [34, 6, 8, 10, 14, 7, 34, 13, 8, 35, 29], .mb [31] [6, 16, 30, 13, 23, 20, 12, 10, 15, 16, 18]], none),
    ([.mb [] [6, 16, 30, 13, 23, 20, 12, 10, 15, 16, 18], .sq [19, 25, 23, 28, 22, 34, 7, 25, 28, 21] [17, 2, 0, 36, 20, 5, 6, 0, 20, 14, 34], .sq [8, 25, 7, 6, 8, 29, 4, 21, 8, 16] [22, 30, 3, 10, 34, 5, 33, 10, 6, 12, 30], .sq [23, 18, 23, 35, 20, 13, 33, 28, 18, 9] [17, 2, 9, 14, 29, 6, 22, 21, 25, 0, 35], .mb [30, 16, 19, 2, 19, 12, 18, 2, 25, 10] [35, 25, 24, 31, 5, 29, 29, 8, 6, 30, 15], .sq [14, 18, 12, 8, 17, 26, 33, 20, 8, 30] [27, 35, 34, 9, 34, 35, 20, 3, 30, 9, 23], .sq [8, 2, 17, 12, 21, 8, 16, 9, 17, 36] [18, 25, 21, 29, 35, 34, 1, 23, 2, 28, 12], .mb [32, 24, 3, 31, 4, 22, 20, 25, 6, 14] [2, 29, 8, 5, 8, 13, 15, 14, 32, 4, 31]], some ([8, 19, 13, 30, 12, 31, 8, 3, 7, 7], [15, 33, 2, 0, 34, 16, 21, 26, 0, 1, 18])),
    ([.mb [] [2, 29, 8, 5, 8, 13, 15, 14, 32, 4, 31], .sq [34, 19, 3, 22, 11, 2, 19, 2, 26, 27] [7, 14, 14, 9, 25, 5, 30, 14, 10, 9, 18], .sq [3, 21, 26, 4, 10, 28, 12, 0, 24, 21] [9, 36, 10, 6, 6, 19, 1, 3, 17, 20, 30], .sq [3, 16, 22, 36, 15, 34, 15, 0, 8, 9] [4, 12, 10, 33, 27, 2, 36, 34, 26, 15], .mb [28, 3, 33, 7, 27, 2, 32, 32, 25] [17, 36, 5, 23, 26, 17, 2, 33, 21, 31, 33], .sq [13, 26, 22, 14, 2, 24, 30, 22, 6, 12] [17, 16, 27, 0, 19, 27, 27, 15, 0, 12, 33], .sq [19, 4, 1, 13, 21, 1, 1, 18, 9, 12] [11, 5, 36, 2, 31, 9, 23, 27, 14, 2, 14], .mb [4, 20, 23, 29, 33, 34, 22, 23, 24, 11] [18, 25, 30, 2, 26, 13, 21, 11, 30, 10, 1]], some ([2, 10, 14, 0, 32, 2, 12, 4, 34, 21], [2, 30, 27, 20, 33, 33, 11, 22, 21, 29, 9]))
  ]⟩
private def frobE7 : FrobEntry := ⟨41, 6, [2, 3], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 1], .sq [36, 12, 0, 37, 5] [5, 34, 37, 39, 27, 21], .sq [14, 20, 1, 11, 32] [11, 19, 23, 19, 39, 14], .sq [40, 14, 34, 2, 37] [40, 36, 17, 21, 17, 36], .mb [16] [25, 24, 35, 1, 16, 21]], none),
    ([.mb [] [25, 24, 35, 1, 16, 21], .sq [0, 7, 32, 38, 32] [10, 4, 32, 17, 26, 18], .sq [22, 19, 31, 22, 21] [37, 39, 5, 15, 23, 16], .mb [10, 13, 6, 14, 40] [13, 36, 25, 34, 10, 3], .sq [32, 8, 9, 18, 4] [14, 35, 0, 21, 15, 14], .sq [35, 36, 7, 4, 37] [38, 7, 19, 17, 13, 32], .sq [0, 11, 5, 23, 36] [9, 29, 1, 20, 33, 11], .mb [34, 25, 7, 18, 7] [27, 21, 23, 14, 40, 26]], some ([36, 0, 16, 25, 17], [23, 12, 35, 25, 13, 21])),
    ([.mb [] [27, 21, 23, 14, 40, 26], .sq [35, 7, 40, 29, 18] [38, 26, 22, 16, 9, 36], .sq [32, 13, 6, 24, 2] [18, 4, 31, 14, 39, 10], .mb [40, 39, 31, 3, 29] [36, 38, 12, 23, 1, 7], .sq [23, 38, 1, 38, 40] [2, 10, 10, 18, 6, 37], .sq [5, 33, 21, 24, 39] [40, 2, 37, 38, 11, 27], .sq [0, 40, 2, 13, 37] [1, 38, 11, 34, 20, 36], .mb [13, 14, 25, 29, 6] [14, 36, 25, 37, 0, 4]], some ([8, 16, 22, 28, 32], [20, 1, 22, 15, 17, 23]))
  ]⟩
private def frobE8 : FrobEntry := ⟨41, 7, [2, 4], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 1], .sq [2, 3, 37, 2] [39, 39, 34, 16, 37, 29, 35], .sq [1, 2, 36, 39, 21, 31] [3, 27, 1, 37, 28, 25, 3], .sq [13, 10, 7, 29, 18, 18] [37, 15, 6, 35, 11, 15, 9], .mb [18] [23, 5, 5, 37, 26, 9, 38]], none),
    ([.mb [] [23, 5, 5, 37, 26, 9, 38], .sq [38, 10, 33, 11, 20, 18] [40, 34, 10, 2, 28, 32, 7], .sq [16, 36, 33, 39, 3, 16] [26, 27, 37, 21, 34, 4, 16], .mb [9, 22, 40, 28, 5, 27] [15, 16, 16, 36, 27, 17, 9], .sq [25, 19, 5, 36, 1, 39] [36, 2, 0, 33, 2, 38, 5], .sq [33, 35, 29, 7, 4, 9] [33, 23, 22, 11, 23, 24, 31], .sq [16, 27, 23, 33, 34, 36] [7, 23, 6, 23, 38, 38, 8], .mb [34, 38, 7, 25, 12, 34] [4, 10, 26, 31, 22, 30, 33]], some ([30, 35, 14, 21, 35, 3], [3, 19, 25, 2, 21, 18, 13])),
    ([.mb [] [4, 10, 26, 31, 22, 30, 33], .sq [10, 25, 30, 10, 14, 5] [6, 19, 23, 11, 38, 10, 8], .sq [0, 28, 17, 25, 23, 5] [36, 36, 19, 15, 35, 37, 36], .mb [32, 37, 24, 23, 14, 39] [30, 32, 39, 25, 27, 23, 9], .sq [33, 24, 31, 2, 12, 39] [6, 6, 33, 35, 34, 30, 25], .sq [33, 2, 19, 9, 8, 20] [3, 25, 13, 34, 13, 26, 21], .sq [1, 19, 34, 14, 10, 21] [8, 29, 6, 35, 3, 0, 2], .mb [13, 8, 17, 39, 20, 9] [19, 10, 28, 5, 5, 5, 22]], none),
    ([.mb [] [19, 10, 28, 5, 5, 5, 22], .sq [15, 17, 40, 37, 21, 25] [18, 22, 24, 0, 21, 6, 25], .sq [9, 26, 32, 18, 27, 20] [28, 12, 12, 5, 4, 28, 29], .mb [8, 29, 27, 26, 36, 5] [32, 32, 24, 27, 39, 4, 21], .sq [7, 40, 40, 23, 7, 21] [33, 23, 26, 5, 37, 0, 11], .sq [5, 4, 35, 23, 8, 37] [18, 20, 18, 19, 20, 31, 2], .sq [9, 6, 37, 40, 27, 8] [28, 1, 25, 28, 17, 19, 6], .mb [17, 32, 34, 12, 40, 18] [23, 9, 7, 3, 9, 22, 5]], some ([20, 19, 12, 11, 13, 24], [17, 24, 5, 6, 26, 2, 14]))
  ]⟩
private def frobE9 : FrobEntry := ⟨59, 8, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .mb [] [0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 0, 0, 1], .sq [39, 30, 30, 15, 22, 44, 12] [20, 46, 3, 53, 24, 20, 36, 13], .sq [33, 5, 23, 5, 24, 24, 22] [13, 34, 31, 23, 56, 2, 3, 52], .mb [34] [25, 49, 26, 40, 50, 23, 21, 56], .sq [53, 16, 6, 43, 1, 5, 49] [41, 26, 38, 22, 10, 1, 32, 30], .mb [6] [53, 30, 35, 50, 58, 25, 46, 24]], none),
    ([.mb [] [53, 30, 35, 50, 58, 25, 46, 24], .sq [20, 48, 42, 44, 51, 38, 9] [16, 47, 26, 16, 38, 45, 23, 1], .mb [1, 55, 38, 25, 50, 31, 52] [21, 33, 5, 41, 43, 4, 21, 42], .sq [55, 44, 11, 30, 19, 18, 46] [32, 12, 41, 44, 30, 36, 20, 12], .mb [19, 11, 14, 42, 52, 40, 34] [25, 26, 9, 13, 44, 8, 35, 7], .sq [25, 47, 31, 26, 37, 12, 57] [10, 37, 4, 15, 26, 23, 18, 55], .sq [23, 19, 39, 52, 3, 38, 15] [18, 20, 33, 16, 22, 15, 13, 49], .mb [34, 34, 22, 39, 8, 54, 11] [35, 9, 35, 36, 26, 42, 31, 3], .sq [10, 21, 3, 36, 46, 32, 49] [35, 40, 56, 33, 0, 44, 16, 29], .mb [57, 8, 47, 45, 40, 28, 33] [28, 19, 38, 15, 29, 37, 38, 13]], some ([37, 58, 42, 23, 46, 31, 27], [24, 31, 52, 55, 32, 20, 1, 35]))
  ]⟩
private def frobE10 : FrobEntry := ⟨61, 22, [2, 5], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .mb [] [0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [5, 38, 47, 20, 56, 33, 38, 16, 16] [56, 50, 29, 15, 17, 50, 11, 33, 14, 59, 42, 9, 39, 54, 44, 49, 27, 4, 35, 30, 59, 27], .sq [37, 56, 45, 47, 19, 51, 45, 44, 42, 7, 9, 31, 52, 56, 44, 6, 46, 20, 47, 54, 13] [49, 22, 40, 11, 42, 4, 38, 45, 59, 27, 45, 43, 47, 46, 55, 56, 57, 1, 7, 23, 47, 1], .mb [16] [45, 50, 38, 21, 15, 39, 24, 57, 57, 44, 8, 25, 58, 28, 0, 56, 17, 37, 59, 32, 32, 48]], none),
    ([.mb [] [45, 50, 38, 21, 15, 39, 24, 57, 57, 44, 8, 25, 58, 28, 0, 56, 17, 37, 59, 32, 32, 48], .sq [43, 34, 19, 25, 46, 10, 21, 46, 31, 57, 60, 43, 30, 41, 54, 59, 10, 19, 25, 6, 20] [30, 50, 52, 60, 39, 29, 45, 48, 26, 42, 56, 60, 11, 48, 55, 49, 47, 39, 11, 56, 51, 18], .mb [39, 24, 49, 41, 4, 30, 19, 18, 6, 20, 48, 5, 9, 14, 60, 6, 33, 34, 37, 49, 38] [30, 57, 24, 38, 21, 35, 58, 51, 8, 20, 16, 23, 52, 2, 42, 11, 22, 3, 15, 11, 20, 45], .sq [11, 14, 3, 2, 26, 49, 0, 24, 39, 32, 58, 44, 60, 32, 23, 46, 8, 55, 12, 17, 9] [35, 25, 39, 36, 16, 18, 29, 33, 21, 57, 0, 21, 3, 29, 51, 1, 2, 3, 40, 46, 60, 32], .mb [39, 30, 52, 50, 43, 41, 13, 1, 8, 17, 14, 19, 8, 35, 41, 39, 46, 50, 12, 54, 54] [11, 30, 31, 26, 21, 20, 47, 52, 29, 50, 17, 51, 32, 44, 31, 48, 59, 27, 51, 14, 47, 29], .sq [9, 60, 10, 22, 4, 0, 40, 0, 14, 40, 2, 30, 36, 41, 39, 33, 23, 35, 19, 37, 36] [51, 2, 14, 39, 1, 15, 12, 20, 39, 15, 2, 1, 50, 20, 54, 7, 40, 36, 19, 14, 1, 38], .mb [56, 41, 31, 36, 13, 14, 21, 40, 14, 1, 30, 8, 50, 29, 54, 28, 2, 58, 25, 59, 26] [43, 10, 23, 54, 37, 7, 23, 32, 55, 59, 41, 5, 39, 5, 22, 49, 9, 40, 0, 49, 22, 13], .sq [29, 7, 2, 3, 18, 29, 18, 5, 14, 50, 23, 1, 40, 29, 51, 14, 49, 23, 26, 22, 20] [51, 58, 20, 45, 39, 55, 33, 40, 27, 29, 30, 35, 13, 41, 27, 2, 55, 5, 49, 58, 45, 21], .sq [37, 60, 42, 41, 15, 34, 50, 6, 57, 45, 0, 59, 22, 21, 51, 50, 27, 2, 34, 25, 41] [2, 29, 50, 29, 0, 28, 16, 20, 47, 54, 58, 25, 42, 9, 7, 3, 27, 38, 31, 47, 14, 29], .mb [12, 48, 25, 11, 9, 8, 32, 20, 47, 9, 9, 22, 37, 40, 22, 45, 20, 31, 29, 48, 7] [17, 31, 45, 59, 21, 58, 33, 25, 8, 26, 31, 17, 19, 38, 58, 13, 46, 44, 6, 15, 24, 1]], some ([47, 29, 26, 45, 37, 22, 6, 6, 28, 8, 10, 54, 45, 58, 39, 11, 2, 6, 53, 33], [26, 47, 18, 4, 51, 58, 32, 30, 41, 41, 13, 43, 22, 33, 30, 53, 39, 55, 42, 33, 17])),
    ([.mb [] [17, 31, 45, 59, 21, 58, 33, 25, 8, 26, 31, 17, 19, 38, 58, 13, 46, 44, 6, 15, 24, 1], .sq [20, 5, 28, 22, 37, 17, 7, 23, 35, 25, 54, 24, 21, 45, 11, 11, 2, 24, 10, 52, 16] [25, 59, 9, 60, 33, 27, 60, 37, 40, 10, 18, 55, 24, 12, 17, 38, 4, 29, 30, 37, 1, 13], .mb [30, 24, 1, 1, 18, 49, 24, 33, 19, 42, 9, 19, 12, 51, 7, 49, 34, 21, 21, 31, 25] [29, 25, 57, 37, 4, 0, 24, 59, 59, 43, 21, 32, 42, 30, 39, 25, 29, 60, 28, 33, 28, 46], .sq [3, 3, 24, 47, 20, 46, 24, 28, 55, 9, 26, 25, 42, 1, 26, 45, 60, 49, 49, 42, 1] [45, 48, 10, 28, 51, 19, 43, 14, 6, 12, 60, 59, 25, 6, 48, 2, 42, 20, 21, 32, 26, 24], .mb [49, 49, 7, 49, 12, 37, 56, 41, 49, 40, 21, 32, 44, 20, 50, 7, 54, 31, 21, 12, 18] [45, 11, 49, 38, 20, 29, 20, 26, 28, 28, 50, 27, 60, 31, 48, 7, 4, 11, 10, 13, 58, 38], .sq [47, 51, 20, 52, 53, 51, 45, 50, 31, 10, 49, 24, 42, 38, 53, 51, 8, 33, 15, 58, 46] [26, 46, 51, 39, 6, 18, 43, 48, 28, 5, 0, 52, 13, 41, 39, 29, 35, 12, 0, 11, 21, 35], .mb [11, 3, 60, 40, 21, 56, 15, 15, 49, 8, 50, 47, 36, 25, 28, 8, 9, 2, 26, 1, 11] [4, 34, 2, 41, 48, 33, 33, 30, 5, 2, 30, 25, 53, 51, 23, 24, 30, 39, 17, 12, 17, 3], .sq [11, 60, 46, 24, 21, 27, 5, 15, 21, 32, 31, 32, 48, 47, 54, 23, 52, 53, 3, 7, 22] [5, 3, 58, 59, 23, 42, 57, 33, 46, 15, 54, 27, 58, 18, 51, 38, 60, 24, 56, 43, 7, 11], .sq [12, 35, 53, 59, 4, 30, 11, 21, 40, 38, 27, 26, 44, 36, 36, 31, 24, 26, 46, 8, 45] [13, 11, 5, 30, 20, 51, 55, 45, 38, 27, 54, 41, 50, 12, 46, 58, 26, 48, 16, 56, 1, 51], .mb [51, 48, 10, 47, 9, 16, 53, 45, 59, 29, 13, 32, 26, 33, 14, 23, 39, 16, 44, 42, 23] [48, 0, 18, 19, 32, 14, 22, 3, 60, 60, 16, 49, 19, 0, 5, 41, 31, 27, 60, 60, 59, 42]], none),
    ([.mb [] [48, 0, 18, 19, 32, 14, 22, 3, 60, 60, 16, 49, 19, 0, 5, 41, 31, 27, 60, 60, 59, 42], .sq [1, 29, 6, 51, 55, 16, 29, 31, 34, 43, 44, 13, 14, 12, 27, 26, 55, 41, 51, 38, 42] [46, 13, 13, 36, 22, 0, 5, 38, 16, 58, 1, 44, 22, 51, 56, 43, 12, 60, 43, 60, 7, 52], .mb [57, 53, 36, 42, 40, 26, 3, 24, 45, 34, 55, 20, 38, 59, 47, 50, 22, 18, 2, 42, 52] [16, 37, 39, 48, 50, 8, 42, 13, 36, 12, 49, 1, 31, 44, 40, 29, 43, 50, 43, 32, 9, 13], .sq [38, 34, 58, 30, 49, 46, 53, 51, 13, 13, 10, 0, 3, 2, 42, 10, 25, 0, 8, 43, 20] [35, 1, 60, 23, 4, 6, 23, 13, 22, 51, 36, 34, 0, 48, 24, 60, 38, 54, 47, 38, 45, 9], .mb [30, 26, 24, 48, 21, 40, 54, 46, 55, 43, 23, 55, 49, 35, 5, 8, 10, 60, 9, 10, 9] [3, 1, 33, 0, 7, 1, 21, 39, 1, 4, 58, 26, 30, 8, 9, 15, 32, 59, 34, 8, 31, 47], .sq [51, 6, 32, 11, 53, 57, 53, 57, 3, 5, 54, 50, 53, 38, 28, 36, 16, 1, 45, 45, 25] [19, 7, 43, 52, 45, 38, 3, 46, 4, 54, 55, 0, 8, 37, 39, 42, 13, 56, 54, 21, 15, 48], .mb [28, 11, 27, 56, 40, 1, 15, 32, 51, 58, 34, 9, 31, 59, 3, 23, 56, 31, 50, 52, 48] [30, 37, 2, 28, 49, 22, 35, 49, 52, 22, 28, 3, 18, 19, 16, 46, 11, 47, 30, 40, 5, 9], .sq [20, 35, 6, 43, 0, 16, 8, 8, 58, 54, 11, 42, 60, 48, 3, 47, 59, 52, 29, 52, 15] [26, 36, 45, 20, 9, 58, 11, 22, 45, 15, 3, 58, 44, 27, 38, 44, 0, 6, 3, 53, 46, 19], .sq [46, 37, 9, 3, 14, 15, 49, 39, 2, 11, 39, 13, 2, 45, 1, 3, 41, 21, 40, 11, 42] [20, 46, 42, 9, 7, 10, 60, 22, 43, 35, 43, 58, 27, 51, 38, 2, 8, 56, 13, 7, 7, 21], .mb [13, 11, 22, 22, 27, 26, 24, 18, 16, 48, 5, 39, 10, 44, 0, 36, 44, 16, 29, 27, 21] [32, 59, 23, 48, 42, 30, 56, 31, 3, 35, 47, 5, 43, 2, 38, 34, 48, 45, 11, 19, 27, 28]], none),
    ([.mb [] [32, 59, 23, 48, 42, 30, 56, 31, 3, 35, 47, 5, 43, 2, 38, 34, 48, 45, 11, 19, 27, 28], .sq [44, 20, 46, 45, 23, 41, 30, 3, 7, 27, 23, 40, 57, 37, 30, 32, 50, 1, 17, 14, 39] [4, 53, 57, 31, 30, 15, 57, 55, 35, 60, 16, 3, 12, 12, 2, 36, 3, 46, 7, 51, 34, 21], .mb [11, 53, 35, 48, 10, 1, 40, 19, 27, 2, 21, 14, 36, 1, 51, 36, 44, 60, 44, 40, 14] [56, 23, 47, 49, 5, 56, 46, 23, 1, 10, 41, 10, 56, 6, 5, 25, 26, 13, 3, 0, 18, 4], .sq [9, 25, 25, 7, 48, 34, 0, 17, 40, 5, 51, 0, 12, 20, 41, 36, 20, 39, 44, 59, 12] [16, 1, 56, 11, 32, 56, 32, 14, 7, 56, 5, 3, 42, 30, 36, 45, 45, 17, 42, 27, 46, 53], .mb [44, 29, 40, 21, 56, 36, 54, 51, 21, 45, 36, 36, 43, 0, 45, 11, 15, 40, 51, 26, 15] [41, 50, 25, 59, 21, 7, 41, 16, 48, 57, 49, 25, 28, 56, 42, 41, 44, 54, 32, 52, 15, 48], .sq [7, 3, 16, 44, 29, 21, 8, 45, 49, 1, 24, 34, 59, 9, 28, 46, 51, 50, 23, 2, 20] [27, 60, 31, 4, 19, 2, 20, 51, 7, 0, 18, 32, 50, 39, 45, 1, 35, 46, 17, 11, 16, 43], .mb [25, 0, 37, 19, 18, 38, 20, 9, 11, 2, 32, 9, 51, 53, 26, 1, 0, 38, 28, 51, 49] [46, 49, 17, 4, 35, 20, 7, 20, 4, 20, 10, 25, 56, 22, 13, 50, 1, 16, 53, 27, 42, 44], .sq [17, 39, 29, 37, 44, 5, 11, 23, 32, 21, 5, 28, 9, 43, 42, 20, 18, 55, 23, 15, 49] [25, 59, 40, 58, 49, 22, 50, 16, 37, 12, 0, 41, 54, 22, 14, 53, 50, 51, 45, 44, 37, 26], .sq [7, 53, 57, 3, 43, 7, 41, 19, 36, 37, 9, 15, 23, 22, 3, 46, 14, 17, 60, 59, 19] [8, 19, 32, 25, 50, 16, 28, 19, 59, 0, 38, 0, 35, 22, 30, 20, 19, 9, 24, 48, 2, 52], .mb [58, 0, 44, 10, 58, 22, 57, 58, 5, 51, 10, 15, 40, 5, 30, 58, 53, 13, 49, 52, 55] [15, 39, 25, 55, 20, 43, 38, 12, 49, 35, 39, 18, 51, 40, 24, 56, 34, 36, 34, 57, 44, 16]], some ([52, 20, 0, 7, 25, 27, 46, 38, 51, 19, 0, 53, 46, 20, 58, 44, 50, 53, 51, 26, 59], [21, 26, 44, 12, 25, 45, 2, 28, 23, 20, 35, 24, 19, 34, 59, 37, 14, 28, 28, 34, 15, 51]))
  ]⟩
private def frobE11 : FrobEntry := ⟨71, 28, [4], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [39, 55, 63, 35, 44, 62, 12] [32, 25, 64, 70, 1, 63, 4, 27, 2, 14, 9, 47, 32, 28, 25, 32, 11, 39, 7, 60, 2, 34, 25, 10, 49, 68, 26, 28], .mb [52] [19, 44, 70, 1, 48, 39, 2, 42, 6, 26, 29, 2, 34, 51, 66, 50, 47, 27, 32, 25, 66, 12, 38, 28, 37, 14, 7, 5], .sq [51, 27, 63, 18, 22, 35, 3, 56, 6, 23, 14, 15, 59, 47, 57, 50, 20, 63, 53, 18, 41, 70, 5, 29, 40, 47, 16] [26, 62, 38, 31, 33, 37, 2, 21, 13, 29, 46, 60, 53, 31, 35, 21, 5, 64, 66, 69, 27, 70, 37, 65, 9, 47, 19, 40], .mb [54] [17, 33, 35, 19, 30, 67, 31, 36, 62, 27, 20, 36, 11, 70, 65, 20, 12, 38, 54, 41, 37, 21, 25, 21, 63, 30, 41, 60]], none),
    ([.mb [] [17, 33, 35, 19, 30, 67, 31, 36, 62, 27, 20, 36, 11, 70, 65, 20, 12, 38, 54, 41, 37, 21, 25, 21, 63, 30, 41, 60], .sq [0, 65, 60, 12, 25, 64, 56, 15, 52, 63, 34, 36, 44, 28, 7, 70, 67, 56, 23, 36, 34, 60, 33, 54, 63, 15, 32] [5, 63, 33, 28, 16, 3, 59, 3, 14, 28, 37, 20, 27, 3, 45, 5, 3, 63, 2, 28, 66, 17, 16, 5, 35, 36, 31, 29], .sq [38, 22, 65, 44, 41, 67, 12, 12, 49, 13, 11, 58, 56, 66, 46, 67, 36, 62, 37, 3, 50, 14, 47, 48, 42, 20, 10] [58, 16, 42, 51, 45, 69, 41, 57, 46, 6, 14, 44, 62, 21, 20, 40, 65, 37, 1, 59, 11, 67, 65, 30, 60, 2, 65, 13], .sq [9, 35, 14, 28, 70, 66, 39, 26, 1, 0, 8, 31, 68, 38, 28, 19, 28, 47, 4, 3, 16, 0, 50, 6, 27, 15, 40] [18, 59, 52, 29, 68, 37, 24, 30, 48, 42, 15, 63, 60, 64, 28, 42, 55, 57, 35, 68, 3, 58, 7, 32, 24, 64, 11, 44], .sq [70, 29, 13, 61, 54, 32, 59, 23, 5, 57, 35, 34, 27, 20, 67, 23, 5, 53, 7, 40, 40, 18, 39, 66, 29, 14, 15] [41, 3, 14, 21, 7, 58, 28, 26, 62, 24, 28, 69, 24, 44, 37, 38, 35, 5, 15, 55, 8, 34, 51, 18, 44, 54, 17, 17], .mb [21, 2, 68, 21, 33, 54, 15, 2, 52, 2, 7, 23, 43, 12, 46, 70, 43, 19, 59, 31, 22, 69, 18, 55, 5, 64, 28] [37, 36, 20, 56, 36, 64, 48, 39, 2, 29, 38, 37, 69, 41, 22, 27, 21, 22, 37, 40, 18, 19, 0, 27, 69, 1, 60, 62], .sq [8, 23, 67, 15, 38, 60, 69, 34, 58, 17, 26, 62, 49, 61, 40, 23, 25, 9, 39, 46, 48, 51, 0, 67, 36, 14, 49] [12, 65, 56, 28, 51, 29, 38, 9, 69, 29, 20, 19, 67, 36, 60, 45, 21, 59, 16, 4, 16, 16, 51, 23, 27, 15, 67, 60], .mb [49, 68, 55, 10, 15, 59, 10, 49, 16, 37, 8, 25, 19, 32, 36, 69, 19, 14, 70, 68, 64, 29, 60, 21, 14, 62, 32] [13, 68, 37, 8, 47, 1, 30, 34, 38, 34, 37, 25, 61, 19, 61, 22, 23, 27, 70, 33, 17, 31, 24, 8, 64, 56, 9, 24], .sq [55, 67, 42, 49, 68, 62, 31, 23, 57, 56, 55, 0, 44, 58, 65, 23, 11, 49, 54, 19, 68, 20, 36, 17, 14, 0, 25] [43, 37, 24, 50, 52, 35, 0, 52, 7, 24, 55, 21, 40, 18, 0, 65, 55, 29, 57, 12, 8, 15, 17, 6, 53, 31, 4, 52], .mb [20, 14, 12, 1, 41, 57, 47, 24, 1, 48, 10, 70, 7, 63, 38, 69, 41, 43, 47, 17, 57, 49, 41, 67, 42, 29, 23] [1, 67, 24, 38, 49, 57, 42, 59, 46, 26, 6, 1, 0, 64, 26, 17, 43, 24, 26, 46, 62, 50, 44, 52, 7, 3, 9, 69]], none),
    ([.mb [] [1, 67, 24, 38, 49, 57, 42, 59, 46, 26, 6, 1, 0, 64, 26, 17, 43, 24, 26, 46, 62, 50, 44, 52, 7, 3, 9, 69], .sq [32, 66, 2, 23, 55, 17, 46, 60, 32, 5, 64, 54, 13, 11, 6, 68, 46, 16, 13, 54, 37, 6, 66, 22, 50, 29, 48] [40, 59, 23, 30, 21, 65, 39, 27, 9, 6, 22, 42, 56, 36, 38, 52, 54, 67, 26, 66, 33, 24, 44, 55, 41, 39, 18, 16], .sq [8, 54, 59, 13, 44, 60, 5, 9, 57, 18, 4, 29, 4, 55, 55, 36, 50, 38, 19, 61, 30, 44, 1, 66, 23, 64, 19] [30, 31, 11, 26, 28, 45, 42, 68, 23, 26, 1, 47, 68, 0, 38, 1, 56, 45, 0, 9, 60, 1, 58, 35, 0, 33, 37, 42], .sq [32, 8, 29, 31, 33, 47, 69, 59, 17, 25, 28, 22, 65, 44, 44, 45, 53, 9, 9, 6, 54, 31, 1, 34, 7, 49, 10] [16, 68, 65, 34, 37, 54, 49, 49, 41, 60, 35, 13, 14, 28, 68, 4, 41, 15, 61, 65, 58, 1, 66, 49, 22, 60, 14, 6], .sq [67, 24, 41, 65, 65, 3, 21, 58, 63, 25, 4, 10, 22, 51, 53, 32, 38, 34, 12, 25, 11, 16, 67, 22, 59, 59, 6] [47, 32, 2, 40, 47, 3, 12, 13, 46, 66, 49, 38, 1, 44, 4, 50, 28, 34, 3, 1, 25, 11, 4, 64, 41, 43, 62, 34], .mb [16, 56, 21, 12, 21, 37, 29, 17, 64, 54, 51, 44, 0, 5, 54, 31, 25, 4, 11, 38, 58, 66, 28, 51, 57, 27, 36] [31, 32, 52, 41, 0, 21, 18, 20, 30, 24, 68, 6, 56, 61, 18, 21, 54, 69, 23, 46, 43, 66, 34, 43, 20, 60, 57, 35], .sq [67, 57, 59, 34, 17, 64, 68, 40, 46, 64, 18, 35, 46, 12, 4, 57, 27, 26, 24, 15, 3, 27, 13, 70, 26, 6, 3] [42, 20, 37, 34, 54, 34, 7, 26, 14, 1, 45, 8, 66, 43, 17, 60, 36, 10, 60, 47, 39, 53, 18, 10, 44, 45, 17, 18], .mb [41, 7, 25, 51, 63, 41, 58, 44, 60, 60, 33, 69, 29, 4, 61, 10, 40, 65, 10, 41, 61, 67, 51, 17, 17, 14, 65] [1, 62, 50, 49, 65, 16, 39, 52, 53, 70, 29, 56, 8, 41, 41, 16, 61, 0, 15, 26, 40, 34, 58, 64, 2, 56, 25, 52], .sq [15, 43, 44, 39, 0, 16, 4, 20, 44, 39, 17, 17, 23, 12, 23, 22, 47, 6, 16, 27, 7, 12, 12, 10, 8, 48, 1] [57, 8, 22, 32, 34, 4, 34, 4, 51, 25, 69, 12, 6, 28, 46, 8, 16, 18, 9, 70, 19, 66, 55, 55, 34, 46, 38, 37], .mb [45, 25, 56, 49, 58, 48, 14, 48, 62, 13, 55, 55, 25, 24, 35, 63, 52, 19, 56, 40, 70, 12, 14, 39, 41, 58, 35] [12, 33, 10, 2, 14, 52, 42, 6, 65, 7, 65, 58, 63, 3, 10, 13, 33, 1, 53, 10, 12, 39, 43, 60, 54, 49, 20, 54]], none),
    ([.mb [] [12, 33, 10, 2, 14, 52, 42, 6, 65, 7, 65, 58, 63, 3, 10, 13, 33, 1, 53, 10, 12, 39, 43, 60, 54, 49, 20, 54], .sq [25, 42, 1, 44, 37, 62, 57, 11, 43, 28, 2, 55, 36, 12, 54, 4, 64, 67, 36, 19, 42, 46, 2, 35, 23, 31, 60] [48, 13, 39, 19, 45, 70, 5, 65, 17, 53, 28, 24, 67, 38, 16, 28, 46, 29, 49, 0, 41, 3, 61, 2, 13, 44, 20, 37], .sq [15, 6, 39, 20, 63, 68, 13, 20, 67, 2, 4, 25, 28, 66, 11, 1, 23, 8, 2, 41, 69, 41, 6, 47, 50, 43, 27] [17, 33, 53, 30, 31, 52, 0, 19, 24, 14, 7, 60, 31, 27, 58, 22, 18, 58, 15, 29, 69, 69, 18, 27, 2, 26, 53, 47], .sq [39, 47, 26, 3, 32, 70, 10, 9, 20, 33, 38, 23, 62, 4, 8, 31, 34, 20, 20, 58, 32, 56, 18, 6, 19, 1, 25] [37, 19, 30, 66, 63, 20, 37, 49, 41, 22, 4, 56, 4, 57, 21, 53, 48, 65, 37, 1, 13, 17, 67, 27, 69, 56, 23, 43], .sq [10, 41, 45, 57, 54, 18, 56, 56, 70, 13, 51, 20, 26, 38, 51, 66, 2, 65, 39, 39, 33, 59, 23, 4, 36, 66, 36] [10, 62, 50, 19, 54, 36, 42, 36, 4, 37, 23, 27, 13, 52, 13, 11, 34, 20, 15, 11, 37, 15, 59, 30, 33, 30, 4, 67], .mb [53, 12, 31, 0, 25, 53, 62, 39, 18, 20, 24, 64, 33, 62, 6, 67, 55, 36, 46, 49, 51, 50, 55, 26, 7, 26, 35] [67, 42, 67, 15, 50, 41, 1, 36, 17, 1, 29, 18, 4, 36, 45, 23, 26, 35, 33, 42, 5, 33, 47, 57, 70, 57, 34, 50], .sq [18, 26, 51, 3, 55, 3, 58, 24, 38, 8, 4, 47, 57, 3, 45, 33, 52, 22, 47, 68, 25, 52, 37, 40, 5, 53, 38] [69, 19, 38, 45, 58, 70, 59, 60, 12, 12, 52, 7, 30, 7, 49, 21, 10, 19, 48, 67, 60, 44, 65, 6, 70, 43, 40, 61], .mb [24, 40, 59, 16, 44, 47, 50, 5, 69, 34, 27, 24, 0, 13, 25, 7, 47, 35, 44, 63, 5, 6, 9, 3, 53, 51, 52] [23, 62, 40, 17, 4, 48, 25, 23, 12, 7, 9, 46, 69, 46, 34, 53, 33, 10, 36, 61, 36, 39, 29, 60, 23, 19, 31, 41], .sq [14, 52, 1, 67, 70, 28, 70, 26, 12, 70, 66, 65, 40, 56, 49, 70, 40, 49, 27, 34, 67, 37, 67, 38, 19, 39, 8] [18, 67, 8, 26, 46, 1, 36, 25, 30, 14, 45, 27, 4, 10, 63, 19, 40, 16, 16, 36, 52, 32, 62, 69, 59, 38, 10, 29], .mb [13, 54, 9, 0, 61, 7, 10, 42, 24, 21, 8, 50, 39, 15, 13, 40, 59, 45, 1, 69, 42, 61, 22, 63, 21, 56, 48] [61, 69, 29, 63, 11, 35, 6, 17, 51, 56, 37, 28, 9, 24, 60, 44, 52, 5, 68, 21, 57, 29, 42, 64, 15, 18, 65, 46]], some ([30, 5, 60, 63, 32, 24, 29, 4, 62, 60, 53, 51, 7, 10, 54, 36, 38, 17, 63, 19, 40, 69, 20, 20, 39, 20, 1], [10, 5, 54, 63, 7, 46, 22, 24, 0, 41, 20, 55, 10, 7, 42, 39, 22, 22, 70, 6, 13, 61, 26, 35, 32, 65, 11, 40]))
  ]⟩
private def frobE12 : FrobEntry := ⟨71, 34, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [64] [7, 35, 22, 42, 52, 17, 47, 31, 46, 61, 68, 26, 70, 69, 21, 70, 41, 41, 66, 53, 61, 53, 68, 46, 34, 26, 11, 42, 62, 34, 28, 33, 26, 66], .mb [35] [36, 45, 67, 25, 66, 38, 66, 34, 14, 25, 5, 9, 31, 9, 35, 26, 7, 49, 66, 14, 32, 9, 68, 51, 18, 46, 42, 14, 16, 34, 36, 5, 45, 51], .sq [14, 43, 64, 66, 56, 35, 32, 70, 0, 13, 43, 17, 48, 43, 41, 13, 58, 47, 21, 21, 6, 70, 9, 1, 34, 39, 29, 8, 39, 46, 34, 46, 40] [4, 3, 65, 64, 44, 35, 61, 15, 37, 3, 67, 31, 35, 24, 59, 55, 51, 19, 10, 64, 36, 30, 48, 63, 10, 4, 67, 70, 28, 14, 1, 31, 43, 24], .mb [45] [26, 63, 34, 8, 34, 26, 27, 24, 54, 10, 2, 52, 7, 58, 31, 35, 45, 41, 41, 4, 37, 30, 29, 16, 27, 66, 55, 10, 67, 63, 47, 12, 16, 65]], none),
    ([.mb [] [26, 63, 34, 8, 34, 26, 27, 24, 54, 10, 2, 52, 7, 58, 31, 35, 45, 41, 41, 4, 37, 30, 29, 16, 27, 66, 55, 10, 67, 63, 47, 12, 16, 65], .sq [67, 21, 46, 53, 64, 50, 27, 59, 12, 17, 25, 5, 70, 68, 68, 49, 51, 64, 15, 32, 39, 62, 58, 57, 7, 10, 63, 40, 6, 51, 21, 48, 32] [41, 9, 20, 44, 15, 28, 1, 50, 12, 28, 3, 16, 4, 53, 27, 42, 37, 16, 55, 52, 3, 20, 60, 0, 13, 62, 47, 38, 20, 25, 56, 2, 26, 24], .sq [48, 64, 51, 40, 39, 53, 38, 69, 65, 50, 6, 5, 58, 36, 38, 12, 38, 15, 43, 45, 7, 45, 50, 66, 48, 49, 11, 2, 49, 55, 62, 64, 15] [0, 8, 53, 70, 65, 52, 48, 68, 64, 70, 54, 19, 29, 24, 25, 3, 34, 30, 9, 19, 19, 38, 28, 55, 32, 12, 6, 65, 41, 22, 18, 46, 33, 23], .sq [55, 11, 37, 20, 34, 63, 57, 27, 60, 27, 5, 5, 31, 45, 16, 14, 0, 66, 26, 44, 39, 57, 70, 30, 57, 27, 0, 22, 8, 53, 30, 8, 60] [16, 69, 2, 35, 70, 69, 43, 42, 55, 43, 52, 57, 6, 56, 44, 46, 16, 27, 30, 12, 1, 33, 53, 34, 16, 30, 42, 52, 69, 23, 18, 31, 1, 44], .sq [44, 37, 4, 70, 11, 3, 23, 6, 63, 65, 57, 49, 70, 41, 7, 6, 34, 48, 62, 15, 32, 12, 4, 20, 40, 36, 60, 35, 34, 64, 56, 49, 9] [70, 34, 45, 23, 5, 15, 34, 26, 61, 21, 70, 33, 3, 64, 38, 67, 19, 25, 70, 45, 67, 13, 49, 4, 48, 8, 67, 54, 8, 56, 20, 67, 51, 58], .mb [12, 20, 32, 58, 62, 66, 11, 33, 24, 23, 7, 56, 40, 53, 9, 29, 54, 3, 16, 8, 31, 41, 30, 61, 45, 61, 54, 13, 4, 45, 70, 9, 22] [33, 31, 35, 29, 38, 61, 33, 53, 53, 19, 3, 19, 11, 24, 21, 57, 45, 27, 12, 55, 21, 42, 70, 36, 14, 68, 12, 35, 31, 57, 40, 38, 70, 41], .sq [25, 48, 39, 56, 22, 48, 61, 32, 52, 63, 58, 61, 46, 44, 31, 3, 20, 49, 68, 22, 15, 4, 57, 57, 13, 13, 0, 32, 54, 55, 65, 53, 19] [70, 27, 43, 43, 38, 63, 36, 58, 11, 63, 12, 0, 12, 33, 19, 33, 56, 27, 14, 4, 7, 67, 9, 18, 2, 9, 48, 48, 49, 64, 35, 45, 41, 68], .mb [50, 2, 64, 28, 3, 55, 57, 17, 43, 34, 58, 29, 46, 46, 31, 27, 16, 43, 29, 53, 54, 40, 42, 49, 11, 3, 41, 57, 11, 43, 4, 61, 16] [66, 32, 8, 56, 39, 37, 70, 48, 1, 50, 31, 37, 5, 4, 11, 21, 29, 23, 49, 44, 70, 8, 58, 69, 50, 17, 44, 21, 13, 49, 9, 24, 43, 38], .sq [34, 48, 8, 61, 38, 17, 40, 19, 64, 32, 68, 17, 49, 18, 54, 6, 0, 3, 52, 42, 52, 28, 68, 17, 6, 16, 30, 3, 30, 39, 13, 45, 45] [62, 30, 11, 54, 57, 67, 62, 49, 10, 43, 52, 38, 63, 61, 16, 4, 14, 57, 21, 58, 26, 43, 41, 56, 35, 0, 5, 12, 44, 64, 58, 9, 35, 58], .mb [40, 65, 69, 61, 14, 69, 18, 46, 27, 53, 45, 38, 27, 17, 18, 53, 30, 43, 70, 42, 18, 53, 16, 11, 56, 16, 25, 28, 8, 13, 17, 47, 22] [10, 19, 52, 14, 64, 24, 18, 23, 40, 66, 4, 52, 6, 59, 7, 7, 52, 42, 37, 18, 1, 19, 2, 28, 45, 50, 17, 66, 29, 40, 50, 64, 46, 6]], some ([29, 65, 29, 37, 55, 63, 59, 62, 67, 19, 28, 64, 37, 52, 55, 62, 53, 18, 40, 20, 47, 61, 70, 67, 12, 39, 28, 61, 16, 22, 13, 45, 63], [54, 38, 12, 63, 60, 5, 50, 69, 0, 3, 67, 65, 40, 34, 0, 41, 66, 53, 39, 32, 52, 3, 7, 36, 65, 63, 30, 49, 50, 61, 56, 12, 63, 37]))
  ]⟩
private def frobE13 : FrobEntry := ⟨83, 17, [2, 3], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [6, 58, 57, 69] [77, 36, 35, 10, 8, 37, 64, 43, 76, 55, 79, 76, 70, 81, 41, 70, 51], .sq [18, 0, 39, 22, 69, 1, 53, 22, 60, 52, 43, 76, 56, 3, 74, 23] [18, 16, 47, 22, 14, 49, 69, 37, 79, 12, 2, 62, 40, 14, 13, 49, 27], .mb [37] [46, 72, 6, 21, 18, 48, 37, 21, 1, 46, 66, 26, 59, 10, 5, 35, 28], .sq [59, 67, 70, 1, 65, 69, 69, 42, 16, 11, 68, 36, 31, 2, 67, 63] [65, 39, 50, 47, 42, 22, 81, 28, 70, 16, 43, 52, 78, 81, 58, 3, 8], .mb [54] [29, 81, 76, 30, 12, 49, 0, 76, 45, 51, 32, 4, 5, 23, 23, 43, 6]], none),
    ([.mb [] [29, 81, 76, 30, 12, 49, 0, 76, 45, 51, 32, 4, 5, 23, 23, 43, 6], .sq [48, 47, 14, 50, 4, 66, 17, 19, 54, 15, 38, 41, 27, 7, 57, 77] [46, 8, 12, 32, 62, 10, 13, 77, 35, 22, 14, 20, 75, 65, 74, 48, 67], .sq [73, 18, 46, 79, 29, 28, 61, 34, 27, 42, 43, 72, 65, 70, 74, 68] [51, 8, 63, 71, 47, 61, 6, 13, 22, 15, 40, 66, 61, 37, 18, 24, 44], .mb [11, 64, 74, 43, 26, 27, 7, 1, 55, 43, 12, 73, 75, 59, 73, 39] [57, 17, 37, 35, 57, 57, 24, 36, 0, 22, 55, 27, 62, 12, 24, 72, 19], .sq [21, 67, 64, 52, 34, 32, 64, 21, 42, 12, 46, 58, 46, 80, 35, 9] [74, 42, 6, 41, 66, 7, 79, 2, 16, 36, 58, 6, 33, 61, 5, 12, 23], .sq [80, 10, 79, 71, 60, 30, 25, 21, 13, 50, 76, 66, 23, 55, 15, 64] [1, 17, 67, 43, 6, 5, 32, 20, 8, 37, 28, 75, 5, 8, 3, 25, 15], .sq [46, 69, 53, 2, 59, 9, 31, 72, 7, 35, 26, 71, 50, 57, 1, 4] [38, 77, 50, 24, 74, 36, 3, 63, 25, 53, 46, 24, 21, 63, 63, 20, 67], .mb [59, 17, 22, 65, 68, 41, 10, 33, 55, 45, 17, 16, 33, 8, 73, 16] [47, 21, 59, 57, 66, 60, 52, 11, 67, 28, 49, 11, 14, 20, 13, 31, 69], .sq [19, 81, 34, 2, 70, 71, 70, 10, 8, 53, 59, 63, 9, 14, 1, 78] [32, 5, 34, 6, 77, 25, 61, 28, 55, 53, 37, 60, 2, 24, 24, 74, 75], .mb [66, 52, 34, 12, 66, 52, 34, 11, 41, 22, 0, 26, 63, 13, 14, 8] [32, 67, 47, 75, 58, 1, 1, 61, 47, 43, 57, 3, 6, 40, 35, 26, 66]], some ([37, 48, 72, 62, 24, 17, 1, 69, 11, 31, 81, 29, 75, 13, 62, 70], [30, 68, 13, 74, 77, 18, 24, 10, 9, 41, 0, 23, 64, 19, 17, 0, 29])),
    ([.mb [] [32, 67, 47, 75, 58, 1, 1, 61, 47, 43, 57, 3, 6, 40, 35, 26, 66], .sq [4, 35, 21, 26, 35, 62, 63, 10, 49, 76, 32, 55, 48, 47, 48, 21] [24, 55, 56, 11, 5, 59, 49, 21, 51, 78, 12, 17, 36, 23, 58, 30, 59], .sq [12, 18, 71, 50, 45, 9, 22, 49, 27, 60, 3, 31, 64, 31, 38, 70] [66, 71, 30, 30, 45, 2, 30, 68, 54, 45, 79, 2, 4, 73, 12, 6, 73], .mb [71, 38, 52, 66, 13, 62, 41, 19, 68, 55, 22, 79, 62, 27, 67, 27] [49, 77, 12, 78, 68, 7, 76, 81, 41, 60, 8, 11, 57, 49, 48, 61, 20], .sq [40, 47, 35, 7, 47, 22, 76, 62, 50, 56, 19, 33, 46, 57, 11, 44] [37, 47, 1, 40, 30, 62, 78, 3, 54, 9, 51, 61, 53, 10, 82, 21, 51], .sq [38, 69, 43, 81, 45, 79, 62, 33, 36, 40, 60, 53, 57, 33, 77, 23] [3, 48, 67, 54, 14, 72, 60, 30, 46, 8, 78, 3, 46, 48, 32, 2, 41], .sq [33, 35, 28, 67, 68, 58, 4, 40, 10, 35, 36, 19, 33, 2, 63, 38] [59, 23, 35, 46, 58, 78, 20, 19, 23, 81, 30, 77, 31, 44, 47, 49, 49], .mb [10, 8, 38, 35, 8, 70, 30, 4, 17, 62, 20, 52, 8, 30, 46, 42] [52, 79, 1, 45, 6, 55, 58, 72, 51, 31, 81, 40, 39, 53, 55, 44, 73], .sq [17, 63, 68, 43, 15, 76, 5, 73, 46, 53, 8, 72, 68, 44, 9, 11] [31, 64, 7, 58, 6, 29, 2, 62, 76, 55, 46, 18, 71, 29, 16, 36, 2], .mb [1, 29, 12, 49, 32, 35, 19, 22, 65, 16, 74, 26, 21, 71, 9, 61] [78, 17, 41, 56, 76, 32, 25, 33, 27, 61, 58, 44, 39, 66, 63, 17, 18]], some ([5, 18, 6, 62, 22, 81, 43, 14, 69, 38, 70, 37, 41, 26, 45, 59], [34, 58, 51, 44, 43, 22, 68, 23, 25, 68, 61, 73, 81, 29, 1, 44, 75]))
  ]⟩
private def frobE14 : FrobEntry := ⟨83, 27, [3, 5], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [71, 38, 44, 8, 82, 40, 38, 5, 35, 50, 6, 69, 62, 23] [12, 21, 0, 21, 69, 54, 20, 60, 4, 18, 12, 70, 23, 71, 46, 13, 67, 70, 75, 82, 49, 46, 78, 50, 44, 37, 58], .mb [6] [77, 24, 37, 11, 47, 16, 40, 71, 81, 29, 62, 29, 48, 72, 14, 67, 57, 45, 25, 3, 80, 74, 32, 12, 16, 81, 49], .sq [79, 22, 29, 35, 52, 13, 33, 57, 2, 18, 49, 71, 69, 26, 57, 62, 76, 60, 9, 72, 77, 30, 3, 18, 17, 28] [40, 14, 81, 3, 68, 23, 81, 12, 13, 49, 69, 8, 62, 75, 38, 18, 6, 45, 17, 32, 72, 30, 20, 34, 66, 3, 27], .mb [40] [43, 37, 10, 16, 38, 19, 68, 6, 69, 69, 38, 44, 55, 29, 27, 12, 7, 53, 77, 35, 74, 45, 75, 78, 1, 36]], none),
    ([.mb [] [43, 37, 10, 16, 38, 19, 68, 6, 69, 69, 38, 44, 55, 29, 27, 12, 7, 53, 77, 35, 74, 45, 75, 78, 1, 36], .sq [6, 72, 33, 34, 59, 51, 35, 64, 31, 12, 42, 64, 64, 76, 13, 61, 43, 7, 23, 6, 82, 58, 4, 11] [17, 51, 32, 27, 76, 28, 54, 78, 58, 40, 33, 43, 29, 40, 57, 80, 35, 49, 40, 65, 27, 64, 24, 42, 77, 43, 18], .sq [38, 49, 19, 52, 54, 52, 28, 26, 72, 50, 6, 49, 76, 77, 61, 77, 13, 56, 31, 74, 30, 79, 12, 17, 82, 65] [2, 18, 79, 80, 8, 11, 49, 51, 6, 19, 71, 41, 82, 37, 51, 2, 58, 56, 62, 71, 23, 9, 41, 46, 72, 35, 74], .mb [21, 2, 42, 45, 65, 10, 79, 77, 72, 47, 22, 60, 23, 75, 72, 34, 44, 70, 55, 4, 49, 68, 47, 53, 18] [65, 58, 34, 4, 14, 57, 44, 9, 38, 71, 36, 64, 55, 30, 52, 22, 20, 41, 50, 30, 63, 39, 37, 62, 51, 23, 60], .sq [47, 61, 15, 8, 34, 68, 68, 6, 47, 39, 41, 3, 79, 37, 76, 41, 40, 80, 54, 15, 51, 11, 17, 79, 81, 49] [28, 20, 76, 73, 1, 74, 11, 5, 55, 71, 4, 55, 36, 38, 48, 53, 53, 75, 75, 4, 17, 56, 44, 74, 25, 27, 43], .sq [75, 6, 59, 68, 6, 52, 18, 25, 44, 71, 11, 10, 63, 51, 36, 69, 26, 21, 69, 16, 13, 38, 16, 35, 52, 31] [45, 19, 78, 69, 24, 36, 43, 28, 28, 55, 14, 61, 56, 79, 10, 42, 19, 0, 28, 56, 24, 82, 64, 66, 32, 73, 26], .sq [3, 25, 60, 51, 39, 59, 10, 31, 56, 39, 82, 10, 29, 76, 29, 77, 71, 0, 21, 24, 54, 73, 79, 30, 72, 27] [30, 31, 75, 33, 12, 60, 26, 10, 36, 42, 73, 43, 14, 42, 57, 61, 40, 40, 18, 19, 81, 46, 80, 9, 78, 67, 47], .mb [36, 54, 74, 80, 14, 44, 74, 35, 34, 4, 14, 41, 27, 35, 26, 58, 16, 6, 54, 78, 80, 80, 1, 26, 72] [9, 54, 71, 33, 18, 77, 16, 59, 65, 41, 39, 73, 2, 74, 59, 34, 0, 19, 12, 13, 24, 37, 45, 51, 14, 51, 6], .sq [19, 82, 5, 81, 14, 30, 4, 62, 15, 69, 75, 47, 14, 19, 1, 58, 52, 54, 15, 63, 18, 16, 7, 33, 40, 81] [62, 15, 60, 20, 27, 16, 27, 24, 26, 44, 14, 64, 77, 70, 27, 69, 15, 70, 63, 54, 77, 22, 81, 31, 19, 82, 38], .mb [41, 21, 3, 72, 0, 39, 66, 52, 54, 81, 33, 59, 0, 34, 33, 73, 20, 49, 67, 3, 79, 40, 30, 36, 7] [52, 12, 30, 68, 1, 28, 22, 44, 37, 78, 30, 8, 13, 47, 37, 12, 21, 11, 20, 61, 44, 74, 35, 2, 77, 43, 47]], none),
    ([.mb [] [52, 12, 30, 68, 1, 28, 22, 44, 37, 78, 30, 8, 13, 47, 37, 12, 21, 11, 20, 61, 44, 74, 35, 2, 77, 43, 47], .sq [14, 81, 52, 10, 26, 81, 74, 43, 71, 53, 57, 25, 19, 14, 14, 12, 8, 14, 74, 67, 53, 40, 74, 67, 14, 11] [34, 33, 36, 49, 59, 60, 62, 52, 23, 70, 54, 73, 47, 3, 18, 42, 65, 75, 73, 12, 37, 71, 61, 19, 10, 55, 6], .sq [20, 10, 22, 6, 32, 46, 5, 11, 40, 39, 42, 27, 66, 55, 78, 32, 64, 68, 21, 11, 51, 52, 46, 37, 65, 81] [57, 33, 47, 27, 26, 72, 1, 16, 0, 18, 70, 11, 15, 22, 36, 72, 11, 75, 42, 39, 37, 37, 53, 77, 37, 78, 81], .mb [52, 66, 73, 42, 13, 60, 6, 70, 31, 40, 24, 43, 33, 47, 12, 2, 30, 43, 80, 52, 56, 34, 55, 59, 69, 79] [7, 31, 72, 16, 23, 60, 6, 4, 32, 79, 17, 9, 77, 16, 35, 1, 41, 45, 10, 39, 64, 42, 56, 41, 57, 53, 18], .sq [47, 14, 35, 75, 9, 48, 42, 11, 69, 8, 7, 16, 23, 32, 34, 31, 1, 37, 38, 63, 61, 27, 0, 52, 62, 65] [2, 16, 40, 34, 45, 23, 22, 43, 33, 60, 18, 72, 8, 32, 29, 45, 14, 0, 74, 7, 39, 64, 15, 37, 39, 25, 81], .sq [23, 58, 5, 14, 62, 33, 4, 80, 69, 59, 51, 80, 15, 23, 65, 13, 33, 81, 25, 25, 25, 54, 70, 49, 23, 9] [64, 52, 35, 18, 10, 11, 32, 34, 7, 12, 22, 17, 44, 31, 36, 34, 9, 52, 27, 0, 58, 18, 41, 17, 41, 28, 43], .sq [65, 5, 30, 6, 59, 0, 22, 76, 80, 39, 60, 30, 57, 39, 20, 80, 47, 35, 14, 81, 15, 69, 32, 17, 38, 31] [47, 58, 61, 30, 39, 66, 78, 58, 10, 11, 37, 67, 68, 53, 22, 42, 45, 24, 45, 49, 44, 67, 44, 3, 37, 73, 64], .mb [65, 13, 6, 53, 30, 26, 32, 20, 67, 71, 68, 41, 79, 65, 29, 17, 45, 70, 35, 55, 48, 56, 45, 48, 25, 45] [55, 45, 21, 23, 16, 72, 82, 22, 26, 1, 27, 13, 32, 69, 23, 47, 70, 45, 45, 37, 49, 55, 27, 67, 67, 39, 36], .sq [5, 76, 10, 38, 37, 27, 14, 25, 72, 5, 38, 80, 42, 28, 1, 50, 33, 37, 48, 2, 43, 42, 52, 16, 18, 11] [32, 70, 36, 35, 71, 57, 57, 60, 70, 16, 17, 31, 45, 5, 38, 69, 0, 38, 67, 14, 34, 14, 33, 79, 33, 32, 40], .mb [35, 66, 9, 44, 11, 78, 39, 38, 0, 43, 73, 56, 43, 62, 14, 67, 47, 11, 11, 12, 26, 16, 28, 64, 61, 80] [52, 44, 15, 33, 38, 7, 29, 68, 56, 69, 82, 8, 11, 53, 6, 35, 19, 66, 80, 59, 82, 11, 28, 10, 38, 76, 70]], some ([10, 28, 74, 55, 53, 74, 69, 29, 16, 43, 55, 31, 2, 38, 58, 34, 13, 32, 2, 55, 67, 22, 66, 36, 18, 20], [11, 53, 50, 7, 39, 67, 11, 25, 67, 32, 63, 32, 77, 79, 61, 15, 1, 64, 70, 7, 18, 71, 11, 32, 59, 65, 17])),
    ([.mb [] [52, 44, 15, 33, 38, 7, 29, 68, 56, 69, 82, 8, 11, 53, 6, 35, 19, 66, 80, 59, 82, 11, 28, 10, 38, 76, 70], .sq [63, 30, 29, 40, 13, 73, 33, 68, 37, 49, 39, 8, 26, 7, 13, 8, 30, 15, 32, 3, 50, 29, 52, 20, 56, 69] [68, 24, 43, 27, 28, 45, 41, 7, 48, 66, 34, 21, 25, 2, 62, 56, 4, 24, 38, 36, 47, 5, 18, 9, 80, 74, 44], .sq [81, 0, 11, 24, 16, 28, 5, 53, 62, 73, 57, 57, 61, 76, 49, 48, 73, 45, 14, 17, 39, 31, 23, 10, 58, 40] [61, 23, 72, 31, 6, 1, 24, 39, 36, 33, 31, 43, 43, 64, 9, 69, 29, 29, 20, 25, 12, 14, 12, 41, 37, 60, 37], .mb [76, 52, 77, 18, 70, 70, 77, 48, 10, 43, 69, 71, 46, 56, 51, 58, 13, 52, 74, 67, 56, 5, 48, 79, 65, 59] [25, 79, 63, 82, 38, 52, 51, 53, 81, 21, 19, 75, 28, 53, 3, 12, 58, 27, 79, 67, 5, 65, 69, 79, 45, 5, 58], .sq [36, 28, 50, 32, 10, 46, 27, 59, 48, 68, 12, 72, 46, 4, 82, 42, 0, 3, 19, 73, 81, 26, 35, 22, 49, 16] [8, 10, 31, 42, 19, 77, 42, 49, 34, 19, 8, 59, 65, 65, 50, 52, 37, 2, 56, 49, 38, 75, 74, 63, 77, 33, 3], .sq [58, 14, 62, 70, 34, 27, 14, 4, 52, 14, 4, 68, 24, 18, 9, 17, 31, 32, 43, 9, 30, 75, 70, 15, 49, 41] [6, 13, 25, 51, 25, 11, 0, 13, 13, 62, 69, 44, 81, 24, 49, 7, 22, 65, 42, 8, 62, 61, 43, 45, 4, 27, 14], .sq [43, 31, 46, 36, 54, 27, 46, 74, 70, 64, 6, 41, 57, 1, 4, 53, 23, 10, 73, 72, 76, 72, 73, 59, 75, 26] [76, 45, 74, 27, 48, 14, 44, 71, 44, 80, 56, 27, 55, 61, 60, 45, 36, 52, 80, 53, 38, 67, 77, 78, 6, 18, 26], .mb [58, 0, 7, 71, 79, 10, 79, 20, 7, 41, 61, 54, 10, 66, 7, 60, 55, 53, 77, 68, 49, 43, 28, 43, 20, 28] [76, 73, 33, 35, 38, 34, 49, 81, 65, 67, 8, 61, 19, 21, 33, 51, 63, 19, 30, 24, 80, 2, 61, 38, 65, 77, 61], .sq [23, 13, 36, 78, 1, 1, 8, 47, 61, 16, 11, 14, 58, 44, 30, 23, 7, 0, 4, 12, 62, 3, 41, 1, 58, 10] [26, 7, 49, 69, 24, 54, 18, 16, 64, 70, 16, 2, 34, 70, 81, 39, 47, 20, 62, 22, 77, 31, 13, 35, 16, 66, 15], .mb [75, 78, 72, 82, 26, 5, 11, 27, 10, 52, 40, 22, 33, 50, 27, 40, 45, 78, 21, 34, 17, 64, 6, 69, 40, 80] [32, 3, 44, 18, 64, 79, 36, 79, 49, 70, 26, 38, 2, 26, 21, 58, 48, 22, 43, 80, 5, 3, 53, 76, 24, 5, 47]], none),
    ([.mb [] [32, 3, 44, 18, 64, 79, 36, 79, 49, 70, 26, 38, 2, 26, 21, 58, 48, 22, 43, 80, 5, 3, 53, 76, 24, 5, 47], .sq [48, 9, 22, 18, 50, 5, 59, 69, 1, 17, 76, 60, 79, 45, 65, 58, 60, 54, 49, 10, 34, 40, 38, 47, 28, 11] [63, 30, 44, 60, 32, 44, 54, 68, 24, 17, 16, 24, 11, 49, 9, 4, 74, 11, 19, 45, 42, 12, 72, 1, 45, 73, 1], .sq [20, 40, 23, 45, 49, 35, 45, 21, 25, 74, 1, 40, 2, 11, 32, 4, 13, 67, 39, 74, 34, 68, 44, 45, 17, 23] [48, 45, 25, 80, 64, 4, 14, 59, 51, 16, 78, 27, 41, 52, 29, 4, 66, 30, 59, 17, 19, 66, 57, 42, 36, 28, 19], .mb [27, 44, 1, 48, 13, 81, 28, 3, 80, 78, 68, 71, 21, 51, 25, 3, 43, 37, 67, 56, 5, 32, 76, 33, 5, 38] [15, 17, 52, 25, 28, 33, 65, 19, 20, 73, 52, 80, 5, 49, 69, 82, 39, 13, 1, 39, 81, 58, 43, 26, 51, 50, 68], .sq [69, 68, 71, 41, 10, 70, 49, 72, 79, 66, 19, 13, 59, 31, 10, 24, 19, 35, 53, 70, 39, 21, 80, 30, 34, 29] [73, 82, 23, 8, 16, 73, 26, 47, 60, 43, 72, 69, 0, 23, 5, 22, 45, 44, 41, 27, 82, 73, 22, 35, 12, 72, 74], .sq [57, 35, 80, 36, 30, 7, 17, 23, 18, 9, 71, 11, 59, 15, 71, 58, 41, 8, 2, 1, 39, 10, 63, 76, 31, 37] [43, 16, 15, 19, 54, 51, 57, 55, 82, 30, 49, 55, 33, 33, 46, 57, 80, 22, 17, 31, 63, 33, 5, 20, 48, 25, 78], .sq [5, 12, 9, 63, 77, 2, 9, 0, 38, 2, 76, 52, 15, 40, 23, 76, 24, 15, 22, 47, 76, 51, 77, 18, 33, 77] [18, 46, 25, 49, 5, 1, 51, 9, 80, 23, 54, 58, 69, 20, 56, 20, 72, 70, 34, 8, 10, 11, 1, 71, 5, 11, 1], .mb [42, 66, 59, 3, 53, 30, 42, 69, 2, 3, 12, 60, 50, 82, 48, 70, 53, 12, 71, 40, 6, 36, 63, 1, 63, 2] [36, 50, 6, 43, 10, 2, 17, 19, 53, 64, 25, 39, 43, 67, 6, 77, 6, 62, 2, 77, 15, 5, 17, 77, 76, 18, 22], .sq [64, 2, 79, 53, 72, 44, 29, 14, 59, 74, 19, 54, 54, 16, 30, 55, 56, 10, 69, 42, 19, 56, 30, 34, 1, 10] [70, 74, 12, 78, 76, 37, 57, 42, 36, 3, 3, 29, 26, 59, 18, 14, 66, 67, 55, 67, 51, 62, 53, 75, 61, 32, 22], .mb [80, 35, 4, 77, 54, 61, 9, 42, 40, 19, 53, 28, 43, 45, 23, 21, 11, 21, 82, 4, 41, 38, 43, 29, 53, 44] [2, 47, 9, 81, 24, 63, 22, 53, 76, 32, 38, 44, 1, 63, 53, 42, 28, 6, 3, 55, 1, 35, 4, 9, 57, 79, 33]], some ([16, 8, 40, 6, 81, 79, 38, 76, 9, 60, 0, 17, 7, 61, 41, 28, 68, 63, 51, 55, 44, 38, 67, 56, 5, 53], [34, 60, 81, 66, 16, 51, 38, 24, 27, 57, 32, 62, 70, 70, 67, 34, 47, 18, 21, 61, 16, 79, 2, 43, 8, 49, 44]))
  ]⟩
private def frobE15 : FrobEntry := ⟨103, 4, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .mb [] [0, 0, 0, 1], .sq [71, 75, 7] [32, 56, 18, 8], .sq [76, 18, 36] [21, 49, 70, 7], .sq [0, 29, 34] [29, 72, 93, 86], .mb [87] [16, 43, 98, 58], .sq [24, 10, 64] [26, 6, 58, 93], .mb [33] [70, 10, 94, 98], .sq [49, 33, 72] [10, 101, 50, 44], .mb [102] [1, 101, 64, 80]], none),
    ([.mb [] [1, 101, 64, 80], .sq [60, 12, 98] [44, 86, 29, 33], .mb [22, 55, 43] [22, 1, 87, 75], .sq [46, 79, 29] [26, 2, 64, 9], .sq [50, 28, 52] [8, 58, 7, 60], .sq [56, 46, 68] [8, 9, 58, 35], .mb [26, 42, 30] [85, 57, 31, 3], .sq [20, 20, 63] [98, 22, 63, 99], .mb [9, 12, 26] [89, 25, 47, 25], .sq [7, 83, 49] [86, 22, 0, 52], .mb [43, 31, 74] [43, 26, 36, 21]], some ([88, 43, 42], [89, 82, 46, 88]))
  ]⟩
private def frobE16 : FrobEntry := ⟨107, 7, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .mb [] [0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 1], .sq [11, 78, 105, 86, 88, 102] [96, 94, 99, 16, 48, 87, 10], .mb [57] [50, 34, 83, 62, 104, 74, 18], .sq [69, 57, 38, 56, 105, 92] [77, 103, 90, 26, 82, 105, 2], .sq [23, 55, 1, 13, 71, 87] [21, 68, 19, 40, 20, 98, 5], .mb [82] [25, 97, 9, 54, 84, 33, 10], .sq [55, 23, 40, 84, 43, 35] [35, 16, 52, 19, 9, 2, 88], .mb [95] [12, 3, 69, 26, 23, 88, 101]], none),
    ([.mb [] [12, 3, 69, 26, 23, 88, 101], .sq [100, 4, 97, 51, 102, 34] [44, 85, 67, 18, 12, 78, 105], .mb [44, 74, 62, 82, 103, 47] [56, 54, 77, 91, 59, 106, 65], .sq [73, 21, 12, 45, 90, 61] [67, 87, 89, 94, 18, 69, 28], .sq [19, 4, 57, 45, 24, 39] [83, 6, 78, 18, 62, 79, 23], .mb [71, 86, 29, 70, 8, 48] [69, 32, 14, 57, 32, 47, 40], .sq [27, 74, 72, 50, 20, 25] [26, 27, 82, 40, 39, 56, 15], .sq [33, 46, 29, 33, 58, 52] [1, 55, 10, 72, 51, 41, 68], .mb [96, 59, 22, 85, 34, 7] [23, 4, 101, 44, 95, 44, 85], .sq [93, 76, 21, 69, 56, 41] [8, 35, 37, 99, 103, 23, 41], .mb [44, 105, 14, 37, 57, 53] [52, 64, 67, 14, 94, 32, 71]], some ([21, 31, 15, 85, 92, 101], [49, 44, 29, 52, 21, 67, 25]))
  ]⟩
private def frobE17 : FrobEntry := ⟨139, 5, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .sq [129, 32, 68, 117] [10, 72, 136, 70, 86], .sq [114, 122, 80, 57] [125, 49, 2, 135, 62], .mb [26] [113, 77, 60, 3, 95], .sq [112, 112, 124, 81] [8, 29, 45, 26, 1], .sq [13, 60, 36, 117] [51, 102, 3, 51, 48], .mb [56] [83, 108, 115, 80, 29], .sq [0, 126, 5, 124] [78, 10, 54, 61, 53], .mb [85] [54, 28, 62, 84, 112]], none),
    ([.mb [] [54, 28, 62, 84, 112], .sq [2, 125, 78, 86] [134, 126, 51, 12, 103], .sq [8, 10, 106, 122] [17, 9, 126, 112, 83], .sq [127, 69, 75, 91] [23, 56, 41, 64, 91], .sq [46, 55, 79, 47] [66, 41, 28, 60, 125], .mb [66, 74, 63, 24] [23, 49, 58, 103, 41], .sq [23, 136, 81, 131] [89, 44, 26, 101, 121], .sq [83, 59, 137, 100] [54, 71, 18, 107, 24], .mb [82, 82, 23, 78] [54, 130, 63, 104, 39], .sq [60, 136, 24, 37] [76, 75, 113, 122, 5], .mb [55, 108, 116, 51] [18, 77, 21, 2, 27]], some ([61, 10, 121, 20], [43, 73, 52, 59, 81]))
  ]⟩
private def frobE18 : FrobEntry := ⟨149, 5, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .sq [73, 119, 6, 5] [76, 39, 19, 144, 80], .mb [102] [47, 60, 0, 139, 91], .sq [7, 112, 58, 132] [116, 122, 67, 88, 17], .sq [96, 90, 6, 104] [99, 73, 19, 31, 8], .mb [40] [109, 8, 84, 31, 130], .sq [115, 2, 1, 17] [144, 9, 49, 1, 92], .sq [105, 124, 1, 4] [69, 50, 11, 123, 111], .mb [108] [41, 17, 35, 103, 137]], none),
    ([.mb [] [41, 17, 35, 103, 137], .sq [135, 42, 126, 124] [56, 95, 43, 99, 121], .sq [35, 147, 79, 46] [121, 2, 57, 41, 108], .sq [46, 108, 130, 61] [142, 100, 92, 40, 12], .mb [21, 110, 85, 25] [139, 20, 96, 128, 110], .sq [144, 36, 32, 6] [105, 41, 0, 107, 109], .sq [52, 52, 27, 103] [96, 51, 60, 19, 53], .mb [13, 68, 138, 98] [49, 1, 84, 142, 120], .sq [99, 26, 73, 33] [67, 74, 56, 143, 88], .sq [73, 34, 60, 129] [95, 57, 45, 135, 82], .mb [33, 118, 65, 146] [137, 60, 134, 131, 114]], some ([29, 23, 2, 20], [52, 61, 1, 97, 81]))
  ]⟩
private def frobE19 : FrobEntry := ⟨167, 23, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .mb [] [0, 0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], .sq [80, 3, 141, 64, 15, 98, 6, 67, 85, 143, 143, 110, 121, 87, 157, 33, 146, 3] [87, 166, 59, 138, 110, 41, 83, 83, 139, 116, 32, 49, 62, 95, 30, 45, 33, 145, 157, 147, 75, 42, 8], .mb [24] [143, 121, 112, 45, 77, 13, 146, 51, 165, 120, 83, 150, 132, 166, 14, 148, 96, 53, 124, 68, 0, 105, 153], .sq [41, 116, 4, 15, 163, 22, 60, 40, 50, 35, 143, 8, 43, 25, 67, 8, 2, 55, 121, 81, 90, 87] [34, 160, 162, 59, 106, 129, 18, 99, 164, 118, 155, 110, 56, 8, 35, 27, 127, 105, 91, 12, 44, 127, 89], .mb [100] [67, 120, 102, 48, 111, 8, 149, 163, 51, 57, 64, 90, 94, 44, 88, 137, 156, 99, 101, 82, 151, 2, 5], .sq [105, 137, 102, 58, 138, 111, 122, 146, 29, 116, 101, 35, 61, 129, 47, 157, 121, 95, 109, 104, 36, 75] [42, 18, 7, 68, 73, 39, 135, 63, 95, 137, 113, 49, 25, 165, 70, 48, 75, 61, 50, 63, 83, 31, 58], .mb [7] [160, 38, 44, 156, 85, 163, 7, 70, 73, 166, 23, 50, 108, 111, 37, 7, 42, 53, 34, 31, 41, 50, 126]], none),
    ([.mb [] [160, 38, 44, 156, 85, 163, 7, 70, 73, 166, 23, 50, 108, 111, 37, 7, 42, 53, 34, 31, 41, 50, 126], .sq [142, 73, 165, 138, 27, 97, 3, 82, 65, 72, 41, 4, 45, 29, 34, 8, 97, 132, 91, 43, 161, 33] [74, 125, 99, 118, 97, 155, 85, 83, 34, 18, 74, 79, 139, 161, 87, 45, 23, 124, 73, 20, 34, 122, 127], .sq [112, 71, 141, 108, 47, 59, 147, 8, 104, 90, 158, 16, 9, 55, 147, 64, 11, 23, 42, 165, 79, 124] [20, 162, 22, 108, 125, 166, 155, 134, 163, 139, 62, 147, 80, 129, 142, 152, 32, 122, 104, 21, 39, 98, 163], .mb [44, 15, 29, 81, 148, 134, 49, 28, 45, 75, 26, 157, 166, 11, 109, 155, 33, 69, 121, 28, 101, 158] [150, 63, 137, 153, 41, 163, 153, 44, 42, 99, 151, 103, 137, 162, 69, 129, 129, 161, 109, 7, 156, 71, 18], .sq [41, 133, 78, 132, 112, 124, 126, 156, 117, 149, 37, 57, 129, 135, 102, 84, 12, 144, 7, 9, 29, 137] [81, 135, 25, 81, 83, 56, 87, 0, 138, 51, 78, 141, 24, 24, 83, 88, 78, 144, 108, 61, 143, 72, 139], .sq [112, 110, 139, 91, 5, 20, 100, 45, 73, 122, 69, 70, 72, 135, 102, 23, 24, 79, 163, 35, 164, 14] [103, 153, 135, 140, 55, 99, 90, 9, 84, 150, 114, 144, 162, 97, 136, 110, 166, 126, 10, 52, 95, 138, 111], .sq [105, 157, 33, 87, 77, 144, 31, 67, 94, 133, 5, 150, 20, 40, 14, 69, 25, 161, 107, 38, 0, 56] [150, 72, 98, 98, 122, 81, 135, 78, 152, 52, 62, 98, 63, 138, 21, 140, 63, 5, 19, 64, 43, 52, 122], .mb [144, 40, 59, 54, 31, 107, 79, 82, 15, 145, 133, 18, 19, 114, 77, 43, 38, 157, 16, 84, 46, 24] [142, 16, 85, 0, 29, 119, 58, 139, 88, 63, 111, 34, 11, 110, 47, 74, 146, 15, 39, 2, 56, 133, 157], .sq [159, 50, 84, 112, 17, 71, 14, 16, 26, 71, 41, 81, 127, 54, 116, 37, 0, 42, 122, 150, 107, 133] [132, 85, 158, 142, 13, 102, 96, 116, 159, 143, 24, 53, 99, 69, 80, 74, 65, 72, 0, 107, 109, 26, 81], .mb [160, 41, 131, 108, 39, 56, 133, 34, 107, 22, 45, 38, 43, 3, 58, 24, 30, 20, 126, 42, 36, 57] [85, 42, 165, 9, 165, 56, 12, 25, 9, 48, 45, 98, 162, 10, 123, 19, 27, 0, 110, 36, 50, 53, 61], .sq [45, 2, 40, 114, 33, 76, 3, 158, 39, 67, 128, 43, 135, 63, 0, 138, 107, 91, 119, 40, 41, 141] [166, 146, 47, 91, 2, 129, 44, 32, 35, 26, 158, 19, 6, 155, 28, 157, 149, 44, 135, 143, 54, 102, 146], .mb [113, 119, 35, 56, 157, 63, 118, 113, 150, 145, 43, 84, 147, 17, 57, 131, 146, 79, 91, 72, 124, 78] [61, 164, 100, 49, 128, 105, 47, 144, 44, 61, 44, 156, 72, 101, 60, 89, 69, 139, 140, 95, 134, 52, 92]], some ([109, 68, 160, 79, 32, 86, 89, 107, 71, 96, 2, 137, 7, 29, 75, 66, 72, 11, 79, 94, 23, 43], [105, 108, 134, 23, 87, 48, 48, 116, 148, 90, 128, 145, 87, 98, 52, 25, 65, 110, 30, 29, 10, 144, 90]))
  ]⟩
private def frobE20 : FrobEntry := ⟨199, 10, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .mb [] [0, 0, 0, 1], .sq [] [0, 0, 0, 0, 0, 0, 1], .sq [6, 120, 35] [193, 114, 111, 196, 34, 187, 130, 36, 132, 20], .sq [183, 145, 177, 51, 122, 127, 153, 169, 70] [52, 52, 46, 73, 135, 168, 182, 177, 108, 21], .sq [178, 44, 172, 46, 140, 9, 103, 143, 112] [138, 167, 26, 21, 83, 24, 62, 53, 19, 92], .mb [36] [163, 149, 27, 190, 17, 63, 166, 9, 148, 107], .sq [123, 145, 101, 33, 47, 26, 19, 74, 128] [178, 93, 126, 170, 86, 42, 34, 176, 150, 163], .mb [133] [66, 191, 18, 157, 111, 189, 47, 98, 35, 55], .sq [138, 135, 114, 53, 64, 161, 49, 51, 7] [39, 12, 23, 124, 30, 27, 53, 195, 130, 114], .mb [10] [189, 31, 150, 157, 145, 135, 177, 182, 144, 66]], none),
    ([.mb [] [189, 31, 150, 157, 145, 135, 177, 182, 144, 66], .sq [197, 17, 15, 37, 177, 162, 161, 169, 26] [102, 81, 54, 110, 106, 23, 147, 31, 40, 123], .mb [160, 167, 56, 159, 89, 123, 95, 154, 157] [14, 67, 66, 108, 173, 43, 153, 56, 196, 91], .sq [164, 22, 101, 71, 32, 96, 115, 107, 91] [32, 91, 44, 168, 184, 195, 154, 37, 43, 164], .sq [2, 101, 176, 36, 189, 25, 106, 59, 90] [27, 30, 82, 64, 17, 4, 0, 198, 69, 145], .sq [135, 159, 143, 178, 129, 82, 121, 147, 172] [196, 159, 115, 107, 96, 119, 93, 93, 156, 100], .sq [69, 161, 36, 36, 141, 62, 27, 117, 158] [139, 183, 185, 125, 12, 173, 87, 133, 26, 15], .mb [12, 109, 61, 126, 15, 5, 129, 138, 24] [190, 52, 94, 165, 177, 126, 194, 120, 97, 111], .sq [183, 70, 133, 139, 109, 160, 18, 27, 2] [97, 161, 45, 188, 176, 86, 100, 47, 150, 1], .mb [33, 131, 161, 78, 17, 43, 51, 66, 121] [191, 165, 97, 182, 19, 62, 148, 128, 77, 63], .sq [180, 144, 130, 32, 102, 53, 98, 149, 13] [83, 57, 12, 168, 106, 132, 189, 90, 151, 8], .mb [80, 94, 88, 164, 131, 48, 73, 163, 172] [85, 54, 73, 80, 19, 112, 6, 137, 98, 93]], some ([3, 54, 122, 133, 95, 36, 44, 78, 39], [7, 83, 166, 19, 141, 191, 5, 29, 89, 148]))
  ]⟩
private def frobE21 : FrobEntry := ⟨269, 4, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [218] [51, 225, 185, 265], .sq [109, 196, 260] [71, 136, 208, 129], .sq [3, 195, 4] [196, 163, 66, 36], .sq [35, 243, 78] [183, 157, 112, 47], .mb [24] [245, 267, 244, 193], .sq [259, 233, 248] [48, 97, 54, 215], .mb [64] [205, 3, 60, 1], .sq [62, 2, 218] [268, 100, 211, 1], .sq [59, 202, 218] [211, 208, 227, 79], .mb [6] [263, 232, 28, 180]], none),
    ([.mb [] [263, 232, 28, 180], .sq [24, 249, 67] [12, 10, 176, 46], .sq [32, 226, 222] [112, 126, 167, 74], .sq [103, 234, 215] [67, 240, 226, 117], .sq [157, 246, 185] [28, 49, 191, 167], .sq [41, 67, 133] [205, 265, 267, 201], .mb [196, 230, 160] [188, 158, 127, 253], .sq [18, 172, 125] [87, 119, 23, 66], .mb [50, 26, 177] [235, 251, 75, 201], .sq [166, 136, 89] [183, 55, 46, 128], .sq [155, 112, 199] [247, 251, 71, 238], .mb [28, 247, 247] [104, 235, 74, 94]], some ([186, 92, 260], [156, 226, 181, 17]))
  ]⟩
private def frobE22 : FrobEntry := ⟨271, 5, [2], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .sq [217, 168, 222, 268] [54, 194, 190, 151, 269], .sq [239, 188, 261, 259] [238, 242, 179, 98, 113], .sq [228, 19, 9, 175] [48, 216, 215, 221, 5], .mb [256] [15, 269, 205, 197, 122], .sq [199, 101, 184, 63] [26, 141, 57, 208, 191], .mb [240] [31, 13, 46, 74, 166], .sq [232, 222, 157, 258] [187, 183, 215, 113, 104], .mb [230] [41, 231, 171, 220, 5], .sq [241, 268, 34, 196] [85, 146, 109, 138, 152], .mb [86] [185, 191, 191, 158, 1]], none),
    ([.mb [] [185, 191, 191, 158, 1], .sq [126, 244, 87, 268] [224, 115, 184, 32, 229], .sq [52, 91, 218, 128] [260, 22, 262, 257, 151], .sq [67, 89, 31, 160] [54, 102, 238, 1, 211], .sq [81, 158, 110, 40] [125, 17, 252, 221, 33], .sq [136, 267, 170, 256] [42, 10, 225, 80, 164], .mb [267, 225, 166, 50] [186, 239, 88, 174, 235], .sq [46, 167, 96, 177] [133, 187, 0, 158, 261], .mb [6, 191, 149, 30] [209, 207, 77, 144, 202], .sq [236, 174, 38, 80] [85, 238, 123, 261, 29], .mb [137, 32, 39, 184] [141, 76, 28, 214, 224], .sq [69, 216, 74, 148] [29, 37, 114, 211, 128], .mb [27, 136, 173, 158] [189, 143, 85, 164, 232]], some ([125, 162, 38, 10], [61, 151, 128, 74, 169]))
  ]⟩
private def frobE23 : FrobEntry := ⟨293, 7, [4], [
    ([.mb [] [0, 1], .sq [] [0, 0, 1], .sq [] [0, 0, 0, 0, 1], .sq [88, 232] [205, 99, 7, 72, 177, 234, 263], .mb [72] [221, 23, 185, 292, 158, 195, 162], .sq [173, 143, 95, 121, 188, 68] [30, 169, 58, 273, 258, 199, 201], .sq [91, 251, 51, 78, 63, 255] [223, 226, 276, 158, 213, 24, 11], .sq [180, 126, 282, 238, 122, 237] [32, 9, 184, 43, 256, 247, 279], .mb [268] [25, 201, 264, 24, 5, 30, 272], .sq [54, 263, 123, 84, 226, 55] [278, 128, 97, 166, 236, 205, 76], .sq [178, 195, 48, 155, 157, 143] [47, 24, 213, 52, 78, 107, 46], .mb [124] [169, 287, 107, 69, 135, 109, 276]], none),
    ([.mb [] [169, 287, 107, 69, 135, 109, 276], .sq [204, 142, 105, 9, 104, 244] [229, 49, 252, 139, 189, 78, 138], .sq [201, 185, 238, 230, 223, 61] [86, 189, 184, 175, 162, 152, 164], .sq [207, 98, 227, 170, 118, 144] [157, 23, 248, 188, 212, 65, 204], .mb [138, 194, 210, 3, 38, 2] [25, 107, 56, 157, 186, 186, 223], .sq [116, 17, 169, 271, 284, 253] [216, 189, 136, 261, 135, 244, 50], .sq [263, 118, 236, 63, 290, 153] [99, 103, 208, 167, 3, 213, 153], .sq [87, 130, 240, 142, 61, 133] [45, 291, 94, 189, 91, 208, 240], .mb [66, 150, 139, 263, 144, 123] [214, 3, 252, 220, 278, 187, 142], .sq [2, 123, 91, 47, 137, 10] [86, 163, 24, 219, 20, 205, 190], .sq [235, 130, 270, 27, 68, 88] [129, 6, 78, 278, 122, 13, 279], .mb [3, 27, 246, 15, 56, 132] [116, 181, 73, 246, 57, 289, 128]], none),
    ([.mb [] [116, 181, 73, 246, 57, 289, 128], .sq [202, 195, 27, 87, 287, 292] [69, 185, 56, 211, 291, 206, 220], .sq [200, 29, 116, 252, 22, 161] [166, 123, 128, 187, 233, 193, 40], .sq [129, 156, 273, 249, 22, 262] [178, 42, 50, 46, 61, 194, 219], .mb [219, 187, 132, 157, 217, 289] [212, 286, 41, 159, 134, 135, 10], .sq [176, 252, 5, 76, 269, 53] [232, 79, 170, 125, 206, 55, 23], .sq [282, 179, 0, 76, 46, 254] [216, 67, 190, 86, 108, 261, 285], .sq [40, 213, 99, 20, 184, 198] [29, 274, 285, 199, 29, 232, 74], .mb [116, 93, 249, 255, 4, 4] [25, 152, 131, 64, 216, 39, 256], .sq [184, 199, 45, 203, 2, 289] [148, 262, 99, 0, 257, 160, 23], .sq [217, 73, 226, 169, 174, 254] [5, 254, 130, 111, 188, 147, 32], .mb [160, 205, 157, 20, 153, 73] [127, 134, 113, 188, 81, 233, 64]], none),
    ([.mb [] [127, 134, 113, 188, 81, 233, 64], .sq [174, 235, 0, 261, 31, 73] [133, 8, 165, 253, 242, 241, 135], .sq [17, 151, 190, 161, 212, 210] [92, 233, 120, 140, 178, 12, 275], .sq [287, 130, 252, 287, 73, 160] [266, 28, 57, 223, 69, 36, 285], .mb [236, 121, 269, 165, 182, 174] [144, 132, 86, 16, 4, 227, 245], .sq [141, 290, 208, 58, 260, 96] [85, 183, 261, 282, 208, 28, 35], .sq [243, 86, 247, 61, 253, 283] [243, 11, 48, 27, 207, 165, 48], .sq [188, 178, 149, 117, 70, 96] [261, 135, 9, 276, 88, 140, 224], .mb [25, 194, 280, 48, 114, 109] [13, 188, 23, 190, 263, 223, 141], .sq [1, 245, 286, 251, 228, 279] [168, 42, 236, 39, 257, 58, 108], .sq [235, 180, 223, 133, 282, 193] [154, 96, 47, 3, 206, 93, 76], .mb [100, 50, 42, 180, 17, 105] [120, 165, 261, 273, 87, 271, 198]], some ([179, 41, 56, 156, 136, 260], [62, 74, 241, 230, 188, 30, 4]))
  ]⟩
private def frobBatch0 : List FrobEntry := [frobE0, frobE1, frobE2, frobE3, frobE4, frobE5]
private theorem frobBatch0_ok : frobBatch0.all checkFrobEntry = true := by decide +kernel
private def frobBatch1 : List FrobEntry := [frobE6, frobE7, frobE8, frobE9, frobE10, frobE11]
private theorem frobBatch1_ok : frobBatch1.all checkFrobEntry = true := by decide +kernel
private def frobBatch2 : List FrobEntry := [frobE12, frobE13, frobE14, frobE15, frobE16, frobE17]
private theorem frobBatch2_ok : frobBatch2.all checkFrobEntry = true := by decide +kernel
private def frobBatch3 : List FrobEntry := [frobE18, frobE19, frobE20, frobE21, frobE22, frobE23]
private theorem frobBatch3_ok : frobBatch3.all checkFrobEntry = true := by decide +kernel
private def frobTable : List FrobEntry := frobBatch0 ++ frobBatch1 ++ frobBatch2 ++ frobBatch3
private theorem frobTable_ok : frobTable.all checkFrobEntry = true := by
  simp only [frobTable, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨frobBatch0_ok, frobBatch1_ok⟩, frobBatch2_ok⟩, frobBatch3_ok⟩
private def frobKeys : List (ℕ × ℕ × List ℕ) := [(11, 3, [2, 5]), (13, 2, [3, 5]), (19, 4, [2]), (29, 4, [2]), (31, 5, [2]), (37, 8, [2]), (37, 11, [2, 3]), (41, 6, [2, 3]), (41, 7, [2, 4]), (59, 8, [2]), (61, 22, [2, 5]), (71, 28, [4]), (71, 34, [2]), (83, 17, [2, 3]), (83, 27, [3, 5]), (103, 4, [2]), (107, 7, [2]), (139, 5, [2]), (149, 5, [2]), (167, 23, [2]), (199, 10, [2]), (269, 4, [2]), (271, 5, [2]), (293, 7, [4])]
private theorem frobKeys_sound : ∀ x ∈ frobKeys, ∀ k ∈ x.2.2, IsCoprime (ap (ZMod x.1) x.2.1) (X ^ (x.1 ^ k) - X) := by
  have hmap : frobTable.map (fun e => (e.p, e.deg, e.ks)) = frobKeys := rfl
  intro x hx k hk
  rw [← hmap, List.mem_map] at hx
  obtain ⟨e, he_mem, rfl⟩ := hx
  exact checkFrobEntry_sound (List.all_eq_true.mp frobTable_ok e he_mem) k hk

private def frobLookup (p deg k : ℕ) : Bool :=
  frobKeys.any (fun e => e.1 == p && e.2.1 == deg && e.2.2.contains k)

private theorem frobLookup_sound {p deg k : ℕ} (h : frobLookup p deg k = true) :
    IsCoprime (ap (ZMod p) deg) (X ^ (p ^ k) - X) := by
  simp only [frobLookup, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨e, he_mem, ⟨rfl, rfl⟩, hk⟩ := h
  exact frobKeys_sound e he_mem k hk

private def checkK (p deg k : ℕ) : Bool :=
  if k == 1 then noRootBool p (apCoeffs deg p) else frobLookup p deg k

private theorem checkK_sound {p deg k : ℕ} [Fact p.Prime] (h : checkK p deg k = true) :
    IsCoprime (ap (ZMod p) deg) (X ^ (p ^ k) - X) := by
  unfold checkK at h
  split_ifs at h with hk1
  · have : k = 1 := by simpa using hk1
    subst this
    rw [← polyOf_apCoeffs]
    exact noRootBool_sound h
  · exact frobLookup_sound h

private def fastApRemP2 (n p q : ℕ) (M : List ℕ) : List ℕ :=
  match q, M with
  | 1, [m0, _] => [apEval1P2 n p m0]
  | 2, [m0, m1, _] => apEval2P2 n p m0 m1
  | _, _ => apRemModP2 n p M

private theorem fastApRemP2_dvd (n : ℕ) {p : ℕ} (hp : p ≠ 0) (q : ℕ) (M : List ℕ)
    (hq1 : 1 ≤ q) (hM_len : M.length = q + 1) (hM_last : M.getLastD 0 = 1) :
    polyOf (p ^ 2) M ∣ ap (ZMod (p ^ 2)) n - polyOf (p ^ 2) (fastApRemP2 n p q M) := by
  match q, M with
  | 1, [m0, m1] =>
    have hm1 : m1 = 1 := by simpa [List.getLastD] using hM_last
    subst hm1
    simpa [fastApRemP2, polyOf] using apEval1P2_dvd n hp m0
  | 2, [m0, m1, m2] =>
    have hm2 : m2 = 1 := by simpa [List.getLastD] using hM_last
    subst hm2
    exact apEval2P2_dvd n hp m0 m1
  | 0, _ => omega
  | 1, [] => simp at hM_len
  | 1, [_] => simp at hM_len
  | 1, _ :: _ :: _ :: _ => simp at hM_len
  | 2, [] => simp at hM_len
  | 2, [_] => simp at hM_len
  | 2, [_, _] => simp at hM_len
  | 2, _ :: _ :: _ :: _ :: _ => simp at hM_len
  | _ + 3, M => exact apRemModP2_dvd n hp M (by omega) hM_last

private def checkProtModP2 (n p q : ℕ) (M : List ℕ) : Bool :=
  match q, M with
  | 1, [m0, _] =>
    let v := apEval1P2 n p m0
    v % p == 0 && (v / p) % p != 0
  | _, _ =>
    let rem2 := fastApRemP2 n p q M
    rem2.all (fun x => x % p == 0) && polyCoprime p M (rem2.map (· / p))

private theorem checkProtModP2_sound {n p q : ℕ} [hp : Fact p.Prime] {M : List ℕ}
    (hq1 : 1 ≤ q) (hM_len : M.length = q + 1) (hM_last : M.getLastD 0 = 1)
    (h : checkProtModP2 n p q M = true) :
    ∃ R : ℤ[X],
      (polyOfInt M).map (red (p ^ 2)) ∣
        ap (ZMod (p ^ 2)) n - C (p : ZMod (p ^ 2)) * R.map (red (p ^ 2)) ∧
      IsCoprime ((polyOfInt M).map (red p)) (R.map (red p)) := by
  match q, M with
  | 1, [m0, m1] =>
    have hm1 : m1 = 1 := by simpa [List.getLastD] using hM_last
    subst hm1
    simp only [checkProtModP2, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨hdiv, hndiv⟩ := h
    set v := apEval1P2 n p m0
    refine ⟨polyOfInt [v / p], ?_, ?_⟩
    · rw [polyOfInt_map]
      have hdvd := apEval1P2_dvd n hp.out.ne_zero m0
      have hv_eq : C (v : ZMod (p ^ 2)) = C (p : ZMod (p ^ 2)) * (polyOfInt [v / p]).map (red (p ^ 2)) := by
        have h1 := polyOf_div_p p [v] (by simp [hdiv])
        simpa [polyOf] using h1
      rwa [← hv_eq]
    · rw [polyOfInt_map, polyOfInt_map]
      have hne : ((v / p : ℕ) : ZMod p) ≠ 0 := by
        intro hz
        exact hndiv (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
      refine ⟨0, C (((v / p : ℕ) : ZMod p)⁻¹), ?_⟩
      simp only [polyOf, mul_zero, add_zero, zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hne, map_one]
  | 0, _ => omega
  | 1, [] => simp at hM_len
  | 1, [_] => simp at hM_len
  | 1, _ :: _ :: _ :: _ => simp at hM_len
  | q' + 2, M =>
    simp only [checkProtModP2, Bool.and_eq_true] at h
    obtain ⟨hdiv, hcop⟩ := h
    set rem2 := fastApRemP2 n p (q' + 2) M
    refine ⟨polyOfInt (rem2.map (· / p)), ?_, ?_⟩
    · rw [polyOfInt_map, ← polyOf_div_p p rem2 hdiv]
      exact fastApRemP2_dvd n hp.out.ne_zero (q' + 2) M (by omega) hM_len hM_last
    · rw [polyOfInt_map, polyOfInt_map]
      exact polyCoprime_sound hcop

inductive PrimeRule where
  | lucas (p : ℕ) (ksq ksr : List ℕ)
  | lucasUnprot (p : ℕ) (ks : List ℕ) (bound : ℕ)
  | plain (p : ℕ) (ks : List ℕ) (bound : ℕ)

def checkRule (n : ℕ) : PrimeRule → Bool
  | .lucas p ksq ksr =>
    let q := n / p
    let r := n % p
    let M := makeMonic p (apCoeffs q p)
    let fr := apCoeffs r p
    isPrimeBool p && 3 ≤ p && 1 ≤ q && 2 * q < p && 2 * r < p &&
    (r == 0 || polyCoprime p M fr) &&
    checkProtModP2 n p q M &&
    ksq.all (fun k => checkK p q k) &&
    ksr.all (fun k => checkK p r k)
  | .lucasUnprot p ks _ =>
    let q := n / p
    let r := n % p
    isPrimeBool p && 3 ≤ p && 1 ≤ q && 2 * q < p && 2 * r < p &&
    ks.all (fun k => checkK p q k && (r == 0 || checkK p r k))
  | .plain p ks _ =>
    let fn := apCoeffs n p
    isPrimeBool p &&
    fn.getD n 0 % p != 0 &&
    ks.all (fun k => checkK p n k)

def ruleAllowsFn (n : ℕ) : PrimeRule → (ℕ → Bool)
  | .lucas p ksq ksr =>
    let q := n / p
    let r := n % p
    let dpq := reachDP ksq q
    let dpr := reachDP ksr r
    fun d =>
      let dq := d / p
      let dr := d % p
      dq ≤ q && dpq.getD dq false && dpq.getD (q - dq) false &&
      dr ≤ r && dpr.getD dr false && dpr.getD (r - dr) false
  | .lucasUnprot _ ks bound =>
    let dp := reachDP ks bound
    fun d => if d ≤ bound then dp.getD d false else true
  | .plain _ ks bound =>
    let dp := reachDP ks bound
    fun d => if d ≤ bound then dp.getD d false else true

private theorem ruleAllowsFn_sound {n : ℕ} {rule : PrimeRule} (hchk : checkRule n rule = true)
    (g h : ℤ[X]) (hgh : ap ℤ n = g * h) :
    ruleAllowsFn n rule g.natDegree = true := by
  cases rule with
  | lucas p ksq ksr =>
    simp only [checkRule, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp_b, hp3⟩, hq1⟩, h2q⟩, h2r⟩, hcop_r⟩, hprot_b⟩, hfq_k⟩, hfr_k⟩ := hchk
    have : Fact p.Prime := ⟨isPrimeBool_sound hp_b⟩
    set q := n / p
    set r := n % p
    have hn_eq : q * p + r = n := by rw [mul_comm]; exact Nat.div_add_mod n p
    have hluc : ap (ZMod p) n = ap (ZMod p) r * (ap (ZMod p) q) ^ p := by
      rw [← hn_eq]; exact lucas_ap q r h2r
    set M := makeMonic p (apCoeffs q p)
    have ⟨hM_len, hM_last, c, hc_ne, hM_poly⟩ := makeMonic_spec (p := p) q h2q
    have hM_ne : M ≠ [] := List.ne_nil_of_length_pos (by rw [hM_len]; omega)
    have hM_monic : (polyOfInt M).Monic :=
      polyOfInt_monic hM_ne (by rwa [← getLastD_eq_getLast hM_ne 0])
    have hM_map : (polyOfInt M).map (red p) = C c * ap (ZMod p) q := by
      rw [polyOfInt_map, hM_poly]
    have hfac : ap (ZMod p) n = C (c⁻¹ ^ p) * ((polyOfInt M).map (red p)) ^ p * ap (ZMod p) r := by
      rw [hluc, hM_map, mul_pow, ← C_pow]
      have hcinv : C (c⁻¹ ^ p) * C (c ^ p) = (1 : (ZMod p)[X]) := by
        rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hc_ne, one_pow, map_one]
      calc ap (ZMod p) r * ap (ZMod p) q ^ p
          = (C (c⁻¹ ^ p) * C (c ^ p)) * (ap (ZMod p) q ^ p * ap (ZMod p) r) := by rw [hcinv]; ring
        _ = C (c⁻¹ ^ p) * (C (c ^ p) * ap (ZMod p) q ^ p) * ap (ZMod p) r := by ring
    have hdeg_q : (ap (ZMod p) q).natDegree = q := ap_deg_zmod_of_lt h2q
    have hdeg_r : (ap (ZMod p) r).natDegree = r := ap_deg_zmod_of_lt h2r
    have hdeg_n : (ap (ZMod p) n).natDegree = n := by
      rw [hluc, natDegree_mul (ap_ne_zero (ZMod p) r) (pow_ne_zero p (ap_ne_zero (ZMod p) q)),
        natDegree_pow, hdeg_r, hdeg_q]
      linarith
    have hcopMT : IsCoprime ((polyOfInt M).map (red p)) (ap (ZMod p) r) := by
      rw [polyOfInt_map]
      rcases hcop_r with hr0 | hcop_b
      · rw [hr0, ap_zero]; exact isCoprime_one_right
      · simpa [polyOf_apCoeffs] using polyCoprime_sound hcop_b
    obtain ⟨R, hrem_dvd, hcopMR⟩ := checkProtModP2_sound hq1 hM_len hM_last hprot_b
    obtain ⟨gq, gr, hgq, hgr, hdeg_g⟩ := protected_pow_deg_split (p := p) (n := n) (E := p)
      (by omega) (polyOfInt M) R (ap (ZMod p) r) (c⁻¹ ^ p) (pow_ne_zero p (inv_ne_zero hc_ne))
      hM_monic hfac hdeg_n hcopMT hrem_dvd hcopMR g h hgh
    have hgr_le : gr.natDegree ≤ r := by
      rw [← hdeg_r]; exact natDegree_le_of_dvd hgr (ap_ne_zero (ZMod p) r)
    have hgr_lt : gr.natDegree < p := by omega
    have hdiv_g : g.natDegree / p = gq.natDegree := by
      rw [hdeg_g, Nat.mul_add_div (Fact.out : p.Prime).pos, Nat.div_eq_of_lt hgr_lt, add_zero]
    have hmod_g : g.natDegree % p = gr.natDegree := by
      rw [hdeg_g, Nat.mul_add_mod, Nat.mod_eq_of_lt hgr_lt]
    have hM_deg : ((polyOfInt M).map (red p)).natDegree = q := by
      rw [hM_map, natDegree_C_mul hc_ne, hdeg_q]
    have hreach_q : degReachable ksq q gq.natDegree = true := by
      rw [← hM_deg]
      apply degReachable_of_dvd (hM_monic.map (red p)).ne_zero hgq
      intro k hk
      rw [hM_map]
      have hck := checkK_sound (hfq_k k hk)
      have hcu : IsCoprime (C c) (X ^ (p ^ k) - X) :=
        ⟨C c⁻¹, 0, by simp [← map_mul, inv_mul_cancel₀ hc_ne]⟩
      exact hcu.mul_left hck
    have hreach_r : degReachable ksr r gr.natDegree = true := by
      rw [← hdeg_r]
      apply degReachable_of_dvd (ap_ne_zero (ZMod p) r) hgr
      intro k hk
      exact checkK_sound (hfr_k k hk)
    simp only [degReachable, Bool.and_eq_true, decide_eq_true_eq] at hreach_q hreach_r
    simp only [ruleAllowsFn, Bool.and_eq_true, decide_eq_true_eq, hdiv_g, hmod_g]
    exact ⟨⟨⟨⟨⟨hreach_q.1.1, hreach_q.1.2⟩, hreach_q.2⟩, hreach_r.1.1⟩, hreach_r.1.2⟩, hreach_r.2⟩
  | lucasUnprot p ks bound =>
    simp only [checkRule, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨hp_b, hp3⟩, hq1⟩, h2q⟩, h2r⟩, hks⟩ := hchk
    have : Fact p.Prime := ⟨isPrimeBool_sound hp_b⟩
    set q := n / p
    set r := n % p
    have hn_eq : q * p + r = n := by rw [mul_comm]; exact Nat.div_add_mod n p
    have hluc : ap (ZMod p) n = ap (ZMod p) r * (ap (ZMod p) q) ^ p := by
      rw [← hn_eq]; exact lucas_ap q r h2r
    have hdeg_n : (ap (ZMod p) n).natDegree = n := by
      rw [hluc, natDegree_mul (ap_ne_zero (ZMod p) r) (pow_ne_zero p (ap_ne_zero (ZMod p) q)),
        natDegree_pow, ap_deg_zmod_of_lt h2r, ap_deg_zmod_of_lt h2q]
      linarith
    have hnz_p : g.map (red p) * h.map (red p) ≠ 0 := by
      rw [← Polynomial.map_mul, ← hgh, ap_map]; exact ap_ne_zero (ZMod p) n
    have hnz_z : g * h ≠ 0 := hgh ▸ ap_ne_zero ℤ n
    have hg_deg : (g.map (red p)).natDegree = g.natDegree := by
      have s1 := congrArg Polynomial.natDegree (by rw [← Polynomial.map_mul, ← hgh, ap_map] :
        g.map (red p) * h.map (red p) = ap (ZMod p) n)
      rw [hdeg_n, natDegree_mul (left_ne_zero_of_mul hnz_p) (right_ne_zero_of_mul hnz_p)] at s1
      have s2 := congrArg Polynomial.natDegree hgh
      rw [ap_deg, natDegree_mul (left_ne_zero_of_mul hnz_z) (right_ne_zero_of_mul hnz_z)] at s2
      have bg := natDegree_map_le (f := red p) (p := g)
      have bh := natDegree_map_le (f := red p) (p := h)
      omega
    have hgdvd : g.map (red p) ∣ ap (ZMod p) n := by
      rw [← ap_map (red p), hgh, Polynomial.map_mul]; exact dvd_mul_right _ _
    simp only [ruleAllowsFn]
    split_ifs with hle
    · rw [← hg_deg]
      apply reachDP_of_factors (g.map (red p)) (left_ne_zero_of_mul hnz_p) (by omega)
      intro u hu hug
      have huf : u ∣ ap (ZMod p) n := hug.trans hgdvd
      simp only [degAllowed, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
      refine ⟨hu.natDegree_pos.ne', fun k hk hmod0 => ?_⟩
      obtain ⟨hcq, hcr⟩ := hks k hk
      have hcq' := checkK_sound hcq
      have hcr' : IsCoprime (ap (ZMod p) r) (X ^ (p ^ k) - X) := by
        rcases hcr with hr0 | hcr_b
        · rw [hr0, ap_zero]; exact isCoprime_one_left
        · exact checkK_sound hcr_b
      have hcop : IsCoprime (ap (ZMod p) n) (X ^ (p ^ k) - X) := by
        rw [hluc]; exact hcr'.mul_left hcq'.pow_left
      exact no_irred_dvd_of_coprime_frob hcop hu huf (Nat.dvd_of_mod_eq_zero hmod0)
    · rfl
  | plain p ks bound =>
    simp only [checkRule, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hchk
    obtain ⟨⟨hp_b, hlc_b⟩, hks⟩ := hchk
    have : Fact p.Prime := ⟨isPrimeBool_sound hp_b⟩
    have hlc_ne : (ap (ZMod p) n).coeff n ≠ 0 := by
      rw [← polyOf_apCoeffs, coeff_polyOf]
      intro hz
      exact hlc_b (Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    have hdeg_n : (ap (ZMod p) n).natDegree = n := by
      apply natDegree_eq_of_le_of_coeff_ne_zero
      · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by
          simp [ap_coeff, Nat.choose_eq_zero_of_lt hk])
      · exact hlc_ne
    have hnz_p : g.map (red p) * h.map (red p) ≠ 0 := by
      rw [← Polynomial.map_mul, ← hgh, ap_map]; exact ap_ne_zero (ZMod p) n
    have hnz_z : g * h ≠ 0 := hgh ▸ ap_ne_zero ℤ n
    have hg_deg : (g.map (red p)).natDegree = g.natDegree := by
      have s1 := congrArg Polynomial.natDegree (by rw [← Polynomial.map_mul, ← hgh, ap_map] :
        g.map (red p) * h.map (red p) = ap (ZMod p) n)
      rw [hdeg_n, natDegree_mul (left_ne_zero_of_mul hnz_p) (right_ne_zero_of_mul hnz_p)] at s1
      have s2 := congrArg Polynomial.natDegree hgh
      rw [ap_deg, natDegree_mul (left_ne_zero_of_mul hnz_z) (right_ne_zero_of_mul hnz_z)] at s2
      have bg := natDegree_map_le (f := red p) (p := g)
      have bh := natDegree_map_le (f := red p) (p := h)
      omega
    have hgdvd : g.map (red p) ∣ ap (ZMod p) n := by
      rw [← ap_map (red p), hgh, Polynomial.map_mul]; exact dvd_mul_right _ _
    simp only [ruleAllowsFn]
    split_ifs with hle
    · rw [← hg_deg]
      apply reachDP_of_factors (g.map (red p)) (left_ne_zero_of_mul hnz_p) (by omega)
      intro u hu hug
      have huf : u ∣ ap (ZMod p) n := hug.trans hgdvd
      simp only [degAllowed, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
      refine ⟨hu.natDegree_pos.ne', fun k hk hmod0 => ?_⟩
      exact no_irred_dvd_of_coprime_frob (checkK_sound (hks k hk)) hu huf (Nat.dvd_of_mod_eq_zero hmod0)
    · rfl

def checkShift (n p : ℕ) : Bool :=
  let M := makeMonic p (apCoeffs 1 p)
  isPrimeBool p && 5 ≤ p && n == p + 1 &&
  checkProtModP2 n p 1 M

theorem checkShift_sound {n p : ℕ} (hchk : checkShift n p = true) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  simp only [checkShift, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hp_b, hp5⟩, hn_eq⟩, hprot_b⟩ := hchk
  have : Fact p.Prime := ⟨isPrimeBool_sound hp_b⟩
  have h21 : 2 * 1 < p := by omega
  have hluc : ap (ZMod p) n = (ap (ZMod p) 1) ^ (p + 1) := by
    have h1 := lucas_ap (p := p) 1 1 h21
    rw [one_mul] at h1
    rw [hn_eq, h1, pow_succ']
  set M := makeMonic p (apCoeffs 1 p)
  have ⟨hM_len, hM_last, c, hc_ne, hM_poly⟩ := makeMonic_spec (p := p) 1 h21
  have hM_ne : M ≠ [] := List.ne_nil_of_length_pos (by rw [hM_len]; omega)
  have hM_monic : (polyOfInt M).Monic :=
    polyOfInt_monic hM_ne (by rwa [← getLastD_eq_getLast hM_ne 0])
  have hM_map : (polyOfInt M).map (red p) = C c * ap (ZMod p) 1 := by
    rw [polyOfInt_map, hM_poly]
  have hfac : ap (ZMod p) n = C (c⁻¹ ^ (p + 1)) * ((polyOfInt M).map (red p)) ^ (p + 1) * 1 := by
    rw [hluc, hM_map, mul_pow, ← C_pow, mul_one]
    have hcinv : C (c⁻¹ ^ (p + 1)) * C (c ^ (p + 1)) = (1 : (ZMod p)[X]) := by
      rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hc_ne, one_pow, map_one]
    calc ap (ZMod p) 1 ^ (p + 1)
        = (C (c⁻¹ ^ (p + 1)) * C (c ^ (p + 1))) * ap (ZMod p) 1 ^ (p + 1) := by rw [hcinv, one_mul]
      _ = C (c⁻¹ ^ (p + 1)) * (C (c ^ (p + 1)) * ap (ZMod p) 1 ^ (p + 1)) := by ring
  have hdeg_1 : (ap (ZMod p) 1).natDegree = 1 := ap_deg_zmod_of_lt h21
  have hdeg_n : (ap (ZMod p) n).natDegree = n := by
    rw [hluc, natDegree_pow, hdeg_1, mul_one, hn_eq]
  obtain ⟨R, hrem_dvd, hcopMR⟩ := checkProtModP2_sound le_rfl hM_len hM_last hprot_b
  apply irreducible_of_no_small_factor (by omega)
  intro g h hgh hg1 hg_half
  obtain ⟨gq, gr, hgq, hgr, hdeg_g⟩ := protected_pow_deg_split (p := p) (n := n) (E := p + 1)
    (by omega) (polyOfInt M) R 1 (c⁻¹ ^ (p + 1)) (pow_ne_zero _ (inv_ne_zero hc_ne))
    hM_monic hfac hdeg_n isCoprime_one_right hrem_dvd hcopMR g h hgh
  have hgr0 : gr.natDegree = 0 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hgr)
  have hgq_le : gq.natDegree ≤ 1 := by
    have := natDegree_le_of_dvd hgq (hM_monic.map (red p)).ne_zero
    rwa [hM_map, natDegree_C_mul hc_ne, hdeg_1] at this
  rcases (show gq.natDegree = 0 ∨ gq.natDegree = 1 by omega) with h0 | h1
  · rw [h0, mul_zero, hgr0] at hdeg_g; omega
  · rw [h1, mul_one, hgr0, add_zero] at hdeg_g; omega

def checkRulesCert (n : ℕ) (rs : List PrimeRule) : Bool :=
  1 ≤ n && rs.all (checkRule n) &&
  let fns := rs.map (ruleAllowsFn n)
  (List.range (n / 2)).all fun idx =>
    let d := idx + 1
    fns.any (fun fn => !(fn d))

theorem checkRulesCert_sound {n : ℕ} {rs : List PrimeRule} (h : checkRulesCert n rs = true) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly n) := by
  simp only [checkRulesCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_map, Bool.not_eq_true', List.mem_range] at h
  obtain ⟨⟨hn1, hrs⟩, hkill⟩ := h
  apply irreducible_of_no_small_factor (by omega)
  intro g h hgh hg1 hg_half
  obtain ⟨_, ⟨r, hr_mem, rfl⟩, hr_false⟩ := hkill (g.natDegree - 1) (by omega)
  have htrue := ruleAllowsFn_sound (hrs r hr_mem) g h hgh
  have heq : g.natDegree - 1 + 1 = g.natDegree := by omega
  rw [heq, htrue] at hr_false
  exact Bool.false_ne_true hr_false.symm

/-! ### Section 7: Direct proofs for n = 6 (mod 41) and n = 50 (mod 5^2) -/

theorem irred_6 : Irreducible (OMA.S_oeis_a005259.aperyPoly 6) :=
  checkRulesCert_sound (rs := [.plain 41 [1, 2, 3] 3]) (by decide +kernel)

theorem irred_50 : Irreducible (OMA.S_oeis_a005259.aperyPoly 50) := by
  have : Fact (Nat.Prime 5) := ⟨isPrimeBool_sound (by decide)⟩
  have hluc50 : ap (ZMod 5) 50 = (ap (ZMod 5) 2) ^ 25 := by
    have h1 := lucas_ap (p := 5) 10 0 (by omega)
    have h2 := lucas_ap (p := 5) 2 0 (by omega)
    simp only [ap_zero, one_mul] at h1 h2
    change ap (ZMod 5) (10 * 5 + 0) = _
    rw [h1, show (10 : ℕ) = 2 * 5 + 0 by omega, h2, ← pow_mul]
  set M := makeMonic 5 (apCoeffs 2 5)
  have ⟨hM_len, hM_last, c, hc_ne, hM_poly⟩ := makeMonic_spec (p := 5) 2 (by omega)
  have hM_ne : M ≠ [] := List.ne_nil_of_length_pos (by rw [hM_len]; omega)
  have hM_monic : (polyOfInt M).Monic :=
    polyOfInt_monic hM_ne (by rwa [← getLastD_eq_getLast hM_ne 0])
  have hM_map : (polyOfInt M).map (red 5) = C c * ap (ZMod 5) 2 := by
    rw [polyOfInt_map, hM_poly]
  have hfac : ap (ZMod 5) 50 = C (c⁻¹ ^ 25) * ((polyOfInt M).map (red 5)) ^ 25 * 1 := by
    rw [hluc50, hM_map, mul_pow, ← C_pow, mul_one]
    have hcinv : C (c⁻¹ ^ 25) * C (c ^ 25) = (1 : (ZMod 5)[X]) := by
      rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hc_ne, one_pow, map_one]
    calc ap (ZMod 5) 2 ^ 25
        = (C (c⁻¹ ^ 25) * C (c ^ 25)) * ap (ZMod 5) 2 ^ 25 := by rw [hcinv, one_mul]
      _ = C (c⁻¹ ^ 25) * (C (c ^ 25) * ap (ZMod 5) 2 ^ 25) := by ring
  have hdeg_2 : (ap (ZMod 5) 2).natDegree = 2 := ap_deg_zmod_of_lt (by omega)
  have hdeg_50 : (ap (ZMod 5) 50).natDegree = 50 := by
    rw [hluc50, natDegree_pow, hdeg_2]
  have hprot50 : checkProtModP2 50 5 2 M = true := by decide +kernel
  obtain ⟨R, hrem_dvd, hcopMR⟩ := checkProtModP2_sound (by omega) hM_len hM_last hprot50
  have hcop_2 : IsCoprime (ap (ZMod 5) 2) (X ^ (5 ^ 1) - X) := checkK_sound (by decide +kernel)
  have hcop_M1 : IsCoprime ((polyOfInt M).map (red 5)) (X ^ (5 ^ 1) - X) := by
    rw [hM_map]
    have hcu : IsCoprime (C c) (X ^ (5 ^ 1) - X) :=
      ⟨C c⁻¹, 0, by simp [← map_mul, inv_mul_cancel₀ hc_ne]⟩
    exact hcu.mul_left hcop_2
  apply irreducible_of_no_small_factor (by omega)
  intro g h hgh hg1 hg_half
  obtain ⟨gq, gr, hgq, hgr, hdeg_g⟩ := protected_pow_deg_split (p := 5) (n := 50) (E := 25)
    (by omega) (polyOfInt M) R 1 (c⁻¹ ^ 25) (pow_ne_zero _ (inv_ne_zero hc_ne))
    hM_monic hfac hdeg_50 isCoprime_one_right hrem_dvd hcopMR g h hgh
  have hgr0 : gr.natDegree = 0 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hgr)
  have hM_deg : ((polyOfInt M).map (red 5)).natDegree = 2 := by
    rw [hM_map, natDegree_C_mul hc_ne, hdeg_2]
  have hreach := degReachable_of_dvd (ks := [1]) (hM_monic.map (red 5)).ne_zero hgq (by
    intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; subst hk; exact hcop_M1)
  rw [hM_deg] at hreach
  have hno1 : degReachable [1] 2 1 = false := by decide
  have hgq1 : gq.natDegree = 1 := by omega
  rw [hgq1, hno1] at hreach
  exact Bool.false_ne_true hreach


/-! ### Section 8: Batched certificate verification for all 203 non-excluded n <= 301 -/

private def shiftList : List (ℕ × ℕ) := [
  (12, 11), (14, 13), (18, 17), (20, 19), (30, 29), (38, 37),
  (42, 41), (44, 43), (54, 53), (60, 59), (62, 61), (68, 67),
  (72, 71), (74, 73), (80, 79), (84, 83), (90, 89), (98, 97),
  (102, 101), (104, 103), (108, 107), (110, 109), (114, 113), (132, 131),
  (138, 137), (140, 139), (150, 149), (152, 151), (158, 157), (164, 163),
  (168, 167), (174, 173), (180, 179), (182, 181), (192, 191), (194, 193),
  (198, 197), (200, 199), (212, 211), (224, 223), (228, 227), (230, 229),
  (234, 233), (240, 239), (242, 241), (252, 251), (258, 257), (264, 263),
  (270, 269), (272, 271), (278, 277), (282, 281), (284, 283), (294, 293)
]
private theorem shiftList_ok : shiftList.all (fun x => checkShift x.1 x.2) = true := by decide +kernel

private def rulesBatch0 : List (ℕ × List PrimeRule) := [
  (10, [.lucas 5 [1] []]),
  (22, [.lucas 11 [1] []]),
  (26, [.lucas 13 [1] []]),
  (28, [.lucas 23 [] [], .lucasUnprot 13 [3, 5] 5, .plain 71 [4] 5]),
  (33, [.lucas 11 [1] []]),
  (34, [.lucas 17 [] [], .lucas 23 [] []]),
  (35, [.lucas 11 [] [1], .lucas 17 [] []]),
  (36, [.lucas 31 [] [2], .lucasUnprot 11 [2, 5] 5]),
  (40, [.lucas 13 [] [], .lucas 37 [] [1]]),
  (45, [.lucas 43 [] [], .lucas 37 [] [2]]),
  (46, [.lucas 23 [] [], .lucas 31 [] []]),
  (52, [.lucas 13 [] [], .lucas 43 [] []]),
  (55, [.lucas 11 [] [], .lucas 47 [] []]),
  (56, [.lucas 11 [] [], .lucas 47 [] [], .plain 113 [1] 5]),
  (58, [.lucas 29 [1] []]),
  (63, [.lucas 31 [] [], .lucas 61 [] [1]]),
  (65, [.lucas 13 [] [], .lucas 53 [] []]),
  (66, [.lucas 13 [] [], .lucas 61 [] [1]]),
  (70, [.lucas 23 [] [], .lucas 59 [] [1]])
]
private theorem rulesBatch0_ok : rulesBatch0.all (fun x => checkRulesCert x.1 x.2) = true := by decide +kernel

private def rulesBatch1 : List (ℕ × List PrimeRule) := [
  (76, [.lucas 19 [] [], .lucas 59 [] []]),
  (77, [.lucas 19 [] [], .lucas 71 [] [1]]),
  (78, [.lucas 13 [] [], .lucas 67 [] []]),
  (82, [.lucas 41 [] [], .lucas 59 [] []]),
  (85, [.lucas 17 [] [], .lucas 71 [] []]),
  (86, [.lucas 43 [1] []]),
  (88, [.lucas 29 [] [], .lucas 61 [] [1]]),
  (91, [.lucas 89 [] [], .lucas 29 [] [2]]),
  (92, [.lucas 23 [] [], .lucas 71 [] []]),
  (94, [.lucas 47 [] [], .lucas 67 [] []]),
  (95, [.lucas 47 [] [], .lucas 71 [] [1]]),
  (96, [.lucas 19 [] [], .lucas 79 [] [1]]),
  (99, [.lucas 97 [] [], .lucas 19 [] [2]]),
  (100, [.lucas 97 [] [], .lucas 83 [] [2, 3]]),
  (105, [.lucas 103 [] [], .lucas 71 [] [2]]),
  (106, [.lucas 53 [1] []]),
  (111, [.lucas 37 [1] []]),
  (112, [.lucas 37 [] [], .lucas 89 [] [1]]),
  (115, [.lucas 23 [] [], .lucas 97 [] []])
]
private theorem rulesBatch1_ok : rulesBatch1.all (fun x => checkRulesCert x.1 x.2) = true := by decide +kernel

private def rulesBatch2 : List (ℕ × List PrimeRule) := [
  (116, [.lucas 29 [] [], .lucas 89 [] []]),
  (117, [.lucas 29 [] [], .lucas 103 [] [1]]),
  (118, [.lucas 59 [1] []]),
  (119, [.lucas 59 [] [], .lucas 101 [] [1]]),
  (120, [.lucas 17 [] [], .lucas 109 [] [1]]),
  (122, [.lucas 61 [1] []]),
  (124, [.lucas 41 [] [], .lucas 97 [] [1]]),
  (126, [.lucas 31 [] [], .lucas 59 [1] [2]]),
  (129, [.lucas 43 [1] []]),
  (130, [.lucas 43 [] [], .lucas 89 [] [1]]),
  (133, [.lucas 19 [] [], .lucas 127 [] []]),
  (134, [.lucas 67 [1] []]),
  (135, [.lucas 67 [] [], .lucas 97 [] [1]]),
  (136, [.lucas 17 [] [], .lucas 127 [] []]),
  (141, [.lucas 47 [1] []]),
  (142, [.lucas 71 [] [], .lucas 97 [] []]),
  (143, [.lucas 71 [] [], .lucas 103 [] [1]]),
  (144, [.lucas 61 [] [2, 5], .lucas 139 [] [2]]),
  (145, [.lucas 29 [] [], .lucas 127 [] []])
]
private theorem rulesBatch2_ok : rulesBatch2.all (fun x => checkRulesCert x.1 x.2) = true := by decide +kernel

private def rulesBatch3 : List (ℕ × List PrimeRule) := [
  (146, [.lucas 73 [] [], .lucas 101 [] []]),
  (148, [.lucas 37 [] [], .lucas 113 [] []]),
  (153, [.lucas 19 [] [], .lucas 137 [] [1]]),
  (154, [.lucas 151 [] [], .lucas 149 [] [2]]),
  (155, [.lucas 31 [] [], .lucas 127 [] []]),
  (156, [.lucas 31 [] [], .lucas 137 [] [1]]),
  (160, [.lucas 53 [] [], .lucas 127 [] [1]]),
  (161, [.lucas 53 [] [], .lucas 79 [] [1]]),
  (162, [.lucas 23 [] [], .lucas 149 [] [1]]),
  (165, [.lucas 41 [] [], .lucas 127 [] [1]]),
  (166, [.lucas 83 [1] []]),
  (170, [.lucas 167 [] [], .lucas 41 [] [2, 3]]),
  (171, [.lucas 167 [] [], .lucas 41 [] [4]]),
  (172, [.lucas 43 [] [], .lucas 131 [] []]),
  (175, [.lucas 43 [] [1], .lucas 173 [] []]),
  (176, [.lucas 29 [] [], .lucas 173 [] [1]]),
  (178, [.lucas 89 [] [], .lucas 127 [] []]),
  (183, [.lucas 61 [1] []]),
  (184, [.lucas 61 [] [], .lucas 151 [] [1]])
]
private theorem rulesBatch3_ok : rulesBatch3.all (fun x => checkRulesCert x.1 x.2) = true := by decide +kernel

private def rulesBatch4 : List (ℕ × List PrimeRule) := [
  (185, [.lucas 37 [] [], .lucas 149 [] []]),
  (186, [.lucas 37 [] [], .lucas 151 [] [1]]),
  (187, [.lucas 31 [] [], .lucas 157 [] [1]]),
  (188, [.lucas 47 [] [], .lucas 149 [] []]),
  (189, [.lucas 47 [] [], .lucas 59 [] [1]]),
  (190, [.lucas 47 [] [], .lucas 167 [] [2]]),
  (195, [.lucas 97 [] [], .lucas 137 [] [1]]),
  (196, [.lucas 193 [] [], .lucas 37 [] [2, 3]]),
  (201, [.lucas 67 [1] []]),
  (202, [.lucas 101 [1] []]),
  (203, [.lucas 101 [] [], .lucas 137 [] [1]]),
  (204, [.lucas 29 [] [], .lucas 179 [] [1]]),
  (205, [.lucas 41 [] [], .lucas 167 [] []]),
  (206, [.lucas 103 [] [], .lucas 139 [] []]),
  (207, [.lucas 103 [] [], .lucas 157 [] [1]]),
  (208, [.lucas 23 [] [], .lucas 191 [] [1]]),
  (209, [.lucas 23 [] [], .lucas 199 [] [2]]),
  (210, [.lucas 23 [] [], .lucas 103 [] [2]]),
  (213, [.lucas 71 [1] []])
]
private theorem rulesBatch4_ok : rulesBatch4.all (fun x => checkRulesCert x.1 x.2) = true := by decide +kernel

private def rulesBatch5 : List (ℕ × List PrimeRule) := [
  (214, [.lucas 107 [1] []]),
  (215, [.lucas 107 [] [], .lucas 149 [] [1]]),
  (216, [.lucas 43 [] [], .lucas 181 [] [1]]),
  (217, [.lucas 31 [] [], .lucas 191 [] []]),
  (218, [.lucas 109 [1] []]),
  (220, [.lucas 73 [] [], .lucas 167 [] [1]]),
  (221, [.lucas 73 [] [], .lucas 107 [] [2]]),
  (222, [.lucas 37 [] [], .lucas 191 [] []]),
  (225, [.lucas 37 [] [1], .lucas 223 [] []]),
  (226, [.lucas 113 [] [], .lucas 151 [] []]),
  (231, [.lucas 23 [] [], .lucas 223 [] [1]]),
  (232, [.lucas 29 [] [], .lucas 211 [] []]),
  (235, [.lucas 47 [] [], .lucas 191 [] []]),
  (236, [.lucas 59 [] [], .lucas 179 [] []]),
  (237, [.lucas 79 [1] []]),
  (238, [.lucas 79 [] [], .lucas 163 [] [1]]),
  (244, [.lucas 61 [] [], .lucas 191 [] []]),
  (245, [.lucas 61 [] [], .lucas 199 [] [1]]),
  (246, [.lucas 41 [] [], .lucas 211 [] []])
]
private theorem rulesBatch5_ok : rulesBatch5.all (fun x => checkRulesCert x.1 x.2) = true := by decide +kernel

private def rulesBatch6 : List (ℕ × List PrimeRule) := [
  (247, [.lucas 41 [] [], .lucas 223 [] [1]]),
  (248, [.lucas 31 [] [], .lucas 223 [] []]),
  (250, [.lucas 83 [] [], .lucas 199 [] [1]]),
  (253, [.lucas 251 [] [], .lucasUnprot 41 [2] 5]),
  (254, [.lucas 127 [] [], .lucas 173 [] []]),
  (255, [.lucas 127 [] [], .lucas 191 [] [1]]),
  (259, [.lucas 43 [] [], .lucas 233 [] [1]]),
  (260, [.lucas 37 [] [], .lucas 233 [] [1]]),
  (261, [.lucas 43 [] [1], .lucas 257 [] [1]]),
  (262, [.lucas 131 [1] []]),
  (265, [.lucas 53 [] [], .lucas 223 [] []]),
  (266, [.lucas 53 [] [], .lucas 227 [] [1]]),
  (267, [.lucas 89 [1] []]),
  (268, [.lucas 89 [] [], .lucas 191 [] [1]]),
  (273, [.lucas 271 [] [], .lucas 269 [] [2]]),
  (274, [.lucas 137 [] [], .lucas 191 [] []]),
  (275, [.lucas 137 [] [], .lucas 197 [] [1]]),
  (276, [.lucas 83 [] [3, 5], .lucas 271 [] [2]]),
  (279, [.lucas 139 [] [], .lucas 191 [] [1]])
]
private theorem rulesBatch6_ok : rulesBatch6.all (fun x => checkRulesCert x.1 x.2) = true := by decide +kernel

private def rulesBatch7 : List (ℕ × List PrimeRule) := [
  (280, [.lucas 31 [] [], .lucas 257 [] [1]]),
  (285, [.lucas 71 [] [], .lucas 223 [] [1]]),
  (286, [.lucas 71 [] [], .lucas 283 [] [1]]),
  (287, [.lucas 41 [] [], .lucas 251 [] []]),
  (288, [.lucas 41 [] [], .lucas 251 [] [1]]),
  (290, [.lucas 29 [] [], .lucas 263 [] []]),
  (292, [.lucas 97 [] [], .lucas 197 [] [1]]),
  (295, [.lucas 59 [] [], .lucas 239 [] []]),
  (296, [.lucas 59 [] [], .lucas 269 [] [1]]),
  (297, [.lucas 37 [] [], .lucas 269 [] [1]]),
  (298, [.lucas 149 [1] []]),
  (299, [.lucas 149 [] [], .lucas 233 [] [1]]),
  (300, [.lucas 37 [] [], .lucas 293 [] [4]]),
  (301, [.lucas 43 [] [], .lucas 263 [] []])
]
private theorem rulesBatch7_ok : rulesBatch7.all (fun x => checkRulesCert x.1 x.2) = true := by decide +kernel

private def allRules : List (ℕ × List PrimeRule) := rulesBatch0 ++ rulesBatch1 ++ rulesBatch2 ++ rulesBatch3 ++ rulesBatch4 ++ rulesBatch5 ++ rulesBatch6 ++ rulesBatch7
private theorem allRules_ok : allRules.all (fun x => checkRulesCert x.1 x.2) = true := by
  simp only [allRules, List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨rulesBatch0_ok, rulesBatch1_ok⟩, rulesBatch2_ok⟩, rulesBatch3_ok⟩, rulesBatch4_ok⟩, rulesBatch5_ok⟩, rulesBatch6_ok⟩, rulesBatch7_ok⟩

/-! ### Section 9: Exhaustive exclusion table and main theorem -/

private def listL1 : List ℕ := [5, 23, 109, 149, 199, 241, 263, 271, 353, 379, 431, 449, 487, 499, 521, 571, 577, 587, 613, 631, 647, 661, 761, 769, 787, 887]
private def listL2 : List ℕ := [7, 19, 29, 31, 41, 53, 59, 73, 83, 97, 101, 103, 107, 113, 127, 131, 137, 139, 151, 157, 163, 167, 191, 193, 197, 223, 229, 239, 251, 257, 269, 277, 293, 311, 331, 337, 347, 367, 373, 389, 401, 409, 419, 433, 439, 443, 457, 479, 509, 541, 569, 593, 599, 607, 643, 683, 701, 709, 719, 727, 751, 809, 811, 827, 829, 859, 877, 907, 929, 937, 953, 967, 971, 977, 991]
private def listExcl : List ℕ := [24, 39, 48, 51, 1383]

private def ppList : List (ℕ × ℕ × ℕ) := [(2, 2, 0), (3, 3, 0), (4, 2, 1), (5, 5, 0), (7, 7, 0), (8, 2, 2), (9, 3, 1), (11, 11, 0), (13, 13, 0), (16, 2, 3), (17, 17, 0), (19, 19, 0), (23, 23, 0), (25, 5, 1), (27, 3, 2), (29, 29, 0), (31, 31, 0), (32, 2, 4), (37, 37, 0), (41, 41, 0), (43, 43, 0), (47, 47, 0), (49, 7, 1), (53, 53, 0), (59, 59, 0), (61, 61, 0), (64, 2, 5), (67, 67, 0), (71, 71, 0), (73, 73, 0), (79, 79, 0), (81, 3, 3), (83, 83, 0), (89, 89, 0), (97, 97, 0), (101, 101, 0), (103, 103, 0), (107, 107, 0), (109, 109, 0), (113, 113, 0), (121, 11, 1), (125, 5, 2), (127, 127, 0), (128, 2, 6), (131, 131, 0), (137, 137, 0), (139, 139, 0), (149, 149, 0), (151, 151, 0), (157, 157, 0), (163, 163, 0), (167, 167, 0), (169, 13, 1), (173, 173, 0), (179, 179, 0), (181, 181, 0), (191, 191, 0), (193, 193, 0), (197, 197, 0), (199, 199, 0), (211, 211, 0), (223, 223, 0), (227, 227, 0), (229, 229, 0), (233, 233, 0), (239, 239, 0), (241, 241, 0), (243, 3, 4), (251, 251, 0), (256, 2, 7), (257, 257, 0), (263, 263, 0), (269, 269, 0), (271, 271, 0), (277, 277, 0), (281, 281, 0), (283, 283, 0), (289, 17, 1), (293, 293, 0)]
private def threeL1List : List (ℕ × ℕ × ℕ) := [(15, 5, 0), (69, 23, 0), (75, 5, 1)]
private def threeL2List : List (ℕ × ℕ × ℕ) := [(21, 7, 0), (57, 19, 0), (87, 29, 0), (93, 31, 0), (123, 41, 0), (147, 7, 1), (159, 53, 0), (177, 59, 0), (219, 73, 0), (249, 83, 0), (291, 97, 0)]

private theorem ppList_ok : ppList.all (fun x => isPrimeBool x.2.1 && x.1 == x.2.1 ^ (x.2.2 + 1)) = true := by decide +kernel
private theorem threeL1List_ok : threeL1List.all (fun x => listL1.contains x.2.1 && x.1 == 3 * x.2.1 ^ (x.2.2 + 1)) = true := by decide +kernel
private theorem threeL2List_ok : threeL2List.all (fun x => listL2.contains x.2.1 && x.1 == 3 * x.2.1 ^ (x.2.2 + 1)) = true := by decide +kernel

private def covered (n : ℕ) : Bool :=
  n ≤ 1 ||
  ppList.any (fun x => x.1 == n) ||
  threeL1List.any (fun x => x.1 == n) ||
  threeL2List.any (fun x => x.1 == n) ||
  listExcl.contains n ||
  n == 6 ||
  n == 50 ||
  shiftList.any (fun x => x.1 == n) ||
  allRules.any (fun x => x.1 == n)

private theorem all_le_301_covered : (List.range 302).all covered = true := by decide +kernel

theorem main_H1 : OMA.R_oeis_a005259_R2_H3_R2_H4_R1.H1 := by
  intro n hgt1 hle301 hnot_pp hnot_L1 hnot_L2 hnot_excl
  have hcov : covered n = true :=
    List.all_eq_true.mp all_le_301_covered n (List.mem_range.mpr (by omega))
  simp only [covered, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.any_eq_true, List.contains_eq_mem] at hcov
  rcases hcov with (((((((hle1 | ⟨⟨m, p, r⟩, hmem, rfl⟩) | ⟨⟨m, p, a⟩, hmem, rfl⟩) | ⟨⟨m, p, a⟩, hmem, rfl⟩) | hexcl) | rfl) | rfl) | ⟨⟨m, p⟩, hmem, rfl⟩) | ⟨⟨m, rs⟩, hmem, rfl⟩
  · omega
  · have hok := List.all_eq_true.mp ppList_ok (m, p, r) hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    exact False.elim (hnot_pp p r (isPrimeBool_sound hok.1) hok.2)
  · have hok := List.all_eq_true.mp threeL1List_ok (m, p, a) hmem
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hok
    exact False.elim (hnot_L1 p a hok.1 hok.2)
  · have hok := List.all_eq_true.mp threeL2List_ok (m, p, a) hmem
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hok
    exact False.elim (hnot_L2 p a hok.1 hok.2)
  · exact False.elim (hnot_excl hexcl)
  · exact irred_6
  · exact irred_50
  · exact checkShift_sound (List.all_eq_true.mp shiftList_ok (m, p) hmem)
  · exact checkRulesCert_sound (List.all_eq_true.mp allRules_ok (m, rs) hmem)

end AperyH1

theorem OMA.solution : OMA.R_oeis_a005259_R2_H3_R2_H4_R1.H1 :=
  AperyH1.main_H1
