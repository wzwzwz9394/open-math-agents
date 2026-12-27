import OMAReductions.R_oeis_a375204_R2_H1_R1
import Mathlib

namespace OMA.R_oeis_a375204_R2_H1_R1.H2Proof

open MeasureTheory Matrix
open scoped NumberTheorySymbols

/-! ## Part 1: Unimodular ternary quadratic forms and Legendre's 3-square theorem (m ≡ 1, 2 mod 4) -/

private lemma extend_to_sl2 (a b : ℤ) (h : Int.gcd a b = 1) :
    ∃ c d : ℤ, a * d - b * c = 1 := by
  refine ⟨-Int.gcdB a b, Int.gcdA a b, ?_⟩
  have h1 := Int.gcd_eq_gcd_ab a b
  rw [h] at h1
  have h1' : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by simpa using h1.symm
  linarith

private lemma extend_to_sl3 (a b c : ℤ) (h : Int.gcd (Int.gcd a b : ℤ) c = 1) :
    ∃ P : Matrix (Fin 3) (Fin 3) ℤ,
      P 0 0 = a ∧ P 1 0 = b ∧ P 2 0 = c ∧ P.det = 1 := by
  set g : ℤ := (Int.gcd a b : ℤ)
  have hg_dvd_a : g ∣ a := Int.gcd_dvd_left a b
  have hg_dvd_b : g ∣ b := Int.gcd_dvd_right a b
  by_cases hg0 : g = 0
  · have ha0 : a = 0 := by simpa [hg0] using hg_dvd_a
    have hb0 : b = 0 := by simpa [hg0] using hg_dvd_b
    have hc1 : c.natAbs = 1 := by
      have : Int.gcd 0 c = 1 := by simpa [g, hg0] using h
      simpa [Int.gcd] using this
    rcases Int.natAbs_eq c with hce | hce
    · rw [hc1] at hce
      refine ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], ha0.symm, hb0.symm, by simpa using hce.symm, ?_⟩
      simp [Matrix.det_fin_three]
    · rw [hc1] at hce
      refine ⟨!![0, 0, 1; 0, 1, 0; -1, 0, 0], ha0.symm, hb0.symm, by simpa using hce.symm, ?_⟩
      simp [Matrix.det_fin_three]
  · obtain ⟨a', ha'⟩ := hg_dvd_a
    obtain ⟨b', hb'⟩ := hg_dvd_b
    have hcop_ab : Int.gcd a' b' = 1 := by
      have hg_pos : 0 < g.natAbs := Int.natAbs_pos.mpr hg0
      have hmul : Int.gcd a b = g.natAbs * Int.gcd a' b' := by
        rw [ha', hb', Int.gcd_mul_left]
      have hgn : g.natAbs = Int.gcd a b := by dsimp [g]
      have : g.natAbs * 1 = g.natAbs * Int.gcd a' b' := by
        rw [mul_one, ← hmul, hgn]
      exact (Nat.eq_of_mul_eq_mul_left hg_pos this).symm
    obtain ⟨u, v, huv⟩ := extend_to_sl2 a' b' hcop_ab
    obtain ⟨x, y, hxy⟩ := extend_to_sl2 g c h
    refine ⟨!![a, u, x * a'; b, v, x * b'; c, 0, y], rfl, rfl, rfl, ?_⟩
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [ha', hb']
    linear_combination (g * y - c * x) * huv + hxy

private def qf3 (A : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ) : ℤ :=
  ∑ i, ∑ j, v i * A i j * v j

private def qf2 (B : Matrix (Fin 2) (Fin 2) ℤ) (w : Fin 2 → ℤ) : ℤ :=
  ∑ i, ∑ j, w i * B i j * w j

private lemma sl2_of_rep_one (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : B 0 1 = B 1 0) (hdet : B.det = 1)
    (w : Fin 2 → ℤ) (hw : qf2 B w = 1) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℤ, R.det = 1 ∧ B = Rᵀ * R := by
  have hcop : Int.gcd (w 0) (w 1) = 1 := by
    set g := (Int.gcd (w 0) (w 1) : ℤ)
    have h0 : g ∣ w 0 := Int.gcd_dvd_left _ _
    have h1 : g ∣ w 1 := Int.gcd_dvd_right _ _
    have hgdvd : g ^ 2 ∣ qf2 B w := by
      simp only [qf2, Fin.sum_univ_two]
      obtain ⟨x, hx⟩ := h0
      obtain ⟨y, hy⟩ := h1
      refine ⟨x * B 0 0 * x + x * B 0 1 * y + y * B 1 0 * x + y * B 1 1 * y, ?_⟩
      rw [hx, hy]; ring
    rw [hw] at hgdvd
    have hgu : g ∣ 1 := dvd_trans (dvd_pow_self g (by norm_num)) hgdvd
    have : g.natAbs ∣ 1 := by simpa using Int.natAbs_dvd_natAbs.mpr hgu
    have h1' : g.natAbs = 1 := Nat.eq_one_of_dvd_one this
    simpa [g] using h1'
  obtain ⟨c, d, hcd⟩ := extend_to_sl2 (w 0) (w 1) hcop
  let Q : Matrix (Fin 2) (Fin 2) ℤ := !![w 0, c; w 1, d]
  have hQdet : Q.det = 1 := by
    rw [Matrix.det_fin_two]; simp [Q]; linarith [hcd]
  let B' := Qᵀ * B * Q
  have hB'00 : B' 0 0 = 1 := by
    have : B' 0 0 = qf2 B w := by
      simp [B', qf2, Matrix.mul_apply, Fin.sum_univ_two, Q]; ring
    rw [this, hw]
  have hB'sym : B' 0 1 = B' 1 0 := by
    simp [B', Matrix.mul_apply, Fin.sum_univ_two, Q, hsym]; ring
  have hB'det : B'.det = 1 := by
    simp [B', Matrix.det_mul, Matrix.det_transpose, hQdet, hdet]
  have hB'11 : B' 1 1 = 1 + B' 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hB'00, ← hB'sym] at hB'det
    linarith
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![1, B' 0 1; 0, 1]
  have hB'_eq : B' = Uᵀ * U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two, hB'00, hB'11, ← hB'sym]; ring
  let Qinv : Matrix (Fin 2) (Fin 2) ℤ := !![d, -c; -w 1, w 0]
  have hQQinv : Q * Qinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Qinv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith [hcd]
  have hQinv_det : Qinv.det = 1 := by
    rw [Matrix.det_fin_two]; simp [Qinv]; linarith [hcd]
  refine ⟨U * Qinv, ?_, ?_⟩
  · rw [Matrix.det_mul, hQinv_det, mul_one, Matrix.det_fin_two]; simp [U]
  · calc B = (Qinvᵀ * Qᵀ) * B * (Q * Qinv) := by
            have ht : Qinvᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hQQinv, Matrix.transpose_one]
            rw [ht, hQQinv, Matrix.one_mul, Matrix.mul_one]
      _ = Qinvᵀ * B' * Qinv := by simp [B', Matrix.mul_assoc]
      _ = Qinvᵀ * (Uᵀ * U) * Qinv := by rw [hB'_eq]
      _ = (U * Qinv)ᵀ * (U * Qinv) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]

private lemma minkowski_unit_vec_2 (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : B 0 1 = B 1 0) (hpos : 0 < B 0 0) (hdet : B.det = 1) :
    ∃ w : Fin 2 → ℤ, qf2 B w = 1 := by
  have ha_pos : (0 : ℝ) < B 0 0 := by exact_mod_cast hpos
  have hsa_pos : (0 : ℝ) < Real.sqrt (B 0 0) := Real.sqrt_pos.mpr ha_pos
  have hsq : Real.sqrt (B 0 0) ^ 2 = (B 0 0 : ℝ) := Real.sq_sqrt ha_pos.le
  have hne : Real.sqrt (B 0 0) ≠ 0 := hsa_pos.ne'
  have hdet_r : (B 0 0 : ℝ) * (B 1 1 : ℝ) - (B 0 1 : ℝ) ^ 2 = 1 := by
    rw [Matrix.det_fin_two, ← hsym] at hdet
    have := congrArg (Int.cast (R := ℝ)) hdet
    push_cast at this
    linarith
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x =>
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![Real.sqrt (B 0 0) * x 0 + (B 0 1 : ℝ) / Real.sqrt (B 0 0) * x 1,
            x 1 / Real.sqrt (B 0 0)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  have hL_norm : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖L x‖ ^ 2 = (B 0 0 : ℝ) * (x 0) ^ 2 + 2 * (B 0 1 : ℝ) * x 0 * x 1 + (B 1 1 : ℝ) * (x 1) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    field_simp [hne]
    rw [hsq]
    nlinarith [hdet_r]
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
    simp [L] at h0 h1
    have hx1 : x 1 = y 1 := by field_simp [hne] at h1; linarith
    rw [hx1] at h0
    have hx0 : x 0 = y 0 := by nlinarith [hsa_pos]
    ext i; fin_cases i <;> assumption
  let eL : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eL
  have hfund := ZSpan.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hvol_F : volume (ZSpan.fundamentalDomain b) = 1 := by
    have hdet_eq : LinearMap.det L = 1 := by
      have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L =
          !![Real.sqrt (B 0 0), (B 0 1 : ℝ) / Real.sqrt (B 0 0); 0, 1 / Real.sqrt (B 0 0)] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, hmat, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hne]; ring
    rw [show ZSpan.fundamentalDomain b = L '' ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis by
      ext x
      simp only [Set.mem_image, ZSpan.mem_fundamentalDomain, b, Module.Basis.map_repr]
      constructor
      · intro hx; exact ⟨eL.symm x, hx, eL.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        have hsy : eL.symm (L y) = y := eL.symm_apply_apply y
        change ∀ i, ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr (eL.symm (L y))) i ∈ Set.Ico 0 1
        rw [hsy]; exact hy]
    rw [MeasureTheory.Measure.addHaar_image_linearMap, hdet_eq]
    simp only [abs_one, ENNReal.ofReal_one, one_mul]
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 2)) =
        ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
      ext x
      simp [ZSpan.mem_fundamentalDomain]
    rw [← hpre, hmp.measure_preimage (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet,
        ZSpan.volume_fundamentalDomain]
    have hpi : (Matrix.of (⇑(Pi.basisFun ℝ (Fin 2)))).det = 1 := by
      rw [Matrix.det_fin_two]; simp
    simp [hpi]
  have hball_vol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt 2)) := by
    rw [hvol_F, one_mul, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hG : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by norm_num
    rw [hG]
    simp only [div_one]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    have hlt : (2 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 * Real.sqrt Real.pi ^ 2 := by
      rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt Real.pi_pos.le]
      nlinarith [Real.pi_gt_three]
    calc (2 : ENNReal) ^ 2 = ENNReal.ofReal ((2 : ℝ) ^ 2) := by norm_num
      _ < ENNReal.ofReal (Real.sqrt 2 ^ 2 * Real.sqrt Real.pi ^ 2) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    have : Countable (Fin 2 → ℤ) := inferInstance
    refine Function.Surjective.countable (f := fun c : Fin 2 → ℤ =>
      (⟨∑ i : Fin 2, c i • b i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
        (Submodule.span ℤ (Set.range b)).toAddSubgroup)) ?_
    rintro ⟨y, hy⟩
    change y ∈ Submodule.span ℤ (Set.range b) at hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨fun i => c i, by ext; simp [Finsupp.sum_fintype]⟩
  obtain ⟨⟨y, hyΛ⟩, hne0, hyball⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := (Submodule.span ℤ (Set.range b)).toAddSubgroup)
      hfund (fun _ hx => by simpa using hx) (convex_ball _ _) hball_vol
  have hy_span : y ∈ Submodule.span ℤ (Set.range b) := hyΛ
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  obtain ⟨c, hc⟩ := hy_span
  let w : Fin 2 → ℤ := fun i => c i
  have hw_eq : y = L ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => (w i : ℝ))) := by
    rw [← hc, Finsupp.sum_fintype c _ (fun _ => by simp)]
    simp only [b, Module.Basis.map_apply]
    have hlin : (∑ i : Fin 2, c i • eL ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) =
        L (∑ i : Fin 2, (c i : ℝ) • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change c i • L _ = L _
      rw [map_smul, ← Int.cast_smul_eq_zsmul ℝ]
    rw [hlin]
    congr 1; ext j; fin_cases j <;> simp [w, Fin.sum_univ_two, EuclideanSpace.basisFun_apply]
  have hnorm_lt : ‖y‖ ^ 2 < 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hyball
    have := pow_lt_pow_left₀ hyball (norm_nonneg y) (by norm_num : 2 ≠ 0)
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using this
  have hnorm_pos : 0 < ‖y‖ ^ 2 := by
    have : y ≠ 0 := fun h => hne0 (Subtype.ext h)
    positivity
  have hq_real : (qf2 B w : ℝ) = ‖y‖ ^ 2 := by
    rw [hw_eq, hL_norm]
    simp [qf2, Fin.sum_univ_two, hsym]; ring
  have hq_pos : 0 < qf2 B w := by exact_mod_cast (hq_real ▸ hnorm_pos)
  have hq_lt : qf2 B w < 2 := by exact_mod_cast (hq_real ▸ hnorm_lt)
  exact ⟨w, by omega⟩

private lemma exists_good_prime (m : ℕ) (hm : m % 4 = 1 ∨ m % 4 = 2) :
    ∃ q : ℕ, q.Prime ∧ m < q ∧ m ∣ (q + 1) ∧ ∃ s : ℤ, (q : ℤ) ∣ (m * s ^ 2 + 1) := by
  have hm_pos : 0 < m := by omega
  let m_odd : ℕ := if m % 2 = 0 then m / 2 else m
  have hm_odd_pos : 0 < m_odd := by dsimp [m_odd]; split_ifs <;> omega
  have hm_odd_odd : Odd m_odd := by
    rw [Nat.odd_iff]
    dsimp [m_odd]; split_ifs <;> omega
  have hm_eq : m = m_odd ∨ m = 2 * m_odd := by
    dsimp [m_odd]; split_ifs with h
    · exact Or.inr (by omega)
    · exact Or.inl rfl
  let r8 : ℕ := if m_odd % 4 = 1 then 1 else 3
  have hr8_cop : r8.Coprime 8 := by dsimp [r8]; split_ifs <;> decide
  have hm_odd_cop8 : Nat.Coprime 8 m_odd := by
    have : Nat.Coprime 2 m_odd := (Nat.odd_iff.mp hm_odd_odd) |> fun h => by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]; omega
    exact this.pow_left 3
  have hpred_cop : (m_odd - 1).Coprime m_odd := by
    have h1 : (m_odd - 1) + 1 = m_odd := by omega
    rw [← h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  let a := (Nat.chineseRemainder hm_odd_cop8 r8 (m_odd - 1)).1
  have ha8 : a ≡ r8 [MOD 8] := (Nat.chineseRemainder hm_odd_cop8 r8 (m_odd - 1)).2.1
  have ham : a ≡ m_odd - 1 [MOD m_odd] := (Nat.chineseRemainder hm_odd_cop8 r8 (m_odd - 1)).2.2
  have cop_of_modeq : ∀ {x y n : ℕ}, x ≡ y [MOD n] → y.Coprime n → x.Coprime n := by
    intro x y n hxy hy
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show x % n = y % n from hxy, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hy
  have ha_cop : a.Coprime (8 * m_odd) :=
    (cop_of_modeq ha8 hr8_cop).mul_right (cop_of_modeq ham hpred_cop)
  have hne : 8 * m_odd ≠ 0 := by positivity
  obtain ⟨q, hq_gt, hq_prime, hq_mod_a⟩ :=
    Nat.forall_exists_prime_gt_and_modEq m hne ha_cop
  have hq8 : q ≡ r8 [MOD 8] :=
    (hq_mod_a.of_dvd (dvd_mul_right 8 m_odd)).trans ha8
  have hqm : q ≡ m_odd - 1 [MOD m_odd] :=
    (hq_mod_a.of_dvd (dvd_mul_left m_odd 8)).trans ham
  have hq_mod8 : q % 8 = r8 := by
    have hr8_lt : r8 < 8 := by dsimp [r8]; split_ifs <;> omega
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hr8_lt] using hq8
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    dsimp [r8] at hq_mod8; split_ifs at hq_mod8 <;> omega
  have h2_dvd : 2 ∣ q + 1 := by
    rw [Nat.odd_iff] at hq_odd; omega
  have hmodd_dvd : m_odd ∣ q + 1 := by
    have : q + 1 ≡ (m_odd - 1) + 1 [MOD m_odd] := hqm.add_right 1
    rw [show m_odd - 1 + 1 = m_odd by omega] at this
    exact (Nat.modEq_zero_iff_dvd).mp (this.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  have hm_dvd : m ∣ q + 1 := by
    rcases hm_eq with h | h
    · rw [h]; exact hmodd_dvd
    · rw [h]
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at hm_odd_odd; omega)).mul_dvd_of_dvd_of_dvd h2_dvd hmodd_dvd
  have hJ_q_modd : J((q : ℤ) | m_odd) = J((-1 : ℤ) | m_odd) := by
    have hd : (m_odd : ℤ) ∣ ((q : ℤ) - (-1 : ℤ)) := by
      have : (m_odd : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by exact_mod_cast hmodd_dvd
      simpa [sub_neg_eq_add] using this
    rw [jacobiSym.mod_left (q : ℤ) m_odd, jacobiSym.mod_left (-1 : ℤ) m_odd]
    congr 1
    exact (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd))
  have hJ_neg_m : J(-(m : ℤ) | q) = 1 := by
    have hsplit : J(-(m : ℤ) | q) = J((-1 : ℤ) | q) * J((m : ℤ) | q) := by
      rw [show -(m : ℤ) = -1 * (m : ℤ) by ring, jacobiSym.mul_left]
    rw [hsplit, jacobiSym.at_neg_one hq_odd]
    by_cases h1 : m_odd % 4 = 1
    · have hq1 : q % 8 = 1 := by simpa [r8, h1] using hq_mod8
      have hchi4q : ZMod.χ₄ (q : ZMod 4) = 1 := by
        rw [show (q : ZMod 4) = ((q : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]; omega
      have hrec : J((m_odd : ℤ) | q) = J((q : ℤ) | m_odd) :=
        jacobiSym.quadratic_reciprocity_one_mod_four h1 hq_odd
      have hJm_odd : J((m_odd : ℤ) | q) = 1 := by
        rw [hrec, hJ_q_modd, jacobiSym.at_neg_one hm_odd_odd,
            show (m_odd : ZMod 4) = ((m_odd : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]
        omega
      rw [hchi4q, one_mul]
      rcases hm_eq with h | h
      · rw [h]; exact hJm_odd
      · rw [h]; push_cast
        rw [jacobiSym.mul_left, jacobiSym.at_two hq_odd, hJm_odd, mul_one,
            show (q : ZMod 8) = ((q : ℤ) : ZMod 8) by push_cast; rfl, ZMod.χ₈_int_eq_if_mod_eight]; omega
    · have h3 : m_odd % 4 = 3 := by rw [Nat.odd_iff] at hm_odd_odd; omega
      have hq3 : q % 8 = 3 := by simpa [r8, h1] using hq_mod8
      have hm2 : m = 2 * m_odd := by
        rcases hm_eq with h | h
        · rw [h] at hm; omega
        · exact h
      have hchi4q : ZMod.χ₄ (q : ZMod 4) = -1 := by
        rw [show (q : ZMod 4) = ((q : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]; omega
      have hchi8q : ZMod.χ₈ (q : ZMod 8) = -1 := by
        rw [show (q : ZMod 8) = ((q : ℤ) : ZMod 8) by push_cast; rfl, ZMod.χ₈_int_eq_if_mod_eight]; omega
      have hrec : J((m_odd : ℤ) | q) = -J((q : ℤ) | m_odd) :=
        jacobiSym.quadratic_reciprocity_three_mod_four (by omega : m_odd % 4 = 3) (by omega : q % 4 = 3)
      have hJm_odd : J((m_odd : ℤ) | q) = 1 := by
        rw [hrec, hJ_q_modd, jacobiSym.at_neg_one hm_odd_odd,
            show (m_odd : ZMod 4) = ((m_odd : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]
        omega
      rw [hm2]; push_cast
      rw [jacobiSym.mul_left, jacobiSym.at_two hq_odd, hchi4q, hchi8q, hJm_odd]
      norm_num
  have : Fact q.Prime := ⟨hq_prime⟩
  have hleg : legendreSym q (-(m : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ_neg_m
  have hm_zmod_ne : (m : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ m := (ZMod.natCast_eq_zero_iff m q).mp h0
    have := Nat.le_of_dvd hm_pos hd
    omega
  have hsq : IsSquare ((-(m : ℤ) : ℤ) : ZMod q) :=
    (legendreSym.eq_one_iff q (by simpa using hm_zmod_ne)).mp hleg
  obtain ⟨u, hu⟩ := hsq
  let sm : ZMod q := u * (m : ZMod q)⁻¹
  refine ⟨q, hq_prime, hq_gt, hm_dvd, (sm.val : ℤ), ?_⟩
  have hsm_eq : (m : ZMod q) * sm ^ 2 + 1 = 0 := by
    dsimp [sm]
    rw [mul_pow, show u ^ 2 = u * u by ring, ← hu]
    push_cast
    field_simp [hm_zmod_ne]
    ring
  have hcast : ((m * (sm.val : ℤ) ^ 2 + 1 : ℤ) : ZMod q) = 0 := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using hsm_eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

set_option maxHeartbeats 800000 in
private theorem three_squares_of_mod_four (m : ℕ) (hm : m % 4 = 1 ∨ m % 4 = 2) :
    ∃ x y z : ℤ, (m : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 := by
  have hm_pos : 0 < m := by omega
  obtain ⟨q, hq_prime, hq_gt, hm_dvd, s, hs_dvd⟩ := exists_good_prime m hm
  have hq_pos : 0 < q := hq_prime.pos
  obtain ⟨k_nat, hk_nat⟩ := hm_dvd
  obtain ⟨c, hc⟩ := hs_dvd
  let k : ℤ := k_nat
  have hmk : (m : ℤ) * k = (q : ℤ) + 1 := by
    have : (q : ℤ) + 1 = (m : ℤ) * (k_nat : ℤ) := by exact_mod_cast hk_nat
    exact this.symm
  have hqc : (q : ℤ) * c = (m : ℤ) * s ^ 2 + 1 := hc.symm
  let A : Matrix (Fin 3) (Fin 3) ℤ := !![(m : ℤ), 1, 0; 1, k, s; 0, s, c]
  have hAsym : A.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hAdet : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination c * hmk + hqc
  have hmr_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hsm : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr hmr_pos
  have hsq_pos : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hqr_pos
  have hsm_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hmr_pos.le
  have hsq_sq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hqr_pos.le
  have hsm_ne : Real.sqrt m ≠ 0 := hsm.ne'
  have hsq_ne : Real.sqrt q ≠ 0 := hsq_pos.ne'
  have hmk_r : (m : ℝ) * (k : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hmk
  have hqc_r : (q : ℝ) * (c : ℝ) = (m : ℝ) * (s : ℝ) ^ 2 + 1 := by exact_mod_cast hqc
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x =>
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sqrt m * x 0 + x 1 / Real.sqrt m,
            Real.sqrt q / Real.sqrt m * x 1 + (s : ℝ) * Real.sqrt m / Real.sqrt q * x 2,
            x 2 / Real.sqrt q]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  have hL_norm : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖L x‖ ^ 2 =
        (m : ℝ) * x 0 ^ 2 + 2 * x 0 * x 1 + (k : ℝ) * x 1 ^ 2 +
        2 * (s : ℝ) * x 1 * x 2 + (c : ℝ) * x 2 ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hk_eq : (k : ℝ) = ((q : ℝ) + 1) / (m : ℝ) := by field_simp [hmr_pos.ne']; linarith [hmk_r]
    have hc_eq : (c : ℝ) = ((m : ℝ) * (s : ℝ) ^ 2 + 1) / (q : ℝ) := by field_simp [hqr_pos.ne']; linarith [hqc_r]
    rw [hk_eq, hc_eq]
    field_simp [hsm_ne, hsq_ne, hmr_pos.ne', hqr_pos.ne']
    rw [hsm_sq, hsq_sq]
    ring
  have hqf3_eq : ∀ v : Fin 3 → ℤ,
      (qf3 A v : ℝ) = ‖L ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (v i : ℝ)))‖ ^ 2 := by
    intro v
    rw [hL_norm]
    simp [qf3, Fin.sum_univ_three, A]; ring
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hxy
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hxy
    simp [L] at h0 h1 h2
    have hx2 : x 2 = y 2 := by field_simp [hsq_ne] at h2; linarith
    rw [hx2] at h1
    have hqm_pos : 0 < Real.sqrt q / Real.sqrt m := div_pos hsq_pos hsm
    have hx1 : x 1 = y 1 := by nlinarith [hqm_pos]
    rw [hx1] at h0
    have hx0 : x 0 = y 0 := by nlinarith [hsm]
    ext i; fin_cases i <;> assumption
  have hqf3_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < qf3 A v := by
    intro v hv
    let vr : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (v i : ℝ))
    have hvr : vr ≠ 0 := by
      intro h0; apply hv; ext i
      have := congrArg (fun t : EuclideanSpace ℝ (Fin 3) => t i) h0
      simp [vr] at this; exact this
    have hLv : L vr ≠ 0 := fun h0 => hvr (hL_inj (by simpa using h0))
    have hpos : (0 : ℝ) < (qf3 A v : ℝ) := by rw [hqf3_eq]; positivity
    exact_mod_cast hpos
  let eL : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map eL
  have hfund := ZSpan.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hvol_F : volume (ZSpan.fundamentalDomain b) = 1 := by
    have hdet_eq : LinearMap.det L = 1 := by
      have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L =
          !![Real.sqrt m, 1 / Real.sqrt m, 0;
             0, Real.sqrt q / Real.sqrt m, (s : ℝ) * Real.sqrt m / Real.sqrt q;
             0, 0, 1 / Real.sqrt q] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hmat, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hsm_ne, hsq_ne]; ring
    rw [show ZSpan.fundamentalDomain b = L '' ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis by
      ext x
      simp only [Set.mem_image, ZSpan.mem_fundamentalDomain, b, Module.Basis.map_repr]
      constructor
      · intro hx; exact ⟨eL.symm x, hx, eL.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        have hsy : eL.symm (L y) = y := eL.symm_apply_apply y
        change ∀ i, ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr (eL.symm (L y))) i ∈ Set.Ico 0 1
        rw [hsy]; exact hy]
    rw [MeasureTheory.Measure.addHaar_image_linearMap, hdet_eq]
    simp only [abs_one, ENNReal.ofReal_one, one_mul]
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
        ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)) =
        ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      ext x
      simp [ZSpan.mem_fundamentalDomain]
    rw [← hpre, hmp.measure_preimage (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet,
        ZSpan.volume_fundamentalDomain]
    have hpi : (Matrix.of (⇑(Pi.basisFun ℝ (Fin 3)))).det = 1 := by
      rw [Matrix.det_fin_three]; simp
    simp [hpi]
  have hball_vol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 2)) := by
    rw [hvol_F, one_mul, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hG : Real.Gamma ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      have h1 : ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h2, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      ring
    rw [hG, ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), ← ENNReal.ofReal_mul (by positivity)]
    have hlt : (2 : ℝ) ^ 3 < Real.sqrt 2 ^ 3 * (Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi)) := by
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hsimp : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi) = 4 / 3 * Real.pi := by
        rw [show Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi by ring,
            Real.sq_sqrt Real.pi_pos.le]
        field_simp [hsp]
      rw [hsimp]
      have hs2_gt : (1 : ℝ) < Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hs2_3 : (2 : ℝ) < Real.sqrt 2 ^ 3 := by
        rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, Real.sq_sqrt (by norm_num)]
        linarith [hs2_gt]
      nlinarith [hs2_3, Real.pi_gt_three]
    calc (2 : ENNReal) ^ 3 = ENNReal.ofReal ((2 : ℝ) ^ 3) := by norm_num
      _ < ENNReal.ofReal (Real.sqrt 2 ^ 3 * (Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi))) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    have : Countable (Fin 3 → ℤ) := inferInstance
    refine Function.Surjective.countable (f := fun c : Fin 3 → ℤ =>
      (⟨∑ i : Fin 3, c i • b i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩ :
        (Submodule.span ℤ (Set.range b)).toAddSubgroup)) ?_
    rintro ⟨y, hy⟩
    change y ∈ Submodule.span ℤ (Set.range b) at hy
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨c, rfl⟩ := hy
    exact ⟨fun i => c i, by ext; simp [Finsupp.sum_fintype]⟩
  obtain ⟨⟨y, hyΛ⟩, hne0, hyball⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := (Submodule.span ℤ (Set.range b)).toAddSubgroup)
      hfund (fun _ hx => by simpa using hx) (convex_ball _ _) hball_vol
  have hy_span : y ∈ Submodule.span ℤ (Set.range b) := hyΛ
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  obtain ⟨cf, hcf⟩ := hy_span
  let v : Fin 3 → ℤ := fun i => cf i
  have hv_eq : y = L ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (v i : ℝ))) := by
    rw [← hcf, Finsupp.sum_fintype cf _ (fun _ => by simp)]
    simp only [b, Module.Basis.map_apply]
    have hlin : (∑ i : Fin 3, cf i • eL ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i)) =
        L (∑ i : Fin 3, (cf i : ℝ) • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change cf i • L _ = L _
      rw [map_smul, ← Int.cast_smul_eq_zsmul ℝ]
    rw [hlin]
    congr 1; ext j; fin_cases j <;> simp [v, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
  have hnorm_lt : ‖y‖ ^ 2 < 2 := by
    rw [Metric.mem_ball, dist_zero_right] at hyball
    have := pow_lt_pow_left₀ hyball (norm_nonneg y) (by norm_num : 2 ≠ 0)
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using this
  have hnorm_pos : 0 < ‖y‖ ^ 2 := by
    have : y ≠ 0 := fun h => hne0 (Subtype.ext h)
    positivity
  have hq_real : (qf3 A v : ℝ) = ‖y‖ ^ 2 := by rw [hqf3_eq, hv_eq]
  have hq_pos : 0 < qf3 A v := by exact_mod_cast (hq_real ▸ hnorm_pos)
  have hq_lt : qf3 A v < 2 := by exact_mod_cast (hq_real ▸ hnorm_lt)
  have hv_one : qf3 A v = 1 := by omega
  -- v is unimodular
  have hcop : Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) = 1 := by
    set g := (Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) : ℤ)
    have h01 : g ∣ (Int.gcd (v 0) (v 1) : ℤ) := Int.gcd_dvd_left _ _
    have h0 : g ∣ v 0 := dvd_trans h01 (Int.gcd_dvd_left _ _)
    have h1 : g ∣ v 1 := dvd_trans h01 (Int.gcd_dvd_right _ _)
    have h2 : g ∣ v 2 := Int.gcd_dvd_right _ _
    obtain ⟨t0, ht0⟩ := h0
    obtain ⟨t1, ht1⟩ := h1
    obtain ⟨t2, ht2⟩ := h2
    have hgdvd : g ^ 2 ∣ qf3 A v := by
      refine ⟨qf3 A ![t0, t1, t2], ?_⟩
      simp [qf3, Fin.sum_univ_three, ht0, ht1, ht2]; ring
    rw [hv_one] at hgdvd
    have hgu : g ∣ 1 := dvd_trans (dvd_pow_self g (by norm_num)) hgdvd
    have : g.natAbs ∣ 1 := by simpa using Int.natAbs_dvd_natAbs.mpr hgu
    simpa [g] using Nat.eq_one_of_dvd_one this
  obtain ⟨P, hP0, hP1, hP2, hPdet⟩ := extend_to_sl3 (v 0) (v 1) (v 2) hcop
  let A' := Pᵀ * A * P
  have hA'00 : A' 0 0 = 1 := by
    have : A' 0 0 = qf3 A v := by
      simp [A', qf3, Matrix.mul_apply, Fin.sum_univ_three, hP0, hP1, hP2]; ring
    rw [this, hv_one]
  have hA'sym : A'.IsSymm := by
    change (Pᵀ * A * P)ᵀ = Pᵀ * A * P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAsym.eq, Matrix.mul_assoc]
  have hA'det : A'.det = 1 := by
    simp [A', Matrix.det_mul, Matrix.det_transpose, hPdet, hAdet]
  let b1 := A' 0 1
  let c1 := A' 0 2
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![A' 1 1 - b1 ^ 2, A' 1 2 - b1 * c1;
                                          A' 2 1 - b1 * c1, A' 2 2 - c1 ^ 2]
  have hBsym : B 0 1 = B 1 0 := by
    simp [B]
    have : A' 1 2 = A' 2 1 := by simpa using congrFun (congrFun hA'sym.eq 2) 1
    linarith
  have hBdet : B.det = 1 := by
    rw [Matrix.det_fin_two]
    have h10 : A' 1 0 = b1 := by simpa [b1] using congrFun (congrFun hA'sym.eq 0) 1
    have h20 : A' 2 0 = c1 := by simpa [c1] using congrFun (congrFun hA'sym.eq 0) 2
    have h21 : A' 2 1 = A' 1 2 := by simpa using congrFun (congrFun hA'sym.eq 1) 2
    rw [Matrix.det_fin_three, hA'00, h10, h20, h21] at hA'det
    simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h21]
    linarith
  have hBpos : 0 < B 0 0 := by
    let u0 : Fin 3 → ℤ := ![-b1, 1, 0]
    let w0 : Fin 3 → ℤ := P.mulVec u0
    have hw0_ne : w0 ≠ 0 := by
      intro h0
      have : P.adjugate.mulVec w0 = 0 := by rw [h0]; simp
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hPdet, one_smul, Matrix.one_mulVec] at this
      have := congrFun this 1
      simp [u0] at this
    have hq_eq : qf3 A w0 = B 0 0 := by
      have h10 : A' 1 0 = b1 := by simpa [b1] using congrFun (congrFun hA'sym.eq 0) 1
      have h20 : A' 2 0 = c1 := by simpa [c1] using congrFun (congrFun hA'sym.eq 0) 2
      have hq' : qf3 A w0 = qf3 A' u0 := by
        simp [qf3, w0, A', Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]
        ring
      rw [hq']
      simp [qf3, u0, Fin.sum_univ_three, hA'00, h10, h20, B]; ring
    rw [← hq_eq]
    exact hqf3_pos w0 hw0_ne
  obtain ⟨w, hw⟩ := minkowski_unit_vec_2 B hBsym hBpos hBdet
  obtain ⟨R, _, hBR⟩ := sl2_of_rep_one B hBsym hBdet w hw
  let S : Matrix (Fin 3) (Fin 3) ℤ := !![1, b1, c1; 0, R 0 0, R 0 1; 0, R 1 0, R 1 1]
  have hA'_eq : A' = Sᵀ * S := by
    have h10 : A' 1 0 = b1 := by simpa [b1] using congrFun (congrFun hA'sym.eq 0) 1
    have h20 : A' 2 0 = c1 := by simpa [c1] using congrFun (congrFun hA'sym.eq 0) 2
    have h21 : A' 2 1 = A' 1 2 := by simpa using congrFun (congrFun hA'sym.eq 1) 2
    have hB00 := congrFun (congrFun hBR 0) 0
    have hB01 := congrFun (congrFun hBR 0) 1
    have hB11 := congrFun (congrFun hBR 1) 1
    simp [B, Matrix.mul_apply, Fin.sum_univ_two] at hB00 hB01 hB11
    rw [sq] at hB00 hB11
    have h11 : A' 1 1 = b1 * b1 + R 0 0 * R 0 0 + R 1 0 * R 1 0 := by linarith only [hB00]
    have h12 : A' 1 2 = b1 * c1 + R 0 0 * R 0 1 + R 1 0 * R 1 1 := by linarith only [hB01]
    have h22 : A' 2 2 = c1 * c1 + R 0 1 * R 0 1 + R 1 1 * R 1 1 := by linarith only [hB11]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_three, hA'00, h10, h20, h21, h11, h12, h22] <;>
      first | rfl | ring
  let Pinv := P.adjugate
  have hPPinv : P * Pinv = 1 := by simp [Pinv, Matrix.mul_adjugate, hPdet]
  let U := S * Pinv
  have hA_eq : A = Uᵀ * U := by
    calc A = (Pinvᵀ * Pᵀ) * A * (P * Pinv) := by
            have ht : Pinvᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hPPinv, Matrix.transpose_one]
            rw [ht, hPPinv, Matrix.one_mul, Matrix.mul_one]
      _ = Pinvᵀ * A' * Pinv := by simp [A', Matrix.mul_assoc]
      _ = Pinvᵀ * (Sᵀ * S) * Pinv := by rw [hA'_eq]
      _ = Uᵀ * U := by simp [U, Matrix.transpose_mul, Matrix.mul_assoc]
  refine ⟨U 0 0, U 1 0, U 2 0, ?_⟩
  have h00 := congrFun (congrFun hA_eq 0) 0
  simp [A, Matrix.mul_apply, Fin.sum_univ_three] at h00
  linarith

/-! ## Part 2: Quaternion rotation & Lipschitz bound -/

private def qx (a b c d vx vy vz : ℤ) : ℤ :=
  (a^2 + b^2 - c^2 - d^2) * vx + 2 * (b*c - a*d) * vy + 2 * (b*d + a*c) * vz

private def qy (a b c d vx vy vz : ℤ) : ℤ :=
  2 * (b*c + a*d) * vx + (a^2 - b^2 + c^2 - d^2) * vy + 2 * (c*d - a*b) * vz

private def qz (a b c d vx vy vz : ℤ) : ℤ :=
  2 * (b*d - a*c) * vx + 2 * (c*d + a*b) * vy + (a^2 - b^2 - c^2 + d^2) * vz

private lemma q_sum_sq (a b c d vx vy vz : ℤ) :
    qx a b c d vx vy vz ^ 2 + qy a b c d vx vy vz ^ 2 + qz a b c d vx vy vz ^ 2 =
    (vx^2 + vy^2 + vz^2) * (a^2 + b^2 + c^2 + d^2)^2 := by
  dsimp [qx, qy, qz]; ring

private def rqx (a b c d vx vy vz : ℝ) : ℝ :=
  (a^2 + b^2 - c^2 - d^2) * vx + 2 * (b*c - a*d) * vy + 2 * (b*d + a*c) * vz

private def rqy (a b c d vx vy vz : ℝ) : ℝ :=
  2 * (b*c + a*d) * vx + (a^2 - b^2 + c^2 - d^2) * vy + 2 * (c*d - a*b) * vz

private def rqz (a b c d vx vy vz : ℝ) : ℝ :=
  2 * (b*d - a*c) * vx + 2 * (c*d + a*b) * vy + (a^2 - b^2 - c^2 + d^2) * vz

private lemma cauchy_schwarz_4 (p q r s n0 n1 n2 n3 : ℝ) :
    (p*n0 + q*n1 + r*n2 + s*n3)^2 ≤
    (p^2 + q^2 + r^2 + s^2) * (n0^2 + n1^2 + n2^2 + n3^2) := by
  have h : (p^2 + q^2 + r^2 + s^2) * (n0^2 + n1^2 + n2^2 + n3^2) - (p*n0 + q*n1 + r*n2 + s*n3)^2 =
      (p*n1 - q*n0)^2 + (p*n2 - r*n0)^2 + (p*n3 - s*n0)^2 +
      (q*n2 - r*n1)^2 + (q*n3 - s*n1)^2 + (r*n3 - s*n2)^2 := by ring
  linarith [sq_nonneg (p*n1 - q*n0), sq_nonneg (p*n2 - r*n0), sq_nonneg (p*n3 - s*n0),
            sq_nonneg (q*n2 - r*n1), sq_nonneg (q*n3 - s*n1), sq_nonneg (r*n3 - s*n2)]

private lemma rqx_lipschitz (a b c d a0 b0 c0 d0 vx vy vz : ℝ) :
    (rqx a b c d vx vy vz - rqx a0 b0 c0 d0 vx vy vz)^2 ≤
    (vx^2 + vy^2 + vz^2) *
      ((a - a0)^2 + (b - b0)^2 + (c - c0)^2 + (d - d0)^2) *
      ((a + a0)^2 + (b + b0)^2 + (c + c0)^2 + (d + d0)^2) := by
  set p := a - a0; set q := b - b0; set r := c - c0; set s := d - d0
  set P := a + a0; set Q := b + b0; set R := c + c0; set S := d + d0
  set n0 := P*vx - S*vy + R*vz
  set n1 := Q*vx + R*vy + S*vz
  set n2 := -R*vx + Q*vy + P*vz
  set n3 := -S*vx - P*vy + Q*vz
  have hdiff : rqx a b c d vx vy vz - rqx a0 b0 c0 d0 vx vy vz =
      p*n0 + q*n1 + r*n2 + s*n3 := by
    dsimp [rqx, p, q, r, s, P, Q, R, S, n0, n1, n2, n3]; ring
  have hnorm : n0^2 + n1^2 + n2^2 + n3^2 = (vx^2 + vy^2 + vz^2) * (P^2 + Q^2 + R^2 + S^2) := by
    dsimp [n0, n1, n2, n3]; ring
  rw [hdiff, show (vx^2 + vy^2 + vz^2) * (p^2 + q^2 + r^2 + s^2) * (P^2 + Q^2 + R^2 + S^2) =
      (p^2 + q^2 + r^2 + s^2) * (n0^2 + n1^2 + n2^2 + n3^2) by rw [hnorm]; ring]
  exact cauchy_schwarz_4 p q r s n0 n1 n2 n3

private lemma rqy_lipschitz (a b c d a0 b0 c0 d0 vx vy vz : ℝ) :
    (rqy a b c d vx vy vz - rqy a0 b0 c0 d0 vx vy vz)^2 ≤
    (vx^2 + vy^2 + vz^2) *
      ((a - a0)^2 + (b - b0)^2 + (c - c0)^2 + (d - d0)^2) *
      ((a + a0)^2 + (b + b0)^2 + (c + c0)^2 + (d + d0)^2) := by
  have h : ∀ w x y z : ℝ, rqy w x y z vx vy vz = rqx w y z x vy vz vx := by
    intros; dsimp [rqx, rqy]; ring
  rw [h, h]
  have := rqx_lipschitz a c d b a0 c0 d0 b0 vy vz vx
  linarith

private lemma rqz_lipschitz (a b c d a0 b0 c0 d0 vx vy vz : ℝ) :
    (rqz a b c d vx vy vz - rqz a0 b0 c0 d0 vx vy vz)^2 ≤
    (vx^2 + vy^2 + vz^2) *
      ((a - a0)^2 + (b - b0)^2 + (c - c0)^2 + (d - d0)^2) *
      ((a + a0)^2 + (b + b0)^2 + (c + c0)^2 + (d + d0)^2) := by
  have h : ∀ w x y z : ℝ, rqz w x y z vx vy vz = rqx w z x y vz vx vy := by
    intros; dsimp [rqx, rqz]; ring
  rw [h, h]
  have := rqx_lipschitz a d b c a0 d0 b0 c0 vz vx vy
  linarith

private def okOne (a b c d vx vy vz cap : ℤ) : Bool :=
  (qx a b c d vx vy vz).natAbs ≤ cap.toNat ||
  (qy a b c d vx vy vz).natAbs ≤ cap.toNat ||
  (qz a b c d vx vy vz).natAbs ≤ cap.toNat

private def okFour (a b c d vx vy vz cap : ℤ) : Bool :=
  okOne a b c d vx vy vz cap ||
  okOne a (-b) c d vx vy vz cap ||
  okOne a b (-c) d vx vy vz cap ||
  okOne a b c (-d) vx vy vz cap

private def checkAll (vx vy vz cap : ℤ) : Bool :=
  (List.range 4).all fun i =>
    let a0 : ℤ := i + 4
    (List.range 21).all fun b0 =>
      (List.range (b0 + 1)).all fun c0 =>
        (List.range (c0 + 1)).all fun d0 =>
          let s := a0*a0 + (b0:ℤ)*(b0:ℤ) + (c0:ℤ)*(c0:ℤ) + (d0:ℤ)*(d0:ℤ)
          !(decide (361 ≤ s) && decide (s ≤ 441)) || okFour a0 b0 c0 d0 vx vy vz cap

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check142 : checkAll 5 6 9 1240 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem check427 : checkAll 9 11 15 2500 = true := by decide +kernel

private lemma extract_okFour {vx vy vz cap : ℤ} (hcap : 0 ≤ cap)
    (h : checkAll vx vy vz cap = true)
    {a0 b0 c0 d0 : ℤ}
    (ha_lo : 4 ≤ a0) (ha_hi : a0 ≤ 7)
    (hd_lo : 0 ≤ d0) (hdc : d0 ≤ c0) (hcb : c0 ≤ b0) (hb_hi : b0 ≤ 20)
    (hs_lo : 361 ≤ a0^2 + b0^2 + c0^2 + d0^2)
    (hs_hi : a0^2 + b0^2 + c0^2 + d0^2 ≤ 441) :
    ∃ s1 s2 s3 : ℤ, (s1 = 1 ∨ s1 = -1) ∧ (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧
      (|qx a0 (s1*b0) (s2*c0) (s3*d0) vx vy vz| ≤ cap ∨
       |qy a0 (s1*b0) (s2*c0) (s3*d0) vx vy vz| ≤ cap ∨
       |qz a0 (s1*b0) (s2*c0) (s3*d0) vx vy vz| ≤ cap) := by
  have hi : (a0 - 4).toNat ∈ List.range 4 := by rw [List.mem_range]; omega
  have hb : b0.toNat ∈ List.range 21 := by rw [List.mem_range]; omega
  have hc : c0.toNat ∈ List.range (b0.toNat + 1) := by rw [List.mem_range]; omega
  have hd : d0.toNat ∈ List.range (c0.toNat + 1) := by rw [List.mem_range]; omega
  simp only [checkAll, List.all_eq_true] at h
  have hrow := h _ hi _ hb _ hc _ hd
  have hae : ((a0 - 4).toNat : ℤ) + 4 = a0 := by omega
  have hbe : (b0.toNat : ℤ) = b0 := by omega
  have hce : (c0.toNat : ℤ) = c0 := by omega
  have hde : (d0.toNat : ℤ) = d0 := by omega
  rw [hae, hbe, hce, hde] at hrow
  have hsq : a0 * a0 + b0 * b0 + c0 * c0 + d0 * d0 = a0^2 + b0^2 + c0^2 + d0^2 := by ring
  rw [hsq] at hrow
  have hcond : (decide (361 ≤ a0^2 + b0^2 + c0^2 + d0^2) &&
                decide (a0^2 + b0^2 + c0^2 + d0^2 ≤ 441)) = true := by
    simp [hs_lo, hs_hi]
  rw [hcond] at hrow
  simp only [Bool.not_true, Bool.false_or, okFour, Bool.or_eq_true] at hrow
  have hle : ∀ t : ℤ, t.natAbs ≤ cap.toNat → |t| ≤ cap := by
    intro t ht
    have h1 : (t.natAbs : ℤ) ≤ (cap.toNat : ℤ) := by exact_mod_cast ht
    rw [Int.natCast_natAbs, Int.toNat_of_nonneg hcap] at h1
    exact h1
  have extractOne : ∀ {b c d : ℤ}, okOne a0 b c d vx vy vz cap = true →
      |qx a0 b c d vx vy vz| ≤ cap ∨ |qy a0 b c d vx vy vz| ≤ cap ∨ |qz a0 b c d vx vy vz| ≤ cap := by
    intro b c d ho
    simp only [okOne, Bool.or_eq_true, decide_eq_true_eq] at ho
    rcases ho with (t | t) | t
    · exact Or.inl (hle _ t)
    · exact Or.inr (Or.inl (hle _ t))
    · exact Or.inr (Or.inr (hle _ t))
  rcases hrow with ((h0 | h0) | h0) | h0
  · exact ⟨1, 1, 1, Or.inl rfl, Or.inl rfl, Or.inl rfl, by simpa using extractOne h0⟩
  · exact ⟨-1, 1, 1, Or.inr rfl, Or.inl rfl, Or.inl rfl, by simpa using extractOne h0⟩
  · exact ⟨1, -1, 1, Or.inl rfl, Or.inr rfl, Or.inl rfl, by simpa using extractOne h0⟩
  · exact ⟨1, 1, -1, Or.inl rfl, Or.inl rfl, Or.inr rfl, by simpa using extractOne h0⟩

/-! ## Part 3: Choosing a good quaternion of norm `p` and concluding `H2` -/

private lemma exists_good_quaternion (p : ℕ) (hp : p.Prime) (hbig : 199 < p) :
    ∃ a b c d : ℤ, 0 ≤ a ∧ 0 ≤ d ∧ d ≤ c ∧ c ≤ b ∧
      a^2 + b^2 + c^2 + d^2 = (p : ℤ) ∧
      (p : ℤ) ≤ 25 * a^2 ∧ 400 * a^2 ≤ 49 * (p : ℤ) := by
  let k0 : ℕ := Nat.sqrt (49 * p / 400)
  have hk0_sq_le : 400 * k0 ^ 2 ≤ 49 * p := by
    have := Nat.sqrt_le (49 * p / 400)
    have h1 : k0 ^ 2 ≤ 49 * p / 400 := by simpa [pow_two] using this
    have h2 : 400 * (49 * p / 400) ≤ 49 * p := Nat.mul_div_le _ _
    omega
  have hk0_succ_gt : 49 * p < 400 * (k0 + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt (49 * p / 400)
    have h1 : 49 * p / 400 < (k0 + 1) ^ 2 := by simpa [pow_two] using this
    omega
  have hk0_ge : 4 ≤ k0 := by
    by_contra! h
    have : (k0 + 1) ^ 2 ≤ 16 := by nlinarith
    omega
  let k1 : ℕ := k0 - 1
  have hk1_sq_le : 400 * k1 ^ 2 ≤ 49 * p := by
    have : k1 ^ 2 ≤ k0 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith [hk0_sq_le]
  have hk1_low : p ≤ 25 * k1 ^ 2 := by
    by_contra! h
    have hk1_ge3 : 3 ≤ k1 := by omega
    have h1225 : 400 * (k1 + 2) ^ 2 ≤ 1225 * k1 ^ 2 := by
      have hk1z : (3 : ℤ) ≤ (k1 : ℤ) := by exact_mod_cast hk1_ge3
      have h1 : (400 : ℤ) * ((k1 : ℤ) + 2) ^ 2 ≤ 1225 * (k1 : ℤ) ^ 2 := by nlinarith [hk1z]
      exact_mod_cast h1
    have heq_k : k1 + 2 = k0 + 1 := by omega
    rw [heq_k] at h1225
    nlinarith [hk0_succ_gt, h, h1225]
  have hk0_low : p ≤ 25 * k0 ^ 2 := by
    have : k1 ^ 2 ≤ k0 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    nlinarith [hk1_low]
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  -- Pick k ∈ {k0, k1} so that (p - k^2) % 4 ∈ {1, 2}
  have hsq_even : ∀ n : ℕ, n % 2 = 0 → n ^ 2 % 4 = 0 := by
    intro n hn
    obtain ⟨t, rfl⟩ : 2 ∣ n := by omega
    rw [show (2 * t) ^ 2 = 4 * t ^ 2 by ring]; omega
  have hsq_odd : ∀ n : ℕ, n % 2 = 1 → n ^ 2 % 4 = 1 := by
    intro n hn
    obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring]; omega
  have hk_exists : ∃ k : ℕ, k ^ 2 ≤ p ∧ p ≤ 25 * k ^ 2 ∧ 400 * k ^ 2 ≤ 49 * p ∧
      ((p - k ^ 2) % 4 = 1 ∨ (p - k ^ 2) % 4 = 2) := by
    by_cases hp4 : p % 4 = 1
    · by_cases hev : k0 % 2 = 0
      · refine ⟨k0, by nlinarith [hk0_sq_le], hk0_low, hk0_sq_le, Or.inl ?_⟩
        have hksq := hsq_even k0 hev; omega
      · refine ⟨k1, by nlinarith [hk1_sq_le], hk1_low, hk1_sq_le, Or.inl ?_⟩
        have hksq := hsq_even k1 (by omega); omega
    · have hp4' : p % 4 = 3 := by omega
      by_cases hodd : k0 % 2 = 1
      · refine ⟨k0, by nlinarith [hk0_sq_le], hk0_low, hk0_sq_le, Or.inr ?_⟩
        have hksq := hsq_odd k0 hodd; omega
      · refine ⟨k1, by nlinarith [hk1_sq_le], hk1_low, hk1_sq_le, Or.inr ?_⟩
        have hksq := hsq_odd k1 (by omega); omega
  obtain ⟨k, hkle, hklow, hkhi, hkmod⟩ := hk_exists
  obtain ⟨x, y, z, hxyz⟩ := three_squares_of_mod_four (p - k ^ 2) hkmod
  have hsum : (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 + (z.natAbs : ℤ) ^ 2 = (p : ℤ) - (k : ℤ) ^ 2 := by
    have hsub : ((p - k ^ 2 : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) ^ 2 := by
      rw [Nat.cast_sub hkle]; push_cast; rfl
    simpa [Int.natCast_natAbs, sq_abs, hsub] using hxyz.symm
  have sort3 : ∀ u v w : ℤ, 0 ≤ u → 0 ≤ v → 0 ≤ w →
      ∃ b c d : ℤ, 0 ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b^2 + c^2 + d^2 = u^2 + v^2 + w^2 := by
    intro u v w hu hv hw
    by_cases h1 : u ≤ v
    · by_cases h2 : v ≤ w
      · exact ⟨w, v, u, hu, h1, h2, by ring⟩
      · by_cases h3 : u ≤ w
        · exact ⟨v, w, u, hu, h3, by omega, by ring⟩
        · exact ⟨v, u, w, hw, by omega, h1, by ring⟩
    · by_cases h2 : u ≤ w
      · exact ⟨w, u, v, hv, by omega, h2, by ring⟩
      · by_cases h3 : v ≤ w
        · exact ⟨u, w, v, hv, h3, by omega, by ring⟩
        · exact ⟨u, v, w, hw, by omega, by omega, by ring⟩
  obtain ⟨b, c, d, hd0, hdc, hcb, hbcd⟩ := sort3 x.natAbs y.natAbs z.natAbs (by positivity) (by positivity) (by positivity)
  refine ⟨k, b, c, d, by positivity, hd0, hdc, hcb, ?_, by exact_mod_cast hklow, by exact_mod_cast hkhi⟩
  linarith [hbcd, hsum]

private lemma round_to_int (r : ℝ) : |r - (⌊r + 1 / 2⌋ : ℤ)| ≤ 1 / 2 := by
  rw [abs_le]
  exact ⟨by have := Int.floor_le (r + 1 / 2); linarith,
         by have := Int.lt_floor_add_one (r + 1 / 2); linarith⟩

private lemma norm_round_bounds (u0 u1 u2 u3 : ℝ) (a0 b0 c0 d0 : ℤ)
    (hu : u0^2 + u1^2 + u2^2 + u3^2 = 400)
    (hd : (u0 - a0)^2 + (u1 - b0)^2 + (u2 - c0)^2 + (u3 - d0)^2 ≤ 1) :
    361 ≤ a0^2 + b0^2 + c0^2 + d0^2 ∧ a0^2 + b0^2 + c0^2 + d0^2 ≤ 441 := by
  set S0 : ℝ := (a0:ℝ)^2 + (b0:ℝ)^2 + (c0:ℝ)^2 + (d0:ℝ)^2
  set p0 := u0 - a0; set q0 := u1 - b0; set r0 := u2 - c0; set s0 := u3 - d0
  have hdp_sq : p0^2 + q0^2 + r0^2 + s0^2 ≤ 1 := hd
  have hdot_le : (u0*p0 + u1*q0 + u2*r0 + u3*s0)^2 ≤ 400 := by
    have hcs := cauchy_schwarz_4 u0 u1 u2 u3 p0 q0 r0 s0
    rw [hu] at hcs
    nlinarith only [hcs, hdp_sq]
  have hdot_lo : -20 ≤ u0*p0 + u1*q0 + u2*r0 + u3*s0 := by nlinarith only [hdot_le]
  have hexpand : S0 = 400 - 2*(u0*p0 + u1*q0 + u2*r0 + u3*s0) + (p0^2 + q0^2 + r0^2 + s0^2) := by
    dsimp [S0, p0, q0, r0, s0]; linarith [hu]
  have hhi : S0 ≤ 441 := by linarith [hexpand, hdot_lo, hdp_sq]
  have hlo : (361 : ℝ) ≤ S0 := by
    have hcs2 := cauchy_schwarz_4 a0 b0 c0 d0 p0 q0 r0 s0
    have hdot2_sq : (a0*p0 + b0*q0 + c0*r0 + d0*s0)^2 ≤ S0 := by nlinarith only [hcs2, hdp_sq]
    have h400_eq : 400 = S0 + 2*(a0*p0 + b0*q0 + c0*r0 + d0*s0) + (p0^2 + q0^2 + r0^2 + s0^2) := by
      dsimp [S0, p0, q0, r0, s0]; linarith [hu]
    set t := a0*p0 + b0*q0 + c0*r0 + d0*s0
    by_contra! hlt
    have h1 : 399 - S0 ≤ 2 * t := by linarith [h400_eq, hdp_sq]
    have h2 : 0 ≤ 399 - S0 := by linarith [hlt]
    have hsq1 : (399 - S0) ^ 2 ≤ 4 * S0 := by
      have : (399 - S0) ^ 2 ≤ (2 * t) ^ 2 := by nlinarith only [h1, h2]
      linarith only [this, hdot2_sq]
    have hfact : 0 < (361 - S0) * (441 - S0) := mul_pos (by linarith only [hlt]) (by linarith only [hlt])
    nlinarith only [hsq1, hfact]
  exact ⟨by dsimp [S0] at hlo; exact_mod_cast hlo, by dsimp [S0] at hhi; exact_mod_cast hhi⟩

set_option maxHeartbeats 800000 in
private lemma quat_bound (p : ℕ) (hp : p.Prime) (hbig : 199 < p)
    (vx vy vz dval cap err : ℤ)
    (hdval : vx ^ 2 + vy ^ 2 + vz ^ 2 = dval)
    (hcap : 0 ≤ cap) (herr : 0 ≤ err)
    (hcheck : checkAll vx vy vz cap = true)
    (hlip : dval * 41 ^ 2 ≤ err ^ 2)
    (hfinal : 6 * (cap + err) ^ 2 ≤ dval * 400 ^ 2) :
    ∃ x y z : ℤ, (dval : ℤ) * (p : ℤ) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      6 * x ^ 2 ≤ dval * (p : ℤ) ^ 2 := by
  obtain ⟨a, b, c, d, ha0, hd0, hdc, hcb, hnorm, halow, hahi⟩ := exists_good_quaternion p hp hbig
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsp : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsp_sq : Real.sqrt p ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  -- Unit vector u = (ua, ub, uc, ud) = (a, b, c, d) / √p
  let ua : ℝ := (a : ℝ) / Real.sqrt p
  let ub : ℝ := (b : ℝ) / Real.sqrt p
  let uc : ℝ := (c : ℝ) / Real.sqrt p
  let ud : ℝ := (d : ℝ) / Real.sqrt p
  have hunorm : ua ^ 2 + ub ^ 2 + uc ^ 2 + ud ^ 2 = 1 := by
    dsimp [ua, ub, uc, ud]
    field_simp [hsp.ne']
    rw [hsp_sq]
    exact_mod_cast hnorm
  have hu_pos : 0 ≤ ua ∧ 0 ≤ ud ∧ ud ≤ uc ∧ uc ≤ ub := by
    dsimp [ua, ub, uc, ud]
    refine ⟨div_nonneg (by exact_mod_cast ha0) hsp.le,
            div_nonneg (by exact_mod_cast hd0) hsp.le,
            div_le_div_of_nonneg_right (by exact_mod_cast hdc) hsp.le,
            div_le_div_of_nonneg_right (by exact_mod_cast hcb) hsp.le⟩
  have hua_lo : 4 ≤ 20 * ua := by
    dsimp [ua]
    have h1 : (p : ℝ) ≤ 25 * (a : ℝ) ^ 2 := by exact_mod_cast halow
    have h2 : Real.sqrt p ≤ 5 * (a : ℝ) := by
      have ha_nn : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha0
      nlinarith [hsp_sq, h1, hsp, ha_nn]
    field_simp [hsp.ne']; linarith
  have hua_hi : 20 * ua ≤ 7 := by
    dsimp [ua]
    have h1 : 400 * (a : ℝ) ^ 2 ≤ 49 * (p : ℝ) := by exact_mod_cast hahi
    have h2 : 20 * (a : ℝ) ≤ 7 * Real.sqrt p := by
      have : (0 : ℝ) ≤ a := by exact_mod_cast ha0
      nlinarith [hsp_sq, h1, hsp]
    field_simp [hsp.ne']; linarith
  have hub_hi : 20 * ub ≤ 20 := by
    have : ub ^ 2 ≤ 1 := by nlinarith [hunorm, sq_nonneg ua, sq_nonneg uc, sq_nonneg ud]
    nlinarith [hu_pos.1, hu_pos.2.1, hu_pos.2.2.1, hu_pos.2.2.2]
  -- Round 20*u to integers (a0, b0, c0, d0)
  let a0 : ℤ := ⌊20 * ua + 1 / 2⌋
  let b0 : ℤ := ⌊20 * ub + 1 / 2⌋
  let c0 : ℤ := ⌊20 * uc + 1 / 2⌋
  let d0 : ℤ := ⌊20 * ud + 1 / 2⌋
  have ha0r : |20 * ua - a0| ≤ 1 / 2 := round_to_int (20 * ua)
  have hb0r : |20 * ub - b0| ≤ 1 / 2 := round_to_int (20 * ub)
  have hc0r : |20 * uc - c0| ≤ 1 / 2 := round_to_int (20 * uc)
  have hd0r : |20 * ud - d0| ≤ 1 / 2 := round_to_int (20 * ud)
  have ha0_lo : 4 ≤ a0 := by
    have := (abs_le.mp ha0r).2
    have : (3 : ℤ) < a0 := by exact_mod_cast (by linarith : (3 : ℝ) < a0)
    omega
  have ha0_hi : a0 ≤ 7 := by
    have := (abs_le.mp ha0r).1
    have : (a0 : ℝ) < 8 := by linarith
    have : a0 < 8 := by exact_mod_cast this
    omega
  have hb0_hi : b0 ≤ 20 := by
    have := (abs_le.mp hb0r).1
    have : (b0 : ℝ) < 21 := by linarith
    have : b0 < 21 := by exact_mod_cast this
    omega
  have hd0_lo : 0 ≤ d0 := by
    have := (abs_le.mp hd0r).2
    have : (-1 : ℝ) < d0 := by linarith [hu_pos.2.1]
    have : (-1 : ℤ) < d0 := by exact_mod_cast this
    omega
  have hd0c0 : d0 ≤ c0 := Int.floor_mono (by linarith [hu_pos.2.2.1])
  have hc0b0 : c0 ≤ b0 := Int.floor_mono (by linarith [hu_pos.2.2.2])
  -- Distance bounds: ‖20*u - u0‖^2 ≤ 1 and ‖20*u + u0‖^2 ≤ 41^2
  have hdiff_sq : (20*ua - a0)^2 + (20*ub - b0)^2 + (20*uc - c0)^2 + (20*ud - d0)^2 ≤ 1 := by
    have hsq : ∀ t : ℝ, |t| ≤ 1 / 2 → t ^ 2 ≤ 1 / 4 := fun t ht => by
      nlinarith [sq_abs t, abs_nonneg t]
    linarith [hsq _ ha0r, hsq _ hb0r, hsq _ hc0r, hsq _ hd0r]
  have hnorm_u0_bounds : 361 ≤ a0^2 + b0^2 + c0^2 + d0^2 ∧ a0^2 + b0^2 + c0^2 + d0^2 ≤ 441 :=
    norm_round_bounds (20*ua) (20*ub) (20*uc) (20*ud) a0 b0 c0 d0 (by linarith [hunorm]) hdiff_sq
  -- Apply verified finite check
  obtain ⟨s1, s2, s3, hs1, hs2, hs3, hcoord⟩ :=
    extract_okFour hcap hcheck ha0_lo ha0_hi hd0_lo hd0c0 hc0b0 hb0_hi
      hnorm_u0_bounds.1 hnorm_u0_bounds.2
  have hs_sq : ∀ t : ℤ, (t = 1 ∨ t = -1) → t ^ 2 = 1 := by rintro t (rfl | rfl) <;> norm_num
  have hs1r : (s1 : ℝ) ^ 2 = 1 := by exact_mod_cast hs_sq s1 hs1
  have hs2r : (s2 : ℝ) ^ 2 = 1 := by exact_mod_cast hs_sq s2 hs2
  have hs3r : (s3 : ℝ) ^ 2 = 1 := by exact_mod_cast hs_sq s3 hs3
  have hdiff_s : (20*ua - a0)^2 + (s1*(20*ub) - s1*b0)^2 + (s2*(20*uc) - s2*c0)^2 + (s3*(20*ud) - s3*d0)^2 ≤ 1 := by
    have : ∀ (t : ℝ), t^2 = 1 → ∀ x y : ℝ, (t*x - t*y)^2 = (x - y)^2 := fun t ht x y => by
      rw [← mul_sub, mul_pow, ht, one_mul]
    rw [this _ hs1r, this _ hs2r, this _ hs3r]; exact hdiff_sq
  have hsum_s : (20*ua + a0)^2 + (s1*(20*ub) + s1*b0)^2 + (s2*(20*uc) + s2*c0)^2 + (s3*(20*ud) + s3*d0)^2 ≤ 41^2 := by
    have hnorm20 : (20*ua)^2 + (20*ub)^2 + (20*uc)^2 + (20*ud)^2 = 400 := by linarith [hunorm]
    have hs_eq : (20*ua + a0)^2 + (s1*(20*ub) + s1*b0)^2 + (s2*(20*uc) + s2*c0)^2 + (s3*(20*ud) + s3*d0)^2 =
        (20*ua + a0)^2 + (20*ub + b0)^2 + (20*uc + c0)^2 + (20*ud + d0)^2 := by
      have : ∀ (t : ℝ), t^2 = 1 → ∀ x y : ℝ, (t*x + t*y)^2 = (x + y)^2 := fun t ht x y => by
        rw [← mul_add, mul_pow, ht, one_mul]
      rw [this _ hs1r, this _ hs2r, this _ hs3r]
    rw [hs_eq]
    have hS_hi : (a0:ℝ)^2 + b0^2 + c0^2 + d0^2 ≤ 441 := by exact_mod_cast hnorm_u0_bounds.2
    have hdot_le : (20*ua*(a0:ℝ) + 20*ub*b0 + 20*uc*c0 + 20*ud*d0)^2 ≤ 400 * 441 := by
      have hcs := cauchy_schwarz_4 (20*ua) (20*ub) (20*uc) (20*ud) a0 b0 c0 d0
      rw [hnorm20] at hcs; exact hcs.trans (by linarith only [hS_hi])
    have hdot_hi : 20*ua*(a0:ℝ) + 20*ub*b0 + 20*uc*c0 + 20*ud*d0 ≤ 420 := by nlinarith only [hdot_le]
    have hexp : (20*ua + a0)^2 + (20*ub + b0)^2 + (20*uc + c0)^2 + (20*ud + d0)^2 =
        400 + 2*(20*ua*(a0:ℝ) + 20*ub*b0 + 20*uc*c0 + 20*ud*d0) + ((a0:ℝ)^2 + b0^2 + c0^2 + d0^2) := by
      linarith only [hnorm20]
    linarith only [hexp, hdot_hi, hS_hi]
  have hdval_r : (vx:ℝ)^2 + (vy:ℝ)^2 + (vz:ℝ)^2 = (dval:ℝ) := by exact_mod_cast hdval
  have hlip_r : (dval:ℝ) * 41^2 ≤ (err:ℝ)^2 := by exact_mod_cast hlip
  have hfinal_r : 6 * ((cap:ℝ) + (err:ℝ))^2 ≤ (dval:ℝ) * 400^2 := by exact_mod_cast hfinal
  have hnorm_s : a^2 + (s1*b)^2 + (s2*c)^2 + (s3*d)^2 = (p:ℤ) := by
    rw [mul_pow, mul_pow, mul_pow, hs_sq s1 hs1, hs_sq s2 hs2, hs_sq s3 hs3]; simpa using hnorm
  have hsum_xyz := q_sum_sq a (s1*b) (s2*c) (s3*d) vx vy vz
  rw [hdval, hnorm_s] at hsum_xyz
  have finish : ∀ (f_int : ℤ) (f_r : ℝ → ℝ → ℝ → ℝ → ℝ),
      f_r (a:ℝ) (s1*b:ℝ) (s2*c:ℝ) (s3*d:ℝ) = (f_int : ℝ) →
      f_r (20*ua) (s1*(20*ub)) (s2*(20*uc)) (s3*(20*ud)) = 400 / (p:ℝ) * (f_int : ℝ) →
      (f_r (20*ua) (s1*(20*ub)) (s2*(20*uc)) (s3*(20*ud)) - f_r a0 (s1*b0) (s2*c0) (s3*d0))^2 ≤
        ((vx:ℝ)^2 + vy^2 + vz^2) *
        ((20*ua - a0)^2 + (s1*(20*ub) - s1*b0)^2 + (s2*(20*uc) - s2*c0)^2 + (s3*(20*ud) - s3*d0)^2) *
        ((20*ua + a0)^2 + (s1*(20*ub) + s1*b0)^2 + (s2*(20*uc) + s2*c0)^2 + (s3*(20*ud) + s3*d0)^2) →
      |f_r a0 (s1*b0) (s2*c0) (s3*d0)| ≤ (cap:ℝ) →
      6 * f_int ^ 2 ≤ dval * (p : ℤ) ^ 2 := by
    intro f_int f_r _ hscale hl hbd
    have hdiff_le : (f_r (20*ua) (s1*(20*ub)) (s2*(20*uc)) (s3*(20*ud)) -
        f_r a0 (s1*b0) (s2*c0) (s3*d0))^2 ≤ (err:ℝ)^2 := by
      have hd_nn : (0:ℝ) ≤ (dval:ℝ) := by
        have : 0 ≤ vx^2 + vy^2 + vz^2 := by positivity
        rw [hdval] at this; exact_mod_cast this
      calc _ ≤ (dval:ℝ) * 1 * 41^2 := by
            rw [hdval_r] at hl
            exact hl.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdiff_s hd_nn) hsum_s
              (by positivity) (by linarith only [hd_nn]))
        _ ≤ (err:ℝ)^2 := by linarith only [hlip_r]
    have habs_diff : |f_r (20*ua) (s1*(20*ub)) (s2*(20*uc)) (s3*(20*ud)) -
        f_r a0 (s1*b0) (s2*c0) (s3*d0)| ≤ (err:ℝ) := by
      have herr_r : (0:ℝ) ≤ err := by exact_mod_cast herr
      set δ := |f_r (20*ua) (s1*(20*ub)) (s2*(20*uc)) (s3*(20*ud)) -
        f_r a0 (s1*b0) (s2*c0) (s3*d0)|
      have hδ_nn : 0 ≤ δ := abs_nonneg _
      have hδ_sq : δ ^ 2 ≤ (err:ℝ) ^ 2 := by
        simpa [δ, sq_abs] using hdiff_le
      nlinarith only [hδ_nn, herr_r, hδ_sq]
    have htri : |f_r (20*ua) (s1*(20*ub)) (s2*(20*uc)) (s3*(20*ud))| ≤ (cap:ℝ) + (err:ℝ) := by
      have := abs_add_le (f_r (20*ua) (s1*(20*ub)) (s2*(20*uc)) (s3*(20*ud)) -
          f_r a0 (s1*b0) (s2*c0) (s3*d0)) (f_r a0 (s1*b0) (s2*c0) (s3*d0))
      rw [sub_add_cancel] at this
      linarith only [this, habs_diff, hbd]
    rw [hscale, abs_mul, abs_of_pos (div_pos (by norm_num) hp_pos)] at htri
    have hsq : (400 / (p:ℝ) * |(f_int:ℝ)|)^2 ≤ ((cap:ℝ) + (err:ℝ))^2 := by
      have hnn : (0:ℝ) ≤ 400 / (p:ℝ) * |(f_int:ℝ)| := by positivity
      exact pow_le_pow_left₀ hnn htri 2
    have hsq' : 400^2 * (f_int:ℝ)^2 ≤ ((cap:ℝ) + (err:ℝ))^2 * (p:ℝ)^2 := by
      rw [mul_pow, sq_abs] at hsq
      have : (400 / (p:ℝ))^2 * (f_int:ℝ)^2 * (p:ℝ)^2 ≤ ((cap:ℝ) + (err:ℝ))^2 * (p:ℝ)^2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      field_simp [hp_pos.ne'] at this
      linarith only [this]
    have hres_r : 6 * (f_int:ℝ)^2 ≤ (dval:ℝ) * (p:ℝ)^2 := by
      nlinarith only [hsq', hfinal_r, sq_nonneg (p:ℝ)]
    exact_mod_cast hres_r
  rcases hcoord with hx | hy | hz
  · refine ⟨qx a (s1*b) (s2*c) (s3*d) vx vy vz, qy a (s1*b) (s2*c) (s3*d) vx vy vz,
            qz a (s1*b) (s2*c) (s3*d) vx vy vz, hsum_xyz.symm, ?_⟩
    exact finish _ (fun w x y z => rqx w x y z vx vy vz)
      (by simp [rqx, qx])
      (by dsimp [rqx, qx, ua, ub, uc, ud]; field_simp [hsp.ne']; rw [hsp_sq]; push_cast; ring)
      (rqx_lipschitz _ _ _ _ _ _ _ _ vx vy vz)
      (by rw [show rqx (a0:ℝ) (s1*b0:ℝ) (s2*c0:ℝ) (s3*d0:ℝ) vx vy vz =
            ((qx a0 (s1*b0) (s2*c0) (s3*d0) vx vy vz : ℤ) : ℝ) by simp [rqx, qx]]; exact_mod_cast hx)
  · refine ⟨qy a (s1*b) (s2*c) (s3*d) vx vy vz, qx a (s1*b) (s2*c) (s3*d) vx vy vz,
            qz a (s1*b) (s2*c) (s3*d) vx vy vz, by linarith [hsum_xyz], ?_⟩
    exact finish _ (fun w x y z => rqy w x y z vx vy vz)
      (by simp [rqy, qy])
      (by dsimp [rqy, qy, ua, ub, uc, ud]; field_simp [hsp.ne']; rw [hsp_sq]; push_cast; ring)
      (rqy_lipschitz _ _ _ _ _ _ _ _ vx vy vz)
      (by rw [show rqy (a0:ℝ) (s1*b0:ℝ) (s2*c0:ℝ) (s3*d0:ℝ) vx vy vz =
            ((qy a0 (s1*b0) (s2*c0) (s3*d0) vx vy vz : ℤ) : ℝ) by simp [rqy, qy]]; exact_mod_cast hy)
  · refine ⟨qz a (s1*b) (s2*c) (s3*d) vx vy vz, qx a (s1*b) (s2*c) (s3*d) vx vy vz,
            qy a (s1*b) (s2*c) (s3*d) vx vy vz, by linarith [hsum_xyz], ?_⟩
    exact finish _ (fun w x y z => rqz w x y z vx vy vz)
      (by simp [rqz, qz])
      (by dsimp [rqz, qz, ua, ub, uc, ud]; field_simp [hsp.ne']; rw [hsp_sq]; push_cast; ring)
      (rqz_lipschitz _ _ _ _ _ _ _ _ vx vy vz)
      (by rw [show rqz (a0:ℝ) (s1*b0:ℝ) (s2*c0:ℝ) (s3*d0:ℝ) vx vy vz =
            ((qz a0 (s1*b0) (s2*c0) (s3*d0) vx vy vz : ℤ) : ℝ) by simp [rqz, qz]]; exact_mod_cast hz)

private lemma witnessed_int (n : ℕ) (x y z : ℤ) (s : (n : ℤ) = x^2 + y^2 + z^2)
    (good : 6 * x^2 ≤ (n : ℤ)) : 6 * (OMA.S_oeis_a375204.a n).toNat ^ 2 ≤ n := by
  classical
  have e : (n : ℤ) = (x.natAbs : ℤ)^2 + y^2 + z^2 := by simpa [Int.natCast_natAbs, sq_abs] using s
  have ex : ∃ x' : ℕ, ∃ v w : ℤ, (n : ℤ) = (x' : ℤ)^2 + v^2 + w^2 := ⟨x.natAbs, y, z, e⟩
  have b : Nat.find ex ≤ x.natAbs := Nat.find_min' ex ⟨y, z, e⟩
  rw [OMA.S_oeis_a375204.a, dif_pos ex, Int.toNat_natCast]
  have good' : 6 * x.natAbs ^ 2 ≤ n := by
    have : ((6 * x.natAbs ^ 2 : ℕ) : ℤ) ≤ (n : ℤ) := by
      push_cast; simpa [Int.natCast_natAbs, sq_abs] using good
    exact_mod_cast this
  exact (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left b 2)).trans good'

end OMA.R_oeis_a375204_R2_H1_R1.H2Proof

theorem OMA.solution : OMA.R_oeis_a375204_R2_H1_R1.H2 := by
  intro d p hd hp hbig
  rcases hd with rfl | rfl
  · obtain ⟨x, y, z, hsum, hbd⟩ :=
      OMA.R_oeis_a375204_R2_H1_R1.H2Proof.quat_bound p hp hbig 5 6 9 142 1240 500
        (by norm_num) (by norm_num) (by norm_num)
        OMA.R_oeis_a375204_R2_H1_R1.H2Proof.check142 (by norm_num) (by norm_num)
    exact OMA.R_oeis_a375204_R2_H1_R1.H2Proof.witnessed_int (142 * p ^ 2) x y z
      (by push_cast; exact hsum) (by push_cast; exact hbd)
  · obtain ⟨x, y, z, hsum, hbd⟩ :=
      OMA.R_oeis_a375204_R2_H1_R1.H2Proof.quat_bound p hp hbig 9 11 15 427 2500 860
        (by norm_num) (by norm_num) (by norm_num)
        OMA.R_oeis_a375204_R2_H1_R1.H2Proof.check427 (by norm_num) (by norm_num)
    exact OMA.R_oeis_a375204_R2_H1_R1.H2Proof.witnessed_int (427 * p ^ 2) x y z
      (by push_cast; exact hsum) (by push_cast; exact hbd)
