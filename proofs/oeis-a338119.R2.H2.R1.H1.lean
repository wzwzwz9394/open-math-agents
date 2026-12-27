import OMAReductions.R_oeis_a338119_R2_H2_R1
import Mathlib

namespace OMA.R_oeis_a338119_R2_H2_R1.H1Proof

open MeasureTheory Matrix
open scoped NumberTheorySymbols

/-! ## Part 1: Unimodular extensions and quadratic forms -/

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

private lemma qf2_mul_congr (B : Matrix (Fin 2) (Fin 2) ℤ) (Q : Matrix (Fin 2) (Fin 2) ℤ)
    (w : Fin 2 → ℤ) :
    qf2 (Qᵀ * B * Q) w = qf2 B (Q.mulVec w) := by
  simp [qf2, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring

private lemma qf3_mul_congr (A : Matrix (Fin 3) (Fin 3) ℤ) (P : Matrix (Fin 3) (Fin 3) ℤ)
    (v : Fin 3 → ℤ) :
    qf3 (Pᵀ * A * P) v = qf3 A (P.mulVec v) := by
  simp [qf3, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]; ring

private lemma is_prim2_of_sq_free_val {B : Matrix (Fin 2) (Fin 2) ℤ} {w : Fin 2 → ℤ}
    (h : qf2 B w = 1 ∨ qf2 B w = 2 ∨ qf2 B w = 3) :
    Int.gcd (w 0) (w 1) = 1 := by
  set g : ℤ := (Int.gcd (w 0) (w 1) : ℤ)
  obtain ⟨x, hx⟩ := Int.gcd_dvd_left (w 0) (w 1)
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right (w 0) (w 1)
  have hgdvd : g ^ 2 ∣ qf2 B w := by
    refine ⟨qf2 B ![x, y], ?_⟩
    dsimp only [qf2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hx' : w 0 = g * x := hx
    have hy' : w 1 = g * y := hy
    rw [hx', hy']; ring
  have hpos : 0 < qf2 B w := by rcases h with h | h | h <;> omega
  have hgn : g.natAbs ^ 2 ≤ (qf2 B w).natAbs := by
    have : (g ^ 2).natAbs ≤ (qf2 B w).natAbs := Int.natAbs_le_of_dvd_ne_zero hgdvd (by omega)
    simpa [Int.natAbs_pow] using this
  have hlt : g.natAbs < 2 := by
    rcases h with h | h | h <;> rw [h] at hgn <;> norm_num at hgn <;> nlinarith
  have hne0 : g.natAbs ≠ 0 := by
    intro h0
    have : g = 0 := Int.natAbs_eq_zero.mp h0
    rw [this] at hgdvd
    simp at hgdvd
    omega
  change g.natAbs = 1
  omega

private lemma is_prim3_of_val_le3 {A : Matrix (Fin 3) (Fin 3) ℤ} {v : Fin 3 → ℤ}
    (h : qf3 A v = 1 ∨ qf3 A v = 2 ∨ qf3 A v = 3) :
    Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) = 1 := by
  set g : ℤ := (Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) : ℤ)
  have h01 : g ∣ (Int.gcd (v 0) (v 1) : ℤ) := Int.gcd_dvd_left _ _
  obtain ⟨t0, ht0⟩ := dvd_trans h01 (Int.gcd_dvd_left _ _)
  obtain ⟨t1, ht1⟩ := dvd_trans h01 (Int.gcd_dvd_right _ _)
  obtain ⟨t2, ht2⟩ := Int.gcd_dvd_right (Int.gcd (v 0) (v 1) : ℤ) (v 2)
  have hgdvd : g ^ 2 ∣ qf3 A v := by
    refine ⟨qf3 A ![t0, t1, t2], ?_⟩
    dsimp only [qf3]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [ht0, ht1, ht2]; ring
  have hpos : 0 < qf3 A v := by rcases h with h | h | h <;> omega
  have hgn : g.natAbs ^ 2 ≤ (qf3 A v).natAbs := by
    have : (g ^ 2).natAbs ≤ (qf3 A v).natAbs := Int.natAbs_le_of_dvd_ne_zero hgdvd (by omega)
    simpa [Int.natAbs_pow] using this
  have hlt : g.natAbs < 2 := by
    rcases h with h | h | h <;> rw [h] at hgn <;> norm_num at hgn <;> nlinarith
  have hne0 : g.natAbs ≠ 0 := by
    intro h0
    have : g = 0 := Int.natAbs_eq_zero.mp h0
    rw [this] at hgdvd
    simp at hgdvd
    omega
  change g.natAbs = 1
  omega

private lemma is_prim2_of_val_eq_4 {B : Matrix (Fin 2) (Fin 2) ℤ} {w : Fin 2 → ℤ}
    (hmin : ∀ u : Fin 2 → ℤ, u ≠ 0 → 2 ≤ qf2 B u)
    (hw : qf2 B w = 4) :
    Int.gcd (w 0) (w 1) = 1 := by
  set g : ℤ := (Int.gcd (w 0) (w 1) : ℤ)
  obtain ⟨x, hx⟩ := Int.gcd_dvd_left (w 0) (w 1)
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right (w 0) (w 1)
  have hq : qf2 B w = g ^ 2 * qf2 B ![x, y] := by
    dsimp only [qf2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hx' : w 0 = g * x := hx
    have hy' : w 1 = g * y := hy
    rw [hx', hy']; ring
  rw [hw] at hq
  have hxy_ne : (![x, y] : Fin 2 → ℤ) ≠ 0 := by
    intro h0
    have h0' : x = 0 := by simpa using congrFun h0 0
    have h1' : y = 0 := by simpa using congrFun h0 1
    rw [h0', h1'] at hq
    simp [qf2, Fin.sum_univ_two] at hq
  have hge2 : 2 ≤ qf2 B ![x, y] := hmin ![x, y] hxy_ne
  have hg_lt : g.natAbs < 2 := by
    by_contra h
    push Not at h
    have hgn : (2 : ℤ) ≤ g.natAbs := by exact_mod_cast h
    have hgsq : (4 : ℤ) ≤ g ^ 2 := by
      have : (g.natAbs : ℤ) ^ 2 = g ^ 2 := by simp [sq_abs]
      nlinarith
    nlinarith
  have hne0 : g.natAbs ≠ 0 := by
    intro h0
    have : g = 0 := Int.natAbs_eq_zero.mp h0
    rw [this] at hq; norm_num at hq
  change g.natAbs = 1
  omega

/-! ## Part 2: General 2D Minkowski bound for positive-definite symmetric matrices -/

private lemma minkowski_vec_2 (B : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : B 0 1 = B 1 0) (hpos : 0 < B 0 0) (hdet_pos : 0 < B.det)
    (K : ℕ) (hbound : 16 * (B.det : ℝ) < (K : ℝ) ^ 2 * Real.pi ^ 2) :
    ∃ w : Fin 2 → ℤ, w ≠ 0 ∧ 0 < qf2 B w ∧ qf2 B w < K := by
  have ha_pos : (0 : ℝ) < B 0 0 := by exact_mod_cast hpos
  have hd_pos : (0 : ℝ) < B.det := by exact_mod_cast hdet_pos
  have hK_pos : (0 : ℝ) < K := by
    by_contra h
    push_neg at h
    have : (K : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg K)
    rw [this] at hbound; norm_num at hbound; linarith
  have hsa_pos : (0 : ℝ) < Real.sqrt (B 0 0) := Real.sqrt_pos.mpr ha_pos
  have hsd_pos : (0 : ℝ) < Real.sqrt B.det := Real.sqrt_pos.mpr hd_pos
  have hsq_a : Real.sqrt (B 0 0) ^ 2 = (B 0 0 : ℝ) := Real.sq_sqrt ha_pos.le
  have hsq_d : Real.sqrt B.det ^ 2 = (B.det : ℝ) := Real.sq_sqrt hd_pos.le
  have hne_a : Real.sqrt (B 0 0) ≠ 0 := hsa_pos.ne'
  have hdet_r : (B 0 0 : ℝ) * (B 1 1 : ℝ) - (B 0 1 : ℝ) ^ 2 = (B.det : ℝ) := by
    rw [Matrix.det_fin_two, ← hsym]
    have := congrArg (Int.cast (R := ℝ)) (rfl : B 0 0 * B 1 1 - B 0 1 * B 0 1 = _)
    push_cast; ring
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x =>
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          ![Real.sqrt (B 0 0) * x 0 + (B 0 1 : ℝ) / Real.sqrt (B 0 0) * x 1,
            Real.sqrt B.det / Real.sqrt (B 0 0) * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  have hL_norm : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖L x‖ ^ 2 = (B 0 0 : ℝ) * (x 0) ^ 2 + 2 * (B 0 1 : ℝ) * x 0 * x 1 + (B 1 1 : ℝ) * (x 1) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [L, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    field_simp [hne_a]
    rw [hsq_a, hsq_d]
    nlinarith [hdet_r]
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hxy
    change Real.sqrt (B 0 0) * x 0 + (B 0 1 : ℝ) / Real.sqrt (B 0 0) * x 1 =
           Real.sqrt (B 0 0) * y 0 + (B 0 1 : ℝ) / Real.sqrt (B 0 0) * y 1 at h0
    change Real.sqrt B.det / Real.sqrt (B 0 0) * x 1 =
           Real.sqrt B.det / Real.sqrt (B 0 0) * y 1 at h1
    have hda_ne : Real.sqrt B.det / Real.sqrt (B 0 0) ≠ 0 := (div_pos hsd_pos hsa_pos).ne'
    have hx1 : x 1 = y 1 := mul_left_cancel₀ hda_ne h1
    rw [hx1] at h0
    have hx0 : x 0 = y 0 := mul_left_cancel₀ hne_a (by linarith)
    ext i; fin_cases i <;> assumption
  let eL : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map eL
  have hfund := ZSpan.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hvol_F : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (Real.sqrt B.det) := by
    have hdet_eq : LinearMap.det L = Real.sqrt B.det := by
      have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L =
          !![Real.sqrt (B 0 0), (B 0 1 : ℝ) / Real.sqrt (B 0 0);
             0, Real.sqrt B.det / Real.sqrt (B 0 0)] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, hmat, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hne_a]; ring
    rw [show ZSpan.fundamentalDomain b = L '' ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis by
      ext x
      simp only [Set.mem_image, ZSpan.mem_fundamentalDomain, b, Module.Basis.map_repr]
      constructor
      · intro hx; exact ⟨eL.symm x, hx, eL.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        have hsy : eL.symm (L y) = y := eL.symm_apply_apply y
        change ∀ i, ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.repr (eL.symm (L y))) i ∈ Set.Ico 0 1
        rw [hsy]; exact hy]
    rw [MeasureTheory.Measure.addHaar_image_linearMap, hdet_eq, abs_of_pos hsd_pos]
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
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.sqrt K)) := by
    rw [hvol_F, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hG : Real.Gamma ((2 : ℕ) / 2 + 1 : ℝ) = 1 := by norm_num
    rw [hG]; simp only [div_one]
    rw [show (2 : ENNReal) ^ 2 = ENNReal.ofReal 4 by norm_num,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg K),
        ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hsq : Real.sqrt K ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
    have hsp : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    rw [hsq, hsp]
    have h1 : (Real.sqrt B.det * 4) ^ 2 < ((K : ℝ) * Real.pi) ^ 2 := by
      nlinarith [hsq_d, hbound]
    have h2 : 0 ≤ Real.sqrt B.det * 4 := by positivity
    have h3 : 0 ≤ (K : ℝ) * Real.pi := by positivity
    nlinarith [h1, h2, h3]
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
  have hw_ne : w ≠ 0 := by
    intro h0; apply hne0; apply Subtype.ext
    change y = 0
    rw [hw_eq]
    have : (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => (w i : ℝ)) = 0 := by
      ext i; simp [h0]
    rw [this, map_zero]
  have hnorm_lt : ‖y‖ ^ 2 < (K : ℝ) := by
    rw [Metric.mem_ball, dist_zero_right] at hyball
    have := pow_lt_pow_left₀ hyball (norm_nonneg y) (by norm_num : 2 ≠ 0)
    simpa [Real.sq_sqrt (Nat.cast_nonneg K)] using this
  have hnorm_pos : 0 < ‖y‖ ^ 2 := by
    have : y ≠ 0 := fun h => hne0 (Subtype.ext h)
    positivity
  have hq_real : (qf2 B w : ℝ) = ‖y‖ ^ 2 := by
    rw [hw_eq, hL_norm]
    simp [qf2, Fin.sum_univ_two, hsym]; ring
  have hq_pos : 0 < qf2 B w := by exact_mod_cast (hq_real ▸ hnorm_pos)
  have hq_lt : qf2 B w < K := by exact_mod_cast (hq_real ▸ hnorm_lt)
  exact ⟨w, hw_ne, hq_pos, hq_lt⟩

/-! ## Part 3: Good prime construction for N % 24 ∈ {1, 4, 7, 10, 13, 19} -/

private lemma jacobi_neg_three_eq (m : ℕ) (hm_odd : Odd m) (hm3 : m % 3 ≠ 0) :
    J((-3 : ℤ) | m) = if m % 3 = 1 then 1 else -1 := by
  have hm_ne : m ≠ 0 := by rw [Nat.odd_iff] at hm_odd; omega
  have hsplit : J((-3 : ℤ) | m) = J((-1 : ℤ) | m) * J((3 : ℤ) | m) := by
    rw [show (-3 : ℤ) = (-1) * 3 by norm_num, jacobiSym.mul_left]
  rw [hsplit, jacobiSym.at_neg_one hm_odd]
  have h3_odd : Odd (3 : ℕ) := by decide
  have hrec : J((3 : ℤ) | m) = (-1 : ℤ) ^ (3 / 2 * (m / 2)) * J((m : ℤ) | 3) :=
    jacobiSym.quadratic_reciprocity h3_odd hm_odd
  have hsign : (-1 : ℤ) ^ (3 / 2 * (m / 2)) = ZMod.χ₄ (m : ZMod 4) := by
    rw [show (m : ZMod 4) = ((m : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]
    rw [Nat.odd_iff] at hm_odd
    have hpow : (-1 : ℤ) ^ (m / 2) = if m % 4 = 1 then 1 else -1 := by
      have hm4 : m % 4 = 1 ∨ m % 4 = 3 := by omega
      rcases hm4 with h1 | h3
      · have he : Even (m / 2) := ⟨m / 4, by omega⟩
        simp [h1, he.neg_one_pow]
      · have ho : Odd (m / 2) := ⟨m / 4, by omega⟩
        simp [h3, ho.neg_one_pow]
    simpa [show 3 / 2 = 1 by decide] using hpow.trans (by split_ifs <;> omega)
  have hJm3 : J((m : ℤ) | 3) = if m % 3 = 1 then 1 else -1 := by
    rw [jacobiSym.mod_left (m : ℤ) 3]
    change J((m : ℤ) % 3 | 3) = _
    have hm_mod : (m : ℤ) % 3 = 1 ∨ (m : ℤ) % 3 = 2 := by omega
    rcases hm_mod with h1 | h2
    · rw [h1, if_pos (by omega : m % 3 = 1)]
      exact jacobiSym.one_left 3
    · rw [h2, if_neg (by omega : ¬ (m % 3 = 1))]
      have : J((2 : ℤ) | 3) = J((-1 : ℤ) | 3) := by
        rw [jacobiSym.mod_left 2 3, jacobiSym.mod_left (-1) 3]; norm_num
      rw [this, jacobiSym.at_neg_one h3_odd]
      rw [show ((3 : ℕ) : ZMod 4) = ((3 : ℤ) : ZMod 4) by rfl, ZMod.χ₄_int_eq_if_mod_four]
      norm_num
  have hchi_sq : ZMod.χ₄ (m : ZMod 4) * ZMod.χ₄ (m : ZMod 4) = 1 := by
    rw [show (m : ZMod 4) = ((m : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]
    rw [Nat.odd_iff] at hm_odd
    have hm_odd_z : (m : ℤ) % 2 = 1 := by exact_mod_cast hm_odd
    have hne0 : (m : ℤ) % 2 ≠ 0 := by omega
    by_cases h4 : (m : ℤ) % 4 = 1 <;> simp [hne0, h4]
  rw [hrec, hsign, ← mul_assoc, hchi_sq, one_mul, hJm3]

private lemma exists_good_prime (N : ℕ) (hN : N % 24 ∈ ([1, 4, 7, 10, 13, 19] : List ℕ)) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ N ∣ (q + 3) ∧
      q % 8 = (if N % 4 = 2 then 3 else 1) ∧
      ∃ s : ℤ, (q : ℤ) ∣ (N * s ^ 2 + 2) := by
  have hN_cases : N % 24 = 1 ∨ N % 24 = 4 ∨ N % 24 = 7 ∨
      N % 24 = 10 ∨ N % 24 = 13 ∨ N % 24 = 19 := by
    simpa [List.mem_cons] using hN
  have hN_pos : 0 < N := by omega
  have hN3 : N % 3 = 1 := by omega
  let m : ℕ := if N % 4 = 0 then N / 4 else if N % 4 = 2 then N / 2 else N
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]; dsimp [m]; split_ifs <;> omega
  have hm_pos : 0 < m := by dsimp [m]; split_ifs <;> omega
  have hm3 : m % 3 ≠ 0 := by dsimp [m]; split_ifs <;> omega
  have hm_cop8 : Nat.Coprime 8 m := by
    have : Nat.Coprime 2 m := by
      rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      rw [Nat.odd_iff] at hm_odd; omega
    exact this.pow_left 3
  let r8 : ℕ := if N % 4 = 2 then 3 else 1
  have hr8_cop : r8.Coprime 8 := by dsimp [r8]; split_ifs <;> decide
  let rm : ℕ := if m ≤ 3 then m - 3 % m else m - 3
  have hrm_eq : (rm : ℤ) ≡ -3 [ZMOD m] := by
    dsimp [rm]
    split_ifs with hle
    · have hm1 : m = 1 := by rw [Nat.odd_iff] at hm_odd; omega
      rw [hm1]; decide
    · change (↑(m - 3) : ℤ) % (m : ℤ) = (-3) % (m : ℤ)
      rw [Int.ofNat_sub (by omega : 3 ≤ m)]
      have : (m : ℤ) - 3 ≡ -3 [ZMOD m] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
      exact this
  have hrm_cop : rm.Coprime m := by
    have hcop3 : Nat.Coprime 3 m := by
      rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]; omega
    dsimp [rm]; split_ifs with hle
    · have hm1 : m = 1 := by rw [Nat.odd_iff] at hm_odd; omega
      rw [hm1]; exact Nat.coprime_one_right _
    · rw [Nat.Coprime]
      have hsub : m - (m - 3) = 3 := by omega
      have hgcd : (m - 3).gcd m = (m - 3).gcd 3 := by
        have h := (Nat.gcd_sub_self_right (m := m - 3) (n := m) (by omega)).symm
        rwa [hsub] at h
      rw [hgcd]
      have : (m - 3).Coprime 3 := by
        have h1 : 3 + (m - 3) = m := by omega
        rw [← h1] at hcop3
        exact (Nat.coprime_self_add_right.mp hcop3).symm
      exact this.gcd_eq_one
  let a := (Nat.chineseRemainder hm_cop8 r8 rm).1
  have ha8 : a ≡ r8 [MOD 8] := (Nat.chineseRemainder hm_cop8 r8 rm).2.1
  have ham : a ≡ rm [MOD m] := (Nat.chineseRemainder hm_cop8 r8 rm).2.2
  have cop_of_modeq : ∀ {x y n : ℕ}, x ≡ y [MOD n] → y.Coprime n → x.Coprime n := by
    intro x y n hxy hy
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, show x % n = y % n from hxy,
        ← Nat.gcd_rec, Nat.gcd_comm]
    exact hy
  have ha_cop : a.Coprime (8 * m) :=
    (cop_of_modeq ha8 hr8_cop).mul_right (cop_of_modeq ham hrm_cop)
  obtain ⟨q, hq_gt, hq_prime, hq_mod_a⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (by positivity : 8 * m ≠ 0) ha_cop
  have hq8 : q ≡ r8 [MOD 8] :=
    (hq_mod_a.of_dvd (dvd_mul_right 8 m)).trans ha8
  have hqm : q ≡ rm [MOD m] :=
    (hq_mod_a.of_dvd (dvd_mul_left m 8)).trans ham
  have hq_mod8 : q % 8 = r8 := by
    have hr8_lt : r8 < 8 := by dsimp [r8]; split_ifs <;> omega
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hr8_lt] using hq8
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]; dsimp [r8] at hq_mod8; split_ifs at hq_mod8 <;> omega
  have hm_dvd : m ∣ q + 3 := by
    have hqz : (q : ℤ) ≡ (rm : ℤ) [ZMOD m] := Int.natCast_modEq_iff.mpr hqm
    have hq3 : (q : ℤ) ≡ -3 [ZMOD m] := hqz.trans hrm_eq
    have hd : (m : ℤ) ∣ ((q : ℤ) - (-3 : ℤ)) := Int.modEq_iff_dvd.mp hq3.symm
    have : (m : ℤ) ∣ ((q + 3 : ℕ) : ℤ) := by simpa [sub_neg_eq_add] using hd
    exact_mod_cast this
  have hN_dvd : N ∣ q + 3 := by
    by_cases h0 : N % 4 = 0
    · have hNeq : N = 4 * m := by dsimp [m]; rw [if_pos h0]; omega
      rw [hNeq]
      have h4_cop : Nat.Coprime 4 m := by
        have : Nat.Coprime 2 m := by
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          rw [Nat.odd_iff] at hm_odd; omega
        exact this.pow_left 2
      have h4_dvd : 4 ∣ q + 3 := by
        dsimp [r8] at hq_mod8; rw [if_neg (by omega)] at hq_mod8; omega
      exact h4_cop.mul_dvd_of_dvd_of_dvd h4_dvd hm_dvd
    · by_cases h2 : N % 4 = 2
      · have hNeq : N = 2 * m := by dsimp [m]; rw [if_neg h0, if_pos h2]; omega
        rw [hNeq]
        have h2_cop : Nat.Coprime 2 m := by
          rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          rw [Nat.odd_iff] at hm_odd; omega
        have h2_dvd : 2 ∣ q + 3 := by
          dsimp [r8] at hq_mod8; rw [if_pos h2] at hq_mod8; omega
        exact h2_cop.mul_dvd_of_dvd_of_dvd h2_dvd hm_dvd
      · have hNeq : N = m := by dsimp [m]; rw [if_neg h0, if_neg h2]
        rw [hNeq]; exact hm_dvd
  have hJ_q_m : J((q : ℤ) | m) = J((-3 : ℤ) | m) := by
    have hd : (m : ℤ) ∣ ((q : ℤ) - (-3 : ℤ)) := by
      have : (m : ℤ) ∣ ((q + 3 : ℕ) : ℤ) := by exact_mod_cast hm_dvd
      simpa [sub_neg_eq_add] using this
    rw [jacobiSym.mod_left (q : ℤ) m, jacobiSym.mod_left (-3 : ℤ) m]
    congr 1
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
  have hJ_neg2N : J(-(2 * (N : ℤ)) | q) = 1 := by
    have hq_ne2 : q ≠ 2 := by rw [Nat.odd_iff] at hq_odd; omega
    have hgcd2q : Int.gcd 2 q = 1 := by
      have : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr (by rw [Nat.odd_iff] at hq_odd; omega)
      exact this
    by_cases h0 : N % 4 = 0
    · have hNeq : N = 4 * m := by dsimp [m]; rw [if_pos h0]; omega
      have hq1 : q % 8 = 1 := by
        rw [hq_mod8]; dsimp [r8]; rw [if_neg (by omega : ¬ (N % 4 = 2))]
      have hm1 : m % 3 = 1 := by omega
      rw [hNeq]; push_cast
      rw [show -(2 * (4 * (m : ℤ))) = (-1) * 2 * 2 ^ 2 * (m : ℤ) by ring,
          jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
          jacobiSym.sq_one' hgcd2q, mul_one]
      have hneg1 : J((-1 : ℤ) | q) = 1 := by
        rw [jacobiSym.at_neg_one hq_odd,
            show (q : ZMod 4) = ((q : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]; omega
      have htwo : J((2 : ℤ) | q) = 1 := by
        rw [jacobiSym.at_two hq_odd,
            show (q : ZMod 8) = ((q : ℤ) : ZMod 8) by push_cast; rfl, ZMod.χ₈_int_eq_if_mod_eight]; omega
      have hrec : J((m : ℤ) | q) = J((q : ℤ) | m) :=
        (jacobiSym.quadratic_reciprocity_one_mod_four (by omega : q % 4 = 1) hm_odd).symm
      rw [hneg1, htwo, hrec, hJ_q_m, jacobi_neg_three_eq m hm_odd hm3, if_pos hm1]; norm_num
    · by_cases h2 : N % 4 = 2
      · have hNeq : N = 2 * m := by dsimp [m]; rw [if_neg h0, if_pos h2]; omega
        have hq3 : q % 8 = 3 := by
          rw [hq_mod8]; dsimp [r8]; rw [if_pos h2]
        have hm1_4 : m % 4 = 1 := by omega
        have hm2_3 : m % 3 = 2 := by omega
        rw [hNeq]; push_cast
        rw [show -(2 * (2 * (m : ℤ))) = (-1) * 2 ^ 2 * (m : ℤ) by ring,
            jacobiSym.mul_left, jacobiSym.mul_left,
            jacobiSym.sq_one' hgcd2q, mul_one]
        have hneg1 : J((-1 : ℤ) | q) = -1 := by
          rw [jacobiSym.at_neg_one hq_odd,
              show (q : ZMod 4) = ((q : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]; omega
        have hrec : J((m : ℤ) | q) = J((q : ℤ) | m) :=
          jacobiSym.quadratic_reciprocity_one_mod_four hm1_4 hq_odd
        rw [hneg1, hrec, hJ_q_m, jacobi_neg_three_eq m hm_odd hm3, if_neg (by omega)]; norm_num
      · have hNeq : N = m := by dsimp [m]; rw [if_neg h0, if_neg h2]
        have hq1 : q % 8 = 1 := by
          rw [hq_mod8]; dsimp [r8]; rw [if_neg h2]
        have hm1 : m % 3 = 1 := by omega
        rw [hNeq]
        rw [show -(2 * (m : ℤ)) = (-1) * 2 * (m : ℤ) by ring,
            jacobiSym.mul_left, jacobiSym.mul_left]
        have hneg1 : J((-1 : ℤ) | q) = 1 := by
          rw [jacobiSym.at_neg_one hq_odd,
              show (q : ZMod 4) = ((q : ℤ) : ZMod 4) by push_cast; rfl, ZMod.χ₄_int_eq_if_mod_four]; omega
        have htwo : J((2 : ℤ) | q) = 1 := by
          rw [jacobiSym.at_two hq_odd,
              show (q : ZMod 8) = ((q : ℤ) : ZMod 8) by push_cast; rfl, ZMod.χ₈_int_eq_if_mod_eight]; omega
        have hrec : J((m : ℤ) | q) = J((q : ℤ) | m) :=
          (jacobiSym.quadratic_reciprocity_one_mod_four (by omega : q % 4 = 1) hm_odd).symm
        rw [hneg1, htwo, hrec, hJ_q_m, jacobi_neg_three_eq m hm_odd hm3, if_pos hm1]; norm_num
  have : Fact q.Prime := ⟨hq_prime⟩
  have hleg : legendreSym q (-(2 * (N : ℤ))) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ_neg2N
  have hN_zmod_ne : (N : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ N := (ZMod.natCast_eq_zero_iff N q).mp h0
    have := Nat.le_of_dvd hN_pos hd
    omega
  have hsq : IsSquare ((-(2 * (N : ℤ)) : ℤ) : ZMod q) :=
    (legendreSym.eq_one_iff q (by
      have h2_ne : (2 : ZMod q) ≠ 0 := by
        intro h0; have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
        have := Nat.le_of_dvd (by decide) this; rw [Nat.odd_iff] at hq_odd; omega
      intro h0
      push_cast at h0
      exact (mul_ne_zero h2_ne hN_zmod_ne) (neg_eq_zero.mp h0))).mp hleg
  obtain ⟨u, hu⟩ := hsq
  let sm : ZMod q := u * (N : ZMod q)⁻¹
  refine ⟨q, hq_prime, hq_gt, hN_dvd, hq_mod8, (sm.val : ℤ), ?_⟩
  have hsm_eq : (N : ZMod q) * sm ^ 2 + 2 = 0 := by
    dsimp [sm]
    rw [mul_pow, show u ^ 2 = u * u by ring, ← hu]
    push_cast
    field_simp [hN_zmod_ne]
    ring
  have hcast : ((N * (sm.val : ℤ) ^ 2 + 2 : ℤ) : ZMod q) = 0 := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using hsm_eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast

/-! ## Part 4: Finite mod-8 obstructions -/

private lemma has_odd_and_prim4_mod8 (N e s g : ℤ)
    (hN : N % 8 = 1 ∨ N % 8 = 2 ∨ N % 8 = 3 ∨ N % 8 = 4 ∨ N % 8 = 5 ∨ N % 8 = 7)
    (he : (N * e) % 8 = ((if N % 4 = 2 then 3 else 1) + 3) % 8)
    (hg : ((if N % 4 = 2 then 3 else 1) * g) % 8 = (N * s ^ 2 + 2) % 8) :
    (∃ x y z : ℤ, (3 * N * x ^ 2 + 6 * x * y + e * y ^ 2 + 2 * s * y * z + g * z ^ 2) % 2 = 1) ∧
    (∃ x y z : ℤ, (x % 2 ≠ 0 ∨ y % 2 ≠ 0 ∨ z % 2 ≠ 0) ∧
      (3 * N * x ^ 2 + 6 * x * y + e * y ^ 2 + 2 * s * y * z + g * z ^ 2) % 8 = 4) := by
  have hcheck : ∀ n e0 s0 g0 : Fin 8,
      (n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 5 ∨ n.val = 7) →
      (n.val * e0.val) % 8 = ((if n.val % 4 = 2 then 3 else 1) + 3) % 8 →
      ((if n.val % 4 = 2 then 3 else 1) * g0.val) % 8 = (n.val * s0.val * s0.val + 2) % 8 →
      (∃ x y z : Fin 2,
        (3 * n.val * x.val * x.val + 6 * x.val * y.val + e0.val * y.val * y.val +
          2 * s0.val * y.val * z.val + g0.val * z.val * z.val) % 2 = 1) ∧
      (∃ x y z : Fin 4, (x.val % 2 ≠ 0 ∨ y.val % 2 ≠ 0 ∨ z.val % 2 ≠ 0) ∧
        (3 * n.val * x.val * x.val + 6 * x.val * y.val + e0.val * y.val * y.val +
          2 * s0.val * y.val * z.val + g0.val * z.val * z.val) % 8 = 4) := by
    decide +kernel
  have hN_cast : ((N % 8).toNat : ℤ) = N % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have he_cast : ((e % 8).toNat : ℤ) = e % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hs_cast : ((s % 8).toNat : ℤ) = s % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hg_cast : ((g % 8).toNat : ℤ) = g % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hN8 : (N % 8).toNat < 8 := by have := Int.emod_lt_of_pos N (by norm_num : (0:ℤ) < 8); omega
  have he8 : (e % 8).toNat < 8 := by have := Int.emod_lt_of_pos e (by norm_num : (0:ℤ) < 8); omega
  have hs8 : (s % 8).toNat < 8 := by have := Int.emod_lt_of_pos s (by norm_num : (0:ℤ) < 8); omega
  have hg8 : (g % 8).toNat < 8 := by have := Int.emod_lt_of_pos g (by norm_num : (0:ℤ) < 8); omega
  have hN4 : (N % 4 = 2) ↔ ((N % 8).toNat % 4 = 2) := by
    have h4 : N % 4 = (N % 8) % 4 := (Int.emod_emod_of_dvd N (by norm_num : (4 : ℤ) ∣ 8)).symm
    rw [h4]
    rcases hN with h | h | h | h | h | h <;> rw [h] <;> decide
  have hres := hcheck ⟨(N % 8).toNat, hN8⟩ ⟨(e % 8).toNat, he8⟩ ⟨(s % 8).toNat, hs8⟩ ⟨(g % 8).toNat, hg8⟩
    (by simp only [Fin.val_mk]; rcases hN with h | h | h | h | h | h <;> rw [h] <;> decide)
    (by
      have hz : (((N % 8).toNat * (e % 8).toNat) % 8 : ℤ) =
          (((if (N % 8).toNat % 4 = 2 then 3 else 1) + 3) % 8 : ℤ) := by
        rw [hN_cast, he_cast, ← Int.mul_emod, he]
        by_cases h : N % 4 = 2
        · rw [if_pos h, if_pos (hN4.mp h)]
        · rw [if_neg h, if_neg (mt hN4.mpr h)]
      exact_mod_cast hz)
    (by
      have hz : (((if (N % 8).toNat % 4 = 2 then 3 else 1) * (g % 8).toNat) % 8 : ℤ) =
          (((N % 8).toNat * (s % 8).toNat * (s % 8).toNat + 2) % 8 : ℤ) := by
        rw [hN_cast, hs_cast, hg_cast]
        have hrhs : (N % 8 * (s % 8) * (s % 8) + 2) % 8 = (N * s ^ 2 + 2) % 8 := by
          have hsq : (N * s ^ 2) % 8 = (N % 8 * (s % 8) * (s % 8)) % 8 := by
            rw [sq, ← mul_assoc]
            have h1 : (N * s) % 8 = (N % 8 * (s % 8)) % 8 := Int.mul_emod N s 8
            calc (N * s * s) % 8 = ((N * s) % 8 * (s % 8)) % 8 := Int.mul_emod (N * s) s 8
              _ = ((N % 8 * (s % 8)) % 8 * (s % 8)) % 8 := by rw [h1]
              _ = (N % 8 * (s % 8) * (s % 8)) % 8 := by
                  rw [Int.mul_emod (N % 8 * (s % 8)) (s % 8) 8, Int.emod_emod_of_dvd _ (dvd_refl 8)]
          calc (N % 8 * (s % 8) * (s % 8) + 2) % 8
              = ((N % 8 * (s % 8) * (s % 8)) % 8 + 2 % 8) % 8 := Int.add_emod _ 2 8
            _ = ((N * s ^ 2) % 8 + 2 % 8) % 8 := by rw [hsq]
            _ = (N * s ^ 2 + 2) % 8 := (Int.add_emod _ 2 8).symm
        by_cases h : N % 4 = 2
        · rw [if_pos (hN4.mp h), hrhs, ← hg, if_pos h, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl 8), ← Int.mul_emod]
        · rw [if_neg (mt hN4.mpr h), hrhs, ← hg, if_neg h, Int.mul_emod, Int.emod_emod_of_dvd _ (dvd_refl 8), ← Int.mul_emod]
      exact_mod_cast hz)
  constructor
  · obtain ⟨x, y, z, h⟩ := hres.1
    refine ⟨x.val, y.val, z.val, ?_⟩
    have hz : ((3 * (N % 8).toNat * x.val * x.val + 6 * x.val * y.val + (e % 8).toNat * y.val * y.val +
        2 * (s % 8).toNat * y.val * z.val + (g % 8).toNat * z.val * z.val) % 2 : ℤ) = 1 := by
      exact_mod_cast h
    have hmod : (3 * N * (x.val : ℤ) ^ 2 + 6 * x.val * y.val + e * y.val ^ 2 +
        2 * s * y.val * z.val + g * z.val ^ 2) % 2 =
      ((3 * (N % 8) * x.val * x.val + 6 * x.val * y.val + (e % 8) * y.val * y.val +
        2 * (s % 8) * y.val * z.val + (g % 8) * z.val * z.val) % 2) := by
      have hdiff : (3 * N * (x.val : ℤ) ^ 2 + 6 * x.val * y.val + e * y.val ^ 2 +
              2 * s * y.val * z.val + g * z.val ^ 2) -
             (3 * (N % 8) * x.val * x.val + 6 * x.val * y.val + (e % 8) * y.val * y.val +
              2 * (s % 8) * y.val * z.val + (g % 8) * z.val * z.val) =
             2 * (4 * (N / 8) * 3 * x.val ^ 2 + 4 * (e / 8) * y.val ^ 2 +
                  8 * (s / 8) * y.val * z.val + 4 * (g / 8) * z.val ^ 2) := by
        set nr := N % 8; set nq := N / 8
        set er := e % 8; set eq_ := e / 8
        set sr := s % 8; set sq_ := s / 8
        set gr := g % 8; set gq := g / 8
        have hNd : N = nr + 8 * nq := (Int.emod_add_mul_ediv N 8).symm
        have hed : e = er + 8 * eq_ := (Int.emod_add_mul_ediv e 8).symm
        have hsd : s = sr + 8 * sq_ := (Int.emod_add_mul_ediv s 8).symm
        have hgd : g = gr + 8 * gq := (Int.emod_add_mul_ediv g 8).symm
        rw [hNd, hed, hsd, hgd]; ring
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)
    rw [hmod, ← hN_cast, ← he_cast, ← hs_cast, ← hg_cast]
    exact hz
  · obtain ⟨x, y, z, hp, h⟩ := hres.2
    refine ⟨x.val, y.val, z.val, by omega, ?_⟩
    have hmod : (3 * N * (x.val : ℤ) ^ 2 + 6 * x.val * y.val + e * y.val ^ 2 +
        2 * s * y.val * z.val + g * z.val ^ 2) % 8 =
      ((3 * (N % 8) * x.val * x.val + 6 * x.val * y.val + (e % 8) * y.val * y.val +
        2 * (s % 8) * y.val * z.val + (g % 8) * z.val * z.val) % 8) := by
      have hdiff : (3 * N * (x.val : ℤ) ^ 2 + 6 * x.val * y.val + e * y.val ^ 2 +
              2 * s * y.val * z.val + g * z.val ^ 2) -
             (3 * (N % 8) * x.val * x.val + 6 * x.val * y.val + (e % 8) * y.val * y.val +
              2 * (s % 8) * y.val * z.val + (g % 8) * z.val * z.val) =
             8 * ((N / 8) * 3 * x.val ^ 2 + (e / 8) * y.val ^ 2 +
                  2 * (s / 8) * y.val * z.val + (g / 8) * z.val ^ 2) := by
        set nr := N % 8; set nq := N / 8
        set er := e % 8; set eq_ := e / 8
        set sr := s % 8; set sq_ := s / 8
        set gr := g % 8; set gq := g / 8
        have hNd : N = nr + 8 * nq := (Int.emod_add_mul_ediv N 8).symm
        have hed : e = er + 8 * eq_ := (Int.emod_add_mul_ediv e 8).symm
        have hsd : s = sr + 8 * sq_ := (Int.emod_add_mul_ediv s 8).symm
        have hgd : g = gr + 8 * gq := (Int.emod_add_mul_ediv g 8).symm
        rw [hNd, hed, hsd, hgd]; ring
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd ⟨_, hdiff⟩)
    rw [hmod, ← hN_cast, ← he_cast, ← hs_cast, ← hg_cast]
    exact_mod_cast h

private lemma diag116_no_prim4 (u : Fin 3 → ℤ)
    (hp : u 0 % 2 ≠ 0 ∨ u 1 % 2 ≠ 0 ∨ u 2 % 2 ≠ 0) :
    (u 0 ^ 2 + u 1 ^ 2 + 6 * u 2 ^ 2) % 8 ≠ 4 := by
  have hcheck : ∀ r0 r1 r2 : Fin 8,
      (r0.val % 2 ≠ 0 ∨ r1.val % 2 ≠ 0 ∨ r2.val % 2 ≠ 0) →
      (r0.val * r0.val + r1.val * r1.val + 6 * r2.val * r2.val) % 8 ≠ 4 := by
    decide +kernel
  have c0 : ((u 0 % 8).toNat : ℤ) = u 0 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have c1 : ((u 1 % 8).toNat : ℤ) = u 1 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have c2 : ((u 2 % 8).toNat : ℤ) = u 2 % 8 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have h0 : (u 0 % 8).toNat < 8 := by have := Int.emod_lt_of_pos (u 0) (by norm_num : (0:ℤ) < 8); omega
  have h1 : (u 1 % 8).toNat < 8 := by have := Int.emod_lt_of_pos (u 1) (by norm_num : (0:ℤ) < 8); omega
  have h2 : (u 2 % 8).toNat < 8 := by have := Int.emod_lt_of_pos (u 2) (by norm_num : (0:ℤ) < 8); omega
  have hmod : (u 0 ^ 2 + u 1 ^ 2 + 6 * u 2 ^ 2) % 8 =
      ((u 0 % 8) * (u 0 % 8) + (u 1 % 8) * (u 1 % 8) + 6 * (u 2 % 8) * (u 2 % 8)) % 8 := by
    have hsq : ∀ t : ℤ, t ^ 2 % 8 = ((t % 8) * (t % 8)) % 8 := fun t => by rw [sq, Int.mul_emod]
    simp [Int.add_emod, Int.mul_emod, hsq, mul_assoc]
  rw [hmod, ← c0, ← c1, ← c2]
  have hp' : (u 0 % 8).toNat % 2 ≠ 0 ∨ (u 1 % 8).toNat % 2 ≠ 0 ∨ (u 2 % 8).toNat % 2 ≠ 0 := by omega
  have hres := hcheck ⟨(u 0 % 8).toNat, h0⟩ ⟨(u 1 % 8).toNat, h1⟩ ⟨(u 2 % 8).toNat, h2⟩ hp'
  exact_mod_cast hres

/-! ## Part 5: Reduction of det-6 positive-definite ternary forms to diag(1, 2, 3) -/

private def diag123 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 2, 0; 0, 0, 3]
private def diag116 : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, 6]

private lemma sl2_reduce_det6 (C : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : C 0 1 = C 1 0) (hpos : 0 < C 0 0) (hdet : C.det = 6) :
    (∃ Q : Matrix (Fin 2) (Fin 2) ℤ, Q.det = 1 ∧ Qᵀ * C * Q = !![1, 0; 0, 6]) ∨
    (∃ Q : Matrix (Fin 2) (Fin 2) ℤ, Q.det = 1 ∧ Qᵀ * C * Q = !![2, 0; 0, 3]) := by
  have hdet_pos : 0 < C.det := by omega
  have hbound : 16 * (C.det : ℝ) < (4 : ℝ) ^ 2 * Real.pi ^ 2 := by
    rw [hdet]; norm_num; nlinarith [Real.pi_gt_three]
  obtain ⟨w, _, hw_pos, hw_lt⟩ := minkowski_vec_2 C hsym hpos hdet_pos 4 hbound
  have hw_cases : qf2 C w = 1 ∨ qf2 C w = 2 ∨ qf2 C w = 3 := by omega
  have hcop : Int.gcd (w 0) (w 1) = 1 := is_prim2_of_sq_free_val hw_cases
  obtain ⟨c, d, hcd⟩ := extend_to_sl2 (w 0) (w 1) hcop
  let Q1 : Matrix (Fin 2) (Fin 2) ℤ := !![w 0, c; w 1, d]
  have hQ1det : Q1.det = 1 := by rw [Matrix.det_fin_two]; simp [Q1]; linarith [hcd]
  let C1 := Q1ᵀ * C * Q1
  have hC1sym : C1 0 1 = C1 1 0 := by
    simp [C1, Matrix.mul_apply, Fin.sum_univ_two, Q1, hsym]; ring
  have hC100 : C1 0 0 = qf2 C w := by
    simp [C1, qf2, Matrix.mul_apply, Fin.sum_univ_two, Q1]; ring
  have hC1det : C1.det = 6 := by
    simp [C1, Matrix.det_mul, Matrix.det_transpose, hQ1det, hdet]
  rcases hw_cases with h1 | h2 | h3
  · left
    rw [h1] at hC100
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, -C1 0 1; 0, 1]
    have hTdet : T.det = 1 := by rw [Matrix.det_fin_two]; simp [T]
    refine ⟨Q1 * T, by rw [Matrix.det_mul, hQ1det, hTdet, mul_one], ?_⟩
    rw [show (Q1 * T)ᵀ * C * (Q1 * T) = Tᵀ * C1 * T by
      simp [C1, Matrix.transpose_mul, Matrix.mul_assoc]]
    rw [Matrix.det_fin_two, hC100, ← hC1sym] at hC1det
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Fin.sum_univ_two, hC100, ← hC1sym] <;> linarith
  · right
    rw [h2] at hC100
    let k : ℤ := -(C1 0 1 / 2)
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]
    have hTdet : T.det = 1 := by rw [Matrix.det_fin_two]; simp [T]
    let C2 := Tᵀ * C1 * T
    have hC200 : C2 0 0 = 2 := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC100]
    have hC2sym : C2 0 1 = C2 1 0 := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC1sym]; ring
    have hC201 : C2 0 1 = C1 0 1 + 2 * k := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC100]; ring
    have hC2det : C2.det = 6 := by
      simp [C2, Matrix.det_mul, Matrix.det_transpose, hTdet, hC1det]
    rw [Matrix.det_fin_two, hC200, ← hC2sym] at hC2det
    have hb_range : 0 ≤ C2 0 1 ∧ C2 0 1 ≤ 1 := by rw [hC201]; dsimp [k]; omega
    have hb0 : C2 0 1 = 0 := by
      have : C2 0 1 ^ 2 = 2 * C2 1 1 - 6 := by linarith
      have : C2 0 1 = 0 ∨ C2 0 1 = 1 := by omega
      rcases this with h | h
      · exact h
      · rw [h] at this; omega
    have hc3 : C2 1 1 = 3 := by rw [hb0] at hC2det; linarith
    refine ⟨Q1 * T, by rw [Matrix.det_mul, hQ1det, hTdet, mul_one], ?_⟩
    rw [show (Q1 * T)ᵀ * C * (Q1 * T) = C2 by
      simp [C2, C1, Matrix.transpose_mul, Matrix.mul_assoc]]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hC200, hb0, ← hC2sym, hc3]
  · right
    rw [h3] at hC100
    let k : ℤ := -((C1 0 1 + 1) / 3)
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]
    have hTdet : T.det = 1 := by rw [Matrix.det_fin_two]; simp [T]
    let C2 := Tᵀ * C1 * T
    have hC200 : C2 0 0 = 3 := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC100]
    have hC2sym : C2 0 1 = C2 1 0 := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC1sym]; ring
    have hC201 : C2 0 1 = C1 0 1 + 3 * k := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC100]; ring
    have hC2det : C2.det = 6 := by
      simp [C2, Matrix.det_mul, Matrix.det_transpose, hTdet, hC1det]
    rw [Matrix.det_fin_two, hC200, ← hC2sym] at hC2det
    have hb_range : -1 ≤ C2 0 1 ∧ C2 0 1 ≤ 1 := by rw [hC201]; dsimp [k]; omega
    have hb0 : C2 0 1 = 0 := by
      have hsq : C2 0 1 ^ 2 = 3 * C2 1 1 - 6 := by linarith
      have : C2 0 1 = -1 ∨ C2 0 1 = 0 ∨ C2 0 1 = 1 := by omega
      rcases this with h | h | h
      · rw [h] at hsq; omega
      · exact h
      · rw [h] at hsq; omega
    have hc2 : C2 1 1 = 2 := by rw [hb0] at hC2det; linarith
    let S : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
    have hSdet : S.det = 1 := by rw [Matrix.det_fin_two]; simp [S]
    refine ⟨Q1 * T * S, by rw [Matrix.det_mul, Matrix.det_mul, hQ1det, hTdet, hSdet]; norm_num, ?_⟩
    rw [show (Q1 * T * S)ᵀ * C * (Q1 * T * S) = Sᵀ * C2 * S by
      simp [C2, C1, Matrix.transpose_mul, Matrix.mul_assoc]]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, Matrix.mul_apply, Fin.sum_univ_two, hC200, hb0, ← hC2sym, hc2]

private lemma sl2_reduce_det12_min3 (C : Matrix (Fin 2) (Fin 2) ℤ)
    (hsym : C 0 1 = C 1 0) (hpos : 0 < C 0 0) (hdet : C.det = 12)
    (hmin : ∀ w : Fin 2 → ℤ, w ≠ 0 → 3 ≤ qf2 C w) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℤ, Q.det = 1 ∧
      (Qᵀ * C * Q = !![3, 0; 0, 4] ∨
       Qᵀ * C * Q = !![4, 0; 0, 3] ∨
       Qᵀ * C * Q = !![4, 2; 2, 4]) := by
  have hdet_pos : 0 < C.det := by omega
  have hbound : 16 * (C.det : ℝ) < (5 : ℝ) ^ 2 * Real.pi ^ 2 := by
    rw [hdet]; norm_num; nlinarith [Real.pi_gt_three]
  obtain ⟨w, hw_ne, _, hw_lt⟩ := minkowski_vec_2 C hsym hpos hdet_pos 5 hbound
  have hw_ge : 3 ≤ qf2 C w := hmin w hw_ne
  have hw_cases : qf2 C w = 3 ∨ qf2 C w = 4 := by omega
  have hcop : Int.gcd (w 0) (w 1) = 1 := by
    rcases hw_cases with h3 | h4
    · exact is_prim2_of_sq_free_val (Or.inr (Or.inr h3))
    · exact is_prim2_of_val_eq_4 (fun u hu => by have := hmin u hu; omega) h4
  obtain ⟨c, d, hcd⟩ := extend_to_sl2 (w 0) (w 1) hcop
  let Q1 : Matrix (Fin 2) (Fin 2) ℤ := !![w 0, c; w 1, d]
  have hQ1det : Q1.det = 1 := by rw [Matrix.det_fin_two]; simp [Q1]; linarith [hcd]
  let C1 := Q1ᵀ * C * Q1
  have hC1sym : C1 0 1 = C1 1 0 := by
    simp [C1, Matrix.mul_apply, Fin.sum_univ_two, Q1, hsym]; ring
  have hC100 : C1 0 0 = qf2 C w := by
    simp [C1, qf2, Matrix.mul_apply, Fin.sum_univ_two, Q1]; ring
  have hC1det : C1.det = 12 := by
    simp [C1, Matrix.det_mul, Matrix.det_transpose, hQ1det, hdet]
  rcases hw_cases with h3 | h4
  · rw [h3] at hC100
    let k : ℤ := -((C1 0 1 + 1) / 3)
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]
    have hTdet : T.det = 1 := by rw [Matrix.det_fin_two]; simp [T]
    let C2 := Tᵀ * C1 * T
    have hC200 : C2 0 0 = 3 := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC100]
    have hC2sym : C2 0 1 = C2 1 0 := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC1sym]; ring
    have hC201 : C2 0 1 = C1 0 1 + 3 * k := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC100]; ring
    have hC2det : C2.det = 12 := by
      simp [C2, Matrix.det_mul, Matrix.det_transpose, hTdet, hC1det]
    rw [Matrix.det_fin_two, hC200, ← hC2sym] at hC2det
    have hb_range : -1 ≤ C2 0 1 ∧ C2 0 1 ≤ 1 := by rw [hC201]; dsimp [k]; omega
    have hb0 : C2 0 1 = 0 := by
      have hsq : C2 0 1 ^ 2 = 3 * C2 1 1 - 12 := by linarith
      have : C2 0 1 = -1 ∨ C2 0 1 = 0 ∨ C2 0 1 = 1 := by omega
      rcases this with h | h | h
      · rw [h] at hsq; omega
      · exact h
      · rw [h] at hsq; omega
    have hc4 : C2 1 1 = 4 := by rw [hb0] at hC2det; linarith
    refine ⟨Q1 * T, by rw [Matrix.det_mul, hQ1det, hTdet, mul_one], Or.inl ?_⟩
    rw [show (Q1 * T)ᵀ * C * (Q1 * T) = C2 by
      simp [C2, C1, Matrix.transpose_mul, Matrix.mul_assoc]]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hC200, hb0, ← hC2sym, hc4]
  · rw [h4] at hC100
    let k : ℤ := -((C1 0 1 + 1) / 4)
    let T : Matrix (Fin 2) (Fin 2) ℤ := !![1, k; 0, 1]
    have hTdet : T.det = 1 := by rw [Matrix.det_fin_two]; simp [T]
    let C2 := Tᵀ * C1 * T
    have hC200 : C2 0 0 = 4 := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC100]
    have hC2sym : C2 0 1 = C2 1 0 := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC1sym]; ring
    have hC201 : C2 0 1 = C1 0 1 + 4 * k := by
      simp [C2, T, Matrix.mul_apply, Fin.sum_univ_two, hC100]; ring
    have hC2det : C2.det = 12 := by
      simp [C2, Matrix.det_mul, Matrix.det_transpose, hTdet, hC1det]
    rw [Matrix.det_fin_two, hC200, ← hC2sym] at hC2det
    have hb_range : -1 ≤ C2 0 1 ∧ C2 0 1 ≤ 2 := by rw [hC201]; dsimp [k]; omega
    have hsq : C2 0 1 ^ 2 = 4 * C2 1 1 - 12 := by linarith
    have hb_cases : C2 0 1 = 0 ∨ C2 0 1 = 2 := by
      have : C2 0 1 = -1 ∨ C2 0 1 = 0 ∨ C2 0 1 = 1 ∨ C2 0 1 = 2 := by omega
      rcases this with h | h | h | h
      · rw [h] at hsq; omega
      · exact Or.inl h
      · rw [h] at hsq; omega
      · exact Or.inr h
    refine ⟨Q1 * T, by rw [Matrix.det_mul, hQ1det, hTdet, mul_one], ?_⟩
    rw [show (Q1 * T)ᵀ * C * (Q1 * T) = C2 by
      simp [C2, C1, Matrix.transpose_mul, Matrix.mul_assoc]]
    rcases hb_cases with hb0 | hb2
    · have hc3 : C2 1 1 = 3 := by rw [hb0] at hC2det; linarith
      right; left
      ext i j; fin_cases i <;> fin_cases j <;> simp [hC200, hb0, ← hC2sym, hc3]
    · have hc4 : C2 1 1 = 4 := by rw [hb2] at hC2det; linarith
      right; right
      ext i j; fin_cases i <;> fin_cases j <;> simp [hC200, hb2, ← hC2sym, hc4]

/-! ## Part 6: Main theorem -/

set_option maxHeartbeats 1200000 in
private lemma main_proof (N : ℕ) (hN : N % 24 ∈ ([1, 4, 7, 10, 13, 19] : List ℕ)) :
    ∃ u w t : ℕ, N = u ^ 2 + 3 * w ^ 2 + 6 * t ^ 2 ∧ Nat.gcd u (Nat.gcd w t) = 1 := by
  have hN_cases : N % 24 = 1 ∨ N % 24 = 4 ∨ N % 24 = 7 ∨
      N % 24 = 10 ∨ N % 24 = 13 ∨ N % 24 = 19 := by
    simpa [List.mem_cons] using hN
  have hN_pos : 0 < N := by omega
  obtain ⟨q, hq_prime, _, hN_dvd, hq_mod8, s, hs_dvd⟩ := exists_good_prime N hN
  have hq_pos : 0 < q := hq_prime.pos
  obtain ⟨e_nat, he_nat⟩ := hN_dvd
  obtain ⟨g, hg⟩ := hs_dvd
  let e : ℤ := e_nat
  have hNe : (N : ℤ) * e = (q : ℤ) + 3 := by
    have : (q : ℤ) + 3 = (N : ℤ) * (e_nat : ℤ) := by exact_mod_cast he_nat
    exact this.symm
  have hqg : (q : ℤ) * g = (N : ℤ) * s ^ 2 + 2 := hg.symm
  let B : Matrix (Fin 3) (Fin 3) ℤ := !![3 * (N : ℤ), 3, 0; 3, e, s; 0, s, g]
  have hBsym : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hBdet : B.det = 6 := by
    rw [Matrix.det_fin_three]
    simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination 3 * g * hNe + 3 * hqg
  -- Local mod-8 properties of B
  have hlocal := has_odd_and_prim4_mod8 (N : ℤ) e s g (by omega)
    (by
      rw [hNe]
      have h1 : (q : ℤ) % 8 = if (N : ℤ) % 4 = 2 then 3 else 1 := by
        have hiff : (N : ℤ) % 4 = 2 ↔ N % 4 = 2 := by omega
        by_cases h : N % 4 = 2
        · rw [if_pos h] at hq_mod8; rw [if_pos (hiff.mpr h)]; exact_mod_cast hq_mod8
        · rw [if_neg h] at hq_mod8; rw [if_neg (mt hiff.mp h)]; exact_mod_cast hq_mod8
      have h2 : ((q : ℤ) + 3) % 8 = ((q : ℤ) % 8 + 3) % 8 := by
        calc ((q : ℤ) + 3) % 8 = ((q : ℤ) % 8 + 3 % 8) % 8 := Int.add_emod _ 3 8
          _ = ((q : ℤ) % 8 + 3) % 8 := by norm_num
      rw [h2, h1])
    (by
      rw [← hqg]
      have h1 : (q : ℤ) % 8 = if (N : ℤ) % 4 = 2 then 3 else 1 := by
        have hiff : (N : ℤ) % 4 = 2 ↔ N % 4 = 2 := by omega
        by_cases h : N % 4 = 2
        · rw [if_pos h] at hq_mod8; rw [if_pos (hiff.mpr h)]; exact_mod_cast hq_mod8
        · rw [if_neg h] at hq_mod8; rw [if_neg (mt hiff.mp h)]; exact_mod_cast hq_mod8
      calc ((if (N : ℤ) % 4 = 2 then 3 else 1) * g) % 8
          = ((if (N : ℤ) % 4 = 2 then 3 else 1) % 8 * (g % 8)) % 8 := Int.mul_emod _ g 8
        _ = ((q : ℤ) % 8 * (g % 8)) % 8 := by
            by_cases h : (N : ℤ) % 4 = 2 <;> simp [h] at h1 ⊢ <;> rw [h1] <;> norm_num
        _ = ((q : ℤ) * g) % 8 := (Int.mul_emod (q : ℤ) g 8).symm)
  have hhas_odd : ∃ v : Fin 3 → ℤ, qf3 B v % 2 = 1 := by
    obtain ⟨x, y, z, h⟩ := hlocal.1
    refine ⟨![x, y, z], ?_⟩
    have : qf3 B ![x, y, z] =
        3 * (N : ℤ) * x ^ 2 + 6 * x * y + e * y ^ 2 + 2 * s * y * z + g * z ^ 2 := by
      simp [qf3, B, Fin.sum_univ_three]; ring
    rw [this]; exact h
  have hhas_prim4 : ∃ v : Fin 3 → ℤ,
      (v 0 % 2 ≠ 0 ∨ v 1 % 2 ≠ 0 ∨ v 2 % 2 ≠ 0) ∧ qf3 B v % 8 = 4 := by
    obtain ⟨x, y, z, hp, h⟩ := hlocal.2
    refine ⟨![x, y, z], by simpa using hp, ?_⟩
    have : qf3 B ![x, y, z] =
        3 * (N : ℤ) * x ^ 2 + 6 * x * y + e * y ^ 2 + 2 * s * y * z + g * z ^ 2 := by
      simp [qf3, B, Fin.sum_univ_three]; ring
    rw [this]; exact h
  -- Cholesky factorization L : ℝ³ → ℝ³ with ‖L x‖² = qf3 B x and det(L) = √6
  have hNr_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  have hqr_pos : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hs3N : (0 : ℝ) < Real.sqrt (3 * N) := Real.sqrt_pos.mpr (by positivity)
  have hsqN : (0 : ℝ) < Real.sqrt (q / N) := Real.sqrt_pos.mpr (div_pos hqr_pos hNr_pos)
  have hs2q : (0 : ℝ) < Real.sqrt (2 / q) := Real.sqrt_pos.mpr (div_pos (by norm_num) hqr_pos)
  have hNe_r : (N : ℝ) * (e : ℝ) = (q : ℝ) + 3 := by exact_mod_cast hNe
  have hqg_r : (q : ℝ) * (g : ℝ) = (N : ℝ) * (s : ℝ) ^ 2 + 2 := by exact_mod_cast hqg
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x =>
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sqrt (3 * N) * x 0 + 3 / Real.sqrt (3 * N) * x 1,
            Real.sqrt (q / N) * x 1 + (s : ℝ) / Real.sqrt (q / N) * x 2,
            Real.sqrt (2 / q) * x 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by ext i; fin_cases i <;> simp <;> ring }
  have hL_norm : ∀ x : EuclideanSpace ℝ (Fin 3),
      ‖L x‖ ^ 2 =
        3 * (N : ℝ) * x 0 ^ 2 + 6 * x 0 * x 1 + (e : ℝ) * x 1 ^ 2 +
        2 * (s : ℝ) * x 1 * x 2 + (g : ℝ) * x 2 ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have he_eq : (e : ℝ) = ((q : ℝ) + 3) / (N : ℝ) := by field_simp [hNr_pos.ne']; linarith [hNe_r]
    have hg_eq : (g : ℝ) = ((N : ℝ) * (s : ℝ) ^ 2 + 2) / (q : ℝ) := by field_simp [hqr_pos.ne']; linarith [hqg_r]
    rw [he_eq, hg_eq]
    have h1 : Real.sqrt (3 * N) ^ 2 = 3 * (N : ℝ) := Real.sq_sqrt (by positivity)
    have h2 : Real.sqrt (q / N) ^ 2 = (q : ℝ) / (N : ℝ) := Real.sq_sqrt (by positivity)
    have h3 : Real.sqrt (2 / q) ^ 2 = 2 / (q : ℝ) := Real.sq_sqrt (by positivity)
    change (Real.sqrt (3 * N) * x 0 + 3 / Real.sqrt (3 * N) * x 1) ^ 2 +
           (Real.sqrt (q / N) * x 1 + (s : ℝ) / Real.sqrt (q / N) * x 2) ^ 2 +
           (Real.sqrt (2 / q) * x 2) ^ 2 = _
    rw [add_sq, add_sq]
    simp only [mul_pow, div_pow, h1, h2, h3]
    field_simp [hs3N.ne', hsqN.ne', hNr_pos.ne', hqr_pos.ne']
    ring
  have hqf3_eq : ∀ v : Fin 3 → ℤ,
      (qf3 B v : ℝ) = ‖L ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (v i : ℝ)))‖ ^ 2 := by
    intro v; rw [hL_norm]; simp [qf3, Fin.sum_univ_three, B]; ring
  have hL_inj : Function.Injective L := by
    intro x y hxy
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hxy
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hxy
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hxy
    change Real.sqrt (3 * N) * x 0 + 3 / Real.sqrt (3 * N) * x 1 =
           Real.sqrt (3 * N) * y 0 + 3 / Real.sqrt (3 * N) * y 1 at h0
    change Real.sqrt (q / N) * x 1 + (s : ℝ) / Real.sqrt (q / N) * x 2 =
           Real.sqrt (q / N) * y 1 + (s : ℝ) / Real.sqrt (q / N) * y 2 at h1
    change Real.sqrt (2 / q) * x 2 = Real.sqrt (2 / q) * y 2 at h2
    have hx2 : x 2 = y 2 := mul_left_cancel₀ hs2q.ne' h2
    rw [hx2] at h1
    have hx1 : x 1 = y 1 := mul_left_cancel₀ hsqN.ne' (by linarith)
    rw [hx1] at h0
    have hx0 : x 0 = y 0 := mul_left_cancel₀ hs3N.ne' (by linarith)
    ext i; fin_cases i <;> assumption
  have hqf3_pos : ∀ v : Fin 3 → ℤ, v ≠ 0 → 0 < qf3 B v := by
    intro v hv
    let vr : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => (v i : ℝ))
    have hvr : vr ≠ 0 := by
      intro h0; apply hv; ext i
      have := congrArg (fun t : EuclideanSpace ℝ (Fin 3) => t i) h0
      simp [vr] at this; exact this
    have hLv : L vr ≠ 0 := fun h0 => hvr (hL_inj (by simpa using h0))
    have hpos : (0 : ℝ) < (qf3 B v : ℝ) := by rw [hqf3_eq]; positivity
    exact_mod_cast hpos
  -- 3D Minkowski on B with R = √3 gives v ≠ 0 with qf3 B v ∈ {1, 2}
  let eL : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofBijective L ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map eL
  have hfund := ZSpan.isAddFundamentalDomain b (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hvol_F : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (Real.sqrt 6) := by
    have hdet_eq : LinearMap.det L = Real.sqrt 6 := by
      have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L =
          !![Real.sqrt (3 * N), 3 / Real.sqrt (3 * N), 0;
             0, Real.sqrt (q / N), (s : ℝ) / Real.sqrt (q / N);
             0, 0, Real.sqrt (2 / q)] := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [L, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, hmat, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, sub_zero, add_zero, zero_mul]
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [hNr_pos.ne', hqr_pos.ne']; ring
    rw [show ZSpan.fundamentalDomain b = L '' ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis by
      ext x
      simp only [Set.mem_image, ZSpan.mem_fundamentalDomain, b, Module.Basis.map_repr]
      constructor
      · intro hx; exact ⟨eL.symm x, hx, eL.apply_symm_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        have hsy : eL.symm (L y) = y := eL.symm_apply_apply y
        change ∀ i, ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr (eL.symm (L y))) i ∈ Set.Ico 0 1
        rw [hsy]; exact hy]
    rw [MeasureTheory.Measure.addHaar_image_linearMap, hdet_eq,
        abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6))]
    have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
    have hpre : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
        ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)) =
        ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      ext x; simp [ZSpan.mem_fundamentalDomain]
    rw [← hpre, hmp.measure_preimage (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet,
        ZSpan.volume_fundamentalDomain]
    have hpi : (Matrix.of (⇑(Pi.basisFun ℝ (Fin 3)))).det = 1 := by
      rw [Matrix.det_fin_three]; simp
    simp [hpi]
  have hball_vol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) <
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 3)) := by
    rw [hvol_F, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin]
    have hG : Real.Gamma ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      have h1 : ((3 : ℕ) / 2 + 1 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
      rw [h1, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
      rw [h2, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
      ring
    rw [hG, show (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 by norm_num,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg 6),
        ← ENNReal.ofReal_pow (Real.sqrt_nonneg 3),
        ← ENNReal.ofReal_mul (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsimp : Real.sqrt Real.pi ^ 3 / (3 / 4 * Real.sqrt Real.pi) = 4 / 3 * Real.pi := by
      rw [show Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi by ring,
          Real.sq_sqrt Real.pi_pos.le]
      field_simp [hsp]
    rw [hsimp]
    have hlhs : (Real.sqrt 6 * 8) ^ 2 = 384 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hrhs : (Real.sqrt 3 ^ 3 * (4 / 3 * Real.pi)) ^ 2 = 48 * Real.pi ^ 2 := by
      rw [mul_pow, show (Real.sqrt 3 ^ 3) ^ 2 = (Real.sqrt 3 ^ 2) ^ 3 by ring,
          Real.sq_sqrt (by norm_num)]; ring
    have hsq_lt : (Real.sqrt 6 * 8) ^ 2 < (Real.sqrt 3 ^ 3 * (4 / 3 * Real.pi)) ^ 2 := by
      rw [hlhs, hrhs]; nlinarith [Real.pi_gt_three]
    have ha : 0 ≤ Real.sqrt 6 * 8 := by positivity
    have hb : 0 ≤ Real.sqrt 3 ^ 3 * (4 / 3 * Real.pi) := by positivity
    nlinarith [hsq_lt, ha, hb]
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
  have hnorm_lt : ‖y‖ ^ 2 < 3 := by
    rw [Metric.mem_ball, dist_zero_right] at hyball
    have := pow_lt_pow_left₀ hyball (norm_nonneg y) (by norm_num : 2 ≠ 0)
    simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] using this
  have hnorm_pos : 0 < ‖y‖ ^ 2 := by
    have : y ≠ 0 := fun h => hne0 (Subtype.ext h)
    positivity
  have hq_real : (qf3 B v : ℝ) = ‖y‖ ^ 2 := by rw [hqf3_eq, hv_eq]
  have hq_pos : 0 < qf3 B v := by exact_mod_cast (hq_real ▸ hnorm_pos)
  have hq_lt : qf3 B v < 3 := by exact_mod_cast (hq_real ▸ hnorm_lt)
  -- Show there exists a vector representing 1 (ruling out min = 2 using hhas_odd)
  have hex_one : ∃ v1 : Fin 3 → ℤ, qf3 B v1 = 1 := by
    by_contra hno1
    push_neg at hno1
    have hmin2 : ∀ u : Fin 3 → ℤ, u ≠ 0 → 2 ≤ qf3 B u := by
      intro u hu
      have hp := hqf3_pos u hu
      have hn := hno1 u
      omega
    have hv2 : qf3 B v = 2 := by
      have hn := hno1 v; omega
    have hcop_v : Int.gcd (Int.gcd (v 0) (v 1) : ℤ) (v 2) = 1 :=
      is_prim3_of_val_le3 (Or.inr (Or.inl hv2))
    obtain ⟨P, hP0, hP1, hP2, hPdet⟩ := extend_to_sl3 (v 0) (v 1) (v 2) hcop_v
    let B1 := Pᵀ * B * P
    have hB1sym : B1.IsSymm := by
      change (Pᵀ * B * P)ᵀ = Pᵀ * B * P
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hBsym.eq, Matrix.mul_assoc]
    have hB100 : B1 0 0 = 2 := by
      have : B1 0 0 = qf3 B v := by
        simp [B1, qf3, Matrix.mul_apply, Fin.sum_univ_three, hP0, hP1, hP2]; ring
      rw [this, hv2]
    have hB1det : B1.det = 6 := by
      simp [B1, Matrix.det_mul, Matrix.det_transpose, hPdet, hBdet]
    let b1 := B1 0 1
    let c1 := B1 0 2
    let C : Matrix (Fin 2) (Fin 2) ℤ :=
      !![2 * B1 1 1 - b1 ^ 2, 2 * B1 1 2 - b1 * c1;
         2 * B1 2 1 - b1 * c1, 2 * B1 2 2 - c1 ^ 2]
    have hCsym : C 0 1 = C 1 0 := by
      simp [C]
      have : B1 1 2 = B1 2 1 := by simpa using congrFun (congrFun hB1sym.eq 2) 1
      linarith
    have hCdet : C.det = 12 := by
      have h10 : B1 1 0 = b1 := by simpa [b1] using congrFun (congrFun hB1sym.eq 0) 1
      have h20 : B1 2 0 = c1 := by simpa [c1] using congrFun (congrFun hB1sym.eq 0) 2
      have h21 : B1 2 1 = B1 1 2 := by simpa using congrFun (congrFun hB1sym.eq 1) 2
      rw [Matrix.det_fin_three, hB100, h10, h20, h21] at hB1det
      rw [Matrix.det_fin_two]; simp only [C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h21]; linarith
    have hschur : ∀ x y z : ℤ,
        2 * qf3 B1 ![x, y, z] = (2 * x + b1 * y + c1 * z) ^ 2 + qf2 C ![y, z] := by
      intro x y z
      have h10 : B1 1 0 = b1 := by simpa [b1] using congrFun (congrFun hB1sym.eq 0) 1
      have h20 : B1 2 0 = c1 := by simpa [c1] using congrFun (congrFun hB1sym.eq 0) 2
      have h21 : B1 2 1 = B1 1 2 := by simpa using congrFun (congrFun hB1sym.eq 1) 2
      simp [qf3, qf2, C, Fin.sum_univ_three, Fin.sum_univ_two, hB100, h10, h20, h21]; ring
    have hCmin : ∀ w : Fin 2 → ℤ, w ≠ 0 → 3 ≤ qf2 C w := by
      intro w hw
      let x : ℤ := -((b1 * w 0 + c1 * w 1) / 2)
      let r : ℤ := 2 * x + b1 * w 0 + c1 * w 1
      have hr : r = 0 ∨ r = 1 := by dsimp [r, x]; omega
      have hu_ne : P.mulVec ![x, w 0, w 1] ≠ 0 := by
        intro h0
        have : P.adjugate.mulVec (P.mulVec ![x, w 0, w 1]) = 0 := by rw [h0]; simp
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hPdet, one_smul, Matrix.one_mulVec] at this
        apply hw; ext i; fin_cases i
        · simpa using congrFun this 1
        · simpa using congrFun this 2
      have hge := hmin2 (P.mulVec ![x, w 0, w 1]) hu_ne
      rw [← qf3_mul_congr B P ![x, w 0, w 1]] at hge
      have hsc := hschur x (w 0) (w 1)
      have hweq : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
      rw [hweq] at hsc
      rcases hr with hr0 | hr1
      · change 2 * qf3 B1 ![x, w 0, w 1] = r ^ 2 + qf2 C w at hsc
        rw [hr0] at hsc; norm_num at hsc
        change 2 ≤ qf3 B1 ![x, w 0, w 1] at hge; linarith
      · change 2 * qf3 B1 ![x, w 0, w 1] = r ^ 2 + qf2 C w at hsc
        rw [hr1] at hsc; norm_num at hsc
        change 2 ≤ qf3 B1 ![x, w 0, w 1] at hge; linarith
    have hCpos : 0 < C 0 0 := by
      have := hCmin ![1, 0] (by intro h; simpa using congrFun h 0)
      simp [qf2, Fin.sum_univ_two] at this; omega
    obtain ⟨Q, hQdet, hQeq⟩ := sl2_reduce_det12_min3 C hCsym hCpos hCdet hCmin
    let MQ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, Q 0 0, Q 0 1; 0, Q 1 0, Q 1 1]
    have hMQdet : MQ.det = 1 := by
      rw [Matrix.det_fin_three]
      simp only [MQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, zero_mul, mul_zero, sub_zero, add_zero]
      rw [Matrix.det_fin_two] at hQdet
      linarith
    let B2 := MQᵀ * B1 * MQ
    have hB2sym : B2.IsSymm := by
      change (MQᵀ * B1 * MQ)ᵀ = MQᵀ * B1 * MQ
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB1sym.eq]
      dsimp only [B1]
      simp only [Matrix.mul_assoc]
    have hB200 : B2 0 0 = 2 := by
      simp only [B2, MQ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        one_mul, zero_mul, mul_one, mul_zero, add_zero]
      exact hB100
    have hdiag_even : ∀ i : Fin 3, B2 i i % 2 = 0 := by
      have h10 : B1 1 0 = b1 := by simpa [b1] using congrFun (congrFun hB1sym.eq 0) 1
      have h20 : B1 2 0 = c1 := by simpa [c1] using congrFun (congrFun hB1sym.eq 0) 2
      have h21 : B1 2 1 = B1 1 2 := by simpa using congrFun (congrFun hB1sym.eq 1) 2
      have hB211_eq : 2 * B2 1 1 - B2 0 1 ^ 2 = (Qᵀ * C * Q) 0 0 := by
        simp [B2, MQ, C, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hB100, h10, h20, h21]; ring
      have hB222_eq : 2 * B2 2 2 - B2 0 2 ^ 2 = (Qᵀ * C * Q) 1 1 := by
        simp [B2, MQ, C, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, hB100, h10, h20, h21]; ring
      -- For any B2 with B2 0 0 = 2 and B2 1 1 % 2 = 1, we could shift col 1 by col 0
      -- and check 2*(B2 1 1 + ...) - ... is invariant! Actually if 2*B2 i i - b^2 ≡ 0 (mod 4)
      -- then b is even so B2 i i is even! Wait: what about 2*B2 i i - b^2 = 3?
      -- Then b is odd, so b^2 ≡ 1 (mod 8), so 2*B2 i i ≡ 4 (mod 8), so B2 i i ≡ 2 (mod 4) — EVEN!
      have heven_of_34 : ∀ (x b : ℤ), (2 * x - b ^ 2 = 3 ∨ 2 * x - b ^ 2 = 4) → x % 2 = 0 := by
        intro x b h
        set q := b / 2
        have hbd : b = 2 * q + b % 2 := (Int.mul_ediv_add_emod b 2).symm
        have hbmod : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases h with h3 | h4
        · rcases hbmod with h0 | h1
          · rw [h0, add_zero] at hbd
            have hb2 : b ^ 2 = 4 * q ^ 2 := by rw [hbd]; ring
            have hmod0 : (2 * x - 4 * q ^ 2) % 2 = 0 := by
              rw [show 2 * x - 4 * q ^ 2 = 2 * (x - 2 * q ^ 2) by ring]
              exact Int.mul_emod_right 2 _
            rw [hb2] at h3; rw [h3] at hmod0; norm_num at hmod0
          · rw [h1] at hbd
            have hb2 : b ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hbd]; ring
            obtain ⟨k, hk⟩ := Int.even_mul_succ_self q
            rw [hb2, hk] at h3
            have hx : x = 4 * k + 2 := by linarith
            rw [hx]; omega
        · rcases hbmod with h0 | h1
          · rw [h0, add_zero] at hbd
            have hb2 : b ^ 2 = 4 * q ^ 2 := by rw [hbd]; ring
            rw [hb2] at h4
            have hx : x = 2 * q ^ 2 + 2 := by linarith
            rw [hx]; omega
          · rw [h1] at hbd
            have hb2 : b ^ 2 = 4 * (q * (q + 1)) + 1 := by rw [hbd]; ring
            rw [hb2] at h4
            have hmod1 : (2 * x - (4 * (q * (q + 1)) + 1)) % 2 = 1 := by
              rw [show 2 * x - (4 * (q * (q + 1)) + 1) = 2 * (x - 2 * (q * (q + 1)) - 1) + 1 by ring]
              omega
            rw [h4] at hmod1; norm_num at hmod1
      intro i
      fin_cases i
      · change B2 0 0 % 2 = 0; rw [hB200]; norm_num
      · refine heven_of_34 (B2 1 1) (B2 0 1) ?_
        rw [hB211_eq]
        rcases hQeq with h | h | h <;> rw [h] <;> simp
      · refine heven_of_34 (B2 2 2) (B2 0 2) ?_
        rw [hB222_eq]
        rcases hQeq with h | h | h <;> rw [h] <;> simp
    -- Since all diagonal entries of B2 are even, qf3 B2 u is even for all u!
    obtain ⟨vodd, hvodd⟩ := hhas_odd
    let R := P * MQ
    have hRdet : R.det = 1 := by rw [Matrix.det_mul, hPdet, hMQdet, mul_one]
    let u := R.adjugate.mulVec vodd
    have hRu : R.mulVec u = vodd := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hRdet, one_smul, Matrix.one_mulVec]
    have hqeq : qf3 B vodd = qf3 B2 u := by
      rw [← hRu, ← qf3_mul_congr B R u]
      have hmat : Rᵀ * B * R = B2 := by
        dsimp only [R, B2, B1]
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hmat]
    have heven : qf3 B2 u % 2 = 0 := by
      have h10 : B2 1 0 = B2 0 1 := by simpa using congrFun (congrFun hB2sym.eq 0) 1
      have h20 : B2 2 0 = B2 0 2 := by simpa using congrFun (congrFun hB2sym.eq 0) 2
      have h21 : B2 2 1 = B2 1 2 := by simpa using congrFun (congrFun hB2sym.eq 1) 2
      obtain ⟨k0, hk0⟩ := Int.dvd_of_emod_eq_zero (hdiag_even 0)
      obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero (hdiag_even 1)
      obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero (hdiag_even 2)
      have hq2 : qf3 B2 u =
          2 * (k0 * u 0 ^ 2 + k1 * u 1 ^ 2 + k2 * u 2 ^ 2 +
               u 0 * B2 0 1 * u 1 + u 0 * B2 0 2 * u 2 + u 1 * B2 1 2 * u 2) := by
        simp [qf3, Fin.sum_univ_three, h10, h20, h21, hk0, hk1, hk2]; ring
      rw [hq2]; exact Int.mul_emod_right 2 _
    omega
  -- Now we have v1 with qf3 B v1 = 1!
  obtain ⟨v1, hv1⟩ := hex_one
  have hcop1 : Int.gcd (Int.gcd (v1 0) (v1 1) : ℤ) (v1 2) = 1 :=
    is_prim3_of_val_le3 (Or.inl hv1)
  obtain ⟨P, hP0, hP1, hP2, hPdet⟩ := extend_to_sl3 (v1 0) (v1 1) (v1 2) hcop1
  let B' := Pᵀ * B * P
  have hB'00 : B' 0 0 = 1 := by
    have : B' 0 0 = qf3 B v1 := by
      simp [B', qf3, Matrix.mul_apply, Fin.sum_univ_three, hP0, hP1, hP2]; ring
    rw [this, hv1]
  have hB'sym : B'.IsSymm := by
    change (Pᵀ * B * P)ᵀ = Pᵀ * B * P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hBsym.eq, Matrix.mul_assoc]
  have hB'det : B'.det = 6 := by
    simp [B', Matrix.det_mul, Matrix.det_transpose, hPdet, hBdet]
  let b1 := B' 0 1
  let c1 := B' 0 2
  let C : Matrix (Fin 2) (Fin 2) ℤ :=
    !![B' 1 1 - b1 ^ 2, B' 1 2 - b1 * c1;
       B' 2 1 - b1 * c1, B' 2 2 - c1 ^ 2]
  have hCsym : C 0 1 = C 1 0 := by
    simp [C]
    have : B' 1 2 = B' 2 1 := by simpa using congrFun (congrFun hB'sym.eq 2) 1
    linarith
  have hCdet : C.det = 6 := by
    have h10 : B' 1 0 = b1 := by simpa [b1] using congrFun (congrFun hB'sym.eq 0) 1
    have h20 : B' 2 0 = c1 := by simpa [c1] using congrFun (congrFun hB'sym.eq 0) 2
    have h21 : B' 2 1 = B' 1 2 := by simpa using congrFun (congrFun hB'sym.eq 1) 2
    rw [Matrix.det_fin_three, hB'00, h10, h20, h21] at hB'det
    rw [Matrix.det_fin_two]
    simp only [C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h21]; linarith
  have hCpos : 0 < C 0 0 := by
    let u0 : Fin 3 → ℤ := ![-b1, 1, 0]
    let w0 : Fin 3 → ℤ := P.mulVec u0
    have hw0_ne : w0 ≠ 0 := by
      intro h0
      have : P.adjugate.mulVec w0 = 0 := by rw [h0]; simp
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hPdet, one_smul, Matrix.one_mulVec] at this
      have := congrFun this 1; simp [u0] at this
    have hq_eq : qf3 B w0 = C 0 0 := by
      have h10 : B' 1 0 = b1 := by simpa [b1] using congrFun (congrFun hB'sym.eq 0) 1
      have h20 : B' 2 0 = c1 := by simpa [c1] using congrFun (congrFun hB'sym.eq 0) 2
      rw [← qf3_mul_congr B P u0]
      change qf3 B' u0 = C 0 0
      simp [qf3, u0, Fin.sum_univ_three, hB'00, h10, h20, C]; ring
    rw [← hq_eq]; exact hqf3_pos w0 hw0_ne
  obtain h116 | h123 := sl2_reduce_det6 C hCsym hCpos hCdet
  · -- Rule out diag(1, 1, 6) via primitive 4 mod 8 obstruction
    exfalso
    obtain ⟨Q, hQdet, hQeq⟩ := h116
    let MQ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, Q 0 0, Q 0 1; 0, Q 1 0, Q 1 1]
    let T : Matrix (Fin 3) (Fin 3) ℤ := !![1, -b1, -c1; 0, 1, 0; 0, 0, 1]
    have hMQdet : MQ.det = 1 := by
      rw [Matrix.det_fin_three]; simp [MQ]; rw [Matrix.det_fin_two] at hQdet; linarith
    have hTdet : T.det = 1 := by rw [Matrix.det_fin_three]; simp [T]
    let R := P * T * MQ
    have hRdet : R.det = 1 := by rw [Matrix.det_mul, Matrix.det_mul, hPdet, hTdet, hMQdet]; norm_num
    have hRB : Rᵀ * B * R = diag116 := by
      have hTB' : Tᵀ * B' * T = !![1, 0, 0; 0, C 0 0, C 0 1; 0, C 1 0, C 1 1] := by
        have h10 : B' 1 0 = b1 := by simpa [b1] using congrFun (congrFun hB'sym.eq 0) 1
        have h20 : B' 2 0 = c1 := by simpa [c1] using congrFun (congrFun hB'sym.eq 0) 2
        have h21 : B' 2 1 = B' 1 2 := by simpa using congrFun (congrFun hB'sym.eq 1) 2
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [T, C, Matrix.mul_apply, Fin.sum_univ_three, hB'00, h10, h20, h21] <;> ring
      have h00 := congrFun (congrFun hQeq 0) 0
      have h01 := congrFun (congrFun hQeq 0) 1
      have h10 := congrFun (congrFun hQeq 1) 0
      have h11 := congrFun (congrFun hQeq 1) 1
      rw [show Rᵀ * B * R = MQᵀ * (Tᵀ * B' * T) * MQ by
        simp [R, B', Matrix.transpose_mul, Matrix.mul_assoc], hTB']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [MQ, diag116, Matrix.mul_apply, Fin.sum_univ_three] <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11 <;> linarith
    obtain ⟨vp, hvp_prim, hvp4⟩ := hhas_prim4
    let u := R.adjugate.mulVec vp
    have hRu : R.mulVec u = vp := by
      dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, hRdet, one_smul, Matrix.one_mulVec]
    have hu_prim : u 0 % 2 ≠ 0 ∨ u 1 % 2 ≠ 0 ∨ u 2 % 2 ≠ 0 := by
      by_contra h
      push_neg at h
      obtain ⟨h0, h1, h2⟩ := h
      have : ∀ i : Fin 3, vp i % 2 = 0 := by
        intro i; rw [← hRu]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        obtain ⟨k0, hk0⟩ := Int.dvd_of_emod_eq_zero h0
        obtain ⟨k1, hk1⟩ := Int.dvd_of_emod_eq_zero h1
        obtain ⟨k2, hk2⟩ := Int.dvd_of_emod_eq_zero h2
        rw [hk0, hk1, hk2]
        rw [show R i 0 * (2 * k0) + R i 1 * (2 * k1) + R i 2 * (2 * k2) =
            2 * (R i 0 * k0 + R i 1 * k1 + R i 2 * k2) by ring]
        exact Int.mul_emod_right 2 _
      rcases hvp_prim with hp | hp | hp
      · exact hp (this 0)
      · exact hp (this 1)
      · exact hp (this 2)
    have hqeq : qf3 B vp = u 0 ^ 2 + u 1 ^ 2 + 6 * u 2 ^ 2 := by
      rw [← hRu, ← qf3_mul_congr B R u, hRB]
      simp [qf3, diag116, Fin.sum_univ_three]; ring
    rw [hqeq] at hvp4
    exact diag116_no_prim4 u hu_prim hvp4
  · -- B is SL₃(ℤ)-equivalent to diag(1, 2, 3)!
    obtain ⟨Q, hQdet, hQeq⟩ := h123
    let MQ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, Q 0 0, Q 0 1; 0, Q 1 0, Q 1 1]
    let T : Matrix (Fin 3) (Fin 3) ℤ := !![1, -b1, -c1; 0, 1, 0; 0, 0, 1]
    have hMQdet : MQ.det = 1 := by
      rw [Matrix.det_fin_three]; simp [MQ]; rw [Matrix.det_fin_two] at hQdet; linarith
    have hTdet : T.det = 1 := by rw [Matrix.det_fin_three]; simp [T]
    let R := P * T * MQ
    have hRdet : R.det = 1 := by rw [Matrix.det_mul, Matrix.det_mul, hPdet, hTdet, hMQdet]; norm_num
    have hRB : Rᵀ * B * R = diag123 := by
      have hTB' : Tᵀ * B' * T = !![1, 0, 0; 0, C 0 0, C 0 1; 0, C 1 0, C 1 1] := by
        have h10 : B' 1 0 = b1 := by simpa [b1] using congrFun (congrFun hB'sym.eq 0) 1
        have h20 : B' 2 0 = c1 := by simpa [c1] using congrFun (congrFun hB'sym.eq 0) 2
        have h21 : B' 2 1 = B' 1 2 := by simpa using congrFun (congrFun hB'sym.eq 1) 2
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [T, C, Matrix.mul_apply, Fin.sum_univ_three, hB'00, h10, h20, h21] <;> ring
      have h00 := congrFun (congrFun hQeq 0) 0
      have h01 := congrFun (congrFun hQeq 0) 1
      have h10 := congrFun (congrFun hQeq 1) 0
      have h11 := congrFun (congrFun hQeq 1) 1
      rw [show Rᵀ * B * R = MQᵀ * (Tᵀ * B' * T) * MQ by
        simp [R, B', Matrix.transpose_mul, Matrix.mul_assoc], hTB']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [MQ, diag123, Matrix.mul_apply, Fin.sum_univ_three] <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11 <;> linarith
    let U := R.adjugate
    have hRU : R * U = 1 := by simp [U, Matrix.mul_adjugate, hRdet]
    have hB_eq : B = Uᵀ * diag123 * U := by
      calc B = (Uᵀ * Rᵀ) * B * (R * U) := by
            have ht : Uᵀ * Rᵀ = 1 := by rw [← Matrix.transpose_mul, hRU, Matrix.transpose_one]
            rw [ht, hRU, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (Rᵀ * B * R) * U := by simp [Matrix.mul_assoc]
        _ = Uᵀ * diag123 * U := by rw [hRB]
    -- Radical mod 3 argument: 3 ∣ U 0 0 and 3 ∣ U 1 0
    let wvec : Fin 3 → ℤ := ![U 0 0, 2 * U 1 0, 0]
    have hUtw : ∀ j : Fin 3, (3 : ℤ) ∣ (Uᵀ.mulVec wvec) j := by
      intro j
      have hB0j := congrFun (congrFun hB_eq 0) j
      have h3dvd : (3 : ℤ) ∣ B 0 j := by
        fin_cases j <;> simp [B]
      rw [hB0j] at h3dvd
      have hEq : (Uᵀ * diag123 * U) 0 j = (Uᵀ.mulVec wvec) j + 3 * U 2 0 * U 2 j := by
        simp [wvec, diag123, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three]; ring
      rw [hEq] at h3dvd
      have : (3 : ℤ) ∣ (3 * U 2 0 * U 2 j) := ⟨U 2 0 * U 2 j, by ring⟩
      exact (Int.dvd_add_left this).mp h3dvd
    have hRtw : (Uᵀ.mulVec wvec) = fun j => 3 * ((Uᵀ.mulVec wvec) j / 3) := by
      ext j; have := hUtw j; omega
    have hUdet : U.det = 1 := by
      have := congrArg Matrix.det hRU
      rw [Matrix.det_mul, hRdet, one_mul, Matrix.det_one] at this
      exact this
    have hRtUt : Rᵀ * Uᵀ = 1 := by
      have hUR : U * R = 1 := by simp [U, Matrix.adjugate_mul, hRdet]
      rw [← Matrix.transpose_mul, hUR, Matrix.transpose_one]
    have hw_dvd : ∀ i : Fin 3, (3 : ℤ) ∣ wvec i := by
      intro i
      have : wvec = Rᵀ.mulVec (Uᵀ.mulVec wvec) := by
        rw [Matrix.mulVec_mulVec, hRtUt, Matrix.one_mulVec]
      have hi := congrFun this i
      rw [hi, hRtw]
      refine ⟨∑ j : Fin 3, Rᵀ i j * ((Uᵀ.mulVec wvec) j / 3), ?_⟩
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    obtain ⟨w, hw⟩ := hw_dvd 0
    have h2t : (3 : ℤ) ∣ 2 * U 1 0 := hw_dvd 1
    obtain ⟨t, ht⟩ : (3 : ℤ) ∣ U 1 0 := by
      obtain ⟨k, hk⟩ := h2t; exact ⟨2 * k - U 1 0, by linarith⟩
    let u : ℤ := U 2 0
    have h00_eq := congrFun (congrFun hB_eq 0) 0
    have hN_eq_z : (N : ℤ) = u ^ 2 + 3 * w ^ 2 + 6 * t ^ 2 := by
      simp [B, diag123, Matrix.mul_apply, Fin.sum_univ_three] at h00_eq
      change U 0 0 = 3 * w at hw
      rw [hw, ht] at h00_eq
      dsimp [u]
      linarith
    have hcop_z : Nat.gcd u.natAbs (Nat.gcd w.natAbs t.natAbs) = 1 := by
      set g := Nat.gcd u.natAbs (Nat.gcd w.natAbs t.natAbs)
      have hgu : (g : ℤ) ∣ U 2 0 := by
        have := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left u.natAbs (Nat.gcd w.natAbs t.natAbs))
        exact Int.dvd_natAbs.mp this
      have hgw : (g : ℤ) ∣ U 0 0 := by
        change U 0 0 = 3 * w at hw
        rw [hw]
        have := Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.gcd_dvd_right u.natAbs (Nat.gcd w.natAbs t.natAbs)) (Nat.gcd_dvd_left w.natAbs t.natAbs))
        exact dvd_mul_of_dvd_right (Int.dvd_natAbs.mp this) 3
      have hgt : (g : ℤ) ∣ U 1 0 := by
        rw [ht]
        have := Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.gcd_dvd_right u.natAbs (Nat.gcd w.natAbs t.natAbs)) (Nat.gcd_dvd_right w.natAbs t.natAbs))
        exact dvd_mul_of_dvd_right (Int.dvd_natAbs.mp this) 3
      have hgdvd_det : (g : ℤ) ∣ U.det := by
        rw [Matrix.det_fin_three]
        have h1 : (g : ℤ) ∣ U 0 0 * (U 1 1 * U 2 2 - U 1 2 * U 2 1) := dvd_mul_of_dvd_left hgw _
        have h2 : (g : ℤ) ∣ U 1 0 * (U 0 1 * U 2 2 - U 0 2 * U 2 1) := dvd_mul_of_dvd_left hgt _
        have h3 : (g : ℤ) ∣ U 2 0 * (U 0 1 * U 1 2 - U 0 2 * U 1 1) := dvd_mul_of_dvd_left hgu _
        have hdet_eq :
            U 0 0 * U 1 1 * U 2 2 - U 0 0 * U 1 2 * U 2 1 - U 0 1 * U 1 0 * U 2 2 +
            U 0 1 * U 1 2 * U 2 0 + U 0 2 * U 1 0 * U 2 1 - U 0 2 * U 1 1 * U 2 0 =
            U 0 0 * (U 1 1 * U 2 2 - U 1 2 * U 2 1) -
            U 1 0 * (U 0 1 * U 2 2 - U 0 2 * U 2 1) +
            U 2 0 * (U 0 1 * U 1 2 - U 0 2 * U 1 1) := by ring
        rw [hdet_eq]
        exact dvd_add (dvd_sub h1 h2) h3
      rw [hUdet] at hgdvd_det
      exact Nat.eq_one_of_dvd_one (by exact_mod_cast hgdvd_det)
    refine ⟨u.natAbs, w.natAbs, t.natAbs, ?_, hcop_z⟩
    have hnat : (N : ℤ) = (u.natAbs : ℤ) ^ 2 + 3 * (w.natAbs : ℤ) ^ 2 + 6 * (t.natAbs : ℤ) ^ 2 := by
      rw [hN_eq_z, Int.natCast_natAbs, Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs, sq_abs]
    exact_mod_cast hnat

end OMA.R_oeis_a338119_R2_H2_R1.H1Proof

theorem OMA.solution : OMA.R_oeis_a338119_R2_H2_R1.H1 :=
  OMA.R_oeis_a338119_R2_H2_R1.H1Proof.main_proof
