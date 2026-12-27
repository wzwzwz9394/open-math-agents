import OMAStatements.S_mo_376590
import Mathlib

open Matrix Set Filter OMA.S_mo_376590
open scoped BigOperators Topology MatrixOrder Matrix.Norms.Operator

namespace OMA.Mixed

theorem compactHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Set E) (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let d := Module.finrank ℝ E + 2
  let f (k : Fin d) (p : (Fin k → ℝ) × (Fin k → E)) : E := ∑ i, p.1 i • p.2 i
  let t (k : Fin d) := (stdSimplex ℝ (Fin k)) ×ˢ (Set.univ.pi (fun _ : Fin k => s))
  have he : convexHull ℝ s = ⋃ k, f k '' t k := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, _, z, w, hz, hzi, hw, hw1, hzx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let k : Fin d := ⟨Fintype.card ι, Nat.lt_succ_of_le (hzi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1))⟩
      let e : ι ≃ Fin k := Fintype.equivFin ι
      refine Set.mem_iUnion.mpr ⟨k, ⟨(w ∘ e.symm, z ∘ e.symm), ⟨?_, ?_⟩, ?_⟩⟩
      · refine ⟨fun i => (hw _).le, ?_⟩
        rw [← e.symm.sum_comp w] at hw1
        exact hw1
      · exact fun i _ => hz ⟨e.symm i, rfl⟩
      · exact (e.symm.sum_comp (fun i => w i • z i)).trans hzx
    · intro hx
      obtain ⟨k, p, hp, rfl⟩ := Set.mem_iUnion.mp hx
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hp.1.1 i) hp.1.2
        (fun i _ => subset_convexHull ℝ s (hp.2 i (Set.mem_univ i)))
  rw [he]
  apply isCompact_iUnion
  intro k
  apply ((isCompact_stdSimplex ℝ (Fin k)).prod (isCompact_univ_pi (fun _ => hs))).image
  dsimp [f]
  fun_prop

theorem deriv (n : ℕ) (a m : ℝ) :
    HasDerivAt (fun t : ℝ => (1-t)^n * (1 + (t/(1-t))*a) * m) ((a-n)*m) 0 := by
  have hg : HasDerivAt (fun t : ℝ => 1-t) (-1) 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)) using 1 <;> first | rfl | norm_num
  have hq : HasDerivAt (fun t : ℝ => t/(1-t)) 1 0 := by
    convert (hasDerivAt_id (0 : ℝ)).div hg (by norm_num) using 1 <;> first | rfl | norm_num
  have h1 : HasDerivAt (fun t : ℝ => (1-t)^n) (-(n:ℝ)) 0 := by
    convert hg.pow n using 1 <;> first | rfl | norm_num
  have h2 : HasDerivAt (fun t : ℝ => 1 + t/(1-t)*a) a 0 := by
    convert (hasDerivAt_const 0 (1 : ℝ)).add (hq.mul_const a) using 1 <;> first | rfl | norm_num
  simpa [sub_eq_add_neg, add_comm a] using (h1.mul h2).mul_const m

theorem detVariation {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    (v : Fin n → ℝ) (hm : ∀ t ∈ Icc (0 : ℝ) 1,
         ((1-t) • M + t • vecMulVec v v).det ≤ M.det) : v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ n := by
  let a := v ⬝ᵥ (M⁻¹ *ᵥ v)
  let f := fun t : ℝ => (1-t)^n * (1 + (t/(1-t))*a) * M.det
  have he (t : ℝ) (ht : t ≠ 1) : ((1-t) • M + t • vecMulVec v v).det = f t := by
    have ht' : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
    have hb : (1-t) • M + t • vecMulVec v v = (1-t) • (M + replicateCol Unit ((t/(1-t)) • v) * replicateRow Unit v) := by
      ext i j
      simp [Matrix.mul_apply, vecMulVec, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    rw [hb, Matrix.det_smul, Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hM.det_pos.ne')]
    have hrow : (replicateRow Unit v * M⁻¹ * replicateCol Unit v) () () = a := by
      rw [Matrix.mul_assoc]
      rfl
    simp [f, Matrix.det_unique, hrow]
    ring
  have hf : HasDerivAt f ((a - n) * M.det) 0 := deriv n a M.det
  have hmax : IsMaxOn f (Ico (0 : ℝ) 1) 0 := by
    intro t ht
    change f t ≤ f 0
    rw [← he t (ne_of_lt ht.2), ← he 0 (by norm_num)]
    simpa using hm t ⟨ht.1, ht.2.le⟩
  have hnon : (a - n) * M.det ≤ 0 := by
    have hloc : IsLocalMaxOn f (Ici (0 : ℝ)) 0 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with t ht ht'
      exact hmax (show t ∈ Ico (0 : ℝ) 1 from ⟨ht, ht'⟩)
    have hd := hloc.hasFDerivWithinAt_nonpos hf.hasDerivWithinAt.hasFDerivWithinAt (y := 1) ?_
    · simpa using hd
    · apply mem_posTangentConeAt_of_segment_subset
      simpa [segment_eq_Icc] using (show Icc (0 : ℝ) 1 ⊆ Ici 0 from fun _ h => h.1)
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hnon hM.det_pos)

theorem covPush {ι : Type*} [Fintype ι] {k m : Type*} [Fintype m]
    (W : Matrix k m ℝ) (w : ι → ℝ) (u : ι → m → ℝ) :
    (∑ i, w i • vecMulVec (W *ᵥ u i) (W *ᵥ u i)) = W * (∑ i, w i • vecMulVec (u i) (u i)) * Wᵀ := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

theorem covTrace {ι : Type*} [Fintype ι] {k : Type*} [Fintype k]
    (P : Matrix k k ℝ) (w : ι → ℝ) (u : ι → k → ℝ) :
    (∑ i, w i * (u i ⬝ᵥ (P *ᵥ u i))) = (P * (∑ i, w i • vecMulVec (u i) (u i))).trace := by
  simp only [Finset.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm (P *ᵥ _) _]

theorem unitAxes {n : ℕ} (hn : 0 < n) (K : Set (Fin n → ℝ))
    (r : ℝ) (hr : 0 < r) (hK : ∀ i : Fin n, r • Pi.single i (1 : ℝ) ∈ K) :
    ∃ M ∈ convexHull ℝ ((fun x => vecMulVec x x) '' K), (M : Matrix (Fin n) (Fin n) ℝ).PosDef := by
  let u (i : Fin n) : Fin n → ℝ := r • Pi.single i 1
  have hsum : (∑ i, (n : ℝ)⁻¹ • vecMulVec (u i) (u i)) = ((n : ℝ)⁻¹*r^2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext j k
    by_cases h : j = k
    · subst k
      simp [u, Matrix.sum_apply, vecMulVec, Pi.single_apply, apply_ite, ← mul_assoc, pow_two]
    · simp [u, Matrix.sum_apply, vecMulVec, Pi.single_apply, Matrix.one_apply_ne h, apply_ite, h, ite_mul]
  have hw : ∑ i : Fin n, (n : ℝ)⁻¹ = 1 := by
    have hh : (n : ℝ) ≠ 0 := by positivity
    simp [hh]
  refine ⟨_, (convex_convexHull ℝ _).sum_mem (fun i hi => inv_nonneg.mpr (by positivity)) hw
    (fun i hi => subset_convexHull ℝ _ ⟨u i, hK i, rfl⟩), ?_⟩
  rw [hsum]
  exact Matrix.PosDef.one.smul (by positivity)

set_option maxHeartbeats 3000000 in
theorem covPosition {n : ℕ} (hn : 0 < n) (K : Set (Fin n → ℝ))
    (hc : IsCompact K)
    (hposs : ∃ M ∈ convexHull ℝ ((fun x => vecMulVec x x) '' K), (M : Matrix (Fin n) (Fin n) ℝ).PosDef) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsUnit A ∧
      (∀ x ∈ K, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ 1) ∧
      ∃ (ι : Type) (_ : Fintype ι) (u : ι → Fin n → ℝ) (w : ι → ℝ),
        (∀ i, u i ∈ K) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) = 1 ∧
        (∀ i, (A *ᵥ u i) ⬝ᵥ (A *ᵥ u i) = 1) ∧
        (∑ i, w i • vecMulVec (A *ᵥ u i) (A *ᵥ u i)) = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  classical
  let H := convexHull ℝ ((fun x => vecMulVec x x) '' K)
  have hvc : Continuous (fun x : Fin n → ℝ => vecMulVec x x) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply i).mul (continuous_apply j)
  have hH : IsCompact H := compactHull _ (hc.image hvc)
  obtain ⟨M₀, hM₀, hMp₀⟩ := hposs
  obtain ⟨M, hM, hmax⟩ := hH.exists_isMaxOn ⟨M₀, hM₀⟩ (continuous_id.matrix_det.continuousOn)
  have hdet : 0 < M.det := hMp₀.det_pos.trans_le (hmax hM₀)
  obtain ⟨ι, _, z, w, hz, _, hw, hw1, hzw⟩ := eq_pos_convex_span_of_mem_convexHull hM
  have hi (i : ι) : ∃ x ∈ K, vecMulVec x x = z i := hz ⟨i, rfl⟩
  choose u hu huz using hi
  have hsum : (∑ i, w i • vecMulVec (u i) (u i)) = M := by simp only [huz, hzw]
  have hp : M.PosDef := by
    rw [← hsum]
    have hps : (∑ i, w i • vecMulVec (u i) (u i)).PosSemidef := by
      apply Matrix.nonneg_iff_posSemidef.mp
      apply Finset.sum_nonneg
      intro i _
      have hx : (vecMulVec (u i) (u i)).PosSemidef := by
        simpa using posSemidef_vecMulVec_self_star (u i)
      exact Matrix.nonneg_iff_posSemidef.mpr (hx.smul (hw i).le)
    exact hps.posDef_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hsum]; exact hdet.ne'.isUnit))
  have hne : (n : ℝ) ≠ 0 := by positivity
  let Q := (n : ℝ)⁻¹ • M⁻¹
  have hQ : Q.PosDef := hp.inv.smul (by positivity)
  have hA (x : Fin n → ℝ) (hx : x ∈ K) : x ⬝ᵥ (Q *ᵥ x) ≤ 1 := by
    have he : x ⬝ᵥ (M⁻¹ *ᵥ x) ≤ n := detVariation hp x (fun t ht => hmax (show (1-t) • M + t • vecMulVec x x ∈ H from
      (convex_convexHull ℝ _ ) hM (subset_convexHull ℝ _ ⟨x,hx,rfl⟩) (sub_nonneg.mpr ht.2) ht.1 (by ring)))
    simp only [Q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    calc
      _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 1 := inv_mul_cancel₀ hne
  have hQM : Q * M = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    change ((n : ℝ)⁻¹ • M⁻¹) * M = _
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet.ne')]
  let A := CFC.sqrt Q
  have hqnon : 0 ≤ Q := Matrix.nonneg_iff_posSemidef.mpr hQ.posSemidef
  have hAA : A * A = Q := CFC.sqrt_mul_sqrt_self Q hqnon
  have hAU : IsUnit A := by
    have h := hQ.isUnit
    rw [← hAA] at h
    exact isUnit_of_mul_isUnit_left h
  have hsym : Aᵀ = A := by
    have hps := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)
    simpa using hps.isHermitian.eq
  have hcov : (∑ i, w i • vecMulVec (A *ᵥ u i) (A *ᵥ u i)) = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [covPush, hsum, hsym]
    apply (IsUnit.mul_right_inj hAU).mp
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc A A, hAA, hQM, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have hball (x : Fin n → ℝ) (hx : x ∈ K) : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ 1 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, Matrix.mulVec_mulVec, hAA, dotProduct_comm]
    exact hA x hx
  refine ⟨A,hAU,hball,ι,_,u,w,hu,hw,hw1,?_,hcov⟩
  have hwtrace : ∑ i, w i * ((A *ᵥ u i) ⬝ᵥ (A *ᵥ u i)) = 1 := by
    have h := congrArg Matrix.trace hcov
    simpa only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_vecMulVec, smul_eq_mul, Matrix.trace_one, Fintype.card_fin, inv_mul_cancel₀ hne] using h
  intro i
  apply le_antisymm (hball _ (hu i))
  by_contra! hi
  have ht := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (hball _ (hu j)) (hw j).le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hw i)⟩
  simp [hwtrace, hw1] at ht

theorem shift {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.PosDef) {d : ℝ} (hd : 0 ≤ d) :
    let B := A + d • (1 : Matrix k k ℝ)
    B.PosDef ∧ (B⁻¹).trace + d * (B⁻¹ * B⁻¹).trace ≤ A⁻¹.trace := by
  dsimp
  let B := A + d • (1 : Matrix k k ℝ)
  have hB : B.PosDef := hA.add_posSemidef (Matrix.PosSemidef.one.smul hd)
  refine ⟨hB, ?_⟩
  change B⁻¹.trace + d * (B⁻¹ * B⁻¹).trace ≤ A⁻¹.trace
  have ha := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hb := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hdAB : B - A = d • 1 := by dsimp [B]; abel
  have hdiff : A⁻¹ - B⁻¹ = d • (A⁻¹ * B⁻¹) := calc
    _ = A⁻¹ * (B - A) * B⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc A⁻¹ B, Matrix.mul_nonsing_inv _ hb, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ ha, Matrix.one_mul]
    _ = _ := by rw [hdAB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hcomm : B⁻¹ * A⁻¹ = A⁻¹ * B⁻¹ := by
    have h' : A⁻¹ - B⁻¹ = d • (B⁻¹ * A⁻¹) := calc
      _ = B⁻¹ * (B - A) * A⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hb, Matrix.one_mul, Matrix.mul_assoc B⁻¹ A,
          Matrix.mul_nonsing_inv _ ha, Matrix.mul_one]
      _ = _ := by rw [hdAB, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    by_cases hd0 : d = 0
    · simp [B, hd0]
    · exact smul_right_injective _ hd0 (h'.symm.trans hdiff)
  have hpos : (B⁻¹ * A⁻¹ * B⁻¹).PosSemidef := by
    have hp := hA.inv.posSemidef.conjTranspose_mul_mul_same (B⁻¹)
    rwa [hB.inv.isHermitian.eq] at hp
  have hh : A⁻¹ - B⁻¹ - d • (B⁻¹ * B⁻¹) = (d*d) • (B⁻¹ * A⁻¹ * B⁻¹) := calc
    _ = d • ((A⁻¹ - B⁻¹) * B⁻¹) := by rw [Matrix.sub_mul, smul_sub, ← hdiff]
    _ = _ := by rw [hdiff, ← hcomm, Matrix.smul_mul, smul_smul]
  have ht := congrArg Matrix.trace hh
  simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at ht
  nlinarith [hpos.trace_nonneg]

set_option maxHeartbeats 1500000 in
theorem schur {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℝ}
    (hA : A.PosDef) (x : k → ℝ) (c : ℝ) (hs : 0 < c - x ⬝ᵥ (A⁻¹ *ᵥ x)) :
    let B := Matrix.fromBlocks A (replicateCol Unit x) (replicateRow Unit x) (c • (1 : Matrix Unit Unit ℝ))
    B.PosDef ∧ B⁻¹.trace = A⁻¹.trace + (1 + x ⬝ᵥ ((A⁻¹ * A⁻¹) *ᵥ x)) / (c - x ⬝ᵥ (A⁻¹ *ᵥ x)) := by
  let a := replicateCol Unit x
  let b := replicateRow Unit x
  let D : Matrix Unit Unit ℝ := c • 1
  let s := c - x ⬝ᵥ (A⁻¹ *ᵥ x)
  let B := fromBlocks A a b D
  have hab : aᴴ = b := by ext i j; simp [a,b]
  letI := hA.isUnit.invertible
  have hentry (N : Matrix k k ℝ) : (b * N * a) () () = x ⬝ᵥ (N *ᵥ x) := by
    rw [Matrix.mul_assoc]
    rfl
  have hS : D - b * A⁻¹ * a = s • 1 := by
    ext i j
    cases i; cases j
    simp [D,s,hentry]
  have hSp : (D - b * A⁻¹ * a).PosDef := by
    rw [hS]
    exact Matrix.PosDef.one.smul hs
  have hBp : B.PosDef := by
    have h1 : B.PosSemidef := by
      have h0 := (hA.fromBlocks₁₁ a D)
      rw [hab] at h0
      exact h0.mpr hSp.posSemidef
    apply h1.posDef_iff_isUnit.mpr
    apply Matrix.isUnit_fromBlocks_iff_of_invertible₁₁.mpr
    simpa only [Matrix.invOf_eq_nonsing_inv] using hSp.isUnit
  letI := hBp.isUnit.invertible
  have hSp' : IsUnit (D - b * ⅟ A * a) := by
    simpa only [Matrix.invOf_eq_nonsing_inv] using hSp.isUnit
  letI := hSp'.invertible
  have hInv := Matrix.invOf_fromBlocks₁₁_eq A a b D
  simp only [Matrix.invOf_eq_nonsing_inv, hS] at hInv
  have hSi : (s • (1 : Matrix Unit Unit ℝ))⁻¹ = s⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hSi] at hInv
  change B.PosDef ∧ B⁻¹.trace = _
  refine ⟨hBp, ?_⟩
  change (fromBlocks A a b D)⁻¹.trace = _
  rw [hInv]
  have ht : (A⁻¹ * a * (s⁻¹ • (1 : Matrix Unit Unit ℝ)) * b * A⁻¹).trace = s⁻¹ * (x ⬝ᵥ ((A⁻¹ * A⁻¹) *ᵥ x)) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    rw [Matrix.trace_mul_comm (A⁻¹ * a * b) A⁻¹, ← Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹ A⁻¹, Matrix.trace_mul_comm _ b]
    have hh : (b * ((A⁻¹ * A⁻¹) * a)).trace = x ⬝ᵥ ((A⁻¹ * A⁻¹) *ᵥ x) := by
      rw [← Matrix.mul_assoc]
      simpa only [Matrix.trace, Matrix.diag, Fintype.sum_unique] using hentry (A⁻¹ * A⁻¹)
    rw [hh]
  have hTrace (P : Matrix k k ℝ) (Q : Matrix k Unit ℝ) (R : Matrix Unit k ℝ) (S : Matrix Unit Unit ℝ) :
      (fromBlocks P Q R S).trace = P.trace + S.trace := by
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [hTrace, Matrix.trace_add, ht, Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_unit, Nat.cast_one, smul_eq_mul, mul_one, div_eq_mul_inv, s]
  ring

theorem barrierNumbers (n k : ℝ) (hn : 0 < n) (hk : 0 ≤ k) (hk' : k ≤ n/2)
    (b : ℝ) (hb0 : 0 ≤ b) (hb : b ≤ (3/4 - k/n)/256)
    (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : u + (1/(256*n))*v ≤ 8*k+64*k^2/n) :
    let s := 1 - b - (k+b*u)/n
    let L := 8*(k+1)+64*(k+1)^2/n-u
    0 ≤ L ∧ s * L > 1 + (u+b*v)/n := by
  let t := k/n
  let D := v/n
  let U := u/n
  have ht : 0 ≤ t := div_nonneg hk hn.le
  have ht' : t ≤ 1/2 := (div_le_iff₀ hn).mpr (by linarith)
  have hU : 0 ≤ U := div_nonneg hu hn.le
  have hD : 0 ≤ D := div_nonneg hv hn.le
  have hUF : U ≤ 8*t+64*t^2 := by
    have h0 : u ≤ 8*k+64*k^2/n := by linarith [mul_nonneg (show 0 ≤ 1/(256*n) by positivity) hv]
    dsimp [U,t]
    have hh := div_le_div_of_nonneg_right h0 hn.le
    convert hh using 1 <;> first | rfl | (field_simp <;> ring)
  have hts : t^2 ≤ t/2 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  have hUb : U ≤ 20 := by linarith
  have hb' : b ≤ 3/1024 := by linarith
  let s := 1 - b - (k+b*u)/n
  let L := 8*(k+1)+64*(k+1)^2/n-u
  have hs : 15/16 - t ≤ s := by
    have q : b*U ≤ (3/1024)*20 := mul_le_mul hb' hUb hU (by norm_num)
    dsimp [s]
    rw [add_div, mul_div_assoc]
    change 15/16 - t ≤ 1-b-(t+b*U)
    linarith
  have hs' : 0 ≤ s := by linarith
  have hL : 8+128*t+D/256 ≤ L := by
    have eq : (1/(256*n))*v = D/256 := by dsimp [D]; field_simp <;> ring
    have eq' : 64*(k+1)^2/n-64*k^2/n = 128*t+64/n := by dsimp [t]; field_simp <;> ring
    dsimp [L]
    linarith [show 0 ≤ 64/n by positivity]
  have hL' : 0 ≤ L := by linarith
  refine ⟨hL', ?_⟩
  change s*L > 1+(u+b*v)/n
  rw [add_div, mul_div_assoc]
  change s*L > 1+(U+b*D)
  have hB : b ≤ (15/16-t)/256 := by linarith
  have hAux : 1+U < (15/16-t)*(8+128*t) := by nlinarith
  have hAux' : b*D ≤ (15/16-t)*(D/256) := by
    nlinarith [mul_le_mul_of_nonneg_right hB hD]
  have hBig := mul_le_mul hs hL (by positivity : 0 ≤ 8+128*t+D/256) hs'
  nlinarith

set_option maxHeartbeats 2000000 in
theorem selectStep {ι : Type*} [Fintype ι] {n : ℕ}
    (u : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hcov : (∑ i, w i • vecMulVec (u i) (u i)) = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
    {k : Type*} [Fintype k] [DecidableEq k] (d : k → ι) (b F : ℝ)
    (hB : ((Matrix.of (u ∘ d)) * (Matrix.of (u ∘ d))ᵀ - b • (1 : Matrix k k ℝ)).PosDef)
    (hnum : let B := (Matrix.of (u ∘ d)) * (Matrix.of (u ∘ d))ᵀ - b • (1 : Matrix k k ℝ)
            let L := F - B⁻¹.trace
            0 ≤ L ∧ (1-b-(Fintype.card k+b*B⁻¹.trace)/n)*L > 1+(B⁻¹.trace+b*(B⁻¹*B⁻¹).trace)/n) :
    ∃ i : ι, let U := Matrix.of (u ∘ Sum.elim d (fun _ : Unit => i))
            let C := U * Uᵀ - b • (1 : Matrix (k ⊕ Unit) (k ⊕ Unit) ℝ)
            C.PosDef ∧ C⁻¹.trace ≤ F := by
  let W : Matrix k (Fin n) ℝ := Matrix.of (u ∘ d)
  let G := W * Wᵀ
  let B := G - b • (1 : Matrix k k ℝ)
  let z := fun i => W *ᵥ u i
  have hpush : (∑ i, w i • vecMulVec (z i) (z i)) = (n : ℝ)⁻¹ • G := by
    change (∑ i, w i • vecMulVec (W *ᵥ u i) (W *ᵥ u i)) = _
    rw [covPush, hcov, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  let p := fun i => z i ⬝ᵥ (B⁻¹ *ᵥ z i)
  let q := fun i => z i ⬝ᵥ ((B⁻¹ * B⁻¹) *ᵥ z i)
  have hB' : B.PosDef := hB
  have hbD := (Matrix.isUnit_iff_isUnit_det _).mp hB'.isUnit
  have hG : G = B + b • (1 : Matrix k k ℝ) := by dsimp [B]; abel
  have hBG : B⁻¹ * G = (1 : Matrix k k ℝ) + b • B⁻¹ := by
    rw [hG, Matrix.mul_add, Matrix.nonsing_inv_mul _ hbD, Matrix.mul_smul, Matrix.mul_one]
  have hp : ∑ i, w i*p i = (Fintype.card k+b*B⁻¹.trace)/n := by
    change (∑ i, w i*(z i ⬝ᵥ (B⁻¹ *ᵥ z i))) = _
    rw [covTrace, hpush, Matrix.mul_smul, hBG]
    simp [div_eq_mul_inv, mul_comm, mul_add] <;> ring
  have hq : ∑ i, w i*q i = (B⁻¹.trace+b*(B⁻¹*B⁻¹).trace)/n := by
    change (∑ i, w i*(z i ⬝ᵥ ((B⁻¹ * B⁻¹) *ᵥ z i))) = _
    rw [covTrace, hpush, Matrix.mul_smul, Matrix.mul_assoc, hBG, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    simp [div_eq_mul_inv, mul_comm, mul_add] <;> ring
  let L := F - B⁻¹.trace
  let s := fun i => 1-b-p i
  have hnum' : 0 ≤ L ∧ (1-b-(Fintype.card k+b*B⁻¹.trace)/n)*L > 1+(B⁻¹.trace+b*(B⁻¹*B⁻¹).trace)/n := hnum
  have hsum : ∑ i, w i * (s i*L-(1+q i)) > 0 := by
    simp only [s, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_add,
      Finset.sum_add_distrib, mul_one, hw1, one_mul, hp, hq, sub_pos]
    exact hnum'.2
  have hex : ∃ i, 1 + q i < s i * L := by
    by_contra! hneg
    exact hsum.not_ge (Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hw i) (sub_nonpos.mpr (hneg i))))
  obtain ⟨i, hi⟩ := hex
  have hq0 : 0 ≤ q i := by
    have hps := Matrix.posSemidef_conjTranspose_mul_self B⁻¹
    rw [hB'.inv.isHermitian.eq] at hps
    simpa [q] using hps.dotProduct_mulVec_nonneg (z i)
  have hs : 0 < s i := by
    by_contra! hh
    linarith [mul_nonpos_of_nonpos_of_nonneg hh hnum'.1]
  have h := schur hB' (z i) (1-b) hs
  refine ⟨i, ?_⟩
  let U : Matrix (k ⊕ Unit) (Fin n) ℝ := Matrix.of (u ∘ Sum.elim d fun _ : Unit => i)
  have hsame : U * Uᵀ - b • (1 : Matrix (k ⊕ Unit) (k ⊕ Unit) ℝ) =
      fromBlocks B (replicateCol Unit (z i)) (replicateRow Unit (z i)) ((1-b) • (1 : Matrix Unit Unit ℝ)) := by
    ext j l
    cases j with
    | inl j =>
      cases l with
      | inl l => simp [U, B, G, W, Matrix.mul_apply, Matrix.one_apply]
      | inr l => simp [U, z, W, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    | inr j =>
      cases l with
      | inl l => simp [U, z, W, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      | inr l =>
        cases j; cases l
        have hunit := hu i
        change (∑ j, u i j * u i j) = 1 at hunit
        simp [U, Matrix.mul_apply, hunit]
  change (U * Uᵀ - b • (1 : Matrix (k ⊕ Unit) (k ⊕ Unit) ℝ)).PosDef ∧ _
  rw [hsame]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  have hh : (1+q i)/s i < L := (div_lt_iff₀ hs).mpr (by simpa [mul_comm] using hi)
  change B⁻¹.trace + (1+q i)/s i ≤ F
  dsimp [L] at hh
  linarith

set_option maxHeartbeats 2000000 in
theorem frameSelect {ι : Type} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (u : ι → Fin n → ℝ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hcov : (∑ i, w i • vecMulVec (u i) (u i)) = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    ∃ f : Fin (n-n/2) → ι, ∀ a : Fin (n-n/2) → ℝ,
      (∑ i, a i^2) ≤ 4096 * ((∑ i, a i • u (f i)) ⬝ᵥ (∑ i, a i • u (f i))) := by
  by_cases hn1 : n = 1
  · subst n
    have hex : Nonempty ι := by
      by_contra! h
      letI : IsEmpty ι := h
      simp at hw1
    let i := Classical.choice hex
    refine ⟨fun _ => i, ?_⟩
    intro a
    simp only [Nat.reduceDiv, Nat.sub_zero, Fin.sum_univ_one, dotProduct_smul, smul_dotProduct, smul_eq_mul, hu, mul_one]
    nlinarith [sq_nonneg (a 0)]
  have hn2 : 2 ≤ n := by omega
  have hnR : 0 < (n : ℝ) := by positivity
  let b (l : ℕ) := (3/4-(l : ℝ)/n)/256
  let F (l : ℕ) := 8*(l : ℝ)+64*(l : ℝ)^2/n
  have hb (l : ℕ) (hl : l ≤ n-n/2) : (1:ℝ)/4096 ≤ b l := by
    have hl' : 3*l ≤ 2*n := by omega
    have hn0 : (3:ℝ)*l ≤ 2*n := by exact_mod_cast hl'
    have hh : (l : ℝ)/n ≤ 2/3 := (div_le_iff₀ hnR).mpr (by linarith)
    dsimp [b]
    linarith
  have hsel (l : ℕ) (hl : l ≤ n-n/2) : ∃ (k : Type) (_ : Fintype k) (_ : DecidableEq k) (d : k → ι),
    Fintype.card k = l ∧
    let B := (Matrix.of (u ∘ d)) * (Matrix.of (u ∘ d))ᵀ - b l • (1 : Matrix k k ℝ)
    B.PosDef ∧ B⁻¹.trace ≤ F l := by
    induction l with
    | zero =>
      refine ⟨Empty, inferInstance, inferInstance, Empty.elim, by simp, ?_, ?_⟩
      · exact posDef_iff_dotProduct_mulVec.mpr ⟨by ext i; exact i.elim, fun {x} hx => (hx (Subsingleton.elim _ _)).elim⟩
      · simp [trace, F]
    | succ l ih =>
      obtain ⟨k, _, _, d, hk, hB, htr⟩ := ih (by omega)
      let G : Matrix k k ℝ := Matrix.of (u ∘ d) * (Matrix.of (u ∘ d))ᵀ
      let A := G - b l • (1 : Matrix k k ℝ)
      let B := G - b (l+1) • (1 : Matrix k k ℝ)
      let δ : ℝ := 1/(256*n)
      have hδ : 0 ≤ δ := by positivity
      have hd : b l - b (l+1) = δ := by dsimp [b,δ]; push_cast; field_simp <;> ring
      have hAB : A + δ • (1 : Matrix k k ℝ) = B := by
        rw [← hd, sub_smul]; dsimp [A,B]; abel
      have hs := shift (show A.PosDef from hB) hδ
      dsimp only at hs
      rw [hAB] at hs
      have htrB : B⁻¹.trace + δ * (B⁻¹ * B⁻¹).trace ≤ F l := hs.2.trans htr
      have hv : 0 ≤ (B⁻¹ * B⁻¹).trace := by
        have h := Matrix.posSemidef_conjTranspose_mul_self B⁻¹
        rw [hs.1.inv.isHermitian.eq] at h
        exact h.trace_nonneg
      have hbl : b (l+1) ≤ (3/4-(l : ℝ)/n)/256 := by
        change b (l+1) ≤ b l
        linarith
      have hcl : (l : ℝ) ≤ n/2 := by
        have : 2*l ≤ n := by omega
        have : (2 : ℝ)*l ≤ n := by exact_mod_cast this
        linarith
      have hnum := barrierNumbers n l hnR (Nat.cast_nonneg _) hcl (b (l+1)) (by linarith [hb (l+1) hl]) hbl
        B⁻¹.trace (B⁻¹*B⁻¹).trace hs.1.inv.posSemidef.trace_nonneg hv htrB
      have hf : F (l+1) = 8*((l : ℝ)+1)+64*((l : ℝ)+1)^2/n := by simp [F]
      obtain ⟨i, hi⟩ := selectStep u w hw hw1 hu hcov d (b (l+1)) (F (l+1)) hs.1 (by rw [hk, hf]; exact hnum)
      exact ⟨k ⊕ Unit, inferInstance, inferInstance, Sum.elim d (fun _ => i), by simp [hk], hi⟩
  obtain ⟨k, _, _, d, hk, hpd, _⟩ := hsel (n-n/2) le_rfl
  let f : Fin (n-n/2) ≃ k := (finCongr hk.symm).trans (Fintype.equivFin k).symm
  refine ⟨d ∘ f, ?_⟩
  intro a
  let c := a ∘ f.symm
  have hA : (∑ i, a i^2) = ∑ i : k, c i^2 := (f.symm.sum_comp (fun i => a i^2)).symm
  have hC : (∑ i, a i • u ((d ∘ f) i)) = ∑ i : k, c i • u (d i) := by
    simpa [c, Function.comp_def] using (f.symm.sum_comp (fun i => a i • u ((d ∘ f) i))).symm
  rw [hA,hC]
  let W : Matrix k (Fin n) ℝ := Matrix.of (u ∘ d)
  have hpd' : (W * Wᵀ - b (n-n/2) • (1 : Matrix k k ℝ)).PosDef := hpd
  have hq := hpd'.posSemidef.dotProduct_mulVec_nonneg c
  have he : (Wᵀ *ᵥ c) = ∑ i : k, c i • u (d i) := by
    ext j
    simp [W, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hqq : c ⬝ᵥ ((W * Wᵀ) *ᵥ c) = (∑ i : k, c i • u (d i)) ⬝ᵥ (∑ i : k, c i • u (d i)) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose, he]
  change 0 ≤ c ⬝ᵥ ((W * Wᵀ - b (n-n/2) • (1 : Matrix k k ℝ)) *ᵥ c) at hq
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hqq] at hq
  have hc : c ⬝ᵥ c = ∑ i, c i^2 := by simp [dotProduct,pow_two]
  rw [hc] at hq
  have hnon : 0 ≤ ∑ i : k, c i^2 := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
  have h := (mul_le_mul_of_nonneg_right (hb (n-n/2) le_rfl) hnon).trans (sub_nonneg.mp hq)
  linarith only [h]

theorem normSq (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ‖v‖^2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl (fun _ _ => by simp [Real.norm_eq_abs, pow_two])

theorem reconstruct {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (u : ι → Fin n → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hcov : (∑ i, w i • vecMulVec (u i) (u i)) = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hu : ∀ i, ‖e.symm (WithLp.toLp 2 (u i))‖ ≤ 1) :
    ∀ x, ‖e.symm x‖ ≤ Real.sqrt n * ‖x‖ := by
  intro x
  have hne : (n : ℝ) ≠ 0 := by positivity
  let D := fun i => u i ⬝ᵥ x.ofLp
  let g := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ x.ofLp) hcov
  change (∑ i, w i • vecMulVec (u i) (u i)) *ᵥ x.ofLp = ((n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp at hh
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
    Matrix.one_mulVec, smul_smul] at hh
  have hh' : (∑ i, (w i * D i) • WithLp.toLp 2 (u i)) = (n : ℝ)⁻¹ • x := by
    apply g.injective
    simp only [map_sum, map_smul]
    exact hh
  have hh'' := congrArg (fun v : EuclideanSpace ℝ (Fin n) => (n : ℝ) • e.symm v) hh'
  have heq : e.symm x = (n : ℝ) • ∑ i, (w i * D i) • e.symm (WithLp.toLp 2 (u i)) := by
    simpa only [map_sum, map_smul, smul_smul, mul_inv_cancel₀ hne, one_smul] using hh''.symm
  have hDs : (∑ i, w i * (D i)^2) = (n : ℝ)⁻¹ * ‖x‖^2 := by
    have h0 := congrArg (fun y : Fin n → ℝ => x.ofLp ⬝ᵥ y) hh
    change x.ofLp ⬝ᵥ (∑ i, (w i*D i) • u i) = x.ofLp ⬝ᵥ ((n : ℝ)⁻¹ • x.ofLp) at h0
    simpa only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_comm x.ofLp (u _), mul_assoc,
      pow_two, ← normSq, D] using h0
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i) * |D i|)
  simp only [mul_pow, Real.sq_sqrt (hw _), sq_abs, hDs, hw1, Real.sqrt_one, one_mul,
    ← mul_assoc, Real.mul_self_sqrt (hw _)] at hcs
  have hnorm : ‖∑ i, (w i * D i) • e.symm (WithLp.toLp 2 (u i))‖ ≤ ∑ i, w i * |D i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw i)]
    simpa using mul_le_mul_of_nonneg_left (hu i) (mul_nonneg (hw i) (abs_nonneg (D i)))
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  calc
    _ ≤ (n : ℝ) * Real.sqrt ((n : ℝ)⁻¹ * ‖x‖^2) := mul_le_mul_of_nonneg_left (hnorm.trans hcs) (Nat.cast_nonneg n)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_inv, ← mul_assoc]
      have h := Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity)
      have hh : (n : ℝ) * (Real.sqrt n)⁻¹ = Real.sqrt n := by
        apply (mul_inv_eq_iff_eq_mul₀ (show Real.sqrt n ≠ 0 by positivity)).mpr
        nlinarith
      rw [hh]

set_option maxHeartbeats 2000000 in
theorem mixed (n : ℕ) (hn : 0 < n) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hX : Module.finrank ℝ X = n) (e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (he : ∀ x, ‖e x‖ ≤ ‖x‖) (he' : ∀ x, ‖e.symm x‖ ≤ Real.sqrt n * ‖x‖)
    (v : Fin (n - n/2) → EuclideanSpace ℝ (Fin n)) (hv : ∀ i, ‖e.symm (v i)‖ ≤ 1)
    (hl : ∀ a : Fin (n - n/2) → ℝ, (∑ i, a i ^ 2) ≤ 4096 * ‖∑ i, a i • v i‖ ^ 2) :
    ∃ T : X ≃L[ℝ] ComparisonSpace n, ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ ≤ 128 * Real.sqrt n := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let V := Submodule.span ℝ (Set.range v)
  have hvli : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have hh := hl a
    rw [ha, norm_zero] at hh
    have hi := Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith
  have hdim : Module.finrank ℝ Vᗮ = n/2 := by
    have h := V.finrank_add_finrank_orthogonal
    have hV : Module.finrank ℝ V = n - n/2 := by simp [V, finrank_span_eq_card hvli]
    rw [hV, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).finrank_eq] at h
    simp at h
    omega
  let J : EuclideanSpace ℝ (Fin (n/2)) ≃ₗᵢ[ℝ] Vᗮ := ((stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hdim)).repr.symm
  let L : PiLp 1 (fun _ : Fin (n-n/2) => ℝ) →ₗ[ℝ] E :=
    { toFun := fun a => ∑ i, a.ofLp i • v i
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by intro c a; simp [mul_smul, Finset.smul_sum] }
  let R : EuclideanSpace ℝ (Fin (n/2)) →ₗ[ℝ] E := (Real.sqrt n)⁻¹ • (Vᗮ.subtype.comp J.toLinearEquiv.toLinearMap)
  let S : ComparisonSpace n →ₗ[ℝ] E := R.coprod L
  let F : ComparisonSpace n →ₗ[ℝ] X := e.symm.toLinearMap.comp S
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hRn (a) : ‖R a‖ = (Real.sqrt n)⁻¹ * ‖a‖ := by
    change ‖(Real.sqrt n)⁻¹ • ((J a : Vᗮ) : E)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change _ * ‖J a‖ = _
    rw [J.norm_map]
  have hup (q : ComparisonSpace n) : ‖F q‖ ≤ 2 * ‖q‖ := by
    change ‖e.symm (R q.1 + L q.2)‖ ≤ _
    have hA := he' (R q.1)
    rw [hRn, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at hA
    have hB : ‖e.symm (L q.2)‖ ≤ ‖q.2‖ := by
      change ‖e.symm (∑ i, q.2.ofLp i • v i)‖ ≤ _
      rw [map_sum, PiLp.norm_eq_of_L1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, norm_smul]
      simpa using mul_le_mul_of_nonneg_left (hv i) (norm_nonneg (q.2.ofLp i))
    rw [map_add]
    exact (norm_add_le _ _).trans (by
      change _ ≤ 2 * max ‖q.1‖ ‖q.2‖
      linarith [le_max_left ‖q.1‖ ‖q.2‖, le_max_right ‖q.1‖ ‖q.2‖])
  have hlow (q : ComparisonSpace n) : ‖q‖ ≤ (64*Real.sqrt n) * ‖F q‖ := by
    have horth : inner ℝ (L q.2) (R q.1) = 0 := by
      have hmem : L q.2 ∈ V := by
        change (∑ i, q.2.ofLp i • v i) ∈ V
        exact V.sum_mem fun i _ => V.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
      have hmem' : R q.1 ∈ Vᗮ := Vᗮ.smul_mem _ (J q.1).property
      exact hmem' _ hmem
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (L q.2) (R q.1) horth
    rw [add_comm (L q.2) (R q.1)] at hsq
    have h₁ : ‖R q.1‖ ≤ ‖S q‖ := by
      change _ ≤ ‖R q.1 + L q.2‖
      nlinarith [norm_nonneg (R q.1), norm_nonneg (R q.1 + L q.2), sq_nonneg ‖L q.2‖]
    have h₂ : ‖L q.2‖ ≤ ‖S q‖ := by
      change _ ≤ ‖R q.1 + L q.2‖
      nlinarith [norm_nonneg (L q.2), norm_nonneg (R q.1 + L q.2), sq_nonneg ‖R q.1‖]
    have hS : ‖S q‖ ≤ ‖F q‖ := by
      change ‖S q‖ ≤ ‖e.symm (S q)‖
      simpa only [e.apply_symm_apply] using (he (e.symm (S q)))
    change max ‖q.1‖ ‖q.2‖ ≤ _
    apply max_le
    · rw [hRn, inv_mul_eq_div] at h₁
      have hh := (div_le_iff₀ hs0).mp (h₁.trans hS)
      nlinarith [mul_nonneg hs0.le (norm_nonneg (F q))]
    · rw [PiLp.norm_eq_of_L1]
      have hls := hl q.2.ofLp
      change (∑ i, q.2.ofLp i ^ 2) ≤ 4096 * ‖L q.2‖ ^ 2 at hls
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (n-n/2))) (fun i => ‖q.2.ofLp i‖) (fun _ => 1)
      simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, Real.norm_eq_abs,
        sq_abs] at hcs
      have hrs : Real.sqrt (∑ i, q.2.ofLp i ^ 2) ≤ 64 * ‖L q.2‖ := by
        have hr := Real.sqrt_le_sqrt hls
        rw [show (4096 : ℝ) * ‖L q.2‖ ^ 2 = (64 * ‖L q.2‖)^2 by ring, Real.sqrt_sq (by positivity)] at hr
        exact hr
      have hdim' : Real.sqrt (↑(n-n/2)) ≤ Real.sqrt n := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.sub_le n (n/2)
      simp only [Real.norm_eq_abs]
      calc
        _ ≤ _ := hcs
        _ ≤ (64 * ‖L q.2‖) * Real.sqrt n := mul_le_mul hrs hdim' (Real.sqrt_nonneg _) (by positivity)
        _ ≤ _ := by rw [mul_right_comm]; gcongr; exact h₂.trans hS
  have hi : Function.Injective F := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro q hq
    have h := hlow q
    rwa [hq, norm_zero, mul_zero, norm_le_zero_iff] at h
  have hdim' : Module.finrank ℝ (ComparisonSpace n) = Module.finrank ℝ X := by
    rw [hX]
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin (n/2)) × PiLp 1 (fun _ : Fin (n-n/2) => ℝ)) = n
    rw [Module.finrank_prod, (WithLp.linearEquiv 2 ℝ (Fin (n/2) → ℝ)).finrank_eq, (WithLp.linearEquiv 1 ℝ _).finrank_eq]
    simp
    omega
  let I : ComparisonSpace n ≃L[ℝ] X := (F.linearEquivOfInjective hi hdim').toContinuousLinearEquiv
  refine ⟨I.symm, ?_⟩
  have hI : ‖I.toContinuousLinearMap‖ ≤ 2 := I.toContinuousLinearMap.opNorm_le_bound (by norm_num) hup
  have hT (q) : I q = F q := rfl
  have hI' : ‖I.symm.toContinuousLinearMap‖ ≤ 64*Real.sqrt n := by
    apply I.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro x
    change ‖I.symm x‖ ≤ _
    simpa only [← hT, I.apply_symm_apply] using hlow (I.symm x)
  calc
    _ ≤ (64*Real.sqrt n)*2 := mul_le_mul hI' hI (norm_nonneg _) (by positivity)
    _ = _ := by ring

end OMA.Mixed

set_option maxHeartbeats 2500000 in
theorem OMA.solution : type_of% @OMA.S_mo_376590.main := by
  classical
  use 128
  refine ⟨by norm_num, ?_⟩
  intro n hn X _ _ _ hX
  let g : X ≃L[ℝ] (Fin n → ℝ) := (Module.finBasisOfFinrankEq ℝ X hX).equivFun.toContinuousLinearEquiv
  let K := g '' Metric.closedBall (0 : X) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image g.continuous
  let p := ‖g.symm.toContinuousLinearMap‖
  let r : ℝ := (p+1)⁻¹
  have hp : 0 ≤ p := norm_nonneg _
  have hr : 0 < r := by dsimp [r]; positivity
  have hax (i : Fin n) : r • Pi.single i (1 : ℝ) ∈ K := by
    refine ⟨g.symm (r • Pi.single i 1), ?_, g.apply_symm_apply _⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (g.symm.toContinuousLinearMap.le_opNorm (r • Pi.single i 1)).trans ?_
    rw [norm_smul, Pi.norm_single, norm_one, Real.norm_eq_abs, abs_of_pos hr, mul_one]
    change p*(p+1)⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨A,hA,hball,ι,_,u,w,hu,hw,hw1,hunit,hcov⟩ := Mixed.covPosition hn K hK (Mixed.unitAxes hn K r hr hax)
  let a : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := A.mulVecLin.linearEquivOfInjective (Matrix.mulVec_injective_of_isUnit hA) rfl
  let e : X ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (g.toLinearEquiv.trans a).trans (WithLp.linearEquiv 2 ℝ _).symm
  let U := fun i : ι => A *ᵥ u i
  have he (x : X) : ‖e x‖ ≤ ‖x‖ := by
    by_cases hx : x=0
    · simp [hx]
    have hxp := norm_pos_iff.mpr hx
    have hm : g (‖x‖⁻¹ • x) ∈ K := by
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hxp.ne']
    have hb := hball _ hm
    have hnorm : ‖e (‖x‖⁻¹ • x)‖ ≤ 1 := by
      have h := Mixed.normSq n (e (‖x‖⁻¹ • x))
      have hb' : ‖e (‖x‖⁻¹ • x)‖^2 ≤ 1 := h.trans_le hb
      nlinarith [norm_nonneg (e (‖x‖⁻¹ • x))]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_eq_div] at hnorm
    simpa using (div_le_iff₀ hxp).mp hnorm
  have hU (i : ι) : ‖e.symm (WithLp.toLp 2 (U i))‖ ≤ 1 := by
    obtain ⟨x,hx,hxx⟩ := hu i
    have hx' : e x = WithLp.toLp 2 (U i) := by
      change WithLp.toLp 2 (A *ᵥ g x) = _
      rw [hxx]
    rw [← hx', e.symm_apply_apply]
    simpa [Metric.mem_closedBall] using hx
  have he' := Mixed.reconstruct hn e U w (fun i => (hw i).le) hw1 hcov hU
  obtain ⟨f,hf⟩ := Mixed.frameSelect hn U w (fun i => (hw i).le) hw1 hunit hcov
  let v := fun i => WithLp.toLp 2 (U (f i))
  refine Mixed.mixed n hn X hX e he he' v (fun i => hU (f i)) ?_
  intro c
  rw [Mixed.normSq]
  have hsum : (∑ i, c i • v i).ofLp = ∑ i, c i • U (f i) := by
    change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (∑ i, c i • v i) = _
    rw [map_sum]
    simp only [map_smul] <;> rfl
  rw [hsum]
  exact hf c
