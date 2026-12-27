import OMAStatements.S_mo_270723

namespace OMA.S_mo_270723.Proof

open scoped MeasureTheory Topology Pointwise
open MeasureTheory

section Section1

variable {p : ℕ} [Fact p.Prime]

lemma padic_p_ne_zero : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

lemma padic_p_pos_real : (0 : ℝ) < (p : ℝ) :=
  Nat.cast_pos.mpr (Fact.out : p.Prime).pos

lemma padic_p_gt_one_real : (1 : ℝ) < (p : ℝ) :=
  Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt

lemma padic_norm_p : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [Padic.norm_p]

lemma padic_norm_zpow_p (m : ℤ) : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-m) := by
  rw [norm_zpow, padic_norm_p, inv_zpow, ← zpow_neg]

lemma padic_valuation_nonneg_of_norm_le_one {x : ℚ_[p]} (hx : x ≠ 0) (h : ‖x‖ ≤ 1) :
    0 ≤ x.valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation hx] at h
  have h1 : (p : ℝ) ^ (-x.valuation) ≤ (p : ℝ) ^ (0 : ℤ) := by simpa using h
  have h2 : -x.valuation ≤ 0 := (zpow_le_zpow_iff_right₀ (padic_p_gt_one_real (p := p))).mp h1
  omega

lemma padic_norm_le_one_of_valuation_nonneg {x : ℚ_[p]} (h : 0 ≤ x.valuation) :
    ‖x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Padic.norm_eq_zpow_neg_valuation hx]
    have h1 : -x.valuation ≤ (0 : ℤ) := by omega
    calc (p : ℝ) ^ (-x.valuation) ≤ (p : ℝ) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ (le_of_lt (padic_p_gt_one_real (p := p))) h1
      _ = 1 := zpow_zero _

lemma padic_valuation_eq_zero_iff_norm_eq_one {x : ℚ_[p]} (hx : x ≠ 0) :
    x.valuation = 0 ↔ ‖x‖ = 1 := by
  rw [Padic.norm_eq_zpow_neg_valuation hx]
  constructor
  · intro h; simp [h]
  · intro h
    have h1 : (p : ℝ) ^ (-x.valuation) = (p : ℝ) ^ (0 : ℤ) := by simpa using h
    have h2 : -x.valuation = 0 :=
      (zpow_right_injective₀ (padic_p_pos_real (p := p)) (ne_of_gt (padic_p_gt_one_real (p := p)))) h1
    omega

/-- Elementary upper unipotent matrix `[[1, 1], [0, 1]]` in `GL2 p`. -/
noncomputable def eUpper (p : ℕ) [Fact p.Prime] : GL2 p where
  val := !![1, 1; 0, 1]
  inv := !![1, -1; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Elementary lower unipotent matrix `[[1, 0], [1, 1]]` in `GL2 p`. -/
noncomputable def eLower (p : ℕ) [Fact p.Prime] : GL2 p where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Scalar matrix `c • I` in `GL2 p`. -/
noncomputable def scalarGL2 (c : ℚ_[p]ˣ) : GL2 p where
  val := !![(c : ℚ_[p]), 0; 0, (c : ℚ_[p])]
  inv := !![(c⁻¹ : ℚ_[p]), 0; 0, (c⁻¹ : ℚ_[p])]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma mem_center_GL2_iff (x : GL2 p) :
    x ∈ Subgroup.center (GL2 p) ↔ ∃ c : ℚ_[p]ˣ, x = scalarGL2 c := by
  constructor
  · intro hx
    rw [Subgroup.mem_center_iff] at hx
    have h1 := congrArg (fun u : GL2 p => u.val) (hx (eUpper p))
    have h2 := congrArg (fun u : GL2 p => u.val) (hx (eLower p))
    have h10 : x.val 1 0 = 0 := by
      have := congrFun (congrFun h1 0) 0
      simp [eUpper, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have h0011 : x.val 0 0 = x.val 1 1 := by
      have := congrFun (congrFun h1 0) 1
      simp [eUpper, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination -this
    have h01 : x.val 0 1 = 0 := by
      have := congrFun (congrFun h2 0) 0
      simp [eLower, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have hne : x.val 0 0 ≠ 0 := by
      intro h0
      have hdet : x.val.det ≠ 0 := by
        have hu : IsUnit x.val.det := (Matrix.isUnit_iff_isUnit_det x.val).mp ⟨x, rfl⟩
        exact hu.ne_zero
      rw [Matrix.det_fin_two, h0, h01, h10] at hdet
      simp at hdet
    refine ⟨Units.mk0 (x.val 0 0) hne, ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL2, h01, h10, h0011]
  · rintro ⟨c, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro y
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarGL2, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma isClosed_center_GL2 (p : ℕ) [Fact p.Prime] :
    IsClosed (Subgroup.center (GL2 p) : Set (GL2 p)) := by
  have heq : (Subgroup.center (GL2 p) : Set (GL2 p)) =
      ⋂ y : GL2 p, {x : GL2 p | y * x = x * y} := by
    ext x
    simp [Subgroup.mem_center_iff]
  rw [heq]
  exact isClosed_iInter fun y => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

lemma t2Space_PGL2 (p : ℕ) [Fact p.Prime] : T2Space (PGL2 p) := by
  have h1 : IsClosed ({(1 : PGL2 p)} : Set (PGL2 p)) := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage]
    have hpre : (QuotientGroup.mk : GL2 p → PGL2 p) ⁻¹' {1} =
        (Subgroup.center (GL2 p) : Set (GL2 p)) := by
      ext g
      simp [QuotientGroup.eq_one_iff]
    rw [hpre]
    exact isClosed_center_GL2 p
  have ht1 : T1Space (PGL2 p) := ⟨fun g => by
    have hEq : ({g} : Set (PGL2 p)) = (fun x : PGL2 p => g⁻¹ * x) ⁻¹' {1} := by
      ext x
      simp [eq_comm]
    rw [hEq]
    exact h1.preimage (continuous_const.mul continuous_id)⟩
  exact inferInstance

lemma compactSpace_GL2_padicInt (p : ℕ) [Fact p.Prime] :
    CompactSpace (Matrix.GeneralLinearGroup (Fin 2) ℤ_[p]) := by
  have hind : Topology.IsInducing (Units.embedProduct (Matrix (Fin 2) (Fin 2) ℤ_[p])) :=
    Units.isInducing_embedProduct
  have hcomp_mat : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  have hcomp_mop : CompactSpace (Matrix (Fin 2) (Fin 2) ℤ_[p])ᵐᵒᵖ :=
    Homeomorph.compactSpace (MulOpposite.opHomeomorph (M := Matrix (Fin 2) (Fin 2) ℤ_[p]))
  have hcl : IsClosed (Set.range (Units.embedProduct (Matrix (Fin 2) (Fin 2) ℤ_[p]))) := by
    have hr : Set.range (Units.embedProduct (Matrix (Fin 2) (Fin 2) ℤ_[p])) =
        {q : Matrix (Fin 2) (Fin 2) ℤ_[p] × (Matrix (Fin 2) (Fin 2) ℤ_[p])ᵐᵒᵖ |
          q.1 * q.2.unop = 1 ∧ q.2.unop * q.1 = 1} := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨u, hu⟩
        rw [← hu]
        exact ⟨u.val_inv, u.inv_val⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨a, b.unop, h1, h2⟩, Prod.ext rfl (MulOpposite.op_unop b)⟩
    rw [hr]
    have hunop : Continuous (fun q : Matrix (Fin 2) (Fin 2) ℤ_[p] ×
        (Matrix (Fin 2) (Fin 2) ℤ_[p])ᵐᵒᵖ => q.2.unop) :=
      MulOpposite.continuous_unop.comp continuous_snd
    exact (isClosed_eq (continuous_fst.mul hunop) continuous_const).inter
      (isClosed_eq (hunop.mul continuous_fst) continuous_const)
  rw [← isCompact_univ_iff, hind.isCompact_iff, Set.image_univ]
  exact hcl.isCompact

lemma isCompact_K (p : ℕ) [Fact p.Prime] : IsCompact (K p : Set (PGL2 p)) := by
  have := compactSpace_GL2_padicInt p
  have hcont_mat : Continuous (RingHom.mapMatrix (algebraMap ℤ_[p] ℚ_[p]) :
      Matrix (Fin 2) (Fin 2) ℤ_[p] → Matrix (Fin 2) (Fin 2) ℚ_[p]) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact continuous_subtype_val.comp ((continuous_apply j).comp (continuous_apply i))
  have hcont_gl : Continuous (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) :
      Matrix.GeneralLinearGroup (Fin 2) ℤ_[p] → GL2 p) := by
    rw [(Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) ℚ_[p])).continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · exact hcont_mat.comp (continuous_fst.comp
        (Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) ℤ_[p])).continuous)
    · exact MulOpposite.continuous_op.comp (hcont_mat.comp
        (MulOpposite.continuous_unop.comp (continuous_snd.comp
          (Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) ℤ_[p])).continuous)))
  have hcont : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 2) ℤ_[p] =>
      (QuotientGroup.mk' (Subgroup.center (GL2 p)))
        (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g)) :=
    QuotientGroup.continuous_mk.comp hcont_gl
  have hset : (K p : Set (PGL2 p)) =
      Set.range (fun g : Matrix.GeneralLinearGroup (Fin 2) ℤ_[p] =>
        (QuotientGroup.mk' (Subgroup.center (GL2 p)))
          (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g)) := by
    ext x
    simp [K]
  rw [hset]
  exact isCompact_range hcont

lemma isOpen_K (p : ℕ) [Fact p.Prime] : IsOpen (K p : Set (PGL2 p)) := by
  let U : Set (GL2 p) :=
    Set.range (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) :
      Matrix.GeneralLinearGroup (Fin 2) ℤ_[p] → GL2 p)
  have hU_eq : U = {g : GL2 p |
      (∀ i j, g.val i j ∈ Set.range ((↑) : ℤ_[p] → ℚ_[p])) ∧
      (∀ i j, g.inv i j ∈ Set.range ((↑) : ℤ_[p] → ℚ_[p]))} := by
    ext g
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨fun i j => ⟨u.val i j, rfl⟩, fun i j => ⟨u.inv i j, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      choose a ha using h1
      choose b hb using h2
      let A : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j => a i j
      let B : Matrix (Fin 2) (Fin 2) ℤ_[p] := fun i j => b i j
      have hab : A * B = 1 := by
        ext i j
        apply Subtype.ext
        have := congrFun (congrFun g.val_inv i) j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this ⊢
        change (a i 0 : ℚ_[p]) * (b 0 j : ℚ_[p]) + (a i 1 : ℚ_[p]) * (b 1 j : ℚ_[p]) =
          ((if i = j then (1 : ℤ_[p]) else 0 : ℤ_[p]) : ℚ_[p])
        rw [ha, hb, ha, hb]
        by_cases hij : i = j <;> simp [hij] at this ⊢ <;> exact this
      have hba : B * A = 1 := by
        ext i j
        apply Subtype.ext
        have := congrFun (congrFun g.inv_val i) j
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this ⊢
        change (b i 0 : ℚ_[p]) * (a 0 j : ℚ_[p]) + (b i 1 : ℚ_[p]) * (a 1 j : ℚ_[p]) =
          ((if i = j then (1 : ℤ_[p]) else 0 : ℤ_[p]) : ℚ_[p])
        rw [ha, hb, ha, hb]
        by_cases hij : i = j <;> simp [hij] at this ⊢ <;> exact this
      refine ⟨⟨A, B, hab, hba⟩, ?_⟩
      apply Units.ext
      ext i j
      exact ha i j
  have hU_open : IsOpen U := by
    rw [hU_eq]
    have hrange : IsOpen (Set.range ((↑) : ℤ_[p] → ℚ_[p])) :=
      (PadicInt.isOpenEmbedding_coe (p := p)).isOpen_range
    have hcont_val : ∀ i j, Continuous (fun g : GL2 p => g.val i j) := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp (Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) ℚ_[p])).continuous))
    have hcont_inv : ∀ i j, Continuous (fun g : GL2 p => g.inv i j) := fun i j =>
      (continuous_apply j).comp ((continuous_apply i).comp
        (MulOpposite.continuous_unop.comp (continuous_snd.comp
          (Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) ℚ_[p])).continuous)))
    have h1 : IsOpen {g : GL2 p | ∀ i j, g.val i j ∈ Set.range ((↑) : ℤ_[p] → ℚ_[p])} := by
      have : {g : GL2 p | ∀ i j, g.val i j ∈ Set.range ((↑) : ℤ_[p] → ℚ_[p])} =
          ⋂ i : Fin 2, ⋂ j : Fin 2, (fun g : GL2 p => g.val i j) ⁻¹' Set.range ((↑) : ℤ_[p] → ℚ_[p]) := by
        ext g; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        hrange.preimage (hcont_val i j)
    have h2 : IsOpen {g : GL2 p | ∀ i j, g.inv i j ∈ Set.range ((↑) : ℤ_[p] → ℚ_[p])} := by
      have : {g : GL2 p | ∀ i j, g.inv i j ∈ Set.range ((↑) : ℤ_[p] → ℚ_[p])} =
          ⋂ i : Fin 2, ⋂ j : Fin 2, (fun g : GL2 p => g.inv i j) ⁻¹' Set.range ((↑) : ℤ_[p] → ℚ_[p]) := by
        ext g; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        hrange.preimage (hcont_inv i j)
    exact h1.inter h2
  have hK_eq : (K p : Set (PGL2 p)) = QuotientGroup.mk '' U := by
    ext x
    simp [K, U]
  rw [hK_eq]
  exact QuotientGroup.isOpenQuotientMap_mk.isOpenMap U hU_open

lemma locallyCompactSpace_PGL2 (p : ℕ) [Fact p.Prime] : LocallyCompactSpace (PGL2 p) := by
  have := t2Space_PGL2 p
  have hw : WeaklyLocallyCompactSpace (PGL2 p) := ⟨fun g => by
    refine ⟨(fun x => g * x) '' (K p : Set (PGL2 p)), ?_, ?_⟩
    · exact (isCompact_K p).image (continuous_const.mul continuous_id)
    · refine IsOpen.mem_nhds ?_ ⟨1, (K p).one_mem, mul_one g⟩
      exact (Homeomorph.mulLeft g).isOpenMap _ (isOpen_K p)⟩
  exact inferInstance

lemma secondCountableTopology_PGL2 (p : ℕ) [Fact p.Prime] :
    SecondCountableTopology (PGL2 p) := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p]) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℚ_[p]))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℚ_[p])ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin 2) (Fin 2) ℚ_[p])).symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (GL2 p) :=
    (Units.isInducing_embedProduct (M := Matrix (Fin 2) (Fin 2) ℚ_[p])).secondCountableTopology
  exact QuotientGroup.instSecondCountableTopology (Subgroup.center (GL2 p))

lemma measure_K_pos [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    0 < μ (K p : Set (PGL2 p)) :=
  (isOpen_K p).measure_pos μ ⟨1, (K p).one_mem⟩

lemma measure_K_ne_top [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    μ (K p : Set (PGL2 p)) ≠ ⊤ :=
  (isCompact_K p).measure_lt_top.ne

lemma measure_K_toReal_pos [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    0 < (μ (K p : Set (PGL2 p))).toReal :=
  ENNReal.toReal_pos (measure_K_pos μ).ne' (measure_K_ne_top μ)

lemma sElem_mul_self (p : ℕ) [Fact p.Prime] : sElem p * sElem p = 1 := by
  change QuotientGroup.mk (sMat p * sMat p) = 1
  rw [QuotientGroup.eq_one_iff, mem_center_GL2_iff]
  refine ⟨Units.mk0 (p : ℚ_[p]) padic_p_ne_zero, ?_⟩
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sMat, scalarGL2, Matrix.mul_apply, Fin.sum_univ_two]

lemma sElem_inv (p : ℕ) [Fact p.Prime] : (sElem p)⁻¹ = sElem p :=
  inv_eq_of_mul_eq_one_right (sElem_mul_self p)

lemma mem_K_iff_exists_scale (g : GL2 p) :
    QuotientGroup.mk g ∈ K p ↔
      ∃ c : ℚ_[p]ˣ, (∀ i j, ‖(c : ℚ_[p]) * g.val i j‖ ≤ 1) ∧
        ‖(c : ℚ_[p]) ^ 2 * g.val.det‖ = 1 := by
  constructor
  · intro hg
    simp only [K, Subgroup.mem_map, Subgroup.mem_top, true_and] at hg
    rcases hg with ⟨u, hu⟩
    have hmul : (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u)⁻¹ * g ∈
        Subgroup.center (GL2 p) := by
      rw [← QuotientGroup.eq]
      exact hu
    rw [mem_center_GL2_iff] at hmul
    rcases hmul with ⟨d, hd⟩
    have hEq : scalarGL2 d⁻¹ * g = Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u := by
      have := congrArg (fun x => (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u) * x) hd
      simp only [← mul_assoc, mul_inv_cancel, one_mul] at this
      rw [this]
      have hcomm : Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u * scalarGL2 d =
          scalarGL2 d * Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u := by
        have := (mem_center_GL2_iff (scalarGL2 d)).mpr ⟨d, rfl⟩
        exact Subgroup.mem_center_iff.mp this _
      rw [hcomm, ← mul_assoc]
      have hinv : scalarGL2 d⁻¹ * scalarGL2 d = 1 := by
        apply Units.ext; ext a b
        fin_cases a <;> fin_cases b <;> simp [scalarGL2, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hinv, one_mul]
    refine ⟨d⁻¹, ?_, ?_⟩
    · intro i j
      have hent := congrFun (congrFun (congrArg (fun x : GL2 p => x.val) hEq) i) j
      have hlhs : (scalarGL2 d⁻¹ * g).val i j = ((d⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) * g.val i j := by
        change ((scalarGL2 d⁻¹).val * g.val) i j = _
        fin_cases i <;> fin_cases j <;> simp [scalarGL2, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hlhs, hent]
      exact (u.val i j).2
    · have hdet := congrArg (fun x : GL2 p => x.val.det) hEq
      have hlhs : (scalarGL2 d⁻¹ * g).val.det = ((d⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 2 * g.val.det := by
        have hvm : (scalarGL2 d⁻¹ * g).val = (scalarGL2 d⁻¹).val * g.val := rfl
        rw [hvm, Matrix.det_mul]
        have hs : (scalarGL2 d⁻¹).val.det = ((d⁻¹ : ℚ_[p]ˣ) : ℚ_[p]) ^ 2 := by
          simp [scalarGL2, Matrix.det_fin_two, sq]
        rw [hs]
      rw [← hlhs, hdet]
      have hu_det : IsUnit u.val.det := by
        have h : u.val.det * u.inv.det = 1 := by
          rw [← Matrix.det_mul, u.val_inv, Matrix.det_one]
        exact ⟨⟨u.val.det, u.inv.det, h, by rw [mul_comm]; exact h⟩, rfl⟩
      rw [PadicInt.isUnit_iff] at hu_det
      have hmap : (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u).val.det =
          (u.val.det : ℚ_[p]) := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two, PadicInt.coe_sub, PadicInt.coe_mul,
          PadicInt.coe_mul]
        rfl
      rw [hmap]
      exact hu_det
  · rintro ⟨c, hA, hdet⟩
    let M : Matrix (Fin 2) (Fin 2) ℤ_[p] :=
      fun i j => ⟨(c : ℚ_[p]) * g.val i j, hA i j⟩
    have hMdet_coe : (M.det : ℚ_[p]) = (c : ℚ_[p]) ^ 2 * g.val.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [PadicInt.coe_sub, PadicInt.coe_mul]
      change ((c : ℚ_[p]) * g.val 0 0) * ((c : ℚ_[p]) * g.val 1 1) -
        ((c : ℚ_[p]) * g.val 0 1) * ((c : ℚ_[p]) * g.val 1 0) = _
      ring
    have hMdet_unit : IsUnit M.det := by
      rw [PadicInt.isUnit_iff]
      change ‖(M.det : ℚ_[p])‖ = 1
      rw [hMdet_coe]
      exact hdet
    let u : Matrix.GeneralLinearGroup (Fin 2) ℤ_[p] :=
      Matrix.nonsingInvUnit M hMdet_unit
    have hu_eq : Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u = scalarGL2 c * g := by
      apply Units.ext
      ext i j
      change (M i j : ℚ_[p]) = ((scalarGL2 c).val * g.val) i j
      fin_cases i <;> fin_cases j <;>
        simp [M, scalarGL2, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [K, Subgroup.mem_map, Subgroup.mem_top, true_and]
    refine ⟨u, ?_⟩
    change QuotientGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u) =
      QuotientGroup.mk g
    rw [hu_eq, QuotientGroup.mk_mul]
    have hc1 : (QuotientGroup.mk (scalarGL2 c) : PGL2 p) = 1 := by
      rw [QuotientGroup.eq_one_iff, mem_center_GL2_iff]
      exact ⟨c, rfl⟩
    rw [hc1, one_mul]

lemma sElem_not_mem_K (p : ℕ) [Fact p.Prime] : sElem p ∉ K p := by
  intro h
  rw [sElem, mem_K_iff_exists_scale] at h
  rcases h with ⟨c, _, hdet⟩
  have hsdet : (sMat p).val.det = -(p : ℚ_[p]) := by
    simp [sMat, Matrix.det_fin_two]
  rw [hsdet, mul_neg, norm_neg] at hdet
  have hne : (c : ℚ_[p]) ^ 2 * (p : ℚ_[p]) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 c.ne_zero) padic_p_ne_zero
  have hv := (padic_valuation_eq_zero_iff_norm_eq_one hne).mpr hdet
  rw [Padic.valuation_mul (pow_ne_zero 2 c.ne_zero) padic_p_ne_zero,
    Padic.valuation_pow, Padic.valuation_p] at hv
  omega

end Section1

section Section2

variable {p : ℕ} [Fact p.Prime]

/-- The additive subgroup `p^m ℤ_p = {x ∈ ℚ_p | ‖x‖ ≤ p^{-m}}` of `ℚ_p`. -/
def pPowZ (p : ℕ) [Fact p.Prime] (m : ℤ) : AddSubgroup ℚ_[p] where
  carrier := {x : ℚ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-m)}
  add_mem' {a b} ha hb := le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)
  zero_mem' := by simp [zpow_nonneg (le_of_lt (padic_p_pos_real (p := p)))]
  neg_mem' {a} ha := by simpa using ha

lemma mem_pPowZ_iff (m : ℤ) (x : ℚ_[p]) :
    x ∈ pPowZ p m ↔ ‖x‖ ≤ (p : ℝ) ^ (-m) := Iff.rfl

lemma mem_pPowZ_iff_mul_le_one (m : ℤ) (x : ℚ_[p]) :
    x ∈ pPowZ p m ↔ ‖(p : ℚ_[p]) ^ (-m) * x‖ ≤ 1 := by
  rw [mem_pPowZ_iff, norm_mul, padic_norm_zpow_p, neg_neg]
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := zpow_pos (padic_p_pos_real (p := p)) m
  rw [zpow_neg, ← one_div, le_div_iff₀' hpos]

lemma pPowZ_mono {m n : ℤ} (h : m ≤ n) : pPowZ p n ≤ pPowZ p m := by
  intro x hx
  rw [mem_pPowZ_iff] at hx ⊢
  exact le_trans hx (zpow_le_zpow_right₀ (le_of_lt (padic_p_gt_one_real (p := p))) (by omega))

/-- Canonical Iwasawa coordinates `⨆_{m ∈ ℤ} ℚ_p / p^m ℤ_p` for the Bruhat-Tits tree vertices. -/
abbrev BTCoord (p : ℕ) [Fact p.Prime] := (m : ℤ) × (ℚ_[p] ⧸ pPowZ p m)

/-- Upper-triangular matrix `[[p^m, b], [0, 1]]` in `GL2 p`. -/
noncomputable def upperMat (p : ℕ) [Fact p.Prime] (m : ℤ) (b : ℚ_[p]) : GL2 p where
  val := !![(p : ℚ_[p]) ^ m, b; 0, 1]
  inv := !![(p : ℚ_[p]) ^ (-m), -((p : ℚ_[p]) ^ (-m) * b); 0, 1]
  val_inv := by
    have hpm : (p : ℚ_[p]) ^ m ≠ 0 := zpow_ne_zero m padic_p_ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hpm]
    rw [← mul_assoc, mul_inv_cancel₀ hpm, one_mul, neg_add_cancel]
  inv_val := by
    have hpm : (p : ℚ_[p]) ^ m ≠ 0 := zpow_ne_zero m padic_p_ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hpm]

lemma upperMat_inv_mul (m₁ m₂ : ℤ) (b₁ b₂ : ℚ_[p]) :
    ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂).val =
      !![(p : ℚ_[p]) ^ (m₂ - m₁), (p : ℚ_[p]) ^ (-m₁) * (b₂ - b₁); 0, 1] := by
  have hp : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero
  ext i j
  change ((upperMat p m₁ b₁).inv * (upperMat p m₂ b₂).val) i j = _
  fin_cases i <;> fin_cases j <;> simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← zpow_neg, ← zpow_add₀ hp, neg_add_eq_sub]
  · ring

/-- Map from Iwasawa coordinates `BTCoord p` to `Vertex p = PGL2 p ⧸ K p`. -/
noncomputable def coordToVertex (u : BTCoord p) : Vertex p :=
  Quotient.liftOn u.2 (fun b => (QuotientGroup.mk (upperMat p u.1 b) : Vertex p)) fun b₁ b₂ h => by
    have hsub : -b₁ + b₂ ∈ pPowZ p u.1 := (QuotientAddGroup.leftRel_apply).mp h
    have hdiff : b₂ - b₁ ∈ pPowZ p u.1 := by simpa [sub_eq_neg_add] using hsub
    rw [mem_pPowZ_iff_mul_le_one] at hdiff
    have hdiff' : (p : ℝ) ^ u.1 * ‖b₂ - b₁‖ ≤ 1 := by
      simpa [norm_mul, padic_norm_zpow_p] using hdiff
    change (QuotientGroup.mk (QuotientGroup.mk (upperMat p u.1 b₁) : PGL2 p) : Vertex p) =
      (QuotientGroup.mk (QuotientGroup.mk (upperMat p u.1 b₂) : PGL2 p) : Vertex p)
    rw [QuotientGroup.eq]
    change QuotientGroup.mk ((upperMat p u.1 b₁)⁻¹ * upperMat p u.1 b₂) ∈ K p
    rw [mem_K_iff_exists_scale]
    refine ⟨1, ?_, ?_⟩
    · intro i j
      rw [Units.val_one, one_mul, upperMat_inv_mul, sub_self, zpow_zero]
      fin_cases i <;> fin_cases j <;> simp [hdiff']
    · rw [Units.val_one, one_pow, one_mul, upperMat_inv_mul, sub_self, zpow_zero]
      simp [Matrix.det_fin_two]

lemma coordToVertex_mk (m : ℤ) (b : ℚ_[p]) :
    coordToVertex ⟨m, QuotientAddGroup.mk b⟩ = (QuotientGroup.mk (upperMat p m b) : Vertex p) := rfl

lemma coordToVertex_injective : Function.Injective (coordToVertex (p := p)) := by
  rintro ⟨m₁, q₁⟩ ⟨m₂, q₂⟩ heq
  induction q₁ using QuotientAddGroup.induction_on with | H b₁ =>
  induction q₂ using QuotientAddGroup.induction_on with | H b₂ =>
  rw [coordToVertex_mk, coordToVertex_mk] at heq
  change (QuotientGroup.mk (QuotientGroup.mk (upperMat p m₁ b₁) : PGL2 p) : Vertex p) =
    (QuotientGroup.mk (QuotientGroup.mk (upperMat p m₂ b₂) : PGL2 p) : Vertex p) at heq
  rw [QuotientGroup.eq] at heq
  change QuotientGroup.mk ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂) ∈ K p at heq
  rw [mem_K_iff_exists_scale] at heq
  rcases heq with ⟨c, hA, hdet⟩
  have hval := upperMat_inv_mul (p := p) m₁ m₂ b₁ b₂
  have hc1 : ‖(c : ℚ_[p])‖ ≤ 1 := by
    have := hA 1 1; rw [hval] at this; simpa using this
  have hcp : ‖(c : ℚ_[p]) * (p : ℚ_[p]) ^ (m₂ - m₁)‖ ≤ 1 := by
    have := hA 0 0; rw [hval] at this; simpa using this
  have hcx : ‖(c : ℚ_[p]) * ((p : ℚ_[p]) ^ (-m₁) * (b₂ - b₁))‖ ≤ 1 := by
    have := hA 0 1; rw [hval] at this; simpa using this
  have hdet' : ‖(c : ℚ_[p]) ^ 2 * (p : ℚ_[p]) ^ (m₂ - m₁)‖ = 1 := by
    rw [hval] at hdet; simpa [Matrix.det_fin_two] using hdet
  have hpne : (p : ℚ_[p]) ^ (m₂ - m₁) ≠ 0 := zpow_ne_zero _ padic_p_ne_zero
  have hvc0 : 0 ≤ (c : ℚ_[p]).valuation := padic_valuation_nonneg_of_norm_le_one c.ne_zero hc1
  have hvcp : 0 ≤ ((c : ℚ_[p]) * (p : ℚ_[p]) ^ (m₂ - m₁)).valuation :=
    padic_valuation_nonneg_of_norm_le_one (mul_ne_zero c.ne_zero hpne) hcp
  rw [Padic.valuation_mul c.ne_zero hpne, Padic.valuation_zpow, Padic.valuation_p, mul_one] at hvcp
  have hvdet := (padic_valuation_eq_zero_iff_norm_eq_one
    (mul_ne_zero (pow_ne_zero 2 c.ne_zero) hpne)).mpr hdet'
  rw [Padic.valuation_mul (pow_ne_zero 2 c.ne_zero) hpne, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p, mul_one] at hvdet
  have hm : m₁ = m₂ := by omega
  have hvc : (c : ℚ_[p]).valuation = 0 := by omega
  have hcnorm : ‖(c : ℚ_[p])‖ = 1 := (padic_valuation_eq_zero_iff_norm_eq_one c.ne_zero).mp hvc
  rw [norm_mul, hcnorm, one_mul] at hcx
  subst hm
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [QuotientAddGroup.eq, mem_pPowZ_iff_mul_le_one]
  simpa [sub_eq_neg_add] using hcx

/-- Swap matrix `[[0, 1], [1, 0]]` in `GL2 p`. -/
noncomputable def swapMat (p : ℕ) [Fact p.Prime] : GL2 p where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma swapMat_mem_K : QuotientGroup.mk (swapMat p) ∈ K p := by
  rw [mem_K_iff_exists_scale]
  refine ⟨1, fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [swapMat]
  · simp [swapMat, Matrix.det_fin_two]

lemma coordToVertex_surjective : Function.Surjective (coordToVertex (p := p)) := by
  intro v
  induction v using QuotientGroup.induction_on with | H x =>
  induction x using QuotientGroup.induction_on with | H g =>
  have htri : ∃ h : GL2 p, h.val 1 0 = 0 ∧
      (QuotientGroup.mk (QuotientGroup.mk g : PGL2 p) : Vertex p) =
      (QuotientGroup.mk (QuotientGroup.mk h : PGL2 p) : Vertex p) := by
    have hstep : ∀ g' : GL2 p, ‖g'.val 1 0‖ ≤ ‖g'.val 1 1‖ →
        ∃ h : GL2 p, h.val 1 0 = 0 ∧
          (QuotientGroup.mk (QuotientGroup.mk g' : PGL2 p) : Vertex p) =
          (QuotientGroup.mk (QuotientGroup.mk h : PGL2 p) : Vertex p) := by
      intro g' hle
      have hdne : g'.val 1 1 ≠ 0 := by
        intro h0
        have hc0 : g'.val 1 0 = 0 := norm_le_zero_iff.mp (by simpa [h0] using hle)
        have hdet : g'.val.det ≠ 0 :=
          ((Matrix.isUnit_iff_isUnit_det g'.val).mp ⟨g', rfl⟩).ne_zero
        rw [Matrix.det_fin_two, h0, hc0] at hdet
        simp at hdet
      let t : ℚ_[p] := -(g'.val 1 0) / g'.val 1 1
      have ht : ‖t‖ ≤ 1 := by
        simp only [t, norm_div, norm_neg]
        exact (div_le_one (norm_pos_iff.mpr hdne)).mpr hle
      let L : GL2 p := {
        val := !![1, 0; t, 1]
        inv := !![1, 0; -t, 1]
        val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      }
      have hLK : QuotientGroup.mk L ∈ K p := by
        rw [mem_K_iff_exists_scale]
        refine ⟨1, fun i j => ?_, ?_⟩
        · fin_cases i <;> fin_cases j <;> simp [L, ht]
        · simp [L, Matrix.det_fin_two]
      refine ⟨g' * L, ?_, ?_⟩
      · change (g'.val * L.val) 1 0 = 0
        simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, t]
        field_simp [hdne]
        ring
      · rw [QuotientGroup.eq]
        change (QuotientGroup.mk g' : PGL2 p)⁻¹ * QuotientGroup.mk (g' * L) ∈ K p
        rw [QuotientGroup.mk_mul, inv_mul_cancel_left]
        exact hLK
    by_cases hle : ‖g.val 1 0‖ ≤ ‖g.val 1 1‖
    · exact hstep g hle
    · have hle' : ‖(g * swapMat p).val 1 0‖ ≤ ‖(g * swapMat p).val 1 1‖ := by
        have h0 : (g * swapMat p).val 1 0 = g.val 1 1 := by
          change (g.val * (swapMat p).val) 1 0 = _
          simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]
        have h1 : (g * swapMat p).val 1 1 = g.val 1 0 := by
          change (g.val * (swapMat p).val) 1 1 = _
          simp [swapMat, Matrix.mul_apply, Fin.sum_univ_two]
        rw [h0, h1]
        exact le_of_not_ge hle
      rcases hstep (g * swapMat p) hle' with ⟨h, hh0, hhEq⟩
      refine ⟨h, hh0, ?_⟩
      rw [← hhEq, QuotientGroup.eq]
      change (QuotientGroup.mk g : PGL2 p)⁻¹ * QuotientGroup.mk (g * swapMat p) ∈ K p
      rw [QuotientGroup.mk_mul, inv_mul_cancel_left]
      exact swapMat_mem_K
  rcases htri with ⟨h, hh10, hhEq⟩
  have hdet : h.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det h.val).mp ⟨h, rfl⟩).ne_zero
  rw [Matrix.det_fin_two, hh10, mul_zero, sub_zero] at hdet
  have ha_ne : h.val 0 0 ≠ 0 := left_ne_zero_of_mul hdet
  have hd_ne : h.val 1 1 ≠ 0 := right_ne_zero_of_mul hdet
  let a : ℚ_[p] := h.val 0 0 / h.val 1 1
  let b : ℚ_[p] := h.val 0 1 / h.val 1 1
  have ha' : a ≠ 0 := div_ne_zero ha_ne hd_ne
  let m : ℤ := a.valuation
  let u : ℚ_[p] := (p : ℚ_[p]) ^ (-m) * a
  have hu_ne : u ≠ 0 := mul_ne_zero (zpow_ne_zero _ padic_p_ne_zero) ha'
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, padic_norm_zpow_p, neg_neg, Padic.norm_eq_zpow_neg_valuation ha']
    rw [← zpow_add₀ (ne_of_gt (padic_p_pos_real (p := p)))]
    simp [m]
  let D : GL2 p := {
    val := !![u⁻¹, 0; 0, 1]
    inv := !![u, 0; 0, 1]
    val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu_ne]
    inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu_ne]
  }
  have hDK : QuotientGroup.mk D ∈ K p := by
    rw [mem_K_iff_exists_scale]
    refine ⟨1, fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [D, hu_norm]
    · simp [D, Matrix.det_fin_two, hu_norm]
  refine ⟨⟨m, QuotientAddGroup.mk b⟩, ?_⟩
  rw [coordToVertex_mk, hhEq]
  change (QuotientGroup.mk (QuotientGroup.mk (upperMat p m b) : PGL2 p) : Vertex p) =
    (QuotientGroup.mk (QuotientGroup.mk h : PGL2 p) : Vertex p)
  symm
  rw [QuotientGroup.eq]
  have hprod : scalarGL2 (Units.mk0 (h.val 1 1)⁻¹ (inv_ne_zero hd_ne)) * h * D = upperMat p m b := by
    apply Units.ext
    ext i j
    change ((scalarGL2 (Units.mk0 (h.val 1 1)⁻¹ (inv_ne_zero hd_ne))).val * h.val * D.val) i j =
      (upperMat p m b).val i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarGL2, D, upperMat, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, hh10]
    · simp only [u, a]
      rw [mul_inv, zpow_neg, inv_inv]
      have h1 : (h.val 1 1)⁻¹ * h.val 0 0 * (h.val 0 0 / h.val 1 1)⁻¹ = 1 := by
        field_simp [ha_ne, hd_ne]
      calc (h.val 1 1)⁻¹ * h.val 0 0 * ((p : ℚ_[p]) ^ m * (h.val 0 0 / h.val 1 1)⁻¹)
          = ((h.val 1 1)⁻¹ * h.val 0 0 * (h.val 0 0 / h.val 1 1)⁻¹) * (p : ℚ_[p]) ^ m := by ring
        _ = (p : ℚ_[p]) ^ m := by rw [h1, one_mul]
    · simp [b, div_eq_inv_mul]
    · exact inv_mul_cancel₀ hd_ne
  have hq : (QuotientGroup.mk h : PGL2 p) * QuotientGroup.mk D = QuotientGroup.mk (upperMat p m b) := by
    rw [← hprod, QuotientGroup.mk_mul, QuotientGroup.mk_mul]
    have hc1 : (QuotientGroup.mk (scalarGL2 (Units.mk0 (h.val 1 1)⁻¹ (inv_ne_zero hd_ne))) : PGL2 p) = 1 := by
      rw [QuotientGroup.eq_one_iff, mem_center_GL2_iff]
      exact ⟨_, rfl⟩
    rw [hc1, one_mul]
  rw [← hq, inv_mul_cancel_left]
  exact hDK

/-- Explicit equivalence `BTCoord p ≃ Vertex p`. -/
noncomputable def vertexEquiv (p : ℕ) [Fact p.Prime] : BTCoord p ≃ Vertex p :=
  Equiv.ofBijective coordToVertex ⟨coordToVertex_injective, coordToVertex_surjective⟩

/-- Parent of a vertex in Iwasawa coordinates: `(m, b + p^m ℤ_p) ↦ (m - 1, b + p^{m-1} ℤ_p)`. -/
noncomputable def btParent (u : BTCoord p) : BTCoord p :=
  ⟨u.1 - 1, QuotientAddGroup.map (pPowZ p u.1) (pPowZ p (u.1 - 1)) (AddMonoidHom.id ℚ_[p])
    (pPowZ_mono (by omega)) u.2⟩

lemma btParent_mk (m : ℤ) (b : ℚ_[p]) :
    btParent (p := p) ⟨m, QuotientAddGroup.mk b⟩ = ⟨m - 1, QuotientAddGroup.mk b⟩ := rfl

lemma adj_coord_iff (u v : BTCoord p) :
    Adj p (coordToVertex u) (coordToVertex v) ↔ u = btParent v ∨ v = btParent u := by
  rcases u with ⟨m₁, q₁⟩
  rcases v with ⟨m₂, q₂⟩
  induction q₁ using QuotientAddGroup.induction_on with | H b₁ =>
  induction q₂ using QuotientAddGroup.induction_on with | H b₂ =>
  constructor
  · rintro ⟨g, h1, h2⟩
    rw [coordToVertex_mk] at h1 h2
    have hK1 : (QuotientGroup.mk (upperMat p m₁ b₁) : PGL2 p)⁻¹ * g ∈ K p :=
      QuotientGroup.eq.mp h1
    have hK2 : (g * sElem p)⁻¹ * (QuotientGroup.mk (upperMat p m₂ b₂) : PGL2 p) ∈ K p :=
      QuotientGroup.eq.mp h2.symm
    simp only [K, Subgroup.mem_map, Subgroup.mem_top, true_and, MonoidHom.comp_apply] at hK1 hK2
    rcases hK1 with ⟨u₁, hu₁⟩
    rcases hK2 with ⟨u₂, hu₂⟩
    let k₁ : GL2 p := Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u₁
    let k₂ : GL2 p := Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u₂
    have hprod_eq : (QuotientGroup.mk ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂) : PGL2 p) =
        QuotientGroup.mk (k₁ * sMat p * k₂) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change _ = (QuotientGroup.mk' (Subgroup.center (GL2 p))) k₁ * sElem p *
        (QuotientGroup.mk' (Subgroup.center (GL2 p))) k₂
      rw [hu₁, hu₂]
      group
    have hcent : (k₁ * sMat p * k₂)⁻¹ * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂) ∈
        Subgroup.center (GL2 p) := by
      rw [← QuotientGroup.eq]
      exact hprod_eq.symm
    rw [mem_center_GL2_iff] at hcent
    rcases hcent with ⟨d, hd⟩
    let c : ℚ_[p]ˣ := d⁻¹
    have hEq : scalarGL2 c * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂) = k₁ * sMat p * k₂ := by
      have := congrArg (fun x => (k₁ * sMat p * k₂) * x) hd
      simp only [← mul_assoc, mul_inv_cancel, one_mul] at this
      rw [this]
      have hcomm : (k₁ * sMat p * k₂) * scalarGL2 d = scalarGL2 d * (k₁ * sMat p * k₂) :=
        Subgroup.mem_center_iff.mp ((mem_center_GL2_iff _).mpr ⟨d, rfl⟩) _
      rw [hcomm, ← mul_assoc]
      have hinv : scalarGL2 c * scalarGL2 d = 1 := by
        apply Units.ext; ext a b
        fin_cases a <;> fin_cases b <;> simp [c, scalarGL2, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hinv, one_mul]
    have hnorm_mat : ∀ (M N : Matrix (Fin 2) (Fin 2) ℚ_[p]),
        (∀ i j, ‖M i j‖ ≤ 1) → (∀ i j, ‖N i j‖ ≤ 1) → ∀ i j, ‖(M * N) i j‖ ≤ 1 := by
      intro M N hM hN i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
      · rw [norm_mul]; exact mul_le_one₀ (hM i 0) (norm_nonneg _) (hN 0 j)
      · rw [norm_mul]; exact mul_le_one₀ (hM i 1) (norm_nonneg _) (hN 1 j)
    have hk1_le : ∀ i j, ‖k₁.val i j‖ ≤ 1 := fun i j => (u₁.val i j).2
    have hk2_le : ∀ i j, ‖k₂.val i j‖ ≤ 1 := fun i j => (u₂.val i j).2
    have hs_le : ∀ i j, ‖(sMat p).val i j‖ ≤ 1 := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [sMat]
      exact inv_le_one_of_one_le₀ (le_of_lt (padic_p_gt_one_real (p := p)))
    have hRHS_le : ∀ i j, ‖(k₁ * sMat p * k₂).val i j‖ ≤ 1 :=
      hnorm_mat _ _ (hnorm_mat _ _ hk1_le hs_le) hk2_le
    have hdet_u : ∀ u : Matrix.GeneralLinearGroup (Fin 2) ℤ_[p],
        ‖(Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u).val.det‖ = 1 := by
      intro u
      have hu_det : IsUnit u.val.det := by
        have h : u.val.det * u.inv.det = 1 := by
          rw [← Matrix.det_mul, u.val_inv, Matrix.det_one]
        exact ⟨⟨u.val.det, u.inv.det, h, by rw [mul_comm]; exact h⟩, rfl⟩
      rw [PadicInt.isUnit_iff] at hu_det
      have hmap : (Matrix.GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) u).val.det =
          (u.val.det : ℚ_[p]) := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two, PadicInt.coe_sub, PadicInt.coe_mul,
          PadicInt.coe_mul]
        rfl
      rw [hmap]
      exact hu_det
    have hRHS_det : ‖(k₁ * sMat p * k₂).val.det‖ = (p : ℝ)⁻¹ := by
      have hvm : (k₁ * sMat p * k₂).val = k₁.val * (sMat p).val * k₂.val := rfl
      rw [hvm, Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul, hdet_u u₁, hdet_u u₂,
        one_mul, mul_one]
      have : (sMat p).val.det = -(p : ℚ_[p]) := by simp [sMat, Matrix.det_fin_two]
      rw [this, norm_neg, padic_norm_p]
    have hA_le : ∀ i j, ‖(c : ℚ_[p]) * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂).val i j‖ ≤ 1 := by
      intro i j
      have hent := congrFun (congrFun (congrArg (fun x : GL2 p => x.val) hEq) i) j
      have hlhs : (scalarGL2 c * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂)).val i j =
          (c : ℚ_[p]) * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂).val i j := by
        change ((scalarGL2 c).val * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂).val) i j = _
        fin_cases i <;> fin_cases j <;> simp [scalarGL2, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hlhs, hent]
      exact hRHS_le i j
    have hval := upperMat_inv_mul (p := p) m₁ m₂ b₁ b₂
    have hc1 : ‖(c : ℚ_[p])‖ ≤ 1 := by
      have := hA_le 1 1; rw [hval] at this; simpa using this
    have hcp : ‖(c : ℚ_[p]) * (p : ℚ_[p]) ^ (m₂ - m₁)‖ ≤ 1 := by
      have := hA_le 0 0; rw [hval] at this; simpa using this
    have hcx : ‖(c : ℚ_[p]) * ((p : ℚ_[p]) ^ (-m₁) * (b₂ - b₁))‖ ≤ 1 := by
      have := hA_le 0 1; rw [hval] at this; simpa using this
    have hLHS_det : ‖(c : ℚ_[p]) ^ 2 * (p : ℚ_[p]) ^ (m₂ - m₁)‖ = (p : ℝ)⁻¹ := by
      have hdet := congrArg (fun x : GL2 p => ‖x.val.det‖) hEq
      rw [hRHS_det] at hdet
      have hlhs : (scalarGL2 c * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂)).val.det =
          (c : ℚ_[p]) ^ 2 * (p : ℚ_[p]) ^ (m₂ - m₁) := by
        have hvm : (scalarGL2 c * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂)).val =
            (scalarGL2 c).val * ((upperMat p m₁ b₁)⁻¹ * upperMat p m₂ b₂).val := rfl
        rw [hvm, Matrix.det_mul, hval]
        simp [scalarGL2, Matrix.det_fin_two, sq]
      rwa [← hlhs]
    have hpne : (p : ℚ_[p]) ^ (m₂ - m₁) ≠ 0 := zpow_ne_zero _ padic_p_ne_zero
    have hvc0 : 0 ≤ (c : ℚ_[p]).valuation := padic_valuation_nonneg_of_norm_le_one c.ne_zero hc1
    have hvcp : 0 ≤ ((c : ℚ_[p]) * (p : ℚ_[p]) ^ (m₂ - m₁)).valuation :=
      padic_valuation_nonneg_of_norm_le_one (mul_ne_zero c.ne_zero hpne) hcp
    rw [Padic.valuation_mul c.ne_zero hpne, Padic.valuation_zpow, Padic.valuation_p, mul_one] at hvcp
    have hdet_ne : (c : ℚ_[p]) ^ 2 * (p : ℚ_[p]) ^ (m₂ - m₁) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 c.ne_zero) hpne
    have hvdet : ((c : ℚ_[p]) ^ 2 * (p : ℚ_[p]) ^ (m₂ - m₁)).valuation = 1 := by
      rw [Padic.norm_eq_zpow_neg_valuation hdet_ne] at hLHS_det
      have h1 : (p : ℝ) ^ (-((c : ℚ_[p]) ^ 2 * (p : ℚ_[p]) ^ (m₂ - m₁)).valuation) =
          (p : ℝ) ^ (-1 : ℤ) := by simpa using hLHS_det
      have h2 := zpow_right_injective₀ (padic_p_pos_real (p := p))
        (ne_of_gt (padic_p_gt_one_real (p := p))) h1
      omega
    rw [Padic.valuation_mul (pow_ne_zero 2 c.ne_zero) hpne, Padic.valuation_pow,
      Padic.valuation_zpow, Padic.valuation_p, mul_one] at hvdet
    have hcases : (c : ℚ_[p]).valuation = 0 ∨ (c : ℚ_[p]).valuation = 1 := by omega
    rcases hcases with hvc | hvc
    · left
      have hm : m₁ = m₂ - 1 := by omega
      have hcnorm : ‖(c : ℚ_[p])‖ = 1 := (padic_valuation_eq_zero_iff_norm_eq_one c.ne_zero).mp hvc
      rw [norm_mul, hcnorm, one_mul] at hcx
      rw [btParent_mk]
      subst hm
      refine Sigma.ext rfl (heq_of_eq ?_)
      rw [QuotientAddGroup.eq, mem_pPowZ_iff_mul_le_one]
      simpa [sub_eq_neg_add] using hcx
    · right
      have hm : m₂ = m₁ - 1 := by omega
      have hcnorm : ‖(c : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
        rw [Padic.norm_eq_zpow_neg_valuation c.ne_zero, hvc]; simp
      rw [norm_mul, hcnorm, norm_mul, padic_norm_zpow_p, neg_neg] at hcx
      have hnorm_b : ‖b₁ - b₂‖ ≤ (p : ℝ) ^ (-(m₁ - 1)) := by
        have hpos : (0 : ℝ) < (p : ℝ) ^ (m₁ - 1) := zpow_pos (padic_p_pos_real (p := p)) _
        have hstep : (p : ℝ)⁻¹ * (p : ℝ) ^ m₁ = (p : ℝ) ^ (m₁ - 1) := by
          rw [← zpow_neg_one, ← zpow_add₀ (ne_of_gt (padic_p_pos_real (p := p))), neg_add_eq_sub]
        rw [← mul_assoc, hstep] at hcx
        rw [norm_sub_rev, zpow_neg, ← one_div, le_div_iff₀' hpos]
        exact hcx
      rw [btParent_mk]
      subst hm
      refine Sigma.ext rfl (heq_of_eq ?_)
      rw [QuotientAddGroup.eq, mem_pPowZ_iff]
      simpa [sub_eq_neg_add] using hnorm_b
  · have hdown : ∀ (m : ℤ) (b : ℚ_[p]),
        Adj p (coordToVertex ⟨m - 1, QuotientAddGroup.mk b⟩)
          (coordToVertex ⟨m, QuotientAddGroup.mk b⟩) := by
      intro m b
      rw [coordToVertex_mk, coordToVertex_mk]
      refine ⟨QuotientGroup.mk (upperMat p (m - 1) b * swapMat p), ?_, ?_⟩
      · change (QuotientGroup.mk (QuotientGroup.mk (upperMat p (m - 1) b) : PGL2 p) : Vertex p) =
          (QuotientGroup.mk (QuotientGroup.mk (upperMat p (m - 1) b * swapMat p) : PGL2 p) : Vertex p)
        rw [QuotientGroup.eq, QuotientGroup.mk_mul, inv_mul_cancel_left]
        exact swapMat_mem_K
      · have hmul : upperMat p (m - 1) b * swapMat p * sMat p = upperMat p m b := by
          apply Units.ext
          ext i j
          change ((upperMat p (m - 1) b).val * (swapMat p).val * (sMat p).val) i j =
            (upperMat p m b).val i j
          have hp : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero
          fin_cases i <;> fin_cases j <;>
            simp [upperMat, swapMat, sMat, Matrix.mul_apply, Fin.sum_univ_two]
          rw [← zpow_add_one₀ hp, sub_add_cancel]
        change (QuotientGroup.mk (QuotientGroup.mk (upperMat p m b) : PGL2 p) : Vertex p) =
          (QuotientGroup.mk (QuotientGroup.mk (upperMat p (m - 1) b * swapMat p * sMat p) : PGL2 p) : Vertex p)
        rw [hmul]
    intro h
    rcases h with h | h
    · rw [h]
      exact hdown m₂ b₂
    · rw [h, btParent_mk]
      rcases hdown m₁ b₁ with ⟨g, hg1, hg2⟩
      refine ⟨g * sElem p, hg2, ?_⟩
      rw [mul_assoc, sElem_mul_self, mul_one, hg1]

/-- The `p` children of a vertex in Iwasawa coordinates. -/
noncomputable def btChild (u : BTCoord p) (r : ZMod p) : BTCoord p :=
  ⟨u.1 + 1, QuotientAddGroup.mk (u.2.out + (ZMod.val r : ℚ_[p]) * (p : ℚ_[p]) ^ u.1)⟩

lemma btCoord_mk_eq {m₁ m₂ : ℤ} {b₁ b₂ : ℚ_[p]} (hm : m₁ = m₂)
    (hb : b₂ - b₁ ∈ pPowZ p m₁) :
    (⟨m₁, QuotientAddGroup.mk b₁⟩ : BTCoord p) = ⟨m₂, QuotientAddGroup.mk b₂⟩ := by
  subst hm
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [QuotientAddGroup.eq]
  simpa [sub_eq_neg_add] using hb

lemma btParent_btChild (u : BTCoord p) (r : ZMod p) :
    btParent (btChild u r) = u := by
  rcases u with ⟨m, q⟩
  conv_rhs => rw [← Quotient.out_eq q]
  simp only [btChild, btParent_mk]
  refine btCoord_mk_eq (by omega) ?_
  rw [mem_pPowZ_iff]
  have hsub : q.out - (q.out + (ZMod.val r : ℚ_[p]) * (p : ℚ_[p]) ^ m) =
      -((ZMod.val r : ℚ_[p]) * (p : ℚ_[p]) ^ m) := by ring
  rw [hsub, norm_neg, norm_mul, padic_norm_zpow_p]
  have hr : ‖(ZMod.val r : ℚ_[p])‖ ≤ 1 := by
    rw [← PadicInt.coe_natCast r.val]
    exact (ZMod.val r : ℤ_[p]).2
  have hpow : (p : ℝ) ^ (-m) = (p : ℝ) ^ (-(m + 1 - 1)) := by congr 1; omega
  rw [← hpow]
  exact mul_le_of_le_one_left (zpow_nonneg (le_of_lt (padic_p_pos_real (p := p))) _) hr

lemma btChild_injective (u : BTCoord p) : Function.Injective (btChild u) := by
  intro r₁ r₂ heq
  rcases u with ⟨m, q⟩
  simp only [btChild, Sigma.mk.inj_iff, heq_eq_eq, true_and] at heq
  rw [QuotientAddGroup.eq, mem_pPowZ_iff_mul_le_one] at heq
  have hdiff : -(q.out + (ZMod.val r₁ : ℚ_[p]) * (p : ℚ_[p]) ^ m) +
      (q.out + (ZMod.val r₂ : ℚ_[p]) * (p : ℚ_[p]) ^ m) =
      ((ZMod.val r₂ : ℚ_[p]) - (ZMod.val r₁ : ℚ_[p])) * (p : ℚ_[p]) ^ m := by ring
  rw [hdiff] at heq
  have hnorm : ‖(ZMod.val r₂ : ℚ_[p]) - (ZMod.val r₁ : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    have hp : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero
    have hmul : (p : ℚ_[p]) ^ (-(m + 1)) * (((ZMod.val r₂ : ℚ_[p]) - (ZMod.val r₁ : ℚ_[p])) *
        (p : ℚ_[p]) ^ m) = (p : ℚ_[p])⁻¹ * ((ZMod.val r₂ : ℚ_[p]) - (ZMod.val r₁ : ℚ_[p])) := by
      rw [mul_comm (((ZMod.val r₂ : ℚ_[p]) - _)) _, ← mul_assoc, ← zpow_add₀ hp]
      have : -(m + 1) + m = -1 := by omega
      rw [this, zpow_neg_one]
    rw [hmul, norm_mul, norm_inv, padic_norm_p, inv_inv] at heq
    rw [← one_div, le_div_iff₀' (padic_p_pos_real (p := p))]
    exact heq
  have hsub_int : (((ZMod.val r₂ : ℤ) - (ZMod.val r₁ : ℤ) : ℤ) : ℚ_[p]) =
      (ZMod.val r₂ : ℚ_[p]) - (ZMod.val r₁ : ℚ_[p]) := by push_cast; rfl
  by_cases h0 : (ZMod.val r₂ : ℤ) - (ZMod.val r₁ : ℤ) = 0
  · have : ZMod.val r₁ = ZMod.val r₂ := by omega
    exact ZMod.val_injective p this
  · have hqne : (((ZMod.val r₂ : ℤ) - (ZMod.val r₁ : ℤ) : ℤ) : ℚ_[p]) ≠ 0 := by
      exact Int.cast_ne_zero.mpr h0
    rw [← hsub_int, Padic.norm_eq_zpow_neg_valuation hqne] at hnorm
    have h1 : (p : ℝ) ^ (-(((ZMod.val r₂ : ℤ) - (ZMod.val r₁ : ℤ) : ℤ) : ℚ_[p]).valuation) ≤
        (p : ℝ) ^ (-1 : ℤ) := by simpa using hnorm
    have h2 : 1 ≤ (((ZMod.val r₂ : ℤ) - (ZMod.val r₁ : ℤ) : ℤ) : ℚ_[p]).valuation := by
      have := (zpow_le_zpow_iff_right₀ (padic_p_gt_one_real (p := p))).mp h1
      omega
    rw [Padic.valuation_intCast] at h2
    have hdvd : (p : ℤ) ∣ ((ZMod.val r₂ : ℤ) - (ZMod.val r₁ : ℤ)) := by
      have hpos : 0 < padicValInt p ((ZMod.val r₂ : ℤ) - (ZMod.val r₁ : ℤ)) := by omega
      have hnat : p ∣ ((ZMod.val r₂ : ℤ) - (ZMod.val r₁ : ℤ)).natAbs := by
        simpa using (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr h0)).mpr hpos
      exact Int.natCast_dvd.mpr hnat
    have hlt1 : ZMod.val r₁ < p := ZMod.val_lt r₁
    have hlt2 : ZMod.val r₂ < p := ZMod.val_lt r₂
    rcases hdvd with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega

lemma exists_btChild_of_btParent_eq {u v : BTCoord p} (h : btParent v = u) :
    ∃ r : ZMod p, btChild u r = v := by
  rcases u with ⟨m, q⟩
  rcases v with ⟨m', q'⟩
  induction q' using QuotientAddGroup.induction_on with | H b' =>
  have hm' : m' = m + 1 := by
    have := congrArg Sigma.fst h
    simp only [btParent_mk] at this
    omega
  subst hm'
  have hsub : b' - q.out ∈ pPowZ p m := by
    rw [btParent_mk, add_sub_cancel_right] at h
    have h2 : (QuotientAddGroup.mk b' : ℚ_[p] ⧸ pPowZ p m) = q :=
      eq_of_heq (Sigma.mk.inj_iff.mp h).2
    rw [← Quotient.out_eq q, QuotientAddGroup.eq] at h2
    simpa [sub_eq_neg_add, neg_mem_iff] using (pPowZ p m).neg_mem h2
  rw [mem_pPowZ_iff_mul_le_one] at hsub
  let z : ℤ_[p] := ⟨(p : ℚ_[p]) ^ (-m) * (b' - q.out), hsub⟩
  let r : ZMod p := PadicInt.toZMod z
  refine ⟨r, ?_⟩
  simp only [btChild]
  refine Sigma.ext rfl (heq_of_eq ?_)
  rw [QuotientAddGroup.eq, mem_pPowZ_iff_mul_le_one]
  have hspec : z - (ZMod.cast r : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    PadicInt.toZMod_spec z
  have hnorm_lt : ‖z - (ZMod.cast r : ℤ_[p])‖ < 1 := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff] at hspec
    exact lt_of_le_of_ne (PadicInt.norm_le_one _) hspec
  have hnorm_le : ‖((z - (ZMod.cast r : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    have hcoe : ‖((z - (ZMod.cast r : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ < 1 := hnorm_lt
    by_cases hz0 : ((z - (ZMod.cast r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) = 0
    · simp [hz0, inv_nonneg.mpr (le_of_lt (padic_p_pos_real (p := p)))]
    · rw [Padic.norm_eq_zpow_neg_valuation hz0] at hcoe ⊢
      have h1 : (p : ℝ) ^ (-((z - (ZMod.cast r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation) <
          (p : ℝ) ^ (0 : ℤ) := by simpa using hcoe
      have h2 := (zpow_lt_zpow_iff_right₀ (padic_p_gt_one_real (p := p))).mp h1
      have h3 : -((z - (ZMod.cast r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]).valuation ≤ -1 := by omega
      simpa using zpow_le_zpow_right₀ (le_of_lt (padic_p_gt_one_real (p := p))) h3
  have hcast : ((ZMod.cast r : ℤ_[p]) : ℚ_[p]) = (ZMod.val r : ℚ_[p]) := by
    rw [ZMod.cast_eq_val (R := ℤ_[p]), PadicInt.coe_natCast]
  have hp : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero
  have hcalc : (p : ℚ_[p]) ^ (-(m + 1)) * (-(q.out + (ZMod.val r : ℚ_[p]) * (p : ℚ_[p]) ^ m) + b') =
      (p : ℚ_[p])⁻¹ * ((z - (ZMod.cast r : ℤ_[p]) : ℤ_[p]) : ℚ_[p]) := by
    rw [PadicInt.coe_sub, hcast]
    change _ = (p : ℚ_[p])⁻¹ * ((p : ℚ_[p]) ^ (-m) * (b' - q.out) - (ZMod.val r : ℚ_[p]))
    have hpow : (p : ℚ_[p]) ^ (-(m + 1)) = (p : ℚ_[p])⁻¹ * (p : ℚ_[p]) ^ (-m) := by
      rw [← zpow_neg_one, ← zpow_add₀ hp]; congr 1; omega
    rw [hpow, mul_assoc]
    congr 1
    have hpm : (p : ℚ_[p]) ^ (-m) * (p : ℚ_[p]) ^ m = 1 := by
      rw [← zpow_add₀ hp, neg_add_cancel, zpow_zero]
    calc (p : ℚ_[p]) ^ (-m) * (-(q.out + (ZMod.val r : ℚ_[p]) * (p : ℚ_[p]) ^ m) + b')
        = (p : ℚ_[p]) ^ (-m) * (b' - q.out) -
          (ZMod.val r : ℚ_[p]) * ((p : ℚ_[p]) ^ (-m) * (p : ℚ_[p]) ^ m) := by ring
      _ = (p : ℚ_[p]) ^ (-m) * (b' - q.out) - (ZMod.val r : ℚ_[p]) := by rw [hpm, mul_one]
  rw [hcalc, norm_mul, norm_inv, padic_norm_p, inv_inv]
  calc (p : ℝ) * ‖((z - (ZMod.cast r : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖
      ≤ (p : ℝ) * (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hnorm_le (le_of_lt (padic_p_pos_real (p := p)))
    _ = 1 := mul_inv_cancel₀ (ne_of_gt (padic_p_pos_real (p := p)))

/-- Explicit bijection between the neighbors of `u` and `Option (ZMod p)` (parent + `p` children). -/
noncomputable def btNeighborEquiv (u : BTCoord p) :
    Option (ZMod p) ≃ {v : BTCoord p // Adj p (coordToVertex u) (coordToVertex v)} :=
  Equiv.ofBijective
    (fun o => match o with
      | none => ⟨btParent u, (adj_coord_iff u (btParent u)).mpr (Or.inr rfl)⟩
      | some r => ⟨btChild u r, (adj_coord_iff u (btChild u r)).mpr (Or.inl (btParent_btChild u r).symm)⟩)
    ⟨by
      intro o₁ o₂ h
      cases o₁ <;> cases o₂
      · rfl
      · exfalso
        have hfst := congrArg (fun x => x.1.1) h
        simp [btParent, btChild] at hfst
        omega
      · exfalso
        have hfst := congrArg (fun x => x.1.1) h
        simp [btParent, btChild] at hfst
        omega
      · congr 1
        exact btChild_injective u (congrArg Subtype.val h),
     by
      rintro ⟨v, hv⟩
      rw [adj_coord_iff] at hv
      rcases hv with h | h
      · rcases exists_btChild_of_btParent_eq h.symm with ⟨r, hr⟩
        exact ⟨some r, Subtype.ext hr⟩
      · exact ⟨none, Subtype.ext h.symm⟩⟩

/-- The Bruhat-Tits tree as a `SimpleGraph` on `Vertex p`. -/
def BTGraph (p : ℕ) [Fact p.Prime] : SimpleGraph (Vertex p) where
  Adj u v := Adj p u v
  symm := ⟨fun u v h => by
    have h1 : coordToVertex ((vertexEquiv p).symm u) = u := (vertexEquiv p).apply_symm_apply u
    have h2 : coordToVertex ((vertexEquiv p).symm v) = v := (vertexEquiv p).apply_symm_apply v
    rw [← h1, ← h2] at h ⊢
    rw [adj_coord_iff] at h ⊢
    exact h.symm⟩
  loopless := ⟨fun u h => by
    have h1 : coordToVertex ((vertexEquiv p).symm u) = u := (vertexEquiv p).apply_symm_apply u
    rw [← h1] at h
    rw [adj_coord_iff] at h
    rcases h with h | h <;> (have := congrArg Sigma.fst h; simp [btParent] at this; omega)⟩

noncomputable def btGraph_neighbor_equiv (v : Vertex p) :
    Option (ZMod p) ≃ {w : Vertex p // (BTGraph p).Adj v w} :=
  (btNeighborEquiv ((vertexEquiv p).symm v)).trans
    { toFun := fun w => ⟨coordToVertex w.1, by
        change Adj p v (coordToVertex w.1)
        let y := w.1
        have hw : Adj p (coordToVertex ((vertexEquiv p).symm v)) (coordToVertex y) := w.2
        have hv : coordToVertex ((vertexEquiv p).symm v) = v := (vertexEquiv p).apply_symm_apply v
        rwa [hv] at hw⟩
      invFun := fun w => ⟨(vertexEquiv p).symm w.1, by
        have hv : coordToVertex ((vertexEquiv p).symm v) = v := (vertexEquiv p).apply_symm_apply v
        have hw : coordToVertex ((vertexEquiv p).symm w.1) = w.1 := (vertexEquiv p).apply_symm_apply w.1
        rw [hv, hw]; exact w.2⟩
      left_inv := fun w => Subtype.ext ((vertexEquiv p).symm_apply_apply w.1)
      right_inv := fun w => Subtype.ext ((vertexEquiv p).apply_symm_apply w.1) }

lemma btGraph_degree (v : Vertex p) :
    Nat.card {w : Vertex p // (BTGraph p).Adj v w} = p + 1 := by
  rw [← Nat.card_congr (btGraph_neighbor_equiv v)]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-- Walk from `u` up to `btParent^[k] u` in `BTGraph p`. -/
noncomputable def btParentWalk : ∀ (k : ℕ) (u : BTCoord p),
    (BTGraph p).Walk (coordToVertex u) (coordToVertex (btParent^[k] u))
  | 0, _ => SimpleGraph.Walk.nil
  | k + 1, u =>
      SimpleGraph.Walk.cons
        (show (BTGraph p).Adj (coordToVertex u) (coordToVertex (btParent u)) from
          (adj_coord_iff u (btParent u)).mpr (Or.inr rfl))
        (by simpa [Function.iterate_succ_apply] using btParentWalk k (btParent u))

lemma btParent_iterate_mk (k : ℕ) (m : ℤ) (b : ℚ_[p]) :
    btParent^[k] ⟨m, QuotientAddGroup.mk b⟩ = ⟨m - k, QuotientAddGroup.mk b⟩ := by
  induction k generalizing m with
  | zero =>
    exact btCoord_mk_eq (by omega) (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply, btParent_mk, ih]
    exact btCoord_mk_eq (by push_cast; omega) (by simp)

lemma btGraph_connected (p : ℕ) [Fact p.Prime] : (BTGraph p).Connected := by
  refine SimpleGraph.Connected.mk fun u v => ?_
  rw [← (vertexEquiv p).apply_symm_apply u, ← (vertexEquiv p).apply_symm_apply v]
  change (BTGraph p).Reachable (coordToVertex _) (coordToVertex _)
  rcases (vertexEquiv p).symm u with ⟨m₁, q₁⟩
  rcases (vertexEquiv p).symm v with ⟨m₂, q₂⟩
  induction q₁ using QuotientAddGroup.induction_on with | H b₁ =>
  induction q₂ using QuotientAddGroup.induction_on with | H b₂ =>
  let M : ℤ := min (min m₁ m₂) (b₁ - b₂).valuation
  let k₁ : ℕ := (m₁ - M).toNat
  let k₂ : ℕ := (m₂ - M).toNat
  have hk₁ : m₁ - k₁ = M := by
    have : M ≤ m₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    omega
  have hk₂ : m₂ - k₂ = M := by
    have : M ≤ m₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    omega
  have hM : b₂ - b₁ ∈ pPowZ p M := by
    rw [mem_pPowZ_iff]
    by_cases h0 : b₁ - b₂ = 0
    · have : b₂ - b₁ = 0 := by linear_combination -h0
      simp [this, zpow_nonneg (le_of_lt (padic_p_pos_real (p := p)))]
    · rw [norm_sub_rev, Padic.norm_eq_zpow_neg_valuation h0]
      have hle : M ≤ (b₁ - b₂).valuation := min_le_right _ _
      exact zpow_le_zpow_right₀ (le_of_lt (padic_p_gt_one_real (p := p))) (by omega)
  have hmeet : btParent^[k₁] (⟨m₁, QuotientAddGroup.mk b₁⟩ : BTCoord p) =
      btParent^[k₂] (⟨m₂, QuotientAddGroup.mk b₂⟩ : BTCoord p) := by
    rw [btParent_iterate_mk, btParent_iterate_mk, hk₁, hk₂]
    refine Sigma.ext rfl (heq_of_eq ?_)
    rw [QuotientAddGroup.eq]
    simpa [sub_eq_neg_add] using hM
  have w₁ := btParentWalk k₁ ⟨m₁, QuotientAddGroup.mk b₁⟩
  have w₂ := btParentWalk k₂ ⟨m₂, QuotientAddGroup.mk b₂⟩
  rw [← hmeet] at w₂
  exact ⟨w₁.append w₂.reverse⟩

lemma btGraph_isAcyclic (p : ℕ) [Fact p.Prime] : (BTGraph p).IsAcyclic := by
  classical
  intro v c hc
  let ht : Vertex p → ℤ := fun x => ((vertexEquiv p).symm x).1
  let L : List (Vertex p) := c.support.tail
  have hlen : L.length = c.length := by simp [L, SimpleGraph.Walk.length_support]
  have hlen3 : 3 ≤ L.length := by rw [hlen]; exact hc.three_le_length
  have hLne : L ≠ [] := by
    intro h; rw [h] at hlen3; simp at hlen3
  have : Nonempty (Fin L.length) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j : Fin L.length => ht (L[j.1]'j.2))
  let w : Vertex p := L[i.1]'i.2
  have hw_mem : w ∈ c.support := List.mem_of_mem_tail (List.getElem_mem _)
  let c' := c.rotate w hw_mem
  have hc' : c'.IsCycle := hc.rotate hw_mem
  have hv_mem_L : v ∈ L := by
    have hlast : c.support.getLast (SimpleGraph.Walk.support_ne_nil c) = v :=
      SimpleGraph.Walk.getLast_support c
    have hcons : c.support = v :: L := by
      cases hs : c.support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil c)
      | cons a tl =>
        have ha : a = v := by
          have := SimpleGraph.Walk.head_support c
          simp [hs] at this; exact this
        have htl : tl = L := by simp [L, hs]
        rw [ha, htl]
    have hLlast : L.getLast hLne = v := by
      simpa [hcons, List.getLast_cons hLne] using hlast
    rw [← hLlast]
    exact List.getLast_mem hLne
  have hmax : ∀ x ∈ c'.support, ht x ≤ ht w := by
    intro x hx
    have hx' : x ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff c w hw_mem).mp hx
    have hxL : x ∈ L := by
      have hcons : c.support = v :: L := by
        cases hs : c.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil c)
        | cons a tl =>
          have ha : a = v := by
            have := SimpleGraph.Walk.head_support c
            simp [hs] at this; exact this
          rw [ha]; simp [L, hs]
      rw [hcons, List.mem_cons] at hx'
      rcases hx' with rfl | hxL
      · exact hv_mem_L
      · exact hxL
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hxL
    exact hi ⟨j, hj⟩
  cases hc'_eq : c' with
  | nil => exact hc'.ne_nil hc'_eq
  | cons hadj1 p₁ =>
    rename_i x₁
    have hp1_len : 2 ≤ p₁.length := by
      have := hc'.three_le_length
      rw [hc'_eq] at this
      simp at this
      omega
    cases hrev : p₁.reverse with
    | nil =>
      have := congrArg SimpleGraph.Walk.length hrev
      simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
      omega
    | cons hadj2' p₂ =>
      rename_i x₂
      have hx1_mem : x₁ ∈ c'.support := by rw [hc'_eq]; simp
      have hx2_mem : x₂ ∈ c'.support := by
        rw [hc'_eq]
        refine List.mem_cons_of_mem w ?_
        have : x₂ ∈ p₁.reverse.support := by rw [hrev]; simp
        simpa [SimpleGraph.Walk.support_reverse] using this
      have hpar : ∀ x : Vertex p, (BTGraph p).Adj w x → ht x ≤ ht w →
          (vertexEquiv p).symm x = btParent ((vertexEquiv p).symm w) := by
        intro x hadj hle
        have hcoord : Adj p (coordToVertex ((vertexEquiv p).symm w))
            (coordToVertex ((vertexEquiv p).symm x)) := by
          have h1 : coordToVertex ((vertexEquiv p).symm w) = w := (vertexEquiv p).apply_symm_apply w
          have h2 : coordToVertex ((vertexEquiv p).symm x) = x := (vertexEquiv p).apply_symm_apply x
          rw [h1, h2]; exact hadj
        rw [adj_coord_iff] at hcoord
        rcases hcoord with h1 | h2
        · exfalso
          have := congrArg Sigma.fst h1
          simp only [btParent] at this
          change ht w = ht x - 1 at this
          omega
        · exact h2
      have hx1_eq := hpar x₁ hadj1 (hmax x₁ hx1_mem)
      have hx2_eq := hpar x₂ hadj2' (hmax x₂ hx2_mem)
      have hx12 : x₁ = x₂ := (vertexEquiv p).symm.injective (hx1_eq.trans hx2_eq.symm)
      have hnodup : p₁.reverse.support.Nodup := by
        have h := hc'.support_nodup
        rw [hc'_eq] at h
        have h1 : p₁.support.Nodup := by simpa using h
        rw [SimpleGraph.Walk.support_reverse]
        exact List.nodup_reverse.mpr h1
      rw [hrev] at hnodup
      have hp2_ne : p₂.length ≠ 0 := by
        have := congrArg SimpleGraph.Walk.length hrev
        simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this
        omega
      have hx1_mem_p2 : x₁ ∈ p₂.support.tail := by
        have hlast : p₂.support.getLast (SimpleGraph.Walk.support_ne_nil p₂) = x₁ :=
          SimpleGraph.Walk.getLast_support p₂
        cases hs : p₂.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p₂)
        | cons a tl =>
          have htl_ne : tl ≠ [] := by
            intro hnil
            have hlen_s := SimpleGraph.Walk.length_support p₂
            rw [hs, hnil] at hlen_s
            simp only [List.length_cons, List.length_nil] at hlen_s
            omega
          have htl_last : tl.getLast htl_ne = x₁ := by
            simpa [hs, List.getLast_cons htl_ne] using hlast
          rw [← htl_last]
          exact List.getLast_mem htl_ne
      simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
      have hx2_in : x₂ ∈ p₂.support := by
        cases hs : p₂.support with
        | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p₂)
        | cons a tl =>
          have ha : a = x₂ := by
            have := SimpleGraph.Walk.head_support p₂
            simp [hs] at this; exact this
          rw [ha]; simp
      -- Wait: `p₂.support = x₂ :: p₂.support.tail`, and `x₁ ∈ p₂.support.tail`, and `x₁ = x₂`, contradicting `p₂.support.Nodup`!
      have hp2_nodup : p₂.support.Nodup := hnodup.2
      cases hs : p₂.support with
      | nil => exact absurd hs (SimpleGraph.Walk.support_ne_nil p₂)
      | cons a tl =>
        have ha : a = x₂ := by
          have := SimpleGraph.Walk.head_support p₂
          simp [hs] at this; exact this
        rw [hs, ha, List.nodup_cons] at hp2_nodup
        rw [hs, List.tail_cons] at hx1_mem_p2
        exact hp2_nodup.1 (hx12 ▸ hx1_mem_p2)

lemma btGraph_isTree (p : ℕ) [Fact p.Prime] : (BTGraph p).IsTree :=
  ⟨btGraph_connected p, btGraph_isAcyclic p⟩

lemma countable_vertex (p : ℕ) [Fact p.Prime] : Countable (Vertex p) := by
  let v₀ : Vertex p := (1 : PGL2 p)
  let ball : ℕ → Set (Vertex p) := fun n =>
    {v | ∃ w : (BTGraph p).Walk v₀ v, w.length ≤ n}
  have hfin : ∀ n, (ball n).Finite := by
    intro n
    induction n with
    | zero =>
      have : ball 0 = {v₀} := by
        ext v
        simp only [ball, Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.le_zero]
        constructor
        · rintro ⟨w, hw⟩
          exact (SimpleGraph.Walk.eq_of_length_eq_zero hw).symm
        · rintro rfl
          exact ⟨SimpleGraph.Walk.nil, rfl⟩
      rw [this]
      exact Set.finite_singleton v₀
    | succ n ih =>
      have hsub : ball (n + 1) ⊆ ball n ∪ ⋃ u ∈ ball n, {v | (BTGraph p).Adj u v} := by
        intro v ⟨w, hw⟩
        by_cases hle : w.length ≤ n
        · exact Or.inl ⟨w, hle⟩
        · right
          cases hrev : w.reverse with
          | nil =>
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_nil] at this
            omega
          | cons hadj p' =>
            rename_i u
            refine Set.mem_biUnion (x := u) ?_ hadj.symm
            refine ⟨p'.reverse, ?_⟩
            have := congrArg SimpleGraph.Walk.length hrev
            simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at this ⊢
            omega
      refine Set.Finite.subset (ih.union (ih.biUnion fun u _ => ?_)) hsub
      have : Finite {v : Vertex p // (BTGraph p).Adj u v} :=
        Finite.of_equiv (Option (ZMod p)) (btGraph_neighbor_equiv u)
      exact Set.finite_coe_iff.mp this
  have huniv : (Set.univ : Set (Vertex p)) = ⋃ n : ℕ, ball n := by
    ext v
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff, ball, Set.mem_ofPred_eq]
    obtain ⟨w⟩ := (btGraph_connected p) v₀ v
    exact ⟨w.length, w, le_rfl⟩
  have hcnt : (Set.univ : Set (Vertex p)).Countable := by
    rw [huniv]
    exact Set.countable_iUnion fun n => (hfin n).countable
  exact Set.countable_univ_iff.mp hcnt

lemma countable_orientedEdge (p : ℕ) [Fact p.Prime] : Countable (OrientedEdge p) := by
  have := countable_vertex p
  exact Subtype.countable

end Section2

section Section3

variable {p : ℕ} [Fact p.Prime]

lemma pgl2_generated_by_K_sElem (p : ℕ) [Fact p.Prime] :
    Subgroup.closure ((K p : Set (PGL2 p)) ∪ {sElem p}) = ⊤ := by
  let H : Subgroup (PGL2 p) := Subgroup.closure ((K p : Set (PGL2 p)) ∪ {sElem p})
  have hK : ∀ k ∈ K p, k ∈ H := fun k hk => Subgroup.subset_closure (Or.inl hk)
  have hs : sElem p ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have hwalk : ∀ (v₁ v₂ : Vertex p) (w : (BTGraph p).Walk v₁ v₂),
      v₂ = ((1 : PGL2 p) : Vertex p) → ∀ g : PGL2 p, (g : Vertex p) = v₁ → g ∈ H := by
    intro v₁ v₂ w
    induction w with
    | nil =>
      intro hv g hg
      rw [hv] at hg
      have hgK : g ∈ K p := by
        have := QuotientGroup.eq.mp hg.symm
        simpa using this
      exact hK g hgK
    | cons hadj w' ih =>
      rename_i u v' v₂'
      intro hv g hg
      rcases hadj with ⟨x, hx1, hx2⟩
      have hxs : x * sElem p ∈ H := ih hv (x * sElem p) hx2.symm
      have hx : x ∈ H := by
        have := H.mul_mem hxs hs
        simpa [mul_assoc, sElem_mul_self] using this
      have hxgK : x⁻¹ * g ∈ K p := QuotientGroup.eq.mp (hx1.symm.trans hg.symm)
      have := H.mul_mem hx (hK _ hxgK)
      simpa [mul_assoc] using this
  rw [eq_top_iff]
  intro g _
  obtain ⟨w⟩ := (btGraph_connected p) (g : Vertex p) ((1 : PGL2 p) : Vertex p)
  exact hwalk _ _ w rfl g rfl

lemma isMulRightInvariant_PGL2 [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have := t2Space_PGL2 p
  have := locallyCompactSpace_PGL2 p
  have := secondCountableTopology_PGL2 p
  let U : Subgroup (PGL2 p) :=
    { carrier := {g : PGL2 p | Measure.map (· * g) μ = μ}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change Measure.map (· * (a * b)) μ = μ
        have hcomp : (fun x : PGL2 p => x * (a * b)) = (· * b) ∘ (· * a) := by
          ext x; simp [mul_assoc]
        rw [hcomp, ← Measure.map_map (continuous_mul_const b).measurable
          (continuous_mul_const a).measurable, ha, hb]
      inv_mem' := by
        intro a ha
        change Measure.map (· * a⁻¹) μ = μ
        have hcomp : (· * a⁻¹) ∘ (· * a) = (id : PGL2 p → PGL2 p) := by
          ext x; simp [mul_assoc]
        calc Measure.map (· * a⁻¹) μ
            = Measure.map (· * a⁻¹) (Measure.map (· * a) μ) := by rw [ha]
          _ = Measure.map ((· * a⁻¹) ∘ (· * a)) μ :=
              Measure.map_map (continuous_mul_const a⁻¹).measurable
                (continuous_mul_const a).measurable
          _ = μ := by rw [hcomp, Measure.map_id] }
  have hmap_haar : ∀ g : PGL2 p, (Measure.map (· * g) μ).IsHaarMeasure := by
    intro g
    have hmul : (Measure.map (· * g) μ).IsMulLeftInvariant := ⟨fun a => by
      rw [Measure.map_map (continuous_const_mul a).measurable (continuous_mul_const g).measurable]
      have hcomm : (a * ·) ∘ (· * g) = (· * g) ∘ (a * ·) := by ext x; simp [mul_assoc]
      rw [hcomm, ← Measure.map_map (continuous_mul_const g).measurable
        (continuous_const_mul a).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
    have hfin : IsFiniteMeasureOnCompacts (Measure.map (· * g) μ) := ⟨fun C hC => by
      rw [Measure.map_apply (continuous_mul_const g).measurable hC.isClosed.measurableSet]
      have hpre : (· * g) ⁻¹' C = (· * g⁻¹) '' C := by
        ext x; simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hx => ⟨x * g, hx, by simp [mul_assoc]⟩,
          by rintro ⟨y, hy, rfl⟩; simpa [mul_assoc] using hy⟩
      rw [hpre]
      exact (hC.image (continuous_mul_const g⁻¹)).measure_lt_top⟩
    have hpos : (Measure.map (· * g) μ).IsOpenPosMeasure := ⟨fun V hV hne => by
      rw [Measure.map_apply (continuous_mul_const g).measurable hV.measurableSet]
      have hpre_open : IsOpen ((· * g) ⁻¹' V) := hV.preimage (continuous_mul_const g)
      rcases hne with ⟨y, hy⟩
      exact (hpre_open.measure_pos μ ⟨y * g⁻¹, by simpa [mul_assoc] using hy⟩).ne'⟩
    exact { toIsMulLeftInvariant := hmul, toIsFiniteMeasureOnCompacts := hfin, toIsOpenPosMeasure := hpos }
  have hK_le : (K p : Set (PGL2 p)) ⊆ U := by
    intro k hk
    have := hmap_haar k
    have hsmul := Measure.isMulLeftInvariant_eq_smul (Measure.map (· * k) μ) μ
    have hK_eval := congrArg (fun ν : Measure (PGL2 p) => ν (K p : Set (PGL2 p))) hsmul
    rw [Measure.map_apply (continuous_mul_const k).measurable (isOpen_K p).measurableSet] at hK_eval
    have hpre : (· * k) ⁻¹' (K p : Set (PGL2 p)) = (K p : Set (PGL2 p)) := by
      ext x; exact (K p).mul_mem_cancel_right hk
    rw [hpre] at hK_eval
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hK_eval
    have hc1 : (Measure.haarScalarFactor (Measure.map (· * k) μ) μ : ENNReal) = 1 :=
      (ENNReal.mul_eq_right (measure_K_pos μ).ne' (measure_K_ne_top μ)).mp hK_eval.symm
    have hEq : Measure.map (· * k) μ = μ := by
      have hc1' : Measure.haarScalarFactor (Measure.map (· * k) μ) μ = 1 := by
        exact_mod_cast hc1
      rw [hsmul, hc1', one_smul]
    exact hEq
  have hs_mem : sElem p ∈ U := by
    have := hmap_haar (sElem p)
    have hsmul := Measure.isMulLeftInvariant_eq_smul (Measure.map (· * sElem p) μ) μ
    set c : NNReal := Measure.haarScalarFactor (Measure.map (· * sElem p) μ) μ
    have hsq : Measure.map (· * (sElem p * sElem p)) μ = (c * c) • μ := by
      have hcomp : (fun x : PGL2 p => x * (sElem p * sElem p)) =
          (· * sElem p) ∘ (· * sElem p) := by ext x; simp [mul_assoc]
      rw [hcomp, ← Measure.map_map (continuous_mul_const (sElem p)).measurable
        (continuous_mul_const (sElem p)).measurable, hsmul, Measure.map_smul, hsmul, smul_smul]
    rw [sElem_mul_self] at hsq
    have hsq' : μ = (c * c) • μ := by
      simpa only [mul_one, Measure.map_id'] using hsq
    have hK_eval := congrArg (fun ν : Measure (PGL2 p) => ν (K p : Set (PGL2 p))) hsq'
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hK_eval
    have hcc1 : ((c * c : NNReal) : ENNReal) = 1 :=
      (ENNReal.mul_eq_right (measure_K_pos μ).ne' (measure_K_ne_top μ)).mp hK_eval.symm
    have hcc1' : c * c = 1 := by exact_mod_cast hcc1
    have hc1 : c = 1 := by
      apply NNReal.eq
      have hreal : (c : ℝ) * (c : ℝ) = 1 := by exact_mod_cast congrArg NNReal.toReal hcc1'
      change (c : ℝ) = 1
      nlinarith [sq_nonneg ((c : ℝ) - 1), hreal, c.coe_nonneg]
    change Measure.map (· * sElem p) μ = μ
    rw [hsmul, hc1, one_smul]
  have hU_top : U = ⊤ := by
    rw [eq_top_iff, ← pgl2_generated_by_K_sElem p, Subgroup.closure_le]
    intro g hg
    rcases hg with hk | hs
    · exact hK_le hk
    · rw [Set.mem_singleton_iff] at hs; rw [hs]; exact hs_mem
  exact ⟨fun g => show g ∈ U from hU_top.symm ▸ Subgroup.mem_top g⟩

lemma isInvInvariant_PGL2 [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  have := t2Space_PGL2 p
  have := locallyCompactSpace_PGL2 p
  have := secondCountableTopology_PGL2 p
  have := isMulRightInvariant_PGL2 μ
  have hinv_left : (Measure.map Inv.inv μ).IsMulLeftInvariant := ⟨fun a => by
    rw [Measure.map_map (continuous_const_mul a).measurable continuous_inv.measurable]
    have hcomm : (a * ·) ∘ Inv.inv = Inv.inv ∘ (· * a⁻¹) := by
      ext x; simp [mul_inv_rev]
    rw [hcomm, ← Measure.map_map continuous_inv.measurable (continuous_mul_const a⁻¹).measurable,
      Measure.IsMulRightInvariant.map_mul_right_eq_self]⟩
  have hinv_fin : IsFiniteMeasureOnCompacts (Measure.map Inv.inv μ) := ⟨fun C hC => by
    rw [Measure.map_apply continuous_inv.measurable hC.isClosed.measurableSet]
    have hpre : Inv.inv ⁻¹' C = Inv.inv '' C := by
      ext x; exact ⟨fun hx => ⟨x⁻¹, hx, inv_inv x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [hpre]
    exact (hC.image continuous_inv).measure_lt_top⟩
  have hinv_pos : (Measure.map Inv.inv μ).IsOpenPosMeasure := ⟨fun V hV hne => by
    rw [Measure.map_apply continuous_inv.measurable hV.measurableSet]
    rcases hne with ⟨y, hy⟩
    exact ((hV.preimage continuous_inv).measure_pos μ ⟨y⁻¹, by simpa using hy⟩).ne'⟩
  have : (Measure.map Inv.inv μ).IsHaarMeasure :=
    { toIsMulLeftInvariant := hinv_left, toIsFiniteMeasureOnCompacts := hinv_fin,
      toIsOpenPosMeasure := hinv_pos }
  have hsmul := Measure.isMulLeftInvariant_eq_smul (Measure.map Inv.inv μ) μ
  have hK_eval := congrArg (fun ν : Measure (PGL2 p) => ν (K p : Set (PGL2 p))) hsmul
  rw [Measure.map_apply continuous_inv.measurable (isOpen_K p).measurableSet] at hK_eval
  have hpre : Inv.inv ⁻¹' (K p : Set (PGL2 p)) = (K p : Set (PGL2 p)) := by
    ext x; exact (K p).inv_mem_iff
  rw [hpre] at hK_eval
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hK_eval
  have hc1 : (Measure.haarScalarFactor (Measure.map Inv.inv μ) μ : ENNReal) = 1 :=
    (ENNReal.mul_eq_right (measure_K_pos μ).ne' (measure_K_ne_top μ)).mp hK_eval.symm
  have hc1' : Measure.haarScalarFactor (Measure.map Inv.inv μ) μ = 1 := by exact_mod_cast hc1
  exact ⟨by rw [Measure.inv, hsmul, hc1', one_smul]⟩

/-- The base oriented edge `e₀ = (1 · K, s · K)` of the Bruhat-Tits tree. -/
noncomputable def baseEdge (p : ℕ) [Fact p.Prime] : OrientedEdge p :=
  ⟨((1 : PGL2 p), (sElem p : PGL2 p)), ⟨1, rfl, by simp⟩⟩

/-- The Iwahori subgroup `I = K ∩ s K s⁻¹` (stabilizer of `baseEdge p`). -/
noncomputable def I (p : ℕ) [Fact p.Prime] : Subgroup (PGL2 p) :=
  K p ⊓ Subgroup.map (MulAut.conj (sElem p)).toMonoidHom (K p)

lemma mem_I_iff (g : PGL2 p) :
    g ∈ I p ↔ g ∈ K p ∧ sElem p * g * sElem p ∈ K p := by
  simp only [I, Subgroup.mem_inf, Subgroup.mem_map]
  constructor
  · rintro ⟨hg, k, hk, hconj⟩
    refine ⟨hg, ?_⟩
    have h1 : sElem p * k * sElem p = g := by
      simpa [MulAut.conj_apply, sElem_inv] using hconj
    rw [← h1]
    have : sElem p * (sElem p * k * sElem p) * sElem p = k := by
      rw [← mul_assoc, ← mul_assoc, sElem_mul_self, one_mul, mul_assoc, sElem_mul_self, mul_one]
    rwa [this]
  · rintro ⟨hg, hconj⟩
    refine ⟨hg, sElem p * g * sElem p, hconj, ?_⟩
    change sElem p * (sElem p * g * sElem p) * (sElem p)⁻¹ = g
    rw [sElem_inv, ← mul_assoc, ← mul_assoc, sElem_mul_self, one_mul, mul_assoc,
      sElem_mul_self, mul_one]

lemma smulEdge_baseEdge_fst (g : PGL2 p) :
    (smulEdge g (baseEdge p)).1.1 = (g : Vertex p) := by
  change ((g * 1 : PGL2 p) : Vertex p) = (g : Vertex p)
  rw [mul_one]

lemma smulEdge_baseEdge_snd (g : PGL2 p) :
    (smulEdge g (baseEdge p)).1.2 = ((g * sElem p : PGL2 p) : Vertex p) := rfl

lemma mem_I_iff_smulEdge_baseEdge (g : PGL2 p) :
    g ∈ I p ↔ smulEdge g (baseEdge p) = baseEdge p := by
  rw [mem_I_iff]
  constructor
  · rintro ⟨hg, hconj⟩
    apply Subtype.ext
    apply Prod.ext
    · rw [smulEdge_baseEdge_fst]
      change (g : Vertex p) = (1 : PGL2 p)
      rw [QuotientGroup.eq]; simpa using (K p).inv_mem hg
    · rw [smulEdge_baseEdge_snd]
      change ((g * sElem p : PGL2 p) : Vertex p) = (sElem p : PGL2 p)
      rw [QuotientGroup.eq]
      have : (g * sElem p)⁻¹ * sElem p = (sElem p * g * sElem p)⁻¹ := by
        simp [mul_inv_rev, sElem_inv, mul_assoc]
      rw [this]
      exact (K p).inv_mem hconj
  · intro heq
    have h1 : (g : Vertex p) = (1 : PGL2 p) := by
      have h := congrArg (fun e : OrientedEdge p => e.1.1) heq
      rw [smulEdge_baseEdge_fst] at h
      exact h
    have h2 : ((g * sElem p : PGL2 p) : Vertex p) = (sElem p : PGL2 p) := by
      have h := congrArg (fun e : OrientedEdge p => e.1.2) heq
      rw [smulEdge_baseEdge_snd] at h
      exact h
    rw [QuotientGroup.eq] at h1 h2
    refine ⟨by simpa using (K p).inv_mem h1, ?_⟩
    have : (g * sElem p)⁻¹ * sElem p = (sElem p * g * sElem p)⁻¹ := by
      simp [mul_inv_rev, sElem_inv, mul_assoc]
    rw [this] at h2
    exact (K p).inv_mem_iff.mp h2

lemma isOpen_I (p : ℕ) [Fact p.Prime] : IsOpen (I p : Set (PGL2 p)) := by
  have heq : (I p : Set (PGL2 p)) =
      (K p : Set (PGL2 p)) ∩ (fun g => sElem p * g * sElem p) ⁻¹' (K p : Set (PGL2 p)) := by
    ext g; exact mem_I_iff g
  rw [heq]
  exact (isOpen_K p).inter ((isOpen_K p).preimage
    ((continuous_const.mul continuous_id).mul continuous_const))

lemma smulEdge_baseEdge_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (fun g : PGL2 p => smulEdge g (baseEdge p)) := by
  rintro ⟨⟨u, v⟩, g, h1, h2⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · rw [smulEdge_baseEdge_fst]; exact h1.symm
  · rw [smulEdge_baseEdge_snd]; exact h2.symm

lemma smulEdge_baseEdge_eq_iff (g₁ g₂ : PGL2 p) :
    smulEdge g₁ (baseEdge p) = smulEdge g₂ (baseEdge p) ↔ g₁⁻¹ * g₂ ∈ I p := by
  rw [mem_I_iff_smulEdge_baseEdge]
  have h1 : ∀ a b : PGL2 p, smulEdge a (smulEdge b (baseEdge p)) = smulEdge (a * b) (baseEdge p) := by
    intro a b; apply Subtype.ext; apply Prod.ext <;> simp [smulEdge, mul_smul]
  have h1' : smulEdge (1 : PGL2 p) (baseEdge p) = baseEdge p := by
    apply Subtype.ext; apply Prod.ext <;> simp [smulEdge]
  constructor
  · intro h
    have h' := congrArg (smulEdge g₁⁻¹) h
    rw [h1, h1, inv_mul_cancel, h1'] at h'
    exact h'.symm
  · intro h
    have h' := congrArg (smulEdge g₁) h
    rw [h1, mul_inv_cancel_left] at h'
    exact h'.symm

/-- Bijection between `K p ⧸ (I p).subgroupOf (K p)` and neighbors of `1 · K`. -/
noncomputable def K_mod_I_equiv (p : ℕ) [Fact p.Prime] :
    (K p ⧸ (I p).subgroupOf (K p)) ≃ {w : Vertex p // (BTGraph p).Adj ((1 : PGL2 p) : Vertex p) w} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun k : K p => (⟨((k.1 * sElem p : PGL2 p) : Vertex p),
        ⟨k.1, by
          symm
          change (k.1 : Vertex p) = (1 : PGL2 p)
          rw [QuotientGroup.eq]; simp [(K p).inv_mem k.2],
          rfl⟩⟩ : {w : Vertex p // (BTGraph p).Adj ((1 : PGL2 p) : Vertex p) w}))
      (by
        intro k₁ k₂ h
        have hk : (k₁⁻¹ * k₂ : K p) ∈ (I p).subgroupOf (K p) :=
          (QuotientGroup.leftRel_apply).mp h
        have hI : k₁.1⁻¹ * k₂.1 ∈ I p := hk
        have heq := (smulEdge_baseEdge_eq_iff k₁.1 k₂.1).mpr hI
        apply Subtype.ext
        simpa [smulEdge_baseEdge_snd] using congrArg (fun e : OrientedEdge p => e.1.2) heq))
    ⟨by
      intro q₁ q₂ h
      induction q₁ using QuotientGroup.induction_on with | H k₁ =>
      induction q₂ using QuotientGroup.induction_on with | H k₂ =>
      have hsnd : ((k₁.1 * sElem p : PGL2 p) : Vertex p) = ((k₂.1 * sElem p : PGL2 p) : Vertex p) :=
        congrArg Subtype.val h
      have hfst : (k₁.1 : Vertex p) = (k₂.1 : Vertex p) := by
        rw [QuotientGroup.eq]; exact (K p).mul_mem ((K p).inv_mem k₁.2) k₂.2
      have hedge : smulEdge k₁.1 (baseEdge p) = smulEdge k₂.1 (baseEdge p) := by
        apply Subtype.ext; apply Prod.ext
        · rw [smulEdge_baseEdge_fst, smulEdge_baseEdge_fst]; exact hfst
        · rw [smulEdge_baseEdge_snd, smulEdge_baseEdge_snd]; exact hsnd
      rw [QuotientGroup.eq]
      exact (smulEdge_baseEdge_eq_iff k₁.1 k₂.1).mp hedge,
     by
      rintro ⟨w, g, h1, h2⟩
      have hgK : g ∈ K p := by
        have := QuotientGroup.eq.mp h1
        simpa using this
      refine ⟨QuotientGroup.mk ⟨g, hgK⟩, ?_⟩
      apply Subtype.ext
      exact h2.symm⟩

lemma measure_K_eq_mul_measure_I [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    μ (K p : Set (PGL2 p)) = (p + 1 : ENNReal) * μ (I p : Set (PGL2 p)) := by
  let e : Option (ZMod p) ≃ (K p ⧸ (I p).subgroupOf (K p)) :=
    (btGraph_neighbor_equiv ((1 : PGL2 p) : Vertex p)).trans (K_mod_I_equiv p).symm
  let rep : Option (ZMod p) → K p := fun o => Quotient.out (e o)
  have hrep : ∀ o, (QuotientGroup.mk (rep o) : K p ⧸ (I p).subgroupOf (K p)) = e o :=
    fun o => Quotient.out_eq (e o)
  have hunion : (K p : Set (PGL2 p)) = ⋃ o : Option (ZMod p), (fun x => (rep o).1 * x) '' (I p : Set (PGL2 p)) := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hg
      let o : Option (ZMod p) := e.symm (QuotientGroup.mk ⟨g, hg⟩)
      refine ⟨o, (rep o).1⁻¹ * g, ?_, by simp⟩
      have hq : (QuotientGroup.mk (rep o) : K p ⧸ (I p).subgroupOf (K p)) =
          QuotientGroup.mk ⟨g, hg⟩ := by rw [hrep]; exact e.apply_symm_apply _
      exact (QuotientGroup.eq.mp hq : (rep o)⁻¹ * ⟨g, hg⟩ ∈ (I p).subgroupOf (K p))
    · rintro ⟨o, x, hx, rfl⟩
      exact (K p).mul_mem (rep o).2 ((mem_I_iff x).mp hx).1
  have hdisj : Pairwise (Function.onFun Disjoint fun o : Option (ZMod p) =>
      (fun x => (rep o).1 * x) '' (I p : Set (PGL2 p))) := by
    intro o₁ o₂ hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro g ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    apply hne
    apply e.injective
    rw [← hrep o₁, ← hrep o₂, QuotientGroup.eq]
    have : (rep o₁).1⁻¹ * (rep o₂).1 = x₁ * x₂⁻¹ := by
      have := congrArg (fun z => (rep o₁).1⁻¹ * z * x₂⁻¹) hEq
      simpa [mul_assoc] using this
    change (rep o₁).1⁻¹ * (rep o₂).1 ∈ I p
    rw [this]
    exact (I p).mul_mem hx₁ ((I p).inv_mem hx₂)
  have hmeas : ∀ o : Option (ZMod p),
      MeasurableSet ((fun x => (rep o).1 * x) '' (I p : Set (PGL2 p))) := fun o =>
    ((Homeomorph.mulLeft (rep o).1).isOpenMap _ (isOpen_I p)).measurableSet
  rw [hunion, measure_iUnion hdisj hmeas]
  have hterm : ∀ o : Option (ZMod p),
      μ ((fun x => (rep o).1 * x) '' (I p : Set (PGL2 p))) = μ (I p : Set (PGL2 p)) := by
    intro o
    have heq : (fun x => (rep o).1 * x) '' (I p : Set (PGL2 p)) =
        ((rep o).1 • (I p : Set (PGL2 p))) := rfl
    rw [heq, measure_smul]
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, nsmul_eq_mul]
  norm_cast

lemma lintegral_smulEdge_eq_tsum [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] (F : OrientedEdge p → ENNReal) :
    ∫⁻ g : PGL2 p, F (smulEdge g (baseEdge p)) ∂μ =
      μ (I p : Set (PGL2 p)) * ∑' e : OrientedEdge p, F e := by
  have := countable_orientedEdge p
  choose rep hrep using smulEdge_baseEdge_surjective (p := p)
  have hunion : (Set.univ : Set (PGL2 p)) =
      ⋃ e : OrientedEdge p, (rep e • (I p : Set (PGL2 p))) := by
    ext g
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    let e := smulEdge g (baseEdge p)
    refine ⟨e, (rep e)⁻¹ * g, ?_, by simp⟩
    exact (smulEdge_baseEdge_eq_iff (rep e) g).mp (hrep e)
  have hdisj : Pairwise (Function.onFun Disjoint fun e : OrientedEdge p =>
      rep e • (I p : Set (PGL2 p))) := by
    intro e₁ e₂ hne
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro g ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    apply hne
    rw [← hrep e₁, ← hrep e₂, smulEdge_baseEdge_eq_iff]
    have : (rep e₁)⁻¹ * rep e₂ = x₁ * x₂⁻¹ := by
      have := congrArg (fun z => (rep e₁)⁻¹ * z * x₂⁻¹) hEq
      simpa [mul_assoc] using this
    rw [this]
    exact (I p).mul_mem hx₁ ((I p).inv_mem hx₂)
  have hmeas : ∀ e : OrientedEdge p, MeasurableSet (rep e • (I p : Set (PGL2 p))) := fun e =>
    ((Homeomorph.mulLeft (rep e)).isOpenMap _ (isOpen_I p)).measurableSet
  rw [← setLIntegral_univ, hunion, lintegral_iUnion hmeas hdisj]
  have hterm : ∀ e : OrientedEdge p,
      ∫⁻ g in rep e • (I p : Set (PGL2 p)), F (smulEdge g (baseEdge p)) ∂μ =
        μ (I p : Set (PGL2 p)) * F e := by
    intro e
    have hconst : ∀ g ∈ rep e • (I p : Set (PGL2 p)),
        F (smulEdge g (baseEdge p)) = F e := by
      rintro g ⟨x, hx, rfl⟩
      congr 1
      have h1 : smulEdge (rep e * x) (baseEdge p) = smulEdge (rep e) (baseEdge p) := by
        rw [smulEdge_baseEdge_eq_iff]
        simpa [mul_assoc] using (I p).inv_mem hx
      change smulEdge (rep e * x) (baseEdge p) = e
      rw [h1]
      exact hrep e
    rw [setLIntegral_congr_fun (hmeas e) hconst, setLIntegral_const, measure_smul, mul_comm]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_left]

end Section3

section Section4

variable {p : ℕ} [Fact p.Prime]

open Classical in
/-- The finite set of `p + 1` oriented edges originating at vertex `v`. -/
noncomputable def outFinset (v : Vertex p) : Finset (OrientedEdge p) :=
  Finset.univ.image fun o : Option (ZMod p) =>
    ⟨(v, (btGraph_neighbor_equiv v o).1), (btGraph_neighbor_equiv v o).2⟩

lemma mem_outFinset_iff (v : Vertex p) (e : OrientedEdge p) :
    e ∈ outFinset v ↔ e.1.1 = v := by
  classical
  simp only [outFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨o, rfl⟩; rfl
  · intro hv
    rcases e with ⟨⟨u, w⟩, hadj⟩
    dsimp only at hv
    subst hv
    refine ⟨(btGraph_neighbor_equiv u).symm ⟨w, hadj⟩, ?_⟩
    apply Subtype.ext
    simp

open Classical in
lemma hasSum_outgoing_iff (f : EdgeL2 p) (v : Vertex p) :
    HasSum (fun e : OrientedEdge p => if e.1.1 = v then f e else 0) 0 ↔
      ∑ e ∈ outFinset v, f e = 0 := by
  have h0 : HasSum (fun e : OrientedEdge p => if e.1.1 = v then f e else 0)
      (∑ e ∈ outFinset v, (if e.1.1 = v then f e else 0)) :=
    hasSum_sum_of_ne_finset_zero fun e he => by
      have hne : e.1.1 ≠ v := by rwa [mem_outFinset_iff] at he
      simp [hne]
  have hEq : (∑ e ∈ outFinset v, (if e.1.1 = v then f e else 0)) = ∑ e ∈ outFinset v, f e :=
    Finset.sum_congr rfl fun e he => by simp [(mem_outFinset_iff v e).mp he]
  rw [hEq] at h0
  exact ⟨fun h => h0.unique h, fun h => h ▸ h0⟩

lemma continuous_evalEdge (e : OrientedEdge p) :
    Continuous (fun f : EdgeL2 p => f e) := by
  let L : EdgeL2 p →ₗ[ℂ] ℂ :=
    { toFun := fun f => f e
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  exact (L.mkContinuous 1 fun f => by
    rw [one_mul]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) f e).continuous

lemma mem_steinbergSubmodule_iff (f : EdgeL2 p) :
    f ∈ steinbergSubmodule p ↔
      (∀ e : OrientedEdge p, f (revEdge e) = -f e) ∧
      (∀ v : Vertex p, ∑ e ∈ outFinset v, f e = 0) := by
  classical
  have h0 : f ∈ steinbergSubmodule p ↔
      (∀ e : OrientedEdge p, f (revEdge e) = -f e) ∧
      (∀ v : Vertex p, HasSum (fun e : OrientedEdge p => if e.1.1 = v then f e else 0) 0) :=
    Iff.rfl
  rw [h0]
  exact and_congr_right fun _ => forall_congr' fun v => hasSum_outgoing_iff f v

lemma isClosed_steinbergSubmodule (p : ℕ) [Fact p.Prime] :
    IsClosed (steinbergSubmodule p : Set (EdgeL2 p)) := by
  have hset : (steinbergSubmodule p : Set (EdgeL2 p)) =
      (⋂ e : OrientedEdge p, {f : EdgeL2 p | f (revEdge e) = -f e}) ∩
      (⋂ v : Vertex p, {f : EdgeL2 p | ∑ e ∈ outFinset v, f e = 0}) := by
    ext f
    simp only [SetLike.mem_coe, mem_steinbergSubmodule_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
  rw [hset]
  refine (isClosed_iInter fun e => isClosed_eq (continuous_evalEdge (revEdge e))
    (continuous_evalEdge e).neg).inter ?_
  refine isClosed_iInter fun v => isClosed_eq ?_ continuous_const
  exact continuous_finsetSum (outFinset v) fun e _ => continuous_evalEdge e

lemma completeSpace_steinbergSubmodule (p : ℕ) [Fact p.Prime] :
    CompleteSpace (steinbergSubmodule p) :=
  (isClosed_steinbergSubmodule p).completeSpace_coe

lemma coord_base_v0 (p : ℕ) [Fact p.Prime] :
    coordToVertex ⟨(0 : ℤ), (0 : ℚ_[p] ⧸ pPowZ p 0)⟩ = ((1 : PGL2 p) : Vertex p) := by
  change coordToVertex ⟨(0 : ℤ), QuotientAddGroup.mk 0⟩ = _
  rw [coordToVertex_mk]
  have h1 : upperMat p 0 0 = 1 := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [upperMat]
  rw [h1]
  rfl

lemma coord_base_v1 (p : ℕ) [Fact p.Prime] :
    coordToVertex ⟨(-1 : ℤ), (0 : ℚ_[p] ⧸ pPowZ p (-1))⟩ = ((sElem p : PGL2 p) : Vertex p) := by
  change coordToVertex ⟨(-1 : ℤ), QuotientAddGroup.mk 0⟩ = _
  rw [coordToVertex_mk]
  have hmul : scalarGL2 (Units.mk0 (p : ℚ_[p]) padic_p_ne_zero) * (upperMat p (-1) 0 * swapMat p) =
      sMat p := by
    apply Units.ext; ext i j
    change ((scalarGL2 (Units.mk0 (p : ℚ_[p]) padic_p_ne_zero)).val *
      ((upperMat p (-1) 0).val * (swapMat p).val)) i j = (sMat p).val i j
    fin_cases i <;> fin_cases j <;>
      simp [scalarGL2, upperMat, swapMat, sMat, Matrix.mul_apply, Fin.sum_univ_two,
        mul_inv_cancel₀ (padic_p_ne_zero (p := p))]
  change (QuotientGroup.mk (QuotientGroup.mk (upperMat p (-1) 0) : PGL2 p) : Vertex p) =
    (QuotientGroup.mk (sElem p) : Vertex p)
  rw [QuotientGroup.eq]
  have hq : (QuotientGroup.mk (upperMat p (-1) 0) : PGL2 p) * QuotientGroup.mk (swapMat p) = sElem p := by
    rw [sElem, ← hmul, QuotientGroup.mk_mul, QuotientGroup.mk_mul]
    have hc1 : (QuotientGroup.mk (scalarGL2 (Units.mk0 (p : ℚ_[p]) padic_p_ne_zero)) : PGL2 p) = 1 := by
      rw [QuotientGroup.eq_one_iff, mem_center_GL2_iff]; exact ⟨_, rfl⟩
    rw [hc1, one_mul]
  rw [← hq, inv_mul_cancel_left]
  exact swapMat_mem_K

/-- The half-tree `T₀` of descendants of `v₀ = 1 · K` in Iwasawa coordinates. -/
def inT0Coord (u : BTCoord p) : Prop :=
  ∃ (k : ℕ) (z : ℤ_[p]), u = ⟨(k : ℤ), QuotientAddGroup.mk (z : ℚ_[p])⟩

/-- The half-tree `T₀` of descendants of `v₀ = 1 · K` as a predicate on `Vertex p`. -/
def inT0 (v : Vertex p) : Prop :=
  inT0Coord ((vertexEquiv p).symm v)

lemma inT0_v0 : inT0 ((1 : PGL2 p) : Vertex p) := by
  rw [inT0, ← coord_base_v0 p]
  change inT0Coord ((vertexEquiv p).symm (vertexEquiv p ⟨0, 0⟩))
  rw [(vertexEquiv p).symm_apply_apply]
  exact ⟨0, 0, rfl⟩

lemma not_inT0_v1 : ¬ inT0 ((sElem p : PGL2 p) : Vertex p) := by
  rw [inT0, ← coord_base_v1 p]
  change ¬ inT0Coord ((vertexEquiv p).symm (vertexEquiv p ⟨-1, 0⟩))
  rw [(vertexEquiv p).symm_apply_apply]
  rintro ⟨k, z, h⟩
  have := congrArg Sigma.fst h
  dsimp only at this
  omega

lemma inT0Coord_btParent_of_pos {u : BTCoord p} (hu : inT0Coord u)
    (hne : u ≠ ⟨(0 : ℤ), (0 : ℚ_[p] ⧸ pPowZ p 0)⟩) : inT0Coord (btParent u) := by
  rcases hu with ⟨k, z, rfl⟩
  cases k with
  | zero =>
    exfalso
    apply hne
    refine btCoord_mk_eq rfl ?_
    rw [mem_pPowZ_iff]
    simpa using z.2
  | succ k' =>
    refine ⟨k', z, ?_⟩
    rw [btParent_mk]
    exact btCoord_mk_eq (by push_cast; omega) (by simp)

lemma inT0Coord_btChild {u : BTCoord p} (hu : inT0Coord u) (r : ZMod p) :
    inT0Coord (btChild u r) := by
  rcases hu with ⟨k, z, rfl⟩
  let q : ℚ_[p] ⧸ pPowZ p (k : ℤ) := QuotientAddGroup.mk (z : ℚ_[p])
  have hq : q.out - (z : ℚ_[p]) ∈ pPowZ p (k : ℤ) := by
    have h := Quotient.out_eq q
    change QuotientAddGroup.mk q.out = QuotientAddGroup.mk (z : ℚ_[p]) at h
    rw [QuotientAddGroup.eq] at h
    simpa [sub_eq_neg_add, neg_mem_iff] using (pPowZ p (k : ℤ)).neg_mem h
  have hq0 : ‖q.out‖ ≤ 1 := by
    have hle : q.out - (z : ℚ_[p]) ∈ pPowZ p 0 := pPowZ_mono (by omega) hq
    rw [mem_pPowZ_iff] at hle
    have h1 : q.out = (q.out - (z : ℚ_[p])) + (z : ℚ_[p]) := by ring
    rw [h1]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (by simpa using hle) z.2)
  let zq : ℤ_[p] := ⟨q.out, hq0⟩
  let z' : ℤ_[p] := zq + (ZMod.val r : ℤ_[p]) * (p : ℤ_[p]) ^ k
  refine ⟨k + 1, z', ?_⟩
  simp only [btChild]
  refine btCoord_mk_eq (by push_cast; rfl) ?_
  have hcoe : (z' : ℚ_[p]) = q.out + (ZMod.val r : ℚ_[p]) * (p : ℚ_[p]) ^ (k : ℤ) := by
    simp only [z', PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast,
      zpow_natCast]
    rfl
  rw [hcoe, sub_self]
  exact (pPowZ p _).zero_mem

lemma boundary_T0_unique {u v : Vertex p} (hadj : (BTGraph p).Adj u v)
    (hu : inT0 u) (hv : ¬ inT0 v) :
    u = ((1 : PGL2 p) : Vertex p) ∧ v = ((sElem p : PGL2 p) : Vertex p) := by
  have hcoord : Adj p (coordToVertex ((vertexEquiv p).symm u))
      (coordToVertex ((vertexEquiv p).symm v)) := by
    have h1 : coordToVertex ((vertexEquiv p).symm u) = u := (vertexEquiv p).apply_symm_apply u
    have h2 : coordToVertex ((vertexEquiv p).symm v) = v := (vertexEquiv p).apply_symm_apply v
    rw [h1, h2]; exact hadj
  rw [adj_coord_iff] at hcoord
  rcases hcoord with h1 | h2
  · exfalso
    rcases exists_btChild_of_btParent_eq h1.symm with ⟨r, hr⟩
    apply hv
    rw [inT0, ← hr]
    exact inT0Coord_btChild hu r
  · by_cases hu0 : (vertexEquiv p).symm u = ⟨(0 : ℤ), (0 : ℚ_[p] ⧸ pPowZ p 0)⟩
    · have hu_eq : u = ((1 : PGL2 p) : Vertex p) := by
        rw [← coord_base_v0 p, ← hu0]; exact ((vertexEquiv p).apply_symm_apply u).symm
      have hv_eq : v = ((sElem p : PGL2 p) : Vertex p) := by
        rw [← coord_base_v1 p]
        have hpar : btParent (p := p) ⟨(0 : ℤ), (0 : ℚ_[p] ⧸ pPowZ p 0)⟩ =
            ⟨(-1 : ℤ), (0 : ℚ_[p] ⧸ pPowZ p (-1))⟩ := rfl
        rw [← hpar, ← hu0, ← h2]
        exact ((vertexEquiv p).apply_symm_apply v).symm
      exact ⟨hu_eq, hv_eq⟩
    · exfalso
      apply hv
      rw [inT0, h2]
      exact inT0Coord_btParent_of_pos hu hu0

lemma inT0_of_walk_from_inT0 {u v : Vertex p} (w : (BTGraph p).Walk u v)
    (hu : inT0 u) (havoid : ((sElem p : PGL2 p) : Vertex p) ∉ w.support) : inT0 v := by
  induction w with
  | nil => exact hu
  | cons hadj w' ih =>
    rename_i a b c
    have hb_ne : b ≠ ((sElem p : PGL2 p) : Vertex p) := fun h =>
      havoid (List.mem_cons_of_mem a (h ▸ SimpleGraph.Walk.start_mem_support w'))
    have hb : inT0 b := by
      by_contra hnb
      exact hb_ne (boundary_T0_unique hadj hu hnb).2
    exact ih hb (fun h => havoid (List.mem_cons_of_mem a h))

lemma not_inT0_of_walk_from_not_inT0 {u v : Vertex p} (w : (BTGraph p).Walk u v)
    (hu : ¬ inT0 u) (havoid : ((1 : PGL2 p) : Vertex p) ∉ w.support) : ¬ inT0 v := by
  induction w with
  | nil => exact hu
  | cons hadj w' ih =>
    rename_i a b c
    have hb_ne : b ≠ ((1 : PGL2 p) : Vertex p) := fun h =>
      havoid (List.mem_cons_of_mem a (h ▸ SimpleGraph.Walk.start_mem_support w'))
    have hb : ¬ inT0 b := by
      intro hbin
      exact hb_ne (boundary_T0_unique hadj.symm hbin hu).1
    exact ih hb (fun h => havoid (List.mem_cons_of_mem a h))

/-- Graph automorphism of `BTGraph p` induced by left multiplication by `g : PGL2 p`. -/
noncomputable def btGraphMap (g : PGL2 p) : (BTGraph p) →g (BTGraph p) where
  toFun := fun v => g • v
  map_rel' := by
    intro u v ⟨h, h1, h2⟩
    refine ⟨g * h, ?_, ?_⟩
    · rw [h1]; rfl
    · rw [h2, mul_assoc]; rfl

lemma vertexEquiv_symm_coordToVertex (u : BTCoord p) :
    (vertexEquiv p).symm (coordToVertex u) = u :=
  (vertexEquiv p).symm_apply_apply u

lemma exists_walk_inT0 (k : ℕ) (z : ℤ_[p]) :
    ∃ w : (BTGraph p).Walk (coordToVertex ⟨(k : ℤ), QuotientAddGroup.mk (z : ℚ_[p])⟩)
        ((1 : PGL2 p) : Vertex p),
      ∀ y ∈ w.support, inT0 y := by
  induction k with
  | zero =>
    have h0 : coordToVertex ⟨((0 : ℕ) : ℤ), QuotientAddGroup.mk (z : ℚ_[p])⟩ =
        ((1 : PGL2 p) : Vertex p) := by
      rw [← coord_base_v0 p]
      congr 1
      exact btCoord_mk_eq rfl (by rw [mem_pPowZ_iff]; simpa using z.2)
    rw [h0]
    exact ⟨SimpleGraph.Walk.nil, fun y hy => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hy
      exact hy ▸ inT0_v0⟩
  | succ k ih =>
    rcases ih with ⟨w, hw⟩
    have hadj : (BTGraph p).Adj (coordToVertex ⟨((k + 1 : ℕ) : ℤ), QuotientAddGroup.mk (z : ℚ_[p])⟩)
        (coordToVertex ⟨(k : ℤ), QuotientAddGroup.mk (z : ℚ_[p])⟩) := by
      change Adj p _ _
      rw [adj_coord_iff]
      right
      rw [btParent_mk]
      exact btCoord_mk_eq (by push_cast; omega) (by simp)
    refine ⟨SimpleGraph.Walk.cons hadj w, fun y hy => ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · rw [inT0, vertexEquiv_symm_coordToVertex]
      exact ⟨k + 1, z, rfl⟩
    · exact hw y hy'

lemma inT0_smul_sElem_iff (v : Vertex p) : inT0 (sElem p • v) ↔ ¬ inT0 v := by
  have hmap_s : ∀ {a b : Vertex p} (w : (BTGraph p).Walk a b),
      (w.map (btGraphMap (sElem p))).support = w.support.map (sElem p • ·) := by
    intro a b w; exact SimpleGraph.Walk.support_map _ w
  have hs_v0 : sElem p • ((1 : PGL2 p) : Vertex p) = ((sElem p : PGL2 p) : Vertex p) := by
    change ((sElem p * 1 : PGL2 p) : Vertex p) = _; rw [mul_one]
  have hs_v1 : sElem p • ((sElem p : PGL2 p) : Vertex p) = ((1 : PGL2 p) : Vertex p) := by
    change ((sElem p * sElem p : PGL2 p) : Vertex p) = _; rw [sElem_mul_self]
  have hdir : ∀ x : Vertex p, inT0 x → ¬ inT0 (sElem p • x) := by
    intro x hx
    rcases hx with ⟨k, z, hk⟩
    have hx_eq : x = coordToVertex ⟨(k : ℤ), QuotientAddGroup.mk (z : ℚ_[p])⟩ := by
      rw [← hk]; exact ((vertexEquiv p).apply_symm_apply x).symm
    rcases exists_walk_inT0 k z with ⟨w0, hw0_inT0⟩
    have hw0_avoids : ((sElem p : PGL2 p) : Vertex p) ∉ w0.support := fun hmem =>
      not_inT0_v1 (hw0_inT0 _ hmem)
    let w1 := (w0.reverse).map (btGraphMap (sElem p))
    have hw1_avoids : ((1 : PGL2 p) : Vertex p) ∉ w1.support := by
      rw [hmap_s, List.mem_map]
      rintro ⟨y, hy, hyEq⟩
      have hy' : y ∈ w0.support := by simpa [SimpleGraph.Walk.support_reverse] using hy
      have hy_v1 : y = ((sElem p : PGL2 p) : Vertex p) := by
        have := congrArg (sElem p • ·) hyEq
        simpa [smul_smul, sElem_mul_self, hs_v0] using this
      exact hw0_avoids (hy_v1 ▸ hy')
    have hnot := not_inT0_of_walk_from_not_inT0 w1
      (by simpa [btGraphMap, hs_v0] using not_inT0_v1 (p := p)) hw1_avoids
    simpa [btGraphMap, hx_eq] using hnot
  constructor
  · intro hsx hx
    exact hdir v hx hsx
  · intro hnv
    by_contra hnsv
    obtain ⟨w⟩ := (btGraph_connected p) ((1 : PGL2 p) : Vertex p) v
    classical
    have hv1_in_p : ((sElem p : PGL2 p) : Vertex p) ∈ w.toPath.1.support := by
      by_contra hav
      exact hnv (inT0_of_walk_from_inT0 w.toPath.1 inT0_v0 hav)
    let ws' := w.toPath.1.dropUntil ((sElem p : PGL2 p) : Vertex p) hv1_in_p
    have hv0_not_ws' : ((1 : PGL2 p) : Vertex p) ∉ ws'.support := by
      have hnodup := w.toPath.2.support_nodup
      have htake := w.toPath.1.take_spec hv1_in_p
      have hne01 : ((1 : PGL2 p) : Vertex p) ≠ ((sElem p : PGL2 p) : Vertex p) := fun h =>
        not_inT0_v1 (h ▸ inT0_v0)
      intro hv0_in
      have hv0_tail : ((1 : PGL2 p) : Vertex p) ∈ ws'.support.tail := by
        cases hsp : ws'.support with
        | nil => exact absurd hsp (SimpleGraph.Walk.support_ne_nil ws')
        | cons a tl =>
          have ha : a = ((sElem p : PGL2 p) : Vertex p) := by
            have := SimpleGraph.Walk.head_support ws'
            simp [hsp] at this; exact this
          rw [hsp, List.mem_cons] at hv0_in
          rcases hv0_in with hEq | htl
          · exact absurd (hEq.trans ha) hne01
          · exact htl
      have hsupp : w.toPath.1.support =
          (w.toPath.1.takeUntil ((sElem p : PGL2 p) : Vertex p) hv1_in_p).support ++ ws'.support.tail := by
        have hs := congrArg SimpleGraph.Walk.support htake
        rw [SimpleGraph.Walk.support_append] at hs
        exact hs.symm
      rw [hsupp, List.nodup_append] at hnodup
      have hv0_take : ((1 : PGL2 p) : Vertex p) ∈
          (w.toPath.1.takeUntil ((sElem p : PGL2 p) : Vertex p) hv1_in_p).support :=
        SimpleGraph.Walk.start_mem_support _
      exact hnodup.2.2 _ hv0_take _ hv0_tail rfl
    let ws'' := ws'.map (btGraphMap (sElem p))
    have havoid : ((sElem p : PGL2 p) : Vertex p) ∉ ws''.support := by
      rw [hmap_s, List.mem_map]
      rintro ⟨y, hy, hyEq⟩
      have hy_v0 : y = ((1 : PGL2 p) : Vertex p) := by
        have := congrArg (sElem p • ·) hyEq
        simpa [smul_smul, sElem_mul_self, hs_v1] using this
      exact hv0_not_ws' (hy_v0 ▸ hy)
    have hfin := inT0_of_walk_from_inT0 ws''
      (by simpa [btGraphMap, hs_v1] using inT0_v0 (p := p)) havoid
    exact hnsv (by simpa [btGraphMap] using hfin)

/-- The `p^(k+1)` edges in `T₀` pointing away from `v₀` at depth `k + 1`. -/
noncomputable def edgeT0 (k : ℕ) (r : ZMod (p ^ (k + 1))) : OrientedEdge p :=
  ⟨(coordToVertex (⟨(k : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩ : BTCoord p),
    coordToVertex (⟨((k + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩ : BTCoord p)),
   (adj_coord_iff (p := p)
     ⟨(k : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩
     ⟨((k + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩).mpr (Or.inl (by
       rw [btParent_mk]
       exact btCoord_mk_eq (by push_cast; omega) (by simp)))⟩

lemma edgeT0_injective : Function.Injective (fun kr : (k : ℕ) × ZMod (p ^ (k + 1)) => edgeT0 (p := p) kr.1 kr.2) := by
  rintro ⟨k₁, r₁⟩ ⟨k₂, r₂⟩ heq
  have h1 : coordToVertex (⟨(k₁ : ℤ), QuotientAddGroup.mk (r₁.val : ℚ_[p])⟩ : BTCoord p) =
      coordToVertex (⟨(k₂ : ℤ), QuotientAddGroup.mk (r₂.val : ℚ_[p])⟩ : BTCoord p) :=
    congrArg (fun e : OrientedEdge p => e.1.1) heq
  have h2 : coordToVertex (⟨((k₁ + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r₁.val : ℚ_[p])⟩ : BTCoord p) =
      coordToVertex (⟨((k₂ + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r₂.val : ℚ_[p])⟩ : BTCoord p) :=
    congrArg (fun e : OrientedEdge p => e.1.2) heq
  have hk : k₁ = k₂ := by
    have := congrArg Sigma.fst (coordToVertex_injective h1)
    dsimp only at this
    omega
  subst hk
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hq := eq_of_heq (Sigma.mk.inj_iff.mp (coordToVertex_injective h2)).2
  rw [QuotientAddGroup.eq, mem_pPowZ_iff] at hq
  have hsub_int : (((r₂.val : ℤ) - (r₁.val : ℤ) : ℤ) : ℚ_[p]) = -(r₁.val : ℚ_[p]) + (r₂.val : ℚ_[p]) := by
    push_cast; ring
  rw [← hsub_int] at hq
  by_cases h0 : (r₂.val : ℤ) - (r₁.val : ℤ) = 0
  · exact ZMod.val_injective _ (by omega : r₁.val = r₂.val)
  · have hqne : (((r₂.val : ℤ) - (r₁.val : ℤ) : ℤ) : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr h0
    rw [Padic.norm_eq_zpow_neg_valuation hqne] at hq
    have hle : ((k₁ + 1 : ℕ) : ℤ) ≤ (((r₂.val : ℤ) - (r₁.val : ℤ) : ℤ) : ℚ_[p]).valuation := by
      have := (zpow_le_zpow_iff_right₀ (padic_p_gt_one_real (p := p))).mp hq
      omega
    rw [Padic.valuation_intCast] at hle
    have hnat : p ^ (k₁ + 1) ∣ ((r₂.val : ℤ) - (r₁.val : ℤ)).natAbs := by
      have hle' : k₁ + 1 ≤ padicValNat p ((r₂.val : ℤ) - (r₁.val : ℤ)).natAbs := by
        simpa [padicValInt] using hle
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr h0)).mpr hle'
    have hdvd : ((p ^ (k₁ + 1) : ℕ) : ℤ) ∣ ((r₂.val : ℤ) - (r₁.val : ℤ)) :=
      Int.natCast_dvd.mpr hnat
    have hlt1 : (r₁.val : ℤ) < ((p ^ (k₁ + 1) : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt r₁
    have hlt2 : (r₂.val : ℤ) < ((p ^ (k₁ + 1) : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt r₂
    rcases hdvd with ⟨c, hc⟩
    have hc0 : c = 0 := by nlinarith
    rw [hc0, mul_zero] at hc
    exact ZMod.val_injective _ (by omega)

lemma exists_edgeT0_of_inT0_away {e : OrientedEdge p}
    (hu : inT0 e.1.1) (hv : inT0 e.1.2)
    (hpar : btParent ((vertexEquiv p).symm e.1.2) = (vertexEquiv p).symm e.1.1) :
    ∃ (k : ℕ) (r : ZMod (p ^ (k + 1))), e = edgeT0 k r := by
  rcases hv with ⟨m, z, hm⟩
  cases m with
  | zero =>
    exfalso
    have h1 : (vertexEquiv p).symm e.1.1 = ⟨(-1 : ℤ), QuotientAddGroup.mk (z : ℚ_[p])⟩ := by
      rw [← hpar, hm, btParent_mk]; exact btCoord_mk_eq (by omega) (by simp)
    rcases hu with ⟨k', z', hk'⟩
    have := congrArg Sigma.fst (h1.symm.trans hk')
    dsimp only at this
    omega
  | succ k =>
    let r : ZMod (p ^ (k + 1)) := PadicInt.toZModPow (k + 1) z
    have hker : z - (r.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
      rw [← PadicInt.ker_toZModPow (k + 1), RingHom.mem_ker, map_sub, map_natCast,
        ZMod.natCast_zmod_val, sub_self]
    have hnorm : ‖z - (r.val : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
      have h := (PadicInt.norm_le_pow_iff_mem_span_pow (z - (r.val : ℤ_[p])) (k + 1)).mpr hker
      simpa [zpow_neg, zpow_natCast] using h
    have hnorm_q : (z : ℚ_[p]) - (r.val : ℚ_[p]) ∈ pPowZ p ((k + 1 : ℕ) : ℤ) := by
      rw [mem_pPowZ_iff]
      change ‖((z - (r.val : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ ≤ _ at hnorm
      rw [PadicInt.coe_sub, PadicInt.coe_natCast] at hnorm
      exact hnorm
    have he2 : e.1.2 = coordToVertex ⟨((k + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩ := by
      have hcoord : (vertexEquiv p).symm e.1.2 =
          ⟨((k + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩ := by
        rw [hm]
        exact btCoord_mk_eq rfl (by simpa [neg_mem_iff] using (pPowZ p _).neg_mem hnorm_q)
      rw [← hcoord]
      exact ((vertexEquiv p).apply_symm_apply e.1.2).symm
    have he1 : e.1.1 = coordToVertex ⟨(k : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩ := by
      have hcoord : (vertexEquiv p).symm e.1.1 = ⟨(k : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩ := by
        rw [← hpar, hm, btParent_mk]
        have hsub0 : (r.val : ℚ_[p]) - (z : ℚ_[p]) ∈ pPowZ p (k : ℤ) :=
          pPowZ_mono (m := (k : ℤ)) (n := ((k + 1 : ℕ) : ℤ)) (by omega)
            (by simpa [neg_mem_iff] using (pPowZ p _).neg_mem hnorm_q)
        have h1 : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by push_cast; omega
        exact btCoord_mk_eq h1 (by simpa [h1] using hsub0)
      rw [← hcoord]
      exact ((vertexEquiv p).apply_symm_apply e.1.1).symm
    exact ⟨k, r, Subtype.ext (Prod.ext he1 he2)⟩

/-- Explicit decomposition of `OrientedEdge p` into `{baseEdge, rev baseEdge}` and the four
depth-graded families `(side, dir, k, r)` (where `side = false` is `T₀`, `side = true` is `T₁`,
`dir = true` points away from `{v₀, v₁}`, `dir = false` points toward `{v₀, v₁}`). -/
noncomputable def edgeDecompMap (p : ℕ) [Fact p.Prime] :
    Bool ⊕ (Bool × Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) → OrientedEdge p
  | Sum.inl true => baseEdge p
  | Sum.inl false => revEdge (baseEdge p)
  | Sum.inr (false, true, ⟨k, r⟩) => edgeT0 k r
  | Sum.inr (false, false, ⟨k, r⟩) => revEdge (edgeT0 k r)
  | Sum.inr (true, true, ⟨k, r⟩) => smulEdge (sElem p) (edgeT0 k r)
  | Sum.inr (true, false, ⟨k, r⟩) => revEdge (smulEdge (sElem p) (edgeT0 k r))

lemma edgeT0_inT0 (k : ℕ) (r : ZMod (p ^ (k + 1))) :
    inT0 (edgeT0 (p := p) k r).1.1 ∧ inT0 (edgeT0 (p := p) k r).1.2 := by
  constructor
  · rw [inT0, edgeT0, vertexEquiv_symm_coordToVertex]
    exact ⟨k, (r.val : ℤ_[p]), by rw [PadicInt.coe_natCast]⟩
  · rw [inT0, edgeT0, vertexEquiv_symm_coordToVertex]
    exact ⟨k + 1, (r.val : ℤ_[p]), by rw [PadicInt.coe_natCast]⟩

lemma edgeT0_height_lt (k : ℕ) (r : ZMod (p ^ (k + 1))) :
    ((vertexEquiv p).symm (edgeT0 (p := p) k r).1.1).1 <
      ((vertexEquiv p).symm (edgeT0 (p := p) k r).1.2).1 := by
  simp only [edgeT0, vertexEquiv_symm_coordToVertex]
  omega

lemma smulEdge_sElem_inT0_iff (e : OrientedEdge p) :
    inT0 (smulEdge (sElem p) e).1.1 ↔ ¬ inT0 e.1.1 :=
  inT0_smul_sElem_iff e.1.1

lemma smulEdge_sElem_inT0_snd_iff (e : OrientedEdge p) :
    inT0 (smulEdge (sElem p) e).1.2 ↔ ¬ inT0 e.1.2 :=
  inT0_smul_sElem_iff e.1.2

lemma smulEdge_sElem_invol (e : OrientedEdge p) :
    smulEdge (sElem p) (smulEdge (sElem p) e) = e := by
  apply Subtype.ext; apply Prod.ext <;> simp [smulEdge, smul_smul, sElem_mul_self]

lemma revEdge_invol (e : OrientedEdge p) : revEdge (revEdge e) = e := by
  apply Subtype.ext; rfl

lemma smulEdge_revEdge (g : PGL2 p) (e : OrientedEdge p) :
    smulEdge g (revEdge e) = revEdge (smulEdge g e) := by
  apply Subtype.ext; rfl

lemma edgeDecompMap_bijective (p : ℕ) [Fact p.Prime] :
    Function.Bijective (edgeDecompMap p) := by
  have hT0_disj_base : ∀ (k : ℕ) (r : ZMod (p ^ (k + 1))),
      edgeT0 (p := p) k r ≠ baseEdge p ∧ edgeT0 (p := p) k r ≠ revEdge (baseEdge p) := by
    intro k r
    have ⟨h1, h2⟩ := edgeT0_inT0 k r
    constructor
    · intro h; rw [h] at h2; exact not_inT0_v1 h2
    · intro h; rw [h] at h1; exact not_inT0_v1 h1
  have hT0_disj_rev : ∀ (k₁ : ℕ) (r₁ : ZMod (p ^ (k₁ + 1))) (k₂ : ℕ) (r₂ : ZMod (p ^ (k₂ + 1))),
      edgeT0 (p := p) k₁ r₁ ≠ revEdge (edgeT0 (p := p) k₂ r₂) := by
    intro k₁ r₁ k₂ r₂ h
    have hlt1 := edgeT0_height_lt k₁ r₁
    have hlt2 := edgeT0_height_lt k₂ r₂
    have hf1 : (edgeT0 (p := p) k₁ r₁).1.1 = (edgeT0 (p := p) k₂ r₂).1.2 :=
      congrArg (fun e : OrientedEdge p => e.1.1) h
    have hf2 : (edgeT0 (p := p) k₁ r₁).1.2 = (edgeT0 (p := p) k₂ r₂).1.1 :=
      congrArg (fun e : OrientedEdge p => e.1.2) h
    rw [hf1, hf2] at hlt1
    omega
  constructor
  · -- Injectivity
    intro x y hxy
    rcases x with (bx | ⟨sx, dx, kx, rx⟩) <;> rcases y with (by' | ⟨sy, dy, ky, ry⟩)
    · cases bx <;> cases by'
      · rfl
      · exfalso
        have h := congrArg (fun e : OrientedEdge p => e.1.1) hxy
        simp only [edgeDecompMap, revEdge, baseEdge] at h
        exact not_inT0_v1 (h ▸ inT0_v0)
      · exfalso
        have h := congrArg (fun e : OrientedEdge p => e.1.1) hxy
        simp only [edgeDecompMap, revEdge, baseEdge] at h
        exact not_inT0_v1 (h.symm ▸ inT0_v0)
      · rfl
    · exfalso
      cases bx <;> cases sy <;> cases dy <;> simp only [edgeDecompMap] at hxy
      · exact (hT0_disj_base ky ry).1 (by
          have := congrArg revEdge hxy; simpa [revEdge_invol] using this.symm)
      · exact (hT0_disj_base ky ry).2 hxy.symm
      · have h1 := (edgeT0_inT0 ky ry).1
        have h2 : inT0 ((1 : PGL2 p) : Vertex p) = inT0 (smulEdge (sElem p) (edgeT0 ky ry)).1.1 :=
          congrArg (fun e : OrientedEdge p => inT0 e.1.2) hxy
        rw [smulEdge_sElem_inT0_iff] at h2
        exact (h2.mp inT0_v0) h1
      · have h1 := (edgeT0_inT0 ky ry).2
        have h2 : inT0 ((1 : PGL2 p) : Vertex p) = inT0 (smulEdge (sElem p) (edgeT0 ky ry)).1.2 :=
          congrArg (fun e : OrientedEdge p => inT0 e.1.2) hxy
        rw [smulEdge_sElem_inT0_snd_iff] at h2
        exact (h2.mp inT0_v0) h1
      · exact (hT0_disj_base ky ry).2 (by
          have := congrArg revEdge hxy; simpa [revEdge_invol] using this.symm)
      · exact (hT0_disj_base ky ry).1 hxy.symm
      · have h1 := (edgeT0_inT0 ky ry).2
        have h2 : inT0 ((1 : PGL2 p) : Vertex p) = inT0 (smulEdge (sElem p) (edgeT0 ky ry)).1.2 :=
          congrArg (fun e : OrientedEdge p => inT0 e.1.1) hxy
        rw [smulEdge_sElem_inT0_snd_iff] at h2
        exact (h2.mp inT0_v0) h1
      · have h1 := (edgeT0_inT0 ky ry).1
        have h2 : inT0 ((1 : PGL2 p) : Vertex p) = inT0 (smulEdge (sElem p) (edgeT0 ky ry)).1.1 :=
          congrArg (fun e : OrientedEdge p => inT0 e.1.1) hxy
        rw [smulEdge_sElem_inT0_iff] at h2
        exact (h2.mp inT0_v0) h1
    · exfalso
      cases by' <;> cases sx <;> cases dx <;> simp only [edgeDecompMap] at hxy
      · exact (hT0_disj_base kx rx).1 (by
          have := congrArg revEdge hxy; simpa [revEdge_invol] using this)
      · exact (hT0_disj_base kx rx).2 hxy
      · have h1 := (edgeT0_inT0 kx rx).1
        have h2 : inT0 (smulEdge (sElem p) (edgeT0 kx rx)).1.1 = inT0 ((1 : PGL2 p) : Vertex p) :=
          congrArg (fun e : OrientedEdge p => inT0 e.1.2) hxy
        rw [smulEdge_sElem_inT0_iff] at h2
        exact (h2.mpr inT0_v0) h1
      · have h1 := (edgeT0_inT0 kx rx).2
        have h2 : inT0 (smulEdge (sElem p) (edgeT0 kx rx)).1.2 = inT0 ((1 : PGL2 p) : Vertex p) :=
          congrArg (fun e : OrientedEdge p => inT0 e.1.2) hxy
        rw [smulEdge_sElem_inT0_snd_iff] at h2
        exact (h2.mpr inT0_v0) h1
      · exact (hT0_disj_base kx rx).2 (by
          have := congrArg revEdge hxy; simpa [revEdge_invol] using this)
      · exact (hT0_disj_base kx rx).1 hxy
      · have h1 := (edgeT0_inT0 kx rx).2
        have h2 : inT0 (smulEdge (sElem p) (edgeT0 kx rx)).1.2 = inT0 ((1 : PGL2 p) : Vertex p) :=
          congrArg (fun e : OrientedEdge p => inT0 e.1.1) hxy
        rw [smulEdge_sElem_inT0_snd_iff] at h2
        exact (h2.mpr inT0_v0) h1
      · have h1 := (edgeT0_inT0 kx rx).1
        have h2 : inT0 (smulEdge (sElem p) (edgeT0 kx rx)).1.1 = inT0 ((1 : PGL2 p) : Vertex p) :=
          congrArg (fun e : OrientedEdge p => inT0 e.1.1) hxy
        rw [smulEdge_sElem_inT0_iff] at h2
        exact (h2.mpr inT0_v0) h1
    · cases sx <;> cases sy
      · cases dx <;> cases dy <;> simp only [edgeDecompMap] at hxy
        · have heq := edgeT0_injective (p := p) (a₁ := ⟨kx, rx⟩) (a₂ := ⟨ky, ry⟩) (by
            have := congrArg revEdge hxy; simpa [revEdge_invol] using this)
          rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hr⟩
          rw [eq_of_heq hr]
        · exact absurd hxy.symm (hT0_disj_rev ky ry kx rx)
        · exact absurd hxy (hT0_disj_rev kx rx ky ry)
        · have heq := edgeT0_injective (p := p) (a₁ := ⟨kx, rx⟩) (a₂ := ⟨ky, ry⟩) hxy
          rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hr⟩
          rw [eq_of_heq hr]
      · exfalso
        have hx1 : inT0 (edgeDecompMap p (Sum.inr (false, dx, ⟨kx, rx⟩))).1.1 := by
          cases dx
          · exact (edgeT0_inT0 kx rx).2
          · exact (edgeT0_inT0 kx rx).1
        have hy1 : ¬ inT0 (edgeDecompMap p (Sum.inr (true, dy, ⟨ky, ry⟩))).1.1 := by
          cases dy
          · simpa [edgeDecompMap, revEdge, smulEdge_sElem_inT0_snd_iff] using (edgeT0_inT0 ky ry).2
          · simpa [edgeDecompMap, smulEdge_sElem_inT0_iff] using (edgeT0_inT0 ky ry).1
        exact hy1 (hxy ▸ hx1)
      · exfalso
        have hx1 : ¬ inT0 (edgeDecompMap p (Sum.inr (true, dx, ⟨kx, rx⟩))).1.1 := by
          cases dx
          · simpa [edgeDecompMap, revEdge, smulEdge_sElem_inT0_snd_iff] using (edgeT0_inT0 kx rx).2
          · simpa [edgeDecompMap, smulEdge_sElem_inT0_iff] using (edgeT0_inT0 kx rx).1
        have hy1 : inT0 (edgeDecompMap p (Sum.inr (false, dy, ⟨ky, ry⟩))).1.1 := by
          cases dy
          · exact (edgeT0_inT0 ky ry).2
          · exact (edgeT0_inT0 ky ry).1
        exact hx1 (hxy.symm ▸ hy1)
      · have hxy' : edgeDecompMap p (Sum.inr (false, dx, ⟨kx, rx⟩)) =
            edgeDecompMap p (Sum.inr (false, dy, ⟨ky, ry⟩)) := by
          have := congrArg (smulEdge (sElem p)) hxy
          cases dx <;> cases dy <;>
            simpa [edgeDecompMap, smulEdge_revEdge, smulEdge_sElem_invol] using this
        cases dx <;> cases dy <;> simp only [edgeDecompMap] at hxy'
        · have heq := edgeT0_injective (p := p) (a₁ := ⟨kx, rx⟩) (a₂ := ⟨ky, ry⟩) (by
            have := congrArg revEdge hxy'; simpa [revEdge_invol] using this)
          rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hr⟩
          rw [eq_of_heq hr]
        · exact absurd hxy'.symm (hT0_disj_rev ky ry kx rx)
        · exact absurd hxy' (hT0_disj_rev kx rx ky ry)
        · have heq := edgeT0_injective (p := p) (a₁ := ⟨kx, rx⟩) (a₂ := ⟨ky, ry⟩) hxy'
          rcases Sigma.mk.inj_iff.mp heq with ⟨rfl, hr⟩
          rw [eq_of_heq hr]
  · -- Surjectivity
    intro e
    by_cases h1 : inT0 e.1.1 <;> by_cases h2 : inT0 e.1.2
    · -- Both in `T₀`
      have hcoord : Adj p (coordToVertex ((vertexEquiv p).symm e.1.1))
          (coordToVertex ((vertexEquiv p).symm e.1.2)) := by
        have ha : coordToVertex ((vertexEquiv p).symm e.1.1) = e.1.1 := (vertexEquiv p).apply_symm_apply _
        have hb : coordToVertex ((vertexEquiv p).symm e.1.2) = e.1.2 := (vertexEquiv p).apply_symm_apply _
        rw [ha, hb]; exact e.2
      rw [adj_coord_iff] at hcoord
      rcases hcoord with hpar | hpar
      · rcases exists_edgeT0_of_inT0_away h1 h2 hpar.symm with ⟨k, r, hr⟩
        exact ⟨Sum.inr (false, true, ⟨k, r⟩), hr.symm⟩
      · rcases exists_edgeT0_of_inT0_away h2 h1 hpar.symm (e := revEdge e) with ⟨k, r, hr⟩
        refine ⟨Sum.inr (false, false, ⟨k, r⟩), ?_⟩
        simp only [edgeDecompMap, ← hr, revEdge_invol]
    · -- `e.1.1 ∈ T₀, e.1.2 ∉ T₀` → `baseEdge p`
      obtain ⟨hu, hv⟩ := boundary_T0_unique e.2 h1 h2
      exact ⟨Sum.inl true, Subtype.ext (Prod.ext hu.symm hv.symm)⟩
    · -- `e.1.1 ∉ T₀, e.1.2 ∈ T₀` → `revEdge (baseEdge p)`
      obtain ⟨hv, hu⟩ := boundary_T0_unique (revEdge e).2 h2 h1
      exact ⟨Sum.inl false, Subtype.ext (Prod.ext hu.symm hv.symm)⟩
    · -- Both `∉ T₀`: apply `smulEdge (sElem p)` to get both in `T₀`!
      let e' := smulEdge (sElem p) e
      have h1' : inT0 e'.1.1 := (inT0_smul_sElem_iff e.1.1).mpr h1
      have h2' : inT0 e'.1.2 := (inT0_smul_sElem_iff e.1.2).mpr h2
      have hcoord : Adj p (coordToVertex ((vertexEquiv p).symm e'.1.1))
          (coordToVertex ((vertexEquiv p).symm e'.1.2)) := by
        have ha : coordToVertex ((vertexEquiv p).symm e'.1.1) = e'.1.1 := (vertexEquiv p).apply_symm_apply _
        have hb : coordToVertex ((vertexEquiv p).symm e'.1.2) = e'.1.2 := (vertexEquiv p).apply_symm_apply _
        rw [ha, hb]; exact e'.2
      rw [adj_coord_iff] at hcoord
      rcases hcoord with hpar | hpar
      · rcases exists_edgeT0_of_inT0_away h1' h2' hpar.symm with ⟨k, r, hr⟩
        refine ⟨Sum.inr (true, true, ⟨k, r⟩), ?_⟩
        simp only [edgeDecompMap, ← hr, e', smulEdge_sElem_invol]
      · rcases exists_edgeT0_of_inT0_away h2' h1' hpar.symm (e := revEdge e') with ⟨k, r, hr⟩
        refine ⟨Sum.inr (true, false, ⟨k, r⟩), ?_⟩
        simp only [edgeDecompMap, ← hr, ← smulEdge_revEdge, revEdge_invol, e', smulEdge_sElem_invol]

/-- Bijection between `Bool ⊕ (Bool × Bool × Σ k, ZMod (p^(k+1)))` and `OrientedEdge p`. -/
noncomputable def edgeDecomp (p : ℕ) [Fact p.Prime] :
    Bool ⊕ (Bool × Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) ≃ OrientedEdge p :=
  Equiv.ofBijective (edgeDecompMap p) (edgeDecompMap_bijective p)

/-- Values of the canonical Iwahori-invariant harmonic 1-cochain `v_I` on the edge decomposition. -/
noncomputable def vICodeVal (p : ℕ) [Fact p.Prime] :
    Bool ⊕ (Bool × Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) → ℂ
  | Sum.inl true => 1
  | Sum.inl false => -1
  | Sum.inr (side, dir, ⟨k, _⟩) => (if side = dir then (1 : ℂ) else -1) * ((p : ℂ) ^ (k + 1))⁻¹

/-- The canonical Iwahori-invariant function on `OrientedEdge p`. -/
noncomputable def vIFun (p : ℕ) [Fact p.Prime] (e : OrientedEdge p) : ℂ :=
  vICodeVal p ((edgeDecomp p).symm e)

lemma vIFun_baseEdge : vIFun p (baseEdge p) = 1 := by
  change vICodeVal p ((edgeDecomp p).symm (edgeDecomp p (Sum.inl true))) = 1
  rw [(edgeDecomp p).symm_apply_apply]; rfl

lemma vIFun_rev_baseEdge : vIFun p (revEdge (baseEdge p)) = -1 := by
  change vICodeVal p ((edgeDecomp p).symm (edgeDecomp p (Sum.inl false))) = -1
  rw [(edgeDecomp p).symm_apply_apply]; rfl

lemma vIFun_edgeT0 (k : ℕ) (r : ZMod (p ^ (k + 1))) :
    vIFun p (edgeT0 k r) = -((p : ℂ) ^ (k + 1))⁻¹ := by
  change vICodeVal p ((edgeDecomp p).symm (edgeDecomp p (Sum.inr (false, true, ⟨k, r⟩)))) = _
  rw [(edgeDecomp p).symm_apply_apply]; simp [vICodeVal]

lemma vIFun_rev_edgeT0 (k : ℕ) (r : ZMod (p ^ (k + 1))) :
    vIFun p (revEdge (edgeT0 k r)) = ((p : ℂ) ^ (k + 1))⁻¹ := by
  change vICodeVal p ((edgeDecomp p).symm (edgeDecomp p (Sum.inr (false, false, ⟨k, r⟩)))) = _
  rw [(edgeDecomp p).symm_apply_apply]; simp [vICodeVal]

lemma vIFun_sElem_edgeT0 (k : ℕ) (r : ZMod (p ^ (k + 1))) :
    vIFun p (smulEdge (sElem p) (edgeT0 k r)) = ((p : ℂ) ^ (k + 1))⁻¹ := by
  change vICodeVal p ((edgeDecomp p).symm (edgeDecomp p (Sum.inr (true, true, ⟨k, r⟩)))) = _
  rw [(edgeDecomp p).symm_apply_apply]; simp [vICodeVal]

lemma vIFun_rev_sElem_edgeT0 (k : ℕ) (r : ZMod (p ^ (k + 1))) :
    vIFun p (revEdge (smulEdge (sElem p) (edgeT0 k r))) = -((p : ℂ) ^ (k + 1))⁻¹ := by
  change vICodeVal p ((edgeDecomp p).symm (edgeDecomp p (Sum.inr (true, false, ⟨k, r⟩)))) = _
  rw [(edgeDecomp p).symm_apply_apply]; simp [vICodeVal]

lemma vIFun_revEdge (e : OrientedEdge p) : vIFun p (revEdge e) = -vIFun p e := by
  obtain ⟨x, rfl⟩ := (edgeDecomp p).surjective e
  rcases x with (b | ⟨s, d, k, r⟩)
  · cases b
    · change vIFun p (revEdge (revEdge (baseEdge p))) = -vIFun p (revEdge (baseEdge p))
      rw [revEdge_invol, vIFun_baseEdge, vIFun_rev_baseEdge]; ring
    · change vIFun p (revEdge (baseEdge p)) = -vIFun p (baseEdge p)
      rw [vIFun_baseEdge, vIFun_rev_baseEdge]
  · cases s <;> cases d
    · change vIFun p (revEdge (revEdge (edgeT0 k r))) = -vIFun p (revEdge (edgeT0 k r))
      rw [revEdge_invol, vIFun_edgeT0, vIFun_rev_edgeT0]
    · change vIFun p (revEdge (edgeT0 k r)) = -vIFun p (edgeT0 k r)
      rw [vIFun_edgeT0, vIFun_rev_edgeT0]; ring
    · change vIFun p (revEdge (revEdge (smulEdge (sElem p) (edgeT0 k r)))) =
        -vIFun p (revEdge (smulEdge (sElem p) (edgeT0 k r)))
      rw [revEdge_invol, vIFun_sElem_edgeT0, vIFun_rev_sElem_edgeT0]; ring
    · change vIFun p (revEdge (smulEdge (sElem p) (edgeT0 k r))) =
        -vIFun p (smulEdge (sElem p) (edgeT0 k r))
      rw [vIFun_sElem_edgeT0, vIFun_rev_sElem_edgeT0]

lemma smulEdge_sElem_baseEdge :
    smulEdge (sElem p) (baseEdge p) = revEdge (baseEdge p) := by
  apply Subtype.ext; apply Prod.ext
  · rw [smulEdge_baseEdge_fst]; rfl
  · rw [smulEdge_baseEdge_snd, sElem_mul_self]; rfl

lemma vIFun_smul_sElem (e : OrientedEdge p) :
    vIFun p (smulEdge (sElem p) e) = -vIFun p e := by
  obtain ⟨x, rfl⟩ := (edgeDecomp p).surjective e
  rcases x with (b | ⟨s, d, k, r⟩)
  · cases b
    · change vIFun p (smulEdge (sElem p) (revEdge (baseEdge p))) = -vIFun p (revEdge (baseEdge p))
      rw [smulEdge_revEdge, smulEdge_sElem_baseEdge, revEdge_invol, vIFun_baseEdge,
        vIFun_rev_baseEdge]; ring
    · change vIFun p (smulEdge (sElem p) (baseEdge p)) = -vIFun p (baseEdge p)
      rw [smulEdge_sElem_baseEdge, vIFun_baseEdge, vIFun_rev_baseEdge]
  · cases s <;> cases d
    · change vIFun p (smulEdge (sElem p) (revEdge (edgeT0 k r))) = -vIFun p (revEdge (edgeT0 k r))
      rw [smulEdge_revEdge, vIFun_rev_sElem_edgeT0, vIFun_rev_edgeT0]
    · change vIFun p (smulEdge (sElem p) (edgeT0 k r)) = -vIFun p (edgeT0 k r)
      rw [vIFun_sElem_edgeT0, vIFun_edgeT0]; ring
    · change vIFun p (smulEdge (sElem p) (revEdge (smulEdge (sElem p) (edgeT0 k r)))) =
        -vIFun p (revEdge (smulEdge (sElem p) (edgeT0 k r)))
      rw [smulEdge_revEdge, smulEdge_sElem_invol, vIFun_rev_edgeT0, vIFun_rev_sElem_edgeT0]; ring
    · change vIFun p (smulEdge (sElem p) (smulEdge (sElem p) (edgeT0 k r))) =
        -vIFun p (smulEdge (sElem p) (edgeT0 k r))
      rw [smulEdge_sElem_invol, vIFun_edgeT0, vIFun_sElem_edgeT0]

lemma hasSum_geom_p_inv :
    HasSum (fun k : ℕ => ((p : ℝ)⁻¹) ^ (k + 1)) (((p : ℝ) - 1)⁻¹) := by
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt (padic_p_pos_real (p := p)))
  have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (padic_p_gt_one_real (p := p))
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left ((p : ℝ)⁻¹)
  have hval : (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹)⁻¹ = ((p : ℝ) - 1)⁻¹ := by
    have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (padic_p_pos_real (p := p))
    have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (padic_p_gt_one_real (p := p)))
    field_simp [hp0, hp1]
  rw [hval] at hg
  refine hg.congr_fun fun k => ?_
  rw [pow_succ']

lemma hasSum_sum_elim {α β M : Type*} [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    {f : α → M} {g : β → M} {a b : M} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (Sum.elim f g) (a + b) := by
  have hf' : HasSum (Sum.elim f (0 : β → M)) a := by
    rw [← (Sum.inl_injective (α := α) (β := β)).hasSum_iff]
    · exact hf
    · intro x hx
      rcases x with x | y
      · exact absurd ⟨x, rfl⟩ hx
      · rfl
  have hg' : HasSum (Sum.elim (0 : α → M) g) b := by
    rw [← (Sum.inr_injective (α := α) (β := β)).hasSum_iff]
    · exact hg
    · intro x hx
      rcases x with x | y
      · rfl
      · exact absurd ⟨y, rfl⟩ hx
  refine (hf'.add hg').congr_fun fun x => ?_
  rcases x with x | y <;> simp

lemma hasSum_vIFun_norm_sq :
    HasSum (fun e : OrientedEdge p => ‖vIFun p e‖ ^ 2)
      (2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) := by
  rw [← (edgeDecomp p).hasSum_iff]
  have h1 : HasSum (fun b : Bool => ‖vIFun p (edgeDecomp p (Sum.inl b))‖ ^ 2) 2 := by
    have := hasSum_fintype (fun b : Bool => ‖vIFun p (edgeDecomp p (Sum.inl b))‖ ^ 2)
    have hval : (∑ b : Bool, ‖vIFun p (edgeDecomp p (Sum.inl b))‖ ^ 2) = 2 := by
      simp only [Fintype.sum_bool]
      change ‖vIFun p (baseEdge p)‖ ^ 2 + ‖vIFun p (revEdge (baseEdge p))‖ ^ 2 = 2
      rw [vIFun_baseEdge, vIFun_rev_baseEdge]
      norm_num
    rwa [hval] at this
  have hfiber : ∀ k : ℕ,
      HasSum (fun _ : ZMod (p ^ (k + 1)) => (((p : ℝ) ^ (k + 1))⁻¹) ^ 2) (((p : ℝ)⁻¹) ^ (k + 1)) := by
    intro k
    have hf := hasSum_fintype (fun _ : ZMod (p ^ (k + 1)) => (((p : ℝ) ^ (k + 1))⁻¹) ^ 2)
    have hcard : (∑ _ : ZMod (p ^ (k + 1)), (((p : ℝ) ^ (k + 1))⁻¹) ^ 2) = ((p : ℝ)⁻¹) ^ (k + 1) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hp0 : (p : ℝ) ≠ 0 := ne_of_gt (padic_p_pos_real (p := p))
      push_cast
      rw [sq, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp0), one_mul, inv_pow]
    rwa [hcard] at hf
  have hsigma : HasSum (fun kr : (k : ℕ) × ZMod (p ^ (k + 1)) => (((p : ℝ) ^ (kr.1 + 1))⁻¹) ^ 2)
      (((p : ℝ) - 1)⁻¹) := by
    have hsumm : Summable (fun kr : (k : ℕ) × ZMod (p ^ (k + 1)) => (((p : ℝ) ^ (kr.1 + 1))⁻¹) ^ 2) := by
      rw [summable_sigma_of_nonneg (fun _ => sq_nonneg _)]
      refine ⟨fun k => (hfiber k).summable, ?_⟩
      simpa only [fun k => (hfiber k).tsum_eq] using (hasSum_geom_p_inv (p := p)).summable
    have h := hsumm.hasSum
    rw [hsumm.tsum_sigma' (fun k => (hfiber k).summable)] at h
    have htsum : (∑' k : ℕ, ∑' _ : ZMod (p ^ (k + 1)), (((p : ℝ) ^ (k + 1))⁻¹) ^ 2) =
        ((p : ℝ) - 1)⁻¹ := by
      simp_rw [fun k => (hfiber k).tsum_eq]
      exact (hasSum_geom_p_inv (p := p)).tsum_eq
    rwa [htsum] at h
  have h2 : HasSum (fun q : Bool × Bool × ((k : ℕ) × ZMod (p ^ (k + 1))) =>
      ‖vIFun p (edgeDecomp p (Sum.inr q))‖ ^ 2) (4 * ((p : ℝ) - 1)⁻¹) := by
    have hnorm : ∀ q : Bool × Bool × ((k : ℕ) × ZMod (p ^ (k + 1))),
        ‖vIFun p (edgeDecomp p (Sum.inr q))‖ ^ 2 = (((p : ℝ) ^ (q.2.2.1 + 1))⁻¹) ^ 2 := by
      rintro ⟨s, d, k, r⟩
      change ‖vICodeVal p ((edgeDecomp p).symm (edgeDecomp p (Sum.inr (s, d, ⟨k, r⟩))))‖ ^ 2 = _
      rw [(edgeDecomp p).symm_apply_apply]
      simp only [vICodeVal, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
      by_cases hsd : s = d <;> simp [hsd]
    simp_rw [hnorm]
    have hbool : ∀ (a : ℝ) (f : ((k : ℕ) × ZMod (p ^ (k + 1))) → ℝ),
        HasSum f a → HasSum (fun q : Bool × ((k : ℕ) × ZMod (p ^ (k + 1))) => f q.2) (2 * a) := by
      intro a f hf
      let eB : ((((k : ℕ) × ZMod (p ^ (k + 1)))) ⊕ ((k : ℕ) × ZMod (p ^ (k + 1)))) ≃
          (Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) :=
        { toFun := Sum.elim (fun x => (false, x)) (fun x => (true, x))
          invFun := fun q => if q.1 then Sum.inr q.2 else Sum.inl q.2
          left_inv := fun x => by rcases x with x | x <;> rfl
          right_inv := fun ⟨b, x⟩ => by cases b <;> rfl }
      rw [← eB.hasSum_iff]
      have := hasSum_sum_elim hf hf
      rw [← two_mul] at this
      refine this.congr_fun fun x => by rcases x with x | x <;> rfl
    have h2' := hbool _ _ hsigma
    let eB2 : (Bool × ((k : ℕ) × ZMod (p ^ (k + 1))) ⊕ Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) ≃
        (Bool × Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) :=
      { toFun := Sum.elim (fun x => (false, x)) (fun x => (true, x))
        invFun := fun q => if q.1 then Sum.inr q.2 else Sum.inl q.2
        left_inv := fun x => by rcases x with x | x <;> rfl
        right_inv := fun ⟨b, x⟩ => by cases b <;> rfl }
    rw [← eB2.hasSum_iff]
    have h4 := hasSum_sum_elim h2' h2'
    have h4val : 2 * ((p : ℝ) - 1)⁻¹ + 2 * ((p : ℝ) - 1)⁻¹ = 4 * ((p : ℝ) - 1)⁻¹ := by ring
    rw [h4val] at h4
    refine h4.congr_fun fun x => by rcases x with x | x <;> rfl
  have htot := hasSum_sum_elim h1 h2
  have hval : 2 + 4 * ((p : ℝ) - 1)⁻¹ = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (padic_p_gt_one_real (p := p)))
    field_simp [hp1]
    ring
  rw [hval] at htot
  refine htot.congr_fun fun x => by rcases x with b | q <;> rfl

/-- `vIFun` as an element of `EdgeL2 p`. -/
noncomputable def vIEdgeL2 (p : ℕ) [Fact p.Prime] : EdgeL2 p :=
  ⟨vIFun p, by
    change Memℓp (vIFun p) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simpa using (hasSum_vIFun_norm_sq (p := p)).summable⟩

lemma norm_vIEdgeL2_sq (p : ℕ) [Fact p.Prime] :
    ‖vIEdgeL2 p‖ ^ 2 = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) (vIEdgeL2 p)
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  simp only [Real.rpow_two] at h
  rw [h]
  exact (hasSum_vIFun_norm_sq (p := p)).tsum_eq

open Classical in
lemma outFinset_v0 :
    outFinset ((1 : PGL2 p) : Vertex p) =
      insert (baseEdge p) (Finset.univ.image (edgeT0 (p := p) 0)) := by
  ext e
  rw [mem_outFinset_iff, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro he1
    by_cases h2 : inT0 e.1.2
    · right
      have hcoord : Adj p (coordToVertex ((vertexEquiv p).symm e.1.1))
          (coordToVertex ((vertexEquiv p).symm e.1.2)) := by
        have ha : coordToVertex ((vertexEquiv p).symm e.1.1) = e.1.1 := (vertexEquiv p).apply_symm_apply _
        have hb : coordToVertex ((vertexEquiv p).symm e.1.2) = e.1.2 := (vertexEquiv p).apply_symm_apply _
        rw [ha, hb]; exact e.2
      rw [adj_coord_iff] at hcoord
      have hu0 : (vertexEquiv p).symm e.1.1 = ⟨(0 : ℤ), (0 : ℚ_[p] ⧸ pPowZ p 0)⟩ := by
        rw [he1, ← coord_base_v0 p, vertexEquiv_symm_coordToVertex]
      rcases hcoord with hpar | hpar
      · rcases exists_edgeT0_of_inT0_away (he1 ▸ inT0_v0) h2 hpar.symm with ⟨k, r, hr⟩
        have hk0 : k = 0 := by
          have := congrArg (fun x : OrientedEdge p => ((vertexEquiv p).symm x.1.1).1) hr
          rw [hu0] at this
          simp only [edgeT0, vertexEquiv_symm_coordToVertex] at this
          omega
        subst hk0
        exact ⟨r, Finset.mem_univ _, hr.symm⟩
      · exfalso
        have hv1 : (vertexEquiv p).symm e.1.2 = ⟨(-1 : ℤ), (0 : ℚ_[p] ⧸ pPowZ p (-1))⟩ := by
          rw [hpar, hu0]; rfl
        rcases h2 with ⟨m, z, hm⟩
        have := congrArg Sigma.fst (hv1.symm.trans hm)
        dsimp only at this
        omega
    · left
      obtain ⟨hu, hv⟩ := boundary_T0_unique e.2 (he1 ▸ inT0_v0) h2
      exact Subtype.ext (Prod.ext hu hv)
  · rintro (rfl | ⟨r, _, rfl⟩)
    · rfl
    · change coordToVertex ⟨((0 : ℕ) : ℤ), QuotientAddGroup.mk (r.val : ℚ_[p])⟩ = _
      rw [← coord_base_v0 p]
      congr 1
      refine btCoord_mk_eq rfl ?_
      rw [mem_pPowZ_iff]
      simp only [zero_sub, norm_neg]
      rw [← PadicInt.coe_natCast r.val]
      exact (r.val : ℤ_[p]).2

/-- The `p` outgoing edges of `v = (edgeT0 k r₀).1.2` pointing deeper into `T₀`. -/
noncomputable def childEdgeT0 (k : ℕ) (r₀ : ZMod (p ^ (k + 1))) (j : ZMod p) : OrientedEdge p :=
  edgeT0 (k + 1) ((r₀.val + j.val * p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2)))

open Classical in
lemma outFinset_inT0_pos (k : ℕ) (r₀ : ZMod (p ^ (k + 1))) :
    outFinset (edgeT0 (p := p) k r₀).1.2 =
      insert (revEdge (edgeT0 k r₀)) (Finset.univ.image (childEdgeT0 k r₀)) := by
  ext e
  rw [mem_outFinset_iff, Finset.mem_insert, Finset.mem_image]
  have hv_in : inT0 (edgeT0 (p := p) k r₀).1.2 := (edgeT0_inT0 k r₀).2
  have hv_coord : (vertexEquiv p).symm (edgeT0 (p := p) k r₀).1.2 =
      ⟨((k + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r₀.val : ℚ_[p])⟩ := by
    simp only [edgeT0, vertexEquiv_symm_coordToVertex]
  constructor
  · intro he1
    have he2_in : inT0 e.1.2 := by
      by_contra hnot
      have hbd := (boundary_T0_unique e.2 (he1 ▸ hv_in) hnot).1
      rw [he1] at hbd
      have := congrArg (fun x => ((vertexEquiv p).symm x).1) hbd
      rw [hv_coord, ← coord_base_v0 p, vertexEquiv_symm_coordToVertex] at this
      dsimp only at this
      omega
    have hcoord : Adj p (coordToVertex ((vertexEquiv p).symm e.1.1))
        (coordToVertex ((vertexEquiv p).symm e.1.2)) := by
      have ha : coordToVertex ((vertexEquiv p).symm e.1.1) = e.1.1 := (vertexEquiv p).apply_symm_apply _
      have hb : coordToVertex ((vertexEquiv p).symm e.1.2) = e.1.2 := (vertexEquiv p).apply_symm_apply _
      rw [ha, hb]; exact e.2
    rw [adj_coord_iff] at hcoord
    rcases hcoord with hpar | hpar
    · right
      rcases exists_edgeT0_of_inT0_away (he1 ▸ hv_in) he2_in hpar.symm with ⟨k', r', hr'⟩
      have hk' : k' = k + 1 := by
        have := congrArg (fun x : OrientedEdge p => ((vertexEquiv p).symm x.1.1).1) hr'
        rw [he1, hv_coord] at this
        simp only [edgeT0, vertexEquiv_symm_coordToVertex] at this
        omega
      subst hk'
      -- Now `r'.val ≡ r₀.val [MOD p^(k+1)]`, so `r' = r₀.val + j * p^(k+1)` for a unique `j : ZMod p`!
      have h1eq : (vertexEquiv p).symm (edgeT0 (p := p) (k + 1) r').1.1 =
          (vertexEquiv p).symm (edgeT0 (p := p) k r₀).1.2 := by
        rw [← hr', he1]
      simp only [edgeT0, vertexEquiv_symm_coordToVertex] at h1eq
      have hq := eq_of_heq (Sigma.mk.inj_iff.mp h1eq).2
      rw [QuotientAddGroup.eq, mem_pPowZ_iff] at hq
      have hdvd : ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((r₀.val : ℤ) - (r'.val : ℤ)) := by
        by_cases h0 : (r₀.val : ℤ) - (r'.val : ℤ) = 0
        · rw [h0]; exact dvd_zero _
        · have hsub_int : (((r₀.val : ℤ) - (r'.val : ℤ) : ℤ) : ℚ_[p]) =
              -(r'.val : ℚ_[p]) + (r₀.val : ℚ_[p]) := by push_cast; ring
          rw [← hsub_int, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr h0)] at hq
          have hle : ((k + 1 : ℕ) : ℤ) ≤ (((r₀.val : ℤ) - (r'.val : ℤ) : ℤ) : ℚ_[p]).valuation := by
            have := (zpow_le_zpow_iff_right₀ (padic_p_gt_one_real (p := p))).mp hq
            omega
          rw [Padic.valuation_intCast] at hle
          have hnat : p ^ (k + 1) ∣ ((r₀.val : ℤ) - (r'.val : ℤ)).natAbs := by
            have hle' : k + 1 ≤ padicValNat p ((r₀.val : ℤ) - (r'.val : ℤ)).natAbs := by
              simpa [padicValInt] using hle
            exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr h0)).mpr hle'
          exact Int.natCast_dvd.mpr hnat
      have hmod : r'.val % p ^ (k + 1) = r₀.val := by
        have hlt0 : r₀.val < p ^ (k + 1) := ZMod.val_lt r₀
        have hcong : (r'.val : ℤ) % (p ^ (k + 1) : ℤ) = (r₀.val : ℤ) % (p ^ (k + 1) : ℤ) := by
          exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (dvd_sub_comm.mp hdvd))
        have h1 : ((r'.val % p ^ (k + 1) : ℕ) : ℤ) = (r'.val : ℤ) % (p ^ (k + 1) : ℤ) := by
          push_cast; rfl
        have h2 : ((r₀.val % p ^ (k + 1) : ℕ) : ℤ) = (r₀.val : ℤ) % (p ^ (k + 1) : ℤ) := by
          push_cast; rfl
        have h3 : r'.val % p ^ (k + 1) = r₀.val % p ^ (k + 1) := by omega
        rwa [Nat.mod_eq_of_lt hlt0] at h3
      let qn : ℕ := r'.val / p ^ (k + 1)
      have hqlt : qn < p := by
        have hlt' : r'.val < p ^ (k + 2) := ZMod.val_lt r'
        have hpow : p ^ (k + 2) = p ^ (k + 1) * p := by rw [pow_succ]
        exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt' (by rw [hpow, mul_comm]))
      let j : ZMod p := (qn : ZMod p)
      have hjval : j.val = qn := ZMod.val_natCast_of_lt hqlt
      have hr'_eq : r' = ((r₀.val + j.val * p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))) := by
        have hdiv : r₀.val + j.val * p ^ (k + 1) = r'.val := by
          rw [hjval, ← hmod, mul_comm, add_comm]
          exact Nat.div_add_mod r'.val (p ^ (k + 1))
        rw [hdiv, ZMod.natCast_zmod_val]
      refine ⟨j, Finset.mem_univ _, ?_⟩
      simp only [childEdgeT0, ← hr'_eq, hr']
    · left
      have he2 : e.1.2 = (edgeT0 (p := p) k r₀).1.1 := by
        apply (vertexEquiv p).symm.injective
        rw [hpar, he1, hv_coord, btParent_mk]
        simp only [edgeT0, vertexEquiv_symm_coordToVertex]
        exact btCoord_mk_eq (by push_cast; omega) (by simp)
      exact Subtype.ext (Prod.ext he1 he2)
  · rintro (rfl | ⟨j, _, rfl⟩)
    · rfl
    · simp only [childEdgeT0, edgeT0]
      congr 1
      refine btCoord_mk_eq rfl ?_
      have hlt0 : r₀.val < p ^ (k + 1) := ZMod.val_lt r₀
      have hltj : j.val < p := ZMod.val_lt j
      have hlt : r₀.val + j.val * p ^ (k + 1) < p ^ (k + 2) := calc
        r₀.val + j.val * p ^ (k + 1)
            < p ^ (k + 1) + j.val * p ^ (k + 1) := Nat.add_lt_add_right hlt0 _
        _ = (j.val + 1) * p ^ (k + 1) := by ring
        _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ hltj
        _ = p ^ (k + 2) := by rw [← pow_succ']
      rw [ZMod.val_natCast_of_lt hlt]
      rw [mem_pPowZ_iff]
      have hsub : (r₀.val : ℚ_[p]) - ((r₀.val + j.val * p ^ (k + 1) : ℕ) : ℚ_[p]) =
          -((j.val : ℚ_[p]) * (p : ℚ_[p]) ^ ((k + 1 : ℕ) : ℤ)) := by
        rw [zpow_natCast]; push_cast; ring
      rw [hsub, norm_neg, norm_mul, padic_norm_zpow_p]
      have hj : ‖(j.val : ℚ_[p])‖ ≤ 1 := by
        rw [← PadicInt.coe_natCast j.val]; exact (j.val : ℤ_[p]).2
      exact mul_le_of_le_one_left (zpow_nonneg (le_of_lt (padic_p_pos_real (p := p))) _) hj

lemma childEdgeT0_injective (k : ℕ) (r₀ : ZMod (p ^ (k + 1))) :
    Function.Injective (childEdgeT0 (p := p) k r₀) := by
  intro j₁ j₂ h
  have h1 := edgeT0_injective (p := p) (a₁ := ⟨k + 1, _⟩) (a₂ := ⟨k + 1, _⟩) h
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  have hlt0 : r₀.val < p ^ (k + 1) := ZMod.val_lt r₀
  have hlt1 : r₀.val + j₁.val * p ^ (k + 1) < p ^ (k + 2) := calc
    r₀.val + j₁.val * p ^ (k + 1)
        < p ^ (k + 1) + j₁.val * p ^ (k + 1) := Nat.add_lt_add_right hlt0 _
    _ = (j₁.val + 1) * p ^ (k + 1) := by ring
    _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ (ZMod.val_lt j₁)
    _ = p ^ (k + 2) := by rw [← pow_succ']
  have hlt2 : r₀.val + j₂.val * p ^ (k + 1) < p ^ (k + 2) := calc
    r₀.val + j₂.val * p ^ (k + 1)
        < p ^ (k + 1) + j₂.val * p ^ (k + 1) := Nat.add_lt_add_right hlt0 _
    _ = (j₂.val + 1) * p ^ (k + 1) := by ring
    _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ (ZMod.val_lt j₂)
    _ = p ^ (k + 2) := by rw [← pow_succ']
  have hval := congrArg ZMod.val h2
  rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  have hpos : 0 < p ^ (k + 1) := pow_pos (Fact.out : p.Prime).pos (k + 1)
  have hmul : j₁.val * p ^ (k + 1) = j₂.val * p ^ (k + 1) := Nat.add_left_cancel hval
  exact ZMod.val_injective p (Nat.eq_of_mul_eq_mul_right hpos hmul)

lemma vIEdgeL2_mem_steinberg (p : ℕ) [Fact p.Prime] :
    vIEdgeL2 p ∈ steinbergSubmodule p := by
  classical
  rw [mem_steinbergSubmodule_iff]
  refine ⟨fun e => vIFun_revEdge e, ?_⟩
  have hsum_inT0 : ∀ v : Vertex p, inT0 v → ∑ e ∈ outFinset v, vIEdgeL2 p e = 0 := by
    intro v hv
    rcases hv with ⟨m, z, hm⟩
    cases m with
    | zero =>
      have hv0 : v = ((1 : PGL2 p) : Vertex p) := by
        rw [← coord_base_v0 p]
        apply (vertexEquiv p).symm.injective
        rw [hm, vertexEquiv_symm_coordToVertex]
        exact btCoord_mk_eq rfl (by rw [mem_pPowZ_iff]; simpa using z.2)
      rw [hv0, outFinset_v0]
      have hnotmem : baseEdge p ∉ Finset.univ.image (edgeT0 (p := p) 0) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro r hr
        have := (edgeT0_inT0 0 r).2
        rw [hr] at this
        exact not_inT0_v1 this
      rw [Finset.sum_insert hnotmem, Finset.sum_image (fun r₁ _ r₂ _ h => by
        have h1 := edgeT0_injective (p := p) (a₁ := ⟨0, r₁⟩) (a₂ := ⟨0, r₂⟩) h
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2)]
      change vIFun p (baseEdge p) + ∑ r : ZMod (p ^ 1), vIFun p (edgeT0 0 r) = 0
      simp_rw [vIFun_baseEdge, vIFun_edgeT0]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      simp [hp0]
    | succ k =>
      let r₀ : ZMod (p ^ (k + 1)) := PadicInt.toZModPow (k + 1) z
      have hv_eq : v = (edgeT0 (p := p) k r₀).1.2 := by
        have hker : z - (r₀.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ (k + 1)} := by
          rw [← PadicInt.ker_toZModPow (k + 1), RingHom.mem_ker, map_sub, map_natCast,
            ZMod.natCast_zmod_val, sub_self]
        have hnorm := (PadicInt.norm_le_pow_iff_mem_span_pow (z - (r₀.val : ℤ_[p])) (k + 1)).mpr hker
        have hnorm_q : (z : ℚ_[p]) - (r₀.val : ℚ_[p]) ∈ pPowZ p ((k + 1 : ℕ) : ℤ) := by
          rw [mem_pPowZ_iff]
          change ‖((z - (r₀.val : ℤ_[p]) : ℤ_[p]) : ℚ_[p])‖ ≤ _ at hnorm
          rw [PadicInt.coe_sub, PadicInt.coe_natCast] at hnorm
          simpa [zpow_neg, zpow_natCast] using hnorm
        apply (vertexEquiv p).symm.injective
        rw [hm]
        simp only [edgeT0, vertexEquiv_symm_coordToVertex]
        exact btCoord_mk_eq rfl (by simpa [neg_mem_iff] using (pPowZ p _).neg_mem hnorm_q)
      rw [hv_eq, outFinset_inT0_pos]
      have hnotmem : revEdge (edgeT0 (p := p) k r₀) ∉ Finset.univ.image (childEdgeT0 k r₀) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        have hlt1 := edgeT0_height_lt k r₀
        have hlt2 := edgeT0_height_lt (k + 1) ((r₀.val + j.val * p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2)))
        have hf1 : (edgeT0 (p := p) (k + 1) _).1.1 = (edgeT0 (p := p) k r₀).1.2 :=
          congrArg (fun e : OrientedEdge p => e.1.1) hj
        have hf2 : (edgeT0 (p := p) (k + 1) _).1.2 = (edgeT0 (p := p) k r₀).1.1 :=
          congrArg (fun e : OrientedEdge p => e.1.2) hj
        rw [hf1, hf2] at hlt2
        omega
      rw [Finset.sum_insert hnotmem, Finset.sum_image (fun j₁ _ j₂ _ h => childEdgeT0_injective k r₀ h)]
      change vIFun p (revEdge (edgeT0 k r₀)) + ∑ j : ZMod p, vIFun p (childEdgeT0 k r₀ j) = 0
      simp_rw [vIFun_rev_edgeT0, childEdgeT0, vIFun_edgeT0]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hpow : (p : ℂ) ^ (k + 2) = (p : ℂ) ^ (k + 1) * (p : ℂ) := by rw [pow_succ]
      rw [hpow]
      field_simp [hp0]
      ring
  intro v
  by_cases hv : inT0 v
  · exact hsum_inT0 v hv
  · have hsv : inT0 (sElem p • v) := (inT0_smul_sElem_iff v).mpr hv
    have himg : outFinset (sElem p • v) = (outFinset v).image (smulEdge (sElem p)) := by
      ext e
      rw [mem_outFinset_iff, Finset.mem_image]
      constructor
      · intro he1
        refine ⟨smulEdge (sElem p) e, ?_, smulEdge_sElem_invol e⟩
        rw [mem_outFinset_iff]
        change sElem p • e.1.1 = v
        rw [he1, smul_smul, sElem_mul_self, one_smul]
      · rintro ⟨e', he', rfl⟩
        rw [mem_outFinset_iff] at he'
        change sElem p • e'.1.1 = sElem p • v
        rw [he']
    have h0 := hsum_inT0 (sElem p • v) hsv
    rw [himg, Finset.sum_image (fun e₁ _ e₂ _ h => by
      have := congrArg (smulEdge (sElem p)) h
      simpa [smulEdge_sElem_invol] using this)] at h0
    have hneg : (∑ e ∈ outFinset v, vIEdgeL2 p (smulEdge (sElem p) e)) =
        -(∑ e ∈ outFinset v, vIEdgeL2 p e) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => vIFun_smul_sElem e
    rw [hneg, neg_eq_zero] at h0
    exact h0

/-- The canonical Iwahori-invariant vector `v_I ∈ steinbergSubmodule p`. -/
noncomputable def vI (p : ℕ) [Fact p.Prime] : steinbergSubmodule p :=
  ⟨vIEdgeL2 p, vIEdgeL2_mem_steinberg p⟩

lemma norm_vI_sq (p : ℕ) [Fact p.Prime] :
    ‖vI p‖ ^ 2 = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) :=
  norm_vIEdgeL2_sq p

lemma sum_edgeT0 (f : steinbergSubmodule p) (k : ℕ) :
    ∑ r : ZMod (p ^ (k + 1)), f.1 (edgeT0 k r) = -f.1 (baseEdge p) := by
  classical
  have hf := (mem_steinbergSubmodule_iff f.1).mp f.2
  induction k with
  | zero =>
    have h0 := hf.2 ((1 : PGL2 p) : Vertex p)
    rw [outFinset_v0] at h0
    have hnotmem : baseEdge p ∉ Finset.univ.image (edgeT0 (p := p) 0) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro r hr
      have := (edgeT0_inT0 0 r).2
      rw [hr] at this
      exact not_inT0_v1 this
    rw [Finset.sum_insert hnotmem, Finset.sum_image (fun r₁ _ r₂ _ h => by
      have h1 := edgeT0_injective (p := p) (a₁ := ⟨0, r₁⟩) (a₂ := ⟨0, r₂⟩) h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2)] at h0
    linear_combination h0
  | succ k ih =>
    -- Partition `ZMod (p ^ (k + 2))` via `(r₀, j) ↦ r₀.val + j.val * p ^ (k + 1)`
    let eSplit : ZMod (p ^ (k + 1)) × ZMod p ≃ ZMod (p ^ (k + 2)) :=
      Equiv.ofBijective
        (fun q => ((q.1.val + q.2.val * p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2))))
        ⟨by
          rintro ⟨r₁, j₁⟩ ⟨r₂, j₂⟩ h
          have hlt1 : r₁.val + j₁.val * p ^ (k + 1) < p ^ (k + 2) := calc
            r₁.val + j₁.val * p ^ (k + 1)
                < p ^ (k + 1) + j₁.val * p ^ (k + 1) := Nat.add_lt_add_right (ZMod.val_lt r₁) _
            _ = (j₁.val + 1) * p ^ (k + 1) := by ring
            _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ (ZMod.val_lt j₁)
            _ = p ^ (k + 2) := by rw [← pow_succ']
          have hlt2 : r₂.val + j₂.val * p ^ (k + 1) < p ^ (k + 2) := calc
            r₂.val + j₂.val * p ^ (k + 1)
                < p ^ (k + 1) + j₂.val * p ^ (k + 1) := Nat.add_lt_add_right (ZMod.val_lt r₂) _
            _ = (j₂.val + 1) * p ^ (k + 1) := by ring
            _ ≤ p * p ^ (k + 1) := Nat.mul_le_mul_right _ (ZMod.val_lt j₂)
            _ = p ^ (k + 2) := by rw [← pow_succ']
          have hv := congrArg ZMod.val h
          dsimp only at hv
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
          have hr1 := ZMod.val_lt r₁
          have hr2 := ZMod.val_lt r₂
          have hmod1 : (r₁.val + j₁.val * p ^ (k + 1)) % p ^ (k + 1) = r₁.val := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1]
          have hmod2 : (r₂.val + j₂.val * p ^ (k + 1)) % p ^ (k + 1) = r₂.val := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2]
          have hr : r₁.val = r₂.val := by rw [← hmod1, hv, hmod2]
          have hpos : 0 < p ^ (k + 1) := pow_pos (Fact.out : p.Prime).pos (k + 1)
          have hj : j₁.val = j₂.val := by
            rw [hr] at hv
            exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel hv)
          exact Prod.ext (ZMod.val_injective _ hr) (ZMod.val_injective _ hj),
         by
          intro r
          refine ⟨((r.val % p ^ (k + 1) : ℕ), (r.val / p ^ (k + 1) : ℕ)), ?_⟩
          have hlt1 : r.val % p ^ (k + 1) < p ^ (k + 1) :=
            Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos (k + 1))
          have hlt2 : r.val / p ^ (k + 1) < p := by
            have hlt' : r.val < p ^ (k + 2) := ZMod.val_lt r
            have hpow : p ^ (k + 2) = p ^ (k + 1) * p := by rw [pow_succ]
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt' (by rw [hpow, mul_comm]))
          dsimp only
          rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2]
          have hdiv : r.val % p ^ (k + 1) + r.val / p ^ (k + 1) * p ^ (k + 1) = r.val := by
            rw [mul_comm, add_comm]
            exact Nat.div_add_mod r.val (p ^ (k + 1))
          rw [hdiv, ZMod.natCast_zmod_val]⟩
    rw [← Fintype.sum_equiv eSplit (fun q => f.1 (childEdgeT0 k q.1 q.2))
      (fun r => f.1 (edgeT0 (k + 1) r)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hfiber : ∀ r₀ : ZMod (p ^ (k + 1)),
        ∑ j : ZMod p, f.1 (childEdgeT0 k r₀ j) = f.1 (edgeT0 k r₀) := by
      intro r₀
      have hv := hf.2 (edgeT0 (p := p) k r₀).1.2
      rw [outFinset_inT0_pos] at hv
      have hnotmem : revEdge (edgeT0 (p := p) k r₀) ∉ Finset.univ.image (childEdgeT0 k r₀) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j hj
        have hlt1 := edgeT0_height_lt k r₀
        have hlt2 := edgeT0_height_lt (k + 1) ((r₀.val + j.val * p ^ (k + 1) : ℕ) : ZMod (p ^ (k + 2)))
        have hf1 : (edgeT0 (p := p) (k + 1) _).1.1 = (edgeT0 (p := p) k r₀).1.2 :=
          congrArg (fun e : OrientedEdge p => e.1.1) hj
        have hf2 : (edgeT0 (p := p) (k + 1) _).1.2 = (edgeT0 (p := p) k r₀).1.1 :=
          congrArg (fun e : OrientedEdge p => e.1.2) hj
        rw [hf1, hf2] at hlt2
        omega
      rw [Finset.sum_insert hnotmem, Finset.sum_image (fun j₁ _ j₂ _ h => childEdgeT0_injective k r₀ h),
        hf.1 (edgeT0 k r₀)] at hv
      linear_combination hv
    simp_rw [hfiber]
    exact ih

lemma sum_sElem_edgeT0 (f : steinbergSubmodule p) (k : ℕ) :
    ∑ r : ZMod (p ^ (k + 1)), f.1 (smulEdge (sElem p) (edgeT0 k r)) = f.1 (baseEdge p) := by
  have hf := (mem_steinbergSubmodule_iff f.1).mp f.2
  have h := sum_edgeT0 (steinbergRep p (sElem p) f) k
  have hval : ∀ e : OrientedEdge p, (steinbergRep p (sElem p) f).1 e = f.1 (smulEdge (sElem p) e) := by
    intro e
    change f.1 (smulEdge (sElem p)⁻¹ e) = f.1 (smulEdge (sElem p) e)
    rw [sElem_inv]
  simp_rw [hval] at h
  rw [smulEdge_sElem_baseEdge, hf.1 (baseEdge p), neg_neg] at h
  exact h

lemma hasSum_geom_p_inv_complex :
    HasSum (fun k : ℕ => ((p : ℂ) ^ (k + 1))⁻¹) (((p : ℂ) - 1)⁻¹) := by
  have h := Complex.ofRealCLM.hasSum (hasSum_geom_p_inv (p := p))
  have hval : Complex.ofRealCLM (((p : ℝ) - 1)⁻¹) = ((p : ℂ) - 1)⁻¹ := by
    simp [Complex.ofRealCLM_apply]
  rw [hval] at h
  refine h.congr_fun fun k => ?_
  simp [Complex.ofRealCLM_apply, inv_pow]

/-- The reproducing kernel identity: `⟪v_I, f⟫ = (2(p+1)/(p-1)) * f(e₀)` for all `f ∈ St`. -/
lemma reproducing_kernel (f : steinbergSubmodule p) :
    @inner ℂ (steinbergSubmodule p) _ (vI p) f =
      (2 * ((p : ℂ) + 1) / ((p : ℂ) - 1)) * f.1 (baseEdge p) := by
  have hf := (mem_steinbergSubmodule_iff f.1).mp f.2
  let g : OrientedEdge p → ℂ := fun e => (starRingEnd ℂ) (vIFun p e) * f.1 e
  have hinner : @inner ℂ (steinbergSubmodule p) _ (vI p) f = ∑' e : OrientedEdge p, g e := by
    change @inner ℂ (EdgeL2 p) _ (vIEdgeL2 p) f.1 = _
    rw [lp.inner_eq_tsum]
    refine tsum_congr fun e => ?_
    simp [g, RCLike.inner_apply, mul_comm, vIEdgeL2]
  have hsumm : Summable g := by
    have h := lp.summable_inner (𝕜 := ℂ) (vIEdgeL2 p) f.1
    refine h.congr fun e => ?_
    simp [g, RCLike.inner_apply, mul_comm, vIEdgeL2]
  rw [hinner]
  have htot : HasSum g ((2 * ((p : ℂ) + 1) / ((p : ℂ) - 1)) * f.1 (baseEdge p)) := by
    refine ((edgeDecomp p).hasSum_iff (f := g)).mp ?_
    have hsumm' : Summable (g ∘ edgeDecomp p) :=
      ((edgeDecomp p).summable_iff (f := g)).mpr hsumm
    have h1 : HasSum (fun b : Bool => g (edgeDecomp p (Sum.inl b)))
        (2 * f.1 (baseEdge p)) := by
      have := hasSum_fintype (fun b : Bool => g (edgeDecomp p (Sum.inl b)))
      have hval : (∑ b : Bool, g (edgeDecomp p (Sum.inl b))) = 2 * f.1 (baseEdge p) := by
        simp only [Fintype.sum_bool]
        change (starRingEnd ℂ) (vIFun p (baseEdge p)) * f.1 (baseEdge p) +
          (starRingEnd ℂ) (vIFun p (revEdge (baseEdge p))) * f.1 (revEdge (baseEdge p)) = _
        rw [vIFun_baseEdge, vIFun_rev_baseEdge, hf.1 (baseEdge p)]
        simp; ring
      rwa [hval] at this
    have hbranch : ∀ (s d : Bool),
        HasSum (fun kr : (k : ℕ) × ZMod (p ^ (k + 1)) =>
          g (edgeDecomp p (Sum.inr (s, d, kr))))
          (((p : ℂ) - 1)⁻¹ * f.1 (baseEdge p)) := by
      intro s d
      have hs_branch : Summable (fun kr : (k : ℕ) × ZMod (p ^ (k + 1)) =>
          g (edgeDecomp p (Sum.inr (s, d, kr)))) := by
        exact hsumm'.comp_injective (fun a b h => by
          have := Sum.inr.inj h
          exact (Prod.mk.inj (Prod.mk.inj this).2).2)
      have hfib : ∀ k : ℕ,
          HasSum (fun r : ZMod (p ^ (k + 1)) =>
            g (edgeDecomp p (Sum.inr (s, d, ⟨k, r⟩))))
            (((p : ℂ) ^ (k + 1))⁻¹ * f.1 (baseEdge p)) := by
        intro k
        have hfin := hasSum_fintype (fun r : ZMod (p ^ (k + 1)) =>
          g (edgeDecomp p (Sum.inr (s, d, ⟨k, r⟩))))
        have hconj_p : (starRingEnd ℂ) (((p : ℂ) ^ (k + 1))⁻¹) = ((p : ℂ) ^ (k + 1))⁻¹ := by
          simp
        have hsum_eq : (∑ r : ZMod (p ^ (k + 1)),
            g (edgeDecomp p (Sum.inr (s, d, ⟨k, r⟩)))) =
            ((p : ℂ) ^ (k + 1))⁻¹ * f.1 (baseEdge p) := by
          cases s <;> cases d
          · change ∑ r : ZMod (p ^ (k + 1)),
              (starRingEnd ℂ) (vIFun p (revEdge (edgeT0 k r))) * f.1 (revEdge (edgeT0 k r)) = _
            simp_rw [vIFun_rev_edgeT0, hconj_p, hf.1, mul_neg, Finset.sum_neg_distrib,
              ← Finset.mul_sum, sum_edgeT0]
            ring
          · change ∑ r : ZMod (p ^ (k + 1)),
              (starRingEnd ℂ) (vIFun p (edgeT0 k r)) * f.1 (edgeT0 k r) = _
            simp_rw [vIFun_edgeT0, map_neg, hconj_p, neg_mul, Finset.sum_neg_distrib,
              ← Finset.mul_sum, sum_edgeT0]
            ring
          · change ∑ r : ZMod (p ^ (k + 1)),
              (starRingEnd ℂ) (vIFun p (revEdge (smulEdge (sElem p) (edgeT0 k r)))) *
                f.1 (revEdge (smulEdge (sElem p) (edgeT0 k r))) = _
            simp_rw [vIFun_rev_sElem_edgeT0, map_neg, hconj_p, hf.1, neg_mul_neg,
              ← Finset.mul_sum, sum_sElem_edgeT0]
          · change ∑ r : ZMod (p ^ (k + 1)),
              (starRingEnd ℂ) (vIFun p (smulEdge (sElem p) (edgeT0 k r))) *
                f.1 (smulEdge (sElem p) (edgeT0 k r)) = _
            simp_rw [vIFun_sElem_edgeT0, hconj_p, ← Finset.mul_sum, sum_sElem_edgeT0]
        rwa [hsum_eq] at hfin
      have h := hs_branch.hasSum
      rw [hs_branch.tsum_sigma' (fun k => (hfib k).summable)] at h
      have hts : (∑' k : ℕ, ∑' r : ZMod (p ^ (k + 1)),
          g (edgeDecomp p (Sum.inr (s, d, ⟨k, r⟩)))) =
          ((p : ℂ) - 1)⁻¹ * f.1 (baseEdge p) := by
        simp_rw [fun k => (hfib k).tsum_eq]
        exact ((hasSum_geom_p_inv_complex (p := p)).mul_right (f.1 (baseEdge p))).tsum_eq
      rwa [hts] at h
    have hside : ∀ s : Bool,
        HasSum (fun q : Bool × ((k : ℕ) × ZMod (p ^ (k + 1))) =>
          g (edgeDecomp p (Sum.inr (s, q))))
          (2 * (((p : ℂ) - 1)⁻¹ * f.1 (baseEdge p))) := by
      intro s
      let eB : (((k : ℕ) × ZMod (p ^ (k + 1))) ⊕ ((k : ℕ) × ZMod (p ^ (k + 1)))) ≃
          (Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) :=
        { toFun := Sum.elim (fun x => (false, x)) (fun x => (true, x))
          invFun := fun q => if q.1 then Sum.inr q.2 else Sum.inl q.2
          left_inv := fun x => by rcases x with x | x <;> rfl
          right_inv := fun ⟨b, x⟩ => by cases b <;> rfl }
      refine (eB.hasSum_iff (f := fun q => g (edgeDecomp p (Sum.inr (s, q))))).mp ?_
      have h := hasSum_sum_elim (hbranch s false) (hbranch s true)
      rw [← two_mul] at h
      refine h.congr_fun fun x => by rcases x with x | x <;> rfl
    have h2 : HasSum (fun q : Bool × Bool × ((k : ℕ) × ZMod (p ^ (k + 1))) =>
        g (edgeDecomp p (Sum.inr q)))
        (4 * (((p : ℂ) - 1)⁻¹ * f.1 (baseEdge p))) := by
      let eB2 : (Bool × ((k : ℕ) × ZMod (p ^ (k + 1))) ⊕ Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) ≃
          (Bool × Bool × ((k : ℕ) × ZMod (p ^ (k + 1)))) :=
        { toFun := Sum.elim (fun x => (false, x)) (fun x => (true, x))
          invFun := fun q => if q.1 then Sum.inr q.2 else Sum.inl q.2
          left_inv := fun x => by rcases x with x | x <;> rfl
          right_inv := fun ⟨b, x⟩ => by cases b <;> rfl }
      refine (eB2.hasSum_iff (f := fun q => g (edgeDecomp p (Sum.inr q)))).mp ?_
      have h := hasSum_sum_elim (hside false) (hside true)
      have h4 : 2 * (((p : ℂ) - 1)⁻¹ * f.1 (baseEdge p)) +
          2 * (((p : ℂ) - 1)⁻¹ * f.1 (baseEdge p)) =
          4 * (((p : ℂ) - 1)⁻¹ * f.1 (baseEdge p)) := by ring
      rw [h4] at h
      refine h.congr_fun fun x => by rcases x with x | x <;> rfl
    have hsum := hasSum_sum_elim h1 h2
    have hval : 2 * f.1 (baseEdge p) + 4 * (((p : ℂ) - 1)⁻¹ * f.1 (baseEdge p)) =
        (2 * ((p : ℂ) + 1) / ((p : ℂ) - 1)) * f.1 (baseEdge p) := by
      have hp1 : (p : ℂ) - 1 ≠ 0 := by
        have hlt : (1 : ℝ) < (p : ℝ) := padic_p_gt_one_real (p := p)
        intro h0
        have := congrArg Complex.re h0
        simp at this
        linarith
      field_simp [hp1]
      ring
    rw [hval] at hsum
    refine hsum.congr_fun fun x => by rcases x with b | q <;> rfl
  exact htot.tsum_eq

lemma steinbergRep_vI_inner (g : PGL2 p) (f : steinbergSubmodule p) :
    @inner ℂ (steinbergSubmodule p) _ (steinbergRep p g (vI p)) f =
      (2 * ((p : ℂ) + 1) / ((p : ℂ) - 1)) * f.1 (smulEdge g (baseEdge p)) := by
  have hu := (steinbergRep p g⁻¹).inner_map_map (steinbergRep p g (vI p)) f
  have hcomp : steinbergRep p g⁻¹ (steinbergRep p g (vI p)) = vI p := by
    have : steinbergRep p g⁻¹ (steinbergRep p g (vI p)) = steinbergRep p (g⁻¹ * g) (vI p) := by
      rw [map_mul]; rfl
    rw [this, inv_mul_cancel, map_one]; rfl
  rw [← hu, hcomp, reproducing_kernel]
  congr 1
  change f.1 (smulEdge (g⁻¹)⁻¹ (baseEdge p)) = f.1 (smulEdge g (baseEdge p))
  rw [inv_inv]

lemma vI_I_invariant {i : PGL2 p} (hi : i ∈ I p) :
    steinbergRep p i (vI p) = vI p := by
  apply ext_inner_right ℂ
  intro f
  rw [steinbergRep_vI_inner, reproducing_kernel, (mem_I_iff_smulEdge_baseEdge i).mp hi]

/-- Upper unipotent matrix `[[1, t], [0, 1]]` for `t ∈ ℤ_p`. -/
noncomputable def uMat (t : ℤ_[p]) : GL2 p where
  val := !![1, (t : ℚ_[p]); 0, 1]
  inv := !![1, -(t : ℚ_[p]); 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

noncomputable def uElem (t : ℤ_[p]) : PGL2 p := QuotientGroup.mk (uMat t)

lemma uElem_mem_I (t : ℤ_[p]) : uElem t ∈ I p := by
  rw [mem_I_iff]
  constructor
  · rw [uElem, mem_K_iff_exists_scale]
    refine ⟨1, fun i j => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [uMat, PadicInt.norm_le_one t]
    · simp [uMat, Matrix.det_fin_two]
  · change QuotientGroup.mk (sMat p * uMat t * sMat p) ∈ K p
    rw [mem_K_iff_exists_scale]
    have hp : (p : ℚ_[p]) ≠ 0 := padic_p_ne_zero
    have hmul : (sMat p * uMat t * sMat p).val =
        !![(p : ℚ_[p]), 0; (p : ℚ_[p]) * (p : ℚ_[p]) * (t : ℚ_[p]), (p : ℚ_[p])] := by
      ext i j
      change ((sMat p).val * (uMat t).val * (sMat p).val) i j = _
      fin_cases i <;> fin_cases j <;>
        simp [sMat, uMat, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    refine ⟨Units.mk0 (p : ℚ_[p])⁻¹ (inv_ne_zero hp), fun i j => ?_, ?_⟩
    · rw [hmul]
      fin_cases i <;> fin_cases j <;>
        simp [inv_mul_cancel₀ hp]
      have hpr : (p : ℝ) ≠ 0 := ne_of_gt (padic_p_pos_real (p := p))
      have hsimp : (p : ℝ) * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹ * ‖t‖) = (p : ℝ)⁻¹ * ‖t‖ := by
        field_simp [hpr]
      rw [hsimp]
      exact mul_le_one₀ (inv_le_one_of_one_le₀ (le_of_lt (padic_p_gt_one_real (p := p))))
        (norm_nonneg _) (PadicInt.norm_le_one t)
    · rw [hmul, Matrix.det_fin_two]
      have hdet : ((p : ℚ_[p])⁻¹) ^ 2 * ((p : ℚ_[p]) * (p : ℚ_[p]) - 0 * ((p : ℚ_[p]) * (p : ℚ_[p]) * (t : ℚ_[p]))) = 1 := by
        field_simp [hp]; ring
      change ‖((p : ℚ_[p])⁻¹) ^ 2 * ((p : ℚ_[p]) * (p : ℚ_[p]) - 0 * ((p : ℚ_[p]) * (p : ℚ_[p]) * (t : ℚ_[p])))‖ = 1
      rw [hdet, norm_one]

lemma uElem_smul_coordToVertex (t : ℤ_[p]) (m : ℤ) (b : ℚ_[p]) :
    uElem t • coordToVertex ⟨m, QuotientAddGroup.mk b⟩ =
      coordToVertex ⟨m, QuotientAddGroup.mk (b + (t : ℚ_[p]))⟩ := by
  rw [coordToVertex_mk, coordToVertex_mk]
  have hmul : uMat t * upperMat p m b = upperMat p m (b + (t : ℚ_[p])) := by
    apply Units.ext; ext i j
    change ((uMat t).val * (upperMat p m b).val) i j = (upperMat p m (b + (t : ℚ_[p]))).val i j
    fin_cases i <;> fin_cases j <;>
      simp [uMat, upperMat, Matrix.mul_apply, Fin.sum_univ_two]
  change ((uElem t * QuotientGroup.mk (upperMat p m b) : PGL2 p) : Vertex p) = _
  rw [uElem, ← QuotientGroup.mk_mul, hmul]

lemma uElem_smul_edgeT0 (k : ℕ) (r₁ r₂ : ZMod (p ^ (k + 1))) :
    smulEdge (uElem ((r₂.val : ℤ_[p]) - (r₁.val : ℤ_[p]))) (edgeT0 k r₁) = edgeT0 k r₂ := by
  apply Subtype.ext
  apply Prod.ext
  · change uElem _ • coordToVertex ⟨(k : ℤ), QuotientAddGroup.mk (r₁.val : ℚ_[p])⟩ =
      coordToVertex ⟨(k : ℤ), QuotientAddGroup.mk (r₂.val : ℚ_[p])⟩
    rw [uElem_smul_coordToVertex, PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_natCast]
    congr 1; exact btCoord_mk_eq rfl (by simp)
  · change uElem _ • coordToVertex ⟨((k + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r₁.val : ℚ_[p])⟩ =
      coordToVertex ⟨((k + 1 : ℕ) : ℤ), QuotientAddGroup.mk (r₂.val : ℚ_[p])⟩
    rw [uElem_smul_coordToVertex, PadicInt.coe_sub, PadicInt.coe_natCast, PadicInt.coe_natCast]
    congr 1; exact btCoord_mk_eq rfl (by simp)

/-- Every `I`-invariant vector in `steinbergSubmodule p` is a scalar multiple of `v_I`. -/
lemma I_invariant_unique (f : steinbergSubmodule p)
    (hf : ∀ i ∈ I p, steinbergRep p i f = f) :
    f = f.1 (baseEdge p) • vI p := by
  have hst := (mem_steinbergSubmodule_iff f.1).mp f.2
  have hconst_T0 : ∀ (k : ℕ) (r₁ r₂ : ZMod (p ^ (k + 1))),
      f.1 (edgeT0 k r₁) = f.1 (edgeT0 k r₂) := by
    intro k r₁ r₂
    let t : ℤ_[p] := (r₁.val : ℤ_[p]) - (r₂.val : ℤ_[p])
    have hi : (uElem t)⁻¹ ∈ I p := (I p).inv_mem (uElem_mem_I t)
    have h := congrArg (fun x : steinbergSubmodule p => x.1 (edgeT0 k r₂)) (hf (uElem t)⁻¹ hi)
    change f.1 (smulEdge ((uElem t)⁻¹)⁻¹ (edgeT0 k r₂)) = f.1 (edgeT0 k r₂) at h
    rw [inv_inv, uElem_smul_edgeT0] at h
    exact h
  have hval_T0 : ∀ (k : ℕ) (r : ZMod (p ^ (k + 1))),
      f.1 (edgeT0 k r) = f.1 (baseEdge p) * vIFun p (edgeT0 k r) := by
    intro k r
    have hsum := sum_edgeT0 f k
    have hsum' : ∑ r' : ZMod (p ^ (k + 1)), f.1 (edgeT0 k r') =
        (p ^ (k + 1) : ℂ) * f.1 (edgeT0 k r) := by
      have : ∀ r' : ZMod (p ^ (k + 1)), f.1 (edgeT0 k r') = f.1 (edgeT0 k r) :=
        fun r' => hconst_T0 k r' r
      simp_rw [this]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast; rfl
    rw [hsum'] at hsum
    have hp0 : (p : ℂ) ^ (k + 1) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    rw [vIFun_edgeT0]
    have hmul : (p : ℂ) ^ (k + 1) * f.1 (edgeT0 k r) = -f.1 (baseEdge p) := hsum
    calc f.1 (edgeT0 k r)
        = ((p : ℂ) ^ (k + 1))⁻¹ * ((p : ℂ) ^ (k + 1) * f.1 (edgeT0 k r)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
      _ = ((p : ℂ) ^ (k + 1))⁻¹ * (-f.1 (baseEdge p)) := by rw [hmul]
      _ = f.1 (baseEdge p) * -((p : ℂ) ^ (k + 1))⁻¹ := by ring
  have hs_inv : ∀ i ∈ I p, steinbergRep p i (steinbergRep p (sElem p) f) =
      steinbergRep p (sElem p) f := by
    intro i hi
    have hconj : sElem p * i * sElem p ∈ I p := by
      rw [mem_I_iff] at hi ⊢
      refine ⟨hi.2, ?_⟩
      have h1 : sElem p * (sElem p * i * sElem p) * sElem p = i := by
        rw [← mul_assoc, ← mul_assoc, sElem_mul_self, one_mul, mul_assoc, sElem_mul_self, mul_one]
      rw [h1]
      exact hi.1
    have hconj_eq : sElem p * (sElem p * i * sElem p) = i * sElem p := by
      rw [← mul_assoc, ← mul_assoc, sElem_mul_self, one_mul]
    calc steinbergRep p i (steinbergRep p (sElem p) f)
        = steinbergRep p (i * sElem p) f := by rw [map_mul]; rfl
      _ = steinbergRep p (sElem p * (sElem p * i * sElem p)) f := by rw [hconj_eq]
      _ = steinbergRep p (sElem p) (steinbergRep p (sElem p * i * sElem p) f) := by
          rw [map_mul]; rfl
      _ = steinbergRep p (sElem p) f := by rw [hf _ hconj]
  have hval_T1 : ∀ (k : ℕ) (r : ZMod (p ^ (k + 1))),
      f.1 (smulEdge (sElem p) (edgeT0 k r)) =
        f.1 (baseEdge p) * vIFun p (smulEdge (sElem p) (edgeT0 k r)) := by
    intro k r
    let g := steinbergRep p (sElem p) f
    have hg_eval : ∀ e, g.1 e = f.1 (smulEdge (sElem p) e) := by
      intro e; change f.1 (smulEdge (sElem p)⁻¹ e) = _; rw [sElem_inv]
    have hconst_g : ∀ r₁ r₂ : ZMod (p ^ (k + 1)), g.1 (edgeT0 k r₁) = g.1 (edgeT0 k r₂) := by
      intro r₁ r₂
      let t : ℤ_[p] := (r₁.val : ℤ_[p]) - (r₂.val : ℤ_[p])
      have h := congrArg (fun x : steinbergSubmodule p => x.1 (edgeT0 k r₂))
        (hs_inv (uElem t)⁻¹ ((I p).inv_mem (uElem_mem_I t)))
      change g.1 (smulEdge ((uElem t)⁻¹)⁻¹ (edgeT0 k r₂)) = g.1 (edgeT0 k r₂) at h
      rw [inv_inv, uElem_smul_edgeT0] at h
      exact h
    have hsum := sum_edgeT0 g k
    have hsum' : ∑ r' : ZMod (p ^ (k + 1)), g.1 (edgeT0 k r') = (p ^ (k + 1) : ℂ) * g.1 (edgeT0 k r) := by
      simp_rw [fun r' => hconst_g r' r]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      push_cast; rfl
    rw [hsum'] at hsum
    have hg0 : g.1 (baseEdge p) = -f.1 (baseEdge p) := by
      rw [hg_eval, smulEdge_sElem_baseEdge, hst.1]
    rw [hg0, neg_neg, hg_eval] at hsum
    have hp0 : (p : ℂ) ^ (k + 1) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    rw [vIFun_sElem_edgeT0]
    calc f.1 (smulEdge (sElem p) (edgeT0 k r))
        = ((p : ℂ) ^ (k + 1))⁻¹ * ((p : ℂ) ^ (k + 1) * f.1 (smulEdge (sElem p) (edgeT0 k r))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
      _ = ((p : ℂ) ^ (k + 1))⁻¹ * f.1 (baseEdge p) := by rw [hsum]
      _ = f.1 (baseEdge p) * ((p : ℂ) ^ (k + 1))⁻¹ := by ring
  apply Subtype.ext; ext e
  change f.1 e = f.1 (baseEdge p) * vIFun p e
  obtain ⟨x, rfl⟩ := (edgeDecomp p).surjective e
  rcases x with (b | ⟨s, d, k, r⟩)
  · cases b
    · change f.1 (revEdge (baseEdge p)) = f.1 (baseEdge p) * vIFun p (revEdge (baseEdge p))
      rw [hst.1, vIFun_rev_baseEdge]; ring
    · change f.1 (baseEdge p) = f.1 (baseEdge p) * vIFun p (baseEdge p)
      rw [vIFun_baseEdge, mul_one]
  · cases s <;> cases d
    · change f.1 (revEdge (edgeT0 k r)) = f.1 (baseEdge p) * vIFun p (revEdge (edgeT0 k r))
      rw [hst.1, vIFun_revEdge, hval_T0]; ring
    · exact hval_T0 k r
    · change f.1 (revEdge (smulEdge (sElem p) (edgeT0 k r))) =
        f.1 (baseEdge p) * vIFun p (revEdge (smulEdge (sElem p) (edgeT0 k r)))
      rw [hst.1, vIFun_revEdge, hval_T1]; ring
    · exact hval_T1 k r

/-- Cyclicity of `v_I`: any vector orthogonal to all `π(g) v_I` is zero. -/
lemma eq_zero_of_inner_translate_vI_eq_zero (f : steinbergSubmodule p)
    (hf : ∀ g : PGL2 p, @inner ℂ (steinbergSubmodule p) _ (steinbergRep p g (vI p)) f = 0) :
    f = 0 := by
  apply Subtype.ext; ext e
  obtain ⟨g, rfl⟩ := smulEdge_baseEdge_surjective (p := p) e
  have h := hf g
  rw [steinbergRep_vI_inner] at h
  have hcne : (2 * ((p : ℂ) + 1) / ((p : ℂ) - 1)) ≠ 0 := by
    have hgt : (1 : ℝ) < (p : ℝ) := padic_p_gt_one_real (p := p)
    have hnum : (2 * ((p : ℂ) + 1)) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hden : ((p : ℂ) - 1) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    exact div_ne_zero hnum hden
  exact (mul_eq_zero.mp h).resolve_left hcne

lemma vI_ne_zero (p : ℕ) [Fact p.Prime] : vI p ≠ 0 := by
  intro h
  have := congrArg (fun x : steinbergSubmodule p => x.1 (baseEdge p)) h
  change vIFun p (baseEdge p) = 0 at this
  rw [vIFun_baseEdge] at this
  exact one_ne_zero this

/-- The span of `PGL(2, ℚ_p)`-translates of `v_I` is dense in `steinbergSubmodule p`. -/
lemma topologicalClosure_span_translates_vI (p : ℕ) [Fact p.Prime] :
    (Submodule.span ℂ (Set.range fun g : PGL2 p => steinbergRep p g (vI p))).topologicalClosure = ⊤ := by
  have := completeSpace_steinbergSubmodule p
  set S : Submodule ℂ (steinbergSubmodule p) :=
    Submodule.span ℂ (Set.range fun g : PGL2 p => steinbergRep p g (vI p))
  have horth : S.topologicalClosureᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro f hf
    refine eq_zero_of_inner_translate_vI_eq_zero f fun g => ?_
    have hmem : steinbergRep p g (vI p) ∈ S.topologicalClosure :=
      Submodule.le_topologicalClosure S (Submodule.subset_span ⟨g, rfl⟩)
    exact hf (steinbergRep p g (vI p)) hmem
  have hcl : IsClosed (S.topologicalClosure : Set (steinbergSubmodule p)) :=
    S.isClosed_topologicalClosure
  have : CompleteSpace S.topologicalClosure := hcl.completeSpace_coe
  rw [← S.topologicalClosure.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]

/-- Schur's lemma on `steinbergSubmodule p`: every bounded operator commuting with `steinbergRep p`
is a scalar multiple of the identity. -/
lemma schur_steinberg (T : steinbergSubmodule p →L[ℂ] steinbergSubmodule p)
    (hcomm : ∀ (g : PGL2 p) (x : steinbergSubmodule p),
      T (steinbergRep p g x) = steinbergRep p g (T x)) :
    ∃ c : ℂ, ∀ x : steinbergSubmodule p, T x = c • x := by
  have hI : ∀ i ∈ I p, steinbergRep p i (T (vI p)) = T (vI p) := by
    intro i hi
    rw [← hcomm i (vI p), vI_I_invariant hi]
  have hTvI := I_invariant_unique (T (vI p)) hI
  set c : ℂ := (T (vI p)).1 (baseEdge p)
  refine ⟨c, ?_⟩
  let D : steinbergSubmodule p →L[ℂ] steinbergSubmodule p :=
    T - c • ContinuousLinearMap.id ℂ (steinbergSubmodule p)
  have hcl : IsClosed (LinearMap.ker D.toLinearMap : Set (steinbergSubmodule p)) :=
    D.isClosed_ker
  have hspan : Submodule.span ℂ (Set.range fun g : PGL2 p => steinbergRep p g (vI p)) ≤
      LinearMap.ker D.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    change T (steinbergRep p g (vI p)) - c • steinbergRep p g (vI p) = 0
    rw [hcomm, hTvI, map_smul, sub_self]
  have htop : LinearMap.ker D.toLinearMap = ⊤ := by
    rw [eq_top_iff, ← topologicalClosure_span_translates_vI p]
    exact le_trans (Submodule.topologicalClosure_mono hspan) hcl.closure_subset
  intro x
  have hx : x ∈ LinearMap.ker D.toLinearMap := htop ▸ Submodule.mem_top
  exact sub_eq_zero.mp hx

/-- The Steinberg representation of `PGL(2, ℚ_p)` is irreducible. -/
lemma isIrreducibleUnitary_steinbergRep (p : ℕ) [Fact p.Prime] :
    IsIrreducibleUnitary (steinbergRep p) := by
  have := completeSpace_steinbergSubmodule p
  refine ⟨⟨vI p, 0, vI_ne_zero p⟩, ?_⟩
  intro W hWclosed hWinv
  have : CompleteSpace W := hWclosed.completeSpace_coe
  let P : steinbergSubmodule p →L[ℂ] steinbergSubmodule p := W.starProjection
  have hPcomm : ∀ (g : PGL2 p) (x : steinbergSubmodule p),
      P (steinbergRep p g x) = steinbergRep p g (P x) := by
    intro g x
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hWinv g (P x) (Submodule.starProjection_apply_mem W x)) fun w hw => ?_
    have hw' : steinbergRep p g⁻¹ w ∈ W := hWinv g⁻¹ w hw
    have hu := (steinbergRep p g⁻¹).inner_map_map (steinbergRep p g x - steinbergRep p g (P x)) w
    rw [← hu, map_sub]
    have hcancel : ∀ y : steinbergSubmodule p, steinbergRep p g⁻¹ (steinbergRep p g y) = y := by
      intro y
      have : steinbergRep p g⁻¹ (steinbergRep p g y) = steinbergRep p (g⁻¹ * g) y := by
        rw [map_mul]; rfl
      rw [this, inv_mul_cancel, map_one]; rfl
    rw [hcancel, hcancel]
    exact Submodule.starProjection_inner_eq_zero x (steinbergRep p g⁻¹ w) hw'
  obtain ⟨c, hc⟩ := schur_steinberg P hPcomm
  have hidem : P (P (vI p)) = P (vI p) :=
    congrArg (fun f : steinbergSubmodule p →L[ℂ] steinbergSubmodule p => f (vI p))
      (Submodule.isIdempotentElem_starProjection (K := W))
  have hc2 : c * c = c := by
    rw [hc, hc, smul_smul] at hidem
    have h0 := congrArg (fun x : steinbergSubmodule p => x.1 (baseEdge p)) hidem
    change (c * c) * vIFun p (baseEdge p) = c * vIFun p (baseEdge p) at h0
    simpa [vIFun_baseEdge] using h0
  have hc01 : c = 0 ∨ c = 1 := by
    have hfac : c * (c - 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hc01 with hc0 | hc1
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h1 : P x = x := Submodule.starProjection_eq_self_iff.mpr hx
    rw [hc x, hc0, zero_smul] at h1
    exact h1.symm
  · right
    rw [eq_top_iff]
    intro x _
    rw [← Submodule.starProjection_eq_self_iff, hc x, hc1, one_smul]

/-- Matrix coefficient `g ↦ ⟪π(g) v, w⟫` of the Steinberg representation. -/
noncomputable def stCoeff (v w : steinbergSubmodule p) (g : PGL2 p) : ℂ :=
  @inner ℂ (steinbergSubmodule p) _ (steinbergRep p g v) w

lemma continuous_stCoeff_vI (w : steinbergSubmodule p) :
    Continuous (stCoeff (vI p) w) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  have hopen : IsOpen (g₀ • (I p : Set (PGL2 p))) :=
    (Homeomorph.mulLeft g₀).isOpenMap _ (isOpen_I p)
  have hmem : g₀ ∈ g₀ • (I p : Set (PGL2 p)) := ⟨1, (I p).one_mem, mul_one g₀⟩
  refine ContinuousAt.congr (f := fun _ => stCoeff (vI p) w g₀) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds hmem] with g hg
  rcases hg with ⟨i, hi, rfl⟩
  simp only [stCoeff, steinbergRep_vI_inner]
  congr 1
  apply congrArg w.1
  symm
  change smulEdge (g₀ * i) (baseEdge p) = smulEdge g₀ (baseEdge p)
  rw [smulEdge_baseEdge_eq_iff]
  simpa [mul_assoc] using (I p).inv_mem hi

lemma lintegral_stCoeff_vI [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] (w : steinbergSubmodule p) :
    ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff (vI p) w g‖ ^ 2) ∂μ =
      ENNReal.ofReal ((2 * (μ (K p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) * ‖vI p‖ ^ 2 * ‖w‖ ^ 2) := by
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (padic_p_gt_one_real (p := p))
  have hpos_val : 0 ≤ 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by positivity
  have hnorm_coeff : ∀ g : PGL2 p,
      ENNReal.ofReal (‖stCoeff (vI p) w g‖ ^ 2) =
        ENNReal.ofReal ((2 * ((p : ℝ) + 1) / ((p : ℝ) - 1)) ^ 2) *
          ENNReal.ofReal (‖w.1 (smulEdge g (baseEdge p))‖ ^ 2) := by
    intro g
    simp only [stCoeff, steinbergRep_vI_inner, norm_mul, mul_pow]
    have hC : ‖(2 * ((p : ℂ) + 1) / ((p : ℂ) - 1))‖ = 2 * ((p : ℝ) + 1) / ((p : ℝ) - 1) := by
      rw [norm_div, norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hnum : ‖((p : ℂ) + 1)‖ = (p : ℝ) + 1 := by
        have : ((p : ℂ) + 1) = (((p : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hden : ‖((p : ℂ) - 1)‖ = (p : ℝ) - 1 := by
        have : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp1)]
      rw [h2, hnum, hden]
    rw [hC, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [hnorm_coeff]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_smulEdge_eq_tsum μ (fun e : OrientedEdge p => ENNReal.ofReal (‖w.1 e‖ ^ 2))]
  have htsum_w : (∑' e : OrientedEdge p, ENNReal.ofReal (‖w.1 e‖ ^ 2)) = ENNReal.ofReal (‖w‖ ^ 2) := by
    have hs : Summable (fun e : OrientedEdge p => ‖w.1 e‖ ^ 2) := by
      have := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp (lp.memℓp w.1)
      simpa using this
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs]
    congr 1
    have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) w.1
    have h2 : (2 : ENNReal).toReal = 2 := by norm_num
    rw [h2] at h
    simp only [Real.rpow_two] at h
    exact h.symm
  rw [htsum_w]
  have hμI_ne_top : μ (I p : Set (PGL2 p)) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_) (isCompact_K p).measure_lt_top)
    intro x hx; exact ((mem_I_iff x).mp hx).1
  have hμI_eq : μ (I p : Set (PGL2 p)) = ENNReal.ofReal ((μ (K p : Set (PGL2 p))).toReal / ((p : ℝ) + 1)) := by
    have hKI := measure_K_eq_mul_measure_I μ
    have hreal : (μ (K p : Set (PGL2 p))).toReal = ((p : ℝ) + 1) * (μ (I p : Set (PGL2 p))).toReal := by
      have := congrArg ENNReal.toReal hKI
      rw [ENNReal.toReal_mul] at this
      have hp1r : ((p : ENNReal) + 1).toReal = (p : ℝ) + 1 := by
        rw [ENNReal.toReal_add (ENNReal.natCast_ne_top p) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one]
      rwa [hp1r] at this
    rw [← ENNReal.ofReal_toReal hμI_ne_top]
    congr 1
    have hp1ne : (p : ℝ) + 1 ≠ 0 := by positivity
    rw [hreal, mul_div_cancel_left₀ _ hp1ne]
  rw [hμI_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [norm_vI_sq]
  have hp1ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hpm1ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hp1
  field_simp [hp1ne, hpm1ne]

lemma ofReal_norm_eq_enorm_complex (x : ℂ) : ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]; rfl

lemma eLpNorm_sq_eq_lintegral {G : Type*} [MeasurableSpace G] (μ : Measure G) (f : G → ℂ) :
    (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ g : G, ENNReal.ofReal (‖f g‖ ^ 2) ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
  refine lintegral_congr fun g => ?_
  rw [← ofReal_norm_eq_enorm_complex, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (norm_nonneg _)]

lemma lintegral_of_Lp_norm_sq {G : Type*} [MeasurableSpace G] (μ : Measure G) (F : Lp ℂ 2 μ) :
    ∫⁻ g : G, ENNReal.ofReal (‖F g‖ ^ 2) ∂μ = ENNReal.ofReal (‖F‖ ^ 2) := by
  rw [← eLpNorm_sq_eq_lintegral, Lp.norm_def, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    ENNReal.rpow_natCast, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F)]

/-- Submodule of vectors in `steinbergSubmodule p` whose matrix coefficients are continuous and
bounded into `L²(μ)`. -/
noncomputable def goodSteinbergSubmodule [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) : Submodule ℂ (steinbergSubmodule p) where
  carrier := {v | ∃ C : ℝ, 0 ≤ C ∧ ∀ w : steinbergSubmodule p,
    Continuous (stCoeff v w) ∧ MemLp (stCoeff v w) 2 μ ∧
      eLpNorm (stCoeff v w) 2 μ ≤ ENNReal.ofReal (C * ‖w‖)}
  zero_mem' := ⟨0, le_rfl, fun w => by
    have h0 : stCoeff (0 : steinbergSubmodule p) w = 0 := by
      ext g; simp [stCoeff]
    rw [h0]
    exact ⟨continuous_const, MemLp.zero, by simp⟩⟩
  add_mem' := by
    rintro v₁ v₂ ⟨C₁, hC₁, hv₁⟩ ⟨C₂, hC₂, hv₂⟩
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun w => ?_⟩
    have hadd : stCoeff (v₁ + v₂) w = stCoeff v₁ w + stCoeff v₂ w := by
      ext g; simp [stCoeff]
    rw [hadd]
    refine ⟨(hv₁ w).1.add (hv₂ w).1, (hv₁ w).2.1.add (hv₂ w).2.1, ?_⟩
    calc eLpNorm (stCoeff v₁ w + stCoeff v₂ w) 2 μ
        ≤ eLpNorm (stCoeff v₁ w) 2 μ + eLpNorm (stCoeff v₂ w) 2 μ :=
          eLpNorm_add_le (hv₁ w).2.1.aestronglyMeasurable (hv₂ w).2.1.aestronglyMeasurable (by norm_num)
      _ ≤ ENNReal.ofReal (C₁ * ‖w‖) + ENNReal.ofReal (C₂ * ‖w‖) :=
          add_le_add (hv₁ w).2.2 (hv₂ w).2.2
      _ = ENNReal.ofReal ((C₁ + C₂) * ‖w‖) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC₁ (norm_nonneg _)) (mul_nonneg hC₂ (norm_nonneg _)), add_mul]
  smul_mem' := by
    rintro a v ⟨C, hC, hv⟩
    refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, fun w => ?_⟩
    have hsm : stCoeff (a • v) w = ((starRingEnd ℂ) a) • stCoeff v w := by
      ext g; simp [stCoeff, mul_comm]
    rw [hsm]
    refine ⟨continuous_const.smul (hv w).1, (hv w).2.1.const_smul _, ?_⟩
    rw [eLpNorm_const_smul, ← ofReal_norm_eq_enorm_complex, Complex.norm_conj]
    calc ENNReal.ofReal ‖a‖ * eLpNorm (stCoeff v w) 2 μ
        ≤ ENNReal.ofReal ‖a‖ * ENNReal.ofReal (C * ‖w‖) :=
          mul_le_mul_of_nonneg_left (hv w).2.2 zero_le
      _ = ENNReal.ofReal (‖a‖ * C * ‖w‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]

lemma mem_goodSteinbergSubmodule_translate [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] (h : PGL2 p) :
    steinbergRep p h (vI p) ∈ goodSteinbergSubmodule μ := by
  have := isMulRightInvariant_PGL2 μ
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (padic_p_gt_one_real (p := p))
  have hKpos : 0 < (μ (K p : Set (PGL2 p))).toReal := measure_K_toReal_pos μ
  set c : ℝ := 2 * (μ (K p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hc_pos : 0 < c := by positivity
  refine ⟨Real.sqrt c * ‖vI p‖, by positivity, fun w => ?_⟩
  have hcomp : stCoeff (steinbergRep p h (vI p)) w = (stCoeff (vI p) w) ∘ (· * h) := by
    ext g
    simp only [stCoeff, Function.comp_apply]
    congr 1
    rw [map_mul]; rfl
  have hcont : Continuous (stCoeff (steinbergRep p h (vI p)) w) := by
    rw [hcomp]; exact (continuous_stCoeff_vI w).comp (continuous_mul_const h)
  have hlint : ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff (steinbergRep p h (vI p)) w g‖ ^ 2) ∂μ =
      ENNReal.ofReal (c * ‖vI p‖ ^ 2 * ‖w‖ ^ 2) := by
    rw [hcomp]
    have hmeas : Measurable (fun g : PGL2 p => ENNReal.ofReal (‖stCoeff (vI p) w g‖ ^ 2)) :=
      (ENNReal.continuous_ofReal.comp ((continuous_stCoeff_vI w).norm.pow 2)).measurable
    have hright := lintegral_map (μ := μ) hmeas (continuous_mul_const h).measurable
    rw [Measure.IsMulRightInvariant.map_mul_right_eq_self] at hright
    simp only [Function.comp_apply]
    rw [← hright]
    exact lintegral_stCoeff_vI μ w
  have heLp : eLpNorm (stCoeff (steinbergRep p h (vI p)) w) 2 μ =
      ENNReal.ofReal (Real.sqrt c * ‖vI p‖ * ‖w‖) := by
    have hsq : (eLpNorm (stCoeff (steinbergRep p h (vI p)) w) 2 μ) ^ (2 : ℝ) =
        (ENNReal.ofReal (Real.sqrt c * ‖vI p‖ * ‖w‖)) ^ (2 : ℝ) := by
      rw [eLpNorm_sq_eq_lintegral, hlint, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hc_pos)]
    have hpow := congrArg (fun x : ENNReal => x ^ ((1 / 2 : ℝ))) hsq
    simp only [← ENNReal.rpow_mul] at hpow
    norm_num at hpow
    exact hpow
  refine ⟨hcont, ⟨hcont.aestronglyMeasurable, by rw [heLp]; exact ENNReal.ofReal_lt_top⟩, le_of_eq heLp⟩

lemma lintegral_stCoeff_of_mem_good [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure]
    (v : steinbergSubmodule p) (hv : v ∈ goodSteinbergSubmodule μ) (w : steinbergSubmodule p) :
    ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff v w g‖ ^ 2) ∂μ =
      ENNReal.ofReal ((2 * (μ (K p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)) * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by
  have := completeSpace_steinbergSubmodule p
  have := isInvInvariant_PGL2 μ
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (padic_p_gt_one_real (p := p))
  have hKpos : 0 < (μ (K p : Set (PGL2 p))).toReal := measure_K_toReal_pos μ
  set c : ℝ := 2 * (μ (K p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hc_pos : 0 < c := by positivity
  revert w
  rcases hv with ⟨C, hC, hspec⟩
  -- Build the bounded linear map `Φ : St →L[ℂ] Lp ℂ 2 μ`
  let Φ_lin : steinbergSubmodule p →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun w => (hspec w).2.1.toLp (stCoeff v w)
      map_add' := fun w₁ w₂ => by
        apply Lp.ext
        filter_upwards [(hspec (w₁ + w₂)).2.1.coeFn_toLp, (hspec w₁).2.1.coeFn_toLp,
          (hspec w₂).2.1.coeFn_toLp, Lp.coeFn_add ((hspec w₁).2.1.toLp _) ((hspec w₂).2.1.toLp _)]
          with g h12 h1 h2 hadd
        rw [h12, hadd, Pi.add_apply, h1, h2]
        simp [stCoeff]
      map_smul' := fun a w => by
        apply Lp.ext
        filter_upwards [(hspec (a • w)).2.1.coeFn_toLp, (hspec w).2.1.coeFn_toLp,
          Lp.coeFn_smul a ((hspec w).2.1.toLp _)] with g ha hw hsm
        rw [ha, RingHom.id_apply, hsm, Pi.smul_apply, hw, smul_eq_mul]
        simp [stCoeff] }
  let Φ : steinbergSubmodule p →L[ℂ] Lp ℂ 2 μ :=
    Φ_lin.mkContinuous C fun w => by
      change ‖(hspec w).2.1.toLp (stCoeff v w)‖ ≤ C * ‖w‖
      rw [Lp.norm_def, eLpNorm_congr_ae (hspec w).2.1.coeFn_toLp]
      have hle := (hspec w).2.2
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg _))] at htr
  have hΦ_eq : ∀ y : steinbergSubmodule p, Φ y = (hspec y).2.1.toLp (stCoeff v y) := fun _ => rfl
  let T : steinbergSubmodule p →L[ℂ] steinbergSubmodule p := Φ.adjoint.comp Φ
  have hTcomm : ∀ (x : PGL2 p) (w : steinbergSubmodule p),
      T (steinbergRep p x w) = steinbergRep p x (T w) := by
    intro x w₁
    apply ext_inner_right ℂ
    intro w₂
    have hw₂_eq : w₂ = steinbergRep p x (steinbergRep p x⁻¹ w₂) := by
      have : steinbergRep p x (steinbergRep p x⁻¹ w₂) = steinbergRep p (x * x⁻¹) w₂ := by
        rw [map_mul]; rfl
      rw [this, mul_inv_cancel, map_one]; rfl
    set u₂ := steinbergRep p x⁻¹ w₂
    rw [hw₂_eq]
    have h1 : @inner ℂ _ _ (T (steinbergRep p x w₁)) (steinbergRep p x u₂) =
        @inner ℂ _ _ (Φ (steinbergRep p x w₁)) (Φ (steinbergRep p x u₂)) := by
      simp [T, ContinuousLinearMap.adjoint_inner_left]
    have h2 : @inner ℂ _ _ (steinbergRep p x (T w₁)) (steinbergRep p x u₂) =
        @inner ℂ _ _ (Φ w₁) (Φ u₂) := by
      rw [(steinbergRep p x).inner_map_map]
      simp [T, ContinuousLinearMap.adjoint_inner_left]
    rw [h1, h2, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have hae1 : ∀ᵐ g ∂μ, @inner ℂ ℂ _ ((Φ (steinbergRep p x w₁)) g) ((Φ (steinbergRep p x u₂)) g) =
        @inner ℂ ℂ _ (stCoeff v w₁ (x⁻¹ * g)) (stCoeff v u₂ (x⁻¹ * g)) := by
      simp_rw [hΦ_eq]
      filter_upwards [(hspec (steinbergRep p x w₁)).2.1.coeFn_toLp,
        (hspec (steinbergRep p x u₂)).2.1.coeFn_toLp] with g hgw hgu
      rw [hgw, hgu]
      have hshift : ∀ y : steinbergSubmodule p,
          stCoeff v (steinbergRep p x y) g = stCoeff v y (x⁻¹ * g) := by
        intro y
        simp only [stCoeff]
        have hu := (steinbergRep p x⁻¹).inner_map_map (steinbergRep p g v) (steinbergRep p x y)
        have h1' : steinbergRep p x⁻¹ (steinbergRep p g v) = steinbergRep p (x⁻¹ * g) v := by
          rw [map_mul]; rfl
        have h2' : steinbergRep p x⁻¹ (steinbergRep p x y) = y := by
          have : steinbergRep p x⁻¹ (steinbergRep p x y) = steinbergRep p (x⁻¹ * x) y := by
            rw [map_mul]; rfl
          rw [this, inv_mul_cancel, map_one]; rfl
        rw [← hu, h1', h2']
      rw [hshift, hshift]
    have hae2 : ∀ᵐ g ∂μ, @inner ℂ ℂ _ ((Φ w₁) g) ((Φ u₂) g) =
        @inner ℂ ℂ _ (stCoeff v w₁ g) (stCoeff v u₂ g) := by
      simp_rw [hΦ_eq]
      filter_upwards [(hspec w₁).2.1.coeFn_toLp, (hspec u₂).2.1.coeFn_toLp] with g hgw hgu
      rw [hgw, hgu]
    rw [integral_congr_ae hae1, integral_congr_ae hae2]
    exact MeasureTheory.integral_mul_left_eq_self
      (fun g => @inner ℂ ℂ _ (stCoeff v w₁ g) (stCoeff v u₂ g)) x⁻¹
  obtain ⟨lam, hlam⟩ := schur_steinberg T hTcomm
  have hnorm_sq : ∀ w : steinbergSubmodule p, ‖Φ w‖ ^ 2 = lam.re * ‖w‖ ^ 2 := by
    intro w
    have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left Φ w
    change (‖Φ w‖ ^ 2 : ℝ) = Complex.re (@inner ℂ _ _ (T w) w) at h
    rw [hlam w] at h
    simpa [inner_smul_left, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_comm] using h
  -- Evaluate at `w = vI p` using `isInvInvariant_PGL2 μ`
  have hlam_re : lam.re = c * ‖v‖ ^ 2 := by
    have hPhi_vI : ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff v (vI p) g‖ ^ 2) ∂μ =
        ENNReal.ofReal (‖Φ (vI p)‖ ^ 2) := by
      rw [← lintegral_of_Lp_norm_sq μ (Φ (vI p))]
      refine lintegral_congr_ae ?_
      rw [hΦ_eq]
      filter_upwards [(hspec (vI p)).2.1.coeFn_toLp] with g hg
      rw [hg]
    have hinv_eq : ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff v (vI p) g‖ ^ 2) ∂μ =
        ENNReal.ofReal (c * ‖vI p‖ ^ 2 * ‖v‖ ^ 2) := by
      have hsymm : ∀ g : PGL2 p, ‖stCoeff v (vI p) g‖ ^ 2 = ‖stCoeff (vI p) v g⁻¹‖ ^ 2 := by
        intro g
        simp only [stCoeff]
        have hu := (steinbergRep p g⁻¹).inner_map_map (steinbergRep p g v) (vI p)
        have hcomp : steinbergRep p g⁻¹ (steinbergRep p g v) = v := by
          have : steinbergRep p g⁻¹ (steinbergRep p g v) = steinbergRep p (g⁻¹ * g) v := by
            rw [map_mul]; rfl
          rw [this, inv_mul_cancel, map_one]; rfl
        rw [← hu, hcomp, norm_inner_symm]
      simp_rw [hsymm]
      have hmeas : Measurable (fun g : PGL2 p => ENNReal.ofReal (‖stCoeff (vI p) v g‖ ^ 2)) :=
        (ENNReal.continuous_ofReal.comp ((continuous_stCoeff_vI v).norm.pow 2)).measurable
      have hmap := lintegral_map (μ := μ) hmeas continuous_inv.measurable
      have hinv_m : Measure.map Inv.inv μ = μ := Measure.inv_eq_self μ
      rw [hinv_m] at hmap
      rw [← hmap]
      exact lintegral_stCoeff_vI μ v
    rw [hinv_eq] at hPhi_vI
    have hreal : c * ‖vI p‖ ^ 2 * ‖v‖ ^ 2 = ‖Φ (vI p)‖ ^ 2 :=
      (ENNReal.ofReal_eq_ofReal_iff (by positivity) (sq_nonneg _)).mp hPhi_vI
    rw [hnorm_sq (vI p)] at hreal
    have hvI_pos : ‖vI p‖ ^ 2 ≠ 0 := by
      rw [norm_vI_sq]; positivity
    nlinarith [mul_right_cancel₀ hvI_pos (by linarith : lam.re * ‖vI p‖ ^ 2 = (c * ‖v‖ ^ 2) * ‖vI p‖ ^ 2)]
  intro w
  have hPhi_w : ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff v w g‖ ^ 2) ∂μ =
      ENNReal.ofReal (‖Φ w‖ ^ 2) := by
    rw [← lintegral_of_Lp_norm_sq μ (Φ w)]
    refine lintegral_congr_ae ?_
    rw [hΦ_eq]
    filter_upwards [(hspec w).2.1.coeFn_toLp] with g hg
    rw [hg]
  rw [hPhi_w, hnorm_sq w, hlam_re]

/-- The Steinberg representation has formal dimension `(p - 1) / (2 * μ(K))` for every Haar measure `μ`. -/
lemma hasFormalDim_steinbergRep [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure] :
    HasFormalDim μ (steinbergRep p) (((p : ℝ) - 1) / (2 * (μ (K p : Set (PGL2 p))).toReal)) := by
  have := completeSpace_steinbergSubmodule p
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (padic_p_gt_one_real (p := p))
  have hKpos : 0 < (μ (K p : Set (PGL2 p))).toReal := measure_K_toReal_pos μ
  set c : ℝ := 2 * (μ (K p : Set (PGL2 p))).toReal / ((p : ℝ) - 1)
  have hc_pos : 0 < c := by positivity
  have hd_pos : 0 < ((p : ℝ) - 1) / (2 * (μ (K p : Set (PGL2 p))).toReal) := by positivity
  have hd_inv : (((p : ℝ) - 1) / (2 * (μ (K p : Set (PGL2 p))).toReal))⁻¹ = c := by
    simp [c, inv_div]
  refine ⟨hd_pos, ?_⟩
  rw [hd_inv]
  set V0 := goodSteinbergSubmodule μ
  have hV0_id : ∀ (v : steinbergSubmodule p), v ∈ V0 → ∀ w : steinbergSubmodule p,
      ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff v w g‖ ^ 2) ∂μ =
        ENNReal.ofReal (c * ‖v‖ ^ 2 * ‖w‖ ^ 2) :=
    fun v hv w => lintegral_stCoeff_of_mem_good μ v hv w
  have hV0_dense : Dense (V0 : Set (steinbergSubmodule p)) := by
    have hle : Submodule.span ℂ (Set.range fun h : PGL2 p => steinbergRep p h (vI p)) ≤ V0 := by
      rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      exact mem_goodSteinbergSubmodule_translate μ h
    have htop : V0.topologicalClosure = ⊤ := by
      rw [eq_top_iff, ← topologicalClosure_span_translates_vI p]
      exact Submodule.topologicalClosure_mono hle
    intro x
    have hx : x ∈ V0.topologicalClosure := htop ▸ Submodule.mem_top
    exact hx
  intro v w
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp (hV0_dense v)
  -- For each `n`, build `F n : Lp ℂ 2 μ` representing `stCoeff (u n) w`
  have hmemLp : ∀ n : ℕ, MemLp (stCoeff (u n) w) 2 μ := fun n =>
    let ⟨_, _, hspec⟩ := hu_mem n
    (hspec w).2.1
  let F : ℕ → Lp ℂ 2 μ := fun n => (hmemLp n).toLp (stCoeff (u n) w)
  have hF_norm_sq : ∀ n : ℕ, ‖F n‖ ^ 2 = c * ‖u n‖ ^ 2 * ‖w‖ ^ 2 := by
    intro n
    have h1 := lintegral_of_Lp_norm_sq μ (F n)
    have h2 : ∫⁻ g : PGL2 p, ENNReal.ofReal (‖F n g‖ ^ 2) ∂μ =
        ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff (u n) w g‖ ^ 2) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [(hmemLp n).coeFn_toLp] with g hg
      rw [hg]
    rw [h2, hV0_id (u n) (hu_mem n) w] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (sq_nonneg _)).mp h1).symm
  have hF_diff_sq : ∀ m n : ℕ, ‖F m - F n‖ ^ 2 = c * ‖u m - u n‖ ^ 2 * ‖w‖ ^ 2 := by
    intro m n
    have h1 := lintegral_of_Lp_norm_sq μ (F m - F n)
    have h2 : ∫⁻ g : PGL2 p, ENNReal.ofReal (‖(F m - F n) g‖ ^ 2) ∂μ =
        ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff (u m - u n) w g‖ ^ 2) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F m) (F n), (hmemLp m).coeFn_toLp, (hmemLp n).coeFn_toLp]
        with g hsub hm hn
      rw [hsub, Pi.sub_apply, hm, hn]
      simp [stCoeff]
    rw [h2, hV0_id (u m - u n) (V0.sub_mem (hu_mem m) (hu_mem n)) w] at h1
    exact ((ENNReal.ofReal_eq_ofReal_iff (by positivity) (sq_nonneg _)).mp h1).symm
  have hF_cauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hK_pos : 0 < Real.sqrt c * ‖w‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_tend.cauchySeq (ε / (Real.sqrt c * ‖w‖ + 1))
      (div_pos hε hK_pos)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖F m - F n‖ = Real.sqrt c * ‖u m - u n‖ * ‖w‖ := by
      have hsq : ‖F m - F n‖ ^ 2 = (Real.sqrt c * ‖u m - u n‖ * ‖w‖) ^ 2 := by
        rw [hF_diff_sq m n, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hc_pos)]
      nlinarith [norm_nonneg (F m - F n), show 0 ≤ Real.sqrt c * ‖u m - u n‖ * ‖w‖ from by positivity]
    rw [hnorm]
    have hdist : ‖u m - u n‖ < ε / (Real.sqrt c * ‖w‖ + 1) := by
      simpa [dist_eq_norm] using hN m hm n hn
    calc Real.sqrt c * ‖u m - u n‖ * ‖w‖
        = (Real.sqrt c * ‖w‖) * ‖u m - u n‖ := by ring
      _ ≤ (Real.sqrt c * ‖w‖ + 1) * ‖u m - u n‖ := by
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Real.sqrt c * ‖w‖ + 1) * (ε / (Real.sqrt c * ‖w‖ + 1)) :=
          mul_lt_mul_of_pos_left hdist hK_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hK_pos)
  obtain ⟨Flim, hFlim⟩ := cauchySeq_tendsto_of_complete hF_cauchy
  have hFlim_norm_sq : ‖Flim‖ ^ 2 = c * ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    have ht1 : Filter.Tendsto (fun n => ‖F n‖ ^ 2) Filter.atTop (𝓝 (‖Flim‖ ^ 2)) :=
      (hFlim.norm).pow 2
    have ht2 : Filter.Tendsto (fun n => c * ‖u n‖ ^ 2 * ‖w‖ ^ 2) Filter.atTop
        (𝓝 (c * ‖v‖ ^ 2 * ‖w‖ ^ 2)) :=
      ((hu_tend.norm.pow 2).const_mul c).mul_const (‖w‖ ^ 2)
    simp_rw [hF_norm_sq] at ht1
    exact tendsto_nhds_unique ht1 ht2
  -- Extract an a.e.-convergent subsequence of `F n` to `Flim`
  have htm : TendstoInMeasure μ (fun n g => F n g) Filter.atTop (fun g => Flim g) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (fun n => Lp.aestronglyMeasurable (F n)) (Lp.aestronglyMeasurable Flim) ?_
    have ht0 : Filter.Tendsto (fun n => ENNReal.ofReal ‖F n - Flim‖) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun n => ‖F n - Flim‖) Filter.atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hFlim
      have h2 := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h1
      rwa [ENNReal.ofReal_zero] at h2
    refine ht0.congr fun n => ?_
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (Lp.coeFn_sub (F n) Flim)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := htm.exists_seq_tendsto_ae
  have hae_eq : (fun g => Flim g) =ᵐ[μ] stCoeff v w := by
    have hall : ∀ᵐ g ∂μ, ∀ n : ℕ, F n g = stCoeff (u n) w g :=
      ae_all_iff.mpr fun n => (hmemLp n).coeFn_toLp
    filter_upwards [hφ_ae, hall] with g hg_lim hg_eq
    have hpt : Filter.Tendsto (fun k => stCoeff (u (φ k)) w g) Filter.atTop (𝓝 (stCoeff v w g)) := by
      have hcont_v : Continuous (fun x : steinbergSubmodule p => stCoeff x w g) :=
        (continuous_inner.comp (((steinbergRep p g).continuous).prodMk continuous_const))
      exact (hcont_v.tendsto v).comp (hu_tend.comp hφ_mono.tendsto_atTop)
    have hpt' : Filter.Tendsto (fun k => stCoeff (u (φ k)) w g) Filter.atTop (𝓝 (Flim g)) :=
      hg_lim.congr fun k => hg_eq (φ k)
    exact tendsto_nhds_unique hpt' hpt
  calc ∫⁻ g : PGL2 p, ENNReal.ofReal (‖stCoeff v w g‖ ^ 2) ∂μ
      = ∫⁻ g : PGL2 p, ENNReal.ofReal (‖Flim g‖ ^ 2) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae_eq] with g hg
        rw [hg]
    _ = ENNReal.ofReal (‖Flim‖ ^ 2) := lintegral_of_Lp_norm_sq μ Flim
    _ = ENNReal.ofReal (c * ‖v‖ ^ 2 * ‖w‖ ^ 2) := by rw [hFlim_norm_sq]

end Section4

section Section5

variable {p : ℕ} [Fact p.Prime]

open Classical in
/-- Intersection of a compact set with a discrete subgroup of `PGL2 p` is finite. -/
lemma finite_inter_compact_discrete {Γ : Subgroup (PGL2 p)} (hdisc : IsDiscreteSubgroup Γ)
    {C : Set (PGL2 p)} (hC : IsCompact C) :
    (C ∩ (Γ : Set (PGL2 p))).Finite := by
  have : DiscreteTopology Γ := hdisc
  have h1_open : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
  rw [isOpen_induced_iff] at h1_open
  obtain ⟨U, hU_open, hU_eq⟩ := h1_open
  have h1U : (1 : PGL2 p) ∈ U := by
    have : (1 : Γ) ∈ ((↑) : Γ → PGL2 p) ⁻¹' U := by rw [hU_eq]; rfl
    exact this
  have hcont : Continuous (fun xy : PGL2 p × PGL2 p => xy.1⁻¹ * xy.2) :=
    continuous_fst.inv.mul continuous_snd
  have hmem_nhds : (fun xy : PGL2 p × PGL2 p => xy.1⁻¹ * xy.2) ⁻¹' U ∈ 𝓝 ((1 : PGL2 p), (1 : PGL2 p)) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds h1U)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem_nhds
  obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := hmem_nhds
  obtain ⟨V₁, hV₁W, hV₁_open, h1V₁⟩ := mem_nhds_iff.mp hW₁
  obtain ⟨V₂, hV₂W, hV₂_open, h1V₂⟩ := mem_nhds_iff.mp hW₂
  set V : Set (PGL2 p) := V₁ ∩ V₂
  have hV_open : IsOpen V := hV₁_open.inter hV₂_open
  have h1V : (1 : PGL2 p) ∈ V := ⟨h1V₁, h1V₂⟩
  have hV_mul : ∀ a ∈ V, ∀ b ∈ V, a⁻¹ * b ∈ U := fun a ha b hb =>
    hWsub (Set.mk_mem_prod (hV₁W ha.1) (hV₂W hb.2))
  have hcov : C ⊆ ⋃ x ∈ C, (fun y => x * y) '' V := by
    intro x hx
    exact Set.mem_biUnion hx ⟨1, h1V, mul_one x⟩
  have hopen_cov : ∀ x ∈ C, IsOpen ((fun y => x * y) '' V) := fun x _ =>
    (Homeomorph.mulLeft x).isOpenMap V hV_open
  obtain ⟨s, _, hs_fin, hs_cov⟩ := hC.elim_finite_subcover_image hopen_cov hcov
  have hsub_single : ∀ x : PGL2 p, (((fun y => x * y) '' V) ∩ (Γ : Set (PGL2 p))).Subsingleton := by
    intro x g₁ hg₁ g₂ hg₂
    rcases hg₁ with ⟨⟨v₁, hv₁, rfl⟩, hg₁Γ⟩
    rcases hg₂ with ⟨⟨v₂, hv₂, rfl⟩, hg₂Γ⟩
    have hprod_mem : (x * v₁)⁻¹ * (x * v₂) ∈ Γ := Γ.mul_mem (Γ.inv_mem hg₁Γ) hg₂Γ
    have hprod_U : (x * v₁)⁻¹ * (x * v₂) ∈ U := by
      have heq : (x * v₁)⁻¹ * (x * v₂) = v₁⁻¹ * v₂ := by group
      rw [heq]
      exact hV_mul v₁ hv₁ v₂ hv₂
    have hpre : (⟨(x * v₁)⁻¹ * (x * v₂), hprod_mem⟩ : Γ) ∈ ((↑) : Γ → PGL2 p) ⁻¹' U := hprod_U
    rw [hU_eq, Set.mem_singleton_iff] at hpre
    have h1eq : (x * v₁)⁻¹ * (x * v₂) = 1 := congrArg Subtype.val hpre
    exact inv_mul_eq_one.mp h1eq
  have hfin_union : (⋃ x ∈ s, (((fun y => x * y) '' V) ∩ (Γ : Set (PGL2 p)))).Finite :=
    hs_fin.biUnion fun x _ => (hsub_single x).finite
  refine hfin_union.subset ?_
  intro g ⟨hgC, hgΓ⟩
  obtain ⟨x, hxs, hgx⟩ := Set.mem_iUnion₂.mp (hs_cov hgC)
  exact Set.mem_biUnion hxs ⟨hgx, hgΓ⟩

/-- A discrete torsion-free subgroup `Γ ≤ PGL2 p` acts freely on `Vertex p`. -/
lemma gamma_smul_vertex_eq_iff {Γ : Subgroup (PGL2 p)}
    (hdisc : IsDiscreteSubgroup Γ) (htf : IsTorsionFreeSubgroup Γ)
    (γ : Γ) (v : Vertex p) :
    γ • v = v ↔ γ = 1 := by
  refine ⟨fun hfix => ?_, fun h => by rw [h, one_smul]⟩
  let g : PGL2 p := Quotient.out v
  have hg : (g : Vertex p) = v := Quotient.out_eq v
  have hpow_fix : ∀ k : ℕ, (γ ^ k) • v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, hfix]
  let C : Set (PGL2 p) := (fun x => g * x * g⁻¹) '' (K p : Set (PGL2 p))
  have hC_compact : IsCompact C :=
    (isCompact_K p).image ((continuous_const.mul continuous_id).mul continuous_const)
  have hfin : (C ∩ (Γ : Set (PGL2 p))).Finite := finite_inter_compact_discrete hdisc hC_compact
  have hpow_mem : ∀ k : ℕ, ((γ ^ k : Γ) : PGL2 p) ∈ C ∩ (Γ : Set (PGL2 p)) := by
    intro k
    refine ⟨?_, (γ ^ k).2⟩
    have h1 := hpow_fix k
    rw [← hg] at h1
    change QuotientGroup.mk (((γ ^ k : Γ) : PGL2 p) * g) = QuotientGroup.mk g at h1
    rw [QuotientGroup.eq] at h1
    have h2 : g⁻¹ * (((γ ^ k : Γ) : PGL2 p) * g) ∈ K p := by
      have := (K p).inv_mem h1
      simpa [mul_assoc] using this
    refine ⟨g⁻¹ * (((γ ^ k : Γ) : PGL2 p) * g), h2, ?_⟩
    group
  have hrange_fin : (Set.range (fun k : ℕ => ((γ ^ k : Γ) : PGL2 p))).Finite :=
    hfin.subset (Set.range_subset_iff.mpr hpow_mem)
  have hnot_inj : ¬ Function.Injective (fun k : ℕ => ((γ ^ k : Γ) : PGL2 p)) := by
    intro hinj
    have hinf : (Set.range (fun k : ℕ => ((γ ^ k : Γ) : PGL2 p))).Infinite :=
      Set.infinite_range_of_injective hinj
    exact hinf hrange_fin
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnot_inj
  have hab_sub : γ ^ a = γ ^ b := Subtype.ext hab_eq
  by_contra hne
  rcases lt_or_gt_of_ne hab_ne with hlt | hgt
  · have hpow1 : γ ^ (b - a) = 1 := by
      have hmul : γ ^ a * γ ^ (b - a) = γ ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt), mul_one, hab_sub]
      exact mul_left_cancel hmul
    exact htf γ hne (b - a) (Nat.sub_pos_of_lt hlt) hpow1
  · have hpow1 : γ ^ (a - b) = 1 := by
      have hmul : γ ^ b * γ ^ (a - b) = γ ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt), mul_one, ← hab_sub]
      exact mul_left_cancel hmul
    exact htf γ hne (a - b) (Nat.sub_pos_of_lt hgt) hpow1

/-- A discrete torsion-free subgroup `Γ ≤ PGL2 p` acts without edge inversions on `BTGraph p`. -/
lemma gamma_no_edge_inversion {Γ : Subgroup (PGL2 p)}
    (hdisc : IsDiscreteSubgroup Γ) (htf : IsTorsionFreeSubgroup Γ)
    (γ : Γ) {u v : Vertex p} (hadj : (BTGraph p).Adj u v) :
    ¬ (γ • u = v ∧ γ • v = u) := by
  rintro ⟨h1, h2⟩
  have hsq : (γ ^ 2) • u = u := by
    rw [pow_two, mul_smul, h1, h2]
  have hγ2 : γ ^ 2 = 1 := (gamma_smul_vertex_eq_iff hdisc htf (γ ^ 2) u).mp hsq
  have hγ1 : γ = 1 := by
    by_contra hne
    exact htf γ hne 2 (by norm_num) hγ2
  rw [hγ1, one_smul] at h1
  exact (BTGraph p).ne_of_adj hadj h1

/-- If `Γ ≤ PGL2 p` is cocompact, then the double coset space `Γ \ PGL2 p / K` is finite. -/
lemma finite_doubleCoset {Γ : Subgroup (PGL2 p)} (hcoc : IsCocompactSubgroup Γ) :
    Finite (DoubleCoset p Γ) := by
  have : CompactSpace (PGL2 p ⧸ Γ) := hcoc
  let : TopologicalSpace (DoubleCoset p Γ) := ⊥
  have : DiscreteTopology (DoubleCoset p Γ) := ⟨rfl⟩
  let φ₀ : PGL2 p → DoubleCoset p Γ :=
    fun g => Quotient.mk (MulAction.orbitRel Γ (Vertex p)) ((g⁻¹ : PGL2 p) : Vertex p)
  have hφ₀_resp : ∀ g₁ g₂ : PGL2 p, (QuotientGroup.leftRel Γ) g₁ g₂ → φ₀ g₁ = φ₀ g₂ := by
    intro g₁ g₂ hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    apply Quotient.sound
    refine ⟨⟨g₁⁻¹ * g₂, hrel⟩, ?_⟩
    change QuotientGroup.mk ((g₁⁻¹ * g₂ : PGL2 p) * g₂⁻¹) = QuotientGroup.mk g₁⁻¹
    congr 1
    group
  let φ : (PGL2 p ⧸ Γ) → DoubleCoset p Γ := Quotient.lift φ₀ hφ₀_resp
  have hφ₀_cont : Continuous φ₀ := by
    rw [continuous_def]
    intro s _
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨(fun k => k * g) '' (K p : Set (PGL2 p)), ?_,
      (Homeomorph.mulRight g).isOpenMap _ (isOpen_K p), ⟨1, (K p).one_mem, one_mul g⟩⟩
    rintro y ⟨k, hk, rfl⟩
    have hy : φ₀ (k * g) = φ₀ g := by
      change Quotient.mk (MulAction.orbitRel Γ (Vertex p)) (((k * g)⁻¹ : PGL2 p) : Vertex p) =
        Quotient.mk (MulAction.orbitRel Γ (Vertex p)) ((g⁻¹ : PGL2 p) : Vertex p)
      congr 1
      change QuotientGroup.mk (k * g)⁻¹ = QuotientGroup.mk g⁻¹
      rw [QuotientGroup.eq]
      have : (k * g)⁻¹⁻¹ * g⁻¹ = k := by group
      rw [this]
      exact hk
    change φ₀ (k * g) ∈ s
    rw [hy]
    exact hg
  have hφ_cont : Continuous φ :=
    (QuotientGroup.isQuotientMap_mk Γ).continuous_iff.mpr hφ₀_cont
  have hφ_surj : Function.Surjective φ := by
    intro x
    obtain ⟨v, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
    refine ⟨QuotientGroup.mk g⁻¹, ?_⟩
    change φ₀ g⁻¹ = _
    simp [φ₀]
  have hcomp : IsCompact (Set.univ : Set (DoubleCoset p Γ)) := by
    rw [← hφ_surj.range_eq]
    exact isCompact_range hφ_cont
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover
    (fun x : DoubleCoset p Γ => ({x} : Set (DoubleCoset p Γ)))
    (fun _ => isOpen_discrete _)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, rfl⟩)
  have hfin : (Set.univ : Set (DoubleCoset p Γ)).Finite := by
    refine t.finite_toSet.subset ?_
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    rwa [Set.mem_singleton_iff.mp hxy]
  exact Set.finite_univ_iff.mp hfin

/-- A finite nonempty connected subset of vertices in `BTGraph p`. -/
def IsConnSubtree (S : Finset (Vertex p)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, ∃ w : (BTGraph p).Walk u v, ∀ x ∈ w.support, x ∈ S

open Classical in
/-- The finite set of internal oriented edges of a vertex finset `S` in `BTGraph p`. -/
noncomputable def intEdges (S : Finset (Vertex p)) : Finset (Vertex p × Vertex p) :=
  (S ×ˢ S).filter (fun xy => (BTGraph p).Adj xy.1 xy.2)

lemma mem_support_append_or {V : Type*} {G : SimpleGraph V} {a b c : V}
    (w₁ : G.Walk a b) (w₂ : G.Walk b c) {z : V} (hz : z ∈ (w₁.append w₂).support) :
    z ∈ w₁.support ∨ z ∈ w₂.support := by
  induction w₁ with
  | nil => exact Or.inr hz
  | @cons x y b hxy w₁' ih =>
    simp only [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
    rcases hz with rfl | hz
    · exact Or.inl (Or.inl rfl)
    · rcases ih w₂ hz with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

open Classical in
/-- Adding a leaf `b ∉ T` adjacent to `u ∈ T` to a connected subtree `T` has a unique neighbor in `T`,
remains a connected subtree, and adds exactly 2 internal oriented edges. -/
lemma connSubtree_insert {T : Finset (Vertex p)} (hT : IsConnSubtree T)
    {b u : Vertex p} (hb : b ∉ T) (hu : u ∈ T) (hub : (BTGraph p).Adj u b) :
    (∀ w ∈ T, (BTGraph p).Adj w b → w = u) ∧
    IsConnSubtree (insert b T) ∧
    (intEdges (insert b T)).card = (intEdges T).card + 2 := by
  have huniq : ∀ w ∈ T, (BTGraph p).Adj w b → w = u := by
    intro w hw hwb
    by_contra hne
    obtain ⟨walk, hwalk⟩ := hT.2 w hw u hu
    let P := walk.toPath
    have hP_sub : ∀ x ∈ P.1.support, x ∈ T := fun x hx =>
      hwalk x (walk.support_toPath_subset_support hx)
    let Q : (BTGraph p).Walk w u :=
      SimpleGraph.Walk.cons hwb (SimpleGraph.Walk.cons hub.symm SimpleGraph.Walk.nil)
    have hQ_path : Q.IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff, SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩
      · simp [(BTGraph p).ne_of_adj hub.symm]
      · simp [hne, (BTGraph p).ne_of_adj hwb]
    have heq : P.1 = Q := ((btGraph_isTree p).existsUnique_path w u).unique P.2 hQ_path
    have hbQ : b ∈ Q.support := by simp [Q]
    rw [← heq] at hbQ
    exact hb (hP_sub b hbQ)
  have hconn : IsConnSubtree (insert b T) := by
    refine ⟨⟨b, Finset.mem_insert_self b T⟩, ?_⟩
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hxT <;> rcases Finset.mem_insert.mp hy with rfl | hyT
    · exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp at hz; subst hz; exact Finset.mem_insert_self _ _⟩
    · obtain ⟨w, hw⟩ := hT.2 u hu y hyT
      refine ⟨SimpleGraph.Walk.cons hub.symm w, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hw z hz)
    · obtain ⟨w, hw⟩ := hT.2 x hxT u hu
      refine ⟨w.append (SimpleGraph.Walk.cons hub SimpleGraph.Walk.nil), fun z hz => ?_⟩
      rcases mem_support_append_or w (SimpleGraph.Walk.cons hub SimpleGraph.Walk.nil) hz with hz' | hz'
      · exact Finset.mem_insert_of_mem (hw z hz')
      · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz'
        rcases hz' with rfl | rfl
        · exact Finset.mem_insert_of_mem hu
        · exact Finset.mem_insert_self _ _
    · obtain ⟨w, hw⟩ := hT.2 x hxT y hyT
      exact ⟨w, fun z hz => Finset.mem_insert_of_mem (hw z hz)⟩
  have hcard : (intEdges (insert b T)).card = (intEdges T).card + 2 := by
    have hset : intEdges (insert b T) = insert (u, b) (insert (b, u) (intEdges T)) := by
      ext ⟨x, y⟩
      simp only [intEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx | hxT, hy | hyT⟩, hxy⟩
        · rw [hx, hy] at hxy; exact absurd hxy ((BTGraph p).loopless.irrefl b)
        · rw [hx] at hxy ⊢; right; left; exact ⟨rfl, huniq y hyT hxy.symm⟩
        · rw [hy] at hxy ⊢; left; exact ⟨huniq x hxT hxy, rfl⟩
        · right; right; exact ⟨⟨hxT, hyT⟩, hxy⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨hxT, hyT⟩, hxy⟩)
        · exact ⟨⟨Or.inr hu, Or.inl rfl⟩, hub⟩
        · exact ⟨⟨Or.inl rfl, Or.inr hu⟩, hub.symm⟩
        · exact ⟨⟨Or.inr hxT, Or.inr hyT⟩, hxy⟩
    have hne_pair : (u, b) ≠ (b, u) := fun h =>
      (BTGraph p).ne_of_adj hub (congrArg Prod.fst h)
    have hnot1 : (u, b) ∉ intEdges T := by
      simp [intEdges, hb]
    have hnot2 : (b, u) ∉ intEdges T := by
      simp [intEdges, hb]
    rw [hset, Finset.card_insert_of_notMem (by simp [hne_pair, hnot1]),
      Finset.card_insert_of_notMem hnot2]
  exact ⟨huniq, hconn, hcard⟩

open Classical in
/-- Existence of a fundamental connected subtree `S` representing `Γ \ Vertex p`. -/
lemma exists_fundamental_subtree {Γ : Subgroup (PGL2 p)}
    (hcoc : IsCocompactSubgroup Γ) :
    ∃ S : Finset (Vertex p),
      IsConnSubtree S ∧
      (∀ u ∈ S, ∀ v ∈ S, ∀ γ : Γ, γ • u = v → u = v) ∧
      (∀ v : Vertex p, ∃ u ∈ S, ∃ γ : Γ, γ • u = v) ∧
      (intEdges S).card = 2 * (S.card - 1) ∧
      S.card = Nat.card (DoubleCoset p Γ) := by
  have : Finite (DoubleCoset p Γ) := finite_doubleCoset hcoc
  have : Fintype (DoubleCoset p Γ) := Fintype.ofFinite _
  let h : ℕ := Nat.card (DoubleCoset p Γ)
  let P : ℕ → Prop := fun k =>
    ∃ T : Finset (Vertex p),
      T.card = k ∧
      IsConnSubtree T ∧
      (∀ u ∈ T, ∀ v ∈ T, ∀ γ : Γ, γ • u = v → u = v) ∧
      (intEdges T).card = 2 * (T.card - 1)
  have hP_le : ∀ k, P k → k ≤ h := by
    rintro k ⟨T, rfl, _, hinj, _⟩
    let f : T → DoubleCoset p Γ := fun u => Quotient.mk (MulAction.orbitRel Γ (Vertex p)) u.1
    have hf : Function.Injective f := by
      intro u₁ u₂ heq
      have hrel : (MulAction.orbitRel Γ (Vertex p)) u₁.1 u₂.1 := Quotient.exact heq
      rcases hrel with ⟨γ, hγ⟩
      exact Subtype.ext (hinj u₂.1 u₂.2 u₁.1 u₁.2 γ hγ).symm
    calc T.card = Fintype.card T := (Fintype.card_coe T).symm
      _ ≤ Fintype.card (DoubleCoset p Γ) := Fintype.card_le_of_injective f hf
      _ = h := (Nat.card_eq_fintype_card).symm
  have hP1 : P 1 := by
    let v₀ : Vertex p := (1 : PGL2 p)
    refine ⟨{v₀}, by simp, ⟨⟨v₀, by simp⟩, ?_⟩, ?_, ?_⟩
    · intro u hu v hv
      simp only [Finset.mem_singleton] at hu hv
      subst hu; subst hv
      exact ⟨SimpleGraph.Walk.nil, fun x hx => by simp at hx; subst hx; simp⟩
    · intro u hu v hv _ _
      simp only [Finset.mem_singleton] at hu hv
      rw [hu, hv]
    · have hempty : intEdges ({v₀} : Finset (Vertex p)) = ∅ := by
        ext ⟨x, y⟩
        simp only [intEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro ⟨rfl, rfl⟩
        exact (BTGraph p).loopless.irrefl v₀
      simp [hempty]
  have hh_pos : 1 ≤ h := hP_le 1 hP1
  let k_max : ℕ := Nat.findGreatest P h
  have hk_max_P : P k_max := Nat.findGreatest_spec hh_pos hP1
  obtain ⟨S, hScard, hSconn, hSinj, hSint⟩ := hk_max_P
  have hSsurj : ∀ v : Vertex p, ∃ u ∈ S, ∃ γ : Γ, γ • u = v := by
    by_contra hnot
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot
    obtain ⟨u₀, hu₀⟩ := hSconn.1
    obtain ⟨W⟩ := (btGraph_connected p) u₀ w
    have hedge : ∃ a b : Vertex p, (BTGraph p).Adj a b ∧
        (∃ u ∈ S, ∃ γ : Γ, γ • u = a) ∧ (∀ u ∈ S, ∀ γ : Γ, γ • u ≠ b) := by
      have ha₀ : ∃ u ∈ S, ∃ γ : Γ, γ • u = u₀ := ⟨u₀, hu₀, 1, one_smul _ _⟩
      clear hu₀
      induction W with
      | nil =>
        rcases ha₀ with ⟨u, hu, γ, hγ⟩
        exact absurd hγ (hw u hu γ)
      | @cons a b c hab W' ih =>
        by_cases hb : ∃ u ∈ S, ∃ γ : Γ, γ • u = b
        · exact ih hw hb
        · push Not at hb
          exact ⟨a, b, hab, ha₀, hb⟩
    obtain ⟨a, b, hab, ⟨u, hu, γ, hγ⟩, hb_out⟩ := hedge
    let b' : Vertex p := γ⁻¹ • b
    have hub' : (BTGraph p).Adj u b' := by
      have h1 : (BTGraph p).Adj (γ⁻¹ • a) (γ⁻¹ • b) := (btGraphMap (γ⁻¹ : PGL2 p)).map_rel hab
      have h2 : γ⁻¹ • a = u := by rw [← hγ, inv_smul_smul]
      rwa [h2] at h1
    have hb'_out : ∀ x ∈ S, ∀ δ : Γ, δ • x ≠ b' := by
      intro x hx δ hδ
      apply hb_out x hx (γ * δ)
      rw [mul_smul, hδ, smul_inv_smul]
    have hb'_not_mem : b' ∉ S := fun hmem => hb'_out b' hmem 1 (one_smul _ _)
    have hstep := connSubtree_insert hSconn hb'_not_mem hu hub'
    have hS'card : (insert b' S).card = k_max + 1 := by
      rw [Finset.card_insert_of_notMem hb'_not_mem, hScard]
    have hS'inj : ∀ x ∈ insert b' S, ∀ y ∈ insert b' S, ∀ δ : Γ, δ • x = y → x = y := by
      intro x hx y hy δ hδ
      rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
      · rfl
      · exfalso
        exact hb'_out y hyS δ⁻¹ (by rw [← hδ, inv_smul_smul])
      · exact absurd hδ (hb'_out x hxS δ)
      · exact hSinj x hxS y hyS δ hδ
    have hS'int : (intEdges (insert b' S)).card = 2 * ((insert b' S).card - 1) := by
      rw [hstep.2.2, hSint, Finset.card_insert_of_notMem hb'_not_mem]
      have hSpos : 1 ≤ S.card := Finset.Nonempty.card_pos hSconn.1
      omega
    have hPnext : P (k_max + 1) := ⟨insert b' S, hS'card, hstep.2.1, hS'inj, hS'int⟩
    have hnext_le : k_max + 1 ≤ h := hP_le (k_max + 1) hPnext
    have hle_max : k_max + 1 ≤ k_max := Nat.le_findGreatest hnext_le hPnext
    omega
  have hScard_eq : S.card = h := by
    let f : S → DoubleCoset p Γ := fun u => Quotient.mk (MulAction.orbitRel Γ (Vertex p)) u.1
    have hf_bij : Function.Bijective f := by
      constructor
      · intro u₁ u₂ heq
        rcases Quotient.exact heq with ⟨γ, hγ⟩
        exact Subtype.ext (hSinj u₂.1 u₂.2 u₁.1 u₁.2 γ hγ).symm
      · intro q
        obtain ⟨v, rfl⟩ := Quotient.exists_rep q
        obtain ⟨u, hu, γ, hγ⟩ := hSsurj v
        refine ⟨⟨u, hu⟩, Quotient.sound ⟨γ⁻¹, ?_⟩⟩
        change γ⁻¹ • v = u
        rw [← hγ, inv_smul_smul]
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ = Fintype.card (DoubleCoset p Γ) := Fintype.card_of_bijective hf_bij
      _ = h := Nat.card_eq_fintype_card.symm
  exact ⟨S, hSconn, hSinj, hSsurj, hSint, hScard_eq⟩

/-- Non-backtracking predicate for walks in a simple graph. -/
def NonBacktracking {V : Type*} {G : SimpleGraph V} : ∀ {a b : V}, G.Walk a b → Prop
  | _, _, .nil => True
  | _, _, .cons _ .nil => True
  | _, _, .cons (u := a) _ (.cons (v := c) h₂ w) => a ≠ c ∧ NonBacktracking (.cons h₂ w)

lemma nonBacktracking_tail {V : Type*} {G : SimpleGraph V} {a b c : V}
    {h : G.Adj a b} {w : G.Walk b c} (hw : NonBacktracking (.cons h w)) :
    NonBacktracking w := by
  cases w with
  | nil => trivial
  | cons h₂ w₂ => exact hw.2

lemma isPath_nonBacktracking {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) (hw : w.IsPath) : NonBacktracking w := by
  induction w with
  | nil => trivial
  | @cons a b c hab w' ih =>
    cases w' with
    | nil => trivial
    | @cons b d c hbd w'' =>
      rw [SimpleGraph.Walk.cons_isPath_iff] at hw
      refine ⟨?_, ih hw.1⟩
      intro had
      subst had
      exact hw.2 (by simp)

lemma nonBacktracking_map {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (f : G →g G') (hf : Function.Injective f) {a b : V} (w : G.Walk a b)
    (hw : NonBacktracking w) : NonBacktracking (w.map f) := by
  induction w with
  | nil => trivial
  | @cons a b c hab w' ih =>
    cases w' with
    | nil => trivial
    | @cons b d c hbd w'' =>
      exact ⟨fun h => hw.1 (hf h), ih hw.2⟩

lemma nonBacktracking_copy {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (w : G.Walk a b) (ha : a = a') (hb : b = b') (hw : NonBacktracking w) :
    NonBacktracking (w.copy ha hb) := by
  subst ha; subst hb; exact hw

lemma copy_cons_end {V : Type*} {G : SimpleGraph V} {a b c c' : V}
    (h : G.Adj a b) (w : G.Walk b c) (hc : c = c') :
    (SimpleGraph.Walk.cons h w).copy rfl hc = SimpleGraph.Walk.cons h (w.copy rfl hc) := by
  subst hc; rfl

lemma support_copy {V : Type*} {G : SimpleGraph V} {a b a' b' : V}
    (w : G.Walk a b) (ha : a = a') (hb : b = b') :
    (w.copy ha hb).support = w.support := by
  subst ha; subst hb; rfl

/-- In an acyclic graph, every non-backtracking walk is a simple path. -/
lemma nonBacktracking_isPath {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b : V} (w : G.Walk a b) (hw : NonBacktracking w) : w.IsPath := by
  classical
  induction w with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons a b c hab w' ih =>
    have hpath' : w'.IsPath := ih (nonBacktracking_tail hw)
    rw [SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨hpath', fun ha => ?_⟩
    cases w' with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at ha
      exact G.ne_of_adj hab ha
    | @cons b d c hbd w'' =>
      have had : a ≠ d := hw.1
      have hba : b ≠ a := G.ne_of_adj hab.symm
      have ha'' : a ∈ w''.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
        exact ha.resolve_left (Ne.symm hba)
      let p'' : G.Walk d a := w''.takeUntil a ha''
      let p : G.Walk b a := SimpleGraph.Walk.cons hbd p''
      have hp_eq : (SimpleGraph.Walk.cons hbd w'').takeUntil a ha = p := by
        simp [SimpleGraph.Walk.takeUntil, hba, p, p'']
      have hp : p.IsPath := by
        rw [← hp_eq]
        exact hpath'.takeUntil ha
      have hnotmem : s(a, b) ∉ p.edges := by
        simp only [p, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, ?_⟩
        · intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact G.ne_of_adj hab rfl
          · exact had rfl
        · intro hmem
          have hb_in : b ∈ p''.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges p'' hmem
          rw [SimpleGraph.Walk.cons_isPath_iff] at hp
          exact hp.2 hb_in
      have hcyc : (SimpleGraph.Walk.cons hab p).IsCycle :=
        (SimpleGraph.Walk.cons_isCycle_iff p hab).mpr ⟨hp, hnotmem⟩
      exact hG (SimpleGraph.Walk.cons hab p) hcyc

/-- Prepending a non-backtracking walk `w₁` to `cons h₂ w₂` preserves `NonBacktracking` if
every vertex of `w₁` differs from the target of `h₂`. -/
lemma nonBacktracking_append_cons {V : Type*} {G : SimpleGraph V}
    {a b c d : V} (w₁ : G.Walk a b) (hw₁ : NonBacktracking w₁)
    (hbc : G.Adj b c) (w₂ : G.Walk c d) (hw₂ : NonBacktracking (.cons hbc w₂))
    (hdisj : ∀ x ∈ w₁.support, x ≠ c) :
    NonBacktracking (w₁.append (.cons hbc w₂)) := by
  induction w₁ with
  | nil => exact hw₂
  | @cons x y b hxy w₁' ih =>
    cases w₁' with
    | nil =>
      refine ⟨hdisj x (by simp), hw₂⟩
    | @cons y z b hyz w₁'' =>
      refine ⟨hw₁.1, ih hw₁.2 hbc hw₂ (fun u hu => hdisj u (List.mem_cons_of_mem x hu))⟩

/-- Combining `cons hab`, a connecting walk `P`, and `cons hcd W₂'` preserves `NonBacktracking`. -/
lemma nonBacktracking_cons_append_cons {V : Type*} {G : SimpleGraph V}
    {a b c d e : V} (hab : G.Adj a b) (P : G.Walk b c) (hP : NonBacktracking P)
    (hcd : G.Adj c d) (W₂' : G.Walk d e) (hW₂ : NonBacktracking (.cons hcd W₂'))
    (hdisj_end : ∀ z ∈ P.support, z ≠ d)
    (hdisj_start : ∀ z ∈ P.support, z ≠ a)
    (hnil_ne : b = c → a ≠ d) :
    NonBacktracking (.cons hab (P.append (.cons hcd W₂'))) := by
  cases P with
  | nil =>
    exact ⟨hnil_ne rfl, hW₂⟩
  | @cons _ z _ hbz P_rest =>
    refine ⟨(hdisj_start z (by simp)).symm, ?_⟩
    exact nonBacktracking_append_cons (.cons hbz P_rest) hP hcd W₂' hW₂ hdisj_end

/-- Ihara's theorem and covolume / product formulas for discrete, torsion-free, cocompact
subgroups `Γ ≤ PGL(2, ℚ_p)`. -/
lemma ihara_and_covolume [MeasurableSpace (PGL2 p)] [BorelSpace (PGL2 p)]
    (μ : Measure (PGL2 p)) [μ.IsHaarMeasure]
    (Γ : Subgroup (PGL2 p))
    (hdisc : IsDiscreteSubgroup Γ) (htf : IsTorsionFreeSubgroup Γ) (hcoc : IsCocompactSubgroup Γ) :
    ∃ (n : ℕ), 2 ≤ n ∧
      Nonempty (Γ ≃* FreeGroup (Fin n)) ∧
      Finite (DoubleCoset p Γ) ∧
      2 * (n - 1) = (p - 1) * Nat.card (DoubleCoset p Γ) ∧
      (∃ F : Set (PGL2 p), MeasureTheory.IsFundamentalDomain Γ F μ) ∧
      ∀ (F : Set (PGL2 p)), MeasureTheory.IsFundamentalDomain Γ F μ →
        (μ F).toReal = (Nat.card (DoubleCoset p Γ) : ℝ) * (μ (K p : Set (PGL2 p))).toReal ∧
        (((p : ℝ) - 1) / (2 * (μ (K p : Set (PGL2 p))).toReal)) * (μ F).toReal = (n : ℝ) - 1 ∧
        ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
          (π : PGL2 p →* (H ≃ₗᵢ[ℂ] H)) (m : ℕ) (d : ℝ),
          HasFormalDim μ π d →
          d = (m : ℝ) * (((p : ℝ) - 1) / (2 * (μ (K p : Set (PGL2 p))).toReal)) →
          d * (μ F).toReal = (m : ℝ) * ((n : ℝ) - 1) := by
  classical
  have hfinDC : Finite (DoubleCoset p Γ) := finite_doubleCoset hcoc
  obtain ⟨S, hSconn, hSinj, hSsurj, hSint, hScard⟩ := exists_fundamental_subtree hcoc
  set h : ℕ := Nat.card (DoubleCoset p Γ)
  have hh_pos : 1 ≤ h := by rw [← hScard]; exact Finset.Nonempty.card_pos hSconn.1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- Step 1: Count external oriented edges leaving `S`
  let OutEdge := {e : OrientedEdge p // e.1.1 ∈ S}
  let IntEdge := {e : OrientedEdge p // e.1.1 ∈ S ∧ e.1.2 ∈ S}
  let ExtEdge := {e : OrientedEdge p // e.1.1 ∈ S ∧ e.1.2 ∉ S}
  let eOutSigma : OutEdge ≃ Σ u : S, {w : Vertex p // (BTGraph p).Adj u.1 w} :=
    { toFun := fun e => ⟨⟨e.1.1.1, e.2⟩, ⟨e.1.1.2, e.1.2⟩⟩
      invFun := fun uw => ⟨⟨(uw.1.1, uw.2.1), uw.2.2⟩, uw.1.2⟩
      left_inv := fun e => by ext <;> rfl
      right_inv := fun uw => by rfl }
  have : ∀ u : S, Fintype {w : Vertex p // (BTGraph p).Adj u.1 w} :=
    fun u => Fintype.ofEquiv (Option (ZMod p)) (btGraph_neighbor_equiv u.1)
  have : Fintype OutEdge := Fintype.ofEquiv _ eOutSigma.symm
  have hOutCard : Fintype.card OutEdge = h * (p + 1) := by
    rw [Fintype.card_congr eOutSigma, Fintype.card_sigma]
    have hdeg : ∀ u : S, Fintype.card {w : Vertex p // (BTGraph p).Adj u.1 w} = p + 1 := fun u => by
      rw [← Nat.card_eq_fintype_card]
      exact btGraph_degree u.1
    simp [hdeg, hScard]
  let eIntEquiv : IntEdge ≃ intEdges S :=
    { toFun := fun e => ⟨e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨e.2.1, e.2.2⟩, e.1.2⟩⟩
      invFun := fun xy => ⟨⟨xy.1, (Finset.mem_filter.mp xy.2).2⟩,
        (Finset.mem_product.mp (Finset.mem_filter.mp xy.2).1).1,
        (Finset.mem_product.mp (Finset.mem_filter.mp xy.2).1).2⟩
      left_inv := fun e => by ext <;> rfl
      right_inv := fun xy => by ext <;> rfl }
  have : Fintype IntEdge := Fintype.ofEquiv _ eIntEquiv.symm
  have hIntCard : Fintype.card IntEdge = 2 * (h - 1) := by
    rw [Fintype.card_congr eIntEquiv, Fintype.card_coe, hSint, hScard]
  let eSplit : OutEdge ≃ IntEdge ⊕ ExtEdge :=
    { toFun := fun e => if h2 : e.1.1.2 ∈ S then Sum.inl ⟨e.1, e.2, h2⟩ else Sum.inr ⟨e.1, e.2, h2⟩
      invFun := Sum.elim (fun e => ⟨e.1, e.2.1⟩) (fun e => ⟨e.1, e.2.1⟩)
      left_inv := fun e => by by_cases h2 : e.1.1.2 ∈ S <;> simp [h2]
      right_inv := fun x => by
        rcases x with e | e
        · simp [e.2.2]
        · simp [e.2.2] }
  have : Fintype ExtEdge := by
    let f : ExtEdge → OutEdge := fun e => ⟨e.1, e.2.1⟩
    have hf : Function.Injective f := fun e₁ e₂ he =>
      Subtype.ext (congrArg (fun x : OutEdge => x.1) he)
    exact Fintype.ofInjective f hf
  have hExtCard : Fintype.card ExtEdge = (p - 1) * h + 2 := by
    have hsum : Fintype.card OutEdge = Fintype.card IntEdge + Fintype.card ExtEdge := by
      rw [Fintype.card_congr eSplit, Fintype.card_sum]
    rw [hOutCard, hIntCard] at hsum
    have hmul : h * (p + 1) = (p - 1) * h + 2 * h := by
      have : p + 1 = (p - 1) + 2 := by omega
      rw [this, mul_add, mul_comm h (p - 1), mul_comm h 2]
    omega
  -- Step 2: Boundary pairing involution on `ExtEdge` and associated generators in `Γ`
  have huniq_rep : ∀ v : Vertex p, ∃! p_uγ : S × Γ, p_uγ.2 • p_uγ.1.1 = v := by
    intro v
    obtain ⟨u, hu, γ, hγ⟩ := hSsurj v
    refine ⟨(⟨u, hu⟩, γ), hγ, ?_⟩
    rintro ⟨⟨u', hu'⟩, γ'⟩ hγ'
    change γ' • u' = v at hγ'
    have hu_eq : u' = u := by
      apply hSinj u' hu' u hu (γ⁻¹ * γ')
      rw [mul_smul, hγ', ← hγ, inv_smul_smul]
    rw [hu_eq] at hγ'
    have hγ_eq : γ' = γ := by
      have hfix : (γ⁻¹ * γ') • u = u := by rw [mul_smul, hγ', ← hγ, inv_smul_smul]
      have h1 : γ⁻¹ * γ' = 1 := (gamma_smul_vertex_eq_iff hdisc htf _ u).mp hfix
      exact (inv_mul_eq_one.mp h1).symm
    exact Prod.ext (Subtype.ext hu_eq) hγ_eq
  let targetS : ExtEdge → S := fun e => (Classical.choose (huniq_rep e.1.1.2)).1
  let genOf : ExtEdge → Γ := fun e => (Classical.choose (huniq_rep e.1.1.2)).2
  have hgen_spec : ∀ e : ExtEdge, genOf e • (targetS e).1 = e.1.1.2 :=
    fun e => (Classical.choose_spec (huniq_rep e.1.1.2)).1
  have hgen_uniq : ∀ (e : ExtEdge) (u : S) (γ : Γ), γ • u.1 = e.1.1.2 → u = targetS e ∧ γ = genOf e := by
    intro e u γ hγ
    have heq := (Classical.choose_spec (huniq_rep e.1.1.2)).2 (u, γ) hγ
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  have hgen_ne_one : ∀ e : ExtEdge, genOf e ≠ 1 := by
    intro e h1
    have hmem : e.1.1.2 ∈ S := by
      rw [← hgen_spec e, h1, one_smul]
      exact (targetS e).2
    exact e.2.2 hmem
  let invEdge : ExtEdge → ExtEdge := fun e =>
    ⟨⟨((targetS e).1, (genOf e)⁻¹ • e.1.1.1), by
      have h1 : (BTGraph p).Adj ((genOf e)⁻¹ • e.1.1.1) ((genOf e)⁻¹ • e.1.1.2) :=
        (btGraphMap ((genOf e)⁻¹ : PGL2 p)).map_rel e.1.2
      have h2 : (genOf e)⁻¹ • e.1.1.2 = (targetS e).1 := by
        rw [← hgen_spec e, inv_smul_smul]
      rw [h2] at h1
      exact h1.symm⟩,
     (targetS e).2,
     fun hmem => by
       have heq : (genOf e)⁻¹ • e.1.1.1 = e.1.1.1 :=
         hSinj _ hmem _ e.2.1 (genOf e) (smul_inv_smul _ _)
       have h1 : (genOf e)⁻¹ = 1 := (gamma_smul_vertex_eq_iff hdisc htf _ _).mp heq
       exact hgen_ne_one e (inv_eq_one.mp h1)⟩
  have hinv_props : ∀ e : ExtEdge,
      (targetS (invEdge e)).1 = e.1.1.1 ∧ genOf (invEdge e) = (genOf e)⁻¹ := by
    intro e
    have h := hgen_uniq (invEdge e) ⟨e.1.1.1, e.2.1⟩ (genOf e)⁻¹ rfl
    exact ⟨(congrArg Subtype.val h.1).symm, h.2.symm⟩
  have hinv_invol : ∀ e : ExtEdge, invEdge (invEdge e) = e := by
    intro e
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact (hinv_props e).1
    · change (genOf (invEdge e))⁻¹ • (targetS e).1 = e.1.1.2
      rw [(hinv_props e).2, inv_inv, hgen_spec e]
  have hinv_ne : ∀ e : ExtEdge, invEdge e ≠ e := by
    intro e heq
    have h1 : (targetS e).1 = e.1.1.1 := congrArg (fun x : ExtEdge => x.1.1.1) heq
    have h2 : (genOf e)⁻¹ • e.1.1.1 = e.1.1.2 := congrArg (fun x : ExtEdge => x.1.1.2) heq
    have ha : genOf e • e.1.1.1 = e.1.1.2 := by rw [← h1, hgen_spec e]
    have hb : genOf e • e.1.1.2 = e.1.1.1 := by rw [← h2, smul_inv_smul]
    exact gamma_no_edge_inversion hdisc htf (genOf e) e.1.2 ⟨ha, hb⟩
  -- Step 3: Pair up `ExtEdge` into `n` orbits of size 2
  let pairRel : Setoid ExtEdge :=
    { r := fun e₁ e₂ => e₁ = e₂ ∨ e₁ = invEdge e₂
      iseqv :=
        { refl := fun e => Or.inl rfl
          symm := fun {e₁ e₂} h => h.elim (fun h => Or.inl h.symm)
            (fun h => Or.inr (by rw [h, hinv_invol]))
          trans := fun {e₁ e₂ e₃} h₁ h₂ => by
            rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (hinv_invol _) } }
  let Q := Quotient pairRel
  have : Fintype Q := Quotient.fintype pairRel
  set n : ℕ := Fintype.card Q
  let eQ : Fin n ≃ Q := (Fintype.equivFin Q).symm
  let rep : Fin n → ExtEdge := fun i => Quotient.out (eQ i)
  let edgeOfFun : Fin n × Bool → ExtEdge := fun ib => bif ib.2 then rep ib.1 else invEdge (rep ib.1)
  have hedgeOf_bij : Function.Bijective edgeOfFun := by
    constructor
    · intro ⟨i, b₁⟩ ⟨j, b₂⟩ heq
      have hq : eQ i = eQ j := by
        have h1 : Quotient.mk pairRel (edgeOfFun (i, b₁)) = eQ i := by
          cases b₁
          · exact (Quotient.sound (Or.inr rfl)).trans (Quotient.out_eq (eQ i))
          · exact Quotient.out_eq (eQ i)
        have h2 : Quotient.mk pairRel (edgeOfFun (j, b₂)) = eQ j := by
          cases b₂
          · exact (Quotient.sound (Or.inr rfl)).trans (Quotient.out_eq (eQ j))
          · exact Quotient.out_eq (eQ j)
        rw [← h1, ← h2, heq]
      have hij : i = j := eQ.injective hq
      subst hij
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd heq (hinv_ne (rep i))
      · exact absurd heq.symm (hinv_ne (rep i))
      · rfl
    · intro e
      let i : Fin n := eQ.symm (Quotient.mk pairRel e)
      have hrel : pairRel.r e (rep i) := by
        apply Quotient.exact
        change Quotient.mk pairRel e = Quotient.mk pairRel (Quotient.out (eQ i))
        rw [Quotient.out_eq, eQ.apply_symm_apply]
      rcases hrel with h | h
      · exact ⟨(i, true), h.symm⟩
      · exact ⟨(i, false), h.symm⟩
  let edgeOf : Fin n × Bool ≃ ExtEdge := Equiv.ofBijective edgeOfFun hedgeOf_bij
  have h2n : 2 * n = (p - 1) * h + 2 := by
    have hcard : Fintype.card (Fin n × Bool) = Fintype.card ExtEdge := Fintype.card_congr edgeOf
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hExtCard] at hcard
    omega
  have hn2 : 2 ≤ n := by
    have hph : 1 ≤ (p - 1) * h := Nat.mul_pos (by omega) hh_pos
    omega
  have hformula : 2 * (n - 1) = (p - 1) * h := by omega
  -- Step 4: Free group isomorphism `Φ : FreeGroup (Fin n) ≃* Γ`
  let Φ : FreeGroup (Fin n) →* Γ := FreeGroup.lift (fun i => genOf (rep i))
  have hgen_edgeOf : ∀ x : Fin n × Bool,
      genOf (edgeOf x) = bif x.2 then genOf (rep x.1) else (genOf (rep x.1))⁻¹ := by
    rintro ⟨i, b⟩
    cases b
    · simp [edgeOf, edgeOfFun, (hinv_props (rep i)).2]
    · simp [edgeOf, edgeOfFun]
  have hedgeOf_flip : ∀ (i : Fin n) (b : Bool), edgeOf (i, !b) = invEdge (edgeOf (i, b)) := by
    intro i b
    cases b
    · simp [edgeOf, edgeOfFun, hinv_invol]
    · simp [edgeOf, edgeOfFun]
  -- Surjectivity of `Φ` by induction on walk length
  have hΦ_surj : Function.Surjective Φ := by
    have hwalk_mem : ∀ (L : ℕ) (γ : Γ) (u w : Vertex p) (_ : u ∈ S) (_ : w ∈ S)
        (W : (BTGraph p).Walk u (γ • w)), W.length = L → γ ∈ Set.range Φ := by
      intro L
      induction L with
      | zero =>
        intro γ u w hu hw W hlen
        cases W with
        | nil =>
          have huw : w = γ • w := hSinj w hw (γ • w) hu γ rfl
          have hγ1 : γ = 1 := (gamma_smul_vertex_eq_iff hdisc htf γ w).mp huw.symm
          exact ⟨1, by rw [map_one, hγ1]⟩
        | cons _ _ => simp at hlen
      | succ L ih =>
        intro γ u w hu hw W hlen
        cases W with
        | nil => simp at hlen
        | @cons u v _ huv W' =>
          have hlen' : W'.length = L := by simpa using hlen
          by_cases hv : v ∈ S
          · exact ih γ v w hv hw W' hlen'
          · let e : ExtEdge := ⟨⟨(u, v), huv⟩, hu, hv⟩
            let γ₁ : Γ := genOf e
            let u' : S := targetS e
            have hγ₁_mem : γ₁ ∈ Set.range Φ := by
              let x := edgeOf.symm e
              have hx : edgeOf x = e := edgeOf.apply_symm_apply e
              have hgx : γ₁ = bif x.2 then genOf (rep x.1) else (genOf (rep x.1))⁻¹ := by
                change genOf e = _
                rw [← hx, hgen_edgeOf x]
              cases hx2 : x.2
              · refine ⟨(FreeGroup.of x.1)⁻¹, ?_⟩
                rw [map_inv, FreeGroup.lift_apply_of, hgx, hx2]; rfl
              · refine ⟨FreeGroup.of x.1, ?_⟩
                rw [FreeGroup.lift_apply_of, hgx, hx2]; rfl
            let W'' : (BTGraph p).Walk u'.1 ((γ₁⁻¹ * γ) • w) :=
              (W'.map (btGraphMap (γ₁⁻¹ : PGL2 p))).copy
                (by change (genOf e)⁻¹ • e.1.1.2 = (targetS e).1; rw [← hgen_spec e, inv_smul_smul])
                (by change γ₁⁻¹ • (γ • w) = (γ₁⁻¹ * γ) • w; rw [mul_smul])
            have hlen'' : W''.length = L := by
              simp [W'', hlen']
            obtain ⟨t₂, ht₂⟩ := ih (γ₁⁻¹ * γ) u'.1 w u'.2 hw W'' hlen''
            obtain ⟨t₁, ht₁⟩ := hγ₁_mem
            refine ⟨t₁ * t₂, ?_⟩
            rw [map_mul, ht₁, ht₂, mul_inv_cancel_left]
    intro γ
    obtain ⟨u₀, hu₀⟩ := hSconn.1
    obtain ⟨W⟩ := (btGraph_connected p) u₀ (γ • u₀)
    exact hwalk_mem W.length γ u₀ u₀ hu₀ hu₀ W rfl
  -- Injectivity of `Φ` via non-backtracking walks in the tree `BTGraph p`
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_one]
    let extAdj : ∀ e : ExtEdge, (BTGraph p).Adj e.1.1.1 e.1.1.2 := fun e => e.1.2
    have hreduced_walk : ∀ (L : List (Fin n × Bool)), L ≠ [] → FreeGroup.IsReduced L →
        ∀ (x : Fin n × Bool) (rest : List (Fin n × Bool)), L = x :: rest →
        ∃ (u_end : S) (W : (BTGraph p).Walk (edgeOf x).1.1.1 (Φ (FreeGroup.mk L) • u_end.1)),
          NonBacktracking W ∧
          ∃ (W' : (BTGraph p).Walk (edgeOf x).1.1.2 (Φ (FreeGroup.mk L) • u_end.1)),
            W = SimpleGraph.Walk.cons (extAdj (edgeOf x)) W' := by
      intro L
      induction L with
      | nil => intro hne; exact absurd rfl hne
      | cons x rest ih =>
        intro _ hred x₀ rest₀ heq
        injection heq with hx₀ hrest₀
        subst hx₀; subst hrest₀
        let e₁ : ExtEdge := edgeOf x
        let γ₁ : Γ := genOf e₁
        let u'₁ : S := targetS e₁
        cases rest with
        | nil =>
          have hΦ1 : Φ (FreeGroup.mk [x]) = γ₁ := by
            rw [FreeGroup.lift_mk]
            simp [γ₁, e₁, hgen_edgeOf x]
          have hend : e₁.1.1.2 = Φ (FreeGroup.mk [x]) • u'₁.1 := by
            rw [hΦ1, ← hgen_spec e₁]
          refine ⟨u'₁, (SimpleGraph.Walk.cons (extAdj e₁)
            SimpleGraph.Walk.nil).copy rfl hend, ?_, ?_⟩
          · exact nonBacktracking_copy _ rfl hend trivial
          · exact ⟨SimpleGraph.Walk.nil.copy rfl hend, copy_cons_end _ _ hend⟩
        | cons y tail =>
          have hred_pair : x.1 = y.1 → x.2 = y.2 := by
            simpa [FreeGroup.IsReduced] using (List.isChain_cons_cons.mp hred).1
          have hred_tail : FreeGroup.IsReduced (y :: tail) :=
            (List.isChain_cons_cons.mp hred).2
          obtain ⟨u_end, W₂, hW₂_nb, W₂', hW₂_eq⟩ := ih (List.cons_ne_nil y tail) hred_tail y tail rfl
          let e₂ : ExtEdge := edgeOf y
          have hΦ_mul : Φ (FreeGroup.mk (x :: y :: tail)) = γ₁ * Φ (FreeGroup.mk (y :: tail)) := by
            rw [FreeGroup.lift_mk, FreeGroup.lift_mk]
            simp only [List.map_cons, List.prod_cons, ← hgen_edgeOf x]
            rfl
          have hbt_inj : Function.Injective (btGraphMap (γ₁ : PGL2 p)) := by
            intro a b hab
            have := congrArg (fun z : Vertex p => (γ₁⁻¹ : PGL2 p) • z) hab
            simpa [btGraphMap, smul_smul] using this
          have hEndEq : γ₁ • (Φ (FreeGroup.mk (y :: tail)) • u_end.1) =
              Φ (FreeGroup.mk (x :: y :: tail)) • u_end.1 := by
            rw [← mul_smul, ← hΦ_mul]
          let W₂_shift : (BTGraph p).Walk (γ₁ • e₂.1.1.1) (Φ (FreeGroup.mk (x :: y :: tail)) • u_end.1) :=
            (W₂.map (btGraphMap (γ₁ : PGL2 p))).copy rfl hEndEq
          let W₂'_shift : (BTGraph p).Walk (γ₁ • e₂.1.1.2) (Φ (FreeGroup.mk (x :: y :: tail)) • u_end.1) :=
            (W₂'.map (btGraphMap (γ₁ : PGL2 p))).copy rfl hEndEq
          have hadj2_shift : (BTGraph p).Adj (γ₁ • e₂.1.1.1) (γ₁ • e₂.1.1.2) :=
            (btGraphMap (γ₁ : PGL2 p)).map_rel (extAdj e₂)
          have hW₂_shift_eq : W₂_shift = SimpleGraph.Walk.cons hadj2_shift W₂'_shift := by
            dsimp only [W₂_shift, W₂'_shift]
            rw [hW₂_eq, SimpleGraph.Walk.map_cons]
            exact copy_cons_end hadj2_shift (W₂'.map (btGraphMap (γ₁ : PGL2 p))) hEndEq
          have hW₂_shift_nb : NonBacktracking W₂_shift :=
            nonBacktracking_copy _ rfl hEndEq (nonBacktracking_map (btGraphMap (γ₁ : PGL2 p)) hbt_inj W₂ hW₂_nb)
          -- Simple path `P` inside `S` from `u'₁` to `e₂.1.1.1`, shifted by `γ₁`
          obtain ⟨Praw, hPraw⟩ := hSconn.2 u'₁.1 u'₁.2 e₂.1.1.1 e₂.2.1
          let P := Praw.toPath
          have hP_sub : ∀ z ∈ P.1.support, z ∈ S := fun z hz =>
            hPraw z (Praw.support_toPath_subset_support hz)
          have hStart1 : (btGraphMap (γ₁ : PGL2 p)) u'₁.1 = e₁.1.1.2 := hgen_spec e₁
          let P_shift : (BTGraph p).Walk e₁.1.1.2 (γ₁ • e₂.1.1.1) :=
            (P.1.map (btGraphMap (γ₁ : PGL2 p))).copy hStart1 rfl
          have hP_shift_nb : NonBacktracking P_shift :=
            nonBacktracking_copy _ hStart1 rfl
              (nonBacktracking_map (btGraphMap (γ₁ : PGL2 p)) hbt_inj P.1 (isPath_nonBacktracking P.1 P.2))
          have hP_shift_mem : ∀ z ∈ P_shift.support, ∃ s ∈ S, γ₁ • s = z := by
            intro z hz
            have hz' : z ∈ (P.1.map (btGraphMap (γ₁ : PGL2 p))).support := by
              rwa [← support_copy (P.1.map (btGraphMap (γ₁ : PGL2 p))) hStart1 rfl]
            rw [SimpleGraph.Walk.support_map] at hz'
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz'
            exact ⟨s, hP_sub s hs, rfl⟩
          have hP_shift_disj_end : ∀ z ∈ P_shift.support, z ≠ γ₁ • e₂.1.1.2 := by
            intro z hz heq
            obtain ⟨s, hs, rfl⟩ := hP_shift_mem z hz
            have hs_eq : s = e₂.1.1.2 := hbt_inj heq
            exact e₂.2.2 (hs_eq ▸ hs)
          have hP_shift_disj_start : ∀ z ∈ P_shift.support, z ≠ e₁.1.1.1 := by
            intro z hz heq
            obtain ⟨s, hs, rfl⟩ := hP_shift_mem z hz
            have hsu : s = e₁.1.1.1 := hSinj s hs e₁.1.1.1 e₁.2.1 γ₁ heq
            rw [hsu] at heq
            exact hgen_ne_one e₁ ((gamma_smul_vertex_eq_iff hdisc htf γ₁ e₁.1.1.1).mp heq)
          have hnil_ne : e₁.1.1.2 = γ₁ • e₂.1.1.1 → e₁.1.1.1 ≠ γ₁ • e₂.1.1.2 := by
            intro hstart heq
            have hu_eq : u'₁.1 = e₂.1.1.1 := hbt_inj ((hgen_spec e₁).trans hstart)
            have hv_eq : (genOf e₁)⁻¹ • e₁.1.1.1 = e₂.1.1.2 := by
              change γ₁⁻¹ • e₁.1.1.1 = e₂.1.1.2
              rw [heq, inv_smul_smul]
            have he₂_eq : e₂ = invEdge e₁ := by
              apply Subtype.ext; apply Subtype.ext; apply Prod.ext
              · exact hu_eq.symm
              · exact hv_eq.symm
            have hy_eq : y = (x.1, !x.2) := by
              apply edgeOf.injective
              rw [hedgeOf_flip x.1 x.2]
              exact he₂_eq
            have hxb : x.2 = !x.2 :=
              (hred_pair (congrArg Prod.fst hy_eq).symm).trans (congrArg Prod.snd hy_eq)
            cases x.2 <;> simp at hxb
          let W' : (BTGraph p).Walk e₁.1.1.2 (Φ (FreeGroup.mk (x :: y :: tail)) • u_end.1) :=
            P_shift.append (SimpleGraph.Walk.cons hadj2_shift W₂'_shift)
          refine ⟨u_end, SimpleGraph.Walk.cons (extAdj e₁) W', ?_, W', rfl⟩
          exact nonBacktracking_cons_append_cons (extAdj e₁) P_shift hP_shift_nb
            hadj2_shift W₂'_shift (hW₂_shift_eq ▸ hW₂_shift_nb)
            hP_shift_disj_end hP_shift_disj_start hnil_ne
    intro w hw
    by_contra hw_ne
    have hL_ne : w.toWord ≠ [] := by
      intro hnil
      apply hw_ne
      rw [← FreeGroup.mk_toWord (x := w), hnil]
      rfl
    cases hL : w.toWord with
    | nil => exact hL_ne hL
    | cons x rest =>
      have hred : FreeGroup.IsReduced (x :: rest) := hL ▸ FreeGroup.isReduced_toWord
      obtain ⟨u_end, W, hW_nb, W', hW_eq⟩ :=
        hreduced_walk (x :: rest) (List.cons_ne_nil x rest) hred x rest rfl
      have hΦL : Φ (FreeGroup.mk (x :: rest)) = 1 := by
        rw [← hL, FreeGroup.mk_toWord, hw]
      have hEnd1 : Φ (FreeGroup.mk (x :: rest)) • u_end.1 = u_end.1 := by
        rw [hΦL, one_smul]
      let W₀ : (BTGraph p).Walk (edgeOf x).1.1.1 u_end.1 := W.copy rfl hEnd1
      have hW₀_nb : NonBacktracking W₀ := nonBacktracking_copy W rfl hEnd1 hW_nb
      have hW₀_path : W₀.IsPath := nonBacktracking_isPath (btGraph_isAcyclic p) W₀ hW₀_nb
      obtain ⟨Praw, hPraw⟩ := hSconn.2 (edgeOf x).1.1.1 (edgeOf x).2.1 u_end.1 u_end.2
      let P := Praw.toPath
      have heq : W₀ = P.1 := ((btGraph_isTree p).existsUnique_path _ _).unique hW₀_path P.2
      have hv_in : (edgeOf x).1.1.2 ∈ W₀.support := by
        rw [support_copy, hW_eq]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support W')
      rw [heq] at hv_in
      exact (edgeOf x).2.2 (hPraw _ (Praw.support_toPath_subset_support hv_in))
  let eFree : Γ ≃* FreeGroup (Fin n) := (MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm
  -- Step 5: Fundamental domain `F₀ = ⋃ u ∈ S, g_u • K` and covolume / product formulas
  let gRep : Vertex p → PGL2 p := fun u => Quotient.out u
  have hgRep : ∀ u : Vertex p, (gRep u : Vertex p) = u := fun u => Quotient.out_eq u
  let F₀ : Set (PGL2 p) := ⋃ u ∈ S, (gRep u • (K p : Set (PGL2 p)))
  have hF₀_open : IsOpen F₀ :=
    isOpen_biUnion fun u _ => (Homeomorph.mulLeft (gRep u)).isOpenMap _ (isOpen_K p)
  have hF₀_fd : MeasureTheory.IsFundamentalDomain Γ F₀ μ := by
    refine MeasureTheory.IsFundamentalDomain.mk' hF₀_open.measurableSet.nullMeasurableSet ?_
    intro x
    obtain ⟨u, hu, γ, hγ⟩ := hSsurj (x : Vertex p)
    refine ⟨γ⁻¹, ?_, ?_⟩
    · refine Set.mem_biUnion hu ?_
      have hcos : ((γ⁻¹ : Γ) • x : Vertex p) = (gRep u : Vertex p) := by
        rw [hgRep u, ← hγ, inv_smul_smul]
      change QuotientGroup.mk (((γ⁻¹ : Γ) : PGL2 p) * x) = QuotientGroup.mk (gRep u) at hcos
      rw [QuotientGroup.eq] at hcos
      have hk : (gRep u)⁻¹ * (((γ⁻¹ : Γ) : PGL2 p) * x) ∈ K p := by
        simpa [mul_assoc] using (K p).inv_mem hcos
      refine ⟨(gRep u)⁻¹ * (((γ⁻¹ : Γ) : PGL2 p) * x), hk, ?_⟩
      change gRep u * ((gRep u)⁻¹ * (((γ⁻¹ : Γ) : PGL2 p) * x)) = (γ⁻¹ : Γ) • x
      rw [mul_inv_cancel_left]
      rfl
    · intro γ' hγ'
      obtain ⟨u', hu', k, hk, hkx⟩ := Set.mem_iUnion₂.mp hγ'
      have hkx' : ((γ' : Γ) : PGL2 p) * x = gRep u' * k := hkx.symm
      have hcos : (γ' : Γ) • (x : Vertex p) = u' := by
        calc (γ' : Γ) • (x : Vertex p)
            = QuotientGroup.mk (((γ' : Γ) : PGL2 p) * x) := rfl
          _ = QuotientGroup.mk (gRep u' * k) := by rw [hkx']
          _ = QuotientGroup.mk (gRep u') := by
              rw [QuotientGroup.eq]
              simpa [mul_assoc] using (K p).inv_mem hk
          _ = u' := hgRep u'
      have hu_eq : u' = u := by
        apply hSinj u' hu' u hu (γ⁻¹ * γ'⁻¹)
        rw [mul_smul, ← hcos, inv_smul_smul, ← hγ, inv_smul_smul]
      subst hu_eq
      have hfix : (γ * γ') • (x : Vertex p) = (x : Vertex p) := by
        rw [mul_smul, hcos, hγ]
      have h1 : γ * γ' = 1 := (gamma_smul_vertex_eq_iff hdisc htf _ _).mp hfix
      exact eq_inv_of_mul_eq_one_right h1
  have hF₀_meas : μ F₀ = (h : ENNReal) * μ (K p : Set (PGL2 p)) := by
    have hdisj : (S : Set (Vertex p)).PairwiseDisjoint (fun u => gRep u • (K p : Set (PGL2 p))) := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint (gRep u₁ • (K p : Set (PGL2 p))) (gRep u₂ • (K p : Set (PGL2 p)))
      rw [Set.disjoint_left]
      rintro x ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩
      apply hne
      rw [← hgRep u₁, ← hgRep u₂]
      change QuotientGroup.mk (gRep u₁) = QuotientGroup.mk (gRep u₂)
      rw [QuotientGroup.eq]
      have hmul : (gRep u₁)⁻¹ * gRep u₂ = k₁ * k₂⁻¹ := by
        have h1 : gRep u₁ * k₁ = gRep u₂ * k₂ := heq.symm
        calc (gRep u₁)⁻¹ * gRep u₂ = (gRep u₁)⁻¹ * (gRep u₂ * k₂) * k₂⁻¹ := by group
          _ = (gRep u₁)⁻¹ * (gRep u₁ * k₁) * k₂⁻¹ := by rw [← h1]
          _ = k₁ * k₂⁻¹ := by group
      rw [hmul]
      exact (K p).mul_mem hk₁ ((K p).inv_mem hk₂)
    have hmeas_each : ∀ u ∈ S, MeasurableSet (gRep u • (K p : Set (PGL2 p))) :=
      fun u _ => ((Homeomorph.mulLeft (gRep u)).isOpenMap _ (isOpen_K p)).measurableSet
    rw [MeasureTheory.measure_biUnion_finset hdisj hmeas_each]
    have heq_each : ∀ u ∈ S, μ (gRep u • (K p : Set (PGL2 p))) = μ (K p : Set (PGL2 p)) :=
      fun u _ => MeasureTheory.measure_smul μ (gRep u) (K p : Set (PGL2 p))
    rw [Finset.sum_congr rfl heq_each, Finset.sum_const, nsmul_eq_mul, hScard]
  have hGamma_cnt : Countable Γ := by
    have hinj : Function.Injective (fun γ : Γ => γ • ((1 : PGL2 p) : Vertex p)) := by
      intro γ₁ γ₂ heq
      dsimp only at heq
      have hfix : (γ₁⁻¹ * γ₂) • ((1 : PGL2 p) : Vertex p) = ((1 : PGL2 p) : Vertex p) := by
        rw [mul_smul, ← heq, inv_smul_smul]
      exact inv_mul_eq_one.mp ((gamma_smul_vertex_eq_iff hdisc htf _ _).mp hfix)
    have : Countable (Vertex p) := countable_vertex p
    exact hinj.countable
  have : MeasurableConstSMul Γ (PGL2 p) :=
    ⟨fun γ => (continuous_const.mul continuous_id : Continuous (fun x : PGL2 p => (γ : PGL2 p) * x)).measurable⟩
  have : MeasureTheory.SMulInvariantMeasure Γ (PGL2 p) μ :=
    ⟨fun γ s _ => MeasureTheory.measure_preimage_mul μ (γ : PGL2 p) s⟩
  refine ⟨n, hn2, ⟨eFree⟩, hfinDC, hformula, ⟨F₀, hF₀_fd⟩, ?_⟩
  intro F hF
  have hμF_eq : μ F = (h : ENNReal) * μ (K p : Set (PGL2 p)) := by
    rw [hF.measure_eq hF₀_fd, hF₀_meas]
  have hμF_real : (μ F).toReal = (h : ℝ) * (μ (K p : Set (PGL2 p))).toReal := by
    rw [hμF_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hprod : (((p : ℝ) - 1) / (2 * (μ (K p : Set (PGL2 p))).toReal)) * (μ F).toReal = (n : ℝ) - 1 := by
    have hKpos : (μ (K p : Set (PGL2 p))).toReal ≠ 0 := (measure_K_toReal_pos μ).ne'
    have hformula_R : (2 : ℝ) * ((n : ℝ) - 1) = ((p : ℝ) - 1) * (h : ℝ) := by
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hformula
      push_cast [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ p)] at hcast
      exact hcast
    rw [hμF_real]
    field_simp [hKpos]
    linarith
  refine ⟨hμF_real, hprod, ?_⟩
  intro H _ _ π m d _ hd
  rw [hd, mul_assoc, hprod]

end Section5

end OMA.S_mo_270723.Proof

theorem OMA.solution : type_of% @OMA.S_mo_270723.main := by
  intro p _ _ _ μ _
  exact ⟨OMA.S_mo_270723.Proof.isIrreducibleUnitary_steinbergRep p,
    OMA.S_mo_270723.Proof.hasFormalDim_steinbergRep μ,
    OMA.S_mo_270723.Proof.ihara_and_covolume μ⟩
