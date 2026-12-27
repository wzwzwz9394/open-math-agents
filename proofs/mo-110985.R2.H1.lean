import OMAReductions.R_mo_110985_R2

-- Step mo-110985.R2.H1: hypothesis H1 of reduction mo-110985.R2
-- Two homeomorphic but non-diffeomorphic smooth four-manifolds modeled on SmoothModel:
-- four-space with two origins glued by the identity versus the radial cubing map x ↦ r²(x) • x.

namespace OMA.P_mo_110985_R2_H1

open Set Filter Topology OMA.S_mo_110985
open scoped Manifold ContDiff Classical

private abbrev E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

private lemma sm_left (y : ChartModel) : SmoothModel.symm (SmoothModel y) = y :=
  SmoothModel.left_inv y

private lemma sm_right (x : E) : SmoothModel (SmoothModel.symm x) = x :=
  SmoothModel.right_inv (by rw [SmoothModel.range_eq_univ]; trivial)

/-! ### Radial cubing homeomorphism on E -/

private noncomputable def rSq (x : E) : ℝ := ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

private lemma rSq_nonneg (x : E) : 0 ≤ rSq x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma rSq_zero : rSq (0 : E) = 0 := by
  simp [rSq]

private lemma rSq_eq_zero_iff (x : E) : rSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    dsimp only [rSq] at h
    have h1 : ‖x.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
    have h2 : ‖x.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
    exact Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp h2))
  · rintro rfl
    exact rSq_zero

private lemma rSq_pos {x : E} (hx : x ≠ 0) : 0 < rSq x :=
  lt_of_le_of_ne (rSq_nonneg x) (Ne.symm (mt (rSq_eq_zero_iff x).mp hx))

private lemma rSq_smul (c : ℝ) (x : E) : rSq (c • x) = c ^ 2 * rSq x := by
  simp only [rSq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma norm_le_sqrt_rSq (x : E) : ‖x‖ ≤ (rSq x) ^ (1 / (2 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  apply Real.le_sqrt_of_sq_le
  rw [Prod.norm_def]
  dsimp only [rSq]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg ‖x.1‖)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg ‖x.2‖)

private lemma contDiff_rSq : ContDiff ℝ ∞ rSq :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_norm_sq ℝ).comp contDiff_snd)

private noncomputable def phi (x : E) : E := rSq x • x

private noncomputable def psi (y : E) : E := (rSq y) ^ (-(1 / (3 : ℝ))) • y

private lemma phi_zero : phi (0 : E) = 0 := smul_zero _

private lemma psi_zero : psi (0 : E) = 0 := smul_zero _

private lemma psi_phi (x : E) : psi (phi x) = x := by
  by_cases hx : x = 0
  · subst hx
    rw [phi_zero, psi_zero]
  · have hp : 0 < rSq x := rSq_pos hx
    have hnn : 0 ≤ rSq x := hp.le
    have hr : rSq (phi x) = (rSq x) ^ (3 : ℝ) := by
      rw [phi, rSq_smul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    dsimp only [psi]
    rw [hr]
    dsimp only [phi]
    rw [← Real.rpow_mul hnn, show (3 : ℝ) * -(1 / (3 : ℝ)) = (-1 : ℝ) by ring,
      Real.rpow_neg_one, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

private lemma phi_psi (y : E) : phi (psi y) = y := by
  by_cases hy : y = 0
  · subst hy
    rw [psi_zero, phi_zero]
  · have hp : 0 < rSq y := rSq_pos hy
    have hnn : 0 ≤ rSq y := hp.le
    have hr : rSq (psi y) = (rSq y) ^ (1 / (3 : ℝ)) := by
      have hsq : ((rSq y) ^ (-(1 / (3 : ℝ)))) ^ 2 = (rSq y) ^ (-(2 / (3 : ℝ))) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hnn]
        congr 1
        ring
      calc
        rSq (psi y) = ((rSq y) ^ (-(1 / (3 : ℝ)))) ^ 2 * rSq y := rSq_smul _ _
        _ = (rSq y) ^ (-(2 / (3 : ℝ))) * (rSq y) ^ (1 : ℝ) := by rw [hsq, Real.rpow_one]
        _ = (rSq y) ^ (-(2 / (3 : ℝ)) + 1) := (Real.rpow_add hp _ _).symm
        _ = (rSq y) ^ (1 / (3 : ℝ)) := by congr 1; ring
    dsimp only [phi]
    rw [hr]
    dsimp only [psi]
    rw [smul_smul, ← Real.rpow_add hp, show 1 / (3 : ℝ) + -(1 / (3 : ℝ)) = 0 by ring,
      Real.rpow_zero, one_smul]

private lemma contDiff_phi : ContDiff ℝ ∞ phi :=
  contDiff_rSq.smul contDiff_id

private lemma contDiffOn_psi : ContDiffOn ℝ ∞ psi ({0}ᶜ : Set E) := by
  have h1 : ContDiffOn ℝ ∞ (fun y : E => (rSq y) ^ (-(1 / (3 : ℝ)))) ({0}ᶜ : Set E) :=
    contDiff_rSq.contDiffOn.rpow_const_of_ne fun y hy =>
      (rSq_pos (mem_compl_singleton_iff.mp hy)).ne'
  exact h1.smul contDiff_id.contDiffOn

private lemma continuous_psi : Continuous psi := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    change Tendsto psi (𝓝 (0 : E)) (𝓝 (psi 0))
    rw [psi_zero]
    have hbound : ∀ z : E, ‖psi z‖ ≤ (rSq z) ^ (1 / (6 : ℝ)) := by
      intro z
      by_cases hz : z = 0
      · subst hz
        rw [psi_zero, norm_zero, rSq_zero, Real.zero_rpow (by norm_num)]
      · have hp : 0 < rSq z := rSq_pos hz
        have hnn : 0 ≤ rSq z := hp.le
        calc
          ‖psi z‖ = |(rSq z) ^ (-(1 / (3 : ℝ)))| * ‖z‖ := by
            simp only [psi, norm_smul, Real.norm_eq_abs]
          _ = (rSq z) ^ (-(1 / (3 : ℝ))) * ‖z‖ := by
            rw [abs_of_nonneg (Real.rpow_nonneg hnn _)]
          _ ≤ (rSq z) ^ (-(1 / (3 : ℝ))) * (rSq z) ^ (1 / (2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (norm_le_sqrt_rSq z) (Real.rpow_nonneg hnn _)
          _ = (rSq z) ^ (-(1 / (3 : ℝ)) + 1 / (2 : ℝ)) := (Real.rpow_add hp _ _).symm
          _ = (rSq z) ^ (1 / (6 : ℝ)) := by congr 1; ring
    have hlim : Tendsto (fun z : E => (rSq z) ^ (1 / (6 : ℝ))) (𝓝 (0 : E)) (𝓝 0) := by
      have hcont : Continuous (fun z : E => (rSq z) ^ (1 / (6 : ℝ))) :=
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / (6 : ℝ))).comp
          contDiff_rSq.continuous
      have h0 : (rSq (0 : E)) ^ (1 / (6 : ℝ)) = 0 := by
        rw [rSq_zero, Real.zero_rpow (by norm_num)]
      simpa only [h0] using (hcont.continuousAt (x := (0 : E))).tendsto
    exact squeeze_zero_norm hbound hlim
  · exact (contDiffOn_psi.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (mem_compl_singleton_iff.mpr hy))).continuousAt

private noncomputable def phiHomeo : E ≃ₜ E where
  toFun := phi
  invFun := psi
  left_inv := psi_phi
  right_inv := phi_psi
  continuous_toFun := contDiff_phi.continuous
  continuous_invFun := continuous_psi

private lemma hasFDerivAt_phi_zero : HasFDerivAt phi (0 : E →L[ℝ] E) 0 := by
  have h := (contDiff_rSq.differentiable (by simp) (0 : E)).hasFDerivAt.smul
    (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
  change HasFDerivAt (rSq • (id : E → E)) (0 : E →L[ℝ] E) 0
  simpa only [id_eq, rSq_zero, zero_smul, ContinuousLinearMap.smulRight_zero, add_zero] using h

/-! ### Four-space with two origins: two tagged copies with identical topology -/

private inductive TwoOrigin : Type
  | pt : E → TwoOrigin
  | origin2 : TwoOrigin

private structure Copy (b : Bool) : Type where
  val : TwoOrigin

private def invA (b : Bool) (x : E) : Copy b := ⟨.pt x⟩

private noncomputable def invB (b : Bool) (x : E) : Copy b :=
  if x = 0 then ⟨.origin2⟩ else ⟨.pt x⟩

private def copyTop (b : Bool) : TopologicalSpace (Copy b) where
  IsOpen U := IsOpen (invA b ⁻¹' U) ∧ IsOpen (invB b ⁻¹' U)
  isOpen_univ := ⟨isOpen_univ, isOpen_univ⟩
  isOpen_inter _ _ hs ht := ⟨hs.1.inter ht.1, hs.2.inter ht.2⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).1
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU => (hS U hU).2

local instance instTopCopy (b : Bool) : TopologicalSpace (Copy b) := copyTop b

private lemma continuous_invA (b : Bool) : Continuous (invA b) :=
  continuous_def.mpr fun _ hU => hU.1

private lemma continuous_invB (b : Bool) : Continuous (invB b) :=
  continuous_def.mpr fun _ hU => hU.2

private lemma invB_cast (b₁ b₂ : Bool) (x : E) :
    (⟨(invB b₁ x).val⟩ : Copy b₂) = invB b₂ x := by
  dsimp only [invB]
  split_ifs <;> rfl

private def copyHomeo : Copy false ≃ₜ Copy true where
  toFun p := ⟨p.val⟩
  invFun p := ⟨p.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_def.mpr fun U hU => by
    refine ⟨hU.1, ?_⟩
    convert hU.2 using 1
    ext x
    simp only [mem_preimage, invB_cast]
  continuous_invFun := continuous_def.mpr fun U hU => by
    refine ⟨hU.1, ?_⟩
    convert hU.2 using 1
    ext x
    simp only [mem_preimage, invB_cast]

private lemma isOpen_sourceA (b : Bool) :
    IsOpen ({p : Copy b | p.val ≠ .origin2} : Set (Copy b)) := by
  refine ⟨?_, ?_⟩
  · have h : invA b ⁻¹' {p : Copy b | p.val ≠ .origin2} = univ := by
      ext x
      simp [invA]
    rw [h]
    exact isOpen_univ
  · have h : invB b ⁻¹' {p : Copy b | p.val ≠ .origin2} = ({0}ᶜ : Set E) := by
      ext x
      simp only [mem_preimage, mem_setOf_eq, mem_compl_iff, mem_singleton_iff, invB]
      split_ifs with hx <;> simp [hx]
    rw [h]
    exact isClosed_singleton.isOpen_compl

private lemma isOpen_sourceB (b : Bool) :
    IsOpen ({p : Copy b | p.val ≠ .pt 0} : Set (Copy b)) := by
  refine ⟨?_, ?_⟩
  · have h : invA b ⁻¹' {p : Copy b | p.val ≠ .pt 0} = ({0}ᶜ : Set E) := by
      ext x
      simp [invA]
    rw [h]
    exact isClosed_singleton.isOpen_compl
  · have h : invB b ⁻¹' {p : Copy b | p.val ≠ .pt 0} = univ := by
      ext x
      simp only [mem_preimage, mem_setOf_eq, mem_univ, iff_true, invB]
      split_ifs with hx <;> simp [hx]
    rw [h]
    exact isOpen_univ

private noncomputable def chartA (b : Bool) : OpenPartialHomeomorph (Copy b) ChartModel where
  toFun p := match p.val with
    | .pt x => SmoothModel.symm x
    | .origin2 => SmoothModel.symm 0
  invFun y := ⟨.pt (SmoothModel y)⟩
  source := {p | p.val ≠ .origin2}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := by simp
  left_inv' p hp := by
    cases p with
    | mk v =>
      cases v with
      | pt x =>
        change (⟨.pt (SmoothModel (SmoothModel.symm x))⟩ : Copy b) = ⟨.pt x⟩
        rw [sm_right]
      | origin2 => exact (hp rfl).elim
  right_inv' y _ := sm_left y
  open_source := isOpen_sourceA b
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_sourceA b)]
    intro V hV
    have hVs : IsOpen (SmoothModel.symm ⁻¹' V) := hV.preimage SmoothModel.continuous_symm
    refine ⟨?_, ?_⟩
    · convert hVs using 1
      ext x
      simp [invA]
    · convert (isClosed_singleton (x := (0 : E))).isOpen_compl.inter hVs using 1
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, invB]
      split_ifs with hx <;> simp [hx]
  continuousOn_invFun :=
    ((continuous_invA b).comp SmoothModel.continuous).continuousOn

private noncomputable def chartB (b : Bool) (g : E ≃ₜ E) (hg0 : g 0 = 0) :
    OpenPartialHomeomorph (Copy b) ChartModel where
  toFun p := match p.val with
    | .origin2 => SmoothModel.symm 0
    | .pt x => SmoothModel.symm (g x)
  invFun y := invB b (g.symm (SmoothModel y))
  source := {p | p.val ≠ .pt 0}
  target := univ
  map_source' _ _ := mem_univ _
  map_target' y _ := by
    change (invB b (g.symm (SmoothModel y))).val ≠ .pt 0
    dsimp only [invB]
    split_ifs with h
    · intro h0; cases h0
    · intro h0; exact h (TwoOrigin.pt.inj h0)
  left_inv' p hp := by
    have hg0_symm : g.symm 0 = 0 := by simpa [hg0] using g.symm_apply_apply 0
    cases p with
    | mk v =>
      cases v with
      | origin2 =>
        change invB b (g.symm (SmoothModel (SmoothModel.symm 0))) = ⟨.origin2⟩
        rw [sm_right, hg0_symm]
        dsimp only [invB]
        rw [if_pos rfl]
      | pt x =>
        have hx : x ≠ 0 := fun h => hp (by simp [h])
        change invB b (g.symm (SmoothModel (SmoothModel.symm (g x)))) = ⟨.pt x⟩
        rw [sm_right, g.symm_apply_apply]
        dsimp only [invB]
        rw [if_neg hx]
  right_inv' y _ := by
    change (match (invB b (g.symm (SmoothModel y))).val with
      | .origin2 => SmoothModel.symm 0
      | .pt x => SmoothModel.symm (g x)) = y
    dsimp only [invB]
    split_ifs with h
    · dsimp only
      have hy : SmoothModel y = 0 := by
        rw [← g.apply_symm_apply (SmoothModel y), h, hg0]
      rw [← hy, sm_left]
    · dsimp only
      rw [g.apply_symm_apply, sm_left]
  open_source := isOpen_sourceB b
  open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpen_sourceB b)]
    intro V hV
    have hVg : IsOpen (g ⁻¹' (SmoothModel.symm ⁻¹' V)) :=
      (hV.preimage SmoothModel.continuous_symm).preimage g.continuous
    refine ⟨?_, ?_⟩
    · convert (isClosed_singleton (x := (0 : E))).isOpen_compl.inter hVg using 1
      ext x
      simp [invA]
    · convert hVg using 1
      ext x
      simp only [mem_preimage, mem_inter_iff, mem_setOf_eq, invB]
      split_ifs with hx
      · subst hx
        simp [hg0]
      · simp [hx]
  continuousOn_invFun :=
    (((continuous_invB b).comp g.symm.continuous).comp SmoothModel.continuous).continuousOn

private noncomputable def copyChartedSpace (b : Bool) (g : E ≃ₜ E) (hg0 : g 0 = 0) :
    ChartedSpace ChartModel (Copy b) where
  atlas := {chartA b, chartB b g hg0}
  chartAt p := match p.val with
    | .pt _ => chartA b
    | .origin2 => chartB b g hg0
  mem_chart_source p := by
    cases p with
    | mk v =>
      cases v with
      | pt _ => simp [chartA]
      | origin2 => simp [chartB]
  chart_mem_atlas p := by
    cases p with
    | mk v =>
      cases v with
      | pt _ => exact Or.inl rfl
      | origin2 => exact Or.inr rfl

private lemma copyIsManifold (b : Bool) (g : E ≃ₜ E) (hg0 : g 0 = 0)
    (hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set E)) (hgs : ContDiffOn ℝ ∞ g.symm ({0}ᶜ : Set E)) :
    letI := copyChartedSpace b g hg0
    IsManifold SmoothModel ∞ (Copy b) := by
  letI := copyChartedSpace b g hg0
  have hg0_symm : g.symm 0 = 0 := by simpa [hg0] using g.symm_apply_apply 0
  apply isManifold_of_contDiffOn SmoothModel ∞ (Copy b)
  intro e e' he he'
  rw [SmoothModel.range_eq_univ, inter_univ]
  simp only [copyChartedSpace, atlas, mem_insert_iff, mem_singleton_iff] at he he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · refine (contDiff_id.contDiffOn).congr fun x _ => ?_
    change SmoothModel (chartA b ((chartA b).symm (SmoothModel.symm x))) = x
    have hr := (chartA b).right_inv (mem_univ (SmoothModel.symm x))
    rw [hr, sm_right]
  · have hsub : SmoothModel.symm ⁻¹' ((chartA b).symm ≫ₕ chartB b g hg0).source ⊆
        ({0}ᶜ : Set E) := by
      intro x hx
      rw [mem_preimage, OpenPartialHomeomorph.trans_source] at hx
      have h2 : (⟨.pt (SmoothModel (SmoothModel.symm x))⟩ : Copy b).val ≠ .pt 0 := hx.2
      rw [sm_right] at h2
      intro h0
      exact h2 (by rw [h0])
    refine (hg.mono hsub).congr fun x _ => ?_
    change SmoothModel (chartB b g hg0 ((chartA b).symm (SmoothModel.symm x))) = g x
    change SmoothModel (SmoothModel.symm (g (SmoothModel (SmoothModel.symm x)))) = g x
    rw [sm_right, sm_right]
  · have hsub : SmoothModel.symm ⁻¹' ((chartB b g hg0).symm ≫ₕ chartA b).source ⊆
        ({0}ᶜ : Set E) := by
      intro x hx
      rw [mem_preimage, OpenPartialHomeomorph.trans_source] at hx
      have h2 : (invB b (g.symm (SmoothModel (SmoothModel.symm x)))).val ≠ .origin2 := hx.2
      rw [sm_right] at h2
      intro h0
      rw [h0, hg0_symm] at h2
      dsimp only [invB] at h2
      rw [if_pos rfl] at h2
      exact h2 rfl
    refine (hgs.mono hsub).congr fun x hx => ?_
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp (hsub hx)
    have hgx0 : g.symm x ≠ 0 := fun h => hx0 (by rw [← g.apply_symm_apply x, h, hg0])
    change SmoothModel (chartA b (invB b (g.symm (SmoothModel (SmoothModel.symm x))))) = g.symm x
    rw [sm_right]
    dsimp only [invB]
    rw [if_neg hgx0]
    exact sm_right (g.symm x)
  · refine (contDiff_id.contDiffOn).congr fun x _ => ?_
    change SmoothModel (chartB b g hg0 ((chartB b g hg0).symm (SmoothModel.symm x))) = x
    have hr := (chartB b g hg0).right_inv (mem_univ (SmoothModel.symm x))
    rw [hr, sm_right]

noncomputable local instance instChartFalse : ChartedSpace ChartModel (Copy false) :=
  copyChartedSpace false (Homeomorph.refl E) rfl

noncomputable local instance instChartTrue : ChartedSpace ChartModel (Copy true) :=
  copyChartedSpace true phiHomeo phi_zero

private lemma manifold_false : IsManifold SmoothModel ∞ (Copy false) :=
  copyIsManifold false (Homeomorph.refl E) rfl contDiff_id.contDiffOn contDiff_id.contDiffOn

private lemma manifold_true : IsManifold SmoothModel ∞ (Copy true) :=
  copyIsManifold true phiHomeo phi_zero contDiff_phi.contDiffOn contDiffOn_psi

/-! ### Topological characterization of the two origins -/

private def NonSep (b : Bool) (p : Copy b) : Prop :=
  ∃ q : Copy b, q ≠ p ∧
    ∀ U V : Set (Copy b), IsOpen U → IsOpen V → p ∈ U → q ∈ V → (U ∩ V).Nonempty

private lemma origins_not_sep (b : Bool) {U V : Set (Copy b)}
    (hU : IsOpen U) (hV : IsOpen V) (hp : ⟨.pt 0⟩ ∈ U) (hq : ⟨.origin2⟩ ∈ V) :
    (U ∩ V).Nonempty := by
  have hW : IsOpen ((invA b ⁻¹' U) ∩ (invB b ⁻¹' V)) := hU.1.inter hV.2
  have h0 : (0 : E) ∈ (invA b ⁻¹' U) ∩ (invB b ⁻¹' V) := by
    refine ⟨hp, ?_⟩
    change invB b 0 ∈ V
    dsimp only [invB]
    rw [if_pos rfl]
    exact hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  let x : E := (EuclideanSpace.single (0 : Fin 2) (ε / 2), 0)
  have hxne : x ≠ 0 := by
    intro hx
    dsimp only [x] at hx
    have h1 : EuclideanSpace.single (0 : Fin 2) (ε / 2) = 0 := congrArg Prod.fst hx
    have h2 : ε / 2 = 0 := EuclideanSpace.single_eq_zero_iff.mp h1
    linarith
  have hxmem : x ∈ Metric.ball (0 : E) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [x]
    rw [Prod.norm_def]
    have h1 : ‖EuclideanSpace.single (0 : Fin 2) (ε / 2)‖ = ε / 2 := by
      simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
        abs_of_pos (by linarith : 0 < ε / 2)]
    rw [h1, norm_zero, max_eq_left (by linarith : (0 : ℝ) ≤ ε / 2)]
    linarith
  obtain ⟨hxU, hxV⟩ := hball hxmem
  refine ⟨⟨.pt x⟩, hxU, ?_⟩
  change invB b x ∈ V at hxV
  dsimp only [invB] at hxV
  rw [if_neg hxne] at hxV
  exact hxV

private lemma nonSep_pt0 (b : Bool) : NonSep b ⟨.pt 0⟩ :=
  ⟨⟨.origin2⟩, by simp, fun _ _ hU hV hp hq => origins_not_sep b hU hV hp hq⟩

private lemma nonSep_origin2 (b : Bool) : NonSep b ⟨.origin2⟩ :=
  ⟨⟨.pt 0⟩, by simp, fun _ _ hU hV hp hq => by
    obtain ⟨w, hw1, hw2⟩ := origins_not_sep b hV hU hq hp
    exact ⟨w, hw2, hw1⟩⟩

private lemma not_nonSep_pt {b : Bool} {x : E} (hx : x ≠ 0) : ¬ NonSep b ⟨.pt x⟩ := by
  rintro ⟨q, hqp, hsep⟩
  let proj : Copy b → E := fun p => match p.val with
    | .pt z => z
    | .origin2 => 0
  have hne : x ≠ proj q := by
    intro heq
    cases q with
    | mk v =>
      cases v with
      | pt z => exact hqp (by dsimp only [proj] at heq; rw [heq])
      | origin2 => exact hx heq
  obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hqV₀, hdisj⟩ := t2_separation hne
  let U : Set (Copy b) := {p | ∃ z ∈ U₀ ∩ ({0}ᶜ : Set E), p = ⟨.pt z⟩}
  let V : Set (Copy b) := proj ⁻¹' V₀
  have hU : IsOpen U := by
    have hA : invA b ⁻¹' U = U₀ ∩ ({0}ᶜ : Set E) := by
      ext z
      constructor
      · rintro ⟨w, hw, hEq⟩
        have hzw : z = w := by
          have := congrArg Copy.val hEq
          exact TwoOrigin.pt.inj this
        exact hzw ▸ hw
      · intro hz
        exact ⟨z, hz, rfl⟩
    have hB : invB b ⁻¹' U = U₀ ∩ ({0}ᶜ : Set E) := by
      ext z
      constructor
      · rintro ⟨w, hw, hEq⟩
        dsimp only [invB] at hEq
        split_ifs at hEq with hz0
        · cases congrArg Copy.val hEq
        · have hzw : z = w := TwoOrigin.pt.inj (congrArg Copy.val hEq)
          exact hzw ▸ hw
      · intro hz
        have hz0 : z ≠ 0 := mem_compl_singleton_iff.mp hz.2
        refine ⟨z, hz, ?_⟩
        dsimp only [invB]
        rw [if_neg hz0]
    refine ⟨?_, ?_⟩
    · rw [hA]
      exact hU₀.inter isClosed_singleton.isOpen_compl
    · rw [hB]
      exact hU₀.inter isClosed_singleton.isOpen_compl
  have hV : IsOpen V := by
    have hA : invA b ⁻¹' V = V₀ := by
      ext z
      rfl
    have hB : invB b ⁻¹' V = V₀ := by
      ext z
      simp only [mem_preimage, V, proj, invB]
      split_ifs with hz <;> simp [hz]
    refine ⟨?_, ?_⟩
    · rw [hA]
      exact hV₀
    · rw [hB]
      exact hV₀
  have hxU : ⟨.pt x⟩ ∈ U := ⟨x, ⟨hxU₀, mem_compl_singleton_iff.mpr hx⟩, rfl⟩
  obtain ⟨w, ⟨z, ⟨hzU, _⟩, rfl⟩, hwV⟩ := hsep U V hU hV hxU hqV₀
  exact Set.disjoint_left.mp hdisj hzU hwV

private lemma nonSep_eq_origin {b : Bool} {p : Copy b} (hp : NonSep b p) :
    p = ⟨.pt 0⟩ ∨ p = ⟨.origin2⟩ := by
  cases p with
  | mk v =>
    cases v with
    | pt x =>
      by_cases hx : x = 0
      · exact Or.inl (by rw [hx])
      · exact (not_nonSep_pt hx hp).elim
    | origin2 => exact Or.inr rfl

private lemma nonSep_map (h : Copy false ≃ₜ Copy true) {p : Copy false}
    (hp : NonSep false p) : NonSep true (h p) := by
  obtain ⟨q, hqp, hsep⟩ := hp
  refine ⟨h q, fun heq => hqp (h.injective heq), fun U V hU hV hpU hqV => ?_⟩
  obtain ⟨w, hwU, hwV⟩ := hsep (h ⁻¹' U) (h ⁻¹' V)
    (hU.preimage h.continuous) (hV.preimage h.continuous) hpU hqV
  exact ⟨h w, hwU, hwV⟩

/-! ### Extended chart evaluations and non-diffeomorphism proof -/

private lemma ext_false_pt_apply (x : E) :
    extChartAt SmoothModel (⟨.pt 0⟩ : Copy false) ⟨.pt x⟩ = x :=
  sm_right x

private lemma ext_false_pt_symm (x : E) :
    (extChartAt SmoothModel (⟨.pt 0⟩ : Copy false)).symm x = ⟨.pt x⟩ := by
  change (⟨.pt (SmoothModel (SmoothModel.symm x))⟩ : Copy false) = ⟨.pt x⟩
  rw [sm_right]

private lemma ext_false_o2_apply_o2 :
    extChartAt SmoothModel (⟨.origin2⟩ : Copy false) ⟨.origin2⟩ = 0 :=
  sm_right 0

private lemma ext_false_o2_apply_pt (x : E) :
    extChartAt SmoothModel (⟨.origin2⟩ : Copy false) ⟨.pt x⟩ = x :=
  sm_right x

private lemma ext_false_o2_symm (x : E) :
    (extChartAt SmoothModel (⟨.origin2⟩ : Copy false)).symm x = invB false x := by
  change invB false ((Homeomorph.refl E).symm (SmoothModel (SmoothModel.symm x))) = invB false x
  rw [sm_right]
  rfl

private lemma ext_true_pt_apply (x : E) :
    extChartAt SmoothModel (⟨.pt 0⟩ : Copy true) ⟨.pt x⟩ = x :=
  sm_right x

private lemma ext_true_o2_apply_o2 :
    extChartAt SmoothModel (⟨.origin2⟩ : Copy true) ⟨.origin2⟩ = 0 :=
  sm_right 0

private lemma ext_true_o2_apply_pt (x : E) :
    extChartAt SmoothModel (⟨.origin2⟩ : Copy true) ⟨.pt x⟩ = phi x :=
  sm_right (phi x)

private lemma ext_true_o2_symm (y : E) :
    (extChartAt SmoothModel (⟨.origin2⟩ : Copy true)).symm y = invB true (psi y) := by
  change invB true (phiHomeo.symm (SmoothModel (SmoothModel.symm y))) = invB true (psi y)
  rw [sm_right]
  rfl

private lemma ext_true_o2_left_inv {q : Copy true} (hq : q ≠ ⟨.pt 0⟩) :
    (extChartAt SmoothModel (⟨.origin2⟩ : Copy true)).symm
      (extChartAt SmoothModel (⟨.origin2⟩ : Copy true) q) = q := by
  cases q with
  | mk v =>
    cases v with
    | origin2 =>
      rw [ext_true_o2_apply_o2, ext_true_o2_symm, psi_zero]
      dsimp only [invB]
      rw [if_pos rfl]
    | pt z =>
      have hz : z ≠ 0 := fun h => hq (by rw [h])
      rw [ext_true_o2_apply_pt, ext_true_o2_symm, psi_phi]
      dsimp only [invB]
      rw [if_neg hz]

private lemma ext_false_o2_invB (x : E) :
    extChartAt SmoothModel (⟨.origin2⟩ : Copy false) (invB false x) = x := by
  dsimp only [invB]
  split_ifs with hx
  · rw [hx, ext_false_o2_apply_o2]
  · exact ext_false_o2_apply_pt x

private lemma diffAt_of_contMDiffAt
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace ChartModel M] [ChartedSpace ChartModel N]
    {f : M → N} {x : M} (hf : ContMDiffAt SmoothModel SmoothModel ∞ f x) :
    DifferentiableAt ℝ
      (extChartAt SmoothModel (f x) ∘ f ∘ (extChartAt SmoothModel x).symm)
      (extChartAt SmoothModel x x) := by
  have h := (contMDiffAt_iff.mp hf).2
  rw [SmoothModel.range_eq_univ, contDiffWithinAt_univ] at h
  exact h.differentiableAt (by simp)

private lemma impossible_comp {f g h : E → E}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (hf0 : f 0 = 0) (hh : h = phi ∘ f) (hinv : g ∘ h = id) : False := by
  have hphi : HasFDerivAt phi (0 : E →L[ℝ] E) (f 0) := by
    rw [hf0]
    exact hasFDerivAt_phi_zero
  have hh_deriv : HasFDerivAt h (0 : E →L[ℝ] E) 0 := by
    rw [hh]
    simpa only [ContinuousLinearMap.zero_comp] using hphi.comp 0 hf.hasFDerivAt
  have hh0 : h 0 = 0 := by
    rw [hh, Function.comp_apply, hf0, phi_zero]
  have hg' : HasFDerivAt g (fderiv ℝ g 0) (h 0) := by
    rw [hh0]
    exact hg.hasFDerivAt
  have hid0 : HasFDerivAt (id : E → E) (0 : E →L[ℝ] E) 0 := by
    rw [← hinv]
    simpa only [ContinuousLinearMap.comp_zero] using hg'.comp 0 hh_deriv
  have heq : (0 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E :=
    hid0.unique (hasFDerivAt_id (𝕜 := ℝ) (0 : E))
  let v : E := (EuclideanSpace.single (0 : Fin 2) 1, 0)
  have hv0 : v = 0 := by
    have := congrArg (fun L : E →L[ℝ] E => L v) heq
    simpa using this.symm
  have h1 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = 0 := congrArg Prod.fst hv0
  exact one_ne_zero (EuclideanSpace.single_eq_zero_iff.mp h1)

private lemma no_diffeo :
    ¬ Nonempty (Diffeomorph SmoothModel SmoothModel (Copy false) (Copy true) ∞) := by
  rintro ⟨F⟩
  have hpt := nonSep_eq_origin (nonSep_map F.toHomeomorph (nonSep_pt0 false))
  have ho2 := nonSep_eq_origin (nonSep_map F.toHomeomorph (nonSep_origin2 false))
  change F ⟨.pt 0⟩ = ⟨.pt 0⟩ ∨ F ⟨.pt 0⟩ = ⟨.origin2⟩ at hpt
  change F ⟨.origin2⟩ = ⟨.pt 0⟩ ∨ F ⟨.origin2⟩ = ⟨.origin2⟩ at ho2
  have hne : F ⟨.pt 0⟩ ≠ F ⟨.origin2⟩ := fun h => by
    have := F.toEquiv.injective h
    cases congrArg Copy.val this
  rcases hpt with h1 | h1 <;> rcases ho2 with h2 | h2
  · exact hne (h1.trans h2.symm)
  · -- Case 1: F ⟨.pt 0⟩ = ⟨.pt 0⟩ and F ⟨.origin2⟩ = ⟨.origin2⟩
    have h2_symm : F.symm ⟨.origin2⟩ = ⟨.origin2⟩ := by
      rw [← h2]
      exact F.symm_apply_apply _
    let f : E → E :=
      extChartAt SmoothModel (F ⟨.pt 0⟩) ∘ F ∘ (extChartAt SmoothModel (⟨.pt 0⟩ : Copy false)).symm
    let h : E → E :=
      extChartAt SmoothModel (F ⟨.origin2⟩) ∘ F ∘
        (extChartAt SmoothModel (⟨.origin2⟩ : Copy false)).symm
    let g : E → E :=
      extChartAt SmoothModel (F.symm ⟨.origin2⟩) ∘ F.symm ∘
        (extChartAt SmoothModel (⟨.origin2⟩ : Copy true)).symm
    have hf : DifferentiableAt ℝ f 0 := by
      have := diffAt_of_contMDiffAt (F.contMDiffAt (x := (⟨.pt 0⟩ : Copy false)))
      rwa [ext_false_pt_apply] at this
    have hg : DifferentiableAt ℝ g 0 := by
      have := diffAt_of_contMDiffAt (F.symm.contMDiffAt (x := (⟨.origin2⟩ : Copy true)))
      rwa [ext_true_o2_apply_o2] at this
    have hf0 : f 0 = 0 := by
      dsimp only [f, Function.comp_apply]
      rw [ext_false_pt_symm, h1, ext_true_pt_apply]
    have hh : h = phi ∘ f := by
      funext x
      dsimp only [h, f, Function.comp_apply]
      rw [h1, h2, ext_false_o2_symm, ext_false_pt_symm]
      by_cases hx : x = 0
      · subst hx
        dsimp only [invB]
        rw [if_pos rfl, h2, h1, ext_true_o2_apply_o2, ext_true_pt_apply, phi_zero]
      · dsimp only [invB]
        rw [if_neg hx]
        have hq : F ⟨.pt x⟩ ≠ ⟨.origin2⟩ := fun heq => by
          have := F.toEquiv.injective (heq.trans h2.symm)
          cases congrArg Copy.val this
        cases hq_eq : F ⟨.pt x⟩ with
        | mk v =>
          cases v with
          | origin2 => exact (hq hq_eq).elim
          | pt z => rw [ext_true_o2_apply_pt, ext_true_pt_apply]
    have hinv : g ∘ h = id := by
      funext x
      dsimp only [g, h, Function.comp_apply, id_eq]
      rw [h2, h2_symm, ext_false_o2_symm]
      have hp : invB false x ≠ ⟨.pt 0⟩ := by
        dsimp only [invB]
        split_ifs with hx <;> simp [hx]
      have hq : F (invB false x) ≠ ⟨.pt 0⟩ := fun heq =>
        hp (F.toEquiv.injective (heq.trans h1.symm))
      rw [ext_true_o2_left_inv hq, F.symm_apply_apply, ext_false_o2_invB]
    exact impossible_comp hf hg hf0 hh hinv
  · -- Case 2: F ⟨.pt 0⟩ = ⟨.origin2⟩ and F ⟨.origin2⟩ = ⟨.pt 0⟩
    have h1_symm : F.symm ⟨.origin2⟩ = ⟨.pt 0⟩ := by
      rw [← h1]
      exact F.symm_apply_apply _
    let f : E → E :=
      extChartAt SmoothModel (F ⟨.origin2⟩) ∘ F ∘
        (extChartAt SmoothModel (⟨.origin2⟩ : Copy false)).symm
    let h : E → E :=
      extChartAt SmoothModel (F ⟨.pt 0⟩) ∘ F ∘ (extChartAt SmoothModel (⟨.pt 0⟩ : Copy false)).symm
    let g : E → E :=
      extChartAt SmoothModel (F.symm ⟨.origin2⟩) ∘ F.symm ∘
        (extChartAt SmoothModel (⟨.origin2⟩ : Copy true)).symm
    have hf : DifferentiableAt ℝ f 0 := by
      have := diffAt_of_contMDiffAt (F.contMDiffAt (x := (⟨.origin2⟩ : Copy false)))
      rwa [ext_false_o2_apply_o2] at this
    have hg : DifferentiableAt ℝ g 0 := by
      have := diffAt_of_contMDiffAt (F.symm.contMDiffAt (x := (⟨.origin2⟩ : Copy true)))
      rwa [ext_true_o2_apply_o2] at this
    have hf0 : f 0 = 0 := by
      dsimp only [f, Function.comp_apply]
      rw [ext_false_o2_symm]
      dsimp only [invB]
      rw [if_pos rfl, h2, ext_true_pt_apply]
    have hh : h = phi ∘ f := by
      funext x
      dsimp only [h, f, Function.comp_apply]
      rw [h1, h2, ext_false_pt_symm, ext_false_o2_symm]
      by_cases hx : x = 0
      · subst hx
        dsimp only [invB]
        rw [if_pos rfl, h1, h2, ext_true_o2_apply_o2, ext_true_pt_apply, phi_zero]
      · dsimp only [invB]
        rw [if_neg hx]
        have hq : F ⟨.pt x⟩ ≠ ⟨.origin2⟩ := fun heq => by
          have := F.toEquiv.injective (heq.trans h1.symm)
          exact hx (TwoOrigin.pt.inj (congrArg Copy.val this))
        cases hq_eq : F ⟨.pt x⟩ with
        | mk v =>
          cases v with
          | origin2 => exact (hq hq_eq).elim
          | pt z => rw [ext_true_o2_apply_pt, ext_true_pt_apply]
    have hinv : g ∘ h = id := by
      funext x
      dsimp only [g, h, Function.comp_apply, id_eq]
      rw [h1, h1_symm, ext_false_pt_symm]
      have hq : F ⟨.pt x⟩ ≠ ⟨.pt 0⟩ := fun heq => by
        have := F.toEquiv.injective (heq.trans h2.symm)
        cases congrArg Copy.val this
      rw [ext_true_o2_left_inv hq, F.symm_apply_apply, ext_false_pt_apply]
    exact impossible_comp hf hg hf0 hh hinv
  · exact hne (h1.trans h2.symm)

theorem h1_proof : OMA.R_mo_110985_R2.H1 :=
  ⟨Copy false, copyTop false, copyChartedSpace false (Homeomorph.refl E) rfl,
   Copy true, copyTop true, copyChartedSpace true phiHomeo phi_zero,
   manifold_false, manifold_true, ⟨copyHomeo⟩, no_diffeo⟩

end OMA.P_mo_110985_R2_H1

theorem OMA.solution : OMA.R_mo_110985_R2.H1 :=
  OMA.P_mo_110985_R2_H1.h1_proof
