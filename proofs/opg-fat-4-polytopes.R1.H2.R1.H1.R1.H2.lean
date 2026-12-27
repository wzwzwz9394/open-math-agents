import OMAReductions.R_opg_fat_4_polytopes_R1_H2_R1_H1_R1
import Mathlib

namespace Fat4H2

open OMA.S_opg_fat_4_polytopes
open scoped BigOperators RealInnerProductSpace Classical

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ### Part 1: Elementary Convex Geometry Helpers -/

private lemma exposed_eq_convexHull_inter {n : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin n))} {F : Set (EuclideanSpace ℝ (Fin n))}
    (hF : IsExposed ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) F)
    (hne : F.Nonempty) :
    F = convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin n))) ∩ F) := by
  have hconvP : Convex ℝ (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n)))) :=
    convex_convexHull ℝ _
  have hconvF : Convex ℝ F := hF.convex hconvP
  have hcoe : ((S.filter (fun x => x ∈ F) : Finset (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = (S : Set (EuclideanSpace ℝ (Fin n))) ∩ F := by
    ext x; simp
  rw [← hcoe]
  apply Set.Subset.antisymm
  · intro x hxF
    obtain ⟨l, hl⟩ := hF hne
    have hxP : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) := hF.subset hxF
    have hmax : ∀ y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))), l y ≤ l x := by
      have hx' : x ∈ {z | z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ∧
          ∀ y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))), l y ≤ l z} := by
        rwa [← hl]
      exact hx'.2
    rw [Finset.mem_convexHull'] at hxP ⊢
    obtain ⟨w, hw0, hw1, hsum⟩ := hxP
    have hzero : ∀ y ∈ S, y ∉ F → w y = 0 := by
      intro y hyS hyF
      have hyP : y ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) :=
        subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) hyS
      have hlt : l y < l x := by
        rcases lt_or_eq_of_le (hmax y hyP) with h | h
        · exact h
        · exfalso
          apply hyF
          rw [hl]
          exact ⟨hyP, fun z hz => (hmax z hz).trans_eq h.symm⟩
      have hsum0 : ∑ z ∈ S, w z * (l x - l z) = 0 := by
        have hlx : l x = ∑ z ∈ S, w z * l z := by
          rw [← hsum, map_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [map_smul, smul_eq_mul]
        have h1 : ∑ z ∈ S, w z * (l x - l z) =
            (∑ z ∈ S, w z) * l x - ∑ z ∈ S, w z * l z := by
          simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [h1, hw1, one_mul, hlx, sub_self]
      have hnn : ∀ z ∈ S, 0 ≤ w z * (l x - l z) := fun z hz =>
        mul_nonneg (hw0 z hz) (sub_nonneg.mpr (hmax z (subset_convexHull ℝ _ hz)))
      have hy0 : w y * (l x - l y) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 y hyS
      exact (mul_eq_zero.mp hy0).resolve_right (sub_ne_zero.mpr (ne_of_gt hlt))
    refine ⟨w, fun y hy => hw0 y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
    · rw [← hw1]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun y hyS hnot => ?_
      exact hzero y hyS (fun hyF => hnot (Finset.mem_filter.mpr ⟨hyS, hyF⟩))
    · rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ S) fun y hyS hnot => ?_
      rw [hzero y hyS (fun hyF => hnot (Finset.mem_filter.mpr ⟨hyS, hyF⟩)), zero_smul]
  · rw [hcoe]
    exact convexHull_min Set.inter_subset_right hconvF

private lemma isExposed_of_subset {n : ℕ} {P H R : Set (EuclideanSpace ℝ (Fin n))}
    (hHsub : H ⊆ P) (hRsub : R ⊆ H) (hRne : R.Nonempty) (hR : IsExposed ℝ P R) :
    IsExposed ℝ H R := by
  intro _
  obtain ⟨l, hl⟩ := hR hRne
  refine ⟨l, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hxR
    have hx' : x ∈ {z | z ∈ P ∧ ∀ y ∈ P, l y ≤ l z} := by rwa [← hl]
    exact ⟨hRsub hxR, fun y hyH => hx'.2 y (hHsub hyH)⟩
  · rintro ⟨hxH, hmaxH⟩
    obtain ⟨r, hrR⟩ := hRne
    have hr' : r ∈ {z | z ∈ P ∧ ∀ y ∈ P, l y ≤ l z} := by rwa [← hl]
    have hlrx : l r ≤ l x := hmaxH r (hRsub hrR)
    rw [hl]
    exact ⟨hHsub hxH, fun y hyP => (hr'.2 y hyP).trans hlrx⟩

private lemma convex_interior_nonempty_of_affineSpan_eq_top {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) (hspan : affineSpan ℝ C = ⊤) :
    (interior C).Nonempty := by
  have hCne : C.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) :=
      AffineSubspace.mem_top ℝ _ _
    rw [← hspan, (affineSpan_eq_bot ℝ).mpr hemp] at h0
    exact h0
  obtain ⟨p₀, hp₀⟩ := hCne
  let T : Set (EuclideanSpace ℝ (Fin n)) := (fun x => x - p₀) '' C
  have hT_span : Submodule.span ℝ T = ⊤ := by
    have hvtop : vectorSpan ℝ C = ⊤ := by
      rw [← direction_affineSpan, hspan]; simp
    apply top_le_iff.mp
    rw [← hvtop, show vectorSpan ℝ C = Submodule.span ℝ (C -ᵥ C) from rfl, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x - y ∈ Submodule.span ℝ T
    rw [show x - y = (x - p₀) - (y - p₀) by abel]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      (Submodule.subset_span ⟨y, hy, rfl⟩)
  obtain ⟨b, hbT, hb_span, hlin⟩ := exists_linearIndependent ℝ T
  let B0 : Module.Basis b ℝ (EuclideanSpace ℝ (Fin n)) :=
    Module.Basis.mk hlin (by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span, hT_span])
  have hfin_b : Finite b := Module.Finite.finite_basis B0
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by
    rw [← Module.finrank_eq_card_basis B0, finrank_euclideanSpace_fin]
  let B : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    B0.reindex (Fintype.equivFinOfCardEq hcard)
  have hB_mem : ∀ i : Fin n, p₀ + B i ∈ C := by
    intro i
    have hBi_in_b : B i ∈ b := by
      dsimp only [B]
      rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
      exact ((Fintype.equivFinOfCardEq hcard).symm i).2
    obtain ⟨q, hqC, hqeq⟩ := hbT hBi_in_b
    dsimp only at hqeq
    have : p₀ + B i = q := by rw [← hqeq]; exact add_sub_cancel p₀ q
    rwa [this]
  let U : Set (Fin n → ℝ) := {c | (∀ i, 0 < c i) ∧ ∑ i, c i < 1}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {c : Fin n → ℝ | ∀ i, 0 < c i} := by
      have : {c : Fin n → ℝ | ∀ i, 0 < c i} = ⋂ i : Fin n, {c : Fin n → ℝ | 0 < c i} := by
        ext c; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    have h2 : IsOpen {c : Fin n → ℝ | ∑ i, c i < 1} :=
      isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  let c₀ : Fin n → ℝ := fun _ => 1 / ((n : ℝ) + 1)
  have hc₀_mem : c₀ ∈ U := by
    refine ⟨fun _ => by positivity, ?_⟩
    simp only [c₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [mul_one_div, div_lt_one hpos]
    linarith
  let f : (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    (B.equivFun.symm.toContinuousLinearEquiv.toHomeomorph).trans (Homeomorph.addLeft p₀)
  have hf_sub : f '' U ⊆ C := by
    rintro _ ⟨c, hcU, rfl⟩
    change p₀ + B.equivFun.symm c ∈ C
    rw [Module.Basis.equivFun_symm_apply]
    let w : Option (Fin n) → ℝ := fun o => match o with
      | none => 1 - ∑ i, c i
      | some i => c i
    let pts : Option (Fin n) → EuclideanSpace ℝ (Fin n) := fun o => match o with
      | none => p₀
      | some i => p₀ + B i
    have hmem := hC.sum_mem (t := Finset.univ) (w := w) (z := pts)
      (fun o _ => by cases o with | none => linarith [hcU.2] | some i => exact le_of_lt (hcU.1 i))
      (by rw [Fintype.sum_option]; simp [w])
      (fun o _ => by cases o with | none => exact hp₀ | some i => exact hB_mem i)
    have heq : ∑ o : Option (Fin n), w o • pts o = p₀ + ∑ i, c i • B i := by
      rw [Fintype.sum_option]
      simp only [w, pts, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
      rw [← add_assoc, ← add_smul]
      simp
    rwa [← heq]
  have hopen_img : IsOpen (f '' U) := f.isOpen_image.mpr hU_open
  exact ⟨f c₀, mem_interior.mpr ⟨f '' U, hf_sub, hopen_img, ⟨c₀, hc₀_mem, rfl⟩⟩⟩

private lemma combo_mem_interior_of_mem_of_mem_interior {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC : Convex ℝ C)
    {p q : EuclideanSpace ℝ (Fin n)} (hp : p ∈ C) (hq : q ∈ interior C)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • p + t • q ∈ interior C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq ⊢
  obtain ⟨r, hr_pos, hr_sub⟩ := hq
  refine ⟨t * r, mul_pos ht0 hr_pos, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let z : EuclideanSpace ℝ (Fin n) := q + t⁻¹ • (y - ((1 - t) • p + t • q))
  have hz_ball : z ∈ Metric.ball q r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hzq : z - q = t⁻¹ • (y - ((1 - t) • p + t • q)) := by simp [z]
    rw [hzq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt ht0))]
    calc t⁻¹ * ‖y - ((1 - t) • p + t • q)‖
        < t⁻¹ * (t * r) := mul_lt_mul_of_pos_left hy (inv_pos.mpr ht0)
      _ = r := by field_simp [ne_of_gt ht0]
  have hzC : z ∈ C := hr_sub hz_ball
  have hy_eq : (1 - t) • p + t • z = y := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
    abel
  rw [← hy_eq]
  exact hC hp hzC (a := 1 - t) (b := t) (by linarith) (le_of_lt ht0) (by ring)

private lemma triangle_interior_mem {p a b : E2}
    (hp : p ∉ affineSpan ℝ ({a, b} : Set E2)) (hab : a ≠ b)
    {lam mu : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (hmu0 : 0 < mu) (hmu1 : mu < 1) :
    (1 - mu) • p + mu • ((1 - lam) • a + lam • b) ∈
      interior (convexHull ℝ ({p, a, b} : Set E2)) := by
  let vecs : Fin 2 → E2 := ![a - p, b - p]
  have hlin : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two] at hg
    simp only [vecs, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    by_cases hsum : g 0 + g 1 = 0
    · have hg1 : g 1 = -g 0 := by linarith
      have hcomb : g 0 • (a - b) = 0 := by
        have : g 0 • (a - p) + (-g 0) • (b - p) = g 0 • (a - b) := by module
        rwa [hg1, this] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hcomb).resolve_right (sub_ne_zero.mpr hab)
      intro i; fin_cases i
      · exact hg0
      · change g 1 = 0; linarith
    · exfalso
      apply hp
      let s : ℝ := g 1 / (g 0 + g 1)
      have hp_eq : p = AffineMap.lineMap a b s := by
        rw [AffineMap.lineMap_apply_module]
        have h1 : (g 0 + g 1) • p = g 0 • a + g 1 • b := by
          have : g 0 • (a - p) + g 1 • (b - p) = (g 0 • a + g 1 • b) - (g 0 + g 1) • p := by module
          rw [this] at hg
          exact (sub_eq_zero.mp hg).symm
        have h2 : p = (g 0 / (g 0 + g 1)) • a + (g 1 / (g 0 + g 1)) • b := by
          have := congrArg (fun x => (g 0 + g 1)⁻¹ • x) h1
          simp only [smul_smul, inv_mul_cancel₀ hsum, one_smul, smul_add] at this
          simpa only [div_eq_inv_mul] using this
        have h1s : 1 - s = g 0 / (g 0 + g 1) := by
          dsimp only [s]; field_simp [hsum]; ring
        rw [h1s, h2]
      rw [hp_eq]
      exact AffineMap.lineMap_mem s
        (subset_affineSpan ℝ _ (Set.mem_insert a _))
        (subset_affineSpan ℝ _ (Set.mem_insert_of_mem a (Set.mem_singleton b)))
  let B : Module.Basis (Fin 2) ℝ E2 :=
    basisOfLinearIndependentOfCardEqFinrank hlin (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let U : Set (Fin 2 → ℝ) := {c | 0 < c 0 ∧ 0 < c 1 ∧ c 0 + c 1 < 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const))
  let f : (Fin 2 → ℝ) ≃ₜ E2 :=
    (B.equivFun.symm.toContinuousLinearEquiv.toHomeomorph).trans (Homeomorph.addLeft p)
  have hf_apply : ∀ c : Fin 2 → ℝ, f c = p + c 0 • (a - p) + c 1 • (b - p) := by
    intro c
    change p + B.equivFun.symm c = _
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    simp only [B, coe_basisOfLinearIndependentOfCardEqFinrank, vecs,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  have hf_sub : f '' U ⊆ convexHull ℝ ({p, a, b} : Set E2) := by
    rintro _ ⟨c, ⟨hc0, hc1, hcsum⟩, rfl⟩
    rw [hf_apply]
    have hconv := convex_convexHull ℝ ({p, a, b} : Set E2)
    have hp_m : p ∈ convexHull ℝ ({p, a, b} : Set E2) :=
      subset_convexHull ℝ _ (by simp)
    have ha_m : a ∈ convexHull ℝ ({p, a, b} : Set E2) :=
      subset_convexHull ℝ _ (by simp)
    have hb_m : b ∈ convexHull ℝ ({p, a, b} : Set E2) :=
      subset_convexHull ℝ _ (by simp)
    let t : ℝ := c 0 + c 1
    have ht_pos : 0 < t := by linarith
    have hq_m : (c 0 / t) • a + (c 1 / t) • b ∈ convexHull ℝ ({p, a, b} : Set E2) :=
      hconv ha_m hb_m (a := c 0 / t) (b := c 1 / t)
        (div_nonneg (le_of_lt hc0) (le_of_lt ht_pos))
        (div_nonneg (le_of_lt hc1) (le_of_lt ht_pos))
        (by dsimp only [t]; field_simp [ne_of_gt ht_pos])
    have hfinal := hconv hp_m hq_m (a := 1 - t) (b := t) (by linarith) (le_of_lt ht_pos) (by ring)
    have heq : (1 - t) • p + t • ((c 0 / t) • a + (c 1 / t) • b) =
        p + c 0 • (a - p) + c 1 • (b - p) := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt ht_pos),
        mul_div_cancel₀ _ (ne_of_gt ht_pos)]
      dsimp only [t]
      module
    rwa [← heq]
  let c : Fin 2 → ℝ := ![mu * (1 - lam), mu * lam]
  have hcU : c ∈ U := by
    refine ⟨mul_pos hmu0 (by linarith), mul_pos hmu0 hlam0, ?_⟩
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  have hfc : f c = (1 - mu) • p + mu • ((1 - lam) • a + lam • b) := by
    rw [hf_apply]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one]
    module
  rw [← hfc]
  exact mem_interior.mpr ⟨f '' U, hf_sub, f.isOpen_image.mpr hU_open, ⟨c, hcU, rfl⟩⟩

/-! ### Part 2: Generic Directions via Finite Root Avoidance -/

private lemma exists_inner_ne_zero_3d (A : Finset E3) (hA : ∀ a ∈ A, a ≠ 0) :
    ∃ d : E3, d ≠ 0 ∧ ∀ a ∈ A, ⟪a, d⟫ ≠ 0 := by
  let γ : ℝ → E3 := fun t => WithLp.toLp 2 ![1, t, t ^ 2]
  have hγ_inner : ∀ (a : E3) (t : ℝ), ⟪a, γ t⟫ = a 0 + a 1 * t + a 2 * t ^ 2 := by
    intro a t
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [γ]
    ring
  have hfin_bad : ∀ a ∈ A, {t : ℝ | ⟪a, γ t⟫ = 0}.Finite := by
    intro a ha
    have ha0 : a ≠ 0 := hA a ha
    let p : Polynomial ℝ :=
      Polynomial.C (a 0) + Polynomial.C (a 1) * Polynomial.X +
        Polynomial.C (a 2) * Polynomial.X ^ 2
    have hp_ne : p ≠ 0 := by
      intro hp0
      apply ha0
      ext i
      fin_cases i
      · have h := congrArg (fun q : Polynomial ℝ => q.coeff 0) hp0
        simp [p] at h; exact h
      · have h := congrArg (fun q : Polynomial ℝ => q.coeff 1) hp0
        simp [p] at h; exact h
      · have h := congrArg (fun q : Polynomial ℝ => q.coeff 2) hp0
        simp [p] at h; exact h
    refine (p.roots.toFinset.finite_toSet).subset fun t ht => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne,
      Polynomial.IsRoot.def]
    simp only [Set.mem_ofPred_eq, hγ_inner] at ht
    simpa [p] using ht
  have hunion_fin : (⋃ a ∈ A, {t : ℝ | ⟪a, γ t⟫ = 0}).Finite :=
    A.finite_toSet.biUnion hfin_bad
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hunion_fin).nonempty
  refine ⟨γ t, ?_, fun a ha hzero => ht.2 (Set.mem_biUnion ha hzero)⟩
  intro h0
  have := congrArg (fun v : E3 => v 0) h0
  simp [γ] at this

private lemma exists_inner_ne_zero_2d (A : Finset E2) (hA : ∀ a ∈ A, a ≠ 0) :
    ∃ u : E2, u ≠ 0 ∧ ∀ a ∈ A, ⟪a, u⟫ ≠ 0 := by
  let γ : ℝ → E2 := fun t => WithLp.toLp 2 ![1, t]
  have hγ_inner : ∀ (a : E2) (t : ℝ), ⟪a, γ t⟫ = a 0 + a 1 * t := by
    intro a t
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [γ]
    ring
  have hfin_bad : ∀ a ∈ A, {t : ℝ | ⟪a, γ t⟫ = 0}.Finite := by
    intro a ha
    have ha0 : a ≠ 0 := hA a ha
    by_cases h1 : a 1 = 0
    · have h0 : a 0 ≠ 0 := by
        intro h0
        apply ha0
        ext i; fin_cases i <;> assumption
      have hemp : {t : ℝ | ⟪a, γ t⟫ = 0} = ∅ := by
        ext t; simp [hγ_inner, h1, h0]
      rw [hemp]; exact Set.finite_empty
    · refine (Set.finite_singleton (-a 0 / a 1)).subset fun t ht => ?_
      simp only [Set.mem_ofPred_eq, hγ_inner] at ht
      simp only [Set.mem_singleton_iff]
      field_simp [h1]
      linarith
  have hunion_fin : (⋃ a ∈ A, {t : ℝ | ⟪a, γ t⟫ = 0}).Finite :=
    A.finite_toSet.biUnion hfin_bad
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff hunion_fin).nonempty
  refine ⟨γ t, ?_, fun a ha hzero => ht.2 (Set.mem_biUnion ha hzero)⟩
  intro h0
  have := congrArg (fun v : E2 => v 0) h0
  simp [γ] at this

/-! ### Part 3: Projection and Geometric Lemmas in 3D -/

private lemma disj_same_sign_facets
    {Q R₁ R₂ : Set E3} {d n₁ n₂ : E3} {c₁ c₂ : ℝ} {π : E3 →L[ℝ] E2}
    (hR₁sub : R₁ ⊆ Q) (hR₂sub : R₂ ⊆ Q)
    (hn₁_le : ∀ x ∈ Q, ⟪n₁, x⟫ ≤ c₁) (hn₁_iff : ∀ x ∈ Q, x ∈ R₁ ↔ ⟪n₁, x⟫ = c₁)
    (hn₂_le : ∀ x ∈ Q, ⟪n₂, x⟫ ≤ c₂) (hn₂_iff : ∀ x ∈ Q, x ∈ R₂ ↔ ⟪n₂, x⟫ = c₂)
    (hπ_ker : ∀ x : E3, π x = 0 ↔ ∃ t : ℝ, x = t • d)
    (hπ_inner : ∀ m : E3, ⟪m, d⟫ = 0 →
      ∃ m' : E2, (m ≠ 0 → m' ≠ 0) ∧ ∀ x : E3, ⟪m', π x⟫ = ⟪m, x⟫)
    (hd₁ : ⟪n₁, d⟫ ≠ 0) (hd₂ : ⟪n₂, d⟫ ≠ 0)
    (hne : R₁ ≠ R₂) (hsign : 0 < ⟪n₁, d⟫ * ⟪n₂, d⟫) :
    Disjoint (interior (π '' R₁)) (interior (π '' R₂)) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hlift : ∀ z ∈ π '' R₁ ∩ π '' R₂, ∃ x ∈ R₁ ∩ R₂, π x = z := by
    rintro z ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂eq⟩⟩
    have hker : π (x₂ - x₁) = 0 := by rw [map_sub, hx₂eq, sub_self]
    obtain ⟨t, ht⟩ := (hπ_ker _).mp hker
    have h1 : t * ⟪n₁, d⟫ ≤ 0 := by
      have hle := hn₁_le x₂ (hR₂sub hx₂)
      have heq := (hn₁_iff x₁ (hR₁sub hx₁)).mp hx₁
      have : ⟪n₁, x₂ - x₁⟫ ≤ 0 := by rw [inner_sub_right]; linarith
      rwa [ht, inner_smul_right] at this
    have h2 : (-t) * ⟪n₂, d⟫ ≤ 0 := by
      have hle := hn₂_le x₁ (hR₁sub hx₁)
      have heq := (hn₂_iff x₂ (hR₂sub hx₂)).mp hx₂
      have : ⟪n₂, x₁ - x₂⟫ ≤ 0 := by rw [inner_sub_right]; linarith
      have hneg : x₁ - x₂ = (-t) • d := by rw [neg_smul, ← ht]; abel
      rwa [hneg, inner_smul_right] at this
    have ht0 : t = 0 := by
      rcases lt_or_gt_of_ne hd₁ with hlt₁ | hgt₁
      · have hlt₂ : ⟪n₂, d⟫ < 0 := by nlinarith
        have : 0 ≤ t := by nlinarith
        have : t ≤ 0 := by nlinarith
        linarith
      · have hgt₂ : 0 < ⟪n₂, d⟫ := by nlinarith
        have : t ≤ 0 := by nlinarith
        have : 0 ≤ t := by nlinarith
        linarith
    rw [ht0, zero_smul] at ht
    have hx_eq : x₂ = x₁ := sub_eq_zero.mp ht
    exact ⟨x₁, ⟨hx₁, hx_eq ▸ hx₂⟩, rfl⟩
  let U : Set E2 := interior (π '' R₁) ∩ interior (π '' R₂)
  have hU_open : IsOpen U := isOpen_interior.inter isOpen_interior
  have hyU : y ∈ U := ⟨hy₁, hy₂⟩
  have hU_sub : U ⊆ π '' R₁ ∩ π '' R₂ :=
    Set.inter_subset_inter interior_subset interior_subset
  obtain ⟨x₀, hx₀, hx₀y⟩ := hlift y (hU_sub hyU)
  let m : E3 := ⟪n₂, d⟫ • n₁ - ⟪n₁, d⟫ • n₂
  have hmd : ⟪m, d⟫ = 0 := by
    simp only [m, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    ring
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    apply hne
    let α : ℝ := ⟪n₁, d⟫ / ⟪n₂, d⟫
    have hα_pos : 0 < α := by
      dsimp only [α]
      rcases lt_or_gt_of_ne hd₂ with hlt | hgt
      · exact div_pos_of_neg_of_neg (by nlinarith) hlt
      · exact div_pos (by nlinarith) hgt
    have hn_eq : n₁ = α • n₂ := by
      have h1 : ⟪n₂, d⟫ • n₁ = ⟪n₁, d⟫ • n₂ := sub_eq_zero.mp hm0
      have := congrArg (fun v => (⟪n₂, d⟫)⁻¹ • v) h1
      simp only [smul_smul, inv_mul_cancel₀ hd₂, one_smul] at this
      simpa only [α, div_eq_inv_mul] using this
    have hc_eq : c₁ = α * c₂ := by
      have h1 := (hn₁_iff x₀ (hR₁sub hx₀.1)).mp hx₀.1
      have h2 := (hn₂_iff x₀ (hR₂sub hx₀.2)).mp hx₀.2
      rw [← h1, hn_eq, inner_smul_left, RCLike.conj_to_real, h2]
    ext x
    by_cases hxQ : x ∈ Q
    · rw [hn₁_iff x hxQ, hn₂_iff x hxQ, hn_eq, hc_eq, inner_smul_left, RCLike.conj_to_real]
      exact mul_right_inj' (ne_of_gt hα_pos)
    · exact ⟨fun h => absurd (hR₁sub h) hxQ, fun h => absurd (hR₂sub h) hxQ⟩
  obtain ⟨m', hm'_ne0, hm'_eq⟩ := hπ_inner m hmd
  have hm'_nz : m' ≠ 0 := hm'_ne0 hm_ne0
  have hU_orth : ∀ z ∈ U, ⟪m', z - y⟫ = 0 := by
    intro z hzU
    obtain ⟨x, hx, hxz⟩ := hlift z (hU_sub hzU)
    rw [← hxz, ← hx₀y, ← map_sub, hm'_eq]
    have hx1 := (hn₁_iff x (hR₁sub hx.1)).mp hx.1
    have hx2 := (hn₂_iff x (hR₂sub hx.2)).mp hx.2
    have h01 := (hn₁_iff x₀ (hR₁sub hx₀.1)).mp hx₀.1
    have h02 := (hn₂_iff x₀ (hR₂sub hx₀.2)).mp hx₀.2
    simp only [m, inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_sub_right]
    rw [hx1, h01, hx2, h02]; ring
  rw [Metric.isOpen_iff] at hU_open
  obtain ⟨r, hr_pos, hr_sub⟩ := hU_open y hyU
  have hm'_norm_pos : 0 < ‖m'‖ := norm_pos_iff.mpr hm'_nz
  let z : E2 := y + (r / (2 * ‖m'‖)) • m'
  have hzU : z ∈ U := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hzy : z - y = (r / (2 * ‖m'‖)) • m' := by simp [z]
    rw [hzy, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : r / (2 * ‖m'‖) * ‖m'‖ = r / 2 := by field_simp [ne_of_gt hm'_norm_pos]
    rw [this]; linarith
  have hzero := hU_orth z hzU
  have hzy : z - y = (r / (2 * ‖m'‖)) • m' := by simp [z]
  rw [hzy, inner_smul_right, real_inner_self_eq_norm_sq] at hzero
  have hpos : 0 < r / (2 * ‖m'‖) * ‖m'‖ ^ 2 := by positivity
  linarith

private lemma exclusive_upper_lower_at_interior
    {Q R₁ R₂ : Set E3} {d n₁ n₂ v : E3} {c₁ c₂ : ℝ} {π : E3 →L[ℝ] E2}
    (hQ_conv : Convex ℝ Q) (hQ_span : affineSpan ℝ Q = ⊤)
    (hd_ne0 : d ≠ 0) (hπ_ker : ∀ x : E3, π x = 0 ↔ ∃ t : ℝ, x = t • d) (hπ_d : π d = 0)
    (hn₁_le : ∀ x ∈ Q, ⟪n₁, x⟫ ≤ c₁) (hn₁_iff : ∀ x ∈ Q, x ∈ R₁ ↔ ⟪n₁, x⟫ = c₁)
    (hn₂_le : ∀ x ∈ Q, ⟪n₂, x⟫ ≤ c₂) (hn₂_iff : ∀ x ∈ Q, x ∈ R₂ ↔ ⟪n₂, x⟫ = c₂)
    (hvQ : v ∈ Q) (hv_int : π v ∈ interior (π '' Q))
    (hpos₁ : 0 < ⟪n₁, d⟫) (hneg₂ : ⟪n₂, d⟫ < 0)
    (hv₁ : v ∈ R₁) (hv₂ : v ∈ R₂) : False := by
  have hfiber : ∀ x ∈ Q, π x = π v → x = v := by
    intro x hxQ hπx
    have hker : π (x - v) = 0 := by rw [map_sub, hπx, sub_self]
    obtain ⟨t, ht⟩ := (hπ_ker _).mp hker
    have h1 : t * ⟪n₁, d⟫ ≤ 0 := by
      have hle := hn₁_le x hxQ
      have heq := (hn₁_iff v hvQ).mp hv₁
      have : ⟪n₁, x - v⟫ ≤ 0 := by rw [inner_sub_right]; linarith
      rwa [ht, inner_smul_right] at this
    have h2 : t * ⟪n₂, d⟫ ≤ 0 := by
      have hle := hn₂_le x hxQ
      have heq := (hn₂_iff v hvQ).mp hv₂
      have : ⟪n₂, x - v⟫ ≤ 0 := by rw [inner_sub_right]; linarith
      rwa [ht, inner_smul_right] at this
    have ht0 : t = 0 := by nlinarith
    rw [ht0, zero_smul] at ht
    exact sub_eq_zero.mp ht
  obtain ⟨x₀, hx₀_int⟩ := convex_interior_nonempty_of_affineSpan_eq_top hQ_conv hQ_span
  have hx₀Q : x₀ ∈ Q := interior_subset hx₀_int
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀_int hv_int
  obtain ⟨r, hr_pos, hr_sub⟩ := hx₀_int
  obtain ⟨s, hs_pos, hs_sub⟩ := hv_int
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne0
  let δ : ℝ := r / (2 * ‖d‖)
  have hδ_pos : 0 < δ := by positivity
  have hx₀d_Q : x₀ + δ • d ∈ Q := by
    apply hr_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x₀ + δ • d - x₀ = δ • d := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
    have : δ * ‖d‖ = r / 2 := by dsimp only [δ]; field_simp [ne_of_gt hd_norm_pos]
    rw [this]; linarith
  let lam : ℝ := s / (2 * (‖π v - π x₀‖ + 1))
  have hlam_pos : 0 < lam := by positivity
  have hw_mem : π v + lam • (π v - π x₀) ∈ π '' Q := by
    apply hs_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : π v + lam • (π v - π x₀) - π v = lam • (π v - π x₀) := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hlam_pos)]
    have hden : (0 : ℝ) < ‖π v - π x₀‖ + 1 := by positivity
    calc lam * ‖π v - π x₀‖
        < lam * (‖π v - π x₀‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hlam_pos
      _ = s / 2 := by dsimp only [lam]; field_simp [ne_of_gt hden]
      _ < s := by linarith
  obtain ⟨z, hzQ, hz_eq⟩ := hw_mem
  let α : ℝ := lam / (1 + lam)
  let β : ℝ := 1 / (1 + lam)
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  have hαβ : α + β = 1 := by
    dsimp only [α, β]; field_simp [show 1 + lam ≠ 0 by positivity]; ring
  have h1α : 1 - α = β := by linarith
  let p₁ : E3 := α • x₀ + β • z
  let p₂ : E3 := α • (x₀ + δ • d) + β • z
  have hp₁Q : p₁ ∈ Q := hQ_conv hx₀Q hzQ (a := α) (b := β) (le_of_lt hα0) (le_of_lt hβ0) hαβ
  have hp₂Q : p₂ ∈ Q := hQ_conv hx₀d_Q hzQ (a := α) (b := β) (le_of_lt hα0) (le_of_lt hβ0) hαβ
  have hπp₁ : π p₁ = π v := by
    simp only [p₁, map_add, map_smul, hz_eq]
    have hA : α - β * lam = 0 := by
      dsimp only [α, β]; field_simp [show 1 + lam ≠ 0 by positivity]; ring
    have hB : β + β * lam = 1 := by
      dsimp only [β]; field_simp [show 1 + lam ≠ 0 by positivity]
    calc α • π x₀ + β • (π v + lam • (π v - π x₀))
        = (α - β * lam) • π x₀ + (β + β * lam) • π v := by module
      _ = π v := by rw [hA, hB, zero_smul, one_smul, zero_add]
  have hπp₂ : π p₂ = π v := by
    have hdiff : p₂ = p₁ + (α * δ) • d := by
      dsimp only [p₁, p₂]; module
    rw [hdiff, map_add, map_smul, hπ_d, smul_zero, add_zero, hπp₁]
  have hp₁v : p₁ = v := hfiber p₁ hp₁Q hπp₁
  have hp₂v : p₂ = v := hfiber p₂ hp₂Q hπp₂
  have hzero : (α * δ) • d = 0 := by
    have : p₂ - p₁ = (α * δ) • d := by dsimp only [p₁, p₂]; module
    rw [← this, hp₁v, hp₂v, sub_self]
  exact hd_ne0 ((smul_eq_zero.mp hzero).resolve_left (ne_of_gt (mul_pos hα0 hδ_pos)))

private lemma exists_hit_of_facet
    {V : Finset E3} {R : Set E3} {d nR : E3} {cR : ℝ} {π : E3 →L[ℝ] E2} {u_perp u : E2}
    (hR_exp : IsExposed ℝ (convexHull ℝ (V : Set E3)) R)
    (hR_ne : R.Nonempty)
    (hR_dim : Module.finrank ℝ (affineSpan ℝ R).direction = 2)
    (hn_iff : ∀ x ∈ convexHull ℝ (V : Set E3), x ∈ R ↔ ⟪nR, x⟫ = cR)
    (hnd : ⟪nR, d⟫ ≠ 0)
    (hπ_ker : ∀ x : E3, π x = 0 ↔ ∃ t : ℝ, x = t • d)
    (hu_sep : ∀ v₁ ∈ V, ∀ v₂ ∈ V, π v₁ ≠ π v₂ → ⟪u_perp, π v₁ - π v₂⟫ ≠ 0)
    (hu_orth : ∀ z : E2, ⟪u_perp, z⟫ = 0 → ∃ t : ℝ, z = t • u) :
    ∃ v ∈ V, ∃ s : Bool, v ∈ R ∧
      ∃ ε : ℝ, 0 < ε ∧ π v + (if s then ε else -ε) • u ∈ interior (π '' R) := by
  let V_R : Finset E3 := V.filter (fun x => x ∈ R)
  have hV_R_coe : (V_R : Set E3) = (V : Set E3) ∩ R := by ext x; simp [V_R]
  have hR_hull : R = convexHull ℝ (V_R : Set E3) := by
    rw [hV_R_coe]; exact exposed_eq_convexHull_inter hR_exp hR_ne
  let P_R : Finset E2 := V_R.image π
  have hπR_hull : π '' R = convexHull ℝ (P_R : Set E2) := by
    have h1 := LinearMap.image_convexHull π.toLinearMap (V_R : Set E3)
    change π '' convexHull ℝ (V_R : Set E3) = convexHull ℝ (π '' (V_R : Set E3)) at h1
    rw [hR_hull, h1]
    congr 1
    ext y; simp [P_R]
  have hP_R_span : affineSpan ℝ (P_R : Set E2) = ⊤ := by
    have hvec_eq : vectorSpan ℝ (π '' R) = Submodule.map π.toLinearMap (vectorSpan ℝ R) := by
      rw [show vectorSpan ℝ (π '' R) = Submodule.span ℝ ((π '' R) -ᵥ (π '' R)) from rfl,
        show vectorSpan ℝ R = Submodule.span ℝ (R -ᵥ R) from rfl, Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_vsub, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
        exact ⟨x₁ - x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, map_sub π x₁ x₂⟩
      · rintro ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
        exact ⟨π x₁, ⟨x₁, hx₁, rfl⟩, π x₂, ⟨x₂, hx₂, rfl⟩, (map_sub π x₁ x₂).symm⟩
    have hker_inf : LinearMap.ker π.toLinearMap ⊓ vectorSpan ℝ R = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hx_ker, hx_vec⟩
      rw [Submodule.mem_bot]
      obtain ⟨t, ht⟩ := (hπ_ker x).mp hx_ker
      have hvec_orth : vectorSpan ℝ R ≤ (Submodule.span ℝ {nR})ᗮ := by
        rw [show vectorSpan ℝ R = Submodule.span ℝ (R -ᵥ R) from rfl, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        change a - b ∈ (Submodule.span ℝ {nR})ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        have ha' := (hn_iff a (hR_exp.subset ha)).mp ha
        have hb' := (hn_iff b (hR_exp.subset hb)).mp hb
        rw [inner_sub_right, ha', hb', sub_self]
      have hinner0 : ⟪nR, x⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hvec_orth hx_vec)
      rw [ht, inner_smul_right] at hinner0
      have ht0 : t = 0 := (mul_eq_zero.mp hinner0).resolve_right hnd
      rw [ht, ht0, zero_smul]
    have hdim_πR : Module.finrank ℝ (vectorSpan ℝ (π '' R)) = 2 := by
      rw [hvec_eq]
      have hinj : Function.Injective (π.toLinearMap.domRestrict (vectorSpan ℝ R)) := by
        apply LinearMap.ker_eq_bot.mp
        rw [eq_bot_iff]
        rintro ⟨x, hx⟩ h0
        change π x = 0 at h0
        have : x ∈ LinearMap.ker π.toLinearMap ⊓ vectorSpan ℝ R := ⟨h0, hx⟩
        rw [hker_inf, Submodule.mem_bot] at this
        exact Subtype.ext this
      have hrange : LinearMap.range (π.toLinearMap.domRestrict (vectorSpan ℝ R)) =
          Submodule.map π.toLinearMap (vectorSpan ℝ R) := by
        ext y; simp
      rw [← hrange, LinearMap.finrank_range_of_inj hinj, ← direction_affineSpan, hR_dim]
    have hvec_top : vectorSpan ℝ (π '' R) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hdim_πR, finrank_euclideanSpace_fin])
    have hπR_top : affineSpan ℝ (π '' R) = ⊤ := by
      obtain ⟨r₀, hr₀⟩ := hR_ne
      refine eq_top_iff.mpr fun y _ => ?_
      have hmem : y - π r₀ ∈ (affineSpan ℝ (π '' R)).direction := by
        rw [direction_affineSpan, hvec_top]; trivial
      have hv := AffineSubspace.vadd_mem_of_mem_direction hmem
        (subset_affineSpan ℝ _ ⟨r₀, hr₀, rfl⟩)
      simpa only [vadd_eq_add, sub_add_cancel] using hv
    apply top_le_iff.mp
    rw [← hπR_top, hπR_hull]
    exact affineSpan_le.mpr (convexHull_min (subset_affineSpan ℝ _)
      (affineSpan ℝ (P_R : Set E2)).convex)
  have hP_R_ne : P_R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : E2) ∈ (⊤ : AffineSubspace ℝ E2) := AffineSubspace.mem_top ℝ _ _
    rw [← hP_R_span, hemp, Finset.coe_empty, (affineSpan_eq_bot ℝ).mpr rfl] at h0
    exact h0
  let φ : E2 → ℝ := fun y => ⟪u_perp, y⟫
  have hφ_strict : ∀ x ∈ P_R, ∀ y ∈ P_R, x ≠ y → φ x ≠ φ y := by
    intro x hx y hy hxy hEq
    obtain ⟨vx, hvx, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨vy, hvy, rfl⟩ := Finset.mem_image.mp hy
    have hne0 := hu_sep vx (Finset.mem_filter.mp hvx).1 vy (Finset.mem_filter.mp hvy).1 hxy
    rw [inner_sub_right] at hne0
    exact hne0 (sub_eq_zero.mpr hEq)
  obtain ⟨a, ha_mem, ha_min⟩ := P_R.exists_min_image φ hP_R_ne
  obtain ⟨b, hb_mem, hb_max⟩ := P_R.exists_max_image φ hP_R_ne
  have hab : a ≠ b := by
    intro heq
    have hsub : (P_R : Set E2) ⊆ {a} := by
      intro y hy
      simp only [Set.mem_singleton_iff]
      have h1 : φ a ≤ φ y := ha_min y hy
      have h2 : φ y ≤ φ b := hb_max y hy
      rw [← heq] at h2
      by_contra hya
      exact hφ_strict y hy a ha_mem hya (by linarith)
    have hle : vectorSpan ℝ (P_R : Set E2) ≤ vectorSpan ℝ ({a} : Set E2) :=
      vectorSpan_mono ℝ hsub
    have htop : vectorSpan ℝ (P_R : Set E2) = ⊤ := by
      rw [← direction_affineSpan, hP_R_span]; simp
    have h0 : Module.finrank ℝ (⊤ : Submodule ℝ E2) ≤ 0 := by
      rw [← htop]
      calc Module.finrank ℝ (vectorSpan ℝ (P_R : Set E2))
          ≤ Module.finrank ℝ (vectorSpan ℝ ({a} : Set E2)) := Submodule.finrank_mono hle
        _ = 0 := by rw [vectorSpan_singleton, finrank_bot]
    rw [finrank_top, finrank_euclideanSpace_fin] at h0
    omega
  have hexists_p : ∃ p ∈ P_R, p ∉ affineSpan ℝ ({a, b} : Set E2) := by
    by_contra hall
    push Not at hall
    have hle : affineSpan ℝ (P_R : Set E2) ≤ affineSpan ℝ ({a, b} : Set E2) :=
      affineSpan_le.mpr hall
    rw [hP_R_span] at hle
    have hdir_top : (affineSpan ℝ ({a, b} : Set E2)).direction = ⊤ :=
      top_le_iff.mp (by
        have := AffineSubspace.direction_le hle
        simpa using this)
    have hdir_le : vectorSpan ℝ ({a, b} : Set E2) ≤ Submodule.span ℝ {b - a} := by
      rw [show vectorSpan ℝ ({a, b} : Set E2) =
        Submodule.span ℝ (({a, b} : Set E2) -ᵥ ({a, b} : Set E2)) from rfl, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
      · simp
      · change a - b ∈ _
        rw [show a - b = -(b - a) by abel]
        exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
      · exact Submodule.subset_span (Set.mem_singleton _)
      · simp
    have hspan_le1 : Module.finrank ℝ (Submodule.span ℝ {b - a}) ≤ 1 := by
      by_cases hba : b - a = 0
      · rw [hba, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · exact le_of_eq (finrank_span_singleton hba)
    have h2 : 2 ≤ 1 := by
      calc 2 = Module.finrank ℝ (⊤ : Submodule ℝ E2) := by
            rw [finrank_top, finrank_euclideanSpace_fin]
        _ = Module.finrank ℝ (vectorSpan ℝ ({a, b} : Set E2)) := by
            rw [← direction_affineSpan, hdir_top]
        _ ≤ Module.finrank ℝ (Submodule.span ℝ {b - a}) := Submodule.finrank_mono hdir_le
        _ ≤ 1 := hspan_le1
    omega
  obtain ⟨p, hp_mem, hp_notline⟩ := hexists_p
  obtain ⟨v, hv_VR, rfl⟩ := Finset.mem_image.mp hp_mem
  have hvV : v ∈ V := (Finset.mem_filter.mp hv_VR).1
  have hvR : v ∈ R := (Finset.mem_filter.mp hv_VR).2
  have hpa : π v ≠ a := fun h => hp_notline (h ▸ subset_affineSpan ℝ _ (by simp))
  have hpb : π v ≠ b := fun h => hp_notline (h ▸ subset_affineSpan ℝ _ (by simp))
  have hlt_ap : φ a < φ (π v) :=
    lt_of_le_of_ne (ha_min _ hp_mem) (hφ_strict a ha_mem (π v) hp_mem hpa.symm)
  have hlt_pb : φ (π v) < φ b :=
    lt_of_le_of_ne (hb_max _ hp_mem) (hφ_strict (π v) hp_mem b hb_mem hpb)
  let lam : ℝ := (φ (π v) - φ a) / (φ b - φ a)
  have hlam0 : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let w : E2 := (1 - lam) • a + lam • b
  have hw_orth : ⟪u_perp, w - π v⟫ = 0 := by
    rw [inner_sub_right]
    simp only [w, inner_add_right, inner_smul_right]
    change (1 - lam) * φ a + lam * φ b - φ (π v) = 0
    dsimp only [lam]
    field_simp [show φ b - φ a ≠ 0 by linarith]
    ring
  obtain ⟨t, ht⟩ := hu_orth (w - π v) hw_orth
  have ht_ne0 : t ≠ 0 := by
    intro ht0
    rw [ht0, zero_smul] at ht
    have hpw : π v = w := (sub_eq_zero.mp ht).symm
    apply hp_notline
    rw [hpw]
    have hw_line : w = AffineMap.lineMap a b lam := by
      rw [AffineMap.lineMap_apply_module]
    rw [hw_line]
    exact AffineMap.lineMap_mem lam
      (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
  have htri := triangle_interior_mem hp_notline hab hlam0 hlam1
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
  have htri_sub : convexHull ℝ ({π v, a, b} : Set E2) ⊆ π '' R := by
    rw [hπR_hull]
    refine convexHull_mono ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hp_mem
    · exact ha_mem
    · exact hb_mem
  have hmid_int : π v + (t / 2) • u ∈ interior (π '' R) := by
    have hmid_eq : (1 - (1 / 2 : ℝ)) • π v + (1 / 2 : ℝ) • ((1 - lam) • a + lam • b) =
        π v + (t / 2) • u := by
      have hw_eq : (1 - lam) • a + lam • b = π v + t • u := by
        change w = _; rw [← ht]; abel
      rw [hw_eq]
      module
    rw [← hmid_eq]
    exact interior_mono htri_sub htri
  let s : Bool := decide (0 < t)
  let ε : ℝ := |t| / 2
  have hε_pos : 0 < ε := by positivity
  refine ⟨v, hvV, s, hvR, ε, hε_pos, ?_⟩
  have hcoeff : (if s then ε else -ε) = t / 2 := by
    dsimp only [s, ε]
    rcases lt_or_gt_of_ne ht_ne0 with hlt | hgt
    · simp [not_lt.mpr (le_of_lt hlt), abs_of_neg hlt]; ring
    · simp [hgt, abs_of_pos hgt]
  rwa [hcoeff]

/-! ### Part 4: 3D Polytope Facet-Vertex Bound `|ℱ| ≤ 2 * |V|` -/

private theorem facets_le_two_mul_vertices_3d (V : Finset E3)
    (hspan : affineSpan ℝ (V : Set E3) = ⊤) :
    {R : Set E3 | IsExposed ℝ (convexHull ℝ (V : Set E3)) R ∧ R.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ R).direction = 2}.ncard ≤ 2 * V.card := by
  let Q : Set E3 := convexHull ℝ (V : Set E3)
  let ℱ : Set (Set E3) :=
    {R : Set E3 | IsExposed ℝ Q R ∧ R.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ R).direction = 2}
  have hQ_conv : Convex ℝ Q := convex_convexHull ℝ _
  have hQ_span : affineSpan ℝ Q = ⊤ :=
    top_le_iff.mp (hspan ▸ affineSpan_mono ℝ (subset_convexHull ℝ (V : Set E3)))
  have hℱ_fin : ℱ.Finite := by
    let φ : Set E3 → Finset E3 := fun R => V.filter (fun x => x ∈ R)
    have hinj : Set.InjOn φ ℱ := by
      intro R₁ hR₁ R₂ hR₂ heq
      have h1 := exposed_eq_convexHull_inter hR₁.1 hR₁.2.1
      have h2 := exposed_eq_convexHull_inter hR₂.1 hR₂.2.1
      have hcoe : ∀ R : Set E3, ((φ R : Finset E3) : Set E3) = (V : Set E3) ∩ R := fun R => by
        ext x; simp [φ]
      rw [h1, h2, ← hcoe R₁, ← hcoe R₂, heq]
    refine Set.Finite.of_finite_image ?_ hinj
    exact V.powerset.finite_toSet.subset fun _ ⟨R, _, hR⟩ => by
      rw [← hR, Finset.mem_coe, Finset.mem_powerset]
      exact Finset.filter_subset _ V
  let Ffin : Finset (Set E3) := hℱ_fin.toFinset
  have hFfin_mem : ∀ R, R ∈ Ffin ↔ R ∈ ℱ := fun R => hℱ_fin.mem_toFinset
  have hFfin_card : ℱ.ncard = Ffin.card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext R; exact (hFfin_mem R).symm
  rw [hFfin_card]
  have hexists_nc : ∀ R ∈ Ffin, ∃ nc : E3 × ℝ, nc.1 ≠ 0 ∧
      (∀ x ∈ Q, ⟪nc.1, x⟫ ≤ nc.2) ∧ (∀ x ∈ Q, x ∈ R ↔ ⟪nc.1, x⟫ = nc.2) := by
    intro R hR
    have hRℱ := (hFfin_mem R).mp hR
    obtain ⟨l, hl⟩ := hRℱ.1 hRℱ.2.1
    obtain ⟨r₀, hr₀⟩ := hRℱ.2.1
    let n : E3 := (InnerProductSpace.toDual ℝ E3).symm l
    have hl_eq : ∀ x : E3, l x = ⟪n, x⟫ := fun x =>
      (congrArg (fun f : StrongDual ℝ E3 => f x)
        ((InnerProductSpace.toDual ℝ E3).apply_symm_apply l)).symm
    have hr₀' : r₀ ∈ {z | z ∈ Q ∧ ∀ y ∈ Q, l y ≤ l z} := by rwa [← hl]
    refine ⟨(n, ⟪n, r₀⟫), ?_, ?_, ?_⟩
    · intro hn0
      dsimp only at hn0
      have hRQ : R = Q := by
        ext x; rw [hl]; simp [Q, hl_eq, hn0]
      have htop : affineSpan ℝ R = ⊤ := hRQ ▸ hQ_span
      have h3 : Module.finrank ℝ (affineSpan ℝ R).direction = 3 := by
        rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
      have h2 := hRℱ.2.2
      omega
    · intro x hxQ
      simpa [hl_eq] using hr₀'.2 x hxQ
    · intro x hxQ
      rw [hl]
      simp only [Set.mem_ofPred_eq, hxQ, true_and, hl_eq]
      constructor
      · intro hmax
        exact le_antisymm (by simpa [hl_eq] using hr₀'.2 x hxQ) (hmax r₀ hr₀'.1)
      · intro heq y hyQ
        exact (by simpa [hl_eq] using hr₀'.2 y hyQ : ⟪n, y⟫ ≤ ⟪n, r₀⟫).trans_eq heq.symm
  let nOf : Set E3 → E3 := fun R => if h : R ∈ Ffin then (hexists_nc R h).choose.1 else 0
  let cOf : Set E3 → ℝ := fun R => if h : R ∈ Ffin then (hexists_nc R h).choose.2 else 0
  have hn_ne0 : ∀ R ∈ Ffin, nOf R ≠ 0 := fun R h => by
    simp only [nOf, dif_pos h]; exact (hexists_nc R h).choose_spec.1
  have hn_le : ∀ R ∈ Ffin, ∀ x ∈ Q, ⟪nOf R, x⟫ ≤ cOf R := fun R h => by
    simp only [nOf, cOf, dif_pos h]; exact (hexists_nc R h).choose_spec.2.1
  have hn_iff : ∀ R ∈ Ffin, ∀ x ∈ Q, x ∈ R ↔ ⟪nOf R, x⟫ = cOf R := fun R h => by
    simp only [nOf, cOf, dif_pos h]; exact (hexists_nc R h).choose_spec.2.2
  let normals : Finset E3 := Ffin.image nOf
  have hnormals_ne0 : ∀ a ∈ normals, a ≠ 0 := by
    intro a ha
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp ha
    exact hn_ne0 R hR
  obtain ⟨d, hd_ne0, hd_trans⟩ := exists_inner_ne_zero_3d normals hnormals_ne0
  have hd_facet : ∀ R ∈ Ffin, ⟪nOf R, d⟫ ≠ 0 := fun R hR =>
    hd_trans (nOf R) (Finset.mem_image_of_mem nOf hR)
  let K : Submodule ℝ E3 := (Submodule.span ℝ {d})ᗮ
  have hK_dim : Module.finrank ℝ K = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {d})
    rw [finrank_span_singleton hd_ne0, finrank_euclideanSpace_fin] at hsum
    dsimp only [K]
    omega
  let bK : OrthonormalBasis (Fin 2) ℝ K :=
    (stdOrthonormalBasis ℝ K).reindex (finCongr hK_dim)
  let ψ₂ : K ≃ₗᵢ[ℝ] E2 := bK.repr
  let π : E3 →L[ℝ] E2 :=
    ψ₂.toContinuousLinearEquiv.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  have hπ_ker : ∀ x : E3, π x = 0 ↔ ∃ t : ℝ, x = t • d := by
    intro x
    change ψ₂ (K.orthogonalProjectionOnto x) = 0 ↔ _
    rw [LinearIsometryEquiv.map_eq_zero_iff, Submodule.orthogonalProjectionOnto_eq_zero_iff]
    have hKorth : Kᗮ = Submodule.span ℝ {d} :=
      Submodule.orthogonal_orthogonal (Submodule.span ℝ {d})
    rw [hKorth, Submodule.mem_span_singleton]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
  have hπ_d : π d = 0 := (hπ_ker d).mpr ⟨1, (one_smul ℝ d).symm⟩
  have hπ_inner : ∀ m : E3, ⟪m, d⟫ = 0 →
      ∃ m' : E2, (m ≠ 0 → m' ≠ 0) ∧ ∀ x : E3, ⟪m', π x⟫ = ⟪m, x⟫ := by
    intro m hmd
    have hmK : m ∈ K := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact hmd
    refine ⟨ψ₂ ⟨m, hmK⟩, ?_, ?_⟩
    · intro hm0 h0
      have : (⟨m, hmK⟩ : K) = 0 := ψ₂.map_eq_zero_iff.mp h0
      exact hm0 (congrArg Subtype.val this)
    · intro x
      change ⟪ψ₂ ⟨m, hmK⟩, ψ₂ (K.orthogonalProjectionOnto x)⟫ = ⟪m, x⟫
      rw [ψ₂.inner_map_map]
      change ⟪m, (K.orthogonalProjectionOnto x : E3)⟫ = ⟪m, x⟫
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hmK]
  let diffs : Finset E2 := ((V ×ˢ V).image (fun p => π p.1 - π p.2)).filter (· ≠ 0)
  have hdiffs_ne0 : ∀ w ∈ diffs, w ≠ 0 := fun w hw => (Finset.mem_filter.mp hw).2
  obtain ⟨u_perp, hu_perp_ne0, hu_perp_sep⟩ := exists_inner_ne_zero_2d diffs hdiffs_ne0
  have hu_sep : ∀ v₁ ∈ V, ∀ v₂ ∈ V, π v₁ ≠ π v₂ → ⟪u_perp, π v₁ - π v₂⟫ ≠ 0 := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [real_inner_comm]
    exact hu_perp_sep (π v₁ - π v₂) (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(v₁, v₂), Finset.mem_product.mpr ⟨hv₁, hv₂⟩, rfl⟩,
        sub_ne_zero.mpr hne⟩)
  let u : E2 := WithLp.toLp 2 ![-u_perp 1, u_perp 0]
  have hu_orth_coord : ∀ z : E2, ⟪u_perp, z⟫ = 0 → ∃ t : ℝ, z = t • u := by
    intro z hz
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at hz
    simp only [star_trivial] at hz
    have hden_pos : 0 < u_perp 0 ^ 2 + u_perp 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have h0 : u_perp 0 = 0 := by nlinarith
      have h1 : u_perp 1 = 0 := by nlinarith
      apply hu_perp_ne0
      ext i; fin_cases i <;> assumption
    let t : ℝ := (u_perp 0 * z 1 - u_perp 1 * z 0) / (u_perp 0 ^ 2 + u_perp 1 ^ 2)
    refine ⟨t, ?_⟩
    ext i; fin_cases i
    · change z 0 = t * (-u_perp 1)
      dsimp only [t]; field_simp [ne_of_gt hden_pos]; linear_combination u_perp 0 * hz
    · change z 1 = t * (u_perp 0)
      dsimp only [t]; field_simp [ne_of_gt hden_pos]; linear_combination u_perp 1 * hz
  let Hits : Set E3 → E3 → Bool → Prop := fun R v s =>
    v ∈ R ∧ ∃ ε : ℝ, 0 < ε ∧ π v + (if s then ε else -ε) • u ∈ interior (π '' R)
  have hbound1 : ∀ R ∈ Ffin,
      1 ≤ ((V ×ˢ (Finset.univ : Finset Bool)).filter (fun p => Hits R p.1 p.2)).card := by
    intro R hR
    have hRℱ := (hFfin_mem R).mp hR
    obtain ⟨v, hvV, s, hhit⟩ := exists_hit_of_facet hRℱ.1 hRℱ.2.1 hRℱ.2.2
      (hn_iff R hR) (hd_facet R hR) hπ_ker hu_sep hu_orth_coord
    exact Finset.card_pos.mpr ⟨(v, s), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hvV, Finset.mem_univ s⟩, hhit⟩⟩
  have hbound2 : ∀ v ∈ V,
      ((Ffin ×ˢ (Finset.univ : Finset Bool)).filter (fun p => Hits p.1 v p.2)).card ≤ 2 := by
    intro v hvV
    let H_v : Finset (Set E3 × Bool) :=
      (Ffin ×ˢ (Finset.univ : Finset Bool)).filter (fun p => Hits p.1 v p.2)
    let tag : Set E3 × Bool → Bool × Bool := fun p => (decide (0 < ⟪nOf p.1, d⟫), p.2)
    have htag_inj : Set.InjOn tag (H_v : Set (Set E3 × Bool)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' := Finset.mem_filter.mp hp₁
      have hp₂' := Finset.mem_filter.mp hp₂
      have hR₁ : p₁.1 ∈ Ffin := (Finset.mem_product.mp hp₁'.1).1
      have hR₂ : p₂.1 ∈ Ffin := (Finset.mem_product.mp hp₂'.1).1
      have hs_eq : p₁.2 = p₂.2 := congrArg (fun q : Bool × Bool => q.2) heq
      have hσ_eq : decide (0 < ⟪nOf p₁.1, d⟫) = decide (0 < ⟪nOf p₂.1, d⟫) :=
        congrArg (fun q : Bool × Bool => q.1) heq
      have hsame_sign : 0 < ⟪nOf p₁.1, d⟫ * ⟪nOf p₂.1, d⟫ := by
        rcases lt_or_gt_of_ne (hd_facet p₁.1 hR₁) with hlt₁ | hgt₁
        · have hnot : ¬ (0 < ⟪nOf p₂.1, d⟫) := by
            intro hgt₂
            have : decide (0 < ⟪nOf p₁.1, d⟫) = false := decide_eq_false (not_lt.mpr (le_of_lt hlt₁))
            have : decide (0 < ⟪nOf p₂.1, d⟫) = true := decide_eq_true hgt₂
            simp_all
          have hlt₂ : ⟪nOf p₂.1, d⟫ < 0 := lt_of_le_of_ne (not_lt.mp hnot) (hd_facet p₂.1 hR₂)
          exact mul_pos_of_neg_of_neg hlt₁ hlt₂
        · have hgt₂ : 0 < ⟪nOf p₂.1, d⟫ := by
            have : decide (0 < ⟪nOf p₁.1, d⟫) = true := decide_eq_true hgt₁
            rw [this] at hσ_eq
            exact of_decide_eq_true hσ_eq.symm
          exact mul_pos hgt₁ hgt₂
      have hR_eq : p₁.1 = p₂.1 := by
        by_contra hne
        obtain ⟨hv₁, ε₁, hε₁, hq₁⟩ := hp₁'.2
        obtain ⟨hv₂, ε₂, hε₂, hq₂⟩ := hp₂'.2
        rw [← hs_eq] at hq₂
        let dir : E2 := if p₁.2 then u else -u
        have hq₁' : π v + ε₁ • dir ∈ interior (π '' p₁.1) := by
          dsimp only [dir]; split_ifs at hq₁ ⊢ <;> simpa [neg_smul, smul_neg] using hq₁
        have hq₂' : π v + ε₂ • dir ∈ interior (π '' p₂.1) := by
          dsimp only [dir]; split_ifs at hq₂ ⊢ <;> simpa [neg_smul, smul_neg] using hq₂
        let ε : ℝ := min ε₁ ε₂ / 2
        have hε_pos : 0 < ε := by positivity
        have hε_lt₁ : ε < ε₁ := by
          dsimp only [ε]; have : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _; linarith
        have hε_lt₂ : ε < ε₂ := by
          dsimp only [ε]; have : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _; linarith
        have hconv₁ : Convex ℝ (π '' p₁.1) :=
          (((hFfin_mem p₁.1).mp hR₁).1.convex hQ_conv).linear_image π.toLinearMap
        have hconv₂ : Convex ℝ (π '' p₂.1) :=
          (((hFfin_mem p₂.1).mp hR₂).1.convex hQ_conv).linear_image π.toLinearMap
        have hm₁ : π v + ε • dir ∈ interior (π '' p₁.1) := by
          have hcomb := combo_mem_interior_of_mem_of_mem_interior hconv₁
            ⟨v, hv₁, rfl⟩ hq₁' (div_pos hε_pos hε₁) ((div_lt_one hε₁).mpr hε_lt₁)
          have heq' : (1 - ε / ε₁) • π v + (ε / ε₁) • (π v + ε₁ • dir) = π v + ε • dir := by
            rw [smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hε₁)]; module
          rwa [heq'] at hcomb
        have hm₂ : π v + ε • dir ∈ interior (π '' p₂.1) := by
          have hcomb := combo_mem_interior_of_mem_of_mem_interior hconv₂
            ⟨v, hv₂, rfl⟩ hq₂' (div_pos hε_pos hε₂) ((div_lt_one hε₂).mpr hε_lt₂)
          have heq' : (1 - ε / ε₂) • π v + (ε / ε₂) • (π v + ε₂ • dir) = π v + ε • dir := by
            rw [smul_add, smul_smul, div_mul_cancel₀ _ (ne_of_gt hε₂)]; module
          rwa [heq'] at hcomb
        have hdisj := disj_same_sign_facets
          ((hFfin_mem p₁.1).mp hR₁).1.subset ((hFfin_mem p₂.1).mp hR₂).1.subset
          (hn_le p₁.1 hR₁) (hn_iff p₁.1 hR₁) (hn_le p₂.1 hR₂) (hn_iff p₂.1 hR₂)
          hπ_ker hπ_inner (hd_facet p₁.1 hR₁) (hd_facet p₂.1 hR₂) hne hsame_sign
        exact Set.disjoint_left.mp hdisj hm₁ hm₂
      exact Prod.ext hR_eq hs_eq
    have hcard_eq : H_v.card = (H_v.image tag).card :=
      (Finset.card_image_of_injOn htag_inj).symm
    rw [hcard_eq]
    by_cases hv_int : π v ∈ interior (π '' Q)
    · have hsame_fst : ∀ a ∈ H_v.image tag, ∀ b ∈ H_v.image tag, a.1 = b.1 := by
        intro a ha b hb
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hb
        have hp₁' := Finset.mem_filter.mp hp₁
        have hp₂' := Finset.mem_filter.mp hp₂
        have hR₁ : p₁.1 ∈ Ffin := (Finset.mem_product.mp hp₁'.1).1
        have hR₂ : p₂.1 ∈ Ffin := (Finset.mem_product.mp hp₂'.1).1
        by_contra hne
        rcases lt_or_gt_of_ne (hd_facet p₁.1 hR₁) with hlt₁ | hgt₁
        · have hgt₂ : 0 < ⟪nOf p₂.1, d⟫ := by
            have : decide (0 < ⟪nOf p₁.1, d⟫) = false := decide_eq_false (not_lt.mpr (le_of_lt hlt₁))
            have h2 : decide (0 < ⟪nOf p₂.1, d⟫) = true := by
              cases h : decide (0 < ⟪nOf p₂.1, d⟫)
              · exact absurd (by simp [tag, this, h]) hne
              · rfl
            exact of_decide_eq_true h2
          exact exclusive_upper_lower_at_interior hQ_conv hQ_span hd_ne0 hπ_ker hπ_d
            (hn_le p₂.1 hR₂) (hn_iff p₂.1 hR₂) (hn_le p₁.1 hR₁) (hn_iff p₁.1 hR₁)
            (subset_convexHull ℝ (V : Set E3) hvV) hv_int hgt₂ hlt₁ hp₂'.2.1 hp₁'.2.1
        · have hlt₂ : ⟪nOf p₂.1, d⟫ < 0 := by
            have : decide (0 < ⟪nOf p₁.1, d⟫) = true := decide_eq_true hgt₁
            have h2 : decide (0 < ⟪nOf p₂.1, d⟫) = false := by
              cases h : decide (0 < ⟪nOf p₂.1, d⟫)
              · rfl
              · exact absurd (by simp [tag, this, h]) hne
            exact lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h2)) (hd_facet p₂.1 hR₂)
          exact exclusive_upper_lower_at_interior hQ_conv hQ_span hd_ne0 hπ_ker hπ_d
            (hn_le p₁.1 hR₁) (hn_iff p₁.1 hR₁) (hn_le p₂.1 hR₂) (hn_iff p₂.1 hR₂)
            (subset_convexHull ℝ (V : Set E3) hvV) hv_int hgt₁ hlt₂ hp₁'.2.1 hp₂'.2.1
      rcases (H_v.image tag).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
      · rw [hemp]; simp
      · have hsub : H_v.image tag ⊆ {(x.1, true), (x.1, false)} := by
          intro a ha
          have hf := hsame_fst a ha x hx
          cases h2 : a.2 <;> simp [Prod.ext_iff, hf, h2]
        calc (H_v.image tag).card
            ≤ ({(x.1, true), (x.1, false)} : Finset (Bool × Bool)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
    · have hπQ_conv : Convex ℝ (π '' Q) := hQ_conv.linear_image π.toLinearMap
      obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hπQ_conv.interior isOpen_interior hv_int
      have hsame_snd : ∀ a ∈ H_v.image tag, ∀ b ∈ H_v.image tag, a.2 = b.2 := by
        intro a ha b hb
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hb
        have hp₁' := Finset.mem_filter.mp hp₁
        have hp₂' := Finset.mem_filter.mp hp₂
        have hR₁ : p₁.1 ∈ Ffin := (Finset.mem_product.mp hp₁'.1).1
        have hR₂ : p₂.1 ∈ Ffin := (Finset.mem_product.mp hp₂'.1).1
        have hsub₁ : interior (π '' p₁.1) ⊆ interior (π '' Q) :=
          interior_mono (Set.image_mono ((hFfin_mem p₁.1).mp hR₁).1.subset)
        have hsub₂ : interior (π '' p₂.1) ⊆ interior (π '' Q) :=
          interior_mono (Set.image_mono ((hFfin_mem p₂.1).mp hR₂).1.subset)
        obtain ⟨_, ε₁, hε₁, hq₁⟩ := hp₁'.2
        obtain ⟨_, ε₂, hε₂, hq₂⟩ := hp₂'.2
        have h1 := hf _ (hsub₁ hq₁)
        have h2 := hf _ (hsub₂ hq₂)
        rw [map_add, map_smul, smul_eq_mul] at h1 h2
        change p₁.2 = p₂.2
        cases hp1 : p₁.2 <;> cases hp2 : p₂.2
        · rfl
        · exfalso; rw [hp1] at h1; rw [hp2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          simp only [↓reduceIte] at h2; nlinarith
        · exfalso; rw [hp1] at h1; rw [hp2] at h2; simp only [Bool.false_eq_true, ↓reduceIte] at h2
          simp only [↓reduceIte] at h1; nlinarith
        · rfl
      rcases (H_v.image tag).eq_empty_or_nonempty with hemp | ⟨x, hx⟩
      · rw [hemp]; simp
      · have hsub : H_v.image tag ⊆ {(true, x.2), (false, x.2)} := by
          intro a ha
          have hs := hsame_snd a ha x hx
          cases h1 : a.1 <;> simp [Prod.ext_iff, hs, h1]
        calc (H_v.image tag).card
            ≤ ({(true, x.2), (false, x.2)} : Finset (Bool × Bool)).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
  have hdouble :
      (∑ R ∈ Ffin, ((V ×ˢ (Finset.univ : Finset Bool)).filter (fun p => Hits R p.1 p.2)).card) =
      ∑ v ∈ V, ((Ffin ×ˢ (Finset.univ : Finset Bool)).filter (fun p => Hits p.1 v p.2)).card := by
    simp only [Finset.card_filter, Finset.sum_product]
    exact Finset.sum_comm
  calc Ffin.card
      = ∑ _R ∈ Ffin, 1 := by simp
    _ ≤ ∑ R ∈ Ffin, ((V ×ˢ (Finset.univ : Finset Bool)).filter (fun p => Hits R p.1 p.2)).card :=
        Finset.sum_le_sum hbound1
    _ = ∑ v ∈ V, ((Ffin ×ˢ (Finset.univ : Finset Bool)).filter (fun p => Hits p.1 v p.2)).card :=
        hdouble
    _ ≤ ∑ _v ∈ V, 2 := Finset.sum_le_sum hbound2
    _ = 2 * V.card := by simp [mul_comm]

/-! ### Part 5: Reduction from a 4D Facet `H` to the 3D Bound -/

private theorem facet_ridge_bound_4d (S : Finset E4) (H : Set E4)
    (hH_exp : IsExposed ℝ (convexHull ℝ (S : Set E4)) H)
    (hH_ne : H.Nonempty)
    (hH_dim : Module.finrank ℝ (affineSpan ℝ H).direction = 3) :
    {R : Set E4 | (IsExposed ℝ (convexHull ℝ (S : Set E4)) R ∧ R.Nonempty ∧
        Module.finrank ℝ (affineSpan ℝ R).direction = 2) ∧ R ⊆ H}.ncard ≤
      2 * (S.filter fun v => v ∈ H).card := by
  let P : Set E4 := convexHull ℝ (S : Set E4)
  let S_H : Finset E4 := S.filter (fun v => v ∈ H)
  have hS_H_coe : (S_H : Set E4) = (S : Set E4) ∩ H := by ext x; simp [S_H]
  have hH_hull : H = convexHull ℝ (S_H : Set E4) := by
    rw [hS_H_coe]; exact exposed_eq_convexHull_inter hH_exp hH_ne
  obtain ⟨p₀, hp₀⟩ := hH_ne
  let W : Submodule ℝ E4 := (affineSpan ℝ H).direction
  have hW_dim : Module.finrank ℝ W = 3 := hH_dim
  let ψ : W ≃ₗ[ℝ] E3 := LinearEquiv.ofFinrankEq W E3 (by rw [hW_dim, finrank_euclideanSpace_fin])
  let pLin : E4 →ₗ[ℝ] E3 := ψ.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  let fwd : E4 → E3 := fun x => pLin (x - p₀)
  let bwd : E3 → E4 := fun y => p₀ + (ψ.symm y : E4)
  have hfwd_bwd : ∀ y : E3, fwd (bwd y) = y := by
    intro y
    change ψ (W.orthogonalProjectionOnto ((p₀ + (ψ.symm y : E4)) - p₀)) = y
    rw [add_sub_cancel_left, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact ψ.apply_symm_apply y
  have hbwd_fwd : ∀ x ∈ affineSpan ℝ H, bwd (fwd x) = x := by
    intro x hx
    have hxW : x - p₀ ∈ W :=
      AffineSubspace.vsub_mem_direction hx (subset_affineSpan ℝ H hp₀)
    change p₀ + (ψ.symm (ψ (W.orthogonalProjectionOnto (x - p₀))) : E4) = x
    have hproj : W.orthogonalProjectionOnto (x - p₀) = ⟨x - p₀, hxW⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - p₀, hxW⟩
    rw [hproj, ψ.symm_apply_apply]
    exact add_sub_cancel p₀ x
  let fAff : E4 →ᵃ[ℝ] E3 := {
    toFun := fwd
    linear := pLin
    map_vadd' := fun x v => by
      change pLin ((v + x) - p₀) = pLin v + pLin (x - p₀)
      rw [show (v + x) - p₀ = v + (x - p₀) by abel, map_add]
  }
  have hfAff_eq : ∀ x, fAff x = fwd x := fun _ => rfl
  let V : Finset E3 := S_H.image fwd
  have hV_card : V.card ≤ S_H.card := Finset.card_image_le
  let Q : Set E3 := convexHull ℝ (V : Set E3)
  have hQ_eq : Q = fwd '' H := by
    dsimp only [Q]
    rw [hH_hull]
    have : fwd '' convexHull ℝ (S_H : Set E4) = fAff '' convexHull ℝ (S_H : Set E4) := rfl
    rw [this, AffineMap.image_convexHull]
    congr 1
    ext y; simp [V, hfAff_eq]
  have hV_span : affineSpan ℝ (V : Set E3) = ⊤ := by
    have hS_H_span : affineSpan ℝ (S_H : Set E4) = affineSpan ℝ H := by
      apply le_antisymm
      · exact affineSpan_mono ℝ (by rw [hS_H_coe]; exact Set.inter_subset_right)
      · rw [hH_hull]
        exact affineSpan_le.mpr (convexHull_min (subset_affineSpan ℝ _)
          (affineSpan ℝ (S_H : Set E4)).convex)
    refine eq_top_iff.mpr fun y _ => ?_
    have hbwd_mem : bwd y ∈ affineSpan ℝ H := by
      have : (ψ.symm y : E4) +ᵥ p₀ ∈ affineSpan ℝ H :=
        AffineSubspace.vadd_mem_of_mem_direction (ψ.symm y).2 (subset_affineSpan ℝ H hp₀)
      simpa only [bwd, vadd_eq_add, add_comm] using this
    rw [← hS_H_span] at hbwd_mem
    have hy_in : fAff (bwd y) ∈ AffineSubspace.map fAff (affineSpan ℝ (S_H : Set E4)) :=
      AffineSubspace.mem_map.mpr ⟨bwd y, hbwd_mem, rfl⟩
    rw [AffineSubspace.map_span, hfAff_eq, hfwd_bwd] at hy_in
    have hcoe_eq : fAff '' (S_H : Set E4) = (V : Set E3) := by
      ext z; simp [V, hfAff_eq]
    rwa [hcoe_eq] at hy_in
  let ℱ : Set (Set E3) :=
    {R : Set E3 | IsExposed ℝ Q R ∧ R.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ R).direction = 2}
  let ℛ : Set (Set E4) :=
    {R : Set E4 | (IsExposed ℝ P R ∧ R.Nonempty ∧
      Module.finrank ℝ (affineSpan ℝ R).direction = 2) ∧ R ⊆ H}
  have hℱ_fin : ℱ.Finite := by
    let φ : Set E3 → Finset E3 := fun R => V.filter (fun x => x ∈ R)
    have hinj : Set.InjOn φ ℱ := by
      intro R₁ hR₁ R₂ hR₂ heq
      have h1 := exposed_eq_convexHull_inter hR₁.1 hR₁.2.1
      have h2 := exposed_eq_convexHull_inter hR₂.1 hR₂.2.1
      have hcoe : ∀ R : Set E3, ((φ R : Finset E3) : Set E3) = (V : Set E3) ∩ R := fun R => by
        ext x; simp [φ]
      rw [h1, h2, ← hcoe R₁, ← hcoe R₂, heq]
    refine Set.Finite.of_finite_image ?_ hinj
    exact V.powerset.finite_toSet.subset fun _ ⟨R, _, hR⟩ => by
      rw [← hR, Finset.mem_coe, Finset.mem_powerset]
      exact Finset.filter_subset _ V
  let push : Set E4 → Set E3 := fun R => fwd '' R
  have hpush_inj : Set.InjOn push ℛ := by
    intro R₁ hR₁ R₂ hR₂ heq
    ext x
    constructor
    · intro hx₁
      have hfx : fwd x ∈ push R₂ := heq ▸ ⟨x, hx₁, rfl⟩
      obtain ⟨y, hy₂, hfy⟩ := hfx
      have hxy : x = y := by
        rw [← hbwd_fwd x (subset_affineSpan ℝ H (hR₁.2 hx₁)),
          ← hbwd_fwd y (subset_affineSpan ℝ H (hR₂.2 hy₂)), hfy]
      exact hxy ▸ hy₂
    · intro hx₂
      have hfx : fwd x ∈ push R₁ := heq.symm ▸ ⟨x, hx₂, rfl⟩
      obtain ⟨y, hy₁, hfy⟩ := hfx
      have hxy : x = y := by
        rw [← hbwd_fwd x (subset_affineSpan ℝ H (hR₂.2 hx₂)),
          ← hbwd_fwd y (subset_affineSpan ℝ H (hR₁.2 hy₁)), hfy]
      exact hxy ▸ hy₁
  have hpush_maps : push '' ℛ ⊆ ℱ := by
    rintro _ ⟨R, ⟨⟨hR_exp, hR_ne, hR_dim⟩, hR_subH⟩, rfl⟩
    have hR_expH : IsExposed ℝ H R := isExposed_of_subset hH_exp.subset hR_subH hR_ne hR_exp
    refine ⟨?_, hR_ne.image fwd, ?_⟩
    · intro _
      obtain ⟨l, hl⟩ := hR_expH hR_ne
      let l3_lin : E3 →ₗ[ℝ] ℝ := l.toLinearMap.comp (W.subtype.comp ψ.symm.toLinearMap)
      let l3 : StrongDual ℝ E3 := l3_lin.toContinuousLinearMap
      refine ⟨l3, ?_⟩
      ext y
      simp only [Set.mem_ofPred_eq, push]
      have hl3_fwd : ∀ x ∈ H, l3 (fwd x) = l x - l p₀ := by
        intro x hxH
        have hxW : x - p₀ ∈ W :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ H hxH) (subset_affineSpan ℝ H hp₀)
        have hproj : W.orthogonalProjectionOnto (x - p₀) = ⟨x - p₀, hxW⟩ :=
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x - p₀, hxW⟩
        change l ((ψ.symm (ψ (W.orthogonalProjectionOnto (x - p₀))) : E4)) = l x - l p₀
        rw [hproj, ψ.symm_apply_apply, map_sub]
      constructor
      · rintro ⟨x, hxR, rfl⟩
        have hx' : x ∈ {z | z ∈ H ∧ ∀ w ∈ H, l w ≤ l z} := by rwa [← hl]
        refine ⟨hQ_eq ▸ ⟨x, hx'.1, rfl⟩, fun z hzQ => ?_⟩
        rw [hQ_eq] at hzQ
        obtain ⟨w, hwH, rfl⟩ := hzQ
        rw [hl3_fwd w hwH, hl3_fwd x hx'.1]
        linarith [hx'.2 w hwH]
      · rintro ⟨hyQ, hmax⟩
        rw [hQ_eq] at hyQ
        obtain ⟨x, hxH, rfl⟩ := hyQ
        refine ⟨x, ?_, rfl⟩
        rw [hl]
        refine ⟨hxH, fun w hwH => ?_⟩
        have hle := hmax (fwd w) (hQ_eq ▸ ⟨w, hwH, rfl⟩)
        rw [hl3_fwd w hwH, hl3_fwd x hxH] at hle
        linarith
    · rw [direction_affineSpan]
      have hvec_eq : vectorSpan ℝ (push R) = Submodule.map pLin (vectorSpan ℝ R) := by
        rw [show vectorSpan ℝ (push R) = Submodule.span ℝ ((push R) -ᵥ (push R)) from rfl,
          show vectorSpan ℝ R = Submodule.span ℝ (R -ᵥ R) from rfl, Submodule.map_span]
        congr 1
        ext y
        simp only [Set.mem_vsub, Set.mem_image, push]
        constructor
        · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩
          refine ⟨x₁ - x₂, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, ?_⟩
          change pLin (x₁ - x₂) = pLin (x₁ - p₀) - pLin (x₂ - p₀)
          rw [← map_sub]; congr 1; abel
        · rintro ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, rfl⟩
          refine ⟨fwd x₁, ⟨x₁, hx₁, rfl⟩, fwd x₂, ⟨x₂, hx₂, rfl⟩, ?_⟩
          change pLin (x₁ - p₀) - pLin (x₂ - p₀) = pLin (x₁ - x₂)
          rw [← map_sub]; congr 1; abel
      rw [hvec_eq]
      have hR_le_W : vectorSpan ℝ R ≤ W := by
        rw [← direction_affineSpan]; exact AffineSubspace.direction_le (affineSpan_mono ℝ hR_subH)
      have hinj : Function.Injective (pLin.domRestrict (vectorSpan ℝ R)) := by
        apply LinearMap.ker_eq_bot.mp
        rw [eq_bot_iff]
        rintro ⟨x, hx⟩ h0
        change ψ (W.orthogonalProjectionOnto x) = 0 at h0
        have hxW : x ∈ W := hR_le_W hx
        rw [show W.orthogonalProjectionOnto x = ⟨x, hxW⟩ from
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxW⟩] at h0
        have hzeroW : (⟨x, hxW⟩ : W) = 0 := ψ.map_eq_zero_iff.mp h0
        have hx0 : x = 0 := congrArg (Subtype.val : W → E4) hzeroW
        exact Subtype.ext hx0
      have hrange : LinearMap.range (pLin.domRestrict (vectorSpan ℝ R)) =
          Submodule.map pLin (vectorSpan ℝ R) := by
        ext y; simp
      rw [← hrange, LinearMap.finrank_range_of_inj hinj, ← direction_affineSpan, hR_dim]
  calc ℛ.ncard
      = (push '' ℛ).ncard := (Set.InjOn.ncard_image hpush_inj).symm
    _ ≤ ℱ.ncard := Set.ncard_le_ncard hpush_maps hℱ_fin
    _ ≤ 2 * V.card := facets_le_two_mul_vertices_3d V hV_span
    _ ≤ 2 * S_H.card := Nat.mul_le_mul_left 2 hV_card

end Fat4H2

theorem OMA.solution : OMA.R_opg_fat_4_polytopes_R1_H2_R1_H1_R1.H2 := by
  intro S _ _ _ _ _ _ F hF H hH
  have hH' := (hF H).mp hH
  exact Fat4H2.facet_ridge_bound_4d S H hH'.1 hH'.2.1 hH'.2.2
