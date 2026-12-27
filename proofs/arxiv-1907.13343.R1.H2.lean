import OMAReductions.R_arxiv_1907_13343_R1

-- Step arxiv-1907.13343.R1.H2: hypothesis H2 of reduction arxiv-1907.13343.R1
-- Credit: @ywb10150011
-- Proof of Peter Nelson's upper bound 2 ^ ((1/4 + δ) * n^3) on K-representable matroids
-- (arXiv:1605.04288) via standard-form [I_r | A] coordinates and the Rónyai-Babai-Ganapathy
-- (2001) zero-pattern linear-independence bound.

open scoped BigOperators

namespace OMA.P_arxiv_1907_13343_R1_H2

open OMA.S_arxiv_1907_13343 OMA.R_arxiv_1907_13343_R1

-- ============================================================================
-- Section 1: Rónyai-Babai-Ganapathy (2001) zero-pattern bound
-- ============================================================================

private noncomputable def zeroPat {K : Type*} [Field K] {ι J : Type*} [Fintype J]
    (f : J → MvPolynomial ι K) (a : ι → K) : Finset J :=
  haveI := Classical.decEq K
  Finset.univ.filter (fun j => MvPolynomial.eval a (f j) = 0)

private lemma mem_zeroPat_iff {K : Type*} [Field K] {ι J : Type*} [Fintype J]
    (f : J → MvPolynomial ι K) (a : ι → K) (j : J) :
    j ∈ zeroPat f a ↔ MvPolynomial.eval a (f j) = 0 := by
  classical
  simp [zeroPat]

private lemma card_zeroPat_le {K : Type*} [Field K] {ι J : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (D : ℕ) (f : J → MvPolynomial ι K) (hf : ∀ j, (f j).totalDegree ≤ D) :
    Nat.card (Set.range (zeroPat f)) ≤ (Fintype.card J * D + 1) ^ Fintype.card ι := by
  classical
  let S : Finset (Finset J) := (Set.range (zeroPat f)).toFinset
  have hcard : Nat.card (Set.range (zeroPat f)) = S.card := by
    rw [Nat.card_eq_fintype_card]
    exact (Set.toFinset_card (Set.range (zeroPat f))).symm
  rw [hcard]
  have ha_ex : ∀ s : S, ∃ a : ι → K, zeroPat f a = s.1 := fun s =>
    (Set.mem_toFinset (s := Set.range (zeroPat f))).mp s.2
  choose a ha using ha_ex
  let g : S → MvPolynomial ι K := fun s => ∏ j ∈ Finset.univ \ s.1, f j
  have hg_li : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let T : Finset S := Finset.univ.filter (fun s => c s ≠ 0)
    have hTne : T.Nonempty := by
      obtain ⟨s, hs⟩ := hne
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    obtain ⟨s₀, hs₀T, hs₀max⟩ := Finset.exists_max_image T (fun s : S => s.1.card) hTne
    have hcs₀ : c s₀ ≠ 0 := (Finset.mem_filter.mp hs₀T).2
    have hev0 : MvPolynomial.eval (a s₀) (∑ s : S, c s • g s) = 0 := by
      rw [hc, map_zero]
    rw [map_sum] at hev0
    have hterm_zero : ∀ s : S, s ≠ s₀ → MvPolynomial.eval (a s₀) (c s • g s) = 0 := by
      intro s hss₀
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
      by_cases hcs : c s = 0
      · simp [hcs]
      · have hsT : s ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcs⟩
        have hle : s.1.card ≤ s₀.1.card := hs₀max s hsT
        have hnsub : ¬ s₀.1 ⊆ s.1 := by
          intro hsub
          have heq : s₀.1 = s.1 := Finset.eq_of_subset_of_card_le hsub hle
          exact hss₀ (Subtype.ext heq.symm)
        rw [Finset.not_subset] at hnsub
        obtain ⟨j, hj₀, hjnot⟩ := hnsub
        have hjmem : j ∈ Finset.univ \ s.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjnot⟩
        have hfj0 : MvPolynomial.eval (a s₀) (f j) = 0 := by
          rw [← mem_zeroPat_iff, ha s₀]
          exact hj₀
        have hgs0 : MvPolynomial.eval (a s₀) (g s) = 0 := by
          simp only [g, map_prod]
          exact Finset.prod_eq_zero hjmem hfj0
        simp [hgs0]
    rw [Finset.sum_eq_single s₀ (fun s _ hne' => hterm_zero s hne') (by simp)] at hev0
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C] at hev0
    have hgs₀_ne : MvPolynomial.eval (a s₀) (g s₀) ≠ 0 := by
      simp only [g, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hjnot : j ∉ s₀.1 := (Finset.mem_sdiff.mp hj).2
      rw [← ha s₀, mem_zeroPat_iff] at hjnot
      exact hjnot
    exact mul_ne_zero hcs₀ hgs₀_ne hev0
  let M : ℕ := Fintype.card J * D
  have hg_deg : ∀ s : S, (g s).totalDegree ≤ M := by
    intro s
    calc (g s).totalDegree
        ≤ ∑ j ∈ Finset.univ \ s.1, (f j).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _j ∈ Finset.univ \ s.1, D := Finset.sum_le_sum fun j _ => hf j
      _ = (Finset.univ \ s.1).card * D := by simp
      _ ≤ Fintype.card J * D := by
        gcongr
        exact Finset.card_le_univ _
  let mon : (ι → Fin (M + 1)) → MvPolynomial ι K :=
    fun e => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (e i).1)) 1
  let W : Submodule K (MvPolynomial ι K) := Submodule.span K (Set.range mon)
  have hgW : ∀ s : S, g s ∈ W := by
    intro s
    rw [MvPolynomial.as_sum (g s)]
    refine Submodule.sum_mem W fun d hd => ?_
    have hmono : MvPolynomial.monomial d (MvPolynomial.coeff d (g s)) =
        MvPolynomial.coeff d (g s) • MvPolynomial.monomial d (1 : K) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmono]
    refine Submodule.smul_mem W _ (Submodule.subset_span ?_)
    have hdi : ∀ i : ι, d i < M + 1 := by
      intro i
      have h1 : d i ≤ d.sum (fun _ k => k) := by
        by_cases hi : i ∈ d.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]
          exact Nat.zero_le _
      have h2 : d.sum (fun _ k => k) ≤ (g s).totalDegree := MvPolynomial.le_totalDegree hd
      have h3 : (g s).totalDegree ≤ M := hg_deg s
      omega
    refine ⟨fun i => ⟨d i, hdi i⟩, ?_⟩
    simp only [mon]
    congr 1
    ext i
    simp
  let gW : S → W := fun s => ⟨g s, hgW s⟩
  have hgW_li : LinearIndependent K gW := by
    refine LinearIndependent.of_comp W.subtype ?_
    exact hg_li
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range mon)
  have h1 : Fintype.card S ≤ Module.finrank K W := hgW_li.fintype_card_le_finrank
  have h2 : Module.finrank K W ≤ Fintype.card (ι → Fin (M + 1)) := by
    have hle := finrank_span_le_card (R := K) (Set.range mon)
    have hcard_range : (Set.range mon).toFinset.card ≤ Fintype.card (ι → Fin (M + 1)) := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    exact hle.trans hcard_range
  have h3 : Fintype.card (ι → Fin (M + 1)) = (M + 1) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_fin]
  simpa only [Fintype.card_coe] using h1.trans (h2.trans_eq h3)

-- ============================================================================
-- Section 2: Polynomial determinant family for a fixed base B : Finset (Fin n)
-- ============================================================================

private abbrev VarIdx {n : ℕ} (B : Finset (Fin n)) :=
  {j : Fin n // j ∉ B} × {i : Fin n // i ∈ B}

private abbrev CandIdx {n : ℕ} (B : Finset (Fin n)) :=
  {X : Finset (Fin n) // X.card = B.card}

private noncomputable def candEquiv {n : ℕ} (B : Finset (Fin n)) (X : CandIdx B) :
    {i : Fin n // i ∈ B} ≃ {j : Fin n // j ∈ X.1} :=
  Fintype.equivOfCardEq (by simp [X.2])

private noncomputable def polyMat {K : Type} [Field K] {n : ℕ} (B : Finset (Fin n))
    (X : CandIdx B) : Matrix {i : Fin n // i ∈ B} {i : Fin n // i ∈ B} (MvPolynomial (VarIdx B) K) :=
  fun row col =>
    if h : (candEquiv B X col).1 ∈ B then
      if row = ⟨(candEquiv B X col).1, h⟩ then 1 else 0
    else
      MvPolynomial.X (⟨(candEquiv B X col).1, h⟩, row)

private noncomputable def detPoly {K : Type} [Field K] {n : ℕ} (B : Finset (Fin n))
    (X : CandIdx B) : MvPolynomial (VarIdx B) K :=
  (polyMat B X).det

private lemma totalDegree_detPoly_le {K : Type} [Field K] {n : ℕ} (B : Finset (Fin n))
    (X : CandIdx B) : (detPoly (K := K) B X).totalDegree ≤ B.card := by
  unfold detPoly
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  have hsmul : ((Equiv.Perm.sign σ : ℤˣ) •
      ∏ col : {i : Fin n // i ∈ B}, polyMat (K := K) B X (σ col) col).totalDegree ≤
      (∏ col : {i : Fin n // i ∈ B}, polyMat (K := K) B X (σ col) col).totalDegree := by
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul K]
    exact MvPolynomial.totalDegree_smul_le _ _
  refine hsmul.trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hentry : ∀ col : {i : Fin n // i ∈ B},
      (polyMat (K := K) B X (σ col) col).totalDegree ≤ 1 := by
    intro col
    unfold polyMat
    split_ifs
    · simp
    · simp
    · exact (MvPolynomial.totalDegree_X _).le
  calc ∑ col : {i : Fin n // i ∈ B}, (polyMat (K := K) B X (σ col) col).totalDegree
      ≤ ∑ _col : {i : Fin n // i ∈ B}, (1 : ℕ) := Finset.sum_le_sum fun col _ => hentry col
    _ = B.card := by simp

private lemma eval_detPoly {K : Type} [Field K] {n : ℕ} (B : Finset (Fin n))
    (A : VarIdx B → K) (X : CandIdx B) :
    MvPolynomial.eval A (detPoly (K := K) B X) =
      ((polyMat (K := K) B X).map (MvPolynomial.eval A)).det := by
  unfold detPoly
  exact RingHom.map_det (MvPolynomial.eval A) (polyMat B X)

-- ============================================================================
-- Section 3: Standard-form [I_r | A] coordinates for representable matroids
-- ============================================================================

private abbrev Fiber (K : Type) [Field K] {n : ℕ} (B : Finset (Fin n)) :=
  {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M ∧ M.IsBase (B : Set (Fin n))}

private lemma linearIndependent_insert_of_notMem_span {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {n : ℕ} {S : Finset (Fin n)} {f : Fin n → V} {a : Fin n}
    (haS : a ∉ S)
    (hS : LinearIndependent K (fun x : {x : Fin n // x ∈ S} => f x.1))
    (ha : f a ∉ Submodule.span K (Set.range (fun x : {x : Fin n // x ∈ S} => f x.1))) :
    LinearIndependent K (fun x : {x : Fin n // x ∈ insert a S} => f x.1) := by
  classical
  let U : Submodule K V := Submodule.span K (Set.range (fun x : {x : Fin n // x ∈ S} => f x.1))
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let aElem : {x : Fin n // x ∈ insert a S} := ⟨a, Finset.mem_insert_self a S⟩
  have hca : c aElem = 0 := by
    by_contra hca0
    have hsum : c aElem • f a +
        ∑ x ∈ Finset.univ.erase aElem, c x • f x.1 = 0 := by
      have h := Finset.add_sum_erase Finset.univ
        (fun x : {x : Fin n // x ∈ insert a S} => c x • f x.1) (Finset.mem_univ aElem)
      rw [hc] at h
      exact h
    have hmem : ∑ x ∈ Finset.univ.erase aElem, c x • f x.1 ∈ U := by
      refine Submodule.sum_mem U fun x hx => Submodule.smul_mem U _ ?_
      have hne : x.1 ≠ a := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
      have hxS : x.1 ∈ S := (Finset.mem_insert.mp x.2).resolve_left hne
      exact Submodule.subset_span ⟨⟨x.1, hxS⟩, rfl⟩
    have hfa_eq : f a = -(c aElem)⁻¹ • ∑ x ∈ Finset.univ.erase aElem, c x • f x.1 := by
      have h1 : c aElem • f a = -(∑ x ∈ Finset.univ.erase aElem, c x • f x.1) :=
        eq_neg_of_add_eq_zero_left hsum
      rw [← inv_smul_smul₀ hca0 (f a), h1, smul_neg, neg_smul]
    rw [hfa_eq] at ha
    exact ha (Submodule.smul_mem U _ hmem)
  intro x
  by_cases hx : x = aElem
  · rwa [hx]
  · have hxS : x.1 ∈ S := (Finset.mem_insert.mp x.2).resolve_left (fun h => hx (Subtype.ext h))
    let cS : {z : Fin n // z ∈ S} → K := fun z => c ⟨z.1, Finset.mem_insert_of_mem z.2⟩
    have hcS : ∑ z : {z : Fin n // z ∈ S}, cS z • f z.1 = 0 := by
      have h1 : ∑ z ∈ Finset.univ.erase aElem, c z • f z.1 = 0 := by
        have h2 := Finset.add_sum_erase Finset.univ
          (fun z : {z : Fin n // z ∈ insert a S} => c z • f z.1)
          (Finset.mem_univ aElem)
        rw [hc, hca, zero_smul, zero_add] at h2
        exact h2
      rw [← h1]
      refine Finset.sum_nbij (fun z : {z : Fin n // z ∈ S} =>
        (⟨z.1, Finset.mem_insert_of_mem z.2⟩ : {z : Fin n // z ∈ insert a S})) ?_ ?_ ?_ ?_
      · intro z _
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        exact haS ((Subtype.mk.inj heq) ▸ z.2)
      · intro z₁ _ z₂ _ heq
        exact Subtype.ext (Subtype.mk.inj heq)
      · intro z hz
        have hne : z ≠ aElem := (Finset.mem_erase.mp hz).1
        have hzS : z.1 ∈ S := (Finset.mem_insert.mp z.2).resolve_left
          (fun h => hne (Subtype.ext h))
        exact ⟨⟨z.1, hzS⟩, Finset.mem_univ _, Subtype.ext rfl⟩
      · intro z _
        rfl
    have hzero := (Fintype.linearIndependent_iff.mp hS) cS hcS ⟨x.1, hxS⟩
    simpa [cS] using hzero

private lemma isBase_iff_card_and_indep {K : Type} [Field K] {n : ℕ} (B : Finset (Fin n))
    (M : Matroid (Fin n)) (coord : Fin n → {i : Fin n // i ∈ B} → K)
    (hcoord_base : ∀ (j : Fin n) (hj : j ∈ B) (row : {i : Fin n // i ∈ B}),
      coord j row = if row = ⟨j, hj⟩ then 1 else 0)
    (hcoord_indep : ∀ Y : Finset (Fin n),
      M.Indep (Y : Set (Fin n)) ↔ LinearIndependent K (fun y : {y : Fin n // y ∈ Y} => coord y.1))
    (Y : Finset (Fin n)) :
    M.IsBase (Y : Set (Fin n)) ↔ Y.card = B.card ∧ M.Indep (Y : Set (Fin n)) := by
  classical
  have hcard_le : ∀ Z : Finset (Fin n), M.Indep (Z : Set (Fin n)) → Z.card ≤ B.card := by
    intro Z hZ
    have hli := (hcoord_indep Z).mp hZ
    have hle := hli.fintype_card_le_finrank
    simpa [Module.finrank_pi] using hle
  constructor
  · intro hY
    refine ⟨?_, hY.indep⟩
    have hle := hcard_le Y hY.indep
    by_contra hne
    have hlt : Y.card < B.card := lt_of_le_of_ne hle hne
    let U : Submodule K ({i : Fin n // i ∈ B} → K) :=
      Submodule.span K (Set.range (fun y : {y : Fin n // y ∈ Y} => coord y.1))
    have hU_lt : Module.finrank K U < Module.finrank K ({i : Fin n // i ∈ B} → K) := by
      have h1 : Module.finrank K U ≤ Y.card := by
        have h2 := finrank_span_le_card (R := K) (Set.range (fun y : {y : Fin n // y ∈ Y} => coord y.1))
        have h3 : (Set.range (fun y : {y : Fin n // y ∈ Y} => coord y.1)).toFinset.card ≤ Y.card := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans (by simp)
        exact h2.trans h3
      simpa [Module.finrank_pi] using lt_of_le_of_lt h1 hlt
    have hU_ne : U ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hU_lt
      exact lt_irrefl _ hU_lt
    have hex : ∃ i : {i : Fin n // i ∈ B}, coord i.1 ∉ U := by
      by_contra hall
      push Not at hall
      apply hU_ne
      rw [eq_top_iff]
      intro x _
      have hx_eq : x = ∑ i : {i : Fin n // i ∈ B}, x i • coord i.1 := by
        ext row
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single row]
        · rw [hcoord_base row.1 row.2 row, if_pos rfl, mul_one]
        · intro i _ hne'
          rw [hcoord_base i.1 i.2 row, if_neg (Ne.symm hne'), mul_zero]
        · simp
      rw [hx_eq]
      exact Submodule.sum_mem U fun i _ => Submodule.smul_mem U _ (hall i)
    obtain ⟨i, hiU⟩ := hex
    have hi_notY : i.1 ∉ Y := fun hiY => hiU (Submodule.subset_span ⟨⟨i.1, hiY⟩, rfl⟩)
    have hli_Y : LinearIndependent K (fun y : {y : Fin n // y ∈ Y} => coord y.1) :=
      (hcoord_indep Y).mp hY.indep
    have hli_ins : LinearIndependent K
        (fun y : {y : Fin n // y ∈ insert i.1 Y} => coord y.1) :=
      linearIndependent_insert_of_notMem_span hi_notY hli_Y hiU
    have hind_ins : M.Indep (insert i.1 (Y : Set (Fin n))) := by
      simpa only [Finset.coe_insert] using (hcoord_indep (insert i.1 Y)).mpr hli_ins
    have heq := hY.eq_of_subset_indep hind_ins (Set.subset_insert i.1 (Y : Set (Fin n)))
    have : i.1 ∈ (Y : Set (Fin n)) := by rw [heq]; exact Set.mem_insert i.1 _
    exact hi_notY this
  · rintro ⟨hcard, hind⟩
    rw [Matroid.isBase_iff_maximal_indep]
    refine ⟨hind, fun I hI hYI => ?_⟩
    let Ifin : Finset (Fin n) := I.toFinset
    have hIeq : (Ifin : Set (Fin n)) = I := Set.coe_toFinset I
    have hYsub : Y ⊆ Ifin := by
      intro x hx
      exact (Set.mem_toFinset).mpr (hYI hx)
    have hIle : Ifin.card ≤ B.card := hcard_le Ifin (hIeq.symm ▸ hI)
    have hYeq : Y = Ifin := Finset.eq_of_subset_of_card_le hYsub (hcard ▸ hIle)
    rw [← hIeq, ← hYeq]

private lemma detPoly_ne_zero_iff_indep {K : Type} [Field K] {n : ℕ} (B : Finset (Fin n))
    (coord : Fin n → {i : Fin n // i ∈ B} → K)
    (hcoord_base : ∀ (j : Fin n) (hj : j ∈ B) (row : {i : Fin n // i ∈ B}),
      coord j row = if row = ⟨j, hj⟩ then 1 else 0)
    (X : CandIdx B) :
    MvPolynomial.eval (fun p : VarIdx B => coord p.1.1 p.2) (detPoly (K := K) B X) ≠ 0 ↔
      LinearIndependent K (fun y : {y : Fin n // y ∈ X.1} => coord y.1) := by
  rw [eval_detPoly, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  have hcols : ((polyMat (K := K) B X).map
      (MvPolynomial.eval (fun p : VarIdx B => coord p.1.1 p.2))).col =
      (fun y : {y : Fin n // y ∈ X.1} => coord y.1) ∘ candEquiv B X := by
    ext col row
    simp only [Matrix.col_apply, Matrix.map_apply, Function.comp_apply, polyMat]
    split_ifs with h1 h2
    · rw [map_one, hcoord_base _ h1 row, if_pos h2]
    · rw [map_zero, hcoord_base _ h1 row, if_neg h2]
    · rw [MvPolynomial.eval_X]
  rw [hcols]
  exact linearIndependent_equiv (candEquiv B X)

private lemma exists_coord_for_fiber {K : Type} [Field K] {n : ℕ} (B : Finset (Fin n))
    (M : Fiber K B) :
    ∃ A : VarIdx B → K,
      ∀ X : CandIdx B,
        (MvPolynomial.eval A (detPoly (K := K) B X) ≠ 0 ↔ M.1.Indep (X.1 : Set (Fin n))) ∧
        (∀ Y : Finset (Fin n), M.1.IsBase (Y : Set (Fin n)) ↔
          Y.card = B.card ∧ M.1.Indep (Y : Set (Fin n))) := by
  classical
  obtain ⟨v, hv⟩ := M.2.2.1
  have hE : M.1.E = Set.univ := M.2.1
  have hB : M.1.IsBase (B : Set (Fin n)) := M.2.2.2
  have hv_iff : ∀ I : Set (Fin n), M.1.Indep I ↔ LinearIndependent K (fun i : I => v i.1) := by
    intro I
    exact hv I (by rw [hE]; exact Set.subset_univ I)
  have hvB : LinearIndependent K (fun i : {i : Fin n // i ∈ B} => v i.1) :=
    (hv_iff (B : Set (Fin n))).mp hB.indep
  let W : Submodule K (Fin n → K) :=
    Submodule.span K (Set.range (fun i : {i : Fin n // i ∈ B} => v i.1))
  have hv_mem : ∀ j : Fin n, v j ∈ W := by
    intro j
    by_cases hj : j ∈ B
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · by_contra hnot
      have hli_ins : LinearIndependent K (fun x : {x : Fin n // x ∈ insert j B} => v x.1) :=
        linearIndependent_insert_of_notMem_span hj hvB hnot
      have hind_ins : M.1.Indep (insert j (B : Set (Fin n))) := by
        simpa only [Finset.coe_insert] using (hv_iff (insert j B : Finset (Fin n))).mpr hli_ins
      have heq := hB.eq_of_subset_indep hind_ins (Set.subset_insert j (B : Set (Fin n)))
      have : j ∈ (B : Set (Fin n)) := by rw [heq]; exact Set.mem_insert j _
      exact hj this
  let bW : Module.Basis {i : Fin n // i ∈ B} K W := Module.Basis.span hvB
  let coord : Fin n → {i : Fin n // i ∈ B} → K := fun j => bW.equivFun ⟨v j, hv_mem j⟩
  have hcoord_base : ∀ (j : Fin n) (hj : j ∈ B) (row : {i : Fin n // i ∈ B}),
      coord j row = if row = ⟨j, hj⟩ then 1 else 0 := by
    intro j hj row
    have hvj : (⟨v j, hv_mem j⟩ : W) = bW ⟨j, hj⟩ :=
      (Module.Basis.span_apply hvB ⟨j, hj⟩).symm
    simp only [coord, hvj, Module.Basis.equivFun_self]
    by_cases h : row = ⟨j, hj⟩
    · subst h; simp
    · simp [h, Ne.symm h]
  have hcoord_indep : ∀ Y : Finset (Fin n),
      M.1.Indep (Y : Set (Fin n)) ↔ LinearIndependent K (fun y : {y : Fin n // y ∈ Y} => coord y.1) := by
    intro Y
    rw [hv_iff (Y : Set (Fin n))]
    have hsub : LinearIndependent K (fun y : (Y : Set (Fin n)) => v y.1) ↔
        LinearIndependent K (fun y : {y : Fin n // y ∈ Y} => (⟨v y.1, hv_mem y.1⟩ : W)) := by
      constructor
      · intro h
        exact LinearIndependent.of_comp W.subtype h
      · intro h
        exact h.map' W.subtype (Submodule.ker_subtype W)
    exact hsub.trans (bW.equivFun.toLinearMap.linearIndependent_iff_of_injOn
      (bW.equivFun.injective.injOn)).symm
  refine ⟨fun p => coord p.1.1 p.2, fun X =>
    ⟨(detPoly_ne_zero_iff_indep B coord hcoord_base X).trans (hcoord_indep X.1).symm,
     isBase_iff_card_and_indep B M.1 coord hcoord_base hcoord_indep⟩⟩

private lemma card_fiber_le {K : Type} [Field K] {n : ℕ} (B : Finset (Fin n)) :
    Nat.card (Fiber K B) ≤ (Fintype.card (CandIdx B) * B.card + 1) ^ Fintype.card (VarIdx B) := by
  classical
  choose A hA using exists_coord_for_fiber (K := K) B
  let φ : Fiber K B → Set.range (zeroPat (detPoly (K := K) B)) :=
    fun M => ⟨zeroPat (detPoly (K := K) B) (A M), ⟨A M, rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro M₁ M₂ hEq
    have hpat : zeroPat (detPoly (K := K) B) (A M₁) = zeroPat (detPoly (K := K) B) (A M₂) :=
      congrArg Subtype.val hEq
    apply Subtype.ext
    apply Matroid.ext_isBase (M₁.2.1.trans M₂.2.1.symm)
    intro Y _
    let Yfin : Finset (Fin n) := Y.toFinset
    have hYeq : (Yfin : Set (Fin n)) = Y := Set.coe_toFinset Y
    rw [← hYeq]
    have hbase₁ := (hA M₁ ⟨B, rfl⟩).2 Yfin
    have hbase₂ := (hA M₂ ⟨B, rfl⟩).2 Yfin
    rw [hbase₁, hbase₂]
    by_cases hcard : Yfin.card = B.card
    · let X : CandIdx B := ⟨Yfin, hcard⟩
      have h1 : MvPolynomial.eval (A M₁) (detPoly (K := K) B X) ≠ 0 ↔ M₁.1.Indep (Yfin : Set (Fin n)) :=
        (hA M₁ X).1
      have h2 : MvPolynomial.eval (A M₂) (detPoly (K := K) B X) ≠ 0 ↔ M₂.1.Indep (Yfin : Set (Fin n)) :=
        (hA M₂ X).1
      have hzero_iff : MvPolynomial.eval (A M₁) (detPoly (K := K) B X) = 0 ↔
          MvPolynomial.eval (A M₂) (detPoly (K := K) B X) = 0 := by
        rw [← mem_zeroPat_iff, ← mem_zeroPat_iff, hpat]
      simp only [hcard, true_and, ← h1, ← h2, ne_eq, hzero_iff]
    · simp [hcard]
  have : Finite (Set.range (zeroPat (detPoly (K := K) B))) := inferInstance
  have hle₁ : Nat.card (Fiber K B) ≤ Nat.card (Set.range (zeroPat (detPoly (K := K) B))) :=
    Nat.card_le_card_of_injective φ hφ_inj
  exact hle₁.trans (card_zeroPat_le B.card (detPoly (K := K) B) (totalDegree_detPoly_le B))

-- ============================================================================
-- Section 4: Summing over all 2^n bases B : Finset (Fin n)
-- ============================================================================

private lemma card_representable_le (K : Type) [Field K] (n : ℕ) :
    Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M} ≤
      2 ^ n * (2 ^ n * (n + 1)) ^ (n ^ 2 / 4) := by
  classical
  have : Finite {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M} :=
    finite_matroids (representable K)
  have : ∀ B : Finset (Fin n), Finite (Fiber K B) := fun B =>
    Finite.of_injective (fun M : Fiber K B =>
      (⟨M.1, M.2.1, M.2.2.1⟩ : {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M}))
      (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  let pickBase : {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M} → Finset (Fin n) :=
    fun M => (Classical.choose M.1.exists_isBase).toFinset
  have hpick : ∀ M : {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M},
      M.1.IsBase (pickBase M : Set (Fin n)) := by
    intro M
    simpa [pickBase] using Classical.choose_spec M.1.exists_isBase
  let ψ : {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M} →
      Σ B : Finset (Fin n), Fiber K B :=
    fun M => ⟨pickBase M, ⟨M.1, M.2.1, M.2.2, hpick M⟩⟩
  have hψ_inj : Function.Injective ψ := by
    intro M₁ M₂ h
    exact Subtype.ext (congrArg (fun p : Σ B : Finset (Fin n), Fiber K B => p.2.1) h)
  have hsigma : Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M} ≤
      ∑ B : Finset (Fin n), Nat.card (Fiber K B) := by
    calc Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧ representable K M}
        ≤ Nat.card (Σ B : Finset (Fin n), Fiber K B) := Nat.card_le_card_of_injective ψ hψ_inj
      _ = ∑ B : Finset (Fin n), Nat.card (Fiber K B) := Nat.card_sigma
  refine hsigma.trans ?_
  have hterm : ∀ B : Finset (Fin n), Nat.card (Fiber K B) ≤ (2 ^ n * (n + 1)) ^ (n ^ 2 / 4) := by
    intro B
    refine (card_fiber_le B).trans ?_
    have hr_le : B.card ≤ n := by
      simpa using Finset.card_le_univ B
    have hJ : Fintype.card (CandIdx B) ≤ 2 ^ n := by
      have hinj : Function.Injective (fun X : CandIdx B => X.1) := Subtype.val_injective
      have hle := Fintype.card_le_of_injective _ hinj
      simpa [Fintype.card_finset, Fintype.card_fin] using hle
    have hbase : Fintype.card (CandIdx B) * B.card + 1 ≤ 2 ^ n * (n + 1) := by
      have h1 : Fintype.card (CandIdx B) * B.card ≤ 2 ^ n * n := Nat.mul_le_mul hJ hr_le
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      nlinarith
    have hexp : Fintype.card (VarIdx B) ≤ n ^ 2 / 4 := by
      have hcard_var : Fintype.card (VarIdx B) = (n - B.card) * B.card := by
        rw [Fintype.card_prod, Fintype.card_coe]
        have hcomp : Fintype.card {j : Fin n // j ∉ B} = n - B.card := by
          have : Fintype.card {j : Fin n // j ∉ B} = (Finset.univ \ B).card := by
            rw [Fintype.card_subtype]
            congr 1
            ext j
            simp
          rw [this, Finset.card_sdiff]
          simp
        rw [hcomp]
      rw [hcard_var, Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
      zify [hr_le]
      nlinarith [sq_nonneg ((n : ℤ) - 2 * (B.card : ℤ))]
    have hpos : 1 ≤ 2 ^ n * (n + 1) := by
      have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      nlinarith
    exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hpos hexp)
  calc ∑ B : Finset (Fin n), Nat.card (Fiber K B)
      ≤ ∑ _B : Finset (Fin n), (2 ^ n * (n + 1)) ^ (n ^ 2 / 4) :=
        Finset.sum_le_sum fun B _ => hterm B
    _ = 2 ^ n * (2 ^ n * (n + 1)) ^ (n ^ 2 / 4) := by
        simp [Fintype.card_finset, Fintype.card_fin]

-- ============================================================================
-- Section 5: Elementary asymptotic bound and main theorem
-- ============================================================================

private lemma one_add_pow_ge_quad {b : ℝ} (hb : 0 ≤ b) :
    ∀ n : ℕ, 1 + (n : ℝ) * b + (n : ℝ) * ((n : ℝ) - 1) / 2 * b ^ 2 ≤ (1 + b) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_add_pow_ge_quad hb n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (1 + b) ^ (n + 1) = (1 + b) * (1 + b) ^ n := by rw [pow_succ']
    rw [h1]
    have h2 : (1 + b) * (1 + (n : ℝ) * b + (n : ℝ) * ((n : ℝ) - 1) / 2 * b ^ 2) ≤
        (1 + b) * (1 + b) ^ n :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h3 : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 * b ^ 3 := by
      rcases n with _ | k
      · simp
      · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have hsub : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
        rw [hsub]
        positivity
    push_cast
    nlinarith

private lemma asymptotic_bound (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((2 ^ n * (2 ^ n * (n + 1)) ^ (n ^ 2 / 4) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ ((1 / 4 + δ) * (n : ℝ) ^ 3) := by
  let b : ℝ := (2 : ℝ) ^ (2 * δ) - 1
  have hb_pos : 0 < b := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (2 * δ) :=
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith)
    linarith
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 / δ)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / b ^ 2 + 1)
  refine Filter.eventually_atTop.mpr ⟨max 2 (max N₁ N₂), fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδn : (2 : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
    have h1 : 2 / δ < (n : ℝ) := lt_of_lt_of_le hN₁ (Nat.cast_le.mpr hnN₁)
    have h2 : 2 < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp h1
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hbn : (2 : ℝ) ≤ ((n : ℝ) - 1) * b ^ 2 := by
    have h1 : 2 / b ^ 2 + 1 < (n : ℝ) := lt_of_lt_of_le hN₂ (Nat.cast_le.mpr hnN₂)
    have h2 : 2 / b ^ 2 < (n : ℝ) - 1 := by linarith
    exact ((div_lt_iff₀ (sq_pos_of_pos hb_pos)).mp h2).le
  have hnp1_le : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * δ * (n : ℝ)) := by
    have hquad := one_add_pow_ge_quad hb_pos.le n
    have h1b : 1 + b = (2 : ℝ) ^ (2 * δ) := by simp [b]
    rw [h1b, ← Real.rpow_natCast ((2 : ℝ) ^ (2 * δ)) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hquad
    have hlin : ((n + 1 : ℕ) : ℝ) ≤ 1 + (n : ℝ) * b + (n : ℝ) * ((n : ℝ) - 1) / 2 * b ^ 2 := by
      push_cast
      nlinarith
    exact hlin.trans hquad
  have hbase_le : ((2 ^ n * (n + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 + 2 * δ) * (n : ℝ)) := by
    push_cast
    calc (2 : ℝ) ^ n * ((n : ℝ) + 1)
        ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * δ * (n : ℝ)) := by
          gcongr
          simpa using hnp1_le
      _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (2 * δ * (n : ℝ)) := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ ((n : ℝ) + 2 * δ * (n : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ ((1 + 2 * δ) * (n : ℝ)) := by ring_nf
  have hk_le : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have hnat : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
    have hreal : (4 : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  have hpow_le : (((2 ^ n * (n + 1)) ^ (n ^ 2 / 4) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((1 / 4 + δ / 2) * (n : ℝ) ^ 3) := by
    rw [Nat.cast_pow]
    calc ((2 ^ n * (n + 1) : ℕ) : ℝ) ^ (n ^ 2 / 4)
        ≤ ((2 : ℝ) ^ ((1 + 2 * δ) * (n : ℝ))) ^ (n ^ 2 / 4) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hbase_le _
      _ = (2 : ℝ) ^ ((1 + 2 * δ) * (n : ℝ) * ((n ^ 2 / 4 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ (2 : ℝ) ^ ((1 + 2 * δ) * (n : ℝ) * ((n : ℝ) ^ 2 / 4)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          exact mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = (2 : ℝ) ^ ((1 / 4 + δ / 2) * (n : ℝ) ^ 3) := by ring_nf
  have hfirst_le : ((2 ^ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (δ / 2 * (n : ℝ) ^ 3) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    nlinarith
  rw [Nat.cast_mul]
  calc ((2 ^ n : ℕ) : ℝ) * (((2 ^ n * (n + 1)) ^ (n ^ 2 / 4) : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ (δ / 2 * (n : ℝ) ^ 3) * (2 : ℝ) ^ ((1 / 4 + δ / 2) * (n : ℝ) ^ 3) :=
        mul_le_mul hfirst_le hpow_le (Nat.cast_nonneg _) (by positivity)
    _ = (2 : ℝ) ^ (δ / 2 * (n : ℝ) ^ 3 + (1 / 4 + δ / 2) * (n : ℝ) ^ 3) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = (2 : ℝ) ^ ((1 / 4 + δ) * (n : ℝ) ^ 3) := by ring_nf

end OMA.P_arxiv_1907_13343_R1_H2

theorem OMA.solution : OMA.R_arxiv_1907_13343_R1.H2 := by
  intro K _ _ δ hδ
  filter_upwards [OMA.P_arxiv_1907_13343_R1_H2.asymptotic_bound δ hδ] with n hn
  have hcard : (Nat.card {M : Matroid (Fin n) // M.E = Set.univ ∧
      OMA.S_arxiv_1907_13343.representable K M} : ℝ) ≤
      ((2 ^ n * (2 ^ n * (n + 1)) ^ (n ^ 2 / 4) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (OMA.P_arxiv_1907_13343_R1_H2.card_representable_le K n)
  exact hcard.trans hn
