import OMAReductions.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped InnerProductSpace BigOperators
open ContinuousLinearMap


noncomputable section

private abbrev V (ι L : Type) := PiLp 2 (fun _ : ι => L)
private abbrev Op (L : Type) [NormedAddCommGroup L] [NormedSpace ℂ L] := L →L[ℂ] L

section MatrixOperators
variable {ι L : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private def act (A : Matrix ι ι (Op L)) : Op (V ι L) :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => ∑ j : ι, (A i j).comp (PiLp.proj 2 (fun _ : ι => L) j))

private lemma act_apply (A : Matrix ι ι (Op L)) (w : V ι L) (i : ι) :
    act A w i = ∑ j, A i j (w j) := by
  change (∑ j : ι, (A i j).comp (PiLp.proj 2 (fun _ : ι => L) j)) w = _
  simp only [_root_.sum_apply, comp_apply]
  <;> rfl

private lemma act_single_input (A : Matrix ι ι (Op L)) (i j : ι) (x : L) :
    act A (PiLp.single 2 j x) i = A i j x := by
  rw [act_apply, Finset.sum_eq_single j]
  · rw [PiLp.single_eq_same]
  · intro k _ hk
    rw [PiLp.single_eq_of_ne 2 hk, map_zero]
  · simp

private def col (j : ι) : L →L[ℂ] V ι L :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i : ι => if i = j then (1 : Op L) else 0))

private lemma col_apply (j : ι) (x : L) : col j x = PiLp.single 2 j x := by
  ext i
  change (if i = j then (1 : Op L) else 0) x = (PiLp.single 2 j x : V ι L) i
  by_cases h : i = j <;> simp [h]

private lemma coord_sum {κ : Type} (s : Finset κ) (f : κ → V ι L) (i : ι) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i :=
  map_sum (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => L) i) _ _

private def entry (T : Op (V ι L)) (i j : ι) : Op L :=
  (PiLp.proj 2 (fun _ : ι => L) i).comp (T.comp (col j))

private lemma entry_apply (T : Op (V ι L)) (i j : ι) (x : L) :
    entry T i j x = T (PiLp.single 2 j x) i := by
  change T (col j x) i = _
  rw [col_apply]

private lemma sum_coord (w : V ι L) : ∑ j : ι, PiLp.single 2 j (w j) = w := by
  ext i
  rw [coord_sum, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj.symm]
  · simp

private lemma act_entry (T : Op (V ι L)) : act (Matrix.of (entry T)) = T := by
  ext w i
  rw [act_apply]
  simp only [Matrix.of_apply, entry_apply]
  rw [← coord_sum, ← map_sum, sum_coord]

private lemma act_injective : Function.Injective (act (ι := ι) (L := L)) := by
  intro A B h
  ext i j x
  simpa only [act_single_input] using congrArg (fun T : Op (V ι L) => T (PiLp.single 2 j x) i) h

private def actHom : Matrix ι ι (Op L) →⋆ₐ[ℂ] Op (V ι L) where
  toFun := act
  map_zero' := by ext w i; simp [act_apply]
  map_one' := by
    ext w i
    rw [act_apply, Finset.sum_eq_single i]
    · simp [Matrix.one_apply]
    · intro j _ hj
      simp [Matrix.one_apply, hj.symm]
    · simp
  map_add' A B := by
    ext w i
    simp [act_apply, Finset.sum_add_distrib]
  map_mul' A B := by
    ext w i
    change act (A * B) w i = act A (act B w) i
    simp only [act_apply, Matrix.mul_apply, _root_.sum_apply, map_sum,
      ContinuousLinearMap.mul_apply]
    exact Finset.sum_comm
  commutes' c := by
    ext w i
    rw [Algebra.algebraMap_eq_smul_one (A := Op (V ι L))]
    change act (algebraMap ℂ (Matrix ι ι (Op L)) c) w i = c • w i
    rw [act_apply, Finset.sum_eq_single i]
    · simp [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one]
    · intro j _ hj
      simp [Matrix.algebraMap_matrix_apply, hj.symm]
    · simp
  map_star' A := by
    apply ContinuousLinearMap.ext
    intro w
    apply ext_inner_right ℂ
    intro z
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]
    simp only [PiLp.inner_apply, act_apply, sum_inner, inner_sum, Matrix.star_apply,
      ContinuousLinearMap.star_eq_adjoint, adjoint_inner_left]
    exact Finset.sum_comm

private def entryHom {A B : Type} [Ring A] [Ring B] [StarRing A] [StarRing B]
    [Algebra ℂ A] [Algebra ℂ B] [StarModule ℂ A] [StarModule ℂ B]
    (f : A →⋆ₐ[ℂ] B) : Matrix ι ι A →⋆ₐ[ℂ] Matrix ι ι B :=
  { f.toAlgHom.mapMatrix with
    map_star' := by intro X; ext i j; exact map_star f (X j i) }

private def ampHom (N : StarSubalgebra ℂ (Op L)) : Matrix ι ι N →⋆ₐ[ℂ] Op (V ι L) :=
  actHom.comp (entryHom N.subtype)

private def amp (N : StarSubalgebra ℂ (Op L)) : StarSubalgebra ℂ (Op (V ι L)) :=
  (ampHom (ι := ι) N).range

private lemma amp_mem (N : StarSubalgebra ℂ (Op L)) (x : Op (V ι L)) :
    x ∈ amp N ↔ ∀ i j, entry x i j ∈ N := by
  constructor
  · rintro ⟨A, rfl⟩ i j
    have h : entry (ampHom N A) i j = (A i j : Op L) := by
      ext z
      rw [entry_apply]
      exact act_single_input _ i j z
    change entry (ampHom N A) i j ∈ N
    rw [h]
    exact (A i j).property
  · intro h
    exact ⟨Matrix.of fun i j => ⟨entry x i j, h i j⟩, act_entry x⟩

private lemma matrix_action (N : StarSubalgebra ℂ (Op L)) (x : Op (V ι L)) :
    x ∈ amp N ↔ ∃ A : Matrix ι ι (Op L), (∀ i j, A i j ∈ N) ∧
      ∀ (w : V ι L) i, x w i = ∑ j, A i j (w j) := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A.map Subtype.val, fun i j => (A i j).property, act_apply _⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨Matrix.of fun i j => ⟨A i j, hA i j⟩, ?_⟩
    ext w i
    exact (act_apply _ w i).trans (h w i).symm

end MatrixOperators

section Amplification
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma entry_act (A : Matrix ι ι (Op L)) (i j : ι) :
    entry (act A) i j = A i j :=
  ContinuousLinearMap.ext fun x => (entry_apply _ i j x).trans (act_single_input A i j x)

private def diagHom : Op L →⋆ₐ[ℂ] Op (V ι L) :=
  actHom.comp
    { Matrix.scalarAlgHom ι ℂ with
      map_star' := by
        intro x
        ext i j
        simp only [Matrix.star_apply, Matrix.scalarAlgHom_apply, Matrix.scalar_apply]
        by_cases h : i = j <;> simp [h, eq_comm] }

private lemma diag_apply (T : Op L) (w : V ι L) (i : ι) : diagHom (ι := ι) (L := L) T w i = T (w i) := by
  change act (Matrix.scalar ι T) w i = _
  rw [act_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Matrix.scalar_apply, h.symm]
  · simp

private lemma diag_injective : Function.Injective (diagHom (ι := ι) (L := L)) := by
  intro x y h
  let i : ι := Classical.choice inferInstance
  ext z
  simpa only [diag_apply, PiLp.single_eq_same] using
    congrArg (fun T : Op (V ι L) => T (PiLp.single 2 i z) i) h

private def diagonal (N : StarSubalgebra ℂ (Op L)) : StarSubalgebra ℂ (Op (V ι L)) :=
  (diagHom.comp N.subtype).range

private def diagIso (N : StarSubalgebra ℂ (Op L)) : N ≃⋆ₐ[ℂ] diagonal (ι := ι) N :=
  StarAlgEquiv.ofInjective (diagHom.comp N.subtype) (diag_injective.comp Subtype.val_injective)

private lemma diag_mul_act (y : Op L) (A : Matrix ι ι (Op L)) :
    diagHom (ι := ι) (L := L) y * act A = act (Matrix.of fun i j => y * A i j) := by
  change actHom (ι := ι) (L := L) (Matrix.scalar ι y) * actHom (ι := ι) (L := L) A = actHom (ι := ι) (L := L) _
  rw [← map_mul]
  apply congrArg (actHom (ι := ι) (L := L))
  apply Matrix.ext
  intro i j
  exact Matrix.diagonal_mul (fun _ : ι => y) A i j

private lemma act_mul_diag (A : Matrix ι ι (Op L)) (y : Op L) :
    act A * diagHom (ι := ι) (L := L) y = act (Matrix.of fun i j => A i j * y) := by
  change actHom (ι := ι) (L := L) A * actHom (ι := ι) (L := L) (Matrix.scalar ι y) = actHom (ι := ι) (L := L) _
  rw [← map_mul]
  apply congrArg (actHom (ι := ι) (L := L))
  apply Matrix.ext
  intro i j
  exact Matrix.mul_diagonal (fun _ : ι => y) A i j

private lemma diag_commutes (N : StarSubalgebra ℂ (Op L)) (y : Op L)
    (hy : y ∈ Set.centralizer (N : Set (Op L))) :
    diagHom (ι := ι) (L := L) y ∈ Set.centralizer (amp (ι := ι) N : Set (Op (V ι L))) := by
  rintro x ⟨A, rfl⟩
  change act (A.map Subtype.val) * diagHom (ι := ι) (L := L) y = diagHom (ι := ι) (L := L) y * act (A.map Subtype.val)
  rw [act_mul_diag, diag_mul_act]
  apply congrArg act
  apply Matrix.ext
  intro i j
  exact hy (A i j : Op L) (A i j).property

private lemma amp_bicomm (N : StarSubalgebra ℂ (Op L))
    (hN : Set.centralizer (Set.centralizer (N : Set (Op L))) = N) :
    Set.centralizer (Set.centralizer (amp (ι := ι) N : Set (Op (V ι L)))) = (amp (ι := ι) N : Set (Op (V ι L))) := by
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro x hx
  rw [SetLike.mem_coe, amp_mem]
  intro i j
  rw [← SetLike.mem_coe, ← hN]
  intro y hy
  have h := hx (diagHom (ι := ι) (L := L) y) (diag_commutes N y hy)
  rw [← act_entry x] at h
  rw [diag_mul_act, act_mul_diag] at h
  exact congrArg (fun A : Matrix ι ι (Op L) => A i j) (act_injective h)

private def scalarHom : Matrix ι ι ℂ →⋆ₐ[ℂ] Op (V ι L) :=
  actHom.comp (entryHom (StarAlgHom.ofId ℂ (Op L)))

private def scalars : StarSubalgebra ℂ (Op (V ι L)) := (scalarHom (ι := ι) (L := L)).range

private lemma scalar_apply (A : Matrix ι ι ℂ) (w : V ι L) (i : ι) :
    scalarHom (ι := ι) (L := L) A w i = ∑ j, A i j • w j := by
  rw [show scalarHom (ι := ι) (L := L) A = act (A.map (algebraMap ℂ (Op L))) from rfl, act_apply]
  simp [Algebra.algebraMap_eq_smul_one]

private lemma scalars_le_amp (N : StarSubalgebra ℂ (Op L)) :
    scalars (ι := ι) (L := L) ≤ amp N := by
  rintro x ⟨A, rfl⟩
  rw [amp_mem]
  intro i j
  change entry (act (A.map (algebraMap ℂ (Op L)))) i j ∈ N
  rw [entry_act]
  exact N.algebraMap_mem _

private lemma scalar_action (x : Op (V ι L)) :
    x ∈ scalars (ι := ι) (L := L) ↔ ∃ A : Matrix ι ι ℂ, ∀ (w : V ι L) i, x w i = ∑ j, A i j • w j := by
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨A, scalar_apply A⟩
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    ext w i
    exact (scalar_apply A w i).trans (hA w i).symm

private lemma unit_matrix_eq (i j : ι) :
    scalarHom (L := L) (Matrix.single i j (1 : ℂ)) =
      act (Matrix.single i j (1 : Op L)) := by
  apply congrArg act
  apply Matrix.ext
  intro k l
  change algebraMap ℂ (Op L) (Matrix.single i j (1 : ℂ) k l) = _
  by_cases hk : k = i <;> by_cases hl : l = j <;>
    simp [Matrix.single, hk, hl, eq_comm]

private lemma matrix_units_commute_iff (A : Matrix ι ι (Op L)) (i₀ : ι)
    (h : ∀ i j, Matrix.single i j 1 * A = A * Matrix.single i j 1) :
    A = Matrix.scalar ι (A i₀ i₀) := by
  apply Matrix.ext
  intro i j
  by_cases hij : i = j
  · subst j
    simpa [Matrix.scalar_apply, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same]
      using (congrArg (fun B : Matrix ι ι (Op L) => B i i₀) (h i i₀)).symm
  · have hz : (A * Matrix.single i i (1 : Op L)) i j = 0 := by
      simp [Matrix.mul_apply, Matrix.single, hij]
    simpa [Matrix.scalar_apply, hij, Matrix.single_mul_apply_same, hz] using
      congrArg (fun B : Matrix ι ι (Op L) => B i j) (h i i)

private lemma amp_relative (N : StarSubalgebra ℂ (Op L)) (x : Op (V ι L)) (hx : x ∈ amp N)
    (hc : x ∈ Set.centralizer (scalars (ι := ι) (L := L) : Set (Op (V ι L)))) :
    ∃ y ∈ N, x = diagHom (ι := ι) (L := L) y := by
  let i₀ : ι := Classical.choice inferInstance
  let A := Matrix.of (entry x)
  have hxA : x = act A := (act_entry x).symm
  refine ⟨entry x i₀ i₀, (amp_mem N x).mp hx i₀ i₀, ?_⟩
  have h i j : act (Matrix.single i j (1 : Op L)) * act A =
      act A * act (Matrix.single i j (1 : Op L)) := by
    rw [← hxA, ← unit_matrix_eq]
    exact hc _ ⟨Matrix.single i j 1, rfl⟩
  have hA := matrix_units_commute_iff A i₀ (fun i j => by
    apply act_injective
    exact (map_mul (actHom (ι := ι) (L := L)) _ _).trans ((h i j).trans (map_mul (actHom (ι := ι) (L := L)) _ _).symm))
  exact hxA.trans (congrArg act hA)

private lemma amp_center (N : StarSubalgebra ℂ (Op L))
    (hN : ∀ x ∈ N, x ∈ Set.centralizer (N : Set (Op L)) → ∃ c : ℂ, x = c • (1 : Op L))
    (x : Op (V ι L)) (hx : x ∈ amp N) (hc : x ∈ Set.centralizer (amp (ι := ι) N : Set (Op (V ι L)))) :
    ∃ c : ℂ, x = c • (1 : Op (V ι L)) := by
  obtain ⟨y, hy, rfl⟩ := amp_relative N x hx (fun t ht => hc t (scalars_le_amp N ht))
  have hyc : y ∈ Set.centralizer (N : Set (Op L)) := by
    intro t ht
    change t ∈ N at ht
    apply diag_injective (ι := ι)
    rw [map_mul, map_mul]
    apply hc
    change diagHom (ι := ι) (L := L) t ∈ amp N
    rw [amp_mem]
    intro i j
    change entry (act (Matrix.scalar ι t)) i j ∈ N
    rw [entry_act]
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h, ht]
  obtain ⟨c, rfl⟩ := hN y hy hyc
  exact ⟨c, by rw [map_smul, map_one]⟩

end Amplification

section TracialAmplification
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma diag_bicomm (N : StarSubalgebra ℂ (Op L))
    (hN : Set.centralizer (Set.centralizer (N : Set (Op L))) = N) :
    Set.centralizer (Set.centralizer (diagonal (ι := ι) N : Set (Op (V ι L)))) = (diagonal (ι := ι) N : Set (Op (V ι L))) := by
  refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
  intro x hx
  have hxU : x ∈ Set.centralizer (scalars (ι := ι) (L := L) : Set (Op (V ι L))) := by
    rintro s ⟨A, rfl⟩
    apply hx
    rintro t ⟨y, rfl⟩
    ext w i
    change diagHom (ι := ι) (L := L) (y : Op L) (scalarHom (ι := ι) (L := L) A w) i = scalarHom (ι := ι) (L := L) A (diagHom (ι := ι) (L := L) (y : Op L) w) i
    simp only [diag_apply, scalar_apply, map_sum, map_smul]
  obtain ⟨y, _, rfl⟩ := amp_relative (⊤ : StarSubalgebra ℂ (Op L)) x
    ((amp_mem _ _).mpr (fun _ _ => trivial)) hxU
  have hy : y ∈ N := by
    rw [← SetLike.mem_coe, ← hN]
    intro z hz
    apply diag_injective (ι := ι)
    rw [map_mul, map_mul]
    apply hx
    rintro t ⟨a, rfl⟩
    change diagHom (ι := ι) (L := L) (a : Op L) * diagHom (ι := ι) (L := L) z = diagHom (ι := ι) (L := L) z * diagHom (ι := ι) (L := L) (a : Op L)
    rw [← map_mul, ← map_mul, hz _ a.property]
  exact ⟨⟨y, hy⟩, rfl⟩

private lemma diag_center (N : StarSubalgebra ℂ (Op L))
    (hN : ∀ x ∈ N, x ∈ Set.centralizer (N : Set (Op L)) → ∃ c : ℂ, x = c • (1 : Op L))
    (x : Op (V ι L)) (hx : x ∈ diagonal N)
    (hc : x ∈ Set.centralizer (diagonal (ι := ι) N : Set (Op (V ι L)))) :
    ∃ c : ℂ, x = c • (1 : Op (V ι L)) := by
  obtain ⟨y, rfl⟩ := hx
  have hy : (y : Op L) ∈ Set.centralizer (N : Set (Op L)) := by
    intro t ht
    apply diag_injective (ι := ι)
    rw [map_mul, map_mul]
    exact hc (diagHom (ι := ι) (L := L) t) ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨c, h⟩ := hN y y.property hy
  exact ⟨c, by change diagHom (ι := ι) (L := L) (y : Op L) = _; rw [h, map_smul, map_one]⟩

private def pack (N : StarSubalgebra ℂ (Op L)) : Matrix ι ι N →⋆ₐ[ℂ] Op (V ι (V ι L)) :=
  (ampHom (diagonal N)).comp (entryHom ((diagHom.comp N.subtype).rangeRestrict))

private lemma pack_range (N : StarSubalgebra ℂ (Op L)) :
    (pack (ι := ι) N).range = amp (diagonal (ι := ι) N) := by
  ext x
  constructor
  · rintro ⟨A, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨B, rfl⟩
    refine ⟨Matrix.of fun i j => (diagIso N).symm (B i j), ?_⟩
    let F := ampHom (ι := ι) (L := V ι L) (diagonal N)
    change F (Matrix.of fun i j => diagIso N ((diagIso N).symm (B i j))) = F B
    apply congrArg F
    apply Matrix.ext
    intro i j
    exact (diagIso N).apply_symm_apply (B i j)

private def rawVector (Ω : L) : V ι (V ι L) :=
  WithLp.toLp 2 fun i => PiLp.single 2 i Ω

private lemma pack_apply_raw (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (A : Matrix ι ι N) (i j : ι) :
    pack (ι := ι) N A (rawVector Ω) i j = (A i j : Op L) Ω := by
  change act (Matrix.of fun i j => diagHom (ι := ι) (L := L) (A i j : Op L)) (rawVector Ω) i j = _
  rw [act_apply, coord_sum]
  simp only [Matrix.of_apply]
  rw [Finset.sum_eq_single j]
  · rw [diag_apply]
    simp [rawVector]
  · intro k _ hk
    rw [diag_apply]
    change (A i k : Op L) ((PiLp.single 2 k Ω : V ι L) j) = 0
    rw [PiLp.single_eq_of_ne 2 hk.symm, map_zero]
  · simp

private lemma inner_single_coord (x : V ι L) (i : ι) (Ω : L) :
    ⟪x, PiLp.single 2 i Ω⟫_ℂ = ⟪x i, Ω⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hj
    rw [PiLp.single_eq_of_ne 2 hj, inner_zero_right]
  · simp

private lemma raw_trace_formula (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (A : Matrix ι ι N) :
    ⟪pack (ι := ι) N A (rawVector Ω), rawVector Ω⟫_ℂ = ∑ i, ⟪(A i i : Op L) Ω, Ω⟫_ℂ := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪pack (ι := ι) N A (rawVector Ω) i, PiLp.single 2 i Ω⟫_ℂ = _
  rw [inner_single_coord, pack_apply_raw]

private lemma raw_tracial (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (htr : ∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (x : Op (V ι (V ι L))) (hx : x ∈ amp (diagonal N))
    (y : Op (V ι (V ι L))) (hy : y ∈ amp (diagonal N)) :
    ⟪(x * y) (rawVector Ω), rawVector Ω⟫_ℂ = ⟪(y * x) (rawVector Ω), rawVector Ω⟫_ℂ := by
  rw [← pack_range] at hx hy
  obtain ⟨A, rfl⟩ := hx
  obtain ⟨B, rfl⟩ := hy
  let F := pack (ι := ι) N
  change ⟪(F A * F B) (rawVector Ω), rawVector Ω⟫_ℂ =
    ⟪(F B * F A) (rawVector Ω), rawVector Ω⟫_ℂ
  rw [← map_mul, ← map_mul]
  change ⟪pack (ι := ι) N (A * B) (rawVector Ω), rawVector Ω⟫_ℂ =
    ⟪pack (ι := ι) N (B * A) (rawVector Ω), rawVector Ω⟫_ℂ
  rw [raw_trace_formula, raw_trace_formula]
  have hsum (g : ι → N) :
      ⟪((∑ j, g j : N) : Op L) Ω, Ω⟫_ℂ = ∑ j, ⟪(g j : Op L) Ω, Ω⟫_ℂ := by
    change ⟪N.subtype (∑ j, g j) Ω, Ω⟫_ℂ = _
    rw [map_sum, _root_.sum_apply, sum_inner]
    rfl
  simp only [Matrix.mul_apply, hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact htr _ (A i j).property _ (B j i).property

private lemma raw_cyclic (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (hc : Dense {ξ : L | ∃ x ∈ N, ξ = x Ω}) :
    DenseRange (fun A : Matrix ι ι N => pack (ι := ι) N A (rawVector Ω)) := by
  have hd : DenseRange (fun x : N => (x : Op L) Ω) := by
    apply hc.mono
    rintro ξ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let f : (ι → N) → V ι L := fun a => WithLp.toLp 2 fun i => (a i : Op L) Ω
  have hf : DenseRange f :=
    (PiLp.homeomorph 2 (fun _ : ι => L)).symm.surjective.denseRange.comp
      (DenseRange.piMap (fun _ : ι => hd)) (PiLp.homeomorph 2 (fun _ : ι => L)).symm.continuous
  have hg : DenseRange (fun a : ι → ι → N => WithLp.toLp 2 fun i => f (a i)) :=
    (PiLp.homeomorph 2 (fun _ : ι => V ι L)).symm.surjective.denseRange.comp
      (DenseRange.piMap (fun _ : ι => hf))
      (PiLp.homeomorph 2 (fun _ : ι => V ι L)).symm.continuous
  apply hg.mono
  rintro _ ⟨a, rfl⟩
  refine ⟨Matrix.of a, ?_⟩
  ext i j
  exact pack_apply_raw N Ω (Matrix.of a) i j

private def traceScale (ι : Type) [Fintype ι] : ℂ := ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ)

private def traceVector (Ω : L) : V ι (V ι L) := traceScale ι • rawVector Ω

private lemma traceScale_ne : traceScale ι ≠ 0 := by
  have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  simp [traceScale, (Real.sqrt_pos.2 h).ne']

private lemma traceVector_norm (Ω : L) (hΩ : ‖Ω‖ = 1) :
    ‖(traceVector Ω : V ι (V ι L))‖ = 1 := by
  have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hraw : ‖(rawVector Ω : V ι (V ι L))‖ = Real.sqrt (Fintype.card ι : ℝ) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq h.le (norm_nonneg _)).2
    symm
    rw [PiLp.norm_sq_eq_of_L2]
    simp [rawVector, PiLp.norm_single, hΩ]
  rw [traceVector, norm_smul, hraw, traceScale, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), inv_mul_cancel₀ (Real.sqrt_pos.2 h).ne']

private lemma traceVector_tracial (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (htr : ∀ x ∈ N, ∀ y ∈ N, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (x : Op (V ι (V ι L))) (hx : x ∈ amp (diagonal N))
    (y : Op (V ι (V ι L))) (hy : y ∈ amp (diagonal N)) :
    ⟪(x * y) (traceVector Ω), traceVector Ω⟫_ℂ =
      ⟪(y * x) (traceVector Ω), traceVector Ω⟫_ℂ := by
  simp only [traceVector, map_smul, inner_smul_left, inner_smul_right, raw_tracial N Ω htr x hx y hy]

private lemma traceVector_cyclic (N : StarSubalgebra ℂ (Op L)) (Ω : L)
    (hc : Dense {ξ : L | ∃ x ∈ N, ξ = x Ω}) :
    Dense {ξ : V ι (V ι L) | ∃ x ∈ amp (diagonal N), ξ = x (traceVector Ω)} := by
  let e : V ι (V ι L) ≃ₜ V ι (V ι L) :=
    Homeomorph.smulOfNeZero (traceScale ι) (traceScale_ne (ι := ι))
  have hd := e.surjective.denseRange.comp (raw_cyclic (ι := ι) N Ω hc) e.continuous
  apply hd.mono
  rintro _ ⟨A, rfl⟩
  refine ⟨pack (ι := ι) N A, ?_, ?_⟩
  · rw [← pack_range]
    exact ⟨A, rfl⟩
  · exact (map_smul (pack (ι := ι) N A) _ _).symm

end TracialAmplification

section MinimalInProjections

open scoped ComplexOrder

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def MinimalIn (P : StarSubalgebra ℂ (Op E)) (p : Op E) : Prop :=
  ∀ q ∈ P, IsStarProjection q → q * p = q → q = 0 ∨ q = p

private lemma kerProjection_commutes (a y : Op E) (hy : Commute a y)
    (hys : Commute a (star y)) :
    letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
    Commute y a.ker.starProjection := by
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have hinv (t : Op E) (ht : Commute a t) (w : E) (hw : w ∈ a.ker) :
      t w ∈ a.ker := by
    change a (t w) = 0
    have he : a (t w) = t (a w) := DFunLike.congr_fun ht.eq w
    rw [he, show a w = 0 from hw, map_zero]
  change y * a.ker.starProjection = a.ker.starProjection * y
  ext w
  change y (a.ker.starProjection w) = a.ker.starProjection (y w)
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hinv y hy _ (a.ker.starProjection_apply_mem _))
  intro v hv
  rw [← map_sub, ← adjoint_inner_right]
  exact Submodule.starProjection_inner_eq_zero _ _ (hinv (star y) hys _ hv)

private def suppOp (a : Op E) : Op E := a.kerᗮ.starProjection

private lemma suppOp_proj (a : Op E) : IsStarProjection (suppOp a) :=
  isStarProjection_starProjection

private lemma suppOp_mem (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P) (a : Op E) (ha : a ∈ P) :
    suppOp a ∈ P := by
  rw [← SetLike.mem_coe, ← hP]
  intro y hy
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have hys := Set.star_mem_centralizer' (fun _ hz => P.star_mem' hz) hy
  have h := kerProjection_commutes a y (hy a ha) (hys a ha)
  change y * a.kerᗮ.starProjection = a.kerᗮ.starProjection * y
  rw [Submodule.starProjection_orthogonal, ← ContinuousLinearMap.one_def, mul_sub, sub_mul, mul_one, one_mul, h.eq]

private lemma suppOp_kill (a : Op E) (w : E) (hw : a w = 0) : suppOp a w = 0 := by
  exact (Submodule.starProjection_apply_eq_zero_iff a.kerᗮ).2 (Submodule.le_orthogonal_orthogonal _ hw)

private lemma mul_suppOp (a : Op E) : a * suppOp a = a := by
  letI : CompleteSpace a.ker := a.isClosed_ker.completeSpace_coe
  have h : a * a.ker.starProjection = 0 := by
    ext w
    exact a.ker.starProjection_apply_mem w
  change a * a.kerᗮ.starProjection = a
  rw [Submodule.starProjection_orthogonal, ← ContinuousLinearMap.one_def, mul_sub, mul_one, h, sub_zero]

private lemma suppOp_ne (a : Op E) (ha : a ≠ 0) : suppOp a ≠ 0 := by
  intro h
  apply ha
  simpa [h] using (mul_suppOp a).symm

private lemma suppOp_mul (a p : Op E) (hp : a * p = a) : suppOp a * p = suppOp a := by
  ext w
  have h : a (p w - w) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hp w
  have hk := suppOp_kill a (p w - w) h
  rw [map_sub, sub_eq_zero] at hk
  exact hk

private lemma minimal_support (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hm : MinimalIn P p) (a : Op E) (ha : a ∈ P) (han : a ≠ 0) (hap : a * p = a) :
    suppOp a = p :=
  (hm _ (suppOp_mem P hP a ha) (suppOp_proj a) (suppOp_mul a p hap)).resolve_left (suppOp_ne a han)

private def supportedAlgebra (P : StarSubalgebra ℂ (Op E)) (p : Op E)
    (hp : IsSelfAdjoint p) : NonUnitalStarSubalgebra ℝ (Op E) where
  carrier := {a | a ∈ P ∧ p * a = a ∧ a * p = a}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha, hpa, hap⟩ ⟨hb, hpb, hbp⟩
    exact ⟨P.add_mem ha hb, by rw [mul_add, hpa, hpb], by rw [add_mul, hap, hbp]⟩
  mul_mem' := by
    rintro a b ⟨ha, hpa, hap⟩ ⟨hb, hpb, hbp⟩
    exact ⟨P.mul_mem ha hb, by rw [← mul_assoc, hpa], by rw [mul_assoc, hbp]⟩
  smul_mem' := by
    rintro c a ⟨ha, hpa, hap⟩
    refine ⟨?_, by rw [mul_smul_comm, hpa], by rw [smul_mul_assoc, hap]⟩
    exact P.smul_mem ha (c : ℂ)
  star_mem' := by
    rintro a ⟨ha, hpa, hap⟩
    refine ⟨P.star_mem' ha, ?_, ?_⟩
    · simpa only [star_mul, hp.star_eq] using congrArg star hap
    · simpa only [star_mul, hp.star_eq] using congrArg star hpa

private lemma cfc_supported (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hp : IsSelfAdjoint p) (a : Op E) (ha : IsSelfAdjoint a)
    (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) (f : ℝ → ℝ) :
    cfcₙ f a ∈ supportedAlgebra P p hp := by
  have hclosedP : IsClosed (P : Set (Op E)) := hP ▸ Set.isClosed_centralizer _
  have hcl : IsClosed (supportedAlgebra P p hp : Set (Op E)) := by
    exact hclosedP.inter ((isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id))
  apply NonUnitalStarAlgebra.elemental.le_of_mem hcl (show a ∈ supportedAlgebra P p hp from ⟨haP, hal, har⟩)
  exact range_cfcₙ_subset ℝ ha ⟨f, rfl⟩

private lemma minimal_sign (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hpp : IsStarProjection p) (hm : MinimalIn P p)
    (a : Op E) (ha : IsSelfAdjoint a) (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) :
    0 ≤ a ∨ 0 ≤ -a := by
  let b := cfcₙ ((·⁺ : ℝ → ℝ)) a
  let c := cfcₙ ((·⁻ : ℝ → ℝ)) a
  have hbdef : b = a⁺ := rfl
  have hcdef : c = a⁻ := rfl
  have hb : b ∈ supportedAlgebra P p hpp.isSelfAdjoint :=
    cfc_supported P hP p hpp.isSelfAdjoint a ha haP hal har _
  have hc : c ∈ supportedAlgebra P p hpp.isSelfAdjoint :=
    cfc_supported P hP p hpp.isSelfAdjoint a ha haP hal har _
  change b ∈ P ∧ p * b = b ∧ b * p = b at hb
  change c ∈ P ∧ p * c = c ∧ c * p = c at hc
  by_cases hbz : b = 0
  · right
    rw [← CFC.posPart_sub_negPart a ha, ← hbdef, ← hcdef, hbz, zero_sub, neg_neg, hcdef]
    exact CFC.negPart_nonneg _
  · left
    have h := minimal_support P hP p hm b hb.1 hbz hb.2.2
    have hbc : b * c = 0 := by rw [hbdef, hcdef, CFC.posPart_mul_negPart]
    have hcz : c = 0 := by
      ext w
      have hk : b (c w) = 0 := DFunLike.congr_fun hbc w
      have hs := suppOp_kill b (c w) hk
      rw [h] at hs
      exact (DFunLike.congr_fun hc.2.1 w).symm.trans hs
    rw [← CFC.posPart_sub_negPart a ha, ← hbdef, ← hcdef, hcz, sub_zero, hbdef]
    exact CFC.posPart_nonneg _

private lemma positive_kill (a : Op E) (h : 0 ≤ a) (w : E)
    (hw : (⟪a w, w⟫_ℂ).re = 0) : a w = 0 := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
  change (⟪b.adjoint (b w), w⟫_ℂ).re = 0 at hw
  rw [adjoint_inner_left] at hw
  change RCLike.re (K := ℂ) ⟪b w, b w⟫_ℂ = 0 at hw
  rw [inner_self_eq_norm_sq] at hw
  have hz : b w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (b w)])
  change b.adjoint (b w) = 0
  rw [hz, map_zero]

private lemma minimal_scalar (P : StarSubalgebra ℂ (Op E))
    (hP : Set.centralizer (Set.centralizer (P : Set (Op E))) = P)
    (p : Op E) (hpP : p ∈ P) (hpp : IsStarProjection p) (hpn : p ≠ 0) (hm : MinimalIn P p)
    (a : Op E) (ha : IsSelfAdjoint a) (haP : a ∈ P) (hal : p * a = a) (har : a * p = a) :
    ∃ r : ℝ, a = (r : ℂ) • p := by
  have hp2 : p * p = p := hpp.isIdempotentElem
  have hex : ∃ t, p t ≠ 0 := by
    by_contra! h
    exact hpn (ContinuousLinearMap.ext h)
  obtain ⟨t, ht⟩ := hex
  let w := p t
  have hw : w ≠ 0 := ht
  have hpw : p w = w := DFunLike.congr_fun hp2 t
  let r := (⟪a w, w⟫_ℂ).re / ‖w‖ ^ 2
  let b := a - (r : ℂ) • p
  have hb : IsSelfAdjoint b := by
    exact ha.sub (by
      show star ((r : ℂ) • p) = _
      rw [star_smul, Complex.star_def, Complex.conj_ofReal, hpp.isSelfAdjoint.star_eq])
  have hbP : b ∈ P := P.sub_mem haP (P.smul_mem hpP _)
  have hbl : p * b = b := by dsimp [b]; rw [mul_sub, mul_smul_comm, hal, hp2]
  have hbr : b * p = b := by dsimp [b]; rw [sub_mul, smul_mul_assoc, har, hp2]
  have hbw : (⟪b w, w⟫_ℂ).re = 0 := by
    dsimp [b]
    rw [sub_apply, smul_apply, hpw, inner_sub_left]
    change (⟪a w, w⟫_ℂ - ⟪(r : ℂ) • w, w⟫_ℂ).re = 0
    rw [inner_smul_left, Complex.conj_ofReal, Complex.sub_re, Complex.mul_re]
    rw [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change (⟪a w, w⟫_ℂ).re - r * RCLike.re (K := ℂ) ⟪w, w⟫_ℂ = 0
    rw [inner_self_eq_norm_sq]
    apply sub_eq_zero.mpr
    symm
    exact (eq_div_iff_mul_eq (pow_ne_zero _ (norm_ne_zero_iff.mpr hw))).mp rfl
  have hk : b w = 0 := by
    rcases minimal_sign P hP p hpp hm b hb hbP hbl hbr with h | h
    · exact positive_kill b h w hbw
    · have hn : (⟪(-b) w, w⟫_ℂ).re = 0 := by simp [hbw]
      simpa using positive_kill (-b) h w hn
  refine ⟨r, sub_eq_zero.mp ?_⟩
  by_contra hn
  have hs := suppOp_kill b w hk
  rw [minimal_support P hP p hm b hbP hn hbr, hpw] at hs
  exact hw hs

end MinimalInProjections

section Corners
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma star_single_matrix {A : Type} [AddMonoid A] [StarAddMonoid A]
    (i j : ι) (a : A) : star (Matrix.single i j a) = Matrix.single j i (star a) := by
  exact Matrix.conjTranspose_single _ _ _

private def place (i : ι) (x : Op L) : Op (V ι L) := actHom (ι := ι) (L := L) (Matrix.single i i x)

private lemma place_inj (i : ι) : Function.Injective (place (L := L) i) := by
  intro a b h
  simpa using congrArg (fun X : Matrix ι ι (Op L) => X i i) (act_injective h)

private lemma place_zero (i : ι) : place (L := L) i 0 = 0 := by
  simp [place]

private lemma place_mul (i : ι) (x y : Op L) : place i (x * y) = place i x * place i y := by
  rw [place, place, place, ← map_mul, Matrix.single_mul_single_same]

private lemma place_star (i : ι) (x : Op L) : place i (star x) = star (place i x) := by
  rw [place, place, ← map_star, star_single_matrix]

private lemma place_proj (i : ι) {x : Op L} : IsStarProjection (place i x) ↔ IsStarProjection x := by
  constructor
  · intro h
    exact ⟨place_inj i (by rw [place_mul]; exact h.isIdempotentElem),
      place_inj i (by rw [place_star]; exact h.isSelfAdjoint.star_eq)⟩
  · intro h
    exact ⟨by change place i x * place i x = place i x; rw [← place_mul, h.isIdempotentElem.eq],
      by change star (place i x) = place i x; rw [← place_star, h.isSelfAdjoint.star_eq]⟩

private lemma place_mem (N : StarSubalgebra ℂ (Op L)) (i : ι) (x : Op L) (hx : x ∈ N) :
    place i x ∈ amp N := by
  rw [amp_mem]
  intro k l
  change entry (act (Matrix.single i i x)) k l ∈ N
  rw [entry_act]
  simp only [Matrix.single_apply]
  split
  · exact hx
  · exact N.zero_mem

private lemma place_apply (i : ι) (w : V ι L) (k : ι) :
    place i (1 : Op L) w k = if k = i then w k else 0 := by
  change act (Matrix.single i i (1 : Op L)) w k = _
  rw [act_apply]
  by_cases hk : k = i
  · subst k
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.single, Ne.symm hj]
    · simp
  · simp [Matrix.single, hk, Ne.symm hk]

private lemma place_extract (i : ι) (q : Op (V ι L))
    (hl : place i (1 : Op L) * q = q) (hr : q * place i (1 : Op L) = q) :
    q = place i (entry q i i) := by
  have heq : place i (1 : Op L) * q * place i (1 : Op L) = q := by rw [hl, hr]
  have h : place i (1 : Op L) * q * place i (1 : Op L) = place i (entry q i i) := by
    conv_lhs => rw [← act_entry q]
    change actHom (ι := ι) (L := L) (Matrix.single i i 1) * actHom (ι := ι) (L := L) (Matrix.of (entry q)) *
      actHom (ι := ι) (L := L) (Matrix.single i i 1) = actHom (ι := ι) (L := L) (Matrix.single i i (entry q i i))
    rw [← map_mul, ← map_mul, Matrix.single_mul_mul_single, one_mul, mul_one]
    rfl
  exact heq.symm.trans h

private lemma min_corner_transfer (P : StarSubalgebra ℂ (Op L)) (p x : Op L)
    (hmin : MinimalIn P p) (hx : x ∈ P)
    (hxp : x * p = x) (hpx : p * star x = star x)
    (r : ℝ) (hr : r ≠ 0) (hxx : star x * x = (r : ℂ) • p) :
    let q := (r : ℂ)⁻¹ • (x * star x)
    q ∈ P ∧ IsStarProjection q ∧ MinimalIn P q ∧ (p ≠ 0 → q ≠ 0) := by
  intro q
  let c : ℂ := (r : ℂ)⁻¹
  let y := c • star x
  have hc : star c = c := by simp [c, Complex.star_def]
  have hy : y ∈ P := P.smul_mem (P.star_mem' hx) _
  have hyx : y * x = p := by
    rw [show y * x = c • (star x * x) by simp [y, smul_mul_assoc],
      hxx, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hr), one_smul]
  have hxy : x * y = q := by simp [y, q, c, mul_smul_comm]
  have hyq : p * y = y := by simp [y, mul_smul_comm, hpx]
  have hqs : star q = q := by
    change star (c • (x * star x)) = _
    rw [star_smul, hc, star_mul, star_star]
  have hq2 : q * q = q := by
    rw [← hxy, mul_assoc, ← mul_assoc y x y, hyx, hyq]
  refine ⟨hxy ▸ P.mul_mem hx hy, ⟨hq2, hqs⟩, ?_, ?_⟩
  · intro t ht htp htq
    have hqt : q * t = t := by
      simpa only [star_mul, hqs, htp.isSelfAdjoint.star_eq] using congrArg star htq
    let u := y * t * x
    have hus : star u = u := by
      simp [u, y, star_mul, star_smul, hc, htp.isSelfAdjoint.star_eq,
        smul_mul_assoc, mul_smul_comm, mul_assoc]
    have hu2 : u * u = u := by
      change (y * t * x) * (y * t * x) = y * t * x
      calc
        _ = y * (t * (x * y) * t) * x := by noncomm_ring
        _ = _ := by rw [hxy, htq, htp.isIdempotentElem.eq]
    have hup : u * p = u := by dsimp only [u]; rw [mul_assoc, hxp]
    have hre : x * u * y = t := by
      calc
        _ = (x * y) * t * (x * y) := by dsimp [u]; noncomm_ring
        _ = t := by rw [hxy, hqt, htq]
    rcases hmin u (P.mul_mem (P.mul_mem hy ht) hx) ⟨hu2, hus⟩ hup with huz | hup
    · left
      simpa [huz] using hre.symm
    · right
      rw [hup, hxp, hxy] at hre
      exact hre.symm
  · intro hpn hqz
    have : y * q * x = p := by
      rw [← hxy, ← mul_assoc y x y, hyx, hyq, hyx]
    rw [hqz, mul_zero, zero_mul] at this
    exact hpn this.symm

private lemma amp_diffuse (N : StarSubalgebra ℂ (Op L))
    (hN : Set.centralizer (Set.centralizer (N : Set (Op L))) = N)
    (hn : ¬ ∃ p ∈ N, IsStarProjection p ∧ p ≠ 0 ∧ MinimalIn N p) :
    ¬ ∃ p ∈ amp (ι := ι) N, IsStarProjection p ∧ p ≠ 0 ∧ MinimalIn (amp N) p := by
  rintro ⟨p, hpP, hp, hpn, hmin⟩
  have hex : ∃ i : ι, place i (1 : Op L) * p ≠ 0 := by
    by_contra! h
    apply hpn
    ext w i
    simpa only [ContinuousLinearMap.mul_def, comp_apply, place_apply, if_pos rfl, ite_true, zero_apply] using
      congrArg (fun T : Op (V ι L) => T w i) (h i)
  obtain ⟨i, hi⟩ := hex
  let P := amp (ι := ι) N
  let e := place i (1 : Op L)
  let x := e * p
  have h1 : IsStarProjection (1 : Op L) :=
    ⟨by change (1 : Op L) * 1 = 1; exact mul_one _, IsSelfAdjoint.one _⟩
  have he : IsStarProjection e := (place_proj i).2 h1
  have hx : x ∈ P := P.mul_mem (place_mem N i 1 N.one_mem) hpP
  have hxp : x * p = x := by dsimp only [x]; rw [mul_assoc, hp.isIdempotentElem.eq]
  have hpx : p * star x = star x := by
    simpa only [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hxp
  have hpstar : IsSelfAdjoint (star x * x) := by simp [IsSelfAdjoint, star_mul]
  have hxxr : (star x * x) * p = star x * x := by rw [mul_assoc, hxp]
  have hxxl : p * (star x * x) = star x * x := by rw [← mul_assoc, hpx]
  obtain ⟨r, hr⟩ := minimal_scalar P (amp_bicomm N hN) p hpP hp hpn hmin
    (star x * x) hpstar (P.mul_mem (P.star_mem' hx) hx) hxxl hxxr
  have hrn : r ≠ 0 := by
    intro hz
    have hz' : star x * x = 0 := by simp [hr, hz]
    exact hi ((CStarRing.star_mul_self_eq_zero_iff x).1 hz')
  let q := (r : ℂ)⁻¹ • (x * star x)
  obtain ⟨hqP, hq, hqm, hqn⟩ := min_corner_transfer P p x hmin hx hxp hpx r hrn hr
  change q ∈ P at hqP
  change IsStarProjection q at hq
  change MinimalIn P q at hqm
  change p ≠ 0 → q ≠ 0 at hqn
  have hex' : e * x = x := by dsimp only [x]; rw [← mul_assoc, he.isIdempotentElem.eq]
  have hel : e * q = q := by dsimp only [q]; rw [mul_smul_comm, ← mul_assoc, hex']
  have her : q * e = q := by
    simpa only [star_mul, he.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congrArg star hel
  have hrepr : q = place i (entry q i i) := place_extract i q hel her
  let a := entry q i i
  have haP : a ∈ N := (amp_mem N q).1 hqP i i
  have hap : IsStarProjection a := (place_proj i).1 (hrepr ▸ hq)
  have han : a ≠ 0 := by
    intro hz
    apply hqn hpn
    rw [hrepr, show entry q i i = 0 from hz, place_zero]
  apply hn
  refine ⟨a, haP, hap, han, ?_⟩
  intro b hb hbp hba
  have hh : place i b * q = place i b := by rw [hrepr, ← place_mul, hba]
  rcases hqm (place i b) (place_mem N i b hb) ((place_proj i).2 hbp) hh with h | h
  · exact Or.inl (place_inj i (h.trans (place_zero i).symm))
  · exact Or.inr (place_inj i (h.trans hrepr))

private lemma diag_diffuse (N : StarSubalgebra ℂ (Op L))
    (hn : ¬ ∃ p ∈ N, IsStarProjection p ∧ p ≠ 0 ∧ MinimalIn N p) :
    ¬ ∃ p ∈ diagonal (ι := ι) N, IsStarProjection p ∧ p ≠ 0 ∧ MinimalIn (diagonal N) p := by
  rintro ⟨p, ⟨a, rfl⟩, hp, hpn, hm⟩
  change IsStarProjection (diagHom (ι := ι) (L := L) (a : Op L)) at hp
  apply hn
  refine ⟨a, a.property, ⟨?_, ?_⟩, ?_, ?_⟩
  · change (a : Op L) * a = a
    exact diag_injective (ι := ι) ((map_mul (diagHom (ι := ι) (L := L)) _ _).trans hp.isIdempotentElem.eq)
  · exact diag_injective (ι := ι) ((map_star (diagHom (ι := ι) (L := L)) _).trans hp.isSelfAdjoint.star_eq)
  · intro hz
    apply hpn
    change diagHom (ι := ι) (L := L) (a : Op L) = 0
    rw [hz, map_zero]
  · intro b hb hbp hba
    have hbp' : IsStarProjection (diagHom (ι := ι) (L := L) b) :=
      ⟨by change diagHom (ι := ι) (L := L) b * diagHom (ι := ι) (L := L) b = diagHom (ι := ι) (L := L) b; rw [← map_mul, hbp.isIdempotentElem.eq],
       by change star (diagHom (ι := ι) (L := L) b) = diagHom (ι := ι) (L := L) b; rw [← map_star, hbp.isSelfAdjoint.star_eq]⟩
    have heq : diagHom (ι := ι) (L := L) b * diagHom (ι := ι) (L := L) (a : Op L) = diagHom (ι := ι) (L := L) b := by rw [← map_mul, hba]
    rcases hm (diagHom (ι := ι) (L := L) b) ⟨⟨b, hb⟩, rfl⟩ hbp' heq with h | h
    · exact Or.inl (diag_injective (ι := ι) (h.trans (map_zero (diagHom (ι := ι) (L := L))).symm))
    · exact Or.inr (diag_injective (ι := ι) h)

end Corners

section FinalModel
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma star_action_norm (P : StarSubalgebra ℂ (Op E)) (Ω : E)
    (ht : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (a : Op E) (ha : a ∈ P) : ‖star a Ω‖ = ‖a Ω‖ := by
  have h := ht (star a) (P.star_mem' ha) a ha
  have h₁ : ⟪(star a * a) Ω, Ω⟫_ℂ = ⟪a Ω, a Ω⟫_ℂ := adjoint_inner_left a Ω (a Ω)
  have h₂ : ⟪(a * star a) Ω, Ω⟫_ℂ = ⟪star a Ω, star a Ω⟫_ℂ := by
    simpa only [star_star] using
      (show ⟪(star (star a) * star a) Ω, Ω⟫_ℂ = _ from
        adjoint_inner_left (star a) Ω (star a Ω))
  rw [h₁, h₂] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [inner_self_eq_norm_sq] using (congrArg (RCLike.re (K := ℂ)) h).symm

private lemma cyclic_tracial_finite (P : StarSubalgebra ℂ (Op E)) (Ω : E)
    (ht : ∀ x ∈ P, ∀ y ∈ P, ⟪(x * y) Ω, Ω⟫_ℂ = ⟪(y * x) Ω, Ω⟫_ℂ)
    (hd : Dense {ξ : E | ∃ x ∈ P, ξ = x Ω}) :
    ∀ v ∈ P, star v * v = 1 → v * star v = 1 := by
  intro v hv h₁
  let a : Op E := 1 - v * star v
  have ha : a ∈ P := P.sub_mem P.one_mem (P.mul_mem hv (P.star_mem' hv))
  have hnorm : ‖star v Ω‖ = ‖Ω‖ :=
    (star_action_norm P Ω ht v hv).trans ((v.norm_map_iff_adjoint_comp_self.mpr h₁) Ω)
  have ha2 : star a * a = a := by
    have h : v * star v * (v * star v) = v * star v := by
      rw [mul_assoc, ← mul_assoc (star v) v (star v), h₁, one_mul]
    have hs : star a = a := by simp [a, star_sub, star_mul]
    rw [hs]
    change (1 - v * star v) * (1 - v * star v) = 1 - v * star v
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, h, sub_self, sub_zero]
  have haΩ : a Ω = 0 := by
    have h : ⟪a Ω, a Ω⟫_ℂ = ⟪a Ω, Ω⟫_ℂ := by
      have he : ⟪(star a * a) Ω, Ω⟫_ℂ = ⟪a Ω, a Ω⟫_ℂ := adjoint_inner_left a Ω (a Ω)
      rw [ha2] at he
      exact he.symm
    have hz : ⟪a Ω, Ω⟫_ℂ = 0 := by
      rw [show a Ω = Ω - v (star v Ω) by rfl, inner_sub_left, ← adjoint_inner_right v, ← ContinuousLinearMap.star_eq_adjoint,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm, sub_self]
    exact inner_self_eq_zero.mp (h.trans hz)
  have hstarΩ : star a Ω = 0 :=
    norm_eq_zero.mp (by rw [star_action_norm P Ω ht a ha, haΩ, norm_zero])
  have hkill : ∀ x ∈ P, a (x Ω) = 0 := by
    intro x hx
    have h := star_action_norm P Ω ht (a * x) (P.mul_mem ha hx)
    rw [star_mul] at h
    change ‖star x (star a Ω)‖ = ‖a (x Ω)‖ at h
    rw [hstarΩ, map_zero, norm_zero] at h
    exact norm_eq_zero.mp h.symm
  have hz : a = 0 := by
    ext w
    change a w = 0
    have hm : w ∈ closure {ξ : E | ∃ x ∈ P, ξ = x Ω} := by
      rw [hd.closure_eq]
      trivial
    refine closure_minimal (t := {ξ : E | a ξ = 0}) ?_ (isClosed_eq a.continuous continuous_const) hm
    rintro _ ⟨x, hx, rfl⟩
    exact hkill x hx
  exact (sub_eq_zero.mp hz).symm

end FinalModel

section ScalarCorner
variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

private lemma scalar_injective (u : L) (hu : u ≠ 0) :
    Function.Injective (scalarHom (ι := ι) (L := L)) := by
  intro A B h
  ext i j
  apply smul_left_injective ℂ hu
  have hAt (C : Matrix ι ι ℂ) : scalarHom (ι := ι) (L := L) C (PiLp.single 2 j u) i = C i j • u := by
    rw [scalar_apply, Finset.sum_eq_single j]
    · rw [PiLp.single_eq_same]
    · intro k _ hk
      rw [PiLp.single_eq_of_ne 2 hk, smul_zero]
    · simp
  change A i j • u = B i j • u
  rw [← hAt, ← hAt, h]

private def matrixReindex {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : κ ≃ ι) : Matrix κ κ ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ f with
    map_smul' := map_smul (Matrix.reindexAlgEquiv ℂ ℂ f)
    map_star' := by intro A; ext i j; rfl }

private lemma reindex_single_diag {κ : Type} [Fintype κ] [DecidableEq κ] (f : κ ≃ ι) (j : κ) :
    matrixReindex f (Matrix.single j j (1 : ℂ)) = Matrix.single (f j) (f j) 1 := by
  ext a b
  change Matrix.single j j (1 : ℂ) (f.symm a) (f.symm b) = _
  have he (i : ι) : j = f.symm i ↔ f j = i := by
    exact (Equiv.apply_eq_iff_eq f).symm.trans (by rw [f.apply_symm_apply])
  simp only [Matrix.single, Matrix.of_apply, he]

private lemma corner_trace (Ω : L) (hΩ : ‖Ω‖ = 1) (i : ι) :
    (⟪place i (1 : Op (V ι L)) (traceVector Ω), traceVector Ω⟫_ℂ).re = 1 / (Fintype.card ι : ℝ) := by
  have hraw : ⟪place i (1 : Op (V ι L)) (rawVector Ω), rawVector Ω⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · rw [place_apply, if_pos rfl, inner_self_eq_norm_sq_to_K]
      change ((‖(PiLp.single 2 i Ω : V ι L)‖ : ℝ) : ℂ) ^ 2 = _
      simp [PiLp.norm_single, hΩ]
    · intro j _ hj
      rw [place_apply, if_neg hj, inner_zero_left]
    · simp
  have h : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  rw [traceVector, map_smul, inner_smul_left, inner_smul_right, hraw, mul_one]
  let r : ℝ := (Real.sqrt (Fintype.card ι : ℝ))⁻¹
  change (star (r : ℂ) * (r : ℂ)).re = _
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  change (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * (Real.sqrt (Fintype.card ι : ℝ))⁻¹ = _
  rw [← mul_inv, ← pow_two, Real.sq_sqrt h.le, one_div]

end ScalarCorner

private abbrev Rows (n : ℕ) := Bool × Bool × Option (Fin n)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
  classical
  intro L _ _ _ _ N Ω h n
  obtain ⟨hΩ, ht, hd, hb, hf, hm, _⟩ := h
  let ι := Rows n
  let i₀ : ι := (false, false, none)
  letI : Nonempty ι := ⟨i₀⟩
  let D : StarSubalgebra ℂ (Op (V ι L)) := diagonal N
  let P : StarSubalgebra ℂ (Op (V ι (V ι L))) := amp D
  let U : StarSubalgebra ℂ (Op (V ι (V ι L))) := scalars
  let e : Op (V ι (V ι L)) := place i₀ 1
  let α : N ≃⋆ₐ[ℂ] D := diagIso N
  let ω : V ι (V ι L) := traceVector Ω
  have hα : ∀ x : N, (α x : Op (V ι L)) = diagHom (ι := ι) (L := L) (x : Op L) := fun _ => rfl
  have hNorm (x : N) : ‖(α x : Op (V ι L))‖ = ‖(x : Op L)‖ := by
    rw [hα]
    apply le_antisymm
    · apply opNorm_le_bound _ (norm_nonneg _)
      intro w
      apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [diag_apply, ← mul_pow]
      gcongr
      exact (x : Op L).le_opNorm (w i)
    · apply opNorm_le_bound _ (norm_nonneg _)
      intro w
      calc
        ‖(x : Op L) w‖ = ‖diagHom (ι := ι) (L := L) (x : Op L) (PiLp.single 2 i₀ w) i₀‖ := by simp [diag_apply]
        _ ≤ ‖(diagHom (ι := ι) (L := L) (x : Op L) : Op (V ι L)) (PiLp.single 2 i₀ w)‖ :=
          PiLp.norm_apply_le (p := 2) (β := fun _ : ι => L) _ _
        _ ≤ ‖(diagHom (ι := ι) (L := L) (x : Op L) : Op (V ι L))‖ * ‖(PiLp.single 2 i₀ w : V ι L)‖ := le_opNorm _ _
        _ = _ := by rw [PiLp.norm_single 2 (fun _ : ι => L) i₀]
  have hbD := diag_bicomm (ι := ι) N hb
  have htr := traceVector_tracial (ι := ι) N Ω ht
  have hcyc := traceVector_cyclic (ι := ι) N Ω hd
  have huv : (PiLp.single 2 i₀ Ω : V ι L) ≠ 0 := by
    intro h
    have hz := congrArg (fun v : V ι L => v i₀) h
    simp only [PiLp.single_eq_same, PiLp.zero_apply] at hz
    simp [hz] at hΩ
  let ρ := Fintype.equivFin ι
  let j := ρ i₀
  let β : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ ≃⋆ₐ[ℂ] U :=
    (matrixReindex ρ.symm).trans (StarAlgEquiv.ofInjective (scalarHom (ι := ι) (L := V ι L)) (scalar_injective _ huv))
  have heβ : (β (Matrix.single j j 1) : Op (V ι (V ι L))) = e := by
    change scalarHom (ι := ι) (L := V ι L) (matrixReindex ρ.symm (Matrix.single j j 1)) = place i₀ 1
    rw [reindex_single_diag, unit_matrix_eq]
    simp [j, place, actHom]
  refine ⟨D, α, P, U, ω, e, ?_, hNorm, ?_⟩
  · intro x
    rw [hα]
    ext w i : 2
    exact (diag_apply _ _ _).trans
      (OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.lift_apply _ _ _).symm
  refine ⟨?_, ?_, scalar_action, matrix_action D, ?_, ?_⟩
  · exact ⟨traceVector_norm Ω hΩ, htr, hcyc, amp_bicomm D hbD,
      amp_center D (diag_center N hf), amp_diffuse D hbD (diag_diffuse N hm),
      cyclic_tracial_finite P ω htr hcyc⟩
  · exact ⟨scalars_le_amp D, Fintype.card_pos, β, j, heβ.symm, heβ ▸ (β (Matrix.single j j 1)).property,
      (place_proj i₀).2 ⟨by change (1 : Op (V ι L)) * 1 = 1; exact mul_one _, IsSelfAdjoint.one _⟩, corner_trace Ω hΩ i₀⟩
  · intro w i
    exact place_apply i₀ w i
  · intro x hx hu
    obtain ⟨y, hy, rfl⟩ := amp_relative D x hx hu
    refine ⟨y, hy, ?_⟩
    ext w i : 2
    exact (diag_apply _ _ _).trans
      (OMA.R_mo_478297_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.lift_apply _ _ _).symm

end
