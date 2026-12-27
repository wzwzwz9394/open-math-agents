import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3

open CategoryTheory Limits AlgebraicTopology
open scoped Simplicial unitInterval

noncomputable section

private abbrev RH (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℝ :=
  ((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj X

private abbrev Sing (X : TopCat.{0}) := TopCat.toSSet.obj X

private abbrev Simplex (X : TopCat.{0}) (n : ℕ) := (Sing X).obj (Opposite.op ⦋n⦌)

private abbrev Std (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

private def equiv (X : TopCat.{0}) (n : ℕ) :
    Simplex X n ≃ C(Std n, X) := X.toSSetObjEquiv (Opposite.op ⦋n⦌)

private theorem equiv_face {X : TopCat.{0}} {n : ℕ} (s : Simplex X (n + 1))
    (i : Fin (n + 2)) (w : Std n) :
    equiv X n ((Sing X).δ i s) w =
      equiv X (n + 1) s (stdSimplex.map (SimplexCategory.δ i) w) := rfl

private def mix {n : ℕ} (a : Fin (n + 1) → I) : C(Std n, I) where
  toFun z := ⟨∑ i, z.val i * (a i : ℝ), by
    refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (z.2.1 i) (a i).2.1), ?_⟩
    calc
      _ ≤ ∑ i, z.val i := Finset.sum_le_sum (fun i _ =>
        mul_le_of_le_one_right (z.2.1 i) (a i).2.2)
      _ = 1 := z.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

private theorem mix_face {n : ℕ} (a : Fin (n+2) → I) (i : Fin (n+2)) (z : Std n) :
    mix a (stdSimplex.map (SimplexCategory.δ i) z) = mix (a ∘ i.succAbove) z := by
  apply Subtype.ext
  change ∑ j, (stdSimplex.map (SimplexCategory.δ i) z) j * (a j : ℝ) =
    ∑ j, z.val j * (a (i.succAbove j) : ℝ)
  classical
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  conv_rhs =>
    rw [← Finset.sum_fiberwise Finset.univ (fun j => (SimplexCategory.δ i) j)
      (fun j => z.val j * (a (i.succAbove j) : ℝ))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
  have he : i.succAbove k = j := (Finset.mem_filter.mp hk).2
  rw [he]; rfl

private def triangle {X : TopCat.{0}} (f : C(I × I, X)) (a b : Fin 3 → I) : Simplex X 2 :=
  (equiv X 2).symm (f.comp ⟨fun z => (mix a z, mix b z),
    (mix a).continuous.prodMk (mix b).continuous⟩)

private def edge {X : TopCat.{0}} (f : C(I, X)) : Simplex X 1 :=
  (equiv X 1).symm (f.comp ⟨stdSimplexHomeomorphUnitInterval,
    stdSimplexHomeomorphUnitInterval.continuous⟩)

private def constantEdge (X : TopCat.{0}) (x : X) : Simplex X 1 :=
  edge (ContinuousMap.const _ x)

private theorem mix_apply_pair (a b : I) (z : Std 1) :
    ((mix ![a, b] z : I) : ℝ) = (1 - z.val 1) * (a : ℝ) + z.val 1 * (b : ℝ) := by
  let f (i : Fin 2) := z.val i * ((![a, b] : Fin 2 → I) i : ℝ)
  have hz : z.val 0 + z.val 1 = 1 := stdSimplex.add_eq_one z
  change ∑ i : Fin 2, f i = _
  rw [Fin.sum_univ_two]
  change z.val 0 * (a : ℝ) + z.val 1 * (b : ℝ) = _
  rw [show z.val 0 = 1 - z.val 1 by linarith]

private theorem mix_pair_const (a : I) (z : Std 1) : mix ![a, a] z = a := by
  apply Subtype.ext
  rw [mix_apply_pair]
  ring

private theorem mix_pair_id (z : Std 1) :
    mix ![0, 1] z = stdSimplexHomeomorphUnitInterval z := by
  apply Subtype.ext
  rw [mix_apply_pair]
  change (1 - z.val 1) * 0 + z.val 1 * 1 = z.val 1
  ring

private theorem triangle_face {X : TopCat.{0}} (f : C(I × I, X)) (a b : Fin 3 → I)
    (i : Fin 3) (v : Std 1) :
    equiv X 1 ((Sing X).δ i (triangle f a b)) v =
      f (mix ![a (i.succAbove 0), a (i.succAbove 1)] v,
        mix ![b (i.succAbove 0), b (i.succAbove 1)] v) := by
  rw [equiv_face, triangle, Equiv.apply_symm_apply]
  change f (mix a _, mix b _) = _
  rw [mix_face, mix_face]
  have table (c : Fin 3 → I) :
      c ∘ i.succAbove = ![c (i.succAbove 0), c (i.succAbove 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [table a, table b]

private theorem edge_apply {X : TopCat.{0}} (p : C(I, X)) (v : Std 1) :
    equiv X 1 (edge p) v = p (stdSimplexHomeomorphUnitInterval v) := by
  rw [edge, Equiv.apply_symm_apply]; rfl

private theorem triangle_edge {X : TopCat.{0}} (f : C(I × I, X)) (a b : Fin 3 → I)
    (i : Fin 3) (p : C(I, X))
    (h : ∀ z : Std 1, f (mix ![a (i.succAbove 0), a (i.succAbove 1)] z,
      mix ![b (i.succAbove 0), b (i.succAbove 1)] z) = p (stdSimplexHomeomorphUnitInterval z)) :
    (Sing X).δ i (triangle f a b) = edge p := by
  apply (equiv X 1).injective
  apply ContinuousMap.ext
  intro z
  rw [triangle_face, edge_apply]
  exact h z

private theorem edge_const_zero {X : TopCat.{0}} {A : Type} [AddCommGroup A]
    (w : Simplex X 1 → A)
    (hw : ∀ s : Simplex X 2, w ((Sing X).δ 0 s) - w ((Sing X).δ 1 s) +
          w ((Sing X).δ 2 s) = 0) (x : X) :
    w (constantEdge X x) = 0 := by
  let f : C(I × I, X) := ContinuousMap.const _ x
  have h (i : Fin 3) : (Sing X).δ i (triangle f ![0,0,0] ![0,0,0]) = constantEdge X x :=
    triangle_edge _ _ _ _ _ (fun _ => rfl)
  simpa only [h, sub_self, zero_add] using hw (triangle f ![0,0,0] ![0,0,0])

-- The two triangles in a path homotopy have a common diagonal.
-- Their other vertical edges are constant because the endpoints are fixed.
private theorem edge_homotopic {X : TopCat.{0}} {A : Type} [AddCommGroup A]
    (w : Simplex X 1 → A)
    (hw : ∀ s : Simplex X 2, w ((Sing X).δ 0 s) - w ((Sing X).δ 1 s) +
          w ((Sing X).δ 2 s) = 0)
    {x y : X} {p q : Path x y} (H : p.Homotopy q) :
    w (edge p.toContinuousMap) = w (edge q.toContinuousMap) := by
  let f : C(I × I, X) := ⟨H, H.continuous⟩
  let diag : C(I, X) := f.comp ⟨fun t => (t,t), continuous_id.prodMk continuous_id⟩
  let s := triangle f ![0,0,1] ![0,1,1]
  let t := triangle f ![0,1,1] ![0,0,1]
  have hs0 : (Sing X).δ 0 s = constantEdge X y := by
    apply triangle_edge
    intro z
    change H (mix ![0,1] z, mix ![1,1] z) = y
    rw [mix_pair_const, H.target]
  have hs1 : (Sing X).δ 1 s = edge diag := by
    apply triangle_edge
    intro z
    change f (mix ![0,1] z, mix ![0,1] z) = f (_, _)
    rw [mix_pair_id]
  have hs2 : (Sing X).δ 2 s = edge p.toContinuousMap := by
    apply triangle_edge
    intro z
    change H (mix ![0,0] z, mix ![0,1] z) = p _
    rw [mix_pair_const, mix_pair_id, H.apply_zero]
    rfl
  have ht0 : (Sing X).δ 0 t = edge q.toContinuousMap := by
    apply triangle_edge
    intro z
    change H (mix ![1,1] z, mix ![0,1] z) = q _
    rw [mix_pair_const, mix_pair_id, H.apply_one]
    rfl
  have ht1 : (Sing X).δ 1 t = edge diag := by
    apply triangle_edge
    intro z
    change f (mix ![0,1] z, mix ![0,1] z) = f (_, _)
    rw [mix_pair_id]
  have ht2 : (Sing X).δ 2 t = constantEdge X x := by
    apply triangle_edge
    intro z
    change H (mix ![0,1] z, mix ![0,0] z) = x
    rw [mix_pair_const, H.source]
  have hs := hw s
  have ht := hw t
  rw [hs0, hs1, hs2, edge_const_zero w hw, zero_sub] at hs
  rw [ht0, ht1, ht2, edge_const_zero w hw, add_zero] at ht
  calc
    w (edge p.toContinuousMap) = w (edge diag) := by
      exact (neg_add_eq_zero.mp hs).symm
    _ = w (edge q.toContinuousMap) := (sub_eq_zero.mp ht).symm

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem mix_left_apply {X : TopCat.{0}} {x y v : X} (p : Path x y)
    (q : Path y v) (z : Std 1) :
    (p.trans q) (mix ![0,half] z) = p (stdSimplexHomeomorphUnitInterval z) := by
  have hle : z.val 1 ≤ 1 := stdSimplex.le_one z 1
  have hmix : (mix ![0,half] z : ℝ) = z.val 1 / 2 := by
    rw [mix_apply_pair]
    change (1 - z.val 1) * 0 + z.val 1 * (1 / 2) = _
    ring
  have htest : (mix ![0,half] z : ℝ) ≤ 1 / 2 := by rw [hmix]; linarith
  rw [Path.trans_apply, dif_pos htest]
  congr 1
  apply Subtype.ext
  change 2 * (mix ![0,half] z : ℝ) = z.val 1
  rw [hmix]
  ring

private theorem mix_right_apply {X : TopCat.{0}} {x y v : X} (p : Path x y)
    (q : Path y v) (z : Std 1) :
    (p.trans q) (mix ![half,1] z) = q (stdSimplexHomeomorphUnitInterval z) := by
  have hnonneg := z.2.1 1
  have hmix : (mix ![half,1] z : ℝ) = (1 + z.val 1) / 2 := by
    rw [mix_apply_pair]
    change (1 - z.val 1) * (1 / 2) + z.val 1 * 1 = _
    ring
  rw [Path.trans_apply]
  split_ifs with h
  · have hz : z.val 1 = 0 := by rw [hmix] at h; linarith
    have hz' : stdSimplexHomeomorphUnitInterval z = 0 := Subtype.ext hz
    rw [hz', q.source]
    refine Eq.trans ?_ p.target
    congr 1
    apply Subtype.ext
    change 2 * (mix ![half,1] z : ℝ) = 1
    rw [hmix, hz]
    norm_num
  · congr 1
    apply Subtype.ext
    change 2 * (mix ![half,1] z : ℝ) - 1 = z.val 1
    rw [hmix]
    ring

-- The affine parameter on the triangle takes the values zero, one half, and one at its vertices.
private theorem edge_trans {X : TopCat.{0}} {A : Type} [AddCommGroup A]
    (w : Simplex X 1 → A)
    (hw : ∀ s : Simplex X 2, w ((Sing X).δ 0 s) - w ((Sing X).δ 1 s) +
          w ((Sing X).δ 2 s) = 0)
    {x y z : X} (p : Path x y) (q : Path y z) :
    w (edge (p.trans q).toContinuousMap) = w (edge p.toContinuousMap) + w (edge q.toContinuousMap) := by
  let f : C(I × I, X) := ⟨fun st => (p.trans q) st.2,
    (p.trans q).continuous.comp continuous_snd⟩
  let s := triangle f ![0,0,0] ![0,half,1]
  have h0 : (Sing X).δ 0 s = edge q.toContinuousMap := by
    apply triangle_edge
    exact mix_right_apply p q
  have h1 : (Sing X).δ 1 s = edge (p.trans q).toContinuousMap := by
    apply triangle_edge
    intro u
    change (p.trans q) (mix ![0,1] u) = _
    rw [mix_pair_id]
    rfl
  have h2 : (Sing X).δ 2 s = edge p.toContinuousMap := by
    apply triangle_edge
    exact mix_left_apply p q
  have h := hw s
  rw [h0,h1,h2] at h
  calc
    w (edge (p.trans q).toContinuousMap) =
        w (edge p.toContinuousMap) + w (edge q.toContinuousMap) -
          (w (edge q.toContinuousMap) - w (edge (p.trans q).toContinuousMap) +
            w (edge p.toContinuousMap)) := by abel
    _ = _ := by rw [h, sub_zero]

private def point {X : TopCat.{0}} (s : Simplex X 0) : X :=
  equiv X 0 s (stdSimplex.vertex 0)

private def edgePath {X : TopCat.{0}} (s : Simplex X 1) :
    Path (point ((Sing X).δ 1 s)) (point ((Sing X).δ 0 s)) where
  toFun t := equiv X 1 s (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := (equiv X 1 s).continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    unfold point
    rw [equiv_face, stdSimplex.map_vertex]
    congr 1
    exact stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr
      stdSimplexHomeomorphUnitInterval_zero.symm
  target' := by
    unfold point
    rw [equiv_face, stdSimplex.map_vertex]
    congr 1
    exact stdSimplexHomeomorphUnitInterval.symm_apply_eq.mpr
      stdSimplexHomeomorphUnitInterval_one.symm

private theorem edge_edgePath {X : TopCat.{0}} (s : Simplex X 1) :
    edge (edgePath s).toContinuousMap = s := by
  apply (equiv X 1).injective
  apply ContinuousMap.ext
  intro v
  rw [edge_apply]
  change equiv X 1 s (stdSimplexHomeomorphUnitInterval.symm
    (stdSimplexHomeomorphUnitInterval v)) = _
  rw [Homeomorph.symm_apply_apply]

private abbrev coeffs := ModuleCat.of ℝ ℝ

private abbrev chains (X : TopCat.{0}) := (Sing X).chainComplex coeffs

private theorem firstHomology_zero (X : TopCat.{0}) [SimplyConnectedSpace X] :
    IsZero (RH X 1) := by
  change IsZero ((chains X).homology 1)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' (chains X) 2 1 0 ((ComplexShape.down ℕ).prev_eq' rfl) (ChainComplex.next_nat_succ 0)]
  let S := (chains X).sc' 2 1 0
  change S.Exact
  rw [ShortComplex.moduleCat_exact_iff]
  let projection : (chains X).X 1 ⟶ S.opcycles := S.pOpcycles
  have killed : (chains X).d 2 1 ≫ projection = 0 := S.f_pOpcycles
  let w (s : Simplex X 1) : coeffs ⟶ S.opcycles := (Sing X).ιChainComplex s ≫ projection
  have hw (s : Simplex X 2) :
      w ((Sing X).δ 0 s) - w ((Sing X).δ 1 s) + w ((Sing X).δ 2 s) = 0 := by
    have h : ((Sing X).ιChainComplex s ≫ (chains X).d 2 1) ≫ projection = 0 := by
      rw [Category.assoc, killed, comp_zero]
    rw [SSet.ιChainComplex_d, Preadditive.sum_comp, Fin.sum_univ_three] at h
    norm_num [w, Preadditive.zsmul_comp, sub_eq_add_neg] at h ⊢
    exact h
  let origin : X := Classical.choice (PathConnectedSpace.nonempty (X := X))
  let path (a : Simplex X 0) : Path origin (point a) := PathConnectedSpace.somePath _ _
  let lift : (chains X).X 0 ⟶ S.opcycles :=
    Sigma.desc (fun a : Simplex X 0 => w (edge (path a).toContinuousMap))
  have lift_vertex (a : Simplex X 0) :
      (Sing X).ιChainComplex a ≫ lift = w (edge (path a).toContinuousMap) :=
    Sigma.ι_desc _ _
  -- Modulo boundaries, an edge is the difference of the chosen paths to its endpoints.
  have factor : projection = (chains X).d 1 0 ≫ lift := by
    apply SSet.chainComplex_hom_ext
    intro s
    let a := (Sing X).δ 1 s
    let b := (Sing X).δ 0 s
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic ((path a).trans (edgePath s)) (path b)
    have h := edge_homotopic w hw H
    rw [edge_trans w hw, edge_edgePath] at h
    rw [← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_two]
    norm_num only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
      Preadditive.add_comp, Preadditive.neg_comp, lift_vertex]
    change w s = w (edge (path b).toContinuousMap) + -w (edge (path a).toContinuousMap)
    rw [← h]
    abel
  intro c hc
  have zero : S.pOpcycles c = 0 := by
    have h := congrArg (fun f : (chains X).X 1 ⟶ S.opcycles => f c) factor
    have hg : (chains X).d 1 0 c = 0 := hc
    change S.pOpcycles c = lift ((chains X).d 1 0 c) at h
    rw [h, hg]
    exact map_zero lift.hom
  exact (S.moduleCat_pOpcycles_eq_zero_iff c).mp zero

end

end OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro X hX
  letI := hX
  exact OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3.firstHomology_zero X
