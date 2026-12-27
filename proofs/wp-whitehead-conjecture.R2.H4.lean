import OMAReductions.R_wp_whitehead_conjecture_R2
/-
Credit: @GusEllerm for this adaptation, https://github.com/GusEllerm

Adapted from the Lean formalization by Vasily Ionin of a proof of Whitehead's asphericity conjecture,
https://github.com/madoka-wizard/whitehead-conjecture at commit 1aae4aa7968e74661330b5635e371ce66493bca1,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Paper: Laurent Bartholdi, Vasily Ionin, Artem Kuzminskiy, Roman Mikhailov, arXiv:2612.22493.
Contains code adapted from OpenAI Math, https://github.com/openai/math at commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
Apache License, Version 2.0: CyclicTowers/{DiskPort, CWStage, Collar, LiftedCW} in the source, after
lean/OAI/GroupTheory/FiniteType/{DiskHEP, RelativeChains}.lean and lean/OAI/AlgebraicTopology/CWComplex/{Collar, Cover, CoverTopology}.lean.
Contains code adapted from Tau Ceti, https://github.com/TauCetiProject/TauCeti at commit 22551463964c5558f34eb05c0bf847b3daa36760,
TauCeti/AlgebraicTopology/UniversalCover/Covering.lean by Kim Morrison, Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License, Version 2.0: the local sheets in CyclicTowers/CyclicCover.lean and WhiteheadDirect/ConseqCover.lean in the source.
Changes: ported from Lean 4.36.0 to Lean 4.33.1 and the Mathlib used here (some lemma names and calls), cut into four steps,
the part needed for this step joined into one file with a short new proof that links it to the step's statement; comments and
unused declarations removed, local notation and instance attributes written out.
-/
noncomputable section
universe u v
namespace CyclicTowers
namespace DiskHEP
open Set Topology Metric
open scoped unitInterval
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
abbrev Boundary (n : ℕ) := sphere (0 : Fin n → ℝ) 1
abbrev Corner (n : ℕ) := {z : I × Disk n // z.1 = 0 ∨ ‖z.2.1‖ = 1}
def den {n : ℕ} (z : I × Disk n) : ℝ := max (2-(z.1:ℝ)) (2*‖z.2.1‖)
def ratio {n : ℕ} (z : I × Disk n) : ℝ := 2 / den z
lemma norm_le {n : ℕ} (x : Disk n) : ‖x.1‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using x.2
lemma den_pos {n : ℕ} (z : I × Disk n) : 0 < den z :=
  lt_of_lt_of_le (by linarith [z.1.2.2] : 0 < 2-(z.1:ℝ)) (le_max_left _ _)
lemma den_le {n : ℕ} (z : I × Disk n) : den z ≤ 2 := by
  apply max_le <;> linarith [z.1.2.1,norm_le z.2]
lemma ratio_pos {n : ℕ} (z : I × Disk n) : 0 < ratio z := div_pos (by norm_num) (den_pos z)
lemma ratio_ge {n : ℕ} (z : I × Disk n) : 1 ≤ ratio z :=
  (le_div_iff₀ (den_pos z)).mpr (by simpa using den_le z)
lemma ratio_mul_den {n : ℕ} (z : I × Disk n) : ratio z * den z = 2 :=
  div_mul_cancel₀ _ (ne_of_gt (den_pos z))
lemma time_bounds {n : ℕ} (z : I × Disk n) :
    2 - ratio z * (2-(z.1:ℝ)) ∈ Icc (0:ℝ) 1 := by
  have hden : 2-(z.1:ℝ) ≤ den z := le_max_left _ _
  have hmul := mul_le_mul_of_nonneg_left hden (ratio_pos z).le
  rw [ratio_mul_den] at hmul
  have ht : 1 ≤ 2-(z.1:ℝ) := by linarith [z.1.2.2]
  constructor
  · linarith
  · nlinarith [ratio_ge z]
lemma point_bound {n : ℕ} (z : I × Disk n) : ‖ratio z • z.2.1‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (ratio_pos z).le]
  have hden : 2*‖z.2.1‖ ≤ den z := le_max_right _ _
  have hmul := mul_le_mul_of_nonneg_left hden (ratio_pos z).le
  rw [ratio_mul_den] at hmul
  nlinarith
lemma hits_corner {n : ℕ} (z : I × Disk n) :
    2 - ratio z * (2-(z.1:ℝ)) = 0 ∨ ‖ratio z • z.2.1‖ = 1 := by
  rcases le_total (2*‖z.2.1‖) (2-(z.1:ℝ)) with h | h
  · left
    have he : den z = 2-(z.1:ℝ) := max_eq_left h
    have hm := ratio_mul_den z
    rw [he] at hm
    linarith
  · right
    have he : den z = 2*‖z.2.1‖ := max_eq_right h
    have hm := ratio_mul_den z
    rw [he] at hm
    rw [norm_smul,Real.norm_of_nonneg (ratio_pos z).le]
    nlinarith
lemma continuous_ratio (n : ℕ) : Continuous (ratio (n := n)) := by
  apply Continuous.div continuous_const
  · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).max
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd).norm)
  · intro z
    exact ne_of_gt (den_pos z)
def retract (n : ℕ) : C(I × Disk n, Corner n) :=
  ⟨fun z => ⟨(⟨2-ratio z*(2-(z.1:ℝ)),time_bounds z⟩,
    ⟨ratio z • z.2.1,by simpa only [mem_closedBall,dist_zero_right] using point_bound z⟩),
    (hits_corner z).imp (fun h => Subtype.ext h) id⟩,
    (((continuous_const.sub ((continuous_ratio n).mul
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)))).subtype_mk _).prodMk
    (((continuous_ratio n).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).subtype_mk _⟩
lemma ratio_eq_one {n : ℕ} (z : Corner n) : ratio z.1 = 1 := by
  have hd : den z.1 = 2 := by
    rcases z.2 with h | h
    · change max (2 - (z.1.1:ℝ)) (2 * ‖z.1.2.1‖) = 2
      rw [h]
      change max (2 - (0:ℝ)) (2 * ‖z.1.2.1‖) = 2
      rw [sub_zero]
      exact max_eq_left (by linarith [norm_le z.1.2])
    · simp only [den,h,mul_one]
      exact max_eq_right (by linarith [z.1.1.2.1])
  simp [ratio,hd]
@[simp] lemma retract_corner {n : ℕ} (z : Corner n) : retract n z.1 = z := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change 2-ratio z.1*(2-(z.1.1:ℝ)) = _
    rw [ratio_eq_one]
    ring
  · apply Subtype.ext
    change ratio z.1 • z.1.2.1 = _
    rw [ratio_eq_one,one_smul]
def boundaryInclusion (n : ℕ) : C(Boundary n,Disk n) :=
  ⟨fun x => ⟨x.1, sphere_subset_closedBall x.2⟩,continuous_subtype_val.subtype_mk _⟩
def bottom (n : ℕ) : C(Disk n,Corner n) :=
  ⟨fun x => ⟨(0,x),Or.inl rfl⟩,(continuous_const.prodMk continuous_id).subtype_mk _⟩
def side (n : ℕ) : C(I × Boundary n,Corner n) :=
  ⟨fun z => ⟨(z.1,boundaryInclusion n z.2),Or.inr (by
      simpa only [mem_sphere,dist_zero_right,boundaryInclusion,ContinuousMap.coe_mk] using z.2.2)⟩,
    (continuous_fst.prodMk ((boundaryInclusion n).continuous.comp continuous_snd)).subtype_mk _⟩
def cornerQuot (n : ℕ) : C(Disk n ⊕ (I × Boundary n),Corner n) :=
  ⟨Sum.elim (bottom n) (side n),continuous_sum_dom.mpr ⟨(bottom n).continuous,(side n).continuous⟩⟩
theorem cornerQuot_surjective (n : ℕ) : Function.Surjective (cornerQuot n) := by
  intro z
  rcases z.2 with h | h
  · refine ⟨Sum.inl z.1.2,Subtype.ext ?_⟩
    exact Prod.ext h.symm rfl
  · let b : Boundary n := ⟨z.1.2.1,by simpa only [mem_sphere,dist_zero_right] using h⟩
    exact ⟨Sum.inr (z.1.1,b),Subtype.ext (Prod.ext rfl (Subtype.ext rfl))⟩
theorem cornerQuot_isQuotientMap (n : ℕ) : IsQuotientMap (cornerQuot n) :=
  IsQuotientMap.of_surjective_continuous (cornerQuot_surjective n) (cornerQuot n).continuous
variable {Y : Type u} [TopologicalSpace Y]
def cornerData {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y)) :
    C(Disk n ⊕ (I × Boundary n),Y) :=
  ⟨Sum.elim f h,continuous_sum_dom.mpr ⟨f.continuous,h.continuous⟩⟩
theorem cornerData_factors {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b)) :
    Function.FactorsThrough (cornerData f h) (cornerQuot n) := by
  intro a b hab
  have he := congrArg Subtype.val hab
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg f (congrArg Prod.snd he)
    | inr b =>
      have ht : b.1 = 0 := (congrArg Prod.fst he).symm
      have hx : a = boundaryInclusion n b.2 := congrArg Prod.snd he
      change f a = h b
      rw [hx,← h0]
      exact congrArg h (Prod.ext ht.symm rfl)
  | inr a =>
    cases b with
    | inl b =>
      have ht : a.1 = 0 := congrArg Prod.fst he
      have hx : boundaryInclusion n a.2 = b := congrArg Prod.snd he
      change h a = f b
      rw [← hx,← h0]
      exact congrArg h (Prod.ext ht rfl)
    | inr b =>
      apply congrArg h
      refine Prod.ext (show a.1 = b.1 from congrArg (fun z : I × Disk n => z.1) he) ?_
      apply Subtype.ext
      exact congrArg (fun z : I × Disk n => z.2.1) he
def extend {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b)) : C(I × Disk n,Y) :=
  ((cornerQuot_isQuotientMap n).lift (cornerData f h) (cornerData_factors f h h0)).comp (retract n)
lemma extend_corner {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b))
    (z : Disk n ⊕ (I × Boundary n)) :
    extend f h h0 (cornerQuot n z).1 = cornerData f h z := by
  change (cornerQuot_isQuotientMap n).lift (cornerData f h) (cornerData_factors f h h0) (retract n (cornerQuot n z).1) = _
  rw [retract_corner]
  exact DFunLike.congr_fun ((cornerQuot_isQuotientMap n).lift_comp (cornerData f h) (cornerData_factors f h h0)) z
@[simp] theorem extend_zero {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b)) (x : Disk n) :
    extend f h h0 (0,x) = f x :=
  extend_corner f h h0 (Sum.inl x)
@[simp] theorem extend_side {n : ℕ} (f : C(Disk n,Y)) (h : C(I × Boundary n,Y))
    (h0 : ∀ b, h (0,b) = f (boundaryInclusion n b)) (t : I) (b : Boundary n) :
    extend f h h0 (t,boundaryInclusion n b) = h (t,b) :=
  extend_corner f h h0 (Sum.inr (t,b))
end DiskHEP
end CyclicTowers
section
open Set Topology Metric
namespace CyclicTowers.CWStage
section
variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] {C D : Set X} [RelCWComplex C D]
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
abbrev Boundary (n : ℕ) := sphere (0 : Fin n → ℝ) 1
abbrev Skel (C : Set X) {D : Set X} [RelCWComplex C D] (n : ℕ) :=
  (RelCWComplex.skeletonLT C (n : ℕ∞) : Set X)
def skelIncl (n : ℕ) : C(Skel C n,Skel C (n+1)) :=
  ⟨fun x => ⟨x,RelCWComplex.skeletonLT_mono (by exact_mod_cast Nat.le_succ n) x.2⟩,
    continuous_subtype_val.subtype_mk _⟩
def charSkel (n : ℕ) (i : RelCWComplex.cell C n) : C(Disk n,Skel C (n+1)) :=
  ⟨fun v => ⟨RelCWComplex.map n i v,
      RelCWComplex.closedCell_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
    (continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn n i)).subtype_mk _⟩
def boundarySkel (n : ℕ) (i : RelCWComplex.cell C n) : C(Boundary n,Skel C n) :=
  ⟨fun v => ⟨RelCWComplex.map n i v,
      RelCWComplex.cellFrontier_subset_skeletonLT n i ⟨v,v.2,rfl⟩⟩,
    (continuousOn_iff_continuous_domRestrict.mp
      ((RelCWComplex.continuousOn n i).mono sphere_subset_closedBall)).subtype_mk _⟩
def stageQuot (n : ℕ) : C(Skel C n ⊕ (Σ _i : RelCWComplex.cell C n, Disk n),Skel C (n+1)) :=
  ⟨Sum.elim (skelIncl n) (fun z => charSkel n z.1 z.2),
    continuous_sum_dom.mpr ⟨(skelIncl n).continuous,continuous_sigma (fun i => (charSkel n i).continuous)⟩⟩
theorem stageQuot_surjective (n : ℕ) : Function.Surjective (stageQuot (C := C) n) := by
  intro x
  have hx := x.2
  change (x : X) ∈ (RelCWComplex.skeletonLT C ((n:ℕ∞)+1) : Set X) at hx
  rw [← RelCWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ] at hx
  rcases hx with hx | hx
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · rcases mem_iUnion.mp hx with ⟨i,v,hv,hvx⟩
    exact ⟨Sum.inr ⟨i,⟨v,hv⟩⟩,Subtype.ext hvx⟩
end
end CyclicTowers.CWStage
end
section
open scoped unitInterval Topology Topology.Homotopy
open Topology
namespace CyclicTowers.Topology
variable {N X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
abbrev CubeSphere (N : Type*) :=
  Quot (fun u v : I^N => u ∈ Cube.boundary N ∧ v ∈ Cube.boundary N)
def quotientPoint (u : I^N) : CubeSphere N := Quot.mk _ u
theorem continuous_quotientPoint : Continuous (@quotientPoint N) := continuous_quot_mk
theorem boundary_eq {u v : I^N} (hu : u ∈ Cube.boundary N) (hv : v ∈ Cube.boundary N) :
    quotientPoint u = quotientPoint v := Quot.sound ⟨hu, hv⟩
def descend {x : X} (f : Ω^ N X x) : C(CubeSphere N, X) :=
  ⟨Quot.lift f (fun u v h => (GenLoop.boundary f u h.1).trans (GenLoop.boundary f v h.2).symm),
    continuous_quot_lift _ (map_continuous f)⟩
private def stretch (t y : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1 + (t : ℝ)) * (y : ℝ) - (t : ℝ) / 2)
private lemma stretch_start (y : I) : stretch 0 y = y := by
  simp [stretch]
private lemma stretch_zero (t : I) : stretch t 0 = 0 := by
  apply projIcc_eq_zero.mpr
  simp only [Set.Icc.coe_zero, mul_zero]
  linarith [t.2.1]
private lemma stretch_one (t : I) : stretch t 1 = 1 := by
  apply projIcc_eq_one.mpr
  simp only [Set.Icc.coe_one, mul_one]
  linarith [t.2.1]
private def resize (t : I) (y : I^N) : I^N := fun i => stretch t (y i)
private lemma resize_continuous : Continuous (fun p : I × I^N => resize p.1 p.2) :=
  continuous_pi fun _ => continuous_projIcc.comp (by fun_prop)
private lemma resize_boundary (t : I) {y : I^N} (hy : y ∈ Cube.boundary N) :
    resize t y ∈ Cube.boundary N := by
  obtain ⟨i, hi | hi⟩ := hy
  · exact ⟨i, Or.inl (by rw [resize, hi, stretch_zero])⟩
  · exact ⟨i, Or.inr (by rw [resize, hi, stretch_one])⟩
private def resized {x : X} (f : Ω^ N X x) : Ω^ N X x :=
  ⟨⟨fun y => f (resize 1 y), (map_continuous f).comp
      (resize_continuous.comp (continuous_const.prodMk continuous_id))⟩,
    fun _ hy => GenLoop.boundary f _ (resize_boundary _ hy)⟩
private lemma homotopic_resize {x : X} (f : Ω^ N X x) : GenLoop.Homotopic f (resized f) := by
  refine ⟨{ toFun := fun p => f (resize p.1 p.2)
            continuous_toFun := (map_continuous f).comp resize_continuous
            map_zero_left := ?_
            map_one_left := fun _ => rfl
            prop' := ?_ }⟩
  · intro y
    exact congrArg f (funext fun i => stretch_start (y i))
  · intro t y hy
    exact (GenLoop.boundary f _ (resize_boundary _ hy)).trans (GenLoop.boundary f y hy).symm
private def ramp (y : I) : I :=
  Set.projIcc 0 1 zero_le_one (min (4 * (y : ℝ)) (4 * (1 - (y : ℝ))))
private lemma ramp_zero : ramp 0 = 0 := by
  apply projIcc_eq_zero.mpr
  norm_num
private lemma ramp_one : ramp 1 = 0 := by
  apply projIcc_eq_zero.mpr
  norm_num
private lemma ramp_inner {y : I} (h : ¬ (stretch 1 y = 0 ∨ stretch 1 y = 1)) :
    ramp y = 1 := by
  simp only [stretch, projIcc_eq_zero, projIcc_eq_one, Set.Icc.coe_one, not_or] at h
  apply projIcc_eq_one.mpr
  exact le_min (by linarith [h.1]) (by linarith [h.2])
section Finite
variable [Fintype N]
private def cutoff (y : I^N) : ℝ := ∏ i, (ramp (y i) : ℝ)
private lemma cutoff_continuous : Continuous (@cutoff N _) := by
  apply continuous_finsetProd
  intro i _
  exact continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
private lemma cutoff_boundary {y : I^N} (hy : y ∈ Cube.boundary N) : cutoff y = 0 := by
  classical
  obtain ⟨i, hi⟩ := hy
  unfold cutoff
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hi with h | h <;> simp [h, ramp_zero, ramp_one]
private lemma cutoff_inner {y : I^N} (hy : resize 1 y ∉ Cube.boundary N) : cutoff y = 1 := by
  apply Finset.prod_eq_one
  intro i _
  have hi : ¬ (stretch 1 (y i) = 0 ∨ stretch 1 (y i) = 1) := fun h => hy ⟨i, h⟩
  rw [ramp_inner hi, Set.Icc.coe_one]
private def clock (t : I) (y : I^N) : I :=
  Set.projIcc 0 1 zero_le_one ((t : ℝ) * cutoff y)
private lemma clock_zero (y : I^N) : clock 0 y = 0 := by simp [clock]
private lemma clock_inner {y : I^N} (hy : resize 1 y ∉ Cube.boundary N) : clock 1 y = 1 := by
  simp [clock, cutoff_inner hy]
private lemma clock_boundary (t : I) {y : I^N} (hy : y ∈ Cube.boundary N) :
    clock t y = 0 := by simp [clock, cutoff_boundary hy]
private lemma clock_continuous : Continuous (fun p : I × I^N => clock p.1 p.2) :=
  continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).mul
    (cutoff_continuous.comp continuous_snd))
theorem post_nullhomotopic {y : Y} (u v : Ω^ N Y y) {F : C(Y, X)} (hF : F.Nullhomotopic) :
    (F.comp u.1).HomotopicRel (F.comp v.1) (Cube.boundary N) := by
  obtain ⟨x, ⟨H⟩⟩ := hF
  let endpoint : C(I^N, X) :=
    ⟨fun z => H (clock 1 z, y), H.continuous.comp
      ((clock_continuous.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩
  have move (w : Ω^ N Y y) : (F.comp w.1).HomotopicRel endpoint (Cube.boundary N) := by
    refine ((show w.1.HomotopicRel (resized w).1 _ from homotopic_resize w).comp_continuousMap F).trans ?_
    refine ⟨{ toFun := fun p => H (clock p.1 p.2, resized w p.2)
              continuous_toFun := H.continuous.comp
                (clock_continuous.prodMk ((map_continuous (resized w)).comp continuous_snd))
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro z
      simp only [clock_zero, H.apply_zero]
      rfl
    · intro z
      change H (clock 1 z, w (resize 1 z)) = H (clock 1 z, y)
      by_cases hz : resize 1 z ∈ Cube.boundary N
      · rw [GenLoop.boundary w _ hz]
      · rw [clock_inner hz, H.apply_one, H.apply_one]
        rfl
    · intro t z hz
      change H (clock t z, resized w z) = F (resized w z)
      exact (congrArg (fun s => H (s, resized w z)) (clock_boundary t hz)).trans (H.apply_zero _)
  exact (move u).trans (move v).symm
theorem loop_null_of_descend [Nonempty N] {x : X} (f : Ω^ N X x)
    (hf : (descend f).Nullhomotopic) : GenLoop.Homotopic f GenLoop.const := by
  let pt : I^N := fun _ => 0
  have hpt : pt ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  let q : Ω^ N (CubeSphere N) (quotientPoint pt) :=
    ⟨⟨quotientPoint, continuous_quotientPoint⟩, fun _ hy => boundary_eq hy hpt⟩
  have h := post_nullhomotopic q GenLoop.const hf
  have hc : (descend f).comp (ContinuousMap.const (I^N) (quotientPoint pt)) =
      ContinuousMap.const (I^N) x := ContinuousMap.ext fun _ => GenLoop.boundary f _ hpt
  change (descend f).comp q.1 |>.HomotopicRel
    ((descend f).comp (ContinuousMap.const (I^N) (quotientPoint pt))) (Cube.boundary N) at h
  rw [hc] at h
  exact h
theorem homotopyGroup_subsingleton_of_null [Nonempty N] (x : X)
    (h : ∀ f : C(CubeSphere N, X), f.Nullhomotopic) :
    Subsingleton (HomotopyGroup N X x) := by
  constructor
  rintro ⟨f⟩ ⟨g⟩
  exact Quotient.sound ((loop_null_of_descend f (h _)).trans (loop_null_of_descend g (h _)).symm)
theorem homotopyGroup_subsingleton_of_contractible [Nonempty N] [ContractibleSpace X] (x : X) :
    Subsingleton (HomotopyGroup N X x) :=
  homotopyGroup_subsingleton_of_null x fun f => (id_nullhomotopic X).comp_left f
end Finite
section Mapping
def mapLoop (p : C(E, X)) {e : E} (g : Ω^ N E e) : Ω^ N X (p e) :=
  ⟨p.comp g.1, fun _ hy => congrArg p (GenLoop.boundary g _ hy)⟩
lemma mapLoop_homotopic (p : C(E, X)) {e : E} {g h : Ω^ N E e}
    (hh : GenLoop.Homotopic g h) : GenLoop.Homotopic (mapLoop p g) (mapLoop p h) :=
  ContinuousMap.HomotopicRel.comp_continuousMap hh p
variable [DecidableEq N]
lemma mapLoop_transAt (p : C(E, X)) {e : E} (i : N) (g h : Ω^ N E e) :
    mapLoop p (GenLoop.transAt i g h) =
      GenLoop.transAt i (mapLoop p g) (mapLoop p h) := by
  apply GenLoop.ext
  intro y
  change p ((GenLoop.transAt i g h) y) = _
  simp only [GenLoop.transAt, GenLoop.coe_copy]
  split <;> rfl
def mapHomotopyGroup (N : Type*) [DecidableEq N] [Nonempty N] (p : C(E, X)) (e : E) :
    HomotopyGroup N E e →* HomotopyGroup N X (p e) where
  toFun := Quotient.map (mapLoop p) (fun _ _ h => mapLoop_homotopic p h)
  map_one' := rfl
  map_mul' := by
    rintro ⟨f⟩ ⟨g⟩
    let i := Classical.arbitrary N
    let m : HomotopyGroup N E e → HomotopyGroup N X (p e) :=
      Quotient.map (mapLoop p) (fun _ _ h => mapLoop_homotopic p h)
    exact (congrArg m (HomotopyGroup.mul_spec (i := i) (p := f) (q := g))).trans
      ((congrArg (fun w : Ω^ N X (p e) => (⟦w⟧ : HomotopyGroup N X (p e)))
        (mapLoop_transAt p i g f)).trans
        (HomotopyGroup.mul_spec (i := i) (p := mapLoop p f) (q := mapLoop p g)).symm)
end Mapping
section Cover
variable {p : E → X} (hp : IsCoveringMap p) {e : E}
include hp
theorem liftLoop [DecidableEq N] [Nontrivial N] (f : Ω^ N X (p e)) :
    ∃ g : Ω^ N E e, mapLoop ⟨p, hp.continuous⟩ g = f := by
  obtain ⟨i, j, hne⟩ := exists_pair_ne N
  let H : C(I × I^N, X) :=
    ⟨fun z => f (Function.update z.2 i z.1), (map_continuous f).comp
      (continuous_snd.update i continuous_fst)⟩
  let F : C(I^N, E) := ContinuousMap.const _ e
  have H0 : ∀ y, H (0, y) = p (F y) := fun y =>
    GenLoop.boundary f _ ⟨i, Or.inl (Function.update_self ..)⟩
  let L := hp.liftHomotopy H F H0
  have hL (t : I) (y : I^N) : p (L (t, y)) = f (Function.update y i t) :=
    congr_fun (hp.liftHomotopy_lifts H F H0) (t, y)
  have hz (y : I^N) : L (0, y) = e := hp.liftHomotopy_zero H F H0 y
  have side (y : I^N) (k : N) (hk : k ≠ i) (hy : y k = 0 ∨ y k = 1) (t : I) :
      L (t, y) = e := by
    have hc (s : I) : p (L (s, y)) = p e := by
      rw [hL]
      exact GenLoop.boundary f _ ⟨k, by rwa [Function.update_of_ne hk]⟩
    exact (hp.const_of_comp (g := fun s : I => L (s, y))
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s t => (hc s).trans (hc t).symm) t 0).trans (hz y)
  have last (y : I^N) : L (1, y) = e := by
    have hc (z : I^N) : p (L (1, z)) = p e :=
      (hL 1 z).trans (GenLoop.boundary f _ ⟨i, Or.inr (Function.update_self ..)⟩)
    exact (hp.const_of_comp (g := fun z : I^N => L (1, z))
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun s t => (hc s).trans (hc t).symm) y (fun _ => 0)).trans
      (side _ j hne.symm (Or.inl rfl) 1)
  let G : C(I^N, E) := ⟨fun y => L (y i, y),
    L.continuous.comp ((continuous_apply i).prodMk continuous_id)⟩
  have hG : ∀ y ∈ Cube.boundary N, G y = e := by
    rintro y ⟨k, hk⟩
    change L (y i, y) = e
    by_cases h : k = i
    · subst k
      rcases hk with h | h
      · rw [h, hz]
      · rw [h, last]
    · exact side y k h hk _
  refine ⟨⟨G, hG⟩, GenLoop.ext _ _ fun y => ?_⟩
  change p (L (y i, y)) = f y
  rw [hL, Function.update_eq_self]
theorem injective_homotopyGroup [DecidableEq N] [Nonempty N] (e : E) :
    Function.Injective (mapHomotopyGroup N ⟨p, hp.continuous⟩ e) := by
  rintro ⟨f⟩ ⟨g⟩ h
  have hm : GenLoop.Homotopic (mapLoop ⟨p, hp.continuous⟩ f)
      (mapLoop ⟨p, hp.continuous⟩ g) := Quotient.exact h
  have hb : (fun _ : N => (0 : I)) ∈ Cube.boundary N :=
    ⟨Classical.arbitrary N, Or.inl rfl⟩
  apply Quotient.sound
  exact (hp.homotopicRel_iff_comp (f₀ := f.1) (f₁ := g.1) (S := Cube.boundary N)
    ⟨_, hb, (GenLoop.boundary f _ hb).trans (GenLoop.boundary g _ hb).symm⟩).mpr hm
theorem surjective_homotopyGroup [DecidableEq N] [Nontrivial N] (e : E) :
    Function.Surjective (mapHomotopyGroup N ⟨p, hp.continuous⟩ e) := by
  rintro ⟨f⟩
  obtain ⟨g, hg⟩ := liftLoop hp f
  refine ⟨⟦g⟧, ?_⟩
  exact congrArg (fun w : Ω^ N X (p e) => (⟦w⟧ : HomotopyGroup N X (p e))) hg
def coveringEquiv (hp : IsCoveringMap p) (n : ℕ) (e : E) :
    π_ (n+2) E e ≃* π_ (n+2) X (p e) :=
  MulEquiv.ofBijective (mapHomotopyGroup _ ⟨p, hp.continuous⟩ e)
    ⟨injective_homotopyGroup hp e, surjective_homotopyGroup hp e⟩
end Cover
section Kernel
variable {p : E → X} (hp : IsCoveringMap p) (S : Set X)
def incl (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
end Kernel
theorem fundamentalGroup_map_eq_one {F : C(Y, X)} (hF : F.Nullhomotopic) (y : Y)
    (g : FundamentalGroup Y y) : FundamentalGroup.map F y g = 1 := by
  obtain ⟨γ⟩ := g
  let u := (genLoopEquivOfUnique (Fin 1) (x := y)).symm γ
  obtain ⟨H⟩ := post_nullhomotopic u GenLoop.const hF
  have hh : (γ.map F.continuous).Homotopic (Path.refl (F y)) := by
    refine ⟨{ toFun := fun p => H (p.1, fun _ => p.2)
              continuous_toFun := H.continuous.comp
                (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))
              map_zero_left := fun t => H.apply_zero (fun _ => t)
              map_one_left := fun t => H.apply_one (fun _ => t)
              prop' := ?_ }⟩
    intro t z hz
    exact H.eq_fst t (show (fun _ => z) ∈ Cube.boundary (Fin 1) from ⟨0, hz⟩)
  exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr hh)
section Towers
def DimLETwo (C : Set X) [CWComplex C] : Prop :=
  ∀ n : ℕ, 2 < n → IsEmpty (RelCWComplex.cell C n)
theorem DimLETwo.subcomplex [T2Space X] {C : Set X} [CWComplex C] (h : DimLETwo C)
    (S : CWComplex.Subcomplex C) : DimLETwo (S : Set X) := by
  intro n hn
  exact ⟨fun j => (h n hn).false j.val⟩
structure Stage where
  ambient : Type u
  [top : TopologicalSpace ambient]
  [sep : T2Space ambient]
  carrier : Set ambient
  [cw : CWComplex carrier]
  dim : DimLETwo carrier
instance Stage.iT (A : Stage) : TopologicalSpace A.ambient := A.top
instance Stage.iH (A : Stage) : T2Space A.ambient := A.sep
instance Stage.iC (A : Stage) : CWComplex A.carrier := A.cw
def Stage.cell (B : Stage) {n : ℕ} (j : RelCWComplex.cell B.carrier n) : Set B.carrier :=
  {x | x.val ∈ CWComplex.openCell (C := B.carrier) n j}
def Aspherical (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (n : ℕ), Subsingleton (π_ (n+2) X x)
theorem fundamentalGroup_mapOfEq_eq_one {F : C(Y, X)} (hF : F.Nullhomotopic)
    {y : Y} {x : X} (he : F y = x) (g : FundamentalGroup Y y) :
    FundamentalGroup.mapOfEq F he g = 1 := by
  subst x
  obtain ⟨γ⟩ := g
  change FundamentalGroup.mapOfEq F rfl (FundamentalGroup.fromPath (.mk γ)) = 1
  rw [FundamentalGroup.mapOfEq_apply]
  exact fundamentalGroup_map_eq_one hF y (FundamentalGroup.fromPath (.mk γ))
end Towers
section Subcomplexes
def subspaceStage {E : Type u} [TopologicalSpace E] [T2Space E]
    [CWComplex (Set.univ : Set E)] (dimE : DimLETwo (Set.univ : Set E))
    (T : CWComplex.Subcomplex (Set.univ : Set E)) : Stage.{u} :=
  { ambient := E, carrier := (T : Set E), dim := dimE.subcomplex T }
end Subcomplexes
end CyclicTowers.Topology
end
section
open Topology
namespace CyclicTowers.Topology
variable {A B D : Stage.{u}} {P : Type v} [TopologicalSpace P]
namespace Stage
abbrev Cells (A : Stage) := Σ n, RelCWComplex.cell A.carrier n
def part (A : Stage) (j : A.Cells) : Set A.carrier := A.cell j.2
theorem exists_part (x : A.carrier) : ∃ j : A.Cells, x ∈ A.part j := by
  have hx : x.val ∈ ⋃ n, ⋃ j, RelCWComplex.openCell (C := A.carrier) n j := by
    rw [CWComplex.iUnion_openCell_eq_complex]
    exact x.property
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hn
  exact ⟨⟨n,j⟩,hj⟩
theorem part_unique {x : A.carrier} {j k : A.Cells} (hj : x ∈ A.part j)
    (hk : x ∈ A.part k) : j = k :=
  RelCWComplex.eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨x.val,hj,hk⟩)
end Stage
end CyclicTowers.Topology
end
section
namespace OAI
section
open Classical Set Metric Topology
namespace EilenbergGanea.CoverTopology
variable {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
variable {p : E → X} (cov : IsCoveringMap p)
include cov
theorem existsUnique_lift_contractible [ContractibleSpace A]
    (f : C(A,X)) (a₀ : A) (e₀ : E) (he : p e₀ = f a₀) :
    ∃! g : C(A,E), g a₀ = e₀ ∧ p ∘ g = f := by
  obtain ⟨a,⟨H⟩⟩ := id_nullhomotopic A
  let β : C(unitInterval,X) := f.comp (H.evalAt a₀).toContinuousMap
  have hβ : β 0 = p e₀ := by
    change f ((H.evalAt a₀) 0) = p e₀
    rw [Path.source]
    exact he.symm
  let β' := cov.liftPath β e₀ hβ
  let e := β' 1
  have he' : p e = f a := by
    have h := congrFun (cov.liftPath_lifts β e₀ hβ) 1
    change p e = β 1 at h
    change p e = f ((H.evalAt a₀) 1) at h
    rw [(H.evalAt a₀).target] at h
    exact h
  let B : C(unitInterval × A,X) := f.comp H.symm.toContinuousMap
  have hB : ∀ z, B (0,z) = p ((ContinuousMap.const A e) z) := by
    intro z
    change f (H.symm (0,z)) = p e
    simpa only [ContinuousMap.Homotopy.apply_zero,ContinuousMap.const_apply] using he'.symm
  let L := cov.liftHomotopy B (ContinuousMap.const A e) hB
  let g : C(A,E) := L.comp ⟨fun z => (1,z),by fun_prop⟩
  have hg : p ∘ g = f := by
    ext z
    change p (g z) = f z
    have h := congrFun (cov.liftHomotopy_lifts B (ContinuousMap.const A e) hB) (1,z)
    change p (g z) = f (H.symm (1,z)) at h
    simpa only [ContinuousMap.Homotopy.apply_one,ContinuousMap.id_apply] using h
  have hbase : g a₀ = e₀ := by
    let k : C(unitInterval,E) := L.comp ⟨fun t => (t,a₀),by fun_prop⟩
    let k' : C(unitInterval,E) := β'.comp ⟨unitInterval.symm,unitInterval.symmHomeomorph.continuous⟩
    have hk : (k : unitInterval → E) = k' := cov.eq_of_comp_eq k.continuous k'.continuous (by
      ext t
      change p (L (t,a₀)) = p (β' (unitInterval.symm t))
      rw [show p (L (t,a₀)) = B (t,a₀) from
        congrFun (cov.liftHomotopy_lifts B (ContinuousMap.const A e) hB) (t,a₀)]
      rw [show p (β' (unitInterval.symm t)) = β (unitInterval.symm t) from
        congrFun (cov.liftPath_lifts β e₀ hβ) (unitInterval.symm t)]
      rfl) 0 (by
        change L (0,a₀) = β' (unitInterval.symm 0)
        rw [unitInterval.symm_zero]
        exact cov.liftHomotopy_zero B (ContinuousMap.const A e) hB a₀)
    have h := congrFun hk 1
    change g a₀ = β' (unitInterval.symm 1) at h
    rw [unitInterval.symm_one] at h
    exact h.trans (cov.liftPath_zero β e₀ hβ)
  refine ⟨g,⟨hbase,hg⟩,?_⟩
  intro k hk
  apply DFunLike.ext'
  exact cov.eq_of_comp_eq k.continuous g.continuous (hk.2.trans hg.symm) a₀
    (hk.1.trans hbase.symm)
end EilenbergGanea.CoverTopology
namespace EilenbergGanea.CWCover
abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
def diskCenter (n : ℕ) : Disk n := ⟨0,by simp⟩
instance diskContractible (n : ℕ) : ContractibleSpace (Disk n) :=
  contractibleSpace_closedBall (by norm_num)
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)
abbrev Cell (n : ℕ) := Topology.RelCWComplex.cell (univ : Set X) n
def characteristic {n : ℕ} (i : Cell (X := X) n) : C(Disk n,X) :=
  ⟨fun z => Topology.RelCWComplex.map n i z.val,
    continuousOn_iff_continuous_domRestrict.mp (Topology.RelCWComplex.continuousOn n i)⟩
abbrev LiftedCell (n : ℕ) := Σ i : Cell (X := X) n, {e : E // p e = characteristic i (diskCenter n)}
noncomputable def cellLift {n : ℕ} (c : LiftedCell (p := p) n) : C(Disk n,E) :=
  (EilenbergGanea.CoverTopology.existsUnique_lift_contractible cov (characteristic c.1) (diskCenter n) c.2.val c.2.property).exists.choose
@[simp] theorem cellLift_center {n : ℕ} (c : LiftedCell (p := p) n) :
    cellLift cov c (diskCenter n) = c.2.val :=
  (EilenbergGanea.CoverTopology.existsUnique_lift_contractible cov (characteristic c.1) (diskCenter n) c.2.val c.2.property).exists.choose_spec.1
theorem cellLift_project {n : ℕ} (c : LiftedCell (p := p) n) (z : Disk n) :
    p (cellLift cov c z) = characteristic c.1 z :=
  congrFun (EilenbergGanea.CoverTopology.existsUnique_lift_contractible cov (characteristic c.1) (diskCenter n) c.2.val c.2.property).exists.choose_spec.2 z
def liftedOpenCell {n : ℕ} (c : LiftedCell (p := p) n) : Set E :=
  cellLift cov c '' {z : Disk n | z.val ∈ ball 0 1}
theorem projection_liftedOpenCell {n : ℕ} (c : LiftedCell (p := p) n) :
    p '' liftedOpenCell cov c = Topology.RelCWComplex.openCell n c.1 := by
  ext x
  constructor
  · rintro ⟨e,⟨z,hz,rfl⟩,rfl⟩
    rw [cellLift_project cov c z]
    exact ⟨z.val,hz,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let z' : Disk n := ⟨z,ball_subset_closedBall hz⟩
    exact ⟨cellLift cov c z',⟨z',hz,rfl⟩,cellLift_project cov c z'⟩
theorem cellLift_unique {n : ℕ} {c d : LiftedCell (p := p) n}
    (hi : c.1 = d.1) (z : Disk n) (hz : cellLift cov c z = cellLift cov d z) : c = d := by
  have he : (cellLift cov c : Disk n → E) = cellLift cov d :=
    cov.eq_of_comp_eq (cellLift cov c).continuous (cellLift cov d).continuous
      (by ext t; simp only [Function.comp_apply,cellLift_project,hi]) z hz
  have hc : c.2.val = d.2.val := by
    simpa only [cellLift_center] using congrFun he (diskCenter n)
  rcases c with ⟨i,e,he⟩
  rcases d with ⟨j,f,hf⟩
  dsimp at hi hc
  cases hi
  cases hc
  rfl
end EilenbergGanea.CWCover
namespace EilenbergGanea.CWCover
open Classical
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X]
abbrev CellDisks (X : Type*) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ c : (Σ n, RelCWComplex.cell (univ : Set X) n), Disk c.1
def characteristicSum : CellDisks X → X := fun c => characteristic c.1.2 c.2
omit [T2Space X] in
theorem characteristicSum_continuous : Continuous (characteristicSum (X := X)) :=
  continuous_sigma fun c => (characteristic (X := X) c.2).continuous
omit [T2Space X] in
theorem characteristicSum_surjective : Function.Surjective (characteristicSum (X := X)) := by
  intro x
  have hx : x ∈ ⋃ (n : ℕ) (i : RelCWComplex.cell (univ : Set X) n),
      RelCWComplex.closedCell n i := by rw [CWComplex.union]; trivial
  obtain ⟨n,i,z,hz,rfl⟩ := by simpa only [Set.mem_iUnion,RelCWComplex.closedCell,Set.mem_image] using hx
  exact ⟨⟨⟨n,i⟩,⟨z,hz⟩⟩,rfl⟩
theorem characteristicSum_quotient : IsQuotientMap (characteristicSum (X := X)) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨characteristicSum_surjective,fun A => ⟨fun h => h.preimage characteristicSum_continuous,?_⟩⟩
  intro hA
  apply (CWComplex.closed (univ : Set X) A (Set.subset_univ A)).mpr
  intro n i
  have hD : IsClosed ((characteristic (X := X) i) ⁻¹' A) :=
    hA.preimage (continuous_sigmaMk (i := (⟨n,i⟩ : Σ n, RelCWComplex.cell (univ : Set X) n)))
  have hcompact : IsCompact ((characteristic (X := X) i) ⁻¹' A) := hD.isCompact
  have he : characteristic i '' (characteristic i ⁻¹' A) = A ∩ RelCWComplex.closedCell n i := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.val,z.property,rfl⟩
    · rintro ⟨hx,z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,hx,rfl⟩
  rw [← he]
  exact (hcompact.image (characteristic i).continuous).isClosed
variable {p : E → X} (cov : IsCoveringMap p)
omit [T2Space X] in
theorem exists_cellLift_through {n : ℕ} (i : Cell (X := X) n) (z : Disk n)
    (e : E) (he : p e = characteristic i z) :
    ∃ c : LiftedCell (p := p) n, c.1 = i ∧ cellLift cov c z = e := by
  obtain ⟨f,hfz,hfp⟩ := (EilenbergGanea.CoverTopology.existsUnique_lift_contractible cov (characteristic i) z e he).exists
  let c : LiftedCell (p := p) n := ⟨i,f (diskCenter n),congrFun hfp (diskCenter n)⟩
  refine ⟨c,rfl,?_⟩
  have hf : (cellLift cov c : Disk n → E) = f :=
    cov.eq_of_comp_eq (cellLift cov c).continuous f.continuous
      (by ext w; rw [Function.comp_apply,cellLift_project cov c w]; exact (congrFun hfp w).symm)
      (diskCenter n) (cellLift_center cov c)
  rw [hf]
  exact hfz
theorem isOpen_of_cellLift_preimages {A : Set E}
    (hA : ∀ n (c : LiftedCell (p := p) n), IsOpen (cellLift cov c ⁻¹' A)) : IsOpen A := by
  apply isOpen_iff_mem_nhds.mpr
  intro e he
  let s := cov.isLocalHomeomorph.localInverseAt e
  let B : Set X := s.source ∩ s ⁻¹' A
  have hp (x : E) : s.symm x = p x := congrFun (cov.isLocalHomeomorph.localInverseAt_symm e) x
  have hB : IsOpen B := by
    apply characteristicSum_quotient.isOpen_preimage.mp
    rw [isOpen_sigma_iff]
    rintro ⟨n,i⟩
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    change characteristic i z ∈ B at hz
    obtain ⟨c,hci,hcz⟩ := exists_cellLift_through cov i z (s (characteristic i z))
      (cov.isLocalHomeomorph.apply_localInverseAt_of_mem hz.1)
    let W := cellLift cov c ⁻¹' A ∩ cellLift cov c ⁻¹' s.target
    have hW : IsOpen W := (hA n c).inter (s.open_target.preimage (cellLift cov c).continuous)
    have hzW : z ∈ W := by
      change cellLift cov c z ∈ A ∧ cellLift cov c z ∈ s.target
      rw [hcz]
      exact ⟨hz.2,s.map_source hz.1⟩
    apply Filter.mem_of_superset (hW.mem_nhds hzW)
    intro w hw
    have hw₁ : s.symm (cellLift cov c w) = characteristic i w := by
      rw [hp,cellLift_project cov c w,hci]
    have hw₂ : s (characteristic i w) = cellLift cov c w := by
      rw [← hw₁]
      exact s.right_inv hw.2
    change characteristic i w ∈ s.source ∧ s (characteristic i w) ∈ A
    constructor
    · rw [← hw₁]; exact s.map_target hw.2
    · rw [hw₂]; exact hw.1
  have hU : IsOpen (s.target ∩ p ⁻¹' B) := s.open_target.inter (hB.preimage cov.continuous)
  have heU : e ∈ s.target ∩ p ⁻¹' B := by
    refine ⟨cov.isLocalHomeomorph.self_mem_localInverseAt_target,?_,?_⟩
    · exact cov.isLocalHomeomorph.apply_self_mem_localInverseAt_source
    · change s (p e) ∈ A
      simpa only [s,cov.isLocalHomeomorph.localInverseAt_apply_self] using he
  apply Filter.mem_of_superset (hU.mem_nhds heU)
  rintro x ⟨hx,hxB⟩
  have hx' : s (p x) = x := by rw [← hp]; exact s.right_inv hx
  exact hx' ▸ hxB.2
end EilenbergGanea.CWCover
namespace EilenbergGanea.CWCover
open Classical
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)
def liftedMapFun {n : ℕ} (c : LiftedCell (p := p) n) (z : Fin n → ℝ) : E :=
  if h : z ∈ closedBall 0 1 then cellLift cov c ⟨z,h⟩ else c.2.val
theorem liftedMapFun_disk {n : ℕ} (c : LiftedCell (p := p) n) (z : Disk n) :
    liftedMapFun cov c z.val = cellLift cov c z := by
  simp only [liftedMapFun,dif_pos z.property]
theorem liftedMapFun_continuousOn {n : ℕ} (c : LiftedCell (p := p) n) :
    ContinuousOn (liftedMapFun cov c) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert! (cellLift cov c).continuous using 1
  ext z
  exact liftedMapFun_disk cov c z
def liftedMap {n : ℕ} (c : LiftedCell (p := p) n) : PartialEquiv (Fin n → ℝ) E where
  toFun := liftedMapFun cov c
  invFun := fun e => (RelCWComplex.map n c.1).symm (p e)
  source := ball 0 1
  target := liftedOpenCell cov c
  map_source' := by
    intro z hz
    let z' : Disk n := ⟨z,ball_subset_closedBall hz⟩
    exact ⟨z',hz,(liftedMapFun_disk cov c z').symm⟩
  map_target' := by
    rintro e ⟨z,hz,rfl⟩
    rw [cellLift_project cov c z]
    change (RelCWComplex.map n c.1).symm (RelCWComplex.map n c.1 z.val) ∈ ball 0 1
    rw [(RelCWComplex.map n c.1).left_inv (by rwa [RelCWComplex.source_eq])]
    exact hz
  left_inv' := by
    intro z hz
    let z' : Disk n := ⟨z,ball_subset_closedBall hz⟩
    rw [show liftedMapFun cov c z = cellLift cov c z' from liftedMapFun_disk cov c z']
    rw [cellLift_project cov c z']
    exact (RelCWComplex.map n c.1).left_inv (by rwa [RelCWComplex.source_eq])
  right_inv' := by
    rintro e ⟨z,hz,rfl⟩
    rw [cellLift_project cov c z]
    change liftedMapFun cov c ((RelCWComplex.map n c.1).symm
      (RelCWComplex.map n c.1 z.val)) = _
    rw [(RelCWComplex.map n c.1).left_inv (by rwa [RelCWComplex.source_eq])]
    exact liftedMapFun_disk cov c z
@[simp] theorem liftedMap_source {n : ℕ} (c : LiftedCell (p := p) n) :
    (liftedMap cov c).source = ball 0 1 := rfl
@[simp] theorem liftedMap_target {n : ℕ} (c : LiftedCell (p := p) n) :
    (liftedMap cov c).target = liftedOpenCell cov c := rfl
theorem liftedMap_continuousOn_symm {n : ℕ} (c : LiftedCell (p := p) n) :
    ContinuousOn (liftedMap cov c).symm (liftedMap cov c).target := by
  apply (RelCWComplex.continuousOn_symm n c.1).comp cov.continuous.continuousOn
  intro e he
  rcases he with ⟨z,hz,rfl⟩
  rw [cellLift_project cov c z]
  apply (RelCWComplex.map n c.1).map_source
  rwa [RelCWComplex.source_eq]
theorem liftedOpenCells_disjoint {n m : ℕ} (c : LiftedCell (p := p) n)
    (d : LiftedCell (p := p) m) (hne : (⟨n,c⟩ : Σ k, LiftedCell (p := p) k) ≠ ⟨m,d⟩) :
    Disjoint (liftedOpenCell cov c) (liftedOpenCell cov d) := by
  apply Set.disjoint_left.mpr
  rintro e ⟨z,hz,he⟩ ⟨w,hw,he'⟩
  have hbase : (⟨n,c.1⟩ : Σ k, Cell (X := X) k) = ⟨m,d.1⟩ := by
    by_contra h
    apply Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne h)
      (show p e ∈ RelCWComplex.openCell n c.1 from ?_)
      (show p e ∈ RelCWComplex.openCell m d.1 from ?_)
    · rw [← he,cellLift_project cov c z]; exact ⟨z.val,hz,rfl⟩
    · rw [← he',cellLift_project cov d w]; exact ⟨w.val,hw,rfl⟩
  have hnm : n = m := congrArg Sigma.fst hbase
  subst m
  have hci : c.1 = d.1 := by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using hbase
  have hzw : z = w := by
    apply Subtype.ext
    apply (RelCWComplex.map n c.1).injOn
    · rwa [RelCWComplex.source_eq]
    · rwa [RelCWComplex.source_eq]
    · have h := congrArg p (he.trans he'.symm)
      rw [cellLift_project cov c z,cellLift_project cov d w] at h
      change RelCWComplex.map n c.1 z.val = RelCWComplex.map n d.1 w.val at h
      simpa only [hci] using h
  subst w
  have hcd : c = d := cellLift_unique cov hci z (he.trans he'.symm)
  exact hne (congrArg (fun c => Sigma.mk n c) hcd)
include cov in
omit [CWComplex (univ : Set X)] in
theorem t2Space [T2Space X] : T2Space E := by
  refine ⟨fun e f hne => ?_⟩
  by_cases h : p e = p f
  · exact cov.isSeparatedMap e f h hne
  · obtain ⟨U,V,hU,hV,he,hf,hd⟩ := t2_separation h
    exact ⟨p ⁻¹' U,p ⁻¹' V,hU.preimage cov.continuous,hV.preimage cov.continuous,
      he,hf,hd.preimage p⟩
end EilenbergGanea.CWCover
namespace EilenbergGanea.CWCover
open Classical
open scoped unitInterval
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)
def diskContraction (n : ℕ) : C(unitInterval × Disk n,Disk n) where
  toFun tz := ⟨(1 - (tz.1 : ℝ)) • tz.2.val,
    (convex_closedBall (0 : Fin n → ℝ) 1).smul_mem_of_zero_mem (by simp) tz.2.property
      ⟨sub_nonneg.mpr tz.1.property.2,by linarith [tz.1.property.1]⟩⟩
  continuous_toFun := (by fun_prop : Continuous (fun tz : unitInterval × Disk n =>
    (1 - (tz.1 : ℝ)) • tz.2.val)).subtype_mk _
@[simp] theorem diskContraction_zero (n : ℕ) (z : Disk n) : diskContraction n (0,z) = z := by
  apply Subtype.ext
  simp [diskContraction]
@[simp] theorem diskContraction_one (n : ℕ) (z : Disk n) :
    diskContraction n (1,z) = diskCenter n := by
  apply Subtype.ext
  simp [diskContraction,diskCenter]
abbrev CellPullback {n : ℕ} (i : Cell (X := X) n) :=
  {ez : E × Disk n // p ez.1 = characteristic i ez.2}
def cellPullbackHomotopy {n : ℕ} (i : Cell (X := X) n) :
    C(unitInterval × CellPullback (p := p) i,X) :=
  (characteristic i).comp ((diskContraction n).comp
    ⟨fun tz => (tz.1,tz.2.val.2),by fun_prop⟩)
def cellPullbackStart {n : ℕ} (i : Cell (X := X) n) : C(CellPullback (p := p) i,E) :=
  ⟨fun ez => ez.val.1,by fun_prop⟩
theorem cellPullbackHomotopy_zero {n : ℕ} (i : Cell (X := X) n) (ez : CellPullback (p := p) i) :
    cellPullbackHomotopy i (0,ez) = p (cellPullbackStart i ez) := by
  change characteristic i (diskContraction n (0,ez.val.2)) = p ez.val.1
  rw [diskContraction_zero]
  exact ez.property.symm
def cellEndpoint {n : ℕ} (i : Cell (X := X) n) : C(CellPullback (p := p) i,E) :=
  (cov.liftHomotopy (cellPullbackHomotopy i) (cellPullbackStart i)
    (cellPullbackHomotopy_zero i)).comp ⟨fun ez => (1,ez),by fun_prop⟩
theorem cellEndpoint_project {n : ℕ} (i : Cell (X := X) n)
    (ez : CellPullback (p := p) i) :
    p (cellEndpoint cov i ez) = characteristic i (diskCenter n) := by
  have h := congrFun (cov.liftHomotopy_lifts (cellPullbackHomotopy i)
    (cellPullbackStart i) (cellPullbackHomotopy_zero i)) (1,ez)
  change p (cellEndpoint cov i ez) = characteristic i (diskContraction n (1,ez.val.2)) at h
  simpa only [diskContraction_one] using h
def cellSheet {n : ℕ} (i : Cell (X := X) n) :
    C(CellPullback (p := p) i,{e : E // p e = characteristic i (diskCenter n)}) where
  toFun ez := ⟨cellEndpoint cov i ez,cellEndpoint_project cov i ez⟩
  continuous_toFun := (cellEndpoint cov i).continuous.subtype_mk _
theorem cellSheet_lift {n : ℕ} (c : LiftedCell (p := p) n) (z : Disk n) :
    cellSheet cov c.1 ⟨(cellLift cov c z,z),cellLift_project cov c z⟩ = c.2 := by
  let ez : CellPullback (p := p) c.1 := ⟨(cellLift cov c z,z),cellLift_project cov c z⟩
  let f : C(unitInterval,E) := (cellLift cov c).comp
    ((diskContraction n).comp ⟨fun t => (t,z),by fun_prop⟩)
  let g : C(unitInterval,E) := (cov.liftHomotopy (cellPullbackHomotopy c.1)
    (cellPullbackStart c.1) (cellPullbackHomotopy_zero c.1)).comp
      ⟨fun t => (t,ez),by fun_prop⟩
  have he : (f : unitInterval → E) = g := cov.eq_of_comp_eq f.continuous g.continuous (by
    ext t
    change p (cellLift cov c (diskContraction n (t,z))) =
      p (cov.liftHomotopy (cellPullbackHomotopy c.1) (cellPullbackStart c.1)
        (cellPullbackHomotopy_zero c.1) (t,ez))
    rw [cellLift_project cov c]
    exact (congrFun (cov.liftHomotopy_lifts (cellPullbackHomotopy c.1)
      (cellPullbackStart c.1) (cellPullbackHomotopy_zero c.1)) (t,ez)).symm) 0 (by
    change cellLift cov c (diskContraction n (0,z)) =
      cov.liftHomotopy (cellPullbackHomotopy c.1) (cellPullbackStart c.1)
        (cellPullbackHomotopy_zero c.1) (0,ez)
    rw [diskContraction_zero,cov.liftHomotopy_zero]
    rfl)
  apply Subtype.ext
  change g 1 = c.2.val
  rw [← he]
  change cellLift cov c (diskContraction n (1,z)) = c.2.val
  rw [diskContraction_one,cellLift_center]
end EilenbergGanea.CWCover
namespace EilenbergGanea.CWCover
open Classical
variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] {p : E → X} (cov : IsCoveringMap p)
variable [T2Space X]
theorem finite_touchingSheets {n : ℕ} (i : Cell (X := X) n) {K : Set E} (hK : IsCompact K) :
    {y : {e : E // p e = characteristic i (diskCenter n)} |
      ∃ z : Disk n, cellLift cov ⟨i,y⟩ z ∈ K}.Finite := by
  let S : Set (CellPullback (p := p) i) := {ez | ez.val.1 ∈ K}
  have hS : IsCompact S := by
    apply Subtype.isCompact_iff.mpr
    have he : Subtype.val '' S = (K ×ˢ Set.univ) ∩
        {ez : E × Disk n | p ez.1 = characteristic i ez.2} := by
      ext ez
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨⟨hw,trivial⟩,w.property⟩
      · rintro ⟨⟨hK,_⟩,he⟩
        exact ⟨⟨ez,he⟩,hK,rfl⟩
    rw [he]
    exact (hK.prod isCompact_univ).inter_right
      (isClosed_eq (cov.continuous.comp continuous_fst)
        ((characteristic i).continuous.comp continuous_snd))
  let : DiscreteTopology {e : E // p e = characteristic i (diskCenter n)} :=
    (cov (characteristic i (diskCenter n))).1
  have hfin : (cellSheet cov i '' S).Finite :=
    isCompact_iff_finite.mp (hS.image (cellSheet cov i).continuous)
  apply hfin.subset
  rintro y ⟨z,hz⟩
  refine ⟨⟨(cellLift cov ⟨i,y⟩ z,z),cellLift_project cov ⟨i,y⟩ z⟩,hz,?_⟩
  exact cellSheet_lift cov ⟨i,y⟩ z
end EilenbergGanea.CWCover
namespace EilenbergGanea.CWCover
open Classical
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X]
variable {p : E → X} (cov : IsCoveringMap p)
omit [T2Space X] in
@[simp] theorem liftedMap_image_disk {n : ℕ} (c : LiftedCell (p := p) n) :
    liftedMap cov c '' closedBall 0 1 = Set.range (cellLift cov c) := by
  ext e
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,(liftedMapFun_disk cov c ⟨z,hz⟩).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,z.property,liftedMapFun_disk cov c z⟩
omit [T2Space X] in
@[simp] theorem liftedMap_image_ball {n : ℕ} (c : LiftedCell (p := p) n) :
    liftedMap cov c '' ball 0 1 = liftedOpenCell cov c :=
  (liftedMap cov c).image_source_eq_target
theorem lifted_mapsTo (n : ℕ) (c : LiftedCell (p := p) n) :
    ∃ J : Π m, Finset (LiftedCell (p := p) m),
      MapsTo (liftedMap cov c) (sphere 0 1)
        (⋃ (m < n) (j ∈ J m), liftedMap cov j '' closedBall 0 1) := by
  let K : Set E := liftedMap cov c '' sphere 0 1
  have hK : IsCompact K := (isCompact_sphere (0 : Fin n → ℝ) 1).image_of_continuousOn
    ((liftedMapFun_continuousOn cov c).mono sphere_subset_closedBall)
  obtain ⟨I,hI⟩ := CWComplex.mapsTo' n c.1
  let J (m : ℕ) : Finset (LiftedCell (p := p) m) := (I m).biUnion (fun i =>
    (finite_touchingSheets cov i hK).toFinset.image (fun y => ⟨i,y⟩))
  refine ⟨J,?_⟩
  intro z hz
  have hb := hI hz
  obtain ⟨m,hm,i,hi,w,hw,he⟩ := by
    simpa only [Set.mem_iUnion,Set.mem_image] using hb
  have he' : p (liftedMap cov c z) = characteristic i ⟨w,hw⟩ := by
    change p (liftedMapFun cov c z) = _
    have hzD : z ∈ closedBall (0 : Fin n → ℝ) 1 :=
      mem_closedBall.mpr (mem_sphere.mp hz).le
    rw [liftedMapFun_disk cov c ⟨z,hzD⟩]
    exact (cellLift_project cov c ⟨z,hzD⟩).trans he.symm
  obtain ⟨d,hdi,hdw⟩ := exists_cellLift_through cov i ⟨w,hw⟩ (liftedMap cov c z) he'
  have hdJ : d ∈ J m := by
    rcases d with ⟨j,y⟩
    dsimp at hdi
    subst j
    apply Finset.mem_biUnion.mpr
    refine ⟨i,hi,Finset.mem_image.mpr ⟨y,?_,rfl⟩⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨⟨w,hw⟩,hdw ▸ ⟨z,hz,rfl⟩⟩
  exact Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,Set.mem_iUnion.mpr
    ⟨d,Set.mem_iUnion.mpr ⟨hdJ,w,hw,(liftedMapFun_disk cov d ⟨w,hw⟩).trans hdw⟩⟩⟩⟩
abbrev cwComplex : CWComplex (univ : Set E) where
  cell := LiftedCell (p := p)
  map := fun _ c => liftedMap cov c
  source_eq := fun _ _ => rfl
  continuousOn := fun _ c => liftedMapFun_continuousOn cov c
  continuousOn_symm := fun _ c => liftedMap_continuousOn_symm cov c
  pairwiseDisjoint' := by
    intro a _ b _ hab
    simpa only [liftedMap_image_ball] using liftedOpenCells_disjoint cov a.2 b.2 hab
  mapsTo' := lifted_mapsTo cov
  closed' := by
    intro A _ hA
    apply isOpen_compl_iff.mp
    apply isOpen_of_cellLift_preimages cov
    intro n c
    have h := (hA n c).preimage (cellLift cov c).continuous
    have he : cellLift cov c ⁻¹' (A ∩ liftedMap cov c '' closedBall 0 1) =
        cellLift cov c ⁻¹' A := by
      rw [liftedMap_image_disk,Set.preimage_inter]
      simp only [Set.preimage_range,Set.inter_univ]
    rw [he] at h
    exact h.isOpen_compl
  union' := by
    apply Set.eq_univ_of_forall
    intro e
    obtain ⟨⟨⟨n,i⟩,z⟩,hz⟩ := characteristicSum_surjective (p e)
    obtain ⟨c,_,hc⟩ := exists_cellLift_through cov i z e hz.symm
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨c,z.val,z.property,
      (liftedMapFun_disk cov c z).trans hc⟩⟩
end EilenbergGanea.CWCover
namespace EilenbergGanea.CWCover
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
variable [CWComplex (univ : Set X)] [T2Space X]
variable {p : E → X} (cov : IsCoveringMap p)
theorem cwComplex_cell_isEmpty (n : ℕ) [IsEmpty (Topology.CWComplex.cell (univ : Set X) n)] :
    @IsEmpty (@Topology.CWComplex.cell E _ (univ : Set E) (cwComplex cov) n) := by
  change IsEmpty (LiftedCell (p := p) n)
  infer_instance
theorem cwComplex_dimension_le (d : ℕ)
    (h : ∀ n, d < n → IsEmpty (Topology.CWComplex.cell (univ : Set X) n)) :
    ∀ n, d < n → @IsEmpty (@Topology.CWComplex.cell E _ (univ : Set E) (cwComplex cov) n) := by
  intro n hn
  let := h n hn
  exact cwComplex_cell_isEmpty cov n
end EilenbergGanea.CWCover
end
end OAI
namespace CyclicTowers.Topology
section
open Set _root_.Topology OAI.EilenbergGanea.CWCover
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E] [CWComplex (Set.univ : Set X)] [T2Space X] {p : E → X}
def liftedSubcomplex (hp : IsCoveringMap p) (S : CWComplex.Subcomplex (Set.univ : Set X)) :
    letI := cwComplex hp
    CWComplex.Subcomplex (Set.univ : Set E) := by
  letI := cwComplex hp
  let J := fun n => {c : LiftedCell (p := p) n | c.1 ∈ S.I n}
  refine { carrier := p ⁻¹' (S : Set X)
           I := J
           closed' := S.closed'.preimage hp.continuous
           union' := ?_ }
  rw [Set.empty_union]
  have hS : ⋃ n, ⋃ i : S.I n, RelCWComplex.openCell (C := Set.univ) n i.val = (S : Set X) :=
    CWComplex.Subcomplex.union
  ext e
  change e ∈ (⋃ n, ⋃ j : J n, liftedMap hp j.val '' Metric.ball 0 1) ↔ p e ∈ (S : Set X)
  rw [← hS]
  constructor
  · intro h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
    have hu : p e ∈ RelCWComplex.openCell n j.val.1 := by
      rw [← projection_liftedOpenCell hp j.val]
      exact ⟨e, (liftedMap_image_ball hp j.val) ▸ h, rfl⟩
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨⟨j.val.1,j.property⟩,hu⟩⟩
  · intro h
    obtain ⟨n,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨j,z,hz,he⟩ := Set.mem_iUnion.mp h
    let w : Disk n := ⟨z,Metric.ball_subset_closedBall hz⟩
    obtain ⟨c,hc,hw⟩ := exists_cellLift_through hp j.val w e he.symm
    have hJ : c ∈ J n := by
      change c.1 ∈ S.I n
      rw [hc]
      exact j.property
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
      ⟨⟨c,hJ⟩, z,hz, (liftedMapFun_disk hp c w).trans hw⟩⟩
end
end CyclicTowers.Topology
end
section
open Set Metric Topology
namespace CyclicTowers.Topology
namespace Stage
variable {A : Stage.{u}} {n : ℕ}
def chart (A : Stage) {n : ℕ} (i : RelCWComplex.cell A.carrier n) (z : Fin n → ℝ) :
    A.carrier := by
  classical
  exact if h : RelCWComplex.map n i z ∈ A.carrier then ⟨_,h⟩
    else ⟨_, RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩
lemma chart_val (i : RelCWComplex.cell A.carrier n) {z : Fin n → ℝ}
    (hz : z ∈ closedBall 0 1) : (A.chart i z).val = RelCWComplex.map n i z := by
  have hh := RelCWComplex.closedCell_subset_complex n i ⟨z,hz,rfl⟩
  simp [chart,hh]
def internalMap (A : Stage) {n : ℕ} (i : RelCWComplex.cell A.carrier n) :
    PartialEquiv (Fin n → ℝ) A.carrier where
  toFun := A.chart i
  invFun x := (RelCWComplex.map n i).symm x.val
  source := ball 0 1
  target := A.cell i
  map_source' := by
    intro z hz
    exact ⟨z,hz,(chart_val i (ball_subset_closedBall hz)).symm⟩
  map_target' := by
    rintro x ⟨z,hz,he⟩
    rw [← he,(RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])]
    exact hz
  left_inv' := by
    intro z hz
    rw [chart_val i (ball_subset_closedBall hz)]
    exact (RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])
  right_inv' := by
    rintro x ⟨z,hz,he⟩
    rw [← he,(RelCWComplex.map n i).left_inv (by rwa [RelCWComplex.source_eq])]
    exact Subtype.ext ((chart_val i (ball_subset_closedBall hz)).trans he)
lemma internal_image (i : RelCWComplex.cell A.carrier n) :
    A.internalMap i '' ball 0 1 = A.cell i :=
  (A.internalMap i).image_source_eq_target
lemma internal_closed (i : RelCWComplex.cell A.carrier n) (x : A.carrier) :
    x ∈ A.internalMap i '' closedBall 0 1 ↔ x.val ∈ RelCWComplex.closedCell n i := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(chart_val i hz).symm⟩
  · rintro ⟨z,hz,he⟩
    exact ⟨z,hz,Subtype.ext ((chart_val i hz).trans he)⟩
namespace SI
scoped instance _root_.CyclicTowers.Topology.Stage.internal (A : Stage) : CWComplex (Set.univ : Set A.carrier) where
  cell := RelCWComplex.cell A.carrier
  map := fun _ i => A.internalMap i
  source_eq := fun _ _ => rfl
  continuousOn := by
    intro n i
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply IsInducing.subtypeVal.continuous_iff.mpr
    have h := (RelCWComplex.continuousOn n i).domRestrict
    convert! h using 1
    exact funext fun y => chart_val i y.property
  continuousOn_symm := by
    intro n i
    apply (RelCWComplex.continuousOn_symm n i).comp continuous_subtype_val.continuousOn
    rintro x ⟨z,hz,he⟩
    rw [← he]
    exact (RelCWComplex.map n i).map_source (by rwa [RelCWComplex.source_eq])
  pairwiseDisjoint' := by
    intro i _ j _ hij
    change Disjoint (A.internalMap i.2 '' ball 0 1) (A.internalMap j.2 '' ball 0 1)
    rw [internal_image,internal_image]
    exact Set.disjoint_left.mpr fun x hi hj => hij (Stage.part_unique (x:=x) (j:=i) (k:=j) hi hj)
  mapsTo' := by
    intro n i
    obtain ⟨J,hJ⟩ := CWComplex.mapsTo' n i
    refine ⟨J, fun z hz => ?_⟩
    have hh := hJ hz
    obtain ⟨m,hm,j,hj,hmem⟩ := by simpa only [Set.mem_iUnion] using hh
    refine Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion.mpr ⟨hm,Set.mem_iUnion.mpr
      ⟨j,Set.mem_iUnion.mpr ⟨hj, (internal_closed j _).mpr ?_⟩⟩⟩⟩
    change (A.chart i z).val ∈ RelCWComplex.closedCell (C:=A.carrier) m j
    rw [chart_val i (sphere_subset_closedBall hz)]
    exact hmem
  closed' := by
    intro K _ hK
    have hu : IsClosed (Subtype.val '' K : Set A.ambient) := by
      apply (CWComplex.closed A.carrier _ (by rintro _ ⟨x,_,rfl⟩; exact x.property)).mpr
      intro n i
      have hh := (RelCWComplex.isClosed (C := A.carrier)).isClosedMap_subtype_val _ (hK n i)
      have he : Subtype.val '' (K ∩ A.internalMap i '' closedBall 0 1) =
          Subtype.val '' K ∩ RelCWComplex.closedCell n i := by
        ext z
        constructor
        · rintro ⟨x,⟨hx,hy⟩,rfl⟩
          exact ⟨⟨x,hx,rfl⟩,(internal_closed i _).mp hy⟩
        · rintro ⟨⟨x,hx,rfl⟩,hy⟩
          exact ⟨x,⟨hx,(internal_closed i _).mpr hy⟩,rfl⟩
      rw [← he]
      exact hh
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      hu.preimage (continuous_subtype_val : Continuous (Subtype.val : A.carrier → A.ambient))
  union' := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨⟨n,i⟩,hi⟩ := exists_part x
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr
      ⟨i,(internal_closed i _).mpr (RelCWComplex.openCell_subset_closedCell _ _ hi)⟩⟩
end SI
@[simp] theorem internal_openCell (i : RelCWComplex.cell A.carrier n) :
    letI := A.internal
    RelCWComplex.openCell (C := (Set.univ : Set A.carrier)) n i = A.cell i :=
  internal_image i
end Stage
open OAI.EilenbergGanea.CWCover
def IsSubcomplexOfContractible (B : Stage.{u}) : Prop :=
  ∃ (E : Type u) (_ : TopologicalSpace E) (_ : T2Space E) (_ : CWComplex (Set.univ : Set E))
    (_ : ContractibleSpace E) (hd : DimLETwo (Set.univ : Set E))
    (S : CWComplex.Subcomplex (Set.univ : Set E)), B = subspaceStage hd S
end CyclicTowers.Topology
end
section
open Set Topology
open scoped unitInterval
namespace CyclicTowers.Topology
def GoodNeighborhoods (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧
    ∀ {y : X} (a b : Path x y), Set.range a ⊆ U → Set.range b ⊆ U → a.Homotopic b
end CyclicTowers.Topology
end
namespace OAI
section
open Classical Set Metric Topology
namespace EilenbergGanea.CWCollar
open Classical Set Metric Topology
open CWCover
variable {X : Type u} [TopologicalSpace X] {J : Type v} {n : ℕ}
structure Attachment (X : Type u) [TopologicalSpace X] (J : Type v) (n : ℕ) where
  lower : Set X
  closed_lower : IsClosed lower
  chart : J → C(Disk n,X)
  boundary : ∀ j (z : Disk n), ‖z.val‖ = 1 → chart j z ∈ lower
  interior : ∀ j (z : Disk n), ‖z.val‖ < 1 → chart j z ∉ lower
  disjoint : ∀ j k (z w : Disk n), ‖z.val‖ < 1 → ‖w.val‖ < 1 →
    chart j z = chart k w → j = k ∧ z = w
  quotient : IsQuotientMap (Sum.elim (Subtype.val : lower → X)
    (fun p : Σ _ : J, Disk n => chart p.1 p.2))
namespace Attachment
variable (a : Attachment X J n)
abbrev Rep := a.lower ⊕ (Σ _ : J, Disk n)
def q : a.Rep → X := Sum.elim Subtype.val (fun p => a.chart p.1 p.2)
def coordinate : a.Rep → ℝ := Sum.elim (fun _ => 1) (fun p => ‖p.2.val‖)
@[simp] theorem disk_norm_le (z : Disk n) : ‖z.val‖ ≤ 1 := by
  simpa only [mem_closedBall,dist_zero_right] using z.property
theorem coordinate_eq_of_q_eq (p r : a.Rep) (h : a.q p = a.q r) :
    a.coordinate p = a.coordinate r := by
  cases p with
  | inl x =>
    cases r with
    | inl y => rfl
    | inr p =>
      change x.val = a.chart p.1 p.2 at h
      change (1:ℝ) = ‖p.2.val‖
      apply le_antisymm _ (disk_norm_le p.2)
      by_contra hn
      exact a.interior p.1 p.2 (lt_of_not_ge hn) (h ▸ x.property)
  | inr p =>
    cases r with
    | inl x =>
      change a.chart p.1 p.2 = x.val at h
      change ‖p.2.val‖ = 1
      apply le_antisymm (disk_norm_le p.2)
      by_contra hn
      exact a.interior p.1 p.2 (lt_of_not_ge hn) (h.symm ▸ x.property)
    | inr r =>
      change a.chart p.1 p.2 = a.chart r.1 r.2 at h
      change ‖p.2.val‖ = ‖r.2.val‖
      by_cases hp : ‖p.2.val‖ < 1
      · have hr : ‖r.2.val‖ < 1 := by
          by_contra hr
          have hr' : ‖r.2.val‖ = 1 := le_antisymm (disk_norm_le r.2) (le_of_not_gt hr)
          exact a.interior p.1 p.2 hp (h.symm ▸ a.boundary r.1 r.2 hr')
        exact congrArg (fun z : Disk n => ‖z.val‖) (a.disjoint p.1 r.1 p.2 r.2 hp hr h).2
      · have hp' : ‖p.2.val‖ = 1 := le_antisymm (disk_norm_le p.2) (le_of_not_gt hp)
        have hr : ¬ ‖r.2.val‖ < 1 := fun hr =>
          a.interior r.1 r.2 hr (h ▸ a.boundary p.1 p.2 hp')
        exact hp'.trans (le_antisymm (disk_norm_le r.2) (le_of_not_gt hr)).symm
def representative (x : X) : a.Rep := (a.quotient.surjective x).choose
@[simp] theorem q_representative (x : X) : a.q (a.representative x) = x :=
  (a.quotient.surjective x).choose_spec
def radius (x : X) : ℝ := a.coordinate (a.representative x)
@[simp] theorem radius_q (p : a.Rep) : a.radius (a.q p) = a.coordinate p :=
  a.coordinate_eq_of_q_eq _ _ (a.q_representative _)
theorem coordinate_continuous : Continuous a.coordinate := by
  apply Continuous.sumElim continuous_const
  exact continuous_sigma (fun _ => continuous_norm.comp continuous_subtype_val)
theorem radius_continuous : Continuous a.radius := by
  apply a.quotient.continuous_iff.mpr
  change Continuous (a.radius ∘ a.q)
  simpa only [Function.comp_def,a.radius_q] using a.coordinate_continuous
@[simp] theorem radius_lower (x : a.lower) : a.radius x.val = 1 := a.radius_q (.inl x)
@[simp] theorem radius_chart (j : J) (z : Disk n) : a.radius (a.chart j z) = ‖z.val‖ :=
  a.radius_q (.inr ⟨j,z⟩)
theorem radius_eq_one_iff (x : X) : a.radius x = 1 ↔ x ∈ a.lower := by
  constructor
  · intro h
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    change a.radius (a.q p) = 1 at h
    rw [a.radius_q] at h
    cases p with
    | inl y => exact y.property
    | inr p => exact a.boundary p.1 p.2 h
  · intro h
    exact a.radius_lower ⟨x,h⟩
def outer : Set X := {x | 0 < a.radius x}
def inner : Set X := {x | a.radius x < 1}
theorem outer_open : IsOpen a.outer := isOpen_lt continuous_const a.radius_continuous
theorem inner_open : IsOpen a.inner := isOpen_lt a.radius_continuous continuous_const
theorem outer_union_inner : a.outer ∪ a.inner = univ := by
  ext x
  simp only [mem_union,mem_univ,iff_true]
  change 0 < a.radius x ∨ a.radius x < 1
  by_cases h : 0 < a.radius x
  · exact Or.inl h
  · exact Or.inr (by linarith)
theorem lower_subset_outer : a.lower ⊆ a.outer := by
  intro x hx
  change 0 < a.radius x
  rw [(a.radius_eq_one_iff x).mpr hx]
  norm_num
end Attachment
end EilenbergGanea.CWCollar
namespace EilenbergGanea.CWCollar
open Classical Set Metric Topology CWCover
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
def lowerSkeleton (m : ℕ) : Set X := CWComplex.skeletonLT (univ : Set X) m
theorem characteristic_mem_lower {k m : ℕ} (hk : k < m) (i : Cell (X := X) k) (z : Disk k) :
    characteristic i z ∈ lowerSkeleton (X := X) m := by
  apply RelCWComplex.skeletonLT_mono (show (k:ℕ∞)+1 ≤ (m:ℕ∞) by exact_mod_cast Nat.succ_le_of_lt hk)
    (RelCWComplex.closedCell_subset_skeletonLT k i (show characteristic i z ∈ RelCWComplex.closedCell k i from ?_))
  exact ⟨z.val,z.property,rfl⟩
def topAttachmentQuotient (m : ℕ) :
    lowerSkeleton (X := X) m ⊕ (Σ _ : Cell (X := X) m, Disk m) → X :=
  Sum.elim Subtype.val (fun c => characteristic c.1 c.2)
theorem topAttachmentQuotient_continuous (m : ℕ) :
    Continuous (topAttachmentQuotient (X := X) m) :=
  continuous_subtype_val.sumElim (continuous_sigma (fun i => (characteristic i).continuous))
theorem topAttachmentQuotient_surjective (m : ℕ)
    (hd : ∀ k, m < k → IsEmpty (Cell (X := X) k)) :
    Function.Surjective (topAttachmentQuotient (X := X) m) := by
  intro x
  obtain ⟨⟨⟨k,i⟩,z⟩,rfl⟩ := characteristicSum_surjective (X := X) x
  by_cases hk : k < m
  · exact ⟨.inl ⟨characteristic i z,characteristic_mem_lower hk i z⟩,rfl⟩
  · have hkm : k = m := by
      by_contra h
      have := hd k (by omega)
      exact isEmptyElim i
    subst k
    exact ⟨.inr ⟨i,z⟩,rfl⟩
theorem topAttachmentQuotient_quotient (m : ℕ)
    (hd : ∀ k, m < k → IsEmpty (Cell (X := X) k)) :
    IsQuotientMap (topAttachmentQuotient (X := X) m) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨topAttachmentQuotient_surjective m hd,fun A =>
    ⟨fun h => h.preimage (topAttachmentQuotient_continuous m),?_⟩⟩
  intro hA
  apply characteristicSum_quotient.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  rintro ⟨k,i⟩
  by_cases hk : k < m
  · let f : Disk k → lowerSkeleton (X := X) m ⊕ (Σ _ : Cell (X := X) m, Disk m) :=
      fun z => .inl ⟨characteristic i z,characteristic_mem_lower hk i z⟩
    have hf : Continuous f := continuous_inl.comp ((characteristic i).continuous.subtype_mk (characteristic_mem_lower hk i))
    exact hA.preimage hf
  · have hkm : k = m := by
      by_contra h
      have := hd k (by omega)
      exact isEmptyElim i
    subst k
    exact hA.preimage (continuous_inr.comp (continuous_sigmaMk (i := i)))
def actualAttachment (m : ℕ) (hd : ∀ k, m < k → IsEmpty (Cell (X := X) k)) :
    Attachment X (Cell (X := X) m) m where
  lower := lowerSkeleton m
  closed_lower := (CWComplex.skeletonLT (univ : Set X) m).closed'
  chart := characteristic
  boundary := by
    intro i z hz
    exact RelCWComplex.cellFrontier_subset_skeletonLT m i
      ⟨z.val,by simpa only [mem_sphere,dist_zero_right] using hz,rfl⟩
  interior := by
    intro i z hz hl
    exact Set.disjoint_left.mp (RelCWComplex.disjoint_skeletonLT_openCell le_rfl) hl
      ⟨z.val,by simpa only [mem_ball,dist_zero_right] using hz,rfl⟩
  disjoint := by
    intro i j z w hz hw he
    have hz' : z.val ∈ ball (0 : Fin m → ℝ) 1 := by simpa only [mem_ball,dist_zero_right] using hz
    have hw' : w.val ∈ ball (0 : Fin m → ℝ) 1 := by simpa only [mem_ball,dist_zero_right] using hw
    by_cases hij : i = j
    · subst j
      refine ⟨rfl,Subtype.ext ((RelCWComplex.map m i).injOn ?_ ?_ he)⟩
      · simpa only [RelCWComplex.source_eq] using hz'
      · simpa only [RelCWComplex.source_eq] using hw'
    · exfalso
      exact Set.disjoint_left.mp (RelCWComplex.disjoint_openCell_of_ne
        (show (⟨m,i⟩ : Σ k,Cell (X := X) k) ≠ ⟨m,j⟩ by simpa using hij))
        ⟨z.val,hz',rfl⟩ ⟨w.val,hw',he.symm⟩
  quotient := topAttachmentQuotient_quotient m hd
end EilenbergGanea.CWCollar
namespace EilenbergGanea.CWCollar
open Classical Set Metric Topology CWCover
open scoped unitInterval
variable {n : ℕ}
abbrev PuncturedDisk (n : ℕ) := {z : Disk n // 0 < ‖z.val‖}
def radialScale (t : I) (z : PuncturedDisk n) : ℝ := (1-t.val) + t.val / ‖z.val.val‖
theorem radialScale_nonneg (t : I) (z : PuncturedDisk n) : 0 ≤ radialScale t z :=
  add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (norm_nonneg _))
def radialCoords (t : I) (z : PuncturedDisk n) : Fin n → ℝ := radialScale t z • z.val.val
theorem radialCoords_norm (t : I) (z : PuncturedDisk n) :
    ‖radialCoords t z‖ = (1-t.val)*‖z.val.val‖ + t.val := by
  rw [radialCoords,norm_smul,Real.norm_eq_abs,abs_of_nonneg (radialScale_nonneg t z)]
  dsimp [radialScale]
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt z.property)]
theorem radialCoords_pos (t : I) (z : PuncturedDisk n) : 0 < ‖radialCoords t z‖ := by
  rw [radialCoords_norm]
  have hz := z.property
  have hb := Attachment.disk_norm_le z.val
  have ht := mul_nonneg t.property.1 (sub_nonneg.mpr hb)
  nlinarith
theorem radialCoords_le (t : I) (z : PuncturedDisk n) : ‖radialCoords t z‖ ≤ 1 := by
  rw [radialCoords_norm]
  have h := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr (Attachment.disk_norm_le z.val))
  nlinarith
def radialDisk (t : I) (z : PuncturedDisk n) : PuncturedDisk n :=
  ⟨⟨radialCoords t z,by simpa only [mem_closedBall,dist_zero_right] using radialCoords_le t z⟩,
    radialCoords_pos t z⟩
@[simp] theorem radialDisk_zero (z : PuncturedDisk n) : radialDisk 0 z = z := by
  apply Subtype.ext
  apply Subtype.ext
  simp [radialDisk,radialCoords,radialScale]
@[simp] theorem radialDisk_norm_one (z : PuncturedDisk n) : ‖(radialDisk 1 z).val.val‖ = 1 := by
  change ‖radialCoords 1 z‖ = 1
  rw [radialCoords_norm]
  norm_num
theorem radialDisk_boundary (t : I) (z : PuncturedDisk n) (hz : ‖z.val.val‖ = 1) :
    radialDisk t z = z := by
  apply Subtype.ext
  apply Subtype.ext
  change ((1-t.val) + t.val / ‖z.val.val‖) • z.val.val = z.val.val
  rw [hz,div_one,sub_add_cancel,one_smul]
theorem radialDisk_continuous : Continuous (fun p : I × PuncturedDisk n => radialDisk p.1 p.2) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun p : I × PuncturedDisk n =>
    ((1-p.1.val) + p.1.val / ‖p.2.val.val‖) • p.2.val.val)
  have hz : Continuous (fun p : I × PuncturedDisk n => p.2.val.val) := by fun_prop
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
    ((continuous_subtype_val.comp continuous_fst).div (continuous_norm.comp hz)
      (fun p => ne_of_gt p.2.property))).smul hz
end EilenbergGanea.CWCollar
namespace EilenbergGanea.CWCollar
open Classical Set Metric Topology CWCover
open scoped unitInterval
variable {X J : Type*} [TopologicalSpace X] {n : ℕ}
namespace Attachment
variable (a : Attachment X J n)
abbrev OuterRep := a.lower ⊕ (Σ _ : J, PuncturedDisk n)
def outerIn : a.OuterRep → a.Rep := Sum.map id (Sigma.map id (fun _ z => z.val))
def outerQ : a.OuterRep → a.outer := fun p => ⟨a.q (a.outerIn p),by
  change 0 < a.radius (a.q (a.outerIn p))
  rw [a.radius_q]
  cases p with
  | inl x => exact (zero_lt_one : (0:ℝ) < 1)
  | inr p => exact p.2.property⟩
theorem outerIn_continuous : Continuous a.outerIn :=
  continuous_id.sumMap (continuous_sigma fun _ => continuous_sigmaMk.comp continuous_subtype_val)
theorem outerIn_openMap : IsOpenMap a.outerIn := by
  have ho : IsOpen {z : Disk n | 0 < ‖z.val‖} :=
    isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have hv : IsOpenMap (fun z : PuncturedDisk n => z.val) := ho.isOpenMap_subtype_val
  exact IsOpenMap.id.sumMap (isOpenMap_sigma.mpr fun _ => isOpenMap_sigmaMk.comp hv)
theorem outerQ_continuous : Continuous a.outerQ :=
  (a.quotient.continuous.comp a.outerIn_continuous).subtype_mk _
theorem range_outerIn : Set.range a.outerIn = {p | 0 < a.coordinate p} := by
  ext p
  constructor
  · rintro ⟨p,rfl⟩
    cases p with
    | inl x => exact (zero_lt_one : (0:ℝ) < 1)
    | inr p => exact p.2.property
  · intro hp
    cases p with
    | inl x => exact ⟨.inl x,rfl⟩
    | inr p => exact ⟨.inr ⟨p.1,⟨p.2,hp⟩⟩,rfl⟩
theorem outerQ_surjective : Function.Surjective a.outerQ := by
  intro x
  obtain ⟨p,hp⟩ := a.quotient.surjective x.val
  change a.q p = x.val at hp
  have hr : 0 < a.coordinate p := by
    rw [← a.radius_q]
    rw [hp]
    exact x.property
  obtain ⟨r,rfl⟩ := (show p ∈ Set.range a.outerIn from by rw [a.range_outerIn]; exact hr)
  exact ⟨r,Subtype.ext hp⟩
theorem outerQ_quotient : IsQuotientMap a.outerQ := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen (fun A => ?_),a.outerQ_surjective⟩
  constructor
  · intro hA
    have he : a.outerIn '' (a.outerQ ⁻¹' A) = a.q ⁻¹' ((Subtype.val : a.outer → X) '' A) := by
      ext p
      constructor
      · rintro ⟨r,hr,rfl⟩
        exact ⟨a.outerQ r,hr,rfl⟩
      · rintro ⟨x,hx,hp⟩
        have hr : 0 < a.coordinate p := by
          rw [← a.radius_q,← hp]
          exact x.property
        obtain ⟨r,rfl⟩ := (show p ∈ Set.range a.outerIn from by rw [a.range_outerIn]; exact hr)
        refine ⟨r,?_,rfl⟩
        have hh : a.outerQ r = x := Subtype.ext hp.symm
        change a.outerQ r ∈ A
        rw [hh]
        exact hx
    have ho : IsOpen ((Subtype.val : a.outer → X) '' A) :=
      a.quotient.isOpen_preimage.mp (he ▸ a.outerIn_openMap _ hA)
    have := ho.preimage (continuous_subtype_val (p := fun x => x ∈ a.outer))
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using this
  · intro hA
    exact hA.preimage a.outerQ_continuous
end Attachment
private theorem continuous_sum_prod {A B C T : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace T] {f : (A ⊕ B) × T → C}
    (hA : Continuous (fun p : A × T => f (.inl p.1,p.2)))
    (hB : Continuous (fun p : B × T => f (.inr p.1,p.2))) : Continuous f := by
  have h : Continuous (f ∘ (Homeomorph.sumProdDistrib : (A ⊕ B) × T ≃ₜ (A × T) ⊕ (B × T)).symm) :=
    continuous_sum_dom.mpr ⟨hA,hB⟩
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using h.comp (Homeomorph.sumProdDistrib).continuous
private theorem continuous_sigma_prod {A : Type*} {B : A → Type*} {C T : Type*}
    [∀ a,TopologicalSpace (B a)] [TopologicalSpace C] [TopologicalSpace T]
    {f : (Sigma B) × T → C}
    (h : ∀ a, Continuous (fun p : B a × T => f (⟨a,p.1⟩,p.2))) : Continuous f := by
  have hh : Continuous (f ∘ (Homeomorph.sigmaProdDistrib : (Sigma B) × T ≃ₜ Σ a,B a × T).symm) :=
    continuous_sigma h
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using hh.comp (Homeomorph.sigmaProdDistrib).continuous
namespace Attachment
variable (a : Attachment X J n)
def repFlow : a.OuterRep × I → a.OuterRep := fun p =>
  match p.1 with
  | .inl x => .inl x
  | .inr c => .inr ⟨c.1,radialDisk p.2 c.2⟩
theorem repFlow_continuous : Continuous a.repFlow := by
  apply continuous_sum_prod
  · exact continuous_inl.comp continuous_fst
  · apply continuous_sigma_prod
    intro j
    have hs : Continuous (Prod.swap : PuncturedDisk n × I → I × PuncturedDisk n) :=
      continuous_swap
    have hi : Continuous (Sigma.mk (β := fun _ : J => PuncturedDisk n) j) :=
      continuous_sigmaMk
    have hr := (radialDisk_continuous (n := n)).comp hs
    exact continuous_inr.comp (hi.comp hr)
@[simp] theorem repFlow_zero (p : a.OuterRep) : a.repFlow (p,0) = p := by
  cases p with
  | inl x => rfl
  | inr c => simp [repFlow]
theorem outerQ_repFlow_one (p : a.OuterRep) : (a.outerQ (a.repFlow (p,1))).val ∈ a.lower := by
  cases p with
  | inl x => exact x.property
  | inr c => exact a.boundary c.1 (radialDisk 1 c.2).val (radialDisk_norm_one c.2)
theorem repFlow_respects (t : I) {p r : a.OuterRep} (h : a.outerQ p = a.outerQ r) :
    a.outerQ (a.repFlow (p,t)) = a.outerQ (a.repFlow (r,t)) := by
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  cases p with
  | inl x =>
    cases r with
    | inl y => exact h'
    | inr c =>
      change x.val = a.chart c.1 c.2.val at h'
      have hc : ‖c.2.val.val‖ = 1 := by
        rw [← a.radius_chart,← h',a.radius_lower]
      change x.val = a.chart c.1 (radialDisk t c.2).val
      rw [radialDisk_boundary t c.2 hc]
      exact h'
  | inr c =>
    cases r with
    | inl x =>
      change a.chart c.1 c.2.val = x.val at h'
      have hc : ‖c.2.val.val‖ = 1 := by
        rw [← a.radius_chart,h',a.radius_lower]
      change a.chart c.1 (radialDisk t c.2).val = x.val
      rw [radialDisk_boundary t c.2 hc]
      exact h'
    | inr d =>
      change a.chart c.1 c.2.val = a.chart d.1 d.2.val at h'
      by_cases hc : ‖c.2.val.val‖ < 1
      · have hd : ‖d.2.val.val‖ < 1 := by
          rw [← a.radius_chart,← h',a.radius_chart]
          exact hc
        obtain ⟨hj,hz⟩ := a.disjoint c.1 d.1 c.2.val d.2.val hc hd h'
        have he : c = d := by
          cases c with
          | mk j z =>
            cases d with
            | mk k w =>
              dsimp at hj hz
              subst k
              have hw : z = w := Subtype.ext hz
              subst w
              rfl
        subst d
        rfl
      · have hc' : ‖c.2.val.val‖ = 1 := le_antisymm (disk_norm_le c.2.val) (le_of_not_gt hc)
        have hd : ‖d.2.val.val‖ = 1 := by rw [← a.radius_chart,← h',a.radius_chart,hc']
        change a.chart c.1 (radialDisk t c.2).val = a.chart d.1 (radialDisk t d.2).val
        rw [radialDisk_boundary t c.2 hc',radialDisk_boundary t d.2 hd]
        exact h'
end Attachment
end EilenbergGanea.CWCollar
namespace EilenbergGanea.CWCollar.Attachment
open Classical Set Metric Topology
open scoped unitInterval
variable {X J : Type*} [TopologicalSpace X] {n : ℕ} (a : Attachment X J n)
def outerRepresentative (x : a.outer) : a.OuterRep := (a.outerQ_surjective x).choose
@[simp] theorem outerQ_representative (x : a.outer) : a.outerQ (a.outerRepresentative x) = x :=
  (a.outerQ_surjective x).choose_spec
def flow (p : a.outer × I) : a.outer := a.outerQ (a.repFlow (a.outerRepresentative p.1,p.2))
@[simp] theorem flow_q (p : a.OuterRep) (t : I) : a.flow (a.outerQ p,t) = a.outerQ (a.repFlow (p,t)) :=
  a.repFlow_respects t (a.outerQ_representative (a.outerQ p))
theorem flow_continuous : Continuous a.flow := by
  apply a.outerQ_quotient.continuous_lift_prod_left
  have h := a.outerQ_continuous.comp a.repFlow_continuous
  simpa only [Function.comp_def,a.flow_q] using h
@[simp] theorem flow_zero (x : a.outer) : a.flow (x,0) = x := by
  change a.outerQ (a.repFlow (a.outerRepresentative x,0)) = x
  rw [a.repFlow_zero,a.outerQ_representative]
theorem flow_one_lower (x : a.outer) : (a.flow (x,1)).val ∈ a.lower :=
  a.outerQ_repFlow_one (a.outerRepresentative x)
def sectionMap : C(a.lower,a.outer) :=
  ⟨fun x => ⟨x.val,a.lower_subset_outer x.property⟩,continuous_subtype_val.subtype_mk _⟩
def retractMap : C(a.outer,a.lower) :=
  ⟨fun x => ⟨(a.flow (x,1)).val,a.flow_one_lower x⟩,
    (continuous_subtype_val.comp (a.flow_continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
def collarHomotopy : (ContinuousMap.id a.outer).Homotopy (a.sectionMap.comp a.retractMap) where
  toFun p := a.flow (p.2,p.1)
  continuous_toFun := a.flow_continuous.comp continuous_swap
  map_zero_left := a.flow_zero
  map_one_left _ := rfl
end EilenbergGanea.CWCollar.Attachment
namespace EilenbergGanea.CWCollar
open Classical Set Metric Topology CWCover
variable {X J : Type*} [TopologicalSpace X] {n : ℕ}
abbrev OpenDisk (n : ℕ) := {z : Disk n // ‖z.val‖ < 1}
namespace Attachment
variable (a : Attachment X J n)
theorem q_injective_interior {p r : a.Rep} (hp : a.coordinate p < 1) (h : a.q p = a.q r) : p = r := by
  have hr : a.coordinate r < 1 := (a.coordinate_eq_of_q_eq p r h) ▸ hp
  cases p with
  | inl x => exact (lt_irrefl (1:ℝ) hp).elim
  | inr p =>
    cases r with
    | inl x => exact (lt_irrefl (1:ℝ) hr).elim
    | inr r =>
      obtain ⟨hj,hz⟩ := a.disjoint p.1 r.1 p.2 r.2 hp hr h
      congr 1
      exact Sigma.ext hj (heq_of_eq hz)
def innerIn : (Σ _ : J, OpenDisk n) → a.Rep := fun p => .inr ⟨p.1,p.2.val⟩
def innerQ : (Σ _ : J, OpenDisk n) → a.inner := fun p => ⟨a.q (a.innerIn p),by
  change a.radius (a.chart p.1 p.2.val) < 1
  rw [a.radius_chart]
  exact p.2.property⟩
theorem innerIn_continuous : Continuous a.innerIn :=
  continuous_inr.comp (continuous_sigma fun _ => continuous_sigmaMk.comp continuous_subtype_val)
theorem innerIn_openMap : IsOpenMap a.innerIn :=
  isOpenMap_inr.comp (isOpenMap_sigma.mpr (fun _ => isOpenMap_sigmaMk.comp
    ((isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).isOpenMap_subtype_val)))
theorem innerQ_continuous : Continuous a.innerQ :=
  (a.quotient.continuous.comp a.innerIn_continuous).subtype_mk _
theorem innerQ_injective : Function.Injective a.innerQ := by
  intro p r h
  have he := a.q_injective_interior (p := a.innerIn p) (r := a.innerIn r) p.2.property (congrArg Subtype.val h)
  have hh : (⟨p.1,p.2.val⟩ : Σ _ : J, Disk n) = ⟨r.1,r.2.val⟩ := Sum.inr_injective he
  cases p with
  | mk j z =>
    cases r with
    | mk k w =>
      have hj : j = k := congrArg Sigma.fst hh
      subst k
      have hz : z.val = w.val := by simpa only [Sigma.mk.inj_iff,heq_eq_eq,true_and] using hh
      have hz' : z = w := Subtype.ext hz
      subst w
      rfl
theorem innerQ_surjective : Function.Surjective a.innerQ := by
  intro x
  obtain ⟨p,hp⟩ := a.quotient.surjective x.val
  change a.q p = x.val at hp
  have hr : a.coordinate p < 1 := by rw [← a.radius_q,hp]; exact x.property
  cases p with
  | inl y => exact (lt_irrefl (1:ℝ) hr).elim
  | inr p => exact ⟨⟨p.1,⟨p.2,hr⟩⟩,Subtype.ext hp⟩
theorem innerQ_openMap : IsOpenMap a.innerQ := by
  have h : IsOpenMap (a.q ∘ a.innerIn) := by
    intro W hW
    apply a.quotient.isOpen_preimage.mp
    have he : a.q ⁻¹' ((a.q ∘ a.innerIn) '' W) = a.innerIn '' W := by
      ext p
      constructor
      · rintro ⟨r,hr,he⟩
        exact ⟨r,hr,a.q_injective_interior (p := a.innerIn r) r.2.property he⟩
      · rintro ⟨r,hr,rfl⟩
        exact ⟨r,hr,rfl⟩
    change IsOpen (a.q ⁻¹' ((a.q ∘ a.innerIn) '' W))
    rw [he]
    exact a.innerIn_openMap W hW
  exact h.subtype_mk _
def innerHomeomorph : (Σ _ : J, OpenDisk n) ≃ₜ a.inner :=
  (Equiv.ofBijective a.innerQ ⟨a.innerQ_injective,a.innerQ_surjective⟩).toHomeomorphOfContinuousOpen
    a.innerQ_continuous a.innerQ_openMap
end Attachment
end EilenbergGanea.CWCollar
namespace EilenbergGanea.CWCollar
open Set Metric Topology CWCover
def openDiskBallHomeomorph (n : ℕ) : OpenDisk n ≃ₜ ball (0 : Fin n → ℝ) 1 where
  toFun z := ⟨z.val.val,by simpa only [mem_ball,dist_zero_right] using z.property⟩
  invFun z := ⟨⟨z.val,ball_subset_closedBall z.property⟩,by simpa only [mem_ball,dist_zero_right] using z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
end EilenbergGanea.CWCollar
end
end OAI
section
open Set Metric Topology OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
namespace CyclicTowers.Topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
def NullNeighborhoods (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (incl U).Nullhomotopic
theorem NullNeighborhoods.good [LocallyPathConnectedSpace X] (h : NullNeighborhoods X) :
    GoodNeighborhoods X := by
  intro x
  obtain ⟨U,hu,hx,hn⟩ := h x
  obtain ⟨V,⟨hv,hxv,hpc⟩,hvu⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp (hu.mem_nhds hx)
  refine ⟨V,hv,hxv,hpc,?_⟩
  intro y p q hp hq
  let γ := p.trans q.symm
  have hr : range γ ⊆ U := by
    change range (p.trans q.symm) ⊆ U
    rw [Path.trans_range,Path.symm_range]
    exact (union_subset hp hq).trans hvu
  let r : Path (⟨x,hx⟩ : U) ⟨x,hx⟩ :=
    ⟨⟨fun t => ⟨γ t, hr (mem_range_self t)⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩
  have he := fundamentalGroup_mapOfEq_eq_one hn rfl
    (FundamentalGroup.fromPath (.mk r))
  rw [FundamentalGroup.mapOfEq_apply] at he
  open Path.Homotopic.Quotient in
    have hh : (mk p).trans (mk q).symm = Path.Homotopic.Quotient.refl x :=
      congrArg FundamentalGroup.toPath he
    apply Path.Homotopic.Quotient.exact
    have hh' := congrArg (fun z => z.trans (mk q)) hh
    simpa only [trans_assoc,symm_trans,trans_refl,refl_trans] using hh'
private theorem openNull {f : C(Y,X)} (hf : IsOpenEmbedding f) (hn : f.Nullhomotopic) :
    IsOpen (range f) ∧ (incl (range f)).Nullhomotopic := by
  let e := hf.toIsEmbedding.toHomeomorph
  have h : f.comp (⟨e.symm,e.symm.continuous⟩ : C(range f,Y)) = incl (range f) := by
    ext z
    exact congrArg Subtype.val (e.apply_symm_apply z)
  exact ⟨hf.isOpen_range,h ▸ hn.comp_left (⟨e.symm,e.symm.continuous⟩ : C(range f,Y))⟩
theorem NullNeighborhoods.attachment {J : Type*} {n : ℕ} (a : Attachment X J n)
    (h : NullNeighborhoods a.lower) : NullNeighborhoods X := by
  intro x
  have hx : x ∈ a.outer ∪ a.inner := by rw [a.outer_union_inner]; trivial
  rcases hx with hx | hx
  · let z : a.outer := ⟨x,hx⟩
    obtain ⟨U,hu,hzu,hn⟩ := h (a.retractMap z)
    let V := a.retractMap ⁻¹' U
    have hv : IsOpen V := hu.preimage a.retractMap.continuous
    let r : C(V,U) :=
      ⟨fun v => ⟨a.retractMap v.val, v.property⟩,
        (a.retractMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have hh : (incl V).Homotopic (a.sectionMap.comp ((incl U).comp r)) :=
      (show (ContinuousMap.id a.outer).Homotopic (a.sectionMap.comp a.retractMap)
        from ⟨a.collarHomotopy⟩).comp (.refl (incl V))
    obtain ⟨b,hb⟩ := (hn.comp_left r).comp_right a.sectionMap
    have hn' : (incl V).Nullhomotopic := ⟨b,hh.trans hb⟩
    let f := (incl a.outer).comp (incl V)
    have hf : IsOpenEmbedding f :=
      a.outer_open.isOpenEmbedding_subtypeVal.comp hv.isOpenEmbedding_subtypeVal
    obtain ⟨ho,hh'⟩ := openNull hf (hn'.comp_right (incl a.outer))
    exact ⟨range f,ho,⟨⟨z,hzu⟩,rfl⟩,hh'⟩
  · obtain ⟨⟨j,w⟩,hw⟩ := a.innerHomeomorph.surjective (⟨x,hx⟩ : a.inner)
    let g : OpenDisk n → X := Subtype.val ∘ a.innerHomeomorph ∘ @Sigma.mk J (fun _ => OpenDisk n) j
    have hg : IsOpenEmbedding g :=
      a.inner_open.isOpenEmbedding_subtypeVal.comp
        (a.innerHomeomorph.isOpenEmbedding.comp IsOpenEmbedding.sigmaMk)
    let f : C(OpenDisk n,X) := ⟨g,hg.continuous⟩
    have hf : IsOpenEmbedding f := hg
    let : ContractibleSpace (ball (0 : Fin n → ℝ) 1) := contractibleSpace_ball (by norm_num)
    let := (openDiskBallHomeomorph n).contractibleSpace
    obtain ⟨ho,hh⟩ := openNull hf ((id_nullhomotopic (OpenDisk n)).comp_right f)
    exact ⟨range f,ho,⟨w,congrArg Subtype.val hw⟩,hh⟩
theorem Stage.localPathConnected (A : Stage) : LocallyPathConnectedSpace A.carrier := by
  let := A.internal
  let (n : ℕ) : LocallyPathConnectedSpace (Disk n) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace _
  exact (characteristicSum_quotient (X := A.carrier)).locallyPathConnectedSpace
theorem Stage.nullNeighborhoods_aux (m : ℕ) (A : Stage)
    (hd : ∀ k : ℕ, m < k → IsEmpty (RelCWComplex.cell A.carrier k)) :
    NullNeighborhoods A.carrier := by
  induction m generalizing A with
  | zero =>
    let := A.internal
    apply NullNeighborhoods.attachment (actualAttachment 0 hd)
    intro x
    have he : x.val ∈ (CWComplex.skeletonLT (univ : Set A.carrier) 0 : Set A.carrier) := x.property
    rw [CWComplex.skeletonLT_zero_eq_empty] at he
    exact False.elim he
  | succ m ih =>
    let := A.internal
    apply NullNeighborhoods.attachment (actualAttachment (m+1) hd)
    let S := CWComplex.skeletonLT (univ : Set A.carrier) (↑(m+1 : ℕ))
    let B := subspaceStage (E := A.carrier) A.dim S
    apply ih B
    intro k hk
    constructor
    intro i
    have hi : i.val ∈ (CWComplex.skeletonLT (univ : Set A.carrier) (↑(m+1 : ℕ))).I k := i.property
    have hi' := (Set.ext_iff.mp (RelCWComplex.skeletonLT_I (univ : Set A.carrier) (↑(m+1 : ℕ)) k) i.val).mp hi
    have hlt : (k : ℕ∞) < ↑(m+1 : ℕ) := hi'
    exact (not_lt.mpr (show (↑(m+1 : ℕ) : ℕ∞) ≤ k by exact_mod_cast Nat.succ_le_of_lt hk)) hlt
theorem Stage.nullNeighborhoods (A : Stage) : NullNeighborhoods A.carrier :=
  Stage.nullNeighborhoods_aux 2 A A.dim
theorem Stage.goodNeighborhoods (A : Stage) : GoodNeighborhoods A.carrier := by
  let := A.localPathConnected
  exact A.nullNeighborhoods.good
end CyclicTowers.Topology
end
section
open Set Topology Metric
open scoped unitInterval
namespace CyclicTowers.CWStage
variable {W : Type*} [TopologicalSpace W]
theorem finite_compact (C : Set W) [CWComplex C] [CWComplex.Finite C] : IsCompact C := by
  let : Finite (Σ n, RelCWComplex.cell C n) := CWComplex.finite_cells_of_finite
  have he : (⋃ n, ⋃ i : RelCWComplex.cell C n, RelCWComplex.closedCell n i) = C :=
    CWComplex.union
  have hc := isCompact_iUnion (f := fun z : Σ n, RelCWComplex.cell C n =>
      RelCWComplex.closedCell z.1 z.2) (fun _ => RelCWComplex.isCompact_closedCell)
  rw [iUnion_sigma] at hc
  exact he ▸ hc
end CyclicTowers.CWStage
end
namespace CyclicTowers.Presentation
open Multiplicative
section
variable {X I O A G H : Type*} [Group G] [Group H]
def weight (c : X → ℤ) : FreeGroup X →* Multiplicative ℤ :=
  FreeGroup.lift fun x => ofAdd (c x)
@[simp] theorem weight_of (c : X → ℤ) (x : X) :
    weight c (FreeGroup.of x) = ofAdd (c x) := FreeGroup.lift_apply_of
def chain (R : Type*) [Ring R] : FreeGroup X →* Multiplicative (X →₀ R) :=
  FreeGroup.lift fun x => ofAdd (Finsupp.single x 1)
@[simp] theorem chain_of (R : Type*) [Ring R] (x : X) :
    chain R (FreeGroup.of x) = ofAdd (Finsupp.single x 1) := FreeGroup.lift_apply_of
variable {n : ℕ}
def combined (r : A → FreeGroup O) (w : I → FreeGroup (O ⊕ X)) :
    A ⊕ I → FreeGroup (O ⊕ X) :=
  Sum.elim (fun a => FreeGroup.map Sum.inl (r a)) w
theorem normal_apply (f : H →* G) (w : I → H) {x : H}
    (h : x ∈ Subgroup.normalClosure (Set.range w)) :
    f x ∈ Subgroup.normalClosure (Set.range (f ∘ w)) := by
  have hle : Subgroup.normalClosure (Set.range w) ≤
      (Subgroup.normalClosure (Set.range (f ∘ w))).comap f := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    exact Subgroup.subset_normalClosure ⟨i, rfl⟩
  exact hle h
abbrev Old (r : A → FreeGroup O) := PresentedGroup (Set.range r)
def boundary (R : Type*) [CommRing R] (r : A → FreeGroup O) :
    (A →₀ R) →ₗ[R] (O →₀ R) :=
  Finsupp.linearCombination R fun a => (chain R (r a)).toAdd
theorem chain_map (R : Type*) [CommRing R] (f : O → X) (u : FreeGroup O) :
    (chain R (FreeGroup.map f u)).toAdd =
      Finsupp.lmapDomain R R f (chain R u).toAdd := by
  have hc : (chain R).comp (FreeGroup.map f) =
      (AddMonoidHom.toMultiplicative (Finsupp.lmapDomain R R f).toAddMonoidHom).comp
        (chain R) := by
    refine FreeGroup.ext_hom _ _ fun o => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, chain_of, chain_of]
    change ofAdd _ = ofAdd (Finsupp.lmapDomain R R f (Finsupp.single o 1))
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hc u)
end
end CyclicTowers.Presentation
namespace WhiteheadDirect
open CyclicTowers.Presentation
section
def Ambient {F L : Type} (r : F → FreeGroup L) : Prop :=
  ∃ (I U : Type u) (w : I → FreeGroup (L ⊕ U)),
    Function.Injective (boundary ℤ (combined r w)) ∧ Subsingleton (Old (combined r w))
section Algebra
variable {T B F L : Type*}
theorem restricted_injective (R : Type*) [CommRing R] (r : T → FreeGroup B)
    (small : F → FreeGroup L) (e : F → T) (a : L → B) (he : Function.Injective e)
    (compat : ∀ i, FreeGroup.map a (small i) = r (e i))
    (inj : Function.Injective (boundary R r)) :
    Function.Injective (boundary R small) := by
  change LinearIndependent R (fun j => (chain R (r j)).toAdd) at inj
  change LinearIndependent R (fun i => (chain R (small i)).toAdd)
  apply LinearIndependent.of_comp (Finsupp.lmapDomain R R a)
  have hc : (Finsupp.lmapDomain R R a) ∘ (fun i => (chain R (small i)).toAdd) =
      (fun j => (chain R (r j)).toAdd) ∘ e := by
    funext i
    rw [Function.comp_apply, Function.comp_apply, ← chain_map, compat]
  rw [hc]
  exact inj.comp e he
private theorem rename_inverse (a : L ≃ B) (u : FreeGroup L) :
    FreeGroup.map a.symm (FreeGroup.map a u) = u := by
  have h : (FreeGroup.map a.symm).comp (FreeGroup.map a) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun l => ?_
    simp
  exact DFunLike.congr_fun h u
private theorem trivial_rename (r : T → FreeGroup B) (s : F → FreeGroup L)
    (e : F ≃ T) (a : L ≃ B)
    (compat : ∀ i, FreeGroup.map a (s i) = r (e i))
    (h : Subsingleton (Old r)) : Subsingleton (Old s) := by
  apply subsingleton_of_forall_eq (1 : Old s)
  intro y
  obtain ⟨v,rfl⟩ := PresentedGroup.mk_surjective _ y
  have hv : FreeGroup.map a v ∈ Subgroup.normalClosure (Set.range r) :=
    PresentedGroup.mk_eq_one_iff.mp (h.elim _ _)
  have ht := normal_apply (FreeGroup.map a.symm) r hv
  rw [rename_inverse] at ht
  apply PresentedGroup.mk_eq_one_iff.mpr
  refine Subgroup.normalClosure_mono ?_ ht
  rintro _ ⟨t,rfl⟩
  obtain ⟨i,rfl⟩ := e.surjective t
  exact ⟨i, by rw [Function.comp_apply, ← compat, rename_inverse]⟩
end Algebra
namespace Ambient
variable {J A : Type} {r : J → FreeGroup A}
def reindex (F : Finset J) (I : Type u) :
    F ⊕ ({j : J // j ∉ F} ⊕ I) ≃ J ⊕ I := by
  classical
  exact (Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (Equiv.sumCompl (fun j => j ∈ F)) (Equiv.refl I))
def rest {I U : Type u} (r : J → FreeGroup A) (w : I → FreeGroup (A ⊕ U))
    (F : Finset J) (L : Finset A) :
    ({j : J // j ∉ F} ⊕ I) → FreeGroup (L ⊕ ({a : A // a ∉ L} ⊕ U)) :=
  fun i => FreeGroup.map (reindex L U).symm (combined r w (reindex F I (.inr i)))
theorem restrict_data (h : Ambient.{u} r) (F : Finset J) (L : Finset A)
    (s : F → FreeGroup L)
    (compat : ∀ j, FreeGroup.map (Subtype.val : L → A) (s j) = r j.val) :
    ∃ (I U : Type u) (w : I → FreeGroup (A ⊕ U)),
      Function.Injective (boundary ℤ (combined s (rest r w F L))) ∧
      Subsingleton (Old (combined s (rest r w F L))) := by
  obtain ⟨I,U,w,hi,hs⟩ := h
  let e := reindex F I
  let a := reindex L U
  let w' := rest r w F L
  have hc : ∀ t, FreeGroup.map a (combined s w' t) = combined r w (e t) := by
    rintro (j | i)
    · have hmap : (FreeGroup.map a).comp (FreeGroup.map Sum.inl) =
          (FreeGroup.map (Sum.inl : A → A ⊕ U)).comp
            (FreeGroup.map (Subtype.val : L → A)) := by
        refine FreeGroup.ext_hom _ _ fun l => ?_
        rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of,
          FreeGroup.map.of, FreeGroup.map.of, FreeGroup.map.of]
        rfl
      change ((FreeGroup.map a).comp (FreeGroup.map Sum.inl)) (s j) =
        FreeGroup.map (Sum.inl : A → A ⊕ U) (r j.val)
      rw [hmap, MonoidHom.comp_apply, compat]
    · exact rename_inverse a.symm _
  exact ⟨_,_,w, restricted_injective ℤ _ _ _ _ e.injective hc hi,
    trivial_rename _ _ e a hc hs⟩
theorem restrict (h : Ambient.{u} r) (F : Finset J) (L : Finset A)
    (s : F → FreeGroup L)
    (compat : ∀ j, FreeGroup.map (Subtype.val : L → A) (s j) = r j.val) :
    Ambient.{u} s := by
  obtain ⟨I,U,w,hi,hs⟩ := h.restrict_data F L s compat
  exact ⟨_,_,rest r w F L,hi,hs⟩
end Ambient
end
end WhiteheadDirect
namespace WhiteheadDirect
open CyclicTowers.Presentation
namespace Deletion
section Combined
variable {F L I U : Type*}
variable (r : F → FreeGroup L) (w : I → FreeGroup (L ⊕ U))
open scoped Classical in
theorem injective_of_coordinates (s : I → FreeGroup U)
    (c : I → U → ℤ)
    (hc : ∀ i j, weight (c j) (s i) = Multiplicative.ofAdd (if i = j then 1 else 0)) :
    Function.Injective (boundary ℤ s) := by
  intro v v' hv
  ext j
  let f := Finsupp.linearCombination ℤ (c j)
  have hf : (AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (chain ℤ) =
      weight (c j) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rw [MonoidHom.comp_apply,chain_of,weight_of]
    change Multiplicative.ofAdd (f (Finsupp.single x 1)) = _
    simp [f]
  have he : f.comp (boundary ℤ s) = Finsupp.lapply j := by
    apply Finsupp.lhom_ext
    intro i x
    have hi : f (chain ℤ (s i)).toAdd = if i = j then 1 else 0 :=
      congrArg Multiplicative.toAdd ((DFunLike.congr_fun hf (s i)).trans (hc i j))
    rw [LinearMap.comp_apply, boundary, Finsupp.linearCombination_single, map_smul, hi]
    change x • _ = (Finsupp.single i x) j
    by_cases h : i = j <;> simp [h]
  have hh : (f.comp (boundary ℤ s)) v = (f.comp (boundary ℤ s)) v' := congrArg f hv
  rw [he] at hh
  exact hh
end Combined
end Deletion
end WhiteheadDirect
namespace WhiteheadDirect
open CyclicTowers.Presentation
section
namespace Pivot
section Transport
variable {A B J : Type*} {r : J → FreeGroup A} {s : J → FreeGroup B}
theorem normal_le {G : Type*} [Group G] {v w : J → G}
    (hc : ∀ j, IsConj (v j) (w j)) :
    Subgroup.normalClosure (Set.range w) ≤ Subgroup.normalClosure (Set.range v) := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨j,rfl⟩
  exact Subgroup.conjugatesOfSet_subset_normalClosure
    (Group.mem_conjugatesOfSet_iff.mpr ⟨v j,Set.mem_range_self j,hc j⟩)
def groupEquiv (e : FreeGroup A ≃* FreeGroup B)
    (hc : ∀ j, IsConj (e (r j)) (s j)) : Old r ≃* Old s := by
  refine QuotientGroup.congr (Subgroup.normalClosure (Set.range r))
    (Subgroup.normalClosure (Set.range s)) e ?_
  change Subgroup.map e.toMonoidHom _ = _
  rw [Subgroup.map_normalClosure _ e.toMonoidHom e.surjective, ← Set.range_comp]
  exact le_antisymm (normal_le (fun j => (hc j).symm)) (normal_le hc)
theorem independent (R : Type*) [CommRing R] (e : FreeGroup A ≃* FreeGroup B)
    (hc : ∀ j, IsConj (e (r j)) (s j)) (hi : Function.Injective (boundary R r)) :
    Function.Injective (boundary R s) := by
  let f := Finsupp.linearCombination R
    (fun b => (chain R (e.symm (FreeGroup.of b))).toAdd)
  have hf : (AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (chain R) =
      (chain R).comp e.symm.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    rw [MonoidHom.comp_apply,chain_of]
    change Multiplicative.ofAdd (f (Finsupp.single b 1)) = chain R (e.symm (FreeGroup.of b))
    simp [f]
  have hd : f.comp (boundary R s) = boundary R r := by
    apply Finsupp.lhom_ext
    intro j x
    have hj : f (chain R (s j)).toAdd = (chain R (r j)).toAdd := by
      have h : f (chain R (s j)).toAdd = (chain R (e.symm (s j))).toAdd :=
        congrArg Multiplicative.toAdd (DFunLike.congr_fun hf (s j))
      obtain ⟨c,hc'⟩ := isConj_iff.mp (hc j)
      rw [h, ← hc', map_mul e.symm, map_mul e.symm, map_inv e.symm, e.symm_apply_apply,
        map_mul (chain R), map_mul (chain R), map_inv (chain R),
        mul_comm _ (chain R (r j)), mul_inv_cancel_right]
    rw [LinearMap.comp_apply, boundary, boundary, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul, hj]
  intro v v' hv
  apply hi
  rw [← hd]
  exact congrArg f hv
end Transport
section Extension
variable {A B U : Type*}
def extend (U : Type*) (e : FreeGroup A ≃* FreeGroup B) :
    FreeGroup (A ⊕ U) →* FreeGroup (B ⊕ U) :=
  FreeGroup.lift (Sum.elim (fun a => FreeGroup.map Sum.inl (e (FreeGroup.of a)))
    (fun u => FreeGroup.of (Sum.inr u)))
@[simp] theorem extend_left (e : FreeGroup A ≃* FreeGroup B) (x : FreeGroup A) :
    extend U e (FreeGroup.map Sum.inl x) = FreeGroup.map Sum.inl (e x) := by
  have h : (extend U e).comp (FreeGroup.map Sum.inl) =
      (FreeGroup.map Sum.inl).comp e.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    simp [extend]
  exact DFunLike.congr_fun h x
@[simp] theorem extend_right (e : FreeGroup A ≃* FreeGroup B) (u : U) :
    extend U e (FreeGroup.of (Sum.inr u)) = FreeGroup.of (Sum.inr u) := by
  simp [extend]
theorem extend_inverse (U : Type*) (e : FreeGroup A ≃* FreeGroup B) :
    (extend U e.symm).comp (extend U e) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun x => ?_
  cases x with
  | inl a =>
    change extend U e.symm (extend U e (FreeGroup.of (Sum.inl a))) = _
    rw [← FreeGroup.map.of, extend_left, extend_left, e.symm_apply_apply, FreeGroup.map.of]
    rfl
  | inr u => simp
def extendEquiv (U : Type*) (e : FreeGroup A ≃* FreeGroup B) :
    FreeGroup (A ⊕ U) ≃* FreeGroup (B ⊕ U) :=
  MonoidHom.toMulEquiv (extend U e) (extend U e.symm)
    (extend_inverse U e) (extend_inverse U e.symm)
end Extension
end Pivot
namespace Ambient
variable {A B J : Type} {r : J → FreeGroup A} {s : J → FreeGroup B}
theorem change_basis_conj (h : Ambient.{u} r) (e : FreeGroup A ≃* FreeGroup B)
    (hc : ∀ j, IsConj (e (r j)) (s j)) : Ambient.{u} s := by
  obtain ⟨I,U,w,hi,hg⟩ := h
  let E := Pivot.extendEquiv U e
  have hc' : ∀ t, IsConj (E (combined r w t)) (combined s (E ∘ w) t) := by
    rintro (j | i)
    · obtain ⟨c,hc'⟩ := isConj_iff.mp (hc j)
      change IsConj (Pivot.extend U e (FreeGroup.map Sum.inl (r j)))
        (FreeGroup.map Sum.inl (s j))
      rw [Pivot.extend_left, ← hc', map_mul, map_mul, map_inv]
      exact isConj_iff.mpr ⟨_,rfl⟩
    · exact IsConj.refl _
  let f := Pivot.groupEquiv E hc'
  exact ⟨I,U,E ∘ w, Pivot.independent ℤ E hc' hi,
    ⟨fun x y => f.symm.injective (hg.elim _ _)⟩⟩
end Ambient
end
end WhiteheadDirect
namespace WhiteheadDirect.Ambient
open CyclicTowers.Presentation
private noncomputable def equivSumComplRange {J : Type} {T : Type u}
    (f : J → T) (hf : Function.Injective f) : J ⊕ ↥(Set.range f)ᶜ ≃ T := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range f))
theorem of_embedding {J L : Type} {T A : Type u}
    (r : J → FreeGroup L) (s : T → FreeGroup A) (f : J → T) (g : L → A)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (eq : ∀ j, FreeGroup.map g (r j) = s (f j))
    (inj : Function.Injective (boundary ℤ s)) (triv : Subsingleton (Old s)) :
    Ambient.{u} r := by
  let e := equivSumComplRange f hf
  let a := equivSumComplRange g hg
  let b : FreeGroup (L ⊕ ↥(Set.range g)ᶜ) ≃* FreeGroup A :=
    MonoidHom.toMulEquiv (FreeGroup.map a) (FreeGroup.map a.symm)
      (by ext x; simp) (by ext x; simp)
  let w := fun i : ↥(Set.range f)ᶜ => b.symm (s (e (.inr i)))
  have compat : ∀ j, FreeGroup.map a (combined r w j) = s (e j) := by
    rintro (j|i)
    · have h : (FreeGroup.map a).comp (FreeGroup.map Sum.inl) = FreeGroup.map g := by
        refine FreeGroup.ext_hom _ _ fun l => ?_
        rw [MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.map.of,FreeGroup.map.of]
        rfl
      exact (DFunLike.congr_fun h (r j)).trans (eq j)
    · exact b.apply_symm_apply _
  have hs : Subsingleton (Old (s ∘ e)) := by
    unfold Old
    rw [e.surjective.range_comp]
    exact triv
  let c := Pivot.groupEquiv (r := combined r w) (s := s ∘ e) b
    (fun j => (compat j : b (combined r w j) = s (e j)) ▸ IsConj.refl _)
  exact ⟨_,_,w,restricted_injective ℤ s _ e a e.injective compat inj,
    ⟨fun x y => c.injective (hs.elim _ _)⟩⟩
end WhiteheadDirect.Ambient
namespace WhiteheadDirect
open Topology CyclicTowers.Topology
open scoped Topology.Homotopy
open OAI.EilenbergGanea.CWCover
theorem lifted_subcomplex {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
    [CWComplex (Set.univ : Set X)] [T2Space X] {p : E → X} (hp : IsCoveringMap p)
    [ContractibleSpace E] (hd : DimLETwo (Set.univ : Set X))
    (S : CWComplex.Subcomplex (Set.univ : Set X))
    (P : ∀ (Y : Type u), [TopologicalSpace Y] → Prop)
    (sub : ∀ B : Stage.{u}, IsSubcomplexOfContractible B → P B.carrier) :
    P (p ⁻¹' (S : Set X) : Set E) := by
  let : T2Space E := t2Space hp
  let := cwComplex hp
  have he : DimLETwo (Set.univ : Set E) := cwComplex_dimension_le hp 2 hd
  let T := liftedSubcomplex hp S
  exact sub (subspaceStage he T)
    ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, he, T, rfl⟩
end WhiteheadDirect
namespace WhiteheadDirect.TwoSphere
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval Topology.Homotopy
abbrev V := Fin 2 → ℝ
abbrev Ambient := ULift.{u} (ℝ × V)
def pole : Ambient.{u} := ⟨0, 0⟩
def fold (x : V) : Ambient.{u} := ⟨1 - ‖x‖, (1 - ‖x‖) • x⟩
theorem fold_continuous : Continuous fold.{u} :=
  continuous_uliftUp.comp ((continuous_const.sub continuous_norm).prodMk
    ((continuous_const.sub continuous_norm).smul continuous_id))
theorem fold_boundary {x : V} (hx : x ∈ sphere 0 1) : fold.{u} x = pole := by
  rw [mem_sphere, dist_zero_right] at hx
  simp [fold, hx, pole]
theorem height_ne {x : V} (hx : x ∈ ball 0 1) : 1 - ‖x‖ ≠ 0 := by
  rw [mem_ball, dist_zero_right] at hx
  exact sub_ne_zero.mpr hx.ne'
theorem fold_ne_pole {x : V} (hx : x ∈ ball 0 1) : fold.{u} x ≠ pole :=
  fun he => height_ne hx (congrArg (fun y : Ambient.{u} => y.down.1) he)
def read (z : Ambient.{u}) : V := z.down.1⁻¹ • z.down.2
theorem read_fold {x : V} (hx : x ∈ ball 0 1) : read (fold.{u} x) = x :=
  inv_smul_smul₀ (height_ne hx) _
def face : PartialEquiv V Ambient.{u} where
  toFun := fold
  invFun := read
  source := ball 0 1
  target := fold '' ball 0 1
  map_source' := fun x hx => ⟨x, hx, rfl⟩
  map_target' := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [read_fold hx]
  left_inv' := fun _ hx => read_fold hx
  right_inv' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [read_fold hx]
theorem face_inverse : ContinuousOn face.{u}.symm face.target := by
  refine ((continuous_fst.comp continuous_uliftDown).continuousOn.inv₀ ?_).smul
    (continuous_snd.comp continuous_uliftDown).continuousOn
  rintro _ ⟨x, hx, rfl⟩
  exact height_ne hx
def vertex : PartialEquiv (Fin 0 → ℝ) Ambient.{u} where
  toFun := fun _ => pole
  invFun := fun _ => 0
  source := ball 0 1
  target := {pole}
  map_source' := fun _ _ => rfl
  map_target' := fun _ _ => by simp
  left_inv' := fun _ _ => Subsingleton.elim _ _
  right_inv' := fun _ hy => hy.symm
inductive Cell : ℕ → Type u where
  | point : Cell 0
  | disk : Cell 2
def chart : (n : ℕ) → Cell.{u} n → PartialEquiv (Fin n → ℝ) Ambient.{u}
  | _, .point => vertex
  | _, .disk => face
theorem no_cell (n : ℕ) (hn : 2 < n) : IsEmpty (Cell.{u} n) := by
  constructor
  intro i
  cases i <;> omega
theorem eventually_empty : ∀ᶠ n in Filter.atTop, IsEmpty (Cell.{u} n) :=
  Filter.eventually_atTop.mpr ⟨3, fun n hn => no_cell n hn⟩
theorem finite_cells (n : ℕ) : Finite (Cell.{u} n) := by
  let : Subsingleton (Cell.{u} n) := by
    constructor
    intro i j
    cases i <;> cases j <;> rfl
  infer_instance
def carrier : Set Ambient.{u} := fold '' closedBall 0 1
abbrev cw : CWComplex carrier.{u} := by
  refine CWComplex.mkFinite _ Cell chart eventually_empty finite_cells ?_ ?_ ?_ ?_ ?_ ?_
  · intro n i
    cases i <;> rfl
  · intro n i
    cases i
    · exact continuous_const.continuousOn
    · exact fold_continuous.continuousOn
  · intro n i
    cases i
    · exact continuous_const.continuousOn
    · exact face_inverse
  · rintro ⟨n,i⟩ _ ⟨m,j⟩ _ h
    cases i <;> cases j
    · exact (h rfl).elim
    · apply Set.disjoint_left.mpr
      rintro _ ⟨_,_,rfl⟩ ⟨x,hx,he⟩
      exact fold_ne_pole hx he
    · apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨_,_,he⟩
      exact fold_ne_pole hx he.symm
    · exact (h rfl).elim
  · intro n i
    cases i
    · intro x hx
      rw [Subsingleton.elim x 0, mem_sphere, dist_self] at hx
      exact (zero_ne_one hx).elim
    · intro x hx
      refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨by decide, mem_iUnion.mpr ⟨Cell.point, ?_⟩⟩⟩
      exact ⟨0, by simp, (fold_boundary hx).symm⟩
  · apply Set.Subset.antisymm
    · apply iUnion_subset
      intro n
      apply iUnion_subset
      intro i
      cases i
      · rintro _ ⟨_, _, rfl⟩
        have h : (1 : V) ∈ sphere 0 1 := by simp
        exact ⟨1, sphere_subset_closedBall h, fold_boundary h⟩
      · exact Set.Subset.rfl
    · exact fun _ hx => mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨Cell.disk, hx⟩⟩
def stage : Stage.{u} :=
  { ambient := Ambient, carrier := carrier, cw := cw, dim := no_cell }
theorem finite : CWComplex.Finite stage.{u}.carrier where
  eventually_isEmpty_cell := eventually_empty
  finite_cell := finite_cells
def quotient : C(Disk 2, stage.{u}.carrier) :=
  ⟨fun x => ⟨fold x.val, x.val, x.property, rfl⟩,
    (fold_continuous.comp continuous_subtype_val).subtype_mk _⟩
theorem quotient_map : IsQuotientMap quotient.{u} := by
  refine IsQuotientMap.of_surjective_continuous ?_ quotient.continuous
  rintro ⟨_,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩, rfl⟩
theorem connected : ConnectedSpace stage.{u}.carrier :=
  quotient_map.surjective.connectedSpace quotient.continuous
theorem same_fiber {x y : Disk 2} (he : quotient.{u} x = quotient y) :
    x = y ∨ x.val ∈ sphere 0 1 ∧ y.val ∈ sphere 0 1 := by
  have he' : fold.{u} x.val = fold y.val := congrArg Subtype.val he
  have hh : 1 - ‖x.val‖ = 1 - ‖y.val‖ :=
    congrArg (fun z : Ambient.{u} => z.down.1) he'
  have hn : ‖x.val‖ = ‖y.val‖ := by linarith
  by_cases hx : ‖x.val‖ = 1
  · right
    simp [← hn, hx]
  · have hx' : x.val ∈ ball 0 1 := by
      have h := x.property
      rw [mem_closedBall, dist_zero_right] at h
      rw [mem_ball, dist_zero_right]
      exact lt_of_le_of_ne h hx
    have hy' : y.val ∈ ball 0 1 := by
      rw [mem_ball, dist_zero_right, ← hn]
      simpa only [mem_ball, dist_zero_right] using hx'
    exact Or.inl (Subtype.ext ((read_fold hx').symm.trans
      ((congrArg read he').trans (read_fold hy'))))
abbrev Rim := sphere (0 : V) 1
def rimMap : C(Rim, Disk 2) :=
  ⟨fun x => ⟨x.val, sphere_subset_closedBall x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
theorem rim_connected : PathConnectedSpace Rim := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  apply Module.one_lt_rank_of_one_lt_finrank
  simp [V]
theorem rim_image (a b : Rim) : quotient.{u} (rimMap a) = quotient (rimMap b) :=
  Subtype.ext ((fold_boundary a.property).trans (fold_boundary b.property).symm)
theorem section_of_cover {E : Type*} [TopologicalSpace E]
    {p : E → stage.{u}.carrier} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    ∃ s : C(stage.{u}.carrier, E), ∀ z, p (s z) = z := by
  obtain ⟨e, he⟩ := hs (quotient (diskCenter 2))
  obtain ⟨g, ⟨_, hg⟩, _⟩ :=
    OAI.EilenbergGanea.CoverTopology.existsUnique_lift_contractible hp quotient _ e he
  have hf : Function.FactorsThrough g quotient.{u} := by
    intro x y heq
    rcases same_fiber heq with heq | ⟨hx,hy⟩
    · exact congrArg g heq
    let := rim_connected
    refine hp.const_of_comp (g.comp rimMap).continuous ?_ ⟨x.val,hx⟩ ⟨y.val,hy⟩
    intro a b
    exact (congrFun hg (rimMap a)).trans
      ((rim_image a b).trans (congrFun hg (rimMap b)).symm)
  refine ⟨quotient_map.lift g hf, ?_⟩
  intro z
  obtain ⟨x, rfl⟩ := quotient_map.surjective z
  exact (congrArg p (DFunLike.congr_fun (quotient_map.lift_comp g hf) x)).trans
    (congrFun hg x)
theorem covering_injective {E : Type*} [TopologicalSpace E] [PreconnectedSpace E]
    {p : E → stage.{u}.carrier} (hp : IsCoveringMap p) (hs : Function.Surjective p) :
    Function.Injective p := by
  obtain ⟨s, hs⟩ := section_of_cover hp hs
  let a := quotient.{u} (diskCenter 2)
  have he : s ∘ p = id :=
    hp.eq_of_comp_eq (s.continuous.comp hp.continuous) continuous_id
      (funext fun x => hs (p x)) (s a) (congrArg s (hs a))
  exact Function.LeftInverse.injective (fun x => congrFun he x)
end WhiteheadDirect.TwoSphere
namespace WhiteheadDirect
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval Topology.Homotopy
namespace TwoSphere
section Coordinates
abbrev Square (n : ℕ) := I^(Fin n)
variable {n : ℕ}
def pack : C(Square n, Disk n) where
  toFun x := ⟨fun i => 2 * (x i : ℝ) - 1, by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(x i).2.1], by linarith [(x i).2.2]⟩⟩
  continuous_toFun := by fun_prop
theorem coordinate_bound (x : Disk n) (i : Fin n) : -1 ≤ x.val i ∧ x.val i ≤ 1 := by
  have hx := x.property
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hx
  simpa only [Real.norm_eq_abs, abs_le] using hx i
def unpack : C(Disk n, Square n) where
  toFun x i := ⟨(x.val i + 1) / 2, by
    obtain ⟨h₁,h₂⟩ := coordinate_bound x i
    exact ⟨by linarith, by linarith⟩⟩
  continuous_toFun := by
    apply continuous_pi
    intro i
    apply Continuous.subtype_mk
    have hv : Continuous (fun x : Disk n => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    exact (hv.add (continuous_const (y := (1 : ℝ)))).div_const (2 : ℝ)
theorem pack_unpack (x : Disk n) : pack (unpack x) = x := by
  apply Subtype.ext
  funext i
  change 2 * ((x.val i + 1) / 2) - 1 = x.val i
  ring
theorem unpack_pack (x : Square n) : unpack (pack x) = x := by
  funext i
  apply Subtype.ext
  change (2 * (x i : ℝ) - 1 + 1) / 2 = (x i : ℝ)
  ring
theorem pack_rim {x : Square n} (hx : x ∈ Cube.boundary (Fin n)) : (pack x).val ∈ sphere 0 1 := by
  have h := (pack x).property
  rw [mem_closedBall, dist_zero_right] at h
  rw [mem_sphere, dist_zero_right]
  apply h.eq_of_not_lt
  intro hl
  obtain ⟨i, hi⟩ := hx
  have hi' := (pi_norm_lt_iff zero_lt_one).mp hl i
  change ‖2 * (x i : ℝ) - 1‖ < 1 at hi'
  rcases hi with hi | hi <;> norm_num [hi] at hi'
theorem unpack_rim {x : Disk n} (hx : x.val ∈ sphere 0 1) : unpack x ∈ Cube.boundary (Fin n) := by
  rw [mem_sphere, dist_zero_right] at hx
  by_contra hn
  have h : ‖x.val‖ < 1 := by
    apply (pi_norm_lt_iff zero_lt_one).mpr
    intro i
    obtain ⟨h₁,h₂⟩ := coordinate_bound x i
    rw [Real.norm_eq_abs, abs_lt]
    constructor
    · apply lt_of_le_of_ne h₁
      intro hi
      apply hn
      refine ⟨i, Or.inl (Subtype.ext ?_)⟩
      change (x.val i + 1) / 2 = (0 : ℝ)
      linarith
    · apply lt_of_le_of_ne h₂
      intro hi
      apply hn
      refine ⟨i, Or.inr (Subtype.ext ?_)⟩
      change (x.val i + 1) / 2 = (1 : ℝ)
      linarith
  exact h.ne hx
end Coordinates
def fromCube : C(CubeSphere (Fin 2), stage.{u}.carrier) :=
  ⟨Quot.lift (quotient.comp pack) (fun _ _ h => Subtype.ext
    ((fold_boundary (pack_rim h.1)).trans (fold_boundary (pack_rim h.2)).symm)),
    continuous_quot_lift _ (quotient.comp pack).continuous⟩
def toCubeData : C(Disk 2, CubeSphere (Fin 2)) :=
  ⟨fun x => quotientPoint (unpack x), continuous_quotientPoint.comp unpack.continuous⟩
theorem toCube_factors : Function.FactorsThrough toCubeData quotient.{u} := by
  intro x y he
  rcases same_fiber he with he | ⟨hx,hy⟩
  · exact congrArg toCubeData he
  · exact boundary_eq (unpack_rim hx) (unpack_rim hy)
def toCube : C(stage.{u}.carrier, CubeSphere (Fin 2)) :=
  quotient_map.lift toCubeData toCube_factors
theorem toCube_quotient (x : Disk 2) :
    toCube (quotient.{u} x) = quotientPoint (unpack x) :=
  DFunLike.congr_fun (quotient_map.lift_comp toCubeData toCube_factors) x
theorem toCube_fromCube (x : CubeSphere (Fin 2)) : toCube (fromCube.{u} x) = x := by
  obtain ⟨x⟩ := x
  change toCube (quotient.{u} (pack x)) = quotientPoint x
  rw [toCube_quotient, unpack_pack]
end TwoSphere
end WhiteheadDirect
namespace WhiteheadDirect.Cells
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
open TwoSphere in
theorem disk_relative (y : Y) (hp : Subsingleton (π_ n Y y))
    (f : C(Disk n,Y)) (hb : ∀ z : Disk n, ‖z.val‖ = 1 → f z = y) :
    f.HomotopicRel (ContinuousMap.const _ y) {z | ‖z.val‖ = 1} := by
  let g : Ω^ (Fin n) Y y := ⟨f.comp pack, fun z hz => hb (pack z)
    (by simpa only [mem_sphere, dist_zero_right] using pack_rim hz)⟩
  have hh : GenLoop.Homotopic g GenLoop.const :=
    Quotient.exact (hp.elim (⟦g⟧ : π_ n Y y) ⟦GenLoop.const⟧)
  obtain ⟨H⟩ := hh
  refine ⟨{ toFun := fun p => H (p.1, unpack p.2)
            continuous_toFun := H.continuous.comp
              (continuous_fst.prodMk (unpack.continuous.comp continuous_snd))
            map_zero_left := ?_
            map_one_left := fun z => H.apply_one (unpack z)
            prop' := ?_ }⟩
  · intro z
    exact (H.apply_zero (unpack z)).trans (congrArg f (pack_unpack z))
  · intro t z hz
    have hr : z.val ∈ sphere 0 1 := by rw [mem_sphere,dist_zero_right]; exact hz
    exact (H.eq_fst t (unpack_rim hr)).trans (congrArg f (pack_unpack z))
open CyclicTowers.DiskHEP in
def attach (a : Attachment X J n) (j : J) : C(Boundary n,a.lower) :=
  ⟨fun b => ⟨a.chart j (boundaryInclusion n b), a.boundary _ _ (by
      change ‖b.val‖ = 1
      simpa only [mem_sphere,dist_zero_right] using b.property)⟩,
    ((a.chart j).continuous.comp (boundaryInclusion n).continuous).subtype_mk _⟩
theorem disk_step (a : Attachment X J n) (j : J) (f : C(X,Y)) (y : Y)
    (hp : Subsingleton (π_ n Y y))
    (H : (f.comp (incl a.lower)).Homotopy (ContinuousMap.const _ y)) :
    ∃ K : (f.comp (a.chart j)).Homotopy (ContinuousMap.const _ y),
      ∀ (t : I) (z : Disk n) (hz : ‖z.val‖ = 1), K (t,z) =
        (H.trans (.refl _)) (t,⟨a.chart j z, a.boundary j z hz⟩) := by
  let d := f.comp (a.chart j)
  let wall : C(I × CyclicTowers.DiskHEP.Boundary n,Y) :=
    ⟨fun p => H (p.1, attach a j p.2), H.continuous.comp
      (continuous_fst.prodMk ((attach a j).continuous.comp continuous_snd))⟩
  have hz : ∀ b, wall (0,b) = d (CyclicTowers.DiskHEP.boundaryInclusion n b) :=
    fun b => H.apply_zero (attach a j b)
  let ext := CyclicTowers.DiskHEP.extend d wall hz
  let g : C(Disk n,Y) := ⟨fun z => ext (1,z),ext.continuous.comp
    (continuous_const.prodMk continuous_id)⟩
  let L : d.Homotopy g :=
    { toFun := ext
      continuous_toFun := ext.continuous
      map_zero_left := CyclicTowers.DiskHEP.extend_zero d wall hz
      map_one_left := fun _ => rfl }
  have side (t : I) (z : Disk n) (hz' : ‖z.val‖ = 1) :
      L (t,z) = H (t,⟨a.chart j z, a.boundary j z hz'⟩) :=
    CyclicTowers.DiskHEP.extend_side d wall hz t
      ⟨z.val,by rw [mem_sphere, dist_zero_right]; exact hz'⟩
  have last (z : Disk n) (hz' : ‖z.val‖ = 1) : g z = y :=
    (side 1 z hz').trans (H.apply_one _)
  obtain ⟨R⟩ := disk_relative y hp g last
  refine ⟨L.trans R.toHomotopy, ?_⟩
  intro t z hz'
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split
  · exact side _ z hz'
  · exact (R.eq_fst _ (show z ∈ {w : Disk n | ‖w.val‖ = 1} from hz')).trans (last z hz')
theorem glue (a : Attachment X J n) (l : C(a.lower,Y)) (d : J → C(Disk n,Y))
    (h : ∀ j (z : Disk n) (hz : ‖z.val‖ = 1),
      d j z = l ⟨a.chart j z, a.boundary j z hz⟩) :
    ∃ g : C(X,Y), (∀ x : a.lower, g x.val = l x) ∧ ∀ j z, g (a.chart j z) = d j z := by
  let u : C(a.Rep,Y) :=
    ⟨Sum.elim l (fun p => d p.1 p.2),
      continuous_sum_dom.mpr ⟨l.continuous, continuous_sigma fun j => (d j).continuous⟩⟩
  let q : C(a.Rep,X) := ⟨a.q,a.quotient.continuous⟩
  have hq : IsQuotientMap q := a.quotient
  have low (p : a.Rep) (hp : a.q p ∈ a.lower) : u p = l ⟨a.q p,hp⟩ := by
    rcases p with x | ⟨j,z⟩
    · rfl
    · have he := (a.radius_eq_one_iff _).mpr hp
      change a.radius (a.chart j z) = 1 at he
      rw [a.radius_chart] at he
      exact h j z he
  have hf : Function.FactorsThrough u q := by
    intro p r he
    change a.q p = a.q r at he
    by_cases hp : a.q p ∈ a.lower
    · have hr : a.q r ∈ a.lower := he ▸ hp
      exact (low p hp).trans ((congrArg l (Subtype.ext he)).trans (low r hr).symm)
    have hr : a.q r ∉ a.lower := he ▸ hp
    rcases p with x | ⟨j,z⟩
    · exact (hp x.property).elim
    rcases r with x | ⟨k,w⟩
    · exact (hr x.property).elim
    have hz := lt_of_le_of_ne (Attachment.disk_norm_le z) (fun h => hp (a.boundary j z h))
    have hw := lt_of_le_of_ne (Attachment.disk_norm_le w) (fun h => hr (a.boundary k w h))
    obtain ⟨rfl,rfl⟩ := a.disjoint j k z w hz hw he
    rfl
  exact ⟨hq.lift u hf,
    fun x => DFunLike.congr_fun (hq.lift_comp u hf) (.inl x),
    fun j z => DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨j,z⟩)⟩
theorem attachment_step (a : Attachment X J n) (f : C(X,Y)) (y : Y)
    (hp : Subsingleton (π_ n Y y))
    (h : (f.comp (incl a.lower)).Homotopic (ContinuousMap.const _ y)) :
    f.Homotopic (ContinuousMap.const _ y) := by
  obtain ⟨H⟩ := h
  choose K hk using fun j => disk_step a j f y hp H
  let L := H.trans (.refl _)
  let l := (L.toContinuousMap.comp ContinuousMap.prodSwap).curry
  let d (j : J) := ((K j).toContinuousMap.comp ContinuousMap.prodSwap).curry
  obtain ⟨g,hl,hd⟩ := glue a l d
    (fun j z hz => ContinuousMap.ext fun t => hk j t z hz)
  let A := g.uncurry.comp ContinuousMap.prodSwap
  refine ⟨{ toFun := A
            continuous_toFun := A.continuous
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact (DFunLike.congr_fun (hl w) 0).trans (L.apply_zero w)
    · exact (DFunLike.congr_fun (hd j z) 0).trans ((K j).apply_zero z)
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact (DFunLike.congr_fun (hl w) 1).trans (L.apply_one w)
    · exact (DFunLike.congr_fun (hd j z) 1).trans ((K j).apply_one z)
theorem contract_from_stage (m : ℕ) (A : Stage.{u})
    (hd : ∀ k : ℕ, m < k → IsEmpty (RelCWComplex.cell A.carrier k))
    (f : C(A.carrier,Y)) (y : Y) (hp : ∀ k : ℕ, k ≤ m → Subsingleton (π_ k Y y)) :
    f.Homotopic (ContinuousMap.const _ y) := by
  induction m generalizing A with
  | zero =>
    let := A.internal
    apply attachment_step (actualAttachment 0 hd) f y (hp 0 le_rfl)
    have he : f.comp (incl (actualAttachment 0 hd).lower) = ContinuousMap.const _ y := by
      apply ContinuousMap.ext
      intro z
      have hh : z.val ∈ (CWComplex.skeletonLT (univ : Set A.carrier) 0 : Set A.carrier) :=
        z.property
      rw [CWComplex.skeletonLT_zero_eq_empty] at hh
      exact False.elim hh
    exact he ▸ ContinuousMap.Homotopic.refl _
  | succ m ih =>
    let := A.internal
    apply attachment_step (actualAttachment (m+1) hd) f y (hp _ le_rfl)
    let S := CWComplex.skeletonLT (univ : Set A.carrier) (↑(m+1 : ℕ))
    let B := subspaceStage (E := A.carrier) A.dim S
    refine ih B ?_ _ (fun k hk => hp k (Nat.le_succ_of_le hk))
    intro k hk
    constructor
    intro i
    have hi : i.val ∈ (CWComplex.skeletonLT (univ : Set A.carrier) (↑(m+1 : ℕ))).I k := i.property
    have hi' := (Set.ext_iff.mp
      (RelCWComplex.skeletonLT_I (univ : Set A.carrier) (↑(m+1 : ℕ)) k) i.val).mp hi
    have hlt : (k : ℕ∞) < ↑(m+1 : ℕ) := hi'
    exact (not_lt.mpr (show (↑(m+1 : ℕ) : ℕ∞) ≤ k by exact_mod_cast Nat.succ_le_of_lt hk)) hlt
theorem contractible [PathConnectedSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    (hd : DimLETwo (Set.univ : Set X)) (x : X)
    (h1 : Subsingleton (π_ 1 X x)) (h2 : Subsingleton (π_ 2 X x)) : ContractibleSpace X := by
  let A : Stage := { ambient := X, carrier := univ, dim := hd }
  let f : C(A.carrier,X) := incl univ
  have hp (k : ℕ) (hk : k ≤ 2) : Subsingleton (π_ k X x) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
    · exact h1
    · exact h2
  have hh := contract_from_stage 2 A hd f x hp
  let e : C(X,A.carrier) := ⟨fun z => ⟨z,trivial⟩,continuous_id.subtype_mk _⟩
  exact (contractible_iff_id_nullhomotopic X).mpr ⟨x,hh.comp (.refl e)⟩
end WhiteheadDirect.Cells
namespace WhiteheadDirect.AttachEquivCylinder
open Set Metric Topology CyclicTowers.DiskHEP
open scoped unitInterval
variable {n : ℕ} {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
def top (n : ℕ) : C(Disk n,I × Disk n) :=
  ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩
def projected (n : ℕ) : C(Disk n,I × Disk n) :=
  ⟨fun z => (retract n (1,z)).val, continuous_subtype_val.comp
    ((retract n).continuous.comp (continuous_const.prodMk continuous_id))⟩
theorem projected_rim (z : Disk n) (hz : ‖z.val‖ = 1) :
    projected n z = (1,z) :=
  congrArg Subtype.val (retract_corner (⟨(1,z), Or.inr hz⟩ : Corner n))
theorem project_top (n : ℕ) :
    (top n).HomotopicRel (projected n) {z | ‖z.val‖ = 1} := by
  let r := projected n
  let h (t : I) (z : Disk n) : I × Disk n :=
    (⟨(1 - t.val) • (1 : ℝ) + t.val • (r z).1.val,
       convex_Icc (0 : ℝ) 1 (right_mem_Icc.mpr zero_le_one) (r z).1.property
         (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩,
     ⟨(1 - t.val) • z.val + t.val • (r z).2.val,
       convex_closedBall 0 1 z.property (r z).2.property (sub_nonneg.mpr t.property.2)
         t.property.1 (sub_add_cancel _ _)⟩)
  refine ⟨{ toFun := fun p => h p.1 p.2
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · unfold h
    fun_prop
  · intro z
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,top]
  · intro z
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,r]
  · intro t z hz
    have hr : r z = (1,z) := projected_rim z hz
    apply Prod.ext <;> apply Subtype.ext <;> simp [h,hr,top,← add_smul]
theorem top_to_projection (L : C(I × Disk n,Y)) :
    (L.comp (top n)).HomotopicRel (L.comp (projected n)) {z | ‖z.val‖ = 1} := by
  obtain ⟨H⟩ := project_top n
  exact ⟨{ toFun := L.comp H.toContinuousMap
           continuous_toFun := (L.comp H.toContinuousMap).continuous
           map_zero_left := fun z => congrArg L (H.apply_zero z)
           map_one_left := fun z => congrArg L (H.apply_one z)
           prop' := fun t _ hz => congrArg L (H.eq_fst t hz) }⟩
theorem tops (L R : C(I × Disk n,Y))
    (base : ∀ z, L (0,z) = R (0,z))
    (rim : ∀ t z, L (t,boundaryInclusion n z) = R (t,boundaryInclusion n z)) :
    (L.comp (top n)).HomotopicRel (R.comp (top n)) {z | ‖z.val‖ = 1} := by
  have corner (z : Corner n) : L z.val = R z.val := by
    obtain ⟨w,rfl⟩ := cornerQuot_surjective n z
    rcases w with w | ⟨t,w⟩
    · exact base w
    · exact rim t w
  have h : L.comp (projected n) = R.comp (projected n) :=
    ContinuousMap.ext fun z => corner (retract n (1,z))
  have hl := top_to_projection L
  rw [h] at hl
  exact hl.trans (top_to_projection R).symm
end WhiteheadDirect.AttachEquivCylinder
namespace WhiteheadDirect
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (Boundary boundaryInclusion extend extend_side extend_zero)
open scoped unitInterval
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
structure AttachEquiv (a : Attachment X J n) (b : Attachment Y J n) where
  e : a.lower ≃ₜ b.lower
  slide : ∀ j, (Cells.attach b j).Homotopy
    ((⟨e, e.continuous⟩ : C(a.lower,b.lower)).comp (Cells.attach a j))
namespace AttachEquiv
variable {a : Attachment X J n} {b : Attachment Y J n} (E : AttachEquiv a b)
def symm : AttachEquiv b a where
  e := E.e.symm
  slide j := {
    toFun := fun p => E.e.symm ((E.slide j).symm p)
    continuous_toFun := E.e.symm.continuous.comp (E.slide j).symm.continuous
    map_zero_left := fun z => (congrArg E.e.symm ((E.slide j).symm.apply_zero z)).trans
      (E.e.symm_apply_apply _)
    map_one_left := fun z => congrArg E.e.symm ((E.slide j).symm.apply_one z) }
def wall (j : J) : C(I × Boundary n,Y) :=
  (incl b.lower).comp (E.slide j).toContinuousMap
theorem compat (j : J) (z : Boundary n) :
    E.wall j (0,z) = b.chart j (boundaryInclusion n z) :=
  congrArg Subtype.val ((E.slide j).apply_zero z)
def cylinder (j : J) : C(I × Disk n,Y) :=
  extend (b.chart j) (E.wall j) (E.compat j)
theorem cylinder_zero (j : J) (z : Disk n) : E.cylinder j (0,z) = b.chart j z :=
  extend_zero _ _ _ z
theorem cylinder_side (j : J) (t : I) (z : Boundary n) :
    E.cylinder j (t,boundaryInclusion n z) = (E.slide j (t,z)).val :=
  extend_side _ _ _ t z
theorem glue : ∃ f : C(X,Y),
    (∀ x : a.lower, f x.val = (E.e x).val) ∧
    ∀ j z, f (a.chart j z) = E.cylinder j (1,z) := by
  let l : C(a.lower,Y) := ⟨fun x => (E.e x).val, continuous_subtype_val.comp E.e.continuous⟩
  let d (j : J) := (E.cylinder j).comp (AttachEquivCylinder.top n)
  apply Cells.glue a l d
  intro j z hz
  let w : Boundary n := ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact hz⟩
  exact (E.cylinder_side j 1 w).trans (congrArg Subtype.val ((E.slide j).apply_one w))
def map : C(X,Y) := E.glue.choose
theorem map_lower (x : a.lower) : E.map x.val = (E.e x).val :=
  E.glue.choose_spec.1 x
theorem map_chart (j : J) (z : Disk n) : E.map (a.chart j z) = E.cylinder j (1,z) :=
  E.glue.choose_spec.2 j z
variable {U V K : Type*} [TopologicalSpace U] [TopologicalSpace V] {c : Attachment U K n} {d : Attachment V K n}
theorem disk_roundtrip (D : AttachEquiv b a)
    (side : ∀ j t z, D.e (E.slide j (t,z)) = D.slide j (σ t,z)) (j : J) :
    ((D.map.comp E.map).comp (a.chart j)).HomotopicRel (a.chart j) {z | ‖z.val‖ = 1} := by
  let L := D.map.comp (E.cylinder j)
  let rev : C(I × Disk n,I × Disk n) := ⟨fun p => (σ p.1,p.2), by fun_prop⟩
  let R := (D.cylinder j).comp rev
  have base (z : Disk n) : L (0,z) = R (0,z) := by
    change D.map (E.cylinder j (0,z)) = D.cylinder j (σ 0,z)
    rw [E.cylinder_zero,D.map_chart,unitInterval.symm_zero]
  have rim (t : I) (z : Boundary n) :
      L (t,boundaryInclusion n z) = R (t,boundaryInclusion n z) := by
    change D.map (E.cylinder j (t,boundaryInclusion n z)) =
      D.cylinder j (σ t,boundaryInclusion n z)
    rw [E.cylinder_side,D.map_lower,D.cylinder_side,side]
  have hl : L.comp (AttachEquivCylinder.top n) = (D.map.comp E.map).comp (a.chart j) :=
    ContinuousMap.ext fun z => congrArg D.map (E.map_chart j z).symm
  have hr : R.comp (AttachEquivCylinder.top n) = a.chart j := by
    apply ContinuousMap.ext
    intro z
    change D.cylinder j (σ 1,z) = a.chart j z
    rw [unitInterval.symm_one,D.cylinder_zero]
  have h := AttachEquivCylinder.tops L R base rim
  rw [hl,hr] at h
  exact h
theorem roundtrip (D : AttachEquiv b a)
    (low : ∀ x, D.e (E.e x) = x)
    (side : ∀ j t z, D.e (E.slide j (t,z)) = D.slide j (σ t,z)) :
    (D.map.comp E.map).HomotopicRel (ContinuousMap.id X) a.lower := by
  have hlower (x : a.lower) : (D.map.comp E.map) x.val = x.val := by
    rw [ContinuousMap.comp_apply,E.map_lower,D.map_lower, low]
  let H (j : J) := (E.disk_roundtrip D side j).some
  let l := ((ContinuousMap.Homotopy.refl (incl a.lower)).toContinuousMap.comp
    ContinuousMap.prodSwap).curry
  let d (j : J) := ((H j).toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap).curry
  have rim (j : J) (z : Disk n) (hz : ‖z.val‖ = 1) :
      d j z = l ⟨a.chart j z,a.boundary j z hz⟩ := by
    apply ContinuousMap.ext
    intro t
    exact ((H j).eq_fst t (show z ∈ {w : Disk n | ‖w.val‖ = 1} from hz)).trans
      (hlower ⟨a.chart j z,a.boundary j z hz⟩)
  obtain ⟨g,hl,hd⟩ := Cells.glue a l d rim
  let G := g.uncurry.comp ContinuousMap.prodSwap
  refine ⟨{ toFun := G
            continuous_toFun := G.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact (DFunLike.congr_fun (hl w) 0).trans (hlower w).symm
    · exact (DFunLike.congr_fun (hd j z) 0).trans ((H j).apply_zero z)
  · intro x
    obtain ⟨p,rfl⟩ := a.quotient.surjective x
    rcases p with w | ⟨j,z⟩
    · exact DFunLike.congr_fun (hl w) 1
    · exact (DFunLike.congr_fun (hd j z) 1).trans ((H j).apply_one z)
  · intro t x hx
    exact (DFunLike.congr_fun (hl ⟨x,hx⟩) t).trans (hlower ⟨x,hx⟩).symm
theorem left_inv : (E.symm.map.comp E.map).HomotopicRel (ContinuousMap.id X) a.lower := by
  apply E.roundtrip E.symm E.e.symm_apply_apply
  intro j t z
  change E.e.symm (E.slide j (t,z)) = E.e.symm (E.slide j (σ (σ t),z))
  rw [unitInterval.symm_symm]
theorem right_inv : (E.map.comp E.symm.map).HomotopicRel (ContinuousMap.id Y) b.lower := by
  apply E.symm.roundtrip E E.e.apply_symm_apply
  intro j t z
  exact E.e.apply_symm_apply (E.slide j (σ t,z))
def equiv : ContinuousMap.HomotopyEquiv X Y where
  toFun := E.map
  invFun := E.symm.map
  left_inv := ⟨E.left_inv.some.toHomotopy⟩
  right_inv := ⟨E.right_inv.some.toHomotopy⟩
end AttachEquiv
end WhiteheadDirect
namespace WhiteheadDirect
open Set Metric Topology CyclicTowers.Topology CyclicTowers.Presentation
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
namespace Rose
variable {X Y J L : Type*} [TopologicalSpace X] [TopologicalSpace Y]
structure Bouquet (L : Type*) (x : X) where
  edge : L → Path x x
  quotient : IsQuotientMap (Sum.elim (fun _ : Unit => x)
    (fun p : Σ _ : L, I => edge p.1 p.2))
  away : ∀ l t, edge l t = x → t = 0 ∨ t = 1
  disjoint : ∀ l k s t, edge l s ≠ x → edge l s = edge k t → l = k ∧ s = t
theorem Bouquet.glue {x : X} (b : Bouquet L x) (y : Y) (p : L → Path y y) :
    ∃ f : C(X,Y), f x = y ∧ ∀ l t, f (b.edge l t) = p l t := by
  let u : C(Unit ⊕ (Σ _ : L, I),Y) :=
    ⟨Sum.elim (fun _ => y) (fun z => p z.1 z.2),
      continuous_sum_dom.mpr ⟨continuous_const, continuous_sigma fun l => (p l).continuous⟩⟩
  let q : C(Unit ⊕ (Σ _ : L, I),X) :=
    ⟨Sum.elim (fun _ => x) (fun z => b.edge z.1 z.2), b.quotient.continuous⟩
  have hq : IsQuotientMap q := b.quotient
  have base (z) (hz : q z = x) : u z = y := by
    rcases z with _ | ⟨l,t⟩
    · rfl
    rcases b.away l t hz with rfl | rfl
    · exact (p l).source
    · exact (p l).target
  have hf : Function.FactorsThrough u q := by
    intro z w he
    by_cases hz : q z = x
    · exact (base z hz).trans (base w (he.symm.trans hz)).symm
    rcases z with _ | ⟨l,s⟩
    · exact (hz rfl).elim
    rcases w with _ | ⟨k,t⟩
    · exact (hz he).elim
    obtain ⟨rfl,rfl⟩ := b.disjoint l k s t hz he
    rfl
  exact ⟨hq.lift u hf, DFunLike.congr_fun (hq.lift_comp u hf) (.inl ()),
    fun l t => DFunLike.congr_fun (hq.lift_comp u hf) (.inr ⟨l,t⟩)⟩
end Rose
end WhiteheadDirect
namespace WhiteheadDirect.Rose
open Set Metric Topology CyclicTowers.Topology CyclicTowers.Presentation
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Topology.Homotopy
open TwoSphere
variable {X J L : Type*} [TopologicalSpace X]
def square (u v : I) : Disk 2 := pack (fun i => if i = 0 then u else v)
def U (z : Disk 2) := unpack z 0
def Vt (z : Disk 2) := unpack z 1
theorem continuous_U : Continuous U := (continuous_apply _).comp unpack.continuous
theorem continuous_Vt : Continuous Vt := (continuous_apply _).comp unpack.continuous
theorem square_uv (z : Disk 2) : square (U z) (Vt z) = z := by
  refine (congrArg pack ?_).trans (pack_unpack z)
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
theorem boundary_square (z : Disk 2) (hz : ‖z.val‖ = 1) :
    Vt z = 0 ∨ U z = 0 ∨ U z = 1 ∨ Vt z = 1 := by
  have h : z.val ∈ sphere 0 1 := by rw [mem_sphere, dist_zero_right]; exact hz
  obtain ⟨i,hi⟩ := unpack_rim h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact hi.elim (fun a => .inr (.inl a)) (fun a => .inr (.inr (.inl a)))
  · exact hi.elim Or.inl (fun a => .inr (.inr (.inr a)))
end WhiteheadDirect.Rose
namespace WhiteheadDirect.Pause
open Set Metric Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
open Rose
variable (g : C(I,I))
theorem horizontal (s t : I) : U (square s t) = s := by
  rw [U,square,TwoSphere.unpack_pack]
  rfl
theorem vertical (s t : I) : Vt (square s t) = t := by
  rw [Vt,square,TwoSphere.unpack_pack]
  rfl
end WhiteheadDirect.Pause
namespace WhiteheadDirect.Period
open Set Metric Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
open TwoSphere
abbrev S := Metric.sphere (0 : Fin 2 → ℝ) 1
def high (t : I) : I :=
  ⟨min 1 (2 * (t : ℝ)),le_min zero_le_one (by linarith [t.2.1]),min_le_left _ _⟩
def low (t : I) : I :=
  ⟨max 0 (2 * (t : ℝ) - 1),le_max_left _ _,max_le zero_le_one (by linarith [t.2.2])⟩
theorem continuous_high : Continuous high :=
  (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
theorem continuous_low : Continuous low :=
  (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub
    continuous_const)).subtype_mk _
theorem extreme (t : I) : high t = 1 ∨ low t = 0 := by
  rcases le_total 1 (2 * (t : ℝ)) with h | h
  · exact Or.inl (Subtype.ext (min_eq_left h))
  · exact Or.inr (Subtype.ext (max_eq_left (sub_nonpos.mpr h)))
theorem sum_coords (t : I) : (high t : ℝ) + (low t : ℝ) = 2 * t := by
  change min 1 (2 * (t : ℝ)) + max 0 (2 * (t : ℝ) - 1) = _
  rcases le_total 1 (2 * (t : ℝ)) with h | h
  · rw [min_eq_left h,max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left (sub_nonpos.mpr h)]
    ring
theorem param (u v : I) (h : u = 1 ∨ v = 0) : ∃ t : I, high t = u ∧ low t = v := by
  let t : I := ⟨((u : ℝ) + v) / 2, by
    exact ⟨by linarith [u.2.1,v.2.1], by linarith [u.2.2,v.2.2]⟩⟩
  have he : 2 * (t : ℝ) = (u : ℝ) + v := by dsimp [t]; ring
  refine ⟨t,Subtype.ext ?_,Subtype.ext ?_⟩
  · change min 1 (2 * (t : ℝ)) = _
    rw [he]
    rcases h with rfl | rfl
    · exact min_eq_left (by simp [v.2.1])
    · simpa only [Set.Icc.coe_zero,add_zero] using min_eq_right u.2.2
  · change max 0 (2 * (t : ℝ) - 1) = _
    rw [he]
    rcases h with rfl | rfl
    · rw [Set.Icc.coe_one,add_sub_cancel_left,max_eq_right v.2.1]
    · rw [Set.Icc.coe_zero,add_zero,max_eq_left (sub_nonpos.mpr u.2.2)]
def pair (u v : I) : Square 2 := fun i => if i = 0 then u else v
theorem pair_surj (z : Square 2) : pair (z 0) (z 1) = z := by
  funext i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
theorem pair_continuous {Z : Type*} [TopologicalSpace Z] {f g : Z → I}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z => pair (f z) (g z)) := by
  apply continuous_pi
  intro i
  by_cases h : i = 0
  · simpa only [pair,h,ite_true] using hf
  · simpa only [pair,h,ite_false] using hg
def first : C(I,S) where
  toFun t := ⟨(pack (pair (high t) (low t))).val, by
    apply pack_rim
    rcases extreme t with h|h
    · exact ⟨0,Or.inr h⟩
    · exact ⟨1,Or.inl h⟩⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h := continuous_subtype_val.comp
      (pack.continuous.comp (pair_continuous continuous_high continuous_low))
    exact h
def second : C(I,S) where
  toFun t := ⟨(pack (pair (low t) (high t))).val, by
    apply pack_rim
    rcases extreme t with h|h
    · exact ⟨1,Or.inr h⟩
    · exact ⟨0,Or.inl h⟩⟩
  continuous_toFun := by
    apply continuous_induced_rng.mpr
    have h := continuous_subtype_val.comp
      (pack.continuous.comp (pair_continuous continuous_low continuous_high))
    exact h
theorem first_zero : first 0 = second 0 := by
  have he : high 0 = low 0 := Subtype.ext (by norm_num [high,low])
  apply Subtype.ext
  change (pack (pair (high 0) (low 0))).val = (pack (pair (low 0) (high 0))).val
  rw [he]
theorem first_one : first 1 = second 1 := by
  have he : high 1 = low 1 := Subtype.ext (by norm_num [high,low])
  apply Subtype.ext
  change (pack (pair (high 1) (low 1))).val = (pack (pair (low 1) (high 1))).val
  rw [he]
def time (z : S) : ℝ :=
  (unpack (rimMap z) 0 : ℝ) + (unpack (rimMap z) 1 : ℝ)
theorem read_first (t : I) : unpack (rimMap (first t)) = pair (high t) (low t) :=
  unpack_pack _
theorem read_second (t : I) : unpack (rimMap (second t)) = pair (low t) (high t) :=
  unpack_pack _
theorem time_first (t : I) : time (first t) = 2 * t := by
  rw [time,read_first]
  exact sum_coords t
theorem time_second (t : I) : time (second t) = 2 * t := by
  rw [time,read_second,add_comm]
  exact sum_coords t
theorem overlap (t : I) (he : first t = second t) : t = 0 ∨ t = 1 := by
  have h : high t = low t :=
    congrFun ((read_first t).symm.trans ((congrArg (fun z => unpack (rimMap z)) he).trans
      (read_second t))) 0
  have ht := sum_coords t
  rcases extreme t with he | he
  · right
    rw [← h,he,Set.Icc.coe_one] at ht
    apply Subtype.ext
    rw [Set.Icc.coe_one]
    linarith
  · left
    rw [h,he,Set.Icc.coe_zero] at ht
    apply Subtype.ext
    rw [Set.Icc.coe_zero]
    linarith
def arcs : C(I ⊕ I,S) :=
  ⟨Sum.elim first second, continuous_sum_dom.mpr ⟨first.continuous,second.continuous⟩⟩
theorem arcs_quotient : IsQuotientMap arcs := by
  apply IsQuotientMap.of_surjective_continuous _ arcs.continuous
  intro z
  let q := unpack (rimMap z)
  have he : pack (pair (q 0) (q 1)) = rimMap z := by
    rw [pair_surj]
    exact pack_unpack _
  have hx : (q 0 = 1 ∨ q 1 = 0) ∨ (q 1 = 1 ∨ q 0 = 0) := by
    obtain ⟨i,hi⟩ := unpack_rim (x := rimMap z) z.property
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact hi.elim (fun h => .inr (.inr h)) (fun h => .inl (.inl h))
    · exact hi.elim (fun h => .inl (.inr h)) (fun h => .inr (.inl h))
  rcases hx with h|h
  · obtain ⟨t,hu,hv⟩ := param _ _ h
    refine ⟨Sum.inl t,Subtype.ext ?_⟩
    change (pack (pair (high t) (low t))).val = _
    rw [hu,hv,he]
    rfl
  · obtain ⟨t,hu,hv⟩ := param _ _ h
    refine ⟨Sum.inr t,Subtype.ext ?_⟩
    change (pack (pair (low t) (high t))).val = _
    rw [hu,hv,he]
    rfl
end WhiteheadDirect.Period
namespace WhiteheadDirect
open Set Metric Topology
open scoped unitInterval
open Rose TwoSphere
private theorem rim_norm (z : Period.S) : ‖(rimMap z).val‖ = 1 := by
  change ‖z.val‖ = 1
  simpa only [mem_sphere,dist_zero_right] using z.property
theorem rimSlide_coords (z : Period.S) :
    ∃ s r : I, z.val = (square s r).val ∧ (s = 0 ∨ s = 1 ∨ r = 1 ∨ r = 0) := by
  refine ⟨U (rimMap z),Vt (rimMap z),congrArg Subtype.val (square_uv (rimMap z)).symm,?_⟩
  rcases boundary_square (rimMap z) (rim_norm z) with h|h|h|h
  · exact .inr (.inr (.inr h))
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
theorem rimSlide_mem (s r : I) (h : s = 0 ∨ s = 1 ∨ r = 1 ∨ r = 0) :
    (square s r).val ∈ sphere 0 1 := by
  apply pack_rim
  rcases h with h|h|h|h
  · exact ⟨0,Or.inl h⟩
  · exact ⟨0,Or.inr h⟩
  · exact ⟨1,Or.inr h⟩
  · exact ⟨1,Or.inl h⟩
variable {X : Type*} [TopologicalSpace X] (H : C(I × I,X)) (closed : ∀ t : I, H (t,1) = H (t,0))
def rimSlide : C(I × Period.S,X) where
  toFun p := if (Vt (rimMap p.2)).val ≤ (1 : ℝ) / 2 then H (p.1,U (rimMap p.2)) else H (p.1,0)
  continuous_toFun := by
    refine Continuous.if_le
      (H.continuous.comp (continuous_fst.prodMk (continuous_U.comp
        (rimMap.continuous.comp continuous_snd))))
      (H.continuous.comp (continuous_fst.prodMk continuous_const))
      (continuous_subtype_val.comp (continuous_Vt.comp (rimMap.continuous.comp continuous_snd)))
      continuous_const ?_
    rintro ⟨t,z⟩ he
    change (Vt (rimMap z)).val = (1 : ℝ) / 2 at he
    change H (t,U (rimMap z)) = H (t,0)
    rcases boundary_square (rimMap z) (rim_norm z) with h|h|h|h
    · norm_num [h] at he
    · rw [h]
    · rw [h,closed]
    · norm_num [h] at he
theorem rimSlide_eq (t s r : I) (z : Period.S) (eq : z.val = (square s r).val) :
    rimSlide H closed (t,z) = if r = 0 then H (t,s) else H (t,0) := by
  have he : rimMap z = square s r := Subtype.ext eq
  have hh := boundary_square (rimMap z) (rim_norm z)
  change (if (Vt (rimMap z)).val ≤ (1 : ℝ) / 2 then H (t,U (rimMap z)) else H (t,0)) = _
  rw [he,Pause.horizontal,Pause.vertical] at hh ⊢
  rcases hh with h|h|h|h
  · norm_num [h]
  · simp [h]
  · simp [h,closed]
  · norm_num [h]
section Family
variable {J : Type*} (H : J → C(I × I,X)) (closed : ∀ j t, H j (t,1) = H j (t,0))
def newRim (j : J) : C(Period.S,X) :=
  ⟨fun z => rimSlide (H j) (closed j) (1,z),
    (rimSlide (H j) (closed j)).continuous.comp (continuous_const.prodMk continuous_id)⟩
theorem newRim_bottom (j : J) (s : I) (z : Period.S) (eq : z.val = (square s 0).val) :
    newRim H closed j z = H j (1,s) := by
  exact (rimSlide_eq (H j) (closed j) 1 s 0 z eq).trans (if_pos rfl)
theorem newRim_sides (j : J) (s r : I) (z : Period.S) (eq : z.val = (square s r).val)
    (side : s = 0 ∨ s = 1 ∨ r = 1) : newRim H closed j z = H j (1,0) := by
  refine (rimSlide_eq (H j) (closed j) 1 s r z eq).trans ?_
  rcases side with h|h|h
  · simp [h]
  · simp [h,closed]
  · simp [h]
end Family
end WhiteheadDirect
namespace WhiteheadDirect.CellChart
open Set Metric Topology
open OAI.EilenbergGanea.CWCover (Disk diskCenter)
variable {X : Type*} [TopologicalSpace X] {n : ℕ}
theorem inverse [T2Space X] (p : PartialEquiv (Fin n → ℝ) X)
    (source : p.source = ball 0 1) (cont : ContinuousOn p (closedBall 0 1))
    (inj : ∀ {x y}, x ∈ ball 0 1 → y ∈ closedBall 0 1 → p x = p y → x = y) :
    ContinuousOn p.symm p.target := by
  have inside {x} (hx : x ∈ p.target) : p.symm x ∈ ball 0 1 := by
    rw [← source]
    exact p.map_target hx
  apply _root_.continuousOn_iff.mpr
  intro x hx t ht hxt
  let B : Set (Fin n → ℝ) := closedBall 0 1 \ t
  have hc : IsCompact B := (isCompact_closedBall _ _).diff ht
  have him := hc.image_of_continuousOn (cont.mono sdiff_subset)
  refine ⟨(p '' B)ᶜ,him.isClosed.isOpen_compl,?_,?_⟩
  · rintro ⟨z,hz,he⟩
    have eq := inj (inside hx) hz.1 ((p.right_inv hx).trans he.symm)
    exact hz.2 (eq ▸ hxt)
  · rintro y ⟨hy,hyt⟩
    by_contra hn
    exact hy ⟨p.symm y,⟨ball_subset_closedBall (inside hyt),hn⟩,p.right_inv hyt⟩
variable (f : C(Disk n,X))
open scoped Classical in
def total (z : Fin n → ℝ) : X :=
  if h : z ∈ closedBall 0 1 then f ⟨z,h⟩ else f (diskCenter n)
theorem total_apply (z : Fin n → ℝ) (hz : z ∈ closedBall 0 1) :
    total f z = f ⟨z,hz⟩ := by simp [total,hz]
theorem continuous : ContinuousOn (total f) (closedBall 0 1) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  have eq : (closedBall 0 1).domRestrict (total f) = (f : Disk n → X) :=
    funext fun z => total_apply f _ z.property
  rw [eq]
  exact f.continuous
variable (inj : ∀ z w : Disk n, ‖z.val‖ < 1 → f z = f w → z = w)
include inj in
theorem unique {x y : Fin n → ℝ} (hx : x ∈ ball 0 1) (hy : y ∈ closedBall 0 1)
    (eq : total f x = total f y) : x = y := by
  rw [total_apply f _ (ball_subset_closedBall hx),total_apply f _ hy] at eq
  have lt : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  exact congrArg Subtype.val (inj ⟨x,ball_subset_closedBall hx⟩ ⟨y,hy⟩ lt eq)
def ofDisk : PartialEquiv (Fin n → ℝ) X :=
  Set.InjOn.toPartialEquiv (total f) (ball 0 1)
    (fun _ hx _ hy he => unique f inj hx (ball_subset_closedBall hy) he)
theorem ofDisk_inverse [T2Space X] :
    ContinuousOn (ofDisk f inj).symm (ofDisk f inj).target :=
  inverse (ofDisk f inj) rfl (continuous f) (unique f inj)
end WhiteheadDirect.CellChart
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
structure GraphSpace (V E : Type) (v : E × Bool → V) where
  space : Type u
  [top : TopologicalSpace space]
  [hausdorff : T2Space space]
  [compact : CompactSpace space]
  point : V → space
  path : E → C(I,space)
  zero : ∀ e, path e 0 = point (v (e,true))
  one : ∀ e, path e 1 = point (v (e,false))
  pinj : Function.Injective point
  away : ∀ e t i, path e t = point i → t = 0 ∨ t = 1
  disj : ∀ e f s t, s ≠ 0 → s ≠ 1 → path e s = path f t → e = f ∧ s = t
  cover : ∀ x, (∃ i, point i = x) ∨ ∃ e t, path e t = x
instance GraphSpace.iT {V E : Type} {v : E × Bool → V} (A : GraphSpace V E v) : TopologicalSpace A.space := A.top
instance GraphSpace.iH {V E : Type} {v : E × Bool → V} (A : GraphSpace V E v) : T2Space A.space := A.hausdorff
instance GraphSpace.iC {V E : Type} {v : E × Bool → V} (A : GraphSpace V E v) : CompactSpace A.space := A.compact
theorem graphSpace {V E : Type} [Finite V] [Finite E] (v : E × Bool → V) :
    Nonempty (GraphSpace.{u} V E v) := by
  classical
  let X := (V → ℝ) × (E → ℝ × ℝ)
  let a (i : V) : V → ℝ := Pi.single i 1
  let p (i : V) : X := (a i,0)
  let u (t : I) := (t : ℝ) * (1 - (t : ℝ))
  let q (e : E) (t : I) : X :=
    ((1 - (t : ℝ)) • a (v (e,true)) + (t : ℝ) • a (v (e,false)),
      Pi.single e (u t,u t * (t : ℝ)))
  have axis (e : E) (t : I) : (q e t).2 e = (u t,u t * (t : ℝ)) :=
    by simp [q]
  have off {e f : E} (hne : e ≠ f) (t : I) : (q f t).2 e = 0 :=
    Pi.single_eq_of_ne hne _
  have cont (e : E) : Continuous (q e) := by
    refine Continuous.prodMk ?_ (continuous_pi fun f => ?_)
    · fun_prop
    · change Continuous (fun t => (q e t).2 f)
      by_cases hf : f = e
      · subst f
        simp only [axis]
        unfold u
        fun_prop
      · simp only [off hf]
        exact continuous_const
  have zero (e : E) : q e 0 = p (v (e,true)) := by
    simp [q,u,p,show ((0,0) : ℝ × ℝ) = 0 from rfl]
  have one (e : E) : q e 1 = p (v (e,false)) := by
    simp [q,u,p,show ((0,0) : ℝ × ℝ) = 0 from rfl]
  have ends (s : I) (hs : u s = 0) : s = 0 ∨ s = 1 := by
    rcases mul_eq_zero.mp hs with h|h
    · exact .inl (Subtype.ext h)
    · exact .inr (Subtype.ext (sub_eq_zero.mp h).symm)
  let S : Set X := range p ∪ ⋃ e, range (q e)
  have hc : IsCompact S := (finite_range p).isCompact.union
    (isCompact_iUnion fun e => isCompact_range (cont e))
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let h : S ≃ₜ ULift.{u} S := Homeomorph.ulift.symm
  let point (i : V) := h ⟨p i,.inl (mem_range_self i)⟩
  let path (e : E) : C(I,ULift.{u} S) :=
    ⟨fun t => h ⟨q e t,.inr (mem_iUnion.mpr ⟨e,mem_range_self t⟩)⟩,
      h.continuous.comp ((cont e).subtype_mk _)⟩
  refine ⟨{
    space := ULift.{u} S
    point := point
    path := path
    zero := fun e => congrArg h (Subtype.ext (zero e))
    one := fun e => congrArg h (Subtype.ext (one e))
    pinj := ?_
    away := ?_
    disj := ?_
    cover := ?_ }⟩
  · intro i j he
    have eq : a i i = a j i := congrArg (fun z : S => z.val.1 i) (h.injective he)
    by_contra hn
    simp [a,hn] at eq
  · intro e t i he
    have eq : (q e t).2 e = 0 := congrArg (fun z : S => z.val.2 e) (h.injective he)
    rw [axis] at eq
    exact ends t (congrArg Prod.fst eq)
  · intro e f s t hs0 hs1 he
    have eq : (q e s).2 e = (q f t).2 e := congrArg (fun z : S => z.val.2 e) (h.injective he)
    have nz : u s ≠ 0 := fun h => (ends s h).elim hs0 hs1
    rw [axis] at eq
    have ef : e = f := by
      by_contra hn
      rw [off hn] at eq
      exact nz (congrArg Prod.fst eq)
    subst f
    rw [axis] at eq
    obtain ⟨hu,ht⟩ := Prod.mk.inj eq
    rw [← hu] at ht
    exact ⟨rfl,Subtype.ext (mul_left_cancel₀ nz ht)⟩
  · intro x
    obtain ⟨⟨y,hy⟩,rfl⟩ := h.surjective x
    rcases hy with ⟨i,rfl⟩|hy
    · exact .inl ⟨i,rfl⟩
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp hy
      exact .inr ⟨e,t,rfl⟩
end WhiteheadDirect
section
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover (Disk diskCenter)
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
namespace WhiteheadDirect.Rose.Charts
def time : C(Disk 1,I) :=
  ⟨fun z => TwoSphere.unpack z 0, (continuous_apply _).comp TwoSphere.unpack.continuous⟩
theorem time_injective : Function.Injective time := by
  intro z w h
  have he : TwoSphere.unpack z = TwoSphere.unpack w := by
    funext i
    rw [Fin.eq_zero i]
    exact h
  exact (TwoSphere.pack_unpack z).symm.trans
    ((congrArg TwoSphere.pack he).trans (TwoSphere.pack_unpack w))
theorem time_onto (s : I) : ∃ z, time z = s := by
  refine ⟨TwoSphere.pack (fun _ : Fin 1 => s),?_⟩
  exact congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0
theorem time_boundary (z : Disk 1) (hz : z.val ∈ sphere 0 1) :
    time z = 0 ∨ time z = 1 := by
  obtain ⟨i,hi⟩ := TwoSphere.unpack_rim hz
  rw [Fin.eq_zero i] at hi
  exact hi
end WhiteheadDirect.Rose.Charts
namespace WhiteheadDirect.GraphSpace.Charts
open Rose.Charts (time time_onto time_boundary time_injective)
inductive Cell (V E J : Type) : ℕ → Type u where
  | point (i : V) : Cell V E J 0
  | edge (e : E) : Cell V E J 1
  | face (j : J) : Cell V E J 2
variable {V E J : Type} {v : E × Bool → V} {n : ℕ}
def vertices : V ≃ Cell.{u} V E J 0 :=
  Equiv.ofBijective Cell.point
    ⟨fun _ _ h => Cell.point.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩
def edges : E ≃ Cell.{u} V E J 1 :=
  Equiv.ofBijective Cell.edge
    ⟨fun _ _ h => Cell.edge.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩
def faces : J ≃ Cell.{u} V E J 2 :=
  Equiv.ofBijective Cell.face
    ⟨fun _ _ h => Cell.face.inj h,by intro i; cases i; exact ⟨_,rfl⟩⟩
theorem no_cells (n : ℕ) (hn : 2 < n) : IsEmpty (Cell.{u} V E J n) := by
  constructor
  intro i
  cases i <;> omega
theorem eventually_empty : ∀ᶠ n in Filter.atTop, IsEmpty (Cell.{u} V E J n) :=
  Filter.eventually_atTop.mpr ⟨3,fun n hn => no_cells n hn⟩
theorem finite_cells [Finite V] [Finite E] [Finite J] (n : ℕ) : Finite (Cell.{u} V E J n) := by
  match n with
  | 0 => exact Finite.of_surjective vertices vertices.surjective
  | 1 => exact Finite.of_surjective edges edges.surjective
  | 2 => exact Finite.of_surjective faces faces.surjective
  | k+3 =>
    let : IsEmpty (Cell.{u} V E J (k+3)) := no_cells _ (by omega)
    infer_instance
variable {X : Type u} [TopologicalSpace X]
structure Atlas (G : GraphSpace.{u} V E v) (a : Attachment X J 2) where
  base : G.space ≃ₜ a.lower
variable {G : GraphSpace.{u} V E v} {a : Attachment X J 2} (m : Atlas G a)
def diskMap : (n : ℕ) → Cell.{u} V E J n → C(Disk n,X)
  | _, .point i => ContinuousMap.const _ (m.base (G.point i)).val
  | _, .edge e => ⟨fun z => (m.base (G.path e (time z))).val,
      continuous_subtype_val.comp (m.base.continuous.comp
        ((G.path e).continuous.comp time.continuous))⟩
  | _, .face j => a.chart j
private theorem edge_away (z : Disk 1) (hz : ‖z.val‖ < 1) :
    ¬ (time z = 0 ∨ time z = 1) := by
  intro h
  have hh := TwoSphere.pack_rim (x := TwoSphere.unpack z) ⟨0,h⟩
  rw [TwoSphere.pack_unpack,mem_sphere,dist_zero_right] at hh
  exact hz.ne hh
theorem same (c d : Cell.{u} V E J n) (x y : Disk n) (hx : ‖x.val‖ < 1)
    (he : diskMap m n c x = diskMap m n d y) : c = d ∧ x = y := by
  cases c with
  | point i =>
    cases d with
    | point k =>
      have h : G.point i = G.point k := m.base.injective (Subtype.ext he)
      exact ⟨congrArg Cell.point (G.pinj h),Subsingleton.elim _ _⟩
  | edge e =>
    cases d with
    | edge f =>
      have h : G.path e (time x) = G.path f (time y) := m.base.injective (Subtype.ext he)
      have away := edge_away x hx
      obtain ⟨rfl,ht⟩ := G.disj e f _ _ (fun h => away (.inl h)) (fun h => away (.inr h)) h
      exact ⟨rfl,time_injective ht⟩
  | face j =>
    cases d with
    | face k =>
      change a.chart j x = a.chart k y at he
      have hy : ‖y.val‖ < 1 := by
        apply lt_of_le_of_ne (Attachment.disk_norm_le _)
        intro eq
        exact a.interior j x hx (he.symm ▸ a.boundary k y eq)
      obtain ⟨rfl,h⟩ := a.disjoint j k x y hx hy he
      exact ⟨rfl,h⟩
theorem higher {k : ℕ} (c : Cell.{u} V E J n) (d : Cell.{u} V E J k)
    (x : Disk n) (y : Disk k) (hx : ‖x.val‖ < 1) (h : k < n) :
    diskMap m n c x ≠ diskMap m k d y := by
  cases c <;> cases d <;> try omega
  · rename_i e i
    intro he
    exact edge_away x hx (G.away e (time x) i (m.base.injective (Subtype.ext he)))
  · rename_i j i
    intro he
    change a.chart j x = (m.base (G.point i)).val at he
    exact a.interior j x hx (he.symm ▸ Subtype.property _)
  · rename_i j e
    intro he
    change a.chart j x = (m.base (G.path e (time y))).val at he
    exact a.interior j x hx (he.symm ▸ Subtype.property _)
abbrev total (c : Cell.{u} V E J n) := CellChart.total (diskMap m n c)
theorem total_apply (c : Cell.{u} V E J n) (z : Fin n → ℝ) (hz : z ∈ closedBall 0 1) :
    total m c z = diskMap m n c ⟨z,hz⟩ :=
  CellChart.total_apply (diskMap m n c) z hz
theorem disk_unique (c : Cell.{u} V E J n) (x y : Disk n) (hx : ‖x.val‖ < 1)
    (he : diskMap m n c x = diskMap m n c y) : x = y :=
  (same m c c x y hx he).2
def chart (n : ℕ) (c : Cell.{u} V E J n) : PartialEquiv (Fin n → ℝ) X :=
  CellChart.ofDisk (diskMap m n c) (disk_unique m c)
theorem separate :
    (univ : Set (Σ n, Cell.{u} V E J n)).PairwiseDisjoint
      (fun z => chart m z.1 z.2 '' ball 0 1) := by
  rintro ⟨n,c⟩ _ ⟨k,d⟩ _ hn
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  change total m d y = total m c x at he
  let z : Disk n := ⟨x,ball_subset_closedBall hx⟩
  let w : Disk k := ⟨y,ball_subset_closedBall hy⟩
  rw [total_apply m d _ w.property,total_apply m c _ z.property] at he
  have hz : ‖z.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hx
  have hw : ‖w.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hy
  rcases lt_trichotomy n k with h|h|h
  · exact higher m d c w z hw h he
  · subst k
    have eq := (same m d c w z hw he).1
    subst d
    exact hn rfl
  · exact higher m c d z w hz h he.symm
theorem chart_disk (c : Cell.{u} V E J n) (z : Disk n) :
    diskMap m n c z ∈ chart m n c '' closedBall 0 1 :=
  ⟨z.val,z.property,total_apply m c z.val z.property⟩
theorem base_mem (i : V) :
    (m.base (G.point i)).val ∈ chart m 0 (Cell.point i) '' closedBall 0 1 :=
  chart_disk m (Cell.point i) (diskCenter 0)
theorem lower_mem (y : a.lower) :
    ∃ (n : ℕ) (_ : n < 2) (c : Cell.{u} V E J n), y.val ∈ chart m n c '' closedBall 0 1 := by
  obtain ⟨x,rfl⟩ := m.base.surjective y
  rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
  · exact ⟨0,by decide,Cell.point i,base_mem m i⟩
  · obtain ⟨z,rfl⟩ := time_onto t
    exact ⟨1,by decide,Cell.edge e,chart_disk m (.edge e) z⟩
theorem frontier (n : ℕ) (c : Cell.{u} V E J n) :
    MapsTo (chart m n c) (sphere 0 1)
      (⋃ k, ⋃ (_ : k < n), ⋃ d, chart m k d '' closedBall 0 1) := by
  intro x hx
  let z : Disk n := ⟨x,sphere_subset_closedBall hx⟩
  change total m c x ∈ _
  rw [total_apply m c _ z.property]
  cases c with
  | point i =>
    rw [Subsingleton.elim x 0,mem_sphere,dist_self] at hx
    exact (zero_ne_one hx).elim
  | edge e =>
    refine mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ?_⟩⟩
    change ∃ i, (m.base (G.path e (time z))).val ∈ chart m 0 i '' closedBall 0 1
    rcases time_boundary z hx with h|h
    · rw [h,G.zero]
      exact ⟨_,base_mem m _⟩
    · rw [h,G.one]
      exact ⟨_,base_mem m _⟩
  | face j =>
    have hz : ‖z.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hx
    obtain ⟨k,hk,d,hd⟩ := lower_mem m ⟨a.chart j z,a.boundary j z hz⟩
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨hk,mem_iUnion.mpr ⟨d,hd⟩⟩⟩
theorem cover : (⋃ n, ⋃ c, chart m n c '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨p,rfl⟩ := a.quotient.surjective x
  rcases p with y|⟨j,z⟩
  · obtain ⟨k,_,d,hd⟩ := lower_mem m y
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨d,hd⟩⟩
  · exact mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨Cell.face j,chart_disk m (.face j) z⟩⟩
variable [Finite J] [Finite E] [Finite V] [T2Space X]
abbrev cw : CWComplex (univ : Set X) :=
  CWComplex.mkFinite _ (Cell.{u} V E J) (chart m) eventually_empty finite_cells
    (fun _ _ => rfl) (fun n c => CellChart.continuous (diskMap m n c))
    (fun n c => CellChart.ofDisk_inverse (diskMap m n c) (disk_unique m c))
    (separate m) (frontier m) (cover m)
def stage : Stage.{u} where
  ambient := X
  carrier := univ
  cw := cw m
  dim := no_cells (V := V) (E := E) (J := J)
theorem finiteStage : CWComplex.Finite (stage m).carrier :=
  { eventually_isEmpty_cell := eventually_empty (V := V) (E := E) (J := J)
    finite_cell := finite_cells (V := V) (E := E) (J := J) }
def homeo : X ≃ₜ (stage m).carrier := (Homeomorph.Set.univ X).symm
end WhiteheadDirect.GraphSpace.Charts
end
namespace WhiteheadDirect.EdgeMap
open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage
open OAI.EilenbergGanea.CWCollar WhiteheadDirect.Rose
open scoped unitInterval
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
abbrev vertex (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  RelCWComplex.cell (univ : Set X) 0
abbrev edge (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  RelCWComplex.cell (univ : Set X) 1
abbrev graph (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :=
  Skel (univ : Set X) 2
def point (v : vertex X) : graph X :=
  skelIncl 1 (charSkel 0 v (OAI.EilenbergGanea.CWCover.diskCenter 0))
def path (e : edge X) : C(I,graph X) :=
  (charSkel 1 e).comp ⟨fun t => TwoSphere.pack (fun _ : Fin 1 => t),
    TwoSphere.pack.continuous.comp (continuous_pi fun _ => continuous_id)⟩
theorem vertex_of_skeleton (x : Skel (univ : Set X) 1) :
    ∃ v : vertex X, skelIncl 1 x = point v := by
  obtain ⟨p,hp⟩ := stageQuot_surjective (C := (univ : Set X)) 0 x
  rcases p with y|⟨v,z⟩
  · have hy : y.val ∈ (CWComplex.skeletonLT (univ : Set X) 0 : Set X) := y.property
    rw [CWComplex.skeletonLT_zero_eq_empty] at hy
    exact hy.elim
  · change charSkel 0 v z = x at hp
    rw [← hp,Subsingleton.elim z (OAI.EilenbergGanea.CWCover.diskCenter 0)]
    exact ⟨v,rfl⟩
theorem endpoint (e : edge X) (t : I) (h : t = 0 ∨ t = 1) :
    ∃ v : vertex X, path e t = point v := by
  let z := TwoSphere.pack (fun _ : Fin 1 => t)
  have hz : z.val ∈ sphere 0 1 := TwoSphere.pack_rim ⟨0,h⟩
  obtain ⟨v,hv⟩ := vertex_of_skeleton (boundarySkel 1 e ⟨z.val,hz⟩)
  exact ⟨v,hv⟩
def left (e : edge X) : vertex X := (endpoint e 0 (.inl rfl)).choose
def right (e : edge X) : vertex X := (endpoint e 1 (.inr rfl)).choose
theorem path_zero (e : edge X) : path e 0 = point (left e) :=
  (endpoint e 0 (.inl rfl)).choose_spec
theorem path_one (e : edge X) : path e 1 = point (right e) :=
  (endpoint e 1 (.inr rfl)).choose_spec
theorem cover (x : graph X) : (∃ v : vertex X, x = point v) ∨
    ∃ (e : edge X) (t : I), x = path e t := by
  obtain ⟨p,hp⟩ := stageQuot_surjective (C := (univ : Set X)) 1 x
  rcases p with y|⟨e,z⟩
  · rw [← hp]
    exact .inl (vertex_of_skeleton y)
  · refine .inr ⟨e,Charts.time z,?_⟩
    have hz : TwoSphere.pack (fun _ : Fin 1 => Charts.time z) = z := by
      apply Charts.time_injective
      exact congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => Charts.time z)) 0
    change charSkel 1 e z = x at hp
    exact hp.symm.trans (congrArg (charSkel 1 e) hz.symm)
end WhiteheadDirect.EdgeMap
namespace WhiteheadDirect
open Topology CyclicTowers.Topology
open scoped unitInterval
section Continuous
variable {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
theorem essential_of_factor {f : C(X,Y)} {g : C(X',Y')}
    (p : C(X,X')) (r : C(Y',Y)) (comm : f.Homotopic (r.comp (g.comp p)))
    (essential : ¬ f.Nullhomotopic) : ¬ g.Nullhomotopic := by
  intro trivial
  obtain ⟨y,h⟩ := (trivial.comp_left p).comp_right r
  exact essential ⟨y,comm.trans h⟩
end Continuous
end WhiteheadDirect
namespace WhiteheadDirect
open Finset
variable {D A V E J P : Type*}
def reverseEnd (e : E × Bool) : E × Bool := (e.1,!e.2)
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology CyclicTowers.Topology
open scoped unitInterval
namespace QuotientMoves
structure Projection (X : Type u) [TopologicalSpace X] (R : X → X → Prop) where
  space : Type u
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [hausdorff : T2Space space]
  proj : C(X,space)
  quotient : IsQuotientMap proj
  fibers : ∀ x y, proj x = proj y ↔ R x y
instance Projection.iT {X : Type u} [TopologicalSpace X] {R : X → X → Prop} (A : Projection X R) : TopologicalSpace A.space := A.top
instance Projection.iC {X : Type u} [TopologicalSpace X] {R : X → X → Prop} (A : Projection X R) : CompactSpace A.space := A.compact
instance Projection.iH {X : Type u} [TopologicalSpace X] {R : X → X → Prop} (A : Projection X R) : T2Space A.space := A.hausdorff
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
theorem quotient_t2 [CompactSpace X] [T2Space X] {q : C(X,Y)}
    (hq : IsQuotientMap q) (rel : IsClosed {z : X × X | q z.1 = q z.2}) :
    T2Space Y := by
  have closed : IsClosedMap q := by
    intro S hS
    apply ((isQuotientMap_iff_isClosed.mp hq).2 _).mpr
    have eq : q ⁻¹' (q '' S) = Prod.snd '' ({z : X × X | q z.1 = q z.2} ∩ Prod.fst ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨x,hx,he⟩
        exact ⟨(x,y),⟨he,hx⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨he,hx⟩,rfl⟩
        exact ⟨x,hx,he⟩
    rw [eq]
    exact ((rel.inter (hS.preimage continuous_fst)).isCompact.image continuous_snd).isClosed
  have fibers (y : Y) : IsClosed {x | q x = y} := by
    obtain ⟨x,rfl⟩ := hq.surjective y
    exact rel.preimage (continuous_id.prodMk (continuous_const (y := x)))
  apply (t2Space_iff Y).mpr
  intro y z ne
  have dis : Disjoint {x | q x = y} {x | q x = z} :=
    Set.disjoint_left.mpr fun _ hy hz => ne (Eq.trans (Eq.symm hy) hz)
  obtain ⟨U,V,hu,hv,sy,sz,d⟩ := normal_separation (fibers y) (fibers z) dis
  refine ⟨(q '' Uᶜ)ᶜ,(q '' Vᶜ)ᶜ,(closed _ hu.isClosed_compl).isOpen_compl,
    (closed _ hv.isClosed_compl).isOpen_compl,?_,?_,Set.disjoint_left.mpr ?_⟩
  · rintro ⟨x,hx,he⟩
    exact hx (sy he)
  · rintro ⟨x,hx,he⟩
    exact hx (sz he)
  · intro w hw hw'
    obtain ⟨x,rfl⟩ := hq.surjective w
    exact Set.disjoint_left.mp d
      (show x ∈ U from Classical.byContradiction fun hn => hw ⟨x,hn,rfl⟩)
      (show x ∈ V from Classical.byContradiction fun hn => hw' ⟨x,hn,rfl⟩)
def projectionOfClosed [CompactSpace X] [T2Space X] (R : X → X → Prop)
    (equiv : Equivalence R) (closed : IsClosed {z : X × X | R z.1 z.2}) :
    Projection X R := by
  let s : Setoid X := ⟨R,equiv⟩
  let q : C(X,Quotient s) := ⟨Quotient.mk s,continuous_quotient_mk'⟩
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have eq (x y : X) : q x = q y ↔ R x y := Quotient.eq
  letI : CompactSpace (Quotient s) := hq.surjective.compactSpace q.continuous
  letI : T2Space (Quotient s) := quotient_t2 hq (by simpa only [eq] using closed)
  exact { space := Quotient s, proj := q, quotient := hq, fibers := eq }
end QuotientMoves
end WhiteheadDirect
namespace WhiteheadDirect.EdgeMap
open Set Metric Topology CyclicTowers.Topology CyclicTowers.CWStage
open scoped unitInterval
open RelCWComplex Rose
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
variable (hd : DimLETwo (univ : Set X)) (e : edge X) (h : ∀ j : cell (univ : Set X) 2, Disjoint (cellFrontier 2 j) (openCell 1 e))
private def param (t : I) : Disk 1 := TwoSphere.pack (fun _ : Fin 1 => t)
private theorem time_param (t : I) : Charts.time (param t) = t :=
  congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0
private theorem param_interior {t : I} (ht : ¬ (t = 0 ∨ t = 1)) :
    (param t).val ∈ ball 0 1 := by
  rw [mem_ball]
  apply lt_of_le_of_ne (mem_closedBall.mp (param t).property)
  intro eq
  have he := Charts.time_boundary (param t) eq
  rw [time_param] at he
  exact ht he
theorem path_notMem_openCell_iff (t : I) :
    (path e t).val ∉ openCell 1 e ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro hn
    by_contra ht
    exact hn ⟨(param t).val,param_interior ht,rfl⟩
  · intro ht
    have hb : (param t).val ∈ sphere 0 1 := TwoSphere.pack_rim ⟨0,ht⟩
    exact (disjoint_skeletonLT_openCell (j := e) le_rfl).notMem_of_mem_left
      (cellFrontier_subset_skeletonLT 1 e ⟨(param t).val,hb,rfl⟩)
theorem path_range : Set.range ((incl (graph X)).comp (path e)) = closedCell 1 e := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨(param t).val,(param t).property,rfl⟩
  · rintro _ ⟨v,hv,rfl⟩
    let z : Disk 1 := ⟨v,hv⟩
    refine ⟨Charts.time z,?_⟩
    have he : param (Charts.time z) = z := Charts.time_injective (time_param _)
    exact congrArg (fun u : Disk 1 => RelCWComplex.map 1 e u.val) he
theorem path_injective_or_endpoints (s t : I) (he : (path e s).val = (path e t).val) :
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  by_cases hs : s = 0 ∨ s = 1
  · refine .inr ⟨hs,(path_notMem_openCell_iff e t).mp ?_⟩
    rw [← he]
    exact (path_notMem_openCell_iff e s).mpr hs
  have ht : ¬ (t = 0 ∨ t = 1) := by
    rw [← path_notMem_openCell_iff e t,← he,path_notMem_openCell_iff e s]
    exact hs
  have eq : param s = param t := by
    refine Subtype.ext ((RelCWComplex.map 1 e).injOn ?_ ?_ he)
    · rw [source_eq]
      exact param_interior hs
    · rw [source_eq]
      exact param_interior ht
  exact .inl ((time_param s).symm.trans ((congrArg Charts.time eq).trans (time_param t)))
end WhiteheadDirect.EdgeMap
namespace WhiteheadDirect
structure WordCycle {J R : Type*} (w : J → List R) (owner : R → J) where
  next : R → R
  mem : ∀ j p, p ∈ w j ↔ owner p = j
  nonempty : ∀ j, ∃ p, owner p = j
  same : ∀ p, owner (next p) = owner p
  cyclic : ∀ p q, owner p = owner q → ∃ n : ℕ, next^[n] p = q
  order : ∀ j p (u v : List R), w j = u ++ p :: v → next p = (v ++ u).getLast?.getD p
namespace WordCycle
variable {J R : Type*} {w : J → List R} {owner : R → J} (C : WordCycle w owner)
theorem adjacent_of_order {p q : R} {u v : List R}
    (h : q = (v ++ u).getLast?.getD p) :
    (∃ x, u = x ++ [q]) ∨ (u = [] ∧ ∃ x, p :: v = x ++ [q]) := by
  by_cases hu : u = []
  · subst u
    refine .inr ⟨rfl,?_⟩
    by_cases hv : v = []
    · subst v
      exact ⟨[],congrArg (fun t => [t]) h.symm⟩
    obtain ⟨x,a,rfl⟩ := (show ∃ x a, v = x ++ [a] from
      ⟨_,_,(List.dropLast_append_getLast hv).symm⟩)
    rw [List.append_nil,List.getLast?_concat] at h
    exact ⟨p :: x,by rw [h]; rfl⟩
  · obtain ⟨x,a,rfl⟩ := (show ∃ x a, u = x ++ [a] from
      ⟨_,_,(List.dropLast_append_getLast hu).symm⟩)
    rw [← List.append_assoc,List.getLast?_concat] at h
    exact .inl ⟨x,by rw [h]; rfl⟩
theorem adjacent (j : J) (p : R) (u v : List R) (word : w j = u ++ p :: v) :
    (∃ x, u = x ++ [C.next p]) ∨ (u = [] ∧ ∃ x, p :: v = x ++ [C.next p]) :=
  adjacent_of_order (C.order j p u v word)
theorem unique_split (p : R) (u v x y : List R) (hd : (u ++ p :: v).Nodup)
    (he : u ++ p :: v = x ++ p :: y) : u = x ∧ v = y := by
  classical
  have pos (s t : List R) (h : (s ++ p :: t).Nodup) :
      (s ++ p :: t).idxOf p = s.length := by
    have absent : p ∉ s := fun hp =>
      (List.nodup_append.mp h).2.2 p hp p List.mem_cons_self rfl
    simp [List.idxOf_append_of_notMem absent]
  have len := pos u v hd
  rw [he,pos x y (he ▸ hd)] at len
  obtain ⟨eq,h⟩ := List.append_inj he len.symm
  exact ⟨eq,(List.cons.inj h).2⟩
private theorem chain (l : List R) (f : R → R)
    (order : ∀ p u v, l = u ++ p :: v → f p = (v ++ u).getLast?.getD p)
    (p q : R) (u b v : List R) (word : l = u ++ p :: b ++ q :: v) :
    f^[b.length+1] q = p := by
  have pair (x y : R) (s t : List R) (h : l = s ++ x :: y :: t) : f y = x := by
    have he := order y (s ++ [x]) t (by rw [List.append_assoc]; exact h)
    rwa [← List.append_assoc,List.getLast?_concat] at he
  induction b generalizing p u with
  | nil => exact pair p q u v (by simpa using word)
  | cons a b ih =>
    have sub : l = (u ++ [p]) ++ a :: b ++ q :: v := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using word
    rw [List.length_cons,Function.iterate_succ_apply',ih a (u ++ [p]) sub]
    exact pair p a u (b ++ q :: v) (by simpa only [List.append_assoc,List.cons_append] using word)
theorem orbit (l : List R) (f : R → R)
    (order : ∀ p u v, l = u ++ p :: v → f p = (v ++ u).getLast?.getD p)
    (p q : R) (hp : p ∈ l) (hq : q ∈ l) : ∃ n : ℕ, f^[n] p = q := by
  cases l with
  | nil => simp at hp
  | cons a l =>
    obtain ⟨i,hi⟩ : ∃ i : ℕ, f^[i] p = a := by
      rcases List.mem_cons.mp hp with he|ht
      · exact ⟨0,he⟩
      obtain ⟨u,v,hu⟩ := List.append_of_mem ht
      exact ⟨_,chain _ f order a p [] u v (by rw [hu]; rfl)⟩
    obtain ⟨x,hx⟩ : ∃ x, a :: l = x ++ [f a] := by
      rcases adjacent_of_order (order a [] l rfl) with ⟨x,h⟩|⟨_,x,h⟩
      · simp at h
      · exact ⟨x,h⟩
    obtain ⟨k,hk⟩ : ∃ k : ℕ, f^[k] (f a) = q := by
      rw [hx] at hq
      rcases List.mem_append.mp hq with hq|he
      · obtain ⟨u,v,hu⟩ := List.append_of_mem hq
        exact ⟨_,chain _ f order q (f a) u v [] (by rw [hx,hu])⟩
      · exact ⟨0,(List.mem_singleton.mp he).symm⟩
    exact ⟨k + (i+1),by rw [Function.iterate_add_apply,Function.iterate_succ_apply',hi,hk]⟩
noncomputable def build (w : J → List R) (owner : R → J)
    (hw : ∀ j p, p ∈ w j ↔ owner p = j) (hn : ∀ j, (w j).Nodup)
    (hne : ∀ j, w j ≠ []) : WordCycle w owner := by
  have split (p : R) : ∃ t : List R × List R, w (owner p) = t.1 ++ p :: t.2 := by
    obtain ⟨u,v,h⟩ := List.append_of_mem ((hw (owner p) p).mpr rfl)
    exact ⟨(u,v),h⟩
  let cut (p : R) := Classical.choose (split p)
  have hc (p : R) : w (owner p) = (cut p).1 ++ p :: (cut p).2 :=
    Classical.choose_spec (split p)
  let f (p : R) := ((cut p).2 ++ (cut p).1).getLast?.getD p
  have order (j : J) (p : R) (u v : List R) (h : w j = u ++ p :: v) :
      f p = (v ++ u).getLast?.getD p := by
    have ho := (hw j p).mp (by simp [h])
    subst j
    obtain ⟨e₁,e₂⟩ := unique_split p _ _ u v ((hc p) ▸ hn (owner p)) ((hc p).symm.trans h)
    unfold f
    rw [e₁,e₂]
  refine ⟨f,hw,?_,?_,?_,order⟩
  · intro j
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ (hne j)
    exact ⟨p,(hw j p).mp hp⟩
  · intro p
    apply (hw (owner p) (f p)).mp
    obtain ⟨u,v,h⟩ := List.append_of_mem ((hw (owner p) p).mpr rfl)
    rcases adjacent_of_order (order _ p u v h) with ⟨x,hx⟩|⟨rfl,x,hx⟩
    · rw [h,hx]
      exact List.mem_append.mpr (.inl (by simp))
    · rw [h,List.nil_append,hx]
      simp
  · intro p q eq
    exact orbit _ f (order (owner p)) p q ((hw _ _).mpr rfl) ((hw _ _).mpr eq.symm)
end WordCycle
end WhiteheadDirect
namespace WhiteheadDirect.Model
open Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
namespace Polygon
open CyclicTowers.Topology.Stage.SI
theorem divide {α : Type*} (l : List α) (hl : l ≠ []) (x : ℝ) (hx : 0 ≤ x)
    (upper : x ≤ l.length) :
    ∃ (p : α) (u v : List α) (t : I), l = u ++ p :: v ∧ x = (v.length : ℝ) + t := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons p v ih =>
    by_cases h : (v.length : ℝ) ≤ x
    · have h' : x ≤ (v.length : ℝ) + 1 := by
        simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using upper
      refine ⟨p,[],v,⟨x - v.length,sub_nonneg.mpr h,?_⟩,rfl,?_⟩
      · exact sub_le_iff_le_add'.mpr h'
      · exact (add_sub_cancel _ _).symm
    · have hv : v ≠ [] := by
        rintro rfl
        exact h (by simpa using hx)
      obtain ⟨q,u,w,t,he,ht⟩ := ih hv (le_of_not_ge h)
      exact ⟨q,p :: u,w,t,congrArg (List.cons p) he,ht⟩
end Polygon
end WhiteheadDirect.Model
namespace WhiteheadDirect.RetainedCW
open Set Metric Topology CyclicTowers.Topology
open scoped unitInterval
variable {X Y : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)] [TopologicalSpace Y] [T2Space Y] {q : C(X,Y)} {K : ℕ → Type u}
theorem internal_value (A : Stage.{u}) (n : ℕ) (i : RelCWComplex.cell A.carrier n)
    (z : Fin n → ℝ) (hz : RelCWComplex.map n i z ∈ A.carrier) :
    letI := A.internal
    (RelCWComplex.map (C := (univ : Set A.carrier)) n i z).val = RelCWComplex.map n i z := by
  classical
  let := A.internal
  change (if hv : RelCWComplex.map n i z ∈ A.carrier then
      (⟨RelCWComplex.map n i z,hv⟩ : A.carrier)
    else ⟨_,RelCWComplex.openCell_subset_complex n i (RelCWComplex.map_zero_mem_openCell n i)⟩).val
      = RelCWComplex.map n i z
  rw [dif_pos hz]
end WhiteheadDirect.RetainedCW
namespace WhiteheadDirect.Model.Polygon
open Set Metric Topology CyclicTowers.Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
def chart (A : Stage.{u}) (j : RelCWComplex.cell A.carrier 2) (z : Disk 2) : A.carrier :=
  letI := A.internal
  RelCWComplex.map (C := (univ : Set A.carrier)) 2 j z.val
end WhiteheadDirect.Model.Polygon
section
open CyclicTowers.Presentation
namespace WhiteheadDirect.Ambient
theorem renumber {J A J' A' : Type} {r : J → FreeGroup A} {s : J' → FreeGroup A'}
    (h : Ambient.{u} r) (e : J' ≃ J) (a : A' ≃ A)
    (compat : ∀ i, FreeGroup.map a (s i) = r (e i)) : Ambient.{u} s := by
  have he : Ambient.{u} (r ∘ e) := by
    obtain ⟨I,U,w,hi,hg⟩ := h
    let E := Equiv.sumCongr e (Equiv.refl I)
    have re : combined (r ∘ e) w = combined r w ∘ E := by
      funext i
      cases i <;> rfl
    refine ⟨I,U,w,?_,?_⟩
    · rw [re]
      change LinearIndependent ℤ (fun i => (chain ℤ (combined r w i)).toAdd) at hi
      exact hi.comp E E.injective
    · unfold Old
      rw [re,E.surjective.range_comp]
      exact hg
  let g : FreeGroup A' ≃* FreeGroup A :=
    MonoidHom.toMulEquiv (FreeGroup.map a) (FreeGroup.map a.symm)
      (by ext x; simp) (by ext x; simp)
  apply he.change_basis_conj g.symm
  intro i
  have eq : g.symm ((r ∘ e) i) = s i := g.symm_apply_eq.mpr (compat i).symm
  rw [eq]
end WhiteheadDirect.Ambient
namespace WhiteheadDirect
theorem Ambient.on_indices {J A J' A' : Type} {r : J → FreeGroup A} {s : J' → FreeGroup A'}
    (h : Ambient.{u} r) (F : Finset J) (L : Finset A) (face : J' ≃ ↥F) (letter : A' ≃ ↥L)
    (compat : ∀ j, FreeGroup.map (fun a => (letter a).val) (s j) = r (face j).val) :
    Ambient.{u} s := by
  let t (j : F) := FreeGroup.map letter (s (face.symm j))
  have hr (j : J') : FreeGroup.map letter (s j) = t (face j) := by
    simp only [t,Equiv.symm_apply_apply]
  have hm : (FreeGroup.map (Subtype.val : L → A)).comp (FreeGroup.map letter) =
      FreeGroup.map (fun a => (letter a).val) := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    rw [MonoidHom.comp_apply,FreeGroup.map.of,FreeGroup.map.of,FreeGroup.map.of]
  have hs : ∀ j : F, FreeGroup.map (Subtype.val : L → A) (t j) = r j.val := by
    intro j
    obtain ⟨i,rfl⟩ := face.surjective j
    rw [← hr,← MonoidHom.comp_apply,hm]
    exact compat i
  exact (h.restrict F L t hs).renumber face letter hr
end WhiteheadDirect
end
namespace WhiteheadDirect
open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
namespace GraphSpace
open CyclicTowers.Topology.Stage.SI
variable {V E : Type} {v : E × Bool → V}
structure Attached (G : GraphSpace.{u} V E v) {J : Type} (r : J → C(Period.S,G.space)) where
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  disks : Attachment stage.carrier J 2
  base : G.space ≃ₜ disks.lower
  vertices : V ≃ RelCWComplex.cell stage.carrier 0
  edges : E ≃ RelCWComplex.cell stage.carrier 1
  faces : J ≃ RelCWComplex.cell stage.carrier 2
  attach : ∀ j z, Cells.attach disks j z = base (r j z)
  point : ∀ i, (EdgeMap.point (vertices i)).val = (base (G.point i)).val
  path : ∀ e t, (EdgeMap.path (edges e) t).val = (base (G.path e t)).val
  chart : ∀ j z, Model.Polygon.chart stage (faces j) z = disks.chart j z
end GraphSpace
end WhiteheadDirect
namespace WhiteheadDirect.GraphSpace
open Set Topology
open scoped unitInterval
variable {V E : Type} {v : E × Bool → V} (G : GraphSpace.{u} V E v) [Finite V] [Finite E] {Y : Type*} [TopologicalSpace Y]
theorem glue (p : V → Y) (q : E → C(I,Y))
    (zero : ∀ e, q e 0 = p (v (e,true))) (one : ∀ e, q e 1 = p (v (e,false))) :
    ∃ f : C(G.space,Y), (∀ i, f (G.point i) = p i) ∧ ∀ e t, f (G.path e t) = q e t := by
  let : TopologicalSpace V := ⊥
  let : DiscreteTopology V := ⟨rfl⟩
  let d : C(V ⊕ (Σ _ : E, I),G.space) :=
    ⟨Sum.elim G.point (fun z => G.path z.1 z.2),
      continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
        continuous_sigma fun e => (G.path e).continuous⟩⟩
  let u : C(V ⊕ (Σ _ : E, I),Y) :=
    ⟨Sum.elim p (fun z => q z.1 z.2),
      continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,
        continuous_sigma fun e => (q e).continuous⟩⟩
  have hd : IsQuotientMap d := by
    refine IsQuotientMap.of_surjective_continuous ?_ d.continuous
    intro x
    rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨e,t⟩,rfl⟩
  have base (z i) (hz : d z = G.point i) : u z = p i := by
    rcases z with j|⟨e,t⟩
    · exact congrArg p (G.pinj hz)
    rcases G.away e t i hz with rfl|rfl
    · exact (zero e).trans (congrArg p (G.pinj ((G.zero e).symm.trans hz)))
    · exact (one e).trans (congrArg p (G.pinj ((G.one e).symm.trans hz)))
  have factor : Function.FactorsThrough u d := by
    intro z w he
    by_cases h : ∃ i, d z = G.point i
    · obtain ⟨i,hi⟩ := h
      exact (base z i hi).trans (base w i (he.symm.trans hi)).symm
    rcases z with i|⟨e,s⟩
    · exact (h ⟨i,rfl⟩).elim
    rcases w with j|⟨f,t⟩
    · exact (h ⟨j,he⟩).elim
    have hs0 : s ≠ 0 := by rintro rfl; exact h ⟨_,G.zero e⟩
    have hs1 : s ≠ 1 := by rintro rfl; exact h ⟨_,G.one e⟩
    obtain ⟨rfl,rfl⟩ := G.disj e f s t hs0 hs1 he
    rfl
  exact ⟨hd.lift u factor,fun i => DFunLike.congr_fun (hd.lift_comp u factor) (.inl i),
    fun e t => DFunLike.congr_fun (hd.lift_comp u factor) (.inr ⟨e,t⟩)⟩
end WhiteheadDirect.GraphSpace
namespace WhiteheadDirect
open Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
def Plan.letter {L : Type} (a : L × Bool) : FreeGroup L :=
  if a.2 then FreeGroup.of a.1 else (FreeGroup.of a.1)⁻¹
structure WordRose (J L : Type) (w : J → List (L × Bool)) where
  stage : Stage.{u}
  finite : CWComplex.Finite stage.carrier
  disks : Attachment stage.carrier J 2
  pt : disks.lower
  b : Rose.Bouquet L pt
  loop : J → Path pt pt
  bottom : ∀ j s, disks.chart j (Rose.square s 0) = (loop j s).val
  sides : ∀ j s r, s = 0 ∨ s = 1 ∨ r = 1 → disks.chart j (Rose.square s r) = pt.val
  interval : ∀ j a u v, w j = u ++ a :: v → ∀ t s : I,
    (s : ℝ) * ((w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    loop j s = b.edge a.1 (if a.2 then t else unitInterval.symm t)
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
open CyclicTowers.Topology.Stage.SI
variable {V E L J R K : Type}
structure Plan (V E L J R K : Type) where
  vertex : E × Bool → V
  label : E × Bool → L × Bool
  start : R → L × Bool
  ends : R → ℕ → E × Bool
  owner : R → J
  k : J → ℕ
  face : (Σ j, Fin (k j)) ≃ K
  w : J → List R
  cycle : WordCycle w owner
  nodup : ∀ j, (w j).Nodup
  pos : ∀ j, 0 < k j
  consistent : ∀ e b, label (e,!b) = ((label (e,b)).1,!(label (e,b)).2)
  reads : ∀ p t, t < k (owner p) → label (ends p t) = start p
  joins : ∀ p t, t < k (owner p) →
    vertex (reverseEnd (ends p t)) = vertex (ends (cycle.next p) t)
  onto : Function.Surjective (fun e => (label (e,true)).1)
namespace Plan
variable (W : Plan V E L J R K)
def word (j : J) := (W.w j).map W.start
def walk (G : GraphSpace.{u} V E W.vertex) (a : E × Bool) (t : I) :=
  G.path a.1 (if a.2 then t else unitInterval.symm t)
structure Space where
  G : GraphSpace.{u} V E W.vertex
  r : K → C(Period.S,G.space)
  A : G.Attached r
  B : WordRose.{u} J L W.word
  f : C(A.stage.carrier,B.stage.carrier)
  onto : Function.Surjective f
  edge : ∀ a t, f (A.base (W.walk G a t)).val =
    (B.b.edge (W.label a).1 (if (W.label a).2 then t else unitInterval.symm t)).val
  disk : ∀ j z, f (A.disks.chart (W.face j) z) = B.disks.chart j.1 z
  bottom : ∀ j (k : Fin (W.k j)) p u v, W.w j = u ++ p :: v → ∀ t s : I,
    (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    A.disks.chart (W.face ⟨j,k⟩) (Rose.square s 0) = (A.base (W.walk G (W.ends p k.val) t)).val
  sides : ∀ i s t, s = 0 ∨ s = 1 ∨ t = 1 →
    A.disks.chart i (Rose.square s t) = A.disks.chart i (Rose.square 0 0)
end Plan
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
variable {α X : Type*} [TopologicalSpace X]
private def stripZ (n : ℕ) (f : C(I × I,X)) : C(I × ℝ,X) :=
  f.comp ⟨fun z => (z.1,projIcc 0 1 zero_le_one (z.2 - n)),
    continuous_fst.prodMk (continuous_projIcc.comp (continuous_snd.sub continuous_const))⟩
private theorem strip_apply (n : ℕ) (f : C(I × I,X)) (t r : I) :
    stripZ n f (t,(n : ℝ) + (r : ℝ)) = f (t,r) := by
  change f (t,projIcc 0 1 zero_le_one ((n : ℝ) + (r : ℝ) - n)) = _
  rw [add_sub_cancel_left,projIcc_of_mem _ r.property]
private theorem glueStrips (l : List α) (ne : l ≠ []) (f : α → C(I × I,X))
    (join : ∀ (u : List α) (p q : α) (v : List α), l = u ++ q :: p :: v →
      ∀ t : I, f p (t,1) = f q (t,0)) :
    ∃ h : C(I × ℝ,X), ∀ (u : List α) (p : α) (v : List α), l = u ++ p :: v →
      ∀ t r : I, h (t,(v.length : ℝ) + (r : ℝ)) = f p (t,r) := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons a l ih =>
    cases l with
    | nil =>
      refine ⟨stripZ 0 (f a),?_⟩
      intro u p v word t r
      cases u with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj word
        exact strip_apply _ _ _ _
      | cons x u => simp at word
    | cons b l =>
      obtain ⟨h,hh⟩ := ih (by simp) (fun u p q v word =>
        join (a :: u) p q v (congrArg (List.cons a) word))
      let n := (b :: l).length
      let g := stripZ n (f a)
      have seam (z : I × ℝ) (hz : z.2 = n) : h z = g z := by
        rcases z with ⟨t,s⟩
        change s = n at hz
        subst s
        have left : h (t,(n : ℝ)) = f b (t,1) := by
          simpa only [n,List.length_cons,Nat.cast_succ,Set.Icc.coe_one] using
            hh [] b l rfl t 1
        have right : g (t,(n : ℝ)) = f a (t,0) := by
          simpa only [Set.Icc.coe_zero,add_zero] using strip_apply n (f a) t 0
        exact left.trans ((join [] b a l rfl t).trans right.symm)
      let k : C(I × ℝ,X) := ⟨fun z => if z.2 ≤ (n : ℝ) then h z else g z,
        h.continuous.if_le g.continuous continuous_snd continuous_const seam⟩
      refine ⟨k,?_⟩
      intro u p v word t r
      cases u with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj word
        let z := (t,(n : ℝ) + (r : ℝ))
        have bound : (n : ℝ) ≤ z.2 := le_add_of_nonneg_right r.property.1
        change (if z.2 ≤ (n : ℝ) then h z else g z) = _
        rw [← strip_apply n (f a) t r]
        split
        · rename_i hle
          exact seam z (le_antisymm hle bound)
        · rfl
      | cons x u =>
        have tail : b :: l = u ++ p :: v := (List.cons.inj word).2
        have hn : v.length + 1 ≤ n := by
          change v.length + 1 ≤ (b :: l).length
          rw [tail,List.length_append,List.length_cons]
          omega
        have bound : (v.length : ℝ) + (r : ℝ) ≤ n :=
          (add_le_add_right r.property.2 _).trans (by exact_mod_cast hn)
        change (if (v.length : ℝ) + (r : ℝ) ≤ n then h _ else g _) = _
        rw [if_pos bound]
        exact hh u p v tail t r
theorem glueIntervals (l : List α) (ne : l ≠ []) (f : α → C(I × I,X))
    (join : ∀ (u : List α) (p q : α) (v : List α), l = u ++ q :: p :: v →
      ∀ t : I, f p (t,1) = f q (t,0)) :
    ∃ h : C(I × I,X), ∀ (u : List α) (p : α) (v : List α), l = u ++ p :: v →
      ∀ t s r : I, (s : ℝ) * (l.length : ℝ) = (v.length : ℝ) + (r : ℝ) →
        h (t,s) = f p (t,r) := by
  obtain ⟨h,hh⟩ := glueStrips l ne f join
  refine ⟨h.comp ⟨fun z => (z.1,(z.2 : ℝ) * (l.length : ℝ)),
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).mul continuous_const)⟩,?_⟩
  intro u p v word t s r time
  change h (t,(s : ℝ) * (l.length : ℝ)) = _
  rw [time]
  exact hh u p v word t r
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
namespace WordRose
open Rose
variable {J L : Type} {G : Type*} [TopologicalSpace G] {x : G} (b : Bouquet L x) (w : J → List (L × Bool))
def directed (a : L × Bool) : Path x x :=
  if a.2 then b.edge a.1 else (b.edge a.1).symm
theorem directed_apply (a : L × Bool) (t : I) :
    directed b a t = b.edge a.1 (if a.2 then t else unitInterval.symm t) := by
  unfold directed
  split <;> rfl
def spells (p : J → Path x x) : Prop :=
  ∀ j a u v, w j = u ++ a :: v → ∀ t s : I,
    (s : ℝ) * ((w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
    p j s = b.edge a.1 (if a.2 then t else unitInterval.symm t)
theorem paths (ne : ∀ j, w j ≠ []) : ∃ p, spells b w p := by
  let f (a : L × Bool) : C(I × I,G) :=
    ⟨fun z => directed b a z.2,(directed b a).continuous.comp continuous_snd⟩
  have join (j : J) (u : List (L × Bool)) (a c : L × Bool) (v : List (L × Bool))
      (_ : w j = u ++ c :: a :: v) (t : I) : f a (t,1) = f c (t,0) :=
    (directed b a).target.trans (directed b c).source.symm
  choose h val using fun j => glueIntervals (w j) (ne j) f (join j)
  have first (j : J) : h j (0,0) = x := by
    let a := (w j).getLast (ne j)
    have hw : w j = (w j).dropLast ++ a :: [] :=
      (List.dropLast_append_getLast (ne j)).symm
    rw [val j _ _ _ hw 0 0 0 (by simp)]
    exact (directed b a).source
  have last (j : J) : h j (0,1) = x := by
    obtain ⟨a,v,hw⟩ := List.exists_cons_of_ne_nil (ne j)
    rw [val j [] a v hw 0 1 1 (by simp [hw])]
    exact (directed b a).target
  let p (j : J) : Path x x := ⟨⟨fun s => h j (0,s),(h j).continuous.comp
    (continuous_const.prodMk continuous_id)⟩,first j,last j⟩
  exact ⟨p,fun j a u v hw t s ht => (val j u a v hw 0 s t ht).trans (directed_apply b a t)⟩
variable (p : J → Path x x)
def strip (j : J) : C(I × I,G) :=
  ⟨fun z => p j z.2,(p j).continuous.comp continuous_snd⟩
theorem closed (j : J) (t : I) : strip p j (t,1) = strip p j (t,0) :=
  (p j).target.trans (p j).source.symm
def rim (j : J) : C(Period.S,G) := newRim (strip p) (closed p) j
end WordRose
end WhiteheadDirect
namespace WhiteheadDirect.Reattachment
open Set Metric Topology CyclicTowers.DiskHEP
variable {G J : Type u} [TopologicalSpace G]
structure Realization (r : J → C(Period.S,G)) where
  space : Type u
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [hausdorff : T2Space space]
  incl : C(G,space)
  injective : Function.Injective incl
  disk : J → C(Disk 2,space)
  boundary : ∀ j s, disk j (boundaryInclusion 2 s) = incl (r j s)
  separate : ∀ j (z : Disk 2), ‖z.val‖ < 1 → ∀ g, disk j z ≠ incl g
  unique : ∀ j (z : Disk 2), ‖z.val‖ < 1 → ∀ k w, disk j z = disk k w → j = k ∧ z = w
  cover : ∀ x, (∃ g, incl g = x) ∨ ∃ j z, disk j z = x
instance Realization.iT {r : J → C(Period.S,G)} (A : Realization r) : TopologicalSpace A.space := A.top
instance Realization.iC {r : J → C(Period.S,G)} (A : Realization r) : CompactSpace A.space := A.compact
instance Realization.iH {r : J → C(Period.S,G)} (A : Realization r) : T2Space A.space := A.hausdorff
namespace Gluing
abbrev Rep (G J : Type u) := G ⊕ Σ _ : J, Disk 2
abbrev Rim (G J : Type u) := G ⊕ Σ _ : J, Period.S
def inc : C(Rim G J,Rep G J) :=
  ⟨Sum.elim Sum.inl (fun p => .inr ⟨p.1,boundaryInclusion 2 p.2⟩),
   continuous_sum_dom.mpr ⟨continuous_inl,continuous_sigma fun _ =>
    continuous_inr.comp (continuous_sigmaMk.comp (boundaryInclusion 2).continuous)⟩⟩
theorem inc_injective : Function.Injective (inc (G := G) (J := J)) := by
  rintro (g|⟨j,s⟩) (h|⟨k,t⟩) he
  · exact congrArg Sum.inl (Sum.inl.inj he)
  · cases he
  · cases he
  · obtain ⟨rfl,hst⟩ := Sigma.mk.inj (Sum.inr.inj he)
    have heq : boundaryInclusion 2 s = boundaryInclusion 2 t := eq_of_heq hst
    have hs : s = t := Subtype.ext (congrArg (fun z : Disk 2 => z.val) heq)
    rw [hs]
variable (r : J → C(Period.S,G))
def value : C(Rim G J,G) :=
  ⟨Sum.elim id (fun p => r p.1 p.2),
    continuous_sum_dom.mpr ⟨continuous_id,continuous_sigma fun j => (r j).continuous⟩⟩
def rel (x y : Rep G J) : Prop :=
  x = y ∨ ∃ a b : Rim G J, inc a = x ∧ inc b = y ∧ value r a = value r b
theorem equiv : Equivalence (rel r) where
  refl _ := .inl rfl
  symm := by
    rintro x y (rfl|⟨a,b,rfl,rfl,he⟩)
    · exact .inl rfl
    · exact .inr ⟨b,a,rfl,rfl,he.symm⟩
  trans := by
    rintro x y z (rfl|⟨a,b,rfl,rfl,he⟩) hc
    · exact hc
    rcases hc with rfl|⟨c,d,hc,rfl,hd⟩
    · exact .inr ⟨a,b,rfl,rfl,he⟩
    obtain rfl := inc_injective hc
    exact .inr ⟨a,d,rfl,rfl,he.trans hd⟩
variable [CompactSpace G] [T2Space G] [Finite J]
theorem closed : IsClosed {z : Rep G J × Rep G J | rel r z.1 z.2} := by
  let f : Rim G J × Rim G J → Rep G J × Rep G J := fun v => (inc v.1,inc v.2)
  have hf : Continuous f := (inc.continuous.comp continuous_fst).prodMk
    (inc.continuous.comp continuous_snd)
  let K := {v : Rim G J × Rim G J | value r v.1 = value r v.2}
  have hk : IsClosed K := isClosed_eq ((value r).continuous.comp continuous_fst)
    ((value r).continuous.comp continuous_snd)
  have he : {z : Rep G J × Rep G J | rel r z.1 z.2} =
      {z | z.1 = z.2} ∪ f '' K := by
    ext ⟨x,y⟩
    constructor
    · rintro (h|⟨a,b,rfl,rfl,h⟩)
      · exact .inl h
      · exact .inr ⟨(a,b),h,rfl⟩
    · rintro (h|⟨⟨a,b⟩,hab,hf'⟩)
      · exact .inl h
      · exact .inr ⟨a,b,congrArg Prod.fst hf',congrArg Prod.snd hf',hab⟩
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union (hk.isCompact.image hf).isClosed
omit [CompactSpace G] [T2Space G] [Finite J] in
theorem interior {j : J} {z : Disk 2} (hz : ‖z.val‖ < 1) {y : Rep G J}
    (h : rel r (.inr ⟨j,z⟩) y) : (.inr ⟨j,z⟩ : Rep G J) = y := by
  rcases h with he|⟨a,b,he,_⟩
  · exact he
  rcases a with g|⟨k,s⟩
  · cases he
  obtain ⟨rfl,hs⟩ := Sigma.mk.inj (Sum.inr.inj he)
  have eq : boundaryInclusion 2 s = z := eq_of_heq hs
  rw [← eq] at hz
  have hnorm : ‖s.val‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using s.property
  exact False.elim (hz.ne hnorm)
omit [CompactSpace G] [T2Space G] [Finite J] in
theorem at_graph {a : Rim G J} {g : G} (h : inc a = .inl g) : value r a = g :=
  congrArg (value r) (inc_injective (show inc a = inc (.inl g : Rim G J) from h))
def realize : Realization r := by
  let p := QuotientMoves.projectionOfClosed (rel r) (equiv r) (closed r)
  refine
    { space := p.space
      incl := ⟨fun g => p.proj (.inl g),p.proj.continuous.comp continuous_inl⟩
      injective := ?_
      disk := fun j => ⟨fun z => p.proj (.inr ⟨j,z⟩),
        p.proj.continuous.comp (continuous_inr.comp continuous_sigmaMk)⟩
      boundary := ?_
      separate := ?_
      unique := ?_
      cover := ?_ }
  · intro g h he
    rcases (p.fibers _ _).mp he with he|⟨a,b,ha,hb,hab⟩
    · exact Sum.inl.inj he
    · exact (at_graph r ha).symm.trans (hab.trans (at_graph r hb))
  · intro j s
    exact (p.fibers _ _).mpr (.inr ⟨.inr ⟨j,s⟩,.inl (r j s),rfl,rfl,rfl⟩)
  · intro j z hz g he
    cases interior r hz ((p.fibers _ _).mp he)
  · intro j z hz k w he
    obtain ⟨rfl,hw⟩ := Sigma.mk.inj (Sum.inr.inj (interior r hz ((p.fibers _ _).mp he)))
    exact ⟨rfl,eq_of_heq hw⟩
  · intro x
    obtain ⟨g|⟨j,z⟩,rfl⟩ := p.quotient.surjective x
    · exact .inl ⟨g,rfl⟩
    · exact .inr ⟨j,z,rfl⟩
end Gluing
end WhiteheadDirect.Reattachment
namespace WhiteheadDirect.GraphSpace
open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (boundaryInclusion)
open Reattachment
variable {V E J : Type} {v : E × Bool → V} (G : GraphSpace.{u} V E v) (r : J → C(Period.S,G.space))
abbrev filled [Finite J] :=
  Gluing.realize (fun j : ULift.{u} J => r j.down)
namespace Filled
variable [Finite J] {X : Type u} [TopologicalSpace X] [T2Space X] (e : (G.filled r).space ≃ₜ X)
def incl : C(G.space,X) :=
  ⟨fun x => e ((G.filled r).incl x),e.continuous.comp (G.filled r).incl.continuous⟩
def disk (j : J) : C(Disk 2,X) :=
  ⟨fun z => e ((G.filled r).disk ⟨j⟩ z),e.continuous.comp ((G.filled r).disk ⟨j⟩).continuous⟩
omit [T2Space X] in
theorem rim (j : J) (z : Period.S) :
    disk G r e j (boundaryInclusion 2 z) = incl G r e (r j z) :=
  congrArg e ((G.filled r).boundary ⟨j⟩ z)
def disks : Attachment X J 2 where
  lower := range (incl G r e)
  closed_lower := (isCompact_range (incl G r e).continuous).isClosed
  chart := disk G r e
  boundary := by
    intro j z hz
    let s : Period.S := ⟨z.val,by rwa [mem_sphere,dist_zero_right]⟩
    exact ⟨r j s,(rim G r e j s).symm⟩
  interior := by
    rintro j z hz ⟨y,hy⟩
    exact (G.filled r).separate ⟨j⟩ z hz y (e.injective hy.symm)
  disjoint := by
    intro j k z w hz _ he
    obtain ⟨h,h'⟩ := (G.filled r).unique ⟨j⟩ z hz ⟨k⟩ w (e.injective he)
    exact ⟨congrArg ULift.down h,h'⟩
  quotient := by
    let : CompactSpace (range (incl G r e)) :=
      isCompact_iff_compactSpace.mp (isCompact_range (incl G r e).continuous)
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_subtype_val,
        continuous_sigma fun j => (disk G r e j).continuous⟩)
    intro y
    obtain ⟨w,rfl⟩ := e.surjective y
    rcases (G.filled r).cover w with ⟨x,rfl⟩|⟨⟨j⟩,z,rfl⟩
    · exact ⟨.inl ⟨incl G r e x,mem_range_self x⟩,rfl⟩
    · exact ⟨.inr ⟨j,z⟩,rfl⟩
def base : G.space ≃ₜ (disks G r e).lower :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective (incl G r e) (e.injective.comp (G.filled r).injective))
    ((incl G r e).continuous.subtype_mk _)
theorem attach (j : J) (s : Period.S) :
    Cells.attach (disks G r e) j s = base G r e (r j s) :=
  Subtype.ext (rim G r e j s)
end Filled
end WhiteheadDirect.GraphSpace
namespace WhiteheadDirect.GraphSpace
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover (Disk diskCenter)
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
open CyclicTowers.Topology.Stage.SI
variable {V E J : Type} {v : E × Bool → V} [Finite V] [Finite E] [Finite J]
namespace Charts
variable {X : Type u} [TopologicalSpace X] [T2Space X] {G : GraphSpace.{u} V E v} {a : Attachment X J 2} (m : Atlas G a)
theorem map_stage (n : ℕ) (i : Cell.{u} V E J n) (z : Disk n) :
    RelCWComplex.map (C := (univ : Set (stage m).carrier)) n i z.val =
      homeo m (diskMap m n i z) := by
  apply Subtype.ext
  exact (RetainedCW.internal_value (stage m) n i z.val (mem_univ _)).trans
    (total_apply m i z.val z.property)
end Charts
theorem attachDisks (G : GraphSpace.{u} V E v) (r : J → C(Period.S,G.space)) : Nonempty (G.Attached r) := by
  let e := Homeomorph.refl (G.filled r).space
  let m : Charts.Atlas G (Filled.disks G r e) := ⟨Filled.base G r e⟩
  let h := Charts.homeo m
  refine ⟨{
    stage := Charts.stage m
    finite := Charts.finiteStage m
    disks := Filled.disks G r h
    base := Filled.base G r h
    vertices := Charts.vertices
    edges := Charts.edges
    faces := Charts.faces
    attach := Filled.attach G r h
    point := fun i => Charts.map_stage m 0 (.point i) (diskCenter 0)
    path := ?_
    chart := fun j z => Charts.map_stage m 2 (.face j) z }⟩
  intro i t
  let z := TwoSphere.pack (fun _ : Fin 1 => t)
  have ht : Rose.Charts.time z = t := congrFun
    (TwoSphere.unpack_pack (fun _ : Fin 1 => t)) 0
  refine (Charts.map_stage m 1 (.edge i) z).trans ?_
  exact congrArg (fun s => (Filled.base G r h (G.path i s)).val) ht
end WhiteheadDirect.GraphSpace
namespace WhiteheadDirect
open Set Topology CyclicTowers.Topology
open scoped unitInterval
private def GraphSpace.bouquet {L : Type} [Finite L]
    (G : GraphSpace.{u} Unit L (fun _ => ()))
    {X : Type u} [TopologicalSpace X] [T2Space X] (h : G.space ≃ₜ X) :
    Rose.Bouquet L (h (G.point ())) where
  edge l := ⟨⟨h ∘ G.path l,h.continuous.comp (G.path l).continuous⟩,
    congrArg h (G.zero l),congrArg h (G.one l)⟩
  quotient := by
    refine IsQuotientMap.of_surjective_continuous ?_
      (continuous_sum_dom.mpr ⟨continuous_const,continuous_sigma fun l =>
        h.continuous.comp (G.path l).continuous⟩)
    intro x
    obtain ⟨y,rfl⟩ := h.surjective x
    rcases G.cover y with ⟨⟨⟩,rfl⟩|⟨l,t,rfl⟩
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr ⟨l,t⟩,rfl⟩
  away l t e := G.away l t () (h.injective e)
  disjoint l k s t ne e := G.disj l k s t
    (by rintro rfl; exact ne (congrArg h (G.zero l)))
    (by rintro rfl; exact ne (congrArg h (G.one l))) (h.injective e)
open WordRose in
theorem wordRose {J L : Type} [Finite J] [Finite L] (w : J → List (L × Bool))
    (ne : ∀ j, w j ≠ []) : Nonempty (WordRose.{u} J L w) := by
  obtain ⟨G⟩ := graphSpace.{u} (fun _ : L × Bool => ())
  obtain ⟨p,hp⟩ := paths (G.bouquet (Homeomorph.refl _)) w ne
  obtain ⟨A⟩ := G.attachDisks (rim p)
  let q (j : J) := (p j).map A.base.continuous
  refine ⟨⟨A.stage,A.finite,A.disks,_,G.bouquet A.base,q,?_,?_,?_⟩⟩
  · intro j s
    let z : Period.S := ⟨_,rimSlide_mem s 0 (.inr (.inr (.inr rfl)))⟩
    exact congrArg Subtype.val ((A.attach j z).trans
      (congrArg A.base (newRim_bottom (strip p) (closed p) j s z rfl)))
  · intro j s r side
    let z : Period.S := ⟨_,rimSlide_mem s r (side.imp_right fun h => h.imp_right Or.inl)⟩
    exact congrArg Subtype.val ((A.attach j z).trans (congrArg A.base
      ((newRim_sides (strip p) (closed p) j s r z rfl side).trans (p j).source)))
  · exact fun j l u v hw t s ht => congrArg A.base (hp j l u v hw t s ht)
end WhiteheadDirect
namespace WhiteheadDirect.Plan
open Set Topology
open scoped unitInterval
variable {V E L J R K : Type} (W : Plan V E L J R K)
theorem word_nonempty (j : J) : W.word j ≠ [] := by
  obtain ⟨p,hp⟩ := W.cycle.nonempty j
  exact List.ne_nil_of_mem (List.mem_map.mpr ⟨p,(W.cycle.mem j p).mpr hp,rfl⟩)
theorem word_interval (B : WordRose.{u} J L W.word) (j : J) (p : R)
    (u v : List R) (hw : W.w j = u ++ p :: v) (t s : I)
    (ht : (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ)) :
    B.loop j s = B.b.edge (W.start p).1
      (if (W.start p).2 then t else unitInterval.symm t) := by
  refine B.interval j (W.start p) (u.map W.start) (v.map W.start) ?_ t s ?_
  · rw [word,hw,List.map_append,List.map_cons]
  · rwa [word,List.length_map,List.length_map]
theorem graph_labels [Finite V] [Finite E] [Nonempty V]
    (G : GraphSpace.{u} V E W.vertex) (B : WordRose.{u} J L W.word) :
    ∃ f : C(G.space,B.disks.lower), Function.Surjective f ∧ (∀ i, f (G.point i) = B.pt) ∧
      ∀ a t, f (W.walk G a t) =
        B.b.edge (W.label a).1 (if (W.label a).2 then t else unitInterval.symm t) := by
  let p (e : E) := WordRose.directed B.b (W.label (e,true))
  obtain ⟨f,pt,edge⟩ := G.glue (fun _ => B.pt) (fun e => (p e).toContinuousMap)
    (fun e => (p e).source) (fun e => (p e).target)
  have read (a : E × Bool) (t : I) : f (W.walk G a t) =
      B.b.edge (W.label a).1 (if (W.label a).2 then t else unitInterval.symm t) := by
    rcases a with ⟨e,_|_⟩
    · change f (G.path e (unitInterval.symm t)) =
        B.b.edge (W.label (e,false)).1
          (if (W.label (e,false)).2 then t else unitInterval.symm t)
      have inv : W.label (e,false) = ((W.label (e,true)).1,!(W.label (e,true)).2) :=
        W.consistent e true
      refine (edge e _).trans ((WordRose.directed_apply B.b _ _).trans ?_)
      rw [inv]
      cases (W.label (e,true)).2 <;> simp
    · exact (edge e t).trans (WordRose.directed_apply B.b _ t)
  refine ⟨f,?_,pt,read⟩
  intro y
  obtain ⟨_|⟨l,t⟩,rfl⟩ := B.b.quotient.surjective y
  · exact ⟨_,pt (Classical.arbitrary V)⟩
  · obtain ⟨e,rfl⟩ := W.onto l
    let a : E × Bool := (e,true)
    change ∃ x, f x = B.b.edge (W.label a).1 t
    by_cases h : (W.label a).2 = true
    · exact ⟨W.walk G a t,by rw [read,if_pos h]⟩
    · exact ⟨W.walk G a (unitInterval.symm t),by rw [read,if_neg h,unitInterval.symm_symm]⟩
end WhiteheadDirect.Plan
namespace WhiteheadDirect.Plan
open scoped unitInterval
variable {V E L J R K : Type} (W : Plan V E L J R K) (G : GraphSpace.{u} V E W.vertex)
theorem walk_zero (a : E × Bool) : W.walk G a 0 = G.point (W.vertex a) := by
  rcases a with ⟨e,_|_⟩ <;> simp [walk,G.zero,G.one]
theorem walk_one (a : E × Bool) : W.walk G a 1 = G.point (W.vertex (reverseEnd a)) := by
  rcases a with ⟨e,_|_⟩ <;> simp [walk,reverseEnd,G.zero,G.one]
theorem walk_join (p : R) (n : ℕ) (hn : n < W.k (W.owner p)) :
    W.walk G (W.ends p n) 1 = W.walk G (W.ends (W.cycle.next p) n) 0 := by
  rw [W.walk_one,W.walk_zero,W.joins p n hn]
theorem positions_ne (j : J) : W.w j ≠ [] := by
  obtain ⟨p,hp⟩ := W.cycle.nonempty j
  exact List.ne_nil_of_mem ((W.cycle.mem j p).mpr hp)
private theorem liftLoop (j : J) (k : Fin (W.k j)) :
    ∃ h : C(I × I,G.space), (∀ t, h (t,1) = h (t,0)) ∧
      ∀ p u v, W.w j = u ++ p :: v → ∀ t s : I,
        (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
        h (1,s) = W.walk G (W.ends p k.val) t := by
  let d (a : E × Bool) : C(I × I,G.space) :=
    ⟨fun z => W.walk G a z.2,by
      rcases a with ⟨e,_|_⟩
      · exact (G.path e).continuous.comp (unitInterval.continuous_symm.comp continuous_snd)
      · exact (G.path e).continuous.comp continuous_snd⟩
  let f (p : R) := d (W.ends p k.val)
  have join (u : List R) (p q : R) (v : List R) (word : W.w j = u ++ q :: p :: v) (t : I) :
      f p (t,1) = f q (t,0) := by
    have eq := W.cycle.order j p (u ++ [q]) v (by rw [word,List.append_assoc]; rfl)
    rw [← List.append_assoc,List.getLast?_concat] at eq
    have own := (W.cycle.mem j p).mp (by simp [word])
    rw [← show W.cycle.next p = q from eq]
    exact W.walk_join G p k.val (by rw [own]; exact k.isLt)
  obtain ⟨h,val⟩ := glueIntervals (W.w j) (W.positions_ne j) f join
  refine ⟨h,?_,fun p u v w t s => val u p v w 1 s t⟩
  intro t
  obtain ⟨a,v,w⟩ := List.exists_cons_of_ne_nil (W.positions_ne j)
  obtain ⟨x,hx⟩ := ((W.cycle.adjacent j a [] v w).resolve_left (by simp)).2
  have own := (W.cycle.mem j a).mp (by simp [w])
  rw [val [] a v w t 1 1 (by simp [w]),val x _ [] (w.trans hx) t 0 0 (by simp)]
  exact W.walk_join G a k.val (by rw [own]; exact k.isLt)
theorem loops :
    ∃ f : K → C(I × I,G.space), (∀ i t, f i (t,1) = f i (t,0)) ∧
      ∀ j (k : Fin (W.k j)) p u v, W.w j = u ++ p :: v → ∀ t s : I,
        (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) →
        f (W.face ⟨j,k⟩) (1,s) = W.walk G (W.ends p k.val) t := by
  choose h closed val using fun q : Σ j, Fin (W.k j) => W.liftLoop G q.1 q.2
  refine ⟨fun i => h (W.face.symm i),fun i => closed _,?_⟩
  intro j k p u v word t s time
  change h (W.face.symm (W.face ⟨j,k⟩)) (1,s) = _
  rw [W.face.symm_apply_apply]
  exact val ⟨j,k⟩ p u v word t s time
end WhiteheadDirect.Plan
namespace WhiteheadDirect.Plan
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
variable {V E L J R K : Type} (W : Plan V E L J R K)
private theorem portion (j : J) (s : I) :
    ∃ p u v, ∃ t : I, W.w j = u ++ p :: v ∧
      (s : ℝ) * ((W.w j).length : ℝ) = (v.length : ℝ) + (t : ℝ) :=
  Model.Polygon.divide _ (W.positions_ne j) _ (mul_nonneg s.2.1 (Nat.cast_nonneg _))
    (mul_le_of_le_one_left (Nat.cast_nonneg _) s.2.2)
theorem space_based [Finite V] [Finite E] [Finite J] [Finite R] [Finite K] [Finite L]
    [Nonempty V] : ∃ S : Space.{u} W, ∀ i, S.f (S.A.base (S.G.point i)).val = S.B.pt.val := by
  obtain ⟨G⟩ := graphSpace.{u} W.vertex
  obtain ⟨H,closed,walk⟩ := W.loops G
  let r := newRim H closed
  obtain ⟨A⟩ := G.attachDisks r
  obtain ⟨B⟩ := wordRose.{u} W.word W.word_nonempty
  obtain ⟨f,onto,pt,edge⟩ := W.graph_labels G B
  have loops (j : Σ j, Fin (W.k j)) (s : I) :
      f (H (W.face j) (1,s)) = B.loop j.1 s := by
    obtain ⟨p,u,v,t,word,time⟩ := W.portion j.1 s
    have own := (W.cycle.mem j.1 p).mp (by simp [word])
    have hk : j.2.val < W.k (W.owner p) := by rw [own]; exact j.2.isLt
    rw [walk j.1 j.2 p u v word t s time,edge,W.reads p j.2.val hk,
      W.word_interval B j.1 p u v word t s time]
  let l : C(A.disks.lower,B.stage.carrier) :=
    ⟨fun x => (f (A.base.symm x)).val,
      continuous_subtype_val.comp (f.continuous.comp A.base.symm.continuous)⟩
  let d (i : K) := B.disks.chart (W.face.symm i).1
  have rim (i : K) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      d i z = l ⟨A.disks.chart i z,A.disks.boundary i z hz⟩ := by
    obtain ⟨j,rfl⟩ := W.face.surjective i
    let y : Period.S := ⟨z.val,by rwa [Metric.mem_sphere,dist_zero_right]⟩
    obtain ⟨s,t,eq,side⟩ := rimSlide_coords y
    have he : z = Rose.square s t := Subtype.ext eq
    change B.disks.chart (W.face.symm (W.face j)).1 z =
      (f (A.base.symm (Cells.attach A.disks (W.face j) y))).val
    rw [A.attach,A.base.symm_apply_apply,W.face.symm_apply_apply,he]
    change _ = (f (newRim H closed (W.face j) y)).val
    by_cases ht : t = 0
    · subst t
      rw [newRim_bottom H closed _ s y eq,loops,B.bottom]
    · have h : s = 0 ∨ s = 1 ∨ t = 1 :=
        side.imp_right fun h => h.imp_right fun h => h.resolve_right ht
      rw [newRim_sides H closed _ s t y eq h,loops,(B.loop j.1).source,B.sides _ _ _ h]
  obtain ⟨g,low,disk⟩ := Cells.glue A.disks l d rim
  have maps (j : Σ j, Fin (W.k j)) (z : Disk 2) :
      g (A.disks.chart (W.face j) z) = B.disks.chart j.1 z := by
    refine (disk (W.face j) z).trans ?_
    simp only [d,W.face.symm_apply_apply]
  have graph (x : G.space) : g (A.base x).val = (f x).val := by
    refine (low (A.base x)).trans ?_
    change (f (A.base.symm (A.base x))).val = _
    rw [A.base.symm_apply_apply]
  have bottom (i : K) (s : I) : A.disks.chart i (Rose.square s 0) = (A.base (H i (1,s))).val := by
    let y : Period.S := ⟨_,rimSlide_mem s 0 (.inr (.inr (.inr rfl)))⟩
    exact congrArg Subtype.val ((A.attach i y).trans
      (congrArg A.base (newRim_bottom H closed i s y rfl)))
  refine ⟨⟨G,r,A,B,g,?_,?_,maps,?_,?_⟩,?_⟩
  · intro y
    obtain ⟨x|⟨j,z⟩,rfl⟩ := B.disks.quotient.surjective y
    · obtain ⟨a,rfl⟩ := onto x
      exact ⟨_,graph a⟩
    · exact ⟨_,maps ⟨j,⟨0,W.pos j⟩⟩ z⟩
  · intro a t
    rw [graph,edge]
  · intro j k p u v word t s time
    rw [bottom,walk j k p u v word t s time]
  · intro i s t side
    let y : Period.S := ⟨_,rimSlide_mem s t
      (side.imp_right fun h => h.imp_right Or.inl)⟩
    rw [bottom]
    exact congrArg Subtype.val ((A.attach i y).trans
      (congrArg A.base (newRim_sides H closed i s t y rfl side)))
  · intro i
    exact (graph _).trans (congrArg Subtype.val (pt i))
end WhiteheadDirect.Plan
namespace WhiteheadDirect
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
open CyclicTowers.Topology.Stage.SI
variable {V E L J R K : Type}
namespace Plan
variable {W : Plan V E L J R K}
def relator (W : Plan V E L J R K) (j : J) : FreeGroup L :=
  ((W.word j).map Plan.letter).prod
end Plan
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCollar
open scoped unitInterval
namespace EdgeMap
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
theorem path_meets_point (e : edge X) (t : I) (i : vertex X) (he : path e t = point i) :
    t = 0 ∨ t = 1 := by
  apply (path_notMem_openCell_iff e t).mp
  rw [he]
  intro hx
  have hp : (point i).val ∈ RelCWComplex.openCell 0 i :=
    RelCWComplex.map_zero_mem_openCell 0 i
  have heq := RelCWComplex.eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr ⟨_,hx,hp⟩)
  exact Nat.one_ne_zero (Sigma.mk.inj heq).1
theorem path_meets_path (e f : edge X) (s t : I) (hs : ¬ (s = 0 ∨ s = 1))
    (he : path e s = path f t) : e = f ∧ s = t := by
  have ht : ¬ (t = 0 ∨ t = 1) := by
    intro ht
    obtain ⟨v,hv⟩ := endpoint f t ht
    exact hs (path_meets_point e s v (he.trans hv))
  have hx : (path e s).val ∈ RelCWComplex.openCell 1 e :=
    Classical.byContradiction fun h => hs ((path_notMem_openCell_iff e s).mp h)
  have hy : (path f t).val ∈ RelCWComplex.openCell 1 f :=
    Classical.byContradiction fun h => ht ((path_notMem_openCell_iff f t).mp h)
  rw [he] at hx
  have eq := RelCWComplex.eq_of_not_disjoint_openCell
    (Set.not_disjoint_iff.mpr ⟨_,hx,hy⟩)
  obtain rfl : e = f := eq_of_heq (Sigma.mk.inj eq).2
  exact ⟨rfl,(path_injective_or_endpoints e s t (congrArg Subtype.val he)).resolve_right
    (fun h => hs h.1)⟩
end EdgeMap
end WhiteheadDirect
namespace WhiteheadDirect.Plain
open Topology unitInterval
open CyclicTowers.Presentation
theorem chain_eq {B : Type} (u : FreeGroup B) :
    FreeAbelianGroup.toFinsupp (Additive.ofMul (Abelianization.of u) : FreeAbelianGroup B) =
      (chain ℤ u).toAdd := by
  let f : FreeGroup B →* Multiplicative (B →₀ ℤ) :=
    (AddMonoidHom.toMultiplicative (FreeAbelianGroup.toFinsupp (X := B))).comp Abelianization.of
  have h : f = chain ℤ := by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    rw [chain_of]
    exact congrArg Multiplicative.ofAdd (FreeAbelianGroup.toFinsupp_of b)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h u)
section Rows
variable {m : ℕ} (n : Fin m → ℕ)
theorem divide {k : ℕ} (hk : k ≠ 0) (t : I) :
    ∃ (i : Fin k) (r : I), (t * k : ℝ) = i + r := by
  obtain ⟨p,u,v,r,h,e⟩ := Model.Polygon.divide (List.finRange k)
    (by simpa [List.finRange_eq_nil_iff] using hk) (t * k : ℝ)
    (mul_nonneg t.2.1 (Nat.cast_nonneg _))
    (by rw [List.length_finRange]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) t.2.2)
  have hl := congrArg List.length h
  simp only [List.length_finRange,List.length_append,List.length_cons] at hl
  exact ⟨⟨v.length,by omega⟩,r,e⟩
end Rows
abbrev Rep (v e d : ℕ) := Fin v ⊕ Fin e × I ⊕ Fin d × I × I
abbrev Rel (v e d : ℕ) (s : Fin e × Bool → Fin v) (n : Fin d → ℕ)
    (b : ∀ k, Fin (n k) → Fin e × Bool) (x y : Rep v e d) : Prop :=
  (∃ a t, x = .inr (.inl (a, bif t then 1 else 0)) ∧ y = .inl (s (a, t))) ∨
  ∃ k t u, x = .inr (.inr (k, t, u)) ∧
    ((t = 0 ∨ t = 1 ∨ u = 1) ∧ y = .inr (.inr (k, 0, 0)) ∨
    u = 0 ∧ ∃ (i : Fin (n k)) (r : I), (t * n k : ℝ) = i + r ∧
      y = .inr (.inl ((b k i).1, bif (b k i).2 then r else σ r)))
abbrev Q (v e d : ℕ) (s : Fin e × Bool → Fin v) (n : Fin d → ℕ)
    (b : ∀ k, Fin (n k) → Fin e × Bool) := Quot (Rel v e d s n b)
end WhiteheadDirect.Plain
namespace WhiteheadDirect.Plain
open Topology unitInterval CyclicTowers.Topology
open CyclicTowers.Presentation
theorem of_ambient {l m : ℕ} (r : Fin m → FreeGroup (Fin l)) (h : Ambient.{0} (fun j => (r j)⁻¹)) :
    ∃ (U T : Type) (q : T → FreeGroup (Fin l ⊕ U)),
      Subgroup.normalClosure (Set.range
        (Sum.elim (fun j => FreeGroup.map Sum.inl (r j)) q)) = ⊤ ∧
      LinearIndependent ℤ fun x => Additive.ofMul (Abelianization.of
        (Sum.elim (fun j => FreeGroup.map Sum.inl (r j)) q x)) := by
  obtain ⟨T,U,q,ind,triv⟩ := h
  let g := Sum.elim (fun j => FreeGroup.map Sum.inl (r j)) (fun t => (q t)⁻¹)
  have comb : combined (fun j => (r j)⁻¹) q = fun x => (g x)⁻¹ := by
    funext x
    rcases x with x|x
    · exact map_inv _ _
    · exact (inv_inv _).symm
  rw [comb] at ind triv
  refine ⟨U,T,fun t => (q t)⁻¹,?_,?_⟩
  · change Subgroup.normalClosure (Set.range g) = ⊤
    refine top_unique ((?_ : ⊤ ≤ Subgroup.normalClosure (Set.range fun x => (g x)⁻¹)).trans
      (Subgroup.normalClosure_le_normal ?_))
    · intro u _
      exact PresentedGroup.mk_eq_one_iff.mp (triv.elim _ _)
    · rintro _ ⟨x,rfl⟩
      exact inv_mem (Subgroup.subset_normalClosure ⟨x,rfl⟩)
  · change LinearIndependent ℤ fun x => Additive.ofMul (Abelianization.of (g x))
    change LinearIndependent ℤ (fun j => (chain ℤ (g j)⁻¹).toAdd) at ind
    let e : FreeAbelianGroup (Fin l ⊕ U) ≃+ ((Fin l ⊕ U) →₀ ℤ) := FreeAbelianGroup.equivFinsupp _
    have hu := ind.units_smul (fun _ : Fin m ⊕ T => (-1 : ℤˣ))
    have eq : (fun _ : Fin m ⊕ T => (-1 : ℤˣ)) • (fun j => (chain ℤ (g j)⁻¹).toAdd) =
        (e.toAddMonoidHom.toIntLinearMap ∘ fun x => Additive.ofMul (Abelianization.of (g x))) := by
      funext x
      rw [Pi.smul_apply',map_inv,toAdd_inv,← chain_eq,Units.neg_smul,one_smul,neg_neg]
      rfl
    rw [eq] at hu
    exact hu.of_comp
end WhiteheadDirect.Plain
namespace WhiteheadDirect
section
variable {V E F : Type*}
def triangle (x y z : F → E) (j : F) : FreeGroup E :=
  (FreeGroup.of (z j))⁻¹ * (FreeGroup.of (y j) * FreeGroup.of (x j))
def incidence (a b : E → V) : FreeGroup E →* Multiplicative (V →₀ ℤ) :=
  FreeGroup.lift fun e =>
    Multiplicative.ofAdd (Finsupp.single (b e) 1 - Finsupp.single (a e) 1)
end
end WhiteheadDirect
namespace WhiteheadDirect.Mesh
open Set Topology
variable {X J : Type*} [LinearOrder J] (U : J → Set X)
abbrev E := {e : J × J // e.1 < e.2 ∧ (U e.1 ∩ U e.2).Nonempty}
abbrev F := {t : J × J × J // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
  (U t.1 ∩ U t.2.1 ∩ U t.2.2).Nonempty}
def a (e : E U) := e.val.1
def b (e : E U) := e.val.2
def ab (t : F U) : E U :=
  ⟨(t.val.1,t.val.2.1),t.property.1,by
    obtain ⟨x,h,_⟩ := t.property.2.2
    exact ⟨x,h⟩⟩
def bc (t : F U) : E U :=
  ⟨(t.val.2.1,t.val.2.2),t.property.2.1,by
    obtain ⟨x,⟨_,h⟩,k⟩ := t.property.2.2
    exact ⟨x,h,k⟩⟩
def ac (t : F U) : E U :=
  ⟨(t.val.1,t.val.2.2),t.property.1.trans t.property.2.1,by
    obtain ⟨x,⟨h,_⟩,k⟩ := t.property.2.2
    exact ⟨x,h,k⟩⟩
def rel := triangle (ab U) (bc U) (ac U)
omit [LinearOrder J] in
def OrderThree (U : J → Set X) : Prop :=
  ∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
    i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l
end WhiteheadDirect.Mesh
namespace WhiteheadDirect
open Set Topology
structure Simplices (J T : Type*) where
  face : T → Finset J
  cover : ∀ i, ∃ t, i ∈ face t
  small : ∀ t, (face t).card ≤ 3
namespace Simplices
variable {J T : Type*} (D : Simplices J T)
def simplex (t : T) : Set (J → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ (∑ i ∈ D.face t, y i) = 1 ∧ ∀ i, i ∉ D.face t → y i = 0}
theorem convex (t : T) : Convex ℝ (D.simplex t) := by
  rintro y ⟨hy,sy,zy⟩ z ⟨hz,sz,zz⟩ a b ha hb h
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hy i)) (mul_nonneg hb (hz i)),?_,?_⟩
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,sy,sz,mul_one,h]
  · intro i hi
    simp [zy i hi,zz i hi]
structure Space where
  val : J → ℝ
  property : ∃ t, val ∈ D.simplex t
variable {D} in
theorem Space.ext : ∀ {x y : D.Space}, x.val = y.val → x = y
  | ⟨_,_⟩,⟨_,_⟩,rfl => rfl
def chart (t : T) (x : D.simplex t) : D.Space := ⟨x.val,t,x.property⟩
def q : (Σ t, D.simplex t) → D.Space := fun p => D.chart p.1 p.2
instance : TopologicalSpace D.Space := TopologicalSpace.coinduced D.q inferInstance
theorem quotient : IsQuotientMap D.q := by
  refine ⟨⟨rfl⟩,?_⟩
  rintro ⟨y,t,hy⟩
  exact ⟨⟨t,⟨y,hy⟩⟩,rfl⟩
theorem continuous_chart (t : T) : Continuous (D.chart t) :=
  D.quotient.continuous.comp continuous_sigmaMk
theorem continuous_val : Continuous (fun y : D.Space => y.val) :=
  D.quotient.continuous_iff.mpr (continuous_sigma_iff.mpr fun _ => continuous_subtype_val)
instance localPath : LocallyPathConnectedSpace D.Space := by
  let (t : T) : LocallyPathConnectedSpace (D.simplex t) := (D.convex t).locallyPathConnectedSpace _
  exact D.quotient.locallyPathConnectedSpace
def star (i : J) : Set D.Space := {y | 0 < y.val i}
theorem opened (i : J) : IsOpen (D.star i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp D.continuous_val)
theorem support (y : D.Space) : ∃ t, ∀ i, y ∈ D.star i → i ∈ D.face t := by
  obtain ⟨t,_,_,hz⟩ := y.property
  exact ⟨t,fun i hi => by_contra fun hn => ne_of_gt hi (hz i hn)⟩
theorem covered (y : D.Space) : ∃ i, y ∈ D.star i := by
  obtain ⟨t,nonneg,one,_⟩ := y.property
  by_contra hn
  have zero (i : J) : y.val i = 0 := le_antisymm (not_lt.mp fun hi => hn ⟨i,hi⟩) (nonneg i)
  simp [zero] at one
theorem refines (t : T) (h : (D.face t).Nonempty) :
    ∃ y : D.Space, ∀ i, i ∈ D.face t → y ∈ D.star i := by
  classical
  have hp : (0 : ℝ) < (D.face t).card := by exact_mod_cast Finset.card_pos.mpr h
  let y (i : J) := if i ∈ D.face t then ((D.face t).card : ℝ)⁻¹ else 0
  have mem : y ∈ D.simplex t := by
    refine ⟨fun i => ite_nonneg (inv_nonneg.mpr hp.le) le_rfl,?_,fun i hi => if_neg hi⟩
    simp [y,nsmul_eq_mul,hp.ne']
  refine ⟨⟨y,t,mem⟩,fun i hi => ?_⟩
  change 0 < y i
  simp [y,hi,hp]
theorem star_nonempty (i : J) : (D.star i).Nonempty := by
  obtain ⟨t,hi⟩ := D.cover i
  obtain ⟨y,hy⟩ := D.refines t ⟨i,hi⟩
  exact ⟨y,hy i hi⟩
theorem order : Mesh.OrderThree D.star := by
  classical
  intro i j k l y hi hj hk hl
  obtain ⟨t,h⟩ := D.support y
  by_contra hn
  push Not at hn
  have sub : ({i,j,k,l} : Finset J) ⊆ D.face t := by
    intro m hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact h _ hi
    · exact h _ hj
    · exact h _ hk
    · exact h _ hl
  have card := (Finset.card_le_card sub).trans (D.small t)
  obtain ⟨hij,hik,hil,hjk,hjl,hkl⟩ := hn
  simp [hij,hik,hil,hjk,hjl,hkl] at card
end Simplices
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
structure GraphTriangulation (R : Set (EdgeMap.graph X)) where
  K : Type u
  L : Type u
  D : Simplices K L
  small : ∀ l, (D.face l).card ≤ 2
  e : EdgeMap.graph X ≃ₜ D.Space
  keep : Set K
  mem : ∀ y, y ∈ R ↔ ∀ i, e y ∈ D.star i → i ∈ keep
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
variable {V E X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
structure WeakGraph (a b : E → V) (X : Type*) [TopologicalSpace X] where
  pt : V → X
  arc : E → C(I,X)
  zero : ∀ e, arc e 0 = pt (a e)
  one : ∀ e, arc e 1 = pt (b e)
  pinj : Function.Injective pt
  away : ∀ e t i, arc e t = pt i → t = 0 ∨ t = 1
  disj : ∀ e f s t, s ≠ 0 → s ≠ 1 → arc e s = arc f t → e = f ∧ s = t
  cover : ∀ x, (∃ i, x = pt i) ∨ ∃ e t, x = arc e t
  closed : ∀ A : Set X, (∀ e, IsClosed (arc e ⁻¹' A)) → IsClosed A
namespace WeakGraph
variable {a b : E → V} (G : WeakGraph a b X)
theorem glue (p : V → Y) (q : E → C(I,Y))
    (zero : ∀ e, q e 0 = p (a e)) (one : ∀ e, q e 1 = p (b e)) :
    ∃ f : C(X,Y), (∀ i, f (G.pt i) = p i) ∧ ∀ e t, f (G.arc e t) = q e t := by
  let d : V ⊕ E × I → X := Sum.elim G.pt fun z => G.arc z.1 z.2
  let u : V ⊕ E × I → Y := Sum.elim p fun z => q z.1 z.2
  have hd : Function.Surjective d := by
    intro x
    rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨e,t⟩,rfl⟩
  have base (z i) (hz : d z = G.pt i) : u z = p i := by
    rcases z with j|⟨e,t⟩
    · exact congrArg p (G.pinj hz)
    rcases G.away e t i hz with rfl|rfl
    · exact (zero e).trans (congrArg p (G.pinj ((G.zero e).symm.trans hz)))
    · exact (one e).trans (congrArg p (G.pinj ((G.one e).symm.trans hz)))
  have factor : Function.FactorsThrough u d := by
    intro z w he
    by_cases h : ∃ i, d z = G.pt i
    · obtain ⟨i,hi⟩ := h
      exact (base z i hi).trans (base w i (he.symm.trans hi)).symm
    rcases z with i|⟨e,s⟩
    · exact (h ⟨i,rfl⟩).elim
    rcases w with j|⟨f,t⟩
    · exact (h ⟨j,he⟩).elim
    have hs0 : s ≠ 0 := by rintro rfl; exact h ⟨_,G.zero e⟩
    have hs1 : s ≠ 1 := by rintro rfl; exact h ⟨_,G.one e⟩
    obtain ⟨rfl,rfl⟩ := G.disj e f s t hs0 hs1 he
    rfl
  choose r hr using hd
  let f := u ∘ r
  have val (z) : f (d z) = u z := factor (hr _)
  have hc : Continuous f := by
    refine continuous_iff_isClosed.mpr fun S hs => G.closed _ fun e => ?_
    have he : G.arc e ⁻¹' (f ⁻¹' S) = q e ⁻¹' S := by
      ext t
      change f (d (.inr (e,t))) ∈ S ↔ u (.inr (e,t)) ∈ S
      rw [val]
    rw [he]
    exact hs.preimage (q e).continuous
  exact ⟨⟨f,hc⟩,fun i => val (.inl i),fun e t => val (.inr (e,t))⟩
theorem homeo (H : WeakGraph a b Y) :
    ∃ f : X ≃ₜ Y, (∀ i, f (G.pt i) = H.pt i) ∧ ∀ e t, f (G.arc e t) = H.arc e t := by
  obtain ⟨f,p,q⟩ := G.glue H.pt H.arc H.zero H.one
  obtain ⟨g,p',q'⟩ := H.glue G.pt G.arc G.zero G.one
  have l : Function.LeftInverse g f := by
    intro x
    rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · rw [p,p']
    · rw [q,q']
  have r : Function.RightInverse g f := by
    intro y
    rcases H.cover y with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · rw [p',p]
    · rw [q',q]
  exact ⟨⟨⟨f,g,l,r⟩,f.continuous,g.continuous⟩,p,q⟩
end WeakGraph
end WhiteheadDirect
namespace WhiteheadDirect.EdgeMap
open Set Topology
open scoped unitInterval
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
theorem graph_closed (A : Set (graph X)) (h : ∀ e, IsClosed (path e ⁻¹' A)) : IsClosed A := by
  let B : Set X := Subtype.val '' A
  have hc : IsClosed B := by
    refine CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (subset_univ B) ?_
    intro n hn e
    by_cases h1 : n = 1
    · subst n
      right
      rw [← path_range,← image_preimage_eq_inter_range]
      have eq : ((CyclicTowers.Topology.incl (graph X)).comp (path e)) ⁻¹' B = path e ⁻¹' A := by
        ext t
        change (path e t).val ∈ B ↔ path e t ∈ A
        exact ⟨fun ⟨y,hy,he⟩ => Set.mem_of_eq_of_mem (show path e t = y from (Subtype.ext he).symm) hy,
          fun ht => ⟨_,ht,rfl⟩⟩
      rw [eq]
      exact ((h e).isCompact.image (ContinuousMap.continuous _)).isClosed
    · left
      have ht : (2 : ℕ∞) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      exact Disjoint.mono_left (image_subset_iff.mpr fun y _ => y.property)
        (RelCWComplex.disjoint_skeletonLT_openCell (j := e) ht)
  simpa only [B,preimage_image_eq _ Subtype.val_injective] using hc.preimage
    (continuous_subtype_val (p := fun x => x ∈ graph X))
theorem point_injective : Function.Injective (point (X := X)) := by
  intro v w he
  have mem (i : vertex X) : (point i).val ∈ RelCWComplex.openCell (C := (univ : Set X)) 0 i :=
    RelCWComplex.map_zero_mem_openCell (C := (univ : Set X)) 0 i
  have eq := RelCWComplex.eq_of_not_disjoint_openCell
    (C := (univ : Set X)) (Set.not_disjoint_iff.mpr
      ⟨(point v).val,mem v,Set.mem_of_eq_of_mem (congrArg Subtype.val he) (mem w)⟩)
  exact eq_of_heq (Sigma.mk.inj eq).2
def weakGraph (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] :
    WeakGraph (left (X := X)) (right (X := X)) (graph X) where
  pt := point
  arc := path
  zero := path_zero
  one := path_one
  pinj := point_injective
  away := path_meets_point
  disj e f s t hs ht := path_meets_path e f s t (not_or.mpr ⟨hs,ht⟩)
  cover := cover
  closed := graph_closed
end WhiteheadDirect.EdgeMap
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
variable {X J : Type*} [Fintype J]
def Nerve (V : J → Set X) : Set (J → ℝ) :=
  {y | (∀ j, 0 ≤ y j) ∧ (∑ j, y j) = 1 ∧ ∃ x : X, ∀ j, y j ≠ 0 → x ∈ V j}
namespace Nerve
variable (V : J → Set X)
def star (j : J) : Set (Nerve V) := {y | 0 < y.val j}
theorem opened (i : J) : IsOpen (star V i) :=
  isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)
theorem cover (y : Nerve V) : ∃ i, y ∈ star V i := by
  by_contra hn
  have h (i : J) : y.val i = 0 := le_antisymm
    (not_lt.mp fun hi => hn ⟨i,hi⟩) (y.property.1 i)
  have he := y.property.2.1
  simp [h] at he
theorem mem_star_iff (i : J) (y : Nerve V) : y ∈ star V i ↔ y.val i ≠ 0 :=
  ⟨fun h => ne_of_gt h,fun h => lt_of_le_of_ne (y.property.1 i) (Ne.symm h)⟩
theorem overlap_witness (i j : J) (h : (star V i ∩ star V j).Nonempty) :
    (V i ∩ V j).Nonempty := by
  obtain ⟨y,hi,hj⟩ := h
  obtain ⟨x,hx⟩ := y.property.2.2
  exact ⟨x,hx i ((mem_star_iff _ _ _).mp hi),hx j ((mem_star_iff _ _ _).mp hj)⟩
variable {V} {Y : Type*} [TopologicalSpace Y]
def blend (t : I) (a b : J → ℝ) (i : J) := (1 - (t : ℝ)) * a i + (t : ℝ) * b i
omit [Fintype J] in
theorem blend_continuous {t : Y → I} {a b : Y → J → ℝ}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun y => blend (t y) (a y) (b y)) := by
  refine continuous_pi fun i => ?_
  have h := continuous_subtype_val.comp ht
  exact ((continuous_const.sub h).mul ((continuous_apply i).comp ha)).add
    (h.mul ((continuous_apply i).comp hb))
theorem blend_mem (t : I) (a b : Nerve V)
    (h : ∃ x, ∀ j, a.val j ≠ 0 ∨ b.val j ≠ 0 → x ∈ V j) :
    blend t a.val b.val ∈ Nerve V := by
  obtain ⟨x,hx⟩ := h
  refine ⟨fun j => add_nonneg
    (mul_nonneg (sub_nonneg.mpr t.property.2) (a.property.1 j))
    (mul_nonneg t.property.1 (b.property.1 j)),?_,x,?_⟩
  · simp only [blend,Finset.sum_add_distrib,← Finset.mul_sum,a.property.2.1,b.property.2.1]
    ring
  · intro j hj
    apply hx
    by_contra h
    push Not at h
    exact hj (by simp [blend,h.1,h.2])
theorem homotopic (f g : C(Y,Nerve V))
    (h : ∀ y, ∃ x, ∀ j, (f y).val j ≠ 0 ∨ (g y).val j ≠ 0 → x ∈ V j) :
    f.Homotopic g := by
  refine ⟨{
    toFun := fun p => ⟨_,blend_mem p.1 (f p.2) (g p.2) (h p.2)⟩
    continuous_toFun := (blend_continuous continuous_fst
      (continuous_subtype_val.comp (f.continuous.comp continuous_snd))
      (continuous_subtype_val.comp (g.continuous.comp continuous_snd))).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro y
    exact Subtype.ext (funext fun j => by simp [blend])
  · intro y
    exact Subtype.ext (funext fun j => by simp [blend])
omit [Fintype J] in
private theorem blend_pos (t : I) (a b : J → ℝ) (i : J) (ha : 0 < a i) (hb : 0 < b i) :
    0 < blend t a b i := by
  rcases t.property.2.lt_or_eq with ht|ht
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht) ha) (mul_nonneg t.property.1 hb.le)
  · simpa only [blend,ht,sub_self,zero_mul,one_mul,zero_add] using hb
variable (V)
theorem pair_contractible (i j : J) (h : (V i ∩ V j).Nonempty) :
    ContractibleSpace ↥(star V i ∩ star V j) := by
  classical
  obtain ⟨x,hi,hj⟩ := h
  let c : J → ℝ := fun k => (if i = k then 1 / 2 else 0) + (if j = k then 1 / 2 else 0)
  have hc : ∀ k, c k ≠ 0 → i = k ∨ j = k := by
    intro k hk
    by_contra hn
    obtain ⟨ha,hb⟩ := not_or.mp hn
    exact hk (by simp [c,ha,hb])
  have ci : 0 < c i := by simp only [c,ite_true]; split <;> norm_num
  have cj : 0 < c j := by simp only [c,ite_true]; split <;> norm_num
  have mem : c ∈ Nerve V := by
    refine ⟨?_,?_,x,?_⟩
    · intro k
      unfold c
      split_ifs <;> norm_num
    · simp [c,Finset.sum_add_distrib]
      norm_num
    · intro k hk
      rcases hc k hk with rfl|rfl
      · exact hi
      · exact hj
  let D := star V i ∩ star V j
  let z : D := ⟨⟨c,mem⟩,ci,cj⟩
  have share (y : D) : ∃ w, ∀ k, y.val.val k ≠ 0 ∨ c k ≠ 0 → w ∈ V k := by
    obtain ⟨w,hw⟩ := y.val.property.2.2
    refine ⟨w,fun k h => hw k (h.elim id fun hk => ?_)⟩
    rcases hc k hk with rfl|rfl
    · exact ne_of_gt y.property.1
    · exact ne_of_gt y.property.2
  let g (p : I × D) : D :=
    ⟨⟨_,blend_mem p.1 p.2.val z.val (share p.2)⟩,
      blend_pos p.1 p.2.val.val c i p.2.property.1 ci,
      blend_pos p.1 p.2.val.val c j p.2.property.2 cj⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨z,⟨{
    toFun := g
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · exact ((blend_continuous continuous_fst
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const).subtype_mk _).subtype_mk _
  · intro y
    exact Subtype.ext (Subtype.ext (funext fun k => by simp [g,blend]))
  · intro y
    exact Subtype.ext (Subtype.ext (funext fun k => by simp [g,z,blend]))
theorem star_contractible (i : J) (h : (V i).Nonempty) : ContractibleSpace (star V i) := by
  exact (congrArg (fun S : Set (Nerve V) => ContractibleSpace S) (inter_self (star V i))).mp
    (pair_contractible V i i (by rwa [inter_self]))
theorem overlap (i j : J) (h : (star V i ∩ star V j).Nonempty) :
    IsPathConnected (star V i ∩ star V j) := by
  let := pair_contractible V i j (overlap_witness V i j h)
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
end Nerve
end WhiteheadDirect
namespace WhiteheadDirect.Nerve
open Set
variable {X Y : Type*} {I B : Type} [LinearOrder B] (V : I → Set X) (U : B → Set Y) (φ : I → B)
abbrev Edge := {e : I × I // φ e.1 < φ e.2 ∧ (V e.1 ∩ V e.2).Nonempty}
abbrev Face := {a : I × I × I // φ a.1 < φ a.2.1 ∧ φ a.2.1 < φ a.2.2 ∧
  (V a.1 ∩ V a.2.1 ∩ V a.2.2).Nonempty}
structure Coloring : Prop where
  distinct : ∀ i j x, x ∈ V i → x ∈ V j → φ i = φ j → i = j
  refines : ∀ x, ∃ y, ∀ i, x ∈ V i → y ∈ U (φ i)
variable {V U φ}
namespace Face
variable (a : Face V φ)
def ab : Edge V φ :=
  ⟨(a.val.1,a.val.2.1),a.property.1,by
    obtain ⟨x,h,_⟩ := a.property.2.2
    exact ⟨x,h⟩⟩
def bc : Edge V φ :=
  ⟨(a.val.2.1,a.val.2.2),a.property.2.1,by
    obtain ⟨x,⟨_,h⟩,k⟩ := a.property.2.2
    exact ⟨x,h,k⟩⟩
def ac : Edge V φ :=
  ⟨(a.val.1,a.val.2.2),a.property.1.trans a.property.2.1,by
    obtain ⟨x,⟨h,_⟩,k⟩ := a.property.2.2
    exact ⟨x,h,k⟩⟩
end Face
namespace Coloring
variable (C : Coloring V U φ)
def edge (e : Edge V φ) : Edge U id :=
  ⟨(φ e.val.1,φ e.val.2),e.property.1,by
    obtain ⟨x,h,k⟩ := e.property.2
    obtain ⟨y,hy⟩ := C.refines x
    exact ⟨y,hy _ h,hy _ k⟩⟩
def face (a : Face V φ) : Face U id :=
  ⟨(φ a.val.1,φ a.val.2.1,φ a.val.2.2),a.property.1,a.property.2.1,by
    obtain ⟨x,⟨h,k⟩,l⟩ := a.property.2.2
    obtain ⟨y,hy⟩ := C.refines x
    exact ⟨y,⟨hy _ h,hy _ k⟩,hy _ l⟩⟩
abbrev L := ↥(Set.range C.edge)
abbrev J := ↥(Set.range C.face)
def name (e : Edge V φ) : C.L := ⟨C.edge e,e,rfl⟩
def image (a : Face V φ) : C.J := ⟨C.face a,a,rfl⟩
theorem name_onto : Function.Surjective C.name := by
  rintro ⟨_,e,rfl⟩
  exact ⟨e,rfl⟩
theorem image_onto : Function.Surjective C.image := by
  rintro ⟨_,a,rfl⟩
  exact ⟨a,rfl⟩
@[simp] theorem edge_ab (a : Face V φ) : C.edge a.ab = (C.face a).ab := rfl
@[simp] theorem edge_bc (a : Face V φ) : C.edge a.bc = (C.face a).bc := rfl
@[simp] theorem edge_ac (a : Face V φ) : C.edge a.ac = (C.face a).ac := rfl
end Coloring
end WhiteheadDirect.Nerve
namespace WhiteheadDirect.Nerve.Coloring
variable {X Y : Type*} {I B : Type} [LinearOrder B] {V : I → Set X} {U : B → Set Y} {φ : I → B} (C : Coloring V U φ)
def ab (j : C.J) : C.L :=
  ⟨j.val.ab,by obtain ⟨a,ha⟩ := j.property; exact ⟨a.ab,by rw [C.edge_ab,ha]⟩⟩
def bc (j : C.J) : C.L :=
  ⟨j.val.bc,by obtain ⟨a,ha⟩ := j.property; exact ⟨a.bc,by rw [C.edge_bc,ha]⟩⟩
def ac (j : C.J) : C.L :=
  ⟨j.val.ac,by obtain ⟨a,ha⟩ := j.property; exact ⟨a.ac,by rw [C.edge_ac,ha]⟩⟩
def start : C.J × Fin 3 → C.L × Bool
  | (j,0) => (C.ab j,true)
  | (j,1) => (C.bc j,true)
  | (j,2) => (C.ac j,false)
def word (j : C.J) : List (C.J × Fin 3) := [(j,2),(j,1),(j,0)]
theorem word_nodup (j : C.J) : (C.word j).Nodup := by simp [word]
def cycle : WordCycle C.word Prod.fst := by
  refine WordCycle.build C.word Prod.fst ?_ C.word_nodup (by simp [word])
  rintro j ⟨k,p⟩
  fin_cases p <;> simp [word]
theorem next_ab (j : C.J) : C.cycle.next (j,0) = (j,1) :=
  C.cycle.order j (j,0) [(j,2),(j,1)] [] rfl
theorem next_bc (j : C.J) : C.cycle.next (j,1) = (j,2) :=
  C.cycle.order j (j,1) [(j,2)] [(j,0)] rfl
theorem next_ca (j : C.J) : C.cycle.next (j,2) = (j,0) :=
  C.cycle.order j (j,2) [] [(j,1),(j,0)] rfl
variable [Finite I]
def k (j : C.J) := Nat.card {a : Face V φ // C.image a = j}
theorem pos (j : C.J) : 0 < C.k j := by
  obtain ⟨a,ha⟩ := C.image_onto j
  let : Nonempty {a : Face V φ // C.image a = j} := ⟨⟨a,ha⟩⟩
  exact Nat.card_pos
def copies (j : C.J) : Fin (C.k j) ≃ {a : Face V φ // C.image a = j} :=
  (Finite.equivFin _).symm
def faces : (Σ j : C.J, Fin (C.k j)) ≃ Face V φ :=
  (Equiv.sigmaCongrRight C.copies).trans (Equiv.sigmaFiberEquiv C.image)
theorem faces_image (j : C.J) (k : Fin (C.k j)) : C.image (C.faces ⟨j,k⟩) = j :=
  (C.copies j k).property
def atCopy (j : C.J) (t : ℕ) : Face V φ :=
  C.faces ⟨j,if h : t < C.k j then ⟨t,h⟩ else ⟨0,C.pos j⟩⟩
theorem atCopy_image (j : C.J) (t : ℕ) : C.image (C.atCopy j t) = j :=
  C.faces_image j _
theorem atCopy_eq (j : C.J) (k : Fin (C.k j)) :
    C.atCopy j k.val = C.faces ⟨j,k⟩ := by
  rw [atCopy,dif_pos k.isLt]
def ends : C.J × Fin 3 → ℕ → Edge V φ × Bool
  | (j,0),t => ((C.atCopy j t).ab,true)
  | (j,1),t => ((C.atCopy j t).bc,true)
  | (j,2),t => ((C.atCopy j t).ac,false)
def plan : Plan I (Edge V φ) C.L C.J (C.J × Fin 3) (Face V φ) where
  vertex a := if a.2 then a.1.val.1 else a.1.val.2
  label a := (C.name a.1,a.2)
  start := C.start
  ends := C.ends
  owner := Prod.fst
  k := C.k
  face := C.faces
  w := C.word
  cycle := C.cycle
  nodup := C.word_nodup
  pos := C.pos
  consistent _ _ := rfl
  reads := by
    rintro ⟨j,p⟩ t _
    have eq := C.atCopy_image j t
    fin_cases p
    · exact Prod.ext (congrArg C.ab eq) rfl
    · exact Prod.ext (congrArg C.bc eq) rfl
    · exact Prod.ext (congrArg C.ac eq) rfl
  joins := by
    rintro ⟨j,p⟩ t _
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by omega) with rfl|rfl|rfl
    · rw [C.next_ab]; rfl
    · rw [C.next_bc]; rfl
    · rw [C.next_ca]; rfl
  onto := C.name_onto
@[simp] theorem plan_ab (j : C.J) (k : Fin (C.plan.k j)) :
    C.plan.ends (j,0) k.val = ((C.plan.face ⟨j,k⟩).ab,true) := by
  exact congrArg (fun a : Face V φ => (a.ab,true)) (C.atCopy_eq j k)
@[simp] theorem plan_bc (j : C.J) (k : Fin (C.plan.k j)) :
    C.plan.ends (j,1) k.val = ((C.plan.face ⟨j,k⟩).bc,true) := by
  exact congrArg (fun a : Face V φ => (a.bc,true)) (C.atCopy_eq j k)
@[simp] theorem plan_ca (j : C.J) (k : Fin (C.plan.k j)) :
    C.plan.ends (j,2) k.val = ((C.plan.face ⟨j,k⟩).ac,false) := by
  exact congrArg (fun a : Face V φ => (a.ac,false)) (C.atCopy_eq j k)
@[simp] theorem plan_face_image (j : C.J) (k : Fin (C.plan.k j)) :
    C.image (C.plan.face ⟨j,k⟩) = j := C.faces_image j k
end WhiteheadDirect.Nerve.Coloring
namespace WhiteheadDirect.Nerve
open Set
variable {X Y : Type*} {I B : Type} [LinearOrder B]
def relation (U : B → Set Y) (j : Face U id) : FreeGroup (Edge U id) :=
  (FreeGroup.of j.ac)⁻¹ * (FreeGroup.of j.bc * FreeGroup.of j.ab)
namespace Coloring
variable [Finite I] {V : I → Set X} {U : B → Set Y} {φ : I → B} (C : Coloring V U φ)
theorem read (j : C.J) :
    FreeGroup.map (Subtype.val : C.L → Edge U id) (C.plan.relator j) = relation U j.val := by
  change FreeGroup.map _ ((FreeGroup.of (C.ac j))⁻¹ *
    (FreeGroup.of (C.bc j) * (FreeGroup.of (C.ab j) * 1))) = _
  rw [mul_one,map_mul,map_mul,map_inv,FreeGroup.map.of,FreeGroup.map.of,FreeGroup.map.of]
  rfl
theorem ambient (amb : Ambient.{u} (relation U)) : Ambient.{u} C.plan.relator := by
  let F := (Set.finite_range C.face).toFinset
  let L' := (Set.finite_range C.edge).toFinset
  let e : C.J ≃ ↥F := Equiv.subtypeEquivRight (by intro j; simp [F])
  let a : C.L ≃ ↥L' := Equiv.subtypeEquivRight (by intro l; simp [L'])
  exact amb.on_indices F L' e a C.read
end Coloring
end WhiteheadDirect.Nerve
namespace WhiteheadDirect.Nerve.Coloring
open Set Topology OAI.EilenbergGanea.CWCover
open scoped unitInterval
variable {X Y Z : Type*} [TopologicalSpace Z] {A B : Type} [Finite A] [LinearOrder B] {V : A → Set X} {U : B → Set Y} {φ : A → B} (C : Coloring V U φ)
theorem descend (S : C.plan.Space.{u})
    (points : ∀ i, S.f (S.A.base (S.G.point i)).val = S.B.pt.val)
    (H : C(S.A.stage.carrier,Z)) (z : Z)
    (p : C.L → C(I,Z)) (d : C.J → C(Disk 2,Z))
    (Hp : ∀ i, H (S.A.base (S.G.point i)).val = z)
    (He : ∀ e t, H (S.A.base (S.G.path e t)).val = p (C.name e) t)
    (Hd : ∀ a t, H (S.A.disks.chart a t) = d (C.image a) t) :
    ∃ r : C(S.B.stage.carrier,Z), ∀ x, H x = r (S.f x) := by
  have ends (l : C.L) : p l 0 = z ∧ p l 1 = z := by
    obtain ⟨e,rfl⟩ := C.name_onto l
    rw [← He,← He,S.G.zero,S.G.one,Hp,Hp]
    exact ⟨rfl,rfl⟩
  let paths (l : C.L) : Path z z := ⟨p l,(ends l).1,(ends l).2⟩
  obtain ⟨g,gz,ge⟩ := S.B.b.glue z paths
  have lower (x : S.A.disks.lower) :
      ∃ y : S.B.disks.lower, S.f x.val = y.val ∧ H x.val = g y := by
    obtain ⟨v,rfl⟩ := S.A.base.surjective x
    rcases S.G.cover v with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · exact ⟨S.B.pt,points i,(Hp i).trans gz.symm⟩
    · exact ⟨S.B.b.edge (C.name e) t,S.edge (e,true) t,(He e t).trans (ge _ t).symm⟩
  have disk (a : Face V φ) (t : Disk 2) :
      S.f (S.A.disks.chart a t) = S.B.disks.chart (C.image a) t := by
    obtain ⟨⟨j,k⟩,rfl⟩ := C.plan.face.surjective a
    rw [S.disk,C.plan_face_image]
  have rim (j : C.J) (t : Disk 2) (ht : ‖t.val‖ = 1) :
      d j t = g ⟨S.B.disks.chart j t,S.B.disks.boundary j t ht⟩ := by
    obtain ⟨a,rfl⟩ := C.image_onto j
    obtain ⟨y,hy,hg⟩ := lower ⟨S.A.disks.chart a t,S.A.disks.boundary a t ht⟩
    exact (Hd a t).symm.trans (hg.trans
      (congrArg g (Subtype.ext (hy.symm.trans (disk a t)))))
  obtain ⟨r,rl,rd⟩ := Cells.glue S.B.disks g d rim
  refine ⟨r,fun x => ?_⟩
  obtain ⟨v|⟨a,t⟩,rfl⟩ := S.A.disks.quotient.surjective x
  · obtain ⟨y,hy,hg⟩ := lower v
    exact hg.trans ((rl y).symm.trans (congrArg r hy.symm))
  · exact (Hd a t).trans ((rd (C.image a) t).symm.trans (congrArg r (disk a t).symm))
end WhiteheadDirect.Nerve.Coloring
namespace WhiteheadDirect.Triangle.Coordinates
open Set
def height (s : ℝ) := min (3 * s) (min 1 (3 - 3 * s))
def rad (s t : ℝ) := (1 - t) * height s
def skew (s : ℝ) := max (-(1/3)) (min (2 * s - 1) (1/3))
def transverse (r s : ℝ) := s + r * skew s
theorem transverse_strict {r : ℝ} (hr : 0 ≤ r) : StrictMono (transverse r) := by
  intro s t h
  have hs : skew s ≤ skew t :=
    max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  exact add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left hs hr)
theorem at_left {r : ℝ} (hr : r ≤ 1) : transverse r (r / 3) = 0 := by
  unfold transverse skew
  rw [max_eq_left (le_trans (min_le_left _ _) (by linarith))]
  ring
theorem at_right {r : ℝ} (hr : r ≤ 1) : transverse r (1 - r / 3) = 1 := by
  unfold transverse skew
  rw [min_eq_right (by linarith),max_eq_right (by norm_num)]
  ring
theorem height_bounds (s : ℝ) :
    height s ≤ 3 * s ∧ height s ≤ 1 ∧ height s ≤ 3 - 3 * s := by
  unfold height
  exact ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩
theorem rad_bounds {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ rad s t ∧ rad s t ≤ height s := by
  have hh : 0 ≤ height s :=
    le_min (by linarith [hs.1]) (le_min zero_le_one (by linarith [hs.2]))
  exact ⟨mul_nonneg (sub_nonneg.mpr ht.2) hh,
    mul_le_of_le_one_left hh (sub_le_self 1 ht.1)⟩
theorem bounds {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ rad s t ∧ rad s t ≤ 1 ∧
      0 ≤ transverse (rad s t) s ∧ transverse (rad s t) s ≤ 1 := by
  obtain ⟨hr,hh⟩ := rad_bounds hs ht
  obtain ⟨ha,hb,hc⟩ := height_bounds s
  have hu := hh.trans hb
  have h := (transverse_strict hr).monotone
  exact ⟨hr,hu,(at_left hu).symm.trans_le (h (by linarith)),
    (h (show s ≤ 1 - rad s t / 3 by linarith)).trans_eq (at_right hu)⟩
theorem inside {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < rad s t ∧ rad s t < 1 ∧
      0 < transverse (rad s t) s ∧ transverse (rad s t) s < 1 := by
  have hh : 0 < height s :=
    lt_min (by linarith [hs.1]) (lt_min zero_lt_one (by linarith [hs.2]))
  have hr : 0 < rad s t := mul_pos (sub_pos.mpr ht.2) hh
  have hw : rad s t < height s := mul_lt_of_lt_one_left hh (sub_lt_self 1 ht.1)
  obtain ⟨ha,hb,hc⟩ := height_bounds s
  have hu := hw.trans_le hb
  have h := transverse_strict hr.le
  exact ⟨hr,hu,(at_left hu.le).symm.trans_lt (h (by linarith)),
    (h (show s < 1 - rad s t / 3 by linarith)).trans_eq (at_right hu.le)⟩
theorem recover {s t u v : ℝ} (hr : 0 < rad s t)
    (er : rad s t = rad u v) (eq : transverse (rad s t) s = transverse (rad u v) u) :
    s = u ∧ t = v := by
  rw [← er] at eq
  obtain rfl := (transverse_strict hr.le).injective eq
  have hn : height s ≠ 0 := fun h => hr.ne' (by simp [rad,h])
  have h : 1 - t = 1 - v := mul_right_cancel₀ hn er
  exact ⟨rfl,by linarith⟩
theorem hits {r q : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, rad s t = r ∧ transverse r s = q := by
  have hc : Continuous (transverse r) := by unfold transverse skew; fun_prop
  have he : q ∈ Icc (transverse r (r / 3)) (transverse r (1 - r / 3)) := by
    rwa [at_left hu,at_right hu]
  obtain ⟨s,⟨hs,hs'⟩,eq⟩ := intermediate_value_Icc (by linarith : r / 3 ≤ 1 - r / 3)
    hc.continuousOn he
  have hh : r ≤ height s := le_min (by linarith) (le_min hu (by linarith))
  have hp := hr.trans_le hh
  refine ⟨s,⟨by linarith,by linarith⟩,1 - r / height s,
    ⟨sub_nonneg.mpr ((div_le_one₀ hp).mpr hh),sub_le_self 1 (div_nonneg hr.le hp.le)⟩,?_,eq⟩
  rw [rad,sub_sub_cancel,div_mul_cancel₀ _ hp.ne']
end WhiteheadDirect.Triangle.Coordinates
namespace WhiteheadDirect.Triangle
open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
open Rose Coordinates
def radius : C(Disk 2,ℝ) :=
  ⟨fun z => rad (U z) (Vt z),by
    have hu := continuous_subtype_val.comp continuous_U
    have hv := continuous_subtype_val.comp continuous_Vt
    unfold rad height
    fun_prop⟩
def ratio : C(Disk 2,ℝ) :=
  ⟨fun z => transverse (radius z) (U z),by
    have hu := continuous_subtype_val.comp continuous_U
    unfold transverse skew
    fun_prop⟩
def b : C(Disk 2,ℝ) :=
  ⟨fun z => radius z * (1 - ratio z),radius.continuous.mul (continuous_const.sub ratio.continuous)⟩
def c : C(Disk 2,ℝ) :=
  ⟨fun z => radius z * ratio z,radius.continuous.mul ratio.continuous⟩
private theorem sum_eq (z : Disk 2) : b z + c z = radius z := by
  change radius z * (1 - ratio z) + radius z * ratio z = radius z
  ring
private theorem radial (s t : I) : radius (square s t) = rad s t := by
  change rad (U (square s t)) (Vt (square s t)) = _
  rw [Pause.horizontal,Pause.vertical]
private theorem ratio_eq (s t : I) : ratio (square s t) = transverse (rad s t) s := by
  change transverse (radius (square s t)) (U (square s t)) = _
  rw [radial,Pause.horizontal]
theorem nonneg (z : Disk 2) : 0 ≤ b z ∧ 0 ≤ c z ∧ b z + c z ≤ 1 := by
  obtain ⟨hr,hu,hq,hq'⟩ := bounds (U z).property (Vt z).property
  exact ⟨mul_nonneg hr (sub_nonneg.mpr hq'),mul_nonneg hr hq,(sum_eq z).trans_le hu⟩
theorem sides (s t : I) (h : s = 0 ∨ s = 1 ∨ t = 1) :
    b (square s t) = 0 ∧ c (square s t) = 0 := by
  have hr : radius (square s t) = 0 := by
    rw [radial]
    rcases h with rfl|rfl|rfl <;> norm_num [rad,height]
  simp [b,c,hr]
theorem ab (s t : I) (h : (s : ℝ) * 3 = (t : ℝ)) :
    b (square s 0) = (t : ℝ) ∧ c (square s 0) = 0 := by
  have hr : rad s 0 = t := by
    rw [rad,height,sub_zero,one_mul,
      min_eq_left (le_min (by linarith [t.2.2]) (by linarith [t.2.2]))]
    linarith
  have hq : transverse t s = 0 := by
    rw [show (s : ℝ) = t / 3 by linarith]
    exact at_left t.2.2
  simp [b,c,radial,ratio_eq,hr,hq]
theorem bc (s t : I) (h : (s : ℝ) * 3 = 1 + (t : ℝ)) :
    b (square s 0) = 1 - (t : ℝ) ∧ c (square s 0) = (t : ℝ) := by
  have hr : rad s 0 = 1 := by
    rw [rad,height,sub_zero,one_mul,
      min_eq_left (by linarith [t.2.2] : 1 ≤ 3 - 3 * (s : ℝ)),
      min_eq_right (by linarith [t.2.1])]
  have hq : transverse 1 s = t := by
    rw [transverse,skew,min_eq_left (by linarith [t.2.2]),max_eq_right (by linarith [t.2.1])]
    linarith
  simp [b,c,radial,ratio_eq,hr,hq]
theorem ca (s t : I) (h : (s : ℝ) * 3 = 2 + (t : ℝ)) :
    b (square s 0) = 0 ∧ c (square s 0) = 1 - (t : ℝ) := by
  have hr : rad s 0 = 1 - (t : ℝ) := by
    rw [rad,height,sub_zero,one_mul,
      min_eq_right (by linarith [t.2.1] : 3 - 3 * (s : ℝ) ≤ 1),
      min_eq_right (by linarith [t.2.1])]
    linarith
  have hq : transverse (1 - (t : ℝ)) s = 1 := by
    rw [show (s : ℝ) = 1 - (1 - (t : ℝ)) / 3 by linarith]
    exact at_right (sub_le_self 1 t.2.1)
  simp [b,c,radial,ratio_eq,hr,hq]
private theorem bottom_boundary (s : I) :
    b (square s 0) = 0 ∨ c (square s 0) = 0 ∨ b (square s 0) + c (square s 0) = 1 := by
  rcases le_total ((s : ℝ) * 3) 1 with h|h
  · let t : I := ⟨s * (3 : ℝ),by linarith [s.2.1],h⟩
    exact .inr (.inl (ab s t rfl).2)
  rcases le_total ((s : ℝ) * 3) 2 with k|k
  · let t : I := ⟨(s : ℝ) * 3 - 1,by constructor <;> linarith⟩
    obtain ⟨hb,hc⟩ := bc s t (by dsimp [t]; ring)
    exact .inr (.inr (by rw [hb,hc,sub_add_cancel]))
  · let t : I := ⟨(s : ℝ) * 3 - 2,by constructor <;> linarith [s.2.2]⟩
    exact .inl (ca s t (by dsimp [t]; ring)).1
theorem interior (z : Disk 2) :
    ‖z.val‖ < 1 ↔ 0 < b z ∧ 0 < c z ∧ b z + c z < 1 := by
  constructor
  · intro hz
    have off (h : U z = 0 ∨ U z = 1 ∨ Vt z = 1 ∨ Vt z = 0) : False := by
      have hh := rimSlide_mem (U z) (Vt z) h
      rw [square_uv,mem_sphere,dist_zero_right] at hh
      exact hz.ne hh
    have hs : (U z : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.mpr (fun h => off (.inl h)),
       unitInterval.lt_one_iff_ne_one.mpr (fun h => off (.inr (.inl h)))⟩
    have ht : (Vt z : ℝ) ∈ Ioo (0 : ℝ) 1 :=
      ⟨unitInterval.pos_iff_ne_zero.mpr (fun h => off (.inr (.inr (.inr h)))),
       unitInterval.lt_one_iff_ne_one.mpr (fun h => off (.inr (.inr (.inl h))))⟩
    obtain ⟨hr,hu,hq,hq'⟩ := inside hs ht
    exact ⟨mul_pos hr (sub_pos.mpr hq'),mul_pos hr hq,(sum_eq z).trans_lt hu⟩
  · rintro ⟨hb,hc,hs⟩
    apply lt_of_le_of_ne (Attachment.disk_norm_le z)
    intro he
    rcases boundary_square z he with hv|hsides
    · have h := bottom_boundary (U z)
      rw [← hv,square_uv] at h
      exact h.elim hb.ne' (fun h => h.elim hc.ne' hs.ne)
    · have h := (sides (U z) (Vt z) hsides).1
      rw [square_uv] at h
      exact hb.ne' h
theorem inj {z w : Disk 2} (hz : ‖z.val‖ < 1) (hb : b z = b w) (hc : c z = c w) : z = w := by
  obtain ⟨h₁,h₂,_⟩ := (interior z).mp hz
  have hr : radius z = radius w := by rw [← sum_eq,← sum_eq,hb,hc]
  have hp : 0 < radius z := (add_pos h₁ h₂).trans_eq (sum_eq z)
  have he : ratio z = ratio w := by
    change radius z * ratio z = radius w * ratio w at hc
    rw [← hr] at hc
    exact mul_left_cancel₀ hp.ne' hc
  obtain ⟨hu,hv⟩ := recover (s := (U z : ℝ)) (t := (Vt z : ℝ)) (u := (U w : ℝ))
    (v := (Vt w : ℝ)) hp hr he
  exact (square_uv z).symm.trans ((congrArg₂ square (Subtype.ext hu) (Subtype.ext hv)).trans
    (square_uv w))
theorem onto (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ 1) :
    ∃ z, b z = x ∧ c z = y := by
  rcases (add_nonneg hx hy).eq_or_lt with h|h
  · obtain ⟨hb,hc⟩ := sides 0 0 (.inl rfl)
    exact ⟨square 0 0,hb.trans (by linarith),hc.trans (by linarith)⟩
  have hq : y / (x + y) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy h.le,(div_le_one₀ h).mpr (by linarith)⟩
  obtain ⟨s,hs',t,ht,hr,he⟩ := hits h hs hq
  let z := square ⟨s,hs'⟩ ⟨t,ht⟩
  have hr' : radius z = x + y := (radial _ _).trans hr
  have he' : ratio z = y / (x + y) :=
    (ratio_eq ⟨s,hs'⟩ ⟨t,ht⟩).trans ((congrArg (fun r => transverse r s) hr).trans he)
  have hc : c z = y := by
    change radius z * ratio z = y
    rw [hr',he',mul_div_cancel₀ _ h.ne']
  exact ⟨z,by linarith [sum_eq z],hc⟩
end WhiteheadDirect.Triangle
namespace WhiteheadDirect.Nerve
open Set Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval Classical
variable {X : Type*} {ι J : Type} [Fintype ι] [LinearOrder J] (V : ι → Set X) (ne : ∀ i, (V i).Nonempty)
def vertex (i : ι) : Nerve V := by
  refine ⟨fun k => if k = i then 1 else 0,?_,by simp,(ne i).choose,?_⟩
  · intro k
    by_cases h : k = i <;> simp [h]
  · intro k hk
    by_cases h : k = i
    · exact h.symm ▸ (ne i).choose_spec
    · exact (hk (if_neg h)).elim
theorem vertex_val [de : DecidableEq ι] (i k : ι) :
    (vertex V ne i).val k = if k = i then 1 else 0 := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) de
  rfl
variable {V} {φ : ι → J}
def line (e : Edge V φ) : C(I,Nerve V) := by
  let d (t : I) (k : ι) := (if k = e.val.1 then 1 - (t : ℝ) else 0) +
    (if k = e.val.2 then (t : ℝ) else 0)
  have mem (t : I) : d t ∈ Nerve V := by
    obtain ⟨x,hi,hj⟩ := e.property.2
    refine ⟨?_,?_,x,?_⟩
    · intro k
      exact add_nonneg (ite_nonneg (sub_nonneg.mpr t.2.2) le_rfl) (ite_nonneg t.2.1 le_rfl)
    · simp [d,Finset.sum_add_distrib]
    · intro k hk
      by_cases h : k = e.val.1
      · exact h.symm ▸ hi
      by_cases g : k = e.val.2
      · exact g.symm ▸ hj
      exact (hk (by simp [d,h,g])).elim
  refine ⟨fun t => ⟨d t,mem t⟩,Continuous.subtype_mk (continuous_pi fun k => ?_) _⟩
  unfold d
  split_ifs <;> fun_prop
theorem line_val [de : DecidableEq ι] (e : Edge V φ) (t : I) (k : ι) :
    (line e t).val k = (if k = e.val.1 then 1 - (t : ℝ) else 0) +
      (if k = e.val.2 then (t : ℝ) else 0) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) de
  rfl
def tri (a : Face V φ) : C(Disk 2,Nerve V) := by
  let d (z : Disk 2) (k : ι) := (if k = a.val.1 then 1 - Triangle.b z - Triangle.c z else 0) +
    (if k = a.val.2.1 then Triangle.b z else 0) +
    (if k = a.val.2.2 then Triangle.c z else 0)
  have mem (z : Disk 2) : d z ∈ Nerve V := by
    obtain ⟨x,⟨hi,hj⟩,hl⟩ := a.property.2.2
    obtain ⟨hb,hc,hbc⟩ := Triangle.nonneg z
    refine ⟨?_,?_,x,?_⟩
    · intro k
      have ha : 0 ≤ 1 - Triangle.b z - Triangle.c z := by linarith
      exact add_nonneg (add_nonneg (ite_nonneg ha le_rfl) (ite_nonneg hb le_rfl))
        (ite_nonneg hc le_rfl)
    · simp only [d,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      ring
    · intro k hk
      by_cases h : k = a.val.1
      · exact h.symm ▸ hi
      by_cases g : k = a.val.2.1
      · exact g.symm ▸ hj
      by_cases f : k = a.val.2.2
      · exact f.symm ▸ hl
      exact (hk (by simp [d,h,g,f])).elim
  refine ⟨fun z => ⟨d z,mem z⟩,Continuous.subtype_mk (continuous_pi fun k => ?_) _⟩
  unfold d
  split_ifs <;> fun_prop
theorem tri_val [de : DecidableEq ι] (a : Face V φ) (z : Disk 2) (k : ι) :
    (tri a z).val k = (if k = a.val.1 then 1 - Triangle.b z - Triangle.c z else 0) +
      (if k = a.val.2.1 then Triangle.b z else 0) +
      (if k = a.val.2.2 then Triangle.c z else 0) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) de
  rfl
theorem line_zero (e : Edge V φ) : line e 0 = vertex V ne e.val.1 := by
  apply Subtype.ext
  funext k
  simp [line_val,vertex_val]
theorem line_one (e : Edge V φ) : line e 1 = vertex V ne e.val.2 := by
  apply Subtype.ext
  funext k
  simp [line_val,vertex_val]
theorem tri_ab (a : Face V φ) (s t : I) (h : (s : ℝ) * 3 = (t : ℝ)) :
    tri a (Rose.square s 0) = line a.ab t := by
  obtain ⟨hb,hc⟩ := Triangle.ab s t h
  apply Subtype.ext
  funext k
  simp [tri_val,line_val,hb,hc,Face.ab]
theorem tri_bc (a : Face V φ) (s t : I) (h : (s : ℝ) * 3 = 1 + (t : ℝ)) :
    tri a (Rose.square s 0) = line a.bc t := by
  obtain ⟨hb,hc⟩ := Triangle.bc s t h
  apply Subtype.ext
  funext k
  simp [tri_val,line_val,hb,hc,Face.bc]
theorem tri_ca (a : Face V φ) (s t : I) (h : (s : ℝ) * 3 = 2 + (t : ℝ)) :
    tri a (Rose.square s 0) = line a.ac (σ t) := by
  obtain ⟨hb,hc⟩ := Triangle.ca s t h
  apply Subtype.ext
  funext k
  simp [tri_val,line_val,hb,hc,Face.ac]
end WhiteheadDirect.Nerve
namespace WhiteheadDirect.Nerve
open Set
open scoped unitInterval
variable {X Z : Type*} {J : Type} [Fintype J] [TopologicalSpace Z] (U : J → Set X) (ne : ∀ i, (U i).Nonempty)
private theorem vertexCollar (i : J) :
    ∃ r : C(Nerve U,Nerve U), (ContinuousMap.id _).Homotopic r ∧
      (∀ y : Nerve U, y.val i = 0 → r y = y) ∧
      ∀ y : Nerve U, 1 ≤ 2 * y.val i → r y = vertex U ne i := by
  classical
  let v := vertex U ne i
  let time (y : Nerve U) : I := ⟨min (2 * y.val i) 1,
    le_min (mul_nonneg (by norm_num) (y.property.1 _)) zero_le_one,min_le_right _ _⟩
  have ct : Continuous time := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).min
      continuous_const
  let val (y : Nerve U) := blend (time y) y.val v.val
  have support (y : Nerve U) (j : J) (hj : val y j ≠ 0) : y.val j ≠ 0 := by
    intro hy
    apply hj
    by_cases h : j = i
    · subst j
      simp [val,blend,time,hy]
    · simp [val,blend,v,vertex_val,h,hy]
  have mem (y : Nerve U) : val y ∈ Nerve U := by
    obtain ⟨x,hx⟩ := y.property.2.2
    refine ⟨fun j => add_nonneg
      (mul_nonneg (sub_nonneg.mpr (time y).property.2) (y.property.1 j))
      (mul_nonneg (time y).property.1 (v.property.1 j)),?_,x,
        fun j hj => hx j (support y j hj)⟩
    simp only [val,blend,Finset.sum_add_distrib,← Finset.mul_sum,y.property.2.1,v.property.2.1]
    ring
  let r : C(Nerve U,Nerve U) :=
    ⟨fun y => ⟨val y,mem y⟩,
      (blend_continuous ct continuous_subtype_val continuous_const).subtype_mk _⟩
  refine ⟨r,homotopic _ _ ?_,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := y.property.2.2
    exact ⟨x,fun j hj => hx j (hj.elim id (support y j))⟩
  · intro y hy
    exact Subtype.ext (funext fun j => by
      change val y j = y.val j
      simp [val,blend,time,hy])
  · intro y hy
    exact Subtype.ext (funext fun j => by
      change val y j = v.val j
      simp [val,blend,time,min_eq_right hy])
private theorem moveVertex (f : C(Nerve U,Z)) (i : J) (z : Z)
    (track : Joined (f (vertex U ne i)) z) :
    ∃ g : C(Nerve U,Z), f.Homotopic g ∧ g (vertex U ne i) = z ∧
      ∀ j, j ≠ i → g (vertex U ne j) = f (vertex U ne j) := by
  classical
  obtain ⟨p⟩ := track
  obtain ⟨r,hr,h0,h1⟩ := vertexCollar U ne i
  let time (y : Nerve U) : I := ⟨min 1 (max 0 (2 * y.val i - 1)),
    le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have ct : Continuous time := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.min (continuous_const.max
      ((continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).sub
        continuous_const))
  let step (u : I × Nerve U) := if 1 ≤ 2 * u.2.val i then p (u.1 * time u.2) else f (r u.2)
  have hc : Continuous step := by
    refine Continuous.if_le (p.continuous.comp (continuous_fst.mul (ct.comp continuous_snd)))
      (f.continuous.comp (r.continuous.comp continuous_snd)) continuous_const
      (continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)))
      ?_
    intro u hu
    change 1 = 2 * u.2.val i at hu
    have e : time u.2 = 0 := Subtype.ext (by simp [time,← hu])
    change p (u.1 * time u.2) = f (r u.2)
    rw [e,mul_zero,p.source,h1 _ hu.le]
  let g : C(Nerve U,Z) := ⟨fun y => step (1,y),hc.comp (continuous_const.prodMk continuous_id)⟩
  have hg : (f.comp r).Homotopic g := by
    refine ⟨⟨⟨step,hc⟩,?_,fun _ => rfl⟩⟩
    intro y
    change step (0,y) = f (r y)
    by_cases h : 1 ≤ 2 * y.val i
    · simp [step,h,h1 y h]
    · simp [step,h]
  refine ⟨g,((ContinuousMap.Homotopic.refl f).comp hr).trans hg,?_,?_⟩
  · have e : time (vertex U ne i) = 1 := Subtype.ext (by norm_num [time,vertex_val])
    change step (1,vertex U ne i) = z
    norm_num [step,e,vertex_val]
  · intro j hj
    have h : (vertex U ne j).val i = 0 := by simp [vertex_val,hj.symm]
    change step (1,vertex U ne j) = f (vertex U ne j)
    simp [step,h,h0 _ h]
theorem moveVertices (f : C(Nerve U,Z)) (w : J → Z)
    (track : ∀ i, Joined (f (vertex U ne i)) (w i)) :
    ∃ g : C(Nerve U,Z), f.Homotopic g ∧ ∀ i, g (vertex U ne i) = w i := by
  classical
  suffices move : ∀ s : Finset J, ∃ g : C(Nerve U,Z), f.Homotopic g ∧
      ∀ i, g (vertex U ne i) = if i ∈ s then w i else f (vertex U ne i) by
    simpa using move Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f,.refl _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g,hg,eg⟩ := ih
    obtain ⟨k,hk,ek,rest⟩ := moveVertex U ne g i (w i) (by rw [eg,if_neg hi]; exact track i)
    refine ⟨k,hg.trans hk,fun j => ?_⟩
    by_cases h : j = i
    · simp [h,ek]
    · simp [rest j h,eg j,h]
end WhiteheadDirect.Nerve
namespace WhiteheadDirect.Nerve
open Set Topology
open scoped Classical
variable {X J K : Type*} [Fintype J] [Fintype K] {V : J → Set X} {U : K → Set X} (φ : J → K) (h : ∀ j, V j ⊆ U (φ j))
def weights (y : Nerve V) (k : K) := ∑ j, if φ j = k then y.val j else 0
omit [Fintype K] in
private theorem positive (y : Nerve V) (k : K) :
    0 < weights φ y k ↔ ∃ j, φ j = k ∧ 0 < y.val j := by
  constructor
  · intro hp
    by_contra hn
    have hz : weights φ y k = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      split
      · rename_i he
        exact le_antisymm (not_lt.mp fun ha => hn ⟨j,he,ha⟩) (y.property.1 _)
      · rfl
    exact hp.ne hz.symm
  · rintro ⟨j,rfl,hj⟩
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j,Finset.mem_univ _,?_⟩
    · split
      · exact y.property.1 _
      · exact le_rfl
    · rwa [if_pos rfl]
include h in
theorem weights_mem (y : Nerve V) : weights φ y ∈ Nerve U := by
  have hn (k : K) : 0 ≤ weights φ y k := by
    refine Finset.sum_nonneg fun j _ => ?_
    split
    · exact y.property.1 _
    · exact le_rfl
  obtain ⟨x,hx⟩ := y.property.2.2
  refine ⟨hn,?_,x,?_⟩
  · unfold weights
    rw [Finset.sum_comm]
    simpa using y.property.2.1
  · intro k hk
    obtain ⟨j,rfl,hj⟩ := (positive φ y k).mp (lt_of_le_of_ne (hn k) (Ne.symm hk))
    exact h j (hx j hj.ne')
def map (h : ∀ j, V j ⊆ U (φ j)) : C(Nerve V,Nerve U) where
  toFun y := ⟨weights φ y,weights_mem φ h y⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    refine continuous_finsetSum _ fun j _ => ?_
    by_cases hj : φ j = k
    · simp only [hj,ite_true]
      exact (continuous_apply j).comp continuous_subtype_val
    · simp only [if_neg hj]
      exact continuous_const
theorem map_apply (y : Nerve V) (k : K) :
    (map φ h y).val k = ∑ j, if φ j = k then y.val j else 0 := rfl
theorem map_mem_iff (y : Nerve V) (k : K) :
    map φ h y ∈ star U k ↔ ∃ j, φ j = k ∧ y ∈ star V j :=
  positive φ y k
end WhiteheadDirect.Nerve
namespace WhiteheadDirect.Nerve.Coloring
open Set Topology
variable {X Y : Type*} {I B : Type} [Fintype I] [Fintype B] {V : I → Set X} {U : B → Set Y} {φ : I → B} (C : Coloring V U φ)
def witness (x : X) := (C.refines x).choose
def weights : C(Nerve V,Nerve (fun b => C.witness ⁻¹' U b)) :=
  Nerve.map φ (fun i x hx => (C.refines x).choose_spec i hx)
def push : C(Nerve V,Nerve U) where
  toFun y := ⟨(C.weights y).val,(C.weights y).property.1,(C.weights y).property.2.1,by
    obtain ⟨x,hx⟩ := (C.weights y).property.2.2
    exact ⟨C.witness x,hx⟩⟩
  continuous_toFun := (continuous_subtype_val.comp C.weights.continuous).subtype_mk _
theorem push_mem_iff (y : Nerve V) (b : B) :
    C.push y ∈ star U b ↔ ∃ i, φ i = b ∧ y ∈ star V i :=
  Nerve.map_mem_iff (V := V) (U := fun j => C.witness ⁻¹' U j) φ
    (fun i x hx => (C.refines x).choose_spec i hx) y b
theorem push_val [DecidableEq B] (y : Nerve V) (b : B) :
    (C.push y).val b = ∑ i, if φ i = b then y.val i else 0 := by
  change (C.weights y).val b = _
  erw [weights,Nerve.map_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : φ i = b <;> simp [h]
end WhiteheadDirect.Nerve.Coloring
namespace WhiteheadDirect.Nerve.Coloring
open Set OAI.EilenbergGanea.CWCover
open scoped unitInterval Classical
variable {X Y : Type*} {A B : Type} [Fintype A] [Fintype B] [LinearOrder B] {V : A → Set X} {U : B → Set Y} {φ : A → B} (C : Coloring V U φ)
private theorem add_weight (p : Prop) [Decidable p] (x y : ℝ) :
    (if p then x + y else 0) = (if p then x else 0) + (if p then y else 0) := by
  split <;> simp
omit [Fintype B] in
private theorem single_weight (φ : A → B) (a : A) (b : B) (r : ℝ) :
    (∑ i, if φ i = b then (if i = a then r else 0) else 0) =
      if b = φ a then r else 0 := by
  rw [Finset.sum_eq_single a]
  · simp [eq_comm]
  · intro j _ hj
    simp [hj]
  · simp
theorem push_vertex (ne : ∀ i, (V i).Nonempty) (neU : ∀ j, (U j).Nonempty) (i : A) :
    C.push (vertex V ne i) = vertex U neU (φ i) := by
  apply Subtype.ext
  funext b
  simp only [C.push_val,vertex_val,single_weight]
theorem push_line (e : Edge V φ) (t : I) :
    C.push (line e t) = line (C.edge e) t := by
  apply Subtype.ext
  funext b
  simp only [C.push_val,line_val,add_weight,Finset.sum_add_distrib,single_weight]
  rfl
theorem push_tri (a : Face V φ) (z : Disk 2) :
    C.push (tri a z) = tri (C.face a) z := by
  apply Subtype.ext
  funext b
  simp only [C.push_val,tri_val,add_weight,Finset.sum_add_distrib,single_weight]
  rfl
end WhiteheadDirect.Nerve.Coloring
namespace WhiteheadDirect.Nerve.Coloring
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
variable {X Y : Type*} {K J : Type} [Fintype K] [LinearOrder J] {V : K → Set X} {U : J → Set Y} {φ : K → J} (C : Coloring V U φ) (S : C.plan.Space.{u}) (ne : ∀ i, (V i).Nonempty)
private theorem bottom_pair (a : Face V φ) (s : I) :
    ∃ (e : Edge V φ) (t : I),
      S.A.disks.chart a (Rose.square s 0) = (S.A.base (S.G.path e t)).val ∧
        tri a (Rose.square s 0) = line e t := by
  obtain ⟨⟨j,k⟩,rfl⟩ := C.plan.face.surjective a
  let a := C.plan.face ⟨j,k⟩
  rcases le_total ((s : ℝ) * 3) 1 with h|h
  · let t : I := ⟨s * (3 : ℝ),by linarith [s.2.1],h⟩
    refine ⟨a.ab,t,?_,tri_ab _ _ _ rfl⟩
    have eq := S.bottom j k (j,0) [(j,2),(j,1)] [] rfl t s (by
      change (s : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(0 : ℕ) + (t : ℝ)
      simp [t])
    rw [C.plan_ab] at eq
    exact eq
  rcases le_total ((s : ℝ) * 3) 2 with l|l
  · let t : I := ⟨(s : ℝ) * 3 - 1,by constructor <;> linarith⟩
    have time : (s : ℝ) * 3 = 1 + (t : ℝ) := by dsimp [t]; ring
    refine ⟨a.bc,t,?_,tri_bc _ _ _ time⟩
    have eq := S.bottom j k (j,1) [(j,2)] [(j,0)] rfl t s (by
      change (s : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(1 : ℕ) + (t : ℝ)
      simpa using time)
    rw [C.plan_bc] at eq
    exact eq
  · let t : I := ⟨(s : ℝ) * 3 - 2,by constructor <;> linarith [s.2.2]⟩
    have time : (s : ℝ) * 3 = 2 + (t : ℝ) := by dsimp [t]; ring
    refine ⟨a.ac,unitInterval.symm t,?_,tri_ca _ _ _ time⟩
    have eq := S.bottom j k (j,2) [] [(j,1),(j,0)] rfl t s (by
      change (s : ℝ) * (↑(3 : ℕ) : ℝ) = ↑(2 : ℕ) + (t : ℝ)
      simpa using time)
    rw [C.plan_ca] at eq
    exact eq
private theorem rim_pair (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ = 1) :
    ∃ (e : Edge V φ) (t : I),
      S.A.disks.chart a z = (S.A.base (S.G.path e t)).val ∧ tri a z = line e t := by
  let y : Period.S := ⟨z.val,by rwa [Metric.mem_sphere,dist_zero_right]⟩
  obtain ⟨s,t,eq,side⟩ := rimSlide_coords y
  have he : z = Rose.square s t := Subtype.ext eq
  rw [he]
  by_cases ht : t = 0
  · subst t
    exact C.bottom_pair S a s
  have h : s = 0 ∨ s = 1 ∨ t = 1 :=
    side.imp_right fun h => h.imp_right fun h => h.resolve_right ht
  have ha : tri a (Rose.square s t) = tri a (Rose.square 0 0) := by
    apply Subtype.ext
    funext i
    classical
    obtain ⟨hb,hc⟩ := Triangle.sides s t h
    obtain ⟨hb',hc'⟩ := Triangle.sides 0 0 (.inl rfl)
    simp only [tri_val,hb,hc,hb',hc']
  rw [S.sides _ _ _ h,ha]
  exact C.bottom_pair S _ _
structure Charts where
  map : C(S.A.stage.carrier,Nerve V)
  point : ∀ i, map (S.A.base (S.G.point i)).val = vertex V ne i
  edge : ∀ e t, map (S.A.base (S.G.path e t)).val = line e t
  face : ∀ a z, map (S.A.disks.chart a z) = tri a z
theorem charts : Nonempty (C.Charts S ne) := by
  obtain ⟨g,pt,edge⟩ := S.G.glue (vertex V ne) (fun e => line e)
    (fun e => line_zero ne e) (fun e => line_one ne e)
  let l := g.comp ⟨S.A.base.symm,S.A.base.symm.continuous⟩
  have low (x : S.G.space) : l (S.A.base x) = g x :=
    congrArg g (S.A.base.symm_apply_apply x)
  have bd (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ = 1) :
      tri a z = l ⟨S.A.disks.chart a z,S.A.disks.boundary _ _ hz⟩ := by
    obtain ⟨e,t,he,ht⟩ := C.rim_pair S a z hz
    exact ht.trans ((edge e t).symm.trans ((low _).symm.trans (congrArg l (Subtype.ext he.symm))))
  obtain ⟨f,gl,gd⟩ := Cells.glue S.A.disks l (fun a => tri a) bd
  have hg (x : S.G.space) := (gl (S.A.base x)).trans (low x)
  exact ⟨⟨f,fun i => (hg _).trans (pt i),fun e t => (hg _).trans (edge e t),gd⟩⟩
end WhiteheadDirect.Nerve.Coloring
namespace WhiteheadDirect.Nerve.Coloring
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
variable {X Y : Type*} {K J : Type} [Fintype K] [LinearOrder J] {V : K → Set X} {U : J → Set Y} {φ : K → J} (C : Coloring V U φ) (S : C.plan.Space.{u}) (ne : ∀ i, (V i).Nonempty)
variable [Fintype J] {Z : Type*} [TopologicalSpace Z]
include C in
theorem based [PathConnectedSpace (Nerve V)] (ne : ∀ i, (V i).Nonempty)
    (neU : ∀ j, (U j).Nonempty) (b : C(Nerve U,Z)) :
    ∃ (d : C(Nerve U,Z)) (z : Z), b.Homotopic d ∧ ∀ i, d (vertex U neU (φ i)) = z := by
  classical
  let a := Classical.arbitrary (Nerve V)
  let z := b (C.push a)
  let w (j : J) := if j ∈ range φ then z else b (vertex U neU j)
  have path (j : J) : Joined (b (vertex U neU j)) (w j) := by
    unfold w
    split
    · rename_i h
      obtain ⟨i,rfl⟩ := h
      rw [← C.push_vertex ne neU]
      obtain ⟨p⟩ := PathConnectedSpace.joined (vertex V ne i) a
      exact ⟨p.map (b.comp C.push).continuous⟩
    · exact ⟨Path.refl _⟩
  obtain ⟨d,h,hd⟩ := moveVertices U neU b w path
  exact ⟨d,z,h,fun i => (hd _).trans (if_pos (mem_range_self i))⟩
theorem based_factor [PathConnectedSpace (Nerve V)] (neU : ∀ j, (U j).Nonempty)
    (D : C.Charts S ne) (points : ∀ i, S.f (S.A.base (S.G.point i)).val = S.B.pt.val)
    (b : C(Nerve U,Z)) :
    ∃ r : C(S.B.stage.carrier,Z),
      (b.comp (C.push.comp D.map)).Homotopic (r.comp S.f) := by
  obtain ⟨d,z,h,hd⟩ := C.based ne neU b
  let H := d.comp (C.push.comp D.map)
  obtain ⟨r,hr⟩ := C.descend S points H z
    (fun l => d.comp (line l.val)) (fun j => d.comp (tri j.val))
    (fun i => by simp only [H,ContinuousMap.comp_apply,D.point,C.push_vertex ne neU,hd])
    (fun e t => by simp only [H,ContinuousMap.comp_apply,D.edge,C.push_line]; rfl)
    (fun a t => by simp only [H,ContinuousMap.comp_apply,D.face,C.push_tri]; rfl)
  have he : H = r.comp S.f := ContinuousMap.ext hr
  exact ⟨r,he ▸ (show (b.comp (C.push.comp D.map)).Homotopic H from h.comp (.refl _))⟩
end WhiteheadDirect.Nerve.Coloring
namespace WhiteheadDirect.Nerve
open Set
variable {ι B : Type} [LinearOrder B]
private theorem ordered [DecidableEq ι] (φ : ι → B) (s : Finset ι) (ne : s.Nonempty)
    (bound : s.card ≤ 3) (inj : ∀ i ∈ s, ∀ j ∈ s, φ i = φ j → i = j) :
    (∃ i, s = {i}) ∨ (∃ i j, φ i < φ j ∧ s = {i,j}) ∨
      ∃ i j k, φ i < φ j ∧ φ j < φ k ∧ s = {i,j,k} := by
  obtain ⟨i,hi,least⟩ := s.exists_min_image φ ne
  have strict (j) (hj : j ∈ s.erase i) : φ i < φ j := by
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (least _ h) fun eq => hne (inj _ h _ hi eq.symm)
  have hc := Finset.card_erase_of_mem hi
  rcases (show s.card = 1 ∨ (s.erase i).card = 1 ∨ (s.erase i).card = 2 by
    have := Finset.card_pos.mpr ne
    omega) with h|h|h
  · exact .inl (Finset.card_eq_one.mp h)
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
    exact .inr (.inl ⟨i,j,strict j (by rw [hj]; simp),
      (Finset.insert_erase hi).symm.trans (congrArg (insert i) hj)⟩)
  · obtain ⟨j,k,hjk,eq⟩ := Finset.card_eq_two.mp h
    have hj : j ∈ s.erase i := by rw [eq]; simp
    have hk : k ∈ s.erase i := by rw [eq]; simp
    have hn : φ j ≠ φ k := fun he => hjk
      (inj _ (Finset.mem_erase.mp hj).2 _ (Finset.mem_erase.mp hk).2 he)
    have he : s = {i,j,k} := (Finset.insert_erase hi).symm.trans (congrArg (insert i) eq)
    refine .inr (.inr ?_)
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨i,j,k,strict j hj,h,he⟩
    · exact ⟨i,k,j,strict k hk,h,he.trans (by rw [Finset.pair_comm k j])⟩
namespace Coloring
variable {X Y : Type*} [Fintype ι] {V : ι → Set X} {U : B → Set Y} {φ : ι → B} (C : Coloring V U φ)
include C in
theorem support [DecidableEq ι] (y : Nerve V) (h : {i | 0 < y.val i}.ncard ≤ 3) :
    ∃ s : Finset ι, (∑ i ∈ s, y.val i) = 1 ∧ (∀ i, i ∉ s → y.val i = 0) ∧
      ((∃ i, s = {i}) ∨ (∃ e : Edge V φ, s = {e.val.1,e.val.2}) ∨
        ∃ a : Face V φ, s = {a.val.1,a.val.2.1,a.val.2.2}) := by
  let s := Finset.univ.filter fun i => 0 < y.val i
  have mem (i : ι) : i ∈ s ↔ 0 < y.val i := by simp [s]
  have hs : (s : Set ι) = {i | 0 < y.val i} := Set.ext mem
  rw [← hs,ncard_coe_finset] at h
  have off (i) (hi : i ∉ s) : y.val i = 0 :=
    le_antisymm (not_lt.mp (mt (mem i).mpr hi)) (y.property.1 i)
  have total : (∑ i ∈ s, y.val i) = 1 :=
    (Finset.sum_subset (Finset.subset_univ s) (fun i _ => off i)).trans y.property.2.1
  obtain ⟨i,hi⟩ := cover V y
  obtain ⟨x,hx⟩ := y.property.2.2
  have hit (i) (hi : i ∈ s) : x ∈ V i := hx i ((mem i).mp hi).ne'
  obtain one|two|three := ordered φ s ⟨i,(mem i).mpr hi⟩ h
    (fun i hi j hj => C.distinct i j x (hit i hi) (hit j hj))
  · exact ⟨s,total,off,.inl one⟩
  · obtain ⟨p,q,hpq,eq⟩ := two
    exact ⟨s,total,off,.inr (.inl ⟨⟨(p,q),hpq,x,hit p (by rw [eq]; simp),
      hit q (by rw [eq]; simp)⟩,eq⟩)⟩
  · obtain ⟨p,q,r,hpq,hqr,eq⟩ := three
    exact ⟨s,total,off,.inr (.inr ⟨⟨(p,q,r),hpq,hqr,x,
      ⟨hit p (by rw [eq]; simp),hit q (by rw [eq]; simp)⟩,hit r (by rw [eq]; simp)⟩,eq⟩)⟩
end Coloring
end WhiteheadDirect.Nerve
namespace WhiteheadDirect.Nerve.Coloring
open Set OAI.EilenbergGanea.CWCover
open scoped unitInterval
variable {X Y : Type*} {ι B : Type} [Fintype ι] [LinearOrder B] {V : ι → Set X} {U : B → Set Y} {φ : ι → B} (C : Coloring V U φ)
include C in
theorem onto (ne : ∀ i, (V i).Nonempty)
    (h : ∀ y : Nerve V, {i | 0 < y.val i}.ncard ≤ 3) (y : Nerve V) :
    (∃ i, vertex V ne i = y) ∨ (∃ (e : Edge V φ) (t : I), line e t = y) ∨
      ∃ (a : Face V φ) (z : Disk 2), tri a z = y := by
  classical
  obtain ⟨s,total,off,hs⟩ := C.support y (h y)
  rcases hs with ⟨i,rfl⟩|⟨e,rfl⟩|⟨a,rfl⟩
  · rw [Finset.sum_singleton] at total
    refine .inl ⟨i,Subtype.ext (funext fun k => ?_)⟩
    rw [vertex_val]
    by_cases hk : k = i
    · rw [hk,if_pos rfl,total]
    · rw [if_neg hk,off k (by simp [hk])]
  · have ne₁₂ : e.val.1 ≠ e.val.2 := fun eq => e.property.1.ne (congrArg φ eq)
    rw [Finset.sum_pair ne₁₂] at total
    let t : I := ⟨y.val e.val.2,y.property.1 _,by linarith [y.property.1 e.val.1]⟩
    refine .inr (.inl ⟨e,t,Subtype.ext (funext fun k => ?_)⟩)
    rw [line_val]
    by_cases hk : k = e.val.1
    · rw [hk,if_pos rfl,if_neg ne₁₂,add_zero]
      change 1 - y.val e.val.2 = _
      linarith
    by_cases hl : k = e.val.2
    · rw [if_neg hk,if_pos hl,zero_add,hl]
    · rw [if_neg hk,if_neg hl,zero_add,off k (by simp [hk,hl])]
  · have ne₁₂ : a.val.1 ≠ a.val.2.1 := fun eq => a.property.1.ne (congrArg φ eq)
    have ne₂₃ : a.val.2.1 ≠ a.val.2.2 := fun eq => a.property.2.1.ne (congrArg φ eq)
    have ne₁₃ : a.val.1 ≠ a.val.2.2 := fun eq =>
      (a.property.1.trans a.property.2.1).ne (congrArg φ eq)
    rw [Finset.sum_insert (by simp [ne₁₂,ne₁₃]),Finset.sum_pair ne₂₃] at total
    obtain ⟨z,hb,hc⟩ := Triangle.onto (y.val a.val.2.1) (y.val a.val.2.2)
      (y.property.1 _) (y.property.1 _) (by linarith [y.property.1 a.val.1])
    refine .inr (.inr ⟨a,z,Subtype.ext (funext fun k => ?_)⟩)
    rw [tri_val,hb,hc]
    by_cases hk : k = a.val.1
    · rw [hk,if_pos rfl,if_neg ne₁₂,if_neg ne₁₃]
      linarith
    by_cases hl : k = a.val.2.1
    · rw [if_neg hk,if_pos hl,hl,if_neg ne₂₃,zero_add,add_zero]
    by_cases hm : k = a.val.2.2
    · rw [if_neg hk,if_neg hl,if_pos hm,zero_add,zero_add,hm]
    · rw [if_neg hk,if_neg hl,if_neg hm,zero_add,zero_add,off k (by simp [hk,hl,hm])]
end WhiteheadDirect.Nerve.Coloring
namespace WhiteheadDirect.Nerve
open Set Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval Classical
variable {X : Type*} {ι J : Type} [Fintype ι] [LinearOrder J] (V : ι → Set X) (ne : ∀ i, (V i).Nonempty)
theorem vertex_support (i k : ι) : (vertex V ne i).val k ≠ 0 ↔ k = i := by
  simp [vertex_val]
theorem vertex_inj : Function.Injective (vertex V ne) := by
  intro i j h
  have hi := (vertex_support V ne i i).mpr rfl
  rw [h] at hi
  exact (vertex_support V ne j i).mp hi
variable {V} {φ : ι → J}
omit [Fintype ι] in
private theorem edge_ne (e : Edge V φ) : e.val.1 ≠ e.val.2 :=
  fun h => e.property.1.ne (congrArg φ h)
theorem line_left (e : Edge V φ) (t : I) : (line e t).val e.val.1 = 1 - (t : ℝ) := by
  simp [line_val,edge_ne e]
theorem line_right (e : Edge V φ) (t : I) : (line e t).val e.val.2 = (t : ℝ) := by
  simp [line_val,(edge_ne e).symm]
theorem line_subset (e : Edge V φ) (t : I) (k : ι) (h : (line e t).val k ≠ 0) :
    k = e.val.1 ∨ k = e.val.2 := by
  by_contra hn
  exact h (by simp [line_val,(not_or.mp hn).1,(not_or.mp hn).2])
theorem line_support (e : Edge V φ) (t : I) (ht0 : t ≠ 0) (ht1 : t ≠ 1) (k : ι) :
    (line e t).val k ≠ 0 ↔ k = e.val.1 ∨ k = e.val.2 := by
  refine ⟨line_subset e t k,?_⟩
  rintro (rfl|rfl)
  · rw [line_left]
    exact (sub_pos.mpr (show (t : ℝ) < 1 from unitInterval.lt_one_iff_ne_one.mpr ht1)).ne'
  · rw [line_right]
    exact (show (0 : ℝ) < t from unitInterval.pos_iff_ne_zero.mpr ht0).ne'
theorem tri_first (a : Face V φ) (z : Disk 2) :
    (tri a z).val a.val.1 = 1 - Triangle.b z - Triangle.c z := by
  have ab : a.val.1 ≠ a.val.2.1 := edge_ne a.ab
  have ac : a.val.1 ≠ a.val.2.2 := edge_ne a.ac
  simp [tri_val,ab,ac]
theorem tri_second (a : Face V φ) (z : Disk 2) :
    (tri a z).val a.val.2.1 = Triangle.b z := by
  have ba : a.val.2.1 ≠ a.val.1 := (edge_ne a.ab).symm
  have bc : a.val.2.1 ≠ a.val.2.2 := edge_ne a.bc
  simp [tri_val,ba,bc]
theorem tri_third (a : Face V φ) (z : Disk 2) :
    (tri a z).val a.val.2.2 = Triangle.c z := by
  have ca : a.val.2.2 ≠ a.val.1 := (edge_ne a.ac).symm
  have cb : a.val.2.2 ≠ a.val.2.1 := (edge_ne a.bc).symm
  simp [tri_val,ca,cb]
theorem tri_subset (a : Face V φ) (z : Disk 2) (k : ι) (h : (tri a z).val k ≠ 0) :
    k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2 := by
  by_contra hn
  push Not at hn
  exact h (by simp [tri_val,hn.1,hn.2.1,hn.2.2])
theorem tri_support (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ < 1) (k : ι) :
    (tri a z).val k ≠ 0 ↔ k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2 := by
  obtain ⟨hb,hc,h⟩ := (Triangle.interior z).mp hz
  refine ⟨tri_subset a z k,?_⟩
  rintro (rfl|rfl|rfl)
  · rw [tri_first]
    linarith
  · rw [tri_second]
    exact hb.ne'
  · rw [tri_third]
    exact hc.ne'
omit [Fintype ι] in
private theorem pair_order {a b d e : ι} (ab : φ a < φ b) (de : φ d < φ e)
    (ha : a = d ∨ a = e) (hb : b = d ∨ b = e) : a = d ∧ b = e := by
  grind
omit [Fintype ι] in
private theorem triple_order {a b c d e f : ι} (ab : φ a < φ b) (bc : φ b < φ c)
    (de : φ d < φ e) (ef : φ e < φ f)
    (ha : a = d ∨ a = e ∨ a = f) (hb : b = d ∨ b = e ∨ b = f)
    (hc : c = d ∨ c = e ∨ c = f) : a = d ∧ b = e ∧ c = f := by
  grind
omit [Fintype ι] in
private theorem triple_pair {a b c d e : ι} (ab : φ a < φ b) (bc : φ b < φ c)
    (ha : a = d ∨ a = e) (hb : b = d ∨ b = e) (hc : c = d ∨ c = e) : False := by
  grind
theorem line_inj (e f : Edge V φ) (s t : I) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (he : line e s = line f t) : e = f ∧ s = t := by
  have sub (k : ι) (h : k = e.val.1 ∨ k = e.val.2) : k = f.val.1 ∨ k = f.val.2 := by
    apply line_subset f t k
    rw [← he]
    exact (line_support e s hs0 hs1 k).mpr h
  obtain ⟨hl,hr⟩ := pair_order e.property.1 f.property.1
    (sub _ (.inl rfl)) (sub _ (.inr rfl))
  obtain rfl : e = f := Subtype.ext (Prod.ext hl hr)
  refine ⟨rfl,Subtype.ext ?_⟩
  rw [← line_right e s,← line_right e t,he]
theorem tri_inj (a d : Face V φ) (z w : Disk 2) (hz : ‖z.val‖ < 1)
    (he : tri a z = tri d w) : a = d ∧ z = w := by
  have sub (k : ι) (h : k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2) :
      k = d.val.1 ∨ k = d.val.2.1 ∨ k = d.val.2.2 := by
    apply tri_subset d w k
    rw [← he]
    exact (tri_support a z hz k).mpr h
  obtain ⟨ha,hb,hc⟩ := triple_order a.property.1 a.property.2.1 d.property.1 d.property.2.1
    (sub _ (.inl rfl)) (sub _ (.inr (.inl rfl))) (sub _ (.inr (.inr rfl)))
  obtain rfl : a = d := Subtype.ext (Prod.ext ha (Prod.ext hb hc))
  refine ⟨rfl,Triangle.inj hz ?_ ?_⟩
  · rw [← tri_second a z,← tri_second a w,he]
  · rw [← tri_third a z,← tri_third a w,he]
theorem line_ne_vertex (e : Edge V φ) (s : I) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (i : ι) :
    line e s ≠ vertex V ne i := by
  intro he
  have sub (k : ι) (h : k = e.val.1 ∨ k = e.val.2) : k = i := by
    apply (vertex_support V ne i k).mp
    rw [← he]
    exact (line_support e s hs0 hs1 k).mpr h
  exact edge_ne e ((sub _ (.inl rfl)).trans (sub _ (.inr rfl)).symm)
theorem tri_ne_vertex (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ < 1) (i : ι) :
    tri a z ≠ vertex V ne i := by
  intro he
  have sub (k : ι) (h : k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2) : k = i := by
    apply (vertex_support V ne i k).mp
    rw [← he]
    exact (tri_support a z hz k).mpr h
  exact edge_ne a.ab ((sub _ (.inl rfl)).trans (sub _ (.inr (.inl rfl))).symm)
theorem tri_ne_line (a : Face V φ) (z : Disk 2) (hz : ‖z.val‖ < 1)
    (e : Edge V φ) (t : I) : tri a z ≠ line e t := by
  intro he
  have sub (k : ι) (h : k = a.val.1 ∨ k = a.val.2.1 ∨ k = a.val.2.2) :
      k = e.val.1 ∨ k = e.val.2 := by
    apply line_subset e t k
    rw [← he]
    exact (tri_support a z hz k).mpr h
  exact triple_pair a.property.1 a.property.2.1
    (sub _ (.inl rfl)) (sub _ (.inr (.inl rfl))) (sub _ (.inr (.inr rfl)))
end WhiteheadDirect.Nerve
namespace WhiteheadDirect.Nerve.Coloring.Charts
open Set Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
variable {X Y : Type*} {K J : Type} [Fintype K] [LinearOrder J] {V : K → Set X} {U : J → Set Y} {φ : K → J} {C : Coloring V U φ} {S : C.plan.Space.{u}} {ne : ∀ i, (V i).Nonempty} (D : C.Charts S ne)
private theorem open_cells (x : S.A.stage.carrier) :
    (∃ i, (S.A.base (S.G.point i)).val = x) ∨
    (∃ e t, t ≠ 0 ∧ t ≠ 1 ∧ (S.A.base (S.G.path e t)).val = x) ∨
    ∃ a z, ‖z.val‖ < 1 ∧ S.A.disks.chart a z = x := by
  have lower (y : S.A.disks.lower) :
      (∃ i, (S.A.base (S.G.point i)).val = y.val) ∨
      ∃ e t, t ≠ 0 ∧ t ≠ 1 ∧ (S.A.base (S.G.path e t)).val = y.val := by
    obtain ⟨g,rfl⟩ := S.A.base.surjective y
    rcases S.G.cover g with ⟨i,rfl⟩|⟨e,t,rfl⟩
    · exact .inl ⟨i,rfl⟩
    by_cases h0 : t = 0
    · rw [h0,S.G.zero]
      exact .inl ⟨_,rfl⟩
    by_cases h1 : t = 1
    · rw [h1,S.G.one]
      exact .inl ⟨_,rfl⟩
    exact .inr ⟨e,t,h0,h1,rfl⟩
  obtain ⟨y|⟨a,z⟩,rfl⟩ := S.A.disks.quotient.surjective x
  · exact (lower y).imp_right Or.inl
  rcases (Attachment.disk_norm_le z).lt_or_eq with hz|hz
  · exact .inr (.inr ⟨a,z,hz,rfl⟩)
  · exact (lower ⟨_,S.A.disks.boundary a z hz⟩).imp_right Or.inl
theorem injective : Function.Injective D.map := by
  intro x y he
  rcases open_cells (S := S) x with ⟨i,rfl⟩|⟨e,s,hs0,hs1,rfl⟩|⟨a,z,hz,rfl⟩ <;>
    rcases open_cells (S := S) y with ⟨j,rfl⟩|⟨f,t,ht0,ht1,rfl⟩|⟨b,w,hw,rfl⟩ <;>
    simp only [D.point,D.edge,D.face] at he
  · rw [vertex_inj V ne he]
  · exact (line_ne_vertex ne f t ht0 ht1 i he.symm).elim
  · exact (tri_ne_vertex ne b w hw i he.symm).elim
  · exact (line_ne_vertex ne e s hs0 hs1 j he).elim
  · obtain ⟨rfl,rfl⟩ := line_inj e f s t hs0 hs1 he
    rfl
  · exact (tri_ne_line b w hw e s he.symm).elim
  · exact (tri_ne_vertex ne a z hz j he).elim
  · exact (tri_ne_line a z hz f t he).elim
  · obtain ⟨rfl,rfl⟩ := tri_inj a b z w hz he
    rfl
variable (h : ∀ y : Nerve V, {i | 0 < y.val i}.ncard ≤ 3)
include h in
theorem bijective : Function.Bijective D.map := by
  refine ⟨D.injective,fun y => ?_⟩
  rcases C.onto ne h y with ⟨i,rfl⟩|⟨e,t,rfl⟩|⟨a,z,rfl⟩
  · exact ⟨_,D.point i⟩
  · exact ⟨_,D.edge e t⟩
  · exact ⟨_,D.face a z⟩
include h in
def homeo : S.A.stage.carrier ≃ₜ Nerve V := by
  letI := S.A.finite
  letI : CompactSpace S.A.stage.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (D.bijective h))
    D.map.continuous
end WhiteheadDirect.Nerve.Coloring.Charts
namespace WhiteheadDirect
open Set Topology
variable {X J : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
theorem frontier_pathComponentIn_outside {U : Set X} (op : IsOpen U) (x : X) :
    frontier (pathComponentIn U x) ⊆ Uᶜ := by
  rw [(op.pathComponentIn x).frontier_eq]
  rintro y ⟨hy,hout⟩ hin
  obtain ⟨z,hz,hx⟩ := mem_closure_iff.mp hy _ (op.pathComponentIn y)
    (mem_pathComponentIn_self hin)
  have he := (pathComponentIn_congr hz).symm.trans (pathComponentIn_congr hx)
  exact hout (he ▸ mem_pathComponentIn_self hin)
variable [CompactSpace X]
theorem refine_components_full (U : J → Set X) (op : ∀ j, IsOpen (U j))
    (cov : ∀ x, ∃ j, x ∈ U j) :
    ∃ (n : ℕ) (V : Fin n → Set X) (φ : Fin n → J),
      (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      (∀ i, IsPathConnected (V i)) ∧ (∀ i, V i ⊆ U (φ i)) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → φ i = φ j → i = j) ∧
      ∀ i, ∃ x ∈ U (φ i), V i = pathComponentIn (U (φ i)) x := by
  classical
  let A := {a : J × Set X // ∃ x ∈ U a.1, a.2 = pathComponentIn (U a.1) x}
  let C (a : A) := a.val.2
  have opened (a : A) : IsOpen (C a) := by
    obtain ⟨x,_,hx⟩ := a.property
    unfold C
    rw [hx]
    exact (op a.val.1).pathComponentIn x
  have covers : (univ : Set X) ⊆ ⋃ a, C a := by
    intro x _
    obtain ⟨j,hj⟩ := cov x
    exact mem_iUnion.mpr ⟨⟨(j,pathComponentIn (U j) x),x,hj,rfl⟩,mem_pathComponentIn_self hj⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover C opened covers
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let V (i : Fin s.card) := C (e i).val
  let φ (i : Fin s.card) := (e i).val.val.1
  have comp (i) : ∃ x ∈ U (φ i), V i = pathComponentIn (U (φ i)) x := (e i).val.property
  refine ⟨s.card,V,φ,fun i => opened _,?_,?_,?_,?_,comp⟩
  · intro x
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs (mem_univ x))
    obtain ⟨ha',hx⟩ := mem_iUnion.mp ha
    obtain ⟨i,hi⟩ := e.surjective ⟨a,ha'⟩
    exact ⟨i,by unfold V; rw [hi]; exact hx⟩
  · intro i
    obtain ⟨x,hx,he⟩ := comp i
    rw [he]
    exact isPathConnected_pathComponentIn hx
  · intro i
    obtain ⟨x,_,he⟩ := comp i
    rw [he]
    exact pathComponentIn_subset
  · intro i j x hi hj he
    have atPoint (k) (hk : x ∈ V k) : V k = pathComponentIn (U (φ k)) x := by
      obtain ⟨y,_,hy⟩ := comp k
      rw [hy] at hk ⊢
      exact (pathComponentIn_congr hk).symm
    apply e.injective
    refine Subtype.ext (Subtype.ext (Prod.ext he ?_))
    change V i = V j
    rw [atPoint i hi,atPoint j hj,he]
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
variable {X J K : Type*} [TopologicalSpace X]
theorem normalize_weights [Fintype K] (V : K → Set X) (cov : ∀ x, ∃ i, x ∈ V i)
    (b : K → C(X,ℝ)) (nn : ∀ i x, 0 ≤ b i x) (pos : ∀ i x, 0 < b i x ↔ x ∈ V i) :
    ∃ w : C(X,K → ℝ), (∀ x i, 0 ≤ w x i) ∧ (∀ x, (∑ i, w x i) = 1) ∧
      ∀ x i, 0 < w x i ↔ x ∈ V i := by
  let total (x : X) := ∑ i, b i x
  have ht : Continuous total := continuous_finsetSum _ fun i _ => (b i).continuous
  have htpos (x : X) : 0 < total x := by
    obtain ⟨i,hi⟩ := cov x
    exact lt_of_lt_of_le ((pos i x).mpr hi)
      (Finset.single_le_sum (f := fun k => b k x) (fun k _ => nn k x) (Finset.mem_univ i))
  refine ⟨⟨fun x i => b i x / total x,continuous_pi fun i =>
    (b i).continuous.div ht (fun x => (htpos x).ne')⟩,
    fun x i => div_nonneg (nn i x) (htpos x).le,?_,?_⟩
  · intro x
    change (∑ i, b i x / total x) = 1
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    exact mul_inv_cancel₀ (htpos x).ne'
  · intro x i
    change 0 < b i x / total x ↔ x ∈ V i
    rw [lt_div_iff₀ (htpos x),zero_mul,pos]
variable [LocallyPathConnectedSpace X]
theorem component_weight {U V : Set X} (op : IsOpen U) (b : C(X,ℝ))
    (pos : ∀ x, 0 < b x ↔ x ∈ U) (comp : ∃ x ∈ U, V = pathComponentIn U x) :
    ∃ f : C(X,ℝ), (∀ x, 0 ≤ f x) ∧ (∀ x, 0 < f x ↔ x ∈ V) ∧
      ∀ x ∈ V, f x = b x := by
  classical
  obtain ⟨u,_,rfl⟩ := comp
  let V := pathComponentIn U u
  let f (x : X) := if x ∈ V then max (b x) 0 else 0
  have hc : Continuous f := by
    refine Continuous.if ?_ (b.continuous.max continuous_const) continuous_const
    intro x hx
    have hout : x ∉ U := frontier_pathComponentIn_outside op u hx
    exact max_eq_right (not_lt.mp (mt (pos x).mp hout))
  have hi (x : X) (hx : x ∈ V) : f x = b x := by
    have hp := (pos x).mpr (pathComponentIn_subset hx)
    exact (if_pos hx).trans (max_eq_left hp.le)
  refine ⟨⟨f,hc⟩,?_,?_,hi⟩
  · intro x
    change 0 ≤ f x
    unfold f
    split
    · exact le_max_right _ _
    · exact le_rfl
  · intro x
    change 0 < f x ↔ x ∈ V
    by_cases h : x ∈ V
    · exact iff_of_true (by rw [hi x h]; exact (pos x).mpr (pathComponentIn_subset h)) h
    · simp [f,h]
theorem component_weights [Fintype K] (U : J → Set X) (op : ∀ j, IsOpen (U j))
    (b : C(X,J → ℝ)) (pos : ∀ x j, 0 < b x j ↔ x ∈ U j)
    (V : K → Set X) (φ : K → J) (cov : ∀ x, ∃ i, x ∈ V i)
    (comp : ∀ i, ∃ x ∈ U (φ i), V i = pathComponentIn (U (φ i)) x) :
    ∃ w : C(X,K → ℝ), (∀ x i, 0 ≤ w x i) ∧ (∀ x, (∑ i, w x i) = 1) ∧
      ∀ x i, 0 < w x i ↔ x ∈ V i := by
  let d (i : K) : C(X,ℝ) :=
    ⟨fun x => b x (φ i),(continuous_apply (φ i)).comp b.continuous⟩
  choose f nn hp _ using fun i => component_weight (op (φ i)) (d i)
    (fun x => pos x (φ i)) (comp i)
  exact normalize_weights V cov f nn hp
theorem refine_nerve [CompactSpace X] (U : J → Set X) (op : ∀ j, IsOpen (U j))
    (cov : ∀ x, ∃ j, x ∈ U j) (b : C(X,J → ℝ)) (pos : ∀ x j, 0 < b x j ↔ x ∈ U j) :
    ∃ (n : ℕ) (V : Fin n → Set X) (φ : Fin n → J) (f : C(X,Nerve V)),
      (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
      (∀ i, IsPathConnected (V i)) ∧ (∀ i, V i ⊆ U (φ i)) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → φ i = φ j → i = j) ∧
      ∀ i, f ⁻¹' Nerve.star V i = V i := by
  obtain ⟨n,V,φ,vo,vc,vp,vs,vu,comp⟩ := refine_components_full U op cov
  obtain ⟨w,nn,ht,hp⟩ := component_weights U op b pos V φ vc comp
  have mem (x : X) : w x ∈ Nerve V :=
    ⟨nn x,ht x,x,fun i hi => (hp x i).mp (lt_of_le_of_ne (nn x i) (Ne.symm hi))⟩
  refine ⟨n,V,φ,⟨fun x => ⟨w x,mem x⟩,w.continuous.subtype_mk _⟩,vo,vc,vp,vs,vu,?_⟩
  intro i
  exact Set.ext fun x => hp x i
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
structure CoverEpi (f : C(X,Y)) (V : J → Set Y) : Prop where
  cover : ∀ y, ∃ i, y ∈ V i
  opened : ∀ i, IsOpen (V i)
  simple : ∀ i, SimplyConnectedSpace (V i)
  source : ∀ i, IsPathConnected (f ⁻¹' V i)
  overlap : ∀ i j, (V i ∩ V j).Nonempty →
    IsPathConnected (V i ∩ V j) ∧ ∃ x, f x ∈ V i ∩ V j
namespace CoverEpi
variable {f : C(X,Y)} {V : J → Set Y} (h : CoverEpi f V)
include h in
private theorem local_lift (i : J) {x y : X} (p : Path (f x) (f y)) (hp : range p ⊆ V i) :
    ∃ r : Path x y, (r.map f.continuous).Homotopic p := by
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  obtain ⟨r,hr⟩ := (h.source i).joinedIn x hx y hy
  let := h.simple i
  let aux (q : Path (f x) (f y)) (hq : range q ⊆ V i) :
      Path (⟨f x,hx⟩ : V i) ⟨f y,hy⟩ :=
    ⟨⟨fun t => ⟨q t,hq (mem_range_self t)⟩,q.continuous.subtype_mk _⟩,
      Subtype.ext q.source,Subtype.ext q.target⟩
  have hg : range (r.map f.continuous) ⊆ V i := by
    rintro _ ⟨t,rfl⟩
    exact hr t
  exact ⟨r,(SimplyConnectedSpace.paths_homotopic (aux _ hg) (aux p hp)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(V i,Y))⟩
private theorem detour {a b c d e : Y}
    (p : Path a b) (r : Path b c) (u : Path c d) (q : Path c e) :
    ((p.trans (r.trans u)).trans (u.symm.trans q)).Homotopic ((p.trans r).trans q) := by
  have cancel : (u.trans (u.symm.trans q)).Homotopic q :=
    (Path.Homotopic.trans_assoc u u.symm q).symm.trans
      (((Path.Homotopic.trans_symm u).hcomp (.refl q)).trans (.refl_trans q))
  exact ((Path.Homotopic.trans_assoc p r u).symm.hcomp (.refl _)).trans
    ((Path.Homotopic.trans_assoc _ _ _).trans ((Path.Homotopic.refl _).hcomp cancel))
private def Reaches (f : C(X,Y)) (V : J → Set Y) {x : X} {b : Y} (p : Path (f x) b) : Prop :=
  ∀ (i : J) (y : X) (q : Path b (f y)), range q ⊆ V i →
    ∃ r : Path x y, (r.map f.continuous).Homotopic (p.trans q)
private theorem Reaches.cast {x : X} {a b : Y} {p : Path (f x) a}
    (hp : Reaches f V p) (e : b = a) : Reaches f V (p.cast rfl e) := by
  subst b
  exact hp
private theorem Reaches.homotopic {x : X} {a : Y} {p q : Path (f x) a}
    (hp : Reaches f V p) (he : p.Homotopic q) : Reaches f V q := by
  intro i y r hr
  obtain ⟨g,hg⟩ := hp i y r hr
  exact ⟨g,hg.trans (he.hcomp (.refl r))⟩
include h in
private theorem initial (x : X) : Reaches f V (Path.refl (f x)) := by
  intro i y q hq
  obtain ⟨r,hr⟩ := h.local_lift i q hq
  exact ⟨r,hr.trans (Path.Homotopic.refl_trans q).symm⟩
include h in
private theorem step {x : X} {b c : Y} {p : Path (f x) b} (hp : Reaches f V p)
    (r : Path b c) (i : J) (hr : range r ⊆ V i) : Reaches f V (p.trans r) := by
  intro j y q hq
  have hc : c ∈ V i ∩ V j := ⟨hr r.target_mem_range,hq q.source_mem_range⟩
  obtain ⟨conn,z,hz⟩ := h.overlap i j ⟨c,hc⟩
  obtain ⟨u,hu⟩ := conn.joinedIn c hc (f z) hz
  have hu' : range u ⊆ V i ∩ V j := range_subset_iff.mpr hu
  obtain ⟨a,ha⟩ := hp i z (r.trans u) (by
    rw [Path.trans_range]
    exact union_subset hr (hu'.trans inter_subset_left))
  obtain ⟨b,hb⟩ := h.local_lift j (u.symm.trans q) (by
    rw [Path.trans_range,Path.symm_range]
    exact union_subset (hu'.trans inter_subset_right) hq)
  exact ⟨a.trans b,by
    rw [Path.map_trans]
    exact (ha.hcomp hb).trans (detour p r u q)⟩
include h
theorem lift {x y : X} (γ : Path (f x) (f y)) :
    ∃ r : Path x y, (r.map f.continuous).Homotopic γ := by
  let U := fun i => γ ⁻¹' V i
  have cover : univ ⊆ ⋃ i, U i := by
    intro t _
    obtain ⟨i,hi⟩ := h.cover (γ t)
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨t,t₀,mono,⟨N,t₁⟩,seg⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (zero_le_one : (0 : ℝ) ≤ 1) (fun i => (h.opened i).preimage γ.continuous) cover
  let part (s : I) := (γ.subpath 0 s).cast γ.source.symm rfl
  have reaches (n : ℕ) : Reaches f V (part (t n)) := by
    induction n with
    | zero =>
      have start : t 0 = 0 := Subtype.ext t₀
      rw [start]
      have he : part 0 = (Path.refl (f x)).cast rfl γ.source := by
        unfold part
        rw [Path.subpath_self]
        exact Path.ext (funext fun _ => γ.source)
      rw [he]
      exact (h.initial x).cast γ.source
    | succ n ih =>
      obtain ⟨i,hi⟩ := seg n
      have inside : range (γ.subpath (t n) (t (n+1))) ⊆ V i := by
        rw [Path.range_subpath,uIcc_of_le (mono (Nat.le_succ n))]
        exact image_subset_iff.mpr hi
      have next := h.step ih _ i inside
      exact next.homotopic ⟨(Path.Homotopy.subpathTransSubpath γ 0 (t n) (t (n+1))).pathCast
        γ.source.symm rfl⟩
  have done := reaches N
  have stop : t N = 1 := Subtype.ext (t₁ N le_rfl)
  rw [stop] at done
  have he : (part 1).cast rfl γ.target.symm = γ := by
    unfold part
    rw [Path.subpath_zero_one]
    rfl
  have full := done.cast γ.target.symm
  rw [he] at full
  obtain ⟨j,hj⟩ := h.cover (f y)
  obtain ⟨r,hr⟩ := full j y (Path.refl _) (by rintro _ ⟨s,rfl⟩; exact hj)
  exact ⟨r,hr.trans (Path.Homotopic.trans_refl γ)⟩
end CoverEpi
end WhiteheadDirect
namespace WhiteheadDirect.Nerve
open Set Topology
variable {X Y : Type*} {K J : Type} [Fintype K] [Fintype J] {V : K → Set X} {U : J → Set Y} {φ : K → J}
def Two (U : J → Set Y) : Prop :=
  ∀ y : Nerve U, {j | 0 < y.val j}.ncard ≤ 3
theorem Coloring.two (C : Coloring V U φ) (h : Two U) : Two V := by
  intro y
  obtain ⟨x,hx⟩ := y.property.2.2
  have inj : InjOn φ {i | 0 < y.val i} := fun i hi k hk =>
    C.distinct i k x (hx i (ne_of_gt hi)) (hx k (ne_of_gt hk))
  have sub : φ '' {i | 0 < y.val i} ⊆ {j | 0 < (C.push y).val j} := by
    rintro _ ⟨i,hi,rfl⟩
    exact (C.push_mem_iff _ _).mpr ⟨i,rfl,hi⟩
  rw [← inj.ncard_image]
  exact (Set.ncard_le_ncard sub).trans (h _)
variable [TopologicalSpace X]
structure Refinement (V : K → Set X) (g : C(X,Nerve V)) : Prop where
  path : ∀ i, IsPathConnected (V i)
  exactStar : ∀ i, g ⁻¹' star V i = V i
namespace Refinement
variable {g : C(X,Nerve V)} (r : Refinement V g)
include r
theorem ne (i : K) : (V i).Nonempty := (r.path i).nonempty
theorem epi : CoverEpi g (star V) where
  cover := cover V
  opened := opened V
  simple i := by
    let := star_contractible V i (r.ne i)
    infer_instance
  source i := r.exactStar i ▸ r.path i
  overlap i j h := by
    obtain ⟨x,hi,hj⟩ := overlap_witness V i j h
    exact ⟨Nerve.overlap V i j h,x,show x ∈ g ⁻¹' star V i by rwa [r.exactStar],
      show x ∈ g ⁻¹' star V j by rwa [r.exactStar]⟩
theorem connected [PathConnectedSpace X] : PathConnectedSpace (Nerve V) := by
  have meet (y : Nerve V) : ∃ x, Joined y (g x) := by
    obtain ⟨i,hi⟩ := cover V y
    obtain ⟨x,hx⟩ := (r.epi.source i).nonempty
    let := star_contractible V i (r.ne i)
    exact ⟨x, (isPathConnected_iff_pathConnectedSpace.mpr
      (inferInstance : PathConnectedSpace (star V i))).joinedIn y hi (g x) hx |>.joined⟩
  refine ⟨⟨g (Classical.arbitrary X)⟩,fun a b => ?_⟩
  obtain ⟨x,hx⟩ := meet a
  obtain ⟨y,hy⟩ := meet b
  obtain ⟨p⟩ := PathConnectedSpace.joined x y
  exact hx.trans (Joined.trans ⟨p.map g.continuous⟩ hy.symm)
end Refinement
theorem factor [LocallyPathConnectedSpace X] [CompactSpace X] (f : C(X,Nerve U)) :
    ∃ (n : ℕ) (V : Fin n → Set X) (φ : Fin n → J) (g : C(X,Nerve V))
      (C : Coloring V U φ), Refinement V g ∧ f.Homotopic (C.push.comp g) := by
  let W (j : J) := f ⁻¹' star U j
  let b : C(X,J → ℝ) :=
    ⟨fun x => (f x).val,continuous_subtype_val.comp f.continuous⟩
  obtain ⟨n,V,φ,g,_,_,hp,sub,distinct,hs⟩ :=
    refine_nerve W (fun j => (opened U j).preimage f.continuous)
      (fun x => cover U (f x)) b (fun _ _ => Iff.rfl)
  let C : Coloring V U φ := {
    distinct := distinct
    refines := fun x => by
      obtain ⟨y,hy⟩ := (f x).property.2.2
      exact ⟨y,fun i hi => hy _ ((mem_star_iff U _ _).mp (sub i hi))⟩ }
  refine ⟨n,V,φ,g,C,⟨hp,hs⟩,homotopic _ _ ?_⟩
  intro x
  obtain ⟨y,hy⟩ := (f x).property.2.2
  refine ⟨y,fun j h => hy j (h.elim id fun hj => ?_)⟩
  obtain ⟨i,rfl,hi⟩ := (C.push_mem_iff (g x) j).mp ((mem_star_iff U _ _).mpr hj)
  exact (mem_star_iff U _ _).mp (sub i (show x ∈ V i by rw [← hs]; exact hi))
end WhiteheadDirect.Nerve
namespace WhiteheadDirect
open Set Topology
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {J : Type*} {V : J → Set Y} {g : C(X,Y)}
theorem CoverEpi.change (h : CoverEpi g V) (e : Z ≃ₜ Y) (p : C(X,Z))
    (eq : ∀ x, e (p x) = g x) (x : X) :
    Function.Surjective (FundamentalGroup.map p x) := by
  intro l
  obtain ⟨γ⟩ := l
  let γ' := (γ.map e.continuous).cast (eq x).symm (eq x).symm
  obtain ⟨r,hr⟩ := h.lift γ'
  let a : C(Y,Z) := ⟨e.symm,e.symm.continuous⟩
  have he (z : X) : p z = a (g z) := by
    rw [← eq z]
    exact (e.symm_apply_apply _).symm
  have hom := hr.map a
  have back : ((r.map g.continuous).map a.continuous).cast (he x) (he x) =
      r.map p.continuous := Path.ext (funext fun s => (he (r s)).symm)
  have last : (γ'.map a.continuous).cast (he x) (he x) = γ :=
    Path.ext (funext fun s => e.symm_apply_apply (γ s))
  suffices h' : (r.map p.continuous).Homotopic γ from
    ⟨FundamentalGroup.fromPath (.mk r),
      congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr h')⟩
  obtain ⟨H⟩ := hom
  have result := H.pathCast (he x) (he x)
  rw [back,last] at result
  exact ⟨result⟩
end WhiteheadDirect
namespace WhiteheadDirect.Simplices
open Set Topology
variable {J T : Type*} (D : Simplices J T)
def sets (i : J) : Set T := {t | i ∈ D.face t}
theorem sets_ne (i : J) : (D.sets i).Nonempty := D.cover i
variable [Fintype J]
theorem supported (y : Nerve D.sets) (t : T)
    (hz : ∀ i, i ∉ D.face t → y.val i = 0) : y.val ∈ D.simplex t := by
  refine ⟨y.property.1, ?_, hz⟩
  exact (Finset.sum_subset (Finset.subset_univ (D.face t)) (fun i _ => hz i)).trans
    y.property.2.1
def toNerve (x : D.Space) : Nerve D.sets := by
  refine ⟨x.val, ?_⟩
  obtain ⟨t,hx,hs,hz⟩ := x.property
  refine ⟨hx, ?_, t, fun i h => by_contra fun hn => h (hz i hn)⟩
  exact (Finset.sum_subset (Finset.subset_univ (D.face t)) (fun i _ => hz i)).symm.trans hs
def ofNerve (y : Nerve D.sets) : D.Space := by
  refine ⟨y.val, ?_⟩
  obtain ⟨t,ht⟩ := y.property.2.2
  exact ⟨t,D.supported y t (fun i hi => by_contra fun hn => hi (ht _ hn))⟩
theorem continuous_ofNerve : Continuous D.ofNerve := by
  let piece (a : Set.range D.face) := {y : Nerve D.sets | ∀ i, i ∉ a.val → y.val i = 0}
  have closed (a : Set.range D.face) : IsClosed (piece a) := by
    unfold piece
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => ?_
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  have cov : (⋃ a, piece a) = univ := by
    apply Set.iUnion_eq_univ_iff.mpr
    intro y
    obtain ⟨t,ht⟩ := y.property.2.2
    exact ⟨⟨D.face t,t,rfl⟩,fun i hi => by_contra fun hn => hi (ht _ hn)⟩
  rw [← continuousOn_univ, ← cov]
  refine (locallyFinite_of_finite piece).continuousOn_iUnion closed ?_
  rintro ⟨_,t,rfl⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  let r (y : piece ⟨D.face t,t,rfl⟩) : D.simplex t :=
    ⟨y.val.val,D.supported y.val t y.property⟩
  have h : Continuous r := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact (D.continuous_chart t).comp h
def nerve : D.Space ≃ₜ Nerve D.sets where
  toFun := D.toNerve
  invFun := D.ofNerve
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := D.continuous_val.subtype_mk _
  continuous_invFun := D.continuous_ofNerve
@[simp] theorem nerve_val (x : D.Space) : (D.nerve x).val = x.val := rfl
@[simp] theorem nerve_symm_val (y : Nerve D.sets) : (D.nerve.symm y).val = y.val := rfl
@[simp] theorem nerve_mem_star (x : D.Space) (i : J) :
    D.nerve x ∈ Nerve.star D.sets i ↔ x ∈ D.star i := Iff.rfl
theorem two {K : Type} [Fintype K] (S : Simplices K T) : Nerve.Two S.sets := by
  intro y
  obtain ⟨t,h⟩ := y.property.2.2
  have sub : {i | 0 < y.val i} ⊆ (S.face t : Set K) := fun i hi => h i (ne_of_gt hi)
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_coe_finset _).le.trans (S.small t))
end WhiteheadDirect.Simplices
namespace WhiteheadDirect.Simplices
open Set Topology
open scoped Classical
variable {K L J T : Type*} (D : Simplices K L) (M : Simplices J T)
structure Inclusion where
  vertex : K → J
  inj : Function.Injective vertex
  faces : ∀ l, ∃ t, ∀ i, i ∈ D.face l → vertex i ∈ M.face t
namespace Inclusion
variable {D M} (e : D.Inclusion M)
def extend (w : K → ℝ) (i : J) : ℝ :=
  if h : ∃ k, e.vertex k = i then w h.choose else 0
theorem on_vertex (w : K → ℝ) (k : K) : e.extend w (e.vertex k) = w k := by
  have h : ∃ j, e.vertex j = e.vertex k := ⟨k,rfl⟩
  rw [extend,dif_pos h,e.inj h.choose_spec]
theorem outside (w : K → ℝ) (i : J) (h : i ∉ range e.vertex) : e.extend w i = 0 :=
  dif_neg h
theorem in_simplex (l : L) (t : T) (sub : ∀ i, i ∈ D.face l → e.vertex i ∈ M.face t)
    {w : K → ℝ} (hw : w ∈ D.simplex l) : e.extend w ∈ M.simplex t := by
  have off (i) (hi : i ∉ (D.face l).image e.vertex) : e.extend w i = 0 := by
    by_cases hr : i ∈ range e.vertex
    · obtain ⟨k,rfl⟩ := hr
      rw [e.on_vertex]
      exact hw.2.2 k (fun h => hi (Finset.mem_image.mpr ⟨k,h,rfl⟩))
    exact e.outside w _ hr
  have inc : (D.face l).image e.vertex ⊆ M.face t := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact sub k hk
  refine ⟨fun i => ?_,?_,fun i hi => off i (fun h => hi (inc h))⟩
  · unfold extend
    split
    · exact hw.1 _
    · exact le_rfl
  · rw [← Finset.sum_subset inc (fun i _ h => off i h),Finset.sum_image e.inj.injOn]
    simpa only [e.on_vertex] using hw.2.1
def map : C(D.Space,M.Space) := by
  let f (z : D.Space) : M.Space := ⟨e.extend z.val,by
    obtain ⟨l,hl⟩ := z.property
    obtain ⟨t,ht⟩ := e.faces l
    exact ⟨t,e.in_simplex l t ht hl⟩⟩
  refine ⟨f,D.quotient.continuous_iff.mpr (continuous_sigma_iff.mpr fun l => ?_)⟩
  obtain ⟨t,ht⟩ := e.faces l
  let g (x : D.simplex l) : M.simplex t := ⟨e.extend x.val,e.in_simplex l t ht x.property⟩
  have cg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    unfold extend
    split
    · exact (continuous_apply _).comp continuous_subtype_val
    · exact continuous_const
  exact (M.continuous_chart t).comp cg
theorem map_val (z : D.Space) : (e.map z).val = e.extend z.val := rfl
def trans {A B : Type*} {N : Simplices A B} (d : M.Inclusion N) :
    D.Inclusion N := by
  refine ⟨d.vertex ∘ e.vertex,d.inj.comp e.inj,?_⟩
  intro l
  obtain ⟨t,ht⟩ := e.faces l
  obtain ⟨s,hs⟩ := d.faces t
  exact ⟨s,fun i hi => hs _ (ht i hi)⟩
end Inclusion
end WhiteheadDirect.Simplices
namespace WhiteheadDirect.Simplices
open Set Topology
variable {J T : Type*} (D : Simplices J T)
theorem finite_support (K : Set D.Space) (h : IsCompact K) :
    {i : J | ∃ y ∈ K, y ∈ D.star i}.Finite := by
  let A := {i : J | ∃ y ∈ K, y ∈ D.star i}
  choose x hx hit using fun i : A => i.property
  have closed (S : Set D.Space) (hs : S ⊆ range x) : IsClosed S := by
    rw [← isOpen_compl_iff]
    change IsOpen (D.q ⁻¹' Sᶜ)
    rw [preimage_compl,isOpen_compl_iff,isClosed_sigma_iff]
    intro t
    change IsClosed (D.chart t ⁻¹' S)
    have inj : Function.Injective (D.chart t) :=
      fun y z hy => Subtype.ext (congrArg Space.val hy)
    have finite : ((Subtype.val : A → J) ⁻¹' ↑(D.face t)).Finite :=
      (D.face t).finite_toSet.preimage Subtype.val_injective.injOn
    apply Set.Finite.isClosed
    refine ((finite.image x).preimage inj.injOn).subset ?_
    intro z hz
    obtain ⟨i,hi⟩ := hs hz
    refine ⟨i,?_,hi⟩
    have pos := hit i
    rw [hi] at pos
    exact by_contra fun hn => ne_of_gt pos (z.property.2.2 i.val hn)
  have disc : IsDiscrete (range x) := by
    refine ⟨discreteTopology_iff_forall_isClosed.mpr ?_⟩
    intro S
    have sub : Subtype.val '' S ⊆ range x := by
      rintro _ ⟨z,_,rfl⟩
      exact z.property
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using
      (closed _ sub).preimage (continuous_subtype_val : Continuous (Subtype.val : range x → D.Space))
  have points := (h.of_isClosed_subset (closed _ Subset.rfl) (range_subset_iff.mpr hx)).finite disc
  have each (z : D.Space) (_ : z ∈ range x) : {i | z ∈ D.star i}.Finite := by
    obtain ⟨t,ht⟩ := D.support z
    exact (D.face t).finite_toSet.subset fun i hi => ht i hi
  refine (points.biUnion each).subset ?_
  intro i hi
  let a : A := ⟨i,hi⟩
  exact mem_iUnion₂.mpr ⟨x a,mem_range_self a,hit a⟩
end WhiteheadDirect.Simplices
namespace WhiteheadDirect.Simplices
open Set Topology
open scoped Classical
variable {K L J T : Type*} (D : Simplices K L) (M : Simplices J T)
abbrev Parts {K : Type} (f : K → J) :=
  {s : Finset K // s.Nonempty ∧ ∃ t, ∀ i ∈ s, f i ∈ M.face t}
def part {K : Type} (f : K → J) (inj : Function.Injective f) : Simplices K (M.Parts f) where
  face := Subtype.val
  cover i := by
    obtain ⟨t,hi⟩ := M.cover (f i)
    exact ⟨⟨{i},Finset.singleton_nonempty _,t,fun j hj => by
      rwa [Finset.mem_singleton.mp hj]⟩,Finset.mem_singleton_self _⟩
  small s := by
    obtain ⟨t,ht⟩ := s.property.2
    have le : s.val.image f ⊆ M.face t := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
      exact ht _ hk
    simpa only [Finset.card_image_of_injective _ inj] using
      (Finset.card_le_card le).trans (M.small t)
def partInclusion {K : Type} (f : K → J) (inj : Function.Injective f) :
    (M.part f inj).Inclusion M := ⟨f,inj,fun s => s.property.2⟩
private theorem restrict_coords {K : Type} [Fintype K] (f : K → J) (inj : Function.Injective f)
    (y : M.Space) (sub : ∀ i, y ∈ M.star i → i ∈ range f) :
    (fun k => y.val (f k)) ∈ Nerve (M.part f inj).sets := by
  obtain ⟨t,nonneg,sum,off⟩ := y.property
  let s := Finset.univ.filter (fun k => f k ∈ M.face t)
  have miss (i : J) (hi : i ∉ range f) : y.val i = 0 :=
    le_antisymm (not_lt.mp fun hp => hi (sub _ hp)) (nonneg i)
  have inc : s.image f ⊆ M.face t := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hk).2
  have eq : ∑ k, y.val (f k) = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun k hk hn =>
      off (f k) (fun h => hn (Finset.mem_filter.mpr ⟨hk,h⟩)))]
    rw [← Finset.sum_image inj.injOn (f := y.val)]
    exact (Finset.sum_subset inc (fun i hi hn => miss i (by
      rintro ⟨k,rfl⟩
      exact hn (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)))).trans sum
  have mem (k : K) (hk : y.val (f k) ≠ 0) : k ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by_contra fun h => hk (off _ h)⟩
  obtain ⟨i,hi⟩ := M.covered y
  obtain ⟨k,rfl⟩ := sub i hi
  exact ⟨fun _ => nonneg _,eq,⟨s,⟨k,mem k (ne_of_gt hi)⟩,t,
    fun _ h => (Finset.mem_filter.mp h).2⟩,mem⟩
theorem finite_map {X : Type*} [TopologicalSpace X] [CompactSpace X] (g : C(X,M.Space)) :
    ∃ (K L : Type) (_ : Fintype K) (_ : Finite L) (S : Simplices K L)
      (e : S.Inclusion M) (p : C(X,Nerve S.sets)), ∀ x, e.map (S.nerve.symm (p x)) = g x := by
  let R := {i : J | ∃ y ∈ range g, y ∈ M.star i}
  have fin : R.Finite := M.finite_support _ (isCompact_range g.continuous)
  let : Finite R := fin
  let e := (Finite.equivFin R).symm
  let f := Subtype.val ∘ e
  have inj := Subtype.val_injective.comp e.injective
  have sub (x : X) (i : J) (hi : g x ∈ M.star i) : i ∈ range f := by
    let j : R := ⟨i,g x,mem_range_self x,hi⟩
    exact ⟨e.symm j,congrArg Subtype.val (e.apply_symm_apply j)⟩
  let S := M.part f inj
  let p : C(X,Nerve S.sets) := ⟨fun x => ⟨_,M.restrict_coords f inj (g x) (sub x)⟩,
    (continuous_pi fun k => (continuous_apply (f k)).comp
      (M.continuous_val.comp g.continuous)).subtype_mk _⟩
  let d := M.partInclusion f inj
  refine ⟨_,M.Parts f,_,inferInstance,S,d,p,?_⟩
  intro x
  apply Space.ext
  funext i
  rw [d.map_val]
  by_cases h : i ∈ range d.vertex
  · obtain ⟨k,rfl⟩ := h
    rw [d.on_vertex]
    rfl
  · rw [d.outside _ _ h]
    obtain ⟨_,nn,_⟩ := (g x).property
    exact le_antisymm (nn i) (not_lt.mp fun hp => h (sub x i hp))
end WhiteheadDirect.Simplices
namespace WhiteheadDirect.Mesh
open Set
variable {X Y : Type*} {K : Type} {J : Type*}
abbrev order [LinearOrder J] (f : K → J) (inj : Function.Injective f) : LinearOrder K :=
  LinearOrder.lift' f inj
theorem strict [LinearOrder J] (f : K → J) (inj : Function.Injective f) :
    letI := order f inj
    StrictMono f := by
  let := order f inj
  exact fun _ _ h => h
end WhiteheadDirect.Mesh
namespace WhiteheadDirect.Mesh
open Set
variable {X J : Type*} [LinearOrder J] (U : J → Set X)
theorem alternating (h : OrderThree U) (w : F U → ℤ) :
    ∃ c : J → J → J → ℤ,
      (∀ t : F U, c t.val.1 t.val.2.1 t.val.2.2 = w t) ∧
      (∀ i j k, c j i k = -c i j k) ∧ (∀ i j k, c i k j = -c i j k) ∧
      ∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
        c j k l - c i k l + c i j l - c i j k = 0 := by
  classical
  let p (i j k : J) := if ht : i < j ∧ j < k ∧ (U i ∩ U j ∩ U k).Nonempty
    then w ⟨(i,j,k),ht⟩ else 0
  let c (i j k : J) := p i j k - p i k j + p j k i - p j i k + p k i j - p k j i
  have fst (i j k : J) : c j i k = -c i j k := by unfold c; abel
  have snd (i j k : J) : c i k j = -c i j k := by unfold c; abel
  refine ⟨c,?_,fst,snd,?_⟩
  · rintro ⟨⟨i,j,k⟩,ht⟩
    change i < j ∧ j < k ∧ (U i ∩ U j ∩ U k).Nonempty at ht
    simp [c,p,ht,ht.1.not_gt,ht.2.1.not_gt,(ht.1.trans ht.2.1).not_gt]
  · have d₁ (i j : J) : c i i j = 0 := by linarith [fst i i j]
    have d₂ (i j : J) : c i j j = 0 := by linarith [snd i j j]
    have d₃ (i j : J) : c i j i = 0 := by rw [snd i i j,d₁,neg_zero]
    intro i j k l x hi hj hk hl
    rcases h i j k l x hi hj hk hl with rfl|rfl|rfl|rfl|rfl|rfl
    · simp [d₁]
    · simp [d₁,d₃,fst i j l]
    · rw [d₃,d₃,snd j i k,fst i j k]
      abel
    · simp [d₁,d₂]
    · rw [d₃,d₂,snd i j k]
      abel
    · simp [d₂]
theorem orient {G : Type*} [Group G] (f : E U → G)
    (law : ∀ t, f (bc U t) * f (ab U t) = f (ac U t)) :
    ∃ g : J → J → G, (∀ e : E U, g (a U e) (b U e) = f e) ∧
      ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k * g i j = g i k := by
  classical
  let p (i j : J) := if he : i < j ∧ (U i ∩ U j).Nonempty then f ⟨(i,j),he⟩ else 1
  let g (i j : J) := (p j i)⁻¹ * p i j
  have agree (e : E U) : g (a U e) (b U e) = f e := by
    rcases e with ⟨⟨i,j⟩,he⟩
    change i < j ∧ (U i ∩ U j).Nonempty at he
    simp [g,p,a,b,he,he.1.not_gt]
  have rev (i j : J) : g j i = (g i j)⁻¹ := by simp [g]
  have swap₁ (i j k : J) (e : g j k * g i j = g i k) :
      g i k * g j i = g j k := by
    rw [← e,rev i j,mul_inv_cancel_right]
  have swap₂ (i j k : J) (e : g j k * g i j = g i k) :
      g k j * g i k = g i j := by
    rw [← e,rev j k,inv_mul_cancel_left]
  refine ⟨g,agree,?_⟩
  intro i j k x hi hj hk
  have sorted (u v w : J) (hu : x ∈ U u) (hv : x ∈ U v) (hw : x ∈ U w)
      (uv : u ≤ v) (vw : v ≤ w) : g v w * g u v = g u w := by
    rcases uv.eq_or_lt with rfl|e
    · simp [g]
    rcases vw.eq_or_lt with rfl|e'
    · simp [g]
    let t : F U := ⟨(u,v,w),e,e',x,⟨hu,hv⟩,hw⟩
    change g (a U (bc U t)) (b U (bc U t)) * g (a U (ab U t)) (b U (ab U t)) =
      g (a U (ac U t)) (b U (ac U t))
    rw [agree,agree,agree,law]
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact sorted i j k hi hj hk ij jk
    rcases le_total i k with ik|ki
    · exact swap₂ _ _ _ (sorted i k j hi hk hj ik kj)
    · exact swap₂ _ _ _ (swap₁ _ _ _ (sorted k i j hk hi hj ki ij))
  · rcases le_total i k with ik|ki
    · exact swap₁ _ _ _ (sorted j i k hj hi hk ji ik)
    rcases le_total j k with jk|kj
    · exact swap₁ _ _ _ (swap₂ _ _ _ (sorted j k i hj hk hi jk ki))
    · exact swap₁ _ _ _ (swap₂ _ _ _ (swap₁ _ _ _ (sorted k j i hk hj hi kj ji)))
end WhiteheadDirect.Mesh
namespace WhiteheadDirect
open Set Topology
variable {X J G : Type*} [TopologicalSpace X] [Group G]
private structure FlatPoint (X G : Type*) where
  base : X
  num : G
private abbrev flatTopology (U : J → Set X) (op : ∀ i, IsOpen (U i))
    (s : J → G → X → FlatPoint X G) : TopologicalSpace (FlatPoint X G) where
  IsOpen T := ∀ i a, IsOpen {x | x ∈ U i ∧ s i a x ∈ T}
  isOpen_univ := by
    intro i a
    simpa using op i
  isOpen_inter := by
    intro S T hS hT i a
    convert (hS i a).inter (hT i a) using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff]
    tauto
  isOpen_sUnion := by
    intro S hS i a
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx, hx'⟩
    obtain ⟨T, ht, h⟩ := Set.mem_sUnion.mp hx'
    exact Filter.mem_of_superset ((hS T ht i a).mem_nhds (show x ∈ _ from ⟨hx,h⟩))
      fun _ hy => ⟨hy.1, Set.mem_sUnion.mpr ⟨T,ht,hy.2⟩⟩
variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
theorem flatLocal (U : J → Set X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (g : J → J → G)
    (law : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k * g i j = g i k) :
    ∃ p : J → X → G,
      (∀ i x, x ∈ U i → ∃ D : Set X, IsOpen D ∧ x ∈ D ∧ ∀ y ∈ D, p i y = p i x) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → p j x = g i j * p i x := by
  choose c hc using cov
  let s (i : J) (a : G) (x : X) : FlatPoint X G := ⟨x, (g (c x) i)⁻¹ * a⟩
  let coord (i : J) (z : FlatPoint X G) := g (c z.base) i * z.num
  let proj : FlatPoint X G → X := FlatPoint.base
  let sheet (i : J) (a : G) := {z | proj z ∈ U i ∧ coord i z = a}
  have section_coord (i : J) (a : G) (x : X) : coord i (s i a x) = a :=
    mul_inv_cancel_left _ _
  have trans (z : FlatPoint X G) (i j : J) (hi : proj z ∈ U i) (hj : proj z ∈ U j) :
      coord j z = g i j * coord i z := by
    dsimp only [coord]
    rw [← mul_assoc, law _ _ _ z.base (hc _) hi hj]
  let : TopologicalSpace (FlatPoint X G) := flatTopology U op s
  have sheet_open (i : J) (a : G) : IsOpen (sheet i a) := by
    intro j b
    change IsOpen {x | x ∈ U j ∧ x ∈ U i ∧ coord i (s j b x) = a}
    by_cases h : g j i * b = a
    · convert (op j).inter (op i) using 1
      ext x
      exact ⟨fun hx => ⟨hx.1,hx.2.1⟩, fun hx =>
        ⟨hx.1,hx.2, by rw [trans _ j i hx.1 hx.2, section_coord, h]⟩⟩
    · convert (isOpen_empty : IsOpen (∅ : Set X)) using 1
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hj,hi,e⟩
      rw [trans _ j i hj hi, section_coord] at e
      exact h e
  have cover : IsCoveringMap proj := by
    intro x
    let i := c x
    have sur (a : G) : SurjOn proj (sheet i a) (U i) :=
      fun y hy => ⟨s i a y, ⟨hy, section_coord i a y⟩, rfl⟩
    have inj (a : G) : InjOn proj (sheet i a) := by
      rintro ⟨y,b⟩ ⟨_,hb⟩ ⟨z,d⟩ ⟨_,hd⟩ he
      change y = z at he
      subst z
      exact congrArg (FlatPoint.mk y) (mul_left_cancel (a := g (c y) i) (hb.trans hd.symm))
    have disj : Pairwise (Function.onFun Disjoint (sheet i)) := by
      intro a b hab
      exact Set.disjoint_left.mpr fun _ ha hb => hab (ha.2.symm.trans hb.2)
    have all : proj ⁻¹' U i ⊆ ⋃ a, sheet i a :=
      fun z hz => mem_iUnion.mpr ⟨coord i z,hz,rfl⟩
    have opened (a : G) {D : Set X} (hd : D ⊆ U i) :
        IsOpen D ↔ IsOpen (proj ⁻¹' D ∩ sheet i a) := by
      constructor
      · intro h
        have hp : IsOpen (proj ⁻¹' D) := fun j _ => (op j).inter h
        exact hp.inter (sheet_open i a)
      · intro h
        convert h i a using 1
        ext y
        exact ⟨fun hy => ⟨hd hy,hy,hd hy,section_coord i a y⟩, fun hy => hy.2.1⟩
    let : Nonempty (X → FlatPoint X G) := ⟨fun y => ⟨y,1⟩⟩
    let : TopologicalSpace G := ⊥
    let : DiscreteTopology G := ⟨rfl⟩
    refine (IsEvenlyCovered.of_trivialization (t :=
      IsOpen.trivializationDiscrete (sheet i) (U i) (op i) opened inj sur disj all)
      ?_).to_isEvenlyCovered_preimage
    rw [IsOpen.trivializationDiscrete_baseSet]
    exact hc x
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨L, ⟨_, hL⟩, _⟩ := cover.existsUnique_continuousMap_lifts
    (ContinuousMap.id X) x₀ ⟨x₀,1⟩ rfl
  have base (x : X) : proj (L x) = x := congrFun hL x
  refine ⟨fun i x => coord i (L x), ?_, ?_⟩
  · intro i x hx
    refine ⟨L ⁻¹' sheet i (coord i (L x)), (sheet_open i _).preimage L.continuous,
      ⟨(base x).symm ▸ hx,rfl⟩,fun _ hy => hy.2⟩
  · intro i j x hi hj
    exact trans _ i j ((base x).symm ▸ hi) ((base x).symm ▸ hj)
theorem flatGlobal (U : J → Set X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (g : J → J → G)
    (law : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k → g j k * g i j = g i k)
    (conn : ∀ i, IsConnected (U i)) :
    ∃ q : J → G, ∀ i j x, x ∈ U i → x ∈ U j → q j = g i j * q i := by
  obtain ⟨p,hp,ht⟩ := flatLocal U op cov g law
  choose a ha using fun i => (conn i).nonempty
  have constant (i : J) (x : X) (hx : x ∈ U i) : p i (a i) = p i x := by
    let : ConnectedSpace (U i) := isConnected_iff_connectedSpace.mp (conn i)
    have h : IsLocallyConstant (fun y : U i => p i y.val) := by
      apply (IsLocallyConstant.iff_exists_open _).mpr
      intro y
      obtain ⟨D,hd,hy,h⟩ := hp i y y.property
      exact ⟨Subtype.val ⁻¹' D,hd.preimage continuous_subtype_val,hy,fun z hz => h z hz⟩
    exact h.apply_eq_of_preconnectedSpace ⟨a i, ha i⟩ ⟨x,hx⟩
  refine ⟨fun i => p i (a i), ?_⟩
  intro i j x hi hj
  dsimp only
  rw [constant i x hi, constant j x hj, ht i j x hi hj]
end WhiteheadDirect
namespace WhiteheadDirect.Mesh
open Set Topology CyclicTowers.Presentation
variable {X : Type*} {J : Type u} [TopologicalSpace X] (U : J → Set X) (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i) (conn : ∀ i, IsConnected (U i)) (v : J)
include op cov conn in
theorem propagate [PreconnectedSpace X] (R : J → Prop) (start : R v)
    (step : ∀ i j x, x ∈ U i → x ∈ U j → R i → R j) (j : J) : R j := by
  let S := {x | ∃ i, x ∈ U i ∧ R i}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨i,hi,hr⟩
    exact Filter.mem_of_superset ((op i).mem_nhds hi) fun y hy => ⟨i,hy,hr⟩
  have hc : IsClosed S := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨i,hi⟩ := cov x
    refine Filter.mem_of_superset ((op i).mem_nhds hi) ?_
    rintro y hy ⟨k,hk,hr⟩
    exact hx ⟨i,hi,step k i y hk hy hr⟩
  obtain ⟨x,hx⟩ := (conn v).nonempty
  have whole : S = univ := (show IsClopen S from ⟨hc,ho⟩).eq_univ ⟨x,v,hx,start⟩
  obtain ⟨y,hy⟩ := (conn j).nonempty
  obtain ⟨k,hk,hr⟩ := show y ∈ S by rw [whole]; exact mem_univ _
  exact step k j y hk hy hr
variable [LinearOrder J]
private def Reaches (i : J) : Prop :=
  ∃ w : FreeGroup (E U),
    (incidence (a U) (b U) w).toAdd = Finsupp.single i 1 - Finsupp.single v 1 ∧
    ∀ (G : Type u) [Group G] (m : FreeGroup (E U) →* G) (q : J → G),
      (∀ e, q (b U e) = m (FreeGroup.of e) * q (a U e)) → q i = m w * q v
omit [TopologicalSpace X] in
private theorem reach_next (i j : J) (x : X) (hi : x ∈ U i) (hj : x ∈ U j)
    (r : Reaches U v i) : Reaches U v j := by
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨w,hw,eval⟩ := r
    let e : E U := ⟨(i,j),h,x,hi,hj⟩
    refine ⟨FreeGroup.of e * w,?_,?_⟩
    · rw [map_mul,toAdd_mul,hw]
      simp [incidence,a,b,e]
    · intro G _ m q eq
      rw [map_mul,mul_assoc,← eval G m q eq]
      exact eq e
  · exact r
  · obtain ⟨w,hw,eval⟩ := r
    let e : E U := ⟨(j,i),h,x,hj,hi⟩
    refine ⟨(FreeGroup.of e)⁻¹ * w,?_,?_⟩
    · rw [map_mul,toAdd_mul,hw]
      simp [incidence,a,b,e]
    · intro G _ m q eq
      have he : q i = m (FreeGroup.of e) * q j := eq e
      rw [map_mul,map_inv,mul_assoc,← eval G m q eq,he,inv_mul_cancel_left]
include op cov conn in
theorem paths [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] :
    ∃ path : {i : J // i ≠ v} → FreeGroup (E U),
      (∀ i, (incidence (a U) (b U) (path i)).toAdd =
        Finsupp.single i.val 1 - Finsupp.single v 1) ∧
      Subsingleton (Old (Sum.elim (rel U) path)) := by
  have base : Reaches U v v := ⟨1,by simp,by intros; simp⟩
  have all := propagate U op cov conn v (Reaches U v) base (reach_next U v)
  choose path inc eval using fun i : {i : J // i ≠ v} => all i.val
  refine ⟨path,inc,?_⟩
  let r := Sum.elim (rel U) path
  let m := PresentedGroup.mk (range r)
  have killed (i) : m (r i) = 1 := PresentedGroup.one_of_mem (mem_range_self i)
  let f (e : E U) := m (FreeGroup.of e)
  have law (t : F U) : f (bc U t) * f (ab U t) = f (ac U t) := by
    have h : m (rel U t) = 1 := killed (.inl t)
    rw [rel,triangle,map_mul,map_mul,map_inv,inv_mul_eq_one] at h
    exact h.symm
  obtain ⟨g,agree,cocycle⟩ := orient U f law
  obtain ⟨q,hq⟩ := flatGlobal U op cov g cocycle conn
  have eq (e : E U) : q (b U e) = m (FreeGroup.of e) * q (a U e) := by
    obtain ⟨x,hi,hj⟩ := e.property.2
    exact (hq (a U e) (b U e) x hi hj).trans (by rw [agree])
  have constant (i : J) : q i = q v := by
    by_cases h : i = v
    · rw [h]
    let j : {i : J // i ≠ v} := ⟨i,h⟩
    have k : m (path j) = 1 := killed (.inr j)
    exact (eval j _ m q eq).trans (by rw [k,one_mul])
  have trivial : m = 1 := by
    refine FreeGroup.ext_hom _ _ fun e => ?_
    have he := eq e
    rw [constant,constant (a U e)] at he
    exact mul_right_cancel (he.symm.trans (one_mul _).symm)
  constructor
  intro u w
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective _ u
  obtain ⟨y,rfl⟩ := PresentedGroup.mk_surjective _ w
  change m x = m y
  rw [trivial]
  rfl
end WhiteheadDirect.Mesh
namespace WhiteheadDirect
open CyclicTowers.Presentation Multiplicative
section
variable {V E F : Type*} (a b : E → V) (x y z : F → E) (v : V) (path : {i : V // i ≠ v} → FreeGroup E) (hx : ∀ j, a (x j) = a (z j)) (hxy : ∀ j, b (x j) = a (y j)) (hy : ∀ j, b (y j) = b (z j)) (hp : ∀ i, (incidence a b (path i)).toAdd =
      Finsupp.single i.val 1 - Finsupp.single v 1) (hw : ∀ w : F → ℤ, ∃ d : E → ℤ, ∀ j, -d (z j) + (d (y j) + d (x j)) = w j)
include hx hxy hy in
theorem incidence_triangle (j : F) : (incidence a b (triangle x y z j)).toAdd = 0 := by
  simp [incidence,triangle,hx,hxy,hy]
include hx hxy hy hp hw in
theorem triangle_weights (w : F ⊕ {i : V // i ≠ v} → ℤ) :
    ∃ c : E → ℤ, ∀ i, weight c (Sum.elim (triangle x y z) path i) = ofAdd (w i) := by
  classical
  obtain ⟨d,hd⟩ := hw (fun j => w (.inl j))
  let p (u : V) := if h : u ≠ v then w (.inr ⟨u,h⟩) - (weight d (path ⟨u,h⟩)).toAdd else 0
  let L := Finsupp.linearCombination ℤ p
  let q := weight d * (AddMonoidHom.toMultiplicative L.toAddMonoidHom).comp (incidence a b)
  let c (e : E) := (q (FreeGroup.of e)).toAdd
  have eq : weight c = q := by
    refine FreeGroup.ext_hom _ _ fun e => ?_
    rw [weight_of]
    rfl
  refine ⟨c,fun i => ?_⟩
  rw [eq]
  apply Multiplicative.toAdd.injective
  change (weight d _).toAdd + L (incidence a b _).toAdd = w i
  cases i with
  | inl j =>
    rw [Sum.elim_inl,incidence_triangle a b x y z hx hxy hy j,map_zero,add_zero]
    simpa [triangle] using hd j
  | inr i =>
    rw [Sum.elim_inr,hp,map_sub]
    simp [L,p,i.property]
include hx hxy hy hp hw in
theorem triangle_boundary :
    Function.Injective (boundary ℤ (Sum.elim (triangle x y z) path)) := by
  classical
  choose c hc using fun j => triangle_weights a b x y z v path hx hxy hy hp hw
    (fun i => if i = j then 1 else 0)
  apply Deletion.injective_of_coordinates _ c
  intro i j
  by_cases h : i = j <;> simpa [h] using hc j i
end
end WhiteheadDirect
namespace WhiteheadDirect.Mesh
open CyclicTowers.Presentation
variable {X Y : Type*} {I : Type} {J : Type u} [LinearOrder I] [LinearOrder J] (U : I → Set X) (V : J → Set Y)
theorem ambient (f : I → J) (mono : StrictMono f)
    (refines : ∀ x, ∃ y, ∀ i, x ∈ U i → y ∈ V (f i)) {v : J}
    (path : {i : J // i ≠ v} → FreeGroup (E V))
    (hp : ∀ i, (incidence (a V) (b V) (path i)).toAdd =
      Finsupp.single i.val 1 - Finsupp.single v 1)
    (triv : Subsingleton (Old (Sum.elim (rel V) path)))
    (weights : ∀ w : F V → ℤ, ∃ d : E V → ℤ, ∀ j,
      -d (ac V j) + (d (bc V j) + d (ab V j)) = w j) :
    Ambient.{u} (Nerve.relation U) := by
  let edge (e : Nerve.Edge U id) : E V :=
    ⟨(f e.val.1,f e.val.2),mono e.property.1,by
      obtain ⟨x,h,k⟩ := e.property.2
      obtain ⟨y,hy⟩ := refines x
      exact ⟨y,hy _ h,hy _ k⟩⟩
  let face (j : Nerve.Face U id) : F V :=
    ⟨(f j.val.1,f j.val.2.1,f j.val.2.2),mono j.property.1,mono j.property.2.1,by
      obtain ⟨x,⟨h,k⟩,l⟩ := j.property.2.2
      obtain ⟨y,hy⟩ := refines x
      exact ⟨y,⟨hy _ h,hy _ k⟩,hy _ l⟩⟩
  refine Ambient.of_embedding (Nerve.relation U) (Sum.elim (rel V) path)
    (fun j => .inl (face j)) edge ?_ ?_ ?_ ?_ triv
  · intro j k h
    have e := Sum.inl.inj h
    exact Subtype.ext (Prod.ext (mono.injective (congrArg (fun t : F V => t.val.1) e))
      (Prod.ext (mono.injective (congrArg (fun t : F V => t.val.2.1) e))
        (mono.injective (congrArg (fun t : F V => t.val.2.2) e))))
  · intro j k h
    exact Subtype.ext (Prod.ext (mono.injective (congrArg (a V) h))
      (mono.injective (congrArg (b V) h)))
  · intro j
    rw [Nerve.relation, map_mul, map_inv, map_mul,
      FreeGroup.map.of, FreeGroup.map.of, FreeGroup.map.of]
    rfl
  · exact triangle_boundary (a V) (b V) (ab V) (bc V) (ac V) v path
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hp weights
end WhiteheadDirect.Mesh
namespace WhiteheadDirect.Mesh
open Set Topology
open scoped unitInterval
variable {X J : Type*}
structure Cocycle (U : J → Set X) (c : J → J → J → ℤ) : Prop where
  left : ∀ i j k, c j i k = -c i j k
  right : ∀ i j k, c i k j = -c i j k
  law : ∀ i j k l x, x ∈ U i → x ∈ U j → x ∈ U k → x ∈ U l →
    c j k l - c i k l + c i j l - c i j k = 0
def strip (c : J → J → J → ℤ) (p q a b : J) := c p a b - c p q b
def scan (c : J → J → J → ℤ) (P Q : ℕ → J) (o : J) (n : ℕ) :=
  ∑ k ∈ Finset.range n,
    strip c (if k = 0 then o else P (k-1)) (if k = 0 then o else Q (k-1)) (P k) (Q k)
namespace Cocycle
variable {U : J → Set X} {c : J → J → J → ℤ} (h : Cocycle U c)
include h
theorem dup (i j : J) : c i i j = 0 ∧ c i j j = 0 := by
  have := h.left i i j
  have := h.right i j j
  omega
theorem change {p q r a b d : J} {x : X} (hp : x ∈ U p) (hq : x ∈ U q)
    (hr : x ∈ U r) (ha : x ∈ U a) (hb : x ∈ U b) (hd : x ∈ U d) :
    strip c q r b d - strip c p r a d + strip c p q a b = c a b d - c p q r := by
  unfold strip
  linarith [h.law _ _ _ _ _ hp hq hb hd,h.law _ _ _ _ _ hp hq hr hd,
    h.law _ _ _ _ _ hp ha hb hd]
theorem double (P Q : ℕ → J) (o : J) (n : ℕ) :
    scan c (fun k => P (k / 2)) (fun k => Q (k / 2)) o (n * 2) = scan c P Q o n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    unfold scan at ih ⊢
    rw [Nat.succ_mul,Finset.sum_range_succ,Finset.sum_range_succ,ih]
    conv => rhs; rw [Finset.sum_range_succ]
    have a : (n * 2 + 1) / 2 = n := by omega
    have b : (n * 2 - 1) / 2 = n - 1 := by omega
    simp only [Nat.add_sub_cancel,a,b,Nat.mul_div_cancel _ (by decide : 0 < 2),
      Nat.succ_ne_zero,ite_false,mul_eq_zero,OfNat.ofNat_ne_zero,or_false,strip,
      (h.dup _ _).1,(h.dup _ _).2,sub_zero,add_zero]
theorem refine (P Q : ℕ → J) (o : J) {m n : ℕ} (le : n ≤ m) :
    scan c (fun k => P (k / 2^(m-n))) (fun k => Q (k / 2^(m-n))) o (2^m) =
      scan c P Q o (2^n) := by
  induction m,le using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [pow_succ 2 m, Nat.succ_sub hm,pow_succ']
    simp only [← Nat.div_div_eq_div_mul]
    exact (h.double (fun k => P (k / 2^(m-n))) (fun k => Q (k / 2^(m-n))) o (2^m)).trans ih
theorem telescope (P Q R : ℕ → J) (o : J) (n : ℕ)
    (inside : ∀ k, k < n → ∃ x,
      x ∈ U (if k = 0 then o else P (k-1)) ∧ x ∈ U (if k = 0 then o else Q (k-1)) ∧
      x ∈ U (if k = 0 then o else R (k-1)) ∧ x ∈ U (P k) ∧ x ∈ U (Q k) ∧ x ∈ U (R k)) :
    scan c Q R o n - scan c P R o n + scan c P Q o n =
      c (if n = 0 then o else P (n-1)) (if n = 0 then o else Q (n-1))
        (if n = 0 then o else R (n-1)) := by
  induction n with
  | zero => simp [scan,(h.dup _ _).1]
  | succ n ih =>
    obtain ⟨x,hp,hq,hr,ha,hb,hd⟩ := inside n n.lt_succ_self
    have he := h.change hp hq hr ha hb hd
    specialize ih (fun k hk => inside k (Nat.lt_succ_of_lt hk))
    simp only [scan,Finset.sum_range_succ,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel] at ih ⊢
    linarith
end Cocycle
end WhiteheadDirect.Mesh
namespace WhiteheadDirect.Mesh.Cocycle
open Set Topology
variable {X J A : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] {U : J → Set X} {c : J → J → J → ℤ} (h : Cocycle U c) (op : ∀ i, IsOpen (U i)) (simple : ∀ i, SimplyConnectedSpace (U i)) (conn : ∀ i j, IsPreconnected (U i ∩ U j)) (V : A → Set X) (vo : ∀ a, IsOpen (V a)) (vc : ∀ x, ∃ a, x ∈ V a) (φ : A → J) (sub : ∀ a, V a ⊆ U (φ a)) (d : A → A → ℤ) (law : ∀ a b r x, x ∈ V a → x ∈ V b → x ∈ V r →
      d b r - d a r + d a b = c (φ a) (φ b) (φ r))
include h op simple vo vc sub law
private theorem potentials (i : J) :
    ∃ p : A → U i → ℤ,
      (∀ a (x : U i), x.val ∈ V a → ∃ D : Set (U i), IsOpen D ∧ x ∈ D ∧
        ∀ y ∈ D, p a y = p a x) ∧
      ∀ a b (x : U i), x.val ∈ V a → x.val ∈ V b →
        p b x = d a b - c i (φ a) (φ b) + p a x := by
  let := simple i
  let := (op i).locallyPathConnectedSpace
  let W (a : A) : Set (U i) := Subtype.val ⁻¹' V a
  let g (a b : A) := Multiplicative.ofAdd (d a b - c i (φ a) (φ b))
  have trans (a b r : A) (x : U i) (ha : x ∈ W a) (hb : x ∈ W b) (hr : x ∈ W r) :
      g b r * g a b = g a r := by
    apply Multiplicative.toAdd.injective
    change (d b r - c i (φ b) (φ r)) + (d a b - c i (φ a) (φ b)) =
      d a r - c i (φ a) (φ r)
    linarith [law a b r x.val ha hb hr,
      h.law i (φ a) (φ b) (φ r) x.val x.property (sub a ha) (sub b hb) (sub r hr)]
  obtain ⟨p,hp,ht⟩ := flatLocal W (fun a => (vo a).preimage continuous_subtype_val)
    (fun x => vc x.val) g trans
  refine ⟨fun a x => (p a x).toAdd,?_,fun a b x ha hb =>
    congrArg Multiplicative.toAdd (ht a b x ha hb)⟩
  intro a x ha
  obtain ⟨D,od,xd,hd⟩ := hp a x ha
  exact ⟨D,od,xd,fun y hy => congrArg Multiplicative.toAdd (hd y hy)⟩
include conn in
theorem descend :
    ∃ e : J → J → ℤ, ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      e j k - e i k + e i j = c i j k := by
  choose p hp ht using h.potentials op simple V vo vc φ sub d law
  choose pick mem using vc
  let L (i j : J) : ↥(U i ∩ U j) → U i := inclusion inter_subset_left
  let R (i j : J) : ↥(U i ∩ U j) → U j := inclusion inter_subset_right
  let E (i j : J) (a : A) (x : ↥(U i ∩ U j)) :=
    c i j (φ a) + p i a (L i j x) - p j a (R i j x)
  let F (i j : J) (x : ↥(U i ∩ U j)) := E i j (pick x.val) x
  have eq (i j : J) (a : A) (x : ↥(U i ∩ U j)) (ha : x.val ∈ V a) :
      F i j x = E i j a x := by
    dsimp only [F,E]
    rw [ht i a (pick x.val) (L i j x) ha (mem x.val),
      ht j a (pick x.val) (R i j x) ha (mem x.val)]
    linarith [h.law i j (φ a) (φ (pick x.val)) x.val x.property.1 x.property.2
      (sub a ha) (sub _ (mem _))]
  have lc (i j : J) : IsLocallyConstant (F i j) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    let a := pick x.val
    obtain ⟨D,od,xd,hd⟩ := hp i a (L i j x) (mem x.val)
    obtain ⟨B,ob,xb,hb⟩ := hp j a (R i j x) (mem x.val)
    have cl : Continuous (L i j) := continuous_inclusion _
    have cr : Continuous (R i j) := continuous_inclusion _
    refine ⟨Subtype.val ⁻¹' V a ∩ L i j ⁻¹' D ∩ R i j ⁻¹' B,
      (((vo a).preimage continuous_subtype_val).inter (od.preimage cl)).inter (ob.preimage cr),
      ⟨⟨mem x.val,xd⟩,xb⟩,?_⟩
    rintro y ⟨⟨hy,yd⟩,yb⟩
    rw [eq i j a y hy,eq i j a x (mem x.val)]
    dsimp only [E]
    rw [hd _ yd,hb _ yb]
  let (i j : J) : PreconnectedSpace ↥(U i ∩ U j) :=
    isPreconnected_iff_preconnectedSpace.mp (conn i j)
  choose e he using fun i j => (lc i j).exists_eq_const
  have value (i j : J) (a : A) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (ha : x ∈ V a) :
      e i j = c i j (φ a) + p i a ⟨x,hi⟩ - p j a ⟨x,hj⟩ :=
    (congrFun (he i j) ⟨x,hi,hj⟩).symm.trans (eq i j a ⟨x,hi,hj⟩ ha)
  refine ⟨e,fun i j k x hi hj hk => ?_⟩
  let a := pick x
  have ha : x ∈ V a := mem x
  rw [value j k a x hj hk ha,value i k a x hi hk ha,value i j a x hi hj ha]
  linarith [h.law i j k (φ a) x hi hj hk (sub a ha)]
end WhiteheadDirect.Mesh.Cocycle
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]
theorem trackCover (U : J → Set Y) (op : ∀ i, IsOpen (U i))
    (cov : ∀ y, ∃ i, y ∈ U i) (H : C(I × X,Y)) (x : X) :
    ∃ (V : Set X) (n : ℕ) (p : ℕ → J), IsOpen V ∧ x ∈ V ∧
      ∀ k : ℕ, k < 2 ^ n → ∀ t : I, (k : ℝ) ≤ (t : ℝ) * (2 : ℝ)^n →
        (t : ℝ) * (2 : ℝ)^n ≤ (k : ℝ) + 1 → ∀ y ∈ V, H (t,y) ∈ U (p k) := by
  let c (i : J) := {t : I | H (t,x) ∈ U i}
  have o (i : J) : IsOpen (c i) :=
    (op i).preimage (H.continuous.comp (continuous_id.prodMk continuous_const))
  have cover : univ ⊆ ⋃ i, c i := fun t _ => mem_iUnion.mpr (cov (H (t,x)))
  obtain ⟨δ,hδ,ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ o cover
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 / δ) (show (1 : ℝ) < 2 by norm_num)
  have size := (div_lt_iff₀ hδ).mp hn
  let K (k : ℕ) : Set I := {t | (k : ℝ) ≤ (t : ℝ) * (2 : ℝ)^n ∧
    (t : ℝ) * (2 : ℝ)^n ≤ (k : ℝ) + 1}
  have compact (k : ℕ) : IsCompact (K k) := by
    have hc : Continuous (fun t : I => (t : ℝ) * (2 : ℝ)^n) := by fun_prop
    exact ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)).isCompact
  have within (k : ℕ) : ∃ i, K k ⊆ c i := by
    by_cases h : (K k).Nonempty
    · obtain ⟨s,hs₀,hs₁⟩ := h
      obtain ⟨i,hi⟩ := ball s (mem_univ _)
      refine ⟨i,Subset.trans ?_ hi⟩
      rintro t ⟨ht₀,ht₁⟩
      rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
      constructor <;> apply (mul_lt_mul_iff_left₀ (show 0 < (2 : ℝ)^n by positivity)).mp <;>
        linarith
    · obtain ⟨i,_⟩ := cov (H (0,x))
      exact ⟨i,fun t ht => (h ⟨t,ht⟩).elim⟩
  have tube (k : ℕ) : ∃ (i : J) (W : Set X), IsOpen W ∧ x ∈ W ∧
      ∀ t ∈ K k, ∀ y ∈ W, H (t,y) ∈ U i := by
    obtain ⟨i,hi⟩ := within k
    have sub : K k ×ˢ ({x} : Set X) ⊆ H ⁻¹' U i := by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      obtain rfl : y = x := hy
      exact hi ht
    obtain ⟨A,W,_,ow,ka,xw,inside⟩ := generalized_tube_lemma (compact k)
      isCompact_singleton ((op i).preimage H.continuous) sub
    exact ⟨i,W,ow,xw rfl,fun t ht y hy => inside (a := (t,y)) ⟨ka ht,hy⟩⟩
  choose p W ow xw inside using tube
  refine ⟨⋂ k ∈ Finset.range (2 ^ n), W k,n,p,isOpen_biInter_finset (fun k _ => ow k),
    mem_iInter₂.mpr (fun k _ => xw k),?_⟩
  exact fun k hk t ht₀ ht₁ y hy =>
    inside k t ⟨ht₀,ht₁⟩ y (mem_iInter₂.mp hy k (Finset.mem_range.mpr hk))
theorem trackCover_refine (U : J → Set Y) (H : C(I × X,Y))
    {V : Set X} {n m : ℕ} {p : ℕ → J}
    (hp : ∀ k : ℕ, k < 2 ^ n → ∀ t : I, (k : ℝ) ≤ (t : ℝ) * (2 : ℝ)^n →
      (t : ℝ) * (2 : ℝ)^n ≤ (k : ℝ) + 1 → ∀ y ∈ V, H (t,y) ∈ U (p k))
    (hnm : n ≤ m) :
    ∀ k : ℕ, k < 2 ^ m → ∀ t : I, (k : ℝ) ≤ (t : ℝ) * (2 : ℝ)^m →
      (t : ℝ) * (2 : ℝ)^m ≤ (k : ℝ) + 1 →
        ∀ y ∈ V, H (t,y) ∈ U (p (k / 2 ^ (m - n))) := by
  intro k hk t ht₀ ht₁
  let d : ℕ := 2 ^ (m - n)
  have hd : 0 < d := by unfold d; positivity
  have hm : 2 ^ m = 2 ^ n * d := by rw [← pow_add,Nat.add_sub_of_le hnm]
  have hr : (2 : ℝ)^m = (2 : ℝ)^n * d := by exact_mod_cast hm
  have pos : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [hr,← mul_assoc] at ht₀ ht₁
  refine hp (k / d) ((Nat.div_lt_iff_lt_mul hd).mpr (hm ▸ hk)) t ?_ ?_
  · apply (mul_le_mul_iff_left₀ pos).mp
    exact le_trans (by exact_mod_cast Nat.div_mul_le_self k d) ht₀
  · apply (mul_le_mul_iff_left₀ pos).mp
    have upper : k + 1 ≤ (k / d + 1) * d := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ k hd
    exact le_trans ht₁ (by exact_mod_cast upper)
end WhiteheadDirect
namespace WhiteheadDirect.Mesh
open Set Topology
open scoped unitInterval
variable {X J : Type*}
private def scale (n m : ℕ) (p : ℕ → J) (k : ℕ) := p (k / 2^(m-n))
private theorem scale_more (p : ℕ → J) {n m l : ℕ} (a : n ≤ m) (b : m ≤ l) :
    scale m l (scale n m p) = scale n l p := by
  funext k
  unfold scale
  rw [Nat.div_div_eq_div_mul,← pow_add,show l - m + (m - n) = l - n by omega]
private theorem scale_last (p : ℕ → J) {n m : ℕ} (a : n ≤ m) :
    scale n m p (2^m - 1) = p (2^n - 1) := by
  induction m,a using Nat.le_induction with
  | base => simp [scale]
  | succ m hm ih =>
    rw [← scale_more p hm m.le_succ,pow_succ]
    have eq : (2^m * 2 - 1) / 2 = 2^m - 1 := by omega
    simpa only [scale,show m.succ-m=1 by omega,pow_one,eq] using ih
variable {U : J → Set X} {c : J → J → J → ℤ}
private def compare (c : J → J → J → ℤ) (o : J) (n m : ℕ) (p q : ℕ → J) :=
  scan c (scale n (max n m) p) (scale m (max n m) q) o (2^(max n m))
private theorem compare_eq (h : Cocycle U c) (o : J) {n m l : ℕ} (p q : ℕ → J)
    (a : n ≤ l) (b : m ≤ l) :
    compare c o n m p q = scan c (scale n l p) (scale m l q) o (2^l) := by
  have t := max_le a b
  rw [compare,← h.refine _ _ _ t]
  change scan c (scale (max n m) l (scale _ _ p)) (scale (max n m) l (scale _ _ q)) _ _ = _
  rw [scale_more _ (le_max_left _ _) t,scale_more _ (le_max_right _ _) t]
variable [TopologicalSpace X]
theorem Cocycle.refined [ContractibleSpace X] (h : Cocycle U c)
    (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (V : X → Set X) (φ : X → J) (d : X → X → ℤ), (∀ a, IsOpen (V a)) ∧
      (∀ x, ∃ a, x ∈ V a) ∧ (∀ a, V a ⊆ U (φ a)) ∧
      ∀ a b r x, x ∈ V a → x ∈ V b → x ∈ V r →
        d b r - d a r + d a b = c (φ a) (φ b) (φ r) := by
  obtain ⟨z,hz⟩ := id_nullhomotopic X
  obtain ⟨H⟩ := hz.symm
  obtain ⟨o,ho⟩ := cov z
  choose V n p vo vx track using trackCover U op cov H.toContinuousMap
  let φ (a : X) := p a (2^(n a)-1)
  let d (a b : X) := compare c o (n a) (n b) (p a) (p b)
  refine ⟨V,φ,d,vo,fun x => ⟨x,vx x⟩,?_,?_⟩
  · intro a x hx
    have pos : 0 < 2 ^ n a := by positivity
    have th := track a (2^n a-1) (by omega) 1
    rw [show ((1 : I) : ℝ) = 1 from rfl,one_mul,Nat.cast_sub pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at th
    have he : H (1,x) ∈ U (φ a) := th (by linarith) (by linarith) x hx
    rw [H.apply_one] at he
    exact he
  intro a b r x ha hb hr
  let m := max (max (n a) (n b)) (n r)
  have la : n a ≤ m := le_trans (le_max_left _ _) (le_max_left _ _)
  have lb : n b ≤ m := le_trans (le_max_right _ _) (le_max_left _ _)
  have lr : n r ≤ m := le_max_right _ _
  let P (u : X) := scale (n u) m (p u)
  have pos : 0 < (2 : ℝ)^m := by positivity
  have step (k : ℕ) (hk : k < 2^m) :
      ∃ y, y ∈ U (if k = 0 then o else P a (k-1)) ∧
        y ∈ U (if k = 0 then o else P b (k-1)) ∧ y ∈ U (if k = 0 then o else P r (k-1)) ∧
        y ∈ U (P a k) ∧ y ∈ U (P b k) ∧ y ∈ U (P r k) := by
    let t : I := ⟨(k : ℝ) / 2^m,by positivity,by
      rw [div_le_iff₀ pos,one_mul]
      exact_mod_cast hk.le⟩
    have time : (t : ℝ) * 2^m = k := div_mul_cancel₀ _ pos.ne'
    have pair (u : X) (hu : x ∈ V u) (l : n u ≤ m) :
        H (t,x) ∈ U (if k = 0 then o else P u (k-1)) ∧ H (t,x) ∈ U (P u k) := by
      have ht := trackCover_refine U H.toContinuousMap (track u) l
      refine ⟨?_,ht k hk t time.ge (by linarith) x hu⟩
      split
      · rename_i h0
        have eq : t = 0 := Subtype.ext (by simp [t,h0])
        rw [eq,H.apply_zero]
        exact ho
      · rename_i h0
        have eq : ((k-1 : ℕ) : ℝ) = k - (1 : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
        exact ht (k-1) (by omega) t (by linarith) (by linarith) x hu
    exact ⟨H (t,x),(pair a ha la).1,(pair b hb lb).1,(pair r hr lr).1,
      (pair a ha la).2,(pair b hb lb).2,(pair r hr lr).2⟩
  have result := h.telescope (P a) (P b) (P r) o (2^m) step
  unfold d
  rw [compare_eq h _ _ _ lb lr,compare_eq h _ _ _ la lr,compare_eq h _ _ _ la lb]
  simpa only [P,if_neg (by positivity : 2^m ≠ (0 : ℕ)),scale_last _ la,scale_last _ lb,
    scale_last _ lr,φ] using result
end WhiteheadDirect.Mesh
namespace WhiteheadDirect.Mesh
open Set Topology
variable {X J : Type*} [TopologicalSpace X]
structure Cover (V : J → Set X) : Prop where
  op : ∀ i, IsOpen (V i)
  cov : ∀ x, ∃ i, x ∈ V i
  simple : ∀ i, SimplyConnectedSpace (V i)
  conn : ∀ i j, IsPreconnected (V i ∩ V j)
  two : OrderThree V
variable [LinearOrder J] [LocallyPathConnectedSpace X] [ContractibleSpace X] {V : J → Set X}
theorem Cover.weights (m : Cover V) (w : F V → ℤ) :
    ∃ d : E V → ℤ, ∀ j, -d (ac V j) + (d (bc V j) + d (ab V j)) = w j := by
  obtain ⟨c,hc,l,r,t⟩ := alternating V m.two w
  have h : Cocycle V c := ⟨l,r,t⟩
  obtain ⟨P,φ,d,vo,vc,sub,law⟩ := h.refined m.op m.cov
  obtain ⟨e,he⟩ := h.descend m.op m.simple m.conn P vo vc φ sub d law
  refine ⟨fun i => e i.val.1 i.val.2,fun j => ?_⟩
  obtain ⟨x,⟨hi,hj⟩,hk⟩ := j.property.2.2
  rw [← hc]
  simp only [ab,bc,ac]
  linarith [he _ _ _ x hi hj hk]
theorem Cover.presentation {Y : Type*} {K : Type} [LinearOrder K]
    {J : Type u} [LinearOrder J] {V : J → Set X} (m : Cover V)
    (U : K → Set Y) (f : K → J) (mono : StrictMono f)
    (refines : ∀ x, ∃ y, ∀ i, x ∈ U i → y ∈ V (f i)) :
    Ambient.{u} (Nerve.relation U) := by
  have conn (i : J) : IsConnected (V i) := by
    let := m.simple i
    exact isConnected_iff_connectedSpace.mpr inferInstance
  obtain ⟨v,_⟩ := m.cov (Classical.arbitrary X)
  obtain ⟨p,hp,triv⟩ := paths V m.op m.cov conn v
  exact ambient U V f mono refines p hp triv m.weights
end WhiteheadDirect.Mesh
namespace WhiteheadDirect.Simplices
open Set Topology
open scoped unitInterval
variable {J T : Type*} (D : Simplices J T)
def restrictChart (S : Set D.Space) (t : T) (x : D.chart t ⁻¹' S) : S :=
  ⟨D.chart t x.val,x.property⟩
theorem restrictQuotient (S : Set D.Space) (hs : IsOpen S) :
    IsQuotientMap (fun p : (Σ t, ↥(D.chart t ⁻¹' S)) => D.restrictChart S p.1 p.2) := by
  refine ⟨isCoinducing_iff.mpr (fun A => ?_),?_⟩
  · rw [isOpen_sigma_iff,hs.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
      ← D.quotient.isCoinducing.isOpen_preimage,isOpen_sigma_iff]
    refine forall_congr' fun t => ?_
    have ht : IsOpen (D.chart t ⁻¹' S) := hs.preimage (D.continuous_chart t)
    rw [ht.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
    apply iff_of_eq
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨D.restrictChart S t y,hy,rfl⟩
    · rintro ⟨y,hy,h⟩
      change y.val = D.chart t x at h
      have hx : D.chart t x ∈ S := h ▸ y.property
      refine ⟨⟨x,hx⟩,?_,rfl⟩
      change D.restrictChart S t ⟨x,hx⟩ ∈ A
      rwa [show D.restrictChart S t ⟨x,hx⟩ = y from Subtype.ext h.symm]
  · rintro ⟨x,hx⟩
    obtain ⟨⟨t,z⟩,rfl⟩ := D.quotient.surjective x
    exact ⟨⟨t,⟨z,hx⟩⟩,rfl⟩
theorem continuous_homotopy {Z : Type*} [TopologicalSpace Z]
    (S : Set D.Space) (hs : IsOpen S) (H : I × S → Z)
    (h : ∀ t, Continuous fun p : ↥(D.chart t ⁻¹' S) × I =>
      H (p.2,D.restrictChart S t p.1)) : Continuous H := by
  apply (D.restrictQuotient S hs).continuous_lift_prod_right
  let e : (Σ t, ↥(D.chart t ⁻¹' S) × I) ≃ₜ I × (Σ t, ↥(D.chart t ⁻¹' S)) :=
    Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)
  apply e.isQuotientMap.continuous_iff.mpr
  exact continuous_sigma_iff.mpr h
private theorem blend_pos (u : I) (y c : J → ℝ) (i : J) (hy : 0 < y i) (hc : 0 < c i) :
    0 < Nerve.blend u y c i := by
  rcases u.property.2.lt_or_eq with h|h
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hy) (mul_nonneg u.property.1 hc.le)
  · simpa only [Nerve.blend,h,sub_self,zero_mul,one_mul,zero_add] using hc
theorem pair_contractible (i j : J) (h : (D.star i ∩ D.star j).Nonempty) :
    ContractibleSpace ↥(D.star i ∩ D.star j) := by
  classical
  let S := D.star i ∩ D.star j
  let c (k : J) := (if i = k then (1 : ℝ) / 2 else 0) + (if j = k then (1 : ℝ) / 2 else 0)
  have ci : 0 < c i := by simp only [c,ite_true]; split <;> norm_num
  have cj : 0 < c j := by simp only [c,ite_true]; split <;> norm_num
  have share (y : S) (t : T) (hy : y.val.val ∈ D.simplex t) : c ∈ D.simplex t := by
    have hi : i ∈ D.face t := by_contra fun hn => ne_of_gt y.property.1 (hy.2.2 i hn)
    have hj : j ∈ D.face t := by_contra fun hn => ne_of_gt y.property.2 (hy.2.2 j hn)
    refine ⟨?_,?_,?_⟩
    · intro k
      unfold c
      split_ifs <;> norm_num
    · simp [c,Finset.sum_add_distrib,hi,hj]
      norm_num
    · intro k hk
      have ei : i ≠ k := fun e => hk (e ▸ hi)
      have ej : j ≠ k := fun e => hk (e ▸ hj)
      simp [c,ei,ej]
  have center : ∃ t, c ∈ D.simplex t := by
    obtain ⟨y,hy⟩ := h
    obtain ⟨t,ht⟩ := y.property
    exact ⟨t,share ⟨y,hy⟩ t ht⟩
  let z : S := ⟨⟨c,center⟩,ci,cj⟩
  have segment (u : I) (y : S) (t : T) (hy : y.val.val ∈ D.simplex t) :
      Nerve.blend u y.val.val c ∈ D.simplex t :=
    D.convex t hy (share y t hy) (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel _ _)
  have mem (u : I) (y : S) : ∃ t, Nerve.blend u y.val.val c ∈ D.simplex t := by
    obtain ⟨t,ht⟩ := y.val.property
    exact ⟨t,segment u y t ht⟩
  let H (p : I × S) : S := ⟨⟨_,mem p.1 p.2⟩,
    blend_pos p.1 p.2.val.val c i p.2.property.1 ci,blend_pos p.1 p.2.val.val c j p.2.property.2 cj⟩
  have hc : Continuous H := by
    apply D.continuous_homotopy S ((D.opened i).inter (D.opened j)) H
    intro t
    let B (p : ↥(D.chart t ⁻¹' S) × I) : D.simplex t :=
      ⟨_,segment p.2 (D.restrictChart S t p.1) t p.1.val.property⟩
    have cb : Continuous B := by
      exact (Nerve.blend_continuous continuous_snd
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
        continuous_const).subtype_mk _
    exact ((D.continuous_chart t).comp cb).subtype_mk _
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨z,⟨{
    toFun := H
    continuous_toFun := hc
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro y
    exact Subtype.ext (Space.ext (funext fun k => by simp [H,Nerve.blend]))
  · intro y
    exact Subtype.ext (Space.ext (funext fun k => by simp [H,z,Nerve.blend]))
theorem star_contractible (i : J) : ContractibleSpace (D.star i) := by
  exact (congrArg (fun S : Set D.Space => ContractibleSpace S) (inter_self (D.star i))).mp
    (D.pair_contractible i i (by rw [inter_self]; exact D.star_nonempty i))
theorem stars : Mesh.Cover D.star := by
  refine ⟨D.opened,D.covered,?_,?_,D.order⟩
  · intro i
    let := D.star_contractible i
    infer_instance
  · intro i j
    by_cases h : (D.star i ∩ D.star j).Nonempty
    · let := D.pair_contractible i j h
      exact (isConnected_iff_connectedSpace.mpr inferInstance).isPreconnected
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact isPreconnected_empty
end WhiteheadDirect.Simplices
namespace WhiteheadDirect.PathCover
open Set Topology CyclicTowers.Topology
open scoped unitInterval Topology.Homotopy
variable {X : Type u} [TopologicalSpace X] {x : X}
structure Point (x : X) where
  base : X
  path : Path.Homotopic.Quotient x base
def root (x : X) : Point x := ⟨x, .refl x⟩
def step (z : Point x) {b : X} (p : Path z.base b) : Point x :=
  ⟨b, z.path.trans (.mk p)⟩
instance (x : X) : TopologicalSpace (Point x) where
  IsOpen S := ∀ z ∈ S, ∃ U : Set X, IsOpen U ∧ z.base ∈ U ∧
    ∀ {y : X} (p : Path z.base y), Set.range p ⊆ U → step z p ∈ S
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,trivial,fun _ _ => trivial⟩
  isOpen_inter := by
    intro S T hs ht z hz
    obtain ⟨U,hu,hzu,ha⟩ := hs z hz.1
    obtain ⟨V,hv,hzv,hb⟩ := ht z hz.2
    exact ⟨U ∩ V,hu.inter hv,⟨hzu,hzv⟩,fun p h =>
      ⟨ha p (h.trans inter_subset_left),hb p (h.trans inter_subset_right)⟩⟩
  isOpen_sUnion := by
    intro S hs z hz
    obtain ⟨U,hu,hz⟩ := Set.mem_sUnion.mp hz
    obtain ⟨V,hv,hzv,h⟩ := hs U hu z hz
    exact ⟨V,hv,hzv,fun p hp => Set.mem_sUnion.mpr ⟨U,hu,h p hp⟩⟩
theorem open_criterion {S : Set (Point x)} : IsOpen S ↔
    ∀ z ∈ S, ∃ U : Set X, IsOpen U ∧ z.base ∈ U ∧
      ∀ {y : X} (p : Path z.base y), Set.range p ⊆ U → step z p ∈ S := Iff.rfl
def proj (x : X) : C(Point x,X) :=
  ⟨Point.base,continuous_def.mpr fun U hU => open_criterion.mpr fun _ hz =>
    ⟨U,hU,hz,fun p h => h p.target_mem_range⟩⟩
theorem proj_open [LocallyPathConnectedSpace X] (x : X) : IsOpenMap (proj x) := by
  intro S hs
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨U,hu,hzu,h⟩ := open_criterion.mp hs z hz
  obtain ⟨V,⟨hv,hzv,hpc⟩,hvu⟩ := (isOpen_isPathConnected_basis z.base).mem_iff.mp
    (hu.mem_nhds hzu)
  refine Filter.mem_of_superset (hv.mem_nhds hzv) ?_
  intro y hy
  let j := hpc.joinedIn z.base hzv y hy
  exact ⟨_,h j.somePath (by rintro _ ⟨t,rfl⟩; exact hvu (j.somePath_mem t)),rfl⟩
open Path.Homotopic.Quotient
def sheet {a : X} (U : Set X) (m : Path.Homotopic.Quotient x a) : Set (Point x) :=
  {z | ∃ p : Path a z.base, Set.range p ⊆ U ∧ z.path = m.trans (mk p)}
theorem sheet_open {U : Set X} (hU : IsOpen U) {a : X} (m : Path.Homotopic.Quotient x a) :
    IsOpen (sheet U m) := by
  apply open_criterion.mpr
  rintro z ⟨p,hp,hn⟩
  refine ⟨U,hU,hp p.target_mem_range,?_⟩
  intro y q hq
  refine ⟨p.trans q, by erw [Path.trans_range]; exact Set.union_subset hp hq, ?_⟩
  change z.path.trans (mk q) = m.trans (mk (p.trans q))
  rw [hn,mk_trans,trans_assoc]
theorem covering [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X) (x : X) :
    IsCoveringMap (proj x) := by
  intro a
  obtain ⟨U,hu,ha,hpc,hthin⟩ := good a
  let S := (sheet U : Path.Homotopic.Quotient x a → Set (Point x))
  have allS : proj x ⁻¹' U ⊆ ⋃ i, S i := by
    intro z hz
    let j := hpc.joinedIn a ha z.base hz
    refine Set.mem_iUnion.mpr ⟨z.path.trans (mk j.somePath).symm, j.somePath,
      by rintro _ ⟨t,rfl⟩; exact j.somePath_mem t, ?_⟩
    rw [trans_assoc, symm_trans, trans_refl]
  let : TopologicalSpace (Path.Homotopic.Quotient x a) := ⊥
  let : DiscreteTopology (Path.Homotopic.Quotient x a) := ⟨rfl⟩
  cases isEmpty_or_nonempty (Path.Homotopic.Quotient x a) with
  | inl he =>
    have hh : proj x ⁻¹' U = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨m, _⟩ := mem_iUnion.mp (allS hz)
      exact he.false m
    exact (IsEvenlyCovered.of_preimage_eq_empty (Path.Homotopic.Quotient x a)
      (hu.mem_nhds ha) hh).to_isEvenlyCovered_preimage
  | inr ne =>
    have sur (i : Path.Homotopic.Quotient x a) : (S i).SurjOn (proj x) U := by
      intro y hy
      let j := hpc.joinedIn a ha y hy
      exact ⟨⟨y,i.trans (mk j.somePath)⟩,
        ⟨j.somePath,by rintro _ ⟨t,rfl⟩; exact j.somePath_mem t,rfl⟩,rfl⟩
    have inj (i : Path.Homotopic.Quotient x a) : (S i).InjOn (proj x) := by
      rintro ⟨y,m⟩ ⟨p,hp,hm⟩ ⟨z,n⟩ ⟨q,hq,hn⟩ hyz
      change y = z at hyz
      subst z
      exact congrArg (Point.mk y) (hm.trans ((congrArg i.trans
        (Path.Homotopic.Quotient.eq.mpr (hthin p q hp hq))).trans hn.symm))
    have disj : Pairwise (Function.onFun Disjoint S) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro z ⟨p,hp,hi⟩ ⟨q,hq,hj⟩
      rw [Path.Homotopic.Quotient.eq.mpr (hthin p q hp hq)] at hi
      have hh := congrArg (fun r => r.trans (mk q).symm) (hi.symm.trans hj)
      exact hij (by simpa only [trans_assoc,trans_symm,trans_refl] using hh)
    have op (i : Path.Homotopic.Quotient x a) {V : Set X} (hv : V ⊆ U) :
        IsOpen V ↔ IsOpen (proj x ⁻¹' V ∩ S i) := by
      refine ⟨fun h => (h.preimage (proj x).continuous).inter (sheet_open hu i),fun h => ?_⟩
      have hh := proj_open x _ h
      rwa [Set.image_preimage_inter,Set.inter_eq_left.mpr (hv.trans (sur i))] at hh
    let : Nonempty (X → Point x) := ⟨fun _ => root x⟩
    refine (IsEvenlyCovered.of_trivialization (t :=
      IsOpen.trivializationDiscrete S U hu op inj sur disj allS) ?_).to_isEvenlyCovered_preimage
    rw [IsOpen.trivializationDiscrete_baseSet]
    exact ha
section Lift
local instance iContractible : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,left_mem_Icc.mpr zero_le_one⟩
local instance iLocal : LocallyPathConnectedSpace I :=
  Convex.locallyPathConnectedSpace ℝ (convex_Icc (0 : ℝ) 1)
private def init (γ : C(I,X)) (t : I) : Path (γ 0) (γ t) :=
  (PathConnectedSpace.somePath 0 t).map γ.continuous
private def along (γ : C(I,X)) (m : Path.Homotopic.Quotient x (γ 0)) (t : I) : Point x :=
  ⟨γ t,m.trans (mk (init γ t))⟩
private theorem along_continuous (γ : C(I,X)) (m : Path.Homotopic.Quotient x (γ 0)) :
    Continuous (along γ m) := by
  apply continuous_def.mpr
  intro S hs
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U,hu,hzu,h⟩ := open_criterion.mp hs (along γ m t) ht
  obtain ⟨V,⟨hv,htv,hpc⟩,hvu⟩ := (isOpen_isPathConnected_basis t).mem_iff.mp
    ((hu.preimage γ.continuous).mem_nhds (show t ∈ γ ⁻¹' U from hzu))
  refine Filter.mem_of_superset (hv.mem_nhds htv) ?_
  intro r hr
  let j := hpc.joinedIn t htv r hr
  let q := j.somePath.map γ.continuous
  have hq : Set.range q ⊆ U := by
    rintro _ ⟨s,rfl⟩
    exact hvu (j.somePath_mem s)
  have he : mk (init γ r) = (mk (init γ t)).trans (mk q) := by
    have hh := Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath 0 r) ((PathConnectedSpace.somePath 0 t).trans j.somePath)).map γ)
    rw [Path.map_trans,mk_trans] at hh
    exact hh
  have hz : along γ m r = step (along γ m t) q := by
    apply congrArg (Point.mk (γ r))
    change m.trans (mk (init γ r)) = (m.trans (mk (init γ t))).trans (mk q)
    rw [he,trans_assoc]
  exact (show along γ m r ∈ S from hz.symm ▸ h q hq)
private theorem lift_aux (γ : C(I,X)) {a b : X} (ha : γ 0 = a) (hb : γ 1 = b)
    (m : Path.Homotopic.Quotient x a) :
    ∃ L : C(I, Point x), L 0 = ⟨a,m⟩ ∧ L 1 = ⟨b,m.trans (mk ⟨γ,ha,hb⟩)⟩ ∧
      proj x ∘ L = γ := by
  subst a b
  refine ⟨⟨along γ m, along_continuous γ m⟩, ?_, ?_, rfl⟩
  · have hh : mk (init γ 0) = Path.Homotopic.Quotient.refl (γ 0) :=
      Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic
        (PathConnectedSpace.somePath (0 : I) 0) (Path.refl 0)).map γ)
    exact congrArg (Point.mk (γ 0)) ((congrArg m.trans hh).trans (trans_refl m))
  · let idPath : Path (0 : I) 1 := ⟨ContinuousMap.id _,rfl,rfl⟩
    have hh := Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic
      (PathConnectedSpace.somePath (0 : I) 1) idPath).map γ)
    exact congrArg (Point.mk (γ 1)) (congrArg m.trans hh)
theorem lift {a b : X} (γ : Path a b) (m : Path.Homotopic.Quotient x a) :
    ∃ L : C(I, Point x), L 0 = ⟨a,m⟩ ∧ L 1 = ⟨b,m.trans (mk γ)⟩ ∧ proj x ∘ L = γ :=
  lift_aux γ.toContinuousMap γ.source γ.target m
end Lift
instance pathConnected (x : X) : PathConnectedSpace (Point x) := by
  have conn (z : Point x) : Joined (root x) z := by
    obtain ⟨a, ⟨γ⟩⟩ := z
    obtain ⟨L,h0,h1,_⟩ := lift γ (.refl x)
    rw [refl_trans] at h1
    exact ⟨⟨L,h0,h1⟩⟩
  exact ⟨⟨root x⟩,fun a b => (conn a).symm.trans (conn b)⟩
theorem projected_class [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X)
    {z w : Point x} (γ : Path z w) :
    z.path.trans (mk (γ.map (proj x).continuous)) = w.path := by
  obtain ⟨L,h0,h1,he⟩ := lift (γ.map (proj x).continuous) z.path
  have hh : (L : I → Point x) = γ :=
    (covering good x).eq_of_comp_eq L.continuous γ.continuous he 0 (h0.trans γ.source.symm)
  have ht : (⟨w.base, z.path.trans (mk (γ.map (proj x).continuous))⟩ : Point x) = w :=
    h1.symm.trans ((congrFun hh 1).trans γ.target)
  exact eq_of_heq (Point.mk.inj ht).2
theorem piOne [LocallyPathConnectedSpace X] (good : GoodNeighborhoods X)
    (z : Point x) : Subsingleton (π_ 1 (Point x) z) := by
  suffices hh : Subsingleton (FundamentalGroup (Point x) z) from
    HomotopyGroup.pi1EquivFundamentalGroup.injective.subsingleton
  constructor
  rintro ⟨γ⟩ ⟨δ⟩
  suffices h : mk γ = mk δ from congrArg FundamentalGroup.fromPath h
  apply (covering good x).injective_path_homotopic_map z z
  have he := (projected_class good γ).trans (projected_class good δ).symm
  have hh := congrArg z.path.symm.trans he
  rw [← trans_assoc, ← trans_assoc, symm_trans, refl_trans, refl_trans] at hh
  exact hh
end WhiteheadDirect.PathCover
namespace WhiteheadDirect
open Set Topology CyclicTowers.Topology
def SimplicialTarget (B : Stage.{u}) : Prop :=
  ∃ (K L J T : Type u) (D : Simplices K L) (M : Simplices J T),
    ContractibleSpace M.Space ∧ Nonempty (D.Inclusion M) ∧
      ∃ (a : C(B.carrier,D.Space)) (b : C(D.Space,B.carrier)),
        (b.comp a).Homotopic (ContinuousMap.id _)
end WhiteheadDirect
namespace WhiteheadDirect
open scoped unitInterval
structure RimGrid (n : ℕ) where
  next : Equiv.Perm (Fin n)
  apart : ∀ i, next i ≠ i
  apart2 : ∀ i, next (next i) ≠ i
  arc : Fin n → C(I, Period.S)
  joins : ∀ i, arc i 1 = arc (next i) 0
  onto : ∀ x, ∃ i t, arc i t = x
  unique : ∀ i j s t, arc i s = arc j t →
    (i = j ∧ s = t) ∨ (next i = j ∧ s = 1 ∧ t = 0) ∨ (next j = i ∧ t = 1 ∧ s = 0)
end WhiteheadDirect
namespace WhiteheadDirect.RimGrid
open Set Topology
open scoped unitInterval
open Period
theorem middle (t : I) (h : 2 * (t : ℝ) = 1) :
    first (high t) = second (unitInterval.symm (low t)) := by
  have a : high t = 1 := Subtype.ext (by simp [high,h])
  have b : low t = 0 := Subtype.ext (by simp [low,h])
  rw [a,b,unitInterval.symm_zero,first_one]
def clock : C(I,S) where
  toFun t := if 2 * (t : ℝ) ≤ 1 then first (high t) else second (unitInterval.symm (low t))
  continuous_toFun := Continuous.if_le (first.continuous.comp continuous_high)
    (second.continuous.comp (unitInterval.continuous_symm.comp continuous_low))
    (continuous_const.mul continuous_subtype_val) continuous_const middle
private theorem left (t a : I) (h : 2 * (t : ℝ) = (a : ℝ)) : clock t = first a := by
  have le : 2 * (t : ℝ) ≤ 1 := h.le.trans a.property.2
  have e : high t = a := Subtype.ext ((min_eq_right le).trans h)
  simp only [clock,ContinuousMap.coe_mk,if_pos le,e]
private theorem right (t b : I) (h : 2 - 2 * (t : ℝ) = (b : ℝ)) : clock t = second b := by
  have le : 1 ≤ 2 * (t : ℝ) := by linarith [b.property.2]
  have e : unitInterval.symm (low t) = b := by
    apply Subtype.ext
    rw [unitInterval.coe_symm_eq]
    change 1 - max 0 (2 * (t : ℝ) - 1) = _
    rw [max_eq_right (sub_nonneg.mpr le)]
    linarith
  simp only [clock,ContinuousMap.coe_mk]
  split
  · next ht => rw [middle t (le_antisymm ht le),e]
  · rw [e]
theorem clock_join : clock 1 = clock 0 := by
  rw [left 0 0 (by norm_num),right 1 0 (by norm_num),first_zero]
theorem clock_onto : Function.Surjective clock := by
  intro z
  obtain ⟨a|a,rfl⟩ := arcs_quotient.surjective z
  · let t : I := ⟨(a : ℝ) / 2,by constructor <;> linarith [a.2.1,a.2.2]⟩
    exact ⟨t,left t a (by dsimp [t]; ring)⟩
  · let t : I := ⟨1 - (a : ℝ) / 2,by constructor <;> linarith [a.2.1,a.2.2]⟩
    exact ⟨t,right t a (by dsimp [t]; ring)⟩
private theorem pieces (t : I) :
    (∃ a : I, clock t = first a ∧ 2 * (t : ℝ) = (a : ℝ)) ∨
    (∃ b : I, clock t = second b ∧ 2 - 2 * (t : ℝ) = (b : ℝ)) := by
  rcases le_total (2 * (t : ℝ)) 1 with h|h
  · exact .inl ⟨⟨_,by linarith [t.2.1],h⟩,left _ _ rfl,rfl⟩
  · let b : I := ⟨2 - 2 * (t : ℝ),by constructor <;> linarith [t.2.2]⟩
    exact .inr ⟨b,right t b rfl,rfl⟩
private theorem cross {s t a b : I} (hs : 2 * (s : ℝ) = (a : ℝ))
    (ht : 2 - 2 * (t : ℝ) = (b : ℝ)) (eq : first a = second b) :
    s = t ∨ (s = 0 ∧ t = 1) := by
  have he := congrArg time eq
  rw [time_first,time_second] at he
  obtain rfl : a = b := Subtype.ext (by linarith)
  rcases overlap a eq with rfl|rfl
  · simp only [Set.Icc.coe_zero] at hs ht
    right
    constructor <;> apply Subtype.ext <;> simp only [Set.Icc.coe_zero,Set.Icc.coe_one] <;> linarith
  · simp only [Set.Icc.coe_one] at hs ht
    exact .inl (Subtype.ext (by linarith))
theorem clock_unique {s t : I} (e : clock s = clock t) :
    s = t ∨ (s = 1 ∧ t = 0) ∨ (t = 1 ∧ s = 0) := by
  rcases pieces s with ⟨a,ea,ha⟩|⟨a,ea,ha⟩ <;>
    rcases pieces t with ⟨b,eb,hb⟩|⟨b,eb,hb⟩ <;> rw [ea,eb] at e
  · have h := congrArg time e
    rw [time_first,time_first] at h
    exact .inl (Subtype.ext (by linarith))
  · exact (cross ha hb e).imp_right fun h => .inr h.symm
  · exact (cross hb ha e.symm).imp Eq.symm fun h => .inl h.symm
  · have h := congrArg time e
    rw [time_second,time_second] at h
    exact .inl (Subtype.ext (by linarith))
end WhiteheadDirect.RimGrid
namespace WhiteheadDirect.RimGrid
open Set Topology
open scoped unitInterval
open Period
variable {n : ℕ}
private theorem rotate (i : Fin n) :
    (finRotate n i).val = i.val + 1 ∨ (i.val + 1 = n ∧ (finRotate n i).val = 0) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    rw [finRotate_apply,Fin.val_add_one]
    split
    · next e => rw [e,Fin.val_last]; exact .inr ⟨rfl,rfl⟩
    · exact .inl rfl
private theorem next_of_succ {i j : Fin n} (e : i.val + 1 = j.val) :
    finRotate n i = j := by
  have := rotate i
  apply Fin.ext
  omega
private theorem next_of_last {i j : Fin n} (e : i.val + 1 = n) (z : j.val = 0) :
    finRotate n i = j := by
  have := rotate i
  apply Fin.ext
  omega
def mark (i : Fin n) : C(I,I) where
  toFun t := ⟨((i.val : ℝ) + (t : ℝ)) / n,by
    have pos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have bound : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨by have := t.2.1; positivity,(div_le_iff₀ pos).mpr (by linarith [t.2.2])⟩⟩
  continuous_toFun := by fun_prop
theorem mark_mul (i : Fin n) (t : I) :
    (mark i t : ℝ) * n = (i.val : ℝ) + (t : ℝ) := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact div_mul_cancel₀ _ pos.ne'
private theorem mark_eq (i : Fin n) (s t : I) :
    mark i s = t ↔ (i.val : ℝ) + (s : ℝ) = (t : ℝ) * n := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [← mark_mul,mul_left_inj' pos.ne',Subtype.ext_iff]
theorem join (i : Fin n) :
    clock (mark i 1) = clock (mark (finRotate n i) 0) := by
  rcases rotate i with e|⟨e,z⟩
  · apply congrArg clock
    rw [mark_eq,mark_mul,e]
    simp
  · have a : mark i 1 = 1 := by
      rw [mark_eq,Set.Icc.coe_one,one_mul]
      exact_mod_cast e
    have b : mark (finRotate n i) 0 = 0 := by rw [mark_eq,z]; simp
    rw [a,b,clock_join]
private theorem end_unique {i j : Fin n} {s t : I}
    (hi : mark i s = 1) (hj : mark j t = 0) :
    finRotate n i = j ∧ s = 1 ∧ t = 0 := by
  rw [mark_eq,Set.Icc.coe_one,one_mul] at hi
  rw [mark_eq,Set.Icc.coe_zero,zero_mul] at hj
  have bound : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have h₁ : i.val + 1 = n := by
    exact_mod_cast (show (i.val : ℝ) + 1 = n by linarith [s.2.2])
  have h₀ : j.val = 0 := by
    exact_mod_cast (show (j.val : ℝ) = 0 by linarith [t.2.1,Nat.cast_nonneg (α := ℝ) j.val])
  refine ⟨next_of_last h₁ h₀,Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [Set.Icc.coe_one]
    linarith [s.2.2]
  · rw [h₀,Nat.cast_zero,zero_add] at hj
    exact hj
private theorem adj {i j : Fin n} {s t : I} (ij : i.val < j.val)
    (e : (i.val : ℝ) + (s : ℝ) = (j.val : ℝ) + (t : ℝ)) :
    finRotate n i = j ∧ s = 1 ∧ t = 0 := by
  have bound : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast ij
  have h : (i.val : ℝ) + 1 = j.val := by linarith [s.2.2,t.2.1]
  refine ⟨next_of_succ (by exact_mod_cast h),Subtype.ext ?_,Subtype.ext ?_⟩
  · rw [Set.Icc.coe_one]
    linarith [s.2.2,t.2.1]
  · rw [Set.Icc.coe_zero]
    linarith [s.2.2,t.2.1]
theorem arc_unique (i j : Fin n) (s t : I)
    (e : clock (mark i s) = clock (mark j t)) :
    (i = j ∧ s = t) ∨ (finRotate n i = j ∧ s = 1 ∧ t = 0) ∨
      (finRotate n j = i ∧ t = 1 ∧ s = 0) := by
  rcases clock_unique e with eq|⟨h₁,h₀⟩|⟨h₁,h₀⟩
  · rw [mark_eq,mark_mul] at eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact .inr (.inl (adj h eq))
    · obtain rfl := Fin.ext h
      exact .inl ⟨rfl,Subtype.ext (add_left_cancel eq)⟩
    · exact .inr (.inr (adj h eq.symm))
  · exact .inr (.inl (end_unique h₁ h₀))
  · exact .inr (.inr (end_unique h₁ h₀))
theorem arc_onto (hn : 3 ≤ n) (z : S) :
    ∃ (i : Fin n) (s : I), clock (mark i s) = z := by
  obtain ⟨t,rfl⟩ := clock_onto z
  by_cases ht : t = 1
  · let i : Fin n := ⟨0,by omega⟩
    have e : mark i 0 = 0 := by simp [mark_eq,i]
    exact ⟨i,0,by rw [e,ht,clock_join]⟩
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let r := (t : ℝ) * n
  have nn : 0 ≤ r := mul_nonneg t.2.1 pos.le
  have small : r < n := mul_lt_of_lt_one_left pos (unitInterval.lt_one_iff_ne_one.mpr ht)
  let i : Fin n := ⟨⌊r⌋₊,(Nat.floor_lt nn).mpr small⟩
  let s : I := ⟨r - ⌊r⌋₊,sub_nonneg.mpr (Nat.floor_le nn),
    by linarith [Nat.lt_floor_add_one r]⟩
  refine ⟨i,s,congrArg clock ((mark_eq _ _ _).mpr ?_)⟩
  exact add_sub_cancel _ _
def uniform (hn : 3 ≤ n) : RimGrid n where
  next := finRotate n
  apart i h := by have := rotate i; omega
  apart2 i h := by have := rotate i; have := rotate (finRotate n i); omega
  arc i := clock.comp (mark i)
  joins := join
  onto := arc_onto hn
  unique := arc_unique
theorem mark_close (i : Fin n) (s t : I) {δ : ℝ} (h : 1 < (n : ℝ) * δ) :
    dist (mark i s) (mark i t) < δ := by
  have pos : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  rw [Subtype.dist_eq,Real.dist_eq,abs_lt]
  constructor <;> apply (mul_lt_mul_iff_left₀ pos).mp <;>
    linarith [mark_mul i s,mark_mul i t,s.2.1,s.2.2,t.2.1,t.2.2]
end WhiteheadDirect.RimGrid
namespace WhiteheadDirect
open Set Metric Topology
open scoped unitInterval
theorem rimGrid {J : Type*} (U : J → Set Period.S) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) :
    ∃ (n : ℕ) (g : RimGrid n) (p : Fin n → J),
      ∀ i t, g.arc i t ∈ U (p i) ∩ U (p (g.next i)) := by
  have cover : univ ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr (cov x)
  obtain ⟨ε,hε,small⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cover
  obtain ⟨δ,hδ,uniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous RimGrid.clock.continuous) ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max (2 : ℝ) (1 / δ))
  have large : 3 ≤ n := by exact_mod_cast ((le_max_left _ _).trans_lt hn)
  have size := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hn)
  let g := RimGrid.uniform large
  choose p hp using fun i => small (g.arc i 0) (mem_univ _)
  have close (i : Fin n) (s t : I) : dist (g.arc i s) (g.arc i t) < ε :=
    uniform (RimGrid.mark_close i s t size)
  refine ⟨n,g,p,fun i t => ⟨hp i (close i t 0),hp (g.next i) ?_⟩⟩
  rw [← g.joins i]
  exact close i t 1
end WhiteheadDirect
namespace WhiteheadDirect.RimGrid
open Set Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
variable {n : ℕ} (g : RimGrid n) {Y : Type*} [TopologicalSpace Y]
def q : C((Σ _ : Fin n, I), Period.S) :=
  ⟨fun z => g.arc z.1 z.2,continuous_sigma_iff.mpr fun i => (g.arc i).continuous⟩
theorem surj : IsQuotientMap ⇑g.q := by
  apply IsQuotientMap.of_surjective_continuous _ g.q.continuous
  intro z
  obtain ⟨i,t,h⟩ := g.onto z
  exact ⟨⟨i,t⟩,h⟩
theorem glue (f : Fin n → C(I,Y)) (join : ∀ i, f i 1 = f (g.next i) 0) :
    ∃ r : C(Period.S,Y), ∀ i t, r (g.arc i t) = f i t := by
  let F : C((Σ _ : Fin n, I),Y) :=
    ⟨fun z => f z.1 z.2,continuous_sigma_iff.mpr fun i => (f i).continuous⟩
  have fact : Function.FactorsThrough F g.q := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    rcases g.unique i j s t h with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rfl
    · exact join i
    · exact (join j).symm
  exact ⟨g.surj.lift F fact,fun i t =>
    DFunLike.congr_fun (g.surj.lift_comp F fact) ⟨i,t⟩⟩
theorem glueInterval (f : Fin n → C(I × I,Y))
    (join : ∀ i t, f i (1,t) = f (g.next i) (0,t)) :
    ∃ r : C(I × Period.S,Y), ∀ i s t, r (t,g.arc i s) = f i (s,t) := by
  obtain ⟨r,h⟩ := g.glue (fun i => (f i).curry) (fun i => ContinuousMap.ext (join i))
  refine ⟨⟨fun z => r z.2 z.1,continuous_eval.comp
    ((r.continuous.comp continuous_snd).prodMk continuous_fst)⟩,?_⟩
  exact fun i s t => DFunLike.congr_fun (h i s) t
end WhiteheadDirect.RimGrid
namespace WhiteheadDirect
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
variable {K L F : Type u} {D : Simplices K L}
structure CapPlan (D : Simplices K L) (F : Type u) where
  n : F → ℕ
  grid : ∀ j, RimGrid (n j)
  p : ∀ j, Fin (n j) → K
  edge : ∀ j i, ∃ l, p j i ∈ D.face l ∧ p j ((grid j).next i) ∈ D.face l
namespace CapPlan
variable (P : CapPlan D F)
abbrev Keys := Σ j : F, Fin (P.n j)
abbrev Vertex := K ⊕ (F ⊕ P.Keys)
abbrev Tiles := L ⊕ (P.Keys × Fin 3)
def old (i : K) : P.Vertex := .inl i
def center (j : F) : P.Vertex := .inr (.inl j)
def ring (j : F) (i : Fin (P.n j)) : P.Vertex := .inr (.inr ⟨j,i⟩)
def oldEmb : K ↪ P.Vertex := ⟨P.old,Sum.inl_injective⟩
def tile (j : F) (i : Fin (P.n j)) : Fin 3 → Finset P.Vertex
  | 0 => {P.center j,P.ring j i,P.ring j ((P.grid j).next i)}
  | 1 => {P.old (P.p j i),P.ring j i,P.ring j ((P.grid j).next i)}
  | 2 => {P.old (P.p j i),P.old (P.p j ((P.grid j).next i)),P.ring j ((P.grid j).next i)}
def shape : Simplices P.Vertex P.Tiles where
  face := Sum.elim (fun l => (D.face l).map P.oldEmb) (fun t => P.tile t.1.1 t.1.2 t.2)
  small := by
    rintro (l|⟨⟨j,i⟩,s⟩)
    · simpa only [Sum.elim_inl,Finset.card_map] using D.small l
    have le (a b c : P.Vertex) : ({a,b,c} : Finset _).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))
    fin_cases s <;> apply le
  cover := by
    rintro (i|j|⟨j,i⟩)
    · obtain ⟨l,h⟩ := D.cover i
      exact ⟨.inl l,Finset.mem_map.mpr ⟨i,h,rfl⟩⟩
    · let y : Period.S := ⟨1,by simp [Period.S]⟩
      obtain ⟨i,_,_⟩ := (P.grid j).onto y
      exact ⟨.inr (⟨j,i⟩,0),Finset.mem_insert_self _ _⟩
    · exact ⟨.inr (⟨j,i⟩,0),Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
def base : D.Inclusion P.shape where
  vertex := P.old
  inj := P.oldEmb.injective
  faces l := ⟨.inl l,fun i hi => Finset.mem_map.mpr ⟨i,hi,rfl⟩⟩
@[simp] theorem center_ne_ring (j k : F) (i : Fin (P.n k)) : P.center j ≠ P.ring k i :=
  fun h => by cases h
@[simp] theorem ring_inj (j : F) (i k : Fin (P.n j)) : P.ring j i = P.ring j k ↔ i = k := by
  simp [ring]
end CapPlan
end WhiteheadDirect
namespace WhiteheadDirect.Tile
open Set Topology
open scoped Classical
variable {K L X : Type*} [TopologicalSpace X]
def wt (a : K) (s : ℝ) (i : K) := if i = a then s else 0
@[simp] theorem wt_zero (a : K) : wt a 0 = 0 := by ext; simp [wt]
@[simp] theorem at_wt (a : K) (s : ℝ) : wt a s a = s := by simp [wt]
theorem off {a b : K} (h : a ≠ b) (s : ℝ) : wt b s a = 0 := if_neg h
theorem add (a : K) (s t : ℝ) : wt a s + wt a t = wt a (s + t) := by
  ext i
  by_cases h : i = a <;> simp [wt,h]
theorem continuous_wt (a : K) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => wt a (f x)) := by
  refine continuous_pi fun i => ?_
  unfold wt
  split
  · exact hf
  · exact continuous_const
theorem mem {M : Simplices K L} {l : L} {a b c : K} {s t u : ℝ}
    (ha : a ∈ M.face l) (hb : b ∈ M.face l) (hc : c ∈ M.face l)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (one : s+t+u = 1) :
    wt a s + wt b t + wt c u ∈ M.simplex l := by
  refine ⟨fun i => ?_,?_,?_⟩
  · exact add_nonneg (add_nonneg (ite_nonneg hs le_rfl) (ite_nonneg ht le_rfl))
      (ite_nonneg hu le_rfl)
  · simpa [wt,Finset.sum_add_distrib,ha,hb,hc] using one
  · intro i hi
    have ea : i ≠ a := fun e => hi (e.symm ▸ ha)
    have eb : i ≠ b := fun e => hi (e.symm ▸ hb)
    have ec : i ≠ c := fun e => hi (e.symm ▸ hc)
    simp [wt,ea,eb,ec]
theorem cover {M : Simplices K L} {l : L} {a b c : K}
    (eq : M.face l = {a,b,c}) (ac : a ≠ c) (bc : b ≠ c) (y : M.simplex l) :
    ∃ s t u : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ u ∧ s+t+u = 1 ∧ y.val = wt a s + wt b t + wt c u := by
  obtain ⟨nn,one,zero⟩ := y.property
  rw [eq] at one zero
  by_cases ab : a = b
  · subst b
    refine ⟨y.val a,0,y.val c,nn _,le_rfl,nn _,?_,?_⟩
    · simpa [Finset.sum_insert,ac] using one
    · ext i
      by_cases ha : i = a
      · subst i
        simp [wt,ac]
      by_cases hc : i = c
      · subst i
        simp [wt,ac.symm]
      simp [zero i (by simp [ha,hc]),wt,ha,hc]
  refine ⟨y.val a,y.val b,y.val c,nn _,nn _,nn _,?_,?_⟩
  · simpa [Finset.sum_insert,ab,ac,bc,add_assoc] using one
  · ext i
    by_cases ha : i = a
    · subst i
      simp [wt,ab,ac]
    by_cases hb : i = b
    · subst i
      simp [wt,Ne.symm ab,bc]
    by_cases hc : i = c
    · subst i
      simp [wt,ac.symm,bc.symm]
    simp [zero i (by simp [ha,hb,hc]),wt,ha,hb,hc]
theorem continuous_tile {M : Simplices K L} (l : L) (f : X → M.Space)
    (hf : Continuous fun x => (f x).val) (hc : ∀ x, (f x).val ∈ M.simplex l) :
    Continuous f :=
  (M.continuous_chart l).comp (hf.subtype_mk hc)
end WhiteheadDirect.Tile
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
variable {K L F : Type u} {D : Simplices K L}
namespace CapSlide
private def line (a b : K) (s : I) : K → ℝ :=
  Tile.wt a (1 - (s : ℝ)) + Tile.wt b (s : ℝ)
private theorem segment (a b : K) (s t : I) (y : ↥(D.star a ∩ D.star b))
    (l : L) (hy : y.val.val ∈ D.simplex l) :
    Nerve.blend t (line a b s) y.val.val ∈ D.simplex l := by
  have ha : a ∈ D.face l := by_contra fun hn => ne_of_gt y.property.1 (hy.2.2 _ hn)
  have hb : b ∈ D.face l := by_contra fun hn => ne_of_gt y.property.2 (hy.2.2 _ hn)
  have he : line a b s ∈ D.simplex l := by
    simpa only [line,Tile.wt_zero,add_zero] using Tile.mem ha hb ha
      (sub_nonneg.mpr s.2.2) s.2.1 (le_refl (0 : ℝ)) (by ring)
  exact D.convex l he hy (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
private def slide (D : Simplices K L) (a b : K) :
    C((I × I) × ↥(D.star a ∩ D.star b),D.Space) := by
  let S := D.star a ∩ D.star b
  let f (z : (I × I) × S) : D.Space :=
    ⟨Nerve.blend z.1.2 (line a b z.1.1) z.2.val.val,by
      obtain ⟨l,hl⟩ := z.2.val.property
      exact ⟨l,segment a b _ _ _ l hl⟩⟩
  refine ⟨f,?_⟩
  apply (D.restrictQuotient S ((D.opened a).inter (D.opened b))).continuous_lift_prod_right
  let e : (Σ l, ↥(D.chart l ⁻¹' S) × (I × I)) ≃ₜ
      (I × I) × (Σ l, ↥(D.chart l ⁻¹' S)) :=
    Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)
  apply e.isQuotientMap.continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro l
  let g (z : ↥(D.chart l ⁻¹' S) × (I × I)) := f (z.2,D.restrictChart S l z.1)
  apply Tile.continuous_tile l g
  · have hs : Continuous (fun z : ↥(D.chart l ⁻¹' S) × (I × I) => (z.2.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    exact Nerve.blend_continuous (continuous_snd.comp continuous_snd)
      ((Tile.continuous_wt a (continuous_const.sub hs)).add (Tile.continuous_wt b hs))
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst))
  · exact fun z => segment a b z.2.1 z.2.2 (D.restrictChart S l z.1) l z.1.val.property
private theorem path (r : C(Period.S,D.Space)) {n : ℕ} (g : RimGrid n) (p : Fin n → K)
    (sub : ∀ i s, r (g.arc i s) ∈ D.star (p i) ∩ D.star (p (g.next i))) :
    ∃ (s : C(Period.S,D.Space)) (H : s.Homotopy r),
      (∀ i t, (s (g.arc i t)).val = Tile.wt (p i) (1 - (t : ℝ)) +
        Tile.wt (p (g.next i)) (t : ℝ)) ∧
      ∀ t z k, H (t,z) ∈ D.star k → r z ∈ D.star k := by
  let f (i : Fin n) : C(I × I,D.Space) :=
    (slide D (p i) (p (g.next i))).comp
      ⟨fun z => (z,⟨r (g.arc i z.1),sub i z.1⟩),continuous_id.prodMk
        ((r.continuous.comp ((g.arc i).continuous.comp continuous_fst)).subtype_mk _)⟩
  have formula (i : Fin n) (s t : I) :
      (f i (s,t)).val = Nerve.blend t (line (p i) (p (g.next i)) s) (r (g.arc i s)).val := rfl
  have join (i : Fin n) (t : I) : f i (1,t) = f (g.next i) (0,t) := by
    apply Simplices.Space.ext
    simp [formula,line,g.joins]
  obtain ⟨G,eq⟩ := g.glueInterval f join
  let s : C(Period.S,D.Space) := ⟨fun z => G (0,z),
    G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have last (z : Period.S) : G (1,z) = r z := by
    obtain ⟨i,u,rfl⟩ := g.onto z
    apply Simplices.Space.ext
    rw [eq,formula]
    funext k
    simp [Nerve.blend]
  refine ⟨s,⟨G,fun _ => rfl,last⟩,?_,?_⟩
  · intro i t
    change (G (0,g.arc i t)).val = _
    rw [eq,formula]
    funext k
    simp [Nerve.blend,line]
  · intro t z k hz
    obtain ⟨i,u,rfl⟩ := g.onto z
    change 0 < (G (t,g.arc i u)).val k at hz
    rw [eq,formula] at hz
    by_contra hn
    have ha : k ≠ p i := fun e => hn (e.symm ▸ (sub i u).1)
    have hb : k ≠ p (g.next i) := fun e => hn (e.symm ▸ (sub i u).2)
    obtain ⟨l,hl⟩ := (r (g.arc i u)).property
    have zero : (r (g.arc i u)).val k = 0 := le_antisymm (not_lt.mp hn) (hl.1 k)
    simp [Nerve.blend,line,Tile.wt,ha,hb,zero] at hz
end CapSlide
theorem capSlide (r : F → C(Period.S,D.Space)) :
    ∃ (P : CapPlan D F) (s : F → C(Period.S,D.Space)) (H : ∀ j, (s j).Homotopy (r j)),
      (∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ)) ∧
      ∀ j t z k, H j (t,z) ∈ D.star k → r j z ∈ D.star k := by
  choose n g p sub using fun j => rimGrid (fun k => r j ⁻¹' D.star k)
    (fun k => (D.opened k).preimage (r j).continuous) (fun z => D.covered (r j z))
  have edge (j : F) (i : Fin (n j)) :
      ∃ l, p j i ∈ D.face l ∧ p j ((g j).next i) ∈ D.face l := by
    obtain ⟨l,h⟩ := D.support (r j ((g j).arc i 0))
    exact ⟨l,h _ (sub j i 0).1,h _ (sub j i 0).2⟩
  choose s H eq hs using fun j => CapSlide.path (r j) (g j) (p j) (sub j)
  exact ⟨⟨n,g,p,edge⟩,s,H,eq,hs⟩
end WhiteheadDirect
namespace WhiteheadDirect.WeakGraph
open Set Topology
open scoped unitInterval Classical
variable {V E : Type*} (a b : E → V)
def complex : Simplices V (V ⊕ E) where
  face := Sum.elim (fun i => {i}) (fun e => {a e,b e})
  cover i := ⟨.inl i,by simp⟩
  small t := by
    rcases t with i|e
    · simp
    · by_cases h : a e = b e <;> simp [h]
theorem small (l) : ((complex a b).face l).card ≤ 2 := by
  rcases l with i|e
  · simp [complex]
  · by_cases h : a e = b e <;> simp [complex,h]
def ptAt (i : V) : (complex a b).Space := by
  refine ⟨fun j => if j = i then 1 else 0,.inl i,?_,?_,?_⟩
  · exact fun j => ite_nonneg zero_le_one le_rfl
  · simp [complex]
  · simp [complex]
def weights (e : E) (t : I) (j : V) :=
  (if j = a e then 1 - (t : ℝ) else 0) + (if j = b e then (t : ℝ) else 0)
def parametrization (e : E) : C(I, ↥((complex a b).simplex (.inr e))) := by
  have mem (t : I) : weights a b e t ∈ (complex a b).simplex (.inr e) := by
    refine ⟨fun j => add_nonneg (ite_nonneg (sub_nonneg.mpr t.property.2) le_rfl)
      (ite_nonneg t.property.1 le_rfl),?_,?_⟩
    · simp [complex,weights,Finset.sum_add_distrib]
    · intro i hi
      simp only [complex,Sum.elim_inr,Finset.mem_insert,Finset.mem_singleton] at hi
      simp [weights,(not_or.mp hi).1,(not_or.mp hi).2]
  refine ⟨fun t => ⟨_,mem t⟩,Continuous.subtype_mk (continuous_pi fun j => ?_) _⟩
  unfold weights
  split_ifs <;> fun_prop
variable (dist : ∀ e, a e ≠ b e)
include dist in
theorem onto (e : E) : Function.Surjective (parametrization a b e) := by
  rintro ⟨y,h,one,off⟩
  change (∑ i ∈ ({a e,b e} : Finset V), y i) = 1 at one
  rw [Finset.sum_pair (dist e)] at one
  let t : I := ⟨y (b e),h _,by linarith [h (a e)]⟩
  refine ⟨t,Subtype.ext (funext fun j => ?_)⟩
  change weights a b e t j = y j
  by_cases ha : j = a e
  · simp [weights,ha,dist e,t]
    linarith
  by_cases hb : j = b e
  · simp [weights,hb,(dist e).symm,t]
  · simp [weights,ha,hb,off j (by simp [complex,ha,hb])]
def line (e : E) : C(I,(complex a b).Space) :=
  ⟨_,((complex a b).continuous_chart (.inr e)).comp (parametrization a b e).continuous⟩
theorem line_zero (e : E) : line a b e 0 = ptAt a b (a e) := by
  apply Simplices.Space.ext
  funext j
  change weights a b e 0 j = if j = a e then 1 else 0
  simp [weights]
theorem line_one (e : E) : line a b e 1 = ptAt a b (b e) := by
  apply Simplices.Space.ext
  funext j
  change weights a b e 1 j = if j = b e then 1 else 0
  simp [weights]
theorem pt_support (i j : V) : ptAt a b i ∈ (complex a b).star j ↔ j = i := by
  change 0 < (if j = i then (1 : ℝ) else 0) ↔ _
  split <;> simp_all
theorem line_support (e : E) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) (j : V) :
    line a b e s ∈ (complex a b).star j ↔ j = a e ∨ j = b e := by
  have hs : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (fun h => h0 (Subtype.ext h.symm))
  have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => h1 (Subtype.ext h))
  change 0 < weights a b e s j ↔ _
  unfold weights
  split_ifs with ha hb hb
  · exact iff_of_true (by linarith) (.inl ha)
  · exact iff_of_true (by linarith) (.inl ha)
  · exact iff_of_true (by linarith) (.inr hb)
  · exact iff_of_false (by linarith) (not_or.mpr ⟨ha,hb⟩)
private theorem singleton_chart (v : V) (x : (complex a b).simplex (.inl v)) :
    (complex a b).chart (.inl v) x = ptAt a b v := by
  apply Simplices.Space.ext
  funext j
  change x.val j = if j = v then 1 else 0
  by_cases hj : j = v
  · rw [if_pos hj,hj]
    simpa [complex] using x.property.2.1
  · rw [if_neg hj]
    exact x.property.2.2 _ (by simp [complex,hj])
include dist in
theorem line_closed (A : Set (complex a b).Space)
    (h : ∀ e, IsClosed (line a b e ⁻¹' A)) : IsClosed A := by
  apply (complex a b).quotient.isCoinducing.isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  rintro (v|e)
  · change IsClosed ((complex a b).chart (.inl v) ⁻¹' A)
    rw [show (complex a b).chart (.inl v) = fun _ => ptAt a b v from
      funext (singleton_chart a b v)]
    by_cases h : ptAt a b v ∈ A <;> simp [Set.preimage,h]
  · have q := IsQuotientMap.of_surjective_continuous (onto a b dist e)
      (parametrization a b e).continuous
    exact q.isCoinducing.isClosed_preimage.mp (h e)
variable (uniq : ∀ e f, a e = a f → b e = b f → e = f) (rev : ∀ e f, a e = b f → b e ≠ a f)
def linearGraph : WeakGraph a b (complex a b).Space where
  pt := ptAt a b
  arc := line a b
  zero := line_zero a b
  one := line_one a b
  pinj := by
    intro i j h
    exact (pt_support a b j i).mp (h ▸ (pt_support a b i i).mpr rfl)
  away := by
    intro e t i he
    by_contra hn
    obtain ⟨h0,h1⟩ := not_or.mp hn
    have left := (line_support a b e t h0 h1 (a e)).mpr (.inl rfl)
    have right := (line_support a b e t h0 h1 (b e)).mpr (.inr rfl)
    rw [he,pt_support] at left right
    exact dist e (left.trans right.symm)
  disj := by
    intro e f s t hs hs' he
    have incl (i : V) (h : i = a e ∨ i = b e) : i = a f ∨ i = b f := by
      have pos := (line_support a b e s hs hs' i).mpr h
      rw [he] at pos
      change 0 < weights a b f t i at pos
      by_contra hn
      simp [weights,(not_or.mp hn).1,(not_or.mp hn).2] at pos
    have eq : e = f := by
      rcases incl (a e) (.inl rfl) with h|h <;> rcases incl (b e) (.inr rfl) with k|k
      · exact (dist e (h.trans k.symm)).elim
      · exact uniq _ _ h k
      · exact (rev _ _ h k).elim
      · exact (dist e (h.trans k.symm)).elim
    subst f
    have ht : weights a b e s (b e) = weights a b e t (b e) :=
      congrArg (fun y => y.val (b e)) he
    exact ⟨rfl,Subtype.ext (by simpa [weights,(dist e).symm] using ht)⟩
  cover := by
    intro y
    obtain ⟨⟨v|e,z⟩,rfl⟩ := (complex a b).quotient.surjective y
    · exact .inl ⟨v,singleton_chart a b v z⟩
    · obtain ⟨t,rfl⟩ := onto a b dist e z
      exact .inr ⟨e,t,rfl⟩
  closed := line_closed a b dist
include dist uniq rev in
theorem realize {X : Type*} [TopologicalSpace X] (G : WeakGraph a b X)
    (R : Set X) (stable : ∀ e t, t ≠ 0 → t ≠ 1 →
      (G.arc e t ∈ R ↔ G.pt (a e) ∈ R ∧ G.pt (b e) ∈ R)) :
    ∃ f : X ≃ₜ (complex a b).Space, ∀ x, x ∈ R ↔
      ∀ i, f x ∈ (complex a b).star i → G.pt i ∈ R := by
  obtain ⟨f,pt,arc⟩ := G.homeo (linearGraph a b dist uniq rev)
  have atPt (j : V) : G.pt j ∈ R ↔ ∀ i, f (G.pt j) ∈ (complex a b).star i → G.pt i ∈ R := by
    rw [pt]
    change G.pt j ∈ R ↔ ∀ i, ptAt a b j ∈ (complex a b).star i → G.pt i ∈ R
    simp [pt_support]
  refine ⟨f,fun x => ?_⟩
  rcases G.cover x with ⟨i,rfl⟩|⟨e,t,rfl⟩
  · exact atPt i
  by_cases h : t = 0 ∨ t = 1
  · rcases h with rfl|rfl
    · rw [G.zero]
      exact atPt _
    · rw [G.one]
      exact atPt _
  obtain ⟨h0,h1⟩ := not_or.mp h
  rw [stable _ _ h0 h1,arc]
  change _ ↔ ∀ i, line a b e t ∈ (complex a b).star i → G.pt i ∈ R
  simp only [line_support a b e t h0 h1]
  constructor
  · rintro ⟨h,k⟩ i (rfl|rfl)
    · exact h
    · exact k
  · intro h
    exact ⟨h _ (.inl rfl),h _ (.inr rfl)⟩
end WhiteheadDirect.WeakGraph
namespace WhiteheadDirect.WeakGraph
open Set Topology
open scoped unitInterval
def third (k : Fin 3) : C(I,I) := by
  refine ⟨fun s => ⟨((k.val : ℝ) + (s : ℝ)) / 3,?_,?_⟩,?_⟩
  · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) s.property.1) (by norm_num)
  · have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast (show k.val ≤ 2 by omega)
    linarith [s.property.2]
  · exact ((continuous_const.add continuous_subtype_val).div_const _).subtype_mk _
theorem third_onto (s : I) : ∃ k t, third k t = s := by
  by_cases h : 3 * (s : ℝ) ≤ 1
  · refine ⟨0,⟨3 * s,by linarith [s.property.1],h⟩,Subtype.ext ?_⟩
    norm_num [third]
  by_cases g : 3 * (s : ℝ) ≤ 2
  · refine ⟨1,⟨3 * s - 1,by linarith,by linarith⟩,Subtype.ext ?_⟩
    norm_num [third]
  · refine ⟨2,⟨3 * s - 2,by linarith,by linarith [s.property.2]⟩,Subtype.ext ?_⟩
    norm_num [third]
theorem third_quotient : IsQuotientMap (fun p : (Σ _ : Fin 3, I) => third p.1 p.2) := by
  refine IsQuotientMap.of_surjective_continuous ?_ (continuous_sigma_iff.mpr fun k =>
    (third k).continuous)
  intro t
  obtain ⟨k,s,e⟩ := third_onto t
  exact ⟨⟨k,s⟩,e⟩
theorem third_start : third 0 0 = 0 := Subtype.ext (by norm_num [third])
theorem third_end : third 2 1 = 1 := Subtype.ext (by norm_num [third])
def cut (b : Bool) : I := third (if b then 2 else 1) 0
theorem middle_nonempty (b : Bool) : cut b ≠ 0 ∧ cut b ≠ 1 := by
  cases b <;> constructor <;> intro he <;>
    have h := congrArg Subtype.val he <;> norm_num [cut,third] at h
theorem cut_inj : Function.Injective cut := by
  rintro (_|_) (_|_) h <;> try rfl
  all_goals have he := congrArg Subtype.val h; norm_num [cut,third] at he
theorem third_disj (i j : Fin 3) (s t : I) (h0 : s ≠ 0) (h1 : s ≠ 1)
    (he : third i s = third j t) : i = j ∧ s = t := by
  have hs : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (fun h => h0 (Subtype.ext h.symm))
  have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => h1 (Subtype.ext h))
  have h : ((i.val : ℝ) + (s : ℝ)) / 3 = ((j.val : ℝ) + (t : ℝ)) / 3 :=
    congrArg Subtype.val he
  have e : i = j := by
    rcases lt_trichotomy i.val j.val with h'|h'|h'
    · have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h'
      linarith [t.property.1]
    · exact Fin.ext h'
    · have hh : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h'
      linarith [t.property.2]
  subst j
  exact ⟨rfl,Subtype.ext (by linarith)⟩
theorem third_interior (i : Fin 3) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    third i s ≠ 0 ∧ third i s ≠ 1 := by
  constructor
  · intro h
    exact h0 (third_disj i 0 s 0 h0 h1 (h.trans third_start.symm)).2
  · intro h
    exact h1 (third_disj i 2 s 1 h0 h1 (h.trans third_end.symm)).2
end WhiteheadDirect.WeakGraph
namespace WhiteheadDirect.WeakGraph
open Set Topology
open scoped unitInterval
variable {V E X : Type*} [TopologicalSpace X] (a b : E → V)
def fromV (u : E × Fin 3) : V ⊕ E × Bool :=
  if u.2 = 0 then .inl (a u.1) else .inr (u.1,decide (u.2 = 2))
def toV (u : E × Fin 3) : V ⊕ E × Bool :=
  if u.2 = 2 then .inl (b u.1) else .inr (u.1,decide (u.2 = 1))
theorem distinct (u : E × Fin 3) : fromV a u ≠ toV b u := by
  rcases u with ⟨e,i⟩
  fin_cases i <;> simp [fromV,toV]
theorem unique (u w : E × Fin 3) :
    fromV a u = fromV a w → toV b u = toV b w → u = w := by
  rcases u with ⟨e,i⟩
  rcases w with ⟨f,j⟩
  fin_cases i <;> fin_cases j <;> simp [fromV,toV]
  tauto
theorem irreversible (u w : E × Fin 3) :
    fromV a u = toV b w → toV b u ≠ fromV a w := by
  rcases u with ⟨e,i⟩
  rcases w with ⟨f,j⟩
  fin_cases i <;> fin_cases j <;> simp [fromV,toV]
variable {a b} (G : WeakGraph a b X)
def node : V ⊕ E × Bool → X := Sum.elim G.pt fun p => G.arc p.1 (cut p.2)
theorem node_injective : Function.Injective G.node := by
  rintro (v|⟨e,i⟩) (w|⟨f,j⟩) h
  · exact congrArg Sum.inl (G.pinj h)
  · exact (not_or.mpr (middle_nonempty j) (G.away f _ v h.symm)).elim
  · exact (not_or.mpr (middle_nonempty i) (G.away e _ w h)).elim
  · obtain ⟨rfl,he⟩ := G.disj e f (cut i) (cut j) (middle_nonempty i).1 (middle_nonempty i).2 h
    rw [cut_inj he]
def subdivide : WeakGraph (fromV a) (toV b) X where
  pt := G.node
  arc u := (G.arc u.1).comp (third u.2)
  zero := by
    rintro ⟨e,i⟩
    fin_cases i
    · exact (congrArg (G.arc e) third_start).trans (G.zero e)
    · rfl
    · rfl
  one := by
    rintro ⟨e,i⟩
    fin_cases i
    · exact congrArg (G.arc e) (show third 0 1 = cut false from Subtype.ext (by norm_num [cut,third]))
    · exact congrArg (G.arc e) (show third 1 1 = cut true from Subtype.ext (by norm_num [cut,third]))
    · exact (congrArg (G.arc e) third_end).trans (G.one e)
  pinj := G.node_injective
  away := by
    rintro ⟨e,i⟩ s v h
    by_contra hn
    obtain ⟨h0,h1⟩ := not_or.mp hn
    have hu := third_interior i s h0 h1
    rcases v with v|⟨f,j⟩
    · exact not_or.mpr hu (G.away e _ v h)
    · have he := (G.disj e f (third i s) (cut j) hu.1 hu.2 h).2
      exact h0 (third_disj i _ s 0 h0 h1 he).2
  disj := by
    rintro ⟨e,i⟩ ⟨f,j⟩ s t h0 h1 h
    have hu := third_interior i s h0 h1
    obtain ⟨rfl,he⟩ := G.disj e f (third i s) (third j t) hu.1 hu.2 h
    obtain ⟨rfl,rfl⟩ := third_disj i j s t h0 h1 he
    exact ⟨rfl,rfl⟩
  cover := by
    intro x
    rcases G.cover x with ⟨v,rfl⟩|⟨e,t,rfl⟩
    · exact .inl ⟨.inl v,rfl⟩
    · obtain ⟨k,s,rfl⟩ := third_onto t
      exact .inr ⟨(e,k),s,rfl⟩
  closed := by
    intro A h
    exact G.closed A fun e => third_quotient.isCoinducing.isClosed_preimage.mp
      (isClosed_sigma_iff.mpr fun i => h (e,i))
theorem subdivide_stable (R : Set X)
    (stable : ∀ e s, s ≠ 0 → s ≠ 1 → G.arc e s ∈ R → ∀ t, G.arc e t ∈ R)
    (u : E × Fin 3) (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    G.subdivide.arc u t ∈ R ↔ G.subdivide.pt (fromV a u) ∈ R ∧ G.subdivide.pt (toV b u) ∈ R := by
  rw [← G.subdivide.zero,← G.subdivide.one]
  rcases u with ⟨e,i⟩
  change G.arc e (third i t) ∈ R ↔ G.arc e (third i 0) ∈ R ∧ G.arc e (third i 1) ∈ R
  constructor
  · intro h
    have hi := third_interior i t h0 h1
    exact ⟨stable e _ hi.1 hi.2 h _,stable e _ hi.1 hi.2 h _⟩
  · rintro ⟨hl,hr⟩
    fin_cases i
    · have hm : third 0 1 = cut false := Subtype.ext (by norm_num [cut,third])
      have hi := middle_nonempty false
      rw [← hm] at hi
      exact stable e _ hi.1 hi.2 hr _
    · have hi := middle_nonempty false
      exact stable e _ hi.1 hi.2 hl _
    · have hi := middle_nonempty true
      exact stable e _ hi.1 hi.2 hl _
end WhiteheadDirect.WeakGraph
namespace WhiteheadDirect
open Set Topology
open scoped unitInterval
variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
theorem graphTriangulation (R : Set (EdgeMap.graph X))
    (stable : ∀ (i : EdgeMap.edge X) (s : I), s ≠ 0 → s ≠ 1 →
      EdgeMap.path i s ∈ R → ∀ t, EdgeMap.path i t ∈ R) : Nonempty (GraphTriangulation R) := by
  let G := EdgeMap.weakGraph X
  obtain ⟨f,h⟩ := WeakGraph.realize _ _ (WeakGraph.distinct _ _) (WeakGraph.unique _ _)
    (WeakGraph.irreversible _ _) G.subdivide R (G.subdivide_stable R stable)
  exact ⟨{
    K := EdgeMap.vertex X ⊕ EdgeMap.edge X × Bool
    L := (EdgeMap.vertex X ⊕ EdgeMap.edge X × Bool) ⊕ EdgeMap.edge X × Fin 3
    D := WeakGraph.complex (WeakGraph.fromV (EdgeMap.left (X := X)))
      (WeakGraph.toV (EdgeMap.right (X := X)))
    small := WeakGraph.small _ _
    e := f
    keep := G.subdivide.pt ⁻¹' R
    mem := h }⟩
end WhiteheadDirect
namespace WhiteheadDirect
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
variable {X J : Type*} [TopologicalSpace X]
structure RelativeAttach (a : Attachment X J 2) (S : Set X) : Prop where
  closed : IsClosed S
  stable : ∀ j (z : Disk 2), ‖z.val‖ < 1 → a.chart j z ∈ S → ∀ w, a.chart j w ∈ S
namespace RelativeAttach
variable (a : Attachment X J 2) (S : Set X)
def R : Set a.lower := {x | x.val ∈ S}
abbrev Keep := {j : J // ∀ z, a.chart j z ∈ S}
def low : Set S := Subtype.val ⁻¹' a.lower
def chart (j : Keep a S) : C(Disk 2,S) :=
  ⟨fun z => ⟨a.chart j.val z,j.property z⟩,(a.chart j.val).continuous.subtype_mk _⟩
def q : low a S ⊕ (Σ _ : Keep a S, Disk 2) → S :=
  Sum.elim Subtype.val (fun p => chart a S p.1 p.2)
variable {a S} (h : RelativeAttach a S)
include h in
theorem quotient : IsQuotientMap (q a S) := by
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨?_,fun A => ⟨fun hA => hA.preimage (continuous_subtype_val.sumElim
    (continuous_sigma fun j => (chart a S j).continuous)),?_⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y|⟨j,z⟩,rfl⟩ := a.quotient.surjective x
    · exact ⟨.inl ⟨⟨y.val,hx⟩,y.property⟩,rfl⟩
    rcases (Attachment.disk_norm_le z).lt_or_eq with hz|hz
    · exact ⟨.inr ⟨⟨j,h.stable j z hz hx⟩,z⟩,rfl⟩
    · exact ⟨.inl ⟨⟨_,hx⟩,a.boundary j z hz⟩,rfl⟩
  intro hA
  let B : Set X := Subtype.val '' A
  have mem (x : S) : x.val ∈ B ↔ x ∈ A :=
    ⟨by rintro ⟨y,hy,e⟩; exact Subtype.val_injective e ▸ hy,fun hx => ⟨x,hx,rfl⟩⟩
  have lowerClosed : IsClosed (a.lower ∩ B) := by
    have hc : IsClosed (low a S) := a.closed_lower.preimage continuous_subtype_val
    have hf : IsClosed ((Subtype.val : low a S → S) ⁻¹' A) := hA.preimage continuous_inl
    convert h.closed.isClosedMap_subtype_val _ (hc.isClosedMap_subtype_val _ hf) using 1
    ext x
    constructor
    · rintro ⟨ha,y,hy,rfl⟩
      exact ⟨y,⟨⟨y,ha⟩,hy,rfl⟩,rfl⟩
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
      exact ⟨z.property,z.val,hz,rfl⟩
  suffices hh : IsClosed B by
    rw [← Set.preimage_image_eq A Subtype.val_injective]
    exact hh.preimage continuous_subtype_val
  apply a.quotient.isClosed_preimage.mp
  rw [isClosed_sum_iff,isClosed_sigma_iff]
  constructor
  · change IsClosed ((Subtype.val : a.lower → X) ⁻¹' B)
    convert lowerClosed.preimage (continuous_subtype_val (p := (· ∈ a.lower))) using 1
    exact Set.ext fun y => ⟨fun hy => ⟨y.property,hy⟩,fun hy => hy.2⟩
  intro j
  change IsClosed (a.chart j ⁻¹' B)
  by_cases hj : ∀ z, a.chart j z ∈ S
  · let k : Keep a S := ⟨j,hj⟩
    have hc : IsClosed (chart a S k ⁻¹' A) :=
      hA.preimage (continuous_inr.comp (continuous_sigmaMk (i := k)))
    convert hc using 1
    exact Set.ext fun z => mem (chart a S k z)
  · convert lowerClosed.preimage (a.chart j).continuous using 1
    ext z
    refine ⟨fun hz => ⟨?_,hz⟩,fun hz => hz.2⟩
    rcases (Attachment.disk_norm_le z).lt_or_eq with hlt|he
    · obtain ⟨x,_,e⟩ := hz
      exact (hj (h.stable j z hlt (e ▸ x.property))).elim
    · exact a.boundary j z he
def restrict : Attachment S (Keep a S) 2 where
  lower := low a S
  closed_lower := a.closed_lower.preimage continuous_subtype_val
  chart := chart a S
  boundary j z hz := a.boundary j.val z hz
  interior j z hz := a.interior j.val z hz
  disjoint j k z w hz hw he := by
    obtain ⟨hjk,hzw⟩ := a.disjoint j.val k.val z w hz hw (congrArg Subtype.val he)
    exact ⟨Subtype.ext hjk,hzw⟩
  quotient := h.quotient
def lowerEquiv : R a S ≃ₜ h.restrict.lower where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
@[simp] theorem lowerEquiv_val (x : R a S) : (h.lowerEquiv x).val.val = x.val.val := rfl
@[simp] theorem lowerEquiv_symm_val (x : h.restrict.lower) :
    (h.lowerEquiv.symm x).val.val = x.val.val := rfl
@[simp] theorem chart_val (j : Keep a S) (z : Disk 2) :
    (h.restrict.chart j z).val = a.chart j.val z := rfl
@[simp] theorem attach_val (j : Keep a S) (z : CyclicTowers.DiskHEP.Boundary 2) :
    (h.lowerEquiv.symm (Cells.attach h.restrict j z)).val = Cells.attach a j.val z := rfl
section CW
variable [T2Space X] [CWComplex (univ : Set X)]
private theorem cell (S : CWComplex.Subcomplex (univ : Set X))
    {n : ℕ} (i : Cell (X := X) n) (z : Disk n) (hz : ‖z.val‖ < 1)
    (hs : characteristic i z ∈ (S : Set X)) (w : Disk n) :
    characteristic i w ∈ (S : Set X) := by
  have ho : characteristic i z ∈ RelCWComplex.openCell n i :=
    ⟨z.val,by simpa only [Metric.mem_ball,dist_zero_right] using hz,rfl⟩
  have hi : i ∈ S.I n := by_contra fun hn =>
    (S.disjoint_openCell_subcomplex_of_not_mem hn).notMem_of_mem_left ho hs
  exact S.closedCell_subset_of_mem hi ⟨w.val,w.property,rfl⟩
theorem actual (hd : DimLETwo (univ : Set X)) (S : CWComplex.Subcomplex (univ : Set X)) :
    RelativeAttach (actualAttachment 2 hd) (S : Set X) where
  closed := S.closed
  stable := cell S
theorem edge (S : CWComplex.Subcomplex (univ : Set X)) (i : EdgeMap.edge X) (s : I)
    (h0 : s ≠ 0) (h1 : s ≠ 1) (hs : (EdgeMap.path i s).val ∈ (S : Set X)) (t : I) :
    (EdgeMap.path i t).val ∈ (S : Set X) := by
  let z := TwoSphere.pack (fun _ : Fin 1 => s)
  have hz : ‖z.val‖ < 1 := by
    refine (Attachment.disk_norm_le z).lt_of_ne fun e => ?_
    have he := Rose.Charts.time_boundary z (by rw [Metric.mem_sphere,dist_zero_right]; exact e)
    have time : Rose.Charts.time z = s :=
      congrFun (TwoSphere.unpack_pack (fun _ : Fin 1 => s)) 0
    rw [time] at he
    exact he.elim h0 h1
  exact cell S i z hz hs (TwoSphere.pack (fun _ : Fin 1 => t))
end CW
end RelativeAttach
end WhiteheadDirect
namespace WhiteheadDirect.AttachEquiv
open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open WhiteheadDirect.RelativeAttach
open scoped unitInterval
variable {X Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a : Attachment X J 2} {b : Attachment Y J 2} (E : AttachEquiv a b) {A : Set X} {B : Set Y}
theorem reindex_quotient {P Q : J → Prop} (d : Attachment Y (Subtype Q) 2)
    (eq : ∀ j, P j ↔ Q j) :
    IsQuotientMap (Sum.elim (Subtype.val : d.lower → Y)
      (fun p : Σ _ : Subtype P, Disk 2 => d.chart ⟨p.1.val,(eq _).mp p.1.property⟩ p.2)) := by
  cases (funext fun j => propext (eq j))
  exact d.quotient
def reindex {P Q : J → Prop} (d : Attachment Y (Subtype Q) 2)
    (eq : ∀ j, P j ↔ Q j) : Attachment Y (Subtype P) 2 where
  lower := d.lower
  closed_lower := d.closed_lower
  chart i := d.chart ⟨i.val,(eq _).mp i.property⟩
  boundary i := d.boundary ⟨i.val,(eq _).mp i.property⟩
  interior i := d.interior ⟨i.val,(eq _).mp i.property⟩
  disjoint i j z w hz hw h := by
    obtain ⟨he,hz⟩ := d.disjoint ⟨i.val,(eq _).mp i.property⟩
      ⟨j.val,(eq _).mp j.property⟩ z w hz hw h
    exact ⟨Subtype.ext (congrArg (Subtype.val : Subtype Q → J) he),hz⟩
  quotient := reindex_quotient d eq
variable (ha : RelativeAttach a A) (h : ∀ j, (∀ z, a.chart j z ∈ A) → ∀ z, b.chart j z ∈ B) (base : ∀ x : a.lower, x.val ∈ A → (E.e x).val ∈ B) (rev : ∀ y : b.lower, y.val ∈ B → (E.e.symm y).val ∈ A) (slide : ∀ j, (∀ z, a.chart j z ∈ A) → ∀ t z, (E.slide j (t,z)).val ∈ B) (back : ∀ j (z : Disk 2), ‖z.val‖ < 1 → b.chart j z ∈ B → ∀ w, a.chart j w ∈ A)
include ha h base rev back in
theorem relativeTarget : RelativeAttach b B := by
  have stable (j : J) (z : Disk 2) (hz : ‖z.val‖ < 1) (hm : b.chart j z ∈ B) :=
    h j (back j z hz hm)
  refine ⟨?_,stable⟩
  have low : IsClosed ((Subtype.val : b.lower → Y) ⁻¹' B) := by
    convert ha.closed.preimage (continuous_subtype_val.comp E.e.symm.continuous) using 1
    ext y
    refine ⟨rev y,fun hy => ?_⟩
    change y.val ∈ B
    simpa only [E.e.apply_symm_apply] using base (E.e.symm y) hy
  have both : IsClosed (b.lower ∩ B) := by
    convert b.closed_lower.isClosedMap_subtype_val _ low using 1
    ext y
    exact ⟨fun hy => ⟨⟨y,hy.1⟩,hy.2,rfl⟩,by rintro ⟨x,hx,rfl⟩; exact ⟨x.property,hx⟩⟩
  apply b.quotient.isClosed_preimage.mp
  rw [isClosed_sum_iff,isClosed_sigma_iff]
  refine ⟨low,fun j => ?_⟩
  change IsClosed (b.chart j ⁻¹' B)
  by_cases hj : ∀ z, b.chart j z ∈ B
  · rw [Set.eq_univ_of_forall (show ∀ z, z ∈ b.chart j ⁻¹' B from hj)]
    exact isClosed_univ
  · convert both.preimage (b.chart j).continuous using 1
    ext z
    refine ⟨fun hz => ⟨?_,hz⟩,fun hz => hz.2⟩
    rcases (Attachment.disk_norm_le z).lt_or_eq with hlt|he
    · exact (hj (stable j z hlt hz)).elim
    · exact b.boundary j z he
include ha h base rev slide back in
def relativeEquiv : ContinuousMap.HomotopyEquiv A B := by
  let hb := E.relativeTarget ha h base rev back
  have kept (j : J) : (∀ z, a.chart j z ∈ A) ↔ (∀ z, b.chart j z ∈ B) :=
    ⟨h j,fun hj => back j (diskCenter 2)
      (by change ‖(0 : Fin 2 → ℝ)‖ < 1; rw [norm_zero]; exact zero_lt_one) (hj _)⟩
  let b' : Attachment B (Keep a A) 2 := reindex hb.restrict kept
  let r : R a A ≃ₜ R b B := E.e.subtype fun x =>
    ⟨base x,fun hx => by
      change x.val ∈ A
      simpa only [E.e.symm_apply_apply] using rev (E.e x) hx⟩
  let e : ha.restrict.lower ≃ₜ b'.lower :=
    (ha.lowerEquiv.symm.trans r).trans hb.lowerEquiv
  suffices d : AttachEquiv ha.restrict b' from d.equiv
  refine ⟨e,fun j => ?_⟩
  refine {
    toFun := fun p => hb.lowerEquiv ⟨E.slide j.val p,slide _ j.property p.1 p.2⟩
    continuous_toFun := hb.lowerEquiv.continuous.comp ((E.slide j.val).continuous.subtype_mk _)
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }
  · exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.lower → Y) ((E.slide j.val).apply_zero z)))
  · exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : b.lower → Y) ((E.slide j.val).apply_one z)))
include ha h base rev slide back in
theorem relative : ∃ f : C(A,B), ∃ g : C(B,A), (g.comp f).Homotopic (ContinuousMap.id A) := by
  let d := E.relativeEquiv ha h base rev slide back
  exact ⟨d.toFun,d.invFun,d.left_inv⟩
end WhiteheadDirect.AttachEquiv
namespace WhiteheadDirect.Simplices
open Set Topology
open scoped Classical
variable {K L J T : Type*} {D : Simplices K L} {M : Simplices J T}
private theorem simplex_compact (D : Simplices K L) (l : L) : IsCompact (D.simplex l) := by
  refine (isCompact_Icc (a := (0 : K → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · unfold simplex
    rw [Set.ofPred_and,Set.ofPred_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    · rw [Set.ofPred_forall]
      refine isClosed_iInter fun i => ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun _ => isClosed_eq (continuous_apply i) continuous_const
  · intro x hx
    refine ⟨hx.1,fun i => ?_⟩
    change x i ≤ 1
    by_cases hi : i ∈ D.face l
    · exact (Finset.single_le_sum (fun j _ => hx.1 j) hi).trans hx.2.1.le
    · rw [hx.2.2 i hi]
      exact zero_le_one
namespace Inclusion
variable (e : D.Inclusion M) (full : ∀ t, {i | e.vertex i ∈ M.face t}.Nonempty →
      ∃ l, ∀ i, e.vertex i ∈ M.face t → i ∈ D.face l)
private theorem injective_map : Function.Injective e.map := by
  intro x y he
  refine Space.ext (funext fun i => ?_)
  have h := congrFun (congrArg Space.val he) (e.vertex i)
  simpa only [e.map_val,e.on_vertex] using h
private theorem contained (x : D.Space) (t : T) (hx : (e.map x).val ∈ M.simplex t)
    (l : L) (hl : ∀ i, e.vertex i ∈ M.face t → i ∈ D.face l) : x.val ∈ D.simplex l := by
  obtain ⟨s,h⟩ := x.property
  have off (i : K) (hi : i ∉ D.face l) : x.val i = 0 := by
    rw [← e.on_vertex x.val i]
    exact hx.2.2 _ (fun he => hi (hl i he))
  refine ⟨h.1, ?_, off⟩
  exact (Finset.sum_congr_of_eq_on_inter (fun i _ => h.2.2 i)
    (fun i _ => off i) (fun _ _ _ => rfl)).trans h.2.1
include full in
theorem image (y : M.Space) :
    y ∈ range e.map ↔ ∀ i, y ∈ M.star i → i ∈ range e.vertex := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact by_contra fun hn => ne_of_gt hi (e.outside _ _ hn)
  intro h
  obtain ⟨t,ht⟩ := y.property
  obtain ⟨j,hj⟩ := M.covered y
  obtain ⟨k,rfl⟩ := h _ hj
  obtain ⟨l,hl⟩ := full t ⟨k,by_contra fun hn => ne_of_gt hj (ht.2.2 _ hn)⟩
  have off (i : J) (hi : i ∉ (D.face l).image e.vertex) : y.val i = 0 := by
    apply le_antisymm _ (ht.1 i)
    by_contra! hpos
    obtain ⟨r,rfl⟩ := h _ hpos
    exact hi (Finset.mem_image.mpr ⟨r,hl r (by_contra fun hn => hpos.ne' (ht.2.2 _ hn)),rfl⟩)
  have mem : y.val ∘ e.vertex ∈ D.simplex l := by
    refine ⟨fun i => ht.1 _,?_,fun i hi => ht.2.2 _ (fun he => hi (hl i he))⟩
    change (∑ i ∈ D.face l, y.val (e.vertex i)) = 1
    rw [← Finset.sum_image e.inj.injOn]
    exact (Finset.sum_congr_of_eq_on_inter (fun i _ => ht.2.2 i)
      (fun i _ => off i) (fun _ _ _ => rfl)).trans ht.2.1
  refine ⟨⟨_,l,mem⟩,Space.ext (funext fun i => ?_)⟩
  rw [e.map_val]
  by_cases hi : i ∈ range e.vertex
  · obtain ⟨r,rfl⟩ := hi
    exact e.on_vertex _ r
  · rw [e.outside _ i hi]
    exact (le_antisymm (not_lt.mp fun hpos => hi (h _ hpos)) (ht.1 i)).symm
include full in
theorem closedEmbedding : IsClosedEmbedding e.map := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap e.map.continuous e.injective_map ?_
  intro A hA
  apply M.quotient.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  intro t
  change IsClosed (M.chart t ⁻¹' (e.map '' A))
  rcases (M.chart t ⁻¹' (e.map '' A)).eq_empty_or_nonempty with h|⟨z,x,_,hx⟩
  · rw [h]
    exact isClosed_empty
  obtain ⟨k,hk⟩ := D.covered x
  have hk' : e.vertex k ∈ M.face t := by
    by_contra hn
    have e0 := z.property.2.2 _ hn
    have hh := congrFun (congrArg Space.val hx) (e.vertex k)
    rw [e.map_val,e.on_vertex] at hh
    exact ne_of_gt hk (hh.trans e0)
  obtain ⟨l,hl⟩ := full t ⟨k,hk'⟩
  let : CompactSpace (D.simplex l) := isCompact_iff_compactSpace.mp (simplex_compact D l)
  have ha := (hA.preimage (D.continuous_chart l)).isCompact
  let f (z : D.simplex l) := (e.map (D.chart l z)).val
  have hc : Continuous f := M.continuous_val.comp (e.map.continuous.comp (D.continuous_chart l))
  convert (ha.image hc).isClosed.preimage
    (continuous_subtype_val : Continuous (Subtype.val : M.simplex t → J → ℝ)) using 1
  ext w
  constructor
  · rintro ⟨u,hu,he⟩
    have hs : (e.map u).val ∈ M.simplex t := by rw [he]; exact w.property
    exact ⟨⟨u.val,e.contained u t hs l hl⟩,hu,congrArg Space.val he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨D.chart l u,hu,Space.ext he⟩
end Inclusion
theorem induced {B : Type u} (N : Simplices B T) (S : Set B) :
    ∃ (K L : Type u) (D : Simplices K L) (e : D.Inclusion N),
      IsClosedEmbedding e.map ∧ ∀ y, y ∈ range e.map ↔ ∀ i, y ∈ N.star i → i ∈ S := by
  let D : Simplices S (range N.face) :=
    { face := fun l => l.val.subtype (· ∈ S)
      cover := by
        intro i
        obtain ⟨t,hi⟩ := N.cover i.val
        exact ⟨⟨N.face t,t,rfl⟩,Finset.mem_subtype.mpr hi⟩
      small := by
        rintro ⟨_,t,rfl⟩
        rw [Finset.card_subtype]
        exact (Finset.card_filter_le _ _).trans (N.small t) }
  let e : D.Inclusion N :=
    { vertex := Subtype.val
      inj := Subtype.val_injective
      faces := by
        rintro ⟨_,t,rfl⟩
        exact ⟨t,fun _ hi => Finset.mem_subtype.mp hi⟩ }
  have full : ∀ t, {i | e.vertex i ∈ N.face t}.Nonempty →
      ∃ l, ∀ i, e.vertex i ∈ N.face t → i ∈ D.face l :=
    fun t _ => ⟨⟨N.face t,t,rfl⟩,fun _ hi => Finset.mem_subtype.mpr hi⟩
  refine ⟨_,_,D,e,e.closedEmbedding full,fun y => ?_⟩
  rw [e.image full,show range e.vertex = S from Subtype.range_val]
end WhiteheadDirect.Simplices
namespace WhiteheadDirect
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
theorem diff : (P.ring j i) ≠ (P.ring j (RimGrid.next (P.grid j) i)) := by
  rw [ne_eq,P.ring_inj]
  exact ((P.grid j).apart i).symm
def core (r s : I) : P.shape.Space where
  val := wt (P.center j) (1-r) + wt (P.ring j i) ((r : ℝ)*(1-s)) + wt (P.ring j (RimGrid.next (P.grid j) i)) ((r : ℝ)*s)
  property := by
    refine ⟨.inr (⟨j,i⟩,0),Tile.mem (a := (P.center j)) (b := (P.ring j i)) (c := (P.ring j (RimGrid.next (P.grid j) i)))
      ?_ ?_ ?_ (sub_nonneg.mpr r.2.2) (mul_nonneg r.2.1 (sub_nonneg.mpr s.2.2))
      (mul_nonneg r.2.1 s.2.1) (by ring)⟩ <;> simp [shape,tile]
theorem continuous_core : Continuous fun z : I × I => P.core j i z.1 z.2 := by
  apply Tile.continuous_tile (.inr (⟨j,i⟩,0))
  · exact ((continuous_wt _ (by fun_prop)).add (continuous_wt _ (by fun_prop))).add
      (continuous_wt _ (by fun_prop))
  · intro z
    obtain ⟨r,s⟩ := z
    exact Tile.mem (a := (P.center j)) (b := (P.ring j i)) (c := (P.ring j (RimGrid.next (P.grid j) i)))
      (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile])
      (sub_nonneg.mpr r.2.2) (mul_nonneg r.2.1 (sub_nonneg.mpr s.2.2))
      (mul_nonneg r.2.1 s.2.1) (by ring)
theorem core_zero (s : I) : (P.core j i 0 s).val = wt (P.center j) 1 := by simp [core]
theorem core_one (s : I) : (P.core j i 1 s).val = wt (P.ring j i) (1-s) + wt (P.ring j (RimGrid.next (P.grid j) i)) s := by simp [core]
theorem core_join (r : I) : P.core j i r 1 = P.core j ((RimGrid.next (P.grid j)) i) r 0 := by
  apply Simplices.Space.ext
  simp [core]
theorem core_onto (y : P.shape.simplex (.inr (⟨j,i⟩,0))) :
    ∃ r s, (P.core j i r s).val = y.val := by
  obtain ⟨a,b,c,ha,hb,hc,one,eq⟩ := Tile.cover (a := (P.center j)) (b := (P.ring j i)) (c := (P.ring j (RimGrid.next (P.grid j) i)))
    (by ext; simp [shape,tile]) (P.center_ne_ring j j _) (P.diff j i) y
  let r : I := ⟨b+c,add_nonneg hb hc,by linarith⟩
  have ex : ∃ s : I, (b+c) * (s : ℝ) = c := by
    rcases (add_nonneg hb hc).eq_or_lt with h|h
    · exact ⟨0,by rw [← h,zero_mul]; linarith⟩
    · exact ⟨⟨c/(b+c),div_nonneg hc h.le,(div_le_iff₀ h).mpr (by linarith)⟩,
        mul_div_cancel₀ _ h.ne'⟩
  obtain ⟨s,hs⟩ := ex
  exact ⟨r,s,by
    simp only [core,r,eq,hs,show 1-(b+c)=a by linarith,
      show (b+c)*(1-(s : ℝ))=b by linarith]⟩
end CapPlan
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
def v (r s : I) := if (P.old (P.p j i)) = (P.old (P.p j (RimGrid.next (P.grid j) i))) then (1 - (r : ℝ))*s else min (s : ℝ) (1-r)
def bandVal (r s : I) :=
  let v := P.v j i r s
  wt (P.old (P.p j i)) ((r : ℝ) - (s-v)) + wt (P.old (P.p j (RimGrid.next (P.grid j) i))) ((s : ℝ)-v) +
    wt (P.ring j i) (1-(r : ℝ)-v) + wt (P.ring j (RimGrid.next (P.grid j) i)) v
theorem bounds (r s : I) : 0 ≤ P.v j i r s ∧ P.v j i r s ≤ (s : ℝ) ∧
    P.v j i r s ≤ 1 - (r : ℝ) ∧ (s : ℝ) - P.v j i r s ≤ r := by
  unfold v
  have a := sub_nonneg.mpr r.2.2
  split
  · exact ⟨mul_nonneg a s.2.1,mul_le_of_le_one_left s.2.1 (sub_le_self _ r.2.1),
      mul_le_of_le_one_right a s.2.2,by nlinarith [r.2.1,s.2.2]⟩
  · refine ⟨le_min s.2.1 a,min_le_left _ _,min_le_right _ _,?_⟩
    rcases le_total (s : ℝ) (1 - (r : ℝ)) with h|h
    · rw [min_eq_left h,sub_self]; exact r.2.1
    rw [min_eq_right h]; linarith [s.2.2]
theorem band_first (r s : I) (h : (P.old (P.p j i)) = (P.old (P.p j (RimGrid.next (P.grid j) i))) ∨ (s : ℝ) ≤ 1 - (r : ℝ)) :
    P.bandVal j i r s ∈ P.shape.simplex (.inr (⟨j,i⟩,1)) := by
  have low : wt (P.old (P.p j i)) ((r : ℝ) - (s-P.v j i r s)) + wt (P.old (P.p j (RimGrid.next (P.grid j) i))) ((s : ℝ)-P.v j i r s) = wt (P.old (P.p j i)) r := by
    by_cases he : (P.old (P.p j i)) = (P.old (P.p j (RimGrid.next (P.grid j) i)))
    · rw [he,Tile.add,sub_add_cancel]
    · have eq : P.v j i r s = s := by rw [v,if_neg he,min_eq_left (h.resolve_left he)]
      rw [eq,sub_self,sub_zero,wt_zero,add_zero]
  unfold bandVal
  dsimp only
  rw [low]
  exact Tile.mem (a := (P.old (P.p j i))) (b := (P.ring j i)) (c := (P.ring j (RimGrid.next (P.grid j) i)))
    (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile]) r.2.1
    (sub_nonneg.mpr (P.bounds j i r s).2.2.1) (P.bounds j i r s).1 (by ring)
theorem band_second (r s : I) (h : (P.old (P.p j i)) ≠ (P.old (P.p j (RimGrid.next (P.grid j) i))) ∧ 1 - (r : ℝ) ≤ (s : ℝ)) :
    P.bandVal j i r s ∈ P.shape.simplex (.inr (⟨j,i⟩,2)) := by
  have eq : P.v j i r s = 1 - (r : ℝ) := by rw [v,if_neg h.1,min_eq_right h.2]
  unfold bandVal
  dsimp only
  rw [eq,sub_self,wt_zero,add_zero]
  exact Tile.mem (a := (P.old (P.p j i))) (b := (P.old (P.p j (RimGrid.next (P.grid j) i)))) (c := (P.ring j (RimGrid.next (P.grid j) i)))
    (by simp [shape,tile]) (by simp [shape,tile]) (by simp [shape,tile])
    (by linarith [s.2.2]) (sub_nonneg.mpr h.2) (sub_nonneg.mpr r.2.2) (by ring)
def band (r s : I) : P.shape.Space where
  val := P.bandVal j i r s
  property := by
    by_cases h : (P.old (P.p j i)) = (P.old (P.p j (RimGrid.next (P.grid j) i))) ∨ (s : ℝ) ≤ 1 - (r : ℝ)
    · exact ⟨_,P.band_first j i r s h⟩
    push Not at h
    exact ⟨_,P.band_second j i r s ⟨h.1,h.2.le⟩⟩
theorem continuous_band : Continuous fun z : I × I => P.band j i z.1 z.2 := by
  let f (z : I × I) := P.band j i z.1 z.2
  have hv : Continuous fun z : I × I => P.v j i z.1 z.2 := by
    unfold v
    split <;> fun_prop
  have hc : Continuous fun z => (f z).val := by
    dsimp only [f,band,bandVal]
    exact (((continuous_wt _ (by fun_prop)).add (continuous_wt _ (by fun_prop))).add
      (continuous_wt _ (by fun_prop))).add (continuous_wt _ hv)
  by_cases e : (P.old (P.p j i)) = (P.old (P.p j (RimGrid.next (P.grid j) i)))
  · exact Tile.continuous_tile _ f hc (fun z => P.band_first j i z.1 z.2 (.inl e))
  let S := {z : I × I | (z.2 : ℝ) ≤ 1 - z.1}
  let T := {z : I × I | 1 - (z.1 : ℝ) ≤ z.2}
  have cs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have ct : IsClosed T := isClosed_le (by fun_prop) (by fun_prop)
  have cover : S ∪ T = univ := eq_univ_of_forall (fun z => le_total (z.2 : ℝ) (1 - (z.1 : ℝ)))
  rw [← continuousOn_univ,← cover]
  apply ContinuousOn.union_of_isClosed _ _ cs ct
  · exact continuousOn_iff_continuous_domRestrict.mpr (Tile.continuous_tile _ _
      (hc.comp continuous_subtype_val) (fun z : S => P.band_first j i _ _ (.inr z.2)))
  · exact continuousOn_iff_continuous_domRestrict.mpr (Tile.continuous_tile _ _
      (hc.comp continuous_subtype_val) (fun z : T => P.band_second j i _ _ ⟨e,z.2⟩))
end CapPlan
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
theorem band_zero (s : I) : P.band j i 0 s = P.core j i 1 s := by
  have eq : P.v j i 0 s = s := by
    unfold v
    split <;> simp [min_eq_left s.2.2]
  apply Simplices.Space.ext
  rw [P.core_one]
  simp [band,bandVal,eq]
theorem band_one (s : I) : (P.band j i 1 s).val = wt (P.old (P.p j i)) (1-s) + wt (P.old (P.p j (RimGrid.next (P.grid j) i))) s := by
  have eq : P.v j i 1 s = 0 := by
    unfold v
    split <;> simp [min_eq_right s.2.1]
  simp [band,bandVal,eq]
theorem band_start (r : I) : (P.band j i r 0).val = wt (P.old (P.p j i)) r + wt (P.ring j i) (1-r) := by
  have eq : P.v j i r 0 = 0 := by
    unfold v
    split <;> simp [min_eq_left (sub_nonneg.mpr r.2.2)]
  simp [band,bandVal,eq]
theorem band_end (r : I) : (P.band j i r 1).val = wt (P.old (P.p j (RimGrid.next (P.grid j) i))) r + wt (P.ring j (RimGrid.next (P.grid j) i)) (1-r) := by
  have eq : P.v j i r 1 = 1 - r := by
    unfold v
    split <;> simp [min_eq_right (sub_le_self 1 r.2.1)]
  simp [band,bandVal,eq]
theorem band_join (r : I) : P.band j i r 1 = P.band j ((RimGrid.next (P.grid j)) i) r 0 := by
  apply Simplices.Space.ext
  rw [P.band_end,P.band_start]
private theorem left (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (one : a+b+c = 1) : ∃ r s, (P.band j i r s).val = wt (P.old (P.p j i)) a + wt (P.ring j i) b + wt (P.ring j (RimGrid.next (P.grid j) i)) c := by
  let r : I := ⟨a,ha,by linarith⟩
  have h : 1 - (r : ℝ) = b+c := by dsimp [r]; linarith
  by_cases same : (P.old (P.p j i)) = (P.old (P.p j (RimGrid.next (P.grid j) i)))
  · have ex : ∃ s : I, (b+c) * (s : ℝ) = c := by
      rcases (add_nonneg hb hc).eq_or_lt with h|h
      · exact ⟨0,by rw [← h,zero_mul]; linarith⟩
      · exact ⟨⟨c/(b+c),div_nonneg hc h.le,(div_le_iff₀ h).mpr (by linarith)⟩,
          mul_div_cancel₀ _ h.ne'⟩
    obtain ⟨s,hs⟩ := ex
    have eq : P.v j i r s = c := by rw [v,if_pos same,h,hs]
    refine ⟨r,s,?_⟩
    simp only [band,bandVal,eq,h,add_sub_cancel_right]
    rw [same,Tile.add,sub_add_cancel]
  · let s : I := ⟨c,hc,by linarith⟩
    have eq : P.v j i r s = c := by
      rw [v,if_neg same,h,min_eq_left (by dsimp [s]; linarith)]
    refine ⟨r,s,?_⟩
    simp [band,bandVal,eq,r,s,show 1-a-c=b by linarith]
theorem band_first_onto (y : P.shape.simplex (.inr (⟨j,i⟩,1))) :
    ∃ r s, (P.band j i r s).val = y.val := by
  obtain ⟨a,b,c,ha,hb,hc,one,eq⟩ := Tile.cover (a := (P.old (P.p j i))) (b := (P.ring j i)) (c := (P.ring j (RimGrid.next (P.grid j) i)))
    (by ext; simp [shape,tile]) (by simp [old,ring]) (P.diff j i) y
  rw [eq]
  exact P.left j i a b c ha hb hc one
theorem band_second_onto (y : P.shape.simplex (.inr (⟨j,i⟩,2))) :
    ∃ r s, (P.band j i r s).val = y.val := by
  obtain ⟨a,b,c,ha,hb,hc,one,eq⟩ := Tile.cover (a := (P.old (P.p j i))) (b := (P.old (P.p j (RimGrid.next (P.grid j) i)))) (c := (P.ring j (RimGrid.next (P.grid j) i)))
    (by ext; simp [shape,tile]) (by simp [old,ring]) (by simp [old,ring]) y
  rw [eq]
  by_cases same : (P.old (P.p j i)) = (P.old (P.p j (RimGrid.next (P.grid j) i)))
  · obtain ⟨r,s,h⟩ := P.left j i (a+b) 0 c (add_nonneg ha hb) le_rfl hc (by linarith)
    exact ⟨r,s,by rw [h,← same,Tile.add,wt_zero,add_zero]⟩
  let r : I := ⟨a+b,add_nonneg ha hb,by linarith⟩
  let s : I := ⟨b+c,add_nonneg hb hc,by linarith⟩
  have h : 1 - (r : ℝ) = c := by dsimp [r]; linarith
  have eq : P.v j i r s = c := by rw [v,if_neg same,h,min_eq_right (by dsimp [s]; linarith)]
  refine ⟨r,s,?_⟩
  simp [band,bandVal,eq,r,s,show 1-(a+b)=c by linarith]
end CapPlan
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
theorem core_center (r s : I) (k : F) :
    (P.core j i r s).val (P.center k) = if k = j then 1 - (r : ℝ) else 0 := by
  by_cases h : k = j <;> simp [core,wt,center,ring,h]
theorem band_center (r s : I) (k : F) :
    (P.band j i r s).val (P.center k) = 0 := by
  simp [band,bandVal,wt,center,old,ring]
theorem band_right (r s : I) (h : (P.old (P.p j i)) ≠ (P.old (P.p j (RimGrid.next (P.grid j) i)))) :
    (P.band j i r s).val (P.old (P.p j (RimGrid.next (P.grid j) i))) = (s : ℝ) - P.v j i r s := by
  have he : P.p j ((RimGrid.next (P.grid j)) i) ≠ P.p j i := fun e => h (congrArg P.old e.symm)
  simp [band,bandVal,wt,old,he,ring]
theorem core_u (r s : I) :
    (P.core j i r s).val (P.ring j i) = (r : ℝ) * (1-s) := by
  simp only [core,Pi.add_apply,at_wt,off (P.diff j i),off (P.center_ne_ring j j i).symm,
    zero_add,add_zero]
theorem core_v (r s : I) :
    (P.core j i r s).val (P.ring j (RimGrid.next (P.grid j) i)) = (r : ℝ) * s := by
  simp only [core,Pi.add_apply,at_wt,off (P.diff j i).symm,
    off (P.center_ne_ring j j _).symm,zero_add]
theorem band_u (r s : I) :
    (P.band j i r s).val (P.ring j i) = 1 - (r : ℝ) - P.v j i r s := by
  simp only [band,bandVal,Pi.add_apply,at_wt,off (P.diff j i),add_zero]
  simp [wt,old,ring]
theorem band_v (r s : I) :
    (P.band j i r s).val (P.ring j (RimGrid.next (P.grid j) i)) = P.v j i r s := by
  simp only [band,bandVal,Pi.add_apply,at_wt,off (P.diff j i).symm,add_zero]
  simp [wt,old,ring]
theorem band_sum (r s : I) :
    (P.band j i r s).val (P.ring j i) + (P.band j i r s).val (P.ring j (RimGrid.next (P.grid j) i)) = 1 - (r : ℝ) := by
  rw [P.band_u,P.band_v,sub_add_cancel]
theorem core_sum (r s : I) :
    (P.core j i r s).val (P.ring j i) + (P.core j i r s).val (P.ring j (RimGrid.next (P.grid j) i)) = (r : ℝ) := by
  rw [P.core_u,P.core_v]
  ring
theorem band_v_zero (r s : I) (hr : (r : ℝ) < 1)
    (h : (P.band j i r s).val (P.ring j (RimGrid.next (P.grid j) i)) = 0) : s = 0 := by
  rw [P.band_v,v] at h
  apply Subtype.ext
  split at h
  · exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr hr).ne'
  · rcases le_total (s : ℝ) (1-r) with l|l
    · rwa [min_eq_left l] at h
    · rw [min_eq_right l] at h
      exact ((sub_pos.mpr hr).ne' h).elim
theorem band_inj (r s t w : I) (hr : (r : ℝ) < 1)
    (eq : P.band j i r s = P.band j i t w) : r = t ∧ s = w := by
  have h := P.band_sum j i r s
  rw [eq,P.band_sum] at h
  obtain rfl : r = t := Subtype.ext (by linarith)
  have he := P.band_v j i r s
  rw [eq,P.band_v] at he
  refine ⟨rfl,Subtype.ext ?_⟩
  by_cases same : (P.old (P.p j i)) = (P.old (P.p j (RimGrid.next (P.grid j) i)))
  · rw [v,v,if_pos same,if_pos same] at he
    exact (mul_left_cancel₀ (sub_pos.mpr hr).ne' he).symm
  · have hh := P.band_right j i r s same
    rw [eq,P.band_right _ _ _ _ same,he] at hh
    linarith
theorem core_inj (r s t w : I) (hr : 0 < (r : ℝ))
    (eq : P.core j i r s = P.core j i t w) : r = t ∧ s = w := by
  have h := P.core_sum j i r s
  rw [eq,P.core_sum] at h
  obtain rfl : r = t := Subtype.ext h.symm
  have he := P.core_v j i r s
  rw [eq,P.core_v] at he
  exact ⟨rfl,Subtype.ext (mul_left_cancel₀ hr.ne' he.symm)⟩
end CapPlan
end WhiteheadDirect
namespace WhiteheadDirect.RimGrid
open Set Metric Topology
open OAI.EilenbergGanea.CWCover
open scoped unitInterval
variable {n : ℕ} (g : RimGrid n)
theorem radius (i : Fin n) (r s : I) :
    ‖(r : ℝ) • (g.arc i s).val‖ = (r : ℝ) := by
  rw [norm_smul_of_nonneg r.2.1,mem_sphere_zero_iff_norm.mp (g.arc i s).property,mul_one]
def point (i : Fin n) (r s : I) : Disk 2 :=
  ⟨(r : ℝ) • (g.arc i s).val,mem_closedBall_zero_iff.mpr ((g.radius i r s).le.trans r.2.2)⟩
theorem norm (i : Fin n) (r s : I) : ‖(g.point i r s).val‖ = (r : ℝ) :=
  g.radius i r s
theorem point_one (i : Fin n) (s : I) : (g.point i 1 s).val = (g.arc i s).val :=
  one_smul ℝ _
theorem apex (i k : Fin n) (s t : I) : g.point i 0 s = g.point k 0 t := by
  apply Subtype.ext
  simp [point]
theorem hits (z : Disk 2) : ∃ i r s, g.point i r s = z := by
  by_cases h : ‖z.val‖ = 0
  · obtain ⟨i,s,_⟩ := g.onto ⟨1,by simp [Period.S]⟩
    exact ⟨i,0,s,Subtype.ext ((zero_smul ℝ _).trans (norm_eq_zero.mp h).symm)⟩
  let r : I := ⟨‖z.val‖,norm_nonneg _,mem_closedBall_zero_iff.mp z.property⟩
  let y : Period.S := ⟨‖z.val‖⁻¹ • z.val,by
    rw [mem_sphere_zero_iff_norm,norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ h]⟩
  obtain ⟨i,s,hi⟩ := g.onto y
  refine ⟨i,r,s,Subtype.ext ?_⟩
  change (r : ℝ) • (g.arc i s).val = z.val
  rw [hi]
  exact smul_inv_smul₀ h _
theorem point_eq {i k : Fin n} {r s u t : I} (e : g.point i r s = g.point k u t) :
    r = u ∧ (r = 0 ∨ g.arc i s = g.arc k t) := by
  have he : r = u := Subtype.ext (by rw [← g.norm i r s,e,g.norm])
  subst u
  refine ⟨rfl,or_iff_not_imp_left.mpr fun h => ?_⟩
  have h' : (r : ℝ) ≠ 0 := fun h₀ => h (Subtype.ext h₀)
  exact Subtype.ext (smul_right_injective _ h' (congrArg Subtype.val e))
theorem continuous_point (i : Fin n) : Continuous fun z : I × I => g.point i z.1 z.2 :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp ((g.arc i).continuous.comp continuous_snd))).subtype_mk _
def sectors : C((Σ _ : Fin n, I × I),Disk 2) :=
  ⟨fun z => g.point z.1 z.2.1 z.2.2,continuous_sigma_iff.mpr g.continuous_point⟩
theorem quotient_sectors : IsQuotientMap ⇑g.sectors := by
  apply IsQuotientMap.of_surjective_continuous _ g.sectors.continuous
  intro z
  obtain ⟨i,r,s,h⟩ := g.hits z
  exact ⟨⟨i,r,s⟩,h⟩
theorem fill {Y : Type*} [TopologicalSpace Y] (d : Fin n → I → I → Y)
    (con : ∀ i, Continuous fun z : I × I => d i z.1 z.2)
    (zero : ∀ i k s t, d i 0 s = d k 0 t)
    (joins : ∀ i r, d i r 1 = d (g.next i) r 0) :
    ∃ f : C(Disk 2,Y), ∀ i r s, f (g.point i r s) = d i r s := by
  let F : C((Σ _ : Fin n, I × I),Y) :=
    ⟨fun z => d z.1 z.2.1 z.2.2,continuous_sigma_iff.mpr con⟩
  have fact : Function.FactorsThrough F g.sectors := by
    rintro ⟨i,r,s⟩ ⟨k,u,t⟩ he
    change g.point i r s = g.point k u t at he
    obtain ⟨rfl,eq⟩ := g.point_eq he
    rcases eq with rfl|e
    · exact zero i k s t
    rcases g.unique i k s t e with ⟨rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · rfl
    · exact joins i r
    · exact (joins k r).symm
  exact ⟨g.quotient_sectors.lift F fact,fun i r s =>
    DFunLike.congr_fun (g.quotient_sectors.lift_comp F fact) ⟨i,r,s⟩⟩
end WhiteheadDirect.RimGrid
namespace WhiteheadDirect
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
open Tile
variable (P : CapPlan D F) (j : F) (i : Fin (P.n j))
def inn (r : I) : I := ⟨(r : ℝ)/2,by constructor <;> linarith [r.2.1,r.2.2]⟩
def out (r : I) : I := ⟨(1+(r : ℝ))/2,by constructor <;> linarith [r.2.1,r.2.2]⟩
@[simp] theorem inn_zero : inn 0 = 0 := Subtype.ext (by simp [inn])
@[simp] theorem out_one : out 1 = 1 := Subtype.ext (by norm_num [out])
theorem join_radius : inn 1 = out 0 := by apply Subtype.ext; simp [inn,out]
theorem halves (r : I) : (∃ t, inn t = r) ∨ ∃ t, out t = r := by
  rcases le_total (2*(r : ℝ)) 1 with h|h
  · exact .inl ⟨⟨2*(r : ℝ),by linarith [r.2.1],h⟩,Subtype.ext (by simp [inn])⟩
  · exact .inr ⟨⟨2*(r : ℝ)-1,by constructor <;> linarith [r.2.2]⟩,
      Subtype.ext (by simp [out])⟩
private theorem continuous_reparam {Y : Type*} [TopologicalSpace Y]
    (f : I → I → Y) (hf : Continuous (fun z : I × I => f z.1 z.2))
    {g : I → I} (hg : Continuous g) :
    Continuous (fun z : I × I => f (g z.1) z.2) :=
  hf.comp ((hg.comp continuous_fst).prodMk continuous_snd)
private theorem strips :
    ∃ f : C(I × I,P.shape.Space), (∀ r s, f (inn r,s) = P.core j i r s) ∧
      (∀ r s, f (out r,s) = P.band j i r s) := by
  let left (r : I) : I := ⟨min (2*(r : ℝ)) 1,
    le_min (by linarith [r.2.1]) zero_le_one,min_le_right _ _⟩
  let right (r : I) : I := ⟨max (2*(r : ℝ)-1) 0,
    le_max_right _ _,max_le (by linarith [r.2.2]) zero_le_one⟩
  have cl : Continuous left := by unfold left; fun_prop
  have cr : Continuous right := by unfold right; fun_prop
  let f (z : I × I) := if 2*(z.1 : ℝ) ≤ 1 then P.core j i (left z.1) z.2
    else P.band j i (right z.1) z.2
  have cf : Continuous f := by
    refine Continuous.if_le
      (continuous_reparam (P.core j i) (P.continuous_core j i) cl)
      (continuous_reparam (P.band j i) (P.continuous_band j i) cr)
      (by fun_prop) continuous_const ?_
    intro z h
    rw [show left z.1 = 1 from Subtype.ext (by simp [left,h]),
      show right z.1 = 0 from Subtype.ext (by simp [right,h]),P.band_zero]
  have first (r s : I) : f (inn r,s) = P.core j i r s := by
    unfold f
    rw [if_pos (by dsimp [inn]; linarith [r.2.2])]
    exact congrArg (fun t => P.core j i t s) (Subtype.ext (by simp [left,inn,show 2*((r : ℝ)/2) = r by ring,min_eq_left r.2.2]))
  refine ⟨⟨f,cf⟩,first,fun r s => ?_⟩
  change f (out r,s) = _
  rcases r.2.1.eq_or_lt with h|h
  · have eq : r = 0 := Subtype.ext h.symm
    rw [eq,← join_radius,first,P.band_zero]
  unfold f
  rw [if_neg (by dsimp [out]; linarith)]
  exact congrArg (fun t => P.band j i t s) (Subtype.ext (by simp [right,out,show 2*((1+(r : ℝ))/2)-1 = r by ring,max_eq_left r.2.1]))
structure Fill (P : CapPlan D F) where
  disk : F → C(Disk 2,P.shape.Space)
  inner : ∀ j i r s, disk j ((P.grid j).point i (inn r) s) = P.core j i r s
  outer : ∀ j i r s, disk j ((P.grid j).point i (out r) s) = P.band j i r s
theorem fill : Nonempty P.Fill := by
  choose f left right using P.strips
  have radial (j : F) : ∃ d : C(Disk 2,P.shape.Space),
      ∀ i r s, d ((P.grid j).point i r s) = f j i (r,s) := by
    apply (P.grid j).fill (fun i r s => f j i (r,s)) (fun i => (f j i).continuous)
    · intro i k s t
      rw [← inn_zero,left,left]
      exact Simplices.Space.ext ((P.core_zero _ _ _).trans (P.core_zero _ _ _).symm)
    · intro i r
      rcases halves r with ⟨t,rfl⟩|⟨t,rfl⟩
      · rw [left,left,P.core_join]
      · rw [right,right,P.band_join]
  choose d hd using radial
  exact ⟨⟨d,fun j i r s => (hd j i _ _).trans (left j i r s),
    fun j i r s => (hd j i _ _).trans (right j i r s)⟩⟩
end CapPlan
end WhiteheadDirect
namespace WhiteheadDirect.CapPlan
open Set Metric Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open CyclicTowers.DiskHEP (boundaryInclusion)
open scoped Classical
variable {K L F : Type u} {D : Simplices K L} (P : CapPlan D F)
theorem base_full : ∀ t, {i | P.base.vertex i ∈ P.shape.face t}.Nonempty →
    ∃ l, ∀ i, P.base.vertex i ∈ P.shape.face t → i ∈ D.face l := by
  rintro (l|⟨⟨j,i⟩,s⟩) _
  · refine ⟨l,fun k hk => ?_⟩
    obtain ⟨m,hm,h⟩ := Finset.mem_map.mp (show P.oldEmb k ∈ (D.face l).map P.oldEmb from hk)
    exact P.oldEmb.injective h ▸ hm
  obtain ⟨l,h,h'⟩ := P.edge j i
  refine ⟨l,fun k hk => ?_⟩
  have sub : k = P.p j i ∨ k = P.p j ((P.grid j).next i) := by
    change P.old k ∈ P.tile j i s at hk
    fin_cases s <;> simp [tile,old,ring,center] at hk <;> tauto
  rcases sub with rfl|rfl
  · exact h
  · exact h'
theorem old_chart (l : L) (y : P.shape.simplex (.inl l)) :
    P.shape.chart (.inl l) y ∈ range P.base.map := by
  rw [P.base.image P.base_full]
  intro i hi
  have mem : i ∈ (D.face l).map P.oldEmb := by_contra fun hn =>
    ne_of_gt hi (y.property.2.2 i hn)
  obtain ⟨k,_,h⟩ := Finset.mem_map.mp mem
  exact ⟨k,h⟩
private theorem closed_tile {Y Z W : Type*} [TopologicalSpace Z]
    [TopologicalSpace W] (f : Y → W) (g : Z → W) (hg : Continuous g)
    (sub : ∀ z, g z ∈ range f) (A : Set W) (closed : IsClosed (f '' (f ⁻¹' A))) :
    IsClosed (g ⁻¹' A) := by
  rw [image_preimage_eq_inter_range] at closed
  convert closed.preimage hg using 1
  exact Set.ext fun z => ⟨fun h => ⟨h,sub z⟩,fun h => h.1⟩
private theorem quotient (d : F → C(Disk 2,P.shape.Space))
    (cover : ∀ j i s (y : P.shape.simplex (.inr (⟨j,i⟩,s))),
      P.shape.chart _ y ∈ range (d j)) :
    IsQuotientMap (Sum.elim (Subtype.val : range P.base.map → P.shape.Space)
      (fun p : Σ _ : F, Disk 2 => d p.1 p.2)) := by
  let : T2Space P.shape.Space :=
    T2Space.of_injective_continuous (fun _ _ h => Simplices.Space.ext h) P.shape.continuous_val
  apply isQuotientMap_iff_isClosed.mpr
  refine ⟨?_,fun A => ⟨fun hA => hA.preimage (continuous_subtype_val.sumElim
    (continuous_sigma fun j => (d j).continuous)),?_⟩⟩
  · intro y
    obtain ⟨⟨l|⟨⟨j,i⟩,s⟩,z⟩,rfl⟩ := P.shape.quotient.surjective y
    · exact ⟨.inl ⟨_,P.old_chart l z⟩,rfl⟩
    · obtain ⟨w,hw⟩ := cover j i s z
      exact ⟨.inr ⟨j,w⟩,hw⟩
  intro hA
  rw [isClosed_sum_iff,isClosed_sigma_iff] at hA
  apply P.shape.quotient.isClosed_preimage.mp
  rw [isClosed_sigma_iff]
  rintro (l|⟨⟨j,i⟩,s⟩)
  · have hc := (P.base.closedEmbedding P.base_full).isClosed_range
    exact closed_tile (Subtype.val : range P.base.map → P.shape.Space)
      (P.shape.chart (.inl l)) (P.shape.continuous_chart _) (fun z => ⟨⟨_,P.old_chart l z⟩,rfl⟩)
      A (hc.isClosedMap_subtype_val _ hA.1)
  · have hc : IsClosed (d j ⁻¹' A) := hA.2 j
    exact closed_tile (d j) (P.shape.chart (.inr (⟨j,i⟩,s))) (P.shape.continuous_chart _)
      (cover j i s) A (hc.isCompact.image (d j).continuous).isClosed
theorem attachment (d : F → C(Disk 2,P.shape.Space)) (r : F → C(Period.S,D.Space))
    (rim : ∀ j z, d j (boundaryInclusion 2 z) = P.base.map (r j z))
    (off : ∀ j (z : Disk 2), ‖z.val‖ < 1 → d j z ∉ range P.base.map)
    (disj : ∀ j k (z w : Disk 2), ‖z.val‖ < 1 → ‖w.val‖ < 1 → d j z = d k w → j = k ∧ z = w)
    (cover : ∀ j i s (y : P.shape.simplex (.inr (⟨j,i⟩,s))),
      P.shape.chart _ y ∈ range (d j)) :
    ∃ (a : Attachment P.shape.Space F 2) (e : D.Space ≃ₜ a.lower),
      (∀ j, a.chart j = d j) ∧ (∀ j z, Cells.attach a j z = e (r j z)) ∧
      ∀ x, (e x).val = P.base.map x := by
  have hb := P.base.closedEmbedding P.base_full
  let a : Attachment P.shape.Space F 2 :=
    { lower := range P.base.map
      closed_lower := hb.isClosed_range
      chart := d
      boundary := by
        intro j z hz
        let w : Period.S := ⟨z.val,by rw [mem_sphere,dist_zero_right]; exact hz⟩
        exact ⟨r j w,(rim j w).symm⟩
      interior := off
      disjoint := disj
      quotient := P.quotient d cover }
  exact ⟨a,hb.isEmbedding.toHomeomorph,fun _ => rfl,fun j z => Subtype.ext (rim j z),
    fun _ => rfl⟩
end WhiteheadDirect.CapPlan
namespace WhiteheadDirect
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
variable {K L F : Type u} {D : Simplices K L}
open CyclicTowers.DiskHEP (boundaryInclusion)
namespace CapPlan.Fill
open Tile
variable {P : CapPlan D F} (d : P.Fill)
theorem cover (j : F) (i : Fin (P.n j)) (k : Fin 3)
    (y : P.shape.simplex (.inr (⟨j,i⟩,k))) : P.shape.chart _ y ∈ range (d.disk j) := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl
  · obtain ⟨r,s,h⟩ := P.core_onto j i y
    exact ⟨_,(d.inner j i r s).trans (Simplices.Space.ext h)⟩
  · obtain ⟨r,s,h⟩ := P.band_first_onto j i y
    exact ⟨_,(d.outer j i r s).trans (Simplices.Space.ext h)⟩
  · obtain ⟨r,s,h⟩ := P.band_second_onto j i y
    exact ⟨_,(d.outer j i r s).trans (Simplices.Space.ext h)⟩
theorem positive (j : F) (z : Disk 2) (hz : ‖z.val‖ < 1) :
    d.disk j z ∈ P.shape.star (P.center j) ∨ ∃ l, d.disk j z ∈ P.shape.star (P.ring j l) := by
  obtain ⟨i,r,s,rfl⟩ := (P.grid j).hits z
  rw [RimGrid.norm] at hz
  have enough (x : P.shape.Space)
      (h : 0 < x.val (P.ring j i) + x.val (P.ring j ((P.grid j).next i))) :
      ∃ l, x ∈ P.shape.star (P.ring j l) := by
    rcases lt_or_ge 0 (x.val (P.ring j i)) with l|l
    · exact ⟨i,l⟩
    exact ⟨(P.grid j).next i,show 0 < x.val _ by linarith⟩
  rcases halves r with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [d.inner]
    rcases u.2.1.eq_or_lt with h|h
    · left
      change 0 < (P.core j i u s).val (P.center j)
      rw [P.core_center,if_pos rfl,← h,sub_zero]
      exact zero_lt_one
    exact .inr (enough _ ((P.core_sum j i u s).symm ▸ h))
  · rw [d.outer]
    refine .inr (enough _ ?_)
    rw [P.band_sum]
    dsimp [out] at hz
    linarith
theorem away (j : F) (z : Disk 2) (hz : ‖z.val‖ < 1) :
    d.disk j z ∉ range P.base.map := by
  rw [P.base.image P.base_full]
  intro h
  rcases d.positive j z hz with hc|⟨i,hi⟩
  · obtain ⟨k,hk⟩ := h _ hc
    cases hk
  · obtain ⟨k,hk⟩ := h _ hi
    cases hk
variable (s : F → C(Period.S,D.Space)) (formula : ∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ))
include formula
theorem rim (j : F) (z : Period.S) :
    d.disk j (boundaryInclusion 2 z) = P.base.map (s j z) := by
  obtain ⟨i,t,rfl⟩ := (P.grid j).onto z
  have he : boundaryInclusion 2 ((P.grid j).arc i t) = (P.grid j).point i (out 1) t := by
    rw [out_one]
    exact Subtype.ext ((P.grid j).point_one i t).symm
  rw [he,d.outer]
  apply Simplices.Space.ext
  rw [P.band_one,P.base.map_val,formula]
  funext k
  rcases k with k|k
  · rw [show (Sum.inl k : P.Vertex) = P.base.vertex k from rfl,P.base.on_vertex]
    simp [base,old,wt]
  · rw [P.base.outside _ _ (by simp [base,old])]
    simp [old,wt]
theorem support (j : F) (z : Disk 2) (k : P.Vertex) (h : d.disk j z ∈ P.shape.star k) :
    (∃ i, k = P.old i ∧ ∃ t, s j t ∈ D.star i) ∨ k = P.center j ∨ ∃ l, k = P.ring j l := by
  obtain ⟨i,r,t,rfl⟩ := (P.grid j).hits z
  have tag (l : Fin (P.n j)) : ∃ w, s j w ∈ D.star (P.p j l) := by
    refine ⟨(P.grid j).arc l 0,?_⟩
    change 0 < (s j _).val _
    rw [formula]
    simp [wt]
  by_contra hn
  have H (l : Fin (P.n j)) : k ≠ P.old (P.p j l) := fun he => hn (.inl ⟨_,he,tag l⟩)
  have hc : k ≠ P.center j := fun he => hn (.inr (.inl he))
  have hr (l : Fin (P.n j)) : k ≠ P.ring j l := fun he => hn (.inr (.inr ⟨l,he⟩))
  change 0 < (d.disk j _).val k at h
  apply ne_of_gt h
  rcases halves r with ⟨u,rfl⟩|⟨u,rfl⟩
  · rw [d.inner]
    simp [core,wt,hr,hc]
  · rw [d.outer]
    simp [band,bandVal,wt,hr,H]
end CapPlan.Fill
end WhiteheadDirect
namespace WhiteheadDirect.CapPlan
open scoped unitInterval
variable {K L F : Type u} {D : Simplices K L} (P : CapPlan D F)
private theorem ring_face {j k : F} {i : Fin (P.n j)} {l : Fin (P.n k)}
    (e : P.ring j i = P.ring k l) : j = k :=
  (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj e))).1
private theorem sector
    (f : ∀ j, Fin (P.n j) → I → I → P.shape.Space) (valid : I → Prop)
    (pos : ∀ j i r s, valid r →
      (f j i r s).val (P.ring j i) + (f j i r s).val (P.ring j ((P.grid j).next i)) ≠ 0)
    (off : ∀ j i r s k l, P.ring k l ≠ P.ring j i →
      P.ring k l ≠ P.ring j ((P.grid j).next i) → (f j i r s).val (P.ring k l) = 0)
    (zero : ∀ j i r s, valid r →
      (f j i r s).val (P.ring j ((P.grid j).next i)) = 0 → s = 0)
    (join : ∀ j i r, f j i r 1 = f j ((P.grid j).next i) r 0)
    (inj : ∀ j i r s t w, valid r → f j i r s = f j i t w → r = t ∧ s = w)
    (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : valid r) (ht : valid t) (eq : f j i r s = f k l t w) :
    j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w := by
  have pair : P.ring j i = P.ring k l ∨ P.ring j i = P.ring k ((P.grid k).next l) ∨
      P.ring j ((P.grid j).next i) = P.ring k l ∨
      P.ring j ((P.grid j).next i) = P.ring k ((P.grid k).next l) := by
    by_contra! h
    have ne := pos j i r s hr
    rw [eq,off _ _ _ _ _ _ h.1 h.2.1,off _ _ _ _ _ _ h.2.2.1 h.2.2.2,add_zero] at ne
    exact ne rfl
  have face : j = k := by
    rcases pair with h|h|h|h <;> exact P.ring_face h
  subst k
  refine ⟨rfl,?_⟩
  let g := P.grid j
  have adj (a : Fin (P.n j)) (u v x y : I) (hu : valid u) (hx : valid x)
      (he : f j a u v = f j (g.next a) x y) :
      u = x ∧ g.arc a v = g.arc (g.next a) y := by
    have hy : y = 0 := by
      apply zero _ _ _ _ hx
      rw [← he]
      exact off _ _ _ _ _ _ (fun h => g.apart2 a ((P.ring_inj _ _ _).mp h))
        (fun h => g.apart (g.next a) ((P.ring_inj _ _ _).mp h))
    subst y
    rw [show f j (g.next a) x 0 = f j a x 1 from (join _ _ _).symm] at he
    obtain ⟨hu',rfl⟩ := inj _ _ _ _ _ _ hu he
    exact ⟨hu',g.joins a⟩
  have same (h : i = l) : r = t ∧ g.arc i s = g.arc l w := by
    subst l
    obtain ⟨e,rfl⟩ := inj _ _ _ _ _ _ hr eq
    exact ⟨e,rfl⟩
  simp only [P.ring_inj] at pair
  rcases pair with h|h|h|h
  · exact same h
  · subst i
    obtain ⟨a,b⟩ := adj l t w r s ht hr eq.symm
    exact ⟨a.symm,b.symm⟩
  · subst l
    exact adj i r s t w hr ht eq
  · exact same (g.next.injective h)
private theorem core_at_center (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (s t w : I)
    (eq : P.core j i 0 s = P.core k l t w) : j = k ∧ t = 0 := by
  have h := P.core_center j i 0 s j
  rw [eq,P.core_center,if_pos rfl] at h
  split at h
  · exact ⟨by assumption,Subtype.ext (by linarith)⟩
  · norm_num at h
theorem core_disj (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (eq : P.core j i r s = P.core k l t w) :
    j = k ∧ r = t ∧ (r = 0 ∨ (P.grid j).arc i s = (P.grid k).arc l w) := by
  by_cases hr : r = 0
  · subst r
    obtain ⟨e,h⟩ := P.core_at_center j k i l s t w eq
    exact ⟨e,h.symm,.inl rfl⟩
  have ht : t ≠ 0 := by
    rintro rfl
    exact hr (P.core_at_center k j l i w r s eq.symm).2
  have pos (u : I) (h : u ≠ 0) : 0 < (u : ℝ) :=
    lt_of_le_of_ne u.property.1 (fun e => h (Subtype.ext e.symm))
  suffices h : j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w from
    ⟨h.1,h.2.1,.inr h.2.2⟩
  refine P.sector P.core (fun u => 0 < (u : ℝ)) ?_ ?_ ?_ P.core_join P.core_inj
    j k i l r s t w (pos r hr) (pos t ht) eq
  · intro j i r s h
    rw [P.core_sum]
    exact h.ne'
  · intro j i r s k l h h'
    simp only [core,Pi.add_apply,Tile.off h,Tile.off h',Tile.off (P.center_ne_ring j k l).symm,
      add_zero]
  · intro j i r s h e
    rw [P.core_v] at e
    exact Subtype.ext ((mul_eq_zero.mp e).resolve_left h.ne')
theorem band_disj (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : (r : ℝ) < 1) (ht : (t : ℝ) < 1)
    (eq : P.band j i r s = P.band k l t w) :
    j = k ∧ r = t ∧ (P.grid j).arc i s = (P.grid k).arc l w := by
  refine P.sector P.band (fun u => (u : ℝ) < 1) ?_ ?_ P.band_v_zero P.band_join P.band_inj
    j k i l r s t w hr ht eq
  · intro j i r s h
    rw [P.band_sum]
    exact (sub_pos.mpr h).ne'
  · intro j i r s k l h h'
    have ho (x : K) : P.ring k l ≠ P.old x := by simp [ring,old]
    simp only [band,bandVal,Pi.add_apply,Tile.off h,Tile.off h',Tile.off (ho _),add_zero]
end WhiteheadDirect.CapPlan
namespace WhiteheadDirect
open Set Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval Classical
variable {K L F : Type u} {D : Simplices K L}
namespace CapPlan
variable {P : CapPlan D F}
private theorem separate (j k : F) (i : Fin (P.n j)) (l : Fin (P.n k)) (r s t w : I)
    (hr : (r : ℝ) < 1) : P.core j i r s ≠ P.band k l t w := by
  intro eq
  have h := P.core_center j i r s j
  rw [eq,P.band_center,if_pos rfl] at h
  linarith
private theorem pieces (r : I) (hr : (r : ℝ) < 1) :
    (∃ t : I, (t : ℝ) < 1 ∧ inn t = r) ∨ ∃ t : I, (t : ℝ) < 1 ∧ out t = r := by
  rcases halves r with ⟨t,rfl⟩|⟨t,rfl⟩
  · rcases t.2.2.lt_or_eq with h|h
    · exact .inl ⟨t,h,rfl⟩
    have e : t = 1 := Subtype.ext h
    exact .inr ⟨0,zero_lt_one,by rw [e,join_radius]⟩
  · dsimp [out] at hr
    exact .inr ⟨t,by linarith,rfl⟩
theorem Fill.disjoint (d : P.Fill) (j k : F) (z w : Disk 2) (hz : ‖z.val‖ < 1)
    (hw : ‖w.val‖ < 1) (eq : d.disk j z = d.disk k w) : j = k ∧ z = w := by
  obtain ⟨i,r,s,rfl⟩ := (P.grid j).hits z
  obtain ⟨l,t,v,rfl⟩ := (P.grid k).hits w
  rw [RimGrid.norm] at hz hw
  rcases pieces r hz with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩ <;>
    rcases pieces t hw with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
  · rw [d.inner,d.inner] at eq
    obtain ⟨rfl,rfl,h⟩ := P.core_disj j k i l a s b v eq
    refine ⟨rfl,?_⟩
    rcases h with rfl|e
    · rw [inn_zero]
      exact (P.grid j).apex i l s v
    exact Subtype.ext (congrArg (fun y : Period.S => (inn a : ℝ) • y.val) e)
  · rw [d.inner,d.outer] at eq
    exact (separate _ _ _ _ _ _ _ _ ha eq).elim
  · rw [d.outer,d.inner] at eq
    exact (separate _ _ _ _ _ _ _ _ hb eq.symm).elim
  · rw [d.outer,d.outer] at eq
    obtain ⟨rfl,rfl,e⟩ := P.band_disj j k i l a s b v ha hb eq
    exact ⟨rfl,Subtype.ext (congrArg (fun y : Period.S => (out a : ℝ) • y.val) e)⟩
theorem model (P : CapPlan D F) (s : F → C(Period.S,D.Space))
    (formula : ∀ j i t, (s j ((P.grid j).arc i t)).val = Tile.wt (P.p j i) (1 - (t : ℝ)) +
        Tile.wt (P.p j ((P.grid j).next i)) (t : ℝ)) :
    ∃ (b : Attachment P.shape.Space F 2) (e : D.Space ≃ₜ b.lower),
      (∀ j z, Cells.attach b j z = e (s j z)) ∧ (∀ x, (e x).val = P.base.map x) ∧
      (∀ j z i, b.chart j z ∈ P.shape.star i →
        (∃ k, i = P.old k ∧ ∃ t, s j t ∈ D.star k) ∨ i = P.center j ∨ ∃ l, i = P.ring j l) ∧
      ∀ j (z : Disk 2), ‖z.val‖ < 1 → (b.chart j z ∈ P.shape.star (P.center j) ∨
        ∃ l, b.chart j z ∈ P.shape.star (P.ring j l)) := by
  obtain ⟨d⟩ := P.fill
  obtain ⟨b,e,chart,rim,lower⟩ := P.attachment d.disk s (d.rim s formula)
    d.away d.disjoint d.cover
  refine ⟨b,e,rim,lower,?_,?_⟩
  · intro j z i
    rw [chart]
    exact d.support s formula j z i
  · intro j z
    rw [chart]
    exact d.positive j z
end CapPlan
end WhiteheadDirect
namespace WhiteheadDirect
open Set Metric Topology CyclicTowers.Topology
open OAI.EilenbergGanea.CWCover OAI.EilenbergGanea.CWCollar
open scoped unitInterval
namespace ReplaceCW
variable {F K L : Type u} {D : Simplices K L}
private theorem target (B : Stage.{u}) [ContractibleSpace B.ambient]
    (a : Attachment B.ambient F 2) (ha : RelativeAttach a B.carrier)
    (c : a.lower ≃ₜ D.Space) (keep : Set K)
    (mem : ∀ x : a.lower, x.val ∈ B.carrier ↔ ∀ k, c x ∈ D.star k → k ∈ keep)
    (P : CapPlan D F) (s : F → C(Period.S,D.Space))
    (H : ∀ j, (s j).Homotopy ((⟨c,c.continuous⟩ : C(a.lower,D.Space)).comp (Cells.attach a j)))
    (hs : ∀ j t z k, H j (t,z) ∈ D.star k → c (Cells.attach a j z) ∈ D.star k)
    (b : Attachment P.shape.Space F 2) (e : D.Space ≃ₜ b.lower)
    (rim : ∀ j z, Cells.attach b j z = e (s j z))
    (low : ∀ x, (e x).val = P.base.map x)
    (support : ∀ j z i, b.chart j z ∈ P.shape.star i →
      (∃ k, i = P.old k ∧ ∃ t, s j t ∈ D.star k) ∨
      i = P.center j ∨ ∃ l, i = P.ring j l)
    (inner : ∀ j z, ‖z.val‖ < 1 → (b.chart j z ∈ P.shape.star (P.center j) ∨
      ∃ l, b.chart j z ∈ P.shape.star (P.ring j l))) :
    SimplicialTarget B := by
  let E : AttachEquiv a b :=
    { e := c.trans e
      slide j :=
        { toFun := fun p => e (H j p)
          continuous_toFun := e.continuous.comp (H j).continuous
          map_zero_left := fun z => (congrArg e ((H j).apply_zero z)).trans (rim j z).symm
          map_one_left := fun z => congrArg e ((H j).apply_one z) } }
  let good (j : F) := ∀ z, a.chart j z ∈ B.carrier
  let V : Set P.Vertex := {v | match v with
    | .inl k => k ∈ keep
    | .inr (.inl j) => good j
    | .inr (.inr l) => good l.1}
  obtain ⟨K',L',N,d,hd,image⟩ := P.shape.induced V
  have old (x : D.Space) : (e x).val ∈ range d.map ↔ ∀ k, x ∈ D.star k → k ∈ keep := by
    rw [low,image]
    constructor
    · intro h k hk
      apply h (P.base.vertex k)
      change 0 < (P.base.map x).val (P.base.vertex k)
      rw [P.base.map_val,P.base.on_vertex]
      exact hk
    · intro h i hi
      obtain ⟨k,rfl⟩ : i ∈ range P.base.vertex :=
        by_contra fun hn => ne_of_gt hi (P.base.outside _ _ hn)
      change 0 < (P.base.map x).val (P.base.vertex k) at hi
      rw [P.base.map_val,P.base.on_vertex] at hi
      exact h k hi
  have onGraph (x : a.lower) : x.val ∈ B.carrier ↔ (E.e x).val ∈ range d.map :=
    (mem x).trans (old (c x)).symm
  have moves (j : F) (hj : good j) (t : I) (z : Period.S) (k : K)
      (hk : H j (t,z) ∈ D.star k) : k ∈ keep :=
    (mem (Cells.attach a j z)).mp (hj _) k (hs j t z k hk)
  have disks (j : F) (hj : good j) (z : Disk 2) : b.chart j z ∈ range d.map := by
    apply (image _).mpr
    intro i hi
    rcases support j z i hi with ⟨k,rfl,t,ht⟩|rfl|⟨l,rfl⟩
    · apply moves j hj 0 t k
      rwa [(H j).apply_zero]
    · exact hj
    · exact hj
  have back (j : F) (z : Disk 2) (hz : ‖z.val‖ < 1) (hm : b.chart j z ∈ range d.map) :
      good j := by
    rcases inner j z hz with hc|⟨l,hl⟩
    · exact (image _).mp hm _ hc
    · exact (image _).mp hm _ hl
  obtain ⟨f,g,hfg⟩ := E.relative (B := range d.map) ha disks (fun x => (onGraph x).mp)
    (fun y hy => (onGraph (E.e.symm y)).mpr (by rwa [E.e.apply_symm_apply]))
    (fun j hj t z => (old _).mpr (moves j hj t z)) back
  let d' := hd.isEmbedding.toHomeomorph
  let u := (⟨d'.symm,d'.symm.continuous⟩ : C(range d.map,N.Space)).comp f
  let v := g.comp (⟨d',d'.continuous⟩ : C(N.Space,range d.map))
  refine ⟨K',L',P.Vertex,P.Tiles,N,P.shape,E.equiv.symm.contractibleSpace,⟨d⟩,u,v,?_⟩
  have equiv : v.comp u = g.comp f :=
    ContinuousMap.ext fun x => congrArg g (d'.apply_symm_apply (f x))
  rwa [equiv]
end ReplaceCW
theorem simplicialTargetOfSubcomplexOfContractible (B : Stage.{u}) (h : IsSubcomplexOfContractible B) :
    SimplicialTarget B := by
  obtain ⟨X,_,_,_,_,hd,S,rfl⟩ := h
  let a := actualAttachment 2 hd
  let R : Set (EdgeMap.graph X) := {x | x.val ∈ (S : Set X)}
  obtain ⟨G⟩ := graphTriangulation R (RelativeAttach.edge S)
  let c : a.lower ≃ₜ G.D.Space := G.e
  let r (j : Cell (X := X) 2) :=
    (⟨c,c.continuous⟩ : C(a.lower,G.D.Space)).comp (Cells.attach a j)
  obtain ⟨P,s,H,formula,hs⟩ := capSlide r
  obtain ⟨b,e,rim,low,support,inner⟩ := P.model s formula
  let : ContractibleSpace (subspaceStage hd S).ambient := (inferInstance : ContractibleSpace X)
  exact ReplaceCW.target (subspaceStage hd S) a (RelativeAttach.actual hd S)
    c G.keep G.mem P s H hs b e rim low support inner
end WhiteheadDirect
namespace WhiteheadDirect
open Set Topology CyclicTowers.Topology
open scoped Topology.Homotopy
open OAI.EilenbergGanea.CWCover
theorem pointed_cover {X : Type u} [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (hd : DimLETwo (Set.univ : Set X)) (x : X)
    (h2 : Subsingleton (π_ 2 X x)) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X) (_ : IsCoveringMap p)
      (_ : ContractibleSpace E) (e : E), p e = x := by
  let A : Stage := { ambient := X, carrier := univ, dim := hd }
  let y : A.carrier := ⟨x, trivial⟩
  let : LocallyPathConnectedSpace A.carrier := A.localPathConnected
  let E := PathCover.Point y
  let e : E := PathCover.root y
  let p : E → X := (Homeomorph.Set.univ X) ∘ (PathCover.proj y)
  have hp : IsCoveringMap p :=
    (PathCover.covering A.goodNeighborhoods y).homeomorph_comp (Homeomorph.Set.univ X)
  let : T2Space E := t2Space hp
  let := cwComplex hp
  have he : DimLETwo (Set.univ : Set E) := cwComplex_dimension_le hp 2 hd
  let : Subsingleton (π_ (0+2) X (p e)) := h2
  have hu : Subsingleton (π_ 2 E e) := (coveringEquiv hp 0 e).injective.subsingleton
  have hc : ContractibleSpace E :=
    Cells.contractible he e (PathCover.piOne A.goodNeighborhoods e) hu
  exact ⟨E, inferInstance, p, hp, hc, e, rfl⟩
def TwoDimensionalWhitehead : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [CWComplex (Set.univ : Set Y)],
    DimLETwo (Set.univ : Set Y) → (∀ y : Y, Subsingleton (π_ 2 Y y)) → Aspherical Y
theorem twoDimensionalWhitehead : TwoDimensionalWhitehead.{u} := by
  intro X _ _ _ hd h2 x n
  obtain ⟨E, _, p, hp, hc, e, he⟩ := pointed_cover hd x (h2 x)
  let : Subsingleton (π_ (n+2) E e) := homotopyGroup_subsingleton_of_contractible e
  have hh : Subsingleton (π_ (n+2) X (p e)) := (coveringEquiv hp n e).surjective.subsingleton
  rwa [he] at hh
end WhiteheadDirect
namespace WhiteheadDirect.Last
open Topology unitInterval CyclicTowers.Topology RelCWComplex
open CyclicTowers.Presentation
open scoped Topology.Homotopy
open WhiteheadDirect.Plain (Rep Rel Q of_ambient divide)
theorem continuous_square : Continuous fun z : I × I => Rose.square z.1 z.2 := by
  refine TwoSphere.pack.continuous.comp (continuous_pi fun i => ?_)
  by_cases h : i = 0
  · simpa only [h,if_true] using continuous_fst
  · simpa only [h,if_false] using continuous_snd
section Numbered
open Nerve
variable {X Y : Type*} {B : Type} [LinearOrder B] {N : ℕ} {V : Fin N → Set X} {U : B → Set Y} {φ : Fin N → B}
structure Num (C : Coloring V U φ) where
  e : ℕ
  d : ℕ
  l : ℕ
  m : ℕ
  ee : Fin e ≃ Edge V φ
  ek : Fin d ≃ Face V φ
  el : Fin l ≃ C.L
  ej : Fin m ≃ C.J
theorem exists_num (C : Coloring V U φ) : Nonempty (Num C) :=
  ⟨⟨_,_,_,_,(Finite.equivFin (Edge V φ)).symm,(Finite.equivFin (Face V φ)).symm,
    (Finite.equivFin C.L).symm,(Finite.equivFin C.J).symm⟩⟩
namespace Num
variable {C : Coloring V U φ} (D : Num C)
def s (a : Fin D.e × Bool) : Fin N := C.plan.vertex (D.ee a.1,a.2)
def p (a : Fin D.e) : Fin D.l := D.el.symm (C.name (D.ee a))
def c (k : Fin D.d) : Fin D.m := D.ej.symm (C.image (D.ek k))
def w (j : Fin D.m) : Fin 3 → Fin D.l × Bool :=
  ![(D.el.symm (C.ab (D.ej j)),false),(D.el.symm (C.bc (D.ej j)),false),
    (D.el.symm (C.ac (D.ej j)),true)]
def b (k : Fin D.d) : Fin 3 → Fin D.e × Bool :=
  ![(D.ee.symm (D.ek k).ab,false),(D.ee.symm (D.ek k).bc,false),(D.ee.symm (D.ek k).ac,true)]
theorem hp : D.p.Surjective :=
  D.el.symm.surjective.comp (C.name_onto.comp D.ee.surjective)
theorem hc : D.c.Surjective :=
  D.ej.symm.surjective.comp (C.image_onto.comp D.ek.surjective)
theorem hw (k : Fin D.d) (i : Fin 3) : D.w (D.c k) i = (D.p (D.b k i).1,(D.b k i).2) := by
  have h : D.ej (D.c k) = C.image (D.ek k) := D.ej.apply_symm_apply _
  unfold w
  rw [h]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact congrArg (fun a => (D.el.symm (C.name a),false)) (D.ee.apply_symm_apply (D.ek k).ab).symm
  · exact congrArg (fun a => (D.el.symm (C.name a),false)) (D.ee.apply_symm_apply (D.ek k).bc).symm
  · exact congrArg (fun a => (D.el.symm (C.name a),true)) (D.ee.apply_symm_apply (D.ek k).ac).symm
theorem hs (k : Fin D.d) (i : Fin 3) :
    D.s (D.b k i) = D.s ((D.b k (finRotate _ i)).1,!(D.b k (finRotate _ i)).2) := by
  have h (a : Edge V φ) (x : Bool) : D.s (D.ee.symm a,x) = C.plan.vertex (a,x) :=
    congrArg (fun a => C.plan.vertex (a,x)) (D.ee.apply_symm_apply a)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact (h (D.ek k).ab false).trans (h (D.ek k).bc true).symm
  · exact (h (D.ek k).bc false).trans (h (D.ek k).ac false).symm
  · exact (h (D.ek k).ac true).trans (h (D.ek k).ab true).symm
theorem relator (j : Fin D.m) :
    FreeGroup.map D.el (FreeGroup.mk (List.ofFn (D.w j)))⁻¹ = C.plan.relator (D.ej j) := by
  change _ = (FreeGroup.of (C.ac (D.ej j)))⁻¹ *
    (FreeGroup.of (C.bc (D.ej j)) * (FreeGroup.of (C.ab (D.ej j)) * 1))
  have h : FreeGroup.mk (List.ofFn (D.w j)) =
      (FreeGroup.of (D.el.symm (C.ab (D.ej j))))⁻¹ *
        ((FreeGroup.of (D.el.symm (C.bc (D.ej j))))⁻¹ *
          FreeGroup.of (D.el.symm (C.ac (D.ej j)))) := by
    simp only [w,List.ofFn_succ,List.ofFn_zero]
    rfl
  rw [h]
  simp only [map_inv,map_mul,FreeGroup.map.of,Equiv.apply_symm_apply,mul_one,mul_inv_rev,inv_inv,
    mul_assoc]
theorem ambient (amb : Ambient.{0} C.plan.relator) :
    Ambient.{0} fun j => (FreeGroup.mk (List.ofFn (D.w j)))⁻¹ :=
  amb.renumber D.ej D.el D.relator
variable (S : C.plan.Space)
abbrev Src := Q N D.e D.d D.s (fun _ => 3) D.b
abbrev Tgt := Q 1 D.l D.m 0 (fun _ => 3) D.w
def up : Rep N D.e D.d → S.A.stage.carrier
  | .inl i => (S.A.base (S.G.point i)).val
  | .inr (.inl (a,t)) => (S.A.base (S.G.path (D.ee a) (σ t))).val
  | .inr (.inr (k,t,u)) => S.A.disks.chart (D.ek k) (Rose.square t u)
theorem continuous_up : Continuous (D.up S) := by
  refine continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_sum_dom.mpr ⟨?_,?_⟩⟩
  · exact continuous_prod_of_discrete_left.mpr fun a =>
      continuous_subtype_val.comp (S.A.base.continuous.comp
        ((S.G.path (D.ee a)).continuous.comp unitInterval.continuous_symm))
  · exact continuous_prod_of_discrete_left.mpr fun a =>
      (S.A.disks.chart (D.ek a)).continuous.comp continuous_square
theorem bottom (k : Fin D.d) (i : Fin 3) (r t : I) (h : (t * (3 : ℕ) : ℝ) = i + r) :
    S.A.disks.chart (D.ek k) (Rose.square t 0) =
      (S.A.base (S.G.path (D.ee (D.b k i).1) (if (D.b k i).2 then σ r else r))).val := by
  obtain ⟨⟨j,q⟩,hx⟩ := C.plan.face.surjective (D.ek k)
  have hb (a : Edge V φ) (x : I) : (S.A.base (S.G.path a x)).val =
      (S.A.base (S.G.path (D.ee (D.ee.symm a)) x)).val := by rw [D.ee.apply_symm_apply]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · have e := S.bottom j q (j,0) [(j,2),(j,1)] [] rfl r t (by simpa [Coloring.plan,Coloring.word] using h)
    rw [C.plan_ab,hx] at e
    exact e.trans (hb _ _)
  · have e := S.bottom j q (j,1) [(j,2)] [(j,0)] rfl r t (by simpa [Coloring.plan,Coloring.word] using h)
    rw [C.plan_bc,hx] at e
    exact e.trans (hb _ _)
  · have e := S.bottom j q (j,2) [] [(j,1),(j,0)] rfl r t (by simpa [Coloring.plan,Coloring.word] using h)
    rw [C.plan_ca,hx] at e
    exact e.trans (hb _ _)
theorem up_rel (x y : Rep N D.e D.d) (h : Rel N D.e D.d D.s (fun _ => 3) D.b x y) :
    D.up S x = D.up S y := by
  rcases h with ⟨a,_|_,rfl,rfl⟩|⟨k,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
  · change (S.A.base (S.G.path (D.ee a) (σ 0))).val = _
    rw [unitInterval.symm_zero]
    exact congrArg (fun z => (S.A.base z).val) (S.G.one (D.ee a))
  · change (S.A.base (S.G.path (D.ee a) (σ 1))).val = _
    rw [unitInterval.symm_one]
    exact congrArg (fun z => (S.A.base z).val) (S.G.zero (D.ee a))
  · exact S.sides (D.ek k) t u h
  · refine (D.bottom S k i r t h).trans ?_
    change _ = (S.A.base (S.G.path (D.ee (D.b k i).1) (σ (bif (D.b k i).2 then r else σ r)))).val
    cases (D.b k i).2
    · simp only [cond_false,Bool.false_eq_true,if_false,unitInterval.symm_symm]
    · rfl
theorem down : ∃ g : C(S.A.stage.carrier,D.Src), ∀ x, g (D.up S x) = Quot.mk _ x := by
  have hq : Continuous (Quot.mk (Rel N D.e D.d D.s (fun _ => 3) D.b)) := continuous_quot_mk
  have hs (a : Edge V φ) (x : Bool) : D.s (D.ee.symm a,x) = C.plan.vertex (a,x) :=
    congrArg (fun a => C.plan.vertex (a,x)) (D.ee.apply_symm_apply a)
  obtain ⟨g0,h0,hp⟩ := S.G.glue (Y := D.Src) (fun i => Quot.mk _ (.inl i))
    (fun a => ⟨fun t => Quot.mk _ (.inr (.inl (D.ee.symm a,σ t))),hq.comp (by fun_prop)⟩)
    (fun a => by
      change (Quot.mk _ (.inr (.inl (D.ee.symm a,σ 0))) : D.Src) = _
      rw [unitInterval.symm_zero,← hs]
      exact Quot.sound (.inl ⟨_,true,rfl,rfl⟩))
    (fun a => by
      change (Quot.mk _ (.inr (.inl (D.ee.symm a,σ 1))) : D.Src) = _
      rw [unitInterval.symm_one,← hs]
      exact Quot.sound (.inl ⟨_,false,rfl,rfl⟩))
  let l : C(S.A.disks.lower,D.Src) := g0.comp ⟨S.A.base.symm,S.A.base.symm.continuous⟩
  have hl (y) : l (S.A.base y) = g0 y := congrArg g0 (S.A.base.symm_apply_apply y)
  have hp' (a : Fin D.e) (t : I) : g0 (S.G.path (D.ee a) t) = Quot.mk _ (.inr (.inl (a,σ t))) := by
    refine (hp _ _).trans ?_
    change (Quot.mk _ (.inr (.inl (D.ee.symm (D.ee a),σ t))) : D.Src) = _
    rw [D.ee.symm_apply_apply]
  have bot (k : Fin D.d) (t : I) (y : S.A.disks.lower)
      (hy : y.val = S.A.disks.chart (D.ek k) (Rose.square t 0)) :
      Quot.mk _ (.inr (.inr (k,t,0))) = l y := by
    obtain ⟨i,r,h⟩ := divide (k := 3) (by decide) t
    rw [show y = S.A.base (S.G.path (D.ee (D.b k i).1) (if (D.b k i).2 then σ r else r)) from
      Subtype.ext (hy.trans (D.bottom S k i r t h)),hl,hp']
    refine (Quot.sound (.inr ⟨k,t,0,rfl,.inr ⟨rfl,i,r,h,rfl⟩⟩)).trans ?_
    cases (D.b k i).2
    · rfl
    · simp only [cond_true,if_true,unitInterval.symm_symm]
  obtain ⟨g,h1,h2⟩ := Cells.glue S.A.disks l
    (fun k => ⟨fun z => Quot.mk _ (.inr (.inr (D.ek.symm k,Rose.U z,Rose.Vt z))),
      hq.comp (continuous_inr.comp (continuous_inr.comp (continuous_const.prodMk
        (Rose.continuous_U.prodMk Rose.continuous_Vt))))⟩) (by
    intro k z hz
    obtain ⟨k,rfl⟩ := D.ek.surjective k
    change (Quot.mk _ (.inr (.inr (D.ek.symm (D.ek k),Rose.U z,Rose.Vt z))) : D.Src) = _
    rw [D.ek.symm_apply_apply]
    rcases Rose.boundary_square z hz with h|h
    · rw [h]
      exact bot k _ _ (congrArg (S.A.disks.chart (D.ek k)) (by rw [← h,Rose.square_uv]))
    · refine (Quot.sound (.inr ⟨k,_,_,rfl,.inl ⟨h,rfl⟩⟩)).trans (bot k 0 _ ?_)
      change S.A.disks.chart (D.ek k) z = _
      rw [← S.sides (D.ek k) _ _ h,Rose.square_uv])
  refine ⟨g,?_⟩
  rintro (i|⟨a,t⟩|⟨k,t,u⟩)
  · exact (h1 _).trans ((hl _).trans (h0 i))
  · refine (h1 _).trans ((hl _).trans ((hp' a (σ t)).trans ?_))
    rw [unitInterval.symm_symm]
  · refine (h2 _ _).trans ?_
    change (Quot.mk _ (.inr (.inr (D.ek.symm (D.ek k),Rose.U (Rose.square t u),
      Rose.Vt (Rose.square t u)))) : D.Src) = _
    rw [Pause.horizontal,Pause.vertical,D.ek.symm_apply_apply]
theorem up_surjective : Function.Surjective (D.up S) := by
  intro x
  obtain ⟨y|⟨k,z⟩,rfl⟩ := S.A.disks.quotient.surjective x
  · obtain ⟨y,rfl⟩ := S.A.base.surjective y
    rcases S.G.cover y with ⟨i,rfl⟩|⟨a,t,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · obtain ⟨a,rfl⟩ := D.ee.surjective a
      refine ⟨.inr (.inl (a,σ t)),?_⟩
      change (S.A.base (S.G.path (D.ee a) (σ (σ t)))).val = _
      rw [unitInterval.symm_symm]
      rfl
  · obtain ⟨k,rfl⟩ := D.ek.surjective k
    refine ⟨.inr (.inr (k,Rose.U z,Rose.Vt z)),?_⟩
    change S.A.disks.chart (D.ek k) (Rose.square (Rose.U z) (Rose.Vt z)) = _
    rw [Rose.square_uv]
    rfl
theorem homeo : ∃ h : D.Src ≃ₜ S.A.stage.carrier, ∀ x, h (Quot.mk _ x) = D.up S x := by
  obtain ⟨g,hg⟩ := D.down S
  let a : D.Src → S.A.stage.carrier := Quot.lift (D.up S) (D.up_rel S)
  have ha : Continuous a := continuous_quot_lift _ (D.continuous_up S)
  refine ⟨⟨⟨a,g,?_,?_⟩,ha,g.continuous⟩,fun _ => rfl⟩
  · rintro ⟨x⟩
    exact hg x
  · intro y
    obtain ⟨x,rfl⟩ := D.up_surjective S y
    exact congrArg a (hg x)
def out : Rep 1 D.l D.m → S.B.stage.carrier
  | .inl _ => S.B.pt.val
  | .inr (.inl (a,t)) => (S.B.b.edge (D.el a) (σ t)).val
  | .inr (.inr (j,t,u)) => S.B.disks.chart (D.ej j) (Rose.square t u)
theorem continuous_out : Continuous (D.out S) := by
  refine continuous_sum_dom.mpr ⟨continuous_of_discreteTopology,continuous_sum_dom.mpr ⟨?_,?_⟩⟩
  · exact continuous_prod_of_discrete_left.mpr fun a =>
      continuous_subtype_val.comp ((S.B.b.edge (D.el a)).continuous.comp unitInterval.continuous_symm)
  · exact continuous_prod_of_discrete_left.mpr fun a =>
      (S.B.disks.chart (D.ej a)).continuous.comp continuous_square
theorem loop (j : Fin D.m) (i : Fin 3) (r t : I) (h : (t * (3 : ℕ) : ℝ) = i + r) :
    S.B.loop (D.ej j) t =
      S.B.b.edge (D.el (D.w j i).1) (if (D.w j i).2 then σ r else r) := by
  have hb (a : C.L) (x : I) : S.B.b.edge a x = S.B.b.edge (D.el (D.el.symm a)) x := by
    rw [D.el.apply_symm_apply]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · have e := S.B.interval (D.ej j) (C.ab (D.ej j),true) [(C.ac (D.ej j),false),(C.bc (D.ej j),true)]
      [] rfl r t (by simpa [Plan.word,Coloring.plan,Coloring.word] using h)
    exact e.trans (hb _ _)
  · have e := S.B.interval (D.ej j) (C.bc (D.ej j),true) [(C.ac (D.ej j),false)]
      [(C.ab (D.ej j),true)] rfl r t (by simpa [Plan.word,Coloring.plan,Coloring.word] using h)
    exact e.trans (hb _ _)
  · have e := S.B.interval (D.ej j) (C.ac (D.ej j),false) []
      [(C.bc (D.ej j),true),(C.ab (D.ej j),true)] rfl r t
        (by simpa [Plan.word,Coloring.plan,Coloring.word] using h)
    exact e.trans (hb _ _)
theorem out_rel (x y : Rep 1 D.l D.m) (h : Rel 1 D.l D.m 0 (fun _ => 3) D.w x y) :
    D.out S x = D.out S y := by
  rcases h with ⟨a,_|_,rfl,rfl⟩|⟨k,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
  · change (S.B.b.edge (D.el a) (σ 0)).val = _
    rw [unitInterval.symm_zero]
    exact congrArg Subtype.val (S.B.b.edge (D.el a)).target
  · change (S.B.b.edge (D.el a) (σ 1)).val = _
    rw [unitInterval.symm_one]
    exact congrArg Subtype.val (S.B.b.edge (D.el a)).source
  · exact (S.B.sides (D.ej k) t u h).trans (S.B.sides (D.ej k) 0 0 (.inl rfl)).symm
  · refine ((S.B.bottom (D.ej k) t).trans (congrArg Subtype.val (D.loop S k i r t h))).trans ?_
    change _ = (S.B.b.edge (D.el (D.w k i).1) (σ (bif (D.w k i).2 then r else σ r))).val
    cases (D.w k i).2
    · simp only [cond_false,Bool.false_eq_true,if_false,unitInterval.symm_symm]
    · rfl
def outMap : C(D.Tgt,S.B.stage.carrier) :=
  ⟨Quot.lift (D.out S) (D.out_rel S),continuous_quot_lift _ (D.continuous_out S)⟩
def lab (x : Rep N D.e D.d) : Rep 1 D.l D.m :=
  x.map 0 (.map (.map D.p id) (.map D.c id))
theorem lab_rel (x y : Rep N D.e D.d) (h : Rel N D.e D.d D.s (fun _ => 3) D.b x y) :
    Rel 1 D.l D.m 0 (fun _ => 3) D.w (D.lab x) (D.lab y) := by
  rcases h with ⟨a,_|_,rfl,rfl⟩|⟨k,t,u,rfl,⟨h,rfl⟩|⟨rfl,i,r,h,rfl⟩⟩
  · exact .inl ⟨D.p a,false,rfl,rfl⟩
  · exact .inl ⟨D.p a,true,rfl,rfl⟩
  · exact .inr ⟨D.c k,t,u,rfl,.inl ⟨h,rfl⟩⟩
  · refine .inr ⟨D.c k,t,0,rfl,.inr ⟨rfl,i,r,h,?_⟩⟩
    rw [D.hw]
    rfl
theorem continuous_lab : Continuous D.lab := by
  refine Continuous.sumMap continuous_of_discreteTopology (Continuous.sumMap ?_ ?_)
  · exact continuous_of_discreteTopology.prodMap continuous_id
  · exact continuous_of_discreteTopology.prodMap continuous_id
def push : C(D.Src,D.Tgt) :=
  ⟨Quot.map D.lab D.lab_rel,continuous_quot_lift _ (continuous_quot_mk.comp D.continuous_lab)⟩
theorem push_eq (pt : ∀ i, S.f (S.A.base (S.G.point i)).val = S.B.pt.val)
    (h : D.Src ≃ₜ S.A.stage.carrier) (hh : ∀ x, h (Quot.mk _ x) = D.up S x) (x : D.Src) :
    S.f (h x) = D.outMap S (D.push x) := by
  obtain ⟨x⟩ := x
  change S.f (h (Quot.mk _ x)) = D.out S (D.lab x)
  rw [hh]
  rcases x with i|⟨a,t⟩|⟨k,t,u⟩
  · exact pt i
  · refine (S.edge (D.ee a,true) (σ t)).trans ?_
    change (S.B.b.edge (C.name (D.ee a)) (σ t)).val =
      (S.B.b.edge (D.el (D.el.symm (C.name (D.ee a)))) (σ t)).val
    rw [D.el.apply_symm_apply]
  · obtain ⟨⟨j,q⟩,hx⟩ := C.plan.face.surjective (D.ek k)
    change S.f (S.A.disks.chart (D.ek k) _) = S.B.disks.chart (D.ej (D.ej.symm (C.image (D.ek k)))) _
    rw [D.ej.apply_symm_apply,← hx,C.plan_face_image]
    exact S.disk ⟨j,q⟩ _
end Num
end Numbered
def Null : Prop :=
  let Q := fun (v e d : ℕ) (s : Fin e × Bool → Fin v) (n : Fin d → ℕ)
      (b : ∀ k, Fin (n k) → Fin e × Bool) =>
    Quot fun x y : Fin v ⊕ Fin e × I ⊕ Fin d × I × I =>
      (∃ a t, x = .inr (.inl (a, bif t then 1 else 0)) ∧ y = .inl (s (a, t))) ∨
      ∃ k t u, x = .inr (.inr (k, t, u)) ∧
        ((t = 0 ∨ t = 1 ∨ u = 1) ∧ y = .inr (.inr (k, 0, 0)) ∨
        u = 0 ∧ ∃ (i : Fin (n k)) (r : I), (t * n k : ℝ) = i + r ∧
          y = .inr (.inl ((b k i).1, bif (b k i).2 then r else σ r)))
  ∀ (v e d l m : ℕ) (s : Fin e × Bool → Fin v)
    (p : Fin e → Fin l) (c : Fin d → Fin m) (n : Fin m → ℕ) (w : ∀ j, Fin (n j) → Fin l × Bool)
    (b : ∀ k, Fin (n (c k)) → Fin e × Bool) (U T : Type) (q : T → FreeGroup (Fin l ⊕ U)),
    let g := Sum.elim (fun j => .map .inl (.mk (.ofFn (w j)))) q
    let X := Q v e d s (n ∘ c) b
    p.Surjective → c.Surjective → (∀ k i, w (c k) i = (p (b k i).1, (b k i).2) ∧
      s (b k i) = s ((b k (finRotate _ i)).1, !(b k (finRotate _ i)).2)) →
    Subgroup.normalClosure (Set.range g) = ⊤ →
    LinearIndependent ℤ (fun x => Additive.ofMul (Abelianization.of (g x))) →
    ConnectedSpace X → (∃ x, ∀ h : FundamentalGroup X x →* Multiplicative ℤ, ¬(⇑h).Surjective) →
    ∀ f : C(X, Q 1 l m 0 n w),
      (∀ x, f (.mk _ x) = .mk _ (x.map 0 (.map (.map p id) (.map c id)))) → f.Nullhomotopic
theorem sphere_loop (x : TwoSphere.stage.{0}.carrier) (γ : Path x x) : γ.Homotopic (.refl x) := by
  let := TwoSphere.stage.{0}.localPathConnected
  let := TwoSphere.connected.{0}
  let : PathConnectedSpace TwoSphere.stage.{0}.carrier := .of_locallyPathConnectedSpace
  have inj := TwoSphere.covering_injective
    (PathCover.covering TwoSphere.stage.{0}.goodNeighborhoods x)
    (fun y => ⟨⟨y,.mk (PathConnectedSpace.somePath x y)⟩,rfl⟩)
  obtain ⟨L,h0,h1,_⟩ := PathCover.lift γ (.refl x)
  have he : L 0 = L 1 := inj (by rw [h0,h1]; rfl)
  rw [h0,h1] at he
  have h2 := eq_of_heq (PathCover.Point.mk.inj he).2
  rw [Path.Homotopic.Quotient.refl_trans] at h2
  exact (Path.Homotopic.Quotient.exact h2).symm
theorem simply {B : Type*} [TopologicalSpace B] [PathConnectedSpace B] {A : Type*}
    [TopologicalSpace A] (a : A) (ha : ∀ γ : Path a a, γ.Homotopic (.refl a)) (p : C(A,B))
    (hp : Function.Surjective (FundamentalGroup.map p a)) : SimplyConnectedSpace B := by
  have h0 : Subsingleton (FundamentalGroup A a) := by
    refine ⟨fun u v => ?_⟩
    have (w : FundamentalGroup A a) : w = 1 := by
      obtain ⟨γ⟩ := w
      exact Quotient.sound (ha γ)
    rw [this u,this v]
  have h1 : Subsingleton (FundamentalGroup B (p a)) := hp.subsingleton
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,fun y γ => ?_⟩
  have h2 : Subsingleton (FundamentalGroup B y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (p a) y)).symm.injective.subsingleton
  exact Quotient.exact (h2.elim (FundamentalGroup.fromPath (Quotient.mk _ γ))
    (FundamentalGroup.fromPath (Quotient.mk _ (.refl y))))
theorem nerve_null (pn : Null) {Y : Type*} {J : Type} [Fintype J] [LinearOrder J] {U : J → Set Y}
    {Z : Type*} [TopologicalSpace Z] (neU : ∀ j, (U j).Nonempty) (two : Nerve.Two U)
    (amb : Ambient.{0} (Nerve.relation U)) (f : C(TwoSphere.stage.{0}.carrier,Z))
    (a : C(TwoSphere.stage.{0}.carrier,Nerve U)) (b : C(Nerve U,Z))
    (ha : f.Homotopic (b.comp a)) : f.Nullhomotopic := by
  by_contra hf
  let A := TwoSphere.stage.{0}
  let := TwoSphere.finite.{0}
  let := TwoSphere.connected.{0}
  let : CompactSpace A.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  let := A.localPathConnected
  let : PathConnectedSpace A.carrier := .of_locallyPathConnectedSpace
  obtain ⟨n,V,φ,g,C,R,hom⟩ := Nerve.factor a
  let := R.connected
  obtain ⟨i,_⟩ := Nerve.cover V (Classical.arbitrary (Nerve V))
  let : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨S,points⟩ := C.plan.space_based.{0}
  obtain ⟨D⟩ := C.charts S R.ne
  let e := D.homeo (C.two two)
  have sc := e.symm.surjective.connectedSpace e.symm.continuous
  let p : C(A.carrier,S.A.stage.carrier) := ⟨fun x => e.symm (g x),
    e.symm.continuous.comp g.continuous⟩
  have ep (x) : e (p x) = g x := e.apply_symm_apply _
  have geo : D.map.comp p = g := ContinuousMap.ext ep
  obtain ⟨r,hr⟩ := C.based_factor S R.ne neU D points b
  have step : f.Homotopic (b.comp (C.push.comp g)) :=
    ha.trans ((ContinuousMap.Homotopic.refl b).comp hom)
  rw [← geo] at step
  have comm : f.Homotopic (r.comp (S.f.comp p)) := step.trans (hr.comp (.refl p))
  refine essential_of_factor p r comm hf ?_
  obtain ⟨N⟩ := exists_num C
  obtain ⟨h,hh⟩ := N.homeo S
  let := S.A.stage.localPathConnected
  let : PathConnectedSpace S.A.stage.carrier := .of_locallyPathConnectedSpace
  let x0 : A.carrier := Classical.arbitrary _
  have s1 : SimplyConnectedSpace S.A.stage.carrier :=
    simply x0 (sphere_loop x0) p (R.epi.change e p ep x0)
  have s2 : SimplyConnectedSpace N.Src := h.toHomotopyEquiv.simplyConnectedSpace
  have conn : ConnectedSpace N.Src := inferInstance
  have noZ : ∃ x, ∀ h : FundamentalGroup N.Src x →* Multiplicative ℤ, ¬(⇑h).Surjective :=
    ⟨h.symm (p x0),fun q hq => by
      have : Subsingleton (FundamentalGroup N.Src (h.symm (p x0))) :=
        inferInstanceAs (Subsingleton (Path.Homotopic.Quotient _ _))
      exact not_subsingleton (Multiplicative ℤ) hq.subsingleton⟩
  have null : N.push.Nullhomotopic := by
    obtain ⟨U,T,q,ncl,ind⟩ := of_ambient _ (N.ambient (C.ambient amb))
    exact pn _ _ _ _ _ N.s N.p N.c (fun _ => 3) N.w N.b U T q N.hp N.hc
      (fun k i => ⟨N.hw k i,N.hs k i⟩) ncl ind conn noZ N.push (fun _ => rfl)
  have eq : S.f = (N.outMap S).comp (N.push.comp ⟨h.symm,h.symm.continuous⟩) := by
    refine ContinuousMap.ext fun y => ?_
    have := N.push_eq S points h hh (h.symm y)
    rwa [h.apply_symm_apply] at this
  rw [eq]
  exact (null.comp_left _).comp_right _
theorem refinement {K L J T : Type} {D : Simplices K L} {M : Simplices J T}
    [ContractibleSpace M.Space] (e : D.Inclusion M) (l : L) :
    ∃ y : M.Space, ∀ i, l ∈ D.sets i → y ∈ M.star (e.vertex i) := by
  obtain ⟨t,ht⟩ := e.faces l
  by_cases h : (D.face l).Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨y,hy⟩ := M.refines t ⟨_,ht i hi⟩
    exact ⟨y,fun i h => hy _ (ht i h)⟩
  exact ⟨Classical.arbitrary _,fun i hi => (h ⟨i,hi⟩).elim⟩
theorem simplicial_null (pn : Null) {K L J T : Type} {D : Simplices K L} {M : Simplices J T}
    [ContractibleSpace M.Space] (e : D.Inclusion M) (f : C(TwoSphere.stage.{0}.carrier,D.Space)) :
    f.Nullhomotopic := by
  classical
  let := TwoSphere.finite.{0}
  let : CompactSpace TwoSphere.stage.{0}.carrier :=
    isCompact_iff_compactSpace.mp (CyclicTowers.CWStage.finite_compact _)
  obtain ⟨_,_,_,_,S,d,p,hp⟩ := D.finite_map f
  let q := d.map.comp ⟨S.nerve.symm,S.nerve.symm.continuous⟩
  have he : q.comp p = f := ContinuousMap.ext hp
  let : LinearOrder J := linearOrderOfSTO WellOrderingRel
  let i := d.trans e
  let := Mesh.order i.vertex i.inj
  have amb := M.stars.presentation S.sets i.vertex (Mesh.strict _ i.inj) (refinement i)
  exact nerve_null pn S.sets_ne S.two amb f p q (by rw [he])
section Null
variable {N X Y : Type*} [Fintype N] [TopologicalSpace X] [TopologicalSpace Y]
omit [Fintype N] in
theorem descend_null {x : X} (f : Ω^ N X x) (hf : GenLoop.Homotopic f GenLoop.const) :
    (descend f).Nullhomotopic := by
  obtain ⟨H⟩ := hf
  let c : C(I^N,C(I,X)) := ContinuousMap.curry
    ⟨fun z : (I^N) × I => H (z.2,z.1),H.continuous.comp continuous_swap⟩
  have hc (u : I^N) (hu : u ∈ Cube.boundary N) : c u = ContinuousMap.const I x :=
    ContinuousMap.ext fun t => (H.eq_fst t hu).trans (GenLoop.boundary f u hu)
  let d : C(CubeSphere N,C(I,X)) :=
    ⟨Quot.lift c fun u v h => (hc u h.1).trans (hc v h.2).symm,continuous_quot_lift _ c.continuous⟩
  refine ⟨x,⟨{ toFun := fun p => d p.2 p.1
               continuous_toFun := (ContinuousMap.continuous_uncurry_of_continuous d).comp
                 continuous_swap
               map_zero_left := ?_
               map_one_left := ?_ }⟩⟩
  · rintro ⟨u⟩
    exact H.apply_zero u
  · rintro ⟨u⟩
    exact H.apply_one u
omit [Fintype N] in
theorem null_of_subsingleton [Nonempty N] (h : ∀ x : X, Subsingleton (HomotopyGroup N X x))
    (f : C(CubeSphere N,X)) : f.Nullhomotopic := by
  let pt : I^N := fun _ => 0
  have hpt : pt ∈ Cube.boundary N := ⟨Classical.arbitrary N,Or.inl rfl⟩
  let g : Ω^ N X (f (quotientPoint pt)) :=
    ⟨f.comp ⟨quotientPoint,continuous_quotientPoint⟩,fun u hu => congrArg f (boundary_eq hu hpt)⟩
  have hg : GenLoop.Homotopic g GenLoop.const :=
    Quotient.exact ((h _).elim (⟦g⟧ : HomotopyGroup N X _) ⟦GenLoop.const⟧)
  have he : descend g = f := ContinuousMap.ext (by rintro ⟨u⟩; rfl)
  exact he ▸ descend_null g hg
theorem dominated [Nonempty N] (h : ∀ x : X, Subsingleton (HomotopyGroup N X x))
    (a : C(Y,X)) (b : C(X,Y)) (hab : (b.comp a).Homotopic (ContinuousMap.id Y)) (y : Y) :
    Subsingleton (HomotopyGroup N Y y) := by
  refine homotopyGroup_subsingleton_of_null y fun f => ?_
  obtain ⟨z,hz⟩ := (null_of_subsingleton h (a.comp f)).comp_right b
  exact ⟨z,(ContinuousMap.Homotopic.comp hab.symm (.refl f)).trans hz⟩
theorem homeo_group [Nonempty N] (e : X ≃ₜ Y) (h : ∀ y : Y, Subsingleton (HomotopyGroup N Y y))
    (x : X) : Subsingleton (HomotopyGroup N X x) := by
  refine dominated h ⟨e,e.continuous⟩ ⟨e.symm,e.symm.continuous⟩ ?_ x
  rw [show (⟨e.symm,e.symm.continuous⟩ : C(Y,X)).comp ⟨e,e.continuous⟩ = ContinuousMap.id X from
    ContinuousMap.ext e.symm_apply_apply]
end Null
theorem target_piTwo (pn : Null) {B : Stage.{0}} (h : SimplicialTarget B) (y : B.carrier) :
    Subsingleton (π_ 2 B.carrier y) := by
  obtain ⟨K,L,J,T,D,M,hM,⟨e⟩,a,b,hab⟩ := h
  refine homotopyGroup_subsingleton_of_null y fun f => ?_
  obtain ⟨z,hz⟩ := ((simplicial_null pn e (a.comp (f.comp TwoSphere.toCube))).comp_left
    TwoSphere.fromCube).comp_right b
  refine ⟨z,ContinuousMap.Homotopic.trans ?_ hz⟩
  have he : f = (f.comp TwoSphere.toCube).comp TwoSphere.fromCube := ContinuousMap.ext fun x => by
    change f x = f (TwoSphere.toCube (TwoSphere.fromCube x))
    rw [TwoSphere.toCube_fromCube]
  conv_lhs => rw [he]
  exact hab.symm.comp (ContinuousMap.Homotopic.refl ((f.comp TwoSphere.toCube).comp TwoSphere.fromCube))
def inner (A : Stage.{0}) (E : CWComplex.Subcomplex A.carrier) :
    letI := A.internal
    CWComplex.Subcomplex (Set.univ : Set A.carrier) :=
  letI := A.internal
  ⟨Subtype.val ⁻¹' (E : Set A.ambient),E.I,E.closed'.preimage continuous_subtype_val,by
      have h := E.union'
      ext x
      have hx := Set.ext_iff.mp h x.val
      simp only [Set.empty_union,Set.mem_iUnion] at hx ⊢
      refine Iff.trans ?_ hx
      refine exists_congr fun n => exists_congr fun j => ?_
      rw [Stage.internal_openCell]
      rfl⟩
theorem step (sim : ∀ B : Stage.{0}, IsSubcomplexOfContractible B → SimplicialTarget B)
    (high : ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [CWComplex (Set.univ : Set Y)],
      DimLETwo (Set.univ : Set Y) → (∀ y : Y, Subsingleton (π_ 2 Y y)) → Aspherical Y)
    (pn : Null) (A : Stage.{0}) (hA : Aspherical A.carrier)
    (E : CWComplex.Subcomplex A.carrier) : Aspherical (E : Set A.ambient) := by
  let := A.internal
  have hd : DimLETwo (Set.univ : Set A.carrier) := A.dim
  let S := inner A E
  have hS : Aspherical (S : Set A.carrier) := by
    rintro ⟨x,hx⟩ n
    obtain ⟨E,_,p,hp,hc,e,rfl⟩ := pointed_cover hd x (hA x 0)
    have ha := lifted_subcomplex hp hd S (fun Y [TopologicalSpace Y] => Aspherical Y)
      fun B hB => by
        let := B.internal
        exact high B.carrier B.dim (target_piTwo pn (sim B hB))
    let a : p ⁻¹' (S : Set A.carrier) := ⟨e,hx⟩
    let := ha a n
    exact (coveringEquiv (hp.restrictPreimage (S : Set A.carrier)) n a).surjective.subsingleton
  let k : (E : Set A.ambient) ≃ₜ (S : Set A.carrier) :=
    { toFun := fun y => ⟨⟨y.1,E.subset_complex y.2⟩,y.2⟩
      invFun := fun z => ⟨z.1.1,z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact fun x n => homeo_group k (fun z => hS z n) x
theorem dim_of_skeleton {X : Type} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
    (h : (skeleton C 2 : Set X) = C) : DimLETwo C := by
  intro n hn
  refine ⟨fun j => ?_⟩
  obtain ⟨x,hx⟩ := openCell_nonempty (C := C) n j
  have hd := disjoint_skeleton_openCell (C := C) (n := 2) (j := j) (by exact_mod_cast hn)
  exact Set.disjoint_left.mp hd (h.symm ▸ openCell_subset_complex n j hx) hx
theorem bridge_H4 : OMA.R_wp_whitehead_conjecture_R2.H4 := by
  intro pn X _ _ C _ hC hp E _ n hn x
  let A : Stage.{0} := { ambient := X, carrier := C, dim := dim_of_skeleton C hC }
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact step simplicialTargetOfSubcomplexOfContractible
    (fun Y _ _ _ => twoDimensionalWhitehead Y) pn A
    (fun x n => hp (n+2) (Nat.le_add_left 2 n) x) E x m
end WhiteheadDirect.Last
theorem OMA.solution : OMA.R_wp_whitehead_conjecture_R2.H4 := WhiteheadDirect.Last.bridge_H4
