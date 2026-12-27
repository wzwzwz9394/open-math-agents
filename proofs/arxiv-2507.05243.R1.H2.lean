import OMAReductions.R_arxiv_2507_05243_R1
-- Credit: @nobody519

open OMA.S_arxiv_2507_05243
open Filter Topology Set
open scoped ENNReal Classical BigOperators RealInnerProductSpace Pointwise
noncomputable section
namespace HTwo

/-
First prove that the FC subgroup has finite index by two weak limits
along an ultrafilter avoiding cosets of infinite-index subgroups.
Then, unless there is an abelian subgroup of finite index, construct
an infinite triangular commuting pattern. The two orders of weak
limits of the corresponding coefficients give different answers.
-/

-- Real Hilbert space construction shared with the proof of H3.
section gram
open UniformSpace
open scoped RealInnerProductSpace

variable {Y : Type} [Group Y] {K : (Y × Bool) → (Y × Bool) → ℂ}

abbrev Formal (Y : Type) := (Y × Bool) →₀ ℝ

def gram (K : (Y × Bool) → (Y × Bool) → ℂ) :
    Formal Y →ₗ[ℝ] Formal Y →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x =>
    Finsupp.linearCombination ℝ fun y => (K x y).re

omit [Group Y] in
lemma gram_eq (v w : Formal Y) : gram K v w =
    ∑ x ∈ v.support, ∑ y ∈ w.support, v x * w y * (K x y).re := by
  simp only [gram,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma gram_pos (hk : PositiveInvariantKernel K) (v : Formal Y) : 0 ≤ gram K v v := by
  let e := (Fintype.equivFin v.support).symm
  have he (f : Y × Bool → ℝ) :
      ∑ i, f (e i) = ∑ i ∈ v.support, f i :=
    (e.sum_comp (fun i => f i)).trans (Finset.sum_attach _ f)
  have h := hk.2.2 _ (fun i => e i) (fun i => v (e i))
  simp only [Complex.re_sum,Complex.star_def,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,mul_zero,zero_mul,add_zero,sub_zero] at h
  rw [gram_eq,← he]
  simp_rw [← he]
  exact h

def shift (a : Y) : Formal Y →ₗ[ℝ] Formal Y :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single (a*p.1,p.2) 1

lemma gram_shift (hk : PositiveInvariantKernel K) (a : Y) (x y : Formal Y) :
    gram K (shift a x) (shift a y) = gram K x y := by
  have he : (LinearMap.llcomp ℝ (Formal Y) (Formal Y) ℝ).flip (shift a) ∘ₗ
      ((gram K).comp (shift a)) = gram K := by
    ext i j
    change gram K (shift a (Finsupp.single i 1)) (shift a (Finsupp.single j 1)) =
      gram K (Finsupp.single i 1) (Finsupp.single j 1)
    simp only [shift,gram,Finsupp.linearCombination_single,one_smul,hk.2.1]
  exact DFunLike.congr_fun (DFunLike.congr_fun he x) y

lemma realize (hk : PositiveInvariantKernel K) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (v : Y × Bool → E) (U : Y → E →L[ℝ] E),
      (∀ x y, ⟪v x,v y⟫ = (K x y).re) ∧
      (∀ a x, U a (v x) = v (a*x.1,x.2)) ∧
      (∀ a x, ‖U a x‖ = ‖x‖) ∧ (∀ a x y, ⟪U a x,y⟫ = ⟪x,U a⁻¹ y⟫) := by
  let c : PreInnerProductSpace.Core ℝ (Formal Y) := {
    inner x y := gram K x y
    conj_inner_symm x y := by
      change gram K y x = gram K x y
      rw [gram_eq,gram_eq,Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hk.1 j i,Complex.star_def,Complex.conj_re,mul_comm (y j)]
    re_inner_nonneg x := gram_pos hk x
    add_left x y z := by rw [map_add]; rfl
    smul_left x y r := by rw [map_smul]; rfl
  }
  let : SeminormedAddCommGroup (Formal Y) :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (Formal Y) _ _ _ c
  let : InnerProductSpace ℝ (Formal Y) := InnerProductSpace.ofCore c
  let E := Completion (Formal Y)
  let J : Formal Y →L[ℝ] E := Completion.toComplL
  have he (x y : Formal Y) : ⟪J x,J y⟫ = gram K x y := Completion.inner_coe x y
  have hn (x : Formal Y) : ‖J x‖ = ‖x‖ := Completion.norm_coe x
  have hshift (a : Y) (x : Formal Y) : ‖J (shift a x)‖ = ‖x‖ := by
    rw [← hn x,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,he,he,gram_shift hk]
  let u (a : Y) : Formal Y →L[ℝ] E := (J.toLinearMap.comp (shift a)).mkContinuous 1
    (fun x => by rw [one_mul]; exact (hshift a x).le)
  let U (a : Y) := (u a).extend J
  have hu (a : Y) (x : Formal Y) : U a (J x) = J (shift a x) :=
    (u a).extend_eq (e := J) Completion.denseRange_coe (Completion.isUniformInducing_coe _) x
  let v (p : Y × Bool) := J (Finsupp.single p 1)
  refine ⟨E,inferInstance,inferInstance,inferInstance,v,U,?_,?_,?_,?_⟩
  · intro x y
    simp only [v,he,gram,Finsupp.linearCombination_single,one_smul]
  · intro a x
    simp only [v,hu,shift,Finsupp.linearCombination_single,one_smul]
  · intro a x
    refine Completion.induction_on x (isClosed_eq (U a).continuous.norm continuous_norm)
      (fun z => ?_)
    change ‖U a (J z)‖ = ‖J z‖
    rw [hu,hshift,hn]
  · intro a x y
    refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop))
      (fun z w => ?_)
    change ⟪U a (J z),J w⟫ = ⟪J z,U a⁻¹ (J w)⟫
    have hi : shift a ∘ₗ shift a⁻¹ = LinearMap.id := by
      ext p
      simp [shift]
    rw [hu,hu,he,he,← gram_shift hk a z (shift a⁻¹ w)]
    rw [show shift a (shift a⁻¹ w) = w from DFunLike.congr_fun hi w]

end gram

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Scalar ultralimits on a bounded family give a bounded linear functional.
lemma weak_limit {I : Type} (F : Ultrafilter I) (u : I → E) (C : ℝ)
    (hu : ∀ i, ‖u i‖ ≤ C) :
    ∃ w : E, ∀ y, Tendsto (fun i => ⟪u i,y⟫) F (𝓝 ⟪w,y⟫) := by
  have aux (y : E) : ∃ z : ℝ, ‖z‖ ≤ C * ‖y‖ ∧
      Tendsto (fun i => ⟪u i,y⟫) F (𝓝 z) := by
    have h : Metric.closedBall (0 : ℝ) (C * ‖y‖) ∈
        Ultrafilter.map (fun i => ⟪u i,y⟫) F := by
      apply Ultrafilter.mem_map.mpr
      refine mem_of_superset univ_mem fun i _ => Metric.mem_closedBall.mpr ?_
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _))
    obtain ⟨z,hz,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ h
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    rw [Ultrafilter.coe_map] at ht
    exact ⟨z,hz,ht⟩
  choose b hb ht using aux
  let f : E →ₗ[ℝ] ℝ :=
    { toFun := b
      map_add' := fun y z => tendsto_nhds_unique_of_eventuallyEq (ht (y+z))
        ((ht y).add (ht z)) (Eventually.of_forall fun _ => inner_add_right _ _ _)
      map_smul' := fun c y => tendsto_nhds_unique_of_eventuallyEq (ht (c • y))
        ((ht y).const_mul c) (Eventually.of_forall fun _ => real_inner_smul_right _ _ _) }
  let L := f.mkContinuous C hb
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L,fun y => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact ht y

lemma no_triangle (u v : ℕ → E) (C D : ℝ)
    (hu : ∀ i, ‖u i‖ ≤ C) (hv : ∀ j, ‖v j‖ ≤ D)
    (h : ∀ i j, ⟪u i,v j⟫ = if i < j then 1 else 0) : False := by
  let F := Ultrafilter.of (atTop : Filter ℕ)
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨x,hx⟩ := weak_limit F u C hu
  obtain ⟨y,hy⟩ := weak_limit F v D hv
  have hz (j) : ⟪x,v j⟫ = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hx _) tendsto_const_nhds ?_
    filter_upwards [(eventually_ge_atTop j).filter_mono hF] with i hi
    exact (h i j).trans (if_neg (not_lt.mpr hi))
  have ho (i) : ⟪y,u i⟫ = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hy _) tendsto_const_nhds ?_
    filter_upwards [(eventually_gt_atTop i).filter_mono hF] with j hj
    rw [real_inner_comm,h,if_pos hj]
  have a : ⟪x,y⟫ = 1 := tendsto_nhds_unique_of_eventuallyEq (hx y)
    tendsto_const_nhds (Eventually.of_forall fun i => (real_inner_comm _ _).trans (ho i))
  have b : ⟪y,x⟫ = 0 := tendsto_nhds_unique_of_eventuallyEq (hy x)
    tendsto_const_nhds (Eventually.of_forall fun j => (real_inner_comm _ _).trans (hz j))
  exact one_ne_zero (a.symm.trans ((real_inner_comm _ _).trans b))

variable {G : Type} [Group G]

-- The subgroup of elements with finite conjugacy class.
def fc (G : Type) [Group G] : Subgroup G where
  carrier := {x | (Subgroup.centralizer {x}).FiniteIndex}
  one_mem' := by
    change (Subgroup.centralizer {(1 : G)}).FiniteIndex
    apply Subgroup.finiteIndex_of_le (H := ⊤)
    intro x _
    simp [Subgroup.mem_centralizer_singleton_iff]
  mul_mem' := by
    intro x y hx hy
    change (Subgroup.centralizer {x}).FiniteIndex at hx
    change (Subgroup.centralizer {y}).FiniteIndex at hy
    apply Subgroup.finiteIndex_of_le (H := Subgroup.centralizer {x} ⊓ Subgroup.centralizer {y})
    intro a ha
    have h1 : Commute a x := Subgroup.mem_centralizer_singleton_iff.mp ha.1
    have h2 : Commute a y := Subgroup.mem_centralizer_singleton_iff.mp ha.2
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h1.mul_right h2)
  inv_mem' := by
    intro x hx
    change (Subgroup.centralizer {x}).FiniteIndex at hx
    apply Subgroup.finiteIndex_of_le (H := Subgroup.centralizer {x})
    intro a ha
    have h1 : Commute a x := Subgroup.mem_centralizer_singleton_iff.mp ha
    exact Subgroup.mem_centralizer_singleton_iff.mpr h1.inv_right

-- Neumann's coset covering lemma supplies an ultrafilter avoiding
-- every left coset of every subgroup of infinite index.
lemma avoiding (G : Type) [Group G] :
    ∃ F : Ultrafilter G, ∀ (H : Subgroup G), ¬H.FiniteIndex →
      ∀ a : G, ∀ᶠ x in (F : Filter G), a⁻¹ * x ∉ H := by
  let I := {H : Subgroup G // ¬H.FiniteIndex} × G
  let H : I → Subgroup G := fun i => i.1.val
  let a : I → G := fun i => i.2
  have aux (s : Finset I) : ∃ x : G, ∀ i ∈ s, (a i)⁻¹ * x ∉ H i := by
    by_contra! hn
    have cover : ⋃ i ∈ s, a i • (H i : Set G) = univ := by
      refine eq_univ_iff_forall.mpr fun x => ?_
      obtain ⟨i,hi,hx⟩ := hn x
      exact mem_iUnion₂.mpr ⟨i,hi,(mem_leftCoset_iff _).mpr hx⟩
    obtain ⟨i,_,hi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover cover
    exact i.1.property hi
  choose u hu using aux
  let L := Ultrafilter.of (atTop : Filter (Finset I))
  refine ⟨Ultrafilter.map u L,fun K hK b => ?_⟩
  rw [Ultrafilter.coe_map, eventually_map]
  let i : I := (⟨K,hK⟩,b)
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  exact eventually_atTop.mpr ⟨{i},fun s hs => hu s i (hs (Finset.mem_singleton_self _))⟩

lemma avoid_conjugacy (F : Ultrafilter G)
    (hF : ∀ (H : Subgroup G), ¬H.FiniteIndex →
      ∀ a : G, ∀ᶠ x in (F : Filter G), a⁻¹ * x ∉ H)
    (b c : G) (hb : b ∉ fc G) :
    ∀ᶠ x in (F : Filter G), x * b ≠ c * x := by
  by_cases h : ∃ y, y * b = c * y
  · obtain ⟨y,hy⟩ := h
    filter_upwards [hF (Subgroup.centralizer {b}) hb y] with x hx
    intro he
    apply hx
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc
      y⁻¹ * x * b = y⁻¹ * (c * x) := by rw [mul_assoc,he]
      _ = y⁻¹ * (c * y) * y⁻¹ * x := by group
      _ = b * (y⁻¹ * x) := by rw [← hy]; group
  · exact Eventually.of_forall fun x hx => h ⟨x,hx⟩

-- Remove the component orthogonal to the second orbit. This preserves
-- all the coefficients and makes orthogonality to the orbit decisive.
lemma reduce_vector {I : Type} (v : I → E) (u : E) :
    ∃ p : E, (∀ i, ⟪p,v i⟫ = ⟪u,v i⟫) ∧
      ∀ z : E, (∀ i, ⟪z,v i⟫ = 0) → ⟪z,p⟫ = 0 := by
  let K := Submodule.span ℝ (range v)
  let : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  obtain ⟨q,hq,hp⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := Kᗮ) u
  refine ⟨u-q,fun i => ?_,fun z hz => ?_⟩
  · rw [inner_sub_left, (K.mem_orthogonal' q).mp hq (v i)
      (Submodule.subset_span (mem_range_self i)), sub_zero]
  · apply (Kᗮ.mem_orthogonal _).mp hp z
    apply (K.mem_orthogonal' _).mpr
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact hz i
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
    | smul a x _ hx => rw [real_inner_smul_right,hx,mul_zero]

def d (x : G) : G × G := (x,x⁻¹)

-- A weak limit w of the anti-diagonal translates of p pairs to one
-- with v 1. If the FC subgroup had infinite index, a second weak
-- limit, of the inverse translates of w, would annihilate the whole
-- second orbit, yet pair with p to give the squared norm of w.
lemma fc_index (u : E) (v : G × G → E) (U : G × G → E →L[ℝ] E)
    (hu : ∀ a b, U a (v b) = v (a*b))
    (hn : ∀ a x, ‖U a x‖ = ‖x‖)
    (ha : ∀ a x y, ⟪U a x,y⟫ = ⟪x,U a⁻¹ y⟫)
    (hc : ∀ (x : G) (a : G × G), ⟪U (d x) u,v a⟫ =
      if x * a.2 = a.1⁻¹ * x then 1 else 0) :
    (fc G).FiniteIndex := by
  by_contra hi
  obtain ⟨F,hF⟩ := avoiding G
  obtain ⟨p,hp,hpo⟩ := reduce_vector v u
  have hp' (x : G) (a : G × G) : ⟪U (d x) p,v a⟫ =
      if x * a.2 = a.1⁻¹ * x then 1 else 0 := by
    rw [← hc,ha,ha (d x) u,hu,hp]
  obtain ⟨w,hw⟩ := weak_limit F (fun x => U (d x) p) ‖p‖ (fun x => (hn _ _).le)
  have hw1 : ⟪w,v 1⟫ = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hw _) tendsto_const_nhds ?_
    exact Eventually.of_forall fun x => by simp [hp']
  have hw0 (a : G × G) (h : a.2 ∉ fc G) : ⟪w,v a⟫ = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hw _) tendsto_const_nhds ?_
    filter_upwards [avoid_conjugacy F hF a.2 a.1⁻¹ h] with x hx
    exact (hp' x a).trans (if_neg hx)
  obtain ⟨z,hz⟩ := weak_limit F (fun x => U (d x)⁻¹ w) ‖w‖ (fun x => (hn _ _).le)
  have hz0 (a : G × G) : ⟪z,v a⟫ = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hz _) tendsto_const_nhds ?_
    filter_upwards [hF (fc G) hi a.2] with x hx
    rw [ha,inv_inv,hu]
    apply hw0
    change x⁻¹ * a.2 ∉ fc G
    intro hm
    exact hx (by simpa using (fc G).inv_mem hm)
  have he : ⟪w,w⟫ = ⟪z,p⟫ := by
    refine tendsto_nhds_unique_of_eventuallyEq (hw w) (hz p) ?_
    exact Eventually.of_forall fun x => (ha (d x) p w).trans (real_inner_comm _ _)
  have hzero : w = 0 := inner_self_eq_zero.mp (he.trans (hpo z hz0))
  rw [hzero,inner_zero_left] at hw1
  exact zero_ne_one hw1

-- At each step shrink the finite-index subgroup by the two new
-- centralizers. Elements chosen at different steps then commute.
lemma pairs (hfc : (fc G).FiniteIndex)
    (bad : ∀ A : Subgroup G, A.FiniteIndex → ∃ a ∈ A, ∃ b ∈ A, ¬Commute a b) :
    ∃ e f : ℕ → G, ∀ i j, Commute (e i) (f j) ↔ i ≠ j := by
  let I := {A : Subgroup G // A.FiniteIndex}
  have aux (A : I) : ∃ a ∈ A.val ⊓ fc G, ∃ b ∈ A.val ⊓ fc G, ¬Commute a b := by
    have hA := A.property
    exact bad _ (by infer_instance)
  choose e he f hf hn using aux
  let step : I → I := fun A =>
    ⟨A.val ⊓ (Subgroup.centralizer {e A} ⊓ Subgroup.centralizer {f A}), by
      have hA := A.property
      have h1 : (Subgroup.centralizer {e A}).FiniteIndex := (he A).2
      have h2 : (Subgroup.centralizer {f A}).FiniteIndex := (hf A).2
      infer_instance⟩
  let S : ℕ → I := Nat.rec ⟨fc G,hfc⟩ (fun _ A => step A)
  have hs : Antitone (fun n => (S n).val) :=
    antitone_nat_of_succ_le fun _ => inf_le_left
  have cross (i j : ℕ) (h : i < j) :
      Commute (e (S j)) (f (S i)) ∧ Commute (f (S j)) (e (S i)) := by
    have a : e (S j) ∈ (step (S i)).val := hs (Nat.succ_le_of_lt h) (he (S j)).1
    have b : f (S j) ∈ (step (S i)).val := hs (Nat.succ_le_of_lt h) (hf (S j)).1
    exact ⟨Subgroup.mem_centralizer_singleton_iff.mp a.2.2,
      Subgroup.mem_centralizer_singleton_iff.mp b.2.1⟩
  refine ⟨fun i => e (S i),fun j => f (S j),fun i j => ⟨?_,?_⟩⟩
  · rintro hc rfl
    exact hn _ hc
  · intro hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (cross _ _ h).2.symm
    · exact (cross _ _ h).1

-- Prefix products turn the missing diagonal into a strict triangle.
lemma triangle (e f : ℕ → G) (h : ∀ i j, Commute (e i) (f j) ↔ i ≠ j) :
    ∃ a : ℕ → G, ∀ i j, Commute (a i) (f j) ↔ i < j := by
  let p : ℕ → G := Nat.rec 1 (fun n x => x * e n)
  have hp (i j : ℕ) : Commute (p i) (f j) ↔ i ≤ j := by
    induction i with
    | zero => simp [p]
    | succ i ih =>
      change Commute (p i * e i) (f j) ↔ i + 1 ≤ j
      by_cases hij : i = j
      · subst j
        have he := ih.mpr le_rfl
        constructor
        · intro hc
          have hc' : Commute (e i) (f i) := by
            simpa using he.inv_left.mul_left hc
          exact ((h i i).mp hc' rfl).elim
        · omega
      · have he := (h i j).mpr hij
        constructor
        · intro hc
          have hc' : Commute (p i) (f j) := by simpa using hc.mul_left he.inv_left
          have := ih.mp hc'
          omega
        · intro hl
          exact (ih.mpr (by omega)).mul_left he
  exact ⟨fun i => p (i+1),fun i j => hp (i+1) j⟩

lemma representatives (A : Subgroup G) (hi : A.FiniteIndex)
    (hc : ∀ a ∈ A, ∀ b ∈ A, Commute a b) :
    ∃ (N : ℕ) (H : Subgroup G) (r : Fin N → G),
      0 < N ∧ H.Normal ∧ (∀ x y : H, x * y = y * x) ∧
      ∀ x : G, ∃! i, (r i)⁻¹ * x ∈ H := by
  let H := A.normalCore
  let : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let e := Fintype.equivFin (G ⧸ H)
  let r : Fin (Fintype.card (G ⧸ H)) → G := fun i => (e.symm i).out
  have hr (i) : (QuotientGroup.mk (r i) : G ⧸ H) = e.symm i := Quotient.out_eq _
  refine ⟨_,H,r,Fintype.card_pos,inferInstance,fun x y => ?_,fun x => ?_⟩
  · exact Subtype.ext (hc x.val (A.normalCore_le x.property) y.val (A.normalCore_le y.property))
  · refine ⟨e (QuotientGroup.mk x),QuotientGroup.eq.mp ?_,fun j hj => ?_⟩
    · rw [hr, e.symm_apply_apply]
    · apply e.symm.injective
      rw [e.symm_apply_apply, ← hr]
      exact QuotientGroup.eq.mpr hj

end HTwo

open HTwo

theorem OMA.solution : OMA.R_arxiv_2507_05243_R1.H2 := by
  intro G _ h
  obtain ⟨_,⟨_,K,hK,hk,_⟩,_⟩ := sInf_lt_iff.mp h
  obtain ⟨E,inst1,inst2,inst3,V,U,he,hu,hn,ha⟩ := realize hK
  let u := V (1,false)
  let v : G × G → E := fun a => V (a,true)
  have hv (a b : G × G) : U a (v b) = v (a*b) := hu a (b,true)
  have hc (x : G) (a : G × G) : ⟪U (d x) u,v a⟫ =
      if x * a.2 = a.1⁻¹ * x then 1 else 0 := by
    rw [ha,hv]
    change ⟪V (1,false),V ((d x)⁻¹ * a,true)⟫ = _
    rw [he,hk]
    simp [antiDiagonalIndicator,d,apply_ite Complex.re]
  have hi := fc_index u v U hv hn ha hc
  by_cases good : ∃ A : Subgroup G, A.FiniteIndex ∧ ∀ a ∈ A, ∀ b ∈ A, Commute a b
  · obtain ⟨A,hA,hcA⟩ := good
    exact representatives A hA hcA
  push Not at good
  obtain ⟨e,f,hef⟩ := pairs hi good
  obtain ⟨a,hat⟩ := triangle e f hef
  exfalso
  refine no_triangle (fun i => U (d (a i)) u) (fun j => v (d (f j)))
    ‖u‖ ‖v 1‖ (fun i => (hn _ _).le) (fun j => ?_) (fun i j => ?_)
  · simpa only [hv,mul_one] using (hn (d (f j)) (v 1)).le
  · rw [hc]
    have hiff : a i * (f j)⁻¹ = (f j)⁻¹ * a i ↔ i < j :=
      Commute.inv_right_iff.trans (hat i j)
    simp only [d,hiff]
