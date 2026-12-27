import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R2
import Mathlib

/-!
# A local cardinal obstruction for sequences in homogeneous compacta

The cluster set of an injective sequence in a compact Hausdorff space
either gives an injective subsequence converging to a specified relative
Gδ point or, in the absence of convergent injective sequences, has at
least 2^ℵ₁ points in every nonempty Gδ slice. The binary splitting in
the second step is the Čech-Pospíšil argument. We then distinguish the
possibility of separating all complementary parts of a countable set
by disjoint closures. Homogeneity makes this property local.

Original question: W. Rudin (1956), as quoted in Arhangel'skii,
Selected Old Open Problems in General Topology, 2013, Problem 13.
-/

-- Credit: @Antimony67
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec3e5db988bf7e065afd4a62b0fa0fe9d64f6513/reductions/Homogeneous.homogeneousSpace_exists_inj_tendsto.R2.lean (via LTS Wiki)

namespace OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R2_H2_R1

open Set Filter Topology TopologicalSpace
open scoped Cardinal

section Cluster
variable {X : Type} [TopologicalSpace X]

lemma cluster_closed (s : ℕ → X) : IsClosed {x | MapClusterPt x atTop s} :=
  isClosed_setOfPred_clusterPt

lemma cluster_nonempty [CompactSpace X] (s : ℕ → X) :
    {x | MapClusterPt x atTop s}.Nonempty := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_mapClusterPt (u := s) (f := atTop)
    (le_principal_iff.mpr univ_mem)
  exact ⟨x,hx⟩

lemma diagonal_hits (s : ℕ → X) (x : X) (hx : MapClusterPt x atTop s)
    (C : ℕ → Set X) (hC : ∀ i, C i ∈ 𝓝 x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ᶠ n in atTop, s (φ n) ∈ C i := by
  have hit (n N : ℕ) : ∃ m > N, ∀ i ≤ n, s m ∈ C i := by
    have h : (⋂ i ∈ Finset.range (n+1), C i) ∈ 𝓝 x :=
      (biInter_finset_mem _).mpr fun i _ => hC i
    obtain ⟨m,hm,hm'⟩ := frequently_atTop'.mp (mapClusterPt_iff_frequently.mp hx _ h) N
    exact ⟨m,hm,fun i hi => mem_iInter₂.mp hm' i (Finset.mem_range.mpr (by omega))⟩
  choose f hf hh using hit
  let φ : ℕ → ℕ := Nat.rec (f 0 0) (fun n a => f (n+1) a)
  have hall (n : ℕ) : ∀ i ≤ n, s (φ n) ∈ C i := by
    cases n with
    | zero => exact hh 0 0
    | succ n => exact hh (n+1) (φ n)
  exact ⟨φ, strictMono_nat_of_lt_succ (fun n => hf (n+1) (φ n)), fun i =>
    eventually_atTop.mpr ⟨i,fun n hn => hall n i hn⟩⟩

/-- A point need only be Gδ among the cluster points, with no
countability assumption on the space or even on its local filter. -/
theorem relative_limit [T2Space X] [CompactSpace X]
    (s : ℕ → X) (x : X) (hx : MapClusterPt x atTop s)
    (U : Set X) (hg : IsGδ U) (hxu : x ∈ U)
    (hone : ∀ y ∈ U, MapClusterPt y atTop s → y = x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (s ∘ φ) atTop (𝓝 x) := by
  obtain ⟨V,hV,rfl⟩ := hg.eq_iInter_nat
  have step (n : ℕ) := exists_mem_nhds_isClosed_subset
    ((hV n).mem_nhds (mem_iInter.mp hxu n))
  choose C hc hclosed hsub using step
  obtain ⟨φ,hφ,hc'⟩ := diagonal_hits s x hx C hc
  refine ⟨φ,hφ,tendsto_nhds_of_unique_mapClusterPt ?_⟩
  intro y hy
  exact hone y (mem_iInter.mpr (fun i => hsub i ((hclosed i).mem_of_mapClusterPt hy (hc' i))))
    (hy.of_comp hφ.tendsto_atTop)

end Cluster

section Splitting
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- Disjoint closed Gδ sets can separate two points of the chosen set. -/
lemma choose_halves (K : Set X)
    (hsplit : ∀ U : Set X, IsClosed U → IsGδ U → (K ∩ U).Nonempty → (K ∩ U).Nontrivial) :
    ∃ cut : Set X → Bool → Set X, ∀ U : Set X,
      IsClosed U → IsGδ U → (K ∩ U).Nonempty →
      Disjoint (cut U false) (cut U true) ∧
        ∀ b, cut U b ⊆ U ∧ IsClosed (cut U b) ∧ IsGδ (cut U b) ∧ (K ∩ cut U b).Nonempty := by
  classical
  have h (U : Set X) : ∃ d : Bool → Set X,
      IsClosed U → IsGδ U → (K ∩ U).Nonempty →
      Disjoint (d false) (d true) ∧
        ∀ b, d b ⊆ U ∧ IsClosed (d b) ∧ IsGδ (d b) ∧ (K ∩ d b).Nonempty := by
    by_cases good : IsClosed U ∧ IsGδ U ∧ (K ∩ U).Nonempty
    · obtain ⟨x,hx,y,hy,hne⟩ := hsplit U good.1 good.2.1 good.2.2
      have hdis : Disjoint ({x} : Set X) {y} := by
        refine Set.disjoint_left.mpr (fun w hw hw' => hne ?_)
        exact (mem_singleton_iff.mp hw).symm.trans (mem_singleton_iff.mp hw')
      obtain ⟨f,h0,h1,_⟩ :=
        exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton hdis
      let d := fun b : Bool => U ∩ f ⁻¹' {if b then (1:ℝ) else 0}
      refine ⟨d,fun hu hg _ => ⟨?_,?_⟩⟩
      · apply Set.disjoint_left.mpr
        intro z hz hz'
        have hz0 : f z = 0 := hz.2
        have hz1 : f z = 1 := hz'.2
        exact zero_ne_one (hz0.symm.trans hz1)
      intro b
      refine ⟨Set.inter_subset_left, hu.inter (isClosed_singleton.preimage f.continuous),
        hg.inter (IsGδ.preimage f.continuous (IsGδ.singleton _)), ?_⟩
      cases b with
      | false => exact ⟨x,hx.1,hx.2,h0 (Set.mem_singleton x)⟩
      | true => exact ⟨y,hy.1,hy.2,h1 (Set.mem_singleton y)⟩
    · exact ⟨fun _ => ∅,fun hu hg hn => (good ⟨hu,hg,hn⟩).elim⟩
  choose cut hc using h
  exact ⟨cut,hc⟩

lemma branch_intersection {I : Type} [LinearOrder I] (K B : Set X)
    (hK : IsClosed K) (hB : IsClosed B) (hne : (K ∩ B).Nonempty)
    (T : I → Set X) (hc : ∀ i, IsClosed (T i))
    (hm : ∀ i j, i < j → T j ⊆ T i)
    (ht : ∀ i, T i ⊆ B ∧ (K ∩ T i).Nonempty) :
    (K ∩ (B ∩ ⋂ i, T i)).Nonempty := by
  rw [← inter_assoc]
  refine (hK.inter hB).isCompact.inter_iInter_nonempty T hc ?_
  intro s
  rcases s.eq_empty_or_nonempty with h | h
  · simpa [h] using hne
  obtain ⟨x,hx,hx'⟩ := (ht (s.max' h)).2
  refine ⟨x,⟨hx,(ht _).1 hx'⟩,mem_iInter₂.mpr ?_⟩
  intro i hi
  rcases (s.le_max' i hi).eq_or_lt with he | hl
  · rw [he]; exact hx'
  exact hm _ _ hl hx'

set_option maxHeartbeats 1800000 in
/-- Binary splitting with arbitrary well-ordered, countable initial
segments. The argument only claims an injection, not a homeomorphism. -/
theorem split_tree (K B : Set X) (hK : IsClosed K) (hB : IsClosed B)
    (hgB : IsGδ B) (hne : (K ∩ B).Nonempty)
    (hsplit : ∀ U : Set X, IsClosed U → IsGδ U → (K ∩ U).Nonempty → (K ∩ U).Nontrivial)
    (I : Type) [LinearOrder I] [WellFoundedLT I]
    (hcount : ∀ i : I, (Iio i).Countable) :
    ∃ f : (I → Bool) → ↥(K ∩ B), Function.Injective f := by
  classical
  obtain ⟨cut,hcut⟩ := choose_halves K hsplit
  let build := fun (b : I → Bool) (i : I) (past : ∀ j : I, j < i → Set X) =>
    cut (B ∩ ⋂ j : Iio i, past j.val j.property) (b i)
  let T := fun b : I → Bool => WellFoundedLT.fix (motive := fun _ : I => Set X) (build b)
  let U := fun (b : I → Bool) (i : I) => B ∩ ⋂ j : Iio i, T b j.val
  have step (b : I → Bool) (i : I) : T b i = cut (U b i) (b i) :=
    WellFoundedLT.fix_eq (motive := fun _ : I => Set X) (build b) i
  have valid (b : I → Bool) (i : I) :
      IsClosed (U b i) ∧ IsGδ (U b i) ∧ (K ∩ U b i).Nonempty ∧
      IsClosed (T b i) ∧ IsGδ (T b i) ∧ (K ∩ T b i).Nonempty ∧ T b i ⊆ U b i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      letI : Countable (Iio i) := (hcount i).to_subtype
      have prev (j : Iio i) := (ih _ j.property).2.2.2
      have cl : IsClosed (U b i) := hB.inter (isClosed_iInter fun j : Iio i => (prev j).1)
      have gd : IsGδ (U b i) := hgB.inter (IsGδ.iInter fun j : Iio i => (prev j).2.1)
      have ne : (K ∩ U b i).Nonempty := by
        refine branch_intersection K B hK hB hne (fun j : Iio i => T b j.val)
          (fun j => (prev j).1) ?_ ?_
        · intro j k hjk x hx
          exact mem_iInter.mp ((prev k).2.2.2 hx).2 (⟨j.val,hjk⟩ : Iio k.val)
        · intro j
          exact ⟨fun _ hx => ((prev j).2.2.2 hx).1,(prev j).2.2.1⟩
      obtain ⟨hs,hc,hg,hn⟩ := (hcut (U b i) cl gd ne).2 (b i)
      rw [step b i]
      exact ⟨cl,gd,ne,hc,hg,hn,hs⟩
  have allb (b : I → Bool) : (K ∩ (B ∩ ⋂ i, T b i)).Nonempty := by
    have allT (i : I) := (valid b i).2.2.2
    refine branch_intersection K B hK hB hne (T b) (fun i => (allT i).1) ?_ ?_
    · intro i j hij x hx
      exact mem_iInter.mp ((allT j).2.2.2 hx).2 (⟨i,hij⟩ : Iio j)
    · intro i
      exact ⟨fun _ hx => ((allT i).2.2.2 hx).1,(allT i).2.2.1⟩
  choose p hp using allb
  let f := fun b => (⟨p b,(hp b).1,(hp b).2.1⟩ : ↥(K ∩ B))
  refine ⟨f,?_⟩
  intro b c hbc
  have heq : p b = p c := congrArg Subtype.val hbc
  have same (i : I) : T b i = T c i ∧ b i = c i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hu : U b i = U c i := by
        dsimp only [U]
        have h : (fun j : Iio i => T b j.val) = (fun j : Iio i => T c j.val) :=
          funext fun j => (ih _ j.property).1
        rw [h]
      have hb : p b ∈ T b i := mem_iInter.mp (hp b).2.2 i
      have hc : p c ∈ T c i := mem_iInter.mp (hp c).2.2 i
      rw [step b i,hu,heq] at hb
      rw [step c i] at hc
      have hd := Set.disjoint_left.mp
        (hcut (U c i) (valid c i).1 (valid c i).2.1 (valid c i).2.2.1).1
      have hi : b i = c i := by
        cases h1 : b i <;> cases h2 : c i <;> rw [h1] at hb <;> rw [h2] at hc
        · exact (hd hb hc).elim
        · exact (hd hc hb).elim
      exact ⟨by rw [step b i,step c i,hu,hi],hi⟩
  exact funext (fun i => (same i).2)

end Splitting

section Size
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

lemma shrink_gdelta (U : Set X) (hg : IsGδ U) {x : X} (hx : x ∈ U) :
    ∃ B : Set X, x ∈ B ∧ B ⊆ U ∧ IsClosed B ∧ IsGδ B := by
  obtain ⟨V,hv,rfl⟩ := hg.eq_iInter_nat
  have step (i : ℕ) : ∃ F : Set X, x ∈ F ∧ F ⊆ V i ∧ IsClosed F ∧ IsGδ F := by
    have hd : Disjoint ({x}:Set X) (V i)ᶜ := by
      apply Set.disjoint_left.mpr
      intro y hy hy'
      rw [mem_singleton_iff] at hy
      exact hy' (hy.symm ▸ mem_iInter.mp hx i)
    obtain ⟨f,h0,h1,_⟩ :=
      exists_continuous_zero_one_of_isClosed isClosed_singleton (hv i).isClosed_compl hd
    refine ⟨f ⁻¹' {0},h0 (Set.mem_singleton x),?_,isClosed_singleton.preimage f.continuous,
      IsGδ.preimage f.continuous (IsGδ.singleton _)⟩
    intro y hy
    by_contra h
    have hy0 : f y = 0 := hy
    have hy1 : f y = 1 := h1 h
    exact zero_ne_one (hy0.symm.trans hy1)
  choose F hf hs hc hg' using step
  exact ⟨⋂ i, F i,mem_iInter.mpr hf,iInter_mono hs,isClosed_iInter hc,IsGδ.iInter hg'⟩

/-- Čech-Pospíšil splitting on an arbitrary nonempty Gδ slice of
a closed set. No continuum hypothesis is used. -/
theorem slice_bound (K U : Set X) (hK : IsClosed K)
    (hU : IsGδ U) (hn : (K ∩ U).Nonempty)
    (hsplit : ∀ F : Set X, IsClosed F → IsGδ F → (K ∩ F).Nonempty → (K ∩ F).Nontrivial) :
    2 ^ ℵ₁ ≤ #(K ∩ U : Set X) := by
  classical
  obtain ⟨x,hx,hxu⟩ := hn
  obtain ⟨B,hxb,hs,hc,hg⟩ := shrink_gdelta U hU hxu
  let I := (ℵ₁ : Cardinal.{0}).ord.ToType
  have hI : #I = ℵ₁ := Cardinal.mk_ord_toType _
  have hcount (i : I) : (Iio i).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
    have hi := Cardinal.mk_Iio_lt i (by simp [I])
    exact hi.trans_eq hI
  obtain ⟨f,hf⟩ := split_tree K B hK hc hg ⟨x,hx,hxb⟩ hsplit I hcount
  have hsize : #(I → Bool) = 2 ^ (ℵ₁ : Cardinal.{0}) := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_bool, hI]
  rw [← hsize]
  exact (Cardinal.mk_le_of_injective hf).trans
    (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right K hs))

/-- A small Gδ slice forces a convergent subsequence of the very
sequence under consideration, with limit in the specified slice. -/
theorem small_slice_subsequence (s : ℕ → X) (U : Set X) (hg : IsGδ U)
    (hn : ({x | MapClusterPt x atTop s} ∩ U).Nonempty)
    (hsmall : #({x | MapClusterPt x atTop s} ∩ U : Set X) < 2 ^ ℵ₁) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x ∈ U, Tendsto (s ∘ φ) atTop (𝓝 x) := by
  classical
  let K := {x | MapClusterPt x atTop s}
  obtain ⟨x,hx,hxu⟩ := hn
  obtain ⟨B,hxb,hbu,hcl,hgb⟩ := shrink_gdelta U hg hxu
  have hs : #(K ∩ B : Set X) < 2 ^ ℵ₁ :=
    lt_of_le_of_lt (Cardinal.mk_le_mk_of_subset (Set.inter_subset_inter_right K hbu)) hsmall
  by_contra bad
  apply hs.not_ge
  refine (slice_bound (K ∩ B) univ ((cluster_closed s).inter hcl)
    IsGδ.univ ⟨x,⟨hx,hxb⟩,mem_univ x⟩ ?_).trans (Cardinal.mk_le_mk_of_subset Set.inter_subset_left)
  · intro F _ hF hne
    obtain ⟨y,⟨hy,hyb⟩,hyf⟩ := hne
    apply Set.not_subsingleton_iff.mp
    intro hsub
    have lone (z) (hz : z ∈ B ∩ F) (hzc : MapClusterPt z atTop s) : z = y :=
      hsub (show z ∈ (K ∩ B) ∩ F from ⟨⟨hzc,hz.1⟩,hz.2⟩) ⟨⟨hy,hyb⟩,hyf⟩
    obtain ⟨φ,hφ,ht⟩ := relative_limit s y hy (B ∩ F) (hgb.inter hF) ⟨hyb,hyf⟩ lone
    exact bad ⟨φ,hφ,y,hbu hyb,ht⟩

theorem full_cluster (s : ℕ → X)
    (hno : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : X, Tendsto (s ∘ φ) atTop (𝓝 x))
    (U : Set X) (hg : IsGδ U) (hn : ({x | MapClusterPt x atTop s} ∩ U).Nonempty) :
    2 ^ ℵ₁ ≤ #({x | MapClusterPt x atTop s} ∩ U : Set X) := by
  by_contra! h
  obtain ⟨φ,hφ,x,_,ht⟩ := small_slice_subsequence s U hg hn h
  exact hno ⟨φ,hφ,x,ht⟩

end Size

section Products
variable {X : Type} [TopologicalSpace X] [T1Space X]

set_option maxHeartbeats 850000 in
/-- It suffices that some continuous map from an arbitrary product of
first-countable compact spaces have infinite image. To find the desired
sequence one only needs the countably many coordinates used by countably
many finite variations of a base point. -/
theorem product_image (I : Type) (Y : I → Type) [∀ i, TopologicalSpace (Y i)]
    [∀ i, CompactSpace (Y i)] [∀ i, FirstCountableTopology (Y i)]
    (f : (∀ i, Y i) → X) (hf : Continuous f) (hi : (range f).Infinite) :
    ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (𝓝 a) := by
  classical
  obtain ⟨_,y,rfl⟩ := hi.nonempty
  let A := {v : ∀ i, Y i | {i | v i ≠ y i}.Finite}
  have ha : (f '' A).Infinite := by
    intro hfin
    apply hi
    apply hfin.subset
    rintro _ ⟨v,rfl⟩
    let g := fun (s : Finset I) (i : I) => if i ∈ s then v i else y i
    have ht : Tendsto g atTop (𝓝 v) := by
      apply tendsto_pi_nhds.mpr
      intro i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_finset_mem_atTop i] with s hs
      exact (if_pos hs).symm
    apply hfin.isClosed.mem_of_tendsto ((hf.tendsto v).comp ht)
    apply Eventually.of_forall
    intro s
    refine ⟨g s,?_,rfl⟩
    refine s.finite_toSet.subset ?_
    intro i h
    by_contra hh
    exact h (if_neg hh)
  let e : ℕ ↪ (f '' A) := ha.natEmbedding _
  have picks (n : ℕ) : ∃ v ∈ A, f v = (e n).val := (e n).property
  choose u hu heu using picks
  let J := ⋃ n, {i | u n i ≠ y i}
  have hc : J.Countable := countable_iUnion fun n => (show {i | u n i ≠ y i}.Finite from hu n).countable
  letI : Countable J := hc.to_subtype
  let small := fun (n : ℕ) (i : J) => u n i.val
  obtain ⟨z,φ,hφ,ht⟩ := SeqCompactSpace.tendsto_subseq small
  let w := fun i => if h : i ∈ J then z ⟨i,h⟩ else y i
  have hconv : Tendsto (u ∘ φ) atTop (𝓝 w) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases h : i ∈ J
    · change Tendsto (fun n => u (φ n) i) atTop (𝓝 (w i))
      dsimp only [w]
      rw [dif_pos h]
      exact tendsto_pi_nhds.mp ht ⟨i,h⟩
    · change Tendsto (fun n => u (φ n) i) atTop (𝓝 (w i))
      dsimp only [w]
      rw [dif_neg h]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      exact Eq.symm (Classical.byContradiction fun hne => h (mem_iUnion.mpr ⟨φ n,hne⟩))
  refine ⟨f ∘ (u ∘ φ),?_,f w,(hf.tendsto w).comp hconv⟩
  intro i j hij
  change f (u (φ i)) = f (u (φ j)) at hij
  rw [heu,heu] at hij
  exact hφ.injective (e.injective (Subtype.ext hij))

end Products

section Homogeneous
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
variable [Homogeneous.HomogeneousSpace X]

/-- Arbitrary subsequences preserve separation of all complementary
index classes. A cluster point moved into U supplies the subsequence. -/
theorem local_separation (s : ℕ → X) (hi : s.Injective)
    (hs : ∀ A : Set ℕ, Disjoint (closure (s '' A)) (closure (s '' Aᶜ)))
    (U : Set X) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ t : ℕ → X, t.Injective ∧ range t ⊆ U ∧
      ∀ A : Set ℕ, Disjoint (closure (t '' A)) (closure (t '' Aᶜ)) := by
  obtain ⟨x,hx⟩ := cluster_nonempty s
  obtain ⟨y,hy⟩ := hne
  obtain ⟨e,he⟩ := Homogeneous.HomogeneousSpace.exists_equiv x y
  have hp : e ⁻¹' U ∈ 𝓝 x := (ho.preimage e.continuous).mem_nhds (show e x ∈ U by rwa [he])
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop
    (mapClusterPt_iff_frequently.mp hx _ hp)
  refine ⟨e ∘ s ∘ φ,e.injective.comp (hi.comp hφ.injective),range_subset_iff.mpr hf,?_⟩
  intro A
  have hsub : φ '' Aᶜ ⊆ (φ '' A)ᶜ := by
    rintro _ ⟨n,hn,rfl⟩ ⟨m,hm,h⟩
    exact hn ((hφ.injective h) ▸ hm)
  have hd : Disjoint (closure (s '' (φ '' A))) (closure (s '' (φ '' Aᶜ))) :=
    (hs (φ '' A)).mono_right (closure_mono (image_mono hsub))
  rw [Set.image_comp, Set.image_comp, Set.image_comp, Set.image_comp,
    ← e.image_closure,← e.image_closure]
  exact (Set.disjoint_image_iff e.injective).mpr hd

theorem move_limit (s : ℕ → X) (hi : s.Injective) {a : X}
    (hs : Tendsto s atTop (𝓝 a)) (b : X) :
    ∃ t : ℕ → X, t.Injective ∧ Tendsto t atTop (𝓝 b) := by
  obtain ⟨e,he⟩ := Homogeneous.HomogeneousSpace.exists_equiv a b
  exact ⟨e ∘ s,e.injective.comp hi,he ▸ (e.continuous.tendsto a).comp hs⟩

end Homogeneous

section Consequences
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- Every point of convergence of distinct values in a continuous
image must have a very large fiber if X has no injective limit. -/
theorem fiber_lower (hno : ¬ ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (𝓝 a))
    {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : X → Y) (hf : Continuous f)
    (v : ℕ → Y) (hv : v.Injective) (hr : range v ⊆ range f) {y : Y}
    (ht : Tendsto v atTop (𝓝 y)) : 2 ^ ℵ₁ ≤ #(f ⁻¹' {y} : Set X) := by
  have hh (n : ℕ) : ∃ x, f x = v n := hr (mem_range_self n)
  choose u hu using hh
  have hui : u.Injective := by
    intro i j h
    exact hv ((hu i).symm.trans ((congrArg f h).trans (hu j)))
  have hsub : {x | MapClusterPt x atTop u} ⊆ f ⁻¹' {y} := by
    intro x hx
    have hv' : MapClusterPt (f x) atTop v := by
      rw [show v = f ∘ u from (funext hu).symm]
      exact MapClusterPt.tendsto_comp (hf.tendsto x) hx
    exact Set.mem_singleton_iff.mpr (eq_of_nhds_neBot (hv'.clusterPt.mono ht))
  have hbig := full_cluster u (by
    rintro ⟨φ,hφ,x,hx⟩
    exact hno ⟨u ∘ φ,hui.comp hφ.injective,x,hx⟩) univ IsGδ.univ
      (by simpa using cluster_nonempty u)
  rw [inter_univ] at hbig
  exact hbig.trans (Cardinal.mk_le_mk_of_subset hsub)

lemma extended_point (s : ℕ → X) (u : Ultrafilter ℕ) (A : Set ℕ) (hA : A ∈ u) :
    Ultrafilter.extend s u ∈ closure (s '' A) := by
  have ht : Tendsto s (u : Filter ℕ) (𝓝 (Ultrafilter.extend s u)) :=
    (ultrafilter_extend_eq_iff (f := s) (b := u)).mp rfl
  refine isClosed_closure.mem_of_tendsto ht ?_
  filter_upwards [show A ∈ (u : Filter ℕ) from hA] with n hn
  exact subset_closure (mem_image_of_mem _ hn)

/-- An interpolating sequence extends to a closed copy of βℕ. -/
theorem separated_copy (s : ℕ → X)
    (hs : ∀ A : Set ℕ, Disjoint (closure (s '' A)) (closure (s '' Aᶜ))) :
    Topology.IsClosedEmbedding (Ultrafilter.extend s) := by
  apply (continuous_ultrafilter_extend s).isClosedEmbedding
  intro u v huv
  apply Ultrafilter.eq_of_le
  intro A hA
  change A ∈ u
  by_contra h
  have h1 := extended_point s v A hA
  have h2 := extended_point s u Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr h)
  rw [huv] at h2
  exact Set.disjoint_left.mp (hs A) h1 h2

theorem local_copies [Homogeneous.HomogeneousSpace X] (s : ℕ → X) (hi : s.Injective)
    (hs : ∀ A : Set ℕ, Disjoint (closure (s '' A)) (closure (s '' Aᶜ)))
    (U : Set X) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ e : Ultrafilter ℕ → X, Topology.IsClosedEmbedding e ∧ range e ⊆ U := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨W,hw,hclosed,hwu⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hx)
  obtain ⟨t,_,ht,hsep⟩ := local_separation s hi hs (interior W) isOpen_interior
    ⟨x,mem_interior_iff_mem_nhds.mpr hw⟩
  refine ⟨Ultrafilter.extend t,separated_copy t hsep,range_subset_iff.mpr ?_⟩
  intro u
  apply hwu
  have hsub : t '' (univ : Set ℕ) ⊆ W := by
    rw [Set.image_univ]
    exact ht.trans interior_subset
  exact closure_minimal hsub hclosed (extended_point t u univ univ_mem)

end Consequences

/-- If every injective sequence has very large clusters in every Gδ
slice it meets, find a countable set with separated complementary parts. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Homogeneous.HomogeneousSpace X], ¬ Finite X → ¬ FirstCountableTopology X →
    ¬ SeparableSpace X →
    (∀ s : ℕ → X, s.Injective → ∀ U : Set X, IsGδ U →
      ({x | MapClusterPt x atTop s} ∩ U).Nonempty →
      2 ^ ℵ₁ ≤ #({x | MapClusterPt x atTop s} ∩ U : Set X)) →
    ∃ e : ℕ → X, e.Injective ∧
      ∀ A : Set ℕ, Disjoint (closure (e '' A)) (closure (e '' Aᶜ))

/-- When every nonempty open set contains a closed copy of βℕ, exclude large clusters for at
least one sequence. We need only consider spaces on which all images
of the indicated compact products are finite. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [Homogeneous.HomogeneousSpace X], ¬ Finite X → ¬ FirstCountableTopology X →
    ¬ SeparableSpace X →
    (∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ e : Ultrafilter ℕ → X, Topology.IsClosedEmbedding e ∧ range e ⊆ U) →
    (∀ (I : Type) (Y : I → Type) [∀ i, TopologicalSpace (Y i)]
      [∀ i, CompactSpace (Y i)] [∀ i, FirstCountableTopology (Y i)]
      (f : (∀ i, Y i) → X), Continuous f → (range f).Finite) →
    ∃ s : ℕ → X, s.Injective ∧ #({x | MapClusterPt x atTop s} : Set X) < 2 ^ ℵ₁

lemma small_of_converges {X : Type} [TopologicalSpace X] [T2Space X]
    (s : ℕ → X) {a : X} (h : Tendsto s atTop (𝓝 a)) :
    #({x | MapClusterPt x atTop s} : Set X) < 2 ^ ℵ₁ := by
  have hsub : {x | MapClusterPt x atTop s} ⊆ {a} := by
    intro x hx
    have hc : ClusterPt x (Filter.map s atTop) := hx
    exact Set.mem_singleton_iff.mpr (eq_of_nhds_neBot (hc.mono h))
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt (by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans
      (Cardinal.aleph0_lt_aleph_one.trans (Cardinal.cantor _)))

theorem necessary (h : OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R2.H2) :
    H1 ∧ H2 := by
  constructor
  · intro X t ht hc hh hi hfc hsep hbig
    obtain ⟨s,hs,a,ha⟩ := h X t hi ht hc hh hfc hsep
    have hb := hbig s hs univ IsGδ.univ (by simpa using cluster_nonempty s)
    rw [inter_univ] at hb
    exact ((small_of_converges s ha).not_ge hb).elim
  intro X t ht hc hh hi hfc hsep _ _
  obtain ⟨s,hs,a,ha⟩ := h X t hi ht hc hh hfc hsep
  exact ⟨s,hs,small_of_converges s ha⟩

theorem main : H1 → H2 → OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R2.H2 := by
  intro extract thin X t hi ht hc hh hfc hsep
  letI : TopologicalSpace X := t
  letI : T2Space X := ht
  letI : CompactSpace X := hc
  letI : Homogeneous.HomogeneousSpace X := hh
  by_contra no
  have large (s : ℕ → X) (hs : s.Injective) (U : Set X) (hg : IsGδ U)
      (hn : ({x | MapClusterPt x atTop s} ∩ U).Nonempty) :
      2 ^ ℵ₁ ≤ #({x | MapClusterPt x atTop s} ∩ U : Set X) := by
    refine full_cluster s ?_ U hg hn
    rintro ⟨φ,hφ,x,hx⟩
    exact no ⟨s ∘ φ,hs.comp hφ.injective,x,hx⟩
  obtain ⟨e,he,hsep'⟩ := extract X hi hfc hsep large
  have maps (I : Type) (Y : I → Type) [∀ i, TopologicalSpace (Y i)]
      [∀ i, CompactSpace (Y i)] [∀ i, FirstCountableTopology (Y i)]
      (f : (∀ i, Y i) → X) (hf : Continuous f) : (range f).Finite := by
    by_contra h
    exact no (product_image I Y f hf h)
  obtain ⟨s,hs,hsmall⟩ := thin X hi hfc hsep (local_copies e he hsep') maps
  have hbig := large s hs univ IsGδ.univ (by simpa using cluster_nonempty s)
  rw [inter_univ] at hbig
  exact hsmall.not_ge hbig

theorem characterization : OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R2.H2 ↔ H1 ∧ H2 :=
  ⟨necessary, fun h => main h.1 h.2⟩

end OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R2_H2_R1
