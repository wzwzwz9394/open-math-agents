import OMAStatements.S_kourovka_19_10b_free_pro_p_simple_envelope

namespace Envelope

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {F : Subgroup G}

/-- 含 F 的有限扩充所生成的开子群构成有向覆盖。 -/
private theorem finiteSupplement (hF : IsOpen (F : Set G)) {A : Set G}
    (hA : Subgroup.closure A = ⊤) {K : Set G} (hc : IsCompact K)
    (hK : Subgroup.closure K = ⊤) :
    ∃ D : Set G, D.Finite ∧ D ⊆ A ∧ Subgroup.closure ((F : Set G) ∪ D) = ⊤ := by
  classical
  let H (t : Finset A) := Subgroup.closure ((F : Set G) ∪ (Subtype.val '' (t : Set A)))
  have hm : Monotone H := by
    intro t u htu
    exact Subgroup.closure_mono (Set.union_subset_union_right _ (Set.image_mono htu))
  have hd : Directed (· ≤ ·) H := fun t u =>
    ⟨t ∪ u, hm Finset.subset_union_left, hm Finset.subset_union_right⟩
  have ho (t) : IsOpen (H t : Set G) :=
    Subgroup.isOpen_mono (fun _ hx => Subgroup.subset_closure (Or.inl hx)) hF
  have hsup : (⨆ t, H t) = ⊤ := by
    rw [eq_top_iff, ← hA, Subgroup.closure_le]
    intro x hx
    let a : A := ⟨x, hx⟩
    apply le_iSup H ({a} : Finset A)
    exact Subgroup.subset_closure (Or.inr ⟨a, Finset.mem_singleton_self a, rfl⟩)
  have hcover : K ⊆ ⋃ t, (H t : Set G) := by
    intro x _
    apply Set.mem_iUnion.mpr
    exact (Subgroup.mem_iSup_of_directed hd).mp (hsup.symm ▸ Subgroup.mem_top x)
  obtain ⟨t, ht⟩ := hc.elim_directed_cover (fun t => (H t : Set G)) ho hcover hd
  refine ⟨Subtype.val '' (t : Set A), t.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact a.property
  · exact top_unique (hK ▸ (Subgroup.closure_le (H t)).mpr ht : ⊤ ≤ H t)

/-- 把相对生成元与 F 的稠密生成元合并，并加入逆元。 -/
private theorem denseConjugates (hF : IsOpen (F : Set G))
    (hA : Subgroup.normalClosure (F : Set G) = ⊤)
    (hfg : ∃ B : Set G, B.Finite ∧ B ⊆ (F : Set G) ∧ F ≤ (Subgroup.closure B).topologicalClosure)
    (hcg : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤) :
    ∃ (n : ℕ) (s : Fin n → G), (∀ i, s i ∈ Group.conjugatesOfSet (F : Set G)) ∧
      (∀ i, ∃ j, s j = (s i)⁻¹) ∧ (Subgroup.closure (Set.range s)).topologicalClosure = ⊤ := by
  obtain ⟨K, hc, hK⟩ := hcg
  obtain ⟨B, hb, hBF, hB⟩ := hfg
  obtain ⟨D, hd, hDA, hD⟩ := finiteSupplement hF (A := Group.conjugatesOfSet (F : Set G)) hA hc hK
  let S := B ∪ D
  have hS : S ⊆ Group.conjugatesOfSet (F : Set G) :=
    Set.union_subset (hBF.trans Group.subset_conjugatesOfSet) hDA
  let T := S ∪ (fun x : G => x⁻¹) '' S
  have ht : T.Finite := (hb.union hd).union ((hb.union hd).image _)
  have hT : T ⊆ Group.conjugatesOfSet (F : Set G) := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hS hx
    obtain ⟨a, ha, h⟩ := Group.mem_conjugatesOfSet_iff.mp (hS hy)
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact Group.mem_conjugatesOfSet_iff.mpr
      ⟨a⁻¹, F.inv_mem ha, isConj_iff.mpr ⟨g, conj_inv.symm⟩⟩
  let : Finite T := ht
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  let s (i : Fin n) : G := (e.symm i).val
  have hr : Set.range s = T := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).property
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp [s]⟩
  refine ⟨n, s, fun i => hT (e.symm i).property, ?_, ?_⟩
  · intro i
    change (s i)⁻¹ ∈ Set.range s
    rw [hr]
    have hi : s i ∈ T := (e.symm i).property
    rcases hi with hi | ⟨x, hx, he⟩
    · exact Or.inr ⟨s i, hi, rfl⟩
    · rw [← he, inv_inv]
      exact Or.inl hx
  · rw [hr, eq_top_iff, ← hD, Subgroup.closure_le]
    apply Set.union_subset
    · exact hB.trans (Subgroup.topologicalClosure_mono (Subgroup.closure_mono
        (fun _ hx => Or.inl (Or.inl hx))))
    · exact fun _ hx => (Subgroup.closure T).le_topologicalClosure
        (Subgroup.subset_closure (Or.inl (Or.inr hx)))

/-- 将正规化 V 的元素的共轭作用限制到 F 内的开子群上。 -/
private theorem restrictConj {s : G} {V : Subgroup G}
    (hv : V ≤ F) (ho : IsOpen (V : Set G)) (hn : s ∈ Subgroup.normalizer (V : Set G)) :
    ∃ (U : OpenSubgroup F) (φ : U ≃ₜ* U),
      (∀ x : U, (φ x).val.val = s * x.val.val * s⁻¹) ∧
      ∀ y ∈ V, ∃ u : U, u.val.val = y := by
  let U : OpenSubgroup F := ⟨V.subgroupOf F, Subgroup.subgroupOf_isOpen F V ho⟩
  let liftV (y : G) (hy : y ∈ V) : U := ⟨⟨y, hv hy⟩, hy⟩
  have hf (x : U) : s * x.val.val * s⁻¹ ∈ V :=
    (Subgroup.mem_normalizer_iff.mp hn _).mp x.property
  have hi (x : U) : s⁻¹ * x.val.val * s ∈ V :=
    (Subgroup.mem_normalizer_iff''.mp hn _).mp x.property
  have hval : Continuous (fun x : U => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  let φ : U ≃ₜ* U := {
    toFun := fun x => liftV _ (hf x)
    invFun := fun x => liftV _ (hi x)
    left_inv := fun x => Subtype.ext (Subtype.ext ((MulAut.conj s).symm_apply_apply x.val.val))
    right_inv := fun x => Subtype.ext (Subtype.ext ((MulAut.conj s).apply_symm_apply x.val.val))
    map_mul' := fun x y => Subtype.ext (Subtype.ext (map_mul (MulAut.conj s) x.val.val y.val.val))
    continuous_toFun := by
      exact (((IsTopologicalGroup.continuous_conj s).comp hval).subtype_mk
        (fun x => hv (hf x))).subtype_mk hf
    continuous_invFun := by
      exact (((continuous_const.mul hval).mul continuous_const).subtype_mk
        (fun x => hv (hi x))).subtype_mk hi
  }
  exact ⟨U, φ, fun _ => rfl, fun y hy => ⟨liftV y hy, rfl⟩⟩

/-- 取 F 在共轭映射下的逆像中的开正规子群，再把它映回 F。
有限 p 群商保证充分高的 p 幂落在该子群中。 -/
private theorem localAction {p : ℕ} [Fact p.Prime]
    (ho : IsOpen (F : Set G)) (hc : IsCompact (F : Set G))
    (hp : ∀ V : OpenNormalSubgroup F, ∃ d : ℕ, Nat.card (F ⧸ V.toSubgroup) = p ^ d)
    {s : G} (hs : s ∈ Group.conjugatesOfSet (F : Set G)) :
    ∃ (U : OpenSubgroup F) (φ : U ≃ₜ* U) (k : ℕ),
      (∀ x : U, (φ x).val.val = s * x.val.val * s⁻¹) ∧
      ∀ m ≥ k, ∃ u : U, u.val.val = s ^ p ^ m := by
  obtain ⟨a, ha, h⟩ := Group.mem_conjugatesOfSet_iff.mp hs
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  let : CompactSpace F := isCompact_iff_compactSpace.mp hc
  let f : F →* G := (MulAut.conj g).toMonoidHom.comp F.subtype
  have hf : Continuous f := (IsTopologicalGroup.continuous_conj g).comp continuous_subtype_val
  have hopen : IsOpenMap f :=
    ((isOpenMap_mul_right g⁻¹).comp (isOpenMap_mul_left g)).comp ho.isOpenMap_subtype_val
  have hcl : IsClopen (F : Set G) := ⟨F.isClosed_of_isOpen ho, ho⟩
  obtain ⟨N, hN⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (hcl.preimage hf) (show f 1 ∈ F by rw [map_one]; exact F.one_mem)
  let V := N.toSubgroup.map f
  have hv : V ≤ F := by
    rintro _ ⟨x, hx, rfl⟩
    exact hN hx
  have hvo : IsOpen (V : Set G) := hopen _ N.isOpen'
  let b : F := ⟨a, ha⟩
  have hn : f b ∈ Subgroup.normalizer (V : Set G) := by
    apply Subgroup.le_normalizer_map f
    exact ⟨b, by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _, rfl⟩
  obtain ⟨U, φ, hφ, hl⟩ := restrictConj hv hvo hn
  let : Finite (F ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  have hP : IsPGroup p (F ⧸ N.toSubgroup) := IsPGroup.iff_card.mpr (hp N)
  obtain ⟨k, hk⟩ := hP (b : F ⧸ N.toSubgroup)
  have hb : b ^ p ^ k ∈ N.toSubgroup :=
    (QuotientGroup.eq_one_iff (N := N.toSubgroup) _).mp hk
  refine ⟨U, φ, k, hφ, ?_⟩
  intro m hm
  apply hl
  change (f b) ^ p ^ m ∈ V
  rw [← map_pow]
  refine ⟨b ^ p ^ m, ?_, rfl⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul]
  exact N.toSubgroup.pow_mem hb _

omit [IsTopologicalGroup G] in
private theorem innerIterate {s : G} {U : OpenSubgroup F} {φ : U ≃ₜ* U}
    (hφ : ∀ x : U, (φ x).val.val = s * x.val.val * s⁻¹)
    {m : ℕ} {u : U} (hu : u.val.val = s ^ m) (x : U) :
    φ^[m] x = u * x * u⁻¹ := by
  have h (r : ℕ) : (φ^[r] x).val.val = s ^ r * x.val.val * (s ^ r)⁻¹ := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', hφ, ih, pow_succ', mul_inv_rev]
      simp only [mul_assoc]
  apply Subtype.ext
  apply Subtype.ext
  change (φ^[m] x).val.val = u.val.val * x.val.val * u.val.val⁻¹
  rw [hu, h]

/-- 共同向前不变集的每个元素在稠密子群下的所有共轭都落在 F 内。
由闭性，其整个共轭类都落在 F 内。 -/
private theorem invariantSubset {n : ℕ} {s : Fin n → G} {U : Fin n → OpenSubgroup F}
    {φ : ∀ i, U i ≃ₜ* U i} (hsymm : ∀ i, ∃ j, s j = (s i)⁻¹)
    (hdense : (Subgroup.closure (Set.range s)).topologicalClosure = ⊤)
    (hφ : ∀ i (x : U i), (φ i x).val.val = s i * x.val.val * (s i)⁻¹)
    (hc : IsClosed (F : Set G)) (hcore : F.normalCore = ⊥)
    (X : Set F) (hX : ∀ i, X ⊆ (U i : Set F) ∧
      ∀ x : U i, x.val ∈ X → (φ i x).val ∈ X) : X ⊆ {1} := by
  let Y : Set G := F.subtype '' X
  have hf (i : Fin n) (y : G) (hy : y ∈ Y) : s i * y * (s i)⁻¹ ∈ Y := by
    obtain ⟨x, hx, rfl⟩ := hy
    let z : U i := ⟨x, (hX i).1 hx⟩
    exact ⟨(φ i z).val, (hX i).2 z hx, hφ i z⟩
  have hn : Subgroup.closure (Set.range s) ≤ Subgroup.normalizer Y := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    apply Subgroup.mem_set_normalizer_iff.mpr
    intro y
    refine ⟨hf i y, ?_⟩
    intro hy
    obtain ⟨j, hj⟩ := hsymm i
    have h := hf j _ hy
    rw [hj] at h
    simpa only [inv_inv, inv_mul_cancel_left, inv_mul_cancel_right, mul_assoc,
      inv_mul_cancel, mul_inv_cancel, mul_one, one_mul] using h
  intro x hx
  have hy : x.val ∈ Y := ⟨x, hx, rfl⟩
  have hmaps : Set.MapsTo (fun g : G => g * x.val * g⁻¹)
      (Subgroup.closure (Set.range s) : Set G) (F : Set G) := by
    intro g hg
    obtain ⟨z, _, hz⟩ := (Subgroup.mem_set_normalizer_iff.mp (hn hg) x.val).mp hy
    change g * x.val * g⁻¹ ∈ F
    rw [← hz]
    exact z.property
  have hxcore : x.val ∈ F.normalCore := by
    intro g
    apply hmaps.closure_left (IsTopologicalGroup.continuous_conj' x.val) hc
    change g ∈ (Subgroup.closure (Set.range s)).topologicalClosure
    rw [hdense]
    exact Subgroup.mem_top _
  rw [hcore] at hxcore
  exact Subtype.ext (Subgroup.mem_bot.mp hxcore)

end Envelope

open Envelope in
theorem OMA.solution : type_of% @OMA.S_kourovka_19_10b_free_pro_p_simple_envelope.main := by
  intro p hp G instG instT instTG instT2 F hne hproper ho hc hpro hfg hsimple hcg
  have hcore : F.normalCore = ⊥ := by
    rcases hsimple _ F.normalCore_normal (F.normalCore_isClosed hc.isClosed) with h | h
    · exact h
    · exact (hproper (top_unique (h ▸ F.normalCore_le : ⊤ ≤ F))).elim
  have hgen : Subgroup.normalClosure (F : Set G) = ⊤ := by
    have hle : F ≤ Subgroup.normalClosure (F : Set G) := Subgroup.le_normalClosure
    have hopen := Subgroup.isOpen_mono hle ho
    rcases hsimple (Subgroup.normalClosure (F : Set G)) inferInstance
        (Subgroup.isClosed_of_isOpen _ hopen) with h | h
    · exact (hne (bot_unique (hle.trans_eq h))).elim
    · exact h
  obtain ⟨n, s, hs, hsymm, hdense⟩ := denseConjugates ho hgen hfg hcg
  choose U φ d hφ hd using fun i => localAction ho hc hpro (hs i)
  obtain ⟨k, hk⟩ := (Set.finite_range d).bddAbove
  refine ⟨n, k, U, φ, ?_, invariantSubset hsymm hdense hφ hc.isClosed hcore⟩
  intro i
  obtain ⟨u, hu⟩ := hd i k (hk (Set.mem_range_self i))
  exact ⟨u, innerIterate (hφ i) hu⟩
