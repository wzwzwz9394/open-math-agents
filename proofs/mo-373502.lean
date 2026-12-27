import OMAStatements.S_mo_373502

open Set OMA.S_mo_373502

/-!
A closed subgroup is recovered from its finite images. A conjugator can
also be recovered from conjugators of the finite images by compactness.

An uncountable family gives a splitting family after deleting the countably
many small fibers of all the finite-image maps. Conversely, following
successive refinements to avoid a purported enumeration, the intersection
of the selected open subgroups realizes every selected finite image.
-/

section
variable {G : Type*} [Group G] {H K L : Subgroup G}

private lemma cjRefl (H : Subgroup G) : Conjugate H H :=
  ⟨1, fun _ => by simp⟩

private lemma cjSymm (h : Conjugate H K) : Conjugate K H := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g⁻¹, fun x => ?_⟩
  simpa [mul_assoc] using (hg (g⁻¹ * x * g)).symm

private lemma cjTrans (h : Conjugate H K) (e : Conjugate K L) : Conjugate H L := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨f, hf⟩ := e
  refine ⟨f * g, fun x => ?_⟩
  simpa [mul_assoc] using (hg x).trans (hf _)

private lemma sameOrbit : orbit H = orbit K ↔ Conjugate H K := by
  constructor
  · intro h
    have : K ∈ orbit K := cjRefl _
    rwa [← h] at this
  · intro h
    ext L
    exact ⟨fun hl => cjTrans (cjSymm h) hl, cjTrans h⟩

private def Sends (g : G) (H K : Subgroup G) : Prop :=
  ∀ x ∈ H, g * x * g⁻¹ ∈ K

private lemma sendsBoth (g : G) :
    (∀ x, x ∈ H ↔ g * x * g⁻¹ ∈ K) ↔ Sends g H K ∧ Sends g⁻¹ K H := by
  constructor
  · intro h
    refine ⟨fun x => (h x).mp, fun y hy => (h _).mpr ?_⟩
    simpa [mul_assoc] using hy
  · rintro ⟨h, k⟩ x
    exact ⟨h x, fun hx => by simpa [mul_assoc] using k _ hx⟩

private lemma sendsSup {g : G} (h : Sends g H K) (N : Subgroup G) [N.Normal] :
    Sends g (H ⊔ N) (K ⊔ N) := by
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  exact Subgroup.mem_sup_of_normal_right.mpr
    ⟨_, h y hy, _, (inferInstance : N.Normal).conj_mem z hz g, by group⟩

private lemma cjSup (h : Conjugate H K) (N : Subgroup G) [N.Normal] :
    Conjugate (H ⊔ N) (K ⊔ N) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨h₁, h₂⟩ := (sendsBoth g).mp hg
  exact ⟨g, (sendsBoth g).mpr ⟨sendsSup h₁ N, sendsSup h₂ N⟩⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma openOrbit (U : OpenSubgroup G) : (orbit U.toSubgroup).Countable := by
  let B : G → Set G := fun g => {x | g⁻¹ * x ∈ U}
  have ho : ∀ g, IsOpen (B g) := fun g =>
    U.isOpen.preimage (continuous_const.mul continuous_id)
  have hu : (univ : Set G) ⊆ ⋃ g, B g := fun x _ =>
    mem_iUnion.mpr ⟨x, show x⁻¹ * x ∈ U by simp⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover B ho hu
  let C : G → Set (Subgroup G) := fun g => {V | ∀ x : G, x ∈ U ↔ g * x * g⁻¹ ∈ V}
  have hc : ∀ g, (C g).Countable := by
    intro g
    apply Set.Subsingleton.countable
    intro V hV W hW
    ext x
    simpa [mul_assoc] using (hV (g⁻¹ * x * g)).symm.trans (hW _)
  apply (s.countable_toSet.biUnion (t := fun g _ => C g) fun g _ => hc g).mono
  rintro V ⟨x,hx⟩
  obtain ⟨g, hg, hgu⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  refine mem_iUnion₂.mpr ⟨g, hg, fun y => ?_⟩
  have hni := Subgroup.mem_normalizer_iff.mp
    ((Subgroup.normalizer (U.toSubgroup : Set G)).inv_mem (Subgroup.le_normalizer
      (show g⁻¹ * x ∈ U.toSubgroup from hgu)))
  simpa [mul_assoc] using (hni y).trans (hx _)

private lemma countableOpens (h : (orbit '' closedSubs G).Countable) :
    Countable (OpenSubgroup G) := by
  have ho : (range (fun U : OpenSubgroup G => orbit U.toSubgroup)).Countable := by
    apply h.mono
    rintro _ ⟨U,rfl⟩
    exact ⟨_, U.isClosed, rfl⟩
  have hc := ho.biUnion (t := fun a _ => a) (by
    rintro _ ⟨U,rfl⟩
    exact openOrbit U)
  apply countable_univ_iff.mp
  apply (hc.preimage OpenSubgroup.toSubgroup_injective).mono
  intro U _
  exact mem_iUnion₂.mpr ⟨_, ⟨U, rfl⟩, cjRefl _⟩

variable [TotallyDisconnectedSpace G]

private lemma recover (hc : IsClosed (H : Set G)) {x : G}
    (h : ∀ N : OpenNormalSubgroup G, x ∈ H ⊔ N.toSubgroup) : x ∈ H := by
  by_contra hx
  have ho : IsOpen {y : G | x * y⁻¹ ∉ H} :=
    hc.isOpen_compl.preimage (continuous_const.mul continuous_inv)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho
    (by simpa using hx)
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (h N)
  exact hN hz (by simpa using hy)

private lemma sepEq (hc : IsClosed (H : Set G)) (kc : IsClosed (K : Set G))
    (hne : H ≠ K) : ∃ N : OpenNormalSubgroup G, H ⊔ N.toSubgroup ≠ K ⊔ N.toSubgroup := by
  by_contra! he
  apply hne
  exact le_antisymm
    (fun _ hx => recover kc (fun N => he N ▸ le_sup_left (a := H) (b := N.toSubgroup) hx))
    (fun _ hx => recover hc (fun N => (he N).symm ▸ le_sup_left (a := K) (b := N.toSubgroup) hx))

private lemma sepConj (hc : IsClosed (H : Set G)) (kc : IsClosed (K : Set G))
    (hne : ¬ Conjugate H K) :
    ∃ N : OpenNormalSubgroup G, ¬ Conjugate (H ⊔ N.toSubgroup) (K ⊔ N.toSubgroup) := by
  by_contra! hall
  let T : OpenNormalSubgroup G → Set G := fun N =>
    {g | Sends g H (K ⊔ N.toSubgroup) ∧ Sends g⁻¹ K (H ⊔ N.toSubgroup)}
  have hneT : ∀ N, (T N).Nonempty := by
    intro N
    obtain ⟨g, hg⟩ := hall N
    obtain ⟨h, k⟩ := (sendsBoth g).mp hg
    exact ⟨g, fun x hx => h x ((show H ≤ H ⊔ N.toSubgroup from le_sup_left) hx), fun y hy => k y ((show K ≤ K ⊔ N.toSubgroup from le_sup_left) hy)⟩
  have hdir : Directed (fun s t => s ⊇ t) T := by
    have hm : Monotone T := by
      intro M N hm g hg
      have hmn : M.toSubgroup ≤ N.toSubgroup := hm
      exact ⟨fun x hx => sup_le_sup_left hmn K (hg.1 x hx),
        fun y hy => sup_le_sup_left hmn H (hg.2 y hy)⟩
    exact fun M N => ⟨M ⊓ N, hm inf_le_left, hm inf_le_right⟩
  have hcl : ∀ N, IsClosed (T N) := by
    intro N
    have c (U : Subgroup G) : IsClosed ((U ⊔ N.toSubgroup : Subgroup G) : Set G) :=
      Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right N.isOpen)
    have hcl' (U V : Subgroup G) :
        IsClosed {g : G | Sends g U (V ⊔ N.toSubgroup)} := by
      unfold Sends
      simp only [ofPred_forall]
      refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
      exact (c V).preimage ((continuous_id.mul continuous_const).mul continuous_inv)
    exact (hcl' H K).inter ((hcl' K H).preimage continuous_inv)
  let : Nonempty (OpenNormalSubgroup G) :=
    ⟨⟨⟨⊤, isOpen_univ⟩, inferInstance⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hdir hneT (fun N => (hcl N).isCompact) hcl
  exact hne ⟨g, (sendsBoth g).mpr ⟨fun x hx => recover kc (fun N => (mem_iInter.mp hg N).1 x hx),
    fun x hx => recover hc (fun N => (mem_iInter.mp hg N).2 x hx)⟩⟩

end

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def node (H : Subgroup G) (N : OpenNormalSubgroup G) : Node G where
  ker := N
  sub := ⟨H ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩
  incl := le_sup_right

private def Hits (a : Node G) (H : Subgroup G) : Prop :=
  H ⊔ a.ker.toSubgroup = a.sub.toSubgroup

private lemma refineNode {a : Node G} {H : Subgroup G} (ha : Hits a H)
    {N : OpenNormalSubgroup G} (hn : N ≤ a.ker) : Refines (node H N) a := by
  refine ⟨hn, ?_⟩
  change H ⊔ N.toSubgroup ⊔ a.ker.toSubgroup = a.sub.toSubgroup
  rw [sup_assoc, sup_eq_right.mpr (show N.toSubgroup ≤ a.ker.toSubgroup from hn)]
  exact ha

omit [IsTopologicalGroup G] in
private lemma countNodes [Countable (OpenSubgroup G)] : Countable (Node G) := by
  let f (a : Node G) := (a.ker.toOpenSubgroup, a.sub)
  apply Function.Injective.countable (f := f)
  rintro ⟨N,U,h⟩ ⟨M,V,k⟩ he
  have hker : N = M :=
    OpenNormalSubgroup.toSubgroup_injective (congrArg OpenSubgroup.toSubgroup
      (congrArg Prod.fst he))
  have hsub : U = V := congrArg Prod.snd he
  subst M V
  rfl

private lemma eraseSmall {α β ι : Type*} [Countable ι] (f : α → β)
    (A : Set α) (S : ι → Set α) :
    ∃ D : Set β, D.Countable ∧
      ∀ i, (f '' (A ∩ S i)).Countable → f '' (A ∩ S i) ⊆ D := by
  classical
  let T := fun i => f '' (A ∩ S i)
  let small i := if (T i).Countable then T i else ∅
  refine ⟨⋃ i, small i, countable_iUnion ?_, ?_⟩
  · intro i
    unfold small
    split
    · assumption
    · exact countable_empty
  · intro i hi
    have : T i = small i := (if_pos hi).symm
    exact this.subset.trans (subset_iUnion small i)

private lemma splitFrom {β : Type*} [Countable (OpenSubgroup G)] (f : Subgroup G → β)
    (A : Set (Subgroup G)) (hA : ¬ (f '' A).Countable)
    (R : Subgroup G → Subgroup G → Prop)
    (sep : ∀ H ∈ A, ∀ K ∈ A, f H ≠ f K → ∀ N : OpenNormalSubgroup G,
      ∃ M ≤ N, R (H ⊔ M.toSubgroup) (K ⊔ M.toSubgroup)) :
    Splitting R := by
  let : Countable (Node G) := countNodes
  let S (a : Node G) := {H | Hits a H}
  let B := {a : Node G | ¬ (f '' (A ∩ S a)).Countable}
  obtain ⟨D, hD, cover⟩ := eraseSmall f A S
  refine ⟨B, ?_, ?_⟩
  · let N : OpenNormalSubgroup G := ⟨⟨⊤, isOpen_univ⟩, inferInstance⟩
    refine ⟨node ⊤ N, fun h => hA (h.mono (image_mono ?_))⟩
    exact fun H hH => ⟨hH, show H ⊔ (⊤ : Subgroup G) = ⊤ ⊔ ⊤ by simp⟩
  · intro a ha
    have hn : (f '' (A ∩ S a) \ D).Infinite := by
      intro hf
      exact ha ((hf.countable.union hD).mono (by grind))
    obtain ⟨_, ⟨⟨H, ⟨hH, hHa⟩, rfl⟩, hdH⟩, _, ⟨⟨K, ⟨hK, hKa⟩, rfl⟩, hdK⟩, hHK⟩ :=
      hn.nontrivial
    obtain ⟨M, hM, hr⟩ := sep H hH K hK hHK a.ker
    exact ⟨node H M, fun h => hdH (cover _ h ⟨H, ⟨hH, rfl⟩, rfl⟩),
      node K M, fun h => hdK (cover _ h ⟨K, ⟨hK, rfl⟩, rfl⟩),
      refineNode hHa hM, refineNode hKa hM, rfl, hr⟩

omit [IsTopologicalGroup G] in
private lemma coarsen (H : Subgroup G) (M N : OpenNormalSubgroup G) (hm : M ≤ N) :
    H ⊔ M.toSubgroup ⊔ N.toSubgroup = H ⊔ N.toSubgroup := by
  rw [sup_assoc, sup_eq_right.mpr (show M.toSubgroup ≤ N.toSubgroup from hm)]

variable [CompactSpace G] [TotallyDisconnectedSpace G]

private lemma splitWithin [Countable (OpenSubgroup G)]
    (hu : ¬ (closedSubs G).Countable) (hc : (orbit '' closedSubs G).Countable) :
    Splitting (fun H K : Subgroup G => H ≠ K ∧ Conjugate H K) := by
  have h : ∃ b : Set (Subgroup G), ¬ {H ∈ closedSubs G | orbit H = b}.Countable := by
    by_contra! hh
    have hct := hc.biUnion (t := fun b _ => {H ∈ closedSubs G | orbit H = b})
      (fun b _ => hh b)
    apply hu
    apply hct.mono
    intro H hH
    exact mem_iUnion₂.mpr ⟨orbit H, ⟨H,hH,rfl⟩, hH,rfl⟩
  obtain ⟨b, hb⟩ := h
  refine splitFrom id {H ∈ closedSubs G | orbit H = b} (by simpa using hb) _ ?_
  intro H hH K hK hne N
  have he := sameOrbit.mp (hH.2.trans hK.2.symm)
  obtain ⟨L, hl⟩ := sepEq hH.1 hK.1 hne
  refine ⟨N ⊓ L, inf_le_left, ?_, cjSup he _⟩
  intro eq
  apply hl
  simpa only [coarsen H (N ⊓ L) L inf_le_right, coarsen K (N ⊓ L) L inf_le_right]
    using congrArg (fun T => T ⊔ L.toSubgroup) eq

private lemma splitBetween [Countable (OpenSubgroup G)]
    (hu : ¬ (orbit '' closedSubs G).Countable) :
    Splitting (fun H K : Subgroup G => ¬ Conjugate H K) := by
  refine splitFrom orbit (closedSubs G) hu _ ?_
  intro H hH K hK hne N
  obtain ⟨L, hl⟩ := sepConj hH hK (fun he => hne (sameOrbit.mpr he))
  refine ⟨N ⊓ L, inf_le_left, ?_⟩
  intro hc
  apply hl
  simpa only [coarsen H (N ⊓ L) L inf_le_right, coarsen K (N ⊓ L) L inf_le_right]
    using cjSup hc L.toSubgroup

end

section
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma realize (a : ℕ → Node G) (ha : ∀ n, Refines (a (n+1)) (a n)) :
    ∃ H ∈ closedSubs G, ∀ n, Hits (a n) H := by
  let U := fun n => (a n).sub.toSubgroup
  let N := fun n => (a n).ker.toSubgroup
  have hm : Antitone U := by
    apply antitone_nat_of_succ_le
    intro n
    exact le_sup_left.trans (ha n).2.le
  have hn : Antitone N := by
    apply antitone_nat_of_succ_le
    exact fun n => (ha n).1
  refine ⟨⨅ n, U n, ?_, ?_⟩
  · change IsClosed ((⨅ n, U n : Subgroup G) : Set G)
    rw [Subgroup.coe_iInf]
    exact isClosed_iInter fun n => (a n).sub.isClosed
  · intro n
    refine le_antisymm (sup_le (iInf_le U n) (a n).incl) ?_
    have ht : ∀ m ≥ n, U m ⊔ N n = U n := by
      intro m h
      induction m, h using Nat.le_induction with
      | base => exact sup_eq_left.mpr (a n).incl
      | succ m h ih =>
        calc
          _ = U (m+1) ⊔ N m ⊔ N n := by rw [sup_assoc, sup_eq_right.mpr (hn h)]
          _ = U m ⊔ N n := congrArg (fun K => K ⊔ N n) (ha m).2
          _ = _ := ih
    intro x hx
    let T := fun m => {y : G | y ∈ U m ∧ y⁻¹ * x ∈ N n}
    have hd : ∀ m, T (m+1) ⊆ T m :=
      fun m _ hy => ⟨hm (Nat.le_succ m) hy.1, hy.2⟩
    have hcl : ∀ m, IsClosed (T m) := fun m => (a m).sub.isClosed.inter
      ((a n).ker.toOpenSubgroup.isClosed.preimage (continuous_inv.mul continuous_const))
    have he : ∀ m, (T m).Nonempty := by
      intro m
      have hxm : x ∈ U (max m n) ⊔ N n := by rw [ht _ (le_max_right _ _)]; exact hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hxm
      exact ⟨y, hm (le_max_left _ _) hy, by simpa using hz⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T hd he (hcl 0).isCompact hcl
    exact Subgroup.mem_sup_of_normal_right.mpr
      ⟨y, Subgroup.mem_iInf.mpr fun i => (mem_iInter.mp hy i).1,
        _, (mem_iInter.mp hy n).2, by group⟩

private lemma noEnumeration {β : Type*} (f : Subgroup G → β)
    (proj : ∀ {H K}, f H = f K → ∀ N : OpenNormalSubgroup G,
      f (H ⊔ N.toSubgroup) = f (K ⊔ N.toSubgroup))
    {R : Subgroup G → Subgroup G → Prop} (apart : ∀ {V W}, R V W → f V ≠ f W)
    (hs : Splitting R) : ¬ (f '' closedSubs G).Countable := by
  intro hc
  have hn : (f '' closedSubs G).Nonempty :=
    ⟨_, ⊤, show IsClosed ((⊤ : Subgroup G) : Set G) from isClosed_univ, rfl⟩
  obtain ⟨e,he⟩ := hc.exists_eq_range hn
  have reps (i : ℕ) : ∃ H, f H = e i := by
    have hei : e i ∈ f '' closedSubs G := he.symm ▸ mem_range_self i
    obtain ⟨H,_,hH⟩ := hei
    exact ⟨H,hH⟩
  choose rep hrep using reps
  obtain ⟨S, ⟨a,ha⟩, step⟩ := hs
  have chooseStep (i : ℕ) (u : S) :
      ∃ v : S, Refines v.val u.val ∧
        f v.val.sub.toSubgroup ≠ f (rep i ⊔ v.val.ker.toSubgroup) := by
    obtain ⟨b, hb, c, hc', hbu, hcu, hbc, hR⟩ := step u u.property
    by_cases heq : f b.sub.toSubgroup = f (rep i ⊔ b.ker.toSubgroup)
    · refine ⟨⟨c,hc'⟩, hcu, ?_⟩
      intro h
      rw [hbc] at heq
      exact apart hR (heq.trans h.symm)
    · exact ⟨⟨b,hb⟩, hbu, heq⟩
  choose next hnxt using chooseStep
  let seq : ℕ → S := Nat.rec ⟨a,ha⟩ next
  obtain ⟨H,hH,hlim⟩ := realize (fun n => (seq n).val) (fun n => (hnxt n (seq n)).1)
  have hh : f H ∈ range e := he ▸ (show f H ∈ f '' closedSubs G from ⟨H,hH,rfl⟩)
  obtain ⟨n,hn⟩ := hh
  have hproj := proj (hn.symm.trans (hrep n).symm) (seq (n+1)).val.ker
  have hhit : H ⊔ (seq (n+1)).val.ker.toSubgroup = (seq (n+1)).val.sub.toSubgroup :=
    hlim (n+1)
  rw [hhit] at hproj
  exact (hnxt n (seq n)).2 hproj

end

theorem OMA.solution : type_of% @OMA.S_mo_373502.main := by
  intro G _ _ _ _ _ _
  constructor
  · rintro ⟨hu,hc⟩
    let ho := countableOpens hc
    refine ⟨ho, splitWithin hu hc, fun hs => ?_⟩
    exact noEnumeration orbit (fun he _ => sameOrbit.mpr (cjSup (sameOrbit.mp he) _))
      (fun hn he => hn (sameOrbit.mp he)) hs hc
  · rintro ⟨ho, hw, hb⟩
    refine ⟨?_, by_contra fun hu => hb (splitBetween hu)⟩
    simpa using noEnumeration id (fun he _ => by simp only [id_eq] at he; rw [he])
      (fun hr => hr.1) hw
