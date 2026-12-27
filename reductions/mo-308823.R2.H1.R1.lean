import OMAReductions.R_mo_308823_R2

/-!
# From persistent labels to increasing covers on the nabla product

Consider the least size d of a family of positive gauges coinitial
under eventual comparison. At gauge f, group points by whether the
coordinate differences are eventually bounded by C f(n)/(n+1)
for some natural C. Take the union of the classes on which a single
label works. Membership in this union and a choice of label are
unchanged by sufficiently small coordinate perturbations.

For the resulting d sets, the new tasks ask only about the increasing
unions through each stage of a well-order. Theorem descend combines
choices on initial segments without losing point-countability.
H1 concerns a cover of the whole space. H2 concerns the smaller orders
and only asks to cover the union of the given sets. We handle orders of
countable cofinality, orders with all initial segments bounded in
eventual order, and families of size at most aleph-one directly.

Theorem whole_of_labels gives the reverse implication for H1.
If d is at most aleph-two, the assigned step is equivalent to H1.
The remaining increasing-cover assertions and the original
metacompactness question are open here.

Source: https://mathoverflow.net/questions/308823
-/

-- Credit: @winsid96

namespace OMA.R_mo_308823_R2_H1_R1

open Set

/-- A point belongs to countably many selected initial unions, and each
one contributes countably many labels at that point. -/
lemma join_initial {X I J : Type} [LinearOrder J]
    (P : Set X → Prop)
    (cap : ∀ s t, P s → P t → P (s ∩ t))
    (sup : ∀ F : J → Set X, (∀ j, P (F j)) → P (⋃ j, F j))
    (D : I → Set X) (op : ∀ i, P (D i)) (e : J → I)
    (early : ∀ j : J, ∃ W : I → Set X, (∀ i, P (W i) ∧ W i ⊆ D i) ∧
      (∀ x, {i | x ∈ W i}.Countable) ∧
      ∀ k : J, k < j → ∀ x ∈ D (e k), ∃ i, x ∈ W i)
    (T : J → Set X) (ht : ∀ j, P (T j))
    (ct : ∀ x, {j | x ∈ T j}.Countable)
    (sub : ∀ j, ∀ x ∈ T j, ∃ k ≤ j, x ∈ D (e k))
    (cov : ∀ j, ∀ x ∈ D (e j), ∃ k, x ∈ T k) :
    ∃ W : I → Set X, (∀ i, P (W i) ∧ W i ⊆ D i) ∧
      (∀ x, {i | x ∈ W i}.Countable) ∧
      ∀ k : J, ∀ x ∈ D (e k), ∃ i, x ∈ W i := by
  classical
  choose W hw cw aw using early
  let V (j : J) (i : I) := if i = e j then D i else W j i
  have vh (j : J) (i : I) : P (V j i) ∧ V j i ⊆ D i := by
    unfold V
    split
    · exact ⟨op i,Subset.rfl⟩
    · exact hw j i
  refine ⟨fun i => ⋃ j, T j ∩ V j i, fun i => ⟨sup _ (fun j =>
    cap _ _ (ht j) (vh j i).1),iUnion_subset fun j => inter_subset_right.trans (vh j i).2⟩,?_,?_⟩
  · intro x
    have h : (⋃ j ∈ {j | x ∈ T j}, insert (e j) {i | x ∈ W j i}).Countable :=
      (ct x).biUnion (fun j _ => (cw j x).insert _)
    apply h.mono
    intro i hi
    obtain ⟨j,hj,hv⟩ := mem_iUnion.mp hi
    refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,?_⟩⟩
    by_cases en : i = e j
    · exact Or.inl en
    · exact Or.inr (show x ∈ W j i by simpa [V,en] using hv)
  · intro k x hx
    obtain ⟨j,hj⟩ := cov k x hx
    obtain ⟨r,hr,hx'⟩ := sub j x hj
    rcases hr.eq_or_lt with rfl | lt
    · exact ⟨e r,mem_iUnion.mpr ⟨r,hj,by simpa [V] using hx'⟩⟩
    obtain ⟨i,hi⟩ := aw j r lt x hx'
    refine ⟨i,mem_iUnion.mpr ⟨j,hj,?_⟩⟩
    unfold V
    split
    · exact (hw j i).2 hi
    · exact hi

/-- The increasing cover is automatic for orders with a countable
cofinal subset or with each initial segment bounded in eventual order. -/
lemma simple_tower (J : Type) [LinearOrder J] [WellFoundedLT J]
    (g : J → ℕ → ℝ) (D : J → Set (ℕ → ℝ))
    (P : Set (ℕ → ℝ) → Prop) (hp : P = fun S : Set (ℕ → ℝ) => ∀ x ∈ S, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
    ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ r i) → y ∈ S)
    (pos : ∀ j i, 0 < g j i) (stable : ∀ j, ∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ g j i) →
      (x ∈ D j ↔ y ∈ D j))
    (hard : (¬ ∃ S : Set J, S.Countable ∧ ∀ j, ∃ k ∈ S, j ≤ k) → (∃ j : J, ¬ ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ k ≤ j, ∃ N, ∀ i ≥ N, r i ≤ g k i) →
      ∃ T : J → Set (ℕ → ℝ), (∀ j, P (T j)) ∧
      (∀ x, {j | x ∈ T j}.Countable) ∧
      (∀ j, ∀ x ∈ T j, ∃ k ≤ j, x ∈ D k) ∧
      ∀ j, ∀ x ∈ D j, ∃ k, x ∈ T k) :
    ∃ T : J → Set (ℕ → ℝ), (∀ j, P (T j)) ∧
      (∀ x, {j | x ∈ T j}.Countable) ∧
      (∀ j, ∀ x ∈ T j, ∃ k ≤ j, x ∈ D k) ∧
      ∀ j, ∀ x ∈ D j, ∃ k, x ∈ T k := by
  classical
  by_cases cof : ∃ S : Set J, S.Countable ∧ ∀ j, ∃ k ∈ S, j ≤ k
  · obtain ⟨S,hs,cof⟩ := cof
    refine ⟨fun j => {x | j ∈ S ∧ ∃ k ≤ j, x ∈ D k},?_,fun x =>
      hs.mono (fun _ h => h.1),fun _ _ h => h.2,?_⟩
    · rw [hp]
      rintro j x ⟨js,k,kj,d⟩
      exact ⟨g k,pos k,fun y h => ⟨js,k,kj,(stable k x y h).mp d⟩⟩
    · intro j x d
      obtain ⟨k,ks,jk⟩ := cof j
      exact ⟨k,ks,j,jk,d⟩
  by_cases bad : ∃ j : J, ¬ ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ k ≤ j, ∃ N, ∀ i ≥ N, r i ≤ g k i
  · exact hard cof bad
  rw [not_exists] at bad
  let T (j : J) := {x | x ∈ D j ∧ ∀ k < j, x ∉ D k}
  refine ⟨T,?_,?_,?_,?_⟩
  · rw [hp]
    intro j x hx
    obtain ⟨r,pr,small⟩ := not_not.mp (bad j)
    refine ⟨r,pr,?_⟩
    rintro y ⟨N,hN⟩
    have agree (k : J) (l : k ≤ j) : x ∈ D k ↔ y ∈ D k := by
      obtain ⟨M,hM⟩ := small k l
      exact stable k x y ⟨max M N,fun i hi =>
        (hN i (by omega)).trans (hM i (by omega))⟩
    exact ⟨(agree j le_rfl).mp hx.1,fun k l h => hx.2 k l ((agree k l.le).mpr h)⟩
  · intro x
    apply Set.Subsingleton.countable
    intro j hj k hk
    exact le_antisymm (le_of_not_gt fun h => hj.2 k h hk.1)
      (le_of_not_gt fun h => hk.2 j h hj.1)
  · exact fun j x h => ⟨j,le_rfl,h.1⟩
  · intro j x d
    let s := {k | x ∈ D k}
    have ne : s.Nonempty := ⟨j,d⟩
    exact ⟨wellFounded_lt.min s ne,wellFounded_lt.min_mem s ne,
      fun _ l h => (wellFounded_lt.not_lt_min s h) l⟩

lemma countable_bound {J : Type} (g : J → ℕ → ℝ) (pos : ∀ j i, 0 < g j i)
    (S : Set J) (cnt : S.Countable) (ne : S.Nonempty) :
    ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ ∀ j ∈ S, ∃ N, ∀ i ≥ N, r i ≤ g j i := by
  obtain ⟨u,hu⟩ := cnt.exists_eq_range ne
  have hn (i : ℕ) : (Finset.range (i+1)).Nonempty := ⟨i,Finset.mem_range.mpr (by omega)⟩
  refine ⟨fun i => (Finset.range (i+1)).inf' (hn i) (fun k => g (u k) i),
    fun i => (Finset.lt_inf'_iff (hn i)).mpr (fun _ _ => pos _ _),?_⟩
  rw [hu]
  rintro j ⟨k,rfl⟩
  exact ⟨k,fun i l => Finset.inf'_le (fun k => g (u k) i) (Finset.mem_range.mpr (by omega))⟩

/-- One can reorder at most aleph-one many pieces so that every piece
has countably many predecessors. Use a diagonal gauge to exclude them. -/
lemma small_tower (J : Type) [LinearOrder J] [WellFoundedLT J]
    (g : J → ℕ → ℝ) (D : J → Set (ℕ → ℝ))
    (P : Set (ℕ → ℝ) → Prop) (hp : P = fun S : Set (ℕ → ℝ) => ∀ x ∈ S, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
    ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ r i) → y ∈ S)
    (pos : ∀ j i, 0 < g j i) (stable : ∀ j, ∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ g j i) →
      (x ∈ D j ↔ y ∈ D j))
    (size : Cardinal.mk J ≤ Order.succ Cardinal.aleph0) :
    ∃ T : J → Set (ℕ → ℝ), (∀ j, P (T j)) ∧
      (∀ x, {j | x ∈ T j}.Countable) ∧
      (∀ j, ∀ x ∈ T j, ∃ k ≤ j, x ∈ D k) ∧
      ∀ j, ∀ x ∈ D j, ∃ k, x ∈ T k := by
  classical
  let K := (Cardinal.mk J).ord.ToType
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_ord_toType (Cardinal.mk J))
  have cnt (k : K) : (Iio k).Countable := by
    have h : Cardinal.mk (Iio k) < Cardinal.mk J := by
      have o : (Cardinal.mk K).ord = Ordinal.type (α:=K) (· < ·) := by
        unfold K
        rw [Cardinal.mk_ord_toType,Ordinal.type_toType]
      simpa only [K,Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt k o
    exact countable_coe_iff.mp (Cardinal.mk_le_aleph0_iff.mp
      (Order.lt_succ_iff.mp (h.trans_le size)))
  let T (j : J) := {x | x ∈ D j ∧ ∀ k < e.symm j, x ∉ D (e k)}
  refine ⟨T,?_,?_,fun j x h => ⟨j,le_rfl,h.1⟩,?_⟩
  · rw [hp]
    intro j x hx
    let S := insert j (e '' (Iio (e.symm j)))
    obtain ⟨r,pr,h⟩ := countable_bound g pos S (((cnt _).image e).insert j) ⟨j,Or.inl rfl⟩
    refine ⟨r,pr,?_⟩
    rintro y ⟨N,hN⟩
    have eq (k : J) (hk : k ∈ S) : x ∈ D k ↔ y ∈ D k := by
      obtain ⟨M,hM⟩ := h k hk
      exact stable k x y ⟨max M N,fun i l =>
        (hN i (by omega)).trans (hM i (by omega))⟩
    exact ⟨(eq j (Or.inl rfl)).mp hx.1,fun k l hy =>
      hx.2 k l ((eq (e k) (Or.inr ⟨k,l,rfl⟩)).mpr hy)⟩
  · intro x
    apply Set.Subsingleton.countable
    intro i hi j hj
    apply e.symm.injective
    exact le_antisymm (le_of_not_gt fun h => hi.2 _ h (by simpa using hj.1))
      (le_of_not_gt fun h => hj.2 _ h (by simpa using hi.1))
  · intro j x d
    let s : Set K := {k | x ∈ D (e k)}
    have ne : s.Nonempty := ⟨e.symm j,show x ∈ D (e (e.symm j)) by simpa using d⟩
    let k := wellFounded_lt.min s ne
    refine ⟨e k,wellFounded_lt.min_mem s ne,?_⟩
    rw [e.symm_apply_apply]
    exact fun _ l h => (wellFounded_lt.not_lt_min s h) l

lemma descend (I : Type) [LinearOrder I] [WellFoundedLT I]
    (g : I → ℕ → ℝ) (D : I → Set (ℕ → ℝ))
    (P : Set (ℕ → ℝ) → Prop) (hp : P = fun S : Set (ℕ → ℝ) => ∀ x ∈ S, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
    ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ r i) → y ∈ S)
    (pos : ∀ j i, 0 < g j i) (stable : ∀ j, ∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ g j i) →
      (x ∈ D j ↔ y ∈ D j))
    (hard : (∀ (J : Type) [LinearOrder J] [WellFoundedLT J] (e : J → I),
      StrictMono e → (Function.Surjective e ∨ ∃ a, ∀ j, e j < a) → (¬ ∃ S : Set J, S.Countable ∧ ∀ j, ∃ k ∈ S, j ≤ k) →
      (∃ j : J, ¬ ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ k ≤ j, ∃ N, ∀ i ≥ N, r i ≤ g (e k) i) →
      ∃ T : J → Set (ℕ → ℝ), (∀ j, P (T j)) ∧
      (∀ x, {j | x ∈ T j}.Countable) ∧
      (∀ j, ∀ x ∈ T j, ∃ k ≤ j, x ∈ D (e k)) ∧
      ∀ j, ∀ x ∈ D (e j), ∃ k, x ∈ T k)) :
    ∃ W : I → Set (ℕ → ℝ), (∀ i, P (W i) ∧ W i ⊆ D i) ∧
      (∀ x, {i | x ∈ W i}.Countable) ∧
      ∀ j, ∀ x ∈ D j, ∃ i, x ∈ W i := by
  classical
  have cap : ∀ s t, P s → P t → P (s ∩ t) := by
    rw [hp]
    intro s t hs ht x hx
    obtain ⟨r,pr,hr⟩ := hs x hx.1
    obtain ⟨q,pq,hq⟩ := ht x hx.2
    refine ⟨fun i => min (r i) (q i),fun i => lt_min (pr i) (pq i),?_⟩
    rintro y ⟨N,h⟩
    exact ⟨hr y ⟨N,fun i l => (h i l).trans (min_le_left _ _)⟩,
      hq y ⟨N,fun i l => (h i l).trans (min_le_right _ _)⟩⟩
  have sup (J : Type) : ∀ F : J → Set (ℕ → ℝ), (∀ j, P (F j)) → P (⋃ j, F j) := by
    rw [hp]
    intro F h x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨r,pr,hr⟩ := h j x hj
    exact ⟨r,pr,fun y hy => mem_iUnion.mpr ⟨j,hr y hy⟩⟩
  have op : ∀ i, P (D i) := by
    rw [hp]
    exact fun i x hx => ⟨g i,pos i,fun y h => (stable i x y h).mp hx⟩
  have step (J : Type) [LinearOrder J] [WellFoundedLT J] (e : J → I)
      (inj : StrictMono e) (ran : Function.Surjective e ∨ ∃ a, ∀ j, e j < a)
      (early : ∀ j : J,
        ∃ W : I → Set (ℕ → ℝ), (∀ i, P (W i) ∧ W i ⊆ D i) ∧
        (∀ x, {i | x ∈ W i}.Countable) ∧
        ∀ k : J, k < j → ∀ x ∈ D (e k), ∃ i, x ∈ W i) :
      ∃ W : I → Set (ℕ → ℝ), (∀ i, P (W i) ∧ W i ⊆ D i) ∧
      (∀ x, {i | x ∈ W i}.Countable) ∧
      ∀ j : J, ∀ x ∈ D (e j), ∃ i, x ∈ W i := by
    obtain ⟨T,ht,ct,sub,cov⟩ := simple_tower J (fun j => g (e j)) (fun j => D (e j)) P hp
      (fun j => pos (e j)) (fun j => stable (e j)) (hard J e inj ran)
    exact join_initial P cap (sup J) D op e early T ht ct sub cov
  apply step I id strictMono_id (Or.inl Function.surjective_id)
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    obtain ⟨W,hW,cW,cov⟩ := step (Iio a) Subtype.val (fun _ _ l => l)
      (Or.inr ⟨a, fun j => j.property⟩) (by
      intro j
      obtain ⟨V,hV,cV,d⟩ := ih j.val j.property
      exact ⟨V,hV,cV,fun k l => d k.val l⟩)
    exact ⟨W,hW,cW,fun k l => cov ⟨k,l⟩⟩

/-- Use exactly the least possible cardinality of a coinitial family.
In particular no proper initial segment can index such a family. -/
lemma least_family :
    ∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (f : I → ℕ → ℝ),
      (∀ j i, 0 < f j i) ∧
      (∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ j N, ∀ i ≥ N, f j i ≤ r i) ∧
      ∀ (J : Type) (e : J → I), Function.Injective e →
        (∃ a, ∀ j, e j < a) → ¬ (∃ f : J → ℕ → ℝ, (∀ j i, 0 < f j i) ∧
      ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ j N, ∀ i ≥ N, f j i ≤ r i) := by
  classical
  let S : Set Cardinal.{0} := {c | ∃ (J : Type), Cardinal.mk J = c ∧
    ∃ f : J → ℕ → ℝ, (∀ j i, 0 < f j i) ∧
      ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ j N, ∀ i ≥ N, f j i ≤ r i}
  have ne : S.Nonempty := by
    let F := {r : ℕ → ℝ // ∀ i, 0 < r i}
    exact ⟨Cardinal.mk F,F,rfl,Subtype.val,fun j => j.property,
      fun r hr => ⟨⟨r,hr⟩,0,fun _ _ => le_rfl⟩⟩
  let c := wellFounded_lt.min S ne
  obtain ⟨J,hJ,g,hg,cof⟩ := (show c ∈ S from wellFounded_lt.min_mem _ ne)
  let I := c.ord.ToType
  obtain ⟨u⟩ := Cardinal.eq.mp ((Cardinal.mk_ord_toType c).trans hJ.symm)
  refine ⟨I,inferInstance,inferInstance,fun i => g (u i),fun i => hg _,?_,?_⟩
  · intro r hr
    obtain ⟨j,N,h⟩ := cof r hr
    exact ⟨u.symm j,N,by simpa using h⟩
  · rintro K e inj ⟨a,ha⟩ h
    have l : Cardinal.mk K ≤ Cardinal.mk (Iio a) := Cardinal.mk_le_of_injective
      (f:=fun j => (⟨e j,ha j⟩ : Iio a)) (fun _ _ eq => inj (congrArg Subtype.val eq))
    have m : Cardinal.mk (Iio a) < c := by
      have h' : (Cardinal.mk I).ord = Ordinal.type (α:=I) (· < ·) := by
        unfold I
        rw [Cardinal.mk_ord_toType,Ordinal.type_toType]
      simpa only [I,Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt a h'
    exact wellFounded_lt.not_lt_min S (show Cardinal.mk K ∈ S from ⟨K,rfl,h⟩)
      (l.trans_lt m)

/-- At scale f use the equivalence relation of eventual distance
at most C f(n)/(n+1) for some constant C. A whole equivalence class
must fit into one box. One label then works throughout the class. -/
lemma cells {I : Type} (f : I → ℕ → ℝ) (pf : ∀ j i, 0 < f j i)
    (cof : ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ j N, ∀ i ≥ N, f j i ≤ r i)
    (U : (ℕ → ℝ) → ℕ → Set ℝ) (hu : ∀ a i, IsOpen (U a i) ∧ a i ∈ U a i) :
    ∃ (g : I → ℕ → ℝ) (D : I → Set (ℕ → ℝ)) (L : I → (ℕ → ℝ) → ℕ → ℝ),
      (∀ j i, 0 < g j i) ∧
      (∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ j N, ∀ i ≥ N, g j i ≤ r i) ∧
      (∀ x, ∃ j, x ∈ D j) ∧
      (∀ j, ∀ x ∈ D j, ∃ N, ∀ i ≥ N, x i ∈ U (L j x) i) ∧
      ∀ j, ∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ g j i) →
        (x ∈ D j ↔ y ∈ D j) ∧ L j x = L j y := by
  classical
  let g (j : I) (i : ℕ) := f j i / ((i:ℝ)+1)
  have pos (j i) : 0 < g j i := div_pos (pf j i) (by positivity)
  let E (j : I) (x y : ℕ → ℝ) := ∃ c N : ℕ, ∀ i ≥ N, |y i - x i| ≤ (c:ℝ)*g j i
  let S (j : I) (x : ℕ → ℝ) := {a : ℕ → ℝ | ∀ y, E j x y → ∃ N, ∀ i ≥ N, y i ∈ U a i}
  let D (j : I) := {x | (S j x).Nonempty}
  let pick (s : Set (ℕ → ℝ)) := Classical.epsilon fun a => a ∈ s
  have changeBase (j : I) (x y z : ℕ → ℝ)
      (h : ∃ N, ∀ i ≥ N, |y i - x i| ≤ g j i) (e : E j y z) : E j x z := by
    obtain ⟨N,hN⟩ := h
    obtain ⟨c,M,hM⟩ := e
    refine ⟨c+1,max N M,fun i l => ?_⟩
    push_cast
    linarith only [abs_sub_le (z i) (y i) (x i),hM i (by omega),hN i (by omega)]
  refine ⟨g,D,fun j x => pick (S j x),pos,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨j,N,h⟩ := cof r hr
    exact ⟨j,N,fun i l => (div_le_self (pf j i).le (by simp)).trans (h i l)⟩
  · intro x
    choose r pr sub using fun i => Metric.isOpen_iff.mp (hu x i).1 (x i) (hu x i).2
    obtain ⟨j,N,hN⟩ := cof (fun i => r i/2) (fun i => half_pos (pr i))
    refine ⟨j,x,?_⟩
    rintro y ⟨c,M,hM⟩
    refine ⟨max c (max N M),fun i l => sub i ?_⟩
    rw [Metric.mem_ball,Real.dist_eq]
    have hci : (c:ℝ) ≤ i := Nat.cast_le.mpr (by omega)
    calc
      _ ≤ (c:ℝ)*g j i := hM i (by omega)
      _ ≤ ((i:ℝ)+1)*g j i := mul_le_mul_of_nonneg_right (by linarith) (pos j i).le
      _ = f j i := mul_div_cancel₀ _ (by positivity)
      _ < r i := (hN i (by omega)).trans_lt (half_lt_self (pr i))
  · intro j x hx
    have h : pick (S j x) ∈ S j x := Classical.epsilon_spec (p:=fun a => a ∈ S j x) hx
    exact h x ⟨1,0,fun i _ => by simpa using (pos j i).le⟩
  · intro j x y h
    have e : S j x = S j y := by
      have h' : ∃ N, ∀ i ≥ N, |x i-y i| ≤ g j i := by
        obtain ⟨N,hN⟩ := h
        exact ⟨N,fun i l => by rw [abs_sub_comm];exact hN i l⟩
      exact Set.ext fun a => ⟨fun hx z hz => hx z (changeBase j x y z h hz),
        fun hy z hz => hy z (changeBase j y x z h' hz)⟩
    exact ⟨show (S j x).Nonempty ↔ (S j y).Nonempty by rw [e],congrArg pick e⟩

/-- Increasing unions of gauge-invariant sets covering the whole
space. No proper initial segment can index a coinitial family. -/
def H1 : Prop :=
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (M : I → Set (ℕ → ℝ)) (g : I → ℕ → ℝ),
    (∀ a i, 0 < g a i) ∧ (∀ x y, ∃ a, x ∈ M a ∧ y ∈ M a) ∧ (∀ a, (fun _ => 0) ∈ M a) ∧
    (∀ a b, a < b → M a ⊆ M b ∧ ∀ r ∈ M a, (fun i => min (r i) (g a i)) ∈ M b) ∧
    ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, ∀ r ∈ M a, ∀ k : ℕ,
      (∀ N, ∃ i ≥ N, r i < (k : ℝ) * |x i - y i|) → ∀ N, ∃ i ≥ N, r i + g a i < (k : ℝ) * |x i - y i|) →
  ∀ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J)
    (g : J → ℕ → ℝ) (D : J → Set (ℕ → ℝ)),
    (∀ j i, 0 < g j i) → (∀ j, ∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ g j i) →
      (x ∈ D j ↔ y ∈ D j)) →
    (¬ ∃ S : Set J, S.Countable ∧ ∀ j, ∃ k ∈ S, j ≤ k) →
    (∃ j : J, ¬ ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ k ≤ j, ∃ N, ∀ i ≥ N, r i ≤ g k i) →
    (∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ j N, ∀ i ≥ N, g j i ≤ r i) →
    (∀ j : J, ¬ (∃ f : (Iio j) → ℕ → ℝ, (∀ k i, 0 < f k i) ∧
      ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ k N, ∀ i ≥ N, f k i ≤ r i)) →
    (∀ x, ∃ j, x ∈ D j) →
    let P := fun S : Set (ℕ → ℝ) => ∀ x ∈ S, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ r i) → y ∈ S
    ∃ T : J → Set (ℕ → ℝ), (∀ j, P (T j)) ∧
      (∀ x, {j | x ∈ T j}.Countable) ∧
      (∀ j, ∀ x ∈ T j, ∃ k ≤ j, x ∈ D k) ∧
      ∀ j, ∀ x ∈ D j, ∃ k, x ∈ T k

/-- The smaller orders. The increasing cover only needs to be
refined on its own union. It has size above aleph-one and cannot
index a coinitial family. -/
def H2 : Prop :=
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (g : I → ℕ → ℝ),
    (∀ a n, 0 < g a n) ∧
    (∀ a b, a < b → ∃ N, ∀ i ≥ N, g b i ≤ g a i) ∧
    ∀ f : ℕ → ℝ, (∀ i, 0 < f i) → ∃ a N, ∀ i ≥ N, g a i ≤ f i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (e : I → ℕ → ℝ),
    Function.Surjective e ∧ ∀ a : I, ∀ u : {b : I // b < a} → ℕ → ℕ,
      ∃ v : ℕ → ℕ, ∀ b N, ∃ i ≥ N, u b i < v i) →
  ¬ (∃ (I : Type) (_ : LinearOrder I) (_ : WellFoundedLT I) (M : I → Set (ℕ → ℝ)) (g : I → ℕ → ℝ),
    (∀ a i, 0 < g a i) ∧ (∀ x y, ∃ a, x ∈ M a ∧ y ∈ M a) ∧ (∀ a, (fun _ => 0) ∈ M a) ∧
    (∀ a b, a < b → M a ⊆ M b ∧ ∀ r ∈ M a, (fun i => min (r i) (g a i)) ∈ M b) ∧
    ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, ∀ r ∈ M a, ∀ k : ℕ,
      (∀ N, ∃ i ≥ N, r i < (k : ℝ) * |x i - y i|) → ∀ N, ∃ i ≥ N, r i + g a i < (k : ℝ) * |x i - y i|) →
  ∀ (J : Type) (_ : LinearOrder J) (_ : WellFoundedLT J)
    (g : J → ℕ → ℝ) (D : J → Set (ℕ → ℝ)),
    (∀ j i, 0 < g j i) → (∀ j, ∀ x y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ g j i) →
      (x ∈ D j ↔ y ∈ D j)) →
    (¬ ∃ S : Set J, S.Countable ∧ ∀ j, ∃ k ∈ S, j ≤ k) →
    (∃ j : J, ¬ ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ k ≤ j, ∃ N, ∀ i ≥ N, r i ≤ g k i) →
    Order.succ Cardinal.aleph0 < Cardinal.mk J →
    ¬ (∃ f : J → ℕ → ℝ, (∀ j i, 0 < f j i) ∧
      ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ j N, ∀ i ≥ N, f j i ≤ r i) →
    let P := fun S : Set (ℕ → ℝ) => ∀ x ∈ S, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ r i) → y ∈ S
    ∃ T : J → Set (ℕ → ℝ), (∀ j, P (T j)) ∧
      (∀ x, {j | x ∈ T j}.Countable) ∧
      (∀ j, ∀ x ∈ T j, ∃ k ≤ j, x ∈ D k) ∧
      ∀ j, ∀ x ∈ D j, ∃ k, x ∈ T k

theorem main : H1 → H2 → OMA.R_mo_308823_R2.H1 := by
  classical
  intro h₁ h₂ sc so ch U hu
  obtain ⟨I,lo,wf,f,pf,cof,small⟩ := least_family
  obtain ⟨g,D,L,pg,cg,cov,fit,st⟩ := cells f pf cof U hu
  let P := fun S : Set (ℕ → ℝ) => ∀ x ∈ S, ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
    ∀ y : ℕ → ℝ, (∃ N, ∀ i ≥ N, |y i - x i| ≤ r i) → y ∈ S
  have refineCover : ∃ W : I → Set (ℕ → ℝ), (∀ i, P (W i) ∧ W i ⊆ D i) ∧
      (∀ x, {i | x ∈ W i}.Countable) ∧
      ∀ j, ∀ x ∈ D j, ∃ i, x ∈ W i := by
    apply descend I g D P rfl pg (fun j x y h => (st j x y h).1)
    intro J lo' wf' e inc ran co bd
    have inv (j : J) (x y : ℕ → ℝ) (h : ∃ N, ∀ i ≥ N, |y i-x i| ≤ g (e j) i) :
        x ∈ D (e j) ↔ y ∈ D (e j) := (st _ _ _ h).1
    rcases ran with onto | cut
    · apply h₁ sc so ch J lo' wf' (fun j => g (e j)) (fun j => D (e j))
        (fun j => pg (e j)) inv co bd
      · intro r pr
        obtain ⟨i,N,h⟩ := cg r pr
        obtain ⟨j,rfl⟩ := onto i
        exact ⟨j,N,h⟩
      · intro j
        exact small (Iio j) (fun k => e k.val) (inc.injective.comp Subtype.val_injective)
          ⟨e j,fun k => inc k.property⟩
      · intro x
        obtain ⟨i,hi⟩ := cov x
        obtain ⟨j,rfl⟩ := onto i
        exact ⟨j,hi⟩
    · rcases lt_or_ge (Order.succ Cardinal.aleph0) (Cardinal.mk J) with big | sm
      · exact h₂ sc so ch J lo' wf' (fun j => g (e j)) (fun j => D (e j))
          (fun j => pg (e j)) inv co bd big (small J e inc.injective cut)
      · exact small_tower J (fun j => g (e j)) (fun j => D (e j)) P rfl
          (fun j => pg (e j)) inv sm
  obtain ⟨W,hw,cw,aw⟩ := refineCover
  refine ⟨fun x => (fun i => L i x) '' {i | x ∈ W i},?_,?_,?_⟩
  · intro x
    obtain ⟨j,hj⟩ := cov x
    obtain ⟨i,hi⟩ := aw j x hj
    exact ⟨⟨L i x,i,hi,rfl⟩,(cw x).image _⟩
  · rintro x _ ⟨i,hi,rfl⟩
    exact fit i x ((hw i).2 hi)
  · rintro x _ ⟨i,hi,rfl⟩
    obtain ⟨r,pr,near⟩ := (hw i).1 x hi
    refine ⟨fun n => Metric.ball (x n) (min (g i n) (r n)),fun n =>
      ⟨Metric.isOpen_ball,Metric.mem_ball_self (lt_min (pg i n) (pr n))⟩,?_⟩
    rintro y ⟨N,hN⟩
    have h (n : ℕ) (l : N ≤ n) : |y n-x n| ≤ min (g i n) (r n) := by
      rw [← Real.dist_eq]
      exact (Metric.mem_ball.mp (hN n l)).le
    exact ⟨i,near y ⟨N,fun n l => (h n l).trans (min_le_right _ _)⟩,
      (st i x y ⟨N,fun n l => (h n l).trans (min_le_left _ _)⟩).2.symm⟩

/-- The whole-space tower assertion is necessary for the assigned step. -/
theorem whole_of_labels (h : OMA.R_mo_308823_R2.H1) : H1 := by
  classical
  intro sc so ch J lo wf g D pg inv _ _ _ _ cov
  choose j hj using cov
  let U (x : ℕ → ℝ) (i : ℕ) := Metric.ball (x i) (g (j x) i)
  obtain ⟨A,ca,fit,near⟩ := h sc so ch U (fun x i =>
    ⟨Metric.isOpen_ball,Metric.mem_ball_self (pg _ _)⟩)
  let T (k : J) := {x | k ∈ j '' (A x)}
  refine ⟨T,?_,fun x => (ca x).2.image _,?_,?_⟩
  · rintro k x ⟨a,ha,rfl⟩
    obtain ⟨V,hV,hs⟩ := near x a ha
    choose r pr sub using fun i => Metric.isOpen_iff.mp (hV i).1 (x i) (hV i).2
    refine ⟨fun i => r i/2,fun i => half_pos (pr i),?_⟩
    rintro y ⟨N,hN⟩
    refine ⟨a,hs y ⟨N,fun i l => sub i ?_⟩,rfl⟩
    rw [Metric.mem_ball,Real.dist_eq]
    exact (hN i l).trans_lt (half_lt_self (pr i))
  · rintro k x ⟨a,ha,rfl⟩
    obtain ⟨N,hN⟩ := fit x a ha
    refine ⟨j a,le_rfl,(inv _ a x ⟨N,fun i l => ?_⟩).mp (hj a)⟩
    rw [← Real.dist_eq]
    exact (Metric.mem_ball.mp (hN i l)).le
  · intro k x _
    obtain ⟨a,ha⟩ := (ca x).1
    exact ⟨j a,a,ha,rfl⟩

/-- If a coinitial family of size at most aleph-two exists, only
the whole-space tower remains, and the reduction is reversible. -/
theorem at_most_aleph_two (small : ∃ (J : Type),
    Cardinal.mk J ≤ Order.succ (Order.succ Cardinal.aleph0) ∧
    ∃ f : J → ℕ → ℝ, (∀ j i, 0 < f j i) ∧
      ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → ∃ j N, ∀ i ≥ N, f j i ≤ r i) :
    OMA.R_mo_308823_R2.H1 ↔ H1 := by
  classical
  refine ⟨whole_of_labels, fun h => main h ?_⟩
  intro _ _ _ I _ _ _ _ _ _ _ _ big no
  exfalso
  obtain ⟨J,size,f,pf,cof⟩ := small
  have inst : Nonempty J := by
    obtain ⟨j,_⟩ := cof (fun _ => 1) (by intro;norm_num)
    exact ⟨j⟩
  have le : Cardinal.mk J ≤ Cardinal.mk I := size.trans (Order.succ_le_of_lt big)
  obtain ⟨e⟩ := (Cardinal.le_def J I).mp le
  refine no ⟨fun i => f (Function.invFun e i),fun i => pf _,?_⟩
  intro r pr
  obtain ⟨j,N,hj⟩ := cof r pr
  refine ⟨e j,N,?_⟩
  dsimp only
  rw [Function.leftInverse_invFun e.injective j]
  exact hj

end OMA.R_mo_308823_R2_H1_R1
