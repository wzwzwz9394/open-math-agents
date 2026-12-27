import OMAStatements.S_arxiv_2005_04526

/-!
Monadic definability of finite frame matroids.
The structural criterion is proved by splitting at separations of order one.
For three-connected pieces we recover the vertex stars with a bounded number
of set parameters. A final independence test certifies the guessed extension.
-/

namespace FM
open Set Matroid

variable {α β : Type}

def joints (α β : Type) : Set (α ⊕ β) := range Sum.inr

def extSet (X : Set α) (U : Set β) : Set (α ⊕ β) :=
  Sum.inl '' X ∪ Sum.inr '' U

structure Rep (M : Matroid α) (β : Type) where
  N : Matroid (α ⊕ β)
  ground : N.E = extSet M.E univ
  indep : ∀ X : Set α, M.Indep X ↔ N.Indep (Sum.inl '' X)
  base : N.IsBase (joints α β)
  small : ∀ x ∈ N.E, ∃ S : Finset (α ⊕ β), (S : Set (α ⊕ β)) ⊆ joints α β ∧
    S.card ≤ 2 ∧ x ∈ N.closure S

variable {M : Matroid α}
def Rep.supp (R : Rep M β) (e : α) : Set β :=
  {v | Sum.inr v ∈ R.N.fundCircuit (Sum.inl e) (joints α β)}

def Rep.star (R : Rep M β) (v : β) : Set α :=
  {e | v ∈ R.supp e}

def Marked (M : Matroid α) (L : Set α) : Prop :=
  L ⊆ M.E ∧ ∃ (β : Type) (_ : Fintype β) (R : Rep M β),
    ∀ e ∈ L, ∃ v, R.supp e = {v}

def Graphic (M : Matroid α) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (R : Rep M β),
    ∀ v : β, Sum.inr v ∉ R.N.closure (Sum.inl '' M.E)

end FM

namespace FM
open Set Matroid
variable {α β : Type} {X Y : Set α} {U V : Set β}

@[simp] theorem left_mem_extSet {e : α} :
    Sum.inl e ∈ extSet X U ↔ e ∈ X := by simp [extSet]

@[simp] theorem right_mem_extSet {v : β} :
    Sum.inr v ∈ extSet X U ↔ v ∈ U := by simp [extSet]

@[simp] theorem left_not_joint (e : α) : Sum.inl e ∉ joints α β := by simp [joints]

@[simp] theorem right_joint (v : β) : Sum.inr v ∈ joints α β := ⟨_,rfl⟩

@[simp] theorem extSet_empty_right (X : Set α) :
    extSet X (∅ : Set β) = Sum.inl '' X := by simp [extSet]

@[simp] theorem extSet_empty_left (U : Set β) :
    extSet (∅ : Set α) U = Sum.inr '' U := by simp [extSet]

@[simp] theorem right_univ : Sum.inr '' (univ : Set β) = joints α β := image_univ

theorem extSet_pre (Z : Set (α ⊕ β)) :
    extSet (Sum.inl ⁻¹' Z) (Sum.inr ⁻¹' Z) = Z := by
  ext x
  cases x <;> simp

@[simp] theorem extSet_subset :
    extSet X U ⊆ extSet Y V ↔ X ⊆ Y ∧ U ⊆ V := by
  constructor
  · exact fun h => ⟨fun _ he => left_mem_extSet.mp (h (left_mem_extSet.mpr he)),
      fun _ hv => right_mem_extSet.mp (h (right_mem_extSet.mpr hv))⟩
  · rintro ⟨h,k⟩
    exact union_subset_union (image_mono h) (image_mono k)

theorem extSet_union (X Y : Set α) (U V : Set β) :
    extSet (X ∪ Y) (U ∪ V) = extSet X U ∪ extSet Y V := by
  ext x
  cases x <;> simp

theorem extSet_sdiff (X Y : Set α) (U V : Set β) :
    extSet (X \ Y) (U \ V) = extSet X U \ extSet Y V := by
  ext x
  cases x <;> simp

@[simp] theorem extSet_diff_joints (X : Set α) (U : Set β) :
    extSet X U \ joints α β = Sum.inl '' X := by
  ext x
  cases x <;> simp

@[simp] theorem extSet_inter_joints (X : Set α) (U : Set β) :
    extSet X U ∩ joints α β = Sum.inr '' U := by
  ext x
  cases x <;> simp

theorem right_image_subset {U V : Set β} :
    (Sum.inr '' U : Set (α ⊕ β)) ⊆ Sum.inr '' V ↔ U ⊆ V :=
  image_subset_image_iff Sum.inr_injective

theorem left_image_subset {X Y : Set α} :
    (Sum.inl '' X : Set (α ⊕ β)) ⊆ Sum.inl '' Y ↔ X ⊆ Y :=
  image_subset_image_iff Sum.inl_injective

namespace Rep
variable {M : Matroid α} (R : Rep M β)
@[simp] theorem left_ground {e : α} : Sum.inl e ∈ R.N.E ↔ e ∈ M.E := by
  rw [R.ground, left_mem_extSet]

@[simp] theorem right_ground (v : β) : Sum.inr v ∈ R.N.E := by simp [R.ground]

theorem incl_ground {X : Set α} (h : X ⊆ M.E) : Sum.inl '' X ⊆ R.N.E :=
  image_subset_iff.mpr fun _ he => R.left_ground.mpr (h he)

theorem vert_ground (U : Set β) : Sum.inr '' U ⊆ R.N.E :=
  image_subset_iff.mpr fun v _ => R.right_ground v

theorem vert_indep (U : Set β) : R.N.Indep (Sum.inr '' U) :=
  R.base.indep.subset (image_subset_range _ _)

theorem joint_closure {v : β} {U : Set β} :
    Sum.inr v ∈ R.N.closure (Sum.inr '' U) ↔ v ∈ U := by
  have h := R.base.indep.closure_inter_eq_self_of_subset
    (show Sum.inr '' U ⊆ joints α β from image_subset_range _ _)
  have t := Set.ext_iff.mp h (Sum.inr v)
  simpa using t
end Rep
end FM

namespace FM.Rep
open Set Matroid
variable {α β : Type} {M : Matroid α} (R : Rep M β) {e : α} {v : β} {U : Set β}

theorem mem_star : e ∈ R.star v ↔ v ∈ R.supp e := Iff.rfl

theorem supp_cocircuit : v ∈ R.supp e ↔ Sum.inl e ∈ R.N.fundCocircuit (Sum.inr v) (joints α β) :=
  R.base.mem_fundCocircuit_iff_mem_fundCircuit.symm

theorem supp_out (he : e ∉ M.E) : R.supp e = ∅ := by
  have hh := mt R.left_ground.mp he
  ext v
  simp [supp,R.N.fundCircuit_eq_of_notMem_ground hh]

theorem star_subset (v : β) : R.star v ⊆ M.E := by
  intro x hx
  by_contra h
  rw [mem_star,R.supp_out h] at hx
  exact hx

theorem supp_sub {S : Set (α ⊕ β)} (hs : S ⊆ joints α β)
    (hc : Sum.inl e ∈ R.N.closure S) : Sum.inr '' R.supp e ⊆ S := by
  have hx : Sum.inl e ∈ R.N.closure (joints α β) := R.N.closure_mono hs hc
  rintro _ ⟨v,hv,rfl⟩
  change Sum.inr v ∈ R.N.fundCircuit (Sum.inl e) (joints α β) at hv
  rw [fundCircuit_eq_sInter hx] at hv
  rcases hv with he|hv
  · cases he
  exact mem_sInter.mp hv S ⟨hs,hc⟩

theorem supp_span (he : e ∈ M.E) : Sum.inl e ∈ R.N.closure (Sum.inr '' R.supp e) := by
  have hc := R.base.indep.fundCircuit_isCircuit (e := Sum.inl e)
    (by rw [R.base.closure_eq]; exact R.left_ground.mpr he) (left_not_joint e)
  have hm := hc.mem_closure_sdiff_singleton_of_mem (R.N.mem_fundCircuit (Sum.inl e) (joints α β))
  rw [R.N.fundCircuit_sdiff_eq_inter (left_not_joint e)] at hm
  refine R.N.closure_mono ?_ hm
  rintro z ⟨hz,⟨v,rfl⟩⟩
  exact ⟨v,hz,rfl⟩

theorem supp_closure (he : e ∈ M.E) :
    Sum.inl e ∈ R.N.closure (Sum.inr '' U) ↔ R.supp e ⊆ U :=
  ⟨fun h => right_image_subset.mp (R.supp_sub (image_subset_range _ _) h),
   fun h => R.N.closure_mono (image_mono h) (R.supp_span he)⟩

theorem supp_ncard (e : α) : (R.supp e).ncard ≤ 2 := by
  by_cases he : e ∈ M.E
  · obtain ⟨S,hs,hc,hm⟩ := R.small _ (R.left_ground.mpr he)
    rw [← ncard_image_of_injective _ (Sum.inr_injective (α := α))]
    exact (ncard_le_ncard (R.supp_sub hs hm) S.finite_toSet).trans (by simpa)
  simp [R.supp_out he]

theorem supp_finite (e : α) : (R.supp e).Finite := by
  by_cases he : e ∈ M.E
  · obtain ⟨S,hs,_,hm⟩ := R.small _ (R.left_ground.mpr he)
    exact (S.finite_toSet.subset (R.supp_sub hs hm)).of_finite_image Sum.inr_injective.injOn
  simp [R.supp_out he]

theorem cocircuit_eq (v : β) :
    R.N.fundCocircuit (Sum.inr v) (joints α β) = extSet (R.star v) {v} := by
  ext z
  cases z with
  | inl x => rw [left_mem_extSet,mem_star,supp_cocircuit]
  | inr y =>
    have h := Set.ext_iff.mp (R.N.fundCocircuit_inter_eq (right_joint (α := α) v)) (Sum.inr y)
    simpa using h

theorem star_closure (he : e ∈ M.E) :
    e ∈ R.star v ↔ Sum.inl e ∉ R.N.closure (Sum.inr '' ({v}ᶜ : Set β)) := by
  rw [mem_star, R.supp_closure he]
  simp [subset_compl_singleton_iff]

end FM.Rep

namespace FM
open Set Matroid
variable {α β : Type}

def Small (N : Matroid β) (B : Set β) :=
  ∀ e ∈ N.E, ∃ S : Finset β, (S : Set β) ⊆ B ∧ S.card ≤ 2 ∧ e ∈ N.closure S

theorem small_comap {N : Matroid β} {B : Set β} (h : Small N B)
    {f : α → β} {C : Set α} (hf : f '' C = B) : Small (N.comap f) C := by
  classical
  intro x hx
  obtain ⟨S,hS,hc,hm⟩ := h (f x) hx
  rw [← hf] at hS
  have H (y : S) : ∃ z ∈ C, f z = y.val := hS y.property
  choose g hg hg' using H
  refine ⟨Finset.univ.image g, ?_, ?_, ?_⟩
  · simp only [Finset.coe_image,Finset.coe_univ]
    exact image_subset_iff.mpr fun y _ => hg y
  · exact Finset.card_image_le.trans (by simpa)
  · rw [comap_closure_eq,mem_preimage]
    refine N.closure_mono ?_ hm
    intro y hy
    exact ⟨g ⟨y,hy⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hg' _⟩

theorem base_comap {N : Matroid β} {B : Set β} (h : N.IsBase B)
    {f : α → β} {C : Set α} (hf : f '' C = B) (hi : InjOn f C) :
    (N.comap f).IsBase C := by
  have hI : (N.comap f).Indep C := comap_indep_iff.mpr ⟨hf.symm ▸ h.indep,hi⟩
  apply hI.isBase_of_ground_subset_closure
  rw [comap_closure_eq,hf,h.closure_eq,comap_ground_eq]

def ByFin (M : Matroid α) : Prop :=
  ∃ (m : ℕ) (N : Matroid (Fin m)) (embed : α ↪ Fin m) (B : Set (Fin m)),
    range embed ⊆ N.E ∧
    (∀ X : Set α, M.Indep X ↔ N.Indep (embed '' X)) ∧
    N.IsBase B ∧ Small N B

theorem byFin_iff_marked [Fintype α] (M : Matroid α) (hM : M.E = univ) :
    ByFin M ↔ Marked M ∅ := by
  classical
  constructor
  · rintro ⟨m,N,e,B,he,hi,hb,hs⟩
    let f : α ⊕ B → Fin m := Sum.elim e Subtype.val
    have hf : f '' joints α B = B := by
      rw [joints, ← range_comp]
      exact Subtype.range_coe
    have hinj : InjOn f (joints α B) := by
      rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ h
      exact congrArg Sum.inr (Subtype.ext h)
    have hG : (N.comap f).E = extSet M.E univ := by
      ext x
      cases x with
      | inl a =>
        rw [left_mem_extSet,hM,iff_true_intro (mem_univ _)]
        exact iff_true_intro (he ⟨a,rfl⟩)
      | inr b =>
        rw [right_mem_extSet,iff_true_intro (mem_univ _)]
        exact iff_true_intro (hb.subset_ground b.property)
    have hI (X : Set α) : M.Indep X ↔ (N.comap f).Indep (Sum.inl '' X) := by
      rw [hi,comap_indep_iff,image_image]
      refine (and_iff_left ?_).symm
      rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ h
      exact congrArg Sum.inl (e.injective h)
    exact ⟨empty_subset _,B,inferInstance,⟨N.comap f,hG,hI,
      base_comap hb hf hinj,small_comap hs hf⟩,by simp⟩
  · rintro ⟨_,β,inst,R,_⟩
    let p := Fintype.equivFin (α ⊕ β)
    let f := Sum.inl_injective (α := α) (β := β)
    let g : α ↪ Fin (Fintype.card (α ⊕ β)) := ⟨p ∘ Sum.inl, p.injective.comp f⟩
    have hh : p.symm '' (p '' joints α β) = joints α β := by simp
    refine ⟨_,R.N.comap p.symm,g,p '' joints α β,?_,?_,
      base_comap R.base hh p.symm.injective.injOn,small_comap R.small hh⟩
    · rintro _ ⟨a,rfl⟩
      change p.symm (p (Sum.inl a)) ∈ R.N.E
      simp [hM]
    · intro X
      rw [R.indep,comap_indep_iff,and_iff_left p.symm.injective.injOn,image_image]
      simp [g]
end FM

namespace FM
open Set Matroid
variable {α β γ : Type} {M : Matroid α}

/-- A presentation may use basis points as elements. They will be copied disjointly. -/
structure Presentation (M : Matroid α) (N : Matroid γ) (g : α → γ) (j : β → γ) : Prop where
  base : N.IsBase (range j)
  inj : Function.Injective j
  incl : MapsTo g M.E N.E
  indep : ∀ A ⊆ M.E, M.Indep A ↔ N.Indep (g '' A) ∧ InjOn g A
  small : ∀ e ∈ M.E, ∃ U : Set β, U.ncard ≤ 2 ∧ g e ∈ N.closure (j '' U)

variable {N : Matroid γ} {g : α → γ} {j : β → γ}

theorem Presentation.rep [Fintype β] (h : Presentation M N g j) :
    ∃ R : Rep M β, (∀ e ∈ M.E, ∀ U, R.supp e ⊆ U ↔ g e ∈ N.closure (j '' U)) ∧
      (∀ v, Sum.inr v ∈ R.N.closure (Sum.inl '' M.E) ↔ j v ∈ N.closure (g '' M.E)) := by
  classical
  let f : α ⊕ β → γ := Sum.elim g j
  let G := extSet M.E (univ : Set β)
  let Q := N.comap f ↾ G
  have hs : G ⊆ (N.comap f).E := by
    rintro _ (⟨e,he,rfl⟩|⟨v,_,rfl⟩)
    · exact h.incl he
    exact h.base.subset_ground ⟨v,rfl⟩
  have hj : joints α β ⊆ G := by rintro _ ⟨v,rfl⟩; simp [G]
  have hf : f '' joints α β = range j := by rw [joints,← range_comp]; rfl
  have hb : (N.comap f).IsBase (joints α β) := by
    apply base_comap h.base hf
    rintro _ ⟨v,rfl⟩ _ ⟨w,rfl⟩ he
    exact congrArg Sum.inr (h.inj he)
  have hh : Q.IsBase (joints α β) := by
    apply (show Q.Indep (joints α β) from ⟨hb.indep,hj⟩).isBase_of_ground_subset_closure
    change G ⊆ (N.comap f ↾ G).closure (joints α β)
    rw [restrict_closure_eq _ hj hs,hb.closure_eq]
    exact subset_inter hs Subset.rfl
  have hi (A : Set α) : M.Indep A ↔ Q.Indep (Sum.inl '' A) := by
    have hl : Sum.inl '' A ⊆ G ↔ A ⊆ M.E := by simp [G,subset_def]
    unfold Q
    rw [restrict_indep_iff,hl,comap_indep_iff,image_image]
    by_cases ha : A ⊆ M.E
    · rw [and_iff_left ha,h.indep A ha]
      refine and_congr Iff.rfl ⟨?_,?_⟩
      · rintro t _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
        exact congrArg Sum.inl (t hx hy he)
      intro t x hx y hy he
      exact Sum.inl.inj (t (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) he)
    exact iff_of_false (fun t => ha t.subset_ground) (fun t => ha t.2)
  have hu (U : Set β) : Sum.inr '' U ⊆ G := (image_subset_range _ _).trans hj
  have hm (e : α) (he : e ∈ M.E) (U : Set β) :
      Sum.inl e ∈ Q.closure (Sum.inr '' U) ↔ g e ∈ N.closure (j '' U) := by
    unfold Q
    rw [restrict_closure_eq _ (hu U) hs,mem_inter_iff,and_iff_left (left_mem_extSet.mpr he),
      comap_closure_eq,mem_preimage,image_image]
    rfl
  have hsm : Small Q (joints α β) := by
    rintro _ (⟨e,he,rfl⟩|⟨v,_,rfl⟩)
    · obtain ⟨U,hc,ht⟩ := h.small e he
      let T := (Sum.inr '' U : Set (α ⊕ β))
      refine ⟨(Set.toFinite T).toFinset,by rw [Set.Finite.coe_toFinset]; exact (image_subset_range (f := (Sum.inr : β → α ⊕ β)) (s := U)),?_,?_⟩
      · rw [← Set.ncard_eq_toFinset_card T (Set.toFinite T),show T = _ from (rfl : T = Sum.inr '' U),ncard_image_of_injective _ Sum.inr_injective]
        exact hc
      simpa [T] using (hm e he U).mpr ht
    refine ⟨{Sum.inr v},by simp,by simp,?_⟩
    rw [Finset.coe_singleton]
    exact Q.subset_closure _ (singleton_subset_iff.mpr (hj (right_joint v))) (mem_singleton _)
  let R : Rep M β := ⟨Q,rfl,hi,hh,hsm⟩
  refine ⟨R,fun e he U => (R.supp_closure he).symm.trans (hm e he U),?_⟩
  intro v
  change Sum.inr v ∈ Q.closure (Sum.inl '' M.E) ↔ _
  unfold Q
  have hG : Sum.inl '' M.E ⊆ G := subset_union_left
  rw [restrict_closure_eq _ hG hs,mem_inter_iff,
      and_iff_left (hj (right_joint v)),comap_closure_eq,mem_preimage,image_image]
  rfl

end FM

namespace FM
open Set Matroid

variable {α : Type} [Fintype α] {M : Matroid α} {X Y Z : Set α}

/-- Natural-valued rank on the finite ground type. -/
noncomputable def rk (M : Matroid α) (X : Set α) : ℕ := (M.eRk X).toNat

/-- Separation order within the ground, with value zero on either trivial side. -/
noncomputable def sep (M : Matroid α) (X : Set α) : ℕ :=
  rk M X + rk M (M.E \ X) - rk M M.E

def Conn (M : Matroid α) : Prop :=
  ∀ X ⊆ M.E, X.Nonempty → (M.E \ X).Nonempty → 1 ≤ sep M X

/-- With this convention small connected matroids are included. -/
def Three (M : Matroid α) : Prop :=
  Conn M ∧ ∀ X ⊆ M.E, 2 ≤ X.ncard → 2 ≤ (M.E \ X).ncard → 2 ≤ sep M X

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M : Matroid α} {X Y Z : Set α} {e : α}

lemma rk_fin (M : Matroid α) (X : Set α) : M.eRk X ≠ ⊤ :=
  eRk_ne_top_iff.mpr (M.isRkFinite_of_finite (Set.toFinite X))

lemma coe_rk (M : Matroid α) (X : Set α) : (rk M X : ℕ∞) = M.eRk X :=
  ENat.natCast_toNat (rk_fin M X)

lemma rk_le_card (M : Matroid α) (X : Set α) : rk M X ≤ X.ncard :=
  ENat.toNat_le_toNat (M.eRk_le_encard X) (Set.toFinite X).encard_lt_top.ne

lemma rk_mono (M : Matroid α) (h : X ⊆ Y) : rk M X ≤ rk M Y :=
  ENat.toNat_le_toNat (M.eRk_mono h) (rk_fin M Y)

lemma rk_submod (M : Matroid α) (X Y : Set α) :
    rk M (X ∩ Y) + rk M (X ∪ Y) ≤ rk M X + rk M Y := by
  have ht := M.eRk_inter_add_eRk_union_le X Y
  simp only [← coe_rk] at ht
  exact_mod_cast ht

lemma rk_union_le (M : Matroid α) (X Y : Set α) :
    rk M (X ∪ Y) ≤ rk M X + rk M Y := (Nat.le_add_left _ _).trans (rk_submod M X Y)

lemma rk_empty (M : Matroid α) : rk M ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using rk_le_card M ∅)

lemma rk_insert_le (M : Matroid α) (X : Set α) (e : α) :
    rk M (insert e X) ≤ rk M X + 1 := by
  have t := M.eRk_insert_le_add_one e X
  simp only [← coe_rk] at t
  exact_mod_cast t

lemma rk_insert (he : e ∈ M.E \ M.closure X) :
    rk M (insert e X) = rk M X + 1 := by
  have t := eRk_insert_eq_add_one he
  simp only [← coe_rk] at t
  exact_mod_cast t

lemma rk_indep : M.Indep X ↔ rk M X = X.ncard := by
  rw [indep_iff_eRk_eq_encard,← coe_rk]
  have t : (X.ncard : ℕ∞) = X.encard := ENat.natCast_toNat (Set.toFinite X).encard_lt_top.ne
  rw [← t]
  norm_cast

omit [Fintype α] in
lemma rk_basis (h : M.IsBasis X Y) : rk M Y = X.ncard := by
  rw [rk,← h.encard_eq_eRk,ncard_def]

omit [Fintype α] in
lemma rk_restrict (M : Matroid α) (h : X ⊆ Y) : rk (M ↾ Y) X = rk M X :=
  congrArg ENat.toNat (M.restrict_eRk_eq h)

omit [Fintype α] in
lemma rk_closure (M : Matroid α) (X : Set α) : rk M (M.closure X) = rk M X :=
  congrArg ENat.toNat (M.eRk_closure_eq X)

omit [Fintype α] in
lemma rk_insert_of_mem (he : e ∈ M.closure X) : rk M (insert e X) = rk M X := by
  have t := M.eRk_insert_closure_eq e X
  rw [insert_eq_of_mem he,M.eRk_closure_eq] at t
  exact congrArg ENat.toNat t.symm

lemma sep_add (M : Matroid α) (h : X ⊆ M.E) :
    sep M X + rk M M.E = rk M X + rk M (M.E \ X) := by
  have t := rk_union_le M X (M.E \ X)
  rw [union_sdiff_cancel h] at t
  exact Nat.sub_add_cancel t

omit [Fintype α] in
lemma sep_compl (M : Matroid α) (h : X ⊆ M.E) : sep M (M.E \ X) = sep M X := by
  rw [sep,sep,sdiff_sdiff_cancel_left h,add_comm]

lemma sep_submod (M : Matroid α) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    sep M (X ∩ Y) + sep M (X ∪ Y) ≤ sep M X + sep M Y := by
  have t := rk_submod M (M.E \ X) (M.E \ Y)
  rw [show (M.E \ X) ∩ (M.E \ Y) = M.E \ (X ∪ Y) by grind,
      show (M.E \ X) ∪ (M.E \ Y) = M.E \ (X ∩ Y) by grind] at t
  have a := sep_add M hX
  have b := sep_add M hY
  have c := sep_add M (inter_subset_left.trans hX : X ∩ Y ⊆ M.E)
  have d := sep_add M (union_subset hX hY)
  have e := rk_submod M X Y
  omega

lemma sep_posimod (M : Matroid α) (hX : X ⊆ M.E) (hY : Y ⊆ M.E) :
    sep M (X \ Y) + sep M (Y \ X) ≤ sep M X + sep M Y := by
  have t := sep_submod M hX (sdiff_subset : M.E \ Y ⊆ M.E)
  rw [sep_compl M hY, ← sep_compl M (union_subset hX sdiff_subset),
      show X ∩ (M.E \ Y) = X \ Y by grind,
      show M.E \ (X ∪ (M.E \ Y)) = Y \ X by grind] at t
  exact t
end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M N : Matroid α} {X Y C : Set α}

lemma ext_rk (h : M.E = N.E) (hr : ∀ A ⊆ M.E, rk M A = rk N A) : M = N := by
  refine Matroid.ext_indep h ?_
  intro A hA
  rw [rk_indep,rk_indep,hr A hA]

lemma rk_contract (hC : C ⊆ M.E) (hX : X ⊆ (M ／ C).E) :
    rk (M ／ C) X + rk M C = rk M (X ∪ C) := by
  obtain ⟨I,hI⟩ := M.exists_isBasis C hC
  have ht : X ⊆ (M ／ I).E := by
    rw [contract_ground] at hX ⊢
    exact hX.trans (sdiff_subset_sdiff_right hI.subset)
  obtain ⟨J,hJ⟩ := (M ／ I).exists_isBasis X ht
  have hud : Disjoint J I :=
    disjoint_sdiff_left.mono_left (hJ.subset.trans ht : J ⊆ M.E \ I)
  have hm : rk (M ／ C) X = rk (M ／ I) X := by
    rw [hI.contract_eq_contract_delete] at hX ⊢
    exact rk_restrict _ hX
  have h := congrArg ENat.toNat (hI.eRk_eq_eRk_union X)
  change rk M (I ∪ X) = rk M (C ∪ X) at h
  rw [union_comm,union_comm C] at h
  rw [hm,rk_basis hJ,rk_basis hI,← h,rk_basis (hI.indep.union_isBasis_union_of_contract_isBasis hJ),
    ncard_union_eq hud]

def Model (N M : Matroid α) (C : Set α) : Prop :=
  C ⊆ M.E ∧ N.E ⊆ M.E \ C ∧ ∀ A ⊆ N.E, rk N A + rk M C = rk M (A ∪ C)

lemma minor_iff_model : N ≤m M ↔ ∃ C, Model N M C := by
  constructor
  · intro hm
    obtain ⟨C,D,hC,_,_,rfl⟩ := hm.exists_eq_contract_delete_disjoint
    refine ⟨C,hC,sdiff_subset,?_⟩
    intro A hA
    rw [show rk (M ／ C ＼ D) A = rk (M ／ C) A from rk_restrict _ hA]
    exact rk_contract hC (hA.trans sdiff_subset)
  · rintro ⟨C,hC,hN,h⟩
    let D := (M.E \ C) \ N.E
    have hE : N.E = (M ／ C ＼ D).E := (sdiff_sdiff_cancel_left hN).symm
    refine ⟨C,D,ext_rk hE ?_⟩
    intro A hA
    have ha : A ⊆ (M ／ C ＼ D).E := hE ▸ hA
    rw [show rk (M ／ C ＼ D) A = rk (M ／ C) A from rk_restrict _ ha]
    exact Nat.add_right_cancel ((h A hA).trans (rk_contract hC (hA.trans hN)).symm)

lemma sep_minor (h : N ≤m M) (hX : X ⊆ M.E) : sep N (X ∩ N.E) ≤ sep M X := by
  obtain ⟨C,hC,hN,hr⟩ := minor_iff_model.mp h
  let Y := M.E \ X
  let A := X ∩ N.E
  let B := N.E \ A
  have hi : A ⊆ N.E := inter_subset_right
  have hs := sep_add N hi
  have ht := sep_add M hX
  change sep N A + _ = _ + rk N B at hs
  change sep M X + _ = _ + rk M Y at ht
  have ha := hr A hi
  have hb := hr B sdiff_subset
  have he := hr N.E Subset.rfl
  have hc := rk_union_le M (X ∩ C) (Y ∩ C)
  rw [show X ∩ C ∪ Y ∩ C = C by unfold Y; grind] at hc
  have hu := rk_submod M X C
  have hv := rk_submod M Y C
  have hw := rk_submod M (X ∪ C) (N.E ∪ C)
  rw [show (X ∪ C) ∩ (N.E ∪ C) = A ∪ C by unfold A; grind] at hw
  have hz := rk_submod M (Y ∪ C) ((X ∪ C) ∪ (N.E ∪ C))
  rw [show (Y ∪ C) ∩ ((X ∪ C) ∪ (N.E ∪ C)) = B ∪ C by unfold B A Y; grind,
      show (Y ∪ C) ∪ ((X ∪ C) ∪ (N.E ∪ C)) = M.E by unfold Y; grind] at hz
  change sep N A ≤ _
  omega

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M N : Matroid α} {X Y A B C D : Set α}

noncomputable def overlap (M : Matroid α) (A B : Set α) : ℕ :=
  rk M A + rk M B - rk M (A ∪ B)

lemma overlap_add (M : Matroid α) (A B : Set α) :
    overlap M A B + rk M (A ∪ B) = rk M A + rk M B :=
  Nat.sub_add_cancel (rk_union_le M A B)

omit [Fintype α] in
lemma overlap_comm (M : Matroid α) (A B : Set α) :
    overlap M A B = overlap M B A := by rw [overlap,overlap,union_comm,add_comm]

lemma overlap_mono_left (M : Matroid α) (h : A ⊆ X) (B : Set α) :
    overlap M A B ≤ overlap M X B := by
  have t := rk_submod M (A ∪ B) X
  rw [show A ∪ B ∪ X = X ∪ B by grind] at t
  have u := rk_mono M (show A ⊆ (A ∪ B) ∩ X by grind)
  unfold overlap
  omega

lemma overlap_mono (M : Matroid α) (h : A ⊆ X) (k : B ⊆ Y) :
    overlap M A B ≤ overlap M X Y := by
  apply (overlap_mono_left M h B).trans
  rw [overlap_comm,overlap_comm M X Y]
  exact overlap_mono_left M k _

lemma overlap_le (M : Matroid α) (A B : Set α) : overlap M A B ≤ rk M A := by
  have t := rk_mono M (subset_union_right : B ⊆ A ∪ B)
  unfold overlap
  omega

lemma overlap_empty (M : Matroid α) (B : Set α) : overlap M ∅ B = 0 := by
  simpa [rk_empty] using overlap_le M ∅ B

omit [Fintype α] in
lemma sep_eq_overlap (M : Matroid α) (h : X ⊆ M.E) :
    sep M X = overlap M X (M.E \ X) := by rw [sep,overlap,union_sdiff_cancel h]

lemma sep_le (M : Matroid α) (h : X ⊆ M.E) : sep M X ≤ rk M X := by
  rw [sep_eq_overlap M h]
  exact overlap_le _ _ _

lemma conn_single (hc : Conn M) {e : α} (h : e ∈ M.E) (hne : (M.E \ {e}).Nonempty) :
    sep M {e} = 1 ∧ rk M {e} = 1 := by
  have ht := singleton_subset_iff.mpr h
  have hu := hc _ ht (singleton_nonempty _) hne
  have hv := sep_le M ht
  have hw := rk_le_card M {e}
  rw [ncard_singleton] at hw
  omega

lemma overlap_insert (M : Matroid α) (A B : Set α) (p : α) :
    overlap M A (insert p B) ≤ overlap M A B + 1 := by
  have hi := rk_insert_le M B p
  have ht := rk_mono M (show A ∪ B ⊆ A ∪ insert p B by grind)
  unfold overlap
  omega

structure Cut (M : Matroid α) (X Y : Set α) : Prop where
  ground : X ∪ Y = M.E
  disj : Disjoint X Y
  one : overlap M X Y = 1

namespace Cut

omit [Fintype α] in
lemma symm (h : Cut M X Y) : Cut M Y X :=
  ⟨by rw [union_comm,h.ground],h.disj.symm,by rw [overlap_comm,h.one]⟩

omit [Fintype α] in
lemma sub (h : Cut M X Y) : X ⊆ M.E := h.ground ▸ subset_union_left

omit [Fintype α] in
lemma diff (h : Cut M X Y) : M.E \ X = Y := by
  have := h.ground
  have := h.disj
  grind

omit [Fintype α] in
lemma sep_eq (h : Cut M X Y) : sep M X = 1 := by
  rw [sep_eq_overlap M h.sub,h.diff,h.one]

omit [Fintype α] in
lemma of_sep (h : X ⊆ M.E) (hs : sep M X = 1) : Cut M X (M.E \ X) :=
  ⟨union_sdiff_cancel h,disjoint_sdiff_right,(sep_eq_overlap M h).symm.trans hs⟩

lemma nonempty (h : Cut M X Y) : X.Nonempty := by
  by_contra! he
  have := h.one
  rw [he,overlap_empty] at this
  contradiction

lemma le (h : Cut M X Y) (ha : A ⊆ X) (hb : B ⊆ Y) : overlap M A B ≤ 1 :=
  (overlap_mono M ha hb).trans h.one.le

lemma formula (h : Cut M X Y) (ha : A ⊆ X) (hb : B ⊆ Y) :
    overlap M A B = min (overlap M A Y) (overlap M X B) := by
  have hg := h.ground
  have hd := h.disj
  have hs := rk_submod M (A ∪ Y) (X ∪ B)
  rw [show (A ∪ Y) ∩ (X ∪ B) = A ∪ B by grind,
      show (A ∪ Y) ∪ (X ∪ B) = X ∪ Y by grind] at hs
  have h₁ := overlap_add M A Y
  have h₂ := overlap_add M X B
  have h₃ := overlap_add M A B
  have h₄ := overlap_add M X Y
  have h₅ := h.one
  have h₆ := h.le ha (Subset.rfl : Y ⊆ Y)
  have h₇ := h.le (Subset.rfl : X ⊆ X) hb
  have h₈ := overlap_mono M ha (Subset.rfl : B ⊆ B)
  have h₉ := overlap_mono M (Subset.rfl : A ⊆ A) hb
  omega

lemma mix (h : Cut M X Y) (ha : A ⊆ X) (hb : B ⊆ Y) :
    rk M (A ∪ B) + min (overlap M A Y) (overlap M X B) = rk M A + rk M B := by
  rw [← h.formula ha hb,add_comm,overlap_add]

end Cut
end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M P N : Matroid α} {X Y A B C : Set α} {p : α}

/-- A model for retaining only the element p on the Y side of a cut. -/
structure Port (M : Matroid α) (X Y : Set α) (p : α) (C : Set α) : Prop where
  cut : Cut M X Y
  mem : p ∈ Y
  sub : C ⊆ Y
  out : p ∉ C
  zero : overlap M X C = 0
  one : overlap M X (insert p C) = 1

/-- The pointed matroid on X with the opposite side represented by p. -/
structure Side (M : Matroid α) (X Y : Set α) (p : α) (P : Matroid α) : Prop where
  cut : Cut M X Y
  mem : p ∈ Y
  minor : P ≤m M
  ground : P.E = insert p X
  keep : ∀ A ⊆ X, rk P A = rk M A
  add : ∀ A ⊆ X, rk P (insert p A) + overlap M A Y = rk M A + 1

lemma port_exists (h : Cut M X Y) : ∃ p C, Port M X Y p C := by
  suffices ∀ Z ⊆ Y, overlap M X Z = 1 → ∃ p C, Port M X Y p C from this Y Subset.rfl h.one
  intro Z
  induction Z, Set.toFinite Z using Set.Finite.induction_on with
  | empty => simp [overlap_comm M X ∅,overlap_empty]
  | @insert p Z hp _ ih =>
    intro hz ho
    obtain ⟨hpy,hzy⟩ := insert_subset_iff.mp hz
    by_cases he : overlap M X Z = 1
    · exact ih hzy he
    have ht := h.le (Subset.rfl : X ⊆ X) hzy
    exact ⟨p,Z,h,hpy,hzy,hp,by omega,ho⟩

namespace Port

lemma inc (h : Port M X Y p C) : rk M (insert p C) = rk M C + 1 := by
  have hu := overlap_add M X (insert p C)
  have hv := overlap_add M X C
  rw [h.one] at hu
  rw [h.zero] at hv
  have ht := rk_mono M (show X ∪ C ⊆ X ∪ insert p C by grind)
  have hw := rk_insert_le M C p
  omega

lemma free (h : Port M X Y p C) (ha : A ⊆ X) :
    rk M (A ∪ C) = rk M A + rk M C := by
  have t := overlap_mono_left M ha C
  rw [h.zero] at t
  simpa [Nat.eq_zero_of_le_zero t] using overlap_add M A C

lemma attach (h : Port M X Y p C) (ha : A ⊆ X) :
    rk M (A ∪ insert p C) + overlap M A Y = rk M A + (rk M C + 1) := by
  have t := h.cut.mix ha (insert_subset_iff.mpr ⟨h.mem,h.sub⟩)
  rw [h.one,min_eq_left (h.cut.le ha Subset.rfl),h.inc] at t
  exact t

lemma side (h : Port M X Y p C) : ∃ P, Side M X Y p P := by
  let D := (M.E \ C) \ insert p X
  let P := M ／ C ＼ D
  have hC := h.sub.trans h.cut.symm.sub
  have hs : insert p X ⊆ M.E \ C := by
    have := h.cut.disj
    have := h.cut.sub
    have := h.cut.symm.sub
    have := h.mem
    have := h.out
    have := h.sub
    grind
  have hg : P.E = insert p X := sdiff_sdiff_cancel_left hs
  have hr (B : Set α) (hb : B ⊆ insert p X) : rk P B + rk M C = rk M (B ∪ C) := by
    have hbp : B ⊆ P.E := hg.symm ▸ hb
    rw [show rk P B = rk (M ／ C) B from rk_restrict _ hbp]
    exact rk_contract hC (hb.trans hs)
  refine ⟨P,h.cut,h.mem,⟨C,D,rfl⟩,hg,?_,?_⟩
  · intro A ha
    exact Nat.add_right_cancel ((hr A (ha.trans (subset_insert _ _))).trans (h.free ha))
  · intro A ha
    have t := hr (insert p A) (insert_subset_insert ha)
    rw [show insert p A ∪ C = A ∪ insert p C by grind] at t
    have u := h.attach ha
    omega
end Port

namespace Cut
lemma exists_side (h : Cut M X Y) : ∃ p P, Side M X Y p P := by
  obtain ⟨p,C,hc⟩ := port_exists h
  exact ⟨p,hc.side⟩
end Cut

namespace Side

omit [Fintype α] in
lemma outside (h : Side M X Y p P) : p ∉ X := fun hp => Set.disjoint_left.mp h.cut.disj hp h.mem

omit [Fintype α] in
lemma incl (h : Side M X Y p P) : X ⊆ P.E := by rw [h.ground]; exact subset_insert _ _

omit [Fintype α] in
lemma total (h : Side M X Y p P) : rk P P.E = rk M X := by
  have ht := h.add X Subset.rfl
  rw [h.cut.one] at ht
  rw [h.ground]
  omega

lemma rank_port (h : Side M X Y p P) : rk P {p} = 1 := by
  simpa [rk_empty,overlap_empty] using h.add ∅ (empty_subset _)

lemma card (h : Side M X Y p P) : P.E.ncard = X.ncard + 1 := by
  rw [h.ground,ncard_insert_of_notMem h.outside]

lemma smaller (h : Side M X Y p P) (hy : 2 ≤ Y.ncard) : P.E.ncard < M.E.ncard := by
  rw [h.card,← h.cut.ground,ncard_union_eq h.cut.disj]
  omega

lemma sep_keep (h : Side M X Y p P) (ha : A ⊆ X) : sep P A = sep M A := by
  have hs := sep_add P (ha.trans h.incl)
  have ht := sep_add M (ha.trans h.cut.sub)
  have hw := h.add (X \ A) sdiff_subset
  have hu := overlap_add M (X \ A) Y
  have hv := sep_add M h.cut.sub
  have hd := h.cut.disj
  have hg := h.cut.ground
  have hp := h.outside
  rw [h.total,h.keep A ha,h.ground,show insert p X \ A = insert p (X \ A) by grind] at hs
  rw [show X \ A ∪ Y = M.E \ A by grind] at hu
  rw [h.cut.sep_eq,h.cut.diff] at hv
  omega

lemma conn (h : Side M X Y p P) (hc : Conn M) : Conn P := by
  have H (A : Set α) (ha : A ⊆ X) (hne : A.Nonempty) : 1 ≤ sep P A := by
    rw [h.sep_keep ha]
    exact hc _ (ha.trans h.cut.sub) hne ⟨p,h.cut.symm.sub h.mem,fun hp => h.outside (ha hp)⟩
  intro A ha he hf
  have hg := h.ground
  by_cases hp : p ∈ A
  · rw [← sep_compl P ha]
    exact H _ (by grind) hf
  exact H _ (by grind) he

end Side
end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M P N : Matroid α} {X Y A C : Set α} {p : α}

lemma Cut.port_of_model (h : Cut M X Y) (hc : Model N M C) (hn : Conn N)
    (hy : N.E ∩ Y = {p}) (hx : (N.E ∩ X).Nonempty) : Port M X Y p (C ∩ Y) := by
  have hd := h.disj
  have hg := h.ground
  obtain ⟨hs,ht,hr⟩ := hc
  have hp : p ∈ N.E ∩ Y := by simp [hy]
  have hnp : (N.E \ {p}).Nonempty := by obtain ⟨x,hx⟩ := hx; exact ⟨x,by grind⟩
  obtain ⟨h₁,h₂⟩ := conn_single hn hp.1 hnp
  have h₃ := sep_add N (singleton_subset_iff.mpr hp.1)
  rw [h₁,h₂,show N.E \ {p} = N.E ∩ X by grind] at h₃
  let B := C ∩ Y
  let D := (N.E ∪ C) ∩ X
  have hB : B ⊆ Y := inter_subset_right
  have hD : D ⊆ X := inter_subset_right
  have hq := hr {p} (singleton_subset_iff.mpr hp.1)
  rw [h₂,singleton_union] at hq
  have hsub := rk_submod M (insert p B) C
  rw [show insert p B ∩ C = B by unfold B; grind,
      show insert p B ∪ C = insert p C by unfold B; grind] at hsub
  have hr₁ := hr (N.E ∩ X) inter_subset_left
  have hr₂ := hr N.E Subset.rfl
  rw [show (N.E ∩ X) ∪ C = D ∪ B by unfold D B; grind] at hr₁
  rw [show N.E ∪ C = D ∪ insert p B by unfold D B; grind] at hr₂
  have hu := h.mix hD hB
  have hv := h.mix hD (insert_subset_iff.mpr ⟨hp.2,hB⟩)
  have hw := h.le (Subset.rfl : X ⊆ X) (insert_subset_iff.mpr ⟨hp.2,hB⟩)
  suffices overlap M X B = 0 ∧ overlap M X (insert p B) = 1 from
    ⟨h,hp.2,hB,by grind,this.1,this.2⟩
  omega

lemma Side.as_port (s : Side M X Y p P) (hc : Port M X Y p C) (ha : A ⊆ P.E) :
    rk P A + rk M C = rk M (A ∪ C) := by
  have hg := s.ground
  by_cases he : p ∈ A
  · have hs : A \ {p} ⊆ X := by grind
    have ht := s.add _ hs
    have hu := hc.attach hs
    rw [show insert p (A \ {p}) = A by grind] at ht
    rw [show A \ {p} ∪ insert p C = A ∪ C by grind] at hu
    omega
  have hs : A ⊆ X := by grind
  rw [s.keep _ hs,hc.free hs]

lemma Side.project_through (s : Side M X Y p P) (hm : N ≤m M) (hn : Conn N)
    (hy : N.E ∩ Y = {p}) (hx : (N.E ∩ X).Nonempty) : N ≤m P := by
  obtain ⟨C,hc⟩ := minor_iff_model.mp hm
  have hu := s.cut.port_of_model hc hn hy hx
  obtain ⟨ha,hb,hr⟩ := hc
  have hg := s.cut.ground
  have he := s.ground
  have hd := s.cut.disj
  have hc₁ : C ∩ X ⊆ P.E := inter_subset_right.trans s.incl
  have hn₁ : N.E ⊆ P.E \ (C ∩ X) := by
    intro y hyN
    have hi : y ∈ Y → y = p := fun ht => show y ∈ ({p} : Set α) from hy ▸ (show y ∈ N.E ∩ Y from ⟨hyN,ht⟩)
    grind
  refine minor_iff_model.mpr ⟨C ∩ X,hc₁,hn₁,?_⟩
  intro A hA
  have ht := s.as_port hu hc₁
  have hv := s.as_port hu (union_subset (hA.trans (hn₁.trans sdiff_subset)) hc₁)
  rw [show C ∩ X ∪ C ∩ Y = C by grind] at ht
  rw [show A ∪ C ∩ X ∪ C ∩ Y = A ∪ C by grind] at hv
  have hw := hr A hA
  omega

lemma Side.simulate (s : Side M X Y p P) (hc : C ⊆ Y) :
    ∃ D ⊆ ({p} : Set α), ∀ A ⊆ X, rk P (A ∪ D) + rk M C = rk M (A ∪ C) + rk P D := by
  by_cases ho : overlap M X C = 0
  · refine ⟨∅,empty_subset _,?_⟩
    intro A ha
    have t := s.cut.mix ha hc
    rw [ho,min_zero,add_zero] at t
    rw [union_empty,s.keep _ ha,rk_empty,add_zero,t]
  have ht := s.cut.le (Subset.rfl : X ⊆ X) hc
  have h₁ : overlap M X C = 1 := by omega
  refine ⟨{p},Subset.rfl,?_⟩
  intro A ha
  have t := s.cut.mix ha hc
  rw [h₁,min_eq_left (s.cut.le ha Subset.rfl)] at t
  rw [union_comm,singleton_union,s.rank_port]
  have u := s.add _ ha
  omega

lemma Side.project_inside (s : Side M X Y p P) (hm : N ≤m M) (hn : N.E ⊆ X) :
    N ≤m P := by
  obtain ⟨C,ha,hb,hr⟩ := minor_iff_model.mp hm
  obtain ⟨D,hd,hs⟩ := s.simulate (inter_subset_right : C ∩ Y ⊆ Y)
  have hg := s.cut.ground
  have he := s.ground
  have hp := s.outside
  refine minor_iff_model.mpr ⟨C ∩ X ∪ D,by grind,by grind,?_⟩
  intro A hA
  have ht := hs (C ∩ X) inter_subset_right
  have hv := hs _ (union_subset (hA.trans hn) (inter_subset_right : C ∩ X ⊆ X))
  rw [show C ∩ X ∪ C ∩ Y = C by grind] at ht
  rw [show A ∪ C ∩ X ∪ C ∩ Y = A ∪ C by grind,union_assoc] at hv
  have hw := hr A hA
  omega

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M P Q N : Matroid α} {X Y : Set α} {p q : α}

lemma Graphic.transport (h : Graphic P) (f : α → α) (hi : Function.Injective f)
    (hg : f '' Q.E ⊆ P.E) (hr : ∀ A ⊆ Q.E, rk Q A = rk P (f '' A)) : Graphic Q := by
  obtain ⟨β,inst,R,hb⟩ := h
  let g : α → α ⊕ β := Sum.inl ∘ f
  have hgi : Function.Injective g := Sum.inl_injective.comp hi
  have ht : Presentation Q R.N g Sum.inr := by
    refine ⟨R.base,Sum.inr_injective,?_,?_,?_⟩
    · intro e he
      exact R.left_ground.mpr (hg (mem_image_of_mem _ he))
    · intro A ha
      rw [and_iff_left hgi.injOn,show g '' A = Sum.inl '' (f '' A) by rw [image_image]; rfl,
        ← R.indep,rk_indep,rk_indep,hr _ ha,ncard_image_of_injective _ hi]
    intro e he
    exact ⟨R.supp (f e),R.supp_ncard _,R.supp_span (hg (mem_image_of_mem _ he))⟩
  obtain ⟨S,_,hs⟩ := ht.rep
  refine ⟨β,inst,S,fun v hv => hb v ?_⟩
  have hu : g '' Q.E ⊆ Sum.inl '' P.E := by
    rw [show g '' Q.E = Sum.inl '' (f '' Q.E) by rw [image_image]; rfl]
    exact image_mono hg
  exact R.N.closure_mono hu ((hs v).mp hv)

lemma Side.transfer (s : Side M X Y p P) (t : Side M X Y q Q)
    (hp : Graphic P) : Graphic Q := by
  classical
  let f := Equiv.swap q p
  have hf (A : Set α) (ha : A ⊆ X) : f '' A = A := by
    apply Set.EqOn.image_eq_self
    intro a h
    exact Equiv.swap_apply_of_ne_of_ne (fun e => t.outside (e ▸ ha h))
      (fun e => s.outside (e ▸ ha h))
  have hq : f q = p := Equiv.swap_apply_left _ _
  apply hp.transport f f.injective
  · rw [t.ground,s.ground,image_insert_eq,hf _ Subset.rfl,hq]
  intro A ha
  rw [t.ground] at ha
  by_cases e : q ∈ A
  · let B := A \ {q}
    have hB : B ⊆ X := fun x hx => (mem_insert_iff.mp (ha hx.1)).resolve_left hx.2
    have he : A = insert q B := by unfold B; rw [insert_sdiff_singleton,insert_eq_of_mem e]
    rw [he,image_insert_eq,hq,hf B hB]
    exact Nat.add_right_cancel ((t.add B hB).trans (s.add B hB).symm)
  have hh : A ⊆ X := fun x hx => (mem_insert_iff.mp (ha hx)).resolve_left (fun eq => e (eq ▸ hx))
  rw [hf A hh,t.keep A hh,s.keep A hh]

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α]

def Heavy (P : Matroid α) (X : Set α) : Prop :=
  ∃ K : Matroid α, K ≤m P ∧ Three K ∧ ¬ Graphic K ∧ (K.E \ X).ncard ≤ 1

def Witness (P N : Matroid α) (e : α) (X : Set α) : Prop :=
  X ⊆ P.E ∧ sep P X = 1 ∧ X ∩ N.E = {e} ∧ Heavy P X

def Pattern (P N : Matroid α) (L : Set α) : Prop :=
  (∀ e ∈ L, ∃ X, Witness P N e X) ∧
  (N.E.ncard ≤ 3 → ∃ X : α → Set α, (∀ e ∈ L, Witness P N e (X e)) ∧
    L.PairwiseDisjoint X)

def Criterion (M : Matroid α) : Prop :=
  ∀ P : Matroid α, P ≤m M → Conn P → ∀ N : Matroid α, N ≤m P → Three N →
    2 ≤ N.E.ncard → ∀ L ⊆ N.E, Pattern P N L → Marked N L

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α]

def Demand (L X Y : Set α) (p : α) (Q : Matroid α) : Set α :=
  (L ∩ X) ∪ {e | e = p ∧ (¬ Graphic Q ∨ (L ∩ Y).Nonempty)}

structure Laws (α : Type) [Fintype α] : Prop where
  tiny : ∀ {M : Matroid α}, M.E.ncard ≤ 1 → Graphic M
  gm : ∀ {M N : Matroid α}, Graphic M → N ≤m M → Graphic N
  mm : ∀ {M N : Matroid α} {H : Set α}, Marked M H → N ≤m M → Conn N →
    2 ≤ N.E.ncard → Marked N (H ∩ N.E)
  components : ∀ {M : Matroid α} {X : Set α}, X ⊆ M.E → sep M X = 0 →
    Marked (M ↾ X) ∅ → Marked (M ↾ (M.E \ X)) ∅ → Marked M ∅
  graphic : ∀ {M P Q : Matroid α} {X Y : Set α} {p q : α},
    Conn M → Side M X Y p P → Side M Y X q Q → Graphic P → Graphic Q → Graphic M
  split : ∀ {M P Q : Matroid α} {X Y H : Set α} {p q : α},
    Conn M → Side M X Y p P → Side M Y X q Q → H ⊆ M.E →
    (Marked M H ↔ Marked P (Demand H X Y p Q) ∧ Marked Q (Demand H Y X q P))

omit [Fintype α] in
lemma Graphic.marked_zero {M : Matroid α} (h : Graphic M) : Marked M ∅ := by
  obtain ⟨β,inst,R,_⟩ := h
  exact ⟨empty_subset _,β,inst,R,by simp⟩

omit [Fintype α] in
lemma Marked.weaken {M : Matroid α} {L H : Set α} (h : Marked M H) (hl : L ⊆ H) :
    Marked M L := by
  obtain ⟨hs,β,inst,R,h⟩ := h
  exact ⟨hl.trans hs,β,inst,R,fun e he => h e (hl he)⟩

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M P Q N : Matroid α} {X Y : Set α} {p q : α}

lemma conn_split (h : Conn M) (ht : ¬ Three M) :
    ∃ X Y, Cut M X Y ∧ 2 ≤ X.ncard ∧ 2 ≤ Y.ncard := by
  unfold Three at ht
  rw [not_and] at ht
  specialize ht h
  push Not at ht
  obtain ⟨X,hx,ha,hb,hc⟩ := ht
  have hu := h _ hx ((Set.ncard_pos (Set.toFinite _)).mp (by omega)) ((Set.ncard_pos (Set.toFinite _)).mp (by omega))
  exact ⟨X,M.E \ X,Cut.of_sep hx (by omega),ha,hb⟩

lemma Laws.gr_of_three (l : Laws α) {M : Matroid α} (hc : Conn M)
    (h : ∀ K : Matroid α, K ≤m M → Three K → Graphic K) : Graphic M := by
  by_cases ht : Three M
  · exact h _ IsMinor.refl ht
  obtain ⟨X,Y,hs,hx,hy⟩ := conn_split hc ht
  obtain ⟨p,P,hp⟩ := hs.exists_side
  obtain ⟨q,Q,hq⟩ := hs.symm.exists_side
  exact l.graphic hc hp hq
    (l.gr_of_three (hp.conn hc) fun K hk => h K (hk.trans hp.minor))
    (l.gr_of_three (hq.conn hc) fun K hk => h K (hk.trans hq.minor))
termination_by M.E.ncard
decreasing_by
  · exact hp.smaller hy
  · exact hq.smaller hx

lemma Side.heavy_of_ng (s : Side M X Y p P) (l : Laws α) (hc : Conn M)
    (h : ¬ Graphic P) : Heavy M X := by
  by_contra hh
  apply h
  apply l.gr_of_three (s.conn hc)
  intro K hk ht
  by_contra hg
  apply hh
  refine ⟨K,hk.trans s.minor,ht,hg,?_⟩
  have hu := hk.subset
  rw [s.ground] at hu
  exact (ncard_le_ncard (show K.E \ X ⊆ {p} by grind)).trans (by simp)

lemma Side.ng_of_heavy (s : Side M X Y p P) (l : Laws α)
    (h : Heavy M X) : ¬ Graphic P := by
  obtain ⟨K,hk,ht,hg,hm⟩ := h
  intro hp
  apply hg
  rcases (ncard_le_one_iff_eq (Set.toFinite _)).mp hm with he|⟨q,hq⟩
  · exact l.gm hp (s.project_inside hk (sdiff_eq_empty.mp he))
  have ha := hk.subset
  have hb := s.cut.ground
  have hd := s.cut.disj
  have hy : K.E ∩ Y = {q} := by rw [← hq]; grind
  have hx : (K.E ∩ X).Nonempty := by
    by_contra! he
    apply hg
    apply l.tiny
    have hdis : Disjoint K.E X := disjoint_iff_inter_eq_empty.mpr he
    exact (ncard_le_ncard (show K.E ⊆ K.E \ X from fun _ hv => ⟨hv,disjoint_left.mp hdis hv⟩)).trans hm
  obtain ⟨C,hc⟩ := minor_iff_model.mp hk
  obtain ⟨Q,hs⟩ := (s.cut.port_of_model hc ht.1 hy hx).side
  exact l.gm (s.transfer hs hp) (hs.project_through hk ht.1 hy hx)

lemma Side.is_heavy (s : Side M X Y p P) (l : Laws α) (hc : Conn M) :
    Heavy M X ↔ ¬ Graphic P := ⟨s.ng_of_heavy l, s.heavy_of_ng l hc⟩

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M P N : Matroid α} {X Y L H : Set α} {e f : α}

structure Chunk (M : Matroid α) (H : Set α) (N : Matroid α) (e : α) (X : Set α) : Prop where
  sub : X ⊆ M.E
  one : sep M X = 1
  trace : X ∩ N.E = {e}
  reason : (H ∩ X).Nonempty ∨ Heavy M X

def Packed (M : Matroid α) (H : Set α) (N : Matroid α) (L : Set α) : Prop :=
  ∃ A : α → Set α, (∀ e ∈ L, Chunk M H N e (A e)) ∧ L.PairwiseDisjoint A

def Good (M : Matroid α) (H : Set α) : Prop :=
  ∀ N : Matroid α, N ≤m M → Three N → 2 ≤ N.E.ncard →
    ∀ L ⊆ N.E, Packed M H N L → Marked N L

omit [Fintype α] in
lemma Chunk.mem (h : Chunk M H N e X) : e ∈ X ∩ N.E := by rw [h.trace]; simp

omit [Fintype α] in
lemma chunk_zero : Chunk M ∅ N e X ↔ Witness M N e X := by
  rw [Witness]
  constructor
  · rintro ⟨hs,ho,ht,hr⟩
    exact ⟨hs,ho,ht,by simpa using hr⟩
  rintro ⟨hs,ho,ht,hr⟩
  exact ⟨hs,ho,ht,Or.inr hr⟩

omit [Fintype α] in
lemma Packed.pattern (h : Packed M ∅ N L) : Pattern M N L := by
  obtain ⟨A,ha,hd⟩ := h
  exact ⟨fun e he => ⟨A e,chunk_zero.mp (ha e he)⟩, fun _ =>
    ⟨A,fun e he => chunk_zero.mp (ha e he),hd⟩⟩

lemma Chunk.disj (hm : Conn M) (hn : N ≤m M) (ht : Three N) (hc : 4 ≤ N.E.ncard)
    (hx : Chunk M H N e X) (hy : Chunk M H N f Y) (hne : e ≠ f) : Disjoint X Y := by
  have ht₁ : (X ∪ Y) ∩ N.E = {e,f} := by
    rw [union_inter_distrib_right,hx.trace,hy.trace,singleton_union]
  have hs : ({e,f} : Set α) ⊆ N.E := ht₁ ▸ inter_subset_right
  have hk := ncard_union_eq (disjoint_sdiff_right (s := ({e,f} : Set α)) (t := N.E))
  rw [union_sdiff_cancel hs,ncard_pair hne] at hk
  have hw : 2 ≤ (N.E \ {e,f}).ncard := by omega
  have ht₂ := ht.2 _ hs (ncard_pair hne).ge hw
  have ht₃ := sep_minor hn (union_subset hx.sub hy.sub)
  rw [ht₁] at ht₃
  have ht₄ := sep_submod M hx.sub hy.sub
  rw [hx.one,hy.one] at ht₄
  by_contra hh
  have he := not_disjoint_iff_nonempty_inter.mp hh
  have hu : (M.E \ (X ∩ Y)).Nonempty := by
    have hem := hn.subset hx.mem.2
    exact ⟨e,hem,fun t => hne (show e ∈ ({f} : Set α) from
      hy.trace ▸ (show e ∈ Y ∩ N.E from ⟨t.2,hx.mem.2⟩))⟩
  have hp := hm _ (inter_subset_left.trans hx.sub) he hu
  omega

lemma Pattern.pack (hm : Conn M) (hn : N ≤m M) (ht : Three N)
    (h : Pattern M N L) : Packed M ∅ N L := by
  by_cases hc : N.E.ncard ≤ 3
  · obtain ⟨A,ha,hd⟩ := h.2 hc
    exact ⟨A,fun e he => chunk_zero.mpr (ha e he),hd⟩
  have hh (e : α) : ∃ A, e ∈ L → Chunk M ∅ N e A := by
    by_cases he : e ∈ L
    · obtain ⟨X,hx⟩ := h.1 _ he
      exact ⟨X,fun _ => chunk_zero.mpr hx⟩
    exact ⟨∅,by simp [he]⟩
  choose A ha using hh
  exact ⟨A,ha,fun a ha' b hb hn' =>
    Chunk.disj hm hn ht (by omega) (ha a ha') (ha b hb) hn'⟩

lemma Good.direct (h : Good M H) (ht : Three M) (hc : 2 ≤ M.E.ncard) (hs : H ⊆ M.E) :
    Marked M H := by
  apply h M IsMinor.refl ht hc H hs
  refine ⟨fun e => {e},?_,?_⟩
  · intro e he
    obtain ⟨f,hf,hne⟩ := exists_ne_of_one_lt_ncard hc e
    have hm := singleton_subset_iff.mpr (hs he)
    exact ⟨hm,(conn_single ht.1 (hs he) ⟨f,hf,hne⟩).1,inter_eq_self_of_subset_left hm,
      Or.inl ⟨e,he,rfl⟩⟩
  intro e _ f _ hne
  exact disjoint_singleton.mpr hne

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M P Q N : Matroid α} {X Y A B L H : Set α} {p q e : α}

lemma Heavy.lift (h : Heavy P A) (hm : P ≤m M) (ha : A ⊆ B) : Heavy M B := by
  obtain ⟨K,hk,ht,hg,hw⟩ := h
  exact ⟨K,hk.trans hm,ht,hg,(ncard_le_ncard (sdiff_subset_sdiff_right ha)).trans hw⟩

def expand (Y : Set α) (p : α) (A : Set α) := A ∪ {x | x ∈ Y ∧ p ∈ A}

omit [Fintype α] in
lemma Side.expand_sub (s : Side M X Y p P) (ha : A ⊆ P.E) : expand Y p A ⊆ M.E :=
  union_subset (ha.trans s.minor.subset) (fun _ hx => s.cut.symm.sub hx.1)

omit [Fintype α] in
lemma Side.expand_disj (s : Side M X Y p P) (ha : A ⊆ P.E) (hb : B ⊆ P.E)
    (hd : Disjoint A B) : Disjoint (expand Y p A) (expand Y p B) := by
  have hg := s.ground
  have ht := s.cut.disj
  unfold expand
  grind

omit [Fintype α] in
lemma Side.expand_trace (s : Side M X Y p P) (hn : N ≤m P) :
    expand Y p A ∩ N.E = A ∩ N.E := by
  have hg := s.ground
  have ht := s.cut.disj
  have hs := hn.subset
  unfold expand
  grind

lemma Side.expand_sep (s : Side M X Y p P) (ha : A ⊆ P.E) :
    sep M (expand Y p A) = sep P A := by
  have hg := s.ground
  have ht := s.cut.disj
  have he := s.cut.ground
  by_cases h : p ∈ A
  · rw [← sep_compl M (s.expand_sub ha),← sep_compl P ha,
      show M.E \ expand Y p A = P.E \ A by unfold expand; grind, s.sep_keep (by grind)]
  rw [show expand Y p A = A by unfold expand; grind,s.sep_keep (by grind)]

lemma Side.chunk_lift (s : Side M X Y p P) (t : Side M Y X q Q) (l : Laws α)
    (hm : Conn M) (hn : N ≤m P) (ha : Chunk P (Demand H X Y p Q) N e A) :
    Chunk M H N e (expand Y p A) := by
  refine ⟨s.expand_sub ha.sub,(s.expand_sep ha.sub).trans ha.one,
    (s.expand_trace hn).trans ha.trace,?_⟩
  rcases ha.reason with ⟨x,(⟨h₁,_⟩|⟨rfl,hx⟩),h₂⟩ | h
  · exact Or.inl ⟨x,h₁,Or.inl h₂⟩
  · have hY : Y ⊆ expand Y x A := fun _ hy => Or.inr ⟨hy,h₂⟩
    rcases hx with h | ⟨b,hb,hb'⟩
    · exact Or.inr ((t.heavy_of_ng l hm h).lift IsMinor.refl hY)
    exact Or.inl ⟨b,hb,hY hb'⟩
  exact Or.inr (h.lift s.minor subset_union_left)

lemma Side.good (s : Side M X Y p P) (t : Side M Y X q Q) (l : Laws α)
    (hm : Conn M) (h : Good M H) : Good P (Demand H X Y p Q) := by
  intro N hn ht hc L hl ha
  apply h N (hn.trans s.minor) ht hc L hl
  obtain ⟨A,hA,hd⟩ := ha
  exact ⟨fun e => expand Y p (A e),fun e he => s.chunk_lift t l hm hn (hA e he),
    fun e he f hf hne => s.expand_disj (hA e he).sub (hA f hf).sub (hd he hf hne)⟩

omit [Fintype α] in
lemma Side.demand_sub (s : Side M X Y p P) (H : Set α) (Q : Matroid α) :
    Demand H X Y p Q ⊆ P.E := by
  rw [s.ground]
  unfold Demand
  grind

lemma Side.two (s : Side M X Y p P) : 2 ≤ P.E.ncard := by
  rw [s.card]
  have := s.cut.nonempty.ncard_pos
  omega

lemma Laws.of_good (l : Laws α) {M : Matroid α} {H : Set α} (h : Good M H)
    (hm : Conn M) (hc : 2 ≤ M.E.ncard) (hh : H ⊆ M.E) : Marked M H := by
  by_cases ht : Three M
  · exact h.direct ht hc hh
  obtain ⟨X,Y,hs,hx,hy⟩ := conn_split hm ht
  obtain ⟨p,P,hp⟩ := hs.exists_side
  obtain ⟨q,Q,hq⟩ := hs.symm.exists_side
  exact (l.split hm hp hq hh).mpr
    ⟨l.of_good (hp.good hq l hm h) (hp.conn hm) hp.two (hp.demand_sub _ _),
     l.of_good (hq.good hp l hm h) (hq.conn hm) hq.two (hq.demand_sub _ _)⟩
termination_by M.E.ncard
decreasing_by
  · exact hp.smaller hy
  · exact hq.smaller hx

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M P Q N : Matroid α} {X Y A B L H : Set α} {p q e : α}

lemma Side.offset (s : Side M X Y p P) (ha : A ⊆ X) :
    rk P (P.E \ A) + rk M M.E = rk M (M.E \ A) + rk P P.E := by
  have hp := sep_add P (ha.trans s.incl)
  have hm := sep_add M (ha.trans s.cut.sub)
  rw [s.sep_keep ha,s.keep A ha] at hp
  omega

lemma Side.inner_overlap (s : Side M X Y p P) (ha : A ⊆ X) (hb : B ⊆ A) :
    overlap P B (P.E \ A) = overlap M B (M.E \ A) := by
  have hp := overlap_add P B (P.E \ A)
  have hm := overlap_add M B (M.E \ A)
  have h₁ := hb.trans (ha.trans s.incl)
  have h₂ := hb.trans (ha.trans s.cut.sub)
  rw [show B ∪ (P.E \ A) = P.E \ (A \ B) by grind,s.keep B (hb.trans ha)] at hp
  rw [show B ∪ (M.E \ A) = M.E \ (A \ B) by grind] at hm
  have hu := s.offset ha
  have hv := s.offset (sdiff_subset.trans ha : A \ B ⊆ X)
  omega

lemma Side.nest (s : Side M X Y p P) (ha : A ⊆ X) (t : Side P A (P.E \ A) q Q) :
    Side M A (M.E \ A) q Q := by
  have ht := Cut.of_sep (ha.trans s.cut.sub) ((s.sep_keep ha).symm.trans t.cut.sep_eq)
  refine ⟨ht,⟨s.minor.subset t.mem.1,t.mem.2⟩,t.minor.trans s.minor,t.ground,?_,?_⟩
  · intro B hb
    rw [t.keep _ hb,s.keep _ (hb.trans ha)]
  intro B hb
  rw [← s.inner_overlap ha hb,t.add _ hb,s.keep _ (hb.trans ha)]

lemma Side.heavy_project (s : Side M X Y p P) (l : Laws α) (hm : Conn M)
    (ha : A ⊆ X) (ho : sep M A = 1) (h : Heavy M A) : Heavy P A := by
  have hc := Cut.of_sep (ha.trans s.incl) ((s.sep_keep ha).trans ho)
  obtain ⟨q,Q,t⟩ := hc.exists_side
  exact t.heavy_of_ng l (s.conn hm) ((s.nest ha t).ng_of_heavy l h)

lemma Side.chunk_project (s : Side M X Y p P) (l : Laws α) (hm : Conn M)
    (ha : A ⊆ X) (hc : Chunk M H N e A) (Q : Matroid α) :
    Chunk P (Demand H X Y p Q) N e A := by
  refine ⟨ha.trans s.incl,(s.sep_keep ha).trans hc.one,hc.trace,?_⟩
  rcases hc.reason with ⟨x,hx,hx'⟩|h
  · exact Or.inl ⟨x,Or.inl ⟨hx,ha hx'⟩,hx'⟩
  exact Or.inr (s.heavy_project l hm ha hc.one h)

lemma Side.demand_port (_s : Side M X Y p P) (t : Side M Y X q Q) (l : Laws α)
    (hc : Chunk M H N e Y) : p ∈ Demand H X Y p Q := by
  refine Or.inr ⟨rfl,?_⟩
  exact hc.reason.symm.imp (t.ng_of_heavy l) id

end FM

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M P Q N : Matroid α} {X Y L H : Set α} {p q e : α}

lemma Chunk.side_of_minor (h : Chunk M H N e Y) (hn : N ≤m M) (ht : Conn N)
    (hc : 2 ≤ N.E.ncard) :
    ∃ P, Side M (M.E \ Y) Y e P ∧ N ≤m P := by
  have hs := (Cut.of_sep h.sub h.one).symm
  have hy : N.E ∩ Y = {e} := (inter_comm _ _).trans h.trace
  obtain ⟨f,hf,hne⟩ := exists_ne_of_one_lt_ncard hc e
  have hx : (N.E ∩ (M.E \ Y)).Nonempty :=
    ⟨f,hf,hn.subset hf,fun hfy => hne (show f ∈ ({e} : Set α) from
      h.trace ▸ (show f ∈ Y ∩ N.E from ⟨hfy,hf⟩))⟩
  obtain ⟨C,hm⟩ := minor_iff_model.mp hn
  obtain ⟨P,hp⟩ := (hs.port_of_model hm ht hy hx).side
  exact ⟨P,hp,hp.project_through hn ht hy hx⟩

lemma Side.pack_rest (s : Side M (M.E \ Y) Y e P) (l : Laws α) (hm : Conn M)
    {A : α → Set α} (ha : ∀ f ∈ L, Chunk M H N f (A f)) (hd : L.PairwiseDisjoint A)
    (he : e ∈ L) (hy : A e = Y) (Q : Matroid α) :
    Packed P (Demand H (M.E \ Y) Y e Q) N (L \ {e}) := by
  refine ⟨A,?_,fun a ha b hb hne => hd ha.1 hb.1 hne⟩
  intro f hf
  have ht : Disjoint (A f) (A e) := hd hf.1 he hf.2
  rw [hy] at ht
  exact s.chunk_project l hm (fun _ hx => ⟨(ha f hf.1).sub hx,disjoint_left.mp ht hx⟩)
    (ha f hf.1) Q

lemma Laws.marked_packed (l : Laws α) {M : Matroid α} {H L : Set α}
    (hm : Conn M) (hh : Marked M H) (hn : N ≤m M) (ht : Conn N)
    (hc : 2 ≤ N.E.ncard) (h : Packed M H N L) : Marked N (L ∪ (H ∩ N.E)) := by
  rcases L.eq_empty_or_nonempty with h0|⟨e,he⟩
  · rw [h0,empty_union]
    exact l.mm hh hn ht hc
  obtain ⟨A,ha,hd⟩ := h
  have hy := ha e he
  obtain ⟨P,hp,hn'⟩ := hy.side_of_minor hn ht hc
  obtain ⟨q,Q,hq⟩ := hp.cut.symm.exists_side
  have hh' := ((l.split hm hp hq hh.1).mp hh).1
  have hr := hp.pack_rest l hm ha hd he rfl Q
  have hu := l.marked_packed (hp.conn hm) hh' hn' ht hc hr
  apply hu.weaken
  have hmem := hp.demand_port hq l hy
  have hne := hy.mem.2
  have htr := hy.trace
  have hg := hn.subset
  intro x hx
  by_cases hx' : x = e
  · subst x
    exact Or.inr ⟨hmem,hne⟩
  rcases hx with hx|⟨hx,hxN⟩
  · exact Or.inl ⟨hx,hx'⟩
  have hu' : x ∉ A e := fun hxA => hx' (show x ∈ ({e} : Set α) from
      htr ▸ (show x ∈ A e ∩ N.E from ⟨hxA,hxN⟩))
  exact Or.inr ⟨Or.inl ⟨hx,hg hxN,hu'⟩,hxN⟩
termination_by L.ncard
decreasing_by exact ncard_lt_ncard (sdiff_singleton_ssubset.mpr he)

lemma Laws.criterion (l : Laws α) (h : Marked M ∅) : Criterion M := by
  intro P hp hm N hn ht hc L _ ha
  have hP := l.mm h hp hm (hc.trans (ncard_le_ncard hn.subset))
  rw [empty_inter] at hP
  exact (l.marked_packed hm hP hn ht.1 hc (ha.pack hm hn ht)).weaken subset_union_left

omit [Fintype α] in
lemma minor_rest (h : X ⊆ M.E) : M ↾ X ≤m M := by
  exact ⟨∅,M.E \ X,by rw [contract_empty,delete_eq_restrict,sdiff_sdiff_cancel_left h]⟩

omit [Fintype α] in
lemma Criterion.down (h : Criterion M) (hn : N ≤m M) : Criterion N :=
  fun P hp => h P (hp.trans hn)

lemma Laws.suffices_of_criterion (l : Laws α) {M : Matroid α} (h : Criterion M) :
    Marked M ∅ := by
  by_cases hc : 2 ≤ M.E.ncard
  swap
  · exact (l.tiny (by omega)).marked_zero
  by_cases hm : Conn M
  · apply l.of_good _ hm hc (empty_subset _)
    exact fun N hn ht hN L hl ha => h M IsMinor.refl hm N hn ht hN L hl ha.pattern
  unfold Conn at hm
  push Not at hm
  obtain ⟨X,hx,he,hf,hs⟩ := hm
  have ha := ncard_union_eq (disjoint_sdiff_right (s := X) (t := M.E))
  rw [union_sdiff_cancel hx] at ha
  have hr : X.ncard + (M.E \ X).ncard = M.E.ncard := ha.symm
  have hb := he.ncard_pos
  have hd := hf.ncard_pos
  exact l.components hx (by omega)
    (l.suffices_of_criterion (h.down (minor_rest hx)))
    (l.suffices_of_criterion (h.down (minor_rest sdiff_subset)))
termination_by M.E.ncard
decreasing_by
  · rw [restrict_ground_eq]; omega
  · rw [restrict_ground_eq]; omega

theorem Laws.equivalence (l : Laws α) (M : Matroid α) :
    Marked M ∅ ↔ Criterion M := ⟨l.criterion,l.suffices_of_criterion⟩

end FM

namespace FM.Rep
open Matroid Set
variable {α β : Type} {M : Matroid α} (R : Rep M β)
variable {X Y : Set α} {U V : Set β} {e : α} {v w : β}

def verts (X : Set α) : Set β := {v | ∃ e ∈ X, v ∈ R.supp e}

def grounds (X : Set α) : Set β :=
  {v | Sum.inr v ∈ R.N.closure (Sum.inl '' X)}

def Full (X : Set α) : Prop := R.verts X ⊆ R.grounds X

def Bal (X : Set α) : Prop := R.grounds X = ∅

def Linked (X : Set α) : Prop :=
  ∀ U : Set β, (∀ e ∈ X, ∀ v ∈ R.supp e, v ∈ U → R.supp e ⊆ U) →
    (R.verts X ∩ U).Nonempty → R.verts X ⊆ U

theorem comap_inl : R.N.comap Sum.inl = M := by
  apply ext_indep
  · ext e
    exact R.left_ground
  · intro I _
    rw [comap_indep_iff, and_iff_left Sum.inl_injective.injOn,R.indep]

theorem left_closure :
    Sum.inl e ∈ R.N.closure (Sum.inl '' X) ↔ e ∈ M.closure X := by
  have h := R.N.comap_closure_eq Sum.inl X
  rw [R.comap_inl] at h
  rw [h]
  rfl

theorem rk_left (X : Set α) : rk R.N (Sum.inl '' X) = rk M X := by
  have h := R.N.eRk_comap (f := Sum.inl) X
  rw [R.comap_inl] at h
  exact congrArg ENat.toNat h.symm

theorem verts_mono : Monotone R.verts := by
  rintro X Y h v ⟨e,he,hv⟩
  exact ⟨e,h he,hv⟩

theorem grounds_mono : Monotone R.grounds :=
  fun _ _ h _ hv => R.N.closure_mono (image_mono h) hv

theorem supp_verts (he : e ∈ X) : R.supp e ⊆ R.verts X :=
  fun _ hv => ⟨e,he,hv⟩

@[simp] theorem verts_empty : R.verts ∅ = ∅ := by ext; simp [verts]

@[simp] theorem verts_singleton (e : α) : R.verts {e} = R.supp e := by ext; simp [verts]

theorem verts_union (X Y : Set α) : R.verts (X ∪ Y) = R.verts X ∪ R.verts Y := by
  apply Subset.antisymm _ (union_subset (R.verts_mono subset_union_left)
    (R.verts_mono subset_union_right))
  rintro v ⟨e,he|he,hv⟩
  · exact Or.inl ⟨e,he,hv⟩
  · exact Or.inr ⟨e,he,hv⟩

theorem covered (hx : X ⊆ M.E) :
    Sum.inl '' X ⊆ R.N.closure (Sum.inr '' R.verts X) := by
  rintro _ ⟨e,he,rfl⟩
  exact (R.supp_closure (hx he)).mpr (R.supp_verts he)

theorem grounds_verts (hx : X ⊆ M.E) : R.grounds X ⊆ R.verts X :=
  fun _ hv => R.joint_closure.mp (closure_subset_closure_of_subset_closure (R.covered hx) hv)

theorem right_span (hv : v ∈ R.supp e) (hw : w ∈ R.supp e) (hne : v ≠ w) :
    R.supp e = {v,w} := by
  have hsub : {v,w} ⊆ R.supp e := insert_subset hv (singleton_subset_iff.mpr hw)
  exact (eq_of_subset_of_ncard_le hsub (by
    rw [ncard_pair hne];exact R.supp_ncard e) (R.supp_finite e)).symm

theorem supp_ground_step {A : Set (α ⊕ β)}
    (he : Sum.inl e ∈ R.N.closure A) (hv : v ∈ R.supp e)
    (hh : Sum.inr v ∈ R.N.closure A) :
    R.supp e ⊆ Sum.inr ⁻¹' R.N.closure A := by
  intro w hw
  by_cases h : v = w
  · subst w; exact hh
  have hp := R.right_span hv hw h
  have hem := R.star_subset v hv
  have hne : Sum.inl e ∉ R.N.closure {Sum.inr v} := by
    rw [← image_singleton, R.supp_closure hem,hp]
    simp [Ne.symm h]
  have hmem : Sum.inl e ∈ R.N.closure {Sum.inr w,Sum.inr v} := by
    simpa [hp,image_insert_eq,pair_comm] using R.supp_span hem
  have hstep := (closure_exchange (show Sum.inl e ∈
      R.N.closure (insert (Sum.inr w) {Sum.inr v}) \ R.N.closure {Sum.inr v} from
      ⟨hmem,hne⟩)).1
  exact closure_subset_closure_of_subset_closure (insert_subset he (singleton_subset_iff.mpr hh)) hstep

theorem linked_dichotomy (hl : R.Linked X) (hx : X ⊆ M.E) : R.Full X ∨ R.Bal X := by
  by_cases h : (R.grounds X).Nonempty
  · refine Or.inl (hl (R.grounds X) ?_ ?_)
    · intro e he v hv hh
      exact R.supp_ground_step (R.N.subset_closure _ (R.incl_ground hx)
        (mem_image_of_mem _ he)) hv hh
    · rw [inter_eq_self_of_subset_right (R.grounds_verts hx)]
      exact h
  exact Or.inr (not_nonempty_iff_eq_empty.mp h)

theorem full_closure (h : R.Full X) (hx : X ⊆ M.E) :
    R.N.closure (Sum.inl '' X) = R.N.closure (Sum.inr '' R.verts X) :=
  Subset.antisymm (closure_subset_closure_of_subset_closure (R.covered hx))
    (closure_subset_closure_of_subset_closure (image_subset_iff.mpr h))

end FM.Rep

namespace FM
open Matroid Set
variable {α : Type} [Fintype α] {M : Matroid α} {X Y A B : Set α}

theorem rk_le_of_covered (h : X ⊆ M.closure Y) : rk M X ≤ rk M Y :=
  (rk_mono M h).trans_eq (rk_closure M Y)

theorem rk_add_of_covered (hA : A ⊆ M.E) (hB : B ⊆ M.E) (ha : X ⊆ M.closure A) (hb : Y ⊆ M.closure B)
    (h : rk M (A ∪ B) = rk M A + rk M B) :
    rk M (X ∪ Y) = rk M X + rk M Y := by
  suffices hh : ∀ {C D T : Set α}, C ⊆ M.E → D ⊆ M.E → T ⊆ M.closure C →
      rk M (C ∪ D) = rk M C + rk M D → rk M (T ∪ D) = rk M T + rk M D by
    have h' := hh hA hB ha h
    rw [union_comm,add_comm] at h' ⊢
    exact hh hB (ha.trans (M.closure_subset_ground _)) hb h'
  intro C D T hc hd ht hcd
  have hs := rk_submod M (M.closure C) (T ∪ D)
  have hl := rk_mono M (show T ⊆ M.closure C ∩ (T ∪ D) from subset_inter ht subset_union_left)
  have hh : rk M (C ∪ D) ≤ rk M (M.closure C ∪ (T ∪ D)) := by
    apply rk_le_of_covered
    have hcl : M.closure (M.closure C ∪ (T ∪ D)) = M.closure (C ∪ (T ∪ D)) := by simp
    rw [hcl]
    exact M.subset_closure _ (union_subset hc hd) |>.trans (M.closure_mono
      (union_subset_union (Subset.refl C) (subset_union_right (s:=T) (t:=D))))
  rw [rk_closure] at hs
  have := rk_union_le M T D
  omega
end FM

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {X Y : Set α} {U : Set β} {e : α} {v : β}

theorem rk_right (U : Set β) : rk R.N (Sum.inr '' U) = U.ncard :=
  (rk_indep.mp (R.vert_indep U)).trans (ncard_image_of_injective _ Sum.inr_injective)

theorem rk_le_verts (hx : X ⊆ M.E) : rk M X ≤ (R.verts X).ncard := by
  rw [← R.rk_left, ← R.rk_right]
  exact rk_le_of_covered (R.covered hx)

theorem full_iff_rk (hx : X ⊆ M.E) : R.Full X ↔ rk M X = (R.verts X).ncard := by
  constructor
  · intro hf
    rw [← R.rk_left, ← R.rk_right, ← rk_closure, R.full_closure hf hx,rk_closure]
  · intro h v hv
    by_contra hn
    have ht := rk_insert (M := R.N) (X := Sum.inl '' X) (e := Sum.inr v)
      ⟨R.right_ground _,hn⟩
    have hb := rk_le_of_covered (M := R.N) (insert_subset
      (R.N.subset_closure _ (R.vert_ground _) (mem_image_of_mem _ hv)) (R.covered hx))
    rw [ht, R.rk_left, R.rk_right] at hb
    omega

omit [Fintype α] [Fintype β] in
theorem linked_span (hl : R.Linked X) (hx : X ⊆ M.E) (hv : v ∈ R.verts X) :
    Sum.inr '' R.verts X ⊆ R.N.closure (insert (Sum.inr v) (Sum.inl '' X)) := by
  have hsub := R.N.subset_closure _ (insert_subset (R.right_ground v) (R.incl_ground hx))
  apply image_subset_iff.mpr
  exact hl _ (fun e he _ hw hh => R.supp_ground_step
    (hsub (mem_insert_of_mem _ (mem_image_of_mem _ he))) hw hh) ⟨v,hv,hsub (mem_insert _ _)⟩

theorem rk_bal (hl : R.Linked X) (hx : X ⊆ M.E) (hb : R.Bal X)
    (hne : (R.verts X).Nonempty) : rk M X + 1 = (R.verts X).ncard := by
  obtain ⟨v,hv⟩ := hne
  have hle := rk_le_of_covered (R.linked_span hl hx hv)
  rw [R.rk_right] at hle
  have hut := rk_insert_le R.N (Sum.inl '' X) (Sum.inr v)
  rw [R.rk_left] at hut
  refine Nat.le_antisymm ?_ (hle.trans hut)
  have hn : ¬ R.Full X := fun h => (show v ∈ R.grounds X from h hv) |>
    fun hh => (show v ∈ (∅ : Set β) from (show R.grounds X = ∅ from hb) ▸ hh).elim
  exact Nat.succ_le_of_lt (lt_of_le_of_ne (R.rk_le_verts hx) (mt (R.full_iff_rk hx).mpr hn))

theorem rk_disjoint (hx : X ⊆ M.E) (hy : Y ⊆ M.E)
    (hd : Disjoint (R.verts X) (R.verts Y)) :
    rk M (X ∪ Y) = rk M X + rk M Y := by
  rw [← R.rk_left,← R.rk_left X,← R.rk_left Y,image_union]
  apply rk_add_of_covered (R.vert_ground _) (R.vert_ground _) (R.covered hx) (R.covered hy)
  rw [← image_union,R.rk_right,R.rk_right,R.rk_right,ncard_union_eq hd]

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} {M : Matroid α} (R : Rep M β)
variable {X Y : Set α} {U : Set β} {e : α} {u v w : β}

theorem bal_mono (h : X ⊆ Y) (hb : R.Bal Y) : R.Bal X :=
  eq_empty_of_subset_empty ((R.grounds_mono h).trans_eq hb)

theorem linked_singleton (e : α) : R.Linked {e} := by
  intro U hc h
  rw [R.verts_singleton] at h ⊢
  obtain ⟨v,hv,hU⟩ := h
  exact hc e (mem_singleton _) v hv hU

theorem linked_union (hx : R.Linked X) (hy : R.Linked Y)
    (hi : (R.verts X ∩ R.verts Y).Nonempty) : R.Linked (X ∪ Y) := by
  intro U h hU
  have h₁ : (R.verts X ∩ U).Nonempty → R.verts X ⊆ U :=
    hx _ (fun e he => h e (Or.inl he))
  have h₂ : (R.verts Y ∩ U).Nonempty → R.verts Y ⊆ U :=
    hy _ (fun e he => h e (Or.inr he))
  rw [verts_union] at hU ⊢
  obtain ⟨v,hv,hv'⟩ := hi
  obtain ⟨w,hw|hw,hw'⟩ := hU
  · have hh := h₁ ⟨w,hw,hw'⟩
    exact union_subset hh (h₂ ⟨v,hv',hh hv⟩)
  · have hh := h₂ ⟨w,hw,hw'⟩
    exact union_subset (h₁ ⟨v,hv,hh hv'⟩) hh

theorem full_union (hx : R.Full X) (hy : R.Full Y) : R.Full (X ∪ Y) := by
  unfold Full
  rw [verts_union]
  exact union_subset (hx.trans (R.grounds_mono subset_union_left))
    (hy.trans (R.grounds_mono subset_union_right))

theorem supp_nonempty (e : α) : M.Indep {e} ↔ (R.supp e).Nonempty := by
  by_cases he : e ∈ M.E
  · have h := (R.vert_indep ∅).insert_indep_iff_of_notMem (e := Sum.inl e) (by simp)
    rw [mem_sdiff,R.supp_closure he, R.left_ground, and_iff_right he,
      subset_empty_iff, ← ne_eq, ← Set.nonempty_iff_ne_empty] at h
    simpa only [R.indep,image_singleton,image_empty,insert_empty_eq] using h
  · exact iff_of_false (fun h => he (h.subset_ground (mem_singleton _)))
      (by simp [R.supp_out he])

variable [Fintype α] [Fintype β]

theorem linked_of_conn (hx : X ⊆ M.E) (hc : Conn (M ↾ X)) : R.Linked X := by
  intro U h hU v hv
  let A := {e ∈ X | R.supp e ⊆ U}
  have ha : A ⊆ X := fun _ he => he.1
  by_contra hn
  obtain ⟨e,he,hev⟩ := hv
  obtain ⟨w,⟨f,hf,hfw⟩,hw⟩ := hU
  have hp := hc A ha ⟨f,hf,h f hf w hfw hw⟩
    ⟨e,he,fun ha' => hn (ha'.2 hev)⟩
  have hd : Disjoint (R.verts A) (R.verts (X \ A)) := by
    rw [disjoint_left]
    rintro u ⟨a,ha',hu⟩ ⟨b,⟨hb,hb'⟩,hbu⟩
    exact hb' ⟨hb,h b hb u hbu (ha'.2 hu)⟩
  have hr := R.rk_disjoint (ha.trans hx) (sdiff_subset.trans hx) hd
  rw [union_sdiff_cancel ha] at hr
  unfold sep at hp
  rw [restrict_ground_eq,rk_restrict _ ha,rk_restrict _ sdiff_subset,rk_restrict _ Subset.rfl,hr] at hp
  omega

theorem rk_touch (hx : X ⊆ M.E) (hy : Y ⊆ M.E)
    (hd : R.verts X ∩ R.verts Y ⊆ {v}) (hb : v ∉ R.grounds X) :
    rk M (X ∪ Y) = rk M X + rk M Y := by
  by_cases hne : (R.verts X ∩ R.verts Y).Nonempty
  · have heq : R.verts X ∩ R.verts Y = {v} :=
      Subset.antisymm hd (singleton_subset_iff.mpr (by
        obtain ⟨w,hw⟩ := hne
        rwa [← mem_singleton_iff.mp (hd hw)]))
    have hv : v ∈ R.verts X ∩ R.verts Y := heq.symm.subset (mem_singleton v)
    let A : Set (α ⊕ β) := Sum.inl '' X
    let B : Set (α ⊕ β) := Sum.inr '' R.verts Y
    let C : Set (α ⊕ β) := R.N.closure (Sum.inr '' R.verts X)
    have hl : insert (Sum.inr v) A ⊆ C ∩ (A ∪ B) :=
      subset_inter (insert_subset
        (R.N.subset_closure _ (R.vert_ground _) (mem_image_of_mem _ hv.1)) (R.covered hx))
        (insert_subset (Or.inr (mem_image_of_mem _ hv.2)) subset_union_left)
    have hs := rk_submod R.N C (A ∪ B)
    have h₁ := (rk_mono R.N hl)
    rw [rk_insert (show Sum.inr v ∈ R.N.E \ R.N.closure A from ⟨R.right_ground _,hb⟩)] at h₁
    have h₂ := rk_mono R.N (show Sum.inr '' (R.verts X ∪ R.verts Y) ⊆ C ∪ (A ∪ B) by
      rw [image_union]
      exact union_subset_union (R.N.subset_closure _ (R.vert_ground _)) subset_union_right)
    rw [R.rk_right] at h₂
    have h₃ : rk R.N C = (R.verts X).ncard := (rk_closure _ _).trans (R.rk_right _)
    have h₄ : rk R.N B = (R.verts Y).ncard := R.rk_right _
    have h₅ := ncard_union_add_ncard_inter (R.verts X) (R.verts Y)
    rw [heq,ncard_singleton] at h₅
    have h₆ : rk R.N (A ∪ B) = rk R.N A + rk R.N B :=
      Nat.le_antisymm (rk_union_le _ _ _) (by omega)
    have ha : A ⊆ R.N.E := R.incl_ground hx
    have hb' : B ⊆ R.N.E := R.vert_ground _
    have ht := rk_add_of_covered ha hb' (R.N.subset_closure A ha) (R.covered hy) h₆
    rw [← R.rk_left,← R.rk_left X,← R.rk_left Y,image_union]
    exact ht
  exact R.rk_disjoint hx hy (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hne))
end FM.Rep

namespace FM
open Set Matroid
variable {α : Type} [Fintype α] {M : Matroid α} {B A C S : Set α} {x : α}

def Shrinks (M : Matroid α) (B C : Set α) : Prop :=
  ∃ I ⊆ B, (M ／ C).IsBase I ∧
    ∀ A ⊆ B, ∃ T ⊆ I, T.ncard ≤ A.ncard ∧ A ⊆ (M ／ C).closure T

omit [Fintype α] in
lemma exchange_joint (hb : M.IsBase B) (hx : M.Indep {x}) (hn : x ∉ B)
    (hs : S ⊆ B) (hm : x ∈ M.closure S) :
    ∃ v ∈ S, (M ／ {x}).IsBase (B \ {v}) ∧ v ∈ (M ／ {x}).closure (S \ {v}) := by
  have hxc := M.closure_mono hs hm
  have hci := hb.indep.fundCircuit_isCircuit hxc hn
  obtain ⟨v,hv,hnv⟩ : ∃ v ∈ M.fundCircuit x B, v ≠ x := by
    by_contra! h
    exact hci.dep.not_indep (hx.subset (fun v hv => h v hv))
  have hall (U : Set α) (hu : U ⊆ B) (h : x ∈ M.closure U) : v ∈ U := by
    have hv' := hv
    rw [fundCircuit_eq_sInter hxc] at hv'
    exact mem_sInter.mp ((mem_insert_iff.mp hv').resolve_left hnv) U ⟨hu,h⟩
  have hvS := hall S hs hm
  have hg : x ∈ M.closure (insert v (S \ {v})) \ M.closure (S \ {v}) := by
    rw [insert_sdiff_singleton,insert_eq_of_mem hvS]
    exact ⟨hm,fun h => (hall _ (sdiff_subset.trans hs) h).2 rfl⟩
  have ht := (closure_exchange hg).1
  have hu : v ∈ M.closure (insert x B \ {v}) := M.closure_mono (by grind) ht
  refine ⟨v,hvS,hx.contract_isBase_iff.mpr ⟨?_,by grind⟩,?_⟩
  · rw [show B \ {v} ∪ {x} = insert x B \ {v} by grind]
    exact hb.isBase_insert_sdiff_of_mem_closure hu (Or.inr (hs hvS))
  rw [contract_closure_eq,union_comm,singleton_union]
  exact ⟨ht,hnv⟩

lemma shrink_one (hb : M.IsBase B) (hx : x ∈ M.E) (hn : x ∉ B) (hs : S ⊆ B)
    (hc : S.ncard ≤ 2) (hm : x ∈ M.closure S) : Shrinks M B {x} := by
  by_cases hi : M.Indep {x}
  swap
  · have hl := (not_isNonloop_iff hx).mp (mt indep_singleton.mpr hi)
    have hh : (M ／ {x}).IsBase B := by
      rw [contract_eq_delete_of_subset_loops (singleton_subset_iff.mpr hl),delete_isBase_iff]
      exact hb.isBasis_of_subset sdiff_subset (fun b h => ⟨hb.subset_ground h,fun e => hn ((show b = x from e) ▸ h)⟩)
    exact ⟨B,Subset.rfl,hh,fun A ha => ⟨A,ha,le_rfl, (M ／ {x}).subset_closure _
      (ha.trans hh.subset_ground)⟩⟩
  obtain ⟨v,hv,hI,hc'⟩ := exchange_joint hb hi hn hs hm
  refine ⟨B \ {v},sdiff_subset,hI,?_⟩
  intro A ha
  by_cases h : v ∈ A
  swap
  · have hA : A ⊆ B \ {v} := by grind
    exact ⟨A,hA,le_rfl,(M ／ {x}).subset_closure _ (hA.trans hI.subset_ground)⟩
  let T := (A \ {v}) ∪ (S \ {v})
  have ht : T ⊆ B \ {v} := by unfold T; grind
  refine ⟨T,ht,?_,?_⟩
  · have ha' := ncard_lt_ncard (sdiff_singleton_ssubset.mpr h)
    have hs' := ncard_lt_ncard (sdiff_singleton_ssubset.mpr hv)
    exact (ncard_union_le _ _).trans (by omega)
  intro a ha'
  by_cases e : a = v
  · exact e.symm ▸ (M ／ {x}).closure_mono (subset_union_right : S \ {v} ⊆ T) hc'
  exact (M ／ {x}).subset_closure _ (ht.trans hI.subset_ground) (Or.inl ⟨ha',e⟩)

lemma shrink (hb : M.IsBase B) (hc : C ⊆ M.E) (hd : Disjoint C B)
    (hs : ∀ x ∈ C, ∃ S ⊆ B, S.ncard ≤ 2 ∧ x ∈ M.closure S) : Shrinks M B C := by
  induction C, Set.toFinite C using Set.Finite.induction_on with
  | empty =>
    unfold Shrinks
    rw [contract_empty]
    exact ⟨B,Subset.rfl,hb,fun A ha => ⟨A,ha,le_rfl,M.subset_closure _ (ha.trans hb.subset_ground)⟩⟩
  | @insert x C hx _ ih =>
    have hxi : x ∈ insert x C := mem_insert _ _
    obtain ⟨I,hi,hi',ha⟩ := ih ((subset_insert _ _).trans hc) (hd.mono_left (subset_insert _ _))
      (fun y hy => hs y (Or.inr hy))
    obtain ⟨S,hS,hn,hm⟩ := hs x hxi
    obtain ⟨T,ht,h₁,h₂⟩ := ha S hS
    have hu : x ∈ (M ／ C).closure S := by
      rw [contract_closure_eq]
      exact ⟨M.closure_mono subset_union_left hm,hx⟩
    have hv := shrink_one hi' (show x ∈ (M ／ C).E from ⟨hc hxi,hx⟩)
      (fun h => disjoint_left.mp hd hxi (hi h)) ht (h₁.trans hn)
      (closure_subset_closure_of_subset_closure h₂ hu)
    obtain ⟨J,hj,hj',hw⟩ := hv
    unfold Shrinks
    rw [show insert x C = C ∪ {x} by grind,← contract_contract]
    refine ⟨J,hj.trans hi,hj',?_⟩
    intro A hA
    obtain ⟨D,hD,h₃,h₄⟩ := ha A hA
    obtain ⟨F,hF,h₅,h₆⟩ := hw D hD
    refine ⟨F,hF,h₅.trans h₃,?_⟩
    apply subset_trans _ (closure_subset_closure_of_subset_closure h₆)
    rw [contract_closure_eq]
    exact fun a he => ⟨(M ／ C).closure_mono subset_union_left (h₄ he),
      fun e => disjoint_left.mp hd hxi (e ▸ hA he)⟩

end FM

namespace FM
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M N : Matroid α} {C H : Set α}

lemma conn_indep (hm : Conn M) (hc : 2 ≤ M.E.ncard) {e : α} (he : e ∈ M.E) :
    M.Indep {e} := by
  obtain ⟨f,hf,hn⟩ := exists_ne_of_one_lt_ncard hc e
  rw [rk_indep,ncard_singleton]
  exact (conn_single hm he ⟨f,hf,hn⟩).2

lemma Rep.sparse_minor (R : Rep M β) (hn : N ≤m M) :
    ∃ (γ : Type) (_ : Fintype γ) (T : Rep N γ),
      (∀ e ∈ N.E, (T.supp e).ncard ≤ (R.supp e).ncard) ∧
      (R.Bal M.E → T.Bal N.E) := by
  classical
  obtain ⟨C,hc,hs,hr⟩ := minor_iff_model.mp hn
  let D := (Sum.inl '' C : Set (α ⊕ β))
  let Q := R.N ／ D
  have hd : D ⊆ R.N.E := by rintro _ ⟨e,he,rfl⟩; exact R.left_ground.mpr (hc he)
  have hx : Disjoint D (joints α β) := by
    apply disjoint_left.mpr
    rintro _ ⟨e,he,rfl⟩
    exact left_not_joint e
  have hB := shrink R.base hd hx
  have hb : Shrinks R.N (joints α β) D := by
    apply hB
    rintro _ ⟨x,hx',rfl⟩
    refine ⟨Sum.inr '' R.supp x,image_subset_range _ _,?_,R.supp_span (hc hx')⟩
    rw [ncard_image_of_injective _ Sum.inr_injective]
    exact R.supp_ncard _
  obtain ⟨J,hj,hi,ha⟩ := hb
  have hg : MapsTo Sum.inl N.E Q.E := by
    intro e he
    exact ⟨R.left_ground.mpr (hs he).1, fun h => (hs he).2 (by simpa [D] using h)⟩
  have hu (e : α) (he : e ∈ N.E) :
      ∃ U : Set J, U.ncard ≤ (R.supp e).ncard ∧ Sum.inl e ∈ Q.closure (Subtype.val '' U) := by
    obtain ⟨T,hT,h₁,h₂⟩ := ha (Sum.inr '' R.supp e) (image_subset_range _ _)
    let U := (Subtype.val : J → α ⊕ β) ⁻¹' T
    have hU : Subtype.val '' U = T := by
      unfold U
      rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hT)]
    refine ⟨U,?_,?_⟩
    · rw [← ncard_image_of_injective U Subtype.val_injective,hU]
      rwa [ncard_image_of_injective _ Sum.inr_injective] at h₁
    rw [hU]
    apply closure_subset_closure_of_subset_closure h₂
    rw [contract_closure_eq]
    exact ⟨R.N.closure_mono subset_union_left (R.supp_span (hn.subset he)),(hg he).2⟩
  have hp : Presentation N Q Sum.inl (Subtype.val : J → α ⊕ β) := by
    refine ⟨by rw [Subtype.range_coe]; exact hi,Subtype.val_injective,hg,?_,?_⟩
    · intro A hA
      rw [and_iff_left Sum.inl_injective.injOn,rk_indep,rk_indep,
        ncard_image_of_injective _ Sum.inl_injective]
      have hk := rk_contract hd (show Sum.inl '' A ⊆ Q.E from (hg.mono_left hA).image_subset)
      unfold D at hk
      rw [← image_union,R.rk_left,R.rk_left] at hk
      have hm := hr A hA
      unfold Q D
      omega
    intro e he
    obtain ⟨U,h₁,h₂⟩ := hu e he
    exact ⟨U,h₁.trans (R.supp_ncard _),h₂⟩
  obtain ⟨T,ht,hv⟩ := hp.rep
  refine ⟨J,inferInstance,T,?_,?_⟩
  · intro e he
    obtain ⟨U,h₁,h₂⟩ := hu e he
    exact (ncard_le_ncard ((ht e he U).mpr h₂)).trans h₁
  intro h
  apply eq_empty_of_forall_notMem
  intro v hmem
  obtain ⟨w,hw⟩ := hj v.property
  have hw' := (hv v).mp hmem
  unfold Q D at hw'
  rw [contract_closure_eq,← image_union] at hw'
  have hwm : w ∈ R.grounds M.E := by
    change Sum.inr w ∈ R.N.closure (Sum.inl '' M.E)
    rw [hw]
    exact R.N.closure_mono (image_mono (union_subset hn.subset hc)) hw'.1
  rw [show R.grounds M.E = ∅ from h] at hwm
  exact hwm

lemma Graphic.down (h : Graphic M) (hn : N ≤m M) : Graphic N := by
  obtain ⟨β,inst,R,hR⟩ := h
  obtain ⟨γ,j,T,_,hb⟩ := R.sparse_minor hn
  have hh : R.Bal M.E := eq_empty_of_forall_notMem hR
  exact ⟨γ,j,T,fun v => show v ∉ T.grounds N.E by rw [show T.grounds N.E = ∅ from hb hh]; simp⟩

lemma Marked.down (h : Marked M H) (hn : N ≤m M) (ht : Conn N) (hc : 2 ≤ N.E.ncard) :
    Marked N (H ∩ N.E) := by
  obtain ⟨_,β,inst,R,hR⟩ := h
  obtain ⟨γ,j,T,hs,_⟩ := R.sparse_minor hn
  refine ⟨inter_subset_right,γ,j,T,?_⟩
  intro e he
  obtain ⟨w,hw⟩ := hR _ he.1
  have hu := hs _ he.2
  rw [hw,ncard_singleton] at hu
  have hv := (T.supp_nonempty e).mp (conn_indep ht hc he.2)
  rcases (ncard_le_one_iff_eq (Set.toFinite _)).mp hu with h0|hk
  · exact (hv.ne_empty h0).elim
  exact hk

end FM

namespace FM
open Matroid Set
variable {α : Type} [Fintype α] {M : Matroid α} {X Y : Set α} {e : α}

lemma rk_mem (he : e ∈ M.E) : e ∈ M.closure X ↔ rk M (insert e X) = rk M X := by
  refine ⟨rk_insert_of_mem,fun h => ?_⟩
  by_contra hn
  have := rk_insert (X := X) (e := e) (M := M) ⟨he,hn⟩
  omega

lemma rk_span (h : X ⊆ Y) (hg : Y ⊆ M.E) (hr : rk M Y = rk M X) : Y ⊆ M.closure X := by
  intro a ha
  rw [rk_mem (hg ha)]
  exact le_antisymm ((rk_mono _ (insert_subset ha h)).trans hr.le) (rk_mono _ (subset_insert _ _))

lemma rk_spanning_base (h : X ⊆ M.E) (hh : rk M M.E = X.ncard)
    (hi : M.Indep X) : M.IsBase X :=
  hi.isBase_of_ground_subset_closure (rk_span h Subset.rfl (hh.trans (rk_indep.mp hi).symm))

structure RankFn (f : Set α → ℕ) : Prop where
  bound : ∀ X, f X ≤ X.ncard
  mono : Monotone f
  submod : ∀ X Y, f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

namespace RankFn
variable {f : Set α → ℕ}

omit [Fintype α] in
lemma empty (h : RankFn f) : f ∅ = 0 := Nat.eq_zero_of_le_zero (by simpa using h.bound ∅)

lemma span (h : RankFn f) (hx : ∀ a ∈ Y \ X, f (insert a X) ≤ f X) :
    f Y ≤ f X := by
  suffices f (Y ∪ X) ≤ f X from (h.mono subset_union_left).trans this
  induction Y, Set.toFinite Y using Set.Finite.induction_on with
  | empty => simp
  | @insert a Y ha _ ih =>
    have hu := ih (fun b hb => hx b ⟨Or.inr hb.1,hb.2⟩)
    have hv : f (insert a X) ≤ f X := by
      by_cases he : a ∈ X
      · rw [insert_eq_of_mem he]
      exact hx _ ⟨mem_insert _ _,he⟩
    have ht := h.submod (insert a X) (Y ∪ X)
    have hs := h.mono (show X ⊆ insert a X ∩ (Y ∪ X) by grind)
    rw [show insert a X ∪ (Y ∪ X) = insert a Y ∪ X by grind] at ht
    omega

lemma subset (h : RankFn f) (hx : f Y = Y.ncard) (hs : X ⊆ Y) : f X = X.ncard := by
  have ht := h.submod X (Y \ X)
  rw [union_sdiff_cancel hs] at ht
  have ha := h.bound (Y \ X)
  have hb := h.bound X
  have hc := ncard_sdiff_add_ncard_of_subset hs
  omega

lemma aug (h : RankFn f) (hx : f X = X.ncard) (hr : f X < f Y) :
    ∃ e ∈ Y, e ∉ X ∧ f (insert e X) = (insert e X).ncard := by
  by_contra! hh
  apply hr.not_ge
  apply h.span
  rintro e ⟨he,hn⟩
  have hi := hh e he hn
  have ht := h.bound (insert e X)
  rw [ncard_insert_of_notMem hn] at ht hi
  omega

lemma realize (h : RankFn f) (E : Set α) :
    ∃ M : Matroid α, M.E = E ∧ ∀ A ⊆ E, rk M A = f A := by
  let I : Set α → Prop := fun A => A ⊆ E ∧ f A = A.ncard
  have ih : ∀ ⦃A B⦄, I B → A ⊆ B → I A :=
    fun _ _ hb ha => ⟨ha.trans hb.1,h.subset hb.2 ha⟩
  have ia : ∀ ⦃A B : Set α⦄, I A → I B → A.ncard < B.ncard →
      ∃ e ∈ B, e ∉ A ∧ I (insert e A) := by
    intro A B ha hb hs
    obtain ⟨e,he,hn,hr⟩ := h.aug ha.2 (by rw [ha.2,hb.2]; exact hs : f A < f B)
    exact ⟨e,he,hn,insert_subset (hb.1 he) ha.1,hr⟩
  have ie : I ∅ := ⟨empty_subset _,by rw [h.empty,ncard_empty]⟩
  let M := (IndepMatroid.ofFinite (Set.toFinite E) I ie ih ia (fun _ ha => ha.1)).matroid
  refine ⟨M,rfl,?_⟩
  intro A ha
  obtain ⟨B,hB⟩ := M.exists_isBasis A ha
  have hi : I B := hB.indep
  rw [rk_basis hB,← hi.2]
  apply le_antisymm (h.mono hB.subset)
  by_contra! ht
  obtain ⟨e,he,hn,hr⟩ := h.aug hi.2 ht
  exact hB.isBasis'.insert_not_indep ⟨he,hn⟩ (show I (insert e B) from
    ⟨insert_subset (ha he) hi.1,hr⟩)
end RankFn
end FM

namespace FM
open Matroid Set
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {M : Matroid α} {N : Matroid β}
  {f : ι → α} {g : ι → β} {k : ℕ} {U V : Set ι} {X Y : Set α}

/-- A common restriction of rank at most two, possibly a point with parallel copies. -/
structure Face (M : Matroid α) (f : ι → α) (k : ℕ) : Prop where
  bound : k ≤ 2
  sub : range f ⊆ M.E
  rank : ∀ U, rk M (f '' U) = min k U.ncard

namespace Face

omit [Fintype ι] in
lemma sat (h : Face M f k) (hu : k ≤ U.ncard) (X : Set α) :
    rk M (X ∪ f '' univ) = rk M (X ∪ f '' U) := by
  have ht := rk_submod M (X ∪ f '' U) (f '' univ)
  have hs : f '' U ⊆ f '' univ := image_mono (subset_univ _)
  have ha := rk_mono M (subset_inter (subset_union_right : f '' U ⊆ X ∪ f '' U) hs)
  have hb := rk_mono M (union_subset_union (Subset.rfl : X ⊆ X) hs)
  rw [show X ∪ f '' U ∪ f '' univ = X ∪ f '' univ by grind,h.rank] at ht
  rw [h.rank] at ha
  omega

omit [Fintype ι] in
lemma submod (M : Matroid α) (f : ι → α) (X Y : Set α) (U V : Set ι) :
    rk M (X ∩ Y ∪ f '' (U ∩ V)) + rk M (X ∪ Y ∪ f '' (U ∪ V)) ≤
      rk M (X ∪ f '' U) + rk M (Y ∪ f '' V) := by
  have ht := rk_submod M (X ∪ f '' U) (Y ∪ f '' V)
  rw [show X ∪ f '' U ∪ (Y ∪ f '' V) = X ∪ Y ∪ f '' (U ∪ V) by rw [image_union]; grind] at ht
  exact le_trans (Nat.add_le_add_right (rk_mono M (union_subset
    (inter_subset_inter subset_union_left subset_union_left)
    ((image_inter_subset _ _ _).trans (inter_subset_inter subset_union_right subset_union_right)))) _) ht

omit [Fintype ι] in
lemma mod_card (hk : k ≤ 2) (hu : U.ncard < k ∨ U = univ) (hv : V.ncard < k ∨ V = univ)
    [Finite ι] :
    min k (U ∩ V).ncard + min k (U ∪ V).ncard = min k U.ncard + min k V.ncard := by
  rcases hu with hu | rfl
  swap
  · simp [add_comm]
  rcases hv with hv | rfl
  swap
  · simp
  have ha := ncard_union_add_ncard_inter U V
  have hb := ncard_le_ncard (inter_subset_left : U ∩ V ⊆ U)
  omega
end Face

noncomputable def cost (M : Matroid α) (N : Matroid β) (f : ι → α) (g : ι → β)
    (k : ℕ) (Z : Set (α ⊕ β)) (U : Set ι) :=
    rk M (Sum.inl ⁻¹' Z ∪ f '' U) + rk N (Sum.inr ⁻¹' Z ∪ g '' U) - min k U.ncard

noncomputable def weld (M : Matroid α) (N : Matroid β) (f : ι → α) (g : ι → β)
    (k : ℕ) (Z : Set (α ⊕ β)) := sInf (range (cost M N f g k Z))

namespace Face
variable {Z W : Set (α ⊕ β)}

omit [Fintype β] [Fintype ι] in
lemma cost_add (h : Face M f k) (N : Matroid β) (g : ι → β) (Z : Set (α ⊕ β)) (U : Set ι) :
    cost M N f g k Z U + min k U.ncard =
      rk M (Sum.inl ⁻¹' Z ∪ f '' U) + rk N (Sum.inr ⁻¹' Z ∪ g '' U) := by
  apply Nat.sub_add_cancel
  rw [← h.rank]
  exact (rk_mono M subset_union_right).trans (Nat.le_add_right _ _)

omit [Fintype α] [Fintype β] [Fintype ι] in
lemma weld_le (U : Set ι) : weld M N f g k Z ≤ cost M N f g k Z U :=
  Nat.sInf_le (mem_range_self U)

lemma optimal (h : Face M f k) (j : Face N g k) (Z : Set (α ⊕ β)) :
    ∃ U : Set ι, (U.ncard < k ∨ U = univ) ∧ weld M N f g k Z = cost M N f g k Z U := by
  obtain ⟨U,hu⟩ := Nat.sInf_mem (range_nonempty (cost M N f g k Z))
  change cost M N f g k Z U = weld M N f g k Z at hu
  by_cases hc : U.ncard < k
  · exact ⟨U,Or.inl hc,hu.symm⟩
  have ht := ncard_le_ncard (subset_univ U)
  refine ⟨univ,Or.inr rfl,?_⟩
  rw [← hu]
  unfold cost
  rw [h.sat (not_lt.mp hc),j.sat (not_lt.mp hc),min_eq_left (not_lt.mp hc),
      min_eq_left ((not_lt.mp hc).trans ht)]

lemma make_rank (h : Face M f k) (j : Face N g k) : RankFn (weld M N f g k) := by
  constructor
  · intro Z
    apply (weld_le ∅).trans
    simp only [cost,image_empty,union_empty,ncard_empty,min_zero,tsub_zero]
    have ht := congrArg Set.ncard (extSet_pre Z)
    unfold extSet at ht
    have hd : Disjoint (Sum.inl '' (Sum.inl ⁻¹' Z)) (Sum.inr '' (Sum.inr ⁻¹' Z)) := by
      rw [disjoint_left]
      rintro _ ⟨a,_,rfl⟩ ⟨b,_,h⟩
      cases h
    rw [ncard_union_eq hd,ncard_image_of_injective _ Sum.inl_injective,
      ncard_image_of_injective _ Sum.inr_injective] at ht
    exact (Nat.add_le_add (rk_le_card _ _) (rk_le_card _ _)).trans ht.le
  · intro Z W hs
    obtain ⟨U,_,hu⟩ := h.optimal j W
    rw [hu]
    apply (weld_le U).trans
    exact Nat.sub_le_sub_right (Nat.add_le_add
      (rk_mono M (union_subset_union (preimage_mono hs) Subset.rfl))
      (rk_mono N (union_subset_union (preimage_mono hs) Subset.rfl))) _
  intro Z W
  obtain ⟨U,hU,hu⟩ := h.optimal j Z
  obtain ⟨V,hV,hv⟩ := h.optimal j W
  rw [hu,hv]
  apply (Nat.add_le_add (weld_le (U ∩ V)) (weld_le (U ∪ V))).trans
  have ha := h.cost_add N g (Z ∩ W) (U ∩ V)
  have hb := h.cost_add N g (Z ∪ W) (U ∪ V)
  have hc := h.cost_add N g Z U
  have hd := h.cost_add N g W V
  simp only [preimage_inter,preimage_union] at ha hb
  have hx := submod M f (Sum.inl ⁻¹' Z) (Sum.inl ⁻¹' W) U V
  have hy := submod N g (Sum.inr ⁻¹' Z) (Sum.inr ⁻¹' W) U V
  have hz := mod_card h.bound hU hV
  omega
end Face
end FM

namespace FM
open Matroid Set
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {M : Matroid α} {N : Matroid β}
  {f : ι → α} {g : ι → β} {k : ℕ} {U V : Set ι} {X : Set α} {Y : Set β}
  {D : Matroid (α ⊕ β)}

structure Amalgam (M : Matroid α) (N : Matroid β) (f : ι → α) (g : ι → β)
    (k : ℕ) (D : Matroid (α ⊕ β)) : Prop where
  left : Face M f k
  right : Face N g k
  ground : D.E = extSet M.E N.E
  high : ∀ A ⊆ M.E, ∀ B ⊆ N.E, ∀ U : Set ι,
    rk D (extSet A B) + min k U.ncard ≤ rk M (A ∪ f '' U) + rk N (B ∪ g '' U)
  low : ∀ A ⊆ M.E, ∀ B ⊆ N.E, ∃ U : Set ι, (U.ncard < k ∨ U = univ) ∧
    rk D (extSet A B) + min k U.ncard = rk M (A ∪ f '' U) + rk N (B ∪ g '' U)

lemma Face.amalgamate (h : Face M f k) (j : Face N g k) : ∃ D, Amalgam M N f g k D := by
  obtain ⟨D,hd,hr⟩ := (h.make_rank j).realize (extSet M.E N.E)
  have he (A : Set α) (B : Set β) (U : Set ι) :
      cost M N f g k (extSet A B) U + min k U.ncard =
        rk M (A ∪ f '' U) + rk N (B ∪ g '' U) := by
    have ht := h.cost_add N g (extSet A B) U
    rwa [show Sum.inl ⁻¹' extSet A B = A by ext; simp,
      show Sum.inr ⁻¹' extSet A B = B by ext; simp] at ht
  refine ⟨D,h,j,hd,?_,?_⟩
  · intro A ha B hb U
    rw [hr _ (extSet_subset.mpr ⟨ha,hb⟩),← he A B U]
    exact Nat.add_le_add_right (Face.weld_le _) _
  intro A ha B hb
  obtain ⟨U,hu,ht⟩ := h.optimal j (extSet A B)
  exact ⟨U,hu,by rw [hr _ (extSet_subset.mpr ⟨ha,hb⟩),ht,he]⟩

namespace Amalgam

omit [Fintype α] [Fintype β] [Fintype ι] in
lemma le (s : Amalgam M N f g k D) (ha : X ⊆ M.E) (hb : Y ⊆ N.E) :
    rk D (extSet X Y) ≤ rk M X + rk N Y := by
  simpa using s.high _ ha _ hb ∅

omit [Fintype ι] in
lemma left_rk (s : Amalgam M N f g k D) (ha : X ⊆ M.E) :
    rk D (Sum.inl '' X) = rk M X := by
  have ht := s.le ha (empty_subset _)
  obtain ⟨U,_,hu⟩ := s.low _ ha _ (empty_subset _)
  rw [extSet_empty_right,empty_union,s.right.rank] at hu
  rw [extSet_empty_right,rk_empty] at ht
  have hv := rk_mono M (subset_union_left : X ⊆ X ∪ f '' U)
  omega

omit [Fintype ι] in
lemma right_rk (s : Amalgam M N f g k D) (hb : Y ⊆ N.E) :
    rk D (Sum.inr '' Y) = rk N Y := by
  have ht := s.le (empty_subset _) hb
  obtain ⟨U,_,hu⟩ := s.low _ (empty_subset _) _ hb
  rw [extSet_empty_left,empty_union,s.left.rank] at hu
  rw [extSet_empty_left,rk_empty] at ht
  have hv := rk_mono N (subset_union_left : Y ⊆ Y ∪ g '' U)
  omega

omit [Fintype ι] in
lemma left_closure (s : Amalgam M N f g k D) (ha : X ⊆ M.E) {a : α} (h : a ∈ M.closure X) :
    Sum.inl a ∈ D.closure (Sum.inl '' X) := by
  have he := M.closure_subset_ground _ h
  have hm : Sum.inl a ∈ D.E := by rw [s.ground,left_mem_extSet];exact he
  rw [rk_mem hm,← image_insert_eq,s.left_rk (insert_subset he ha),s.left_rk ha,rk_insert_of_mem h]

omit [Fintype ι] in
lemma right_closure (s : Amalgam M N f g k D) (hb : Y ⊆ N.E) {a : β} (h : a ∈ N.closure Y) :
    Sum.inr a ∈ D.closure (Sum.inr '' Y) := by
  have he := N.closure_subset_ground _ h
  have hm : Sum.inr a ∈ D.E := by rw [s.ground,right_mem_extSet];exact he
  rw [rk_mem hm,← image_insert_eq,s.right_rk (insert_subset he hb),s.right_rk hb,rk_insert_of_mem h]

omit [Fintype ι] in
lemma identify (s : Amalgam M N f g k D) (i : ι) :
    Sum.inr (g i) ∈ D.closure {Sum.inl (f i)} := by
  have ha : {f i} ⊆ M.E := singleton_subset_iff.mpr (s.left.sub (mem_range_self _))
  have hb : {g i} ⊆ N.E := singleton_subset_iff.mpr (s.right.sub (mem_range_self _))
  have ht := s.high _ ha _ hb {i}
  have ho := s.left.rank {i}
  rw [image_singleton,image_singleton,union_self,union_self] at ht
  rw [image_singleton] at ho
  have hu := s.right.rank {i}
  rw [image_singleton] at hu
  have hm := s.left_rk ha
  rw [image_singleton] at hm
  have hf : extSet {f i} {g i} ⊆ D.E := by rw [s.ground];exact extSet_subset.mpr ⟨ha,hb⟩
  apply rk_span (X := {Sum.inl (f i)}) (by simp) hf _ (right_mem_extSet.mpr rfl)
  have hle := rk_mono D (show {Sum.inl (f i)} ⊆ extSet {f i} {g i} by simp)
  omega

omit [Fintype α] [Fintype β] [Fintype ι] in
lemma total (s : Amalgam M N f g k D) (hk : k ≤ (univ : Set ι).ncard) :
    rk D D.E + k = rk M M.E + rk N N.E := by
  rw [s.ground]
  have h (U : Set ι) : M.E ∪ f '' U = M.E :=
    union_eq_self_of_subset_right ((image_subset_range _ _).trans s.left.sub)
  have j (U : Set ι) : N.E ∪ g '' U = N.E :=
    union_eq_self_of_subset_right ((image_subset_range _ _).trans s.right.sub)
  have ht := s.high _ Subset.rfl _ Subset.rfl univ
  obtain ⟨U,_,hu⟩ := s.low _ Subset.rfl _ Subset.rfl
  rw [h,j,min_eq_left hk] at ht
  rw [h,j] at hu
  omega

end Amalgam
end FM

namespace FM
open Matroid Set
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι] {M : Matroid α} {N : Matroid β}
  {f : ι → α} {g : ι → β} {k : ℕ} {U : Set ι} {B : Set α} {C : Set β}
  {D : Matroid (α ⊕ β)}

lemma ext_card (X : Set α) (Y : Set β) : (extSet X Y).ncard = X.ncard + Y.ncard := by
  have hd : Disjoint (Sum.inl '' X : Set (α ⊕ β)) (Sum.inr '' Y) := by
    rw [disjoint_left]
    rintro _ ⟨a,_,rfl⟩ ⟨b,_,h⟩
    cases h
  rw [extSet,ncard_union_eq hd,ncard_image_of_injective _ Sum.inl_injective,
      ncard_image_of_injective _ Sum.inr_injective]

def Covers (M : Matroid α) (B J : Set α) : Prop :=
  ∀ v ∈ B, ∃ w ∈ J, v ∈ M.closure {w}

lemma Covers.shrink {A J : Set α} (h : Covers M B J) (ha : A ⊆ B) :
    ∃ T ⊆ J, T.ncard ≤ A.ncard ∧ A ⊆ M.closure T := by
  have hv (v : A) := h v (ha v.property)
  choose t ht hc using hv
  refine ⟨range t,range_subset_iff.mpr ht,?_,?_⟩
  · rw [← image_univ]
    exact (ncard_image_le (Set.toFinite _)).trans (by rw [ncard_univ]; exact le_rfl)
  exact fun a hh => M.closure_mono (singleton_subset_iff.mpr (mem_range_self (f := t) ⟨a,hh⟩)) (hc ⟨a,hh⟩)

omit [Fintype α] in
lemma Covers.spans {J : Set α} (h : Covers M B J) : B ⊆ M.closure J := by
  intro v hv
  obtain ⟨w,hw,ht⟩ := h v hv
  exact M.closure_mono (singleton_subset_iff.mpr hw) ht

lemma Amalgam.basis (s : Amalgam M N f g k D) (hb : M.IsBase B) (hc : N.IsBase C)
    (hU : U.ncard = k) (h₁ : f '' U ⊆ B) (h₂ : g '' U ⊆ C) :
    ∃ J ⊆ extSet B C, D.IsBase J ∧ Covers D (extSet B C) J := by
  let J := extSet B (C \ g '' U)
  have hj : J ⊆ extSet B C := extSet_subset.mpr ⟨Subset.rfl,sdiff_subset⟩
  have hk : J ⊆ D.E := by
    rw [s.ground]
    exact hj.trans (extSet_subset.mpr ⟨hb.subset_ground,hc.subset_ground⟩)
  have hp : Covers D (extSet B C) J := by
    intro z hz
    by_cases he : z ∈ J
    · exact ⟨z,he,D.subset_closure _ (singleton_subset_iff.mpr (hk he)) (mem_singleton _)⟩
    rcases hz with ⟨a,ha,rfl⟩|⟨b,ha,rfl⟩
    · exact (he (left_mem_extSet.mpr ha)).elim
    have hg : b ∈ g '' U := by_contra fun hn => he (right_mem_extSet.mpr ⟨ha,hn⟩)
    obtain ⟨i,hi,rfl⟩ := hg
    exact ⟨Sum.inl (f i),left_mem_extSet.mpr (h₁ (mem_image_of_mem _ hi)),s.identify i⟩
  have htotal : D.E ⊆ D.closure J := by
    apply subset_trans _ (closure_subset_closure_of_subset_closure hp.spans)
    rw [s.ground]
    rintro _ (⟨a,ha,rfl⟩|⟨b,he,rfl⟩)
    · exact D.closure_mono subset_union_left (s.left_closure hb.subset_ground (by rwa [hb.closure_eq]))
    exact D.closure_mono subset_union_right (s.right_closure hc.subset_ground (by rwa [hc.closure_eq]))
  have hnk : k ≤ (univ : Set ι).ncard := hU.symm.le.trans (ncard_le_ncard (subset_univ _))
  have hcard : (g '' U).ncard = k := by
    have ht := rk_le_card N (g '' U)
    rw [s.right.rank,hU,min_self] at ht
    exact le_antisymm ((ncard_image_le (Set.toFinite _)).trans hU.le) ht
  have hr := s.total hnk
  rw [rk_basis hb.isBasis_ground,rk_basis hc.isBasis_ground] at hr
  have hh := ncard_sdiff_add_ncard_of_subset h₂
  rw [hcard] at hh
  have he : rk D D.E = J.ncard := by unfold J; rw [ext_card]; omega
  have hm := rk_mono D htotal
  rw [rk_closure] at hm
  exact ⟨J,hj,rk_spanning_base hk he (rk_indep.mpr (le_antisymm (rk_le_card _ _) (he ▸ hm))),hp⟩
end FM

namespace FM
open Matroid Set
variable {α γ : Type} [Fintype α] [Fintype γ] {M : Matroid α} {N : Matroid γ}
  {g : α → γ} {K : Set γ} {H : Set α}

/-- A frame in which some redundant parallel copies of basis elements may be present. -/
structure Framing (M : Matroid α) (N : Matroid γ) (g : α → γ) (K : Set γ) : Prop where
  inj : Function.Injective g
  ground : MapsTo g M.E N.E
  rank : ∀ A ⊆ M.E, rk N (g '' A) = rk M A
  basis : ∃ J ⊆ K, N.IsBase J ∧ Covers N K J
  small : ∀ e ∈ M.E, ∃ S ⊆ K, S.ncard ≤ 2 ∧ g e ∈ N.closure S

namespace Framing

lemma rep (h : Framing M N g K) :
    ∃ (β : Type) (_ : Fintype β) (R : Rep M β),
      (∀ e ∈ M.E, ∀ S ⊆ K, g e ∈ N.closure S → (R.supp e).ncard ≤ S.ncard) ∧
      (Disjoint K (N.closure (g '' M.E)) → R.Bal M.E) := by
  classical
  obtain ⟨J,hj,hB,hc⟩ := h.basis
  have hu (e : α) (S : Set γ) (hs : S ⊆ K) (hx : g e ∈ N.closure S) :
      ∃ U : Set J, U.ncard ≤ S.ncard ∧ g e ∈ N.closure (Subtype.val '' U) := by
    obtain ⟨T,ht,hn,ha⟩ := hc.shrink hs
    let U := (Subtype.val : J → γ) ⁻¹' T
    have hU : Subtype.val '' U = T := by
      unfold U
      rw [image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact ht)]
    refine ⟨U,?_,?_⟩
    · rw [← ncard_image_of_injective U Subtype.val_injective,hU]
      exact hn
    rw [hU]
    exact closure_subset_closure_of_subset_closure ha hx
  have hp : Presentation M N g (Subtype.val : J → γ) := by
    refine ⟨by rw [Subtype.range_coe];exact hB,Subtype.val_injective,h.ground,?_,?_⟩
    · intro A ha
      rw [and_iff_left h.inj.injOn,rk_indep,rk_indep,h.rank _ ha,ncard_image_of_injective _ h.inj]
    intro e he
    obtain ⟨S,hs,hn,hx⟩ := h.small e he
    obtain ⟨U,ht,hv⟩ := hu e S hs hx
    exact ⟨U,ht.trans hn,hv⟩
  obtain ⟨R,hr,hg⟩ := hp.rep
  refine ⟨J,inferInstance,R,?_,?_⟩
  · intro e he S hs hx
    obtain ⟨U,ht,hv⟩ := hu e S hs hx
    exact (ncard_le_ncard ((hr e he U).mpr hv)).trans ht
  intro hd
  exact eq_empty_of_forall_notMem (fun v hv => disjoint_left.mp hd (hj v.property) ((hg v).mp hv))

lemma graphic (h : Framing M N g K) (hd : Disjoint K (N.closure (g '' M.E))) : Graphic M := by
  obtain ⟨β,inst,R,_,hr⟩ := h.rep
  exact ⟨β,inst,R,fun v => show v ∉ R.grounds M.E by rw [show R.grounds M.E = ∅ from hr hd]; simp⟩

lemma marked (h : Framing M N g K) (hs : H ⊆ M.E) (hm : ∀ e ∈ H, M.Indep {e})
    (ht : ∀ e ∈ H, ∃ S ⊆ K, S.ncard ≤ 1 ∧ g e ∈ N.closure S) : Marked M H := by
  obtain ⟨β,inst,R,hr,_⟩ := h.rep
  refine ⟨hs,β,inst,R,?_⟩
  intro e he
  obtain ⟨S,hS,hc,hx⟩ := ht _ he
  have hu := (hr _ (hs he) S hS hx).trans hc
  have hv := (R.supp_nonempty e).mp (hm _ he)
  rcases (ncard_le_one_iff_eq (Set.toFinite _)).mp hu with he|k
  · exact (hv.ne_empty he).elim
  exact k

end Framing
end FM

namespace FM
open Matroid Set
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
    {M P Q : Matroid α} {R : Rep P β} {S : Rep Q γ}
    {D : Matroid ((α ⊕ β) ⊕ (α ⊕ γ))}
    {X Y H : Set α} {k : ℕ} {f : ι → α ⊕ β} {g : ι → α ⊕ γ}

def pick (β γ : Type) (X : Set α) [DecidablePred (· ∈ X)] (e : α) :
    (α ⊕ β) ⊕ (α ⊕ γ) :=
  if e ∈ X then Sum.inl (Sum.inl e) else Sum.inr (Sum.inl e)

omit [Fintype α] [Fintype β] [Fintype γ] in
lemma pick_inj [DecidablePred (· ∈ X)] : Function.Injective (pick β γ X) := by
  intro a b
  unfold pick
  split_ifs <;> simp

omit [Fintype α] [Fintype β] [Fintype γ] in
lemma pick_image [DecidablePred (· ∈ X)] (A : Set α) (ha : A ⊆ X ∪ Y) (hd : Disjoint X Y) :
    pick β γ X '' A = extSet (Sum.inl '' (A ∩ X)) (Sum.inl '' (A ∩ Y)) := by
  apply Subset.antisymm
  · rintro _ ⟨e,he,rfl⟩
    by_cases hx : e ∈ X
    · simpa only [pick,if_pos hx,left_mem_extSet] using
        (mem_image_of_mem (Sum.inl : α → α ⊕ β) (show e ∈ A ∩ X from ⟨he,hx⟩))
    have hy := (ha he).resolve_left hx
    simpa only [pick,if_neg hx,right_mem_extSet] using
        (mem_image_of_mem (Sum.inl : α → α ⊕ γ) (show e ∈ A ∩ Y from ⟨he,hy⟩))
  rintro _ (⟨_,⟨e,⟨he,hx⟩,rfl⟩,rfl⟩|⟨_,⟨e,⟨he,hy⟩,rfl⟩,rfl⟩)
  · exact ⟨e,he,if_pos hx⟩
  exact ⟨e,he,if_neg (disjoint_right.mp hd hy)⟩

structure Joined (M : Matroid α) (X Y : Set α) (R : Rep P β) (S : Rep Q γ)
    (D : Matroid ((α ⊕ β) ⊕ (α ⊕ γ))) : Prop where
  ground : X ∪ Y = M.E
  disj : Disjoint X Y
  left : X ⊆ P.E
  right : Y ⊆ Q.E
  data : D.E = extSet R.N.E S.N.E
  rank : ∀ A ⊆ X, ∀ B ⊆ Y, rk D (extSet (Sum.inl '' A) (Sum.inl '' B)) = rk M (A ∪ B)
  basis : ∃ J ⊆ extSet (joints α β) (joints α γ), D.IsBase J ∧
    Covers D (extSet (joints α β) (joints α γ)) J
  cl : ∀ e ∈ X, Sum.inl (Sum.inl e) ∈ D.closure (Sum.inl '' (Sum.inr '' R.supp e))
  cr : ∀ e ∈ Y, Sum.inr (Sum.inl e) ∈ D.closure (Sum.inr '' (Sum.inr '' S.supp e))

namespace Joined
variable [DecidablePred (· ∈ X)]
omit [Fintype α] [Fintype β] [Fintype γ] in
lemma size (h : Joined M X Y R S D) {e : α} (he : e ∈ M.E) {n : ℕ}
    (hl : e ∈ X → (R.supp e).ncard ≤ n) (hr : e ∈ Y → (S.supp e).ncard ≤ n) :
    ∃ T ⊆ extSet (joints α β) (joints α γ), T.ncard ≤ n ∧ pick β γ X e ∈ D.closure T := by
  rw [← h.ground] at he
  rcases he with hx|hy
  · refine ⟨Sum.inl '' (Sum.inr '' R.supp e),?_,?_,by rw [pick,if_pos hx];exact h.cl _ hx⟩
    · exact (image_mono (image_subset_range _ _)).trans subset_union_left
    rw [ncard_image_of_injective _ Sum.inl_injective,ncard_image_of_injective _ Sum.inr_injective]
    exact hl hx
  refine ⟨Sum.inr '' (Sum.inr '' S.supp e),?_,?_,?_⟩
  · exact (image_mono (image_subset_range _ _)).trans subset_union_right
  · rw [ncard_image_of_injective _ Sum.inr_injective,ncard_image_of_injective _ Sum.inr_injective]
    exact hr hy
  rw [pick,if_neg (disjoint_right.mp h.disj hy)]
  exact h.cr _ hy

omit [Fintype α] [Fintype β] [Fintype γ] in
lemma framing (h : Joined M X Y R S D) :
    Framing M D (pick β γ X) (extSet (joints α β) (joints α γ)) := by
  refine ⟨pick_inj,?_,?_,h.basis,fun e he =>
    h.size he (fun _ => R.supp_ncard e) (fun _ => S.supp_ncard e)⟩
  · intro e he
    rw [h.data,pick]
    rw [← h.ground] at he
    split
    · rename_i hx
      exact left_mem_extSet.mpr (R.left_ground.mpr (h.left hx))
    rename_i hx
    exact right_mem_extSet.mpr (S.left_ground.mpr (h.right (he.resolve_left hx)))
  intro A ha
  have hs : A ⊆ X ∪ Y := h.ground.symm ▸ ha
  rw [pick_image A hs h.disj,h.rank _ inter_subset_right _ inter_subset_right,
    show A ∩ X ∪ A ∩ Y = A by grind]

end Joined
end FM

namespace FM
open Matroid Set
variable {α β γ ι : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype ι]
    {M P Q : Matroid α} {R : Rep P β} {S : Rep Q γ}
    {D : Matroid ((α ⊕ β) ⊕ (α ⊕ γ))}
    {X Y H : Set α} {k : ℕ} {f : ι → α ⊕ β} {g : ι → α ⊕ γ}

lemma Joined.marked_zero (h : Joined M X Y R S D) :
    Marked M ∅ := by
  classical
  exact h.framing.marked (empty_subset _) (by simp) (by simp)

lemma Joined.marked (h : Joined M X Y R S D) (hm : Conn M) (hc : 2 ≤ M.E.ncard)
    (hh : H ⊆ M.E) (hl : ∀ e ∈ H ∩ X, ∃ v, R.supp e = {v})
    (hr : ∀ e ∈ H ∩ Y, ∃ v, S.supp e = {v}) : Marked M H := by
  classical
  refine h.framing.marked hh (fun e he => conn_indep hm hc (hh he)) ?_
  intro e he
  apply h.size (hh he)
  · intro hx
    obtain ⟨v,hv⟩ := hl e ⟨he,hx⟩
    simp [hv]
  intro hy
  obtain ⟨v,hv⟩ := hr e ⟨he,hy⟩
  simp [hv]

lemma Joined.graphic (h : Joined M X Y R S D)
    (hd : Disjoint (extSet (joints α β) (joints α γ))
      (D.closure (extSet (Sum.inl '' X) (Sum.inl '' Y)))) : Graphic M := by
  classical
  apply h.framing.graphic
  have hx : X ⊆ M.E := h.ground ▸ subset_union_left
  have hy : Y ⊆ M.E := h.ground ▸ subset_union_right
  rw [pick_image _ h.ground.symm.subset h.disj,inter_eq_self_of_subset_right hx,
    inter_eq_self_of_subset_right hy]
  exact hd

lemma Amalgam.joined (h : Amalgam R.N S.N f g k D) (hg : X ∪ Y = M.E) (hd : Disjoint X Y)
    (hx : X ⊆ P.E) (hy : Y ⊆ Q.E) {U : Set ι} (hU : U.ncard = k)
    (h₁ : f '' U ⊆ joints α β) (h₂ : g '' U ⊆ joints α γ)
    (hr : ∀ A ⊆ X, ∀ B ⊆ Y, rk D (extSet (Sum.inl '' A) (Sum.inl '' B)) = rk M (A ∪ B)) :
    Joined M X Y R S D := by
  refine ⟨hg,hd,hx,hy,h.ground,hr,h.basis R.base S.base hU h₁ h₂,?_,?_⟩
  · intro e he
    exact h.left_closure ((image_subset_range _ _).trans R.base.subset_ground) (R.supp_span (hx he))
  intro e he
  exact h.right_closure ((image_subset_range _ _).trans S.base.subset_ground) (S.supp_span (hy he))

lemma empty_face (M : Matroid α) : Face M (Empty.elim : Empty → α) 0 := by
  refine ⟨by decide,?_,?_⟩
  · rintro _ ⟨e,_⟩
    cases e
  intro U
  rw [show U = ∅ from (by ext e; cases e),image_empty]
  simp [rk_empty]

lemma component_join (hx : X ⊆ M.E) (ho : sep M X = 0)
    (h : Marked (M ↾ X) ∅) (j : Marked (M ↾ (M.E \ X)) ∅) : Marked M ∅ := by
  obtain ⟨_,β,inst,R,_⟩ := h
  obtain ⟨_,γ,inst',S,_⟩ := j
  obtain ⟨D,hd⟩ := (empty_face R.N).amalgamate (empty_face S.N)
  have hjoin : Joined M X (M.E \ X) R S D := by
    apply hd.joined (union_sdiff_cancel hx) disjoint_sdiff_right Subset.rfl Subset.rfl
      (U := ∅) (ncard_empty _) (by simp) (by simp)
    intro A ha B hb
    have ht := overlap_mono M ha hb
    rw [← sep_eq_overlap _ hx,ho] at ht
    have hm := overlap_add M A B
    have ha' : Sum.inl '' A ⊆ R.N.E := by rintro _ ⟨e,he,rfl⟩;exact R.left_ground.mpr (ha he)
    have hb' : Sum.inl '' B ⊆ S.N.E := by rintro _ ⟨e,he,rfl⟩;exact S.left_ground.mpr (hb he)
    obtain ⟨U,_,hu⟩ := hd.low _ ha' _ hb'
    rw [show U = ∅ from (by ext e; cases e),image_empty,image_empty,union_empty,union_empty,
      R.rk_left,S.rk_left,rk_restrict M ha,rk_restrict M hb] at hu
    omega
  exact hjoin.marked_zero
end FM

namespace FM
open Matroid Set
variable {α : Type} [Fintype α] {M : Matroid α}

lemma rank_uniform (n : ℕ) : RankFn (fun A : Set α => min n A.ncard) := by
  refine ⟨fun _ => min_le_right _ _,fun _ _ h => min_le_min le_rfl (ncard_le_ncard h),?_⟩
  intro X Y
  have h := ncard_union_add_ncard_inter X Y
  have hl := ncard_le_ncard (inter_subset_left : X ∩ Y ⊆ X)
  have hr := ncard_le_ncard (inter_subset_right : X ∩ Y ⊆ Y)
  omega

omit [Fintype α] in
lemma base_covers {B : Set α} (hb : M.IsBase B) : Covers M B B :=
  fun b h => ⟨b,h,M.subset_closure _ (singleton_subset_iff.mpr (hb.subset_ground h)) (mem_singleton _)⟩

lemma tiny_graphic (hc : M.E.ncard ≤ 1) : Graphic M := by
  by_cases h : rk M M.E = 0
  · have hb : M.IsBase ∅ := rk_spanning_base (empty_subset _) (by simp [h]) M.empty_indep
    have hp : Framing M M id ∅ := by
      refine ⟨Function.injective_id,fun _ he => he,by simp,⟨∅,Subset.rfl,hb,base_covers hb⟩,?_⟩
      intro e he
      exact ⟨∅,Subset.rfl,by simp,by rw [hb.closure_eq]; exact he⟩
    exact hp.graphic (by simp)
  have hi : M.Indep M.E := rk_indep.mpr (by have := rk_le_card M M.E; omega)
  let B := joints α Bool
  let G := extSet M.E (univ : Set Bool)
  have hb : B.ncard = 2 := by
    unfold B joints
    rw [ncard_range_of_injective Sum.inr_injective,Nat.card_eq_fintype_card]
    decide
  have hs : B ⊆ G := by rintro _ ⟨v,rfl⟩; simp [G]
  obtain ⟨N,hn,hr⟩ := (rank_uniform 2).realize G
  have hB : N.IsBase B := by
    have ht := ncard_le_ncard hs
    refine rk_spanning_base (hn.symm ▸ hs) ?_ ?_
    · rw [hn,hr _ Subset.rfl];omega
    rw [rk_indep,hr _ hs,hb]
    decide
  have ha : Sum.inl '' M.E ⊆ G := subset_union_left
  have hp : Framing M N Sum.inl B := by
    refine ⟨Sum.inl_injective,?_,?_,⟨B,Subset.rfl,hB,base_covers hB⟩,?_⟩
    · intro e he
      rw [hn]
      exact ha (mem_image_of_mem _ he)
    · intro A hA
      rw [hr _ ((image_mono hA).trans ha),ncard_image_of_injective _ Sum.inl_injective,
          rk_indep.mp (hi.subset hA)]
      have := ncard_le_ncard hA
      omega
    intro e he
    exact ⟨B,Subset.rfl,hb.le,by rw [hB.closure_eq,hn];exact ha (mem_image_of_mem _ he)⟩
  apply hp.graphic
  refine disjoint_left.mpr ?_
  rintro _ ⟨v,rfl⟩ hv
  have hv' : Sum.inr v ∉ (Sum.inl '' M.E : Set (α ⊕ Bool)) := by simp
  have hg := insert_subset (hs (right_joint v)) ha
  have he := rk_insert_of_mem hv
  rw [hr _ hg,hr _ ha,ncard_insert_of_notMem hv',ncard_image_of_injective _ Sum.inl_injective] at he
  omega
end FM

namespace FM
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} {R : Rep M β}
  {p : α} {k : ℕ}

structure Chart (R : Rep M β) (p : α) (k : ℕ) where
  mem : p ∈ M.E
  pos : 1 ≤ k
  coord : Fin k → β
  inj : Function.Injective coord
  image : range coord = R.supp p

namespace Chart

omit [Fintype α] [Fintype β] in
lemma exists_of_card (hp : M.Indep {p}) (he : (R.supp p).ncard = k) :
    Nonempty (Chart R p k) := by
  classical
  let : Fintype (R.supp p) := (R.supp_finite p).fintype
  have ht : Fintype.card (R.supp p) = k := by rw [← Nat.card_eq_fintype_card];exact he
  let t := (Fintype.equivFinOfCardEq ht).symm
  have hn := (R.supp_nonempty p).mp hp
  have hk : 1 ≤ k := he ▸ hn.ncard_pos (hs := R.supp_finite p)
  refine ⟨hp.subset_ground (mem_singleton _),hk,fun i => (t i).val,
    Subtype.val_injective.comp t.injective,?_⟩
  ext v
  constructor
  · rintro ⟨i,rfl⟩; exact (t i).property
  intro hv
  obtain ⟨i,hi⟩ := t.surjective ⟨v,hv⟩
  exact ⟨i,congrArg Subtype.val hi⟩

variable (c : Chart R p k)
include c

def point : Option (Fin k) → α ⊕ β
  | none => Sum.inl p
  | some i => Sum.inr (c.coord i)

omit [Fintype α] [Fintype β] in
lemma card : (R.supp p).ncard = k := by
  rw [← c.image,ncard_range_of_injective c.inj,Nat.card_eq_fintype_card,Fintype.card_fin]

omit [Fintype α] [Fintype β] in
lemma bound : k ≤ 2 := c.card ▸ R.supp_ncard p

omit [Fintype α] [Fintype β] in
lemma some_image (A : Set (Fin k)) :
    c.point '' (some '' A) = Sum.inr '' (c.coord '' A) := by rw [image_image,image_image]; rfl

omit [Fintype α] [Fintype β] in
lemma corners : c.point '' range some = Sum.inr '' R.supp p := by
  rw [← image_univ,c.some_image,image_univ,c.image]

omit [Fintype α] [Fintype β] in
lemma all : c.point '' univ = insert (Sum.inl p) (Sum.inr '' R.supp p) := by
  rw [show (univ : Set (Option (Fin k))) = insert none (range some) from by
        ext i; cases i <;> simp,
      image_insert_eq,c.corners]
  rfl

lemma rank_some (A : Set (Fin k)) : rk R.N (c.point '' (some '' A)) = A.ncard := by
  rw [c.some_image,rk_indep.mp (R.vert_indep _),ncard_image_of_injective _ Sum.inr_injective,
      ncard_image_of_injective _ c.inj]

lemma face : Face R.N c.point k := by
  refine ⟨c.bound,?_,?_⟩
  · rintro _ ⟨_|i,rfl⟩
    · exact R.left_ground.mpr c.mem
    exact R.base.subset_ground (right_joint (c.coord i))
  intro U
  let A := some ⁻¹' U
  have hA : A.ncard ≤ k := by
    simpa [Nat.card_eq_fintype_card] using ncard_le_ncard (subset_univ A)
  by_cases hn : none ∈ U
  swap
  · have hu : U = some '' A := by ext i;cases i <;> simp [A,hn]
    rw [hu,c.rank_some,ncard_image_of_injective _ (show Function.Injective (@some (Fin k)) from fun _ _ h => Option.some.inj h),min_eq_right hA]
  have hu : U = insert none (some '' A) := by ext i;cases i <;> simp [A,hn]
  rw [hu,image_insert_eq,ncard_insert_of_notMem (by simp),
    ncard_image_of_injective _ (show Function.Injective (@some (Fin k)) from fun _ _ h => Option.some.inj h)]
  change rk R.N (insert (Sum.inl p) _) = _
  by_cases he : R.supp p ⊆ c.coord '' A
  · have ht := ncard_le_ncard he
    rw [c.card,ncard_image_of_injective _ c.inj] at ht
    rw [rk_insert_of_mem (by rw [c.some_image];exact (R.supp_closure c.mem).mpr he),
      c.rank_some]
    omega
  have hv : A.ncard < k := by
    have hs : c.coord '' A ⊆ R.supp p := c.image ▸ image_subset_range _ _
    have ht := ncard_lt_ncard (show c.coord '' A ⊂ R.supp p from ⟨hs,he⟩)
    rwa [ncard_image_of_injective _ c.inj,c.card] at ht
  have hcl : Sum.inl p ∈ R.N.E \ R.N.closure (c.point '' (some '' A)) := by
    rw [c.some_image]
    exact ⟨R.left_ground.mpr c.mem,mt (R.supp_closure c.mem).mp he⟩
  rw [rk_insert hcl,c.rank_some]
  omega

end Chart
end FM

namespace FM
open Matroid Set
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {P Q : Matroid α} {R : Rep P β} {S : Rep Q γ}
    {D : Matroid ((α ⊕ β) ⊕ (α ⊕ γ))}
    {p q : α} {k : ℕ} {c : Chart R p k} {d : Chart S q k}
    {A : Set (α ⊕ β)} {B : Set (α ⊕ γ)}

def Clear (R : Rep P β) (p : α) (A : Set (α ⊕ β)) :=
  ∀ v : β, Sum.inr v ∉ R.N.closure (insert (Sum.inl p) A)

omit [Fintype α] [Fintype β] in
lemma Rep.is_clear (R : Rep P β) (h : R.Bal P.E) {X : Set α} (hx : X ⊆ P.E) (hp : p ∈ P.E) :
    Clear R p (Sum.inl '' X) := by
  intro v hv
  have ht : v ∈ R.grounds P.E :=
    R.N.closure_mono (insert_subset (mem_image_of_mem _ hp) (image_mono hx)) hv
  rw [show R.grounds P.E = ∅ from h] at ht
  exact ht

lemma Chart.add_joint (c : Chart R p k) (ha : Clear R p A) (i : Fin k)
    {U : Set (Option (Fin k))} (h : some i ∈ U) :
    rk R.N A + 1 ≤ rk R.N (A ∪ c.point '' U) := by
  have ht := ha (c.coord i)
  have hv : Sum.inr (c.coord i) ∈ R.N.E \ R.N.closure A :=
    ⟨R.base.subset_ground (right_joint _),fun hh =>
      ht (R.N.closure_mono (subset_insert _ _) hh)⟩
  rw [← rk_insert hv]
  exact rk_mono _ (insert_subset (Or.inr (mem_image_of_mem _ h)) subset_union_left)

lemma Chart.add_both (c : Chart R p k) (ha : Clear R p A)
    {U : Set (Option (Fin k))} (h : U = univ) :
    rk R.N (insert (Sum.inl p) A) + 1 ≤ rk R.N (A ∪ c.point '' U) := by
  let i : Fin k := ⟨0,c.pos⟩
  have hv : Sum.inr (c.coord i) ∈ R.N.E \ R.N.closure (insert (Sum.inl p) A) :=
    ⟨R.base.subset_ground (right_joint _),ha _⟩
  rw [← rk_insert hv,h]
  exact rk_mono _ (insert_subset (Or.inr (mem_image_of_mem _ (mem_univ (some i))))
    (insert_subset (Or.inr (mem_image_of_mem _ (mem_univ none))) subset_union_left))

lemma Amalgam.mixed (s : Amalgam R.N S.N c.point d.point k D) (ha : A ⊆ R.N.E)
    (hb : B ⊆ S.N.E) (hc : k = 1 ∨ Clear R p A ∨ Clear S q B) :
    rk D (extSet A B) = min (rk R.N A + rk S.N B)
      (rk R.N (insert (Sum.inl p) A) + rk S.N (insert (Sum.inl q) B) - 1) := by
  have h₁ := s.le ha hb
  have h₂ := s.high _ ha _ hb {none}
  rw [image_singleton,image_singleton,union_comm A,union_comm B,singleton_union,singleton_union,
    ncard_singleton,min_eq_right c.pos] at h₂
  change _ + 1 ≤ rk R.N (insert (Sum.inl p) A) + rk S.N (insert (Sum.inl q) B) at h₂
  apply le_antisymm (le_min h₁ (by omega))
  obtain ⟨U,hn,hu⟩ := s.low _ ha _ hb
  have hk := c.bound
  have hl := rk_mono R.N (subset_union_left : A ⊆ A ∪ c.point '' U)
  have hr := rk_mono S.N (subset_union_left : B ⊆ B ∪ d.point '' U)
  by_cases he : none ∈ U
  · have h₃ := rk_mono R.N (show insert (Sum.inl p) A ⊆ A ∪ c.point '' U from
      insert_subset (Or.inr (mem_image_of_mem _ he)) subset_union_left)
    have h₄ := rk_mono S.N (show insert (Sum.inl q) B ⊆ B ∪ d.point '' U from
      insert_subset (Or.inr (mem_image_of_mem _ he)) subset_union_left)
    rcases hn with hn | hn
    · omega
    rcases hc with hc|hc|hc
    · omega
    · have := c.add_both hc hn
      omega
    have := d.add_both hc hn
    omega
  have ht : U.ncard < k := hn.resolve_right (by rintro rfl; exact he (mem_univ _))
  rcases U.eq_empty_or_nonempty with rfl|⟨_|i,hi⟩
  · rw [ncard_empty] at hu
    omega
  · exact (he hi).elim
  have hp := (show U.Nonempty from ⟨some i,hi⟩).ncard_pos
  rcases hc with hc|hc|hc
  · omega
  · have := c.add_joint hc i hi
    omega
  have := d.add_joint hc i hi
  omega

end FM

namespace FM
open Matroid Set
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {M P Q : Matroid α} {R : Rep P β} {S : Rep Q γ}
    {D : Matroid ((α ⊕ β) ⊕ (α ⊕ γ))}
    {p q : α} {k : ℕ} {c : Chart R p k} {d : Chart S q k}
    {A : Set (α ⊕ β)} {B : Set (α ⊕ γ)} {X Y : Set α}

omit [Fintype α] [Fintype β] in
lemma Rep.left_sub (R : Rep P β) (ha : X ⊆ P.E) : Sum.inl '' X ⊆ R.N.E := by
  rintro _ ⟨e,he,rfl⟩
  exact R.left_ground.mpr (ha he)

lemma Side.sum_rk (s : Side M X Y p P) (t : Side M Y X q Q)
    {I J : Set α} (hi : I ⊆ X) (hj : J ⊆ Y) :
    rk M (I ∪ J) = min (rk P I + rk Q J) (rk P (insert p I) + rk Q (insert q J) - 1) := by
  have hu := s.cut.mix hi hj
  have hv := s.add _ hi
  have hw := t.add _ hj
  rw [overlap_comm] at hw
  rw [s.keep _ hi,t.keep _ hj]
  have ht := s.cut.le hi Subset.rfl
  have ha := s.cut.le Subset.rfl hj
  omega

lemma Amalgam.chart_join (a : Amalgam R.N S.N c.point d.point k D)
    (s : Side M X Y p P) (t : Side M Y X q Q) (h : k = 1 ∨ R.Bal P.E ∨ S.Bal Q.E) :
    Joined M X Y R S D := by
  apply a.joined s.cut.ground s.cut.disj s.incl t.incl (U := range some)
  · rw [ncard_range_of_injective (show Function.Injective (@some (Fin k)) from
      fun _ _ h => Option.some.inj h),Nat.card_eq_fintype_card,Fintype.card_fin]
  · rw [c.corners]; exact image_subset_range _ _
  · rw [d.corners]; exact image_subset_range _ _
  intro I hi J hj
  have hx := hi.trans s.incl
  have hy := hj.trans t.incl
  have h₁ := R.left_sub hx
  have h₂ := S.left_sub hy
  have ht : k = 1 ∨ Clear R p (Sum.inl '' I) ∨ Clear S q (Sum.inl '' J) :=
    h.imp id (Or.imp (fun u => R.is_clear u hx c.mem) (fun u => S.is_clear u hy d.mem))
  rw [a.mixed h₁ h₂ ht,← image_insert_eq,← image_insert_eq,R.rk_left,R.rk_left,
    S.rk_left,S.rk_left,s.sum_rk t hi hj]

lemma Clear.inc (h : Clear R p A) (v : β) :
    rk R.N (insert (Sum.inr v) A) = rk R.N A + 1 ∧
    rk R.N (insert (Sum.inl p) (insert (Sum.inr v) A)) =
      rk R.N (insert (Sum.inl p) A) + 1 := by
  have h₁ := R.base.subset_ground (right_joint (α := α) v)
  rw [insert_comm (Sum.inl p)]
  exact ⟨rk_insert ⟨h₁,fun t => h v (R.N.closure_mono (subset_insert _ _) t)⟩,rk_insert ⟨h₁,h v⟩⟩

lemma Amalgam.bal (a : Amalgam R.N S.N c.point d.point k D)
    (ha : A ⊆ R.N.E) (hb : B ⊆ S.N.E) (hr : Clear R p A) (hs : Clear S q B) :
    Disjoint (extSet (joints α β) (joints α γ)) (D.closure (extSet A B)) := by
  have h := a.mixed ha hb (Or.inr (Or.inl hr))
  have h₁ := rk_insert_le R.N A (Sum.inl p)
  have h₂ := rk_insert_le S.N B (Sum.inl q)
  have h₃ : 1 ≤ rk R.N (insert (Sum.inl p) A) := by
    have hv := c.face.rank {none}
    rw [ncard_singleton,min_eq_right c.pos,image_singleton] at hv
    exact hv.ge.trans (rk_mono R.N (singleton_subset_iff.mpr (mem_insert _ _)))
  apply disjoint_left.mpr
  rintro _ (⟨_,⟨v,rfl⟩,rfl⟩|⟨_,⟨w,rfl⟩,rfl⟩) hv
  · have ht := rk_insert_of_mem hv
    rw [show insert (Sum.inl (Sum.inr v)) (extSet A B) = extSet (insert (Sum.inr v) A) B from by
      rw [extSet,extSet,image_insert_eq,insert_union]] at ht
    have hi := a.mixed (insert_subset (R.base.subset_ground (right_joint v)) ha)
      hb (Or.inr (Or.inr hs))
    rw [(hr.inc v).1,(hr.inc v).2] at hi
    omega
  have ht := rk_insert_of_mem hv
  rw [show insert (Sum.inr (Sum.inr w)) (extSet A B) = extSet A (insert (Sum.inr w) B) from by
      rw [extSet,extSet,image_insert_eq,union_insert]] at ht
  have hi := a.mixed ha (insert_subset (S.base.subset_ground (right_joint w)) hb)
    (Or.inr (Or.inl hr))
  rw [(hs.inc w).1,(hs.inc w).2] at hi
  omega

omit [Fintype α] in
lemma Rep.bal_card (R : Rep P β) (hr : R.Bal P.E) (he : P.Indep {p}) : (R.supp p).ncard = 2 := by
  have hl := R.supp_ncard p
  by_contra! h
  have hs := (R.supp_nonempty p).mp he
  have h₁ := hs.ncard_pos
  obtain ⟨v,hv⟩ := ncard_eq_one.mp (show (R.supp p).ncard = 1 by omega)
  have hmem := he.subset_ground (mem_singleton _)
  have ht := R.supp_span hmem
  rw [hv,image_singleton] at ht
  have hu : Sum.inl p ∉ R.N.closure ∅ := by
    intro ht'
    have := (R.supp_closure (U := ∅) hmem).mp (by simpa using ht')
    exact hs.ne_empty (subset_empty_iff.mp this)
  have hw := (closure_exchange (M := R.N) (e := Sum.inl p) (f := Sum.inr v) (X := ∅) ⟨by simpa using ht,hu⟩).1
  rw [insert_empty_eq] at hw
  have hy : v ∈ R.grounds P.E :=
    R.N.closure_mono (singleton_subset_iff.mpr (mem_image_of_mem _ hmem)) hw
  rw [show R.grounds P.E = ∅ from hr] at hy
  exact hy

lemma graphic_join (_hm : Conn M) (s : Side M X Y p P) (t : Side M Y X q Q)
    (hp : Graphic P) (hq : Graphic Q) : Graphic M := by
  obtain ⟨β,inst,R,h⟩ := hp
  obtain ⟨γ,inst',S,j⟩ := hq
  have hr : R.Bal P.E := eq_empty_of_forall_notMem h
  have hs : S.Bal Q.E := eq_empty_of_forall_notMem j
  have hi : P.Indep {p} := rk_indep.mpr (by rw [s.rank_port,ncard_singleton])
  have hj : Q.Indep {q} := rk_indep.mpr (by rw [t.rank_port,ncard_singleton])
  obtain ⟨c⟩ := Chart.exists_of_card hi (R.bal_card hr hi)
  obtain ⟨d⟩ := Chart.exists_of_card hj (S.bal_card hs hj)
  obtain ⟨D,hd⟩ := c.face.amalgamate d.face
  apply (hd.chart_join s t (Or.inr (Or.inl hr))).graphic
  exact hd.bal (R.left_sub s.incl) (S.left_sub t.incl) (R.is_clear hr s.incl c.mem)
    (S.is_clear hs t.incl d.mem)

end FM

namespace FM
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} {p : α}

omit [Fintype α] in
lemma base_contract_single {B : Set α} (hb : M.IsBase B) (hp : p ∈ B) :
    (M ／ {p}).IsBase (B \ {p}) := by
  have hi := hb.indep.subset (singleton_subset_iff.mpr hp)
  rw [hi.contract_isBase_iff,sdiff_union_of_subset (singleton_subset_iff.mpr hp)]
  exact ⟨hb,disjoint_sdiff_left⟩

lemma Graphic.pointed (h : Graphic M) (hp : M.Indep {p}) : Marked M {p} := by
  obtain ⟨β,inst,R,hr⟩ := h
  obtain ⟨v,hv⟩ := (R.supp_nonempty _).mp hp
  let x := (Sum.inr v : α ⊕ β)
  let D := R.N ／ {x}
  let B := joints α β \ {x}
  have hj := right_joint (α := α) v
  have hb : D.IsBase B := base_contract_single R.base hj
  have hx : x ∈ R.N.E := R.base.subset_ground hj
  have hm (e : α) (he : e ∈ M.E) :
      Sum.inl e ∈ D.closure ((Sum.inr '' R.supp e) \ {x}) := by
    unfold D
    rw [contract_closure_eq]
    refine ⟨R.N.closure_mono ?_ (R.supp_span he),by simp [x]⟩
    grind
  have hk (e : α) : (Sum.inr '' R.supp e : Set (α ⊕ β)) \ {x} ⊆ B :=
    sdiff_subset_sdiff_left (image_subset_range _ _)
  have ht : Framing M D Sum.inl B := by
    refine ⟨Sum.inl_injective,?_,?_,⟨B,Subset.rfl,hb,base_covers hb⟩,?_⟩
    · exact fun e he => ⟨R.left_ground.mpr he,by simp [x]⟩
    · intro A ha
      have hg : Sum.inl '' A ⊆ D.E := by
        rintro _ ⟨e,he,rfl⟩
        exact ⟨R.left_ground.mpr (ha he),by simp [x]⟩
      have hi := rk_contract (singleton_subset_iff.mpr hx) hg
      have hu : x ∈ R.N.E \ R.N.closure (Sum.inl '' A) :=
        ⟨hx,fun hv' => hr v (R.N.closure_mono (image_mono ha) hv')⟩
      have hw := rk_indep.mp (R.base.indep.subset (singleton_subset_iff.mpr hj))
      change rk R.N {x} = _ at hw
      rw [hw,ncard_singleton,union_comm,singleton_union,rk_insert hu,R.rk_left] at hi
      exact Nat.add_right_cancel hi
    intro e he
    refine ⟨_,hk e,?_,hm e he⟩
    apply (ncard_le_ncard sdiff_subset).trans
    rw [ncard_image_of_injective _ Sum.inr_injective]
    exact R.supp_ncard e
  refine ht.marked hp.subset_ground (by simpa using hp) ?_
  intro y he
  have heq : y = p := he
  subst y
  refine ⟨_,hk p,?_,hm p (hp.subset_ground (mem_singleton _))⟩
  have hh := ncard_lt_ncard (sdiff_singleton_ssubset.mpr (show x ∈ Sum.inr '' R.supp p from
    mem_image_of_mem _ hv))
  rw [ncard_image_of_injective _ Sum.inr_injective] at hh
  have := R.supp_ncard p
  omega

end FM

namespace FM
open Matroid Set
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    {M P Q : Matroid α} {p q : α} {H X Y : Set α}

lemma Side.port_indep (s : Side M X Y p P) : P.Indep {p} :=
  rk_indep.mpr (by rw [s.rank_port,ncard_singleton])

lemma Side.big (s : Side M X Y p P) : 2 ≤ M.E.ncard :=
  s.two.trans (ncard_le_ncard s.minor.subset)

lemma match_graphic (hp : Graphic P) (hi : P.Indep {p}) (hj : Q.Indep {q}) (S : Rep Q γ) :
    ∃ (β : Type) (_ : Fintype β) (R : Rep P β), (R.supp p).ncard = (S.supp q).ncard ∧
      ((R.supp p).ncard = 1 ∨ R.Bal P.E) := by
  have hh := ((S.supp_nonempty _).mp hj).ncard_pos
  have ht := S.supp_ncard q
  by_cases he : (S.supp q).ncard = 1
  · obtain ⟨_,β,inst,R,h⟩ := hp.pointed hi
    obtain ⟨v,hv⟩ := h p (mem_singleton _)
    exact ⟨β,inst,R,by simp [hv,he]⟩
  obtain ⟨β,inst,R,h⟩ := hp
  have hb : R.Bal P.E := eq_empty_of_forall_notMem h
  exact ⟨β,inst,R,by rw [R.bal_card hb hi];omega,Or.inr hb⟩

lemma glue_reps (hm : Conn M) (s : Side M X Y p P) (t : Side M Y X q Q)
    (hh : H ⊆ M.E) (R : Rep P β) (S : Rep Q γ)
    (hl : ∀ e ∈ H ∩ X, ∃ v, R.supp e = {v}) (hr : ∀ e ∈ H ∩ Y, ∃ v, S.supp e = {v})
    (he : (R.supp p).ncard = (S.supp q).ncard)
    (hg : (R.supp p).ncard = 1 ∨ R.Bal P.E ∨ S.Bal Q.E) : Marked M H := by
  obtain ⟨c⟩ := Chart.exists_of_card s.port_indep (rfl : (R.supp p).ncard = _)
  obtain ⟨d⟩ := Chart.exists_of_card t.port_indep he.symm
  obtain ⟨D,hd⟩ := c.face.amalgamate d.face
  exact (hd.chart_join s t hg).marked hm s.big hh hl hr

lemma glue_marked (hm : Conn M) (s : Side M X Y p P) (t : Side M Y X q Q)
    (hh : H ⊆ M.E) (hl : Marked P (Demand H X Y p Q))
    (hr : Marked Q (Demand H Y X q P)) : Marked M H := by
  obtain ⟨_,β,inst,R,hR⟩ := hl
  obtain ⟨_,γ,inst',S,hS⟩ := hr
  have hx := fun e (he : e ∈ H ∩ X) => hR e (Or.inl he)
  have hy := fun e (he : e ∈ H ∩ Y) => hS e (Or.inl he)
  by_cases hp : ¬ Graphic P ∨ (H ∩ X).Nonempty
  swap
  · push Not at hp
    obtain ⟨β',inst'',R',he,hg⟩ := match_graphic hp.1 s.port_indep t.port_indep S
    exact glue_reps hm s t hh R' S (by simp [hp.2]) hy he (hg.imp_right Or.inl)
  by_cases hq : ¬ Graphic Q ∨ (H ∩ Y).Nonempty
  swap
  · push Not at hq
    obtain ⟨γ',inst'',S',he,hg⟩ := match_graphic hq.1 t.port_indep s.port_indep R
    exact glue_reps hm t s hh S' R (by simp [hq.2]) hx he (hg.imp_right Or.inl)
  obtain ⟨v,hv⟩ := hR p (Or.inr ⟨rfl,hq⟩)
  obtain ⟨w,hw⟩ := hS q (Or.inr ⟨rfl,hp⟩)
  exact glue_reps hm s t hh R S hx hy (by simp [hv,hw]) (Or.inl (by simp [hv]))

end FM

namespace FM
open Matroid Set
variable {α : Type} [Fintype α] {M : Matroid α} {X Y Z A D U F : Set α}

def Part (M : Matroid α) (X D : Set α) : Prop :=
  D ⊆ X ∧ rk M X = rk M D + rk M (X \ D)

def Hit (M : Matroid α) (X U F : Set α) : Prop :=
  ∀ D, Part M X D → Disjoint D U → D ⊆ F

def Hyp (M : Matroid α) (X : Set α) : Prop :=
  X ⊆ M.E ∧ M.closure X = X ∧ rk M X + 1 = rk M M.E

def Probe (M : Matroid α) (U I F S : Set α) : Prop :=
  ∃ X, Hyp M X ∧ U ⊆ X ∧ I ⊆ X ∧ Hit M X U F ∧ S = M.E \ X

omit [Fintype α] in
lemma Part.compl (h : Part M X D) : Part M X (X \ D) :=
  ⟨sdiff_subset,by rw [sdiff_sdiff_cancel_left h.1,add_comm,h.2]⟩

lemma Part.add (h : Part M X D) (hx : X ⊆ M.E)
    (hy : Y ⊆ D) (hz : Z ⊆ X \ D) :
    rk M (Y ∪ Z) = rk M Y + rk M Z := by
  have hd := h.1.trans hx
  have ht : X \ D ⊆ M.E := sdiff_subset.trans hx
  exact rk_add_of_covered hd ht (hy.trans (M.subset_closure _ hd))
    (hz.trans (M.subset_closure _ ht)) (by rw [union_sdiff_cancel h.1];exact h.2)

lemma Part.union (h : Part M X D) (h' : Part M X A) : Part M X (D ∪ A) := by
  have hD := h.1
  have hA := h'.1
  have hU := union_subset hD hA
  refine ⟨hU, Nat.le_antisymm ?_ ?_⟩
  · simpa only [union_sdiff_cancel hU] using rk_union_le M (D ∪ A) (X \ (D ∪ A))
  have ht := rk_submod M D A
  have hu := rk_submod M (X \ D) (X \ A)
  rw [show (X \ D) ∩ (X \ A) = X \ (D ∪ A) by grind,
      show (X \ D) ∪ (X \ A) = X \ (D ∩ A) by grind] at hu
  have hl := rk_union_le M (D ∩ A) (X \ (D ∩ A))
  rw [union_sdiff_cancel (inter_subset_left.trans hD)] at hl
  have := h.2
  have := h'.2
  omega

lemma Part.trans (h : Part M X D) (h' : Part M D A) : Part M X A := by
  have ha := h'.1.trans h.1
  refine ⟨ha,Nat.le_antisymm ?_ ?_⟩
  · simpa only [union_sdiff_cancel ha] using rk_union_le M A (X \ A)
  have ht := rk_union_le M (D \ A) (X \ D)
  rw [show (D \ A) ∪ (X \ D) = X \ A by have := h'.1;have := h.1;grind] at ht
  rw [h.2,h'.2]
  omega

lemma part_empty (M : Matroid α) (X : Set α) : Part M X ∅ :=
  ⟨empty_subset _,by rw [sdiff_empty,rk_empty,zero_add]⟩

lemma exists_core (M : Matroid α) (hu : U ⊆ X) :
    ∃ A, Part M X A ∧ U ⊆ A ∧ Hit M A U ∅ ∧ Hit M X U (X \ A) := by
  let P := {D | Part M X D ∧ Disjoint D U}
  obtain ⟨D,hd,hm⟩ := (Set.toFinite P).exists_maximal
    (show P.Nonempty from ⟨∅,part_empty M X,by simp⟩)
  have hp : Part M X D := hd.1
  have hit : Hit M X U D := by
    intro Y hy hdy
    have ht : D ∪ Y ∈ P := ⟨hp.union hy,disjoint_union_left.mpr ⟨hd.2,hdy⟩⟩
    exact subset_union_right.trans (hm ht (show D ⊆ D ∪ Y from subset_union_left))
  refine ⟨X \ D,hp.compl,subset_sdiff.mpr ⟨hu,hd.2.symm⟩,?_,by
    rw [sdiff_sdiff_cancel_left hp.1];exact hit⟩
  intro Y hy hdis e he
  exact (hy.1 he).2 (hit Y (hp.compl.trans hy) hdis he) |>.elim
end FM

namespace FM.Rep
open Matroid Set
variable {α β : Type} {M : Matroid α} (R : Rep M β)
variable {X Y U F I S : Set α} {V W T : Set β} {e : α} {v w : β}

def VClosed (X : Set α) (V : Set β) : Prop :=
  ∀ e ∈ X, ∀ v ∈ R.supp e, v ∈ V → R.supp e ⊆ V

def Together (X : Set α) (W : Set β) : Prop :=
  ∀ V, R.VClosed X V → (W ∩ V).Nonempty → W ⊆ V

def missing (X : Set α) := R.verts M.E \ R.grounds X

def inside (X : Set α) (V : Set β) := {e ∈ X | R.supp e ⊆ V}

theorem inside_sub (X : Set α) (V : Set β) : R.inside X V ⊆ X := fun _ h => h.1

theorem verts_inside (X : Set α) (V : Set β) : R.verts (R.inside X V) ⊆ V := by
  rintro v ⟨e,he,hv⟩
  exact he.2 hv

theorem verts_other (h : R.VClosed X V) :
    R.verts (X \ R.inside X V) ⊆ R.verts X \ V := by
  rintro v ⟨e,⟨he,hn⟩,hv⟩
  exact ⟨⟨e,he,hv⟩,fun ht => hn ⟨he,h e he v hv ht⟩⟩

theorem closed_grounds (hx : X ⊆ M.E) : R.VClosed X (R.grounds X) :=
  fun _ he _ hv hh => R.supp_ground_step (R.N.subset_closure _ (R.incl_ground hx)
        (mem_image_of_mem _ he)) hv hh

theorem closed_missing (hx : X ⊆ M.E) : R.VClosed X (R.missing X) :=
  fun _ he _ hv hh _ hw => ⟨R.supp_verts (hx he) hw,fun hg =>
    hh.2 (R.closed_grounds hx _ he _ hw hg hv)⟩

theorem mem_of_supp (he : e ∈ M.E) (h : R.supp e ⊆ R.grounds X) : e ∈ M.closure X :=
  R.left_closure.mp (closure_subset_closure_of_subset_closure
    (image_subset_iff.mpr h) (R.supp_span he))

theorem mem_of_verts (he : e ∈ M.E) (h : R.supp e ⊆ R.verts X) (hf : R.Full X) :
    e ∈ M.closure X := R.mem_of_supp he (h.trans hf)

theorem sdiff_hits_missing (hc : M.closure X = X) (he : e ∈ M.E \ X) :
    (R.supp e ∩ R.missing X).Nonempty := by
  by_contra hh
  exact he.2 (hc.subset (R.mem_of_supp he.1 (fun _ hv => by
    by_contra hn
    exact hh ⟨_,hv,R.supp_verts he.1 hv,hn⟩)))

theorem closed_sdiff (h : R.VClosed X V) (h' : R.VClosed X W) :
    R.VClosed X (V \ W) :=
  fun _ he _ hv hh _ hw => ⟨h _ he _ hv hh.1 hw,fun h₁ => hh.2 (h' _ he _ hw h₁ hv)⟩

variable [Fintype α] [Fintype β]

theorem part_inside (hx : X ⊆ M.E) (h : R.VClosed X V) : Part M X (R.inside X V) := by
  have hd := disjoint_sdiff_right.mono (R.verts_inside X V) (R.verts_other h)
  have hs := R.inside_sub X V
  have ht := R.rk_disjoint (hs.trans hx) (sdiff_subset.trans hx) hd
  rw [union_sdiff_cancel hs] at ht
  exact ⟨hs,ht⟩

theorem hit_full (hx : X ⊆ M.E) (hu : U ⊆ X) (hf : R.Full U) (h : Hit M X U ∅) :
    R.Full X := by
  have hp := R.part_inside hx (R.closed_grounds hx)
  have hs : U ⊆ R.inside X (R.grounds X) :=
    fun _ he => ⟨hu he,(R.supp_verts he).trans (hf.trans (R.grounds_mono hu))⟩
  have ht := h _ hp.compl (disjoint_sdiff_left.mono_right hs)
  exact (R.verts_mono (show X ⊆ R.inside X (R.grounds X) from sdiff_eq_empty.mp (subset_empty_iff.mp ht))).trans (R.verts_inside _ _)

theorem hit_missing (hx : X ⊆ M.E) (hu : U ⊆ X) (hf : R.Full U) (h : Hit M X U F)
    (he : e ∈ X) (hv : v ∈ R.supp e) (hw : v ∈ R.missing X) : e ∈ F := by
  have hp := R.part_inside hx (R.closed_grounds hx)
  have hs : U ⊆ R.inside X (R.grounds X) :=
    fun _ h' => ⟨hu h',(R.supp_verts h').trans (hf.trans (R.grounds_mono hu))⟩
  exact h _ hp.compl (disjoint_sdiff_left.mono_right hs) ⟨he,fun hi => hw.2 (hi.2 hv)⟩

theorem rk_lt_of_gap (hx : X ⊆ M.E) (hv : v ∈ V) (hs : R.verts X ⊆ V)
    (hn : v ∉ R.grounds X) : rk M X < V.ncard := by
  by_contra! h
  have he := R.rk_le_verts hx
  have ht := ncard_le_ncard hs
  have hh := eq_of_subset_of_ncard_le hs (by omega)
  exact hn ((R.full_iff_rk hx).mpr (by omega) (hh.symm.subset hv))

omit [Fintype β] in
theorem missing_ne (hh : Hyp M X) : (R.missing X).Nonempty := by
  by_contra h
  have hs : R.verts M.E ⊆ R.grounds X := fun _ hv => by
    by_contra hn
    exact h ⟨_,hv,hn⟩
  have hl := rk_le_of_covered (show M.E ⊆ M.closure X from
    fun _ he => R.mem_of_supp he ((R.supp_verts he).trans hs))
  have := hh.2.2
  omega

theorem together_missing (hh : Hyp M X) (hf : R.Full M.E) (hu : U ⊆ X)
    (hf' : R.Full U) (hit : Hit M X U F) : R.Together F (R.missing X) := by
  rintro V hc ⟨v,hv,hv'⟩ w hw
  by_contra hn
  let A := R.missing X ∩ V
  have ha : R.VClosed X A := by
    intro e he u heu hu' y hey
    exact ⟨R.closed_missing hh.1 _ he _ heu hu'.1 hey,
      hc _ (R.hit_missing hh.1 hu hf' hit he heu hu'.1) _ heu hu'.2 hey⟩
  have hs : A ⊆ R.verts M.E := inter_subset_left.trans sdiff_subset
  have h₁ := R.rk_lt_of_gap ((R.inside_sub X A).trans hh.1) (v := v)
    (show v ∈ A from ⟨hv,hv'⟩) (R.verts_inside X A)
    (fun h => hv.2 (R.grounds_mono (R.inside_sub _ _) h))
  have h₂ := R.rk_lt_of_gap (sdiff_subset.trans hh.1)
    (show w ∈ R.verts M.E \ A from ⟨hw.1,fun h => hn h.2⟩)
    ((R.verts_other ha).trans (sdiff_subset_sdiff_left (R.verts_mono hh.1)))
    (fun h => hw.2 (R.grounds_mono sdiff_subset h))
  have h₃ := (R.part_inside hh.1 ha).2
  have h₄ := ncard_sdiff_add_ncard_of_subset hs
  have h₅ := (R.full_iff_rk Subset.rfl).mp hf
  have := hh.2.2
  omega

omit [Fintype α] [Fintype β] in
theorem star_of_single_missing (hc : M.closure X = X) (hm : R.missing X = {v}) :
    M.E \ X = R.star v := by
  have hx : X ⊆ M.E := hc.symm.subset.trans (M.closure_subset_ground X)
  apply Subset.antisymm
  · intro e he
    obtain ⟨w,hw,hw'⟩ := R.sdiff_hits_missing hc he
    rwa [mem_star,← mem_singleton_iff.mp (hm.subset hw')]
  intro e he
  refine ⟨R.star_subset v he,fun h => ?_⟩
  have hv := hm.symm.subset (mem_singleton v)
  have ht := R.closed_missing hx _ h v he hv
  have hl : Sum.inl e ∈ R.N.closure (Sum.inr '' ({v} : Set β)) :=
    (R.supp_closure (hx h)).mpr (ht.trans hm.subset)
  rw [image_singleton] at hl
  have hs : Sum.inl e ∉ R.N.closure ∅ := by
    rw [← image_empty Sum.inr,R.supp_closure (hx h)]
    exact fun h' => h' he
  have hq := (closure_exchange (X := ∅) (show Sum.inl e ∈
      R.N.closure (insert (Sum.inr v) ∅) \ R.N.closure ∅ from ⟨by simpa,hs⟩)).1
  rw [insert_empty_eq] at hq
  exact hv.2 (R.N.closure_mono (singleton_subset_iff.mpr (mem_image_of_mem _ h)) hq)

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [ia : Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
  {X Y I J : Set α} {U W : Set β}

omit [Fintype α] [Fintype β] in
lemma disconnected (h : ¬ R.Linked I) :
    ∃ A ⊆ I, A.Nonempty ∧ (I \ A).Nonempty ∧ Disjoint (R.verts A) (R.verts (I \ A)) := by
  unfold Linked at h
  push Not at h
  obtain ⟨W,hc,⟨v,⟨e,he,hv⟩,hw⟩,hn⟩ := h
  obtain ⟨u,⟨a,ha,hu⟩,hu'⟩ := not_subset.mp hn
  refine ⟨R.inside I W,R.inside_sub _ _,⟨e,he,hc e he v hv hw⟩,
    ⟨a,ha,fun hh => hu' (hh.2 hu)⟩,?_⟩
  exact disjoint_left.mpr (fun _ h₁ h₂ => (R.verts_other hc h₂).2 (R.verts_inside I W h₁))

omit [Fintype α] [Fintype β] in
lemma linked_sub (hi : R.Linked I) (hs : I ⊆ X) (hu : U ⊆ R.verts I) : R.Together X U :=
  fun V hc ⟨v,hv,hw⟩ => hu.trans (hi V (fun e he => hc e (hs he)) ⟨v,hu hv,hw⟩)

lemma linked_extract {X : Set α} (ht : R.Together X U) (hn : 2 ≤ U.ncard) :
    ∃ I ⊆ X, R.Linked I ∧ U ⊆ R.verts I := by
  have hU : U ⊆ R.verts X := by
    intro v hv
    by_contra h
    have hc : R.VClosed X {v} := by
      rintro e he w hw rfl
      exact (h ⟨e,he,hw⟩).elim
    have hle := ncard_le_ncard (ht _ hc ⟨v,hv,rfl⟩)
    rw [ncard_singleton] at hle
    omega
  by_cases h : R.Linked X
  · exact ⟨X,Subset.rfl,h,hU⟩
  obtain ⟨A,ha,h₁,h₂,hd⟩ := R.disconnected h
  have he : X = A ∪ (X \ A) := (union_sdiff_cancel ha).symm
  have heq := congrArg R.verts he
  rw [verts_union] at heq
  have aux (B C : Set α) (hb : B ∪ C = X) (hd : Disjoint (R.verts B) (R.verts C))
      (hv : (U ∩ R.verts B).Nonempty) : R.Together B U := by
    have hc : R.VClosed X (R.verts B) := by
      intro e he v hv hv'
      rcases hb.symm.subset he with h|h
      · exact R.supp_verts h
      exact (disjoint_left.mp hd hv' ⟨e,h,hv⟩).elim
    have hs := ht _ hc hv
    intro V hc' h
    have hV : R.VClosed X (V ∩ R.verts B) := by
      intro e he v hv hmem
      rcases hb.symm.subset he with h|h
      · exact subset_inter (hc' _ h _ hv hmem.1) (R.supp_verts h)
      exact (disjoint_left.mp hd hmem.2 ⟨e,h,hv⟩).elim
    obtain ⟨v,hv,hw⟩ := h
    exact (ht _ hV ⟨v,hv,hw,hs hv⟩).trans inter_subset_left
  obtain ⟨v,hv⟩ := (Set.ncard_pos (Set.toFinite U)).mp (by omega)
  have ltA := ncard_lt_ncard (show A ⊂ X from ⟨ha,fun hh => h₂.ne_empty (sdiff_eq_empty.mpr hh)⟩)
  have ltB := ncard_lt_ncard (show X \ A ⊂ X from ⟨sdiff_subset,fun hh => h₁.elim fun e he => (hh (ha he)).2 he⟩)
  rcases heq.subset (hU hv) with h₃|h₃
  · obtain ⟨I,hi,hl,ht'⟩ := linked_extract (aux _ _ he.symm hd ⟨v,hv,h₃⟩) hn
    exact ⟨I,hi.trans ha,hl,ht'⟩
  obtain ⟨I,hi,hl,ht'⟩ := linked_extract (aux _ _ (sdiff_union_of_subset ha) hd.symm ⟨v,hv,h₃⟩) hn
  exact ⟨I,hi.trans sdiff_subset,hl,ht'⟩
termination_by X.ncard
decreasing_by all_goals assumption

lemma grow_bound (hj : R.Linked J) (hg : J ⊆ M.E) (hi : I ⊆ M.E)
    (hh : (R.verts J ∩ R.verts I).Nonempty) :
    rk M I + (R.verts J ∪ R.verts I).ncard ≤ rk M (J ∪ I) + (R.verts I).ncard := by
  obtain ⟨v,hv,hw⟩ := hh
  let A : Set (α ⊕ β) := Sum.inl '' I
  let B : Set (α ⊕ β) := Sum.inl '' J
  let C := R.N.closure (Sum.inr '' R.verts I)
  have hu : A ⊆ C := R.covered hi
  have ht := rk_submod R.N (B ∪ A) C
  have hv₁ : rk R.N A ≤ rk R.N ((B ∪ A) ∩ C) :=
    rk_mono _ (subset_inter subset_union_right hu)
  have hv₂ : (R.verts J ∪ R.verts I).ncard ≤ rk R.N ((B ∪ A) ∪ C) := by
    rw [← R.rk_right,image_union]
    apply rk_le_of_covered
    have hs := (R.N.subset_closure _ (R.vert_ground (R.verts I))).trans
      (subset_union_right : C ⊆ (B ∪ A) ∪ C)
    have hg' : (B ∪ A) ∪ C ⊆ R.N.E := union_subset (union_subset (R.incl_ground hg)
      (R.incl_ground hi)) (R.N.closure_subset_ground _)
    exact union_subset ((R.linked_span hj hg hv).trans
      (R.N.closure_mono (insert_subset (hs (mem_image_of_mem _ hw))
        (subset_union_left.trans subset_union_left)))) (hs.trans (R.N.subset_closure _ hg'))
  have hrC : rk R.N C = (R.verts I).ncard := (rk_closure _ _).trans (R.rk_right _)
  have hrA : rk R.N A = rk M I := R.rk_left _
  have hrB : rk R.N (B ∪ A) = rk M (J ∪ I) := by unfold A B;rw [← image_union,R.rk_left]
  omega

lemma still_active (hj : R.Linked J) (hg : J ⊆ M.E) (hb : R.Bal J) (hi : I ⊆ J)
    (hl : R.Linked I) (hn : (R.verts I).Nonempty) (hy : Y ⊆ M.E)
    (hd : R.verts J ∩ R.verts Y ⊆ R.verts I) (ho : overlap M J Y = 1) :
    overlap M I Y = 1 := by
  have hs := R.verts_mono hi
  have h₁ := R.rk_bal hj hg hb (hn.mono hs)
  have h₂ := R.rk_bal hl (hi.trans hg) (R.bal_mono hi hb) hn
  have ht := R.grow_bound hj hg (union_subset (hi.trans hg) hy) (by
    rw [verts_union]
    exact hn.mono (subset_inter hs subset_union_left))
  rw [verts_union,show J ∪ (I ∪ Y) = J ∪ Y by grind] at ht
  have hu := ncard_union_add_ncard_inter (R.verts J) (R.verts I ∪ R.verts Y)
  rw [show R.verts J ∩ (R.verts I ∪ R.verts Y) = R.verts I by grind] at hu
  have hv := overlap_add M J Y
  have hw := overlap_add M I Y
  have hx := overlap_mono_left M hi Y
  omega
end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
  {X Y I J : Set α} {U W : Set β}

def Active (X Y : Set α) (U : Set β) : Prop :=
  ∃ I ⊆ X, R.Linked I ∧ R.verts I ∩ R.verts Y = U ∧ overlap M I Y = 1

lemma few_contacts (hi : I ⊆ M.E) (hy : Y ⊆ M.E) (hb : R.Bal I)
    (hn : (R.verts I ∩ R.verts Y).ncard ≤ 1) : overlap M I Y = 0 := by
  suffices rk M (I ∪ Y) = rk M I + rk M Y by rw [overlap,this,Nat.sub_self]
  rcases (ncard_le_one_iff_eq (Set.toFinite _)).mp hn with he|⟨v,hv⟩
  · exact R.rk_disjoint hi hy (disjoint_iff_inter_eq_empty.mpr he)
  exact R.rk_touch hi hy hv.subset (by rw [show R.grounds I = ∅ from hb];simp)

lemma active_size (hx : X ⊆ M.E) (hy : Y ⊆ M.E) (hb : R.Bal X) (ha : R.Active X Y U) :
    2 ≤ U.ncard := by
  obtain ⟨I,hi,_,rfl,ho⟩ := ha
  by_contra! hn
  have hu := R.few_contacts (hi.trans hx) hy (R.bal_mono hi hb) (by omega)
  omega

omit [Fintype α] [Fintype β] in
lemma active_sub (ha : R.Active X Y U) : U ⊆ R.verts X ∩ R.verts Y := by
  obtain ⟨I,hi,_,rfl,_⟩ := ha
  exact inter_subset_inter (R.verts_mono hi) Subset.rfl

lemma active_hit (hs : Cut M X Y) (hb : R.Bal X) (ha : R.Active X Y U)
    (hi : I ⊆ X) (ht : R.Together I U) : overlap M I Y = 1 := by
  have hn := R.active_size hs.sub hs.symm.sub hb ha
  obtain ⟨A,hA,hA',hU⟩ := R.linked_extract ht hn
  obtain ⟨J,hJ,hJ',hD,ho⟩ := ha
  have hne := (ncard_pos (Set.toFinite U)).mp (by omega)
  have hu : U ⊆ R.verts J := hD.symm ▸ inter_subset_left
  have hl := R.linked_union hA' hJ' (hne.mono (subset_inter hU hu))
  have hx := union_subset (hA.trans hi) hJ
  have h₁ := hs.le hx Subset.rfl
  have h₂ := overlap_mono_left M (subset_union_right : J ⊆ A ∪ J) Y
  have h₃ := R.still_active hl (hx.trans hs.sub) (R.bal_mono hx hb)
    subset_union_left hA' (hne.mono hU) hs.symm.sub (by rw [verts_union];grind)
    (by omega)
  have h₄ := hs.le hi Subset.rfl
  have h₅ := overlap_mono_left M hA Y
  omega

lemma discard (hs : Cut M X Y) (hb : R.Bal X) (hi : I ⊆ X) (hj : J ⊆ X)
    (hd : Disjoint (R.verts I) (R.verts J)) (hn : (R.verts I ∩ R.verts Y).ncard ≤ 1)
    (ho : overlap M (I ∪ J) Y = 1) : overlap M J Y = 1 := by
  have h := R.few_contacts (hi.trans hs.sub) (union_subset (hj.trans hs.sub) hs.symm.sub)
    (R.bal_mono hi hb) (Y := J ∪ Y) (by
      rw [verts_union,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hd,empty_union]
      exact hn)
  have hr := R.rk_disjoint (hi.trans hs.sub) (hj.trans hs.sub) hd
  have hu := overlap_add M I (J ∪ Y)
  have hv := overlap_add M (I ∪ J) Y
  rw [union_assoc] at hv
  have hw := overlap_add M J Y
  omega

lemma find_active (hs : Cut M X Y) (hb : R.Bal X) (hn : (R.verts X ∩ R.verts Y).ncard ≤ 3)
    {A : Set α} (ha : A ⊆ X) (ho : overlap M A Y = 1) :
    ∃ U, R.Active X Y U ∧ R.Together A U := by
  by_cases hl : R.Linked A
  · exact ⟨_,⟨A,ha,hl,rfl,ho⟩,R.linked_sub hl Subset.rfl inter_subset_left⟩
  obtain ⟨I,hi,hi',hj',hd⟩ := R.disconnected hl
  let J := A \ I
  have hj : J ⊆ A := sdiff_subset
  have he : I ∪ J = A := union_sdiff_cancel hi
  have ht := ncard_le_ncard (inter_subset_inter (R.verts_mono ha) (Subset.rfl : R.verts Y ⊆ R.verts Y))
  have hu : R.verts A = R.verts I ∪ R.verts J := by rw [← R.verts_union,he]
  have hv : Disjoint (R.verts I ∩ R.verts Y) (R.verts J ∩ R.verts Y) :=
    hd.mono inter_subset_left inter_subset_left
  rw [hu,union_inter_distrib_right,ncard_union_eq hv] at ht
  have ltI := ncard_lt_ncard (show I ⊂ A from ⟨hi,fun h => hj'.ne_empty (sdiff_eq_empty.mpr h)⟩)
  have ltJ := ncard_lt_ncard (show J ⊂ A from ⟨hj,fun h => hi'.elim fun e he => (h (hi he)).2 he⟩)
  by_cases hc : (R.verts I ∩ R.verts Y).ncard ≤ 1
  · have hw := R.discard hs hb (hi.trans ha) (hj.trans ha) hd hc (he.symm ▸ ho)
    obtain ⟨U,hU,ht'⟩ := find_active hs hb hn (hj.trans ha) hw
    exact ⟨U,hU,fun V hV => ht' V (fun e he => hV _ (hj he))⟩
  have h' : overlap M (J ∪ I) Y = 1 := by rw [union_comm,he,ho]
  have hw := R.discard hs hb (hj.trans ha) (hi.trans ha) hd.symm (by omega) h'
  obtain ⟨U,hU,ht'⟩ := find_active hs hb hn (hi.trans ha) hw
  exact ⟨U,hU,fun V hV => ht' V (fun e he => hV _ (hi he))⟩
termination_by A.ncard
decreasing_by all_goals assumption

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
  {X Y I J : Set α} {U W : Set β} {a b c : β} {e : α}

omit [Fintype α] [Fintype β] in
lemma zone_in (ha : a ∈ U) (X : Set α) :
    ∃ W ⊆ U, a ∈ W ∧ R.Together (R.inside X W) W ∧ R.VClosed (R.inside X U) W := by
  let W := {w | ∀ V, R.VClosed (R.inside X U) V → a ∈ V → w ∈ V}
  have h₁ : W ⊆ U := fun _ h => h _ (fun _ he _ _ _ => he.2) ha
  have h₂ : a ∈ W := fun _ _ h => h
  have h₃ : R.VClosed (R.inside X U) W :=
    fun e he v hv h w hw V hc hh => hc e he v hv (h V hc hh) hw
  refine ⟨W,h₁,h₂,?_,h₃⟩
  intro V hv h
  have ht : R.VClosed (R.inside X U) (W ∩ V) := by
    intro e he v he' hh
    have hs := h₃ e he v he' hh.1
    exact subset_inter hs (hv e ⟨he.1,hs⟩ v he' hh.2)
  obtain ⟨z,hz,hz'⟩ := h
  have hav : a ∈ V := by
    by_contra hn
    exact (hz (W \ (W ∩ V)) (R.closed_sdiff h₃ ht) ⟨h₂,fun t => hn t.2⟩).2 ⟨hz,hz'⟩
  exact fun _ hw => (hw _ ht ⟨h₂,hav⟩).2

omit [Fintype α] [Fintype β] in
lemma exit_edge (ha : R.Active X Y {a,b}) (hx : a ∈ W) (hy : b ∉ W)
    (hc : R.VClosed (R.inside X {b,c}ᶜ) W) (hz : c ∈ R.verts Y) (hne : c ≠ a)
    (hne' : c ≠ b) : ∃ e ∈ X, b ∈ R.supp e ∧ (R.supp e ∩ W).Nonempty := by
  obtain ⟨I,hi,hl,heq,_⟩ := ha
  have h₁ : a ∈ R.verts I := (show a ∈ R.verts I ∩ R.verts Y by rw [heq];simp).1
  have h₂ : b ∈ R.verts I := (show b ∈ R.verts I ∩ R.verts Y by rw [heq];simp).1
  have h₃ : c ∉ R.verts I := fun h => (show c ∉ ({a,b} : Set β) by simp [hne,hne'])
    (heq.subset ⟨h,hz⟩)
  by_contra! hn
  apply hy
  refine hl W ?_ ⟨a,h₁,hx⟩ h₂
  intro e he v hv hw
  have hs : R.supp e ⊆ {b,c}ᶜ := by
    intro x hx
    rintro (rfl|rfl)
    · exact (show (R.supp e ∩ W).Nonempty from ⟨v,hv,hw⟩).ne_empty (hn e (hi he) hx)
    exact h₃ ⟨e,he,hx⟩
  exact hc e ⟨hi he,hs⟩ v hv hw

omit [Fintype α] [Fintype β] in
lemma join_exit (ht : R.Together I W) (ha : a ∈ W) (hb : b ∈ R.supp e)
    (hm : (R.supp e ∩ W).Nonempty) : R.Together (insert e I) {a,b} := by
  intro V hv hn
  obtain ⟨v,hv',hw⟩ := hm
  have hc : R.VClosed I V := fun f hf => hv _ (Or.inr hf)
  have hu : W ⊆ V := by
    obtain ⟨x,hx,hv''⟩ := hn
    rcases hx with rfl|rfl
    · exact ht V hc ⟨_,ha,hv''⟩
    exact ht V hc ⟨v,hw,hv e (mem_insert _ _) _ hb hv'' hv'⟩
  exact insert_subset (hu ha) (singleton_subset_iff.mpr (hv e (mem_insert _ _) v hv' (hu hw) hb))

omit [Fintype β] in
lemma fresh (hi : I ⊆ M.E) (he : e ∈ M.E) (ha : a ∈ R.supp e) (hn : a ∉ R.verts I) :
    rk M (insert e I) = rk M I + 1 := by
  apply rk_insert
  refine ⟨he,fun h => hn ?_⟩
  have hx := (R.left_closure).mpr h
  exact (R.supp_closure he).mp (closure_subset_closure_of_subset_closure (R.covered hi) hx) ha

lemma pair_incompatible (hs : Cut M X Y) (hb : R.Bal X)
    (hd : R.verts X ∩ R.verts Y ⊆ {a,b,c})
    (h₁ : R.Active X Y {a,b}) (h₂ : R.Active X Y {a,c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨W,hw,ha,ht,hc⟩ := R.zone_in (show a ∈ ({b,c} : Set β)ᶜ by simp [hab,hac]) X
  have hbw : b ∉ W := fun h => hw h (by simp)
  have hcw : c ∉ W := fun h => hw h (by simp)
  have hyb := (R.active_sub h₁ (show b ∈ ({a,b} : Set β) by simp)).2
  have hyc := (R.active_sub h₂ (show c ∈ ({a,c} : Set β) by simp)).2
  obtain ⟨e,he,he',he''⟩ := R.exit_edge h₁ ha hbw hc hyc hac.symm hbc.symm
  rw [pair_comm b c] at hc
  obtain ⟨f,hf,hf',hf''⟩ := R.exit_edge h₂ ha hcw hc hyb hab.symm hbc
  let I := R.inside X W
  have hi : I ⊆ X := R.inside_sub _ _
  have hix := hi.trans hs.sub
  have hvi : R.verts I ⊆ W := R.verts_inside _ _
  have hvo : R.verts I ∩ R.verts Y ⊆ {a} := by
    have := R.verts_mono hi
    grind
  have ho := R.few_contacts hix hs.symm.sub (R.bal_mono hi hb) ((ncard_le_ncard hvo).trans (by simp))
  have h₃ := R.active_hit hs hb h₁ (insert_subset he hi) (R.join_exit ht ha he' he'')
  have h₄ := R.active_hit hs hb h₂ (insert_subset hf hi) (R.join_exit ht ha hf' hf'')
  have h₅ := R.fresh hix (hs.sub he) he' (fun h => hbw (hvi h))
  have h₆ := R.fresh hix (hs.sub hf) hf' (fun h => hcw (hvi h))
  have hvf : c ∉ R.verts (insert e I) := by
    obtain ⟨w,hwe,hww⟩ := he''
    have hwb : w ≠ b := fun h => hbw (h ▸ hww)
    have hwc : w ≠ c := fun h => hcw (h ▸ hww)
    rintro ⟨z,hz,hh⟩
    rcases hz with rfl|hz
    · rw [R.right_span hwe he' hwb] at hh
      simp [hwc.symm,hbc.symm] at hh
    exact hcw (hvi ⟨_,hz,hh⟩)
  have h₇ := R.fresh (insert_subset (hs.sub he) hix) (hs.sub hf) hf' hvf
  have hr := rk_submod M (insert e I ∪ Y) (insert f I ∪ Y)
  rw [show (insert e I ∪ Y) ∪ (insert f I ∪ Y) = insert f (insert e I) ∪ Y by grind] at hr
  have hu := rk_mono M (show I ∪ Y ⊆ (insert e I ∪ Y) ∩ (insert f I ∪ Y) by grind)
  have hv := hs.le (insert_subset hf (insert_subset he hi)) (Subset.rfl : Y ⊆ Y)
  have hI := overlap_add M I Y
  have hE := overlap_add M (insert e I) Y
  have hF := overlap_add M (insert f I) Y
  have hG := overlap_add M (insert f (insert e I)) Y
  change overlap M (insert e I) Y = 1 at h₃
  change overlap M (insert f I) Y = 1 at h₄
  omega
end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
  {X Y I : Set α} {U W : Set β}

lemma pair_unique (hs : Cut M X Y) (hb : R.Bal X) (hn : (R.verts X ∩ R.verts Y).ncard ≤ 3)
    (hu : R.Active X Y U) (hw : R.Active X Y W) (hU : U.ncard = 2) (hW : W.ncard = 2) :
    U = W := by
  have hv := union_subset (R.active_sub hu) (R.active_sub hw)
  have ht := (ncard_le_ncard hv).trans hn
  have ha := ncard_union_add_ncard_inter U W
  obtain ⟨a,h₁,h₂⟩ := (ncard_pos (Set.toFinite (U ∩ W))).mp (by omega)
  obtain ⟨b,hb',hba⟩ := exists_ne_of_one_lt_ncard (s := U) (by omega) a
  obtain ⟨c,hc',hca⟩ := exists_ne_of_one_lt_ncard (s := W) (by omega) a
  have e₁ := eq_of_subset_of_ncard_le (insert_subset h₁ (singleton_subset_iff.mpr hb'))
    (by rw [ncard_pair hba.symm,hU])
  have e₂ := eq_of_subset_of_ncard_le (insert_subset h₂ (singleton_subset_iff.mpr hc'))
    (by rw [ncard_pair hca.symm,hW])
  subst U W
  by_contra he
  have hbc : b ≠ c := by rintro rfl;exact he rfl
  have hc : ({a,b,c} : Set β).ncard = 3 := by
    rw [ncard_insert_of_notMem (by simp [hba.symm,hca.symm]),ncard_pair hbc]
  rw [show ({a,b} : Set β) ∪ {a,c} = {a,b,c} by grind] at hv
  exact R.pair_incompatible hs hb (eq_of_subset_of_ncard_le hv (hn.trans hc.ge)).symm.subset
    hu hw hba.symm hca.symm hbc

lemma terminals (hs : Cut M X Y) (hb : R.Bal X) (hn : (R.verts X ∩ R.verts Y).ncard ≤ 3) :
    ∃ U ⊆ R.verts X ∩ R.verts Y, 2 ≤ U.ncard ∧
      ∀ I ⊆ X, overlap M I Y = 1 ↔ R.Together I U := by
  obtain ⟨W,hw,_⟩ := R.find_active hs hb hn Subset.rfl hs.one
  have hmin : ∃ U, R.Active X Y U ∧ ∀ V, R.Active X Y V → U ⊆ V := by
    by_cases he : ∃ U, R.Active X Y U ∧ U.ncard = 2
    · obtain ⟨U,hu,hU⟩ := he
      refine ⟨U,hu,?_⟩
      intro V hv
      by_cases hV : V.ncard = 2
      · exact (R.pair_unique hs hb hn hu hv hU hV).subset
      have ht := R.active_size hs.sub hs.symm.sub hb hv
      exact (R.active_sub hu).trans (eq_of_subset_of_ncard_le (R.active_sub hv) (by omega)).symm.subset
    refine ⟨W,hw,?_⟩
    intro V hv
    have hV : V.ncard ≠ 2 := fun h => he ⟨V,hv,h⟩
    have ht := R.active_size hs.sub hs.symm.sub hb hv
    exact (R.active_sub hw).trans (eq_of_subset_of_ncard_le (R.active_sub hv) (by omega)).symm.subset
  obtain ⟨U,hu,hm⟩ := hmin
  refine ⟨U,R.active_sub hu,R.active_size hs.sub hs.symm.sub hb hu,?_⟩
  intro I hi
  refine ⟨?_,R.active_hit hs hb hu hi⟩
  intro ho
  obtain ⟨V,hv,ht⟩ := R.find_active hs hb hn hi ho
  have hl := hm V hv
  exact fun W hW ⟨a,ha,ha'⟩ => hl.trans (ht _ hW ⟨a,hl ha,ha'⟩)

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
  {X I : Set α} {a b : β} {e : α}

omit [Fintype α] in
lemma bal_pair (h : R.Bal X) (he : e ∈ X) (hi : M.Indep {e}) :
    (R.supp e).ncard = 2 := by
  have h₁ := R.supp_ncard e
  have h₂ := ((R.supp_nonempty _).mp hi).ncard_pos
  by_contra! hn
  obtain ⟨v,hv⟩ := ncard_eq_one.mp (show (R.supp e).ncard = 1 by omega)
  have hm := hi.subset_ground (mem_singleton _)
  have hs := R.supp_span hm
  rw [hv,image_singleton,← insert_empty_eq] at hs
  have ht : Sum.inl e ∉ R.N.closure ∅ := fun hx => by
    have := (R.supp_closure (U := ∅) hm).mp (by simpa using hx)
    simp [hv] at this
  have hw := (closure_exchange ⟨hs,ht⟩).1
  rw [insert_empty_eq] at hw
  have hz : v ∈ R.grounds X := R.N.closure_mono
    (singleton_subset_iff.mpr (mem_image_of_mem _ he)) hw
  rw [show R.grounds X = ∅ from h] at hz
  exact hz

omit [Fintype α] [Fintype β] in
lemma link_span (h : R.Bal X) (hx : X ⊆ M.E) (hi : I ⊆ X) (he : e ∈ X)
    (ht : R.Together I (R.supp e)) (ha : a ∈ R.supp e) : e ∈ M.closure I := by
  let Z : Set (α ⊕ β) := Sum.inl '' I
  have hz := R.incl_ground (hi.trans hx)
  have hs := R.N.subset_closure _ (insert_subset (R.right_ground a) hz)
  have hu : Sum.inr '' R.supp e ⊆ R.N.closure (insert (Sum.inr a) Z) := by
    apply image_subset_iff.mpr
    exact ht _ (fun f hf _ hw hh => R.supp_ground_step
      (hs (mem_insert_of_mem _ (mem_image_of_mem _ hf))) hw hh)
      ⟨a,ha,hs (mem_insert _ _)⟩
  have hv := closure_subset_closure_of_subset_closure hu (R.supp_span (hx he))
  rw [← R.left_closure]
  by_contra hn
  have hw := (closure_exchange ⟨hv,hn⟩).1
  have hm : a ∈ R.grounds X := R.N.closure_mono
    (insert_subset (mem_image_of_mem _ he) (image_mono hi)) hw
  rw [show R.grounds X = ∅ from h] at hm
  exact hm

lemma span_link (h : R.Bal X) (hx : X ⊆ M.E) (hi : I ⊆ X) (he : e ∈ X)
    (hm : e ∈ M.closure I) : R.Together I (R.supp e) := by
  rintro V hv ⟨a,ha,ha'⟩ b hb
  by_contra hn
  have hp := R.right_span ha hb (fun h => hn (h ▸ ha'))
  let J := R.inside I V
  let K := I \ J
  have hj : J ⊆ I := R.inside_sub _ _
  have hk : K ⊆ I := sdiff_subset
  have h₁ : R.verts J ⊆ V := R.verts_inside _ _
  have h₂ : R.verts K ⊆ R.verts I \ V := R.verts_other hv
  have hj' := hj.trans (hi.trans hx)
  have hk' := hk.trans (hi.trans hx)
  have ht : R.verts J ∩ R.verts (insert e K) ⊆ {a} := by
    rw [← singleton_union,verts_union,verts_singleton,hp]
    grind
  have hu := R.rk_touch hj' (insert_subset (hx he) hk') ht
    (by rw [show R.grounds J = ∅ from R.bal_mono (hj.trans hi) h];simp)
  have hw := R.fresh hk' (hx he) ha (fun t => (h₂ t).2 ha')
  have hd := R.rk_disjoint hj' hk' (disjoint_left.mpr fun _ hh hh' => (h₂ hh').2 (h₁ hh))
  have heq : J ∪ K = I := union_sdiff_cancel hj
  rw [union_insert,heq,rk_insert_of_mem hm] at hu
  rw [heq] at hd
  omega
end FM.Rep

namespace FM
open Matroid Set Module Submodule
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α}
abbrev Vec (β : Type) := β → ℚ
noncomputable def dim (f : α → Vec β) (A : Set α) : ℕ :=
  finrank ℚ (span ℚ (f '' A))

lemma dim_rank (f : α → Vec β) : RankFn (dim f) := by
  classical
  constructor
  · intro A
    unfold dim
    have h := finrank_span_le_card (R := ℚ) (f '' A)
    rw [← ncard_eq_toFinset_card'] at h
    exact h.trans (ncard_image_le (Set.toFinite _))
  · intro A B ha
    exact Submodule.finrank_mono (span_mono (image_mono ha))
  intro A B
  have hu : span ℚ (f '' (A ∩ B)) ≤ span ℚ (f '' A) ⊓ span ℚ (f '' B) :=
    le_inf (span_mono (image_mono inter_subset_left)) (span_mono (image_mono inter_subset_right))
  have ht := Submodule.finrank_sup_add_finrank_inf_eq (span ℚ (f '' A)) (span ℚ (f '' B))
  unfold dim
  rw [image_union,span_union,add_comm]
  exact (Nat.add_le_add_left (Submodule.finrank_mono hu) _).trans ht.le

omit [Fintype α] in
lemma dim_eq (f : α → Vec β) (A : Set α) (e : α) :
    dim f (insert e A) = dim f A ↔ f e ∈ span ℚ (f '' A) := by
  have hs : span ℚ (f '' A) ≤ span ℚ (f '' insert e A) := span_mono (image_mono (subset_insert _ _))
  unfold dim
  constructor
  · intro h
    rw [Submodule.eq_of_le_of_finrank_eq hs h.symm]
    exact subset_span (mem_image_of_mem _ (mem_insert _ _))
  intro h
  apply congrArg (fun S : Submodule ℚ (Vec β) => finrank ℚ S)
  apply le_antisymm _ hs
  rw [image_insert_eq]
  exact span_le.mpr (insert_subset h subset_span)

structure Columns (M : Matroid α) (f : α → Vec β) : Prop where
  ground : M.E = univ
  rank : ∀ A, rk M A = dim f A

lemma columns (f : α → Vec β) : ∃ M, Columns M f := by
  obtain ⟨M,he,hr⟩ := (dim_rank f).realize univ
  exact ⟨M,he,fun A => hr A (subset_univ _)⟩

namespace Columns
variable {f : α → Vec β}

lemma closure (h : Columns M f) (A : Set α) (e : α) :
    e ∈ M.closure A ↔ f e ∈ span ℚ (f '' A) := by
  rw [rk_mem (show e ∈ M.E by rw [h.ground];trivial),h.rank,h.rank,dim_eq]

lemma base (h : Columns M f) {B : Set α} (hc : B.ncard = Nat.card β)
    (hs : span ℚ (f '' B) = ⊤) : M.IsBase B := by
  have hi : M.Indep B := by
    rw [rk_indep,h.rank,dim,hs,finrank_top,hc,Nat.card_eq_fintype_card]
    exact Module.finrank_pi ℚ
  apply hi.isBase_of_ground_subset_closure
  intro e _
  rw [h.closure,hs]
  trivial
end Columns
end FM

namespace FM
open Set Matroid Submodule
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α}
  {X I : Set α} {R : Rep M β} {a b c : β} {f : α → Vec β}
noncomputable def atom (v : β) : Vec β := Pi.single v 1
noncomputable def line (a b : β) : Vec β := atom a - atom b
noncomputable def fork (a b c : β) : Vec β := line c a + line c b

noncomputable def readSet (V : Set β) : Vec β →ₗ[ℚ] ℚ :=
  ∑ i ∈ V.toFinset, LinearMap.proj i

lemma at_atom (V : Set β) (b : β) : readSet V (atom b) = if b ∈ V then 1 else 0 := by
  simp [readSet,atom,LinearMap.sum_apply,Pi.single_apply]

lemma span_top {S : Set (Vec β)} (h : ∀ v, atom v ∈ span ℚ S) : span ℚ S = ⊤ := by
  apply top_unique
  intro x _
  rw [pi_eq_sum_univ' x]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (h i))

def Edges (R : Rep M β) (X : Set α) (f : α → Vec β) :=
  ∀ e ∈ X, ∃ a b, R.supp e = {a,b} ∧ f e = line a b

namespace Edges

omit [Fintype α] in
lemma exists_of_bal (h : R.Bal X) (hi : ∀ e ∈ X, M.Indep {e}) : ∃ f, Edges R X f := by
  have ht (e : α) : ∃ d : Vec β, e ∈ X → ∃ a b, R.supp e = {a,b} ∧ d = line a b := by
    by_cases he : e ∈ X
    · obtain ⟨a,b,_,hab⟩ := ncard_eq_two.mp (R.bal_pair h he (hi e he))
      exact ⟨line a b,fun _ => ⟨a,b,hab,rfl⟩⟩
    exact ⟨0,by simp [he]⟩
  choose f hf using ht
  exact ⟨f,hf⟩

omit [Fintype α] in
lemma vanish (h : Edges R X f) (hi : I ⊆ X) {V : Set β} (hv : R.VClosed I V)
    {d : Vec β} (hd : d ∈ span ℚ (f '' I)) : readSet V d = 0 := by
  apply (show span ℚ (f '' I) ≤ LinearMap.ker (readSet V) from ?_) hd
  apply span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  obtain ⟨a,b,hs,hf⟩ := h e (hi he)
  have ha : a ∈ R.supp e := by simp [hs]
  have hb : b ∈ R.supp e := by simp [hs]
  have heq : a ∈ V ↔ b ∈ V := ⟨fun t => hv e he a ha t hb,fun t => hv e he b hb t ha⟩
  change readSet V (f e) = 0
  rw [hf,line,map_sub,at_atom,at_atom,heq,sub_self]

omit [Fintype α] [Fintype β] in
lemma along (h : Edges R X f) (hi : I ⊆ X) (ht : R.Together I {a,b}) :
    line a b ∈ span ℚ (f '' I) := by
  let W := span ℚ (f '' I)
  let V := {v | line v b ∈ W}
  have hb : b ∈ V := by change line b b ∈ W; simp [line]
  have hv : R.VClosed I V := by
    intro e he u hu huv v hve
    obtain ⟨x,y,hs,hf⟩ := h e (hi he)
    have hw : line x y ∈ W := hf ▸ subset_span (mem_image_of_mem _ he)
    change line u b ∈ W at huv
    change line v b ∈ W
    rw [hs] at hu hve
    rcases hu with rfl|rfl <;> rcases hve with rfl|rfl
    · exact huv
    · simpa [line] using W.sub_mem huv hw
    · simpa [line] using W.add_mem hw huv
    exact huv
  exact ht _ hv ⟨b,by simp,hb⟩ (by simp)

omit [Fintype α] in
lemma line_iff (h : Edges R X f) (hi : I ⊆ X) :
    line a b ∈ span ℚ (f '' I) ↔ R.Together I {a,b} := by
  refine ⟨?_,h.along hi⟩
  intro hl V hv
  have he := h.vanish hi hv hl
  rintro ⟨v,hv₁,hv₂⟩
  rw [line,map_sub,at_atom,at_atom] at he
  split_ifs at he <;> simp_all only [sub_zero,sub_self,zero_sub,neg_eq_zero,one_ne_zero] <;> grind

omit [Fintype α] in
lemma fork_iff (h : Edges R X f) (hi : I ⊆ X) :
    fork a b c ∈ span ℚ (f '' I) ↔ R.Together I {a,b,c} := by
  constructor
  · intro hl V hv
    have he := h.vanish hi hv hl
    rintro ⟨v,hv₁,hv₂⟩
    simp only [fork,line,map_add,map_sub,at_atom] at he
    split_ifs at he <;> norm_num at he <;> grind
  intro ht
  have aux (d : β) (hd : d ∈ ({a,b,c} : Set β)) : R.Together I {c,d} := by
    have hu : ({c,d} : Set β) ⊆ {a,b,c} := by grind
    exact fun V hv ⟨w,hw,hv'⟩ => hu.trans (ht _ hv ⟨w,hu hw,hv'⟩)
  exact Submodule.add_mem _ (h.along hi (aux a (by simp))) (h.along hi (aux b (by simp)))

lemma rank (h : Edges R X f) (hb : R.Bal X) (hx : X ⊆ M.E) (hi : I ⊆ X) :
    dim f I = rk M I := by
  induction I, Set.toFinite I using Set.Finite.induction_on with
  | empty => rw [(dim_rank _).empty,rk_empty]
  | @insert e A _ _ ih =>
    obtain ⟨he,ha⟩ := insert_subset_iff.mp hi
    obtain ⟨a,b,hs,hf⟩ := h _ he
    have ht : dim f (insert e A) = dim f A ↔ rk M (insert e A) = rk M A := by
      rw [dim_eq,hf,h.line_iff ha,← rk_mem (hx he),← hs]
      exact ⟨fun hh => R.link_span hb hx ha he hh (show a ∈ R.supp e by simp [hs]),
        R.span_link hb hx ha he⟩
    have hd := ih ha
    by_cases hr : e ∈ M.closure A
    · rw [ht.mpr (rk_insert_of_mem hr),hd,rk_insert_of_mem hr]
    have hu := rk_insert (M := M) (e := e) (X := A) ⟨hx he,hr⟩
    have hv := (dim_rank f).mono (subset_insert e A)
    have hw := (dim_rank f).submod {e} A
    have hk := (dim_rank f).bound {e}
    rw [singleton_union] at hw
    rw [ncard_singleton] at hk
    omega
end Edges
end FM

namespace FM
open Matroid Set Submodule
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α}
  {X H : Set α} {a b c : β} {f : α → Vec β} {j : β → Vec β}

def Short (j : β → Vec β) (v : Vec β) (n : ℕ) : Prop :=
  ∃ U : Set β, U.ncard ≤ n ∧ v ∈ span ℚ (j '' U)

structure MatrixFrame (M : Matroid α) (f : α → Vec β) (j : β → Vec β) : Prop where
  rank : ∀ A ⊆ M.E, dim f A = rk M A
  base : span ℚ (range j) = ⊤
  small : ∀ e ∈ M.E, Short j (f e) 2

namespace MatrixFrame

lemma make (h : MatrixFrame M f j) :
    ∃ N : Matroid (α ⊕ β), Columns N (Sum.elim f j) ∧ Framing M N Sum.inl (joints α β) := by
  obtain ⟨N,hn⟩ := columns (Sum.elim f j)
  have hb : N.IsBase (joints α β) := by
    apply hn.base
    · rw [joints,ncard_range_of_injective Sum.inr_injective]
    rw [joints,← range_comp]
    exact h.base
  refine ⟨N,hn,Sum.inl_injective,?_,?_,⟨_,Subset.rfl,hb,base_covers hb⟩,?_⟩
  · intro e _
    rw [hn.ground];trivial
  · intro A ha
    rw [hn.rank,dim,image_image];exact h.rank _ ha
  intro e he
  obtain ⟨U,hu,ht⟩ := h.small e he
  refine ⟨Sum.inr '' U,image_subset_range _ _,?_,?_⟩
  · rwa [ncard_image_of_injective _ Sum.inr_injective]
  rw [hn.closure,image_image]
  exact ht

lemma mark (h : MatrixFrame M f j) (hh : H ⊆ M.E) (hi : ∀ e ∈ H, M.Indep {e})
    (hs : ∀ e ∈ H, Short j (f e) 1) : Marked M H := by
  obtain ⟨N,hn,hf⟩ := h.make
  apply hf.marked hh hi
  intro e he
  obtain ⟨U,hu,ht⟩ := hs e he
  refine ⟨Sum.inr '' U,image_subset_range _ _,?_,?_⟩
  · rwa [ncard_image_of_injective _ Sum.inr_injective]
  rw [hn.closure,image_image]
  exact ht

lemma graphic (h : MatrixFrame M f atom) (hs : ∀ e ∈ M.E, readSet univ (f e) = 0) :
    Graphic M := by
  obtain ⟨N,hn,hf⟩ := h.make
  apply hf.graphic
  apply disjoint_left.mpr
  rintro _ ⟨v,rfl⟩ hv
  rw [hn.closure,image_image] at hv
  have ht : span ℚ (f '' M.E) ≤ LinearMap.ker (readSet univ) := by
    apply span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    exact hs e he
  have hu : readSet univ (atom v) = 0 := ht hv
  simp [at_atom] at hu
end MatrixFrame

omit [Fintype β] in
lemma short_single (j : β → Vec β) (a : β) : Short j (j a) 1 :=
  ⟨{a},by simp,subset_span (mem_image_of_mem _ (mem_singleton _))⟩

omit [Fintype β] in
lemma short_line (a b : β) : Short atom (line a b) 2 := by
  refine ⟨{a,b},?_,Submodule.sub_mem _ (subset_span (mem_image_of_mem _ (by simp)))
    (subset_span (mem_image_of_mem _ (by simp)))⟩
  by_cases h : a = b
  · simp [h]
  exact (ncard_pair h).le

noncomputable def shifted (a b v : β) : Vec β :=
  if v = b then atom b else fork a b v

lemma shifted_span (a b : β) (hab : a ≠ b) : span ℚ (range (shifted a b)) = ⊤ := by
  let W := span ℚ (range (shifted a b))
  have h (x : β) : shifted a b x ∈ W := subset_span (mem_range_self _)
  have hb : atom b ∈ W := by simpa [shifted] using h b
  have ha : atom a ∈ W := by
    have ht := W.add_mem (h a) hb
    simpa [shifted,hab,fork,line] using ht
  apply span_top
  intro v
  by_cases he : v = b
  · rwa [he]
  have hv := h v
  rw [shifted,if_neg he,fork,line,line] at hv
  have ht := W.smul_mem ((2:ℚ)⁻¹) (W.add_mem (W.add_mem hv ha) hb)
  convert ht using 1
  module

omit [Fintype β] in
lemma short_shifted (hab : a ≠ b) (x y : β) : Short (shifted a b) (line x y) 2 := by
  let r (v : β) := if v = b then a else v
  let U := ({r x,r y} : Set β)
  let W := span ℚ (shifted a b '' U)
  have h (v : β) (hv : r v ∈ U) : fork a b v ∈ W := by
    have ht : shifted a b (r v) ∈ W := subset_span (mem_image_of_mem _ hv)
    by_cases he : v = b
    · subst v
      simpa [r,shifted,hab,fork,line] using W.neg_mem ht
    simpa [r,shifted,he] using ht
  refine ⟨U,?_,?_⟩
  · by_cases he : r x = r y
    · simp [U,he]
    exact (ncard_pair he).le
  have ht := W.smul_mem ((2:ℚ)⁻¹) (W.sub_mem (h x (by simp [U])) (h y (by simp [U])))
  convert ht using 1
  unfold fork line
  module

end FM

namespace FM
open Set Matroid Submodule
open scoped Classical
variable {α β : Type} [Fintype α] [Fintype β] {M P : Matroid α} {R : Rep M β}
  {p : α} {X Y A : Set α} {f : α → Vec β} {a b c : β}

noncomputable def put (f : α → Vec β) (p : α) (z : Vec β) (e : α) :=
  if e = p then z else f e

lemma Side.port_closure (s : Side M X Y p P) (ha : A ⊆ X) :
    p ∈ P.closure A ↔ overlap M A Y = 1 := by
  rw [rk_mem (show p ∈ P.E by rw [s.ground];simp),s.keep A ha]
  have ht := s.add A ha
  omega

lemma Side.put_rank (s : Side M X Y p P) (hf : Edges R X f) (hb : R.Bal X)
    (z : Vec β) (hz : ∀ I ⊆ X, z ∈ span ℚ (f '' I) ↔ overlap M I Y = 1) :
    ∀ A ⊆ P.E, dim (put f p z) A = rk P A := by
  let g := put f p z
  have he (I : Set α) (hi : I ⊆ X) : g '' I = f '' I :=
    Set.EqOn.image_eq fun e he => if_neg (show e ≠ p from fun t => s.outside (t ▸ hi he))
  have hr (I : Set α) (hi : I ⊆ X) : dim g I = rk P I := by
    rw [dim,he I hi,s.keep I hi]
    exact hf.rank hb s.cut.sub hi
  intro A ha
  rw [s.ground] at ha
  by_cases e : p ∈ A
  swap
  · exact hr A (by grind)
  let I := A \ {p}
  have hi : I ⊆ X := by unfold I;grind
  have heq : A = insert p I := by unfold I;rw [insert_sdiff_singleton,insert_eq_of_mem e]
  rw [heq]
  change dim g (insert p I) = _
  have ht : dim g (insert p I) = dim g I ↔ rk P (insert p I) = rk P I := by
    rw [dim_eq,he I hi,show g p = z by simp [g,put],hz I hi,← s.port_closure hi,
        rk_mem (show p ∈ P.E by rw [s.ground];simp)]
  have h₁ := (dim_rank g).mono (subset_insert p I)
  have h₂ := (dim_rank g).submod {p} I
  have h₃ := (dim_rank g).bound {p}
  rw [singleton_union] at h₂
  rw [ncard_singleton] at h₃
  have h₄ := rk_insert_le P I p
  have h₅ := rk_mono P (subset_insert p I)
  have h₆ := hr I hi
  omega

lemma Side.graphic_pair (s : Side M X Y p P) (hf : Edges R X f) (hb : R.Bal X)
    (hp : ∀ I ⊆ X, overlap M I Y = 1 ↔ R.Together I {a,b}) : Graphic P := by
  let g := put f p (line a b)
  have ht (e : α) (he : e ∈ P.E) : ∃ v w, g e = line v w := by
    by_cases h : e = p
    · exact ⟨a,b,if_pos h⟩
    rw [s.ground] at he
    obtain ⟨v,w,_,hv⟩ := hf e ((mem_insert_iff.mp he).resolve_left h)
    exact ⟨v,w,(if_neg h).trans hv⟩
  have hm : MatrixFrame P g atom := by
    refine ⟨s.put_rank hf hb _ (fun I hi => (hf.line_iff hi).trans (hp I hi).symm),
      span_top (fun v => subset_span (mem_range_self _)),?_⟩
    intro e he
    obtain ⟨v,w,hv⟩ := ht e he
    rw [hv];exact short_line _ _
  apply hm.graphic
  intro e he
  obtain ⟨v,w,hv⟩ := ht e he
  simp [hv,line,at_atom]

lemma Side.marked_triple (s : Side M X Y p P) (hf : Edges R X f) (hb : R.Bal X)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hp : ∀ I ⊆ X, overlap M I Y = 1 ↔ R.Together I {a,b,c}) : Marked P {p} := by
  let g := put f p (fork a b c)
  have heq : g p = shifted a b c := by simp [g,put,shifted,hbc.symm]
  have hj : Short (shifted a b) (g p) 1 := by rw [heq]; exact short_single _ _
  have hm : MatrixFrame P g (shifted a b) := by
    refine ⟨s.put_rank hf hb _ (fun I hi => (hf.fork_iff hi).trans (hp I hi).symm),
      shifted_span a b hab,?_⟩
    intro e he
    by_cases h : e = p
    · subst e
      obtain ⟨U,hu,ht⟩ := hj
      exact ⟨U,by omega,ht⟩
    rw [s.ground] at he
    obtain ⟨v,w,_,hv⟩ := hf e ((mem_insert_iff.mp he).resolve_left h)
    rw [show g e = f e from if_neg h,hv]
    exact short_shifted hab _ _
  exact hm.mark s.port_indep.subset_ground (by simpa using s.port_indep) (by simpa using hj)

lemma Side.balanced (s : Side M X Y p P) (hm : Conn M) (hb : R.Bal X)
    (hn : (R.verts X ∩ R.verts Y).ncard ≤ 3) :
    Marked P {p} ∧ ((R.verts X ∩ R.verts Y).ncard ≤ 2 → Graphic P) := by
  obtain ⟨U,hu,hl,ht⟩ := R.terminals s.cut hb hn
  obtain ⟨f,hf⟩ := Edges.exists_of_bal hb (fun _ he => conn_indep hm s.big (s.cut.sub he))
  have hk := ncard_le_ncard hu
  rcases (show U.ncard = 2 ∨ U.ncard = 3 by omega) with h|h
  · obtain ⟨a,b,_,rfl⟩ := ncard_eq_two.mp h
    have hg := s.graphic_pair hf hb ht
    exact ⟨hg.pointed s.port_indep,fun _ => hg⟩
  obtain ⟨a,b,c,hab,_,hbc,rfl⟩ := ncard_eq_three.mp h
  exact ⟨s.marked_triple hf hb hab hbc ht,fun h => by omega⟩
end FM

namespace FM
open Set Matroid
variable {α β : Type} [Fintype α] [Fintype β] {M P : Matroid α} {R : Rep M β}
  {p : α} {X Y I H : Set α} {a : β}

lemma common_point (hi : M.Indep {p}) (hx : p ∈ M.closure X) (hy : p ∈ M.closure Y) :
    1 ≤ overlap M X Y := by
  have ht := rk_submod M (insert p X) (insert p Y)
  rw [rk_insert_of_mem hx,rk_insert_of_mem hy] at ht
  have hu := rk_mono M (show {p} ⊆ insert p X ∩ insert p Y by simp)
  rw [rk_indep.mp hi,ncard_singleton] at hu
  have hv := rk_mono M (show X ∪ Y ⊆ insert p X ∪ insert p Y by grind)
  unfold overlap
  omega

lemma cut_touch (s : Cut M X Y) (h : R.verts X ∩ R.verts Y ⊆ {a}) : a ∈ R.grounds X := by
  by_contra he
  have ht := R.rk_touch s.sub s.symm.sub h he
  have hu := overlap_add M X Y
  rw [s.one] at hu
  omega

lemma Side.single_port (s : Side M X Y p P) (h : R.verts X ∩ R.verts Y ⊆ {a}) (hi : I ⊆ X) :
    p ∈ P.closure I ↔ Sum.inr a ∈ R.N.closure (Sum.inl '' I) := by
  rw [s.port_closure hi]
  have hy := cut_touch s.cut.symm ((inter_comm _ _).subset.trans h)
  constructor
  · intro ht
    by_contra hn
    have hu := R.rk_touch (hi.trans s.cut.sub) s.cut.symm.sub
      ((inter_subset_inter (R.verts_mono hi) Subset.rfl).trans h) hn
    rw [overlap,hu,Nat.sub_self] at ht
    contradiction
  intro hx
  have ht := common_point (R.base.indep.subset (singleton_subset_iff.mpr (right_joint a))) hx hy
  rw [overlap,R.rk_left,R.rk_left,← image_union,R.rk_left] at ht
  exact le_antisymm (s.cut.le hi Subset.rfl) ht

lemma Side.port_frame (s : Side M X Y p P) (h : R.verts X ∩ R.verts Y ⊆ {a}) (hm : Conn M)
    (hh : ∀ e ∈ H, ∃ v, R.supp e = {v}) : Marked P (insert p (H ∩ X)) := by
  classical
  let g : α → α ⊕ β := fun e => if e = p then Sum.inr a else Sum.inl e
  have gp : g p = Sum.inr a := if_pos rfl
  have gx (e : α) (he : e ∈ X) : g e = Sum.inl e :=
    if_neg (fun h => s.outside ((show e = p from h) ▸ he))
  have gi : Function.Injective g := by
    intro x y
    unfold g
    split_ifs <;> simp_all only [Sum.inl.injEq,imp_self] <;> grind
  have hbase : ∃ J ⊆ joints α β, R.N.IsBase J ∧ Covers R.N (joints α β) J :=
    ⟨_,Subset.rfl,R.base,base_covers R.base⟩
  have ht : Framing P R.N g (joints α β) := by
    refine ⟨gi,?_,?_,hbase,?_⟩
    · intro e he
      rw [s.ground] at he
      rcases he with rfl|he
      · exact gp.symm ▸ R.right_ground _
      rw [gx _ he]
      exact R.left_ground.mpr (s.cut.sub he)
    · intro A ha
      rw [s.ground] at ha
      have hI (I : Set α) (hi : I ⊆ X) : g '' I = Sum.inl '' I := Set.EqOn.image_eq fun e he => gx e (hi he)
      by_cases hA : p ∈ A
      swap
      · have hi : A ⊆ X := by grind
        rw [hI A hi,R.rk_left,s.keep A hi]
      let I := A \ {p}
      have hi : I ⊆ X := by unfold I;grind
      have he : A = insert p I := by unfold I;rw [insert_sdiff_singleton,insert_eq_of_mem hA]
      rw [he,image_insert_eq,gp,hI I hi]
      by_cases hu : p ∈ P.closure I
      · rw [rk_insert_of_mem hu,rk_insert_of_mem ((s.single_port h hi).mp hu),
          R.rk_left,s.keep I hi]
      have hv : Sum.inr a ∈ R.N.E \ R.N.closure (Sum.inl '' I) :=
        ⟨R.right_ground _,mt (s.single_port h hi).mpr hu⟩
      rw [rk_insert hv,rk_insert (show p ∈ P.E \ P.closure I from
          ⟨s.port_indep.subset_ground (mem_singleton _),hu⟩),R.rk_left,s.keep _ hi]
    intro e he
    rw [s.ground] at he
    rcases he with rfl|he
    · exact ⟨_,singleton_subset_iff.mpr (right_joint a),by simp,by
        rw [gp]; exact R.N.subset_closure _ (singleton_subset_iff.mpr (R.right_ground a)) (mem_singleton _)⟩
    exact ⟨Sum.inr '' R.supp e,image_subset_range _ _,by
      rw [ncard_image_of_injective _ Sum.inr_injective]; exact R.supp_ncard _,by
      rw [gx e he]; exact R.supp_span (s.cut.sub he)⟩
  have hs : insert p (H ∩ X) ⊆ P.E := by rw [s.ground]; exact insert_subset_insert inter_subset_right
  apply ht.marked hs (fun e he => conn_indep (s.conn hm) s.two (hs he))
  intro e he
  rcases he with rfl|⟨he,hx⟩
  · exact ⟨_,singleton_subset_iff.mpr (right_joint a),by simp,by
      rw [gp];exact R.N.subset_closure _ (singleton_subset_iff.mpr (R.right_ground a)) (mem_singleton _)⟩
  obtain ⟨w,hw⟩ := hh e he
  exact ⟨Sum.inr '' R.supp e,image_subset_range _ _,by simp [hw],by
    rw [gx e hx]; exact R.supp_span (s.cut.sub hx)⟩
end FM

namespace FM
open Matroid Set Submodule
open scoped Classical
variable {α : Type} [Fintype α] {T : Matroid α} {a b p : α}

structure Triangle (T : Matroid α) (a b p : α) : Prop where
  ground : T.E = {a,b,p}
  conn : Conn T
  ab : a ≠ b
  ap : a ≠ p
  bp : b ≠ p
  two : rk T T.E = 2

namespace Triangle

omit [Fintype α] in
lemma swap (h : Triangle T a b p) : Triangle T b a p :=
  ⟨by rw [h.ground];grind,h.conn,h.ab.symm,h.bp,h.ap,h.two⟩

lemma size (h : Triangle T a b p) : T.E.ncard = 3 := by
  rw [h.ground,ncard_insert_of_notMem (by simp [h.ab,h.ap]),ncard_pair h.bp]

lemma drop (h : Triangle T a b p) {e : α} (he : e ∈ T.E) : T.IsBase (T.E \ {e}) := by
  have ht := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr he)
  rw [ncard_singleton,h.size] at ht
  have hn := (ncard_pos (Set.toFinite (T.E \ {e}))).mp (by omega)
  obtain ⟨hl,hr⟩ := conn_single h.conn he hn
  have hu := sep_add T (singleton_subset_iff.mpr he)
  rw [h.two] at hu
  exact rk_spanning_base sdiff_subset (by rw [h.two];omega) (rk_indep.mpr (by omega))

lemma mark (h : Triangle T a b p) : Marked T {a,p} := by
  have hb : T.IsBase {a,p} := by
    have ht := h.drop (show b ∈ T.E by simp [h.ground])
    have := h.ab
    have := h.bp
    rw [show T.E \ {b} = {a,p} by rw [h.ground];grind] at ht
    exact ht
  have hf : Framing T T id {a,p} := by
    refine ⟨Function.injective_id,fun _ h => h,by simp,⟨_,Subset.rfl,hb,base_covers hb⟩,?_⟩
    exact fun e he => ⟨_,Subset.rfl,(ncard_pair h.ap).le,by rw [hb.closure_eq];exact he⟩
  refine hf.marked hb.subset_ground (fun e he => hb.indep.subset (singleton_subset_iff.mpr he)) ?_
  exact fun e he => ⟨{e},singleton_subset_iff.mpr he,by simp,T.subset_closure _
    (singleton_subset_iff.mpr (hb.subset_ground he)) (mem_singleton _)⟩

lemma dim_pair {f : α → Vec α} (ha : f a = line a p) (hb : f b = line b p)
    (hab : a ≠ b) (hap : a ≠ p) (hbp : b ≠ p) : dim f {a,b} = 2 := by
  have hn : dim f {b} ≠ dim f ∅ := by
    rw [ne_eq,← insert_empty_eq b,dim_eq,hb,image_empty,span_empty,mem_bot]
    intro h
    have ht := congrArg (readSet {b}) h
    simp [line,at_atom,hbp.symm] at ht
  have hm : dim f {a,b} ≠ dim f {b} := by
    rw [ne_eq,dim_eq,ha,image_singleton,hb]
    intro h
    have hz : span ℚ {line b p} ≤ LinearMap.ker (readSet {a}) := by
      rw [span_le,singleton_subset_iff]
      change readSet {a} (line b p) = 0
      simp [line,at_atom,hab.symm,hap.symm]
    have ht : readSet {a} (line a p) = 0 := hz h
    simp [line,at_atom,hap.symm] at ht
  have h₁ := (dim_rank f).mono (subset_insert a {b})
  have h₂ := (dim_rank f).bound {a,b}
  rw [ncard_pair hab] at h₂
  rw [(dim_rank f).empty] at hn
  omega

lemma graphic (h : Triangle T a b p) : Graphic T := by
  let f : α → Vec α := fun e => if e = p then line a b else line e p
  have ha : f a = line a p := if_neg h.ap
  have hb : f b = line b p := if_neg h.bp
  have hp : f p = line a b := if_pos rfl
  have h₂ := dim_pair ha hb h.ab h.ap h.bp
  have hr : dim f T.E = 2 := by
    rw [h.ground,show ({a,b,p} : Set α) = insert p {a,b} by grind,← h₂]
    rw [dim_eq,hp]
    have hu : f a ∈ span ℚ (f '' {a,b}) := subset_span (mem_image_of_mem _ (by simp))
    have hv : f b ∈ span ℚ (f '' {a,b}) := subset_span (mem_image_of_mem _ (by simp))
    simpa [ha,hb,line] using Submodule.sub_mem _ hu hv
  have hdel (e : α) (he : e ∈ T.E) : dim f (T.E \ {e}) = dim f T.E := by
    conv => rhs; rw [← insert_eq_of_mem he,← insert_sdiff_singleton]
    symm
    rw [dim_eq]
    have hs (x : α) (hx : x ∈ T.E) (hn : x ≠ e) : f x ∈ span ℚ (f '' (T.E \ {e})) :=
      subset_span (mem_image_of_mem _ (show x ∈ T.E \ {e} from ⟨hx,hn⟩))
    have h₁ : a ∈ T.E := by simp [h.ground]
    have h₂ : b ∈ T.E := by simp [h.ground]
    have h₃ : p ∈ T.E := by simp [h.ground]
    rw [h.ground] at he
    rcases he with he|he|he
    · subst e
      simpa [ha,hb,hp,line] using Submodule.add_mem _ (hs p h₃ h.ap.symm) (hs b h₂ h.ab.symm)
    · subst e
      simpa [ha,hb,hp,line] using Submodule.sub_mem _ (hs a h₁ h.ab) (hs p h₃ h.bp.symm)
    have ht : e = p := he
    subst e
    simpa [ha,hb,hp,line] using Submodule.sub_mem _ (hs a h₁ h.ap) (hs b h₂ h.bp)
  have hm : MatrixFrame T f atom := by
    refine ⟨?_,span_top (fun v => subset_span (mem_range_self _)),?_⟩
    · intro A hs
      by_cases he : T.E ⊆ A
      · rw [hs.antisymm he,hr,h.two]
      obtain ⟨e,he,hn⟩ := not_subset.mp he
      have ht : A ⊆ T.E \ {e} := by grind
      have hu := (h.drop he).indep
      have hv := ncard_sdiff_add_ncard_of_subset (singleton_subset_iff.mpr he)
      rw [ncard_singleton,h.size] at hv
      rw [rk_indep.mp (hu.subset ht)]
      exact (dim_rank f).subset (by rw [hdel e he,hr];omega) ht
    intro e _
    unfold f
    split <;> exact short_line _ _
  apply hm.graphic
  intro e _
  unfold f
  split <;> simp [line,at_atom]
end Triangle
end FM

namespace FM
open Set Matroid
variable {α β : Type} [Fintype α] [Fintype β] {M P : Matroid α} {X Y A B H : Set α}
  {R : Rep M β} {p : α}

noncomputable def Rep.charge (R : Rep M β) (X : Set α) : ℤ :=
  ((R.verts X ∩ R.verts (M.E \ X)).ncard : ℤ) + 2 * rk M X - 2 * (R.verts X).ncard

lemma Cut.total_charge (h : Cut M X Y) (R : Rep M β) : R.charge X + R.charge Y ≤ 2 := by
  have ht := ncard_union_add_ncard_inter (R.verts X) (R.verts Y)
  have hu := R.rk_le_verts (Subset.rfl : M.E ⊆ M.E)
  have hv := overlap_add M X Y
  rw [← R.verts_union,h.ground] at ht
  rw [h.one,h.ground] at hv
  unfold Rep.charge
  rw [h.diff,h.symm.diff,inter_comm (R.verts Y)]
  omega

lemma Cut.subcut (h : Cut M X Y) (hm : Conn M) (hab : A ∪ B = X) (ha : A.Nonempty)
    (hr : rk M X = rk M A + rk M B) : Cut M A (M.E \ A) := by
  have hg := h.ground
  have hd := h.disj
  have hs : A ⊆ M.E := by grind
  have hn := h.symm.nonempty.mono (show Y ⊆ M.E \ A by grind)
  apply Cut.of_sep hs
  have h₁ := hm _ hs ha hn
  have h₂ := sep_add M hs
  have h₃ := (rk_mono M (show M.E \ A ⊆ B ∪ Y by grind)).trans (rk_union_le M _ _)
  have h₄ := overlap_add M X Y
  rw [h.one,h.ground] at h₄
  omega

lemma Cut.divide (h : Cut M X Y) (hab : A ∪ B = X) (hd : Disjoint A B)
    (hv : Disjoint (R.verts A) (R.verts B)) : R.charge X = R.charge A + R.charge B := by
  have hg := h.ground
  have ht := h.disj
  have hm := h.sub
  have hr := R.rk_disjoint (show A ⊆ M.E by grind) (show B ⊆ M.E by grind) hv
  rw [hab] at hr
  have hx : R.verts X = R.verts A ∪ R.verts B := by rw [← R.verts_union,hab]
  have hi : Disjoint (R.verts A ∩ R.verts Y) (R.verts B ∩ R.verts Y) :=
    hv.mono inter_subset_left inter_subset_left
  unfold Rep.charge
  rw [h.diff,show M.E \ A = B ∪ Y by grind,show M.E \ B = A ∪ Y by grind,
    R.verts_union,R.verts_union,hx,union_inter_distrib_right,ncard_union_eq hi,ncard_union_eq hv,
    inter_union_distrib_left,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp hv,
    disjoint_iff_inter_eq_empty.mp hv.symm,empty_union,empty_union,hr]
  omega

structure Fits (P : Matroid α) (X H : Set α) (p : α) (n : ℤ) : Prop where
  pos : 0 ≤ n
  zero : n = 0 → Graphic P ∧ H ∩ X = ∅
  one : n ≤ 1 → Marked P (insert p (H ∩ X))

lemma Side.linked_fits (s : Side M X Y p P) (hm : Conn M) (hl : R.Linked X)
    (hh : ∀ e ∈ H, ∃ v, R.supp e = {v}) : Fits P X H p (R.charge X) := by
  have hx := s.cut.sub
  have hy := s.cut.symm.sub
  have hn : (R.verts X ∩ R.verts Y).Nonempty := by
    by_contra! he
    have ht := R.rk_disjoint hx hy (disjoint_iff_inter_eq_empty.mpr he)
    have hu := s.cut.one
    rw [overlap,ht,Nat.sub_self] at hu
    contradiction
  have ht := hn.ncard_pos
  have hv : R.charge X = ((R.verts X ∩ R.verts Y).ncard : ℤ) + 2 * rk M X -
      2 * (R.verts X).ncard := by rw [Rep.charge,s.cut.diff]
  rcases R.linked_dichotomy hl hx with hf|hb
  · have hr := (R.full_iff_rk hx).mp hf
    refine ⟨by omega,by omega,?_⟩
    intro hc
    obtain ⟨v,hv⟩ := ncard_eq_one.mp (show (R.verts X ∩ R.verts Y).ncard = 1 by omega)
    exact s.port_frame hv.subset hm hh
  have hr := R.rk_bal hl hx hb (hn.mono inter_subset_left)
  have hn' : 2 ≤ (R.verts X ∩ R.verts Y).ncard := by
    by_contra! h
    have := R.few_contacts hx hy hb (by omega)
    exact (by have := s.cut.one; omega : False)
  have he : H ∩ X = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro e ⟨h₁,h₂⟩
    obtain ⟨v,hw⟩ := hh e h₁
    have ht := R.bal_pair hb h₂ (conn_indep hm s.big (hx h₂))
    simp [hw] at ht
  refine ⟨by omega,fun h => ⟨(s.balanced hm hb (by omega)).2 (by omega),he⟩,?_⟩
  intro hc
  rw [he,insert_empty_eq]
  exact (s.balanced hm hb (by omega)).1
end FM

namespace FM
open Set Matroid
variable {α β : Type} [Fintype α] [Fintype β] {M P U D V T : Matroid α} {X Y A B H : Set α}
  {R : Rep M β} {p a b r t : α}

lemma glue_force (hm : Conn M) (s : Side M X Y a U) (t : Side M Y X b D)
    (hh : H ⊆ M.E) (hu : Marked U (insert a (H ∩ X))) (hd : Marked D (insert b (H ∩ Y))) :
    Marked M H := by
  apply glue_marked hm s t hh
  · exact hu.weaken (by unfold Demand;grind)
  exact hd.weaken (by unfold Demand;grind)

lemma series_triangle (s : Side M X Y p P) (hm : Conn M) (hab : A ∪ B = X)
    (hd : Disjoint A B) (hr : rk M X = rk M A + rk M B)
    (hD : Side P (P.E \ A) A a D) (hT : Side D (D.E \ B) B b T) :
    Triangle T a b p := by
  have hp := s.outside
  have h₁ := hD.mem
  have h₂ := hT.mem
  have h₃ := s.ground
  have h₄ := hD.ground
  have h₅ := hT.ground
  refine ⟨by grind,hT.conn (hD.conn (s.conn hm)),by grind,by grind,by grind,?_⟩
  have hB : B ⊆ P.E \ A := by grind
  have hu := sep_add P hD.cut.symm.sub
  rw [hD.cut.symm.sep_eq,s.total,s.keep A (by grind),← hD.total] at hu
  have hv := sep_add D hT.cut.symm.sub
  rw [hT.cut.symm.sep_eq,hD.keep _ hB,s.keep B (by grind),← hT.total] at hv
  omega

lemma series_marked (s : Side M X Y p P) (hm : Conn M) (hab : A ∪ B = X)
    (hd : Disjoint A B) (hu : Side P A (P.E \ A) r U) (hD : Side P (P.E \ A) A a D)
    (hv : Side D B (D.E \ B) t V) (hT : Side D (D.E \ B) B b T)
    (ht : Triangle T a b p) (hU : Marked U (insert r (H ∩ A))) (hV : Graphic V)
    (hB : H ∩ B = ∅) : Marked P (insert p (H ∩ X)) := by
  have hp := s.outside
  have h₁ := hD.mem
  have h₂ := hT.mem
  have h₃ := s.ground
  have h₄ := hD.ground
  have h₅ := hT.ground
  have h₆ : ∀ e ∈ B, e ∉ H := fun e he hh => (show e ∈ H ∩ B from ⟨hh,he⟩) |>
    fun h => (show e ∈ (∅ : Set α) from hB ▸ h)
  have ha : Marked D {a,p} := by
    apply glue_marked (hD.conn (s.conn hm)) hv hT (by grind)
    · exact (hV.pointed hv.port_indep).weaken (by unfold Demand;grind)
    · apply ht.mark.weaken
      rintro e (he|⟨_,hn|⟨z,hz,hz'⟩⟩)
      · exact he.1
      · exact (hn hV).elim
      rcases hz with he|he
      · exact (disjoint_left.mp hd h₁ ((show z = a from he) ▸ hz')).elim
      exact (hp (hab.subset (Or.inr ((show z = p from he) ▸ hz')))).elim
  apply glue_force (s.conn hm) hu hD (by grind)
  · exact hU.weaken (by grind)
  apply ha.weaken
  rintro e (he|⟨he,hx⟩)
  · exact Or.inl he
  rcases he with he|⟨he,hX⟩
  · exact Or.inr he
  exact (h₆ e ((hab.symm.subset hX).resolve_left hx.2) he).elim

lemma series_fits (s : Side M X Y p P) (hm : Conn M) (hab : A ∪ B = X)
    (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty)
    (hr : rk M X = rk M A + rk M B) {i j : ℤ} (hle : j ≤ i)
    (hA : ∀ ⦃r U⦄, Side M A (M.E \ A) r U → Fits U A H r i)
    (hB : ∀ ⦃t V⦄, Side M B (M.E \ B) t V → Fits V B H t j) :
    Fits P X H p (i+j) := by
  have h₁ := s.cut.subcut hm hab ha hr
  have h₂ := s.cut.subcut hm ((union_comm B A).trans hab) hb (hr.trans (add_comm _ _))
  have ax : A ⊆ X := hab ▸ subset_union_left
  have bx : B ⊆ X := hab ▸ subset_union_right
  have h₃ := Cut.of_sep (ax.trans s.incl) ((s.sep_keep ax).trans h₁.sep_eq)
  obtain ⟨r,U,hu⟩ := h₃.exists_side
  obtain ⟨a,D,hD⟩ := h₃.symm.exists_side
  have ba := subset_sdiff.mpr ⟨bx.trans s.incl,hd.symm⟩
  have h₄ := Cut.of_sep (ba.trans hD.incl) ((hD.sep_keep ba).trans ((s.sep_keep bx).trans h₂.sep_eq))
  obtain ⟨t,V,hv⟩ := h₄.exists_side
  obtain ⟨b,T,hT⟩ := h₄.symm.exists_side
  have ht := series_triangle s hm hab hd hr hD hT
  have hU := hA (s.nest ax hu)
  have hV := hB (s.nest bx (hD.nest ba hv))
  have h₅ := hU.pos
  have h₆ := hV.pos
  refine ⟨by omega,?_,?_⟩
  · intro he
    obtain ⟨gu,eu⟩ := hU.zero (by omega)
    obtain ⟨gv,ev⟩ := hV.zero (by omega)
    have gd := graphic_join (hD.conn (s.conn hm)) hv hT gv ht.graphic
    exact ⟨graphic_join (s.conn hm) hu hD gu gd,
      by rw [← hab,inter_union_distrib_left,eu,ev,union_empty]⟩
  intro he
  obtain ⟨gv,ev⟩ := hV.zero (by omega)
  exact series_marked s hm hab hd hu hD hv hT ht (hU.one (by omega)) gv ev

end FM

namespace FM
open Set Matroid
variable {α β : Type} [Fintype α] [Fintype β] {M P Q : Matroid α}
  {X Y H : Set α} {p q : α}

lemma fits_all (R : Rep M β) (hm : Conn M) (hh : ∀ e ∈ H, ∃ v, R.supp e = {v})
    {X Y : Set α} {p : α} {P : Matroid α} (s : Side M X Y p P) :
    Fits P X H p (R.charge X) := by
  by_cases hl : R.Linked X
  · exact s.linked_fits hm hl hh
  obtain ⟨A,ha,ha',hb',hd⟩ := R.disconnected hl
  let B := X \ A
  have hb : B ⊆ X := sdiff_subset
  have he : A ∪ B = X := union_sdiff_cancel ha
  have hd' : Disjoint A B := disjoint_sdiff_right
  have hx := s.cut.sub
  have hr := R.rk_disjoint (ha.trans hx) (hb.trans hx) hd
  change rk M (A ∪ B) = rk M A + rk M B at hr
  rw [he] at hr
  have h₁ := ncard_lt_ncard (show A ⊂ X from ⟨ha,fun t => hb'.ne_empty (sdiff_eq_empty.mpr t)⟩)
  have h₂ := ncard_lt_ncard (show B ⊂ X from ⟨hb,fun t => ha'.elim fun e he => (t (ha he)).2 he⟩)
  rw [s.cut.divide he hd' hd]
  rcases le_total (R.charge B) (R.charge A) with h|h
  · exact series_fits s hm he hd' ha' hb' hr h
      (fun _ _ t => fits_all R hm hh t) (fun _ _ t => fits_all R hm hh t)
  rw [add_comm]
  exact series_fits s hm ((union_comm B A).trans he) hd'.symm hb' ha' (hr.trans (add_comm _ _)) h
    (fun _ _ t => fits_all R hm hh t) (fun _ _ t => fits_all R hm hh t)
termination_by X.ncard
decreasing_by all_goals assumption

lemma marked_demand (hm : Conn M) (s : Side M X Y p P) (t : Side M Y X q Q)
    (h : Marked M H) : Marked P (Demand H X Y p Q) := by
  have hm' := h.down s.minor (s.conn hm) s.two
  obtain ⟨_,β,inst,R,hr⟩ := h
  have ha := fits_all R hm hr s
  have hb := fits_all R hm hr t
  have ht := s.cut.total_charge R
  by_cases hc : R.charge X ≤ 1
  · exact (ha.one hc).weaken (by unfold Demand;grind)
  have := hb.pos
  obtain ⟨hg,he⟩ := hb.zero (by omega)
  apply hm'.weaken
  rintro e (⟨h₁,h₂⟩|⟨_,hn|hne⟩)
  · exact ⟨h₁,s.incl h₂⟩
  · exact (hn hg).elim
  exact (hne.ne_empty he).elim

theorem marked_iff_criterion (M : Matroid α) : Marked M ∅ ↔ Criterion M := by
  apply Laws.equivalence
  refine ⟨tiny_graphic,Graphic.down,Marked.down,component_join,graphic_join,?_⟩
  intro M P Q X Y H p q hm s t hh
  exact ⟨fun h => ⟨marked_demand hm s t h,marked_demand hm t s h⟩,
    fun h => glue_marked hm s t hh h.1 h.2⟩
end FM

namespace FM.Rep
open Matroid Set
variable {α β : Type} {M : Matroid α} (R : Rep M β)
variable {X Y U : Set α} {V W T : Set β} {e : α} {v w : β}

def touch (W : Set β) := {e | (R.supp e ∩ W).Nonempty}
def rim (W : Set β) := R.verts (R.touch W) \ W
def Region (W : Set β) := R.Together (R.inside M.E W) W

theorem touch_ground (W : Set β) : R.touch W ⊆ M.E := by
  rintro e ⟨v,hv,_⟩
  exact R.star_subset v hv

theorem touch_mono : Monotone R.touch := by
  rintro V W h e ⟨v,hv,hv'⟩
  exact ⟨v,hv,h hv'⟩

theorem touch_union (W T : Set β) : R.touch (W ∪ T) = R.touch W ∪ R.touch T := by
  apply Subset.antisymm _ (union_subset (R.touch_mono subset_union_left)
    (R.touch_mono subset_union_right))
  rintro e ⟨v,hv,h|h⟩
  · exact Or.inl ⟨v,hv,h⟩
  · exact Or.inr ⟨v,hv,h⟩

theorem touch_covers (hw : W ⊆ R.verts M.E) : W ⊆ R.verts (R.touch W) := by
  intro v hv
  obtain ⟨e,_,he⟩ := hw hv
  exact ⟨e,⟨v,he,hv⟩,he⟩

theorem verts_touch (hw : W ⊆ R.verts M.E) : R.verts (R.touch W) = W ∪ R.rim W :=
  (union_sdiff_cancel (R.touch_covers hw)).symm

theorem verts_outside (W : Set β) : R.verts (M.E \ R.touch W) ⊆ R.verts M.E \ W := by
  rintro v ⟨e,⟨he,hn⟩,hv⟩
  exact ⟨⟨e,he,hv⟩,fun h => hn ⟨v,hv,h⟩⟩

theorem avoid_touch (hu : U ⊆ M.E) (hd : Disjoint (R.verts U) W) : U ⊆ M.E \ R.touch W := by
  rintro e he
  refine ⟨hu he,?_⟩
  rintro ⟨v,hv,hw⟩
  exact disjoint_left.mp hd (R.supp_verts he hv) hw

theorem inside_or_rim (he : e ∈ R.touch W) : R.supp e ⊆ W ∪ R.rim W :=
  fun _ hv => or_iff_not_imp_left.mpr (fun hn => ⟨R.supp_verts he hv,hn⟩)

theorem rim_edge (h : v ∈ R.rim W) : ∃ e w, w ∈ W ∧ R.supp e = {v,w} := by
  obtain ⟨⟨e,⟨w,hw,hw'⟩,hv⟩,hn⟩ := h
  exact ⟨e,w,hw',R.right_span hv hw (by rintro rfl;exact hn hw')⟩

theorem rim_mono_of_closed (h : W ⊆ T) (hc : R.VClosed (R.inside M.E T) W) :
    R.rim W ⊆ R.rim T := by
  intro v hv
  refine ⟨R.verts_mono (R.touch_mono h) hv.1,fun hvt => ?_⟩
  obtain ⟨e,w,hw,hs⟩ := R.rim_edge hv
  have he : e ∈ R.inside M.E T :=
    ⟨R.star_subset v (hs.symm.subset (mem_insert _ _)),
      hs.subset.trans (insert_subset hvt (singleton_subset_iff.mpr (h hw)))⟩
  exact hv.2 (hc e he w (by simp [hs]) hw (by simp [hs]))

variable [Fintype α] [Fintype β]

omit [Fintype α] in
theorem rim_submod (hw : W ⊆ R.verts M.E) (ht : T ⊆ R.verts M.E) :
    (R.rim (W ∩ T)).ncard + (R.rim (W ∪ T)).ncard ≤
      (R.rim W).ncard + (R.rim T).ncard := by
  have he := ncard_union_add_ncard_inter W T
  have hf := ncard_union_add_ncard_inter (R.verts (R.touch W)) (R.verts (R.touch T))
  have hm := ncard_le_ncard (subset_inter
    (R.verts_mono (R.touch_mono (inter_subset_left : W ∩ T ⊆ W)))
    (R.verts_mono (R.touch_mono inter_subset_right)))
  have h₁ := ncard_sdiff_add_ncard_of_subset (R.touch_covers hw)
  have h₂ := ncard_sdiff_add_ncard_of_subset (R.touch_covers ht)
  have h₃ := ncard_sdiff_add_ncard_of_subset (R.touch_covers
    (show W ∩ T ⊆ R.verts M.E from inter_subset_left.trans hw))
  have h₄ := ncard_sdiff_add_ncard_of_subset (R.touch_covers (union_subset hw ht))
  rw [R.touch_union,R.verts_union] at h₄
  unfold rim
  rw [R.touch_union,R.verts_union]
  omega

theorem touch_sep (hf : R.Full M.E) (hw : W ⊆ R.verts M.E) :
    sep M (R.touch W) + W.ncard ≤ rk M (R.touch W) := by
  have h₁ := sep_add M (R.touch_ground W)
  have h₂ := (R.rk_le_verts (sdiff_subset (t := R.touch W) (s := M.E))).trans
    (ncard_le_ncard (R.verts_outside W))
  have h₃ := ncard_sdiff_add_ncard_of_subset hw
  have h₄ := (R.full_iff_rk Subset.rfl).mp hf
  omega

theorem rim_lower (hf : R.Full M.E) (h₃ : Three M) (hw : W ⊆ R.verts M.E)
    (hn : W.Nonempty) (hc : 2 ≤ (M.E \ R.touch W).ncard) :
    2 ≤ (R.rim W).ncard ∧ ((R.rim W).ncard ≤ 2 → R.Full (R.touch W)) := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨e,he,_⟩ := R.touch_covers hw hv
  have ha := R.touch_ground W
  have ht := R.touch_sep hf hw
  have hp := h₃.1 _ ha ⟨e,he⟩ ((ncard_pos (Set.toFinite _)).mp (by omega))
  have hn' : 0 < W.ncard := (ncard_pos (Set.toFinite _)).mpr ⟨v,hv⟩
  have hb := rk_le_card M (R.touch W)
  have hs := h₃.2 _ ha (by omega) hc
  have hd := ncard_sdiff_add_ncard_of_subset (R.touch_covers hw)
  have hg := R.rk_le_verts ha
  rw [R.full_iff_rk ha]
  unfold rim
  omega

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} {M : Matroid α} (R : Rep M β)
variable {X Y U : Set α} {V W T : Set β} {e : α} {v w : β}

structure Zone (T W : Set β) : Prop where
  sub : W ⊆ T
  ne : W.Nonempty
  reg : R.Region W
  closed : R.VClosed (R.inside M.E T) W

theorem inside_mono (h : W ⊆ T) : R.inside X W ⊆ R.inside X T :=
  fun _ he => ⟨he.1,he.2.trans h⟩

theorem closed_inter (h : R.VClosed X V) (h' : R.VClosed X W) :
    R.VClosed X (V ∩ W) :=
  fun _ he _ hv hh _ hw => ⟨h _ he _ hv hh.1 hw,h' _ he _ hv hh.2 hw⟩

theorem closed_mono (hc : R.VClosed Y W) (h : X ⊆ Y) : R.VClosed X W :=
  fun _ he => hc _ (h he)

theorem region_of_closed (hc : R.VClosed (R.inside M.E T) W)
    (ht : R.Together (R.inside M.E T) W) : R.Region W := by
  intro V h hne v hv
  have hi : R.VClosed (R.inside M.E T) (W ∩ V) := by
    intro e he x hx hx'
    have hh := hc e he x hx hx'.1
    exact subset_inter hh (h e ⟨he.1,hh⟩ x hx hx'.2)
  obtain ⟨x,hx,hx'⟩ := hne
  exact (ht _ hi ⟨x,hx,hx,hx'⟩ hv).2

theorem zone_exists (hv : v ∈ T) : ∃ W, R.Zone T W ∧ v ∈ W := by
  let D := R.inside M.E T
  let W := {w | ∀ A, R.VClosed D A → v ∈ A → w ∈ A}
  have hv' : v ∈ W := fun _ _ h => h
  have hs : W ⊆ T := fun _ h => h T (fun _ he _ _ _ => he.2) hv
  have hc : R.VClosed D W :=
    fun e he w hw hh u hu A ha hv => ha e he w hw (hh A ha hv) hu
  refine ⟨W,⟨hs,⟨v,hv'⟩,R.region_of_closed hc ?_,hc⟩,hv'⟩
  rintro V ha ⟨w,hw,hw'⟩ u hu
  refine hu V ha ?_
  by_contra hn
  exact (hw _ (R.closed_sdiff hc ha) ⟨hv',hn⟩).2 hw'

theorem region_mono (hr : R.Region W) (hs : W ⊆ T) (hc : R.VClosed (R.inside M.E T) V)
    (hn : (W ∩ V).Nonempty) : W ⊆ V :=
  hr V (R.closed_mono hc (R.inside_mono hs)) hn

theorem zone_unique (h : R.Zone T W) (h' : R.Zone T V) (hn : (W ∩ V).Nonempty) : W = V :=
  Subset.antisymm (R.region_mono h.reg h.sub h'.closed hn)
    (R.region_mono h'.reg h'.sub h.closed (inter_comm W V ▸ hn))

theorem together_span (ht : R.Together X W) (hx : X ⊆ M.E) (hv : v ∈ W) :
    Sum.inr '' W ⊆ R.N.closure (insert (Sum.inr v) (Sum.inl '' X)) := by
  have hsub := R.N.subset_closure _ (insert_subset (R.right_ground v) (R.incl_ground hx))
  apply image_subset_iff.mpr
  exact ht _ (fun e he _ hw hh => R.supp_ground_step
    (hsub (mem_insert_of_mem _ (mem_image_of_mem _ he))) hw hh) ⟨v,hv,hsub (mem_insert _ _)⟩

theorem region_ground (hr : R.Region W) (hx : X ⊆ M.E)
    (hi : R.inside M.E W ⊆ X) (hg : (W ∩ R.grounds X).Nonempty) :
    W ⊆ R.grounds X :=
  hr _ (R.closed_mono (R.closed_grounds hx) hi) hg

theorem region_border (hr : R.Region W)
    (hi : R.inside M.E W ⊆ X) (hs : X ⊆ R.touch W)
    :
    R.Linked X := by
  rintro V hc ⟨u,⟨f,hf,hfu⟩,hu⟩ t ⟨g,hg,hgt⟩
  obtain ⟨x,hfx,hx'⟩ := hs hf
  obtain ⟨y,hgy,hy⟩ := hs hg
  have hW := hr V (R.closed_mono hc hi) ⟨x,hx',hc f hf u hfu hu hfx⟩
  exact hc g hg y hgy (hW hy) hgt

variable [Fintype α] [Fintype β]

theorem together_rk (ht : R.Together X W) (hx : X ⊆ M.E) (hn : W.Nonempty) :
    W.ncard ≤ rk M X + 1 := by
  obtain ⟨v,hv⟩ := hn
  have hl := rk_le_of_covered (R.together_span ht hx hv)
  rw [R.rk_right] at hl
  exact hl.trans ((rk_insert_le _ _ _).trans_eq (by rw [R.rk_left]))

theorem region_rk (hr : R.Region W) (hn : W.Nonempty) :
    W.ncard ≤ rk M (R.inside M.E W) + 1 :=
  R.together_rk hr (R.inside_sub _ _) hn

theorem rk_le_bal (hx : X ⊆ M.E) (hb : R.Bal X) (hv : R.verts X ⊆ W)
    (hn : W.Nonempty) : rk M X + 1 ≤ W.ncard := by
  obtain ⟨v,hv'⟩ := hn
  exact R.rk_lt_of_gap hx hv' hv (by rw [show R.grounds X = ∅ from hb];simp)

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {X Y U A : Set α} {V W T : Set β} {e : α} {v w : β}

structure Root (U : Set α) : Prop where
  three : Three M
  sub : U ⊆ M.E
  big : 2 ≤ U.ncard
  full : R.Full U

def off (v : β) := M.E \ R.star v

omit [Fintype α] [Fintype β] in
theorem off_sub (v : β) : R.off v ⊆ M.E := sdiff_subset

omit [Fintype α] [Fintype β] in
theorem off_avoid (v : β) : v ∉ R.verts (R.off v) := by
  rintro ⟨e,he,hv⟩
  exact he.2 hv

omit [Fintype α] [Fintype β] in
theorem off_closure (v : β) : M.closure (R.off v) = R.off v := by
  apply Subset.antisymm _ (M.subset_closure _ (R.off_sub v))
  intro e he
  have hg := M.closure_subset_ground _ he
  have hs := (R.supp_closure (U := R.verts (R.off v)) hg).mp
    (closure_subset_closure_of_subset_closure (R.covered (R.off_sub v)) (R.left_closure.mpr he))
  exact ⟨hg,fun h => R.off_avoid v (hs h)⟩

omit [Fintype α] [Fintype β] in
theorem off_include (hu : U ⊆ M.E) (hv : v ∉ R.verts U) : U ⊆ R.off v :=
  fun _ he => ⟨hu he,fun h => hv (R.supp_verts he h)⟩

omit [Fintype β] in
theorem root_single (h : R.Root U) (he : e ∈ M.E) : M.Indep {e} := by
  have hs := singleton_subset_iff.mpr he
  have hn : (M.E \ {e}).Nonempty := by
    by_contra hh
    have ht := ncard_le_ncard (h.sub.trans (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hh)))
    rw [ncard_singleton] at ht
    exact Nat.not_succ_le_self 1 (h.big.trans ht)
  have ht := h.three.1 _ hs (singleton_nonempty _) hn
  have ha := sep_add M hs
  have hb := rk_mono M (sdiff_subset : M.E \ {e} ⊆ M.E)
  have hc := rk_le_card M {e}
  rw [rk_indep,ncard_singleton]
  rw [ncard_singleton] at hc
  omega

theorem root_full (h : R.Root U) : R.Full M.E := by
  have hl : R.Linked M.E := R.linked_of_conn Subset.rfl (by simpa using h.three.1)
  obtain ⟨e,he⟩ := (ncard_pos (Set.toFinite U)).mp (by have := h.big;omega)
  obtain ⟨v,hv⟩ := (R.supp_nonempty _).mp (R.root_single h (h.sub he))
  exact hl _ (R.closed_grounds Subset.rfl)
    ⟨v,R.supp_verts (h.sub he) hv,R.grounds_mono h.sub (h.full (R.supp_verts he hv))⟩

theorem root_boundary (h : R.Root U) (hw : W ⊆ R.verts M.E)
    (hn : W.Nonempty) (hd : Disjoint (R.verts U) W) :
    2 ≤ (R.rim W).ncard ∧ ((R.rim W).ncard ≤ 2 → R.Full (R.touch W)) :=
  R.rim_lower (R.root_full h) h.three hw hn
    (h.big.trans (ncard_le_ncard (R.avoid_touch h.sub hd)))

theorem off_grounds (h : R.Root U) (hv : v ∉ R.verts U) :
    R.grounds (R.off v) = R.verts M.E \ {v} := by
  have hg := R.grounds_verts (R.off_sub v)
  have ht : R.verts (R.off v) ⊆ R.verts M.E \ {v} :=
    subset_sdiff.mpr ⟨R.verts_mono (R.off_sub v),disjoint_singleton_right.mpr (R.off_avoid v)⟩
  refine Subset.antisymm (hg.trans ht) ?_
  let W := (R.verts M.E \ {v}) \ R.grounds (R.off v)
  have hw : W ⊆ R.verts M.E := sdiff_subset.trans sdiff_subset
  have hd : Disjoint (R.verts U) W :=
    disjoint_sdiff_right.mono_left (h.full.trans (R.grounds_mono (R.off_include h.sub hv)))
  intro w hw'
  by_contra hne
  have hp := (R.root_boundary h hw ⟨w,hw',hne⟩ hd).1
  have hs : R.rim W ⊆ {v} := by
    intro u hu
    by_contra hn
    obtain ⟨e,x,hx,he⟩ := R.rim_edge hu
    have he' : e ∈ R.off v := by
      refine ⟨R.star_subset u (by simp [mem_star,he]),?_⟩
      rw [mem_star,he]
      exact fun he => by
        rcases he with ha|ha
        · exact hn (mem_singleton_iff.mpr ha.symm)
        · exact hx.1.2 (mem_singleton_iff.mpr (mem_singleton_iff.mp ha).symm)
    have hu' := R.supp_verts he' (show u ∈ R.supp e by simp [he])
    exact hu.2 ⟨ht hu',fun h' => hx.2 (R.closed_grounds (R.off_sub v) e he' u
      (by simp [he]) h' (by simp [he]))⟩
  have hh := ncard_le_ncard hs
  rw [ncard_singleton] at hh
  omega

theorem off_hyp (h : R.Root U) (hv : v ∈ R.verts M.E \ R.verts U) :
    Hyp M (R.off v) := by
  refine ⟨R.off_sub v,R.off_closure v,?_⟩
  have hf : R.Full (R.off v) := by
    unfold Full
    rw [R.off_grounds h hv.2]
    exact subset_sdiff.mpr ⟨R.verts_mono (R.off_sub v),disjoint_singleton_right.mpr
      (R.off_avoid v)⟩
  rw [(R.full_iff_rk (R.off_sub v)).mp hf,(R.full_iff_rk Subset.rfl).mp (R.root_full h),
    Subset.antisymm hf (R.grounds_verts (R.off_sub v)),R.off_grounds h hv.2]
  exact ncard_sdiff_singleton_add_one hv.1

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {X Y U A : Set α} {V W T : Set β} {e : α} {v w : β}

structure Core (U : Set α) (v : β) (A : Set α) : Prop where
  target : v ∈ R.verts M.E \ R.verts U
  part : Part M (R.off v) A
  sub : U ⊆ A
  full : R.Full A
  hit : Hit M (R.off v) U (R.off v \ A)

def land (v : β) (A : Set α) := (R.verts M.E \ {v}) \ R.verts A
def hanging (v : β) (W : Set β) := R.touch W \ R.star v

structure Lobe (U : Set α) (v : β) (W : Set β) : Prop where
  sub : W ⊆ R.verts M.E
  ne : W.Nonempty
  disj : Disjoint (R.verts U) W
  reg : R.Region W
  out : v ∉ W
  two : (R.rim W).ncard ≤ 2
  bal : R.Bal (R.hanging v W)

theorem core_exists (h : R.Root U) (hv : v ∈ R.verts M.E \ R.verts U) :
    ∃ A, R.Core U v A := by
  obtain ⟨A,hp,hu,hh,ht⟩ := exists_core M (R.off_include h.sub hv.2)
  exact ⟨A,hv,hp,hu,R.hit_full (hp.1.trans (R.off_sub v)) hu h.full hh,ht⟩

omit [Fintype β] in
theorem inside_touch (h : R.Root U) (W : Set β) :
    R.inside M.E W ⊆ R.touch W := by
  intro e he
  obtain ⟨w,hw⟩ := (R.supp_nonempty _).mp (R.root_single h he.1)
  exact ⟨w,hw,he.2 hw⟩

omit [Fintype β] in
theorem inside_hanging (h : R.Root U) (hv : v ∉ W) :
    R.inside M.E W ⊆ R.hanging v W :=
  fun _ he => ⟨R.inside_touch h W he,fun ht => hv (he.2 ht)⟩

omit [Fintype α] [Fintype β] in
theorem hanging_ground (v : β) (W : Set β) : R.hanging v W ⊆ M.E :=
  sdiff_subset.trans (R.touch_ground W)

omit [Fintype α] [Fintype β] in
theorem hanging_verts (v : β) (W : Set β) : R.verts (R.hanging v W) ⊆ R.verts (R.touch W) \ {v} := by
  rintro w ⟨e,he,hw⟩
  exact ⟨⟨e,he.1,hw⟩,fun h => he.2 (mem_singleton_iff.mp h ▸ hw)⟩

omit [Fintype α] [Fintype β] in
theorem rim_hanging (hv : v ∉ W) :
    R.rim W ⊆ insert v (R.verts (R.hanging v W) \ W) := by
  intro t ht
  by_cases h : t = v
  · exact Or.inl h
  obtain ⟨e,w,hw,he⟩ := R.rim_edge ht
  refine Or.inr ⟨⟨e,⟨⟨w,by simp [he],hw⟩,?_⟩,by simp [he]⟩,ht.2⟩
  have hw' : v ≠ w := by rintro rfl;exact hv hw
  simp [mem_star,he,Ne.symm h,hw']

omit [Fintype β] in
theorem core_compl (h : R.Root U) (ha : R.Core U v A) :
    R.off v \ A = R.hanging v (R.land v A) := by
  ext e
  constructor
  · rintro ⟨he,hn⟩
    refine ⟨?_,he.2⟩
    by_contra hh
    have hs : R.supp e ⊆ R.verts A := by
      intro w hw
      by_contra hw'
      exact hh ⟨w,hw,⟨R.supp_verts he.1 hw,fun heq =>
        he.2 (mem_singleton_iff.mp heq ▸ hw)⟩,hw'⟩
    have hc := R.mem_of_verts he.1 hs ha.full
    have hp := ha.part.add (R.off_sub v) (Subset.refl A)
      (singleton_subset_iff.mpr (show e ∈ R.off v \ A from ⟨he,hn⟩))
    rw [union_singleton,rk_insert_of_mem hc,rk_indep.mp (R.root_single h he.1),ncard_singleton] at hp
    omega
  · rintro ⟨ht,hn⟩
    obtain ⟨w,hw,hw'⟩ := ht
    exact ⟨⟨R.star_subset w hw,hn⟩,fun he => hw'.2 (R.supp_verts he hw)⟩

theorem core_zone (h : R.Root U) (ha : R.Core U v A) (hz : R.Zone (R.land v A) W) :
    R.Lobe U v W := by
  have hs : W ⊆ R.verts M.E := (hz.sub.trans sdiff_subset).trans sdiff_subset
  have hd : Disjoint (R.verts U) W :=
    (disjoint_sdiff_right.mono_left (R.verts_mono ha.sub)).mono_right hz.sub
  have hn : v ∉ W := fun hv => (hz.sub hv).1.2 (mem_singleton v)
  have hi := R.inside_hanging h hn
  have hl := R.region_border hz.reg hi (sdiff_subset : R.hanging v W ⊆ R.touch W)
  have hc : W ⊆ R.verts (R.hanging v W) := by
    intro w hw
    have hh := (R.off_grounds h ha.target.2).symm.subset (hz.sub hw).1
    obtain ⟨e,he,hw'⟩ := R.grounds_verts (R.off_sub v) hh
    exact ⟨e,⟨⟨w,hw',hw⟩,he.2⟩,hw'⟩
  have ht : R.hanging v W ⊆ R.off v \ A := by
    rw [R.core_compl h ha]
    exact sdiff_subset_sdiff_left (R.touch_mono hz.sub)
  have hp := ha.part.add (R.off_sub v) (Subset.refl A) ht
  have hg := R.hanging_ground v W
  have hA := ha.part.1.trans (R.off_sub v)
  have hv : R.verts (R.hanging v W) ⊆ R.verts A ∪ W := by
    intro w hw
    by_cases hwa : w ∈ R.verts A
    · exact Or.inl hwa
    refine Or.inr (by
      by_contra hn'
      have hri : w ∈ R.rim W := ⟨(R.hanging_verts v W hw).1,hn'⟩
      exact (R.rim_mono_of_closed hz.sub hz.closed hri).2
        ⟨⟨R.verts_mono hg hw,(R.hanging_verts v W hw).2⟩,hwa⟩)
  have hu := R.rk_le_verts (union_subset hA hg)
  rw [R.verts_union,hp,(R.full_iff_rk hA).mp ha.full] at hu
  have hcard := (ncard_le_ncard (union_subset (subset_union_left (t := W)) hv)).trans
    (ncard_union_le _ _)
  have hbound : rk M (R.hanging v W) ≤ W.ncard := by omega
  have hlow := (R.root_boundary h hs hz.ne hd).1
  have htop := (ncard_le_ncard (R.rim_hanging hn)).trans (ncard_insert_le _ _)
  have hh := ncard_sdiff_add_ncard_of_subset hc
  have hb : R.Bal (R.hanging v W) := by
    rcases R.linked_dichotomy hl hg with hfull|hb
    · have := (R.full_iff_rk hg).mp hfull
      omega
    exact hb
  have := R.rk_bal hl hg hb (hz.ne.mono hc)
  exact ⟨hs,hz.ne,hd,hz.reg,hn,by omega,hb⟩

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {U A B : Set α} {V W T : Set β} {a b x : β}

theorem lobe_full (h : R.Root U) (hw : R.Lobe U a W) : R.Full (R.touch W) :=
  (R.root_boundary h hw.sub hw.ne hw.disj).2 hw.two

omit [Fintype α] [Fintype β] in
theorem lobe_center (hw : R.Lobe U a W) (hf : R.Full (R.touch W)) :
    a ∈ R.rim W := by
  refine ⟨?_,hw.out⟩
  by_contra hn
  have hs : R.touch W ⊆ R.hanging a W :=
    fun _ he => ⟨he,fun hh => hn (R.supp_verts he hh)⟩
  obtain ⟨w,hw'⟩ := hw.ne
  have ht := R.grounds_mono hs (hf (R.touch_covers hw.sub hw'))
  rw [show R.grounds (R.hanging a W) = ∅ from hw.bal] at ht
  exact ht

theorem lobe_rk (h : R.Root U) (hw : R.Lobe U a W) : rk M (R.touch W) = W.ncard + 2 := by
  have ht := (R.root_boundary h hw.sub hw.ne hw.disj).1
  have he := Nat.le_antisymm hw.two ht
  rw [(R.full_iff_rk (R.touch_ground W)).mp (R.lobe_full h hw)]
  have hd := ncard_sdiff_add_ncard_of_subset (R.touch_covers hw.sub)
  unfold rim at he
  omega

theorem hanging_rk (h : R.Root U) (hw : R.Lobe U a W) :
    rk M (R.hanging a W) ≤ W.ncard := by
  have hh := R.lobe_center hw (R.lobe_full h hw)
  have hs := R.rk_le_bal (R.hanging_ground a W) hw.bal (R.hanging_verts a W)
    (hw.ne.mono (show W ⊆ R.verts (R.touch W) \ {a} from subset_sdiff.mpr
      ⟨R.touch_covers hw.sub,disjoint_singleton_right.mpr hw.out⟩))
  have ht := ncard_sdiff_singleton_add_one hh.1
  have hu := R.lobe_rk h hw
  rw [(R.full_iff_rk (R.touch_ground W)).mp (R.lobe_full h hw)] at hu
  omega

omit [Fintype α] [Fintype β] in
theorem hanging_union (ha : a ∉ W) (hb : b ∉ W) (hne : a ≠ b) :
    R.hanging a W ∪ R.hanging b W = R.touch W := by
  apply Subset.antisymm (union_subset sdiff_subset sdiff_subset)
  intro e he
  by_cases has : a ∈ R.supp e
  · refine Or.inr ⟨he,fun hbs => ?_⟩
    obtain ⟨w,hw,hw'⟩ := he
    rw [R.right_span has hbs hne] at hw
    rcases hw with ht|ht
    · exact ha (ht ▸ hw')
    · exact hb (mem_singleton_iff.mp ht ▸ hw')
  exact Or.inl ⟨he,has⟩

theorem hanging_other_rk (h : R.Root U) (hw : R.Lobe U a W)
    (hb : b ∉ W) (hne : a ≠ b) :
    W.ncard + 1 ≤ rk M (R.hanging b W) := by
  have hh := R.hanging_rk h hw
  have hl := R.region_rk hw.reg hw.ne
  have ht := rk_mono M (subset_inter (R.inside_hanging h hw.out) (R.inside_hanging h hb))
  have hs := rk_submod M (R.hanging a W) (R.hanging b W)
  rw [R.hanging_union hw.out hb hne,R.lobe_rk h hw] at hs
  omega

theorem hanging_other_full (h : R.Root U) (hw : R.Lobe U a W)
    (hb : b ∈ R.rim W) (hne : a ≠ b) :
    R.Full (R.hanging b W) ∧ R.verts (R.hanging b W) = R.verts (R.touch W) \ {b} := by
  have hl := R.hanging_other_rk h hw hb.2 hne
  have hs := R.hanging_verts b W
  have ht := ncard_sdiff_singleton_add_one hb.1
  have hu := R.lobe_rk h hw
  rw [(R.full_iff_rk (R.touch_ground W)).mp (R.lobe_full h hw)] at hu
  have ha := R.rk_le_verts (R.hanging_ground b W)
  have hm := ncard_le_ncard hs
  exact ⟨(R.full_iff_rk (R.hanging_ground b W)).mpr (by omega),
    eq_of_subset_of_ncard_le hs (by omega)⟩

omit [Fintype α] [Fintype β] in
theorem sub_lobe (hw : R.Lobe U a W) (hs : T ⊆ W) (hn : T.Nonempty)
    (hr : R.Region T) (ht : (R.rim T).ncard ≤ 2) : R.Lobe U a T :=
  ⟨hs.trans hw.sub,hn,hw.disj.mono_right hs,hr,fun h => hw.out (hs h),ht,
   R.bal_mono (sdiff_subset_sdiff_left (R.touch_mono hs)) hw.bal⟩

theorem lobes_disjoint (h : R.Root U) (hw : R.Lobe U a W) (hv : R.Lobe U b V)
    (hne : a ≠ b) : Disjoint W V := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨T,hz,_⟩ := R.zone_exists (show x ∈ W ∩ V from ⟨hx,hx'⟩)
  have hu := (R.root_boundary h (union_subset hw.sub hv.sub) (hw.ne.mono subset_union_left)
    (disjoint_union_right.mpr ⟨hw.disj,hv.disj⟩)).1
  have hs := R.rim_submod hw.sub hv.sub
  have hd := ncard_le_ncard (R.rim_mono_of_closed hz.sub hz.closed)
  have ht : (R.rim T).ncard ≤ 2 := by have := hw.two;have := hv.two;omega
  have ha := R.sub_lobe hw (hz.sub.trans inter_subset_left) hz.ne hz.reg ht
  have hb := R.sub_lobe hv (hz.sub.trans inter_subset_right) hz.ne hz.reg ht
  have low := R.hanging_other_rk h ha hb.out hne
  have high := R.hanging_rk h hb
  omega

theorem land_disjoint (h : R.Root U) (ha : R.Core U a A) (hb : R.Core U b B)
    (hne : a ≠ b) : Disjoint (R.land a A) (R.land b B) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨W,hw,hx⟩ := R.zone_exists hx
  obtain ⟨V,hv,hx'⟩ := R.zone_exists hx'
  exact disjoint_left.mp (R.lobes_disjoint h (R.core_zone h ha hw) (R.core_zone h hb hv) hne)
    hx hx'

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {U X Y P Q D J : Set α} {W T : Set β} {a b x : β}

noncomputable def attach (a : β) (W : Set β) : β := by
  classical
  exact if h : ∃ w ∈ R.rim W, w ≠ a then h.choose else a

theorem attach_rim (h : R.Root U) (hw : R.Lobe U a W) :
    R.attach a W ∈ R.rim W ∧ R.attach a W ≠ a := by
  have he : ∃ w ∈ R.rim W, w ≠ a := by
    by_contra hn
    have hs : R.rim W ⊆ {a} := fun w hw' => mem_singleton_iff.mpr
      (by by_contra ha;exact hn ⟨w,hw',ha⟩)
    have ht := (R.root_boundary h hw.sub hw.ne hw.disj).1.trans (ncard_le_ncard hs)
    rw [ncard_singleton] at ht
    omega
  unfold attach
  rw [dif_pos he]
  exact he.choose_spec

theorem lobe_pair (h : R.Root U) (hw : R.Lobe U a W) :
    R.rim W = {a,R.attach a W} := by
  have h₁ := R.lobe_center hw (R.lobe_full h hw)
  have h₂ := R.attach_rim h hw
  exact (eq_of_subset_of_ncard_le (insert_subset h₁ (singleton_subset_iff.mpr h₂.1))
    (by rw [ncard_pair (Ne.symm h₂.2)];exact hw.two)).symm

theorem lobe_supp (h : R.Root U) (hw : R.Lobe U a W) :
    R.verts (R.touch W) = W ∪ {a,R.attach a W} := by
  rw [R.verts_touch hw.sub,R.lobe_pair h hw]

theorem hanging_sub (h : R.Root U) (hw : R.Lobe U a W) :
    R.verts (R.hanging a W) ⊆ insert (R.attach a W) W := by
  have ht := R.hanging_verts a W
  rw [R.lobe_supp h hw] at ht
  exact ht.trans (by grind)

structure Marker (a : β) (W : Set β) (P : Set α) : Prop where
  sub : P ⊆ R.touch W
  verts : R.verts P ⊆ insert a W
  spans : a ∈ R.grounds P
  minimal : ∀ X ⊆ P, a ∈ R.grounds X → P ⊆ X

theorem marker_exists (h : R.Root U) (hw : R.Lobe U a W) :
    ∃ P, R.Marker a W P := by
  have ha := R.attach_rim h hw
  obtain ⟨hf,hv⟩ := R.hanging_other_full h hw ha.1 ha.2.symm
  let Y := R.hanging (R.attach a W) W
  have hy : a ∈ R.grounds Y := hf (hv.symm.subset
    ⟨(R.lobe_center hw (R.lobe_full h hw)).1,ha.2.symm⟩)
  let S := {P | P ⊆ Y ∧ a ∈ R.grounds P}
  obtain ⟨P,hp,hm⟩ := (Set.toFinite S).exists_minimal
    (show S.Nonempty from ⟨Y,Subset.rfl,hy⟩)
  have ht : R.verts Y ⊆ insert a W := by
    dsimp [Y]
    rw [hv,R.lobe_supp h hw]
    grind
  exact ⟨P,hp.1.trans sdiff_subset,(R.verts_mono hp.1).trans ht,hp.2,
    fun X hx ha => hm ⟨hx.trans hp.1,ha⟩ hx⟩

omit [Fintype α] [Fintype β] in
theorem marker_meets (hp : R.Marker a W P) : ∃ e ∈ P, a ∈ R.supp e :=
  R.grounds_verts (hp.sub.trans (R.touch_ground W)) hp.spans

theorem rk_both_span (hx : X ⊆ M.E) (hy : Y ⊆ M.E)
    (ha : a ∈ R.grounds X) (hb : a ∈ R.grounds Y) :
    rk M (X ∪ Y) < rk M X + rk M Y := by
  by_contra! hn
  have he := Nat.le_antisymm (rk_union_le _ _ _) hn
  have hd := R.incl_ground hx
  have hd' := R.incl_ground hy
  have hf := rk_add_of_covered hd hd' (singleton_subset_iff.mpr
    (show Sum.inr a ∈ R.N.closure (Sum.inl '' X) from ha))
    (singleton_subset_iff.mpr (show Sum.inr a ∈ R.N.closure (Sum.inl '' Y) from hb))
    (by rw [← image_union,R.rk_left,R.rk_left,R.rk_left,he])
  have ht := R.rk_right {a}
  rw [image_singleton,ncard_singleton] at ht
  rw [union_self,ht] at hf
  omega

theorem marker_split (hp : R.Marker a W P) (hq : R.Marker a T Q) (hd : Disjoint W T)
    (hs : P ⊆ J) (ht : Q ⊆ J) (hj : J ⊆ M.E) (hm : Part M J D)
    (hne : (P ∩ D).Nonempty) : Q ⊆ D := by
  have hv : R.verts P ∩ R.verts Q ⊆ {a} := by
    intro x hx
    rcases hp.verts hx.1 with ha|hw
    · exact ha
    rcases hq.verts hx.2 with ha|ht'
    · exact ha
    exact (disjoint_left.mp hd hw ht').elim
  have hg := hs.trans hj
  have hg' := ht.trans hj
  have hl := R.rk_both_span hg hg' hp.spans hq.spans
  by_contra hn
  have ha : a ∉ R.grounds (Q ∩ D) := fun h => hn ((hq.minimal _ inter_subset_left h).trans
    inter_subset_right)
  obtain ⟨e,he,he'⟩ := hne
  have hb : a ∉ R.grounds (P \ D) := fun h => (hp.minimal _ sdiff_subset h he).2 he'
  have h₁ := R.rk_touch (Y := P ∩ D) (inter_subset_left.trans hg') (inter_subset_left.trans hg)
    ((inter_subset_inter (R.verts_mono inter_subset_left) (R.verts_mono inter_subset_left)).trans
      ((inter_comm _ _).subset.trans hv)) ha
  have h₂ := R.rk_touch (Y := Q \ D) (sdiff_subset.trans hg) (sdiff_subset.trans hg')
    ((inter_subset_inter (R.verts_mono sdiff_subset) (R.verts_mono sdiff_subset)).trans hv) hb
  have h₃ := hm.add hj (union_subset (inter_subset_right : Q ∩ D ⊆ D)
    (inter_subset_right : P ∩ D ⊆ D))
    (union_subset (sdiff_subset_sdiff_left hs) (sdiff_subset_sdiff_left ht))
  rw [show (Q ∩ D ∪ P ∩ D) ∪ (P \ D ∪ Q \ D) = P ∪ Q by grind] at h₃
  have h₄ := rk_union_le M (P ∩ D) (P \ D)
  have h₅ := rk_union_le M (Q ∩ D) (Q \ D)
  rw [inter_union_sdiff] at h₄ h₅
  omega

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {U X Y P Q D J : Set α} {C W T : Set β} {A : β → Set α} {a b x y : β} {e : α}

structure Pack (U : Set α) (C : Set β) (A : β → Set α) : Prop where
  root : R.Root U
  core : ∀ a ∈ C, R.Core U a (A a)
  apart : ∀ a ∈ C, ∀ b ∈ C, a ∉ R.land b (A b)

def Wing (C : Set β) (A : β → Set α) (a : β) (W : Set β) : Prop :=
  a ∈ C ∧ R.Zone (R.land a (A a)) W

def inner (C : Set β) (A : β → Set α) : Set α :=
  {e | ∃ a W, R.Wing C A a W ∧ e ∈ R.inside M.E W}

def fringe (C : Set β) (A : β → Set α) : Set α :=
  {e | ∃ a W, R.Wing C A a W ∧ e ∈ R.hanging a W}

def outside (C : Set β) (A : β → Set α) (x : β) : Prop :=
  ∀ a ∈ C, x ∉ R.land a (A a)

omit [Fintype α] [Fintype β] in
noncomputable def proj (C : Set β) (A : β → Set α) (x : β) : β := by
  classical
  exact if h : ∃ t, ∃ a W, R.Wing C A a W ∧ x ∈ W ∧ R.attach a W = t
    then h.choose else x

noncomputable def tag (C : Set β) (A : β → Set α) (x : β) : Set β :=
  {R.proj C A x,R.proj C A (R.proj C A x)}


omit [Fintype α] in
theorem proj_outside (hx : R.outside C A x) : R.proj C A x = x := by
  unfold proj
  split
  · rename_i h
    obtain ⟨t,a,W,hw,ht,_⟩ := h
    exact (hx a hw.1 (hw.2.sub ht)).elim
  rfl

omit [Fintype α] [Fintype β] in
theorem outside_iff : R.outside C A x ↔ ¬ ∃ a W, R.Wing C A a W ∧ x ∈ W := by
  constructor
  · rintro h ⟨a,W,hw,hx⟩
    exact h a hw.1 (hw.2.sub hx)
  intro h a ha hx
  obtain ⟨W,hw,hx⟩ := R.zone_exists hx
  exact h ⟨a,W,⟨ha,hw⟩,hx⟩

variable {R}
namespace Pack
variable (H : R.Pack U C A)
include H

theorem lobe (hw : R.Wing C A a W) : R.Lobe U a W :=
  R.core_zone H.root (H.core _ hw.1) hw.2

theorem distinct (hw : R.Wing C A a W) (ht : R.Wing C A b T) (hne : a ≠ b) :
    Disjoint W T := R.lobes_disjoint H.root (H.lobe hw) (H.lobe ht) hne

theorem unique (hw : R.Wing C A a W) (ht : R.Wing C A b T)
    (hi : (W ∩ T).Nonempty) : a = b ∧ W = T := by
  have he : a = b := by
    by_contra hn
    obtain ⟨x,hx,hx'⟩ := hi
    exact disjoint_left.mp (H.distinct hw ht hn) hx hx'
  subst b
  exact ⟨rfl,R.zone_unique hw.2 ht.2 hi⟩

omit [Fintype α] [Fintype β] in
theorem exclude (hw : R.Wing C A a W) (hb : b ∈ C) : b ∉ W :=
  fun h => H.apart b hb a hw.1 (hw.2.sub h)

theorem proj_of_mem (hw : R.Wing C A a W) (hx : x ∈ W) :
    R.proj C A x = R.attach a W := by
  have h : ∃ t, ∃ a W, R.Wing C A a W ∧ x ∈ W ∧ R.attach a W = t :=
    ⟨_,a,W,hw,hx,rfl⟩
  unfold proj
  rw [dif_pos h]
  obtain ⟨b,T,ht,htx,he⟩ := h.choose_spec
  obtain ⟨rfl,rfl⟩ := H.unique hw ht ⟨x,hx,htx⟩
  exact he.symm

theorem reciprocal (hw : R.Wing C A a W) (ht : R.Wing C A b T)
    (ha : R.attach a W ∈ T) :
    a ≠ b ∧ R.attach b T ∈ W := by
  have hb := R.attach_rim H.root (H.lobe hw)
  obtain ⟨e,x,hx,he⟩ := R.rim_edge hb.1
  have hd : x ∉ T := by
    intro hx'
    obtain ⟨_,rfl⟩ := H.unique hw ht ⟨x,hx,hx'⟩
    exact hb.1.2 ha
  have hr : x ∈ R.rim T :=
    ⟨⟨e,⟨_,by rw [he];exact mem_insert _ _,ha⟩,by simp [he]⟩,hd⟩
  rw [R.lobe_pair H.root (H.lobe ht)] at hr
  have hx' : x = R.attach b T := by
    rcases hr with h|h
    · exact (H.exclude hw ht.1 (h ▸ hx)).elim
    exact h
  have hn : a ≠ b := by
    rintro rfl
    have hm := R.rim_mono_of_closed hw.2.sub hw.2.closed hb.1
    exact hm.2 (ht.2.sub ha)
  exact ⟨hn,hx' ▸ hx⟩

theorem tag_of_mem (hw : R.Wing C A a W) (hx : x ∈ W) :
    R.tag C A x = R.tag C A (R.attach a W) := by
  unfold tag
  rw [H.proj_of_mem hw hx]
  by_cases ho : R.outside C A (R.attach a W)
  · simp only [R.proj_outside ho]
  rw [R.outside_iff,not_not] at ho
  obtain ⟨b,T,ht,ha⟩ := ho
  rw [H.proj_of_mem ht ha,H.proj_of_mem hw (H.reciprocal hw ht ha).2,pair_comm]

theorem tag_fringe (he : e ∈ R.fringe C A) (hx : x ∈ R.supp e) (hy : y ∈ R.supp e) :
    R.tag C A x = R.tag C A y := by
  obtain ⟨a,W,hw,hh⟩ := he
  have ht : ∀ u ∈ R.supp e, R.tag C A u = R.tag C A (R.attach a W) := by
    intro u hu
    rcases R.hanging_sub H.root (H.lobe hw) (R.supp_verts hh hu) with h|h
    · rw [h]
    exact H.tag_of_mem hw h
  exact (ht x hx).trans (ht y hy).symm

theorem tag_together (ht : R.Together (R.fringe C A) T) (hx : x ∈ T) (hy : y ∈ T) :
    R.tag C A x = R.tag C A y :=
  ht {u | R.tag C A x = R.tag C A u}
    (fun _ he _ hv heq _ hu => Eq.trans heq (H.tag_fringe he hv hu)) ⟨x,hx,rfl⟩ hy

omit [Fintype α] in
theorem tag_center (ha : a ∈ C) : R.tag C A a = {a} := by
  have hh := R.proj_outside (show R.outside C A a from H.apart _ ha)
  simp [tag,hh]

theorem probe (ha : a ∈ C) : Probe M U (R.inner C A) (R.fringe C A) (R.star a) := by
  have hc := H.core _ ha
  refine ⟨R.off a,R.off_hyp H.root hc.target,R.off_include H.root.sub hc.target.2,?_,?_,
    (sdiff_sdiff_cancel_left (R.star_subset a)).symm⟩
  · rintro e ⟨b,T,ht,he⟩
    exact ⟨he.1,fun h => H.exclude ht ha (he.2 h)⟩
  intro D hd hdis e he
  have ht := hc.hit _ hd hdis he
  rw [R.core_compl H.root hc] at ht
  obtain ⟨⟨x,hx,hx'⟩,hn⟩ := ht
  obtain ⟨W,hw,hw'⟩ := R.zone_exists hx'
  exact ⟨a,W,⟨ha,hw⟩,⟨x,hx,hw'⟩,hn⟩

end Pack
end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {U P Q D J S : Set α} {C W T : Set β} {A : β → Set α} {a b x y : β} {e f : α}

def band (C : Set β) (A : β → Set α) (a : β) : Set α :=
  {e | ∃ W P, R.Wing C A a W ∧ R.Marker a W P ∧ e ∈ P}
def allBands (C : Set β) (A : β → Set α) : Set α :=
  {e | ∃ a, e ∈ R.band C A a}
def bandColor (C : Set β) (A : β → Set α) (d : β → β) (p : β → β → Prop) : Set α :=
  {e | ∃ a W P, R.Wing C A a W ∧ p (R.attach a W) (d a) ∧ R.Marker a W P ∧ e ∈ P}

def Dense (C : Set β) (A : β → Set α) (d : β → β) : Prop :=
  ∀ a ∈ C, (∃ W, R.Wing C A a W ∧ R.attach a W = d a) ∧
    (∃ T, R.Wing C A a T ∧ R.attach a T ≠ d a)

variable {R}
namespace Pack
variable (H : R.Pack U C A)
include H

theorem tag_same (hw : R.Wing C A a W) (ht : R.Wing C A a T)
    (hx : x ∈ W) (hy : y ∈ T) (he : R.tag C A x = R.tag C A y) :
    R.attach a W = R.attach a T := by
  have hp : R.proj C A x ∈ R.tag C A y := he.subset (mem_insert _ _)
  unfold tag at hp
  rw [H.proj_of_mem hw hx,H.proj_of_mem ht hy] at hp
  rcases hp with hp|hp
  · exact hp
  by_cases ho : R.outside C A (R.attach a T)
  · exact (mem_singleton_iff.mp hp).trans (R.proj_outside ho)
  rw [R.outside_iff,not_not] at ho
  obtain ⟨b,V,hv,hb⟩ := ho
  have hh := (mem_singleton_iff.mp hp).trans (H.proj_of_mem hv hb)
  have hm : R.attach a W ∈ T := hh.symm ▸ (H.reciprocal ht hv hb).2
  exact ((H.reciprocal hw ht hm).1 rfl).elim

theorem tag_other (ha : a ∈ C) (he : R.tag C A x = R.tag C A a) (hn : x ≠ a) :
    ∃ b W, R.Wing C A b W ∧ b ≠ a ∧ x ∈ W := by
  have hp : R.proj C A x ∈ R.tag C A a := he.subset (mem_insert _ _)
  rw [H.tag_center ha,mem_singleton_iff] at hp
  have ho : ¬ R.outside C A x := fun h => hn ((R.proj_outside h).symm.trans hp)
  rw [R.outside_iff,not_not] at ho
  obtain ⟨b,W,hw,hx⟩ := ho
  exact ⟨b,W,hw,fun h => (R.attach_rim H.root (H.lobe hw)).2
    (((H.proj_of_mem hw hx).symm.trans hp).trans h.symm),hx⟩

theorem band_distinct (he : e ∈ R.band C A a) (hf : f ∈ R.band C A b)
    (hne : a ≠ b) : Disjoint (R.supp e) (R.supp f) := by
  obtain ⟨W,P,hw,hp,he⟩ := he
  obtain ⟨T,Q,ht,hq,hf⟩ := hf
  rw [disjoint_left]
  intro x hx hy
  rcases hp.verts (R.supp_verts he hx) with ha|ha <;>
    rcases hq.verts (R.supp_verts hf hy) with hb|hb
  · exact hne (ha.symm.trans hb)
  · exact H.exclude ht hw.1 (ha ▸ hb)
  · exact H.exclude hw ht.1 (hb ▸ ha)
  exact disjoint_left.mp (H.distinct hw ht hne) ha hb

omit [Fintype α] [Fintype β] in
theorem band_star (he : e ∈ R.band C A a) (hb : b ∈ C) (hs : e ∈ R.star b) : a = b := by
  obtain ⟨W,P,hw,hp,he⟩ := he
  rcases hp.verts (R.supp_verts he hs) with h|h
  · exact h.symm
  exact (H.exclude hw hb h).elim

omit H [Fintype α] [Fintype β] in
theorem all_ground (R : Rep M β) (C : Set β) (A : β → Set α) : R.allBands C A ⊆ M.E := by
  rintro e ⟨a,W,P,hw,hp,he⟩
  exact R.touch_ground W (hp.sub he)

theorem band_part (a : β) : Part M (R.allBands C A) (R.band C A a) := by
  have hs : R.band C A a ⊆ R.allBands C A := fun _ he => ⟨a,he⟩
  have hg := all_ground R C A
  have hd : Disjoint (R.verts (R.band C A a)) (R.verts (R.allBands C A \ R.band C A a)) := by
    rw [disjoint_left]
    rintro x ⟨e,he,hx⟩ ⟨f,⟨⟨b,hf⟩,hn⟩,hy⟩
    exact disjoint_left.mp (H.band_distinct he hf (by rintro rfl;exact hn hf)) hx hy
  have ht := R.rk_disjoint (hs.trans hg) (sdiff_subset.trans hg) hd
  rw [union_sdiff_cancel hs] at ht
  exact ⟨hs,ht⟩

theorem band_step (hw : R.Wing C A a W) (ht : R.Wing C A a T)
    (hne : W ≠ T) (hp : R.Marker a W P) (hq : R.Marker a T Q)
    (hd : Part M (R.allBands C A) D) (hi : (P ∩ D).Nonempty) : Q ⊆ D := by
  have hdis : Disjoint W T := by
    rw [disjoint_left]
    exact fun x hx hy => hne (H.unique hw ht ⟨x,hx,hy⟩).2
  exact R.marker_split (J := R.allBands C A) hp hq hdis (fun _ he => ⟨a,W,P,hw,hp,he⟩)
    (fun _ he => ⟨a,T,Q,ht,hq,he⟩) (all_ground _ _ _) hd hi

theorem band_solid {d : β → β} (hh : R.Dense C A d) (hd : Part M (R.allBands C A) D)
    (hi : (R.band C A a ∩ D).Nonempty) : R.band C A a ⊆ D := by
  obtain ⟨e,⟨W,P,hw,hp,he⟩,he'⟩ := hi
  rintro f ⟨T,Q,ht,hq,hf⟩
  by_cases hn : W ≠ T
  · exact H.band_step hw ht hn hp hq hd ⟨e,he,he'⟩ hf
  obtain rfl := not_not.mp hn
  obtain ⟨⟨X,hx,hx'⟩,⟨Y,hy,hy'⟩⟩ := hh a hw.1
  have hother : ∃ V, R.Wing C A a V ∧ W ≠ V := by
    by_cases h : W = X
    · exact ⟨Y,hy,by rintro rfl;exact hy' (h.symm ▸ hx')⟩
    exact ⟨X,hx,h⟩
  obtain ⟨V,hv,hn⟩ := hother
  obtain ⟨B,hb⟩ := R.marker_exists H.root (H.lobe hv)
  have hsub := H.band_step hw hv hn hp hb hd ⟨e,he,he'⟩
  obtain ⟨g,hg,_⟩ := R.marker_meets hb
  exact H.band_step hv ht hn.symm hb hq hd ⟨g,hg,hsub hg⟩ hf

end Pack
end FM.Rep

namespace FM
open Matroid Set
variable {α : Type} [Fintype α]

def High (M : Matroid α) (U I F J K L S : Set α) : Prop :=
  Probe M U I F S ∧ (S ∩ K).Nonempty ∧ (S ∩ L).Nonempty ∧
  ∀ D, Part M J D → (S ∩ D).Nonempty → S ∩ J ⊆ D

namespace Rep.Pack
variable {β : Type} [Fintype β] {M : Matroid α} {R : Rep M β}
variable {U P Q X D J S : Set α} {C W T : Set β} {A : β → Set α} {a b x y : β} {e f : α}
variable {d : β → β} (H : R.Pack U C A)
include H

theorem color_meets {p : β → β → Prop} (hw : R.Wing C A a W)
    (hc : p (R.attach a W) (d a)) :
    (R.star a ∩ R.bandColor C A d p).Nonempty := by
  obtain ⟨P,hp⟩ := R.marker_exists H.root (H.lobe hw)
  obtain ⟨e,he,hv⟩ := R.marker_meets hp
  exact ⟨e,hv,a,W,P,hw,hc,hp,he⟩

theorem star_high (hh : R.Dense C A d) (ha : a ∈ C) :
    High M U (R.inner C A) (R.fringe C A) (R.allBands C A)
      (R.bandColor C A d Eq) (R.bandColor C A d Ne) (R.star a) := by
  obtain ⟨⟨W,hw,h₁⟩,⟨T,ht,h₂⟩⟩ := hh a ha
  refine ⟨H.probe ha,H.color_meets hw h₁,H.color_meets ht h₂,?_⟩
  rintro D hd ⟨e,he,hed⟩ f ⟨hf,b,hb⟩
  obtain ⟨c,hc⟩ := hd.1 hed
  obtain rfl := H.band_star hb ha hf
  obtain rfl := H.band_star hc ha he
  exact H.band_solid hh hd ⟨e,hc,hed⟩ hb

theorem single_when_center (hx : X ⊆ M.E) (hi : R.inner C A ⊆ X)
    (ht : R.Together (R.fringe C A) (R.missing X))
    (ha : a ∈ C) (hv : a ∈ R.missing X)
    (hs : (M.E \ X) ∩ R.allBands C A ⊆ R.band C A a) :
    R.missing X = {a} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hv)
  intro x hx'
  by_contra hn
  obtain ⟨b,W,hw,hb,hw'⟩ := H.tag_other ha (H.tag_together ht hx' hv) hn
  have hcl := R.closed_missing hx
  have hm : W ⊆ R.missing X :=
    hw.2.reg _ (R.closed_mono hcl (show R.inside M.E W ⊆ X from
      fun _ h => hi ⟨b,W,hw,h⟩)) ⟨x,hw',hx'⟩
  obtain ⟨P,hp⟩ := R.marker_exists H.root (H.lobe hw)
  obtain ⟨e,he,he'⟩ := R.marker_meets hp
  have ho : b ∉ R.missing X := by
    intro hh
    have hh' := H.tag_together ht hh hv
    rw [H.tag_center hw.1,H.tag_center ha,singleton_eq_singleton_iff] at hh'
    exact hb hh'
  have hne : e ∉ X := by
    intro hex
    obtain ⟨w,hw₁,hw₂⟩ := hp.sub he
    exact ho (hcl e hex w hw₁ (hm hw₂) he')
  have hit := hs (show e ∈ (M.E \ X) ∩ R.allBands C A from
    ⟨⟨R.star_subset b he',hne⟩,b,W,P,hw,hp,he⟩)
  exact hb (H.band_star hit hw.1 he').symm

theorem high_star (hh : High M U (R.inner C A) (R.fringe C A) (R.allBands C A)
      (R.bandColor C A d Eq) (R.bandColor C A d Ne) S) :
    ∃ a ∈ C, S = R.star a := by
  obtain ⟨⟨X,hx,hu,hi,hf,rfl⟩,⟨e,he,a,W,P,hw,h₁,hp,hep⟩,
    ⟨f,hf',b,T,Q,ht,h₂,hq,hfq⟩,hc⟩ := hh
  have htog := R.together_missing hx (R.root_full H.root) hu H.root.full hf
  have heb : e ∈ R.band C A a := ⟨W,P,hw,hp,hep⟩
  have hfb : f ∈ R.band C A b := ⟨T,Q,ht,hq,hfq⟩
  have hsub := hc _ (H.band_part a) ⟨e,he,heb⟩
  have hfa := hsub (show f ∈ (M.E \ X) ∩ R.allBands C A from ⟨hf',b,hfb⟩)
  have heq : a = b := by
    by_contra hn
    obtain ⟨y,hy',_⟩ := hq.sub hfq
    exact disjoint_left.mp (H.band_distinct hfa hfb hn) hy' hy'
  subst b
  refine ⟨a,hw.1,R.star_of_single_missing hx.2.1
    (H.single_when_center hx.1 hi htog hw.1 ?_ hsub)⟩
  by_contra hn
  obtain ⟨x,hxe,hxm⟩ := R.sdiff_hits_missing hx.2.1 he
  obtain ⟨y,hyf,hym⟩ := R.sdiff_hits_missing hx.2.1 hf'
  have hw' : x ∈ W := (hp.verts (R.supp_verts hep hxe)).resolve_left
    (fun h => hn (h ▸ hxm))
  have ht' : y ∈ T := (hq.verts (R.supp_verts hfq hyf)).resolve_left
    (fun h => hn (h ▸ hym))
  exact h₂ ((H.tag_same hw ht hw' ht' (H.tag_together htog hxm hym)).symm.trans h₁)

theorem high_iff (hh : R.Dense C A d) (S : Set α) :
    High M U (R.inner C A) (R.fringe C A) (R.allBands C A)
      (R.bandColor C A d Eq) (R.bandColor C A d Ne) S ↔ ∃ a ∈ C, S = R.star a := by
  refine ⟨H.high_star,?_⟩
  rintro ⟨a,ha,rfl⟩
  exact H.star_high hh ha

end Rep.Pack
end FM

namespace FM
open Set
variable {α : Type} {L A B : Set (Set α)} {S T Q : Set α} {e : α}

def Thin (L : Set (Set α)) : Prop :=
  ∀ S ∈ L, ∀ T ∈ L, ∀ Q ∈ L, ∀ e ∈ S, e ∈ T → e ∈ Q → S = T ∨ S = Q ∨ T = Q

def Peel (L : Set (Set α)) : Prop :=
  ∀ B ⊆ L, B.Nonempty → ∃ S ∈ B, ∃ e ∈ S, ∀ T ∈ B, e ∈ T → S = T

def Pick (P : Fin 3 → Set α) (D S : Set α) : Prop :=
  ∃ i, (S ∩ P i ∩ D).Nonempty ∧ Disjoint S (P (i + 2))

def CodeAt (P : Fin 3 → Set α) (D S : Set α) (p : Prop) (i : Fin 3) : Prop :=
  (S ∩ P i).Nonempty ∧ Disjoint S (P (i+2)) ∧ ((S ∩ P i ∩ D).Nonempty ↔ p)

def Individual (P : Fin 3 → Set α) (A : Set (Set α)) : Prop :=
  ∀ S ∈ A, ∃ e, Pick P {e} S ∧ ∀ T ∈ A, Pick P {e} T → T = S

def PartialCode (L B A : Set (Set α)) : Prop :=
  ∃ (P : Fin 3 → Set α) (D : Set α),
    Individual P A ∧ (∀ S ∈ A, ∃ i, CodeAt P D S (S ∈ B) i) ∧
    ∀ S ∈ L \ A, Disjoint S D ∧ ∀ i, Disjoint S (P i)

lemma CodeAt.iff_pick {P : Fin 3 → Set α} {D : Set α} {p : Prop} {i : Fin 3}
    (h : CodeAt P D S p i) : Pick P D S ↔ p := by
  refine ⟨?_,fun h' => ⟨i,h.2.2.mpr h',h.2.1⟩⟩
  rintro ⟨j,⟨x,⟨hx,hx'⟩,hd⟩,hn⟩
  have hj : j = i ∨ j = i + 2 ∨ i = j + 2 := by omega
  rcases hj with he|he|he
  · subst j
    exact h.2.2.mp ⟨x,⟨hx,hx'⟩,hd⟩
  · exact (disjoint_left.mp h.2.1 hx (he ▸ hx')).elim
  obtain ⟨y,hy,hy'⟩ := h.1
  exact (disjoint_left.mp hn hy (he ▸ hy')).elim

lemma pick_one {P : Fin 3 → Set α} : Pick P {e} S ↔
    e ∈ S ∧ ∃ i, e ∈ P i ∧ Disjoint S (P (i + 2)) := by
  constructor
  · rintro ⟨i,⟨x,⟨hx,hh⟩,he⟩,hd⟩
    obtain rfl := mem_singleton_iff.mp he
    exact ⟨hx,i,hh,hd⟩
  rintro ⟨he,i,hp,hd⟩
  exact ⟨i,⟨e,⟨he,hp⟩,rfl⟩,hd⟩

lemma partial_step (hl : Thin L) (ha : A ⊆ L) (hc : PartialCode L B A)
    (hs : S ∈ L \ A) (he : e ∈ S) (hp : ∀ T ∈ L \ A, e ∈ T → S = T) :
    PartialCode L B (insert S A) := by
  classical
  obtain ⟨P,D,hold,hA,hD⟩ := hc
  have ht : ∃ i : Fin 3, ∀ T ∈ A, e ∈ T → ∃ j, CodeAt P D T (T ∈ B) j ∧ i = j + 1 := by
    by_cases h : ∃ T ∈ A, e ∈ T
    · obtain ⟨T,hT,heT⟩ := h
      obtain ⟨j,hj⟩ := hA T hT
      refine ⟨j+1,fun Q hQ heQ => ?_⟩
      have h' : T = Q := (hl S hs.1 T (ha hT) Q (ha hQ) e he heT heQ).resolve_left
        (fun h => hs.2 (h.symm ▸ hT)) |>.resolve_left (fun h => hs.2 (h.symm ▸ hQ))
      subst Q
      exact ⟨j,hj,rfl⟩
    exact ⟨0,fun T hT heT => (h ⟨T,hT,heT⟩).elim⟩
  obtain ⟨i,hi⟩ := ht
  let P' := fun j => if j = i then insert e (P j) else P j
  let D' := if S ∈ B then insert e D else D
  have hP : ∀ j, P j ⊆ P' j := by intro j;unfold P';split <;> simp
  have hP' : ∀ j, P' j ⊆ insert e (P j) := by intro j;unfold P';split <;> simp
  have hD' : D' ⊆ insert e D := by unfold D';split <;> simp
  have hD₁ : D ⊆ D' := by unfold D';split <;> simp
  have ef : ∀ j, e ∉ P j := fun j => disjoint_left.mp ((hD _ hs).2 j) he
  have stay : ∀ T ∈ A, ∀ j, Disjoint T (P j) → Disjoint T (P' j) ∨
      (∀ x ∈ T, x ∉ P (j+1)) := by
    intro T hT j hj
    by_cases h : e ∈ T ∧ j = i
    · obtain ⟨k,hk,hki⟩ := hi T hT h.1
      rw [h.2,hki,show k + 1 + 1 = k + 2 by omega]
      exact Or.inr (fun x hx => disjoint_left.mp hk.2.1 hx)
    left
    unfold P'
    split
    · rename_i hji
      exact disjoint_insert_right.mpr ⟨fun he => h ⟨he,hji⟩,hj⟩
    exact hj
  refine ⟨P',D',?_,?_,?_⟩
  · rintro T (rfl|hT)
    · refine ⟨e,pick_one.mpr ⟨he,i,by simp [P'],?_⟩,?_⟩
      · have hn : i+2 ≠ i := by omega
        simpa [P',hn] using (hD _ hs).2 (i+2)
      rintro Q (hQ|hQ) h
      · exact hQ
      obtain ⟨heQ,j,hej,hdj⟩ := pick_one.mp h
      have heq : j = i := by by_contra hn;exact ef j (by simpa [P',hn] using hej)
      obtain ⟨k,hk,hki⟩ := hi Q hQ heQ
      rw [heq,hki,show k+1+2=k by omega] at hdj
      obtain ⟨x,hx,hx'⟩ := hk.1
      exact (disjoint_left.mp hdj hx (hP k hx')).elim
    obtain ⟨x,hx,hx'⟩ := hold T hT
    obtain ⟨hxT,j,hxj,hj⟩ := pick_one.mp hx
    refine ⟨x,pick_one.mpr ⟨hxT,j,hP j hxj,?_⟩,?_⟩
    · have h := stay T hT (j+2) hj
      rw [show j+2+1=j by omega] at h
      exact h.resolve_right (fun h => h x hxT hxj)
    rintro Q hQ hq
    obtain ⟨hxQ,k,hxk,hk⟩ := pick_one.mp hq
    have hne : x ≠ e := by rintro rfl;exact ef j hxj
    rcases hQ with hQ|hQ
    · obtain rfl := hQ
      exact (disjoint_left.mp ((hD _ hs).2 j) hxQ hxj).elim
    exact hx' Q hQ (pick_one.mpr ⟨hxQ,k,(hP' k hxk).resolve_left hne,hk.mono_right (hP _)⟩)
  · rintro T (rfl|hT)
    · have he' : e ∈ P' i := by simp [P']
      have hn : i+2 ≠ i := by omega
      refine ⟨i,⟨e,he,he'⟩,by simpa [P',hn] using (hD _ hs).2 (i+2),?_⟩
      constructor
      · rintro ⟨x,⟨hx,_⟩,hd⟩
        by_contra hn
        exact disjoint_left.mp (hD _ hs).1 hx (by simpa [D',hn] using hd)
      exact fun h => ⟨e,⟨he,he'⟩,by simp [D',h]⟩
    have hchoose : ∃ j, CodeAt P D T (T ∈ B) j ∧ (e ∈ T → i = j+1) := by
      by_cases heT : e ∈ T
      · obtain ⟨j,hj,h⟩ := hi T hT heT
        exact ⟨j,hj,fun _ => h⟩
      obtain ⟨j,hj⟩ := hA T hT
      exact ⟨j,hj,fun h => (heT h).elim⟩
    obtain ⟨j,hj,h⟩ := hchoose
    have hm : ∀ k, k ≠ j+1 → ∀ x ∈ T, x ∈ P' k → x ∈ P k := by
      intro k hk x hx hx'
      unfold P' at hx'
      split at hx'
      · rename_i hki
        exact hx'.resolve_left (fun hxe => hk (hki.trans (h (hxe ▸ hx))))
      exact hx'
    have hn₁ : j+2 ≠ j+1 := by omega
    have hn₂ : j ≠ j+1 := by omega
    refine ⟨j,hj.1.mono (inter_subset_inter_right _ (hP j)),?_,?_⟩
    · rw [disjoint_left]
      exact fun x hx hx' => disjoint_left.mp hj.2.1 hx (hm _ hn₁ x hx hx')
    rw [← hj.2.2]
    constructor
    · rintro ⟨x,⟨hx,hx'⟩,hd⟩
      have hv := hm _ hn₂ x hx hx'
      refine ⟨x,⟨hx,hv⟩,(hD' hd).resolve_left ?_⟩
      rintro rfl
      exact disjoint_left.mp ((hD _ hs).2 j) he hv
    rintro ⟨x,⟨hx,hx'⟩,hd⟩
    exact ⟨x,⟨hx,hP j hx'⟩,hD₁ hd⟩
  intro T hT
  have hs' : T ∈ L \ A := ⟨hT.1,fun h => hT.2 (Or.inr h)⟩
  have hn : e ∉ T := fun h => hT.2 (Or.inl (hp _ hs' h).symm)
  exact ⟨(disjoint_insert_right.mpr ⟨hn,(hD _ hs').1⟩).mono_right hD',
    fun j => (disjoint_insert_right.mpr ⟨hn,(hD _ hs').2 j⟩).mono_right (hP' j)⟩

lemma code_family [Fintype α] (hl : Thin L) (hp : Peel L) (B : Set (Set α)) :
    ∃ (P : Fin 3 → Set α) (D : Set α), Individual P L ∧ ∀ S ∈ L, Pick P D S ↔ S ∈ B := by
  let Z := {A | A ⊆ L ∧ PartialCode L B A}
  have hz : Z.Nonempty := ⟨∅,empty_subset _,fun _ => ∅,∅,by simp [Individual],by simp,by simp⟩
  obtain ⟨A,⟨ha,hc⟩,hm⟩ := (Set.toFinite Z).exists_maximal hz
  have he : L ⊆ A := by
    by_contra hh
    obtain ⟨S,hs,e,he,h⟩ := hp (L \ A) sdiff_subset (sdiff_nonempty.mpr hh)
    have ht := hm (show insert S A ∈ Z from ⟨insert_subset hs.1 ha,partial_step hl ha hc hs he h⟩)
      (subset_insert S A)
    exact hs.2 (ht (mem_insert _ _))
  obtain ⟨P,D,hi,h,_⟩ := hc
  exact ⟨P,D,by rwa [Subset.antisymm he ha],fun S hs => (h S (he hs)).choose_spec.iff_pick⟩
lemma select_family [Fintype α] (hl : Thin L) (hp : Peel L) (B : Set (Set α)) :
    ∃ (P : Fin 3 → Set α) (D : Set α), ∀ S ∈ L, Pick P D S ↔ S ∈ B := by
  obtain ⟨P,D,_,h⟩ := code_family hl hp B
  exact ⟨P,D,h⟩

end FM

namespace FM
open Matroid Set
variable {α : Type} [Fintype α]
def Low (M : Matroid α) (U F : Set α) (P : Fin 3 → Set α) (D S : Set α) : Prop :=
  Probe M U F F S ∧ Pick P D S

namespace Rep
variable {β : Type} [Fintype β] {M : Matroid α} (R : Rep M β)
variable {U F S T Q X : Set α} {V W Z C : Set β} {A : β → Set α} {e : α} {a : β}

structure Block (U F S : Set α) (W : Set β) : Prop where
  sub : W ⊆ R.verts M.E
  ne : W.Nonempty
  avoid : Disjoint (R.verts U) W
  closed : R.VClosed F W
  conn : R.Together F W
  eq : S = R.touch W \ F

theorem probe_block (h : R.Root U) (hs : Probe M U F F S) :
    ∃ W, R.Block U F S W := by
  obtain ⟨X,hx,hu,hi,hf,rfl⟩ := hs
  refine ⟨R.missing X,sdiff_subset,R.missing_ne hx,
    disjoint_sdiff_right.mono_left (h.full.trans (R.grounds_mono hu)),
    R.closed_mono (R.closed_missing hx.1) hi,
    R.together_missing hx (R.root_full h) hu h.full hf,?_⟩
  apply Subset.antisymm
  · exact fun _ he => ⟨R.sdiff_hits_missing hx.2.1 he,fun h => he.2 (hi h)⟩
  rintro e ⟨he,hn⟩
  refine ⟨R.touch_ground _ he,fun he' => hn ?_⟩
  obtain ⟨v,hv,hw⟩ := he
  exact R.hit_missing hx.1 hu h.full hf he' hv hw

omit [Fintype α] [Fintype β] in
theorem block_unique (hs : R.Block U F S W) (ht : R.Block U F T V)
    (hn : (W ∩ V).Nonempty) : S = T := by
  have h := Subset.antisymm (hs.conn _ ht.closed hn)
    (ht.conn _ hs.closed (inter_comm W V ▸ hn))
  rw [hs.eq,ht.eq,h]

omit [Fintype α] [Fintype β] in
theorem block_touch (hs : R.Block U F S W) (he : e ∈ S) : (R.supp e ∩ W).Nonempty :=
  (hs.eq.subset he).1

theorem probe_thin (h : R.Root U) (F : Set α) : Thin {S | Probe M U F F S} := by
  intro S hs T ht Q hq e he he' he''
  obtain ⟨W,hw⟩ := R.probe_block h hs
  obtain ⟨V,hv⟩ := R.probe_block h ht
  obtain ⟨Z,hz⟩ := R.probe_block h hq
  obtain ⟨x,hx,hx'⟩ := R.block_touch hw he
  obtain ⟨y,hy,hy'⟩ := R.block_touch hv he'
  obtain ⟨z,hz₁,hz₂⟩ := R.block_touch hz he''
  by_cases hn : x = y
  · subst y;exact Or.inl (R.block_unique hw hv ⟨x,hx',hy'⟩)
  rw [R.right_span hx hy hn] at hz₁
  rcases hz₁ with h|h
  · exact Or.inr (Or.inl (R.block_unique hw hz ⟨x,hx',h ▸ hz₂⟩))
  exact Or.inr (Or.inr (R.block_unique hv hz ⟨y,hy',mem_singleton_iff.mp h ▸ hz₂⟩))

theorem probe_peel_aux (h : R.Root U) (F : Set α) (B : Set (Set α))
    (hb : ∀ S ∈ B, ∃ W, R.Block U F S W) (hn : B.Nonempty) :
    ∃ S ∈ B, ∃ e ∈ S, ∀ T ∈ B, e ∈ T → S = T := by
  let Y := {x | ∃ S ∈ B, ∃ W, R.Block U F S W ∧ x ∈ W}
  have hy : ¬ R.VClosed M.E Y := by
    intro hc
    obtain ⟨S,hs⟩ := hn
    obtain ⟨W,hw⟩ := hb _ hs
    obtain ⟨x,hx⟩ := hw.ne
    have hl : R.Linked M.E := R.linked_of_conn Subset.rfl (by simpa using h.three.1)
    obtain ⟨e,he⟩ := (ncard_pos (Set.toFinite U)).mp (by have := h.big;omega)
    obtain ⟨v,hv⟩ := (R.supp_nonempty e).mp (R.root_single h (h.sub he))
    have ht := hl Y hc ⟨x,hw.sub hx,S,hs,W,hw,hx⟩ (R.supp_verts (h.sub he) hv)
    obtain ⟨T,_,V,ht,hv'⟩ := ht
    exact disjoint_left.mp ht.avoid (R.supp_verts he hv) hv'
  unfold VClosed at hy
  simp only [subset_def] at hy
  push Not at hy
  obtain ⟨e,he,x,hx,⟨S,hs,W,hw,hx'⟩,y,hy,hy'⟩ := hy
  have hn : x ≠ y := by
    rintro rfl
    exact hy' ⟨S,hs,W,hw,hx'⟩
  have hf : e ∉ F := fun h => hy' ⟨S,hs,W,hw,hw.closed e h x hx hx' hy⟩
  refine ⟨S,hs,e,hw.eq.symm.subset ⟨⟨x,hx,hx'⟩,hf⟩,?_⟩
  intro T ht he'
  obtain ⟨V,hv⟩ := hb _ ht
  obtain ⟨z,hz,hz'⟩ := R.block_touch hv he'
  rw [R.right_span hx hy hn] at hz
  rcases hz with ht'|ht'
  · exact R.block_unique hw hv ⟨x,hx',ht' ▸ hz'⟩
  exact (hy' ⟨T,ht,V,hv,mem_singleton_iff.mp ht' ▸ hz'⟩).elim

theorem probe_peel (h : R.Root U) (F : Set α) : Peel {S | Probe M U F F S} :=
  fun B hb hn => R.probe_peel_aux h F B (fun _ hs => R.probe_block h (hb hs)) hn

def Sparse (C : Set β) (A : β → Set α) : Prop :=
  ∀ a W, R.Wing C A a W → R.attach a W ∉ C

theorem low_iff (H : R.Pack U C A) (hl : R.Sparse C A) :
    ∃ (P : Fin 3 → Set α) (D : Set α), ∀ S,
      Low M U (R.fringe C A) P D S ↔ ∃ a ∈ C, S = R.star a := by
  let F := R.fringe C A
  let B := {S | ∃ a ∈ C, S = R.star a}
  obtain ⟨P,D,hp⟩ := select_family (R.probe_thin H.root F) (R.probe_peel H.root F) B
  refine ⟨P,D,fun S => ⟨fun h => (hp S h.1).mp h.2,?_⟩⟩
  rintro ⟨a,ha,rfl⟩
  have hs : Probe M U F F (R.star a) := by
    obtain ⟨X,hx,hu,_,hf,he⟩ := H.probe ha
    refine ⟨X,hx,hu,?_,hf,he⟩
    rintro e ⟨b,W,hw,hh⟩
    by_contra hn
    have he' := he.symm.subset (show e ∈ M.E \ X from ⟨R.hanging_ground _ _ hh,hn⟩)
    rcases R.hanging_sub H.root (H.lobe hw) (R.supp_verts hh he') with h|h
    · exact hl _ _ hw (h ▸ ha)
    exact H.exclude hw ha h
  exact ⟨hs,(hp _ hs).mpr ⟨a,ha,rfl⟩⟩

end Rep
end FM

namespace FM
open Set
variable {β : Type} [Fintype β]

theorem map_low (f : β → β) {S : Set β} (hs : S.Nonempty) :
    ∃ a ∈ S, ∃ b, ∀ x ∈ S, f x = a → x = b := by
  by_cases h : S ⊆ f '' S
  · obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb,hba⟩ := h ha
    have hi := injOn_of_ncard_image_eq (Nat.le_antisymm (ncard_image_le (s := S) (f := f))
      (ncard_le_ncard h))
    exact ⟨a,ha,b,fun x hx h => hi hx hb (h.trans hba.symm)⟩
  obtain ⟨a,ha,hf⟩ := not_subset.mp h
  exact ⟨a,ha,a,fun x hx h => (hf ⟨x,hx,h⟩).elim⟩

lemma third_color (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  revert i j
  decide

theorem color_map_aux (f : β → β) (S : Set β) :
    ∃ c : β → Fin 3, ∀ a ∈ S, f a ∈ S → f a ≠ a → c (f a) ≠ c a := by
  classical
  induction n : S.ncard using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hs
    · exact ⟨fun _ => 0,by simp⟩
    obtain ⟨a,ha,b,hb⟩ := map_low f hs
    obtain ⟨c,hc⟩ := ih _ ((ncard_sdiff_singleton_lt_of_mem ha).trans_eq n) (S \ {a}) rfl
    obtain ⟨k,hk,hk'⟩ := third_color (c (f a)) (c b)
    refine ⟨fun x => if x = a then k else c x,?_⟩
    intro x hx hx' hne
    dsimp only
    by_cases he : x = a
    · subst x;simpa [hne] using hk.symm
    by_cases h : f x = a
    · have h' := hb x hx h
      rw [if_pos h,if_neg he,h']
      exact hk'
    rw [if_neg h,if_neg he]
    exact hc x ⟨hx,he⟩ ⟨hx',h⟩ hne

theorem color_map (f : β → β) : ∃ c : β → Fin 3, ∀ a, f a ≠ a → c (f a) ≠ c a := by
  obtain ⟨c,hc⟩ := color_map_aux f univ
  exact ⟨c,fun a => hc a trivial trivial⟩

theorem color_rel (r : β → β → Prop) (hr : ∀ x y z, r x y → r x z → y = z)
    (hn : ∀ x, ¬r x x) : ∃ c : β → Fin 3, ∀ x y, r x y → c x ≠ c y := by
  classical
  let f := fun x => if h : ∃ y, r x y then h.choose else x
  obtain ⟨c,hc⟩ := color_map f
  refine ⟨c,fun x y h => ?_⟩
  have he : f x = y := by
    have ht : ∃ y, r x y := ⟨y,h⟩
    dsimp [f]
    rw [dif_pos ht]
    exact hr _ _ _ ht.choose_spec h
  rw [← he]
  exact (hc x (fun eq => hn x (show r x x by have hy := he.symm.trans eq;rw [hy] at h;exact h))).symm
end FM

namespace FM
open Matroid Set
variable {α : Type} [Fintype α]

def Tile (M : Matroid α) (U : Set α) (p : Fin 10 → Set α) (S : Set α) : Prop :=
  Low M U (p 0) (fun i => p ⟨i.val + 1,by omega⟩) (p 4) S ∨
  High M U (p 5) (p 6) (p 7) (p 8) (p 9) S

abbrev Palette := Fin 3 × Fin 3

def FromRoot (M : Matroid α) (U : Set α) (p : Palette → Fin 10 → Set α) (S : Set α) :=
  ∃ j, Tile M U (p j) S

namespace Rep
variable {β : Type} [Fintype β] {M : Matroid α} (R : Rep M β)
variable {U : Set α} {C : Set β} {A : β → Set α} {a b : β}

theorem pack_tile (H : R.Pack U C A) {d : β → β} (hd : ∀ a ∈ C, d a ∉ C ∨ d a = a)
    (hd' : ∀ a ∈ C, (∃ W, R.Zone (R.land a (A a)) W) →
      ∃ W, R.Zone (R.land a (A a)) W ∧ R.attach a W = d a) :
    ∃ p, ∀ S, Tile M U p S ↔ ∃ a ∈ C, S = R.star a := by
  classical
  let B := {a ∈ C | ∃ W, R.Wing C A a W ∧ R.attach a W ≠ d a}
  have hB : B ⊆ C := fun _ h => h.1
  have subpack : ∀ T ⊆ C, R.Pack U T A :=
    fun T ht => ⟨H.root,fun x hx => H.core x (ht hx),
      fun x hx y hy => H.apart x (ht hx) y (ht hy)⟩
  have hh : R.Dense B A d := by
    intro x hx
    obtain ⟨T,ht,ht'⟩ := hx.2
    obtain ⟨W,hw,hw'⟩ := hd' x hx.1 ⟨T,ht.2⟩
    exact ⟨⟨W,⟨hx,hw⟩,hw'⟩,T,⟨hx,ht.2⟩,ht'⟩
  have hl : R.Sparse (C \ B) A := by
    intro x W hw ha
    have ht : R.Wing C A x W := ⟨hw.1.1,hw.2⟩
    have he : R.attach x W = d x := by
      by_contra hn
      exact hw.1.2 ⟨hw.1.1,W,ht,hn⟩
    rcases hd x hw.1.1 with h|h
    · exact h (he ▸ ha.1)
    exact (R.attach_rim H.root (H.lobe ht)).2 (he.trans h)
  obtain ⟨P,D,hp⟩ := R.low_iff (subpack _ sdiff_subset) hl
  let p : Fin 10 → Set α := fun i => match i with
    | 0 => R.fringe (C \ B) A
    | 1 => P 0
    | 2 => P 1
    | 3 => P 2
    | 4 => D
    | 5 => R.inner B A
    | 6 => R.fringe B A
    | 7 => R.allBands B A
    | 8 => R.bandColor B A d Eq
    | 9 => R.bandColor B A d Ne
  refine ⟨p,fun S => ?_⟩
  unfold Tile
  have he : (fun i : Fin 3 => p ⟨i.val + 1,by omega⟩) = P := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl|rfl|rfl <;> rfl
  rw [he]
  change Low M U (R.fringe (C \ B) A) P D S ∨ High M U (R.inner B A)
    (R.fringe B A) (R.allBands B A) (R.bandColor B A d Eq) (R.bandColor B A d Ne) S ↔ _
  rw [hp,(subpack B hB).high_iff hh]
  constructor
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨x,hx.1,rfl⟩
    exact ⟨x,hB hx,rfl⟩
  rintro ⟨x,hx,rfl⟩
  by_cases h : x ∈ B
  · exact Or.inr ⟨x,h,rfl⟩
  exact Or.inl ⟨x,⟨hx,h⟩,rfl⟩

theorem fromRoot_iff (h : R.Root U) :
    ∃ p, ∀ S, FromRoot M U p S ↔ ∃ a ∈ R.verts M.E \ R.verts U, S = R.star a := by
  classical
  let V := R.verts M.E \ R.verts U
  have he : ∀ a, ∃ A, a ∈ V → R.Core U a A := by
    intro a
    by_cases ha : a ∈ V
    · obtain ⟨A,hA⟩ := R.core_exists h ha
      exact ⟨A,fun _ => hA⟩
    exact ⟨∅,fun h => (ha h).elim⟩
  choose A hA using he
  let r := fun x y => y ∈ V ∧ x ∈ R.land y (A y)
  have hr : ∀ x y z, r x y → r x z → y = z := by
    intro x y z hy hz
    by_contra hn
    exact disjoint_left.mp (R.land_disjoint h (hA y hy.1) (hA z hz.1) hn) hy.2 hz.2
  obtain ⟨c,hc⟩ := color_rel r hr (fun x hx => hx.2.1.2 (mem_singleton _))
  have ht : ∀ a, ∃ t, (∃ W, R.Zone (R.land a (A a)) W) →
      ∃ W, R.Zone (R.land a (A a)) W ∧ R.attach a W = t := by
    intro a
    by_cases ha : ∃ W, R.Zone (R.land a (A a)) W
    · obtain ⟨W,hw⟩ := ha
      exact ⟨_,fun _ => ⟨W,hw,rfl⟩⟩
    exact ⟨a,fun h => (ha h).elim⟩
  choose d hd using ht
  obtain ⟨k,hk⟩ := color_map d
  let col := fun a => (c a,k a)
  let C := fun i : Palette => {a ∈ V | col a = i}
  have htile : ∀ i, ∃ p, ∀ S, Tile M U p S ↔ ∃ a ∈ C i, S = R.star a := by
    intro i
    have hp : R.Pack U (C i) A := by
      refine ⟨h,fun a ha => hA a ha.1,?_⟩
      intro a ha b hb hh
      exact hc a b ⟨hb.1,hh⟩ (congrArg Prod.fst (ha.2.trans hb.2.symm))
    apply R.pack_tile hp (d := d) _ (fun a _ => hd a)
    intro a ha
    by_cases he : d a = a
    · exact Or.inr he
    exact Or.inl (fun ht => hk a he (congrArg Prod.snd (ht.2.trans ha.2.symm)))
  choose p hp using htile
  refine ⟨p,fun S => ?_⟩
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨a,ha,hs⟩ := (hp i S).mp hi
    exact ⟨a,ha.1,hs⟩
  rintro ⟨a,ha,rfl⟩
  exact ⟨col a,(hp _ _).mpr ⟨a,⟨ha,rfl⟩,rfl⟩⟩

end Rep
end FM

namespace FM.Rep
open Matroid Set
variable {α β : Type} {M : Matroid α} (R : Rep M β)
variable {X Y D : Set α} {V W : Set β} {a b x y : β} {v : ℕ → β} {n i : ℕ}

def Step (X : Set α) (a b : β) : Prop := ∃ e ∈ X, R.supp e = {a,b}

def ChainAlong (X : Set α) (v : ℕ → β) (n : ℕ) : Prop :=
  ∀ i, i < n → R.Step X (v i) (v (i+1))

def along (X : Set α) (v : ℕ → β) (n : ℕ) : Set α :=
  {e ∈ X | ∃ i, i < n ∧ R.supp e = {v i,v (i+1)}}

def Reach (X : Set α) (a b : β) : Prop :=
  ∃ (n : ℕ) (v : ℕ → β), v 0 = a ∧ v n = b ∧ InjOn v (Iic n) ∧ R.ChainAlong X v n

theorem reach_refl (X : Set α) (a : β) : R.Reach X a a := by
  refine ⟨0,fun _ => a,rfl,rfl,?_,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  intro i hi j hj _
  simp only [mem_Iic] at hi hj
  omega

theorem reach_prefix (hv : InjOn v (Iic n)) (hc : R.ChainAlong X v n)
    (ha : v 0 = a) (hi : i ≤ n) : R.Reach X a (v i) :=
  ⟨i,v,ha,rfl,hv.mono (Iic_subset_Iic.mpr hi),fun j hj => hc j (hj.trans_le hi)⟩

theorem reach_step (hr : R.Reach X a b) (hs : R.Step X b x) : R.Reach X a x := by
  obtain ⟨n,v,ha,rfl,hv,hc⟩ := hr
  by_cases h : x ∈ v '' Iic n
  · obtain ⟨i,hi,rfl⟩ := h
    exact R.reach_prefix hv hc ha hi
  let f := fun i => if i ≤ n then v i else x
  have hf : ∀ i ≤ n, f i = v i := fun _ hi => if_pos hi
  have he : f (n+1) = x := if_neg (by omega)
  refine ⟨n+1,f,(hf 0 (Nat.zero_le n)).trans ha,he,?_,?_⟩
  · intro i hi j hj heq
    simp only [mem_Iic] at hi hj
    by_cases hi' : i ≤ n
    · rw [hf i hi'] at heq
      by_cases hj' : j ≤ n
      · rw [hf j hj'] at heq
        exact hv hi' hj' heq
      rw [show j = n+1 by omega,he] at heq
      exact (h ⟨i,hi',heq⟩).elim
    rw [show i = n+1 by omega,he] at heq
    by_cases hj' : j ≤ n
    · rw [hf j hj'] at heq
      exact (h ⟨j,hj',heq.symm⟩).elim
    omega
  intro i hi
  rw [hf i (by omega)]
  by_cases h' : i = n
  · subst i;rw [he];exact hs
  rw [hf (i+1) (by omega)]
  exact hc i (by omega)

theorem reach_together (ht : R.Together X W) (ha : a ∈ W) (hb : b ∈ W) :
    R.Reach X a b := by
  refine ht {x | R.Reach X a x} ?_ ⟨a,ha,R.reach_refl X a⟩ hb
  intro e he x hx hr y hy
  by_cases hn : x = y
  · subst y;exact hr
  exact R.reach_step hr ⟨e,he,R.right_span hx hy hn⟩

theorem chain_closed (hc : R.ChainAlong X v n) (h : R.VClosed X V)
    (hi : i ≤ n) : v i ∈ V ↔ v 0 ∈ V := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨e,he,hs⟩ := hc i hi
    rw [← ih (by omega)]
    exact ⟨fun hv => h e he _ (by simp [hs]) hv (by simp [hs]),
      fun hv => h e he _ (by simp [hs]) hv (by simp [hs])⟩

theorem chain_together (hc : R.ChainAlong X v n) : R.Together X (v '' Iic n) := by
  rintro V h ⟨_,⟨i,hi,rfl⟩,hv⟩ _ ⟨j,hj,rfl⟩
  exact (R.chain_closed hc h hj).mpr ((R.chain_closed hc h hi).mp hv)

theorem chain_along (hc : R.ChainAlong X v n) :
    R.ChainAlong (R.along X v n) v n := by
  intro i hi
  obtain ⟨e,he,hs⟩ := hc i hi
  exact ⟨e,⟨he,i,hi,hs⟩,hs⟩

theorem verts_along (X : Set α) (v : ℕ → β) (n : ℕ) :
    R.verts (R.along X v n) ⊆ v '' Iic n := by
  rintro x ⟨e,⟨_,i,hi,hs⟩,hx⟩
  rw [hs] at hx
  rcases hx with h|h
  · exact ⟨i,hi.le,h.symm⟩
  exact ⟨i+1,hi,(mem_singleton_iff.mp h).symm⟩

structure CircuitOrder (X : Set α) (v : ℕ → β) (n : ℕ) : Prop where
  pos : 0 < n
  inj : InjOn v (Iic n)
  chain : R.ChainAlong X v n
  wrap : R.Step X (v 0) (v n)
  cover : R.verts X = v '' Iic n
  edges : ∀ e ∈ X, R.supp e = {v 0,v n} ∨ ∃ i, i < n ∧ R.supp e = {v i,v (i+1)}

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {X Y D : Set α} {V W : Set β} {a b : β} {e : α}

theorem grounded_inside (hx : X ⊆ M.E) (hc : R.VClosed X V)
    (ha : a ∈ V) (hg : a ∈ R.grounds X) : a ∈ R.grounds (R.inside X V) := by
  let A := R.inside X V
  let B := X \ A
  have hA : A ⊆ M.E := (R.inside_sub X V).trans hx
  have hB : B ⊆ M.E := sdiff_subset.trans hx
  have hp : rk M X = rk M A + rk M B := (R.part_inside hx hc).2
  have ha' := R.N.subset_closure _ (R.vert_ground V)
  have ht : insert (Sum.inr a) (Sum.inl '' A) ⊆ R.N.closure (Sum.inr '' V) :=
    insert_subset (ha' (mem_image_of_mem _ ha))
      ((R.covered hA).trans (R.N.closure_mono (image_mono (R.verts_inside X V))))
  have hr : rk R.N (Sum.inr '' V ∪ Sum.inr '' R.verts B) =
      rk R.N (Sum.inr '' V) + rk R.N (Sum.inr '' R.verts B) := by
    have hd : Disjoint V (R.verts B) := disjoint_sdiff_right.mono_right (R.verts_other hc)
    rw [← image_union,R.rk_right,R.rk_right,R.rk_right,ncard_union_eq hd]
  have hh := rk_add_of_covered (R.vert_ground _) (R.vert_ground _) ht (R.covered hB) hr
  rw [insert_union,← image_union,show A ∪ B = X from union_sdiff_cancel (R.inside_sub _ _),
      rk_insert_of_mem (show Sum.inr a ∈ R.N.closure (Sum.inl '' X) from hg),R.rk_left,
      R.rk_left B,hp] at hh
  by_contra hn
  rw [rk_insert (show Sum.inr a ∈ R.N.E \ R.N.closure (Sum.inl '' A) from
      ⟨R.right_ground _,hn⟩), R.rk_left] at hh
  omega

theorem minimal_full (hx : X ⊆ M.E) (hn : ¬ R.Bal X)
    (hm : ∀ Y ⊆ X, ¬ R.Bal Y → X ⊆ Y) : R.Full X := by
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hn
  have hc := R.closed_grounds hx
  have hg := R.grounded_inside hx hc ha ha
  have hh := hm _ (R.inside_sub _ _) (nonempty_iff_ne_empty.mp ⟨a,hg⟩)
  exact (R.verts_mono hh).trans (R.verts_inside _ _)

theorem together_of_bal (hx : X ⊆ M.E) (hb : R.Bal X) (hv : R.verts X ⊆ V)
    (ht : V.ncard ≤ rk M X + 1) : R.Together X V := by
  rintro W hc ⟨a,ha,ha'⟩ b hb'
  by_contra hn
  have hA := R.rk_le_bal ((R.inside_sub X W).trans hx) (R.bal_mono (R.inside_sub X W) hb)
    (subset_inter ((R.verts_mono (R.inside_sub X W)).trans hv) (R.verts_inside X W))
    ⟨a,ha,ha'⟩
  have hB := R.rk_le_bal (sdiff_subset.trans hx) (R.bal_mono sdiff_subset hb)
    ((R.verts_other hc).trans (sdiff_subset_sdiff_left hv)) ⟨b,hb',hn⟩
  have hC := (R.part_inside hx hc).2
  have hD := ncard_sdiff_add_ncard_of_subset (inter_subset_left : V ∩ W ⊆ V)
  rw [show V \ (V ∩ W) = V \ W by grind] at hD
  omega

theorem minimal_order (hx : X ⊆ M.E) (hn : ¬ R.Bal X)
    (hm : ∀ Y ⊆ X, ¬ R.Bal Y → X ⊆ Y) (he : e ∈ X) (hs : R.supp e = {a,b}) (hne : a ≠ b) :
    ∃ n v, R.CircuitOrder X v n := by
  let D := X \ {e}
  have hd : D ⊆ X := sdiff_subset
  have hb : R.Bal D := by
    by_contra h
    exact (hm _ hd h he).2 (mem_singleton e)
  have hr := (R.full_iff_rk hx).mp (R.minimal_full hx hn hm)
  have hl := rk_insert_le M D e
  rw [show insert e D = X from insert_sdiff_singleton.trans (insert_eq_of_mem he)] at hl
  have ht := R.together_of_bal (hd.trans hx) hb (R.verts_mono hd) (hr.symm.le.trans hl)
  have hv₀ := R.supp_verts he (show a ∈ R.supp e by simp [hs])
  have hv₁ := R.supp_verts he (show b ∈ R.supp e by simp [hs])
  obtain ⟨n,v,h₀,h₁,hv,hc⟩ := R.reach_together ht hv₀ hv₁
  have hp : 0 < n := Nat.pos_of_ne_zero (by rintro rfl;exact hne (h₀.symm.trans h₁))
  let P := R.along D v n
  have hpd : P ⊆ D := fun _ h => h.1
  have hPX : insert e P ⊆ X := insert_subset he (hpd.trans hd)
  have hne' : (v '' Iic n).Nonempty := ⟨v 0,mem_image_of_mem v (mem_Iic.mpr (Nat.zero_le _))⟩
  have heq : R.supp e = {v 0,v n} := by rw [h₀,h₁,hs]
  have hs' : R.verts (insert e P) ⊆ v '' Iic n := by
    rw [← singleton_union,verts_union,verts_singleton,heq]
    exact union_subset (insert_subset (mem_image_of_mem _ (Nat.zero_le _ : 0 ∈ Iic n))
      (singleton_subset_iff.mpr (mem_image_of_mem _ (le_refl n : n ∈ Iic n)))) (R.verts_along _ _ _)
  have hp' : ¬ R.Bal (insert e P) := by
    intro h
    have hlow := R.together_rk (R.chain_together (R.chain_along hc)) ((hpd.trans hd).trans hx) hne'
    change (v '' Iic n).ncard ≤ rk M P + 1 at hlow
    have hhigh := R.rk_le_bal (hPX.trans hx) h hs' hne'
    have hh := rk_submod M D (insert e P)
    rw [show D ∩ insert e P = P by
          have h : e ∉ D := fun he => he.2 (mem_singleton _)
          grind, show D ∪ insert e P = X by rw [union_insert,union_eq_self_of_subset_right hpd]
                                            exact insert_sdiff_singleton.trans (insert_eq_of_mem he)] at hh
    have hmid := R.rk_le_bal (hd.trans hx) hb (R.verts_mono hd) ⟨a,hv₀⟩
    omega
  have he' := hm _ hPX hp'
  have hcov : R.verts X = v '' Iic n := by
    have hj := R.together_rk (R.chain_together (R.chain_along hc)) ((hpd.trans hd).trans hx) hne'
    change (v '' Iic n).ncard ≤ rk M P + 1 at hj
    have hl' := R.rk_le_bal (hd.trans hx) hb (R.verts_mono hd) ⟨a,hv₀⟩
    have hm' := rk_mono M hpd
    exact eq_of_subset_of_ncard_le ((R.verts_mono he').trans hs') (by omega)
  refine ⟨n,v,hp,hv,fun i hi => ?_,⟨e,he,heq⟩,hcov,?_⟩
  · obtain ⟨f,hf,hf'⟩ := hc i hi
    exact ⟨f,hd hf,hf'⟩
  intro f hf
  rcases he' hf with rfl|h
  · exact Or.inl heq
  exact Or.inr h.2

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {X Y D : Set α} {V W : Set β} {a b : β} {e : α}

theorem short_of_loop (h : R.Root M.E) (he : e ∈ M.E) (hf : R.Full {e}) :
    ∃ X, R.Root X ∧ (R.verts X).ncard ≤ 2 := by
  have hs := singleton_subset_iff.mpr he
  have hn : (M.E \ {e}).Nonempty := by
    by_contra hl
    have ht := h.big.trans (ncard_le_ncard (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hl)))
    rw [ncard_singleton] at ht
    omega
  have hd : (R.verts {e} ∩ R.verts (M.E \ {e})).Nonempty := by
    by_contra hh
    have hp := R.rk_disjoint hs sdiff_subset
      (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hh))
    rw [union_sdiff_cancel hs] at hp
    have ht := h.three.1 _ hs (singleton_nonempty _) hn
    have hu := sep_add M hs
    omega
  obtain ⟨x,hx,f,hf',hx'⟩ := hd
  have hl := R.linked_union (R.linked_singleton e) (R.linked_singleton f)
    ⟨x,hx,R.supp_verts (mem_singleton _) hx'⟩
  have hg := union_subset hs (singleton_subset_iff.mpr hf'.1)
  have hfull : R.Full ({e} ∪ {f}) :=
    hl _ (R.closed_grounds hg)
      ⟨x,R.verts_mono subset_union_left hx,R.grounds_mono subset_union_left (hf hx)⟩
  have hc : ({e} ∪ {f} : Set α).ncard = 2 := by
    rw [singleton_union,ncard_pair (Ne.symm (show f ≠ e from hf'.2))]
  exact ⟨_,⟨h.three,hg,hc.ge,hfull⟩,
    ((R.full_iff_rk hg).mp hfull).symm.le.trans ((rk_le_card _ _).trans_eq hc)⟩

theorem first_root (h : R.Root M.E) :
    (∃ X, R.Root X ∧ (R.verts X).ncard ≤ 2) ∨
    ∃ X n v, R.Root X ∧ R.CircuitOrder X v n := by
  obtain ⟨e,he⟩ := (ncard_pos (Set.toFinite _)).mp (show 0 < M.E.ncard from
    lt_of_lt_of_le (by decide) h.big)
  obtain ⟨x,hx⟩ := (R.supp_nonempty _).mp (R.root_single h he)
  have hn : ¬ R.Bal M.E := nonempty_iff_ne_empty.mp ⟨x,h.full (R.supp_verts he hx)⟩
  let Z := {X | X ⊆ M.E ∧ ¬ R.Bal X}
  obtain ⟨X,⟨hs,hu⟩,hm⟩ := (Set.toFinite Z).exists_minimal
    (show Z.Nonempty from ⟨M.E,Subset.rfl,hn⟩)
  have hmin : ∀ Y ⊆ X, ¬ R.Bal Y → X ⊆ Y :=
    fun _ hy ht => hm ⟨hy.trans hs,ht⟩ hy
  have hf := R.minimal_full hs hu hmin
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr hu
  obtain ⟨g,hg,hga⟩ := R.grounds_verts hs ha
  by_cases hl : R.Full {g}
  · exact Or.inl (R.short_of_loop h (hs hg) hl)
  have hs' := singleton_subset_iff.mpr (hs hg)
  have ht := R.rk_le_verts hs'
  have hr := (R.full_iff_rk hs').not.mp hl
  rw [rk_indep.mp (R.root_single h (hs hg)),ncard_singleton,verts_singleton] at ht hr
  obtain ⟨w,hw,y,hy,hneq⟩ := (one_lt_ncard (Set.toFinite (R.supp g))).mp (by omega)
  obtain ⟨n,v,hv⟩ := R.minimal_order hs hu hmin hg (R.right_span hw hy hneq) hneq
  have hh := ncard_le_ncard (R.supp_verts hg)
  rw [← (R.full_iff_rk hs).mp hf] at hh
  have hh' := rk_le_card M X
  exact Or.inr ⟨X,n,v,⟨h.three,hs,by omega,hf⟩,hv⟩

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {C X Y D : Set α} {v : ℕ → β} {n l r i j k : ℕ}

structure Extremes (v : ℕ → β) (n l r : ℕ) : Prop where
  left : ∃ X, R.Root X ∧ ∀ i < l, v i ∉ R.verts X
  right : ∃ X, R.Root X ∧ ∀ i ≤ n, r < i → v i ∉ R.verts X
  low : ∀ X, R.Root X → ∀ i ≤ n, (∀ k < i, v k ∉ R.verts X) → i ≤ l
  high : ∀ X, R.Root X → ∀ j ≤ n, (∀ k ≤ n, j < k → v k ∉ R.verts X) → r ≤ j

omit [Fintype α] [Fintype β] in
theorem extremes_exists (h : R.Root C) (v : ℕ → β) (n : ℕ) :
    ∃ l r, R.Extremes v n l r := by
  let A := {i ∈ Iic n | ∃ X, R.Root X ∧ ∀ k < i, v k ∉ R.verts X}
  let B := {j ∈ Iic n | ∃ X, R.Root X ∧ ∀ k ≤ n, j < k → v k ∉ R.verts X}
  have ha : A.Finite := (finite_Iic n).subset (sep_subset _ _)
  have hb : B.Finite := (finite_Iic n).subset (sep_subset _ _)
  obtain ⟨l,hl,h₁⟩ := ha.exists_maximal
    ⟨0,Nat.zero_le _,C,h,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨r,hr,h₂⟩ := hb.exists_minimal ⟨n,mem_Iic.mpr le_rfl,C,h,fun _ hi hj => (not_lt.mpr hi hj).elim⟩
  refine ⟨l,r,hl.2,hr.2,?_,?_⟩
  · intro X hx i hi hh
    exact (le_total i l).elim id (h₁ (show i ∈ A from ⟨hi,X,hx,hh⟩))
  intro X hx j hj hh
  exact (le_total r j).elim id (h₂ (show j ∈ B from ⟨hj,X,hx,hh⟩))

structure Bridge (v : ℕ → β) (n i j : ℕ) (D : Set α) : Prop where
  sub : D ⊆ M.E
  linked : R.Linked D
  start : v i ∈ R.verts D
  stop : v j ∈ R.verts D
  ends : ∀ k ≤ n, v k ∈ R.verts D → k = i ∨ k = j

def Jump (v : ℕ → β) (n l r : ℕ) (p : ℕ × ℕ) : Prop :=
  p.1 + 1 < p.2 ∧ p.2 ≤ n ∧ (l < p.1 ∨ p.2 < r) ∧ ∃ D, R.Bridge v n p.1 p.2 D

omit [Fintype α] [Fintype β] in
theorem cycle_inj (hc : R.CircuitOrder C v n) (hi : i ≤ n) (hj : j ≤ n) :
    v i = v j ↔ i = j := ⟨fun he => hc.inj hi hj he,congrArg v⟩

omit [Fintype α] [Fintype β] in
theorem mem_arc (hc : R.CircuitOrder C v n) (hj : j ≤ n) (hk : k ≤ n) :
    v k ∈ v '' Ioo i j ↔ i < k ∧ k < j := by
  refine ⟨?_,fun h => mem_image_of_mem v h⟩
  rintro ⟨t,ht,he⟩
  rwa [hc.inj (ht.2.le.trans hj) hk he] at ht

omit [Fintype α] [Fintype β] in
theorem edge_inside_arc (hc : R.CircuitOrder C v n) (hj : j ≤ n)
    {e : α} (he : e ∈ C) (ht : e ∈ R.touch (v '' Ioo i j)) :
    R.supp e ⊆ insert (v i) (insert (v j) (v '' Ioo i j)) := by
  obtain ⟨_,hx,k,hk,rfl⟩ := ht
  obtain ⟨hk₁,hk₂⟩ := hk
  have hmid : ∀ t, i ≤ t → t ≤ j → v t ∈ insert (v i) (insert (v j) (v '' Ioo i j)) := by
    intro t ht ht'
    rcases ht.eq_or_lt with h|h
    · exact Or.inl (congrArg v h.symm)
    rcases ht'.eq_or_lt with h'|h'
    · exact Or.inr (Or.inl (congrArg v h'))
    exact Or.inr (Or.inr (mem_image_of_mem v ⟨h,h'⟩))
  rcases hc.edges e he with h|⟨t,ht,h⟩
  · rw [h,mem_insert_iff,mem_singleton_iff,R.cycle_inj hc (hk₂.le.trans hj) (Nat.zero_le n),
      R.cycle_inj hc (hk₂.le.trans hj) le_rfl] at hx
    omega
  rw [h,mem_insert_iff,mem_singleton_iff,R.cycle_inj hc (hk₂.le.trans hj) ht.le,
    R.cycle_inj hc (hk₂.le.trans hj) ht] at hx
  rw [h]
  exact insert_subset (hmid _ (by omega) (by omega))
    (singleton_subset_iff.mpr (hmid _ (by omega) (by omega)))

omit [Fintype α] [Fintype β] in
theorem bridge_avoid (hd : R.Bridge v n i j D) (hj : j ≤ n) :
    Disjoint (R.verts D) (v '' Ioo i j) := by
  rw [disjoint_left]
  rintro _ hh ⟨t,⟨ht,ht'⟩,rfl⟩
  have := hd.ends t (ht'.le.trans hj) hh
  omega

omit [Fintype α] [Fintype β] in
theorem root_range (h : R.Extremes v n l r) (hx : R.Root X) (hi : i ≤ n) (hj : j ≤ n)
    (hs : ∀ k ≤ n, v k ∈ R.verts X → i ≤ k ∧ k ≤ j) : i ≤ l ∧ r ≤ j :=
  ⟨h.low X hx i hi (fun k hk hv => hk.not_ge (hs k (hk.le.trans hi) hv).1),
   h.high X hx j hj (fun k hk hk' hv => hk'.not_ge (hs k hk hv).2)⟩

theorem arc_defect (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hr : R.Extremes v n l r) (hi : i < j) (hj : j ≤ n) (hout : l < i ∨ j < r)
    (hd : R.Bridge v n i j D) (hx : X ⊆ M.E) (hdx : D ⊆ X)
    (hh : R.verts X ⊆ R.verts D ∪ v '' Ioo i j) :
    rk M X < (R.verts D).ncard + (v '' Ioo i j).ncard := by
  have hcard := ncard_le_ncard (show {v i,v j} ⊆ R.verts X from
    insert_subset (R.verts_mono hdx hd.start) (singleton_subset_iff.mpr (R.verts_mono hdx hd.stop)))
  rw [ncard_pair (mt (R.cycle_inj hc (hi.le.trans hj) hj).mp hi.ne)] at hcard
  have hu := (ncard_le_ncard hh).trans (ncard_union_le _ _)
  have hl := R.rk_le_verts hx
  by_contra! hge
  have hf : R.Full X := (R.full_iff_rk hx).mpr (by omega)
  have hb := rk_le_card M X
  have hrg := R.root_range hr (show R.Root X from ⟨h.three,hx,by omega,hf⟩)
    (hi.le.trans hj) hj
  have ht : i ≤ l ∧ r ≤ j := by
    apply hrg
    intro k hk hv
    rcases hh hv with hk'|hk'
    · have := hd.ends k hk hk'
      omega
    rw [R.mem_arc hc hj hk] at hk'
    omega
  omega

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {C X Y D : Set α} {v : ℕ → β} {n l r i j k : ℕ}

omit [Fintype α] [Fintype β] in
theorem full_add_linked (hx : X ⊆ M.E) (hd : D ⊆ M.E) (hf : R.Full X)
    (hl : R.Linked D) (ht : (R.verts X ∩ R.verts D).Nonempty) : R.Full (X ∪ D) := by
  obtain ⟨a,ha,ha'⟩ := ht
  have hi := hf.trans (R.grounds_mono (subset_union_left (t := D)))
  unfold Full
  rw [verts_union]
  exact union_subset hi (hl _ (R.closed_mono (R.closed_grounds (union_subset hx hd))
    subset_union_right) ⟨a,ha',hi ha⟩)

omit [Fintype α] [Fintype β] in
theorem verts_trim (X : Set α) (W : Set β) :
    R.verts (X \ R.touch W) ⊆ R.verts X \ W := by
  rintro x ⟨e,⟨he,hn⟩,hx⟩
  exact ⟨⟨e,he,hx⟩,fun h => hn ⟨x,hx,h⟩⟩

theorem reroute_rank {W : Set β} (hx : X ⊆ M.E) (hd : D ⊆ M.E)
    (hf : R.Full (X ∪ D)) (hw : W ⊆ R.verts X)
    (hs : Disjoint (R.verts D) W) (hr : rk M ((X ∩ R.touch W) ∪ D) ≤ rk M D + W.ncard) :
    R.Full ((X \ R.touch W) ∪ D) ∧
      R.verts ((X \ R.touch W) ∪ D) = R.verts (X ∪ D) \ W := by
  let A := (X \ R.touch W) ∪ D
  let B := (X ∩ R.touch W) ∪ D
  have hA : A ⊆ M.E := union_subset (sdiff_subset.trans hx) hd
  have ht : R.verts A ⊆ R.verts (X ∪ D) \ W := by
    unfold A
    rw [verts_union,verts_union]
    exact union_subset ((R.verts_trim X W).trans (sdiff_subset_sdiff_left subset_union_left))
      (subset_sdiff.mpr ⟨subset_union_right,hs⟩)
  have hu : A ∪ B = X ∪ D := by unfold A B;grind
  have hl := rk_submod M A B
  rw [hu,(R.full_iff_rk (union_subset hx hd)).mp hf] at hl
  have hm := rk_mono M (show D ⊆ A ∩ B from subset_inter subset_union_right subset_union_right)
  have hc := ncard_sdiff_add_ncard_of_subset (hw.trans (R.verts_mono (subset_union_left (t := D))))
  change rk M B ≤ _ at hr
  have ha := R.rk_le_verts hA
  have hv := ncard_le_ncard ht
  exact ⟨(R.full_iff_rk hA).mpr (by omega),eq_of_subset_of_ncard_le ht (by change _ ≤ (R.verts A).ncard;omega)⟩

theorem reroute (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hr : R.Extremes v n l r) (hi : i < j) (hj : j ≤ n) (hout : l < i ∨ j < r)
    (hd : R.Bridge v n i j D) (hx : X ⊆ M.E) (hf : R.Full X)
    (hw : v '' Icc i j ⊆ R.verts X) (he : X ∩ R.touch (v '' Ioo i j) ⊆ C) :
    R.Full ((X \ R.touch (v '' Ioo i j)) ∪ D) ∧
    R.verts ((X \ R.touch (v '' Ioo i j)) ∪ D) = R.verts (X ∪ D) \ v '' Ioo i j := by
  have hfull := R.full_add_linked hx hd.sub hf hd.linked
    ⟨_,hw (mem_image_of_mem _ (left_mem_Icc.mpr hi.le)),hd.start⟩
  apply R.reroute_rank hx hd.sub hfull ((image_mono Ioo_subset_Icc_self).trans hw)
    (R.bridge_avoid hd hj)
  have hh := R.arc_defect h hc hr hi hj hout hd
    (union_subset (inter_subset_left.trans hx : X ∩ R.touch (v '' Ioo i j) ⊆ M.E)
      hd.sub) subset_union_right
  have hl := R.together_rk (show R.Together D (R.verts D) from hd.linked)
    hd.sub ⟨_,hd.start⟩
  have ht : R.verts ((X ∩ R.touch (v '' Ioo i j)) ∪ D) ⊆ R.verts D ∪ v '' Ioo i j := by
    rw [verts_union]
    refine union_subset ?_ subset_union_left
    rintro x ⟨e,he',hx'⟩
    rcases R.edge_inside_arc hc hj (he he') he'.2 hx' with h|h|h
    · exact Or.inl (h.symm ▸ hd.start)
    · exact Or.inl (h.symm ▸ hd.stop)
    exact Or.inr h
  have := hh ht
  omega

variable {B : Set (ℕ × ℕ)} {p q : ℕ × ℕ}
structure Rerouted (C : Set α) (v : ℕ → β) (n : ℕ) (B : Set (ℕ × ℕ)) (X : Set α) : Prop where
  sub : X ⊆ M.E
  full : R.Full X
  cover : ∀ k ≤ n, v k ∈ R.verts X ↔ ∀ q ∈ B, k ∉ Ioo q.1 q.2
  edges : ∀ k ≤ n, (∀ q ∈ B, k ∉ Icc q.1 q.2) → ∀ e ∈ X, v k ∈ R.supp e → e ∈ C

theorem rerouted_step (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hr : R.Extremes v n l r) (hp : R.Jump v n l r p)
    (hdis : ∀ k ∈ Icc p.1 p.2, ∀ q ∈ B, k ∉ Icc q.1 q.2)
    (hx : R.Rerouted C v n B X) : ∃ Y, R.Rerouted C v n (insert p B) Y := by
  obtain ⟨hi,hj,hout,D,hd⟩ := hp
  have hlt : p.1 < p.2 := by omega
  have hw : v '' Icc p.1 p.2 ⊆ R.verts X := by
    rintro _ ⟨k,hk,rfl⟩
    exact (hx.cover k (hk.2.trans hj)).mpr
      (fun q hq h => hdis k hk q hq (Ioo_subset_Icc_self h))
  have he : X ∩ R.touch (v '' Ioo p.1 p.2) ⊆ C := by
    rintro e ⟨he,_,hx',k,hk,rfl⟩
    exact hx.edges k (hk.2.le.trans hj) (hdis k (Ioo_subset_Icc_self hk)) e he hx'
  obtain ⟨hf,hv⟩ := R.reroute h hc hr hlt hj hout hd hx.sub hx.full hw he
  refine ⟨_,union_subset (sdiff_subset.trans hx.sub) hd.sub,hf,?_,?_⟩
  · intro k hk
    rw [hv,verts_union,mem_sdiff,mem_union,R.mem_arc hc hj hk,hx.cover k hk]
    constructor
    · rintro ⟨h₁,h₂⟩ q (rfl|hq)
      · exact h₂
      rcases h₁ with h₁|h₁
      · exact h₁ q hq
      have hh : k ∈ Icc p.1 p.2 := by
        obtain h|h := hd.ends k hk h₁
        · rw [h];exact left_mem_Icc.mpr hlt.le
        rw [h];exact right_mem_Icc.mpr hlt.le
      exact fun hh' => hdis k hh q hq (Ioo_subset_Icc_self hh')
    exact fun hh => ⟨Or.inl (fun q hq => hh q (Or.inr hq)),hh p (mem_insert _ _)⟩
  rintro k hk hh e (he'|he') hke
  · exact hx.edges k hk (fun q hq => hh q (Or.inr hq)) e he'.1 hke
  have hn := hh p (mem_insert _ _)
  obtain h|h := hd.ends k hk (R.supp_verts he' hke)
  · rw [h] at hn;exact (hn (left_mem_Icc.mpr hlt.le)).elim
  rw [h] at hn;exact (hn (right_mem_Icc.mpr hlt.le)).elim

theorem rerouted_exists (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hr : R.Extremes v n l r) (hb : B.Finite) (hs : ∀ p ∈ B, R.Jump v n l r p)
    (hd : B.PairwiseDisjoint (fun q => Icc q.1 q.2)) : ∃ X, R.Rerouted C v n B X := by
  induction B, hb using Set.Finite.induction_on with
  | empty =>
    refine ⟨C,h.sub,h.full,fun k hk => ?_,fun _ _ _ _ he _ => he⟩
    exact iff_of_true (hc.cover.symm.subset (mem_image_of_mem _ hk)) (by simp)
  | @insert p B hp hb ih =>
    obtain ⟨X,hx⟩ := ih (fun q hq => hs q (Or.inr hq)) (fun _ hi _ hj hn => hd (Or.inr hi) (Or.inr hj) hn)
    apply R.rerouted_step h hc hr (hs p (mem_insert _ _)) _ hx
    intro k hk q hq
    exact disjoint_left.mp (hd (mem_insert p B) (mem_insert_of_mem _ hq)
      (by rintro rfl;exact hp hq)) hk

theorem bypass (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hr : R.Extremes v n l r) (hb : B.Finite) (hs : ∀ p ∈ B, R.Jump v n l r p)
    (hd : B.PairwiseDisjoint (fun q => Icc q.1 q.2)) :
    ∃ X, R.Root X ∧ ∀ k ≤ n, v k ∈ R.verts X → ∀ p ∈ B, k ∉ Ioo p.1 p.2 := by
  obtain ⟨X,hx⟩ := R.rerouted_exists h hc hr hb hs hd
  have h₀ : v 0 ∈ R.verts X := (hx.cover 0 (Nat.zero_le _)).mpr (by simp)
  have hn : v n ∈ R.verts X := (hx.cover n le_rfl).mpr
    (fun q hq hk => hk.2.not_ge (hs q hq).2.1)
  have hv := ncard_le_ncard (insert_subset h₀ (singleton_subset_iff.mpr hn))
  rw [ncard_pair (mt (R.cycle_inj hc (Nat.zero_le n) le_rfl).mp hc.pos.ne),
      ← (R.full_iff_rk hx.sub).mp hx.full] at hv
  exact ⟨X,⟨h.three,hx.sub,hv.trans (rk_le_card M X),hx.full⟩,
    fun k hk => (hx.cover k hk).mp⟩

end FM.Rep

namespace FM
open Set

abbrev Arc := ℕ × ℕ
def Skips (J : Set Arc) (k : ℕ) : Prop := ∃ p ∈ J, k ∈ Ioo p.1 p.2

def PrivateIndex (B : Set Arc) (t : Arc → ℕ) : Prop :=
  (∀ p ∈ B, t p ∈ Ioo p.1 p.2) ∧
  ∀ p ∈ B, ∀ q ∈ B, t p ∈ Ioo q.1 q.2 → p = q

variable {J B : Set Arc} {t : Arc → ℕ}

theorem arc_min_cover (hj : J.Finite) :
    ∃ B ⊆ J, (∀ k, Skips J k → Skips B k) ∧ ∃ t, PrivateIndex B t := by
  classical
  let Z := {B | B ⊆ J ∧ ∀ k, Skips J k → Skips B k}
  have hz : Z.Finite := hj.powerset.subset (fun _ h => h.1)
  obtain ⟨B,⟨hs,hk⟩,hm⟩ := hz.exists_minimal ⟨J,Subset.rfl,fun _ h => h⟩
  have ht : ∀ p, ∃ k, p ∈ B → k ∈ Ioo p.1 p.2 ∧ ∀ q ∈ B, k ∈ Ioo q.1 q.2 → p = q := by
    intro p
    by_cases hp : p ∈ B
    · have hn : ¬ ∀ k, Skips J k → Skips (B \ {p}) k := by
        intro h
        have hh := hm (show B \ {p} ∈ Z from ⟨sdiff_subset.trans hs,h⟩) sdiff_subset
        exact (hh hp).2 (mem_singleton p)
      push Not at hn
      obtain ⟨k,h₁,h₂⟩ := hn
      have he : ∀ q ∈ B, k ∈ Ioo q.1 q.2 → p = q := by
        intro q hq hi
        by_contra hh
        exact h₂ ⟨q,⟨hq,Ne.symm hh⟩,hi⟩
      obtain ⟨q,hq,hi⟩ := hk k h₁
      exact ⟨k,fun _ => ⟨(he q hq hi).symm ▸ hi,he⟩⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose t ht using ht
  exact ⟨B,hs,hk,t,fun p hp => (ht p hp).1,fun p hp => (ht p hp).2⟩

def relColor (k x : ℕ) : Fin 3 := if x < k then 0 else if x = k then 1 else 2

theorem depth_inj (ht : PrivateIndex B t) (k : ℕ) :
    InjOn (fun p => relColor k (t p)) {p ∈ B | k ∈ Icc p.1 p.2} := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ he
  by_contra hn
  have h₁ := ht.1 p hp
  have h₂ := ht.1 q hq
  have h₃ := mt (ht.2 p hp q hq) hn
  have h₄ := mt (ht.2 q hq p hp) (Ne.symm hn)
  simp only [mem_Ioo,mem_Icc] at h₁ h₂ h₃ h₄ hp' hq'
  dsimp only [relColor] at he
  split_ifs at he <;> omega

theorem unused_color (hb : B.Finite) (ht : PrivateIndex B t) (k : ℕ) (c : Arc → Fin 4) :
    ∃ i : Fin 4, ∀ q ∈ B, k ∈ Icc q.1 q.2 → i ≠ c q := by
  let T := {p ∈ B | k ∈ Icc p.1 p.2}
  have hf : T.Finite := hb.subset (sep_subset _ _)
  have hh : (c '' T).ncard ≤ 3 := by
    apply (ncard_image_le hf).trans
    rw [← (depth_inj ht k).ncard_image]
    simpa [T] using ncard_le_ncard (subset_univ ((fun p => relColor k (t p)) '' T))
  have hn : ¬ (univ : Set (Fin 4)) ⊆ c '' T := by
    intro hs
    have h := (ncard_le_ncard hs).trans hh
    simp at h
  obtain ⟨i,_,hi⟩ := not_subset.mp hn
  exact ⟨i,fun q hq hk he => hi ⟨q,⟨hq,hk⟩,he.symm⟩⟩

theorem color_intervals (hb : B.Finite) (ht : PrivateIndex B t) :
    ∃ c : Arc → Fin 4, ∀ p ∈ B, ∀ q ∈ B, c p = c q → p = q ∨ Disjoint (Icc p.1 p.2) (Icc q.1 q.2) := by
  classical
  induction n : B.ncard using Nat.strong_induction_on generalizing B with
  | h n ih =>
    rcases B.eq_empty_or_nonempty with h|hn
    · exact ⟨fun _ => 0,by simp [h]⟩
    obtain ⟨p,hp,hm⟩ := hb.exists_minimalFor Prod.snd B hn
    have hmin : ∀ q ∈ B, p.2 ≤ q.2 := fun q hq => (le_total p.2 q.2).elim id (hm hq)
    let A := B \ {p}
    have ha : A.Finite := hb.sdiff
    have ht' : PrivateIndex A t := ⟨fun q hq => ht.1 q hq.1,fun q hq r hr => ht.2 q hq.1 r hr.1⟩
    obtain ⟨c,hc⟩ := ih _ ((ncard_sdiff_singleton_lt_of_mem hp hb).trans_eq n) ha ht' rfl
    obtain ⟨i,hi⟩ := unused_color ha ht' p.2 c
    have hdis : ∀ q ∈ A, i = c q → Disjoint (Icc p.1 p.2) (Icc q.1 q.2) := by
      intro q hq he
      rw [disjoint_left]
      exact fun k hk hk' => hi q hq ⟨hk'.1.trans hk.2,hmin q hq.1⟩ he
    refine ⟨fun x => if x = p then i else c x,?_⟩
    intro q hq r hr he
    dsimp only at he
    split_ifs at he with hq' hr' hr'
    · exact Or.inl (hq'.trans hr'.symm)
    · subst q;exact Or.inr (hdis r ⟨hr,hr'⟩ he)
    · subst r;exact Or.inr (hdis q ⟨hq,hq'⟩ he.symm).symm
    exact hc q ⟨hq,hq'⟩ r ⟨hr,hr'⟩ he

theorem interval_cover (hj : J.Finite) :
    ∃ B : Fin 4 → Set Arc, (∀ i, B i ⊆ J ∧ (B i).PairwiseDisjoint (fun p => Icc p.1 p.2)) ∧
      ∀ k, Skips J k → ∃ i, Skips (B i) k := by
  obtain ⟨A,ha,hk,t,ht⟩ := arc_min_cover hj
  obtain ⟨c,hc⟩ := color_intervals (hj.subset ha) ht
  refine ⟨fun i => {p ∈ A | c p = i},fun i => ⟨fun _ h => ha h.1,?_⟩,?_⟩
  · intro p hp q hq hn
    exact (hc p hp.1 q hq.1 (hp.2.trans hq.2.symm)).resolve_left hn
  intro k h
  obtain ⟨p,hp,ht⟩ := hk k h
  exact ⟨c p,p,⟨hp,rfl⟩,ht⟩

end FM

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {C X Y D : Set α} {v : ℕ → β} {n l r i j k : ℕ} {W Z : Set β} {a b x y : β}

omit [Fintype α] [Fintype β] in
theorem zone_cross {Xβ : Set β} (hz : R.Region Z) (hw : R.Zone (Z \ W) Xβ)
    (hne : (Z ∩ W).Nonempty) : (R.rim Xβ ∩ (Z ∩ W)).Nonempty := by
  have hn : ¬ R.VClosed (R.inside M.E Z) Xβ := by
    intro h
    obtain ⟨x,hx⟩ := hw.ne
    have hs := hz Xβ h ⟨x,(hw.sub hx).1,hx⟩
    obtain ⟨b,hb,hb'⟩ := hne
    exact (hw.sub (hs hb)).2 hb'
  unfold VClosed at hn
  simp only [subset_def] at hn
  push Not at hn
  obtain ⟨e,he,u,hu,hu',t,ht,ht'⟩ := hn
  have hh : t ∈ R.rim Xβ := ⟨⟨e,⟨u,hu,hu'⟩,ht⟩,ht'⟩
  exact ⟨t,hh,he.2 ht,by
    by_contra h
    exact (R.rim_mono_of_closed hw.sub hw.closed hh).2 ⟨he.2 ht,h⟩⟩

omit [Fintype β] in
theorem rim_link (h : R.Root C) (hw : R.Region W) (ha : a ∈ R.rim W) (hb : b ∈ R.rim W) :
    ∃ X, X ⊆ M.E ∧ R.Linked X ∧ a ∈ R.verts X ∧ b ∈ R.verts X ∧
      R.verts X ⊆ W ∪ {a,b} := by
  let D := R.inside M.E (W ∪ {a,b})
  let X := R.touch W ∩ D
  have hi : R.inside M.E W ⊆ X :=
    subset_inter (R.inside_touch h W) (R.inside_mono subset_union_left)
  have hs : ∀ u ∈ R.rim W, u ∈ ({a,b} : Set β) → u ∈ R.verts X := by
    intro u hu hu'
    obtain ⟨e,x,hx,he⟩ := R.rim_edge hu
    have ht : e ∈ R.touch W := ⟨x,by simp [he],hx⟩
    refine ⟨e,⟨ht,R.touch_ground _ ht,?_⟩,by simp [he]⟩
    rw [he]
    exact insert_subset (Or.inr hu') (singleton_subset_iff.mpr (Or.inl hx))
  exact ⟨X,inter_subset_left.trans (R.touch_ground W),R.region_border hw hi inter_subset_left,
    hs _ ha (by simp),hs _ hb (by simp),(R.verts_mono inter_subset_right).trans
      (R.verts_inside _ _)⟩

omit [Fintype β] in
theorem exit_link (h : R.Root C) (hz : R.Region Z) (ha : a ∈ R.rim Z)
    (hne : (Z ∩ R.verts C).Nonempty) :
    ∃ b ∈ Z ∩ R.verts C, ∃ X, X ⊆ M.E ∧ R.Linked X ∧ a ∈ R.verts X ∧ b ∈ R.verts X ∧
      R.verts X ∩ R.verts C ⊆ {a,b} := by
  obtain ⟨e,x,hx,he⟩ := R.rim_edge ha
  have hea : a ∈ R.supp e := by simp [he]
  have hex : x ∈ R.supp e := by simp [he]
  have hg := R.star_subset a hea
  by_cases hy : x ∈ R.verts C
  · exact ⟨x,⟨hx,hy⟩,{e},singleton_subset_iff.mpr hg,R.linked_singleton e,
      R.supp_verts (mem_singleton _) hea,R.supp_verts (mem_singleton _) hex,
      by rw [R.verts_singleton,he];exact inter_subset_left⟩
  obtain ⟨W,hw,hx'⟩ := R.zone_exists (show x ∈ Z \ R.verts C from ⟨hx,hy⟩)
  have ha' : a ∈ R.rim W := ⟨⟨e,⟨x,hex,hx'⟩,hea⟩,fun h => ha.2 (hw.sub h).1⟩
  obtain ⟨b,hb,hb'⟩ := R.zone_cross hz hw hne
  obtain ⟨X,hs,hl,haX,hbX,ht⟩ := R.rim_link h hw.reg ha' hb
  refine ⟨b,hb',X,hs,hl,haX,hbX,?_⟩
  exact fun _ hu => (ht hu.1).resolve_left (fun h => (hw.sub h).2 hu.2)

omit [Fintype β] in
theorem exit_bridge (h : R.Root C) (hc : R.CircuitOrder C v n) (hz : R.Region Z)
    (ha : v i ∈ R.rim Z) (hi : i ≤ n) (hne : (Z ∩ R.verts C).Nonempty) :
    ∃ j ≤ n, v j ∈ Z ∧ ∃ D, R.Bridge v n i j D := by
  obtain ⟨b,⟨hb,hb'⟩,X,hs,hl,haX,hbX,ht⟩ := R.exit_link h hz ha hne
  obtain ⟨j,hj,rfl⟩ := hc.cover.subset hb'
  refine ⟨j,hj,hb,X,hs,hl,haX,hbX,?_⟩
  intro k hk hv
  have hh := ht ⟨hv,hc.cover.symm.subset (mem_image_of_mem _ hk)⟩
  rwa [mem_insert_iff,mem_singleton_iff,R.cycle_inj hc hk hi,R.cycle_inj hc hk hj] at hh

omit [Fintype α] [Fintype β] in
theorem bridge_symm (hd : R.Bridge v n i j D) : R.Bridge v n j i D :=
  ⟨hd.sub,hd.linked,hd.stop,hd.start,fun k hk hv => (hd.ends k hk hv).symm⟩

end FM.Rep

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {C X : Set α} {v : ℕ → β} {n l r i j k s t u : ℕ} {W Z : Set β}

def jumps (v : ℕ → β) (n l r : ℕ) : Set Arc := {p | R.Jump v n l r p}
def sector (v : ℕ → β) (C : Set α) (s u : ℕ) :=
  R.verts M.E \ (R.verts C \ v '' Ioo s u)

omit [Fintype α] [Fintype β] in
theorem sector_idx (hc : R.CircuitOrder C v n) (hz : R.Zone (R.sector v C s u) Z)
    (hu : u ≤ n) (hi : i ≤ n) (hv : v i ∈ Z) : s < i ∧ i < u := by
  have he := hc.cover.symm.subset (mem_image_of_mem v hi)
  refine (R.mem_arc hc hu hi).mp ?_
  by_contra hn
  exact (hz.sub hv).2 ⟨he,hn⟩

omit [Fintype β] in
theorem sector_rim (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hs : l < s) (hur : u < r) (hu : u ≤ n)
    (ha : ¬ Skips (R.jumps v n l r) s) (hb : ¬ Skips (R.jumps v n l r) u)
    (hz : R.Zone (R.sector v C s u) Z) (hn : (Z ∩ R.verts C).Nonempty) :
    R.rim Z ⊆ {v s,v u} := by
  intro a hra
  have hna := (R.rim_mono_of_closed hz.sub hz.closed hra).2
  have hv := R.verts_mono (R.touch_ground Z) hra.1
  have hv' : a ∈ R.verts C := by
    by_contra hh
    exact hna ⟨hv,fun h => hh h.1⟩
  obtain ⟨i,hi,rfl⟩ := hc.cover.subset hv'
  obtain ⟨j,hj,hj',D,hd⟩ := R.exit_bridge h hc hz.reg hra hi hn
  obtain ⟨ht,ht'⟩ := R.sector_idx hc hz hu hj hj'
  have hl : s ≤ i := by
    by_contra! hh
    exact ha ⟨(i,j),⟨show i + 1 < j by omega,hj,Or.inr (ht'.trans hur),D,hd⟩,hh,ht⟩
  have hg : i ≤ u := by
    by_contra! hh
    exact hb ⟨(j,i),⟨show j + 1 < i by omega,hi,Or.inl (hs.trans ht),D,R.bridge_symm hd⟩,ht',hh⟩
  rcases hl.eq_or_lt with h|h
  · exact Or.inl (congrArg v h.symm)
  rcases hg.eq_or_lt with h'|h'
  · exact Or.inr (congrArg v h')
  exact (hna ⟨hv,fun h'' => h''.2 (mem_image_of_mem _ (show i ∈ Ioo s u from ⟨h,h'⟩))⟩).elim

omit [Fintype β] in
theorem sector_opposite (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hz : R.Zone (R.sector v C s u) Z) (hs : 0 < s) (hsu : s < u) (hu : u ≤ n) :
    2 ≤ (M.E \ R.touch Z).ncard := by
  have hz' := fun i (hi : i ≤ n) => R.sector_idx hc hz hu hi
  have h₀ : v 0 ∉ Z := fun h => (Nat.not_lt_zero s) (hz' 0 (Nat.zero_le n) h).1
  have h₁ : v 1 ∉ Z := fun h => by have := (hz' 1 hc.pos h).1;omega
  have hn : v n ∉ Z := fun h => (hz' n le_rfl h).2.not_ge hu
  obtain ⟨e,he,hes⟩ := hc.wrap
  obtain ⟨f,hf,hfs⟩ := hc.chain 0 hc.pos
  have ht : ∀ g ∈ C, ∀ y ∉ Z, R.supp g = {v 0,y} → g ∈ M.E \ R.touch Z := by
    intro g hg y hy heq
    refine ⟨h.sub hg,?_⟩
    rintro ⟨x,hx,hx'⟩
    rw [heq,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact h₀ hx'
    exact hy hx'
  have hne : e ≠ f := by
    rintro rfl
    have hh : v n ∈ R.supp e := by simp [hes]
    rw [hfs,mem_insert_iff,mem_singleton_iff,R.cycle_inj hc le_rfl (Nat.zero_le n),
      R.cycle_inj hc le_rfl (show 0+1 ≤ n by omega)] at hh
    omega
  exact (one_lt_ncard (Set.toFinite _)).mpr ⟨e,ht _ he _ hn hes,f,ht _ hf _ h₁ hfs,hne⟩

theorem sector_skip (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hr : R.Extremes v n l r) (hs : l < s) (hst : s < t) (htu : t < u) (hur : u < r)
    (hu : u ≤ n) : Skips (R.jumps v n l r) s ∨ Skips (R.jumps v n l r) u := by
  by_contra! hh
  have ht := hc.cover.symm.subset (mem_image_of_mem v (show t ∈ Iic n from htu.le.trans hu))
  have hvt : v t ∈ R.sector v C s u :=
    ⟨R.verts_mono h.sub ht,fun h => h.2 (mem_image_of_mem v (show t ∈ Ioo s u from ⟨hst,htu⟩))⟩
  obtain ⟨Z,hz,htz⟩ := R.zone_exists hvt
  have hs' : s ≤ n := by omega
  have hb := R.sector_rim h hc hs hur hu hh.1 hh.2 hz ⟨_,htz,ht⟩
  have hcard := ncard_le_ncard hb
  rw [ncard_pair (mt (R.cycle_inj hc hs' hu).mp (show s ≠ u by omega))] at hcard
  have hsub : Z ⊆ R.verts M.E := hz.sub.trans sdiff_subset
  have ho := R.sector_opposite h hc hz (by omega) (by omega) hu
  obtain ⟨hl,hf⟩ := R.rim_lower (R.root_full h) h.three hsub hz.ne ho
  have hfull := hf hcard
  have hbig := hl.trans ((ncard_le_ncard (sdiff_subset : R.rim Z ⊆ R.verts (R.touch Z))).trans
    (((R.full_iff_rk (R.touch_ground Z)).mp hfull).symm.le.trans (rk_le_card _ _)))
  have hroot : R.Root (R.touch Z) := ⟨h.three,R.touch_ground Z,hbig,hfull⟩
  refine hs.not_ge (R.root_range hr hroot hs' hu ?_).1
  intro k hk hkv
  rw [R.verts_touch hsub] at hkv
  rcases hkv with hi|hi
  · have := R.sector_idx hc hz hu hk hi
    omega
  have he := hb hi
  rw [mem_insert_iff,mem_singleton_iff,R.cycle_inj hc hk hs',R.cycle_inj hc hk hu] at he
  omega

end FM.Rep

namespace FM
open Set Matroid
abbrev RI := Option (Option (Option (Fin 4)))
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α}
namespace Rep
variable (R : Rep M β) {C : Set α} {v : ℕ → β} {n l r : ℕ}

theorem exceptions (h : R.Root C) (hc : R.CircuitOrder C v n)
    (hr : R.Extremes v n l r) :
    ∃ a b, ∀ k ≤ n, l < k → k < r → ¬ Skips (R.jumps v n l r) k → k = a ∨ k = b := by
  let T := {k ∈ Iic n | l < k ∧ k < r ∧ ¬ Skips (R.jumps v n l r) k}
  have ht : T.Finite := (finite_Iic n).subset (sep_subset _ _)
  by_cases hn : T.Nonempty
  · obtain ⟨s,hs,hs'⟩ := ht.exists_minimal hn
    obtain ⟨u,hu,hu'⟩ := ht.exists_maximal hn
    refine ⟨s,u,fun k hk hl hg hh => ?_⟩
    have hm : k ∈ T := ⟨hk,hl,hg,hh⟩
    by_contra! he
    have h₁ : s < k := lt_of_not_ge (fun h => he.1 (le_antisymm h (hs' hm h)))
    have h₂ : k < u := lt_of_not_ge (fun h => he.2 (le_antisymm (hu' hm h) h))
    exact (R.sector_skip h hc hr hs.2.1 h₁ h₂ hu.2.2.1 hu.1).elim hs.2.2.2 hu.2.2.2
  exact ⟨0,0,fun k hk hl hg hh => (hn ⟨k,hk,hl,hg,hh⟩).elim⟩

def Cover (U : RI → Set α) (q : Fin 4 → β) : Prop :=
  (∀ i, R.Root (U i)) ∧ ∀ x, (∀ i, x ∈ R.verts (U i)) → x ∈ range q

theorem cycle_cover (h : R.Root C) (hc : R.CircuitOrder C v n) :
    ∃ U q, R.Cover U q := by
  obtain ⟨l,r,hr⟩ := R.extremes_exists h v n
  obtain ⟨L,hL,hl⟩ := hr.left
  obtain ⟨H,hH,hh⟩ := hr.right
  obtain ⟨a,b,ht⟩ := R.exceptions h hc hr
  let J := R.jumps v n l r
  have hj : J.Finite := ((finite_Iic n).prod (finite_Iic n)).subset (by
    intro p hp
    have hi : p.1 + 1 < p.2 := hp.1
    have hg : p.2 ≤ n := hp.2.1
    exact ⟨show p.1 ≤ n by omega,hg⟩)
  obtain ⟨B,hb,hs⟩ := interval_cover hj
  choose X hx hmiss using fun i =>
    R.bypass h hc hr (hj.subset (hb i).1) (fun _ hp => (hb i).1 hp) (hb i).2
  let U : RI → Set α
    | none => C
    | some none => L
    | some (some none) => H
    | some (some (some i)) => X i
  let q : Fin 4 → β
    | 0 => v l
    | 1 => v r
    | 2 => v a
    | 3 => v b
  refine ⟨U,q,?_,?_⟩
  · rintro (_|(_|(_|i)))
    · exact h
    · exact hL
    · exact hH
    exact hx i
  intro x hx'
  obtain ⟨k,hk,rfl⟩ := hc.cover.subset (hx' none)
  have hl' : l ≤ k := le_of_not_gt (fun h => hl k h (hx' (some none)))
  have hr' : k ≤ r := le_of_not_gt (fun h => hh k hk h (hx' (some (some none))))
  rcases hl'.eq_or_lt with he|he
  · exact ⟨0,congrArg v he⟩
  rcases hr'.eq_or_lt with hf|hf
  · exact ⟨1,congrArg v hf.symm⟩
  have hn : ¬ Skips J k := by
    intro h
    obtain ⟨i,p,hp,hk'⟩ := hs k h
    exact hmiss i k hk (hx' (some (some (some i)))) p hp hk'
  rcases ht k hk he hf hn with h|h
  · exact ⟨2,congrArg v h.symm⟩
  exact ⟨3,congrArg v h.symm⟩

theorem cover_exists (h : R.Root M.E) : ∃ U q, R.Cover U q := by
  rcases R.first_root h with ⟨X,hx,hh⟩|⟨X,n,v,hx,hc⟩
  · obtain ⟨e,he⟩ := (ncard_pos (Set.toFinite X)).mp (by have := hx.big;omega)
    obtain ⟨a,ha⟩ := (R.supp_nonempty e).mp (R.root_single h (hx.sub he))
    have hv := R.supp_verts he ha
    have ht := ncard_sdiff_singleton_add_one hv
    have hm := ncard_le_one_iff_subsingleton.mp (show (R.verts X \ {a}).ncard ≤ 1 by omega)
    by_cases hn : (R.verts X \ {a}).Nonempty
    · obtain ⟨b,hb⟩ := hn
      refine ⟨fun _ => X,fun i => if i = 0 then a else b,fun _ => hx,fun x hs => ?_⟩
      by_cases he : x = a
      · exact ⟨0,he.symm⟩
      exact ⟨1,hm hb ⟨hs none,he⟩⟩
    exact ⟨fun _ => X,fun _ => a,fun _ => hx,fun x hs =>
      ⟨0,by by_contra h;exact hn ⟨x,hs none,Ne.symm h⟩⟩⟩
  exact R.cycle_cover hx hc

end Rep
end FM

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)

theorem apex (h : R.Bal M.E) (v : β) :
    ∃ T : Rep M {w // w ≠ v}, ∀ w, T.star w = R.star w.val := by
  classical
  let x : α ⊕ β := Sum.inr v
  let D := R.N ／ {x}
  let j := fun w : {w // w ≠ v} => (Sum.inr w.val : α ⊕ β)
  have hj : Function.Injective j := Sum.inr_injective.comp Subtype.val_injective
  have hr : range j = joints α β \ {x} := by
    ext z
    cases z with
    | inl e => simp [j,x]
    | inr w =>
      constructor
      · rintro ⟨t,he⟩
        obtain rfl := (show t.val = w from Sum.inr_injective he)
        exact ⟨right_joint _,fun hh => t.property (Sum.inr_injective (mem_singleton_iff.mp hh))⟩
      exact fun ht => ⟨⟨w,fun hh => ht.2 (by simp [x,hh])⟩,rfl⟩
  have hg : MapsTo Sum.inl M.E D.E :=
    fun e he => ⟨R.left_ground.mpr he,by simp [x]⟩
  have hs (e : α) (he : e ∈ M.E) (U : Set {w // w ≠ v}) :
      Sum.inl e ∈ D.closure (j '' U) ↔ Subtype.val ⁻¹' R.supp e ⊆ U := by
    have hj' : j '' U ∪ {x} = Sum.inr '' insert v (Subtype.val '' U) := by
      rw [image_insert_eq,image_image,union_singleton]
    unfold D
    rw [contract_closure_eq,hj',mem_sdiff,R.supp_closure he,and_iff_left (by simp [x])]
    constructor
    · intro hh w hw
      rcases hh hw with ht|⟨u,hu,he⟩
      · exact (w.property ht).elim
      exact Subtype.ext he ▸ hu
    intro hh w hw
    by_cases ht : w = v
    · exact Or.inl ht
    exact Or.inr ⟨⟨w,ht⟩,hh hw,rfl⟩
  have hp : Presentation M D Sum.inl j := by
    refine ⟨by rw [hr];exact base_contract_single R.base (right_joint v),hj,hg,?_,?_⟩
    · intro A ha
      rw [and_iff_left Sum.inl_injective.injOn,rk_indep,rk_indep,
        ncard_image_of_injective _ Sum.inl_injective]
      have hi := rk_contract (singleton_subset_iff.mpr (R.right_ground v))
        (show Sum.inl '' A ⊆ D.E from (hg.mono_left ha).image_subset)
      have hu : x ∈ R.N.E \ R.N.closure (Sum.inl '' A) :=
        ⟨R.right_ground v,fun hv => (show v ∈ R.grounds M.E from R.grounds_mono ha hv) |>
          fun t => (show v ∈ (∅ : Set β) from h ▸ t)⟩
      have hw := rk_indep.mp (R.base.indep.subset (singleton_subset_iff.mpr (right_joint v)))
      change rk D _ + rk R.N {x} = rk R.N (Sum.inl '' A ∪ {x}) at hi
      change rk R.N {x} = _ at hw
      rw [hw,ncard_singleton,union_comm,singleton_union,rk_insert hu,R.rk_left] at hi
      rw [Nat.add_right_cancel hi]
    intro e he
    refine ⟨_,?_,(hs e he _).mpr Subset.rfl⟩
    rw [← ncard_image_of_injective _ Subtype.val_injective]
    exact (ncard_le_ncard (image_preimage_subset _ _)).trans (R.supp_ncard _)
  obtain ⟨T,hs',_⟩ := hp.rep
  refine ⟨T,fun w => ?_⟩
  ext e
  by_cases he : e ∈ M.E
  · have ht (U) := (hs' e he U).trans (hs e he U)
    have : T.supp e = Subtype.val ⁻¹' R.supp e :=
      Subset.antisymm ((ht _).mpr Subset.rfl) ((ht _).mp Subset.rfl)
    rw [mem_star,this];rfl
  exact iff_of_false (fun h => he (T.star_subset w h)) (fun h => he (R.star_subset _ h))

end FM.Rep

namespace FM
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α}
abbrev Plans (α : Type) := RI → Palette → Fin 10 → Set α
def Family (M : Matroid α) (U : RI → Set α) (p : Plans α) (q : Fin 4 → Set α)
    (O S : Set α) : Prop :=
  S.Nonempty ∧ (S = O ∨ (∃ i, S = q i) ∨ ∃ j, FromRoot M (U j) (p j) S)

namespace Rep
variable (R : Rep M β) {a b : β}

omit [Fintype α] [Fintype β] in
theorem active (a : β) : a ∈ R.verts M.E ↔ (R.star a).Nonempty := by
  constructor
  · rintro ⟨e,_,he⟩;exact ⟨e,he⟩
  rintro ⟨e,he⟩
  exact ⟨e,R.star_subset a he,he⟩

theorem full_family (h : R.Root M.E) :
    ∃ U p q, ∀ O S, Family M U p q O S ↔
      S.Nonempty ∧ (S = O ∨ ∃ a, S = R.star a) := by
  obtain ⟨U,t,hu,ht⟩ := R.cover_exists h
  choose p hp using fun i => R.fromRoot_iff (hu i)
  refine ⟨U,p,R.star ∘ t,fun O S => and_congr_right fun hS => or_congr Iff.rfl ?_⟩
  constructor
  · rintro (⟨i,rfl⟩|⟨j,hj⟩)
    · exact ⟨t i,rfl⟩
    obtain ⟨a,_,he⟩ := (hp j S).mp hj
    exact ⟨a,he⟩
  rintro ⟨a,rfl⟩
  by_cases ha : ∀ i, a ∈ R.verts (U i)
  · obtain ⟨i,rfl⟩ := ht a ha
    exact Or.inl ⟨i,rfl⟩
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  exact Or.inr ⟨i,(hp i _).mpr ⟨a,⟨(R.active a).mpr hS,hi⟩,rfl⟩⟩

theorem family (h : Three M) (hb : 2 ≤ M.E.ncard) :
    ∃ U p q O, ∀ S, Family M U p q O S ↔ ∃ a ∈ R.verts M.E, S = R.star a := by
  classical
  have hl : R.Linked M.E := R.linked_of_conn Subset.rfl (by simpa using h.1)
  rcases R.linked_dichotomy hl Subset.rfl with hf|hf
  · obtain ⟨U,p,q,hq⟩ := R.full_family ⟨h,Subset.rfl,hb,hf⟩
    refine ⟨U,p,q,∅,fun S => ?_⟩
    rw [hq]
    constructor
    · rintro ⟨hs,h|⟨a,rfl⟩⟩
      · exact (hs.ne_empty h).elim
      exact ⟨a,(R.active a).mpr hs,rfl⟩
    rintro ⟨a,ha,rfl⟩
    exact ⟨(R.active a).mp ha,Or.inr ⟨a,rfl⟩⟩
  obtain ⟨e,he⟩ := (ncard_pos (Set.toFinite M.E)).mp (by omega)
  obtain ⟨a,hv⟩ := (R.supp_nonempty e).mp (conn_indep h.1 hb he)
  have ha := R.supp_verts he hv
  obtain ⟨T,ht⟩ := R.apex hf a
  have hs : Subtype.val '' T.verts M.E ⊆ R.verts M.E \ {a} := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨(R.active w.val).mpr (ht w ▸ (T.active w).mp hw),w.property⟩
  have hh := ncard_le_ncard hs
  rw [ncard_image_of_injective _ Subtype.val_injective] at hh
  have := R.rk_bal hl Subset.rfl hf ⟨a,ha⟩
  have := ncard_sdiff_singleton_add_one ha
  have := T.rk_le_verts (Subset.refl M.E)
  have hfull := (T.full_iff_rk Subset.rfl).mpr (by omega)
  obtain ⟨U,p,q,hq⟩ := T.full_family ⟨h,Subset.rfl,hb,hfull⟩
  refine ⟨U,p,q,R.star a,fun S => ?_⟩
  rw [hq]
  constructor
  · rintro ⟨hs,he|⟨b,rfl⟩⟩
    · exact ⟨a,ha,he⟩
    exact ⟨b.val,(R.active _).mpr (ht b ▸ hs),ht b⟩
  rintro ⟨b,hb,rfl⟩
  refine ⟨(R.active b).mp hb,?_⟩
  by_cases hh : b = a
  · exact Or.inl (congrArg R.star hh)
  exact Or.inr ⟨⟨b,hh⟩,(ht ⟨b,hh⟩).symm⟩

end Rep
end FM

namespace FM.Rep
open Matroid Set
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α} (R : Rep M β)
variable {a b x y : β} {W : Set β}
def rest (a : β) := R.verts M.E \ {a}
def others (a : β) := R.star '' R.rest a

omit [Fintype α] [Fintype β] in
theorem crossing (hl : R.Linked M.E) (ha : a ∈ R.verts M.E) (hs : W ⊆ R.rest a)
    (hn : W.Nonempty) : ∃ e ∈ M.E, ∃ x ∈ W, ∃ y ∉ W, R.supp e = {x,y} := by
  have h : ¬R.VClosed M.E W := by
    intro h
    obtain ⟨x,hx⟩ := hn
    exact (hs (hl _ h ⟨x,(hs hx).1,hx⟩ ha)).2 (mem_singleton a)
  unfold VClosed at h
  simp only [subset_def] at h
  push Not at h
  obtain ⟨e,he,u,hu,hu',v,hv,hv'⟩ := h
  exact ⟨e,he,u,hu',v,hv',R.right_span hu hv (by rintro rfl;exact hv' hu')⟩

omit [Fintype α] [Fintype β] in
theorem star_inj (hl : R.Linked M.E) (ha : a ∈ R.verts M.E) : InjOn R.star (R.rest a) := by
  intro x hx y hy h
  by_contra hn
  have hs := insert_subset hx (singleton_subset_iff.mpr hy)
  obtain ⟨e,he,u,hu,v,hv,hp⟩ := R.crossing hl ha hs (insert_nonempty _ _)
  have hm : x ∈ R.supp e ∧ y ∈ R.supp e := by
    have heq : x ∈ R.supp e ↔ y ∈ R.supp e := Set.ext_iff.mp h e
    have hh : u ∈ R.supp e := by simp [hp]
    rcases hu with hu|hu
    · subst u;exact ⟨hh,heq.mp hh⟩
    obtain rfl := mem_singleton_iff.mp hu
    exact ⟨heq.mpr hh,hh⟩
  exact hv ((R.right_span hm.1 hm.2 hn).subset (by simp [hp]))

omit [Fintype α] [Fintype β] in
theorem other_thin (a : β) : Thin (R.others a) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ e he hf hg
  by_cases h : x = y
  · exact Or.inl (congrArg _ h)
  rcases (R.right_span he hf h).subset hg with h|h
  · exact Or.inr (Or.inl (congrArg R.star h.symm))
  exact Or.inr (Or.inr (congrArg R.star (mem_singleton_iff.mp h).symm))

omit [Fintype α] [Fintype β] in
theorem other_peel (hl : R.Linked M.E) (ha : a ∈ R.verts M.E) : Peel (R.others a) := by
  rintro B hb ⟨S,hs⟩
  obtain ⟨w,hw,rfl⟩ := hb hs
  let W := {v ∈ R.rest a | R.star v ∈ B}
  obtain ⟨e,he,x,hx,y,hy,hp⟩ := R.crossing hl ha (show W ⊆ R.rest a from sep_subset _ _)
    ⟨w,hw,hs⟩
  refine ⟨_,hx.2,e,by simp [mem_star,hp],fun T ht he => ?_⟩
  obtain ⟨z,hz,rfl⟩ := hb ht
  rcases hp.subset he with h|h
  · exact congrArg R.star h.symm
  exact (hy (mem_singleton_iff.mp h ▸ (show z ∈ W from ⟨hz,ht⟩))).elim

theorem rest_lt (hc : Conn M) (hb : 2 ≤ M.E.ncard) (ha : a ∈ R.verts M.E) :
    (R.rest a).ncard < M.E.ncard := by
  have hl : R.Linked M.E := R.linked_of_conn Subset.rfl (by simpa using hc)
  have ht := R.together_rk (show R.Together M.E (R.verts M.E) from hl) Subset.rfl ⟨a,ha⟩
  obtain ⟨e,he⟩ := (ncard_pos (Set.toFinite M.E)).mp (by omega)
  obtain ⟨f,hf,hn⟩ := exists_ne_of_one_lt_ncard hb e
  obtain ⟨hp,hq⟩ := conn_single hc he ⟨f,hf,hn⟩
  have hr := sep_add M (singleton_subset_iff.mpr he)
  have hs := rk_le_card M (M.E \ {e})
  have := ncard_sdiff_singleton_add_one he
  have := ncard_sdiff_singleton_add_one ha
  unfold rest
  omega

end FM.Rep

namespace FM
open Set Matroid
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α}
def Decode (M : Matroid α) (U : RI → Set α) (p : Plans α) (q : Fin 4 → Set α)
    (O B : Set α) (P : Fin 3 → Set α) (A Z J : Set α) (e : α) : Set α :=
  {j ∈ J | (j ∈ Z ∧ e ∈ A) ∨
    (j ∉ Z ∧ ∃ S, Family M U p q O S ∧ S ≠ B ∧ Pick P {j} S ∧ e ∈ S)}
def Describe (M : Matroid α) (S : α → Set α) (J : Set α) : Prop :=
  ∃ U p q O B P A Z, S = Decode M U p q O B P A Z J

namespace Rep
variable (R : Rep M β)

omit [Fintype α] [Fintype β] in
theorem other_filter (a : β) :
    ∃ B, ∀ S, S ∈ R.others a ↔ (∃ b ∈ R.verts M.E, S = R.star b) ∧ S ≠ B := by
  by_cases ht : R.star a ∈ R.others a
  · refine ⟨∅,fun S => ?_⟩
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx.1,rfl⟩,((R.active _).mp hx.1).ne_empty⟩
    rintro ⟨⟨x,hx,rfl⟩,_⟩
    by_cases he : x = a
    · exact he.symm ▸ ht
    exact ⟨x,⟨hx,he⟩,rfl⟩
  refine ⟨R.star a,fun S => ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,fun he => ht (he ▸ (show R.star x ∈ R.others a from ⟨x,hx,rfl⟩))⟩
  rintro ⟨⟨x,hx,rfl⟩,he⟩
  exact ⟨x,⟨hx,fun h => he (congrArg R.star (mem_singleton_iff.mp h))⟩,rfl⟩

theorem names (hc : Conn M) (hb : 2 ≤ M.E.ncard) {a : β} (ha : a ∈ R.verts M.E) :
    ∃ (f : β → α) (P : Fin 3 → Set α), InjOn f (R.verts M.E) ∧
      ∀ x ∈ R.rest a, ∀ S ∈ R.others a, Pick P {f x} S ↔ S = R.star x := by
  classical
  have hl : R.Linked M.E := R.linked_of_conn Subset.rfl (by simpa using hc)
  obtain ⟨P,_,hi,_⟩ := code_family (R.other_thin a) (R.other_peel hl ha) ∅
  obtain ⟨d,hd⟩ := (ncard_pos (Set.toFinite M.E)).mp (by omega)
  have hex : ∀ x, ∃ e, x ∈ R.rest a → ∀ S ∈ R.others a, Pick P {e} S ↔ S = R.star x := by
    intro x
    by_cases hx : x ∈ R.rest a
    · obtain ⟨e,he,h⟩ := hi _ ⟨x,hx,rfl⟩
      exact ⟨e,fun _ S hs => ⟨h S hs,fun heq => heq.symm ▸ he⟩⟩
    exact ⟨d,fun h => (hx h).elim⟩
  choose g hg using hex
  have hn : ¬ M.E ⊆ g '' R.rest a :=
    fun hs => (R.rest_lt hc hb ha).not_ge ((ncard_le_ncard hs).trans (ncard_image_le (Set.toFinite _)))
  obtain ⟨t,_,ht⟩ := not_subset.mp hn
  let f := fun x => if x = a then t else g x
  have hf : ∀ x ∈ R.rest a, f x = g x := fun x hx => if_neg hx.2
  refine ⟨f,P,?_,fun x hx => by rw [hf x hx];exact hg x hx⟩
  intro x hx y hy he
  by_cases h : x = a
  · subst x
    by_contra hn
    rw [show f a = t from if_pos rfl,hf y ⟨hy,Ne.symm hn⟩] at he
    exact ht ⟨y,⟨hy,Ne.symm hn⟩,he.symm⟩
  have hu : x ∈ R.rest a := ⟨hx,h⟩
  rw [hf x hu] at he
  by_cases h' : y = a
  · subst y;rw [show f a = t from if_pos rfl] at he
    exact (ht ⟨x,hu,he⟩).elim
  have hv : y ∈ R.rest a := ⟨hy,h'⟩
  rw [hf y hv] at he
  have hs : R.star x ∈ R.others a := ⟨x,hu,rfl⟩
  exact R.star_inj hl ha hu hv ((hg y hv _ hs).mp (he ▸ (hg x hu _ hs).mpr rfl))

theorem describe (h : Three M) (hb : 2 ≤ M.E.ncard) :
    ∃ f : β → α, InjOn f (R.verts M.E) ∧
      Describe M (fun e => f '' R.supp e) (f '' R.verts M.E) := by
  obtain ⟨e,he⟩ := (ncard_pos (Set.toFinite M.E)).mp (by omega)
  obtain ⟨a,hv⟩ := (R.supp_nonempty e).mp (conn_indep h.1 hb he)
  have ha := R.supp_verts he hv
  obtain ⟨U,p,q,O,hfam⟩ := R.family h hb
  obtain ⟨B,hB⟩ := R.other_filter a
  obtain ⟨f,P,hf,hP⟩ := R.names h.1 hb ha
  refine ⟨f,hf,U,p,q,O,B,P,R.star a,{f a},?_⟩
  funext g
  ext j
  have hsup : R.supp g ⊆ R.verts M.E :=
    fun _ h => R.supp_verts (R.star_subset _ h) h
  change j ∈ f '' R.supp g ↔ j ∈ Decode M U p q O B P (R.star a) {f a} (f '' R.verts M.E) g
  by_cases hj : j ∈ f '' R.verts M.E
  · obtain ⟨x,hx,rfl⟩ := hj
    have hm : f x ∈ f '' R.supp g ↔ x ∈ R.supp g :=
      ⟨fun ⟨y,hy,he⟩ => hf (hsup hy) hx he ▸ hy,mem_image_of_mem f⟩
    rw [hm,Decode,mem_ofPred_eq,and_iff_right (show f x ∈ f '' R.verts M.E from ⟨x,hx,rfl⟩)]
    by_cases h : x = a
    · subst x;simp [mem_star]
    have hn : f x ∉ ({f a} : Set α) := fun he => h (hf hx ha he)
    rw [and_iff_right hn,or_iff_right (fun h => hn h.1)]
    have hx' : x ∈ R.rest a := ⟨hx,h⟩
    constructor
    · intro h
      obtain ⟨ht,hne⟩ := (hB _).mp (show R.star x ∈ R.others a from ⟨x,hx',rfl⟩)
      exact ⟨_,(hfam _).mpr ht,hne,(hP x hx' _ ⟨x,hx',rfl⟩).mpr rfl,h⟩
    rintro ⟨S,hS,hne,hpick,hg⟩
    obtain rfl := (hP x hx' S ((hB _).mpr ⟨(hfam _).mp hS,hne⟩)).mp hpick
    exact hg
  exact iff_of_false (fun h => hj (image_mono hsup h)) (fun h => hj h.1)

end Rep
end FM

open Matroid Set
namespace Joint
variable {α : Type} [Fintype α] {B X : Set α} {M : Matroid α}

theorem joint_leaf (hB : M.IsBase B)
    (h : ∀ x ∈ M.E, ∃ S : Finset α, (S : Set α) ⊆ B ∧ S.card ≤ 2 ∧ x ∈ M.closure S)
    (hX : M.Indep X) (hn : (X ∩ B).Nonempty) :
    ∃ b ∈ B, ∃ x, X ∩ M.fundCocircuit b B = {x} := by
  classical
  let U := {b ∈ B | ∃ x ∈ X, x ∈ M.fundCocircuit b B}
  have hs : X ⊆ M.closure U := by
    intro x hx
    by_cases hxb : x ∈ B
    · have hu : U ⊆ M.E := fun _ hb => hB.subset_ground hb.1
      exact M.subset_closure U hu ⟨hxb,x,hx,M.mem_fundCocircuit x B⟩
    have hc := hB.indep.fundCircuit_isCircuit
      (e := x) (by rw [hB.closure_eq]; exact hX.subset_ground hx) hxb
    have hm := hc.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit x B)
    rw [M.fundCircuit_sdiff_eq_inter hxb] at hm
    refine M.closure_mono ?_ hm
    exact fun b hb => ⟨hb.2,x,hx,
      hB.mem_fundCocircuit_iff_mem_fundCircuit.mpr hb.1⟩
  have hk0 : X.toFinset.card ≤ U.toFinset.card := by
    have hle := hX.encard_le_eRk_of_subset hs
    rw [M.eRk_closure_eq] at hle
    have hn := hle.trans (M.eRk_le_encard U)
    simpa [Set.encard_eq_coe_toFinset_card] using hn
  let r := fun (x b : α) => x ∈ M.fundCocircuit b B
  have hupp (x) (hxb : x ∈ B) : (U.toFinset.bipartiteAbove r x).card ≤ 1 := by
    suffices U.toFinset.bipartiteAbove r x ⊆ {x} from
      (Finset.card_le_card this).trans (by simp)
    intro b hb
    have h' := hB.mem_fundCocircuit_iff_mem_fundCircuit.mp (Finset.mem_filter.mp hb).2
    simpa [M.fundCircuit_eq_of_mem hxb] using h'
  have hr (x : α) (hx : x ∈ X.toFinset) :
      (U.toFinset.bipartiteAbove r x).card ≤ 2 := by
    have he := hX.subset_ground (mem_toFinset.mp hx)
    by_cases hxb : x ∈ B
    · exact le_trans (hupp x hxb) (by decide)
    obtain ⟨S,hS,hk,hm⟩ := h x he
    refine (Finset.card_le_card ?_).trans hk
    intro b hb
    obtain ⟨hbU,hb1⟩ := Finset.mem_filter.mp hb
    have h' := hB.mem_fundCocircuit_iff_mem_fundCircuit.mp hb1
    rw [fundCircuit_eq_sInter (by rw [hB.closure_eq]; exact he)] at h'
    rcases h' with h' | h'
    · exact (hxb (h' ▸ (mem_toFinset.mp hbU).1)).elim
    exact Set.mem_sInter.mp h' S ⟨hS,hm⟩
  have st : (∑ x ∈ X.toFinset, (U.toFinset.bipartiteAbove r x).card) <
      ∑ _x ∈ X.toFinset, 2 := by
    apply Finset.sum_lt_sum hr
    obtain ⟨x,hx,hxb⟩ := hn
    exact ⟨x,mem_toFinset.mpr hx,lt_of_le_of_lt (hupp x hxb) (by decide)⟩
  by_contra! bad
  have lo : (∑ _b ∈ U.toFinset, 2) ≤
      ∑ b ∈ U.toFinset, (X.toFinset.bipartiteBelow r b).card := by
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨hg,x,hx,hxb⟩ := mem_toFinset.mp hb
    have hm0 : x ∈ X.toFinset.bipartiteBelow r b := by
      exact Finset.mem_filter.mpr ⟨mem_toFinset.mpr hx,hxb⟩
    have hp := Finset.card_pos.mpr ⟨_,hm0⟩
    by_contra! hn
    obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (X.toFinset.bipartiteBelow r b).card = 1 by omega)
    apply bad b hg y
    have hm1 := congrArg (fun s : Finset α => (s : Set α)) hy
    rw [Finset.coe_bipartiteBelow,Finset.coe_singleton] at hm1
    simp only [Set.mem_toFinset] at hm1
    exact hm1
  rw [Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow] at st
  have hk := lo.trans_lt st
  simp only [Finset.sum_const,smul_eq_mul] at hk
  omega

theorem joint_test (hB : M.IsBase B)
    (h : ∀ x ∈ M.E, ∃ S : Finset α, (S : Set α) ⊆ B ∧ S.card ≤ 2 ∧ x ∈ M.closure S)
    (hx : X ⊆ M.E) :
    M.Indep X ↔ M.Indep (X \ B) ∧ ∀ C ⊆ X, (C ∩ B).Nonempty →
      ∃ b ∈ B, ∃ x, C ∩ M.fundCocircuit b B = {x} := by
  refine ⟨fun hi => ⟨hi.sdiff _,fun C hc => joint_leaf hB h (hi.subset hc)⟩,?_⟩
  rintro ⟨hi, ht⟩
  apply (indep_iff_forall_subset_not_isCircuit hx).mpr
  intro C hc hC
  by_cases hn : (C ∩ B).Nonempty
  · obtain ⟨b,hb,x,hx'⟩ := ht C hc hn
    exact hC.inter_isCocircuit_ne_singleton (fundCocircuit_isCocircuit hb hB) hx'
  exact hC.dep.not_indep (hi.subset (fun x hxc => ⟨hc hxc,fun hxb => hn ⟨x,hxc,hxb⟩⟩))
end Joint

namespace FM
open Matroid Set
variable {α β : Type} {M : Matroid α}

def Leaf (S : α → Set β) (X : Set α) (U : Set β) : Prop :=
  ∃ v : β, ∃ x : α ⊕ β, extSet X U ∩ extSet {e | v ∈ S e} {v} = {x}

def Mixed (M : Matroid α) (S : α → Set β) (X : Set α) (U : Set β) : Prop :=
  M.Indep X ∧ ∀ Y ⊆ X, ∀ V ⊆ U, V.Nonempty → Leaf S Y V

@[simp] theorem mixed_empty_right (M : Matroid α) (S : α → Set β) (X : Set α) :
    Mixed M S X ∅ ↔ M.Indep X := by
  exact ⟨And.left,fun h => ⟨h,fun _ _ _ hv hn => (hn.mono hv).elim fun _ hh => hh.elim⟩⟩

theorem leaf_empty (S : α → Set β) {U : Set β} (hu : U.Nonempty) :
    Leaf S ∅ U := by
  obtain ⟨v,hv⟩ := hu
  refine ⟨v,Sum.inr v,?_⟩
  ext x
  cases x with
  | inl e => simp
  | inr w => simp [and_iff_right_of_imp (show w = v → w ∈ U from fun h => h.symm ▸ hv)]

theorem mixed_empty_left (M : Matroid α) (S : α → Set β) (U : Set β) :
    Mixed M S ∅ U := by
  refine ⟨M.empty_indep,fun Y hy V _ hv => ?_⟩
  rw [subset_empty_iff.mp hy]
  exact leaf_empty S hv

theorem mixed_singleton (M : Matroid α) (S : α → Set β) (e : α) (U : Set β) (hne : (S e).Nonempty) :
    Mixed M S {e} U ↔ M.Indep {e} ∧ ¬ S e ⊆ U := by
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨h,fun hs => ?_⟩
    · obtain ⟨v,x,hx⟩ := hc _ Subset.rfl _ hs hne
      have hx' := hx.symm.subset (mem_singleton x)
      have hv : v ∈ S e := by
        cases x with
        | inl a =>
          have ha := mem_singleton_iff.mp (left_mem_extSet.mp hx'.1)
          subst a
          have h₀ := left_mem_extSet.mp hx'.2; exact h₀
        | inr b =>
          have hb := mem_singleton_iff.mp (right_mem_extSet.mp hx'.2)
          subst b
          exact right_mem_extSet.mp hx'.1
      have h₁ : Sum.inl e = x := mem_singleton_iff.mp (hx.subset
        ⟨left_mem_extSet.mpr rfl,left_mem_extSet.mpr hv⟩)
      have h₂ : Sum.inr v = x := mem_singleton_iff.mp (hx.subset
        ⟨right_mem_extSet.mpr hv,right_mem_extSet.mpr rfl⟩)
      cases h₁.trans h₂.symm
  · rintro ⟨h,hn⟩
    refine ⟨h,fun Y hy V hv hp => ?_⟩
    by_cases he : e ∈ Y
    · obtain ⟨v,hvS,hvU⟩ := not_subset.mp hn
      have hvV : v ∉ V := fun h => hvU (hv h)
      rw [Subset.antisymm hy (singleton_subset_iff.mpr he)]
      refine ⟨v,Sum.inl e,?_⟩
      ext x
      cases x with
      | inl a => simp; rintro rfl; exact hvS
      | inr b => simp; rintro h rfl; exact hvV h
    · have hY : Y = ∅ := eq_empty_of_forall_notMem fun y h => he ((mem_singleton_iff.mp (hy h)) ▸ h)
      rw [hY]
      exact leaf_empty S hp

variable [Fintype α] [Fintype β]

theorem Rep.indep_extSet (R : Rep M β) (X : Set α) (U : Set β) :
    R.N.Indep (extSet X U) ↔ Mixed M R.supp X U := by
  by_cases hX : X ⊆ M.E
  · have hg : extSet X U ⊆ R.N.E := by
      rw [R.ground, extSet_subset]
      exact ⟨hX,subset_univ _⟩
    rw [Joint.joint_test R.base R.small hg, extSet_diff_joints, ← R.indep]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h Y hy V hv hne
      obtain ⟨_,⟨v,rfl⟩,x,hx⟩ := h (extSet Y V) (extSet_subset.mpr ⟨hy,hv⟩)
        (by rw [extSet_inter_joints]; exact hne.image _)
      rw [R.cocircuit_eq] at hx
      exact ⟨v,x,hx⟩
    · intro h Z hZ hn
      rw [← extSet_pre Z] at hZ hn ⊢
      rw [extSet_inter_joints] at hn
      obtain ⟨hy,hv⟩ := extSet_subset.mp hZ
      obtain ⟨v,x,hx⟩ := h _ hy _ hv (Set.image_nonempty.mp hn)
      exact ⟨Sum.inr v,right_joint _,x,by rw [R.cocircuit_eq];exact hx⟩
  · refine iff_of_false (fun hi => hX ?_) (fun hm => hX hm.1.subset_ground)
    have h := hi.subset_ground
    rw [R.ground,extSet_subset] at h
    exact h.1
end FM

namespace FM
open Matroid Set
variable {α : Type} [Fintype α] {M : Matroid α} {S : α → Set α} {J : Set α}
def Mix (M : Matroid α) (S : α → Set α) (J X U : Set α) := Mixed M S X U ∧ U ⊆ J
def TopMix (M : Matroid α) (S : α → Set α) (J X U : Set α) :=
  Mix M S J X U ∧ ∀ Y V, Mix M S J Y V → X ⊆ Y → U ⊆ V → Y ⊆ X ∧ V ⊆ U
def Aug (M : Matroid α) (S : α → Set α) (J : Set α) :=
  ∀ X U Y V, Mix M S J X U → ¬ TopMix M S J X U → TopMix M S J Y V →
    (∃ e ∈ Y \ X, Mix M S J (insert e X) U) ∨ (∃ e ∈ V \ U, Mix M S J X (insert e U))
def Models (N : Matroid (α ⊕ α)) (M : Matroid α) (S : α → Set α) (J : Set α) :=
  N.E = extSet M.E J ∧ ∀ X U, N.Indep (extSet X U) ↔ Mix M S J X U

omit [Fintype α] in
lemma top_mix {I : Set (α ⊕ α) → Prop} (h : ∀ X U, I (extSet X U) ↔ Mix M S J X U)
    (X U : Set α) : Maximal I (extSet X U) ↔ TopMix M S J X U := by
  constructor
  · rintro ⟨hi,hm⟩
    exact ⟨(h _ _).mp hi,fun Y V hv hx hu => extSet_subset.mp
      (hm ((h _ _).mpr hv) (extSet_subset.mpr ⟨hx,hu⟩))⟩
  rintro ⟨hi,hm⟩
  refine ⟨(h _ _).mpr hi,?_⟩
  intro Z hz hs
  rw [← extSet_pre Z] at hz hs ⊢
  exact extSet_subset.mpr (hm _ _ ((h _ _).mp hz) (extSet_subset.mp hs).1 (extSet_subset.mp hs).2)

omit [Fintype α] in
lemma aug_mix {I : Set (α ⊕ α) → Prop} (h : ∀ X U, I (extSet X U) ↔ Mix M S J X U) :
    Aug M S J ↔ ∀ ⦃A B⦄, I A → ¬ Maximal I A → Maximal I B → ∃ x ∈ B \ A, I (insert x A) := by
  have hin (e : α) (X U : Set α) : insert (Sum.inl e) (extSet X U) = extSet (insert e X) U :=
    by rw [extSet,extSet,image_insert_eq,insert_union]
  have hir (e : α) (X U : Set α) : insert (Sum.inr e) (extSet X U) = extSet X (insert e U) :=
    by rw [extSet,extSet,image_insert_eq,union_insert]
  constructor
  · intro ha A B hi hn hb
    rw [← extSet_pre A] at hi hn ⊢
    rw [← extSet_pre B] at hb ⊢
    rcases ha _ _ _ _ ((h _ _).mp hi) (mt (top_mix h _ _).mpr hn) ((top_mix h _ _).mp hb)
      with ⟨e,he,he'⟩|⟨e,he,he'⟩
    · exact ⟨Sum.inl e,by simpa using he,by rw [hin,h];exact he'⟩
    exact ⟨Sum.inr e,by simpa using he,by rw [hir,h];exact he'⟩
  intro ha X U Y V hi hn hb
  obtain ⟨e,he,he'⟩ := ha ((h X U).mpr hi) (mt (top_mix h _ _).mp hn) ((top_mix h Y V).mpr hb)
  cases e with
  | inl x => exact Or.inl ⟨x,by simpa using he,by rwa [hin,h] at he'⟩
  | inr y => exact Or.inr ⟨y,by simpa using he,by rwa [hir,h] at he'⟩

lemma aug_iff : Aug M S J ↔ ∃ N, Models N M S J := by
  let I := fun Z : Set (α ⊕ α) => Mix M S J (Sum.inl ⁻¹' Z) (Sum.inr ⁻¹' Z)
  have he : ∀ X U, I (extSet X U) ↔ Mix M S J X U := by
    intro X U
    have h₁ : Sum.inl ⁻¹' extSet X U = X := by ext; simp
    have h₂ : Sum.inr ⁻¹' extSet X U = U := by ext; simp
    unfold I
    rw [h₁,h₂]
  constructor
  · intro h
    have h0 : I ∅ := by simp [I,Mix]
    have hm : ∀ ⦃A B⦄, I B → A ⊆ B → I A := by
      intro A B hb ha
      exact ⟨⟨hb.1.1.subset (preimage_mono ha),fun Y hy V hv => hb.1.2 _
        (hy.trans (preimage_mono ha)) _ (hv.trans (preimage_mono ha))⟩,
        (preimage_mono ha).trans hb.2⟩
    have hg : ∀ Z, I Z → Z ⊆ extSet M.E J := by
      intro Z hz
      nth_rw 1 [← extSet_pre Z]
      exact extSet_subset.mpr ⟨hz.1.1.subset_ground,hz.2⟩
    have hh : ∃ n : ℕ, ∀ Z, I Z → Z.encard ≤ n := by
      refine ⟨(univ : Set (α ⊕ α)).ncard,fun Z _ => ?_⟩
      rw [(Set.toFinite _).cast_ncard_eq]
      exact encard_mono (subset_univ _)
    let N := IndepMatroid.ofBdd _ I h0 hm ((aug_mix he).mp h) hg hh
    exact ⟨N.matroid,rfl,fun X U => IndepMatroid.matroid_indep_iff.trans (he X U)⟩
  rintro ⟨N,_,hn⟩
  exact (aug_mix hn).mpr (Indep.exists_insert_of_not_maximal N)
end FM

namespace FM
open Matroid Set
variable {α β : Type} {M : Matroid α} {S : α → Set β} {X : Set α} {U V : Set β} {f : β → α}

def Once (H : Set α) (p : Prop) : Prop :=
  (p ∧ H = ∅) ∨ (¬p ∧ ∃ x, H = {x})

lemma leaf_iff : Leaf S X U ↔ ∃ v, Once (X ∩ {e | v ∈ S e}) (v ∈ U) := by
  constructor
  · rintro ⟨v,x,h⟩
    have ha : ∀ e, e ∈ X ∩ {e | v ∈ S e} ↔ Sum.inl e = x := by
      intro e
      simpa using Set.ext_iff.mp h (Sum.inl e)
    have hb : v ∈ U ↔ Sum.inr v = x := by simpa using Set.ext_iff.mp h (Sum.inr v)
    refine ⟨v,?_⟩
    cases x with
    | inl e => exact Or.inr ⟨by simp [hb],e,Set.ext fun t => by rw [ha];simp⟩
    | inr w =>
      have hv := h.symm.subset (mem_singleton (Sum.inr w))
      have he := mem_singleton_iff.mp (right_mem_extSet.mp hv.2)
      subst w
      exact Or.inl ⟨hb.mpr rfl,Set.ext fun e => by rw [ha];simp⟩
  rintro ⟨v,⟨hp,hh⟩|⟨hp,x,hh⟩⟩
  · refine ⟨v,Sum.inr v,?_⟩
    ext z
    cases z with
    | inl e => simpa using Set.ext_iff.mp hh e
    | inr w => simp;exact fun h => h.symm ▸ hp
  refine ⟨v,Sum.inl x,?_⟩
  ext z
  cases z with
  | inl e => simpa using Set.ext_iff.mp hh e
  | inr w => simp;exact fun h h' => hp (h' ▸ h)

lemma once_some {H : Set α} {p : Prop} (h : Once H p) : p ∨ H.Nonempty := by
  rcases h with h|⟨_,x,rfl⟩
  · exact Or.inl h.1
  exact Or.inr (singleton_nonempty x)

lemma leaf_move (hf : InjOn f V) (hs : ∀ e, S e ⊆ V) (hu : U ⊆ V) :
    Leaf (fun e => f '' S e) X (f '' U) ↔ Leaf S X U := by
  rw [leaf_iff,leaf_iff]
  have hm {W : Set β} {x : β} (hw : W ⊆ V) (hx : x ∈ V) :
      f x ∈ f '' W ↔ x ∈ W :=
    ⟨fun ⟨y,hy,he⟩ => hf (hw hy) hx he ▸ hy,mem_image_of_mem _⟩
  have ht (x) (hx : x ∈ V) :
      Once (X ∩ {e | f x ∈ f '' S e}) (f x ∈ f '' U) ↔ Once (X ∩ {e | x ∈ S e}) (x ∈ U) := by
    rw [hm hu hx,show {e | f x ∈ f '' S e} = {e | x ∈ S e} from Set.ext fun e => hm (hs e) hx]
  constructor
  · rintro ⟨y,h⟩
    have h' : y ∈ f '' V := by
      rcases once_some h with hy|⟨e,_,hy⟩
      · exact image_mono hu hy
      exact image_mono (hs e) hy
    obtain ⟨x,hx,rfl⟩ := h'
    exact ⟨x,(ht x hx).mp h⟩
  rintro ⟨x,h⟩
  have hx : x ∈ V := by
    rcases once_some h with hx|⟨e,_,hx⟩
    · exact hu hx
    exact hs e hx
  exact ⟨f x,(ht x hx).mpr h⟩

lemma mixed_move (hf : InjOn f V) (hs : ∀ e, S e ⊆ V) (hu : U ⊆ V) :
    Mixed M (fun e => f '' S e) X (f '' U) ↔ Mixed M S X U := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h Y hy W hw hn
    exact (leaf_move hf hs (hw.trans hu)).mp (h Y hy _ (image_mono hw) (hn.image f))
  intro h Y hy W hw hn
  obtain ⟨T,ht,rfl⟩ := subset_image_iff.mp hw
  exact (leaf_move hf hs (ht.trans hu)).mpr (h Y hy _ ht (image_nonempty.mp hn))

lemma map_ext (f : β → α) (X : Set α) (U : Set β) :
    Sum.map id f '' extSet X U = extSet X (f '' U) := by
  rw [extSet,extSet,image_union,image_image,image_image,image_image];rfl

variable [Fintype α] [Fintype β]

theorem Rep.aug (R : Rep M β) (hf : InjOn f (R.verts M.E)) :
    Aug M (fun e => f '' R.supp e) (f '' R.verts M.E) := by
  let Q := R.N ↾ extSet M.E (R.verts M.E)
  have hi : InjOn (Sum.map id f) Q.E := by
    rintro (x|x) hx (y|y) hy he <;> simp at he
    · exact he ▸ rfl
    exact congrArg Sum.inr (hf (right_mem_extSet.mp hx) (right_mem_extSet.mp hy) he)
  let N := Q.map _ hi
  have hg : N.E = extSet M.E (f '' R.verts M.E) := map_ext _ _ _
  refine aug_iff.mpr ⟨N,hg,fun X U => ?_⟩
  by_cases h : X ⊆ M.E ∧ U ⊆ f '' R.verts M.E
  · obtain ⟨W,hw,rfl⟩ := subset_image_iff.mp h.2
    have hq : extSet X W ⊆ Q.E := extSet_subset.mpr ⟨h.1,hw⟩
    have hs (e : α) : R.supp e ⊆ R.verts M.E := fun _ ht => R.supp_verts (R.star_subset _ ht) ht
    rw [← map_ext,show N = Q.map _ hi from rfl,map_image_indep_iff hq,
      Mix, and_iff_left h.2,mixed_move hf hs hw,← R.indep_extSet]
    exact ⟨And.left,fun ht => ⟨ht,hq⟩⟩
  refine iff_of_false (fun ht => h ?_) (fun ht => h ⟨ht.1.1.subset_ground,ht.2⟩)
  exact extSet_subset.mp (ht.subset_ground.trans_eq hg)

end FM

namespace FM
open Set Matroid
variable {α β : Type} [Fintype α] [Fintype β] {M : Matroid α}
  {L J : Set α} {S : α → Set α} {g : Prop}

def Valid (M : Matroid α) (L : Set α) (g : Prop) (J : Set α) (S : α → Set α) :=
  L ⊆ M.E ∧ (∀ e, S e ⊆ J ∧ (S e).ncard ≤ 2 ∧ (M.Indep {e} ↔ (S e).Nonempty)) ∧
  Aug M S J ∧ (∀ e ∈ L, ∃ j, S e = {j}) ∧
  (g → ∀ j ∈ J, ∀ X, M.Indep X → Mixed M S X {j})

def HasRep (M : Matroid α) (L : Set α) (g : Prop) :=
  L ⊆ M.E ∧ ∃ (β : Type) (_ : Fintype β) (R : Rep M β),
    (∀ e ∈ L, ∃ a, R.supp e = {a}) ∧ (g → R.Bal M.E)

theorem Rep.valid (R : Rep M β) {f : β → α} (hf : InjOn f (R.verts M.E))
    (hl : L ⊆ M.E) (hm : ∀ e ∈ L, ∃ a, R.supp e = {a}) (hg : g → R.Bal M.E) :
    Valid M L g (f '' R.verts M.E) (fun e => f '' R.supp e) := by
  have hs (e) : R.supp e ⊆ R.verts M.E := fun _ hv => R.supp_verts (R.star_subset _ hv) hv
  refine ⟨hl,fun e => ⟨image_mono (hs e),(ncard_image_le (Set.toFinite _)).trans
    (R.supp_ncard e),by simp only [R.supp_nonempty,image_nonempty]⟩,R.aug hf,?_,?_⟩
  · intro e he
    obtain ⟨a,ha⟩ := hm e he
    exact ⟨f a,by simp only [ha,image_singleton]⟩
  rintro h _ ⟨a,ha,rfl⟩ X hx
  rw [← image_singleton,mixed_move hf hs (singleton_subset_iff.mpr ha),← R.indep_extSet,
    extSet,image_singleton,union_singleton,
    ((R.indep X).mp hx).insert_indep_iff_of_notMem (by simp)]
  refine ⟨R.right_ground _,fun hv => ?_⟩
  have ht : a ∈ R.grounds M.E := R.grounds_mono hx.subset_ground hv
  rw [show R.grounds M.E = ∅ from hg h] at ht
  exact ht

theorem valid_sound (h : Valid M L g J S) : HasRep M L g := by
  classical
  obtain ⟨hl,hs,ha,hm,hg⟩ := h
  obtain ⟨N,hN,hi⟩ := aug_iff.mp ha
  have h₁ (X : Set α) : N.Indep (Sum.inl '' X) ↔ M.Indep X := by
    simpa only [Mix,extSet_empty_right,mixed_empty_right,and_iff_left (empty_subset J)]
      using hi X ∅
  have h₂ (U : Set α) (hu : U ⊆ J) : N.Indep (Sum.inr '' U) := by
    rw [← extSet_empty_left,hi]
    exact ⟨mixed_empty_left _ _ _,hu⟩
  have hcl (e : α) (he : e ∈ M.E) (U : Set α) (hu : U ⊆ J) :
      Sum.inl e ∈ N.closure (Sum.inr '' U) ↔ S e ⊆ U := by
    have hgnd : Sum.inl e ∈ N.E := by simp [hN,he]
    have hin : N.Indep (insert (Sum.inl e) (Sum.inr '' U)) ↔ ¬ S e ⊆ U := by
      rw [← singleton_union,← image_singleton,← extSet,hi,Mix,and_iff_left hu]
      by_cases hn : (S e).Nonempty
      · rw [mixed_singleton M S e U hn,and_iff_right ((hs e).2.2.mpr hn)]
      exact iff_of_false (fun h => hn ((hs e).2.2.mp h.1))
        (fun h => h ((not_nonempty_iff_eq_empty.mp hn).subset.trans (empty_subset U)))
    rw [(h₂ U hu).insert_indep_iff_of_notMem (by simp),mem_sdiff,and_iff_right hgnd] at hin
    exact not_iff_not.mp hin
  let j : J → α ⊕ α := fun x => Sum.inr x.val
  have hj : range j = Sum.inr '' J := by
    change range (Sum.inr ∘ (Subtype.val : J → α)) = _
    rw [range_comp,Subtype.range_coe]
  have hj' (U : Set J) : j '' U = Sum.inr '' (Subtype.val '' U) := by rw [image_image]
  have hp : Presentation M N Sum.inl j := by
    refine ⟨?_,Sum.inr_injective.comp Subtype.val_injective,fun e he => by simp [hN,he],?_,?_⟩
    · rw [hj]
      apply (h₂ J Subset.rfl).isBase_of_ground_subset_closure
      rintro (e|x) he
      · rw [hN,left_mem_extSet] at he
        exact (hcl e he _ Subset.rfl).mpr (hs e).1
      rw [hN,right_mem_extSet] at he
      exact N.subset_closure _ (h₂ J Subset.rfl).subset_ground (mem_image_of_mem _ he)
    · intro X _
      rw [h₁,and_iff_left Sum.inl_injective.injOn]
    intro e he
    have heq : Subtype.val '' ((Subtype.val : J → α) ⁻¹' S e) = S e :=
      image_preimage_eq_of_subset (by rw [Subtype.range_coe];exact (hs e).1)
    refine ⟨Subtype.val ⁻¹' S e,?_,?_⟩
    · rw [← ncard_image_of_injective _ Subtype.val_injective,heq]
      exact (hs e).2.1
    rw [hj',heq,hcl _ he _ (hs e).1]
  obtain ⟨R,hr,hv⟩ := hp.rep
  refine ⟨hl,J,inferInstance,R,?_,?_⟩
  · intro e he
    obtain ⟨x,hx⟩ := hm e he
    have hxJ := (hs e).1 (hx.symm.subset (mem_singleton x))
    let y : J := ⟨x,hxJ⟩
    have hy (U : Set J) : R.supp e ⊆ U ↔ y ∈ U := by
      rw [hr e (hl he),hj',hcl _ (hl he) _ (by rintro _ ⟨w,_,rfl⟩;exact w.property),
        hx,singleton_subset_iff]
      exact ⟨fun ⟨w,hw,he⟩ => (show w = y from Subtype.ext he) ▸ hw,fun h => ⟨y,h,rfl⟩⟩
    exact ⟨y,Subset.antisymm ((hy _).mpr rfl) (singleton_subset_iff.mpr ((hy _).mp Subset.rfl))⟩
  intro h
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨B,hB⟩ := M.exists_isBase
  have ht := (hi B {x.val}).mpr ⟨hg h x.val x.property B hB.indep,singleton_subset_iff.mpr x.property⟩
  rw [extSet,image_singleton,union_singleton,
    ((h₁ B).mpr hB.indep).insert_indep_iff_of_notMem (by simp)] at ht
  apply ht.2
  refine closure_subset_closure_of_subset_closure ?_ ((hv x).mp hx)
  rintro _ ⟨e,he,rfl⟩
  by_contra hn
  have he' : Sum.inl e ∈ N.E := by simp [hN,he]
  have hi' := ((h₁ B).mpr hB.indep).insert_indep_iff_of_notMem (e := Sum.inl e)
    (fun h => hn (N.subset_closure _ ((h₁ B).mpr hB.indep).subset_ground h))
  have hi'' := hi'.mpr ⟨he',hn⟩
  rw [← image_insert_eq,h₁] at hi''
  exact hn (N.subset_closure _ ((h₁ B).mpr hB.indep).subset_ground
    (mem_image_of_mem _ (hB.mem_of_insert_indep hi'')))

end FM

namespace FM
open Matroid Set
variable {α : Type} [Fintype α] {M : Matroid α} {g : Prop} {L : Set α}

def Test (M : Matroid α) (L : Set α) (g : Prop) :=
  ∃ J U p q O B P A Z, Valid M L g J (Decode M U p q O B P A Z J)

theorem test_iff (h : Three M) (hb : 2 ≤ M.E.ncard) : Test M L g ↔ HasRep M L g := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,ht⟩
    exact valid_sound ht
  rintro ⟨hl,β,_,R,hm,hg⟩
  obtain ⟨f,hf,U,p,q,O,B,P,A,Z,he⟩ := R.describe h hb
  exact ⟨_,U,p,q,O,B,P,A,Z,he ▸ R.valid hf hl hm hg⟩

theorem test_marked (h : Three M) (hb : 2 ≤ M.E.ncard) : Test M L False ↔ Marked M L := by
  rw [test_iff h hb]
  simp [HasRep,Marked]

theorem test_graphic (h : Three M) (hb : 2 ≤ M.E.ncard) : Test M ∅ True ↔ Graphic M := by
  rw [test_iff h hb]
  constructor
  · rintro ⟨_,β,i,R,_,hh⟩
    exact ⟨β,i,R,fun v hv => (show v ∈ R.grounds M.E from hv) |>
      fun ht => (show v ∈ (∅ : Set β) from (show R.grounds M.E = ∅ from hh trivial) ▸ ht)⟩
  rintro ⟨β,i,R,hg⟩
  exact ⟨empty_subset _,β,i,R,by simp,fun _ => eq_empty_of_forall_notMem hg⟩
end FM

namespace FM
open Matroid Set
variable {α : Type} [Fintype α] {M : Matroid α} {X Y : Set α}

lemma part_syn : Part M X Y ↔ Y ⊆ X ∧ ∃ A B, M.IsBasis A (M.E ∩ Y) ∧
    M.IsBasis B (M.E ∩ (X \ Y)) ∧ M.IsBasis (A ∪ B) (M.E ∩ X) := by
  have hr (T) : rk M (M.E ∩ T) = rk M T := congrArg ENat.toNat (M.eRk_ground_inter T)
  have hk {A T} (ha : M.IsBasis A (M.E ∩ T)) : rk M T = A.ncard :=
    (hr _).symm.trans (rk_basis ha)
  have hd {A B} (ha : M.IsBasis A (M.E ∩ Y)) (hb : M.IsBasis B (M.E ∩ (X \ Y))) :
      (A ∪ B).ncard = rk M Y + rk M (X \ Y) := by
    rw [hk ha,hk hb,ncard_union_eq (disjoint_sdiff_right.mono
      (ha.subset.trans inter_subset_right) (hb.subset.trans inter_subset_right))]
  unfold Part
  apply and_congr_right
  intro hs
  constructor
  · intro h
    obtain ⟨A,ha⟩ := M.exists_isBasis (M.E ∩ Y) inter_subset_left
    obtain ⟨B,hb⟩ := M.exists_isBasis (M.E ∩ (X \ Y)) inter_subset_left
    have ht : M.E ∩ X ⊆ M.closure (A ∪ B) := by
      rw [show M.E ∩ X = M.E ∩ Y ∪ M.E ∩ (X \ Y) by rw [← inter_union_distrib_left,union_sdiff_cancel hs]]
      exact union_subset (ha.subset_closure.trans (M.closure_mono subset_union_left))
        (hb.subset_closure.trans (M.closure_mono subset_union_right))
    have hu : M.Indep (A ∪ B) := by
      rw [rk_indep,hd ha hb,← h,← hr X]
      exact Nat.le_antisymm ((rk_le_card M (A ∪ B)).trans_eq ((hd ha hb).trans (h.symm.trans (hr X).symm)))
        (rk_le_of_covered ht)
    exact ⟨A,B,ha,hb,hu.isBasis_of_subset_of_subset_closure
      (union_subset (ha.subset.trans (inter_subset_inter_right _ hs))
        (hb.subset.trans (inter_subset_inter_right _ sdiff_subset))) ht⟩
  rintro ⟨A,B,ha,hb,hc⟩
  exact (hk hc).trans (hd ha hb)

lemma hyp_syn : Hyp M X ↔ (M.E \ X).Nonempty ∧
    ∃ I, M.IsBasis I X ∧ ∀ e ∈ M.E \ X, M.IsBasis (insert e I) M.E := by
  constructor
  · rintro ⟨hx,he,hr⟩
    have hn : (M.E \ X).Nonempty := by
      by_contra hn
      have := rk_mono M (sdiff_eq_empty.mp (not_nonempty_iff_eq_empty.mp hn))
      omega
    obtain ⟨I,hI⟩ := M.exists_isBasis X hx
    refine ⟨hn,I,hI,fun e he' => ?_⟩
    have hi : e ∉ I := fun h => he'.2 (hI.subset h)
    have ht := (hI.indep.insert_indep_iff_of_notMem hi).mpr
      (show e ∈ M.E \ M.closure I by rwa [hI.closure_eq_closure,he])
    apply (ht.isBase_of_eRk_ge (Set.toFinite _) ?_).isBasis_ground
    rw [← M.eRk_ground,← coe_rk,← coe_rk,← hr,rk_basis hI,rk_indep.mp ht,ncard_insert_of_notMem hi]
  rintro ⟨⟨e,he⟩,I,hI,h⟩
  refine ⟨hI.subset_ground,Subset.antisymm ?_ (M.subset_closure _ hI.subset_ground),?_⟩
  · intro x hx
    by_contra hn
    have hh := (h x ⟨M.closure_subset_ground X hx,hn⟩).indep
    exact ((hI.indep.insert_indep_iff_of_notMem
      (fun h => hn (hI.subset h))).mp hh).2 (hI.closure_eq_closure.symm.subset hx)
  rw [rk_basis hI,rk_basis (h e he),ncard_insert_of_notMem (fun h => he.2 (hI.subset h))]
end FM

namespace FM.Logic
open OMA.S_arxiv_2005_04526 Set
structure World where
  n : ℕ
  M : Matroid (Fin n)
abbrev E (w : World) := Fin w.n
abbrev S (w : World) := Set (E w)
structure Ctx where
  k : ℕ
  A : World → Type
  env : ∀ w, A w → Fin k → S w
abbrev Term (Γ : Ctx) (T : World → Sort _) := ∀ w, Γ.A w → T w
abbrev Pr (Γ : Ctx) := Term Γ (fun _ => Prop)
structure Sub (Γ Δ : Ctx) where
  get : ∀ w, Δ.A w → Γ.A w
  ix : Fin Γ.k → Fin Δ.k
  ok : ∀ w a i, Δ.env w a (ix i) = Γ.env w (get w a) i
variable {Γ Δ Θ : Ctx} {T : World → Type} {k l : ℕ}

def Ctx.add (Γ : Ctx) (T : World → Type) (f : ∀ w, T w → S w) : Ctx where
  k := Γ.k + 1
  A w := Γ.A w × T w
  env w a := Fin.cons (f w a.2) (Γ.env w a.1)
abbrev Ctx.s (Γ : Ctx) := Γ.add S (fun _ => id)
abbrev Ctx.e (Γ : Ctx) := Γ.add E (fun _ x => {x})

def prev (Γ : Ctx) (f : ∀ w, T w → S w) : Sub Γ (Γ.add T f) where
  get _ a := a.1
  ix := Fin.succ
  ok _ _ _ := by simp [Ctx.add]
abbrev ps (Γ : Ctx) : Sub Γ Γ.s := prev Γ (fun _ => id)
abbrev pe (Γ : Ctx) : Sub Γ Γ.e := prev Γ (fun _ x => {x})

def shift (r : Fin k → Fin l) : Fin (k+1) → Fin (l+1) := Fin.cons 0 (Fin.succ ∘ r)
def rename {k l : ℕ} (r : Fin k → Fin l) : MSO k → MSO l
  | .independent i => .independent (r i)
  | .subset i j => .subset (r i) (r j)
  | .neg p => .neg (rename r p)
  | .conj p q => .conj (rename r p) (rename r q)
  | .existsSet p => .existsSet (rename (shift r) p)

theorem sat_rename (w : World) (p : MSO k) (r : Fin k → Fin l)
    (a : Fin k → S w) (b : Fin l → S w) (h : ∀ i, b (r i) = a i) :
    Satisfies w.M b (rename r p) ↔ Satisfies w.M a p := by
  induction p generalizing l with
  | independent i => simp [rename,Satisfies,h]
  | subset i j => simp [rename,Satisfies,h]
  | neg p ih => rw [rename,Satisfies,Satisfies,ih r a b h]
  | conj p q ih jh => rw [rename,Satisfies,Satisfies,ih r a b h,jh r a b h]
  | existsSet p ih =>
    rw [rename,Satisfies,Satisfies]
    refine exists_congr fun X => ih (shift r) _ _ ?_
    intro i
    cases i using Fin.cases <;> simp [shift,h]

def Sub.up (r : Sub Γ Δ) (f : ∀ w, T w → S w) : Sub (Γ.add T f) (Δ.add T f) where
  get w a := (r.get w a.1,a.2)
  ix := shift r.ix
  ok w a i := by cases i using Fin.cases <;> simp [Ctx.add,shift,r.ok]

def D (p : Pr Γ) : Prop :=
  ∃ φ : MSO Γ.k, ∀ w a, Satisfies w.M (Γ.env w a) φ ↔ p w a
variable {p q : Pr Γ}
theorem D.sub (h : D p) (r : Sub Γ Δ) : D (Γ := Δ) (fun w a => p w (r.get w a)) := by
  obtain ⟨f,h⟩ := h
  exact ⟨rename r.ix f,fun w a => (sat_rename w f r.ix _ _ (r.ok w a)).trans (h _ _)⟩
theorem D.neg (hp : D p) : D (Γ := Γ) (fun w a => ¬ p w a) := by
  obtain ⟨f,h⟩ := hp
  exact ⟨.neg f,fun w a => by rw [Satisfies,h]⟩
theorem D.and (hp : D p) (hq : D q) : D (Γ := Γ) (fun w a => p w a ∧ q w a) := by
  obtain ⟨f,h⟩ := hp
  obtain ⟨g,i⟩ := hq
  exact ⟨.conj f g,fun w a => by rw [Satisfies,h,i]⟩
theorem D.congr (hp : D p) (h : ∀ w a, p w a ↔ q w a) : D q := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f,fun w a => (hf w a).trans (h w a)⟩
theorem D.or (hp : D p) (hq : D q) : D (Γ := Γ) (fun w a => p w a ∨ q w a) :=
  (hp.neg.and hq.neg).neg.congr (by intro w a;tauto)
theorem D.imp (hp : D p) (hq : D q) : D (Γ := Γ) (fun w a => p w a → q w a) :=
  (hp.neg.or hq).congr (by simp [imp_iff_not_or])
theorem D.iff (hp : D p) (hq : D q) : D (Γ := Γ) (fun w a => p w a ↔ q w a) :=
  ((hp.imp hq).and (hq.imp hp)).congr (by simp [iff_iff_implies_and_implies])
theorem D.ex {P : ∀ w, Γ.A w → S w → Prop}
    (h : D (Γ := Γ.s) (fun w a => P w a.1 a.2)) :
    D (Γ := Γ) (fun w a => ∃ X, P w a X) := by
  obtain ⟨f,hf⟩ := h
  change MSO (Γ.k+1) at f
  exact ⟨.existsSet f,fun w a => by rw [Satisfies];exact exists_congr fun X => hf w (a,X)⟩
theorem D.all {P : ∀ w, Γ.A w → S w → Prop}
    (h : D (Γ := Γ.s) (fun w a => P w a.1 a.2)) :
    D (Γ := Γ) (fun w a => ∀ X, P w a X) :=
  (D.ex (P := fun w a x => ¬ P w a x) h.neg).neg.congr (by simp)
theorem raw (i j : Fin Γ.k) :
    D (Γ := Γ) (fun w a => Γ.env w a i ⊆ Γ.env w a j) :=
  ⟨.subset i j,fun w a => by rw [Satisfies]⟩
theorem rawEq (i j : Fin Γ.k) :
    D (Γ := Γ) (fun w a => Γ.env w a i = Γ.env w a j) :=
  ((raw i j).and (raw j i)).congr (fun _ _ => Set.Subset.antisymm_iff.symm)

end FM.Logic

namespace FM.Logic
open OMA.S_arxiv_2005_04526 Set
variable {Γ Δ : Ctx}
def DS (X : Term Γ S) := D (Γ := Γ.s) (fun w a => a.2 = X w a.1)
def DE (x : Term Γ E) := DS (Γ := Γ) (fun w a => {x w a})
variable {X Y : Term Γ S} {x y : Term Γ E}

theorem DS.sub (h : DS X) (r : Sub Γ Δ) : DS (Γ := Δ) (fun w a => X w (r.get w a)) :=
  D.sub h (r.up (fun _ => id))
theorem DE.sub (h : DE x) (r : Sub Γ Δ) : DE (Γ := Δ) (fun w a => x w (r.get w a)) :=
  DS.sub h r
theorem vset (Γ : Ctx) : DS (Γ := Γ.s) (fun _ a => a.2) :=
  rawEq (Γ := Γ.s.s) (0 : Fin (Γ.k+2)) (Fin.succ (0 : Fin (Γ.k+1)))
theorem vel (Γ : Ctx) : DE (Γ := Γ.e) (fun _ a => a.2) :=
  rawEq (Γ := Γ.e.s) (0 : Fin (Γ.k+2)) (Fin.succ (0 : Fin (Γ.k+1)))

theorem DS.inc (h : DS X) (i : DS Y) : D (Γ := Γ) (fun w a => X w a ⊆ Y w a) := by
  have h₁ : D (Γ := Γ.s.s) (fun w a => a.2 = Y w a.1.1 ∧ a.1.2 ⊆ a.2) :=
    D.and (i.sub (ps Γ)) (raw (Γ := Γ.s.s) (Fin.succ (0 : Fin (Γ.k+1))) (0 : Fin (Γ.k+2)))
  have h₂ := D.ex (Γ := Γ.s) (P := fun w a B => B = Y w a.1 ∧ a.2 ⊆ B) h₁
  exact (D.ex (Γ := Γ) (P := fun w a A => A = X w a ∧ ∃ B, B = Y w a ∧ A ⊆ B)
    (D.and h h₂)).congr (by simp)

theorem DS.eq (h : DS X) (i : DS Y) : D (Γ := Γ) (fun w a => X w a = Y w a) :=
  ((h.inc i).and (i.inc h)).congr (fun _ _ => Subset.antisymm_iff.symm)
theorem DE.mem (h : DE x) (i : DS X) : D (Γ := Γ) (fun w a => x w a ∈ X w a) :=
  (DS.inc h i).congr (fun _ _ => singleton_subset_iff)
theorem DE.eq (h : DE x) (i : DE y) : D (Γ := Γ) (fun w a => x w a = y w a) :=
  (DS.eq h i).congr (fun _ _ => singleton_eq_singleton_iff)
theorem DS.ne (h : DS X) : D (Γ := Γ) (fun w a => (X w a).Nonempty) := by
  have hi := D.all (Γ := Γ) (P := fun w a Y => X w a ⊆ Y)
    ((h.sub (ps Γ)).inc (vset Γ))
  refine hi.neg.congr ?_
  intro w a
  rw [nonempty_iff_ne_empty]
  exact not_congr ⟨fun h => subset_empty_iff.mp (h ∅),fun h => by simp [h]⟩

theorem DS.one (h : DS X) : D (Γ := Γ) (fun w a => ∃ e, X w a = {e}) := by
  have hi : D (Γ := Γ) (fun w a => ∀ T : S w, T ⊆ X w a → T.Nonempty → T = X w a) := by
    apply D.all
    exact ((vset Γ).inc (h.sub (ps Γ))).imp
      ((vset Γ).ne.imp ((vset Γ).eq (h.sub (ps Γ))))
  refine (h.ne.and hi).congr ?_
  intro w a
  constructor
  · rintro ⟨⟨e,he⟩,ht⟩
    exact ⟨e,(ht _ (singleton_subset_iff.mpr he) (singleton_nonempty _)).symm⟩
  rintro ⟨e,he⟩
  rw [he]
  refine ⟨singleton_nonempty _,fun T ht hn => ?_⟩
  obtain ⟨x,hx⟩ := hn
  exact Subset.antisymm ht (singleton_subset_iff.mpr (mem_singleton_iff.mp (ht hx) ▸ hx))

theorem D.ee {P : ∀ w, Γ.A w → E w → Prop}
    (h : D (Γ := Γ.e) (fun w a => P w a.1 a.2)) :
    D (Γ := Γ) (fun w a => ∃ x, P w a x) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := (vset Γ).one
  change MSO (Γ.k+1) at f g
  refine ⟨.existsSet (.conj g f),fun w a => ?_⟩
  rw [Satisfies]
  constructor
  · rintro ⟨X,hX⟩
    rw [Satisfies] at hX
    obtain ⟨x,rfl⟩ := (hg w (a,X)).mp hX.1
    exact ⟨x,(hf w (a,x)).mp hX.2⟩
  rintro ⟨x,hx⟩
  refine ⟨{x},?_⟩
  rw [Satisfies]
  exact ⟨(hg w (a,{x})).mpr ⟨x,rfl⟩,(hf w (a,x)).mpr hx⟩

theorem D.ea {P : ∀ w, Γ.A w → E w → Prop}
    (h : D (Γ := Γ.e) (fun w a => P w a.1 a.2)) :
    D (Γ := Γ) (fun w a => ∀ x, P w a x) :=
  (D.ee (P := fun w a x => ¬ P w a x) h.neg).neg.congr (by simp)

theorem build (h : D (Γ := Γ.e) (fun w a => a.2 ∈ X w a.1)) : DS X := by
  unfold DS
  have he : D (Γ := Γ.s) (fun w a => ∀ x, x ∈ a.2 ↔ x ∈ X w a.1) := by
    apply D.ea
    exact ((vel _).mem ((vset Γ).sub (pe Γ.s))).iff (h.sub ((ps Γ).up (fun _ x => {x})))
  exact he.congr (fun _ _ => Set.ext_iff.symm)

end FM.Logic

namespace FM.Logic
open Set
variable {Γ : Ctx} {X Y : Term Γ S} {x : Term Γ E} {p : Pr Γ}

theorem D.s (h : D p) : D (Γ := Γ.s) (fun w a => p w a.1) := h.sub (ps Γ)
theorem D.e (h : D p) : D (Γ := Γ.e) (fun w a => p w a.1) := h.sub (pe Γ)
theorem DS.s (h : DS X) : DS (Γ := Γ.s) (fun w a => X w a.1) := h.sub (ps Γ)
theorem DS.e (h : DS X) : DS (Γ := Γ.e) (fun w a => X w a.1) := h.sub (pe Γ)
theorem DE.s (h : DE x) : DE (Γ := Γ.s) (fun w a => x w a.1) := h.sub (ps Γ)
theorem DE.e (h : DE x) : DE (Γ := Γ.e) (fun w a => x w a.1) := h.sub (pe Γ)
theorem DE.one (h : DE x) : DS (Γ := Γ) (fun w a => {x w a}) := h

theorem DS.union (h : DS X) (i : DS Y) : DS (Γ := Γ) (fun w a => X w a ∪ Y w a) :=
  build (((vel Γ).mem h.e).or ((vel Γ).mem i.e))
theorem DS.inter (h : DS X) (i : DS Y) : DS (Γ := Γ) (fun w a => X w a ∩ Y w a) :=
  build (((vel Γ).mem h.e).and ((vel Γ).mem i.e))
theorem DS.diff (h : DS X) (i : DS Y) : DS (Γ := Γ) (fun w a => X w a \ Y w a) :=
  build (((vel Γ).mem h.e).and ((vel Γ).mem i.e).neg)
theorem DS.insert (h : DS X) (i : DE x) : DS (Γ := Γ) (fun w a => insert (x w a) (X w a)) :=
  build (((vel Γ).eq i.e).or ((vel Γ).mem h.e))
theorem DS.disj (h : DS X) (i : DS Y) : D (Γ := Γ) (fun w a => Disjoint (X w a) (Y w a)) :=
  (h.inter i).ne.neg.congr (fun _ _ => not_nonempty_iff_eq_empty.trans disjoint_iff_inter_eq_empty.symm)
theorem DS.zero (Γ : Ctx) : DS (Γ := Γ) (fun _ _ => ∅) :=
  (vset Γ).ne.neg.congr (fun _ _ => not_nonempty_iff_eq_empty)
theorem DS.ge (h : DS X) (n : ℕ) : D (Γ := Γ) (fun w a => n ≤ (X w a).ncard) := by
  induction n generalizing Γ with
  | zero => exact (h.eq h).congr (by simp)
  | succ n ih =>
    have ht : D (Γ := Γ) (fun w a => ∃ y ∈ X w a, n ≤ (X w a \ {y}).ncard) := by
      apply D.ee
      exact ((vel Γ).mem h.e).and (ih (h.e.diff (vel Γ).one))
    refine ht.congr fun w a => ?_
    constructor
    · rintro ⟨y,hy,hh⟩
      have := ncard_sdiff_singleton_add_one hy
      omega
    intro hn
    obtain ⟨y,hy⟩ := (ncard_pos (toFinite (X w a))).mp (by omega)
    have := ncard_sdiff_singleton_add_one hy
    exact ⟨y,hy,by omega⟩
theorem DS.le (h : DS X) (n : ℕ) : D (Γ := Γ) (fun w a => (X w a).ncard ≤ n) :=
  (h.ge (n+1)).neg.congr (by intro _ _;omega)
theorem DS.card (h : DS X) (n : ℕ) : D (Γ := Γ) (fun w a => (X w a).ncard = n) :=
  ((h.le n).and (h.ge n)).congr (by intro _ _;omega)
end FM.Logic

namespace FM.Logic
open Matroid Set OMA.S_arxiv_2005_04526

abbrev Mat (w : World) := Matroid (E w)
variable {Γ Δ : Ctx} {X Y : Term Γ S} {m : Term Γ Mat}
def DM (m : Term Γ Mat) :=
  DS (Γ := Γ) (fun w a => (m w a).E) ∧ D (Γ := Γ.s) (fun w a => (m w a.1).Indep a.2)
theorem DM.ext (hE : DS (Γ := Γ) (fun w a => (m w a).E))
    (hi : D (Γ := Γ.s) (fun w a => (m w a.1).Indep a.2)) : DM m := ⟨hE,hi⟩
theorem DM.gr (h : DM m) : DS (Γ := Γ) (fun w a => (m w a).E) := h.1
theorem DM.sub (h : DM m) (r : Sub Γ Δ) : DM (Γ := Δ) (fun w a => m w (r.get w a)) :=
  ⟨h.1.sub r,h.2.sub (r.up (fun _ => id))⟩
theorem DM.s (h : DM m) : DM (Γ := Γ.s) (fun w a => m w a.1) := h.sub (ps Γ)
theorem DM.e (h : DM m) : DM (Γ := Γ.e) (fun w a => m w a.1) := h.sub (pe Γ)
theorem DM.ind (h : DM m) (hx : DS X) : D (Γ := Γ) (fun w a => (m w a).Indep (X w a)) :=
  (D.ex (Γ := Γ) (P := fun w a Y => Y = X w a ∧ (m w a).Indep Y) (D.and hx h.2)).congr (by simp)
theorem DM.basis (h : DM m) (hx : DS X) (hy : DS Y) :
    D (Γ := Γ) (fun w a => (m w a).IsBasis (X w a) (Y w a)) := by
  have ht : D (Γ := Γ) (fun w a => ∀ Z, (m w a).Indep Z → X w a ⊆ Z → Z ⊆ Y w a → X w a = Z) := by
    apply D.all
    have z := vset Γ
    exact (h.s.ind z).imp ((hx.s.inc z).imp ((z.inc hy.s).imp (hx.s.eq z)))
  exact (((h.ind hx).and ((hx.inc hy).and ht)).and (hy.inc h.gr)).congr
    (fun _ _ => isBasis_iff'.symm)
end FM.Logic

namespace FM.Logic
open Set
variable {Γ : Ctx} {ι : Type} [Fintype ι] {P : ∀ w, Γ.A w → ι → Prop}
theorem D.fixed (Γ : Ctx) (p : Prop) : D (Γ := Γ) (fun _ _ => p) := by
  have h := (DS.zero Γ).ne
  by_cases hh : p
  · exact h.neg.congr (by simp [hh])
  exact h.congr (by simp [hh])
theorem D.any (h : ∀ i : ι, D (Γ := Γ) (fun w a => P w a i)) :
    D (Γ := Γ) (fun w a => ∃ i, P w a i) := by
  classical
  suffices ∀ I : Finset ι, D (Γ := Γ) (fun w a => ∃ i ∈ I, P w a i) from
    (this Finset.univ).congr (by simp)
  intro I
  induction I using Finset.induction_on with
  | empty => exact (D.fixed Γ False).congr (by simp)
  | @insert i I _ ih => exact ((h i).or ih).congr (by simp)
theorem D.each (h : ∀ i : ι, D (Γ := Γ) (fun w a => P w a i)) :
    D (Γ := Γ) (fun w a => ∀ i, P w a i) :=
  (D.any (P := fun w a i => ¬ P w a i) (fun i => (h i).neg)).neg.congr (by simp)

def Sub.refl (Γ : Ctx) : Sub Γ Γ where
  get _ := id
  ix := id
  ok _ _ _ := rfl
def Sub.comp {Γ Δ Θ : Ctx} (r : Sub Γ Δ) (s : Sub Δ Θ) : Sub Γ Θ where
  get w a := r.get w (s.get w a)
  ix := s.ix ∘ r.ix
  ok _ _ _ := (s.ok _ _ _).trans (r.ok _ _ _)
end FM.Logic

namespace FM.Logic
open Set
variable {Γ : Ctx} {ι : Type}
theorem D.partTuple (I : Finset ι) {P : ∀ w, Γ.A w → (ι → S w) → Prop}
    (h : ∀ {Δ : Ctx} (r : Sub Γ Δ) (U : ∀ w, Δ.A w → ι → S w),
      (∀ i, DS (Γ := Δ) (fun w a => U w a i)) → D (Γ := Δ) (fun w a => P w (r.get w a) (U w a))) :
    D (Γ := Γ) (fun w a => ∃ U, (∀ i ∉ I, U i = ∅) ∧ P w a U) := by
  classical
  induction I using Finset.induction_on generalizing Γ with
  | empty =>
    refine (h (Sub.refl Γ) (fun _ _ _ => ∅) (fun _ => DS.zero Γ)).congr ?_
    intro w a
    exact ⟨fun h => ⟨_,by simp,h⟩,fun ⟨U,hu,h⟩ => (show U = fun _ => ∅ from
      funext fun i => hu i (by simp)) ▸ h⟩
  | @insert i I hi ih =>
    let Q := fun w (a : Γ.s.A w) (U : ι → S w) => P w a.1 (Function.update U i a.2)
    have hQ : D (Γ := Γ.s) (fun w a => ∃ U, (∀ j ∉ I, U j = ∅) ∧ Q w a U) := by
      apply ih
      intro Δ r U hu
      refine h ((ps Γ).comp r) (fun w a => Function.update (U w a) i (r.get w a).2) ?_
      intro j
      by_cases h : j = i
      · subst j
        simp only [Function.update_self]
        exact (vset Γ).sub r
      simp only [Function.update_of_ne h]
      exact hu j
    refine (D.ex (Γ := Γ) (P := fun w a X =>
      ∃ U, (∀ j ∉ I, U j = ∅) ∧ Q w (a,X) U) hQ).congr ?_
    intro w a
    constructor
    · rintro ⟨X,U,hu,hp⟩
      refine ⟨Function.update U i X,?_,hp⟩
      intro j hj
      simp at hj
      rw [Function.update_of_ne hj.1,hu j hj.2]
    rintro ⟨U,hu,hp⟩
    refine ⟨U i,Function.update U i ∅,?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · simp [he]
      rw [Function.update_of_ne he,hu j (by simp [he,hj])]
    simpa [Q] using hp

theorem D.tuple [Fintype ι] {P : ∀ w, Γ.A w → (ι → S w) → Prop}
    (h : ∀ {Δ : Ctx} (r : Sub Γ Δ) (U : ∀ w, Δ.A w → ι → S w),
      (∀ i, DS (Γ := Δ) (fun w a => U w a i)) → D (Γ := Δ) (fun w a => P w (r.get w a) (U w a))) :
    D (Γ := Γ) (fun w a => ∃ U, P w a U) :=
  (D.partTuple Finset.univ h).congr (by simp)

end FM.Logic

namespace FM.Logic
open Matroid Set
variable {Γ : Ctx} {m : Term Γ Mat} {X Y U I F T : Term Γ S}

theorem DM.part (h : DM m) (hx : DS X) (hy : DS Y) :
    D (Γ := Γ) (fun w a => Part (m w a) (X w a) (Y w a)) := by
  simp only [part_syn]
  apply D.and (hy.inc hx)
  apply D.ex
  apply D.ex
  have A := (vset Γ).s
  have B := vset Γ.s
  have H := h.s.s
  exact (H.basis A (H.gr.inter hy.s.s)).and ((H.basis B
    (H.gr.inter (hx.diff hy).s.s)).and (H.basis (A.union B) (H.gr.inter hx.s.s)))

theorem DM.hyp (h : DM m) (hx : DS X) :
    D (Γ := Γ) (fun w a => Hyp (m w a) (X w a)) := by
  simp only [hyp_syn]
  apply D.and (h.gr.diff hx).ne
  apply D.ex
  apply D.and (h.s.basis (vset Γ) hx.s)
  apply D.ea
  exact ((vel Γ.s).mem (h.gr.diff hx).s.e).imp
    (h.s.e.basis ((vset Γ).e.insert (vel _)) h.s.e.gr)

theorem DM.hit (h : DM m) (hx : DS X) (hu : DS U) (hf : DS F) :
    D (Γ := Γ) (fun w a => Hit (m w a) (X w a) (U w a) (F w a)) := by
  unfold Hit
  apply D.all
  have d := vset Γ
  exact (h.s.part hx.s d).imp ((d.disj hu.s).imp (d.inc hf.s))

theorem DM.probe (h : DM m) (hu : DS U) (hi : DS I) (hf : DS F) (ht : DS T) :
    D (Γ := Γ) (fun w a => Probe (m w a) (U w a) (I w a) (F w a) (T w a)) := by
  unfold Probe
  apply D.ex
  have x := vset Γ
  exact (h.s.hyp x).and ((hu.s.inc x).and ((hi.s.inc x).and
    ((h.s.hit x hu.s hf.s).and (ht.s.eq (h.s.gr.diff x)))))

end FM.Logic

namespace FM.Logic
open Matroid Set
variable {Γ Δ : Ctx} {m : Term Γ Mat} {U I F J K L T X O B A Z : Term Γ S}
  {P : ∀ w, Γ.A w → Fin 3 → S w}

theorem dPick (hp : ∀ i, DS (Γ := Γ) (fun w a => P w a i)) (hx : DS X) (ht : DS T) :
    D (Γ := Γ) (fun w a => Pick (P w a) (X w a) (T w a)) := by
  unfold Pick
  apply D.any
  intro i
  exact ((ht.inter (hp i)).inter hx).ne.and (ht.disj (hp (i+2)))

theorem DM.high (h : DM m) (hu : DS U) (hi : DS I) (hf : DS F) (hj : DS J)
    (hk : DS K) (hl : DS L) (ht : DS T) :
    D (Γ := Γ) (fun w a => High (m w a) (U w a) (I w a) (F w a) (J w a)
      (K w a) (L w a) (T w a)) := by
  unfold High
  apply D.and (h.probe hu hi hf ht)
  apply D.and (ht.inter hk).ne
  apply D.and (ht.inter hl).ne
  apply D.all
  have d := vset Γ
  exact (h.s.part hj.s d).imp ((ht.s.inter d).ne.imp ((ht.inter hj).s.inc d))

theorem DM.tile {p : ∀ w, Γ.A w → Fin 10 → S w}
    (h : DM m) (hu : DS U) (hp : ∀ i, DS (Γ := Γ) (fun w a => p w a i)) (ht : DS T) :
    D (Γ := Γ) (fun w a => Tile (m w a) (U w a) (p w a) (T w a)) := by
  unfold Tile Low
  apply D.or
  · apply D.and (h.probe hu (hp 0) (hp 0) ht)
    apply dPick _ (hp 4) ht
    intro i
    exact hp _
  exact h.high hu (hp 5) (hp 6) (hp 7) (hp 8) (hp 9) ht

variable {u : ∀ w, Γ.A w → RI → S w} {p : ∀ w, Γ.A w → Plans (E w)}
  {q : ∀ w, Γ.A w → Fin 4 → S w}

theorem DM.family (h : DM m) (hu : ∀ i, DS (Γ := Γ) (fun w a => u w a i))
    (hp : ∀ i j k, DS (Γ := Γ) (fun w a => p w a i j k))
    (hq : ∀ i, DS (Γ := Γ) (fun w a => q w a i)) (ho : DS O) (ht : DS T) :
    D (Γ := Γ) (fun w a => Family (m w a) (u w a) (p w a) (q w a) (O w a) (T w a)) := by
  unfold Family FromRoot
  apply D.and ht.ne
  apply D.or (ht.eq ho)
  apply D.or
  · apply D.any;exact fun i => ht.eq (hq i)
  apply D.any
  intro i
  apply D.any
  intro j
  apply h.tile (hu i) _ ht
  exact hp i j

abbrev Rel (w : World) := E w → S w
def DR (f : Term Γ Rel) :=
  ∀ ⦃Δ : Ctx⦄ (r : Sub Γ Δ) (x : Term Δ E), DE x →
    DS (Γ := Δ) (fun w a => f w (r.get w a) (x w a))

theorem DM.decode (h : DM m) (hu : ∀ i, DS (Γ := Γ) (fun w a => u w a i))
    (hp : ∀ i j k, DS (Γ := Γ) (fun w a => p w a i j k))
    (hq : ∀ i, DS (Γ := Γ) (fun w a => q w a i)) (ho : DS O) (hb : DS B)
    (hP : ∀ i, DS (Γ := Γ) (fun w a => P w a i)) (ha : DS A) (hz : DS Z) (hj : DS J) :
    DR (Γ := Γ) (fun w a => Decode (m w a) (u w a) (p w a) (q w a) (O w a)
      (B w a) (P w a) (A w a) (Z w a) (J w a)) := by
  intro Δ r x hx
  apply build
  simp only [Decode,mem_ofPred_eq]
  have j := vel Δ
  have hr := j.mem (hz.sub r).e
  apply D.and (j.mem (hj.sub r).e)
  apply D.or (hr.and (hx.e.mem (ha.sub r).e))
  apply D.and hr.neg
  apply D.ex
  have t := vset Δ.e
  apply D.and
  · apply (h.sub r).e.s.family _ _ _ (ho.sub r).e.s t
    · exact fun i => ((hu i).sub r).e.s
    · exact fun i j k => ((hp i j k).sub r).e.s
    · exact fun i => ((hq i).sub r).e.s
  apply D.and (t.eq (hb.sub r).e.s).neg
  apply D.and _ (hx.e.s.mem t)
  apply dPick _ j.s.one t
  exact fun i => ((hP i).sub r).e.s

end FM.Logic

namespace FM.Logic
open Matroid Set
variable {Γ Δ : Ctx} {m : Term Γ Mat} {f : Term Γ Rel} {x : Term Γ E}
  {U V J L X Y : Term Γ S}
theorem DR.sub (h : DR f) (r : Sub Γ Δ) : DR (Γ := Δ) (fun w a => f w (r.get w a)) :=
  fun {_} s => h (r.comp s)
theorem DR.s (h : DR f) : DR (Γ := Γ.s) (fun w a => f w a.1) := h.sub (ps Γ)
theorem DR.e (h : DR f) : DR (Γ := Γ.e) (fun w a => f w a.1) := h.sub (pe Γ)
theorem DR.val (h : DR f) (hx : DE x) : DS (Γ := Γ) (fun w a => f w a (x w a)) :=
  h (Sub.refl Γ) _ hx
theorem DR.fiber (h : DR f) (hx : DE x) :
    DS (Γ := Γ) (fun w a => {e | x w a ∈ f w a e}) :=
  build (hx.e.mem (h.e.val (vel Γ)))

theorem DR.leaf (h : DR f) (hx : DS X) (hu : DS U) :
    D (Γ := Γ) (fun w a => Leaf (f w a) (X w a) (U w a)) := by
  simp only [leaf_iff,Once]
  apply D.ee
  have ht := hx.e.inter (h.e.fiber (vel Γ))
  have hm := (vel Γ).mem hu.e
  exact (hm.and (ht.eq (DS.zero _))).or (hm.neg.and ht.one)

theorem DM.mixed (h : DM m) (hf : DR f) (hx : DS X) (hu : DS U) :
    D (Γ := Γ) (fun w a => Mixed (m w a) (f w a) (X w a) (U w a)) := by
  unfold Mixed
  apply D.and (h.ind hx)
  apply D.all
  apply D.imp ((vset Γ).inc hx.s)
  apply D.all
  have t := vset Γ.s
  exact (t.inc hu.s.s).imp (t.ne.imp (hf.s.s.leaf (vset Γ).s t))

theorem DM.mix (h : DM m) (hf : DR f) (hj : DS J) (hx : DS X) (hu : DS U) :
    D (Γ := Γ) (fun w a => Mix (m w a) (f w a) (J w a) (X w a) (U w a)) :=
  (h.mixed hf hx hu).and (hu.inc hj)

theorem DM.topMix (h : DM m) (hf : DR f) (hj : DS J) (hx : DS X) (hu : DS U) :
    D (Γ := Γ) (fun w a => TopMix (m w a) (f w a) (J w a) (X w a) (U w a)) := by
  unfold TopMix
  apply D.and (h.mix hf hj hx hu)
  apply D.all
  apply D.all
  have y := (vset Γ).s
  have v := vset Γ.s
  exact (h.s.s.mix hf.s.s hj.s.s y v).imp ((hx.s.s.inc y).imp
    ((hu.s.s.inc v).imp ((y.inc hx.s.s).and (v.inc hu.s.s))))

theorem DM.aug (h : DM m) (hf : DR f) (hj : DS J) :
    D (Γ := Γ) (fun w a => Aug (m w a) (f w a) (J w a)) := by
  unfold Aug
  apply D.all
  apply D.all
  apply D.all
  apply D.all
  have x := (vset Γ).s.s.s
  have u := (vset Γ.s).s.s
  have y := (vset Γ.s.s).s
  have v := vset Γ.s.s.s
  have m' := h.s.s.s.s
  have f' := hf.s.s.s.s
  have j := hj.s.s.s.s
  have e := vel Γ.s.s.s.s
  apply D.imp (m'.mix f' j x u)
  apply D.imp (m'.topMix f' j x u).neg
  apply D.imp (m'.topMix f' j y v)
  apply D.or
  · apply D.ee
    exact (e.mem (y.diff x).e).and (m'.e.mix f'.e j.e (x.e.insert e) u.e)
  apply D.ee
  exact (e.mem (v.diff u).e).and (m'.e.mix f'.e j.e x.e (u.e.insert e))

theorem DM.valid (h : DM m) (hl : DS L) (g : Prop) (hj : DS J) (hf : DR f) :
    D (Γ := Γ) (fun w a => Valid (m w a) (L w a) g (J w a) (f w a)) := by
  unfold Valid
  apply D.and (hl.inc h.gr)
  have e := vel Γ
  have u := hf.e.val e
  apply D.and
  · apply D.ea
    exact (u.inc hj.e).and ((u.le 2).and ((h.e.ind e.one).iff u.ne))
  apply D.and (h.aug hf hj)
  apply D.and
  · apply D.ea
    exact (e.mem hl.e).imp u.one
  apply D.imp (D.fixed Γ g)
  apply D.ea
  apply D.imp (e.mem hj.e)
  apply D.all
  have x := vset Γ.e
  exact (h.e.s.ind x).imp (h.e.s.mixed hf.e.s x e.s.one)
end FM.Logic

namespace FM.Logic
open Matroid Set
variable {Γ : Ctx} {m : Term Γ Mat} {L : Term Γ S}

theorem D.plans {P : ∀ w, Γ.A w → Plans (E w) → Prop}
    (h : ∀ {Δ : Ctx} (r : Sub Γ Δ) (p : ∀ w, Δ.A w → Plans (E w)),
      (∀ i j k, DS (Γ := Δ) (fun w a => p w a i j k)) →
      D (Γ := Δ) (fun w a => P w (r.get w a) (p w a))) :
    D (Γ := Γ) (fun w a => ∃ p, P w a p) := by
  let Q := fun w a (p : RI × Palette × Fin 10 → S w) => P w a (fun i j k => p (i,j,k))
  have ht : D (Γ := Γ) (fun w a => ∃ p, Q w a p) := by
    apply D.tuple
    intro Δ r p hp
    exact h r (fun w a i j k => p w a (i,j,k)) (fun i j k => hp (i,j,k))
  refine ht.congr (fun w a => ?_)
  exact ⟨fun ⟨p,hp⟩ => ⟨_,hp⟩,fun ⟨f,hf⟩ => ⟨fun x => f x.1 x.2.1 x.2.2,hf⟩⟩

theorem DM.test (h : DM m) (hl : DS L) (g : Prop) :
    D (Γ := Γ) (fun w a => Test (m w a) (L w a) g) := by
  unfold Test
  apply D.ex
  apply D.tuple
  intro Δ r U hu
  apply D.plans
  intro Θ s p hp
  apply D.tuple
  intro Ξ t q hq
  apply D.ex
  apply D.ex
  apply D.tuple
  intro Ω z P hP
  apply D.ex
  apply D.ex
  let ρ := (r.comp s).comp t
  let τ := ((ps Ξ).comp (ps Ξ.s)).comp z
  let χ := ρ.comp τ
  have hm := (h.s.sub χ).s.s
  have hj := ((vset Γ).sub χ).s.s
  apply hm.valid (hl.s.sub χ).s.s g hj
  apply hm.decode _ _ _ ((vset Ξ).s.sub z).s.s ((vset Ξ.s).sub z).s.s _
    (vset Ω).s (vset Ω.s) hj
  · exact fun i => ((hu i).sub ((s.comp t).comp τ)).s.s
  · exact fun i j k => ((hp i j k).sub (t.comp τ)).s.s
  · exact fun i => ((hq i).sub τ).s.s
  exact fun i => (hP i).s.s
end FM.Logic

namespace FM
open Matroid Set
variable {α : Type} [Fintype α] {M P N : Matroid α} {X L : Set α}

def SepSize (M : Matroid α) (X : Set α) (k : ℕ) : Prop :=
  ∃ A B C, M.IsBasis A X ∧ M.IsBasis B (M.E \ X) ∧ M.IsBasis C M.E ∧
    C ⊆ A ∪ B ∧ ((A ∪ B) \ C).ncard = k

def SmallPack (P N : Matroid α) (L : Set α) : Prop :=
  ∃ A : Fin 3 → Set α, (∀ e ∈ L, ∃ i, Witness P N e (A i)) ∧
    ∀ i j, i ≠ j → Disjoint (A i) (A j)

lemma sep_size {k : ℕ} : X ⊆ M.E ∧ sep M X = k ↔ SepSize M X k := by
  have h {A B C : Set α} (ha : M.IsBasis A X) (hb : M.IsBasis B (M.E \ X))
      (hc : M.IsBasis C M.E) (hs : C ⊆ A ∪ B) : sep M X = ((A ∪ B) \ C).ncard := by
    have hd : Disjoint A B := disjoint_sdiff_right.mono ha.subset hb.subset
    have ht := ncard_sdiff_add_ncard_of_subset hs
    rw [ncard_union_eq hd] at ht
    rw [sep,rk_basis ha,rk_basis hb,rk_basis hc]
    omega
  constructor
  · rintro ⟨hs,rfl⟩
    obtain ⟨A,ha⟩ := M.exists_isBasis X hs
    obtain ⟨B,hb⟩ := M.exists_isBasis (M.E \ X) sdiff_subset
    obtain ⟨C,hc⟩ := M.exists_isBasis (A ∪ B) (union_subset ha.indep.subset_ground hb.indep.subset_ground)
    have he : M.E ⊆ M.closure (A ∪ B) := by
      rw [← union_sdiff_cancel hs]
      exact union_subset (ha.subset_closure.trans (M.closure_mono subset_union_left))
        (hb.subset_closure.trans (M.closure_mono subset_union_right))
    have hg := (hc.indep.isBase_of_ground_subset_closure
      (he.trans (closure_subset_closure_of_subset_closure hc.subset_closure))).isBasis_ground
    exact ⟨A,B,C,ha,hb,hg,hc.subset,(h ha hb hg hc.subset).symm⟩
  rintro ⟨A,B,C,ha,hb,hc,hs,he⟩
  exact ⟨ha.subset_ground,(h ha hb hc hs).trans he⟩

lemma conn_syn : Conn M ↔ ∀ X ⊆ M.E, X.Nonempty → (M.E \ X).Nonempty → ¬ SepSize M X 0 := by
  simp only [Conn,← sep_size]
  exact ⟨fun h X hx he hf t => (h X hx he hf).not_gt (by rw [t.2];decide),
    fun h X hx he hf => Nat.one_le_iff_ne_zero.mpr (fun t => h X hx he hf ⟨hx,t⟩)⟩

lemma three_syn : Three M ↔ Conn M ∧ ∀ X ⊆ M.E, 2 ≤ X.ncard → 2 ≤ (M.E \ X).ncard →
    ¬ SepSize M X 1 := by
  rw [Three]
  apply and_congr_right
  intro hm
  simp only [← sep_size]
  constructor
  · intro h X hx he hf t
    have := h X hx he hf
    omega
  intro h X hx he hf
  have ht := hm X hx ((ncard_pos (Set.toFinite _)).mp (by omega))
    ((ncard_pos (Set.toFinite _)).mp (by omega))
  have hu := h X hx he hf
  have hv : sep M X ≠ 1 := fun ht => hu ⟨hx,ht⟩
  omega

lemma heavy_syn : Heavy P X ↔ ∃ K, K ≤m P ∧ Three K ∧ 2 ≤ K.E.ncard ∧
    ¬ Graphic K ∧ (K.E \ X).ncard ≤ 1 := by
  constructor
  · rintro ⟨K,hk,ht,hg,hx⟩
    exact ⟨K,hk,ht,by by_contra! h; exact hg (tiny_graphic (by omega)),hg,hx⟩
  rintro ⟨K,hk,ht,_,hg,hx⟩
  exact ⟨K,hk,ht,hg,hx⟩

lemma pattern_syn (hl : L ⊆ N.E) : Pattern P N L ↔
    (∀ e ∈ L, ∃ X, Witness P N e X) ∧ (N.E.ncard ≤ 3 → SmallPack P N L) := by
  classical
  apply and_congr_right
  intro _
  constructor
  · intro h hn
    obtain ⟨A,ha,hd⟩ := h hn
    have hc : Fintype.card L ≤ Fintype.card (Fin 3) := by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
      exact (ncard_le_ncard hl).trans hn
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
    let B := fun i => {x | ∃ a : L, f a = i ∧ x ∈ A a}
    refine ⟨B,?_,?_⟩
    · intro e he
      refine ⟨f ⟨e,he⟩,?_⟩
      have ht : B (f ⟨e,he⟩) = A e := by ext x;simp [B,he]
      rw [ht];exact ha e he
    intro i j hne
    apply disjoint_left.mpr
    rintro x ⟨a,rfl,hx⟩ ⟨b,rfl,hy⟩
    exact disjoint_left.mp (hd a.property b.property (fun he => hne (congrArg f (Subtype.ext he)))) hx hy
  intro h hn
  obtain ⟨B,hb,hd⟩ := h hn
  have ht (e : α) : ∃ i, e ∈ L → Witness P N e (B i) := by
    by_cases he : e ∈ L
    · obtain ⟨i,t⟩ := hb e he
      exact ⟨i,fun _ => t⟩
    exact ⟨0,by simp [he]⟩
  choose f hf using ht
  refine ⟨fun e => B (f e),hf,?_⟩
  intro e he a ha hne
  apply hd
  intro eq
  have hu := (hf e he).2.2.1
  rw [eq,(hf a ha).2.2.1] at hu
  exact hne (singleton_injective hu.symm)

end FM

namespace FM.Logic
open Matroid Set
variable {Γ : Ctx} {X Y : Term Γ S} {m : Term Γ Mat}

lemma DM.cut (hm : DM m) (hx : DS X) (hy : DS Y) :
    DM (Γ := Γ) (fun w a => m w a ／ X w a ＼ Y w a) := by
  apply DM.ext
  · simp only [delete_ground, contract_ground]
    exact (hm.gr.diff hx).diff hy
  have he {α : Type} (M : Matroid α) (C B J : Set α) :
      (M ／ C ＼ B).Indep J ↔
        (∃ I, M.IsBasis I (C ∩ M.E) ∧ M.Indep (J ∪ I) ∧ Disjoint (C ∩ M.E) J) ∧
          Disjoint J B := by
    rw [delete_indep_iff, ← M.contract_inter_ground_eq C]
    apply and_congr_left'
    constructor
    · obtain ⟨I,hi⟩ := M.exists_isBasis (C ∩ M.E) inter_subset_right
      exact fun h => ⟨I,hi,hi.contract_indep_iff.mp h⟩
    rintro ⟨I,hi,h⟩
    exact hi.contract_indep_iff.mpr h
  simp_rw [he]
  apply D.and _ ((vset Γ).disj hy.s)
  apply D.ex
  have c := (hx.inter hm.gr).s.s
  have j := (vset Γ).s
  have i := vset Γ.s
  exact (hm.s.s.basis i c).and ((hm.s.s.ind (j.union i)).and (c.disj j))

lemma DM.exminor (hm : DM m) {F : ∀ w, Γ.A w → Mat w → Prop}
    (hf : ∀ {Δ : Ctx} (r : Sub Γ Δ) {n : Term Δ Mat}, DM n →
      D (Γ := Δ) (fun w a => F w (r.get w a) (n w a))) :
    D (Γ := Γ) (fun w a => ∃ n, n ≤m m w a ∧ F w a n) := by
  have he : D (Γ := Γ) (fun w a => ∃ C B, F w a (m w a ／ C ＼ B)) := by
    apply D.ex
    apply D.ex
    exact hf ((ps Γ).comp (ps Γ.s))
      (hm.s.s.cut (vset Γ).s (vset Γ.s))
  apply he.congr
  intro w a
  constructor
  · rintro ⟨C,B,h⟩
    exact ⟨_,⟨C,B,rfl⟩,h⟩
  rintro ⟨_,⟨C,B,rfl⟩,h⟩
  exact ⟨C,B,h⟩

lemma DM.allminor (hm : DM m) {F : ∀ w, Γ.A w → Mat w → Prop}
    (hf : ∀ {Δ : Ctx} (r : Sub Γ Δ) {n : Term Δ Mat}, DM n →
      D (Γ := Δ) (fun w a => F w (r.get w a) (n w a))) :
    D (Γ := Γ) (fun w a => ∀ n, n ≤m m w a → F w a n) :=
  (hm.exminor (F := fun w a n => ¬ F w a n) (fun r _ hn => (hf r hn).neg)).neg.congr
    (by simp)

lemma DM.sepSize (hm : DM m) (hx : DS X) (k : ℕ) :
    D (Γ := Γ) (fun w a => SepSize (m w a) (X w a) k) := by
  unfold SepSize
  apply D.ex
  apply D.ex
  apply D.ex
  have a := (vset Γ).s.s
  have b := (vset Γ.s).s
  have c := vset Γ.s.s
  have h := hm.s.s.s
  have u := a.union b
  exact (h.basis a hx.s.s.s).and ((h.basis b (h.gr.diff hx.s.s.s)).and
    ((h.basis c h.gr).and ((c.inc u).and ((u.diff c).card k))))

lemma DM.conn (hm : DM m) : D (Γ := Γ) (fun w a => Conn (m w a)) := by
  simp_rw [conn_syn]
  apply D.all
  have x := vset Γ
  exact (x.inc hm.s.gr).imp (x.ne.imp (((hm.s.gr.diff x).ne).imp (hm.s.sepSize x 0).neg))

lemma DM.three (hm : DM m) : D (Γ := Γ) (fun w a => Three (m w a)) := by
  simp_rw [three_syn]
  apply D.and hm.conn
  apply D.all
  have x := vset Γ
  exact (x.inc hm.s.gr).imp ((x.ge 2).imp (((hm.s.gr.diff x).ge 2).imp (hm.s.sepSize x 1).neg))

end FM.Logic

namespace FM.Logic
open Matroid Set
variable {Γ : Ctx} {X L : Term Γ S} {x : Term Γ E} {m n : Term Γ Mat}

def Testable := ∀ {Γ : Ctx} {m : Term Γ Mat} {L : Term Γ S}, DM m → DS L →
  ∀ g : Prop, D (Γ := Γ) (fun w a => Test (m w a) (L w a) g)

lemma DM.heavy (hm : DM m) (ht : Testable) (hx : DS X) :
    D (Γ := Γ) (fun w a => Heavy (m w a) (X w a)) := by
  have h {α : Type} [Fintype α] (P : Matroid α) (A : Set α) :
      Heavy P A ↔ ∃ K, K ≤m P ∧ Three K ∧ 2 ≤ K.E.ncard ∧
        ¬ Test K ∅ True ∧ (K.E \ A).ncard ≤ 1 := by
    rw [heavy_syn]
    apply exists_congr
    intro K
    refine and_congr_right fun _ => and_congr_right fun h => and_congr_right fun hb => ?_
    rw [test_graphic h hb]
  simp_rw [h]
  apply hm.exminor
  intro Δ r k hk
  exact hk.three.and ((hk.gr.ge 2).and ((ht hk (DS.zero Δ) True).neg.and
    ((hk.gr.diff (hx.sub r)).le 1)))

lemma DM.witness (hm : DM m) (ht : Testable) (hn : DM n) (he : DE x) (hx : DS X) :
    D (Γ := Γ) (fun w a => Witness (m w a) (n w a) (x w a) (X w a)) :=
  ((hm.sepSize hx 1).and (((hx.inter hn.gr).eq he.one).and (hm.heavy ht hx))).congr
    (by simp only [Witness,← sep_size,and_assoc,implies_true])

lemma DM.pack (hm : DM m) (ht : Testable) (hn : DM n) (hl : DS L) :
    D (Γ := Γ) (fun w a => SmallPack (m w a) (n w a) (L w a)) := by
  unfold SmallPack
  apply D.tuple
  intro Δ r U hu
  apply D.and
  · apply D.ea
    apply D.imp ((vel Δ).mem (hl.sub r).e)
    apply D.any
    intro i
    exact (hm.sub r).e.witness ht (hn.sub r).e (vel Δ) (hu i).e
  apply D.each
  intro i
  apply D.each
  intro j
  exact (D.fixed Δ (i ≠ j)).imp ((hu i).disj (hu j))

lemma DM.pattern (hm : DM m) (ht : Testable) (hn : DM n) (hl : DS L) :
    D (Γ := Γ) (fun w a => L w a ⊆ (n w a).E ∧ Pattern (m w a) (n w a) (L w a)) := by
  have h : D (Γ := Γ) (fun w a => ∀ e ∈ L w a, ∃ A, Witness (m w a) (n w a) e A) := by
    apply D.ea
    apply D.imp ((vel Γ).mem hl.e)
    apply D.ex
    exact hm.e.s.witness ht hn.e.s (vel Γ).s (vset Γ.e)
  exact ((hl.inc hn.gr).and (h.and ((hn.gr.le 3).imp (hm.pack ht hn hl)))).congr
    (fun _ _ => and_congr_right fun hs => (pattern_syn hs).symm)

lemma DM.criterion (hm : DM m) (ht : Testable) :
    D (Γ := Γ) (fun w a => Criterion (m w a)) := by
  unfold Criterion
  apply hm.allminor
  intro Δ r p hp
  apply D.imp hp.conn
  apply hp.allminor
  intro Θ s n hn
  have hd : D (Γ := Θ) (fun w a => ∀ L, L ⊆ (n w a).E ∧ Pattern (p w (s.get w a)) (n w a) L →
      Test (n w a) L False) := by
    apply D.all
    exact ((hp.sub s).s.pattern ht hn.s (vset Θ)).imp (ht hn.s (vset Θ) False)
  apply (hn.three.imp ((hn.gr.ge 2).imp hd)).congr
  intro w a
  refine imp_congr_right fun h => imp_congr_right fun hb => ?_
  simp only [test_marked h hb, and_imp]

lemma DM.frame (hm : DM m) (ht : Testable) :
    D (Γ := Γ) (fun w a => Marked (m w a) ∅) :=
  (hm.criterion ht).congr (fun _ _ => marked_iff_criterion _ |>.symm)
end FM.Logic

namespace FM.Logic
open Matroid Set OMA.S_arxiv_2005_04526

theorem conclude (ht : Testable) : ∃ φ : MSO 0, ∀ (n : ℕ) (M : Matroid (Fin n)),
    M.E = Set.univ → (Satisfies M (fun i => Fin.elim0 i) φ ↔ ByFin M) := by
  let Γ : Ctx := ⟨0,fun _ => Unit,fun _ _ i => Fin.elim0 i⟩
  have hm : DM (Γ := Γ) (fun w _ => w.M ↾ univ) := by
    apply DM.ext
    · rw [show (fun (w : World) (_ : Γ.A w) => (w.M ↾ univ).E) = (fun _ _ => univ) from rfl]
      apply build
      exact (D.fixed Γ.e True).congr (by simp)
    refine ⟨.independent (0 : Fin 1),?_⟩
    intro w a
    rw [Satisfies.eq_def]
    exact ⟨fun h => ⟨h,subset_univ _⟩,fun h => h.1⟩
  obtain ⟨φ,hφ⟩ := hm.frame ht
  refine ⟨φ,fun n M hM => ?_⟩
  rw [byFin_iff_marked M hM]
  have h := hφ ⟨n,M⟩ ()
  change Satisfies M (fun i => Fin.elim0 i) φ ↔ Marked (M ↾ univ) ∅ at h
  rw [← hM,restrict_ground_eq_self] at h
  exact h
end FM.Logic

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_04526.main := by
  exact FM.Logic.conclude (fun h l g => h.test l g)
