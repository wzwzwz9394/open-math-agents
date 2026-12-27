import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! Reduce forward crossing plays by using rank bands and exact offset fibers. -/

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

private abbrev Move (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}
private abbrev Level (T : Set ℝ) := (Cardinal.mk T).ord.ToType

private def Win (T : Set ℝ) : Prop :=
  ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ T) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))

private def Prefix {T : Set ℝ} (e : T ≃ Level T) (i : Level T) : Set ℝ :=
  Subtype.val '' (e ⁻¹' Iio i)

private def LeastHeight {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T) : Prop :=
  (∀ A, (A.val \ Prefix e (h A)).Finite) ∧
  ∀ A i, (A.val \ Prefix e i).Finite → h A ≤ i

private abbrev Menu (T : Set ℝ) := ℕ → Move T → Move T → Finset (Level T)

private def HasTailBound {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (L : Menu T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ i k, ∀ n ≥ k, h (A n) = i ∨ h (A (n + 1)) = i ∨
    (x ∈ Prefix e i ∧ i ∈ L n (A n) (A (n + 1)))

private def WinsWhen {T : Set ℝ} (P : (ℕ → Move T) → ℝ → Prop) : Prop :=
  ∃ F : ℕ → Move T → Move T → Finset ℝ,
    ∀ A : ℕ → Move T, ∀ x, (∀ n, x ∈ (A n).val) → P A x →
      ∃ n, x ∈ F n (A n) (A (n + 1))

private abbrev Positions : Type := (Cardinal.aleph 1).ord.ToType

private def rankRel {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (a b : A.val) : Prop :=
  e ⟨a.val, A.property.2 a.property⟩ < e ⟨b.val, A.property.2 b.property⟩

private instance {T : Set ℝ} (e : T ≃ Level T) (A : Move T) :
    IsWellOrder A.val (rankRel e A) := by
  let f (a : A.val) := e ⟨a.val, A.property.2 a.property⟩
  have hf : Function.Injective f := fun a b h =>
    Subtype.ext (congrArg (fun y : T => y.val) (e.injective h))
  exact hf.isWellOrder (· < ·)

private noncomputable def position {T : Set ℝ} (e : T ≃ Level T) (A : Move T) :
    A.val ↪ Positions := by
  let r := rankRel e A
  letI : IsWellOrder A.val r := inferInstanceAs (IsWellOrder A.val (rankRel e A))
  have ht : Ordinal.type r < (Cardinal.aleph 1).ord := by
    apply Cardinal.lt_ord.mpr
    rw [Ordinal.card_type r]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr A.property.1).trans_lt
      Cardinal.aleph0_lt_aleph_one
  let f (a : A.val) : Positions :=
    Ordinal.enum (α := Positions) (· < ·)
      ⟨Ordinal.typein r a, by
        rw [Ordinal.type_toType]
        exact (Ordinal.typein_lt_type r a).trans ht⟩
  refine ⟨f, ?_⟩
  intro a b hab
  apply Ordinal.typein_injective r
  exact congrArg (fun y : Iio (Ordinal.type (α := Positions) (· < ·)) => y.val)
    ((Ordinal.enum (α := Positions) (· < ·)).injective hab)

private def Coherent (T : Set ℝ) : Prop :=
  ∃ f : Set ℝ → ℝ → ℕ,
    (∀ A, A.Countable → A ⊆ T → ∀ k : ℕ, {x | x ∈ A ∧ f A x ≤ k}.Finite) ∧
    ∀ A B, A.Countable → B.Countable → A ⊆ T → B ⊆ T →
      {x | x ∈ A ∧ x ∈ B ∧ f A x ≠ f B x}.Finite

private def Bounded (T : Set ℝ) : Prop :=
  ∃ (r : Move T → ℝ → ℕ) (p : ℝ → ℕ) (d : Move T → Move T → ℕ → ℕ),
    (∀ A B, Monotone (d A B)) ∧ (∀ A k, {x | x ∈ A.val ∧ r A x ≤ k}.Finite) ∧
    ∀ A B, A.val ⊆ B.val ∨ B.val ⊆ A.val →
      {x | x ∈ A.val ∧ x ∈ B.val ∧ r A x + d A B (p x) < r B x}.Finite

private structure RegularInput (T : Set ℝ) : Prop where
  large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T
  uncountableCofinality : Cardinal.aleph0 < (Cardinal.mk T).ord.cof
  smallerWins : ∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U
  noCoherent : ¬ Coherent T
  noCover : ∀ S : ℕ → Set ℝ, (∀ i, Win (S i)) → ¬ T ⊆ ⋃ i, S i
  noBounded : ¬ Bounded T
  regular : (Cardinal.mk T).ord.cof = Cardinal.mk T

private def AlmostLe {T : Set ℝ} (A B : Move T) : Prop := (A.val \ B.val).Finite

private noncomputable def enumeration {T : Set ℝ} (A : Move T) : A.val → ℕ :=
  (Set.countable_iff_exists_injective.mp A.property.1).choose

private def ReducedPlay {T : Set ℝ} (e : T ≃ Level T) (A : ℕ → Move T)
    (x : ℝ) (hx : ∀ n, x ∈ (A n).val) : Prop :=
  (∀ i j, i ≠ j → ¬ (AlmostLe (A i) (A j) ∧ AlmostLe (A j) (A i))) ∧
  (∀ n, AlmostLe (A n) (A (n + 1)) ∨ AlmostLe (A (n + 1)) (A n)) ∧
  (∀ n, ((A n).val ∩ (A (n + 1)).val).Infinite) ∧
  (∀ n, n < enumeration (A n) ⟨x, hx n⟩) ∧
  ¬ ∃ k q, ∀ n ≥ k, position e (A n) ⟨x, hx n⟩ = q

private def Escapes {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T) (L : Menu T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  (∃ hx, ReducedPlay e A x hx) ∧
  (¬ HasTailBound e h L A x) ∧
  (∀ k, ∃ n ≥ k, h (A n) < h (A (n + 1)))

private def EventuallyNondecreasing {T : Set ℝ} (h : Move T → Level T) (A : ℕ → Move T) :
    Prop :=
  ∃ k, ∀ n ≥ k, h (A n) ≤ h (A (n + 1))

private noncomputable abbrev Width : Ordinal := (Cardinal.aleph Ordinal.omega0).ord

private theorem width_ne : Width ≠ 0 :=
  (Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_aleph _))).ne'

private noncomputable def blockEnd (a : Ordinal) : Ordinal :=
  Width * Order.succ (a / Width)

private theorem blockEnd_lt {T : Set ℝ}
    (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T) {a : Ordinal}
    (ha : a < (Cardinal.mk T).ord) :
    blockEnd a < (Cardinal.mk T).ord := by
  rw [blockEnd, Ordinal.mul_succ, Cardinal.lt_ord, Ordinal.card_add, Cardinal.card_ord]
  exact Cardinal.add_lt_of_lt ((Cardinal.aleph0_le_aleph _).trans large.le)
    ((Ordinal.card_le_card (Ordinal.mul_div_le _ _)).trans_lt (Cardinal.lt_ord.mp ha)) large

private noncomputable abbrev levelIso (T : Set ℝ) :
    Iio (Cardinal.mk T).ord ≃o Level T := Ordinal.ToType.mk

private noncomputable def levelOrd {T : Set ℝ} (i : Level T) : Ordinal :=
  ((levelIso T).symm i).val

private noncomputable def blockCut {T : Set ℝ}
    (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T) (i : Level T) : Level T :=
  levelIso T ⟨blockEnd (levelOrd i), blockEnd_lt large ((levelIso T).symm i).property⟩

private def Early {T : Set ℝ} (e : T ≃ Level T) (n : ℕ) (A : Move T) : Set ℝ :=
  Subtype.val '' ((Ordinal.typein (rankRel e A)) ⁻¹' Iio (n : Ordinal))

private def Ready {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (g : Level T → Level T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  (∀ n, x ∈ Prefix e (h (A n))) ∧ (∀ n, x ∉ Early e n (A n)) ∧
    ¬ ∃ i k, ∀ n ≥ k, g (h (A n)) = i

private def ManyCrossings {T : Set ℝ} (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T)
    (h : Move T → Level T) (A : ℕ → Move T) : Prop :=
  ∀ k, ∃ n ≥ k, blockCut large (h (A n)) ≤ h (A (n + 1))

private def ForwardTail {T : Set ℝ} (A : ℕ → Move T) : Prop :=
  ∃ k, ∀ n ≥ k, AlmostLe (A n) (A (n + 1))

private def CrossingPlay {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T) (L : Menu T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  Escapes e h L A x ∧ EventuallyNondecreasing h A ∧
    Ready e h (blockCut large) A x ∧ ManyCrossings large h A

private theorem prefix_mono {T : Set ℝ} {e : T ≃ Level T} {i j : Level T}
    (hij : i ≤ j) : Prefix e i ⊆ Prefix e j := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, (show e y < i from hy).trans_le hij, rfl⟩

private noncomputable def ordinalOf {T : Set ℝ} (e : T ≃ Level T) {A : Move T}
    (x : A.val) : Ordinal :=
  levelOrd (e ⟨x.val, A.property.2 x.property⟩)

private theorem ordinalOf_lt {T : Set ℝ} (e : T ≃ Level T) {A : Move T}
    (x : A.val) : ordinalOf e x < (Cardinal.mk T).ord :=
  ((levelIso T).symm (e ⟨x.val, A.property.2 x.property⟩)).property

private abbrev Offset : Type := Width.ToType
private abbrev Index : Type := (Cardinal.aleph 1).ord.ToType
private abbrev Code : Type := Index × Offset

private noncomputable def offset {T : Set ℝ} (e : T ≃ Level T) {A : Move T}
    (x : A.val) : Offset :=
  Ordinal.ToType.mk ⟨ordinalOf e x % Width, Ordinal.mod_lt _ width_ne⟩

private noncomputable def block {T : Set ℝ} (e : T ≃ Level T) {A : Move T}
    (x : A.val) : Level T :=
  levelIso T ⟨ordinalOf e x / Width, ((Ordinal.le_mul_right _ width_ne.pos).trans (Ordinal.mul_div_le _ _)).trans_lt
    (ordinalOf_lt e x)⟩

private def Support {T : Set ℝ} (e : T ≃ Level T) (p : Offset → Offset)
    (A : Move T) (c : Offset) : Set (Level T) :=
  block e '' {y : A.val | p (offset e y) = c}

private noncomputable def indexIn {T : Set ℝ} (e : T ≃ Level T)
    (p : Offset → Offset) (A : Move T) (c : Offset) : Support e p A c ↪ Index := by
  let S := Support e p A c
  letI : IsWellOrder (Support e p A c) (· < ·) :=
    (Subtype.val_injective : Function.Injective (Subtype.val : S → Level T)).isWellOrder
      (· < ·)
  letI : Countable A.val := A.property.1.to_subtype
  have hc : S.Countable := (countable_range (block e : A.val → Level T)).mono (image_subset_range _ _)
  have ht : Ordinal.type (α := S) (· < ·) < (Cardinal.aleph 1).ord := by
    apply Cardinal.lt_ord.mpr
    rw [Ordinal.card_type]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr hc).trans_lt Cardinal.aleph0_lt_aleph_one
  refine ⟨fun b => Ordinal.ToType.mk ⟨Ordinal.typein (· < ·) b,
    (Ordinal.typein_lt_type _ _).trans ht⟩, ?_⟩
  intro a b hab
  apply Ordinal.typein_injective (· < ·)
  exact congrArg Subtype.val (Ordinal.ToType.mk.injective hab)

private noncomputable def blockIndex {T : Set ℝ} (e : T ≃ Level T)
    (p : Offset → Offset) (A : Move T) (x : A.val) : Index :=
  indexIn e p A (p (offset e x)) ⟨block e x, ⟨x, rfl, rfl⟩⟩

private theorem blockIndex_eq {T : Set ℝ} (e : T ≃ Level T) (p : Offset → Offset)
    (A : Move T) (x : A.val) (c : Offset) (hc : p (offset e x) = c) :
    blockIndex e p A x = indexIn e p A c ⟨block e x, ⟨x, hc, rfl⟩⟩ := by
  subst c
  rfl

private noncomputable def encode {T : Set ℝ} (e : T ≃ Level T)
    (p : Offset → Offset) (A : Move T) : A.val ↪ Code := by
  refine ⟨fun x => (blockIndex e p A x, offset e x), ?_⟩
  intro x y heq
  have ho : offset e x = offset e y := congrArg Prod.snd heq
  have hr : blockIndex e p A x = blockIndex e p A y := congrArg Prod.fst heq
  have hb : block e x = block e y := by
    rw [blockIndex_eq e p A y (p (offset e x)) (congrArg p ho.symm)] at hr
    exact congrArg Subtype.val ((indexIn e p A (p (offset e x))).injective hr)
  have hdiv := congrArg Subtype.val ((levelIso T).injective hb)
  have hmod := congrArg Subtype.val (Ordinal.ToType.mk.injective ho)
  change ordinalOf e x / Width = ordinalOf e y / Width at hdiv
  change ordinalOf e x % Width = ordinalOf e y % Width at hmod
  have hv : ordinalOf e x = ordinalOf e y := by
    rw [← Ordinal.div_add_mod (ordinalOf e x) Width, ← Ordinal.div_add_mod (ordinalOf e y) Width,
      hdiv, hmod]
  apply Subtype.ext
  exact congrArg (fun z : T => z.val) (e.injective ((levelIso T).symm.injective (Subtype.ext hv)))

private theorem fits {T : Set ℝ} (h : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T) :
    ∃ U : Set ℝ, U ⊆ T ∧ Cardinal.mk U < Cardinal.mk T ∧ Nonempty (Code ↪ U) := by
  have hc : Cardinal.mk Code = Cardinal.aleph Ordinal.omega0 := by
    rw [Cardinal.mk_prod]
    simp only [Index, Offset, Width, Cardinal.lift_id, Cardinal.mk_ord_toType]
    rw [Cardinal.mul_eq_max (Cardinal.aleph0_le_aleph _) (Cardinal.aleph0_le_aleph _)]
    exact max_eq_right (Cardinal.aleph_le_aleph.mpr Ordinal.one_lt_omega0.le)
  obtain ⟨j⟩ := (Cardinal.le_def Code T).mp (hc.trans_le h.le)
  let f : Code ↪ ℝ := j.trans (Function.Embedding.subtype _)
  let U := range f
  have hU : U ⊆ T := by
    rintro _ ⟨z, rfl⟩
    exact (j z).property
  have hUlt : Cardinal.mk U < Cardinal.mk T := by
    rw [Cardinal.mk_range_eq _ f.injective, hc]
    exact h
  refine ⟨U, hU, hUlt, ⟨⟨fun z => ⟨f z, mem_range_self z⟩, ?_⟩⟩⟩
  intro a b hab
  exact f.injective (congrArg (fun y : U => y.val) hab)

private structure Projection where
  color : Offset → Offset
  band : Index → Index
  finiteBands : ∀ q, {i : Index | band i = q}.Finite

private noncomputable def projectedIndex {T : Set ℝ} (e : T ≃ Level T)
    (p : Projection) (A : Move T) (x : A.val) : Index :=
  p.band (blockIndex e p.color A x)

private def Stable {T : Set ℝ} (e : T ≃ Level T) (p : Projection)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ (hx : ∀ n, x ∈ (A n).val) (k : ℕ) (q : Index),
    ∀ n ≥ k, projectedIndex e p (A n) ⟨x, hx n⟩ = q

private def Fiber {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (r : Offset) : Move T :=
  ⟨Subtype.val '' {y : A.val | offset e y = r}, A.property.1.mono (by
    rintro _ ⟨y, _, rfl⟩
    exact y.property), by
    rintro _ ⟨y, _, rfl⟩
    exact A.property.2 y.property⟩

private def Outliers {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : Move T) : Set A.val :=
  {x | x.val ∉ Prefix e (h (Fiber e A (offset e x)))}

private def OutlierTail {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ (hx : ∀ n, x ∈ (A n).val) (k : ℕ), ∀ n ≥ k, ⟨x, hx n⟩ ∈ Outliers e h (A n)

private noncomputable def indexZero : Index :=
  Ordinal.ToType.mk ⟨0, Cardinal.ord_pos.mpr (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_aleph _))⟩

private noncomputable def codeAt {T : Set ℝ} (e : T ≃ Level T) (p : ℕ → Projection) :
    ℕ → (A : Move T) → A.val → Code
  | 0, _, x => (indexZero, offset e x)
  | i + 1, A, x => (projectedIndex e (p i) A x, offset e x)

private def decodeDomain {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T) :
    ℕ → (A : Move T) → Set A.val
  | 0, A => Outliers e h A
  | _ + 1, _ => univ

private theorem finiteDecode {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (p : ℕ → Projection) (i : ℕ) (A : Move T) (z : Code) :
    {y : A.val | y ∈ decodeDomain e h i A ∧ codeAt e p i A y = z}.Finite := by
  cases i with
  | zero =>
    refine ((hh.1 (Fiber e A z.2)).preimage Subtype.val_injective.injOn).subset ?_
    rintro y ⟨hy, he⟩
    have he' : offset e y = z.2 := congrArg Prod.snd he
    change y.val ∉ Prefix e (h (Fiber e A (offset e y))) at hy
    exact ⟨⟨y, he', rfl⟩, by simpa only [he'] using hy⟩
  | succ i =>
    have hs := ((p i).finiteBands z.1).image (fun q => (q, z.2))
    refine (hs.preimage (encode e (p i).color A).injective.injOn).subset ?_
    intro y hy
    have he : (projectedIndex e (p i) A y, offset e y) = z := hy.2
    exact ⟨blockIndex e (p i).color A y, congrArg Prod.fst he,
      Prod.ext rfl (congrArg Prod.snd he).symm⟩

private theorem winsStableCode {T : Set ℝ} {C : Type} (W : Set ℝ) (j : C ↪ W)
    (hw : Win W)
    (c : ℕ → (A : Move T) → A.val → C) (D : ℕ → (A : Move T) → Set A.val)
    (hd : ∀ i A z, {y : A.val | y ∈ D i A ∧ c i A y = z}.Finite) :
    WinsWhen (fun A x => ∃ (hx : ∀ n, x ∈ (A n).val) (i k : ℕ) (z : C),
      ∀ n ≥ k, ⟨x, hx n⟩ ∈ D i (A n) ∧ c i (A n) ⟨x, hx n⟩ = z) := by
  classical
  obtain ⟨F, hF⟩ := hw
  let J : C ↪ ℝ := j.trans (Function.Embedding.subtype W)
  let img (i : ℕ) (A : Move T) : Set ℝ := (J ∘ c i A) '' D i A
  let pull (i : ℕ) (A : Move T) (v : ℝ) : Set A.val :=
    {y | y ∈ D i A ∧ J (c i A y) = v}
  have hfin (i : ℕ) (A : Move T) (v : ℝ) : (pull i A v).Finite := by
    by_cases hv : v ∈ range J
    · obtain ⟨z, rfl⟩ := hv
      exact (hd i A z).subset (fun y hy => ⟨hy.1, J.injective hy.2⟩)
    · refine finite_empty.subset ?_
      intro y hy
      exact (hv ⟨_, hy.2⟩).elim
  let select (i n : ℕ) (A B : Move T) : Finset ℝ :=
    (F n (img i A) (img i B)).biUnion fun v =>
      ((hfin i A v).toFinset).map (Function.Embedding.subtype A.val)
  -- Run each accessible coding with every possible start round.
  refine ⟨fun n A B => (Finset.range (n + 1)).biUnion fun i =>
    (Finset.range (n + 1)).biUnion fun m => select i m A B, ?_⟩
  rintro A x _ ⟨hx, i, k, z, hz⟩
  let s := max i k
  have his : i ≤ s := le_max_left i k
  have hs (n : ℕ) : k ≤ s + n := (le_max_right i k).trans (Nat.le_add_right s n)
  have hmem (n : ℕ) : J z ∈ img i (A (s + n)) :=
    ⟨⟨x, hx (s + n)⟩, (hz _ (hs n)).1, congrArg J (hz _ (hs n)).2⟩
  have hcount (n : ℕ) : (img i (A (s + n))).Countable := by
    let h : Countable (A (s + n)).val := (A (s + n)).property.1.to_subtype
    exact (countable_range (J ∘ c i (A (s + n)))).mono (image_subset_range _ _)
  have hsub (n : ℕ) : img i (A (s + n)) ⊆ W := by
    rintro _ ⟨y, _, rfl⟩
    exact (j _).property
  obtain ⟨m, hm⟩ := hF (fun n => img i (A (s + n))) hcount hsub (J z) hmem
  refine ⟨s + m, Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
    Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by omega), ?_⟩⟩⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨J z, by simpa only [Nat.add_assoc] using hm, Finset.mem_map.mpr
    ⟨⟨x, hx (s + m)⟩, (Finite.mem_toFinset _).mpr ?_, rfl⟩⟩
  exact ⟨(hz _ (hs m)).1, congrArg J (hz _ (hs m)).2⟩

private theorem stableWins {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (p : ℕ → Projection)
    (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T)
    (small : ∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U) :
    WinsWhen (fun A x => OutlierTail e h A x ∨ ∃ j, Stable e (p j) A x) := by
  obtain ⟨U, hUT, hU, ⟨j⟩⟩ := fits large
  obtain ⟨F, hF⟩ := winsStableCode U j
    (small U hUT hU) (codeAt e p) (decodeDomain e h)
    (finiteDecode e h hh p)
  refine ⟨F, ?_⟩
  intro A x hx hcase
  rcases hcase with ⟨hxa, k, hk⟩ | ⟨i, hxa, k, q, hk⟩
  · refine hF A x hx ⟨hxa, 0, k, (indexZero, offset e (⟨x, hxa k⟩ : (A k).val)), ?_⟩
    intro n hn
    exact ⟨hk n hn, rfl⟩
  · refine hF A x hx ⟨hxa, i + 1, k, (q, offset e (⟨x, hxa k⟩ : (A k).val)), ?_⟩
    intro n hn
    refine ⟨mem_univ _, ?_⟩
    exact Prod.ext (hk n hn) rfl

private def InsideFiberTail {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ (hx : ∀ n, x ∈ (A n).val) (k : ℕ),
    ∀ n ≥ k, x ∈ Prefix e (h (Fiber e (A n) (offset e (⟨x, hx n⟩ : (A n).val))))

private theorem fiberAlmostLe {T : Set ℝ} (e : T ≃ Level T) {A B : Move T}
    (hab : AlmostLe A B) (r : Offset) : AlmostLe (Fiber e A r) (Fiber e B r) := by
  refine hab.subset ?_
  rintro x ⟨⟨y, hy, rfl⟩, hn⟩
  refine ⟨y.property, fun hB => hn ?_⟩
  exact ⟨⟨y.val, hB⟩, hy, rfl⟩

private theorem heightMono {T : Set ℝ} {e : T ≃ Level T} {h : Move T → Level T}
    (hh : LeastHeight e h) {A B : Move T} (hab : AlmostLe A B) : h A ≤ h B := by
  classical
  apply hh.2 A (h B)
  refine (hab.union (hh.1 B)).subset ?_
  rintro y ⟨hy, hn⟩
  by_cases hb : y ∈ B.val
  · exact Or.inr ⟨hb, hn⟩
  · exact Or.inl ⟨hy, hb⟩

private theorem fiberCases {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : ℕ → Move T) (x : ℝ) (hx : ∀ n, x ∈ (A n).val)
    (hf : ForwardTail A) : InsideFiberTail e h A x ∨ OutlierTail e h A x := by
  classical
  obtain ⟨k, hk⟩ := hf
  let r := offset e (⟨x, hx k⟩ : (A k).val)
  let i (n : ℕ) := h (Fiber e (A n) r)
  have hmono (n : ℕ) (hn : k ≤ n) : i n ≤ i (n + 1) :=
    heightMono hh (fiberAlmostLe e (hk n hn) r)
  by_cases hp : ∃ n ≥ k, x ∈ Prefix e (i n)
  · obtain ⟨j, hj, hxj⟩ := hp
    refine Or.inl ⟨hx, j, ?_⟩
    have hm : Monotone (fun m => i (k + m)) := monotone_nat_of_le_succ fun m => by
      simpa only [Nat.add_assoc] using hmono (k + m) (Nat.le_add_right k m)
    intro n hn
    have hle : i j ≤ i n := by
      have hs := hm (show j - k ≤ n - k from Nat.sub_le_sub_right hn k)
      simpa only [Nat.add_sub_of_le hj, Nat.add_sub_of_le (hj.trans hn)] using hs
    exact prefix_mono hle hxj
  · refine Or.inr ⟨hx, k, fun n hn hxn => hp ⟨n, hn, hxn⟩⟩

private theorem rankRises {I : Type} [LinearOrder I] [WellFoundedLT I] (b : ℕ → I)
    (hb : ¬ ∃ k q, ∀ n ≥ k, b n = q) : ∀ k, ∃ n ≥ k, b n < b (n + 1) := by
  intro k
  by_contra! hn
  have ha : Antitone (fun m => b (k + m)) := antitone_nat_of_succ_le fun m => by
    simpa only [Nat.add_assoc] using hn (k + m) (Nat.le_add_right k m)
  obtain ⟨j, hj⟩ := WellFoundedLT.antitone_chain_condition ha
  apply hb
  refine ⟨k + j, b (k + j), fun n hn => ?_⟩
  have hnj : j ≤ n - k := by omega
  have he : k + (n - k) = n := by omega
  exact he ▸ (hj (n - k) hnj).symm

/-- A smaller game handles stable rank bands and finite fiber outliers. -/
def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (p : ℕ → Projection),
    LeastHeight e h → Cardinal.aleph Ordinal.omega0 < Cardinal.mk T →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U) →
    WinsWhen (fun A x => OutlierTail e h A x ∨ ∃ j, Stable e (p j) A x)

/-- In the residual play the point is inside its fiber height and every projected
block rank band rises arbitrarily late. The projections may be chosen with the menu. -/
def H2 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (hi : RegularInput T),
    LeastHeight e h → ∃ (p : ℕ → Projection) (L : Menu T),
      WinsWhen (fun A x => CrossingPlay e h hi.large L A x ∧ ForwardTail A ∧
        InsideFiberTail e h A x ∧
        ∃ hx : ∀ n, x ∈ (A n).val,
          ∀ j k, ∃ n ≥ k,
            projectedIndex e (p j) (A n) ⟨x, hx n⟩ <
              projectedIndex e (p j) (A (n + 1)) ⟨x, hx (n + 1)⟩)

theorem coversStableAndOutliers : H1 := by
  intro T e h p hh large small
  exact stableWins e h hh p large small

theorem main : H1 → H2 → OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2 T e h hi hh
  rcases hi with ⟨large, hcof, hsmall, hcoh, hcover, hbounded, hreg⟩
  let input : RegularInput T := ⟨large, hcof, hsmall, hcoh, hcover, hbounded, hreg⟩
  obtain ⟨p, L, G, hG⟩ := h2 T e h input hh
  obtain ⟨F, hF⟩ := h1 T e h p hh large hsmall
  refine ⟨L, fun n A B => F n A B ∪ G n A B, ?_⟩
  intro A x hx hp
  obtain ⟨hc, hf⟩ := hp
  rcases fiberCases e h hh A x hx hf with hin | hout
  · by_cases hs : ∃ j, Stable e (p j) A x
    · obtain ⟨n, hn⟩ := hF A x hx (Or.inr hs)
      exact ⟨n, Finset.mem_union_left _ hn⟩
    · have hr (j : ℕ) : ¬ ∃ k q, ∀ n ≥ k, projectedIndex e (p j) (A n) ⟨x, hx n⟩ = q := by
        rintro ⟨k, q, hk⟩
        exact hs ⟨j, hx, k, q, hk⟩
      obtain ⟨n, hn⟩ := hG A x hx ⟨hc, hf, hin, hx,
        fun j => rankRises (fun n => projectedIndex e (p j) (A n) ⟨x, hx n⟩) (hr j)⟩
      exact ⟨n, Finset.mem_union_right _ hn⟩
  · obtain ⟨n, hn⟩ := hF A x hx (Or.inl hout)
    exact ⟨n, Finset.mem_union_left _ hn⟩

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
