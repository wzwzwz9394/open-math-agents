import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-! Split the rising-height game at large ordinal block crossings. -/

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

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

private theorem levelOrd_lt {T : Set ℝ} {a b : Level T} :
    levelOrd a < levelOrd b ↔ a < b :=
  (levelIso T).symm.lt_iff_lt

private theorem levelOrd_cut {T : Set ℝ}
    (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T) (i : Level T) :
    levelOrd (blockCut large i) = blockEnd (levelOrd i) := by
  simp only [levelOrd, blockCut, OrderIso.symm_apply_apply]

private theorem le_blockCut {T : Set ℝ}
    (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T) (i : Level T) :
    i ≤ blockCut large i := by
  apply (levelOrd_lt.mp ?_).le
  rw [levelOrd_cut]
  exact Ordinal.lt_mul_succ_div _ width_ne

private theorem blockCut_cross {T : Set ℝ}
    (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T) {a b : Level T}
    (h : blockCut large a < blockCut large b) : blockCut large a ≤ b := by
  have h' := levelOrd_lt.mpr h
  rw [levelOrd_cut, levelOrd_cut, blockEnd, blockEnd] at h'
  have hs : Order.succ (levelOrd a / Width) < Order.succ (levelOrd b / Width) := by
    exact (Ordinal.isNormal_mul_right (pos_iff_ne_zero.mpr width_ne)).strictMono.lt_iff_lt.mp h'
  have hd : Order.succ (levelOrd a / Width) ≤ levelOrd b / Width := Order.lt_succ_iff.mp hs
  apply le_of_not_gt
  intro hbad
  have hbad' := levelOrd_lt.mpr hbad
  rw [levelOrd_cut, blockEnd] at hbad'
  exact hbad'.not_ge ((Ordinal.mul_le_iff_le_div width_ne).mpr hd)

private def Early {T : Set ℝ} (e : T ≃ Level T) (n : ℕ) (A : Move T) : Set ℝ :=
  Subtype.val '' ((Ordinal.typein (rankRel e A)) ⁻¹' Iio (n : Ordinal))

private theorem early_finite {T : Set ℝ} (e : T ≃ Level T) (n : ℕ) (A : Move T) :
    (Early e n A).Finite := by
  have hs : (Iio (n : Ordinal)).Finite := by
    apply ((Finset.range n).finite_toSet.image (fun k : ℕ => (k : Ordinal))).subset
    intro o ho
    have holt : o < (n : Ordinal) := ho
    obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (holt.trans (Ordinal.natCast_lt_omega0 n))
    exact ⟨j, Finset.mem_range.mpr (by exact_mod_cast holt), rfl⟩
  exact (hs.preimage (Ordinal.typein_injective (rankRel e A)).injOn).image Subtype.val

private def Ready {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (g : Level T → Level T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  (∀ n, x ∈ Prefix e (h (A n))) ∧ (∀ n, x ∉ Early e n (A n)) ∧
    ¬ ∃ i k, ∀ n ≥ k, g (h (A n)) = i

private def ManyCrossings {T : Set ℝ} (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T)
    (h : Move T → Level T) (A : ℕ → Move T) : Prop :=
  ∀ k, ∃ n ≥ k, blockCut large (h (A n)) ≤ h (A (n + 1))

private def ForwardTail {T : Set ℝ} (A : ℕ → Move T) : Prop :=
  ∃ k, ∀ n ≥ k, AlmostLe (A n) (A (n + 1))

private def FlatReversals {T : Set ℝ} (h : Move T → Level T) (A : ℕ → Move T) : Prop :=
  ∀ k, ∃ n ≥ k, h (A n) = h (A (n + 1)) ∧ ¬ AlmostLe (A n) (A (n + 1))

private def CrossingPlay {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T) (L : Menu T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  Escapes e h L A x ∧ EventuallyNondecreasing h A ∧
    Ready e h (blockCut large) A x ∧ ManyCrossings large h A

private theorem prefix_mono {T : Set ℝ} {e : T ≃ Level T} {i j : Level T}
    (hij : i ≤ j) : Prefix e i ⊆ Prefix e j := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, (show e y < i from hy).trans_le hij, rfl⟩

private theorem prefix_subset {T : Set ℝ} (e : T ≃ Level T) (i : Level T) :
    Prefix e i ⊆ T := by
  rintro _ ⟨y, _, rfl⟩
  exact y.property

private theorem prefix_small {T : Set ℝ} (e : T ≃ Level T) (i : Level T) :
    Cardinal.mk (Prefix e i) < Cardinal.mk T := by
  calc
    Cardinal.mk (Prefix e i) ≤ Cardinal.mk (e ⁻¹' Iio i) := Cardinal.mk_image_le
    _ = Cardinal.mk (Iio i) := Cardinal.mk_preimage_equiv e _
    _ < Cardinal.mk T := by
      have hc : Cardinal.mk (Level T) = Cardinal.mk T := Cardinal.mk_ord_toType _
      have hl := Cardinal.mk_Iio_lt i (by rw [hc, Ordinal.type_toType])
      rwa [hc] at hl

/-- Smaller strategies cover a stable projected cut. Finite deletions cover exceptions
to the height prefixes and positions below the current round. -/
def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (g : Level T → Level T),
    LeastHeight e h → (∀ i, i ≤ g i) →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U) →
    WinsWhen (fun A x => ¬ Ready e h g A x)

/-- On an almost increasing tail, handle plays crossing arbitrarily many blocks. -/
def H2 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (hi : RegularInput T),
    LeastHeight e h → ∃ L : Menu T,
      WinsWhen (fun A x => CrossingPlay e h hi.large L A x ∧ ForwardTail A)

/-- Handle plays crossing arbitrarily many blocks and making arbitrarily late
backward almost-inclusion steps at constant height. -/
def H3 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (hi : RegularInput T),
    LeastHeight e h → ∃ L : Menu T,
      WinsWhen (fun A x => CrossingPlay e h hi.large L A x ∧ FlatReversals h A)

theorem coversPrunedPlays : H1 := by
  classical
  intro T e h g hh hg hsmall
  choose F hF using fun i : Level T => hsmall (Prefix e i) (prefix_subset e i) (prefix_small e i)
  let hf (n : ℕ) (A : Move T) := (hh.1 A).union (early_finite e n A)
  let S (n : ℕ) (i : Level T) (A B : Move T) : Finset ℝ :=
    (Finset.range (n + 1)).biUnion fun j => F i j (A.val ∩ Prefix e i) (B.val ∩ Prefix e i)
  refine ⟨fun n A B => (hf n A).toFinset ∪ S n (g (h A)) A B, ?_⟩
  intro A x hx hp
  by_contra hn
  apply hp
  have hprefix (n : ℕ) : x ∈ Prefix e (h (A n)) := by
    by_contra hmiss
    exact hn ⟨n, Finset.mem_union_left _ ((Finite.mem_toFinset _).mpr (Or.inl ⟨hx n, hmiss⟩))⟩
  refine ⟨hprefix, ?_, ?_⟩
  · intro n he
    exact hn ⟨n, Finset.mem_union_left _ ((Finite.mem_toFinset _).mpr (Or.inr he))⟩
  · rintro ⟨i, k, hk⟩
    have htail (j : ℕ) : x ∈ (A (k + j)).val ∩ Prefix e i := by
      refine ⟨hx _, ?_⟩
      rw [← hk (k + j) (by omega)]
      exact prefix_mono (hg _) (hprefix (k + j))
    obtain ⟨j, hj⟩ := hF i (fun j => (A (k + j)).val ∩ Prefix e i)
      (fun j => (A (k + j)).property.1.mono inter_subset_left)
      (fun _ => inter_subset_right) x htail
    apply hn
    refine ⟨k + j, Finset.mem_union_right _ ?_⟩
    rw [hk (k + j) (by omega)]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), by
      simpa only [Nat.add_assoc] using hj⟩

private theorem crosses_of_ready {T : Set ℝ} {e : T ≃ Level T} {h : Move T → Level T}
    {A : ℕ → Move T} {x : ℝ} {large : Cardinal.aleph Ordinal.omega0 < Cardinal.mk T}
    (hr : Ready e h (blockCut large) A x) : ManyCrossings large h A := by
  intro k
  obtain ⟨n, hn, hn'⟩ :=
    OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1.rises
      (h := fun a => blockCut large (h a)) (A := A) hr.2.2 k
  exact ⟨n, hn, blockCut_cross large hn'⟩

private theorem split_orientation {T : Set ℝ} {e : T ≃ Level T} {h : Move T → Level T}
    {A : ℕ → Move T} {x : ℝ} {L : Menu T}
    (hh : LeastHeight e h) (hr : Escapes e h L A x)
    (hm : EventuallyNondecreasing h A) : ForwardTail A ∨ FlatReversals h A := by
  by_cases hf : ForwardTail A
  · exact Or.inl hf
  · right
    obtain ⟨k, hk⟩ := hm
    obtain ⟨hx, _, hcomp, _⟩ := hr.1
    intro j
    have hb : ∃ n ≥ max j k, ¬ AlmostLe (A n) (A (n + 1)) := by
      by_contra! hb
      exact hf ⟨max j k, hb⟩
    obtain ⟨n, hn, hnr⟩ := hb
    have hback := (hcomp n).resolve_left hnr
    have hle := OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1.height_le_of_almostLe hh hback
    exact ⟨n, (le_max_left j k).trans hn, le_antisymm (hk n ((le_max_right j k).trans hn)) hle,
      hnr⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  intro h1 h2 h3 T e h hi hh
  rcases hi with ⟨large, hcof, hsmall, hcoh, hcover, hbounded, hreg⟩
  let input : RegularInput T := ⟨large, hcof, hsmall, hcoh, hcover, hbounded, hreg⟩
  obtain ⟨F, hF⟩ := h1 T e h (blockCut large) hh (le_blockCut large) hsmall
  obtain ⟨L₂, G, hG⟩ := h2 T e h input hh
  obtain ⟨L₃, J, hJ⟩ := h3 T e h input hh
  refine ⟨fun n A B => L₂ n A B ∪ L₃ n A B, fun n A B => F n A B ∪ (G n A B ∪ J n A B), ?_⟩
  intro A x hx hplay
  change Escapes e h (fun n A B => L₂ n A B ∪ L₃ n A B) A x ∧
    EventuallyNondecreasing h A at hplay
  obtain ⟨hr, hm⟩ := hplay
  by_cases hready : Ready e h (blockCut large) A x
  · have res (L : Menu T) (hsub : ∀ n A B, L n A B ⊆ L₂ n A B ∪ L₃ n A B) :
        CrossingPlay e h large L A x := by
        refine ⟨⟨hr.1, ?_, hr.2.2⟩, hm, hready, crosses_of_ready hready⟩
        intro hb
        apply hr.2.1
        obtain ⟨i, k, hik⟩ := hb
        refine ⟨i, k, fun n hn => ?_⟩
        rcases hik n hn with hi | hi | ⟨hp, hl⟩
        · exact Or.inl hi
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr ⟨hp, hsub _ _ _ hl⟩)
    rcases split_orientation hh hr hm with hf | hb
    · obtain ⟨n, hn⟩ := hG A x hx ⟨res L₂ (fun _ _ _ => Finset.subset_union_left), hf⟩
      exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_left _ hn)⟩
    · obtain ⟨n, hn⟩ := hJ A x hx ⟨res L₃ (fun _ _ _ => Finset.subset_union_right), hb⟩
      exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_right _ hn)⟩
  · obtain ⟨n, hn⟩ := hF A x hx hready
    exact ⟨n, Finset.mem_union_left _ hn⟩

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
