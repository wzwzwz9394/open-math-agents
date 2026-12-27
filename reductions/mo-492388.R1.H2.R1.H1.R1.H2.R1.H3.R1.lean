import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1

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

theorem codeSpace (T : Set ℝ) (h : Cardinal.aleph 1 < Cardinal.mk T) :
    ∃ U : Set ℝ, U ⊆ T ∧ Cardinal.mk U < Cardinal.mk T ∧ Nonempty (Positions ↪ U) := by
  have hle : Cardinal.mk Positions ≤ Cardinal.mk T := by
    simpa only [Positions, Cardinal.mk_ord_toType] using h.le
  obtain ⟨j⟩ := (Cardinal.le_def Positions T).mp hle
  let f : Positions ↪ ℝ := j.trans (Function.Embedding.subtype _)
  let U := range f
  have hU : U ⊆ T := by
    rintro _ ⟨p, rfl⟩
    exact (j p).property
  have hc : Cardinal.mk U < Cardinal.mk T := by
    rw [Cardinal.mk_range_eq _ f.injective, Cardinal.mk_ord_toType]
    exact h
  refine ⟨U, hU, hc, ⟨⟨fun p => ⟨f p, mem_range_self p⟩, ?_⟩⟩⟩
  intro a b hab
  exact f.injective (congrArg (fun y : U => y.val) hab)

theorem rises {T : Set ℝ} {h : Move T → Level T} {A : ℕ → Move T}
    (hn : ¬ ∃ i k, ∀ n ≥ k, h (A n) = i) :
    ∀ k, ∃ n ≥ k, h (A n) < h (A (n + 1)) := by
  intro k
  by_contra! hb
  have ha : Antitone (fun m => h (A (k + m))) := antitone_nat_of_succ_le fun m => by
    simpa only [Nat.add_assoc] using hb (k + m) (by omega)
  obtain ⟨j, hj⟩ := WellFoundedLT.antitone_chain_condition ha
  apply hn
  refine ⟨h (A (k + j)), k + j, fun n hn => ?_⟩
  have hnj : j ≤ n - k := by omega
  have he : k + (n - k) = n := by omega
  exact he ▸ (hj (n - k) hnj).symm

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

theorem height_le_of_almostLe {T : Set ℝ} {e : T ≃ Level T}
    {h : Move T → Level T} (hh : LeastHeight e h) {A B : Move T}
    (hab : AlmostLe A B) : h A ≤ h B := by
  classical
  apply hh.2 A (h B)
  apply (hab.union (hh.1 B)).subset
  rintro x ⟨hx, hi⟩
  by_cases hb : x ∈ B.val
  · exact Or.inr ⟨hb, hi⟩
  · exact Or.inl ⟨hx, hb⟩

theorem infinite_between {T : Set ℝ} {e : T ≃ Level T}
    {h : Move T → Level T} (hh : LeastHeight e h) (A : Move T)
    {i : Level T} (hi : i < h A) :
    ((A.val ∩ Prefix e (h A)) \ Prefix e i).Infinite := by
  classical
  intro hf
  apply hi.not_ge (hh.2 A i ?_)
  apply (hf.union (hh.1 A)).subset
  rintro x ⟨hx, hxi⟩
  by_cases hp : x ∈ Prefix e (h A)
  · exact Or.inl ⟨⟨hx, hp⟩, hxi⟩
  · exact Or.inr ⟨hx, hp⟩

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

private def InfinitelyDecreases {T : Set ℝ} (h : Move T → Level T) (A : ℕ → Move T) :
    Prop :=
  ∀ k, ∃ n ≥ k, h (A (n + 1)) < h (A n)

/-- A smaller-set strategy covers a tail that keeps a usable cut. -/
def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T),
    Cardinal.aleph0 < (Cardinal.mk T).ord.cof →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U) →
    ∃ h : Move T → Level T, LeastHeight e h ∧ ∀ L : Menu T,
      WinsWhen (HasTailBound e h L)

/-- Increasing height changes beyond every finite initial part. -/
def H2 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T),
    RegularInput T → LeastHeight e h →
    ∃ L : Menu T, WinsWhen (fun A x => Escapes e h L A x ∧ EventuallyNondecreasing h A)

/-- Height changes in both directions beyond every finite initial part. -/
def H3 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T),
    RegularInput T → LeastHeight e h →
    ∃ L : Menu T, WinsWhen (fun A x => Escapes e h L A x ∧ InfinitelyDecreases h A)

theorem compareCases {T : Set ℝ} {h : Move T → Level T} {A : ℕ → Move T} :
    EventuallyNondecreasing h A ∨ InfinitelyDecreases h A := by
  by_cases hm : EventuallyNondecreasing h A
  · exact Or.inl hm
  · refine Or.inr (fun k => ?_)
    by_contra! hn
    exact hm ⟨k, hn⟩

theorem useMenu {T : Set ℝ} {e : T ≃ Level T} {h : Move T → Level T}
    {L : Menu T} {P : (ℕ → Move T) → Prop}
    (hlocal : WinsWhen (HasTailBound e h L))
    (hother : WinsWhen (fun A x => Escapes e h L A x ∧ P A)) :
    WinsWhen (fun A x => (∃ hx, ReducedPlay e A x hx) ∧ P A) := by
  classical
  obtain ⟨F, hF⟩ := hlocal
  obtain ⟨G, hG⟩ := hother
  refine ⟨fun n A B => F n A B ∪ G n A B, ?_⟩
  rintro A x hx ⟨hr, hp⟩
  by_cases ht : HasTailBound e h L A x
  · obtain ⟨n, hn⟩ := hF A x hx ht
    exact ⟨n, Finset.mem_union_left _ hn⟩
  · have hn : ¬ ∃ i k, ∀ n ≥ k, h (A n) = i := by
      rintro ⟨i, k, hi⟩
      exact ht ⟨i, k, fun n hn => Or.inl (hi n hn)⟩
    obtain ⟨n, hm⟩ := hG A x hx ⟨⟨hr, ht, rises hn⟩, hp⟩
    exact ⟨n, Finset.mem_union_right _ hm⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 T hlarge hcof hsmall hcoh hcover hbounded hreg
  let hi : RegularInput T := ⟨hlarge, hcof, hsmall, hcoh, hcover, hbounded, hreg⟩
  have ecard : Cardinal.mk T = Cardinal.mk (Level T) := (Cardinal.mk_ord_toType _).symm
  obtain ⟨e⟩ := Cardinal.eq.mp ecard
  obtain ⟨h, hh, hlocal⟩ := h1 T e hcof hsmall
  have hp : Cardinal.aleph 1 < Cardinal.mk T := by
    apply lt_trans _ hlarge
    exact Cardinal.aleph_lt_aleph.mpr Ordinal.one_lt_omega0
  obtain ⟨U, hUT, hUlt, ⟨j⟩⟩ := codeSpace T hp
  let c (A : Move T) : A.val ↪ U := (position e A).trans j
  refine ⟨U, hUT, hUlt, c, ?_⟩
  obtain ⟨L₂, hL₂⟩ := h2 T e h hi hh
  obtain ⟨L₃, hL₃⟩ := h3 T e h hi hh
  obtain ⟨F, hF⟩ := useMenu (hlocal L₂) hL₂
  obtain ⟨G, hG⟩ := useMenu (hlocal L₃) hL₃
  refine ⟨fun n A B => F n A B ∪ G n A B, ?_⟩
  intro A hd hc hinf x hx hclock hchange
  have hr : ReducedPlay e A x hx := by
    refine ⟨hd, hc, hinf, hclock, ?_⟩
    rintro ⟨k, p, hk⟩
    apply hchange
    exact ⟨k, j p, fun n hn => congrArg j (hk n hn)⟩
  rcases compareCases (h := h) (A := A) with hm | hm
  · obtain ⟨n, hn⟩ := hF A x hx ⟨⟨hx, hr⟩, hm⟩
    exact ⟨n, Finset.mem_union_left _ hn⟩
  · obtain ⟨n, hn⟩ := hG A x hx ⟨⟨hx, hr⟩, hm⟩
    exact ⟨n, Finset.mem_union_right _ hn⟩

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1
