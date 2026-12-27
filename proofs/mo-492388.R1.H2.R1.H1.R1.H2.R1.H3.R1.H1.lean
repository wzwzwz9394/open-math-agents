import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set

namespace OMA.P_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1

abbrev Move (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}
abbrev Level (T : Set ℝ) := (Cardinal.mk T).ord.ToType

def Win (T : Set ℝ) : Prop :=
  ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ T) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))

def Prefix {T : Set ℝ} (e : T ≃ Level T) (i : Level T) : Set ℝ :=
  Subtype.val '' (e ⁻¹' Iio i)

def LeastHeight {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T) : Prop :=
  (∀ A, (A.val \ Prefix e (h A)).Finite) ∧
  ∀ A i, (A.val \ Prefix e i).Finite → h A ≤ i

abbrev Menu (T : Set ℝ) := ℕ → Move T → Move T → Finset (Level T)

def HasTailBound {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (L : Menu T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ i k, ∀ n ≥ k, h (A n) = i ∨ h (A (n + 1)) = i ∨
    (x ∈ Prefix e i ∧ i ∈ L n (A n) (A (n + 1)))

def WinsWhen {T : Set ℝ} (P : (ℕ → Move T) → ℝ → Prop) : Prop :=
  ∃ F : ℕ → Move T → Move T → Finset ℝ,
    ∀ A : ℕ → Move T, ∀ x, (∀ n, x ∈ (A n).val) → P A x →
      ∃ n, x ∈ F n (A n) (A (n + 1))

def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T),
    Cardinal.aleph0 < (Cardinal.mk T).ord.cof →
    (∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U) →
    ∃ h : Move T → Level T, LeastHeight e h ∧ ∀ L : Menu T,
      WinsWhen (HasTailBound e h L)

theorem prefix_subset {T : Set ℝ} (e : T ≃ Level T) (i : Level T) : Prefix e i ⊆ T := by
  rintro x ⟨z, _, rfl⟩
  exact z.property

theorem prefix_card {T : Set ℝ} (e : T ≃ Level T) (i : Level T) :
    Cardinal.mk (Prefix e i) < Cardinal.mk T := by
  let f : (e ⁻¹' Iio i : Set T) → Iio i := fun z => ⟨e z.val, z.property⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (e.injective (congrArg Subtype.val hab))
  have hi : Cardinal.mk (Iio i) < Cardinal.mk T := by
    have he : (Cardinal.mk (Level T)).ord = Ordinal.type (α := Level T) (· < ·) := by
      simp [Level]
    simpa only [Level, Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt i he
  exact Cardinal.mk_image_le.trans_lt ((Cardinal.mk_le_of_injective hf).trans_lt hi)

theorem has_height {T : Set ℝ} (e : T ≃ Level T)
    (hc : Cardinal.aleph0 < (Cardinal.mk T).ord.cof) :
    ∃ h : Move T → Level T, LeastHeight e h := by
  classical
  have hb (A : Move T) : ∃ i, A.val ⊆ Prefix e i := by
    let Q : Set T := Subtype.val ⁻¹' A.val
    have hQ : Q.Countable := A.property.1.preimage Subtype.val_injective
    have hnc : ¬ IsCofinal (e '' Q) := by
      intro hcof
      have hle := (Order.cof_le hcof).trans
        (Cardinal.le_aleph0_iff_set_countable.mpr (hQ.image e))
      rw [Ordinal.cof_toType] at hle
      exact hc.not_ge hle
    obtain ⟨i, hi⟩ := not_isCofinal_iff.mp hnc
    refine ⟨i, fun x hx => ?_⟩
    let z : T := ⟨x, A.property.2 hx⟩
    exact ⟨z, hi _ ⟨z, hx, rfl⟩, rfl⟩
  have hleast (A : Move T) :
      ∃ i, (A.val \ Prefix e i).Finite ∧
        ∀ j, (A.val \ Prefix e j).Finite → i ≤ j := by
    obtain ⟨j, hj⟩ := hb A
    have hn : {i | (A.val \ Prefix e i).Finite}.Nonempty :=
      ⟨j, finite_empty.subset fun x hx => False.elim (hx.2 (hj hx.1))⟩
    obtain ⟨i, hi, hm⟩ := (IsWellFounded.wf :
      WellFounded ((· < ·) : Level T → Level T → Prop)).has_min _ hn
    exact ⟨i, hi, fun j hj => le_of_not_gt (hm j hj)⟩
  choose h hh hm using hleast
  exact ⟨h, hh, hm⟩

theorem tail_bound_wins {T : Set ℝ} {e : T ≃ Level T}
    {h : Move T → Level T} (hh : LeastHeight e h)
    (hsm : ∀ U : Set ℝ, U ⊆ T → Cardinal.mk U < Cardinal.mk T → Win U)
    (L : Menu T) : WinsWhen (HasTailBound e h L) := by
  classical
  have hw (i : Level T) := hsm (Prefix e i) (prefix_subset e i) (prefix_card e i)
  choose F hF using hw
  let trim (i : Level T) (A : Move T) := A.val ∩ Prefix e i
  let schedules (i : Level T) (n : ℕ) (A B : Move T) :=
    (Finset.range (n + 1)).biUnion fun j => F i j (trim i A) (trim i B)
  let outside (A : Move T) := (hh.1 A).toFinset
  let cuts (n : ℕ) (A B : Move T) := insert (h A) (insert (h B) (L n A B))
  refine ⟨fun n A B => (outside A ∪ outside B) ∪
    (cuts n A B).biUnion (fun i => schedules i n A B), ?_⟩
  rintro A x hx ⟨i, k, hk⟩
  by_cases hxi : x ∈ Prefix e i
  · obtain ⟨j, hj⟩ := hF i (fun n => trim i (A (k + n)))
      (fun n => (A (k + n)).property.1.mono inter_subset_left)
      (fun _ => inter_subset_right) x (fun n => ⟨hx (k + n), hxi⟩)
    have hj' : x ∈ F i j (trim i (A (k + j))) (trim i (A (k + j + 1))) := by
      simpa only [Nat.add_assoc] using hj
    refine ⟨k + j, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, ?_, ?_⟩)⟩
    · rcases hk (k + j) (by omega) with ha | hb | ⟨_, hm⟩
      · exact ha ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hb ▸ Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)
    · exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega), hj'⟩
  · refine ⟨k, Finset.mem_union_left _ ?_⟩
    rcases hk k le_rfl with hp | hp | ⟨hi, _⟩
    · exact Finset.mem_union_left _ ((hh.1 _).mem_toFinset.mpr ⟨hx k, hp ▸ hxi⟩)
    · exact Finset.mem_union_right _ ((hh.1 _).mem_toFinset.mpr ⟨hx (k + 1), hp ▸ hxi⟩)
    · exact False.elim (hxi hi)

theorem local_case : H1 := by
  intro T e hc hsm
  obtain ⟨h, hh⟩ := has_height e hc
  exact ⟨h, hh, tail_bound_wins hh hsm⟩

end OMA.P_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := OMA.P_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1.local_case
