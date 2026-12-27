import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-! Finite menus for iterated block accumulation cuts on forward plays. -/

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open private Move Level LeastHeight Prefix prefix_mono Menu HasTailBound WinsWhen AlmostLe from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private Width levelIso ordinalOf block offset Fiber InsideFiberTail from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private RegularInput RegularInput.large Projection projectedIndex CrossingPlay ForwardTail from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

private def Blocks {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (s : Set ℝ) :
    Set (Level T) := block e '' {y : A.val | y.val ∈ s}

private theorem blocks_mono {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    {s u : Set ℝ} (hs : s ⊆ u) : Blocks e A s ⊆ Blocks e A u :=
  image_mono (fun _ hx => hs hx)

private theorem blocks_of_almostLe {T : Set ℝ} (e : T ≃ Level T) {A B : Move T}
    (hab : AlmostLe A B) {s : Set ℝ} (hs : (Blocks e A s).Infinite) :
    (Blocks e B s).Infinite := by
  let D := block e '' (Subtype.val ⁻¹' (A.val \ B.val) : Set A.val)
  have hD : D.Finite := (hab.preimage Subtype.val_injective.injOn).image _
  refine (hs.sdiff hD).mono ?_
  rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
  by_cases hb : y.val ∈ B.val
  · exact ⟨⟨y.val, hb⟩, hy, rfl⟩
  · exact False.elim (hn ⟨y, ⟨y.property, hb⟩, rfl⟩)

private def Accum {T : Set ℝ} (e : T ≃ Level T) (A : Move T) : Set (Level T) :=
  {i | (Blocks e A (Prefix e i)).Infinite ∧
    ∀ j < i, (Blocks e A (Prefix e i \ Prefix e j)).Infinite}

private theorem accum_mono {T : Set ℝ} (e : T ≃ Level T) {A B : Move T}
    (hab : AlmostLe A B) : Accum e A ⊆ Accum e B := by
  rintro i ⟨hi, h⟩
  exact ⟨blocks_of_almostLe e hab hi, fun j hj => blocks_of_almostLe e hab (h j hj)⟩

private theorem same_block_offset {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    {x y : A.val} (hb : block e x = block e y) (hr : offset e x = offset e y) : x = y := by
  have hd := congrArg Subtype.val ((levelIso T).injective hb)
  have hm := congrArg Subtype.val (Ordinal.ToType.mk.injective hr)
  change ordinalOf e x / Width = ordinalOf e y / Width at hd
  change ordinalOf e x % Width = ordinalOf e y % Width at hm
  have he : ordinalOf e x = ordinalOf e y := by
    rw [← Ordinal.div_add_mod (ordinalOf e x) Width,
      ← Ordinal.div_add_mod (ordinalOf e y) Width, hd, hm]
  apply Subtype.ext
  exact congrArg (fun z : T => z.val)
    (e.injective ((levelIso T).symm.injective (Subtype.ext he)))

private theorem infinite_blocks_above {T : Set ℝ} (e : T ≃ Level T)
    (h : Move T → Level T) (hh : LeastHeight e h) (A : Move T) (x : A.val)
    (hx : x.val ∈ Prefix e (h (Fiber e A (offset e x)))) :
    (Blocks e A (Prefix e (h A) \ Prefix e (e ⟨x.val, A.property.2 x.property⟩))).Infinite := by
  let b := e ⟨x.val, A.property.2 x.property⟩
  let R := Fiber e A (offset e x)
  have hlt : b < h R := by
    obtain ⟨y, hy, he⟩ := hx
    have hxy : y = ⟨x.val, A.property.2 x.property⟩ := Subtype.ext he
    subst y
    exact hy
  have hinf : (R.val \ Prefix e b).Infinite :=
    fun hf => hlt.not_ge (hh.2 R b hf)
  have hin : ((R.val \ Prefix e b) \ (A.val \ Prefix e (h A))).Infinite :=
    hinf.sdiff (hh.1 A)
  let S : Set A.val := {y | offset e y = offset e x ∧
    y.val ∈ Prefix e (h A) \ Prefix e b}
  have hinS : S.Infinite := by
    intro hS
    apply hin
    refine (hS.image Subtype.val).subset ?_
    rintro _ ⟨⟨⟨y, hy, rfl⟩, hby⟩, hAy⟩
    exact ⟨y, ⟨hy, by
      exact ⟨by_contra fun hn => hAy ⟨y.property, hn⟩, hby⟩⟩, rfl⟩
  refine (hinS.image ?_).mono (image_mono fun y hy => hy.2)
  intro y hy z hz hb
  exact same_block_offset e A hb (hy.1.trans hz.1.symm)

private theorem accum_above {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    (b u : Level T) (h : (Blocks e A (Prefix e u \ Prefix e b)).Infinite) :
    ∃ i ∈ Accum e A, b < i := by
  let S := {i | (Blocks e A (Prefix e i \ Prefix e b)).Infinite}
  let hs : S.Nonempty := ⟨u, h⟩
  let wf : WellFounded ((· < ·) : Level T → Level T → Prop) := wellFounded_lt
  let i := wf.min S hs
  have hi : i ∈ S := wf.min_mem S hs
  have hbi : b < i := by
    by_contra! hle
    apply hi
    have he : Prefix e i \ Prefix e b = ∅ :=
      sdiff_eq_empty.mpr (prefix_mono hle)
    simp [Blocks, he]
  refine ⟨i, ⟨hi.mono (blocks_mono e A sdiff_subset), ?_⟩, hbi⟩
  intro j hj
  by_cases hjb : j ≤ b
  · exact hi.mono (blocks_mono e A (fun y hy => ⟨hy.1, fun h => hy.2 (prefix_mono hjb h)⟩))
  · have hjfin : (Blocks e A (Prefix e j \ Prefix e b)).Finite := by
      by_contra hfin
      exact (wf.not_lt_min S (show j ∈ S from hfin)) hj
    refine (hi.sdiff hjfin).mono ?_
    rintro _ ⟨⟨y, ⟨hiy, hby⟩, rfl⟩, hny⟩
    exact ⟨y, ⟨hiy, fun hjy => hny ⟨y, ⟨hjy, hby⟩, rfl⟩⟩, rfl⟩

private def LimitCuts {I : Type} [LinearOrder I] (S : Set I) : Set I :=
  {i | (S ∩ Iio i).Infinite ∧ ∀ j < i, (S ∩ Ico j i).Infinite}

private theorem limitCuts_mono {I : Type} [LinearOrder I] {S U : Set I}
    (h : S ⊆ U) : LimitCuts S ⊆ LimitCuts U := by
  rintro i ⟨hi, hwide⟩
  exact ⟨hi.mono (inter_subset_inter_left _ h),
    fun j hj => (hwide j hj).mono (inter_subset_inter_left _ h)⟩

private theorem limitCuts_bounded {I : Type} [LinearOrder I] {S : Set I} {u : I}
    (hs : S ⊆ Iic u) : LimitCuts S ⊆ Iic u := by
  rintro i ⟨_, hi⟩
  apply le_of_not_gt
  intro hui
  apply hi u hui
  refine (finite_singleton u).subset ?_
  rintro j ⟨hj, hji⟩
  exact (le_antisymm (hs hj) hji.1)

private theorem exists_limitCut_above {I : Type} [LinearOrder I] [WellFoundedLT I]
    {S : Set I} {b u : I} (hs : S ⊆ Iic u) (hb : (S ∩ Ioi b).Infinite) :
    ∃ i ∈ LimitCuts S, b < i := by
  let C : Set I := {i | (S ∩ Ioc b i).Infinite}
  have hu : u ∈ C :=
    hb.mono (fun y hy => ⟨hy.1, hy.2, hs hy.1⟩)
  let i := wellFounded_lt.min C ⟨u, hu⟩
  have hi : i ∈ C := wellFounded_lt.min_mem C ⟨u, hu⟩
  have hlt : b < i := by
    by_contra! h
    apply hi
    exact finite_empty.subset (fun y hy => (hy.2.1.not_ge (hy.2.2.trans h)).elim)
  have hlow : (S ∩ Ioo b i).Infinite := by
    refine (hi.sdiff (finite_singleton i)).mono ?_
    intro y hy
    exact ⟨hy.1.1, hy.1.2.1, lt_of_le_of_ne hy.1.2.2 hy.2⟩
  refine ⟨i, ⟨hlow.mono (fun y hy => ⟨hy.1, hy.2.2⟩), ?_⟩, hlt⟩
  intro j hj
  by_cases h : j ≤ b
  · exact hlow.mono (fun y hy => ⟨hy.1, h.trans hy.2.1.le, hy.2.2⟩)
  · have hjf : (S ∩ Ioc b j).Finite := by
      by_contra hf
      exact (wellFounded_lt.not_lt_min C (show j ∈ C from hf)) hj
    refine (hlow.sdiff hjf).mono ?_
    intro y hy
    exact ⟨hy.1.1, le_of_not_gt fun hyj => hy.2 ⟨hy.1.1, hy.1.2.1, hyj.le⟩, hy.1.2.2⟩

private theorem accum_bounded {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) : Accum e A ⊆ Iic (h A) := by
  rintro i ⟨_, hi⟩
  change i ≤ h A
  apply le_of_not_gt
  intro hlt
  apply hi (h A) hlt
  refine (((hh.1 A).preimage Subtype.val_injective.injOn).image (block e : A.val → Level T)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, ⟨y.property, hy.2⟩, rfl⟩

private def Layer {T : Set ℝ} (e : T ≃ Level T) (A : Move T) : ℕ → Set (Level T)
  | 0 => Accum e A
  | d + 1 => LimitCuts (Layer e A d)

private theorem layer_mono {T : Set ℝ} (e : T ≃ Level T) {A B : Move T}
    (hab : AlmostLe A B) (d : ℕ) : Layer e A d ⊆ Layer e B d := by
  induction d with
  | zero => exact accum_mono e hab
  | succ d ih => exact limitCuts_mono ih

private theorem layer_bounded {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) (d : ℕ) : Layer e A d ⊆ Iic (h A) := by
  induction d with
  | zero => exact accum_bounded e h hh A
  | succ d ih => exact limitCuts_bounded ih

private theorem finiteTail_exists {I : Type} [LinearOrder I] {S : Set I} {u : I}
    (hs : S ⊆ Iic u) : (Set.ofPred (fun i => (S ∩ Ioi i).Finite)).Nonempty := by
  refine ⟨u, finite_empty.subset ?_⟩
  rintro y ⟨hy, h⟩
  exact (h.not_ge (hs hy)).elim

private noncomputable def tailStart {I : Type} [LinearOrder I] [WellFoundedLT I]
    (S : Set I) {u : I} (hs : S ⊆ Iic u) : I :=
  wellFounded_lt.min _ (finiteTail_exists hs)

private noncomputable def finiteTail {I : Type} [LinearOrder I] [WellFoundedLT I]
    (S : Set I) {u : I} (hs : S ⊆ Iic u) : Finset I :=
  (wellFounded_lt.min_mem _ (finiteTail_exists hs)).toFinset

private theorem mem_finiteTail {I : Type} [LinearOrder I] [WellFoundedLT I]
    {S : Set I} {u : I} (hs : S ⊆ Iic u) {b i : I} (hi : i ∈ S) (hbi : b < i)
    (hf : (S ∩ Ioi b).Finite) : i ∈ finiteTail S hs := by
  have hmin : tailStart S hs ≤ b :=
    le_of_not_gt (wellFounded_lt.not_lt_min _ (show b ∈ Set.ofPred (fun j => (S ∩ Ioi j).Finite)
      from hf))
  exact (Finite.mem_toFinset _).mpr ⟨hi, hmin.trans_lt hbi⟩

private def CutSet {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (d m : ℕ)
    (i : Level T) : Prop :=
  ∃ s : Finset (Level T), s.card = m + 1 ∧ ∀ y ∈ s, y ∈ Layer e A d ∧ y ≤ i

private theorem cutSet_mono {T : Set ℝ} (e : T ≃ Level T) {A B : Move T}
    (hab : AlmostLe A B) {d m : ℕ} {i : Level T} (h : CutSet e A d m i) :
    CutSet e B d m i := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun y hy => ⟨layer_mono e hab d (h y hy).1, (h y hy).2⟩⟩

private noncomputable def cut {T : Set ℝ} (e : T ≃ Level T)
    (h : Move T → Level T) (A : Move T) (d m : ℕ) : Level T := by
  classical
  exact if hn : (Set.ofPred (CutSet e A d m)).Nonempty then
    wellFounded_lt.min _ hn
  else h A

private theorem cut_mem {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    {A : Move T} {d m : ℕ} (hn : (Set.ofPred (CutSet e A d m)).Nonempty) :
    CutSet e A d m (cut e h A d m) := by
  rw [cut, dif_pos hn]
  change wellFounded_lt.min _ hn ∈ Set.ofPred (CutSet e A d m)
  exact wellFounded_lt.min_mem _ hn

private theorem cut_le {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    {A : Move T} {d m : ℕ} {i : Level T} (hi : CutSet e A d m i) :
    cut e h A d m ≤ i := by
  have hn : (Set.ofPred (CutSet e A d m)).Nonempty := ⟨i, hi⟩
  rw [cut, dif_pos hn]
  exact le_of_not_gt (wellFounded_lt.not_lt_min (Set.ofPred (CutSet e A d m)) hi)

-- Test the first cuts at each accessible depth and include its finite terminal tail.
private noncomputable def cutMenu {T : Set ℝ} (e : T ≃ Level T)
    (h : Move T → Level T) (hh : LeastHeight e h) : Menu T := by
  classical
  exact fun n A _ => (Finset.range (n + 1)).biUnion fun d =>
    ((Finset.range (n + 1)).image (cut e h A d)) ∪
      finiteTail (Layer e A d) (layer_bounded e h hh A d)

private theorem stable_cut {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    {A : ℕ → Move T} {k d m : ℕ}
    (hf : ∀ n ≥ k, AlmostLe (A n) (A (n + 1)))
    (hav : (Set.ofPred (CutSet e (A k) d m)).Nonempty) :
    ∃ i l, k ≤ l ∧ CutSet e (A l) d m i ∧ ∀ n ≥ l, cut e h (A n) d m = i := by
  have he (n : ℕ) (hn : k ≤ n) : (Set.ofPred (CutSet e (A n) d m)).Nonempty := by
    induction n, hn using Nat.le_induction with
    | base => exact hav
    | succ j hj ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨i, cutSet_mono e (hf j hj) hi⟩
  have hanti : Antitone (fun j => cut e h (A (k + j)) d m) := by
    apply antitone_nat_of_succ_le
    intro j
    have hj : k ≤ k + j := Nat.le_add_right k j
    exact cut_le e h (cutSet_mono e (hf _ hj) (cut_mem e h (he _ hj)))
  obtain ⟨j, hj⟩ := WellFoundedLT.antitone_chain_condition hanti
  refine ⟨cut e h (A (k + j)) d m, k + j, Nat.le_add_right _ _,
    cut_mem e h (he _ (Nat.le_add_right _ _)), ?_⟩
  intro n hn
  have hn' : j ≤ n - k := by omega
  have eq : k + (n - k) = n := by omega
  simpa only [eq] using (hj (n - k) hn').symm

private def DeepCuts {T : Set ℝ} (e : T ≃ Level T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ hx : x ∈ T,
    (∀ d : ℕ, ∃ k, ∀ n ≥ k, ∃ i ∈ Layer e (A n) d, e ⟨x, hx⟩ < i) ∧
    ∀ d m : ℕ, ∃ k, ∀ n ≥ k, CutSet e (A n) d m (e ⟨x, hx⟩)

private theorem force_deep_cuts {T : Set ℝ} (e : T ≃ Level T)
    (h : Move T → Level T) (hh : LeastHeight e h) (A : ℕ → Move T) (x : ℝ)
    (hf : ForwardTail A) (hin : InsideFiberTail e h A x)
    (hbound : ¬ HasTailBound e h (cutMenu e h hh) A x) : DeepCuts e A x := by
  classical
  obtain ⟨k, hk⟩ := hf
  obtain ⟨hx, l, hl⟩ := hin
  let b := e ⟨x, (A 0).property.2 (hx 0)⟩
  have rise (d r n : ℕ) (hr : k ≤ r) (hn : r ≤ n) :
      Layer e (A r) d ⊆ Layer e (A n) d := by
    induction n, hn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ j hj ih => exact ih.trans (layer_mono e (hk j (hr.trans hj)) d)
  have above (d : ℕ) : ∃ r ≥ k, ∃ i ∈ Layer e (A r) d, b < i := by
    induction d with
    | zero =>
      let r := max k l
      exact ⟨r, le_max_left _ _, accum_above e (A r) b (h (A r))
        (infinite_blocks_above e h hh (A r) ⟨x, hx r⟩ (hl r (le_max_right _ _)))⟩
    | succ d ih =>
      -- If the next layer has no cut above the point, the present layer supplies a fixed terminal cut.
      obtain ⟨r, hr, i, hi, hbi⟩ := ih
      by_contra hn
      apply hbound
      refine ⟨i, max r d, fun n hn' => Or.inr (Or.inr ⟨
        ⟨⟨x, (A 0).property.2 (hx 0)⟩, hbi, rfl⟩, ?_⟩)⟩
      have hnr : r ≤ n := (le_max_left r d).trans hn'
      have hfin : (Layer e (A n) d ∩ Ioi b).Finite := by
        by_contra hinf
        have huv := layer_bounded e h hh (A n) d
        obtain ⟨j, hj, hbj⟩ := exists_limitCut_above huv hinf
        exact hn ⟨n, hr.trans hnr, j, hj, hbj⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨d, Finset.mem_range.mpr (by omega), Finset.mem_union_right _ ?_⟩
      exact mem_finiteTail (layer_bounded e h hh (A n) d) (rise d r n hr hnr hi) hbi hfin
  have habove (d : ℕ) : ∃ r, ∀ n ≥ r, ∃ i ∈ Layer e (A n) d, b < i := by
    obtain ⟨r, hr, i, hi, hbi⟩ := above d
    exact ⟨r, fun n hn => ⟨i, rise d r n hr hn hi, hbi⟩⟩
  have normalize (d m r : ℕ) (hr : k ≤ r)
      (hav : (Set.ofPred (CutSet e (A r) d m)).Nonempty) :
      ∃ s, ∀ n ≥ s, CutSet e (A n) d m b := by
    obtain ⟨i, s, hrs, hsi, hstable⟩ :=
      stable_cut e h (fun n hn => hk n (hr.trans hn)) hav
    have hi : i ≤ b := by
      by_contra! hlt
      apply hbound
      refine ⟨i, max s (max d m), fun n hn => Or.inr (Or.inr ⟨
        ⟨⟨x, (A 0).property.2 (hx 0)⟩, hlt, rfl⟩, ?_⟩)⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨d, Finset.mem_range.mpr (by omega), Finset.mem_union_left _ ?_⟩
      exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega),
        hstable n ((le_max_left s (max d m)).trans hn)⟩
    refine ⟨s, fun n hn => ?_⟩
    obtain ⟨v, hv, hv'⟩ := hsi
    exact ⟨v, hv, fun y hy => ⟨rise d s n (hr.trans hrs) hn (hv' y hy).1,
      (hv' y hy).2.trans hi⟩⟩
  refine ⟨(A 0).property.2 (hx 0), habove, fun d m => ?_⟩
  obtain ⟨l, hl⟩ := habove d
  induction m with
  | zero =>
    obtain ⟨i, hi, _⟩ := hl (max k l) (le_max_right _ _)
    apply normalize d 0 (max k l) (le_max_left _ _)
    refine ⟨i, {i}, by simp, ?_⟩
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact ⟨hi, le_rfl⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    let r := max k (max l s)
    have hr : k ≤ r := le_max_left _ _
    have hrs : s ≤ r := (le_max_right l s).trans (le_max_right k _)
    have hrl : l ≤ r := (le_max_left l s).trans (le_max_right k _)
    obtain ⟨v, hv, hv'⟩ := hs r hrs
    obtain ⟨i, hi, hbi⟩ := hl r hrl
    have hni : i ∉ v := fun hmem => hbi.not_ge (hv' i hmem).2
    apply normalize d (m + 1) r hr
    refine ⟨i, insert i v, by rw [Finset.card_insert_of_notMem hni, hv], ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨hi, le_rfl⟩
    · exact ⟨(hv' y hy).1, (hv' y hy).2.trans hbi.le⟩

/-- Choose a menu that forces arbitrarily deep block accumulation cuts
on both sides of the persistent point on every remaining forward play. -/
def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T),
    LeastHeight e h → ∃ L : Menu T,
    ∀ A x, ForwardTail A → InsideFiberTail e h A x →
      ¬ HasTailBound e h L A x → DeepCuts e A x

/-- Handle forward crossing plays after they pass the accumulation-cut test. -/
def H2 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (hi : RegularInput T),
    LeastHeight e h → ∃ (p : ℕ → Projection) (L : Menu T),
      WinsWhen (fun A x => CrossingPlay e h (RegularInput.large hi) L A x ∧ ForwardTail A ∧
        InsideFiberTail e h A x ∧ DeepCuts e A x ∧
        ∃ hx : ∀ n, x ∈ (A n).val,
          ∀ j k, ∃ n ≥ k,
            projectedIndex e (p j) (A n) ⟨x, hx n⟩ <
              projectedIndex e (p j) (A (n + 1)) ⟨x, hx (n + 1)⟩)

theorem normalizeCuts : H1 := by
  intro T e h hh
  exact ⟨cutMenu e h hh, fun A x => force_deep_cuts e h hh A x⟩

private theorem tailBound_mono {T : Set ℝ} {e : T ≃ Level T} {h : Move T → Level T}
    {L M : Menu T} {A : ℕ → Move T} {x : ℝ}
    (hs : ∀ n U V, L n U V ⊆ M n U V) :
    HasTailBound e h L A x → HasTailBound e h M A x := by
  rintro ⟨i, k, hi⟩
  refine ⟨i, k, fun n hn => ?_⟩
  rcases hi n hn with h | h | ⟨hp, hm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨hp, hs _ _ _ hm⟩)

theorem main : H1 → H2 → OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 T e h hi hh
  obtain ⟨L, hL⟩ := h1 T e h hh
  obtain ⟨p, M, F, hF⟩ := h2 T e h hi hh
  let U : Menu T := fun n A B => L n A B ∪ M n A B
  refine ⟨p, U, F, ?_⟩
  intro A x hx hp
  obtain ⟨hc, hf, hi, hr⟩ := hp
  have hnL : ¬ HasTailBound e h L A x := fun hb =>
    hc.1.2.1 (tailBound_mono (fun _ _ _ => Finset.subset_union_left) hb)
  have hnM : ¬ HasTailBound e h M A x := fun hb =>
    hc.1.2.1 (tailBound_mono (fun _ _ _ => Finset.subset_union_right) hb)
  exact hF A x hx ⟨⟨⟨hc.1.1, hnM, hc.1.2.2⟩, hc.2⟩, hf, hi, hL A x hf hi hnL, hr⟩

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
