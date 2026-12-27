import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1

open private Level Move LeastHeight Prefix Menu HasTailBound WinsWhen AlmostLe prefix_mono
  from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private levelOrd width_ne Offset Index Code indexZero fits Projection RegularInput RegularInput.large RegularInput.smallerWins
  ForwardTail winsStableCode from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private restrictMove localPlay interval localForward pointLevel mem_prefix_iff omegaRank omegaRank_le omegaWindow
  omegaWindowInside omegaWindowBelow ladder ladderIndex ladderIndexSpec windowLadder restrictReply mem_restrictReply
  from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
open private Window StableCeilings Residual CutExhaustion countable_separated
  from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

private def OrdinaryCuts {T : Set ℝ} (e : T ≃ Level T) (A : Move T) : Set (Level T) :=
  {c | (A.val ∩ Prefix e c).Infinite ∧
    ∀ b < c, ((A.val ∩ Prefix e c) \ Prefix e b).Infinite}

private theorem ordinary_mono {T : Set ℝ} (e : T ≃ Level T) {A B : Move T}
    (hab : AlmostLe A B) : OrdinaryCuts e A ⊆ OrdinaryCuts e B := by
  intro c hc
  exact ⟨(hc.1.sdiff hab).mono (fun y hy =>
    ⟨by_contra fun hn => hy.2 ⟨hy.1.1, hn⟩, hy.1.2⟩),
    fun b hb => ((hc.2 b hb).sdiff hab).mono (fun y hy =>
      ⟨⟨by_contra fun hn => hy.2 ⟨hy.1.1.1, hn⟩, hy.1.1.2⟩, hy.1.2⟩)⟩

private theorem ordinary_countable {T : Set ℝ} (e : T ≃ Level T) (A : Move T) :
    (OrdinaryCuts e A).Countable := by
  let U := range (pointLevel e A)
  let _ : Countable A.val := A.property.1.to_subtype
  apply countable_separated (U := U) (countable_range _)
  intro a _ b hb hab
  obtain ⟨y, ⟨hy, hyb⟩, hya⟩ := (hb.2 a hab).nonempty
  exact ⟨pointLevel e A ⟨y, hy⟩, mem_range_self _,
    le_of_not_gt (fun h => hya ((mem_prefix_iff e A ⟨y, hy⟩ a).mpr h)),
    (mem_prefix_iff e A ⟨y, hy⟩ b).mp hyb⟩

private noncomputable def cutColor {T : Set ℝ} (c : Level T) : Offset :=
  Ordinal.ToType.mk ⟨levelOrd c % _, Ordinal.mod_lt _ width_ne⟩

private abbrev Scope := ℕ × ℕ

private def ScopedCuts {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (j : Scope) :
    Set (Level T) :=
  {c | c ∈ OrdinaryCuts e (restrictMove A (interval j.1)) ∧ (e.symm c).val ∈ interval j.2}

private theorem scoped_mono {T : Set ℝ} (e : T ≃ Level T) {A B : Move T}
    (hab : AlmostLe A B) (j : Scope) : ScopedCuts e A j ⊆ ScopedCuts e B j := by
  have hr : AlmostLe (restrictMove A (interval j.1)) (restrictMove B (interval j.1)) := by
    apply hab.subset
    rintro x ⟨⟨ha, hj⟩, hn⟩
    exact ⟨ha, fun hb => hn ⟨hb, hj⟩⟩
  rintro c ⟨hc, hj⟩
  exact ⟨ordinary_mono e hr hc, hj⟩

private theorem scoped_le {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (j : Scope) :
    ScopedCuts e A j ⊆ OrdinaryCuts e A := by
  have hr : AlmostLe (restrictMove A (interval j.1)) A := by
    apply finite_empty.subset
    rintro x ⟨⟨ha, _⟩, hn⟩
    exact (hn ha).elim
  intro c hc
  exact ordinary_mono e hr hc.1

private def ColorCuts {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (j : Scope) (r : Offset) :
    Set (Level T) :=
  {c | c ∈ ScopedCuts e A j ∧ cutColor (T := T) c = r}

private abbrev Lower {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (j : Scope) (c : Level T) :
    Set (Level T) :=
  ColorCuts e A j (cutColor (T := T) c) ∩ Iio c

private noncomputable def cutRank {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (j : Scope)
    (c : Level T) : Index :=
  Ordinal.ToType.mk ⟨Ordinal.type (α := Lower e A j c) (· < ·), by
    change Ordinal.type (α := Lower e A j c) (· < ·) < (Cardinal.aleph 1).ord
    apply Cardinal.lt_ord.mpr
    rw [Ordinal.card_type]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr
      ((ordinary_countable e A).mono (fun _ hy => scoped_le e A j hy.1.1))).trans_lt
        Cardinal.aleph0_lt_aleph_one⟩

private theorem rank_injective {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (j : Scope)
    {b c : Level T} (hb : b ∈ ScopedCuts e A j) (hc : c ∈ ScopedCuts e A j)
    (hr : cutColor (T := T) b = cutColor (T := T) c)
    (hq : cutRank e A j b = cutRank e A j c) : b = c := by
  let S : Set (Level T) := ColorCuts e A j (cutColor (T := T) c)
  let _ : IsWellOrder S (· < ·) :=
    (Subtype.val_injective : Function.Injective (Subtype.val : S → Level T)).isWellOrder (· < ·)
  let b' : S := ⟨b, hb, hr⟩
  let c' : S := ⟨c, hc, rfl⟩
  have asRank (a : S) :
      Ordinal.type (α := Lower e A j a.val) (· < ·) = Ordinal.typein (α := S) (· < ·) a := by
    rw [← Ordinal.type_Iio_lt a]
    have eq : cutColor (T := T) a.val = cutColor (T := T) c := a.property.2
    let f : ((· < ·) : Lower e A j a.val → Lower e A j a.val → Prop) ≃r
        ((· < ·) : Iio a → Iio a → Prop) :=
      ⟨⟨fun y => ⟨⟨y.val, y.property.1.1, y.property.1.2.trans eq⟩, y.property.2⟩,
        fun y => ⟨y.val.val, ⟨y.val.property.1, y.val.property.2.trans eq.symm⟩, y.property⟩,
        fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
    exact f.ordinalType_congr
  have h := congrArg Subtype.val (Ordinal.ToType.mk.injective hq)
  change Ordinal.type (α := Lower e A j b) (· < ·) =
    Ordinal.type (α := Lower e A j c) (· < ·) at h
  exact congrArg (Subtype.val : S → Level T) ((Ordinal.typein_injective (α := S) (· < ·))
    ((asRank b').symm.trans (h.trans (asRank c'))))

private noncomputable abbrev ceil {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : Move T) (x : A.val) : Level T := h (Window e A x)

private theorem ceil_mem {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) (x : A.val) (hi : (Window e A x).val.Infinite) :
    ceil e h A x ∈ OrdinaryCuts e A := by
  let W := Window e A x
  let c := h W
  have hsub : W.val ⊆ A.val := by rintro _ ⟨y, _, rfl⟩; exact y.property
  refine ⟨(hi.sdiff (hh.1 W)).mono (fun y hy => ⟨hsub hy.1,
    by_contra fun hc => hy.2 ⟨hy.1, hc⟩⟩), fun b hb => ?_⟩
  have hin : (W.val \ Prefix e b).Infinite := fun hf => hb.not_ge (hh.2 W b hf)
  exact (hin.sdiff (hh.1 W)).mono (fun y hy =>
    ⟨⟨hsub hy.1.1, by_contra fun hc => hy.2 ⟨hy.1.1, hc⟩⟩, hy.1.2⟩)

private theorem same_window {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) {x y : A.val}
    (hx : (Window e A x).val.Infinite) (hy : (Window e A y).val.Infinite)
    (hc : ceil e h A x = ceil e h A y) : omegaRank e A x = omegaRank e A y := by
  have nobelow (a b : A.val) (ha : (Window e A a).val.Infinite)
      (hb : pointLevel e A b < ceil e h A a) : ¬ omegaRank e A a < omegaRank e A b := by
    intro hlt
    apply ha
    refine (omegaWindowBelow e h hh A (omegaRank e A a) hb).subset ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨v, hv, rfl⟩, (mem_prefix_iff e A v _).mpr ?_⟩
    exact lt_of_not_ge fun hvb => hlt.not_ge ((omegaRank_le e A hvb).trans_eq hv)
  exact le_antisymm
    (le_of_not_gt (nobelow y x hy (hc ▸ omegaWindowInside e h hh A x rfl hx)))
    (le_of_not_gt (nobelow x y hx (hc.symm ▸ omegaWindowInside e h hh A y rfl hy)))

private theorem no_between {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) {x : A.val} {b : Level T}
    (hi : (Window e A x).val.Infinite) (hb : b ∈ OrdinaryCuts e A)
    (hxc : pointLevel e A x < b) (hbc : b < ceil e h A x) : False := by
  apply hb.2 _ hxc
  refine (omegaWindowBelow e h hh A (omegaRank e A x) hbc).subset ?_
  rintro y ⟨⟨hy, hyb⟩, hyx⟩
  let v : A.val := ⟨y, hy⟩
  have hvb := (mem_prefix_iff e A v b).mp hyb
  have hxv : pointLevel e A x ≤ pointLevel e A v :=
    le_of_not_gt fun ht => hyx ((mem_prefix_iff e A v _).mpr ht)
  have hq := omegaRank_le e A hxv
  have hqr : omegaRank e A v ≤ omegaRank e A x := by
    apply le_of_not_gt
    intro hlt
    apply hi
    refine (omegaWindowBelow e h hh A (omegaRank e A x)
      (hvb.trans hbc)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, (mem_prefix_iff e A w _).mpr
      (lt_of_not_ge fun hge => hlt.not_ge ((omegaRank_le e A hge).trans_eq hw))⟩
  exact ⟨⟨v, le_antisymm hqr hq, rfl⟩, hyb⟩

private abbrev CeilingCode := Index × Offset × ℕ

private noncomputable def pointCode {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (j : Scope) (A : Move T) (x : A.val) : CeilingCode :=
  (cutRank e A j (ceil e h A x), cutColor (T := T) (ceil e h A x),
    ladderIndex (ceil e h A x) (pointLevel e A x))

private def ScopedWindow {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (j : Scope) (A : Move T) : Set A.val :=
  {x | (Window e A x).val.Infinite ∧ ceil e h A x ∈ ScopedCuts e A j}

private theorem finiteBucket {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) (c : Level T) (u : ℕ) :
    {y : A.val | (Window e A y).val.Infinite ∧ ceil e h A y = c ∧
      ladderIndex c (pointLevel e A y) = u}.Finite := by
  let S := {y : A.val | (Window e A y).val.Infinite ∧ ceil e h A y = c ∧
    ladderIndex c (pointLevel e A y) = u}
  change S.Finite
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx⟩ := hs
    let b := ladder c u
    have hb : b < c := by
      have hp := (ladderIndexSpec (windowLadder e h hh A _ hx.1)
        (omegaWindowInside e h hh A x rfl hx.1)).2
      simpa only [b, show ceil e h A x = c from hx.2.1,
        show ladderIndex c (pointLevel e A x) = u from hx.2.2] using hp
    refine ((omegaWindowBelow e h hh A (omegaRank e A x)
      (show b < ceil e h A x from hx.2.1.symm ▸ hb)).preimage
      Subtype.val_injective.injOn).subset ?_
    intro y hy
    have hq := same_window e h hh A hy.1 hx.1 (hy.2.1.trans hx.2.1.symm)
    have hlo := (ladderIndexSpec (windowLadder e h hh A _ hy.1)
      (omegaWindowInside e h hh A y rfl hy.1)).1
    exact ⟨⟨y, hq, rfl⟩, (mem_prefix_iff e A y b).mpr (by
      simpa only [b, show ceil e h A y = c from hy.2.1,
        show ladderIndex c (pointLevel e A y) = u from hy.2.2] using hlo)⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact finite_empty

private theorem finiteCode {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (j : Scope) (A : Move T) (z : CeilingCode) :
    {y : A.val | y ∈ ScopedWindow e h j A ∧ pointCode e h j A y = z}.Finite := by
  let S := {y : A.val | y ∈ ScopedWindow e h j A ∧ pointCode e h j A y = z}
  change S.Finite
  by_cases hs : S.Nonempty
  · obtain ⟨x, hx⟩ := hs
    let c := ceil e h A x
    refine (finiteBucket e h hh A c z.2.2).subset ?_
    intro y hy
    have eq := hy.2.trans hx.2.symm
    have hce : ceil e h A y = c := rank_injective e A j hy.1.2 hx.1.2
      (congrArg (fun z : CeilingCode => z.2.1) eq) (congrArg Prod.fst eq)
    have hu : ladderIndex (ceil e h A y) (pointLevel e A y) = z.2.2 :=
      congrArg (fun z : CeilingCode => z.2.2) hy.2
    exact ⟨hy.1.1, hce, hce ▸ hu⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact finite_empty

private abbrev Upper {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (j : Scope) (c : Level T) :
    Set (Level T) :=
  ColorCuts e A j (cutColor (T := T) c) ∩ Ici c

private theorem finite_terminal {I : Type} [LinearOrder I] [WellFoundedLT I] (S : Set I) :
    {c ∈ S | (S ∩ Ici c).Finite}.Finite := by
  let D := {c ∈ S | (S ∩ Ici c).Finite}
  change D.Finite
  by_cases hn : D.Nonempty
  · exact (wellFounded_lt.min_mem D hn).2.subset (fun c hc =>
      ⟨hc.1, le_of_not_gt fun hlt => wellFounded_lt.not_lt_min D hc hlt⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact finite_empty

private noncomputable def tailCode {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : Move T) (x : A.val) : CeilingCode :=
  (indexZero, cutColor (T := T) (ceil e h A x),
    ladderIndex (ceil e h A x) (pointLevel e A x))

private def TailWindow {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (j : Scope) (A : Move T) : Set A.val :=
  {x | x ∈ ScopedWindow e h j A ∧ (Upper e A j (ceil e h A x)).Finite}

private theorem finiteTailCode {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (j : Scope) (A : Move T) (z : CeilingCode) :
    {y : A.val | y ∈ TailWindow e h j A ∧ tailCode e h A y = z}.Finite := by
  let S := ColorCuts e A j z.2.1
  let D := {c ∈ S | (S ∩ Ici c).Finite}
  have hD : D.Finite := finite_terminal S
  refine (hD.biUnion fun c _ => finiteBucket e h hh A c z.2.2).subset ?_
  intro y hy
  let c := ceil e h A y
  have hr : cutColor (T := T) c = z.2.1 := congrArg (fun z : CeilingCode => z.2.1) hy.2
  have hu : ladderIndex c (pointLevel e A y) = z.2.2 := congrArg (fun z : CeilingCode => z.2.2) hy.2
  have hc : c ∈ D := by
    refine ⟨⟨hy.1.1.2, hr⟩, ?_⟩
    change (ColorCuts e A j z.2.1 ∩ Ici c).Finite
    rw [← hr]
    exact hy.1.2
  exact mem_iUnion₂.mpr ⟨c, hc, hy.1.1.1, rfl, hu⟩

private def RankedLocally {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ (i : ℕ) (j : Scope), x ∈ interval i ∧
    let B := localPlay interval A i
    ∃ (hx : ∀ n, x ∈ (B n).val) (k : ℕ) (c : Level T) (q : Index),
      ∀ n ≥ k, (Window e (B n) ⟨x, hx n⟩).val.Infinite ∧
        ceil e h (B n) ⟨x, hx n⟩ = c ∧ c ∈ ScopedCuts e (B n) j ∧ cutRank e (B n) j c = q

private def TerminalLocally {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ (i : ℕ) (j : Scope), x ∈ interval i ∧
    let B := localPlay interval A i
    ∃ (hx : ∀ n, x ∈ (B n).val) (k : ℕ) (c : Level T),
      ∀ n ≥ k, (Window e (B n) ⟨x, hx n⟩).val.Infinite ∧
        ceil e h (B n) ⟨x, hx n⟩ = c ∧ c ∈ ScopedCuts e (B n) j ∧ (Upper e (B n) j c).Finite

private def NewCutsLocally {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∀ i, x ∈ interval i →
    let B := localPlay interval A i
    ∃ (hx : ∀ n, x ∈ (B n).val) (k : ℕ) (c : Level T),
      (∀ n ≥ k, (Window e (B n) ⟨x, hx n⟩).val.Infinite ∧ ceil e h (B n) ⟨x, hx n⟩ = c) ∧
      ∀ j : Scope, (∃ t ≥ k, c ∈ ScopedCuts e (B t) j) →
        (∃ u, ∀ n ≥ u, (Upper e (B n) j c).Infinite) ∧
        ∀ m, ∃ n ≥ m, ∃ b ∈ Lower e (B (n + 1)) j c,
          b ∉ OrdinaryCuts e (restrictMove (B n) (interval j.1)) ∧
          b ≤ pointLevel e (B (n + 1)) ⟨x, hx (n + 1)⟩

private theorem newCuts_of_unranked {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) {A : ℕ → Move T} {x : ℝ}
    (hf : ForwardTail A) (hs : StableCeilings e h A x) (hr : ¬ RankedLocally e h A x)
    (ht : ¬ TerminalLocally e h A x) :
    NewCutsLocally e h A x := by
  classical
  intro i hi
  let B := localPlay interval A i
  obtain ⟨k₀, hf₀⟩ := localForward hf interval i
  obtain ⟨hx, k, c, _, hc⟩ := hs i hi
  let start := max k k₀
  have hck (n : ℕ) (hn : start ≤ n) :
      (Window e (B n) ⟨x, hx n⟩).val.Infinite ∧ ceil e h (B n) ⟨x, hx n⟩ = c :=
    hc n ((le_max_left k k₀).trans hn)
  refine ⟨hx, start, c, hck, ?_⟩
  rintro j ⟨t, hst, hct⟩
  have hup {r n : ℕ} (hr : start ≤ r) (hn : r ≤ n) :
      ScopedCuts e (B r) j ⊆ ScopedCuts e (B n) j := by
    induction n, hn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n hn ih =>
      exact ih.trans (scoped_mono e (hf₀ n ((le_max_right k k₀).trans (hr.trans hn))) j)
  have persist (n : ℕ) (hn : t ≤ n) := hup hst hn hct
  have hui : ∃ u ≥ t, (Upper e (B u) j c).Infinite := by
    by_contra! hnone
    apply ht
    refine ⟨i, j, hi, hx, t, c, fun n hn => ?_⟩
    obtain ⟨hwin, hce⟩ := hck n (hst.trans hn)
    exact ⟨hwin, hce, persist n hn, hnone n hn⟩
  obtain ⟨u, hut, hu⟩ := hui
  refine ⟨⟨u, fun n hn => hu.mono (fun b hb =>
    ⟨⟨hup (hst.trans hut) hn hb.1.1, hb.1.2⟩, hb.2⟩)⟩, fun m => ?_⟩
  let s := max m t
  have hts : t ≤ s := le_max_right _ _
  have hfs : k₀ ≤ s := (le_max_right k k₀).trans (hst.trans hts)
  have hnew : ∃ n ≥ s, ∃ b ∈ Lower e (B (n + 1)) j c,
      b ∉ OrdinaryCuts e (restrictMove (B n) (interval j.1)) := by
    by_contra! hnone
    have eq (n : ℕ) (hn : s ≤ n) : Lower e (B n) j c = Lower e (B (n + 1)) j c := by
      apply Subset.antisymm
      · exact fun b hb => ⟨⟨scoped_mono e (hf₀ n (hfs.trans hn)) j hb.1.1, hb.1.2⟩, hb.2⟩
      · exact fun b hb => ⟨⟨⟨hnone n hn b hb, hb.1.1.2⟩, hb.1.2⟩, hb.2⟩
    have eq' (n : ℕ) (hn : s ≤ n) : Lower e (B n) j c = Lower e (B s) j c := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact (eq n hn).symm.trans ih
    apply hr
    refine ⟨i, j, hi, hx, s, c, cutRank e (B s) j c, fun n hn => ?_⟩
    obtain ⟨hwin, hce⟩ := hck n (hst.trans (hts.trans hn))
    refine ⟨hwin, hce, persist n (hts.trans hn), ?_⟩
    apply congrArg Ordinal.ToType.mk
    apply Subtype.ext
    exact congrArg (fun S : Set (Level T) => Ordinal.type (α := S) (· < ·)) (eq' n hn)
  obtain ⟨n, hn, b, hb, hnot⟩ := hnew
  obtain ⟨hwin, hce⟩ := hck (n + 1) (hst.trans (hts.trans (hn.trans (Nat.le_succ n))))
  refine ⟨n, (le_max_left m _).trans hn, b, hb, hnot, le_of_not_gt fun hg => ?_⟩
  exact no_between e h hh (B (n + 1)) hwin (scoped_le e (B (n + 1)) j hb.1.1) hg
    (hce.symm ▸ (show b < c from hb.2))

/-- One local stable ceiling with a stable rank in a scoped offset class gives a finite reply. -/
def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (_hi : RegularInput T),
    LeastHeight e h → WinsWhen (RankedLocally e h)

/-- One local stable ceiling in a finite terminal segment gives a finite reply. -/
def H2 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (_hi : RegularInput T),
    LeastHeight e h → WinsWhen (TerminalLocally e h)

/-- Every active scope has infinitely many cuts above and new cuts below, with the ceiling offset. -/
def H3 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (hi : RegularInput T),
    LeastHeight e h → ∃ (p : ℕ → Projection) (L : Menu T),
      WinsWhen (fun A x => Residual e h hi p L A x ∧ StableCeilings e h A x ∧
        ((∃ a : Cardinal, Cardinal.mk T = Order.succ a) → CutExhaustion e A x) ∧
          NewCutsLocally e h A x)

private theorem fitsCeilingCode {T : Set ℝ} (hi : RegularInput T) :
    ∃ U : Set ℝ, U ⊆ T ∧ Cardinal.mk U < Cardinal.mk T ∧ Nonempty (CeilingCode ↪ U) := by
  classical
  obtain ⟨U, hUT, hU, ⟨j⟩⟩ := fits (RegularInput.large hi)
  have hCode : Cardinal.mk CeilingCode ≤ Cardinal.mk Code := by
    simp only [CeilingCode, Code, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_nat]
    rw [Cardinal.mul_aleph0_eq (by
      rw [Offset, Cardinal.mk_ord_toType]
      exact Cardinal.aleph0_le_aleph _)]
  let j' := (Classical.choice ((Cardinal.le_def CeilingCode Code).mp hCode)).trans j
  exact ⟨U, hUT, hU, ⟨j'⟩⟩

theorem closesRankedCeilings : H1 := by
  classical
  intro T e h hi hh
  obtain ⟨U, hUT, hU, ⟨j'⟩⟩ := fitsCeilingCode hi
  let scope (a : ℕ) := Denumerable.ofNat Scope a
  obtain ⟨F, hF⟩ := winsStableCode U j' (RegularInput.smallerWins hi U hUT hU)
    (fun a => pointCode e h (scope a)) (fun a => ScopedWindow e h (scope a))
    (fun a => finiteCode e h hh (scope a))
  refine ⟨restrictReply interval F, ?_⟩
  rintro A x hx ⟨i, j, hi, hxB, k, c, q, hc⟩
  let B := localPlay interval A i
  let z : CeilingCode := (q, cutColor (T := T) c, ladderIndex c (pointLevel e (B 0) ⟨x, hxB 0⟩))
  have hz (n : ℕ) (hn : k ≤ n) : ⟨x, hxB n⟩ ∈ ScopedWindow e h j (B n) ∧
      pointCode e h j (B n) ⟨x, hxB n⟩ = z := by
    obtain ⟨hwin, hce, hscope, hq⟩ := hc n hn
    refine ⟨⟨hwin, hce.symm ▸ hscope⟩, ?_⟩
    unfold pointCode z
    rw [hce, hq]
  obtain ⟨n, hn⟩ := hF B x hxB ⟨hxB, Encodable.encode j, k, z, by
    simpa only [scope, Denumerable.ofNat_encode] using hz⟩
  exact ⟨i + n, mem_restrictReply interval F A x i n hn⟩

theorem closesTerminalCeilings : H2 := by
  classical
  intro T e h hi hh
  obtain ⟨U, hUT, hU, ⟨j'⟩⟩ := fitsCeilingCode hi
  let scope (a : ℕ) := Denumerable.ofNat Scope a
  obtain ⟨F, hF⟩ := winsStableCode U j' (RegularInput.smallerWins hi U hUT hU)
    (fun _ => tailCode e h) (fun a => TailWindow e h (scope a))
    (fun a => finiteTailCode e h hh (scope a))
  refine ⟨restrictReply interval F, ?_⟩
  rintro A x hx ⟨i, j, hi, hxB, k, c, hc⟩
  let B := localPlay interval A i
  let z : CeilingCode :=
    (indexZero, cutColor (T := T) c, ladderIndex c (pointLevel e (B 0) ⟨x, hxB 0⟩))
  have hz (n : ℕ) (hn : k ≤ n) : ⟨x, hxB n⟩ ∈ TailWindow e h j (B n) ∧
      tailCode e h (B n) ⟨x, hxB n⟩ = z := by
    obtain ⟨hwin, hce, hscope, hfin⟩ := hc n hn
    refine ⟨⟨⟨hwin, hce.symm ▸ hscope⟩, hce.symm ▸ hfin⟩, ?_⟩
    unfold tailCode z
    rw [hce]
  obtain ⟨n, hn⟩ := hF B x hxB ⟨hxB, Encodable.encode j, k, z, by
    simpa only [scope, Denumerable.ofNat_encode] using hz⟩
  exact ⟨i + n, mem_restrictReply interval F A x i n hn⟩

theorem main : H1 → H2 → H3 → OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  classical
  intro h1 h2 h3 T e h hi hh
  obtain ⟨F, hF⟩ := h1 T e h hi hh
  obtain ⟨Q, hQ⟩ := h2 T e h hi hh
  obtain ⟨p, L, G, hG⟩ := h3 T e h hi hh
  refine ⟨p, L, fun n A B => F n A B ∪ (Q n A B ∪ G n A B), ?_⟩
  intro A x hx ⟨hp, hs, hc⟩
  by_cases hr : RankedLocally e h A x
  · obtain ⟨n, hn⟩ := hF A x hx hr
    exact ⟨n, Finset.mem_union_left _ hn⟩
  · by_cases ht : TerminalLocally e h A x
    · obtain ⟨n, hn⟩ := hQ A x hx ht
      exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_left _ hn)⟩
    · obtain ⟨n, hn⟩ := hG A x hx ⟨hp, hs, hc, newCuts_of_unranked e h hh hp.2.1 hs hr ht⟩
      exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_right _ hn)⟩

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
