import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

open private Move Level LeastHeight Prefix Menu HasTailBound WinsWhen AlmostLe from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private RegularInput RegularInput.large RegularInput.smallerWins Projection CrossingPlay ForwardTail from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private Index InsideFiberTail block from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private Accum Blocks LimitCuts Layer layer_mono DeepCuts tailBound_mono from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open private restrictMove localPlay localForward interval Rising LocalReady StableWindow PhaseBound from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem countable_separated {I : Type} [LinearOrder I] [WellFoundedLT I]
    {S U : Set I} (hU : U.Countable)
    (gap : ∀ a ∈ S, ∀ b ∈ S, a < b → ∃ y ∈ U, a ≤ y ∧ y < b) :
    S.Countable := by
  classical
  letI : Countable U := hU.to_subtype
  let upper (a : S) : Set I := {y | y ∈ U ∧ a.val ≤ y}
  let next (a : S) : Option U :=
    if h : (upper a).Nonempty then
      some ⟨wellFounded_lt.min (upper a) h, (wellFounded_lt.min_mem (upper a) h).1⟩
    else none
  have sep (a b : S) (hab : a.val < b.val) : next a ≠ next b := by
    obtain ⟨y, hy, hay, hyb⟩ := gap a a.property b b.property hab
    have hya : y ∈ upper a := ⟨hy, hay⟩
    have ha : (upper a).Nonempty := ⟨y, hya⟩
    have hmin : wellFounded_lt.min (upper a) ha ≤ y :=
      le_of_not_gt (wellFounded_lt.not_lt_min (upper a) hya)
    by_cases hb : (upper b).Nonempty
    · intro eq
      simp only [next, dif_pos ha, dif_pos hb, Option.some.injEq, Subtype.mk.injEq] at eq
      have hbm : b.val ≤ wellFounded_lt.min (upper b) hb :=
        (wellFounded_lt.min_mem (upper b) hb).2
      exact hyb.not_ge (hbm.trans (eq ▸ hmin))
    · simp [next, ha, hb]
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f := next)
  intro a b he
  apply Subtype.ext
  rcases lt_trichotomy a.val b.val with hab | eq | hba
  · exact (sep a b hab he).elim
  · exact eq
  · exact (sep b a hba he.symm).elim

private theorem countable_layer {T : Set ℝ} (e : T ≃ Level T)
    (A : Move T) (d : ℕ) : (Layer e A d).Countable := by
  induction d with
  | zero =>
    change (Accum e A).Countable
    let U := range (fun y : A.val => e ⟨y.val, A.property.2 y.property⟩)
    letI : Countable A.val := A.property.1.to_subtype
    apply countable_separated (U := U) (countable_range _)
    intro a _ b hb hab
    obtain ⟨_, y, hy, _⟩ := (hb.2 a hab).nonempty
    let v : T := ⟨y.val, A.property.2 y.property⟩
    refine ⟨e v, ⟨y, rfl⟩, le_of_not_gt ?_, ?_⟩
    · intro he
      exact hy.2 ⟨v, he, rfl⟩
    · obtain ⟨z, hz, hzy⟩ := hy.1
      have eq : z = v := Subtype.ext hzy
      exact eq ▸ hz
  | succ d ih =>
    change (LimitCuts (Layer e A d)).Countable
    apply countable_separated ih
    intro a _ b hb hab
    obtain ⟨y, hy, hay, hyb⟩ := (hb.2 a hab).nonempty
    exact ⟨y, hy, hay, hyb⟩

private abbrev Tag := ℕ × ℕ × Index

private noncomputable def tagOrdinal (a : Index) : Ordinal :=
  (Ordinal.ToType.mk.symm a).val

private def localLayer {T : Set ℝ} (e : T ≃ Level T)
    (A : Move T) (i d : ℕ) : Set (Level T) :=
  Layer e (restrictMove A (interval i)) d

private def valid {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (t : Tag) : Prop :=
  tagOrdinal t.2.2 < Ordinal.type (α := localLayer e A t.1 t.2.1) (· < ·)

private noncomputable def rankedCut {T : Set ℝ} (e : T ≃ Level T)
    (A : Move T) (t : Tag) (ht : valid e A t) : Level T :=
  (Ordinal.enum (· < ·) ⟨tagOrdinal t.2.2, ht⟩ : localLayer e A t.1 t.2.1).val

private theorem valid_mono {T : Set ℝ} (e : T ≃ Level T) {A B : Move T}
    (h : AlmostLe A B) (t : Tag) :
    localLayer e A t.1 t.2.1 ⊆ localLayer e B t.1 t.2.1 :=
  by
    have hr : AlmostLe (restrictMove A (interval t.1)) (restrictMove B (interval t.1)) := by
      apply h.subset
      rintro y ⟨⟨ha, hi⟩, hn⟩
      exact ⟨ha, fun hb => hn ⟨hb, hi⟩⟩
    exact layer_mono e hr _

private theorem rankedCut_le {I : Type} [LinearOrder I] [WellFoundedLT I]
    {S U : Set I} (h : S ⊆ U) {q : Ordinal}
    (hS : q < Ordinal.type (α := S) (· < ·)) (hU : q < Ordinal.type (α := U) (· < ·)) :
    (Ordinal.enum (· < ·) ⟨q, hU⟩ : U).val ≤
      (Ordinal.enum (· < ·) ⟨q, hS⟩ : S).val := by
  let x : S := Ordinal.enum (· < ·) ⟨q, hS⟩
  let y : U := ⟨x.val, h x.property⟩
  have hle : Ordinal.typein (α := S) (· < ·) x ≤ Ordinal.typein (α := U) (· < ·) y := by
    rw [← Ordinal.type_Iio_lt x, ← Ordinal.type_Iio_lt y, Ordinal.type_le_iff']
    refine ⟨⟨⟨fun z => ⟨⟨z.val.val, h z.val.property⟩, z.property⟩, ?_⟩, ?_⟩⟩
    · intro a b eq
      exact Subtype.ext (Subtype.ext (congrArg (fun t : Iio y => t.val.val) eq))
    · rfl
  change (Ordinal.enum (· < ·) ⟨q, hU⟩ : U) ≤ y
  rw [← not_lt, ← Ordinal.typein_lt_typein (· < ·), Ordinal.typein_enum]
  exact not_lt_of_ge ((Ordinal.typein_enum _ hS).symm.trans_le hle)

private theorem countable_valid {T : Set ℝ} (e : T ≃ Level T) (A : Move T) :
    (Set.ofPred (valid e A)).Countable := by
  have hc (i d : ℕ) : {a : Index | valid e A (i, d, a)}.Countable := by
    let S := localLayer e A i d
    let f (a : {a : Index | valid e A (i, d, a)}) : S :=
      Ordinal.enum (· < ·) ⟨tagOrdinal a.val, a.property⟩
    letI : Countable S := (countable_layer e (restrictMove A (interval i)) d).to_subtype
    apply Set.countable_coe_iff.mp
    apply Function.Injective.countable (f := f)
    intro a b eq
    apply Subtype.ext
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    have he := Ordinal.enum_inj.mp eq
    exact congrArg (fun v : Iio (Ordinal.type (α := S) (· < ·)) => v.val) he
  have he : Set.ofPred (valid e A) =
      ⋃ i : ℕ, ⋃ d : ℕ, (fun a : Index => (i, d, a)) '' {a | valid e A (i, d, a)} := by
    ext ⟨i, d, a⟩
    simp
  rw [he]
  exact countable_iUnion fun i => countable_iUnion fun d => (hc i d).image _

private theorem stableRankedCut {T : Set ℝ} (e : T ≃ Level T)
    (A : ℕ → Move T) (t : Tag) (hf : ForwardTail A)
    (hv : ∃ k, ∀ n ≥ k, valid e (A n) t) :
    ∃ k c, ∀ n ≥ k, ∃ v : valid e (A n) t, rankedCut e (A n) t v = c := by
  obtain ⟨s, hs⟩ := hf
  obtain ⟨r, hr⟩ := hv
  let k := max s r
  have v (n : ℕ) : valid e (A (k + n)) t :=
    hr _ ((le_max_right s r).trans (Nat.le_add_right _ _))
  let c (n : ℕ) := rankedCut e (A (k + n)) t (v n)
  have ha : Antitone c := by
    apply antitone_nat_of_succ_le
    intro n
    exact rankedCut_le (valid_mono e (hs _ ((le_max_left s r).trans
      (Nat.le_add_right _ _))) t) (v n) (v (n + 1))
  obtain ⟨j, hj⟩ := WellFoundedLT.antitone_chain_condition ha
  refine ⟨k + j, c j, fun n hn => ?_⟩
  have hkn : k ≤ n := (Nat.le_add_right k j).trans hn
  have hjn : j ≤ n - k := by omega
  have he : ∃ v' : valid e (A (k + (n - k))) t,
      rankedCut e (A (k + (n - k))) t v' = c j :=
    ⟨v (n - k), (hj (n - k) hjn).symm⟩
  simpa only [Nat.add_sub_of_le hkn] using he

private def UniformPrefixes {T : Set ℝ} (e : T ≃ Level T) : Prop :=
  ∃ (C : Type) (W : Set ℝ), W ⊆ T ∧ Cardinal.mk W < Cardinal.mk T ∧
    Nonempty (Tag × C ↪ W) ∧ ∀ i, Nonempty (Prefix e i ↪ C)

open private prefix_small from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

theorem uniformPrefixes_of_succ {T : Set ℝ} (e : T ≃ Level T) (hi : RegularInput T)
    {a : Cardinal} (hT : Cardinal.mk T = Order.succ a) : UniformPrefixes e := by
  classical
  have hlarge := RegularInput.large hi
  rw [hT] at hlarge
  have h1 : Cardinal.aleph 1 ≤ a :=
    Order.lt_succ_iff.mp ((Cardinal.aleph_le_aleph.mpr Ordinal.one_lt_omega0.le).trans_lt hlarge)
  have h0 : Cardinal.aleph0 ≤ a := (Cardinal.aleph0_le_aleph 1).trans h1
  let C := a.ord.ToType
  have hC : Cardinal.mk C = a := Cardinal.mk_ord_toType _
  have htag : Cardinal.mk Tag = Cardinal.aleph 1 := by
    simp only [Tag, Index, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_nat, Cardinal.mk_ord_toType]
    rw [Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_aleph _),
      Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_aleph _)]
  have hprod : Cardinal.mk (Tag × C) = a := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id, htag, hC]
    rw [Cardinal.mul_eq_max (Cardinal.aleph0_le_aleph _) h0, max_eq_right h1]
  have haT : a < Cardinal.mk T := by rw [hT]; exact Order.lt_succ a
  obtain ⟨j⟩ := (Cardinal.le_def (Tag × C) T).mp (hprod.trans_le haT.le)
  let f : Tag × C ↪ ℝ := j.trans (Function.Embedding.subtype T)
  let W := range f
  have hWT : W ⊆ T := by
    rintro _ ⟨z, rfl⟩
    exact (j z).property
  have hWlt : Cardinal.mk W < Cardinal.mk T := by
    rw [Cardinal.mk_range_eq _ f.injective, hprod]
    exact haT
  refine ⟨C, W, hWT, hWlt, ⟨⟨fun z => ⟨f z, mem_range_self z⟩, ?_⟩⟩, fun i => ?_⟩
  · intro z z' hz
    exact f.injective (congrArg (fun y : W => y.val) hz)
  · apply (Cardinal.le_def _ _).mp
    rw [hC]
    apply Order.lt_succ_iff.mp
    rw [← hT]
    exact prefix_small e i

private def RankedBound {T : Set ℝ} (e : T ≃ Level T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ t k c, x ∈ Prefix e c ∧
    ∀ n ≥ k, ∃ v : valid e (A n) t, rankedCut e (A n) t v = c

private theorem coversRankedBounds {T : Set ℝ} (e : T ≃ Level T) (hi : RegularInput T)
    (hcap : UniformPrefixes e) : WinsWhen (RankedBound e) := by
  classical
  obtain ⟨C, W, hWT, hWlt, ⟨j⟩, he⟩ := hcap
  let E (i : Level T) := Classical.choice (he i)
  obtain ⟨G, hG⟩ := RegularInput.smallerWins hi W hWT hWlt
  let J : Tag × C ↪ ℝ := j.trans (Function.Embedding.subtype W)
  let pack (A : Move T) (t : Tag) (v : valid e A t)
      (x : Prefix e (rankedCut e A t v)) : ℝ :=
    J (t, E (rankedCut e A t v) x)
  let img (A : Move T) : Set ℝ :=
    {z | ∃ (t : Tag) (v : valid e A t) (x : Prefix e (rankedCut e A t v)),
      x.val ∈ A.val ∧ pack A t v x = z}
  let pull (A : Move T) (z : ℝ) : Set ℝ :=
    {x | x ∈ A.val ∧ ∃ (t : Tag) (v : valid e A t) (hx : x ∈ Prefix e (rankedCut e A t v)),
      pack A t v ⟨x, hx⟩ = z}
  have hfin (A : Move T) (z : ℝ) : (pull A z).Finite := by
    by_cases hn : (pull A z).Nonempty
    · obtain ⟨x, _, t, v, hx, he⟩ := hn
      refine (finite_singleton x).subset ?_
      rintro y ⟨_, u, w, hy, he'⟩
      have h := J.injective (he'.trans he.symm)
      have hut : u = t := congrArg Prod.fst h
      subst u
      exact congrArg Subtype.val ((E _).injective (congrArg Prod.snd h))
    · rw [Set.not_nonempty_iff_eq_empty.mp hn]
      exact finite_empty
  have hcount (A : Move T) : (img A).Countable := by
    let D := Set.ofPred (valid e A)
    letI : Countable D := (countable_valid e A).to_subtype
    letI : Countable A.val := A.property.1.to_subtype
    let f (p : D × A.val) : ℝ :=
      if h : p.2.val ∈ Prefix e (rankedCut e A p.1.val p.1.property)
      then pack A p.1.val p.1.property ⟨p.2.val, h⟩ else 0
    refine (countable_range f).mono ?_
    rintro z ⟨t, v, x, hx, rfl⟩
    exact ⟨(⟨t, v⟩, ⟨x.val, hx⟩), dif_pos x.property⟩
  have hsub (A : Move T) : img A ⊆ W := by
    rintro z ⟨t, v, x, hx, rfl⟩
    exact (j (t, E _ x)).property
  let reply (n : ℕ) (A B : Move T) : Finset ℝ :=
    (G n (img A) (img B)).biUnion fun z => (hfin A z).toFinset
  refine ⟨fun n A B => (Finset.range (n + 1)).biUnion fun m => reply m A B, ?_⟩
  rintro A x hx ⟨t, k, c, hxc, hb⟩
  let z := J (t, E c ⟨x, hxc⟩)
  have he (n : ℕ) (hn : k ≤ n) :
      ∃ (v : valid e (A n) t) (hp : x ∈ Prefix e (rankedCut e (A n) t v)),
        pack (A n) t v ⟨x, hp⟩ = z := by
    obtain ⟨v, hv⟩ := hb n hn
    refine ⟨v, hv.symm ▸ hxc, ?_⟩
    subst c
    rfl
  have hz (n : ℕ) (hn : k ≤ n) : z ∈ img (A n) := by
    obtain ⟨v, hp, h⟩ := he n hn
    exact ⟨t, v, ⟨x, hp⟩, hx n, h⟩
  obtain ⟨n, hn⟩ := hG (fun n => img (A (k + n))) (fun _ => hcount _)
    (fun _ => hsub _) z (fun n => hz _ (Nat.le_add_right k n))
  obtain ⟨v, hp, h⟩ := he (k + n) (Nat.le_add_right k n)
  refine ⟨k + n, Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega), ?_⟩⟩
  exact Finset.mem_biUnion.mpr ⟨z, by simpa only [Nat.add_assoc] using hn,
    (Finite.mem_toFinset _).mpr ⟨hx _, t, v, hp, h⟩⟩

private def CutExhaustion {T : Set ℝ} (e : T ≃ Level T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∀ t, (∃ k, ∀ n ≥ k, valid e (A n) t) →
    ∃ k, ∀ n ≥ k, ∃ v : valid e (A n) t, x ∉ Prefix e (rankedCut e (A n) t v)

private theorem cutExhaustion {T : Set ℝ} (e : T ≃ Level T)
    (A : ℕ → Move T) (x : ℝ) (hf : ForwardTail A) (hb : ¬ RankedBound e A x) :
    CutExhaustion e A x := by
  intro t hv
  obtain ⟨k, c, hc⟩ := stableRankedCut e A t hf hv
  have hxc : x ∉ Prefix e c := fun hx => hb ⟨t, k, c, hx, hc⟩
  exact ⟨k, fun n hn => by
    obtain ⟨v, hv⟩ := hc n hn
    exact ⟨v, hv ▸ hxc⟩⟩

open private pointLevel mem_prefix_iff omegaRank omegaRank_le omegaWindow omegaWindowInside windowBeforeFinite fullWindow restrictReply mem_restrictReply from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private noncomputable abbrev Window {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (x : A.val) : Move T :=
  omegaWindow e A (omegaRank e A x)

private theorem ceilings_le {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) {A B : Move T} (hab : AlmostLe A B)
    {x : ℝ} (hx : x ∈ A.val) (hy : x ∈ B.val) (hin : (Window e A ⟨x, hx⟩).val.Infinite) :
    (Window e B ⟨x, hy⟩).val.Infinite ∧ h (Window e B ⟨x, hy⟩) ≤ h (Window e A ⟨x, hx⟩) := by
  let W := Window e A ⟨x, hx⟩
  let b := pointLevel e A ⟨x, hx⟩
  let D : Set ℝ := {y | y ∈ B.val ∧ ∃ z : A.val, z.val = y ∧
    b ≤ pointLevel e A z ∧ pointLevel e A z < h W}
  have hsmall := ((windowBeforeFinite e A ⟨x, hx⟩ rfl).image Subtype.val).union
    ((hh.1 W).union hab)
  have hD : D.Infinite := (hin.sdiff hsmall).mono (by
    rintro _ ⟨⟨y, hy, rfl⟩, hnot⟩
    have hAin : y.val ∈ W.val := ⟨y, hy, rfl⟩
    exact ⟨by_contra fun hn => hnot (Or.inr (Or.inr ⟨y.property, hn⟩)),
      y, rfl, le_of_not_ge fun hle => hnot (Or.inl ⟨y, ⟨hy, hle⟩, rfl⟩),
      (mem_prefix_iff e A y _).mp (by
        by_contra hn
        exact hnot (Or.inr (Or.inl ⟨hAin, hn⟩)))⟩)
  have orderD {y : ℝ} (hy' : y ∈ D) :
      b ≤ pointLevel e B ⟨y, hy'.1⟩ ∧ pointLevel e B ⟨y, hy'.1⟩ < h W := by
    obtain ⟨z, hz, hlo, hhi⟩ := hy'.2
    have he : pointLevel e A z = pointLevel e B ⟨y, hy'.1⟩ :=
      congrArg e (Subtype.ext hz)
    exact ⟨he ▸ hlo, he ▸ hhi⟩
  let q := omegaRank e B ⟨x, hy⟩
  have hinB : (Window e B ⟨x, hy⟩).val.Infinite := by
    by_cases hhigh : ∃ y : B.val, q < omegaRank e B y
    · obtain ⟨y, hy'⟩ := hhigh
      exact fullWindow e B q y hy'
    · refine hD.mono ?_
      intro y hy'
      have hle : q ≤ omegaRank e B ⟨y, hy'.1⟩ := omegaRank_le e B (orderD hy').1
      exact ⟨⟨y, hy'.1⟩, le_antisymm (le_of_not_gt fun ht => hhigh ⟨_, ht⟩) hle, rfl⟩
  refine ⟨hinB, hh.2 _ _ (finite_empty.subset ?_)⟩
  rintro _ ⟨⟨y, hy', rfl⟩, hyn⟩
  have hge : h W ≤ pointLevel e B y :=
    le_of_not_gt fun ht => hyn ((mem_prefix_iff e B y _).mpr ht)
  apply hD
  refine ((windowBeforeFinite e B y hy').image Subtype.val).subset ?_
  intro z hz
  have hlo := (orderD hz).1
  have hhi := (orderD hz).2.le.trans hge
  have hl := omegaRank_le e B (x := ⟨x, hy⟩) hlo
  have hu := omegaRank_le e B hhi
  exact ⟨⟨z, hz.1⟩, ⟨le_antisymm (hu.trans_eq hy') hl, hhi⟩, rfl⟩

private def Terminal {T : Set ℝ} (e : T ≃ Level T) (A : Move T) : Set ℝ :=
  Subtype.val '' {x : A.val | (Window e A x).val.Finite}

private theorem terminal_finite {T : Set ℝ} (e : T ≃ Level T) (A : Move T) :
    (Terminal e A).Finite := by
  by_cases hn : (Terminal e A).Nonempty
  · obtain ⟨_, x, hx, rfl⟩ := hn
    refine (show (Window e A x).val.Finite from hx).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    have hq : omegaRank e A y = omegaRank e A x := by
      rcases lt_trichotomy (omegaRank e A y) (omegaRank e A x) with h | h | h
      · exact ((fullWindow e A _ x h) hy).elim
      · exact h
      · exact ((fullWindow e A _ y h) hx).elim
    exact ⟨y, hq, rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact finite_empty

private def StableCeilings {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∀ i, x ∈ interval i →
    let B := localPlay interval A i
    ∃ (hx : ∀ n, x ∈ (B n).val) (k : ℕ) (c : Level T), x ∈ Prefix e c ∧
      ∀ n ≥ k, (Window e (B n) ⟨x, hx n⟩).val.Infinite ∧
        h (Window e (B n) ⟨x, hx n⟩) = c

private theorem coversUnstableCeilings {T : Set ℝ} (e : T ≃ Level T)
    (h : Move T → Level T) (hh : LeastHeight e h) :
    WinsWhen (fun A x => ForwardTail A ∧ ¬ StableCeilings e h A x) := by
  classical
  let G : ℕ → Move T → Move T → Finset ℝ :=
    fun _ A _ => (terminal_finite e A).toFinset
  refine ⟨restrictReply interval G, ?_⟩
  intro A x hx ⟨hf, hn⟩
  by_contra hmiss
  apply hn
  intro i hi
  let B := localPlay interval A i
  have hxB (n : ℕ) : x ∈ (B n).val := ⟨hx (i + n), hi⟩
  have hInf (n : ℕ) : (Window e (B n) ⟨x, hxB n⟩).val.Infinite := by
    intro hfin
    apply hmiss
    have hm : x ∈ G n (B n) (B (n + 1)) :=
      (Finite.mem_toFinset _).mpr ⟨⟨x, hxB n⟩, hfin, rfl⟩
    exact ⟨i + n, mem_restrictReply interval G A x i n hm⟩
  obtain ⟨k, hk⟩ := localForward hf interval i
  let H (n : ℕ) := h (Window e (B n) ⟨x, hxB n⟩)
  have ha : Antitone (fun n => H (k + n)) := by
    apply antitone_nat_of_succ_le
    intro n
    exact (ceilings_le e h hh (hk _ (Nat.le_add_right k n)) _ _ (hInf _)).2
  obtain ⟨j, hj⟩ := WellFoundedLT.antitone_chain_condition ha
  let c := H (k + j)
  have hxc : x ∈ Prefix e c :=
    (mem_prefix_iff e (B (k + j)) ⟨x, hxB (k + j)⟩ _).mpr
      (omegaWindowInside e h hh _ _ rfl (hInf (k + j)))
  refine ⟨hxB, k + j, c, hxc, fun n hn => ⟨hInf n, ?_⟩⟩
  have hkn : k ≤ n := (Nat.le_add_right k j).trans hn
  have hjn : j ≤ n - k := by omega
  simpa only [Nat.add_sub_of_le hkn, c] using (hj (n - k) hjn).symm

private def Residual {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hi : RegularInput T) (p : ℕ → Projection) (L : Menu T)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  CrossingPlay e h (RegularInput.large hi) L A x ∧ ForwardTail A ∧
    InsideFiberTail e h A x ∧ DeepCuts e A x ∧ Rising e p A x ∧
    ¬ PhaseBound e L A x ∧ ∀ i, x ∈ interval i →
      LocalReady e h p (localPlay interval A i) x ∧ ¬ StableWindow e (localPlay interval A i) x

/-- Pull back a smaller winning strategy along a stable ranked cut. -/
def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (_hi : RegularInput T),
    UniformPrefixes e → WinsWhen (RankedBound e)

/-- Recover the point when the local windows fail to have stable infinite ceilings. -/
def H2 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T), LeastHeight e h →
    WinsWhen (fun A x => ForwardTail A ∧ ¬ StableCeilings e h A x)

/-- The remaining case has stable ceilings and exhausts the ranked cuts at a successor cardinal. -/
def H3 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (hi : RegularInput T),
    LeastHeight e h → ∃ (p : ℕ → Projection) (L : Menu T),
      WinsWhen (fun A x => Residual e h hi p L A x ∧ StableCeilings e h A x ∧
        ((∃ a : Cardinal, Cardinal.mk T = Order.succ a) → CutExhaustion e A x))

theorem closesRankedBounds : H1 := fun _ e hi hcap => coversRankedBounds e hi hcap

theorem closesUnstableCeilings : H2 := fun _ e h hh => coversUnstableCeilings e h hh

theorem main : H1 → H2 → H3 →
    OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 T e h hi hh
  obtain ⟨p, L, G, hG⟩ := h3 T e h hi hh
  obtain ⟨Q, hQ⟩ := h2 T e h hh
  let P : (ℕ → Move T) → ℝ → Prop := fun A x => UniformPrefixes e ∧ RankedBound e A x
  have hP : WinsWhen P := by
    by_cases hc : UniformPrefixes e
    · obtain ⟨F, hF⟩ := h1 T e hi hc
      exact ⟨F, fun A x hx hp => hF A x hx hp.2⟩
    · exact ⟨fun _ _ _ => ∅, fun _ _ _ hp => (hc hp.1).elim⟩
  obtain ⟨F, hF⟩ := hP
  refine ⟨p, L, fun n A B => F n A B ∪ (Q n A B ∪ G n A B), ?_⟩
  intro A x hx hp
  by_cases hb : P A x
  · obtain ⟨n, hn⟩ := hF A x hx hb
    exact ⟨n, Finset.mem_union_left _ hn⟩
  · have hf : ForwardTail A := hp.2.1
    by_cases hs : StableCeilings e h A x
    · have hcut : (∃ a : Cardinal, Cardinal.mk T = Order.succ a) →
          CutExhaustion e A x := by
        rintro ⟨a, ha⟩
        exact cutExhaustion e A x hf (fun hr => hb ⟨uniformPrefixes_of_succ e hi ha, hr⟩)
      obtain ⟨n, hn⟩ := hG A x hx ⟨hp, hs, hcut⟩
      exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_right _ hn)⟩
    · obtain ⟨n, hn⟩ := hQ A x hx ⟨hf, hs⟩
      exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_left _ hn)⟩

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
