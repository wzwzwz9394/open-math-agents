import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Forward crossing plays with local cut tests, prefix stutters, and ordinal windows. -/

-- Credit: @bigdegenenergy

open Set

namespace OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open private Move Level LeastHeight Prefix prefix_mono Menu HasTailBound WinsWhen AlmostLe from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private RegularInput RegularInput.large RegularInput.smallerWins Projection projectedIndex CrossingPlay ForwardTail from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private InsideFiberTail Fiber fiberCases heightMono Stable rankRises from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
open private DeepCuts cutMenu force_deep_cuts tailBound_mono from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open private prefix_subset prefix_small from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

open private rankRel Index Offset Code fits winsStableCode from OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

private def restrictMove {T : Set ℝ} (A : Move T) (S : Set ℝ) : Move T :=
  ⟨A.val ∩ S, A.property.1.mono inter_subset_left,
    inter_subset_left.trans A.property.2⟩

private def localPlay {T : Set ℝ} (S : ℕ → Set ℝ) (A : ℕ → Move T) (i : ℕ) :
    ℕ → Move T :=
  fun n => restrictMove (A (i + n)) (S i)

private theorem localForward {T : Set ℝ} {A : ℕ → Move T} (hf : ForwardTail A)
    (S : ℕ → Set ℝ) (i : ℕ) : ForwardTail (localPlay S A i) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k, fun n hn => (hk (i + n) (hn.trans (Nat.le_add_left n i))).subset ?_⟩
  exact fun _ ⟨⟨ha, hs⟩, hb⟩ => ⟨ha, fun hb' => hb ⟨hb', hs⟩⟩

private def Rising {T : Set ℝ} (e : T ≃ Level T) (p : ℕ → Projection)
    (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ hx : ∀ n, x ∈ (A n).val,
    ∀ j k, ∃ n ≥ k,
      projectedIndex e (p j) (A n) ⟨x, hx n⟩ <
        projectedIndex e (p j) (A (n + 1)) ⟨x, hx (n + 1)⟩

private def LocalReady {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (p : ℕ → Projection) (A : ℕ → Move T) (x : ℝ) : Prop :=
  InsideFiberTail e h A x ∧ DeepCuts e A x ∧ Rising e p A x ∧
    ∀ k, ∃ n ≥ k, h (A n) < h (A (n + 1))

private noncomputable def interval : ℕ → Set ℝ
  | 0 => univ
  | i + 1 =>
      let ab := Denumerable.ofNat (ℚ × ℚ) i
      Ioo (ab.1 : ℝ) (ab.2 : ℝ)

private noncomputable def restrictReply {T : Set ℝ} (S : ℕ → Set ℝ)
    (G : ℕ → Move T → Move T → Finset ℝ) (n : ℕ) (A B : Move T) : Finset ℝ := by
  classical
  exact (Finset.range (n + 1)).biUnion fun i =>
    G (n - i) (restrictMove A (S i)) (restrictMove B (S i))

private theorem mem_restrictReply {T : Set ℝ} (S : ℕ → Set ℝ)
    (G : ℕ → Move T → Move T → Finset ℝ) (A : ℕ → Move T) (x : ℝ) (i n : ℕ)
    (hx : x ∈ G n (localPlay S A i n) (localPlay S A i (n + 1))) :
    x ∈ restrictReply S G (i + n) (A (i + n)) (A (i + n + 1)) := by
  classical
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
  have he : i + n - i = n := by omega
  simpa only [he, localPlay, Nat.add_assoc] using hx

private noncomputable def localMenu {T : Set ℝ} (e : T ≃ Level T)
    (h : Move T → Level T) (hh : LeastHeight e h) (S : ℕ → Set ℝ) : Menu T := by
  classical
  exact fun n A B => (Finset.range (n + 1)).biUnion fun i =>
    let U := restrictMove A (S i)
    let V := restrictMove B (S i)
    insert (h U) (insert (h V) (cutMenu e h hh (n - i) U V))

private theorem insideHeight {T : Set ℝ} (e : T ≃ Level T)
    (h : Move T → Level T) (hh : LeastHeight e h) (A : ℕ → Move T) (x : ℝ)
    (hin : InsideFiberTail e h A x) : ∃ k, ∀ n ≥ k, x ∈ Prefix e (h (A n)) := by
  obtain ⟨hx, k, hk⟩ := hin
  refine ⟨k, fun n hn => prefix_mono (heightMono hh ?_) (hk n hn)⟩
  refine finite_empty.subset ?_
  rintro y ⟨⟨z, _, rfl⟩, hz⟩
  exact (hz z.property).elim

private theorem liftBound {T : Set ℝ} (e : T ≃ Level T)
    (h : Move T → Level T) (hh : LeastHeight e h) (S : ℕ → Set ℝ)
    (A : ℕ → Move T) (x : ℝ) (i : ℕ)
    (hin : InsideFiberTail e h (localPlay S A i) x)
    (hb : HasTailBound e h (cutMenu e h hh) (localPlay S A i) x) :
    HasTailBound e h (localMenu e h hh S) A x := by
  classical
  obtain ⟨k₀, hk₀⟩ := insideHeight e h hh _ x hin
  obtain ⟨u, k, hk⟩ := hb
  refine ⟨u, i + max k k₀, fun n hn => Or.inr (Or.inr ?_)⟩
  have hl : i ≤ n := by omega
  have he : i + (n - i) = n := by omega
  have he' : i + (n - i + 1) = n + 1 := by omega
  have hn₁ : k ≤ n - i := by omega
  have hn₂ : k₀ ≤ n - i := by omega
  have hb' := hk (n - i) hn₁
  have hm (hmem : u ∈ insert (h (restrictMove (A n) (S i)))
      (insert (h (restrictMove (A (n + 1)) (S i)))
        (cutMenu e h hh (n - i) (restrictMove (A n) (S i))
          (restrictMove (A (n + 1)) (S i))))) :
      u ∈ localMenu e h hh S n (A n) (A (n + 1)) :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega), hmem⟩
  rcases hb' with hU | hV | ⟨hp, hu⟩
  · refine ⟨hU ▸ hk₀ (n - i) hn₂, hm ?_⟩
    have heU : h (restrictMove (A n) (S i)) = u := by
      simpa only [localPlay, he] using hU
    rw [← heU]
    exact Finset.mem_insert_self _ _
  · refine ⟨hV ▸ hk₀ (n - i + 1) (by omega), hm (Finset.mem_insert_of_mem ?_)⟩
    have heV : h (restrictMove (A (n + 1)) (S i)) = u := by
      simpa only [localPlay, he'] using hV
    rw [← heV]
    exact Finset.mem_insert_self _ _
  · refine ⟨hp, hm (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))⟩
    simpa only [localPlay, he, he'] using hu

private def sameMove (T : Set ℝ) : Setoid (Move T) where
  r A B := AlmostLe A B ∧ AlmostLe B A
  iseqv := by
    refine ⟨?_, fun h => h.symm, ?_⟩
    · intro A
      simp [AlmostLe]
    · have trans {A B C : Move T} (ab : AlmostLe A B) (bc : AlmostLe B C) :
          AlmostLe A C := by
        refine (ab.union bc).subset ?_
        intro x hx
        by_cases hb : x ∈ B.val
        · exact Or.inr ⟨hb, hx.2⟩
        · exact Or.inl ⟨hx.1, hb⟩
      intro A B C ab bc
      exact ⟨trans ab.1 bc.1, trans bc.2 ab.2⟩

private noncomputable def canon {T : Set ℝ} (S : Set ℝ) (A : Move T) : Move T :=
  restrictMove ((Quotient.mk'' (restrictMove A S) : Quotient (sameMove T)).out) S

private theorem canon_eq {T : Set ℝ} (S : Set ℝ) (A B : Move T)
    (h : AlmostLe (restrictMove A S) (restrictMove B S) ∧
      AlmostLe (restrictMove B S) (restrictMove A S)) :
    canon S A = canon S B :=
  congrArg (fun q : Quotient (sameMove T) => restrictMove q.out S)
    (Quotient.sound' h)

private theorem canon_exception {T : Set ℝ} (S : Set ℝ) (A : Move T) :
    ((A.val ∩ S) \ (canon S A).val).Finite := by
  let U := restrictMove A S
  let V := (Quotient.mk'' U : Quotient (sameMove T)).out
  have h : AlmostLe U V := (Quotient.mk_out' (s₁ := sameMove T) U).2
  exact h.subset fun x hx => ⟨hx.1, fun hv => hx.2 ⟨hv, hx.1.2⟩⟩

/-- A fixed prefix is tested arbitrarily late. Untested steps make only
finite changes inside that prefix. -/
private def PhaseBound {T : Set ℝ} (e : T ≃ Level T)
    (L : Menu T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ i k, x ∈ Prefix e i ∧ (∀ m, ∃ n ≥ m, i ∈ L n (A n) (A (n + 1))) ∧
    ∀ n ≥ k, i ∉ L n (A n) (A (n + 1)) →
      AlmostLe (restrictMove (A n) (Prefix e i)) (restrictMove (A (n + 1)) (Prefix e i)) ∧
      AlmostLe (restrictMove (A (n + 1)) (Prefix e i)) (restrictMove (A n) (Prefix e i))

private abbrev pointLevel {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (x : A.val) :=
  e ⟨x.val, A.property.2 x.property⟩

private theorem mem_prefix_iff {T : Set ℝ} (e : T ≃ Level T)
    (A : Move T) (x : A.val) (i : Level T) :
    x.val ∈ Prefix e i ↔ pointLevel e A x < i := by
  constructor
  · rintro ⟨y, hy, hey⟩
    have eq : y = ⟨x.val, A.property.2 x.property⟩ := Subtype.ext hey
    change e y < i at hy
    simpa only [eq] using hy
  · exact fun hx => ⟨⟨x.val, A.property.2 x.property⟩, hx, rfl⟩

private noncomputable def ordinalRank {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    (x : A.val) : Ordinal := Ordinal.typein (rankRel e A) x

private theorem ordinalRank_le {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    {x y : A.val} (hxy : pointLevel e A x ≤ pointLevel e A y) :
    ordinalRank e A x ≤ ordinalRank e A y :=
  (Ordinal.typein_le_typein _).mpr hxy.not_gt

private noncomputable def omegaRank {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    (x : A.val) : Ordinal := ordinalRank e A x / Ordinal.omega0

private theorem omegaRank_le {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    {x y : A.val} (hxy : pointLevel e A x ≤ pointLevel e A y) :
    omegaRank e A x ≤ omegaRank e A y :=
  (Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero).mp
    ((Ordinal.mul_div_le _ _).trans (ordinalRank_le e A hxy))

private def omegaWindow {T : Set ℝ} (e : T ≃ Level T) (A : Move T) (q : Ordinal) : Move T :=
  ⟨Subtype.val '' {x : A.val | omegaRank e A x = q},
    A.property.1.mono (by rintro _ ⟨x, _, rfl⟩; exact x.property),
    by rintro _ ⟨x, _, rfl⟩; exact A.property.2 x.property⟩

private theorem natRemainderFinite (a : Ordinal) (ha : a < Ordinal.omega0) :
    (Iic a).Finite := by
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  refine ((Finset.range (n + 1)).finite_toSet.image fun j : ℕ => (j : Ordinal)).subset ?_
  intro u hu
  obtain ⟨j, rfl⟩ := Ordinal.lt_omega0.mp (hu.trans_lt (Ordinal.natCast_lt_omega0 n))
  exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast (show (j : Ordinal) ≤ n from hu))), rfl⟩

private theorem windowBeforeFinite {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    {q : Ordinal} (x : A.val) (hx : omegaRank e A x = q) :
    {y : A.val | omegaRank e A y = q ∧ pointLevel e A y ≤ pointLevel e A x}.Finite := by
  let f (y : A.val) := ordinalRank e A y % Ordinal.omega0
  have hi : InjOn f {y : A.val | omegaRank e A y = q} := by
    intro a ha b hb he
    apply Ordinal.typein_injective (rankRel e A)
    change ordinalRank e A a = ordinalRank e A b
    calc
      ordinalRank e A a = Ordinal.omega0 * q + f a := by
        rw [← show omegaRank e A a = q from ha]
        exact (Ordinal.div_add_mod _ _).symm
      _ = Ordinal.omega0 * q + f b := congrArg _ he
      _ = ordinalRank e A b := by
        rw [← show omegaRank e A b = q from hb]
        exact Ordinal.div_add_mod _ _
  apply Finite.of_finite_image (f := f) _ (hi.mono fun _ hy => hy.1)
  refine (natRemainderFinite (f x) (Ordinal.mod_lt _ Ordinal.omega0_ne_zero)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  have hr := ordinalRank_le e A hy.2
  change f y ≤ f x
  rw [← add_le_add_iff_left (Ordinal.omega0 * q)]
  convert hr using 1
  · rw [← show omegaRank e A y = q from hy.1]
    exact Ordinal.div_add_mod _ _
  · rw [← hx]
    exact Ordinal.div_add_mod _ _

private theorem omegaWindowBelow {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) (q : Ordinal) {i : Level T}
    (hi : i < h (omegaWindow e A q)) :
    ((omegaWindow e A q).val ∩ Prefix e i).Finite := by
  have hex : ((omegaWindow e A q).val \ Prefix e i).Infinite := fun hf =>
    hi.not_ge (hh.2 _ i hf)
  obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := hex.nonempty
  have hix : i ≤ pointLevel e A x := by
    exact le_of_not_gt fun hlt => hx' ((mem_prefix_iff e A x i).mpr hlt)
  refine ((windowBeforeFinite e A x hx).image Subtype.val).subset ?_
  rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
  exact ⟨y, ⟨hy, ((mem_prefix_iff e A y i).mp hy').le.trans hix⟩, rfl⟩

private theorem omegaWindowInside {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) {q : Ordinal} (x : A.val)
    (hx : omegaRank e A x = q) (hin : (omegaWindow e A q).val.Infinite) :
    pointLevel e A x < h (omegaWindow e A q) := by
  by_contra! hix
  have hfin : ((omegaWindow e A q).val ∩ Prefix e (h (omegaWindow e A q))).Finite := by
    refine ((windowBeforeFinite e A x hx).image Subtype.val).subset ?_
    rintro _ ⟨⟨y, hy, rfl⟩, hy'⟩
    exact ⟨y, ⟨hy, ((mem_prefix_iff e A y _).mp hy').le.trans hix⟩, rfl⟩
  refine hin (((hh.1 (omegaWindow e A q)).union hfin).subset ?_)
  intro y hy
  by_cases hp : y ∈ Prefix e (h (omegaWindow e A q))
  · exact Or.inr ⟨hy, hp⟩
  · exact Or.inl ⟨hy, hp⟩

private theorem fullWindow {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    (q : Ordinal) (y : A.val) (hy : q < omegaRank e A y) :
    (omegaWindow e A q).val.Infinite := by
  let r := rankRel e A
  have hlt (n : ℕ) : Ordinal.omega0 * q + n < Ordinal.type r := by
    have hh : Ordinal.omega0 * q + n < Ordinal.omega0 * (q + 1) := by
      rw [mul_add_one, add_lt_add_iff_left]
      exact Ordinal.natCast_lt_omega0 n
    exact (hh.trans_le ((Ordinal.mul_le_iff_le_div Ordinal.omega0_ne_zero).mpr
      (by
        change Order.succ q ≤ omegaRank e A y
        exact Order.succ_le_of_lt hy))).trans (Ordinal.typein_lt_type r y)
  let f (n : ℕ) : A.val := Ordinal.enum r ⟨Ordinal.omega0 * q + n, hlt n⟩
  have hp (n : ℕ) : ordinalRank e A (f n) = Ordinal.omega0 * q + n :=
    Ordinal.typein_enum r (hlt n)
  have hinj : Function.Injective f := by
    intro n m hm
    have he := congrArg (ordinalRank e A) hm
    rw [hp, hp, add_right_inj] at he
    exact_mod_cast he
  refine (infinite_range_of_injective (Subtype.val_injective.comp hinj)).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨f n, ?_, rfl⟩
  change ordinalRank e A (f n) / Ordinal.omega0 = q
  rw [hp, Ordinal.mul_add_div _ Ordinal.omega0_ne_zero,
    Ordinal.div_eq_zero_of_lt (Ordinal.natCast_lt_omega0 n), add_zero]

private theorem moveWindow {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) {A B : Move T} (hab : AlmostLe A B)
    {x : ℝ} (hxA : x ∈ A.val) (hxB : x ∈ B.val) {q : Ordinal}
    (ha : omegaRank e A ⟨x, hxA⟩ = q) (hb : omegaRank e B ⟨x, hxB⟩ = q)
    (hin : (omegaWindow e A q).val.Infinite) :
    (omegaWindow e B q).val.Infinite ∧ h (omegaWindow e B q) ≤ h (omegaWindow e A q) := by
  let W := omegaWindow e A q
  let b := pointLevel e A ⟨x, hxA⟩
  let D : Set ℝ := {y | y ∈ B.val ∧ ∃ z : A.val, z.val = y ∧
    b ≤ pointLevel e A z ∧ pointLevel e A z < h W}
  have hsmall := ((windowBeforeFinite e A ⟨x, hxA⟩ ha).image Subtype.val).union
    ((hh.1 W).union hab)
  have hD : D.Infinite := (hin.sdiff hsmall).mono (by
    rintro _ ⟨⟨y, hy, rfl⟩, hnot⟩
    have hAin : y.val ∈ W.val := ⟨y, hy, rfl⟩
    exact ⟨by_contra fun hno => hnot (Or.inr (Or.inr ⟨y.property, hno⟩)),
      y, rfl, le_of_not_ge fun hle => hnot (Or.inl ⟨y, ⟨hy, hle⟩, rfl⟩),
      (mem_prefix_iff e A y _).mp (by
        by_contra hno
        exact hnot (Or.inr (Or.inl ⟨hAin, hno⟩)))⟩)
  have orderD {y : ℝ} (hy : y ∈ D) :
      b ≤ pointLevel e B ⟨y, hy.1⟩ ∧ pointLevel e B ⟨y, hy.1⟩ < h W := by
    obtain ⟨z, hz, hlo, hhi⟩ := hy.2
    have he : pointLevel e A z = pointLevel e B ⟨y, hy.1⟩ :=
      congrArg e (Subtype.ext hz)
    exact ⟨he ▸ hlo, he ▸ hhi⟩
  have hinB : (omegaWindow e B q).val.Infinite := by
    by_cases hhigh : ∃ y : B.val, q < omegaRank e B y
    · obtain ⟨y, hy⟩ := hhigh
      exact fullWindow e B q y hy
    · refine hD.mono ?_
      intro y hy
      have hle : q ≤ omegaRank e B ⟨y, hy.1⟩ := by
        rw [← hb]
        exact omegaRank_le e B (orderD hy).1
      exact ⟨⟨y, hy.1⟩, le_antisymm (le_of_not_gt fun h => hhigh ⟨_, h⟩) hle, rfl⟩
  refine ⟨hinB, hh.2 _ _ (finite_empty.subset ?_)⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hyn⟩
  have hge : h W ≤ pointLevel e B y :=
    le_of_not_gt fun ht => hyn ((mem_prefix_iff e B y _).mpr ht)
  apply hD
  refine ((windowBeforeFinite e B y hy).image Subtype.val).subset ?_
  intro z hz
  have hlo := (orderD hz).1
  have hhi := (orderD hz).2.le.trans hge
  have hl := omegaRank_le e B (x := ⟨x, hxB⟩) hlo
  have hu := omegaRank_le e B hhi
  exact ⟨⟨z, hz.1⟩, ⟨le_antisymm (hu.trans_eq hy) (hb.symm.trans_le hl), hhi⟩, rfl⟩

private def HasLadder {T : Set ℝ} (i : Level T) : Prop :=
  ∃ l : ℕ → Level T, (∀ n, l n < i) ∧ ∀ b < i, ∃ n, b < l n

private noncomputable def ladder {T : Set ℝ} (i : Level T) : ℕ → Level T := by
  classical
  exact if hi : HasLadder i then hi.choose else fun _ => i

private theorem windowLadder {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) (q : Ordinal)
    (hin : (omegaWindow e A q).val.Infinite) : HasLadder (h (omegaWindow e A q)) := by
  let W := omegaWindow e A q
  let S : Set (Level T) := range (pointLevel e W)
  have hS : S.Countable := by
    let _ : Countable W.val := W.property.1.to_subtype
    exact countable_range _
  have hlt : ∀ y ∈ S, y < h W := by
    rintro _ ⟨⟨_, x, hx, rfl⟩, rfl⟩
    exact omegaWindowInside e h hh A x hx hin
  have hcof : ∀ b < h W, ∃ y ∈ S, b < y := by
    intro b hb
    have hout : (W.val \ Prefix e b).Infinite := fun hf => hb.not_ge (hh.2 W b hf)
    obtain ⟨y, ⟨hy, hyb⟩, hne⟩ := (hout.sdiff
      (finite_singleton (e.symm b).val)).nonempty
    have hn : pointLevel e W ⟨y, hy⟩ ≠ b := by
      intro he
      exact hne (congrArg Subtype.val (e.eq_symm_apply.mpr he))
    exact ⟨pointLevel e W ⟨y, hy⟩, mem_range_self _, lt_of_le_of_ne
      (le_of_not_gt fun hlt => hyb ((mem_prefix_iff e W ⟨y, hy⟩ b).mpr hlt)) hn.symm⟩
  obtain ⟨x, hx⟩ := hin.nonempty
  obtain ⟨l, hl⟩ := hS.exists_eq_range ⟨_, mem_range_self (⟨x, hx⟩ : W.val)⟩
  refine ⟨l, fun n => hlt _ (hl.symm ▸ mem_range_self n), fun b hb => ?_⟩
  obtain ⟨y, hy, hby⟩ := hcof b hb
  obtain ⟨n, rfl⟩ := hl ▸ hy
  exact ⟨n, hby⟩

private noncomputable def ladderIndex {T : Set ℝ} (i b : Level T) : ℕ := by
  classical
  exact if hb : ∃ n, b < ladder i n then Nat.find hb else 0

private theorem ladderIndexSpec {T : Set ℝ} {i b : Level T} (hi : HasLadder i) (hb : b < i) :
    b < ladder i (ladderIndex i b) ∧ ladder i (ladderIndex i b) < i := by
  classical
  have hh : ∃ n, b < ladder i n := by simpa only [ladder, dif_pos hi] using hi.choose_spec.2 b hb
  exact ⟨by simpa only [ladderIndex, dif_pos hh] using Nat.find_spec hh,
    by simpa only [ladder, dif_pos hi] using hi.choose_spec.1 (ladderIndex i b)⟩

private noncomputable def omegaIndex {T : Set ℝ} (e : T ≃ Level T) (A : Move T)
    (x : A.val) : Index :=
  Ordinal.ToType.mk ⟨omegaRank e A x, by
    have ht : Ordinal.type (rankRel e A) < (Cardinal.aleph 1).ord := by
      apply Cardinal.lt_ord.mpr
      rw [Ordinal.card_type]
      exact (Cardinal.le_aleph0_iff_set_countable.mpr A.property.1).trans_lt
        Cardinal.aleph0_lt_aleph_one
    exact ((Ordinal.le_mul_right _ Ordinal.omega0_ne_zero.pos).trans
      (Ordinal.mul_div_le _ _)).trans_lt ((Ordinal.typein_lt_type (rankRel e A) x).trans ht)⟩

private theorem omegaIndex_eq {T : Set ℝ} (e : T ≃ Level T) (A B : Move T)
    (x : A.val) (y : B.val) :
    omegaIndex e A x = omegaIndex e B y ↔ omegaRank e A x = omegaRank e B y := by
  constructor
  · exact fun he => congrArg Subtype.val (Ordinal.ToType.mk.injective he)
  · intro he
    unfold omegaIndex
    apply congrArg (Ordinal.ToType.mk (o := (Cardinal.aleph 1).ord))
    exact Subtype.ext he

private noncomputable def natOffset (n : ℕ) : Offset :=
  Ordinal.ToType.mk ⟨(n : Ordinal), (Ordinal.natCast_lt_omega0 n).trans_le
    (by
      change Ordinal.omega0 ≤ (Cardinal.aleph Ordinal.omega0).ord
      rw [← Cardinal.ord_aleph0, Cardinal.ord_le_ord]
      exact Cardinal.aleph0_le_aleph _)⟩

private theorem natOffset_injective : Function.Injective natOffset := by
  intro n m he
  have hc := congrArg Subtype.val (Ordinal.ToType.mk.injective he)
  change (n : Ordinal) = (m : Ordinal) at hc
  exact_mod_cast hc

private noncomputable def windowCode {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (A : Move T) (x : A.val) : Code := by
  classical
  let W := omegaWindow e A (omegaRank e A x)
  exact (omegaIndex e A x, natOffset (if W.val.Finite then 0 else
    ladderIndex (h W) (pointLevel e A x) + 1))

private theorem windowCodeFinite {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : Move T) (z : Code) :
    {x : A.val | windowCode e h A x = z}.Finite := by
  classical
  let S := {x : A.val | windowCode e h A x = z}
  by_cases hn : S.Nonempty
  · obtain ⟨x, hx⟩ := hn
    let q := omegaRank e A x
    let W := omegaWindow e A q
    have hq (y : A.val) (hy : y ∈ S) : omegaRank e A y = q :=
      (omegaIndex_eq e A A y x).mp (congrArg Prod.fst (hy.trans hx.symm))
    by_cases hf : W.val.Finite
    · exact (hf.preimage Subtype.val_injective.injOn).subset
        fun y hy => ⟨y, hq y hy, rfl⟩
    · let i := h W
      let j := ladderIndex i (pointLevel e A x)
      have hl : HasLadder i := windowLadder e h hh A q hf
      have hj : ladder i j < i :=
        (ladderIndexSpec hl (omegaWindowInside e h hh A x rfl hf)).2
      refine ((omegaWindowBelow e h hh A q hj).preimage Subtype.val_injective.injOn).subset ?_
      intro y hy
      have he := natOffset_injective (congrArg Prod.snd
        (show windowCode e h A y = windowCode e h A x from hy.trans hx.symm))
      have he' : ladderIndex i (pointLevel e A y) = j := by
        have hxq : omegaRank e A x = q := rfl
        have hnot : ¬ (omegaWindow e A q).val.Finite := hf
        simpa only [windowCode, hq y hy, hxq, if_neg hnot, Nat.add_right_cancel_iff] using he
      refine ⟨⟨y, hq y hy, rfl⟩, (mem_prefix_iff e A y _).mpr ?_⟩
      rw [← he']
      exact (ladderIndexSpec hl (omegaWindowInside e h hh A y (hq y hy) hf)).1
  · change S.Finite
    rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact finite_empty

private def StableWindow {T : Set ℝ} (e : T ≃ Level T) (A : ℕ → Move T) (x : ℝ) : Prop :=
  ∃ (hx : ∀ n, x ∈ (A n).val) (k : ℕ) (q : Ordinal),
    ∀ n ≥ k, omegaRank e (A n) ⟨x, hx n⟩ = q

private theorem stableWindowCode {T : Set ℝ} (e : T ≃ Level T) (h : Move T → Level T)
    (hh : LeastHeight e h) (A : ℕ → Move T) (x : ℝ)
    (hf : ForwardTail A) (hs : StableWindow e A x) :
    ∃ (hx : ∀ n, x ∈ (A n).val) (k : ℕ) (z : Code),
      ∀ n ≥ k, windowCode e h (A n) ⟨x, hx n⟩ = z := by
  classical
  obtain ⟨k₀, hk₀⟩ := hf
  obtain ⟨hx, k₁, q, hq⟩ := hs
  let k := max k₀ k₁
  let H (n : ℕ) := h (omegaWindow e (A n) q)
  let Inf (n : ℕ) := (omegaWindow e (A n) q).val.Infinite
  have hr (n : ℕ) (hn : k ≤ n) := hq n ((le_max_right k₀ k₁).trans hn)
  have hs (n : ℕ) (hn : k ≤ n) (hi : Inf n) : Inf (n + 1) ∧ H (n + 1) ≤ H n :=
    moveWindow e h hh (hk₀ n ((le_max_left k₀ k₁).trans hn)) (hx n) (hx (n + 1))
      (hr n hn) (hr (n + 1) (hn.trans (Nat.le_succ n))) hi
  have he (m n : ℕ) (hm : k ≤ m) (hn : k ≤ n) :
      omegaIndex e (A m) ⟨x, hx m⟩ = omegaIndex e (A n) ⟨x, hx n⟩ :=
    (omegaIndex_eq e _ _ _ _).mpr ((hr m hm).trans (hr n hn).symm)
  by_cases hex : ∃ n ≥ k, Inf n
  · obtain ⟨m, hm, hmi⟩ := hex
    have hi (n : ℕ) (hn : m ≤ n) : Inf n := by
      induction n, hn using Nat.le_induction with
      | base => exact hmi
      | succ n hn ih => exact (hs n (hm.trans hn) ih).1
    have hm' : Antitone (fun n => H (m + n)) :=
      antitone_nat_of_succ_le fun n =>
        (hs (m + n) (hm.trans (Nat.le_add_right _ _)) (hi _ (Nat.le_add_right _ _))).2
    obtain ⟨j, hj⟩ := WellFoundedLT.antitone_chain_condition hm'
    let l := m + j
    refine ⟨hx, l, windowCode e h (A l) ⟨x, hx l⟩, fun n hn => ?_⟩
    have hmn : m ≤ n := (Nat.le_add_right m j).trans hn
    have hn' : j ≤ n - m := by omega
    have hH : H n = H l := by
      simpa only [Nat.add_sub_of_le hmn, l] using (hj (n - m) hn').symm
    have hnl : k ≤ l := hm.trans (Nat.le_add_right m j)
    simp only [windowCode, hr n (hnl.trans hn), hr l hnl, if_neg (hi n hmn),
      if_neg (hi l (Nat.le_add_right m j)), he n l (hnl.trans hn) hnl]
    have hp : pointLevel e (A n) ⟨x, hx n⟩ = pointLevel e (A l) ⟨x, hx l⟩ := rfl
    change (_, natOffset (ladderIndex (H n) _ + 1)) =
      (_, natOffset (ladderIndex (H l) _ + 1))
    rw [hH, hp]
  · refine ⟨hx, k, windowCode e h (A k) ⟨x, hx k⟩, fun n hn => ?_⟩
    have hn' : (omegaWindow e (A n) q).val.Finite := by
      by_contra hf
      exact hex ⟨n, hn, hf⟩
    have hk' : (omegaWindow e (A k) q).val.Finite := by
      by_contra hf
      exact hex ⟨k, le_rfl, hf⟩
    simp only [windowCode, hr n hn, hr k le_rfl, if_pos hn', if_pos hk', he n k hn le_rfl]

/-- Apply the cut and stable-code tests to a countable family of restrictions. -/
def H1 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T)
    (_hi : RegularInput T) (p : ℕ → Projection) (S : ℕ → Set ℝ),
    LeastHeight e h →
    ∃ (L : Menu T) (F : ℕ → Move T → Move T → Finset ℝ),
      ∀ A x, (∀ n, x ∈ (A n).val) → ForwardTail A → ¬ HasTailBound e h L A x →
        (∃ n, x ∈ F n (A n) (A (n + 1))) ∨
        ∀ i, x ∈ S i → LocalReady e h p (localPlay S A i) x

/-- A prefix strategy can defer a reply on an untested stutter to the
next test of that prefix. -/
def H2 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (_hi : RegularInput T) (L : Menu T),
    WinsWhen (PhaseBound e L)

/-- Stabilization of the quotient of the ordinal rank by omega suffices
for a win on a forward tail. -/
def H3 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (_hi : RegularInput T)
    (S : ℕ → Set ℝ),
    LeastHeight e h → WinsWhen (fun A x => ForwardTail A ∧
      ∃ i, x ∈ S i ∧ StableWindow e (localPlay S A i) x)

/-- The remaining play passes all cut and rank tests inside each rational
interval containing the persistent point. -/
def H4 : Prop :=
  ∀ (T : Set ℝ) (e : T ≃ Level T) (h : Move T → Level T) (hi : RegularInput T),
    LeastHeight e h → ∃ (p : ℕ → Projection) (L : Menu T),
      WinsWhen (fun A x => CrossingPlay e h (RegularInput.large hi) L A x ∧ ForwardTail A ∧
        InsideFiberTail e h A x ∧ DeepCuts e A x ∧ Rising e p A x ∧
        ¬ PhaseBound e L A x ∧ ∀ i, x ∈ interval i →
          LocalReady e h p (localPlay interval A i) x ∧ ¬ StableWindow e (localPlay interval A i) x)

theorem coversPhaseBounds : H2 := by
  classical
  intro T e hi L
  choose G hG using fun i : Level T =>
    RegularInput.smallerWins hi (Prefix e i) (prefix_subset e i) (prefix_small e i)
  let D (i : Level T) (A : Move T) := (canon_exception (Prefix e i) A).toFinset
  let C (i : Level T) (A : Move T) := canon (Prefix e i) A
  let reply (n : ℕ) (A B : Move T) (i : Level T) : Finset ℝ :=
    (D i A ∪ D i B) ∪
      (Finset.range (n + 1)).biUnion fun j =>
        G i j (C i A).val (C i B).val ∪ G i j (C i A).val (C i A).val
  let F (n : ℕ) (A B : Move T) : Finset ℝ := (L n A B).biUnion (reply n A B)
  refine ⟨F, ?_⟩
  intro A x hx hp
  obtain ⟨i, k, hxi, hf, hs⟩ := hp
  let active (n : ℕ) := i ∈ L n (A n) (A (n + 1))
  let B (n : ℕ) := C i (A n)
  have send {n : ℕ} (hn : active n) (hm : x ∈ reply n (A n) (A (n + 1)) i) :
      x ∈ F n (A n) (A (n + 1)) :=
    Finset.mem_biUnion.mpr ⟨i, hn, hm⟩
  have atTest (n : ℕ) : ∃ m, n ≤ m ∧ active m ∧
      ∀ t, n ≤ t → t < m → ¬ active t := by
    let z := Nat.find (hf n)
    have hz : n ≤ z ∧ active z := Nat.find_spec (hf n)
    exact ⟨z, hz.1, hz.2, fun t ht htz hact =>
      (Nat.find_min' (hf n) ⟨ht, hact⟩).not_gt htz⟩
  have unchanged {n m : ℕ} (hn : k ≤ n) (hnm : n ≤ m)
      (ht : ∀ t, n ≤ t → t < m → ¬ active t) : B n = B m := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      exact (ih fun t hnt htm => ht t hnt (Nat.lt_succ_of_lt htm)).trans
        (canon_eq _ _ _ (hs m (hn.trans hm) (ht m hm (Nat.lt_succ_self m))))
  by_contra! havoid
  have hxB (n : ℕ) (hn : k ≤ n) : x ∈ (B n).val := by
    obtain ⟨m, hnm, hm, ht⟩ := atTest n
    rw [unchanged hn hnm ht]
    by_contra hmiss
    exact havoid m (send hm (Finset.mem_union_left _
      (Finset.mem_union_left _ ((Finite.mem_toFinset _).mpr ⟨⟨hx m, hxi⟩, hmiss⟩))))
  obtain ⟨j, hj⟩ := hG i (fun j => (B (k + j)).val)
    (fun _ => (B _).property.1) (fun _ => inter_subset_right)
    x (fun j => hxB (k + j) (Nat.le_add_right k j))
  let n := k + j
  obtain ⟨m, hnm, hm, ht⟩ := atTest n
  apply havoid m
  apply send hm
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  refine ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
  by_cases eq : n = m
  · apply Finset.mem_union_left
    simpa only [← eq, n, B, Nat.add_assoc] using hj
  · have hlt : n < m := lt_of_le_of_ne hnm eq
    have hnm' : n + 1 ≤ m := hlt
    have eq₁ : B n = B m := unchanged (Nat.le_add_right k j) hnm ht
    have eq₂ : B (n + 1) = B m :=
      unchanged (by omega) hnm' (fun t hnt htm => ht t (by omega) htm)
    apply Finset.mem_union_right
    change x ∈ G i j (B m).val (B m).val
    change x ∈ G i j (B n).val (B (n + 1)).val at hj
    rwa [eq₁, eq₂] at hj

theorem localize : H1 := by
  classical
  intro T e h hi p S hh
  obtain ⟨G, hG⟩ :=
    OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.coversStableAndOutliers T e h p hh
      (RegularInput.large hi) (RegularInput.smallerWins hi)
  refine ⟨localMenu e h hh S, restrictReply S G, fun A x hx hf hn => ?_⟩
  by_cases hF : ∃ n, x ∈ restrictReply S G n (A n) (A (n + 1))
  · exact Or.inl hF
  · refine Or.inr fun i hs => ?_
    let B := localPlay S A i
    have hxB (n : ℕ) : x ∈ (B n).val := ⟨hx (i + n), hs⟩
    have hfB : ForwardTail B := localForward hf S i
    have avoid (n : ℕ) : x ∉ G n (B n) (B (n + 1)) := by
      intro hm
      exact hF ⟨i + n, mem_restrictReply S G A x i n hm⟩
    have hin : InsideFiberTail e h B x := by
      rcases fiberCases e h hh B x hxB hfB with hb | hb
      · exact hb
      · obtain ⟨n, hn⟩ := hG B x hxB (Or.inl hb)
        exact (avoid n hn).elim
    have hmiss : ¬ HasTailBound e h (cutMenu e h hh) B x :=
      fun hb => hn (liftBound e h hh S A x i hin hb)
    have hcuts : DeepCuts e B x := force_deep_cuts e h hh B x hfB hin hmiss
    refine ⟨hin, hcuts, ?_, rankRises _ ?_⟩
    · refine ⟨hxB, fun j => rankRises _ ?_⟩
      rintro ⟨k, q, hq⟩
      obtain ⟨n, hn⟩ := hG B x hxB (Or.inr ⟨j, hxB, k, q, hq⟩)
      exact avoid n hn
    · rintro ⟨k, i, hi⟩
      exact hmiss ⟨i, k, fun n hn => Or.inl (hi n hn)⟩

theorem coversStableWindows : H3 := by
  classical
  intro T e h hi S hh
  obtain ⟨W, hWT, hsmall, ⟨j⟩⟩ := fits (RegularInput.large hi)
  obtain ⟨F, hF⟩ := winsStableCode W j (RegularInput.smallerWins hi W hWT hsmall)
    (fun _ => windowCode e h) (fun _ _ => univ)
    (fun _ A z => (windowCodeFinite e h hh A z).subset (fun _ hx => hx.2))
  refine ⟨restrictReply S F, ?_⟩
  intro A x hx ⟨hf, i, hi', hs⟩
  let B := localPlay S A i
  have hxB (n : ℕ) : x ∈ (B n).val := ⟨hx (i + n), hi'⟩
  obtain ⟨hx', k, z, hz⟩ := stableWindowCode e h hh B x (localForward hf S i) hs
  obtain ⟨n, hn⟩ := hF B x hxB ⟨hx', 0, k, z, fun n hn => ⟨mem_univ _, hz n hn⟩⟩
  exact ⟨i + n, mem_restrictReply S F A x i n hn⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 T e h hi hh
  obtain ⟨p, L, G, hG⟩ := h4 T e h hi hh
  obtain ⟨R, hR⟩ := h3 T e h hi interval hh
  obtain ⟨Q, hQ⟩ := h2 T e hi L
  obtain ⟨M, F, hF⟩ := h1 T e h hi p interval hh
  let U : Menu T := fun n A B => L n A B ∪ M n A B
  refine ⟨p, U, fun n A B => F n A B ∪ (Q n A B ∪ (R n A B ∪ G n A B)), ?_⟩
  intro A x hx hp
  obtain ⟨hc, hf, hin, hd, hr⟩ := hp
  have hnL : ¬ HasTailBound e h L A x := fun hb =>
    hc.1.2.1 (tailBound_mono (fun _ _ _ => Finset.subset_union_left) hb)
  have hnM : ¬ HasTailBound e h M A x := fun hb =>
    hc.1.2.1 (tailBound_mono (fun _ _ _ => Finset.subset_union_right) hb)
  rcases hF A x hx hf hnM with ⟨n, hn⟩ | hloc
  · exact ⟨n, Finset.mem_union_left _ hn⟩
  · by_cases hphase : PhaseBound e L A x
    · obtain ⟨n, hn⟩ := hQ A x hx hphase
      exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_left _ hn)⟩
    · by_cases hstable : ∃ i, x ∈ interval i ∧ StableWindow e (localPlay interval A i) x
      · obtain ⟨n, hn⟩ := hR A x hx ⟨hf, hstable⟩
        exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hn))⟩
      · have hlocal (i : ℕ) (hi' : x ∈ interval i) :
            LocalReady e h p (localPlay interval A i) x ∧ ¬ StableWindow e (localPlay interval A i) x :=
          ⟨hloc i hi', fun hs => hstable ⟨i, hi', hs⟩⟩
        obtain ⟨n, hn⟩ := hG A x hx
          ⟨⟨⟨hc.1.1, hnL, hc.1.2.2⟩, hc.2⟩, hf, hin, hd, hr, hphase, hlocal⟩
        exact ⟨n, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hn))⟩

end OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
