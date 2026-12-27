import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# One full family and its transversals

Each point outside the five carriers uses all five. A five-node carrier
has no additional user. A six-node carrier has at most one and a
seven-node carrier at most five. Thus many of the thirty covered nodes
must have supports avoiding all carriers. Each such support contains
a transversal meeting the five carriers at five distinct private nodes.

The original statement is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem triple {α : Type} [DecidableEq α] {L : Finset α → Prop}
    (cap : ∀ l, L l → l.card ≤ 7)
    (flat : ∀ a b c, L a → L b → L c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c)
    (D : Finset (Finset α)) (lines : ∀ l ∈ D, L l) (size : D.card = 3) :
    (D.biUnion id).card ≤ 20 := by
  obtain ⟨a,b,c,_,_,_,rfl⟩ := card_eq_three.mp size
  have ha := lines a (by simp)
  have hb := lines b (by simp)
  have hc := lines c (by simp)
  have ca := cap a ha
  have cb := cap b hb
  have cc := cap c hc
  simp only [biUnion_insert, singleton_biUnion, id]
  by_contra! k
  have u := card_union_add_card_inter a (b ∪ c)
  have v := card_union_add_card_inter b c
  have h1 : Disjoint a (b ∪ c) :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have h2 : Disjoint b c :=
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  exact flat a b c ha hb hc (by omega) (by omega) (by omega)
    (h1.mono_right subset_union_left) (h1.mono_right subset_union_right) h2

theorem meet {X l m : Finset (ℝ × ℝ)}
    (hl : ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (hm : ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      m = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
    (ne : l ≠ m) : (l ∩ m).card ≤ 1 := by
  obtain ⟨u,p,rfl⟩ := hl
  obtain ⟨v,q,rfl⟩ := hm
  apply card_le_one.mpr
  intro x hx y hy
  by_contra d
  obtain ⟨a,b⟩ := mem_inter.mp hx
  obtain ⟨s,t⟩ := mem_inter.mp hy
  apply ne
  ext z
  simp only [mem_filter]
  have left := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := u) (v := v)
    (z := z) p d (mem_filter.mp a).2 (mem_filter.mp s).2 (mem_filter.mp b).2 (mem_filter.mp t).2
  have right := OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := v) (v := u)
    (z := z) q d (mem_filter.mp b).2 (mem_filter.mp t).2 (mem_filter.mp a).2 (mem_filter.mp s).2
  exact and_congr_right fun _ => ⟨left,right⟩

theorem passes {α : Type} [DecidableEq α] {R : Finset (Finset α)}
    (size : R.card = 5) {l : Finset α} (cross : ∀ r ∈ R, (l ∩ r).card ≤ 1) :
    (l ∩ R.biUnion id).card ≤ 5 ∧ ((l ∩ R.biUnion id).card = 5 →
      ∀ r ∈ R, ∃ y ∈ l ∩ r, (R.filter fun m => y ∈ m) = {r}) := by
  let Y := l ∩ R.biUnion id
  let T := fun y => R.filter fun m => y ∈ m
  have non (y) (hy : y ∈ Y) : 1 ≤ (T y).card := by
    obtain ⟨r,hr,hyr⟩ := mem_biUnion.mp (mem_inter.mp hy).2
    exact card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,hyr⟩⟩
  have eq : (∑ y ∈ Y, (T y).card) = ∑ r ∈ R, (l ∩ r).card := by
    have h (r) (hr : r ∈ R) : l ∩ r = Y.filter fun y => y ∈ r := by
      ext y
      refine ⟨fun h => ?_,fun h => ?_⟩
      · obtain ⟨yl,yr⟩ := mem_inter.mp h
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨yl,mem_biUnion.mpr ⟨r,hr,yr⟩⟩,yr⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    rw [sum_congr rfl fun r hr => congrArg Finset.card (h r hr)]
    simp only [T,card_filter]
    rw [sum_comm]
  have a := sum_le_sum non
  have b := sum_le_sum cross
  rw [← card_eq_sum_ones] at a b
  refine ⟨show Y.card ≤ 5 by omega,?_⟩
  intro five r hr
  change Y.card = 5 at five
  have e : (l ∩ r).card = 1 :=
    (sum_eq_sum_iff_of_le cross).mp (by rw [← card_eq_sum_ones]; omega) r hr
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (l ∩ r).card by omega)
  obtain ⟨yl,yr⟩ := mem_inter.mp hy
  have yy : y ∈ Y := mem_inter.mpr ⟨yl,mem_biUnion.mpr ⟨r,hr,yr⟩⟩
  have t : 1 = (T y).card :=
    (sum_eq_sum_iff_of_le non).mp (by rw [← card_eq_sum_ones]; omega) y yy
  exact ⟨y,hy,(eq_of_subset_of_card_le
    (singleton_subset_iff.mpr (show r ∈ T y from mem_filter.mpr ⟨hr,yr⟩))
    (by rw [card_singleton]; omega)).symm⟩

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let L := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, L l → l.card ≤ 7) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card = 3 → (D.biUnion id).card ≤ 20) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, L l) → R.card = 5 →
    let A := R.biUnion id
    A.card = 30 →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card = 5 → (D.biUnion id).card = 30 → D = R) →
    ∃ S : ℝ × ℝ → Finset (Finset (ℝ × ℝ)),
      (∀ x ∈ X, (S x).card = 7 ∧ (∀ l ∈ S x, L l) ∧ (S x).biUnion id = X.erase x) ∧
      ∀ l, L l → (X.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 11 else if l.card = 6 then 7 else if l ∈ R then 6
        else if l.card = 5 then 4 else if l.card = 4 then 3 else if l.card = 3 then 3 else 1

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let L := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, L l → l.card ≤ 7) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card = 3 → (D.biUnion id).card ≤ 20) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, L l) → R.card = 5 →
    let A := R.biUnion id
    A.card = 30 →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card = 5 → (D.biUnion id).card = 30 → D = R) →
    (∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
    IsGC 2 (X \ A) →
    ∀ S : ℝ × ℝ → Finset (Finset (ℝ × ℝ)),
      (∀ x ∈ X, (S x).card = 7 ∧ (∀ l ∈ S x, L l) ∧ (S x).biUnion id = X.erase x) →
      (∀ l, L l → (X.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 11 else if l.card = 6 then 7 else if l ∈ R then 6
        else if l.card = 5 then 4 else if l.card = 4 then 3 else if l.card = 3 then 3 else 1) →
      (∀ l ∈ R, (A.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 5 else if l.card = 6 then 1 else 0) →
      (∀ x ∈ X \ A, R ⊆ S x) →
      (∀ x ∈ A, (S x ∩ R).card ≤ 2 ∧ ((S x ∩ R).card = 2 → ((S x ∩ R).biUnion id).card = 14)) →
      (∀ l, L l → l ∉ R → l.card = 7 → 2 ≤ (l ∩ (X \ A)).card) →
      let P := A.filter fun x => Disjoint (S x) R
      let T := (P.biUnion S).filter fun l => (l ∩ A).card = 5
      (∀ x ∈ P, ∃ l ∈ T, l ∈ S x) →
      (∀ l ∈ T, ∀ r ∈ R, ∃ y ∈ l ∩ r, (R.filter fun m => y ∈ m) = {r}) →
      P.card ≤ ∑ l ∈ T, (if l.card = 7 then 11 else if l.card = 6 then 7 else 4) →
      (∀ l ∈ R, l.card = 6) → 25 ≤ P.card → False

def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let L := fun l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, L l → l.card ≤ 7) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card = 3 → (D.biUnion id).card ≤ 20) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    ∀ R : Finset (Finset (ℝ × ℝ)), (∀ l ∈ R, L l) → R.card = 5 →
    let A := R.biUnion id
    A.card = 30 →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, L l) → D.card = 5 → (D.biUnion id).card = 30 → D = R) →
    (∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
    IsGC 2 (X \ A) →
    ∀ S : ℝ × ℝ → Finset (Finset (ℝ × ℝ)),
      (∀ x ∈ X, (S x).card = 7 ∧ (∀ l ∈ S x, L l) ∧ (S x).biUnion id = X.erase x) →
      (∀ l, L l → (X.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 11 else if l.card = 6 then 7 else if l ∈ R then 6
        else if l.card = 5 then 4 else if l.card = 4 then 3 else if l.card = 3 then 3 else 1) →
      (∀ l ∈ R, (A.filter fun x => l ∈ S x).card ≤
        if l.card = 7 then 5 else if l.card = 6 then 1 else 0) →
      (∀ x ∈ X \ A, R ⊆ S x) →
      (∀ x ∈ A, (S x ∩ R).card ≤ 2 ∧ ((S x ∩ R).card = 2 → ((S x ∩ R).biUnion id).card = 14)) →
      (∀ l, L l → l ∉ R → l.card = 7 → 2 ≤ (l ∩ (X \ A)).card) →
      let P := A.filter fun x => Disjoint (S x) R
      let T := (P.biUnion S).filter fun l => (l ∩ A).card = 5
      (∀ x ∈ P, ∃ l ∈ T, l ∈ S x) →
      (∀ l ∈ T, ∀ r ∈ R, ∃ y ∈ l ∩ r, (R.filter fun m => y ∈ m) = {r}) →
      P.card ≤ ∑ l ∈ T, (if l.card = 7 then 11 else if l.card = 6 then 7 else 4) →
      (∃ l ∈ R, l.card = 7) →
      30 ≤ P.card + (R.filter fun l => l.card = 6).card + 5 * (R.filter fun l => l.card = 7).card → False

section
set_option maxHeartbeats 2500000 in
theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro estimates uniform rich X gc line cap flat four M G one all priv _ rem share Z _ _
  obtain ⟨R,e⟩ := card_eq_one.mp one
  have hr : R ∈ G := by rw [e]; simp
  obtain ⟨lines,five,thirty⟩ := (all R).mp hr
  let A := R.biUnion id
  have sub : A ⊆ X := by
    refine biUnion_subset.mpr fun l hl => ?_
    obtain ⟨u,_,eq⟩ := lines l hl
    exact eq.symm ▸ filter_subset _ _
  have three := triple (cap) flat
  have unq (D : Finset (Finset (ℝ × ℝ))) (ll : ∀ l ∈ D, line X l)
      (sz : D.card = 5) (big : (D.biUnion id).card = 30) : D = R := by
    have m := (all D).mpr ⟨ll,sz,big⟩
    rwa [e,mem_singleton] at m
  obtain ⟨S,cov,lim⟩ := estimates X gc cap three four R lines five thirty unq
  have cover (x) (hx : x ∈ X \ A) : R ⊆ S x :=
    (rem R hr).2.2.2 x hx (S x) (cov x (mem_sdiff.mp hx).1).1 (cov x (mem_sdiff.mp hx).1).2.1
      (cov x (mem_sdiff.mp hx).1).2.2
  have sharing (x) (hx : x ∈ A) :
      (S x ∩ R).card ≤ 2 ∧ ((S x ∩ R).card = 2 → ((S x ∩ R).biUnion id).card = 14) := by
    obtain ⟨n,ls,q⟩ := cov x (sub hx)
    exact ⟨(share R hr x hx (S x) n ls q).1,(share R hr x hx (S x) n ls q).2.1⟩
  have Bsize : (X \ A).card = 6 := by rw [card_sdiff_of_subset sub,gc.1,show A.card = 30 from thirty]
  have localCap (l) (hl : l ∈ R) : (A.filter fun x => l ∈ S x).card ≤
      if l.card = 7 then 5 else if l.card = 6 then 1 else 0 := by
    let U := A.filter fun x => l ∈ S x
    have incl : U ∪ (X \ A) ⊆ X.filter fun x => l ∈ S x := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact mem_filter.mpr ⟨sub (mem_filter.mp h).1,(mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,cover x h hl⟩
    have dis : Disjoint U (X \ A) := disjoint_left.mpr fun x hx k =>
      (mem_sdiff.mp k).2 (mem_filter.mp hx).1
    have v := (card_le_card incl).trans (lim l (lines l hl))
    rw [card_union_of_disjoint dis,Bsize,if_pos hl] at v
    change U.card ≤ _
    split_ifs at v ⊢ <;> omega
  have test (l) (hl : line X l) (out : l ∉ R) :
      (l ∩ A).card ≤ 5 ∧ ((l ∩ A).card = 5 →
        ∀ r ∈ R, ∃ y ∈ l ∩ r, (R.filter fun m => y ∈ m) = {r}) :=
    passes five fun r h => meet hl (lines r h) (fun eq => out (eq.symm ▸ h))
  have sec (l) (hl : line X l) (out : l ∉ R) (sz : l.card = 7) :
      2 ≤ (l ∩ (X \ A)).card := by
    have x := (test l hl out).1
    have ls : l ⊆ X := by obtain ⟨u,_,eq⟩ := hl; rw [eq]; exact filter_subset _ _
    have incl : l ⊆ l ∩ A ∪ l ∩ (X \ A) := fun y hy => by
      by_cases h : y ∈ A
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨hy,h⟩))
      · exact mem_union.mpr (.inr (mem_inter.mpr ⟨hy,mem_sdiff.mpr ⟨ls hy,h⟩⟩))
    have := (card_le_card incl).trans (card_union_le _ _)
    omega
  let P := A.filter fun x => Disjoint (S x) R
  let T := (P.biUnion S).filter fun l => (l ∩ A).card = 5
  have pure (x) (hx : x ∈ P) : ∃ l ∈ T, l ∈ S x := by
    have ax := (mem_filter.mp hx).1
    obtain ⟨n,ls,q⟩ := cov x (sub ax)
    by_contra! nope
    have bound (l) (hl : l ∈ S x) : (l ∩ A).card ≤ 4 := by
      have out : l ∉ R := disjoint_left.mp (mem_filter.mp hx).2 hl
      have le := (test l (ls l hl) out).1
      by_contra! gt
      exact nope l (mem_filter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hl⟩,by omega⟩) hl
    have incl : A.erase x ⊆ (S x).biUnion fun l => l ∩ A := by
      intro y hy
      obtain ⟨ne,ya⟩ := mem_erase.mp hy
      have m : y ∈ (S x).biUnion id := by rw [q]; exact mem_erase.mpr ⟨ne,sub ya⟩
      obtain ⟨l,hl,yl⟩ := mem_biUnion.mp m
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨yl,ya⟩⟩
    have low := (card_le_card incl).trans (card_biUnion_le_card_mul _ _ _ bound)
    rw [card_erase_of_mem ax,show A.card = 30 from thirty,n] at low
    omega
  have basic (l) (hl : l ∈ T) : line X l ∧ l ∉ R := by
    obtain ⟨x,hx,u⟩ := mem_biUnion.mp (mem_filter.mp hl).1
    exact ⟨(cov x (sub (mem_filter.mp hx).1)).2.1 l u,disjoint_left.mp (mem_filter.mp hx).2 u⟩
  have each (l) (hl : l ∈ T) := (test l (basic l hl).1 (basic l hl).2).2 (mem_filter.mp hl).2
  have cost : P.card ≤ ∑ l ∈ T, (if l.card = 7 then 11 else if l.card = 6 then 7 else 4) := by
    have incl : P ⊆ T.biUnion fun l => X.filter fun x => l ∈ S x := by
      intro x hx
      obtain ⟨l,hl,u⟩ := pure x hx
      exact mem_biUnion.mpr ⟨l,hl,mem_filter.mpr ⟨sub (mem_filter.mp hx).1,u⟩⟩
    refine (card_le_card incl).trans (card_biUnion_le.trans (sum_le_sum fun l hl => ?_))
    have v := lim l (basic l hl).1
    rw [if_neg (basic l hl).2] at v
    split_ifs at v ⊢ <;> omega
  have total : 30 ≤ P.card + (R.filter fun l => l.card = 6).card +
      5 * (R.filter fun l => l.card = 7).card := by
    let U := fun l => A.filter fun x => l ∈ S x
    have incl : A ⊆ P ∪ R.biUnion U := by
      intro x hx
      by_cases h : Disjoint (S x) R
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,h⟩))
      · obtain ⟨l,a,b⟩ := not_disjoint_iff.mp h
        exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨l,b,mem_filter.mpr ⟨hx,a⟩⟩))
    have high := (card_le_card incl).trans (card_union_le _ _)
    have b : (R.biUnion U).card ≤ ∑ l ∈ R,
        ((if l.card = 6 then 1 else 0) + 5 * (if l.card = 7 then 1 else 0)) := by
      refine card_biUnion_le.trans (sum_le_sum fun l hl => ?_)
      have v := localCap l hl
      unfold U
      split_ifs at v ⊢ <;> omega
    rw [sum_add_distrib,← mul_sum,← card_filter,← card_filter] at b
    rw [show A.card = 30 from thirty] at high
    omega
  by_cases some7 : ∃ l ∈ R, l.card = 7
  · exact rich X gc cap three four R lines five thirty unq (priv R hr) (rem R hr).1
      S cov lim localCap cover sharing sec pure each cost some7 total
  push Not at some7
  have all6 (l) (hl : l ∈ R) : l.card = 6 := by
    have small (m) (hm : m ∈ R) : m.card ≤ 6 := by
      have := cap m (lines m hm)
      have := some7 m hm
      omega
    have a := sum_le_sum small
    rw [sum_const,smul_eq_mul,five] at a
    have b : (R.biUnion id).card ≤ ∑ t ∈ R, t.card := card_biUnion_le
    exact (sum_eq_sum_iff_of_le small).mp (by rw [sum_const,smul_eq_mul,five]; omega) l hl
  have empty : (R.filter fun l => l.card = 7) = ∅ := filter_eq_empty_iff.mpr some7
  have six : (R.filter fun l => l.card = 6) = R := filter_eq_self.mpr all6
  rw [empty,card_empty,six,five] at total
  exact uniform X gc cap three four R lines five thirty unq (priv R hr) (rem R hr).1
    S cov lim localCap cover sharing sec pure each cost all6 (by change 25 ≤ P.card; omega)
end
end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H1_R1
