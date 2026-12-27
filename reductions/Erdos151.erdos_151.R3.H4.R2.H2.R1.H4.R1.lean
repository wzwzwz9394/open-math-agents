import OMAReductions.R_Erdos151_erdos_151_R3_H4_R2_H2_R1

-- Reduction Erdos151.erdos_151.R3.H4.R2.H2.R1.H4.R1 of step Erdos151.erdos_151.R3.H4.R2.H2.R1.H4
-- Credit: @ThatServerGuy

/-!
# Three labels over a thirteen-vertex core

Keep the third root separate. Its neighbours in the old core become rows,
and its non-neighbours in that core form K. The resulting twelve rows
are covered by three independent labels. Each row has a block of core
neighbours. To represent the old test exactly we add edges between old
rows with no common label and disjoint old blocks. This still gives a
triangle-free graph on the rows.

The graph on K is four-regular. In a counterexample, if three rows
carry only the same single label, their three blocks in K must be pairwise disjoint, and
each union of two blocks must meet every independent four. Counting
degrees in the rest of K forces equality in three simultaneous bounds,
which is impossible. Thus each label has at most two singleton rows.
At most seven rows carry multiple labels, so the total number of
singleton rows is five or six. We also bound the occurrences of each
core vertex in blocks, and the sum of block size, row degree and
label count for each row.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H4_R2_H2_R1_H4_R1

open Finset SimpleGraph OMA.R_Erdos151_erdos_151_R3_H4_R2_H2_R1
open scoped Classical

def H1 : Prop :=
  ∀ {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (K R A B D : Finset (Fin n)) (M : Fin n → Finset (Fin n)),
    F.CliqueFree 3 → H.CliqueFree 3 →
    K.card = 13 → R.card = 12 → Disjoint K R → A ∪ B ∪ D = R →
    H.IsIndepSet (A : Set (Fin n)) → H.IsIndepSet (B : Set (Fin n)) →
    H.IsIndepSet (D : Set (Fin n)) → A.card ≤ 7 → B.card ≤ 7 → D.card ≤ 7 →
    (∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 4) →
    (∀ i ∈ R, M i ⊆ K ∧ F.IsIndepSet (M i : Set (Fin n))) →
    (∀ i ∈ R, ∀ j ∈ R, H.Adj i j → Disjoint (M i) (M j)) →
    (∀ v ∈ K, (R.filter fun i => v ∈ M i).card ≤ 3) →
    (∀ i ∈ R, (M i).card + (R.filter (H.Adj i)).card +
      (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) + (if i ∈ D then 1 else 0) ≤ 7) →
    (R \ (B ∪ D)).card ≤ 2 → (R \ (A ∪ D)).card ≤ 2 → (R \ (A ∪ B)).card ≤ 2 →
    (R \ (B ∪ D)).card + (R \ (A ∪ D)).card + (R \ (A ∪ B)).card = 5 →
    ∃ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) ∧
    ∃ T ⊆ R, H.IsIndepSet (T : Set (Fin n)) ∧ (∀ i ∈ T, Disjoint S (M i)) ∧
      8 ≤ S.card + T.card + (if Disjoint T A then 1 else 0) +
        (if Disjoint T B then 1 else 0) + (if Disjoint T D then 1 else 0)

def H2 : Prop :=
  ∀ {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (K R A B D : Finset (Fin n)) (M : Fin n → Finset (Fin n)),
    F.CliqueFree 3 → H.CliqueFree 3 →
    K.card = 13 → R.card = 12 → Disjoint K R → A ∪ B ∪ D = R →
    H.IsIndepSet (A : Set (Fin n)) → H.IsIndepSet (B : Set (Fin n)) →
    H.IsIndepSet (D : Set (Fin n)) → A.card ≤ 7 → B.card ≤ 7 → D.card ≤ 7 →
    (∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) → S.card ≤ 4) →
    (∀ i ∈ R, M i ⊆ K ∧ F.IsIndepSet (M i : Set (Fin n))) →
    (∀ i ∈ R, ∀ j ∈ R, H.Adj i j → Disjoint (M i) (M j)) →
    (∀ v ∈ K, (R.filter fun i => v ∈ M i).card ≤ 3) →
    (∀ i ∈ R, (M i).card + (R.filter (H.Adj i)).card +
      (if i ∈ A then 1 else 0) + (if i ∈ B then 1 else 0) + (if i ∈ D then 1 else 0) ≤ 7) →
    (R \ (B ∪ D)).card ≤ 2 → (R \ (A ∪ D)).card ≤ 2 → (R \ (A ∪ B)).card ≤ 2 →
    (R \ (B ∪ D)).card + (R \ (A ∪ D)).card + (R \ (A ∪ B)).card = 6 →
    ∃ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) ∧
    ∃ T ⊆ R, H.IsIndepSet (T : Set (Fin n)) ∧ (∀ i ∈ T, Disjoint S (M i)) ∧
      8 ≤ S.card + T.card + (if Disjoint T A then 1 else 0) +
        (if Disjoint T B then 1 else 0) + (if Disjoint T D then 1 else 0)

section

variable {n : ℕ} {G : SimpleGraph (Fin n)}

lemma reg13 [DecidableRel G.Adj] {K : Finset (Fin n)} (ht : G.CliqueFree 3) (hk : K.card = 13)
    (cap : (∀ T ⊆ K, G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 4)) {v : Fin n} (hv : v ∈ K) :
    (K.filter (G.Adj v)).card = 4 := by
  obtain ⟨h,e,c⟩ := peel G (k := 3) ht cap v hv
  have := nine G ht c
  omega

lemma disj [DecidableRel G.Adj] {K U V : Finset (Fin n)} (ht : G.CliqueFree 3) (hk : K.card = 13)
    (cap : (∀ T ⊆ K, G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 4)) (su : U ⊆ K) (iu : G.IsIndepSet (U : Set (Fin n)))
    (iv : G.IsIndepSet (V : Set (Fin n))) (h : (∀ T ⊆ (K \ (U ∪ V)), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3)) :
    Disjoint U V := by
  refine disjoint_left.mpr fun v hu hv => ?_
  have hr := reg13 ht hk cap (su hu)
  have sub : K.filter (G.Adj v) ⊆ K \ (U ∪ V) := by
    intro w hw
    obtain ⟨hw',he⟩ := mem_filter.mp hw
    refine mem_sdiff.mpr ⟨hw', fun hh => ?_⟩
    rcases mem_union.mp hh with hwu | hwv
    · exact iu hu hwu he.ne he
    exact iv hv hwv he.ne he
  have := h _ sub ((G.isIndepSet_neighborSet_of_triangleFree ht v).mono
    (fun _ hx => (mem_filter.mp hx).2))
  omega

lemma lower [DecidableRel G.Adj] {R U : Finset (Fin n)} {v : Fin n} (hr : v ∈ R)
    (hd : Disjoint R U) (iu : G.IsIndepSet (U : Set (Fin n)))
    (h : (∀ T ⊆ (R ∪ U), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3)) :
    U.card ≤ (U.filter (G.Adj v)).card + 2 := by
  let S := U.filter fun x => ¬ G.Adj v x
  have sub : insert v S ⊆ R ∪ U := insert_subset_iff.mpr
    ⟨mem_union_left _ hr, (filter_subset _ _).trans subset_union_right⟩
  have iv : v ∉ S := fun hv => disjoint_left.mp hd hr (mem_filter.mp hv).1
  have hi : G.IsIndepSet (insert v S : Finset (Fin n)) := by
    intro x hx y hy hn
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · exact (hn rfl).elim
    · exact (mem_filter.mp hy).2
    · exact fun e => (mem_filter.mp hx).2 e.symm
    · exact iu (mem_filter.mp hx).1 (mem_filter.mp hy).1 hn
  have hh := h _ sub hi
  rw [card_insert_of_notMem iv] at hh
  have := card_filter_add_card_filter_not (s := U) (G.Adj v)
  unfold S at hh
  omega

lemma lowerR [DecidableRel G.Adj] {R : Finset (Fin n)} (ht : G.CliqueFree 3) (h : (∀ T ⊆ R, G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 2))
    {r : Fin n} (hr : r ∈ R) : R.card ≤ (R.filter (G.Adj r)).card + 3 := by
  obtain ⟨_,e,c⟩ := peel G (k := 1) ht h r hr
  by_contra! ho
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < ((R.erase r).filter fun x => ¬G.Adj r x).card by omega)
  obtain ⟨d',e',c'⟩ := peel G (k := 0) ht c a ha
  let U := (((R.erase r).filter fun x => ¬G.Adj r x).erase a).filter fun x => ¬G.Adj a x
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < U.card by dsimp only [U]; omega)
  have hh := c' {b} (singleton_subset_iff.mpr hb) (by
    intro x hx y hy hxy
    exact (hxy ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim)
  simp at hh

lemma ins {S : Finset (Fin n)} {v : Fin n}
    (hi : G.IsIndepSet (S : Set (Fin n))) (hv : ∀ w ∈ S, ¬ G.Adj v w) :
    G.IsIndepSet (insert v S : Finset (Fin n)) := by
  intro x hx y hy hn
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · exact (hn rfl).elim
  · exact hv y hy'
  · exact fun e => hv x hx' e.symm
  exact hi hx' hy' hn

lemma three [DecidableRel G.Adj] {R U : Finset (Fin n)} (ht : G.CliqueFree 3) (hR : 4 ≤ R.card)
    (hd : Disjoint R U) (iu : G.IsIndepSet (U : Set (Fin n)))
    (h : (∀ T ⊆ (R ∪ U), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3)) (he : ∀ v ∈ R, U.card = (U.filter (G.Adj v)).card + 2) :
    U.card ≤ 2 := by
  have hu := h U subset_union_right iu
  by_contra! ho
  obtain ⟨x, _⟩ := card_pos.mp (show 0 < R.card by omega)
  let : Nonempty (Fin n) := ⟨x⟩
  have hs : ∀ v ∈ R, ∃ u, U.filter (G.Adj v) = {u} := by
    intro v hv
    have := he v hv
    exact card_eq_one.mp (by omega)
  choose! f hf using hs
  have hf' (v : Fin n) (hv : v ∈ R) : f v ∈ U ∧ G.Adj v (f v) :=
    mem_filter.mp ((hf v hv).symm ▸ mem_singleton_self _)
  have avoid (v : Fin n) (hv : v ∈ R) : ∀ u ∈ U.erase (f v), ¬ G.Adj v u := by
    intro u hu h
    have hh := mem_filter.mpr ⟨(mem_erase.mp hu).2,h⟩
    rw [hf v hv] at hh
    exact (mem_erase.mp hu).1 (mem_singleton.mp hh)
  suffices hh : R.card ≤ U.card by omega
  refine card_le_card_of_injOn f (fun v hv => (hf' v hv).1) ?_
  intro a ha b hb eq
  have ha' := (hf' a ha).2
  have hb' := (hf' b hb).2
  rw [← eq] at hb'
  have nab : ¬ G.Adj a b := fun e => ht _ (is3Clique_triple_iff.mpr ⟨e,ha',hb'⟩)
  by_contra hab
  let T := U.erase (f a)
  have ib : G.IsIndepSet (insert b T : Finset (Fin n)) :=
    ins (iu.mono (coe_subset.mpr (erase_subset _ _))) (by unfold T; rw [eq]; exact avoid b hb)
  have iab : G.IsIndepSet (insert a (insert b T) : Finset (Fin n)) := by
    refine ins ib fun u hu => ?_
    rcases mem_insert.mp hu with rfl|hu
    · exact nab
    exact avoid a ha u hu
  have ss : insert a (insert b T) ⊆ R ∪ U := insert_subset_iff.mpr
    ⟨mem_union_left _ ha, insert_subset_iff.mpr
      ⟨mem_union_left _ hb,(erase_subset _ _).trans subset_union_right⟩⟩
  have hh := h _ ss iab
  have na : a ∉ T := fun h => disjoint_left.mp hd ha (mem_erase.mp h).2
  have nb : b ∉ T := fun h => disjoint_left.mp hd hb (mem_erase.mp h).2
  rw [card_insert_of_notMem (by simp [hab,na]), card_insert_of_notMem nb] at hh
  unfold T at hh
  rw [card_erase_of_mem (hf' a ha).1] at hh
  omega

lemma capjoin {R U V : Finset (Fin n)} (hd : Disjoint R V) (hu : Disjoint U V)
    {K : Finset (Fin n)} (hr : R ⊆ K) (hs : U ⊆ K) (h : (∀ T ⊆ (K \ V), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3)) :
    (∀ T ⊆ (R ∪ U), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3) := by
  intro T st hi
  refine h T (fun x hx => mem_sdiff.mpr ⟨union_subset hr hs (st hx), ?_⟩) hi
  exact disjoint_left.mp (disjoint_union_left.mpr ⟨hd,hu⟩) (st hx)

lemma no_three [DecidableRel G.Adj] {K U V W : Finset (Fin n)} (ht : G.CliqueFree 3) (hk : K.card = 13)
    (cap : (∀ T ⊆ K, G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 4)) (su : U ⊆ K) (sv : V ⊆ K) (sw : W ⊆ K)
    (iu : G.IsIndepSet (U : Set (Fin n))) (iv : G.IsIndepSet (V : Set (Fin n)))
    (iw : G.IsIndepSet (W : Set (Fin n)))
    (huv : (∀ T ⊆ (K \ (U ∪ V)), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3))
    (huw : (∀ T ⊆ (K \ (U ∪ W)), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3))
    (hvw : (∀ T ⊆ (K \ (V ∪ W)), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3))
    (hall : (∀ T ⊆ (K \ (U ∪ V ∪ W)), G.IsIndepSet (T : Set (Fin n)) → T.card ≤ 2)) : False := by
  let R := K \ (U ∪ V ∪ W)
  have sr : R ⊆ K := sdiff_subset
  have duv := disj ht hk cap su iu iv huv
  have duw := disj ht hk cap su iu iw huw
  have dvw := disj ht hk cap sv iv iw hvw
  have dr : Disjoint R (U ∪ V ∪ W) := sdiff_disjoint
  obtain ⟨druv,drw⟩ := disjoint_union_right.mp dr
  obtain ⟨dru,drv⟩ := disjoint_union_right.mp druv
  have cu := capjoin (disjoint_union_right.mpr ⟨drv,drw⟩)
    (disjoint_union_right.mpr ⟨duv,duw⟩) sr su hvw
  have cv := capjoin (disjoint_union_right.mpr ⟨dru,drw⟩)
    (disjoint_union_right.mpr ⟨duv.symm,dvw⟩) sr sv huw
  have cw := capjoin druv (disjoint_union_right.mpr ⟨duw.symm,dvw.symm⟩) sr sw huv
  have duvw := disjoint_union_left.mpr ⟨duw,dvw⟩
  have eq : U ∪ V ∪ W ∪ R = K := union_sdiff_of_subset (union_subset (union_subset su sv) sw)
  have tot := congrArg Finset.card eq
  rw [card_union_of_disjoint dr.symm, card_union_of_disjoint duvw,card_union_of_disjoint duv] at tot
  have hr : 4 ≤ R.card := by
    have := cu U subset_union_right iu
    have := cv V subset_union_right iv
    have := cw W subset_union_right iw
    omega
  have all (v : Fin n) (hv : v ∈ R) :
      U.card = (U.filter (G.Adj v)).card + 2 ∧
      V.card = (V.filter (G.Adj v)).card + 2 ∧
      W.card = (W.filter (G.Adj v)).card + 2 := by
    have h := reg13 ht hk cap (sr hv)
    rw [← eq,filter_union,card_union_of_disjoint (disjoint_filter_filter dr.symm),
      filter_union,card_union_of_disjoint (disjoint_filter_filter duvw),
      filter_union,card_union_of_disjoint (disjoint_filter_filter duv)] at h
    have := lower hv dru iu cu
    have := lower hv drv iv cv
    have := lower hv drw iw cw
    have := lowerR (R := R) ht hall hv
    omega
  have := three ht hr dru iu cu (fun v hv => (all v hv).1)
  have := three ht hr drv iv cv (fun v hv => (all v hv).2.1)
  have := three ht hr drw iw cw (fun v hv => (all v hv).2.2)
  have hr5 : R.card ≤ 5 := six G ht hall
  omega

end

section

variable {n : ℕ} {F H : SimpleGraph (Fin n)} {K R A B D : Finset (Fin n)}
  {M : Fin n → Finset (Fin n)}

lemma singles [DecidableRel F.Adj] (hF : F.CliqueFree 3) (hk : K.card = 13)
    (hc : (∀ T ⊆ K, F.IsIndepSet (T : Set (Fin n)) → T.card ≤ 4)) (hm : ∀ i ∈ R, M i ⊆ K ∧ F.IsIndepSet (M i : Set (Fin n)))
    {P : Finset (Fin n)} (hp : P ⊆ R)
    (small : ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) →
      ∀ T ⊆ P, (∀ i ∈ T, Disjoint S (M i)) → S.card + T.card ≤ 5) : P.card ≤ 2 := by
  by_contra! big
  obtain ⟨T,st,h3⟩ := exists_subset_card_eq (show 3 ≤ P.card by omega)
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := card_eq_three.mp h3
  have hi : i ∈ P := st (by simp)
  have hj : j ∈ P := st (by simp)
  have hl : k ∈ P := st (by simp)
  have pair (a b : Fin n) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b) :
      (∀ T ⊆ (K \ (M a ∪ M b)), F.IsIndepSet (T : Set (Fin n)) → T.card ≤ 3) := by
    intro S hs ind
    have dd : Disjoint S (M a ∪ M b) := sdiff_disjoint.mono_left hs
    obtain ⟨da,db⟩ := disjoint_union_right.mp dd
    have h := small S (hs.trans sdiff_subset) ind {a,b}
      (insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩) (by simp [da,db])
    rw [card_pair ne] at h
    omega
  refine no_three hF hk hc (hm i (hp hi)).1 (hm j (hp hj)).1 (hm k (hp hl)).1
    (hm i (hp hi)).2 (hm j (hp hj)).2 (hm k (hp hl)).2
    (pair i j hi hj hij) (pair i k hi hl hik) (pair j k hj hl hjk) ?_
  intro S hs ind
  have dd : Disjoint S (M i ∪ M j ∪ M k) := sdiff_disjoint.mono_left hs
  rw [disjoint_union_right,disjoint_union_right] at dd
  have h := small S (hs.trans sdiff_subset) ind _ st (by simp [dd.1.1,dd.1.2,dd.2])
  omega

lemma multiple (hr : R.card = 12) (ha : H.IsIndepSet (A : Set (Fin n)))
    (hb : H.IsIndepSet (B : Set (Fin n))) (hd : H.IsIndepSet (D : Set (Fin n)))
    (h :
      ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) →
        ∀ T ⊆ R, H.IsIndepSet (T : Set (Fin n)) → (∀ i ∈ T, Disjoint S (M i)) →
          S.card + T.card + (if Disjoint T A then 1 else 0) +
            (if Disjoint T B then 1 else 0) + (if Disjoint T D then 1 else 0) ≤ 7) :
    5 ≤ (R \ (B ∪ D)).card + (R \ (A ∪ D)).card + (R \ (A ∪ B)).card := by
  let U := R \ (B ∪ D)
  let V := R \ (A ∪ D)
  let W := R \ (A ∪ B)
  let T := R \ (U ∪ V ∪ W)
  have mem {x : Fin n} (hx : x ∈ T) :
      (x ∈ B ∨ x ∈ D) ∧ (x ∈ A ∨ x ∈ D) ∧ (x ∈ A ∨ x ∈ B) := by
    simp only [T,U,V,W,mem_sdiff,mem_union] at hx
    tauto
  have hind : H.IsIndepSet (T : Set (Fin n)) := by
    intro x hx y hy ne
    have both : (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) ∨ (x ∈ D ∧ y ∈ D) := by
      have := mem hx
      have := mem hy
      tauto
    rcases both with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact ha a b ne
    · exact hb a b ne
    exact hd a b ne
  have t := h ∅ (empty_subset _) (by simp [SimpleGraph.IsIndepSet]) T sdiff_subset hind
    (fun _ _ => by simp)
  have tl : T.card ≤ 7 := by omega
  have lo : R.card - (U ∪ V ∪ W).card ≤ T.card := le_card_sdiff _ _
  have := card_union_le U V
  have := card_union_le (U ∪ V) W
  change 5 ≤ U.card + V.card + W.card
  omega

lemma core_degree [DecidableRel F.Adj] (ht : F.CliqueFree 3)
    (hk : K.card = 13) (cap : (∀ T ⊆ K, F.IsIndepSet (T : Set (Fin n)) → T.card ≤ 4))
    (hm : ∀ i ∈ R, M i ⊆ K ∧ F.IsIndepSet (M i : Set (Fin n)))
    (he : ∀ i ∈ R, ∀ j ∈ R, H.Adj i j → Disjoint (M i) (M j))
    (h :
      ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) →
        ∀ T ⊆ R, H.IsIndepSet (T : Set (Fin n)) → (∀ i ∈ T, Disjoint S (M i)) →
          S.card + T.card + (if Disjoint T A then 1 else 0) +
            (if Disjoint T B then 1 else 0) + (if Disjoint T D then 1 else 0) ≤ 7) (v : Fin n) (hv : v ∈ K) :
    (R.filter fun i => v ∈ M i).card ≤ 3 := by
  let T := R.filter fun i => v ∈ M i
  let S := K.filter (F.Adj v)
  have reg : S.card = 4 := by
    obtain ⟨u,e,c⟩ := OMA.R_Erdos151_erdos_151_R3_H4_R2_H2_R1.peel F (k := 3) ht cap v hv
    have := OMA.R_Erdos151_erdos_151_R3_H4_R2_H2_R1.nine F ht c
    unfold S
    omega
  have it : H.IsIndepSet (T : Set (Fin n)) := by
    intro i hi j hj _ hij
    obtain ⟨hi',hvi⟩ := mem_filter.mp hi
    obtain ⟨hj',hvj⟩ := mem_filter.mp hj
    exact disjoint_left.mp (he i hi' j hj' hij) hvi hvj
  have dd : ∀ i ∈ T, Disjoint S (M i) := by
    intro i hi
    obtain ⟨hi',hvi⟩ := mem_filter.mp hi
    refine disjoint_left.mpr fun w hw hwi => ?_
    have adj := (mem_filter.mp hw).2
    exact (hm i hi').2 hvi hwi adj.ne adj
  have hb := h S (filter_subset _ _) ((F.isIndepSet_neighborSet_of_triangleFree ht v).mono
    (fun _ hw => (mem_filter.mp hw).2)) T (filter_subset _ _) it dd
  change T.card ≤ 3
  omega

lemma row_degree [DecidableRel H.Adj] (ht : H.CliqueFree 3)
    (ha : H.IsIndepSet (A : Set (Fin n))) (hb : H.IsIndepSet (B : Set (Fin n)))
    (hd : H.IsIndepSet (D : Set (Fin n)))
    (hm : ∀ i ∈ R, M i ⊆ K ∧ F.IsIndepSet (M i : Set (Fin n)))
    (he : ∀ i ∈ R, ∀ j ∈ R, H.Adj i j → Disjoint (M i) (M j))
    (h :
      ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) →
        ∀ T ⊆ R, H.IsIndepSet (T : Set (Fin n)) → (∀ i ∈ T, Disjoint S (M i)) →
          S.card + T.card + (if Disjoint T A then 1 else 0) +
            (if Disjoint T B then 1 else 0) + (if Disjoint T D then 1 else 0) ≤ 7) (i : Fin n) (hi : i ∈ R) :
    (M i).card + (R.filter (H.Adj i)).card + (if i ∈ A then 1 else 0) +
      (if i ∈ B then 1 else 0) + (if i ∈ D then 1 else 0) ≤ 7 := by
  let T := R.filter (H.Adj i)
  have it : H.IsIndepSet (T : Set (Fin n)) :=
    (H.isIndepSet_neighborSet_of_triangleFree ht i).mono (fun _ hw => (mem_filter.mp hw).2)
  have b := h (M i) (hm _ hi).1 (hm _ hi).2 T (filter_subset _ _) it fun j hj =>
    he i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  have cmp (U : Finset (Fin n)) (hu : H.IsIndepSet (U : Set (Fin n))) :
      (if i ∈ U then 1 else 0) ≤ (if Disjoint T U then 1 else 0) := by
    by_cases e : i ∈ U
    · have d : Disjoint T U := disjoint_left.mpr fun j hj h' =>
        hu e h' (mem_filter.mp hj).2.ne (mem_filter.mp hj).2
      simp [e,d]
    simp [e]
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) (cmp A ha))
    (cmp B hb)) (cmp D hd)).trans b

lemma eliminate [DecidableRel F.Adj] [DecidableRel H.Adj] (h1 : H1) (h2 : H2)
    (ht : F.CliqueFree 3) (ht' : H.CliqueFree 3) (hk : K.card = 13) (hr : R.card = 12)
    (dr : Disjoint K R) (un : A ∪ B ∪ D = R)
    (ha : H.IsIndepSet (A : Set (Fin n))) (hb : H.IsIndepSet (B : Set (Fin n)))
    (hd : H.IsIndepSet (D : Set (Fin n))) (cap : (∀ T ⊆ K, F.IsIndepSet (T : Set (Fin n)) → T.card ≤ 4))
    (hm : ∀ i ∈ R, M i ⊆ K ∧ F.IsIndepSet (M i : Set (Fin n)))
    (he : ∀ i ∈ R, ∀ j ∈ R, H.Adj i j → Disjoint (M i) (M j))
    (h :
      ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) →
        ∀ T ⊆ R, H.IsIndepSet (T : Set (Fin n)) → (∀ i ∈ T, Disjoint S (M i)) →
          S.card + T.card + (if Disjoint T A then 1 else 0) +
            (if Disjoint T B then 1 else 0) + (if Disjoint T D then 1 else 0) ≤ 7) : False := by
  have tiny (U : Finset (Fin n)) (su : U ⊆ R) (iu : H.IsIndepSet (U : Set (Fin n))) :
      U.card ≤ 7 := by
    have := h ∅ (empty_subset _) (by simp [SimpleGraph.IsIndepSet]) U su iu (by simp)
    omega
  have a := tiny A (by rw [← un]; exact subset_union_left.trans subset_union_left) ha
  have b := tiny B (by rw [← un]; exact subset_union_right.trans subset_union_left) hb
  have d := tiny D (by rw [← un]; exact subset_union_right) hd
  have sa : (R \ (B ∪ D)).card ≤ 2 := by
    refine singles ht hk cap hm sdiff_subset fun S hs is' T hT dd => ?_
    have st : T ⊆ R := hT.trans sdiff_subset
    obtain ⟨db,dd'⟩ := disjoint_union_right.mp (sdiff_disjoint.mono_left hT)
    have sub : T ⊆ A := by
      intro i hi
      have ei := st hi
      rw [← un,mem_union,mem_union] at ei
      exact ei.elim (fun e => e.resolve_right (disjoint_left.mp db hi))
        (fun e => (disjoint_left.mp dd' hi e).elim)
    have := h S hs is' T st (ha.mono (coe_subset.mpr sub)) dd
    rw [if_pos db,if_pos dd'] at this
    omega
  have sb : (R \ (A ∪ D)).card ≤ 2 := by
    refine singles ht hk cap hm sdiff_subset fun S hs is' T hT dd => ?_
    have st : T ⊆ R := hT.trans sdiff_subset
    obtain ⟨da,dd'⟩ := disjoint_union_right.mp (sdiff_disjoint.mono_left hT)
    have sub : T ⊆ B := by
      intro i hi
      have ei := st hi
      rw [← un,mem_union,mem_union] at ei
      exact ei.elim (fun e => e.resolve_left (disjoint_left.mp da hi))
        (fun e => (disjoint_left.mp dd' hi e).elim)
    have := h S hs is' T st (hb.mono (coe_subset.mpr sub)) dd
    rw [if_pos da,if_pos dd'] at this
    omega
  have sd : (R \ (A ∪ B)).card ≤ 2 := by
    refine singles ht hk cap hm sdiff_subset fun S hs is' T hT dd => ?_
    have st : T ⊆ R := hT.trans sdiff_subset
    obtain ⟨da,db⟩ := disjoint_union_right.mp (sdiff_disjoint.mono_left hT)
    have sub : T ⊆ D := by
      intro i hi
      have ei := st hi
      rw [← un,mem_union,mem_union] at ei
      exact ei.resolve_left fun e => e.elim (disjoint_left.mp da hi) (disjoint_left.mp db hi)
    have := h S hs is' T st (hd.mono (coe_subset.mpr sub)) dd
    rw [if_pos da,if_pos db] at this
    omega
  have five := multiple hr ha hb hd h
  by_cases eq : (R \ (B ∪ D)).card + (R \ (A ∪ D)).card + (R \ (A ∪ B)).card = 5
  · obtain ⟨S,hs,is',T,hT,it,dd,big⟩ := h1 F H K R A B D M ht ht' hk hr dr un ha hb hd
      a b d cap hm he (core_degree ht hk cap hm he h) (row_degree ht' ha hb hd hm he h)
      sa sb sd eq
    have := h S hs is' T hT it dd
    omega
  · obtain ⟨S,hs,is',T,hT,it,dd,big⟩ := h2 F H K R A B D M ht ht' hk hr dr un ha hb hd
      a b d cap hm he (core_degree ht hk cap hm he h) (row_degree ht' ha hb hd hm he h)
      sa sb sd (by omega)
    have := h S hs is' T hT it dd
    omega

end

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3_H4_R2_H2_R1.H4 := by
  intro h1 h2 n F _ C A B z M ht _low tot _a _b apart cap hz _min hK hm _deg
  let Y := C.filter (F.Adj z)
  let K := (C.erase z).filter fun i => ¬ F.Adj z i
  change K.card = 13 ∧ (∀ T ⊆ K, F.IsIndepSet (T : Set (Fin n)) → T.card ≤ 4) at hK
  have hy (i : Fin n) (hi : i ∈ Y) : i ∈ C ∧ F.Adj z i := mem_filter.mp hi
  have hk (i : Fin n) (hi : i ∈ K) : i ∈ C ∧ i ≠ z ∧ ¬ F.Adj z i := by
    obtain ⟨h,h'⟩ := mem_filter.mp hi
    obtain ⟨ne,u⟩ := mem_erase.mp h
    exact ⟨u,ne,h'⟩
  have sep : Disjoint Y (A ∪ B) := apart.mono_left (filter_subset _ _)
  have kr : Disjoint K (A ∪ B ∪ Y) := disjoint_union_right.mpr
    ⟨apart.mono_left (fun i hi => (hk i hi).1),disjoint_left.mpr fun i hi hy' =>
      (hk i hi).2.2 (hy i hy').2⟩
  have hr : (A ∪ B ∪ Y).card = 12 := by
    have eq := (peel F (k := 4) ht cap z hz).2.1
    change K.card + Y.card + 1 = C.card at eq
    rw [card_union_of_disjoint sep.symm]
    have := hK.1
    omega
  let rows : SimpleGraph (Fin n) := {
    Adj i j := i ≠ j ∧
      ((i ∈ A ∪ B ∧ j ∈ A ∪ B ∧ ¬(i ∈ A ∧ j ∈ A) ∧ ¬(i ∈ B ∧ j ∈ B) ∧ Disjoint (M i) (M j)) ∨
        (i ∈ Y ∧ j ∈ A ∪ B ∧ i ∈ M j) ∨ (j ∈ Y ∧ i ∈ A ∪ B ∧ j ∈ M i))
    symm := by
      constructor
      rintro i j ⟨ne,h|h|h⟩
      · exact ⟨ne.symm,Or.inl ⟨h.2.1,h.1,fun hh => h.2.2.1 hh.symm,
          fun hh => h.2.2.2.1 hh.symm,h.2.2.2.2.symm⟩⟩
      · exact ⟨ne.symm,Or.inr (Or.inr h)⟩
      exact ⟨ne.symm,Or.inr (Or.inl h)⟩
    loopless := by
      constructor
      exact fun _ h => h.1 rfl
  }
  let third := Y ∪ ((A ∪ B).filter fun i => z ∈ M i)
  let block (i : Fin n) := if i ∈ Y then K.filter (F.Adj i) else M i ∩ K
  have edgeY (sep : Disjoint Y (A ∪ B)) {i j : Fin n}
      (h : rows.Adj i j) (hi : i ∈ Y) : j ∈ A ∪ B ∧ i ∈ M j := by
    rcases h.2 with p|p|p
    · exact (disjoint_left.mp sep hi p.1).elim
    · exact p.2
    exact (disjoint_left.mp sep hi p.2.1).elim

  have edgeE (sep : Disjoint Y (A ∪ B)) {i j : Fin n}
      (h : rows.Adj i j) (hi : i ∈ A ∪ B) (hj : j ∈ A ∪ B) :
      ¬(i ∈ A ∧ j ∈ A) ∧ ¬(i ∈ B ∧ j ∈ B) ∧ Disjoint (M i) (M j) := by
    rcases h.2 with p|p|p
    · exact p.2.2
    · exact (disjoint_left.mp sep p.1 hi).elim
    exact (disjoint_left.mp sep p.1 hj).elim

  have rows_tri (sep : Disjoint Y (A ∪ B)) :
      rows.CliqueFree 3 := by
    intro t ht
    obtain ⟨x,y,w,hxy,hxw,hyw,_⟩ := is3Clique_iff.mp ht
    have notY (u i j : Fin n) (h : rows.Adj u i)
        (h' : rows.Adj u j) (e : rows.Adj i j) : u ∉ Y := by
      intro hu
      obtain ⟨hi,hi'⟩ := edgeY sep h hu
      obtain ⟨hj,hj'⟩ := edgeY sep h' hu
      exact disjoint_left.mp (edgeE sep e hi hj).2.2 hi' hj'
    have nx := notY x y w hxy hxw hyw
    have ny := notY y x w hxy.symm hyw hxw
    have nw := notY w x y hxw.symm hyw.symm hxy
    have both {i j : Fin n} (hi : i ∉ Y) (hj : j ∉ Y)
        (e : rows.Adj i j) : i ∈ A ∪ B ∧ j ∈ A ∪ B := by
      rcases e.2 with p|p|p
      · exact ⟨p.1,p.2.1⟩
      · exact (hi p.1).elim
      exact (hj p.1).elim
    obtain ⟨hx,hy⟩ := both nx ny hxy
    have hw := (both nx nw hxw).2
    have p := edgeE sep hxy hx hy
    have q := edgeE sep hxw hx hw
    have r := edgeE sep hyw hy hw
    rcases mem_union.mp hx with a|a
    · have b := (mem_union.mp hy).resolve_left fun b => p.1 ⟨a,b⟩
      have c := (mem_union.mp hw).resolve_left fun c => q.1 ⟨a,c⟩
      exact r.2.1 ⟨b,c⟩
    have b := (mem_union.mp hy).resolve_right fun b => p.2.1 ⟨a,b⟩
    have c := (mem_union.mp hw).resolve_right fun c => q.2.1 ⟨a,c⟩
    exact r.1 ⟨b,c⟩

  have row_labels (sep : Disjoint Y (A ∪ B))
      (adj : ∀ i ∈ Y, F.Adj z i)
      (hm : ∀ i ∈ A ∪ B, M i ⊆ C ∧ F.IsIndepSet (M i : Set (Fin n))) :
      rows.IsIndepSet (A : Set (Fin n)) ∧
      rows.IsIndepSet (B : Set (Fin n)) ∧
      rows.IsIndepSet (third : Set (Fin n)) := by
    refine ⟨fun i hi j hj _ e => (edgeE sep e (mem_union_left _ hi)
      (mem_union_left _ hj)).1 ⟨hi,hj⟩,fun i hi j hj _ e => (edgeE sep e
      (mem_union_right _ hi) (mem_union_right _ hj)).2.1 ⟨hi,hj⟩,?_⟩
    intro i hi j hj _ e
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact disjoint_left.mp sep hj (edgeY sep e hi).1
    · obtain ⟨uj,zi⟩ := mem_filter.mp hj
      exact (hm j uj).2 zi (edgeY sep e hi).2 (adj i hi).ne (adj i hi)
    · obtain ⟨ui,zj⟩ := mem_filter.mp hi
      exact (hm i ui).2 zj (edgeY sep e.symm hj).2 (adj j hj).ne (adj j hj)
    obtain ⟨ui,zi⟩ := mem_filter.mp hi
    obtain ⟨uj,zj⟩ := mem_filter.mp hj
    exact disjoint_left.mp (edgeE sep e ui uj).2.2 zi zj

  have blocks (ht : F.CliqueFree 3)
      (hm : ∀ i ∈ A ∪ B, M i ⊆ C ∧ F.IsIndepSet (M i : Set (Fin n))) :
      ∀ i ∈ A ∪ B ∪ Y, block i ⊆ K ∧ F.IsIndepSet (block i : Set (Fin n)) := by
    intro i hi
    by_cases e : i ∈ Y
    · simp only [block,if_pos e]
      exact ⟨filter_subset _ _,(F.isIndepSet_neighborSet_of_triangleFree ht i).mono
        (fun _ hx => (mem_filter.mp hx).2)⟩
    simp only [block,if_neg e]
    exact ⟨inter_subset_right,(hm _ ((mem_union.mp hi).resolve_right e)).2.mono
      (coe_subset.mpr inter_subset_left)⟩

  have blocks_edge (sep : Disjoint Y (A ∪ B))
      (hm : ∀ i ∈ A ∪ B, M i ⊆ C ∧ F.IsIndepSet (M i : Set (Fin n)))
      {i j : Fin n} (e : rows.Adj i j) :
      Disjoint (block i) (block j) := by
    have both {x y : Fin n} (h : rows.Adj x y) (hx : x ∈ Y) :
        Disjoint (block x) (block y) := by
      obtain ⟨hy,hm'⟩ := edgeY sep h hx
      simp only [block,if_pos hx,if_neg (disjoint_right.mp sep hy)]
      exact disjoint_left.mpr fun _ hu hu' => (hm _ hy).2 hm' (mem_inter.mp hu').1
        (mem_filter.mp hu).2.ne (mem_filter.mp hu).2
    by_cases hi : i ∈ Y
    · exact both e hi
    by_cases hj : j ∈ Y
    · exact (both e.symm hj).symm
    simp only [block,if_neg hi,if_neg hj]
    rcases e.2 with p|p|p
    · exact p.2.2.2.2.mono inter_subset_left inter_subset_left
    · exact (hi p.1).elim
    exact (hj p.1).elim

  have reform
      (ht : F.CliqueFree 3) (h :
        ∀ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) →
          ∀ T ⊆ A ∪ B, (∀ i ∈ T, Disjoint S (M i)) →
            (∀ i ∈ T, ∀ j ∈ T, (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ ¬ Disjoint (M i) (M j)) →
            S.card + T.card + (if Disjoint T A then 1 else 0) + (if Disjoint T B then 1 else 0) ≤ 7)
      (hz : z ∈ C) (sep : Disjoint Y (A ∪ B))
      (hy : ∀ i ∈ Y, i ∈ C ∧ F.Adj z i)
      (hk : ∀ i ∈ K, i ∈ C ∧ i ≠ z ∧ ¬ F.Adj z i) :
      ∀ S ⊆ K, F.IsIndepSet (S : Set (Fin n)) →
        ∀ T ⊆ A ∪ B ∪ Y, rows.IsIndepSet (T : Set (Fin n)) → (∀ i ∈ T, Disjoint S (block i)) →
          S.card + T.card + (if Disjoint T A then 1 else 0) +
            (if Disjoint T B then 1 else 0) + (if Disjoint T third then 1 else 0) ≤ 7 := by
    intro S hs is' T hT it dd
    let U := T ∩ (A ∪ B)
    let V := T ∩ Y
    have ut : U ⊆ T := inter_subset_left
    have ue : U ⊆ A ∪ B := inter_subset_right
    have vt : V ⊆ T := inter_subset_left
    have vy : V ⊆ Y := inter_subset_right
    have tv : T = U ∪ V := by
      ext i
      simp only [U,V,mem_union,mem_inter]
      exact ⟨fun p => (mem_union.mp (hT p)).elim (fun e => Or.inl ⟨p,mem_union.mp e⟩)
        (fun e => Or.inr ⟨p,e⟩),fun p => p.elim And.left And.left⟩
    have ct : T.card = U.card + V.card := by
      rw [tv,card_union_of_disjoint (sep.symm.mono ue vy)]
    have ds : Disjoint S V := disjoint_left.mpr fun i si vi =>
      (hk i (hs si)).2.2 (hy i (vy vi)).2
    have sub : S ∪ V ⊆ C := union_subset
      (fun i hi => (hk i (hs hi)).1) (fun i hi => (hy i (vy hi)).1)
    have noEdge (v : Fin n) (hv : v ∈ V) (i : Fin n) (hi : i ∈ S) : ¬ F.Adj v i := by
      have blockv := dd v (vt hv)
      simp only [block,if_pos (vy hv)] at blockv
      exact fun e => disjoint_left.mp blockv hi (mem_filter.mpr ⟨hs hi,e⟩)
    have ind : F.IsIndepSet (S ∪ V : Finset (Fin n)) := by
      intro i hi j hj ne
      rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
      · exact is' hi hj ne
      · exact fun e => noEdge j hj i hi e.symm
      · exact noEdge i hi j hj
      exact F.isIndepSet_neighborSet_of_triangleFree ht z (hy i (vy hi)).2 (hy j (vy hj)).2 ne
    have avoid : ∀ i ∈ U, Disjoint (S ∪ V) (M i) := by
      intro i hi
      have blocki := dd i (ut hi)
      simp only [block,if_neg (disjoint_right.mp sep (ue hi))] at blocki
      refine disjoint_left.mpr fun j hj hji => ?_
      rcases mem_union.mp hj with sj|vj
      · exact disjoint_left.mp blocki sj (mem_inter.mpr ⟨hji,hs sj⟩)
      have ne := disjoint_iff_ne.mp sep _ (vy vj) _ (ue hi)
      exact it (vt vj) (ut hi) ne ⟨ne,Or.inr (Or.inl ⟨vy vj,ue hi,hji⟩)⟩
    have mix : ∀ i ∈ U, ∀ j ∈ U, (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ ¬ Disjoint (M i) (M j) := by
      intro i hi j hj
      by_cases ha : i ∈ A ∧ j ∈ A
      · exact Or.inl ha
      by_cases hb : i ∈ B ∧ j ∈ B
      · exact Or.inr (Or.inl hb)
      have ne : i ≠ j := by
        rintro rfl
        exact (mem_union.mp (ue hi)).elim (fun a => ha ⟨a,a⟩) (fun b => hb ⟨b,b⟩)
      exact Or.inr (Or.inr (fun d => it (ut hi) (ut hj) ne
        ⟨ne,Or.inl ⟨ue hi,ue hj,ha,hb,d⟩⟩))
    have cmp (L : Finset (Fin n)) :
        (if Disjoint T L then 1 else 0) ≤ (if Disjoint U L then 1 else 0) := by
      by_cases q : Disjoint T L
      · simp [q,q.mono_left ut]
      simp [q]
    have := cmp A
    have := cmp B
    have ct' := card_union_of_disjoint ds
    by_cases free : Disjoint T (third)
    · have xv (i : Fin n) (hi : i ∈ V) : False :=
        disjoint_left.mp free (vt hi) (mem_union_left _ (vy hi))
      have nz : z ∉ S ∪ V := by
        intro hz'
        exact (mem_union.mp hz').elim (fun p => (hk z (hs p)).2.1 rfl) (xv z)
      have iz : F.IsIndepSet (insert z (S ∪ V) : Finset (Fin n)) := by
        have cz (i : Fin n) (hi : i ∈ S ∪ V) : ¬ F.Adj z i :=
          (mem_union.mp hi).elim (fun p => (hk i (hs p)).2.2) (fun p => (xv i p).elim)
        intro i hi j hj ne
        rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
        · exact (ne rfl).elim
        · exact cz _ hj'
        · exact fun e => cz _ hi' e.symm
        exact ind hi' hj' ne
      have az : ∀ i ∈ U, Disjoint (insert z (S ∪ V)) (M i) := by
        intro i hi
        exact disjoint_insert_left.mpr ⟨fun zi => disjoint_left.mp free (ut hi)
          (mem_union_right _ (mem_filter.mpr ⟨ue hi,zi⟩)),avoid i hi⟩
      have b := h _ (insert_subset_iff.mpr ⟨hz,sub⟩) iz U ue az mix
      rw [card_insert_of_notMem nz] at b
      rw [if_pos free]
      omega
    have := h _ sub ind U ue avoid mix
    rw [if_neg free]
    omega

  have un : A ∪ B ∪ third = A ∪ B ∪ Y := by
    ext x
    simp only [third,mem_union,mem_filter]
    tauto
  obtain ⟨ia,ib,id'⟩ := row_labels sep (fun i hi => (hy i hi).2) hm
  by_contra bad
  have old :
        ∀ S ⊆ C, F.IsIndepSet (S : Set (Fin n)) →
          ∀ T ⊆ A ∪ B, (∀ i ∈ T, Disjoint S (M i)) →
            (∀ i ∈ T, ∀ j ∈ T, (i ∈ A ∧ j ∈ A) ∨ (i ∈ B ∧ j ∈ B) ∨ ¬ Disjoint (M i) (M j)) →
            S.card + T.card + (if Disjoint T A then 1 else 0) + (if Disjoint T B then 1 else 0) ≤ 7 := by
    intro S hs is' T hT dd mix
    by_contra! big
    exact bad ⟨S,hs,is',T,hT,dd,mix,big⟩
  exact eliminate h1 h2 ht (rows_tri sep) hK.1 hr kr un ia ib id' hK.2
    (blocks ht hm) (fun _ _ _ _ e => blocks_edge sep hm e) (reform ht old hz sep hy hk)

end OMA.R_Erdos151_erdos_151_R3_H4_R2_H2_R1_H4_R1
