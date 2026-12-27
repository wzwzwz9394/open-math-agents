import OMAReductions.R_oeis_a371823_R2

-- Old-row bounds for the two near-end candidates in oeis-a371823.R2.H3.
-- qtyan0721 with OpenAI Codex. Based on R1 by @bdharris26 and R2 by
-- @qtyan0721, with adaptations from our prior endpoint and rank lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/205871 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373851 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/cfbf6d38840526c465e7 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/11ef8a7e71fa7658d2e0 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/b1620b0e87690f55abd4 (via LTS Wiki)

namespace OMA.R_oeis_a371823_R2_H3_R1
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2 Finset

/-- The loss on moving the old maximum from the optimal arrangement
to second place covers the types that can either use or skip z. -/
def H1 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
    ∀ m : ℕ, 32 ≤ m → ∀ (z : ℕ) (r : List ℕ),
    ((row m).IsRotated (z::(r ++ [m])) ∨ (row m).IsRotated (z::(r ++ [m])).reverse) →
    patternDensity (z::m::r) +
      (r.sublists.toFinset.image F ∩ r.sublists.toFinset.image (fun s => F (z::s))).card ≤
      patternDensity (row m)

/-- A rotation, in either orientation, pays for the two terminal
scores with its first-maximum types deducted. Only old labels occur. -/
def H2 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
    ∀ m : ℕ, 32 ≤ m → ∀ (z : ℕ) (r : List ℕ),
    ((row m).IsRotated (z::(r ++ [m])) ∨ (row m).IsRotated (z::(r ++ [m])).reverse) →
    ∃ v : List ℕ, ((row m).IsRotated v ∨ (row m).IsRotated v.reverse) ∧
    2 * patternDensity (z::(r ++ [m])) + patternDensity (row m) +
      ((v.sublists.toFinset.filter (fun s => (match s with
        | [] => false
        | a::u => u.all (fun y => decide (y < a))) = true)).image F).card <
      2 * patternDensity v + 2 * patternDensity (z::r)

theorem reverse_pattern {p q : List ℕ} (h : SamePattern p q) :
    SamePattern p.reverse q.reverse := by
  obtain ⟨hl,hp⟩ := h
  refine ⟨by simp [hl], ?_⟩
  intro i j hi hj
  simp only [List.get_eq_getElem,List.getElem_reverse]
  simp only [List.length_reverse] at hi hj
  have e := hp (p.length-1-i) (p.length-1-j) (by omega) (by omega)
  simp only [List.get_eq_getElem] at e
  simpa only [hl] using e

private theorem rev_perm {k : ℕ} {q : List ℕ} (h : IsPermOf k q) :
    IsPermOf k q.reverse :=
  ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1,
   fun x hx => h.2.2 x (List.mem_reverse.mp hx)⟩

theorem reverse_profile (p : List ℕ) (k : ℕ) :
    numPatterns k p.reverse = numPatterns k p := by
  unfold numPatterns
  refine Set.ncard_congr (fun q _ => q.reverse) ?_ ?_ ?_
  · rintro q ⟨hq,x,hx,he⟩
    exact ⟨rev_perm hq, x.reverse, by simpa using hx.reverse,reverse_pattern he⟩
  · intro a b _ _ h
    simpa using congrArg List.reverse h
  · rintro q ⟨hq,x,hx,he⟩
    exact ⟨q.reverse,⟨rev_perm hq,x.reverse,hx.reverse,reverse_pattern he⟩,
      List.reverse_reverse _⟩

theorem reverse_score (p : List ℕ) :
    patternDensity p.reverse = patternDensity p := by
  simp only [patternDensity,List.length_reverse,reverse_profile]

theorem candidate_circle {M : ℕ} {p t : List ℕ} :
    t ∈ candidates M p ↔ ∃ q, p.IsRotated q ∧ (M :: q).IsRotated t := by
  have move (i : ℕ) :
      (insertAt i M p).IsRotated (M :: (p.drop i ++ p.take i)) :=
    List.isRotated_append (l := p.take i) (l' := M :: p.drop i)
  constructor
  · intro ht
    obtain ⟨i,hi,h⟩ := from_candidate ht
    exact ⟨_, ⟨i,List.rotate_eq_drop_append_take hi⟩, (move i).symm.trans h⟩
  · rintro ⟨q,hq,h⟩
    obtain ⟨i,hi,rfl⟩ := List.isRotated_iff_mod.mp hq
    rw [List.rotate_eq_drop_append_take hi] at h
    obtain ⟨j,hj⟩ := (move i).trans h
    let w := insertAt i M p
    have hj' := Nat.mod_lt j (show 0 < w.length by simp [w,insertAt])
    refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨j % w.length,List.mem_range.mpr hj',?_⟩⟩
    rw [← List.rotate_eq_drop_append_take hj'.le,List.rotate_mod]
    exact hj

private theorem get_iff {x y : List ℕ} : SamePattern x y ↔ x.length = y.length ∧
    ∀ i j : ℕ, i < x.length → j < x.length →
      (x.getD i 0 < x.getD j 0 ↔ y.getD i 0 < y.getD j 0) := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨e,fun i j hi hj => ?_⟩
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (show i < y.length by omega),
      List.getD_eq_getElem _ _ (show j < y.length by omega)]
    exact h i j hi hj
  · rintro ⟨e,h⟩
    refine ⟨e,fun i j hi hj => ?_⟩
    have v := h i j hi hj
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ (show i < y.length by omega),
      List.getD_eq_getElem _ _ (show j < y.length by omega)] at v
    exact v

private theorem cut_get (a b : List ℕ) (M i : ℕ) :
    (a ++ M :: b).getD i 0 =
    if i = a.length then M else (a ++ b).getD ((if i < a.length then i else i-1)) 0 := by
  split
  · subst i
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.sub_self]
    rfl
  · split
    · rw [List.getD_append _ _ _ _ (by omega),List.getD_append _ _ _ _ (by omega)]
    · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by omega),
        show i-a.length = (i-1-a.length)+1 by omega,List.getD_cons_succ]

private theorem lt_off {a b : List ℕ} {M i : ℕ} (h : ∀ v ∈ a ++ b, v < M)
    (hi : i < (a ++ M :: b).length) (hne : i ≠ a.length) :
    (a ++ M :: b).getD i 0 < M := by
  rw [cut_get,if_neg hne]
  simp only [List.length_append,List.length_cons] at hi
  have h' : (if i < a.length then i else i-1) < (a ++ b).length := by
    rw [List.length_append]
    split <;> omega
  rw [List.getD_eq_getElem _ _ h']
  exact h _ (List.getElem_mem h')

theorem peak_iff {a b c d : List ℕ} {M : ℕ}
    (h : ∀ v ∈ a ++ b, v < M) (h' : ∀ v ∈ c ++ d, v < M) :
    SamePattern (a ++ M :: b) (c ++ M :: d) ↔
      SamePattern (a ++ b) (c ++ d) ∧ a.length = c.length := by
  rw [get_iff,get_iff]
  simp only [List.length_append,List.length_cons]
  constructor
  · rintro ⟨e,H⟩
    have eq : a.length = c.length := by
      by_contra hn
      have t := H c.length a.length (by omega) (by omega)
      have l := lt_off (i := c.length) h (by simp; omega) (Ne.symm hn)
      have r := lt_off (i := a.length) h' (by simp; omega) hn
      have p (x y : List ℕ) : (x ++ M :: y).getD x.length 0 = M := by simp
      rw [p a b,p c d] at t
      exact (not_lt_of_ge r.le) (t.mp l)
    refine ⟨⟨by omega,?_⟩,eq⟩
    intro i j hi hj
    let up := fun r k : ℕ => if k < r then k else k+1
    let down := fun r k : ℕ => if k < r then k else k-1
    have un (r k : ℕ) : up r k ≠ r ∧ down r (up r k) = k := by
      unfold up down
      split_ifs <;> omega
    have z := H (up a.length i) (up a.length j)
      (by unfold up; split <;> omega) (by unfold up; split <;> omega)
    have aux (u v : List ℕ) (k : ℕ) : (u ++ M :: v).getD (up u.length k) 0 =
        (u ++ v).getD k 0 := by
      rw [cut_get, if_neg (un _ _).1]
      change (u ++ v).getD (down u.length (up u.length k)) 0 = _
      rw [(un _ _).2]
    rw [aux,aux,eq,aux,aux] at z
    exact z
  · rintro ⟨⟨e,H⟩,eq⟩
    refine ⟨by omega,?_⟩
    intro i j hi hj
    have p (x y : List ℕ) : (x ++ M :: y).getD x.length 0 = M := by simp
    by_cases ix : i = a.length
    · subst i
      by_cases jx : j = a.length
      · subst j
        simp
      have l := lt_off (i := j) h (by simp; omega) jx
      have r := lt_off (i := j) h' (by simp; omega) (by omega)
      rw [p a b,eq,p c d]
      omega
    by_cases jx : j = a.length
    · subst j
      have l := lt_off (i := i) h (by simp; omega) ix
      have r := lt_off (i := i) h' (by simp; omega) (by omega)
      rw [p a b,eq,p c d]
      exact iff_of_true l r
    simp only [cut_get,← eq,if_neg ix,if_neg jx]
    apply H <;> split <;> omega

private theorem card_quot {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (d : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ d, ∀ b ∈ d, f a = f b ↔ g a = g b) :
    (d.image f).card = (d.image g).card := by
  have hrep : ∀ y ∈ d.image f, ∃ x ∈ d, f x = y := fun _ hy => mem_image.mp hy
  choose rep hr hf using hrep
  refine card_bij (fun y hy => g (rep y hy)) (fun y hy => mem_image_of_mem _ (hr y hy)) ?_ ?_
  · intro u hu v hv he
    have := (h _ (hr u hu) _ (hr v hv)).mpr he
    rwa [hf,hf] at this
  · rintro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hy := mem_image_of_mem f hx
    exact ⟨_,hy,(h _ (hr _ hy) _ hx).mp (hf _ hy)⟩


theorem drop_pair {a b : List ℕ} {x y : ℕ} (h : SamePattern (a ++ [x]) (b ++ [y])) :
    SamePattern a b := by
  obtain ⟨e,p⟩ := h
  have l : a.length = b.length := by simpa using e
  refine ⟨l,?_⟩
  intro i j hi hj
  have u := p i j (by simp;omega) (by simp;omega)
  have hi' : i < b.length := by omega
  have hj' : j < b.length := by omega
  simpa only [List.get_eq_getElem,List.getElem_append_left hi,List.getElem_append_left hj,
    List.getElem_append_left hi',List.getElem_append_left hj'] using u

private theorem last_case {s r : List ℕ} {m : ℕ} (h : s.Sublist (r ++ [m])) :
    s.Sublist r ∨ ∃ w, w.Sublist r ∧ s = w ++ [m] := by
  obtain ⟨w,t,rfl,hw,ht⟩ := List.sublist_append_iff.mp h
  rcases List.sublist_singleton.mp ht with rfl | rfl
  · exact Or.inl (by simpa using hw)
  · exact Or.inr ⟨w,hw,rfl⟩

private theorem raise_iff {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y) {a b : List ℕ} {m : ℕ}
    (ha : ∀ x ∈ a, x < m) (hb : ∀ x ∈ b, x < m) :
    F (a ++ [m]) = F (b ++ [m]) ↔ F a = F b := by
  rw [hf,hf]
  have h := peak_iff (a:=a) (b:=[]) (c:=b) (d:=[]) (M:=m)
    (by simpa using ha) (by simpa using hb)
  simp only [List.append_nil] at h
  rw [h]
  exact ⟨And.left,fun t => ⟨t,t.1⟩⟩

private theorem change_peak {a b : List ℕ} {v M : ℕ} (hv : v < M)
    (hl : ∀ x ∈ a, x < v) (hr : ∀ x ∈ b, x < v) :
    SamePattern (a ++ M :: b) (a ++ v :: b) := by
  let f := fun z : ℕ => if z = M then v else z
  have hf (l : List ℕ) (h : ∀ x ∈ l, x < v) : l.map f = l := by
    have e : l.map f = l.map id := List.map_congr_left fun x hx => by
      have := h x hx
      simp [f,show x ≠ M by omega]
    simpa using e
  have h : (a ++ M :: b).map f = a ++ v :: b := by
    rw [List.map_append, List.map_cons,hf a hl,hf b hr]
    simp [f]
  rw [← h]
  let s := a ++ M :: b
  have rel (x : ℕ) (hx : x ∈ s) : x = M ∨ x < v := by
    rcases List.mem_append.mp hx with ha | hb
    · exact Or.inr (hl x ha)
    exact (List.mem_cons.mp hb).imp_right (hr x)
  refine ⟨by simp, ?_⟩
  intro i j hi hj
  have ei := rel _ (List.getElem_mem hi)
  have ej := rel _ (List.getElem_mem hj)
  simp only [List.get_eq_getElem,List.getElem_map,f]
  split_ifs <;> omega


/-- Adding a last maximum can at most double the shared types.
The tail must already contain some entry to handle the singleton. -/
theorem shared_le {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {z m : ℕ} {r : List ℕ} (hr : r ≠ []) (hm : ∀ x ∈ z::r, x < m) :
    let both := fun t : List ℕ =>
      t.sublists.toFinset.image F ∩ t.sublists.toFinset.image (fun s => F (z::s))
    (both (r ++ [m])).card ≤ 2 * (both r).card := by
  intro both
  let reps := r.sublists.toFinset.filter
    (fun s => F s ∈ r.sublists.toFinset.image (fun v => F (z::v)))
  have mem_both {t x : List ℕ} : x ∈ both t ↔
      (∃ u, u.Sublist t ∧ F u = x) ∧ (∃ v, v.Sublist t ∧ F (z::v) = x) := by
    simp only [both,mem_inter,mem_image,List.mem_toFinset,List.mem_sublists]
  have rep_eq : reps.image F = both r := by
    ext x
    simp only [reps,mem_image,mem_filter,List.mem_toFinset,List.mem_sublists,both,mem_inter]
    constructor
    · rintro ⟨a,⟨ha,h⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,h⟩
    · rintro ⟨⟨a,ha,rfl⟩,h⟩
      exact ⟨a,⟨ha,h⟩,rfl⟩
  let raised := reps.image (fun s => F (s ++ [m]))
  have raised_card : raised.card = (both r).card := by
    rw [← rep_eq]
    have bound (s : List ℕ) (hs : s ∈ reps) : ∀ x ∈ s, x < m := by
      have ht := List.mem_sublists.mp (List.mem_toFinset.mp (mem_filter.mp hs).1)
      exact fun x hx => hm x (List.mem_cons_of_mem _ (ht.subset hx))
    exact card_quot _ _ _ (fun a ha b hb => raise_iff hf (bound a ha) (bound b hb))
  suffices inc : both (r ++ [m]) ⊆ both r ∪ raised by
    have h := (card_le_card inc).trans (card_union_le _ _)
    rwa [raised_card,←two_mul] at h
  have bound {s : List ℕ} (hs : s.Sublist r) : ∀ x ∈ s, x < m :=
    fun x h => hm x (List.mem_cons_of_mem _ (hs.subset h))
  have bound' {s : List ℕ} (hs : s.Sublist r) : ∀ x ∈ z::s, x < m :=
    fun x h => hm x ((hs.cons_cons z).subset h)
  have rep {u v : List ℕ} (hu : u.Sublist r) (hv : v.Sublist r) (eq : F u = F (z::v)) :
      u ∈ reps := by
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr hu),
      mem_image.mpr ⟨v,List.mem_toFinset.mpr (List.mem_sublists.mpr hv),eq.symm⟩⟩
  intro x hx
  rw [mem_union]
  obtain ⟨⟨u,hu,rfl⟩,⟨v,hv,he⟩⟩ := mem_both.mp hx
  rcases last_case hu with h | ⟨a,ha,rfl⟩
  · rcases last_case hv with g | ⟨b,hb,rfl⟩
    · exact Or.inl (mem_both.mpr ⟨⟨u,h,rfl⟩,⟨v,g,he⟩⟩)
    · rcases List.eq_nil_or_concat u with rfl | ⟨a,y,e⟩
      · have hl := ((hf _ _).mp he).1
        simp at hl
      rw [List.concat_eq_append] at e
      subst u
      have ha := (List.sublist_append_left a [y]).trans h
      have eq : F a = F (z::b) :=
        (hf _ _).mpr (drop_pair (a:=a) (b:=z::b) (x:=y) (y:=m) ((hf _ _).mp he.symm))
      have eq' := (raise_iff hf (bound ha) (bound' hb)).mpr eq
      exact Or.inr (mem_image.mpr ⟨a,rep ha hb eq,eq'.trans he⟩)
  · rcases last_case hv with g | ⟨b,hb,rfl⟩
    · rcases List.eq_nil_or_concat v with rfl | ⟨b,y,e⟩
      · obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil r hr
        have hs : SamePattern [w] [z] := by
          refine ⟨rfl,?_⟩
          intro i j hi hj
          simp at hi hj
          subst i
          subst j
          simp
        exact Or.inl (mem_both.mpr
          ⟨⟨[w],List.singleton_sublist.mpr hw,((hf _ _).mpr hs).trans he⟩,
            ⟨[],List.nil_sublist _,he⟩⟩)
      rw [List.concat_eq_append] at e
      subst v
      have hb := (List.sublist_append_left b [y]).trans g
      have eq : F a = F (z::b) :=
        (hf _ _).mpr (drop_pair (a:=a) (b:=z::b) (x:=m) (y:=y) ((hf _ _).mp he.symm))
      exact Or.inr (mem_image.mpr ⟨a,rep ha hb eq,rfl⟩)
    · have eq := (raise_iff hf (bound ha) (bound' hb)).mp he.symm
      exact Or.inr (mem_image.mpr ⟨a,rep ha hb eq,rfl⟩)

theorem cons_deck (F : List ℕ → List ℕ) (z : ℕ) (r : List ℕ) :
    (z::r).sublists.toFinset.image F =
      r.sublists.toFinset.image F ∪ r.sublists.toFinset.image (fun s => F (z::s)) := by
  ext x
  simp only [mem_union,mem_image,List.mem_toFinset,List.mem_sublists,List.sublist_cons_iff]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rcases hu with h | ⟨s,rfl,h⟩
    · exact Or.inl ⟨u,h,rfl⟩
    · exact Or.inr ⟨s,h,rfl⟩
  · rintro (⟨u,h,rfl⟩|⟨u,h,rfl⟩)
    · exact ⟨u,Or.inl h,rfl⟩
    · exact ⟨z::u,Or.inr ⟨u,rfl,h⟩,rfl⟩

/-- An inserted maximum in position two has two possible ranks in a
subsequence containing it. Their images are disjoint. -/
theorem marked {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (hd : ∀ p : List ℕ, p.Nodup → patternDensity p = (p.sublists.toFinset.image F).card)
    (z M : ℕ) (r : List ℕ) (hn : (z::r).Nodup) (hm : ∀ x ∈ z::r, x < M) :
    let s := r.sublists.toFinset
    patternDensity (z::M::r) +
      ((z::r).sublists.toFinset.image F ∩
        (s.image (fun a => F (M::a)) ∪ s.image (fun a => F (z::M::a)))).card =
      2 * patternDensity (z::r) + (s.image F ∩ s.image (fun a => F (z::a))).card := by
  intro s
  have nd : (z::M::r).Nodup :=
    (List.perm_middle (a:=M) (l₁:=[z]) (l₂:=r)).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl _) (hm _ h),hn⟩)
  have lo (a : List ℕ) (ha : a ∈ s) : ∀ x ∈ [] ++ a, x < M := by
    have t := List.mem_sublists.mp (List.mem_toFinset.mp ha)
    exact fun x hx => hm x (List.mem_cons_of_mem _ (t.subset hx))
  have hi (a : List ℕ) (ha : a ∈ s) : ∀ x ∈ [z] ++ a, x < M := by
    have t := List.mem_sublists.mp (List.mem_toFinset.mp ha)
    exact fun x hx => hm x ((t.cons_cons z).subset hx)
  have c0 : (s.image (fun a => F (M::a))).card = (s.image F).card := by
    refine card_quot _ _ _ (fun a ha b hb => ?_)
    rw [hf,hf]
    exact (peak_iff (lo a ha) (lo b hb)).trans (and_iff_left rfl)
  have c1 : (s.image (fun a => F (z::M::a))).card = (s.image (fun a => F (z::a))).card := by
    refine card_quot _ _ _ (fun a ha b hb => ?_)
    rw [hf,hf]
    exact (peak_iff (hi a ha) (hi b hb)).trans (and_iff_left rfl)
  have ds : Disjoint (s.image (fun a => F (M::a))) (s.image (fun a => F (z::M::a))) := by
    rw [disjoint_left]
    rintro _ ha0 hb0
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ha0
    obtain ⟨b,hb,e⟩ := mem_image.mp hb0
    have hl := ((peak_iff (hi b hb) (lo a ha)).mp ((hf _ _).mp e)).2
    simp at hl
  have de : (z::M::r).sublists.toFinset.image F = (z::r).sublists.toFinset.image F ∪
      (s.image (fun a => F (M::a)) ∪ s.image (fun a => F (z::M::a))) := by
    rw [cons_deck,cons_deck F M r,cons_deck (fun a => F (z::a)) M r,cons_deck F z r]
    exact union_union_union_comm _ _ _ _
  rw [hd _ nd,de,card_union_add_card_inter,card_union_of_disjoint ds,c0,c1,hd _ hn]
  have h := card_union_add_card_inter (s.image F) (s.image (fun a => F (z::a)))
  rw [← show (z::r).sublists.toFinset.image F = s.image F ∪ s.image (fun a => F (z::a))
    from cons_deck _ _ _] at h
  omega

/-- Both the shared types and the old hits are compared across two
successive insertions. No lower bound on the next greedy score is used. -/
theorem boundary {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (hd : ∀ p : List ℕ, p.Nodup → patternDensity p = (p.sublists.toFinset.image F).card)
    {m z : ℕ} {r : List ℕ} (hr : r ≠ []) (hn : (z::r).Nodup) (hm : ∀ x ∈ z::r, x < m) :
    patternDensity (z::(m+1)::(r ++ [m])) + 2 * patternDensity (z::r) ≤
    2 * patternDensity (z::(r ++ [m])) + patternDensity (z::m::r) +
      (r.sublists.toFinset.image F ∩ r.sublists.toFinset.image (fun s => F (z::s))).card := by
  have hv : m ∉ z::r := fun h => (Nat.lt_irrefl m) (hm m h)
  have nd : (z::(r ++ [m])).Nodup := by
    change ((z::r) ++ [m]).Nodup
    exact (List.isRotated_append (l:=[m]) (l':=z::r)).nodup_iff.mp (List.nodup_cons.mpr ⟨hv,hn⟩)
  have ht : ∀ x ∈ z::(r ++ [m]), x < m+1 := by
    intro x hx
    rcases List.mem_append.mp (show x ∈ (z::r) ++ [m] from hx) with h | h
    · exact Nat.lt_succ_of_lt (hm x h)
    · simp at h
      omega
  let I := fun (t : List ℕ) (M : ℕ) =>
    (z::t).sublists.toFinset.image F ∩
      (t.sublists.toFinset.image (fun a => F (M::a)) ∪
       t.sublists.toFinset.image (fun a => F (z::M::a)))
  have sub : I r m ⊆ I (r ++ [m]) (m+1) := by
    intro x hx
    have bump {a : List ℕ} (ha : a ∈ r.sublists.toFinset) :
        a ∈ (r ++ [m]).sublists.toFinset :=
      List.mem_toFinset.mpr (List.mem_sublists.mpr
        ((List.mem_sublists.mp (List.mem_toFinset.mp ha)).trans (List.sublist_append_left _ _)))
    have lo {a : List ℕ} (ha : a ∈ r.sublists.toFinset) : ∀ y ∈ a, y < m :=
      fun y hy => hm y (List.mem_cons_of_mem _
        ((List.mem_sublists.mp (List.mem_toFinset.mp ha)).subset hy))
    obtain ⟨ho,hp⟩ := mem_inter.mp hx
    refine mem_inter.mpr ⟨?_,?_⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp ho
      exact mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_sublists.mpr
        ((List.mem_sublists.mp (List.mem_toFinset.mp ha)).trans
          (List.sublist_append_left (z::r) [m]))))
    · rcases mem_union.mp hp with h|h
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact mem_union_left _ (mem_image.mpr ⟨a,bump ha,(hf _ _).mpr
          (change_peak (a:=[]) (Nat.lt_succ_self m) (by simp) (lo ha))⟩)
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact mem_union_right _ (mem_image.mpr ⟨a,bump ha,(hf _ _).mpr
          (change_peak (a:=[z]) (Nat.lt_succ_self m) (by simpa using hm z (by simp)) (lo ha))⟩)
  have h := marked hf hd z m r hn hm
  have t := marked hf hd z (m+1) (r ++ [m]) nd ht
  have c := shared_le hf hr hm
  have i := card_le_card sub
  dsimp only [I] at i
  dsimp only at h t c
  omega

theorem old_perm {m : ℕ} {p : List ℕ}
    (h : (row m).IsRotated p ∨ (row m).IsRotated p.reverse) : IsPermOf m p := by
  rcases h with hp|hp
  · exact perm_of_rot hp
  have ht := perm_of_rot hp
  exact ⟨by simpa using ht.1,List.nodup_reverse.mp ht.2.1,
    fun x hx => ht.2.2 x (List.mem_reverse.mpr hx)⟩

/-- Only an old type starting with its maximum can overlap a new
type obtained by prepending the fresh maximum. -/
theorem endpoint {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (hd : ∀ p : List ℕ, p.Nodup → patternDensity p = (p.sublists.toFinset.image F).card)
    {m : ℕ} {v : List ℕ} (hv : (row m).IsRotated v ∨ (row m).IsRotated v.reverse) :
    ∃ t ∈ candidates (m+1) (row m),
      2 * patternDensity v ≤ patternDensity t +
        ((v.sublists.toFinset.filter (fun s => (match s with
          | [] => false
          | a::u => u.all (fun y => decide (y < a))) = true)).image F).card := by
  let M := m+1
  have hp := old_perm hv
  have lt : ∀ x ∈ v, x < M := fun x hx => Nat.lt_succ_of_le (hp.2.2 x hx).2
  have nd := List.nodup_cons.mpr ⟨show M ∉ v from fun h => (Nat.lt_irrefl _) (lt _ h),hp.2.1⟩
  let S := v.sublists.toFinset
  let starts := fun s : List ℕ => match s with
    | [] => false
    | a::u => u.all (fun y => decide (y < a))
  have lo (a : List ℕ) (ha : a ∈ S) : ∀ x ∈ [] ++ a, x < M :=
    fun x hx => lt x ((List.mem_sublists.mp (List.mem_toFinset.mp ha)).subset hx)
  have c : (S.image (fun a => F (M::a))).card = (S.image F).card := by
    refine card_quot _ _ _ (fun a ha b hb => ?_)
    rw [hf,hf]
    exact (peak_iff (lo a ha) (lo b hb)).trans (and_iff_left rfl)
  have sub : S.image F ∩ S.image (fun a => F (M::a)) ⊆ (S.filter (fun s => starts s = true)).image F := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨p,hp',rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,e⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hp',?_⟩,rfl⟩
    obtain ⟨el,hpatt⟩ := (hf _ _).mp e.symm
    cases p with
    | nil => simp at el
    | cons y w =>
      apply List.all_eq_true.mpr
      intro a ha
      apply decide_eq_true
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
      have hi' : i < u.length := by simp at el; omega
      have he := hpatt (i+1) 0 (by simp; omega) (by simp)
      simpa only [List.get_eq_getElem,List.getElem_cons_succ,List.getElem_cons_zero] using
        he.mpr (by simpa only [List.get_eq_getElem,List.getElem_cons_succ,
          List.getElem_cons_zero] using lo u hu _ (List.getElem_mem hi'))
  have h : 2 * patternDensity v ≤ patternDensity (M::v) + ((S.filter (fun s => starts s = true)).image F).card := by
    have a := card_le_card sub
    have b := card_union_add_card_inter (S.image F) (S.image (fun s => F (M::s)))
    rw [c] at b
    rw [hd _ hp.2.1,hd _ nd,cons_deck]
    unfold S at *
    omega
  rcases hv with hq | hq
  · exact ⟨M::v,candidate_circle.mpr ⟨v,hq,.refl _⟩,h⟩
  · refine ⟨v.reverse ++ [M],candidate_circle.mpr
      ⟨_,hq,List.IsRotated.cons_append_singleton⟩,?_⟩
    rw [← List.reverse_cons,reverse_score]
    exact h

theorem erase_at_cut {m z : ℕ} {r p : List ℕ}
    (ht : p.IsRotated ((z::(m+1)::(r ++ [m])).filter (· != m+1)))
    (hn : (z::(m+1)::(r ++ [m])).Nodup) :
    p.IsRotated (z::(r ++ [m])) := by
  obtain ⟨hz,hh⟩ := List.nodup_cons.mp hn
  have he : z ≠ m+1 := fun eq => hz (by rw [eq]; simp)
  have hf : (r ++ [m]).filter (· != m+1) = r ++ [m] := by
    apply List.filter_eq_self.mpr
    intro x hx
    have ne : x ≠ m+1 := fun e => (List.nodup_cons.mp hh).1 (e ▸ hx)
    simp [ne]
  simpa only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
    if_false, show (z != m+1) = true by simp [he], if_true,hf] using ht

theorem nodup_candidate {m : ℕ} {t : List ℕ}
    (ht : t ∈ candidates (m+1) (row m)) : t.Nodup := by
  obtain ⟨p,hp,h⟩ := candidate_circle.mp ht
  have hq := perm_of_rot hp
  exact h.nodup_iff.mp (List.nodup_cons.mpr
    ⟨fun he => Nat.not_succ_le_self m (hq.2.2 _ he).2,hq.2.1⟩)

theorem main : H1 → H2 → OMA.R_oeis_a371823_R2.H3 := by
  intro h1 h2 m hm t ht
  obtain ⟨F,hf',hb,_,hd⟩ := pattern_model
  have hf : ∀ x y, F x = F y ↔ SamePattern x y := fun _ _ => ⟨hb,hf'⟩
  have step (z : ℕ) (r : List ℕ)
      (h : (row m).IsRotated (z::(r ++ [m])) ∨ (row m).IsRotated (z::(r ++ [m])).reverse) :
      ∃ w ∈ candidates (m+1) (row m),
        patternDensity (z::(m+1)::(r ++ [m])) < patternDensity w := by
    have hp : IsPermOf m ((z::r) ++ [m]) := old_perm h
    have hn := List.nodup_append.mp hp.2.1
    have hr : r ≠ [] := by
      intro e
      have := hp.1
      simp [e] at this
      omega
    have lt : ∀ x ∈ z::r, x < m := by
      intro x hx
      have hi := (hp.2.2 x (List.mem_append_left _ hx)).2
      exact lt_of_le_of_ne hi (hn.2.2 x hx m (by simp))
    have cap := boundary hf hd hr hn.1 lt
    have loss := h1 F hf m hm z r h
    obtain ⟨v,hv,pay⟩ := h2 F hf m hm z r h
    obtain ⟨w,hw,score⟩ := endpoint hf hd hv
    exact ⟨w,hw,by omega⟩
  have hn := nodup_candidate ht
  have he := erase_peak ht
  constructor
  · rintro z r rfl
    exact step z r (Or.inl (erase_at_cut he hn))
  · rintro z r rfl
    let t := m::(r ++ [m+1,z])
    have hv : t.reverse = z::(m+1)::(r.reverse ++ [m]) := by simp [t]
    have hy : (row m).reverse.IsRotated (t.reverse.filter (· != m+1)) := by
      rw [List.filter_reverse]
      exact he.reverse
    have hn' : t.reverse.Nodup := List.nodup_reverse.mpr hn
    rw [hv] at hy hn'
    have hh := (erase_at_cut hy hn').reverse
    rw [List.reverse_reverse] at hh
    obtain ⟨w,hw,h⟩ := step z r.reverse (Or.inr hh)
    refine ⟨w,hw,?_⟩
    change patternDensity t < _
    rw [←reverse_score t,hv]
    exact h

end OMA.R_oeis_a371823_R2_H3_R1
