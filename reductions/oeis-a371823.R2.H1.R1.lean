import OMAReductions.R_oeis_a371823_R2

-- Reduction oeis-a371823.R2.H1.R1 of step oeis-a371823.R2.H1
-- Credit: @qtyan0721 (OpenAI Codex)
-- Credit: @bdharris26 for the breadth argument underlying R2
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373851
-- Reversal and cut arguments adapted from our earlier LTS Wiki lemmas.
-- Source: https://lefttoask.com/contribute/cfbf6d38840526c465e7 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/b1620b0e87690f55abd4 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/11ef8a7e71fa7658d2e0 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/2cd2ff6f2addd5b3e104 (via LTS Wiki)

namespace OMA.R_oeis_a371823_R2_H1_R1
open Finset OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2

-- Each triple gives an insertion index, a rotation offset and a score cutoff.
-- Starting at [1], replaying the first i-1 instructions defines the i-th witness.
-- The two hypotheses are self-contained as required for separate steps.

/-- Lower bounds for explicit witnesses. The cutoffs need not be exact scores. -/
def H1 : Prop :=
  let data : List (ℕ × ℕ × ℕ) := [
      (0,1,3), (1,0,5), (0,3,9), (0,2,16), (2,0,29),
      (0,5,55), (0,7,110), (6,0,222), (3,6,453), (4,0,936),
      (0,8,1926), (0,11,3930), (10,0,8077), (6,0,16526), (0,5,34176),
      (6,15,70112), (2,7,146520), (7,0,298400), (0,13,612217), (0,18,1259069),
      (16,0,2597216), (8,0,5319690), (0,6,10877945), (9,0,22293586), (0,9,45217501),
      (8,0,92045151), (25,4,187591520), (11,0,382592031), (0,26,781364493), (23,0,1593407718),
      (12,0,3246000000)]
  let R := fun i : ℕ => (data.take (i-1)).foldl (fun (a : List ℕ × ℕ) c =>
    let t := insertAt c.1 (a.1.length+1) a.1
    (t.drop c.2.1 ++ t.take c.2.1, c.2.2)) ([1],2)
  ∀ n : ℕ, 2 ≤ n → n ≤ 32 → (R n).2 ≤ patternDensity (R n).1

/-- Upper bounds for competitors with the tie rule, and a loose cap on the length-31 witness. -/
def H2 : Prop :=
  let data : List (ℕ × ℕ × ℕ) := [
      (0,1,3), (1,0,5), (0,3,9), (0,2,16), (2,0,29),
      (0,5,55), (0,7,110), (6,0,222), (3,6,453), (4,0,936),
      (0,8,1926), (0,11,3930), (10,0,8077), (6,0,16526), (0,5,34176),
      (6,15,70112), (2,7,146520), (7,0,298400), (0,13,612217), (0,18,1259069),
      (16,0,2597216), (8,0,5319690), (0,6,10877945), (9,0,22293586), (0,9,45217501),
      (8,0,92045151), (25,4,187591520), (11,0,382592031), (0,26,781364493), (23,0,1593407718),
      (12,0,3246000000)]
  let R := fun i : ℕ => (data.take (i-1)).foldl (fun (a : List ℕ × ℕ) c =>
    let t := insertAt c.1 (a.1.length+1) a.1
    (t.drop c.2.1 ++ t.take c.2.1, c.2.2)) ([1],2)
  (∀ n : ℕ, 2 ≤ n → n ≤ 31 → ∀ u ∈ candidates n (R (n-1)).1, u ≠ (R n).1 →
    patternDensity u ≤ (R n).2 ∧
      (patternDensity u = (R n).2 → ¬ List.Lex (· < ·) u (R n).1)) ∧
  patternDensity (R 31).1 ≤ 1623000000

/-- The third projection of the fold bounds the number of subsequences
whose maximum comes first or second. We count actual words. -/
theorem cover (q : List ℕ) :
    ∃ V : Finset (List ℕ), V.card ≤
      (q.foldr (fun x (s : List ℕ × ℕ × ℕ) =>
        let n := 2 ^ (s.1.filter (fun y => decide (y < x))).length
        (x::s.1,n+s.2.1,n+s.2.1+s.2.2)) ([],0,0)).2.2 ∧
    ∀ y u, (∀ a ∈ u, a < y) →
      ((y::u).Sublist q → y::u ∈ V) ∧
      (∀ x, (x::y::u).Sublist q → x::y::u ∈ V) := by
  let step := fun x (s : List ℕ × ℕ × ℕ) =>
    let n : ℕ := 2 ^ (s.1.filter (fun y => decide (y < x))).length
    (x::s.1,n+s.2.1,n+s.2.1+s.2.2)
  have both (l : List ℕ) : (l.foldr step ([],0,0)).1 = l ∧
      ∃ U V : Finset (List ℕ), U.card ≤ (l.foldr step ([],0,0)).2.1 ∧
        V.card ≤ (l.foldr step ([],0,0)).2.2 ∧
        ∀ y u, (∀ a ∈ u, a < y) →
          ((y::u).Sublist l → y::u ∈ U ∧ y::u ∈ V) ∧
          (∀ x, (x::y::u).Sublist l → x::y::u ∈ V) := by
    induction l with
    | nil => exact ⟨rfl,∅,∅,by simp,by simp,by simp⟩
    | cons z r ih =>
      obtain ⟨eq,U,V,hu,hv,old⟩ := ih
      let small := r.filter (fun a => decide (a < z))
      let X := small.sublists.toFinset.image (List.cons z)
      have sx : X.card ≤ 2^small.length :=
        card_image_le.trans ((List.toFinset_card_le _).trans (List.length_sublists _).le)
      refine ⟨by simp only [List.foldr_cons,step]; exact congrArg (List.cons z) eq,
        X ∪ U, X ∪ U.image (List.cons z) ∪ V,?_,?_,?_⟩
      · rw [List.foldr_cons]
        change _ ≤ 2 ^ (_ : List ℕ).length + _
        rw [eq]
        exact (card_union_le _ _).trans (Nat.add_le_add sx hu)
      · rw [List.foldr_cons]
        change _ ≤ 2 ^ (_ : List ℕ).length + _ + _
        rw [eq]
        exact (card_union_le _ _).trans (Nat.add_le_add
          ((card_union_le _ _).trans (Nat.add_le_add sx (card_image_le.trans hu))) hv)
      intro y u lt
      constructor
      · intro sub
        rcases List.sublist_cons_iff.mp sub with h|⟨t,he,ht⟩
        · have a := (old y u lt).1 h
          exact ⟨mem_union_right _ a.1, mem_union_right _ a.2⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        have le : u.Sublist small := List.sublist_filter_iff.mpr
          ⟨u,ht,(List.filter_eq_self.mpr fun a ha => decide_eq_true (lt a ha)).symm⟩
        have h : y::u ∈ X := mem_image_of_mem _ (List.mem_toFinset.mpr (List.mem_sublists.mpr le))
        exact ⟨mem_union_left _ h,mem_union_left _ (mem_union_left _ h)⟩
      · intro x sub
        rcases List.sublist_cons_iff.mp sub with h|⟨t,he,ht⟩
        · exact mem_union_right _ ((old y u lt).2 x h)
        obtain ⟨rfl,rfl⟩ := List.cons.inj he
        exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ ((old y u lt).1 ht).1))
  obtain ⟨_,_,V,_,hv,g⟩ := both q
  exact ⟨V,hv,fun y u h => ⟨fun hs => ((g y u h).1 hs).2,(g y u h).2⟩⟩

/-- In one of the two classes, appending the penultimate label is
well-defined on patterns. -/
theorem append_class {u v : List ℕ} {m : ℕ}
    (hu : ∀ x ∈ u, x < m ∨ x = m+1)
    (hv : ∀ x ∈ v, x < m ∨ x = m+1)
    (same : m+1 ∈ u ↔ m+1 ∈ v)
    (h : SamePattern u v) : SamePattern (u ++ [m]) (v ++ [m]) := by
  obtain ⟨len,rel⟩ := h
  have tag (i : ℕ) (hi : i < u.length) :
      u[i] = m+1 ↔ v[i]'(by omega) = m+1 := by
    have xu := hu _ (List.getElem_mem hi)
    have xv := hv _ (List.getElem_mem (show i < v.length by omega))
    constructor
    · intro e
      obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp (same.mp (e ▸ List.getElem_mem hi))
      have g := hu _ (List.getElem_mem (show j < u.length by omega))
      have r := rel i j hi (by omega)
      simp only [List.get_eq_getElem] at r
      omega
    · intro e
      obtain ⟨j,hj,f⟩ := List.mem_iff_getElem.mp (same.mpr
        (e ▸ List.getElem_mem (show i < v.length by omega)))
      have g := hv _ (List.getElem_mem (show j < v.length by omega))
      have r := rel i j hi hj
      simp only [List.get_eq_getElem] at r
      omega
  refine ⟨by simp [len],?_⟩
  intro i j hi hj
  simp only [List.get_eq_getElem]
  have a : i ≤ u.length := by simpa [Nat.lt_succ_iff] using hi
  have b : j ≤ u.length := by simpa [Nat.lt_succ_iff] using hj
  rcases lt_or_eq_of_le a with h|rfl <;> rcases lt_or_eq_of_le b with g|rfl
  · simp only [List.getElem_append_left h,List.getElem_append_left g,
      List.getElem_append_left (show i < v.length by omega),
      List.getElem_append_left (show j < v.length by omega)]
    exact rel i j h g
  · have x := tag i h
    have y := hu _ (List.getElem_mem h)
    have z := hv _ (List.getElem_mem (show i < v.length by omega))
    simp only [List.getElem_append_left h,List.getElem_append_left (show i < v.length by omega),
      List.getElem_append_right le_rfl,List.getElem_append_right (show v.length ≤ u.length by omega),
      show u.length - v.length = 0 by omega,Nat.sub_self,List.getElem_cons_zero]
    omega
  · have x := tag j g
    have y := hu _ (List.getElem_mem g)
    have z := hv _ (List.getElem_mem (show j < v.length by omega))
    simp only [List.getElem_append_left g,List.getElem_append_left (show j < v.length by omega),
      List.getElem_append_right le_rfl,List.getElem_append_right (show v.length ≤ u.length by omega),
      show u.length - v.length = 0 by omega,Nat.sub_self,List.getElem_cons_zero]
    omega
  · simp

theorem im_budget {S : Finset (List ℕ)} {F G : List ℕ → List ℕ}
    (h : ∀ u ∈ S, ∀ v ∈ S, F u = F v → G u = G v) :
    (S.image G).card ≤ (S.image F).card := by
  classical
  let pick := fun y : List ℕ => Classical.epsilon (fun u => u ∈ S ∧ G u = y)
  have eq (y) (hy : y ∈ S.image G) : pick y ∈ S ∧ G (pick y) = y :=
    Classical.epsilon_spec (mem_image.mp hy)
  apply card_le_card_of_injOn (fun y => F (pick y))
  · exact fun y hy => mem_image_of_mem _ (eq y hy).1
  · exact fun y hy z hz hq => (eq y hy).2.symm.trans
      ((h _ (eq y hy).1 _ (eq z hz).1 hq).trans (eq z hz).2)

/-- Removing a terminal m from z,(m+1),r,m gives two copies of the score
plus at most the number of old words with an early maximum. -/
theorem terminal {m z : ℕ} {r : List ℕ}
    (hn : ((z::(m+1)::r) ++ [m]).Nodup)
    (hl : ∀ x ∈ z::r, x < m) :
    patternDensity ((z::(m+1)::r) ++ [m]) ≤ 2 * patternDensity (z::(m+1)::r) +
      ((z::r).foldr (fun x (s : List ℕ × ℕ × ℕ) =>
        let n := 2 ^ (s.1.filter (fun y => decide (y < x))).length
        (x::s.1,n+s.2.1,n+s.2.1+s.2.2)) ([],0,0)).2.2 := by
  classical
  obtain ⟨F,fwd,back,_,model⟩ := pattern_model
  obtain ⟨W,wc,covers⟩ := cover (z::r)
  let q := z::(m+1)::r
  let U := q.sublists.toFinset
  let A := U.filter (fun l => m+1 ∉ l)
  let B := U.filter (fun l => m+1 ∈ l)
  let G := fun l => F (l ++ [m])
  have allU : A ∪ B = U := by ext; simp [A,B];tauto
  have valid (u : List ℕ) (h : u ∈ U) (x : ℕ) (hx : x ∈ u) : x < m ∨ x = m+1 := by
    have hs : x ∈ z::(m+1)::r := (List.mem_sublists.mp (List.mem_toFinset.mp h)).subset hx
    by_cases hM : x = m+1
    · exact Or.inr hM
    exact Or.inl (hl _ (by simpa [hM] using hs))
  have bdA : (A.image G).card ≤ (A.image F).card := by
    apply im_budget
    intro u hu v hv he
    obtain ⟨uh,un⟩ := mem_filter.mp hu
    obtain ⟨vh,vn⟩ := mem_filter.mp hv
    exact fwd (append_class (valid _ uh) (valid _ vh) (by tauto) (back he))
  have bdB : (B.image G).card ≤ (B.image F).card := by
    apply im_budget
    intro u hu v hv he
    obtain ⟨uh,un⟩ := mem_filter.mp hu
    obtain ⟨vh,vn⟩ := mem_filter.mp hv
    exact fwd (append_class (valid _ uh) (valid _ vh) (by tauto) (back he))
  have incl : (q++[m]).sublists.toFinset.image F ⊆ U.image F ∪ (A.image G ∪ B.image G) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨l,s,rfl,h₁,h₂⟩ := List.sublist_append_iff.mp (List.mem_sublists.mp (List.mem_toFinset.mp hp))
    have mem : l ∈ U := List.mem_toFinset.mpr (List.mem_sublists.mpr h₁)
    rcases List.sublist_singleton.mp h₂ with rfl|rfl
    · rw [List.append_nil]
      exact mem_union_left _ (mem_image_of_mem _ mem)
    rw [←image_union,allU]
    exact mem_union_right _ (mem_image_of_mem G mem)
  have cross : A.image F ∩ B.image F ⊆ W.image F := by
    intro v hv
    obtain ⟨hA,hB⟩ := mem_inter.mp hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hA
    obtain ⟨u,hu,e⟩ := mem_image.mp hB
    obtain ⟨pa,pn⟩ := mem_filter.mp hp
    obtain ⟨ua,um⟩ := mem_filter.mp hu
    have ps : p.Sublist q := List.mem_sublists.mp (List.mem_toFinset.mp pa)
    have us : u.Sublist q := List.mem_sublists.mp (List.mem_toFinset.mp ua)
    have rest (w : List ℕ) (hw : w.Sublist r) : ∀ a ∈ w, a < m+1 :=
      fun a ha => Nat.lt_succ_of_lt (hl _ (List.mem_cons_of_mem z (hw.subset ha)))
    have src : p.Sublist (z::r) := by
      have hf : p.filter (· != m+1) = p := List.filter_eq_self.mpr fun x hx => by
        simp [show x ≠ m+1 by rintro rfl;contradiction]
      have hf' : (z::r).filter (· != m+1) = z::r := List.filter_eq_self.mpr fun x hx => by
        have := hl x hx
        simp [show x ≠ m+1 by omega]
      have he : q.filter (· != m+1) = z::r := by
        simpa only [q,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,if_false] using hf'
      simpa only [he,hf] using ps.filter (· != m+1)
    have first (y : ℕ) (w : List ℕ) (h : (y::w).Sublist ((m+1)::r)) (mem : m+1 ∈ y::w) :
        y = m+1 ∧ w.Sublist r := by
      rcases List.sublist_cons_iff.mp h with h|⟨v,he,hv⟩
      · exact (Nat.lt_irrefl _ (rest _ h _ mem)).elim
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      exact ⟨rfl,hv⟩
    obtain ⟨len,sp⟩ := back e.symm
    apply mem_image_of_mem
    rcases List.sublist_cons_iff.mp us with h | ⟨w,he,hw⟩
    · rcases u with _|⟨y,w⟩
      · simp at um
      obtain ⟨rfl,hs⟩ := first _ _ h um
      rcases p with _|⟨x,s⟩
      · simp at len
      refine (covers x s ?_).1 src
      intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ha
      have hi' : i < w.length := by simp at len;omega
      have g := sp (i+1) 0 (by simp;omega) (by simp)
      simpa only [List.get_eq_getElem,List.getElem_cons_succ,List.getElem_cons_zero] using
        g.mpr (by simpa only [List.get_eq_getElem,List.getElem_cons_succ,List.getElem_cons_zero] using rest _ hs _ (List.getElem_mem hi'))
    · subst u
      have lz := hl z (by simp)
      have mem : m+1 ∈ w := (List.mem_cons.mp um).resolve_left (by omega)
      rcases w with _|⟨y,s⟩
      · simp at mem
      obtain ⟨rfl,hs⟩ := first _ _ hw mem
      rcases p with _|⟨i,_|⟨x,w⟩⟩
      · simp at len
      · simp at len
      refine (covers x w ?_).2 i src
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
      have hj' : j < s.length := by simp at len;omega
      have g := sp (j+2) 1 (by simp;omega) (by simp)
      simpa only [List.get_eq_getElem,List.getElem_cons_succ,List.getElem_cons_zero] using
        g.mpr (by simpa only [List.get_eq_getElem,List.getElem_cons_succ,List.getElem_cons_zero] using rest _ hs _ (List.getElem_mem hj'))
  have h₁ := (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have h₂ := (card_le_card cross).trans (card_image_le.trans wc)
  have h₃ := card_union_add_card_inter (A.image F) (B.image F)
  rw [← image_union,allU] at h₃
  rw [model _ hn,model _ (List.nodup_append.mp hn).1]
  change ((q++[m]).sublists.toFinset.image F).card ≤ 2 * (U.image F).card + _
  omega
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

theorem unique_head {x : ℕ} {a b : List ℕ} (hn : x ∉ a)
    (hr : (x::a).IsRotated (x::b)) : a = b := by
  obtain ⟨k,hk,he⟩ := List.isRotated_iff_mod.mp hr
  rcases hk.eq_or_lt with h|h
  · rw [h,List.rotate_length] at he
    exact (List.cons.inj he).2
  rw [List.rotate_eq_drop_append_take hk] at he
  cases k with
  | zero => simpa using he
  | succ k =>
    have lt : k < a.length := by simpa using h
    rw [List.drop_succ_cons,List.drop_eq_getElem_cons lt,List.cons_append] at he
    have e := (List.cons.inj he).1
    exact (hn (e ▸ List.getElem_mem lt)).elim

theorem order_map {p : List ℕ} {f : ℕ → ℕ} (hn : p.Nodup)
    (ho : ∀ x ∈ p, ∀ y ∈ p, (x < y ↔ f x < f y)) :
    patternDensity p ≤ patternDensity (p.map f) := by
  obtain ⟨F,hF,_,_,model⟩ := pattern_model
  have hm : (p.map f).Nodup := hn.map_on fun x hx y hy he => by
    have := ho x hx y hy
    have := ho y hy x hx
    omega
  rw [model p hn,model _ hm]
  apply card_le_card
  intro l hl
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hl
  have sub := List.mem_sublists.mp (List.mem_toFinset.mp ha)
  refine mem_image.mpr ⟨a.map f,List.mem_toFinset.mpr (List.mem_sublists.mpr (sub.map f)),?_⟩
  symm
  apply hF
  refine ⟨by simp,?_⟩
  intro i j hi hj
  simp only [List.get_eq_getElem,List.getElem_map]
  exact ho _ (sub.subset (List.getElem_mem hi)) _ (sub.subset (List.getElem_mem hj))

/-- The finite test inspects only the following three positions. -/
theorem linear_of_test (q : List ℕ)
    (test : q.zipIdx.all (fun xi =>
      (q.drop (xi.2+1) |>.take 3 |>.zipIdx).all fun yj =>
        decide (3 ≤ yj.2 + Nat.dist xi.1 yj.1)) = true)
    (x y : ℕ) (a b c : List ℕ) (e : q = a ++ x::(b ++ y::c)) :
    3 ≤ b.length + Nat.dist x y := by
  by_cases big : 3 ≤ b.length
  · omega
  have hx : (x,a.length) ∈ q.zipIdx := by
    rw [e,List.zipIdx_append]
    simp
  have first := List.all_eq_true.mp test _ hx
  have drop : q.drop (a.length+1) = b ++ y::c := by
    simp [e,List.drop_append]
  change ((q.drop (a.length+1)).take 3).zipIdx.all _ = true at first
  rw [drop] at first
  have hy : (y,b.length) ∈ ((b ++ y::c).take 3).zipIdx := by
    rw [List.take_append,List.take_of_length_le (by omega),List.zipIdx_append]
    have t : 3-b.length = 1 ∨ 3-b.length = 2 ∨ 3-b.length = 3 := by omega
    rcases t with t|t|t <;> simp [t]
  exact of_decide_eq_true (List.all_eq_true.mp first _ hy)

theorem on_circle {q : List ℕ}
    (test : (q++q).zipIdx.all (fun xi =>
      ((q++q).drop (xi.2+1) |>.take 3 |>.zipIdx).all fun yj =>
        decide (3 ≤ yj.2 + Nat.dist xi.1 yj.1)) = true)
    (x y : ℕ) (b c : List ℕ) (h : q.IsRotated (x::(b ++ y::c))) :
    3 ≤ b.length + Nat.dist x y := by
  obtain ⟨j,hj,hrot⟩ := List.isRotated_iff_mod.mp h
  rw [List.rotate_eq_drop_append_take hj] at hrot
  have e : q ++ q = q.take j ++ ((x::(b ++ y::c)) ++ q.drop j) := by
    rw [←hrot,←List.append_assoc,←List.append_assoc,List.take_append_drop,List.append_assoc,List.take_append_drop]
  simp only [List.cons_append,List.append_assoc] at e
  exact linear_of_test _ test x y (q.take j) b (c ++ q.drop j) e

theorem near_scores (r30 : row 30 = [12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18,10,23,2,15,28,7,20])
    (r31 : row 31 = [12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18,31,10,23,2,15,28,7,20])
    (opt : ∀ u ∈ candidates 31 (row 30), u ≠ row 31 → patternDensity u ≤ 1593407718)
    (t : List ℕ) (ht : t ∈ candidates 32 (row 31)) (z : ℕ) (r : List ℕ)
    (cut : t = z::32::(r ++ [31]) ∨ t = 31::(r ++ [32,z])) :
    patternDensity t ≤ 3243119911 := by
  have hr := erase_peak (m:=31) ht
  have hn : t.Nodup := by
    obtain ⟨i,hi,hr'⟩ := from_candidate ht
    apply hr'.nodup_iff.mp
    rw [r31]
    rw [r31] at hi
    change i ≤ 31 at hi
    have all : ∀ j ∈ List.range 32, (insertAt j 32 [12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18,31,10,23,2,15,28,7,20]).Nodup := by decide +kernel
    exact all i (List.mem_range.mpr (by omega))
  rw [r30,r31] at opt
  rcases cut with h|h
  · subst t
    have ha := erase_at_cut hr hn
    have hc : (31::[10,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18]).IsRotated (31::z::r) := by
      have hid : (row 31).IsRotated (31::[10,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18]) := by
        rw [r31]
        exact ⟨23,by rfl⟩
      exact hid.symm.trans (ha.trans (List.isRotated_append (l:=z::r) (l':=[31])))
    have hu := unique_head (by decide) hc
    obtain ⟨eq₁,eq₂⟩ := List.cons.inj hu
    rw [←eq₁,←eq₂]
    have b₁ := terminal (z:=10) (m:=31) (r:=[23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18]) (by decide +kernel) (by decide +kernel)
    have num : ([10,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18].foldr (fun x (s : List ℕ × ℕ × ℕ) =>
        let n := 2 ^ (s.1.filter (fun y => decide (y < x))).length
        (x::s.1,n+s.2.1,n+s.2.1+s.2.2)) ([],0,0)).2.2 = 50859616 := by decide +kernel
    have bd : patternDensity [10,32,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18,31] ≤ 2 * patternDensity [10,32,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18] + 50859616 := by
      rw [← num]
      exact b₁
    have ren := order_map (p:=[10,32,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18]) (f:=fun x => min x 31)
      (by decide +kernel) (by decide +kernel)
    change patternDensity [10,32,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18] ≤ patternDensity [10,31,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18] at ren
    have src : [10,31,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18] ∈ candidates 31 [12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18,10,23,2,15,28,7,20] := by
      refine List.mem_flatMap.mpr ⟨24,by decide +kernel,List.mem_map.mpr ⟨23,by decide +kernel,?_⟩⟩
      rfl
    have end₁ := ren.trans (opt _ src (by decide +kernel))
    have fin₁ := bd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 end₁) 50859616)
    exact fin₁.trans (by decide)
  · subst t
    have he : (31::(r ++ [32,z])).reverse = z::32::(r.reverse ++ [31]) := by
      simp [List.reverse_append]
    rw [← reverse_score (31::(r ++ [32,z])),he]
    have hn' := List.nodup_reverse.mpr hn
    rw [he] at hn'
    have hh := hr.reverse
    rw [← List.filter_reverse,he] at hh
    have ha := erase_at_cut hh hn'
    have hc : (31::[18,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10]).IsRotated (31::z::r.reverse) := by
      have hid : ((row 31).reverse).IsRotated (31::[18,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10]) := by
        rw [r31]
        exact ⟨7,by rfl⟩
      exact hid.symm.trans (ha.trans (List.isRotated_append (l:=z::r.reverse) (l':=[31])))
    have hu := unique_head (by decide) hc
    obtain ⟨eq₁,eq₂⟩ := List.cons.inj hu
    rw [←eq₁,←eq₂]
    have b₁ := terminal (z:=18) (m:=31) (r:=[5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10]) (by decide +kernel) (by decide +kernel)
    have num : ([18,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10].foldr (fun x (s : List ℕ × ℕ × ℕ) =>
        let n := 2 ^ (s.1.filter (fun y => decide (y < x))).length
        (x::s.1,n+s.2.1,n+s.2.1+s.2.2)) ([],0,0)).2.2 = 56304475 := by decide +kernel
    have bd : patternDensity [18,32,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10,31] ≤ 2 * patternDensity [18,32,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10] + 56304475 := by
      rw [← num]
      exact b₁
    have ren := order_map (p:=[18,32,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10]) (f:=fun x => min x 31)
      (by decide +kernel) (by decide +kernel)
    change patternDensity [18,32,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10] ≤ patternDensity [18,31,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10] at ren
    rw [← reverse_score [18,31,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10]] at ren
    change patternDensity [18,32,5,26,13,21,8,29,3,16,24,11,19,6,27,1,14,22,9,30,17,4,25,12,20,7,28,15,2,23,10] ≤ patternDensity [10,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,31,18] at ren
    have src : [10,23,2,15,28,7,20,12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,31,18] ∈ candidates 31 [12,25,4,17,30,9,22,14,1,27,6,19,11,24,16,3,29,8,21,13,26,5,18,10,23,2,15,28,7,20] := by
      refine List.mem_flatMap.mpr ⟨22,by decide +kernel,List.mem_map.mpr ⟨24,by decide +kernel,?_⟩⟩
      rfl
    have end₁ := ren.trans (opt _ src (by decide +kernel))
    have fin₁ := bd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 end₁) 56304475)
    exact fin₁.trans (by decide)

/-- The increment only needs to beat both budgets. -/
theorem bridge {m K : ℕ} (hm : 2 ≤ m)
    (old : ∀ (x y : ℕ) (b c : List ℕ), (row m).IsRotated (x::(b ++ y::c)) →
      3 ≤ b.length + Nat.dist x y)
    (dense : 4 * patternDensity (row m) + 3 * 2^m < 4 * patternDensity (row (m+1)))
    (grow : K < patternDensity (row (m+1)))
    (near : ∀ t ∈ candidates (m+1) (row m), ∀ z r,
      t = z::(m+1)::(r ++ [m]) ∨ t = m::(r ++ [m+1,z]) → patternDensity t ≤ K)
    (en : 2 * patternDensity (row m) ≤ patternDensity (row (m+1))) :
    ∀ (x y : ℕ) (b c : List ℕ), (row (m+1)).IsRotated (x::(b ++ y::c)) →
      3 ≤ b.length + Nat.dist x y := by
  intro x y b c rot
  have hm1 := next_optimal (m+1) (by omega)
  rw [Nat.add_sub_cancel] at hm1
  have ht := hm1.1
  have hp := row_perm (m+1)
  have hrot := perm_of_rot rot
  have hne : x ≠ y := by
    intro he
    apply (List.nodup_cons.mp hrot.2.1).1
    simp [he]
  have hx := (hrot.2.2 x (by simp)).2
  have hy := (hrot.2.2 y (by simp)).2
  by_contra! hbad
  have impossible (v : ℕ) (hv : v < m+1) (hd : b.length + (m+1-v) ≤ 2)
      (hs : ((row (m+1)).IsRotated ((m+1)::(b ++ v::c))) ∨
        ((row (m+1)).IsRotated (v::(b ++ (m+1)::c)))) : False := by
    rcases cut_cases hv hd hs with ⟨a,d,h⟩|⟨q,h⟩|⟨z,r,h|h⟩
    · have := visible_budget hm ht hp hv hd h
      omega
    · have := at_end hm ht hp h
      omega
    · exact (not_lt_of_ge (near _ ht z r (Or.inl h))) grow
    · exact (not_lt_of_ge (near _ ht z r (Or.inr h))) grow
  by_cases ex : x = m+1
  · subst x
    exact impossible y (by omega) (by unfold Nat.dist at hbad; omega) (Or.inl rot)
  by_cases ey : y = m+1
  · subst y
    exact impossible x (by omega) (by unfold Nat.dist at hbad; omega) (Or.inr rot)
  have hr := (erase_peak ht).trans (rotated_filter rot (· != m+1))
  simp only [List.filter_cons,List.filter_append, bne_iff_ne.mpr ex, bne_iff_ne.mpr ey,if_true] at hr
  have := old _ _ _ _ hr
  have := List.length_filter_le (fun z : ℕ => z != m+1) b
  omega

theorem main : H1 → H2 → OMA.R_oeis_a371823_R2.H1 := by
  intro lb ub
  let data : List (ℕ × ℕ × ℕ) := [
      (0,1,3), (1,0,5), (0,3,9), (0,2,16), (2,0,29),
      (0,5,55), (0,7,110), (6,0,222), (3,6,453), (4,0,936),
      (0,8,1926), (0,11,3930), (10,0,8077), (6,0,16526), (0,5,34176),
      (6,15,70112), (2,7,146520), (7,0,298400), (0,13,612217), (0,18,1259069),
      (16,0,2597216), (8,0,5319690), (0,6,10877945), (9,0,22293586), (0,9,45217501),
      (8,0,92045151), (25,4,187591520), (11,0,382592031), (0,26,781364493), (23,0,1593407718),
      (12,0,3246000000)]
  let R := fun i : ℕ => (data.take (i-1)).foldl (fun (a : List ℕ × ℕ) c =>
    let t := insertAt c.1 (a.1.length+1) a.1
    (t.drop c.2.1 ++ t.take c.2.1, c.2.2)) ([1],2)
  let loc := (0,0) :: data.map (fun c => (c.1,c.2.1))
  have certified : ∀ n : ℕ, 2 ≤ n → n ≤ 32 → (R n).1 ∈ candidates n (R (n-1)).1 := by
    have ok : (List.range 33).all (fun j =>
        let par := (R (j-1)).1
        let c := (loc.getD (j-1) (0,0))
        let ins := insertAt c.1 j par
        decide (j < 2 ∨ (c.1 ≤ par.length ∧ c.2 < ins.length ∧
          ins.drop c.2 ++ ins.take c.2 = (R j).1))) = true := by
      unfold R loc data
      decide +kernel
    intro n hn en
    have h := of_decide_eq_true (List.all_eq_true.mp ok n (List.mem_range.mpr (by omega)))
    obtain ⟨le,lt,e⟩ := h.resolve_left (by omega)
    exact List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le le),
      List.mem_map.mpr ⟨_, List.mem_range.mpr lt,e⟩⟩
  have small : ∀ n, 1 ≤ n → n ≤ 31 → row n = (R n).1 := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => intro; rfl
    | succ n hn ih =>
      intro e
      have hc := certified (n+1) (by omega) (by omega)
      have low := lb (n+1) (by omega) (by omega)
      have cap := ub.1 (n+1) (by omega) e
      change (R (n+1)).2 ≤ patternDensity (R (n+1)).1 at low
      change ∀ u ∈ candidates (n+1) (R n).1, u ≠ (R (n+1)).1 → patternDensity u ≤ (R (n+1)).2 ∧
        (patternDensity u = (R (n+1)).2 → ¬ List.Lex (· < ·) u (R (n+1)).1) at cap
      rw [Nat.add_sub_cancel] at hc
      rw [← ih (by omega)] at hc cap
      have opt := next_opt (n+1) (row n)
      have ng := opt.2 _ hc
      have eq : nextRow (n+1) (row n) = (R (n+1)).1 := by
        by_contra ne
        have mx := cap _ opt.1 ne
        apply ne
        rcases ng with h|⟨h,no⟩
        · exact False.elim ((not_lt_of_ge (mx.1.trans low)) h)
        apply le_antisymm
        · exact le_of_not_gt fun hl => no ((List.lt_iff_lex_lt _ _).mp hl)
        · exact le_of_not_gt fun hl => mx.2 (le_antisymm mx.1 (low.trans_eq h)) ((List.lt_iff_lex_lt _ _).mp hl)
      cases n with
      | zero => omega
      | succ n => exact eq
  have cap31 : patternDensity (row 31) ≤ 1623000000 := by
    rw [small 31 (by decide) (by decide)]
    exact ub.2
  have low32 : 3246000000 ≤ patternDensity (row 32) := by
    have mem := certified 32 (by decide) (by decide)
    rw [← small 31 (by decide) (by decide)] at mem
    exact (lb 32 (by decide) (by decide)).trans ((next_optimal 32 (by decide)).2 _ mem)
  have old : ∀ x y b c, (row 31).IsRotated (x::(b ++ y::c)) →
      3 ≤ b.length + Nat.dist x y := by
    rw [small 31 (by decide) (by decide)]
    apply on_circle
    unfold R data
    decide +kernel
  have capOther : ∀ u ∈ candidates 31 (row 30), u ≠ row 31 → patternDensity u ≤ 1593407718 := by
    rw [small 30 (by decide) (by decide), small 31 (by decide) (by decide)]
    intro u hu ne
    exact (ub.1 31 (by decide) (by decide) _ hu ne).1
  have near := near_scores (small 30 (by decide) (by decide))
    (small 31 (by decide) (by decide)) capOther
  have lowNext : 3246000000 ≤ patternDensity (row (31+1)) := low32
  have side := bridge (m:=31) (K:=3243119911) (by decide) old
    (by omega) (by omega) near (by omega)
  have ok : (List.range 32).all (fun n =>
      let q := (R n).1
      decide (n < 7) || q.zipIdx.all (fun xi =>
        ((q.drop (xi.2+1)).take 3).zipIdx.all fun yj =>
          decide (3 ≤ yj.2 + Nat.dist xi.1 yj.1))) = true := by
    unfold R data
    decide +kernel
  refine ⟨by omega,?_⟩
  intro n hn en x y b c cut
  rcases cut with ⟨a,e⟩|⟨rfl,h⟩
  · rcases en.eq_or_lt with h|h
    · subst n
      apply side x y b (c ++ a)
      rw [e]
      simpa using (List.isRotated_append (l:=a) (l':=x::(b ++ y::c)))
    rw [small n (by omega) (by omega)] at e
    have v := List.all_eq_true.mp ok _ (List.mem_range.mpr h)
    simp only [show decide (n < 7) = false by simp;omega,Bool.false_or] at v
    exact linear_of_test _ v x y a b c e
  · exact side x y b c h

end OMA.R_oeis_a371823_R2_H1_R1
