import OMAReductions.R_oeis_a194443_R1_H3_R1

-- Credit: @thematthewdunlop-cpu
-- Source: https://lefttosolve.com/r/59279#reductions/oeis-a194443.R1.lean
-- Staircase comparison motivated by notes 2426604 and 2426689.
-- Common geometric arguments also occur in my other R1 files.
/-
The last row of a dyadic block has only leading-line tips, provided
there are no deep middle exceptions. Tips on either side lower to fresh
tips of the previous block by the staircase comparison. The parity of
the final step and the leading-line calculation exclude the two nearest
layers of the middle. At the two smallest scales the first three shots
suffice to exclude the middle altogether.
-/

open OMA.S_oeis_a194443
namespace NarrowLast

-- An oriented presentation of the undirected edges.
def Active (p : Point) : Prop :=
  p ≠ (0, 0) ∧ p.1 ≤ 2*p.2 ∧ p.2 ≤ 2*p.1

def Turn (u v w : Point) : Prop :=
  ∃ d ∈ branchDirs (v.1-u.1, v.2-u.2), w = (v.1+d.1, v.2+d.2)

def Proposes (S : Finset Edge) (v w : Point) : Prop :=
  Active v ∧ ∃ u, neighbors S v = {u} ∧ Turn u v w

lemma edgeCases (u v : Point) : mkEdge u v = (u,v) ∨ mkEdge u v = (v,u) := by
  unfold mkEdge
  split <;> simp

lemma nbr_iff {S : Finset Edge} {p q : Point} :
    q ∈ neighbors S p ↔ (p,q) ∈ S ∨ (q,p) ∈ S := by
  simp only [neighbors, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨hm, (ha | hb)⟩, h⟩
    · change a = p at ha
      subst a
      simp at h
      subst b
      exact .inl hm
    · change b = p at hb
      subst b
      by_cases hx : a = p
      · subst a
        simp at h
        subst q
        exact .inl hm
      · simp [hx] at h
        subst a
        exact .inr hm
  · rintro (h|h)
    · exact ⟨(p,q), ⟨h, .inl rfl⟩, by simp⟩
    · exact ⟨(q,p), ⟨h, .inr rfl⟩, by by_cases hq : q = p <;> simp [hq]⟩

lemma nbr_mk {S : Finset Edge} {p q : Point} (he : mkEdge p q ∈ S) :
    q ∈ neighbors S p ∧ p ∈ neighbors S q := by
  rw [nbr_iff, nbr_iff]
  rcases edgeCases p q with h|h <;> rw [h] at he <;> tauto

lemma touches {p q v w : Point}
    (h : (p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) :
    (p = v ∧ q = w) ∨ (p = w ∧ q = v) := by
  rcases edgeCases v w with he|he <;> rw [he] at h <;> simp only [Prod.mk.injEq] at h <;> tauto

lemma raw_iff {S : Finset Edge} {e : Edge} :
    e ∈ rawCandidates S ↔ ∃ v w, e = mkEdge v w ∧ Proposes S v w := by
  simp only [rawCandidates, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, -, h⟩
    split at h
    next hh =>
      obtain ⟨hc, ha⟩ := hh
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc
      simp only [hu, Finset.mem_biUnion, Finset.mem_singleton, exists_eq_left,
        Finset.mem_image, List.mem_toFinset] at h
      obtain ⟨d, hd, he⟩ := h
      exact ⟨v, _, he.symm, ha, u, hu, d, hd, rfl⟩
    next => simp at h
  · rintro ⟨v, w, rfl, ha, u, hu, d, hd, rfl⟩
    have hv : v ∈ vertices S := by
      have hm : u ∈ neighbors S v := by rw [hu]; simp
      rw [vertices, Finset.mem_biUnion]
      rcases nbr_iff.mp hm with h|h
      · exact ⟨(v,u), h, by simp⟩
      · exact ⟨(u,v), h, by simp⟩
    refine ⟨v, hv, ?_⟩
    unfold Active at ha
    rw [if_pos (And.intro (Finset.card_eq_one.mpr ⟨_, hu⟩) ha)]
    refine Finset.mem_biUnion.mpr ⟨u, by rw [hu]; simp, ?_⟩
    exact Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr hd, rfl⟩

lemma raw_of_added {S : Finset Edge} {e : Edge} (h : e ∈ addedEdges S) :
    e ∈ rawCandidates S :=
  (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1

lemma add_good {S : Finset Edge} {e : Edge} (hr : e ∈ rawCandidates S)
    (h₀ : e ∉ S) (h₁ : isDiag e = true → oppDiag e ∉ S)
    (h₂ : isDiag e = true → oppDiag e ∉ rawCandidates S) : e ∈ addedEdges S := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr, h₀, ?_⟩, ?_⟩
  · exact fun h => h₁ h.1 h.2
  · exact fun h => h₂ h.1 (Finset.mem_filter.mp h.2).1

lemma stage_mono : Monotone structureAt := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact Finset.empty_subset _
  | succ n => exact Finset.subset_union_left

def DStep (u v : Point) : Prop :=
  (v.1 = u.1+1 ∨ v.1 = u.1-1) ∧ (v.2 = u.2+1 ∨ v.2 = u.2-1)

def AStep (u v : Point) : Prop :=
  (v.1 = u.1 ∧ (v.2 = u.2+1 ∨ v.2 = u.2-1)) ∨
  (v.2 = u.2 ∧ (v.1 = u.1+1 ∨ v.1 = u.1-1))

-- A path ending in a diagonal has odd length, one ending on an axis
-- even length. Each lost unit of forward speed costs at least two in x+y.
def AtTime (n : ℕ) (u v : Point) : Prop :=
  (DStep u v ∧ ∃ t : ℤ, 2*t+1 ≤ n ∧ v.1 ≤ 2*t+1 ∧ v.2 ≤ 2*t+1 ∧
    (v.1+v.2 = 3*t+2 ∨ v.1+v.2 ≤ 3*t)) ∨
  (AStep u v ∧ ∃ t : ℤ, 2*t ≤ n ∧ v.1 ≤ 2*t ∧ v.2 ≤ 2*t ∧
    (v.1+v.2 = 3*t ∨ v.1+v.2 ≤ 3*t-2))

lemma at_mono {n : ℕ} {u v : Point} (h : AtTime n u v) : AtTime (n+1) u v := by
  rcases h with ⟨d,t,ht,hv⟩|⟨a,t,ht,hv⟩
  · exact .inl ⟨d,t,by omega,hv⟩
  · exact .inr ⟨a,t,by omega,hv⟩

lemma bounds {n : ℕ} {u v : Point} (h : AtTime n u v) :
    v.1 ≤ n ∧ v.2 ≤ n ∧ 2*(v.1+v.2) ≤ 3*(n:ℤ)+1 := by
  rcases h with ⟨_,t,ht,hx,hy,hs⟩|⟨_,t,ht,hx,hy,hs⟩ <;> omega

lemma diagonal_turn {u v w : Point} (hd : DStep u v) (h : Turn u v w) :
    AStep v w := by
  obtain ⟨d, hd', rfl⟩ := h
  unfold DStep at hd
  have h₁ : v.1-u.1 ≠ 0 := by omega
  have h₂ : v.2-u.2 ≠ 0 := by omega
  simp [branchDirs, h₁, h₂] at hd'
  rcases hd' with rfl|rfl <;> simp only [AStep] <;> omega

lemma axial_turn {u v w : Point} (ha : AStep u v) (h : Turn u v w) :
    DStep v w := by
  obtain ⟨d, hd, rfl⟩ := h
  rcases ha with ⟨hx,hy⟩|⟨hy,hx⟩
  · simp [branchDirs, hx] at hd
    rcases hd with rfl|rfl <;> unfold DStep <;> constructor <;> first | exact .inl rfl | omega
  · have h₁ : v.1-u.1 ≠ 0 := by omega
    simp [branchDirs, h₁, hy] at hd
    rcases hd with rfl|rfl <;> unfold DStep <;> constructor <;> first | exact .inl rfl | omega

lemma at_next {n : ℕ} {u v w : Point} (ht : AtTime n u v) (h : Turn u v w) :
    AtTime (n+1) v w := by
  rcases ht with ⟨d,t,h₁,h₂,h₃,h₄⟩|⟨a,t,h₁,h₂,h₃,h₄⟩
  · have H := diagonal_turn d h
    refine .inr ⟨H,t+1,?_⟩
    unfold AStep at H
    omega
  · have H := axial_turn a h
    refine .inl ⟨H,t,?_⟩
    unfold DStep at H
    omega

lemma startTime : AtTime 1 (0,0) (1,1) := by
  exact .inl ⟨by unfold DStep; decide, 0, by norm_num⟩

lemma tip_time {p q : Point} (hp : p ≠ (0,0)) (n : ℕ)
    (h : neighbors (structureAt n) p = {q}) : AtTime n q p := by
  have hm : q ∈ neighbors (structureAt n) p := by rw [h]; simp
  induction n using Nat.twoStepInduction generalizing p q with
  | zero => simp [nbr_iff, structureAt] at hm
  | one =>
    simp [nbr_iff, structureAt, seed, mkEdge, ptLe, hp] at hm
    obtain ⟨rfl,rfl⟩ := hm
    exact startTime
  | more n _ ih =>
    by_cases hq : q ∈ neighbors (structureAt (n+1)) p
    · have he : neighbors (structureAt (n+1)) p = {q} := by
        refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hq)
        intro z hz
        rw [← h, nbr_iff]
        exact (nbr_iff.mp hz).imp (fun h₀ => stage_mono (Nat.le_succ _) h₀) (fun h₀ => stage_mono (Nat.le_succ _) h₀)
      exact at_mono (ih hp he hq)
    · have hn : (p,q) ∈ addedEdges (structureAt (n+1)) ∨
          (q,p) ∈ addedEdges (structureAt (n+1)) := by
        rw [nbr_iff] at hq hm
        rw [structureAt,step,Finset.mem_union,Finset.mem_union] at hm
        tauto
      have hex : ∃ v w, ((p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) ∧
          Proposes (structureAt (n+1)) v w := by
        rcases hn with he|he
        · obtain ⟨v,w,hmk,hp'⟩ := raw_iff.mp (raw_of_added he)
          exact ⟨v,w,.inl hmk,hp'⟩
        · obtain ⟨v,w,hmk,hp'⟩ := raw_iff.mp (raw_of_added he)
          exact ⟨v,w,.inr hmk,hp'⟩
      obtain ⟨v,w,hvw,ha,u,hu,ht⟩ := hex
      have u_mem : u ∈ neighbors (structureAt (n+1)) v := by rw [hu]; simp
      rcases touches hvw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have um : u ∈ neighbors (structureAt (n+2)) p :=
          nbr_iff.mpr ((nbr_iff.mp u_mem).imp (fun h₀ => stage_mono (Nat.le_succ _) h₀) (fun h₀ => stage_mono (Nat.le_succ _) h₀))
        rw [h, Finset.mem_singleton] at um
        exact (hq (um ▸ u_mem)).elim
      · exact at_next (ih ha.1 hu u_mem) ht

-- All edges have a source in the wedge and a finite directed history.
def Origin (n : ℕ) (u v : Point) : Prop :=
  (Active u ∨ (u = (0,0) ∧ v = (1,1))) ∧ u.1 < n ∧ u.2 < n ∧
  2*(u.1+u.2) ≤ 3*(n:ℤ)-2 ∧ AtTime n u v

lemma propose_time {n : ℕ} {u v : Point} (h : Proposes (structureAt n) u v) :
    Origin (n+1) u v := by
  obtain ⟨ha,w,hw,ht⟩ := h
  have hc := tip_time ha.1 n hw
  have hb := bounds hc
  exact ⟨.inl ha, by omega, by omega, by omega, at_next hc ht⟩

lemma origin_of_mem (n : ℕ) {e : Edge} (he : e ∈ structureAt n) :
    ∃ u v, e = mkEdge u v ∧ Origin n u v := by
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one =>
    have he' : e = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp he
    exact ⟨_,_,he', .inr ⟨rfl,rfl⟩, by norm_num, by norm_num, by norm_num, startTime⟩
  | more n _ ih =>
    rw [structureAt,step,Finset.mem_union] at he
    rcases he with he|he
    · obtain ⟨u,v,h₀,h₁,h₂,h₃,h₄,ht⟩ := ih he
      exact ⟨u,v,h₀,h₁,by omega,by omega,by omega,at_mono ht⟩
    · obtain ⟨u,v,he',hc⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨u,v,he',propose_time hc⟩

lemma nbr_origin {n : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt n) p) :
    Origin n p q ∨ Origin n q p := by
  rcases nbr_iff.mp h with he|he
  · obtain ⟨u,v,h₀,hv⟩ := origin_of_mem n he
    rcases touches (.inl h₀) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hv
    · exact .inr hv
  · obtain ⟨u,v,h₀,hv⟩ := origin_of_mem n he
    rcases touches (.inr h₀) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hv
    · exact .inr hv

lemma point_bound {n : ℕ} {p q : Point} (h : q ∈ neighbors (structureAt n) p) :
    2*(p.1+p.2) ≤ 3*(n:ℤ)+1 := by
  rcases nbr_origin h with h'|h'
  · have := h'.2.2.2.1
    omega
  · exact (bounds h'.2.2.2.2).2.2

def front (t : ℕ) (i : ℤ) : Point := (t+i, 2*(t:ℤ)-i)

def apex (t : ℕ) (i : ℤ) : Point := (t+i+1, 2*(t:ℤ)-i+1)

-- At time zero use a virtual exposed seed.
def Hot (t : ℕ) (i : ℤ) : Prop :=
  if t = 0 then i = 0
  else Active (front t i) ∧ (neighbors (structureAt (2*t)) (front t i)).card = 1

lemma hot_bounds {t : ℕ} {i : ℤ} (h : Hot t i) : 0 ≤ i ∧ i ≤ (t:ℤ) := by
  unfold Hot at h
  split at h
  · omega
  · simp only [Active, front] at h
    omega

lemma hot_apex {t : ℕ} {i : ℤ} (h : Hot t i) : Active (apex t i) := by
  have := hot_bounds h
  simp only [Active,apex,Ne,Prod.mk.injEq]
  omega

lemma far_proposal {p q : Point} {n : ℕ} (hn : n ≠ 0)
    (hs : 3*(n:ℤ)+1 < 2*(p.1+p.2)) (h : q ∈ neighbors (structureAt (n+1)) p) :
    Proposes (structureAt n) q p := by
  have h₀ : q ∉ neighbors (structureAt n) p := fun hm => by
    have := point_bound hm
    omega
  have he : (p,q) ∈ addedEdges (structureAt n) ∨ (q,p) ∈ addedEdges (structureAt n) := by
    rw [nbr_iff] at h h₀
    have hn' : structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
      cases n with
      | zero => contradiction
      | succ n => rfl
    rw [hn', Finset.mem_union, Finset.mem_union] at h
    tauto
  have hex : ∃ v w, ((p,q) = mkEdge v w ∨ (q,p) = mkEdge v w) ∧
      Proposes (structureAt n) v w := by
    rcases he with he|he
    · obtain ⟨v,w,hmk,hp⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨v,w,.inl hmk,hp⟩
    · obtain ⟨v,w,hmk,hp⟩ := raw_iff.mp (raw_of_added he)
      exact ⟨v,w,.inr hmk,hp⟩
  obtain ⟨v,w,hvw,ha⟩ := hex
  rcases touches hvw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have := (propose_time ha).2.2.2.1
    omega
  · exact ha

lemma front_in {p q : Point} {t : ℕ} (hs : p.1 + p.2 = 3*(t:ℤ))
    (h : q ∈ neighbors (structureAt (2*t)) p) :
    (p.1 = q.1+1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2+1) := by
  rcases nbr_origin h with ⟨_,_,_,hu,_⟩|⟨_,_,_,hv,ht⟩
  · omega
  · rcases ht with ⟨_,r,hr,_,_,hd⟩|⟨ha,_⟩
    · omega
    · unfold AStep at ha
      omega

lemma front_turn {p q : Point}
    (h : (p.1 = q.1+1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2+1)) :
    Turn q p (p.1+1,p.2+1) := by
  refine ⟨(1,1),?_,rfl⟩
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> simp [branchDirs,hx,hy]

lemma hot_proposal {t : ℕ} {i : ℤ} (ht : t ≠ 0) (h : Hot t i) :
    Proposes (structureAt (2*t)) (front t i) (apex t i) := by
  rw [Hot, if_neg ht] at h
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h.2
  have hm : u ∈ neighbors (structureAt (2*t)) (front t i) := by rw [hu]; simp
  exact ⟨h.1, u, hu, front_turn (front_in (by simp only [front]; omega) hm)⟩

lemma off_front {n : ℕ} {p q : Point} (hs : 3*(n:ℤ)+1 < 2*(p.1+p.2)) :
    mkEdge q p ∉ structureAt n := by
  intro he
  have := point_bound (nbr_mk he).2
  omega

lemma no_cross_far {n : ℕ} {p q : Point}
    (hp : 3*(n:ℤ)+1 < 2*(p.1+p.2)) (hq : 3*(n:ℤ)+1 < 2*(q.1+q.2)) :
    mkEdge p q ∉ rawCandidates (structureAt n) := by
  intro he
  obtain ⟨v,w,he',h⟩ := raw_iff.mp he
  have hs := (propose_time h).2.2.2.1
  have h' : (p,q) = mkEdge v w ∨ (q,p) = mkEdge v w := by
    rw [← he']
    rcases edgeCases p q with h₀|h₀ <;> simp [h₀]
  rcases touches h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

lemma newly {n : ℕ} {e : Edge} (hn : n ≠ 0) (h : e ∈ addedEdges (structureAt n)) :
    e ∈ structureAt (n+1) := by
  cases n with
  | zero => contradiction
  | succ n => exact Finset.mem_union_right _ h

lemma opp_ne (x y : ℤ) :
    oppDiag (mkEdge (x,y) (x+1,y+1)) = mkEdge (x,y+1) (x+1,y) := by
  have hm : mkEdge (x,y) (x+1,y+1) = ((x,y),(x+1,y+1)) := by
    simp [mkEdge,ptLe]
  rw [hm]
  rfl

lemma hot_edge {t : ℕ} {i : ℤ} (h : Hot t i) :
    mkEdge (front t i) (apex t i) ∈ structureAt (2*t+1) := by
  by_cases ht : t = 0
  · simp [Hot,ht] at h
    subst t i
    exact Finset.mem_singleton_self _
  apply newly (by omega)
  apply add_good (raw_iff.mpr ⟨_,_,rfl,hot_proposal ht h⟩)
  · apply off_front
    simp only [apex]
    omega
  · intro _
    unfold front apex
    rw [opp_ne]
    apply off_front
    dsimp
    omega
  · intro _
    unfold front apex
    rw [opp_ne]
    apply no_cross_far <;> dsimp <;> omega

lemma odd_front {t : ℕ} {p q : Point} (hs : p.1+p.2 = 3*(t:ℤ)+2)
    (h : q ∈ neighbors (structureAt (2*t+1)) p) :
    ∃ i, p = apex t i ∧ q = front t i ∧ Hot t i := by
  by_cases ht : t = 0
  · subst t
    simp [nbr_iff, structureAt,seed,mkEdge,ptLe] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num at hs
    · exact ⟨0,by norm_num [apex],by norm_num [front],by simp [Hot]⟩
  have ha := far_proposal (n:=2*t) (by omega) (by omega) h
  have ⟨_,_,_,hq,htime⟩ := propose_time ha
  have hd : p.1 = q.1+1 ∧ p.2 = q.2+1 := by
    rcases htime with ⟨hD,_⟩|⟨hA,_⟩
    · unfold DStep at hD
      omega
    · unfold AStep at hA
      omega
  have he : q = front t (q.1 - t) := by ext <;> simp only [front] <;> omega
  refine ⟨q.1-t, by ext <;> simp only [apex] <;> omega, he, ?_⟩
  rw [Hot, if_neg ht, ← he]
  obtain ⟨ha', u, hu, -⟩ := ha
  exact ⟨ha',Finset.card_eq_one.mpr ⟨_,hu⟩⟩

lemma apex_neighbors {t : ℕ} {i : ℤ} (h : Hot t i) :
    neighbors (structureAt (2*t+1)) (apex t i) = {front t i} := by
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr (nbr_mk (hot_edge h)).2)
  intro q hq
  obtain ⟨j, hj, rfl, _⟩ := odd_front (by simp only [apex]; omega) hq
  have : i = j := by
    simp only [apex,Prod.mk.injEq] at hj
    omega
  simp [this]

lemma apex_sends {t : ℕ} {i : ℤ} {p : Point} (h : Hot t i)
    (ht : p = ((apex t i).1+1, (apex t i).2) ∨ p = ((apex t i).1, (apex t i).2+1)) :
    apex t i ∈ neighbors (structureAt (2*(t+1))) p := by
  have hr : Proposes (structureAt (2*t+1)) (apex t i) p := by
    refine ⟨hot_apex h, front t i, apex_neighbors h, ?_⟩
    rcases ht with rfl|rfl
    · exact ⟨(1,0), by simp [branchDirs,apex,front],by simp⟩
    · exact ⟨(0,1), by simp [branchDirs,apex,front],by simp⟩
  have hfalse : isDiag (mkEdge (apex t i) p) ≠ true := by
    rcases edgeCases (apex t i) p with h'|h' <;>
      rw [h'] <;> rcases ht with rfl|rfl <;> simp [isDiag]
  rw [show 2*(t+1) = 2*t+1+1 by omega]
  apply (nbr_mk (p:=apex t i) (q:=p) ?_).2
  apply newly (by omega)
  apply add_good (raw_iff.mpr ⟨_,_,rfl,hr⟩) _ (fun hd => (hfalse hd).elim)
    (fun hd => (hfalse hd).elim)
  apply off_front
  rcases ht with rfl|rfl <;> simp only [apex] <;> omega

lemma even_front (t : ℕ) (i : ℤ) (q : Point) :
    q ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) ↔
      (q = apex t (i-1) ∧ Hot t (i-1)) ∨ (q = apex t i ∧ Hot t i) := by
  constructor
  · intro h
    have hp := front_in (by simp only [front]; omega) h
    have hh : q ∈ neighbors (structureAt (2*t+1+1)) (front (t+1) i) := by
      rwa [show 2*t+1+1 = 2*(t+1) by omega]
    have hc := far_proposal (n:=2*t+1) (by omega) (by simp only [front]; omega) hh
    obtain ⟨_, u, hu, -⟩ := hc
    have hm : u ∈ neighbors (structureAt (2*t+1)) q := by rw [hu]; simp
    have hq : q.1+q.2 = 3*(t:ℤ)+2 := by
      simp only [front] at hp
      omega
    obtain ⟨j, rfl, _, hj⟩ := odd_front hq hm
    simp only [apex, front] at hp
    rcases hp with hp|hp
    · have he : j = i-1 := by omega
      exact .inl ⟨by rw [he], he ▸ hj⟩
    · have he : j = i := by omega
      exact .inr ⟨by rw [he], he ▸ hj⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact apex_sends h (.inl (by ext <;> simp only [apex,front] <;> omega))
    · exact apex_sends h (.inr (by ext <;> simp only [apex,front] <;> omega))

lemma apex_ne (t : ℕ) (i : ℤ) : apex t (i-1) ≠ apex t i := by
  simp only [Ne,apex,Prod.mk.injEq]
  omega

lemma west {t : ℕ} {i : ℤ} (hl : Hot t (i-1)) (hr : ¬Hot t i) :
    neighbors (structureAt (2*(t+1))) (front (t+1) i) = {apex t (i-1)} := by
  ext q
  simp [even_front,hl,hr]

lemma south {t : ℕ} {i : ℤ} (hl : ¬Hot t (i-1)) (hr : Hot t i) :
    neighbors (structureAt (2*(t+1))) (front (t+1) i) = {apex t i} := by
  ext q
  simp [even_front,hl,hr]

lemma hot_succ (t : ℕ) (i : ℤ) : Hot (t+1) i ↔ (Hot t (i-1) ↔ ¬Hot t i) := by
  rw [Hot, if_neg (Nat.succ_ne_zero t)]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h
    constructor
    · intro hl hr
      have he : apex t (i-1) ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) :=
        (even_front t i _).mpr (.inl ⟨rfl, hl⟩)
      have hn : apex t i ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) :=
        (even_front t i _).mpr (.inr ⟨rfl, hr⟩)
      rw [hu, Finset.mem_singleton] at he hn
      exact apex_ne t i (he.trans hn.symm)
    · intro hr
      have hm : u ∈ neighbors (structureAt (2*(t+1))) (front (t+1) i) := by rw [hu]; simp
      simp [even_front,hr] at hm
      exact hm.2
  · intro hx
    by_cases hr : Hot t i
    · have hl : ¬ Hot t (i-1) := fun h => hx.mp h hr
      have := hot_bounds hr
      refine ⟨?_, Finset.card_eq_one.mpr ⟨_,south hl hr⟩⟩
      simp only [Active,Ne,front,Prod.mk.injEq]
      omega
    · have hl := hx.mpr hr
      have := hot_bounds hl
      refine ⟨?_, Finset.card_eq_one.mpr ⟨_,west hl hr⟩⟩
      simp only [Active,Ne,front,Prod.mk.injEq]
      omega

-- Two applications of Pascal's recurrence cancel the middle term.
lemma hot_two (t : ℕ) (i : ℤ) : Hot (t+2) i ↔ (Hot t (i-2) ↔ ¬ Hot t i) := by
  rw [hot_succ,hot_succ,hot_succ,show i-1-1 = i-2 by omega]
  tauto

lemma hot_double (t : ℕ) (i : ℤ) : Hot (2*t) (2*i) ↔ Hot t i := by
  induction t generalizing i with
  | zero => simp [Hot]
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, hot_two, show 2*i-2 = 2*(i-1) by omega,
      ih,ih, hot_succ]

lemma cold_odd (t : ℕ) (i : ℤ) : ¬ Hot (2*t) (2*i+1) := by
  induction t generalizing i with
  | zero =>
    simp only [Hot, mul_zero, if_true]
    omega
  | succ t ih =>
    rw [show 2*(t+1) = 2*t+2 by omega, hot_two, show 2*i+1-2 = 2*(i-1)+1 by omega]
    simp [ih]

lemma hot_odd_odd (t : ℕ) (i : ℤ) : Hot (2*t+1) (2*i+1) ↔ Hot t i := by
  rw [hot_succ,show 2*i+1-1 = 2*i by omega,hot_double]
  simp [cold_odd]

lemma hot_left (t : ℕ) : Hot t 0 := by
  induction t with
  | zero => simp [Hot]
  | succ t ih =>
    have hc : ¬Hot t (0-1) := fun h => by have := hot_bounds h; omega
    rw [hot_succ]
    tauto

lemma hot_right (t : ℕ) : Hot t t := by
  induction t with
  | zero => simp [Hot]
  | succ t ih =>
    have hc : ¬Hot t (↑(t+1:ℕ)) := fun h => by have := hot_bounds h; omega
    rw [hot_succ,show (↑(t+1:ℕ):ℤ)-1 = t by omega]
    simp only [hc,ih,not_false_eq_true]

-- The other diagonal starts one unit behind the leading line.
-- It cannot be proposed there, by the two-unit gap for axial steps.
lemma no_opposite (t : ℕ) (x y : ℤ) (hs : x+y+1 = 3*(t:ℤ)) :
    mkEdge (x,y) (x+1,y+1) ∉ rawCandidates (structureAt (2*t)) := by
  intro h
  obtain ⟨v,w,hvw,hp⟩ := raw_iff.mp h
  have hh : ((x,y),(x+1,y+1)) = mkEdge v w := by
    have : mkEdge (x,y) (x+1,y+1) = ((x,y),(x+1,y+1)) := by simp [mkEdge,ptLe]
    exact this.symm.trans hvw
  rcases touches (.inl hh) with ⟨hv,hw⟩|⟨hw,hv⟩
  · subst v w
    obtain ⟨ha,u,hu,ht⟩ := hp
    rcases tip_time ha.1 _ hu with ⟨hd,_⟩|⟨_,r,hr,_,_,h₀⟩
    · have := diagonal_turn hd ht
      simp only [AStep] at this
      omega
    · dsimp at h₀
      omega
  · subst v
    have := (propose_time hp).2.2.2.1
    dsimp at this
    omega

lemma slash_birth {t : ℕ} {x y : ℤ} (ht : t ≠ 0) (hs : x+y+1 = 3*(t:ℤ))
    (hp : Proposes (structureAt (2*t)) (x,y+1) (x+1,y) ∨
        Proposes (structureAt (2*t)) (x+1,y) (x,y+1)) :
    ((x,y+1),(x+1,y)) ∈ structureAt (2*t+1) \ structureAt (2*t) := by
  have h₀ : ((x,y+1),(x+1,y)) ∉ structureAt (2*t) := by
    intro h
    have hm : (x+1,y) ∈ neighbors (structureAt (2*t)) (x,y+1) := nbr_iff.mpr (.inl h)
    have := front_in (by dsimp; omega) hm
    dsimp at this
    omega
  refine Finset.mem_sdiff.mpr ⟨newly (by omega) (add_good ?_ h₀ ?_ ?_), h₀⟩
  · apply raw_iff.mpr
    rcases hp with hp|hp
    · exact ⟨_,_,by simp [mkEdge,ptLe], hp⟩
    · exact ⟨_,_,by simp [mkEdge,ptLe], hp⟩
  · intro _
    change mkEdge (x,y) (x+1,y+1) ∉ structureAt (2*t)
    apply off_front
    dsimp
    omega
  · exact fun _ => no_opposite t x y hs

lemma hot_active {t : ℕ} {i : ℤ} (h : Hot (t+1) i) : Active (front (t+1) i) := by
  rw [Hot, if_neg (Nat.succ_ne_zero t)] at h
  exact h.1

-- A unique arrival from the west gives the southeast diagonal.
lemma fire_west {t : ℕ} {i x y : ℤ} (hl : Hot t (i-1)) (hr : ¬Hot t i)
    (h : front (t+1) i = (x,y+1)) :
    ((x,y+1),(x+1,y)) ∈ structureAt (2*(t+1)+1) \ structureAt (2*(t+1)) := by
  have he := west hl hr
  have ha := hot_active ((hot_succ t i).mpr (by tauto))
  rw [h] at he ha
  simp only [front,Prod.mk.injEq] at h
  apply slash_birth (Nat.succ_ne_zero _) (by omega)
  refine .inl ⟨ha,_,he,(1,-1),?_,by ext <;> simp⟩
  have hx : x - (apex t (i-1)).1 = 1 := by simp only [apex]; omega
  have hy : y+1 - (apex t (i-1)).2 = 0 := by simp only [apex]; omega
  simp [branchDirs, hx, hy]

def liftP (a : ℕ) (p : Point) : Point := (p.1+a,p.2+2*(a:ℤ))

lemma lift_inj (a : ℕ) : Function.Injective (liftP a) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [liftP] using h

lemma lift_surj (a : ℕ) : Function.Surjective (liftP a) := by
  intro p
  exact ⟨(p.1-a,p.2-2*(a:ℤ)),by ext <;> simp [liftP]⟩

def sl (p : Point) : ℤ := p.1-2*p.2

def Tip (n : ℕ) (p q : Point) : Prop :=
  Active p ∧ neighbors (structureAt n) p = {q}

def Row (a h : ℕ) : Prop := ∀ t : ℕ, t < h → Hot (a+t) t

lemma local_row (h : ℕ) : Row 0 h := by
  intro t _
  simpa using hot_right t

lemma dyadic_row (k : ℕ) : Row (2^k) (2^k) := by
  induction k with
  | zero =>
    intro t ht
    rw [pow_zero] at ht
    have : t = 0 := by omega
    subst t
    simpa using hot_left 1
  | succ k ih =>
    intro t ht
    rw [pow_succ] at ht ⊢
    have hw := ih (t/2) (by omega)
    by_cases he : t%2 = 0
    · rw [show 2^k*2+t = 2*(2^k+t/2) by omega,show (t:ℤ) = 2*↑(t/2:ℕ) by omega]
      exact (hot_double _ _).mpr hw
    · rw [show 2^k*2+t = 2*(2^k+t/2)+1 by omega,show (t:ℤ) = 2*↑(t/2:ℕ)+1 by omega]
      exact (hot_odd_odd _ _).mpr hw

lemma wall_front (a t : ℕ) :
    liftP a (2*(t:ℤ),t) = front (a+t) t := by
  ext <;> simp only [liftP,front] <;> omega

lemma wall_apex (a t : ℕ) :
    liftP a (2*(t:ℤ)+1,(t:ℤ)+1) = apex (a+t) t := by
  ext <;> simp only [liftP,apex] <;> omega

lemma wall_west {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    Hot (a+t-1) ((t:ℤ)-1) ∧ ¬Hot (a+t-1) t := by
  have hw := hr (t-1) (by omega)
  rw [show a+(t-1) = a+t-1 by omega, show (↑(t-1:ℕ):ℤ) = t-1 by omega] at hw
  have hx := hr t hm
  rw [show a+t = (a+t-1)+1 by omega,hot_succ] at hx
  exact ⟨hw,hx.mp hw⟩

lemma wall_neighbor {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    neighbors (structureAt (2*(a+t))) (liftP a (2*(t:ℤ),t)) =
      {liftP a (2*(t:ℤ)-1,t)} := by
  have ⟨hl,hx⟩ := wall_west hr t ht hm
  have he := west hl hx
  rw [show a+t-1+1 = a+t by omega] at he
  rw [wall_front,he]
  congr 1
  ext <;> simp only [apex,liftP] <;> omega

lemma lower_time {n : ℕ} {p q : Point} (h : Tip n p q) :
    2*(p.1+p.2) ≤ 3*(n:ℤ)+1 :=
  point_bound (q:=q) (by rw [h.2]; simp)

lemma nbr_le {n m : ℕ} {p q : Point} (hn : n ≤ m) (hm : q ∈ neighbors (structureAt n) p) :
    q ∈ neighbors (structureAt m) p :=
  nbr_iff.mpr ((nbr_iff.mp hm).imp (fun h => stage_mono hn h) (fun h => stage_mono hn h))

lemma spent {n m : ℕ} {p q z : Point} (h : Tip n p q)
    (h₁ : (neighbors (structureAt m) p).card = 1)
    (hz : z ∈ neighbors (structureAt (m+1)) p)
    (hs : 3*(m:ℤ)+1 < 2*(z.1+z.2)) : n ≤ m := by
  by_contra! hlt
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp h₁
  have hm : u ∈ neighbors (structureAt m) p := by rw [hu]; simp
  have hp := nbr_le (show m ≤ n by omega) hm
  have hq := nbr_le (show m+1 ≤ n by omega) hz
  rw [h.2, Finset.mem_singleton] at hp hq
  have hh := point_bound (p:=u) (q:=p) (n:=m) (nbr_iff.mpr (nbr_iff.mp hm).symm)
  subst u z
  omega

lemma front_deadline {m n : ℕ} {i : ℤ} {q : Point}
    (hh : Hot m i) (hm : m ≠ 0) (hp : Tip n (front m i) q) : n = 2*m := by
  have hr := (nbr_mk (hot_edge hh)).1
  have hs := lower_time hp
  rw [Hot, if_neg hm] at hh
  have hl := spent hp hh.2 hr (by simp only [apex]; omega)
  simp only [front] at hs
  omega

lemma apex_deadline {m n : ℕ} {i : ℤ} {q : Point}
    (hh : Hot m i) (hp : Tip n (apex m i) q) : n = 2*m+1 := by
  have hf := apex_sends (p:=((apex m i).1+1, (apex m i).2)) hh (.inl rfl)
  rw [show 2*(m+1) = 2*m+1+1 by omega] at hf
  have hc : (neighbors (structureAt (2*m+1)) (apex m i)).card = 1 :=
    Finset.card_eq_one.mpr ⟨_,apex_neighbors hh⟩
  have hl := spent hp hc (nbr_iff.mpr (nbr_iff.mp hf).symm) (by simp only [apex]; omega)
  have hs := lower_time hp
  simp only [apex] at hs
  omega

lemma lifted_front_tip {a h n t : ℕ} {u : Point}
    (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h) :
    Tip (2*a+n) (liftP a (2*(t:ℤ),t)) (liftP a u) ↔
      n = 2*t ∧ u = (2*(t:ℤ)-1,(t:ℤ)) := by
  rw [wall_front]
  constructor
  · intro hp
    have hs := lower_time hp
    simp only [front] at hs
    have ht : t < h := by omega
    have ha : a+t ≠ 0 := by
      intro he
      have h₀ := hp.1.1
      simp only [front,Ne,Prod.mk.injEq] at h₀
      omega
    have hx := front_deadline (hr t ht) ha hp
    have he := wall_neighbor hr t (by omega) ht
    rw [wall_front, ← hx, hp.2, Finset.singleton_inj] at he
    exact ⟨by omega, lift_inj a he⟩
  · rintro ⟨rfl,rfl⟩
    have he := wall_neighbor hr t (by omega) (by omega)
    rw [wall_front] at he
    rw [show 2*a+2*t = 2*(a+t) by omega]
    refine ⟨?_,he⟩
    have := hr t (by omega)
    rw [Hot, if_neg (by omega : a+t ≠ 0)] at this
    exact this.1

lemma lifted_apex_tip {a h n t : ℕ} {u : Point}
    (hr : Row a h) (hn : n < 2*h) :
    Tip (2*a+n) (liftP a (2*(t:ℤ)+1,(t:ℤ)+1)) (liftP a u) ↔
      n = 2*t+1 ∧ u = (2*(t:ℤ),(t:ℤ)) := by
  rw [wall_apex]
  constructor
  · intro hp
    have hs := lower_time hp
    simp only [apex] at hs
    have ht : t < h := by omega
    have hx := apex_deadline (hr t ht) hp
    have he := apex_neighbors (hr t ht)
    rw [← hx,hp.2,Finset.singleton_inj,←wall_front] at he
    exact ⟨by omega,lift_inj a he⟩
  · rintro ⟨rfl,rfl⟩
    rw [show 2*a+(2*t+1) = 2*(a+t)+1 by omega,wall_front]
    exact ⟨hot_apex (hr t (by omega)),apex_neighbors (hr t (by omega))⟩

-- Relations on endpoint pairs make reflection and translation transparent.
def Good (S : Finset Edge) : Prop := ∀ e ∈ S, e = mkEdge e.1 e.2

def Across (p q : Point) : Point := (p.1,q.2)

def Diag (p q : Point) : Prop := p.1 ≠ q.1 ∧ p.2 ≠ q.2

lemma edge_swap (p q : Point) : mkEdge p q = mkEdge q p := by
  by_cases h : p = q
  · rw [h]
  · unfold mkEdge
    have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra! ht
      exact h (Prod.ext ht.1 ht.2)
    split <;> split <;> first | rfl | (simp [ptLe] at *; omega)

lemma edge_eq {p q u v : Point} (h : mkEdge p q = mkEdge u v) :
    (p = u ∧ q = v) ∨ (p = v ∧ q = u) := by
  apply touches
  rw [← h]
  rcases edgeCases p q with h₀|h₀ <;> simp [h₀]

lemma good_mk (u v : Point) :
    mkEdge u v = mkEdge (mkEdge u v).1 (mkEdge u v).2 := by
  rcases edgeCases u v with h|h
  · nth_rw 2 [h]
    nth_rw 2 [h]
  · nth_rw 2 [h]
    nth_rw 2 [h]
    exact edge_swap _ _

lemma good_at (n : ℕ) : Good (structureAt n) := by
  intro e he
  obtain ⟨u,v,rfl,_⟩ := origin_of_mem _ he
  exact good_mk u v

lemma mem_iff {S : Finset Edge} (hg : Good S) {p q : Point} :
    mkEdge p q ∈ S ↔ q ∈ neighbors S p := by
  constructor
  · exact fun h => (nbr_mk h).1
  · intro h
    rcases nbr_iff.mp h with he|he
    · have hx : (p,q) = mkEdge p q := hg _ he
      rwa [← hx]
    · have hx : (q,p) = mkEdge q p := hg _ he
      rwa [edge_swap,← hx]

lemma raw_pair {S : Finset Edge} (p q : Point) :
    mkEdge p q ∈ rawCandidates S ↔ Proposes S p q ∨ Proposes S q p := by
  rw [raw_iff]
  constructor
  · rintro ⟨v,w,h,hp⟩
    rcases edge_eq h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl hp
    · exact .inr hp
  · rintro (hp|hp)
    · exact ⟨p,q,rfl,hp⟩
    · exact ⟨q,p,edge_swap p q,hp⟩

lemma diagonal_pair (p q : Point) : isDiag (mkEdge p q) = true ↔ Diag p q := by
  rcases edgeCases p q with h|h <;> rw [h] <;> simp [isDiag,Diag,ne_comm]

lemma opposite_pair (p q : Point) :
    oppDiag (mkEdge p q) = mkEdge (Across p q) (Across q p) := by
  rcases edgeCases p q with h|h <;> rw [h]
  · rfl
  · exact edge_swap _ _

lemma free_pair (S : Finset Edge) (p q : Point) :
    mkEdge p q ∈ freeCandidates S ↔ mkEdge p q ∈ rawCandidates S ∧ mkEdge p q ∉ S ∧
      ¬(Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ S) := by
  rw [freeCandidates, Finset.mem_filter, diagonal_pair, opposite_pair]

lemma added_pair (S : Finset Edge) (p q : Point) :
    mkEdge p q ∈ addedEdges S ↔ mkEdge p q ∈ freeCandidates S ∧
      ¬(Diag p q ∧ mkEdge (Across p q) (Across q p) ∈ freeCandidates S) := by
  rw [addedEdges, Finset.mem_filter, diagonal_pair, opposite_pair]

lemma stage_union {n : ℕ} (hn : 0 < n) :
    structureAt (n+1) = structureAt n ∪ addedEdges (structureAt n) := by
  cases n with
  | zero => omega
  | succ => rfl

lemma diag_reverse {p q : Point} (hd : Diag p q) : Diag (Across p q) (Across q p) :=
  ⟨hd.1,Ne.symm hd.2⟩

lemma no_crossing {p q : Point} (hd : Diag p q) (n : ℕ)
    (he : mkEdge p q ∈ structureAt n) :
    mkEdge (Across p q) (Across q p) ∉ structureAt n := by
  intro ho
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one =>
    simp only [structureAt,seed,Finset.mem_singleton] at he ho
    rcases edge_eq he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [Across,mkEdge,ptLe] at ho
  | more n _ ih =>
    rw [stage_union (Nat.succ_pos _),Finset.mem_union,added_pair] at he ho
    rcases he with he|⟨hf,hn⟩
    · rcases ho with ho|⟨hg,_⟩
      · exact ih he ho
      · exact ((free_pair _ _ _).mp hg).2.2 ⟨diag_reverse hd,he⟩
    · rcases ho with ho|⟨hg,_⟩
      · exact ((free_pair _ _ _).mp hf).2.2 ⟨hd,ho⟩
      · exact hn ⟨hd,hg⟩

lemma unit_bound {n : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt n) :
    p.1 ≤ q.1+1 ∧ q.1 ≤ p.1+1 ∧ p.2 ≤ q.2+1 ∧ q.2 ≤ p.2+1 := by
  rcases nbr_origin (nbr_mk he).1 with h|h <;>
    rcases h.2.2.2.2 with ⟨hd,_⟩|⟨ha,_⟩
  all_goals first | (unfold DStep at hd; omega) | (unfold AStep at ha; omega)

lemma separated {a h n : ℕ} {p q : Point} (hr : Row a h) (hn : n ≤ 2*h)
    (hp : sl p ≤ -2) (hq : 0 < sl q) :
    mkEdge (liftP a p) (liftP a q) ∉ structureAt (2*a+n) := by
  intro hm
  have hu := unit_bound hm
  simp only [liftP] at hu
  unfold sl at hp hq
  have hx : q.1 = p.1+1 := by omega
  have hy : q.2 = p.2-1 := by omega
  have hv : p.2 ≤ 2*p.1 ∨ q.2 ≤ 2*q.1 := by
    rcases nbr_origin (nbr_mk hm).1 with hv|hv
    · left
      rcases hv.1 with hv|⟨hv,_⟩
      · have := hv.2.2
        simp only [liftP] at this
        omega
      · simp only [liftP,Prod.mk.injEq] at hv
        omega
    · right
      rcases hv.1 with hv|⟨hv,_⟩
      · have := hv.2.2
        simp only [liftP] at this
        omega
      · simp only [liftP,Prod.mk.injEq] at hv
        omega
  have hs := point_bound (nbr_mk hm).1
  simp only [liftP] at hs
  let t := q.2.toNat
  have ht : (t:ℤ) = q.2 := by dsimp [t]; omega
  have hl : 2*t+1 ≤ n := by omega
  have hh := hot_edge (hr t (by omega))
  have hd : Diag (liftP a p) (liftP a q) := by simp only [liftP,Diag]; omega
  have hb := no_crossing hd _ hm
  have he : Across (liftP a p) (liftP a q) = front (a+t) t := by
    ext <;> simp only [Across,liftP,front] <;> omega
  have hf : Across (liftP a q) (liftP a p) = apex (a+t) t := by
    ext <;> simp only [Across,liftP,apex] <;> omega
  rw [he,hf] at hb
  exact hb (stage_mono (by omega : 2*(a+t)+1 ≤ 2*a+n) hh)

lemma lift_zero (p : Point) : liftP 0 p = p := by simp [liftP]

lemma is_wall {p : Point} (hp : -1 ≤ sl p) (hq : sl p ≤ 0) (hy : p.2 ≤ 2*p.1) :
    (∃ t : ℕ, p = (2*(t:ℤ),(t:ℤ))) ∨ (∃ t : ℕ, p = (2*(t:ℤ)+1,(t:ℤ)+1)) := by
  unfold sl at hp hq
  by_cases he : p.1=2*p.2
  · exact .inl ⟨p.2.toNat,by ext <;> dsimp <;> omega⟩
  · exact .inr ⟨(p.2-1).toNat,by ext <;> dsimp <;> omega⟩

lemma wall_tip {a h n : ℕ} {p u : Point} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hp : -1 ≤ sl p) (hq : sl p ≤ 0) :
    Tip (2*a+n) (liftP a p) (liftP a u) ↔ Tip n p u := by
  by_cases hy : p.2 ≤ 2*p.1
  · rcases is_wall hp hq hy with ⟨t,rfl⟩|⟨t,rfl⟩
    · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
      simp only [lift_zero,mul_zero,zero_add] at he
      exact (lifted_front_tip hr hn hn').trans he.symm
    · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
      simp only [lift_zero,mul_zero,zero_add] at he
      exact (lifted_apex_tip hr hn').trans he.symm
  · constructor
    · intro ht
      have := ht.1.2.2
      simp only [liftP] at this
      omega
    · exact fun ht => (hy ht.1.2.2).elim

lemma turn_shift (a : ℕ) (u v w : Point) :
    Turn (liftP a u) (liftP a v) (liftP a w) ↔ Turn u v w := by
  simp only [Turn,liftP,add_sub_add_right_eq_sub]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  rw [Prod.ext_iff,Prod.ext_iff]
  dsimp
  omega

def Extra (p q : Point) : Prop :=
  (p = (0,0) ∧ q = (-1,1)) ∨ (q = (0,0) ∧ p = (-1,1))

def Same (a n : ℕ) : Prop :=
  ∀ p q : Point, sl p ≤ 0 → sl q ≤ 0 → ¬Extra p q →
    (mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+n) ↔ mkEdge p q ∈ structureAt n)

lemma star_iff {a h n : ℕ} (hr : Row a h) (hn : n < 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ -2) (hy : p.2 ≤ 2*p.1) (q : Point) :
    liftP a q ∈ neighbors (structureAt (2*a+n)) (liftP a p) ↔ q ∈ neighbors (structureAt n) p := by
  rw [← mem_iff (good_at _),← mem_iff (good_at _)]
  by_cases hq : sl q ≤ 0
  · apply hm p q (by omega) hq
    rintro (⟨rfl,_⟩|⟨_,rfl⟩)
    · norm_num [sl] at hp
    · norm_num at hy
  · have hl := separated hr hn.le hp (lt_of_not_ge hq)
    have hs := separated (local_row h) hn.le hp (lt_of_not_ge hq)
    simp only [lift_zero,mul_zero,zero_add] at hs
    exact iff_of_false hl hs

lemma tip_iff {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ 0) (u : Point) :
    Tip (2*a+n) (liftP a p) (liftP a u) ↔ Tip n p u := by
  by_cases hw : -1 ≤ sl p
  · exact wall_tip hr hn hn' hw hp
  have hl : Active (liftP a p) ↔ Active p := by
    unfold sl at hp hw
    simp only [Active,Ne,liftP,Prod.ext_iff]
    omega
  unfold Tip
  rw [hl]
  apply and_congr_right
  intro ha
  have hx := star_iff hr hn' hm (show sl p ≤ -2 by omega) ha.2.2
  constructor
  · intro he
    ext v
    rw [←hx,he,Finset.mem_singleton,Finset.mem_singleton,(lift_inj a).eq_iff]
  · intro he
    ext v
    obtain ⟨w,rfl⟩ := lift_surj a v
    rw [hx,he,Finset.mem_singleton,Finset.mem_singleton,(lift_inj a).eq_iff]

lemma propose_iff {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p : Point} (hp : sl p ≤ 0) (q : Point) :
    Proposes (structureAt (2*a+n)) (liftP a p) (liftP a q) ↔ Proposes (structureAt n) p q := by
  constructor
  · rintro ⟨ha,v,hv,hd⟩
    obtain ⟨u,rfl⟩ := lift_surj a v
    have hh := (tip_iff hr hn hn' hm hp u).mp ⟨ha,hv⟩
    exact ⟨hh.1,u,hh.2,(turn_shift _ _ _ _).mp hd⟩
  · rintro ⟨ha,u,hu,hd⟩
    have hh := (tip_iff hr hn hn' hm hp u).mpr ⟨ha,hu⟩
    exact ⟨hh.1,liftP a u,hh.2,(turn_shift _ _ _ _).mpr hd⟩

lemma raw_match {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0) :
    mkEdge (liftP a p) (liftP a q) ∈ rawCandidates (structureAt (2*a+n)) ↔
      mkEdge p q ∈ rawCandidates (structureAt n) := by
  rw [raw_pair,raw_pair,propose_iff hr hn hn' hm hp,propose_iff hr hn hn' hm hq]

lemma across_shift (a : ℕ) (p q : Point) :
    Across (liftP a p) (liftP a q) = liftP a (Across p q) := rfl

lemma shift_diag (a : ℕ) (p q : Point) : Diag (liftP a p) (liftP a q) ↔ Diag p q := by
  simp [Diag,liftP]

lemma not_extra {p : Point} (ha : Active p) (q : Point) :
    ¬Extra p q ∧ ¬Extra (Across p q) (Across q p) := by
  simp only [Extra,Across,Prod.ext_iff,Active,Ne] at *
  omega

lemma inside_cross {p q : Point} (hp : sl p ≤ -2) {n : ℕ}
    (h : Proposes (structureAt n) p q) :
    sl (Across p q) ≤ 0 ∧ sl (Across q p) ≤ 0 := by
  simp only [sl,Across] at hp ⊢
  rcases (propose_time h).2.2.2.2 with ⟨hd,_⟩|⟨ha,_⟩
  · unfold DStep at hd
    omega
  · unfold AStep at ha
    omega

lemma across_twice (p q : Point) : Across (Across p q) (Across q p) = p := rfl

lemma inside_add {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ -2) (hq : sl q ≤ 0)
    (ha : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ addedEdges (structureAt (2*a+n)) ↔
      mkEdge p q ∈ addedEdges (structureAt n) := by
  obtain ⟨hx,hy⟩ := inside_cross hp ha
  obtain ⟨he,hc⟩ := not_extra ha.1 q
  have hl : sl p ≤ 0 := by omega
  simp only [added_pair, free_pair, across_shift, shift_diag, across_twice,
    raw_match hr hn hn' hm hl hq, raw_match hr hn hn' hm hx hy, hm p q hl hq he,
    hm (Across p q) (Across q p) hx hy hc]

lemma emit_west {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    mkEdge (liftP a (2*(t:ℤ),t)) (liftP a (2*(t:ℤ)+1,(t:ℤ)-1)) ∈
      structureAt (2*a+2*t+1) := by
  obtain ⟨hl,hx⟩ := wall_west hr t ht hm
  let x : ℤ := 2*(t:ℤ)+a
  let y : ℤ := (t:ℤ)-1+2*(a:ℤ)
  have hb := fire_west (x:=x) (y:=y) hl hx
    (by simp only [front,Prod.mk.injEq,x,y]; omega)
  have he : mkEdge (liftP a (2*(t:ℤ),t)) (liftP a (2*(t:ℤ)+1,(t:ℤ)-1)) =
      ((x,y+1),(x+1,y)) := by
    unfold mkEdge
    rw [if_pos]
    · simp only [liftP,x,y,Prod.mk.injEq,true_and,and_true]
      omega
    · simp [ptLe,liftP]
  rw [he,show 2*a+2*t+1 = 2*(a+t-1+1)+1 by omega]
  exact (Finset.mem_sdiff.mp hb).1

lemma wall_fire {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    {p q : Point} (hp : -1 ≤ sl p) (hd : sl p ≤ 0) (hc : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+n+1) := by
  obtain ⟨ha,u,hu,d,hd',rfl⟩ := hc
  have hT : Tip n p u := ⟨ha,hu⟩
  rcases is_wall hp hd ha.2.2 with ⟨t,rfl⟩|⟨t,rfl⟩
  · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    have hm : t < h := by omega
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl
    · rw [wall_front,wall_apex,show 2*a+2*t+1 = 2*(a+t)+1 by omega]
      exact hot_edge (hr t hm)
    · simpa [sub_eq_add_neg] using emit_west hr t (by omega) hm
  · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    have hm : t < h := by omega
    rw [wall_apex,show 2*a+(2*t+1)+1 = 2*(a+t+1) by omega,
      edge_swap,mem_iff (good_at _)]
    apply apex_sends (hr t hm)
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl
    · left
      ext <;> simp only [liftP,apex] <;> omega
    · right
      ext <;> simp only [liftP,apex] <;> omega

lemma left_low {a n : ℕ} {p q : Point} (hp : sl p ≤ 0) (hn : n ≤ 2*a+1)
    (ho : Origin n (liftP a p) (liftP a q)) :
    p = (0,0) ∧ n = 2*a+1 := by
  obtain ⟨ha,_,_,hu,_⟩ := ho
  simp only [sl,liftP,Active,Prod.ext_iff] at hp ha hu ⊢
  omega

lemma empty_start (a : ℕ) (p q : Point) (hp : sl p ≤ 0) (hq : sl q ≤ 0) :
    mkEdge (liftP a p) (liftP a q) ∉ structureAt (2*a) := by
  intro he
  rcases nbr_origin (nbr_mk he).1 with h|h
  · have := (left_low hp (by omega) h).2
    omega
  · have := (left_low hq (by omega) h).2
    omega

lemma first_source {a : ℕ} {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0) (hex : ¬ Extra p q)
    (ho : Origin (2*a+1) (liftP a p) (liftP a q)) : p = (0,0) ∧ q = (1,1) := by
  obtain ⟨rfl,_⟩ := left_low hp le_rfl ho
  have hh : q ≠ (-1,1) := fun h => hex (.inl ⟨rfl,h⟩)
  refine ⟨rfl,?_⟩
  rcases ho.2.2.2.2 with ⟨hd,_⟩|⟨ha,t,ht,hx,hy,hz⟩
  · simp only [DStep,liftP,sl,Ne,Prod.ext_iff] at hh hd hq ⊢
    omega
  · simp only [AStep,liftP,sl] at ha hx hy hz hq
    ext <;> dsimp <;> omega

lemma extra_symm {p q : Point} (h : ¬Extra p q) : ¬Extra q p := fun he => h he.symm

lemma same_one (a : ℕ) : Same a 1 := by
  intro p q hp hq hx
  constructor
  · intro he
    rcases nbr_origin (nbr_mk he).1 with h|h
    · obtain ⟨rfl,rfl⟩ := first_source hp hq hx h
      exact Finset.mem_singleton_self _
    · obtain ⟨rfl,rfl⟩ := first_source hq hp (extra_symm hx) h
      rw [edge_swap]
      exact Finset.mem_singleton_self _
  · intro he
    have hs : mkEdge p q = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp he
    have hf : liftP a (0,0) = front a 0 := by ext <;> simp [liftP,front]
    have hg : liftP a (1,1) = apex a 0 := by ext <;> simp [liftP,apex] <;> omega
    rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [hf,hg]
      exact hot_edge (hot_left a)
    · rw [hf,hg,edge_swap]
      exact hot_edge (hot_left a)

lemma one_match {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) {p q : Point} (hp : sl p ≤ 0) (hq : sl q ≤ 0)
    (ha : Proposes (structureAt n) p q) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+(n+1)) ↔
      mkEdge p q ∈ structureAt (n+1) := by
  by_cases hw : -1 ≤ sl p
  · have hg := wall_fire hr hn hn' hw hp ha
    have hl := wall_fire (local_row h) hn hn' hw hp ha
    simp only [mul_zero,zero_add,lift_zero] at hl
    exact iff_of_true hg hl
  · rw [← Nat.add_assoc, stage_union (show 0 < 2*a+n by omega), stage_union hn,
      Finset.mem_union, Finset.mem_union, hm p q hp hq (not_extra ha.1 q).1,
      inside_add hr hn hn' hm (show sl p ≤ -2 by omega) hq ha]

lemma same_next {a h n : ℕ} (hr : Row a h) (hn : 0 < n) (hn' : n < 2*h)
    (hm : Same a n) : Same a (n+1) := by
  intro p q hp hq hne
  by_cases hc : mkEdge p q ∈ rawCandidates (structureAt n)
  · rcases (raw_pair _ _).mp hc with ha|ha
    · exact one_match hr hn hn' hm hp hq ha
    · rw [edge_swap (liftP a p),edge_swap p]
      exact one_match hr hn hn' hm hq hp ha
  · have hg : mkEdge (liftP a p) (liftP a q) ∉ addedEdges (structureAt (2*a+n)) :=
      fun he => hc ((raw_match hr hn hn' hm hp hq).mp (raw_of_added he))
    have hl : mkEdge p q ∉ addedEdges (structureAt n) := fun he => hc (raw_of_added he)
    rw [← Nat.add_assoc, stage_union (show 0 < 2*a+n by omega), stage_union hn,
      Finset.mem_union, Finset.mem_union, hm p q hp hq hne]
    tauto

lemma same_all {a h : ℕ} (hr : Row a h) (n : ℕ) (hn : n ≤ 2*h) : Same a n := by
  induction n with
  | zero =>
    intro p q hp hq _
    rw [Nat.add_zero]
    exact iff_of_false (empty_start a p q hp hq) (by simp [structureAt])
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n; exact same_one a
    exact same_next hr (by omega) (by omega) (ih (by omega))

lemma from_raw {n : ℕ} {e : Edge} (he : e ∈ structureAt n) :
    e = mkEdge (0,0) (1,1) ∨ ∃ m : ℕ, 0 < m ∧ m < n ∧ e ∈ rawCandidates (structureAt m) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [structureAt] at he
  | one => exact .inl (Finset.mem_singleton.mp he)
  | more n _ ih =>
    rw [stage_union (Nat.succ_pos _),Finset.mem_union] at he
    rcases he with he|he
    · rcases ih he with hs|⟨m,hm,hn,hg⟩
      · exact .inl hs
      · exact .inr ⟨m,hm,by omega,hg⟩
    · exact .inr ⟨_,Nat.succ_pos _,Nat.lt_succ_self _,raw_of_added he⟩

lemma no_extra {n : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt n) : ¬Extra p q := by
  rcases from_raw he with hs|⟨m,_,_,hc⟩
  · rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Extra]
  · rcases (raw_pair _ _).mp hc with ha|ha
    · exact (not_extra ha.1 q).1
    · exact extra_symm (not_extra ha.1 p).1

lemma exterior_offer {h : ℕ} {p q : Point} (he : mkEdge p q ∈ structureAt (2*h))
    (hq : 0 < sl q) :
    ∃ m : ℕ, 0 < m ∧ m < 2*h ∧ -1 ≤ sl p ∧ sl p ≤ 0 ∧ Proposes (structureAt m) p q := by
  rcases from_raw he with hs|⟨m,hm,hn,hc⟩
  · rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [sl] at hq
  rcases (raw_pair _ _).mp hc with ha|ha
  · refine ⟨m,hm,hn,?_,sub_nonpos.mpr ha.1.2.1,ha⟩
    by_contra! hg
    have hs := separated (local_row h) (le_refl (2*h)) (show sl p ≤ -2 by omega) hq
    simp only [lift_zero,mul_zero,zero_add] at hs
    exact hs he
  · have := ha.1.2.1
    unfold sl at hq
    omega

lemma exterior_time {h m : ℕ} {p q : Point} (hn : 0 < m) (hn' : m < 2*h)
    (hp : -1 ≤ sl p) (hd : sl p ≤ 0) (hq : 0 < sl q) (hc : Proposes (structureAt m) p q) :
    3*(m:ℤ) ≤ 2*(p.1+p.2) ∧ 3*(m:ℤ) ≤ 2*(q.1+q.2) := by
  obtain ⟨ha,u,hu,d,hd',rfl⟩ := hc
  have hT : Tip m p u := ⟨ha,hu⟩
  rcases is_wall hp hd ha.2.2 with ⟨t,rfl⟩|⟨t,rfl⟩
  · have he := lifted_front_tip (t:=t) (u:=u) (local_row h) hn hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl <;> dsimp <;> omega
  · have he := lifted_apex_tip (t:=t) (u:=u) (local_row h) hn'
    simp only [lift_zero,mul_zero,zero_add] at he
    obtain ⟨rfl,rfl⟩ := he.mp hT
    simp [branchDirs] at hd'
    rcases hd' with rfl|rfl <;> dsimp <;> omega

lemma outside_match {h a j : ℕ} {p q : Point} (hr : Row a h) (hq : 0 < sl q)
    (he : mkEdge p q ∈ structureAt (2*h)) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+j) ↔ mkEdge p q ∈ structureAt j := by
  obtain ⟨m,hn,hn',hp,hd,hc⟩ := exterior_offer he hq
  have ⟨hx,hy⟩ := exterior_time hn hn' hp hd hq hc
  constructor
  · intro hg
    have ht : m < j := by
      rcases nbr_origin (nbr_mk hg).1 with h₁|h₁ <;>
        have hs := h₁.2.2.2.1 <;> simp only [liftP] at hs <;> omega
    have hf := wall_fire (local_row h) hn hn' hp hd hc
    simp only [lift_zero,mul_zero,zero_add] at hf
    exact stage_mono ht hf
  · intro hl
    have ht : m < j := by
      rcases nbr_origin (nbr_mk hl).1 with h₁|h₁ <;> have hs := h₁.2.2.2.1 <;> omega
    exact stage_mono (show 2*a+m+1 ≤ 2*a+j by omega) (wall_fire hr hn hn' hp hd hc)

lemma first_copy {h a j : ℕ} {p q : Point} (hr : Row a h) (hj : j ≤ 2*h)
    (he : mkEdge p q ∈ structureAt (2*h)) :
    mkEdge (liftP a p) (liftP a q) ∈ structureAt (2*a+j) ↔ mkEdge p q ∈ structureAt j := by
  by_cases hq : sl q ≤ 0
  · by_cases hp : sl p ≤ 0
    · exact same_all hr j hj p q hp hq (no_extra he)
    · rw [edge_swap (liftP a p),edge_swap p]
      exact outside_match hr (lt_of_not_ge hp) (by rwa [edge_swap])
  · exact outside_match hr (lt_of_not_ge hq) he

def Mirror (S : Finset Edge) : Prop :=
  ∀ p q : Point, mkEdge p q ∈ S ↔ mkEdge p.swap q.swap ∈ S

lemma tip_ne {n : ℕ} {v u : Point} (ht : Tip n v u) : u ≠ v := by
  rcases tip_time ht.1.1 _ ht.2 with ⟨hd,_⟩|⟨ha,_⟩
  · rintro rfl
    unfold DStep at hd
    omega
  · rintro rfl
    unfold AStep at ha
    omega

lemma swap_turn {u v w : Point} (hne : u ≠ v) (h : Turn u v w) :
    Turn u.swap v.swap w.swap := by
  obtain ⟨d, hd, rfl⟩ := h
  refine ⟨d.swap,?_,rfl⟩
  by_cases hx : v.1-u.1 = 0
  · have hy : v.2-u.2 ≠ 0 := by
      intro hy
      exact hne (Prod.ext (by omega) (by omega))
    simp [branchDirs,hx,hy] at hd ⊢
    rcases hd with rfl|rfl <;> simp
  · by_cases hy : v.2-u.2 = 0
    · simp [branchDirs,hx,hy] at hd ⊢
      rcases hd with rfl|rfl <;> simp
    · simp [branchDirs,hx,hy] at hd ⊢
      rcases hd with rfl|rfl <;> simp

lemma mirror_tip {n : ℕ} (hm : Mirror (structureAt n)) {p q : Point} (ht : Tip n p q) :
    Tip n p.swap q.swap := by
  constructor
  · have ⟨h,hx,hy⟩ := ht.1
    exact ⟨fun he => h (congrArg Prod.swap he),hy,hx⟩
  · ext w
    have hh := hm p w.swap
    rw [Prod.swap_swap,mem_iff (good_at _),mem_iff (good_at _),ht.2,Finset.mem_singleton] at hh
    rw [←hh,Finset.mem_singleton]
    exact ⟨fun h => congrArg Prod.swap h,fun h => congrArg Prod.swap h⟩

lemma mirror_offer {n : ℕ} (hm : Mirror (structureAt n)) {p q : Point}
    (hp : Proposes (structureAt n) p q) : Proposes (structureAt n) p.swap q.swap := by
  obtain ⟨ha,u,hu,hd⟩ := hp
  have hf := mirror_tip hm (p:=p) (q:=u) ⟨ha,hu⟩
  exact ⟨hf.1,u.swap,hf.2,swap_turn (tip_ne (n:=n) ⟨ha,hu⟩) hd⟩

lemma mirror_raw {n : ℕ} (hm : Mirror (structureAt n)) : Mirror (rawCandidates (structureAt n)) := by
  intro p q
  rw [raw_pair,raw_pair]
  constructor <;> exact Or.imp (mirror_offer hm) (mirror_offer hm)

lemma mirror_across {S : Finset Edge} (hm : Mirror S) (p q : Point) :
    mkEdge (Across p q) (Across q p) ∈ S ↔
      mkEdge (Across p.swap q.swap) (Across q.swap p.swap) ∈ S := by
  rw [hm (Across p q) (Across q p),edge_swap]
  rfl

lemma diag_swap (p q : Point) : Diag p.swap q.swap ↔ Diag p q := and_comm

lemma mirror_free {n : ℕ} (hm : Mirror (structureAt n)) :
    Mirror (freeCandidates (structureAt n)) := by
  intro p q
  rw [free_pair,free_pair,mirror_raw hm p q,hm p q,diag_swap,mirror_across hm]

lemma mirror_added {n : ℕ} (hm : Mirror (structureAt n)) :
    Mirror (addedEdges (structureAt n)) := by
  intro p q
  rw [added_pair,added_pair,mirror_free hm p q,diag_swap,mirror_across (mirror_free hm)]

lemma mirror_at (n : ℕ) : Mirror (structureAt n) := by
  induction n using Nat.twoStepInduction with
  | zero => intro p q; simp [structureAt]
  | one =>
    have aux : ∀ p q : Point, mkEdge p q ∈ structureAt 1 → mkEdge p.swap q.swap ∈ structureAt 1 := by
      intro p q hp
      have hs : mkEdge p q = mkEdge (0,0) (1,1) := Finset.mem_singleton.mp hp
      rcases edge_eq hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Finset.mem_singleton_self _
      · rw [edge_swap]; exact Finset.mem_singleton_self _
    exact fun p q => ⟨aux p q,aux p.swap q.swap⟩
  | more n _ ih =>
    intro p q
    rw [stage_union (Nat.succ_pos _),Finset.mem_union, Finset.mem_union, ih p q,
      mirror_added ih p q]

-- At a newly reached tip, the parity of the stage fixes the last step.
def Record (n : ℕ) (p u : Point) : Prop :=
  (∃ t : ℕ, n=2*t ∧ AStep u p ∧ (p.1+p.2)%2 = (t:ℤ)%2) ∨
  (∃ t : ℕ, n=2*t+1 ∧ DStep u p ∧ (p.1+p.2)%2 = (t:ℤ)%2)

lemma record_next {n : ℕ} {p u q : Point} (h : Record n p u) (ht : Turn u p q) :
    Record (n+1) q p := by
  rcases h with ⟨t,rfl,ha,hs⟩|⟨t,rfl,hd,hs⟩
  · have d := axial_turn ha ht
    refine .inr ⟨t,rfl,d,?_⟩
    unfold DStep at d
    omega
  · have a := diagonal_turn hd ht
    refine .inl ⟨t+1,by omega,a,?_⟩
    unfold AStep at a
    omega

def NewTip (n : ℕ) (p u : Point) : Prop :=
  Tip n p u ∧ neighbors (structureAt (n-1)) p = ∅

def Can (n : ℕ) (p u q : Point) : Prop :=
  Tip n p u ∧ Turn u p q ∧ mkEdge p q ∈ freeCandidates (structureAt n)

def Clear (n : ℕ) : Prop :=
  ∀ p u q, Can n p u q → NewTip n p u ∧ Record n p u

lemma record_one {p u : Point} (h : Tip 1 p u) : Record 1 p u := by
  have hm : u ∈ neighbors (structureAt 1) p := by rw [h.2]; simp
  have hp := h.1.1
  simp [nbr_iff,structureAt,seed,mkEdge,ptLe,hp] at hm
  obtain ⟨rfl,rfl⟩ := hm
  exact .inr ⟨0,rfl,by unfold DStep;decide,by norm_num⟩

lemma clear_lift {n : ℕ} (hc : Clear n) {p q : Point}
    (he : mkEdge p q ∈ freeCandidates (structureAt n)) :
    Record (n+1) q p ∨ Record (n+1) p q := by
  have hr := (raw_pair p q).mp ((free_pair _ _ _).mp he).1
  rcases hr with ⟨ha,u,hu,ht⟩|⟨ha,u,hu,ht⟩
  · exact .inl (record_next (hc p u q ⟨⟨ha,hu⟩,ht,he⟩).2 ht)
  · rw [edge_swap] at he
    exact .inr (record_next (hc q u p ⟨⟨ha,hu⟩,ht,he⟩).2 ht)

lemma record_diag {m : ℕ} {p q : Point} (hd : Diag p q)
    (he : Record m q p ∨ Record m p q) :
    (p.1+p.2)%2 = ((m:ℤ)/2)%2 ∧ DStep p q := by
  unfold Diag at hd
  rcases he with (⟨t,hm,ha,_⟩|⟨t,hm,hD,hs⟩)|(⟨t,hm,ha,_⟩|⟨t,hm,hD,hs⟩)
  all_goals first | (unfold AStep at ha; omega) | (unfold DStep at hD ⊢; omega)

lemma free_added {n : ℕ} (hc : Clear n) {p q : Point}
    (he : mkEdge p q ∈ freeCandidates (structureAt n)) :
    mkEdge p q ∈ addedEdges (structureAt n) := by
  refine (added_pair _ _ _).mpr ⟨he,?_⟩
  rintro ⟨hd,hx⟩
  have ⟨hp,hq⟩ := record_diag hd (clear_lift hc he)
  have hh := (record_diag (diag_reverse hd) (clear_lift hc hx)).1
  unfold DStep at hq
  simp only [Across] at hh
  omega

lemma empty_nbr {p : Point} (n : ℕ) : neighbors (structureAt n) p = ∅ ↔
    ∀ q : Point, mkEdge p q ∉ structureAt n := by
  simp only [Finset.eq_empty_iff_forall_notMem,mem_iff (good_at _)]

lemma gained_edge {n : ℕ} (hn : 0 < n) {p q : Point}
    (he : mkEdge p q ∈ structureAt (n+1)) (h₀ : mkEdge p q ∉ structureAt n) :
    mkEdge p q ∈ freeCandidates (structureAt n) := by
  rw [stage_union hn, Finset.mem_union] at he
  exact ((added_pair _ _ _).mp (he.resolve_left h₀)).1

lemma new_record {n : ℕ} (hn : 0 < n) (h : Clear n)
    {p u : Point} (hp : NewTip (n+1) p u) : Record (n+1) p u := by
  obtain ⟨⟨ha,hu⟩,h₀⟩ := hp
  rw [Nat.add_sub_cancel] at h₀
  have hm : mkEdge p u ∈ structureAt (n+1) := (mem_iff (good_at _)).mpr (by rw [hu]; simp)
  have hf := gained_edge hn hm ((empty_nbr _).mp h₀ u)
  rcases (raw_pair p u).mp ((free_pair _ _ _).mp hf).1 with ⟨_,v,hv,_⟩|⟨ha',v,hv,hd⟩
  · rw [h₀] at hv
    simp at hv
  · rw [edge_swap] at hf
    exact record_next (h u v p ⟨⟨ha',hv⟩,hd,hf⟩).2 hd

lemma can_new {n : ℕ} (hn : 0 < n) (h : Clear n)
    {p u q : Point} (hc : Can (n+1) p u q) : NewTip (n+1) p u := by
  obtain ⟨ht,hd,hf⟩ := hc
  refine ⟨ht,?_⟩
  rw [Nat.add_sub_cancel]
  by_contra hne
  have hu : neighbors (structureAt n) p = {u} := by
    have hs : neighbors (structureAt n) p ⊆ ({u} : Finset Point) := by
      rw [←ht.2]
      exact fun _ hv => nbr_le (Nat.le_succ _) hv
    obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have he := Finset.mem_singleton.mp (hs hw)
    exact Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr (he ▸ hw))
  obtain ⟨_,h₀,ho⟩ := (free_pair _ _ _).mp hf
  have he : mkEdge p q ∈ freeCandidates (structureAt n) := by
    apply (free_pair _ _ _).mpr
    refine ⟨(raw_pair _ _).mpr (.inl ⟨ht.1,u,hu,hd⟩),fun he => h₀ (stage_mono (Nat.le_succ _) he),?_⟩
    exact fun H => ho ⟨H.1,stage_mono (Nat.le_succ _) H.2⟩
  exact h₀ (newly hn.ne' (free_added h he))

lemma clear_all (n : ℕ) : Clear n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    intro p u q h
    have he := h.1.2
    simp [neighbors,structureAt] at he
  | one =>
    intro p u q h
    exact ⟨⟨h.1,by simp [structureAt,neighbors]⟩,record_one h.1⟩
  | more n _ ih =>
    intro p u q h
    have hw := can_new (Nat.succ_pos _) ih h
    exact ⟨hw,new_record (Nat.succ_pos _) ih hw⟩

lemma new_tip_record {n : ℕ} {p u : Point} (h : NewTip n p u) : Record n p u := by
  cases n with
  | zero =>
    have := h.1.2
    simp [neighbors,structureAt] at this
  | succ n =>
    by_cases hn : n = 0
    · subst n; exact record_one h.1
    exact new_record (by omega) (clear_all _) h

lemma new_parent {n : ℕ} (hn : 0 < n) {p q : Point}
    (he : q ∈ neighbors (structureAt (n+1)) p)
    (h₀ : neighbors (structureAt n) p = ∅) :
    ∃ u, NewTip n q u ∧ Turn u q p := by
  have hm := (mem_iff (good_at _)).mpr he
  have hf := gained_edge hn hm ((empty_nbr _).mp h₀ q)
  rcases (raw_pair _ _).mp ((free_pair _ _ _).mp hf).1 with ⟨_,u,hu,_⟩|⟨ha,u,hu,ht⟩
  · rw [h₀] at hu; simp at hu
  · rw [edge_swap] at hf
    exact ⟨u,(clear_all n q u p ⟨⟨ha,hu⟩,ht,hf⟩).1,ht⟩

def Middle (h : ℕ) (p : Point) : Prop :=
  2*p.2-p.1 < 3*(h:ℤ) ∧ 2*p.1-p.2 < 3*(h:ℤ)

lemma middle_swap {h : ℕ} {p : Point} (h₀ : Middle h p) : Middle h p.swap := h₀.symm

lemma swap_new {n : ℕ} {p u : Point} (hp : NewTip n p u) : NewTip n p.swap u.swap := by
  refine ⟨mirror_tip (mirror_at _) hp.1, (empty_nbr _).mpr ?_⟩
  intro q
  rw [mirror_at]
  exact (empty_nbr _).mp hp.2 q.swap

lemma odd_record {t : ℕ} {p u : Point} (h : NewTip (2*t+1) p u) :
    DStep u p ∧ (p.1+p.2)%2 = (t:ℤ)%2 := by
  rcases new_tip_record h with ⟨r,hr,_,_⟩|⟨r,hr,hd,hs⟩
  · omega
  · exact ⟨hd,by omega⟩

lemma front_index {h r : ℕ} {p : Point} (hM : Middle h p)
    (hs : p.1+p.2 = 3*(↑(h+r:ℕ):ℤ)) :
    ∃ i : ℤ, r < i ∧ i < h ∧ p = front (h+r) i := by
  unfold Middle at hM
  refine ⟨p.1-↑(h+r:ℕ),by omega,by omega,?_⟩
  ext <;> simp only [front] <;> omega

lemma odd_cap {t : ℕ} {p u : Point} (h : NewTip (2*t+1) p u)
    (hs : p.1+p.2 = 3*(t:ℤ)+2) : p.1 = u.1+1 ∧ p.2 = u.2+1 := by
  have hu : u ∈ neighbors (structureAt (2*t+1)) p := by rw [h.1.2]; simp
  obtain ⟨i,rfl,rfl,_⟩ := odd_front hs hu
  exact ⟨rfl,rfl⟩

lemma cold_power (k : ℕ) (i : ℤ) (hi : 0 < i) (hj : i < (2:ℤ)^k) : ¬Hot (2^k) i := by
  induction k generalizing i with
  | zero => norm_num at hj; omega
  | succ k ih =>
    rw [pow_succ'] at hj ⊢
    by_cases h : i%2 = 0
    · rw [show i=2*(i/2) by omega,hot_double]
      exact ih _ (by omega) (by omega)
    · rw [show i=2*(i/2)+1 by omega]
      exact cold_odd _ _

lemma cold_gap {h : ℕ} (hh : ∃ k : ℕ, h = 2^k) (r : ℕ) (i : ℤ)
    (hi : r < i) (hj : i < h) : ¬Hot (h+r) i := by
  induction r generalizing i with
  | zero =>
    obtain ⟨k,rfl⟩ := hh
    rw [Nat.add_zero]
    exact cold_power k i (by omega) (by exact_mod_cast hj)
  | succ r ih =>
    have hl := ih (i-1) (by omega) (by omega)
    have hr := ih i (by omega) hj
    rw [←Nat.add_assoc,hot_succ]
    tauto

lemma odd_middle_cold {h r : ℕ} (hh : ∃ k : ℕ, h = 2^k) {p u : Point} (hp : Middle h p)
    (ht : Tip (2*(h+r)+1) p u) (hs : p.1+p.2 = 3*(↑(h+r:ℕ):ℤ)+2) : False := by
  have hu : u ∈ neighbors (structureAt (2*(h+r)+1)) p := by rw [ht.2]; simp
  obtain ⟨i,rfl,_,hi⟩ := odd_front hs hu
  simp only [Middle,apex] at hp
  exact cold_gap hh r i (by omega) (by omega) hi

lemma row_power {h : ℕ} (hh : ∃ k : ℕ, h = 2^k) : Row h h := by
  obtain ⟨k,rfl⟩ := hh
  exact dyadic_row k

lemma new_neighbor {n : ℕ} {p u : Point} (ht : NewTip n p u) :
    u ∈ neighbors (structureAt n) p := by rw [ht.1.2]; simp

-- Only the outer two units of the oblique front are used in this census.
def Band (n : ℕ) (p : Point) : Prop := 3*(n:ℤ) ≤ 2*(p.1+p.2)+4

def Last (h : ℕ) : Prop :=
  ∀ p u : Point, NewTip (2*h-1) p u → p.1+p.2=3*(h:ℤ)-1

def Reset (h : ℕ) : Prop :=
  ∀ p u : Point, NewTip (2*h) p u → p.1+p.2=3*(h:ℤ)

lemma last_one : Last 1 := by
  intro p u ht
  have h := new_neighbor ht
  change u ∈ neighbors (structureAt 1) p at h
  have ha := ht.1.1.1
  simp [nbr_iff,structureAt,seed,mkEdge,ptLe,ha] at h
  obtain ⟨rfl,rfl⟩ := h
  norm_num

lemma restore {h : ℕ} (hh : 0<h) (hs : Last h) : Reset h := by
  intro p u ht
  rw [show 2*h=2*(h-1)+1+1 by omega] at ht
  have hem := ht.2
  rw [Nat.add_sub_cancel] at hem
  obtain ⟨v,hv,d,hd,rfl⟩ := new_parent (Nat.succ_pos _) (new_neighbor ht) hem
  have hu : u.1+u.2=3*(↑(h-1:ℕ):ℤ)+2 := by
    have hx := hs u v (by rwa [show 2*h-1=2*(h-1)+1 by omega])
    omega
  obtain ⟨h₁,h₂⟩ := odd_cap hv hu
  simp [branchDirs,h₁,h₂] at hd
  rcases hd with rfl|rfl <;> dsimp <;> omega

lemma corner {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 0<h) (hs : Reset h)
    {p u : Point} (ht : NewTip (2*h) p u) :
    (p=liftP h (0,0) ∧ u=liftP h (0,-1)) ∨
    (p=(liftP h (0,0)).swap ∧ u=(liftP h (0,-1)).swap) := by
  have hx := hs p u ht
  let i := p.1-h
  have hpt : p = front h i := by ext <;> simp only [front,i] <;> omega
  have hc : Hot h i := by
    rw [Hot,if_neg hl.ne',← hpt,ht.1.2]
    exact ⟨ht.1.1,Finset.card_singleton _⟩
  have hr := hot_bounds hc
  have hi : i=0 ∨ i=h := by
    by_contra! hn
    obtain ⟨k,rfl⟩ := hh
    exact cold_power k i (by omega) (by exact_mod_cast (show i < (↑(2^k : ℕ):ℤ) by omega)) hc
  have hu := new_neighbor ht
  rw [hpt,show h=(h-1)+1 by omega] at hu
  unfold i at hi hr hu
  rcases (even_front _ _ _).mp hu with ⟨rfl,ha⟩|⟨rfl,ha⟩
  · have hb := hot_bounds ha
    right
    constructor <;> ext <;>
      simp only [liftP,apex,Prod.fst_swap,Prod.snd_swap] <;> omega
  · have hb := hot_bounds ha
    left
    constructor <;> ext <;> simp only [liftP,apex] <;> omega

lemma lower_fresh {h j : ℕ} (hr : Row h h) (hj : 0<j) (hj' : j<2*h)
    {p u : Point} (hp : sl p ≤ 0)
    (ht : NewTip (2*h+j) (liftP h p) (liftP h u)) : NewTip j p u := by
  refine ⟨(tip_iff hr hj hj' (same_all hr j hj'.le) hp u).mp ht.1, (empty_nbr _).mpr ?_⟩
  intro v he
  have hm := (first_copy (j:=j-1) hr (by omega) (stage_mono (by omega) he)).mpr he
  have hx := (empty_nbr _).mp ht.2 (liftP h v)
  rw [show 2*h+j-1 = 2*h+(j-1) by omega] at hx
  exact hx hm

lemma last_left {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 0<h) (hs : Last h)
    {p u : Point} (hp : 3*(h:ℤ) ≤ 2*p.2-p.1) (ht : NewTip (2*(2*h)-1) p u) :
    p.1+p.2=3*(↑(2*h:ℕ):ℤ)-1 := by
  obtain ⟨q,rfl⟩ := lift_surj h p
  obtain ⟨v,rfl⟩ := lift_surj h u
  rw [show 2*(2*h)-1=2*h+(2*h-1) by omega] at ht
  have hx : sl q ≤ 0 := by simp only [sl,liftP] at hp ⊢; omega
  have hn := hs q v (lower_fresh (row_power hh) (by omega) (by omega) hx ht)
  simp only [liftP]
  omega

lemma last_step {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 0<h) (hs : Last h)
    (hole : ∀ p u : Point, Middle h p → NewTip (2*(2*h)-1) p u → False) : Last (2*h) := by
  intro p u ht
  by_cases hp : 3*(h:ℤ) ≤ 2*p.2-p.1
  · exact last_left hh hl hs hp ht
  by_cases hp' : 3*(h:ℤ) ≤ 2*p.1-p.2
  · rw [add_comm]
    exact last_left hh hl hs hp' (swap_new ht)
  exact (hole p u ⟨lt_of_not_ge hp,lt_of_not_ge hp'⟩ ht).elim

lemma last_band {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 0<h)
    {p u : Point} (hp : Middle h p) (ht : NewTip (2*(2*h)-1) p u)
    (hb : Band (2*(2*h)-1) p) : False := by
  let r := h-1
  have hr : r < h := by unfold r; omega
  have he : r+1=h := by unfold r; omega
  rw [show 2*(2*h)-1=2*(h+r)+1 by omega] at ht hb
  have hm : p.1+p.2=3*(↑(h+r:ℕ):ℤ) := by
    have hu := point_bound (new_neighbor ht)
    have hpar := (odd_record ht).2
    unfold Band at hb
    have hno : p.1+p.2 ≠ 3*(↑(h+r:ℕ):ℤ)+2 := odd_middle_cold hh hp ht.1
    have hor : p.1+p.2=3*(↑(h+r:ℕ):ℤ) ∨ p.1+p.2=3*(↑(h+r:ℕ):ℤ)+1 := by omega
    rcases hor with hor|hor
    · exact hor
    · rw [hor] at hpar
      omega
  obtain ⟨i,hi,hj,_⟩ := front_index hp hm
  omega

-- A directed offer that survives the old-edge and crossing tests.
def Shot (n : ℕ) (p q : Point) : Prop :=
  Proposes (structureAt n) p q ∧ mkEdge p q ∈ freeCandidates (structureAt n)

def Born (n : ℕ) (e : Edge) : Prop := e ∈ structureAt (n+1) ∧ e ∉ structureAt n

lemma shot_fresh {n : ℕ} {p q : Point} (he : Shot n p q) :
    ∃ u, NewTip n p u ∧ Turn u p q := by
  obtain ⟨⟨ha,u,hu,hd⟩,hm⟩ := he
  exact ⟨u,(clear_all n p u q ⟨⟨ha,hu⟩,hd,hm⟩).1,hd⟩

lemma shot_swap {n : ℕ} {p q : Point} (he : Shot n p q) : Shot n p.swap q.swap :=
  ⟨mirror_offer (mirror_at _) he.1,(mirror_free (mirror_at _) _ _).mp he.2⟩

lemma shot_birth {n : ℕ} (hn : 0<n) {p q : Point} (he : Shot n p q) :
    Born n (mkEdge p q) :=
  ⟨newly hn.ne' (free_added (clear_all _) he.2),((free_pair _ _ _).mp he.2).2.1⟩

lemma tip_shot {n : ℕ} (hn : 0<n) {p q : Point} (ht : NewTip (n+1) p q) : Shot n q p := by
  have hem := ht.2
  rw [Nat.add_sub_cancel] at hem
  have hu := new_neighbor ht
  obtain ⟨u,ha,hd⟩ := new_parent hn hu hem
  refine ⟨⟨ha.1.1,u,ha.1.2,hd⟩,?_⟩
  rw [edge_swap]
  exact gained_edge hn ((mem_iff (good_at _)).mpr hu) ((empty_nbr _).mp hem q)

def Sides (h : ℕ) (p q a b : Point) : Prop :=
  (p=liftP h a ∧ q=liftP h b) ∨ (p=(liftP h a).swap ∧ q=(liftP h b).swap)

lemma corner_shot {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 0<h) (hs : Reset h)
    {p q : Point} (he : Shot (2*h) p q) :
    Sides h p q (0,0) (-1,1) ∨ Sides h p q (0,0) (1,1) := by
  obtain ⟨u,ht,d,hd,rfl⟩ := shot_fresh he
  rcases corner hh hl hs ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [branchDirs,liftP] at hd
    rcases hd with rfl|rfl
    · right; left; refine ⟨rfl,?_⟩; ext <;> simp only [liftP] <;> omega
    · left; left; refine ⟨rfl,?_⟩; ext <;> simp only [liftP] <;> omega
  · simp [branchDirs,liftP] at hd
    rcases hd with rfl|rfl
    · right; right; refine ⟨rfl,?_⟩; ext <;> simp only [liftP,Prod.fst_swap,Prod.snd_swap] <;> omega
    · left; right; refine ⟨rfl,?_⟩; ext <;> simp only [liftP,Prod.fst_swap,Prod.snd_swap] <;> omega

def rootPt (t : ℕ) : Point := (2*(t:ℤ),t)

def inPt (t : ℕ) : Point := (2*(t:ℤ)+1,(t:ℤ)-1)

lemma left_in {h j : ℕ} (hr : Row h h) (hj : 0<j) (hj' : j<2*h)
    {p q : Point} (hp : sl p ≤ 0) (hq : 0 < sl q)
    (he : Shot (2*h+j) (liftP h p) (liftP h q)) :
    ∃ t : ℕ, j=2*t ∧ p=rootPt t ∧ q=inPt t := by
  have hc := (propose_iff hr hj hj' (same_all hr j hj'.le) hp q).mp he.1
  have hw : -1 ≤ sl p := by
    by_contra! hx
    have hm := (shot_birth (by omega) he).1
    rw [Nat.add_assoc] at hm
    exact separated hr (by omega : j+1 ≤ 2*h) (by omega : sl p ≤ -2) hq hm
  obtain ⟨ha,u,hu,d,hd,rfl⟩ := hc
  have ht : Tip j p u := ⟨ha,hu⟩
  rcases is_wall hw hp ha.2.2 with ⟨t,rfl⟩|⟨t,rfl⟩
  · have hh := lifted_front_tip (t:=t) (u:=u) (local_row h) hj hj'
    simp only [lift_zero,mul_zero,zero_add] at hh
    obtain ⟨rfl,rfl⟩ := hh.mp ht
    simp [branchDirs] at hd
    refine ⟨t,rfl,rfl,?_⟩
    rcases hd with rfl|rfl
    · simp only [sl] at hq; omega
    · ext <;> simp only [inPt]; omega
  · have hh := lifted_apex_tip (t:=t) (u:=u) (local_row h) hj'
    simp only [lift_zero,mul_zero,zero_add] at hh
    obtain ⟨rfl,rfl⟩ := hh.mp ht
    simp [branchDirs] at hd
    rcases hd with rfl|rfl <;> simp only [sl] at hq <;> omega

lemma neck_in {h j : ℕ} (hr : Row h h) (hj : 0<j) (hj' : j<2*h)
    {p q : Point} (hp : 3*(h:ℤ) ≤ 2*p.2-p.1) (hq : Middle h q)
    (he : Shot (2*h+j) p q) :
    ∃ t : ℕ, j=2*t ∧ p=liftP h (rootPt t) ∧ q=liftP h (inPt t) := by
  obtain ⟨a,rfl⟩ := lift_surj h p
  obtain ⟨b,rfl⟩ := lift_surj h q
  have ha : sl a ≤ 0 := by simp only [sl,liftP] at hp ⊢; omega
  have hb : 0 < sl b := by simp only [Middle,sl,liftP] at hq ⊢; omega
  obtain ⟨t,ht,rfl,rfl⟩ := left_in hr hj hj' ha hb he
  exact ⟨t,ht,rfl,rfl⟩

lemma entrance {h j : ℕ} (hr : Row h h) (hj : 0<j) (hj' : j<2*h)
    {p q : Point} (hp : ¬Middle h p) (hq : Middle h q)
    (he : Shot (2*h+j) p q) :
    ∃ t : ℕ, j=2*t ∧ Sides h p q (rootPt t) (inPt t) := by
  by_cases hl : 3*(h:ℤ) ≤ 2*p.2-p.1
  · obtain ⟨t,ht,hs⟩ := neck_in hr hj hj' hl hq he
    exact ⟨t,ht,.inl hs⟩
  · have hu : 3*(h:ℤ) ≤ 2*p.1-p.2 := le_of_not_gt (fun ha => hp ⟨lt_of_not_ge hl,ha⟩)
    obtain ⟨t,ht,h₁,h₂⟩ := neck_in hr hj hj' hu (middle_swap hq) (shot_swap he)
    exact ⟨t,ht,.inr ⟨by rw [← h₁,Prod.swap_swap],by rw [← h₂,Prod.swap_swap]⟩⟩

lemma shot_middle {h j : ℕ} (hh : ∃ k : ℕ, h=2^k) (hj : 0<j) (hj' : j<2*h)
    {p q : Point} (hq : Middle h q) (he : Shot (2*h+j) p q) :
    (∃ u, Middle h p ∧ NewTip (2*h+j) p u ∧ Turn u p q) ∨
    ∃ t : ℕ, j=2*t ∧ Sides h p q (rootPt t) (inPt t) := by
  by_cases hp : Middle h p
  · obtain ⟨u,ht,hd⟩ := shot_fresh he
    exact .inl ⟨u,hp,ht,hd⟩
  · exact .inr (entrance (row_power hh) hj hj' hp hq he)

def Quiet (h n : ℕ) : Prop :=
  ∀ p u : Point, Middle h p → NewTip n p u → False

lemma quiet1 {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 0<h) (hs : Reset h) :
    Quiet h (2*h+1) := by
  intro p u hp ht
  rcases corner_shot hh hl hs (tip_shot (by omega) ht) with
    (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  all_goals simp only [Middle,liftP,Prod.fst_swap,Prod.snd_swap] at hp; omega

lemma quiet2 {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 0<h) (hs : Reset h) :
    Quiet h (2*h+2) := by
  intro p u hp ht
  rcases shot_middle hh (by omega : 0<1) (by omega) hp (tip_shot (by omega) ht) with
    ⟨v,hu,hv,_⟩|⟨t,he,_⟩
  · exact quiet1 hh hl hs u v hu hv
  · omega

lemma quiet3 {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 1<h) (hs : Reset h)
    {p u : Point} (hp : Middle h p) (ht : NewTip (2*h+3) p u) :
    Sides h p u (3,0) (2,1) := by
  rcases shot_middle hh (by omega : 0<2) (by omega) hp (tip_shot (by omega) ht) with
    ⟨v,hu,hv,_⟩|⟨t,he,hw⟩
  · exact (quiet2 hh (by omega) hs u v hu hv).elim
  · have ht' : t=1 := by omega
    subst t
    rcases hw with h₁|h₁
    · exact .inl h₁.symm
    · exact .inr h₁.symm

lemma last_two : Last 2 := by
  refine last_step (h:=1) ⟨0,rfl⟩ (by decide) last_one ?_
  exact quiet1 ⟨0,rfl⟩ (by decide) (restore (by decide) last_one)

lemma last_four : Last 4 := by
  refine last_step (h:=2) ⟨1,rfl⟩ (by decide) last_two ?_
  intro p u hp ht
  rcases quiet3 (h:=2) ⟨1,rfl⟩ (by decide) (restore (by decide) last_two) hp ht with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Middle,liftP] at hp

lemma promote {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hi : Last h) {p u : Point}
    (ht : NewTip (2*(2*h)-1) p u) :
    p.1+p.2=3*(↑(2*h:ℕ):ℤ)-1 ∨
    (4≤h ∧ Middle h p ∧ ¬Band (2*(2*h)-1) p) := by
  obtain ⟨k,hk⟩ := hh
  have hl : 0<h := hk ▸ pow_pos (by decide) k
  by_cases hx : 3*(h:ℤ) ≤ 2*p.2-p.1
  · exact .inl (last_left ⟨k,hk⟩ hl hi hx ht)
  by_cases hy : 3*(h:ℤ) ≤ 2*p.1-p.2
  · left
    rw [add_comm]
    exact last_left ⟨k,hk⟩ hl hi hy (swap_new ht)
  have hp : Middle h p := ⟨lt_of_not_ge hx,lt_of_not_ge hy⟩
  by_cases h₄ : 4≤h
  · exact .inr ⟨h₄,hp,last_band ⟨k,hk⟩ hl hp ht⟩
  have hm : k<2 := by
    by_contra! hg
    exact h₄ (by rw [hk]; exact Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hg)
  left
  subst h
  interval_cases k
  · exact last_two p u ht
  · exact last_four p u ht

end NarrowLast
open NarrowLast

theorem OMA.solution : OMA.R_oeis_a194443_R1_H3_R1.H2 := by
  intro h hh hi n p u ht
  exact promote hh hi ht
