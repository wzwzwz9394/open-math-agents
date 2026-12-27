import OMAReductions.R_oeis_a194443_R1_H3_R1

-- Credit: @thematthewdunlop-cpu
-- Source: https://lefttosolve.com/r/59279#reductions/oeis-a194443.R1.lean
-- Staircase comparison motivated by notes 2426604 and 2426689.
-- Common geometric arguments also occur in my other R1 files.
/-
Assume the last-row property at 2h−1. The update to time 2h leaves
only the two outside corners able to emit new segments. After the
exceptional edge at each corner, the next two stages have no residual
births. The first wall entry is from (2,1) to (3,0), in coordinates
relative to (h,2h), and likewise on reflection.

At the fifth step (2,−2) is old and (5,1) receives two arrivals. The
other two targets (4,−2) and (5,−1) are fresh. At each diagonal birth
we exclude a pre-existing crossing edge using an empty endpoint. The
last count uses an injective image of a finite list on each side, with
a weak inequality on the second endpoint to cover h = 4.
-/

open OMA.S_oeis_a194443
namespace NarrowStart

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

lemma hot_odd_even (t : ℕ) (i : ℤ) : Hot (2*t+1) (2*i) ↔ Hot t i := by
  rw [hot_succ,show 2*i-1 = 2*(i-1)+1 by omega,hot_double]
  simp [cold_odd]

lemma hot_odd_odd (t : ℕ) (i : ℤ) : Hot (2*t+1) (2*i+1) ↔ Hot t i := by
  rw [hot_succ,show 2*i+1-1 = 2*i by omega,hot_double]
  simp [cold_odd]

lemma hot_all (k : ℕ) (i : ℤ) (hl : 0 ≤ i) (hr : i < (2:ℤ)^k) :
    Hot (2^k-1) i := by
  induction k generalizing i with
  | zero =>
    simp only [Hot, pow_zero,tsub_self,if_true] at *
    omega
  | succ k ih =>
    have ht : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ, show 2^k*2-1 = 2*(2^k-1)+1 by omega]
    rw [pow_succ] at hr
    have h := ih (i/2) (by omega) (by omega)
    by_cases hp : i%2 = 0
    · rw [show i = 2*(i/2) by omega,hot_odd_even]
      exact h
    · rw [show i = 2*(i/2)+1 by omega,hot_odd_odd]
      exact h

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

-- A unique arrival from the south gives the northwest diagonal.
lemma fire_south {t : ℕ} {i x y : ℤ} (hl : ¬Hot t (i-1)) (hr : Hot t i)
    (h : front (t+1) i = (x+1,y)) :
    ((x,y+1),(x+1,y)) ∈ structureAt (2*(t+1)+1) \ structureAt (2*(t+1)) := by
  have he := south hl hr
  have ha := hot_active ((hot_succ t i).mpr (by tauto))
  rw [h] at he ha
  simp only [front,Prod.mk.injEq] at h
  apply slash_birth (Nat.succ_ne_zero _) (by omega)
  refine .inr ⟨ha,_,he,(-1,1),?_,by ext <;> simp⟩
  have hx : x+1 - (apex t i).1 = 0 := by simp only [apex]; omega
  have hy : y - (apex t i).2 = 1 := by simp only [apex]; omega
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

def move (x y : ℤ) (p : Point) : Point := (p.1+x,p.2+y)

def moveEdge (x y : ℤ) (e : Edge) : Edge := (move x y e.1,move x y e.2)

def back (x y : ℤ) (e : Edge) : Edge :=
  ((e.1.1-x,e.1.2-y),(e.2.1-x,e.2.2-y))

lemma move_edge (x y : ℤ) (p q : Point) :
    moveEdge x y (mkEdge p q) = mkEdge (move x y p) (move x y q) := by
  have hh : ptLe (move x y p) (move x y q) = ptLe p q := by
    apply Bool.eq_iff_iff.mpr
    simp [ptLe,move]
  unfold mkEdge
  rw [hh]
  split <;> rfl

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

lemma middle_active {h : ℕ} {p : Point} (hm : Middle h p)
    (hs : 3*(h:ℤ) ≤ p.1+p.2) : Active p := by
  simp only [Middle,Active,Ne,Prod.ext_iff] at *
  omega

lemma swap_new {n : ℕ} {p u : Point} (hp : NewTip n p u) : NewTip n p.swap u.swap := by
  refine ⟨mirror_tip (mirror_at _) hp.1, (empty_nbr _).mpr ?_⟩
  intro q
  rw [mirror_at]
  exact (empty_nbr _).mp hp.2 q.swap

lemma impossible_active {n : ℕ} {p q : Point} (hp : NewTip (n+1) p q)
    {u : Point} (h : u ∈ neighbors (structureAt n) p) : False := by
  have := hp.2
  rw [Nat.add_sub_cancel] at this
  rw [this] at h
  simp at h

lemma empty_off_front {t : ℕ} {p : Point} (hs : 3*(t:ℤ)+1 < 2*(p.1+p.2)) :
    neighbors (structureAt t) p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have := point_bound hq
  omega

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

lemma base_full {h : ℕ} (hh : ∃ k : ℕ, h = 2^k) (i : ℤ) (hi : 0 ≤ i) (hj : i < h) :
    (neighbors (structureAt (2*h)) (front h i)).Nonempty := by
  obtain ⟨k,rfl⟩ := hh
  have hot := hot_all k i hi (by exact_mod_cast hj)
  have hp : 0 < (2:ℕ)^k := by positivity
  have he := (even_front (2^k-1) i _).mpr (Or.inr ⟨rfl,hot⟩)
  rw [Nat.sub_add_cancel hp] at he
  exact ⟨_,he⟩

lemma row_power {h : ℕ} (hh : ∃ k : ℕ, h = 2^k) : Row h h := by
  obtain ⟨k,rfl⟩ := hh
  exact dyadic_row k

lemma new_neighbor {n : ℕ} {p u : Point} (ht : NewTip n p u) :
    u ∈ neighbors (structureAt n) p := by rw [ht.1.2]; simp

def Miss (h : ℕ) (e : Edge) : Prop :=
  back h (2*(h:ℤ)) e ∉ structureAt (2*h) ∧ back (2*(h:ℤ)) h e ∉ structureAt (2*h)

def Residue (h n : ℕ) (e : Edge) : Prop :=
  e ∈ structureAt (n+1) ∧ e ∉ structureAt n ∧ Miss h e

lemma back_pair (x y : ℤ) (p q : Point) :
    back x y (mkEdge p q) = mkEdge (p.1-x,p.2-y) (q.1-x,q.2-y) := by
  simpa only [moveEdge,move,back,sub_eq_add_neg] using move_edge (-x) (-y) p q

lemma gap_miss {h : ℕ} {p q : Point} (hp : Middle h p) (hq : Middle h q) :
    Miss h (mkEdge p q) := by
  unfold Middle at hp hq
  unfold Miss
  rw [back_pair,back_pair]
  constructor <;> intro he
  all_goals
    rcases nbr_origin (nbr_mk he).1 with ho|ho <;>
      have h₁ := ho.1 <;> simp only [Active,Prod.ext_iff] at h₁ <;> omega

lemma copy_parent {h j : ℕ} (hr : Row h h) (hj : 0<j) (hj' : j<2*h)
    {p q : Point} (hp : sl p ≤ 0)
    (he : mkEdge (liftP h p) (liftP h q) ∈ structureAt (2*h+j+1))
    (ho : Proposes (structureAt (2*h+j)) (liftP h p) (liftP h q)) :
    mkEdge p q ∈ structureAt (2*h) := by
  have hc := (propose_iff hr hj hj' (same_all hr j hj'.le) hp q).mp ho
  apply stage_mono (show j+1 ≤ 2*h by omega)
  by_cases hq : sl q ≤ 0
  · apply (same_all hr (j+1) (by omega) p q hp hq (not_extra hc.1 q).1).mp
    rwa [← Nat.add_assoc]
  · have hw : -1 ≤ sl p := by
      by_contra! hh
      rw [Nat.add_assoc] at he
      exact separated hr (by omega : j+1 ≤ 2*h) (by omega : sl p ≤ -2) (lt_of_not_ge hq) he
    simpa only [lift_zero,mul_zero,zero_add] using wall_fire (local_row h) hj hj' hw hp hc

lemma outside_parent {h j : ℕ} (hr : Row h h) (hj : 0<j) (hj' : j<2*h)
    {p q : Point} (hp : 3*(h:ℤ) ≤ 2*p.2-p.1) (he : mkEdge p q ∈ structureAt (2*h+j+1))
    (ho : Proposes (structureAt (2*h+j)) p q) :
    mkEdge (p.1-h,p.2-2*(h:ℤ)) (q.1-h,q.2-2*(h:ℤ)) ∈ structureAt (2*h) := by
  obtain ⟨u,rfl⟩ := lift_surj h p
  obtain ⟨v,rfl⟩ := lift_surj h q
  have hx : sl u ≤ 0 := by simp only [sl,liftP] at hp ⊢; omega
  simpa only [liftP,add_sub_cancel_right] using copy_parent hr hj hj' hx he ho

lemma middle_parent {h n : ℕ} (hh : ∃ k : ℕ, h=2^k) (hn : 2*h<n) (hn' : n<4*h)
    {p q : Point} (he : Residue h n (mkEdge p q)) (ho : Proposes (structureAt n) p q) :
    Middle h p := by
  obtain ⟨j,hj,hj',rfl⟩ : ∃ j : ℕ, 0<j ∧ j<2*h ∧ n=2*h+j :=
    ⟨n-2*h,by omega,by omega,by omega⟩
  have ⟨hm,_,h₁,h₂⟩ := he
  rw [back_pair] at h₁ h₂
  constructor
  · exact lt_of_not_ge (fun hp => h₁ (outside_parent (row_power hh) hj hj' hp hm ho))
  · apply lt_of_not_ge
    intro hp
    apply h₂
    rw [mirror_at]
    exact outside_parent (row_power hh) hj hj' hp ((mirror_at _ p q).mp hm)
      (mirror_offer (mirror_at _) ho)

lemma emitter {h n : ℕ} (hh : ∃ k : ℕ, h=2^k) (hn : 2*h<n) (hn' : n<4*h)
    {e : Edge} (he : Residue h n e) :
    ∃ p q u : Point, e=mkEdge p q ∧ Middle h p ∧ NewTip n p u ∧ Turn u p q := by
  have hx : e ∈ freeCandidates (structureAt n) := by
    obtain ⟨p,q,rfl,_⟩ := origin_of_mem _ he.1
    exact gained_edge (by omega) he.1 he.2.1
  have hr := (Finset.mem_filter.mp hx).1
  obtain ⟨p,q,rfl,ho⟩ := raw_iff.mp hr
  have hp := middle_parent hh hn hn' he ho
  obtain ⟨ha,u,hu,hd⟩ := ho
  exact ⟨p,q,u,rfl,hp,(clear_all n p u q ⟨⟨ha,hu⟩,hd,hx⟩).1,hd⟩

def Last (h : ℕ) : Prop :=
  ∀ p u : Point, NewTip (2*h-1) p u → p.1+p.2=3*(h:ℤ)-1

def Reset (h : ℕ) : Prop :=
  ∀ p u : Point, NewTip (2*h) p u → p.1+p.2=3*(h:ℤ)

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

lemma birth_shot {n : ℕ} (hn : 0<n) {e : Edge} (he : Born n e) :
    ∃ p q, e=mkEdge p q ∧ Shot n p q := by
  have hx : e ∈ freeCandidates (structureAt n) := by
    obtain ⟨p,q,rfl,_⟩ := origin_of_mem _ he.1
    exact gained_edge hn he.1 he.2
  obtain ⟨p,q,rfl,ho⟩ := raw_iff.mp (Finset.mem_filter.mp hx).1
  exact ⟨p,q,rfl,ho,hx⟩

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

def Blank (n : ℕ) (p : Point) : Prop := neighbors (structureAt n) p = ∅

lemma empty_shots {n : ℕ} (hn : 0<n) {p q : Point} (hp : Blank n p) :
    q ∈ neighbors (structureAt (n+1)) p ↔ Shot n q p := by
  constructor
  · intro he
    obtain ⟨u,ha,hd⟩ := new_parent hn he hp
    refine ⟨⟨ha.1.1,u,ha.1.2,hd⟩,?_⟩
    rw [edge_swap]
    exact gained_edge hn ((mem_iff (good_at _)).mpr he) ((empty_nbr _).mp hp q)
  · intro he
    exact (nbr_mk (shot_birth hn he).1).2

lemma blank_step {n : ℕ} (hn : 0<n) {p : Point} (hp : Blank n p)
    (hx : ∀ q, Shot n q p → False) : Blank (n+1) p := by
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun q he => hx q ((empty_shots hn hp).mp he))

lemma only_shot {n : ℕ} (hn : 0<n) {p q : Point} (ha : Active p) (hp : Blank n p)
    (he : Shot n q p) (hx : ∀ u, Shot n u p → u=q) : NewTip (n+1) p q := by
  refine ⟨⟨ha,?_⟩,by rw [Nat.add_sub_cancel]; exact hp⟩
  ext u
  rw [empty_shots hn hp,Finset.mem_singleton]
  exact ⟨hx u,by rintro rfl; exact he⟩

lemma empty_two {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 0<h) (hs : Reset h)
    {p : Point} (hp : Middle h p) (ha : 3*(h:ℤ)<p.1+p.2) : Blank (2*h+2) p := by
  have ho : Blank (2*h) p := empty_off_front (by omega)
  have h₁ : Blank (2*h+1) p := by
    apply blank_step (by omega) ho
    intro q he
    rcases corner_shot hh hl hs he with
      (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    all_goals simp only [Middle,liftP,Prod.fst_swap,Prod.snd_swap] at hp; omega
  apply blank_step (by omega) h₁
  intro q he
  rcases shot_middle hh (by omega : 0<1) (by omega) hp he with
    ⟨v,hq,hv,_⟩|⟨t,he',_⟩
  · exact quiet1 hh hl hs q v hq hv
  · omega

lemma enters_three {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 1<h) (hs : Reset h)
    {p q : Point} (hp : Middle h p) (ht : Shot (2*h+2) q p) :
    Sides h q p (2,1) (3,0) := by
  rcases shot_middle hh (by omega : 0<2) (by omega) hp ht with
    ⟨v,hu,hv,_⟩|⟨t,he,hw⟩
  · exact (quiet2 hh (by omega) hs q v hu hv).elim
  · have ht' : t=1 := by omega
    subst t
    exact hw

lemma transfer_sides {n h : ℕ} {p q u a b c d : Point}
    (ht : NewTip n p u) (he : Sides h p u a b) (hd : Turn u p q)
    (hm : ∀ v, Turn b a v → v=c ∨ v=d) : Sides h p q a c ∨ Sides h p q a d := by
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨v,rfl⟩ := lift_surj h q
    rcases hm v ((turn_shift _ _ _ _).mp hd) with rfl|rfl
    · exact .inl (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
  · have hx := swap_turn (tip_ne ht.1) hd
    rw [Prod.swap_swap,Prod.swap_swap] at hx
    obtain ⟨v,hv⟩ := lift_surj h q.swap
    rw [←hv] at hx
    have heq : q=(liftP h v).swap := by rw [hv,Prod.swap_swap]
    rcases hm v ((turn_shift _ _ _ _).mp hx) with rfl|rfl
    · exact .inl (.inr ⟨rfl,heq⟩)
    · exact .inr (.inr ⟨rfl,heq⟩)

lemma two_turns {a b c d v w : Point}
    (hd : branchDirs (a.1-b.1,a.2-b.2)=[v,w])
    (hc : (a.1+v.1,a.2+v.2)=c) (he : (a.1+w.1,a.2+w.2)=d)
    (q : Point) : Turn b a q ↔ q=c ∨ q=d := by
  unfold Turn
  rw [hd]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
    exists_eq_left,hc,he]

lemma fourth_turn (q : Point) : Turn (2,1) (3,0) q ↔ q=(4,0) ∨ q=(3,-1) :=
  two_turns (v:=(1,0)) (w:=(0,-1)) (by decide) (by decide) (by decide) q

lemma fifth_low (q : Point) : Turn (3,0) (3,-1) q ↔ q=(4,-2) ∨ q=(2,-2) :=
  two_turns (v:=(1,-1)) (w:=(-1,-1)) (by decide) (by decide) (by decide) q

lemma fifth_high (q : Point) : Turn (3,0) (4,0) q ↔ q=(5,1) ∨ q=(5,-1) :=
  two_turns (v:=(1,1)) (w:=(1,-1)) (by decide) (by decide) (by decide) q

lemma sixth_low (q : Point) : Turn (3,-1) (4,-2) q ↔ q=(5,-2) ∨ q=(4,-3) :=
  two_turns (v:=(1,0)) (w:=(0,-1)) (by decide) (by decide) (by decide) q

lemma sixth_high (q : Point) : Turn (4,0) (5,-1) q ↔ q=(6,-1) ∨ q=(5,-2) :=
  two_turns (v:=(1,0)) (w:=(0,-1)) (by decide) (by decide) (by decide) q

def Wave4 (h : ℕ) (p q : Point) : Prop :=
  Sides h p q (3,0) (4,0) ∨ Sides h p q (3,0) (3,-1)

def Wave5 (h : ℕ) (p q : Point) : Prop :=
  (Sides h p q (3,-1) (4,-2) ∨ Sides h p q (3,-1) (2,-2)) ∨
  (Sides h p q (4,0) (5,1) ∨ Sides h p q (4,0) (5,-1))

def Wave6 (h : ℕ) (p q : Point) : Prop :=
  (Sides h p q (4,-2) (5,-2) ∨ Sides h p q (4,-2) (4,-3)) ∨
  (Sides h p q (5,-1) (6,-1) ∨ Sides h p q (5,-1) (5,-2))

lemma leaves_four {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 1<h) (hs : Reset h)
    {p q : Point} (hp : Middle h p) (he : Shot (2*h+3) p q) : Wave4 h p q := by
  obtain ⟨u,ht,hd⟩ := shot_fresh he
  exact transfer_sides ht (quiet3 hh hl hs hp ht) hd (fun v => (fourth_turn v).mp)

lemma enters_four {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 1<h) (hs : Reset h)
    {p q : Point} (hq : Middle h q) (he : Shot (2*h+3) p q) : Wave4 h p q := by
  by_cases hp : Middle h p
  · exact leaves_four hh hl hs hp he
  · obtain ⟨t,ht,_⟩ := entrance (row_power hh) (by omega : 0<3) (by omega) hp hq he
    omega

lemma reverse_sides {h : ℕ} {p q a b : Point} (hs : Sides h p q a b) :
    Sides h q p b a := by
  rcases hs with hs|hs
  · exact .inl hs.symm
  · exact .inr hs.symm

lemma leaves_five {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 1<h) (hs : Reset h)
    {p q : Point} (hp : Middle h p) (he : Shot (2*h+4) p q) : Wave5 h p q := by
  obtain ⟨u,ht,hd⟩ := shot_fresh he
  rcases enters_four hh hl hs hp (tip_shot (by omega) ht) with ht'|ht'
  · exact .inr (transfer_sides ht (reverse_sides ht') hd (fun v => (fifth_high v).mp))
  · exact .inl (transfer_sides ht (reverse_sides ht') hd (fun v => (fifth_low v).mp))

lemma enters_five {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 2<h) (hs : Reset h)
    {p q : Point} (hq : Middle h q) (he : Shot (2*h+4) p q) :
    Wave5 h p q ∨ Sides h p q (4,2) (5,1) := by
  by_cases hp : Middle h p
  · exact .inl (leaves_five hh (by omega) hs hp he)
  · obtain ⟨t,ht,hw⟩ := entrance (row_power hh) (by omega : 0<4) (by omega) hp hq he
    have : t=2 := by omega
    subst t
    exact .inr hw

lemma blank_three {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 1<h) (hs : Reset h)
    {p : Point} (hp : Middle h p) (hb : 3*(h:ℤ)<p.1+p.2)
    (hn : p.1+p.2 ≠ 3*(h:ℤ)+3) : Blank (2*h+3) p := by
  apply blank_step (by omega) (empty_two hh (by omega) hs hp hb)
  intro q he
  rcases enters_three hh hl hs hp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [liftP,Prod.fst_swap,Prod.snd_swap] at hn <;> omega

lemma blank_four {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 1<h) (hs : Reset h)
    {p : Point} (hp : Middle h p) (hb : 3*(h:ℤ)<p.1+p.2)
    (hn : p.1+p.2 ≠ 3*(h:ℤ)+3)
    (hlo : p≠liftP h (3,-1) ∧ p≠(liftP h (3,-1)).swap)
    (hhi : p≠liftP h (4,0) ∧ p≠(liftP h (4,0)).swap) : Blank (2*h+4) p := by
  apply blank_step (by omega) (blank_three hh hl hs hp hb hn)
  intro q he
  rcases enters_four hh hl hs hp he with (⟨_,h⟩|⟨_,h⟩)|(⟨_,h⟩|⟨_,h⟩)
  · exact hhi.1 h
  · exact hhi.2 h
  · exact hlo.1 h
  · exact hlo.2 h

lemma absent_four {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 1<h) (hs : Reset h)
    {p : Point} (hp : Middle h p)
    (hb : p.1+p.2 = 3*(h:ℤ)+1 ∨ p.1+p.2 = 3*(h:ℤ)+5) : Blank (2*h+4) p := by
  apply blank_four hh hl hs hp (by omega) (by omega)
  all_goals
    simp only [Ne,Prod.ext_iff,liftP,Prod.fst_swap,Prod.snd_swap]
    omega

lemma try_shot {n : ℕ} {p q u : Point}
    (ht : NewTip n p u) (hd : Turn u p q) (hn : q≠u)
    (hc : Diag p q → mkEdge (Across p q) (Across q p) ∉ structureAt n) :
    Shot n p q := by
  have hr : Proposes (structureAt n) p q := ⟨ht.1.1,u,ht.1.2,hd⟩
  refine ⟨hr,(free_pair _ _ _).mpr ⟨(raw_pair _ _).mpr (.inl hr),?_,fun h => hc h.1 h.2⟩⟩
  intro he
  exact hn (Finset.mem_singleton.mp (ht.1.2 ▸ (nbr_mk he).1))

lemma local_shot {h n : ℕ} {a b c : Point}
    (ht : NewTip n (liftP h a) (liftP h b)) (hd : Turn b a c) (hn : c≠b)
    (hc : ¬Diag a c ∨ Blank n (liftP h (Across a c)) ∨ Blank n (liftP h (Across c a))) :
    Shot n (liftP h a) (liftP h c) := by
  refine try_shot ht ((turn_shift _ _ _ _).mpr hd) (fun he => hn (lift_inj h he)) ?_
  intro hg
  rcases hc with hc|hc|hc
  · exact (hc ((shift_diag h a c).mp hg)).elim
  · exact (empty_nbr _).mp hc _
  · rw [edge_swap]
    exact (empty_nbr _).mp hc _

lemma start_three {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4≤h) (hs : Reset h) :
    NewTip (2*h+3) (liftP h (3,0)) (liftP h (2,1)) := by
  have hp : Middle h (liftP h (3,0)) := by simp only [Middle,liftP]; omega
  have hb : 3*(h:ℤ)<(liftP h (3,0)).1+(liftP h (3,0)).2 := by simp only [liftP]; omega
  have he := empty_two hh (by omega) hs hp hb
  have hw := emit_west (row_power hh) 1 (by decide) (by omega)
  have hn : Shot (2*h+2) (liftP h (2,1)) (liftP h (3,0)) :=
    (empty_shots (by omega) he).mp (nbr_mk hw).2
  refine only_shot (by omega) (middle_active hp hb.le) he hn ?_
  intro u hu
  rcases enters_three hh (by omega) hs hp hu with ⟨ha,_⟩|⟨_,ha⟩
  · exact ha
  · simp only [Prod.ext_iff,liftP,Prod.fst_swap,Prod.snd_swap] at ha
    omega

lemma shot_four {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4≤h) (hs : Reset h)
    {a : Point} (ha : a=(4,0) ∨ a=(3,-1)) :
    Shot (2*h+3) (liftP h (3,0)) (liftP h a) := by
  apply local_shot (start_three hh hl hs) ((fourth_turn _).mpr ha)
  · rcases ha with rfl|rfl <;> decide
  · left; rcases ha with rfl|rfl <;> unfold Diag <;> decide

lemma start_four {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    {a : Point} (ha : a=(4,0) ∨ a=(3,-1)) :
    NewTip (2*h+4) (liftP h a) (liftP h (3,0)) := by
  have hp : Middle h (liftP h a) := by
    rcases ha with rfl|rfl <;> simp only [Middle,liftP] <;> omega
  have hb : 3*(h:ℤ)<(liftP h a).1+(liftP h a).2 := by
    rcases ha with rfl|rfl <;> simp only [liftP] <;> omega
  have hn : (liftP h a).1+(liftP h a).2 ≠ 3*(h:ℤ)+3 := by
    rcases ha with rfl|rfl <;> simp only [liftP] <;> omega
  have he := blank_three hh (by omega) hs hp hb hn
  refine only_shot (by omega) (middle_active hp hb.le) he (shot_four hh (by omega) hs ha) ?_
  intro u hu
  rcases enters_four hh (by omega) hs hp hu with (⟨h₁,_⟩|⟨_,h₂⟩)|(⟨h₁,_⟩|⟨_,h₂⟩)
  · exact h₁
  · rcases ha with rfl|rfl <;>
      simp only [liftP,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] at h₂ <;> omega
  · exact h₁
  · rcases ha with rfl|rfl <;>
      simp only [liftP,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] at h₂ <;> omega

lemma low_five {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    {a : Point} (ha : a=(4,-2) ∨ a=(2,-2)) :
    Shot (2*h+4) (liftP h (3,-1)) (liftP h a) := by
  apply local_shot (start_four hh hl hs (.inr rfl)) ((fifth_low _).mpr ha)
  · rcases ha with rfl|rfl <;> decide
  · right; left
    apply absent_four hh (by omega) hs
    all_goals rcases ha with rfl|rfl <;> simp only [Middle,liftP,Across] <;> omega

lemma high_five {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    {a : Point} (ha : a=(5,1) ∨ a=(5,-1)) :
    Shot (2*h+4) (liftP h (4,0)) (liftP h a) := by
  apply local_shot (start_four hh hl hs (.inl rfl)) ((fifth_high _).mpr ha)
  · rcases ha with rfl|rfl <;> decide
  · right; right
    apply absent_four hh (by omega) hs
    all_goals rcases ha with rfl|rfl <;> simp only [Middle,liftP,Across] <;> omega

lemma old_tail {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) {u : Point}
    (ht : NewTip (2*h+5) (liftP h (2,-2)) u) : False := by
  obtain ⟨v,hv⟩ := base_full hh 2 (by decide) (by omega)
  have he : front h 2=liftP h (2,-2) := by ext <;> simp only [front,liftP] <;> omega
  rw [he] at hv
  exact impossible_active ht (nbr_le (by omega) hv)

lemma double_five {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    {u : Point} (ht : NewTip (2*h+5) (liftP h (5,1)) u) : False := by
  have h₁ : liftP h (4,2) ∈ neighbors (structureAt (2*h+5)) (liftP h (5,1)) :=
    (nbr_mk (emit_west (row_power hh) 2 (by decide) (by omega))).2
  have h₂ := (nbr_mk (shot_birth (by omega) (high_five hh hl hs (.inl rfl))).1).2
  rw [ht.1.2,Finset.mem_singleton] at h₁ h₂
  exact (by decide : ((4,2):Point)≠(4,0)) (lift_inj h (h₁.trans h₂.symm))

lemma allowed_five {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    {p u : Point} (hp : Middle h p) (ht : NewTip (2*h+5) p u) :
    Sides h p u (4,-2) (3,-1) ∨ Sides h p u (5,-1) (4,0) := by
  have hn := enters_five hh (by omega) hs hp (tip_shot (by omega) ht)
  rcases hn with ((h₁|h₁)|(h₁|h₁))|h₁
  · exact .inl (reverse_sides h₁)
  · rcases h₁ with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (old_tail hh hl ht).elim
    · exact (old_tail hh hl (u:=u.swap) (by simpa only [Prod.swap_swap] using swap_new ht)).elim
  · rcases h₁ with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (double_five hh hl hs ht).elim
    · exact (double_five hh hl hs (u:=u.swap)
        (by simpa only [Prod.swap_swap] using swap_new ht)).elim
  · exact .inr (reverse_sides h₁)
  · rcases h₁ with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact (double_five hh hl hs ht).elim
    · exact (double_five hh hl hs (u:=u.swap)
        (by simpa only [Prod.swap_swap] using swap_new ht)).elim

lemma leaves_six {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    {p q : Point} (hp : Middle h p) (he : Shot (2*h+5) p q) : Wave6 h p q := by
  obtain ⟨u,ht,hd⟩ := shot_fresh he
  rcases allowed_five hh hl hs hp ht with ht'|ht'
  · exact .inl (transfer_sides ht ht' hd (fun v => (sixth_low v).mp))
  · exact .inr (transfer_sides ht ht' hd (fun v => (sixth_high v).mp))

lemma start_low {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h) :
    NewTip (2*h+5) (liftP h (4,-2)) (liftP h (3,-1)) := by
  have hp : Middle h (liftP h (4,-2)) := by simp only [Middle,liftP]; omega
  refine only_shot (by omega) (middle_active hp (by simp only [liftP]; omega))
    (blank_four hh (by omega) hs hp ?_ ?_ ?_ ?_) (low_five hh hl hs (.inl rfl)) ?_
  · simp only [liftP]; omega
  · simp only [liftP]; omega
  · simp only [Ne,Prod.ext_iff,liftP,Prod.fst_swap,Prod.snd_swap]; omega
  · simp only [Ne,Prod.ext_iff,liftP,Prod.fst_swap,Prod.snd_swap]; omega
  intro u hu
  have hh' := enters_five hh (by omega) hs hp hu
  simp only [Wave5,Sides,liftP,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] at hh' ⊢
  omega

lemma start_high {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h) :
    NewTip (2*h+5) (liftP h (5,-1)) (liftP h (4,0)) := by
  have hp : Middle h (liftP h (5,-1)) := by simp only [Middle,liftP]; omega
  refine only_shot (by omega) (middle_active hp (by simp only [liftP]; omega))
    (blank_four hh (by omega) hs hp ?_ ?_ ?_ ?_) (high_five hh hl hs (.inr rfl)) ?_
  · simp only [liftP]; omega
  · simp only [liftP]; omega
  · simp only [Ne,Prod.ext_iff,liftP,Prod.fst_swap,Prod.snd_swap]; omega
  · simp only [Ne,Prod.ext_iff,liftP,Prod.fst_swap,Prod.snd_swap]; omega
  intro u hu
  have hh' := enters_five hh (by omega) hs hp hu
  simp only [Wave5,Sides,liftP,Prod.ext_iff,Prod.fst_swap,Prod.snd_swap] at hh' ⊢
  omega

lemma low_six {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    {a : Point} (ha : a=(5,-2) ∨ a=(4,-3)) :
    Shot (2*h+5) (liftP h (4,-2)) (liftP h a) := by
  apply local_shot (start_low hh hl hs) ((sixth_low _).mpr ha)
  · rcases ha with rfl|rfl <;> decide
  · left; rcases ha with rfl|rfl <;> unfold Diag <;> decide

lemma high_six {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    {a : Point} (ha : a=(6,-1) ∨ a=(5,-2)) :
    Shot (2*h+5) (liftP h (5,-1)) (liftP h a) := by
  apply local_shot (start_high hh hl hs) ((sixth_high _).mpr ha)
  · rcases ha with rfl|rfl <;> decide
  · left; rcases ha with rfl|rfl <;> unfold Diag <;> decide

def local1 : Finset Edge := {((0,0),(-1,1))}

def local4 : Finset Edge := {((3,0),(4,0)),((3,0),(3,-1))}

def local5 : Finset Edge :=
  {((3,-1),(4,-2)),((3,-1),(2,-2)),((4,0),(5,1)),((4,0),(5,-1))}

def local6 : Finset Edge :=
  {((4,-2),(5,-2)),((4,-2),(4,-3)),((5,-1),(6,-1)),((5,-1),(5,-2))}

def arm (h : ℕ) (s : Bool) (p : Point) : Point :=
  if s then (liftP h p).swap else liftP h p

def placed (h : ℕ) (z : Bool × Edge) : Edge :=
  mkEdge (arm h z.1 z.2.1) (arm h z.1 z.2.2)

def pairSet (h : ℕ) (T : Finset Edge) : Finset Edge :=
  (Finset.univ ×ˢ T).image (placed h)

lemma pair_mem {h : ℕ} {e : Edge} {T : Finset Edge} :
    e ∈ pairSet h T ↔ ∃ p q, e=mkEdge p q ∧ ∃ z ∈ T, Sides h p q z.1 z.2 := by
  simp only [pairSet,Finset.mem_image,Finset.mem_product,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨s,z⟩,hz,rfl⟩
    refine ⟨_,_,rfl,z,hz,?_⟩
    cases s
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr ⟨rfl,rfl⟩
  · rintro ⟨p,q,rfl,z,hz,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨(false,z),hz,rfl⟩
    · exact ⟨(true,z),hz,rfl⟩

lemma arm_unique {h m : ℕ} (hl : m≤h) {s t : Bool} {p q : Point}
    (hp : p.1-p.2 < m) (hq : q.1-q.2 ≤ m)
    (he : arm h s p=arm h t q) : s=t ∧ p=q := by
  cases s <;> cases t
  · exact ⟨rfl,lift_inj h he⟩
  · simp [arm,liftP,Prod.ext_iff] at he; omega
  · simp [arm,liftP,Prod.ext_iff] at he; omega
  · exact ⟨rfl,lift_inj h (Prod.swap_injective he)⟩

lemma arm_inj (h : ℕ) (s : Bool) : Function.Injective (arm h s) := by
  intro p q he
  cases s
  · exact lift_inj h he
  · exact lift_inj h (Prod.swap_injective he)

lemma pair_size {h m : ℕ} (hl : m≤h) (T : Finset Edge)
    (hw : ∀ e ∈ T, e.1.1-e.1.2 < m ∧ e.2.1-e.2.2 ≤ m)
    (hd : ∀ e ∈ T, e.swap ∉ T) : (pairSet h T).card = 2*T.card := by
  unfold pairSet
  rw [Finset.card_image_of_injOn,Finset.card_product]
  · rfl
  rintro ⟨s,p,q⟩ hs ⟨t,u,v⟩ ht he
  have hpq : (p,q) ∈ T := (Finset.mem_product.mp hs).2
  have huv : (u,v) ∈ T := (Finset.mem_product.mp ht).2
  obtain ⟨hp,hq⟩ := hw _ hpq
  obtain ⟨hu,hv⟩ := hw _ huv
  dsimp only at hp hq hu hv
  change mkEdge (arm h s p) (arm h s q) = mkEdge (arm h t u) (arm h t v) at he
  rcases edge_eq he with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨rfl,rfl⟩ := arm_unique hl hp (le_of_lt hu) ha
    obtain rfl := arm_inj h s hb
    rfl
  · obtain ⟨_,rfl⟩ := arm_unique hl hp hv ha
    obtain ⟨_,rfl⟩ := arm_unique hl hu hq hb.symm
    exact (hd _ hpq huv).elim

lemma size1 {h : ℕ} (hl : 4≤h) : (pairSet h local1).card=2 :=
  (pair_size hl local1 (by unfold local1; decide) (by unfold local1; decide)).trans (by decide)

lemma size4 {h : ℕ} (hl : 4≤h) : (pairSet h local4).card=4 :=
  (pair_size hl local4 (by unfold local4; decide) (by unfold local4; decide)).trans (by decide)

lemma size5 {h : ℕ} (hl : 8≤h) : (pairSet h local5).card=8 :=
  (pair_size hl local5 (by unfold local5; decide) (by unfold local5; decide)).trans (by decide)

lemma size6 {h : ℕ} (hl : 8≤h) : (pairSet h local6).card=8 :=
  (pair_size hl local6 (by unfold local6; decide) (by unfold local6; decide)).trans (by decide)

lemma miss_flip {n h : ℕ} {p q : Point} (he : Residue h n (mkEdge p q)) :
    Residue h n (mkEdge p.swap q.swap) := by
  have ⟨ha,hb,ha',hb'⟩ := he
  refine ⟨(mirror_at _ _ _).mp ha,fun e => hb ((mirror_at _ _ _).mpr e),?_,?_⟩
  · rw [back_pair,mirror_at]
    rw [back_pair] at hb'
    exact fun h => hb' h
  · rw [back_pair,mirror_at]
    rw [back_pair] at ha'
    exact fun h => ha' h

lemma first_extra {h : ℕ} (hl : 4≤h) :
    Residue h (2*h) (mkEdge (liftP h (0,0)) (liftP h (-1,1))) := by
  have hl' : ¬Hot (h-1) (0-1) := fun h => by have := hot_bounds h; omega
  have hb := fire_south (x:=(h:ℤ)-1) (y:=2*(h:ℤ)) hl' (hot_left _)
    (by ext <;> simp only [front] <;> omega)
  rw [Nat.sub_add_cancel (by omega : 1≤h)] at hb
  have he : mkEdge (liftP h (0,0)) (liftP h (-1,1)) =
      (((h:ℤ)-1,2*(h:ℤ)+1),((h:ℤ)-1+1,2*(h:ℤ))) := by
    rw [mkEdge,if_neg]
    · ext <;> simp only [liftP] <;> omega
    · simp [ptLe,liftP]
  rw [← he,Finset.mem_sdiff] at hb
  refine ⟨hb.1,hb.2,?_,?_⟩
  · rw [back_pair]
    simp only [liftP,add_sub_cancel_right]
    intro hm
    exact no_extra hm (.inl ⟨rfl,rfl⟩)
  · rw [back_pair]
    intro hm
    rcases nbr_origin (nbr_mk hm).1 with ho|ho <;>
      have hx := ho.1 <;> simp only [liftP,Active,Prod.ext_iff] at hx <;> omega

lemma seed_hit {h : ℕ} (hl : 0<h) :
    ¬ Miss h (mkEdge (liftP h (0,0)) (liftP h (1,1))) := by
  intro hm
  have he := hm.1
  rw [back_pair] at he
  simp only [liftP,add_sub_cancel_right] at he
  exact he (stage_mono (by omega : 1 ≤ 2*h) (Finset.mem_singleton_self _))

lemma first_exact {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4≤h) (hs : Reset h) (e : Edge) :
    Residue h (2*h) e ↔ e ∈ pairSet h local1 := by
  rw [pair_mem]
  simp only [local1,Finset.mem_singleton,exists_eq_left]
  constructor
  · intro he
    obtain ⟨p,q,rfl,hq⟩ := birth_shot (n:=2*h) (by omega) ⟨he.1,he.2.1⟩
    rcases corner_shot hh (by omega) hs hq with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,_,rfl,h⟩
    · exact (seed_hit (by omega) he.2.2).elim
    · have hr := miss_flip he
      rw [Prod.swap_swap,Prod.swap_swap] at hr
      exact (seed_hit (by omega) hr.2.2).elim
  · rintro ⟨p,q,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact first_extra hl
    · exact miss_flip (first_extra hl)

lemma no_birth {h j : ℕ} (hh : ∃ k : ℕ, h=2^k) (hj : 0<j) (hj' : j<2*h)
    (hs : Quiet h (2*h+j)) (e : Edge) : ¬Residue h (2*h+j) e := by
  intro he
  obtain ⟨p,q,u,_,hp,ht,_⟩ := emitter hh (by omega) (by omega) he
  exact hs p u hp ht

lemma holds_local {h n : ℕ} {a b : Point} (hn : 0<n)
    (ht : Shot n (liftP h a) (liftP h b))
    (ha : Middle h (liftP h a)) (hb : Middle h (liftP h b)) :
    Residue h n (mkEdge (liftP h a) (liftP h b)) :=
  ⟨(shot_birth hn ht).1,(shot_birth hn ht).2,gap_miss ha hb⟩

lemma paired {h j : ℕ} (hh : ∃ k : ℕ, h=2^k) (hj : 0<j) (hj' : j<2*h)
    (T : Finset Edge)
    (ha : ∀ p q, Middle h p → Shot (2*h+j) p q → ∃ z ∈ T, Sides h p q z.1 z.2)
    (hb : ∀ z ∈ T, Residue h (2*h+j) (mkEdge (liftP h z.1) (liftP h z.2)))
    (e : Edge) : Residue h (2*h+j) e ↔ e ∈ pairSet h T := by
  rw [pair_mem]
  constructor
  · intro he
    obtain ⟨p,q,rfl,hs⟩ := birth_shot (n:=2*h+j) (by omega) ⟨he.1,he.2.1⟩
    have hp := middle_parent hh (by omega) (by omega) he hs.1
    exact ⟨p,q,rfl,ha p q hp hs⟩
  · rintro ⟨p,q,rfl,z,hz,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact hb z hz
    · exact miss_flip (hb z hz)

lemma four_exact {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4≤h) (hs : Reset h)
    (e : Edge) : Residue h (2*h+3) e ↔ e ∈ pairSet h local4 := by
  apply paired hh (by decide) (by omega)
  · intro p q hp he
    simp only [local4,Finset.mem_insert,Finset.mem_singleton,or_and_right,exists_or,exists_eq_left]
    exact leaves_four hh (by omega) hs hp he
  · intro z hz
    simp only [local4,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · apply holds_local (by omega) (shot_four hh hl hs (.inl rfl)) <;>
        simp only [Middle,liftP] <;> omega
    · apply holds_local (by omega) (shot_four hh hl hs (.inr rfl)) <;>
        simp only [Middle,liftP] <;> omega

lemma five_exact {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    (e : Edge) : Residue h (2*h+4) e ↔ e ∈ pairSet h local5 := by
  apply paired hh (by decide) (by omega)
  · intro p q hp he
    simp only [local5,Finset.mem_insert,Finset.mem_singleton,or_and_right,exists_or,exists_eq_left]
    rw [← or_assoc]
    exact leaves_five hh (by omega) hs hp he
  · intro z hz
    simp only [local5,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · apply holds_local (by omega) (low_five hh hl hs (.inl rfl)) <;>
        simp only [Middle,liftP] <;> omega
    · apply holds_local (by omega) (low_five hh hl hs (.inr rfl)) <;>
        simp only [Middle,liftP] <;> omega
    · apply holds_local (by omega) (high_five hh hl hs (.inl rfl)) <;>
        simp only [Middle,liftP] <;> omega
    · apply holds_local (by omega) (high_five hh hl hs (.inr rfl)) <;>
        simp only [Middle,liftP] <;> omega

lemma six_exact {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 8≤h) (hs : Reset h)
    (e : Edge) : Residue h (2*h+5) e ↔ e ∈ pairSet h local6 := by
  apply paired hh (by decide) (by omega)
  · intro p q hp he
    simp only [local6,Finset.mem_insert,Finset.mem_singleton,or_and_right,exists_or,exists_eq_left]
    rw [← or_assoc]
    exact leaves_six hh hl hs hp he
  · intro z hz
    simp only [local6,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · apply holds_local (by omega) (low_six hh hl hs (.inl rfl)) <;>
        simp only [Middle,liftP] <;> omega
    · apply holds_local (by omega) (low_six hh hl hs (.inr rfl)) <;>
        simp only [Middle,liftP] <;> omega
    · apply holds_local (by omega) (high_six hh hl hs (.inl rfl)) <;>
        simp only [Middle,liftP] <;> omega
    · apply holds_local (by omega) (high_six hh hl hs (.inr rfl)) <;>
        simp only [Middle,liftP] <;> omega

def uncovered (h j : ℕ) : Finset Edge :=
  ((structureAt (2*h+j) \ structureAt (2*h+j-1)).filter
    (fun e => back h (2*(h:ℤ)) e ∉ structureAt (2*h) ∧ back (2*(h:ℤ)) h e ∉ structureAt (2*h)))

lemma uncovered_mem (h j : ℕ) (e : Edge) :
    e ∈ uncovered h (j+1) ↔ Residue h (2*h+j) e := by
  rw [uncovered,Finset.mem_filter,Finset.mem_sdiff,← Nat.add_assoc,Nat.add_sub_cancel]
  exact and_assoc

lemma uncovered_eq {h j : ℕ} {T : Finset Edge}
    (he : ∀ e : Edge, Residue h (2*h+j) e ↔ e ∈ T) : uncovered h (j+1) = T := by
  ext e
  exact (uncovered_mem h j e).trans (he e)

lemma early_count {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4≤h) (hr : Last h)
    (j : ℕ) (hj : 1≤j) (hm : j≤6) (he : j≤4 ∨ 8≤h) :
    (uncovered h j).card = if j=1 then 2 else if j=4 then 4 else if 5≤j then 8 else 0 := by
  have hs := restore (by omega) hr
  interval_cases j
  · rw [uncovered_eq (j:=0) (first_exact hh hl hs),size1 hl]; rfl
  · apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun e hm => no_birth hh (by decide : 0<1)
      (by omega) (quiet1 hh (by omega) hs) e ((uncovered_mem h 1 e).mp hm))
  · apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr (fun e hm => no_birth hh (by decide : 0<2)
      (by omega) (quiet2 hh (by omega) hs) e ((uncovered_mem h 2 e).mp hm))
  · rw [uncovered_eq (j:=3) (four_exact hh hl hs),size4 hl]; rfl
  · have h₈ : 8≤h := by omega
    rw [uncovered_eq (j:=4) (five_exact hh h₈ hs),size5 h₈]; rfl
  · have h₈ : 8≤h := by omega
    rw [uncovered_eq (j:=5) (six_exact hh h₈ hs),size6 h₈]; rfl

end NarrowStart
open NarrowStart

theorem OMA.solution : OMA.R_oeis_a194443_R1_H3_R1.H3 := by
  intro h hh hl hi j hj hm he
  exact early_count hh hl hi j hj hm he
