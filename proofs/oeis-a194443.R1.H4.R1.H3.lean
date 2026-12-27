import OMAReductions.R_oeis_a194443_R1_H4_R1

-- Credit: @thematthewdunlop-cpu
-- Source: https://lefttosolve.com/r/59279#reductions/oeis-a194443.R1.lean
-- The front and staircase lemmas are shared with my R1.H1 and R1.H2 proofs.
-- Desk notes 2426604 and 2426689 prompted the boundary comparison.
/-
On the leading line, tip activity obeys Pascal parity. For a dyadic
block it vanishes in the open gap. On the next possible layer, two
tangential arrivals from the boundaries compete with the arms of the
previous pair of tips. We track both incoming stars, including the
collision on the symmetry axis, by induction along the block.

In the last seven steps only the pair at time 4h−5 gives rise to
edges in this band. The proof constructs each of the four edges and
checks that neither translate contains it. No information about tips
farther behind the front is needed for this census.
-/

open OMA.S_oeis_a194443
namespace GapCensus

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

def Tip (n : ℕ) (p q : Point) : Prop :=
  Active p ∧ neighbors (structureAt n) p = {q}

def Row (a h : ℕ) : Prop := ∀ t : ℕ, t < h → Hot (a+t) t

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

lemma wall_west {a h : ℕ} (hr : Row a h) (t : ℕ) (ht : 0 < t) (hm : t < h) :
    Hot (a+t-1) ((t:ℤ)-1) ∧ ¬Hot (a+t-1) t := by
  have hw := hr (t-1) (by omega)
  rw [show a+(t-1) = a+t-1 by omega, show (↑(t-1:ℕ):ℤ) = t-1 by omega] at hw
  have hx := hr t hm
  rw [show a+t = (a+t-1)+1 by omega,hot_succ] at hx
  exact ⟨hw,hx.mp hw⟩

lemma nbr_le {n m : ℕ} {p q : Point} (hn : n ≤ m) (hm : q ∈ neighbors (structureAt n) p) :
    q ∈ neighbors (structureAt m) p :=
  nbr_iff.mpr ((nbr_iff.mp hm).imp (fun h => stage_mono hn h) (fun h => stage_mono hn h))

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

lemma middle_active {h : ℕ} {p : Point} (hm : Middle h p)
    (hs : 3*(h:ℤ) ≤ p.1+p.2) : Active p := by
  simp only [Middle,Active,Ne,Prod.ext_iff] at *
  omega

lemma swap_new {n : ℕ} {p u : Point} (hp : NewTip n p u) : NewTip n p.swap u.swap := by
  refine ⟨mirror_tip (mirror_at _) hp.1, (empty_nbr _).mpr ?_⟩
  intro q
  rw [mirror_at]
  exact (empty_nbr _).mp hp.2 q.swap

lemma swap_nbr {n : ℕ} {p q : Point} :
    q.swap ∈ neighbors (structureAt n) p.swap ↔ q ∈ neighbors (structureAt n) p := by
  rw [← mem_iff (good_at _),← mem_iff (good_at _)]
  exact (mirror_at _ _ _).symm

lemma impossible_active {n : ℕ} {p q : Point} (hp : NewTip (n+1) p q)
    {u : Point} (h : u ∈ neighbors (structureAt n) p) : False := by
  have := hp.2
  rw [Nat.add_sub_cancel] at this
  rw [this] at h
  simp at h

lemma even_record {t : ℕ} {p u : Point} (h : NewTip (2*t) p u) :
    AStep u p ∧ (p.1+p.2)%2 = (t:ℤ)%2 := by
  rcases new_tip_record h with ⟨r,hr,ha,hs⟩|⟨r,hr,_,_⟩
  · exact ⟨ha,by omega⟩
  · omega

lemma odd_record {t : ℕ} {p u : Point} (h : NewTip (2*t+1) p u) :
    DStep u p ∧ (p.1+p.2)%2 = (t:ℤ)%2 := by
  rcases new_tip_record h with ⟨r,hr,_,_⟩|⟨r,hr,hd,hs⟩
  · omega
  · exact ⟨hd,by omega⟩

lemma empty_between {t : ℕ} {p : Point} (hs : p.1+p.2 = 3*(t:ℤ)+1) :
    neighbors (structureAt (2*t+1)) p = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  rcases nbr_origin hq with ⟨_,_,_,hu,_⟩|⟨_,_,_,_,hh⟩
  · omega
  · rcases hh with ⟨_,m,ht,_,_,h'⟩|⟨_,m,ht,_,_,h'⟩ <;> omega

lemma front_index {h r : ℕ} {p : Point} (hM : Middle h p)
    (hs : p.1+p.2 = 3*(↑(h+r:ℕ):ℤ)) :
    ∃ i : ℤ, r < i ∧ i < h ∧ p = front (h+r) i := by
  unfold Middle at hM
  refine ⟨p.1-↑(h+r:ℕ),by omega,by omega,?_⟩
  ext <;> simp only [front] <;> omega

lemma middle_front {h r : ℕ} {i : ℤ} (hi : r < i) (hj : i < h) :
    Middle h (front (h+r) i) := by
  simp only [Middle,front]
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

lemma gap_empty {h : ℕ} (hh : ∃ k : ℕ, h = 2^k) {r : ℕ} (hr : 0 < r)
    (i : ℤ) (hi : r < i) (hj : i < h) :
    neighbors (structureAt (2*(h+r))) (front (h+r) i) = ∅ := by
  obtain ⟨s,rfl⟩ : ∃ s : ℕ, r = s+1 := ⟨r-1,by omega⟩
  have hl := cold_gap hh s (i-1) (by omega) (by omega)
  have hx := cold_gap hh s i (by omega) hj
  rw [←Nat.add_assoc]
  ext q
  rw [even_front]
  simp [hl,hx]

lemma even_middle_cold {h r : ℕ} (hh : ∃ k : ℕ, h = 2^k) {p u : Point} (hp : Middle h p)
    (ht : Tip (2*(h+r)) p u) (hs : p.1+p.2 = 3*(↑(h+r:ℕ):ℤ)) : False := by
  obtain ⟨i,hi,hj,rfl⟩ := front_index hp hs
  apply cold_gap hh r i hi hj
  rw [Hot,if_neg (by omega : h+r ≠ 0)]
  exact ⟨ht.1,Finset.card_eq_one.mpr ⟨u,ht.2⟩⟩

lemma odd_middle_cold {h r : ℕ} (hh : ∃ k : ℕ, h = 2^k) {p u : Point} (hp : Middle h p)
    (ht : Tip (2*(h+r)+1) p u) (hs : p.1+p.2 = 3*(↑(h+r:ℕ):ℤ)+2) : False := by
  have hu : u ∈ neighbors (structureAt (2*(h+r)+1)) p := by rw [ht.2]; simp
  obtain ⟨i,rfl,_,hi⟩ := odd_front hs hu
  simp only [Middle,apex] at hp
  exact cold_gap hh r i (by omega) (by omega) hi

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

lemma no_old_boundary {h r : ℕ} (hh : ∃ k : ℕ, h = 2^k) (hr : r < h)
    {p u : Point} (ht : NewTip (2*(h+r)+1) p u) (hs : p.1+p.2 = 3*(↑(h+r:ℕ):ℤ)) :
    2*p.2-p.1 ≠ 3*(h:ℤ) := by
  intro he
  have hp : p = front (h+r) r := by ext <;> simp only [front] <;> omega
  subst p
  have hf := row_power hh r hr
  rw [Hot, if_neg (by omega : h+r ≠ 0)] at hf
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp hf.2
  exact impossible_active ht (u:=v) (by rw [hv]; simp)

lemma axis_output {t : ℕ} {p q u : Point} (ht : NewTip (2*t+1) q u)
    (hs : p.1+p.2 = 3*(t:ℤ)+1) (hd : Turn u q p) :
    q.1+q.2 = 3*(t:ℤ) ∧
      ((p.1=q.1+1 ∧ p.2=q.2 ∧ q.1=u.1+1) ∨ (p.2=q.2+1 ∧ p.1=q.1 ∧ q.2=u.2+1)) := by
  have hc := (odd_record ht).1
  have upper : q.1+q.2 ≠ 3*(t:ℤ)+2 := by
    intro hx
    have ⟨h₁,h₂⟩ := odd_cap ht hx
    obtain ⟨d,hd,rfl⟩ := hd
    simp [branchDirs,h₁,h₂] at hd
    rcases hd with rfl|rfl <;> dsimp at hs <;> omega
  have h₁ : q.1-u.1 ≠ 0 := by unfold DStep at hc; omega
  have h₂ : q.2-u.2 ≠ 0 := by unfold DStep at hc; omega
  obtain ⟨d,hd,rfl⟩ := hd
  simp [branchDirs,h₁,h₂] at hd
  unfold DStep at hc
  rcases hd with rfl|rfl <;> dsimp at hs ⊢ <;> omega

lemma rise {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hr : r < h)
    {p q : Point} (hp : Middle h p) (hs : p.1+p.2 = 3*(↑(h+r:ℕ):ℤ)+1)
    (hm : q ∈ neighbors (structureAt (2*(h+r)+2)) p) :
    ∃ u, NewTip (2*(h+r)+1) q u ∧ Middle h q ∧ q.1+q.2 = 3*(↑(h+r:ℕ):ℤ) ∧
      ((p.1=q.1+1 ∧ p.2=q.2 ∧ q.1=u.1+1) ∨ (p.2=q.2+1 ∧ p.1=q.1 ∧ q.2=u.2+1)) := by
  obtain ⟨u,ht,hd⟩ := new_parent (Nat.succ_pos _) hm (empty_between hs)
  have ⟨hq,hd'⟩ := axis_output ht hs hd
  have h₁ := no_old_boundary hh hr ht hq
  have h₂ := no_old_boundary hh hr (swap_new ht) (by dsimp; omega)
  refine ⟨u,ht,?_,hq,hd'⟩
  simp only [Middle,Prod.fst_swap,Prod.snd_swap] at h₂ hp ⊢
  omega

lemma rise_from {t : ℕ} {p q u : Point} (ht : NewTip (2*t+1) q u)
    (hs : p.1+p.2 = 3*(t:ℤ)+1)
    (hd : (p.1=q.1+1 ∧ p.2=q.2 ∧ q.1=u.1+1) ∨ (p.2=q.2+1 ∧ p.1=q.1 ∧ q.2=u.2+1)) :
    q ∈ neighbors (structureAt (2*t+2)) p := by
  have hc := (odd_record ht).1
  unfold DStep at hc
  have h₁ : q.1-u.1 ≠ 0 := by omega
  have h₂ : q.2-u.2 ≠ 0 := by omega
  have ht' : Turn u q p := by
    rcases hd with ⟨hx,hy,hu⟩|⟨hy,hx,hu⟩
    · exact ⟨(1,0),by simp [branchDirs,h₂,hu],Prod.ext hx (by simp [hy])⟩
    · exact ⟨(0,1),by simp [branchDirs,h₁,hu],Prod.ext (by simp [hx]) hy⟩
  apply (nbr_mk (p:=q) (q:=p) ?_).2
  apply newly (by omega)
  apply free_added (clear_all _)
  apply (free_pair _ _ _).mpr
  have hem := (empty_nbr _).mp (empty_between hs) q
  rw [edge_swap] at hem
  exact ⟨(raw_pair _ _).mpr (.inl ⟨ht.1.1,u,ht.1.2,ht'⟩),hem,
    fun h => by unfold Diag at h; omega⟩

lemma high_parallel {t : ℕ} (ht : 0 < t) {p q : Point}
    (hp : p.1+p.2 = 3*(t:ℤ)-1) (hq : q.1+q.2 = 3*(t:ℤ)-1) :
    mkEdge p q ∉ structureAt (2*t) := by
  intro he
  have h₀ : mkEdge p q ∉ structureAt (2*t-1) := by
    intro hm
    rcases nbr_origin (nbr_mk hm).1 with ho|ho <;> have := ho.2.2.2.1 <;> omega
  rw [show 2*t = (2*t-1)+1 by omega] at he
  have h := clear_lift (clear_all _) (gained_edge (by omega) he h₀)
  rcases h with (⟨r,hr,ha,_⟩|⟨r,hr,_,_⟩)|(⟨r,hr,ha,_⟩|⟨r,hr,_,_⟩)
  all_goals first | (unfold AStep at ha; omega) | omega

lemma behind_ne {t : ℕ} (ht : 0 < t) {p q u : Point} (hp : p.1+p.2 = 3*(t:ℤ))
    (hq : p.1=q.1+1 ∧ p.2=q.2+1) (htip : NewTip (2*t) q u)
    (hd : q.1=u.1+1 ∧ q.2=u.2) (he : neighbors (structureAt (2*t)) p = ∅) :
    q ∈ neighbors (structureAt (2*t+1)) p := by
  have hturn : Turn u q p := by
    rw [show p=(q.1+1,q.2+1) from Prod.ext hq.1 hq.2]
    exact front_turn (.inl hd)
  apply (nbr_mk (p:=q) (q:=p) ?_).2
  apply newly (by omega)
  apply free_added (clear_all _)
  apply (free_pair _ _ _).mpr
  have hem := (empty_nbr _).mp he q
  rw [edge_swap] at hem
  refine ⟨(raw_pair _ _).mpr (.inl ⟨htip.1.1,u,htip.1.2,hturn⟩),hem,?_⟩
  exact fun h => high_parallel ht (p:=Across q p) (q:=Across p q)
    (by simp only [Across]; omega) (by simp only [Across]; omega) h.2

lemma gap_tangent {h r : ℕ} (hh : ∃ k : ℕ, h = 2^k) (hr : 0 < r) (hr' : r < h) :
    front (h+r) r ∈ neighbors (structureAt (2*(h+r)+1)) (front (h+r) (↑r+1)) := by
  have hl := emit_west (row_power hh) r hr hr'
  rw [wall_front,show 2*h+2*r+1=2*(h+r)+1 by omega] at hl
  have he : liftP h (2*(r:ℤ)+1,(r:ℤ)-1) = front (h+r) ((r:ℤ)+1) := by
    ext <;> simp only [liftP,front] <;> omega
  rw [he] at hl
  exact (nbr_mk hl).2

def nearPt (h r : ℕ) : Point := front (h+r) (↑r+1)

def legPt (h r : ℕ) : Point := front (h+r) r

def ahead (h r : ℕ) : Point := ((nearPt h r).1+1,(nearPt h r).2)

def Rays (h r : ℕ) : Prop :=
  ∀ p u : Point, Middle h p → p.1+p.2=3*(↑(h+r:ℕ):ℤ) →
    (NewTip (2*(h+r)+1) p u ↔
      r%2 = 1 ∧ r+2 < h ∧
      ((p=nearPt h r ∧ u=legPt h r) ∨ (p=(nearPt h r).swap ∧ u=(legPt h r).swap)))

lemma near_base {h : ℕ} (hh : ∃ k : ℕ, h=2^k) : Rays h 0 := by
  intro p u hp hs
  constructor
  · intro he
    obtain ⟨i,hi,hj,rfl⟩ := front_index hp hs
    obtain ⟨v,hv⟩ := base_full hh i (by omega) hj
    exact (impossible_active he hv).elim
  · intro he; omega

lemma near_middle {h r : ℕ} (hm : r+2 < h) : Middle h (nearPt h r) := by
  apply middle_front <;> omega

lemma even_in {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hr : r < h) (ih : Rays h r)
    {p q : Point} (hp : Middle h p) (hs : p.1+p.2=3*(↑(h+r:ℕ):ℤ)+1) :
    q ∈ neighbors (structureAt (2*(h+r)+2)) p ↔
      r%2 = 1 ∧ r+2 < h ∧
      ((p=ahead h r ∧ q=nearPt h r) ∨ (p=(ahead h r).swap ∧ q=(nearPt h r).swap)) := by
  constructor
  · intro he
    obtain ⟨u,ht,hq,hx,hd⟩ := rise hh hr hp hs he
    obtain ⟨h₁,h₂,hw⟩ := (ih q u hq hx).mp ht
    refine ⟨h₁,h₂,?_⟩
    rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · refine .inl ⟨?_,rfl⟩
      simp only [nearPt,legPt,front] at hd
      ext <;> simp only [ahead,nearPt,front] <;> omega
    · refine .inr ⟨?_,rfl⟩
      simp only [nearPt,legPt,front,Prod.fst_swap,Prod.snd_swap] at hd
      ext <;> simp only [ahead,nearPt,front,Prod.fst_swap,Prod.snd_swap] <;> omega
  · rintro ⟨h₁,h₂,hx⟩
    have ht : NewTip (2*(h+r)+1) (nearPt h r) (legPt h r) :=
      (ih _ _ (near_middle h₂) (by simp only [nearPt,front]; omega)).mpr
        ⟨h₁,h₂,.inl ⟨rfl,rfl⟩⟩
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact rise_from ht hs (.inl ⟨rfl,rfl,rfl⟩)
    · exact rise_from (swap_new ht) hs (.inr ⟨rfl,rfl,rfl⟩)

lemma near_next (h r : ℕ) :
    (nearPt h (r+1)).1=(ahead h r).1+1 ∧ (nearPt h (r+1)).2=(ahead h r).2+1 := by
  simp only [nearPt,ahead,front]
  omega

lemma early_rise {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hr : r+3 < h) (ih : Rays h r)
    (ho : r%2=1) : NewTip (2*(h+(r+1))) (ahead h r) (nearPt h r) := by
  have hp : Middle h (ahead h r) := by simp only [Middle,ahead,nearPt,front]; omega
  have hs : (ahead h r).1+(ahead h r).2=3*(↑(h+r:ℕ):ℤ)+1 := by
    simp only [ahead,nearPt,front]; omega
  have hn : ahead h r ≠ (ahead h r).swap := by
    simp only [Ne,Prod.ext_iff,ahead,nearPt,front,Prod.fst_swap,Prod.snd_swap]
    omega
  rw [show 2*(h+(r+1)) = 2*(h+r)+2 by omega]
  refine ⟨⟨middle_active hp (by omega),?_⟩,?_⟩
  · ext q
    rw [even_in hh (by omega) ih hp hs]
    simp [hn,ho,show r+2 < h by omega]
  · rw [show 2*(h+r)+2-1 = 2*(h+r)+1 by omega]
    exact empty_between hs

lemma new_neighbor {n : ℕ} {p u : Point} (ht : NewTip n p u) :
    u ∈ neighbors (structureAt n) p := by rw [ht.1.2]; simp

lemma odd_inputs {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hr : r+1<h) (ih : Rays h r)
    {p q : Point} (hp : Middle h p) (hs : p.1+p.2=3*(↑(h+(r+1):ℕ):ℤ))
    (he : q ∈ neighbors (structureAt (2*(h+(r+1))+1)) p) :
    (p=nearPt h (r+1) ∧ (q=legPt h (r+1) ∨ r%2=1 ∧ q=ahead h r)) ∨
    (p=(nearPt h (r+1)).swap ∧ (q=(legPt h (r+1)).swap ∨ r%2=1 ∧ q=(ahead h r).swap)) := by
  have he₀ : neighbors (structureAt (2*(h+(r+1)))) p = ∅ := by
    obtain ⟨i,hi,hj,rfl⟩ := front_index hp hs
    exact gap_empty hh (by omega) i hi hj
  obtain ⟨u,ht,hd⟩ := new_parent (by omega) he he₀
  have hu := new_neighbor ht
  have hb := point_bound hu
  obtain ⟨hx,hy⟩ := axial_turn (even_record ht).1 hd
  by_cases hq : q.1+q.2=3*(↑(h+(r+1):ℕ):ℤ)
  · have hq' : ¬Middle h q := fun h => even_middle_cold hh h ht.1 hq
    unfold Middle at hp hq'
    by_cases hx' : p.1=q.1+1
    · left
      refine ⟨?_,.inl ?_⟩ <;> ext <;> simp only [legPt,nearPt,front] <;> omega
    · right
      refine ⟨?_,.inl ?_⟩ <;> ext <;>
        simp only [legPt,nearPt,front,Prod.fst_swap,Prod.snd_swap] <;> omega
  · have hb' : p.1=q.1+1 ∧ p.2=q.2+1 := by omega
    have hq' : Middle h q := by unfold Middle at hp ⊢; omega
    rw [show 2*(h+(r+1))=2*(h+r)+2 by omega] at hu
    obtain ⟨ho,_,hw⟩ := (even_in hh (by omega) ih hq' (by omega)).mp hu
    have ht' := near_next h r
    rcases hw with ⟨rfl,_⟩|⟨rfl,_⟩
    · left; exact ⟨Prod.ext (by omega) (by omega),.inr ⟨ho,rfl⟩⟩
    · right
      simp only [Prod.fst_swap,Prod.snd_swap] at hb'
      refine ⟨?_,.inr ⟨ho,rfl⟩⟩
      ext <;> simp only [Prod.fst_swap,Prod.snd_swap] <;> omega

lemma leg_in {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hr : r+1<h) :
    legPt h (r+1) ∈ neighbors (structureAt (2*(h+(r+1))+1)) (nearPt h (r+1)) :=
  gap_tangent hh (by omega) hr

lemma near_only {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hr : r+1<h) (ih : Rays h r)
    {u : Point} (hp : Middle h (nearPt h (r+1))) :
    NewTip (2*(h+(r+1))+1) (nearPt h (r+1)) u ↔
      (r+1)%2=1 ∧ r+1+2<h ∧ u=legPt h (r+1) := by
  have hl := leg_in hh hr
  have hs : (nearPt h (r+1)).1+(nearPt h (r+1)).2=3*(↑(h+(r+1):ℕ):ℤ) := by
    simp only [nearPt,front]; omega
  have hbound : r+3 ≤ h := by simp only [Middle,nearPt,front] at hp; omega
  have he₀ : neighbors (structureAt (2*(h+(r+1)))) (nearPt h (r+1)) = ∅ :=
    gap_empty hh (by omega) _ (by omega) (by omega)
  constructor
  · intro ht
    have he := ht.1.2
    rw [he, Finset.mem_singleton] at hl
    subst u
    have hlt : r+3 < h := by
      by_contra! hm
      have hswap : (nearPt h (r+1)).swap = nearPt h (r+1) := by
        ext <;> simp only [nearPt,front,Prod.fst_swap,Prod.snd_swap] <;> omega
      have h₂ := swap_nbr.mpr (leg_in hh hr)
      rw [hswap,he, Finset.mem_singleton] at h₂
      simp only [Prod.ext_iff,legPt,front,Prod.fst_swap,Prod.snd_swap] at h₂
      omega
    refine ⟨?_,by omega,rfl⟩
    by_contra hn
    have hb := behind_ne (by omega) hs (near_next h r) (early_rise hh hlt ih (by omega))
      ⟨rfl,rfl⟩ he₀
    rw [he, Finset.mem_singleton] at hb
    simp only [Prod.ext_iff,ahead,nearPt,legPt,front] at hb
    omega
  · rintro ⟨ho,hlt,rfl⟩
    refine ⟨⟨middle_active hp (by omega),?_⟩,by rwa [Nat.add_sub_cancel]⟩
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hl)
    intro q he
    rw [Finset.mem_singleton]
    rcases odd_inputs hh hr ih hp hs he with ⟨_,hq|hq⟩|⟨heq,_⟩
    · exact hq
    · omega
    · simp only [Prod.ext_iff,nearPt,front,Prod.fst_swap,Prod.snd_swap] at heq
      omega

lemma near_step {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hr : r+1<h) (ih : Rays h r) :
    Rays h (r+1) := by
  intro p u hp hs
  constructor
  · intro ht
    rcases odd_inputs hh hr ih hp hs (new_neighbor ht) with ⟨rfl,_⟩|⟨rfl,_⟩
    · obtain ⟨ho,hlt,hu⟩ := (near_only hh hr ih hp).mp ht
      exact ⟨ho,hlt,.inl ⟨rfl,hu⟩⟩
    · have hp' := middle_swap hp
      have ht' := swap_new ht
      rw [Prod.swap_swap] at hp' ht'
      obtain ⟨ho,hlt,hu⟩ := (near_only hh hr ih hp').mp ht'
      exact ⟨ho,hlt,.inr ⟨rfl,by rw [← hu,Prod.swap_swap]⟩⟩
  · rintro ⟨ho,hlt,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact (near_only hh hr ih hp).mpr ⟨ho,hlt,rfl⟩
    · exact swap_new ((near_only hh hr ih (near_middle hlt)).mpr ⟨ho,hlt,rfl⟩)

lemma near_all {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (r : ℕ) (hr : r<h) : Rays h r := by
  induction r with
  | zero => exact near_base hh
  | succ r ih => exact near_step hh hr (ih (by omega))

-- Only the outer two units of the oblique front are used in this census.
def Band (n : ℕ) (p : Point) : Prop := 3*(n:ℤ) ≤ 2*(p.1+p.2)+4

lemma power_even {h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4 ≤ h) : h%2=0 := by
  obtain ⟨k,rfl⟩ := hh
  cases k with
  | zero => norm_num at hl
  | succ k => rw [pow_succ]; omega

lemma no_even_end {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4 ≤ h)
    (hr : r<h) (hs : h≤r+4) {p u : Point} (hp : Middle h p)
    (ht : NewTip (2*(h+r)+2) p u) (hb : Band (2*(h+r)+2) p) : False := by
  have hm : p.1+p.2=3*(↑(h+r:ℕ):ℤ)+1 := by
    have hu := point_bound (new_neighbor ht)
    rw [show 2*(h+r)+2=2*(h+(r+1)) by omega] at ht
    have hpar := (even_record ht).2
    unfold Band at hb
    have hno : p.1+p.2 ≠ 3*(↑(h+(r+1):ℕ):ℤ) := even_middle_cold hh hp ht.1
    have hor : p.1+p.2=3*(↑(h+r:ℕ):ℤ)+1 ∨ p.1+p.2=3*(↑(h+r:ℕ):ℤ)+2 := by omega
    rcases hor with hor|hor
    · exact hor
    · rw [hor] at hpar
      omega
  have hv := power_even hh hl
  have he := even_in hh hr (near_all hh r hr) (q:=u) hp hm
  obtain ⟨ho,hi,hq⟩ := he.mp (new_neighbor ht)
  have hm' : h=r+3 := by omega
  have ha : p = ahead h r ∧ p = (ahead h r).swap := by
    rcases hq with ⟨rfl,_⟩|⟨rfl,_⟩ <;> constructor <;> first | rfl |
     (ext <;>
      simp only [Prod.fst_swap,Prod.snd_swap,ahead,nearPt,front] <;> omega)
  have hx := (even_in hh hr (near_all hh r hr) hp hm).mpr
    ⟨ho,hi,.inl ⟨ha.1,rfl⟩⟩
  have hy := (even_in hh hr (near_all hh r hr) hp hm).mpr
    ⟨ho,hi,.inr ⟨ha.2,rfl⟩⟩
  rw [ht.1.2,Finset.mem_singleton] at hx hy
  have hz := hx.trans hy.symm
  simp only [Prod.ext_iff,Prod.fst_swap,Prod.snd_swap,nearPt,front] at hz
  omega

def elbow (h : ℕ) : Point := (3*(h:ℤ)-5,3*(h:ℤ)-4)

def elbowIn (h : ℕ) : Point := (3*(h:ℤ)-6,3*(h:ℤ)-3)

lemma elbow_coords {h r : ℕ} (he : h=r+3) :
    nearPt h r = elbow h ∧ legPt h r = elbowIn h := by
  simp only [Prod.ext_iff,nearPt,legPt,front,elbow,elbowIn]
  omega

lemma odd_end {h r : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4 ≤ h)
    (hr : r<h) (hs : h≤r+4) {p u : Point} (hp : Middle h p)
    (ht : NewTip (2*(h+r)+1) p u) (hb : Band (2*(h+r)+1) p) :
    h=r+3 ∧ ((p=elbow h ∧ u=elbowIn h) ∨ (p=(elbow h).swap ∧ u=(elbowIn h).swap)) := by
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
  obtain ⟨ho,hi,hq⟩ := (near_all hh r hr _ _ hp hm).mp ht
  have hv := power_even hh hl
  have he : h=r+3 := by omega
  obtain ⟨h₁,h₂⟩ := elbow_coords he
  rw [h₁,h₂] at hq
  exact ⟨he,hq⟩

lemma terminal {h n : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4 ≤ h)
    (hn : n+7 ≥ 4*h) (hn' : n < 4*h) {p u : Point} (hp : Middle h p)
    (ht : NewTip n p u) (hb : Band n p) :
    n+5=4*h ∧ ((p=elbow h ∧ u=elbowIn h) ∨ (p=(elbow h).swap ∧ u=(elbowIn h).swap)) := by
  obtain ⟨r,hr,hs,he⟩ : ∃ r : ℕ, r<h ∧ h≤r+4 ∧ (n=2*(h+r)+1 ∨ n=2*(h+r)+2) :=
    ⟨(n-1)/2-h,by omega,by omega,by omega⟩
  rcases he with rfl|rfl
  · obtain ⟨ht',hw⟩ := odd_end hh hl hr hs hp ht hb
    exact ⟨by omega,hw⟩
  · exact (no_even_end hh hl hr hs hp ht hb).elim

lemma elbow_tip {h n : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4 ≤ h) (hn : n+5=4*h) :
    Middle h (elbow h) ∧ NewTip n (elbow h) (elbowIn h) ∧ Band n (elbow h) := by
  obtain ⟨r,hr⟩ : ∃ r, h=r+3 := ⟨h-3,by omega⟩
  obtain ⟨h₁,h₂⟩ := elbow_coords hr
  have hv := power_even hh hl
  rw [← h₁,← h₂,show n=2*(h+r)+1 by omega]
  have hp : Middle h (nearPt h r) := near_middle (by omega)
  refine ⟨hp,?_,by simp only [Band,nearPt,front]; omega⟩
  exact (near_all hh r (by omega) _ _ hp (by simp only [nearPt,front]; omega)).mpr
    ⟨by omega,by omega,.inl ⟨rfl,rfl⟩⟩

def Miss (h : ℕ) (e : Edge) : Prop :=
  back h (2*(h:ℤ)) e ∉ structureAt (2*h) ∧ back (2*(h:ℤ)) h e ∉ structureAt (2*h)

def Residue (h n : ℕ) (e : Edge) : Prop :=
  e ∈ structureAt (n+1) ∧ e ∉ structureAt n ∧ Miss h e

def Emitted (h n : ℕ) (e : Edge) : Prop :=
  ∃ p q u : Point, e=mkEdge p q ∧ Middle h p ∧ NewTip n p u ∧ Turn u p q ∧ Band n p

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

lemma simple_emit {n h : ℕ} (hn : 0<n) {p q u : Point}
    (hp : Middle h p) (hq : Middle h q) (ht : NewTip n p u) (hturn : Turn u p q)
    (hb : Band n p) (hneq : q ≠ u) (ha : ¬Diag p q) :
    Residue h n (mkEdge p q) ∧ Emitted h n (mkEdge p q) := by
  have h₀ : mkEdge p q ∉ structureAt n := by
    intro he
    have h := (nbr_mk he).1
    rw [ht.1.2,Finset.mem_singleton] at h
    exact hneq h
  refine ⟨⟨newly (by omega) ?_,h₀,gap_miss hp hq⟩,p,q,u,rfl,hp,ht,hturn,hb⟩
  apply free_added (clear_all _)
  exact (free_pair _ _ _).mpr
    ⟨(raw_pair _ _).mpr (.inl ⟨ht.1.1,u,ht.1.2,hturn⟩),h₀,fun h => ha h.1⟩

def loPt (h : ℕ) : Point := (3*(h:ℤ)-5,3*(h:ℤ)-5)

def hiPt (h : ℕ) : Point := (3*(h:ℤ)-4,3*(h:ℤ)-4)

def cell (h : ℕ) : Finset Edge :=
  {mkEdge (elbow h) (loPt h), mkEdge (elbow h) (hiPt h),
   mkEdge (elbow h).swap (loPt h), mkEdge (elbow h).swap (hiPt h)}

lemma elbow_move (h : ℕ) (q : Point) :
    Turn (elbowIn h) (elbow h) q ↔ q=loPt h ∨ q=hiPt h := by
  have hd : ((elbow h).1-(elbowIn h).1,(elbow h).2-(elbowIn h).2) = ((1,-1):Point) := by
    ext <;> simp only [elbow,elbowIn] <;> omega
  unfold Turn
  rw [hd,show branchDirs (1,-1) = [(1,0),(0,-1)] by decide]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
    exists_eq_left]
  simp only [Prod.ext_iff,elbow,loPt,hiPt]
  omega

lemma second_move (h : ℕ) (q : Point) :
    Turn (elbowIn h).swap (elbow h).swap q ↔ q=loPt h ∨ q=hiPt h := by
  have hd : ((elbow h).swap.1-(elbowIn h).swap.1,(elbow h).swap.2-(elbowIn h).swap.2)
      = ((-1,1):Point) := by
    ext <;> simp only [elbow,elbowIn,Prod.fst_swap,Prod.snd_swap] <;> omega
  unfold Turn
  rw [hd,show branchDirs (-1,1) = [(-1,0),(0,1)] by decide]
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,
    exists_eq_left]
  simp only [Prod.ext_iff,elbow,loPt,hiPt,Prod.fst_swap,Prod.snd_swap]
  omega

lemma cell_size (h : ℕ) : (cell h).card = 4 := by
  have hh : ∀ p q u v : Point, mkEdge p q = mkEdge u v ↔
      (p=u ∧ q=v) ∨ (p=v ∧ q=u) := by
    intro p q u v
    refine ⟨edge_eq,?_⟩
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact edge_swap _ _
  unfold cell
  rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem,Finset.card_singleton]
  all_goals
    simp only [Finset.mem_insert,Finset.mem_singleton,hh,Prod.ext_iff,
      elbow,loPt,hiPt,Prod.fst_swap,Prod.snd_swap]
    omega

lemma on_cell {n h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4≤h)
    (hn : n+7 ≥ 4*h) (hn' : n<4*h) {e : Edge} (ht : Emitted h n e) :
    n+5=4*h ∧ e ∈ cell h := by
  obtain ⟨p,q,u,rfl,hp,ht,hd,hb⟩ := ht
  obtain ⟨he,hw⟩ := terminal hh hl hn hn' hp ht hb
  refine ⟨he,?_⟩
  rcases hw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases (elbow_move _ _).mp hd with rfl|rfl <;> simp [cell]
  · rcases (second_move _ _).mp hd with rfl|rfl <;> simp [cell]

lemma cell_live {n h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4≤h)
    (hn : n+5=4*h) {e : Edge} (he : e ∈ cell h) :
    Residue h n e ∧ Emitted h n e := by
  obtain ⟨hp,ht,hb⟩ := elbow_tip hh hl hn
  have hlower : Middle h (loPt h) := by simp only [Middle,loPt]; omega
  have hupper : Middle h (hiPt h) := by simp only [Middle,hiPt]; omega
  have hb' : Band n (elbow h).swap := by
    simp only [Band,Prod.fst_swap,Prod.snd_swap] at hb ⊢; omega
  simp only [cell,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl|rfl|rfl|rfl
  · refine simple_emit (by omega) hp hlower ht ((elbow_move _ _).mpr (.inl rfl)) hb ?_ ?_
    all_goals simp [Diag,Prod.ext_iff,loPt,elbow,elbowIn]
  · refine simple_emit (by omega) hp hupper ht ((elbow_move _ _).mpr (.inr rfl)) hb ?_ ?_
    all_goals simp [Diag,Prod.ext_iff,hiPt,elbow,elbowIn]
  · refine simple_emit (by omega) (middle_swap hp) hlower (swap_new ht)
      ((second_move _ _).mpr (.inl rfl)) hb' ?_ ?_
    all_goals
      simp [Diag,Prod.ext_iff,loPt,elbow,elbowIn]
  · refine simple_emit (by omega) (middle_swap hp) hupper (swap_new ht)
      ((second_move _ _).mpr (.inr rfl)) hb' ?_ ?_
    all_goals
      simp [Diag,Prod.ext_iff,hiPt,elbow,elbowIn]

lemma census {n h : ℕ} (hh : ∃ k : ℕ, h=2^k) (hl : 4≤h)
    (hn : n+7 ≥ 4*h) (hn' : n<4*h) (A : Finset Edge)
    (ha : ∀ e, e ∈ A ↔ Residue h n e ∧ Emitted h n e) :
    A.card = if n+5=4*h then 4 else 0 := by
  split
  next he =>
    have hf : A=cell h := by
      ext e
      rw [ha]
      exact ⟨fun ht => (on_cell hh hl hn hn' ht.2).2,cell_live hh hl he⟩
    rw [hf,cell_size]
  next he =>
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
      (fun e h => he (on_cell hh hl hn hn' ((ha e).mp h).2).1))

end GapCensus
open GapCensus

theorem OMA.solution : OMA.R_oeis_a194443_R1_H4_R1.H3 := by
  intro h n hh hl hn hn' A ha
  exact census hh hl hn hn' A ha
