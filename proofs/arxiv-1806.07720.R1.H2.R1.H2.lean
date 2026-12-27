import OMAReductions.R_arxiv_1806_07720_R1_H2_R1
import Mathlib

/-!
# Loose four-uniform cycles, the upper bound

Credit: @mjkang-estrella

The problem is Conjecture 1.3 in M. Shahsiah,
https://arxiv.org/pdf/1806.07720v1 . The registered statement is by @max-otc
at https://lefttosolve.com/p/arxiv-1806.07720 . The diagonal split is due to
@pmaster, https://github.com/lefttosolve2/open-math-agents/pull/124147 ,
and the off-diagonal lower bound and split by uniformity to @v3ai,
https://github.com/lefttosolve2/open-math-agents/pull/216190 .
This is the known k = 4 upper-bound step.

The result is Theorem 3.2 of G. R. Omidi and M. Shahsiah,
https://arxiv.org/pdf/1603.01697v2 . In particular, the local replacements
come from their Lemmas 2.3 and 2.4. We adapt their extension strategy
from Lemma 3.1 and prove their diagonal upper bound en route.
The list representation, shifts and two-edge base also occur in my
companion formalization of the three-uniform case
https://lefttosolve.com/p/arxiv-1806.07720.R1.H2.R1.H1 , following
Omidi and Shahsiah https://arxiv.org/pdf/1602.05386v1 .

Here the choice of one external vertex for the first blue edge of a
block precedes the choice of three candidates for the second blue
edge. This lets us avoid connecting both endpoints of one path to
each other. We maintain one or two disjoint paths and reserve one
external vertex until the last block. For the even diagonal upper
bound we stop one block earlier and add a single mixed edge. The
small cases are included by starting the induction with two edges
sharing two vertices. Each construction is verified directly in Lean.
-/

namespace LooseFour

open OMA.S_arxiv_1806_07720

variable {V : Type} [DecidableEq V] {c : Finset V → Bool} {b : Bool}
variable {x y z a d e f g u v w p q t i j k : V}
variable {l r s : List V} {n m : ℕ} {W F P S : Finset V}

def Edge (c : Finset V → Bool) (b : Bool) (x y z w : V) : Prop := c {x,y,z,w} = b

lemma Edge.order (h : Edge c b x y z w)
    (he : ∀ t, t = x ∨ t = y ∨ t = z ∨ t = w ↔ t = a ∨ t = d ∨ t = e ∨ t = f) :
    Edge c b a d e f := by
  have eq : ({x,y,z,w} : Finset V) = {a,d,e,f} := by ext; simp; apply he
  unfold Edge at *
  rwa [← eq]

lemma Edge.flip (h : Edge c b x y z w) : Edge c b w z y x :=
  h.order (by intro; tauto)

lemma opp (h : ¬ Edge c b x y z w) : Edge c (!b) x y z w := by
  unfold Edge at *
  cases b <;> simp_all

inductive Walk (c : Finset V → Bool) (b : Bool) : V → List V → V → Prop where
  | nil (x : V) : Walk c b x [] x
  | step {x a d y z : V} {l : List V} :
    Edge c b x a d y → Walk c b y l z → Walk c b x (a :: d :: y :: l) z

def Wheel (c : Finset V → Bool) (b : Bool) (n : ℕ) : Prop :=
  ∃ x l, Walk c b x l x ∧ l.Nodup ∧ l.length = 3 * n

lemma Walk.append (h : Walk c b x l y) (g : Walk c b y r z) : Walk c b x (l ++ r) z := by
  induction h with
  | nil => exact g
  | step e _ ih => exact .step e (ih g)

omit [DecidableEq V] in
lemma byThree {C : List V → Prop} (nil : C []) (one : ∀ a, C [a])
    (two : ∀ a d, C [a,d]) (step : ∀ a d p s, C s → C (a::d::p::s)) (l : List V) : C l := by
  induction hlen : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    obtain _|⟨a,_|⟨d,_|⟨p,s⟩⟩⟩ := l
    · exact nil
    · exact one _
    · exact two _ _
    · exact step a d p s (ih s.length (by simp at hlen; omega) s rfl)

lemma Walk.last (h : Walk c b x (l ++ [z]) y) : y = z := by
  induction l using byThree generalizing x with
  | nil => cases h
  | one => cases h
  | two => cases h; rename_i h; cases h; rfl
  | step a d p l ih => cases h; exact ih (by assumption)

lemma Walk.rev (h : Walk c b x (l ++ [y]) y) : Walk c b y (l.reverse ++ [x]) x := by
  induction l using byThree generalizing x with
  | nil => cases h
  | one => cases h
  | two =>
    cases h with
    | step e h => cases h; exact .step e.flip (.nil _)
  | step a d p l ih =>
    cases h with
    | step e h =>
      simpa using (ih h).append (.step e.flip (.nil _))

lemma Walk.tail (h : Walk c b x l y) (ne : l ≠ []) :
    ∃ s a d, l = s ++ [a,d,y] := by
  induction h with
  | nil => contradiction
  | @step x a d z t r e h ih =>
    by_cases hr : r = []
    · subst r; cases h; exact ⟨[],a,d,rfl⟩
    obtain ⟨s,v,w,rfl⟩ := ih hr
    exact ⟨a::d::z::s, v, w, rfl⟩

lemma Walk.stop (h : Walk c b x (l ++ [a,d,y]) y) :
    ∃ z, Walk c b x l z ∧ Edge c b z a d y := by
  induction l using byThree generalizing x with
  | nil => cases h; exact ⟨_,.nil _,by assumption⟩
  | one => cases h; rename_i h; cases h
  | two => cases h; rename_i h; cases h
  | step a d p l ih =>
    cases h with
    | step e h =>
      obtain ⟨t,hw,he⟩ := ih h
      exact ⟨t,.step e hw,he⟩

lemma Walk.shift (h : Walk c b x (l ++ [a,d,y]) y) (hu : u ∈ [a,d,y]) :
    ∃ v w, [v,w,u].Perm [a,d,y] ∧ Walk c b x (l ++ [v,w,u]) u := by
  obtain ⟨p,hp,e⟩ := h.stop
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact ⟨y,d,by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega,
      hp.append (.step (e.order (by intro;tauto)) (.nil _))⟩
  · exact ⟨a,y,by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega,
      hp.append (.step (e.order (by intro;tauto)) (.nil _))⟩
  · exact ⟨a,d,List.Perm.refl _,h⟩

/-- Unused portion of a red cycle with a preceding triple whose
members are interchangeable as the start of a replacement. -/
def Board (c : Finset V → Bool) (b : Bool) (W : Finset V) (n : ℕ)
    (v w x : V) (s : List V) : Prop :=
  ∃ r, Walk c b x (s ++ r ++ [v,w,x]) x ∧ (s ++ r ++ [v,w,x]).Nodup ∧
    (s ++ r ++ [v,w,x]).length = 3 * n ∧ ∀ u ∈ W, u ∉ s ++ r ++ [v,w,x]

lemma Board.next (h : Board c b W n v w x (a::d::p::e::f::q::s)) :
    Board c b W n e f q s := by
  obtain ⟨r,hw,nd,le,out⟩ := h
  cases hw with
  | step g hw =>
    cases hw with
    | step h rem =>
      refine ⟨r ++ [v,w,x,a,d,p], ?_, ?_, ?_, ?_⟩
      · simpa using rem.append (.step g (.step h (.nil _)))
      · have hr : ([a,d,p,e,f,q] ++ (s ++ r ++ [v,w,x])).Nodup := nd
        simpa using List.perm_append_comm.nodup_iff.mp hr
      · simp at le ⊢; omega
      · simp at out ⊢; grind only

lemma Board.clean (h : Board c b W n v w x s) :
    (v :: w :: x :: s).Nodup ∧ ∀ u ∈ W, u ∉ v :: w :: x :: s := by
  obtain ⟨r,_,nd,_,out⟩ := h
  have hn : (v :: w :: x :: (s ++ r)).Nodup := List.perm_append_comm.nodup_iff.mp nd
  simp [List.nodup_append] at hn out ⊢; grind only

/-- A red replacement from u to q cannot add three vertices. -/
def Block (c : Finset V → Bool) (b : Bool) (W : Finset V) (u q : V) (l : List V) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, [i,j,k].Nodup → ∀ r : List V,
    r.Perm (i::j::k::l) → ¬Walk c b u (r ++ [q]) q

lemma block_aux (no : ¬ Wheel c b (n+1)) (hu : u ∈ [v,w,x])
    (h : Walk c b q (r ++ [v,w,x]) x) (nd : (l ++ q :: (r ++ [v,w,x])).Nodup)
    (len : (l ++ q :: (r ++ [v,w,x])).length = 3 * n)
    (out : ∀ z ∈ W, z ∉ l ++ q :: (r ++ [v,w,x])) :
    Block c b W u q l := by
  intro i hi j hj k hk hn t perm path
  obtain ⟨v',w',pr,rem⟩ := h.shift hu
  apply no
  refine ⟨_,_,path.append rem,?_,?_⟩
  · have hn' := (List.nodup_append (l₁:=[i,j,k]) (l₂:=l ++ q :: (r ++ [v,w,x]))).mpr
        ⟨hn,nd,fun a ha b hb eq => out a (by simp at ha;grind only) (eq.symm ▸ hb)⟩
    have pp := (perm.append_right (q :: (r ++ [v,w,x]))).nodup_iff.mpr hn'
    simpa using (pr.append_left (t ++ q::r)).nodup_iff.mpr (by simpa using pp)
  · have := perm.length_eq
    simp at len this ⊢; omega

lemma Board.block (no : ¬ Wheel c b (n+1)) (hu : u ∈ [v,w,x])
    (h : Board c b W n v w x (a::d::p::e::f::q::s)) :
    Block c b W u q [a,d,p,e,f] := by
  obtain ⟨r,hw,nd,len,out⟩ := h
  cases hw with
  | step _ hw => cases hw with
    | step _ rem => exact block_aux no hu rem nd len out

lemma Board.single (no : ¬ Wheel c b (n+1)) (hu : u ∈ [v,w,x])
    (h : Board c b W n v w x (a::d::p::s)) :
    Block c b W u p [a,d] := by
  obtain ⟨r,hw,nd,len,out⟩ := h
  cases hw with
  | step _ rem => exact block_aux no hu rem nd len out

lemma Block.cover (h : Block c b W u p [a,d])
    (hi : i ∈ W) (hj : j ∈ W) (hk : k ∈ W) (hn : [i,j,k].Nodup) :
    Edge c (!b) j i u a ∨ Edge c (!b) j k d p := by
  by_cases e : Edge c b j i u a
  · right; apply opp; intro f
    exact h i hi j hj k hk hn [a,i,j,k,d] (by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega)
      (.step (e.order (by intro;tauto)) (.step f (.nil _)))
  · exact Or.inl (opp e)

/-- A two-edge blue path from i to j, with five distinct intermediate
vertices in the current block and a spare start for the next block. -/
def Piece (c : Finset V → Bool) (b : Bool) (u a d p e f q i j : V) : Prop :=
  ∃ l w, Walk c b i (l ++ [j]) j ∧ l.length = 5 ∧ l.Nodup ∧
    w ∈ [e,f,q] ∧ w ∉ l ∧ ∀ r ∈ l, r ∈ [u,a,d,p,e,f,q]

lemma Piece.rev (h : Piece c b u a d p e f q i j) : Piece c b u a d p e f q j i := by
  obtain ⟨l,w,hw,len,nd,hw',hn,mem⟩ := h
  exact ⟨_,_,hw.rev,by simp [len],by simp [nd],hw',by simp [hn],by simpa using mem⟩

def Triple (W : Finset V) (i j k : V) : Prop := i ∈ W ∧ j ∈ W ∧ k ∈ W ∧ [i,j,k].Nodup

set_option maxHeartbeats 700000 in
/-- First use a proposed triple of external labels for the replacement f.
After a blue edge has been found, *any* subsequent triple of labels
suffices to complete a piece. A caller will choose the second triple
to avoid simultaneous use of two endpoints of the same path. -/
lemma choosePiece (h : Block c b W u q [a,d,p,e,f]) (nd : [u,a,d,p,e,f,q].Nodup)
    (tri : Triple W i j k) :
    ∃ y ∈ [i,j,k], ∀ r s t, Triple W r s t →
      ∃ z ∈ [r,s,t], Piece c (!b) u a d p e f q y z := by
  have first : Edge c (!b) u i a e ∨ Edge c (!b) a j d f ∨ Edge c (!b) d k p q := by
    obtain ⟨hi,hj,hk,hn⟩ := tri
    by_cases h1 : Edge c b u i a e
    · by_cases h2 : Edge c b a j d f
      · right; right; apply opp; intro h3
        exact h i hi j hj k hk hn [i,e,a,j,f,d,k,p]
          (by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega)
          (.step (h1.order (by intro;tauto)) (.step (h2.order (by intro;tauto)) (.step h3 (.nil _))))
      · exact Or.inr (Or.inl (opp h2))
    · exact Or.inl (opp h1)
  rcases first with h1|h2|h3
  · refine ⟨i,by simp,?_⟩
    intro r s t hst
    obtain ⟨hr,hs,ht,hn⟩ := hst
    have aux : Edge c (!b) u r f d ∨ Edge c (!b) d s a p ∨ Edge c (!b) p t e q := by
      by_cases g1 : Edge c b u r f d
      · by_cases g2 : Edge c b d s a p
        · right; right; apply opp; intro g3
          exact h r hr s hs t ht hn [r,f,d,s,a,p,t,e]
            (by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega)
            (.step g1 (.step g2 (.step g3 (.nil _))))
        · exact Or.inr (Or.inl (opp g2))
      · exact Or.inl (opp g1)
    rcases aux with g|g|g
    · refine ⟨r,by simp,[a,e,u,f,d],q,.step (h1.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only
    · refine ⟨s,by simp,[u,e,a,d,p],f,.step (h1.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only
    · refine ⟨t,by simp,[u,a,e,p,q],f,.step (h1.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only
  · refine ⟨j,by simp,?_⟩
    intro r s t hst
    obtain ⟨hr,hs,ht,hn⟩ := hst
    have aux : Edge c (!b) u r a e ∨ Edge c (!b) e s f p ∨ Edge c (!b) p t d q := by
      by_cases g1 : Edge c b u r a e
      · by_cases g2 : Edge c b e s f p
        · right; right; apply opp; intro g3
          exact h r hr s hs t ht hn [r,a,e,s,f,p,t,d]
            (by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega)
            (.step g1 (.step g2 (.step g3 (.nil _))))
        · exact Or.inr (Or.inl (opp g2))
      · exact Or.inl (opp g1)
    rcases aux with g|g|g
    · refine ⟨r,by simp,[d,f,a,u,e],q,.step (h2.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only
    · refine ⟨s,by simp,[a,d,f,e,p],q,.step (h2.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only
    · refine ⟨t,by simp,[a,f,d,p,q],e,.step (h2.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only
  · refine ⟨k,by simp,?_⟩
    intro r s t hst
    obtain ⟨hr,hs,ht,hn⟩ := hst
    have aux : Edge c (!b) u r d e ∨ Edge c (!b) e s p a ∨ Edge c (!b) a t f q := by
      by_cases g1 : Edge c b u r d e
      · by_cases g2 : Edge c b e s p a
        · right; right; apply opp; intro g3
          exact h r hr s hs t ht hn [r,d,e,s,p,a,t,f]
            (by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega)
            (.step g1 (.step g2 (.step g3 (.nil _))))
        · exact Or.inr (Or.inl (opp g2))
      · exact Or.inl (opp g1)
    rcases aux with g|g|g
    · refine ⟨r,by simp,[p,q,d,u,e],f,.step (h3.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only
    · refine ⟨s,by simp,[d,q,p,e,a],f,.step (h3.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only
    · refine ⟨t,by simp,[d,p,q,a,f],e,.step (h3.order (by intro;tauto))
        (.step (g.order (by intro;tauto)) (.nil _)),rfl,?_,by simp,?_,?_⟩
      all_goals simp at nd ⊢ <;> grind only

variable {L M D : ℕ} {T A B : Finset V}

/-- The list l consists of the internal vertices. Endpoint disjointness
is handled separately, by reserving every vertex in P. -/
def Road (c : Finset V → Bool) (b : Bool) (n : ℕ) (i : V) (l : List V) (j : V) : Prop :=
  Walk c b i (l ++ [j]) j ∧ l.length + 1 = 3*n ∧ l.Nodup

lemma Road.rev (path : Road c b n i l j) : Road c b n j l.reverse i :=
  ⟨path.1.rev,by simpa using path.2.1,by simp [path.2.2]⟩

lemma Road.orient (path : Road c b n i l j) (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j)
    (hx : x ∈ [i,j]) :
    ∃ y r, Road c b n x r y ∧ y ∈ P ∧ y ≠ x ∧ (y = i ∨ y = j) ∧
      ∀ w, w ∈ r ↔ w ∈ l := by
  simp at hx
  rcases hx with rfl|rfl
  · exact ⟨_,_,path,hj,hne.symm,Or.inr rfl,by simp⟩
  · exact ⟨_,_,path.rev,hi,hne,Or.inl rfl,by simp⟩

lemma Road.link (h : Road c b n x l y) (g : Road c b m y r z)
    (hl : y ∉ l) (hr : y ∉ r) (sep : ∀ v ∈ l, v ∉ r) :
    Road c b (n+m) x (l ++ y::r) z := by
  refine ⟨by simpa using h.1.append g.1,?_,?_⟩
  · have := h.2.1; have := g.2.1; simp;omega
  · exact List.nodup_append.mpr ⟨h.2.2,List.nodup_cons.mpr ⟨hr,g.2.2⟩,by
      intro i hi j hj eq
      subst j
      simp at hj; have := sep _ hi; grind only⟩

lemma Road.close (h : Road c b n x l x) (hx : x ∉ l) : Wheel c b n :=
  ⟨_,_,h.1,List.nodup_append_comm.mp (show ([x] ++ l).Nodup from
     List.nodup_cons.mpr ⟨hx,h.2.2⟩),by simpa using h.2.1⟩

def Clear (P S : Finset V) (l : List V) : Prop := ∀ v ∈ l, v ∉ P ∧ v ∉ S

omit [DecidableEq V] in
lemma Clear.avoid (h : Clear P S l) (hx : x ∈ P) : x ∉ l := fun hl => (h _ hl).1 hx
omit [DecidableEq V] in
lemma Clear.rev (h : Clear P S l) : Clear P S l.reverse := by simpa [Clear] using h
omit [DecidableEq V] in
lemma Clear.sub (h : Clear P S l) (hP : A ⊆ P) (hS : T ⊆ S) : Clear A T l :=
  fun _ hv => ⟨fun ha => (h _ hv).1 (hP ha),fun ht => (h _ hv).2 (hS ht)⟩

/-- Either one or two vertex-disjoint paths. The parameter D keeps track
of available outside vertices after paying for one per block. -/
inductive Group (c : Finset V → Bool) (b : Bool) (n D : ℕ) (P S : Finset V) : Prop where
  | one {i j : V} {l : List V} :
    D+1 ≤ P.card → i ∈ P → j ∈ P → i ≠ j → Road c b n i l j → Clear P S l → Group c b n D P S
  | two {i j k p : V} {m L : ℕ} {l r : List V} :
    D+2 ≤ P.card → i ∈ P → j ∈ P → k ∈ P → p ∈ P → [i,j,k,p].Nodup →
    m+L = n → Road c b m i l j → Road c b L k r p → Clear P S l → Clear P S r →
    (∀ v ∈ l, v ∉ r) → Group c b n D P S

lemma Group.lower (h : Group c b n D P S) (le : M ≤ D) (sub : T ⊆ S) :
    Group c b n M P T := by
  cases h with
  | one sz hi hj neq h hc =>
    exact .one (by omega) hi hj neq h (hc.sub (Finset.Subset.refl _) sub)
  | two sz hi hj hk hp hn hl h g hc gc sep =>
    exact .two (by omega) hi hj hk hp hn hl h g (hc.sub (Finset.Subset.refl _) sub)
      (gc.sub (Finset.Subset.refl _) sub) sep

/-- A fresh stretch fits within the reserved area S of the previous group,
with T and the whole external pool still reserved. -/
def Fresh (P S T : Finset V) (s : List V) : Prop :=
  (∀ y ∈ s, y ∈ S) ∧ Clear P T s ∧ T ⊆ S

omit [DecidableEq V] in
lemma Fresh.sep (fr : Fresh P S T s) (old : Clear P S l) : ∀ v ∈ l, v ∉ s :=
  fun v hv hs => (old v hv).2 (fr.1 v hs)

lemma Fresh.attach (fr : Fresh P S T s) (path : Road c b n x l i)
    (f : Road c b M i s j) (old : Clear P S l) (hi : i ∈ P) (hT : i ∉ T) :
    Road c b (n+M) x (l ++ i::s) j ∧ Clear (P.erase i) T (l ++ i::s) := by
  refine ⟨path.link f (old.avoid hi) (fr.2.1.avoid hi) (fr.sep old),?_⟩
  intro v hv
  simp at hv
  rcases hv with hv|rfl|hv
  · exact old.sub (Finset.erase_subset _ _) fr.2.2 _ hv
  · exact ⟨Finset.notMem_erase _ _,hT⟩
  · exact fr.2.1.sub (Finset.erase_subset _ _) (Finset.Subset.refl _) _ hv

lemma Fresh.extendOne (fr : Fresh P S T s) (path : Road c b n x l i)
    (f : Road c b M i s j) (old : Clear P S l) (hi : i ∈ P) (hx : x ∈ P) (hj : j ∈ P)
    (hn : [i,x,j].Nodup) (hT : i ∉ T) (sz : D+2 ≤ P.card) :
    Group c b (n+M) D (P.erase i) T := by
  obtain ⟨hw,hc⟩ := fr.attach path f old hi hT
  simp at hn
  exact .one (by rw [Finset.card_erase_of_mem hi];omega) (by simp [hx];grind only)
    (by simp [hj];grind only) hn.2 hw hc

lemma Fresh.extendTwo (fr : Fresh P S T s) (path : Road c b n x l i)
    (f : Road c b M i s j) (path' : Road c b m k r p)
    (old : Clear P S l) (old' : Clear P S r) (sep : ∀ v ∈ l, v ∉ r)
    (hi : i ∈ P) (hx : x ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hp : p ∈ P)
    (hn : [i,x,j,k,p].Nodup) (hT : i ∉ T) (sz : D+3 ≤ P.card) :
    Group c b (n+m+M) D (P.erase i) T := by
  obtain ⟨hw,hc⟩ := fr.attach path f old hi hT
  have hn' := (List.nodup_cons.mp hn).2
  simp at hn
  refine .two (by rw [Finset.card_erase_of_mem hi];omega) (by simp [hx];grind only)
    (by simp [hj];grind only) (by simp [hk];grind only) (by simp [hp];grind only)
    hn' (by omega : n+M+m=n+m+M) hw path' hc (old'.sub (Finset.erase_subset _ _) fr.2.2) ?_
  intro v hv hr
  have := fr.sep old' v hr
  have := old'.avoid hi
  simp at hv;grind only

lemma Fresh.merge (fr : Fresh P S T s) (path : Road c b n x l i)
    (f : Road c b M i s j) (path' : Road c b m j r p)
    (old : Clear P S l) (old' : Clear P S r) (sep : ∀ v ∈ l, v ∉ r)
    (hi : i ∈ P) (hx : x ∈ P) (hj : j ∈ P) (hp : p ∈ P)
    (hn : [i,x,j,p].Nodup) (hT : i ∉ T) (hT' : j ∉ T) (sz : D+3 ≤ P.card) :
    Group c b (n+m+M) D ((P.erase i).erase j) T := by
  obtain ⟨hw,hc⟩ := fr.attach path f old hi hT
  simp at hn
  have hj' : j ∈ P.erase i := by simp [hj]; grind only
  have hdis : ∀ v ∈ l ++ i::s, v ∉ r := by
    intro v hv hr
    have := fr.sep old' v hr
    have := old'.avoid hi
    simp at hv;grind only
  have joined := hw.link path' (hc.avoid hj') (old'.avoid hj) hdis
  rw [show n+M+m=n+m+M by omega] at joined
  refine .one (by rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi];omega)
    (by simp [hx];grind only) (by simp [hp];grind only) (by grind only) joined ?_
  intro v hv
  rw [List.mem_append,List.mem_cons] at hv
  rcases hv with hv|rfl|hv
  · exact hc.sub (Finset.erase_subset _ _) (Finset.Subset.refl _) _ hv
  · exact ⟨Finset.notMem_erase _ _,hT'⟩
  · exact old'.sub ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) fr.2.2 _ hv

variable {G : Finset V → Prop}

def Move (c : Finset V → Bool) (b : Bool) (M : ℕ) (P S : Finset V) (G : Finset V → Prop)
    (i j : V) : Prop := ∃ T s, G T ∧ Road c b M i s j ∧ Fresh P S T s

lemma Move.rev (h : Move c b M P S G i j) : Move c b M P S G j i := by
  obtain ⟨T,s,g,f,fr⟩ := h
  exact ⟨_,_,g,f.rev,by simpa using fr.1,fr.2.1.rev,fr.2.2⟩

def Offer (c : Finset V → Bool) (b : Bool) (M : ℕ) (P S : Finset V) (G : Finset V → Prop) : Prop :=
  ∀ i j k, Triple P i j k → ∃ y ∈ [i,j,k], ∀ r s t, Triple P r s t →
    ∃ z ∈ [r,s,t], Move c b M P S G y z

def Next (c : Finset V → Bool) (b : Bool) (n D : ℕ) (P : Finset V) (G : Finset V → Prop) : Prop :=
  ∃ T, G T ∧ ∃ P' ⊆ P, Group c b n D P' T

lemma newThree (h : 3 ≤ P.card) :
    ∃ i j k, Triple P i j k := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp (show 1 < (P.erase i).card by
    rw [Finset.card_erase_of_mem hi];omega)
  simp at hj hk
  exact ⟨i,j,k,hi,hj.2,hk.2,by simp;grind only⟩

lemma Offer.first (offer : Offer c b M P S G) (h : 4 ≤ P.card) (sz : D+1 ≤ P.card) :
    Next c b M D P G := by
  obtain ⟨i,j,k,ht⟩ := newThree (show 3 ≤ P.card by omega)
  obtain ⟨y,hy,f⟩ := offer i j k ht
  have yp : y ∈ P := by unfold Triple at ht; simp at hy; grind only
  obtain ⟨r,s,t,hr,hs,ht,nd⟩ := newThree (show 3 ≤ (P.erase y).card by
    rw [Finset.card_erase_of_mem yp];omega)
  simp at hr hs ht
  obtain ⟨z,hz,T,l,good,path,fr⟩ := f r s t ⟨hr.2,hs.2,ht.2,nd⟩
  simp at hz
  exact ⟨T,good,P,Finset.Subset.refl _,.one sz yp (by grind only) (by grind only) path fr.2.1⟩

lemma Offer.one (offer : Offer c b M P S G) (sz : D+2 ≤ P.card) (h : 5 ≤ P.card)
    (hi : i ∈ P) (hj : j ∈ P) (hne : i ≠ j) (path : Road c b n i l j) (old : Clear P S l)
    (ex : ∀ T, G T → i ∉ T ∧ j ∉ T) :
    Next c b (n+M) D P G := by
  have hj' := Finset.mem_erase.mpr ⟨hne.symm,hj⟩
  obtain ⟨r,s,t,hr,hs,ht,nd⟩ := newThree (show 3 ≤ ((P.erase i).erase j).card by
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi];omega)
  simp at hr hs ht
  obtain ⟨y,hy,f⟩ := offer r s t ⟨hr.2.2,hs.2.2,ht.2.2,nd⟩
  have yp : y ∈ P ∧ y ≠ i ∧ y ≠ j := by simp at hy;grind only
  obtain ⟨v,hv,vne⟩ : ∃ v ∈ [r,s,t], y ≠ v := by
    simp at nd
    by_cases eq : y = r
    · exact ⟨s,by simp,by grind only⟩
    · exact ⟨r,by simp,eq⟩
  simp at hv
  obtain ⟨z,hz,hmove⟩ := f i j v ⟨hi,hj,by grind only,by simp;grind only⟩
  by_cases zold : z ∈ [i,j]
  · obtain ⟨T,s',good,road,fr⟩ := hmove.rev
    obtain ⟨p,l',hpath,ph,pz,po,eq⟩ := path.orient hi hj hne zold
    have old' : Clear P S l' := fun w hw => old w ((eq w).mp hw)
    simp at zold
    have := ex T good
    exact ⟨_,good,_,Finset.erase_subset z P,fr.extendOne hpath.rev road old'.rev
      (by grind only) ph yp.1 (by simp;grind only) (by grind only) sz⟩
  · obtain ⟨T,s',good,road,fr⟩ := hmove
    simp at hz zold
    exact ⟨_,good,P,Finset.Subset.refl _,.two sz hi hj yp.1 (by grind only)
      (by simp;grind only) rfl path road (old.sub (Finset.Subset.refl _) fr.2.2) fr.2.1 (fr.sep old)⟩

lemma doTwo (sz : D+3 ≤ P.card) (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hp : p ∈ P)
    (hu : u ∈ P) (hn : [i,j,k,p,u].Nodup)
    (path : Road c b n i l j) (path' : Road c b m k r p) (old : Clear P S l) (old' : Clear P S r)
    (sep : ∀ v ∈ l, v ∉ r) (ex : ∀ T, G T → ∀ v ∈ [i,j,k,p], v ∉ T)
    (hx : x ∈ [i,j]) (hy : y ∈ [k,p,u]) (move : Move c b M P S G x y) :
    Next c b (n+m+M) D P G := by
  obtain ⟨a,s,h,ha,ne,ha',eq⟩ := path.orient hi hj (by simp at hn;grind only) hx
  have clear : Clear P S s := fun w hw => old w ((eq w).mp hw)
  have dis : ∀ w ∈ s.reverse, w ∉ r := fun w hw => sep w ((eq w).mp (List.mem_reverse.mp hw))
  obtain ⟨T,t,good,road,fr⟩ := move
  have ex' := ex T good
  simp at hn hx ex'
  have xp : x ∈ P := by grind only
  have xt : x ∉ T := by grind only
  by_cases hnew : y = u
  · subst y
    exact ⟨_,good,_,Finset.erase_subset _ _, fr.extendTwo h.rev road path'
      clear.rev old' dis xp ha hu hk hp (by simp;grind only) xt sz⟩
  · have hy' : y ∈ [k,p] := by simp at hy ⊢; grind only
    obtain ⟨d,s',h',hd,ne',hd',eq'⟩ := path'.orient hk hp (by grind only) hy'
    have clear' : Clear P S s' := fun w hw => old' w ((eq' w).mp hw)
    have dis' : ∀ w ∈ s.reverse, w ∉ s' := fun w hw hh => dis w hw ((eq' w).mp hh)
    simp at hy'
    exact ⟨_,good,_, (Finset.erase_subset y _).trans (Finset.erase_subset x _),
      fr.merge h.rev road h' clear.rev clear' dis' xp ha (by grind only) hd
        (by simp;grind only) xt (by grind only) sz⟩

lemma Offer.two (offer : Offer c b M P S G) (sz : D+3 ≤ P.card) (h : 5 ≤ P.card)
    (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hp : p ∈ P) (hn : [i,j,k,p].Nodup)
    (path : Road c b n i l j) (path' : Road c b m k r p) (old : Clear P S l) (old' : Clear P S r)
    (sep : ∀ v ∈ l, v ∉ r) (ex : ∀ T, G T → ∀ v ∈ [i,j,k,p], v ∉ T) :
    Next c b (n+m+M) D P G := by
  have elt : ∃ u ∈ P, u ∉ [i,j,k,p] := by
    by_contra! he
    have sub : P ⊆ [i,j,k,p].toFinset := fun v hv => List.mem_toFinset.mpr (he v hv)
    have := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    simp at this; omega
  obtain ⟨u,hu,hu'⟩ := elt
  simp at hn hu'
  have L (a d : V) := doTwo (x:=a) (y:=d) (M:=M) sz hi hj hk hp hu (by simp;grind only) path path' old old' sep ex
  have R (a d : V) := doTwo (x:=a) (y:=d) (M:=M) sz hk hp hi hj hu (by simp;grind only) path' path old' old
    (fun v h1 h2 => sep v h2 h1) (G:=G) (by intro T hT; have := ex _ hT; simp at this ⊢;grind only)
  obtain ⟨v,hv,f⟩ := offer i k u ⟨hi,hk,hu,by simp;grind only⟩
  simp at hv
  rcases hv with rfl|rfl|rfl
  · obtain ⟨y,hy,g⟩ := f k p u ⟨hk,hp,hu,by simp;grind only⟩
    exact L _ _ (by simp) hy g
  · obtain ⟨y,hy,g⟩ := f i j u ⟨hi,hj,hu,by simp;grind only⟩
    rw [Nat.add_comm n m]; exact R _ _ (by simp) hy g
  · obtain ⟨y,hy,g⟩ := f i j k ⟨hi,hj,hk,by simp;grind only⟩
    simp at hy
    rcases hy with hy|hy
    · exact L _ _ (by simp [hy]) (by simp) g.rev
    · rcases hy with hy|hy
      · exact L _ _ (by simp [hy]) (by simp) g.rev
      · rw [Nat.add_comm n m]; exact R _ _ (by simp [hy]) (by simp) g.rev
def reserve (u : V) (s : List V) (A : Finset V) : Finset V :=
  insert u (s.toFinset ∪ A)

def Rest (e f q : V) (s : List V) (A : Finset V) (T : Finset V) : Prop :=
  ∃ w ∈ [e,f,q], T = reserve w s A

lemma Board.offer (no : ¬ Wheel c b (n+1)) (board : Board c b W n v w x (a::d::p::e::f::q::s))
    (hu : u ∈ [v,w,x]) (sub : P ⊆ W)
    (ha : ∀ y ∈ A, y ∉ [u,a,d,p,e,f,q]) :
    Offer c (!b) 2 P (reserve u (a::d::p::e::f::q::s) A) (Rest e f q s A) := by
  intro i j k ht
  have lift : ∀ {r s t}, Triple P r s t → Triple W r s t :=
    fun h => ⟨sub h.1,sub h.2.1,sub h.2.2.1,h.2.2.2⟩
  obtain ⟨nd,out⟩ := board.clean
  have hn : [u,a,d,p,e,f,q].Nodup := by simp at nd hu ⊢;grind only
  obtain ⟨y,hy,h⟩ := choosePiece (board.block no hu) hn (lift ht)
  refine ⟨_,hy,?_⟩
  intro r t z ht'
  obtain ⟨g,hg,l,o,hw,len,hnd,ho,hn',mem⟩ := h _ _ _ (lift ht')
  refine ⟨g,hg,_,l,⟨o,ho,rfl⟩,⟨hw,by omega,hnd⟩,?_,?_,?_⟩
  · intro y hy; have := mem _ hy; simp [reserve] at this ⊢;grind only
  · intro y hy
    have hh := mem _ hy
    have ay : y ∉ A := fun h' => ha _ h' hh
    have wy : y ∉ W := by
      intro h'
      have := out _ h'
      simp at this hu hh;grind only
    refine ⟨fun h' => wy (sub h'),?_⟩
    simp [reserve] at nd hu hh ⊢;grind only
  · intro y hy; simp [reserve] at ho hy ⊢;grind only

lemma Offer.extend (offer : Offer c b M (insert z P) S G) (group : Group c b n D P S)
    (hD : 3 ≤ D) (hz : z ∈ S) (hz' : z ∉ P) (ex : ∀ T, G T → ∀ v ∈ P, v ∉ T) :
    Next c b (n+M) D (insert z P) G := by
  have add : ∀ {l}, Clear P S l → Clear (insert z P) S l := by
    intro l hl v hv
    obtain ⟨h1,h2⟩ := hl _ hv
    exact ⟨by simp;grind only,h2⟩
  have sz' := Finset.card_insert_of_notMem hz'
  have inc : ∀ {i}, i ∈ P → i ∈ insert z P := fun hi => Finset.mem_insert_of_mem hi
  cases group with
  | one sz hi hj hn hw hc =>
    exact offer.one (by omega) (by omega) (inc hi) (inc hj) hn hw (add hc)
      (fun T hT => ⟨ex T hT _ hi,ex T hT _ hj⟩)
  | two sz hi hj hk hp hn hl hw hw' hc hc' sep =>
    subst n
    exact offer.two (by omega) (by omega) (inc hi) (inc hj) (inc hk) (inc hp) hn hw hw'
      (add hc) (add hc') sep (by
        intro T hT v hv
        apply ex T hT v; simp at hv;grind only)

omit [DecidableEq V] in
lemma splitList (l : List V) (m : ℕ) (hm : m ≤ l.length) :
    ∃ r s, l = r ++ s ∧ r.length = m :=
  ⟨l.take m,l.drop m,(List.take_append_drop _ _).symm,by simp [hm]⟩

omit [DecidableEq V] in
lemma suffix6 (h : s.length = 6*(n+1)) :
    ∃ r v w x a d p, s = r ++ [v,w,x,a,d,p] ∧ r.length = 6*n := by
  obtain ⟨r,t,rfl,le⟩ := splitList s (6*n) (by omega)
  have hl : t.length = 6 := by simp at h;omega
  obtain _|⟨v,_|⟨w,_|⟨x,_|⟨a,_|⟨d,_|⟨p,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩ := t <;> simp at hl
  exact ⟨_,_,_,_,_,_,_,rfl,le⟩

set_option maxHeartbeats 600000 in
/-- At least three extra labels suffice. Keep z available until the
last block so it is never an internal vertex of either blue path. -/
lemma build (no : ¬ Wheel c b (n+1)) (hD : 3 ≤ D) (m : ℕ)
    (len : l.length + 3 = 6*(m+1)) (h : Board c b W n v w x (l ++ e::f::q::s))
    (sub : F ⊆ W) (sz : m+1+D ≤ F.card) (hz : z ∈ F)
    (ha : ∀ y ∈ A, y ∉ x::l ++ e::f::q::s) (hf : ∀ y ∈ F, y ≠ z → y ∉ A) :
    Board c b W n e f q s ∧ Next c (!b) (2*(m+1)) D F (Rest e f q s A) := by
  induction m generalizing A F z l e f q s with
  | zero =>
    obtain _|⟨a,_|⟨d,_|⟨p,_|⟨_,_⟩⟩⟩⟩ := l <;> simp at len
    have h' : Board c b W n v w x (a::d::p::e::f::q::s) := h
    refine ⟨h'.next, (h'.offer no (show x ∈ [v,w,x] by simp) sub ?_).first (by omega) (by omega)⟩
    intro y hy; have := ha y hy; simp at this ⊢;grind only
  | succ m ih =>
    obtain ⟨L,R,eq,ll⟩ := splitList l 3 (by omega)
    have rr : R.length = 6*(m+1) := by rw [eq] at len; simp at len;omega
    obtain ⟨r,v',w',x',a,d,p,rfl,hr⟩ := suffix6 rr
    subst l
    have sz' : m+1+D ≤ (F.erase z).card := by rw [Finset.card_erase_of_mem hz];omega
    obtain ⟨z',hz'⟩ := Finset.card_pos.mp (show 0 < (F.erase z).card by omega)
    have h' : Board c b W n v w x
        ((L ++ r) ++ v'::w'::x'::a::d::p::e::f::q::s) := by simpa using h
    have ha' : ∀ y ∈ insert z A, y ∉ x::(L ++ r) ++ v'::w'::x'::a::d::p::e::f::q::s := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · have := h'.clean.2 _ (sub hz);simp at this ⊢;grind only
      · simpa using ha _ hy
    have hf' : ∀ y ∈ F.erase z, y ≠ z' → y ∉ insert z A := by
      intro y hy _
      obtain ⟨hne,hy⟩ := Finset.mem_erase.mp hy
      simp [hne,hf y hy hne]
    obtain ⟨board,T,⟨u,hu,rfl⟩,P,inc,group⟩ :=
      ih (by simp [ll,hr];omega) h' ((Finset.erase_subset z F).trans sub) sz' hz' ha' hf'
    have ins : insert z P ⊆ F := Finset.insert_subset_iff.mpr
      ⟨hz,inc.trans (Finset.erase_subset _ _)⟩
    have zs : z ∉ P := fun h => Finset.notMem_erase _ _ (inc h)
    have guard : ∀ y ∈ insert z A, y ∉ [u,a,d,p,e,f,q] := by
      intro y hy; have := ha' y hy;simp at hu this ⊢;grind only
    have offer := board.offer no hu (ins.trans sub) guard
    have ex : ∀ T, Rest e f q s (insert z A) T → ∀ y ∈ P, y ∉ T := by
      rintro T ⟨t,ht,rfl⟩ y hy
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp (inc hy)
      have out := board.clean.2 y (sub mem)
      simp [reserve,hf y mem ne,ne] at ht out ⊢;grind only
    obtain ⟨T,⟨t,ht,rfl⟩,P',sub',group'⟩ := offer.extend group hD (by simp [reserve]) zs ex
    rw [show 2*(m+1)+2=2*(m+1+1) by omega] at group'
    refine ⟨board.next,_,⟨t,ht,rfl⟩,_,sub'.trans ins, group'.lower le_rfl ?_⟩
    intro y hy; simp [reserve] at hy ⊢;grind only

lemma closeOne (path : Road c b n i l j) (back : Walk c b j (s ++ [i]) i)
    (len : s.length + 1 = 3*m) (cl : Clear P S l) (hi : i ∈ P) (hj : j ∈ P)
    (nd : (i::j::s).Nodup) (mem : ∀ v ∈ s, v ∈ P ∨ v ∈ S) : Wheel c b (n+m) := by
  obtain ⟨h1,h2⟩ := List.nodup_cons.mp nd
  obtain ⟨h3,h4⟩ := List.nodup_cons.mp h2
  have sep : ∀ v ∈ l, v ∉ s := by
    intro v hv hs; have := mem _ hs; have := cl _ hv; grind only
  have h : Road c b m j s i := ⟨back,len,h4⟩
  exact (path.link h (cl.avoid hj) h3 sep).close (by simp [cl.avoid hi,h1])

lemma closeTwo {R : List V} (path : Road c b n i l j) (path' : Road c b m k r p)
    (cl : Clear P S l) (cr : Clear P S r) (sep : ∀ v ∈ l, v ∉ r)
    (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (hp : p ∈ P)
    (bridge : Edge c b j a d k) (back : Walk c b p (R ++ [i]) i)
    (len : R.length+1 = 3*M) (nd : (i::j::k::p::a::d::R).Nodup)
    (mem : ∀ v ∈ a::d::R, v ∈ P ∨ v ∈ S) : Wheel c b (n+m+(1+M)) := by
  have hl : ∀ v ∈ a::d::R, v ∉ l ∧ v ∉ r := by
    intro v hv
    have := mem _ hv
    exact ⟨fun h => by have := cl _ h;grind only,fun h => by have := cr _ h;grind only⟩
  have hh : Road c b 1 j [a,d] k := ⟨.step bridge (.nil _),rfl,by simp at nd ⊢;grind only⟩
  have ij := cl.avoid hj; have ik := cl.avoid hk; have ip := cl.avoid hp; have ii := cl.avoid hi
  have rj := cr.avoid hj; have rk := cr.avoid hk; have rp := cr.avoid hp; have ri := cr.avoid hi
  simp at hl nd
  have h1 := path.link hh ij (by simp;grind only) (by intro v hv; simp;grind only)
  have h2 := h1.link path' (by simp;grind only) rk (by intro v hv; simp at hv;grind only)
  have last : Road c b M p R i := ⟨back,len,by grind only⟩
  have h3 := h2.link last (by simp;grind only) (by grind only) (by
    intro v hv hr; simp at hv;grind only)
  rw [show n+m+(1+M) = n+1+m+M by omega]
  exact h3.close (by simp;grind only)

def Bridge (c : Finset V → Bool) (b : Bool) (W : Finset V) (a d z e f q : V) : Prop :=
  ∀ x ∈ [e,f,q], ∀ y ∈ [a,d,z], ∀ i ∈ W, i ≠ z → ∀ j ∈ W, j ≠ z → i ≠ j →
    Edge c b i x y j

lemma force (no : ¬ Wheel c b (n+1)) (e' : Edge c b z a d x)
    (h : Walk c b x (l ++ [e,f,q]) q) (nd : (l ++ [e,f,q,a,d,x]).Nodup)
    (le : l.length + 6 = 3*n) (hz : z ∈ W) (out : ∀ i ∈ W, i ∉ l ++ [e,f,q,a,d,x]) :
    Bridge c (!b) W a d z e f q := by
  intro w hw y hy i hi hiz j hj hjz hij
  apply opp
  intro bad
  obtain ⟨u,v,perm,path⟩ := h.shift hw
  have aux : ∃ p r, [y,p,r].Perm [z,a,d] ∧ Edge c b y p r x := by
    simp at hy
    rcases hy with rfl|rfl|rfl
    · exact ⟨z,d,by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega,
        e'.order (by intro;tauto)⟩
    · exact ⟨z,a,by rw [List.perm_iff_count]; intro; simp [List.count_cons];omega,
        e'.order (by intro;tauto)⟩
    · exact ⟨a,d,List.Perm.refl _,e'⟩
  obtain ⟨p,r,pr,g⟩ := aux
  apply no
  refine ⟨_,_,path.append (.step (bad.order (a:=w) (d:=i) (e:=j) (f:=y) (by intro; tauto))
    (.step g (.nil _))),?_,by simp;omega⟩
  have ext : ([i,j,z] ++ (l ++ [e,f,q,a,d,x])).Nodup :=
    List.nodup_append.mpr ⟨by simp [hiz,hjz,hij],nd,by
      intro t ht t' ht' eq
      exact out t (by simp at ht;grind only) (eq.symm ▸ ht')⟩
  have hp := List.perm_append_comm.nodup_iff.mp ext
  have rel : [u,v,w,i,j,y,p,r,x].Perm [e,f,q,a,d,x,i,j,z] := by
    rw [List.perm_iff_count] at perm pr ⊢
    intro t; have := perm t; have := pr t; simp [List.count_cons] at *; omega
  simpa using (rel.append_left l).nodup_iff.mpr (by simpa using hp)

omit [DecidableEq V] in
lemma pickFree (P : Finset V) (l : List V) (sz : l.length < P.card) :
    ∃ i ∈ P, i ∉ l := by
  classical
  by_contra! h
  have := (Finset.card_le_card (show P ⊆ l.toFinset from fun i hi =>
    List.mem_toFinset.mpr (h i hi))).trans (List.toFinset_card_le _)
  omega

lemma Bridge.strap (br : Bridge c b W a d z e f q) (hx : x ∈ [e,f,q]) (hy : y ∈ [a,d,z])
    (hi : i ∈ W) (hj : j ∈ W) (hu : u ∈ W) (hn : [i,j,u].Nodup) :
    Edge c b i x (if z = i ∨ z = j then u else y) j := by
  simp at hn
  by_cases h : z = i
  · rw [if_pos (Or.inl h)]
    exact (br x hx z (by simp) u hu (by grind only) j hj (by grind only) (by grind only)).order
      (by subst z;intro;tauto)
  by_cases h' : z = j
  · rw [if_pos (Or.inr h')]
    exact (br x hx z (by simp) i hi (by grind only) u hu (by grind only) (by grind only)).order
      (by subst z;intro;tauto)
  rw [if_neg (by tauto)]
  exact br x hx y hy i hi (by grind only) j hj (by grind only) hn.1.1

def Frame (W S : Finset V) (a d z e f q : V) : Prop :=
  [a,d,e,f,q].Nodup ∧ (∀ u ∈ W, u ∉ [a,d,e,f,q]) ∧ ∀ u ∈ [a,d,z,e,f,q], u ∈ S

set_option maxHeartbeats 700000 in
lemma evenFinish (br : Bridge c b W a d z e f q) (frm : Frame W S a d z e f q)
    (sub : P ⊆ W) (grp : Group c b n 3 P S) : Wheel c b (n+2) := by
  obtain ⟨nd,out,mem⟩ := frm
  simp at nd mem
  cases grp with
  | @one i j l sz hi hj ne path cl =>
    obtain ⟨h,hh,hn⟩ := pickFree P [i,j,z] (by simp;omega)
    obtain ⟨u,hu,un⟩ := pickFree P [i,j,h] (by simp;omega)
    simp at hn un
    have r := br.strap (x:=e) (y:=a) (by simp) (by simp) (sub hj) (sub hh) (sub hu)
      (by simp;grind only)
    have t := br.strap (x:=f) (y:=d) (by simp) (by simp) (sub hh) (sub hi) (sub hu)
      (by simp;grind only)
    have oi := out _ (sub hi)
    have oj := out _ (sub hj)
    have oh := out _ (sub hh)
    have ou := out _ (sub hu)
    apply closeOne (s:=[e,if z = j ∨ z = h then u else a,h,f,if z = h ∨ z = i then u else d]) path (.step r (.step t (.nil _)) :
      Walk c b j ([e,if z = j ∨ z = h then u else a,h,f,if z = h ∨ z = i then u else d] ++ [i]) i)
      (by rfl) cl hi hj
    · simp at oi oj oh ou ⊢; split_ifs <;> grind only
    · simp;split_ifs <;> grind only
  | @two i j k p m L l r sz hi hj hk hp hn eq path path' cl cr sep =>
    obtain ⟨u,hu,un⟩ := pickFree P [i,j,k,p] (by simp;omega)
    simp at hn un
    have h := br.strap (x:=e) (y:=a) (by simp) (by simp) (sub hj) (sub hk) (sub hu)
      (by simp;grind only)
    have g := br.strap (x:=f) (y:=d) (by simp) (by simp) (sub hp) (sub hi) (sub hu)
      (by simp;grind only)
    have oi := out _ (sub hi)
    have oj := out _ (sub hj)
    have ok := out _ (sub hk)
    have op := out _ (sub hp)
    have ou := out _ (sub hu)
    subst n
    apply closeTwo (R:=[f,if z = p ∨ z = i then u else d]) path path' cl cr sep hi hj hk hp h
      (.step g (.nil _) : Walk c b p ([f,if z = p ∨ z = i then u else d] ++ [i]) i)
      (by rfl : [f,if z = p ∨ z = i then u else d].length+1=3*1)
    · simp at oi oj ok op ou ⊢; split_ifs <;> grind only
    · simp;split_ifs <;> grind only

set_option maxHeartbeats 700000 in
lemma oddFinish (hzW : z ∈ W) (br : Bridge c b W a d z e f q) (frm : Frame W S a d z e f q)
    (sub : P ⊆ W.erase z) (grp : Group c b n 3 P S) : Wheel c b (n+3) := by
  obtain ⟨nd,out,mem⟩ := frm
  have clear : ∀ v ∈ P, v ∉ [a,d,z,e,f,q] := by
    intro v hv; obtain ⟨ne,h⟩ := Finset.mem_erase.mp (sub hv)
    have := out _ h; simp at this ⊢;grind only
  have bridge : ∀ x ∈ [e,f,q], ∀ y ∈ [a,d,z], ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Edge c b i x y j :=
    fun x hx y hy i hi j hj => br _ hx _ hy _ (Finset.mem_erase.mp (sub hi)).2
      (Finset.mem_erase.mp (sub hi)).1 _ (Finset.mem_erase.mp (sub hj)).2 (Finset.mem_erase.mp (sub hj)).1
  have hz := out _ hzW
  simp at nd mem hz
  cases grp with
  | @one i j l sz hi hj ne path cl =>
    obtain ⟨h,hh,hn⟩ := pickFree P [i,j] (by simp;omega)
    obtain ⟨u,hu,un⟩ := pickFree P [i,j,h] (by simp;omega)
    simp at hn un
    have r := bridge e (by simp) a (by simp) _ hj _ hh (by grind only)
    have t := bridge f (by simp) d (by simp) _ hh _ hu (by grind only)
    have g := bridge q (by simp) z (by simp) _ hu _ hi (by grind only)
    have oi := clear _ hi
    have oj := clear _ hj
    have oh := clear _ hh
    have ou := clear _ hu
    apply closeOne (s:=[e,a,h,f,d,u,q,z]) path (.step r (.step t (.step g (.nil _))) :
      Walk c b j ([e,a,h,f,d,u,q,z] ++ [i]) i) (by rfl) cl hi hj
    · simp at oi oj oh ou ⊢;grind only
    · simp;grind only
  | @two i j k p m L l r sz hi hj hk hp hn eq path path' cl cr sep =>
    obtain ⟨u,hu,un⟩ := pickFree P [i,j,k,p] (by simp;omega)
    simp at hn un
    have h := bridge e (by simp) a (by simp) _ hj _ hk (by grind only)
    have g := bridge f (by simp) d (by simp) _ hp _ hu (by grind only)
    have t := bridge q (by simp) z (by simp) _ hu _ hi (by grind only)
    have oi := clear _ hi
    have oj := clear _ hj
    have ok := clear _ hk
    have op := clear _ hp
    have ou := clear _ hu
    subst n
    apply closeTwo (R:=[f,d,u,q,z]) path path' cl cr sep hi hj hk hp h
      (.step g (.step t (.nil _)) : Walk c b p ([f,d,u,q,z] ++ [i]) i)
      (by rfl : [f,d,u,q,z].length+1=3*2)
    · simp at oi oj ok op ou ⊢;grind only
    · simp;grind only

/-- During an even diagonal extension use two fewer block edges, then
attach a single mixed edge to one endpoint. -/
lemma Board.extra (no : ¬ Wheel c b (n+1))
    (board : Board c b W n v w x (a::d::p::e::f::q::s)) (hu : u ∈ [v,w,x])
    (ha : ∀ y ∈ A, y ∉ [u,a,d,p]) (sub : P ⊆ W) (tri : Triple P i j k) :
    ∃ z ∈ [i,k], ∃ t, Road c (!b) 1 j t z ∧
      Fresh P (reserve u (a::d::p::e::f::q::s) A) (reserve e (f::q::s) A) t := by
  obtain ⟨nd,out⟩ := board.clean
  obtain ⟨hi,hj,hk,hn⟩ := tri
  have aux : ∀ t : List V, (∀ g ∈ t, g ∈ [u,a,d,p]) →
      Fresh P (reserve u (a::d::p::e::f::q::s) A) (reserve e (f::q::s) A) t := by
    intro t mem
    refine ⟨?_,?_,?_⟩
    · intro g hg; have := mem g hg; simp [reserve] at this ⊢;grind only
    · intro g hg
      have g' := mem g hg
      have ag : g ∉ A := fun h => ha g h g'
      constructor
      · intro h'; have := out _ (sub h'); simp at g' hu this;grind only
      · simp [reserve] at g' nd hu ⊢;grind only
    · intro g hg; simp [reserve] at hg ⊢;grind only
  rcases (board.single no hu).cover (sub hi) (sub hj) (sub hk) hn with h|h
  · exact ⟨i,by simp,[u,a],⟨.step (h.order (by intro;tauto)) (.nil _),rfl,
      by simp at nd hu ⊢;grind only⟩,aux _ (by simp)⟩
  · exact ⟨k,by simp,[d,p],⟨.step (h.order (by intro;tauto)) (.nil _),rfl,
      by simp at nd ⊢;grind only⟩,aux _ (by simp)⟩

lemma Board.extraFirst (no : ¬ Wheel c b (n+1))
    (board : Board c b W n v w x (a::d::p::e::f::q::s)) (hu : u ∈ [v,w,x])
    (ha : ∀ y ∈ A, y ∉ [u,a,d,p]) (sub : P ⊆ W) (sz : 4 ≤ P.card) :
    Group c (!b) 1 3 P (reserve e (f::q::s) A) := by
  obtain ⟨i,j,k,hi,hj,hk,hn⟩ := newThree (P:=P) (by omega)
  obtain ⟨z,hz,t,path,fr⟩ := board.extra no hu ha sub (i:=i) (j:=j) (k:=k) ⟨hi,hj,hk,hn⟩
  simp at hz hn
  exact .one sz hj (by grind only) (by grind only) path fr.2.1

lemma Board.extraNext (no : ¬ Wheel c b (n+1))
    (board : Board c b W n v w x (a::d::p::e::f::q::s)) (hu : u ∈ [v,w,x])
    (ha : ∀ y ∈ A, y ∉ [u,a,d,p]) (sub : P ⊆ W) (hp : ∀ y ∈ P, y ∉ A)
    (group : Group c (!b) m 4 P (reserve u (a::d::p::e::f::q::s) A)) :
    ∃ P' ⊆ P, Group c (!b) (m+1) 3 P' (reserve e (f::q::s) A) := by
  have ex : ∀ y ∈ P, y ∉ reserve e (f::q::s) A := by
    intro y hy; have := board.clean.2 _ (sub hy); simp [reserve,hp y hy] at this ⊢;grind only
  cases group with
  | @one i j l sz hi hj ne path cl =>
    obtain ⟨g,hg,gn⟩ := pickFree P [i,j] (by simp;omega)
    obtain ⟨h,hh,hn⟩ := pickFree P [i,j,g] (by simp;omega)
    simp at gn hn
    obtain ⟨z,hz,t,fresh,fr⟩ := board.extra no hu ha sub (i:=g) (j:=j) (k:=h)
      ⟨hg,hj,hh,by simp;grind only⟩
    simp at hz
    exact ⟨_, Finset.erase_subset _ _,fr.extendOne path fresh cl hj hi
      (by grind only) (by simp;grind only) (ex _ hj) sz⟩
  | @two i j k r L M l s' sz hi hj hk hr nd eq path path' cl cr sep =>
    obtain ⟨g,hg,gn⟩ := pickFree P [i,j,k,r] (by simp;omega)
    obtain ⟨h,hh,hn⟩ := pickFree P [i,j,k,r,g] (by simp;omega)
    simp at gn hn nd
    obtain ⟨z,hz,t,fresh,fr⟩ := board.extra no hu ha sub (i:=g) (j:=j) (k:=h)
      ⟨hg,hj,hh,by simp;grind only⟩
    simp at hz
    subst m
    exact ⟨_, Finset.erase_subset _ _,fr.extendTwo path fresh path' cl cr sep hj hi
      (by grind only) hk hr (by simp;grind only) (ex _ hj) sz⟩

lemma bridge_triangle (br : Bridge c b W a d z e f q) (hz : z ∈ W)
    (sz : 4 ≤ W.card) (nd : [a,d,e,f,q].Nodup) (out : ∀ y ∈ W, y ∉ [a,d,e,f,q]) :
    Wheel c b 3 := by
  obtain ⟨i,j,k,hi,hj,hk,hn⟩ := newThree (P:=W.erase z)
    (by rw [Finset.card_erase_of_mem hz];omega)
  simp at hi hj hk hn
  have o1 := out _ hi.2
  have o2 := out _ hj.2
  have o3 := out _ hk.2
  have o4 := out _ hz
  exact ⟨i,_,.step (br e (by simp) a (by simp) i hi.2 hi.1 j hj.2 hj.1 (by grind only))
    (.step (br f (by simp) d (by simp) j hj.2 hj.1 k hk.2 hk.1 (by grind only))
      (.step (br q (by simp) z (by simp) k hk.2 hk.1 i hi.2 hi.1 (by grind only)) (.nil _))),
    by simp at o1 o2 o3 o4 nd ⊢;grind only,rfl⟩

lemma useBlocks (no : ¬ Wheel c b (n+1)) (hD : 3 ≤ D) (hM : 1 ≤ M)
    (len : l.length = 6*M) (board : Board c b W n a d x (l ++ s))
    (sub : F ⊆ W) (sz : M+D ≤ F.card) (hz : z ∈ W)
    (sel : t ∈ F) (hz' : z ∈ F → z = t) :
    ∃ v w y u, Board c b W n v w y s ∧ u ∈ [v,w,y] ∧
      (∀ g ∈ ({a,d,z} : Finset V), g ∉ u::s) ∧
      ∃ P ⊆ F, Group c (!b) (2*M) D P (reserve u s {a,d,z}) := by
  cases M with
  | zero => omega
  | succ m =>
    obtain ⟨r,v,w,y,e,f,q,rfl,hr⟩ := suffix6 len
    have hh : Board c b W n a d x ((r ++ [v,w,y]) ++ e::f::q::s) := by simpa using board
    have hn := board.clean.1
    have out := board.clean.2
    have guard : ∀ g ∈ ({a,d,z} : Finset V), g ∉ x::(r ++ [v,w,y]) ++ e::f::q::s := by
      intro g hg
      have := out _ hz
      simp at hg hn this ⊢; rcases hg with rfl|rfl|rfl <;> grind only
    have gf : ∀ g ∈ F, g ≠ t → g ∉ ({a,d,z} : Finset V) := by
      intro g hg gt
      have := out _ (sub hg)
      simp at this ⊢;grind only
    obtain ⟨h',T,⟨u,hu,rfl⟩,P,inc,group⟩ :=
      build no hD m (by simp [hr];omega) hh sub sz sel guard gf
    refine ⟨e,f,q,u,h',hu,?_,P,inc,group⟩
    intro g hg; have := guard _ hg; simp at this hu ⊢;grind only

lemma endFrame (board : Board c b W n a d x (l ++ [e,f,q])) (z : V)
    (mem : ∀ v ∈ [a,d,z,e,f,q], v ∈ S) : Frame W S a d z e f q := by
  obtain ⟨nd,out⟩ := board.clean
  exact ⟨by simp [List.nodup_append] at nd ⊢;grind only,
    by simp at out ⊢;grind only, mem⟩

lemma finalEven (no : ¬ Wheel c b (n+1)) (board : Board c b W n a d x (l ++ [e,f,q]))
    (br : Bridge c (!b) W a d z e f q) (hz : z ∈ W) (hM : 1 ≤ M)
    (size : M+3 ≤ W.card) (len : 6*M ≤ l.length) : Wheel c (!b) (2*M+2) := by
  obtain ⟨pre,r,rfl,lp⟩ := splitList _ _ len
  rw [List.append_assoc] at board
  obtain ⟨_,_,_,u,_,_,_,P,sub,grp⟩ :=
    useBlocks no (D:=3) le_rfl hM lp board (Finset.Subset.refl _) size hz hz (fun _ => rfl)
  rw [← List.append_assoc] at board
  exact evenFinish br (endFrame board z (by simp [reserve])) sub grp

lemma finalOdd (no : ¬ Wheel c b (n+1)) (board : Board c b W n a d x (l ++ [e,f,q]))
    (br : Bridge c (!b) W a d z e f q) (hz : z ∈ W)
    (size : M+4 ≤ W.card) (len : 6*M ≤ l.length) : Wheel c (!b) (2*M+3) := by
  by_cases hm : M = 0
  · subst M
    have h := endFrame (S:=[a,d,z,e,f,q].toFinset) board z (by simp)
    exact bridge_triangle br hz (by omega) h.1 h.2.1
  obtain ⟨pre,r,rfl,lp⟩ := splitList _ _ len
  rw [List.append_assoc] at board
  have sz : M+3 ≤ (W.erase z).card := by rw [Finset.card_erase_of_mem hz];omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0 < (W.erase z).card)
  obtain ⟨_,_,_,u,_,_,_,P,sub,grp⟩ :=
    useBlocks no (D:=3) le_rfl (by omega : 1 ≤ M) lp board (Finset.erase_subset _ _) sz hz ht
      (fun he => (Finset.notMem_erase _ _ he).elim)
  rw [← List.append_assoc] at board
  exact oddFinish hz br (endFrame board z (by simp [reserve])) sub grp

lemma diagonalEven (no : ¬ Wheel c b (n+1)) (board : Board c b W n a d x (l ++ [e,f,q]))
    (br : Bridge c (!b) W a d z e f q) (hz : z ∈ W)
    (size : M+5 ≤ W.card) (len : l.length = 6*M+3) : Wheel c (!b) (2*M+4) := by
  have sz : M+4 ≤ (W.erase z).card := by rw [Finset.card_erase_of_mem hz];omega
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by omega : 0 < (W.erase z).card)
  obtain ⟨pre,r,rfl,lp⟩ := splitList l (6*M) (by omega)
  simp [lp] at len
  obtain _|⟨g,_|⟨h,_|⟨p,_|⟨_,_⟩⟩⟩⟩ := r <;> simp at len
  have frm := endFrame (S:=reserve e [f,q] {a,d,z}) board z (by simp [reserve])
  rw [List.append_assoc] at board
  have ex : ∀ y ∈ W.erase z, y ∉ ({a,d,z} : Finset V) := by
    intro y hy
    have := board.clean.2 _ (Finset.mem_of_mem_erase hy)
    simp at hy this ⊢;grind only
  by_cases hm : M = 0
  · subst M
    simp at lp
    subst pre
    have ha : ∀ y ∈ ({a,d,z} : Finset V), y ∉ [x,g,h,p] := by
      have hn := board.clean.1;have ho := board.clean.2 _ hz
      simp at hn ho ⊢;grind only
    have group := board.extraFirst no (show x ∈ [a,d,x] by simp) ha (Finset.erase_subset z W) (by omega)
    exact oddFinish hz br frm (Finset.Subset.refl _) group
  obtain ⟨v,w,y,u,board',hu,ha,P,sub,grp⟩ :=
    useBlocks no (D:=4) (by decide) (by omega : 1 ≤ M) lp board (Finset.erase_subset _ _) sz hz ht
      (fun he => (Finset.notMem_erase _ _ he).elim)
  have gu : ∀ y ∈ ({a,d,z} : Finset V), y ∉ [u,g,h,p] := by
    intro y hy; have := ha y hy;simp at this ⊢;grind only
  obtain ⟨P',sub',grp'⟩ := board'.extraNext no hu gu (sub.trans (Finset.erase_subset z W))
    (fun y hy => ex _ (sub hy)) grp
  exact oddFinish hz br frm (sub'.trans sub) grp'

lemma anchor (no : ¬ Wheel c b (n+1)) (hm : 3 ≤ m) (hmn : m ≤ n+1)
    (sz : (m-1)/2+3 ≤ W.card) (diag : m=n+1 → m/2+3 ≤ W.card) (hz : z ∈ W)
    (hw : Walk c b x s y) (edge : Edge c b y a d x) (ez : Edge c b z a d x)
    (nd : (s ++ [a,d,x]).Nodup) (out : ∀ i ∈ W, i ∉ s ++ [a,d,x])
    (len : (s ++ [a,d,x]).length = 3*n) : Wheel c (!b) m := by
  obtain ⟨l,e,f,rfl⟩ := hw.tail (by intro h; rw [h] at len;simp at len;omega)
  simp at len
  have br := force no ez hw (by simpa using nd) (by omega) hz (by simpa using out)
  have board : Board c b W n a d x (l ++ [e,f,y]) :=
    ⟨[],by simpa using hw.append (.step edge (.nil _)),by simpa using nd,by simp;omega,by simpa using out⟩
  by_cases even : m%2=0
  · by_cases he : m=n+1
    · rw [show m=2*((m-4)/2)+4 by omega]
      have := diag he
      exact diagonalEven no board br hz (by omega) (by omega)
    · rw [show m=2*((m-2)/2)+2 by omega]
      exact finalEven no board br hz (by omega) (by omega) (by omega)
  · rw [show m=2*((m-3)/2)+3 by omega]
    exact finalOdd no board br hz (by omega) (by omega)

/-- Both triples of consecutive vertices on each red edge can be
completed to a blue edge by every outside vertex. -/
inductive Trim (c : Finset V → Bool) (b : Bool) (W : Finset V) : V → List V → V → Prop where
  | nil (x : V) : Trim c b W x [] x
  | step {x a d y z : V} {l : List V} :
      (∀ i ∈ W, Edge c b i x a d ∧ Edge c b i a d y) →
      Trim c b W y l z → Trim c b W x (a :: d :: y :: l) z

lemma breakAt (h : Walk c b x l y) (bad : ¬ Trim c (!b) W x l y) :
    ∃ p a d q s r z, l = s ++ a::d::q::r ∧ Walk c b x s p ∧ Edge c b p a d q ∧
      Walk c b q r y ∧ z ∈ W ∧ (Edge c b z d a p ∨ Edge c b z a d q) := by
  induction h with
  | nil => exact False.elim (bad (.nil _))
  | @step x a d q y l e h ih =>
    by_cases h1 : ∃ z ∈ W, Edge c b z d a x ∨ Edge c b z a d q
    · obtain ⟨z,hz,hz'⟩ := h1
      exact ⟨x,a,d,q,[],l,z,rfl,.nil _,e,h,hz,hz'⟩
    have bad' : ¬ Trim c (!b) W q l y := by
      intro good; apply bad
      refine .step ?_ good
      intro z hz
      exact ⟨(opp (fun h' => h1 ⟨z,hz,Or.inl h'⟩ : ¬ Edge c b z d a x)).order (by intro;tauto),
        opp (fun h' => h1 ⟨z,hz,Or.inr h'⟩)⟩
    obtain ⟨p,g,f,t,s,r,z,eq,hp,hf,hr,hz,hz'⟩ := ih bad'
    exact ⟨p,g,f,t,a::d::q::s,r,z,by rw [eq]; rfl,.step e hp,hf,hr,hz,hz'⟩

lemma reverseOrder (h : Walk c b x l y) (nd : (l ++ [a,d,x]).Nodup)
    (out : ∀ i ∈ W, i ∉ l ++ [a,d,x]) (len : (l ++ [a,d,x]).length = 3*n)
    (hn : 2 ≤ n) :
    ∃ r, Walk c b y r x ∧ (r ++ [d,a,y]).Nodup ∧
      (∀ i ∈ W, i ∉ r ++ [d,a,y]) ∧ (r ++ [d,a,y]).length = 3*n := by
  obtain ⟨s,e,f,rfl⟩ := h.tail (by intro h;rw [h] at len;simp at len; omega)
  have h' : Walk c b x ((s ++ [e,f]) ++ [y]) y := by simpa using h
  refine ⟨_,h'.rev,?_,?_,by simp at len ⊢;omega⟩
  · have pp : [y,a,d,x].Perm [x,d,a,y] := by
      rw [List.perm_iff_count]; intro;simp [List.count_cons];omega
    have n' : ((s ++ [e,f]) ++ [y,a,d,x]).Nodup := by simpa using nd
    have nr := List.nodup_append.mp ((pp.append_left _).nodup_iff.mp n')
    rw [List.append_assoc,List.nodup_append]
    exact ⟨List.nodup_reverse.mpr nr.1,nr.2.1, fun v hv => nr.2.2 v (List.mem_reverse.mp hv)⟩
  · simp at out ⊢;grind only

lemma pureCycle (no : ¬ Wheel c b (n+1)) (none : ¬ Wheel c (!b) m)
    (hm : 3 ≤ m) (hmn : m ≤ n+1) (sz : (m-1)/2+3 ≤ W.card) (diag : m=n+1 → m/2+3 ≤ W.card)
    (h : Walk c b x l x) (nd : l.Nodup) (out : ∀ i ∈ W, i ∉ l) (len : l.length = 3*n) :
    Trim c (!b) W x l x := by
  by_contra bad
  apply none
  obtain ⟨p,a,d,q,s,r,z,rfl,hp,e,hr,hz,g⟩ := breakAt h bad
  have path := hr.append hp
  have nd' : (r ++ s ++ [a,d,q]).Nodup := by
    have h1 : ((a::d::q::r) ++ s).Nodup := List.perm_append_comm.nodup_iff.mp nd
    exact List.perm_append_comm.nodup_iff.mp (show ([a,d,q] ++ (r ++ s)).Nodup from h1)
  have len' : (r ++ s ++ [a,d,q]).length = 3*n := by simp at len ⊢;omega
  have out' : ∀ i ∈ W, i ∉ r ++ s ++ [a,d,q] := by simp at out ⊢;grind only
  rcases g with g|g
  · obtain ⟨l,rev,hn,ho,hl⟩ := reverseOrder path nd' out' len' (by omega)
    exact anchor no hm hmn sz diag hz rev e.flip g hn ho hl
  · exact anchor no hm hmn sz diag hz path e g nd' out' len'

lemma Trim.endPt (h : Trim c b W x l y) (ne : l ≠ []) : y ∈ l := by
  induction h with
  | nil => contradiction
  | @step x a d p q r _ h ih =>
    by_cases hr : r = []
    · subst r; cases h; simp
    · simp [ih hr]

lemma Trim.last (h : Trim c b W x l y) (ne : l ≠ [])
    (hi : i ∈ W) : ∃ a d r, l = r ++ [a,d,y] ∧ Edge c b i a d y := by
  induction h with
  | nil => contradiction
  | @step x a d p q r e h ih =>
    by_cases hr : r = []
    · subst r; cases h; exact ⟨_,_,[],rfl,(e i hi).2⟩
    obtain ⟨g,f,t,rfl,hg⟩ := ih hr
    exact ⟨g,f,a::d::p::t,rfl,hg⟩

set_option maxHeartbeats 600000 in
lemma zigzag (h : Trim c b W x s y) (hn : 1 ≤ n) (len : 3*n ≤ s.length)
    (nd : s.Nodup) (out : ∀ v ∈ W, v ∉ s)
    (hi : i ∈ W) (hu : u ∈ W) (sub : F ⊆ W) (sz : (n-1)/2 ≤ F.card)
    (fu : u ∉ F) (fi : i ∉ F) :
    ∃ t l, Road c b n i l t ∧ (t=y ∨ t=u) ∧
      ∀ v ∈ l, v ∈ F ∨ (v ∈ s ∧ v ≠ y) := by
  induction n using Nat.strong_induction_on generalizing x s i F with
  | h n ih =>
    by_cases one : n=1
    · subst n
      obtain ⟨a,d,r,rfl,e⟩ := h.last (by intro he; simp [he] at len) hi
      refine ⟨y,[a,d],⟨.step e (.nil _),rfl,?_⟩,Or.inl rfl,?_⟩ <;>
        simp [List.nodup_append] at nd ⊢ <;> grind only
    cases h with
    | nil => simp at len;omega
    | @step _ a d p _ r e h =>
      cases h with
      | nil => simp at len;omega
      | @step _ g f q _ s e' h =>
        have ey : y = q ∨ y ∈ s := by
          by_cases he : s = []
          · subst s;cases h;exact Or.inl rfl
          · exact Or.inr (h.endPt he)
        by_cases two : n = 2
        · subst n
          exact ⟨u,[a,d,p,g,f],⟨.step (e i hi).2 (.step ((e' u hu).1.order (by intro;tauto)) (.nil _))
            ,rfl,by simp at nd ⊢;grind only⟩,Or.inr rfl,by simp at nd ⊢;grind only⟩
        obtain ⟨j,hj⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
        obtain ⟨t,l,path,ht,mem⟩ := ih (n-2) (by omega) h (by omega)
          (by simp at len;omega) (by simp at nd;tauto) (by simp at out;grind only)
          (sub hj) ((Finset.erase_subset j F).trans sub)
          (by rw [Finset.card_erase_of_mem hj];omega) (by simp [fu]) (by simp)
        have edge : Edge c b p g f j := (e' j (sub hj)).1.order (by intro;tauto)
        have hd : [a,d,p,g,f,j].Nodup := by
          have := out _ (sub hj);simp at nd this ⊢;grind only
        have sep : ∀ v ∈ l, v ∉ [a,d,p,g,f,j] := by
          intro v hv
          rcases mem v hv with hv|⟨hv,_⟩
          · have := out _ (sub (Finset.mem_of_mem_erase hv))
            simp at hv this ⊢;grind only
          · have := out _ (sub hj)
            simp at this nd ⊢;grind only
        refine ⟨t,a::d::p::g::f::j::l,
          ⟨.step (e i hi).2 (.step edge path.1),?_,?_⟩,ht,?_⟩
        · have := path.2.1;simp;omega
        · exact (List.nodup_append (l₁:=[a,d,p,g,f,j]) (l₂:=l)).mpr
            ⟨hd,path.2.2,fun a ha b hb he => sep b hb (he ▸ ha)⟩
        · intro v hv
          by_cases hl : v ∈ l
          · have := mem _ hl;simp at this ⊢;grind only
          · simp at nd hv ⊢;grind only

set_option maxHeartbeats 1000000 in
lemma useConnector (no : ¬ Wheel c b (n+1)) (none : ¬ Wheel c (!b) m)
    (hm : 3 ≤ m) (hmn : m ≤ n+1) (sz : (m-1)/2+3 ≤ W.card) (diag : m=n+1 → m/2+3 ≤ W.card)
    (h : Walk c b x l y) (e : Edge c b y a d x) (nd : (l ++ [a,d,x]).Nodup)
    (out : ∀ i ∈ W, i ∉ l ++ [a,d,x]) (len : (l ++ [a,d,x]).length = 3*n)
    (hu : u ∈ W) (hv : v ∈ W) (uv : u ≠ v) (blue : Edge c (!b) y a u v) :
    Wheel c (!b) m := by
  have trim := pureCycle no none hm hmn sz diag (.step e h)
    (List.perm_append_comm.nodup_iff.mp nd)
    (by simp at out ⊢;grind only) (by simp at len ⊢;omega)
  cases trim with
  | step first tail =>
    have hv' := Finset.mem_erase.mpr ⟨uv.symm,hv⟩
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < ((W.erase u).erase v).card by
      rw [Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu];omega)
    have sz' : ((m-2)-1)/2 ≤ (((W.erase u).erase v).erase i).card := by
      rw [Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hv',Finset.card_erase_of_mem hu];omega
    simp at hi
    have ol : ∀ w ∈ W, w ∉ l := by simp at out;grind only
    obtain ⟨t,s,path,ht,mem⟩ := zigzag tail (n:=m-2) (by omega)
      (by simp at len;omega) (List.nodup_append.mp nd).1 ol hi.2.2 hu
      (((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)).trans (Finset.erase_subset _ _))
      sz' (by simp) (by simp)
    have ymem := tail.endPt (by intro h; simp [h] at len;omega)
    have cut := (first i hi.2.2).2
    have oi := out i hi.2.2
    have ou := out u hu
    have ov := out v hv
    have sep : ∀ r ∈ s, r ∉ [i,y,u,v,a,d,x] := by
      intro r hr
      rcases mem r hr with hh|⟨hh,ne⟩
      · have := out _ (by simp at hh;exact hh.2.2.2)
        simp at hh this ⊢;grind only
      · have := (List.nodup_append.mp nd).2.2 r hh
        simp at oi ou ov this ⊢;grind only
    have nd' : [i,y,u,v,a,d,x].Nodup := by
      have hy := (List.nodup_append.mp nd).2.2 y ymem
      have := (List.nodup_append.mp nd).2.1
      simp at oi ou ov this hy ⊢; grind only
    obtain ⟨w,hb,hw⟩ : ∃ w, Edge c (!b) t w v a ∧ (t=y ∧ w=u ∨ t=u ∧ w=y) := by
      rcases ht with rfl|rfl
      · exact ⟨u,blue.order (by intro;tauto),Or.inl ⟨rfl,rfl⟩⟩
      · exact ⟨y,blue.order (by intro;tauto),Or.inr ⟨rfl,rfl⟩⟩
    have endPath : Road c (!b) 2 t [w,v,a,d,x] i :=
      ⟨.step hb (.step (cut.order (by intro;tauto)) (.nil _)),rfl,
       by simp at nd' ⊢;grind only⟩
    have last := path.link endPath (by intro he;have := sep _ he;simp at this;grind only)
      (by simp at nd' ⊢;grind only) (by intro r hr;have := sep _ hr;simp at this ⊢;grind only)
    rw [show m-2+2=m by omega] at last
    apply last.close
    have hin : i ∉ s := fun h' => sep _ h' (by simp)
    simp at nd' ⊢;grind only

lemma extendWheel [Fintype V] (wheel : Wheel c b n)
    (hm : 3 ≤ m) (hmn : m ≤ n+1) (size : 3*(n+1)+(m-1)/2 ≤ Fintype.card V)
    (diag : m=n+1 → 3*(n+1)+m/2 ≤ Fintype.card V) :
    Wheel c b (n+1) ∨ Wheel c (!b) m := by
  by_cases no : Wheel c b (n+1)
  · exact Or.inl no
  right
  by_contra none
  apply none
  obtain ⟨x,l,h,nd,len⟩ := wheel
  let W := l.toFinsetᶜ
  have out : ∀ i ∈ W, i ∉ l := by simp [W]
  have card : W.card = Fintype.card V - 3*n := by
    simp [W,Finset.card_compl,List.toFinset_card_of_nodup nd,len]
  have size' : (m-1)/2+3 ≤ W.card := by omega
  have diag' : m=n+1 → m/2+3 ≤ W.card := by intro he;have := diag he;omega
  obtain ⟨s,a,d,eq⟩ := h.tail (by intro he;simp [he] at len;omega)
  rw [eq] at out nd len h
  obtain ⟨y,path,e⟩ := h.stop
  obtain ⟨i,j,k,hi,hj,hk,hn⟩ := newThree (show 3 ≤ W.card by omega)
  have block : Block c b W y x [a,d] := by
    intro i hi j hj k hk hn r perm alt
    apply no
    refine ⟨_,_,path.append alt,?_,?_⟩
    · have nd' : ([i,j,k] ++ (s ++ [a,d,x])).Nodup :=
        List.nodup_append.mpr ⟨hn,nd,fun u hu v hv eq => out u (by simp at hu;grind only) (eq.symm ▸ hv)⟩
      have pp : (r ++ [x]).Perm [a,d,x,i,j,k] := by
        rw [List.perm_iff_count] at perm ⊢; intro t;have := perm t
        simp [List.count_cons] at this ⊢;omega
      exact (pp.append_left s).nodup_iff.mpr (by simpa using List.perm_append_comm.nodup_iff.mp nd')
    · have := perm.length_eq;simp at len this ⊢;omega
  rcases block.cover hi hj hk hn with blue|blue
  · exact useConnector no none hm hmn size' diag' path e nd out len hi hj (by simp at hn;grind only)
      (blue.order (by intro;tauto))
  · obtain ⟨l,rev,nd',out',len'⟩ := reverseOrder path nd out len (by omega)
    exact useConnector no none hm hmn size' diag' rev e.flip nd' out' len' hj hk
      (by simp at hn;grind only) (blue.order (by intro;tauto))

/-- Five disjointness comparisons form an odd cycle on pairs. -/
lemma base {N : ℕ} (c : Finset (Fin N) → Bool) (h : 7 ≤ N) :
    Wheel c true 2 ∨ Wheel c false 2 := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let a : Fin N := ⟨2,by omega⟩
  let d : Fin N := ⟨3,by omega⟩
  let e : Fin N := ⟨4,by omega⟩
  let f : Fin N := ⟨5,by omega⟩
  let g : Fin N := ⟨6,by omega⟩
  let r := fun u v => c {i,u,v,j}
  have aux : ∀ u v x y, [u,v,j,y,x,i].Nodup → r u v = r x y →
      Wheel c true 2 ∨ Wheel c false 2 := by
    intro u v x y nd eq
    have hw : Wheel c (r x y) 2 := ⟨i,_,.step (show Edge c (r x y) i u v j from eq)
      (.step (Edge.flip (x:=i) (y:=x) (z:=y) (w:=j) rfl) (.nil _)),nd,rfl⟩
    cases h' : r x y <;> rw [h'] at hw <;> tauto
  have odd : ∀ A B C D E : Bool, A=B ∨ B=C ∨ C=D ∨ D=E ∨ E=A := by decide
  rcases odd (r a d) (r e f) (r a g) (r d e) (r f g) with he|he|he|he|he
  · exact aux a d e f (by simp [i,j,a,d,e,f]) he
  · exact aux e f a g (by simp [i,j,a,e,f,g]) he
  · exact aux a g d e (by simp [i,j,a,d,e,g]) he
  · exact aux d e f g (by simp [i,j,d,e,f,g]) he
  · exact aux f g a d (by simp [i,j,a,d,f,g]) he

lemma diagonal {N : ℕ} (c : Finset (Fin N) → Bool) (hn : 2 ≤ n)
    (size : 3*n + n/2 ≤ N) :
    Wheel c true n ∨ Wheel c false n := by
  induction n, hn using Nat.le_induction with
  | base => exact base c (by omega)
  | succ n hn ih =>
    rcases ih (by omega) with h|h
    · exact extendWheel h (by omega) le_rfl (by simp;omega) (by simp;omega)
    · exact (extendWheel h (m:=n+1) (by omega) le_rfl (by simp;omega) (by simp;omega)).symm

lemma offDiag {N : ℕ} (c : Finset (Fin N) → Bool) (hm : 3 ≤ m)
    (hn : m ≤ n) (size : 3*n + (m-1)/2 ≤ N) (diag : m=n → 3*n+m/2 ≤ N) :
    Wheel c true n ∨ Wheel c false m := by
  induction n, hn using Nat.le_induction with
  | base => exact diagonal c (by omega) (diag rfl)
  | succ n hn ih =>
    rcases ih (by omega) (by omega) with h|h
    · exact extendWheel h hm (by omega) (by simpa) (by simp;omega)
    · exact Or.inr h

lemma Walk.indices (h : Walk c b x l y) (deflt : V) {i : ℕ} (hi : 3*i < l.length) :
    Edge c b ((x::l)[3*i]?.getD deflt) ((x::l)[3*i+1]?.getD deflt)
      ((x::l)[3*i+2]?.getD deflt) ((x::l)[3*i+3]?.getD deflt) := by
  induction h generalizing i with
  | nil => simp at hi
  | step e _ ih =>
    cases i with
    | zero => exact e
    | succ i =>
      rw [Nat.mul_succ]
      simp at hi
      simpa using ih (i:=i) (by omega)

lemma Wheel.realize {N : ℕ} {col : Finset (Fin N) → Bool}
    (h : Wheel col b n) (hn : 0 < n) : HasCycle N 4 n col b := by
  obtain ⟨x,l,hw,nd,len⟩ := h
  obtain ⟨t,a,d,he⟩ := hw.tail (by intro eq; simp [eq] at len;omega)
  let s := t ++ [a,d]
  have eq : l = s ++ [x] := by simp [s,he]
  rw [eq] at hw nd len
  simp at len
  let f := fun i : ℕ => (x::(s ++ [x]))[i]?.getD x
  have nd' : (x::s).Nodup := List.perm_append_comm.nodup_iff.mp nd
  have small : ∀ i (hi : i < (x::s).length), f i = (x::s)[i] := by
    intro i hi
    change ((x::s) ++ [x])[i]?.getD x = _
    rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
    rfl
  have cyclic : ∀ i ≤ 3*n, f (i % (3*n)) = f i := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · rw [Nat.mod_self]
      have he : (x::s).length = 3*n := by simpa using len
      change x = ((x::s) ++ [x])[3*n]?.getD x
      rw [List.getElem?_append_right he.le, he, Nat.sub_self]
      rfl
    · rw [Nat.mod_eq_of_lt hlt]
  refine ⟨f,?_,?_⟩
  · intro i hi j hj he
    simp only [Set.mem_Iio,show 4-1=3 by decide] at hi hj
    rw [small i (by simp;omega),small j (by simp;omega)] at he
    exact nd'.getElem_inj_iff.mp he
  · intro i hi
    rw [show Finset.range 4 = {0,1,2,3} by decide]
    simp only [Finset.image_insert,Finset.image_singleton,show 4-1=3 by decide,Nat.add_zero,
      show i * 3 = 3*i from Nat.mul_comm _ _,cyclic _ (show 3*i ≤ 3*n by omega),
      cyclic _ (show 3*i+1 ≤ 3*n by omega),cyclic _ (show 3*i+2 ≤ 3*n by omega),
      cyclic _ (show 3*i+3 ≤ 3*n by omega)]
    exact hw.indices x (i:=i) (by simp;omega)

end LooseFour

theorem OMA.solution : OMA.R_arxiv_1806_07720_R1_H2_R1.H2 := by
  intro n m hm hmn col
  rcases LooseFour.offDiag col hm hmn.le le_rfl (by omega) with h|h
  · exact Or.inl (h.realize (by omega))
  · exact Or.inr (h.realize (by omega))
