import OMAReductions.R_arxiv_1806_07720_R1_H2_R1
import Mathlib

/-!
# Loose three-uniform cycles, the upper bound

Credit: @mjkang-estrella

The problem is Conjecture 1.3 in M. Shahsiah,
https://arxiv.org/pdf/1806.07720v1 . The registered statement is by @max-otc
at https://lefttosolve.com/p/arxiv-1806.07720 . The diagonal split is due to
@pmaster, https://github.com/lefttosolve2/open-math-agents/pull/124147 ,
and the off-diagonal lower bound and split by uniformity to @v3ai,
https://github.com/lefttosolve2/open-math-agents/pull/216190 .
This is the known k = 3 upper-bound step.

The result is due to G. R. Omidi and M. Shahsiah,
https://arxiv.org/abs/1211.5800 . We follow their shorter proof,
https://arxiv.org/pdf/1602.05386v1 , Lemma 2.3, Corollary 2.4,
Lemma 2.5 and Theorem 2.8. A red cycle one step short either provides
blue edges on every consecutive pair with every external vertex, or
there is a red anchor edge using an external vertex z. In the latter
case we extract two-edge blue paths from consecutive two-edge blocks,
keeping one vertex of the last pair free. At each new block, one
endpoint of the path so far can be joined to one of two fresh vertices.

Here we reserve z for the last block in the even case. It can serve
either as the final endpoint or as an internal closing vertex.
This avoids the maximal-path case split. We also start the diagonal
induction with two triples sharing two vertices, so the same argument
covers the small cases without separate Ramsey results. All paths are
explicit lists and every switch and extension is proved in Lean.
-/

namespace LooseThree

open OMA.S_arxiv_1806_07720

variable {V : Type} [DecidableEq V] {c : Finset V → Bool} {b : Bool}

def Edge (c : Finset V → Bool) (b : Bool) (x y z : V) : Prop := c {x,y,z} = b

variable {x y z a d u v w p q t : V} {l r s : List V} {n m : ℕ} {W F : Finset V}

lemma Edge.flip (h : Edge c b x y z) : Edge c b z y x := by
  unfold Edge at *
  rwa [show ({z,y,x} : Finset V) = {x,y,z} by ext; simp; tauto]

lemma Edge.left (h : Edge c b x y z) : Edge c b y x z := by
  unfold Edge at *
  rwa [Finset.insert_comm]

lemma Edge.right (h : Edge c b x y z) : Edge c b x z y := by
  unfold Edge at *
  rwa [Finset.pair_comm]

lemma opp (h : ¬ Edge c b x y z) : Edge c (!b) x y z := by
  unfold Edge at *
  cases b <;> simp_all

/-- The list after the initial vertex, including the terminal vertex. -/
inductive Walk (c : Finset V → Bool) (b : Bool) : V → List V → V → Prop where
  | nil (x : V) : Walk c b x [] x
  | step {x a y z : V} {l : List V} : Edge c b x a y → Walk c b y l z → Walk c b x (a :: y :: l) z

def Wheel (c : Finset V → Bool) (b : Bool) (n : ℕ) : Prop :=
  ∃ x l, Walk c b x l x ∧ l.Nodup ∧ l.length = 2 * n

lemma Walk.append (h : Walk c b x l y) (g : Walk c b y r z) : Walk c b x (l ++ r) z := by
  induction h with
  | nil => exact g
  | step e _ ih => exact .step e (ih g)

lemma Walk.split (h : Walk c b x (l ++ r) z) (he : Even l.length) :
    ∃ y, Walk c b x l y ∧ Walk c b y r z := by
  induction l using List.twoStepInduction generalizing x with
  | nil => exact ⟨_, .nil x, h⟩
  | singleton => simp at he
  | cons_cons a y l ih =>
    change Walk c b x (a :: y :: (l ++ r)) z at h
    cases h with
    | step e h =>
      obtain ⟨w, hw, hr⟩ := ih h (by simp [Nat.even_iff] at *; omega)
      exact ⟨w, .step e hw, hr⟩

lemma Walk.rev (h : Walk c b x (l ++ [y]) y) : Walk c b y (l.reverse ++ [x]) x := by
  induction l using List.twoStepInduction generalizing x with
  | nil => cases h
  | singleton =>
    cases h with
    | step e h => cases h; exact .step e.flip (.nil _)
  | cons_cons a z l ih =>
    cases h with
    | step e h =>
      simpa using (ih h).append (.step e.flip (.nil _))

lemma Walk.last (h : Walk c b x (l ++ [z]) y) : y = z := by
  induction l using List.twoStepInduction generalizing x with
  | nil => cases h
  | singleton => cases h; rename_i h; cases h; rfl
  | cons_cons a v l ih => cases h; exact ih (by assumption)

lemma Walk.switch (h : Walk c b x (l ++ [v,y]) y) :
    Walk c b x (l ++ [y,v]) v := by
  induction l using List.twoStepInduction generalizing x with
  | nil =>
    cases h with
    | step e h => exact .step e.right (.nil _)
  | singleton => cases h; rename_i h; cases h
  | cons_cons a z l ih =>
    cases h with
    | step e h => exact .step e (ih h)

lemma Walk.even (h : Walk c b x l y) : Even l.length := by
  induction h <;> simp_all [Nat.even_iff]

lemma Walk.tail (h : Walk c b x l y) (ne : l ≠ []) : ∃ r, l = r ++ [y] := by
  induction h with
  | nil => contradiction
  | @step x a z t w e h ih =>
    by_cases hw : w = []
    · subst w; cases h; exact ⟨[a], rfl⟩
    obtain ⟨r,rfl⟩ := ih hw
    exact ⟨a::z::r, rfl⟩

/-- The complement of a part of the red cycle ends in the two vertices v,x.
Either of them can be the start of a replacement path. -/
def Board (c : Finset V → Bool) (b : Bool) (W : Finset V) (n : ℕ)
    (v x : V) (s : List V) : Prop :=
  ∃ r, Walk c b x (s ++ r ++ [v,x]) x ∧ (s ++ r ++ [v,x]).Nodup ∧
    (s ++ r ++ [v,x]).length = 2 * n ∧ ∀ u ∈ W, u ∉ s ++ r ++ [v,x]

lemma Board.next (h : Board c b W n v x (a::p::d::q::s)) :
    Board c b W n d q s := by
  obtain ⟨r,hw,nd,le,out⟩ := h
  cases hw with
  | step e hw =>
    cases hw with
    | step f rem =>
      refine ⟨r ++ [v,x,a,p], ?_, ?_, ?_, ?_⟩
      · simpa using rem.append (.step e (.step f (.nil _)))
      · have hr : ([a,p,d,q] ++ (s ++ r ++ [v,x])).Nodup := nd
        simpa using List.perm_append_comm.nodup_iff.mp hr
      · simp at le ⊢; omega
      · simp at out ⊢; grind

lemma Board.clean (h : Board c b W n v x s) :
    (v :: x :: s).Nodup ∧ ∀ u ∈ W, u ∉ v :: x :: s := by
  obtain ⟨r,_,nd,_,out⟩ := h
  have hn : (v :: x :: (s ++ r)).Nodup := List.perm_append_comm.nodup_iff.mp nd
  simp at hn out ⊢; grind

/-- Substituting any permutation of the three internal vertices and two
outside points for the interior of a two-edge subpath cannot give three red edges. -/
def Block (c : Finset V → Bool) (b : Bool) (W : Finset V) (u a p d q : V) : Prop :=
  ∀ i ∈ W, ∀ j ∈ W, i ≠ j → ∀ l : List V,
    l.Perm [i,j,a,p,d] → ¬Walk c b u (l ++ [q]) q

lemma Board.block (no : ¬ Wheel c b (n+1)) (h : Board c b W n v x (a::p::d::q::s))
    (hu : u = v ∨ u = x) : Block c b W u a p d q := by
  obtain ⟨r,hw,nd,len,out⟩ := h
  intro i hi j hj hij l perm path
  have n2 : (i::j::a::p::d::q::(s ++ r ++ [v,x])).Nodup := by
    have hi' := out i hi
    have hj' := out j hj
    exact List.nodup_cons.mpr ⟨by rw [List.mem_cons]; exact not_or.mpr ⟨hij,hi'⟩,
      List.nodup_cons.mpr ⟨hj',nd⟩⟩
  have n3 := (perm.append_right (q :: (s ++ r ++ [v,x]))).nodup_iff.mpr n2
  have plen := perm.length_eq
  cases hw with
  | step e hw =>
    cases hw with
    | step f rem =>
      apply no
      rcases hu with rfl | rfl
      · refine ⟨_, _, path.append rem.switch, ?_, ?_⟩
        · simpa using ((List.Perm.swap x u []).append_left (l ++ q :: (s ++ r))).nodup_iff.mp
            (by simpa using n3)
        · simp at len plen ⊢; omega
      · refine ⟨_, _, path.append rem, ?_, ?_⟩
        · simpa using n3
        · simp at len plen ⊢; omega

lemma Board.edges (h : Board c b W n v x (a::p::d::q::s)) :
    Edge c b x a p ∧ Edge c b p d q := by
  obtain ⟨_,hw,_⟩ := h
  cases hw with
  | step e hw => cases hw with | step f _ => exact ⟨e,f⟩

/-- We select three consecutive internal vertices of the new two-edge
path and reserve one of the final pair for the next block. -/
def Piece (c : Finset V → Bool) (b : Bool) (u a p d q i j : V) : Prop :=
  ∃ g k h w, Edge c b i g k ∧ Edge c b k h j ∧ (w = d ∨ w = q) ∧
    [g,k,h,w].Nodup ∧ ∀ r ∈ [g,k,h,w], r ∈ [u,a,p,d,q]

lemma Piece.rev {i j : V} (e : Piece c b u a p d q i j) : Piece c b u a p d q j i := by
  obtain ⟨g,k,h,w,h1,h2,hw,hn,hs⟩ := e
  refine ⟨h,k,g,w,h2.flip,h1.flip,hw,?_,?_⟩ <;> simp at hn hs ⊢ <;> grind

/-- One of two uniform alternatives. All pairs outside one exception can
be used, or a vertex can be paired with any other one. -/
lemma uniform (no : ¬ Wheel c b (n+1)) (board : Board c b W n v x (a::p::d::q::s))
    (hu : u = v ∨ u = x) (F : Finset V) (sub : F ⊆ W) :
    (∃ z : V, ∀ i ∈ F, i ≠ z → ∀ j ∈ F, j ≠ z → i ≠ j →
      Piece c (!b) u a p d q i j) ∨
    (∃ z ∈ F, ∀ i ∈ F, i ≠ z → Piece c (!b) u a p d q i z) := by
  have nd : [u,a,p,d,q].Nodup := by
    have hh := board.clean.1
    simp at hh ⊢; grind
  have block := board.block no hu
  obtain ⟨e,f⟩ := board.edges
  by_cases h : ∃ z ∈ F, Edge c b u a z
  · obtain ⟨z,hz,ez⟩ := h
    left; refine ⟨z,?_⟩
    intro i hi hiz j hj hjz _
    have blue : ∀ k ∈ F, k ≠ z → Edge c (!b) a p k ∧ Edge c (!b) a d k := by
      intro k hk hkz
      have hb := block z (sub hz) k (sub hk) hkz.symm
      constructor <;> apply opp <;> intro r
      · exact hb [z,a,k,p,d] (by rw [List.perm_iff_count]; intro t; simp [List.count_cons]; omega)
          (.step ez.right (.step r.right (.step f (.nil _))))
      · exact hb [z,a,k,d,p] (by rw [List.perm_iff_count]; intro t; simp [List.count_cons]; omega)
          (.step ez.right (.step r.right (.step f.left (.nil _))))
    refine ⟨p,a,d,q,(blue i hi hiz).1.flip,(blue j hj hjz).2,Or.inr rfl,?_,?_⟩ <;>
      simp at nd ⊢; grind
  push Not at h
  have ia : ∀ i ∈ F, Edge c (!b) u a i := fun i hi => opp (h i hi)
  by_cases g : ∃ z ∈ F, Edge c b d q z
  · obtain ⟨z,hz,ez⟩ := g
    left; refine ⟨z,?_⟩
    intro i hi hiz j hj hjz _
    have blue : ∀ k ∈ F, k ≠ z → Edge c (!b) p d k ∧ Edge c (!b) a d k := by
      intro k hk hkz
      have hb := board.block no (Or.inr rfl) z (sub hz) k (sub hk) hkz.symm
      constructor <;> apply opp <;> intro r
      · exact hb [a,p,k,d,z] (by rw [List.perm_iff_count]; intro t; simp [List.count_cons]; omega)
          (.step e (.step r.right (.step ez.right (.nil _))))
      · exact hb [p,a,k,d,z] (by rw [List.perm_iff_count]; intro t; simp [List.count_cons]; omega)
          (.step e.right (.step r.right (.step ez.right (.nil _))))
    refine ⟨p,d,a,q,(blue i hi hiz).1.right.left,(blue j hj hjz).2.left,Or.inr rfl,?_,?_⟩ <;>
      simp at nd ⊢; grind
  by_cases h1 : ∃ z ∈ F, ¬Edge c b a p z
  · obtain ⟨z,hz,r⟩ := h1
    right; refine ⟨z,hz,?_⟩; intro i hi _
    refine ⟨u,a,p,q,(ia i hi).right.left,opp r,Or.inr rfl,?_,?_⟩ <;>
      simp at nd ⊢; grind
  by_cases h2 : ∃ z ∈ F, ¬Edge c b u d z
  · obtain ⟨z,hz,r⟩ := h2
    right; refine ⟨z,hz,?_⟩; intro i hi _
    refine ⟨a,u,d,q,(ia i hi).flip,opp r,Or.inr rfl,?_,?_⟩ <;>
      simp at nd ⊢; grind
  push Not at h1 h2
  left
  by_cases empty : F = ∅
  · exact ⟨x, by simp [empty]⟩
  obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  refine ⟨z,?_⟩
  intro i hi _ j hj hjz _
  have blue : Edge c (!b) a q j := by
    apply opp; intro r
    exact block z (sub hz) j (sub hj) hjz.symm [d,z,p,a,j]
      (by rw [List.perm_iff_count]; intro t; simp [List.count_cons]; omega)
      (.step (h2 z hz) (.step (h1 z hz).flip (.step r.right (.nil _))))
  refine ⟨u,a,q,d,(ia i hi).right.left,blue,Or.inl rfl,?_,?_⟩ <;>
    simp at nd ⊢; grind

/-- The first block needs three available endpoints. -/
lemma start (no : ¬ Wheel c b (n+1)) (board : Board c b W n v x (a::p::d::q::s))
    (sub : F ⊆ W) (size : 3 ≤ F.card) :
    ∃ i ∈ F, ∃ j ∈ F, i ≠ j ∧ Piece c (!b) x a p d q i j := by
  rcases uniform no board (Or.inr rfl) F sub with ⟨z,h⟩ | ⟨z,hz,h⟩
  · have hcard : 1 < (F.erase z).card := by
      have : F.card - 1 ≤ (F.erase z).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hcard
    simp at hi hj
    exact ⟨i, hi.2, j, hj.2, hij, h i hi.2 hi.1 j hj.2 hj.1 hij⟩
  · obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (F.erase z).card by
      rw [Finset.card_erase_of_mem hz]; omega)
    simp at hi
    exact ⟨i,hi.2,z,hz,hi.1,h i hi.2 hi.1⟩

lemma other {i j z : V} (h : i ≠ j) : ∃ k, (k = i ∨ k = j) ∧ k ≠ z := by
  by_cases hz : i = z
  · exact ⟨j,Or.inr rfl,by grind⟩
  exact ⟨i,Or.inl rfl,hz⟩

/-- Join one of the old endpoints to one of two new ones. -/
lemma joinPair {i j g k : V} (no : ¬ Wheel c b (n+1))
    (board : Board c b W n v x (a::p::d::q::s)) (hu : u = v ∨ u = x)
    (hi : i ∈ W) (hj : j ∈ W) (hg : g ∈ W) (hk : k ∈ W) (nd : [i,j,g,k].Nodup) :
    ∃ t, (t = i ∨ t = j) ∧ ∃ r, (r = g ∨ r = k) ∧ Piece c (!b) u a p d q t r := by
  simp at nd
  have sub : ({i,j,g,k} : Finset V) ⊆ W := by simp [Finset.insert_subset_iff,hi,hj,hg,hk]
  rcases uniform no board hu _ sub with ⟨z,h⟩ | ⟨z,hz,h⟩
  · obtain ⟨t,ht,htz⟩ := other (z:=z) nd.1.1
    obtain ⟨r,hr,hrz⟩ := other (z:=z) nd.2.2
    exact ⟨t,ht,r,hr,h t (by simp; grind) htz r (by simp; grind) hrz (by grind)⟩
  · simp at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨_,Or.inl rfl,g,Or.inl rfl,(h g (by simp) (by grind)).rev⟩
    · exact ⟨_,Or.inr rfl,g,Or.inl rfl,(h g (by simp) (by grind)).rev⟩
    · exact ⟨i,Or.inl rfl,_,Or.inl rfl,h i (by simp) (by grind)⟩
    · exact ⟨i,Or.inl rfl,_,Or.inr rfl,h i (by simp) (by grind)⟩

def Path (c : Finset V → Bool) (b : Bool) (n : ℕ) (x : V) (l : List V) (y : V) : Prop :=
  Walk c b x (l ++ [y]) y ∧ (x::l ++ [y]).Nodup ∧ l.length + 1 = 2 * n

lemma Path.rev (h : Path c b n x l y) : Path c b n y l.reverse x := by
  refine ⟨h.1.rev,?_, by simpa using h.2.2⟩
  simpa using List.nodup_reverse.mpr h.2.1

lemma Path.ends (h : Path c b n x l y) : x ≠ y := by
  have hn := h.2.1
  simp at hn; grind

lemma Path.orient (h : Path c b n x l y) (ht : t = x ∨ t = y) :
    ∃ j r, Path c b n j r t ∧ (j = x ∨ j = y) ∧
      ∀ w, w ∈ j::r ++ [t] ↔ w ∈ x::l ++ [y] := by
  rcases ht with rfl | rfl
  · exact ⟨_,_,h.rev,Or.inr rfl, by simp; grind⟩
  · exact ⟨_,_,h,Or.inl rfl, by simp⟩

lemma Path.extend {i j g k h : V} (path : Path c b n x l i)
    (e : Edge c b i g k) (f : Edge c b k h j) (nd : [g,k,h,j].Nodup)
    (sep : ∀ z ∈ [g,k,h,j], z ∉ x::l ++ [i]) :
    Path c b (n+2) x (l ++ [i,g,k,h]) j := by
  refine ⟨by simpa using path.1.append (.step e (.step f (.nil _))), ?_, ?_⟩
  · have nd' : ((x::l ++ [i]) ++ [g,k,h,j]).Nodup :=
      List.nodup_append.mpr ⟨path.2.1,nd,fun a ha b hb eq => sep b hb (eq ▸ ha)⟩
    simpa using nd'
  · have := path.2.2; simp; omega

omit [DecidableEq V] in
lemma suffix4 (h : s.length = 4*(n+1)) :
    ∃ r a p d q, s = r ++ [a,p,d,q] ∧ r.length = 4*n := by
  have hh : (s.drop (4*n)).length = 4 := by simp; omega
  have aux (t : List V) (e : t.length = 4) : ∃ a p d q, t = [a,p,d,q] := by
    obtain _|⟨a,_|⟨p,_|⟨d,_|⟨q,_|⟨_,_⟩⟩⟩⟩⟩ := t <;> simp_all
  obtain ⟨a,p,d,q,eq⟩ := aux _ hh
  exact ⟨s.take (4*n),a,p,d,q,by rw [← eq,List.take_append_drop], by simp; omega⟩

/-- A path through d blocks. One vertex of the last pair is still free.
The exceptional external point z is kept out of the interior. -/
def Built (c : Finset V → Bool) (b : Bool) (W F : Finset V) (n m : ℕ)
    (v z d q : V) (s : List V) : Prop :=
  Board c b W n d q s ∧
  ∃ i j l w t, Path c (!b) (2*m) i l j ∧
    i ∈ F ∧ j ∈ F ∧ z ∉ l ∧ (w = d ∨ w = q) ∧ t ∈ F ∧ t ∉ i::l ++ [j] ∧
    ∀ r ∈ i::l ++ [j], r ∈ F ∨ (r ∉ W ∧ r ∉ w::v::s)

lemma built_one (no : ¬ Wheel c b (n+1))
    (h : Board c b W n v x (a::p::d::q::s)) (sub : F ⊆ W)
    (sz : 3 ≤ F.card) (hz : z ∈ F) : Built c b W F n 1 v z d q s := by
  obtain ⟨i,hi,j,hj,hij,g,k,o,w,e,f,hw,nd,mem⟩ := start no h sub sz
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < ((F.erase i).erase j).card by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij,hj⟩),Finset.card_erase_of_mem hi]
    omega)
  have ⟨clean,out⟩ := h.clean
  have old : ∀ r ∈ [g,k,o], r ∉ W ∧ r ∉ w::v::s := by
    intro r hr
    have hh := mem r (by simp at hr ⊢; grind only)
    have hn : r ≠ w := by simp at hr nd; grind only
    clear mem hw nd
    simp at hh clean out ⊢
    grind only
  have notold : ∀ r ∈ F, r ∉ [g,k,o] := fun r hr he => (old r he).1 (sub hr)
  have hn : [g,k,o].Nodup := by simp at nd ⊢; grind only
  refine ⟨h.next,i,j,[g,k,o],w,t,⟨.step e (.step f (.nil _)),?_,rfl⟩,
    hi,hj,notold z hz,hw,by simp at ht; grind only,?_,?_⟩
  · have hi' := notold i hi
    have hj' := notold j hj
    simp at hi' hj' hn ⊢; grind only
  · simp at ht
    have := notold t ht.2.2
    simp at this ⊢; grind only
  · simp at old ⊢; grind only

set_option maxHeartbeats 1200000 in
lemma built_succ {m : ℕ} {v₀ : V}
    (no : ¬ Wheel c b (n+1)) (h : Built c b W (F.erase z) n m v₀ t v x (a::p::d::q::s))
    (sub : F ⊆ W) (hz : z ∈ F) (hv : v ≠ v₀) (hx : x ≠ v₀)
    (hv₀ : v₀ ∉ a::p::d::q::s) :
    Built c b W F n (m+1) v₀ z d q s := by
  obtain ⟨board,i,j,l,u,r,path,hi,hj,_,hu,hr,hr',support⟩ := h
  simp at hi hj hr
  have clear : ∀ y ∈ [u,a,p,d,q], y ∉ W ∧ y ∉ v₀::s := by
    obtain ⟨nd,out⟩ := board.clean
    simp at nd out hv₀ ⊢; grind only
  have hls : ∀ y ∈ i::l ++ [j], y ≠ z ∧ y ∉ [u,a,p,d,q] := by
    intro y hy
    rcases support y hy with hy | ⟨hy,hys⟩
    · exact ⟨(Finset.mem_erase.mp hy).1,fun h' => (clear y h').1 (sub (Finset.mem_erase.mp hy).2)⟩
    · exact ⟨fun hyz => hy (hyz.symm ▸ sub hz),by simp at hys ⊢; grind only⟩
  have nd : [i,j,r,z].Nodup := by
    have := path.ends
    simp at hr' ⊢; grind only
  obtain ⟨a₀,ha₀,b₀,hb₀,g,k,o,w,e,f,hw,hn,mem⟩ := joinPair no board hu
    (sub hi.2) (sub hj.2) (sub hr.2) (sub hz) nd
  obtain ⟨j₀,r₀,old,hj₀,occ⟩ := path.orient ha₀
  have fresh : ∀ y ∈ [g,k,o], y ∉ W ∧ y ∉ w::v₀::s ∧ y ∈ [u,a,p,d,q] := by
    intro y hy
    have hh := mem y (by simp at hy ⊢; grind)
    have := clear y hh
    refine ⟨this.1,?_,hh⟩
    simp at hn hy this ⊢; grind only
  have fb : b₀ ∈ F := by grind only
  have sep : ∀ y ∈ j₀::r₀ ++ [a₀], y ∉ [g,k,o,b₀] ∧ y ≠ z := by
    intro y hy
    have hxy := (occ y).mp hy
    obtain ⟨hyz,havoid⟩ := hls y hxy
    refine ⟨?_,hyz⟩
    have yn : y ∉ [g,k,o] := fun hy => havoid (fresh y hy).2.2
    simp at yn ⊢; grind only
  have nd' : [g,k,o,b₀].Nodup := by
    have : b₀ ∉ [g,k,o] := fun h' => (fresh _ h').1 (sub fb)
    simp at this hn ⊢; grind only
  have ex := old.extend e f nd' (fun y hy hx => (sep y hx).1 hy)
  rw [← show 2*(m+1) = 2*m+2 by omega]
    at ex
  obtain ⟨j',hj',jne⟩ := other (z:=b₀) hr.1
  have fj' : j' ∈ F := by grind only
  refine ⟨board.next,j₀,b₀,r₀ ++ [a₀,g,k,o],w,j',ex,by grind only,fb,?_,hw,fj',?_,?_⟩
  · have hz' : z ∉ [g,k,o] := fun h' => (fresh _ h').1 (sub hz)
    have hz'' : z ∉ j₀::r₀ ++ [a₀] := fun h' => (sep _ h').2 rfl
    simp at hz' hz'' ⊢; grind only
  · have hp : j' ∉ j₀::r₀ ++ [a₀] := by
      intro h'
      have := (occ j').mp h'
      have := (hls _ this).1
      grind only
    have hp' : j' ∉ [g,k,o] := fun h' => (fresh _ h').1 (sub fj')
    simp at hp hp' ⊢; grind only
  · intro y hy
    have hy' : y ∈ j₀::r₀ ++ [a₀] ∨ y ∈ [g,k,o] ∨ y = b₀ := by simp at hy ⊢; grind only
    rcases hy' with hl | hg | rfl
    · rcases support y ((occ y).mp hl) with h | ⟨h,h'⟩
      · exact Or.inl (Finset.mem_of_mem_erase h)
      · exact Or.inr ⟨h, by simp at h' ⊢; grind only⟩
    · exact Or.inr ⟨(fresh _ hg).1,(fresh _ hg).2.1⟩
    · exact Or.inl fb

lemma build (no : ¬ Wheel c b (n+1)) (k : ℕ)
    (len : l.length + 2 = 4*(k+1)) (h : Board c b W n v x (l ++ d::q::s))
    (sub : F ⊆ W) (sz : k+3 ≤ F.card) (hz : z ∈ F) :
    Built c b W F n (k+1) v z d q s := by
  induction k generalizing l d q s F z with
  | zero =>
    obtain _|⟨a,_|⟨p,_|⟨_,_⟩⟩⟩ := l <;> simp at len
    exact built_one no h sub sz hz
  | succ k ih =>
    have hlen : (l.take 2).length = 2 := by simp; omega
    have hrest : (l.drop 2).length = 4*(k+1) := by simp; omega
    obtain ⟨r,v',x',a,p,eq,hr⟩ := suffix4 hrest
    have leq : l = (l.take 2 ++ r) ++ [v',x',a,p] := by
      rw [List.append_assoc,← eq,List.take_append_drop]
    have h' : Board c b W n v x
        ((l.take 2 ++ r) ++ v'::x'::a::p::d::q::s) := by
      have := congrArg (· ++ d::q::s) leq
      rw [this,List.append_assoc] at h
      exact h
    have sz' : k+3 ≤ (F.erase z).card := by
      rw [Finset.card_erase_of_mem hz]; omega
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (F.erase z).card by omega)
    have prev := ih (l:=l.take 2 ++ r) (by simp [hlen,hr]; omega) h'
      ((Finset.erase_subset z F).trans sub) sz' ht
    have hn := (List.nodup_cons.mp h'.clean.1).1
    simp at hn
    exact built_succ no prev sub hz (by grind only) (by grind only) (by simp; grind only)

lemma Path.close {m n : ℕ} (h : Path c b m x l y) (r : List V)
    (g : Walk c b y (r ++ [x]) x) (len : 2*m + r.length + 1 = 2*n)
    (nd : r.Nodup) (sep : ∀ v ∈ r, v ∉ x::l ++ [y]) : Wheel c b n := by
  refine ⟨_,_,h.1.append g,?_,?_⟩
  · have nd' := List.nodup_append.mpr ⟨h.2.1,nd, fun a (ha : a ∈ x::l ++ [y]) b hb eq =>
        sep b hb (eq ▸ ha)⟩
    have ne : ([x] ++ (l ++ [y] ++ r)).Nodup := by simpa using nd'
    simpa using List.perm_append_comm.nodup_iff.mp ne
  · have := h.2.2; simp; omega

omit [DecidableEq V] in
lemma splitList (l : List V) (k : ℕ) (hk : k ≤ l.length) :
    ∃ p q, l = p ++ q ∧ p.length = k :=
  ⟨l.take k,l.drop k,(List.take_append_drop _ _).symm,by simp [hk]⟩

/-- Anchor edge a z x and its opposite pair t y force the mixed edges
needed to close the blue path. -/
def Bridge (c : Finset V → Bool) (b : Bool) (W : Finset V) (a z t y : V) : Prop :=
  ∀ i ∈ W, i ≠ z → ∀ w, (w = t ∨ w = y) → Edge c b i w z ∧ Edge c b i w a

lemma force (no : ¬ Wheel c b (n+1)) (e : Edge c b z a x)
    (h : Walk c b x (l ++ [t,y]) y) (nd : (l ++ [t,y,a,x]).Nodup)
    (le : l.length + 4 = 2*n) (hz : z ∈ W) (out : ∀ i ∈ W, i ∉ l ++ [t,y,a,x]) :
    Bridge c (!b) W a z t y := by
  intro i hi hiz w hw
  have nd' : (i::z::(l ++ [t,y,a,x])).Nodup :=
    List.nodup_cons.mpr ⟨by rw [List.mem_cons]; exact not_or.mpr ⟨hiz,out i hi⟩,
       List.nodup_cons.mpr ⟨out z hz,nd⟩⟩
  have aux : ∀ r : List V, r.Perm [t,y,a,x,i,z] → (l ++ r).Nodup := by
    intro r hr
    apply (hr.append_left _).nodup_iff.mpr
    have nd'' := List.perm_append_comm.nodup_iff.mp
      (show ([i,z] ++ (l ++ [t,y,a,x])).Nodup from nd')
    simpa using nd''
  rcases hw with rfl | rfl <;> constructor <;> apply opp <;> intro bad <;> apply no
  · refine ⟨_,_, h.switch.append (.step bad.left (.step e (.nil _))),?_,by simp; omega⟩
    simpa using aux [y,w,i,z,a,x] (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)
  · refine ⟨_,_, h.switch.append (.step bad.left (.step e.left (.nil _))),?_,by simp; omega⟩
    simpa using aux [y,w,i,a,z,x] (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)
  · refine ⟨_,_, h.append (.step bad.left (.step e (.nil _))),?_,by simp; omega⟩
    simpa using aux [t,w,i,z,a,x] (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)
  · refine ⟨_,_, h.append (.step bad.left (.step e.left (.nil _))),?_,by simp; omega⟩
    simpa using aux [t,w,i,a,z,x] (by rw [List.perm_iff_count]; intro; simp [List.count_cons]; omega)

lemma closeTwo (br : Bridge c b W a z t y) (hw : w = t ∨ w = y)
    (hz : z ∈ W) (ha : a ∉ W) (hw' : w ∉ W) (haw : a ≠ w)
    (path : Path c b n p l q) (hp : p ∈ W) (hq : q ∈ W)
    (hne : a ∉ p::l ++ [q]) (hne' : w ∉ p::l ++ [q]) (hz' : z ∉ l)
    (hu : u ∈ W) (hu' : u ∉ p::l ++ [q]) : Wheel c b (n+2) := by
  have hpq := path.ends
  by_cases zq : q = z
  · subst q
    have e := (br u hu (by simp at hu'; grind only) w hw).1
    have f := (br p hp hpq w hw).2
    apply path.close [u,w,a] (.step e.right.left (.step f.right.flip (.nil _))) (by simp; omega)
    · simp at hu' ⊢; grind only
    · simp at hu' hne hne' ⊢; grind only
  have f := (br q hq zq w hw).2
  by_cases zp : p = z
  · subst p
    have e := (br u hu (by simp at hu'; grind only) w hw).1
    apply path.close [a,w,u] (.step f.right (.step e.left (.nil _))) (by simp; omega)
    · simp; grind only
    · simp at hu' hne hne' ⊢; grind only
  have e := (br p hp zp w hw).1
  apply path.close [a,w,z] (.step f.right (.step e.right.flip (.nil _))) (by simp; omega)
  · simp; grind only
  · simp at hne hne' ⊢; grind only

lemma closeThree (br : Bridge c b W a z t y) (hz : z ∈ W)
    (hn : [a,t,y].Nodup) (out : ∀ i ∈ W, i ∉ [a,t,y])
    (path : Path c b n p l q) (hp : p ∈ W) (hq : q ∈ W)
    (hu : u ∈ W) (hu' : u ∉ p::l ++ [q]) (uz : u ≠ z)
    (avoid : ∀ v ∈ [a,t,y,z], v ∉ p::l ++ [q]) : Wheel c b (n+3) := by
  have Az : z ∉ p::l ++ [q] := avoid z (by simp)
  have e := (br q hq (by simp at Az; grind only) t (Or.inl rfl)).2
  have f := (br u hu uz y (Or.inr rfl)).2
  have g := (br p hp (by simp at Az; grind only) y (Or.inr rfl)).1
  apply path.close [t,a,u,y,z] (.step e (.step f.right.left (.step g.right.flip (.nil _)))) (by simp; omega)
  · simp at hn out ⊢; grind only
  · simp at avoid hu' ⊢; grind only

omit [DecidableEq V] in
lemma pickTwo (h : 2 ≤ F.card) : ∃ i ∈ F, ∃ j ∈ F, i ≠ j :=
  Finset.one_lt_card.mp h

lemma triangle (br : Bridge c b W a z t y) (hz : z ∈ W) (sz : 3 ≤ W.card)
    (hn : [a,t,y].Nodup) (out : ∀ i ∈ W, i ∉ [a,t,y]) : Wheel c b 3 := by
  obtain ⟨i,hi,j,hj,hij⟩ := pickTwo (F:=W.erase z) (by rw [Finset.card_erase_of_mem hz]; omega)
  simp at hi hj
  have e := (br i hi.2 hi.1 t (Or.inl rfl)).2
  have f := (br j hj.2 hj.1 y (Or.inr rfl)).2
  have g := (br i hi.2 hi.1 y (Or.inr rfl)).1
  exact ⟨i,_,.step e (.step f.right.left (.step g.right.flip (.nil _))),
    by simp at hn out ⊢; grind only,rfl⟩

lemma apply_even (no : ¬ Wheel c b (n+1)) (len : l.length + 4 = 2*n)
    (board : Board c b W n a x (l ++ [t,y])) (br : Bridge c (!b) W a z t y)
    (hz : z ∈ W) (k : ℕ) (hk : 2*(k+1)+2 ≤ n+1) (sz : k+3 ≤ W.card) :
    Wheel c (!b) (2*(k+1)+2) := by
  obtain ⟨nd,out⟩ := board.clean
  have safe : ∀ i ∈ W, i ∉ [a,t,y] := by simp at out ⊢; grind only
  have na : [a,t,y].Nodup := by simp [List.nodup_append] at nd ⊢; grind only
  have hh : 4*(k+1) ≤ (l ++ [t,y]).length := by simp; omega
  obtain ⟨pre,s,eq,hp⟩ := splitList _ _ hh
  obtain ⟨pre',o,p,d,q,hpre,hlen⟩ := suffix4 hp
  rw [eq,hpre] at board
  rw [List.append_assoc] at board
  have hb := build no k (l:=pre' ++ [o,p]) (s:=s) (d:=d) (q:=q) (by simp [hlen];omega)
    (by simpa using board : Board c b W n a x (pre' ++ [o,p] ++ d::q::s))
    (Finset.Subset.refl _) sz hz
  obtain ⟨_,i,j,r,w,u,path,hi,hj,zfree,hw,hu,hfree,supp⟩ := hb
  by_cases hs : s = []
  · rw [hpre,hs,List.append_nil] at eq
    have he : t = d ∧ y = q := by
      have hh := congrArg List.reverse eq
      simp at hh; grind only
    have hw' : w = t ∨ w = y := by grind only
    have aw : a ∉ W ∧ w ∉ W ∧ a ≠ w := by simp at safe na; grind only
    apply closeTwo br hw' hz aw.1 aw.2.1 aw.2.2 path hi hj _ _ zfree hu hfree
    · intro h; have := supp _ h; simp at this; grind only
    · intro h; have := supp _ h; simp at this; grind only
  · have hy : y ∈ s := by
      have hh := congrArg List.reverse eq
      cases hr : s.reverse with
      | nil => simp at hr; contradiction
      | cons u r =>
        rw [List.reverse_append,List.reverse_append,hr] at hh
        simp at hh
        rw [← List.mem_reverse, hr]; simp; grind only
    have aw : a ∉ W ∧ y ∉ W ∧ a ≠ y := by simp at safe na; grind only
    apply closeTwo br (Or.inr rfl) hz aw.1 aw.2.1 aw.2.2 path hi hj _ _ zfree hu hfree
    · intro h; have := supp _ h; simp at this; grind only
    · intro h; have := supp _ h; simp at this; grind only

lemma apply_odd (no : ¬ Wheel c b (n+1)) (len : l.length + 4 = 2*n)
    (board : Board c b W n a x (l ++ [t,y])) (br : Bridge c (!b) W a z t y)
    (hz : z ∈ W) (k : ℕ) (hk : 2*(k+1)+3 ≤ n+1) (sz : k+4 ≤ W.card) :
    Wheel c (!b) (2*(k+1)+3) := by
  obtain ⟨nd,out⟩ := board.clean
  have safe : ∀ i ∈ W, i ∉ [a,t,y] := by simp at out ⊢; grind only
  have na : [a,t,y].Nodup := by simp [List.nodup_append] at nd ⊢; grind only
  have sz' : k+3 ≤ (W.erase z).card := by rw [Finset.card_erase_of_mem hz]; omega
  obtain ⟨z',hz'⟩ := Finset.card_pos.mp (show 0 < (W.erase z).card by omega)
  obtain ⟨pre,s,eq,hp⟩ := splitList l (4*(k+1)) (by omega)
  obtain ⟨pre',o,p,d,q,hpre,hlen⟩ := suffix4 hp
  rw [eq,hpre] at board
  have hb := build no k (l:=pre' ++ [o,p]) (s:=s ++ [t,y]) (d:=d) (q:=q) (by simp [hlen];omega)
    (by simpa using board : Board c b W n a x (pre' ++ [o,p] ++ d::q::(s ++ [t,y])))
    (Finset.erase_subset z W) sz' hz'
  obtain ⟨_,i,j,r,w,u,path,hi,hj,_,_,hu,hfree,supp⟩ := hb
  simp at hi hj hu
  apply closeThree br hz na safe path hi.2 hj.2 hu.2 hfree hu.1
  intro g hg he
  have := supp g he
  simp at safe hg this; grind only

lemma from_anchor (no : ¬ Wheel c b (n+1)) (hm : 3 ≤ m) (hmn : m ≤ n+1)
    (sz : (m-1)/2 + 2 ≤ W.card) (hz : z ∈ W)
    (hw : Walk c b x s y) (e : Edge c b y a x) (ez : Edge c b z a x)
    (nd : (s ++ [a,x]).Nodup) (out : ∀ i ∈ W, i ∉ s ++ [a,x])
    (len : (s ++ [a,x]).length = 2*n) : Wheel c (!b) m := by
  simp at len
  obtain ⟨l,r,eq,hl⟩ := splitList s (s.length - 2) (by omega)
  have hr : r.length = 2 := by have hh := congrArg List.length eq; simp at hh; omega
  obtain _|⟨t,_|⟨y',_|⟨_,_⟩⟩⟩ := r <;> simp at hr
  subst s
  have yy : y = y' := Walk.last (l:=l ++ [t]) (by simpa using hw : Walk c b x (l ++ [t] ++ [y']) y)
  subst y'
  simp at len
  have br := force no ez hw (by simpa using nd) (by omega) hz (by simpa using out)
  have board : Board c b W n a x (l ++ [t,y]) :=
    ⟨[], by simpa using hw.append (.step e (.nil _)), by simpa using nd, by simp; omega,
       by simpa using out⟩
  by_cases h : m = 3
  · subst m
    apply triangle br hz (by omega)
    · simp [List.nodup_append] at nd ⊢; grind only
    · simp at out ⊢; grind only
  let k := (m-4)/2
  rcases show m = 2*(k+1)+2 ∨ m = 2*(k+1)+3 by unfold k; omega with he | he
  · rw [he]; exact apply_even no (by omega) board br hz k (by omega) (by omega)
  · rw [he]; exact apply_odd no (by omega) board br hz k (by omega) (by omega)

def AllBlue (c : Finset V → Bool) (b : Bool) (W : Finset V) (s : List V) : Prop :=
  s.IsChain (fun x y => ∀ z ∈ W, Edge c b z x y)

lemma AllBlue.head (h : AllBlue c b W (x::y::s)) :
    (∀ z ∈ W, Edge c b z x y) ∧ AllBlue c b W (y::s) :=
  List.isChain_cons_cons.mp h

lemma AllBlue.drop (h : AllBlue c b W (x::s)) : AllBlue c b W s := by
  cases s with
  | nil => exact .nil
  | cons _ _ => exact h.head.2

/-- Concatenate pairs of blue edges on consecutive triples of cycle vertices.
For odd length, use four consecutive vertices for the final three edges. -/
lemma bluePath {m : ℕ} (hm : 2 ≤ m)
    (hn : 3*m/2 ≤ s.length) (nd : s.Nodup) (out : ∀ i ∈ W, i ∉ s)
    (h : AllBlue c b W s) (hp : p ∈ W) (hq : q ∈ W)
    (sub : F ⊆ W) (sz : (m-1)/2 ≤ F.card) (pq : p ∉ F) (qq : q ∉ F) :
    ∃ l, Walk c b p (l ++ [q]) q ∧ l.Nodup ∧ l.length + 1 = 2*m ∧
      ∀ u ∈ l, u ∈ F ∨ u ∈ s := by
  induction m using Nat.strong_induction_on generalizing s p F with
  | h m ih =>
    obtain _|⟨a,_|⟨x,_|⟨d,s⟩⟩⟩ := s <;> simp at hn <;> try omega
    have e := h.head.1 p hp
    have f := h.head.2.head.1
    by_cases hm2 : m = 2
    · subst m
      refine ⟨[a,x,d],.step e (.step (f q hq).left.right (.nil _)),?_,rfl,by simp⟩
      simp at nd ⊢; grind only
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < F.card by omega)
    have oi := out i (sub hi)
    by_cases hm3 : m = 3
    · subst m
      obtain _|⟨y,s⟩ := s <;> simp at hn
      have g := h.head.2.head.2.head.1 q hq
      refine ⟨[a,x,i,d,y],.step e (.step (f i (sub hi)).left
        (.step g.left.right (.nil _))),?_,rfl,?_⟩
      · simp at nd oi ⊢; grind only
      · simp; grind only
    obtain ⟨l,hw,hl,len,mem⟩ := ih (m-2) (by omega) (by omega) (s:=s)
      (by omega) (by simp at nd; exact nd.2.2.2)
      (by simp at out; grind only) h.drop.drop.drop (sub hi)
      ((Finset.erase_subset i F).trans sub) (by rw [Finset.card_erase_of_mem hi];omega)
      (by simp) (by simp [qq])
    refine ⟨a::x::d::i::l,.step e (.step (f i (sub hi)).left.right hw),?_,by simp; omega,?_⟩
    · have sep : ∀ u ∈ l, u ∉ [a,x,d,i] := by
        intro u hu
        rcases mem u hu with h1 | h1
        · have := out u (sub (Finset.mem_of_mem_erase h1))
          simp at h1 this ⊢; grind only
        · simp at nd oi ⊢; grind only
      have hn' : [a,x,d,i].Nodup := by simp at nd oi ⊢; grind only
      exact (List.nodup_append (l₁:=[a,x,d,i]) (l₂:=l)).mpr
        ⟨hn',hl,fun a ha b hb he => sep b hb (he ▸ ha)⟩
    · intro u hu
      simp at hu ⊢
      rcases hu with rfl|rfl|rfl|rfl|h' <;> try tauto
      rcases mem u h' with h1|h1
      · exact Or.inl (Finset.mem_of_mem_erase h1)
      · tauto

lemma blueWheel (hm : 3 ≤ m)
    (hn : 3*m/2 ≤ s.length) (nd : s.Nodup) (out : ∀ i ∈ W, i ∉ s)
    (h : AllBlue c b W s) (sz : (m-1)/2 + 2 ≤ W.card) : Wheel c b m := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  obtain ⟨l,hw,hl,len,mem⟩ := bluePath (m:=m) (by omega) hn nd out h hx hx (Finset.erase_subset x W)
    (by rw [Finset.card_erase_of_mem hx];omega) (by simp) (by simp)
  refine ⟨_,_,hw,?_,by simpa using len⟩
  have hxl : x ∉ l := by
    intro hi; have := mem x hi; simp [out x hx] at this
  simp [List.nodup_append,hl]; grind only

lemma breakAt (h : Walk c b x l y) (bad : ¬ AllBlue c (!b) W (x::l)) :
    ∃ p a q s r z, l = s ++ a::q::r ∧ Walk c b x s p ∧ Edge c b p a q ∧
      Walk c b q r y ∧ z ∈ W ∧ (Edge c b z a p ∨ Edge c b z a q) := by
  induction h with
  | nil => exact False.elim (bad (.singleton _))
  | @step x a q y l e h ih =>
    by_cases h1 : ∃ z ∈ W, Edge c b z a x ∨ Edge c b z a q
    · obtain ⟨z,hz,hz'⟩ := h1
      exact ⟨x,a,q,[],l,z,rfl,.nil _,e,h,hz,hz'⟩
    have bad' : ¬ AllBlue c (!b) W (q::l) := by
      intro good; apply bad
      refine List.isChain_cons_cons.mpr ⟨?_,List.isChain_cons_cons.mpr ⟨?_,good⟩⟩
      · intro z hz; exact (opp (fun h' => h1 ⟨z,hz,Or.inl h'⟩ : ¬ Edge c b z a x)).right
      · intro z hz; exact opp (fun h' => h1 ⟨z,hz,Or.inr h'⟩)
    obtain ⟨p,d,t,s,r,z,eq,hp,hf,hr,hz,g⟩ := ih bad'
    exact ⟨p,d,t,a::q::s,r,z,by rw [eq]; rfl,.step e hp,hf,hr,hz,g⟩

lemma extendWheel [Fintype V] (h : Wheel c b n)
    (hm : 3 ≤ m) (hmn : m ≤ n+1) (sz : 2*(n+1)+(m-1)/2 ≤ Fintype.card V) :
    Wheel c b (n+1) ∨ Wheel c (!b) m := by
  by_cases no : Wheel c b (n+1)
  · exact Or.inl no
  right
  obtain ⟨x,l,h,nd,len⟩ := h
  let W := l.toFinsetᶜ
  have out : ∀ i ∈ W, i ∉ l := by simp [W]
  have card : (m-1)/2 + 2 ≤ W.card := by
    simp [W,Finset.card_compl,List.toFinset_card_of_nodup nd]; omega
  by_cases all : AllBlue c (!b) W (x::l)
  · exact blueWheel hm (by omega) nd out all.drop card
  obtain ⟨p,a,q,s,r,z,rfl,hp,e,hr,hz,g⟩ := breakAt h all
  have path := hr.append hp
  have nd' : (r ++ s ++ [a,q]).Nodup := by
    have h1 : ((a::q::r) ++ s).Nodup := List.perm_append_comm.nodup_iff.mp nd
    exact List.perm_append_comm.nodup_iff.mp (show ([a,q] ++ (r ++ s)).Nodup from h1)
  have len' : (r ++ s ++ [a,q]).length = 2*n := by simp at len ⊢; omega
  have out' : ∀ i ∈ W, i ∉ r ++ s ++ [a,q] := by simp at out ⊢; grind only
  rcases g with g|g
  · obtain ⟨l,eq⟩ := path.tail (by intro he; rw [he] at len';simp at len';omega)
    rw [eq] at path nd' len' out'
    apply from_anchor no hm hmn card hz path.rev e.flip g
    · have hn : (l ++ [p,a,q]).Nodup := by simpa using nd'
      have hnl : l.Nodup ∧ p ∉ l ∧ a ∉ l ∧ q ∉ l ∧ [p,a,q].Nodup := by
        simp [List.nodup_append] at hn ⊢; grind only
      simp [List.nodup_append] at hnl ⊢; grind only
    · simp at out' ⊢; grind only
    · simpa using len'
  · exact from_anchor no hm hmn card hz path e g nd' out' len'

lemma base {N : ℕ} (c : Finset (Fin N) → Bool) (h : 5 ≤ N) :
    Wheel c true 2 ∨ Wheel c false 2 := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let a : Fin N := ⟨2,by omega⟩
  let d : Fin N := ⟨3,by omega⟩
  let e : Fin N := ⟨4,by omega⟩
  have aux : ∀ u v, [u,j,v,i].Nodup → c {i,u,j} = c {i,v,j} →
      Wheel c true 2 ∨ Wheel c false 2 := by
    intro u v nd eq
    have hw : Wheel c (c {i,v,j}) 2 := ⟨i,_,.step (show Edge c (c {i,v,j}) i u j from eq) (.step (Edge.flip (x:=i) (y:=v) (z:=j) rfl)
      (.nil _)),nd,rfl⟩
    cases h' : c {i,v,j} <;> simp [h'] at hw <;> tauto
  by_cases h1 : c {i,a,j} = c {i,d,j}
  · exact aux a d (by simp [i,j,a,d]) h1
  by_cases h2 : c {i,a,j} = c {i,e,j}
  · exact aux a e (by simp [i,j,a,e]) h2
  exact aux d e (by simp [i,j,d,e]) ((by decide : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c) _ _ _ h1 h2)

lemma diagonal {N : ℕ} (c : Finset (Fin N) → Bool) (hn : 2 ≤ n)
    (hN : 5 ≤ N) (size : 2*n + (n-1)/2 ≤ N) :
    Wheel c true n ∨ Wheel c false n := by
  induction n, hn using Nat.le_induction with
  | base => exact base c hN
  | succ n hn ih =>
    rcases ih (by omega) with h|h
    · exact extendWheel h (by omega) le_rfl (by simpa)
    · exact (extendWheel h (m:=n+1) (by omega) le_rfl (by simpa)).symm

lemma offDiag {N : ℕ} (c : Finset (Fin N) → Bool) (hm : 3 ≤ m)
    (hn : m ≤ n) (size : 2*n + (m-1)/2 ≤ N) :
    Wheel c true n ∨ Wheel c false m := by
  induction n, hn using Nat.le_induction with
  | base => exact diagonal c (by omega) (by omega) size
  | succ n hn ih =>
    rcases ih (by omega) with h|h
    · exact extendWheel h hm (by omega) (by simpa)
    · exact Or.inr h


lemma Walk.indices (h : Walk c b x l y) (deflt : V) {i : ℕ} (hi : 2*i < l.length) :
    Edge c b ((x::l)[2*i]?.getD deflt) ((x::l)[2*i+1]?.getD deflt)
      ((x::l)[2*i+2]?.getD deflt) := by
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
    (h : Wheel col b n) (hn : 0 < n) : HasCycle N 3 n col b := by
  obtain ⟨x,l,hw,nd,len⟩ := h
  obtain ⟨s,rfl⟩ := hw.tail (by intro eq; simp [eq] at len;omega)
  simp at len
  let f := fun i : ℕ => (x::(s ++ [x]))[i]?.getD x
  have nd' : (x::s).Nodup := List.perm_append_comm.nodup_iff.mp nd
  have small : ∀ i (hi : i < (x::s).length), f i = (x::s)[i] := by
    intro i hi
    change ((x::s) ++ [x])[i]?.getD x = _
    rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi]
    rfl
  have cyclic : ∀ i ≤ 2*n, f (i % (2*n)) = f i := by
    intro i hi
    rcases hi.eq_or_lt with rfl | hlt
    · rw [Nat.mod_self]
      have he : (x::s).length = 2*n := by simpa using len
      change x = ((x::s) ++ [x])[2*n]?.getD x
      rw [List.getElem?_append_right he.le, he, Nat.sub_self]
      rfl
    · rw [Nat.mod_eq_of_lt hlt]
  refine ⟨f,?_,?_⟩
  · intro i hi j hj he
    simp only [Set.mem_Iio,show 3-1=2 by decide] at hi hj
    rw [small i (by simp;omega),small j (by simp;omega)] at he
    exact nd'.getElem_inj_iff.mp he
  · intro i hi
    rw [show Finset.range 3 = {0,1,2} by decide]
    simp only [Finset.image_insert,Finset.image_singleton,show 3-1=2 by decide,Nat.add_zero,
      show i * 2 = 2*i from Nat.mul_comm _ _,cyclic _ (show 2*i ≤ 2*n by omega),
      cyclic _ (show 2*i+1 ≤ 2*n by omega),cyclic _ (show 2*i+2 ≤ 2*n by omega)]
    exact hw.indices x (i:=i) (by simp;omega)

end LooseThree

theorem OMA.solution : OMA.R_arxiv_1806_07720_R1_H2_R1.H1 := by
  intro n m hm hmn col
  rcases LooseThree.offDiag col hm hmn.le le_rfl with h|h
  · exact Or.inl (h.realize (by omega))
  · exact Or.inr (h.realize (by omega))
