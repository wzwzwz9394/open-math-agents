import OMAStatements.S_opg_stable_set_meeting_all_longest_directed_paths
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Prod

-- Problem: Stable set meeting all longest directed paths
-- Credit: @ChimdinduDenalexOrakwue
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c5c25c18e94d826088e25085d037635ffd0b21/proofs/opg-stable-set-meeting-all-longest-directed-paths.lean (via LTS Wiki)
-- Related construction by Ai, Wang and Zhao, arXiv:2611.36316.
-- Keep the earlier proof's spine and interval method, with a new local
-- oriented graph found by searching for three cyclically related detours.
-- There are 20 blocks of 13 vertices. A longest path uses 20 vertices.

namespace LPX
open OMA.S_opg_stable_set_meeting_all_longest_directed_paths (IsDirectedPath)
universe u
abbrev I := Fin 20
abbrev J := Fin 13
structure Node : Type u where
  i : I
  j : J
  deriving DecidableEq
instance : Finite Node := Finite.of_injective (fun v : Node => (v.i, v.j)) (by intro x y h; cases x; cases y; simpa using h)

/-- Coordinates 0,1,2 form the triangle and 12 is the spine vertex. -/
def forward (x : J) : List J :=
  [[1,11],[2,9],[0,10],[4,6],[5,7],[3,8],[9],[10],[11],[2,3],[0,4],[1,5],[]][x.val]!
def next (r : Bool) (x : J) := if r then (List.finRange 13).filter (fun v => x ∈ forward v) else forward x
def left (x : J) : ℕ := if x=12 then 10 else if 3 ≤ x.val ∧ x.val < 6 then 1 else 0
def right (x : J) : ℕ := if x.val < 3 ∨ x=12 then 10 else 9
def lo (r : Bool) (x : J) := if r then 10 - right x else left x
def hi (r : Bool) (x : J) := if r then 10 - left x else right x

def rev (i : I) : Bool := i.val < 10
def off (i : I) := if rev i then i.val else i.val - 10
def a (x : Node) := off x.i + lo (rev x.i) x.j
def b (x : Node) := off x.i + hi (rev x.i) x.j
def D : Digraph Node where
  Adj x y := (x.i=y.i ∧ y.j ∈ next (rev x.i) x.j) ∨ b x < a y
instance (x y : Node) : Decidable (D.Adj x y) :=
  inferInstanceAs (Decidable ((x.i=y.i ∧ y.j ∈ next (rev x.i) x.j) ∨ b x < a y))

/-- Certify the upper endpoint for every continuation inside one block.
The counter k starts at the lower endpoint and increases by one per arc. -/
def test (r : Bool) : ℕ → ℕ → J → List J → Bool
  | 0,_,_,_ => false
  | n+1,k,x,s => decide (k ≤ hi r x) &&
    (next r x).all (fun y => decide (y ∈ x::s) || test r n (k+1) y (x::s))

set_option maxHeartbeats 5000000 in
lemma checked : ∀ (r : Bool) (x : J), test r 13 (lo r x) x [] = true := by decide +kernel

/-- At an interval jump the local certificate can be restarted. -/
lemma walk_bound (x : Node) (l : List Node) (hn : (x::l).Nodup) (hc : (x::l).IsChain D.Adj)
    {n k : ℕ} {s : List J} (hs : ∀ j ∈ s, (Node.mk x.i j) ∉ x::l)
    (ht : test (rev x.i) n k x.j s = true) : off x.i + k + l.length < 20 := by
  induction l generalizing x n k s with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      have h := of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
      have top : ∀ i j, off i + hi (rev i) j < 20 := by decide
      have := top x.i x.j
      simp; omega
  | cons y l ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨hk,he⟩ := Bool.and_eq_true_iff.mp ht
      obtain ⟨e,hc⟩ := List.isChain_cons_cons.mp hc
      simp only [List.length_cons]
      rcases e with ⟨eq,mem⟩|h
      · have fresh : ∀ j ∈ x.j::s, (Node.mk y.i j) ∉ y::l := by
          intro j hj
          rw [← eq]
          rcases List.mem_cons.mp hj with rfl|t
          · exact hn.notMem
          exact fun h => hs j t (List.mem_cons_of_mem _ h)
        have hy : y.j ∉ x.j::s := fun h => fresh _ h (List.mem_cons_self ..)
        have hz := List.all_eq_true.mp he y.j mem
        simp [hy,eq] at hz
        have := ih y hn.of_cons hc fresh hz
        rw [eq]; omega
      · have hb := of_decide_eq_true hk
        have := ih y hn.of_cons hc (by simp) (checked _ _)
        unfold b a at h
        omega

lemma bound {p : List Node} (hn : p.Nodup) (hc : p.IsChain D.Adj) : p.length ≤ 20 := by
  cases p with
  | nil => simp
  | cons x l =>
    have := walk_bound x l hn hc (by simp) (checked _ _)
    simp only [List.length_cons]
    omega

lemma pathList {α : Type*} {G : Digraph α} {n : ℕ} {p : Fin (n+1) → α} (h : IsDirectedPath G p) :
    (List.ofFn p).Nodup ∧ List.IsChain G.Adj (List.ofFn p) := by
  refine ⟨?_, List.isChain_ofFn.mpr ?_⟩
  · rw [List.Nodup, List.pairwise_ofFn]
    exact fun i j hij eq => (ne_of_lt hij) (h.1 eq)
  · intro i hi
    exact h.2 ⟨i, by omega⟩

def root (i : I) : Node := ⟨i,12⟩
def spine : List Node := (List.finRange 20).map root
def tri (i : I) (t : Fin 3) : Node := ⟨i,⟨t.val,by omega⟩⟩
def small (t : Fin 3) : List J :=
  [[3,6,9,2,10,4,5,8,11,1],[4,7,10,0,11,5,3,6,9,2],[5,8,11,1,9,3,4,7,10,0]][t.val]!
def avoid (i : I) (t : Fin 3) : List Node :=
  let start := if rev i then i.val else i.val-9
  spine.take start ++ ((if rev i then (small t).reverse else small t).map (Node.mk i)) ++ spine.drop (start+10)
abbrev Good (p : List Node) := p.Nodup ∧ List.IsChain D.Adj p ∧ p.length=20
lemma spineGood : Good spine := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
lemma avoidGood : ∀ i t, Good (avoid i t) := by decide +kernel
abbrev near (x y : Node) := D.Adj x y ∨ D.Adj y x
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
lemma cover : ∀ (i : I) (t : Fin 3), ∀ v ∈ avoid i t, near (root i) v ∨ ∃ s : Fin 3, s ≠ t ∧ v = tri i s := by decide +kernel
lemma triNear : ∀ i (s t : Fin 3), s ≠ t → near (tri i s) (tri i t) := by decide +kernel
set_option maxHeartbeats 3000000 in
lemma oriented (x y : Node.{u}) : D.Adj x y → ¬ D.Adj y x := by
  by_cases e : x.i = y.i
  · have h : ∀ (i : I) (j k : J), (D.{u}).Adj ⟨i,j⟩ ⟨i,k⟩ → ¬ (D.{u}).Adj ⟨i,k⟩ ⟨i,j⟩ :=
      by decide +kernel
    cases x; cases y
    simp only at e
    subst_vars
    apply h
  · have h : ∀ (i : I) (j : J), a.{u} ⟨i,j⟩ ≤ b.{u} ⟨i,j⟩ := by decide
    intro s t
    have hx : a x ≤ b x := h x.i x.j
    have hy : a y ≤ b y := h y.i y.j
    have s' : b x < a y := s.resolve_left (fun m => e m.1)
    have t' : b y < a x := t.resolve_left (fun m => e m.1.symm)
    omega
lemma irr (x : Node.{u}) : ¬(D.{u}).Adj x x := fun e => oriented x x e e
lemma isolated {S : Set Node} (hs : S.Pairwise (fun x y => ¬D.Adj x y)) {x y : Node} (hx : x ∈ S) (hy : y ∈ S) : ¬ near x y := by
  intro e
  by_cases hh : x=y
  · subst y; exact e.elim (irr x) (irr x)
  · exact e.elim (hs hx hy hh) (hs hy hx (fun he => hh he.symm))

lemma goodPath {p : List Node} (hp : Good p) :
    ∃ f : Fin (19+1) → Node, IsDirectedPath D f ∧ List.ofFn f = p := by
  obtain ⟨hn,hc,hl⟩ := hp
  let f : Fin (19+1) → Node := fun i => p.get (Fin.cast hl.symm i)
  refine ⟨f, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i j eq
      have he := List.nodup_iff_injective_get.mp hn eq
      exact Fin.ext (congrArg (fun k : Fin p.length => k.val) he)
    · intro i
      exact List.isChain_iff_getElem.mp hc i.val (by have := i.isLt; omega)
  · apply List.ext_getElem
    · simpa only [List.length_ofFn] using hl.symm
    · intro i hi hp'
      simp only [List.getElem_ofFn, f, List.get_eq_getElem]; rfl
end LPX

open LPX in
theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_stable_set_meeting_all_longest_directed_paths.main) := by
  intro h
  obtain ⟨S,hs,hit⟩ := @h Node _ D irr
  have meet : ∀ p, Good p → ∃ v ∈ S, v ∈ p := by
    intro p hp
    obtain ⟨f,hf,hp'⟩ := goodPath hp
    obtain ⟨i,hi⟩ := hit 19 f hf (by
      intro m q hq
      obtain ⟨hn,hc⟩ := pathList hq
      have hb := bound hn hc
      simp only [List.length_ofFn] at hb
      omega)
    have hm : f i ∈ List.ofFn f := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact ⟨f i,hi,hp' ▸ hm⟩
  obtain ⟨z,hz,hp⟩ := meet spine spineGood
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  have ht : ∃ t : Fin 3, ∀ s, tri i s ∈ S → s=t := by
    by_cases hex : ∃ t, tri i t ∈ S
    · obtain ⟨t,ht⟩ := hex
      exact ⟨t,fun s hs' => by by_contra e; exact isolated hs hs' ht (triNear i s t e)⟩
    · exact ⟨0,fun s hs' => (hex ⟨s,hs'⟩).elim⟩
  obtain ⟨t,ht⟩ := ht
  obtain ⟨v,hv,hp⟩ := meet (avoid i t) (avoidGood i t)
  rcases cover i t v hp with e | ⟨s,ne,rfl⟩
  · exact isolated hs hz hv e
  · exact ne (ht s hv)
