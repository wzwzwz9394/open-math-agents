import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2

-- Credit: @drdedge
open OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2

/-!
A counting proof of the order-56 lower bound. Given distant poles and full
radius-four balls, index each pole's twelve leaves by the twelve middle
vertices. The middle vertices form six matched pairs. The cross edges give
arrows between these pairs via paths of length three.

Color a pair by the branch omitted by its two outgoing arrows. The incoming
arrows come from the other two colors, with adjacency exactly between pairs
of distinct colors. A cross edge whose two siblings lead to the same middle
pair is now forced, contradicting uniqueness of short routes.
-/

namespace CubicDirect
open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical


namespace TwoPoles
variable {G : SimpleGraph (Fin 56)} {x y : (Fin 56)} {Z : Type} {s : Z → (Fin 56)}

structure Tree (G : SimpleGraph (Fin 56)) : Prop where
  conn : ConnCubic G
  full : ∀ x, 46 ≤ #{y | G.dist x y ≤ 4}

namespace Tree

variable (h : Tree G)
include h

/-- One saturated radius forces all smaller balls to be saturated. -/
lemma sizes (x : (Fin 56)) :
    #{y | G.dist x y ≤ 0} = 1 ∧ #{y | G.dist x y ≤ 1} = 4 ∧
    #{y | G.dist x y ≤ 2} = 10 ∧ #{y | G.dist x y ≤ 3} = 22 ∧ #{y | G.dist x y ≤ 4} = 46 := by
  have a := ball_step h.conn x 0
  have b := ball_step h.conn x 1
  have c := ball_step h.conn x 2
  have d := ball_step h.conn x 3
  have f := h.full x
  have e := ball_cap h.conn x 0
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] at a b c d e
  omega

/-- Full balls leave no room for two neighbors in the previous two outer layers. -/
lemma direction (o : (Fin 56)) {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 3)
    {a b v : (Fin 56)} (ha : G.Adj o a) (hb : G.Adj o b)
    (da : G.dist v a ≤ k) (db : G.dist v b ≤ k) (dv : k ≤ G.dist o v) : a = b := by
  let m (x : (Fin 56)) := ∑ y ∈ G.neighborFinset o, if G.dist x y ≤ k then 1 else 0
  let f (x : (Fin 56)) := (if G.dist o x ≤ k+1 then 1 else 0) +
      2 * (if G.dist o x ≤ k-1 then 1 else 0)
  have lower (x : (Fin 56)) (_ : x ∈ (univ : Finset (Fin 56))) : f x ≤ m x := by
    by_cases d : G.dist o x ≤ k-1
    · have eq (y : (Fin 56)) (hy : y ∈ G.neighborFinset o) :
          (if G.dist x y ≤ k then 1 else 0 : ℕ) = 1 := by
        have t := h.conn.1.dist_triangle (u := x) (v := o) (w := y)
        rw [dist_comm (u := x) (v := o), dist_eq_one_iff_adj.mpr
          ((G.mem_neighborFinset o y).mp hy)] at t
        exact if_pos (by omega)
      unfold m f
      rw [sum_congr rfl eq,sum_const,card_neighborFinset_eq_degree,h.conn.2,smul_eq_mul]
      rw [if_pos d, if_pos (show G.dist o x ≤ k+1 by omega)]
    unfold f
    rw [if_neg d]
    by_cases u : G.dist o x ≤ k+1
    · have eq : G.dist x o = G.dist o x - 1 + 1 := by rw [dist_comm]; omega
      obtain ⟨y,hy,dy⟩ := predecessor h.conn.1 x o eq
      unfold m
      rw [if_pos u, sum_boole]
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hy,by omega⟩⟩
    simp [u]
  have total : ∑ x, f x = ∑ x, m x := by
    unfold f m
    rw [sum_add_distrib,← mul_sum,sum_boole,sum_boole,
      sum_comm (s := univ) (t := G.neighborFinset o)]
    simp only [sum_boole, Nat.cast_id]
    have e (y : (Fin 56)) (_ : y ∈ G.neighborFinset o) :
        #{x | G.dist x y ≤ k} = #{x | G.dist o x ≤ k} := by
      simp_rw [dist_comm (v := y)]
      obtain ⟨_,a,b,c,_⟩ := h.sizes o
      obtain ⟨_,d,e,f,_⟩ := h.sizes y
      interval_cases k <;> omega
    rw [sum_congr rfl e, sum_const, card_neighborFinset_eq_degree,h.conn.2,smul_eq_mul]
    obtain ⟨a,b,c,d,e⟩ := h.sizes o
    interval_cases k <;> simp only [Nat.reduceAdd, Nat.reduceSub] <;> omega
  have eq := (sum_eq_sum_iff_of_le lower).mp total v (mem_univ v)
  have le : m v ≤ 1 := by
    rw [← eq]
    unfold f
    rw [if_neg (show ¬ G.dist o v ≤ k-1 by omega)]
    split <;> decide
  unfold m at le
  rw [sum_boole] at le
  exact card_le_one.mp le _ (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr ha,da⟩)
    _ (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr hb,db⟩)

lemma other {o a b v : (Fin 56)} {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ 3)
    (ha : G.Adj o a) (hb : G.Adj o b) (hab : a ≠ b)
    (da : G.dist v a ≤ k) (dv : k ≤ G.dist o v) : k+1 ≤ G.dist v b := by
  by_contra! hlt
  exact hab (h.direction o hk hu ha hb da (by omega) dv)

lemma d2 {a b c : (Fin 56)} (ab : G.Adj a b) (bc : G.Adj b c) (ne : a ≠ c) :
    G.dist a c = 2 := by
  have d := h.other (k:=1) (v:=a) (by decide) (by decide) ab.symm bc ne
    (by rw [dist_self]; decide) (dist_eq_one_iff_adj.mpr ab.symm).ge
  have t := h.conn.1.dist_triangle (u := a) (v := b) (w := c)
  rw [dist_eq_one_iff_adj.mpr ab,dist_eq_one_iff_adj.mpr bc] at t
  exact t.antisymm d

lemma d3 {a b c d : (Fin 56)} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (bd : b ≠ d) : G.dist a d = 3 := by
  have t₂ := h.d2 ab bc ac
  have t := h.other (k:=2) (v:=a) (by decide) (by decide) bc.symm cd bd
    (by rw [dist_eq_one_iff_adj.mpr ab]; decide) (by rw [dist_comm,t₂])
  have t' := h.conn.1.dist_triangle (u := a) (v := c) (w := d)
  rw [dist_eq_one_iff_adj.mpr cd,t₂] at t'
  exact t'.antisymm t

lemma d4 {a b c d e : (Fin 56)} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e) : 4 ≤ G.dist a e :=
  h.other (k:=3) (v:=a) (by decide) (by decide) cd.symm de ce
    (by rw [h.d2 ab bc ac]; decide) (by rw [dist_comm,h.d3 ab bc cd ac bd])

lemma d5 {a b c d e f : (Fin 56)} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (de : G.Adj d e) (ef : G.Adj e f) (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e)
    (df : d ≠ f) : 4 ≤ G.dist a f :=
  h.other (k:=3) (v:=a) (by decide) (by decide) de.symm ef df
    (by rw [h.d3 ab bc cd ac bd]) (by rw [dist_comm]; exact (h.d4 ab bc cd de ac bd ce).trans' (by decide))

end Tree

/-- At distance seven the two pole trees occupy 44 vertices. Each pole's
closed 4-ball complements the other pole's closed 2-ball. -/
structure Poles (G : SimpleGraph (Fin 56)) (x y : (Fin 56)) : Prop extends Tree G where
  far : 7 ≤ G.dist x y

lemma Poles.turn (h : Poles G x y) : Poles G y x :=
  ⟨h.toTree, by rw [dist_comm]; exact h.far⟩

lemma Poles.outer (h : Poles G x y) (v : (Fin 56)) (hv : 3 ≤ G.dist y v) : G.dist x v ≤ 4 := by
  let X := univ.filter fun u => G.dist x u ≤ 4
  let Y := univ.filter fun u => G.dist y u ≤ 2
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro u hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    have t := h.conn.1.dist_triangle (u := x) (v := u) (w := y)
    rw [dist_comm (u := u) (v := y)] at t
    have := h.far
    omega
  have hc : X ∪ Y = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint dis, Fintype.card_fin]
    exact congrArg₂ (· + ·) (h.sizes x).2.2.2.2 (h.sizes y).2.2.1
  rcases mem_union.mp (hc.symm ▸ mem_univ v : v ∈ X ∪ Y) with t|t
  · exact (mem_filter.mp t).2
  have := (mem_filter.mp t).2
  omega

lemma Poles.opposite (h : Poles G x y) {v : (Fin 56)} (hv : G.dist x v = 3) :
    G.dist y v = 4 := by
  have t := h.conn.1.dist_triangle (u := x) (v := v) (w := y)
  rw [dist_comm (u := v) (v := y)] at t
  have a := h.far
  have b := h.turn.outer v (by omega)
  omega

lemma Tree.third (h : Tree G) {a b c : (Fin 56)} (ab : G.Adj a b) (ac : G.Adj a c) (bc : b ≠ c) :
    ∃ d, G.Adj a d ∧ d ≠ b ∧ d ≠ c ∧ ∀ w, G.Adj a w → w ≠ b → w ≠ c → w = d := by
  let S := ((G.neighborFinset a).erase b).erase c
  have hc : #S = 1 := by
    unfold S
    rw [card_erase_of_mem (mem_erase.mpr ⟨bc.symm,(G.mem_neighborFinset ..).mpr ac⟩),
      card_erase_of_mem ((G.mem_neighborFinset ..).mpr ab), card_neighborFinset_eq_degree, h.conn.2]
  obtain ⟨d,hd⟩ := card_eq_one.mp hc
  have eq (w : (Fin 56)) : G.Adj a w ∧ w ≠ b ∧ w ≠ c ↔ w = d := by
    rw [← mem_singleton, ← hd]
    simp only [S, mem_erase, mem_neighborFinset]
    exact ⟨fun ⟨a,b,c⟩ => ⟨c,b,a⟩,fun ⟨c,b,a⟩ => ⟨a,b,c⟩⟩
  have ⟨hd₀,hd₁,hd₂⟩ := (eq d).mpr rfl
  exact ⟨d,hd₀,hd₁,hd₂,fun w h₁ h₂ h₃ => (eq w).mp ⟨h₁,h₂,h₃⟩⟩

lemma Tree.via {a b c d : (Fin 56)} (h : Tree G) (ab : G.dist a b ≤ 1)
    (bc : G.Adj b c) (cd : G.Adj c d) : G.dist a d ≤ 3 := by
  have t := h.conn.1.dist_triangle (u := a) (v := b) (w := c)
  have u := h.conn.1.dist_triangle (u := a) (v := c) (w := d)
  rw [dist_eq_one_iff_adj.mpr bc] at t
  rw [dist_eq_one_iff_adj.mpr cd] at u
  exact u.trans (Nat.add_le_add_right (t.trans (Nat.add_le_add_right ab 1)) 1)

lemma at_depth {a b c : (Fin 56)} {i j : ℕ} (ha : G.dist c a = i)
    (hb : G.dist c b = j) (h : i ≠ j) : a ≠ b :=
  fun e => h (ha.symm.trans ((congrArg (G.dist c) e).trans hb))

lemma Tree.unique (h : Tree G) {a b c : (Fin 56)} (da : G.dist x a = 4)
    (ab : G.Adj a b) (ac : G.Adj a c) (db : G.dist x b = 3) (dc : G.dist x c = 3) : b = c :=
  h.direction a (k:=3) (v:=x) (by decide) (by decide) ab ac db.le dc.le
    (by rw [dist_comm,da]; decide)

/-- The index type labels the 12 vertices lying at distance four from both poles. -/
structure Frame (G : SimpleGraph (Fin 56)) (x y : (Fin 56)) (s : Z → (Fin 56)) : Prop extends Poles G x y where
  inj : Function.Injective s
  left : ∀ i, G.dist x (s i) = 4
  right : ∀ i, G.dist y (s i) = 4
  all : ∀ v, G.dist x v = 4 → G.dist y v = 4 → ∃ i, s i = v

lemma Frame.turn (h : Frame G x y s) : Frame G y x s :=
  ⟨h.toPoles.turn,h.inj,h.right,h.left,fun v a b => h.all v b a⟩

lemma Poles.frame (h : Poles G x y) :
    ∃ (Z : Type) (_ : Fintype Z) (s : Z → (Fin 56)), Fintype.card Z = 12 ∧ Frame G x y s := by
  let X := univ.filter fun v => G.dist x v ≤ 3
  let Y := univ.filter fun v => G.dist y v ≤ 3
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro v hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    have t := h.conn.1.dist_triangle (u := x) (v := v) (w := y)
    rw [dist_comm (u := v) (v := y)] at t
    have := h.far
    omega
  let S := (X ∪ Y)ᶜ
  have eq (v : (Fin 56)) : v ∈ S ↔ G.dist x v = 4 ∧ G.dist y v = 4 := by
    simp only [S,X,Y,mem_compl,mem_union,mem_filter,mem_univ,true_and]
    constructor
    · intro hh
      have a := h.outer v (by omega)
      have b := h.turn.outer v (by omega)
      omega
    · omega
  refine ⟨↥S, inferInstance,Subtype.val,?_,h,Subtype.val_injective,
    fun i => ((eq i).mp i.2).1,fun i => ((eq i).mp i.2).2,
    fun v a b => ⟨⟨v,(eq v).mpr ⟨a,b⟩⟩,rfl⟩⟩
  have a : #X = 22 := (h.sizes x).2.2.2.1
  have b : #Y = 22 := (h.sizes y).2.2.2.1
  rw [Fintype.card_coe]
  unfold S
  rw [card_compl,card_union_of_disjoint dis,a,b,Fintype.card_fin]

/-- From each middle vertex follow the unique three ancestors on one side. -/
structure Side (G : SimpleGraph (Fin 56)) (x y : (Fin 56)) (s : Z → (Fin 56)) extends Frame G x y s where
  l : Z → (Fin 56)
  p : Z → (Fin 56)
  a : Z → (Fin 56)
  sl : ∀ i, G.Adj (s i) (l i)
  lp : ∀ i, G.Adj (l i) (p i)
  pa : ∀ i, G.Adj (p i) (a i)
  ax : ∀ i, G.Adj (a i) x
  dl : ∀ i, G.dist x (l i) = 3
  dp : ∀ i, G.dist x (p i) = 2
  da : ∀ i, G.dist x (a i) = 1

lemma Frame.side (h : Frame G x y s) : Nonempty (Side G x y s) := by
  choose l sl dl using fun i => predecessor h.conn.1 x (s i) (h.left i)
  choose p lp dp using fun i => predecessor h.conn.1 x (l i) (dl i)
  choose a pa da using fun i => predecessor h.conn.1 x (p i) (dp i)
  exact ⟨⟨h,l,p,a,sl,lp,pa,fun i => (dist_eq_one_iff_adj.mp (da i)).symm,dl,dp,da⟩⟩

namespace Side
variable (A : Side G x y s)
include A

lemma other (i : Z) : G.dist y (A.l i) = 4 := A.opposite (A.dl i)

/-- Each leaf has precisely one neighbor in the middle. -/
lemma leaf (v : (Fin 56)) (hv : G.dist x v = 3) : ∃! i, G.Adj v (s i) := by
  obtain ⟨u,vu,du⟩ := predecessor A.conn.1 x v hv
  obtain ⟨w,vw,dw⟩ := predecessor A.conn.1 y v (A.opposite hv)
  have dx := A.toPoles.turn.opposite dw
  obtain ⟨t,vt,tu,tw,ht⟩ := A.third vu vw (at_depth du dx (by decide))
  have dt := A.toTree.other (k:=3) (v:=x) (by decide) (by decide) vu vt tu.symm
    (by rw [du]; decide) (by rw [dist_comm,hv])
  have dt' := A.toTree.other (k:=3) (v:=y) (by decide) (by decide) vw vt tw.symm
    dw.le (by rw [dist_comm,A.opposite hv]; decide)
  obtain ⟨i,hi⟩ := A.all t (dt.antisymm' (A.outer t (Nat.le_of_succ_le dt')))
    (dt'.antisymm' (A.toPoles.turn.outer t (Nat.le_of_succ_le dt)))
  refine ⟨i,by dsimp; rwa [hi],?_⟩
  intro j hj
  apply A.inj
  rw [hi]
  exact ht _ hj (at_depth (A.left j) du (by decide)) (at_depth (A.right j) dw (by decide))

lemma injL : Function.Injective A.l := by
  intro i j hij
  exact (A.leaf _ (A.dl i)).unique (A.sl i).symm (by rw [hij]; exact (A.sl j).symm)

lemma ontoL (v : (Fin 56)) (hv : G.dist x v = 3) : ∃ i, A.l i = v := by
  obtain ⟨i,hi,_⟩ := A.leaf v hv
  exact ⟨i,A.unique (A.left i) (A.sl i) hi.symm (A.dl i) hv⟩

lemma sibling (i : Z) :
    ∃ j, i ≠ j ∧ A.p i = A.p j ∧ A.a i = A.a j := by
  have ne := at_depth (A.dl i) (A.da i) (by decide)
  obtain ⟨v,ev,hl,ha,_⟩ := A.third (A.lp i).symm (A.pa i) ne
  have h₁ := A.toTree.other (k:=2) (v:=x) (by decide) (by decide) (A.pa i) ev ha.symm
    (by rw [A.da]; decide) (by rw [dist_comm,A.dp])
  have h₂ := (adjacent_levels A.conn.1 x ev).1
  rw [A.dp] at h₂
  obtain ⟨j,hj⟩ := A.ontoL v (h₂.antisymm h₁)
  subst v
  have hp : A.p i = A.p j := A.direction (A.l j) (k:=2) (v:=x)
    (by decide) (by decide) ev.symm (A.lp j) (A.dp i).le (A.dp j).le
    (by rw [dist_comm,A.dl]; decide)
  have he := A.pa j
  rw [← hp] at he
  exact ⟨j,fun eq => hl (congrArg A.l eq.symm),hp,A.direction (A.p i)
    (k:=1) (v:=x) (by decide) (by decide) (A.pa i) he (A.da i).le (A.da j).le
      (by rw [dist_comm,A.dp]; decide)⟩

end Side

/-- Two ports of the same middle edge. -/
def Same (t : Z → Z) (i j : Z) : Prop := j = i ∨ j = t i

structure Matching (t : Z → Z) : Prop where
  swap : ∀ i, t (t i) = i
  diff : ∀ i, i ≠ t i

lemma Matching.sym {t : Z → Z} (m : Matching t) {i j : Z} (e : Same t i j) : Same t j i := by
  rcases e with rfl|rfl
  · exact .inl rfl
  · exact .inr (m.swap _).symm

lemma Matching.trans {t : Z → Z} (m : Matching t) {i j k : Z}
    (a : Same t i j) (b : Same t j k) : Same t i k := by
  rcases a with rfl|rfl
  · exact b
  rcases b with rfl|rfl
  · exact .inr rfl
  · exact .inl (m.swap _)

namespace Side
variable (A : Side G x y s) (B : Side G y x s)
include A

lemma zl (i j : Z) : s i ≠ A.l j := at_depth (A.left i) (A.dl j) (by decide)

lemma zp (i j : Z) : s i ≠ A.p j := at_depth (A.left i) (A.dp j) (by decide)

lemma three (i j : Z) (e : A.a i = A.a j) : G.dist (A.p i) (A.l j) ≤ 3 :=
  A.via (dist_eq_one_iff_adj.mpr (A.pa i)).le (by rw [e]; exact (A.pa j).symm) (A.lp j).symm

lemma next (i j : Z) (z : G.Adj (s i) (s j)) : A.a i ≠ A.a j := by
  intro e
  have d := A.d4 (A.lp i).symm (A.sl i).symm z (A.sl j)
    (A.zp _ _).symm (A.zl _ _).symm (A.zl _ _)
  exact (A.three i j e).not_gt d

lemma middle (B : Side G y x s) :
    ∃ t : Z → Z, Matching t ∧ ∀ i, G.Adj (s i) (s (t i)) := by
  have one (i : Z) : ∃! j, G.Adj (s i) (s j) := by
    have ne := at_depth (A.dl i) (B.other i) (by decide)
    obtain ⟨w,hw,wa,wb,hu⟩ := A.third (A.sl i) (B.sl i) ne
    have a : 4 ≤ G.dist x w := A.toTree.other (v:=x) (k:=3) (by decide) (by decide)
      (A.sl i) hw wa.symm (A.dl i).le (by rw [dist_comm,A.left]; decide)
    have b : 4 ≤ G.dist y w := B.toTree.other (v:=y) (k:=3) (by decide) (by decide)
      (B.sl i) hw wb.symm (B.dl i).le (by rw [dist_comm,B.left]; decide)
    obtain ⟨j,hj⟩ := A.all w (a.antisymm' (A.outer w (Nat.le_of_succ_le b)))
      (b.antisymm' (B.outer w (Nat.le_of_succ_le a)))
    refine ⟨j,by dsimp; rwa [hj],?_⟩
    intro k hk
    apply A.inj
    rw [hj]
    exact hu _ hk (A.zl k i) (B.zl k i)
  choose t ht using fun i => (one i).exists
  exact ⟨t,⟨fun i => (one (t i)).unique (ht _) (ht i).symm,
    fun i h => (ht i).ne (congrArg s h)⟩,ht⟩

lemma bridge [Fintype Z] (B : Side G y x s) :
    ∃ p : Equiv.Perm Z, ∀ i, G.Adj (A.l i) (B.l (p i)) := by
  have one (i : Z) : ∃ j, G.Adj (A.l i) (B.l j) := by
    obtain ⟨v,hv,d⟩ := predecessor A.conn.1 y (A.l i) (A.other i)
    obtain ⟨j,e⟩ := B.ontoL v d
    exact ⟨j,by rwa [e]⟩
  choose p hp using one
  have hi : Function.Injective p := by
    intro i j he
    apply A.injL
    exact A.unique (B.other (p i)) (hp i).symm (by rw [he]; exact (hp j).symm) (A.dl i) (A.dl j)
  exact ⟨Equiv.ofBijective p hi.bijective_of_finite,hp⟩

omit A in
lemma near {t : Z → Z} (ht : ∀ i, G.Adj (s i) (s (t i))) {i j : Z} (h : Same t i j) :
    G.dist (s i) (s j) ≤ 1 := by
  rcases h with rfl|rfl
  · simp
  · exact (dist_eq_one_iff_adj.mpr (ht i)).le

include B

lemma ll (i j : Z) : A.l i ≠ B.l j := at_depth (A.dl i) (B.other j) (by decide)

lemma pl (i j : Z) : A.p i ≠ B.l j := at_depth (A.dp i) (B.other j) (by decide)

lemma across {i j : Z} (e : G.Adj (A.l i) (B.l j)) : A.a i ≠ A.a j := by
  intro t
  have d := A.d4 (A.lp i).symm e (B.sl j).symm (A.sl j)
    (A.pl B _ _) (A.zl _ _).symm (B.ll A _ _)
  exact (A.three i j t).not_gt d

lemma across' {i j k : Z} (e : G.Adj (A.l i) (B.l j)) (z : G.Adj (s j) (s k)) :
    A.a i ≠ A.a k := by
  intro t
  have d := A.d5 (A.lp i).symm e (B.sl j).symm z (A.sl k)
    (A.pl B _ _) (A.zl _ _).symm (B.zl _ _).symm (A.zl _ _)
  exact (A.three i k t).not_gt d

lemma directed {t : Z → Z} (ht : ∀ i, G.Adj (s i) (s (t i)))
    {i j k l : Z} (e : G.Adj (A.l i) (B.l j)) (f : G.Adj (A.l k) (B.l l))
    (m : Same t j k) : ¬ Same t i l := by
  intro n
  have d : 4 ≤ G.dist (s i) (A.l k) := by
    rcases m with rfl|rfl
    · exact A.d4 (A.sl i) e (B.sl k).symm (A.sl k) (B.zl _ _) (A.zl _ _).symm (B.ll A _ _)
    · exact A.d5 (A.sl i) e (B.sl j).symm (ht j) (A.sl (t j)) (B.zl _ _)
        (A.zl _ _).symm (B.zl _ _).symm (A.zl _ _)
  exact (A.via (near ht n) (B.sl l) f.symm).not_gt d

lemma separated {t : Z → Z} (ht : ∀ i, G.Adj (s i) (s (t i)))
    {i j k l : Z} (e : G.Adj (A.l i) (B.l j)) (f : G.Adj (A.l k) (B.l l))
    (ik : i ≠ k) (p : A.p i = A.p k) :
    B.a j ≠ B.a l ∧ ¬ Same t j l := by
  have pk : G.Adj (A.p i) (A.l k) := by rw [p]; exact (A.lp k).symm
  have n : A.l i ≠ A.l k := fun eq => ik (A.injL eq)
  constructor
  · intro h
    have d := B.d5 (B.lp j).symm e.symm (A.lp i) pk f
      (B.pl A _ _) (A.pl B _ _).symm n (A.pl B _ _)
    exact (B.three j l h).not_gt d
  intro h
  have d := A.d4 (A.lp i) pk f (B.sl l).symm n (A.pl B _ _) (A.zl _ _).symm
  rw [dist_comm] at d
  have back : G.dist (s l) (s j) ≤ 1 := by rw [dist_comm]; exact near ht h
  exact (A.via back (B.sl j) e.symm).not_gt d

/-- At the two sibling leaves of a cross edge, the middle vertices
cannot be the same or matched to one another. -/
lemma forbid {t : Z → Z} (ht : ∀ i, G.Adj (s i) (s (t i)))
    {i j k l : Z} (e : G.Adj (A.l i) (B.l j))
    (ik : i ≠ k) (a : A.p i = A.p k) (b : B.p j = B.p l) :
    ¬ Same t k l := by
  intro h
  have pk : G.Adj (A.l k) (A.p i) := by rw [a]; exact A.lp k
  have n : A.l k ≠ A.l i := fun eq => ik (A.injL eq.symm)
  have d := A.d5 (A.sl k) pk (A.lp i).symm e (B.lp j) (A.zp _ _) n
    (A.pl B _ _) (B.pl A _ _).symm
  rw [b] at d
  exact (A.via (near ht h) (B.sl l) (B.lp l)).not_gt d

end Side

section
variable {t : Z → Z} {p : Equiv.Perm Z}

def Arc (t : Z → Z) (p : Equiv.Perm Z) (i j : Z) : Prop :=
  ∃ u, Same t i u ∧ Same t (p u) j

lemma Arc.back {i j : Z} (h : Arc t p i j) (m : Matching t) : Arc t p.symm j i := by
  obtain ⟨u,a,b⟩ := h
  exact ⟨p u,m.sym b,by rw [Equiv.symm_apply_apply]; exact m.sym a⟩

lemma Arc.flip {i j : Z} (h : Arc t p.symm i j) (m : Matching t) : Arc t p j i := by
  simpa using h.back m

/-- Color a middle edge by the one omitted branch of a pole.
The two outgoing arrows reach the other two colors. -/
structure Paint (t : Z → Z) (p : Equiv.Perm Z) where
  shade : Z → (Fin 56)
  mat : Matching t
  same : ∀ i, shade (t i) = shade i
  step : ∀ i, shade i ≠ shade (p i)
  fork : ∀ i, shade (p i) ≠ shade (p (t i))
  tri : ∀ i j, shade j ≠ shade i → shade j ≠ shade (p i) → shade j = shade (p (t i))

namespace Paint
variable (U : Paint t p)
include U

lemma constant {i j : Z} (h : Same t i j) : U.shade i = U.shade j := by
  rcases h with rfl|rfl
  · rfl
  · exact (U.same _).symm

lemma distinct {i j : Z} (h : Arc t p i j) : U.shade i ≠ U.shade j := by
  obtain ⟨w,a,b⟩ := h
  rw [U.constant a,← U.constant b]
  exact U.step _

lemma inj {i j : Z} (h : Same t i j) (e : U.shade (p i) = U.shade (p j)) :
    i = j := by
  rcases h with rfl|rfl
  · rfl
  · exact (U.fork i e).elim

lemma group_disj {i j : Z} (h : U.shade i ≠ U.shade j) :
    Disjoint ({i,t i} : Finset Z) {j,t j} := by
  apply Finset.disjoint_left.mpr
  intro k a b
  simp only [mem_insert,mem_singleton] at a b
  exact h ((U.constant (show Same t i k from a)).trans (U.constant (show Same t j k from b)).symm)

lemma two (i : Z) : #({i, t i} : Finset Z) = 2 := by
  rw [card_insert_of_notMem (by simpa using U.mat.diff i),card_singleton]

variable [Fintype Z]

lemma fan (i : Z) : #{j | Arc t p i j} = 4 := by
  have e : (univ.filter fun j => Arc t p i j) =
      ({p i,t (p i)} : Finset Z) ∪ {p (t i), t (p (t i))} := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨u,hu,hw⟩
      rcases hu with rfl|rfl
      · exact Or.inl hw
      · exact Or.inr hw
    · rintro (a|b)
      · exact ⟨i,.inl rfl,a⟩
      · exact ⟨t i,.inr rfl,b⟩
  rw [e,card_union_of_disjoint (U.group_disj (U.fork i)),U.two,U.two]

/-- Each matched pair sees four other pairs. Counting colors forces
the sixth pair to be exactly the other pair of its own color. -/
lemma classify (V' : Paint t p.symm) (card : Fintype.card Z = 12)
    (anti : ∀ i j, Arc t p i j → ¬ Arc t p j i) :
    (∀ i, #{j | U.shade i = U.shade j} = 4) ∧
    (∀ i j, U.shade i ≠ U.shade j → Arc t p i j ∨ Arc t p j i) := by
  let N (i : Z) := (univ.filter fun j => Arc t p i j) ∪
      (univ.filter fun j => Arc t p.symm i j)
  let C (i : Z) := univ.filter fun j => U.shade i = U.shade j
  have mem (i j : Z) : j ∈ N i ↔ Arc t p i j ∨ Arc t p j i := by
    simp only [N,mem_union,mem_filter,mem_univ,true_and]
    exact or_congr Iff.rfl ⟨fun a => a.flip U.mat,fun a => a.back U.mat⟩
  have size (i : Z) : #(N i) = 8 := by
    have d : Disjoint (univ.filter fun j => Arc t p i j)
        (univ.filter fun j => Arc t p.symm i j) := by
      apply Finset.disjoint_left.mpr
      intro j a b
      exact anti i j (mem_filter.mp a).2 ((mem_filter.mp b).2.flip U.mat)
    unfold N
    rw [card_union_of_disjoint d,U.fan,V'.fan]
  have split (i : Z) : Disjoint (C i) (N i) := by
    apply Finset.disjoint_left.mpr
    intro j a b
    have e := (mem_filter.mp a).2
    rcases (mem i j).mp b with c|c
    · exact U.distinct c e
    · exact U.distinct c e.symm
  have bound (i : Z) : #(C i) ≤ 4 := by
    have h := card_le_univ (C i ∪ N i)
    rw [card_union_of_disjoint (split i),size,card] at h
    omega
  have exactSize (i : Z) : #(C i) = 4 := by
    have sub : univ ⊆ C i ∪ C (p i) ∪ C (p (t i)) := by
      intro j _
      simp only [C,mem_union,mem_filter,mem_univ,true_and]
      by_cases a : U.shade j = U.shade i
      · exact .inl (.inl a.symm)
      by_cases b : U.shade j = U.shade (p i)
      · exact .inl (.inr b.symm)
      exact .inr (U.tri i j a b).symm
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_univ,card] at h
    have s := card_union_le (C i) (C (p i))
    have h₁ := bound i
    have h₂ := bound (p i)
    have h₃ := bound (p (t i))
    omega
  refine ⟨exactSize,?_⟩
  intro i j h
  have eq : C i ∪ N i = univ := by
    apply eq_univ_of_card
    rw [card_union_of_disjoint (split i),size,exactSize,card]
  have hj : j ∈ C i ∪ N i := by rw [eq]; exact mem_univ _
  exact (mem i j).mp ((mem_union.mp hj).resolve_left (fun a => h (mem_filter.mp a).2))

lemma last {i j k : Z} (four : ∀ z, #{w | U.shade z = U.shade w} = 4)
    (a : U.shade i = U.shade j) (b : U.shade i = U.shade k) (c : ¬ Same t i j)
    (d : ¬ Same t i k) : Same t j k := by
  have dis : Disjoint ({i,t i} : Finset Z) {j,t j} := by
    apply Finset.disjoint_left.mpr
    intro u h₁ h₂
    simp only [mem_insert,mem_singleton] at h₁ h₂
    exact c (U.mat.trans h₁ (U.mat.sym h₂))
  have sub : ({i,t i} : Finset Z) ∪ {j,t j} ⊆ (univ.filter fun z => U.shade i = U.shade z) := by
    intro z hz
    simp only [mem_union,mem_insert,mem_singleton] at hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hz with h|h
    · exact U.constant h
    · exact a.trans (U.constant h)
  have eq := eq_of_subset_of_card_le sub (by rw [four,card_union_of_disjoint dis,U.two,U.two])
  have hk := eq.symm ▸ (mem_filter.mpr ⟨mem_univ k,b⟩ :
    k ∈ (univ.filter fun z => U.shade i = U.shade z))
  simp only [mem_union,mem_insert,mem_singleton] at hk
  exact hk.resolve_left d

end Paint

variable [Fintype Z]

/-- A-siblings and B-siblings of one arrow necessarily lead to the
same matched pair somewhere in the configuration. -/
lemma clash (U : Paint t p) (W : Paint t p.symm) (card : Fintype.card Z = 12)
    (anti : ∀ i j, Arc t p i j → ¬ Arc t p j i)
    (a b : Z → Z)
    (ha : ∀ i, U.shade (p i) = U.shade (p (a i)) ∧ W.shade i ≠ W.shade (a i) ∧
      ¬ Same t (p i) (p (a i)))
    (hb : ∀ i, W.shade i = W.shade (p.symm (b i)) ∧ U.shade (p i) ≠ U.shade (b i) ∧
      ¬ Same t i (p.symm (b i)))
    (avoid : ∀ i, ¬ Same t (a i) (b i)) : False := by
  obtain ⟨four,reach⟩ := U.classify W card anti
  have anti' (i j : Z) (h : Arc t p.symm i j) (h' : Arc t p.symm j i) : False :=
    anti j i (h.flip U.mat) (h'.flip U.mat)
  have reach' := (W.classify U card anti').2
  have agree (i j : Z) : U.shade i = U.shade j ↔ W.shade i = W.shade j := by
    constructor
    · intro e
      by_contra d
      rcases reach' i j d with h|h
      · exact U.distinct (h.flip U.mat) e.symm
      · exact U.distinct (h.flip U.mat) e
    · intro e
      by_contra d
      rcases reach i j d with h|h
      · exact W.distinct (h.back W.mat) e.symm
      · exact W.distinct (h.back W.mat) e
  have incoming {i j : Z} (h : Same t (p i) (p j)) (e : U.shade i = U.shade j) : i = j := by
    have d := (agree i j).mp e
    have e' : W.shade (p.symm (p i)) = W.shade (p.symm (p j)) := by simpa using d
    exact p.injective (W.inj h e')
  have impossible (i : Z) (edge : Arc t p (p (a (t i))) (p (a i))) : False := by
    obtain ⟨a₁,a₂,_⟩ := ha i
    obtain ⟨b₁,b₂,b₃⟩ := hb i
    have e₁ := (agree i _).mpr b₁
    have ca : U.shade (a i) = U.shade (p (t i)) := by
      apply U.tri
      · exact fun h => a₂ ((agree i _).mp h.symm)
      · rw [a₁]
        exact U.step _
    have cb : U.shade (b i) = U.shade (p (t i)) := by
      apply U.tri
      · rw [e₁]
        simpa using (U.step (p.symm (b i))).symm
      · exact b₂.symm
    have notsame : ¬ Same t (p (t i)) (b i) := by
      intro h
      have eq : t i = p.symm (b i) :=
        incoming (by rw [Equiv.apply_symm_apply]; exact h) ((U.same i).trans e₁)
      exact b₃ (.inr eq.symm)
    have hinge := U.last (i := p (t i)) (j := p (a (t i))) (k := b i) four
      (ha (t i)).1 cb.symm (ha (t i)).2.2 notsame
    obtain ⟨w,hw,head⟩ := edge
    have src : U.shade w = U.shade (a i) :=
      (U.constant hw).symm.trans ((ha (t i)).1.symm.trans ca.symm)
    have eq := incoming head src
    subst w
    exact avoid i (U.mat.trans (U.mat.sym hw) hinge)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card Z by omega)
  have diff : U.shade (p (a (t i))) ≠ U.shade (p (a i)) := by
    rw [← (ha i).1,← (ha (t i)).1]
    exact (U.fork i).symm
  rcases reach _ _ diff with h|h
  · exact impossible i h
  · exact impossible (t i) (by rw [U.mat.swap]; exact h)


end

namespace Side
variable (A : Side G x y s) (B : Side G y x s)
include A

lemma threeColors (i j k w : Z) (ij : A.a i ≠ A.a j) (ik : A.a i ≠ A.a k)
    (jk : A.a j ≠ A.a k) (wi : A.a w ≠ A.a i) (wj : A.a w ≠ A.a j) :
    A.a w = A.a k := by
  obtain ⟨_,_,_,_,f⟩ := A.third (A.ax i).symm (A.ax j).symm ij
  exact (f _ (A.ax w).symm wi wj).trans (f _ (A.ax k).symm ik.symm jk.symm).symm

include B
/-- The color of the group containing i is the branch reaching i along
an incoming arrow. It is neither branch used by an outgoing arrow. -/
noncomputable def paint {t : Z → Z} (m : Matching t)
    (ht : ∀ i, G.Adj (s i) (s (t i))) (p : Equiv.Perm Z)
    (e : ∀ i, G.Adj (A.l i) (B.l (p i))) : Paint t p := by
  have back (i : Z) : G.Adj (A.l (p.symm i)) (B.l i) := by simpa using e (p.symm i)
  have distinct (i : Z) : A.a i ≠ A.a (t i) := A.next _ _ (ht i)
  have first (i : Z) : A.a (p.symm i) ≠ A.a i := A.across B (back i)
  have second (i : Z) : A.a (p.symm i) ≠ A.a (t i) := A.across' B (back i) (ht i)
  refine ⟨fun i => A.a (p.symm i), m, ?_, ?_, ?_, ?_⟩
  · intro i
    exact A.threeColors i (t i) (p.symm i) (p.symm (t i)) (distinct i) (first i).symm
      (second i).symm (by simpa only [m.swap] using second (t i)) (first (t i))
  · intro i
    simpa only [Equiv.symm_apply_apply] using first i
  · intro i
    simpa only [Equiv.symm_apply_apply] using distinct i
  · intro i j
    simp only [Equiv.symm_apply_apply]
    exact A.threeColors (p.symm i) i (t i) (p.symm j) (first i) (second i) (distinct i)

lemma finish [Fintype Z] (card : Fintype.card Z = 12) : False := by
  obtain ⟨t,m,ht⟩ := A.middle B
  obtain ⟨p,e⟩ := A.bridge B
  have f (i : Z) : G.Adj (B.l i) (A.l (p.symm i)) := by simpa using (e (p.symm i)).symm
  let U := A.paint B m ht p e
  let W := B.paint A m ht p.symm f
  choose a ha using A.sibling
  choose b hb using B.sibling
  refine clash U W card ?_ a (fun i => b (p i)) ?_ ?_ ?_
  · rintro _ _ ⟨i,hi,hi'⟩ ⟨j,hj,hj'⟩
    exact A.directed B ht (e i) (e j) (m.trans hi' hj) (m.sym (m.trans hj' hi))
  · intro i
    have ⟨h₁,h₂,h₃⟩ := ha i
    have sep := A.separated B ht (e i) (e (a i)) h₁ h₂
    change A.a (p.symm (p i)) = A.a (p.symm (p (a i))) ∧
      B.a (p i) ≠ B.a (p (a i)) ∧ _
    simpa only [Equiv.symm_apply_apply] using And.intro h₃ sep
  · intro i
    have ⟨h₁,h₂,h₃⟩ := hb (p i)
    have sep := B.separated A ht (f (p i)) (f (b (p i))) h₁ h₂
    change B.a (p i) = B.a (p (p.symm (b (p i)))) ∧
      A.a (p.symm (p i)) ≠ A.a (p.symm (b (p i))) ∧ ¬ Same t i (p.symm (b (p i)))
    simpa only [Equiv.symm_apply_apply,Equiv.apply_symm_apply] using And.intro h₃ sep
  · intro i
    exact A.forbid B ht (e i) (ha i).1 (ha i).2.1 (hb (p i)).2.1

end Side
end TwoPoles

variable {G : SimpleGraph (Fin 56)}

/-- If every radius-four ball attains the cubic Moore bound, two poles
at distance at least seven are impossible at order 56. -/
theorem no56 (h : ConnCubic G) (full : ∀ x, 46 ≤ #{y | G.dist x y ≤ 4})
    (x y : (Fin 56)) (hxy : 7 ≤ G.dist x y) : False := by
  have P : TwoPoles.Poles G x y := ⟨⟨h,full⟩,hxy⟩
  obtain ⟨Z,inst,s,card,F⟩ := P.frame
  obtain ⟨A⟩ := F.side
  obtain ⟨B⟩ := F.turn.side
  exact A.finish B card

end CubicDirect

theorem OMA.solution : OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2.H2 := by
  intro G hg full x y hxy
  exact CubicDirect.no56 hg full x y hxy
