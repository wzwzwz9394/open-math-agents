import OMAReductions.R_Erdos64_erdos_64_R1_H1_R5_H2_R1
import Mathlib
-- Credit: @ThatServerGuy

/-!
A binary incidence map either gives a nonempty set with at most one odd
neighbour count, or it gives three colours separating every neighbour
triple. In the first case, projecting along pairs produces a cubic graph
up to a single missing incidence. In the second case, projecting onto the
two smallest colours gives a new saturated side of strictly smaller size.
All projections lift cycles with doubled length.
-/

/- Cycle lifting by two-edge paths. -/
open SimpleGraph

namespace Erdos64.CycleLift

variable {A B : Type*} {P : SimpleGraph A} {G : SimpleGraph B}

/-- A route for each orientation of a projected edge. Interiors avoid all
branch vertices and routes for different unordered edges have disjoint interiors.
The two orientations may use a path and its reverse. -/
structure Expansion (P : SimpleGraph A) (G : SimpleGraph B) where
  vertex : A ↪ B
  route : ∀ {u v : A}, P.Adj u v → G.Walk (vertex u) (vertex v)
  simple : ∀ {u v : A} (e : P.Adj u v), (route e).IsPath
  outside : ∀ {u v : A} (e : P.Adj u v) {x : A},
    vertex x ∈ (route e).support → x = u ∨ x = v
  separate : ∀ {u v i j : A} (e : P.Adj u v) (d : P.Adj i j) {z : B},
    z ∉ Set.range vertex → z ∈ (route e).support → z ∈ (route d).support →
    s(u, v) = s(i, j)

namespace Expansion

variable (S : Expansion P G)

/-- Replace each step of a projected walk with its route. -/
def lift {u v : A} : P.Walk u v → G.Walk (S.vertex u) (S.vertex v)
  | .nil => .nil
  | .cons e p => (S.route e).append (lift p)

theorem length_lift {r : ℕ}
    (hr : ∀ {u v : A} (e : P.Adj u v), (S.route e).length = r)
    {u v : A} (p : P.Walk u v) : (S.lift p).length = p.length * r := by
  induction p with
  | nil => simp [lift]
  | cons e p ih => simp only [lift, Walk.length_append, hr e, ih, Walk.length_cons,
      Nat.add_mul, one_mul, add_comm]

/-- A visit after the initial vertex comes from a step of the original walk.
The terminal vertex of that step is visited after the original initial vertex. -/
theorem visit {u v : A} (p : P.Walk u v) {z : B}
    (hz : z ∈ (S.lift p).support.tail) :
    ∃ (i j : A) (d : P.Adj i j),
      s(i, j) ∈ p.edges ∧ j ∈ p.support.tail ∧ z ∈ (S.route d).support.tail := by
  induction p with
  | nil => simp [lift] at hz
  | @cons u v w e p ih =>
    rw [lift, Walk.mem_tail_support_append_iff] at hz
    rcases hz with hz | hz
    · exact ⟨u, v, e, by simp, by simp, hz⟩
    · obtain ⟨i, j, d, hd, hj, hz⟩ := ih hz
      exact ⟨i, j, d, by simp [hd], by
        rw [Walk.support_cons, List.tail_cons]
        exact (p.mem_support_iff).mpr (.inr hj), hz⟩

/-- The only branch vertex after the start of a route is its end. -/
theorem terminal {u v x : A} (e : P.Adj u v)
    (hx : S.vertex x ∈ (S.route e).support.tail) : x = v := by
  rcases S.outside e (((S.route e).mem_support_iff).mpr (.inr hx)) with h | h
  · subst x
    have hn := (S.simple e).support_nodup
    rw [← Walk.cons_tail_support, List.nodup_cons] at hn
    exact (hn.1 hx).elim
  · exact h

/-- Repetition of a branch vertex would repeat a terminal vertex of the
projected walk. Repetition of an interior vertex would repeat an edge. -/
theorem nodup_lift {u v : A} (p : P.Walk u v)
    (he : p.edges.Nodup) (hv : p.support.tail.Nodup) :
    (S.lift p).support.tail.Nodup := by
  induction p with
  | nil => simp [lift]
  | @cons u v w e p ih =>
    rw [Walk.edges_cons, List.nodup_cons] at he
    rw [Walk.support_cons, List.tail_cons, ← Walk.cons_tail_support p, List.nodup_cons] at hv
    rw [lift, Walk.tail_support_append, List.nodup_append']
    refine ⟨(S.simple e).support_nodup.tail, ih he.2 hv.2, ?_⟩
    intro z hz hz'
    obtain ⟨i, j, d, hd, hj, hz'⟩ := S.visit p hz'
    by_cases h : z ∈ Set.range S.vertex
    · obtain ⟨x, rfl⟩ := h
      have hjv : j = v := (S.terminal d hz').symm.trans (S.terminal e hz)
      exact hv.1 (hjv ▸ hj)
    · have hed := S.separate e d h
        ((S.route e).mem_support_iff.mpr (.inr hz))
        ((S.route d).mem_support_iff.mpr (.inr hz'))
      exact he.1 (hed.symm ▸ hd)

/-- A simple cycle lifts to a simple cycle. This also works when route
lengths differ, provided the lifted walk has length at least three. -/
theorem isCycle_lift_of_length {u : A} {p : P.Walk u u} (hp : p.IsCycle)
    (hl : 3 ≤ (S.lift p).length) : (S.lift p).IsCycle := by
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_, hl⟩
  have h : ¬ (S.lift p).Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  rw [Walk.support_tail_of_not_nil _ h]
  exact S.nodup_lift p hp.edges_nodup hp.support_nodup

theorem length_le {u v : A} (p : P.Walk u v) :
    p.length ≤ (S.lift p).length := by
  induction p with
  | nil => simp [lift]
  | @cons u v w e p ih =>
    have h : 0 < (S.route e).length :=
      Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne (S.vertex.injective.ne e.ne))
    rw [lift, Walk.length_append, Walk.length_cons]
    omega

/-- Any subdivision of the indicated kind preserves simple cycles. -/
theorem isCycle_lift {u : A} {p : P.Walk u u} (hp : p.IsCycle) :
    (S.lift p).IsCycle :=
  S.isCycle_lift_of_length hp (hp.three_le_length.trans (S.length_le p))

end Expansion

/-- The cycle conclusion in Erdős problem 64, with the same exponent bound. -/
def HasPowCycle (G : SimpleGraph B) : Prop :=
  ∃ (k : ℕ) (v : B) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Routes of length 2 or 4 correspond to a shift of 1 or 2 in the exponent. -/
theorem Expansion.lift_pow (S : Expansion P G) {a : ℕ}
    (hr : ∀ {u v : A} (e : P.Adj u v), (S.route e).length = 2 ^ a)
    (h : HasPowCycle P) : HasPowCycle G := by
  obtain ⟨k, v, p, hk, hp, hl⟩ := h
  refine ⟨k + a, S.vertex v, S.lift p, by omega, S.isCycle_lift hp, ?_⟩
  rw [S.length_lift hr, hl, pow_add]


end Erdos64.CycleLift

open SimpleGraph Finset Erdos64.CycleLift
open scoped Classical
namespace Branch64
variable {W : Type} {G : SimpleGraph W}

/-- A pair of distinct vertices has at most one common neighbour. -/
theorem square (h : ¬ HasPowCycle G) {a b x y : W}
    (ne : x ≠ y) (p : G.Adj x a) (q : G.Adj y a) (r : G.Adj x b) (s : G.Adj y b) : a=b := by
  by_contra z
  apply h
  refine ⟨2,x,.cons p (.cons q.symm (.cons s (.cons r.symm .nil))), by decide, ?_,rfl⟩
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_,by simp⟩
  rw [Walk.support_tail_of_not_nil _ (by simp)]
  simp [ p.ne.symm, q.ne.symm, r.ne.symm, s.ne, z, ne.symm]

theorem pair_eq [DecidableEq W] {E : Finset W} {x y : W} (h : E.card = 2)
    (hx : x ∈ E) (hy : y ∈ E) (ne : x ≠ y) : E = {x,y} := by
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hx (singleton_subset_iff.mpr hy)
  · simp [h, ne]

theorem project [Fintype W] (h : ¬ HasPowCycle G) (S C : Finset W) (N : W → Finset W)
    (away : ∀ c ∈ C, c ∉ S) (pair : ∀ c ∈ C, (N c).card = 2)
    (ends : ∀ c ∈ C, N c ⊆ S) (uses : ∀ c ∈ C, ∀ x ∈ N c, G.Adj x c) :
    ∃ K : SimpleGraph S, ∃ _ : DecidableRel K.Adj,
      ¬ HasPowCycle K ∧
      (∀ x : S, K.degree x = (C.filter fun c => x.val ∈ N c).card) ∧
      ∀ x y : S, K.Adj x y → ∃ c ∈ C, x.val ∈ N c ∧ y.val ∈ N c := by
  let K : SimpleGraph S :=
    { Adj := fun x y => x ≠ y ∧ ∃ c ∈ C, x.val ∈ N c ∧ y.val ∈ N c
      symm := by constructor; rintro x y ⟨ne,c,hc,hx,hy⟩; exact ⟨ne.symm,c,hc,hy,hx⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have witness (x y : S) (e : K.Adj x y) : ∃ c ∈ C, x.val ∈ N c ∧ y.val ∈ N c := e.2
  choose f hf using witness
  have hpair (x y : S) (e : K.Adj x y) : N (f x y e) = {x.val,y.val} :=
    pair_eq (pair _ (hf x y e).1) (hf x y e).2.1 (hf x y e).2.2
      (fun h => e.ne (Subtype.ext h))
  have left (x y : S) (e : K.Adj x y) : G.Adj x.val (f x y e) :=
    uses _ (hf x y e).1 _ (hf x y e).2.1
  have right (x y : S) (e : K.Adj x y) : G.Adj y.val (f x y e) :=
    uses _ (hf x y e).1 _ (hf x y e).2.2
  let _ : DecidableRel K.Adj := Classical.decRel _
  refine ⟨K,inferInstance,?_,?_,fun _ _ e => e.2⟩
  · let lift : Expansion K G :=
      { vertex := Function.Embedding.subtype (· ∈ S)
        route := fun {x y} e => .cons (left x y e) (.cons (right x y e).symm .nil)
        simple := by
          intro x y e
          apply Walk.IsPath.mk'
          have ne : x.val ≠ y.val := fun h => e.ne (Subtype.ext h)
          simp [(left x y e).ne, (right x y e).ne.symm, ne]
        outside := by
          intro x y e z hz
          have ne : z.val ≠ f x y e := fun he => away _ (hf x y e).1 (he ▸ z.property)
          simpa [ne, Subtype.val_inj] using hz
        separate := by
          intro x y i j e d z hz hu hv
          have out (x : S) : z ≠ x.val := fun he => hz ⟨x,he.symm⟩
          have u : z = f x y e := by simpa [out] using hu
          have v : z = f i j d := by simpa [out] using hv
          have eq := (hpair x y e).symm.trans ((congrArg N (u.symm.trans v)).trans (hpair i j d))
          have mx : x.val ∈ ({i.val,j.val} : Finset W) := by rw [← eq]; simp
          have my : y.val ∈ ({i.val,j.val} : Finset W) := by rw [← eq]; simp
          simp only [mem_insert,mem_singleton,Subtype.val_inj] at mx my
          exact Sym2.eq_iff.mpr (by have := e.ne; grind) }
    exact fun bad => h (lift.lift_pow (a := 1) (fun _ => rfl) bad)
  · intro x
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun y hy => f x y (K.mem_neighborFinset x y |>.mp hy))
    · intro y hy
      have e := (K.mem_neighborFinset x y).mp hy
      exact mem_filter.mpr ⟨(hf x y e).1,(hf x y e).2.1⟩
    · intro y hy z hz eq
      have e := (K.mem_neighborFinset x y).mp hy
      have d := (K.mem_neighborFinset x z).mp hz
      have mem : y.val ∈ N (f x z d) := by rw [← eq]; exact (hf x y e).2.2
      rw [hpair x z d] at mem
      simpa [Subtype.val_inj,e.ne.symm] using mem
    · intro c hc
      obtain ⟨hc,hx⟩ := mem_filter.mp hc
      obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < (N c).card by rw [pair c hc]; decide) x.val
      let z : S := ⟨y, ends c hc hy⟩
      have e : K.Adj x z := ⟨fun h => ne (congrArg Subtype.val h.symm), c,hc,hx,hy⟩
      exact ⟨z,(K.mem_neighborFinset x z).mpr e, square h
        (show x.val ≠ z.val from ne.symm) (left _ _ e) (right _ _ e)
        (uses c hc _ hx) (uses c hc _ hy)⟩

end Branch64

open SimpleGraph Finset Erdos64.CycleLift
open scoped Classical
namespace Branch64

def Found (n : ℕ) : Prop :=
  ∃ (m : ℕ) (K : SimpleGraph (Fin m)) (_ : DecidableRel K.Adj),
    m < n ∧ Nonempty (Fin m) ∧ (∀ v, K.degree v = 3) ∧ ¬ HasPowCycle K

theorem found {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {n : ℕ} (h : ¬ HasPowCycle G) (ne : Nonempty W)
    (hn : Fintype.card W < n) (hc : ∀ v, G.degree v = 3) : Found n := by
  let e := Fintype.equivFin W
  let K := G.map e
  let f : K ≃g G := (SimpleGraph.Iso.map e G).symm
  refine ⟨_,K,inferInstance,hn,ne.map e,fun v => (f.degree_eq v).symm.trans (hc _),?_⟩
  rintro ⟨k,v,p,hk,hp,len⟩
  exact h ⟨k,f v,p.map f.toHom,hk,hp.map f.injective,by simpa using len⟩

theorem duplicate {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {n : ℕ} (h : ¬ HasPowCycle G) (a : W) (hn : 2 * Fintype.card W < n)
    (hc : ∀ v, G.degree v = if v=a then 2 else 3) : Found n := by
  let P : SimpleGraph (W × Bool) :=
    { Adj := fun x y => x.2 = y.2 ∧ G.Adj x.1 y.1
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2.ne rfl⟩ }
  let D := P ⊔ SimpleGraph.edge (a,false) (a,true)
  have split (x y : W × Bool) :
      D.Adj x y ↔ P.Adj x y ∨ s(x,y) = s((a,false),(a,true)) := by
    simp [D,SimpleGraph.edge]
    grind
  have plain {x y} (p : P.Walk x y) : x.2 = y.2 := by
    induction p with
    | nil => rfl
    | cons e p ih => exact e.1.trans ih
  have sub {x y} (p : D.Walk x y) (none : s((a,false),(a,true)) ∉ p.edges) :
      ∀ e ∈ p.edges, e ∈ P.edgeSet := by
    rintro ⟨u,v⟩ he
    exact ((split _ _).mp (p.edges_subset_edgeSet he)).resolve_right
      (fun eq => none (eq ▸ he))
  have bridge : D.IsBridge s((a,false),(a,true)) := by
    apply isBridge_iff_forall_walk_mem_edges.mpr
    intro p
    by_contra none
    exact Bool.false_ne_true (plain (p.transfer P (sub p none)))
  have no : ¬ HasPowCycle D := by
    rintro ⟨k,x,p,hk,hp,len⟩
    have edge : s((a,false),(a,true)) ∈ D.edgeSet := (split _ _).mpr (.inr rfl)
    have subp := sub p ((isBridge_iff_forall_cycle_notMem edge).mp bridge p hp)
    let q := p.transfer P subp
    have hq : q.IsCycle := hp.transfer subp
    let f : P →g G := ⟨Prod.fst, fun e => e.2⟩
    have side {y : W × Bool} (hy : y ∈ q.support.tail) : x.2 = y.2 := by
      obtain ⟨i,rfl,_⟩ := Walk.mem_support_iff_exists_getVert.mp
        (q.mem_support_iff.mpr (.inr hy))
      exact plain (q.take i)
    have eq : (q.map f).length = 2^k := by simpa [q] using len
    apply h
    refine ⟨k,f x,q.map f,hk,?_,eq⟩
    have size : 3 ≤ (q.map f).length := by simpa using hq.three_le_length
    refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_,size⟩
    rw [Walk.support_tail_of_not_nil _ (Walk.not_nil_iff_lt_length.mpr (by omega)),
      Walk.support_map, ← List.map_tail]
    exact List.Nodup.map_on (fun _ hy _ hz e => Prod.ext e ((side hy).symm.trans (side hz)))
      hq.support_nodup
  let _ : DecidableRel D.Adj := Classical.decRel _
  apply found no ⟨(a,false)⟩ (by simpa [mul_comm] using hn)
  rintro ⟨v,i⟩
  let E : Finset (W × Bool) := (G.neighborFinset v).image (fun u => (u,i))
  have card : E.card = G.degree v := by
    unfold E
    rw [card_image_of_injective _ (by intro u w h;exact congrArg Prod.fst h),
      card_neighborFinset_eq_degree]
  have diff : (v,!i) ∉ E := by simp [E]
  have neighbors : D.neighborFinset (v,i) = if v=a then insert (v,!i) E else E := by
    ext ⟨w,j⟩
    rw [mem_neighborFinset, split]
    change (i = j ∧ G.Adj v w ∨ _) ↔ _
    cases i <;> cases j <;> by_cases ha : v=a <;> simp [E,ha]
  rw [← card_neighborFinset_eq_degree,neighbors]
  split
  · rw [card_insert_of_notMem diff,card,hc,if_pos ‹v=a›]
  · rw [card,hc,if_neg ‹¬v=a›]
end Branch64

open SimpleGraph Finset Erdos64.CycleLift
open scoped Classical
namespace Branch64
variable {W : Type} {B T : Finset W}

theorem incidence (B T : Finset W) (N : W → Finset W) (ends : ∀ y ∈ T, N y ⊆ B) :
    (∑ x ∈ B, (T.filter fun y => x ∈ N y).card) = ∑ y ∈ T, (N y).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_boole]
  simp [filter_mem_eq_inter, inter_eq_right.mpr (ends y hy)]

theorem deg_cases {S : Type} [Fintype S] {K : SimpleGraph S} [DecidableRel K.Adj]
    (h : ¬ HasPowCycle K) (hne : Nonempty S) {n : ℕ} (hn : 2 * Fintype.card S < n)
    (hd : ∀ x, K.degree x ≤ 3) (ht : 3*Fintype.card S ≤ (∑ x, K.degree x) + 1) :
    Found n := by
  have loss : ∑ x, (3-K.degree x) ≤ 1 := by
    have eq : (∑ x, (3-K.degree x)) + (∑ x, K.degree x) = Fintype.card S * 3 := by
      rw [← sum_add_distrib]
      simp [Nat.sub_add_cancel (hd _)]
    omega
  by_cases all : ∀ x, K.degree x = 3
  · exact found h hne (by omega) all
  push Not at all
  obtain ⟨a,ha⟩ := all
  have one := single_le_sum (f := fun x => 3-K.degree x) (fun _ _ => Nat.zero_le _) (mem_univ a)
  apply duplicate h a hn
  intro v
  split
  · subst v; have := hd a; omega
  · rename_i ne
    have sub := sum_le_sum_of_subset (f := fun x => 3 - K.degree x)
      (subset_univ ({v,a} : Finset S))
    rw [sum_pair ne] at sub
    have := hd v
    have := hd a
    omega

variable [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- At most one omitted incidence yields a cubic graph either directly
or by joining two copies at the unique deficient vertex. -/
theorem parityForces {n : ℕ} (h : ¬ HasPowCycle G) (dis : Disjoint B T)
    (size : B.card + T.card ≤ n)
    (full : ∀ x ∈ B, G.degree x = 3 ∧ G.neighborFinset x ⊆ T)
    (lim : ∀ y ∈ T, G.degree y ≤ 3)
    (S : Finset W) (hs : S ⊆ B) (hne : S.Nonempty)
    (sparse : ∑ y ∈ T, ((S.filter fun x => G.Adj x y).card % 2) ≤ 1) : Found n := by
  let R (y : W) := S.filter fun x => G.Adj x y
  have bound (y) (hy : y ∈ T) : (R y).card ≤ 3 := by
    apply le_trans _ (lim y hy)
    rw [← card_neighborFinset_eq_degree]
    exact card_le_card fun x hx => (G.mem_neighborFinset y x).mpr (mem_filter.mp hx).2.symm
  have sumR : ∑ y ∈ T, (R y).card = S.card * 3 := by
    rw [← incidence S T R (fun _ _ => filter_subset ..)]
    calc
      _ = ∑ _x ∈ S, 3 := by
        refine sum_congr rfl fun x hx => ?_
        have e : (T.filter fun y => x ∈ R y) = G.neighborFinset x := by
          ext y
          simp [R, hx]
          exact fun h => (full x (hs hx)).2 ((G.mem_neighborFinset x y).mpr h)
        rw [e,card_neighborFinset_eq_degree,(full x (hs hx)).1]
      _ = _ := by simp
  choose N sub count using fun y => exists_subset_card_eq
    (Nat.sub_le (R y).card ((R y).card % 2))
  have small (y) (hy : y ∈ T) : (N y).card = 0 ∨ (N y).card = 2 := by
    rw [count]
    have := bound y hy
    omega
  let C := T.filter fun y => (N y).card = 2
  have ends : ∀ c ∈ C, N c ⊆ S := fun c _ => (sub c).trans (filter_subset ..)
  have away : ∀ c ∈ C, c ∉ S := fun c hc hc' =>
    disjoint_left.mp dis (hs hc') (mem_filter.mp hc).1
  have uses : ∀ c ∈ C, ∀ x ∈ N c, G.Adj x c :=
    fun c _ _ hx => (mem_filter.mp (sub c hx)).2
  obtain ⟨K,dK,no,deg,_⟩ := project h S C N away (fun _ hc => (mem_filter.mp hc).2) ends uses
  have total : (∑ x, K.degree x) = ∑ y ∈ T, (N y).card := by
    simp_rw [deg]
    change (∑ x ∈ S.attach, (C.filter fun c => x.val ∈ N c).card) = _
    rw [sum_attach S (fun x => (C.filter fun c => x ∈ N c).card), incidence S C N ends]
    apply sum_subset (filter_subset ..)
    intro y hy hn
    exact (small y hy).resolve_right fun h => hn (mem_filter.mpr ⟨hy,h⟩)
  have loss : 3 * Fintype.card S ≤ (∑ x, K.degree x) + 1 := by
    change (∑ y ∈ T, (R y).card % 2) ≤ 1 at sparse
    have eq : (∑ y ∈ T, (N y).card) + (∑ y ∈ T, (R y).card % 2) = S.card*3 := by
      rw [← sumR, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [count]
      omega
    rw [Fintype.card_coe,total];omega
  have fewer : 2 * Fintype.card S < n := by
    have eq : (∑ y ∈ T, (N y).card) ≤ ∑ _y ∈ T, 2 :=
      sum_le_sum fun y hy => by rcases small y hy with e|e <;> omega
    simp only [sum_const, smul_eq_mul] at eq
    rw [Fintype.card_coe,total] at loss
    have nB := card_le_card hs
    have pos : 1 < S.card := by
      by_contra! low
      obtain ⟨x,hx⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr hne; omega)
      have z : ∑ y ∈ T, (N y).card = 0 := sum_eq_zero fun y hy => by
        have e := card_le_card ((sub y).trans (filter_subset (fun x => G.Adj x y) S))
        rcases small y hy with a|a <;> omega
      have := card_pos.mpr hne
      omega
    rw [Fintype.card_coe]
    omega
  apply deg_cases no (by exact hne.to_subtype) fewer _ loss
  intro x
  rw [deg,← (full _ (hs x.property)).1,← card_neighborFinset_eq_degree]
  exact card_le_card fun y hy =>
    (G.mem_neighborFinset _ _).mpr (uses y (mem_filter.mp hy).1 x.val (mem_filter.mp hy).2)

end Branch64

open SimpleGraph Finset Erdos64.CycleLift
open scoped Classical
namespace Branch64
variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
  {B T : Finset W}

/-- Binary incidence map from the saturated side to its neighbours. -/
def bin (G : SimpleGraph W) [DecidableRel G.Adj] (B T : Finset W) :
    (B → ZMod 2) →ₗ[ZMod 2] (T → ZMod 2) where
  toFun p y := ∑ x : B, if G.Adj x.val y.val then p x else 0
  map_add' p q := by
    ext y
    simp only [Pi.add_apply, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  map_smul' r p := by
    ext y
    simp [Finset.mul_sum, mul_ite]

omit [Fintype W] in
theorem code (res : ∀ S ⊆ B, S.Nonempty →
    1 < ∑ y ∈ T, (S.filter fun x => G.Adj x y).card % 2)
    (p : B → ZMod 2) (hp : p ≠ 0) : 1 < ∑ y : T, (bin G B T p y).val := by
  let U := univ.filter fun x : B => p x = 1
  let S := U.image (fun x : B => x.val)
  have sub : S ⊆ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.property
  have nz : S.Nonempty := by
    by_contra e
    apply hp
    funext x
    have h1 : p x ≠ 1 := fun h => e ⟨_,mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩⟩
    exact (show ∀ z : ZMod 2, z ≠ 1 → z = 0 by decide) _ h1
  apply (res S sub nz).trans_le
  rw [← sum_attach T (fun y => (S.filter fun x => G.Adj x y).card % 2)]
  refine le_of_eq (sum_congr rfl fun y _ => ?_)
  have val : bin G B T p y = ((S.filter fun x => G.Adj x y).card : ZMod 2) := by
    have e : S.filter (fun x => G.Adj x y.val) =
        (U.filter (fun x => G.Adj x.val y.val)).image (fun x => x.val) := by
      ext x
      simp [S]
    rw [e,card_image_of_injective _ Subtype.val_injective]
    unfold U
    rw [filter_filter, ← sum_boole]
    change (∑ x : B, if G.Adj x.val y.val then p x else 0) = _
    refine sum_congr rfl fun x _ => ?_
    have h := (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (p x)
    rcases h with h|h <;> simp [h]
  rw [val,ZMod.val_natCast]

/- When every nonempty subset has at least two odd neighbour counts, the
incidence map is injective and its range contains no coordinate vector.
Thus the quotient has at most four elements, and the standard basis
vectors give nonzero labels summing to zero on each triple. Pick the two
smallest classes to retain a bound on the imbalance. -/
set_option maxHeartbeats 2500000 in
theorem labels (res : ∀ S ⊆ B, S.Nonempty →
    1 < ∑ y ∈ T, (S.filter fun x => G.Adj x y).card % 2)
    (full : ∀ x ∈ B, G.degree x = 3 ∧ G.neighborFinset x ⊆ T)
    (small : T.card ≤ B.card+2) (pos : 2 ≤ B.card) :
    ∃ A D : Finset W, Disjoint A D ∧ A ⊆ T ∧ D ⊆ T ∧ A.card ≤ D.card ∧
       A.card + 2*D.card ≤ B.card+2 ∧
       ∀ x ∈ B, ((G.neighborFinset x) ∩ A).card = 1 ∧ ((G.neighborFinset x) ∩ D).card = 1 := by
  let M := bin G B T
  let Q := (T → ZMod 2) ⧸ M.range
  have inj : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro p hp
    by_contra pn
    have h := code res p pn
    change M p = 0 at hp
    change 1 < ∑ y : T, (M p y).val at h
    simp [hp] at h
  let _ : Fintype Q := Fintype.ofFinite Q
  have bound : Fintype.card Q ≤ 4 := by
    have eq : Nat.card (T → ZMod 2) = Nat.card (B → ZMod 2) * Nat.card Q := by
      rw [Nat.card_congr (LinearEquiv.ofInjective M inj).toEquiv]
      exact Submodule.card_eq_card_quotient_mul_card M.range
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_coe,ZMod.card] at eq
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) small
    rw [eq,pow_add] at le
    exact Nat.le_of_mul_le_mul_left le (by positivity)
  let L (y : W) : Q := if hy : y ∈ T then M.range.mkQ (Pi.single ⟨y,hy⟩ 1) else 0
  let P : Finset Q := univ.erase 0
  have Psize : P.card ≤ 3 := by
    rw [show P = univ.erase 0 from rfl,card_erase_of_mem (mem_univ _),card_univ]
    omega
  have nz (y : W) (hy : y ∈ T) : L y ≠ 0 := by
    intro he
    simp only [L,dif_pos hy] at he
    obtain ⟨p,hp⟩ := (Submodule.Quotient.mk_eq_zero M.range).mp he
    have ne : p ≠ 0 := by
      intro h
      have e := congrFun hp (⟨y,hy⟩ : T)
      simp [h] at e
    have h := code res p ne
    change 1 < ∑ u : T, (M p u).val at h
    simp [hp, Pi.single_apply, apply_ite ZMod.val] at h
    exact (by decide : ¬ 1 < (1 : ZMod 2).val) h
  have twice (q : Q) : q+q=0 := by
    have e := congrArg (fun k : ZMod 2 => k • q) (by decide : (1 : ZMod 2)+1=0)
    simpa [add_smul] using e
  have cover (x : W) (hx : x ∈ B) : (G.neighborFinset x).image L = P ∧ P.card = 3 := by
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp
      (show (G.neighborFinset x).card = 3 by rw [card_neighborFinset_eq_degree,(full x hx).1])
    have ha := (full x hx).2 (show a ∈ G.neighborFinset x by simp [eq])
    have hb := (full x hx).2 (show b ∈ G.neighborFinset x by simp [eq])
    have hc := (full x hx).2 (show c ∈ G.neighborFinset x by simp [eq])
    have sum : L a + L b + L c = 0 := by
      simp only [L,dif_pos ha,dif_pos hb,dif_pos hc]
      rw [← map_add, ← map_add]
      apply (Submodule.Quotient.mk_eq_zero M.range).mpr
      refine ⟨Pi.single ⟨x,hx⟩ 1,?_⟩
      funext y
      change (∑ i : B, if G.Adj i.val y.val then (Pi.single (⟨x,hx⟩ : B) (1 : ZMod 2)) i else 0) = _
      rw [sum_eq_single (⟨x,hx⟩ : B)]
      · have hadj : G.Adj x y.val ↔ y.val = a ∨ y.val = b ∨ y.val = c := by
          rw [← mem_neighborFinset,eq]; simp
        simp only [Pi.single_eq_same,hadj,Pi.add_apply,Pi.single_apply,Subtype.ext_iff]
        split_ifs <;> grind
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · simp
    have la := nz a ha
    have lb := nz b hb
    have lc := nz c hc
    have lab : L a ≠ L b := by intro h; rw [h,twice,zero_add] at sum; contradiction
    have lac : L a ≠ L c := by intro h; rw [h,add_comm _ (L b),add_assoc,twice,add_zero] at sum; contradiction
    have lbc : L b ≠ L c := by intro h; rw [h,add_assoc,twice,add_zero] at sum; contradiction
    rw [eq]
    have cnt : (({a,b,c} : Finset W).image L).card = 3 := by simp [lab,lac,lbc]
    have same : ({a,b,c} : Finset W).image L = P := by
      apply eq_of_subset_of_card_le _ (cnt.symm ▸ Psize)
      intro u hu
      simp only [image_insert,image_singleton,mem_insert,mem_singleton] at hu
      simp only [P,mem_erase,mem_univ,and_true]
      rcases hu with rfl|rfl|rfl <;> assumption
    exact ⟨same,same ▸ cnt⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
  have cnt := (cover x hx).2
  let group (t : Q) := T.filter fun i => L i = t
  have sub (t : Q) : group t ⊆ T := filter_subset ..
  have dis {t u : Q} (hne : u ≠ t) : Disjoint (group t) (group u) :=
    disjoint_left.mpr fun _ h k => hne (((mem_filter.mp k).2).symm.trans (mem_filter.mp h).2)
  have one (t : Q) (ht : t ∈ P) (x : W) (hx : x ∈ B) :
      ((G.neighborFinset x) ∩ group t).card = 1 := by
    have eq := (cover x hx).1
    have hi := card_image_iff.mp (show ((G.neighborFinset x).image L).card =
        (G.neighborFinset x).card by rw [eq,cnt,card_neighborFinset_eq_degree,(full x hx).1])
    obtain ⟨v,hv,he⟩ := mem_image.mp (eq.symm ▸ ht : t ∈ (G.neighborFinset x).image L)
    refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr ⟨v,mem_inter.mpr
        ⟨hv, mem_filter.mpr ⟨(full x hx).2 hv,he⟩⟩⟩)
    exact fun i h j k => hi (mem_inter.mp h).1 (mem_inter.mp k).1
      (((mem_filter.mp (mem_inter.mp h).2).2).trans (mem_filter.mp (mem_inter.mp k).2).2.symm)
  obtain ⟨a,ha,mna⟩ := P.exists_min_image (fun t => (group t).card) (card_pos.mp (by omega))
  have cnta := card_erase_of_mem ha
  obtain ⟨b,hb,mnb⟩ := (P.erase a).exists_min_image (fun t => (group t).card)
    (card_pos.mp (by omega))
  have cntb := card_erase_of_mem hb
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < ((P.erase a).erase b).card by omega)
  have hab := dis (mem_erase.mp hb).1
  have hbc := dis (mem_erase.mp hc).1
  have hac := dis (mem_erase.mp (mem_erase.mp hc).2).1
  have size := card_le_card (union_subset (union_subset (sub a) (sub b)) (sub c))
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hac,hbc⟩),card_union_of_disjoint hab] at size
  have bc := mnb c (mem_erase.mp hc).2
  exact ⟨group a,group b,hab,sub a,sub b,mna b (mem_erase.mp hb).2,
    by omega,fun x hx => ⟨one a ha x hx,one b (mem_erase.mp hb).2 x hx⟩⟩

end Branch64

open SimpleGraph Finset Erdos64.CycleLift
open scoped Classical
namespace Branch64

/-- After projection, no vertex of the smaller class can cover the opposite
class. Such a vertex would force all others to have degree at most one.
The opposite class must then have at least four vertices, so at least
two vertices of the smaller class still have degree three. -/
theorem enough {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {A D : Finset W} (h : ¬ HasPowCycle G)
    (sub : ∀ x ∈ A, G.neighborFinset x ⊆ D)
    (lim : ∀ v, G.degree v ≤ 3)
    {q : ℕ} (lo : 2 ≤ q) (order : A.card ≤ D.card)
    (size : A.card + 2*D.card ≤ q+2)
    (sum : ∑ x ∈ A, G.degree x = q) :
    let F := A.filter fun x => G.degree x = 3
    2 ≤ F.card ∧ D.card ≤ F.card+2 ∧ F.card < q := by
  have strict (x) (hx : x ∈ A) : G.degree x < D.card := by
    by_contra! bad
    have full := eq_of_subset_of_card_le (sub x hx)
      (by rwa [card_neighborFinset_eq_degree])
    have each (y) (hy : y ∈ A.erase x) : G.degree y ≤ 1 := by
      rw [← card_neighborFinset_eq_degree]
      obtain ⟨ne,hy⟩ := mem_erase.mp hy
      have e (z) (hz : z ∈ G.neighborFinset y) : G.Adj x z :=
        (G.mem_neighborFinset _ _).mp (full.symm ▸ sub y hy hz)
      exact card_le_one.mpr fun a ha b hb => square h ne
        ((G.mem_neighborFinset _ _).mp ha) (e _ ha)
        ((G.mem_neighborFinset _ _).mp hb) (e _ hb)
    have smaller := sum_le_sum each
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx] at smaller
    rw [← add_sum_erase _ _ hx] at sum
    rw [← card_neighborFinset_eq_degree,full] at sum
    have := card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
    omega
  have cnt (m) (hm : D.card ≤ m+1) : q ≤ A.card * m := by
    rw [← sum]
    calc
      _ ≤ ∑ _x ∈ A, m := sum_le_sum fun x hx => by have := strict x hx; omega
      _ = _ := by simp
  have d : 4 ≤ D.card := by
    by_contra! bad
    have h₂ := cnt 2 (by omega)
    have h₁ := cnt 1 (by omega)
    have h₀ := cnt 0 (by omega)
    omega
  have e := sum_le_sum (s := A) (f := fun x => G.degree x) (g := fun x => 2 + if G.degree x=3 then 1 else 0)
    (fun x _ => by have := lim x; split <;> omega)
  rw [sum,sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at e
  dsimp only
  have := card_filter_le A (fun x => G.degree x=3)
  omega

/- Keep the order bound fixed through the induction. Only vertices of the
saturated side need all their neighbours on the opposite side, allowing
vertices of lower degree to be discarded in each projected graph. -/
set_option maxHeartbeats 2200000 in
theorem descent {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]
    {B T : Finset W} {n : ℕ} (h : ¬ HasPowCycle G) (dis : Disjoint B T)
    (size : B.card + T.card ≤ n)
    (full : ∀ x ∈ B, G.degree x = 3 ∧ G.neighborFinset x ⊆ T)
    (lim : ∀ y ∈ T, G.degree y ≤ 3)
    (small : T.card ≤ B.card+2) (pos : 2 ≤ B.card) : Found n := by
  induction hn : B.card using Nat.strong_induction_on generalizing W with
  | h q ih =>
    by_contra none
    have res : ∀ S ⊆ B, S.Nonempty → 1 < ∑ y ∈ T, (S.filter fun x => G.Adj x y).card % 2 := by
      intro S sub ne
      exact lt_of_not_ge fun k => none (parityForces h dis size full lim S sub ne k)
    obtain ⟨A,D,ad,at',dt,ord,tot,each⟩ := labels res full small pos
    let U := A ∪ D
    have ut : U ⊆ T := union_subset at' dt
    let N := fun y => G.neighborFinset y ∩ U
    have both (y) (hy : y ∈ B) : (N y).card = 2 := by
      unfold N U
      rw [inter_union_distrib_left, card_union_of_disjoint
        (ad.mono inter_subset_right inter_subset_right), (each y hy).1,(each y hy).2]
    obtain ⟨K,dK,no,deg,edges⟩ := project h U B N
      (fun _ hy hx => disjoint_left.mp dis hy (ut hx)) both (fun _ _ => inter_subset_right)
      (fun y _ x hx => ((G.mem_neighborFinset y x).mp (mem_inter.mp hx).1).symm)
    let A' := univ.filter (fun x : U => x.val ∈ A)
    let D' := univ.filter (fun x : U => x.val ∈ D)
    have card (S : Finset W) (sub : S ⊆ U) :
        (univ.filter (fun x : U => x.val ∈ S)).card = S.card := by
      apply card_bij (fun x _ => x.val)
      · exact fun _ h => (mem_filter.mp h).2
      · exact fun _ _ _ _ h => Subtype.ext h
      · exact fun x hx => ⟨⟨x,sub hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    have ca : A'.card = A.card := card A subset_union_left
    have cd : D'.card = D.card := card D subset_union_right
    have deg3 (x : U) : K.degree x ≤ 3 := by
      rw [deg]
      apply le_trans _ (lim _ (ut x.property))
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card fun y hy => (G.mem_neighborFinset _ _).mpr
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp (mem_filter.mp hy).2).1).symm
    have cross (x) (hx : x ∈ A') : K.neighborFinset x ⊆ D' := by
      intro z hz
      obtain ⟨y,hy,xy,zy⟩ := edges x z ((K.mem_neighborFinset x z).mp hz)
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp z.property with ha|hd
      · have e := card_le_one.mp (each y hy).1.le x.val
          (mem_inter.mpr ⟨(mem_inter.mp xy).1,(mem_filter.mp hx).2⟩)
          z.val (mem_inter.mpr ⟨(mem_inter.mp zy).1,ha⟩)
        exact (((K.mem_neighborFinset x z).mp hz).ne (Subtype.ext e)).elim
      · exact hd
    have mass : ∑ x ∈ A', K.degree x = B.card := by
      simp_rw [deg]
      simp_rw [card_filter]
      rw [sum_comm]
      apply Eq.trans _ (Nat.mul_one B.card)
      apply sum_const_nat
      intro y hy
      rw [sum_boole]
      have eq : (A'.filter fun x => x.val ∈ N y) =
          univ.filter (fun x : U => x.val ∈ G.neighborFinset y ∩ A) := by
        ext x
        simp [A',N,and_comm]
      rw [eq,card _ (inter_subset_right.trans subset_union_left),(each y hy).1]
      simp
    let F := A'.filter fun x => K.degree x = 3
    obtain ⟨lo,bnd,lt⟩ := enough no cross deg3 pos (by omega : A'.card ≤ D'.card)
      (by omega) mass
    have ff : F ⊆ A' := filter_subset ..
    have ds : Disjoint F D' := disjoint_left.mpr fun _ hx hy =>
      disjoint_left.mp ad (mem_filter.mp (ff hx)).2 (mem_filter.mp hy).2
    have bound : F.card + D'.card ≤ n := by
      have z := card_le_card ut
      unfold U at z
      rw [card_union_of_disjoint ad] at z
      have := card_le_card ff
      omega
    exact none (ih F.card (hn ▸ lt) no ds bound (fun x hx => ⟨(mem_filter.mp hx).2,cross x (ff hx)⟩)
      (fun x _ => deg3 x) bnd lo rfl)

theorem target (W : Type) (L : SimpleGraph W) [Fintype W] [DecidableRel L.Adj] (B : Finset W)
    (lo : 2 ≤ B.card) (hi : Fintype.card W ≤ 2 * B.card + 2)
    (cut : ∀ x y, L.Adj x y → ¬ (x ∈ B ↔ y ∈ B)) (le : ∀ x, L.degree x ≤ 3)
    (sat : ∀ x ∈ B, L.degree x = 3) (bad : ¬ HasPowCycle L) : Found (Fintype.card W) := by
  have e := B.card_add_card_compl
  exact descent bad disjoint_compl_right (le_of_eq e)
    (fun x hx => ⟨sat x hx,fun y hy => mem_compl.mpr fun h => cut x y
      ((L.mem_neighborFinset x y).mp hy) (iff_of_true hx h)⟩)
    (fun x _ => le x) (by omega) lo

end Branch64

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R5_H2_R1.H3 :=
  Branch64.target
