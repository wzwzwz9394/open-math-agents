import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1
-- Credit: @ArneDeutsch
/-!
# Distinct links on the boundary of an eight-cycle

Fix two of the five links and consider all ways to use them together
with one spoke. Pairing the six unused labels gives 15 choices for
each of four spokes. A pair of traces, one on each shore, has to glue
coherently. This confines the two sets of traces to a finite list
of pairs of sets, up to symmetry.

For each of the three disjoint pairs of links, record the spoke pairs
admitting a switch. Reversing the switch transposes these matrices.
A descent using this reciprocity leaves only a small list of rows.
Their restrictions on light pairs contradict the five-link count.

For the graph problem see Conjecture 1.1 at https://arxiv.org/abs/2504.12095.
-/
namespace Octagon
open Classical
abbrev J := Fin 4
abbrev FiveIndex := Fin 5
abbrev Nine := J ⊕ FiveIndex
structure Trace where
  use : Nine → Prop
  pair : Nine → Nine → Prop
structure Book where
  has : Trace → Prop
def Book.feasible (b : Book) (U : Nine → Prop) := ∃ l, b.has l ∧ l.use = U
def Trace.divides (l : Trace) (U : Nine → Prop) :=
  (∀ a, l.use a → ¬ U a) ∧ ∀ a z, l.pair a z → (U a ↔ ¬ U z)
structure Legal (d : Book) : Prop where
  size : ∀ l, d.has l → (Finset.univ.filter l.use).card = 3
  pairing : ∀ l, d.has l → ∀ a, ¬ l.use a → ∃! z, l.pair a z
  endpoints : ∀ l, d.has l → ∀ a z, l.pair a z →
    a ≠ z ∧ ¬ l.use a ∧ ¬ l.use z ∧ l.pair z a
  change : ∀ l, d.has l → ∀ U, l.divides U →
    ∃ r, d.has r ∧ r.use = U ∧ r.divides l.use
def light (d : Book) (i : J) (x y : FiveIndex) :=
  ∃ (l : Trace) (p q : FiveIndex), d.has l ∧
    (∀ a, l.use a ↔ ∃ b, b ≠ i ∧ a = .inl b) ∧
    l.pair (.inr x) (.inr p) ∧ l.pair (.inr y) (.inr q) ∧
    x ≠ p ∧ x ≠ y ∧ x ≠ q ∧ p ≠ y ∧ p ≠ q ∧ y ≠ q

def Occurs (d : Book) (U V : Nine → Prop) :=
  ∃ l, d.has l ∧ l.use = U ∧ l.divides V
def Rest (U V : Nine → Prop) (a : Nine) := ¬ U a ∧ ¬ V a

variable {d : Book} {l : Trace} {U V : Nine → Prop} {a b c : Nine}
lemma Legal.flipOcc (h : Legal d) (x : Occurs d U V) : Occurs d V U := by
  obtain ⟨l,m,rfl,t⟩ := x
  exact h.change _ m _ t

lemma Legal.restOcc (h : Legal d) (x : Occurs d U V) : Occurs d U (Rest U V) := by
  obtain ⟨l,m,rfl,t⟩ := x
  refine ⟨l,m,rfl,fun _ e z => z.1 e,?_⟩
  intro a b ab
  obtain ⟨_,u,v,_⟩ := h.endpoints _ m _ _ ab
  simp [Rest,u,v,t.2 a b ab]

lemma Legal.turn (h : Legal d) (hl : d.has l) (p : l.pair a b) : l.pair b a :=
  (h.endpoints _ hl _ _ p).2.2.2
lemma Legal.only (h : Legal d) (hl : d.has l) (p : l.pair a b) (q : l.pair a c) : b = c :=
  (h.pairing _ hl _ (h.endpoints _ hl _ _ p).2.1).unique p q

def spokes (i : J) (z : Nine) := ∃ b, b ≠ i ∧ z = .inl b
def select (i : J) (x y : FiveIndex) (z : Nine) :=
  z = .inl i ∨ z = .inr x ∨ z = .inr y

lemma Legal.light_iff (h : Legal d) (i : J) {x y : FiveIndex} (xy : x ≠ y) :
    light d i x y ↔ Occurs d (spokes i) (select i x y) := by
  constructor
  · rintro ⟨t,p,q,ht,sel,xp,yq,px,_,xq,py,pq,yq'⟩
    have pin : t.use = spokes i := funext fun z => propext (sel z)
    refine ⟨t,ht,pin,?_,?_⟩
    · rintro z hz
      obtain ⟨k,ki,rfl⟩ := (sel _).mp hz
      simp [select,ki]
    have left {u v} (uv : t.pair u v) (a : select i x y u) (b : select i x y v) : False := by
      have ex {z} (e : t.pair (.inr x) z) : ¬select i x y z := by
        rw [h.only ht e xp]; simp [select,px.symm,py]
      have ey {z} (e : t.pair (.inr y) z) : ¬select i x y z := by
        rw [h.only ht e yq]; simp [select,xq.symm,yq'.symm]
      rcases a with rfl|rfl|rfl
      · rcases b with rfl|rfl|rfl
        · exact (h.endpoints _ ht _ _ uv).1 rfl
        · exact ex (h.turn ht uv) (Or.inl rfl)
        exact ey (h.turn ht uv) (Or.inl rfl)
      · exact ex uv b
      exact ey uv b
    have outside {u v} (uv : t.pair u v) (a : ¬select i x y u) (b : ¬select i x y v) :
        ∃ s, u = .inr s ∧ s ≠ x ∧ s ≠ p ∧ s ≠ y ∧ s ≠ q := by
      rcases u with w|w
      · exact ((h.endpoints _ ht _ _ uv).2.1 ((sel _).mpr
          ⟨w,fun e => a (Or.inl (congrArg Sum.inl e)),rfl⟩)).elim
      refine ⟨w,rfl,fun e => a (Or.inr (Or.inl (congrArg Sum.inr e))),?_,
        fun e => a (Or.inr (Or.inr (congrArg Sum.inr e))),?_⟩
      · rintro rfl
        exact b (Or.inr (Or.inl (h.only ht uv (h.turn ht xp))))
      rintro rfl
      exact b (Or.inr (Or.inr (h.only ht uv (h.turn ht yq))))
    intro u v uv
    refine ⟨left uv,fun bv => ?_⟩
    by_contra au
    obtain ⟨s,rfl,sx,sp,sy,sq⟩ := outside uv au bv
    obtain ⟨r,rfl,rx,rp,ry,rq⟩ := outside (h.turn ht uv) bv au
    have sr : s ≠ r := fun e => (h.endpoints _ ht _ _ uv).1 (congrArg Sum.inr e)
    have bound := Finset.card_le_univ ({s,r,x,p,y,q} : Finset FiveIndex)
    simp [sr,sx,sp,sy,sq,rx,rp,ry,rq,px,xy,xq,py,pq,yq',FiveIndex] at bound
  rintro ⟨t,ht,sel,split⟩
  have other {k : FiveIndex} (m : select i x y (.inr k)) :
      ∃ s, t.pair (.inr k) (.inr s) ∧ s ≠ x ∧ s ≠ y := by
    obtain ⟨z,e,_⟩ := h.pairing _ ht (.inr k) (by simp [sel,spokes])
    have no := (split.2 _ _ e).mp m
    rcases z with w|w
    · have unused := (h.endpoints _ ht _ _ e).2.2.1
      rw [sel] at unused
      exact (unused ⟨w,fun eq => no (Or.inl (congrArg Sum.inl eq)),rfl⟩).elim
    exact ⟨w,e,fun a => no (Or.inr (Or.inl (congrArg Sum.inr a))),
      fun a => no (Or.inr (Or.inr (congrArg Sum.inr a)))⟩
  obtain ⟨p,xp,px,py⟩ := other (k:=x) (Or.inr (Or.inl rfl))
  obtain ⟨q,yq,qx,qy⟩ := other (k:=y) (Or.inr (Or.inr rfl))
  refine ⟨t,p,q,ht,fun z => by rw [sel];rfl,xp,yq,px.symm,xy,qx.symm,py,?_,qy.symm⟩
  rintro rfl
  exact xy (Sum.inr.inj (h.only ht (h.turn ht xp) (h.turn ht yq)))

def single (d : Book) (a : J) (x y : FiveIndex) :=
  d.feasible (fun z => z ∈ ({.inl a,.inr x,.inr y} : Finset Nine))

abbrev Near (a b : J) : Prop := a+b=0 ∨ a+b=3
structure Wiring (l r : Nine → Prop) (p q : J → J) : Prop where
  agree : ∀ k, l (.inr k) ↔ r (.inr k)
  fwd : ∀ a, ¬ l (.inl a) → Near a (p a) ∧ ¬ r (.inl (p a)) ∧ q (p a) = a
  back : ∀ a, ¬ r (.inl a) → Near a (q a) ∧ ¬ l (.inl (q a)) ∧ p (q a) = a
def Trace.steady (l : Trace) (U : Nine → Prop) := ∀ a z, l.pair a z → (U a ↔ U z)
def Coherent (l r : Trace) := ∀ (p q : J → J), Wiring l.use r.use p q →
  ∀ (α β : J → Prop) (γ : FiveIndex → Prop),
    l.steady (Sum.elim α γ) → r.steady (Sum.elim β γ) →
    (∀ a b, Near a b → (¬ l.use (.inl a) → p a ≠ b) → (α a ↔ β b)) →
    (∀ a b, α a ↔ β b) ∧ (∀ k, ¬ l.use (.inr k) → (α 0 ↔ γ k))
structure Compatible (d e : Book) : Prop where
  left : Legal d
  right : Legal e
  glue : ∀ l r, d.has l → e.has r → Coherent l r
def Many (d : Book) := ∀ a b : J, a ≠ b →
    ∃ p, (p = a ∨ p = b) ∧ d.feasible (fun z => ∃ k, k ≠ p ∧ z = .inl k)
namespace Slots
variable {d : Book} {l : Trace} {i j : J} {a b c u : FiveIndex}

def unselected (x y : FiveIndex) (t : Nine) := ∃ k, k ≠ x ∧ k ≠ y ∧ t = .inr k

lemma off (i : J) (a b : FiveIndex) :
    Rest (spokes i) (select i a b) = unselected a b := by
  funext z
  rcases z with t|t <;> simp [Rest,spokes,select,unselected]

lemma on (i : J) (a b : FiveIndex) :
    Rest (spokes i) (unselected a b) = select i a b := by
  funext z
  rcases z with t|t <;> simp [Rest,spokes,select,unselected]
  tauto

lemma support (h : Legal d) (ab : a ≠ b) :
    light d i a b ↔ Occurs d (unselected a b) (spokes i) := by
  rw [h.light_iff i ab]
  constructor
  · intro o
    have t := h.restOcc o
    rw [off] at t
    exact h.flipOcc t
  intro o
  have t := h.restOcc (h.flipOcc o)
  rw [on] at t
  exact t

lemma available (h : Legal d) (ab : a ≠ b) (p : light d i a b) : single d i a b := by
  obtain ⟨l,m,e,_⟩ := h.flipOcc ((h.light_iff _ ab).mp p)
  exact ⟨l,m,by rw [e]; funext z; simp [select]⟩

lemma rematch (h : Legal d) (m : d.has l) (f : l.use = unselected a b)
    (s : l.divides (spokes i)) :
    ∃ j, j ≠ i ∧ l.pair (.inl i) (.inl j) ∧ l.divides (spokes j) := by
  obtain ⟨z,p,_⟩ := h.pairing _ m (.inl i) (by simp [f,unselected])
  obtain ⟨j,ji,rfl⟩ := show spokes i z from by
    by_contra v
    simpa [spokes] using (s.2 _ _ p).mpr v
  refine ⟨j,ji,p,?_,?_⟩
  · intro x u
    rw [f] at u
    obtain ⟨r,_,_,rfl⟩ := u
    simp [spokes]
  have changeAt {x : Nine} (u : x ≠ .inl i) (v : x ≠ .inl j) :
      spokes j x ↔ spokes i x := by
    rcases x with k|k
    · have a : k ≠ i := fun e => u (congrArg Sum.inl e)
      have b : k ≠ j := fun e => v (congrArg Sum.inl e)
      simp [spokes,a,b]
    simp [spokes]
  have same {x y : Nine} (q : l.pair x y) (u : x ≠ .inl i) (v : x ≠ .inl j) :
      y ≠ .inl i ∧ y ≠ .inl j := by
    constructor
    · rintro rfl
      exact v (h.only m (h.turn m q) p)
    rintro rfl
    exact u (h.only m (h.turn m q) (h.turn m p))
  intro x y q
  by_cases u : x = .inl i
  · subst x
    rw [h.only m q p]
    simp [spokes,ji.symm]
  by_cases v : x = .inl j
  · subst x
    rw [h.only m q (h.turn m p)]
    simp [spokes,ji.symm]
  obtain ⟨g,k⟩ := same q u v
  rw [changeAt u v,changeAt g k]
  exact s.2 x y q

lemma two (h : Legal d) (ab : a ≠ b) (p : light d i a b) :
    ∃ j, j ≠ i ∧ light d j a b := by
  obtain ⟨l,m,f,s⟩ := (support h ab).mp p
  obtain ⟨j,ne,_,q⟩ := rematch h m f s
  exact ⟨j,ne,(support h ab).mpr ⟨l,m,f,q⟩⟩

def row (d : Book) (i j : J) (a b c u : FiveIndex) :=
  Occurs d (select i a b) (select j c u)

lemma transpose (h : Legal d) :
    row d i j a b c u ↔ row d j i c u a b := ⟨h.flipOcc,h.flipOcc⟩

lemma rowOff (ab : row d i j a b c u) : i ≠ j ∧ a ≠ c ∧ a ≠ u ∧ b ≠ c ∧ b ≠ u := by
  obtain ⟨l,_,f,s⟩ := ab
  have no := s.1
  rw [f] at no
  exact ⟨fun e => no _ (Or.inl rfl) (Or.inl (congrArg Sum.inl e)),
    fun e => no _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl (congrArg Sum.inr e))),
    fun e => no _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (congrArg Sum.inr e))),
    fun e => no _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl (congrArg Sum.inr e))),
    fun e => no _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (congrArg Sum.inr e)))⟩
end Slots
namespace Shape
open Slots
variable {d e : Book} {l r : Trace} {i j p q k : J} {a b : FiveIndex}

structure Ends (d : Book) (l : Trace) (a b : FiveIndex) (i j : J) : Prop where
  mem : d.has l
  sel : l.use = unselected a b
  first : l.pair (.inr a) (.inl i)
  last : l.pair (.inr b) (.inl j)

def Side (d : Book) (a b : FiveIndex) (i j : J) := ∃ l, Ends d l a b i j

lemma Ends.ne (m : Ends d l a b i j) (h : Legal d) (ab : a ≠ b) : i ≠ j := by
  rintro rfl
  exact ab (Sum.inr.inj (h.only m.mem (h.turn m.mem m.first) (h.turn m.mem m.last)))

lemma Ends.rest (m : Ends d l a b i j) (h : Legal d) {x y : Nine} (u : l.pair x y)
    (xi : x ≠ .inl i) (xj : x ≠ .inl j) (xa : x ≠ .inr a) (xb : x ≠ .inr b) :
    ∃ t v, x = .inl t ∧ y = .inl v ∧ t ≠ i ∧ t ≠ j ∧ v ≠ i ∧ v ≠ j ∧ t ≠ v := by
  have outside {z : Nine} (n : ¬ l.use z) (za : z ≠ .inr a) (zb : z ≠ .inr b) :
      ∃ s, z = .inl s := by
    rcases z with t|t
    · exact ⟨_,rfl⟩
    rw [m.sel] at n
    exact (n ⟨t,fun e => za (congrArg Sum.inr e),fun e => zb (congrArg Sum.inr e),rfl⟩).elim
  obtain ⟨ne,s,t,v⟩ := h.endpoints _ m.mem _ _ u
  obtain ⟨z,rfl⟩ := outside s xa xb
  obtain ⟨w,rfl⟩ := outside t (by rintro rfl;exact xi (h.only m.mem v m.first))
    (by rintro rfl;exact xj (h.only m.mem v m.last))
  refine ⟨z,w,rfl,rfl,fun e => xi (congrArg Sum.inl e),fun e => xj (congrArg Sum.inl e),
    ?_,?_,fun e => ne (congrArg Sum.inl e)⟩
  · rintro rfl
    exact xa (h.only m.mem v (h.turn m.mem m.first))
  rintro rfl
  exact xb (h.only m.mem v (h.turn m.mem m.last))

lemma Ends.steady (m : Ends d l a b i j) (h : Legal d) {α : J → Prop} {γ : FiveIndex → Prop}
    (sa : γ a ↔ α i) (sb : γ b ↔ α j)
    (off : ∀ t, t ≠ i → t ≠ j → ¬α t) :
    l.steady (Sum.elim α γ) := by
  intro x y g
  by_cases xi : x = .inl i
  · subst x;rw [h.only m.mem g (h.turn m.mem m.first)];exact sa.symm
  by_cases xj : x = .inl j
  · subst x;rw [h.only m.mem g (h.turn m.mem m.last)];exact sb.symm
  by_cases xa : x = .inr a
  · subst x;rw [h.only m.mem g m.first];exact sa
  by_cases xb : x = .inr b
  · subst x;rw [h.only m.mem g m.last];exact sb
  obtain ⟨t,v,rfl,rfl,ti,tj,vi,vj,_⟩ := m.rest h g xi xj xa xb
  exact iff_of_false (off t ti tj) (off v vi vj)

lemma vision (h : Legal d) (ab : a ≠ b) :
    light d k a b ↔ ∃ i j, Side d a b i j ∧ k ≠ i ∧ k ≠ j := by
  rw [Slots.support h ab]
  constructor
  · rintro ⟨l,m,s,t⟩
    have ext (z : FiveIndex) (hz : z = a ∨ z = b) :
        ∃ i, l.pair (.inr z) (.inl i) ∧ k ≠ i := by
      obtain ⟨v,q,_⟩ := h.pairing _ m (.inr z) (by rcases hz with rfl|rfl <;> simp [s,unselected])
      have yes := not_not.mp ((t.2 _ _ q).not.mp (by simp [spokes]))
      obtain ⟨i,ne,rfl⟩ := yes
      exact ⟨i,q,ne.symm⟩
    obtain ⟨i,u,ki⟩ := ext a (.inl rfl)
    obtain ⟨j,v,kj⟩ := ext b (.inr rfl)
    exact ⟨i,j,⟨l,m,s,u,v⟩,ki,kj⟩
  rintro ⟨i,j,⟨l,m⟩,ki,kj⟩
  refine ⟨l,m.mem,m.sel,?_,?_⟩
  · intro x u
    rw [m.sel] at u
    obtain ⟨_,_,_,rfl⟩ := u
    simp [spokes]
  intro x y g
  by_cases xi : x = .inl i
  · subst x;rw [h.only m.mem g (h.turn m.mem m.first)];simp [spokes,ki.symm]
  by_cases xj : x = .inl j
  · subst x;rw [h.only m.mem g (h.turn m.mem m.last)];simp [spokes,kj.symm]
  by_cases xa : x = .inr a
  · subst x;rw [h.only m.mem g m.first];simp [spokes,ki.symm]
  by_cases xb : x = .inr b
  · subst x;rw [h.only m.mem g m.last];simp [spokes,kj.symm]
  obtain ⟨t,v,rfl,rfl,ti,tj,vi,vj,tv⟩ := m.rest h g xi xj xa xb
  have ij := m.ne h ab
  have cov : t = k ∨ v = k := by
    by_contra! no
    have := Finset.card_le_univ ({t,v,i,j,k} : Finset J)
    simp [tv,ti,tj,vi,vj,ij,no.1,no.2,ki.symm,kj.symm,J] at this
  rcases cov with rfl|rfl <;> simp [spokes,tv,tv.symm]

end Shape
namespace Shape
open Slots
variable {d e : Book} {l r : Trace} {i j p q k : J} {a b : FiveIndex}

lemma block (h : Compatible d e) (m : Ends d l a b i j) (n : Ends e r a b p q)
    (z : J) (hz : z = 0 ∨ z = 3)
    (α β : J → Prop) (γ : FiveIndex → Prop)
    (s : l.steady (Sum.elim α γ)) (t : r.steady (Sum.elim β γ))
    (sync : ∀ i j, i+j = z → (α i ↔ β j)) (pos : α i) (neg : ∃ k, ¬α k) : False := by
  let v : J → J := fun i => 3-z-i
  have inv : ∀ i, Near i (v i) ∧ v (v i) = i := by
    rcases hz with rfl|rfl <;> unfold v <;> decide
  have wire : Wiring l.use r.use v v := by
    refine ⟨fun _ => by rw [m.sel,n.sel],?_,?_⟩
    · exact fun a _ => ⟨(inv a).1,by simp [n.sel,unselected],(inv a).2⟩
    exact fun a _ => ⟨(inv a).1,by simp [m.sel,unselected],(inv a).2⟩
  have next : ∀ i j, Near i j → v i ≠ j → i + j = z := by
    rcases hz with rfl|rfl <;> unfold v <;> decide
  have eq := (h.glue _ _ m.mem n.mem _ _ wire _ _ _ s t fun a b u w =>
    sync a b (next a b u (w (by simp [m.sel,unselected])))).1
  obtain ⟨k,g⟩ := neg
  exact g ((eq k 0).mpr ((eq i 0).mp pos))

lemma avoid (h : Compatible d e) (ab : a ≠ b) (m : Ends d l a b i j) (n : Ends e r a b p q) :
    ¬ Near i p := by
  intro adj
  have ij := m.ne h.left ab
  have pq := n.ne h.right ab
  refine block h m n (i+p) adj (· = i) (· = p) (· = a)
    (m.steady h.left (by simp) (iff_of_false ab.symm ij.symm) fun _ t _ => t)
    (n.steady h.right (by simp) (iff_of_false ab.symm pq.symm) fun _ t _ => t)
    ?_ rfl ⟨j,ij.symm⟩
  exact (by decide : ∀ i p u v : J, u + v = i + p → (u = i ↔ v = p)) i p

def Good (i j p q : J) : Prop :=
  i ≠ j ∧ p ≠ q ∧ ¬ Near i p ∧ ¬ Near j q ∧ (Near i q → i+q ≠ j+p)
local instance : Decidable (Good i j p q) := by unfold Good Near;infer_instance

lemma ok (h : Compatible d e) (ab : a ≠ b) (m : Side d a b i j) (n : Side e a b p q) :
    Good i j p q := by
  obtain ⟨l,m⟩ := m
  obtain ⟨r,n⟩ := n
  have flip : unselected a b = unselected b a := by
    funext x;simp [unselected,and_left_comm]
  have rev : ¬Near j q := avoid h ab.symm
    (show Ends d l b a j i from ⟨m.mem,m.sel.trans flip,m.last,m.first⟩)
    (show Ends e r b a q p from ⟨n.mem,n.sel.trans flip,n.last,n.first⟩)
  refine ⟨m.ne h.left ab,n.ne h.right ab,avoid h ab m n,rev,?_⟩
  intro adj eq
  refine block h m n (i+q) adj (fun t => t=i ∨ t=j) (fun u => u=p ∨ u=q) (fun _ => True)
    (m.steady h.left (by simp) (by simp) fun _ t u => not_or.mpr ⟨t,u⟩)
    (n.steady h.right (by simp) (by simp) fun _ t u => not_or.mpr ⟨t,u⟩)
    ?_ (Or.inl rfl) ((by decide : ∀ i j : J, ∃ t, ¬(t=i ∨ t=j)) i j)
  intro x y g
  have add := (by decide : ∀ i p u v : J, u + v = i + p → (u = i ↔ v = p))
  rw [add i q x y g,add j p x y (g.trans eq),or_comm]

lemma squareFree : ∀ i j p q, Good i j p q → ∀ x y, Good x y p q →
    (x ≠ i ∨ y ≠ j) → ∀ u v, Good i j u v → Good x y u v → u = p ∧ v = q := by
  decide +kernel

abbrev M := Fin 16
abbrev At (s : M) (i : J) := s.val.testBit i.val = true
def allowed : Nat :=
  0x166912091241fe0110499009f0e100000249aaa982410000ccc900000000fee9
abbrev Allowed (s t : M) := allowed.testBit (s.val + 16 * t.val) = true
def Alone (i j : J) (s : M) := ∀ k, At s k ↔ k ≠ i ∧ k ≠ j
def Cover (i j : J) (t : M) :=
  ∀ k, At t k → ∃ p q, Good i j p q ∧ k ≠ p ∧ k ≠ q ∧ ∀ u, u ≠ p → u ≠ q → At t u
def Few (s : M) := ∀ i, At s i → ∃ j, j ≠ i ∧ At s j
local instance (s : M) : Decidable (Alone i j s) := by unfold Alone At;infer_instance
local instance (t : M) : Decidable (Cover i j t) := by unfold Cover At;infer_instance
local instance (s : M) : Decidable (Few s) := by unfold Few At;infer_instance

lemma certify : ∀ i j, i ≠ j → ∀ s, Alone i j s → ∀ t, Cover i j t → Allowed s t ∧ Allowed t s := by
  decide +kernel
lemma dry : ∀ s, Few s → Allowed s 0 ∧ Allowed 0 s := by decide +kernel
end Shape
namespace Shape
variable {d e : Book} {i j : J} {a b : FiveIndex} {s t : M}
def Codes (d : Book) (a b : FiveIndex) (s : M) := ∀ i, At s i ↔ light d i a b
lemma fromOne (left : Legal d) (right : Legal e) (ab : a ≠ b)
    (u : Codes d a b s) (v : Codes e a b t)
    (m : Side d a b i j) (only : ∀ x y, Side d a b x y → x = i ∧ y = j)
    (sync : ∀ p q, Side e a b p q → Good i j p q) : Allowed s t ∧ Allowed t s := by
  obtain ⟨l,w⟩ := m
  refine certify i j (w.ne left ab) s ?_ t ?_
  · intro k
    rw [u,vision left ab]
    constructor
    · rintro ⟨p,q,m,kp,kq⟩
      obtain ⟨rfl,rfl⟩ := only _ _ m
      exact ⟨kp,kq⟩
    exact fun h => ⟨_,_,⟨_,w⟩,h⟩
  intro k hk
  obtain ⟨p,q,m,kp,kq⟩ := (vision right ab).mp ((v _).mp hk)
  exact ⟨_,_,sync _ _ m,kp,kq,fun r rp rq => (v _).mpr ((vision right ab).mpr ⟨_,_,m,rp,rq⟩)⟩

lemma fromZero (left : Legal d) (right : Legal e) (ab : a ≠ b)
    (u : Codes d a b s) (v : Codes e a b t)
    (off : ¬∃ x y, Side d a b x y) : Allowed s t ∧ Allowed t s := by
  have zero : s = 0 := by
    refine (by decide : ∀ s, (∀ i, ¬At s i) → s = 0) s ?_
    intro i hi
    obtain ⟨_,_,m,_⟩ := (vision left ab).mp ((u _).mp hi)
    exact off ⟨_,_,m⟩
  subst s
  apply And.symm
  apply dry
  intro i hi
  obtain ⟨j,ji,p⟩ := Slots.two right ab ((v _).mp hi)
  exact ⟨j,ji,(v _).mpr p⟩

lemma allow (h : Compatible d e) (ab : a ≠ b)
    (u : Codes d a b s) (v : Codes e a b t) : Allowed s t := by
  by_cases L : ∃ i j, Side d a b i j
  · obtain ⟨i,j,m⟩ := L
    by_cases R : ∃ p q, Side e a b p q
    · obtain ⟨p,q,n⟩ := R
      by_cases uniq : ∀ x y, Side d a b x y → x = i ∧ y = j
      · exact (fromOne h.left h.right ab u v m uniq fun _ _ z => ok h ab m z).1
      push Not at uniq
      obtain ⟨x,y,w,bad⟩ := uniq
      have off : x ≠ i ∨ y ≠ j := by
        by_cases z : x = i
        · exact .inr (bad z)
        exact .inl z
      refine (fromOne h.right h.left ab v u n ?_ ?_).2
      · exact fun _ _ z => squareFree i j p q (ok h ab m n) _ _ (ok h ab w n) off _ _
          (ok h ab m z) (ok h ab w z)
      intro a' b' t'
      exact (by unfold Good Near;decide : ∀ i j p q, Good i j p q → Good p q i j)
        _ _ _ _ (ok h ab t' n)
    exact (fromZero h.right h.left ab v u R).2
  exact (fromZero h.left h.right ab u v L).1
end Shape

end Octagon
namespace Octagon
open Classical
lemma arrangeFive {l : Trace} {d : Book} (legal : Legal d) (hl : d.has l) (a : J)
    (sel : ∀ z, l.use z ↔ ∃ b, b ≠ a ∧ z = .inl b) :
    ∃ f : Equiv.Perm FiveIndex, l.pair (.inl a) (.inr (f 0)) ∧
      l.pair (.inr (f 1)) (.inr (f 2)) ∧ l.pair (.inr (f 3)) (.inr (f 4)) := by
  have off : ¬ l.use (.inl a) := by simp [sel]
  have lk (k : FiveIndex) : ¬ l.use (.inr k) := by simp [sel]
  obtain ⟨z,p0,uq⟩ := legal.pairing l hl _ off
  obtain ⟨x,rfl⟩ : ∃ x, z = Sum.inr x := by
    rcases z with w|w
    · have h := legal.endpoints l hl _ _ p0
      exact (h.2.2.1 ((sel _).mpr ⟨w,fun e => h.1 (congrArg Sum.inl e.symm),rfl⟩)).elim
    exact ⟨_,rfl⟩
  have next (y) (yx : y ≠ x) : ∃ z, l.pair (.inr y) (.inr z) ∧ z ≠ y ∧ z ≠ x := by
    obtain ⟨z,p,_⟩ := legal.pairing l hl _ (lk y)
    obtain ⟨ne,_,hz,r⟩ := legal.endpoints l hl _ _ p
    rcases z with w|w
    · by_cases eq : w=a
      · subst w; exact (yx (Sum.inr.inj (uq _ r))).elim
      exact (hz ((sel _).mpr ⟨w,eq,rfl⟩)).elim
    refine ⟨w,p,fun e => ne (congrArg Sum.inr e.symm),?_⟩
    rintro rfl
    have eq := (legal.pairing l hl _ (lk w)).unique r (legal.endpoints l hl _ _ p0).2.2.2
    cases eq
  obtain ⟨y,yx⟩ := (by decide : ∀ x : FiveIndex, ∃ y, y ≠ x) x
  obtain ⟨z,p1,zy,zx⟩ := next y yx
  obtain ⟨u,ux,uy,uz⟩ := (by decide : ∀ x y z : FiveIndex, ∃ u, u ≠ x ∧ u ≠ y ∧ u ≠ z) x y z
  obtain ⟨v,p2,vu,vx⟩ := next u ux
  have vy : v ≠ y := by
    rintro rfl
    exact uz (Sum.inr.inj ((legal.pairing l hl _ (lk v)).unique (legal.endpoints l hl _ _ p2).2.2.2 p1))
  have vz : v ≠ z := by
    rintro rfl
    exact uy (Sum.inr.inj ((legal.pairing l hl _ (lk v)).unique
      (legal.endpoints l hl _ _ p2).2.2.2 (legal.endpoints l hl _ _ p1).2.2.2))
  let f (k : FiveIndex) := if k = 0 then x else if k = 1 then y else
    if k = 2 then z else if k = 3 then u else v
  have inj : Function.Injective f := by
    intro k j eq
    fin_cases k <;> fin_cases j <;> simp [f] at eq ⊢ <;> solve
      | contradiction
      | exact absurd eq.symm (by assumption)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),p0,p1,p2⟩
end Octagon


/- Pairs which admit light traces on both shores will be called mixed.
The argument below reduces the global contradiction to Minor.Local. -/
namespace Minor
open Classical Finset
abbrev V := Fin 5
abbrev I := Fin 4
variable {R : I → V → V → Prop} {a b c d p q : V} {i j : I}

def Both (R : I → V → V → Prop) (i j : I) (a b : V) := R i a b ∧ R j a b
lemma touch (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (pq : p ≠ q) : p = a ∨ p = b ∨ p = c ∨ p = d ∨ q = a ∨ q = b ∨ q = c ∨ q = d := by
  by_contra! h
  obtain ⟨pa,pb,pc,pd,qa,qb,qc,qd⟩ := h
  have big := card_le_univ ({p,q,a,b,c,d} : Finset V)
  simp [pq,pa,pb,pc,pd,qa,qb,qc,qd,ab,ac,ad,bc,bd,cd,V] at big

def Has (R : I → V → V → Prop) (a b : V) := ∃ k, R k a b
def Apart (a b c d : V) := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
def Active (R : I → V → V → Prop) (i : I) := ∃ x y, R i x y

lemma fifth (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ e : V, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e := by
  let S : Finset V := {a,b,c,d}
  have four : S.card = 4 := by simp [S,ab,ac,ad,bc,bd,cd]
  have ne : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl,four]; decide)
  obtain ⟨e,he⟩ := ne
  simp only [S,mem_compl,mem_insert,mem_singleton,not_or] at he
  exact ⟨e,Ne.symm he.1,Ne.symm he.2.1,Ne.symm he.2.2.1,Ne.symm he.2.2.2⟩

structure Basic (R : I → V → V → Prop) : Prop where
  ne : ∀ {i a b}, R i a b → a ≠ b
  sym : ∀ {i a b}, R i a b → R i b a
  square : ∀ {i a b}, R i a b → ∃ p q, p ≠ b ∧ q ≠ a ∧ R i a p ∧ R i p q ∧ R i b q
  many : ∀ i j, i ≠ j → Active R i ∨ Active R j

variable {P : I → V → V → Prop}
lemma Basic.meet (h : Basic R) (g : Basic P) (hi : Active R i) (hj : Active P j) :
    ∃ a b, R i a b ∧ P j a b := by
  obtain ⟨a,b,ab⟩ := hi
  obtain ⟨c,d,cb,da,ac,cd,bd⟩ := h.square ab
  obtain ⟨e,ae,be,ce,de⟩ := fifth (h.ne ab) (h.ne ac) da.symm cb.symm (h.ne bd) (h.ne cd)
  by_contra no
  have avoids {x y} (l : R i x y) (r : P j x y) : False := no ⟨x,y,l,r⟩
  have two {x u v w z : V} (xu : R i x u) (xv : R i x v)
      (uv : u ≠ v) (xw : x ≠ w) (uw : u ≠ w) (vw : v ≠ w)
      (xe : x ≠ e) (ue : u ≠ e) (ve : v ≠ e) (we : w ≠ e)
      (t : P j x z) (ze : z ≠ e) : z = w := by
    rcases touch (h.ne xu) (h.ne xv) xw uv uw vw ze with r|r|r|r|r|r|r|r
    · exact (g.ne t r.symm).elim
    · exact (avoids xu (r ▸ t)).elim
    · exact (avoids xv (r ▸ t)).elim
    · exact r
    · exact (xe r.symm).elim
    · exact (ue r.symm).elim
    · exact (ve r.symm).elim
    · exact (we r.symm).elim
  have only {x z w : V} (xz : P j x z) (xw : P j x w)
      (xe : x ≠ e) (ze : z ≠ e) (we : w ≠ e) : z = w := by
    rcases touch (h.ne ab) (h.ne ac) da.symm cb.symm (h.ne bd) (h.ne cd) xe with
      r|r|r|r|r|r|r|r
    · subst x
      have u := fun {y} => @two a b c d y ab ac cb.symm da.symm (h.ne bd) (h.ne cd) ae be ce de
      exact (u xz ze).trans (u xw we).symm
    · subst x
      have u := fun {y} => @two b a d c y (h.sym ab) bd da.symm cb.symm (h.ne ac) (h.ne cd).symm be ae de ce
      exact (u xz ze).trans (u xw we).symm
    · subst x
      have u := fun {y} => @two c a d b y (h.sym ac) cd da.symm cb (h.ne ab) (h.ne bd).symm ce ae de be
      exact (u xz ze).trans (u xw we).symm
    · subst x
      have u := fun {y} => @two d b c a y (h.sym bd) (h.sym cd) cb.symm da (h.ne ab).symm (h.ne ac).symm de be ce ae
      exact (u xz ze).trans (u xw we).symm
    · exact (ae r.symm).elim
    · exact (be r.symm).elim
    · exact (ce r.symm).elim
    · exact (de r.symm).elim
  obtain ⟨x,y,xy⟩ := hj
  obtain ⟨u,v,uy,vx,xu,uv,yv⟩ := g.square xy
  by_cases t : x = e
  · subst x
    exact uy (only (g.sym uv) (g.sym yv) vx (g.ne xu).symm (g.ne xy).symm)
  by_cases l : y = e
  · subst y
    exact vx (only uv (g.sym xu) uy (g.ne yv).symm t)
  by_cases g : u = e
  · subst u
    exact vx (only yv (g.sym xy) l (g.ne uv).symm t)
  exact uy (only xu xy t g l)

def Mix (R P : I → V → V → Prop) (x y : V) := Has R x y ∧ Has P x y
noncomputable def colors (R : I → V → V → Prop) (x y : V) :=
  univ.filter (fun k => R k x y)

structure Side (R P : I → V → V → Prop) (x y : V) : Prop where
  two : (colors R x y).card = 2
  three : 3 ≤ (colors P x y).card
  near : ∀ z w, Apart x y z w → z ≠ w → 3 ≤ (colors P z w).card
  extra : ∀ z w, Apart x y z w → z ≠ w → ¬Has R z w →
    ∃ p q, p ≠ q ∧ Apart z w p q ∧ ¬Has R p q
  mate : ∀ i j, i ≠ j → Both R i j x y →
    ∃ z w, Apart x y z w ∧ Both R (i+2) (j+2) z w

def Local (R P : I → V → V → Prop) :=
  ∀ x y, Mix R P x y → Side R P x y ∨ Side P R x y

lemma bridgePair (a b c d : V) (near : ¬Apart a b c d) :
    ∃ p q, p ≠ q ∧ Apart a b p q ∧ Apart c d p q := by
  let T : Finset V := {a,b,c,d}
  have sm : T.card ≤ 3 := by
    unfold T
    have q := card_insert_le c ({d} : Finset V)
    rw [card_singleton] at q
    have q' := card_insert_le b ({c,d} : Finset V)
    have q'' := card_insert_le a ({b,c,d} : Finset V)
    by_cases h : a ∈ ({b,c,d} : Finset V)
    · rw [insert_eq_of_mem h];omega
    by_cases k : b ∈ ({c,d} : Finset V)
    · rw [insert_eq_of_mem k] at q''
      rw [insert_eq_of_mem k];omega
    simp only [mem_insert,mem_singleton,not_or] at h k
    exact (near ⟨h.2.1,h.2.2,k.1,k.2⟩).elim
  have two : 1 < Tᶜ.card := by rw [card_compl,Fintype.card_fin];omega
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp two
  simp only [T,mem_compl,mem_insert,mem_singleton,not_or] at hp hq
  exact ⟨p,q,pq,⟨Ne.symm hp.1,Ne.symm hq.1,Ne.symm hp.2.1,Ne.symm hq.2.1⟩,
    Ne.symm hp.2.2.1,Ne.symm hq.2.2.1,Ne.symm hp.2.2.2,Ne.symm hq.2.2.2⟩
lemma enough {R : I → V → V → Prop} (t : 3 ≤ (colors R a b).card) : Has R a b := by
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (colors R a b).card by omega)
  exact ⟨k,(Finset.mem_filter.mp hk).2⟩

lemma consistent (g : Basic R) (loc : Local R P)
    (u : Side R P a b) (v : Side P R c d) : False := by
  by_cases q : Apart a b c d
  · have ne := (enough v.three).elim fun _ e => g.ne e
    have := u.near c d q ne
    have := v.two
    omega
  obtain ⟨p,q',pq,l,r⟩ := bridgePair a b c d q
  have t := u.near _ _ l pq
  have s := v.near _ _ r pq
  rcases loc p q' ⟨enough s,enough t⟩ with w|w <;> have := w.two <;> omega

lemma orient (g : Basic R) (h : Basic P) (loc : Local R P) :
    (∃ x y, Mix R P x y) ∧
    ((∀ x y, Mix R P x y → Side R P x y) ∨ (∀ x y, Mix P R x y → Side P R x y)) := by
  have active {Q} (s : Basic Q) : ∃ k, Active Q k := by
    rcases s.many 0 1 (by decide) with a|a <;> exact ⟨_,a⟩
  obtain ⟨k,hk⟩ := active g
  obtain ⟨l,hl⟩ := active h
  obtain ⟨x,y,u,v⟩ := g.meet h hk hl
  have z : Mix R P x y := ⟨⟨k,u⟩,⟨l,v⟩⟩
  refine ⟨⟨x,y,z⟩,?_⟩
  rcases loc x y z with win|win
  · exact Or.inl fun a b m => (loc a b m).resolve_right (consistent g loc win)
  exact Or.inr fun a b m => (loc a b ⟨m.2,m.1⟩).resolve_left fun t => consistent g loc t win

lemma Basic.hit (g : Basic R) (two : (colors R a b).card = 2) :
    ∃ k, ¬ R k a b ∧ Active R k := by
  have h : 1 < (colors R a b)ᶜ.card := by rw [card_compl,two];decide
  obtain ⟨k,hk,l,hl,ne⟩ := one_lt_card.mp h
  rcases g.many k l ne with t|t
  · exact ⟨k,fun e => mem_compl.mp hk (mem_filter.mpr ⟨mem_univ _,e⟩),t⟩
  exact ⟨l,fun e => mem_compl.mp hl (mem_filter.mpr ⟨mem_univ _,e⟩),t⟩

lemma pairAt (two : (colors R a b).card = 2) : ∃ i j, i ≠ j ∧ R i a b ∧ R j a b := by
  obtain ⟨k,hk,l,hl,ne⟩ := one_lt_card.mp (show 1 < (colors R a b).card by omega)
  exact ⟨k,l,ne,(mem_filter.mp hk).2,(mem_filter.mp hl).2⟩
end Minor

namespace Octagon
open Classical
lemma light_basic {d : Book} (law : Legal d) (many : Many d) : Minor.Basic (light d) := by
  constructor
  · rintro i a b ⟨_,_,_,_,_,_,_,_,ab,_⟩
    exact ab
  · rintro i a b ⟨l,p,q,h,u,x,y,ap,ab,aq,pb,pq,bq⟩
    exact ⟨l,q,p,h,u,y,x,bq,ab.symm,pb.symm,aq.symm,pq.symm,ap⟩
  · rintro i a b ⟨l,p,q,h,u,x,y,ap,ab,aq,pb,pq,bq⟩
    have z := (law.endpoints _ h _ _ x).2.2.2
    have w := (law.endpoints _ h _ _ y).2.2.2
    exact ⟨q,p,bq.symm,ap.symm,⟨l,p,b,h,u,x,w,ap,aq,ab,pq,pb,bq.symm⟩,
      ⟨l,b,a,h,u,w,z,bq.symm,pq.symm,aq.symm,pb.symm,ab.symm,ap.symm⟩,
      ⟨l,q,a,h,u,y,z,bq,pb.symm,ab.symm,pq.symm,aq.symm,ap.symm⟩⟩
  · intro i j ij
    obtain ⟨a,t,l,hl,sel⟩ := many i j ij
    have use : ∀ z, l.use z ↔ ∃ b, b ≠ a ∧ z = .inl b := by rw [sel];simp
    obtain ⟨f,_,p,q⟩ := arrangeFive law hl a use
    have ok : Minor.Active (light d) a :=
      ⟨f 1,f 3,l,f 2,f 4,hl,use,p,q,f.injective.ne (by decide),f.injective.ne (by decide),
        f.injective.ne (by decide),f.injective.ne (by decide),f.injective.ne (by decide),
        f.injective.ne (by decide)⟩
    rcases t with rfl|rfl
    · exact Or.inl ok
    · exact Or.inr ok
end Octagon

namespace Minor
open Classical Finset

def Pattern : Prop :=
∃ (R : Fin 4 → Fin 5 → Fin 5 → Prop) (M : Fin 5 → Fin 5 → Prop),
    let A i := ∃ x y, R i x y
    let B x y := ∃ i, R i x y
    let D (a b c d : Fin 5) := a≠c ∧ a≠d ∧ b≠c ∧ b≠d
    (∀ i a b, R i a b → a≠b ∧ R i b a ∧
      ∃ p q, p≠b ∧ q≠a ∧ R i a p ∧ R i p q ∧ R i b q) ∧
    (∃ x y, M x y) ∧ (∀ i j, i≠j → A i ∨ A j) ∧
    (∀ x y, M x y → M y x ∧ B x y ∧ (∃ k, ¬R k x y ∧ A k) ∧
      (∃ i j, i≠j ∧ R i x y ∧ R j x y) ∧ #(univ.filter fun k => R k x y) ≤ 2) ∧
    (∀ a b c d, M a b → D a b c d → B c d → M c d) ∧
    (∀ a b c d, M a b → D a b c d → c≠d → ¬B c d →
      ∃ p q, p≠q ∧ D c d p q ∧ ¬B p q) ∧
    ∀ i j x y, i≠j → M x y → R i x y → R j x y →
      ∃ z w, D x y z w ∧ R (i+2) z w ∧ R (j+2) z w
lemma pattern {R P : I → V → V → Prop} (g : Basic R) (h : Basic P)
    (somePair : ∃ x y, Mix R P x y) (win : ∀ x y, Mix R P x y → Side R P x y) :
    Pattern := by
  refine ⟨R,Mix R P,?_,somePair,g.many,?_,?_,?_,?_⟩
  · exact fun _ _ _ e => ⟨g.ne e,g.sym e,g.square e⟩
  · intro x y t
    have two := (win x y t).two
    have rev : Mix R P y x := ⟨t.1.elim fun _ e => ⟨_,g.sym e⟩,t.2.elim fun _ e => ⟨_,h.sym e⟩⟩
    exact ⟨rev,t.1,g.hit two,pairAt two,two.le⟩
  · intro x y z w t sep u
    exact ⟨u,enough ((win _ _ t).near _ _ sep (u.elim fun _ e => g.ne e))⟩
  · exact fun _ _ _ _ t => (win _ _ t).extra _ _
  exact fun _ _ _ _ ne t l r => (win _ _ t).mate _ _ ne ⟨l,r⟩
end Minor

namespace Palette
open Classical Finset
abbrev V := Fin 5
abbrev I := Fin 4
variable {R : I → V → V → Prop} {a b c d p q : V} {i j : I}

/-- Each side of a square is in a square of its own color.
There is capacity for only two colors on any edge. -/
structure Layers (R : I → V → V → Prop) : Prop where
  ne : ∀ {i a b}, R i a b → a ≠ b
  sym : ∀ {i a b}, R i a b → R i b a
  square : ∀ {i a b}, R i a b → ∃ p q, p ≠ b ∧ q ≠ a ∧ R i a p ∧ R i p q ∧ R i b q
  cap : ∀ a b, (univ.filter fun k => R k a b).card ≤ 2

def Both (R : I → V → V → Prop) (i j : I) (a b : V) := R i a b ∧ R j a b
lemma Both.rev (h : Layers R) (u : Both R i j a b) : Both R i j b a :=
  ⟨h.sym u.1,h.sym u.2⟩

lemma Layers.noThird (h : Layers R) {k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : Both R i j a b) (v : R k a b) : False := by
  have sub : ({i,j,k} : Finset I) ⊆ univ.filter (fun t => R t a b) :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,u.1⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,u.2⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,v⟩)))
  have := (card_le_card sub).trans (h.cap a b)
  simp [ij,ik,jk] at this

/-- At a vertex of all four colors each color has degree exactly two. -/
lemma Layers.rigid (h : Layers R) (all : ∀ k, ∃ z, R k a z)
    (ab : R i a b) (ac : R i a c) (ad : R i a d) (bc : b ≠ c) (bd : b ≠ d) : c = d := by
  let D (k : I) := univ.filter (R k a)
  have low (k) : 2 ≤ (D k).card := by
    obtain ⟨z,e⟩ := all k
    obtain ⟨x,_,xz,_,u,_⟩ := h.square e
    have sub : ({x,z} : Finset V) ⊆ D k := insert_subset (mem_filter.mpr ⟨mem_univ _,u⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact (card_pair xz).symm.le.trans (card_le_card sub)
  have cap : ∑ k, (D k).card ≤ 8 := by
    unfold D
    simp only [card_filter]
    rw [sum_comm]
    have atSelf : (∑ k, if R k a a then 1 else 0 : ℕ) = 0 :=
      sum_eq_zero fun k _ => if_neg (fun e => h.ne e rfl)
    rw [← sum_erase_add _ _ (mem_univ a),atSelf,add_zero]
    calc
      _ ≤ ∑ _x ∈ univ.erase a, (2 : ℕ) := by
        apply sum_le_sum
        intro x _
        rw [← card_filter]
        exact h.cap a x
      _ = 8 := by simp [V]
  have rest : 6 ≤ ∑ k ∈ univ.erase i, (D k).card := by
    calc
      6 = ∑ _k ∈ univ.erase i, (2 : ℕ) := by simp [I]
      _ ≤ _ := sum_le_sum fun k _ => low k
  rw [← sum_erase_add _ _ (mem_univ i)] at cap
  by_contra cd
  have sub : ({b,c,d} : Finset V) ⊆ D i :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,ab⟩)
      (insert_subset (mem_filter.mpr ⟨mem_univ _,ac⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ad⟩)))
  have t := card_le_card sub
  rw [card_insert_of_notMem (by simp [bc,bd]),card_pair cd] at t
  omega

lemma touch (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (pq : p ≠ q) : p = a ∨ p = b ∨ p = c ∨ p = d ∨ q = a ∨ q = b ∨ q = c ∨ q = d := by
  by_contra! h
  obtain ⟨pa,pb,pc,pd,qa,qb,qc,qd⟩ := h
  have big := card_le_univ ({p,q,a,b,c,d} : Finset V)
  simp [pq,pa,pb,pc,pd,qa,qb,qc,qd,ab,ac,ad,bc,bd,cd,V] at big

abbrev Red (R : I → V → V → Prop) := Both R 0 2
abbrev Blue (R : I → V → V → Prop) := Both R 1 3

lemma avoid (h : Layers R) (u : Red R a b) (v : Blue R a b) : False :=
  h.noThird (by decide : (0:I) ≠ 2) (by decide : (0:I) ≠ 1) (by decide) u v.1

lemma full (u : Red R c d) (v : Blue R c a) : ∀ k, ∃ z, R k c z := by
  intro k
  fin_cases k
  · exact ⟨_,u.1⟩
  · exact ⟨_,v.1⟩
  · exact ⟨_,u.2⟩
  · exact ⟨_,v.2⟩

/-- A square on ab must visit c or d, and then must pass through cd. -/
lemma cross (h : Layers R) (ab : R i a b) (cd : R i c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (no : ¬ R i a c) (fc : ∀ k, ∃ z, R k c z) (fd : ∀ k, ∃ z, R k d z) :
    R i a d ∧ R i b c := by
  obtain ⟨p,q,pb,qa,ap,pq,bq⟩ := h.square ab
  have ap' := h.ne ap
  have bq' := h.ne bq
  have pq' := h.ne pq
  have pc : p ≠ c := fun e => no (e ▸ ap)
  have pd (e : p = d) : R i a d ∧ R i b c := by
    subst p
    have qc := h.rigid fd (h.sym ap) pq (h.sym cd) qa.symm ac
    exact ⟨ap,qc ▸ bq⟩
  have qc (e : q = c) : R i a d ∧ R i b c := by
    subst q
    have eq := h.rigid fc (h.sym bq) (h.sym pq) cd pb.symm bd
    exact ⟨eq ▸ ap,bq⟩
  rcases touch (h.ne ab) ac ad bc bd (h.ne cd) pq' with e|e|e|e|e|e|e|e
  · exact (ap' e.symm).elim
  · exact (pb e).elim
  · exact (pc e).elim
  · exact pd e
  · exact (qa e).elim
  · exact (bq' e.symm).elim
  · exact qc e
  · subst q
    exact (pc (h.rigid fd (h.sym bq) (h.sym pq) (h.sym cd) pb.symm bc)).elim

lemma blocked (h : Layers R) (ab : Red R a b) (cd : Red R c d)
    (ac : Blue R a c) (dp : Blue R d p)
    (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : False := by
  have ca := ac.rev h
  have fc := full cd ca
  have fd := full (cd.rev h) dp
  have na := h.ne ac.1
  have z := cross h ab.1 cd.1 na ad bc bd
    (fun e => h.noThird (by decide : (1:I) ≠ 3) (by decide : (1:I) ≠ 0) (by decide) ac e) fc fd
  have t := cross h ab.2 cd.2 na ad bc bd
    (fun e => h.noThird (by decide : (1:I) ≠ 3) (by decide : (1:I) ≠ 2) (by decide) ac e) fc fd
  have out {x y} (r : Red R x y) : ¬ R 1 x y :=
    fun e => h.noThird (by decide : (0:I) ≠ 2) (by decide : (0:I) ≠ 1) (by decide) r e
  obtain ⟨u,v,uc,va,au,uv,cv⟩ := h.square ac.1
  rcases touch (h.ne ab.1) na ad bc bd (h.ne cd.1) (h.ne uv) with e|e|e|e|e|e|e|e
  · exact h.ne au e.symm
  · exact out ab (e ▸ au)
  · exact uc e
  · exact out ⟨z.1,t.1⟩ (e ▸ au)
  · exact va e
  · exact out ⟨h.sym z.2,h.sym t.2⟩ (e ▸ cv)
  · exact h.ne cv e.symm
  · exact out cd (e ▸ cv)

def Mates (R : I → V → V → Prop) (i j : I) :=
  ∀ x y, Both R i j x y → ∃ z w,
    x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ Both R i j z w

lemma bridge (h : Layers R) (mate : Mates R 1 3) (ab : Red R a b) (cd : Red R c d)
    (ac : Blue R a c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) : False := by
  obtain ⟨u,v,au,av,cu,cv,uv⟩ := mate _ _ ac
  rcases touch (h.ne ab.1) (h.ne ac.1) ad bc bd (h.ne cd.1) (h.ne uv.1) with e|e|e|e|e|e|e|e
  · exact au e.symm
  · exact blocked h cd ab (ac.rev h) (e ▸ uv) bc.symm ad.symm bd.symm
  · exact cu e.symm
  · exact blocked h ab cd ac (e ▸ uv) ad bc bd
  · exact av e.symm
  · exact blocked h cd ab (ac.rev h) (e ▸ uv.rev h) bc.symm ad.symm bd.symm
  · exact cv e.symm
  · exact blocked h ab cd ac (e ▸ uv.rev h) ad bc bd

lemma noInside (h : Layers R) (mate : Mates R 1 3) (ab : Red R a b) (cd : Red R c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (pq : Blue R p q) (hp : p = a ∨ p = b ∨ p = c ∨ p = d)
    (hq : q = a ∨ q = b ∨ q = c ∨ q = d) : False := by
  have aux {a b c d t : V} (u : Red R a b) (v : Red R c d)
      (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
      (at' : Blue R a t) (ht : t = a ∨ t = b ∨ t = c ∨ t = d) : False := by
    rcases ht with rfl|rfl|rfl|rfl
    · exact h.ne at'.1 rfl
    · exact avoid h u at'
    · exact bridge h mate u v at' ad bc bd
    · exact bridge h mate u (v.rev h) at' ac bd bc
  rcases hp with rfl|rfl|rfl|rfl
  · exact aux ab cd ac ad bc bd pq hq
  · exact aux (ab.rev h) cd bc bd ac ad pq (by rw [or_left_comm]; exact hq)
  · exact aux cd ab ac.symm bc.symm ad.symm bd.symm pq
      (by simpa only [or_assoc,or_left_comm,or_comm] using hq)
  · exact aux (cd.rev h) ab ad.symm bd.symm ac.symm bc.symm pq
      (by simpa only [or_assoc,or_left_comm,or_comm] using hq)

theorem impossible (h : Layers R)
    (mr : Mates R 0 2) (mb : Mates R 1 3)
    (red : ∃ a b, Red R a b) (blue : ∃ p q, Blue R p q) : False := by
  obtain ⟨a,b,ab⟩ := red
  obtain ⟨p,q,pq⟩ := blue
  obtain ⟨c,d,ac,ad,bc,bd,cd⟩ := mr _ _ ab
  obtain ⟨u,v,pu,pv,qu,qv,uv⟩ := mb _ _ pq
  let In (z : V) := z = a ∨ z = b ∨ z = c ∨ z = d
  have out {x y : V} (xy : Blue R x y) : ¬ In x ∨ ¬ In y := by
    by_cases z : In x
    · exact Or.inr (noInside h mb ab cd ac ad bc bd xy z)
    exact Or.inl z
  have force {x y : V} (ne : x ≠ y) (l : ¬ In x) (r : ¬ In y) : False := by
    have m := touch (h.ne ab.1) ac ad bc bd (h.ne cd.1) ne
    rw [← or_assoc,← or_assoc,← or_assoc] at m
    exact l (by simpa only [In,or_assoc] using m.resolve_right r)
  rcases out pq with l|l <;> rcases out uv with r|r
  · exact force pu l r
  · exact force pv l r
  · exact force qu l r
  · exact force qv l r

def Has (R : I → V → V → Prop) (a b : V) := ∃ k, R k a b
def Apart (a b c d : V) := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
variable {M : V → V → Prop} {e : V}

/-- M denotes the edges in the support of both shores. -/
structure Overlap (R : I → V → V → Prop) (M : V → V → Prop) : Prop where
  ne : ∀ {i a b}, R i a b → a ≠ b
  sym : ∀ {i a b}, R i a b → R i b a
  square : ∀ {i a b}, R i a b → ∃ p q, p ≠ b ∧ q ≠ a ∧ R i a p ∧ R i p q ∧ R i b q
  rev : ∀ {a b}, M a b → M b a
  sub : ∀ {a b}, M a b → Has R a b
  hit : ∀ {a b}, M a b → ∃ k, ¬ R k a b ∧ ∃ x y, R k x y
  near : ∀ {a b c d}, M a b → Apart a b c d → Has R c d → M c d
  extra : ∀ {a b c d}, M a b → Apart a b c d → c ≠ d → ¬ Has R c d →
    ∃ p q, p ≠ q ∧ Apart c d p q ∧ ¬ Has R p q

lemma Overlap.turn (h : Overlap R M) (u : Has R a b) : Has R b a :=
  u.elim fun k t => ⟨k,h.sym t⟩
lemma Overlap.dist (h : Overlap R M) (u : M a b) : a ≠ b :=
  (h.sub u).elim fun _ t => h.ne t

lemma fifth (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ e : V, a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e := by
  let S : Finset V := {a,b,c,d}
  have four : S.card = 4 := by simp [S,ab,ac,ad,bc,bd,cd]
  have ne : Sᶜ.Nonempty := card_pos.mp (by rw [card_compl,four]; decide)
  obtain ⟨e,he⟩ := ne
  simp only [S,mem_compl,mem_insert,mem_singleton,not_or] at he
  exact ⟨e,Ne.symm he.1,Ne.symm he.2.1,Ne.symm he.2.2.1,Ne.symm he.2.2.2⟩

lemma Overlap.missing (h : Overlap R M)
    (x : M a b) (y : M c d) (crossed : Has R a c) (single : ¬ M a c)
    (sep : Apart a b c d) (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (de : d ≠ e) :
    ¬ Has R b e ∧ ¬ Has R a d := by
  obtain ⟨ac,ad,bc,bd⟩ := sep
  have ab := h.dist x
  have cd := h.dist y
  have dis : Apart c d b e := ⟨bc.symm,ce,bd.symm,de⟩
  have off : ¬ Has R b e := fun t =>
    single (h.near (h.near y dis t) ⟨ab.symm,bc,ae.symm,ce.symm⟩ crossed)
  obtain ⟨p,q,pq,⟨bp,bq,ep,eq⟩,no⟩ := h.extra y dis be off
  have list (z : V) (bz : b ≠ z) (ez : e ≠ z) : z = a ∨ z = c ∨ z = d := by
    rcases touch ab ac ad bc bd cd ez.symm with u|u|u|u|u|u|u|u
    · exact Or.inl u
    · exact (bz u.symm).elim
    · exact Or.inr (Or.inl u)
    · exact Or.inr (Or.inr u)
    · exact (ae u.symm).elim
    · exact (be u.symm).elim
    · exact (ce u.symm).elim
    · exact (de u.symm).elim
  refine ⟨off,fun z => no ?_⟩
  have l := list p bp ep
  have r := list q bq eq
  have t := h.sub y
  rcases l with rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl <;>
    first | exact (pq rfl).elim | assumption | exact h.turn crossed | exact h.turn z | exact h.turn t

lemma Overlap.squareHit (h : Overlap R M) (bd : b ≠ d)
    (active : ∃ x y, R i x y) (off : ∀ x, ¬ R i b x) (away : ∀ x, ¬ R i d x) : False := by
  obtain ⟨x,y,xy⟩ := active
  obtain ⟨u,v,uy,vx,xu,uv,yv⟩ := h.square xy
  rcases touch (h.ne xy) (h.ne xu) vx.symm uy.symm (h.ne yv) (h.ne uv) bd with
    e|e|e|e|e|e|e|e
  · exact off _ (e.symm ▸ xy)
  · exact off _ (e.symm ▸ h.sym xy)
  · exact off _ (e.symm ▸ uv)
  · exact off _ (e.symm ▸ h.sym uv)
  · exact away _ (e.symm ▸ xy)
  · exact away _ (e.symm ▸ h.sym xy)
  · exact away _ (e.symm ▸ uv)
  · exact away _ (e.symm ▸ h.sym uv)

lemma Overlap.prune (h : Overlap R M) (ab : a ≠ b) (cd : c ≠ d)
    (sep : Apart a b c d) (ae : a ≠ e) (be : b ≠ e) (ce : c ≠ e) (de : d ≠ e)
    (na : ¬ R i b a) (nc : ¬ R i b c) (ne : ¬ R i b e) : ∀ z, ¬ R i b z := by
  have only (z) (t : R i b z) : z = d := by
    rcases touch ab sep.1 sep.2.1 sep.2.2.1 sep.2.2.2 cd
        (show z ≠ e from fun eq => ne (eq ▸ t)) with u|u|u|u|u|u|u|u
    · exact (na (u ▸ t)).elim
    · exact (h.ne t u.symm).elim
    · exact (nc (u ▸ t)).elim
    · exact u
    · exact (ae u.symm).elim
    · exact (be u.symm).elim
    · exact (ce u.symm).elim
    · exact (de u.symm).elim
  intro z t
  obtain ⟨w,_,wz,_,bw,_⟩ := h.square t
  exact wz ((only _ bw).trans (only _ t).symm)

lemma Overlap.joined (h : Overlap R M) (x : M a b) (y : M c d)
    (sep : Apart a b c d) (crossed : Has R a c) : M a c := by
  by_contra single
  obtain ⟨ae',ae,be,ce,de⟩ := fifth (h.dist x) sep.1 sep.2.1 sep.2.2.1 sep.2.2.2 (h.dist y)
  obtain ⟨noBE,noAD⟩ := h.missing x y crossed single sep ae be ce de
  have swap : Apart c d a b := ⟨sep.1.symm,sep.2.2.1.symm,sep.2.1.symm,sep.2.2.2.symm⟩
  obtain ⟨noDE,noCB⟩ := h.missing y x (h.turn crossed)
    (fun z => single (h.rev z)) swap ce de ae be
  obtain ⟨k,off,active⟩ := h.hit x
  have u := h.prune (h.dist x) (h.dist y) sep ae be ce de (fun f => off (h.sym f))
    (fun f => noCB ⟨k,h.sym f⟩) (fun f => noBE ⟨k,f⟩)
  -- A square cannot use d if both b and the other two neighbors are absent.
  have v : ∀ z, ¬ R k d z := by
    exact h.prune sep.2.1 sep.2.2.1 ⟨h.dist x,sep.1,sep.2.2.2.symm,(h.dist y).symm⟩
      ae de be ce (fun f => noAD ⟨k,h.sym f⟩) (fun f => u _ (h.sym f)) (fun f => noDE ⟨k,f⟩)
  exact h.squareHit sep.2.2.2 active u v

lemma Overlap.allMixed (h : Overlap R M) (x : M a b) (y : M c d)
    (sep : Apart a b c d) (edge : Has R p q) : M p q := by
  obtain ⟨ac,ad,bc,bd⟩ := sep
  have aux {a b p q} (x : M a b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
      (edge : Has R a q) (_ : p = a) : M a q := by
    by_cases qc : q = c
    · subst q
      exact h.joined x y ⟨ac,ad,bc,bd⟩ edge
    by_cases qd : q = d
    · subst q
      exact h.joined x (h.rev y) ⟨ad,ac,bd,bc⟩ edge
    exact h.near y ⟨ac.symm,Ne.symm qc,ad.symm,Ne.symm qd⟩ edge
  by_cases ap : a = p
  · subst p
    exact aux x ac ad bc bd edge rfl
  by_cases aq : a = q
  · subst q
    exact h.rev (aux x ac ad bc bd (h.turn edge) rfl)
  by_cases bp : b = p
  · subst p
    exact aux (h.rev x) bc bd ac ad edge rfl
  by_cases bq : b = q
  · subst q
    exact h.rev (aux (h.rev x) bc bd ac ad (h.turn edge) rfl)
  exact h.near x ⟨ap,aq,bp,bq⟩ edge

def Active (R : I → V → V → Prop) (i : I) := ∃ x y, R i x y

lemma Overlap.meet (h : Overlap R M) (hi : Active R i) (hj : Active R j) :
    ∃ a b, Both R i j a b := by
  obtain ⟨a,b,ab⟩ := hi
  obtain ⟨c,d,cb,da,ac,cd,bd⟩ := h.square ab
  obtain ⟨e,ae,be,ce,de⟩ := fifth (h.ne ab) (h.ne ac) da.symm cb.symm (h.ne bd) (h.ne cd)
  by_contra no
  have avoids {x y} (l : R i x y) (r : R j x y) : False := no ⟨x,y,l,r⟩
  have two {x u v w z : V} (xu : R i x u) (xv : R i x v)
      (uv : u ≠ v) (xw : x ≠ w) (uw : u ≠ w) (vw : v ≠ w)
      (xe : x ≠ e) (ue : u ≠ e) (ve : v ≠ e) (we : w ≠ e)
      (t : R j x z) (ze : z ≠ e) : z = w := by
    rcases touch (h.ne xu) (h.ne xv) xw uv uw vw ze with r|r|r|r|r|r|r|r
    · exact (h.ne t r.symm).elim
    · exact (avoids xu (r ▸ t)).elim
    · exact (avoids xv (r ▸ t)).elim
    · exact r
    · exact (xe r.symm).elim
    · exact (ue r.symm).elim
    · exact (ve r.symm).elim
    · exact (we r.symm).elim
  have only {x z w : V} (xz : R j x z) (xw : R j x w)
      (xe : x ≠ e) (ze : z ≠ e) (we : w ≠ e) : z = w := by
    rcases touch (h.ne ab) (h.ne ac) da.symm cb.symm (h.ne bd) (h.ne cd) xe with
      r|r|r|r|r|r|r|r
    · subst x
      have u := fun {y} => @two a b c d y ab ac cb.symm da.symm (h.ne bd) (h.ne cd) ae be ce de
      exact (u xz ze).trans (u xw we).symm
    · subst x
      have u := fun {y} => @two b a d c y (h.sym ab) bd da.symm cb.symm (h.ne ac) (h.ne cd).symm be ae de ce
      exact (u xz ze).trans (u xw we).symm
    · subst x
      have u := fun {y} => @two c a d b y (h.sym ac) cd da.symm cb (h.ne ab) (h.ne bd).symm ce ae de be
      exact (u xz ze).trans (u xw we).symm
    · subst x
      have u := fun {y} => @two d b c a y (h.sym bd) (h.sym cd) cb.symm da (h.ne ab).symm (h.ne ac).symm de be ce ae
      exact (u xz ze).trans (u xw we).symm
    · exact (ae r.symm).elim
    · exact (be r.symm).elim
    · exact (ce r.symm).elim
    · exact (de r.symm).elim
  obtain ⟨x,y,xy⟩ := hj
  obtain ⟨u,v,uy,vx,xu,uv,yv⟩ := h.square xy
  by_cases t : x = e
  · subst x
    exact uy (only (h.sym uv) (h.sym yv) vx (h.ne xu).symm (h.ne xy).symm)
  by_cases l : y = e
  · subst y
    exact vx (only uv (h.sym xu) uy (h.ne yv).symm t)
  by_cases g : u = e
  · subst u
    exact vx (only yv (h.sym xy) l (h.ne uv).symm t)
  exact uy (only xu xy t g l)

/-- The four local properties of a mixed pair suffice, with no case table
for the possible unions of squares or the patterns of active colors. -/
theorem obstruction (h : Overlap R M) (mix : ∃ a b, M a b)
    (many : ∀ i j, i ≠ j → Active R i ∨ Active R j)
    (pair : ∀ x y, M x y → ∃ i j, i ≠ j ∧ Both R i j x y)
    (cap : ∀ x y, M x y → (univ.filter fun k => R k x y).card ≤ 2)
    (mate : ∀ i j x y, i ≠ j → M x y → Both R i j x y →
      ∃ z w, Apart x y z w ∧ Both R (i+2) (j+2) z w) : False := by
  obtain ⟨a,b,x⟩ := mix
  obtain ⟨i,j,ne,both⟩ := pair a b x
  obtain ⟨c,d,sep,cd⟩ := mate i j a b ne x both
  have y := h.near x sep ⟨_,cd.1⟩
  have bound (u v) : (univ.filter fun k => R k u v).card ≤ 2 := by
    by_cases q : Has R u v
    · exact cap _ _ (h.allMixed x y sep q)
    have no : ∀ k, ¬ R k u v := fun k e => q ⟨k,e⟩
    simp [no]
  have flip {k l} (kl : k ≠ l) (hk : Active R k) (hl : Active R l) : Active R (k+2) := by
    obtain ⟨u,v,t⟩ := h.meet hk hl
    obtain ⟨z,w,_,q⟩ := mate k l u v kl (h.allMixed x y sep ⟨_,t.1⟩) t
    exact ⟨z,w,q.1⟩
  have act (k : I) : Active R k := by
    have kn : k ≠ k+2 := by fin_cases k <;> decide
    rcases many k (k+2) kn with a|a
    · exact a
    have r : Active R (k+2+2) := by
      rcases many (k+1) (k+3) (by fin_cases k <;> decide) with l|l
      · exact flip (by fin_cases k <;> decide : k+2 ≠ k+1) a l
      · exact flip (by fin_cases k <;> decide : k+2 ≠ k+3) a l
    rwa [show k+2+2=k by fin_cases k <;> decide] at r
  refine impossible (R := R) ⟨h.ne,h.sym,h.square,bound⟩ ?_ ?_ (h.meet (act 0) (act 2)) (h.meet (act 1) (act 3))
  · intro u v t
    obtain ⟨z,w,⟨uz,uw,vz,vw⟩,s⟩ := mate 0 2 u v (by decide)
      (h.allMixed x y sep ⟨_,t.1⟩) t
    exact ⟨z,w,uz,uw,vz,vw,s.2,s.1⟩
  · intro u v t
    obtain ⟨z,w,⟨uz,uw,vz,vw⟩,s⟩ := mate 1 3 u v (by decide)
      (h.allMixed x y sep ⟨_,t.1⟩) t
    exact ⟨z,w,uz,uw,vz,vw,s.2,s.1⟩
end Palette

theorem Palette.exclude : Minor.Pattern → False := by
  rintro ⟨R,M,edges,mix,many,info,near,extra,mate⟩
  have h : Palette.Overlap R M := by
    refine ⟨fun e => (edges _ _ _ e).1,fun e => (edges _ _ _ e).2.1,
      fun e => (edges _ _ _ e).2.2,fun e => (info _ _ e).1,
      fun e => (info _ _ e).2.1,fun e => (info _ _ e).2.2.1,?_,?_⟩
    · exact fun u z v => near _ _ _ _ u z v
    exact fun u z ne v => extra _ _ _ _ u z ne v
  apply Palette.obstruction h mix many
  · exact fun _ _ e => (info _ _ e).2.2.2.1
  · exact fun _ _ e => (info _ _ e).2.2.2.2
  exact fun i j x y ij hxy z => mate i j x y ij hxy z.1 z.2


namespace Octagon
open Finset Classical
structure Sparse (d : Book) : Prop where
  two : ∀ x y,x≠y → 2 ≤ #(univ.filter fun i => single d i x y)
def Contact (d : Book) := ∀ x y z, x ≠ y → x ≠ z → y ≠ z →
  ∃ k, single d k x y ∧ single d k x z
def Separate (d : Book) := ∀ x y z w,
  x≠y → z≠w → x≠z → x≠w → y≠z → y≠w →
  #(univ.filter (fun i => single d i x y)) = 2 →
  (∃ i j, ¬single d j x y ∧ Slots.row d i j x y z w) ∧
  ∀ i j t, single d i x y → single d j x y → Slots.row d i j z w x t → t≠x → t=y
end Octagon
namespace Octagon
open Finset Classical
abbrev Family := (Nine → Prop) → (Nine → Nine → Prop) → Prop
def decode (s : Family) : Book := ⟨fun l => s l.use l.pair⟩
lemma used (s : Family) (i : J) (x y : FiveIndex) :
    (∃ p, s (select i x y) p) ↔ single (decode s) i x y := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨⟨_,p⟩,h,by funext z; simp [select]⟩
  rintro ⟨⟨u,p⟩,h,e⟩
  change u = _ at e
  have v : u = select i x y := by rw [e]; funext z; simp [select]
  clear e; subst u
  exact ⟨p,h⟩
lemma readFamily (s : Family) (h :
    let A i x y := ∃ p, s (select i x y) p
    let F x y := univ.filter (fun i => A i x y)
    ((∀ x y,x≠y → 2 ≤ #(F x y)) ∧
    (∀ x y z,x≠y → x≠z → y≠z → ∃ i,A i x y ∧ A i x z) ∧
    ∀ x y z w,x≠y → z≠w → x≠z → x≠w → y≠z → y≠w → #(F x y)=2 →
      (∃ i j p, ¬A j x y ∧ s (select i x y) p ∧
       (Trace.mk (select i x y) p).divides (select j z w)) ∧
      ∀ i j p t,A i x y → A j x y → s (select i z w) p →
        (Trace.mk (select i z w) p).divides (select j x t) → t≠x → t=y) ∧
    (∀ u p,s u p → #(univ.filter u)=3 ∧ (∀ i,¬u i → ∃! j,p i j) ∧
      (∀ i j,p i j → i≠j ∧ ¬u i ∧ ¬u j ∧ p j i) ∧
      ∀ v,(Trace.mk u p).divides v → ∃ q,s v q ∧ (Trace.mk v q).divides u) ∧
    ∀ i j:J,i≠j → ∃ k,(k=i ∨ k=j) ∧ ∃ p,s (spokes k) p) :
    Legal (decode s) ∧ Many (decode s) ∧ Sparse (decode s) ∧ Separate (decode s) ∧
    Contact (decode s) := by
  dsimp only at h
  simp only [used] at h
  obtain ⟨⟨two,meet,sep⟩,law,many⟩ := h
  refine ⟨⟨fun l m => (law _ _ m).1,fun l m => (law _ _ m).2.1,
    fun l m => (law _ _ m).2.2.1,?_⟩,?_,⟨two⟩,?_,meet⟩
  · intro l m v t
    obtain ⟨p,n,a⟩ := (law _ _ m).2.2.2 v t
    exact ⟨⟨v,p⟩,n,rfl,a⟩
  · intro i j ij
    obtain ⟨k,e,p,m⟩ := many i j ij
    exact ⟨k,e,⟨spokes k,p⟩,m,rfl⟩
  intro x y z w xy zw xz xw yz yw n
  obtain ⟨⟨i,j,p,u,m,v⟩,r⟩ := sep x y z w xy zw xz xw yz yw n
  refine ⟨⟨i,j,u,⟨_,p⟩,m,rfl,v⟩,?_⟩
  rintro a b t sa sb ⟨⟨l,q⟩,k,e,o⟩
  change l = _ at e
  subst l
  exact r a b q t sa sb k o


/- Read the two trace families in the hypothesis as books. This is the
only entry point needed by the last theorem. -/
lemma fromInput (hx : ∀ d e : Book, Compatible d e → Many d → Many e → Sparse d →
    Sparse e → Separate d → Separate e → Contact d → Contact e →
    Minor.Local (light d) (light e)) : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨s,t,u,v,j⟩
  obtain ⟨a,b,c,p,m⟩ := readFamily s u
  obtain ⟨a',b',c',p',m'⟩ := readFamily t v
  have h : Compatible (decode s) (decode t) :=
    ⟨a,a',fun l r sl tr f g w => j _ _ _ _ sl tr w.agree f g w.fwd w.back⟩
  have loc := hx _ _ h b b' c c' p p' m m'
  have a1 := light_basic a b
  have a2 := light_basic a' b'
  obtain ⟨⟨x,y,z⟩,win⟩ := Minor.orient a1 a2 loc
  apply Palette.exclude
  rcases win with l|r
  · exact Minor.pattern a1 a2 ⟨x,y,z⟩ l
  exact Minor.pattern a2 a1 ⟨x,y,z.2,z.1⟩ r
end Octagon
namespace Octagon
namespace Color
open Classical
def tab (n : Nat) (k : Fin 6) : Fin 6 := ⟨(n >>> (3*k.val))%8%6,by omega⟩
def mat : Fin 15 → Nat
 | 0 => 152769
 | 1 => 109313
 | 2 => 80193
 | 3 => 152090
 | 4 => 104994
 | 5 => 47146
 | 6 => 151635
 | 7 => 69987
 | 8 => 41259
 | 9 => 100948
 | 10 => 66396
 | 11 => 34028
 | 12 => 14421
 | 13 => 8989
 | 14 => 5349
def mate (p : Fin 15) := tab (mat p)
def second (a : Fin 6) : Fin 6 := if a=1 then 2 else 1
def third (a b : Fin 6) : Fin 6 := tab (match a.val with
  | 0 => 74962
  | 1 => 112859
  | 2 => 112859
  | 3 => 75026
  | 4 => 74962
  | _ => 74962
  ) b
abbrev Six := Fin 6
abbrev T := Fin 60
abbrev Order := Equiv.Perm FiveIndex
lemma complete (m : Six → Six) (inv : ∀ k, m (m k) = k) (ne : ∀ k, m k ≠ k) :
    ∃ p, ∀ k, m k = mate p k := by
  let a := m 0
  let t := second a
  let b := m t
  let u := third a b
  let c := m u
  have facts : ∀ x y, m x = y → x ≠ y ∧ m y = x := by
    rintro x _ rfl
    exact ⟨(ne x).symm, inv x⟩
  have good : ∀ a b c : Six, let t := second a; let u := third a b
      a ≠ 0 → b ≠ t → b ≠ 0 → b ≠ a → c ≠ u → c ≠ 0 → c ≠ a → c ≠ t → c ≠ b →
      ∃ p, ∀ k : Six, (k=0 ∧ mate p k=a) ∨ (k=a ∧ mate p k=0) ∨
      (k=t ∧ mate p k=b) ∨ (k=b ∧ mate p k=t) ∨ (k=u ∧ mate p k=c) ∨
      (k=c ∧ mate p k=u) := by decide +kernel
  have v : t ≠ 0 ∧ t ≠ a :=
    (by decide : ∀ a, a ≠ (0:Six) → second a ≠ 0 ∧ second a ≠ a) a (ne 0)
  have f : b ≠ 0 := fun h => v.2 (facts _ _ h).2.symm
  have g : b ≠ a := fun h => v.1 ((facts _ _ h).2.symm.trans (inv 0))
  have w : u ≠ 0 ∧ u ≠ a ∧ u ≠ t ∧ u ≠ b :=
    (by decide +kernel : ∀ a b, a ≠ (0:Six) → b ≠ second a → b ≠ 0 → b ≠ a →
      third a b ≠ 0 ∧ third a b ≠ a ∧ third a b ≠ second a ∧ third a b ≠ b)
      a b (ne 0) (ne t) f g
  obtain ⟨p,h⟩ := good a b c (ne 0) (ne t) f g (ne u)
    (fun h => w.2.1 (facts _ _ h).2.symm)
    (fun h => w.1 ((facts _ _ h).2.symm.trans (inv 0)))
    (fun h => w.2.2.2 (facts _ _ h).2.symm)
    (fun h => w.2.2.1 ((facts _ _ h).2.symm.trans (inv t)))
  refine ⟨p,fun k => ?_⟩
  rcases h k with ⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,z⟩
  all_goals rw [z] <;> apply inv

def hub (n : T) : J := ⟨n.val / 15,by omega⟩
def num (n : T) : Fin 15 := ⟨n.val % 15,by omega⟩
def slot (i : J) (k : Six) : Nine :=
  if v : k.val < 3 then .inl ⟨if k.val < i.val then k.val else k.val+1,by split <;> omega⟩
  else .inr ⟨k.val-1,by omega⟩
def perm (f : Order) : Nine → Nine := Sum.map id f
def pt (f : Order) (i : J) (k : Six) := perm f (slot i k)
def Fits (f : Order) (l : Trace) (n : T) :=
  l.use = select (hub n) (f 0) (f 1) ∧
  ∀ k, l.pair (pt f (hub n) k) (pt f (hub n) (mate (num n) k))
lemma point (f : Order) (i : J) (k : Six) :
    ¬ select i (f 0) (f 1) (pt f i k) := by
  have t : ∀ i k, ¬ (slot i k = .inl i ∨ slot i k = .inr 0 ∨ slot i k = .inr 1) := by decide
  unfold pt
  generalize e : slot i k = z
  have r := t i k
  rw [e] at r
  cases z <;> simpa [select,perm] using r
lemma points (f : Order) (i : J) (z : Nine) (h : ¬ select i (f 0) (f 1) z) :
    ∃ k, pt f i k = z := by
  have t : ∀ i (x : Nine), ¬(x = .inl i ∨ x = .inr 0 ∨ x = .inr 1) →
      ∃ k, slot i k = x := by decide +kernel
  obtain ⟨k,q⟩ := t i (perm f.symm z) (by cases z <;> simpa [select,perm,Equiv.symm_apply_eq] using h)
  exact ⟨k,by rw [pt,q]; cases z <;> simp [perm]⟩

variable {d e : Book} {l : Trace} {i : J} {f : Order} {n : T}
lemma assign (h : Legal d) (m : d.has l) (s : l.use = select i (f 0) (f 1)) :
    ∃ n, hub n = i ∧ Fits f l n := by
  have ex : ∀ k, ∃ t, l.pair (pt f i k) (pt f i t) := by
    intro k
    obtain ⟨z,p,_⟩ := h.pairing _ m (pt f i k) (s.symm ▸ point f i k)
    obtain ⟨t,rfl⟩ := points f i z (s ▸ (h.endpoints _ m _ _ p).2.2.1)
    exact ⟨t,p⟩
  let r k := (ex k).choose
  have hr k : l.pair (pt f i k) (pt f i (r k)) := (ex k).choose_spec
  have inj : Function.Injective (pt f i) := by
    have q : ∀ i k u, slot i k = slot i u → k = u := by decide +kernel
    intro k u eq
    apply q i
    have a (z : Nine) : perm f.symm (perm f z) = z := by cases z <;> simp [perm]
    exact (a _).symm.trans ((congrArg (perm f.symm) eq).trans (a _))
  obtain ⟨p,hp⟩ := complete r (fun k => inj (h.only m (hr _) (h.turn m (hr k))))
    (fun k z => (h.endpoints _ m _ _ (hr k)).1 (congrArg _ z.symm))
  let n : T := ⟨15*i.val+p.val,by omega⟩
  have a : hub n = i := by apply Fin.ext; simp [hub,n]; omega
  have b : num n = p := by apply Fin.ext; simp [num,n]
  refine ⟨n,a,?_⟩
  unfold Fits
  rw [a,b]
  exact ⟨s,fun k => (hp k) ▸ hr k⟩

lemma allPairs (h : Legal d) (m : d.has l) (g : Fits f l n)
    (R : Nine → Nine → Prop) :
    (∀ x y, l.pair x y → R x y) ↔
    ∀ k, R (pt f (hub n) k) (pt f (hub n) (mate (num n) k)) := by
  refine ⟨fun a k => a _ _ (g.2 k),?_⟩
  intro a x y t
  obtain ⟨k,rfl⟩ := points _ _ x (g.1 ▸ (h.endpoints _ m _ _ t).2.1)
  rw [h.only m t (g.2 k)]
  exact a k

def info (t : T) : Nat :=
  (0x8840002000100088200040001000806000600000008840001000200088200010004000806000000060008810004000200088100020004000800000600060008050005000000080500000005000800000500050008030003000000080300000003000800000300030004408000200010044020008000100400a000a0000004408000100020044020001000800400a0000000a0044010008000200440100020008004000000a000a0040090009000000400900000009004000000900090040030003000000400300000003004000000300030022008000400010220040008000102000c000c0000022008000100040220040001000802000c0000000c0220010008000402200100040008020000000c000c0200090009000002000900000009020000000900090200050005000002000500000005020000000500050110008000400021100040008000210000c000c0000110008000200041100040002000810000c0000000c1100020008000411000200040008100000000c000c10000a000a000010000a0000000a100000000a000a100006000600001000060000000610000000060006 >>> (56*t.val)) % 2^56
def fstOff (j : Fin 3) : FiveIndex := if j=2 then 3 else 2
def sndOff (j : Fin 3) : FiveIndex := if j=0 then 3 else 4
def cut (n : T) (U : Nine → Prop) := ∀ k,
  U (slot (hub n) k) ↔ ¬U (slot (hub n) (mate (num n) k))
local instance instCut (n : T) (U : Nine → Prop) [DecidablePred U] :
    Decidable (cut n U) := by unfold cut; infer_instance

def isSpoke (i : J) : Nine → Bool
 | .inl j => j != i
 | .inr _ => false

set_option maxHeartbeats 6000000 in
lemma info_ok (n : T) (i : J) :
    ((info n).testBit (52+i.val) = true ↔ hub n = i) ∧
    ((info n).testBit (48+i.val) = true ↔ hub n = i ∧
      cut n (fun z => isSpoke i z = true)) ∧
    ∀ j : J, ∀ k : Fin 3, (info n).testBit (16*k.val+4*i.val+j.val) = true ↔
      hub n = i ∧ i ≠ j ∧ cut n (fun z => z = .inl j ∨ z = .inr (fstOff k) ∨ z = .inr (sndOff k)) := by
  revert n i
  unfold cut
  dsimp only
  decide +kernel

def Keep (d : Book) (f : Order) (n : T) := ∃ l, d.has l ∧ Fits f l n
def gather (P : T → Prop) [DecidablePred P] (g : T → Nat) : Nat :=
  (List.finRange 60).foldr (fun n y => if P n then g n ||| y else y) 0
lemma gathered (P : T → Prop) [DecidablePred P] (g : T → Nat) (k : Nat) :
    (gather P g).testBit k = true ↔ ∃ n, P n ∧ (g n).testBit k = true := by
  have aux (l : List T) :
      (l.foldr (fun n y => if P n then g n ||| y else y) (0:Nat)).testBit k = true ↔
      ∃ n ∈ l, P n ∧ (g n).testBit k = true := by
    induction l with
    | nil => simp
    | cons x l ih =>
      by_cases h : P x <;> simp [h,Nat.testBit_or,ih,or_and_right,exists_or]
  simpa [gather] using aux (List.finRange 60)
noncomputable def table (d : Book) (f : Order) := gather (Keep d f) (fun n => 1 <<< n.val)
lemma member : (table d f).testBit n.val = true ↔ Keep d f n := by
  simp [table,gathered,Nat.one_shiftLeft,Nat.testBit_two_pow,Fin.val_inj]

/- Bits 52 to 55 record the available spokes, bits 48 to 51 record light
pairs, and the low 48 bits are three matrices of four rows each. -/
def outputs (t : Nat) := gather (fun n => t.testBit n.val = true) info
lemma output (k : Nat) : (outputs (table d f)).testBit k = true ↔
    ∃ n, Keep d f n ∧ (info n).testBit k = true := by
  simp only [outputs,gathered,member]

def cable (i j k : J) : J := ⟨(0xd89c6c1b786c1b4b6c1b27631b1e2d6c >>> (32*i.val+8*j.val+2*k.val))%4,by omega⟩
def bad (t : T) : Nat :=
  (0x909e529e2ea750a462e529d7467891294ffffca53f264909e8c5d4f12e8c294e8c5fa854f21462ffffd18b9e52462f213e790c5d4294f213fc48a9e2909ffffe42793c9294e529cc9e14a7462e8c5e15d2317909f213d23cc84ffffe529f932193cfffe8c5cf2942baffff213c9e4a47927931753a8523173ca4ba33c48c84fe4c8529f93214a72792a78974614a7e4c9d42a790c84f3ca48c5cf2923173ca53c862ea14a7e4c9e2454f123172793213c9e4c84fe4c864f0a53ffff3ca50ae918bffff279291e6427ffffffffc990c9e14a7fffe794a15d2317fffe4f2523cc84f8ba9d42b9321e525d19e24793213c9294fc993ffff26453c4ba30f297264ea153c84f2913c9462e794bfff9e529e4317509e4f264f122a7889e49e52909e4f27fff93c93278529f9327fff85748c5cf297fff48f3213c9e4ffffe4c864f393272643ca50ae8f291e52279291e49e493c9ea1491e4c9e4f21f1230ae8c9e29e2e4c864f3fff993c5d1891e615d78919e4264f215d45d43ca50aebfffc2ba8ba90ae923cf50a53c464f123cae8c279291e7fffa479294e64f0c9e7264462f0aea15d1e52909e91e523c93c93279fffcc9e14a78575fffe15d231748f3fffd23cc84f >>> (60*t.val)) % 2^60
def cert (t : T) : Nat :=
  (0xd76000006bb00000000000d0600000683f8ff1f418000012e4004810000024080097200000481f8ff1ede80000000240800d8720761800b7a002408000010e61cc39001aec0057d00000000000d76002be8000016ec0000000160edd800000002c1800f8f60fe38000012e4004810000024080097200000481f8ff1c006bd00170e40dc300120400000001af6408000010e61cc39cfa00000000b76000005bb0000000067d0000027f80098e000004c70013fc0000098ff1fe3fb9f732e7dcc81f73ee640fb9973ee7dcc81f03e04000009fe00240800001204004ff00000240f81f030e61cc390000039c800001ce67f8000013fc00000d76000006bb00000000000d0600000683f8ff1f4180050200000000572a0400000000ae4007c7503f1c00281000ef400000503b0f61bbd000000002810000035d8004728e51c8006fa00000000d76df400000000001c1800776000003bb000e0c00000707f1fe380050200000000572a0400000000ae4007c7503f1de1a817860035e80050200000000001af4002810019f4000004728e51cbbb000001dd8000000000067d000b1c00000000bfd638000000017f800f8eb1fe3fb9503ee7dcfb9572a07dcfb9f72ae7dcf81503e0400281000000002ff502000000005fe003c0a81f02000007394728e51c800001ce4002ff0000017f8000016ec0000000160edd800000002c1800f8f60fe3981000000c0800000000001b9000000dcfc7f8e604c0800000606e1dc377a000003bd000000000003036ec00000000df4001392724e4005bb000df400000000001c1800776000003bb000e0c00000707f1fe3981000000c0800000000001b9000000dcfc7f8e604c0bc3786604000000016f400000b7a00000000302002be800776000001392724e5dd800000002be80038e000001c7000000000003fe000001fff8ff1ce3981f73ee4c0fb9f73ee7dc9b9f73ee4dcf81f02604c080000060400000000000ff8000007ffc0f81302000007390000039c9392724e4000003fe000001ff0000027f80098e000004c70013fc0000098ff1fe38000013fc004c7000002638009fe000004c7f8ff1c000009feef40000077a000000bd17a2f67f800000000004ff000df4000006fa0027f8000001f43e87d000b1c00000000bfd638000000017f800f8eb1fe380058e000000005feb1c00000000bfc007c758ff1ede800000000002ff0016f4000bd17a2f4002ff000002be8000000017fd7d000000002ff0001f43e87d38e000001c7000000000003fe000001fff8ff1ce39c7000000e3800000000001ff000000fffc7f8e71c006bd0000035e800000000ff8bd17a2f4000003ff9f400000cfa000000000007fc000003fe1f43e87d10620c4188310620c4188310620c4188310620c418000013fc004c7000002638009fe000004c7f8ff1de1bc3186000000c300000061cff0000027f800000000004ff776000003bb0000005d8bb1773fc0000010620c4188310620c4188310620c4188310620c4180058e000000005feb1c00000000bfc007c758ff1c0000018770ee18c3000000618005fe000002ff0016ec000000000017f800b760005d8bb1760017f80010620c4188310620c4188310620c4188310620c419c7000000e3800000000001ff000000fffc7f8e71c00000186000000c3d87b0c618000007fc000003fe0035d800001aec000000007fc5d8bb176000001ff000003cd800001e6f73ee7d060000068300000341d9900000000481001b9e40ee70016640048100000208c1182200349800afa00000000001a4c0057d000002be8000000028cd7d00000000519001e6e8cf9b000003cdde7bcf60c00000f36002c180000160c00000d32002f3c81bce002408000000034cc8100000208c118239f40000000164c00000b2600000000cfb9f400000cfa0000000000186400000c33e6fcde1993726e4d800001e6c00000f373fc000009fe000000000013fc00481000002408009fe00000481f03e0608c118220000071100000388cff0000027f800000000004ff00126c000009360027f80000126fcdf9b000003cd800001e6f73ee7d060000068300000341800502001cc800000a0773ee7732000000005020000069300084508a11000df400000001a4dbe80000000000319000df4000006fa0018c800000c67cdf9b7cef9dc1800001e6c00000f36e0c00000706000003e7502f9c00699000a04000000000034c8005020033e80000084508a117260000039300000000000cfb9f400000cfa0000000000186400000c33e6fcde19000003cda9b536a6c00000f360017f800000bfc00000502000000005fea0400000000bfc00781503e0400000e2284508a11000003888005fe000002ff0000014d8000000017fa9b000000002ff001e6d4df9b000003cdde7bcf60c00000f36002c180000160c00181000000c0de7bcee640000073200000000000606c9800000001be80022244488800b26001be80000000000319000df4000006fa0018c800000c67cdf9b7cef9dc1800001e6c00000f36e0c00000706000001817cef9cc0800000002cc800001664000000006040057d000e4c0000022244488b930000000057d000002be8000000028cd7d00000000519001e6e8cf9b000003cd800001e6ccd99b336000001ff000000ff981000000c0800000000001ff000000fff81f0260400000e2200000711222444888000007fc000003fe66c00000336000000000007fc000003ffe6fcd99b93726e4d800001e6c00000f373fc000009fe000000000013fdcc800000e64000001322644ccff000000000009fe001be800000df4004ff0000003e87d0fa0640c8190320640c8190320640c8190320640c819000003cda9b536a6c00000f360017f800000bfc00599000000000005fe002cc8001322644c8005fe0000057d000000002ffafa000000005fe0003e87d0fa0640c8190320640c8190320640c8190320640c819000003cd800001e6ccd99b336000001ff000000ff800d3200000699000000001ff1322644c8000007ff3e8000019f400000000000ff8000007fc3e87d0fa0640c8190320640c8190320640c8190320640c81910620c4188310620c4188310620c4188310620c41be77ce39c000001ce000000e79fe000004ff000000000009fee4c000007260000009312624e7f800000000004ff00126c000009360027f80000126fcdf9b10620c4188310620c4188310620c4188310620c4180000039ef3de71ce000000e7000bfc000005fe002c9800000000002ff00164c0009312624c002ff0000014d8000000017fa9b000000002ff001e6d4df9b10620c4188310620c4188310620c4188310620c4180000039c000001cfb9f738e7000000ff8000007fc0069300000349800000000ff89312624c000003fe66c00000336000000000007fc000003ffe6fcd99bbb60000000098600373cc3dce002ed80098600000411823044006d70014e4000000000036b800a7200208c118220000073d0000039ecd3000002698000000000073dbb776e8c800001cf4005190000028c800001b6c005e798779c004c3000000006db986000004118230471c800000002eb80000175c000000018e608c118220000073d0000039ecd3000002698000000000073d0000039eedbdb786400000c32000006190000027f800986000004c30013fc00000987f0fe1c1182304400000e22000007119fe000004ff00000208c11823f4fe9f11fa7f4f88cd3fa7f4e69fd3fa70f61ec3d0000039e800001cf67f8000013fc00000000b0c003db00000161ee7dcef6c00000000b0c00000dae00108a114220019c8000000036bb3900000000000e7a84508a110000039e8005a6000002d3000f6dedb190000039e800001cf58c800000c64000007ceb0df3800db600161800000000006db000b0c0063900000108a11422f5c000007ae000000000018e400000e7a84508a110000039e8005a6000002d30000000073d0000039eedbdb786400000c3200000619000b0c00000000bfd618000000017f800f86b0fe1800001c4508a1142200000711000bfc000005fe003e9fd3e2284508a11fa7f4f88fd35a7f4fe9ad3fa60000073d47a8f51e800001cf4002ff0000017f800386000001c3bcf79ded800000f6c00000000000e1dd7000000003390004448891100175c0033900000000000e7a0000073d2224448880000074c000003a6f6dedb190000039e800001cf58c800000c6400000386f9df39c3000000005db000002ed800000000e1800a72001eb800000444889117ae00000000a7200000000e7a0000073d2224448880000074c000003a60000073dbb776e8c800001cf4005190000028c800386000001c3000000000003fe000001fff87f0ce1800001c4400000e2244488911000000ff8000007ffe9fd3e23f4fe9f1122244488fd3fa674fe9fd33a60000073d0000039e93d27a4f4000003fe000001ff0000027fbdb000001ed80000036c6d8db9fe000000000013fc003390000019c8009fe000000390720e61ec3d87a0000073d0000039ecff0000027f8000000640c8190320640c8190320640c8190320640c819bb600000000000bfc005db00036c6d8db000bfc00000a72000000005ff4e400000000bfc000390720e400000e7a8f51ea3d0000039e8005fe000002ff0000640c8190320640c8190320640c8190320640c819001b6c00000db6000000003fe36c6d8db000000ffe390000031c800000000001ff000000ff8390720e400000e7a0000073d27a4f49e8000007fc000003fe0640c8190320640c8190320640c8190320640c8197cef9c7380000039c000001cf3fc000009fe000000000013fdeb800000f5c000001ae35c6bcff0000021ec3d87a0000073d0000039ecff0000027f8000010f61ec3d0000039e800001cf67f8000013fc0000000000073de7bce39c000001ce0017f800000bfc005d7000000000005fe002eb8001ae35c6b8005fe00000000e7a8f51ea3d0000039e8005fe000002ff0000000073d47a8f51e800001cf4002ff0000017f8000000007380000039f73ee71ce000001ff000000ff800dae000006d7000000001ff1ae35c6b8000007fc00000e7a0000073d27a4f49e8000007fc000003fe0000073d0000039e93d27a4f4000003fe000001ff92724e49800dae002dd800000000006d70016ec00000dae000006d7000000001b9122244488000006e4000009a6ef40000077a00000091122246698000006640000033376eedbbd000001de8000000000019992724e49ebb000000005d7000002eb8000000035ddd700000000000572002eb80012224448800572000000009a6ef40000077a00000091122246698000000014c80077a00000299db7b6dde8000000014c80092724e49800001e4c00000f273fc000009fe000000000013fdc8800000e440000012224448cff000003e9fd39a6e47e9fd3723f4fe989112224669fd3fa6000004ff77a000003bd0000005e8bd17b3fc00000001b5c00293526a4c003bb000000006d777600000000dae000006d7000000001b9122244488000006e6de800000000002d30016f400091122244002d3000665edbdb33200000000b7a000005bd00000000199d7600000293526a4deb800000f5c000000000035d8000012e5eb800000f5c0000012224448cb9000002de800000000002d30016f400091122244002d30016f400000001264006db933b6c005bd00126400000000003c9a93526a4c00000f260017f800000bfc00591000000000005fe002c8800122244488005fe002c8fd3fa7f4fe9ad3fa7647e9891122247e9ad3fa76f4000000000017f800b7a0005e8bd17a0017f800bae00000000776000c9993326002eb800776000005d700000000000572002eb80012224448800572000006bd0000035e800000000e9891122244000003a6f6d4cbdb001af40029900000000000d7a0014c8000016ec003d7000000c9993326f5c000000016ec000000012e5eb800000f5c0000012224448cb9000000006bd0000035e800000000e9891122244000003a60035e800bb7266ed80093200000000d7b26400000000003c9800001e4cc9993326000001ff000000ff800d2200000691000000001ff122244488000007ffe9e91fa7f4f48fd3fa7f4ce9891122247e9fd33a60035e800001af4000000007fc5e8bd17a000001ff0000027f800776000003bb0013fc000001762ec5d8000013fdc8800000e440000012224448cff000000000009fee4400000722000000911222467f800000f6ded8db0000006d80000036e7f8000013fc000000016ec00000000bfedd8000000017f8001762ec5dd91000000000005fe002c8800122244488005fe002c8800000000002ff00164400091122244002ff000000000dbbb776c6d80000036c002ff0000017f800d76000006bb000000000003fe000001ff1762ec5d800d2200000691000000001ff122244488000007fc0069100000348800000000ff891122244000003fe000000db0000006dedbdb636c000003fe000001ff0000027fbd7000001eb80000035c6b8d79fe000007b9f732e5c8fb9f72e47dcfb912224448cb9f73ee4000009fee4400000722000000911222467f800000000004ff001264000009320027f800001267ccf99bae00000000000bfc005d700035c6b8d7000bfc00591f73ee7dcfb9573ee6c8fb912224448fb9573ee6c8800000000002ff00164400091122244002ff0000014c8000000017fa99000000002ff001e654cf99001b5c00000dae000000003fe35c6b8d7000000fffb9d23ee7dce91f73ee7dc9b912224448fb9f726e40069100000348800000000ff891122244000003fe66400000332000000000007fc000003ffe67cc999 >>> (660*t.val)) % 2^660
def lightAt (w r : Nat) (k : J) := w.testBit (r+k.val)
def linkAt (w : Nat) (k : FiveIndex) := w.testBit (6+k.val)
def lit (w r : Nat) := Sum.elim (lightAt w r) (linkAt w)
def works (n : T) (w r : Nat) := ∀ k, lit w r (slot (hub n) k) =
  lit w r (slot (hub n) (mate (num n) k))
def blocked (n m : T) (w : Nat) :=
  works n w 0 ∧ works m w 4 ∧
  (∀ a b, Near a b → (a ≠ hub n → cable (hub n) (hub m) a ≠ b) →
    lightAt w 0 a = lightAt w 4 b) ∧
  ¬((∀ a b, lightAt w 0 a = lightAt w 4 b) ∧
    ∀ k, k ≠ 0 → k ≠ 1 → lightAt w 0 0 = linkAt w k)
def proofAt (n m : T) := (cert n >>> (11*m.val)) % 2048
def covered (k : Nat) : Prop :=
  ∀ n : Fin 3, ∀ m : T, let t : T := ⟨(3*k+n.val)%60,by omega⟩
    (bad t).testBit m.val = true → blocked t m (proofAt t m)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 4096 in
lemma verified : ∀ n m : T, (bad n).testBit m.val = true → blocked n m (proofAt n m) := by
  have chunks : ∀ j : Fin 20, covered j.val := by
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    refine (Fin.forall_fin_succ.mpr ⟨?_,?_⟩)
    · unfold covered blocked works Near; decide +kernel
    intro i; exact Fin.elim0 i
  intro n m
  have h := chunks ⟨n.val/3,by omega⟩ ⟨n.val%3,by omega⟩ m
  dsimp only at h
  have eq : (⟨(3*(n.val/3)+n.val%3)%60,by omega⟩ : T) = n := by apply Fin.ext; simp; omega
  rwa [eq] at h

lemma steady (h : Legal d) (m : d.has l) (s : Fits f l n) {w r : Nat} (t : works n w r) :
    l.steady (Sum.elim (fun i => lightAt w r i = true)
      (fun j => linkAt w (f.symm j) = true)) := by
  let U := Sum.elim (fun i => lightAt w r i = true) (fun j => linkAt w (f.symm j) = true)
  have eq (z : Nine) : U (perm f z) ↔ lit w r z = true := by
    cases z <;> simp [U,lit,perm]
  apply (allPairs h m s (fun a b => U a ↔ U b)).mpr
  intro k
  change U _ ↔ U _
  rw [pt,pt,eq,eq,t k]
lemma glue (h : Compatible d e) (n m : T)
    (u : (table d f).testBit n.val = true) (v : (table e f).testBit m.val = true) :
    (bad n).testBit m.val = false := by
  obtain ⟨l,x,s⟩ := member.mp u
  obtain ⟨r,y,t⟩ := member.mp v
  have act : ∀ i j k, k ≠ i → Near k (cable i j k) ∧ cable i j k ≠ j ∧
      cable j i (cable i j k) = k := by unfold Near; decide +kernel
  have con : Wiring l.use r.use (cable (hub n) (hub m)) (cable (hub m) (hub n)) := by
    rw [s.1,t.1]
    constructor
    · simp [select]
    · simpa [select] using act (hub n) (hub m)
    simpa [select] using act (hub m) (hub n)
  by_contra no
  obtain ⟨a,b,c,q⟩ := verified n m (by simpa using no)
  obtain ⟨j,k⟩ := h.glue _ _ x y _ _ con _ _ _ (steady h.left x s a) (steady h.right y t b)
    (fun i j near free => by rw [c i j near (by simpa [s.1,select] using free)])
  apply q
  refine ⟨fun i p => Bool.eq_iff_iff.mpr (j i p),?_⟩
  intro z n0 n1
  have r := k (f z) (by simp [s.1,select,n0,n1])
  simpa using Bool.eq_iff_iff.mpr r

lemma available (h : Legal d) (i : J) :
    (outputs (table d f)).testBit (52+i.val) = true ↔ single d i (f 0) (f 1) := by
  simp only [output, (info_ok _ i).1]
  constructor
  · rintro ⟨n,⟨l,m,s⟩,rfl⟩
    exact ⟨l,m,by rw [s.1]; funext z; simp [select]⟩
  rintro ⟨l,m,s⟩
  obtain ⟨n,g,p⟩ := assign (f:=f) (i:=i) h m (by rw [s]; funext z; simp [select])
  exact ⟨n,⟨l,m,p⟩,g⟩

lemma occur (h : Legal d) (i : J) (U V : Nine → Prop)
    (eq : ∀ z, U (perm f z) ↔ V z)
    (off : ∀ z, select i (f 0) (f 1) z → ¬ U z) :
    (∃ n, Keep d f n ∧ hub n = i ∧ cut n V) ↔
    Occurs d (select i (f 0) (f 1)) U := by
  have iff (l : Trace) (m : d.has l) (n : T) (s : Fits f l n) :
      cut n V ↔ ∀ x y, l.pair x y → (U x ↔ ¬U y) := by
    rw [allPairs h m s (fun x y => U x ↔ ¬U y)]
    simp only [cut,pt,eq]
  constructor
  · rintro ⟨n,⟨l,m,s⟩,rfl,p⟩
    exact ⟨l,m,s.1,by rw [s.1]; exact off,(iff l m n s).mp p⟩
  rintro ⟨l,m,u,div⟩
  obtain ⟨n,g,p⟩ := assign h m u
  exact ⟨n,⟨l,m,p⟩,g,(iff l m n p).mpr div.2⟩

lemma pure (h : Legal d) (i : J) :
    (outputs (table d f)).testBit (48+i.val) = true ↔ light d i (f 0) (f 1) := by
  simp only [output, (info_ok _ i).2.1,h.light_iff i (f.injective.ne (by decide : (0:FiveIndex) ≠ 1))]
  apply Iff.trans _ ⟨h.flipOcc,h.flipOcc⟩
  apply occur h
  · intro z; cases z <;> simp [perm,spokes,isSpoke]
  · rintro _ (rfl|rfl|rfl) <;> simp [spokes]

lemma row (h : Legal d) (i j : J) (k : Fin 3) :
    (outputs (table d f)).testBit (16*k.val+4*i.val+j.val) = true ↔
      Slots.row d i j (f 0) (f 1) (f (fstOff k)) (f (sndOff k)) := by
  simp only [output,(info_ok _ i).2.2]
  by_cases ij : i = j
  · exact ⟨fun ⟨_,_,_,ne,_⟩ => (ne ij).elim,fun w => ((Slots.rowOff w).1 ij).elim⟩
  simp only [ij,ne_eq,not_false_eq_true,true_and]
  apply occur h
  · intro z; cases z <;> simp [perm,select]
  obtain ⟨a,b,c,q⟩ := (by decide : ∀ k, 0 ≠ fstOff k ∧ 0 ≠ sndOff k ∧
    1 ≠ fstOff k ∧ 1 ≠ sndOff k) k
  rintro _ (rfl|rfl|rfl) <;> simp [select,ij,a,b,c,q]

end Color
end Octagon

namespace Octagon.Rows
def IsTwo (f : Nat) : Prop := f = 3 ∨ f = 5 ∨ f = 6 ∨ f = 9 ∨ f = 10 ∨ f = 12
def Cross (f m : Nat) : Prop := IsTwo f → ∃ i j : J,
  f.testBit i.val ∧ ¬ f.testBit j.val ∧ m.testBit (4*i.val+j.val)
def Contact (f g : Nat) : Prop := IsTwo f → IsTwo g → (f &&& g) ≠ 0
def Respects (f m : Nat) : Prop := IsTwo f → ∀ i j : J,
  f.testBit i.val → f.testBit j.val → ¬ m.testBit (4*i.val+j.val)
def avail (r : Nat) := (r >>> 52) % 16
def lamps (r : Nat) := (r >>> 48) % 16
def cell (r : Nat) (k : Fin 3) := (r >>> (16*k.val)) % 65536
end Octagon.Rows

namespace Octagon.Rows
open Color Classical
variable {d e : Book} {f : Order} {k l : Fin 3} {a b u v : FiveIndex}

noncomputable def raw (d : Book) (f : Order) := outputs (table d f)
lemma lookup (h : Legal d) (i : J) :
    (avail (raw d f)).testBit i.val ↔ single d i (f 0) (f 1) := by
  change (((outputs (table d f)) >>> 52) % (2^4)).testBit i.val = true ↔ _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true i.isLt,Bool.true_and]
  exact available h i

lemma codes (h : Legal d) :
    Shape.Codes d (f 0) (f 1) ⟨lamps (raw d f),Nat.mod_lt _ (by decide : 0 < 16)⟩ := by
  intro i
  change (((outputs (table d f)) >>> 48) % (2^4)).testBit i.val = true ↔ _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true i.isLt,Bool.true_and]
  exact Color.pure h i

lemma allow (h : Compatible d e) :
    Shape.allowed.testBit (lamps (raw d f) + 16 * lamps (raw e f)) = true :=
  Shape.allow h (f.injective.ne (by decide : (0 : FiveIndex) ≠ 1))
    (codes h.left) (codes h.right)

lemma atCell (h : Legal d) (i j : J) (k : Fin 3) :
    (cell (raw d f) k).testBit (4*i.val+j.val) ↔
      Slots.row d i j (f 0) (f 1) (f (fstOff k)) (f (sndOff k)) := by
  have bound : 4*i.val+j.val < 16 := by omega
  change (((outputs (table d f)) >>> (16*k.val)) % (2^16)).testBit (4*i.val+j.val) = true ↔ _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true bound,Bool.true_and,← Nat.add_assoc]
  exact Color.row h i j k

lemma missing {s : Nat} (hs : IsTwo s) :
    ∃ i j : J, i ≠ j ∧ ∀ z : J, s.testBit z.val ↔ z ≠ i ∧ z ≠ j := by
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma apart : ∀ k, 0 ≠ fstOff k ∧ 0 ≠ sndOff k ∧ 1 ≠ fstOff k ∧ 1 ≠ sndOff k ∧ fstOff k ≠ sndOff k :=
  by decide

lemma countMissing {d : Book} {a b : FiveIndex} {i j : J} (ij : i≠j)
    (law : Sparse d) (ab : a ≠ b) (p : ¬ single d i a b) (q : ¬ single d j a b) :
    (Finset.univ.filter (fun k => single d k a b)).card = 2 := by
  let S := Finset.univ.filter (fun k => single d k a b)
  have sub : ({i,j} : Finset J) ⊆ Sᶜ := by
    intro k t
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    rcases t with rfl|rfl
    · simpa [S] using p
    simpa [S] using q
  have h := Finset.card_le_card sub
  rw [Finset.card_compl,Finset.card_pair ij] at h
  have t : Fintype.card J = 4 := by decide
  exact le_antisymm (by change S.card ≤ 2; omega) (law.two a b ab)
lemma cross (h : Legal d) (sep : Separate d) (law : Sparse d)
    (k : Fin 3) : Cross (avail (raw d f)) (cell (raw d f) k) := by
  intro small
  obtain ⟨i,j,ij,m⟩ := missing small
  have noI : ¬ single d i (f 0) (f 1) := fun r => ((m i).mp ((lookup h i).mpr r)).1 rfl
  have noJ : ¬ single d j (f 0) (f 1) := fun r => ((m j).mp ((lookup h j).mpr r)).2 rfl
  obtain ⟨ac,au,bc,bu,cu⟩ := apart k
  have ab := f.injective.ne (by decide : (0 : FiveIndex) ≠ 1)
  obtain ⟨p,q,u,w⟩ := (sep _ _ _ _ ab (f.injective.ne cu) (f.injective.ne ac)
    (f.injective.ne au) (f.injective.ne bc) (f.injective.ne bu)
    (countMissing ij law ab noI noJ)).1
  have ⟨l,m,e,_⟩ := w
  exact ⟨p,q,(lookup h p).mpr ⟨l,m,by rw [e]; funext z; simp [select]⟩,
    fun v => u ((lookup h q).mp v),(atCell h p q k).mpr w⟩

def step (k : Fin 3) (a : FiveIndex) :=
  if a=0 then fstOff k else if a=1 then sndOff k else
    if a=fstOff k then 0 else if a=sndOff k then 1 else a
lemma twice : ∀ k a, step k (step k a) = a := by decide
def child (f : Order) (k : Fin 3) : Order :=
  Equiv.trans (show Order from ⟨step k,step k,twice k,twice k⟩) f

lemma next (h : Legal d) (i : J) (k : Fin 3) :
    (avail (raw d (child f k))).testBit i.val ↔ single d i (f (fstOff k)) (f (sndOff k)) :=
  lookup h i

lemma reciprocal (h : Legal d) (i j : J) (k : Fin 3) :
    (cell (raw d f) k).testBit (4*i.val+j.val) ↔
    (cell (raw d (child f k)) k).testBit (4*j.val+i.val) := by
  rw [atCell h,atCell h,Slots.transpose h]
  have x : child f k (fstOff k) = f 0 := congrArg f (twice k 0)
  have y : child f k (sndOff k) = f 1 := congrArg f (twice k 1)
  rw [x,y]
  rfl
end Octagon.Rows

namespace Octagon.Rows
open Color
variable {d : Book} {f : Order} {k l : Fin 3} {a b : FiveIndex}

abbrev Oriented (k : Fin 3) (a b : FiveIndex) :=
  fstOff k = a ∧ sndOff k = b ∨ fstOff k = b ∧ sndOff k = a
local instance (k : Fin 3) (a b : FiveIndex) : Decidable (Oriented k a b) := by
  unfold Oriented; infer_instance

abbrev Far (a b c : FiveIndex) := a ≠ 0 ∧ b ≠ 0 ∧ 0 ≠ c ∧ a ≠ 1 ∧ b ≠ 1 ∧ 1 ≠ c
local instance (a b c : FiveIndex) : Decidable (Far a b c) := by unfold Far;infer_instance
lemma neighbors : ∀ k l, k ≠ l → ∃ a b c,
    Oriented k a b ∧ Oriented l a c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Far a b c := by decide +kernel

lemma labels (h : Legal d) (ab : Oriented k a b) (i : J) :
    (avail (raw d (child f k))).testBit i.val ↔ single d i (f a) (f b) := by
  rw [next h]
  rcases ab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  simp [single,Finset.pair_comm]

lemma contact (h : Legal d) (z : Octagon.Contact d) (kl : k ≠ l) :
    Contact (avail (raw d (child f k))) (avail (raw d (child f l))) := by
  obtain ⟨a,b,c,sa,sb,ab,ac,bc,_⟩ := neighbors k l kl
  obtain ⟨i,p,q⟩ := z (f a) (f b) (f c) (f.injective.ne ab) (f.injective.ne ac) (f.injective.ne bc)
  intro _ _ no
  have ep := (labels h sa i).mpr p
  have eq := (labels h sb i).mpr q
  have both := congrArg (fun n : Nat => n.testBit i.val) no
  simp [Nat.testBit_and,ep,eq] at both

lemma respects (h : Legal d) (sep : Separate d) (kl : k ≠ l) :
    Respects (avail (raw d (child f k))) (cell (raw d f) l) := by
  intro small s t hs ht htst
  obtain ⟨i,j,ij,m⟩ := missing small
  obtain ⟨si,sj⟩ := (m s).mp hs
  obtain ⟨ti,tj⟩ := (m t).mp ht
  have row := (atCell h s t l).mp htst
  have st := (Slots.rowOff row).1
  obtain ⟨a,b,c,sa,sb,ab,ac,bc,a0,b0,c0,a1,b1,c1⟩ := neighbors k l kl
  have noI : ¬ single d i (f a) (f b) := fun r => ((m i).mp ((labels h sa i).mpr r)).1 rfl
  have noJ : ¬ single d j (f a) (f b) := fun r => ((m j).mp ((labels h sa j).mpr r)).2 rfl
  classical
  have card : (Finset.univ.filter (fun v => single d v (f a) (f b))).card = 2 := by
    let T := Finset.univ.filter (fun v => single d v (f a) (f b))
    have eq : Tᶜ = {i,j} := by
      ext v
      simp only [T,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_singleton,← labels h sa v,m v]
      tauto
    have e := congrArg Finset.card eq
    rw [Finset.card_compl,Finset.card_pair ij] at e
    have t : Fintype.card J = 4 := by decide
    change T.card = 2
    omega
  have ban := (sep (f a) (f b) (f 0) (f 1) (f.injective.ne ab)
    (f.injective.ne (by decide)) (f.injective.ne a0) (f.injective.ne a1)
    (f.injective.ne b0) (f.injective.ne b1) card).2 s t (f c)
    ((labels h sa s).mp hs) ((labels h sa t).mp ht)
  apply f.injective.ne bc.symm
  apply fun r => ban r (f.injective.ne ac.symm)
  rcases sb with ⟨e,g⟩|⟨e,g⟩ <;> rw [e,g] at row
  · exact row
  have eq : select t (f c) (f a) = select t (f a) (f c) := by
    funext x; simp [select,or_comm]
  unfold Slots.row at row
  rwa [eq] at row
end Octagon.Rows

namespace Octagon.Rows
open Color Finset
variable {d : Book} {f : Order}

def Enough (s : Nat) := IsTwo s ∨ s = 7 ∨ s = 11 ∨ s = 13 ∨ s = 14 ∨ s = 15
lemma enough (h : Legal d) (law : Sparse d) :
    Enough (avail (raw d f)) := by
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (law.two (f 0) (f 1)
    (f.injective.ne (by decide : (0 : FiveIndex) ≠ 1)))
  have ok : ∀ s : Fin 16, ∀ i j : J, i ≠ j → s.val.testBit i.val → s.val.testBit j.val →
      Enough s.val := by
    unfold Enough IsTwo
    decide +kernel
  classical
  exact ok ⟨avail (raw d f),Nat.mod_lt _ (by decide : 0 < 16)⟩ i j ij
    ((lookup h i).mpr (mem_filter.mp hi).2) ((lookup h j).mpr (mem_filter.mp hj).2)

lemma included (h : Legal d) :
    lamps (raw d f) &&& avail (raw d f) = lamps (raw d f) := by
  have ok : ∀ s t : Fin 16, (∀ i : J, s.val.testBit i.val → t.val.testBit i.val) →
      s.val &&& t.val = s.val := by decide +kernel
  refine ok ⟨lamps (raw d f),Nat.mod_lt _ (by decide : 0 < 16)⟩
    ⟨avail (raw d f),Nat.mod_lt _ (by decide : 0 < 16)⟩ ?_
  intro i hi
  exact (lookup h i).mpr (Slots.available h (f.injective.ne (by decide : (0 : FiveIndex) ≠ 1))
    ((codes (f:=f) h i).mp hi))
end Octagon.Rows

namespace Octagon.Motion
open Shape

def turn (f : Bool) (k i : J) : J := if f then k-i else k+i
def far (f : Bool) (k : J) : J := if f then 3-k else 0-k
def back (f : Bool) (k : J) : J := if f then k else 0-k
lemma cancel : ∀ f k i, turn f (back f k) (turn f k i) = i := by decide
lemma restore : ∀ f k i, turn f k (turn f (back f k) i) = i := by decide
def perm (f : Bool) (k : J) : Equiv.Perm J :=
  ⟨turn f k,turn f (back f k),cancel f k,restore f k⟩
lemma far_far : ∀ f k, far f (far f k) = k := by decide
lemma back_far : ∀ f k, back f (far f k) = far f (back f k) := by decide
lemma opp : ∀ f k i, turn f k (i+2) = turn f k i + 2 := by decide
lemma edge : ∀ f k i j, Near (turn f k i) (turn f (far f k) j) ↔ Near i j := by decide
lemma reverse : ∀ i j, Near j i ↔ Near i j := by decide

def mask (f : Bool) (k : J) (s : M) : M :=
  ⟨(if At s (turn f k 0) then 1 else 0) + (if At s (turn f k 1) then 2 else 0) +
   (if At s (turn f k 2) then 4 else 0) + (if At s (turn f k 3) then 8 else 0),
    by split_ifs <;> decide⟩
lemma bit : ∀ f k s i, At (mask f k s) i ↔ At s (turn f k i) := by decide +kernel
lemma invert : ∀ f k s, mask f (back f k) (mask f k s) = s := by decide +kernel
lemma swap : ∀ s t, Allowed s t ↔ Allowed t s := by decide +kernel
lemma keep : ∀ f k s t, Allowed (mask f k s) (mask f (far f k) t) ↔ Allowed s t := by
  decide +kernel
end Octagon.Motion

namespace Octagon.Rows
def joined (u v : Nat) := u + 16 * v
def send (l r : Nat) (i : Fin 3) := cell l i + 65536 * cell r i
def spokeSet (l r : Nat) := joined (avail l) (avail r)
def coverSet (l r : Nat) := joined (lamps l) (lamps r)
def rectRow (l r : Nat) := spokeSet l r + (coverSet l r <<< 8) +
  (send l r 0 <<< 16) + (send l r 1 <<< 48) + (send l r 2 <<< 80)
def other (l : Nat) (i : Fin 3) := cell l (i+1) ||| cell l (i+2)
def sideA (f : Nat) := f % 16
def sideB (f : Nat) := f / 16
def ValidAt (l r : Nat) (g : Fin 3 → Nat) :=
  (∀ i, g i < 256) ∧
  (∀ i j, i ≠ j → Contact (sideA (g i)) (sideA (g j)) ∧ Contact (sideB (g i)) (sideB (g j))) ∧
  ∀ i, Respects (sideA (g i)) (other l i) ∧ Respects (sideB (g i)) (other r i)
def Descent (score : Nat → Nat → Nat → Nat) (tr : Nat → Nat) (Final : Nat → Prop)
    (l r : Nat) :=
  ∀ g, ValidAt l r g →
  (∀ j, score (send l r j) (spokeSet l r) (g j) = 9 ∧ Final (rectRow l r)) ∨
  (∀ j, ∃ i, score (tr (send l r i)) (g i) (spokeSet l r) <
    score (send l r j) (spokeSet l r) (g j))
end Octagon.Rows

namespace Octagon.Rows
def literal (i : Nat) := Nat.mod (Nat.shiftRight 0x71d000005a505a5a5a505a5ae0ef71d000005a505a5a5a105a5ae0ef71d000005a505a5a4a505a5ae0ef71d000005a505a5a4a405a5ae0ef71d000005a505a5a4a105a5ae0ef71d000005a505a5a1a105a5ae0ef71d000005a405a5a4a505a5ae0ef71d000005a105a5a4a505a5ae0ef71d000005a105a5a1a505a5ae0ef71d0000058505a5a52505a5ae0ef71d0000058505a5a52105a5ae0ef71d0000058505a5a42105a5ae0ef71d0000058405a5a52505a5ae0ef71d0000058405a5a42505a5ae0ef71d0000058105a5a52505a5ae0ef71d0000058105a5a42505a5ae0ef71d0000058105a5a12505a5ae0ef71d0000052505a5a48505a5ae0ef71d0000052505a5a48405a5ae0ef71d0000052505a5a48105a5ae0ef71d0000052505a5a18105a5ae0ef71d0000052405a5a48505a5ae0ef71d0000052105a5a48505a5ae0ef71d0000052105a5a18505a5ae0ef715000005a505a5a5a505a5ac0ef715000005a505a5a5a005a5ac0ef715000005a505a5a4a505a5ac0ef715000005a505a5a4a005a5ac0ef715000005a505a5a1a505a5ac0ef715000005a505a5a1a005a5ac0ef715000005a005a5a4a505a5ac0ef715000005a005a5a1a505a5ac0ef7150000058505a5a52505a5ac0ef7150000058505a5a52005a5ac0ef7150000058505a5a42505a5ac0ef7150000058505a5a42005a5ac0ef7150000058505a5a12505a5ac0ef7150000058505a5a12005a5ac0ef7150000058005a5a52505a5ac0ef7150000058005a5a42505a5ac0ef7150000058005a5a12505a5ac0ef7150000052505a5a48505a5ac0ef7150000052505a5a48005a5ac0ef7150000052505a5a18505a5ac0ef7150000052505a5a18005a5ac0ef7150000052005a5a48505a5ac0ef7150000052005a5a18505a5ac0ef70d0000050505a5a50505a5aa0af70d0000050505a5a40505a5aa0af70d0000050505a5a40405a5aa0af70d0000050505a5a40105a5aa0af70d0000050105a5a40505a5aa0af70d0000050105a5a10505a5aa0af5a5a5a5a5a5a5a5a5a5a000000ff5a5a5a5a5a5a5a5a00007bde0fff5a5a5a5a5a5a5a5a000071d40fff5a5a5a5a5a5a5a5a00005bde07ff5a5a5a5a5a5a5a5a00005b5e05ff5a5a5a5a5a5a5a5a00005ade03ff5a5a5a5a5a5a5a5a000051d407ff5a5a5a5a5a5a5a5a0000515405ff5a5a5a5a5a5a5a5a000021840fff5a5a5a5a5a5a5a5200005bde07ff5a5a5a5a5a5a5a4a00005ade03ff5a5a5a5a5a5a5a4800005ade03ff5a5a5a5a5a5a5a1a000071d40fff5a5a5a5a5a5a5a1a00005bde07ff5a5a5a5a5a5a5a1a00005ade03ff5a5a5a5a5a5a5a1a000051d407ff5a5a5a5a5a5a5a1800005ade03ff5a5a5a5a5a5a5a1200005bde07ff5a5a5a5a5a5a5a1200005ade03ff5a5a5a5a5a5a5a0a00005b5e05ff5a5a5a5a5a5a5a0a0000515405ff5a5a5a5a5a5a585a00007bde0fff5a5a5a5a5a5a585a00005bde07ff5a5a5a5a5a5a585a00005b5e05ff5a5a5a5a5a5a585800007bde0fff5a5a5a5a5a5a585800005bde07ff5a5a5a5a5a5a585800005b5e05ff5a5a5a5a5a5a585200007bde0fff5a5a5a5a5a5a585200005bde07ff5a5a5a5a5a5a585200005b5e05ff5a5a5a5a5a5a584a00007bde0fff5a5a5a5a5a5a584a00005bde07ff5a5a5a5a5a5a584200007bde0fff5a5a5a5a5a5a584200005bde07ff5a5a5a5a5a5a581a00007bde0fff5a5a5a5a5a5a581a00005bde07ff5a5a5a5a5a5a581800007bde0fff5a5a5a5a5a5a581800005bde07ff5a5a5a5a5a5a581200007bde0fff5a5a5a5a5a5a581200005bde07ff5a5a5a5a5a5a580a00005b5e05ff5a5a5a5a5a5a580800005b5e05ff5a5a5a5a5a5a580200005b5e05ff5a5a5a5a5a5a525200005bde07ff5a5a5a5a5a5a521a00005bde07ff5a5a5a5a5a5a521200005bde07ff5a5a5a5a5a5a505a00005ade03ff5a5a5a5a5a5a505a00005a5a00ff5a5a5a5a5a5a505800005ade03ff5a5a5a5a5a5a505200005ade03ff5a5a5a5a5a5a505000005a5a00ff5a5a5a5a5a5a504a00005ade03ff5a5a5a5a5a5a504800005ade03ff5a5a5a5a5a5a504200005ade03ff5a5a5a5a5a5a501a00005ade03ff5a5a5a5a5a5a501800005ade03ff5a5a5a5a5a5a501200005ade03ff5a5a5a5a5a5a500a00005a5a00ff5a5a5a5a5a5a500000005a5a00ff5a5a5a5a5a5a4a1a000071d40fff5a5a5a5a5a5a485a00007bde0fff5a5a5a5a5a5a484a00007bde0fff5a5a5a5a5a5a481200007bde0fff5a5a5a5a5a5a1a1a000071d40fff5a5a5a5a5a5a184200007bde0fff5a5a5a5a5a5a181800007bde0fff5a5a5a5a5a5a181200007bde0fff5a5a5a5a5a5a0a5a00005bde07ff5a5a5a5a5a5a0a5a000051d407ff5a5a5a5a5a5a0a5200005bde07ff5a5a5a5a5a5a0a1a00005bde07ff5a5a5a5a5a5a0a1a000051d407ff5a5a5a5a5a5a0a1200005bde07ff5a5a5a5a5a5a0a0a00005b5e05ff5a5a5a5a5a5a0a0a0000515405ff5a5a5a5a5a5a085a00005bde07ff5a5a5a5a5a5a085a00005b5e05ff5a5a5a5a5a5a085800005bde07ff5a5a5a5a5a5a085800005b5e05ff5a5a5a5a5a5a085200005bde07ff5a5a5a5a5a5a084a00005bde07ff5a5a5a5a5a5a084200005bde07ff5a5a5a5a5a5a081a00005bde07ff5a5a5a5a5a5a081800005bde07ff5a5a5a5a5a5a081200005bde07ff5a5a5a5a5a5a080a00005b5e05ff5a5a5a5a5a5a080800005b5e05ff5a5a5a5a5a5a080200005b5e05ff5a5a5a5a5a5a025200005bde07ff5a5a5a5a5a5a021a00005bde07ff5a5a5a5a5a5a021200005bde07ff5a5a5a5a5a5a005a00005ade03ff5a5a5a5a5a5a004a00005ade03ff5a5a5a5a5a5a004800005ade03ff5a5a5a5a5a5a001a00005ade03ff5a5a5a5a5a5a001800005ade03ff5a5a5a5a5a5a001200005ade03ff5a5a5a5a5a5a000000005a5a00ff5a5a5a585a5a5a52000071d40fff5a5a5a585a5a5a52000051d407ff5a5a5a585a5a5a520000515405ff5a5a5a585a5a5a4a00005ade03ff5a5a5a585a5a5a1a00005ade03ff5a5a5a585a5a5a12000051d407ff5a5a5a585a5a585a00007bde0fff5a5a5a585a5a585a00005bde07ff5a5a5a585a5a585a00005b5e05ff5a5a5a585a5a584a00007bde0fff5a5a5a585a5a584a00005bde07ff5a5a5a585a5a581a00007bde0fff5a5a5a585a5a581a00005bde07ff5a5a5a585a5a580a00005b5e05ff5a5a5a585a5a505a00005ade03ff5a5a5a585a5a504a00005ade03ff5a5a5a585a5a501a00005ade03ff5a5a5a585a5a484a00007bde0fff5a5a5a585a5a481a00007bde0fff5a5a5a585a5a185a00007bde0fff5a5a5a585a5a184a00007bde0fff5a5a5a585a5a181a00007bde0fff5a5a5a585a5a0a52000051d407ff5a5a5a585a5a0a1a00005bde07ff5a5a5a585a5a0a12000051d407ff5a5a5a585a5a085a00005bde07ff5a5a5a585a5a085a00005b5e05ff5a5a5a585a5a084a00005bde07ff5a5a5a585a5a081a00005bde07ff5a5a5a585a5a080a00005b5e05ff5a5a5a585a5a021a00005bde07ff5a5a5a585a5a004a00005ade03ff5a5a5a585a5a001a00005ade03ff5a5a5a525a5a5a4a00005bde07ff5a5a5a525a5a5a48000071d40fff5a5a5a525a5a5a48000051d407ff5a5a5a525a5a5a1a00007bde0fff5a5a5a525a5a5a1a00005bde07ff5a5a5a525a5a5a1a00005ade03ff5a5a5a525a5a5a18000071d40fff5a5a5a525a5a5a18000051d407ff5a5a5a525a5a5a0a00005b5e05ff5a5a5a525a5a5a080000515405ff5a5a5a525a5a585a00007bde0fff5a5a5a525a5a585a00005bde07ff5a5a5a525a5a585a00005b5e05ff5a5a5a525a5a584a00007bde0fff5a5a5a525a5a584a00005bde07ff5a5a5a525a5a581a00007bde0fff5a5a5a525a5a581a00005bde07ff5a5a5a525a5a580a00005b5e05ff5a5a5a525a5a525a00005bde07ff5a5a5a525a5a524a00005bde07ff5a5a5a525a5a521a00005bde07ff5a5a5a525a5a505a00005ade03ff5a5a5a525a5a504a00005ade03ff5a5a5a525a5a501a00005ade03ff5a5a5a525a5a484a00007bde0fff5a5a5a525a5a481a00007bde0fff5a5a5a525a5a1a1a00007bde0fff5a5a5a525a5a185a00007bde0fff5a5a5a525a5a184a00007bde0fff5a5a5a525a5a181a00007bde0fff5a5a5a525a5a0a5a00005bde07ff5a5a5a525a5a0a1a00005bde07ff5a5a5a525a5a085a00005bde07ff5a5a5a525a5a085a00005b5e05ff5a5a5a525a5a084a00005bde07ff5a5a5a525a5a081a00005bde07ff5a5a5a525a5a080a00005b5e05ff5a5a5a525a5a021a00005bde07ff5a5a5a525a5a004a00005ade03ff5a5a5a525a5a001a00005ade03ff5a5a5a505a5a505a00005a5a00ff5a5a5a505a5a500a00005a5a00ff5a5a5a505a5a000a00005a5a00ff5a5a5a4a5a5a5a1a000021840fff5a5a5a4a5a5a585a00007bde0fff5a5a5a4a5a5a585a00005bde07ff5a5a5a4a5a5a585200007bde0fff5a5a5a4a5a5a585200005bde07ff5a5a5a4a5a5a505a00005ade03ff5a5a5a4a5a5a505800005ade03ff5a5a5a4a5a5a505200005ade03ff5a5a5a4a5a5a485a00007bde0fff5a5a5a4a5a5a1a5a000071d40fff5a5a5a4a5a5a0a5200005bde07ff5a5a5a4a5a5a085a00005bde07ff5a5a5a4a5a5a085200005bde07ff5a5a5a4a5a5a005a00005ade03ff5a5a5a485a5a5a12000021840fff5a5a5a485a5a505a00005ade03ff5a5a5a485a5a4a52000071d40fff5a5a5a485a5a485a00007bde0fff5a5a5a485a5a1a52000071d40fff5a5a5a485a5a185a00007bde0fff5a5a5a485a5a0a52000051d407ff5a5a5a485a5a085a00005bde07ff5a5a5a485a5a005a00005ade03ff5a5a5a425a5a585a00005bde07ff5a5a5a425a5a505a00005ade03ff5a5a5a425a5a185a00007bde0fff5a5a5a425a5a085a00005bde07ff5a5a5a1a5a5a585a00007bde0fff5a5a5a1a5a5a585a00005bde07ff5a5a5a1a5a5a585800007bde0fff5a5a5a1a5a5a585800005bde07ff5a5a5a1a5a5a585200007bde0fff5a5a5a1a5a5a585200005bde07ff5a5a5a1a5a5a525200005bde07ff5a5a5a1a5a5a505a00005ade03ff5a5a5a1a5a5a505800005ade03ff5a5a5a1a5a5a505200005ade03ff5a5a5a1a5a5a485a00007bde0fff5a5a5a1a5a5a1a5a000071d40fff5a5a5a1a5a5a0a5a00005bde07ff5a5a5a1a5a5a0a5a000051d407ff5a5a5a1a5a5a0a5200005bde07ff5a5a5a1a5a5a085a00005bde07ff5a5a5a1a5a5a085800005bde07ff5a5a5a1a5a5a085200005bde07ff5a5a5a1a5a5a025200005bde07ff5a5a5a1a5a5a005a00005ade03ff5a5a5a185a5a505a00005ade03ff5a5a5a185a5a1a52000071d40fff5a5a5a185a5a185a00007bde0fff5a5a5a185a5a0a52000051d407ff5a5a5a185a5a085a00005bde07ff5a5a5a185a5a005a00005ade03ff5a5a5a125a5a585a00005bde07ff5a5a5a125a5a505a00005ade03ff5a5a5a125a5a485a00007bde0fff5a5a5a125a5a185a00007bde0fff5a5a5a125a5a0a5a00005bde07ff5a5a5a125a5a085a00005bde07ff5a5a5a125a5a005a00005ade03ff5a5a5a0a5a5a585a00005b5e05ff5a5a5a0a5a5a585800005b5e05ff5a5a5a0a5a5a585200005b5e05ff5a5a5a0a5a5a525200005b5e05ff5a5a5a0a5a5a505a00005a5a00ff5a5a5a0a5a5a505000005a5a00ff5a5a5a0a5a5a0a5a00005b5e05ff5a5a5a0a5a5a0a5a0000515405ff5a5a5a0a5a5a0a5200005b5e05ff5a5a5a0a5a5a085a00005b5e05ff5a5a5a0a5a5a085800005b5e05ff5a5a5a0a5a5a085200005b5e05ff5a5a5a0a5a5a025200005b5e05ff5a5a5a085a5a0a520000515405ff5a5a5a085a5a085a00005b5e05ff5a5a5a025a5a085a00005b5e05ff5a5a5a005a5a005a00005a5a00ff5a5a585a5a5a521a000051d407ff5a5a585a5a5a0a5a00005bde07ff5a5a585a5a5a0a5200005bde07ff5a5a585a5a5a0a1a00005bde07ff5a5a585a5a5a0a1200005bde07ff5a5a585a5a5a0a0a00005b5e05ff5a5a585a5a5a021a000051d407ff5a5a58585a5a5252000071d40fff5a5a58585a5a5252000051d407ff5a5a58585a5a52520000515405ff5a5a58585a5a5212000051d407ff5a5a58585a5a1a1a00007bde0fff5a5a58585a5a1252000071d40fff5a5a58585a5a0a5a00005bde07ff5a5a58585a5a0a1a00005bde07ff5a5a58585a5a0a0a00005b5e05ff5a5a58585a5a0252000051d407ff5a5a58585a5a02520000515405ff5a5a58585a5a0212000051d407ff5a5a58525a5a5258000071d40fff5a5a58525a5a5258000051d407ff5a5a58525a5a52580000515405ff5a5a58525a5a5248000051d407ff5a5a58525a5a5218000051d407ff5a5a58525a5a4a1a00007bde0fff5a5a58525a5a1a1a00007bde0fff5a5a58525a5a0a5a00005bde07ff5a5a58525a5a0a1a00005bde07ff5a5a58525a5a0a0a00005b5e05ff5a5a584a5a5a0a5a00005bde07ff5a5a584a5a5a0a5200005bde07ff5a5a58485a5a1252000071d40fff5a5a58425a5a0a5a00005bde07ff5a5a581a5a5a4a5200007bde0fff5a5a581a5a5a0a5a00005bde07ff5a5a581a5a5a0a5200005bde07ff5a5a58185a5a5252000051d407ff5a5a58185a5a1252000071d40fff5a5a58185a5a0a5a00005bde07ff5a5a58185a5a0252000051d407ff5a5a58125a5a0a5a00005bde07ff5a5a580a5a5a0a5200005b5e05ff5a5a58085a5a02520000515405ff5a5a525a5a5a485a000071d40fff5a5a525a5a5a484a000071d40fff5a5a525a5a5a481a000071d40fff5a5a525a5a5a185a000071d40fff5a5a525a5a5a184a000071d40fff5a5a525a5a5a181a000071d40fff5a5a525a5a5a0a5200005bde07ff5a5a525a5a5a0a1a00005bde07ff5a5a525a5a5a0a1200005bde07ff5a5a525a5a5a085a000051d407ff5a5a525a5a5a085a0000515405ff5a5a525a5a5a084a000051d407ff5a5a525a5a5a081a000051d407ff5a5a525a5a5a080a0000515405ff5a5a52585a5a4a1a00007bde0fff5a5a52585a5a4852000071d40fff5a5a52585a5a4812000071d40fff5a5a52585a5a1852000071d40fff5a5a52585a5a1842000071d40fff5a5a52585a5a1812000071d40fff5a5a52585a5a0a1a00005bde07ff5a5a52585a5a0852000051d407ff5a5a52585a5a08520000515405ff5a5a52585a5a0842000051d407ff5a5a52585a5a0812000051d407ff5a5a52585a5a08020000515405ff5a5a52525a5a4818000071d40fff5a5a52525a5a1858000071d40fff5a5a52525a5a1818000071d40fff5a5a52525a5a0a5a00005bde07ff5a5a52525a5a0a1a00005bde07ff5a5a52525a5a0858000051d407ff5a5a52525a5a08580000515405ff5a5a52525a5a0818000051d407ff5a5a52525a5a08080000515405ff5a5a524a5a5a485a000071d40fff5a5a524a5a5a185a000071d40fff5a5a524a5a5a0a5200005bde07ff5a5a524a5a5a085a000051d407ff5a5a52485a5a4852000071d40fff5a5a52485a5a1852000071d40fff5a5a52485a5a0852000051d407ff5a5a52425a5a1858000071d40fff5a5a521a5a5a185a000071d40fff5a5a521a5a5a0a5a00005bde07ff5a5a521a5a5a0a5200005bde07ff5a5a521a5a5a085a000051d407ff5a5a52185a5a1852000071d40fff5a5a52185a5a0852000051d407ff5a5a52125a5a1858000071d40fff5a5a52125a5a0a5a00005bde07ff5a5a52125a5a0858000051d407ff5a5a520a5a5a085a0000515405ff5a5a52085a5a08520000515405ff5a5a52025a5a08580000515405ff5a5a505a5a5a0a5a00005ade03ff5a5a505a5a5a0a5800005ade03ff5a5a505a5a5a0a5200005ade03ff5a5a505a5a5a0a4a00005ade03ff5a5a505a5a5a0a4800005ade03ff5a5a505a5a5a0a4200005ade03ff5a5a505a5a5a0a1a00005ade03ff5a5a505a5a5a0a1800005ade03ff5a5a505a5a5a0a1200005ade03ff5a5a50585a5a0a4a00005ade03ff5a5a50585a5a0a1a00005ade03ff5a5a50525a5a0a1a00005ade03ff5a5a50505a5a0a0a00005a5a00ff5a5a504a5a5a0a5800005ade03ff5a5a504a5a5a0a5200005ade03ff5a5a501a5a5a0a5200005ade03ff5a5a4a4a5a5a1a1a000021840fff5a5a4a1a5a5a1a4a000021840fff5a5a4a125a5a1a48000021840fff5a5a48125a5a1248000021840fff5a5a425a5a5a185a000021840fff5a5a424a5a5a181a000021840fff5a5a42485a5a1812000021840fff5a5a42425a5a18180a0a21840fff5a5a42425a5a1818000021840fff5a5a421a5a5a184a000021840fff5a5a42185a5a1842200421849fff5a5a42185a5a1842010421845fff5a5a42185a5a1842000021840fff5a5a12125a0a4848505021840fff5a5a01045a005a5a005a5a5a05ff5a5a01045a005858005a525205ff5a5818425a524218200421849fff5a5818425a524218010421845fff5a505a5a5a505a5a21800000e0ef5a505a5a5a505a5a00007bde0fef5a505a5a5a505a5a00007ade0bef5a505a5a5a505a5a00007a5e09ef5a505a5a5a505a5a000071d40fef5a505a5a5a505a5a00005bde07ef5a505a5a5a505a5a00005bda06ef5a505a5a5a505a5a00005b5e05ef5a505a5a5a505a5a00005ade03ef5a505a5a5a505a5a00005a5a00ef5a505a5a5a505a5a000051d407ef5a505a5a5a505a5a0000515405ef5a505a5a5a505a5a00002a8e0bef5a505a5a5a505a5a000021840fef5a505a5a5a50585800007bde0fef5a505a5a5a50585800005bde07ef5a505a5a5a50585800005b5e05ef5a505a5a5a50525200005bde07ef5a505a5a5a50525200005b5e05ef5a505a5a5a504a4a00007bde0fef5a505a5a5a504a4a00007ade0bef5a505a5a5a504a4a000071d40fef5a505a5a5a501a1a00007ade0bef5a505a5a5a501a1a000071d40fef5a505a5a5a50181800007bde0fef5a505a5a5a50080800005b5e05ef5a5058585a505252000071d40fef5a5058585a505252000051d407ef5a5058585a5052520000515405ef5a5058585a501a1a00007bde0fef5a5052525a504a4a00007bde0fef5a5052525a501a1a00007bde0fef5a5052525a501818000071d40fef5a5052525a5008080000515405ef5a504a4a5a501a1a00002a8e0bef5a504a4a5a501a1a000021840fef5a0a4848505021840a5a12120fff5a004848505021840a5012120fef5852421852581842010421845fff58505a5a52505a5a21800000e0ef585042185250184221002184cfef585042105250184021002180ceee5058184050524210200421809ebe5058184050524210008421803ebe50505a5a50505a5a5050000000af50505a5a5050000000505a5a00af5050218450005a5a00505a5a0faf5050218450005858005052520faf5050018450005a5a00505a5a07af50500184500058580050525207af5050018050005a5a00505a5a06af5050010450005a5a00505a5a05af50500104500058580050525205af5050008450005a5a00505a5a03af5050000050005a5a00505a5a00af5042421050181840008421803ebe4a581842200421841a5242189fff4a505a5a218000001a505a5ae0ef4a405a5a218000001a105a5ae0ef4a105a5a218000001a405a5ae0ef48505a5a2180000012505a5ae0ef48107ada2180499212405b5ee9ef48107a5a2180400212405a5ee9ef48105ada2180099012405b5ae0ef48105a5a2180000012405a5ae0ef42505a5a2180000018505a5ae0ef425018422100218418504218cfef42405a5a21800a0a18105a5ae0ef42405a5a2180000018105a5ae0ef42105a5a2180200418405a5ae9ef42105a5a2180008418405a5ae3ef42105a5a2180000018405a5ae0ef42105a522180200418405a58e9ef42105a522180008418405a58e3ef42105a4a2180008418405a1ae3ef42105a422180008418405a18e3ef40807b0e204070de10106bd6a0af4058184020042180105242109ebe0a505a5a0a505a5a01800000606f0a501a1a0a00799e005033de0f6f09903a9009903a9009900000006e08505a5a02505a5a01800000606f08405a5a02105a5a01800000606f08103b9002803b9a01403b9a606f08103a9002803b9a01403b9a606f (Nat.mul 112 i)) (2^112)
def last : List Nat := (List.range 521).map literal
end Octagon.Rows

namespace Octagon.Rows
open Motion
abbrev Rot := Fin 16
def mirror (g : Rot) := g.val.testBit 2
def flip (g : Rot) := g.val.testBit 3
def move (g : Rot) (r : Bool) (i : J) : J :=
  let k : J := ⟨g.val%4,by omega⟩
  turn (mirror g) (if r then far (mirror g) k else k) i
def perm4 (p : J → J) (t : Nat) : Nat :=
  (if t.testBit (p 0).val then 1 else 0) +
  (if t.testBit (p 1).val then 2 else 0) +
  (if t.testBit (p 2).val then 4 else 0) +
  (if t.testBit (p 3).val then 8 else 0)
def perm16 (p : J → J) (t : Nat) : Nat :=
  let line := fun i => perm4 p (t >>> (4*(p i).val))
  line 0 + (line 1 <<< 4) + (line 2 <<< 8) + (line 3 <<< 12)
def half (g : Rot) (r : Bool) (w t : Nat) :=
  if flip g == r then t else t >>> w
def flags (g : Rot) (x : Nat) :=
  perm4 (move g false) (half g false 4 x) + (perm4 (move g true) (half g true 4 x) <<< 4)
def rotate (g : Rot) (x : Nat) :=
  perm16 (move g false) (half g false 16 x) + (perm16 (move g true) (half g true 16 x) <<< 16)
def tr (x : Nat) : Nat :=
  let a := (x ^^^ (x >>> 3)) &&& 0x0a0a0a0a
  let y := x ^^^ a ^^^ (a <<< 3)
  let b := (y ^^^ (y >>> 6)) &&& 0x00cc00cc
  y ^^^ b ^^^ (b <<< 6)
def edge (w : Nat) (i : Fin 3) := (w >>> (16+32*i.val))%2^32
def Final (w : Nat) := ∃ z ∈ last, ∃ (g : Rot) (p : Equiv.Perm (Fin 3)),
   w%256 = flags g (z%256) ∧ (w >>> 8)%256 = flags g ((z >>> 8)%256) ∧
   ∀ i, edge w i = rotate g (edge z (p i))
end Octagon.Rows

namespace Octagon.Color
open Rows

def face (g : Rot) (r : Bool) : Fin 8 :=
  ⟨(0x9eed7c2d26409eed7c2d2640 >>> (6*g.val + if r then 3 else 0))%8,by omega⟩

def glide (a : Fin 8) (p : Fin 6) (n : T) : T :=
  ⟨(0x38b00d20128708310518931d68f71741959149351561bb297ab99fa258218a3927abbe2deb5bb7d2fc31cb3db934804e2c01ca0840c524631c5d075a3d66514d251855bae67eca5e9688228639e4abad6eef8b74defc70cb6cf92ce00a1c234804314418c25a74f65645c5d04944d56d8a6c7a8960ae67e18e292a9f8eeddf4bfad6ec32c73e7628708b38020d0450c430625959169d3d77105124db558a25829b1e9ab7e3862aa49f7d2fe3bb75eaecb0c79cf620d04728238b00414324c19771059945d68f4d44986d59ab7e5a20b297a28e19ea935eaed37bfbe2dc72c36e731ca0883412ce0051033091966515dc41a74f51349b615968826adfa6c7a38a1aa7934defd7abb8eedcb1c39db3ef8b7ad6edf4bf0c72cf6e4a3431ce1082c518930004265c4967535da51561b3d0468ae196c8a6a63927a9e7e0eb5bbbe2dd37bf1c32db3e4738428d0cb20524630100259d4d971269751855b40f465b22a2b8699a39e4a9f7a0e3bb77d2feb5bb0cb1cf9d8d28320b14738418c24008171949769459d4d56d83d142ba219a98e5b2292a9de81fdf4bf8eedd7abb2c31e73d882c534a0ce1c43062420015da51c6527564db55844f426a63ae886c962aa49e079fd7abb4defef8b71cb0db9cce1c42c814a34324c1810807564da5d465c4986d54113ec962a668e8ae19ea91f81ed37bf5eaee3bb72c70e76ccb20538710d28330918204069751d59371949b6154503e99a3b258aba21aa79207dea2b865b229a98e49ea79f837eb0d3bc75e32cf6e6dbaf20718b28938d3000420c415759569961d71b3d04524d496c8a8ae1a668e792a7de834ef1dfac38d72db3e6eb6f2ca2481c634e30100210315a6585d655c75b40f453494ae8866a6396c8a4aa77a07fadf0d78cb4ef1cf9dadbee1c818e34c2ca2400810c51165d575c6da6583d14125139a98eba21b258aa92781e7f5e32eb7c3bd31e73dafb6e38d30720628b24200114311d71b59755969844f414493b258a99a3a2b867aa47e07bbd31e35cb7eb0db9ceebed28b24d38c2071810801050d969871d6d75954113d3512a668ec962ae886a9e481f7b8d72ef4c7adf0e76cefbad34e30a2c91c81820401440dc75b65a6165d54503d44d25d655a65875c6cf411493526964a689ecaea79f8218a3d74cf8df6efae6dbafc31c8e2c034804a1c20c414624c69961759571d6d03d14d2529a279a592bb2a7de822863e37db5d33ebbe6eb6fc70c8d20138b00728210314918c59755d71b69960f4504944e59a4b2baa9a277a07e18e2d35cfbeb9e37dadbeec32c4b38028708d2010c510630975c6d65d565a6113d05124ecaea966928a6781e7e3862efae74d73df8dafb6ecb0c4a1c22ce00834114310c18965a61c75b5d655044f4d44a8a67aecaa69647e07a28e1df8dbaef9d74ceebedc72c083411ca08e2c01050c930671d6d969859755140f5134abb2aa299e59a481f7a38a1ebbe77e36d35cefbadcb1c0728220d04b3801440cc246a6c7a6adf9688249ea8628da74f5dc4166515586d24d42ce0083411ca08624c0c4174d73df8dbaef9c31cadbaf9ab7e9b1ea2582792a8a18d771069d3d95916156d349420d04b38028708918c103177e36d35cfbeb9c70caeb6fb297a5a209ab7e4aa786389d68f59945771055b61251338b00728220d0463090c5135d33ebbe77e36c32c6dbee96882ca5eae67ea9278e189665175a3dc5d06d56144931ca08e2c034804c18914313aef9d74cf8df6cb0c6fb6eae67e8960a6c7a7aa48a385c5d065645a74f61b55351234804a1c22ce0093061050f8df6efae74d73c72c2ebeda2582b99fb297aa9e48e285959171741d68f6d85544d228708d20138b00c2461440fbeb9e37db5d33cb1c2fbad71949d59369750f4115586cd28338710b20500108624ce3bb75eaed37bf3db9c31ca9b1e9ab7e5a20927aa18a37564dc6525da5103d16156ce1c434a0c82c504008918cd7abb8eeddf4bf6cf9c70ca6adfa6c7a89609e4aa286365c49a5d47564cf45055b60a3432c814e1c4002046309ef8b74defd7abb3e76c32c6ca5e968826adf92a9e18e269751971259d4d13d06d560b20528d0c738408004c189d37bfbe2deb5bb9cf6cb0c65a20b297ab99faa49e386259d4d769471949044f61b54738420b14d283042009306eb5bb7d2fe3bb76e73c72c2b99fa25829b1e9ea9228e15da51675365c49140f6d85482c51ce10a34308100c246df4bfad6eef8b79db3cb1c28960ae67eca5eaa79238a11c818a2c934e3031050010badf0ef4c78d72b6ebf3db9ae886c962a668de7e0927a9c6527564da5d43d045561b28b24720638d3040c50400bbd31eb7c35e32badbf6cf9b258aba219a98df7a09e4a9d59371949769440f45855b20718d38c28b243144002077eb0e35cbbd31b6fbb3e76a2b8699a3b2589e81f92a9d971269751d5933d14156d834e3081c62ca2450c4080078d72dfac34ef1bedbb9cf6a668e8ae196c8a079faa49da5d465c49675344f41b5582ca24e34c1c8184143042034ef1d78cbadf0bafb76e7396c8a6a63ae885f81e9ea9167535da51c6524113d86d538d30b289207185103081035e32d3bc77eb0beeb79db39a98e5b22a2b8607deaa791769459d4d97124503db615d35cf7e36ebbe70c72b6ebe59a4a299ebb2a8628de7e059755969871d6d24d43d044720628b24d38c0c4140042df8db4d73efae71c32badbe8a6796692caea8a18df7a065a6165d575c6d349440f44a2c91c818e34c103141002d74cfaef9df8db0cb1b6fba6964aecaa8a6786389e81f5d655c75b65a6125133d14081c634e30a2c90c5100081ebbe75d33e37db2c31bedbabb2a9a5929a278e18a079f71d6d759569961449344f40d38c20718b289143102001e37dbbeb9d35cf1cb0bafb69a27b2baa59a48a385f81e69961d71b5975535124113cb28938d3072061050c1080efae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040 >>> (2160*a.val+360*p.val+6*n.val))%64%60,by omega⟩

def moved (g : Rot) (p : Fin 6) (s : Bool) (x : T) : T := glide (face g s) p x

end Octagon.Color

namespace Octagon.Color
open Rows
def undo (a : Fin 8) : Fin 8 := ⟨(0xfac298 >>> (3*a.val))%8,by omega⟩
def back (p : Fin 6) : Fin 6 := ⟨(0x2b888 >>> (3*p.val))%8%6,by omega⟩
def off (p : Fin 6) (i : Fin 3) : Fin 3 := ⟨(0x189498864 >>> (6*p.val+2*i.val))%4%3,by omega⟩
def side (p : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := off p
  invFun := off (back p)
  left_inv := (by decide +kernel : ∀ q k, off (back q) (off q k) = k) p
  right_inv := (by decide +kernel : ∀ q k, off q (off (back q) k) = k) p

set_option maxHeartbeats 6000000 in
lemma glideInv : ∀ a p n, glide (undo a) (back p) (glide a p n) = n := by decide +kernel
lemma moved_bij (g : Rows.Rot) (p : Fin 6) (s : Bool) : Function.Bijective (moved g p s) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨Function.LeftInverse.injective (glideInv (face g s) p),rfl⟩

def atJ (a : Fin 8) (i : J) : J := ⟨(a.val+(if a.val<4 then i.val else 4-i.val))%4,by omega⟩
lemma faceJ : ∀ g s i, atJ (face g s) i = move g s i := by decide +kernel


set_option maxHeartbeats 6000000 in
lemma factor : ∀ a p n, glide a p n = glide 0 p (glide a 0 n) := by decide +kernel
lemma emptyRow : ∀ n i, hub n ≠ i →
    (info n).testBit (52+i.val) = false ∧ (info n).testBit (48+i.val) = false ∧
    ∀ (j : J) (k : Fin 3), (info n).testBit (16*k.val+4*i.val+j.val) = false := by decide +kernel

abbrev bits (n : T) (j : J) (k : Fin 3) :=
  (info n).testBit (16*k.val+4*(hub n).val+j.val)
abbrev tags (n : T) := (info n).testBit (52+(hub n).val)
abbrev pins (n : T) := (info n).testBit (48+(hub n).val)

set_option maxHeartbeats 6000000 in
lemma spin : ∀ a n, let m := glide a 0 n
    hub m = atJ a (hub n) ∧ tags n = tags m ∧ pins n = pins m ∧
    ∀ j k, bits n j k = bits m (atJ a j) k := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma links : ∀ p n, let m := glide 0 p n
    hub m = hub n ∧ tags n = tags m ∧ pins n = pins m ∧
    ∀ j k, bits n j k = bits m j (side p k) := by decide +kernel

lemma joint (a : Fin 8) (p : Fin 6) (n : T) : let m := glide a p n
    hub m = atJ a (hub n) ∧ tags n = tags m ∧ pins n = pins m ∧
    ∀ j k, bits n j k = bits m (atJ a j) (side p k) := by
  obtain ⟨x,y,z,t⟩ := spin a n
  obtain ⟨b,c,d,e⟩ := links p (glide a 0 n)
  rw [factor]
  exact ⟨b.trans x,y.trans c,z.trans d,fun j k => (t j k).trans (e _ _)⟩

lemma movedHub (g : Rot) (p : Fin 6) (s : Bool) (n : T) :
    hub (moved g p s n) = move g s (hub n) :=
  (joint (face g s) p n).1.trans (faceJ _ _ _)

lemma movedInfo (g : Rot) (p : Fin 6) (s : Bool) (n : T) (i : J) :
    ((info n).testBit (52+i.val) = (info (moved g p s n)).testBit (52+(move g s i).val)) ∧
    ((info n).testBit (48+i.val) = (info (moved g p s n)).testBit (48+(move g s i).val)) ∧
    ∀ (j : J) (k : Fin 3), (info n).testBit (16*k.val+4*i.val+j.val) =
      (info (moved g p s n)).testBit (16*(side p k).val + 4*(move g s i).val + (move g s j).val) := by
  have j := joint (face g s) p n
  by_cases e : hub n = i
  · subst i
    simp only [← movedHub g p s n]
    refine ⟨j.2.1,j.2.2.1,fun v k => ?_⟩
    rw [← faceJ]
    exact j.2.2.2 _ _
  have f : hub (moved g p s n) ≠ move g s i := by
    rw [movedHub]
    exact (by decide +kernel : ∀ g s x y, x ≠ y → move g s x ≠ move g s y) g s _ _ e
  obtain ⟨x,y,z⟩ := emptyRow n i e
  obtain ⟨u,v,w⟩ := emptyRow _ _ f
  exact ⟨x.trans u.symm,y.trans v.symm,fun j k => (z j k).trans (w _ _).symm⟩
end Octagon.Color

namespace Octagon.Rows
open Color
variable {d e : Book}
abbrev Score := Nat → Nat → Nat → Nat
noncomputable def act (d e : Book) (f : Order) (i : Fin 3) :=
  spokeSet (raw d (child f i)) (raw e (child f i))
noncomputable def level (d e : Book) (r : Score) (f : Order) (j : Fin 3) :=
  r (send (raw d f) (raw e f) j) (spokeSet (raw d f) (raw e f)) (act d e f j)

lemma descend (r : Score)
    (test : ∀ f : Order, (Final (rectRow (raw d f) (raw e f)) ∧ ∀ j, level d e r f j = 9) ∨
      ∀ j, ∃ i, level d e r (child f i) i < level d e r f j)
    (limit : ∀ x y z, r x y z ≤ 9) :
    ∀ f, Final (rectRow (raw d f) (raw e f)) := by
  have bound : ∀ n f j, level d e r f j = n → 9 ≤ n := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro f j rfl
      rcases test f with a|a
      · exact (a.2 j).ge
      obtain ⟨i,p⟩ := a j
      exact le_trans (ih _ p _ _ rfl) p.le
  intro f
  rcases test f with a|a
  · exact a.1
  obtain ⟨i,p⟩ := a 0
  exact (not_lt_of_ge (bound _ _ _ rfl) (lt_of_lt_of_le p (limit _ _ _))).elim

lemma spokeBound (l r : Nat) : spokeSet l r < 256 := by
  unfold spokeSet joined avail
  omega
lemma coverBound (l r : Nat) : coverSet l r < 256 := by
  unfold coverSet joined lamps
  omega
lemma sendBound (l r : Nat) (k : Fin 3) : send l r k < 2^32 := by
  unfold send cell
  omega
def stack (n x y : Nat) := x + y*2^n
lemma unpack (n x y : Nat) (h : x < 2^n) :
    stack n x y % 2^n = x ∧ stack n x y >>> n = y := by
  simp [stack,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,
    Nat.two_pow_pos]
lemma decode (l r : Nat) : rectRow l r % 256 = spokeSet l r ∧
    (rectRow l r >>> 8)%256 = coverSet l r ∧ ∀ i, edge (rectRow l r) i = send l r i := by
  let v := send l r
  let x := stack 32 (v 1) (v 2)
  let y := stack 32 (v 0) x
  let z := stack 8 (coverSet l r) y
  have assemble (a b c d e : Nat) :
      a+(b <<< 8)+(c <<< 16)+(d <<< 48)+(e <<< 80) =
      stack 8 a (stack 8 b (stack 32 c (stack 32 d e))) := by
    simp only [stack,Nat.shiftLeft_eq,Nat.add_mul,Nat.add_assoc,Nat.mul_assoc,← Nat.pow_add]
    <;> try simp only [show (32:Nat)+8+8=48 by decide,show (8:Nat)+8=16 by decide,show (32:Nat)+(32+(8+8))=80 by decide,show (32:Nat)+(8+8)=48 by decide]
  have eq : rectRow l r = stack 8 (spokeSet l r) z :=
    assemble (spokeSet l r) (coverSet l r) (v 0) (v 1) (v 2)
  have a := unpack 8 _ z (spokeBound l r)
  have b := unpack 8 _ y (coverBound l r)
  have c := unpack 32 _ x (sendBound l r 0)
  have d := unpack 32 _ (v 2) (sendBound l r 1)
  rw [eq]
  refine ⟨a.1,by rw [a.2]; exact b.1,?_⟩
  have h : stack 8 (spokeSet l r) z >>> 16 = y := by
    rw [show 16 = 8+8 by decide,Nat.shiftRight_add,a.2]
    exact b.2
  intro i
  rw [edge,Nat.shiftRight_add,h]
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
  · exact c.1
  · change (stack 32 (v 0) x >>> 32)%2^32 = v 1
    rw [c.2]
    exact d.1
  change (stack 32 (v 0) x >>> (32+32))%2^32 = v 2
  rw [Nat.shiftRight_add,c.2]
  change (stack 32 (v 1) (v 2) >>> 32)%2^32 = v 2
  rw [d.2,Nat.mod_eq_of_lt (sendBound l r 2)]
lemma low (x : Nat) (j w : Nat) (hj : j < w) :
    (x % 2^w).testBit j = x.testBit j := by simp [Nat.testBit_mod_two_pow,hj]
def ofs (b : Bool) (k : Nat) := if b then k else 0
lemma joinBit {x : Nat} (y w : Nat) (hx : x < 2^w) (s : Bool) (i : Nat) (hi : i < w) :
    (x + 2^w*y).testBit (ofs s w + i) = (if s then y else x).testBit i := by
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx]
  cases s <;> simp [ofs,hi]
lemma high {x k i : Nat} (h : x < 2^k) (le : k ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le))

def swapBits (x d m : Nat) :=
  let v := (x ^^^ (x >>> d)) &&& m
  x ^^^ v ^^^ (v <<< d)
def fromBit (d m k : Nat) :=
  if m.testBit k then k+d else if k ≥ d ∧ m.testBit (k-d) then k-d else k
lemma shifted (x d m k : Nat)
    (h : m.testBit k = true → k ≥ d → m.testBit (k-d) = false) :
    (swapBits x d m).testBit k = x.testBit (fromBit d m k) := by
  simp only [swapBits,fromBit,Nat.testBit_xor,Nat.testBit_shiftRight,Nat.testBit_and,
    Nat.testBit_shiftLeft]
  by_cases a : k ≥ d
  · have eq : d+(k-d) = k := by omega
    by_cases b : m.testBit k = true
    · simp [a,b,h b a,Nat.add_comm d k]
    by_cases c : m.testBit (k-d) = true <;>
      simp [a,b,c,eq,Bool.xor_comm]
  by_cases b : m.testBit k = true <;> simp [a,b,Nat.add_comm d k]
lemma tr_bit (x : Nat) (s : Bool) (i j : J) :
    (tr x).testBit (ofs s 16+(4*i.val+j.val)) =
    x.testBit (ofs s 16+(4*j.val+i.val)) := by
  let k := ofs s 16+(4*i.val+j.val)
  have h : ∀ s i j, let k := ofs s 16+(4*(i:J).val+(j:J).val)
                    let z := fromBit 6 0xcc00cc k
                    (Nat.testBit 0xcc00cc k = true → k ≥ 6 → Nat.testBit 0xcc00cc (k-6) = false) ∧
                    (Nat.testBit 0xa0a0a0a z = true → z ≥ 3 → Nat.testBit 0xa0a0a0a (z-3) = false) ∧
                    fromBit 3 0xa0a0a0a z = ofs s 16+(4*j.val+i.val) := by decide +kernel
  obtain ⟨p,q,e⟩ := h s i j
  change (swapBits (swapBits x 3 0xa0a0a0a) 6 0xcc00cc).testBit k = _
  rw [shifted _ _ _ _ p, shifted _ _ _ _ q,e]

lemma four (p : J → J) (t : Nat) : perm4 p t < 16 ∧
    ∀ i : J, (perm4 p t).testBit i.val = t.testBit (p i).val := by
  have bits : ∀ a b c d : Bool, let n : Nat := (if a then 1 else 0) +
      (if b then 2 else 0) + (if c then 4 else 0) + (if d then 8 else 0)
      n < 16 ∧ n.testBit 0 = a ∧ n.testBit 1 = b ∧ n.testBit 2 = c ∧ n.testBit 3 = d := by decide
  obtain ⟨h,a,b,c,d⟩ := bits (t.testBit (p 0).val) (t.testBit (p 1).val)
    (t.testBit (p 2).val) (t.testBit (p 3).val)
  refine ⟨h,?_⟩
  intro i
  have v := (by decide : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  rcases v with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  exact d
lemma nest {x : Nat} (y w : Nat) (hx : x < 2^w) (i : Nat) :
    (x + (y <<< w)).testBit i = if i < w then x.testBit i else y.testBit (i-w) := by
  rw [Nat.shiftLeft_eq,Nat.mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hx]
lemma sixteen (p : J → J) (t : Nat) : perm16 p t < 65536 ∧
    ∀ i j : J, (perm16 p t).testBit (4*i.val+j.val) = t.testBit (4*(p i).val+(p j).val) := by
  let L := fun i => perm4 p (t >>> (4*(p i).val))
  have a : ∀ i, L i < 16 := fun i => (four _ _).1
  have b := a 0
  have c := a 1
  have d := a 2
  have e := a 3
  have hx : L 0 + (L 1 <<< 4) < 2^8 := by rw [Nat.shiftLeft_eq]; omega
  have hy : L 0 + (L 1 <<< 4) + (L 2 <<< 8) < 2^12 := by rw [Nat.shiftLeft_eq (L 2)]; omega
  change L 0 + (L 1 <<< 4) + (L 2 <<< 8) + (L 3 <<< 12) < 65536 ∧ _
  refine ⟨by rw [Nat.shiftLeft_eq (L 3)]; omega,?_⟩
  intro i j
  have g : (L i).testBit j.val = t.testBit (4*(p i).val+(p j).val) := by
    unfold L
    rw [(four _ _).2, Nat.testBit_shiftRight]
  unfold perm16
  rw [←g,nest _ 12 hy, nest _ 8 hx,nest _ 4 b]
  have v := (by decide : ∀ i : J, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
  rcases v with rfl|rfl|rfl|rfl <;> simp <;> (try split_ifs) <;> first | rfl | omega
lemma pickHalf (g : Rot) (s : Bool) (x w j : Nat) :
    (half g s w x).testBit j = x.testBit (ofs (s ^^ flip g) w + j) := by
  unfold half
  cases s <;> cases flip g <;> simp [ofs,Nat.testBit_shiftRight]
lemma flagsBit (g : Rot) (x : Nat) (s : Bool) (i : J) :
    (flags g x).testBit (ofs s 4+i.val) =
      x.testBit (ofs (s ^^ flip g) 4+(move g s i).val) := by
  unfold flags
  rw [nest _ 4 (four _ _).1]
  cases s <;> simp [ofs,i.isLt,(four _ _).2,pickHalf]
lemma rotateBit (g : Rot) (x : Nat) (s : Bool) (i j : J) :
    (rotate g x).testBit (ofs s 16+(4*i.val+j.val)) =
    x.testBit (ofs (s ^^ flip g) 16+(4*(move g s i).val+(move g s j).val)) := by
  have b : 4*i.val+j.val < 16 := by omega
  unfold rotate
  rw [nest _ 16 (sixteen _ _).1]
  cases s <;> simp [ofs,b,(sixteen _ _).2,pickHalf]
lemma flagsBound (g : Rot) (x : Nat) : flags g x < 256 := by
  have a := (four (move g false) (half g false 4 x)).1
  have b := (four (move g true) (half g true 4 x)).1
  rw [flags,Nat.shiftLeft_eq]; omega
lemma rotateBound (g : Rot) (x : Nat) : rotate g x < 2^32 := by
  have a := (sixteen (move g false) (half g false 16 x)).1
  have b := (sixteen (move g true) (half g true 16 x)).1
  rw [rotate,Nat.shiftLeft_eq]; omega
lemma flagEq {x y : Nat} (a : x < 256) (b : y < 256)
    (h : ∀ s (i : J), x.testBit (ofs s 4+i.val) = y.testBit (ofs s 4+i.val)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 4
  · simpa [ofs] using h false ⟨k,hk⟩
  by_cases t : k < 8
  · simpa [ofs,show 4+(k-4) = k by omega] using h true ⟨k-4,by omega⟩
  rw [high (k:=8) a (by omega),high (k:=8) b (by omega)]
lemma edgeEq {x y : Nat} (a : x < 2^32) (b : y < 2^32)
    (h : ∀ s (i j : J), x.testBit (ofs s 16+(4*i.val+j.val)) =
      y.testBit (ofs s 16+(4*i.val+j.val))) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases t : k < 32
  · let i : J := ⟨k%16/4,by omega⟩
    let j : J := ⟨k%4,by omega⟩
    let s := decide (k ≥ 16)
    have eq : k = ofs s 16+(4*i.val+j.val) := by
      unfold ofs s i j
      split <;> simp_all only [decide_eq_true_eq] <;> omega
    rw [eq]; exact h s i j
  rw [high a (by omega),high b (by omega)]

lemma trBound {x : Nat} (h : x < 2^32) : tr x < 2^32 := by
  have aux (t d m : Nat) (k : t < 2^32) (z : m*2^d < 2^32) (w : m < 2^32) :
      swapBits t d m < 2^32 := by
    have le : (t ^^^ (t >>> d)) &&& m ≤ m := Nat.and_le_right
    apply Nat.xor_lt_two_pow (Nat.xor_lt_two_pow k (lt_of_le_of_lt le w))
    rw [Nat.shiftLeft_eq]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ le) z
  exact aux _ 6 0xcc00cc (aux x 3 0xa0a0a0a h (by decide) (by decide)) (by decide) (by decide)

lemma sendBit (l r : Nat) (k : Fin 3) (s : Bool) (i j : J) :
    (send l r k).testBit (ofs s 16+(4*i.val+j.val)) =
    (cell (if s then r else l) k).testBit (4*i.val+j.val) := by
  have w : cell l k < 2^16 := Nat.mod_lt _ (by decide)
  unfold send
  change (cell l k + 2^16*cell r k).testBit _ = _
  rw [joinBit _ 16 w _ _ (by omega)]
  cases s <;> rfl
lemma trSend (a : Legal d) (b : Legal e) (f : Order) (k : Fin 3) :
    tr (send (raw d f) (raw e f) k) =
    send (raw d (child f k)) (raw e (child f k)) k := by
  apply edgeEq (trBound (sendBound _ _ _)) (sendBound _ _ _)
  intro s i j
  rw [tr_bit,sendBit,sendBit]
  cases s
  · exact Bool.eq_iff_iff.mpr (reciprocal a j i k)
  exact Bool.eq_iff_iff.mpr (reciprocal b j i k)


structure Change (g : Rot) (p : Equiv.Perm (Fin 3)) (l r u v : Nat) : Prop where
  active : spokeSet u v = flags g (spokeSet l r)
  colors : coverSet u v = flags g (coverSet l r)
  links : ∀ i, send u v i = rotate g (send l r (p i))

lemma sendFlags (l r : Nat) (s : Bool) (i : J) :
    (spokeSet l r).testBit (ofs s 4+i.val) = (avail (if s then r else l)).testBit i.val ∧
    (coverSet l r).testBit (ofs s 4+i.val) = (lamps (if s then r else l)).testBit i.val := by
  constructor
  · have h : avail l < 2^4 := Nat.mod_lt _ (by decide)
    change (avail l + 2^4*avail r).testBit _ = _
    rw [joinBit _ _ h _ _ i.isLt]
    cases s <;> rfl
  have h : lamps l < 2^4 := Nat.mod_lt _ (by decide)
  change (lamps l + 2^4*lamps r).testBit _ = _
  rw [joinBit _ _ h _ _ i.isLt]
  cases s <;> rfl

lemma restrict (m : T → T) (bijection : Function.Bijective m) (x y i j : Nat)
    (hy : ∀ n : T, y.testBit n.val = x.testBit (m n).val)
    (hi : ∀ n : T, (info n).testBit i = (info (m n)).testBit j) :
    (outputs y).testBit i = (outputs x).testBit j := by
  apply Bool.eq_iff_iff.mpr
  rw [outputs,outputs,gathered,gathered]
  constructor
  · rintro ⟨n,h,a⟩
    exact ⟨m n,(hy n).symm.trans h,(hi n).symm.trans a⟩
  rintro ⟨n,h,a⟩
  obtain ⟨t,rfl⟩ := bijection.2 n
  exact ⟨t,(hy t).trans h,(hi t).trans a⟩

lemma applyMove (g : Rot) (p : Fin 6) (u v x y : Nat)
    (hy : ∀ s : Bool, ∀ n : T, (if s then y else x).testBit n.val =
      (if s ^^ flip g then v else u).testBit (moved g p s n).val) :
    Change g (side p) (outputs u) (outputs v) (outputs x) (outputs y) := by
  have eq (s : Bool) (a b : Nat)
      (e : ∀ n, (info n).testBit a = (info (moved g p s n)).testBit b) :
      (if s then outputs y else outputs x).testBit a =
      (if s ^^ flip g then outputs v else outputs u).testBit b := by
    simpa only [apply_ite outputs] using restrict _ (moved_bij g p s) _ _ _ _ (hy s) e
  constructor
  · apply flagEq (spokeBound _ _) (flagsBound _ _)
    intro s i
    rw [flagsBit,(sendFlags _ _ _ _).1,(sendFlags _ _ _ _).1]
    unfold avail
    change ((_ >>> _) % 2^4).testBit _ = ((_ >>> _) % 2^4).testBit _
    rw [low _ _ 4 i.isLt,low _ _ 4 (move g s i).isLt,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact eq s _ _ (fun n => (movedInfo g p s n i).1)
  · apply flagEq (coverBound _ _) (flagsBound _ _)
    intro s i
    rw [flagsBit,(sendFlags _ _ _ _).2,(sendFlags _ _ _ _).2]
    unfold lamps
    change ((_ >>> _) % 2^4).testBit _ = ((_ >>> _) % 2^4).testBit _
    rw [low _ _ 4 i.isLt,low _ _ 4 (move g s i).isLt,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact eq s _ _ (fun n => (movedInfo g p s n i).2.1)
  intro k
  apply edgeEq (sendBound _ _ _) (rotateBound _ _)
  intro s i j
  rw [rotateBit,sendBit,sendBit]
  unfold cell
  change ((_ >>> _) % 2^16).testBit _ = ((_ >>> _) % 2^16).testBit _
  rw [low _ _ 16 (by omega),low _ _ 16 (by omega),Nat.testBit_shiftRight,Nat.testBit_shiftRight,
    ← Nat.add_assoc,← Nat.add_assoc]
  exact eq s _ _ (fun n => (movedInfo g p s n i).2.2 j k)

def OrbitInverse := ∀ g h : Rot, ∃ t : Rot,
    (∀ x y, x < 256 → flags g x = flags h y → x = flags t y) ∧
    ∀ x y, x < 2^32 → rotate g x = rotate h y → x = rotate t y
lemma Change.finish {g p l r u v} (inv : OrbitInverse) (h : Change g p l r u v)
    (done : Final (rectRow u v)) : Final (rectRow l r) := by
  obtain ⟨z,m,q,b,x,y,w⟩ := done
  obtain ⟨t,a,c⟩ := inv g q
  rw [(decode _ _).1,h.active] at x
  rw [(decode _ _).2.1,h.colors] at y
  refine ⟨z,m,t,p.symm.trans b,?_,?_,?_⟩
  · rw [(decode _ _).1]; exact a _ _ (spokeBound _ _) x
  · rw [(decode _ _).2.1]; exact a _ _ (coverBound _ _) y
  intro i
  have r := w (p.symm i)
  rw [(decode _ _).2.2,h.links,Equiv.apply_symm_apply] at r
  rw [(decode _ _).2.2,Equiv.trans_apply]
  exact c _ _ (sendBound _ _ _) r

def axis (s : Bool) (x : Nat) := if s then sideB x else sideA x
lemma changed (s : Bool) (g : Rot) (l r : Nat) :
    axis s (flags g (spokeSet l r)) =
      perm4 (move g s) (avail (if s ^^ flip g then r else l)) := by
  let L := perm4 (move g false) (half g false 4 (spokeSet l r))
  let R := perm4 (move g true) (half g true 4 (spokeSet l r))
  have a : L < 16 := (four _ _).1
  have b : axis s (flags g (spokeSet l r)) = if s then R else L := by
    change axis s (L + (R <<< 4)) = _
    cases s <;> simp [axis,sideA,sideB,Nat.shiftLeft_eq] <;> omega
  rw [b]
  have z : (if s then R else L) = perm4 (move g s) (half g s 4 (spokeSet l r)) := by
    cases s <;> rfl
  rw [z]
  unfold perm4
  simp only [pickHalf,(sendFlags _ _ _ _).1]

lemma preserve (g : Rot) (s : Bool) {x : Nat} (a : x < 16)
    (b : IsTwo (perm4 (move g s) x)) : IsTwo x :=
  (by unfold IsTwo;decide +kernel :
    ∀ g s (t : Fin 16), IsTwo (perm4 (move g s) t.val) → IsTwo t.val) g s ⟨x,a⟩ b

lemma adjusted {g p l r u v} (h : Change g p l r u v)
    (s : Bool) (k : Fin 3) (i j : J) :
    (cell (if s then v else u) k).testBit (4*i.val+j.val) =
    (cell (if s ^^ flip g then r else l) (p k)).testBit (4*(move g s i).val+(move g s j).val) := by
  rw [←sendBit,h.links,rotateBit,sendBit]

def Banked (d : Book) := Legal d ∧ Separate d ∧ Octagon.Contact d
lemma banked (s : Bool) (g : Rot) (l : Banked d) (r : Banked e) :
    Banked (if s ^^ flip g then e else d) := by split <;> assumption
lemma stage {g p u v} {f : Order} (h : Change g p (raw d f) (raw e f) u v)
    (l : Banked d) (r : Banked e) :
    ValidAt u v (fun k => flags g (act d e f (p k))) := by
  let D := fun s : Bool => if s ^^ flip g then e else d
  let A := fun s k => avail (raw (D s) (child f (p k)))
  have eq (s : Bool) (k : Fin 3) : axis s (flags g (act d e f (p k))) =
      perm4 (move g s) (A s k) := by
    rw [act,changed]; unfold A D; split <;> rfl
  have small (s : Bool) (k) : A s k < 16 := Nat.mod_lt _ (by decide)
  have both (i j : Fin 3) (ij : i ≠ j) (s : Bool) :
      Contact (axis s (flags g (act d e f (p i)))) (axis s (flags g (act d e f (p j)))) := by
    rw [eq,eq]
    obtain ⟨a,b,c,x,y,ab,ac,bc,_⟩ := neighbors _ _ (p.injective.ne ij)
    have z : Banked (D s) := banked s g l r
    obtain ⟨w,a1,a2⟩ := z.2.2 (f a) (f b) (f c) (f.injective.ne ab) (f.injective.ne ac) (f.injective.ne bc)
    obtain ⟨t,rfl⟩ := (by decide +kernel : ∀ g s w, ∃ t, move g s t = w) g s w
    have q : (A s i).testBit (move g s t).val = true := (labels z.1 x _).mpr a1
    have o : (A s j).testBit (move g s t).val = true := (labels z.1 y _).mpr a2
    intro _ _ bad
    have b := congrArg (fun m : Nat => m.testBit t.val) bad
    simp [Nat.testBit_and,(four _ _).2,q,o] at b
  have restrictAt (k : Fin 3) (s : Bool) : Respects (axis s (flags g (act d e f (p k))))
      (other (if s then v else u) k) := by
    rw [eq]
    intro two i j a b
    rw [(four _ _).2] at a b
    have z : Banked (D s) := banked s g l r
    have ban (w : Fin 3) (kw : k ≠ w) :
        ¬(cell (if s then v else u) w).testBit (4*i.val+j.val) := by
      rw [adjusted h]
      have g1 := respects (f:=f) z.1 z.2.1 (p.injective.ne kw)
        (preserve _ _ (small s k) two) _ _ a b
      have eq : (if s ^^ flip g then raw e f else raw d f) = raw (D s) f := by
        unfold D; split <;> rfl
      rw [eq]
      exact g1
    simp [other,Nat.testBit_or,ban (k+1) ((by decide : ∀ k : Fin 3, k ≠ k+1) k),
      ban (k+2) ((by decide : ∀ k : Fin 3, k ≠ k+2) k)]
  exact ⟨fun _ => flagsBound _ _,fun i j t => ⟨both i j t false,both i j t true⟩,
    fun k => ⟨restrictAt k false,restrictAt k true⟩⟩

lemma transposeTurn (g : Rot) (m : Nat) : tr (rotate g m) = rotate g (tr m) := by
  apply edgeEq (trBound (rotateBound g m)) (rotateBound _ _)
  intro s i j
  rw [tr_bit,rotateBit,rotateBit,tr_bit]

lemma child_twice (f : Order) (i : Fin 3) : child (child f i) i = f := by
  apply Equiv.ext; intro x
  change f (step i (step i x)) = _
  rw [twice]
def ScoreStable (r : Score) := ∀ g m x y, m < 2^32 → x < 256 → y < 256 →
  r (rotate g m) (flags g x) (flags g y) = r m x y
def Survey (d e : Book) (r : Score) := ∀ f : Order, ∃ g p l u,
  Change g p (raw d f) (raw e f) l u ∧ Descent r tr Final l u


/- Reverse an exchange by transposing both matrices. A strict decrease
cannot persist, so every realized row is a final row. -/
lemma resolved (r : Score) (inv : OrbitInverse) (stable : ScoreStable r)
    (bound : ∀ x y z, r x y z ≤ 9) (left : Banked d) (right : Banked e)
    (check : Survey d e r) :
    ∀ f : Order, Final (rectRow (raw d f) (raw e f)) := by
  refine descend r ?_ bound
  intro f
  obtain ⟨g,p,l,u,h,c⟩ := check f
  have fw (i : Fin 3) :
      r (send l u i) (spokeSet l u) (flags g (act d e f (p i))) =
      level d e r f (p i) := by
    rw [h.links,h.active]
    exact stable _ _ _ _ (sendBound _ _ _) (spokeBound _ _) (spokeBound _ _)
  have bw (i : Fin 3) :
      r (tr (send l u i)) (flags g (act d e f (p i))) (spokeSet l u) =
      level d e r (child f (p i)) (p i) := by
    rw [h.links,h.active,transposeTurn,trSend left.1 right.1]
    unfold level act
    rw [child_twice]
    exact stable _ _ _ _ (sendBound _ _ _) (spokeBound _ _) (spokeBound _ _)
  rcases c _ (stage h left right) with win|fall
  · left
    refine ⟨h.finish inv (win 0).2,?_⟩
    intro j
    have t := (win (p.symm j)).1
    rwa [fw,Equiv.apply_symm_apply] at t
  right
  intro j
  obtain ⟨i,z⟩ := fall (p.symm j)
  rw [bw,fw,Equiv.apply_symm_apply] at z
  exact ⟨p i,z⟩

end Octagon.Rows
namespace Octagon.Rows
def prodRot (g h : Rot) : Rot := ⟨(0x1230567489abcdef23016745b89afcde30127456ab89efcd012345679ab8defc47650321edcfa98b54761032dcfe98ba65472103cfed8ba976543210fedcba989ab8defc01234567ab89efcd30127456b89afcde2301674589abcdef12305674cfed8ba965472103dcfe98ba54761032edcfa98b47650321fedcba9876543210 >>> (64*g.val+4*h.val))%16,by omega⟩
def invRot (g : Rot) : Rot := ⟨(0xcdefba9876541230 >>> (4*g.val))%16,by omega⟩
lemma prod_bit : ∀ (g h : Rot) (s : Bool),
    ((s ^^ flip h) ^^ flip g) = (s ^^ flip (prodRot g h)) ∧
    ∀ i, move g (s ^^ flip h) (move h s i) = move (prodRot g h) s i := by decide +kernel
lemma rotate_prod (g h : Rot) (m : Nat) :
    rotate h (rotate g m) = rotate (prodRot g h) m := by
  apply edgeEq (rotateBound ..) (rotateBound ..)
  intro s i j
  simp only [rotateBit,(prod_bit g h s).1,(prod_bit g h s).2]
lemma flags_prod (g h : Rot) (m : Nat) :
    flags h (flags g m) = flags (prodRot g h) m := by
  apply flagEq (flagsBound ..) (flagsBound ..)
  intro s i
  simp only [flagsBit,(prod_bit g h s).1,(prod_bit g h s).2]
lemma unit_rot : ∀ s i, move 0 s i = i := by decide +kernel
lemma rotate_id {m : Nat} (hm : m < 2^32) : rotate 0 m = m := by
  apply edgeEq (rotateBound ..) hm
  intro s i j
  simp only [rotateBit,unit_rot,show flip 0 = false by decide,Bool.xor_false]
lemma flags_id {m : Nat} (hm : m < 256) : flags 0 m = m := by
  apply flagEq (flagsBound ..) hm
  intro s i
  simp only [flagsBit,unit_rot,show flip 0 = false by decide,Bool.xor_false]
lemma inverse_prod : ∀ g, prodRot g (invRot g) = 0 := by decide +kernel
lemma cancel_rotate (g h : Rot) {x y : Nat} (hx : x < 2^32)
    (e : rotate g x = rotate h y) : x = rotate (prodRot h (invRot g)) y := by
  rw [←rotate_prod,←e,rotate_prod,inverse_prod,rotate_id hx]
lemma cancel_flags (g h : Rot) {x y : Nat} (hx : x < 256)
    (e : flags g x = flags h y) : x = flags (prodRot h (invRot g)) y := by
  rw [←flags_prod,←e,flags_prod,inverse_prod,flags_id hx]
def rearrange (g : Rot) : Equiv.Perm Rot :=
  ⟨prodRot g,prodRot (invRot g),
    (by exact (by decide +kernel : ∀ g h : Rot, prodRot (invRot g) (prodRot g h) = h) g),
    (by exact (by decide +kernel : ∀ g h : Rot, prodRot g (prodRot (invRot g) h) = h) g)⟩
end Octagon.Rows


/- Enlarge two compatible sets of traces, keeping their occupied spokes
fixed. Canonical maximal pairs provide a finite cover of the choices. -/
namespace Octagon.Color.Box
open Rows
def dm (a b : Fin 8) : Fin 8 := ⟨(0x5397760af2e4c1de5298bbcd67443b3e21a9f50d1fac688 >>> (24*a.val+3*b.val))%8,by omega⟩
def gm (a b : Rot) : Rot := ⟨(0x1230567489abcdef23016745b89afcde30127456ab89efcd012345679ab8defc47650321edcfa98b54761032dcfe98ba65472103cfed8ba976543210fedcba989ab8defc01234567ab89efcd30127456b89afcde2301674589abcdef12305674cfed8ba965472103dcfe98ba54761032edcfa98b47650321fedcba9876543210 >>> (64*a.val+4*b.val))%16,by omega⟩
def pm (a b : Fin 6) : Fin 6 := ⟨(0x5395306c2254e521a6ac06c688 >>> (18*a.val+3*b.val))%8%6,by omega⟩

set_option maxHeartbeats 6000000 in
lemma dmul : ∀ a b n, glide a 0 (glide b 0 n) = glide (dm a b) 0 n := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma pmul : ∀ p q n, glide 0 p (glide 0 q n) = glide 0 (pm p q) n := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma shuffle : ∀ a p n, glide a 0 (glide 0 p n) = glide 0 p (glide a 0 n) := by decide +kernel
lemma gmul : ∀ a b s, dm (face a (s ^^ flip b)) (face b s) = face (gm a b) s ∧
  ((s ^^ flip b) ^^ flip a) = (s ^^ flip (gm a b)) := by decide +kernel

abbrev Choice := Bool → T → Prop
def pull (D : Choice) (g : Rot) (p : Fin 6) : Choice :=
  fun s n => D (s ^^ flip g) (moved g p s n)

lemma action (g h : Rot) (p q : Fin 6) (s : Bool) (n : T) :
    moved g p (s ^^ flip h) (moved h q s n) = moved (gm g h) (pm p q) s n := by
  unfold moved
  rw [factor _ p, factor _ q,shuffle,dmul,pmul,(gmul g h s).1,← factor]

lemma actionPull (D : Choice) (g h : Rot) (p q : Fin 6) :
    pull (pull D g p) h q = pull D (gm g h) (pm p q) := by
  funext s n
  unfold pull
  rw [action,(gmul g h s).2]

lemma identity (D : Choice) : pull D 0 0 = D := by
  funext s n
  unfold pull
  rw [(by decide +kernel : ∀ (s : Bool) n, moved 0 0 s n = n) s n]
  cases s <;> rfl

def Good (D : Choice) := ∀ n m, D false n → D true m → (bad n).testBit m.val = false

def Pres (g : Rot) (p : Fin 6) :=
  ∀ (n m : T), (bad n).testBit m.val = true →
    let a := moved g p false n
    let b := moved g p true m
    if flip g then (bad b).testBit a.val = true else (bad a).testBit b.val = true

lemma Good.apply {D : Choice} (h : Good D) {g p} (b : Pres g p) : Good (pull D g p) := by
  intro n m hn hm
  by_contra! no
  have t := b n m (by simpa using no)
  unfold pull at hn hm
  dsimp only at t
  cases k : flip g <;> simp only [k,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_false,if_true] at hn hm t
  · exact Bool.false_ne_true ((h _ _ hn hm).symm.trans t)
  exact Bool.false_ne_true ((h _ _ hm hn).symm.trans t)

def Holds (g : Rot) (p : Fin 6) := ∀ D, Good D → Good (pull D g p)
lemma mul {g h p q} (a : Holds g p) (b : Holds h q) : Holds (gm g h) (pm p q) :=
  fun D x => (actionPull D g h p q) ▸ b _ (a _ x)
set_option maxHeartbeats 12000000 in
lemma gen1_0 : Holds 1 0 :=
  fun _ h => Good.apply h (by unfold Pres; decide +kernel : Pres 1 0)
set_option maxHeartbeats 12000000 in
lemma gen4_0 : Holds 4 0 :=
  fun _ h => Good.apply h (by unfold Pres; decide +kernel : Pres 4 0)
set_option maxHeartbeats 12000000 in
lemma gen8_0 : Holds 8 0 :=
  fun _ h => Good.apply h (by unfold Pres; decide +kernel : Pres 8 0)
set_option maxHeartbeats 12000000 in
lemma gen0_1 : Holds 0 1 :=
  fun _ h => Good.apply h (by unfold Pres; decide +kernel : Pres 0 1)
set_option maxHeartbeats 12000000 in
lemma gen0_2 : Holds 0 2 :=
  fun _ h => Good.apply h (by unfold Pres; decide +kernel : Pres 0 2)
lemma derived {g h p q a b} (x : Holds g p) (y : Holds h q)
    (e : gm g h = a ∧ pm p q = b) : Holds a b := by
  rw [← e.1,← e.2]
  exact mul x y

lemma ring (g : Rot) : Holds g 0 := by
  have h : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14 ∨ g = 15 := (by decide +kernel : ∀ g : Rot, g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 ∨ g = 6 ∨ g = 7 ∨ g = 8 ∨ g = 9 ∨ g = 10 ∨ g = 11 ∨ g = 12 ∨ g = 13 ∨ g = 14 ∨ g = 15) g
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun D x => (identity D).symm ▸ x
  · exact gen1_0
  · apply derived gen1_0 gen1_0; decide +kernel
  · apply derived (mul gen1_0 gen1_0) gen1_0; decide +kernel
  · exact gen4_0
  · apply derived gen1_0 gen4_0; decide +kernel
  · apply derived (mul gen1_0 gen1_0) gen4_0; decide +kernel
  · apply derived gen4_0 gen1_0; decide +kernel
  · exact gen8_0
  · apply derived gen8_0 gen1_0; decide +kernel
  · apply derived (mul gen1_0 gen1_0) gen8_0; decide +kernel
  · apply derived gen1_0 gen8_0; decide +kernel
  · apply derived gen8_0 gen4_0; decide +kernel
  · apply derived (mul gen8_0 gen1_0) gen4_0; decide +kernel
  · apply derived (mul gen1_0 gen4_0) gen8_0; decide +kernel
  · apply derived gen4_0 gen8_0; decide +kernel
lemma link (g : Fin 6) : Holds 0 g := by
  have h : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := (by decide +kernel : ∀ g : Fin 6, g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5) g
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun D x => (identity D).symm ▸ x
  · exact gen0_1
  · exact gen0_2
  · apply derived gen0_2 gen0_1; decide +kernel
  · apply derived gen0_1 gen0_2; decide +kernel
  · apply derived (mul gen0_1 gen0_2) gen0_1; decide +kernel
lemma closed (g : Rot) (p : Fin 6) : Holds g p := by
  have h := mul (ring g) (link p)
  rwa [(by decide +kernel : ∀ g, gm g 0 = g) g,(by decide +kernel : ∀ p, pm 0 p = p) p] at h

end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows
def token (d : Nat) (i : Nat) : Nat := Nat.mod (Nat.shiftRight d (Nat.mul 24 i)) 16777216
def target (d i : Nat) := (d >>> (120*i)) % 2^120
def block (j : Nat) : Nat := Nat.shiftLeft 32767 (Nat.mul 15 j)
def bit (x : Nat) := Nat.shiftLeft 1 x
def mask (m x : Nat) := Nat.xor m (Nat.land m x)
def disj (m x : Nat) := Nat.beq (Nat.land m x) 0
def bads (x : Nat) : Nat := if Nat.ble 60 x then bad ⟨(x-60)%60,by omega⟩
  else Nat.shiftLeft (bad ⟨x%60,by omega⟩) 60
def force (z m x : Nat) : Bool := (!disj z (bit x)) && disj m (bads x)
def source (g : Rot) (p : Fin 6) (x : Nat) : Nat :=
  let s := Nat.ble x 59
  let k := moved g p s ⟨x%60,by omega⟩
  Nat.add k.val (if s ^^ flip g then 0 else 60)
end Octagon.Color.Box
namespace Octagon.Color.Box
open Rows

def seek (z m : Nat) (g : Rot) (p : Fin 6) : Nat → Nat → Nat
 | 0, _ => 0
 | k+1, y =>
   if Nat.beq y 0 then 0 else
   let x := Nat.log2 y
   if Nat.ble x 119 && force z m (source g p x) then
     Nat.lor (bit x) (seek z m g p k (mask y (bit x)))
   else 0
def better (z stab m w x : Nat) : Bool :=
  let gc := Nat.add (Nat.sub x 240) (Nat.mul 12 (Nat.mod w 8))
  let g : Rot := ⟨gc%16,by omega⟩
  let p : Fin 6 := ⟨(gc/16)%6,by omega⟩
  let a := Nat.mod (Nat.div w 8) 128
  let y := Nat.lor (bit a) (Nat.land m (Nat.shiftLeft (Nat.shiftRight m a) a))
  (!disj stab (bit g.val)) && Nat.ble (Nat.add m 1) (seek z m g p 12 y)

def pos (a : Nat) := Nat.mod a 65536
def cargo (a : Nat) := Nat.shiftRight a 16
def code (i d : Nat) := Nat.add (Nat.mod i 65536) (Nat.shiftLeft d 16)
def advance (a i : Nat) := code (Nat.add (pos a) i) (cargo a)
def emit (a m k : Nat) := code (pos a+k) (m + (cargo a <<< 120))
def afterStep (k : Nat → Nat) (n : Nat) := Nat.casesOn (motive:=fun _ => Nat) n 0 (fun i => k (i+1))

/-- Each query uses a 4-bit prefix and the number of following bits set by
the prefix. Soundness only uses the decoded instruction at the current cursor. -/
def prefixAt (t : Nat) := Nat.mod (Nat.shiftRight 0x8665198265c5960e54294084c1930548112034809201480310044000 (Nat.mul 14 (Nat.mod t 16))) 16384
def widthAt (t : Nat) := Nat.add 4 (Nat.mod (prefixAt t) 16)
def instruction (t : Nat) :=
  let p := prefixAt t
  let i := Nat.add (Nat.div p 16) (Nat.mod (Nat.div t 16) (Nat.shiftLeft 1 (Nat.mod p 16)))
  Nat.mod (Nat.shiftRight 0x3bdfbef7e7bcf7eefc7b8f3ec7efb1f5ec7cbb0f3ebbebadfbeb7e7adf8eb7dbacf7eb3d7acf4e93cba4f0e87e79cf4e6fdb99f8e63eb98f1e5fd395f6e53e393f6e4beb90f7e27c788f3e0fc782fbe07e381f5e03eb7ff1df7e779f6ddbef75f7dd7db74f3dd3c773fadcbcb71f6dc3cf6ff0db7ef6df8db7db6cf4dafc36afadabdb69f8da7df67f1d9fc364f7d93d763fad8fdb63f0d87c360f5d83c75ff7d7fc75ef3d77e75cfbd73d755f8d43d74cfbd33d748f5d1bdb45f7d13d343f2d0bcf3ff4cffc33ef0cf7df3af1ce3cf36f3cd3ef34f4ccfdb32f5ccbcf31f7cc3cf30f1cb3e32bf4cabc324f9c8bc321f6c83cb20f1c7fcb1ef3c5fcb11fbc47eb10f2c33e30bf3c2be709fac23db08f2c13e304f7c0fcf02f0bfbe2fdf8bf3cafbf3be7eaf9f8be7daf7f4bd3eef4f4bcfc2f2f3bc7e2f0f7bbfc2ecf8bafcee5f8b87d2cff2b3bc2c5fbb13eec4f8b0fc6c1f9b03d6b2f1ac3d6a8f6a83da9bf1a5fc68af1a23da86f89f3ca78f59abd669f4983d65af194fc233f68cfd222f1827d007ab01e4c079201e40078501e08077e01df4077c01a6c068601a08058b01224047f00f9c03b700bac02c0006d400e80039c0023efbcbbcf2eefcfb1f7ec3e3aff6ebbe3acf2eafdba9f6e9bcfa5f9e83c79bf0e6bd799fbe63cf95f8e43eb8cf5e33d389f9e23eb88f1e07db80f3e03c77df6df3e375f9dd7e374f2dd3c371f5dc7cf6df9dafdb69f9da7cf68fbda3d768f3da3c767f4d97e363f3d8bd761fbd87e760fbd83cf60f2d6bcf59f8d63d74af3d27e741f0d03cf3df8cf3d33bf4ce7ef39face7e339f5ce7c337f0cdbdb33f2ca3cf24f7c8fc321f0c6fd31bf0c63db10f7c43db09f0bffd2fff2bc7eee8f4b27e6bef8ae7d2b8f6abfdaaff4aa7e4079b01e34078901a4c067b017f0049b00f2403b600bb802e200ad802b500ad000e2ef3ebb2f2ebfc7abf3e8fc3a1fae87c7a0f3e47e789f6ddfdb77f1ddfc376fadd3d772f5dc7ef6ff7dafc768f4da3cb5df8d67e759f4d17d743f4cf7e73cf9cdfcf35fbcd3df28f6ca3d324f8c83df18f7c3fd2f8f7aebc6b7f6a3fca7af801e2c078601e0c068d016180581015f804a001268049901230048b01228048300fb003e80078801c0006f401ba0039400e10032000c70031800b9efbe3bdf4ee7e7b1f6ebbc3abf4ea3eba8f7e83cb98fbe27e388f8e07ef7bf1de3cb76f3da7db69f1da3df5ff0d73d345fbd07eb31fac9fd727f2c6fcf08f7b3fd6cef8b2fdac2f1aabc632f880be007a001e74079501dec067a019e406780168805850124403bf00b9401ea0078400d70035800d50034fbcf5ee7dbb8f8ebfc3a0fbe6fcf8cfbe33e375fbdd3ef71f8d93e363f1d8bc347f0d13e2f0f4a8be281f401e3c078a01a3c068e01600057c013f0048f00eec01ef003a400cd00063bbf2ee7efb4f4ed3cbacf0e97dba2fae33df88fbe23cb78f5ddfdf77f3dc7e76ef3d9bc343f3cc3db28f7c83db17f4c4fcf10f4b1be2c3f694be0079a00fb403eb00ee001ee0076801d3002ec00b7e97d3a0f8e67e798f2dd3d372f3dafcf63f4d8bcf47f5ccbc732f0cafcf16f0019fc067e019f4059301640058f0163404950123803ea00f9003cf00ee402e80073c01cc00724001bed3d7a9f9e83eb93f1dcfc73ff5ce3df38f6cabc4079e01a44057d015ec04a200f8003dd00f7002ef0004fb2f3ec3eba8f5e9bc390f5e43cb88f7e03cb70f2dbfd360f4d03d2f9f4b27d262f801e2005b10122003d500f4800d2003380039e8fcf82f3dcbc770f5d83df52f8d03df36f0c4fd0079801e5c079601a0c058e0160c03e900f5003d300bb402ea00b9c01d40039000be0004bb8faec3e78af3e23d747f2d0bc73ff2b07d2aaf801e38078c01ac406ae01aac0595012a003e200f0800ec00308003c00047b4fbeafc7a8f2e63d783f4cdfd311f401e9c07a601e9406880164403e300f8403bc00aec01e60038000d40034000c10005bb8f2e6fc740f6cdfcadaf801a54068a016b805a800f9401e80070800cbec7e7b1f8e83df9bf4e03d770f4db3e36af1016cc03e600f6403be00ba402d7007ac01e5003b800e6e03eecaf801e64069201a30067c00f3002d400afc01c10037c00cf000f7a3f1e2bc788f9cd3e2b2f801e5006a3016c0049e00f7c03d700b8401d2007180014ed3dfb4f0e23d374f7dc7eb46f801e44069a00f5802dc00af801e9006e000b8ec3dfb0f2e03d006a201a7804920121c02c20037000bfe6be007a201ac0049f0125002b900043bcf0e27d0079f01aa003c1000f8003600097a9f4dbfd404ad00bb001e7007800028ee3d007ac01e1c058c00f2c02d300af000db00064000fe8fd3a0f5d9fd73ef801e8c068700f6003c700b6401ec006fc01be01a6404a900b4800d9003440017ee3dc07af01acc06a400fb802e0e4be0058a0129000dd00327a0f401e8403de00f3402db00b4402b80073801cd006e4002101e7002c1e03dc0588012bc01dd0074798f4015fc03d0006ec00d800317b4f601ab004b00030c001ddcfd003db00f3800cce63dc069c0036806a101a7c049cee3d404aa0128402ccddfcb41f4cdbe0069400f2003c600f1002dd00b1fb9fa01abc04ac00f4403c30008805af0169003efe83e79cf0ddbc007b2016b002cf016a405a30164804a301e9006b2012c801d00037bb8f901ab4059e00b4001ca006f3b0f4012cc02e400adc01df01aa403da00f1400cac6be007ad01ea8059f00f2b39f401ea402d6bcbe006aa016a805940076005b200b1800c4016b731f400b7c05a100b5401cbec3d401e40076c02cd0161c01d601ea001dc00b38001a0167001c700073b4f80075c01c80077b42f800764002a01ecc07b0e83d802d8c8be001b7cabe3b0f60071001c3dc7d0059a0166401c500b280040dabe002da00110002600757b8f6ec7d002c9001c800470010402c5001d402cb000900027e8be00069001280049eebe0006a000a400460010c003f00b100030000ac0038001afb9f400168002c00170003b000c8005b001dc02c3000d0006f001500070000c40071000d40037000e80057001d80073001b4004e001440050001d0005600164006700154006e0013c006800130005e00148006c00190005f0017400650016000610013400530012c00660018c00620018000fd (Nat.mul 18 i)) 262144
def runner (z stab cert : Nat) : Nat → Nat → Nat → Nat
 | 0, _, _ => 0
 | d+1, a, m =>
    let r := Nat.shiftRight cert (pos a)
    let t := instruction r
    let x := Nat.mod t 256
    let j := Nat.div t 256
    if Nat.ble x 119 then
      if disj m (bit x) then if force z m x then advance a (widthAt r) else 0
      else afterStep (fun b => runner z stab cert d b (mask m (bads x)))
        (runner z stab cert d (advance a (widthAt r)) (mask m (bit x)))
    else if Nat.ble x 239 then
      let h := block (Nat.mod j 8)
      if (!disj z h) && (Nat.beq (mask (Nat.land m h) (bads (Nat.sub x 120))) 0) then
        runner z stab cert d (advance a (widthAt r)) (mask m (bit (Nat.sub x 120)))
      else 0
    else if Nat.ble x 251 then
      if better z stab m j x then advance a (widthAt r) else 0
    else if Nat.beq x 252 then
      let h := block (Nat.mod j 8)
      if (!disj z h) && disj m h then advance a (widthAt r) else 0
    else emit a m (widthAt r)

end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows
def surface (f : Nat) :=
  (if f.testBit 0 then block 0 else 0) ||| (if f.testBit 1 then block 1 else 0) |||
  (if f.testBit 2 then block 2 else 0) ||| (if f.testBit 3 then block 3 else 0) |||
  (if f.testBit 4 then block 4 else 0) ||| (if f.testBit 5 then block 5 else 0) |||
  (if f.testBit 6 then block 6 else 0) ||| (if f.testBit 7 then block 7 else 0)
def group (f : Nat) : Nat := (0xffff008100000041000000a50000000000000000000000000000000000000000000001010201000100000001001100000000001100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000101000000210000000000000801002100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (16*f))%65536

abbrev Piece := Nat × Nat × Nat
abbrev Rectangle := Nat × Nat
def explore (f m c : Nat) := runner (surface f) (group f) c 100 1 m
def done (b n : Nat) := (! Nat.beq b 0) && Nat.beq (cargo b >>> (120*n)) 0
def project (f : Nat) (q : Piece) : List Rectangle :=
  let b := explore f q.1 q.2.1
  let n := q.2.2
  if done b n then (List.range n).map (fun i =>
    (target (cargo b) i >>> 60, target (cargo b) i % 2^60))
  else [(q.1 >>> 60, q.1 % 2^60)]
def cover (f c : Nat) (pieces : List Piece) :=
  let b := explore f (surface f) c
  done b pieces.length &&
    ((List.range pieces.length).map (target (cargo b)) == pieces.map Prod.fst)

end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows

def Hit (m x : Nat) : Prop := m.testBit x = true
def Incl (a b : Nat) : Prop := ∀ i, Hit a i → Hit b i

lemma dj {m x} : disj m x = true ↔ ∀ i, Hit m i → ¬ Hit x i := by
  simp only [disj,Nat.beq_eq]
  change m &&& x = 0 ↔ _
  constructor
  · intro h i a b
    have := congrArg (fun n => n.testBit i) h
    simp [Nat.testBit_and,show m.testBit i = true from a,show x.testBit i = true from b] at this
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  simpa [Hit,Nat.testBit_and] using h i

lemma djBit {m x} : disj m (bit x) = true ↔ ¬ Hit m x := by
  rw [dj]
  constructor
  · intro h e
    exact h x e (by simp [Hit,bit,Nat.one_shiftLeft])
  intro h i k r
  have : x = i := by simpa [Hit,bit,Nat.one_shiftLeft,Nat.testBit_two_pow] using r
  exact h (this.symm ▸ k)

lemma forced {z m x} : force z m x = true ↔ Hit z x ∧ disj m (bads x) = true := by
  simp [force,← Bool.not_eq_true,djBit]

lemma wiped {m x i} : Hit (mask m x) i ↔ Hit m i ∧ ¬ Hit x i := by
  change (m ^^^ (m &&& x)).testBit i = true ↔ _
  simp only [Hit,Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit i <;> cases x.testBit i <;> decide

lemma included {a m x} (s : Incl a m) (t : disj a x = true) : Incl a (mask m x) :=
  fun i k => wiped.mpr ⟨s _ k,dj.mp t i k⟩

structure Valid (z stab a : Nat) : Prop where
  sub : Incl a z
  full : ∀ i, disj z (block i) ≠ true → disj a (block i) ≠ true
  clean : ∀ x, Hit a x → disj a (bads x) = true
  close : ∀ x, force z a x = true → Hit a x
  top : ∀ g : Rot, Hit stab g.val → ∀ (p : Fin 6) (n : Nat),
    (∀ i, Hit n i → i ≤ 119 ∧ Hit a (source g p i)) → n ≤ a

variable {z stab a m : Nat}
lemma Valid.fill (v : Valid z stab a) (s : Incl a m) (x : Nat) (e : force z m x = true) :
    Hit a x := by
  obtain ⟨h,t⟩ := forced.mp e
  exact v.close x (forced.mpr ⟨h,dj.mpr fun i hi => dj.mp t i (s i hi)⟩)

lemma Valid.trim (v : Valid z stab a) (s : Incl a m) {j x : Nat}
    (k : disj z (block j) ≠ true) (h : Nat.beq (mask (Nat.land m (block j)) (bads x)) 0 = true) :
    ¬ Hit a x := by
  intro t
  apply v.full j k
  apply dj.mpr
  intro i hi hx
  have p := v.clean x t
  have r : Hit (m &&& block j) i := by
    simp only [Hit,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨s _ hi,hx⟩
  have q := wiped.mpr ⟨r,dj.mp p i hi⟩
  have : mask (m &&& block j) (bads x) = 0 := Nat.eq_of_beq_eq_true h
  simp [this,Hit] at q

end Octagon.Color.Box
namespace Octagon.Color.Box
open Rows
variable {z stab a m : Nat}

lemma Valid.transport (v : Valid z stab a) (s : Incl a m)
    (g : Rot) (p : Fin 6) (d : Nat) :
    ∀ y i, Hit (seek z m g p d y) i → i ≤ 119 ∧ Hit a (source g p i) := by
  induction d with
  | zero => simp [seek,Hit]
  | succ k ih =>
    intro y
    rw [seek]
    split
    · simp [Hit]
    dsimp only
    split
    next h =>
      obtain ⟨r,t⟩ := Bool.and_eq_true_iff.mp h
      intro i e
      change ((bit _ ||| seek _ _ _ _ _ _).testBit i = true) at e
      simp only [Nat.testBit_or,Bool.or_eq_true] at e
      rcases e with u|u
      · simp [bit,Nat.one_shiftLeft,Nat.testBit_two_pow] at u
        subst i
        exact ⟨Nat.le_of_ble_eq_true r,v.fill s _ t⟩
      exact ih _ i u
    simp [Hit]

lemma Valid.out (v : Valid z stab a) (s : Incl a m) (x w : Nat)
    (win : better z stab m w x = true) : False := by
  unfold better at win
  dsimp only at win
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp win
  let gc := Nat.add (Nat.sub x 240) (Nat.mul 12 (Nat.mod w 8))
  let g : Rot := ⟨gc%16,by omega⟩
  let p : Fin 6 := ⟨(gc/16)%6,by omega⟩
  let a' := Nat.mod (Nat.div w 8) 128
  let y := Nat.lor (bit a') (Nat.land m (Nat.shiftLeft (Nat.shiftRight m a') a'))
  have act : Hit stab g.val := by
    by_contra k
    have := djBit.mpr k
    rw [this] at e
    contradiction
  have := v.top g act p _ (v.transport s g p 12 y)
  have r : m+1 ≤ seek z m g p 12 y := Nat.le_of_ble_eq_true h
  have q := Nat.le_of_testBit s
  omega

def Record (a z b : Nat) := ∃ j, Incl a (target (cargo b) j) ∧ Incl (target (cargo b) j) z

lemma high {x y k : Nat} (h : x < 2^k) : (x + (y <<< k)) >>> k = y := by
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.add_mul_div_right _ _
    (Nat.two_pow_pos k),Nat.div_eq_of_lt h,Nat.zero_add]

lemma cargoCode (i d) : cargo (code i d) = d := by
  change (i%65536 + (d <<< 16)) >>> 16 = d
  exact high (Nat.mod_lt _ (by decide))

lemma advanceOK {b i} (t : Record a z b) : Record a z (advance b i) := by
  simpa only [Record,advance,cargoCode] using t

set_option maxRecDepth 4096 in
lemma newRecord {b i} (s : Incl a m) (d : Incl m z) (lt : m < 2^120) :
    Record a z (emit b m i) := by
  have e : target (cargo (emit b m i)) 0 = m := by
    rw [emit,cargoCode]
    unfold target
    rw [Nat.mul_zero,Nat.shiftRight_zero,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt lt]
  exact ⟨0,e.symm ▸ s,e.symm ▸ d⟩

lemma preserve {b i} (t : Record a z b) (lt : m < 2^120) :
    Record a z (emit b m i) := by
  obtain ⟨j,s,e⟩ := t
  refine ⟨j+1,?_⟩
  have q : target (cargo (emit b m i)) (j+1) = target (cargo b) j := by
    rw [emit,cargoCode]
    unfold target
    rw [Nat.mul_succ,Nat.add_comm (120*j),Nat.shiftRight_add,high lt]
  rw [q]
  exact ⟨s,e⟩

lemma Valid.success (v : Valid z stab a) (bound : z < 2^120) (cert d : Nat) :
    ∀ b m, Incl m z → runner z stab cert d b m ≠ 0 →
    Record a z b ∨ Incl a m → Record a z (runner z stab cert d b m) := by
  induction d with
  | zero => simp [runner]
  | succ k ih =>
    intro b m dom
    have low (x) : Incl (mask m x) z := fun i e => dom i (wiped.mp e).1
    rw [runner]
    dsimp only
    split
    · split
      next h =>
        split
        next t =>
          rintro _ (p|s)
          · exact advanceOK p
          exact (djBit.mp h (s _ (v.fill s _ t))).elim
        simp
      unfold afterStep
      generalize e : runner z stab cert k _ _ = u
      cases u with
      | zero => simp
      | succ u =>
        intro h start
        refine ih _ _ (low _) h ?_
        cases start with
        | inl p =>
          have w := ih _ _ (low _) (by rw [e];simp) (.inl (advanceOK p))
          rw [e] at w
          exact .inl w
        | inr s =>
          let x := Nat.mod (instruction (Nat.shiftRight cert (pos b))) 256
          by_cases y : Hit a x
          · exact .inr (included s (v.clean _ y))
          have w := ih _ _ (low _) (by rw [e];simp) (.inr (included s (djBit.mpr y)))
          rw [e] at w
          exact .inl w
    split
    · split
      next t =>
        obtain ⟨j,u⟩ := Bool.and_eq_true_iff.mp t
        intro h s
        apply ih _ _ (low _) h
        exact s.imp advanceOK (fun e => included e (djBit.mpr (v.trim e (by simpa using j) u)))
      simp
    split
    · split
      next t =>
        rintro _ (p|s)
        · exact advanceOK p
        exact (v.out s _ _ t).elim
      simp
    split
    · split
      next t =>
        obtain ⟨j,u⟩ := Bool.and_eq_true_iff.mp t
        rintro _ (p|s)
        · exact advanceOK p
        exact (v.full _ (by simpa using j) (dj.mpr fun r hr => dj.mp u r (s r hr))).elim
      simp
    have small := (Nat.le_of_testBit dom).trans_lt bound
    rintro _ (p|s)
    · exact preserve p small
    exact newRecord s dom small

end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows
def Sample (a z : Nat) (q : Rectangle) :=
  ∃ y, Incl a y ∧ Incl y z ∧ q = (y >>> 60, y % 2^60)
lemma keep {a f b m c n} (v : Valid (surface f) (group f) a)
    (bound : surface f < 2^120) (nz : a ≠ 0) (s : Incl a m) (t : Incl m (surface f))
    (ok : done b n = true) (e : b = explore f m c) :
    ∃ j ∈ List.range n, Incl a (target (cargo b) j) ∧ Incl (target (cargo b) j) (surface f) := by
  obtain ⟨nb,endData⟩ := Bool.and_eq_true_iff.mp ok
  have nb : b ≠ 0 := by
    rintro rfl
    contradiction
  have nr : explore f m c ≠ 0 := e ▸ nb
  have recd := v.success bound c 100 1 m t nr (.inr s)
  change Record a (surface f) (explore f m c) at recd
  rw [← e] at recd
  obtain ⟨j,u,w⟩ := recd
  have lt : j < n := by
    by_contra! h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have q : target (cargo b) (n + k) = 0 := by
      change (cargo b >>> (120*(n+k)))%_ = _
      rw [Nat.mul_add,Nat.shiftRight_add,Nat.eq_of_beq_eq_true endData]
      simp
    rw [q] at u
    exact nz (Nat.eq_zero_of_le_zero (Nat.le_of_testBit u))
  exact ⟨j,List.mem_range.mpr lt,u,w⟩

lemma validPiece {a f} (v : Valid (surface f) (group f) a)
    (bound : surface f < 2^120) (nz : a ≠ 0) (p : Piece)
    (s : Incl a p.1) (t : Incl p.1 (surface f)) :
    ∃ r ∈ project f p, Sample a (surface f) r := by
  unfold project
  dsimp only
  split
  next ok =>
    obtain ⟨j,h,u,w⟩ := keep (c:=p.2.1) v bound nz s t ok rfl
    exact ⟨_,List.mem_map.mpr ⟨j,h,rfl⟩,_,u,w,rfl⟩
  exact ⟨_,List.mem_singleton.mpr rfl,_,s,t,rfl⟩

lemma completeCase {a f c pieces} (v : Valid (surface f) (group f) a)
    (bound : surface f < 2^120) (nz : a ≠ 0) (h : cover f c pieces = true) :
    ∃ r ∈ pieces.flatMap (project f), Sample a (surface f) r := by
  obtain ⟨ok,eq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨j,h,u,w⟩ := keep (c:=c) v bound nz v.sub (fun _ x => x) ok rfl
  have mem : target (cargo (explore f (surface f) c)) j ∈ pieces.map Prod.fst := by
    rw [← eq_of_beq eq]
    exact List.mem_map.mpr ⟨j,h,rfl⟩
  obtain ⟨p,hp,e⟩ := List.mem_map.mp mem
  rw [← e] at u w
  obtain ⟨r,hr,v⟩ := validPiece v bound nz p u w
  exact ⟨r,List.mem_flatMap.mpr ⟨p,hp,hr⟩,v⟩
end Octagon.Color.Box

namespace Octagon.Color
open Box
def p1 : Piece := (0xdb71ff036c3edb842208c000010010,0x1934aeb2f039dffb20c5820646f467af6bb6dbc732702f07f74af707776a814c335802cd61a61bdc1dddb9f497ff9c98827634c40ae28430e30759ac161c65b1038a6207d02cb66bff031130b2f20d01b288aa2e81d8750b825e6af62edbb6f6d6c6d8bb9e47817d17c2bc,6)
def p2 : Piece := (0xda71ff036c3edb8422121004008090,0x256cdf77e3fea7a0b42def1de600181dcf1d3cf7754b98c1a713bf1ff02d55ac1ca6047f56db65abfdddc0bddbd2b10203f997a5cb5abb8f06829fc605bd4b97fb76f7744dede10cdf49a0b5e397fbccede0fb236b6d4b8d7993a26ed1089bb07f02cb6341bdc6046a2f05c6a5c6bd13771030fa89a113760fefa0596cd6fe0626e9dad8f19782eef70b69623885b35103825ea9dce6f8ae0b817d17de5c,6)
def p3 : Piece := (0xd071ff036c3edb80941ad000018020,0x18b7ec67063a1780db91784581f63a2f517e71c036fb1e7133589e92d6f37c5726cf73f7e638d0f04480673aa3e848d36e10c19b1a707ddf938e20a423713d6f37c5726cf73f68bde638d0f1c978aa0f0872a865005ca119a963585616d73b1740cc1b7f59785ba42a262aaf72ee72d5d53a215590bac20ff816cfd55b49ca3cdb5db97f8cbe,9)
def p4 : Piece := (0x9071ff036c3edb8486108000018810,0x5bddb917bbbb4b83c86ec3ad75f3eb2ffb176bb9a67ef4ed9d67eda755b0001b35fd8ee7edc687965d9a6182c3e830fa3582c30dcf3df1e6b0059ac39f7861f46b05861b113de5210435f1702e335dfdbafa626f20ab3fd2db34e55fd1861f4eba0e3587182c3699f113de41d9657310a217917bb5ace6791e41d0bedda2bc,7)
def p5 : Piece := (0x8071df036c3edb84341050000100b0,0x16543eac3fe31aa1f4eb8c400fa2dff8215d65e9482a413dd76bffb162591892884556d6e78f1d9af50fc3ff4613c4e7357a60d06f2ff7189af45a54fd01a5ddbd1e73dd66b0e3fb17fb76d77092767fd49d9ff46b2bb90f5186bacd716258eb632d892aa19e22cb641eedad61591b62eaec0cc1b7f429e2dc,4)
def p6 : Piece := (0x80715f036c3edb80941210140088a0,0x65a0963addc66f6d05a566af76e343cb4782d38fd3d0f0057b4ff26314cd5b6d93839de1a8be38da1dd9e7770af6f76e72d99fd15b1e117c98ef0f0d9ad31fb682d55a563cd07babdd95d1bff981e3d7c05e2d8f89e3efb787fd3ec60e7d47b18eb469cd6297b7bfb19ce1bab6d8c76476626f7703c06d8c742f3f898878dad73b9e478575db82f997857b57e11743bb4c45e14a8c9f071056b5779e47834edc17c2bdc64dd14e3e31dd1c4bf0e37e6b0e3eeabf34f7c635992fc6137e6cd637ec2f9e3e328bf36322f27bc38c79e54c4f303c3be8c96cc55da14f328fdce0b8bfda5c,7)
def p7 : Piece := (0x80515d036c3edb84040290040180a0,0x116c8c9fabde74f044314ff36345f799a5c1d4cb42fa2fbcc8fbdbc197787d42cf78720a7f9bb5c861b9b9053fcddadf618c1b759ae54c40aaa772eacaf443aa7fc0b6f3956aedd317f829e,1)
def p8 : Piece := (0x80515d016c3edb84b61ad0140188b0,0xcc007124eeb92e24d8ce6faee6791e7eddb82fbcceee15e0f3ab805eedfd4fcb446324f66dd6347363b9ee3b71b738d55594831d7f73fc3777fd06d279f61bac171a61ea76eddb1f571f362b3afbe59fe5db6f7586df6ee699fbf31c687963cdff5f7cb7c361c617dddd137cb833ff93bbf4bbb783e7efacd86cbd2127b371344eb191bec1698c1358928eac851d95c5317f93f9affb480ffa2bcc3fd8cc07ace6ee2f817a6ebbd523827bae38bea179ac41ffeedb6d07c45f2d9ac41f6fd8af1fddee0ca2b78bf75c5d9cd0bef31c6879b81bf7ffe00d88ee1fd08abf75c8f3fe8af363db3e6649d07bbbcdfc89ba06fe4e4c414822ecde6ac68378dbbcc71a1e40beca971f90448c160eb05c627fd667a623f81889c848c320fa7582e3ffa227162591a62482aeddcf23c0be8be15e74fa2d707ecccf9693ef5ed1f487884195d8253f75871e6c17ff671e19099af2beeb35e6e3b97bf93e60f065b4c60dbee59081545b4597b3cc048fed17b3125c9f06837778f0e2249769373c8f1db82f857b3cdc9e245dccf23cfdbb705f0af08ff31118c71f758d1c517993f7bd5eec63817847ed0fddf547d9198ce4fcd8c6bfd85f327c638cbfb0cd0fcdbac6c97871cb14c496cde0b8bfde638d0f2ca2dd950b5dd3f6ffb464bdfb34c8be002dd03c0b6270d45e65e9079812bfb586f4cffb29727c4c496475f3f07fc9c9892d82ae791e0d06f05f053c57b8c45b77f5406d5d3fe05b6559495159ff1b3bc1619ae34ef3eeb6779ac169dae3125ff62f941440861f40b0cd71913dd60b8e3227bac161c66b13fedfdcd38c3183acd60b8ffe8aa461d9ffe9d71ffd8af183afea3c4e2d9ac16186e87bf6edcbfc1e2932f8ffea9135d0f7d62702cb66b7f3fc0c36226cbc174fe8558f02f857916aaaa53dd1ee521ec3f32fb67c30dbecd69eefcc71a1e583da3e90f559ff69f4eedeeb35a7186df65b18495970b63cdff0d0702c30d9ac4ffbb6c97d5fc97d41c0b0c365b35a67ffec1f267cb66b1138f02f99785782ed387f77bb7382aed2c4428fbac,17)
def f255 := [p1,p2,p3,p4,p5,p6,p7,p8]
def rectangles255 := f255.flatMap (project 255)
def p9 : Piece := (0x4b61ad6141588b0db71ff036c38000,0x25cad1605c11f655f435d7db5eeaaf258c6439be34758b00f60d1b759f6b2062066df618926ad678746d0321cade6b2cfa1cc2e9358aea2db5742e498e36cfac6a92002df6a4800b7d9891493b7baf3aa3e880fb93b7b5f297d4e363ee80cdc9d5f2966dce36c39005bd8937068b70800bea49b8345b800649a2d622737a35b9d60b7de872309cd82df6309935145415a21576f93629849dfb2f2c031863409172cd9d1634016e0c08a660d0e80ac1802df619870a60ac6d80c016fb0cc4981d000bc1ba03005bec3b1a00bc1ac61871b88115eebca5f547d0b16b012bc63a926f075891adcc9c0bd22578631b89d7ecb162c6ee00bdcc0d24dc1a2dc1d493783a4d7e64e05edc6904bef360b1b7126e58e0eb3ede4024dcd82df64b77301ea2482e4999659f04dd6e64e05eb3eb1a86f29e437afadceb520b29e16e0e6d0be03181a29ecdbec26ebf02f217d2694f0b720fc026eb73ac642fa4d29e16e68e301b8dc405bee4ab00680715f2bd58ed5a783974515175a47ac6ee396666d01ec3e1ffc075576d65cd8d0,24)
def p10 : Piece := (0x9951ad620998528523173004428000,0x4ac4680c755dc3ac7cf7626a58c64ac46c0d6238060775ec63817b604700c89a29b5181d76b1a6d44bb1ae3164e2187d06c34dac4700c89bb1df6b1594d844952a7dce6f82e52e5654,5)
def p11 : Piece := (0x9151ad6209985285230de002830000,0xdedee46aec17906af1661dedad62f94b4700cbfa43c54,1)
def p12 : Piece := (0x8051ad6209985284b608c004010000,0x2c8737253dd0d92816501d61b4a516832f75e6edd80c0430b586119a603db4deded7c5ddfd05ed93075a60eb309f6dbdaf97f776c0fd6d7607586f5085ae26875097d0dbaf50ad460d7191880c726187d06c3018e13a61388530807db586e8c0d30ad1367d430fab587cdc6030fab58661300deed4d30c3e86ed61a601bdda274c2713675a3b061f5d76b0d86b280eb0deed30b6c187d7586ed619800fa9a6c0f336b7586d34c30fa336b7586c3329a6016b7586c4e984d669bac545e7da2c6b2968e018,23)
def p13 : Piece := (0x8041ad6209985284221ad010018000,0x880d1104d5744934a7b7c0f056df8ff5508261a5dfd25794f0792281f41b0feb8037f41a69aa0dceb0da7212bd2694f07857cd3c153b6a58c605efa8246a9101a78a9274d6a4ddf26ca5bb9fbf303c0bd8b92377680b835c62b10a80ebb5ce187d3ac30fa0d3ebaed61ce18a8d652d768e0197f6c2a1126b061f41b0c2fe8078187d06c39e64c22bdd2fab7685ede69b9d562703138d464b11018c073c645da4d173cc0f150f3063016b0d8c62469ad14c32e16b0d8d32ec220f30600b586c60f31fe989939c2f60d71927a8a79e69b9e6078a44a7bcc0f1593bb4c49b5866154cc49b586cc2634f21ad257a4d29ef303c2be69e0abdcbb1128bad254af8,28)
def p14 : Piece := (0x8001ad6209985284b61ad014018000,0xd8c03acc76d37ad60b8be2ed1c0306afef18aaae3fd42d7a86f601a8b835c62b65f51a18aca358060776db2b6355029861f41a66b7a811c0303b836ebb5dec5358607ec1fd6b0d8d3718a7546ada844a252f4bd9f687816f18e0f158807d0dc40cd6b5e0318a8ee314eea2db146aaa8403610c3e86c30d2e26ec4afd9506e7586c3faed83f837f41a9d9165279958ce10c3e83618634b03226eaace1d430fb6b0d8618c4ddb654c0c0ebb598d83fad61b3030d7191564eed3126d61981a2a7645b5129242a0cd8c03acc5ec5cddaace5f78cd8c042d6eb31b6c09f5d76ba30388548b3b6b58be52c0cbfa2277da2b7f61e2bb03aefeedb061dceb0d87b03aefeb18602b0af6be52fab76ce9a7b26303aed636a130977cc11a606b8c8a7389d30103158a4df303c4d30b586e26861f43b93d83049bf4ebb5990d39c2d61b89a2758c30307588a97308981d7317d0d981a9844496980e3225d49a2e2f9e6078ac0fc2d7460d718e3f88616b02fbf41ba3038862ca581913767da977cc0f134d2ef98235fe98d81d7e66bb03ac37b05473aed636c0ebd8be86d2ef98235fe9808d7189a5d29ef303c553553541b9d76b0d981806abdcbb1abaa764d44b28ba734e,28)
def p15 : Piece := (0x1051ad6209985285b71ff036c38000,0x1358b0a59adf32c4c0936d735898126dae691413a5455613bb5986541d76b1a6bfa29941a40fa903b9d76b0d8d19b55ab5fd06ca869d6bead61b1a79a4d45152e856ef9363b9fb2f042b6554d6be939cc1adbfa100caae8d684a841f57f4c061f41b0e7b96beafeb193184e708af75e52fab76858b15582a301f4601b9d61980dea0dc31c0bcf5a871809f5d732d7d4c9dca759ee0758d4bf0196a649bf5a8370c702f584e41a91e201b9d76b0d8d623aeaa6d7f41b2a194dac3634d1d54dac37f44b66301ce9a9d641732c4ee1c78c702f0ab7eb5f530a72770a40b7f980bd3127d26dac43127d26dac630987f438f05e0da4df313b86fde49b6b18c27720fc61c7bac64ee68e309873cdf41b532558034038af95eac76ad3c1cba28a8bacae2c7c5b036ccd85a59c39dcb7610,13)
def p16 : Piece := (0x4b6173a220ec1301b71ff036c38000,0x63f32792d1619c60eb8e70cdbf93e6ae1d93e58b16e581f6a61dec1a0de81a2c818e19b35863c8663cdddc0dce4b19c0dda35c730725881bb46b9839c73fb26998aa2db42e499e639d019bb58e3866ed63bf90372a6c3b093a06d9c6e81b0372c33206d9cb2526998a3cf0371b870cdc98341bd20606b0e48b1c47d4b261d578cc79bbbf32c59b1035ca7705acd70353ba349b6b35c703670b59adfc9c399c0e2dd8dc10c8d601c66b9cd6eed8fb208d26c879249c791adcebb59ac38e753281b29f039e6703cb42b04c3304c1325a68297c0dc6e35807261ffcd71609d70964c39af376b55e331e6eef1bac5981a49f16440d8d269af376b8c381a9dc52f81a06bcddadfcff039dc4c3ac71fdd331640a8b48f5e396666d01ec3e1ffc075576ce7459b0,14)
def p17 : Piece := (0xd23173a045aa0980860e8004428000,0x58d09f80460fcde4d87638d297866cc066cc1af2a1d1a00460fc0b31a07766dfc305bd02ad8d99bcb4ab439a3075e06f716b6e8c07e17e6f15c9b0eca5a99ee7edc68793403c13fd17743c1006bd3061f45b0e6913480cdc80c3bb361980cdb1860b7348112a33f72901af31862694a409cd9af31862690226bd7660801e2a90b4b80e0132e1d17e1b7c7d9a45bcbdc882a7bb4b35e95e630250312bdd2b03bbc68bf0dbd5ca5a986b60ec7d9a45faf17cb64391054942bd194,15)
def p18 : Piece := (0xd23073a045aa098086158020818000,0x45b95402ab9132aba04ca157439c3b0749607d34874368873a0a907a962ddb3cc622c0f8ab0eb9545008aab9940c4b3dcae8c3a83c5646d4703b8eca5c1d8fa4bf5e1d9af58857412e690e86de5a234482a7294,3)
def p19 : Piece := (0xd23053a045aa0980951ad020818000,0x16cb6136e5bcf708cb79847316f7ce869d9ee7edc687934554e0bf738ae0b94b4592ca9168b2595045104b2a724b2a503283274600b2dc61c6061f4aa7d0596e30c3e8171827d0596e30e509591b51c16e131500f085e1f53e87766c03c21787d4fa1dd9b8d4ce86b8d0f244b57d1fb707edc43f0ee2dfd66e3f6e0fdba8683f7d66c1718736f2855381cc53b2964b2a5643910,12)
def p20 : Piece := (0x903053a045aa0980b6121000008000,0xd12373019b3123ce96f7ce4666033719891e74b7be7228cbbb435bc5726c3b297ee7edc6878,2)
def p21 : Piece := (0x803053a045aa098094121014008000,0x9fe86878334ef84071809f737a050dfa00cd850dfa8f4cd5c9f0409fc5a1ae343c08fb28718187d66c39636a386bc2ca45b0596c2a631beac6a8682fe8b72d044b1ac19b05c68e1af08983d02817f45b9a30a0596e3983de53fba482e61495ce0b8,10)
def p22 : Piece := (0x801053a045aa0980b61ad014018000,0xa04160b00cc39058066250584ec83a2dcb00548421c6007dcd82cc0403e82f366039426bd39ce74064e8c30fa05871ca187d071802e30c3e82c38c030fa0e300589d8cc66cb728492a0ec7d949c83274624179b2d89d8cc4b200a983a1098005f19fe180c5b83a0403e82f371807d007dcd82e330100fa0bcdff86032dcb4e07414aca5c6d473408d023fc3136f7741fbf6e343c13fddda1a0fce343c501ba0ec7d91b866f7d58d0cdbba0fc661b9bb71a1e2ba34063005c660b7a0c002f8c0c3e954fa0b2dbf86039636a382dda481ba0ec7d924066c337376e343c9066301f4c9d206e2de6e394f81989a5de5a056903739903747d918931f44ec66252dc992b22a0dd0763eca4e63543e84e6c165b13b1989779686b427b94cf714bc017c60600b02fbf59b30187d007d4fa0bcd980e58da8e1af0a274dcdd96eeed0d71a1e16e86b8d0f240dd1f640dd1f653e072cdb96e59d0d71a1e04f7294720e88d00db64e9ee8c0171802cc479b2de830603360b31c6688b23d107e187d18cd871801f5180460fe7f8603ea7d0eecd82cb61cd2ee7f74a7022c99aa,47)
def p23 : Piece := (0x9950dec104f2828023173004428000,0x9588d83ec4fb13730fe36ee334d81d7b07f3efe84d33d843f92b11b08dd813ea3913741499a5d05b07f1b7718f42bd844953ee737c5725654,3)
def p24 : Piece := (0x9150dec104f28280230de002830000,0x33d7bd5b6c17b3e84a0e2583a2af2c60eb8c58c1d71b82dc650fa2dc6207d3ae3103ebacb71b8103e8b7fe38125162be1d6b0ac3b17c4700cc1a43c54,8)
def p25 : Piece := (0x8050dec104f282803608c004010000,0x2cec2016c4d17ca8c12433d7b3b17cd5b6f0682f6db4a0eb10cbadc092decec5f20ee0dd8bed181fdf66acdbb8c1fe1fe941f62197db8125af03e9af44d1fe101f620ff4a8c124db0fbab35e89ba0a0eb7dc1d5e58c7f81f6eb8f4141d6fb8c7f81f6eb8dc16f6136008ccb80faeb7d96c4969cd7488abecd61588e018,10)
def p26 : Piece := (0x8040dec104f28280361ad014018000,0xa87d15983401f7183ae329e7dc61e66287d3ef356329efa7dc601e007d3effc13314ec7f27c0d5c99c60a1f649907558c6e03e9d7189287d16ffc11c4b115ac2b0ec4700cc1b6051986925b1811f183adf63492d8d1cd112b8767b849c1e023c1f6660797e3fd03301eeae4cdd9b7078bab2c6496dc4b14700c14b41267fb1cc269ab9300d6f541d8cb35f8e26941eeec3c896e45b92309316e4269187d3ee310d6f541d55e919085798b9881189a4b566dc1d5076234a0fb2d8d29980f777633d2408f883adf63003ac4becb63472892d23260782007131980f7779ab300c00308e2690a5a00d1c81fec6e26125a6acdbb8c10a0e26ea83a288d283ecb6346fc704b6694cc07bbb0f05101c088e01907706895cf3711925bfa7de6e23075c92dfd3ee31a208f8c1d6fb8c3c9307658c92dfd3edfcff0611c4d29fdd2221735e4af9b035983597ed3cbfd8a3769b61fe544d3632eb7db813465fb4f48512e957baf3aa0eec5f78c27f97de336544d813ebacb7fe381244ff951823894456b0ac3b17c03306ec5f43c98be879b17de3362fa1e455d8432eb11c16dfc03306ca52cb18373adf71c1d14a7c19c092d2225f044d322fe645f92d8e32d042fa1e2afe27d030d7a26edb6c4ff922fdfec62389685f43f8dbb8c553e9af44d547f8cbedc019136234a5da306e75bee32dca7c703484573db3d03e9d6aec1fdf4fb8d50fa75c6aa7d0ee75bee32d8db17d0f23b681f4ebd8cbaf62fa1fdf4fb2dbf9fe0c2383fba5391d442e6bcb36c,40)
def p27 : Piece := (0x1050dec104f28280371ff036c38000,0x1358b2f166aa1f425d7d087660d7f27c89544b6fb9ce2ddf92b898b6fb103dddd859b67559b24b634badf8ff566abf45bfa2dc919c4d2fd16c57b539d215f8ff6394a857e3fd92cd2a2dcb2da11c4d296fe856fbda90b5d249596166e65422739668c05b196692d9a5fa7dea666ed66d8d2455a8c24b632cd18496c659a4b66fa7dc72cb5d33124c130cc59a260992d7459a553dcb34539c7ff96738b64b6fc95c4c5bfa7dea2b4cc07bbb59b39c2b27bcb36cfa7b966dd16fe9f6fe7f8308e269563b53fba662162bab8b5b036ccd85a59c39dcb7610,2)
def p28 : Piece := (0x9010528028244080161ad014018000,0xdecc00d63e6fe378ae1d8ee07803fe6e0fa52e17400fa1b35e8295917440abc0d63ab8763b81e7ff0abd2cdd80fd3edfd96920fa0da591cb41fff95e6e0fa4d4bbeba53e2725458c03e86cd718abc07e1f41bd1486c2a3be8d6fe267f741c5cd5114e7f8,11)
def p29 : Piece := (0xd230dec029744180141ad014018000,0x1bd98669520decc708fa3066cd6300c74601b35c63066c3718d434366b1a31e32946006b0d92d3118f28e62fcde6f8ae1d8be3b849c1e0fdf1e11202c53a29001bd100358f19001bca7452343910e6f37c5f03c25b7e08d7fa8b1fba1cb972151c1bdc6475e6e0facdeaa5da271807d06e34d4b9ce9a82611a61f7361b35eba4455f40dbdac2b22e8182003e9ac52e102d03e8d628cc86e349bf46b8c5a4f80981ad33317c3703c04c3e936b00c52e11a88464635a62164946133be96a28198562f86e6ec403591740ccf5cc70187d042e6602331a0b530388d8cc0e29181c46c6607d052d7315761bdc60adeb46f926178ab808dc5ed3eb585645d032fe8b7480b04c896f2a380c74601b35c61e0c01e007d06cd6151df46bcdc63007d07d4fb9b0dc63384c7ce221573b17cd1a240aa3837b8c8b94c7bf1c2639b9bbd1a68297d66fe9cc9706068fe93ee6c363cb48897c90e5f8e920361b08dc7d06d5d2300fa0dc6e13d231740c52e72fd4706f718aa7af3707d66dc271740c52e157ca39bcdfd72729f1c2630f9bfa35ca22e9aaae023701f7361b35818ae8d11d0c86eabf51df59b35e88cc86cd718ce131cfee91d442e6be890ab94a10,44)
def p30 : Piece := (0xd231ad63241e9180071ff036c38000,0x22e1fe01f80fc7f81f66b516a59172a15030fa35863fcc60815296a8560c3e9f6180fd8c1034b548b919e8af32fb35c845c77cd3c1132ea8b2a219c0fa9f42f7f633801bc6dd11163583ecd6389158de92d17e6f37c9b17ca5fb9fbf303c22ef1e2f00439753ad652f06e8467afa2407d4fa77cc60fdf1e0880f10b14eac21d3609ff4396f17cf301f846bfd105e480b14e88439790be263c4fe21c6d42d65b1879c423449d4e8b5df34484c7887d0d4f9151d6b2d8d3e50938ea7443b512f23403f22c7ee81058f102d4635876b0fab596cd618c2a59171df2dae8e737c37a2e7d9ab723fce5c963d4581f66b83bbb63ecf25a9e9b967d545d6d0d652c0c56407541d8faa0862d866cb6308a4d9ee7efcc0f150cab061f4fb0e50f541dddb1f55cbaa29d584baf94b574482c7aa19540c3e8d618ff680c3e8d61892c84d869645cac8ab9457997d9af76c9726bcbf8866d6fb2d9ad3728834ea764cbab6a2517d0ac8737b6715794f422492e6917ebc5ad81b666c2d2ce1cee5b21c88d054,17)
def p31 : Piece := (0x995173a1682cca80031ff036c38000,0x4ac0b853ac6f077ef4a7c4f79696345384c968c5ffde25a966e666eec5914eb1aa4161b4f758e3fba662907c81e1cf5afd993fd849a53d2b05005adfc726209d8d3105510bbb69587652e36c5dc1b7f41604d663e52e4fac608db614ecc7d0707582f71a0de36ee336d34dc1d60ba2e5587b883e99a9b53d5d8af9c5705ca5d9d87f81f66bd83ed914e5b4d81d61bd16dac8a76dfbca2db6556caca5c6d8ba14bc1a45d2483e9f7248504e978348b9a7a42f6d0fa9f58c001e6c3b1dc71aafd7692d23120b0dc63e92ffe0a58392dddfff041c68290586d31cfee81588b9522e9252081f4fb13792445c45c1cc30fa7d862b1379039a7db1b80fbab87638d03b236c5dbfbffd7e03ddde9bca7c1f7d25c1d7e1980f7779d8cc5520b0de509b8e7f74173a2ed2c40da2e7d860b0fa0586df61ee7f64d28bb491f601b7dc9a31945caac2853cdf6182c3e8161b7d8698731563b29686298f4ce2aeb7942b1fedb615607d9af61fe32fb35a67f641560fac66caa69a7b03ac17a0531f657eba5a4624161b8f490fb0a70653e2720e9b053ac17b1975a90586d3d070adb6cac895bcb60eca4d618ac4dc3267b6c29c2cb6cadc41e59ed61f437a90586f284dc73fba0b9edb6d45d3dca5173ec3520b0dbecd619fdd14937db6a2e17412fb35e82c8c62bb2b45db2a14d459f61a90586df66b0d30a8b6998b4b4314c7a671575bca15ecad8b2226a5605d8b2a56e8161b2a56e8161b1e06e53b9034aa578aac6e376f29f07de5a40d558aec6d981a2609920c9a157ef317f1b830344ea6960fb8643301eeeecface5929206e371ef5881a9f63adc6204b7843de81a29d63606ed1afe9f6fe7f81889ee39fd916383a662a8b2b8b0db336169670e772ddacd81055b4,24)
def f254 := [p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31]
def rectangles254 := f254.flatMap (project 254)
def p32 : Piece := (0xc350c361d15eb58db71ed000000000,0x9de135f6818da314ea8d2f0173242f033a69c5c4dd7582b6acafb8612c976612ecc124b935612e4ad194ad22408c2f0169296b88cab2bea50195ae03325692975beafb862d7307c0373294b575562d12eac4d9782b4dad1925d588fcb49b25d58b44b23a64569b4a9226e82a2c7ae0fa13c9f496266d0981edc159aaf6f5b426c5946607f0c0b37ae00ba56d01185e5ad682901e462efed6b414b8178540462d9b00150118b66cb98b581184b2f16948910284c1f052e462d84b5a2f3696836972589b44df0da5c296948802b0ca15918b612ea9e1b42b25979b5942b5a525e09100368565e06d650ad689647548525093255d7742781f8ce84d8b1fcc5e558655ac27a762b08ee7b862ac97e75562556194b44b5295741413c366393bc306c52146771c33b8e4ec29289c1589337741f82b685d67a4f68cbf1eaacc31e96aac12f409b7a04d89ba4a5a32a427be6e2c8cf9b3bc33e6ced2968499ba45a460f8b7d5b42eb3d27a8b48c1f277748356a76b7cb426e8ca94a270563343e99d09be75fc407a2d15aad6bb2827baea2d273168b49cca1598230c6a8d7a45a8b522beb0479562412b288c27aab0caadb462ad56009594b465484f75dc59183629ca45a4622eb699d45ad19524e0ad3626e96fab6cb94e07d11e7f157b4b7c272b0c55ad700094aca5a09eebbb4153b4a5a9de18b7d3b4a5a13948b48c9d841f095a4a45a466d02d4ed6f9684a5651382b4db3d27af5f35169382b2307c5592c96f556558949b5abaca09e1b0ce99daffad5d03f19d33a8b5abaca27056264d5813d3b15a6f0c13a4b09e33a2b12f5f364ced77eb4944e7cd33a4ef5a51fa513824561f557d75169193bc5e5a4a273ae99d26fad28fd289c122b5ae23001692827a778662e7694b48b48c9d82d251382b25823f69f1ed5a09e1b0ce93bd6947e944e0ac4e526e5edd195215276956f4,45)
def p33 : Piece := (0xd86158628b9eb58db71e9000000000,0x83eeb02697d55eadd6e0fab60ab2dd6d2804aaeb60abad82ac485256d2d1925d6c1a687bc0292956b413557896374096252ab6b62f73dc3096254d6c15626b60abad82ac48556c004854d97be5c14abffa95b4b46549575dda1a13c0fd5b027a00664bd758174aba8cad83d6184b935b258dd07d8932f44bad83d68258ddb33630fb5aad83d56c1eb45d12c6ed995b32125eab60125e84dd19258ddb32b694125eab60125e84dd56d6824bd56c09725e84d6c024816d3da25eaa6dd194a5a0a8b1eb82793ef5df58dd0730cebbd741c4a5a1214a47b86ee383dc3771c07f85251384f6eeb5deb0ab84781cafb864d0f80e619357465ae8f8d759eb5d1f01c95dd1952944e2d0575d1ee2706ee3934d75aead7012fcca509529f5ae802ac2ed390e00252d70252ac49952f44e2d15735deb04781cc3269ae938b4659e8f77cd1ee273d63dc4e3d181ba3dd07d741368688f7cdf58dd9aba7a1ee1bad7583e0094f426e89c55ad62f24705da728688f7cd0730c320e257ac1c4a5a12f43dc3741fe943dc3741fe94f44e2afaeed03fd289cebb0e41f0995d4d4a2716a86fcd1ee1ba0ff4a273e6c38b5c2657535289c5a0730cf583894247b86e83fd289c9a6ba02657535289c5a7a55dd19521527693794,41)
def p34 : Piece := (0x9950dec186f3a2bdb71c9000000000,0x2773b0b2e01cca0713734ec1c0071373b55cce1eb2ab685dafbcf52edff4ee770b7fba76ab271c03994fb79ee184b546c1f22d5582ad16bd022d7a4daacb76e35dca6ba9b0b7136f5316c02545af4d7536abca0bb4e2d823d07c05b09ec5a2d2715743669ae938d7668427269ae9385b126aef956f595b62d8a340cdd06d056519ba136829eb28455dd22d09b7c90ada7a32ab9dfc90093b4153be7a8b56f82b69eb29572e08f4ef9ee2e7615b543616838335281c0a9df3d9ada55bd6526cca6c15615b4175369b32015b4ab0ba94b41b414b495fdc15b4ab05b02c0da0a9df3d45b9f42b6956264bd2d35ddaba6bbb40e73d6bbb4d756c07257b414f5244e51389b4a32b574,18)
def p35 : Piece := (0x4b6173a2b0ed173d971c9000000000,0xe03803dfdc0e26c9c9a76f55f4bee182755e92ecc11e33b4349613deb1ee27136675eb2acc57a4b0a524b926728294cf24cbd654e149b4d86d12e4bd19524b920e57d25c97aca4da4708f4ec9ed0d072befac1c33240792a7666775f46c929b7aca5592e4ceebe99d92f4ab5592e4a6c2a7665e928492e499124b929b4a9d997a25d9804b92641cafa4b929b33b664eccbd2d6d65138ab4a0a12,2)
def p36 : Piece := (0xdb71ffe3fffffffc971c9000000000,0x2d704f22dc5a2d270c3d4d35d27136463d707d4fb3b85a0e6529c5e9daad681cca2739ee19b612d51ad74af875ea54c2f2535dca2731735948b7c6938ab7a23146ed4d2d66d0233fb81692aae8392b5a4bad748c07256b494f5944e0ad51b74667694b41b676080f92b4976ae99fee0092b4948b48c9dad72d253d651393bc33173b4a5a048e4ba8b48c9d82d2549272aedd4d2d039864d2d4943a460392b5a4a272ea696a77864d2d49bbe7aca4daac2b68c937c2787bbd63dc4e18ca33aabbbb4341f81c01e9dbd2df0389b9dbd1395f70c00e13aaf4ced5dba25939eb1b1e8964e26f295e85038959b4964e28d1b03692c9c33b5756f81c4a7ae25938675eb2936ab332428976634fecc25fe712e4e93214a6178ca985e32a001400283214006487e8bc14ab003243f45e0a4daad1fa4ed25dbfe1b2eec2d7a85e5b1e9e8137b41466775f79ea2d45a009b3215b4ab4ba4df0b3689e99d45ed2ac1f9e8961edc15b49b33a8bda55bd19d45ed2ac96166d12c8e8519d45ed2ad36652a4938f534f5c03d94d3fb33289724c850395f79e92e4a6d2ead7001992335ae818d5ae0321525369f7294c2f1921781992ab6ba10bc642178caae4a6f29ae879f23f22f697494d80490a9b761ed32d743cf91f9e386fe8bda5d2536ab28e5fa1495b44e2985e336e26d16f8d55d38b608f5d0026d17e3557b5460ebc961b46749dfb4aba304796a6b68ceaad683687ba17b692913b9c0dee309c4d99924bb30478087f26dc83e929ba3047848d926693625172516a2e4a578d27157b404b921534b6ed25dbfef58389535b57741c95ed25d1ee0da2591d4a924e26f173b4a1b24bd74ed2ea2d45c90a9b27c5b6ec4ada2706cbbb35b577caef8bf8c732702f26d567b4c9dd0a47b1b7aca5a12,40)
def f252 := [p32,p33,p34,p35,p36]
def rectangles252 := f252.flatMap (project 252)
def p37 : Piece := (0xd8616e0361b6c36db7000036c38000,0x3ac09ae626d23a252ba5e1679d0a9a7b5e395fe145b7682c47e3592cd6b4046688d40a27f9ad492cd7b5160924a2591d2dcb9fb54b9855a12e96cbefed35c944da174fb419ea6d23a664c49ec928b69b4b6b4046688e2640b7253696ee8568924a4da474d72e7ed929b4ab425d35bedfda5b912c96113374a056d028a632746c2079d75bed31e740432614854910c6d5dfb57d9774f04e21acb67b55ff5f79e9568ada1769c522f7d3e07f057e39ea1c62f95cd697c45808e31bb62d988d68e7332381538f6a2f7970516ddabeeeae0eb1c788e894a94b8b299cf9970539865db4334c48499739865cb4046588d652e611d7d8cd0da53985563cebec2686ccb96951733d7db63c17563c474cc994b919201b33a7437744f4c48486f4e86d6808cb11c64e9d23afb27a65c95a74aac5dd7d84d32e0dca560b2967b2b8dd2ca64ed044cac1522c00814217d0dbed31e740432614854910c48b1e2ab15b42ed38b475fa7cd6eea7a6d9a25977d66da709f06f316ff6cad78ee7b86681011c6376c53368e0af82731d95a19b36bef3dc302be9e3a712d0cd9a3771cb3143ab685da727c00478952fa9022e0a52fa509f11d731cc1d69cc1d6b70a4ada99cc2a11fed2371e608e31bb6443fabe4b31fbed2fa977365b0d833c8c1f006b4d0eb07cf3b2bda95dd287295a0a4a971f6c384633d25ed02d26d05a0aba521349e92c26c384618d2580195a1375e7797fd605d1f256e64ad6ae8c81183e26d4da174b42536b98e3c4744dd1952149527690cd9b6757b98ea78e9c09c,32)
def p38 : Piece := (0xc350f5070d6e1addb7000036c30000,0x1738c782b9179df736406b4d00e5c5d9e95e4da2ff32792ec7b459ada1769c5d47be06e1fbd604d730169cc23a25297387eb986b5a0358948e7010a35973cd7b543f7218a94e611d2dcb9fb54b9854e52e96cbefed358a14ce0ba7da3f59ea2c8e99923f7f6973ff6ed02d8e438995c7fedba0fdb24ab9c042916474d71616e4a6715392fa6b7da5bfda1458fdbaeb0bbe2ad33d4591d329402898c973b268cf09aeb7db284d0944a6652a4a72ed9657dc30a9c80d69a01c2c43fa57b5ed9d5ce4f366d6d0bb4e3df21805cc76bef3dc303f9d3b2382cb8cce7494b782d37e0202d2a300589329520932dacc802c4dacca54975e4ffcb96b52335d7a5c71e52ebd2e5ad485254ac781300a1016a429d7a4b8075e32a4a9e15242ed3910dac16ebcc748c1f16c4da035a680758d0778bbcc9efb52e96ed60b2fa9b53380cad26fc7c19b63c3e26d05dd052501701704b883416254dd2d1ac2ebac28d6035d6940b04a058975994a8c029d66416a42a5ca303113eb19ebacd60b4ffcb8cf4c6a6d928b1263c66e94f58334961371c71e230c6c584bc72498f1945a95a137454feb19e81718f5d1997008c4da8b5a12cf53698f5d1952149527698ea79b357b90cb3ae9c,20)
def p39 : Piece := (0x61b0e8a761b0d9bdb7000036800000,0xd7bb7f14eb3ea5a05debb3e7ceddd7d84d0d997279afc58fa5a35a73ecc857df2174433eed3aa5e05f1229d746548a774ffd7e9c27c55c65c91cfbbadaf5b2fcf9dbbafb09a1b32ed7e11a94f25a925fd7d12f1c5742ae1fe812381d5eb5749b548558d077e2ea692f17a196cf5ebad7d602dd7846cff56d0bb4e58d077c43c96136ee86ed60bf3a06f2309e80db7eeb04f806850571913e52b414952e33d86e67a9b5a68bfee9493d2584dc721b8c692f1cb7e25a95a137569dd6057194daa4292a4ed278c750cd9a,3)
def p40 : Piece := (0xfff1ffe76dfedbfdb7000036000000,0x27177c5de45def668b656f5decb157938b1c4a22165f52e9adf696ff6a181fce9def50c1bb8e59993c035a68072ef173fde8573ed2fa977365b0daef033c8b8878bea5d35bec36fb6cb88c67a637dea909a335c3ab684d71ebaf3b35d60f843c678dea4292a4ed2189e31d02ae99f85d1997007cb7e0ba1396263c482a713f1ddf2ebabb0c8dfd48197490d778cbb6816c65ed810d77ac7e01456ff4e93b425cc05a7308ea506c379606d6915ecbd138b2d7e91d9b52e61972d66d4a549cd86d238ab9e7fb44741f6646686c9e99705257aca997e76eebec2686ccbb5fa17f34fab7daf2d5d003bd6ac6dd290ab1a0eff7be9d8bc5b2e16cf5ebad7d602dd7ac6987d77bdedbf5bf5ac28ca504dbba1bb582d23bced8d5078a7195ae6e005890a0678ff002d4a52d06df60b04a05890d994a8c029f66416a42a5ca303113eb1f61b05b3d4ff9192e33d31ba7424ca26ebe96bea5cbe3374a466dbf56d09ae3dd618d8b1c7b1c92e5c641c78ca95a137454feb07c95b980b574665c0eb07cd3b6fc174b426561d63984744dd1952149527698ea180bbcb427c245df11f5de8b0b724ab8d7166b7e4ed7edcb045b0957794a627c25486d4c05b5a13fb54ed0476d81d0d65bfdb5f79ee18bbc2ef03e0dd6d8b1cc92fb52ee6cb61b2ae22e230268f8d340dfd605d1f32c5a4ce12027c26e9682929f6c5808f2319e98d2fa8bda05fad5d02fd6b278c855d2909a56fada1354be46398e5cb426e89ef9d84ff581747c4ceada175cc05ce12b5746408c1f116a6f5a139622c4b980b427c4744dd1952149527698e83bec68bbc161762cb582624b6b40b52264bed4ba5b05dacab8be89f26d88fcd33d35f58eb05c5934cf536b4d9aba53d612c26e3997c4bc7269684dd13db4eeb02eb3d70eada1741d7b69c3af4d2d5d194daa4292a4ed04ffc3b06dfd16e8b7a1885cf341e9b9bb4f14fb7cd9a,31)
def f250 := [p37,p38,p39,p40]
def rectangles250 := f250.flatMap (project 250)
def p41 : Piece := (0x9840cec104b0000422121204108000,0x4ac405eebcead5b2998561d80f777b06ae21f600092eb16b11c03347f11c0334d5bbb1356c626ad8e22125abcc11c6d8199e6011cc34a2d5a00f777d598826312513ab64209846df54841318928914b68e811888e0182cc0239840fe72e6106945986efaa5ab639443be9475d335f610,15)
def p42 : Piece := (0x9841eee36db8000402121204108000,0x7b068176b49cb4e458000391604ef69df2ca61d63e4b18c9588d948d0290c4a7af76971b62eaec4a980bb504eea2c6603d673779e6009892531b635b66b4a400d9cdd625a1ef1a62496cc0131a000d8c107928247124a636f6cd65235a046a431131f73ae594934cf6102656202f75e75297b06a2a6b2290c69358a94f5e6aecdc037abadaa60327aa8b5ede69b806e6c06131a5a326c06034e2b579237aa404700c9e4980698c4e2bdaf226a434e2f34dc04700c9d4989d7634b2601a68e018b4e29934b0698c273c44b29b48180c6e6c003184c39e208e08263020984234c27237a86b514c980634c98b5047052663020984234c2618d3c45b29b29309ce298069976b0841329303273886b65a49d498d94981834e73be8adaa922fb0897a8dc4fce7576cadd324dd8,37)
def p43 : Piece := (0xd171ffe36df800042208c400150000,0x6ad41aa440039e2a2ed06afdb57ca5819b02920072288356a3b26f75e7503d835153592349ac54831e69b806f5768357bdbcd37106a0d5e40fdc8a43301bdaef3ea0d0c80a4c069862bc8d5003c77a86a322a1db3034f1d421c7431a70c5779f506abf457d5491692aeca43ec143571094488adbcfa1283894408e513b6e25105942314237000e0056c624a2c572b0ec5f00cd877b30d331decc0414230ff04d3317b7c7477b3cfa20c349d6228c2419ee1272b477ec6daeacb25c4aacb25c4a2457af3ab3cc04b81257b6de99e81189124ecfb9e935f12e2312325f562c55d4067022b4746125891fe8efd9d528ea147469448c9b79f45d5592e06d5592e15a3b18c24a75d15f5174ce4abb0282a611a7f1c98827634c4154edf6d2b0eca5c6d8bbb20d33026c14070ff379b106abf48552fc7fa0247330ecdd8291e6c7715d02a531c28355fa5a2c3bc834cc5730a90f70a0d57e9499aa3bca6614d4869e81cd4edb4b12662b9bb1106c962b0ec113a3b1a622995b67328a6abb1476b835d761dd39aa4b69ed13537c6a0f49d35a,37)
def p44 : Piece := (0xd0205ec02930000094121214008000,0x1180d1cb3cc006311e728c620118e30b31c06001a31f31004630e294640625460c3c72ce2ae1d8be3b9a00068872c78af84f49688db6e05dc74004c7d2266158be1b9bb100bb8836f408d3d22d645d03353316b22e818292d373762d4c0e2363303c473230f1149779845d6d8199e60118e3262037377d59e6946234c520303b6faa4214a7c1c68d31484660db03046464c7144501873737728c928c4a7c1878d33be9474d7314ca508d0,28)
def p45 : Piece := (0xd0217ee36db8000084121214008000,0x7b06814cd2400f79345fbae4add59cd092500e5dc26de54b26977917eeb92b4e6875000d2aedc7ba0b7098026946dc57b6703a82a5100fd4152886a320063f548141ca77d15db8f4c6c9a0a0341cb96aef8f61d7ba963180a066a298db583708f7cc3708f70dc23df35163b3dcfde81020250a0e5a7b1b51c04706811c1013072a98db11a4601c68e4a11a39b854c202a68c39775b4cd411a128246f5281f63391127e58e24f109c069e2200e2442849e2b284b57cf73f7a0405efec01a8ac0189159ac8bbab0304080251e46f50d4622d4031bec8cfcb12794788842c21c061e7100e34f2886841df456d5411a25ea3713f2ed3db8f74c32ae52d0ce1a,44)
def p46 : Piece := (0xd051ffe36df80004b6121200048000,0x48b018f40fc98c4834cd0239b408cfc98c6927babb50eae0602631ba13e603f2631b880c04c617e863d0ef9f93180c7a1df19a6238725ba13e60befcd180467e4c602e8b7d145e46c602631b189f973189c53851834e292b8be5b82c39207a1b1e877cfc98c09e86116d870c6cb515615bb481483388a47b71e892361483388a5460ad1c4582569ed82e1c419a60710418f62130e7b620631e804c0334c0ad1c488a1c1482ed3911494580c04c627098137a6313c38b98d15b6e0a0602631b84c07e4c637d0509c070123893c38bed96e0a1b80e0647137d0505c5d035d055c43f26120b9717482ed7415773aa6496d4a32269e9bd87a2b7adb43793652ddcf7093bf6,43)
def p47 : Piece := (0x8010c14101480004b608c404010000,0x1b393f0c09934aeb9d9869810eec8295c1b83da1926f383f0c06206407b40fc30264d2ba07b400361a6043bb20a5706e0f68649bce0fc301881901dd02ba110786e02077406c8f680ed3002b433ba10b6e707e180c2dfc77406b4d909aae,11)
def p48 : Piece := (0x8011f5c30d680004b6088404010000,0x4bd27e3bba62c099f8613926f682533f0c27a482b6a07b4076984e41a6681198d1bfa31da613d2513bba80272f4eee98098467e184d37a426524de707e188d39074580c58738309db7383f0c26103da15b8c76984c34c923fe3312adc69c8ee818b0e70613adc76dce0fc30985d0e915b5a33661a6279d3782a4fdb5763409b0d309ce061bf939deeded7061a6039538545d8d6db30d30dfd3a6138189d300d8698adce9a8d362b2fb1f92c854ae707e4a2c8ecfb1b6b8654b24ae71952c8543efb1b612838944147b8ca9445736d851ee0fc9440941c4a204628f71952882e94e45772be50b94ae393161ce0c39b6e709e50ba45772b8294f7ec1a09c250132893bdd73384b37c24e0200624f5b966f849d45a2bb95005505684a3b4c4a1761ed32f755c7328ed312ec65458251da6250bb0f699d0551629a51dae16d4a3ba14a44d7994,39)
def p49 : Piece := (0xc001732045a80000941ad600118000,0x5540ca1180461ca153b69594b8da8e48008e6531613145a6ca5fb9fb013a661b86b77610d58425994330dcdde720023994f73f79e60128d4801b193188e4a4920301c92a338e8734b1a92902a62c1b84db872cab02a1986e6ed50373763428a001988f7cb1491ad91304737b9fb900184a012c61cdbca40c263724013189438f7dc0dc90189438e51818903186038e6de522608e6f73f6a4896afa3008c39a5de9c3ae50322d98a,34)
def p50 : Piece := (0xc001ff636df80000141ad600118000,0xbc5d57011b854cb84e2bb58562f91740c1337c2f170672203a719302c88e0e074c07880ee138897330dcdd979202c8ea030e6e6ee519012de5981e34e329302c0b2512de54708cc8ce131e9c3ae8897d731424ef54850403082537cbdcd8ce7b9fb2f242a1ee04251fec1a886500e5102128620f1ea0b146a8153a25d65f2972071c2221f7c9b3dceafd9792153de8ce012863c7a82c51aa087044bacbe52c20c170bc597008975abcea0aa7a2e049d086b2742960ae6f4bca7a3658b49d18140128b0082945b50ae34af60d198324e9785e195c4b5ec71ccc4506063861245717032f1781e0998af20960ebcea08305c2f165c0225d6bd9794f47cb1693a1861adec700d6229030a9160ae19bd94694633a844a4192ca306aa2e2e0c5e195f512d7b13a96318376f9728e24f2f6f391bb869ed3bba6052edc7a,32)
def p51 : Piece := (0x8041ad2209980004221ad610018000,0x2c080d6c4269e22eab02001a691a298069840034d3c44a0addf26ca5bb9fb5621000e70c54008d2b1000e70c548b1aca5aed1c0301301931701760098c6b4530260098d3044f76f6f34dcb0b848d4704013cc984695105300d39c0308066000c00ad0d39e60c45d5600dceab1ab4c2738d5890600c63724b1ab4c069cf1171403715030acf898d38d29190034cdc5400330a809ded984c69e26b45300d32ec41003034c20d5a6022c9f069939c6b6c51a21c1abaa744a48bac,42)
def p52 : Piece := (0x8040de8104f00000221ad610018000,0xd5c98aca276dc4a20aac42371ab88046e150ff3b6e251222b58561d88e018110d22661580f757bbb0287544069626603ddde600f777d5988263125958cc377d52131ca24a3a662c9828cc11804634d1570ecf70938406b7aa32cd7e389a588801c4dab10a0e26ea144068df8e096cd2c4515a6603dddaf2d049812c1a398492b2876dc4afe238064a7c9084981fc4b068e6124ca21260a0e04471b60666acc0118c00372c4edb89a59085071336fa852d0068e42637134a24857011b81402370223806095ce2118801187f9cb11fc1bb6e2694fec45d3312e,37)
def p53 : Piece := (0x8041ffa16cf80000021ad610018000,0x2c00463a9980461cb1c4cd47f15c9b0eca5a98ee7ed6b038463d8523eea2b9361d94b773f60a6338105d8d6f22583ef204501a90031e4530176104f7670590031d76104c683209d4d2c1f79022998f741eeef400a980bb13b82ec4ee114cc7ba0f59cddaa2836ec0463fd8ee7ef3011dc6dfec318071a601186001f2c44fb63ee115450177bb1adc408fb63ee24829a90d310231134b234c4edc6d8bb205deec6b71012c8fb63ee2482ac8590031d77bbd013dd8d484c63ee24b31023b0118e23b9fbcc02311dcfda8114038c40a90d408d4862263ee7f422a92699ac51cbf75cbb31e9dd39a,38)
def p54 : Piece := (0x8001ad6209980004b61ad614158000,0x1b30d30ee1ad10ad84d86984d1c61a2981300d31a64ad422537cbd88544282d4186981b50894997634becc34c0576a843b30d301a6189ad10ab23d763535d1647aec694eeaa34225175a9762c5807b3a8682418031a48adaa82e1b934db018585c7b06b978dc5acedcbc60322d11579d534d326f0724c9bc35326f071935585c995b203181a0cf35c1cd35c1d89ae0c63114de1a9ae8ac19149b97860f2f754d7056bd9b9aea0060608d6aaf2f181b59e6b83e5e3030628ff1a8abcbc606bdb153ab49a8949a0c6feb066c293ead303519046ad301eb191459abf1af3a935d39ae0e3226d5f1a6b857b11ab4c0d4935c1c64d545d6171869b9b30d30c34dc0d37a40ac19bdd9869861a6e276ff59869837adfda897bdcc9ccdfd14c02dfd153516f9b2a9bc1526d9bfa225f0423fc4a2eb52e8c9f38e8634c9ce,11)
def p55 : Piece := (0x800173a045a80000b61ad614158000,0x12340ed3137b8ae8007cc661b9bbce4cf46600f8e6301969a18007c63b6531235ba4601c68e4894231da6007698015b18734ba349003cc472131cb3482a49a66ae298e640ed9a5177f82f756d130ed9401fbcc11dbab007ee6b77f82a682998561b9bb5561740ed94dc9bede46b64681da63dcd128ed312e8d03b4c6815b1ca1ef368d121da6259bede6907314408b6e9b71444c118ed31308b6e9b7d059b3dcfdc8a391db29b937dbcb435b9cdf2986b7330118ed98c0d4998a3cc07bcb2d2608c76989bdcfdaa2340ed316dc1cd2ee19683b66312cdf1ad92428f301cdf4d2ef2d02b4df494c5406876ca6e6ee6fb79686b446ff238237fa6977dfe9081003b4c4737b9fbdfe47046ff4d2ee7f743ae08b9a922c,9)
def p56 : Piece := (0x8000dec104f00000361ad614158000,0x8107cd5b3f04127c919372461a39a6127c442eabc67e0834dee12708552ca3ba4c30c1a8863f049b572614dd04584ae9b762098cfc9a3a098cfc9b58ca24a4ccc513f01ecc95d19f82389a32d58bb68ac441f1b83f049a58ea2a574726594ae70db3f2512614a295d1b89452b9c467e4a24d196a217411aeba97748fc9a313572609796da1f934a24b4cf689f80f4bb9c4d2c95d559849e31f82389a5d8523f049a5969116b9ed9ae5dd2d65124cce601a4c3f049b57aea23f26125ab54432e040304acc24f18fc11c4d2c855cf984ea148fc1269651d4429774a4cd04ae820f8dc1f824d111774987e0930a45dce0fc1268c85ab10095d303dddf51774b143ff51774a2465260498a838111c6d8199ab3004631f82389a5125736cbba593012b9c36fa8fc9449a4ab808dc2a65c088e01825733f041278ce26969c3fa75d116ba0abe6,9)
def p57 : Piece := (0x8000dec029700000161ad614158000,0xb0e106474d85ffd78eb634718c38e6622d741571a31e4bb849ce7f11a68aea30460118e338d45a68612a3311d7452607d6329333168d222478dc4642e81751528c091c68dc4a2aea084f8c6703c74484c6e07947510ba252ec46addcbb8c86ee4f48ca4c12ee5bb9c4b45de761ce536ee709c992bac6c38c68b0e306531c670e44ddcbb9587183298e338969116b9aeddd2d577262a980e030ee13d5cea60701a3303a6ddce1392bafdf3b8a994c719c7df4a3a8855f43772719499a69a3808dc018afdf384c78b9ff46860701a3303a6ddce134afbe8c84200dcddf5377271123eedbb938ca4c55c046e22e818a80cc2f8d73e38ce13901b8330bdc2e7c71a34d3a8f8d1b77384e4afdf3b9f7cee2a161c6233298e3383fa75d116ba0abe6,15)
def p58 : Piece := (0x8001ffe36d780000061ad614158000,0xd1477468113850938b9ab1ad028cea47fdc8141893c757a8e030fab0880247182a79441a0c670a90c70850624f2c75089491ea9ec8d02479fecd0bc4448141ce2445c5958891c4888701879c2849c6a311220f3854863c448e24f108a458deeaf419ea5022650a97b79a0f59c149a340801ff7205f81892ce18f56b20403f56811b288191a34aaba86ac68c8e309386500fa84892b3919c033220fd4a04031fab400d191c61259c3152412e645d41d4265170cf50994cf509942252f6f341eb39a342aac4251a323893e85b40403947884a346471270c45d42001ef5080a1259c6844632290c7902839449e22e2a1ab009404e8e34ff60d2aac448fab884a346471849e2110c020091071a55317671291c694148fd41528938d6d8a3443835754e894916d57d9611ba91f71440e118e2148fbe82a8b4d94b773f6a893301eb39bb933cc492c091c38c49074d2ce82631c496da061180469862047a194c18c8c310794812938c6a42631c490549345714c5ac09dc2ae1d9b6c657627732bb13b8741543301eb39bb56ced294806470e35dac949b6c4131994c7dc490453b36ce4cc408c6930a0f7113968204623b9fbdf64d4866444c7de42046bb1adf63298fb892d02b4b69000718e2494c11b8509fb0a6a43322263ef290532386bb0a1a0994c7dc49055900d191d77bb04a4f763521318fb892cc408cc8e23b9fbcc284fd86300e30805071881322290d31f73fa75c1d055245b328e5fbae0d716dbb0e6a51ed3ba,42)
def p59 : Piece := (0x5b71ffe36df8000db71ffe36df8000,0x25cd4ad1605c2dfebe0095ac3b236c38665812e11dd4bb8a1cc2e968bc38660359984ad643985d2ce2963196e0026d601963515d0c98a1cc2e96a28359e1d1b40cb025e3bdd0dbeb112eae1d93c392df27dda3a3de75d8af570f5eafbaf7a9fa56e3d2bb74e74f6ad3782e4998b16fc3bfaf8b3ea8a54a58008c7ba13352415fc9b0ec531dcfdaaae62387b70e666339a2d213411c3c38718920a98a954a5a02d0e1c6bbcee93e1e1f71241cf416965521508bc6b87b71c22665959f5ddb3f71ab77aef87b71c398b21980f6ce8b70f482a667964aacab241173670aac081188ee7ec70a6a434f7117feca845e1ee20f210235d8d08bc6b87b71c4904ac904c909826483672c9581023badc4773f67bc22f13f744fdc758e3fa1cc59345162f240a2e54a7bc441668d087fea2ee957622de529ee2d7388a663cdb1a6b20bb9394756b8592d6301a3773dcd1675ba1a54f789774abb94e2732651a39dc9774a9ef288b52b2448d0164859e85c4c9098264b510ba0bb9390a7107c73bb922c8473819b80d62f8d4ce9ef22ee5ddc3f79e42d5d8907509954cdda1ffa8bba54e790a3a4f8d1d07e7773dcb32847296f4e0659533894cf7434a9eeb1c7f45ae711745efbaf7b26d3f39d95a5764e3d3baa6e8f6895a5647af16460f8b606d99b0b4f38b3873b96c8d9ff837f64fdee6c08d0,19)
def f238 := [p41,p42,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p58,p59]
def rectangles238 := f238.flatMap (project 238)
def p60 : Piece := (0xdb71ff03fe3800042208c400000010,0x20d5002351000d40620a030c545da0dcfa83406c545c3ec14237105024456de7d017b1b06df813b6a3c080db1423f11b141436c0230eda8ff3c082c570ed87d8bb6d8d26d45effc70e9f6d4263ff82a611a7db06723628e2006a071176db4de50aa1476b8a44a0778d8c784bcd5ec5db76dedad5bb9e478,20)
def p61 : Piece := (0xda71ff03fe38000422121200000090,0x2701a714e034e277e3fe8327eaad9dacb6572b9588009c96ced65a2536105fd40738b6102f576b7804fc2c003072fc27392d77e3fe9dacb4e7978ed8a2d2b9588d80259da290289452d842ed2bab846bf2e57f1df8ff816aed9dacb657bdc25d40122bbf1ff02d5fb3b4e6b2d00f024577e3fe05bc3676b2d95ca520c141cd9080610ad0bff850987b08bdb212d2b11b03074804cc5e836c5e5f860e39e165b002d55a20c20c19c45218417babd9706df57817972f855ac1d211cf4442c979200b67e8cf30729811f6dedb0307047e4200e2662f576b0be14a7bf808f9cf0b251628e5fbae5d87354ec2236342b7a2da2503825ea9dce0b871c,27)
def p62 : Piece := (0xd021720056280000941212000008a0,0x25b847bca9ee2de5a073bf0672ddcf01d6e2d531b6b0078b52ca4e6dba0037c1e8d8d66b08cdfc501ef988d0b02d47bab0c5bcb40e77e5bb9e046c6823635a43972e9cf404a746c6823635a4396eb65d3988d12531b601bc6c6945001a8dc23008c1fc501ef9f2d039df96ee78b04a9652736dd061c8f756b036cc3b4cbb88d11b1aabaa7654e2c2a8,22)
def p63 : Piece := (0xd021fe033e38000014121200000020,0x396123637d4342b832f391b8236be600a07cd72dae751eeacae8a1d4280da572dae76ec8d8d023d8d875691c96a8d23825808f7571b1a7a0a0ea5c06d31b5c1475000c04b5472f48eba800d4690e5cba52c594006a396bada6701a5d33c6c6856f414be62ac0b67eaad51e6da,21)
def p64 : Piece := (0x9021fe033e380000141212000008a0,0xd01cb34e97ab773cd304060a34c1001a412c8d44a182d008c1fc51cb5bb9e15d5d4006a34c5e461ca3495d948bfa5705109da438e592ea00284b2fb833ad6c78574276880509df716d2ba214006a2701a750eb46513f2f86aca00351c35690a61c32810f4304a728e5a61ceb0b21003aad47a0b763c10f43f52f09c3698ae200231c16aad47abb06d804698672dd8f17908004c76df544c387ea88a61c30e2c270d1a7a622c974a034eb5ab773c8f040803894f556a3dd5a80b5ad5bb9e47823484ba44094e1c491bd4bada67018284974ceb457525ede723770dd302a36342b7a10,33)
def p65 : Piece := (0xd051ff03fe380000941ad600000020,0x4872ae61900a250e6bf4b6b9d6711e9cd902c80807a425b5cecad8df52b2020a251a08071b9001809d51cb97485400ca070e5e91efc128019472c221e700f48f3c6fa857946439885830bc90a8823ca3352c1a51e36b844b05f81a5834a3e61116d73a8f64098aabdbdb9d5d53a2157595107fc0b67eaad33ea4e51e6da,11)
def p66 : Piece := (0x9051ff03fe380004b6121200000030,0x2c21d0051b756ee7857646900c003974a58db4429000696472e914976a8a00351b84601183f8a03df97b756ee790e18ddb0e7a4ba80bf4b69cd014e034e217960b4cf947adcd8514143d261f8176edad8f2dc870c6ed873c2c960a7b3f55699f28f2cbccf947ba90eec1066dd8f0156f2c2fe9f8db145a727b6e3174815adb50ec86de05a33d6e72e5d34e28b6fb4390602dd82dc5c4dbb6f63c87050cc587051398a202d55b18c3461110c01110b9cb6b721c0b7adbd4e1cf4442c9719a3472f89011e08068891ec805bb1e6e7097db2dc06d8a11a62dbdb71b78e785906ddb7b1e4890a0bb388a48f576b836c508d3176edbd5bb1e2f224239e888592f252827ea1ddce595ec843b202d6c7829c069e2247bab9016b56ee791e6e70975169200b67e8cf19f52728f36ddb6b71b78e785928b1472fdd70b69c75d87352829499131b1a15bd6dce0b8,38)
def p67 : Piece := (0x8041ad008a080004221ad600000810,0x15886c007e0315555540501fe07e031518bb6eaec23634a02800d44545a3e03969f88a809c6c6964c01406001f2fc2715166fa210028f0a0d00d0007e2360a00351e003000d478522df5508d80284d409bfa8f189c9a811a578b831584ba58,26)
def p68 : Piece := (0x8040de0182200000221ad600000810,0x5857c09db51e041558847e236ad808ec76d47f9e0488bb76de836c023f11b8e600a1b601183f8a397e04ce219cb80bd8d836fc08fe76d4781236f440db008fc46c01436c0230eda8e5f813306d8047e23789d9c4512e,23)
def p69 : Piece := (0x8041ff01ea280000021ad600000810,0x36c6bc04601c63f88da99880a003503b6c14046a0687f001c62006001c6a07f0266a06737d531552c26a434fc028f09f6d427e12c0a6a434ec07c0811a8f022ec69362b0a96f56067176a0fba90d31f76d80d0fe0038c75df8dc234c6944d4860a438d31f7f0a37d8daa118071ee1db51bf2c2300e3ed82991b05d89b8284f711b6349b7a067176a0fba90d31f76d80d0fe0038c75df8dc234c6944d4860a438d31f7f11b5071003503aed405001a84d4860a435098fbb6fc0882f8d40d117c75d82808d42682f8c105f1a84c687227c6200644f8d4117d31f7f02281cc558a397eeb8,39)
def p70 : Piece := (0x801145003a300004b608c4000000b0,0x1308c0231d3c9bb000e9e9921c231e4003c69864c5cb763c73a406d2a3cdb42769cd72003288f8686980118d3b42769cd0247a8075a35f91a7a4705bb6c011876d426382611a63828008c3b6a131c3fe2dd8f16927a4068d3d2b2c48f511f0d5b6f5aa0697ad507356e3e501fe3ad1afc8d3d2380d69b25a2,30)
def p71 : Piece := (0x8010c301d0180004b600c4000000b0,0x1b6db00061dbdfc09b6c18b3c0815c66dbd5bb1e019f1c701c70069f0264d5da5741838e399685271c7006965ae71f83075ba7713c1cd0ae036ec1c71ccb42b840318e3824cf0d70c583346d226fe02bb9d20369d3e1003d3e065bb7ad0c60e3e0c1d68ddbf1a449074806100c6d3e0400f4f821eb460c3c7c1f8d220576af9aee72831b7134fa5e3480dbf85c4f5a1edeb43dc65e5eb430edbaddc6f026901ad357ce4,25)
def p72 : Piece := (0x8010d6002a200004b60084000000b0,0x79000e2cadeaedb7105db6c2360db0eda84c75ede802783d063391b001c00715d6aedb60bb6dfad8d836fd6a84c70bb4e2f9ca2,16)
def p73 : Piece := (0x8011f703ee280004a60084000000b0,0x1b02814153c3175ad5d8d0654ecb4003075b3a7064fd17b1b884ed8d6d44e1c7ca01d6cfe031ada80af138545d8d6db00d076d427e2d6aea56d44ebb594ca0e75d6e3e0d4650d56d44e9f85006aeb4760af1f6679109db1f5aa250050152f814014054be05962dfb1b7b6c15e04cf00256da18fd1854a20bd8de7208e517b1b5e5eb544a0db73c7e8d4054be04ce54e2f106d8d6e1db51bb175bdcf0196b900e3065a0eb63967ea991bcf3720189963167ea991b90a2898f7173c09daa7ad512b6c69ce79e3f071a806d8d29eb43075b1f6d44bb8a2b95b1f83502658f71545b3903175adfb33c1a72200624e12991278327eb391b8b91c140f384b3899479d4fb06819c8d80d191c4b5b9e2cb8e2006a07127adcace46e7ca9468c8e24ea2eb4769283fad503f8075bbf85257e6d2051e6da0cb4ca622ca2611a627ad0cca6266b29217aa63391b29a51dae16dbb128ca912,42)
def p74 : Piece := (0x8001ff03fe38000486108600000810,0x69d2f576e98200397abb74ca0e5c5cb576a32363425e8382b6db072d3f0df636ad07056889700ce6faa646f3cc4c720ce531515e82abd0642ad9f2d590201a000c78b7d8daf41c15683831584bec94644bd5ad5bb9e478,7)
def p75 : Piece := (0x8001df03fe38000434081600000810,0xa084e41470dd839698fe0411a74bd0ce46e6fba66caaa202350a88eda81fc09b76dee4d5ded23684e113f069cdf551442a2aa0a154b078fc092dbabbcf684e73b9c8c4e1e384e113f12a0e12e1cc55ad6aed5bb9e47834,4)
def p76 : Piece := (0x8001db03fe380004860a82000008a0,0xb1e0428d1a1a84fc6d3a830e0c651e2749e1a749e19427e27171517801a76b2d108346863284fc4fb2830e0d40c48f9dacb670d1aa034f6d8c3835093c98de270895cc22020eb6351287305a8f5401a000e3cc03013b1a8cf96df56ee782c808746871a861c1a4f472e90c6d508746a88c6821d1a1c71b96661c1a8131cba439c8590aa4f0441132a8119c47a21689328fa7a840e893a46947d1aa068cf5099748e24f24225730d8101065a6538d478103982d6715d9410c387106bc24f26db51449e4e310c38310c3838c41fc46f31048edb9492938c71318861c1898d40fe04ce41157e96d38ebb0e6a5191306298,10)
def p77 : Piece := (0x8000db03fe380004b61ad6000008b0,0x15d1b1b1a102346a80e717a10e8d51e0695088050307568d501f89c41101188eda8ff36eaddcf0aec89160468d511880a3307944ba4316813a65d3042168d512c620d1aa2397ad50263974862947fc5bb1e480d1b18e8f636212a2d1b1e91c58dc7354140d1ab9fad1b46c6a0747aa8a254140c2478f48b98a5b080a105101426628bdd589506da1427817571b10aaa152f8105555540060a1144be2317314a42a1d015218c244d22021d02470a9d44a223d1aad8452f6f391bb4fb4c5214f42576aed7cec6720467a3635098fe04cc16aed2baae3f32d0e3f07baa2019b688c8c24a2155298f604042a43322263ee7342949905a2f637b6db044046a075d8d2a202350bb1a10aec01c6a040423500db07f3b6a034c7dfc099e47810fad5128d2a1100a2306dfad501cbbe7254144632ec52f5aa061191931d5ce4118c2f636297ad50305781259044482a438c74f70865614a61ee3f89191d42ec286bc064141c6a0ca63efe04bb0e6a90a332cc222da8f639ed09de04ced6addcf23c2bb1b061d289d4234688db88a93c3464cf125f1214c6d6f0b28d1a1a84fc2db71f280fc427479c7ca039d27861093c368d501a7e27cf313288dbcc42e93c34b1aebe8d511c899ea04c7289e2429139c85c5daaedb6c03412ff0e31075ded09c20d2824270626ca4f7e31313834c7dfc2ddcf23c0f1769d5874686db0e3f07c5d2e9dc40db4c89e3a97e2e197e2e1bc4a22678ebc270da78b8e38e6855d8a4cc825b636ad075ad5bb9e479bddb9c1cc42ae,25)
def p78 : Piece := (0x5b71ff03fe38000db71ffe00007db8,0x97352b4581743918d821ba40ef8105d518d821a301df1a44889421ba46104a454c43b0e04728b10d5bb6086e91c0ef891aa5803be33cc86e91e7cd46da1d03adb6c01d8c717aa5821ba475086e903adb21ba47f13e7616cc0ec61f85b321ba435086e9b0076321ba43f138f9a8b58dc0ec7bd676e0763de7b1a486cba579fe00ea7a7c48d531b7d4ab8d8cfc6e07634f7f19e99c868d2e9ace5e7f8d3b81d8e54f4efe27ce37dd7bd74e756a338d38339bee2e44821ba44ea5231b0434603be348915042101df02292086e9ea51403be04077c10d1b488a44443646f52963c01d4fc157803a9f89c868d390d1bc289e2a084540753b2434651e1491b6486cfd5600ef810bc00ccb40ea6a3c5d4f3923e7681d4c3f043469d488acc821ba6721a5b4e3ae9491981d8fc67640ec7e086e99c8696d38ebacd439a2568d38339bea9976179a1ce888e8c7f164bf871a88e6dd92fe0e23a31fc4eadd2ea44719f36d0d888e8fc4f11c67cdb6c0623a3f1397f063ab1c4e1a5897f28b189c317f289442feb01b05511d18e9ee2f421b0214a61ee3f82ada1d40d6f11d1aefc04ab6838d444736ee94263efe042db761cdda537418a9b76dea3d5886c813191bd41667995082a03b1cbe2dbea0490a621646448580ef846f87a77116b0a11be1f850b7803a9f80d1bea0a80ef85a509873c84ad4659a8df561314cb25e8b96297bf5552fe65b11de16a75098a25691ef5658a4a27bc5fc217f4ed03be176436773abb4e396a56b6c6b401d6dba00ec63f8d0075b6e803b18fe086e99c8696d38eba890dd3a086e9d0077c10dd3b885fd3b596c4bf99681df0a1321b3c84ad4a3767505816480e99f36dd0075b697f07e0703a67cdb486e9d0075b697f07e086e91e73de03a67cdb4bf941507bfc17f2894421a5fce7656ac3caec953755b42ec540e6215759591ebc59183e2d81b666c2d3ce3ef9f3c7df236b2e6c08d0,1)
def f237 := [p60,p61,p62,p63,p64,p65,p66,p67,p68,p69,p70,p71,p72,p73,p74,p75,p76,p77,p78]
def rectangles237 := f237.flatMap (project 237)
def p79 : Piece := (0x4b61ad61d158000db71ffe00000000,0x4b95a2c0bac590d89003f1206cd80f2fc580f1624e5f8914088276c8644925c6990364325c23dd0192e34c8152c780ecc43090311066f6c8ca0c1a844a5efc780c3090311579e0618350bd96460c24d43112818de3409ba93062985e585c03a04bd8356436240400c38d3b882f560c801f85e4c80c40c0d4801c9dbe598f0e34ee248188abceab016590d02640c0c0018f01af644b813429132558034038af95eea37c1bdb1128bad23d63771cb333680f61f7af6d65cd8d0,17)
def p80 : Piece := (0x9151ad628b980005230dec00000000,0x2bcea08dc7501946b1cfabc414781be8afb65f811b5006a400d448a0bd41ab0475500328d628356041ab20d50246c6f58cf20c018ca279358a94f5769bca92a7c6c9d35a43c54,12)
def p81 : Piece := (0x9051ad628b980005231ad600000000,0x2c59b0257c6bdb51e3556213788daa209ba85a92d9bb6a3c6b1158544132817ab882651d4a8b5e5cddb51e3512809947809841328f037d7b635744bed97e2a1b12007e240c6d5b1e01478b1e003900351e240a8a86c0284c5eac105098d2d2007276d472d3f120555930509ad601427e0af86f837b54592c543aa801946a15435500328d43154324e01cf20493e5073c8a06c26f2ac0a498039a415812809942829003994482515564f001f80f8d5e860fc6a1915b0a083e35980699478d42251ec1aadbd2eec2e114e984ca139c2f60d2a19c4a026509ce2f43159714801cca13f13c8188abceab0a8829ce13284e717aba8b045a80d3284fc4fa85ec1a54055b5930509c9e3283f02ade54825013285a77a4e7d536f457caf751be0ded88945d692a6c864b0b534f258983c2d4f349616a69e450255745e582ab21b0b534e5574158aac2d4ca139e40c45602cb2545425a9940a75298294fc4e55b4a64ab00680715f2bdd46f837b62251758a9510,36)
def p82 : Piece := (0x9011ad628b980004b6121200000000,0x5182b5ec8d8d018098c48a00350624e5cc624536a323635b78329f8dbc194fc48a6d4606c946f6f70f64998310ea9b18098c4e136c13189e36351d640c26eadb501a651b0756a4b544c6039f58c8a0bd5da1d8721c8700c04c6167a14386376c9358a8badce0b8,13)
def p83 : Piece := (0x8011ad628b980004b608c400000000,0x364c0c27065ec5ec6f6f0063c3d8bb1a5d68c801a8d92a48aeb579d5b06d8a3760a83130306f5ec1a880188df529a80d4801a801a904ea830348a6b18327f0062f71b9e49fc49db30a3588018af3a86bc0072006623724750194475eda8301eb10c8a4eb00d4801a801a93b6a0c491af3a96db5018c6a98184c06d40631a85ec1a5e3b480198512260a220a0c0619350030346f50030352007209ded9850348035a6eb1517593f13c9d35a,31)
def p84 : Piece := (0x8001ad628b980004b61ad600000000,0x554d930309854554586f82a2caf440b5db5018c4da8842e21be8897554e8829aab4dec215d5400ca350bdb116d8a3760a83044eac674e700cc48188a0c5433cfe00c2812f7b904082221020888c071b1098285414181a9130300061407112f205637a23650a061835089430a29e881955260502014180a8b4c0a040283015440018501516d44bded50c2409bd5430902a8657c37c151669a215088abc10a8c37d1aba25f60a3218c32a18481d622830dece18738444215088949035e073aa1848188abc10aaa306035a695f6a37c188945d631326306184815430902a6b11418a3c062060d460d622902a4de150c240c455e0850306a17b1518369a57caf751be0ded88945d68b28c15aa031a64fc4e,33)
def p85 : Piece := (0x4b6173a2b0e80001b71ffe00000000,0x63f327d9b04bb164316a1f36c1fcedf871309962c838985ed8b20dbd1fcff3b7cbf0e26d33174299f3d0a67d0a67f1a668f44ccf429d338ba14e99f4cc5b21d1a6811e9cb1dc69d02fe48d1603c4f30b248b1272fc4d3c82d8bf2cc3d15e548d21369d24699397369934edad9e909b4e77e5987af4b48d126d073e8912cedcfe269140e89c2fc713f80d85030f6a40863e8925345626595006a4da0c7d126417b560ba24054936831f408c6b4904ea591f6f963f8713699e4d0398aa2db4a7448724b45faf3680f61f7af39d18e599b59b0,11)
def p86 : Piece := (0xd23173a057a80000860e8a00000000,0x44ee705c7b0691621caa1912007a640ab21c888da2fc68227739ab088086402895590e4423d534c9cb9748440540828946949003904ea8e5cba5590e4448153401f15689a2a902b63634251eead4d2265d3228e44ca8f5473209974c8a48d0265d2a844ca8f7428265d320545444d62e669e7082a90e7407386f7168b887cdb005011bca543a047a0557f1408050a8af29510a64d62e66882ae5a2c0f8a9caa1d14046a34847a046a34e8155c952dfd52a723af03e733403cab901645001a89051121404ca0592449941cca24164082a9a01ed055357e00891a426d320422fc6c3d89f8ac9cca9294,20)
def p87 : Piece := (0xd23073a057a8000086158600000000,0x48a0035122277382e22fc6e90e90e9050ac8722348748748072006a1590e44481d007c55a668a90ef38b39132c8ae8132e8132c9a05686a240aa22690e86d3ce105521ce8d28779c0bf1629aa8a23492300e393408b8b77059ebb6a375444d21d0da20ab97348b10e4369e748722160ce68a842d23484da7320fc8113421161b640845b95450de1ea8dc22aae5658167a55c822773833d8b45c4d94debb0f49c9294,13)
def p88 : Piece := (0xd23053a057a800008616e000000000,0x45f8d9abbed0e54132e973348bc5b9105523429a425d289dce04406ac56439101d13454a69132e90e8504cba55113410db3344154873a02b29a6e11efa0bce62d17006790f9b6a4718682c7bc6d5cd4d14046a340e633c214595ce30d0398b1a8dd511358b0db3344154d22c4390db33643910b00b3454216ab05207c81134a7cd108b72ae75607352b6ab92a4586dd0552040ac9c9294,7)
def p89 : Piece := (0xd230538057a80000b302bc00000000,0x25c8184c013280c4489001407348101b84dba277382e6ae36342116e550cf415c7a66a249126f2850734bb854ce40854a1865d2608e65128d26f40e614ab9902057b48f7401f15687335eb10a955b9ce2921800cc399003312a991bcc326e061b61d02330a1c836f4eda831287be9984d6a8215112680301cd2ef1bcc3a046a34491a54449a00c36f468fe76cc280e6977d330aa211ecd5b933616882a5b2439d0,17)
def p90 : Piece := (0xd230438057a80000b71ffe00000000,0x926b1620aa403e2a922836f408f4e8a69dc23974ee15a227738348b5496542096542612caa43954446f401f15687335eb10a950ba48d2061b723408f4e5cc625d3be9ce0d0b239d1cc9a7f8198974efa0ba4801c7a24e811a047328a4449a34ff3966039a5d3be8a888dcd62e169e7082a5b2439d0145e8585900350dbd0231ad2413b1f6d46ee64e8e7478d94d62c415480f8aa4a2fc6cd5df68939534131cba7773348bc5b910552346929abbe45ddf2bbd1607c55204390d20a34848ab0ad14046a34847a046a34c8a00351a6e2b8f751562b0ad09735eb11a0a95913577c12828005134b234a9312149851a645001a89124294e92345011a8d2a64912847a04731891a047a3f9cb98c280e5d3be93454ae872e7391c8028301cba54c0b916473a04661ce9fe76cc280e5d3be86b71655a034828d21524b941cb213794144b2ad14046a03dfa046a34c9a403d3a4d5b8e651575bdc2830a532ab6a07be469205071cca25d3b8512cab411a0428099448a4449a40c68030a039a5d3ba9a4801c6a3449d1a4c11cc23408e650a2911268d02331a688b056c6a039a5d3be8b66820f903d51121cd3823d20f0e6,40)
def p91 : Piece := (0x9150dec186f00000230dec00000000,0x77b3d01b7e04eda8f026998ef6600a0417b98a0a1b7a047a76d47f9e04d33173ec75500328d745011a88e9a80d1a8d7488ef69a08118998ef6620b952c62662e83bd9ea200c26b9862daf3eceaada1f36d379527c6c9d35a43c54,11)
def p92 : Piece := (0x9050dec186f00000371ffe00000000,0x162c80bd8de7a036fc08fe76d478134cc506de811f8d23798028105ee628286de811e8fe76d47f9cbf026998b605a4c11cd2e9db512e82ff15f00e3c67aabe04edb8f026b9aa965829b5b7a5e32c9712abe257f144be229658bf15964b89574d8aca6d8166a88a01c4ca0417babd1551af6dc28e5e7dbcc511403899408dbea55e56ba662af1975712467134be347011b89baa2ae9ac91a37134be35d2371cc4a04071328ea97571246713095d648ce2651289a8bdcc4a040713286df8d1c046e2612ba046e2651e04d5e71144beb2467132895710ba046e2651d428e9ac91a3713095d3525b7e47db71cb9944be04d74ce2215792545574a0413332aba502665574a04d3314bc5ca958c996cbf9e1c288a5962fc54aacc994470ba6c56536c058264607b59234a55b5a8bd06de811f82adad5e6542563ac91a581ed3525b7e47dbe5cbe1c4ca04d74ce221579254a880d5c6c2f75e75099448717db2dcdb632278ccc882f73d8cf8134cc5da509b609944abedb6811cda6c3363512e8bdb82edaedaf2e651e3517619bb0813082f7570f6362b7a9295ce4980265af3ecea01226ae37ac44ca26b113ab5c4cbafd8b89135637d15f6c51bb6c67c09b6c644f1999105ee7b19f026998a1a6b180d1eba475500328d745011a88e9a80d1a8d748ec204a269a6da0472899e9b6811892e62e54a2662e818b6bcea019ebda85030c1ae7114651b0521f36d3795252a4e8810445ab1025ef6c44bc6c42a111085c1455d12f5e7509944db146edb19f026c2ec644d3c6664417b9ec67c09a6628816da6811e9db5134ba0bfcd95541c66aebdb71ae7e04552c10536b6f4becac64b855fc512f88a5822fc576564b81255d362b29a205988aa8070a26105eeaf45546bdb70a397b056ba662aeae9adf91b8e5ec15ae91d5c4919c2bac919c28d82b5d1c046e15d02370a360a8e9ac91a370ae9a92dbf23edb851cbd82b5d3388855e4a52a226b161b666c2d3ce1054b66c,47)
def p93 : Piece := (0xd230dec03b700000171ffe00000000,0x67237982edb7a294c7d0070503e898469e8a531f4173f1b6e0a0dbd0234f48de6a475de628286da94c7d331442aa531c511a046a531f416379aba046a17623408d4294c7d154c1426aa94c7d14046a15d0235098e11e811a85298fa0b988566b16226b3680f7af2a554e2d9fe22fc6b9047b1b8ea1d5a4725aa348fac570ead406d3ac6e200a0747b15c14756a036a4b5472f48fac57105e480b22a8028d238df5ed8d5d12f2042ae6fc0d20a34afa2808d46908f408d469d1704c14262eaa006d5e864d46a286904f4823d5dc3d8d8ade913b9c9311621c978bc4732e1532e140f1902d5400da94d19351a8954ccb84d74d8aca6c80b04c8995537a709ea9b7ad4130509aba456e34e95b15c47d3550e0c8d1b850996f07bd5d3532346e1427a47d74ce221575643910953407c4b45faf3680f61f7af39d0a882a92,40)
def p94 : Piece := (0xdb75fffffff80000071ffe00000000,0xf646c68cfd8ce282191c491443a67ec672f6a8b7382e03391b52401a32389228b48034647124067237200d191c491459508890031e40c6d5099119c5020a068c8e2481515099119c5820a068c8e2481542644670af86f837b5459511358b0db334f384152af2bd25a2fd79b70fbd79ce851a0bc8a00351229a425d2a6993972e99145d2c05a45001a8916e584195e48dea037a8f756b2faa9a6701a5d33eaa2eb3d91b1a15bd2277382e22c439543aa801946a11c348f11f5e5e91f5886fc902d5400ca35172d50c938073c81909b15e517921708849c14691270bd834a8673224ece0568991c49e40c455e75480b1510449c14691276704bc42b48141a8d23893c9abab0af95eea37c1bdb1128bacac87220aa691621c86d99b0b4f3a43911a0ab6a4cac0bac59529ef9d9b0a53df408d77a046a53dfc69989962ca94f7b3614a7be811aecb794a7bf8d331483e40f5bfd9b023d2b10038281d65efe83a7db5098fa2dfe0ef6720801f813b7bf8124cc2fc017aa63391b29b5bcab2a8745011a81c23d023503e81b1e01478164b126507e14482d8f003f8561e8af2ac6e0a37d248c038f793b6a37934e5ad98809f813b63f8133561ebd2d226a434e4f09f6d427e244b140f8051e037e58dd48fba8ab29a2b5450c8a0fba90d31f7d07f001c63aeec29a48a438d31f7f126818daaa6760298284c683ba90e4521a84c7dc4905e8441530509eedbd14046a1762d8d023509efe0467330a8b0b2290d4263ee2a9a4801c6a075dac1d0235098d2da48a438f4904ea591f6d472d31f7f0249a073154595b36044d0802e2ab21b666c2d3cedacd81055b44b95a2dce8b19b407b0fbd7b6b2e6c6823a70fd4e9294,47)
def f236 := [p79,p80,p81,p82,p83,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94]
def rectangles236 := f236.flatMap (project 236)
def p95 : Piece := (0xb9d1ad620998000422000014040000,0x138189c56a1777d63e6f3b6cd94b773f611d670313eb18b14fbbeb1f6f8d652d1c032c08100191300d390228cc034c036226f17c79a6e79b1b045947645b59e4980698c4fa89708a64c031a64c4bc93a601984f59d39c4234c0698674c42343309ea29c3264576f36575ac087ba,11)
def p96 : Piece := (0x99d1ad620998000422000004108000,0x4afb3ac88f2b86abede6cb782b446f677675910cbf2a048a318bc926d24e98066139f50a8acf24c034c6270ea299300c6993d6714c9b1834c6139f50894924abb79b2ba910,5)
def p97 : Piece := (0x91d1ad620998000422000000150000,0x32ec5841a83578b11c033641aac59477607fab20d904493a6a43309ce15041d664c031a64c33eb327474698c273ea1129229564ede5610,2)
def p98 : Piece := (0x90d1ad620998000422000010018000,0x162c5965d9015aff56f215249d3521984e7902a795c2299300c69930ab18cc19d3630c2634f3062a4f24c034c60338a64d8c1a630986792601a63197633a92094abe575842f8,4)
def p99 : Piece := (0x9091ad6209980004b6000000048000,0x21c1467018c4e4f66313c45be2f8b593013189c26b213189e1c5cc6a8b0adefade4d94b773f6,4)
def p100 : Piece := (0x8091ad620998000486000004108000,0xb2984c9b78f34dc5c51b2980da80d327ac44de3cd37170ebaec22c4801cd398913d42de584c0c271d6c00184e7d62f76968e018212b22b62401939e6312282d7515816a018c6264c2a52f516bace216ac60d3184c2a4963c889232006346463069826159d4080730c15220c60d3185244e33eaa8bcae,12)
def p101 : Piece := (0x8090ad6209980004b6000014158000,0xb2fa8261326a0968cc034c980d101a64d488b55dbc79a6e49b2606136b17c4700c92456456cc803273cc63512be6492600e6b3200732616f1e69b8a06700d39c66984e70c58d62f88e018a081075b3a840318c4c9ea2f22915d42018c626d442053a7a80c1cda8acc801844ff4314c6139c2af95249165e3b00184e78a38062e116c208063189930ae19c420b1834c6130d956758201cc30568831834c6138cea8bceabc924c01cc980720073261148035a6c45ab78f34dc58130309ead62380608542265882018c6264c2210400c0634c9ea112b3ce01a738cd3098679c034e719a6130ce06000c26d363ac58d6238062cbc8a882018c62612f3a620183984bae1108d0c53184c3279112004c1984c2ac9200263480098d198c48a882018c6269d3100c1cc208846bfd0e630998ddb022d559fca8bc8,42)
def p102 : Piece := (0xd6b173a045a8000094000000118000,0x1653709b7516a306be2fddf5bc5726ca5fb9fb0dc26dc668bf20f378662b8561b9bb458872ac80cc556477da338ec2dc88732331730ef280734bb856a5f90e66249403964de563269778cc4815961773011cc625b980b191cc603bc8b4b35640be429cc2c41d8,8)
def p103 : Piece := (0x96b173a045a80000b6000014158000,0x7bd100ae15921c8a198aac8efb4671dd00f769723ca81228ac8a3a0f755c2b2971b51c91e5c8aac94934dcc2547318de4d24a2d9877942839a5dc2b48eb832916cc55159095e429c88858fd11a2162150d3357beab9464f8e616af9091655eeb190b11e545439e9bca01cd2efa06962ad24b73011cc637cbb2916cc55154af21422418098c2b8762d6e0a0602631a0bb84c01318d371545a8cefade4d94bf73f70b9825858997799bc330ac3b0dcddc8940c4b2d246826394c6927ba5652e36a38215cf4d33ce4680198de6942a52fce7249a33900313bc734a1312514d2162658c32131ca1de630a492d3357cab922509a57ba2ac1304a0265de653415bc330ac37377239940c4a5646d470515c8a26394c48ac8dab0a1cf3d0100cc6f34a192cb0ba04cb1864263943bcc6259aa2f93b2493700e5de2c9a5dc22c803741466b78661586e6ed409800cc39080662509d8b04a062591808e426394c4b409800cc48080662509800cc4a018403312e94e0452b236a3821491492472a0472ef318d259c99b9ce400e398c4b257c874904038e631a4b30e6e40c681cd297308c30ca7c0e63129770e79c829d704c65d92b2de44823966312de402658e631a49508b208071cc61a7a598b97641858180031a4f81cd2d3875c1dc5cd5f2a48b0890e616,47)
def p104 : Piece := (0xb9d0dec104f0000022000014040000,0xb8a3acc034dac44ba1777d63e6f3dc24e08eb28389758a9f77d63edf15c6b0ac4700c1020056b7866158be03dddf9b16450cc59f17cf3573966019c4d2885cf5da5102371289a8b2d4424c034730a512611b1b89a513510b2ce4abb79b2bd810,9)
def p105 : Piece := (0x99d0dec104f0000036000014158000,0x257d9dd9d64432f65434cf8eecae7a6b9cb300ce2697512f9eb28826371289ae8212601a398496a2944131b89a513514b4ce4abb79b2b885719760178ca0e258aed6158762f88e019b08cc34cd5e3bb08cf4d15d6598067134ba8a5a79944131b894410a47fd65104c6e26944d442cb4cd593b791162cb2ecd8f32173d25104c6e25134cc5958f2a8b9cb300ce269639cb300ce269622cb412601a3984d253465127c7128c24d190a2944131b89a51059699895f2b885f2c8813092173d2608f41318936998b2b7055c040984146601a264612688a50e0a54e44534b5d055fbeb79ee1276d284d2ef8be0b666070025c4b32e13038012e259b55f41456b78661580f777b081289215c046e04168c944164762f8bc768997024b15f2c0812891d6c6a65c092eb1d347011b8134a3251240204a2465071132e0496327011b8125464a26d92d741576b0ac4700c119e9a2bad9575019c0934ba8a564479f3a098dc4a2085545d4068e571a884b3a80ce2317501a3144c6e25d4414c2cb4cf5d7665f9d4237134a24b6d57ce367532308e348cc290a5a00d1cb47fb1b8d239c456c6e23a1919c69112694a2d596644cd5cd96ae603381269442ca4cb16a201a3d4423637134ba882949d175f4574100d1cae04b02019c47a08068f4131b894414d2cd5cd59806cc0613303220d17134a2cfcca2098dc4a208f3e73131b894492a2904634ae04100381a3908068e42637128829b6c96ba0abe6af911b59b0,47)
def p106 : Piece := (0xa2e01da06c58000016000014158000,0x79da491300d30c9b80fb8bb868e8fb845936f327ca9cbf75cbb0ee9cd65f9d24dc07de4d3ce5d93e54e5fbae5d8774e68fd73205b0648b8dc0319c6f20622bb050e1a774217615d9139403712a720576882ec39bbc6501a54f73bad3622d0591e7cc920e030e227ee1a774510e030e2bb0aee92272806e254f40a72884686e254c5a0641576f973b3965c77f3101930dc4740e8147470c671a6f108aec1596290a531d7695d163108a147470c671bc422bb24f32272806e254c2bb6457ecbbae48380c3f0d9241376194c71a27744380c3dd857429ca211aff43712a7b60771682c923cb9d996,19)
def p107 : Piece := (0xfff1ffe36d78000016000004158000,0x5b828682b78ee01d801a0a5645d119e8aa94c7d33119aaa531f3554a63e998aa88efb4e1d71798745f9079bc09666023319c86be2fdbe2b8762f9ef616e740ae7482ed61c92fa4815cc2f4378ee127087fa8b1fba129c880a31ac2b22e81886378be08d858812ba67aa6380ce131f5d3312a950bd1be0b20591a06ba2f0bd1463585645d033cc8142c5fc978162facb38588cf3cd54c7019c263897d3ce899808dc184d716860701a3303e8998108d8dc184c4bc85858b40a998d5fec6e0c27a8a59e99aa98e03384c7d44ba6be6610c8cc6ae1385ea3c8c2191981874c5252607709ea292f0bd33d0ac815c88f3242c2ab053521a61595b1abca9dae0d716dbb0216a87594039750ab0bf3e97a4fdc374c65aba6898069874104c624822098d31032d15d5ed706b8b6dd92159c049d60ca01cb3868e893856565e93f70dd32c48d35d749d308e54e78c835c2db76070dd32329d308e54e78c96d7465c2ec48d67d58c103a62a258329c62075904038cc892a618cf25429a90d3096d5674304d315110c8c48ce194039d0c1279786e99b6064b6ba2b0bb121968b1fba02caa285300d308aad9a9a51dae16dbb1cece7692f11674c239539e22c97b3a0bc5c328072ce163049c2b9bfe5ede770dd3155029a90d30a88364a2bf0aa48a3b5c2db67428e670d1d1270a9a60bb278a0575d512c994e31233843a3448201c66448ce9e292a6192e2d9d0aece43becd94bfd803df211120062481f2215fbdef8f061d41e79a0f406bfbe4d8be52fdcfdc8f3e570eb22792500e51279350af0b10e643987175a17e56502e679250a0e5127902a2de740616b2f2089d0c1279755179160c2c46891e5cc9042eefac7ddb5eecd94b773f70cf95eccbd96b228682a8b59b13652ddcfdf9da5e439c822601c69892073959570ecf221690aa66157ed0398aa496b3e45b0110b48eb94948b68116cd811b7965d4dd5e93e54e28e5fbae0d716dbb0e6a537809c9e1ed3ba14,39)
def p108 : Piece := (0x2f61ad614158000d230000348c0000,0x95e8b1236051691b5817e53e55ea3b2bb08b73a3458b2a2d5bd1143820eee00319c6e209c09b88d301eee2b7a22082bc8d94b2e56b1754b45c2dcc2f60916dac29f3dd55ed9e85c2f45973676585ac826e0318dc4935142c2a0817001b8302464d8491c006e0c444d44107770abc338dcc081af149a857d94b2b58ba9590f4ac2ba17b838de960f4dcd7570033885ea0338dc54b07a6e2faafae893500cc6ee24088b045674040331b8ce03b0826a20806338312056104100c6701d025824d9e19c18dc416daf87058a42f700c201b8dc34b8e5820dc1c6e17001b8dc030806e370e58034038526b107a6e058a65828c2e3b040370208063044234370231b881a5a910c85020198ddc044536ab02a391659b3c33831b8825d60d7abf0b65f60806e1b81039600d00e0d7abf08c49ac7652cd85d690e616,26)
def p109 : Piece := (0x39d1ad6209980005230000348c0000,0x9a9590f08a5b60abc88c5ed66c4ac2b95d755416a64c6152de69b8af958c18b2100e61930896d842d2734819d6a60806b534898469cc0b6d7c382c502184caad4c9861a5c72c116f04309816a64c30e58034038526b179a6e058ac621d842d4c98610c4034c211a98629cc0697e545059655811a73025d60d7abf0b65c3b02d4c9873872c01a01c1af57e1189358eca59b0af95d610,8)
def p110 : Piece := (0x3ff1ffe36df80001230000348c0000,0x12b95d890984a9e4d3ba575694e11cf21aee1b764754c2e003712a7ac6708d39defa54e73ba57754e41713bdf06e27953d6418c8b1a9ce76170bd759c239e5934ee95d5a538473cb86dd9aa617001b89538a720b89e7c0dc4f2a720c75b1a9ce74ab1762561605928c630b56211c5efa5709893cb2695d5b2c9584c2e003712a6e74f7ac16f4ac40f4ac0403707ff0c9efa7c0dc4a54c49c3ac6c2b2216b4ad16e746852cc9b785907652cb942e41e45e8b2e76b3b2819dc0071b89e52389074f261c3713c82c83b2965ca171592b4585742e60713198ae52de6eed617391a27b2100c7713cc1ce42edb689023703cd2672d0190201c720767a31dc4d20739e42ed2260713159248380730f163898709582665811c039878b1c4c387316455e331e6eed451491b39cc23703cd9e582cf20a81ab05966e6415c591d3c9870f3702d892cd909ac8a9e6730a386e25239ce400e399c6721f6cc23701e72ce400e3ce52673e079b898713039ec9e4d18f989819004d1c8234f261c3cdc0b29e40eca597362442d6d165794e11cf25ecc6bf53af7a9f9cecadc7a15c15d6717e6cae15c15d4b7cca456eb71249795fa73696f95c5ba7836e295b8f57b22b27bc24f0613798714a418f4026de31256c8408f1e9cd14840347210ad8efc7bcc388294f27952caeac89a9590f10f58a5a22682c144ccc2607136b9c4515a6603dddae164a31130596baf9b0235ba18495c4c2d63aedaed67658dc6628928f9967101a38dd0d2e6e2610881ecc4c81eb3b2e6e2614414b58ec23cd95ec2b35a21cd8e1f342217a8679365695d1332c08a51c031a51c398b585ebb2767654f3c9a5772c13029d9d0d3bb207843ed67530d3cdc6947cc22d7650442d545d2d91205e4324651c031a51e40c44e516e45e4254e623ec0987200747771a51e40c44e76f3225615d66c294f7b3626b680fa4a18c771e9dd53676e93c3da,40)
def p111 : Piece := (0x707fe36df8000d86000020818000,0x1978620f68596d75d11d40331bb80c4412e1d020806308e03bd90c568840331b8ce02cb1351040319c180c740818c19c18dc488a975f70c0e7c8d441508c5c6c9830b04039864c2265aab49cc10806b532611a730a8a968747ce5bb47585e8d1a10e8f9cb640a3ae8b2543e6d8b65ad98a1cf44e55984031c4713cc9877ce52d34d046896801c736ee130e7a68ae8144c6e131e60e61ce42631dc4c9877cc49e5a2b4bbb0f6a1d1f396ec2c85fbae0d71cd4a12b4,9)
def p112 : Piece := (0x705fe36df8000db7000036c38000,0x1cb95197a492395023703cd2692583a3996801c7338d25232ec590806e261f49046e03904038c329f037134b41e409595f79ead7e44ee6dc5b0b3a47950aac9676d2c5c8cbb01b2add08987bc87d2411a6186411dd261ee24b41d52b2dc5b0b3b60c8e716cbb1aafac75731563ac91a511c4f327bc452d74d3473a79d4239a5ddc271124160a228c6427fb1cae264f788829e5ae8a9592b4f6db8b61676d2326d3f15d9266e996e46eed0e6e1648f58ddc72abb6de4f2b858a952d9b49e4abd78e5572a55621c958142c0b25a6723d78e5576caa548256acc2eccd9bc8c8bc54d531e4ddc0063389a54c7df5089bc3b1ce9ed102175c4c973d9022788992904c9581324a32ec8992d44c13252a7a0fb84523d78e5983ffd8c6aa893c8cb65b2e38b5b2429ebb315f5faf16b616748f5e2c7c5b0b3a408c49a893ed0b85c2d659708bc861620806308e2799308aecc31597ba60a2e6285e7e73100d288e2799312a7b716b60e76d934aee2e4532c14f6339245e4908068cc261cd289ce9ddb198a4917908068dc180e6945c35973867cc4100c696398c08eee722acb14201c6e25104031a39044d1c1c6e053189531270ab8b2316c1ceda520fbc8f3e7ce62e75607791ebb3203b65fb1cf58e820f3ee03473181f712716bac42e75f2100e631bb80893cadd32cd581b356059756045d59756064485964af0d1b898c0fb8938a47ac6ed9901db4a54d58c801d974519333fa112d62d6d033f9764bf57d30b9a7a5936c59b166c591041ce9ef009386338993dc223dab2e19fcba2b16433f9744cbb0cb65c8218f4026dc38dc262072c01a01c19fcba29cc4a51d590f2ff58dd80eaae57d78b2307c5b0b3873b96c89f6935d3388a,23)
def f234 := [p95,p96,p97,p98,p99,p100,p101,p102,p103,p104,p105,p106,p107,p108,p109,p110,p111,p112]
def rectangles234 := f234.flatMap (project 234)
def p113 : Piece := (0xb9d1ad028a180004b60000000008b0,0x12bb20b8a701a712f14f3fe9faab676b2db367cad3ce098556ced65bb46750018ca021888065098619d45001a81806af114fb795161164041114671a737db2b2898069a919cdf6caa21f08a898069ed8a05512eb08b5b1e6d627db6b1b4f19d40063280ab3a8a003503044a2b1f2bd8db65e7da2b4570194261c42aed625ba22f2a2eb4e200cf9478458f1e54006a13f1e444fd55a8758bb6f009f877e8ce6fa8758b9712fb7804fc0565446de013f0df7657c0261f0b2b11025e3c514d859e100d3f1b7442bb0b3d400d3f1b0b3d400d3f025d51015a3c9e79c0612e67ca3d3ce0184cf947b6167ce03044030619c0601ad3574fc0969e78cfe2701930f854429e275402327e1514ecb9fc799d43ad194261f0ad8f13f975a327e197e27f2eb464fc2a2f2b88b13f8f33a875a3284c5a3ff11100ca0314fe414061f220bfa80c4987c799d78c565c060d3f0aaecbf115c06501ade5794e501a7e15f211163c4fe5d68c9f8f2035a6cb70975844549d97b58b2,34)
def p114 : Piece := (0xd6b1730056280000b60000000008b0,0x28662ac194039422acd37315605b3f6939b6e810e793fe775001c6a05dfca800d44798ab043e402351286115669b98ab6fe5c8805b3f417ee50eb17081101fcf3dc4c7bca03eacb7131ee192d9aa28890b773c72e5cc2e162874a8a003512e90aa1d3e7750eb63512e9dc3a7cbad974c7985617c860f28d21cb4e2c1dd517cc8448d212e916469132e9cc505b49cdb54b72dcb716d3b898e5d22db94e07396eb282040a1d2a6e11ef2e90e6a874ee263974877cd5164690974ced65b234f9dd43ad8d44ba77173de469132e98f7cc50e9737f9dd43ad8d46f2e90e6a874ee263974877cd517cc9410aa9b807ba9b807be62aa15bb9e28d7f737abe442d9e9f3ba875b1a8974ada77131cba45cfcc811a7ce7fc23501f910aad208c339e1550f90c1e50187c860f280f3556f2183ca0339e155f32e9a703bc9611214730bd0,19)
def p115 : Piece := (0xfff1ff03fe380000360000000008b0,0x4aecd9f200b556b074edda228e624a0328944ce5b0a501a560e9db9ca510140c24b9c9788b6f222cd908ce0ceb2a8833f9e0ce22aa25c46791e6d6365f65e511449406512891164aed605b2b294405030873c2ca55622f2b88d840f025b8beddb7b9e4790e0bc5f104ca2662b6d90be023144c627816dee791e4856e2f9f894068e3980d18928bc4a034711318928b6e538be7e222908d840f0246706708545b081e04cf610cf813610cf813388aa897cf23c90892b9f808f313189e25e0239098c4f025f3545cf23c1163ce0bfc8046a25133f39f9cc06cc2ff1a8944179cc40502658c4f22144c72882173f1e5710225f3d114068c4f1280d1e6263133f9e119184a705e1539e157f363c88c8c215b1a8ccc8d9f81042ae2d382f0cbf3e45018594e8d466263cc4f22323082f0a8be655e3210cbdac592f340873e42768e9846a131c5cd3f238281e34f317cb9100b55682fdc8b3e44854c234c5b7ab763c15b8bc1745316901b4c698b6e538be7114a416bdcc2fcc2d5f228fa406503a7a653a3509e91f34fcae3e994e51a478d3cd75622f990892b22498469897cd5156ec7822467e731f480ca14a7a47148153f2253a478d310b9f9102240b4c9308d31b4d38254e7855fc8afdea53d23e7a7c8e0a14a638da7312e2d382902d3e731ea531c6d22545f2bc644843985e809fa874145a6e8875a13f556e885b9915dcb48730b527cdd9bb375485aab87c893e91e550eb46512e91c49c2bab15242c2f224fa44cba4712712d2155d65e5b853aeb2b191e54730b11a24caecd9b200b67e99f52728f36db716dac32ecf9005b3f583823f3b596ed25941075001a81c4cd492db799bbb58da4a8aa083a800d40e2045525b49558596ecc5524b2be7694ddf363c09b994c7dfc08b79b1e04dcca63efe04cd6545f2cbf026e6531f7f02045556165bb315657ca9265ed60459a9babd27ca9c51cbf75c2da71d761cd4a0a52,42)
def p116 : Piece := (0x7ff1ff03fe38000db7000000007db8,0x12e6a5607c43d61dee8d162c6cbee036e01cb3f8c816ca2eb778b4c1ccb696bbd72e7a6ecb8850bb201e9dc613bd142c4001efa4613bd08e5831136517e9b0b9162c80636e7fd3f556c8b20018dbb7d8c5de8007b8c26fbb2f62457f007b8c1131fdded7f007b846129b4572f0bcaeed94597d21bb2d77b57c01ee3062ef6c807bbbd000f708d112e166cb48b0036e1c760858a659b00d00e96e59fc44a2eb691243bd72e52fb65179bb0bd23807386737d4be3feb32cd6a3ce7dac31fd2fabfb35a8c3cc33a9b0b2d238073dbd5bbc1455a8e438063ad4725a8c39067cc5ef145164becb05cf69223fe78700f3152fb60ba19d45b48e25c25dde08c5eca978162fe6bbbced604b96931a3b47bf7b84a170f6db02acea2cef5dec2c425f6caf99ebb82c447f9130720e102c95deef749ee34544a1e620a24bed97d238559d4584dd485af30bf7b4b7a6c3828b98d90c0ed2378de225a1c08e51612cb99bb3f81f03a3d23f89d652cb91e7f07afd21f89c7516b2e7c4fbe94e594e8e54f4efe2795a576e9cead1a737d587e2e44890cbb2181c378d3b89d344cb911658607781b4ef11056597e3cad284fc4e2b33b2fcad284c69e2291e5973ee232e6ef81f03a31fc284f4ee24e7344ad1a737dbb0bc5578892b2c73e328962242e765d8f03863e31fc699e16a067658ea43f1a470cea2aba8ba824fa4765cbe146e39f0f71bc289748e18893a974a560b14582c504c12b4b098a098b098a29ba17bcb0bb2c585aaa8b165d80c7f81a3509e91f78893caec9ba41dde74d65c2d97e597e070c7e0747e0e685928ecb3d78e7c31a2a32da5f57c18fc0e1bc69928b2c031f81de068e2160476d8a49427a771279470e6215759591de7af16460f8b61f7cf9e3ef913ede616cbb2e6c08d0,25)
def f233 := [p113,p114,p115,p116]
def rectangles233 := f233.flatMap (project 233)
def p117 : Piece := (0x80661db86cd8000000121214008000,0x6ff4747400d3d22a752c630246a4c034daa44fe158afef90ea500e58bd1d4911743adc25dda9e8e9a8b5e984a9a99d4d4749a7f6e036f2a674d43513a90e830180064c70e53a531aa49403959cdda80251c3dd3ea6a3a962380c3872440061c3de54ce9aa32682a784dc2e498,16)
def p118 : Piece := (0x80461db86cd80000001ad614158000,0x912246a4c034daa44fe15a4fc5d1fdfb84bba73de8e9aa4486efc4790600c694753244f700c7dfaa449fc40061f70e54e274d52682ec4dc2e498e7628fecd4f4f06fa7b80d2a7b9d355ed9cdb46ad34d80031931f78ead3f8b5e36e12a651f28784a98e36e3589f88fb8069eaca3e50f000e54c61f789d3549a0bb49d35a3b1d9d6e136e2937952c9a5de411d09d3d9d1d260e1309ee214c7bf1c263862747b4b0769bca7a1de9284d29d68209a5dce85a6928389427bd050bd384e508a3b144984c98853d8ad36f43b3d874993fb76a4b07dc699a827ba57f6c22b8ee298328389432a7db712a6960d30fbb50622dfa3b3d89ab42d7b554fc06993712b52983557fe5c6b6214801cdb8bfc0f7944ec4310e58ee136aca7a6a8a7f037ce83b2f09418c1dc4c9efd49fc747474d4107128e34cd420800cff5c4d2a7bb50d04ea213a019c0e1cabb35b1922214039a51a4c888320060c60ddb71cb9a54c7dcaf95ec6ae9d28d0885934db6db61d9ef43e9cfe8e1040067134a9ee111d35682ded9c1d9ec5225947629b8ecd5a4a9fcff5c4d2aec6a3bec114b3269651d1bb6e269531f78b568110ecf61902742f5111d6e9897c46b8993df56342e8ede54b28ecd2ee276214c7bf046b84c70a5947629bca7a89d045b0ecf721ab4db610fb1838ce26954cda408396c64d2ee276310ec235c263b50777a19c6f1ade53d44221d9ed3f843ed6f1044be0308d7fae26953dc694688706aea9d11d35682c9b1ec76,37)
def p119 : Piece := (0x883b45cf0d68000000121204008000,0xea2a500e58a3ad0ea508e53a8a0c23008e50cea280230e53a8ad022a29300d35a29300d39c0130e78a581ea74c35b58aef3406fa612a7235b6b1d27de4e11cf2a674b6ba5cd1a15bd7384dc2e498,16)
def p120 : Piece := (0x881b45cf0d6800000008c404010000,0x400c4d40400c43ad549f384b3c549f3d6e59e2a20b068b0087d64df7994536b6,8)
def p121 : Piece := (0x880b45cf0d680000001ad604158000,0x48aaaa8a8a9c0c4f2bdfd8dbaad38eaec6b4908b4e9a586138e712325b7eeaeaa4740df4c4e3b2a620d48ea3ac80c4b8ea61ca24f13a936eaaaa4b272e3b2a73c86aa8eba274b6b15a551370b9262b5474747400198125552110c312430c0624b53aaa945143e290c312cf2287d6e59e315228f94dadd548940394eba3a500e58a3aef2701278f793bd093eb1559ee2b956f522700e7d60be98069ce009873c56b224002624b120e9413158929d44246fd91ef2701273a8e9af61e8aeaa2a2a2ac0066279554939f20312e3a9873cb58aaa91d583a03075c7539449037c5728913a9687baa96ba9d26638eb830984f61926638eb8309862752d62aa8f61632447c196543d15d51ec3a2d191a87fe508c0230c4712a718ad4323563dc69de17138071b8d5cfd1d18071b80ca0180071b89539c31d7ec3de915a262046189261d389c230c1b7a046188e274e3a693853d38eb84c49e43555292c1d240625c7438dc2624f28d56ac83848a7011b894491b149ce0e049db714caf9c23008c49dc4a9d5087dadf20cb8eb89e54e5543417011b882fcf941ce41c2bca0a73f474601c6e049c29b89423127ef0408c49c23008c49c3712a675d1d431474b687bb0,44)
def p122 : Piece := (0xc907ad606cd80000001ad600158000,0xa4928072c8a01bd7b35634f54f57617b5319c5d68ef22601a63ef245637babd4130953ea1a52324430180064c70e58a92298ba9b84bbeaf4a2d192500e567378804a387ba71ea5130dc06de54c69652588e030e1c91001870f79538a922daafa3c4dc2e49815c7b3d9ecf7248e003701bdb38bbcfa7b0afbc420e070f74c315f56a27f6e1a3a3ee1ea3dc43a8c10701868eee34a3862bbcfa7b57e8afaa922da15bf274d6d8b16127f6179229ee0387ba71d5a19aa8bc8b681724c3dc4238381c310b0f715820e131c3158763b126132720a4ca0e64e412c5e53d15e51ec3aeb300d3045625076291c44709931efc9531c37111750ec5acae0069840034c9b8946940c9116a09831834c386e258894903062985e2eb0b709b70bd0443b3dd581128bdecbc1d9eda5e5bc20804b03cc60ee264f71a0c915c4134a386e17711c2e003713082001b863264c7de3d41655d51aa087054e897916d74683dbd3c7625f582bc91104c387bb84e225cdeeaf40ec3aca9fcff5c4d28d4541075d00ff4319c4d28f1128bbd08628bea1916d03bb27bb0,42)
def p123 : Piece := (0x930cdec361b00000001ad600058000,0x2f59db847be8bdb8284ef434fa8a1de43d15bd10f39103b5c5ba7936e25c4bf1d474f061f58f7994f5a6838463c47628a7ca9a710aef45795a69306e01bc730b5aee11e861334fedc07dfbc29b5b7ad745e3bebde4c204630930fbc7310ec5f3d14fecd95f34c9e0e3097c64f0704f078c61279b714c11cd988f43091adbd445de4c9e0c26e9e0c38469e0c24f30fbc7310abeba0eecb910,13)
def p124 : Piece := (0xdb7fffdf6df80000001ad600018000,0xbcc3a85c83c6ef43aa5676e11ee74a12f7b9fb100ab6209b2a69a69807722c088e6dd425ef73f6b9d1d1d1d1d4c11cdee7ece8030940258c39b71dc8b0222967b0ea1720f1bbc421085304737b9fb5052d5f460118734bb8ee4581114a1d09708c068e274380c0034639d445f94f9bc1a7cd84bcee1272d1883d0c3c7117e53e6f069f3612f3b849cb3c8b15a2e2a2a2a282c3dab65c84210c4b7823bd0c0f4346e131cf6ad97310c51d2c1fbabe00c6cafdbd0cd41140d415b9c2b73b50b141953ab8ee7ec1329a1a628795394d4c315608a4db5452653434e72de29a9873a6da858a09c069d609de869da96570979dcfd82726ca6d6c4c130f785621ef0ac46acce8bc133319e8487bb8d9ae260987bc2043ddc61156d599d22f5eaae1ea23c415c62158260082b8c43deca127cc50773dc5b83e984af42279ac0b00811899ac8bd7b0f5565e058bd77058b8043ddf15c04e29a1ee40f04a3efff701f745ebd87a7bc0ee7b809c89da3dce13741833c2e5cd91aa6498535b7d4ab1a4dd6c5794f4762f8,44)
def p125 : Piece := (0x7fffff6df8000000121212008000,0x22c15082aaa1d9071d1d1d4841318963dce8521dd5082a90a8de3baa1156171d4a4d145c4150ec775425d543b90a412e909a38c2618d38a526a2ac3baa2a1d8a3b14483931da3a54c788b41476210c1a15bd12f498,1)
def p126 : Piece := (0x4fffff6df8000000121230408000,0x16043bdaad2515200330ef4571475291248200330ef4572aa20e94a1b9b8ef6406370e39651475268a5558aaaa12e90187a6a4e4b377e1ed54dd15bd6f8,5)
def p127 : Piece := (0x4bffff6df80000001ad632418000,0x2ccef55599deaa20eade5179a0775668902903fe118734bb92f2cf3bd20e14b57d180461cd2ef147520945f42a38463f7f4759ba380c003463c51d6b19b1dc24e58f6188976a1ffd0f4346e131f50c4f715967b50c741ee6e8971d0e03000d1b84c79ba25c11c237a19c263ea18c51d2dde0bde654f20a3b4dfefbc1d8a4457781fbabe00c69e64e46a1778d5941cf326d520ab5582f7825c29827fda757d3f78138634c98970a6ca9ff69bd4fde654e18d326d42c9a8a296e9bd34bce9a7be9bd35de843d34562380f71ba6bbd087a68ac4701ee3356613a5e4d7bc54f7a3bcd1de066e9070ae51dc6fde066e9070ae51dc6ed511540c52fd34a6d6c5794f476550ef428543b11076f2a5934bb8a48a50e84e9b9bbd03b1daf564aaaac91d0a2877545520529253e071cd2ef210eea967a421dd52c71fd1451d48a68b9ed2c9ba9b37377547b2a3dd54a225c12a7a19c263c720c753d9ed6a3fcaa967a5a862547baa9ba25c19481a38c46e131e413dd52c71fd0eb18a3a5b4aaaa7be5aaa43b12cf6a2165214d1d8eeaaaa4111526800c25786313273b5484d5941cd3a6d5290428ed6148aa76a99395e1a6309ced52aaab242887715153e45154f24c9caf0d3184e729b2aa2a14c9ca7c0c6993935087755212e1533e9ff27be9f031a64e751aaf642164d6296aaaa1324ef457b899caaa47bce522a20456e0c6e2481ccea4ab3dd51ecf75604ea59c95522a933ddc093e06308e37ce413d9d0992aa1324d413dd549debbd08456e03dc61241ccea4d57aa574151edcd54dddc329456e27947de4d418951eeaa5374337483ab728ee379e4188aa452f55234150ec45509926aaa908839315ca98e24b314543a5aa9efa7caa3de8727baa13252551eeac0caa8f619fcbb2933154d1655d50ec77543b2a13fd9219114b52a11543b1347498e8a5543bc2e69e96b9c45d1737a2e3d8bbd5c98349b37edfb0f6e694dad8af29eaa8f6,18)
def p128 : Piece := (0x3fffff6df80000001ffe36df8000,0x1ebc5bbd90be8ef7708f73a52477bb847bc51d49a28bedde49de0ab7793bd0d3b56a2c548b74d15bd3b9ee7ee77abbb40ed2faac0ffaffdde9070abf92f8230e69778a3a934128ba5f1569a2a7454aec03469b81cea3aeda6c25c97c11a63381e28eb50c7458f610ffea18c51ee2b2fff50c4a8f73744b8e92f92be0346e131e6e897052bef43384c7d4318a3a5b41d89ab2a66a17790f7bc1d8b69240abfbbcca9c39936a9055aac17bcd84b8495fafeef32a70c69936a164d4514b74de9b5ddd34f7b74de9aef421e9a2b11c07b8d9b504e97935ef153deda3bc2aef033748385728ee3788aa3506297e9a536b62bca7a3d8ed23f3bc1b666c2d3ce0e7c0706ff968eea9590,6)
def f230 := [p117,p118,p119,p120,p121,p122,p123,p124,p125,p126,p127,p128]
def rectangles230 := f230.flatMap (project 230)
def p129 : Piece := (0xd171ffe0000000042208c400000000,0x37af644140914d630620d0bda9ab43206bab43191441b9f5741bab43220d01bac545d60c5b5e0a3bd986b9c4543ecfabc434cc67877b30d331de00d331758ae0194b67a049a66a0ef2d9849a662a8b1476b835ca44d4df1a36f93a,15)
def p130 : Piece := (0xd071ffe00000000094121200000000,0x1bdc5a0f6662848a03d8012292cc543e583409002496998cf2c198699c82868f62812004829c934cc55160af1ec503509358a90605ed65c248af5e28b06abdec221ac570d40358af228b003d02e2b1740d748ae286ba671157beebdea7e4a328fdce0b8,33)
def p131 : Piece := (0xd051ffe000000004b6121200000000,0x91610ea87e48a21d50fc9017ec380291f9268a2e0bf46b825e8a122fdd424009052d4558fc91605fbae43829067114963f1458fca7a6f61ebd82b7adb40b8,10)
def p132 : Piece := (0xc041ffe000000000941ad600000000,0xa84240aa0120540561e8282b51508a12681cc55129500902aac286812681cc54a5160cc34ce40898aa812559564829c9340e62a8b179217899d73119d74ce225cbc131790b859133ac44b9792340b24160592d40246758897d3316408cc455e485421a85ec5441219d4311290617921700bd86622af24058a805486750c44a2eb4bdbce46e27e0a328fc,20)
def p133 : Piece := (0x8041ffe000000004b61ad600000000,0xb025421a8547b22209026f5508481540240a9ac4506585622090311578aa810d457bd5b2054b0b805ec540240c455e58575685ec54356c80034af95eea37c1bdb1128bac160a6d81621a0b30d74ce2216c2e20d035d33144bc434cc50cc34cc50d0034cc5d6225c1587a0a0ad45422849a073154556143409340e62a81532054cd6532681cd5142a64d02aa8a640532681cc551628e5fbae0d72912c3448ed5fbae0d7250983186893f2f7b26d3f250954430d97a8dc87c3b62216bc10ba821dba862210254fc0e6f62ab8edd42ac476eac365e9f920edd740e7110aa2eb6c,29)
def f204 := [p129,p130,p131,p132,p133]
def rectangles204 := f204.flatMap (project 204)
def p134 : Piece := (0xa2e01da000000004b600001d158000,0x5fbae057384111795ce10445b7990204fc11434f22869b79902214348f910484fc2849b049a476f204fc01a4403400bb1f201a005d8ede64088593e54e1facb65b2d73a40d3c86818f9904cb142cb0f3268115962093c8491f3a32d96cb0f3b649a0442aa73972285c8799340b910484fc2849e424d23e422b97047cc8e5c87931b268110ae5ca6f4eff9537ae7006915ced7f8691f3204593c284047fe64d0228a1279d704114b7f90923e740d71cb822e5c11f3264f04403c98ddb24d0221646ce596,44)
def p135 : Piece := (0xac3145c000000004b600000d158000,0xd706b809fa510d748c821027e00d23ac8221ac6c15fe21ac55b120d003400bb1d6c483456c218aeb624b0757953835c1aecbe94435d2320b9744358ac108435ceae08c9585eba69a647045585ea10b550cd558598d92da07cf996cb658434d7350d150d22b2ba864cbcbe886b157465b2c20b2acb00886d8b2bae8196af48948cbe886b157492d21cba21ac550ad2900a98dd0325941fa02dae0d765f25bc016717a18b2b1d65a283dcb9cb80240864958eab3b7c3d5c11eae08abacb4c8e08e470455d4afe1a95fd0cd5531bb6496d030bb12196,43)
def p136 : Piece := (0xfff1ffe00000000422000001040000,0x12b05ce9285ddf58f9bca5c85cc34cd0bbbeb1f3794b95896b1e760cc34cd700bb15d5dbcc9ad810b25bc7b57a4f9079eecd8,5)
def p137 : Piece := (0xdff1ffe00000000094000008008000,0x17eeb808dc2906711496010444a2d20cd4046e00ce20198539150525835c1ae046e1621ae71142c8a8126b10b058a8d375ce22a9db4cc6b35ef9f29f23f6f9361d8,16)
def p138 : Piece := (0xdfd1ffe000000004b6000009158000,0x257295e9d119ca5621405b6119cae56213cd84662525536c58b0b067ae0833b019c5411259cc0888cec58430466a496154d91291a74411108ce52242c19eb816480ce2a0814a42c162823391200221618d50466292ce1ce62870814eae1000a69d4f14111cc525a7f8400b23840084f33111128b4a1c430466a21d43ae60444660dbd104f0418ddb3350525b46d6219f536c18f06b8ba8018a8be1defa561d94b73106af877becac2963358c7b6c934101cc5524b54d1afc9f358be22e48b725e2ae4545a2dcae1155ca2dcebd55c8455e41a74ce1d17e6f15c2b0bcc3a2fcde485c55a44890110d621645469bac5455c880e6215758cc04e37f9d9a3dead2901d34f7a63c233154d1ef5717dea8234279e5cc823310aa2eae8192c6ff85e885c8901d0463c233503a0fd10a6885c2c7e88cd492fe64d02273143b3158c9e5c1eecd8234ea8015151115eceba6623315c9fec3ae5ca0997b18f2e2330d338aea885ce5f5de0561d999f544457b3a844a77da5ad2154cc2cb31e1023fb32681cc551bc9096d9cc41ababe5cc5d60a5e47d5f315ecea2e1d2b0ec12ccb72e5db795cf326de155f315ecc9abdd0cb46589631edb24d44662a887439a670843ae63982015f21279d7b22be63a88157cd4972bedcd5738479b715f21988433354447ceabc9a0adbdae079d7aaf96def3af55f319355d40df15102fe440b95ffc88564583278400843151115c017f21af5757c8831e431754c793c5cc7b5eaeaf9106376c935cc552ce811496730bd1b58d7a,41)
def p139 : Piece := (0x7ff1ffe00000000db700003fff8000,0x25cd68534439b05c39401aeade0d74db4006b5bc11da6c1cc4a4ae572bb0e644358c8b0e64aec31d9162325828b4f18eea722e96d2d116750c72e5cec14fc012691d82e6391424d824d360817c34d850dab6c81888585c2e170b9feb10b85a19ad892c18e84f10cd4e4da214118bd839885317b0b17b678bd82eea1cc4a1515156a553fd6225454c76c464b6a1f29e31d9590f26d5dcc5a2a4ac2ba7facd89350c44a31f26dcce70e73148849ac54f89f940e5bf6b2b8b986b17300358e8e63abc05e1ae91dacc81cd0b9cc50e889c5fb585b2ccb36b1aa9f4ad7b5e0d2d7834dacd8a5ac15c05fab3402fd59a6d66c4ac2b8036b362b685d9350e7110aa49759591e5cc2c44d4afdea2c0ba1ba96d89fedbcb996bda753688b33fdb79c9ea5ae1c99c99ce1c198aac83b27fb6f320545b5889339c3adfb4ea6d2a6580bf6f393d4b5ccb5e732d78358ab2005fb79902a2da66e63875bf5af52db0b017cf7f97545b176136e5805f58e69e09eff2ea8b2b23d78b2307c2ce1ce5b7f2d91b3ff1fbfc80d00ed74ce22164b86fecb985d810cbd0,23)
def f202 := [p134,p135,p136,p137,p138,p139]
def rectangles202 := f202.flatMap (project 202)
def p140 : Piece := (0xdb7ffffc0000000000121209048000,0x7b2e6c42408a93389bddfa2828074a5ef16c8110ce3152280751515ee7153b14a49a8ba245b82a8e7c757bc5aa4815754ec51d49a8aa48d12bb1b6d2044338c51bf48bad9bcd5a452f22db58007ab7171422e7d9c75d055c005687546a03a6a8aca01d35671516df15c3b17c8aea592f043f37913b47b9c1a7cd8,18)
def p141 : Piece := (0xcb7ffffc0000000000121205108000,0x6fdb9b103a08a3ad634f42f7a2c11515b7eea1103a8c568e7c757b580e81cf8ea314b6ba48aaaa905cd008a89d4b5a7b55208a95eeaa40118a92dbf6ab50939f2d7baa008caa82aea9d92d1475ae9552046da680f6004918ace9e9bf6db450355ef34f1ab64f1aa324539f355ed64f1aa45b38a5f4d82f75e03d915024d62a53d0bdaeb049158deea0a0454917052f6b044022a48b6ab8823e087a79a3dce1370b8,34)
def p142 : Piece := (0xc17ffffc000000000008c401150000,0x73543bd55559f4232d60ccc257baacfb73d192f5401195567d51a21d25f5d3316a82bb41ecf7a805ec3d804818a9061ef5009eeb1e15ef6a45704f715c18e7db9e8af228b6a7bd018b5ec0b9b9c422a4ce3061bf0ef2d984422a39f5788873545751b2699ace421e47d15cadf93a,13)
def p143 : Piece := (0xc07ffffc000000000012121c008000,0x8b1541201d486668e7c75540e7c75293452a80cc901a8ccaa07a6a90b22c0661582d54833968285521833c87cab7b056f554be12f58d840eeaa43b01379d0a2a520ed408a73e3a1199540e7c7526b2a8760a755e8a515268a550ec5906a216456081de61a813e22cccc1154004f8c9acaa1d829d14b5cc5d076205a845356a2eda66552c2849259ac8deaa156d476b4f3be8a948b6a2d52c2076a081ab312925867abc7b2e68ad0f956f43baadb47384ddbe0b8,20)
def p144 : Piece := (0xc05ffffc000000000008c40d010000,0xe6cf3f3dd5736539f85516dae7a3797b9e6ad5705b4d40eb5d16cad93ccaada6caca5d573f01ec21e9b58f7a00651b9e8a0c65a9ee4019454688706323ad7458f7b4b3ca9039c9eeab8b3950abe2a9a2db395f54d9d356ab9ee59e548196f91bd9ec7bd64b9df0569e7525e4d73d8f6e5492f94d4115492f8b5ecada6f28f755b68377b58,5)
def p145 : Piece := (0xc04ffffc0000000000121210148000,0x2c4811614137c8a77f5890bc826f3a949a39f1d62fe4d145ec485857a6ad459009ed404f8dec7fea2c8b55485cc34cc592f2cc35ce42af5520ce5ae82af62a969486a559d3566a49655bd82b7aaadb41370b84bc,3)
def p146 : Piece := (0xc04bfffc000000000008c414110000,0x165cab654e7e914572cec2f3f4855fd05516b2becd49b3a6ad57b373d1bdb5cf356abc9552d0e8228eb492d2d422b592d55a37bcea5ae8b59aa5f61729a85524be53d95b4dd56da24e958,2)
def p147 : Piece := (0xc049fffc00000000001ad608118000,0x769b1d8b306acd41440e9ab38894df15c9b0978bc3daea03504535062a3585677f0ed613143d896ce879aa2a12f2e1106a8c504559e6a885810fcd518a50e8398855d65f297b2b222a049ac54b9b233d42294bdaa160045454935cf7e8986f5591103a8898a49adcd54e85092216043f4918a3a37b22ac50e822aac50eaf72350885943d18a50508aab3d1500221655d51aa29d8a10e3a935cc51d9ee220903114185e0ec2c3de6f06225d637a7b0ea0252f63b104443b00889490306178bad9bc110ecf79bc1128b9783b3de6f044bc8b6b5447d9bd55b1d8,25)
def p148 : Piece := (0x8049fffc00000000001ad61d158000,0x340ec47b0848189bf68206a0decf6106a09ec12fed418c9a0b7e8ecf61150f49107b0287a489d1bf0453ed508f3abd881a82e79aa200d508f89d49a0442ab617590c8acd6092e6ae864550f499c5758dfb4b0d4114d59def4921f9aa38b6c660d59c41aac43f356718a920c573d053f14d59aab21914e7cd59af7bd2406a8dcd55a8229a95014fc535473b0001f6a8dcd5421f9aa2864566bc8b695410f432a8f61d3487e3a8ea1187e3a8c56ba04f610d0f6b13ae4e8a3a0adc9d1475a2d73d18a0c3f4793a28eb5d02b0ec174dae24f33153cce22157d34d003f110a3b17400fc442afa6a028a7e22e62d745c09f1cc43b1157e29e662157d74da2b93c1d8a1fa48ded9a92ff14d5b43f3549a8ace8db9fb35243daa1aad1b7f152d740d8ca4d8ad5cd03b11a0a7e2b0ff268252cc801f6a9b0f601f8dec6fea1ce41d88cc55520165ae998acaaeb6f5dfda14aa90692926c3d873094897fd0399ef6aad009b8c549a83236aad004f8a93548b8ec40b329bae998a4f60aca6a6f7e8ec4b0ab846526a6fddfcaaf20a01f89d4a48de576d15420abf191d3549ae9365cd3dd56d541a1e8c8e96a1e8cb93a28ea4d4dfb42ab1d43f465c9d1475246f6d50f6a332f7b694df936fe29bde74d526ba07310aa2eb556c,27)
def p149 : Piece := (0x5b7ffffc00000000001ffe3fff8000,0x25cd4ad1605c20a80fe7dd55624286998b26b3c3adc157aa1d8a47f62291eff5d055ec552c3b14833889492d060cf21f578ab7b056f43baa6f09b85c25ec5d803fc814466f5ae711743ee89592041f76711743eeaa584485222b3ace2a49615a1f2adeaa89bb7c172ccef5516fcfbb42f76cd15fd9d07dc56151f7662a9a584de54d85e681d951ed7c07ea661bf12f1f7681888acdfa3b2a3d8986616ff40dcd3de803fea6fd5564fb8ea42df92f1f71d16fc978fb8ea4d740e7110aa2eb551ec76ac8f5e2c0fe7dce1fda4088acf4d59c545867abc558ade869f364ef0afcfb9d7f61362bca2f343afd45cfba213ee70fbd86fd734562e14d4df7f0eca84c3dc40ffac6f6d20afdaa4ab3615fb549ae81ce221545d63d8ed23f3bc1b666c2d3ce0e7c0706ff968eeaa51f26f556df236b2e6c08d0,2)
def f198 := [p140,p141,p142,p143,p144,p145,p146,p147,p148,p149]
def rectangles198 := f198.flatMap (project 198)
def p150 : Piece := (0xdb7fff1c00000000001ad600000260,0x291cc0eb38a887546a03a6a8aca01d3567151634e0cea5eb1b550ee40ab716b0f6fd5220d5736598a11474d59c455250606fdb9a281d0451d66282d9faab58787725d608acd56b0f6fd945603a6ab9b25c2280228e9ab388aa497587755b5844e8aff3869f170422dcd8b3215e178ec5983566a0a2074d59c44a1a706737da5e2f0f63b10b984228e839ac2c44b8451d3507388855d406a08a6a0c76edbd1878ec2c130f798a1147414bcb3c11474d41ce221545d63d8ed59021ced555555290ae6208a0e6255ac3dbf644858880e9a8373551042280228e9a839c442a92830bcaa94892c0161eb9aac80229a839c45bf64484c5640114b3c21d7b7778e9a946855ee7110aa49758f63baa5646d65cd810,34)
def p151 : Piece := (0x9b7fff1c0000000000121200000070,0x25763448aa91b4b33a40a2100451d67110aa48dfb695b922429082f6eef1d352bdce2215492eb0eeaa46d6113b47b9c34f8b8,3)
def p152 : Piece := (0x8b7fff1c00000000001212000000d0,0x11b0ee40ab716b0f6fd5143a598a11474d59c45525066670a0741147598a0b67eaad61e1dc975822b355ac3dbf651580e9aae6c9708a008a3a6ace22a925d61dc8aaaada599d5428840114759c442a9237eda55521480229ab388b7ed54852105eddde3a6a57b9c442a925d61dd548d825fa3dce1370b8,14)
def p153 : Piece := (0x817fff1c000000000008c400000210,0xe6a9cc50588454455178b504535454cfabc4229aa22a8b9eea8d5ea9f62edbb6f461e,3)
def p154 : Piece := (0x807fff1c00000000001ad600000a50,0x5873148e60759c545a39835671da7c56500e9ab38a8b554671371a706737da5eb3a2439d3a3beae505103a6ace2250d38339bed2f43718f0aa85408a6a0c45536edbd187aa3b731616225c228e9a839c442aea03504535063b76de8c3c76255458211474d41cc1a80e9a9bed2f2b98a1147414bc011474d41ce221545d63d8eea9590,15)
def p155 : Piece := (0x803fff1c00000000001ad600000af0,0x58d805f99c281d0451d66282d9faab58787725d608acd56b0f6fd93d7e4b84500451d3567115492eb0eeab9c26e171438503a08a3acc583016cfd55ac3c9afda49df93bfe4b04500451d3567115492eb552870a92f3a08a3acc583016cfd55ac3c9afda49df93bfe4b04500451d3567115492eb1eea953f27642bb49fbf224a1c7b1042280228e9a839c442a92833696674815ffe7b0882280228e9a839c442a92da522507f3dc80229a839c45bf6448f7247781d3506e69ee40114021d7b7778e9a946855ee7110aa49758f63b91b4aaa4a1d5492f3a08a3a0e7115494186fd55b4aaa5552c6781d3506e6d5482114196e3a6a0e7115492eb49dda4fdf91250e54492f6d78451d350738885525066d2cce902bffd50e1bf15e11474d41ce2215496d291283fab2c778453507388b7ec8923bd59004500875ed96edde3a6a51a157b9c442a925d63d8eea9590,36)
def p156 : Piece := (0x5b7fff1c00000000001ffe00007ff8,0x97352b45817082ad3a9b5cc8aca01d356715161dd54671371a706737da5ec5d8b3a761b936a6748731c395cc508a3a0a5e59e08a3a6a0e7110aa2eb1ec77221b936a67487322dcf100451d3567110aa2eb1370b93bda761b936a6748731c3956e7e23f0be11474d41ce221545d63d8eea9591ebc5c886eda499d22429082f6eef1d352bdce2215492eb1a7c5c9ded3b0ddb4933a449c395936bc22967843af6c7ff778e9a946855ee7110aa49758f63b48fcef06d99b0b4f3a4bf24f91f8eeaa45f21f547df236b2e6c08d0,9)
def f197 := [p150,p151,p152,p153,p154,p155,p156]
def rectangles197 := f197.flatMap (project 197)
def p157 : Piece := (0xd860000361b0000fff000036df8000,0x2573513c22c2a3ee388e82bc9e8cd2378502bcc85256cd2ab13e6c3c8ea7bf689e2591dd82a78028f8289e8019a9e00a3e03dba61995a7342928459d2a11636b3a86279b35d3a6a6a56c7766d4d2591d09715ba4bdfd4c99f013f2e459ab64a95db2b7eea992210c04ecae2ad022575349647413f2e459ab64a95db2b7eea99223425c56e920e774c532764f08fb2b8ab4089a9a90c76eba0b8fc1c0284ace521559c0cf82e137ace027aaddb8cd1e39720b8019ff7428248c03d1f29098fce5ff1841e0b8fc01c4a909260c1f18c3877c0c881df01347c655ba0b8c1e03893212674adcc0f59ca770ace1347dc8f33f7548525499a2ad004f466854f05251edd30c852571d0a9e27a9412b4e685254823e04e89e2adcfc37c1388f842189e11f0271183e4a7d6c0e7e81101d63690,28)
def p158 : Piece := (0xc35000030d68000fff000036df0000,0xcae4591d056e8b1edea64dd8777eea993bef2a7312f7e784b9f1c0254ab711fe5c030f8971efbaa64d4de1fb95766956872aecd63a862f769bc9647607aa786696f13d4a2de321494c74aacc4f12d17b2b75c55655baeb3a47cc7425c56e920e774c53278efc72b745847f9714fc77dd5327623e8ae93e1fa9bf6fe13df82cb84994ab1e0237889d9717fc4dd7a7187efda0f3295c0af5261ff7e9cbff288191bdedfefdccf33f765cf7eddfa5387bfd1f19f7ee9e33f754852549ca7aae6c85722ee39cd90ae807d954ab46c,8)
def p159 : Piece := (0xfff000036df8000fff000036de0000,0x195d13d71d349e59d5ee89eb8e54781f6cd4f2ce90f01f4ad4ff61cd990a97bc8e827e5c8b356c952bb656fdd5325d38aa1643d13c43ce415b8019ff754cb800255b800482ed95bf75cee98a6488b3a542216e6ceecd23e03e4591d86fb2f2bbdefa75910bdc54cb10bdc865d74d4d4d39b3af5970b63bb36eb82a789ea504ad39a149423415e4f46691bc2815e642929ca7847de9c12e2b749073ba629933e04b916207e4a95db2b7eea993650c4f35eb2e1771ca7fb2c753ccae65c4f42ca8439b207d3463f25d2db8ef300f65e8b021cc4f17bfb3aa6fbd23b0beced10bf3b36ce97be15f653c5ee89e027b03c0642aa78b789e8051f05d8574ccad39a1495e49655e6cec2bf4037f0e095baebc4f84994a03789f17ff71c13fbcfdcc1e3a618499575efaf1264248cfaf0a40f8e1c2fcfc4de1c4a9092e0fc4c61d03e60fdc79997014eedfd09f1347d69c67eea90a4a930b4f0bde55a2c59cae89e547dc711de07b2c15ba2c09714c9bb0eefdd53241399775c5522e382a7815e6466db7038f51f190a9ee9e321495e9de7d2025c0012a55b803eecb8061f121761ddfbae774c5326c02732ec42e45c711db0aecd2a65d890add7155804e65d885c8558ea18a7f4591d1fbb7974e2a65f9d825c013e13f762c0970004fdde27cb80bb656dd8777eea99327d23cb1d2a73e646c47ccb7323623e65b9f3b4863b12f09f8bf77d41e4310b9e683d373769e29f6cdb3abdc47d75d15ce9c,41)
def f170 := [p157,p158,p159]
def rectangles170 := f170.flatMap (project 170)
def rectangles := rectangles255 ++ rectangles254 ++ rectangles252 ++ rectangles250 ++ rectangles238 ++ rectangles237 ++ rectangles236 ++ rectangles234 ++ rectangles233 ++ rectangles230 ++ rectangles204 ++ rectangles202 ++ rectangles198 ++ rectangles197 ++ rectangles170
end Octagon.Color

namespace Octagon.Color.Box
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case255 : cover 255 0x22c7ea0722d163f744ea2f87401ae806cfd48fcf09629e76e0be15e50e477adb45bc5717fbcc0f0027ce42e214d0e6c5925cd038364ef6bea1f7cff47e05fcdfe9eb2e13e037aef173f79c96ca747fb9df9e30a1c08ec2e946737df31c68798b74fc1be4fbf2a52443bf360b0dffdb9f92d94e0ed71bee4f1ce0fcb2506f7dfef7df1e59f16e15ffd02ff6f1ca4c3db681ff360bffae8fcaecdbf9fe1ebc73e18c1bb5beeb6ac71fd089591ebc59183e2d81b666c2d2ce1cee5a7df3e78fbe46d2a63ee24f9c455175acb9b02341548747f47733f3cf3370cfc65e31f92e91ea6ed0ecfecee34799fccde6df3679afd59eabf557bf73ef3e736735f3571dbcebf33d31d2fdb7db5db1c74f39f9cbcf3e78f1ef8f3c77e f255 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case254 : cover 254 0xb1621cd94a7afb52e8ad49ade6f8ee7efcc0f0003654401559b000013413f1fa8b2a100012044d7af16b606d99b0b4b3873b96c81054e7428b005887364adac589439b6d92ce25f5bcdf15c3b03c0054401559b0012497348bf5e2d6c0db336169670e772d90e44682a0025cad1605c29c93566bd178b356683f0a758d729ca7c953968b35362bd0d1da05384c968b35375bd1c1c2fde9ce59a4b6fc953dc5a998f37769dd6383926acd7a96ab367384259b2467a1a39d6683f4a2b2de9c449f8c58e42cdba2de6c176b0dc632cdb1a29cb36496f376b7f3fc1a74f79563b53fa2d33162bc8f5e6d01ec3e1ffc075576d65cd8d0474e1fa9d7dd7bd9369f9ce95d78e1bfc67e4a51ed3ba158f5499ba12b521d1fd1dccfcf3ccdd25d23d4dda1d9fd9dc6df3679afd59eabf557bf73ef3e736735f3572c7cede75f99e98e97edbedaed8e3a79cfce5e f254 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case252 : cover 252 0xd8360ddb32e86cc5b95abad33b9de1974667694b575e277864ef0c9dadf4ed2bc2d5d0d92449901ad35eb83687d99a77f4fb35d6038659ed19343e7ae6aea4fac6ed99343e7ac6ecd5d495a141c0730c320e25039862df0389426ea4f80701cc326ae8544f8dd9aba0712a4ad1952335eb83e9dfc0793ececbecef9ee2e7615b4b58b1f16c9df3dc58f93b0ada335b62360ad1b06cb3148d9246cb33f386c937415b5a56a765f46c1b2cc9d8546bde3e4ec286c93b4b4654cb897436dff42df5d9935b5343e7ac1774a6687c9d782ee948b35eb11343e2d9226bd622687c5b240b302c26838336687c0702a687c5b01c0a1fd78e4d4d2d9eb9ada53d76696cf58fb4a5ebae8f740e054912652392edff00f0d81b556363d2ac6c7a05fac6c7aeba9b09b8e5993b19a4b46cc72cc9d8506d558385f557eb0702a4ad299df3d1b31c9d85497a4d8932976b75b1b06ed998bad8d9244dd195a0db35d60477ac6ed982b15dd4d2d2df4d2d199226e82a688c1f113fd64b811c6346c1bb24ce89ba1b06ecd1186744dd190a92f49b8b0eff956e0f9b4a46c93743659889f1b24dd1953d743688f4d0f8ab1b1eb1c9aba933411d343e7aecc9aba53343e4d0f86754c97a273aea6fac9702a6937d60f93b25b3b0da0e26d68cd6e6936460f83606d4af58d8f44e26eccca55cd0f86764bd26eb62b4a33b25e936365996e0d926e836cd0f9eb9aba93343e19d92f49b273aead099d86d071373b0da0e26d573b7a15cede81c01e9dbd139d7568499521495b4abca15d6c6cf3a36638dbc3629dabaade2316c1b31cade2306c53b42423b39dd193b9de18153b4a9de198bd3b4a5a53b5e2773bc306c539b13c8c1b14ced2b684dd0513dbbb4366683f42d0ebb3534462d8a66bd6204a9500e03986290a071284a9f00e6180e6180e62f03895e04a99ada5a0a08e31b77686e6d07ef9b34abdf366b684dd038fb41cafbeb070cc9f9aa09071f6fe763966038666b684dd0524725dcdb7fc03c3659964f1b24ed7cd6de1f06c53943662dc8d98e598ab80df593b27b3bafa365993b32a7163e4eccfcd1b2cc43a3649baca9d9953b4b4152e25dbfe85b359b7173594abeb07c5b2764f55ecd0f8b60386736fcd9dbedf9a153b33f9d3b32a7684dd4eebecd0f93b33b594ab5a0a4bb7fc2b15cd118b67ac5735b4b4a4284e6dade230c6ad83604dadd6d48d8271786c1215b4b46548d83771c9a231499d12a6688c9a48e9a230ce8932a42b6b295655c360d90b58de362af29c04dc726b36a556f4d65138ab231f6ad82b1b1578e0aeb69535b594ab937535b4a736dd491b14ed5d4d6d652ae696cf5cd6d29cda366398b1b14ed0d98e4d6d652acc938b426ea687c5b18dff9d35b574a73688f19d01ac4f1f16c1b148d98e4d0f86754ed65138ab48e09b3b57a0e66d9daac48399b676ab07336ced575b0732a770b41cca271684dd190a4a929b7a1580005d2915f5dadfcd90e8fe8ee67e79e66e92e91ea6e7ee7de7ce6ce6be6ae58f9dbcebf33d31d2fc f252 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case250 : cover 250 0x66769d45cad29f61c84718ddb1614468e3d4385fe43d34f3f116406b4d00e5f3d9ed7abdd0dcc750c08e31bb608dd9a09da758ea18035a680722c6ee39666bf4d1183e2d89dc27cbbc8b09b774360bb5f9d9a23177bac27a62f0a4a67b1618bc5ff3407c137cefd3eed656fada1371c17fdd13db4eeb02e8f92b3262f52149527698ea189e59dd9abdce3cb3455e0bff7bfb6cbba78d65bd7bac92e4e91c21885f92fa6b7da5bfdaf7d3e07f057c13b8ff6353bbdecaf176216cf5ebad7d602dd7ace8376bd2efacd04fd2d459aed384fbf696f5e8b20addcaba61dcf92fa974d65bfdac742bee9d4b58e9183e2d997c11c6376c13e4eee87cadf6a5d2ddac165f44fa5609f05fb3d35f58eb05daf33de9e69b97d74a7ac27bef426e396bc635c7b1c5ce5a137569dd64acce9d52149527698ed9d4313cd9a016757b9d3813b5eb3f3cf33749748f68767f6771b7cd9e6bf7ee7de7ce6ce6be6aedbedaed8e3a79cfce5e f250 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case238 : cover 238 0x14d4d17ed1e54ee715c1724c458fdd03f5168b1fba14458fdd0948619f1a000148fdce6f82e4980e6c8056f6d0d61594b8db1751c03000ca3f1d8000a4b69ed12be000000563d52644eda151122cb9b005521d1fd1dccfcf3ccdd25d23d4dda1d9fd9dcfdcfbcf9cd9cd7cd5d33d31d2fdb7db5db1c f238 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case237 : cover 237 0x22d163f50387ea0722c7ee890fd40edcece22ae3f50387ea0722c7ee890537d45cb74968a2c7ea0722c7ee845cb76725d163f7456f282bc6a3f49d000d0bb4ca3f7382e69f005900052255b5ab773c8f00000291ef556f2a4e80002d1515d846890e6c5902a90e8fe8ee67e79e66e19f8cbc63f25d23d4dc68f33f99bdfb9f79f39b39af9aba67a63a5f8f3e78f1ef8f3c77e f237 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case236 : cover 236 0x2572b2a000005444d62c36ccd85a79c20a87c5b36b36000000059145a572b2a00b3600029499ba12b521d1fd1dccfccdcfdcfbcf9cd9cd7cd5d33d31d2fc f236 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case234 : cover 234 0xb08dacd86580680065802198f5499124b00012b5352bf7a8b02e723758face81bbb59f58ddc72abb65167feb3eb1bb8e5576cffd64a843ff79a5a875ffbcd2da5b8b1ce7fef3228b42dcbff79a5b8befa2296e2c73bcd2dc58e73ff799662b911ebd3ce81ce902f3a296b9f3e7d7ebc58e748149ac5ffbca92cc553a2c276da5aa5b63d6376cc80edac62c7ce5bb1542e221cf2d90a68b31bcf5e2c7ce5b21416b1b1a2cc6f3d78b1f396c85364a12b400a2cffc7eff2b86fecb985d810cbd054cfcf3ccdd25d23d4dda1d9fd9dcfdcfbcf9cd9cd7cd5db7db5db1c f234 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case233 : cover 233 0xc8902a67e79e66e19f8cbc63f25d23d4dc68f33f99bdfb9f79f39b39af9ab8f3e78f1ef8f3c77e f233 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case230 : cover 230 0xfd0090e400159000115d4b23e4f10c25cd4ad1605c18b001dab2036b2e6c08d05521d1fd1dda1d9fd9dd33d31d2fdb7db5db1c f230 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case204 : cover 204 0x95d4d45f8d000736586cbd27e88edd627e64d3f326b0d96911dba9f993586c876eba4563f326d3f4986e72d753f326b0d94998ed5f53f2f7b26b0dbce930d15492e3b62b8ed832f6536bcade56da24e806854448b2e6c12e6a568b02eb1645beb5d7cbf75c1ae12b50617966c0b7e5ea3721f75f4442d79617505d7da8622b02b259f0e6f6099663d7da8b7e5e967e4ebed740e7110aa2eb2b23d78b2307c5b036ccd85a79d236b2e6c08d05521d1fd1dccfcf3ccdd25d23d4dcfdcfbcf9cd9cd7cd5d33d31d2fc f204 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case202 : cover 202 0x121969e218054cfcf3ccdd25d23d4dcfdcfbcf9cd9cd7cd5c f202 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case198 : cover 198 0x1fa3f51715c860000000683d8ed59165cd81005521d1fd1dd33d31d2fc f198 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case197 : cover 197 0xfd000dacb9b023401548747f4770cfc65e31f99e98e97e1ef8f3c77e f197 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma case170 : cover 170 0x4ed7acfcf3ccdda1d9fd9dcd9cd7cd5db7db5db1c f170 = true := by decide +kernel
def Known (f : Nat) :=
  f = 255 ∨ f = 254 ∨ f = 252 ∨ f = 250 ∨ f = 238 ∨ f = 237 ∨ f = 236 ∨ f = 234 ∨ f = 233 ∨ f = 230 ∨ f = 204 ∨ f = 202 ∨ f = 198 ∨ f = 197 ∨ f = 170
lemma found {a f : Nat} (v : Valid (surface f) (group f) a)
    (p : Known f) (nz : a ≠ 0) : ∃ q ∈ rectangles, Sample a (surface f) q := by
  rcases p with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case255
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl m))))))))))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case254
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr m))))))))))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case252
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr m)))))))))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case250
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr m))))))))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case238
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr m)))))))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case237
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr m))))))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case236
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr m)))))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case234
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr m))))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case233
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inl (.inr m)))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case230
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inl (.inr m))))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case204
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inl (.inr m)))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case202
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inl (.inr m))))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case198
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inl (.inr m)))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case197
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inl (.inr m))
  · obtain ⟨q,m,u⟩ := completeCase v (by decide +kernel) nz case170
    refine ⟨q,?_,u⟩
    simp only [rectangles,List.mem_append]
    exact (.inr m)
end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows Classical

variable {α : Type} [Fintype α]
noncomputable def collect (P : α → Prop) (n : α → Nat) :=
  (Finset.univ.toList).foldr (fun x z => if P x then bit (n x) ||| z else z) 0

lemma hits {P : α → Prop} {n : α → Nat} {i : Nat} :
    Hit (collect P n) i ↔ ∃ x, P x ∧ n x = i := by
  have aux (l : List α) :
      Hit (l.foldr (fun x z => if P x then bit (n x) ||| z else z) 0) i ↔
      ∃ x ∈ l, P x ∧ n x = i := by
    induction l with
    | nil => simp [Hit]
    | cons x l ih =>
      unfold Hit at *
      simp only [bit,Nat.shiftLeft_eq',Nat.one_shiftLeft] at ih
      by_cases h : P x <;>
        simp [h,Nat.testBit_or,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,ih,or_and_right,
          exists_or]
  simpa [collect] using aux Finset.univ.toList

def addr (s : Bool) (x : T) : Nat := x.val + if s then 0 else 60
def hubId (s : Bool) (i : J) : Nat := i.val + if s then 0 else 4
def Occupied (D : Choice) (s : Bool) (i : J) := ∃ n, D s n ∧ hub n = i
noncomputable def labels (D : Choice) :=
  collect (fun z : Bool × J => Occupied D z.1 z.2) (fun z => hubId z.1 z.2)
noncomputable def total (D : Choice) :=
  collect (fun z : Bool × T => D z.1 z.2) (fun z => addr z.1 z.2)

variable {D : Choice} {s : Bool} {n : T} {i : J}
lemma addr_inj {t : Bool} {m : T} (h : addr s n = addr t m) : s = t ∧ n = m := by
  cases s <;> cases t <;> simp [addr] at h ⊢ <;> first | exact Fin.ext h | omega
lemma id_inj {t : Bool} {j : J} (h : hubId s i = hubId t j) : s = t ∧ i = j := by
  cases s <;> cases t <;> simp [hubId] at h ⊢ <;> first | exact Fin.ext h | omega
lemma address {x : Nat} (h : x < 120) : ∃ t n, x = addr t n := by
  by_cases k : x < 60
  · exact ⟨true,⟨x,k⟩,by simp [addr]⟩
  exact ⟨false,⟨x-60,by omega⟩,by simp [addr];omega⟩

lemma spot : Hit (total D) (addr s n) ↔ D s n := by
  rw [total,hits]
  constructor
  · rintro ⟨⟨t,m⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := addr_inj (t:=t) (m:=m) e.symm
    exact h
  exact fun h => ⟨(s,n),h,rfl⟩
lemma has : Hit (labels D) (hubId s i) ↔ Occupied D s i := by
  rw [labels,hits]
  constructor
  · rintro ⟨⟨t,j⟩,h,e⟩
    obtain ⟨rfl,rfl⟩ := id_inj (t:=t) (j:=j) e.symm
    exact h
  exact fun h => ⟨(s,i),h,rfl⟩

lemma small : labels D < 256 := by
  suffices labels D ≤ 255 by omega
  apply Nat.le_of_testBit
  intro i h
  obtain ⟨⟨t,k⟩,_,rfl⟩ := hits.mp (show Hit (labels D) i from h)
  exact (by decide +kernel : ∀ s j, (255:Nat).testBit (hubId s j) = true) t k

lemma slotOf (g : Rot) (p : Fin 6) (s : Bool) (n : T) :
    source g p (addr s n) = addr (s ^^ flip g) (moved g p s n) := by
  have k : Nat.ble (addr s n) 59 = s := by
    apply Bool.eq_iff_iff.mpr
    rw [Nat.ble_eq]
    have := n.isLt
    cases s <;> simp [addr]
    omega
  have e : (⟨addr s n%60,by omega⟩ : T) = n := by
    apply Fin.ext
    cases s <;> simp [addr,Nat.mod_eq_of_lt n.isLt]
  simp only [source,k,e]
  rfl

lemma bad_addr : ∀ s n m, Hit (bads (addr s n)) (addr (!s) m) ↔
    (bad n).testBit m.val = true := by
  intro s n m
  have e := Nat.mod_eq_of_lt n.isLt
  cases s
  · simp [Hit,bads,addr,e]
  have lt : n.val < 60 := n.isLt
  simp [Hit,bads,addr,e,Nat.testBit_shiftLeft,show ¬60≤n.val by omega]

lemma bad_same : ∀ s n m, ¬Hit (bads (addr s n)) (addr s m) := by
  intro s n m
  cases s
  · have le : bad n < 2^60 := Nat.mod_lt _ (by decide)
    have h : bad n < 2^(m.val+60) := le.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Hit,bads,addr,Nat.mod_eq_of_lt n.isLt,Nat.testBit_lt_two_pow h]
  simp [Hit,bads,addr,Nat.testBit_shiftLeft,show ¬60≤n.val by omega,show ¬60≤ m.val by omega]
end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows Classical

def next (g : Rot) (f : Nat) :=
  let v := fun s i => f.testBit (hubId (s ^^ flip g) (move g s i))
  (if v true 0 then 1 else 0) +
  (if v true 1 then 2 else 0) +
  (if v true 2 then 4 else 0) +
  (if v true 3 then 8 else 0) +
  (if v false 0 then 16 else 0) +
  (if v false 1 then 32 else 0) +
  (if v false 2 then 64 else 0) +
  (if v false 3 then 128 else 0)
def best (f : Nat) : Rot := ⟨(0x302030111122308000400040404440b1515555111111518890e050b0005050a66622262266222288d8a090fb46a240b8d6a166b111111188d8e8e0bbd6a06097333733773737339893a333f43344339c98e595bb11a7319898ee95fb93f533ac97a222b7272222ac98aa92fcf4a242bcddac97bbb1a7118898a898bb9baa90 >>> (4*f))%16,by omega⟩
def Rich (f : Nat) := ∀ s, ∃ i j, i ≠ j ∧ Hit f (hubId s i) ∧ Hit f (hubId s j)
set_option maxHeartbeats 6000000 in
lemma classified : ∀ F : Fin 256, Rich F.val → next (best F.val) F.val ≤ F.val →
    Known F.val := by
  unfold Rich Known Hit
  decide +kernel
set_option maxHeartbeats 6000000 in
lemma fixed : ∀ (F : Fin 256) (g : Rot), Hit (group F.val) g.val → next g F.val = F.val := by
  unfold Hit
  decide +kernel

lemma pSlots {D : Choice} {g : Rot} {p : Fin 6} {s : Bool} {i : J} :
    Occupied (pull D g p) s i ↔ Occupied D (s ^^ flip g) (move g s i) := by
  constructor
  · rintro ⟨n,h,rfl⟩
    exact ⟨_,h,movedHub g p s n⟩
  rintro ⟨m,h,e⟩
  obtain ⟨n,rfl⟩ := (moved_bij g p s).surjective m
  rw [movedHub] at e
  have inv : ∀ g s x y, move g s x = move g s y → x = y := by decide +kernel
  exact ⟨n,h,inv _ _ _ _ e⟩

lemma spins (D : Choice) (g : Rot) (p : Fin 6) :
    labels (pull D g p) = next g (labels D) := by
  have lemmaBits (v : Bool → J → Bool) : let b : Nat :=
      (if v true 0 then 1 else 0) +
      (if v true 1 then 2 else 0) +
      (if v true 2 then 4 else 0) +
      (if v true 3 then 8 else 0) +
      (if v false 0 then 16 else 0) +
      (if v false 1 then 32 else 0) +
      (if v false 2 then 64 else 0) +
      (if v false 3 then 128 else 0)
      b < 256 ∧ ∀ s i, b.testBit (hubId s i) = v s i := by
    have bv : ∀ a b c d e f g h : Bool, let y : Nat :=
      (if a then 1 else 0) +
      (if b then 2 else 0) +
      (if c then 4 else 0) +
      (if d then 8 else 0) +
      (if e then 16 else 0) +
      (if f then 32 else 0) +
      (if g then 64 else 0) +
      (if h then 128 else 0)
      y < 256 ∧ y.testBit 0 = a ∧ y.testBit 1 = b ∧ y.testBit 2 = c ∧ y.testBit 3 = d ∧ y.testBit 4 = e ∧ y.testBit 5 = f ∧ y.testBit 6 = g ∧ y.testBit 7 = h := by decide +kernel
    obtain ⟨lt,a,b,c,d,e,f,g,h⟩ := bv (v true 0) (v true 1) (v true 2) (v true 3)
      (v false 0) (v false 1) (v false 2) (v false 3)
    refine ⟨lt,fun s i => ?_⟩
    have k := (by decide : ∀ i : J, i=0 ∨ i=1 ∨ i=2 ∨ i=3) i
    cases s <;> rcases k with rfl|rfl|rfl|rfl
    · exact e
    · exact f
    · exact g
    · exact h
    · exact a
    · exact b
    · exact c
    exact d
  have b := lemmaBits (fun s i => (labels D).testBit (hubId (s ^^ flip g) (move g s i)))
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases lt : t < 8
  · obtain ⟨s,i,rfl⟩ : ∃ s i, t = hubId s i := by
      by_cases k : t < 4
      · exact ⟨true,⟨t,k⟩,by simp [hubId]⟩
      exact ⟨false,⟨t-4,by omega⟩,by simp [hubId];omega⟩
    rw [show (next g (labels D)).testBit (hubId s i) = _ from b.2 s i]
    exact Bool.eq_iff_iff.mpr (has.trans (pSlots.trans has.symm))
  have pow : 256 ≤ 2^t := Nat.pow_le_pow_right (by decide : 2 > 0) (by omega : 8 ≤ t)
  exact (Nat.testBit_lt_two_pow (small.trans_le pow)).trans
    (Nat.testBit_lt_two_pow (show next g (labels D) < 2^t from b.1.trans_le pow)).symm

end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows Classical

lemma line {i x : Nat} : Hit (block i) x ↔ x/15 = i := by
  change (((2^15-1 : Nat) <<< (15*i)).testBit x = true) ↔ _
  rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

lemma above {f x : Nat} : Hit (surface f) x ↔ x < 120 ∧ Hit f (x/15) := by
  have item (q : Nat) : Hit (if f.testBit q then block q else 0) x ↔
      (Hit f q ∧ x / 15 = q) := by
    split
    next t => simpa [show Hit f q from t] using (line (i:=q) (x:=x))
    next t => simp [Hit,t]
  have join (a b) : Hit (a ||| b) x ↔ Hit a x ∨ Hit b x := by simp [Hit,Nat.testBit_or]
  simp only [surface,join,item]
  by_cases lt : x < 120
  · have c : x/15=0 ∨ x/15=1 ∨ x/15=2 ∨ x/15=3 ∨ x/15=4 ∨ x/15=5 ∨ x/15=6 ∨ x/15=7 := by omega
    rcases c with e|e|e|e|e|e|e|e <;> simp [lt,e]
  have h : 8 ≤ x/15 := by omega
  simp [lt]
  omega

lemma blockId (s n) : addr s n / 15 = hubId s (hub n) := by
  have := n.isLt
  cases s <;> simp [addr,hubId,hub]
  omega
lemma addr_lt (s n) : addr s n < 120 := by
  have := n.isLt
  cases s <;> simp [addr] <;> omega

lemma surface_at {D : Choice} {s n} :
    Hit (surface (labels D)) (addr s n) ↔ Occupied D s (hub n) := by
  rw [above,blockId,has]
  exact and_iff_right (addr_lt _ _)

lemma existsAt {D : Choice} {x} (e : Hit (total D) x) :
    ∃ s n, D s n ∧ x = addr s n := by
  obtain ⟨⟨s,n⟩,h,q⟩ := hits.mp (show Hit (collect (fun z : Bool × T => D z.1 z.2)
      (fun z => addr z.1 z.2)) x from e)
  exact ⟨s,n,h,q.symm⟩

lemma locations (D : Choice) : Incl (total D) (surface (labels D)) := by
  intro i e
  obtain ⟨s,n,h,rfl⟩ := existsAt e
  exact surface_at.mpr ⟨n,h,rfl⟩

lemma filled (D : Choice) (i) (v : disj (surface (labels D)) (block i) ≠ true) :
    disj (total D) (block i) ≠ true := by
  intro e
  apply v
  apply dj.mpr
  intro x h z
  obtain ⟨s,n,rfl⟩ := address (above.mp h).1
  obtain ⟨m,t,r⟩ := surface_at.mp h
  apply dj.mp e _ (spot.mpr t)
  exact line.mpr (by rw [blockId,r,← blockId]; exact line.mp z)

lemma Good.clean {D : Choice} (h : Good D)
    (hs : Good (pull D 8 0)) (x) (hx : Hit (total D) x) :
    disj (total D) (bads x) = true := by
  obtain ⟨s,n,k,rfl⟩ := existsAt hx
  apply dj.mpr
  intro y hy r
  obtain ⟨t,m,g,rfl⟩ := existsAt hy
  by_cases e : t = s
  · subst t
    exact bad_same s n m r
  have e' : t = !s := by cases s <;> cases t <;> first | rfl | contradiction
  subst t
  have hit := (bad_addr s n m).mp r
  cases s
  · exact Bool.false_ne_true ((h n m k g).symm.trans hit)
  have sw : ∀ s n, pull D 8 0 s n = D (!s) n := by
    intro s n
    unfold pull
    rw [(by decide +kernel : ∀ s n, moved 8 0 s n = n) s n]
    cases s <;> rfl
  exact Bool.false_ne_true ((hs n m (by rw [sw];exact k) (by rw [sw];exact g)).symm.trans hit)

lemma symmetric : ∀ n m : T, (bad n).testBit m.val = (bad m).testBit n.val := by decide +kernel

def addOne (D : Choice) (s : Bool) (n : T) : Choice := fun t m =>
  D t m ∨ (s = t ∧ n = m)

lemma Good.enlarge {D : Choice} (h : Good D) {s n}
    (b : disj (total D) (bads (addr s n)) = true) : Good (addOne D s n) := by
  intro i j k l
  rcases k with k|⟨rfl,rfl⟩ <;> rcases l with l|⟨u,v⟩
  · exact h i j k l
  · subst s n
    rw [symmetric]
    by_contra! p
    exact dj.mp b _ (spot.mpr k) ((bad_addr true j i).mpr (by simpa using p))
  · by_contra! p
    exact dj.mp b _ (spot.mpr l) ((bad_addr false n j).mpr (by simpa using p))
  contradiction

end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows Classical

def Covers (D Q : Choice) :=
  (∀ s n, D s n → Q s n) ∧ (∀ s i, Occupied Q s i → Occupied D s i)
def Orbit (D Q : Choice) := Good Q ∧ ∃ g p, Covers (pull D g p) Q
def Plentiful (D : Choice) := ∀ s, ∃ i j, i ≠ j ∧ Occupied D s i ∧ Occupied D s j
variable {D Q : Choice} {g : Rot} {p : Fin 6}

lemma Covers.same (w : Covers D Q) : labels D = labels Q := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change Hit (labels D) i ↔ Hit (labels Q) i
  unfold labels
  rw [hits,hits]
  constructor
  · rintro ⟨⟨s,j⟩,⟨n,k,t⟩,e⟩
    exact ⟨(s,j),⟨n,w.1 _ _ k,t⟩,e⟩
  rintro ⟨⟨s,j⟩,k,e⟩
  exact ⟨(s,j),w.2 s j k,e⟩

lemma Plentiful.pull (b : Plentiful D) (g : Rot) (p : Fin 6) : Plentiful (Box.pull D g p) := by
  intro s
  obtain ⟨i,j,ne,r,t⟩ := b (s ^^ flip g)
  have ex : ∀ g s i, ∃ j, move g s j = i := by decide +kernel
  obtain ⟨x,rfl⟩ := ex g s i
  obtain ⟨y,rfl⟩ := ex g s j
  exact ⟨x,y,fun e => ne (congrArg (move g s) e),pSlots.mpr r,pSlots.mpr t⟩

lemma Covers.plenty (w : Covers D Q) (b : Plentiful D) : Plentiful Q := by
  intro s
  obtain ⟨i,j,e,⟨n,t,rfl⟩,⟨m,u,rfl⟩⟩ := b s
  exact ⟨_,_,e,⟨n,w.1 s n t,rfl⟩,⟨m,w.1 s m u,rfl⟩⟩

lemma Covers.move (w : Covers D Q) (g : Rot) (p : Fin 6) : Covers (pull D g p) (pull Q g p) :=
  ⟨fun _ _ h => w.1 _ _ h,fun _ _ h => pSlots.mpr (w.2 _ _ (pSlots.mp h))⟩

lemma Orbit.travel (w : Orbit D Q) (g : Rot) (p : Fin 6) (pass : ∀ g p, Holds g p) :
    Orbit D (pull Q g p) := by
  obtain ⟨h,a,b,o⟩ := w
  exact ⟨pass g p _ h,gm a g,pm b p,(actionPull D a g b p) ▸ o.move g p⟩

lemma increase {s n} (w : Covers D Q) (k : Occupied Q s (hub n)) :
    Covers D (addOne Q s n) := by
  refine ⟨fun _ _ r => .inl (w.1 _ _ r),?_⟩
  rintro t i ⟨m,e,rfl⟩
  apply w.2
  rcases e with e|⟨rfl,rfl⟩
  · exact ⟨m,e,rfl⟩
  exact k

lemma resolve {s n} (max : total (addOne Q s n) ≤ total Q) : Q s n := by
  have sub : total Q ≤ total (addOne Q s n) := by
    apply Nat.le_of_testBit
    intro i e
    obtain ⟨t,m,h,rfl⟩ := existsAt (D:=Q) e
    exact (spot (D:=addOne Q s n)).mpr (.inl h)
  apply spot.mp
  rw [le_antisymm sub max]
  exact spot.mpr (.inr ⟨rfl,rfl⟩)

structure Premier (D Q : Choice) : Prop where
  inOrb : Orbit D Q
  bestLabels : ∀ R, Orbit D R → labels R ≤ labels Q
  bestTotal : ∀ R, Orbit D R → labels R = labels Q → total R ≤ total Q

lemma chooseMax (h : Good D) : ∃ Q, Premier D Q := by
  let _ : Fintype Prop := ⟨{False,True}, by
    intro x
    by_cases v : x <;> simp [v]⟩
  let S := Finset.univ.filter (Orbit D)
  have mem (Q) : Q ∈ S ↔ Orbit D Q := by simp [S]
  have first : D ∈ S := (mem D).mpr ⟨h,0,0,by rw [identity]; exact ⟨fun _ _ e => e,fun _ _ e => e⟩⟩
  obtain ⟨P,u,v⟩ := S.exists_max_image labels ⟨D,first⟩
  let L := S.filter fun Q => labels Q = labels P
  obtain ⟨Q,t,r⟩ := L.exists_max_image total ⟨P,Finset.mem_filter.mpr ⟨u,rfl⟩⟩
  obtain ⟨o,q⟩ := Finset.mem_filter.mp t
  exact ⟨Q,(mem _).mp o,fun R b => (v R ((mem _).mpr b)).trans_eq q.symm,
    fun R b e => r R (Finset.mem_filter.mpr ⟨(mem _).mpr b,e.trans q⟩)⟩

lemma Premier.close (w : Premier D Q) (x) (h : force (surface (labels Q)) (total Q) x = true) :
    Hit (total Q) x := by
  obtain ⟨f,b⟩ := forced.mp h
  obtain ⟨s,n,rfl⟩ := address (above.mp f).1
  obtain ⟨h,g,p,r⟩ := w.inOrb
  have t := increase r (surface_at.mp f)
  have same := t.same.symm.trans r.same
  exact spot.mpr (resolve (w.bestTotal _ ⟨h.enlarge b,g,p,t⟩ same))

lemma Premier.around (w : Premier D Q) (pass : ∀ g p, Holds g p) (g : Rot)
    (e : Hit (group (labels Q)) g.val) (p : Fin 6) (a : Nat)
    (ok : ∀ i, Hit a i → i ≤ 119 ∧ Hit (total Q) (source g p i)) : a ≤ total Q := by
  have f : labels (pull Q g p) = labels Q :=
    (spins _ _ _).trans (fixed ⟨_,small⟩ _ e)
  apply le_trans _ (w.bestTotal _ (w.inOrb.travel g p pass) f)
  apply Nat.le_of_testBit
  intro i h
  obtain ⟨r,t⟩ := ok i h
  obtain ⟨s,n,rfl⟩ := address (show i < 120 by omega)
  rw [slotOf] at t
  exact (spot (D:=pull Q g p)).mpr ((spot (D:=Q)).mp t)

lemma Premier.valid (w : Premier D Q) (pass : ∀ g p, Holds g p) :
    Valid (surface (labels Q)) (group (labels Q)) (total Q) :=
  ⟨locations Q,filled Q,w.inOrb.1.clean (pass 8 0 _ w.inOrb.1),w.close,w.around pass⟩

lemma Premier.known (w : Premier D Q) (pass : ∀ g p, Holds g p) (b : Plentiful Q) :
    Known (labels Q) := by
  apply classified ⟨_,small⟩
  · intro s
    obtain ⟨i,j,e,r,q⟩ := b s
    exact ⟨i,j,e,has.mpr r,has.mpr q⟩
  have := w.bestLabels _ (w.inOrb.travel (best (labels Q)) 0 pass)
  rwa [spins] at this

end Octagon.Color.Box

namespace Octagon.Color.Box
open Rows Classical

def Read (q : Nat × Nat) (s : Bool) (n : T) := (if s then q.2 else q.1).testBit n.val = true

lemma get {a y : Nat} {s : Bool} {n : T} (h : Incl a y) (t : Hit a (addr s n)) :
    Read (y >>> 60, y % 2^60) s n := by
  have v := h _ t
  have eq : (y % 2^60).testBit n.val = y.testBit n.val := by
    rw [Nat.testBit_mod_two_pow]
    simp [n.isLt]
  cases s
  · simpa [addr,Hit,Read,Nat.testBit_shiftRight,Nat.add_comm] using v
  simpa only [Read,Hit,addr,if_true,Nat.add_zero,eq] using v

lemma readings {y : Nat} {s : Bool} {n : T} (t : Read (y >>> 60, y % 2^60) s n) :
    Hit y (addr s n) := by
  have eq : (y % 2^60).testBit n.val = y.testBit n.val := by
    rw [Nat.testBit_mod_two_pow]
    simp [n.isLt]
  cases s
  · simpa [addr,Hit,Read,Nat.testBit_shiftRight,Nat.add_comm] using t
  simpa only [Read,Hit,addr,if_true,Nat.add_zero,eq] using t

def Inside (D : Choice) (q : Nat × Nat) :=
  (∀ s n, D s n → Read q s n) ∧ (∀ s n, Read q s n → Occupied D s (hub n))

lemma boxed {D : Choice} (h : Good D) (b : Plentiful D)
    (pass : ∀ g p, Holds g p)
    (e : ∀ {a f : Nat}, Valid (surface f) (group f) a → Known f → a ≠ 0 →
      ∃ q ∈ rectangles, Sample a (surface f) q) :
    ∃ (g : Rot) (p : Fin 6) (q : Nat × Nat), q ∈ rectangles ∧ Inside (pull D g p) q := by
  obtain ⟨Q,w⟩ := chooseMax h
  obtain ⟨_,g,p,c⟩ := w.inOrb
  have plenty := c.plenty (b.pull g p)
  have nz : total Q ≠ 0 := by
    obtain ⟨_,_,_,⟨n,k,_⟩,_⟩ := plenty true
    intro n0
    have := spot.mpr k
    simp [n0,Hit] at this
  obtain ⟨_,m,y,u,v,rfl⟩ := e (w.valid pass) (w.known pass plenty) nz
  exact ⟨g,p,_,m,fun _ _ k => get u (spot.mpr (c.1 _ _ k)),
    fun _ _ z => c.2 _ _ (surface_at.mp (v _ (readings z)))⟩

end Octagon.Color.Box


namespace Octagon.Color
open Rows Box

lemma cover_rectangles (D : Box.Choice) (h : Good D) (b : Plentiful D) :
    ∃ (g : Rot) (p : Fin 6) (q : Nat × Nat), q ∈ rectangles ∧ Inside (pull D g p) q :=
  boxed h b closed (fun {_ _} a t u => found a t u)

end Octagon.Color
namespace Octagon.Rows
def grant (x : Nat) : Nat :=
  let d := (0x70200090502030101000200030202030303010101000000050200010900020000000003000001000003020b00000206040103040306000201010101020600000008010003030104010103001401000206000201010002000002080c000300000011010003000200010109010000000000000007010101020600000002000100000403020001010102010104000100020000020000010000020000020000000001010107040001090100020304010403000801000a030000080401020302000001010002000001080001000c0100000100000107030105010100010200040500010000000100020101000a000001010000000c00080000010000000000000300000301010601000000030100000100110002070204010004060000020102000101000002010100010300000000030000000000 >>> (8*(x%307)))%256
  (0x2003000200000000000000000000600000000020000100206000000022000020200003000000000000000000000102000020003000600000200000000000000000002000000000201300000902020000000000000000002020002000000030000000c000200000000000200203001000000000000000000000006000c002000000002000000020000020000020020020000000020200010000000000000000020200000c00000000000000100000c00000220c000000000c00000000200600000000900000060002000000000000000000000000000000000020000c00000020010000000002000200001000000020002000000000000000000000000000000002000000000000010006000000000000000000000200300000000000002901000000000002000000390000001000000000000200000000000000000000000000000200902000002000000020002000000100002000020002000000000000002000002000000022060000200000000000020000000006010000200003000000220000000000000000000201000000600000000000000020000200c000000000200000006020000000020020000000020000002000000000000000000000009000200000030002000001002000000000c000000090000000000200000000000010000010000092000000c2000000200000000020000000120000060200006000009000000000000001002000000000220000000000000001000200000020000000000000020102030010000200002000000010010000000000000002000000000000000200200200020000000000000006020000000000000000000000000000000000200020000900200000000000000000300000000000020010000900000000000000001000000000000020000000220001000020200000000000000000302000001005002000000109060010020200002003000000002100000000000200000000001000002000000000001002000000000000000000000000000200000300000000000000003000a00010020000000000010010000000200020002000000000000000020000000000000000020000000000002000002000000000001000202000000000009000000000200000000102020000000000000002010020001000600c0000200006020000000000000000c02000000000220200000000000020000000000200200206000200030000000000000020000209000000020000000000000000000060000a0000000200000000002200002000010000000002000000001000200000000600000000000000090000020000000000010090000020020000002030000200000000220600000000000020000020200000000000000000000002000200000000002000000000000000000000200000002200200000009000200000000000000200000000020020002300000000000000003000000000000000000030000000000010000050200000000000000002020000020020000200200000000002000002000c00000009000090000000000000c00c01000000000000c020020000000000000000030000600000000002002010000000020000120000020020000000000100000902000000000020000000000000000000000000000200200000000060000000000000000000000000000000020000000200200010000c0201000000001000020020000000000000220000002006000000000000000000200002000000000002000000000000020000000000000000000000000000020000000000020000000000000000000000000000000000000020000000060001000000209000000000000000000000000060000000000000000000020000000009000300000002002000000000900020000002000100000020000000000000100200000000000002000001000000000000000200000002000000000020000000002009000001002020000000000200200000000000000000000000000c000000000000000000000002000020000010020000200100200000000c020200002002000020600000000000000002000200000002000000000000000000200000000000020000000100200200000000000020000000c0020900000002000202000000102020000000c0002002000000c0190200000002010000000000000c0100000000000000000200002000020000000000000000000000602002000000000c0000000000000000003020020010220000200002000000120000000010000000000200000002000000000c0000000090000000000200200002020000020000000000000000000002000030000000320000002000c0000010010000000000000000200000000000000000000003000000000000000000000000000000c02000000000002000000000000002002000000002000000000000000000000100020002010090200000100000200000000c00220 >>> (8*((x*19+d)%1777)))%256
end Octagon.Rows
namespace Octagon.Rows
def forceNat (p : Nat → Nat) (x : Nat) := Nat.casesOn (motive:=fun _ => Nat) (Nat.add x 1) 0 p
def tag (g : Rot) (r : Bool) := Nat.add (Nat.mul 2 g.val) r.toNat
def digits (n x : Nat) : Nat := Nat.mod (Nat.shiftRight 0xfe76ba32dc549810f7b3d591e6a2c480fdec7564b9a83120fbd9eac873516240fbd9eac873516240fdec7564b9a83120f7b3d591e6a2c480fe76ba32dc549810f7e6d5c4b3a29180fdb97531eca86420fb73ea62d951c840fb73ea62d951c840fdb97531eca86420f7e6d5c4b3a29180fedcba9876543210fedcba9876543210fe76ba32dc549810f7b3d591e6a2c480fdec7564b9a83120fbd9eac873516240fbd9eac873516240fdec7564b9a83120f7b3d591e6a2c480fe76ba32dc549810f7e6d5c4b3a29180fdb97531eca86420fb73ea62d951c840fb73ea62d951c840fdb97531eca86420f7e6d5c4b3a29180fedcba9876543210fedcba9876543210
  (Nat.add (Nat.mul 64 n) (Nat.mul 4 (Nat.mod x 16)))) 16
def indexOf (n i : Nat) : Nat := Nat.mod (Nat.shiftRight 0x6c1bb1c6c6b11b6c39934e4e9339e4e46c1bb1c6c6b11b6c39934e4e9339e4e4
  (Nat.add (Nat.mul 8 n) (Nat.mul 2 i))) 4
def corners (x n : Nat) :=
  let v := fun i => digits n (Nat.shiftRight x (Nat.mul 4 (indexOf n i)))
  Nat.add (Nat.add (Nat.add (v 0) (Nat.shiftLeft (v 1) 4))
    (Nat.shiftLeft (v 2) 8)) (Nat.shiftLeft (v 3) 12)
def fastWord (g : Rot) (r : Bool) (x : Nat) :=
  forceNat (fun x => forceNat (corners x) (tag g r)) (half g r 16 x)
def accelerated (g : Rot) (x : Nat) :=
  Nat.add (fastWord g false x) (Nat.shiftLeft (fastWord g true x) 16)
def flagsFast (g : Rot) (x : Nat) :=
  Nat.add (digits (tag g false) (half g false 4 x))
    (Nat.shiftLeft (digits (tag g true) (half g true 4 x)) 4)

lemma tagged (g : Rot) (r : Bool) (x : Nat) :
    digits (tag g r) x = perm4 (move g r) x := by
  have t : ∀ g r (u : Fin 16), digits (tag g r) u.val = perm4 (move g r) u.val := by
    decide +kernel
  have reduce (i : J) : (x%16).testBit i.val = x.testBit i.val := by
    change (x%2^4).testBit i.val = _
    rw [Nat.testBit_mod_two_pow,decide_eq_true i.isLt,Bool.true_and]
  have z := t g r ⟨x%16,Nat.mod_lt _ (by decide : 0 < 16)⟩
  change digits (tag g r) (x%16) = perm4 (move g r) (x%16) at z
  have cut : digits (tag g r) (x%16) = digits (tag g r) x := by unfold digits;rw [show Nat.mod (x%16) 16 = Nat.mod x 16 from Nat.mod_mod _ _]
  rw [cut] at z
  rw [z]
  simp only [perm4,reduce]

lemma exactWord (g : Rot) (r : Bool) (x : Nat) :
    fastWord g r x = perm16 (move g r) (half g r 16 x) := by
  have o : ∀ g r (i : J), indexOf (tag g r) i.val = (move g r i).val := by decide +kernel
  change corners (half g r 16 x) (tag g r) = _
  unfold corners perm16
  dsimp only
  rw [show indexOf (tag g r) 0 = _ from o g r 0,show indexOf (tag g r) 1 = _ from o g r 1,
      show indexOf (tag g r) 2 = _ from o g r 2,show indexOf (tag g r) 3 = _ from o g r 3]
  simp only [tagged]
  rfl
lemma exactFlags (g : Rot) (x : Nat) : flagsFast g x = flags g x := by
  unfold flagsFast flags; rw [tagged,tagged]; rfl
lemma exactRotation (g : Rot) (x : Nat) : accelerated g x = rotate g x := by
  unfold accelerated rotate; rw [exactWord,exactWord];rfl
end Octagon.Rows
namespace Octagon.Rows
abbrev Dense (s : Nat) : Prop := s = 7 ∨ s = 11 ∨ s = 13 ∨ s = 14 ∨ s = 15
def opposite (s : Nat) : Nat := (s*4)%16 + s/4
abbrev Leg := Fin 3 → Nat
def claim (s t : Nat) (M : Leg) : Prop :=
  IsTwo s ∧ Dense t ∧ (∀ i, 2 ≤ M i) ∧ ∃ i, M i = opposite s
def accept (s t c : Nat) (M : Leg) : Prop :=
  (c = 1 → s = 0) ∧ (2 ≤ c → Dense t ∧ (s = 0 → ∃ j, M j = 1) ∧ (3 ≤ c → s = c))
def A (m : Leg) (i : Fin 3) := sideA (grant (m i))
def B (m : Leg) (i : Fin 3) := sideB (grant (m i))
def Cert (s t : Nat) (m : Leg) : Prop :=
  (s ≠ 0 → t ≠ 0 → claim s t (A m) ∨ claim t s (B m)) ∧
  ∀ i, accept s t (sideA (grant (tr (m i)))) (A m) ∧
       accept t s (sideB (grant (tr (m i)))) (B m)
def Check (z : Nat) := ∀ g : Rot,
  let c := flagsFast g ((z >>> 8)%256)
  Cert (sideA c) (sideB c) (fun i => accelerated g (edge z i))
instance (s : Nat) : Decidable (Dense s) := by unfold Dense;infer_instance
instance (s t : Nat) (m : Leg) : Decidable (claim s t m) := by unfold claim IsTwo;infer_instance
instance (s t c : Nat) (m : Leg) : Decidable (accept s t c m) := by unfold accept;infer_instance
instance (s t : Nat) (m : Leg) : Decidable (Cert s t m) := by unfold Cert;infer_instance
instance (z : Nat) : Decidable (Check z) := by unfold Check;infer_instance
end Octagon.Rows

namespace Octagon.Rows
def key0 (m : Nat) :=
  let v := (0x1a00a579b0608300560c10e1c0230b24b571b06001800a39387001c00d02008946a4802c >>> (7*(m%41)))%128
  (m + v)%273
def item (i : Nat) :=
  (0x4a005a5a5614169685a5a505014140041018005a5a0000000005a5a425a96969416052105a5a000000000000000001404169680000000000000000000505252169680168000000000000000005a5a424a12041696a5a5a505200000000018105a5a80000aa380000000002040ea401a105a5a1004169685a5a504a00000000008103b9080001475042405a5a1696801285a5058581696801205a5a00120000000005a5a4248000000000204070de0680169685a5a02521610169685a5a525a0000000000000000016901696a5a5a525848600000000007a5e12901696850505a5a1490169685a5a525204801696848405a5a1696909085a5a125200000000000005b5e0000000005a5a524a1696949085a5a52481696948485a504a4a80001c7505a5a12481694169685a5a000a0000000005a5a021a16969404800005a5a1696940605a5a501a54941696840405a5a0000000005a0a484816968006848505a5a169680060000000001294169680a50121200000000040505a5a008416968505021841694060605a5a500a1094169685a5a010400000000001403b9a041416968005a5252169694828000000000000000005a5a500000000000171d000001696808485a5a421a16968000070d000000000000005a5a521a0000000005a5a5218000000000000000000000000001a405a5a169696128000000001696848485a5a52021696921285a50080800600000012405a5a0000000005a5a5208141400210000000000210169681a505a5a0000000000000000016968614812505a5a06141696a5a5a58521694068685a5a185a009416968099000001696961685a5a0a521696961605a5a485200000000002803b9a1696969400a505a5a1696921685a5a08520214169685a5a08581696821685a5a18588000086105050018400140cf78000000000014169680000000016968612a00005bde1696961205050018016968606009903a900000000005a5a1a521696821285a5a58420000000005a5a4a4a0294068680000000016969604a5a5a0a4a169692948000000001696969485a5a1a1a1696969605a5a5a5a169686048000000001696869685a5a5a481696829680000000016968296000005bda10201ec380000000016969690800005154029684848000000001696829085a5a5a4a1696860685a5a58181696869225a5a1a4a169682920000000000000000000000000016941494a5a5a4a1a16969606800005ade16969206a00007ade1696828485a5a580a169692060000000001696820685a5a0818086002828000000001696920485a005858169696020000000001696820480000000080001ef785a5a0a0a04041af5858105a5a16968202858005a5a14001616042005a5a1696820205a5a58020000000005a5a4a121696828600a0a21841696820085a004848000000000715000000000000005a5a5a1a169696860000000009696828680a00799e000000000000000000000000005a5a5a120000000005a5a5048168016968005a5a5a0000000005a5a5a0a16969680050005a5a1414000005a5a5a081480169685a5a504216841696848005a5a0000000005a5a5a021696941684a105a5a >>> (34*i)) % 2^34
def matrix (i : Nat) := item i % 2^32
def hint (i : Nat) := item i >>> 32
def lookupHint (m : Nat) := hint (key0 m)
def permit (v : Nat) (r : Bool) := if v=0 then 0 else if (v==1)==r then 16 else 1
def Quiet (m v : Nat) : Prop :=
  ∀ g : Rot, grant (tr (accelerated g m)) = permit v (flip g)
def eligible (i : Nat) := item i ≠ 0 → Quiet (matrix i) (hint i)
def Stable (m : Nat) (s t : Nat) := m ≠ 0 ∧ matrix (key0 m) = m ∧
  (lookupHint m = 0 ∨ lookupHint m = 1 ∧ s = 0 ∨ lookupHint m = 2 ∧ t = 0)
def Simple (z : Nat) :=
  let c := (z >>> 8)%256
  (sideA c=0 ∨ sideB c=0) ∧ ∀ i, Stable (edge z i) (sideA c) (sideB c)
instance (m v : Nat) : Decidable (Quiet m v) := by unfold Quiet;infer_instance
instance (i : Nat) : Decidable (eligible i) := by unfold eligible;infer_instance
instance (m s t : Nat) : Decidable (Stable m s t) := by unfold Stable;infer_instance
instance (z : Nat) : Decidable (Simple z) := by unfold Simple;infer_instance
set_option maxHeartbeats 6000000 in
lemma slice0 : ∀ j : Fin 20, eligible (0 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice20 : ∀ j : Fin 20, eligible (20 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice40 : ∀ j : Fin 20, eligible (40 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice60 : ∀ j : Fin 20, eligible (60 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice80 : ∀ j : Fin 20, eligible (80 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice100 : ∀ j : Fin 20, eligible (100 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice120 : ∀ j : Fin 20, eligible (120 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice140 : ∀ j : Fin 20, eligible (140 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice160 : ∀ j : Fin 20, eligible (160 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice180 : ∀ j : Fin 20, eligible (180 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice200 : ∀ j : Fin 20, eligible (200 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice220 : ∀ j : Fin 20, eligible (220 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice240 : ∀ j : Fin 20, eligible (240 + j.val) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma slice260 : ∀ j : Fin 20, eligible (260 + j.val) := by decide +kernel
lemma lookupQuiet {m : Nat} (nz : m ≠ 0) (eq : matrix (key0 m) = m) : Quiet m (lookupHint m) := by
  have yes : key0 m < 273 := Nat.mod_lt _ (by decide)
  have no : item (key0 m) ≠ 0 := by
    intro q;unfold matrix at eq; rw [q] at eq; exact nz eq.symm
  have done : eligible (key0 m) := by
    by_cases h0 : key0 m < 20
    · rw [show key0 m = 0 + (key0 m - 0) by omega]
      exact slice0 ⟨key0 m - 0,by omega⟩
    by_cases h20 : key0 m < 40
    · rw [show key0 m = 20 + (key0 m - 20) by omega]
      exact slice20 ⟨key0 m - 20,by omega⟩
    by_cases h40 : key0 m < 60
    · rw [show key0 m = 40 + (key0 m - 40) by omega]
      exact slice40 ⟨key0 m - 40,by omega⟩
    by_cases h60 : key0 m < 80
    · rw [show key0 m = 60 + (key0 m - 60) by omega]
      exact slice60 ⟨key0 m - 60,by omega⟩
    by_cases h80 : key0 m < 100
    · rw [show key0 m = 80 + (key0 m - 80) by omega]
      exact slice80 ⟨key0 m - 80,by omega⟩
    by_cases h100 : key0 m < 120
    · rw [show key0 m = 100 + (key0 m - 100) by omega]
      exact slice100 ⟨key0 m - 100,by omega⟩
    by_cases h120 : key0 m < 140
    · rw [show key0 m = 120 + (key0 m - 120) by omega]
      exact slice120 ⟨key0 m - 120,by omega⟩
    by_cases h140 : key0 m < 160
    · rw [show key0 m = 140 + (key0 m - 140) by omega]
      exact slice140 ⟨key0 m - 140,by omega⟩
    by_cases h160 : key0 m < 180
    · rw [show key0 m = 160 + (key0 m - 160) by omega]
      exact slice160 ⟨key0 m - 160,by omega⟩
    by_cases h180 : key0 m < 200
    · rw [show key0 m = 180 + (key0 m - 180) by omega]
      exact slice180 ⟨key0 m - 180,by omega⟩
    by_cases h200 : key0 m < 220
    · rw [show key0 m = 200 + (key0 m - 200) by omega]
      exact slice200 ⟨key0 m - 200,by omega⟩
    by_cases h220 : key0 m < 240
    · rw [show key0 m = 220 + (key0 m - 220) by omega]
      exact slice220 ⟨key0 m - 220,by omega⟩
    by_cases h240 : key0 m < 260
    · rw [show key0 m = 240 + (key0 m - 240) by omega]
      exact slice240 ⟨key0 m - 240,by omega⟩
    by_cases h260 : key0 m < 280
    · rw [show key0 m = 260 + (key0 m - 260) by omega]
      exact slice260 ⟨key0 m - 260,by omega⟩
    omega
  have x := done no
  rw [eq] at x
  exact x
lemma faded (g : Rot) (c : Nat) (hc : c < 256) :
    (sideA c = 0 →
      if flip g then sideB (flagsFast g c) = 0 else sideA (flagsFast g c) = 0) ∧
    (sideB c = 0 →
      if flip g then sideA (flagsFast g c) = 0 else sideB (flagsFast g c) = 0) := by
  constructor
  · intro no
    have e : c = 16*(c/16) := by unfold sideA at no;omega
    have t : ∀ g (s : Fin 16), if flip g then sideB (flagsFast g (16*s.val)) = 0 else
        sideA (flagsFast g (16*s.val)) = 0 := by decide +kernel
    rw [e]
    exact t g ⟨c/16,by omega⟩
  intro no
  unfold sideB at no
  exact (by decide +kernel : ∀ g (s : Fin 16), if flip g then sideA (flagsFast g s.val) = 0
    else sideB (flagsFast g s.val) = 0) g ⟨c,by omega⟩

lemma idle {a b c : Nat} (h : c=0 ∨ c=1 ∧ a=0 ∨ c=16 ∧ b=0) (P Q : Leg) :
    accept a b (sideA c) P ∧ accept b a (sideB c) Q := by
  rcases h with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [accept,sideA,sideB]

lemma simpleCheck {z : Nat} (h : Simple z) : Check z := by
  intro g
  let c := (z >>> 8)%256
  obtain ⟨a,b⟩ := faded g c (Nat.mod_lt _ (by decide))
  refine ⟨?_,?_⟩
  · intro u v
    rcases h.1 with t|t
    · have p := a t
      split at p
      · exact (v p).elim
      exact (u p).elim
    have p := b t
    split at p
    · exact (u p).elim
    exact (v p).elim
  intro i
  obtain ⟨ne,eq,rest⟩ := h.2 i
  apply idle
  have ok := lookupQuiet ne eq g
  rw [ok]
  rcases rest with t|⟨t,x⟩|⟨t,x⟩
  · exact Or.inl (by rw [t];rfl)
  · have u := a x
    rw [t]
    by_cases q : flip g = true
    · rw [if_pos q] at u; exact .inr (.inr ⟨by rw [q];rfl,u⟩)
    rw [if_neg q] at u
    exact .inr (.inl ⟨by simp [permit,q],u⟩)
  have u := b x
  rw [t]
  by_cases q : flip g = true
  · rw [if_pos q] at u; exact .inr (.inl ⟨by rw [q];rfl,u⟩)
  rw [if_neg q] at u
  exact .inr (.inr ⟨by simp [permit,q],u⟩)
end Octagon.Rows

namespace Octagon.Rows
def passed (l : List Nat) := l.all (fun z => decide (Simple z ∨ Check z)) = true
local instance (l : List Nat) : Decidable (passed l) := by unfold passed;infer_instance
set_option maxHeartbeats 6000000 in
lemma cut0 : passed ((last.drop 0).take 12) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut12 : passed ((last.drop 12).take 8) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut20 : passed ((last.drop 20).take 10) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut30 : passed ((last.drop 30).take 14) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut44 : passed ((last.drop 44).take 40) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut84 : passed ((last.drop 84).take 36) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut120 : passed ((last.drop 120).take 70) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut190 : passed ((last.drop 190).take 70) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut260 : passed ((last.drop 260).take 70) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut330 : passed ((last.drop 330).take 70) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut400 : passed ((last.drop 400).take 70) := by decide +kernel
set_option maxHeartbeats 6000000 in
lemma cut470 : passed ((last.drop 470).take 51) := by decide +kernel
lemma more (n k : Nat) (p : passed (last.take n)) (q : passed ((last.drop n).take k)) :
    passed (last.take (n+k)) := by
  unfold passed at *
  rw [List.take_add,List.all_append,p,q];rfl
set_option maxRecDepth 8192 in
lemma every : passed last := by
  have p : passed (last.take 0) := by decide
  have p := more 0 12 p cut0
  have p := more 12 8 p cut12
  have p := more 20 10 p cut20
  have p := more 30 14 p cut30
  have p := more 44 40 p cut44
  have p := more 84 36 p cut84
  have p := more 120 70 p cut120
  have p := more 190 70 p cut190
  have p := more 260 70 p cut260
  have p := more 330 70 p cut330
  have p := more 400 70 p cut400
  have p := more 470 51 p cut470
  rwa [List.take_of_length_le (by decide +kernel : last.length ≤ 521)] at p
end Octagon.Rows
namespace Octagon.Rows
open Color
variable {d e : Book} {f : Order} {a b u v : FiveIndex}

lemma rearrangeCert {r : Leg} {s t : Nat} (h : Cert s t r) (p : Equiv.Perm (Fin 3)) :
    Cert s t (fun i => r (p i)) := by
  have move {x y : Nat} {m : Leg} (g : claim x y m) :
      claim x y (fun i => m (p i)) := by
    obtain ⟨a,b,c,i,d⟩ := g
    exact ⟨a,b,fun k => c (p k),p.symm i,by simpa using d⟩
  have recv {x y z : Nat} {m : Leg} (g : accept x y z m) :
      accept x y z (fun i => m (p i)) := by
    refine ⟨g.1,fun v => ⟨(g.2 v).1,?_,(g.2 v).2.2⟩⟩
    intro w
    obtain ⟨i,u⟩ := (g.2 v).2.1 w
    exact ⟨p.symm i,by simpa using u⟩
  exact ⟨fun a b => (h.1 a b).imp move move,fun i => ⟨recv (h.2 (p i)).1,recv (h.2 (p i)).2⟩⟩

lemma result {l r : Nat} (h : Final (rectRow l r)) :
    Cert (lamps l) (lamps r) (send l r) := by
  obtain ⟨z,hz,g,p,_,cover,eq⟩ := h
  have checked : Check z := Or.elim (of_decide_eq_true (List.all_eq_true.mp every z hz)) simpleCheck id
  have concl := rearrangeCert (checked g) p
  simp only [exactFlags,exactRotation] at concl
  obtain ⟨_,u,v⟩ := decode l r
  have bound : lamps l < 16 := Nat.mod_lt _ (by decide)
  have aa : sideA (coverSet l r) = lamps l := by unfold sideA coverSet joined;omega
  have bb : sideB (coverSet l r) = lamps r := by unfold sideB coverSet joined;omega
  rw [← aa,← bb,← u,cover,show send l r = _ from funext fun i => (v i).symm.trans (eq i)]
  exact concl

noncomputable def hits (d : Book) (f : Order) := lamps (raw d f)
noncomputable def mail (d e : Book) (f : Order) := send (raw d f) (raw e f)
def matchesAt (f : Order) (a b : FiveIndex) :=
  (a = f 0 ∧ b = f 1) ∨ (a = f 1 ∧ b = f 0)
lemma here (f : Order) : matchesAt f (f 0) (f 1) := Or.inl ⟨rfl,rfl⟩
lemma flopped {i : J} (h : light d i a b) : light d i b a := by
  obtain ⟨l,x,y,m,s,t,w,ax,ab,ay,xb,xy,bz⟩ := h
  exact ⟨l,y,x,m,s,w,t,bz,ab.symm,xb.symm,ay.symm,xy.symm,ax⟩

lemma test (d : Book) (h : Legal d) (p : matchesAt f a b) (i : J) :
    (hits d f).testBit i.val ↔ light d i a b := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact codes h i
  exact (codes (f:=f) h i).trans ⟨flopped,flopped⟩

lemma counts (d : Book) (h : Legal d) (p : matchesAt f a b) :
    (IsTwo (hits d f) → (Minor.colors (light d) a b).card = 2) ∧
    (Dense (hits d f) → 3 ≤ (Minor.colors (light d) a b).card) ∧
    (Minor.Has (light d) a b ↔ hits d f ≠ 0) := by
  have shape : ∀ s : Fin 16,
      let L := Finset.univ.filter fun i : J => s.val.testBit i.val = true
      (IsTwo s.val → L.card = 2) ∧ (Dense s.val → 3 ≤ L.card) ∧
      ((∃ i : J, s.val.testBit i.val = true) ↔ s.val ≠ 0) := by
    unfold IsTwo Dense
    decide +kernel
  have eq : Minor.colors (light d) a b =
      Finset.univ.filter (fun i : J => (hits d f).testBit i.val = true) := by
    ext i
    simp [Minor.colors,test d h p]
  rw [eq]
  have z := shape ⟨hits d f,Nat.mod_lt _ (by decide : 0 < 16)⟩
  exact ⟨z.1,z.2.1,(show Minor.Has (light d) a b ↔ ∃ i : J, (hits d f).testBit i.val = true from
    exists_congr fun i => (test d h p i).symm).trans z.2.2⟩

lemma connected (k : Fin 3) : Minor.Apart (f 0) (f 1) (child f k 0) (child f k 1) ∧
    child f k 0 ≠ child f k 1 := by
  obtain ⟨a,b,c,d,e⟩ := apart k
  exact ⟨⟨f.injective.ne a,f.injective.ne b,f.injective.ne c,f.injective.ne d⟩,f.injective.ne e⟩

lemma neighbor (w : Minor.Apart (f 0) (f 1) a b) (ab : a ≠ b) :
    ∃ k, matchesAt (child f k) a b := by
  obtain ⟨i,rfl⟩ := f.surjective a
  obtain ⟨j,rfl⟩ := f.surjective b
  obtain ⟨k,s⟩ := (by decide : ∀ i j, 0 ≠ i → 0 ≠ j → 1 ≠ i → 1 ≠ j → i ≠ j →
    ∃ k, Oriented k i j) i j (fun e => w.1 (congrArg f e)) (fun e => w.2.1 (congrArg f e))
       (fun e => w.2.2.1 (congrArg f e)) (fun e => w.2.2.2 (congrArg f e))
       (fun e => ab (congrArg f e))
  refine ⟨k,?_⟩
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact here _
  exact Or.inr ⟨rfl,rfl⟩

lemma findOrder (ab : a ≠ b) : ∃ f : Order, f 0 = a ∧ f 1 = b := by
  let g := Equiv.swap (0 : FiveIndex) a
  have ne : (0 : FiveIndex) ≠ g.symm b := by
    intro t
    have e : g 0 = b := (congrArg g t).trans (g.apply_symm_apply _)
    exact ab (by simpa [g] using e)
  refine ⟨(Equiv.swap 1 (g.symm b)).trans g,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0 : FiveIndex) ≠ 1) ne]
    simp [g]
  simp
end Octagon.Rows

namespace Octagon.Rows
open Color
variable {d e : Book} {f : Order}

lemma shiftPair : ∀ s : Fin 16, ∀ i : J, s.val.testBit i.val →
    (opposite s.val).testBit (i+2).val = true := by decide +kernel

lemma concludeSide (h : Legal d) (r : Legal e) {M : Order → Leg}
    (recv : ∀ f i, accept (hits d (child f i)) (hits e (child f i)) (M f i) (M (child f i)))
    (main : claim (hits d f) (hits e f) (M f)) :
    Minor.Side (light d) (light e) (f 0) (f 1) := by
  obtain ⟨two,three,all,⟨k,eq⟩⟩ := main
  have yes (i) := (recv f i).2 (all i)
  refine ⟨(counts d h (here f)).1 two,(counts e r (here f)).2.1 three,?_,?_,?_⟩
  · intro a b w ab
    obtain ⟨i,p⟩ := neighbor w ab
    exact (counts e r p).2.1 (yes i).1
  · intro a b w ab no
    obtain ⟨i,p⟩ := neighbor w ab
    have zero := not_not.mp (mt (counts d h p).2.2.mpr no)
    obtain ⟨j,o⟩ := (yes i).2.1 zero
    have m := (recv (child f i) j).1 o
    obtain ⟨far,diff⟩ := connected (f:=child f i) j
    refine ⟨_,_,diff,?_,fun u => (counts d h (here _)).2.2.mp u m⟩
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact far
    exact ⟨far.2.2.1,far.2.2.2,far.1,far.2.1⟩
  intro i j _ color
  have hi : 3 ≤ opposite (hits d f) := by
    generalize hits d f = s at two ⊢
    rcases two with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have same := ((yes k).2.2 (eq.symm ▸ hi)).trans eq
  have go (x : J) (p : light d x (f 0) (f 1)) :
      light d (x+2) (child f k 0) (child f k 1) := by
    apply (test d h (here _ ) _).mp
    rw [same]
    exact shiftPair ⟨hits d f,Nat.mod_lt _ (by decide : 0 < 16)⟩ x ((test d h (here _) x).mpr p)
  exact ⟨_,_,(connected (f:=f) k).1,go i color.1,go j color.2⟩

lemma returns (f : Order) (i : Fin 3) : child (child f i) i = f := by
  exact Equiv.ext fun x => congrArg f (twice i x)


/- The representative check applies to every orientation and every
ordering of the three complementary link pairs. -/
lemma localOfFinal (h : Legal d) (r : Legal e)
    (trn : ∀ f i, tr (mail d e f i) = mail d e (child f i) i)
    (fin : ∀ f, Final (rectRow (raw d f) (raw e f))) : Minor.Local (light d) (light e) := by
  have valid (f) : Cert (hits d f) (hits e f) (mail d e f) := result (fin f)
  have both (f : Order) (i : Fin 3) :=
    (valid (child f i)).2 i
  simp only [trn,returns] at both
  intro a b mix
  obtain ⟨_,_,_,_,_,_,_,_,_,ne,_⟩ := mix.1
  obtain ⟨f,rfl,rfl⟩ := findOrder ne
  rcases (valid f).1 ((counts d h (here f)).2.2.mp mix.1)
    ((counts e r (here f)).2.2.mp mix.2) with low|low
  · exact Or.inl (concludeSide h r (M:=fun g => A (mail d e g)) (fun g i => (both g i).1) low)
  exact Or.inr (concludeSide r h (M:=fun g => B (mail d e g)) (fun g i => (both g i).2) low)
end Octagon.Rows

namespace Octagon.Rows
open Color Color.Box Classical
variable {d e : Book}

lemma hubOn (u : Nat) (i : J) : (avail (outputs u)).testBit i.val = true ↔
    ∃ n : T, u.testBit n.val = true ∧ hub n = i := by
  change (((outputs u) >>> 52) % (2^4)).testBit i.val = true ↔ _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true i.isLt,Bool.true_and]
  simp only [outputs,gathered,(info_ok _ _).1]

lemma twoHubs (h : Legal d) (r : Sparse d) (f : Order) :
    ∃ i j : J, i ≠ j ∧ (∃ n : T, (table d f).testBit n.val = true ∧ hub n = i) ∧
      ∃ n : T, (table d f).testBit n.val = true ∧ hub n = j := by
  simp only [←hubOn]
  have z := r.two (f 0) (f 1) (f.injective.ne (by decide))
  obtain ⟨i,u,j,v,w⟩ := Finset.one_lt_card.mp z
  exact ⟨i,j,w,(lookup h i).mpr (Finset.mem_filter.mp u).2,(lookup h j).mpr (Finset.mem_filter.mp v).2⟩

noncomputable def pack (D : Choice) (s : Bool) :=
  gather (D s) (fun n => 1 <<< n.val)
lemma packAt (D : Choice) (s : Bool) (n : T) : (pack D s).testBit n.val = true ↔ D s n := by
  simp [pack,gathered,Nat.one_shiftLeft,Nat.testBit_two_pow,Fin.val_inj]
lemma matchBox {D : Choice} {q : Nat × Nat} (h : Inside D q) (s : Bool) :
    let x := if s then q.2 else q.1
    pack D s &&& x = pack D s ∧ avail (outputs (pack D s)) = avail (outputs x) := by
  intro x
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases t : (pack D s).testBit k = true
    · obtain ⟨n,u,v⟩ := (gathered _ _ _).mp t
      simp only [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at v
      have z : x.testBit k = true := by rw [show k = n.val by omega];exact h.1 s n u
      rw [t,z];rfl
    simp [t]
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases a : k < 4
  · let i : J := ⟨k,a⟩
    change (avail (outputs (pack D s))).testBit i.val = (avail (outputs x)).testBit i.val
    apply Bool.eq_iff_iff.mpr
    simp only [hubOn,packAt]
    constructor
    · rintro ⟨n,u,v⟩
      exact ⟨n,h.1 _ _ u,v⟩
    rintro ⟨n,u,v⟩
    rw [←v]
    exact h.2 _ _ u
  have bound (z : Nat) : (avail z).testBit k = false :=
    high (k:=4) (Nat.mod_lt _ (by decide)) (by omega)
  rw [bound,bound]

lemma shiftCross {g p l r u v} (h : Change g p l r u v)
    (t : ∀ i, Cross (avail l) (cell l i) ∧ Cross (avail r) (cell r i))
    (i : Fin 3) (s : Bool) :
    Cross (avail (if s then v else u)) (cell (if s then v else u) i) := by
  let L := if s ^^ flip g then r else l
  have eq : avail (if s then v else u) = perm4 (move g s) (avail L) := by
    have e := changed s g l r
    rw [←h.active] at e
    have a : avail u < 16 := Nat.mod_lt _ (by decide)
    have b : axis s (spokeSet u v) = avail (if s then v else u) := by
      cases s <;> simp [axis,spokeSet,joined,sideA,sideB] <;> omega
    exact b.symm.trans e
  have cr : Cross (avail L) (cell L (p i)) := by
    unfold L; split
    · exact (t _).2
    exact (t _).1
  unfold Cross
  rw [eq]
  intro two
  obtain ⟨x,y,a,b,c⟩ := cr (preserve g s (Nat.mod_lt _ (by decide)) two)
  have ex := (by decide +kernel : ∀ g s w, ∃ t, move g s t = w) g s
  obtain ⟨w,rfl⟩ := ex x
  obtain ⟨z,rfl⟩ := ex y
  refine ⟨w,z,?_,?_,?_⟩
  · rwa [(four _ _).2]
  · rwa [(four _ _).2]
  rwa [adjusted h]

lemma shiftShape : ∀ (g : Rot) (m : Fin 256), Shape.allowed.testBit m.val = true →
    Shape.allowed.testBit (flags g m.val) = true := by decide +kernel

lemma survey (rectangles : List (Nat × Nat)) (score : Score)
    (covers : ∀ D : Choice, Good D → Plentiful D →
      ∃ (g : Rot) (p : Fin 6) (q : Nat × Nat), q ∈ rectangles ∧ Inside (pull D g p) q)
    (descent : ∀ {x y a b : Nat}, (x,y) ∈ rectangles →
      a &&& x = a → b &&& y = b →
      avail (outputs a) = avail (outputs x) → avail (outputs b) = avail (outputs y) →
      Shape.allowed.testBit (coverSet (outputs a) (outputs b)) = true →
      (∀ i, Cross (avail (outputs a)) (cell (outputs a) i) ∧
        Cross (avail (outputs b)) (cell (outputs b) i)) →
      Descent score tr Final (outputs a) (outputs b))
    (h : Compatible d e) (l : Sparse d) (r : Sparse e)
    (u : Separate d) (v : Separate e) : Survey d e score := by
  intro f
  let D : Choice := fun s n => (if s then table e f else table d f).testBit n.val = true
  have good : Good D := fun n m x y => glue h n m x y
  have many : Plentiful D := by
    rintro (_|_)
    · exact twoHubs h.left l f
    exact twoHubs h.right r f
  obtain ⟨g,p,⟨x,y⟩,member,ok⟩ := covers D good many
  let T' := pack (pull D g p)
  have change : Change g (Color.side p) (raw d f) (raw e f)
      (outputs (T' false)) (outputs (T' true)) := by
    apply applyMove
    intro s n
    have e : (if s then T' true else T' false) = T' s := by cases s <;> rfl
    rw [e]
    exact Bool.eq_iff_iff.mpr (packAt _ _ _)
  refine ⟨_,_,_,_,change,descent member (matchBox ok false).1 (matchBox ok true).1
    (matchBox ok false).2 (matchBox ok true).2 ?_ ?_⟩
  · rw [change.colors]
    exact shiftShape g ⟨_,coverBound _ _⟩ (allow h)
  intro k
  have t := shiftCross change (fun i => ⟨cross h.left u l i,cross h.right v r i⟩) k
  exact ⟨t false,t true⟩

lemma inverse : OrbitInverse := fun g h =>
  ⟨prodRot h (invRot g),fun x y => cancel_flags g h,fun x y => cancel_rotate g h⟩
end Octagon.Rows
namespace Octagon.Rows.Grade
open Color

def once (f : Nat → List Nat) (i : Nat) :=
  Nat.casesOn (motive:=fun _ => List Nat) (Nat.add i 1) [] f
def combine (l r : List Nat) := l.flatMap (fun x => r.map (Nat.lor x))
def add (l : List Nat) (w : Nat) :=
  (l.map (Nat.lor w)).foldr (fun q v => if v.any (Nat.beq q) then v else q::v) l

lemma addAll (l : List Nat) (w : Nat) {z : Nat} (h : z ∈ l ∨ z ∈ l.map (Nat.lor w)) :
    z ∈ add l w := by
  unfold add
  generalize l.map (Nat.lor w) = r at *
  induction r with
  | nil => simpa using h
  | cons a r ih =>
    rw [List.foldr_cons]
    rcases (by simpa [or_left_comm,or_assoc] using h : z = a ∨ z ∈ l ∨ z ∈ r) with e|e
    · subst z
      split
      · rename_i b
        obtain ⟨x,m,p⟩ := List.any_eq_true.mp b
        rwa [show a=x from by simpa using p]
      exact List.mem_cons_self
    split
    · exact ih e
    exact List.mem_cons_of_mem _ (ih e)
def place (i : J) (t : Fin 15) : T := ⟨15*i.val+t.val,by omega⟩
def chunk (x : Nat) (i : J) := Nat.mod (Nat.shiftRight x (Nat.mul 15 i.val)) 32768
def making (i : J) (x : Nat) (s : List (Fin 15)) : List Nat :=
  s.foldr (fun t l => if (Nat.land x (Nat.shiftLeft 1 t.val)).beq 0 then l
                     else add l (info (place i t))) [0]
def pieces (i : J) (x : Nat) : List Nat :=

    (making i x (List.finRange 15)).filter (fun y => (x == 0) || !(y == 0))
def blocks (i : J) (x : Nat) := once (pieces i) (chunk x i)

lemma packedBits (x : Nat) (i : J) (t : Fin 15) :
    (chunk x i).testBit t.val = x.testBit (place i t).val := by
  change (((x >>> (15*i.val)) % 2^15).testBit t.val) = _
  rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true t.isLt,Bool.true_and]
  rfl
lemma bit (x k : Nat) : (Nat.land x (Nat.shiftLeft 1 k)).beq 0 = true ↔
    x.testBit k = false := by
  rw [Nat.beq_eq]
  change x &&& (1 <<< k) = 0 ↔ x.testBit k = false
  constructor
  · intro h
    simpa [Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow] using
      congrArg (fun z : Nat => z.testBit k) h
  intro h
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases e : j = k
  · simp [e,h,Nat.testBit_and]
  simp [Ne.symm e,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow]

def Reads (a : Nat) (i : J) (s : List (Fin 15)) (w : Nat) :=
  ∀ k, w.testBit k = true ↔ ∃ t ∈ s,
    a.testBit (place i t).val = true ∧ (info (place i t)).testBit k = true
lemma formed {a x : Nat} (l : a &&& x = a) (i : J) (s : List (Fin 15)) :
    ∃ w ∈ making i (chunk x i) s, Reads a i s w := by
  induction s with
  | nil => exact ⟨0,by simp [making],by simp [Reads]⟩
  | cons t s ih =>
    obtain ⟨w,m,h⟩ := ih
    simp only [making,List.foldr_cons] at m ⊢
    by_cases b : a.testBit (place i t).val = true
    · have r := congrArg (fun q : Nat => q.testBit (place i t).val) l
      simp only [Nat.testBit_and,b,Bool.true_and] at r
      rw [if_neg (by rw [bit,packedBits,r]; decide)]
      refine ⟨_,addAll _ _ (.inr (List.mem_map.mpr ⟨w,m,rfl⟩)),?_⟩
      intro k
      change ((info (place i t) ||| w).testBit k = true) ↔ _
      simp [Nat.testBit_or,h k,b]
    refine ⟨w,?_,?_⟩
    · split
      · exact m
      exact addAll _ _ (.inl m)
    intro k
    simp [h k,b]

lemma plane {a x : Nat} (l : a &&& x = a)
    (u : avail (outputs a) = avail (outputs x)) (i : J) :
    ∃ w ∈ blocks i x, ∀ k, w.testBit k = true ↔ ∃ n : T,
      a.testBit n.val = true ∧ (info n).testBit k = true ∧ hub n = i := by
  obtain ⟨w,m,h⟩ := formed l i (List.finRange 15)
  have f (k : Nat) : w.testBit k = true ↔ ∃ n : T,
      a.testBit n.val = true ∧ (info n).testBit k = true ∧ hub n = i := by
    rw [h]
    constructor
    · rintro ⟨t,_,p,r⟩
      exact ⟨place i t,p,r,Fin.ext (by simp [hub,place]; omega)⟩
    rintro ⟨n,p,r,e⟩
    let j : Fin 15 := ⟨n.val%15,by omega⟩
    have eq : place i j = n := by rw [←e]; apply Fin.ext; simp [place,hub,j];omega
    exact ⟨j,by simp,by rw [eq]; exact ⟨p,r⟩⟩
  refine ⟨w,?_,f⟩
  change w ∈ pieces i (chunk x i)
  apply List.mem_filter.mpr
  refine ⟨m,?_⟩
  by_cases z : w = 0
  · have eq : chunk x i = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      by_cases hk : k < 15
      · let j : Fin 15 := ⟨k,hk⟩
        rw [show k = j.val from rfl,packedBits]
        by_contra! h
        have av : (avail (outputs x)).testBit i.val = true :=
          (hubOn _ _).mpr ⟨place i j,by simpa using h,Fin.ext (by simp [hub,place];omega)⟩
        rw [←u,hubOn] at av
        obtain ⟨n,b,e⟩ := av
        have := (f _).mpr ⟨n,b,(info_ok n i).1.mpr e,e⟩
        simp [z] at this
      exact high (k:=15) (Nat.mod_lt _ (by decide)) (by omega)
    simp [eq]
  simp [z]

def cuts (f : Nat) := (0x33000000505060060000000009900a0a000000cc000000000000 >>> (16*f))%65536
def pass (w : Nat) :=
  let c := cuts (avail w)
  c == 0 || ((c &&& w != 0) && (c &&& (w >>> 16) != 0) && (c &&& (w >>> 32) != 0))
def pairs (i j : J) (x : Nat) := combine (blocks i x) (blocks j x)

/- Project each nonempty spoke block before combining the four blocks.
The membership proof below permits duplicate projections to be removed. -/
def choices (x : Nat) := (combine (pairs 0 1 x) (pairs 2 3 x)).filter pass

lemma passOf {w : Nat} (ge : ∀ i, Cross (avail w) (cell w i)) : pass w = true := by
  let f := avail w
  have sm : f < 16 := Nat.mod_lt _ (by decide)
  by_cases z : cuts f = 0
  · simp [pass,show cuts (avail w) = 0 from z]
  have a := (by unfold IsTwo;decide +kernel :
      ∀ g : Fin 16, cuts g.val ≠ 0 → IsTwo g.val ∧ ∀ i j : J,
        g.val.testBit i.val → ¬g.val.testBit j.val →
        (cuts g.val).testBit (4*i.val+j.val)) ⟨f,sm⟩ z
  have nz (i : Fin 3) : cuts f &&& (w >>> (16*i.val)) ≠ 0 := by
    obtain ⟨x,y,t,p,q⟩ := ge i a.1
    change ((w >>> (16*i.val))%2^16).testBit _ = true at q
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at q
    have e := a.2 x y t p
    have g : (cuts f &&& (w >>> (16*i.val))).testBit (4*x.val+y.val) = true := by
      rw [Nat.testBit_and,e,q.2];rfl
    intro k
    simp [k] at g
  simp only [pass,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne]
  right
  exact ⟨⟨nz 0,nz 1⟩,nz 2⟩

lemma combine_mem {a b : Nat} {l r : List Nat} (p : a ∈ l) (q : b ∈ r) :
    a ||| b ∈ combine l r := List.mem_flatMap.mpr ⟨a,p,List.mem_map.mpr ⟨b,q,rfl⟩⟩
lemma choice {a x : Nat} (l : a &&& x = a)
    (u : avail (outputs a) = avail (outputs x))
    (ge : ∀ i, Cross (avail (outputs a)) (cell (outputs a) i)) : outputs a ∈ choices x := by
  obtain ⟨s,m,c⟩ := plane l u 0
  obtain ⟨t,n,d⟩ := plane l u 1
  obtain ⟨r,o,e⟩ := plane l u 2
  obtain ⟨v,p,f⟩ := plane l u 3
  apply List.mem_filter.mpr
  refine ⟨?_,passOf ge⟩
  have eq : outputs a = (s ||| t) ||| (r ||| v) := by
    apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    simp only [outputs,gathered,Nat.testBit_or,Bool.or_eq_true,c,d,e,f]
    constructor
    · rintro ⟨i,b,z⟩
      rcases (by decide : ∀ i : J, (i=0 ∨ i=1) ∨ (i=2 ∨ i=3)) (hub i)
        with (h|h)|(h|h)
      · exact .inl (.inl ⟨i,b,z,h⟩)
      · exact .inl (.inr ⟨i,b,z,h⟩)
      · exact .inr (.inl ⟨i,b,z,h⟩)
      exact .inr (.inr ⟨i,b,z,h⟩)
    rintro ((⟨i,b,z,_⟩|⟨i,b,z,_⟩)|(⟨i,b,z,_⟩|⟨i,b,z,_⟩)) <;> exact ⟨i,b,z⟩
  rw [eq]
  exact combine_mem (combine_mem m n) (combine_mem o p)
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade

/- The tables provide witnesses. The definition of score uses their actual
values. All lookups used in the proof are checked in Lean. -/
def status0 : Nat := 0xd0002c000027b2a8200400f26cc0b43720300410822bca90500c2c4e8a930ce200c206240350105000000f203042807120040200082c3a20f03003103dc3e00c05c32a800048d3043a100f24f000f80c000430802ca6010c027c000080c09000a8cc46300c0c01ccf00b03308a2c300083edd714030610c3ac0180003c8529a421c0830258800000803c00600943042100b6068a1a0805040e4c0292ea84320fc0a0c00d3400a2230b020146507c000e0067436134c00000c003000182160000881e398203cec011030800200c4409018b9d211001021d1fc06000058c004c101008813000cc0440e8f837022d34bb00f024220b30320020c0080c4cfc471502c010319002120b0053086002001e064000c610060228006a00000c8c708040810b773024f0024293901c0001480200277f18c200c1c20c0cc0e08e2200332048d0421001c2c0807187033090588c59040282401208a6c4280490ad0020b200010000326260018b00fb1b2000081002800202040612341b04809820414c83000823414c420c080000a4d1f0800160002f0314081f43008c281814082440a10c20f8812064066020c0f0008470540340c400b0820a000054b78c680202480b00900400802800108114c3000052e0200f100235430000c0004bb0d20402e40c00f0320018000aa00c0c00c0000a000840046201c40440010804d10cd80402c2000024ccc3d08b023e000000cc804490cc0b23c9004d0847083cc2010080800bc85cd20000050438208181b44e000c10ec011203113325304dcc02443030f4040440cc4034c82088e0d004203d00007030c5881023008915080133002c10c0804fa0004c01803d0138208d010c1c81006000d0800310467807cd003710b38000860312f0830321827ca00888220394022020002601300b80200804c424808801140810214ac08d423000080e020c845b0074abd000558d300014400c080486d04cc800030104290e1f062240c3080ae2cc7311610d43300c004b38c0cd810200410004d030c0112a0200a445022101c1004800fd0100309600002818300c800038d00310003000c11414000131002ce4b08fe0040ee207b3023800cb830b00022702800f2e540b8d0b8200c4b8180c08000004c010e0003200c08738000001c02c1032002b000310181f323f220801858ce11c1000003000800e000c31cc0873851a0080011090cf5028c47c01301a020a060180830a0400c71220a0088c43510638302c043010100c009300440100050c00005003c20f040180030c108401b10081b711cb203c440000004c0c4e32b0f080dc018018421a0002019670c09300e808c40041475108488c3c880123b3092c0840000a0060c018030c403021cc0b80016090610950344280904000c51cc01b4c8000088c0847c4200c030e205300300097c2001888413080c4401800024c2131300000311800080000250340883338023c930122193c3004cc959200020108c40004810dc29000406c101106100c29028c330ca044018c000c03109216ec0030bcc30020050f9804591000342352e02421022020141c00b041080a9530c7c0276001ca40c60470cc3182000323b52002109005002c0011c389050881480018808c021832c0c0cc2010cb002121b2c04c4402428200048b302002c41030c032320012250232440400672080a1034e02c1033082220104003cd4040600cf140c00600c01000c80428c8000302cc02841ecc2f10f683093104f790f008080003b202334000002048000400000b0800b0b0000443040000002005083400f01c2041af200010c3d3800000231600371d3dc22e30103c00964dc04cd1002b00c0c2b04000218375080000404000028c01320481080004c004035885b808020101112c2c611e8d0047b1f811c800320401833105c00b06010202c62159d2c001710c0b44412054096c2840300e13242c13400134000933307930c4300d0503c3413102c0200c2701cf18332f3113041202004900040c000c478031711434310017aac0830a887c1d10524200413044bc372454c302800838a2000085ec0030f00a450fb013b0100642421c1242034500400070a312810c0008302a43130c0c0210a09c02000001004c0343c8c880008c2c02c1d018ea7df07020201cc1aa15200804b471147307001d85100922c034808c200700c0c03004848112041bac284dc406802d072002055c000cc30db400c0b011700c87300c036334013001801300800630c0880348200010cc0a20054804164022032402401009f24430033830e0801a000430c0a000000d04022000000cc12033690305e22008102004e43ccd0f3200eb3044543118c0004253010c908000f0a20b9000620c620731302230c48922c02430400a068c080788c55c1c340b020880e044803d914c3e340100023a2001000c400330414c4ce202403a52008134d0033823cc1040800c004083280010040431620c14084100e200000c23200c8741a0f00c020440844220020c2030030023c100b367c442333008688030134030100230328001007e817000c19cc204330007c00300437a08b0c020003c5000048000053e1c007114120d8e034020a60040e0c8e47200302c08ba321002f02c813470020910001c22340882001c9c0084db84d4f1210c0030008081305049073800300fc08658c40018000a28810401144304cd7802013891c02c30c00208d6b00291c335c110003600001020c0300028030344001106000328003f00000304c0e823004000080020003b8218000c6046cbd042030804b2f132006c31203121000230004004200a080020bc37c1c00c0203400300280cca102025c040a00234853e00023200230a030145016c0c81022108a0b1080288003c80c09180130d0080020068e2600000004404c84030800c0000300011a1053000c0cc0c07c2410030800c9c00c204420d00e02002e4f88c00aca00020f3503080025124ae211030020319000004008800103100588451807d00d010c1030234602f130433030e0348008c14c22dda4020120040f000000c108004128c0201007d10040c680cc00130a300c84080d0404002c04c0041000000430032304302a3a302088808b0000c82052809035885070b000b2230470214048402a322100034205930720520a080a18880542390013021c0d2f613401300d894081c8040112084340008513c0402118a00080c90013345102030281004402870f0890792212001000e09101058070001c4160350080c0800c013b03035c910c00205c00c00c313f0cc1520750240f4f0f1b43c348421303041200028582108004b240c0000c1b2110000031c1003c8c00e8750000003810840038c1f081290223100c21c5605020507c20c38070f0200c2064f1461000003040cc61085100a3c4000071034c0d2100183b320851e00444000c8104380101203009003420e1828f16038a0402c800021500001140408c0250f08cc6220cc0fc0000080f14830cc82c8300080c04440cc0c0b02fec0405788030003c612020400c11c030c020385cb7300d1a08f3ac300a032cc310000c0d430c020c00d253c8202050c03d2320c32290808200301328010900000fa0f80000e0130d0c080020c880d30c40b728002510803b06c00428f0000202c0ccb0bc005806021cce8780840aa0e00c802002008400868010072000c8032000140434017440730c80f0ec40f32c040203200042000a002502020800843d53703303170804363c064224000a4002b010d00200840e017080de10031500ba0f000650e0243c3174c4dc1d0e1188000302c712003a07d10c020f6cfc10a1110004503300001223300f1d048c043c14883049000000cb1020830f841800400016200a034038cc0040200d3c90a02a07b80408067cfb0050000222621d0d0026010030b000f00ab44401404300bd5508c0064408000c2000803099c8374a412c4e00808c2010c13c13010010110ac7f300cc1007a09cc03704880540201138501f4036c5cecf2018000240c4c00d8c0120830011700b3003300e28c803a0030e1000005105d00273d9e8150180003204011e14021c8000103841cd9000000133a530921460800034203700c01c860412042c600e052a2000fc0201441b0cba3a1c00024cd88003c803029dd3183ccc10c2c8282001c0400a8008000d3800dc1c09c03bb38210381800401f5000040029948c8001198188270080090300080855c04011031e200b0c300081b0081004822001c04800c2d12094030018520424028c03f40394c104500d0720410005300c330acce1100300fbb2a04020471000e40d50013084088002a1209320c0c0c4100c040a104910103900038281f3000d832c01020090088140320024740a41f98022b62004008c62012600c44390440040802803a000b032c4cd0540b8038548f30020cf20805040b8c0c3c02031c320e302c3000cc8c643c2f0000819930402c0400f00900000180e012f1140264204f100002b0cc33c2a0230121c134048208010d080c24c412030c088800d22b0e34d0500010082c1c02385812000604005f8c14c04314d400f0a0bc23143b300109c00838c43c80404c04c40a328322710539134d087001c10c08008300ee74d00107028800128c4cb441018844376000c06ccbb0030090060d00400000030c61e40d00420102792311312131300422000001b90a8ac0b1003703171b18200044e2cad21008c0200d803100004970c8a08c13010052a030c284d00838830b02043082103003d345180ae2803ce0c00e44700f80070c0209ccc20028131300ca8c0943131003020c11a8120040232000040040010580307fd1090300031b3541480de880312f09cc00154a03c50e3e005a85886220dcf001300e81dc007c10b308c04880ae0600045889024420b1215c30204400c43920c20802408004c0d300dc000b110c080000100d800311034780e40081d00bc03009000d32800aa1084443987310c32007c0220044cd0d0002017041884000a3001082000b0100c3037440bcc020a0c24205021800032b8110e0904f050080c00cb91001045c01bc100200e3d50f0fd804740349e4302e3022631240f80200000137020dc08220a0f0171008cc0cb002837f02f500200b24001c0c7e000303204a4c5c60a032013823a06d092cc9f010020f3020c8323822810db031c080a02c0082020081a00004018c48360d8802000f320000d2208ccbd40226000710c00e030c3d422034b7081340304101dc0c0260323c804708cc81403004107715007020041723412c1044d3770302002f029230e2070c09334032e420040020e000230246c18a13cb018f97f340c004049400c00043008bf254d3c211c30000034008804102cd3e4400083143af2408f000801805138400201b30ca0c34e21e0040004000031d40a02152c040c0d1c008c0840003408003c505802c020460353132b3c054c0354820402001f8100903702810200030700605324b1470003a00080c330c00002428a44c9cf34041342400002901c200c68013a02c30005b10800124c0b0b83c8910c021600000c0c003003c2c4400064a0c248100031404e714fc03041804e000145440d72c5a00c4b802c30880d440908318282c140c01f21400b93f0100530c301001c010c1823024304044e0840310203100a8f04c40e0c193b403cc1282483002281c000018b008084fc0bbc0c
def status1 : Nat := 0x8344737d4931f0104190c9711807c041f0927e30c7427a02ae2094745ddad08a4105ba17e258a52300b376ce1d70f7bf58430c28f006cacc84028f0481643c0900c463033d00263bc475d2bc0080308745a4b21f03cd81a8034090d6a4099751bdd8732d300c8d0cd0302208026b084b813f355420e5ccef348fa82c0401a1f8424088ca0208159aca4fc8212ce10a543bb77001c38b69b2c030eac2b08c38a667109880300dda483b0210f0d884b32c00c240c422c6a80633068280d47d80c8882c6ef38aff0de42c24e240130526cff20833710b428eed5ee4a25cfcc9e231700376783bfec07d81009780a090d047ce8941b37303f37d0cf0e0810c0c2ce0d8f10882030ed71564f8120c5430ef26d512810446018460990e8a5a00029c9c947403c1012484613ec00110b0a6d010e18100c89600a8071a064787f9c9f2f1b3d0f37091512331d0ce2382fdc6782b42c101196168ec2c310237b8dcc9e0225190e207ac3d213103430260a9a80c08d03b8d65f7000421c15183704eb3c062e58fef0dcad28c103c9077c233f019322428c02142f80888c79520e03782104025aa6713b0afec0ac22080301f1d048151d6a70ef2c01c1f019380038a0b0006e5d98835248abc200720e03b99d9364e01e44d252402dc72a888384440425c6d0dc4e11871828f834dbc45094738404078314430264fe016d020195093a6fd157919c16c30b6c95609032c708a160901c945455205b4878cc27bb313ff6a74014c899d898c00c1384bc998e0b1a07421c854021014ce12980c84c03249464860b27fbc3a84712c41090e2d0e0c88706294c11f692afd188086d740f3000939092402e00d8cb3106a0302481003295302e3740724308b864016481f0421c3315d9db18f5205b8e1d320c40009cf4544efcd221ad36a00ff8eff022a700000800008852c036c3540806803a77131c407a90005828c0c346ad03e6b080c6f07cddf418e9446ac5055ab403e20891f180b4580113289e8c6d0b1bc7d089325493881a00d0231d808ae1020021cb21291c3bec491810c043380cf03100a12274fea08071a820e83a0f0818da80c8cb40c1f90d300023817393048c00038a24e23189c8340cc83337eed6130b6f012e4d3b63f4217806be4e01cf5d06e74f3f94000a6d4092061122691004ff5203884deec0c20bf1803920dc10a23c43201796208b9040f201d544885f812f0f901414282831489690ce00093561f244001663e514252028df96cb87f244280c30081a6cca019400239337c4f108e103d0cdb00f631400c1050302351793b89800e203c9c31b20c000f6d52510438c0e9004f40205232b2c390c35641930690efa13cb5fc00255d26ac20311c1b43db1d20411e8dd23200df82134090180a88dc3090f2c2c3c19b40414c766980485a183b001c12c0380254073d49190f0e64ff25806152004c0f0ba00a41043cd346000521e9a00c34a85c1239f400e860830c475f434fb832500c80c8cf50a913e02105fdc7b3e0a320f004800ecd99100440f0c9e9aae052d0b5340109c0326c68828145c6c2051a024d384217940044c153d54cc4e180dcd0023b9204170f104ebb3c401642e4808662132480ad002d03840f301ea203c8094d8e1f00c82c9220fa770c4f802002f80074113222e920604e50f8002802391000c81c2dcccc2ce003050a2499982834b081b64dbaea4029a02d2b430900d8ead45a01f310d62f57d4c8011324c02846388923ca090850f2202300ccec2daa124b8cfcb0b2903880d1b222df03c23041190180d20e1870001337c27b20a08003202340efc054b084c40883cf335c244716c600004c070a1d1833542163f7063c8dcc30a00c424264c36b0d3a01c5c44a10a83085a43040833a000b000a4d408640f27a1012b060160c00462c43133a9830207cf192cca382a01c0040c438404cef38980e120f2c08cdf04a02023c1210f74c0000c8632130b6802b423b14c3e0403cc4e1ba73bc000c30de0a23490824c2974ca42cd028b076b7106e0d8e1660044e0f523040448ca8008871a04c17180b60091202e00503518abf3d8d23207fc149d1204fc012326ef408670039adc864c5251e0c450913f1348c22040870bc092c0920288d2f8a3409030d720cb4c0036eb3a016b003f04096df8430763c6870071800e300813c52c8d000181ccf4f033a4ac501c2018686dacca68c22d4391d306c4a024210a0a3c3ce35042444733260c08812001380040800403e35000053429c9e3c1ac2f28720f5c8a4d10381290830b855058c01e54a865722908f9812091fca1d3f36e98609cc10042128f4081804005ac1c007308a447805e93a3802ea692608123188472020dcc53036130caa4cc22b2c889308ae0c04e08844020502ea300ce070a1860fd3d0fe30335b73f1002203e438fe00040c002d205102c5c8f400cc61ba90423112ef83002687bc6b0d430d385f01cec01c6c0ff22684c6b43c42c44410013c6097b181020cec70f106b31009c0ca240c8a8f02d28000e447f42ab7852f9130302b021a22fb0fc3bc9dc4186a4805ac6d466ac6e0c0cd20821300240c8e1724e05209c0720a20c81f4000c1bd135850305df4fc26001530240810a2015707c5204c41520af479b1c14c5088010aff14c411da00b173320066450083304550f20de3cb00010c3019882045802b8b08190041e0500c918404d101160898f2c049802a7cbc3a9998034a101a5b3c4c241429891b8c04bdbc20200a02c40018440382006880800529c254264f09d850cd0adc3683b571cc80308f9fc203fe0c802a801b18c4aa0809b840b74c050920350d00120a42c003fc04830022380c071c4500cc344000900020330e05028dc810f4b23032c1002c38808f0f8cc27808080c30b0cb060070220a0401261665000c6505e164220301c3f0231584007c0016008fd100d90c840000400e020c0c3a005330013001d00809c04407003282c9800c8c4c34032cffcf1eadcc4043f2408000c0000c1a0c4002801960440f60900502010c9d4a044b01d30d437c1812166001c82b4d31430500300d00010327c132307103c4700009802004101c10bc34e8281c85b00c6101c040000010cbb003c02d2080c8843000160cdc0801ba20014fcd5d008300420d4134dc10ad0f03d3c408880c483c1813cc8c81cc33420a3030a1e0c0c33cef403c0c3ac05203233030448c3f04231a654c5c101a40800011723500186f03941005c0501a42022073003100083b3403630920026c81090ba88006a14b003000885cde014cc42143c0326813f2c0061023281430c100059143023f8401c1020300d102034b153007460302080c71002440cacb8d9842417010358238800020082530032722002002030345c32c320704c8000cc12814053908432920a0c405d80438013c5317100fc50300728f0ebc037d03131f82f101187c20024089c419c32c104803c432c00020ae3715064c08027c404e02f00204001f00268283800208000b30c419e3220020000003330e30c0510ec070c00d00040a02c0200414b009c90e80293200532828011392131d3027000708b65110c1910904bd201209c7c07cb2fab00373223e24305030c1140a90d925a1c0022c80105dc4314080066800521ba4e33e1c1c0fc04210c325282000a3611100010088ac44c20003c0f20001c1df81e5000c90404bc0ecfc00005240308d053044033040c13e0c0104f1c45860f010e0c3333838b407004250084003d00c01022cc8bc4c0c04009a7320049210c880003cc002000b0310c0024b862c44832000e28007001040b21cec3401038d25c0440800cc02750052041ec7cc00d24400108f30fcc402c42000435280cc0eb404cb014c01e8011c00848500480957380a2433ccb22801f0c84314c027280c08f10283401c1f3102804803004c8b2008c1a1208cc20c01800040181041344342f04ab024035690fc2101c40c410200f319002200214002612040108fc2a9d1e44cc45400cb3d0407408b00042440014638c0009410850c004fa000006404340c22b009007808018cd3040010283c03cbc041c12014a01d808313c3e0002df9121082fa59f130600109238011081000196564d00367000110c8f720b0003100206c84f00258043a12120933008a3000ac401000142c0c30006480024290e8faac40013c6108c34b9080038403bcec53c20028010c003008490e72421d6c70b7470c060c04a003020319f0804f2430430400c170040e00202a070c01f400882d0006000000cc0040c080c88002264340c585e0020602282680dc3520220080403244c80c110fc1c0483c05159030013003cc00982513c0e0ac003041020004bc104d3bd00224014110090d8c02300303063047433748080b0019040b008000fc0101035833b38505780c1fa810145bb0788700bc038303150830120d44062400814a80c031080000b201002281008c006e1080c0004142205c34343424dc00805c018480180c038201347cd30d00f48110810124423002b203183000000000820c4008eb0b09004c40327060487a8c3c14068e0114000090000c30b4a003f2743b5e8831e110ba04504b4204c82c4f0c408080ff280010cd45709c002034b0047300889108760ac0066d3010203ebc402f00f280a00f10e928000c66730030000d32f300c4010104b02440343f90408d27d0e80f6320032f100c0e030c1185810344a2021cc448a0012c042c0043302c0020c1d0020208f01100088643f2ab0cced089152000eb08bbbafc032002e0f00004200329c1c0706604200c80044c0374022a73583009900042c40e01c840c10001450103358c048002200a0204000c010374ac00421d38009534217f1c0c2000241f5928efcc40160040453a38060200000f3e00002702cc3018305111402ce00304e000130820120b340000909aa9fd11c42000338308403206000800c008c40c01024010a4141078002850205513f50c010c0820c201922032fd4f93084000011d080100d12710c00a210d00490d20440c0a00ce388314202bd3084400298007dd34244be1240ca500300561c000902099c024d31007420810d439430207b10b30356123c60000c0073644940049eb2fef000c557209cc0c05c1c14603c0418a200ec004c021af2258610034340b002c9900733440a0803483c82046231481330060000040c0c58070d1401c80f32830f70304024007b6002b50a8ad080c0816200010431c12308810240022c33c0b000c2250f0cbf0035904004c2020e003c40804c030000344823f33eb33701a124d41a70420ad5209c8409a090cf68020000000c000618008000c000003a11789818143084c11c323041305c21095f10c041700817141a13270303040803c0a13c038170d013342208c040a3420c280c0e140ca410398610280104a0000ac490c0b83020b00000908c34080e00201803040026633347c240c572234007ec1314b60004000b0c6c00f04000280e3f400c38d10fe71230030014e0c1cc0e404004130f0ad000c04813310f2061063c8810403c01202008888f0c3001048109020300021098c4008e8000c0030e12c0872c324cc00bce1004a34ec06011800cdab340001c1144290423017020207825480e100c0100a0ab9020100c0cf8008910d0de02088080e4402304080900e02e240400c0140010c20cc40304f143034c0103c9f18c601d020e0818accee70882
def status2 : Nat := 0xc23cda00c50fb0d4429cf20a3812804c61de496b04fb2191b7580e4b3bcba2608072158b4fcd028ccb42c0956d47b45ae03e395418d00c30b48825f02043f8e5071c5504571d4f63a84448e35a9cc643d254808b66f349c920b2a822108c0c8a10830092a0b9200b51c461ccd10910c24906d412ec313aa45906017301214810f961c3cecd28e6679add4b113bb2d684f9dafd57a93bfa079c3a20514623e7f2f80b10303a835d4144b5640df7027ce787db91726d801b08214310c88224a6c7a183d2b0435f72c9dd8827ec44029ebbd605042111acf3080a0a83a877a8a4b303c25b18010d2808aac76c4c032b4f43e1453349b064f13403f35ba7005d5a5e848258551a4154182ba35813c3e85ed17fd1c8048bf7d0369328cb46680b83c96ea5af92e94273c8f4e575c8b911aa1d30cfe03eaa03ac4bc539066bba22488868704dd71518359c024d7900d00be62e221d1084a8201d8346032b0888970bfec945ca8189a1893cb07d8fda14b83e05c3a48a88030770e636f8d0eac27f037ba268c59a8931edc77fa356b7174df7b90d50e549c1238aea5d19bf69b760c4c3737f8fdb412007200c8c3108406d09b12236b8911cd26021839715994395de718c0e66afce02c91fec38c67182f415e42a3c03b6c5940047082f7675aba41cc0691d26267bc840bc4c50c4c2ae50d0215e30644e60ef8310f7c3ae03111ab762a4380294728392ad1f6801508f84480f96a2233c070442488447524fa7cfaa82001308458b0c0c524a64e722320c5420c8a7cc36018e2c0d8288660bfe3d313159c7b5f4802901981a32afe0d47261540094655548f1599695198f3e9790f9c50101c6026236434ccdbb8b472eec11f2788c44b20e04cb7d50d636cca0c1a1014c54d6a85e07cd243600dfe23fd4b05724c68c02c9a12bd131de3304a84792b84952b4090a08d514ccb414c41c8d191040af42888c43ec0cac4cf89798116c006f0000a0bf948d800ec48cb3c10f16408aba620c708f2987dd35a144087b4c00820a8340580010698846b38144e10c042dcd8c04b409c4a0cad10b5cb91020cc2cf8c83c3414d3131c1a34c248cadbc34faf4f02935115c82cef0cbf75173445580904d07c605b418667d56028933816cdc3999b80b341e4000c802177f286dd896fb057f0ba51c37e494ea700c9000d0110122c048b4c32f095a4e050239a811a80b4dc0968c12c8a48588030592208d979a6800041eca402626c30ea4560b0d3a948601e60355740088822b241f4e10f14a2f8218406a50194db204b06924cb0058c54cd3d4323e643d9681f62e53cba02080c6e6a6ebe5b93287c2554844fc090ade8294ff00abe181050827be4cdcb0ffc3f000650d4f08590711889d2435b98001c86740810a65144bdc1f3829ad00440ed05121bfa047ee21ca0972e391c24e07c43ca2e4d70aa0982618120040808a365db95d423e2a5fbc1e07ba49781e5990028adb304fb11cfb3fd70b485cd0294f7c7e3003d1c010f36cd5a14808ae0b4340523d528005c4c2d6b4da09372857f03c6708452631546d93f2e611ea05c0c053e1a0c424ec6687f6c40048cf3dc873b770fe067402dc81123deaccee050cee81c63b4d04598c512008002444788bf589073ea702ab30cf6118e7e8c9532753b0b420039c518e402680e086bb14c501501004c8870332437904d18192ba1612f9794ae1c04352242ca8613542f3a2fcc0a3a211d5e006273008dcfcc80c2908fe8c5619fc00614c14b61840f68ab04b030cab03c135803036528700b62eefa4ccd527f2caf296f02dd330d0c5b0d6c9e78050b8b82910600541dfba740715e6e00a4b31460c04274aaf052f882d9828061b09d09113c401046e188711b7c720b290c09108ad3324010700ec44ece14fb04363557e22507934cae4156c11afc8bc743d1008300807e1235a32b74145a42a145309c044b00f843dd39b302806cd5cc3a2fa410094a42c121046a5f0100e3c828f1190144a3216731d8410331d2b76768068053663025630800608808a4be0c005c05c4850708f42564bb407602dfb4725e9543c74c0f3e74c320d2a31046830e4085004028541142154d1210700e09123955d6e9782e0c6b352d88d8ccac06a81854937424acb89460ec2f9d7de0f13213c56ab4916f1fd10d9f2f20a858008441d850a149eb809538a736694760c55a3150348101033de24a23f174e5db95c349c6b93ecc0020ca282c33338d8efa3516bd2a1071529a0dc30807b4bcf724873cafe6412f010a3f260738183638139b121c0063f436ec1c844726d3f0ec6b6158c2f420207a263045e40c9282360830690016d008c406c268000853d01f7ac3d08e107c273038fd51cff00dc48a21b01f1c895960c3ca5405e27c6117189317b2a81c174a0ec14430d24ce63c41b0bc12208820830d229600178d700c450f2212cbb50d77580ffe2c50c349b099c3f0443480c72900882c9220c1c600be07f030d10e9610c809a637cbd20381bbc26c53c03a7295c8cb8d070e6ce35213c21234990b1ce009002d83f380a93d0c2cc499081fcdf4b83c855f0da2ac53aa0bdced088305ce9fb21d9684115088330924a1dc061be69ad391a91d620a40f11f9aca88e403e1105304d82a335366041303c2d90767769ae9e3038eb2d030c89b20404341a073b0e8d4dc73b308a8de644685d21b928308873724c23d50d013f2caca23555e89680e96408e40f2198703a0046df07080d782023c0207e045e91d177011d4860413b234a0357a558765460189903040215bcd05b4d09804d328f17d461842e134ca7f8e8063c9b521921801047047792b1103a843c2b080137b68245804e16e474341020d032001ce09308f10b00c8872cbde31c77e14143d9cc02283e0eef94a01cc3bd00028410602035bf74b1800a013000f144d2a491f817b02640672becdc09cb3284e17c7193010a1e190dc2e172de85b115e029f221da01f4582391d19a80009c709236040da0b20e6e0136a9a005b942227b92eb4b1684d33483fb9c11f020ebf476ecb948c3fe87e5ab8d01903e2a29c2204d42878503ca889680b34742032db2eb410921c352ab034c9cc4f07701d932470067030c106f684103a2cc7c0c0e6f022c6017c4684120f15e080cc8b64a60c048a4255f2f09222f72c04dc71795102cf7cd1f08c338fe6042be2400981410f00064a6cf914242f81270f841327c92391c620e088051f002491250474702086046c720ad401c8a40683089b01f460dd6d49e7525b031040d754332a1740eb388c17c800c88ce514ffe827d3edf265934caae914001e39e6f81e1204b6640c1b522fc3e600365105c7010cc40b0905d92c018fcd1489d11e3bf6b3e352e5621790e30040e0700629b303b924c2423218dc94572c1844b17b85a47fbb214ff20c1b691bbad08041034f1212458618c0449f025c3a51a1700c08e0a89d449c5a560645c80bc3a68f66004ae3ed80422f814456e0e480b035e027970b90d486c56040e8227264282584f608a851ac2e4dfc3be783a57fa71819c1039c5bf0c2794254c9be12e3c54f20166a2fd21ce19949d14c1026914a24e10b036f106fe0c4436a0b122023892853d9642052ffc0e1e8500c05589e68b904940b7385c0620b2060603ff3843583d4f1002390d1ddb0978aba572f171cea0ab08e1c05e303c0134ad11b334ef75ff28e882be98525400c05cf360e0d40af45785bf031cec4fa4c4d916446000988c9071ed3f4b050cae3409eeb274c00c8d093c9b28b38f0d942bac28b0c0cf62031f0e77c8eb0a52e625b640d484a95a0a5e9e03a86070cb0da4f05e1ee4347c102835ec412e273ca038b355e310e565c98cfbc3c633a244c1d1264282972318870583037c7971fc3b0e1511304f4506c5c02171248a8214c999038f133fec240027bc3a020e32d3c3d047a805d994d90409f06c12244c40182d227cc457b1c3e03840c23e0022092a9d32285212091cf0d2488478529a7870c008013dd66779325532e4445a0404e4b0e092c2cb35cd4824903193100f511380a7107345232138c20522dcac46443345b90a886ab8843f000544efc738fa814dec903eaf7c08eb00cce81194080a82372c488248838c60dfc9923d5b77c01068cb802a70e7c4b581271851f016c040604000c62323ba2dbe3bafa0142131615675cf02de280898410897c93590bc8360c2d893254e2030c017b82a02198678c7500d137fd8841b86e6f3eb346b7930700fd1ca37ca4849486e0e0474b832201c00120627660af4fc1609b005ceb020214034022ae0bfe3537115067c878572e31a8813a025401c8427a088b027079409a3035ccddc0680c01fcccb5af8133747506d33040cc88b4531d3083194f04c40106b000f06c800c2520000c5d717f7d4d23404612f6ccae88014860c6b22ca94040082389a9bc1420499c00c0452b04cc6c9092c32cf7b7f1109e216435045820241e3a18b1a8a4078c061335dd0a353084c2a2701241b540712400376d00081ba30a11c18342ec109406200e9267a385555241f22690c0f8704e009c4d3df70844102a5f31ce092d48a1210901b98308ec02958eb0d19f221824c55ce14239014e0132d33f447cc7096ac283273b4d01c583001010470fe0c1001fba118a3d66c4d6cd2e14437032c0494a307f0e5d2b2c736810b634d7712e21c00d2609b58c81e210245110b41312327148c8c81c1c010bf232cc225305ad100ccaed3c836f39fa482f6451c505dae6306642ae60fc0182cf094134c16f0e0ef00cdae310433a4059c4c12530bbf818566c928b0dc3b591a0e63553263417501508548044830080b11044961898160162323f8a868604bc40e9414cca2e4e582aeb25470e6f0014214c00886d790d0aad10104184da694820328058020f6c445121859247027864a22815096b7250c8208742cc724644024ec8f5c440303e104540d09046ca8d62e5644332f7091a1ff61d4a1c6f2177b305ef930c020cc22b047509e07d572403a52e45d57b9209e65a03082f9461dd6dec0fc13088ac74202ebd3043850425324f112107c3b23d1c08321c60a795be62001038d394404989d822f2487ce730c8184b338131220877b3e44a45c7742ab5c00b11a0f216947413184408a97acf0aec1f38840578c58a6d8093da33150213321888cc32b1cc3811c480404230268d1e4e4cbee0c40764430a0888b01d45578434298b30cd0008e054e881a1b27082721c73e63c2d04200e0d5142d91d837772ccd0c05053dec0693e274b0305bb435ac2008c4506e1eb1d05855a09b38ec9c9c8034203797512b7b0b34004735d08c1511b318ec0f3e66d722b2647068c475d9601c94827825514881c848b2afa3503b06259a9084801e5f121c0f20219de3882570dc004a3e8116a10a412460106780f4231a0ad4c398680a100c0ac443b10617010ea004044ca4a74f1f239000c010fd324cac1155446c1875bc4d00445c8c52bb851824c00c2080cd861836f1d90ec4783400c3824f04cc279aa46c182f42dee04158025260cf0fd805d7985620e0ad15cfb2410e000dfbe8fdd17200d4a333900847b0313761199df47d30449a7ca88b0c62c790c5d33c50206e400970141acbea79071503100f623814e4f0b2c3340082c05087b3300700b378e2e685a8413801b6103e08280c52001002e0e3184605ef8cf109881377cf444cc03830d06856f918d86c716fe2c0c14
def status (m : Nat) := Nat.mod (Nat.xor (Nat.shiftRight status0 (Nat.mul 2 (Nat.shiftRight (Nat.mod (Nat.mul m 421212525) 4294967296) 18))) (Nat.xor (Nat.shiftRight status1 (Nat.mul 2 (Nat.shiftRight (Nat.mod (Nat.mul m 128145277) 4294967296) 18))) (Nat.shiftRight status2 (Nat.mul 2 (Nat.shiftRight (Nat.mod (Nat.mul m 4037805561) 4294967296) 18))))) 4
def head0 : Nat := 0x2668000000012c600000000748fdc6000000000030001b2bc66c8000000000025360000994200000000af1c9120001314248300000000000000000000000000000000000000000202df98400000000000000179a670c00000000000000000008f9200005a92c0100008103164b6da000000000001e40478e5f4c00026fbbaf80000b688000000000000000b91000066c72b90000000000000003f1a483c00000003f5100000001c20d4b8000000037acf33605fe0000000000000000000000563381c6ecdc00001820000000000000000000000000000000000000000000000000000270c800000000000000000020b0000000032e300000003158a2fee90400012b28000000114bc0000000a5f3df240000000335e000000000000000b88c000000000000000000000015d8000000000000001f3580000000000141100000000e36b7cc3c2600005d9af764000739c00000000000000000008f47150ba1b0000000000000006086fee0ee00000000000000001d5240860000000000000006781b48800000000000000000000000003da51de3aa34daa659a8000b862000000057a25db798ec81d3d2928140000000000000000002dec6e0f18460000000000000003dc356900000000000000023315e400001b808000000000000005119000000000002caa74a4000000000000001b24c0000000a77892e9b1180000000000000036f8000000000000000017400000003d8b0000aed8000000041c0000279f000000007af00003fe10000000000032631c781140000204f00003d23c5d800000002d21f120000000000000000000000000024080000000000000000000eadb60e6fc18000000067200002c1c0000a0f000027e400009696d8080000000000000000008603c420000000000000000000000087660000000034f4c92000000000000000a54c000000073302c28000116100000003360000089e4000000034cd5f5600000000161000000000000000456f8a28000300800000000cd096d90000000000000005a160000000000059b20000000000000014b7682c0000e5c40000000000000004c200000000c47efb7800000008d7c000000000000000000067c00000000000000000000000000000000000000000000004e10000b8643540000000118bd93c38d8b8122b68000000000000000000000000014e714698000000107e400000005ff200012485419000003887a8000000000001124800016d8d3f4dab8000000000000005af100000000000000021b10ae1d5380000000000000000001d3aaf8000000000000000267800005bc00000aa0cc3a75240000d808000000000000006c92000000000000000000171600000000000000000001130000000017838000000000007e08000219823f40000000afc000000000000000000014f9574e2aa20000830800000000954000469d000000000004b516a0000000007b4700000000e4c000000000000000188a00000002036800000000001229b4c10001718c0000000000131c346ee0e10000d4b400000000000000229880000000000000000000000000000007832da60000000427b000000000000000000000000000000e73a0000000000000014c03e4d0000000185810da0dca75900000000568900000003902e2c098f000000000000000130e6a2b000000000000000000000000000000395392c4000098e0000000000000000000000000033a1000000000002dc4800029ecd6dea1800000001b0affccc1d9000060480000000ccb00000000000000000000df6800000000002b650000b81200000005da70000b697c2c34c3547c0000000000000008e44ef74ed3000000033969d1500000000000000003b07885898800044a000000000000000000010aed8810000963c73d00000001e58400000008b51f6bfe940000e3a000000000f2a000000000000cd80000000000042ddac820000000000074fc07a4eff8000ef06000226d000000000001d8ddb580000d76a2417d380000000000000000000000000015c1000071a381d0000000000000000000449a00000000000d7a600020688000814600018268000f0ec0001a04800000000001d00acec00000000bf0a37997a3bafc0006de2bd20583000030ca46f00000000516b00000000f5cc2eb00000000000000088a20000000790e00000003b2d00000000000000023b50000000000000000000296800029219d3200000000000000010168e480000000000000039d0b48e00000002a194fc200027b60000000000000000000c5e40002710800000000000e09800000014340000000000018706f74e7fbd19b36c00002f01000000000000e980000ac9b3590000abca000211f8b69166645300000000573a000299a00000001a810000000000000000000000000000000b094259000000000000000000092828fd00000000000000055aa407000000004d290000adac0007ede21b3bea52ea0000715e00000000e7800000000304f445000000000000000000000000001c5a00015da8000505903bce2928a8f2940001964c26e800000000003d4c80000000000000000000000b3330ccbbd20000000000000000001b7a7a4000000000000000008cd0000000000000000000000000000000000ba90000405848d200000000000e9932b3d2a200000000000000000006a500002a40582c5f39e5c8000000000000003a6c80000001f64a499000000000000000176200007e7000000001b240002e5c8000b7e200012ec795d00000000000000000000000dc22aca0000000000021aa904e7b8800000000000e4380002f8f0000000000070f30000000000000000000000115880003d480000000000000000003374800029a0000000000000a1a00000000000d382000254c9778eb740000b78d15800018bc51198000000000032e0000000006b2800014f9000000019b6e56600015b780000000fe4000013dada4900016c840000000000000000002023a5233b98000326800007c400005452000000000000ad800009cfb40c0000000000000000000f9b0e1c8e188000f6c089a3ac580000000522800051d90001eb010530000000000009e3c2e20b637f2570d00004d2e7a1fdc380000000000022c80000000000000000000000000235880000000000008b4872f7ac0000000203c000000035a5bc3b0a96000000000000000000000019e989220003971eeb70000000158c00003d3b93e383f4f2200000000000000000000e11c8b800000000001c28000048407de4000273f000081f3d538000000187fc0005e54000000000000000000087440005f08000156c40000000e72a4f2c00000002d72936d9478000000000000000000352200000000000000000021a90289522000000007e32b4a3a41c6f88000000000000002864dcd1f6882c28000a6000002faf00000000000000049d000000002d740000000000000000000c2059b880000000c34600000000000000191e80000000b79a00000003f3e00000000000000031fae655bf78992aed771418420000000000021fa00000000000000055b000000000000000000000002f1c80000000000000000000001392400038e80000000000000000000000000000006c71598807b6c4f8336000000000009e3288840000000000000000000000c47297f400044a3000017d721f0000000000000007bfa000000000003ec9b1a4a44c000000000000000000000096214be00000000100e508edb10000000000000000e9400019578000000000000a24000000000000002f340000dfd191ace1a8000000000000000000e684ef640000000000000010f000000001874800053b196920ff64d4000000000000000000092c400000000000223800000000000000000016fafb8200000000000000000000002ff8000000000003228cb18000000000000000000156c3b04000023740000e7a7401000000000004fa800000000000000000000000000000000014d07acc8000472400000007533000000000000000a29200038188000000000000000000da61c94f0a800000001ce800f68690000000000003120278200000000000000000000000000000000000000000d039238643b0000000023600000000b30800000000000000000012da800000013be0000000000019e8317c6a214ad200035e42b40000000000007ad852c20000a800000000007e0000000055844d080006d2b00013d441954d090000000000000007db254e2caa00000001b4a000058eb0000000000007dd0000a1e000000005df8000000000000000000000000000000000072800006c12000374900009c900000d91b19000000003fe2800000000000000000000004a81f088000a912000000015fc000000000000000e59c0000000000000000002e210000e7500000000000000005641588069e00013c463958000cd2fad265de8000000000023ac4b650001869f7c3582c000012353610000e31600000000000e2d949d000000008c2000000000000000000000000000b5c91d21804800000005a077620000000000000000000000000000000000000147a40002d1200000000b58800000006bd400000000001a78000000004bec00000000000000000029a480004c240002d40ca4a000000034df0000000000000000000df74534400000000001470df4155934900367ade4edd317fa77b800000000001fdf744a8000000000000000000d6da0002af8800000012f69fc45250000138c4000012ab157ad48000000000000000000348c000000000003eb20000698573c800000000000000000091d20000000000000000001a0c80000000000000000002ae3c59c0000000000000012d18000a0c3f462778000000000000000000000000002061102a9e7e0003c6c800000000002e2d80000000f72800000002ed60000000000000000000385000000000000000438a421d2a4c0000000000102a53a9800000000000000000000000000e96800000000002cc0000035e2000000027b52e657ba37ff8000000000000000000000000000000000000000000007cc1e0d4000000000006ba0000237bb2bb00000000000000000000000000466100000001e8cbfdc000081a0000000072fca5c963a0000000000000000000187e00000000000000146405f9000000000001a69997b1760768c0004a3af976000134b80000000000000000009700000000000004ab37b68000000005040000000000000000000000000000000002f643c8b000000000001a480001d68c0004af50001474520e8000515c41a8628c9f2009a0000e08000004700a0360d0000000179a800000000000000000037110000000000069f1
def head1 : Nat := 0xd9020002f6d8000000111436cf0000d35344800005fea76c200000006c6d0000000000066230000000094c8000000000000007c20cf0b05200003d9100000001a180000cab4000000000000000000000044c2000000000006230000000015d18000000150a7dd08000f93b796400057f7000055040000000bf4e0000d81800000000000000000000005b200006712000000000000a4900002c640006af3000000000002c4b9ce800036de8000cfe600026b80000410a3f7b62809a01473ab019f8637b000044a000043c00001bcc80000000000019a9b9c8000e49f6888000000000000003f880000000000000000000000000000000000ef4a00000000000df15907c0000000e371512c0050000000171ac64b66c03ea000000001a39dbe400000001cfb000000000007f3032b6000000000000001b5e000000004d4f9a3c00000001810000363800000001064ce830000000052ac000000000003a0400000000001dcf40005f2790a000000000000000000000004909000000000000000588600004d4800000000000000000000000000226376b000182680001a1180a1f8529d9b8d07cd0000000020d180260000000000000000001945800000005f3c0000000c581bd021050000000000000000f870000000000007b800019f000000806b098000000061b43c837243a102414c9c40001bf0402b00011b2c0004048000000000000000000000000005282000000024b98000000000025a80000afa24d07dac00002ba2137a515730900000000000000000000000000040b0000000000045a000000000000000083340000000000000000002fb1800000000001e0c00000000000000000000000886c25bf2680000536400000001ba40003aec00009a700000000000000000000000000000010ae80000000000000000005619696396a01350000000158640000000000000000000000da8a0000f260e9a000000030d4359300009e48e780e3b0000000073c800046aa00000003c7f00014b4000000000000000000000000000000000000007d9e0000000618a35160000000000000013a0c0000000cca2000000000000000000000024282c67e5e40006b53344600005ae0000334800000000000044389e80000000bce422c8bf100000000000000076f0000046f4000063900000002758800008137ce31f100005c577ee4000000051d600000000000ce44b84000000000000a0800000000f35000000000000b0c20000000000085b200000000000a0a0000000044c800001ad80007d4b0000000000020eb00000001965d0e600003822ae30000000000000000000000000000001b28000000000007cd00000419000070ee0000b5740005a9900000001870000017a12ee400048c3270c00018f0fecba399e8240006bcdf3d600000005a60994400000003a020000000000000000001e056610ddc0000000000000000000000037b000000001a89a3d88000b3b600000000000d10089840000000f5700000000000000018da80001539baa3ba4c0000000000198e180780003c737ff27488000000000000000000000040217f10000f0e600000001f600000f314a016bda0001790400010100000e74063e8121000000000000209a37894cc000000000000000000130100000001638276200017a840005bd200015e380000000000000000000000271200000000000526e000000000000001f1cc00000000001ecc400000000000000378b8000000000000000000000000021c800000000f5eb2c9000000006520000159000016a640000000621436740000000000000000007f89000000006cc800065740003f72c55d000000014910000000000000000c320000000000000000000daa310c00008b660000000243e6bfa000000001955ea200001db000024ecd7e58b80ec8e6100000000000000017ee4000000010b0000000000000000000000057eb7e320000000000000000000d7c000070e000000000000000000004d000e400000003c8058e000000001f9cde690001638c00000002143b8ad2d28000000000000000000a8b200000000000000000000000000a1d5322732249b1de0c0003b1d249269371ab40003aa70000000000012f6000000000005e6dfb840000724800000000003f198dda000109f0000000000002d10000000000008827a9500000000000229d8000e74e0000000000000008079ab080002e3600000000322000000000000000305200000000000db9800000000000000000000000000000000035d0000000000000000000000003fa00002ba90000cdcc0004c50f3dc5d7445800000001b3edb71da2b3740ccc000000005a340003c7e800000000000000000000000000000000000003bedf5b6261aa6e000000000000000000000000000001964c0000000aa0600034db0000955245dccc402da0000000000000000000425000055ad0000000000000000000000138c87840000000000060e3000000000001ff8c59c00002300000a55000000000000000066048cd000000017d1c0003a9b0cd200000003454000000036f400004670000000000003940d0280000000c5d60002f5c0000000000000000000000049ec00000000000000150b0000b69200000007de60001affc0000000000091b40000000000177a000000000000000000000510000000000041150000000000029bbf362000385939ecb3220000a8d0000cdba00000000ce80000000000000000001b0d3cec75b100000003270000000000000000000000000000000000000000820000782f000147940000b8000016e5400000000001362800064acb512c1f800071350000000230089d316f4000000000002d7400000000000e5f4000302880008a48000000000000001b62a3cd0000000000000000000000104ac000000000016108ea080000000638400000000001929400050410220000000000000000000268c800000000000000000000000000000000000014f4545ab9090000000000000000001ed23a9d000000000003fdec3da0000e9c8cc8800000003d07d097de30000a741188800000000000c5280000000000031c800000000000000009d000000000001b7800000000000202100000003ad89a03d3080000000000000000000e0780000000000000000003c3000020547a73000000000000000025cb2a8000000000000001afb0000ad3200000000000000000000000000d6e1f4cc000000000000000000641000015be40000000000000035680872ed680000000000010e0000000056f79ac18840000000000006f8000000000d69d5f00000000000000016532e0a755400027b480000000000000000000000000000003a00000000077d00000000000000573e10000000000000000000000000000000000000397c00000001dd8c0000000ad049d0861c0000402781a4000799400000003b387b3900000000b4c800074a2000000075d80000000000043c500016720000000000003b8800000000000000000000000000000265df4a0000000000000000fbd20000000000000009c680002123ece0e73f58c11a57a24000000000000000000000010d0000000000006e70d0a2000000000000000000353d4da80000eae000000000001c36c0000000000000000000000c3360001de200007a0800000001d76000129e00000000166000000003bb8000019880000000b5e000014948000f950000271080000001e7089e87b45000117fe17cd860000057f2594800000000000000289c00000000d6e00000000de0400000001a3260640000000c6d9470000057370000000000029a3000000000001be1000000000000b023a7a00000000000208e00000002bb4c479f05f1f9a03af8c977a1954ecb8000000000000000000000026140000000000033e28000000000000002b12194e0000000797f0000000000007cb29540000000000000000002b64000008e40001c6c507000018ca40000000000000000000000000000000000000000000000000000000000024800000000000038d200000001357000024c9ad3f4a6c000000004e000024ff80000001099fab17b620000000000025fd0000e6800003cd100013d28291000000000000000000000013d000000c9000000000000000080928983891711800008f50000438c0001b6240001465000000000005f5900004ea40000000000000005febd2381d20000000000000000001a5add0b0000000000000000000000000021eb00007cf0000000069c20000000000033a00003d27800045d136c80000000ae520000000000027d6000000000000000000000000000001b5b000000000001d3f000058115faa00030fe00001f6173b400037a300000000000000000000000a54cfb800000000000000000012d8800000001782000000000005c9c00000000000000000000000000000054fd0f20000000000000003c06000000037d92848ac561f6800000000000eefdd3c9410c5aa000000000000001bfc0000000000000002cc2800095880000000000000018ea400027d2000000000007480c11200000003043000000000000c480a02000236496e9000000000006c4d0000bfc49247e3689120003fb3f95600000000000409300017aa1b2c0000000000037be3f998f2a68a0000000029f4000000000009a5c00000000000974185500005be10001e4340000d9943720000000173c00000001181ba20000000000003312000000013ff8000000000000000000000000032158000000012fb429e5f4000057a17f87b9c00000003408000060dc0000000000000000002ad4f132d182c16ac26f468000000020ef8000000000019928000000000000001571000000000000000000000000007506000075c400002ed0001bb6a16accc00001936d4537e7d719000000870000a9219031fe68000000000000000000000000000007abc0000000337b9fc5000000000000000000000000001a5300000000000000000009ed800000000001a2a0c3c80009ee13cd000000007ee000022631eb77bc200000000000000000000007b14000000000000000000000000003795f835ae094ad80000000f4f6368d19400000003b8d000055c000000003e640000dff000000000001ec70000000053b50de000000000000ff7c000000017d0000392a0000000000000000000298157c400073b000009d41f6a8000b08a0002cee800000000003df6874a00000000000000000000003ebe00000000986800000007c80000000000000000c30c00053ac000000007b00d3900011c88c5078a90bd200002c08000d166c4122cb9024596602a8000167a0001e2a00002055000000000005c08000114040000000
def head2 : Nat := 0x1bacba6ca2400000998bade062900017399d1ccddcaaf600018672e05867363845051beb689400012990000a2fc00000006040fe755fc3d2c16e42df03da822e69137ba1b382b0f8000ee42ba5a71ab99d0000d7140000ef200011abddcbca0c66ff6ee06673903e7adb7eedc4000043334475bc54295406281a40a2000078bd6684af500000000000048f80000000be00c8c9ae20000260ff1863d4cb02d6fad0500002f8258bf8268000d57400033ce46090000f0c800012cb3c524044000000040b60001c235076445e4b0000039b7668e949c0000000cec52ad6eaa345a0000000000041d20f63dd6634c00004a9348073d1fe85233816640006fd5541a00000003800e08383b24fe23f9045153640000d8ead988c3400010a522870c81ead0000aca15a6641c17ea2466000223c5168632000013a1abfbc442fc7621e8000ec7470cc0005fbf00000001c3cfdd900000001104dc8912c8000000001590001f59ee3ce03c4752000139481c900000003542800004d5a9aeda9f189779c0002c7528389b400000000735e79735afb6b0044e89c60000530d96100000001edc9e6000018a004650cbe00014e100000d649c573c8440d8000c9a1a7e2152d67b0001940796668cc00006f2078ced74d16e0001e3f5c718c35b6dfbf6d7dcc0f2bec420119522a2d9f4aeda2c2a33840000a6f80001530000329f7aa8db1e69781499b390e627084995535619f42ca70451250000046eb9ada4ae00013b6c4688000d1a40000000207604780000000565fa31e3ee8d38b6f0000088040000e41d21200000006fdc000178e800000007062b470000000046e000000003d017cd520a77e13ba200007dc41404ac2783356825bc0f03dc5638900002ffb0000ce44000000020e32e1d081000043c5669fa16f696a92400018f23be80001821c9b40000daf68da6e39000046faace800022d1ebda00000006f03a3e91e7c0003b0100000002b64800022cd3e84a3b6c419db60000f5b373958261cc40000000000097078dcdef9000000000001f8f3f6e4e248315dbfc1d80001a0e1fa13a3a0ec2b6b9912a8e205a858c80000b53ecec00054f9000000026cc8d6300012794000000074bda904815ea19de30bee2f608000c723194000000009e465a00000000031035d880000000000000000000000da7800036008000872dd5e3f68000096dc00000002cb400000000ee92a7b97740002bd52a61331104e76d080000d4d936c220cd0a000000005f9066da7239a2c00069bfbbd895d6a528000dad57ce4000721e4a740002e948000949b75040006251c9c9ca5e9108000a5a82a69059800000017733816000076120001fec9fd900007b43159f974baab3b140002ae8fe7714a4000092162e0eebc0003bc4000133700000000a472be272740000e30c01e8bdc33b10000000000061698999ffe4368313300000000000009c0001f8400000a02000000010709871c9d95be9b8280005939db9a0092e82aae79bc75d8f38b000000020290000000069e400022df00000002f10e268000185a902ca191000000000001cc0073a00035555418c1260000fb7cd3ab6b200000007e29b4a76840ab5dc0087023ff1ebd800003620002fccd629beb0196000006186a454fc4bea80b9e1243b4b084d38fcde40002e58399d0001bce800000001066000192f800000008b67547fe4100012ae8e20f25900000003f511fb58932ec20aba000095e05946de4e72f0000520c00000000000b6488b1000000000002f8082e8000119e40002cb1c1120000000000026420002527ae81ba3e00023886cb300006704000000078787be229c00000001aae607161e993e661e4a0dff38a34661ab9d9000000015667dda0f6b773593ba0f7cc5b0000000089aad180325bfa00000000e837722ef2c800000011dbc0000000add200000002a691df198af92000007f93e81e8f84443c1663188000000038127e074248000000000001c852bb662a0001739892271a38ef213969a8c2039fe80007b7bda8a00010d11d39000000027008000ba9200000004e09000050e65618000af440001617920b616f245401480000000ca840f680006dfc85f6eee426a00000000000078a00006d2c00000008ef341ccf247695a402cfefc67bd5600007879e7880007ac23bcc0000775000000000001c91245400005e380003a8ebb2c0001c49000175a10bb000011a200017c00000061d5ad71f6c15b00012204090639088e338640006e24299d25baf2467209da40003cb5070226cba60418b0000000000000003bb397da00000002a29000000034698000000021cddec80004e8f5458dfaea717c62000290492f102ca00006250000d9697ea6698e199dbd05d1400074066fe00000cf108290001844400005e70001c044000698803e242c724500000001270cc108000000051474348000000021a00004028e6c600000002e4badc256625e5000038549f0a184800000000000000579100000231de8b0e900013d44000000070ac0003eb48000000000000006c72771200000000000000086338ac30952e903d0c0004e91074800013ce6e93ae15207aff90000e4b49b266e8bb45680600000004ad3ab4200000000000a6036b84000000000013b840000000b6760000000565f0000000081c00000000000310880000000b2a40004a510000c8d400000000001c0cc000356a000000000000000b944b86d07a00001fdc0000000000021020003580800000015a04000000089c20002ee600007ee2260400040420e120000fb0a5a4d472000222d4391000176a400020d955420000a348000b0bb1c880006bb3b0a0000104c8000bdc40000000000085320001ea1800074e20000000000036a20003ff880000001e901c698000000001ddeb4f9f2000000019b680000000107fe5c000000003eaf1dc8000b27333726c88000000140a000014290000000000000006ae6000132818e97c62804c0000000adf069f87c16c690000a64ed84800000000000000000000000000fce1bf9a41000034080ea5000000012c0a9e100000001fd1000000000000000006900000003d5895cd15f8000000000000000000124800002b805f44000214400000002a0498117362000000061199df93ec8000000000010888000493c00015e0800000007beddf680000000bad62aa000000000000000187ddfd900000003f3680005c5600002a20000000000000003f1b000000024908000000000006920000ab8600017f6000085d0514b615b9b91dd37127d48552a0fa236e40006d70000000000007bb20000000000000000001d63c6f4770b00012c08000000000013766965de1c0000540800000002af600000006a60c52a00000000000fba80002b504b05000000025f98000000000000000000000000000007e38000000012d500000f19c5c2166000000016a2800000000000de80e08614100cef47c00024b9fbba0000000000063d8c2eb8010000000000000005461000000017d50000b3d2000000039eb00000002d20800000012603e180ea150d200000000000000051c4000484d0000000000000000000000000000005f26000000000008e04000000000004d42000000064be000000021a88000b370000000000008602000000045230000000000000000dd2387400000000000f2640007e1100017d2246180000000540400039ab00005cc40000000dc5355a74f2800000011c24000457d00000000c340000f0d278b00000000000000028fc5b810000dc2bc8800000000000000000004b1241b9b9580000000a0b474e00000ef600000001de2000000000001c21000165105d18ef1ea6889340003a64e0a457e011f98fb000000000000000b112000000003316d47fa88000000000018188000000000000001284000088f60003e2c80004efe84b8000000038414725d8c8000000014ce8288000000181c337f80000001c74c84900000001708400000003b200000000000026fe7847cdf80000000730c00037c100018f7306080000000000000061de00016f78000000000000000000640500010904378ff329a3200000000000000000000006f5c000000000000000ca0275e9d890b13ac123a7dcf90000c521991520500006142000278c5711f0ac00032759232000000000003ac9000000000000000c3b0000000000004a0e00000000bb80000000000000005be5348400011aa78c6d01800000009ac200037748000ffce1d62c488000000000018a6d520acaa0000000551900000003f188000baf80000000613200000000000000000000000000006100000000000329a000000000002d797eba000000000000000000000028c93b0400000000000000000000003df700008f200004b124f194c4400000000000000000060d9a4d200000000000000073840000000000000021d8800000000002dbd800000000001f7880000001aac40000000b622fc069a400000000000117080005a2200000004f610000ea552048000f260000000000008a8000037fe800000019f3467880000000000000000009d300003d590000f11014c0e14c65b000154c44ad2a5a00000000000000014026f0400027d808960000000047a0000000000037f3c6320000dac8000a13600000000000000000000000000d9620001078ee8100000000000000040a27c0000000000000582400000005e960000000000000011844000000000000000000000000000000000000000002aa0ece0f150001e64c000000080e2b104dcc800000004c6952cfa290000cca0000000000000002cc8800000006f8c00000000000000000013d30000000000000002a84e9cb579800000000000638800000013c240000000000101809bc0000000000020c4000079a200000000000aef200021e88000a4f094100001581000000000000000f818000000000003c234745f640000bd0000000000af900000001e9400000001614400047c20000b5a9fb1f289000000000002fb10001688400000000d2591440000000000031d800050800001d7e7261000000000ea0000000000000001d2f12790000000000040310000000263c80000000221ee68a20136d200000000000a182000000000000000d9fc00000001a3800000000000ab2e1322682c5a9ed800000000000059c000005cd52641d11df3000000003b8a07c0000000000005a041d2e8128b945085a7bcadd000000000000000921200000003d1a3f39c67000054aab732000000000000001823ef4c8000000000026548000c0740000a2e00008e3e0003038d22957a20002228800038720000ca8800000000000000000078a33508a0080004e4c00000001831000000004b68000
def head (m : Nat) := Nat.mod (Nat.xor (Nat.shiftRight head0 (Nat.mul 15 (Nat.shiftRight (Nat.mod (Nat.mul m 4126521921) 4294967296) 21))) (Nat.xor (Nat.shiftRight head1 (Nat.mul 15 (Nat.shiftRight (Nat.mod (Nat.mul m 2354738653) 4294967296) 21))) (Nat.shiftRight head2 (Nat.mul 15 (Nat.shiftRight (Nat.mod (Nat.mul m 4146748489) 4294967296) 21))))) 32768
def stream : Nat := 0x9492ff9092ff9212ff9092ff9092ff9012ff9212ff9012ff9012ff9002ff9002ff9000ff4002ff9012ff4102ff9112ff9312ff9012ff9212ff9052ff9492ff9482ff24a0ff9482ff2488ff9481ff9012ff3000ff3000ff9000ff44805f44805f54805f44805f44805f44805f64805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f9492ff94925f44805f44805f44805f54805f54805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f24805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f24805f44805f44805f44805f44805f44805f44805f44805f44805f24805f24805f44805f44805f64805f64805f44805f44805f24805f24805f24805f24805f64805f44805f24805f64805f44805f44805f24805f24805f24805f64805f64805f24215f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f34805f34805f44805f44805f34805f34805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f34805f34805f44805f44805f34805f34805f44805f44805f44805f44805f44805f44805f44805f44805f44805f54805f44805f44805f44805f44805f44805f44805f34805f34805f44805f44805f24805f24805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f54805f44805f24805f24805f44805f44805f44805f34805f34805f44805f54805f44805f24805f24805f44805f44805f54805f44805f44805f44805f44805f34805f44805f44805f44805f34805f44805f44805f44805f24815f44805f44805f44805f54805f54805f44805f44805f44805f44805f44805f44805f44805f44805f44805f44805f24805f54905f44805f44805f44805f34805f34805f44805f44805f44805f34805f24805f44805f44805f44805f54805f34805f44805f44805f34805f44805f44805f44805f44805f44805f44805f44805f24805f54905f54905f44805f44805f44805f34805f34805f34805f44805f44805f44805f34805f24805f44805f44805f44805f44805f44805f24805f44805f44805f44805f44805f24805f54805f54805f54805f54805f54805f44805f54905f54905f54905f44805f44805f44805f44805f34805f24805f24805f44805f24805f44805f44805f44805f44805f44805f44805f34805f24805f44805f44805f44805f44805f24805f24805f54805f24805f44805f44805f44805f24905f24905f44905f44905f44805f44805f44805f44805f34805f24805f24805f54805f24805f44805f44805f44805f44805f44805f44805f44805f44805f44805f54805f44805f34805f54805f54805f34805f44805f44805f44805f44805f44805f24805f44905f44905f34905f54905f44905f44805f34805f44805f44805f34805f44805f44805f34805f44805f44805f44805f24805f54805f44805f44805f54805f54805f64805f44905f54905f54905f9492ff94925f54805f44805f54805f54805f44825f24805f44805f24805f44805f44825f44805f44805f44805f44805f44805f24805f24805f24805f44805f34805f44805f24805f24805f24805f44805f44805f44805f44805f44805f44805f44805f34805f44805f44805f44805f44805f44805f44805f44805f24805f24805f24805f44805f44805f44805f44805f34805f44805f34805f44805f44805f44805f44805f24805f24805f24805f44805f34805f44805f24805f24805f24805f44805f44805f44805f44805f44805f44805f44805f34805f44805f44805f44805f44805f44805f44805f44805f44805f24805f24805f24805f44805f44805f44805f44805f44805f34805f44805f34805f44805f44805f44805f44805f24805f24805f24805f34805f34805f34805f24805f24805f24805f44805f54805f44805f54885f44805f54805f44805f34805f34805f34805f34805f34805f34805f44805f44805f44805f44805f24805f24805f24805f24805f24805f24805f44805f54805f44805f24805f54805f24805f44805f44805f44805f44805f24805f24805f24805f34805f34805f34805f24805f24805f24805f44805f54805f44805f54885f24805f34805f24805f34805f34805f34805f24805f34805f24805f44805f44805f54805f44805f24805f24805f24805f24805f24805f24805f24805f44805f54805f44805f64885f24805f54805f24805f44805f44805f44805f34805f24805f24805f24805f44805f54805f34805f54805f34805f34805f34805f44805f44805f44805f34805f24805f24805f24805f44805f44805f34805f24805f34805f24805f44805f34805f44805f34805f24805f24805f24805f34805f54805f34805f34805f34805f44805f34805f44805f34805f24805f24805f24805f44805f44805f54805f24805f34805f24805f24805f34805f24805f34805f44805f34805f44805f24805f24805f34805f54805f34805f54805f34805f24805f34805f24805f34805f24805f24805f24805f44805f54805f44805f34805f24805f24825f24805f44805f44805f34805f44805f24805f34825f24805f44805f54805f44805f34885f24805f54825f24805f34805f54805f34805f54805f44885f34805f54825f34805f44805f34805f44805f34805f24805f24825f24805f24805f34805f24805f34805f24805f34825f24805f44805f34805f44805f34885f24805f44825f24805f44805f44805f44805f44805f44805f44805f54905f54905f44805f44805f44805f44805f44805f44805f54905f44805f44805f44805f44805f44805f44805f54905f54905f44805f5492ff54925f44805f44805f44805f44805f54905f54905f5412f54012fa4012f54012f54012fa4012f54012fa3012f54012fa3012f53012fa5012f54012fa4012f53012fa5012f53412fa3412f54412f53412fa3412f54012fa4012f54012f54012fa4012f54012fa3012f54012fa3012f53012fa2012f52012fa4012f53012fa2012f52012fa4012f53c11ff4012fa4012f52012fa4012f54012f52012fa3012f54012fa4012f52812f52012fa3012f52012fa2012f52012fa2012f52012fa2012f52012fa2012f52412fa2412f52412fa4412f52412fa2412f52012fa4012f54012fa4012f59812ff9412ff2c10ff2c10ff2012fa4012f52c10f59a12ff9412ff3e00ff4012f52012fa3012f52012fa2012f59812ff2012fa2820ff9800ff3012f52012fa2012f52012fa2012f52810ff2002ff2002fa9812ff2012fa2810ff2810f52012f52a00ff2202ff9a12ff2012fa3a12f54012fa4012f52012fa4012f54012fa4012f52012fa2012f54012f52012fa5012f54012fa4012f52012fa3012f54012fa3012f54012fa4012f52012fa4012f54012fa4012f52012fa2012f54012fa2012f52412fa4412f54412fa4412f52412fa3412f54412fa3412f55412f53012fa4012f52012fa3012f53012fa4012f52012fa2012f54012f52012fa3012f54012fa4012f52012fa3012f54012fa3012f53012fa4012f52012fa3012f53012fa4012f52012fa2012f53012fa2012f52412fa3412f54412fa24025f4412f52c50552412552412fa2c005f2c005f2c10552c005f2411552011f53412f52c205f24305f2800ff24005f2c005f2808ff24015f24015f4412f54412554012fa4012f52012fa4012f54012fa4012f52012fa2012f54012fa4012f54012f52012fa5012f54012fa4012f52012fa3012f54012fa3012f52012fa4012f54012fa2012f52012fa2012f54012fa2012f52012fa2012f53012fa2012f53012fa2012f52412fa2412f54412fa3412f52412fa2402ff2412f54412fa2604ff2600ff3412f54412fa2412f52400ff2412f52430ff3012fa4012f52012fa3012f59412ff3012fa2410ff4012f52410f59412ff9212ff3602ff2602fa2012fa2602ff2012f54012fa2022fa4012f59412ff5400ff4012f53410f53402ff2012fa3012f54012fa4012f59112ff2012fa2120ff2126ff3012f59300ff9300ff5010ff9302ff9312ff2300ff4012fa2010f53012f52030f52012fa3012f53012fa2012f52012fa2012f53002ff9012ff3012fa2000ff9000ff2012f59212ff9200ff9200ff9200ff9200ff9200ff9200ff2012fa9204ff9200ff9200ff9200ff9200ff9200ff9200ff2012f59220ff3012fa2020ff2002fa2012f59052ff3052fa2012f52412fa2412f525115f25005f4412fa3412f524125534025f25025f3510ff24105f9412ff94125f25105f25025f25025f25105f25025a2412fa25205f25205f25105525025f2412f525305f37005f27025f27005f27005f27005f27005f27005f37005f27025f27005f27005f27005f37105f27025f27005f3510ff27005f26105f26025f9412ff94125f3600ff3500ff27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27105f27005f27005f27005f27005f27005f27005f27005f26105f2510ff27005f4412fa27205f27025f27205f27005f27205f27025f27015f27205f27025f27205f27005f27005f27015f27005f27005f27005f27005f27005f27005f27005f27005f27005f27025f27005f27025f27015f27005f27025f27005f27005f27005f27025f27005f2500ff27015f2501ff27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27005f27025f27205f27205f27005f27205f27205f27005f27005f2610552510f53412f524125527005f27005f27005f27005f27005f26305525015f25015f45125a4412fa25205f25205f25005f25005f25025f25005f25225f25225a25205f4512552412f535415f25615f35405f25605f45605f25615f25605f25025f25025f7540ff3550ff24505f9412ff94125f2412ff24125f35415f25615f35405f25605f25615f35605f45605f25605f25615f25605f65615f35605f45605f35405f25415f35405f25405f45405f25605f25605f35605f25605f45405f25605f25615f35605f25615f35405f35415f35405f25405f45405f45405f25605f35605f25605f25405f45415f25615f35605f35615f95405f25405f65405f35605f2420ff35605f35405f25415f35405f45405f25605f25605f35605f45405f25605f25615f35605f5540ff3542ff25025f9412ff54125f3550f52450552551552451f52412f535405f25415f35405f45405f25405f35605f25405f25415f25605f65405f25405f65405f55405f25415f45405f65405f35705f35705f2430ff25605f5012fa2005ff5012f54012fa4012f53012fa5012f53012fa3012f54012fa2012f53092f53012fa2012f53012fa4012f55012fa4012f53012fa4012f52200ff4012fa3012f53012fa2012f53012fa2012f53012fa5012f54012fa2002ff4012f53012fa5012f54012fa3012f55012fa4012f53092fa4092f55012fa4012f53412fa4412f54412fa4412f53412fa2480ff3412f54412fa3412f54412fa4412f59480ff9492ff9492f53412fa4412f53012fa5012f53012fa4012f53012fa5012f52010ff3012fa2600ff2600ff2400ff3012f52230ff2630ff3012fa2012f53092f53012fa2012f52400ff3400ff3012fa4012f5201cf54012fa2000ff2000ff3012f53012fa4012f54012fa2220ff3012f52230f52220ff3012fa2012f53012fa2012f53012fa2012f53012fa2041ff3040ff2048ff3041ff4012f53012fa2080ff2090ff2012f53012fa2210ff2012f55012fa2220ff4012f52080ff3092fa2080ff2080ff4092f55012fa2022fa2018ff4012f53412f524005f24025f3412f524025f24305f24015f24015f4412fa44125a24005f24005f4412f54412559492ff9492ff9492f534405f24505f34505f34405f24505f34505f34405f24505f34505f34405f24505f34505f34405f34405f34405f34405f34405f24505f34505f34405f24605f24505f34505f24405f34405f24505f34505f34405f24605f24505f34505f3410ff24405f24505f24505f34405f34405f34405f34405f24405f24405f24405f34405f34405f34405f34505f34405f34505f34405f34505f34405f34405f34415f34425f34435f34405f34505f34405f34505f34405f34505f34405f34505f24405f34405f34405f34405f34405f44525a34505f3412fa24605f24405f24405f24605f24405f24405f24405f24605f24405f24405f24415f24405f24405f24405f24405f24405f24405f24405f34405f24405f2000ff34405f24405f24405f24405f24405f24405f24405f24425f24235a24405f24225a2022fa34405f24505f44405f34505f34405f24505f34505f34405f24505f34505f34405f24505f34505f34405f44405f34405f34405f34405f24505f34505f34405f34505f34405f24505f44405f34505f34405f24505f34505f24405f24405f34405f24505f64405f34505f34405f24505f34505f34405f24505f34505f34405f34405f34405f34405f34405f24505f34505f34405f34405f94405f64405f34505f34405f34405f34505f34405f64405f34415f34425f34405f24505f4452554412f534425f54405f34605f44405f34505f24605f34605f24505f24605f34405f24505f34605f34505f24605f34605f34505f24305f44405f34405f34405f34405f24505f5012fa28123a28023a3403fa5012f57015f528003f4012fa4012f52011f53015f528113588403f58443f58403f28443f28413f58403f58403f28423f58413f58403f28443928403f28403f98503f58443f58403f28443f28413f78403f7012ff58403f28423f58413f5012fa68403f58403f58403f28413f58403f5021fc28413c28213c58403f28443f58403f58403f28443f58403f58403f28423f58403f68503f58503f28543f38503f28553f58503f9012ff58503f28523f58503f28403f28403f68403f28483f2040ff58403f2040ff58403f28413f2041ff58403f284c3f88403f78443f58403f28443f58403f58403f28423f58403f4012f528503f28503568503f28503528203f28083f2050f558503f2854352054f538553538503f3055f528553f58503f2850352050f558503f68503f3051f52850353012fa2026fa3086fa29023a28803f2012f54012fa5021fc28213c2012f55012fa4012f528003f28083f500cf9280c393412fa3412f52c003f500cf94412fa5421fc2c213c3412f5500cf93412fa4412f52c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f9492fa2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c813f2c823f2c823f2c823f2c823f2c823f2c823f2c823f2c823f5421fc2c823f2c823f2c823f2c823f2c823f2c823f2ca03f2c823f2c823f2ca03f2c823f2c823f2ca03f2c823f2c823f3c923f3492ff3c923f3492ff3c903f3492ff2c923f2c823f2c823f3c923f3492ff3c923f3492ff9492ff3c923f3c923f3492ff3c903f3492ff2c923f9492ff3c923f3c903f2c923f2c823f9492f52c923f2c92359492ff3c903f2c923f3c903f3432f32cb2332cb03f2c923f2c32f324b2f33012fa28123a2a0b3a220bfa5012f56015f53415f53012fa28023a5021fc28213c28043f28083f2c003f200cff3012f52c10352c003f2414f53415f52c10352c013f98123f9492ff4c803f2c903f2c823f9c803f9490ff3012fa2c823f28123a9481ff4c803f2c823f5012f52c10f52890f54c903f3815f52c90352e023a3012fa2e023a2e023f2202ff2e023f2e023a28223a28203f2e023a2e023a2403fa2202ff2e023a2202fa3206fa2e023a28063a3403fa2203fa2202ff340bfa320bfa2e0a3a2012f53092fa5021fc28213c3086fa28863a3092f5500cf9210cf93012fa2b0b3a230bfa3012f5500cf94012fa29003f5021fc29213c29003f3012f52830f529003f29003f29003f29003f29003f29003f29003f29003f500cf9210cf999123f9012ff29003f29003f29003f3012fa29023a28203f29263a2126fa4012f52b023f2b023f2b023f2b023f2b023f3b003f2b003f2b003f2b003f2b203f2b203f2b003f3b083f2b203f5b203f5b083f2b003f2b003f2b003f2b203f2b203f2b003f3b003f3b003f9b003f2b023f2b023f2b003f2b023f2b023f2b003f2b003f2b003f2b023f2b023f2b003f2b023f2b023f2b003f2b003f2b003f3b083f2b003f2308ff4b083f2b023f2b023f3012ff2b103f2b023f2b023f2b023f2a103f9012ff2b003f2b003f2b003f2b003f2b003f2b003f3b003f2b103f4b003f2b003f2b003f2b003f2b003f2b003f2b003f3b003f3b103f9b003f4b103f2b023f2b023f2b003f2b023f2b023f2b023f2b003f2b003f4012ff2b003f2012ff2b023f2b023f2b023f2b023f2b023f2b003f2b003f2b023f2b003f2012ff2b023f4012fa2b023a2b023f2b023f2b003f2b023f2b023f2b023f2b003f2b003f2b023f2b023f2b003f2b023f2b033f3b003f3b003f29013c2b003f2b023f2b023f3b003f2b023f3b033f2b003f2b003f2b003f2b003f2b003f2b003f2b003f2b003f2b003f2b003f2b013f2301ff3b203f3b203f5021fc4b003f29213c2321fc2b003f2b023f2b003f2b003f2b023f2b003f2b023f2b003f2b023f2b023f2b083f2b003f2b023f2b023f2b083f2b003f2b023f2b023f2b083f2b003f2b003f2b023f2b023f2b003f2b023f2b023f2b003f2b003f3b083f2b003f2b003f3b003f2b083f2b003f2b003f2b003f2b003f2b023f2b003f2b023f2b003f2b023f2b083f2b0b3a230bfa2b103f2b023f3b103f2b023f2a10353012f52b103f2b003f2a30352830f52b003f2b023f9012ff29003f500cf94012fa29203f2012f579803f49803f39803f49803f29803f49803f29803f49803f39803f39803f49803f29803f29803f29823f29803f29883f29883f29803f29883f29883f29883f79883f39843f29843f208cf959803f49803f39803f49803f29803f49803f29803f2180ff39803f39803f3182ff2092fa2186ff2180ff3182ff59803f59803f49803f39803f49803f49803f39803f49a03f39803f3021fc2080ff2084ff3084ff2102ff2102ff29883f29883f29803f29883f29883f2080ff298cff298c3f2084ff3012fa288a3a28883f208afa28883f2012f528003f3012fa28013c2003fc5021fc28213c2012f528183598123f9012ff3012fa2810352012f52a003f2a003f4a003f3a003f4a003f2a003f2a003f5a003f2a003f5a003f2a003f2a003f4a003f2a003f3a003f2a003f2a003f2a003f2a003f2a003f2a003f2a023f2a003f2a003f2a023f2a003f2a023f2a003f2a003f2a023f2a003f2a023f2202ff2a003f2a003f2a023f2a003f2a023f2a003f2a003f2a023f2a003f2a003f2a003f2a003f2a003f2a003f4a003f2a003f3a003f2a003f2a003f2a003f2a083f2a003f2a083f2a003f2a003f2a083f2a083f2a003f2a003f3a103f3a103f2a003f2a003f3a003f2a003f3a103f3a103f3a003f2a103f2a003f2a003f2a003f2a003f2a003f2a003f2a023f2a003f2a003f2a003f2a023f2a003f2a003f3a103f9a123f9012ff3a003f2a103f2a003f2a003f2a023f2a003f2a003f2200ff2a003f2a003f4a003f3a103f3a103f2a003f2a003f2a003f3a003f2a003f2a003f2a003f2a003f4a003f2a003f2a003f2a003f2a003f2a003f2a003f2a003f2a003f2a003f2a003f2a003f3a103f2a003f2a003f2a003f2a003f2a003f2a023f2a003f2a003f3012fa2a023a2a043f2a003f2a003f4a003f3a203f3a203f2a003f2a003f2a003f7a003f2a003f2a003f2a003f2a003f4a203f2a003f4a203f2a203f2a003f3a003f2a203f2a003f2a003f2a003f2a203f2a003f2a203f2a203f2a003f2a023f2a003f2a003f2a023f2a003f2a023f2a003f2a003f2a023f2a003f2a003f2a003f2a023f2a003f2a003f2a023f2a003f2a023f2a003f2a003f2a023f2a003f2a003f2a003f2a003f2a003f2a003f2a003f4a003f2a203f2a003f2a003f2a003f2a203f2a003f4a203f5021fc2a003f2a003f2a083f2a003f2a003f2a003f2a083f2a003f2a003f2a003f2a083f2a003f2a003f2a003f2a083f2a003f2a003f2a003f2a083f2a003f2a003f2a023f2a083f2a003f2a003f2a023f2a083f2a003f2a003f2a083f2a003f3a003f2a023f2a083f3a003f2a003f2a023f2a083f2a003f2a003f2a003f2a083f2a003f2a003f2a003f2a003f2a083f2a003f2a003f2a003f2a003f2a003f3a003f2a083f3a003f3a003f2a083f2a003f2a003f2a083f2a003f2a083f2a083f2a003f2a083f2a003f2a003f2a083f2a003f2a083f2a003f2a083f2a003f2a023f200afa2a003f2a043f2a303f2a083f2a30ff2a303f2a283f2a103f2a003f2a003f2a003f2a083f2a003f2a003f2a003f2a083f2a003f2a003f2a003f2a003f2a003f5012f52a12352a003f2a003f7a083f2a003f2a003f2a003f3a003f2a383f2a003f2a203f2a203f2a003f2a003f2a383f2a003f2a003f2a003f2a243328023a2006fa5012fa28203f28023a2022fa3006fa28063a4012f528903f28883f28903f28883f28883f28883f28883f28883f28883f28883f28903f28883f28903f28883f28883f28883f28883f28883f28903f28883f28903f28883f38803f28883f38803f28883f98803f28883f78803f28883f58803f28883f28883f28903f28903f28803f28803f28803f28803f3092fa28903f288a3a28883f28823f208afa28883f28823f28823a48803f28883f28823a28883f28883f28843f28843f28843f2086fa28903f28803f28803f28803f28903f28803f28803f28903f38803f48903f48803f28903f28803f28803f28823a28803f28823a28803f58803f48903f3092fa28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f38803f38803f28823f38803f38823f3000ff38803f2003fc38803f28a03f28a03f38a03f28a03f28803f28803f38803f38803f48803f68803f38a03f58803f38a03f58803f28803f5021fc48803f28213c28803f28803f28803f28803f28803f28803f28803f28803f28803f28803f48803f28a03f28823f28823a28803f78a03f28823a28803f48803f28a03f48803f38a03f3022fa28823a28223a28903f28903f28803f28803f28803f28803f28803f28803f28903f28903f28843f28843f28803f58803f48843f3086fa28863a28883f28883f28883f28883f28883f28883f28883f28883f38883f28883f38883f28883f28883f28803f28803f28803f28803f38823f308afa288a3a28883f3092ff28903f28883f38903f38883f28883f4092f538803f28a03f28803f28843f28903f28883f48843f28a03f2040ff2042ff2040ff2042fa9012ff5012fa2022fa2012fa4012f524045f24045924045f2415592111954c923f45929f4492ff44925f2c903f2492ff24925f8492ff64805f44925f2c903f45809f44805f54845f4c803f45809f44825f25829f9c803f95809f54805f2c823f25829f24825f24825f28883f25829f24825f4c803f44825f24825f44805f34825f28883f28803f2c803f25809f24805f44805f54805f25809f24805f44845f64845f44825f44805f24805f21809f218c9f24845f24845945809f4492ff44825f34925f25829f5492ff54925f55809f54805f44905f2c923f25929f2492ff24925f2492ff24925f34905f34825f25829f44805f54805f44905f4c903f44905f44825f9492ff94925f2c903f2c823f25909f25829f25809f24905f4c903f44805f25909f54805f4c803f2c903f54905f4c803f2c903f25909f24905f24905f44845f54845f54845f44825f44825f54805f44805f24825f24825f24825f24825f24825f44825f44825f54805f34805f24825f94825f44825f24805f24805f44805f44805f54805f44805f24805f24805f24805f24805f44845f44845f64845f54845f24845f5492ff34925f24825f28903f2492ff24925f44825f25809f24905f28903f24805f24805f5492ff54925f24805f4492ff44925f2c305f2c205f24805f2c205f2c90352c305529909528b0352490552998952898f528383544805f2c005f25809f2c10552990952890352490552c205f24805f2c08562508562488563c005f2c205f2c105f29909f2c215f2c115524915524805f4495553815f54c983f2898ff83029f26225f25009f26005f25009f23009f63029f26005f23089f23029f25009f2e223a290a3a2622fa25029a230b9a210afa53029f25019f43009f25009f53029f43089f23029f23029a26225f53009f36225f25009f23029f26005f25009f23009f26005f23029f23089f23029f25009f23029a23049f43049f23049f430c9f23069f23069a73029f23009f23029f2626592625592306992304992204f923069953029f26005f25009f23009f53029f23089f2e023a2602fa25029a23039a53029f53029f2e023f53009f26005f23029f25009f23009f23029f23089f23029f2e023a23029a23029f23009f23029f27235a2622fa53009f26225f25009f23029f26005f25009f23009f26025f23029f23009f23029f25009f27025a25029a23039a53009f26205f25009f23029f25009f23009f26005f26225f23029f26025a26005f25009f23009f26005f25009f23009f23009f23029f25009f27025a23029a23049f23049f26045f23069f27065a23069a23009f23009f23039a2304995412ff53009f26105f24125f23029f26005f25009f23009f2412ff24125f23029f23009f2e023a27025a2503fa25035a2412fa24125a23029a53009f23029f3412ff34125f2412ff24125f23029f25009f23009f23009f2412ff24125f23029f2e023a27025a23029a23029f23009f3503fa33039a43009f23089f23029f230b9a210afa43009f25009f23089f23029f23009f23089f230a9a23049f230c9f23069f2320932838f32328932c22532432f32432532322932320932838f32320932328932322939492ff9492ff9492ff9492ff9492ff9492ff9492ff9492ff9492ff9492ff9492f52c30f52898f52451f520d4f59492ff9492f520d4f59492ff3451f59421f394b2f32e32f34222f3
def extra (m : Nat) := let p := head m; Nat.mod (Nat.shiftRight stream (Nat.mul 24 (Nat.div p 8))) (Nat.shiftLeft 1 (Nat.mul 24 (Nat.mod p 8)))
def atom : Nat → Nat
  | 0 => 0x10000000000000020000000000000040000000000000080000000000000008000000000000000040000000000000000200000000000000001000000000000000080000000000000000400000000000000002000000000000000010000000000000020000000000000040000000000000080000000000000000001
  | 1 => 0x80000000000000010000000000000020000000000000040000000000000001000000000000000080000000000000000400000000000000002000000000000000040000000000000000200000000000000001000000000000000080000000000000040000000000000080000000000000010000000000000000002
  | 2 => 0x40000000000000080000000000000010000000000000020000000000000002000000000000000010000000000000000800000000000000004000000000000000020000000000000000100000000000000008000000000000000040000000000000080000000000000010000000000000020000000000000000004
  | 3 => 0x20000000000000040000000000000080000000000000010000000000000004000000000000000020000000000000000100000000000000008000000000000000010000000000000000800000000000000004000000000000000020000000000000010000000000000020000000000000040000000000000000008
  | 4 => 0x10000000000000000002000000000000004000000000000008000000000000000008000000000000400000000000000002000000000000000010000000000000000008000000000000000040000000000000000200000000000010000000000000000200000000000000400000000000000000080000000000000010
  | 5 => 0x80000000000000000001000000000000002000000000000004000000000000000001000000000000800000000000000004000000000000000020000000000000000004000000000000000020000000000000000100000000000080000000000000000400000000000000800000000000000000010000000000000020
  | 6 => 0x40000000000000000008000000000000001000000000000002000000000000000002000000000000100000000000000008000000000000000040000000000000000002000000000000000010000000000000000800000000000040000000000000000800000000000000100000000000000000020000000000000040
  | 7 => 0x20000000000000000004000000000000008000000000000001000000000000000004000000000000200000000000000001000000000000000080000000000000000001000000000000000080000000000000000400000000000020000000000000000100000000000000200000000000000000040000000000000080
  | 8 => 0x1000000000000002000000000000000000400000000000000800000000000000080000000000000000400000000000020000000000000000100000000000000000000800000000000000004000000000000200000000000000001000000000000002000000000000000000400000000000000800000000000000100
  | 9 => 0x8000000000000001000000000000000000200000000000000400000000000000010000000000000000800000000000040000000000000000200000000000000000000400000000000000002000000000000100000000000000008000000000000004000000000000000000800000000000000100000000000000200
  | 10 => 0x4000000000000008000000000000000000100000000000000200000000000000020000000000000000100000000000080000000000000000400000000000000000000200000000000000001000000000000800000000000000004000000000000008000000000000000000100000000000000200000000000000400
  | 11 => 0x2000000000000004000000000000000000800000000000000100000000000000040000000000000000200000000000010000000000000000800000000000000000000100000000000000008000000000000400000000000000002000000000000001000000000000000000200000000000000400000000000000800
  | 12 => 0x100000000000000200000000000000400000000000000000080000000000000800000000000000004000000000000000020000000000001000000000000000000000080000000000004000000000000000020000000000000000100000000000000002000000000000004000000000000008000000000000001000
  | 13 => 0x800000000000000100000000000000200000000000000000040000000000000100000000000000008000000000000000040000000000002000000000000000000000040000000000002000000000000000010000000000000000800000000000000004000000000000008000000000000001000000000000002000
  | 14 => 0x400000000000000800000000000000100000000000000000020000000000000200000000000000001000000000000000080000000000004000000000000000000000020000000000001000000000000000080000000000000000400000000000000008000000000000001000000000000002000000000000004000
  | 15 => 0x200000000000000400000000000000800000000000000000010000000000000400000000000000002000000000000000010000000000008000000000000000000000010000000000008000000000000000040000000000000000200000000000000001000000000000002000000000000004000000000000008000
  | 16 => 0x8000000000000000040000000000000000200000000000000001000000000000002000000000000004000000000000008000000000000000000100000000000100000000000000200000000000000400000000000000800000000000000080000000000000000400000000000000002000000000000000010000
  | 17 => 0x4000000000000000020000000000000000100000000000000008000000000000004000000000000008000000000000001000000000000000000200000000000800000000000000100000000000000200000000000000400000000000000010000000000000000800000000000000004000000000000000020000
  | 18 => 0x2000000000000000010000000000000000800000000000000004000000000000008000000000000001000000000000002000000000000000000400000000000400000000000000800000000000000100000000000000200000000000000020000000000000000100000000000000008000000000000000040000
  | 19 => 0x1000000000000000080000000000000000400000000000000002000000000000001000000000000002000000000000004000000000000000000800000000000200000000000000400000000000000800000000000000100000000000000040000000000000000200000000000000001000000000000000080000
  | 20 => 0x800000000000000004000000000000000020000000000001000000000000000020000000000000040000000000000000008000000000000001000000000100000000000000000020000000000000040000000000000080000000000000000080000000000004000000000000000020000000000000000100000
  | 21 => 0x400000000000000002000000000000000010000000000008000000000000000040000000000000080000000000000000001000000000000002000000000800000000000000000010000000000000020000000000000040000000000000000010000000000008000000000000000040000000000000000200000
  | 22 => 0x200000000000000001000000000000000080000000000004000000000000000080000000000000010000000000000000002000000000000004000000000400000000000000000080000000000000010000000000000020000000000000000020000000000001000000000000000080000000000000000400000
  | 23 => 0x100000000000000008000000000000000040000000000002000000000000000010000000000000020000000000000000004000000000000008000000000200000000000000000040000000000000080000000000000010000000000000000040000000000002000000000000000010000000000000000800000
  | 24 => 0x80000000000000000400000000000020000000000000000100000000000000200000000000000000040000000000000080000000000000010000000000010000000000000020000000000000000004000000000000008000000000000000800000000000000004000000000000200000000000000001000000
  | 25 => 0x40000000000000000200000000000010000000000000000800000000000000400000000000000000080000000000000010000000000000020000000000080000000000000010000000000000000002000000000000004000000000000000100000000000000008000000000000400000000000000002000000
  | 26 => 0x20000000000000000100000000000080000000000000000400000000000000800000000000000000010000000000000020000000000000040000000000040000000000000080000000000000000001000000000000002000000000000000200000000000000001000000000000800000000000000004000000
  | 27 => 0x10000000000000000800000000000040000000000000000200000000000000100000000000000000020000000000000040000000000000080000000000020000000000000040000000000000000008000000000000001000000000000000400000000000000002000000000000100000000000000008000000
  | 28 => 0x8000000000000400000000000000002000000000000000010000000000000000200000000000000400000000000000800000000000000100000000000001000000000000002000000000000004000000000000000000800000000000008000000000000000040000000000000000200000000000010000000
  | 29 => 0x4000000000000200000000000000001000000000000000080000000000000000400000000000000800000000000000100000000000000200000000000008000000000000001000000000000002000000000000000000400000000000001000000000000000080000000000000000400000000000020000000
  | 30 => 0x2000000000000100000000000000008000000000000000040000000000000000800000000000000100000000000000200000000000000400000000000004000000000000008000000000000001000000000000000000200000000000002000000000000000010000000000000000800000000000040000000
  | 31 => 0x1000000000000800000000000000004000000000000000020000000000000000100000000000000200000000000000400000000000000800000000000002000000000000004000000000000008000000000000000000100000000000004000000000000000020000000000000000100000000000080000000
  | _ => 0
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
def via (r : Nat → Nat) (i : Nat) : Nat := Nat.casesOn (motive:=fun _ => Nat) (Nat.add i 1) 0 r
def bitout (i m : Nat) := Nat.mul (Nat.mod m 2) (atom i)
def nib (i m : Nat) :=
  Nat.lor (Nat.lor (bitout i m) (bitout (i+1) (Nat.shiftRight m 1)))
     (Nat.lor (bitout (i+2) (Nat.shiftRight m 2)) (bitout (i+3) (Nat.shiftRight m 3)))
def octet (i m : Nat) :=
  Nat.lor (via (nib i) (Nat.mod m 16)) (via (nib (i+4)) (Nat.mod (Nat.shiftRight m 4) 16))
def wide (i m : Nat) :=
  Nat.lor (via (octet i) (Nat.mod m 256)) (via (octet (i+8)) (Nat.mod (Nat.shiftRight m 8) 256))
def packed (m : Nat) :=
  Nat.lor (via (wide 0) (Nat.mod m 65536)) (via (wide 16) (Nat.shiftRight m 16))
def fingerprint (p : Nat) :=
  let v := Nat.mod (Nat.xor (Nat.mul p 3340501287) (Nat.mul p 1645693717)) 18446744073709551615
  Nat.xor (Nat.shiftRight v 32) (Nat.mod v 4294967296)
def quick (m : Nat) := via status (fingerprint (packed m))
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
lemma via_eq (f : Nat → Nat) (i : Nat) : via f i = f i := rfl
def slot (p i : Nat) := (p >>> (64*i)) % 2^64
def Good (x p : Nat) := p < 2^1024 ∧ ∀ g : Rot, slot p g.val = rotate g x
lemma rotate_or (g : Rot) (m n : Nat) : rotate g (m ||| n) = rotate g m ||| rotate g n := by
  apply edgeEq (rotateBound ..) (Nat.or_lt_two_pow (rotateBound ..) (rotateBound ..))
  intro s i j
  simp only [rotateBit,Nat.testBit_or]
lemma Good.both {x y p q : Nat} (a : Good x p) (b : Good y q) : Good (x ||| y) (p ||| q) := by
  refine ⟨Nat.or_lt_two_pow a.1 b.1,fun g => ?_⟩
  rw [slot,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow,rotate_or,←a.2,←b.2]
  rfl
lemma unroll (n x i : Nat) :
    ((x % 2^n) <<< i) ||| (x >>> n <<< (i+n)) = x <<< i := by
  rw [Nat.add_comm i,Nat.shiftLeft_add,←Nat.shiftLeft_or_distrib]
  congr 1
  rw [Nat.or_comm,←Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.mul_comm]
  exact Nat.div_add_mod x (2^n)
lemma atom_ok (i : Nat) (hi : i < 32) : Good (1 <<< i) (atom i) := by
  have t : (List.range 32).all (fun n => decide (atom n < 2^1024) &&
    (List.finRange 16).all (fun g => decide (slot (atom n) g.val = rotate g (1 <<< n)))) = true :=
    by decide +kernel
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp t i (List.mem_range.mpr hi))
  exact ⟨of_decide_eq_true a,fun g => of_decide_eq_true (List.all_eq_true.mp b g (List.mem_finRange _))⟩
lemma bitout_ok (i m : Nat) (hi : i < 32) : Good ((m%2) <<< i) (bitout i m) := by
  rw [show bitout i m = (m%2)*atom i from rfl]
  rcases Nat.mod_two_eq_zero_or_one m with e|e
  · rw [e,Nat.zero_mul,Nat.zero_shiftLeft]
    exact ⟨Nat.two_pow_pos _,by decide +kernel⟩
  rw [e,Nat.one_mul]
  exact atom_ok i hi
lemma duo_ok (i m : Nat) (hi : i+1 < 32) :
    Good (((m%4) <<< i)) (bitout i m ||| bitout (i+1) (m >>> 1)) := by
  have z := (bitout_ok i m (by omega)).both (bitout_ok (i+1) (m >>> 1) hi)
  have a := unroll 1 (m%4) i
  rw [show (m%4) % 2^1 = m%2 by omega,show (m%4) >>> 1 = (m >>> 1)%2 by
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow];omega] at a
  rw [a] at z
  exact z
lemma nib_check (i m : Nat) (hi : i < 8) (hm : m < 16) :
    Good (m <<< (4*i)) (nib (4*i) m) := by
  have a := (duo_ok (4*i) m (by omega)).both (duo_ok (4*i+2) (m>>>2) (by omega))
  rw [show (m >>> 2)%4 = m >>> 2 by rw [Nat.shiftRight_eq_div_pow]; omega] at a
  have e := unroll 2 m (4*i)
  rw [show (2^2 : Nat) = 4 by decide] at e
  rw [e,←Nat.shiftRight_add] at a
  exact a
lemma octet_ok (i m : Nat) (hi : i < 4) (hm : m < 256) :
    Good (m <<< (8*i)) (octet (8*i) m) := by
  have a := nib_check (2*i) (m%16) (by omega) (by omega)
  have b := nib_check (2*i+1) (m >>> 4) (by omega) (by rw [Nat.shiftRight_eq_div_pow];omega)
  rw [show 4*(2*i) = 8*i by omega] at a
  rw [show 4*(2*i+1) = 8*i+4 by omega] at b
  have z := a.both b
  have u := unroll 4 m (8*i)
  rw [show (2^4 : Nat) = 16 by decide] at u
  rw [u] at z
  unfold octet
  rw [via_eq,via_eq,show Nat.mod (Nat.shiftRight m 4) 16 = m >>> 4 from Nat.mod_eq_of_lt (show m >>> 4 < 16 by rw [Nat.shiftRight_eq_div_pow];omega)]
  exact z
lemma wide_ok (i m : Nat) (hi : i < 2) (hm : m < 65536) :
    Good (m <<< (16*i)) (wide (16*i) m) := by
  have a := octet_ok (2*i) (m%256) (by omega) (by omega)
  have b := octet_ok (2*i+1) (m >>> 8) (by omega) (by rw [Nat.shiftRight_eq_div_pow];omega)
  rw [show 8*(2*i) = 16*i by omega] at a
  rw [show 8*(2*i+1) = 16*i+8 by omega] at b
  have z := a.both b
  have u := unroll 8 m (16*i)
  rw [show (2^8 : Nat) = 256 by decide] at u
  rw [u] at z
  unfold wide
  rw [via_eq,via_eq,show Nat.mod (Nat.shiftRight m 8) 256 = m >>> 8 from Nat.mod_eq_of_lt (show m >>> 8 < 256 by rw [Nat.shiftRight_eq_div_pow];omega)]
  exact z
lemma packed_ok (m : Nat) (hm : m < 2^32) : Good m (packed m) := by
  have z := (wide_ok 0 (m%65536) (by decide) (by omega)).both
    (wide_ok 1 (m >>> 16) (by decide) (by rw [Nat.shiftRight_eq_div_pow];omega))
  have u := unroll 16 m 0
  rw [show (2^16 : Nat) = 65536 by decide] at u
  rw [show (16:Nat)*0 = 0 by decide,show (16:Nat)*1 = 0+16 by decide,u,Nat.shiftLeft_zero] at z
  unfold packed;rw [via_eq,via_eq]
  exact z
def mix (p : Nat) := (p*3340501287) ^^^ (p*1645693717)
lemma mix_step (p : Nat) (h : p % 2^64 < 2^32) :
    mix p = mix (p % 2^64) + 2^64 * mix (p / 2^64) := by
  have scale (k : Nat) (hk : k < 2^32) :
      p*k % 2^64 = (p%2^64)*k ∧ p*k / 2^64 = p/2^64*k := by
    have q : p%2^64*k < 2^64 := by
      exact (show p % 2^64 * k < 2^32 * 2^32 from Nat.mul_lt_mul_of_lt_of_lt h hk)
    have eq := congrArg (· * k) (Nat.mod_add_div p (2^64)).symm
    simp only [Nat.add_mul,Nat.mul_assoc] at eq
    rw [eq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide),
      Nat.mod_eq_of_lt q,Nat.div_eq_of_lt q,Nat.zero_add]
    exact ⟨rfl,rfl⟩
  have a := scale 3340501287 (by decide)
  have b := scale 1645693717 (by decide)
  have e := (Nat.mod_add_div (mix p) (2^64)).symm
  unfold mix at *
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,a.1,a.2,b.1,b.2] at e
  exact e
lemma mix_sum (n p : Nat) (hp : p < 2^(64*n)) (s : ∀ i < n, slot p i < 2^32) :
    mix p % 18446744073709551615 =
      ((List.finRange n).map fun i => mix (slot p i.val)).sum % 18446744073709551615 := by
  induction n generalizing p with
  | zero =>
    have : p = 0 := by simp at hp;omega
    subst p; simp [mix]
  | succ n ih =>
    have step (i : Nat) : slot p (i+1) = slot (p/2^64) i := by
      rw [slot,slot,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
        ←pow_add,Nat.mul_succ,Nat.add_comm 64]
    have a := ih (p/2^64)
      (by rw [Nat.div_lt_iff_lt_mul (by decide),←pow_add]; rwa [Nat.mul_succ] at hp)
      (fun i hi => by rw [←step]; exact s _ (by omega))
    rw [mix_step p (s 0 (by omega)),List.finRange_succ,List.map_cons,List.sum_cons,List.map_map]
    simp only [Function.comp_def,Fin.val_succ,step]
    rw [Nat.add_mod,Nat.mul_mod,a,
      show 2^64 % (18446744073709551615 : Nat) = 1 by decide,Nat.one_mul,Nat.mod_mod]
    exact (Nat.add_mod _ _ _).symm
lemma express {m : Nat} (hm : m < 2^32) : mix (packed m) % 18446744073709551615 =
    ((List.finRange 16).map fun h => mix (rotate h m)).sum % 18446744073709551615 := by
  have b := packed_ok m hm
  have h := mix_sum 16 (packed m) b.1 (fun i hi => by
    rw [b.2 ⟨i,hi⟩]
    exact rotateBound ..)
  simp_rw [b.2] at h
  exact h
lemma quick_rotate (g : Rot) {m : Nat} (hm : m < 2^32) :
    quick (rotate g m) = quick m := by
  have perm : ((List.finRange 16).map (rearrange g)).Perm (List.finRange 16) := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map (rearrange g).injective)
      (List.nodup_finRange _)).mpr ?_
    intro x
    obtain ⟨y,rfl⟩ := (rearrange g).surjective x
    exact ⟨fun _ => List.mem_finRange _,fun _ => List.mem_map.mpr ⟨_,List.mem_finRange y,rfl⟩⟩
  have sm : ∀ {a b : List Nat}, a.Perm b → a.sum = b.sum := by
    intro a b q
    induction q with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp [Nat.add_left_comm]
    | trans _ _ h1 h2 => exact h1.trans h2
  have h : ((List.finRange 16).map fun j => mix (rotate j (rotate g m))).sum =
      ((List.finRange 16).map fun j => mix (rotate j m)).sum := by
    simp only [rotate_prod]
    have t := sm (perm.map fun j => mix (rotate j m))
    rw [List.map_map] at t
    exact t
  have a : mix (packed (rotate g m)) % 18446744073709551615 =
      mix (packed m) % 18446744073709551615 := by
    rw [express (rotateBound ..),express hm,h]
  unfold quick fingerprint
  rw [show Nat.mod (Nat.xor (Nat.mul (packed (rotate g m)) 3340501287)
    (Nat.mul (packed (rotate g m)) 1645693717)) 18446744073709551615 = _ from a]
  rfl
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
def pairTag (f : Nat) : Nat := if f == 3 || f == 5 || f == 6 || f == 9 || f == 10 || f == 12 then f else 15
def tag (f : Nat) := pairTag (sideA f) + 16 * pairTag (sideB f)
def bitTag (f : Nat) : Nat :=
  if f == 3 then 1 else if f == 5 then 2 else if f == 6 then 4 else
  if f == 9 then 8 else if f == 10 then 16 else if f == 12 then 32 else 0
def request (f : Nat) := bitTag (sideA f) ||| (bitTag (sideB f) <<< 6)
def points (z : Nat) := Nat.mod z 256
def admittedMask (z : Nat) := Nat.mod (Nat.shiftRight z 8) 4096
def value (z : Nat) := Nat.mod (Nat.shiftRight z 20) 16
def strip : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => if Nat.beq z 0 then [] else (Nat.mod z 16777216) :: strip n (Nat.shiftRight z 24)
def register (m : Nat) := strip 7 (extra m)
def Minimal (g : Rot) (m : Nat) := ∀ j : Rot, rotate g m ≤ rotate j m
def Hit (z f t : Nat) :=
  points z = tag f ∧ admittedMask z &&& request t = request t
def Fires (m f t n : Nat) : Prop :=
  (n = 1 ∧ quick m ≠ 0) ∨ (quick m = 2 ∧ ∃ g : Rot, Minimal g m ∧
    ∃ z ∈ register (rotate g m), value z = n ∧ Hit z (flags g f) (flags g t))
noncomputable def score (m f t : Nat) : Nat := by
  classical
  exact Nat.findGreatest (Fires m f t) 9
lemma score_bound (m f t : Nat) : score m f t ≤ 9 := by
  classical
  exact Nat.findGreatest_le _
lemma minimal_step (g h : Rot) (m : Nat) : Minimal h (rotate g m) ↔ Minimal (prodRot g h) m := by
  simp only [Minimal,rotate_prod]
  refine ⟨fun q i => ?_,fun q i => q _⟩
  obtain ⟨j,rfl⟩ := (rearrange g).surjective i
  exact q j
lemma fires_rotate (g : Rot) {m : Nat} (hm : m < 2^32) (f t n : Nat) :
    Fires (rotate g m) (flags g f) (flags g t) n ↔ Fires m f t n := by
  simp only [Fires,quick_rotate g hm,minimal_step,rotate_prod,flags_prod]
  refine or_congr_right $ and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨h,u,v⟩
    exact ⟨prodRot g h,u,v⟩
  · rintro ⟨i,u,v⟩
    obtain ⟨h,rfl⟩ := (rearrange g).surjective i
    exact ⟨h,u,v⟩
lemma score_rotate (g : Rot) {m : Nat} (hm : m < 2^32) (f t : Nat) :
    score (rotate g m) (flags g f) (flags g t) = score m f t := by
  classical
  exact le_antisymm (Nat.findGreatest_mono_left (fun n => (fires_rotate g hm f t n).mp) _)
    (Nat.findGreatest_mono_left (fun n => (fires_rotate g hm f t n).mpr) _)
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
def packedSlot (p i : Nat) := Nat.mod (Nat.shiftRight p (Nat.mul 64 i)) 18446744073709551616
def ftag (f : Nat) := Nat.mod (Nat.shiftRight 0xfffffffcfffaf9fffff6f5fff3fffffffffffffcfffaf9fffff6f5fff3fffffffffffffcfffaf9fffff6f5fff3ffffffcfcfcfcccfcac9cfcfc6c5cfc3cfcfcffffffffcfffaf9fffff6f5fff3ffffffafafafacafaaa9afafa6a5afa3afafaf9f9f9f9c9f9a999f9f96959f939f9f9ffffffffcfffaf9fffff6f5fff3fffffffffffffcfffaf9fffff6f5fff3ffffff6f6f6f6c6f6a696f6f66656f636f6f6f5f5f5f5c5f5a595f5f56555f535f5f5ffffffffcfffaf9fffff6f5fff3ffffff3f3f3f3c3f3a393f3f36353f333f3f3ffffffffcfffaf9fffff6f5fff3fffffffffffffcfffaf9fffff6f5fff3fffffffffffffcfffaf9fffff6f5fff3ffffff (Nat.mul 8 f)) 256
def freq (f : Nat) :=
  Nat.mod (Nat.shiftRight 0x200000100080000000040020000010000000000000000000200000100080000000040020000010000000000000000000200000100080000000040020000010000000008008008008208008108088008008048028008018008008000000000000200000100080000000040020000010000000004004004004204004104084004004044024004014004004002002002002202002102082002002042022002012002002000000000000200000100080000000040020000010000000000000000000200000100080000000040020000010000000001001001001201001101081001001041021001011001001000800800800a0080090088080080084082080081080080080000000000020000010008000000004002000001000000000040040040060040050048040040044042040041040040040000000000020000010008000000004002000001000000000000000000020000010008000000004002000001000000000000000000020000010008000000004002000001000000000 (Nat.mul 12 f)) 4096
def ff (g : Rot) (m : Nat) := Nat.mod (Nat.shiftRight 0xffef7f6fbfaf3f2fdfcf5f4f9f8f1f0ff7e77767b7a73727d7c7574797871707fbeb7b6bbbab3b2bdbcb5b4b9b8b1b0bf3e37363b3a33323d3c3534393831303fded7d6dbdad3d2dddcd5d4d9d8d1d0df5e57565b5a53525d5c5554595851505f9e97969b9a93929d9c9594999891909f1e17161b1a13121d1c1514191811101feee7e6ebeae3e2edece5e4e9e8e1e0ef6e67666b6a63626d6c6564696861606faea7a6abaaa3a2adaca5a4a9a8a1a0af2e27262b2a23222d2c2524292821202fcec7c6cbcac3c2cdccc5c4c9c8c1c0cf4e47464b4a43424d4c4544494841404f8e87868b8a83828d8c8584898881808f0e07060b0a03020d0c0504090801000ffdfefcf7f5f6f4fbf9faf8f3f1f2f0ffbdbebcb7b5b6b4bbb9bab8b3b1b2b0bfdddedcd7d5d6d4dbd9dad8d3d1d2d0df9d9e9c979596949b999a98939192909fedeeece7e5e6e4ebe9eae8e3e1e2e0efadaeaca7a5a6a4aba9aaa8a3a1a2a0afcdceccc7c5c6c4cbc9cac8c3c1c2c0cf8d8e8c878586848b898a88838182808f7d7e7c777576747b797a78737172707f3d3e3c373536343b393a38333132303f5d5e5c575556545b595a58535152505f1d1e1c171516141b191a18131112101f6d6e6c676566646b696a68636162606f2d2e2c272526242b292a28232122202f4d4e4c474546444b494a48434142404f0d0e0c070506040b090a08030102000ffbfdf9fefafcf8f7f3f5f1f6f2f4f0ffdbddd9dedadcd8d7d3d5d1d6d2d4d0dfebede9eeeaece8e7e3e5e1e6e2e4e0efcbcdc9cecaccc8c7c3c5c1c6c2c4c0cf7b7d797e7a7c7877737571767274707f5b5d595e5a5c5857535551565254505f6b6d696e6a6c6867636561666264606f4b4d494e4a4c4847434541464244404fbbbdb9bebabcb8b7b3b5b1b6b2b4b0bf9b9d999e9a9c9897939591969294909fabada9aeaaaca8a7a3a5a1a6a2a4a0af8b8d898e8a8c8887838581868284808f3b3d393e3a3c3837333531363234303f1b1d191e1a1c1817131511161214101f2b2d292e2a2c2827232521262224202f0b0d090e0a0c0807030501060204000ff7fbf3fdf5f9f1fef6faf2fcf4f8f0ffe7ebe3ede5e9e1eee6eae2ece4e8e0ef777b737d7579717e767a727c7478707f676b636d6569616e666a626c6468606fb7bbb3bdb5b9b1beb6bab2bcb4b8b0bfa7aba3ada5a9a1aea6aaa2aca4a8a0af373b333d3539313e363a323c3438303f272b232d2529212e262a222c2428202fd7dbd3ddd5d9d1ded6dad2dcd4d8d0dfc7cbc3cdc5c9c1cec6cac2ccc4c8c0cf575b535d5559515e565a525c5458505f474b434d4549414e464a424c4448404f979b939d9599919e969a929c9498909f878b838d8589818e868a828c8488808f171b131d1519111e161a121c1418101f070b030d0509010e060a020c0408000ff7fef6fdf5fcf4fbf3faf2f9f1f8f0ffd7ded6ddd5dcd4dbd3dad2d9d1d8d0dfb7beb6bdb5bcb4bbb3bab2b9b1b8b0bf979e969d959c949b939a92999198909f777e767d757c747b737a72797178707f575e565d555c545b535a52595158505f373e363d353c343b333a32393138303f171e161d151c141b131a12191118101fe7eee6ede5ece4ebe3eae2e9e1e8e0efc7cec6cdc5ccc4cbc3cac2c9c1c8c0cfa7aea6ada5aca4aba3aaa2a9a1a8a0af878e868d858c848b838a82898188808f676e666d656c646b636a62696168606f474e464d454c444b434a42494148404f272e262d252c242b232a22292128202f070e060d050c040b030a02090108000ffbf7f3fefaf6f2fdf9f5f1fcf8f4f0ffbbb7b3bebab6b2bdb9b5b1bcb8b4b0bf7b77737e7a76727d7975717c7874707f3b37333e3a36323d3935313c3834303febe7e3eeeae6e2ede9e5e1ece8e4e0efaba7a3aeaaa6a2ada9a5a1aca8a4a0af6b67636e6a66626d6965616c6864606f2b27232e2a26222d2925212c2824202fdbd7d3dedad6d2ddd9d5d1dcd8d4d0df9b97939e9a96929d9995919c9894909f5b57535e5a56525d5955515c5854505f1b17131e1a16121d1915111c1814101fcbc7c3cecac6c2cdc9c5c1ccc8c4c0cf8b87838e8a86828d8985818c8884808f4b47434e4a46424d4945414c4844404f0b07030e0a06020d0905010c0804000ffdfbf9f7f5f3f1fefcfaf8f6f4f2f0ff7d7b79777573717e7c7a78767472707fedebe9e7e5e3e1eeeceae8e6e4e2e0ef6d6b69676563616e6c6a68666462606fdddbd9d7d5d3d1dedcdad8d6d4d2d0df5d5b59575553515e5c5a58565452505fcdcbc9c7c5c3c1cecccac8c6c4c2c0cf4d4b49474543414e4c4a48464442404fbdbbb9b7b5b3b1bebcbab8b6b4b2b0bf3d3b39373533313e3c3a38363432303fadaba9a7a5a3a1aeacaaa8a6a4a2a0af2d2b29272523212e2c2a28262422202f9d9b99979593919e9c9a98969492909f1d1b19171513111e1c1a18161412101f8d8b89878583818e8c8a88868482808f0d0b09070503010e0c0a08060402000ffefdfcfbfaf9f8f7f6f5f4f3f2f1f0ffeeedecebeae9e8e7e6e5e4e3e2e1e0efdedddcdbdad9d8d7d6d5d4d3d2d1d0dfcecdcccbcac9c8c7c6c5c4c3c2c1c0cfbebdbcbbbab9b8b7b6b5b4b3b2b1b0bfaeadacabaaa9a8a7a6a5a4a3a2a1a0af9e9d9c9b9a999897969594939291909f8e8d8c8b8a898887868584838281808f7e7d7c7b7a797877767574737271707f6e6d6c6b6a696867666564636261606f5e5d5c5b5a595857565554535251505f4e4d4c4b4a494847464544434241404f3e3d3c3b3a393837363534333231303f2e2d2c2b2a292827262524232221202f1e1d1c1b1a191817161514131211101f0e0d0c0b0a090807060504030201000fff7fbf3fdf5f9f1fef6faf2fcf4f8f0efe7ebe3ede5e9e1eee6eae2ece4e8e07f777b737d7579717e767a727c7478706f676b636d6569616e666a626c646860bfb7bbb3bdb5b9b1beb6bab2bcb4b8b0afa7aba3ada5a9a1aea6aaa2aca4a8a03f373b333d3539313e363a323c3438302f272b232d2529212e262a222c242820dfd7dbd3ddd5d9d1ded6dad2dcd4d8d0cfc7cbc3cdc5c9c1cec6cac2ccc4c8c05f575b535d5559515e565a525c5458504f474b434d4549414e464a424c4448409f979b939d9599919e969a929c9498908f878b838d8589818e868a828c8488801f171b131d1519111e161a121c1418100f070b030d0509010e060a020c040800fffbfdf9fefafcf8f7f3f5f1f6f2f4f0dfdbddd9dedadcd8d7d3d5d1d6d2d4d0efebede9eeeaece8e7e3e5e1e6e2e4e0cfcbcdc9cecaccc8c7c3c5c1c6c2c4c07f7b7d797e7a7c7877737571767274705f5b5d595e5a5c5857535551565254506f6b6d696e6a6c6867636561666264604f4b4d494e4a4c484743454146424440bfbbbdb9bebabcb8b7b3b5b1b6b2b4b09f9b9d999e9a9c989793959196929490afabada9aeaaaca8a7a3a5a1a6a2a4a08f8b8d898e8a8c8887838581868284803f3b3d393e3a3c3837333531363234301f1b1d191e1a1c1817131511161214102f2b2d292e2a2c2827232521262224200f0b0d090e0a0c080703050106020400fffdfefcf7f5f6f4fbf9faf8f3f1f2f0bfbdbebcb7b5b6b4bbb9bab8b3b1b2b0dfdddedcd7d5d6d4dbd9dad8d3d1d2d09f9d9e9c979596949b999a9893919290efedeeece7e5e6e4ebe9eae8e3e1e2e0afadaeaca7a5a6a4aba9aaa8a3a1a2a0cfcdceccc7c5c6c4cbc9cac8c3c1c2c08f8d8e8c878586848b898a88838182807f7d7e7c777576747b797a78737172703f3d3e3c373536343b393a38333132305f5d5e5c575556545b595a58535152501f1d1e1c171516141b191a18131112106f6d6e6c676566646b696a68636162602f2d2e2c272526242b292a28232122204f4d4e4c474546444b494a48434142400f0d0e0c070506040b090a0803010200fffef7f6fbfaf3f2fdfcf5f4f9f8f1f07f7e77767b7a73727d7c757479787170bfbeb7b6bbbab3b2bdbcb5b4b9b8b1b03f3e37363b3a33323d3c353439383130dfded7d6dbdad3d2dddcd5d4d9d8d1d05f5e57565b5a53525d5c5554595851509f9e97969b9a93929d9c9594999891901f1e17161b1a13121d1c151419181110efeee7e6ebeae3e2edece5e4e9e8e1e06f6e67666b6a63626d6c656469686160afaea7a6abaaa3a2adaca5a4a9a8a1a02f2e27262b2a23222d2c252429282120cfcec7c6cbcac3c2cdccc5c4c9c8c1c04f4e47464b4a43424d4c4544494841408f8e87868b8a83828d8c8584898881800f0e07060b0a03020d0c050409080100fffdfbf9f7f5f3f1fefcfaf8f6f4f2f07f7d7b79777573717e7c7a7876747270efedebe9e7e5e3e1eeeceae8e6e4e2e06f6d6b69676563616e6c6a6866646260dfdddbd9d7d5d3d1dedcdad8d6d4d2d05f5d5b59575553515e5c5a5856545250cfcdcbc9c7c5c3c1cecccac8c6c4c2c04f4d4b49474543414e4c4a4846444240bfbdbbb9b7b5b3b1bebcbab8b6b4b2b03f3d3b39373533313e3c3a3836343230afadaba9a7a5a3a1aeacaaa8a6a4a2a02f2d2b29272523212e2c2a28262422209f9d9b99979593919e9c9a98969492901f1d1b19171513111e1c1a18161412108f8d8b89878583818e8c8a88868482800f0d0b09070503010e0c0a0806040200fffbf7f3fefaf6f2fdf9f5f1fcf8f4f0bfbbb7b3bebab6b2bdb9b5b1bcb8b4b07f7b77737e7a76727d7975717c7874703f3b37333e3a36323d3935313c383430efebe7e3eeeae6e2ede9e5e1ece8e4e0afaba7a3aeaaa6a2ada9a5a1aca8a4a06f6b67636e6a66626d6965616c6864602f2b27232e2a26222d2925212c282420dfdbd7d3dedad6d2ddd9d5d1dcd8d4d09f9b97939e9a96929d9995919c9894905f5b57535e5a56525d5955515c5854501f1b17131e1a16121d1915111c181410cfcbc7c3cecac6c2cdc9c5c1ccc8c4c08f8b87838e8a86828d8985818c8884804f4b47434e4a46424d4945414c4844400f0b07030e0a06020d0905010c080400fff7fef6fdf5fcf4fbf3faf2f9f1f8f0dfd7ded6ddd5dcd4dbd3dad2d9d1d8d0bfb7beb6bdb5bcb4bbb3bab2b9b1b8b09f979e969d959c949b939a92999198907f777e767d757c747b737a72797178705f575e565d555c545b535a52595158503f373e363d353c343b333a32393138301f171e161d151c141b131a1219111810efe7eee6ede5ece4ebe3eae2e9e1e8e0cfc7cec6cdc5ccc4cbc3cac2c9c1c8c0afa7aea6ada5aca4aba3aaa2a9a1a8a08f878e868d858c848b838a82898188806f676e666d656c646b636a62696168604f474e464d454c444b434a42494148402f272e262d252c242b232a22292128200f070e060d050c040b030a0209010800fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a3a2a1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a898887868584838281807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a696867666564636261605f5e5d5c5b5a595857565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b3a393837363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100 (Nat.mul 8 (Nat.add (Nat.mul 256 g.val) (Nat.mod m 256)))) 256
def lowBit (x mask bit : Nat) := if (x &&& mask) == 0 then bit else 0
def canSide (m : Nat) : Nat :=
  lowBit m 0x0012 1 ||| lowBit m 0x0104 2 ||| lowBit m 0x0240 4 |||
  lowBit m 0x1008 8 ||| lowBit m 0x2080 16 ||| lowBit m 0x4800 32
def can (m : Nat) := canSide m ||| (canSide (m >>> 16) <<< 6)
def allowed (z q : Nat) := Nat.beq (Nat.land (admittedMask z) q) q
def pick (a b : Nat) := if Nat.ble a b then a else b
def minimum (p : Nat) := (pick (pick (pick (pick (packedSlot p 0) (packedSlot p 1)) (pick (packedSlot p 2) (packedSlot p 3))) (pick (pick (packedSlot p 4) (packedSlot p 5)) (pick (packedSlot p 6) (packedSlot p 7)))) (pick (pick (pick (packedSlot p 8) (packedSlot p 9)) (pick (packedSlot p 10) (packedSlot p 11))) (pick (pick (packedSlot p 12) (packedSlot p 13)) (pick (packedSlot p 14) (packedSlot p 15)))))
abbrev Entry := Rot × Nat
def pushIf (p k : Nat) (g : Rot) (tail : List Entry) :=
  if Nat.beq (packedSlot p g.val) k then
    (strip 7 (via extra k)).foldr (fun z q => (g,z)::q) tail
  else tail
def rawMessages (m : Nat) : List Entry :=
  if Nat.beq (via quick m) 2 then
    let p := via packed m
    let k := minimum p
    (pushIf p k 0 (pushIf p k 1 (pushIf p k 2 (pushIf p k 3 (pushIf p k 4 (pushIf p k 5 (pushIf p k 6 (pushIf p k 7 (pushIf p k 8 (pushIf p k 9 (pushIf p k 10 (pushIf p k 11 (pushIf p k 12 (pushIf p k 13 (pushIf p k 14 (pushIf p k 15 []))))))))))))))))
  else []
def messages (m : Nat) := Nat.casesOn (motive:=fun _ => List Entry) (Nat.add m 1) [] rawMessages
def score_can (x : Nat) (g : Rot) := via can (packedSlot (via packed x) g.val)
def floorEntry (f w : Nat) (e : Entry) : Nat :=
  if (Nat.beq (points e.2) (ftag (ff e.1 f))) && allowed e.2 (score_can w e.1)
  then if Nat.ble (value e.2) 9 then value e.2 else 0 else 0
def floor (m f w : Nat) := (messages m).foldr
  (fun e n => if Nat.ble (floorEntry f w e) n then n else (floorEntry f w e)) (if Nat.beq (via quick m) 0 then 0 else 1)
def maskEntry (e : Entry) : Nat := ff (invRot e.1) (points e.2)
def incoming (m t k : Nat) : List Nat :=
  ((messages m).filter fun e => Nat.ble k (value e.2) && allowed e.2 (freq (ff e.1 t))).map maskEntry
def meet (x y : Nat) : Bool := !(Nat.beq ((x &&& y)%16) 0 || Nat.beq ((x &&& y)>>>4) 0)
def viable (a b c : List Nat) := a.any fun x => b.any fun y =>
  meet x y && c.any fun z => meet x z && meet y z
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
lemma fastTags : ∀ i : Fin 256, ftag i.val = tag i.val ∧ freq i.val = request i.val := by
  decide +kernel
lemma fastFlags (g : Rot) (m : Nat) : ff g m = flags g m := by
  have t : ∀ i : Rot, ∀ n : Fin 256, ff i n.val = flags i n.val := by
    intro i
    rcases (by decide : ∀ j : Rot, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15) i with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have e : flags g (m%256) = flags g m := by
    apply flagEq (flagsBound ..) (flagsBound ..)
    intro s i
    rw [flagsBit,flagsBit]
    exact low _ _ 8 (by unfold ofs;split <;> omega)
  rw [←e,←t g ⟨m%256,by omega⟩]
  change ff g m = ff g (m%256)
  unfold ff
  rw [show Nat.mod (m%256) 256 = Nat.mod m 256 from Nat.mod_mod _ _]
lemma ft (g : Rot) (m : Nat) : ftag (ff g m) = tag (flags g m) := by
  rw [fastFlags]
  exact (fastTags ⟨_,flagsBound ..⟩).1
lemma fr (g : Rot) (m : Nat) : freq (ff g m) = request (flags g m) := by
  rw [fastFlags]
  exact (fastTags ⟨_,flagsBound ..⟩).2
lemma sliced (p i : Nat) : packedSlot p i = slot p i := rfl
lemma pick_le (a b x : Nat) : x ≤ pick a b ↔ x ≤ a ∧ x ≤ b := by
  unfold pick
  simp only [Nat.ble_eq]
  split <;> omega
lemma lower (p x : Nat) : x ≤ minimum p ↔ ∀ i : Rot, x ≤ slot p i.val := by
  simp only [minimum,pick_le,sliced]
  rw [show (∀ i : Rot, x ≤ slot p i.val) ↔ ∀ i ∈ List.finRange 16, x ≤ slot p i.val by
       simp]
  rw [show List.finRange 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide]
  simp [and_assoc]
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
lemma onePush (p k : Nat) (i g : Rot) (z : Nat) (tail : List Entry) :
    (g,z) ∈ pushIf p k i tail ↔
    (g=i ∧ slot p g.val = k ∧ z ∈ register k) ∨ (g,z) ∈ tail := by
  have t (l : List Nat) : (g,z) ∈ l.foldr (fun r q => (i,r)::q) tail ↔
      (g=i ∧ z ∈ l) ∨ (g,z) ∈ tail := by
    induction l with
    | nil => simp
    | cons h l ih =>
      rw [List.foldr_cons,List.mem_cons,ih,List.mem_cons,Prod.mk.injEq]
      tauto
  unfold pushIf
  rw [via_eq,sliced]
  split
  · next h =>
      rw [t]
      have a : slot p i.val = k := Nat.beq_eq.mp h
      by_cases e : g = i
      · subst g;simp [a,register]
      simp [e]
  next h =>
    have a : slot p i.val ≠ k := fun e => h (Nat.beq_eq.mpr e)
    by_cases e : g = i
    · subst g; simp [a]
    simp [e]
lemma manyPush (p k : Nat) (g : Rot) (z : Nat) (L : List Rot) :
    (g,z) ∈ L.foldr (pushIf p k) [] ↔ g ∈ L ∧ slot p g.val = k ∧ z ∈ register k := by
  induction L with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons,onePush,ih,List.mem_cons]
    tauto
def indices : List Rot := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
lemma filter_mem (u : Nat) (L : List Entry) (e : Entry) :
    e ∈ (if Nat.beq u 2 then L else []) ↔ u = 2 ∧ e ∈ L := by
  by_cases a : u = 2 <;> simp [a,Nat.beq_eq]
lemma dispatch (u p : Nat) (g : Rot) (z : Nat) :
    (g,z) ∈ (if Nat.beq u 2 then indices.foldr (pushIf p (minimum p)) [] else []) ↔
    u = 2 ∧ slot p g.val = minimum p ∧ z ∈ register (slot p g.val) := by
  have q : g ∈ indices := (by decide : ∀ i : Rot, i ∈ indices) g
  simp only [filter_mem,manyPush,q,true_and]
  exact and_congr_right (fun _ => and_congr_right (fun e => by rw [e]))
lemma pack_seq (p k : Nat) : indices.foldr (pushIf p k) [] =
    (pushIf p k 0 (pushIf p k 1 (pushIf p k 2 (pushIf p k 3 (pushIf p k 4 (pushIf p k 5 (pushIf p k 6 (pushIf p k 7 (pushIf p k 8 (pushIf p k 9 (pushIf p k 10 (pushIf p k 11 (pushIf p k 12 (pushIf p k 13 (pushIf p k 14 (pushIf p k 15 [])))))))))))))))) := by
  simp only [indices,List.foldr_cons,List.foldr_nil]
lemma msg_unfold (m : Nat) : messages m = rawMessages m := rfl
lemma msg_mem {m z : Nat} {g : Rot} (hm : m < 2^32) :
    (g,z) ∈ messages m ↔ quick m = 2 ∧ Minimal g m ∧ z ∈ register (rotate g m) := by
  have b := packed_ok m hm
  have eq : slot (packed m) g.val = minimum (packed m) ↔ Minimal g m := by
    have le := (lower (packed m) _).mp le_rfl
    refine ⟨fun h j => ?_,fun h => le_antisymm ?_ (le _)⟩
    · rw [←b.2,←b.2,h]
      exact le _
    apply (lower _ _).mpr
    intro i
    rw [b.2,b.2]; exact h i
  rw [msg_unfold]
  unfold rawMessages
  rw [←pack_seq,dispatch,via_eq,via_eq,eq,b.2]
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
lemma bits_pair {m i j : Nat} (a : m.testBit i = false) (b : m.testBit j = false) :
    m &&& ((1 <<< i) ||| (1 <<< j)) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases u : k=i
  · subst k; simp [a]
  by_cases v : k=j
  · subst k; simp [b]
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow,Ne.symm u,Ne.symm v]
lemma readyBit {k x : Nat} (h : x.testBit k = true) : x &&& (1 <<< k) = 1 <<< k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases u : k=i
  · subst i; simp [h]
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow,u,Ne.symm u]
lemma ready {f m : Nat} (h : Respects f m) : canSide m &&& bitTag f = bitTag f := by
  by_cases a : IsTwo f
  · specialize h a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl
    · have b : m &&& 0x0012 = 0 := bits_pair (i:=1) (j:=4)
        (Bool.eq_false_iff.mpr (h 0 1 (by decide) (by decide)))
        (Bool.eq_false_iff.mpr (h 1 0 (by decide) (by decide)))
      rw [show bitTag 3 = 1 <<< 0 by decide]
      apply readyBit
      simp only [canSide,Nat.testBit_or]
      simp [lowBit,b,show (1:Nat).testBit 0 = true by decide]
    · have b : m &&& 0x0104 = 0 := bits_pair (i:=2) (j:=8)
        (Bool.eq_false_iff.mpr (h 0 2 (by decide) (by decide)))
        (Bool.eq_false_iff.mpr (h 2 0 (by decide) (by decide)))
      rw [show bitTag 5 = 1 <<< 1 by decide]
      apply readyBit
      simp only [canSide,Nat.testBit_or]
      simp [lowBit,b,show (2:Nat).testBit 1 = true by decide]
    · have b : m &&& 0x0240 = 0 := bits_pair (i:=6) (j:=9)
        (Bool.eq_false_iff.mpr (h 1 2 (by decide) (by decide)))
        (Bool.eq_false_iff.mpr (h 2 1 (by decide) (by decide)))
      rw [show bitTag 6 = 1 <<< 2 by decide]
      apply readyBit
      simp only [canSide,Nat.testBit_or]
      simp [lowBit,b,show (4:Nat).testBit 2 = true by decide]
    · have b : m &&& 0x1008 = 0 := bits_pair (i:=3) (j:=12)
        (Bool.eq_false_iff.mpr (h 0 3 (by decide) (by decide)))
        (Bool.eq_false_iff.mpr (h 3 0 (by decide) (by decide)))
      rw [show bitTag 9 = 1 <<< 3 by decide]
      apply readyBit
      simp only [canSide,Nat.testBit_or]
      simp [lowBit,b,show (8:Nat).testBit 3 = true by decide]
    · have b : m &&& 0x2080 = 0 := bits_pair (i:=7) (j:=13)
        (Bool.eq_false_iff.mpr (h 1 3 (by decide) (by decide)))
        (Bool.eq_false_iff.mpr (h 3 1 (by decide) (by decide)))
      rw [show bitTag 10 = 1 <<< 4 by decide]
      apply readyBit
      simp only [canSide,Nat.testBit_or]
      simp [lowBit,b,show (16:Nat).testBit 4 = true by decide]
    · have b : m &&& 0x4800 = 0 := bits_pair (i:=11) (j:=14)
        (Bool.eq_false_iff.mpr (h 2 3 (by decide) (by decide)))
        (Bool.eq_false_iff.mpr (h 3 2 (by decide) (by decide)))
      rw [show bitTag 12 = 1 <<< 5 by decide]
      apply readyBit
      simp only [canSide,Nat.testBit_or]
      simp [lowBit,b,show (32:Nat).testBit 5 = true by decide]
  · simp [IsTwo] at a
    simp [bitTag,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2]
def part (s : Bool) (x : Nat) := if s then sideB x else sideA x
lemma part_bit (s : Bool) (x : Nat) (i : J) :
    (part s x).testBit i.val = x.testBit (ofs s 4+i.val) := by
  cases s
  · simpa [part,sideA,ofs] using low x i.val 4 i.isLt
  · simpa [part,sideB,ofs,Nat.shiftRight_eq_div_pow] using Nat.testBit_shiftRight (i:=4) (j:=i.val) x
lemma two_tag (f : Nat) : IsTwo f ↔ pairTag f ≠ 15 := by
  unfold pairTag IsTwo
  split <;> simp_all <;> omega
lemma pairTag_lt (f : Nat) : pairTag f < 16 := by
  unfold pairTag; split
  · next h => simp only [Bool.or_eq_true,beq_iff_eq] at h;omega
  decide
lemma tag_lt (x : Nat) : tag x < 256 := by
  have a := pairTag_lt (sideA x)
  have b := pairTag_lt (sideB x)
  unfold tag;omega
lemma part_tag (b : Bool) (x : Nat) : part b (tag x) = pairTag (part b x) := by
  have a := pairTag_lt (sideA x)
  unfold tag
  cases b <;> simp only [part,sideA,sideB,if_true,Bool.false_eq_true,if_false] at * <;> omega
lemma part_lt {x : Nat} (a : x < 256) (b : Bool) : part b x < 16 := by
  unfold part sideA sideB;split <;> omega
lemma part_flags (g : Rot) (s : Bool) (x : Nat) :
    part s (flags g x) = perm4 (move g s) (part (s ^^ flip g) x) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases a : i < 4
  · rw [part_bit s _ ⟨i,a⟩,flagsBit,(four _ _).2 ⟨i,a⟩,part_bit]
  rw [high (k:=4) (part_lt (flagsBound g x) s) (by omega),
    high (k:=4) (four _ _).1 (by omega)]
lemma known (x : Nat) (a : x < 256) (g : Rot) :
    tag (flags g x) = flags g (tag x) ∧
    ∀ s, IsTwo (part s (flags g x)) → IsTwo (part (s ^^ flip g) x) := by
  have t : ∀ (i : Rot) (s : Bool) (x : Fin 16),
      pairTag (perm4 (move i s) x.val) = perm4 (move i s) (pairTag x.val) ∧
      (pairTag (perm4 (move i s) x.val) ≠ 15 → pairTag x.val ≠ 15) := by decide +kernel
  constructor
  · apply flagEq (tag_lt ..) (flagsBound ..)
    intro s i
    rw [←part_bit,←part_bit,part_tag,part_flags,part_flags,part_tag]
    rw [(t g s ⟨_,part_lt a (s ^^ flip g)⟩).1]
  intro s
  rw [two_tag,two_tag,part_flags]
  exact (t g s ⟨_,part_lt a (s ^^ flip g)⟩).2
def obeys (f m : Nat) := ∀ s, Respects (part s f) (m >>> ofs s 16)
lemma turn_obeys {f m : Nat} (hf : f < 256) (g : Rot) (p : obeys f m) :
    obeys (flags g f) (rotate g m) := by
  intro s h i j a b
  rw [part_bit,flagsBit] at a b
  rw [Nat.testBit_shiftRight,rotateBit,←Nat.testBit_shiftRight]
  apply p (s ^^ flip g) ((known f hf g).2 s h) (move g s i) (move g s j)
  · rwa [part_bit]
  · rwa [part_bit]
lemma can_request {f m : Nat} (p : obeys f m) :
    can m &&& request f = request f := by
  have a : canSide m &&& bitTag (sideA f) = bitTag (sideA f) := ready (p false)
  have b : canSide (m >>> 16) &&& bitTag (sideB f) = bitTag (sideB f) := ready (p true)
  apply Nat.eq_of_testBit_eq
  intro i
  have lo := congrArg (fun z : Nat => z.testBit i) a
  have hi := congrArg (fun z : Nat => z.testBit (i-6)) b
  simp only [request,can,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft] at lo hi ⊢
  have lemma₀ : ∀ a b c d e : Bool, (a && b) = b → (c && d) = d →
      ((a || (e && c)) && (b || (e && d))) = (b || (e && d)) := by decide
  exact lemma₀ _ _ _ _ _ lo hi
lemma attained {m f t v : Nat} (a : v ≤ 9) (b : Fires m f t v) : v ≤ score m f t := by
  classical
  unfold score
  exact Nat.le_findGreatest a b
lemma active {m f t : Nat} (a : 0 < score m f t) : Fires m f t (score m f t) := by
  classical
  unfold score at *
  exact (Nat.findGreatest_eq_iff.mp rfl).2.1 (Nat.ne_of_gt a)
lemma max_le_all {v z : Nat} (L : List Entry) (u : Entry → Nat) (a : z ≤ v)
    (b : ∀ e ∈ L, u e ≤ v) :
    L.foldr (fun e n => if Nat.ble (u e) n then n else u e) z ≤ v := by
  induction L with
  | nil => exact a
  | cons e l ih =>
    rw [List.foldr_cons]
    split
    · exact ih fun y hy => b y (List.mem_cons_of_mem _ hy)
    exact b _ List.mem_cons_self
lemma obeyHit {z f t w : Nat} (h : points z = tag f ∧ Nat.land (admittedMask z) (can w) = can w)
    (u : can w &&& request t = request t) : Hit z f t := by
  obtain ⟨eq,d⟩ := h
  refine ⟨eq,?_⟩
  have b : admittedMask z &&& can w = can w := d
  calc
    _ = admittedMask z &&& (can w &&& request t) := by rw [u]
    _ = _ := by rw [←Nat.and_assoc,b,u]
lemma single_le {m f t w z : Nat} {g : Rot}
    (q : quick m = 2) (r : Minimal g m) (zr : z ∈ register (rotate g m))
    (p : obeys (flags g t) w) :
    (if (Nat.beq (points z) (tag (flags g f))) && allowed z (can w)
     then if Nat.ble (value z) 9 then value z else 0 else 0) ≤ score m f t := by
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.beq_eq,allowed] at h
    split
    · rename_i h9
      simp only [Nat.ble_eq] at h9
      exact attained (m:=m) (f:=f) (t:=t) (v:=value z) h9
        (.inr ⟨q,g,r,z,zr,rfl,obeyHit h (can_request p)⟩)
    exact Nat.zero_le _
  exact Nat.zero_le _
lemma floor_le {m w t : Nat} (hm : m < 2^32) (hw : w < 2^32) (ht : t < 256)
    (p : obeys t w) (f : Nat) : floor m f w ≤ score m f t := by
  classical
  have one : (if Nat.beq (via quick m) 0 then 0 else 1) ≤ score m f t := by
    rw [via_eq]
    split
    · exact Nat.zero_le _
    · rename_i h
      simp only [Nat.beq_eq] at h
      exact attained (v:=1) (by decide) (Or.inl ⟨rfl,h⟩ : Fires m f t 1)
  refine max_le_all (messages m) (floorEntry f w) one ?_
  rintro ⟨g,z⟩ mem
  obtain ⟨q,r,zr⟩ := (msg_mem hm).mp mem
  have a : obeys (flags g t) (slot (via packed w) g.val) := by
    rw [via_eq,(packed_ok w hw).2]
    exact turn_obeys ht g p
  unfold floorEntry score_can
  rw [ft,sliced,via_eq can]
  exact single_le (f:=f) q r zr a
lemma upper {m t f k : Nat} (hm : m < 2^32) (hf : f < 256)
    (hk : 1 < k) (p : k ≤ score m f t) : tag f ∈ incoming m t k := by
  classical
  have a := active (m:=m) (f:=f) (t:=t) (by omega)
  rcases a with ⟨a,_⟩|⟨q,g,r,z,zr,e,eq,u⟩
  · omega
  apply List.mem_map.mpr
  refine ⟨(g,z),List.mem_filter.mpr ⟨(msg_mem hm).mpr ⟨q,r,zr⟩,?_⟩,?_⟩
  · simp only [Bool.and_eq_true,Nat.ble_eq,allowed,Nat.beq_eq,e,fr]
    exact ⟨p,u⟩
  change ff (invRot g) (points z) = tag f
  rw [fastFlags]
  rw [eq,(known f hf g).1,flags_prod,inverse_prod,flags_id]
  exact tag_lt f
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
def opposite (l r : Nat) (i : Fin 3) := send l r (i+1) ||| send l r (i+2)
def witnessLevel (l r : Nat) (i : Fin 3) :=
  floor (send l r i) (spokeSet l r) (opposite l r i)
def rank (l r : Nat) := let a := witnessLevel l r 0; let b := witnessLevel l r 1; let c := witnessLevel l r 2; let m := if Nat.ble a b then a else b; if Nat.ble m c then m else c
def inverseOptions (l r k : Nat) (i : Fin 3) := incoming (tr (send l r i)) (spokeSet l r) k
def rawBranch (terminal : Nat → Bool) (l r : Nat) : Bool :=
  let k := rank l r
  let ns := inverseOptions l r k
  ((k == 9) && terminal (rectRow l r)) || ((1 < k) && !viable (ns 0) (ns 1) (ns 2))
def branch (term : Nat → Bool) (x y : Nat) : Bool :=
  Nat.casesOn (motive:=fun _ => Bool) (Nat.add x 1) false fun l =>
  Nat.casesOn (motive:=fun _ => Bool) (Nat.add y 1) false fun r => rawBranch term l r
def all3 (f : Fin 3 → Bool) := f 0 && f 1 && f 2
def basic (l r : Nat) := all3 (fun i => via quick (send l r i) != 0)
def backward (l r : Nat) := all3 (fun i => via quick (tr (send l r i)) != 0)
def test (terminal : Nat → Bool) (l r : Nat) :=
  basic l r && (!backward l r || branch terminal l r)
lemma three (f : Fin 3 → Bool) : all3 f = true ↔ ∀ i, f i = true := by
  simp [all3,Fin.forall_fin_succ,and_assoc]
lemma tr_lt {m : Nat} (h : m < 2^32) : tr m < 2^32 := by
  have sm (x d mask : Nat) (a : x < 2^32) (c : mask < 2^(32-d)) (dd : d < 32) :
      let y := (x ^^^ (x >>> d)) &&& mask
      x ^^^ y ^^^ (y <<< d) < 2^32 := by
    intro y
    have yl : y < 2^(32-d) := lt_of_le_of_lt Nat.and_le_right c
    have yt := Nat.mul_lt_mul_of_pos_right yl (Nat.two_pow_pos d)
    rw [←pow_add,Nat.sub_add_cancel dd.le] at yt
    exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow a (lt_of_le_of_lt Nat.and_le_right
      (lt_of_lt_of_le c (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))))) (by rwa [Nat.shiftLeft_eq])
  exact sm _ 6 _ (sm m 3 0x0a0a0a0a h (by decide) (by decide))
    (show (0x00cc00cc:Nat) < 2^(32-6) by decide) (by decide)
lemma sndBound (l r : Nat) (i : Fin 3) : send l r i < 2^32 := by
  unfold send cell; omega
lemma obeys_at {l r : Nat} {g : Fin 3 → Nat} (a : ValidAt l r g) (i : Fin 3) :
    obeys (g i) (opposite l r i) := by
  intro s h j k u v
  have bit (p : Fin 3) :
      ((send l r p) >>> ofs s 16).testBit (4*j.val+k.val) =
      (cell (if s then r else l) p).testBit (4*j.val+k.val) := by
    rw [Nat.testBit_shiftRight,send]
    have a : cell l p < 2^16 := Nat.mod_lt _ (by decide)
    have t := joinBit (cell r p) 16 a s (4*j.val+k.val) (by omega)
    cases s <;> exact t
  rw [opposite,Nat.shiftRight_or_distrib,Nat.testBit_or,bit,bit,←Nat.testBit_or]
  cases s
  · exact (a.2.2 i).1 h j k u v
  · exact (a.2.2 i).2 h j k u v
lemma rank_le {l r : Nat} {g : Fin 3 → Nat} (a : ValidAt l r g) (i : Fin 3) :
    rank l r ≤ score (send l r i) (spokeSet l r) (g i) := by
  have low (a b c : Nat) :
      let n := if Nat.ble a b then a else b
      let k := if Nat.ble n c then n else c
      k ≤ a ∧ k ≤ b ∧ k ≤ c := by
    simp only [Nat.ble_eq];split <;> split <;> omega
  have t := low (witnessLevel l r 0) (witnessLevel l r 1) (witnessLevel l r 2)
  have h : rank l r ≤ witnessLevel l r i := by
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · exact t.1
    · exact t.2.1
    · exact t.2.2
  exact le_trans h (floor_le (sndBound ..) (Nat.or_lt_two_pow (sndBound ..) (sndBound ..))
    (a.1 i) (obeys_at a i) _)
lemma pairTag_ne (f : Nat) : pairTag f ≠ 0 := by
  unfold pairTag;split
  · next h => simp only [Bool.or_eq_true,beq_iff_eq] at h;omega
  decide
lemma joint {f g : Nat} (h : Contact f g) : pairTag f &&& pairTag g ≠ 0 := by
  by_cases a : pairTag f = 15
  · rw [a,Nat.and_comm]
    have t : ∀ i : Fin 16, i.val &&& 15 = i.val := by decide
    rw [t ⟨_,pairTag_lt g⟩]; exact pairTag_ne g
  by_cases b : pairTag g = 15
  · rw [b]
    have t : ∀ i : Fin 16, i.val &&& 15 = i.val := by decide
    rw [t ⟨_,pairTag_lt f⟩]; exact pairTag_ne f
  have eq (z : Nat) (a : pairTag z ≠ 15) : pairTag z = z := by
    unfold pairTag at *;split <;> simp_all
  rw [eq f a,eq g b]
  exact h ((two_tag f).mpr a) ((two_tag g).mpr b)
lemma pairMeet {l r : Nat} {g : Fin 3 → Nat} (a : ValidAt l r g)
    (i j : Fin 3) (ij : i ≠ j) : meet (tag (g i)) (tag (g j)) = true := by
  have t := a.2.1 i j ij
  have L := joint t.1
  have R := joint t.2
  have U (x : Nat) : tag x >>> 4 = pairTag (sideB x) := by simpa [part,sideB,Nat.shiftRight_eq_div_pow] using part_tag true x
  have V (x : Nat) : tag x % 2^4 = pairTag (sideA x) := part_tag false x
  unfold meet
  rw [show 16 = (2^4 : Nat) by decide,Nat.and_mod_two_pow,Nat.shiftRight_and_distrib,
    V,V,U,U]
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff]
  exact ⟨Bool.eq_false_iff.mpr (fun h => L (Nat.beq_eq.mp h)),Bool.eq_false_iff.mpr (fun h => R (Nat.beq_eq.mp h))⟩
lemma absent {m : Nat} (a : ¬ quick m ≠ 0) (f t : Nat) : score m f t = 0 := by
  by_contra h
  rcases active (Nat.pos_of_ne_zero h) with u|u
  · exact a u.2
  exact a (by rw [u.1];decide)
lemma status_ok (f : Nat → Nat) (m : Fin 3 → Nat) :
    all3 (fun i => via f (m i) != 0) = true ↔ ∀ i, f (m i) ≠ 0 := by
  simp only [three,via_eq,bne_iff_ne]
lemma seen {m : Nat} (h : quick m ≠ 0) (f t : Nat) : 1 ≤ score m f t :=
  attained (v:=1) (m:=m) (f:=f) (t:=t) (by decide) (.inl ⟨rfl,h⟩)
lemma basic_ok {l r : Nat} (h : basic l r = true) (j : Fin 3) (f t : Nat) :
    1 ≤ score (send l r j) f t :=
  seen ((status_ok quick (send l r)).mp h j) f t
lemma back_ok {l r : Nat} (h : ∀ i, quick (tr (send l r i)) ≠ 0) : backward l r = true :=
  (status_ok quick (fun i => tr (send l r i))).mpr h

/- Either the record belongs to the final list with maximal outgoing
scores, or each outgoing score exceeds some incoming score. -/
lemma test_ok {l r : Nat} {terminal : Nat → Bool}
    (term : ∀ w, terminal w = true → Final w)
    (t : test terminal l r = true) : Descent score tr Final l r := by
  classical
  intro g a
  obtain ⟨b,v⟩ := Bool.and_eq_true_iff.mp t
  rcases Bool.or_eq_true_iff.mp v with x|x
  · right
    intro j
    have pos := basic_ok (l:=l) (r:=r) b j (spokeSet l r) (g j)
    have bad : ¬ ∀ i, quick (tr (send l r i)) ≠ 0 := by
      intro h
      rw [back_ok h] at x;contradiction
    obtain ⟨i,p⟩ := not_forall.mp bad
    refine ⟨i,lt_of_lt_of_le ?_ pos⟩
    rw [absent p];decide
  rcases Bool.or_eq_true_iff.mp x with h|h
  · left
    obtain ⟨k,z⟩ := Bool.and_eq_true_iff.mp h
    intro j
    exact ⟨le_antisymm (score_bound ..) ((beq_iff_eq.mp k).ge.trans (rank_le a j)),term _ z⟩
  right
  intro j
  obtain ⟨k,z⟩ := Bool.and_eq_true_iff.mp h
  have high : 1 < rank l r := of_decide_eq_true k
  by_contra! h
  have viaIn (i : Fin 3) : tag (g i) ∈ inverseOptions l r (rank l r) i :=
    upper (tr_lt (sndBound ..)) (a.1 i) high ((rank_le a j).trans (h i))
  have ok : viable (inverseOptions l r (rank l r) 0) (inverseOptions l r (rank l r) 1)
      (inverseOptions l r (rank l r) 2) = true :=
    List.any_eq_true.mpr ⟨_,viaIn 0,List.any_eq_true.mpr ⟨_,viaIn 1,Bool.and_eq_true_iff.mpr
      ⟨pairMeet a _ _ (by decide),List.any_eq_true.mpr ⟨_,viaIn 2,Bool.and_eq_true_iff.mpr
        ⟨pairMeet a _ _ (by decide),pairMeet a _ _ (by decide)⟩⟩⟩⟩⟩
  exact (show ∀ {w : Bool}, (!w) = true → w = true → False by
    intro w e r;subst w;contradiction) z ok
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
def combine3 (a b c : Nat) := Nat.add a (Nat.shiftLeft (Nat.add b (Nat.shiftLeft c 32)) 32)
def central (a b c : Nat) :=
  if a ≤ b then
    if b ≤ c then combine3 a b c else if a ≤ c then combine3 a c b else combine3 c a b
  else if a ≤ c then combine3 b a c else if b ≤ c then combine3 b c a else combine3 c b a
def whole (w : Nat) (g : Rot) (m : Nat) :=
  flags g (w%256) + (flags g ((w >>> 8)%256) <<< 8) + (m <<< 16)
def guess0 : Nat := 0xd1c9000c2bd0020f090d00478be0b33be20001e90e00000bd70d960bdc6e02f003610c0020d02000001d0560b0778080622000e00420b202609c30dc000235d9010000a020a37047090ff9e2f06f602d0fd51080084200010dd59290ef61a00022051b907053a8fdd09300500f7a8c804e00028006205f0d0099000da5b4aad2080b5b0444b4c03740f4f30f122e6003090034035c0c60ba340200cd0d0c9e30000c4d0fea07a000b8aa24a00000101e2a70b00a5a07f4d036000700f2c02f66705a30800802f6b0018020e000000000d02200b61d05a0d000af404009e010006d640d32120083906188090e81805fb00200729003e0dd780d090f400aece9600c33022c3c2400000590105858000a080aa00d7a140027d103da10b0f4000c2208089097f6585d509017a907b400f000084bea0df0c409507f1f0606c4020a6909001d06ef0b605394c50665ea07c00230a130de83005caf630560706e44c20073300add9a19f00010580d0a0361000df00a40d360e070057786a08bc090df620ae780e0f888000e00b3c0400100050003cf0c00900060e703000000902001009c7600000eec6000480000000003d4a400ed0036860bc0009d00420004f0000080090f603003d014f575d800fb073cf00600ec0e5e002e90002068000000b0009d002000a40005d0040d00d8aef280b05a40f000c0b300f0064a00050089d09a009004098e0e00b0c0d90a000050bd9ca0040c750b000408020400f800c008c6000540a320070800700600dc0202001203d90020cc000003000000a0816010c03050000e0600d000200b5b000aa
def guess1 : Nat := 0x100b08588288a3a01143b9720bb53e1b63a01c7ad600003030009680176be6b0da900b040aee01f05cf060f08005a0e3650db42460cb010c761d26b7478e5007600057d6068077c0856811562375016321000e5d004501459a8560cf08050f9071b0c70014b102004d900e251f01ee0b008e12117b18406af24e00f2a33a00680030b6090000fe15c03aa88a7bf776dd069c2e7b093520000330dd49587b9c85db6c00c8014c0efd88912932a38e20fe10cd6d166d0a94aad1001f02ed20a5ee6e6ef016b3d70f00e9a055d1c702aa00b72080385008a0d011fb4e180a0500e6c3200a01a52730c84e0000f0eabf022f018203e5f100f8560ed93a1e9ce1003b00c3e909650030002100f090b00a38b315f6c2b989643893e672753314cff43000b49875d06f048b61098c8b19ba3802030210377a009000f75ba0b0670000007a296fca07d0478a0a4a1db1e610cea000e600766b9a01f2c6a79e074306440a0249790580008642073be3e8dcdb6c00de50070d1591093e407a2087c7fa1ecd800f2968070ab0274020c508925234083fc0c00d0cf0030e9f0807ad0ae0397a7e294e1e228402c6f4007d50c96a703e3dc0fa0db0c00f206c5d0750304df00c590620058e02400c1c973007046340007808469c0b406ab24004e6f31e802f801c0072220206f3702ced0f82003d06c1a40b00980b0d84db00470ae004eb0441b777d6fa200ac100d08077f090dfd000000f1b401c59046b0ce17c000af0c8860db0168ad0720c0070785060220d70be00eb080630b3c10a1b3778220e4ef5003d00e65e08c433a038cb7fc4a2ee
def guess2 : Nat := 0xda01e5450e87e00504022146aea82d0500e18a06bfc165403604d1455d978014070c5445f46faaddb04306de0e0bbde908c382408926e7f0c0f914f0c46007c966cce32d260555a0dd03e02a6031600290e8f631af0d0600b306e7b29a0042abecaec44ea904a80a05c014030737d7a5a6146d370909a3eaf0e540461c31a8708aa0912c52b1c07c9565290071334b4ce709bd00f0cf330dbc22101d7b80b049bbdcd21d10af0130011792e5c46f24c0a4072d62def8011f06edf92037f0c66af6bb4024c7108604ab1fb432f000da1cd810061b2210013100734d0a0ba115881000060e30173cd00020e0d0e56cc00a75068606dfcf486a00386f69cdc707b30ed5c5b033f8b1044a466560522000270c8b0f0500006885d53aa1f068c25b3b0e3e637006c3ecfcb9257204803330160e0040bfd064cff2f19475f3e34b1a004002db0cfa50670300ae17a3633ac1e1b0594f7078d92b121023af0024d50f32ff8cec3271067099381ec08000cee74ceb402b209a8b7cd3015eec01d0c3a1b98554084dc8879129df009247c04f4ca52408a00a1605ce810af63030956d9f63366e300445d0d0aea36227a0a670e94297700ba36005c06e68bc778d1610be03b00216705175b2f261cd30be00bc42f1f921003fbe71cffc470b1b9f582c8f4c501f7ffabb9076d710e805b02e9ecd01a1809ada07a323b1006883f0815e00752f5aa43ea0be05a0f08a640b0070a65191b922f3f4a0a120414ed0040f975054cecd21850328c603bfe15400cf44d558fd2de0078052be20c1c62f72500667d12f1f5ca3c1000bb18bf90e13694d
def guess (m : Nat) := Nat.mod (Nat.xor (Nat.shiftRight guess0 (Nat.mul 4 (Nat.mod (Nat.mod (Nat.mul m 4170457697) 4294967279) 1180))) (Nat.xor (Nat.shiftRight guess1 (Nat.mul 4 (Nat.mod (Nat.mod (Nat.mul m 2026902481) 4294967279) 1180))) (Nat.shiftRight guess2 (Nat.mul 4 (Nat.mod (Nat.mod (Nat.mul m 2887617447) 4294967279) 1180))))) 16
def locateStep0 : Nat := 0x2d30000000027ce86d319446257c2318060cee26d10b98bb000000011911c00b652e5091c003face4ce165b118f7fdda9895b8f0000000000e2f41003ecb6400754000014a0009f61c0000149640e56b4c9ec8d449027000000008a002a0000003e00044000000bb69c4c0eeace396f69a35000002aee7569180000077c0031400000c90001a7ca2500000c8deb0005ebc000905890000099f49003441c80008e9afe83d000f4003304f000000002640008c00003340000000000248008bb280008595eb15d40007c0020c0000026948807045a60c8b87c0026c006106a7e40000000750000d0000039a3684c003f44b4007854717065a0d49828350009600000ae9740000038c3a7202f000000000e3f9160000002400000e60004c
def locateStep1 : Nat := 0x2f75e879001dcac587193fe4200051800bcbbe5049953c8247c275c800dd317fb8a0739b46b00023d735ed70dd1f5001780000071bea7282130c00b1800501559b80037d6e332a05a0e5001b0fcc420fc0016fde1400042d84198005de1300000000cbbc3430d7ac66000003e46f458afbeb5493a2b4e47e990000ef3e409002c59900054eba7cc006d3be159b40019b59906daf5b000a1345761162c01c00bdc531200029431002d84c4f76f4003440070d9a002e85ded900000f25686a8000013a0d579001bf00057a0c6c43092f345e002e34c85b0007f20987001221f80806186079d2000b5af003654003b0007dd3fdcb953bc6142ea7000006400000154b20eff2400f54465a603f85a05e400086f00009730d18231211e2df7bc00
def locateStep2 : Nat := 0x54142ffd6e4eb4172922a1b1a7ab297a400628000015a4603c3f1f21a19662f7e74800000390416bef0f2001b686c61224004f04278e7b0e07f2c85a6d0d1349ae82bb414eb9001ef135341b9af32b208381c4c11600000448616b1464881c00100259e4986bd0005a001a7f64d5034cb00144291c7232e6000ec6e5131241c98a18eedc00001b15db95be4c22c33dab172b0dd4700026ca9eb16424324024007ecb5134536f4000018a2e8527b5323dc386c95e3ac48003d900062136c00748c9f3829c000ce4f4acd121a127399b05a5e03a64fbe400559bddb13f3d462f93800dc00686653e5a3b7cadead7009ce7002a67d1486ecb734d6e4fc9e62436b6024aeddc22004331eb4f400765232ec875344b79c00308f924fd2c4750
def locateStep (m : Nat) := Nat.mod (Nat.xor (Nat.shiftRight locateStep0 (Nat.mul 10 (Nat.mod (Nat.mod (Nat.mul m 518756935) 4294967279) 229))) (Nat.xor (Nat.shiftRight locateStep1 (Nat.mul 10 (Nat.mod (Nat.mod (Nat.mul m 2506684841) 4294967279) 229))) (Nat.shiftRight locateStep2 (Nat.mul 10 (Nat.mod (Nat.mod (Nat.mul m 301137215) 4294967279) 229))))) 1024

def orient (w : Nat) : Rot :=
  let u := Nat.add (Nat.mod w 65536) (Nat.shiftLeft (central (edge w 0) (edge w 1) (edge w 2)) 16)
  ⟨guess u,Nat.mod_lt _ (by decide : 0 < 16)⟩
def orderFor (w : Nat) (g : Rot) :=
  let m := fun i => accelerated g (edge w i)
  Nat.add (Nat.add (flagsFast g (Nat.mod w 256))
    (Nat.shiftLeft (flagsFast g (Nat.mod (Nat.shiftRight w 8) 256)) 8))
    (Nat.shiftLeft (central (m 0) (m 1) (m 2)) 16)
def rapidOK (z : Nat) : Bool :=
  let i := locateStep z
  Nat.ble i 520 && Nat.beq (literal i) z
def terminal (w : Nat) := rapidOK (orderFor w (orient w))
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
lemma permute3 (m : Fin 3 → Nat) :
    ∃ p : Equiv.Perm (Fin 3), central (m 0) (m 1) (m 2) = combine3 (m (p 0)) (m (p 1)) (m (p 2)) := by
  let a : Equiv.Perm (Fin 3) := ⟨(· + 1),(· + 2),by decide,by decide⟩
  unfold central
  split_ifs
  · exact ⟨Equiv.refl _,rfl⟩
  · exact ⟨Equiv.swap 1 2,rfl⟩
  · exact ⟨a.symm,rfl⟩
  · exact ⟨Equiv.swap 0 1,rfl⟩
  · exact ⟨a,rfl⟩
  exact ⟨Equiv.swap 0 2,rfl⟩

lemma readWhole (w : Nat) (g : Rot) (m : Fin 3 → Nat) (b : ∀ i, m i < 2^32) :
    let z := whole w g (combine3 (m 0) (m 1) (m 2))
    z%256 = flags g (w%256) ∧ (z >>> 8)%256 = flags g ((w >>> 8)%256) ∧
      ∀ i, edge z i = m i := by
  intro z
  have x := flagsBound g (w%256)
  have y := flagsBound g ((w >>> 8)%256)
  have e : z = flags g (w%256) + flags g ((w >>> 8)%256)*256 +
      (m 0 + (m 1 + m 2*2^32)*2^32)*65536 := by
    change _ + (_ <<< 8) + ((m 0 + ((m 1 + (m 2 <<< 32)) <<< 32)) <<< 16) = _
    simp only [Nat.shiftLeft_eq]
  have a0 := b 0
  have a1 := b 1
  have a2 := b 2
  refine ⟨by omega,?_,?_⟩
  · rw [Nat.shiftRight_eq_div_pow];omega
  intro i
  rw [edge,Nat.shiftRight_eq_div_pow]
  rcases (by decide : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> simp only [Fin.val_zero,Fin.val_one,show (2 : Fin 3).val = 2 from rfl] <;> omega

lemma restore3 (w z : Nat) (g : Rot) (p : Equiv.Perm (Fin 3)) (mem : z ∈ last)
    (a : z%256 = flags g (w%256)) (b : (z >>> 8)%256 = flags g ((w >>> 8)%256))
    (c : ∀ i, edge z i = rotate g (edge w (p i))) : Final w := by
  refine ⟨z,mem,invRot g,p.symm,?_,?_,?_⟩
  · rw [a,flags_prod,inverse_prod,flags_id (Nat.mod_lt _ (by decide : 0 < 256))]
  · rw [b,flags_prod,inverse_prod,flags_id (Nat.mod_lt _ (by decide : 0 < 256))]
  intro i
  rw [c,p.apply_symm_apply,rotate_prod,inverse_prod,rotate_id (show edge w i < 2^32 from Nat.mod_lt _ (by decide))]

lemma delivered {z : Nat} (h : rapidOK z = true) : z ∈ last := by
  obtain ⟨b,e⟩ := Bool.and_eq_true_iff.mp h
  change Nat.ble (locateStep z) 520 = true at b
  rw [Nat.ble_eq] at b
  rw [Nat.beq_eq] at e
  exact List.mem_map.mpr ⟨locateStep z,List.mem_range.mpr (by omega),e⟩
lemma orderOK (g : Rot) (w : Nat) (q : orderFor w g ∈ last) : Final w := by
  let m := fun i => rotate g (edge w i)
  have e : orderFor w g = whole w g (central (m 0) (m 1) (m 2)) := by
    unfold orderFor
    dsimp only
    simp only [exactFlags,exactRotation]
    rfl
  obtain ⟨p,hp⟩ := permute3 m
  rw [e,hp] at q
  obtain ⟨a,b,c⟩ := readWhole w g (fun i => m (p i)) (fun _ => rotateBound ..)
  exact restore3 w _ g p q a b c
lemma term (w : Nat) (h : terminal w = true) : Final w :=
  orderOK (orient w) w (delivered (z := orderFor w (orient w)) h)
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
def lane (x k : Nat) := Nat.mod (Nat.shiftRight x k) 65536
def pair (x y k : Nat) := Nat.add (lane x k) (Nat.mul 65536 (lane y k))
def reverseQ (m : Nat) := via quick (tr m)
def forward (m : Nat) := Bool.not (Nat.beq (via quick m) 0)
def reverse (m : Nat) := Bool.not (Nat.beq (via reverseQ m) 0)
def swift (l r : Nat) :=
  let a := pair l r 0
  let b := pair l r 16
  let c := pair l r 32
  forward a && forward b && forward c &&
      (!(reverse a && reverse b && reverse c) || branch terminal l r)
def atL (x : Nat) := Nat.mod (Nat.shiftRight x 48) 16
def atR (x : Nat) := Nat.land (Nat.shiftRight x 44) 240
def probePair (l r : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight Shape.allowed (Nat.add (atL l) (atR r))) 1) 0 || swift l r
def run (A B : List Nat) := A.all fun l => B.all fun r => probePair l r
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
lemma nz_eq (x : Nat) : Bool.not (Nat.beq x 0) = (x != 0) := by
  apply Bool.eq_iff_iff.mpr
  change (! Nat.beq x 0) = true ↔ _
  simp only [Bool.not_eq_true',Bool.eq_false_iff,bne_iff_ne]
  exact not_congr (Iff.of_eq Nat.beq_eq)
lemma reverseEq (m : Nat) : reverse m = (via quick (tr m) != 0) := by
  unfold reverse
  rw [via_eq]
  exact nz_eq _
lemma forwardEq (m : Nat) : forward m = (via quick m != 0) := nz_eq _
lemma swiftTest {l r : Nat} (h : swift l r = true) : test terminal l r = true := by
  simp only [swift,reverseEq,forwardEq, show pair l r 0 = send l r 0 from rfl,
    show pair l r 16 = send l r 1 from rfl, show pair l r 32 = send l r 2 from rfl] at h
  exact h
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade

/- Use two bits per choice to evaluate several matrices at once. The
low bit tracks the forward test and the high bit also checks reversal. -/
def hits (n : Nat) := if forward n then (if reverse n then 3 else 1) else 0
def bundle (xs : List Nat) (g : Nat → Nat) :=
  xs.foldr (fun b m => Nat.lor (Nat.shiftLeft m 2) (g b)) 0
def meetBits (xs : List Nat) (k y w : Nat) :=
  bundle xs (fun b => via hits (Nat.add (Nat.lor w (lane b k)) y))
def oracle (xs : List Nat) (a r k : Nat) :=
  via (meetBits xs k (Nat.mul 65536 (lane r k))) (lane a k)
def legalBits (xs : List Nat) (r w : Nat) := bundle xs (fun b =>
  Nat.land 1 (Nat.shiftRight Shape.allowed
    (Nat.add (Nat.lor w (atL b)) (Nat.mul 16 (atL r)))))
def forceBool (f : Nat → Bool) (x : Nat) :=
  Nat.casesOn (motive:=fun _ => Bool) (Nat.add x 1) false f
def follow (r l : Nat) := branch terminal l r
def iterate (a r : Nat) : List Nat → Nat → Bool
  | [],_ => true
  | b::l,m => Nat.beq m 0 || ((Nat.beq (Nat.land m 2) 0 || forceBool (follow r) (Nat.lor a b))
    && iterate a r l (Nat.shiftRight m 2))
def assess (xs : List Nat) (r a : Nat) :=
  let d := via (legalBits xs r) (atL a)
  Nat.beq d 0 ||
    let m := Nat.land (oracle xs a r 0) (Nat.land (oracle xs a r 16) (oracle xs a r 32))
    Nat.beq (Nat.land d m) d && iterate a r xs (Nat.land m (Nat.shiftLeft d 1))
def evalPart (x y start len : Nat) := (choices y).all fun r =>
  (((pairs 0 1 x).drop start).take len).all (assess (pairs 2 3 x) r)
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
inductive Has (b : Nat) : List Nat → Nat → Prop
  | here {xs} : Has b (b::xs) 0
  | there {x xs i} : Has b xs i → Has b (x::xs) (i+1)
variable {a b i m r k : Nat} {xs : List Nat}
lemma index (h : b ∈ xs) : ∃ i, Has b xs i := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e|e
    · subst x; exact ⟨_,.here⟩
    obtain ⟨j,t⟩ := ih e
    exact ⟨_,.there t⟩

lemma packedAt (h : Has b xs i) (g : Nat → Nat) (size : ∀ t, g t < 4)
    (j : Nat) (hj : j < 2) :
    (bundle xs g).testBit (2*i+j) = (g b).testBit j := by
  induction h with
  | here =>
    rw [show 2*0+j = j by omega]
    change ((_ <<< 2) ||| g b).testBit _ = _
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    simp [Nat.not_le.mpr hj]
  | @there x ys p h ih =>
    change ((bundle ys g <<< 2) ||| g x).testBit _ = _
    rw [Nat.testBit_or,high (k:=2) (size x) (by omega),Bool.or_false,Nat.testBit_shiftLeft,
      decide_eq_true (by omega),Bool.true_and,show 2*(p+1)+j-2=2*p+j by omega,ih]

lemma traverse (h : Has b xs i) (ok : iterate a r xs m = true)
    (e : m.testBit (2*i+1) = true) : branch terminal (a ||| b) r = true := by
  induction h generalizing m with
  | here =>
    have u : m &&& 2 ≠ 0 := by
      intro bad
      have := congrArg (fun z : Nat => z.testBit 1) bad
      change m.testBit 1 = true at e
      simp only [Nat.testBit_and,e,Bool.true_and] at this
      contradiction
    rw [iterate] at ok
    rcases Bool.or_eq_true_iff.mp ok with z|v
    · rw [Nat.beq_eq] at z; simp [z] at e
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).1 with z|v
    · exact (u (by simpa using z)).elim
    exact v
  | @there x ys p h ih =>
    rw [iterate] at ok
    rcases Bool.or_eq_true_iff.mp ok with z|v
    · rw [Nat.beq_eq] at z; simp [z] at e
    apply ih (Bool.and_eq_true_iff.mp v).2
    change (m >>> 2).testBit _ = true
    rw [Nat.testBit_shiftRight,show 2+(2*p+1)=2*(p+1)+1 by omega,e]

lemma statusBit (n : Nat) : hits n < 4 ∧
    (hits n).testBit 0 = forward n ∧
    (hits n).testBit 1 = (forward n && reverse n) := by
  unfold hits
  cases forward n <;> cases reverse n <;> decide

lemma applyVia (f : Nat → Nat) (n : Nat) : via f n = f n := rfl
set_option maxHeartbeats 40000 in
lemma field (h : Has b xs i) (a r k : Nat) :
    let m := pair (a ||| b) r k
    (oracle xs a r k).testBit (2*i) = forward m ∧
    (oracle xs a r k).testBit (2*i+1) = (forward m && reverse m) := by
  have eq : lane (a ||| b) k = lane a k ||| lane b k := by
    change ((a ||| b) >>> k)%2^16 = _
    rw [Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]
    rfl
  let j := Nat.mul 65536 (lane r k)
  let M := fun t => Nat.add (Nat.lor (lane a k) (lane t k)) j
  let g := fun t => via hits (M t)
  have s (t) : g t < 4 := by
    change via hits (M t) < 4
    rw [applyVia]; exact (statusBit (M t)).1
  have v : oracle xs a r k = bundle xs g := by rw [oracle,applyVia]; rfl
  have u : pair (a ||| b) r k = M b := by rw [pair,eq];rfl
  have z := packedAt h g s 0 (by decide)
  rw [Nat.add_zero] at z
  have y : g b = hits (M b) := applyVia hits (M b)
  dsimp only
  rw [v,u,z,packedAt h g s 1 (by decide),y]
  exact (statusBit (M b)).2
lemma legalAt (h : Has b xs i) (a r : Nat)
    (t : Shape.allowed.testBit (coverSet (a ||| b) r) = true) :
    (via (legalBits xs r) (atL a)).testBit (2*i) = true := by
  let j := fun b => Nat.add (Nat.lor (atL a) (atL b)) (Nat.mul 16 (atL r))
  let g := fun b => Nat.land 1 (Nat.shiftRight Shape.allowed (j b))
  have s (b) : g b < 4 :=
    Nat.lt_of_le_of_lt (show g b ≤ 1 from Nat.and_le_left) (by decide)
  have z := packedAt h g s 0 (by decide)
  rw [Nat.add_zero] at z
  rw [applyVia]
  change (bundle xs g).testBit _ = true
  rw [z]
  have u : coverSet (a ||| b) r = j b := by
    change ((a ||| b) >>> 48)%2^4 + 16 * lamps r = _
    rw [Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]
    rfl
  change (1 &&& (Shape.allowed >>> j b)).testBit 0 = true
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_zero,←u,t]
  rfl

lemma assessed (h : b ∈ xs) (t : Shape.allowed.testBit (coverSet (a ||| b) r) = true)
    (ok : assess xs r a = true) : swift (a ||| b) r = true := by
  obtain ⟨n,j⟩ := index h
  have v := legalAt j a r t
  let d := via (legalBits xs r) (atL a)
  let m := Nat.land (oracle xs a r 0) (Nat.land (oracle xs a r 16) (oracle xs a r 32))
  change d.testBit (2*n) = true at v
  change (Nat.beq d 0 || Nat.beq (Nat.land d m) d && iterate a r xs (Nat.land m (Nat.shiftLeft d 1))) = true at ok
  rcases Bool.or_eq_true_iff.mp ok with z|w
  · rw [Nat.beq_eq] at z; simp [z] at v
  obtain ⟨z,run⟩ := Bool.and_eq_true_iff.mp w
  have q : d &&& m = d := by simpa using z
  have k := congrArg (fun x : Nat => x.testBit (2*n)) q
  change (d &&& m).testBit (2*n) = d.testBit (2*n) at k
  rw [Nat.testBit_and,v,Bool.true_and] at k
  have f := field j a r 0
  have g := field j a r 16
  have l := field j a r 32
  change (oracle xs a r 0 &&& (oracle xs a r 16 &&& oracle xs a r 32)).testBit (2*n) = true at k
  rw [Nat.testBit_and,Nat.testBit_and,f.1,g.1,l.1] at k
  obtain ⟨u0,u1,u2⟩ := (show _ ∧ _ ∧ _ from by simpa only [Bool.and_eq_true] using k)
  unfold swift
  simp only [u0,u1,u2,Bool.true_and]
  apply Bool.or_eq_true_iff.mpr
  by_cases rev : (reverse (pair (a ||| b) r 0) && reverse (pair (a ||| b) r 16) &&
      reverse (pair (a ||| b) r 32)) = true
  · right
    apply traverse j run
    change (m &&& (d <<< 1)).testBit _ = _
    rw [Nat.testBit_and,Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      Nat.add_sub_cancel,v,Bool.and_true]
    change (oracle xs a r 0 &&& (oracle xs a r 16 &&& oracle xs a r 32)).testBit _ = true
    rw [Nat.testBit_and,Nat.testBit_and,f.2,g.2,l.2,u0,u1,u2]
    simpa only [Bool.true_and,Bool.and_assoc] using rev
  left
  rw [Bool.eq_false_iff.mpr rev]; rfl
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
open Color
def emptyLamp (r : Nat) :=
  Nat.beq (Nat.land 65535 (Nat.shiftRight Shape.allowed (Nat.mul 16 (atL r)))) 0
def wholeSide (x y : Nat) (as : List Nat) :=
  (choices y).all fun r => emptyLamp r || as.all (assess (pairs 2 3 x) r)
def flag (i : J) (x : Nat) := if Nat.beq (chunk x i) 0 then 0 else 1
def large (x : Nat) :=
  Nat.ble 3 (Nat.add (Nat.add (flag 0 x) (flag 1 x)) (Nat.add (flag 2 x) (flag 3 x)))
def live (l r : Nat) :=
  Nat.beq (Nat.land (Nat.shiftRight Shape.allowed (Nat.add (atL l) (Nat.mul 16 (atL r)))) 1) 0 || swift l r
def examine (x y : Nat) :=
  if large x then wholeSide x y (pairs 0 1 x)
  else (choices y).all fun r => emptyLamp r || (choices x).all fun l => live l r
def scan (q : Nat × Nat) := forceBool (fun x => forceBool (examine x) q.2) q.1
def slice (q : Nat × Nat) (i n : Nat) :=
  wholeSide q.1 q.2 (((pairs 0 1 q.1).drop i).take n)
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
open Color Color.Box
variable {x y a b r l i n : Nat} {xs : List Nat}
def Verified (q : Nat × Nat) := ∀ l ∈ choices q.1, ∀ r ∈ choices q.2,
    Shape.allowed.testBit (coverSet l r) = true → swift l r = true
lemma nonemptyLamp (h : Shape.allowed.testBit (coverSet l r) = true) :
    emptyLamp r = false := by
  apply Bool.eq_false_iff.mpr
  unfold emptyLamp
  intro z
  rw [Nat.beq_eq] at z
  have t := congrArg (fun w : Nat => w.testBit (lamps l)) z
  change (65535 &&& (Shape.allowed >>> (16*lamps r))).testBit (lamps l) =
    Nat.testBit 0 (lamps l) at t
  have h1 : (65535:Nat).testBit (lamps l) = true :=
    (by decide : ∀ i : Fin 16, (65535:Nat).testBit i.val = true) ⟨_,Nat.mod_lt _ (by decide)⟩
  rw [Nat.testBit_and,h1,Bool.true_and,Nat.testBit_shiftRight,
    Nat.add_comm (16*lamps r) (lamps l),Nat.zero_testBit] at t
  exact Bool.noConfusion (h.symm.trans t)

lemma verifiedWide (p : wholeSide x y (pairs 0 1 x) = true) : Verified (x,y) := by
  intro l m r w h
  have j := List.all_eq_true.mp p r w
  rw [nonemptyLamp h,Bool.false_or] at j
  obtain ⟨o,_⟩ := List.mem_filter.mp m
  obtain ⟨a,u,v⟩ := List.mem_flatMap.mp o
  obtain ⟨b,t,rfl⟩ := List.mem_map.mp v
  exact assessed t h (List.all_eq_true.mp j a u)

lemma bitLive (h : Shape.allowed.testBit (coverSet l r) = true)
    (t : live l r = true) : swift l r = true := by
  rcases Bool.or_eq_true_iff.mp t with p|p
  · rw [Nat.beq_eq] at p
    have q := congrArg (fun w : Nat => w.testBit 0) p
    change ((Shape.allowed >>> coverSet l r) &&& 1).testBit 0 = Nat.testBit 0 0 at q
    rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.add_zero,h] at q
    contradiction
  exact p
lemma verifiedScan {q : Nat × Nat} (p : scan q = true) : Verified q := by
  obtain ⟨x,y⟩ := q
  change examine x y = true at p
  unfold examine at p
  split at p
  · exact verifiedWide p
  intro l m r w h
  have j := List.all_eq_true.mp p r w
  rw [nonemptyLamp h,Bool.false_or] at j
  exact bitLive h (List.all_eq_true.mp j l m)


/- Check consecutive portions of the cover independently. The splitting
lemmas also check that the intervals leave no gap. -/
def Complete (qs : List Rectangle) := ∀ q ∈ qs, Verified q
def Tail (qs : List Rectangle) (i : Nat) := Complete (qs.drop i)
def Resting (q : Rectangle) (i : Nat) :=
  wholeSide q.1 q.2 ((pairs 0 1 q.1).drop i)
variable {qs : List Rectangle} {q : Rectangle}
lemma mergeSide (u : wholeSide x y xs = true) {ys}
    (v : wholeSide x y ys = true) : wholeSide x y (xs ++ ys) = true := by
  apply List.all_eq_true.mpr
  intro r t
  have a := List.all_eq_true.mp u r t
  have b := List.all_eq_true.mp v r t
  cases h : emptyLamp r <;> simp [h,List.all_append] at a b ⊢
  exact ⟨a,b⟩
lemma rowStep (n : Nat) (u : slice q i n = true)
    (v : Resting q (i+n) = true) : Resting q i = true := by
  unfold slice at u
  unfold Resting at *
  rw [←List.drop_drop] at v
  have w := mergeSide u v
  rwa [List.take_append_drop] at w
lemma fromRows (u : Resting q 0 = true) : Verified q := by
  unfold Resting at u
  rw [List.drop_zero] at u
  exact verifiedWide u
lemma allPass (u : qs.all scan = true) : Complete qs :=
  fun q h => verifiedScan (List.all_eq_true.mp u q h)
lemma appendOK {rs} (u : Complete qs) (v : Complete rs) : Complete (qs ++ rs) := by
  intro q h
  exact (List.mem_append.mp h).elim (u _) (v _)
lemma rangeStep (n : Nat) (u : ((qs.drop i).take n).all scan = true)
    (v : Tail qs (i+n)) : Tail qs i := by
  unfold Tail at *
  rw [←List.drop_drop] at v
  have w := appendOK (allPass u) v
  rwa [List.take_append_drop] at w
lemma pointStep (u : Verified ((qs.drop i).headD (0,0)))
    (v : Tail qs (i+1)) : Tail qs i := by
  unfold Tail at *
  rw [←List.drop_drop] at v
  generalize qs.drop i = ts at *
  cases ts with
  | nil => simp [Complete]
  | cons a rs =>
    intro q h
    rcases List.mem_cons.mp h with e|e
    · subst q;exact u
    exact v q e
lemma doneAt (u : (qs.drop i).all scan = true) : Tail qs i := allPass u
lemma startAt (u : Tail qs 0) : Complete qs := by simpa [Tail] using u
lemma subgroup {f p ps} (u : Complete (project f p)) (v : Complete (List.flatMap (project f) ps)) :
    Complete (List.flatMap (project f) (p::ps)) := by
  rw [List.flatMap_cons]
  exact appendOK u v
lemma vacant : Complete [] := by simp [Complete]
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
open Color Color.Box
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes255 : Complete rectangles255 := by
  unfold rectangles255 f255
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 2 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 9 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      decide +kernel
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes254 : Complete rectangles254 := by
  unfold rectangles254 f254
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 13 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 34 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 25 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 53 (by decide +kernel) ?_
      refine rowStep 54 (by decide +kernel) ?_
      decide +kernel
    exact doneAt (by decide +kernel)
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes252 : Complete rectangles252 := by
  unfold rectangles252 f252
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 25 (by decide +kernel) ?_
    refine rangeStep 17 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 26 (by decide +kernel) ?_
    refine rangeStep 10 (by decide +kernel) ?_
    refine rangeStep 1 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 9 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 9 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 9 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 14 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      decide +kernel
    refine rangeStep 1 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 53 (by decide +kernel) ?_
      refine rowStep 55 (by decide +kernel) ?_
      refine rowStep 43 (by decide +kernel) ?_
      decide +kernel
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 12 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 21 (by decide +kernel) ?_
    refine rangeStep 5 (by decide +kernel) ?_
    refine rangeStep 1 (by decide +kernel) ?_
    refine rangeStep 1 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 60 (by decide +kernel) ?_
      refine rowStep 62 (by decide +kernel) ?_
      refine rowStep 68 (by decide +kernel) ?_
      decide +kernel
    refine rangeStep 1 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 16 (by decide +kernel) ?_
      refine rowStep 17 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 16 (by decide +kernel) ?_
      refine rowStep 19 (by decide +kernel) ?_
      refine rowStep 14 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 14 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 18 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 9 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 14 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 27 (by decide +kernel) ?_
      refine rowStep 18 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 14 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      refine rowStep 18 (by decide +kernel) ?_
      refine rowStep 14 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 21 (by decide +kernel) ?_
      refine rowStep 27 (by decide +kernel) ?_
      refine rowStep 19 (by decide +kernel) ?_
      refine rowStep 18 (by decide +kernel) ?_
      refine rowStep 27 (by decide +kernel) ?_
      refine rowStep 17 (by decide +kernel) ?_
      refine rowStep 19 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 13 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 11 (by decide +kernel) ?_
      refine rowStep 10 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      refine rowStep 21 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 12 (by decide +kernel) ?_
      refine rowStep 9 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      refine rowStep 28 (by decide +kernel) ?_
      refine rowStep 28 (by decide +kernel) ?_
      decide +kernel
    refine rangeStep 7 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 40 (by decide +kernel) ?_
      refine rowStep 41 (by decide +kernel) ?_
      refine rowStep 44 (by decide +kernel) ?_
      decide +kernel
    exact doneAt (by decide +kernel)
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes250 : Complete rectangles250 := by
  unfold rectangles250 f250
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 24 (by decide +kernel) ?_
    refine rangeStep 3 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 3 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 3 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 8 (by decide +kernel) ?_
      refine rowStep 3 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 6 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 9 (by decide +kernel) ?_
      refine rowStep 4 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 5 (by decide +kernel) ?_
      refine rowStep 20 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      refine rowStep 9 (by decide +kernel) ?_
      refine rowStep 15 (by decide +kernel) ?_
      refine rowStep 7 (by decide +kernel) ?_
      decide +kernel
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 17 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 45 (by decide +kernel) ?_
      refine rowStep 26 (by decide +kernel) ?_
      refine rowStep 35 (by decide +kernel) ?_
      refine rowStep 34 (by decide +kernel) ?_
      decide +kernel
    refine rangeStep 10 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 20 (by decide +kernel) ?_
      refine rowStep 20 (by decide +kernel) ?_
      refine rowStep 20 (by decide +kernel) ?_
      refine rowStep 16 (by decide +kernel) ?_
      refine rowStep 16 (by decide +kernel) ?_
      refine rowStep 16 (by decide +kernel) ?_
      refine rowStep 20 (by decide +kernel) ?_
      refine rowStep 20 (by decide +kernel) ?_
      refine rowStep 20 (by decide +kernel) ?_
      refine rowStep 20 (by decide +kernel) ?_
      refine rowStep 16 (by decide +kernel) ?_
      decide +kernel
    exact doneAt (by decide +kernel)
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes238 : Complete rectangles238 := by
  unfold rectangles238 f238
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 23 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 34 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 25 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 31 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes237 : Complete rectangles237 := by
  unfold rectangles237 f237
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes236 : Complete rectangles236 := by
  unfold rectangles236 f236
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 12 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 39 (by decide +kernel) ?_
      refine rowStep 31 (by decide +kernel) ?_
      decide +kernel
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 16 (by decide +kernel) ?_
    refine rangeStep 15 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 24 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 26 (by decide +kernel) ?_
    refine rangeStep 5 (by decide +kernel) ?_
    refine rangeStep 7 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 15 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes234 : Complete rectangles234 := by
  unfold rectangles234 f234
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 29 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 31 (by decide +kernel) ?_
    refine rangeStep 5 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 29 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes233 : Complete rectangles233 := by
  unfold rectangles233 f233
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 9 (by decide +kernel) ?_
    refine rangeStep 24 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 11 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 19 (by decide +kernel) ?_
    refine rangeStep 7 (by decide +kernel) ?_
    refine rangeStep 12 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 15 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes230 : Complete rectangles230 := by
  unfold rectangles230 f230
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 15 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 4 (by decide +kernel) ?_
    refine rangeStep 2 (by decide +kernel) ?_
    refine rangeStep 1 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 23 (by decide +kernel) ?_
    refine rangeStep 13 (by decide +kernel) ?_
    refine rangeStep 5 (by decide +kernel) ?_
    refine rangeStep 2 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 5 (by decide +kernel) ?_
    refine pointStep (fromRows ?_) ?_
    · refine rowStep 8 (by decide +kernel) ?_
      decide +kernel
    refine rangeStep 8 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 20 (by decide +kernel) ?_
    refine rangeStep 14 (by decide +kernel) ?_
    refine rangeStep 7 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 2 (by decide +kernel) ?_
    refine rangeStep 2 (by decide +kernel) ?_
    refine rangeStep 10 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 2 (by decide +kernel) ?_
    refine rangeStep 1 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes204 : Complete rectangles204 := by
  unfold rectangles204 f204
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 16 (by decide +kernel) ?_
    refine rangeStep 12 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes202 : Complete rectangles202 := by
  unfold rectangles202 f202
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 30 (by decide +kernel) ?_
    refine rangeStep 13 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 33 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 20 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes198 : Complete rectangles198 := by
  unfold rectangles198 f198
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 31 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 1 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 6 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes197 : Complete rectangles197 := by
  unfold rectangles197 f197
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 17 (by decide +kernel) ?_
    refine rangeStep 6 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 2 (by decide +kernel) ?_
    refine rangeStep 6 (by decide +kernel) ?_
    refine rangeStep 4 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 15 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  refine subgroup ?_ ?_
  · apply startAt
    refine rangeStep 3 (by decide +kernel) ?_
    refine rangeStep 3 (by decide +kernel) ?_
    refine rangeStep 1 (by decide +kernel) ?_
    exact doneAt (by decide +kernel)
  exact vacant
set_option maxHeartbeats 1500000000 in
set_option maxRecDepth 8192 in
lemma boxes170 : Complete rectangles170 := by
  unfold rectangles170 f170
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  refine subgroup (allPass (by decide +kernel)) ?_
  exact vacant
lemma allTests : Complete rectangles :=
  (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK boxes255 boxes254) boxes252) boxes250) boxes238) boxes237) boxes236) boxes234) boxes233) boxes230) boxes204) boxes202) boxes198) boxes197) boxes170)
end Octagon.Rows.Grade
namespace Octagon.Rows.Grade
theorem descent {x y a b : Nat} (r : (x,y) ∈ Color.rectangles)
    (l : a &&& x = a) (q : b &&& y = b)
    (u : avail (Color.outputs a) = avail (Color.outputs x))
    (v : avail (Color.outputs b) = avail (Color.outputs y))
    (sh : Shape.allowed.testBit (coverSet (Color.outputs a) (Color.outputs b)) = true)
    (ge : ∀ i, Cross (avail (Color.outputs a)) (cell (Color.outputs a) i) ∧
        Cross (avail (Color.outputs b)) (cell (Color.outputs b) i)) :
    Descent score tr Final (Color.outputs a) (Color.outputs b) := by
  apply test_ok term
  apply swiftTest
  exact allTests _ r _ (choice l u (fun i => (ge i).1))
    _ (choice q v (fun i => (ge i).2)) sh
end Octagon.Rows.Grade
open Octagon Octagon.Rows Octagon.Color

theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1.H3 := by
  apply fromInput
  intro d e h _ _ l r u v a b
  apply localOfFinal h.left h.right (trSend h.left h.right)
  refine resolved Grade.score Rows.inverse ?_ Grade.score_bound ⟨h.left,u,a⟩ ⟨h.right,v,b⟩ ?_
  · exact fun g m x y hm _ _ => Grade.score_rotate g hm x y
  exact survey rectangles Grade.score cover_rectangles Grade.descent h l r u v
