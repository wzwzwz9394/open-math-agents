import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1

/-! A verifier for the six dominating vertices with no root in a triangle argument.
The nonedge tests use simple paths, as in @longvvy's MarkedExtension1.
Here the verifier also tests two-edge extensions to an unused vertex.
It reads only branching decisions.
-/

namespace DomZero
open SimpleGraph

def bit (i : ℕ) := 1 <<< i
def row (g i : ℕ) := (g >>> (32*i)) &&& 0xffffffff
def put (g i j : ℕ) := g ||| bit (32*i+j) ||| bit (32*j+i)
def cut (a b : ℕ) := a ^^^ (a &&& b)

/-- Choice of a bit index. All uses affecting soundness explicitly check membership. -/
def pick (m : ℕ) :=
  let low := m - (m &&& (m-1))
  let token := ((low * 0x077cb531) >>> 27) &&& 31
  (0x4a8ab3499a3c275bb77f412397d2de1e1dd17020 >>> (5*token)) &&& 31

def enable (u j : ℕ) := if j < 6 then max u (j+1) else u

def spare (p : ℕ) :=
  let b := bit (pick p)
  b ||| bit (pick (cut p b))

def order (n k : ℕ) := if k < 32 then n else n+1
def label (k : ℕ) := if k < 32 then k else k-32
def add (n g x k : ℕ) := if k < 32 then put g x k else put (put g x n) n (k-32)
end DomZero

/- Valid partial embeddings and their extensions. -/
namespace DomZero
open SimpleGraph

theorem single (x y : ℕ) : (bit x).testBit y = true ↔ x = y := by
  simp [bit, Nat.shiftLeft_eq, Nat.testBit_two_pow, eq_comm]

theorem testcut (a b i : ℕ) : (cut a b).testBit i = true ↔
    a.testBit i = true ∧ b.testBit i = false := by
  simp only [cut,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem testrow (g i j : ℕ) : (row g i).testBit j = true ↔
    j < 32 ∧ g.testBit (32*i+j) = true := by
  rw [row,Nat.testBit_and, Bool.and_eq_true,Nat.testBit_shiftRight]
  rw [show (0xffffffff : ℕ)=2^32-1 by decide,Nat.testBit_two_pow_sub_one]
  simp [and_comm]

def Hit (g i j : ℕ) := (row g i).testBit j = true

theorem placed {g i j x y : ℕ} (hi : i < 32) (hj : j < 32) :
    Hit (put g i j) x y ↔ Hit g x y ∨ x = i ∧ y = j ∨ x = j ∧ y = i := by
  simp only [Hit, testrow, put, Nat.testBit_or, Bool.or_eq_true, single]
  by_cases hy : y < 32
  · have e : ∀ a b : ℕ, b < 32 → (32*a+b = 32*x+y ↔ x = a ∧ y = b) := by
      intros; omega
    rw [e _ _ hj,e _ _ hi]
    simp [hy,or_assoc]
  · simp [hy,show y ≠ i by omega,show y ≠ j by omega]

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g : ℕ}

def Goal (G : SimpleGraph V) :=
  ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k

structure State (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V) (n u g : ℕ) : Prop where
  lo : 6 ≤ n
  hi : n ≤ 32
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  deg : ∀ x, 3 ≤ G.degree x
  cover : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i)
  pos : ∀ i < 32, ∀ j, Hit g i j → i < n ∧ j < n ∧
    (i < 6 → i < u) ∧ (j < 6 → j < u) ∧ G.Adj (f i) (f j)
  avoid : ¬ Goal G
  bar : ∀ i < 6, ∀ b c, G.Adj (f i) b → G.Adj b c → ¬ G.Adj c (f i)

def Dead (n u g : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → False

theorem en (u x : ℕ) : u ≤ enable u x ∧ (x < 6 → x < enable u x) := by
  unfold enable; split <;> omega

theorem State.more (s : State G f n u g) (x : ℕ) :
    State G f n (enable u x) g := by
  refine {s with pos := ?_}
  intro i hi j h
  obtain ⟨a,b,c,d,e⟩ := s.pos _ hi _ h
  exact ⟨a,b,fun r => (c r).trans_le (en _ _).1,fun r => (d r).trans_le (en _ _).1,e⟩

theorem State.add (s : State G f n u g) {i j : ℕ} (a : i < n) (b : j < n)
    (c : i < 6 → i < u) (d : j < 6 → j < u) (e : G.Adj (f i) (f j)) :
    State G f n u (put g i j) := by
  refine {s with pos := ?_}
  intro x hx y h
  rw [placed (a.trans_le s.hi) (b.trans_le s.hi)] at h
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact s.pos _ hx _ h
  · exact ⟨a,b,c,d,e⟩
  · exact ⟨b,a,d,c,e.symm⟩

theorem State.grow (s : State G f n u g) {v : V} (fresh : ∀ j < n, f j ≠ v)
    (room : n < 32) : State G (Function.update f n v) (n+1) u g := by
  have lo := s.lo
  refine ⟨by omega,by omega,?_,s.deg,?_,?_,s.avoid,?_⟩
  · intro i hi j hj e
    by_cases h : i = n <;> by_cases k : j = n
    · exact h.trans k.symm
    · simp [h,Function.update_of_ne k] at e
      exact (fresh j (by omega) e.symm).elim
    · simp [k,Function.update_of_ne h] at e
      exact (fresh i (by omega) e).elim
    · rw [Function.update_of_ne h,Function.update_of_ne k] at e
      exact s.inj _ (by omega) _ (by omega) e
  · intro z
    obtain ⟨i,a,b⟩ := s.cover z
    exact ⟨i,a,by rwa [Function.update_of_ne (by omega : i ≠ n)]⟩
  · intro i hi j h
    obtain ⟨a,b,c,d,e⟩ := s.pos _ hi _ h
    exact ⟨by omega,by omega,c,d,by rwa [Function.update_of_ne a.ne, Function.update_of_ne b.ne]⟩
  · intro k hk
    rw [Function.update_of_ne (by omega : k ≠ n)]
    exact s.bar k hk

theorem State.rename (s : State G f n u g) {i j : ℕ} (a : i < 6) (b : j < 6)
    (c : u ≤ i) (d : u ≤ j) :
    State G (f ∘ Equiv.swap i j) n u g := by
  let σ := Equiv.swap i j
  have lo := s.lo
  have bound (x m : ℕ) (hm : 6 ≤ m) (hx : x < m) : σ x < m := by
    simp only [σ,Equiv.swap_apply_def]; split_ifs <;> omega
  refine ⟨lo,s.hi,?_,s.deg,?_,?_,s.avoid,fun k hk => s.bar (σ k) (bound _ _ le_rfl hk)⟩
  · intro x hx y hy e
    exact σ.injective (s.inj _ (bound _ _ lo hx) _ (bound _ _ lo hy) e)
  · intro z
    obtain ⟨x,hx,e⟩ := s.cover z
    exact ⟨σ x,bound _ _ le_rfl hx,by simpa [σ]⟩
  · intro x hx y h
    obtain ⟨l,m,p,q,t⟩ := s.pos _ hx _ h
    refine ⟨l,m,p,q,?_⟩
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by omega : x ≠ i)
      (by omega : x ≠ j),Equiv.swap_apply_of_ne_of_ne (by omega : y ≠ i) (by omega : y ≠ j)]
    exact t

end DomZero

/- The path search can only exclude impossible extensions. -/
namespace DomZero
open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g : ℕ}

theorem State.ring (s : State G f n u g) (l : List V) (v : V)
    (head : l.head? = some v) (nd : l.Nodup) (adj : (l++[v]).IsChain G.Adj)
    (len : l.length = 4 ∨ l.length = 8 ∨ l.length = 16) : False := by
  obtain ⟨a,p,c,e⟩ := OMA.E64Domination.cycle_of_ring_list l v (by omega) nd head adj
  apply s.avoid
  rcases len with z|z|z
  · exact ⟨2,a,p,by decide,c,e.trans z⟩
  · exact ⟨3,a,p,by decide,c,e.trans z⟩
  · exact ⟨4,a,p,by decide,c,e.trans z⟩

/-- A way to close a path. Indices above 31 add an unseen vertex. -/
def Close (G : SimpleGraph V) (f : ℕ → V) (n x k : ℕ) :=
  if k < 32 then G.Adj (f x) (f k) else
    ∃ v, (∀ j < n, f j ≠ v) ∧ G.Adj (f x) v ∧ G.Adj v (f (k-32))

theorem testshift (p z : ℕ) : (p <<< 32).testBit z = true ↔
    32 ≤ z ∧ p.testBit (z-32) = true := by
  simp [Nat.testBit_shiftLeft]

structure Path (G : SimpleGraph V) (f : ℕ → V)
    (n x d seen : ℕ) (l : List V) : Prop where
  last : l.getLast? = some (f x)
  nd : l.Nodup
  adj : l.IsChain G.Adj
  size : l.length = d
  mem : ∀ v ∈ l, ∃ i < n, f i = v ∧ seen.testBit i = true

def Next (G : SimpleGraph V) (f : ℕ → V) (n seen m : ℕ) (l : List V) :=
  ∀ j, m.testBit j = true → j < n ∧ seen.testBit j = false ∧ (f j::l).IsChain G.Adj

variable {x d seen m : ℕ} {l : List V}

theorem Path.add (p : Path G f n x d seen l) (s : State G f n u g)
    (e : Next G f n seen m l) {j : ℕ} (hj : m.testBit j = true) :
    Path G f n x (d+1) (seen ||| bit j) (f j::l) ∧
      Next G f n (seen ||| bit j) (cut (row g j) (seen ||| bit j)) (f j::l) := by
  obtain ⟨jn,fr,ad⟩ := e j hj
  have nd : f j ∉ l := by
    intro h
    obtain ⟨k,hk,eq,hk'⟩ := p.mem _ h
    have t := s.inj _ hk _ jn eq
    subst k
    simp [fr] at hk'
  constructor
  · refine ⟨by have hv := p.last; cases l <;> simp_all only [List.getLast?_nil, reduceCtorEq, List.getLast?_cons_cons],List.nodup_cons.mpr ⟨nd,p.nd⟩,ad,by simp [p.size],?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|h
    · exact ⟨j,jn,rfl,by simp [Nat.testBit_or,single]⟩
    · obtain ⟨k,hk,a,b⟩ := p.mem v h
      exact ⟨k,hk,a,by simp [Nat.testBit_or,b]⟩
  · intro i hi
    obtain ⟨a,b⟩ := (testcut _ _ _).mp hi
    obtain ⟨_,t,_,_,edge⟩ := s.pos _ (jn.trans_le s.hi) _ a
    exact ⟨t,b,List.isChain_cons_cons.mpr ⟨edge.symm,ad⟩⟩

theorem Path.finish (p : Path G f n x d seen l) (s : State G f n u g)
    {k : ℕ} (edge : Close G f n x k)
    (len : (k < 32 ∧ (d=4 ∨ d=8 ∨ d=16)) ∨ (32 ≤ k ∧ (d+1=4 ∨ d+1=8 ∨ d+1=16)))
    (head : l.head? = some (f (label k))) : False := by
  rcases len with ⟨a,b⟩|⟨a,b⟩
  · rw [label,if_pos a] at head
    rw [Close,if_pos a] at edge
    apply s.ring _ _ head p.nd (p.adj.append (by simp) ?_) (by rw [p.size]; exact b)
    simpa [p.last] using edge
  · rw [label,if_neg a.not_gt] at head
    rw [Close,if_neg a.not_gt] at edge
    obtain ⟨v,fresh,e,h⟩ := edge
    have nd : v ∉ l := by
      intro hv
      obtain ⟨j,hj,q,_⟩ := p.mem v hv
      exact fresh _ hj q
    apply s.ring (v::l) v rfl (List.nodup_cons.mpr ⟨nd,p.nd⟩) _ (by rw [List.length_cons,p.size]; exact b)
    rw [List.cons_append]
    apply List.isChain_cons.mpr
    refine ⟨by simpa [head],p.adj.append (by simp) ?_⟩
    simpa [p.last] using e


omit [Fintype V] [DecidableRel G.Adj] in
theorem next_small {j : ℕ} (e : Next G f n seen m l) (h : m.testBit j = true) :
    Next G f n seen (m ^^^ bit j) l := by
  intro i t
  rw [Nat.testBit_xor] at t
  by_cases ne : j=i
  · subst j
    rw [h,(single _ _).mpr rfl] at t
    contradiction
  have b : (bit j).testBit i = false := Bool.eq_false_iff.mpr (mt (single _ _).mp ne)
  simp only [b,Bool.xor_false] at t
  exact e _ t

end DomZero

/- Coverage of possible next vertices by the mask of branches. -/
namespace DomZero
open SimpleGraph Finset

lemma below (i n : ℕ) : (bit n - 1).testBit i = true ↔ i < n := by
  simp [bit,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one]

lemma rootbit (i : ℕ) : (63 : ℕ).testBit i = true ↔ i < 6 := below i 6

lemma oldbit {n u i : ℕ} (le : i < n) (lt : i < 6 → i ≤ u) :
    ((bit n - 1) ^^^ 63 ||| ((bit (u+1)-1) &&& 63)).testBit i = true := by
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_xor,
    Nat.testBit_and,Bool.and_eq_true,(below _ _).mpr le]
  by_cases e : i < 6
  · exact Or.inr ⟨(below _ _).mpr (by omega),(rootbit _).mpr e⟩
  · left
    rw [Bool.eq_false_iff.mpr (mt (rootbit i).mp e)]
    rfl

end DomZero

/- Simultaneous propagation of all possible last three steps. -/
namespace DomZero

def shl (m d : ℕ) := m ||| (m <<< d)
def shr (m d : ℕ) := m ||| (m >>> d)
def spreadLeft (m : ℕ) :=
  shl (shl (shl (shl (shl m 32) 64) 128) 256) 512
def spreadRight (m d : ℕ) :=
  shr (shr (shr (shr (shr m d) (2*d)) (4*d)) (8*d)) (16*d)
def spread (g m : ℕ) :=
  let a := g &&& spreadLeft m
  let b := spreadRight a 1 &&& spreadLeft 1
  spreadRight b 31 &&& 0xffffffff

lemma fold_left {m p d : ℕ}
    (h : ∀ z, p.testBit z = true → ∃ k < d, ∃ i, m.testBit i = true ∧ z = i+32*k)
    (z : ℕ) (t : (shl p (d*32)).testBit z = true) :
    ∃ k < d+d, ∃ i, m.testBit i = true ∧ z = i+32*k := by
  simp only [shl,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at t
  rcases t with a|⟨a,b⟩
  · obtain ⟨k,lt,i,b,e⟩ := h _ a
    exact ⟨k,by omega,i,b,e⟩
  · obtain ⟨k,lt,i,b,e⟩ := h _ b
    exact ⟨k+d,by omega,i,b,by omega⟩

theorem spread_left {m z : ℕ} (h : (spreadLeft m).testBit z = true) :
    ∃ k < 32, ∃ i, m.testBit i = true ∧ z = i+32*k := by
  have h0 (a : ℕ) (e : m.testBit a = true) : ∃ k < 1, ∃ i, m.testBit i = true ∧ a = i+32*k :=
    ⟨0,by decide,a,e,by simp⟩
  exact fold_left (fold_left (fold_left (fold_left (fold_left h0)))) z h

lemma fold_right {m p d s : ℕ}
    (h : ∀ z, p.testBit z = true → ∃ k < d, m.testBit (z+k*s) = true)
    (z : ℕ) (t : (shr p (d*s)).testBit z = true) :
    ∃ k < d+d, m.testBit (z+k*s) = true := by
  simp only [shr,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at t
  rcases t with a|a
  · obtain ⟨k,lt,b⟩ := h _ a
    exact ⟨k,by omega,b⟩
  · obtain ⟨k,lt,b⟩ := h _ a
    exact ⟨d+k,by omega,by rw [add_mul];convert b using 2;omega⟩

theorem spread_right {m z s : ℕ} (h : (spreadRight m s).testBit z = true) :
    ∃ k < 32, m.testBit (z+k*s) = true := by
  have h0 (a : ℕ) (e : m.testBit a = true) : ∃ k < 1, m.testBit (a+k*s) = true :=
    ⟨0,by decide,by simpa⟩
  have q := fold_right (fold_right (fold_right (fold_right (fold_right h0)))) z
  rw [one_mul] at q
  exact q h

theorem spread_hit {g m z : ℕ} (small : ∀ j, m.testBit j = true → j < 32)
    (t : (spread g m).testBit z = true) :
    z < 32 ∧ ∃ i, m.testBit i = true ∧ Hit g z i := by
  unfold spread at t
  rw [Nat.testBit_and,Bool.and_eq_true] at t
  obtain ⟨h,b⟩ := t
  have z32 : z < 32 := (below z 32).mp b
  obtain ⟨k,lt,h⟩ := spread_right h
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨j,jl,i,q,e⟩ := spread_left h.2
  rw [show (1:ℕ) = bit 0 by rfl,single] at q
  have eq : z + k*31 = 32*z := by omega
  obtain ⟨l,ll,h⟩ := spread_right h.1
  rw [Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨k',_,x,b,eb⟩ := spread_left h.2
  have sl := small x b
  exact ⟨z32,x,b,(testrow _ _ _).mpr ⟨sl,by rw [show 32*z+x=z+k*31+l*1 by omega];exact h.1⟩⟩

end DomZero

/- The last three steps of the search can be checked in parallel. -/
namespace DomZero
open SimpleGraph

def reach (g seen m : ℕ) :=
  let p := cut (spread g m) seen
  let q := cut (spread g p) (seen ||| m)
  (p <<< 32) ||| q

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x d seen m k : ℕ} {l : List V}

theorem Path.more (p : Path G f n x d seen l) (s : State G f n u g)
    (e : Next G f n seen m l) {j z : ℕ} (hj : m.testBit j = true)
    (hz : z < 32) (ne : seen.testBit z = false) (a : Hit g z j) :
    Path G f n x (d+1) (seen ||| bit j) (f j::l) ∧
    Next G f n (seen ||| bit j) (bit z) (f j::l) := by
  refine ⟨(p.add s e hj).1,?_⟩
  intro i hi
  rw [single] at hi
  subst i
  obtain ⟨zn,_,_,_,edge⟩ := s.pos _ hz _ a
  have dj : j ≠ z := fun eq => edge.ne (congrArg f eq.symm)
  exact ⟨zn,by rw [Nat.testBit_or,ne,Bool.eq_false_iff.mpr (mt (single j z).mp dj)];rfl,
    List.isChain_cons_cons.mpr ⟨edge,(e _ hj).2.2⟩⟩

theorem Path.two (p : Path G f n x d seen l) (s : State G f n u g)
    (e : Next G f n seen m l) {z : ℕ}
    (hz : (cut (spread g m) seen).testBit z = true) :
    ∃ j, m.testBit j = true ∧ Path G f n x (d+2) ((seen ||| bit j) ||| bit z) (f z::f j::l) := by
  obtain ⟨h,b⟩ := (testcut _ _ _).mp hz
  obtain ⟨zn,j,hj,a⟩ := spread_hit (fun _ h => (e _ h).1.trans_le s.hi) h
  obtain ⟨p',e'⟩ := p.more s e hj zn b a
  exact ⟨j,hj,(p'.add s e' ((single _ _).mpr rfl)).1⟩

theorem State.reached (s : State G f n u g) (edge : Close G f n x k)
    (p : Path G f n x d seen l) (e : Next G f n seen m l)
    (len : d = 1 ∨ d = 5) (hit : (reach g seen m).testBit k = true) : False := by
  unfold reach at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with a|a
  · obtain ⟨le,ha⟩ := (testshift _ _).mp a
    obtain ⟨j,_,p'⟩ := p.two s e ha
    exact p'.finish s edge (.inr ⟨le,by omega⟩) (by rw [label,if_neg le.not_gt];rfl)
  obtain ⟨hk,fre⟩ := (testcut _ _ _).mp a
  have small : ∀ z, (cut (spread g m) seen).testBit z = true → z < 32 := by
    intro z h
    exact (spread_hit (fun _ h => (e _ h).1.trans_le s.hi) ((testcut _ _ _).mp h).1).1
  obtain ⟨kn,z,hz,adj⟩ := spread_hit small hk
  obtain ⟨j,hj,p'⟩ := p.two s e hz
  obtain ⟨idx,_,_,_,edge'⟩ := s.pos _ kn _ adj
  have q : Next G f n ((seen ||| bit j) ||| bit z) (bit k) (f z::f j::l) := by
    intro t ht
    rw [single] at ht
    subst t
    refine ⟨idx,?_,List.isChain_cons_cons.mpr ⟨edge',p'.adj⟩⟩
    have nz : z ≠ k := fun eq => edge'.ne (congrArg f eq.symm)
    have nj : j ≠ k := by
      intro eq
      subst k
      simp [Nat.testBit_or,hj] at fre
    have fr : seen.testBit k = false := by
      rw [Nat.testBit_or] at fre
      cases t : seen.testBit k <;> simp [t] at fre ⊢
    rw [Nat.testBit_or,Nat.testBit_or,fr,Bool.eq_false_iff.mpr (mt (single z k).mp nz),
      Bool.eq_false_iff.mpr (mt (single j k).mp nj)]
    rfl
  exact (p'.add s q ((single _ _).mpr rfl)).1.finish s edge
    (.inl ⟨kn,by omega⟩) (by rw [label,if_pos kn];rfl)

end DomZero

/- A shorter traversal using parallel final steps. -/
namespace DomZero
open SimpleGraph

def run (g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 0) (fun _ ih d seen m =>
    if Nat.beq m 0 then 0 else
    if Nat.beq d 0 then reach g seen m else
    let j := pick m
    let b := bit j
    if Nat.beq (Nat.land m b) 0 then 0 else
    let w := Nat.lor seen b
    let p := cut (row g j) w
    Nat.lor (ih (Nat.sub d 1) w p) (ih d seen (Nat.xor m b)))

def forbid (g x : ℕ) :=
  let blocked := Nat.lor (reach g (bit x) (row g x)) (run g 32 4 (bit x) (row g x))
  let m := row g x
  let r := m &&& 63
  let p := spread g m
  let q := if x < 6 then p else (p &&& 63) ||| spread g r
  Nat.lor blocked ((r <<< 32) ||| q)

lemma run_step (g f d seen m : ℕ) :
    run g (f+1) d seen m =
    if m = 0 then 0 else if d = 0 then reach g seen m else
    if m.testBit (pick m) then
      let w := seen ||| bit (pick m)
      let p := cut (row g (pick m)) w
      run g f (d-1) w p ||| run g f d seen (m ^^^ bit (pick m))
    else 0 := by
  have matchbit : (Nat.beq (Nat.land m (bit (pick m))) 0 = true) ↔ ¬ m.testBit (pick m) = true := by
    rw [Nat.beq_eq]
    change m &&& bit (pick m) = 0 ↔ _
    constructor
    · intro h hm
      have := congrArg (fun a : ℕ => a.testBit (pick m)) h
      simp [bit,Nat.testBit_and,Nat.shiftLeft_eq,hm] at this
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases e : i = pick m
      · subst i; simp [Nat.testBit_and,h]
      · simp [bit,Nat.testBit_and,Nat.shiftLeft_eq,Ne.symm e]
  have step : run g (f+1) d seen m =
      if Nat.beq m 0 then 0 else
      if Nat.beq d 0 then reach g seen m else
      if Nat.beq (Nat.land m (bit (pick m))) 0 then 0 else
      let w := Nat.lor seen (bit (pick m))
      let p := cut (row g (pick m)) w
      Nat.lor (run g f (Nat.sub d 1) w p) (run g f d seen (Nat.xor m (bit (pick m)))) := by rfl
  rw [step]
  simp only [matchbit,ite_not]
  simp only [Nat.beq_eq]
  rfl

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x d seen m k : ℕ} {l : List V}

theorem State.run_sound (s : State G f n u g)
    (edge : Close G f n x k) (fuel a : ℕ)
    (p : Path G f n x d seen l) (e : Next G f n seen m l)
    (hd : d+a=5)
    (hit : (run g fuel a seen m).testBit k = true) : False := by
  induction fuel generalizing d seen m l a with
  | zero => change Nat.testBit 0 k = true at hit; simp at hit
  | succ f' ih =>
    rw [run_step] at hit
    split at hit
    · simp at hit
    split at hit
    · exact s.reached edge p e (by omega) hit
    split at hit
    · rename_i hj
      obtain ⟨p',e'⟩ := p.add s e hj
      rw [Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with b|b
      · exact ih (a-1) p' e' (by omega) b
      · exact ih _ p (next_small e hj) hd b
    · simp at hit

theorem State.no_forbid (s : State G f n u g) (hx : x < n)
    (edge : Close G f n x k) : (forbid g x).testBit k = false := by
  apply Bool.eq_false_iff.mpr
  have p : Path G f n x 1 (bit x) [f x] :=
    ⟨rfl,by simp,by simp,rfl,by
      intro v hv; exact ⟨x,hx,(List.mem_singleton.mp hv).symm,(single _ _).mpr rfl⟩⟩
  have ne : Next G f n (bit x) (row g x) [f x] := by
    intro j h
    obtain ⟨_,jn,_,_,e⟩ := s.pos _ (hx.trans_le s.hi) _ h
    have ne : x ≠ j := fun eq => e.ne (congrArg f eq)
    exact ⟨jn,Bool.eq_false_iff.mpr (mt (single _ _).mp ne),List.isChain_pair.mpr e.symm⟩
  have short : ((reach g (bit x) (row g x)) ||| (run g 32 4 (bit x) (row g x))).testBit k = true → False := by
    intro hit
    rw [Nat.testBit_or,Bool.or_eq_true] at hit
    exact hit.elim (s.reached edge p ne (Or.inl rfl)) (s.run_sound edge 32 4 p ne rfl)
  intro hit
  unfold forbid at hit
  change (((reach g (bit x) (row g x)) ||| (run g 32 4 (bit x) (row g x))) |||
    (((row g x &&& 63) <<< 32) ||| (if x < 6 then spread g (row g x)
    else (spread g (row g x) &&& 63) ||| spread g (row g x &&& 63)))).testBit k = true at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with h|h
  · exact short h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · obtain ⟨le,a⟩ := (testshift _ _).mp h
    rw [Nat.testBit_and,Bool.and_eq_true,rootbit] at a
    rw [Close,if_neg le.not_gt] at edge
    obtain ⟨v,_,j,q⟩ := edge
    have l := (s.pos x (hx.trans_le s.hi) _ a.1).2.2.2.2
    exact s.bar _ a.2 _ _ l.symm j q
  split at h
  · rename_i xr
    obtain ⟨kn,j,hj,a⟩ := spread_hit (fun _ h => (ne _ h).1.trans_le s.hi) h
    rw [Close,if_pos kn] at edge
    have l := (s.pos x (hx.trans_le s.hi) _ hj).2.2.2.2
    have r := (s.pos k kn _ a).2.2.2.2
    exact s.bar x xr _ _ edge r l.symm
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · rw [Nat.testBit_and,Bool.and_eq_true,rootbit] at h
    obtain ⟨kn,j,hj,a⟩ := spread_hit (fun _ h => (ne _ h).1.trans_le s.hi) h.1
    rw [Close,if_pos kn] at edge
    have l := (s.pos x (hx.trans_le s.hi) _ hj).2.2.2.2
    have r := (s.pos k kn _ a).2.2.2.2
    exact s.bar k h.2 _ _ r l.symm edge
  · have small : ∀ i, (row g x &&& 63).testBit i = true → i < 32 := by
      intro i t
      rw [Nat.testBit_and,Bool.and_eq_true,rootbit] at t
      omega
    obtain ⟨kn,j,hj,a⟩ := spread_hit small h
    rw [Nat.testBit_and,Bool.and_eq_true,rootbit] at hj
    rw [Close,if_pos kn] at edge
    have l := (s.pos x (hx.trans_le s.hi) _ hj.1).2.2.2.2
    have r := (s.pos k kn _ a).2.2.2.2
    exact s.bar j hj.2 _ _ l.symm edge r

end DomZero

/- Branch on the first possible extra neighbour, retaining the
failed choices when querying the same vertex again. -/
namespace DomZero

open SimpleGraph Finset

def Alias (u i j : ℕ) := i = j ∨ u ≤ i ∧ i < 6 ∧ u ≤ j ∧ j < 6

def Missing {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n u x b : ℕ) :=
  ∀ i < n, ∀ j < n, Alias u i j → b.testBit i = true → ¬ G.Adj (f x) (f j)

def Invalid (n u g x b : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → Missing G f n u x b → False

def Rule (n u g x b k : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → x < n → (x < 6 → x < u) → Missing G f n u x b →
    label k < n → Close G f n x k → False

def Rules (n u g x b m : ℕ) := ∀ k, m.testBit k = true → Rule n u g x b k

def keep (n x y b : ℕ) := if x = y then b &&& (bit n - 1) else 0

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x b k m y : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.rename (h : Missing G f n u x b) {i j : ℕ}
    (lo : 6 ≤ n) (a : i < 6) (c : j < 6) (d : u ≤ i) (e : u ≤ j)
    (active : x < 6 → x < u) : Missing G (f ∘ Equiv.swap i j) n u x b := by
  intro z zn w wn al t
  have fix : Equiv.swap i j x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp only [Function.comp_apply,fix]
  refine h z zn _ ?_ ?_ t
  · simp only [Equiv.swap_apply_def];split_ifs <;> omega
  · unfold Alias at *
    simp only [Equiv.swap_apply_def];split_ifs <;> omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.extend (h : Missing G f n u x b) (lo : 6 ≤ n) (xn : x < n)
    {v : ℕ} (uv : u ≤ v) {p : ℕ} {q : ℕ → V}
    (eq : ∀ i < n, q i = f i) : Missing G q p v y (keep n x y b) := by
  intro i _ j _ al t
  unfold keep at t
  split at t
  · rename_i hxy
    subst y
    rw [Nat.testBit_and,Bool.and_eq_true,below] at t
    unfold Alias at al
    have jn : j < n := by omega
    rw [eq _ xn,eq _ jn]
    exact h i t.2 j jn (by unfold Alias; omega) t.1
  · simp at t

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.enable (h : Missing G f n u x b) (lo : u ≤ k) : Missing G f n k x b :=
  fun i hi j hj a t => h _ hi _ hj (by unfold Alias at *;omega) t

lemma rule (room : order n k ≤ 32)
    (child : Invalid (order n k) (enable u (label k)) (add n g x k) y (keep n x y b)) :
    Rule n u g x b k := by
  intro V _ G _ f s xn active miss kn e
  have lo := s.lo
  by_cases old : k < 32
  · simp only [order,label,add,Close,if_pos old] at child kn e
    exact child G f ((s.more k).add xn kn (fun h => (active h).trans_le (en _ _).1)
      (en _ _).2 e) (miss.extend lo xn (en _ _).1 fun _ _ => rfl)
  simp only [order,label,add,Close,if_neg old] at child room kn e
  obtain ⟨v,fresh,ed,via⟩ := e
  let t := (s.more (k-32)).grow fresh (by omega)
  have a : G.Adj (Function.update f n v x) (Function.update f n v n) := by
    simpa [Function.update_of_ne xn.ne]
  have c : G.Adj (Function.update f n v n) (Function.update f n v (k-32)) := by
    simpa [Function.update_of_ne kn.ne]
  exact child G _ ((t.add (i:=x) (j:=n) (by omega) (by omega)
    (fun h => (active h).trans_le (en _ _).1) (by omega) a).add
    (i:=n) (j:=k-32) (by omega) (by omega) (by omega) (en _ _).2 c)
    (miss.extend lo xn (en _ _).1 (fun _ h => Function.update_of_ne h.ne _ _))

lemma combine (first : Rule n u g x b k)
    (rest : Rules n u g x (b ||| bit k) (cut m (bit k))) : Rules n u g x b m := by
  intro j t V _ G _ f s xn xa miss jn e
  by_cases eq : k = j
  · subst j; exact first G f s xn xa miss jn e
  have lo := s.lo
  apply rest j ((testcut _ _ _).mpr ⟨t,Bool.eq_false_iff.mpr (mt (single _ _).mp eq)⟩)
    G f s xn xa _ jn e
  intro a an z zn al h edge
  rw [Nat.testBit_or,Bool.or_eq_true,single] at h
  rcases h with h|rfl
  · exact miss a an z zn al h edge
  have lt := an.trans_le s.hi
  rcases al with same|⟨uk,kr,uz,zr⟩
  · subst z
    exact first G f s xn xa miss (by rwa [label,if_pos lt]) (by rwa [Close,if_pos lt])
  let p := s.rename kr zr uk uz
  have fix : Equiv.swap k z x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  apply first G _ p xn xa (miss.rename lo kr zr uk uz xa) (by rwa [label,if_pos lt])
  simpa [Close,lt,fix] using edge

end DomZero

/- Eligible choices for the search with ordered branches. -/
namespace DomZero
open SimpleGraph Finset

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x b₀ : ℕ}

def poss (n u g x : ℕ) :=
  let roots := (bit (u+1)-1) &&& 63
  let old := cut ((bit n-1) ^^^ 63 ||| roots) (bit x ||| spare (row g x))
  let old := if u < 6 then old ||| bit u else old
  let fresh := if x < 6 then bit x else roots
  cut (old ||| (fresh <<< 32)) (forbid g x)

def options (n u g x b : ℕ) := cut (poss n u g x) (b &&& 0xffffffff)

lemma State.earlier (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Rules n u g x b₀ (options n u g x b₀)) (miss : Missing G f n u x b₀)
    {i : ℕ} (le : i < n) (lt : i < 6 → i ≤ u)
    (e : G.Adj (f x) (f i)) (free : (spare (row g x)).testBit i = false ∨ (i = u ∧ u < 6)) :
    False := by
  have ld := le.trans_le s.hi
  have rel : Close G f n x i := by rwa [Close,if_pos ld]
  have q : (poss n u g x).testBit i = true := by
    unfold poss
    apply (testcut _ _ _).mpr
    refine ⟨?_,s.no_forbid xn rel⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    left
    rcases free with h|⟨rfl,lt⟩
    · have ne : x ≠ i := fun eq => e.ne (congrArg f eq)
      have ok := (testcut _ (bit x ||| spare (row g x)) i).mpr
        ⟨oldbit le lt,by rw [Nat.testBit_or,h,Bool.eq_false_iff.mpr (mt (single x i).mp ne)];rfl⟩
      split
      · rw [Nat.testBit_or,Bool.or_eq_true]; exact Or.inl ok
      · exact ok
    · simp [lt,Nat.testBit_or,single]

  have ok : (b₀ &&& 0xffffffff).testBit i = false := by
    apply Bool.eq_false_iff.mpr
    intro h;rw [Nat.testBit_and,Bool.and_eq_true] at h
    exact miss i le i le (Or.inl rfl) h.1 e
  exact closed _ ((testcut _ _ _).mpr ⟨q,ok⟩) G f s xn xa miss (by rwa [label,if_pos ld]) rel

lemma State.later (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Rules n u g x b₀ (options n u g x b₀)) (miss : Missing G f n u x b₀)
    {v : V} (fresh : ∀ i < n, f i ≠ v) (e : G.Adj (f x) v)
    {i : ℕ} (root : i < 6) (available : i ≤ u) (via : G.Adj v (f i))
    (self : x < 6 → i = x) : False := by
  have req : Close G f n x (i+32) := by
    rw [Close,if_neg (by omega),Nat.add_sub_cancel]
    exact ⟨v,fresh,e,via⟩
  have q : (poss n u g x).testBit (i+32) = true := by
    unfold poss
    apply (testcut _ _ _).mpr
    refine ⟨?_,s.no_forbid xn req⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    rw [testshift,Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    split
    · exact (single _ _).mpr (self (by assumption)).symm
    · rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(below _ _).mpr (by omega),(rootbit _).mpr root⟩

  have ok : (b₀ &&& 0xffffffff).testBit (i+32) = false := by
    apply Bool.eq_false_iff.mpr
    intro h;rw [Nat.testBit_and,Bool.and_eq_true] at h
    exact (by have := (below (i+32) 32).mp h.2;omega)
  exact closed _ ((testcut _ _ _).mpr ⟨q,ok⟩) G f s xn xa miss
    (by rw [label,if_neg (by omega),Nat.add_sub_cancel];have := s.lo;omega) req

lemma State.choose (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Rules n u g x b₀ (options n u g x b₀)) (miss : Missing G f n u x b₀) : False := by
  classical
  let a := pick (row g x)
  let b := pick (cut (row g x) (bit a))
  have ex : ∃ v, G.Adj (f x) v ∧ v ≠ f a ∧ v ≠ f b := by
    by_contra! bad
    have sub : G.neighborFinset (f x) ⊆ {f a,f b} := by
      intro y hy
      simp only [mem_insert,mem_singleton]
      exact or_iff_not_imp_left.mpr (bad y (G.mem_neighborFinset _ _ |>.mp hy))
    have le := card_le_card sub
    have d := s.deg (f x)
    rw [G.card_neighborFinset_eq_degree] at le
    have := card_insert_le (f a) ({f b} : Finset V)
    simp only [card_singleton] at this
    omega
  obtain ⟨v,e,ne,nf⟩ := ex
  have lo := s.lo
  by_cases old : ∃ i < n, f i = v
  · obtain ⟨i,le,rfl⟩ := old
    by_cases idle : i < 6 ∧ u ≤ i
    · have un : u < 6 := by omega
      have fix : Equiv.swap u i x = x :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      apply (s.rename un idle.1 le_rfl idle.2).earlier xn xa closed (miss.rename lo un idle.1 le_rfl idle.2 xa) (i:=u)
        (by omega) (by omega) _ (Or.inr ⟨rfl,un⟩)
      simpa [fix]
    · apply s.earlier xn xa closed miss le (by omega) e
      left
      apply Bool.eq_false_iff.mpr
      change ¬ (bit a ||| bit b).testBit i = true
      rw [Nat.testBit_or,Bool.or_eq_true,single,single]
      rintro (rfl|rfl)
      · exact ne rfl
      · exact nf rfl
  push Not at old
  by_cases xr : x < 6
  · exact s.later xn xa closed miss old e xr (xa xr).le e.symm (fun _ => rfl)
  obtain ⟨i,root,k⟩ := s.cover v
  have via := k.resolve_left (Ne.symm (old i (by omega)))
  by_cases idle : u ≤ i
  · have un : u < 6 := by omega
    have fix : Equiv.swap u i x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    refine (s.rename un root le_rfl idle).later xn xa closed (miss.rename lo un root le_rfl idle xa) (v:=v) ?_
      (by simpa [fix]) un le_rfl (by simpa) (fun h => (xr h).elim)
    intro j hj
    apply old
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  exact s.later xn xa closed miss old e root (by omega) via (fun h => (xr h).elim)

theorem branch {b : ℕ} (xn : x < n)
    (all : Rules n (enable u x) g x b (options n (enable u x) g x b)) : Invalid n u g x b := by
  intro V _ G _ f s miss
  exact (s.more x).choose xn (en _ _).2 all (miss.enable (en _ _).1)

theorem all_zero {x : ℕ} (empty : Invalid n u g x 0) : Dead n u g := by
  intro V _ G _ f s
  exact empty G f s (by intro i _ j _ _ h; simp at h)

end DomZero

/- Stream checker for ordered branches. -/
namespace DomZero

def first (m : ℕ) :=
  if m &&& 0xffffffff = 0 then 32 + pick (m >>> 32) else pick m

def readNode (n w : ℕ) := if w &&& 1 = 0 then n-1 else (w >>> 1) &&& 31
def remaining (w : ℕ) := if w &&& 1 = 0 then w >>> 1 else w >>> 6

def verifyList : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_,_,_,_ => 0
  | f+1,n,u,g,x,b,h,w =>
    if h = 0 then w else
      let k := first h
      let m := order n k
      let y := readNode m w
      let v := enable (enable u (label k)) y
      let p := add n g x k
      let a := keep n x y b
      if y < m ∧ m ≤ 32 then
        let z := verifyList f m v p y a (options m v p y a) (remaining w)
        verifyList f n u g x (b ||| bit k) (cut h (bit k)) z
      else 0

def launch (f n u g x b w : ℕ) :=
  let v := enable u x
  if x < n then verifyList f n v g x b (options n v g x b) w else 0

theorem verifyRules {fuel n u g x b h w : ℕ} (ok : 0 < verifyList fuel n u g x b h w) :
    0 < w ∧ Rules n u g x b h := by
  induction fuel generalizing n u g x b h w with
  | zero => simp [verifyList] at ok
  | succ f ih =>
    rw [verifyList] at ok
    split at ok
    · rename_i e
      subst h
      exact ⟨ok,by intro k t; simp at t⟩
    simp only at ok
    split at ok
    · rename_i cond
      obtain ⟨pass,rest⟩ := ih ok
      obtain ⟨pos,children⟩ := ih pass
      have p : 0 < w := by
        by_contra! bad
        simp [remaining,Nat.eq_zero_of_le_zero bad] at pos
      exact ⟨p,combine (rule cond.2 (branch cond.1 children)) rest⟩
    · simp at ok

theorem launch_sound {fuel n u g x b w : ℕ} (ok : 0 < launch fuel n u g x b w) :
    Invalid n u g x b := by
  simp only [launch] at ok
  split at ok
  · rename_i pos
    exact branch pos (verifyRules ok).2
  · simp at ok

theorem endRules {n u g x b h : ℕ} (e : h=0) : Rules n u g x b h := by
  subst h;intro k t;simp at t

end DomZero

/- Reduction-efficient presentation of the checker. -/
namespace DomZero.Direct
def bit (i : Nat) := Nat.shiftLeft 1 i
def row (g i : Nat) := Nat.land (Nat.shiftRight g (Nat.mul 32 i)) 0xffffffff
def put (g i j : Nat) := Nat.lor (Nat.lor g (bit (Nat.add (Nat.mul 32 i) j)))
  (bit (Nat.add (Nat.mul 32 j) i))
def cut (a b : Nat) := Nat.xor a (Nat.land a b)
def pick (m : Nat) :=
  let low := Nat.sub m (Nat.land m (Nat.sub m 1))
  let token := Nat.land (Nat.shiftRight (Nat.mul low 0x077cb531) 27) 31
  Nat.land (Nat.shiftRight 0x4a8ab3499a3c275bb77f412397d2de1e1dd17020 (Nat.mul 5 token)) 31
def enable (u j : Nat) := if j < 6 then max u (j+1) else u

def spare (p : Nat) :=
  let b := bit (pick p)
  b ||| bit (pick (cut p b))

def order (n k : Nat) := if k < 32 then n else n+1
def label (k : Nat) := if k < 32 then k else k-32
def add (n g x k : Nat) := if k < 32 then put g x k else put (put g x n) n (k-32)
def shl (m d : Nat) := Nat.lor m (Nat.shiftLeft m d)
def shr (m d : Nat) := Nat.lor m (Nat.shiftRight m d)
def spreadLeft (m : Nat) :=
  shl (shl (shl (shl (shl m 32) 64) 128) 256) 512
def spreadRight (m d : Nat) :=
  shr (shr (shr (shr (shr m d) (2*d)) (4*d)) (8*d)) (16*d)
def spread (g m : Nat) :=
  let a := Nat.land g (spreadLeft m)
  let b := Nat.land (spreadRight a 1) (spreadLeft 1)
  Nat.land (spreadRight b 31) 0xffffffff

def reach (g seen m : Nat) :=
  let p := cut (spread g m) seen
  let q := cut (spread g p) (Nat.lor seen m)
  Nat.lor (Nat.shiftLeft p 32) q

def run (g : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0) (fun _ ih d seen m =>
    if Nat.beq m 0 then 0 else
    if Nat.beq d 0 then reach g seen m else
    let j := pick m
    let b := bit j
    if Nat.beq (Nat.land m b) 0 then 0 else
    let w := Nat.lor seen b
    let p := cut (row g j) w
    Nat.lor (ih (Nat.sub d 1) w p) (ih d seen (Nat.xor m b)))

def forbid (g x : Nat) :=
  let blocked := Nat.lor (reach g (bit x) (row g x)) (run g 32 4 (bit x) (row g x))
  let m := row g x
  let r := m &&& 63
  let p := spread g m
  let q := if x < 6 then p else (p &&& 63) ||| spread g r
  Nat.lor blocked ((r <<< 32) ||| q)

def keep (n x y b : Nat) := if x = y then Nat.land b (Nat.sub (bit n) 1) else 0
def poss (n u g x : Nat) :=
  let roots := Nat.land (Nat.sub (bit (Nat.add u 1)) 1) 63
  let old := cut (Nat.lor (Nat.xor (Nat.sub (bit n) 1) 63) roots)
    (Nat.lor (bit x) (spare (row g x)))
  let old := if u < 6 then Nat.lor old (bit u) else old
  let fresh := if x < 6 then bit x else roots
  cut (Nat.lor old (Nat.shiftLeft fresh 32)) (forbid g x)
def options (n u g x b : Nat) := cut (poss n u g x) (Nat.land b 0xffffffff)
def first (m : Nat) :=
  if Nat.land m 0xffffffff = 0 then Nat.add 32 (pick (Nat.shiftRight m 32)) else pick m
def readNode (n w : Nat) := if Nat.land w 1 = 0 then Nat.sub n 1 else Nat.land (Nat.shiftRight w 1) 31
def remaining (w : Nat) := if Nat.land w 1 = 0 then Nat.shiftRight w 1 else Nat.shiftRight w 6

def verifyList : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_,_,_,_ => 0
  | f+1,n,u,g,x,b,h,w =>
    if h = 0 then w else
      let k := first h
      let m := order n k
      let y := readNode m w
      let v := enable (enable u (label k)) y
      let p := add n g x k
      let a := keep n x y b
      if y < m ∧ m ≤ 32 then
        let z := verifyList f m v p y a (options m v p y a) (remaining w)
        verifyList f n u g x (b ||| bit k) (cut h (bit k)) z
      else 0

def launch (f n u g x b w : Nat) :=
  let v := enable u x
  if x < n then verifyList f n v g x b (options n v g x b) w else 0



lemma bit_eq : bit = DomZero.bit := by
  unfold bit DomZero.bit
  rfl

lemma row_eq : row = DomZero.row := by
  unfold row DomZero.row
  rfl

lemma put_eq : put = DomZero.put := by
  unfold put DomZero.put
  simp only [bit_eq]
  rfl

lemma cut_eq : cut = DomZero.cut := by
  unfold cut DomZero.cut
  rfl

lemma pick_eq : pick = DomZero.pick := by
  unfold pick DomZero.pick
  rfl

lemma enable_eq : enable = DomZero.enable := by
  unfold enable DomZero.enable
  rfl

lemma spare_eq : spare = DomZero.spare := by
  unfold spare DomZero.spare
  simp only [bit_eq,cut_eq,pick_eq]

lemma order_eq : order = DomZero.order := by
  unfold order DomZero.order
  rfl

lemma label_eq : label = DomZero.label := by
  unfold label DomZero.label
  rfl

lemma add_eq : add = DomZero.add := by
  unfold add DomZero.add
  simp only [put_eq]

lemma shl_eq : shl = DomZero.shl := by
  unfold shl DomZero.shl
  rfl

lemma shr_eq : shr = DomZero.shr := by
  unfold shr DomZero.shr
  rfl

lemma spreadLeft_eq : spreadLeft = DomZero.spreadLeft := by
  unfold spreadLeft DomZero.spreadLeft
  simp only [shl_eq]

lemma spreadRight_eq : spreadRight = DomZero.spreadRight := by
  unfold spreadRight DomZero.spreadRight
  simp only [shr_eq]

lemma spread_eq : spread = DomZero.spread := by
  unfold spread DomZero.spread
  simp only [spreadLeft_eq,spreadRight_eq]
  rfl

lemma reach_eq : reach = DomZero.reach := by
  unfold reach DomZero.reach
  simp only [cut_eq,spread_eq]
  rfl

lemma run_eq : run = DomZero.run := by
  unfold run DomZero.run
  simp only [bit_eq,row_eq,cut_eq,pick_eq,reach_eq]

lemma forbid_eq : forbid = DomZero.forbid := by
  unfold forbid DomZero.forbid
  simp only [bit_eq,row_eq,reach_eq,run_eq,spread_eq]

lemma keep_eq : keep = DomZero.keep := by
  unfold keep DomZero.keep
  simp only [bit_eq]
  rfl

lemma poss_eq : poss = DomZero.poss := by
  unfold poss DomZero.poss
  simp only [bit_eq,row_eq,cut_eq,spare_eq,forbid_eq]
  rfl

lemma options_eq : options = DomZero.options := by
  unfold options DomZero.options
  simp only [cut_eq,poss_eq]
  rfl

lemma first_eq : first = DomZero.first := by
  unfold first DomZero.first
  simp only [pick_eq]
  rfl

lemma readNode_eq : readNode = DomZero.readNode := by
  unfold readNode DomZero.readNode
  rfl

lemma remaining_eq : remaining = DomZero.remaining := by
  unfold remaining DomZero.remaining
  rfl


lemma eqv (f n u g x b h w : ℕ) :
    verifyList f n u g x b h w = DomZero.verifyList f n u g x b h w := by
  induction f generalizing n u g x b h w with
  | zero => rfl
  | succ f ih =>
    rw [verifyList,DomZero.verifyList]
    simp only [ih,first_eq,order_eq,readNode_eq,enable_eq,label_eq,add_eq,
      keep_eq,options_eq,remaining_eq,bit_eq,cut_eq]

lemma speed (f n u g x b w : ℕ) :
    launch f n u g x b w = DomZero.launch f n u g x b w := by
  unfold launch DomZero.launch
  simp only [eqv,enable_eq,options_eq]

theorem sound {fuel n u g x b w : ℕ} (ok : 0 < launch fuel n u g x b w) :
    Invalid n u g x b := by
  rw [speed] at ok
  exact launch_sound ok

end DomZero.Direct

/- Labelling the six roots. Each initial graph is a subgraph,
so no absence of an edge is inferred from an unset bit. -/
namespace DomZero
open SimpleGraph Finset
open scoped Classical

theorem square {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : Goal G := by
  obtain ⟨x,p,h,e⟩ := OMA.E64Domination.cycle_of_ring_list (G:=G) [a,b,c,d] a
    (by simp) (by simp [ab.ne,bc.ne,cd.ne,da.ne.symm,ac,bd]) rfl
    (by simp [List.isChain_cons_cons,ab,bc,cd,da])
  exact ⟨2,x,p,by decide,h,e⟩

def seed0 := 0xc40000014200000181000000000000000000000000000001000000008000000040

lemma bits0 (i j : Fin 32) (h : Hit seed0 i.val j.val) :
    (i.val = 6 ∧ j.val = 7) ∨
    (i.val = 7 ∧ j.val = 6) ∨
    (i.val = 7 ∧ j.val = 8) ∨
    (i.val = 8 ∧ j.val = 7) ∨
    (i.val = 8 ∧ j.val = 6) ∨
    (i.val = 6 ∧ j.val = 8) ∨
    (i.val = 6 ∧ j.val = 0) ∨
    (i.val = 0 ∧ j.val = 6) ∨
    (i.val = 7 ∧ j.val = 1) ∨
    (i.val = 1 ∧ j.val = 7) ∨
    (i.val = 8 ∧ j.val = 2) ∨
    (i.val = 2 ∧ j.val = 8) := by
  revert i j
  unfold Hit
  decide +kernel

set_option maxHeartbeats 1200000 in
theorem start0 (cert : Invalid 9 3 seed0 0 0)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ x, 3 ≤ G.degree x)
    (D : Finset V) (six : D.card = 6)
    (dom : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d)
    (bar : ∀ z ∈ D, ∀ x y, G.Adj z x → G.Adj x y → ¬ G.Adj y z)
    (a b c : V) (ha : a ∉ D) (hb : b ∉ D) (hc : c ∉ D)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : Goal G := by
  by_contra no
  have ne₁ := ab.ne
  have ne₂ := bc.ne
  have ne₃ := ca.ne
  obtain ⟨p,hp,ap⟩ := dom a ha
  obtain ⟨q,hq,bq⟩ := dom b hb
  obtain ⟨r,hr,cr⟩ := dom c hc
  have paNe : p ≠ a := fun e => ha (e ▸ hp)
  have pbNe : p ≠ b := fun e => hb (e ▸ hp)
  have pcNe : p ≠ c := fun e => hc (e ▸ hp)
  have qaNe : q ≠ a := fun e => ha (e ▸ hq)
  have qbNe : q ≠ b := fun e => hb (e ▸ hq)
  have qcNe : q ≠ c := fun e => hc (e ▸ hq)
  have raNe : r ≠ a := fun e => ha (e ▸ hr)
  have rbNe : r ≠ b := fun e => hb (e ▸ hr)
  have rcNe : r ≠ c := fun e => hc (e ▸ hr)
  have pq : p ≠ q := by
    intro e
    exact no (square ap (show G.Adj p b by rw [e]; exact bq.symm) bc ca ab.ne pcNe)
  have qr : q ≠ r := by
    intro e
    exact no (square bq (show G.Adj q c by rw [e]; exact cr.symm) ca ab bc.ne qaNe)
  have rp : r ≠ p := by
    intro e
    exact no (square cr (show G.Adj r a by rw [e]; exact ap.symm) ab bc ca.ne rbNe)
  let T : Finset V := {p,q,r}
  have card : T.card = 3 := by simp [T,pq,qr,Ne.symm rp]
  have sub : T ⊆ D := insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr))
  have left : (D \ T).card = 3 := by rw [card_sdiff_of_subset sub,six,card]
  obtain ⟨d,e,t,de,dt,et,eq⟩ := Finset.card_eq_three.mp left
  have all : ∀ x ∈ ({d,e,t} : Finset V), x ≠ p ∧ x ≠ q ∧ x ≠ r ∧ x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    intro x h
    rw [←eq] at h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    have na : x ≠ a := fun k => ha (k ▸ h₁)
    have nb : x ≠ b := fun k => hb (k ▸ h₁)
    have nc : x ≠ c := fun k => hc (k ▸ h₁)
    simpa [T,and_assoc] using And.intro h₂ (And.intro na (And.intro nb (nc)))
  obtain ⟨dpN,dqN,drN,daN,dbN,dcN⟩ := all d (by simp)
  obtain ⟨epN,eqN,erN,eaN,ebN,ecN⟩ := all e (by simp)
  obtain ⟨tpN,tqN,trN,taN,tbN,tcN⟩ := all t (by simp)
  let f (i : ℕ) := if i=0 then p else if i=1 then q else if i=2 then r else if i=3 then d else if i=4 then e else if i=5 then t else if i=6 then a else if i=7 then b else c
  have inj : ∀ i < 9, ∀ j < 9, f i = f j → i = j := by
    intro i h j k
    interval_cases i <;> interval_cases j
    · exact fun _ => rfl
    · exact fun h => False.elim (pq h)
    · exact fun h => False.elim (rp h.symm)
    · exact fun h => False.elim (dpN h.symm)
    · exact fun h => False.elim (epN h.symm)
    · exact fun h => False.elim (tpN h.symm)
    · exact fun h => False.elim (paNe h)
    · exact fun h => False.elim (pbNe h)
    · exact fun h => False.elim (pcNe h)
    · exact fun h => False.elim (pq h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (qr h)
    · exact fun h => False.elim (dqN h.symm)
    · exact fun h => False.elim (eqN h.symm)
    · exact fun h => False.elim (tqN h.symm)
    · exact fun h => False.elim (qaNe h)
    · exact fun h => False.elim (qbNe h)
    · exact fun h => False.elim (qcNe h)
    · exact fun h => False.elim (rp h)
    · exact fun h => False.elim (qr h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (drN h.symm)
    · exact fun h => False.elim (erN h.symm)
    · exact fun h => False.elim (trN h.symm)
    · exact fun h => False.elim (raNe h)
    · exact fun h => False.elim (rbNe h)
    · exact fun h => False.elim (rcNe h)
    · exact fun h => False.elim (dpN h)
    · exact fun h => False.elim (dqN h)
    · exact fun h => False.elim (drN h)
    · exact fun _ => rfl
    · exact fun h => False.elim (de h)
    · exact fun h => False.elim (dt h)
    · exact fun h => False.elim (daN h)
    · exact fun h => False.elim (dbN h)
    · exact fun h => False.elim (dcN h)
    · exact fun h => False.elim (epN h)
    · exact fun h => False.elim (eqN h)
    · exact fun h => False.elim (erN h)
    · exact fun h => False.elim (de h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (et h)
    · exact fun h => False.elim (eaN h)
    · exact fun h => False.elim (ebN h)
    · exact fun h => False.elim (ecN h)
    · exact fun h => False.elim (tpN h)
    · exact fun h => False.elim (tqN h)
    · exact fun h => False.elim (trN h)
    · exact fun h => False.elim (dt h.symm)
    · exact fun h => False.elim (et h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (taN h)
    · exact fun h => False.elim (tbN h)
    · exact fun h => False.elim (tcN h)
    · exact fun h => False.elim (paNe h.symm)
    · exact fun h => False.elim (qaNe h.symm)
    · exact fun h => False.elim (raNe h.symm)
    · exact fun h => False.elim (daN h.symm)
    · exact fun h => False.elim (eaN h.symm)
    · exact fun h => False.elim (taN h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (ne₁ h)
    · exact fun h => False.elim (ne₃ h.symm)
    · exact fun h => False.elim (pbNe h.symm)
    · exact fun h => False.elim (qbNe h.symm)
    · exact fun h => False.elim (rbNe h.symm)
    · exact fun h => False.elim (dbN h.symm)
    · exact fun h => False.elim (ebN h.symm)
    · exact fun h => False.elim (tbN h.symm)
    · exact fun h => False.elim (ne₁ h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (ne₂ h)
    · exact fun h => False.elim (pcNe h.symm)
    · exact fun h => False.elim (qcNe h.symm)
    · exact fun h => False.elim (rcNe h.symm)
    · exact fun h => False.elim (dcN h.symm)
    · exact fun h => False.elim (ecN h.symm)
    · exact fun h => False.elim (tcN h.symm)
    · exact fun h => False.elim (ne₃ h)
    · exact fun h => False.elim (ne₂ h.symm)
    · exact fun _ => rfl
  have cov : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i) := by
    have idx : ∀ z ∈ D, ∃ i < 6, f i = z := by
      intro z hz
      by_cases k : z ∈ T
      · simp only [T,mem_insert,mem_singleton] at k
        rcases k with rfl|rfl|rfl
        · exact ⟨0,by decide,rfl⟩
        · exact ⟨1,by decide,rfl⟩
        · exact ⟨2,by decide,rfl⟩
      have m := mem_sdiff.mpr ⟨hz,k⟩
      rw [eq] at m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact ⟨3,by decide,rfl⟩
      · exact ⟨4,by decide,rfl⟩
      · exact ⟨5,by decide,rfl⟩
    intro v
    by_cases h : v ∈ D
    · obtain ⟨i,l,rfl⟩ := idx v h
      exact ⟨i,l,.inl rfl⟩
    obtain ⟨z,hz,ev⟩ := dom v h
    obtain ⟨i,lt,rfl⟩ := idx z hz
    exact ⟨i,lt,.inr ev⟩
  apply all_zero cert G f
  have rb : ∀ i < 6, ∀ x y, G.Adj (f i) x → G.Adj x y → ¬ G.Adj y (f i) := by
    intro i hi
    apply bar
    have inc : ({d,e,t} : Finset V) ⊆ D := by rw [←eq];exact sdiff_subset
    interval_cases i
    · exact hp
    · exact hq
    · exact hr
    · exact inc (show d ∈ ({d,e,t} : Finset V) by simp)
    · exact inc (show e ∈ ({d,e,t} : Finset V) by simp)
    · exact inc (show t ∈ ({d,e,t} : Finset V) by simp)
  refine ⟨by decide,by decide,inj,deg,cov,?_,no,rb⟩
  intro i hi j h
  have hj := ((testrow _ _ _).mp h).1
  have bits := bits0 ⟨i,hi⟩ ⟨j,hj⟩ h
  simp only at bits
  rcases bits with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
  · exact ab
  · exact ab.symm
  · exact bc
  · exact bc.symm
  · exact ca
  · exact ca.symm
  · exact ap
  · exact ap.symm
  · exact bq
  · exact bq.symm
  · exact cr
  · exact cr.symm

end DomZero

/- Checked search. -/
namespace DomZero.D0
/- size 28529 65799 -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part0 : Invalid 15 6 0x20100000500800002820000012100000020800000c01000000c40000014200000181000010000000480000002400000001000000008000000240 14 0 :=
  (@Direct.sound 21 _ _ _ 14 _ 0x4238c009508c8c02544201548401547c7c005f2346048d1810024308188e300210804a9f1f0017c8e301238c040090c206232300884012a006006003003152a1f03ef8000c0c0c0c0d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part1 : Invalid 14 6 0x100800002820000012100000020800000c01000000c40000014200000181000010000000080000002400000001000000008000000240 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x806f8f9f3e00c00c060c0c08d1803011a300646ea374e9d0030030f81818303 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 9 _ _ _ 10 _ 0x11d74030175d00301 (by decide +kernel))) (@combine _ _ _ _ _ 11 _ (@rule _ _ _ _ _ 11 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x8f8f8006021f1f000c043a740300603011d004e801 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x10741d086100c4308060f81f7c000606060606f82be060840c1081800f8f87cf8000c0306060a06 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x1000800200dd00c03002e8e8e800300c00ba0017cfc2f80df03000400c0c0 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x1000800200dd460d183002e8e8e81183460c00ba0017cfc2f80df05000400c140 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 14 (by decide) part0) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part2 : Invalid 14 6 0x100100002820000012100000020800000c01000000c40000014200000181000010000000080000000400000001000000008000002240 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x806f8f9f3e00c00c060c0c08d1803011a300646ea374e9d0030030f81818303 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 14 (by decide) (@Direct.sound 12 _ _ _ 14 _ 0x215000067c7c0c00d5 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 14 (by decide) (@Direct.sound 12 _ _ _ 14 _ 0x215000067c7c0c00d5 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) (@Direct.sound 17 _ _ _ 14 _ 0x2a800f8f87cf8000c030606a801f1f0f9f00006060c0d5 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 14 (by decide) (@Direct.sound 16 _ _ _ 14 _ 0x801f1f0f9f00006060c0d5 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part3 : Invalid 14 6 0x42000000a20000012100000220800001c01000000c40000014200000181000030000000080000000400000001000000008000000240 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x100200100600200100600df1f3e7c0180180c181800c00600df1f3e7c0180180c18180e8740474e8030030030060301 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part4 : Invalid 14 6 0x41000000a20000012100000220800001c01000000c40000014200000181000010000000280000000400000001000000008000000240 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x100200100600200100600df1f3e7c0180180c181800c00600df1f3e7c0180180c18180e8740474e8030030030060301 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part5 : Invalid 13 6 0xa20000012100000020800001c01000000c40000014200000181000010000000080000000400000001000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x26c6c6c074030 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x26c6cd8074050 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0x26c6c0 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 10 _ _ _ 0 _ 0x26c6c0 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part4) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part3) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part6 : Invalid 13 6 0x828000012100000020800000c01000000c40000014200000181000010000000080000001400000001000000008000000240 10 0 :=
  (@Direct.sound 18 _ _ _ 10 _ 0x1460d18300200c030021f1f000c043a740180180180301808008010010021f1f000c041b0004d8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part7 : Invalid 13 6 0x820000012100000020800000c01000000c40000014200000181000010000000080000000400000001000000008000000240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) part6) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x80200401d0e8086c6c008020086cd81 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 9 _ _ _ 10 _ 0x1001009b003 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 9 _ _ _ 10 _ 0x1002009b005 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 10 (by decide) part5) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) part2) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) part1) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part8 : Invalid 14 6 0x102000002808000012100000020800000c01000000c40000014200000181000020000000080000001400000001000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 13 (by decide) (@Direct.sound 11 _ _ _ 13 _ 0x100000e801 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 13 (by decide) (@Direct.sound 10 _ _ _ 13 _ 0x1000007401 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 13 (by decide) (@Direct.sound 19 _ _ _ 13 _ 0x200200305000800c0c108182103000f8f8f9f00018060c0c140c3a7403006030175d00301 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 14 (by decide) (@Direct.sound 14 _ _ _ 14 _ 0x4008010010021f1f000c05b (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 19 _ _ _ 14 _ 0x50909b42426c21085b6c00400200c00400200c037c7c7cf8060030183036db6c008010010021f1f000c05b (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part9 : Invalid 13 6 0x828000012100000020800000c01000000c40000014200000181000010000000080000001400000001000000008000000240 10 0 :=
  (@Direct.sound 18 _ _ _ 10 _ 0x1460d18300200c030021f1f000c043a740180180180301808008010010021f1f000c041b0004d8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part10 : Invalid 13 5 0x808000012100000020800000c01000000c40000014200000181000000000000080000001400000001000000008000000240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) part9) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x203a1d0106cd81 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x46c6c00600300df1f1f3e01800c060c0db000f8f8f9f00018060c0c003000c (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part8) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part11 : Invalid 14 6 0x1020000020010000061000000a0800000c01000000c40000014200000181000020000000080000000400000001000000008000001240 12 62 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 14 (by decide) (@Direct.sound 14 _ _ _ 14 _ 0x4f8f81be3e06fbe0c7c7c1f0f83001800db (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 14 (by decide) (@Direct.sound 14 _ _ _ 14 _ 0x4f8f81be3e06fbe0c7c7c1f0f83001800db (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) (@Direct.sound 21 _ _ _ 14 _ 0x1001f1f0f9f00006060c0c00f87c7cf80003030606fbef803057df7c03033e0029f000db (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 14 (by decide) (@Direct.sound 21 _ _ _ 14 _ 0x1001f1f0f9f00006060c0c00f87c7cf80003030606fbef803057df7c03033e0029f000db (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part12 : Invalid 14 5 0x1018000020010000061000000a0800000c01000000c40000014200000181000000000000280000002400000001000000008000001240 12 0 :=
  (@Direct.sound 26 _ _ _ 12 _ 0x400f8f87cf80003030606007c3e3e7c00018183037df7c0182befbe01819f0014f80060050147c0057df7c7cf9f00050c006018f8006fbef8f9f3e000a19d7474e873a7400714e9d001c3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part13 : Invalid 14 5 0x1010000020010000061000000a0800000c01000000c40000014200000181000000000000280000000400000001000000008000001240 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 12 (by decide) part12) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x8006000d1c60191c6018e8e87474018060018060c0dd1d0ae8e83 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 19 _ _ _ 14 _ 0x184840342420183e07df000181818181be0af81b200600300df1f1f3e01800c060c0d9 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part14 : Invalid 14 5 0x1018000020010000061000000a0800000c01000000c40000014200000181000000000000280000002400000001000000008000001240 12 0 :=
  (@Direct.sound 26 _ _ _ 12 _ 0x400f8f87cf80003030606007c3e3e7c00018183037df7c0182befbe01819f0014f80060050147c0057df7c7cf9f00050c006018f8006fbef8f9f3e000a19d7474e873a7400714e9d001c3 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part15 : Invalid 14 5 0x1008000020010000061000000a0800000c01000000c40000014200000181000000000000080000002400000001000000008000001240 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 12 (by decide) part14) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x8006000d1c60191c6018e8e87474018060018060c0dd1d0ae8e83 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 19 _ _ _ 14 _ 0x121840310c20183e07df000181818181be0af81b200600300df1f1f3e01800c060c0d9 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part16 : Invalid 14 5 0x1006000020010000061000000a0800000c01000000c40000014200000181000000000000080000000400000021000000208000001240 12 0 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x5f1f037c7c0df7c18f8f83e1f06003001a12100c018006fbef8f9f3e000a1886100c018006fbef8f9f3e000a18e9d75d0323050748c14743ef9f3a00050c8c141d23051d0fbe7ce800143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part17 : Invalid 14 5 0x1004000020010000061000000a0800000c01000000c40000014200000181000000000000080000000400000021000000008000001240 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 12 (by decide) part16) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x47c0050f800a08e30061d047180303a0a238c0183a08e300607415d03 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 17 _ _ _ 14 _ 0x1005002894067c94067c7c19280cf9280cf8f837c1b20140140d9 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part18 : Invalid 14 5 0x1006000020010000061000000a0800000c01000000c40000014200000181000000000000080000000400000021000000208000001240 12 0 :=
  (@Direct.sound 19 _ _ _ 12 _ 0x5f1f037c7c0df7c18f8f83e1f06003001a12100c018006fbef8f9f3e000a1886100c018006fbef8f9f3e000a18e9d75d0323050748c14743ef9f3a00050c8c141d23051d0fbe7ce800143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part19 : Invalid 14 5 0x1002000020010000061000000a0800000c01000000c40000014200000181000000000000080000000400000001000000208000001240 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) part18) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x47c0030f800608e300a1d047180503a06238c0283a08e300a0740e30576305751829d8c14e83 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 14 (by decide) (@Direct.sound 15 _ _ _ 14 _ 0x10030018003000df7c1b200c00cfbe0d9 (by decide +kernel))) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part20 : Invalid 14 6 0x1020000020110000061000000a0800000c01000000c40000014200000181000020000000180000000400000001000000008000001240 13 0 :=
  (@Direct.sound 22 _ _ _ 13 _ 0x411a30060234600c8dd46e9d3a0060061f030306071c60191c6018e8e87474018060018060c0c238c0187411c600c0e8284718050e8238c0281d03 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part21 : Invalid 13 5 0x110000061000000a0800000c01000000c40000014200000181000000000000180000000400000001000000008000001240 12 14 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 4 (by decide) (@Direct.sound 5 _ _ _ 4 _ 0x16c (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x1000c11c60143a08e300a0740c8c141d23051d0fbe7ce800143 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x24a033e4a033e3e0c11c600c3a08e3006074148c141d23051d0fbe7ce800143 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x10f81f7c000606060606037c7c7cf8060030183034718064718063a3a1d1d006018006018303 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part20) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part22 : Invalid 14 6 0x1020000020090000061000000a0800000c01000000c40000014200000181000020000000080000001400000001000000008000001240 13 0 :=
  (@Direct.sound 22 _ _ _ 13 _ 0x411a30060234600c8dd46e9d3a0060061f030306071c60191c6018e8e87474018060018060c0c47180307411c600c0e8288e300a0e8238c0281d03 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part23 : Invalid 13 5 0x190000061000000a0800000c01000000c40000014200000181000000000000180000001400000001000000008000001240 1 0 :=
  (@Direct.sound 18 _ _ _ 1 _ 0x8060dd0183740c0cd8060ce8183019b06e8374d8060060180c3a033a0181806060606031d3a00a1ba3a00a18180a18d9b005028503 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part24 : Invalid 13 5 0x90000061000000a0800000c01000000c40000014200000181000000000000080000001400000001000000008000001240 12 6 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part23) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 3 (by decide) (@Direct.sound 5 _ _ _ 3 _ 0x16c (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 19 _ _ _ 13 _ 0x1000c238c0283a08e300a0740c8c141d23051d0fbe7ce800143 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 13 (by decide) (@Direct.sound 19 _ _ _ 13 _ 0x24a033e4a033e3e0c238c0183a08e3006074148c141d23051d0fbe7ce800143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 18 _ _ _ 13 _ 0x10f81f7c000606060606037c7c7cf8060030183034718064718063a3a1d1d006018006018303 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part22) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part25 : Invalid 13 5 0x50000061000000a0800000c01000000c40000014200000181000000000000080000000400000011000000008000001240 12 2 :=
  (@Direct.sound 24 _ _ _ 12 _ 0x411c606e823460dd0238c0ce823460ce81ba3a15d1d0b182bb182ba8c14ec60a7419f053a3a14e9d001c53e0a747429d3a0038a7df06fbe0d182bb182ba8c14ec60a7419b05 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part26 : Invalid 13 5 0x10000061000000a0800000c01000000c40000014200000181000000000000080000000400000001000000008000001240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x20dd1d06e8e83740cf819d1d0674e800e19f033a3a0ce9d001c33e0c19d033606d8143 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) part25) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 12 (by decide) part24) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 12 (by decide) part21) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x175d1d3a1ceba3a7438e9d75d031d3aeba06 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) part19) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 13 (by decide) part17) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) part15) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) part13) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part11) (endRules (by decide +kernel)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part27 : Invalid 12 5 0x61000000a0800000c01000000c40000014200000181000000000000080000000400000001000000008000000240 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 19 _ _ _ 1 _ 0x400cc80199191964c803003003000c0300c00300c018030060180cd9b6db030632c80d903 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part26) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part28 : Invalid 13 6 0x420000002300000120800000c01000000c40000014200000181000018000000080000000400000001000000008000000240 12 0 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x1000801828002006060840c1081800f87c7cf8000c0306060a061d3a018030180bae80180800f87c7cf8000c030606001800606cd81 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part29 : Invalid 13 6 0x410000002300000120800000c01000000c40000014200000181000008000000180000000400000001000000008000000240 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x1000801828002006060840c10818007c7c7cf8000c0306060a061d3a018030180bae801808007c7c7cf8000c030606001800606cd81 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part30 : Invalid 13 6 0x10000063000000a0800000c01000000c40000014200000181000008000000080000000400000001000000008000001240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 12 (by decide) (@Direct.sound 10 _ _ _ 12 _ 0x8180c060603 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x1050281414 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x100a014747403014028e8e8061b36006060c0c6cd801818303 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x1074e8006060c0c0e9d000c0c1818740c3a06 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x1074e8006060c0c0e9d000c0c1818740c3a06 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 15 _ _ _ 13 _ 0x8f80c3e030f80c7c061d031d03028051d1d00d9 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 13 (by decide) (@Direct.sound 15 _ _ _ 13 _ 0x8f80c3e030f80c7c061d031d03028051d1d00d9 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) (@Direct.sound 16 _ _ _ 13 _ 0x11f0187c06074e8006060c0c140d91f0187c06074e8006060c0c140d9 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 15 _ _ _ 13 _ 0x11f0187c06074e8006060c0c140d9 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 15 _ _ _ 13 _ 0x11f0187c06074e8006060c0c140d9 (by decide +kernel))) (endRules (by decide +kernel)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part31 : Invalid 12 6 0x63000000a0800000c01000000c40000014200000181000008000000080000000400000001000000008000000240 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part30) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part32 : Invalid 12 6 0x2300000020800000c01000000c40000014200000181000008000000080000000400000001000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 21 _ _ _ 0 _ 0x40f80632323201f00c6464640c80000 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 21 _ _ _ 0 _ 0x40f80a32323201f0146464646400000 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0xbefbe01818fbef8060600 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x2fbef803051f7df0060a00 (by decide +kernel))) (@combine _ _ _ _ _ 11 _ (@rule _ _ _ _ _ 11 0 (by decide) part31) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part29) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part28) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part33 : Invalid 12 5 0x2140000020800000c01000000c40000014200000181000000000000080000000400000009000000008000000240 10 0 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x12323008840111918044200801801800e8020006c6cd8074050046c028d80020000074010d80021919001411936c8e831d0605014132320f8028c81f005191919190000001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part34 : Invalid 12 5 0x2120000020800000c01000000c40000014200000181000000000000080000000400000001000000088000000240 10 0 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x1238c008420111c60042100801801801d0020006c6c6c074030046c019b000200000e8011b00021936c8e831d060300c11919000c132320f8018c81f003191919032000001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part35 : Invalid 12 5 0x2100000020800000c01000000c40000014200000181000000000000080000000400000001000000008000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 10 (by decide) part34) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) part33) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) part32) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x406c6c0040100802640180c0030c100182fbef806063efbe018180011936c8e831d060501411919000c1 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x406c6c0040200802640180c00c3040060befbe00c147df7c018280011919001411936c8e831d060300c1 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 0 (by decide) part27) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part10) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part7) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part36 : Invalid 14 6 0x102000002810000012040000020800000c01000000c40000014200000181000020000000100000000400000009000000008000000240 13 0 :=
  (@Direct.sound 22 _ _ _ 13 _ 0x87cf807caa502aca0554a055002a82502a8015402a03ef9f42f8021f02a805400013e00040027c0008040100200551d00040001540f9f00100040f8040010023afba055 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part37 : Invalid 14 5 0x100800002810000012040000020800000c01000000c40000014200000181000000000000100000002400000009000000008000000240 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x400e810a38401000400ba0007df3e85f00403e04a81d0075083a3a741d1d0e805402002f8f8081081009f1f01001075f3af9d00141540f9f00100040f8040010023afba055 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part38 : Invalid 13 5 0x810000012040000020800000c01000000c40000014200000181000000000000100000000400000009000000008000000240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x2000400101743a020002075f3af9d00141743a02001 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x401f000200002007c00080000801001001001 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x23a0e8023a740203a74026db1b36001820280146c01 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x1008020100800402075d0fbe0c04006086db060802800a001 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) part37) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part36) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part39 : Invalid 13 4 0x808000012040000020800000c01000000c40000014200000181000000000000000000001400000009000000008000000240 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x4001002e8747c3e7df0101f0201f025402002f8f8081081009f1f01001075f3af9d0014154008000800553e017c08f805f021d7dd023afba0550001000405d0e80800081d7cebe7400505d0e8080055 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part40 : Invalid 12 5 0x2140000020800000c01000000c40000014200000181000000000000080000000400000009000000008000000240 10 0 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x12323008840111918044200801801800e8020006c6cd8074050046c028d80020000074010d80021919001411936c8e831d0605014132320f8028c81f005191919190000001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part41 : Invalid 13 5 0x410000002060000120800000c01000000c40000014200000181000000000000100000000400000009000000088000000240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 8 _ _ _ 1 _ 0x16c00 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x40606e80606e9b03740dd3606e81ba6c0c060180603018030180c030180c0180dd1d0050c03 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 14 _ _ _ 13 _ 0x200030fbe060060030019d03 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x308121840c10c20190c2067df023e0180100400200802103043080621030fbe063e01801740dd03 (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part42 : Invalid 12 5 0x2060000021800000c01000000c40000014200000181000000000000040000000400000009000000088000000240 0 0 :=
  (@Direct.sound 22 _ _ _ 0 _ 0x1366db006d8006366db006d800664e9d7401ba001b6006366cfbef8f9f3e000a187c036cc9d3ae803740036c00c6cd9f7df1f3e7c0014307c06d9900c00c00300300300300c00c00c00c00c03003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part43 : Invalid 12 4 0x2060000020800000c01000000c40000014200000181000000000000000000000400000009000000088000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part42) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x207c3e3e3e06640319190143 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x11f7c1990180143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part41) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part44 : Invalid 12 4 0x2040000020800000c01000000c40000014200000181000000000000000000000400000009000000008000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 10 (by decide) part43) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part40) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part39) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part38) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part45 : Invalid 14 6 0x102000002810000012020000020800000c01000000c40000014200000181000020000000100000000400000001000000088000000240 13 0 :=
  (@Direct.sound 23 _ _ _ 13 _ 0xa502aca0554a055002a82502a801540f9f00f9502a03efa17df0023e02a805400010f80040021f0008010100200553a00040001540f8f801000403e040010023eeba055 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part46 : Invalid 14 5 0x100800002810000012020000020800000c01000000c40000014200000181000000000000100000002400000001000000088000000240 13 0 :=
  (@Direct.sound 18 _ _ _ 13 _ 0x401d011c30801000400ba0007df42fbe00407c04a81d0075083a3a741d1d0e805402002f9f0082101009f3e01001075f3af9d000c1540f8f801000403e040010023eeba055 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part47 : Invalid 13 5 0x810000012020000020800000c01000000c40000014200000181000000000000100000000400000001000000088000000240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x20004001017474020002075f3af9d000c1747402001 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x4007c00200002001f00080000800401001001 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x4741d0043a3a0403a3a04db6366c018201800c0d81 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x80401008040020103ae800c04018200608018006001 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) part46) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part45) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part48 : Invalid 13 4 0x808000012020000020800000c01000000c40000014200000181000000000000000000001400000001000000088000000240 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x4001002e8747c3ef9f0103e0203e025402002f9f0082101009f3e01001075f3af9d000c154008000800550f817c083e05f021f75d023eeba0550001000405d1d00800081d7cebe7400305d1d0080055 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part49 : Invalid 12 5 0x2120000020800000c01000000c40000014200000181000000000000080000000400000001000000088000000240 10 0 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x1238c008420111c60042100801801801d0020006c6c6c074030046c019b000200000e8011b00021936c8e831d060300c11919000c132320f8018c81f003191919032000001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part50 : Invalid 13 5 0x410000002060000120800000c01000000c40000014200000181000000000000100000000400000009000000088000000240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 1 (by decide) (@Direct.sound 8 _ _ _ 1 _ 0x16c00 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x40606e80606e9b03740dd3606e81ba6c0c060180603018030180c030180c0180dd1d0050c03 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 13 (by decide) (@Direct.sound 14 _ _ _ 13 _ 0x200030fbe060060030019d03 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x308121840c10c20190c2067df023e0180100400200802103043080621030fbe063e01801740dd03 (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part51 : Invalid 12 5 0x2060000021800000c01000000c40000014200000181000000000000040000000400000009000000088000000240 0 0 :=
  (@Direct.sound 22 _ _ _ 0 _ 0x1366db006d8006366db006d800664e9d7401ba001b6006366cfbef8f9f3e000a187c036cc9d3ae803740036c00c6cd9f7df1f3e7c0014307c06d9900c00c00300300300300c00c00c00c00c03003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part52 : Invalid 12 4 0x2060000020800000c01000000c40000014200000181000000000000000000000400000009000000088000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part51) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x207c3e3e3e06640319190143 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x11f7c1990180143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part50) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part53 : Invalid 12 4 0x2020000020800000c01000000c40000014200000181000000000000000000000400000001000000088000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) part52) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part49) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part48) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part47) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part54 : Invalid 13 6 0x8100000142000000a0800000411000000c40000014200000181000008000000120000000400000001000000008000000240 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x186102861021f030543081430810f818188610310c2060f81f7c000c060606060a0675d006020f81f7c000c060606061f00c3e01811a30060234600c8dd46e9d3a00600600df0306066db01 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part55 : Invalid 13 6 0x8010000142000000a0800000411000000c40000014200000181000008000000020000000400000001000000008000001240 12 0 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x2037c7c7cf8060030183030234600c0468c0191ba8dd3a7400c00c01be060c0c037c7c7cf80600301830301d0303a06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part56 : Invalid 13 6 0x10000062000000a0800000c11000000c40000014200000181000008000000020000000400000001000000008000001240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x10180603 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) (@Direct.sound 8 _ _ _ 12 _ 0x205014 (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x23a74006060c0c3a74006060c0c3a061d0307 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x474e800c0c181874e800c0c1818740c3a06 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 14 _ _ _ 13 _ 0x80180600600c00c018740c740d9 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 13 (by decide) (@Direct.sound 14 _ _ _ 13 _ 0x80180600600c00c018740c740d9 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x4018036c00c01b6 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x4018036c00c01b6 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x400c036c00601b6 (by decide +kernel))) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part57 : Invalid 12 6 0x62000000a0800000c11000000c40000014200000181000008000000020000000400000001000000008000000240 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part56) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part58 : Invalid 12 6 0x42000000a0800000411000000c40000014200000181000008000000020000000400000001000000008000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x8c832320 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 5 (by decide) (@Direct.sound 15 _ _ _ 5 _ 0x832c875b6419000401b020c (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 5 (by decide) (@Direct.sound 15 _ _ _ 5 _ 0x832c875b641900040603604 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) part57) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part55) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part54) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part59 : Invalid 13 6 0x820000010010000022800000411000000c40000014200000181000014000000020000000400000001000000008000000a40 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x572e4718064718063a3a1d1d0060180060183035c060181d3a00301830305035c75d1d3a1c060181d3a00301830305035c0e9d00180c18180180197 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part60 : Invalid 13 6 0x810000010010000022800000411000000c40000014200000181000004000000120000000400000001000000008000000a40 11 46 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x14718064718063a3a1d1d006018006018303238c03238c031d1d0e8e80300c00300c1818018018018036400c00c00c01b2 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part61 : Invalid 13 6 0x808000010010000022800000411000000c40000014200000181000004000000020000001400000001000000008000000a40 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x4eba3a74380c0303a740060306060a06b972e4718064718063a3a1d1d0060180060183035c060181d3a00301830305035c0e9d00180c18180180197 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part62 : Invalid 12 6 0x10000022800000411000000c40000014200000181000004000000020000000400000001000000008000000a40 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x10300c0c018180c00600603 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 11 (by decide) (@Direct.sound 10 _ _ _ 11 _ 0x20a02828050502800c00c (by decide +kernel))) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0x474e80180c18183a7400c060c0c01806 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0x474e80180c18183a7400c060c0c01806 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x85cb81ae0b97035c00c060180c00c00c00c00c01806030030180180c0d7 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x85cb81ae0b97035c00c060180c00c00c00c00c01806030030180180c0d7 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part61) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part60) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part59) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part63 : Invalid 11 6 0x22800000411000000c40000014200000181000004000000020000000400000001000000008000000240 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part62) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part64 : Invalid 11 5 0x20c00000411000000c40000014200000181000000000000020000000400000005000000008000000240 0 0 :=
  (@Direct.sound 29 _ _ _ 0 _ 0x432c811c600c11c600c1d07415d06c832170db6047180304718030741d05741990323201d06c970db2032b8b9701d06035c028000c0300e0b8b800c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part65 : Invalid 11 5 0x20a00000411000000c40000014200000181000000000000020000000400000001000000048000000240 0 0 :=
  (@Direct.sound 29 _ _ _ 0 _ 0x432c811c601411c60141d0740dd06c80c970db6047180504718050741d03741993201d06c80c97172e03a0c0ab836c80cae01800140500e0b8b80143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part66 : Invalid 11 5 0x20800000411000000c40000014200000181000000000000020000000400000001000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) part65) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) part64) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) part63) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x45ccae00600c0e018b800c7 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x22e65700500a07018b80147 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part58) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part67 : Invalid 11 4 0x20800000401000000c40000014200000181000000000000000000000400000001000000008000000240 9 14 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part66) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part53) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part44) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part35) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part68 : Invalid 14 6 0x102000002810000012080000020400000c01000000c40000014200000181000020000000100000000800000005000000008000000240 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) (@Direct.sound 7 _ _ _ 10 _ 0x41d03 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x11d00 (by decide +kernel))) (@combine _ _ _ _ _ 11 _ (@rule _ _ _ _ _ 11 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x207c00080080f8001001000800874011d005d03 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x10e9d00e83a0000840c10c2018840c3ef818f806 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 14 (by decide) (@Direct.sound 16 _ _ _ 14 _ 0x8061006100c2013e7df1f3e54000550008a802a8a808a950fbe7cf95 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 14 (by decide) (@Direct.sound 14 _ _ _ 14 _ 0xaa00aa00aa2a54a855502a15 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) (@Direct.sound 20 _ _ _ 14 _ 0x48c8c0254851c20090802a90c206a81f7c464601108025400c00c086100c861032a7c3e7df011f00d5 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part69 : Invalid 13 5 0xa10000012080000020400001c01000000c40000014200000181000000000000100000000800000005000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x40606e80606e9b03740dd3606e81ba6c0c060180603018030180c030180c0180dd1d0050c03 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x26c6cd8074050 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) (@Direct.sound 13 _ _ _ 13 _ 0x8020027c020004008f804001075f3af9d00141 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 13 _ _ _ 13 _ 0x8020027c020004008f804001075f3af9d00141 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 15 _ _ _ 13 _ 0x10017cf8008005f3e00275d0fbe0c043a1d004002001 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part70 : Invalid 13 6 0x830000012080000020400000c01000000c40000014200000181000010000000100000000800000005000000008000000240 10 0 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x203e000400107c7c040010e9d00ba1d0100f800100041f1f0100043a7402e87404f8f808013e3e02004e87405d0e8086c0011b0005b0003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part71 : Invalid 13 5 0x810000012080000020400000c01000000c40000014200000181000000000000100000000800000005000000008000000240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) part70) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x80027c081f02010d805 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 10 (by decide) part69) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x206c6c0d80d8036421b1b360d8d86c06c00000061f7c0c00c0060033a06 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part68) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part72 : Invalid 12 5 0x2180000020600000c01000000c40000014200000181000000000000080000000800000005000000048000000240 0 0 :=
  (@Direct.sound 22 _ _ _ 0 _ 0x1366db006d8006366db006d800664e9d7401ba001b6006366cfbef8f9f3e000a187c036cc9d3ae803740036c00c6cd9f7df1f3e7c0014307c06d9900c00c00300300300300c00c00c00c00c03003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part73 : Invalid 12 5 0x2180000020400000c01000000c40000014200000181000000000000080000000800000005000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) part72) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 21 _ _ _ 0 _ 0x4c8c8f800a3219191f0014646400000 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x80f810010011d7dd0201f02075f3af9d001411d7dd02001 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x80f810010011d7dd0201f02075f3af9d001411d7dd02001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 21 _ _ _ 12 _ 0x1003ef9f42f8020000800fbe7d0be008000200500140020140146c01001001 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part74 : Invalid 12 4 0x2080000020400000c01000000c40000014200000181000000000000000000000800000005000000008000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part73) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x14a0650294080104a0400800106db060b6d8d9b000c10010c9b647418e830280a081f0f8f8f819900c6464050c1 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x101004001001820086464005047df0664060050c1 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part71) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part75 : Invalid 11 3 0x20400000401000000c40000014200000181000000000000000000000000000005000000008000000240 9 14 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part74) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part76 : Invalid 14 6 0x102000002810000012080000020200000c01000000c40000014200000181000020000000100000000800000001000000048000000240 13 0 :=
  (@branch _ _ _ 13 _ (by decide) (@combine _ _ _ _ _ 0 _ (@rule _ _ _ _ _ 0 10 (by decide) (@Direct.sound 7 _ _ _ 10 _ 0x41d03 (by decide +kernel))) (@combine _ _ _ _ _ 10 _ (@rule _ _ _ _ _ 10 0 (by decide) (@Direct.sound 9 _ _ _ 0 _ 0x13a00 (by decide +kernel))) (@combine _ _ _ _ _ 11 _ (@rule _ _ _ _ _ 11 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x201f000800803e0010010008008e8013a005d03 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 14 _ _ _ 10 _ 0x10e9d00e83a0000840c10c2018840c3ef818f806 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 14 (by decide) (@Direct.sound 14 _ _ _ 14 _ 0xaa00aa00aa2a54a855502a15 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 14 (by decide) (@Direct.sound 16 _ _ _ 14 _ 0x8061006100c2013e7df1f3e54000550008a802a8a808a950fbe7cf95 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 14 (by decide) (@Direct.sound 20 _ _ _ 14 _ 0x48e3002548e1840088402a90c206a81f7c471801084025400c00c086100c861032a7c3ef9f011f00d5 (by decide +kernel))) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part77 : Invalid 13 5 0xa10000012080000020200001c01000000c40000014200000181000000000000100000000800000001000000048000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x40606e80606e9b03740dd3606e81ba6c0c060180603018030180c030180c0180dd1d0050c03 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x26c6c6c074030 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 13 (by decide) (@Direct.sound 13 _ _ _ 13 _ 0x8020021f0200040083e04001075f3af9d000c1 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 13 (by decide) (@Direct.sound 13 _ _ _ 13 _ 0x8020021f0200040083e04001075f3af9d000c1 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) (@Direct.sound 15 _ _ _ 13 _ 0x800be3e004002f8f8013ae800c043a1d004002001 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part78 : Invalid 13 6 0x830000012080000020200000c01000000c40000014200000181000010000000100000000800000001000000048000000240 10 0 :=
  (@Direct.sound 20 _ _ _ 10 _ 0x200f800400107cf804001074740ba3a01003e00100041f3e0100041d1d02e8e804f9f008013e7c02004e8e805d1d008d8001360005b0003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part79 : Invalid 13 5 0x810000012080000020200000c01000000c40000014200000181000000000000100000000800000001000000048000000240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) part78) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x80027c081f02010d803 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 10 (by decide) part77) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x206c6c0d80d8036841b1b360d8d86c06c00000061f7c0c00c0060033a06 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 13 (by decide) part76) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part80 : Invalid 12 5 0x2180000020600000c01000000c40000014200000181000000000000080000000800000005000000048000000240 0 0 :=
  (@Direct.sound 22 _ _ _ 0 _ 0x1366db006d8006366db006d800664e9d7401ba001b6006366cfbef8f9f3e000a187c036cc9d3ae803740036c00c6cd9f7df1f3e7c0014307c06d9900c00c00300300300300c00c00c00c00c03003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part81 : Invalid 12 5 0x2180000020200000c01000000c40000014200000181000000000000080000000800000001000000048000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) part80) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 21 _ _ _ 0 _ 0x4c8c8f80063219191f000c640c80000 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x81f010010011f75d0203e02075f3af9d000c11f75d02001 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x81f010010011f75d0203e02075f3af9d000c11f75d02001 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 21 _ _ _ 12 _ 0x1003efa17df0020000800fbe85f7c0080002003000c00200c00c0d81001001 (by decide +kernel))) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part82 : Invalid 12 4 0x2080000020200000c01000000c40000014200000181000000000000000000000800000001000000048000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 10 (by decide) part81) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 10 (by decide) (@Direct.sound 17 _ _ _ 10 _ 0x20200800200304010c8c8006081f0f8f8f819900c6464050c1 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x14a0650294080104a040080010060b6d8d9b0060800864db23a0c74180c03047df0664060050c1 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part79) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part83 : Invalid 11 3 0x20200000401000000c40000014200000181000000000000000000000000000001000000048000000240 9 14 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part82) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part84 : Invalid 13 6 0x8080000142000000a1000000409000000c40000014200000181000008000000040000001200000001000000008000000240 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x186102861021f030543081430810f818188610310c2060f81f7c000c060606060a0675d006020f81f7c000c060606061f00c3e01811a30060234600c8dd46e9d3a00600600df0306066db01 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part85 : Invalid 13 6 0x8010000142000000a1000000409000000c40000014200000181000008000000040000000200000001000000008000001240 12 0 :=
  (@Direct.sound 22 _ _ _ 12 _ 0x2037c7c7cf806003018303006f8f8f9f00c0060306060468c01808d180323751ba74e8018018037c0c18181d0303a06 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part86 : Invalid 13 6 0x10000062000000a1000000c09000000c40000014200000181000008000000040000000200000001000000008000001240 12 0 :=
  (@branch _ _ _ 12 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 12 (by decide) (@Direct.sound 9 _ _ _ 12 _ 0x10180603 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 12 (by decide) (@Direct.sound 8 _ _ _ 12 _ 0x205014 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 12 (by decide) (@Direct.sound 16 _ _ _ 12 _ 0x23a74006060c0c3a74006060c0c3a061d0309 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x474e800c0c181874e800c0c1818740c3a06 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 13 (by decide) (@Direct.sound 14 _ _ _ 13 _ 0x80300600600c00c018740c740d9 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 13 (by decide) (@Direct.sound 14 _ _ _ 13 _ 0x80300600600c00c018740c740d9 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x4018036c00c01b6 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x4018036c00c01b6 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) (@Direct.sound 11 _ _ _ 12 _ 0x4018036c00c01b6 (by decide +kernel))) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part87 : Invalid 12 6 0x62000000a1000000c09000000c40000014200000181000008000000040000000200000001000000008000000240 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part86) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part88 : Invalid 12 6 0x42000000a1000000409000000c40000014200000181000008000000040000000200000001000000008000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x8c832320 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 5 (by decide) (@Direct.sound 14 _ _ _ 5 _ 0x8eb6c832c819000401b020c (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 5 (by decide) (@Direct.sound 14 _ _ _ 5 _ 0x8eb6c832c81900040603604 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) part87) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 12 (by decide) part85) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part84) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part89 : Invalid 13 6 0x820000010010000023000000409000000c40000014200000181000014000000040000000200000001000000008000000a40 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x4eba3a74480c0303a740060306060a06b972e4718064718063a3a1d1d0060180060183035c060181d3a00301830305035c0e9d00180c18180180197 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part90 : Invalid 13 6 0x810000010010000023000000409000000c40000014200000181000004000000140000000200000001000000008000000a40 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x4eba3a74480c0303a740060306060a06b972e4718064718063a3a1d1d0060180060183035c060181d3a00301830305035c0e9d00180c18180180197 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part91 : Invalid 13 6 0x808000010010000023000000409000000c40000014200000181000004000000040000001200000001000000008000000a40 11 54 :=
  (@Direct.sound 21 _ _ _ 11 _ 0x14718064718063a3a1d1d006018006018303238c03238c031d1d0e8e80300c00300c1818018018018036400c00c00c01b2 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part92 : Invalid 12 6 0x10000023000000409000000c40000014200000181000004000000040000000200000001000000008000000a40 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 11 (by decide) (@Direct.sound 12 _ _ _ 11 _ 0x1018180c018180c00600603 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 11 (by decide) (@Direct.sound 11 _ _ _ 11 _ 0x20505028050502800c00c (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0x474e80180c18183a7400c060c0c01806 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0x474e80180c18183a7400c060c0c01806 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x85cb81ae0b97035c030180180c00c030180180c00c00c00c00c0180c0d7 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x85cb81ae0b97035c030180180c00c030180180c00c00c00c00c0180c0d7 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part91) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part90) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part89) (endRules (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part93 : Invalid 11 6 0x23000000409000000c40000014200000181000004000000040000000200000001000000008000000240 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 11 (by decide) part92) (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part94 : Invalid 11 5 0x21400000409000000c40000014200000181000000000000040000000200000005000000008000000240 0 0 :=
  (@Direct.sound 29 _ _ _ 0 _ 0x432c811c600c11c600c1d07415d06c832170db6047180304718030741d05741990323201d06c970db2032b8b9701d06035c028000c0300e0b8b800c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part95 : Invalid 11 5 0x21200000409000000c40000014200000181000000000000040000000200000001000000048000000240 0 0 :=
  (@Direct.sound 29 _ _ _ 0 _ 0x432c811c601411c60141d0740dd06c80c970db6047180504718050741d03741993201d06c80c97172e03a0c0ab836c80cae01800140500e0b8b80143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part96 : Invalid 11 5 0x21000000409000000c40000014200000181000000000000040000000200000001000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) part95) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) part94) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) part93) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x45ccae00600c12018b800c9 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 13 _ _ _ 0 _ 0x22e65700500a09018b80149 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part88) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part97 : Invalid 12 5 0x41000000a0400000409000000c40000014200000181000000000000080000000200000005000000008000000240 11 0 :=
  (@Direct.sound 26 _ _ _ 11 _ 0x14600400200200223002001007408001b001360008010000074080084a067c25033e7c19912819f0940cf9f06db2005046c6464c8c800a08064c8032643264c8001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part98 : Invalid 11 5 0x21400000409000000c40000014200000181000000000000040000000200000005000000008000000240 0 0 :=
  (@Direct.sound 29 _ _ _ 0 _ 0x432c811c600c11c600c1d07415d06c832170db6047180304718030741d05741990323201d06c970db2032b8b9701d06035c028000c0300e0b8b800c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part99 : Invalid 11 4 0x20600000409000000c40000014200000181000000000000000000000200000005000000048000000240 0 0 :=
  (@Direct.sound 23 _ _ _ 0 _ 0xba01bae9900319191d3aeba061d0364c80d964c80319118283a460a3a1f7cf9d0002861d036403a06032ed80db6cd8031b118283a460a3a1f7cf9d0002861d0332b80e8180c1d030180c2e5c0143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part100 : Invalid 11 4 0x20400000409000000c40000014200000181000000000000000000000200000005000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) part99) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part98) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part97) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part101 : Invalid 12 5 0x41000000a0200000409000000c40000014200000181000000000000080000000200000001000000048000000240 11 0 :=
  (@Direct.sound 26 _ _ _ 11 _ 0x48c0100088c01000800800803a020006c004d800200400003a02002000cc8006db2003041b646464c800608064c803264323264001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part102 : Invalid 11 5 0x21200000409000000c40000014200000181000000000000040000000200000001000000048000000240 0 0 :=
  (@Direct.sound 29 _ _ _ 0 _ 0x432c811c601411c60141d0740dd06c80c970db6047180504718050741d03741993201d06c80c97172e03a0c0ab836c80cae01800140500e0b8b80143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part103 : Invalid 11 4 0x20600000409000000c40000014200000181000000000000000000000200000005000000048000000240 0 0 :=
  (@Direct.sound 23 _ _ _ 0 _ 0xba01bae9900319191d3aeba061d0364c80d964c80319118283a460a3a1f7cf9d0002861d036403a06032ed80db6cd8031b118283a460a3a1f7cf9d0002861d0332b80e8180c1d030180c2e5c0143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part104 : Invalid 11 4 0x20200000409000000c40000014200000181000000000000000000000200000001000000048000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) part103) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part102) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part101) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part105 : Invalid 12 6 0x4200000080100000019000000c40000014200000181000008000000020000000200000001000000008000000640 10 38 :=
  (@Direct.sound 19 _ _ _ 10 _ 0x4e80a74035cd8480606b8060ab8e80a74035cd8380606b8060ab80180600c0303030180d700300c0180606060301ae (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part106 : Invalid 13 5 0x408000004100000180100000019000000c400000142000001810000000000000a0000001200000001000000008000000640 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x12e018374060dd03033601833a060c066c1ba0dd3601801806031d00c7406060181818180ce8e8028674e80286060286366c0140a140c31b36006060c0d7 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part107 : Invalid 12 5 0x4100000080100000019000000c400000142000001810000000000000a0000000200000001000000008000000640 10 38 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x40065c740301ae060180c00ce8e802860300d7 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x87df065c740502ae060180c00ce8e802860300d7 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 12 (by decide) part106) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x274053a01b26c2403030060a (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part108 : Invalid 13 5 0x410000004080000180100000019000000c40000014200000181000000000000120000000a00000001000000008000000640 12 0 :=
  (@Direct.sound 20 _ _ _ 12 _ 0x12e018374060dd03033601833a060c066c1ba0dd3601801806031d00c7406060181818180ce8e8028674e80286060286366c0140a140c31b36006060c0d7 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part109 : Invalid 12 5 0x4080000080100000019000000c40000014200000181000000000000020000000a00000001000000008000000640 10 38 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x40065c740301ae060180c00ce8e802860300d7 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 12 (by decide) (@Direct.sound 13 _ _ _ 12 _ 0x87df065c740502ae060180c00ce8e802860300d7 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part108) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) (@Direct.sound 15 _ _ _ 11 _ 0x274053a01b26c1c03030060a (by decide +kernel))) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part110 : Invalid 12 5 0x4040000080100000019000000c40000014200000181000000000000020000000200000009000000008000000640 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0x552a1f7c183ef8300d506a8e80a051d0140a05540300c018060606030180c03018019d1d0050c060180c03018019d1d0050c060180d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part111 : Invalid 12 5 0x4020000080100000019000000c40000014200000181000000000000020000000200000001000000088000000640 11 0 :=
  (@Direct.sound 20 _ _ _ 11 _ 0xaa5400600180d506a8e806031d00c0603540300c018060606030180c03018019d1d0050c060180c03018019d1d0050c060180d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part112 : Invalid 11 5 0x100000019000000c40000014200000181000000000000020000000200000001000000008000000640 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x20180c0180c0c14018302801c1c30143 (by decide +kernel))) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x10140c0281806060183018060c3 (by decide +kernel))) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 11 _ _ _ 10 _ 0x10e090907038380c06 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) part111) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) part110) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part109) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part107) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 10 (by decide) part105) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part113 : Invalid 10 5 0x19000000c40000014200000181000000000000020000000200000001000000008000000240 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 5 (by decide) (@Direct.sound 23 _ _ _ 5 _ 0x203018b838035ca80c062e0e00d72a00301400c0500c029502950580c5 (by decide +kernel))) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 10 (by decide) part112) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part114 : Invalid 10 4 0x9000000c40000014200000181000000000000000000000200000001000000008000000240 9 6 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part113) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part104) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part100) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 10 (by decide) part96) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part115 : Invalid 13 6 0x8200000141000000a0800000405000000c40000014200000181000010000000080000000400000003000000008000000240 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x2848406101008f808287c0404005090809f3f0be017df011f010f8282800207c040400040010020040008002004f9f85f0080200100281f05050000501 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part116 : Invalid 12 5 0x41000000a0800000405000000c40000014200000181000000000000080000000400000003000000008000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0xb66ccb66cc815902b232050280140a0 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x264c86432005 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x4c99005 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0xb201805 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x5b6cc993264140a0cb205 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part115) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part117 : Invalid 11 5 0x21800000405000000c40000014200000181000000000000040000000400000003000000008000000240 0 0 :=
  (@Direct.sound 19 _ _ _ 0 _ 0x43e6593a3a141f32c9d1d0a02e3a3a140ab8b85cb971d3a0038a055c0282e1d1d0a055c5c2e5cb8e9d001c502ae014170c8c8320c970501400070038005 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part118 : Invalid 11 4 0x20800000405000000c40000014200000181000000000000000000000400000003000000008000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 0 (by decide) (@Direct.sound 21 _ _ _ 0 _ 0x40ca3053b1829d8c15d8c15d036432019775964b80c0301800a5c01595c0143 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part117) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 20 _ _ _ 0 _ 0x8238c033a2346033a238c0374468c06e80cb803001970065c00c5c0c3 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part116) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part119 : Invalid 13 5 0x8100000140800000a0200000405000000c40000014200000181000000000000100000000800000003000000048000000240 12 0 :=
  (@Direct.sound 24 _ _ _ 12 _ 0x308090c2020861004861013ef808f8024605181004202086100442021f7c047c010060187404005d01000043ef8080080040027404d8d86db0050305b0001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part120 : Invalid 12 4 0x40800000a0200000405000000c40000014200000181000000000000000000000800000003000000048000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x10c86590032006464001400a003 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 20 _ _ _ 0 _ 0xbee8e806e9d740374e9f7c1b2030061901b20d80600cd8d80600c6cc8300c0c0143 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x43ef836590180143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part119) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part121 : Invalid 11 3 0x20200000405000000c40000014200000181000000000000000000000000000003000000048000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) (@Direct.sound 21 _ _ _ 0 _ 0x40ca3053b1829d8c15d8c15d036432019775964b80c0301800a5c01595c0143 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part120) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part122 : Invalid 10 3 0x5000000c40000014200000181000000000000000000000000000003000000008000000240 9 2 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) (@Direct.sound 18 _ _ _ 0 _ 0x42e2e2e6c141ae5c0b80181812540baa00c0c090048060c30aaea8048a809245 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 10 (by decide) part121) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part118) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part123 : Invalid 13 6 0x8200000141000000a0800000403000000c40000014200000181000010000000080000000400000001000000028000000240 12 0 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x28484061010f808081800a121013e7e17c02fbe023e021f01010f818180040010020040008002004f9f85f0080200100081f0101000181f03030000301 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part124 : Invalid 12 5 0x41000000a0800000403000000c40000014200000181000000000000080000000400000001000000028000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0xb66ccb66cc80d901b2320301800c060 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x264c86432003 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x16401803 (by decide +kernel))) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 8 _ _ _ 0 _ 0x4c99003 (by decide +kernel))) (@combine _ _ _ _ _ 9 _ (@rule _ _ _ _ _ 9 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x5b6cc9932640c060cb203 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 12 (by decide) part123) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part125 : Invalid 11 5 0x21800000403000000c40000014200000181000000000000040000000400000001000000028000000240 0 0 :=
  (@Direct.sound 19 _ _ _ 0 _ 0x43e6593a3a0c1f32c9d1d0602e3a3a0c06b8b85cb971d3a00386035c0182e1d1d06035c5c2e5cb8e9d001c301ae00c170c8c8320c970300c00070038003 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part126 : Invalid 11 4 0x20800000403000000c40000014200000181000000000000000000000400000001000000028000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x40c9d036432029775964b814050285cb8050143 (by decide +kernel))) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) part125) (@combine _ _ _ _ _ 8 _ (@rule _ _ _ _ _ 8 0 (by decide) (@Direct.sound 11 _ _ _ 0 _ 0x2032e0300143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 11 (by decide) part124) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part127 : Invalid 13 5 0x8100000140800000a0400000403000000c40000014200000181000000000000100000000800000005000000028000000240 12 0 :=
  (@Direct.sound 24 _ _ _ 12 _ 0x610121840410c20090c2027df011f00404202086100442021f7c047c0123028c08460d1830e80800ba02000087df010010008004e809b1b00305b0001 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part128 : Invalid 12 4 0x40800000a0400000403000000c40000014200000181000000000000000000000800000005000000028000000240 11 0 :=
  (@branch _ _ _ 11 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x432196400c8019190003 (by decide +kernel))) (@combine _ _ _ _ _ 6 _ (@rule _ _ _ _ _ 6 0 (by decide) (@Direct.sound 20 _ _ _ 0 _ 0xbee8e81ba75d0374e81b20c061901b20d8180cd8d8180c6cc8300c0c0143 (by decide +kernel))) (@combine _ _ _ _ _ 7 _ (@rule _ _ _ _ _ 7 0 (by decide) (@Direct.sound 12 _ _ _ 0 _ 0x43e0d9640319190143 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 12 (by decide) part127) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part129 : Invalid 11 3 0x20400000403000000c40000014200000181000000000000000000000000000005000000028000000240 10 0 :=
  (@branch _ _ _ 10 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) (@Direct.sound 17 _ _ _ 0 _ 0x40c9d036432029775964b814050285cb8050143 (by decide +kernel))) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 11 (by decide) part128) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part130 : Invalid 10 3 0x7000000c40000014200000181000000000000000000000000000003000000028000000240 0 0 :=
  (@Direct.sound 26 _ _ _ 0 _ 0x406d81b636d806d80c067c18306d8303060db1b6c0db036c06d81818306d80c067c1830606060601818180c0c5406a818181aa0ca819506540c0c0c54d81430303018030301806a818183060601818306060181aa030303018180c0606030300a18052a05007143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part131 : Invalid 10 3 0x3000000c40000014200000181000000000000000000000000000001000000028000000240 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 0 (by decide) part130) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) (@Direct.sound 18 _ _ _ 0 _ 0x10b8b8b9b0306b9702e00603024a817540180c0900480242430aaea8048a809243 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 10 (by decide) part129) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 10 (by decide) part126) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part132 : Invalid 10 3 0x1000000c40000014200000181000000000000000000000000000001000000008000000240 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 9 (by decide) part131) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 9 (by decide) part122) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 9 (by decide) part114) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) part83) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) part75) (@combine _ _ _ _ _ 35 _ (@rule _ _ _ _ _ 35 9 (by decide) part67) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part133 : Invalid 12 6 0x2200000021000000c01000000c40000014200000181000008000000040000000001000001000000008000000248 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x10155553606a80355500199003323232c990060060060018060180060180300600c03019b36db6060c65901b206180618060140d50030c0305006a86c0c014155000c0600d5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part134 : Invalid 11 5 0x21000000401000000c40000014200000181000000000000040000000001000001000000008000000248 9 22 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 5 _ (@rule _ _ _ _ _ 5 10 (by decide) (@Direct.sound 13 _ _ _ 10 _ 0x13203640a5c00a4ae003245c5c00628b8b80143 (by decide +kernel))) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0x4a83a3a5401aa0301aa06a8065400d5150065400180c01aa3a0600db030e819b030050d919014300d5 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0x12a0e8e9500aa8036db06a80354052a00aa8a8052a0d8180282aa3a0600db030e819b030050d919014300d5 (by decide +kernel))) (@combine _ _ _ _ _ 37 _ (@rule _ _ _ _ _ 37 11 (by decide) part133) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part135 : Invalid 10 5 0x11000000c40000014200000181000000000000020000000001000001000000008000000248 9 6 :=
  (@Direct.sound 24 _ _ _ 9 _ 0x13203640a5c00a5ae0032c5c5c00628b8b801430028142e2e00314b970050c006030b8b801432e5c014300c062e1200d72a03018b848035ca800c050030140300a540a540e03147 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part136 : Invalid 10 4 0x5000000c40000014200000181000000000000000000000001000003000000008000000248 9 2 :=
  (@Direct.sound 19 _ _ _ 9 _ 0x419640a050282801970065c00c5c0c300e007000a00a5c01595c014306db005030050c050c0280140060052e00acae00a18aaea8038a8071c5 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part137 : Invalid 10 4 0x3000000c40000014200000181000000000000000000000001000001000000028000000248 9 0 :=
  (@Direct.sound 20 _ _ _ 9 _ 0x832c80c0603030028601c00e000cb9700a028600332320286028600c5cb8050143155d50071500e386052a05007143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part138 : Invalid 10 4 0x1000000c40000014200000181000000000000000000000001000001000000008000000248 9 0 :=
  (@branch _ _ _ 9 _ (by decide) (@combine _ _ _ _ _ 1 _ (@rule _ _ _ _ _ 1 9 (by decide) part137) (@combine _ _ _ _ _ 2 _ (@rule _ _ _ _ _ 2 9 (by decide) part136) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 9 (by decide) part135) (@combine _ _ _ _ _ 33 _ (@rule _ _ _ _ _ 33 9 (by decide) (@Direct.sound 18 _ _ _ 9 _ 0x4b83a3a5c01ae0301ae06b8065c00d7170065c00180c018740c01b6061d03360600a1b23202860195 (by decide +kernel))) (@combine _ _ _ _ _ 34 _ (@rule _ _ _ _ _ 34 9 (by decide) (@Direct.sound 18 _ _ _ 9 _ 0x12e0e8e9700ab8036db06b8035c052e00ab8b8052e0d81802828740c01b6061d03360600a1b23202860195 (by decide +kernel))) (@combine _ _ _ _ _ 36 _ (@rule _ _ _ _ _ 36 9 (by decide) part134) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part139 : Invalid 9 5 0xc40000014200000181000000000000000100000001000001000000008000000058 1 0 :=
  (@Direct.sound 23 _ _ _ 1 _ 0x10306a80c1aa06019306a8354060c019306a835498180c01803018a800a1803018a800a1818180600c06060301aa2a00a1aa2a00a180a18993005028503264c02805143264c02805143 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part140 : Invalid 9 4 0xc40000014200000181000000000000000000000001000001000000008000000048 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 4 _ (@rule _ _ _ _ _ 4 1 (by decide) part139) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part138) (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem part141 : Invalid 9 3 0xc40000014200000181000000000000000000000000000001000000008000000040 0 0 :=
  (@branch _ _ _ 0 _ (by decide) (@combine _ _ _ _ _ 3 _ (@rule _ _ _ _ _ 3 0 (by decide) part140) (@combine _ _ _ _ _ 32 _ (@rule _ _ _ _ _ 32 9 (by decide) part132) (endRules (by decide +kernel)))))
theorem ready : Invalid 9 3 0xc40000014200000181000000000000000000000000000001000000008000000040 0 0 := part141
end DomZero.D0

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1.H3 := by
  intro n G inst deg D six dom bar tri
  obtain ⟨a,b,c,ab,bc,ca⟩ := tri
  exact DomZero.start0 DomZero.D0.ready G deg D six dom bar a b c
      (fun h => bar a h _ _ ab bc ca) (fun h => bar b h _ _ bc ca ab)
      (fun h => bar c h _ _ ca ab bc) ab bc ca
