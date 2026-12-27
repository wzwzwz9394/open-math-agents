import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1

/-! A verifier for the six dominating vertices with a single root in the triangle argument.
The nonedge tests use simple paths, as in @longvvy's MarkedExtension1.
Here the verifier also tests two-edge extensions to an unused vertex.
The proof uses a bit stream for vertex choices and for prefixes of
length-16 cycle tests. Bits 1024 and 1025 of the graph word record,
respectively, that neither exterior triangle vertex or only the first
has an extra root neighbour. If neither bit is set, both have one.

The verifier is proved sound before the certificates. An invalid search
state is impossible in any avoiding graph, regardless of the graph's
order. The cap of 32 applies to a partial embedding only. To pass the
verifier every generated branch must close before that cap.

The bounded domination question and the ring-list lemma used below are
due to @wchen-ai, in the reduction at PR #140236.
-/

namespace DomOne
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
end DomOne

/- Valid partial embeddings and their extensions. -/
namespace DomOne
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
  eight : 8 ≤ n
  hi : n ≤ 32
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  deg : ∀ x, 3 ≤ G.degree x
  cover : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i)
  pos : ∀ i < 32, ∀ j, Hit g i j → i < n ∧ j < n ∧
    (i < 6 → i < u) ∧ (j < 6 → j < u) ∧ G.Adj (f i) (f j)
  avoid : ¬ Goal G
  high : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3
  bare : g.testBit 1024 = true → ∀ i < 6, ∀ j < 6, i ≠ j →
    ∀ b c, G.Adj (f i) b → G.Adj b c → G.Adj c (f i) → ¬ G.Adj b (f j)
  one : g.testBit 1025 = true → 1 ≤ u ∧ ∀ i < 6, 0 < i → ¬ G.Adj (f 7) (f i)

def Dead (n u g : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → False

theorem en (u x : ℕ) : u ≤ enable u x ∧ (x < 6 → x < enable u x) := by
  unfold enable; split <;> omega

theorem State.more (s : State G f n u g) (x : ℕ) :
    State G f n (enable u x) g := by
  refine {s with pos := ?_,one := fun h => ⟨(s.one h).1.trans (en _ _).1,(s.one h).2⟩}
  intro i hi j h
  obtain ⟨a,b,c,d,e⟩ := s.pos _ hi _ h
  exact ⟨a,b,fun r => (c r).trans_le (en _ _).1,fun r => (d r).trans_le (en _ _).1,e⟩

theorem State.add (s : State G f n u g) {i j : ℕ} (a : i < n) (b : j < n)
    (c : i < 6 → i < u) (d : j < 6 → j < u) (e : G.Adj (f i) (f j)) :
    State G f n u (put g i j) := by
  have flags : ∀ r, 1024 ≤ r → (put g i j).testBit r = true → g.testBit r = true := by
    intro r hr
    simp only [put,Nat.testBit_or,Bool.or_eq_true,single]
    have := s.hi
    rintro ((h|h)|h)
    · exact h
    · omega
    · omega
  refine {s with pos := ?_,bare := fun h => s.bare (flags _ (by decide) h),one := fun h => s.one (flags _ (by decide) h)}
  intro x hx y h
  rw [placed (a.trans_le s.hi) (b.trans_le s.hi)] at h
  rcases h with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact s.pos _ hx _ h
  · exact ⟨a,b,c,d,e⟩
  · exact ⟨b,a,d,c,e.symm⟩

theorem State.grow (s : State G f n u g) {v : V} (fresh : ∀ j < n, f j ≠ v)
    (room : n < 32) : State G (Function.update f n v) (n+1) u g := by
  have lo := s.lo
  have hn := s.eight
  refine ⟨by omega,by omega,by omega,?_,s.deg,?_,?_,s.avoid,s.high,?_,?_⟩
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
  · intro h i hi j hj e
    rw [Function.update_of_ne (by omega : i ≠ n),Function.update_of_ne (by omega : j ≠ n)]
    exact s.bare h _ hi _ hj e
  · intro h
    refine ⟨(s.one h).1,?_⟩
    intro i hi t
    rw [Function.update_of_ne (by omega : i ≠ n),Function.update_of_ne (by omega : 7 ≠ n)]
    exact (s.one h).2 _ hi t

theorem State.rename (s : State G f n u g) {i j : ℕ} (a : i < 6) (b : j < 6)
    (c : u ≤ i) (d : u ≤ j) :
    State G (f ∘ Equiv.swap i j) n u g := by
  let σ := Equiv.swap i j
  have lo := s.lo
  have bound (x m : ℕ) (hm : 6 ≤ m) (hx : x < m) : σ x < m := by
    simp only [σ,Equiv.swap_apply_def]; split_ifs <;> omega
  have one : g.testBit 1025 = true → 1 ≤ u ∧ ∀ k < 6, 0 < k → ¬ G.Adj (f (σ 7)) (f (σ k)) := by
    intro h
    have hu := (s.one h).1
    refine ⟨hu,?_⟩
    intro k hk ka
    have q : σ 7 = 7 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    rw [q]
    exact (s.one h).2 (σ k) (bound _ _ le_rfl hk) (by
      simp only [σ,Equiv.swap_apply_def]; split_ifs <;> omega)
  refine ⟨lo,s.eight,s.hi,?_,s.deg,?_,?_,s.avoid,s.high,
    fun h r hr t ht e => s.bare h (σ r) (bound _ _ le_rfl hr) (σ t) (bound _ _ le_rfl ht)
      (fun z => e (σ.injective z)),one⟩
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

end DomOne

/- The path search can only exclude impossible extensions. -/
namespace DomOne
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

end DomOne

/- Coverage of possible next vertices by the mask of branches. -/
namespace DomOne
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

end DomOne

/- Simultaneous propagation of all possible last three steps. -/
namespace DomOne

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

end DomOne

/- The last three steps of the search can be checked in parallel. -/
namespace DomOne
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
    (len : d = 1 ∨ d = 5 ∨ d = 13) (hit : (reach g seen m).testBit k = true) : False := by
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

end DomOne

/- A shorter traversal using parallel final steps. -/
namespace DomOne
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

def quick (g x : ℕ) :=
  Nat.lor (reach g (bit x) (row g x)) (run g 32 4 (bit x) (row g x))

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
    (hd : d+a=5 ∨ d+a=13)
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

theorem State.no_quick (s : State G f n u g) (hx : x < n)
    (edge : Close G f n x k) : (quick g x).testBit k = false := by
  apply Bool.eq_false_iff.mpr
  have p : Path G f n x 1 (bit x) [f x] :=
    ⟨rfl,by simp,by simp,rfl,by
      intro v hv; exact ⟨x,hx,(List.mem_singleton.mp hv).symm,(single _ _).mpr rfl⟩⟩
  have ne : Next G f n (bit x) (row g x) [f x] := by
    intro j h
    obtain ⟨_,jn,_,_,e⟩ := s.pos _ (hx.trans_le s.hi) _ h
    have ne : x ≠ j := fun eq => e.ne (congrArg f eq)
    exact ⟨jn,Bool.eq_false_iff.mpr (mt (single _ _).mp ne),List.isChain_pair.mpr e.symm⟩
  intro hit
  change ((reach g (bit x) (row g x)) ||| (run g 32 4 (bit x) (row g x))).testBit k = true at hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  exact hit.elim (s.reached edge p ne (Or.inl rfl)) (s.run_sound edge 32 4 p ne (Or.inl rfl))

def veto (g x : ℕ) :=
  if g.testBit 1024 then
    let m := row g x
    let r := m &&& 63
    let p := spread g m
    if x < 6 then p &&& (63 ||| spread g (cut 63 (bit x))) else
    if r = 0 then 0 else
    cut (if spread g r &&& m = 0 then p &&& 63 else 63) r
  else if g.testBit 1025 then
    if x = 7 then 62 else if x < 6 ∧ 0 < x then 128 else 0
  else 0

def forbid (g x : ℕ) := quick g x ||| veto g x

lemma someBit {z : ℕ} (h : z ≠ 0) : ∃ k, z.testBit k = true := by
  by_contra! bad
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp [bad]

theorem State.no_veto (s : State G f n u g) (hx : x < n)
    (edge : Close G f n x k) (hit : (veto g x).testBit k = true) : False := by
  let m := row g x
  let r := m &&& 63
  have sm : ∀ j, m.testBit j = true → j < 32 := fun j h => ((testrow _ _ _).mp h).1
  have sr : ∀ j, r.testBit j = true → j < 32 := by
    intro j h
    simp only [r,Nat.testBit_and,Bool.and_eq_true,rootbit] at h
    omega
  have eh : ∀ j, m.testBit j = true → G.Adj (f x) (f j) :=
    fun j h => (s.pos x (hx.trans_le s.hi) j h).2.2.2.2
  unfold veto at hit
  split at hit
  · rename_i flag
    simp only at hit
    split at hit
    · rename_i xr
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_or,Bool.or_eq_true,rootbit] at hit
      obtain ⟨kn,j,hj,a⟩ := spread_hit sm hit.1
      rw [Close,if_pos kn] at edge
      have adj := (s.pos k kn j a).2.2.2.2
      rcases hit.2 with kr|t
      · exact s.bare flag x xr k kr (fun e => edge.ne (congrArg f e)) _ _ (eh _ hj) adj.symm edge.symm adj.symm
      have little : ∀ j, (cut 63 (bit x)).testBit j = true → j < 32 := by
        intro i b
        have := (rootbit _).mp ((testcut _ _ _).mp b).1
        omega
      obtain ⟨_,i,hi,b⟩ := spread_hit little t
      obtain ⟨ir,nx⟩ := (testcut _ _ _).mp hi
      have ne : x ≠ i := fun e => by rw [(single x i).mpr e] at nx;contradiction
      exact s.bare flag x xr i ((rootbit _).mp ir) ne _ _ edge adj (eh _ hj).symm
        (s.pos k kn i b).2.2.2.2
    split at hit
    · simp at hit
    rename_i nz
    obtain ⟨t,off⟩ := (testcut _ _ _).mp hit
    have no : ∀ j, r.testBit j = true → k ≠ j := by
      intro j h e
      subst j
      rw [h] at off
      contradiction
    split at t
    · rw [Nat.testBit_and,Bool.and_eq_true,rootbit] at t
      obtain ⟨kn,j,hj,a⟩ := spread_hit sm t.1
      rw [Close,if_pos kn] at edge
      have adj := (s.pos k kn j a).2.2.2.2
      obtain ⟨i,hi⟩ := someBit nz
      have ne := no i hi
      rw [Nat.testBit_and,Bool.and_eq_true,rootbit] at hi
      exact s.bare flag k t.2 i hi.2 ne _ _ edge.symm (eh _ hj) adj.symm (eh _ hi.1)
    · rename_i e
      have kr := (rootbit _).mp t
      rw [Close,if_pos (by omega)] at edge
      obtain ⟨j,hj⟩ := someBit e
      rw [Nat.testBit_and,Bool.and_eq_true] at hj
      obtain ⟨jn,i,hi,a⟩ := spread_hit sr hj.1
      have ne := no i hi
      unfold r at hi
      rw [Nat.testBit_and,Bool.and_eq_true,rootbit] at hi
      exact s.bare flag i hi.2 k kr ne.symm _ _ (eh _ hi.1).symm (eh _ hj.2)
        (s.pos j jn _ a).2.2.2.2 edge
  split at hit
  · rename_i flag
    split at hit
    · rename_i h
      subst x
      have low : 0 < k ∧ k < 6 := by
        have t : 62 = cut 63 (bit 0) := by decide
        rw [t,testcut,rootbit] at hit
        by_cases e : k = 0
        · subst k; simp [bit] at hit
        · omega
      rw [Close,if_pos (by omega)] at edge
      exact (s.one flag).2 k low.2 low.1 edge
    split at hit
    · rename_i r
      have h : k = 7 := ((single _ _).mp (show (bit 7).testBit k = true from hit)).symm
      subst k
      rw [Close,if_pos (by decide)] at edge
      exact (s.one flag).2 x r.1 r.2 edge.symm
    · simp at hit
  · simp at hit

theorem State.no_forbid (s : State G f n u g) (hx : x < n)
    (edge : Close G f n x k) : (forbid g x).testBit k = false := by
  rw [forbid,Nat.testBit_or,s.no_quick hx edge,Bool.eq_false_iff.mpr (s.no_veto hx edge)]
  rfl

end DomOne

/- Keeping earlier exclusions when a new vertex is queried immediately. -/
namespace DomOne
open SimpleGraph Finset

def Alias (u i j : ℕ) := i = j ∨ u ≤ i ∧ i < 6 ∧ u ≤ j ∧ j < 6

def Via {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n x j : ℕ) :=
  ∃ v, (∀ i < n, f i ≠ v) ∧ G.Adj (f x) v ∧ G.Adj v (f j)

def Missing {V : Type} (G : SimpleGraph V) (f : ℕ → V) (n u x b : ℕ) :=
  ∀ i < n, ∀ j < n, Alias u i j →
    (b.testBit i = true → ¬ G.Adj (f x) (f j)) ∧
    (b.testBit (i+32) = true → ¬ Via G f n x j)

def Invalid (n u g x b : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → Missing G f n u x b → False

def Rule (n u g x b k : ℕ) :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (f : ℕ → V),
    State G f n u g → x < n → (x < 6 → x < u) → Missing G f n u x b →
    label k < n → Close G f n x k → False

def Rules (n u g x b m : ℕ) := ∀ k, m.testBit k = true → Rule n u g x b k

def keep (n x y b : ℕ) :=
  if y = n then (b >>> 32) &&& 63 else if x = y then b &&& (bit n - 1) else 0

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x b k m y : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
lemma via_swap {i j t : ℕ} (a : i < n) (c : j < n) :
    Via G (f ∘ Equiv.swap i j) n x t ↔
      Via G f n (Equiv.swap i j x) (Equiv.swap i j t) := by
  have lt (z : ℕ) (h : z < n) : Equiv.swap i j z < n := by
    simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  constructor
  · rintro ⟨v,l,p,q⟩
    refine ⟨v,?_,p,q⟩
    intro z h
    simpa using l _ (lt _ h)
  · rintro ⟨v,l,p,q⟩
    exact ⟨v,fun _ h => l _ (lt _ h),p,q⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.rename (h : Missing G f n u x b) {i j : ℕ}
    (lo : 6 ≤ n) (a : i < 6) (c : j < 6) (d : u ≤ i) (e : u ≤ j)
    (active : x < 6 → x < u) : Missing G (f ∘ Equiv.swap i j) n u x b := by
  intro z zn w wn al
  have fix : Equiv.swap i j x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [via_swap (a.trans_le lo) (c.trans_le lo)]
  simp only [Function.comp_apply,fix]
  refine h z zn _ ?_ ?_
  · simp only [Equiv.swap_apply_def];split_ifs <;> omega
  · unfold Alias at *
    simp only [Equiv.swap_apply_def];split_ifs <;> omega

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.extend (h : Missing G f n u x b) (lo : 6 ≤ n) (hi : n ≤ 32) (xn : x < n)
    {v : ℕ} (uv : u ≤ v) {p : ℕ} {q : ℕ → V}
    (eq : ∀ i < n, q i = f i)
    (fresh : y = n → (∀ i < n, f i ≠ q n) ∧ G.Adj (f x) (q n)) :
    Missing G q p v y (keep n x y b) := by
  intro i _ j _ al
  unfold keep
  split
  · rename_i ey
    subst y
    constructor
    · intro t e
      rw [Nat.testBit_and,Bool.and_eq_true,rootbit,Nat.testBit_shiftRight,Nat.add_comm 32 i] at t
      unfold Alias at al
      have jn : j < n := by omega
      apply (h i (by omega) j jn (by unfold Alias; omega)).2 t.1
      exact ⟨q n,(fresh rfl).1,(fresh rfl).2,by rwa [eq _ jn] at e⟩
    · intro t
      rw [Nat.testBit_and,Bool.and_eq_true,rootbit] at t
      omega
  split
  · rename_i hxy
    subst y
    constructor
    · intro t
      rw [Nat.testBit_and,Bool.and_eq_true,below] at t
      unfold Alias at al
      have jn : j < n := by omega
      rw [eq _ xn,eq _ jn]
      exact (h i t.2 j jn (by unfold Alias; omega)).1 t.1
    · intro t
      rw [Nat.testBit_and,Bool.and_eq_true,below] at t
      omega
  · simp

omit [Fintype V] [DecidableRel G.Adj] in
lemma Missing.enable (h : Missing G f n u x b) (lo : u ≤ k) : Missing G f n k x b :=
  fun i hi j hj a => h _ hi _ hj (by unfold Alias at *;omega)

lemma rule (room : y < order n k ∧ order n k ≤ 32)
    (child : Invalid (order n k) (enable u (label k)) (add n g x k) y (keep n x y b)) :
    Rule n u g x b k := by
  intro V _ G _ f s xn active miss kn e
  have lo := s.lo
  by_cases old : k < 32
  · simp only [order,label,add,Close,if_pos old] at child kn e room
    exact child G f ((s.more k).add xn kn (fun h => (active h).trans_le (en _ _).1)
      (en _ _).2 e) (miss.extend lo s.hi xn (en _ _).1 (fun _ _ => rfl) (fun t => (room.1.ne t).elim))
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
    (miss.extend lo s.hi xn (en _ _).1 (fun _ h => Function.update_of_ne h.ne _ _)
      (fun _ => by rw [Function.update_self];exact ⟨fresh,ed⟩))

lemma combine (first : Rule n u g x b k)
    (rest : Rules n u g x (b ||| bit k) (cut m (bit k))) : Rules n u g x b m := by
  intro j t V _ G _ f s xn xa miss jn e
  by_cases eq : k = j
  · subst j; exact first G f s xn xa miss jn e
  have lo := s.lo
  apply rest j ((testcut _ _ _).mpr ⟨t,Bool.eq_false_iff.mpr (mt (single _ _).mp eq)⟩)
    G f s xn xa _ jn e
  intro a an z zn al
  constructor
  · intro h edge
    rw [Nat.testBit_or,Bool.or_eq_true,single] at h
    rcases h with h|rfl
    · exact (miss a an z zn al).1 h edge
    have lt := an.trans_le s.hi
    rcases al with same|⟨uk,kr,uz,zr⟩
    · subst z
      exact first G f s xn xa miss (by rwa [label,if_pos lt]) (by rwa [Close,if_pos lt])
    let p := s.rename kr zr uk uz
    have fix : Equiv.swap k z x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    apply first G _ p xn xa (miss.rename lo kr zr uk uz xa) (by rwa [label,if_pos lt])
    simpa [Close,lt,fix] using edge
  · intro h edge
    rw [Nat.testBit_or,Bool.or_eq_true,single] at h
    rcases h with h|h
    · exact (miss a an z zn al).2 h edge
    subst k
    have lt : ¬ a+32 < 32 := by omega
    rcases al with same|⟨uk,kr,uz,zr⟩
    · subst z
      apply first G f s xn xa miss (by rwa [label,if_neg lt,Nat.add_sub_cancel])
      rwa [Close,if_neg lt,Nat.add_sub_cancel]
    let p := s.rename kr zr uk uz
    have fix : Equiv.swap a z x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    apply first G _ p xn xa (miss.rename lo kr zr uk uz xa) (by rwa [label,if_neg lt,Nat.add_sub_cancel])
    rw [Close,if_neg lt,Nat.add_sub_cancel]
    change Via G (f ∘ Equiv.swap a z) n x a
    rw [via_swap an zn,fix,Equiv.swap_apply_left]
    exact edge

end DomOne

/- Eligible choices for the search with ordered branches. -/
namespace DomOne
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
    exact (miss i le i le (Or.inl rfl)).1 h.1 e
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
  exact empty G f s (by intro i _ j _ _; simp)

end DomOne

/- A known edge with four known neighbours at each endpoint. -/
namespace DomOne
open SimpleGraph Finset

def peel (m : ℕ) :=
  if m &&& bit (pick m) = 0 then 0 else cut m (bit (pick m))

lemma peel_hit {i m : ℕ} (h : (peel m).testBit i = true) :
    m.testBit i = true ∧ m.testBit (pick m) = true ∧ pick m ≠ i := by
  unfold peel at h
  split at h
  · simp at h
  rename_i ne
  obtain ⟨j,t⟩ := someBit ne
  rw [Nat.testBit_and,Bool.and_eq_true,single] at t
  obtain ⟨hit,off⟩ := (testcut _ _ _).mp h
  exact ⟨hit,t.2.symm ▸ t.1,fun k => by rw [(single _ _).mpr k] at off;contradiction⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x z : ℕ}

def four (p : ℕ) := peel (peel (peel p)) ≠ 0

theorem State.degree_four (s : State G f n u g) (hx : x < 32) (ok : four (row g x)) :
    4 ≤ G.degree (f x) := by
  classical
  let m := row g x
  let a := pick m
  let b := pick (peel m)
  let c := pick (peel (peel m))
  obtain ⟨d,t⟩ := someBit ok
  obtain ⟨d₁,c₁,cd⟩ := peel_hit t
  obtain ⟨d₂,b₁,bd⟩ := peel_hit d₁
  obtain ⟨c₂,_,bc⟩ := peel_hit c₁
  obtain ⟨hd,ha,ad⟩ := peel_hit d₂
  obtain ⟨hc,_,ac⟩ := peel_hit c₂
  obtain ⟨hb,_,ab⟩ := peel_hit b₁
  have inj : ∀ i j, m.testBit i = true → m.testBit j = true → i ≠ j → f i ≠ f j :=
    fun i j ei ej ne e => ne (s.inj i (s.pos _ hx _ ei).2.1 j (s.pos _ hx _ ej).2.1 e)
  have inN : ∀ i, m.testBit i = true → f i ∈ G.neighborFinset (f x) :=
    fun i e => (G.mem_neighborFinset _ _).mpr (s.pos x hx i e).2.2.2.2
  rw [← G.card_neighborFinset_eq_degree]
  exact three_lt_card_iff.mpr ⟨f a,f b,f c,f d,inN _ ha,inN _ hb,inN _ hc,inN _ hd,
    inj _ _ ha hb ab,inj _ _ ha hc ac,inj _ _ ha hd ad,inj _ _ hb hc bc,
    inj _ _ hb hd bd,inj _ _ hc hd cd⟩

def alarm (g x z : ℕ) :=
  x < 32 ∧ (row g x &&& bit z) ≠ 0 ∧ four (row g x) ∧ four (row g z)

instance (g x z : ℕ) : Decidable (alarm g x z) := by unfold alarm four; infer_instance

theorem high_invalid {b y : ℕ} (h : alarm g x z) : Invalid n u g y b := by
  intro V _ G _ f s _
  obtain ⟨hx,e,a,b⟩ := h
  obtain ⟨j,t⟩ := someBit e
  rw [Nat.testBit_and,Bool.and_eq_true,single] at t
  obtain ⟨t,rfl⟩ := t
  have x4 := s.degree_four hx a
  have z4 := s.degree_four ((testrow _ _ _).mp t).1 b
  have := s.high (s.pos x hx z t).2.2.2.2
  omega

end DomOne

/- A short prefix selects several simultaneous length-16 cycle tests.
At each step, skip the lowest available neighbour on a one bit. When only
one neighbour is available no bit is needed. The last seven edges are
searched directly. -/
namespace DomOne
open SimpleGraph

def follow (g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,_,_,_,_ => (0,0)
  | fuel+1,d,seen,m,w =>
    if d = 0 then (run g 32 4 seen m,w) else
    let j := pick m
    let b := bit j
    if m &&& b = 0 then (0,0) else
    let r := m ^^^ b
    if r ≠ 0 ∧ w &&& 1 ≠ 0 then follow g fuel d seen r (w >>> 1) else
    let s := seen ||| b
    follow g fuel (d-1) s (cut (row g j) s) (if r = 0 then w else w >>> 1)

def extra (g x : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0,w => (0,w)
  | fuel+1,w =>
    if w &&& 1 = 0 then (0,w >>> 1) else
    let a := follow g 32 8 (bit x) (row g x) (w >>> 1)
    let b := extra g x fuel a.2
    (a.1 ||| b.1,b.2)

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x k seen m d : ℕ} {l : List V}

theorem State.follow_sound (s : State G f n u g)
    (edge : Close G f n x k) (fuel a w : ℕ)
    (p : Path G f n x d seen l) (e : Next G f n seen m l)
    (hd : d+a=9)
    (hit : (follow g fuel a seen m w).1.testBit k = true) : False := by
  induction fuel generalizing d seen m l a w with
  | zero => simp [follow] at hit
  | succ f' ih =>
    rw [follow] at hit
    split at hit
    · exact s.run_sound edge 32 4 p e (Or.inr (by omega)) hit
    simp only at hit
    split at hit
    · simp at hit
    rename_i nz
    obtain ⟨i,hi⟩ := someBit nz
    rw [Nat.testBit_and,Bool.and_eq_true,single] at hi
    obtain ⟨hi,rfl⟩ := hi
    split at hit
    · exact ih _ _ p (next_small e hi) hd hit
    · obtain ⟨p',e'⟩ := p.add s e hi
      exact ih _ _ p' e' (by omega) hit

theorem State.no_extra (s : State G f n u g) (hx : x < n)
    (edge : Close G f n x k) (fuel w : ℕ)
    (hit : (extra g x fuel w).1.testBit k = true) : False := by
  induction fuel generalizing w with
  | zero => simp [extra] at hit
  | succ t ih =>
    rw [extra] at hit
    split at hit
    · simp at hit
    simp only [Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with hit|hit
    · have p : Path G f n x 1 (bit x) [f x] :=
        ⟨rfl,by simp,by simp,rfl,by
          intro v hv; exact ⟨x,hx,(List.mem_singleton.mp hv).symm,(single _ _).mpr rfl⟩⟩
      refine s.follow_sound edge 32 8 _ p ?_ rfl hit
      intro j h
      obtain ⟨_,jn,_,_,e⟩ := s.pos _ (hx.trans_le s.hi) _ h
      have ne : x ≠ j := fun eq => e.ne (congrArg f eq)
      exact ⟨jn,Bool.eq_false_iff.mpr (mt (single _ _).mp ne),List.isChain_pair.mpr e.symm⟩
    · exact ih _ hit

theorem extras {b w fuel : ℕ}
    (rules : Rules n u g x b (cut m (extra g x fuel w).1)) : Rules n u g x b m := by
  intro j h V _ G _ f s xn xa miss jn edge
  exact rules _ ((testcut _ _ _).mpr ⟨h,Bool.eq_false_iff.mpr (s.no_extra xn edge fuel w)⟩)
    G f s xn xa miss jn edge

end DomOne

/- Kernel reduction of subtrees. A code of 22 or more is a witness
to an edge between two vertices of degree at least four. -/
namespace DomOne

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
      let p := add n g x k
      let r := remaining w
      if y < 22 then
        if y < m ∧ m ≤ 32 then
          let v := enable (enable u (label k)) y
          let a := keep n x y b
          let t := extra p y 8 r
          let z := verifyList f m v p y a (cut (options m v p y a) t.1) t.2
          verifyList f n u g x (b ||| bit k) (cut h (bit k)) z
        else 0
      else
        let j := if y = 31 then r &&& 31 else y-22
        if 0 < m ∧ m ≤ 32 ∧ alarm p (label k) j then
          verifyList f n u g x (b ||| bit k) (cut h (bit k)) (if y=31 then r >>> 5 else r)
        else 0

def launch (f n u g x b w : ℕ) :=
  let v := enable u x
  let t := extra g x 8 w
  if x < n then verifyList f n v g x b (cut (options n v g x b) t.1) t.2 else 0

theorem shock {n u g x b : ℕ} (k z : ℕ)
    (ok : 0 < order n k ∧ order n k ≤ 32 ∧ alarm (add n g x k) (label k) z) :
    Rule n u g x b k :=
  rule (y:=0) ⟨ok.1,ok.2.1⟩ (high_invalid ok.2.2)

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
    · split at ok
      · rename_i cond
        obtain ⟨pass,rest⟩ := ih ok
        obtain ⟨pos,children⟩ := ih pass
        have p : 0 < w := by
          by_contra! bad
          simp [remaining,Nat.eq_zero_of_le_zero bad,extra] at pos
        exact ⟨p,combine (rule cond (branch cond.1 (extras children))) rest⟩
      · simp at ok
    · split at ok <;> split at ok
      · rename_i cond
        obtain ⟨pos,rest⟩ := ih ok
        have p : 0 < w := by
          by_contra! bad
          simp [remaining,Nat.eq_zero_of_le_zero bad] at pos
        exact ⟨p,combine (shock _ _ cond) rest⟩
      · simp at ok
      · rename_i cond
        obtain ⟨pos,rest⟩ := ih ok
        have p : 0 < w := by
          by_contra! bad
          simp [remaining,Nat.eq_zero_of_le_zero bad] at pos
        exact ⟨p,combine (shock _ _ cond) rest⟩
      · simp at ok

theorem launch_sound {fuel n u g x b w : ℕ} (ok : 0 < launch fuel n u g x b w) :
    Invalid n u g x b := by
  simp only [launch] at ok
  split at ok
  · rename_i pos
    exact branch pos (extras (verifyRules ok).2)
  · simp at ok

theorem endRules {n u g x b h : ℕ} (e : h=0) : Rules n u g x b h := by
  subst h;intro k t;simp at t

theorem heap {n u g x b h : ℕ} (k y : ℕ)
    (a : y < order n k ∧ order n k ≤ 32)
    (c : Invalid (order n k) (enable u (label k)) (add n g x k) y (keep n x y b))
    (r : Rules n u g x (b ||| bit k) (cut h (bit k))) : Rules n u g x b h :=
  combine (rule a c) r

theorem failAt {n u g x b h : ℕ} (k z : ℕ)
    (ok : 0 < order n k ∧ order n k ≤ 32 ∧ alarm (add n g x k) (label k) z)
    (r : Rules n u g x (b ||| bit k) (cut h (bit k))) : Rules n u g x b h :=
  combine (shock k z ok) r

theorem query {n u g x b : ℕ} (w : ℕ) (a : x < n)
    (r : Rules n (enable u x) g x b (cut (options n (enable u x) g x b) (extra g x 8 w).1)) :
    Invalid n u g x b := branch a (extras r)

end DomOne

/- Reduction-efficient presentation of the checker. -/
namespace DomOne.Direct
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

def quick (g x : Nat) :=
  Nat.lor (reach g (bit x) (row g x)) (run g 32 4 (bit x) (row g x))

def veto (g x : Nat) :=
  if g.testBit 1024 then
    let m := row g x
    let r := Nat.land m 63
    let p := spread g m
    if x < 6 then Nat.land p (Nat.lor 63 (spread g (cut 63 (bit x)))) else
    if r = 0 then 0 else
    cut (if Nat.land (spread g r) m = 0 then Nat.land p 63 else 63) r
  else if g.testBit 1025 then
    if x = 7 then 62 else if x < 6 ∧ 0 < x then 128 else 0
  else 0

def forbid (g x : Nat) := Nat.lor (quick g x) (veto g x)

def keep (n x y b : Nat) :=
  if y = n then Nat.land (Nat.shiftRight b 32) 63 else
    if x = y then Nat.land b (Nat.sub (bit n) 1) else 0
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

def follow (g : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat
  | 0,_,_,_,_ => (0,0)
  | fuel+1,d,seen,m,w =>
    if d = 0 then (run g 32 4 seen m,w) else
    let j := pick m
    let b := bit j
    if Nat.land m b = 0 then (0,0) else
    let r := Nat.xor m b
    if r ≠ 0 ∧ Nat.land w 1 ≠ 0 then follow g fuel d seen r (Nat.shiftRight w 1) else
    let s := Nat.lor seen b
    follow g fuel (Nat.sub d 1) s (cut (row g j) s) (if r = 0 then w else Nat.shiftRight w 1)

def extra (g x : Nat) : Nat → Nat → Nat × Nat
  | 0,w => (0,w)
  | fuel+1,w =>
    if Nat.land w 1 = 0 then (0,Nat.shiftRight w 1) else
    let a := follow g 32 8 (bit x) (row g x) (Nat.shiftRight w 1)
    let b := extra g x fuel a.2
    (Nat.lor a.1 b.1,b.2)

def verifyList : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_,_,_,_,_ => 0
  | f+1,n,u,g,x,b,h,w =>
    if h = 0 then w else
      let k := first h
      let m := order n k
      let y := readNode m w
      let p := add n g x k
      let r := remaining w
      if y < 22 then
        if y < m ∧ m ≤ 32 then
          let v := enable (enable u (label k)) y
          let a := keep n x y b
          let t := extra p y 8 r
          let z := verifyList f m v p y a (cut (options m v p y a) t.1) t.2
          verifyList f n u g x (b ||| bit k) (cut h (bit k)) z
        else 0
      else
        let j := if y = 31 then r &&& 31 else y-22
        if 0 < m ∧ m ≤ 32 ∧ alarm p (label k) j then
          verifyList f n u g x (b ||| bit k) (cut h (bit k)) (if y=31 then r >>> 5 else r)
        else 0

def launch (f n u g x b w : Nat) :=
  let v := enable u x
  let t := extra g x 8 w
  if x < n then verifyList f n v g x b (cut (options n v g x b) t.1) t.2 else 0

lemma bit_eq : bit = DomOne.bit := by
  unfold bit DomOne.bit
  rfl

lemma row_eq : row = DomOne.row := by
  unfold row DomOne.row
  rfl

lemma put_eq : put = DomOne.put := by
  unfold put DomOne.put
  simp only [bit_eq]
  rfl

lemma cut_eq : cut = DomOne.cut := by
  unfold cut DomOne.cut
  rfl

lemma pick_eq : pick = DomOne.pick := by
  unfold pick DomOne.pick
  rfl

lemma enable_eq : enable = DomOne.enable := by
  unfold enable DomOne.enable
  rfl

lemma spare_eq : spare = DomOne.spare := by
  unfold spare DomOne.spare
  simp only [bit_eq,cut_eq,pick_eq]

lemma order_eq : order = DomOne.order := by
  unfold order DomOne.order
  rfl

lemma label_eq : label = DomOne.label := by
  unfold label DomOne.label
  rfl

lemma add_eq : add = DomOne.add := by
  unfold add DomOne.add
  simp only [put_eq]

lemma shl_eq : shl = DomOne.shl := by
  unfold shl DomOne.shl
  rfl

lemma shr_eq : shr = DomOne.shr := by
  unfold shr DomOne.shr
  rfl

lemma spreadLeft_eq : spreadLeft = DomOne.spreadLeft := by
  unfold spreadLeft DomOne.spreadLeft
  simp only [shl_eq]

lemma spreadRight_eq : spreadRight = DomOne.spreadRight := by
  unfold spreadRight DomOne.spreadRight
  simp only [shr_eq]

lemma spread_eq : spread = DomOne.spread := by
  unfold spread DomOne.spread
  simp only [spreadLeft_eq,spreadRight_eq]
  rfl

lemma reach_eq : reach = DomOne.reach := by
  unfold reach DomOne.reach
  simp only [cut_eq,spread_eq]
  rfl

lemma run_eq : run = DomOne.run := by
  unfold run DomOne.run
  simp only [bit_eq,row_eq,cut_eq,pick_eq,reach_eq]

lemma quick_eq : quick = DomOne.quick := by
  unfold quick DomOne.quick
  simp only [bit_eq,row_eq,reach_eq,run_eq]

lemma veto_eq : veto = DomOne.veto := by
  unfold veto DomOne.veto
  simp only [bit_eq,row_eq,cut_eq,spread_eq]
  rfl

lemma forbid_eq : forbid = DomOne.forbid := by
  unfold forbid DomOne.forbid
  simp only [quick_eq,veto_eq]
  rfl

lemma keep_eq : keep = DomOne.keep := by
  unfold keep DomOne.keep
  simp only [bit_eq]
  rfl

lemma poss_eq : poss = DomOne.poss := by
  unfold poss DomOne.poss
  simp only [bit_eq,row_eq,cut_eq,spare_eq,forbid_eq]
  rfl

lemma options_eq : options = DomOne.options := by
  unfold options DomOne.options
  simp only [cut_eq,poss_eq]
  rfl

lemma first_eq : first = DomOne.first := by
  unfold first DomOne.first
  simp only [pick_eq]
  rfl

lemma readNode_eq : readNode = DomOne.readNode := by
  unfold readNode DomOne.readNode
  rfl

lemma remaining_eq : remaining = DomOne.remaining := by
  unfold remaining DomOne.remaining
  rfl


lemma follow_eq (g f d seen m w : Nat) :
    follow g f d seen m w = DomOne.follow g f d seen m w := by
  induction f generalizing d seen m w with
  | zero => rfl
  | succ f ih =>
    rw [follow,DomOne.follow]
    simp only [ih,bit_eq,cut_eq,pick_eq,row_eq,run_eq]
    rfl

lemma extra_eq (g x f w : Nat) :
    extra g x f w = DomOne.extra g x f w := by
  induction f generalizing w with
  | zero => rfl
  | succ f ih =>
    rw [extra,DomOne.extra]
    simp only [ih,bit_eq,row_eq,follow_eq]
    rfl

lemma eqv (f n u g x b h w : ℕ) :
    verifyList f n u g x b h w = DomOne.verifyList f n u g x b h w := by
  induction f generalizing n u g x b h w with
  | zero => rfl
  | succ f ih =>
    rw [verifyList,DomOne.verifyList]
    simp only [ih,first_eq,order_eq,readNode_eq,enable_eq,label_eq,add_eq,
      keep_eq,options_eq,remaining_eq,bit_eq,cut_eq,extra_eq]

lemma speed (f n u g x b w : ℕ) :
    launch f n u g x b w = DomOne.launch f n u g x b w := by
  unfold launch DomOne.launch
  simp only [eqv,enable_eq,options_eq,extra_eq,cut_eq]

theorem sound {fuel n u g x b w : ℕ} (ok : 0 < launch fuel n u g x b w) :
    Invalid n u g x b := by
  rw [speed] at ok
  exact launch_sound ok

end DomOne.Direct

/- Labelling a triangle meeting the roots in a single vertex. -/
namespace DomOne
open SimpleGraph Finset
open scoped Classical

theorem square {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (ac : a ≠ c) (bd : b ≠ d) : Goal G := by
  obtain ⟨x,p,h,e⟩ := OMA.E64Domination.cycle_of_ring_list (G:=G) [a,b,c,d] a
    (by simp) (by simp [ab.ne,bc.ne,cd.ne,da.ne.symm,ac,bd]) rfl
    (by simp [List.isChain_cons_cons,ab,bc,cd,da])
  exact ⟨2,x,p,by decide,h,e⟩


variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem placement (D : Finset V) (six : D.card = 6)
    (a b c d e : V) (ha : a ∈ D) (hb : b ∉ D) (hc : c ∉ D)
    (hd : d ∈ D) (he : e ∈ D) (da : d ≠ a) (ea : e ≠ a)
    (de : d ≠ e) (bc : b ≠ c) :
    ∃ f : ℕ → V, f 0 = a ∧ f 1 = d ∧ f 2 = e ∧ f 6 = b ∧ f 7 = c ∧
    (∀ i < 8, ∀ j < 8, f i = f j → i = j) ∧
    (∀ i < 6, f i ∈ D) ∧ (∀ v ∈ D, ∃ i < 6, f i = v) := by
  let T : Finset V := {a,d,e}
  have sub : T ⊆ D := insert_subset ha (insert_subset hd (singleton_subset_iff.mpr he))
  have count : T.card = 3 := by simp [T,da.symm,ea.symm,de]
  have left : (D \ T).card = 3 := by rw [card_sdiff_of_subset sub,six,count]
  obtain ⟨p,q,r,pq,pr,qr,eq⟩ := Finset.card_eq_three.mp left
  have all : ∀ x ∈ ({p,q,r} : Finset V), x ∈ D ∧ x ≠ a ∧ x ≠ d ∧ x ≠ e := by
    intro x h
    rw [←eq] at h
    simpa [T] using mem_sdiff.mp h
  obtain ⟨hp,pa,pd,pe⟩ := all p (by simp)
  obtain ⟨hq,qa,qd,qe⟩ := all q (by simp)
  obtain ⟨hr,ra,rd,re⟩ := all r (by simp)
  have abN : a ≠ b := fun t => hb (t ▸ ha)
  have acN : a ≠ c := fun t => hc (t ▸ ha)
  have dbN : d ≠ b := fun t => hb (t ▸ hd)
  have dcN : d ≠ c := fun t => hc (t ▸ hd)
  have ebN : e ≠ b := fun t => hb (t ▸ he)
  have ecN : e ≠ c := fun t => hc (t ▸ he)
  have pbN : p ≠ b := fun t => hb (t ▸ hp)
  have pcN : p ≠ c := fun t => hc (t ▸ hp)
  have qbN : q ≠ b := fun t => hb (t ▸ hq)
  have qcN : q ≠ c := fun t => hc (t ▸ hq)
  have rbN : r ≠ b := fun t => hb (t ▸ hr)
  have rcN : r ≠ c := fun t => hc (t ▸ hr)
  let f (i : ℕ) := if i=0 then a else if i=1 then d else if i=2 then e else if i=3 then p else if i=4 then q else if i=5 then r else if i=6 then b else c
  refine ⟨f,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
  · intro i h j k
    interval_cases i <;> interval_cases j
    · exact fun _ => rfl
    · exact fun h => False.elim (da h.symm)
    · exact fun h => False.elim (ea h.symm)
    · exact fun h => False.elim (pa h.symm)
    · exact fun h => False.elim (qa h.symm)
    · exact fun h => False.elim (ra h.symm)
    · exact fun h => False.elim (abN h)
    · exact fun h => False.elim (acN h)
    · exact fun h => False.elim (da h)
    · exact fun _ => rfl
    · exact fun h => False.elim (de h)
    · exact fun h => False.elim (pd h.symm)
    · exact fun h => False.elim (qd h.symm)
    · exact fun h => False.elim (rd h.symm)
    · exact fun h => False.elim (dbN h)
    · exact fun h => False.elim (dcN h)
    · exact fun h => False.elim (ea h)
    · exact fun h => False.elim (de h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (pe h.symm)
    · exact fun h => False.elim (qe h.symm)
    · exact fun h => False.elim (re h.symm)
    · exact fun h => False.elim (ebN h)
    · exact fun h => False.elim (ecN h)
    · exact fun h => False.elim (pa h)
    · exact fun h => False.elim (pd h)
    · exact fun h => False.elim (pe h)
    · exact fun _ => rfl
    · exact fun h => False.elim (pq h)
    · exact fun h => False.elim (pr h)
    · exact fun h => False.elim (pbN h)
    · exact fun h => False.elim (pcN h)
    · exact fun h => False.elim (qa h)
    · exact fun h => False.elim (qd h)
    · exact fun h => False.elim (qe h)
    · exact fun h => False.elim (pq h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (qr h)
    · exact fun h => False.elim (qbN h)
    · exact fun h => False.elim (qcN h)
    · exact fun h => False.elim (ra h)
    · exact fun h => False.elim (rd h)
    · exact fun h => False.elim (re h)
    · exact fun h => False.elim (pr h.symm)
    · exact fun h => False.elim (qr h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (rbN h)
    · exact fun h => False.elim (rcN h)
    · exact fun h => False.elim (abN h.symm)
    · exact fun h => False.elim (dbN h.symm)
    · exact fun h => False.elim (ebN h.symm)
    · exact fun h => False.elim (pbN h.symm)
    · exact fun h => False.elim (qbN h.symm)
    · exact fun h => False.elim (rbN h.symm)
    · exact fun _ => rfl
    · exact fun h => False.elim (bc h)
    · exact fun h => False.elim (acN h.symm)
    · exact fun h => False.elim (dcN h.symm)
    · exact fun h => False.elim (ecN h.symm)
    · exact fun h => False.elim (pcN h.symm)
    · exact fun h => False.elim (qcN h.symm)
    · exact fun h => False.elim (rcN h.symm)
    · exact fun h => False.elim (bc h.symm)
    · exact fun _ => rfl
  · intro i h
    interval_cases i
    · exact ha
    · exact hd
    · exact he
    · exact hp
    · exact hq
    · exact hr
  · intro z hz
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

def seed0 := 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000810000000000000000000000000000000000000000000000c0
lemma bits0 (i j : Fin 32) (h : Hit seed0 i.val j.val) :
    (i.val = 0 ∧ j.val = 6) ∨
    (i.val = 6 ∧ j.val = 0) ∨
    (i.val = 6 ∧ j.val = 7) ∨
    (i.val = 7 ∧ j.val = 6) ∨
    (i.val = 7 ∧ j.val = 0) ∨
    (i.val = 0 ∧ j.val = 7) := by
  revert i j
  unfold Hit
  decide +kernel

theorem enter0 (cert : Invalid 8 1 seed0 7 0)
    (f : ℕ → V) (inj : ∀ i < 8, ∀ j < 8, f i = f j → i = j)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cov : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i))
    (high : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (ab : G.Adj (f 0) (f 6)) (bc : G.Adj (f 6) (f 7)) (ca : G.Adj (f 7) (f 0))
    (bare : ∀ i < 6, ∀ j < 6, i ≠ j → ∀ b c,
      G.Adj (f i) b → G.Adj b c → G.Adj c (f i) → ¬ G.Adj b (f j))
    : Goal G := by
  by_contra no
  apply all_zero cert G f
  refine ⟨by decide,le_rfl,by decide,inj,deg,cov,?_,no,high,
    fun _ => bare,
    fun e => False.elim ((by decide : ¬ (seed0).testBit 1025 = true) e)⟩
  intro i hi j h
  have hj := ((testrow _ _ _).mp h).1
  have bits := bits0 ⟨i,hi⟩ ⟨j,hj⟩ h
  simp only at bits
  rcases bits with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
  · exact ab
  · exact ab.symm
  · exact bc
  · exact bc.symm
  · exact ca
  · exact ca.symm

def seed1 := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000830000000000000000000000000000000000000040000000c0
lemma bits1 (i j : Fin 32) (h : Hit seed1 i.val j.val) :
    (i.val = 0 ∧ j.val = 6) ∨
    (i.val = 6 ∧ j.val = 0) ∨
    (i.val = 6 ∧ j.val = 7) ∨
    (i.val = 7 ∧ j.val = 6) ∨
    (i.val = 7 ∧ j.val = 0) ∨
    (i.val = 0 ∧ j.val = 7) ∨
    (i.val = 6 ∧ j.val = 1) ∨
    (i.val = 1 ∧ j.val = 6) := by
  revert i j
  unfold Hit
  decide +kernel

theorem enter1 (cert : Invalid 8 2 seed1 7 0)
    (f : ℕ → V) (inj : ∀ i < 8, ∀ j < 8, f i = f j → i = j)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cov : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i))
    (high : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (ab : G.Adj (f 0) (f 6)) (bc : G.Adj (f 6) (f 7)) (ca : G.Adj (f 7) (f 0))
    (bd : G.Adj (f 6) (f 1))
    (one : ∀ i < 6, 0 < i → ¬ G.Adj (f 7) (f i))
    : Goal G := by
  by_contra no
  apply all_zero cert G f
  refine ⟨by decide,le_rfl,by decide,inj,deg,cov,?_,no,high,
    fun e => False.elim ((by decide : ¬ (seed1).testBit 1024 = true) e),
    fun _ => ⟨by decide,one⟩⟩
  intro i hi j h
  have hj := ((testrow _ _ _).mp h).1
  have bits := bits1 ⟨i,hi⟩ ⟨j,hj⟩ h
  simp only at bits
  rcases bits with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
  · exact ab
  · exact ab.symm
  · exact bc
  · exact bc.symm
  · exact ca
  · exact ca.symm
  · exact bd
  · exact bd.symm

def seed2 := 0x45000000830000000000000000000000000000008000000040000000c0
lemma bits2 (i j : Fin 32) (h : Hit seed2 i.val j.val) :
    (i.val = 0 ∧ j.val = 6) ∨
    (i.val = 6 ∧ j.val = 0) ∨
    (i.val = 6 ∧ j.val = 7) ∨
    (i.val = 7 ∧ j.val = 6) ∨
    (i.val = 7 ∧ j.val = 0) ∨
    (i.val = 0 ∧ j.val = 7) ∨
    (i.val = 6 ∧ j.val = 1) ∨
    (i.val = 1 ∧ j.val = 6) ∨
    (i.val = 7 ∧ j.val = 2) ∨
    (i.val = 2 ∧ j.val = 7) := by
  revert i j
  unfold Hit
  decide +kernel

theorem enter2 (cert : Invalid 8 3 seed2 0 0)
    (f : ℕ → V) (inj : ∀ i < 8, ∀ j < 8, f i = f j → i = j)
    (deg : ∀ x, 3 ≤ G.degree x)
    (cov : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i))
    (high : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (ab : G.Adj (f 0) (f 6)) (bc : G.Adj (f 6) (f 7)) (ca : G.Adj (f 7) (f 0))
    (bd : G.Adj (f 6) (f 1))
    (ce : G.Adj (f 7) (f 2))
    : Goal G := by
  by_contra no
  apply all_zero cert G f
  refine ⟨by decide,le_rfl,by decide,inj,deg,cov,?_,no,high,
    fun e => False.elim ((by decide : ¬ (seed2).testBit 1024 = true) e),
    fun e => False.elim ((by decide : ¬ (seed2).testBit 1025 = true) e)⟩
  intro i hi j h
  have hj := ((testrow _ _ _).mp h).1
  have bits := bits2 ⟨i,hi⟩ ⟨j,hj⟩ h
  simp only at bits
  rcases bits with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
  · exact ab
  · exact ab.symm
  · exact bc
  · exact bc.symm
  · exact ca
  · exact ca.symm
  · exact bd
  · exact bd.symm
  · exact ce
  · exact ce.symm

end DomOne

/- Apply the three certificates in the single-root case. -/
namespace DomOne
open SimpleGraph Finset

theorem applyThree (cert0 : Invalid 8 1 seed0 7 0) (cert1 : Invalid 8 2 seed1 7 0)
    (cert2 : Invalid 8 3 seed2 0 0) :
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ x, 3 ≤ G.degree x) →
    ∀ D : Finset (Fin n), D.card = 6 → (∀ v ∉ D, ∃ d ∈ D, G.Adj v d) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    let tri := fun a b c => a ∈ D ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
    let extra := fun a b => ∃ d ∈ D, d ≠ a ∧ G.Adj b d
    (∀ a b c, tri a b c → b ∉ D ∧ c ∉ D) →
    (∀ a b c, tri a b c → ∀ d ∈ D, d ≠ a →
      ∃ w, (w = d ∨ G.Adj w d) ∧ w ≠ b ∧ ¬ G.Adj w b ∧
        ∀ v ∈ D, v ≠ d → w ≠ v ∧ ¬ G.Adj w v) →
    ∀ a b c, tri a b c →
      (extra a c → extra a b) →
      (∀ x y z, tri x y z → extra x y → extra a b) →
      (∀ x y z, tri x y z → extra x y → extra x z → extra a c) →
      ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  classical
  intro n G inst deg D six dom high
  simp only
  intro out _ a b c tri sorted mx _
  obtain ⟨ha,ab,bc,ca⟩ := tri
  obtain ⟨hb,hc⟩ := out a b c ⟨ha,ab,bc,ca⟩
  let plus (z : Fin n) := ∃ d ∈ D, d ≠ a ∧ G.Adj z d
  change Goal G
  by_contra no
  obtain ⟨d,hd,da,bd⟩ : ∃ d ∈ D, d ≠ a ∧ (plus b → G.Adj b d) := by
    by_cases h : plus b
    · obtain ⟨d,p,q,r⟩ := h
      exact ⟨d,p,q,fun _ => r⟩
    have bound : ({a} : Finset (Fin n)).card < D.card := by simp [six]
    obtain ⟨d,hd,s⟩ := exists_mem_notMem_of_card_lt_card bound
    exact ⟨d,hd,by simpa using s,fun t => (h t).elim⟩
  obtain ⟨e,he,ea,de,ce⟩ : ∃ e ∈ D, e ≠ a ∧ d ≠ e ∧ (plus c → G.Adj c e) := by
    by_cases h : plus c
    · have adj := bd (sorted h)
      obtain ⟨e,p,q,r⟩ := h
      refine ⟨e,p,q,?_,fun _ => r⟩
      intro k
      subst e
      exact no (square ab adj r.symm ca da.symm bc.ne)
    have bound : ({a,d} : Finset (Fin n)).card < D.card := by simp [six,da.symm]
    obtain ⟨e,he,s⟩ := exists_mem_notMem_of_card_lt_card bound
    simp only [mem_insert,mem_singleton,not_or] at s
    exact ⟨e,he,s.1,Ne.symm s.2,fun t => (h t).elim⟩
  obtain ⟨f,fa,fd,fe,fb,fc,inj,root,idx⟩ := placement D six a b c d e ha hb hc hd he da ea de bc.ne
  have cov : ∀ v, ∃ i < 6, v = f i ∨ G.Adj v (f i) := by
    intro v
    by_cases hv : v ∈ D
    · obtain ⟨i,h,rfl⟩ := idx _ hv
      exact ⟨i,h,.inl rfl⟩
    obtain ⟨z,hz,ev⟩ := dom _ hv
    obtain ⟨i,h,rfl⟩ := idx _ hz
    exact ⟨i,h,.inr ev⟩
  have e₁ : G.Adj (f 0) (f 6) := by rwa [fa,fb]
  have e₂ : G.Adj (f 6) (f 7) := by rwa [fb,fc]
  have e₃ : G.Adj (f 7) (f 0) := by rwa [fc,fa]
  apply no
  by_cases p : plus b
  · have t : G.Adj (f 6) (f 1) := by rw [fb,fd];exact bd p
    by_cases q : plus c
    · apply enter2 G cert2 f inj deg cov high e₁ e₂ e₃ t
      rw [fc,fe]
      exact ce q
    apply enter1 G cert1 f inj deg cov high e₁ e₂ e₃ t
    intro i hi pos adj
    rw [fc] at adj
    apply q
    refine ⟨f i,root _ hi,?_,adj⟩
    intro eq
    rw [←fa] at eq
    have := inj i (by omega) 0 (by decide) eq
    omega
  apply enter0 G cert0 f inj deg cov high e₁ e₂ e₃
  intro i hi j hj ne v w av vw wa vj
  exact p (mx _ v w ⟨root _ hi,av,vw,wa⟩ ⟨f j,root _ hj,
    fun eq => ne (inj i (by omega) j (by omega) eq.symm),vj⟩)

end DomOne

/- Verified search trees. -/
namespace DomOne.D0
/- 57862 states, 397620 bits. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p0 : Invalid 13 6 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008200000141000000a08000004440000008200000141000002810000100000000800000004000000020000000100000000c0 12 21 :=
  (@Direct.sound 29 _ _ _ 12 _ 0x51232da21c1c6742cb037f06167cdbb72603d9f3a23e03c078471b346858dfc1858451027f00f60042604fe010b03ac0b2c16059109a2226a1a468bb82c5e20a1c962e44897f9612bfcb09132ff0492016bfd7f8257f961244a4c14c2a122d109c002bf4848291898857fda1ec00826070afc92bf57e0000b0eafd5f81d8043910a1219844885c1fb11011317160e193fa20248016afd5f9f57e7c0e7c0004af2f001c882e372e206c89a20488284dfc185f6e4c05740dfdbf830b228bb0602000b2200a44623acd206044500113f9f002446488eda0f8c911db47c1a1c0d0e0019245d8301003e03221204fe01ec0080a361c027f0080000413f800489dc02c52239e4052d34736400b0e790ef2720048894ee3008885a204723b483b74802e8f6420294d6229fc0a127f006450800c925b9e439e4883900a444407b984bb230c2e44897fbb095feec244cbfc12485fe90b5febfc12bfdd84910e4760405144e7888815a4891a44992ff3a12065fe09097faff0493441a887c2098247687b0021b064fe38084014000e4499a23130249fc4fe01198ccc27f02845bea64fe01228cae30735bb0880898c98327f4404200a7c000e441085b600add66134425d9080f6e40564f4761501ecc809d017f82405fe0808732bf00180308836c4c13088068d8d940e1201102cac0d4415504d11708286110b113549c715a257e276838195f8401457e072219be15f7a00061106a2062774985257e073a3b0f121e1327f3a263b43d801ec2202743a1b18d800c9fc7014fe84049d0800028050000039f012111a8076004fe27f008001bbe2cbfd3fa7f0380cfd97f8fec245fe2b97f80a5b0e17fbc9e8414000f09f0e13f8043a00bfc05fe0900a4414b4d02c13bf4fe7c8189fc1a3714efd3f9f20600a3b0e013f8043a00044fe0122462607a8980a057e180a7f13f804233a0b7ccc9fc020e9899c33f0c1c3032818a0c18093f82021106a063b60007883611da4fced8198d5da0980f664c05a708ecd94dda0980aff04f664054fa3b0a80f664c040ec180f66cc05641b0a0197f82439b084b010600d85c26d07216c6871b00004bfc12170bfd080804bfd7fbdcf61201c804540032a000018030000000844844c4201210526057fd8010015f80afc4cc1ce4e43900202bf0015f899839c9c8720055f800afc120afc360afc01201c15fabf15f800c018100000200004881d804006126bbec03a6c3b03000c0ec0021d804880072001000e9be4d80059d361c82c00522 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p1 : Invalid 13 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000141000000a08000004440000008200000141000002810000000000001800000004000000020000000100000000c0 12 5 :=
  (@query _ _ _ 12 _ 0 (by decide) (heap 6 8 (by decide) (@Direct.sound 18 _ _ _ 8 _ 0x42a362ee5bd73404880ae53d73404b850720b0e4e43d8371b19171546f440243b1c9c8241c8648c9ccc14e4e4120ebef41d1d85e8f9de41206e457e2c2021837210b343cd02c1c8004140e1df0e4160bfcdaff17f800b13c9cf20720512 (by decide +kernel)) (heap 33 13 (by decide) (@Direct.sound 22 _ _ _ 13 _ 0xa344e8c0a0b08da204dd640462468e32d0641449645d83010005910684985b313940c0ec8823c400cfc45da12202033f67e07d9f800c8834ef013759093521883d1b424ecc809a98cbfc12bfc89622085c10940e3142898a1458819b0b44ecc808a94c4467ecfc184aa019f9d2a122b04cfcd33f5f33f3a12012333f3a128bb43d8aec2219f9d09019ff60302cfc542413ac133f6ad33f67e64259f830900867e726120cfc0491362688423b110109df9f6c2c05fe0240064426469e3a90441c0888391a4040eb15db56bbec180f67407b593013f0fceb2167c05a9230c84bfd7fbdcf6120b4c5474112a88ed64c057404405b22c5813f9b0213f8600087ba9fc3e0064559594ac02ce45ac85c80431c8041a12b2c95cf2f53d8081d0e40191363b0f81d80c3a0157483b0021b0c4474001d17faff001877ce87000322 (by decide +kernel)) (heap 34 13 (by decide) (@Direct.sound 24 _ _ _ 13 _ 0x5fa36885c9c7d616230c8db45308da2046cc20a580c7b114c60c800c2bf08012441a363523f13160e364bfca848197f82425febfc120d12c959230d14ac81a25851657e5838a1e53a0012afd5f960e096b919808b84219232bf2c1c57e5838afcb07032bf0a0e7601095f960e1850e57e5838afc257e5839136983822ec220201c4c024200280922099ff9617ea7f27581821ff96165ca93f86f382964fe289deea9fc18182008127f02813d804fe27f002a7f002898c9fd9f8054fe005ec0021048024fe1de70513f864fecfc6c17d4fe4eb03144e793f8779c144b116bdd53f83030084ffa80c1413f8014543c27f00289fcfa7f004febfc12027f008513f807a010a9fcea7f1409fcd27f5fe090004850af8a0e858451d11804fe09fc4fe070244e80ec008aca567096003027f0081df3a1c0015060f1d064004e85e0002455160b051705142c2c2c3a00f8153f9f4fe05002865a393301370843246111e49031080070701be091337f2a3053b00842eb05e45c04309a872c2a0a1950e170513f9f4fe27f013f8042874b0ee963a3dd2c4c4c00722 (by decide +kernel)) (heap 35 13 (by decide) (@Direct.sound 23 _ _ _ 13 _ 0x146368a61162c684966b9680cd12c7298b91225fe584aff2c244cbfc124805aff5fe095fe584912c9424a2d94cca0e199edb45302229c47737f3b731012d00dfc44b4248876447424360d99fb3f3a7424363619fa267e5425133f67e84048e3c1467e999f8cfda984a667ecfc048cfd9f80967e0259f80967ecfcf809228813f807b00233027f008381d6048e0702488075d990122cc73343acb32e8b34c6c9c601d0924f3306e8ad877e0977e6d13236d092e46195c8912ff7612bfdd848997f82490bfd216bfd7f8257fbb0922356631adc478988da2b61df825df9b4531bcb11ff8fd71b45307424dddb90137345788012440b07425bfb17467e0c24eaa03b067e74e84891b65a127402b06424d0e2da4057ccfca84f25dd009199f95092eea2ecd0bb731015fe093b1a2bbece80871da1ec576110cfca8480cffb0181ec009d3a5fe091699f8e848013a3305636a10dfd2bacfcc849bba33f061274024619f9c9849d0734cb425fe0917f8090e86fe225a121b0cfc048eb0e012112616142c720b0e4e45a6b21fb92b01370843246098280050f87f900e06e42260ee46e020a158a8181d0e403912e0000488c4826264fe01ecff600456503424262607018327f008bfc5fe2ff05fe009015f8090e8770024f7413816c00122 (by decide +kernel)) (heap 37 13 (by decide) (@Direct.sound 22 _ _ _ 13 _ 0x1445c1c65b42c702c2d3151b44d8da22d14c9842474908448e924201801f6e4c045858882c00598588c5c65c581801e97f9116222215ff60044c9857e2bf57e2bf048afc1258b2bf04913e7c001b0f181c46013f80141414880f8005121289c60925074488130366906236565a2131b45376640494c6221b06ccfd9f9d2a121b1b0cfd133f3a12899fb3f4202471e0a33f4ccfc67ef4c25333f67e02467ecfc04b3f012cfc04b3f67e7c04910e00012231215f878284615f8244c3857e2bf15f824d8d95f8248801b447088048415b04419f88bb424404067ecfc0fb3f00191000227f00091427c292d07ca4b484f8cfcc84800e0d860209926fe0d90b14360e305800c26013f807b002027f013f8043e0f753f80b3e0f753f80704fe001221cf2073c873c81d390167ce81c80522 (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p2 : Invalid 13 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008040000141000000a08000004440000008200000141000002810000000000000800000004000000120000000100000000c0 12 1 :=
  (@Direct.sound 21 _ _ _ 12 _ 0x469f5b6aa81bcca60a83b62a02e2080b61100257e0709857e8c04d8993f89fc4fe014fe27f009b0eb69c02c942d91d1d8384806c001800587ef8b2ff4fe9fc0e7c4fe0736016d58771765fe3eb09366800804047d064b8c24050b347a1e0851ee4207091b9c241b62c10bfce47420a160e6c1d0009fc4fe01090001d3f81e13e1c27f008127f0404d9eb3ca0e681a9242a0e002c980002005c0440c0e802ff017f824028442ccc898508cc8c0590607ac2418802537f5b1e85beddf56121000224844a02050908b48490d4c401b001c222d6e790e79323e1c814884caf30771057203060e84151a21dc415bc0d2b1984ef1c3e3e2e20a8cb9440613f814202c4159a2882aed88087103507866ef85ddf56107420ade1d40508284412a407b62545a89bfad96c844a024433894211ca880833ff0a121638480a124d112c8d13900851bdc8342e4028c07200c88f21ec020000888cc33130afd180a7f13f80446003e27f038dfc6616191921b9c242c1c306024fe0808444e390742c26ed14c203b88405983b869a2980c46b383359c1857e00001220d3333017cc1cc932677e1b83934409c405dc1ac6ed88093b276fbb7d98277e1b83bb8d6b04451657eec1c507c4e815fabf6a9ac1d5fabf760e14b5c93012b84219232bf1d0715f8e838afd5fa103818ec0212bf760e1850e57e741c57e09dcafddc0722e368330c40060c9fc1014422204c6c6d576a330105401c2f6dd88cc07b22025c5401bf46d529a9080ec0ec03d804ec163c0c0084c6263b00841636366802ecec06054a0f7cac03000ec02f66fb2476141b32e9bec0ec00058122000b0013f8043205a6836281e1665c80040668b9281e1602050b344202147200404fe010b6c128d8002ff028122 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p3 : Invalid 12 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000a08000004440000008200000141000002810000000000000800000004000000020000000100000000c0 11 9 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 5 8 (by decide) (@Direct.sound 23 _ _ _ 8 _ 0x5582a361000504c072004e40020ac542c2000a0980e4009c800425d4efd759032789b5530a10efd75903278897536aa6142004fe01ec008742bf57e18760e24a4a0e2406c2537f3238858aa42c499f9f67e0700306fe64710b5fe0926a83600f800c3bc87200436129bf991c4245521224cfcfb3f038018742bf57e18560e64a5a0e24037f323884aff0593540b007c0061de439002027f0082ff361917f9b0caff0daff0d9b032743219017f80000505fe0042abf15f9b0cabf15f9b0c9b57e1b57e1b321957eafce400180003000180000c00000060c320000000000302640002 (by decide +kernel)) (heap 7 8 (by decide) (@Direct.sound 22 _ _ _ 8 _ 0x101502a0c0760043b00e9bec58004f60136006c03b038340032ec00ecdf676002c0f66fb3b000a04ec008761c0289c50d0182800c12d34060a02bb03b0181716655c0a005051b22c00c0e8003027aaa5a688b00033b37d9d8003027606cc8006403b3b0fd99ec3b033d801d8afc0a0001403b01207b33d9d800b02 (by decide +kernel)) (heap 8 0 (by decide) (@Direct.sound 22 _ _ _ 0 _ 0xb38c5ba686718b74d005202901919c62df346c363ca4e06691096c1106c32ce316f9a361b1e1270334884b608836190c81480738c0101d00181480738c0101d0028000480d801b5febfc0d82c5848036b41d36afd5f81b058b0005fe02d5f80b166c0c864002718000601900162c49b032190009c6000280640058b0e (by decide +kernel)) (heap 9 8 (by decide) (@Direct.sound 25 _ _ _ 8 _ 0x8027f013f919828c9bfb7f4274a858027f0013f919828c9bfb7f4274a8587d3f8027f03827f089bfb7f4274e8589fc089bfb7f4274e85b709fcdba0e31166213f9d072c09fc013f89fd3f809fc1604d9b369fd3f827f00a00033760cdd809fdbd5053b0b769fd880964ffd805bb4fec404b27fec066ec19bb013fb7ba0a7609fc000a1df61404fe9fc1627f0693f9d84fe761a4fe9fc160a00040ec9fcec27f3b1d93f8b0504fe27f0193f805060644e4fe052703df1ef87801874ea7f04fec93f89fd909fc13f81c028740d86c13f827f004fe2c0f66fb3b000160002c581000005810ec9fcec9fc1e0a76127f13f9d8ec9fc1e0a76127f04fe00c3b27f0ec9fd3fb5dc14000089fc3b93fa7f3a1227f0ee4fe9fce838c43989993f9d071c1f7cfbe5bb01877077015d076527f0ee4fe6e6105000ee12ba0e4a4fe1dc1dc9fcdcc20a009fdb9b8d49fcd8389fc09b22c1364ac581960084b41d084b41d084b474212d1d0061d0361b04fe09fc04fe030227f4fe190c8640c8190c827f4fe0000000090038100d819036643200009fccc27f66839980000609fc04fe0302 (by decide +kernel)) (heap 32 8 (by decide) (@Direct.sound 24 _ _ _ 8 _ 0x42a7645467d95fa9bc1c09838ba62ec809459213277ef6a16efce985a8b2505657e04c1cdfb354591ca6cb51364b42993bf0a542ddf9d30b3764a04672bf57e44c14c82bf3e0e3bf6bd0b2cf5d0b069df9530b372e6a8b2afc5a6f3bf0a742cb3d742c1277e54c2cdcb8bb258ad92c066e4777cd95ff2053f16ff20b32227b32004427f028741d3a3a2bf57e05447411d000a646252a68d86e81d9b7a1a06766c1e9d01901403e8eba3a0fa03ae83e75aaa00e9a016644c64427f028485f57ea4f071995f861594afc070715f9e84a630eb64c3830bc25bb140cf4140d319318b76a940c908c99c3b22bf3e0e7b6435741c3ecba3764e8053194439067b05c77cf7e95faa8ae5a2d8b6002f2bf57e0982835741cbea92766807b0ed9064e6e41c7ef9fe4e43402c772725c5859901641d9980cc9fc0a169682d75a5a1c1859902900e7180203a00302406c00daff5fe06c162c291495f800002bf035e95f9d00061d0f406c15f81af4afcf80033a740e8740d81b0421b0360afc000057e01b57e0024186ce8d06c040afd5f86c018301907c1207400e80b1109fc0a0320f82403a0740061d06ce8d8afd5f815d8e9e82df0736aa48699b8d41b0726d81b3b1d141ed83acb669d1d146cec1ed83acb61f0eb6e856cf875b1d034cdc6a0d83936c0b7c1cdaa92763a7a0038 (by decide +kernel)) (heap 34 12 (by decide) p2 (heap 36 12 (by decide) p1 (heap 37 12 (by decide) p0 (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p4 : Invalid 14 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000028100000140800000a0800000444000000820000014100000281000000000000300000000c000000020000000100000000c0 13 6 :=
  (@Direct.sound 27 _ _ _ 13 _ 0x42871727180742c3010a2b14382c5c199fbbf04259f801c226b445875c414ec0809d17658d1178e3a11344aca41d089a218d8b898b91225fe01fb1101133bf5fe0216dfd7f81424327f440492ff5fe84ec021c883289080ca21091382a700092eed3f84404ec441453bf3b1a17da7f10808d77d844d01221098ec5a2ad14c383745bf9b27f01ac20bda3ecb880b7f0619f42451b37f1bf810610301283910842184212342381308908cc33030200570805c20a3185a938b031944ae0d8262164417000afd2160a4626215ff687b0020581c2bf24afd5f8000243abf57e076010e44847484fa13e423a03e0e0393e0201b049fc75905043c6360282d305001c198a2c9eb27196d09149c4762e77e2c245a2176365a29c756123c1a91b8429713c45cefc5848f0b445d585a2272d5848bbb72022e28da2220902c2983504911127f24043c144c99bf80090c9fd101240000afc1207c002910013f8a88564fecfc18417b2c045159df8030b283913d62f18ad0bed3faa022bb77fd8340fb1f4808288a0ee2063ce7a15c941044242c41585eb1011e2d16fe6c9fc06b082f68fb2e202dfc1867509146cdfc6fe041840c00a0e44d8b84414282223d9710108814412b0b1105a162d14fecfc0ce0bd9602282c0ab0722310502d10a93444febce0aa600ab072d1034a10b73031c60a1110a223853bf00184c40c14412d84da8020fad8cda8f82870287056120ca2026d3042a433f0013cf21816020c1eb0858440c084018120207c03109c1100b020c480aec718185c16d034a11052f27f099c14441444145044efc8427110300507221b16262c28b27f004fe9fc4fe073df2c7be9fc0e27f13f8e0a6c1d27f13f88432464fe00513f800513f9f4fe009ffb00809fc02153f81f4fe27f0058002c2a7f3e9fc13f805019f8212bfcc83a7f1c140ccfc4fe9c257f89fd28396ec50308d87130e4fe0a1495031081f0f827f04fe027f01810b8a8360809705c5c06c1012e2e2a13f81d2bea83a96154744fe484fe027f048722 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p5 : Invalid 14 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001004000028100000140800000a0800000444000000820000014100000281000000000000100000000c000000220000000100000000c0 13 2 :=
  (@Direct.sound 26 _ _ _ 13 _ 0x1262e4c667effc1090610039b859480dba285935a2fd16886e0e858985b266dc20ca9d60a6c5a2158ec8c4575053a7b689c65485ed1010a105226d5271c76895f89ca0e0657e100515f81c88b4eea8a377c37de8001845843295f81d5f8881e032bf0888e71812a20ac49c40b3c0d1a2b464469a2095d82b3823913c7094149936941c96ec2202264fe0050802894156c1f0926892757643880870efc120d41d199be45f22fa305cdf46059e06ce650941422c2112285108894045d844040c193f820210053e072000c89ea35819b2ff2cbfd4c0a5febfcb3072cbfd7faff4201c5fe58382360204bfded41d7f9d307552ff5febfd09d2a0e1b2ff7b50717f9d0774bfde83bd817faff00e00145ffdb6aa4809a12ff3f2ffe54e2026e5fe14a83aff3a60e6e5febfd09d2a0e2ff3ba97faff1ed20fd98d6026e04ee32ff2ea0e6e17f98ba5fe14a838497fbb2ff3b50706c25fef41c17f830717faff3e01c12d72271013b84219132ff0a838bfc2a0e2ff5fe7c038197faff17f9fb5055fe2a0e11b2ff5fe8cba83aff1cbfd4c2ff5febfd08073d46b0314bfd7fa32ea0ebfd7f97507edb550404d8dd4bfd7fb1583aff2c1cdc6cbfd7faff4258382871a91b2ff7a0e397f8a8389fcfa7f13f8000b00c193f80428bfc485b2ff1f0514757f890b65fe3e0a297f9d00e448c9fd1ac17d4fe1d606093fb3f00a198b27f46b0567e22125c280d202593f81dea7f07ec0c44050893f81411ec027f13f81d3f80140c9fd9f8055fe27f2a0fd801088c0527f03bc153fb3f00a198727f13fb3f560abfd3fa20fea7f0eb03143c727f03bc141602d7a9fc1fb030084fe8d60a09fc2e0a0a1e13f80144fe7d3f8027f5fe07013f804289fc03d00850af8a0e858451d18813f827f0381226c51513c40cfc16c4dfdddb0b000057e0700e1d19110767fb0021b2969df830c81b3f06309360d9df830c81b7f184147028384867e5851c1420a2d0e13f9f4fe9fc000a077ce870050000058722 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p6 : Invalid 13 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000140800000a0800000444000000820000014100000281000000000000100000000c000000020000000100000000c0 12 4 :=
  (@query _ _ _ 12 _ 0 (by decide) (heap 5 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x156002e0119cdfdbf913033d03fe80243d2339bfb7f226060581802bf57e0afc57e0070000e17008ce6fedfc89819e81ff40122b001e919cdfdbf9130302c0c015fabf057e2bf003800071140a3c251c028f0947228048282414909fc004fe010a240d87c1457674481b0f828aecef6004050d0dfc08308485c1310b2ac99f8d0540e160d0dfc08308480a2e098849524cfc682a0709068b85818f05c2c0c78680b828362838701b141c38b8280e0e13f8040d81b15f81b0360afc057e02bf01870f49424a13d6620e024a13d6620e07a4a03e1b3e1b045ad6adc5ab722d60002 (by decide +kernel)) (heap 6 8 (by decide) (@Direct.sound 17 _ _ _ 8 _ 0x419726748081c9992021603905872721b1b12330009072192300900485df3a5c02436362466000a0e4324600a0050bbe74b802866071c84670001c8000c0858000000601b00d81b0d9c8720720720502 (by decide +kernel)) (heap 33 13 (by decide) (@Direct.sound 22 _ _ _ 13 _ 0x2e48e1328ac02006eb2166c4588d978c03a166c6362e11052a08889e1a52216c44f50303b221158ef1035440ce888aa20ee212131b76e4c04511b4400c8b0614233310112cdfc08819bf62bcbeb44d10a4438f05ecc9809bbe1390df188119cdfdbf844c24220cfc067e46612221c7c414067e07d9f800c8877ce31ccd72d14622fa819d259bf8b4a6884438f0506246737f6fe11309223ae4ee9c10b51037646eccc40429180180859112b4b4f376e40534f3c4440ec5c2a16c5c6a108420140000644661f5978cf685832008ea1222708e78a407b3babb11051882f65c404ddf3d05b143f71742cf80ac112604ee384513110598b4426ecb8808a26220f305c580e1080380327f00604fe00100000910a0560167211865a972010e402230c3423948581f3a07200c89b03550581fa4660645d87071576581837f6fe8417e91981a30001f2a18b0301ba0a8220f8051583a19f80090b684910077ce8700322 (by decide +kernel)) (heap 34 13 (by decide) p5 (heap 36 13 (by decide) p4 (heap 37 13 (by decide) (@Direct.sound 27 _ _ _ 13 _ 0x254583b24e32da162813bf2c2cd9dfbbf2cc2cb44758bc61b42cb8a877e7753bf77eae90b57e66741ddf97d0b37449a25c786948857113d42477e5859b3bf77e5985968a7f67e0c20bd9602288cffc0185941c8a6362d1168a64c20459084116484327054e00181b41fb2cc04a95a27fe11030b68391193bf3ba9dfbbf57485abf33ba0eefcba859ba2e91ef56858220108282c23ff01a12c9c69eb16061105622170000b11890afc3c144c5615f82c1c2bf15f8afc167c7cafc1644003e7c3e07cf8084fbbf57485802bf53783800ac9fc745050442414046f5f45030384818004040981bb484cb4f376e404b4f3c4440ceb37f5358587cdbb73101ecc809f652307a46737f6fe1130901030882888298d968bd11a68867d9bfa9ac2cedcc405ca046737f6fe11309223103174c4cd7664c042889e222168930b44727f67e46705ecb011426055839122029c046d092b4470a414700cfc067e46612221c7c414067e07d9f800c8801112d0527f0289fcf84df001913e7c015806c1c60b067e00245424980f8009061b8370c4255712ff005fe1b822122b897f86e005febfc3838a97f9612232ff25d41d18909fc0028014365fe6cbfc5fe6c6cbfc0a5fe38c241c9c5818e0f7cf7c327f008bfc0e8005224813f807b0021b0e05009fc020000104fe001221cf2073c873c807ce9c80b3a1c80522 (by decide +kernel)) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p7 : Invalid 14 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000028040000140800000a0800000444000000820000014100000281000000000000200000000c000000120000000100000000c0 8 0 :=
  (@Direct.sound 25 _ _ _ 8 _ 0x25db87e4a13ea3581976cb178c758368396262604ee36c10942278f6d8a2c2ac1e1f85a4257f9660e5db2c382948857111d4179f41012cafcb0754d617faff4201ce4166c72daff2c1cbb6c458e9459df9b0b05fed7a0e5969a0e6c697f95307372ed95c4050930b6623282fa044bfd7fa13a741d9bd16b2126c2cefcd8582ff6bd072cb4d07362ff2a0e0c6c24ddb74de5fed41c5db7b023291858048afd5f80736465164fe2ff00e6cdbb363b2ddf68fb623104b2bf2c1cecd8dbb0f0f6c404000bd9b0d83a16cfd4b605da6aa480976cd48fdd093e86eb012f6dc89c407926025db2e77e293797f853a0e59eba0e6c497f95307372ed977a044bfd7fa13a741d9bd16b2126c3b56433f2ad8bfc7b483976cecc4b01365cd42378f65fe5f41cbb65c082ebc2cc5d3bf149bcbfc29d072cf5d07363bc1c0e9097617f95e8384c2418d858bb62169bcbfda838bb6074291d0bfc1838024d8351495f81cb2bf00e6ce8b8d4cfcdba12489bd0fef03220e81d60244bfd7f9f00e7cf8720536626c1c7d60e246e10d8a8b011684a236746c580f273013953880876c05537474be0eb212563e5688bdf05a128855b1d012d9d01db36327657e583aa5fe1d07360afcb0705fe1d07360a36231b1a13f81d3f8070309fc0fda7f110124462e2c09fc0e6c4dd0afcb070d9df9b0b0009b16022ff5fe7c039b030e1c583bff67ebc2d5f8d0719fb3f276d7f9217f9fb5052e5b7db080f64202760104bfc741fb2ed845dad9677ebfd7fa32fa0eefd1bbf0065db1d63718ad071c244c2c041703e12c5c1160e595f960ea82c2ff5fe8403f2170136030494ffd9fad097fe0a1234ffd9fae84853ff2dea35818a5febfd197d075febfd4ac1fb4d541013677e8ddf8031c45db3752ff5fec560ebfcb0737176cb286c6680308d94d21050e158c843bf16d20604040055848080a120ce5050233f3a125e1749287fe0202bfd7fa12c1cd828705a2cbfda838bb638bcefc4b481abf2c1d5290bfc741d59a819b051b027f03868327f44053f89fc02060c9fc101f53fa303ed3fa1010804fe070b27f13f9f4fe27f00016018327f0085013f80736171d8560b822c1c2600008ad53bf77e8da8d492e56a8f4a84ac0477eefd1b51a925cad52b547a540ac0457e5838ac17045838762e00600022ff1216cbfc7c1451d5fe242d97f8f828a5fe740387439028 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p8 : Invalid 13 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008040000140800000a0800000444000000820000014100000281000000000000000000000c000000120000000100000000c0 12 0 :=
  (@query _ _ _ 12 _ 0 (by decide) (heap 4 8 (by decide) (@Direct.sound 22 _ _ _ 8 _ 0xab54efcb30b0b0809133f02e1213133bf2ea160877e5985b3f5e184973bf2fa165c282d2021f1f720b0bbd09f703220a888f804df048ed50007457eafc00a027f00e77b188be2640c17f81c0989b1901d1c8040481d032765b07c0c3e027f0012257d50752c2a8e8a409fc13f8043800002c0818004057f81490743d8bfc0e04256684a01080b3f67e987d612091300472720bfc0e044e4e2c1d7f8fa41c2c20228eccfdb41c787ae000808ac45af427dc0c5808002b01000101050f0bbe5beac000c0af8a0e858451d13f8213f809fc06040f45424a4f186a0207c367c36024a4f186a0207a2a096b66f719bdc4b58000e (by decide +kernel)) (heap 34 13 (by decide) (@Direct.sound 19 _ _ _ 13 _ 0x2efc9e57cbeb17d60ec978cb683f68fb62025df2e21b4155e0e6f1b7f03978be5c48478713a3f7a36c4b01c4fa6361e32da0e28884fe072a4fe27f039f245b58c8b6839782296a8b8362c72c4dc2f60c1604fe074427f03a7f270829234f1958c8e83812d14d892c4b453c68ceb14e2216514158c2ce29198991895160e3ee83814d892c4b4424b4a6bb253c511916d072f168a8d1168a6ed1f6c404b89696d92da2220a2cafdd838a4f89d02bf57ed53583abf57eec1c096b9260237084324657e2a0e2bf150715fabf4207031d804257eec1c30a1cafca838afd13b95fbb80e44a6d158f4f849782f54158f4f84978a6d05ea877e7af858a9df9ebe122a036c4b0136c4b011309fc0e4888 (by decide +kernel)) (heap 36 8 (by decide) p7 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p9 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000a0800000444000000820000014100000281000000000000000000000c000000020000000100000000c0 11 1 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 7 8 (by decide) (@Direct.sound 28 _ _ _ 8 _ 0x2581df830b0ec0e3277e0c2c000e33f2c24aec5c0cecec0e2235dc1d804d5d8eccfdd848066ec577cd99ff6032df3f76073b07099ac76073b002e003888d730dfdbfa1013d9d9d81cec5012ccfcb0954d61bfb7f42024ec0e0d122e67eec240f8fbb0380b000b17df3667fd80c64041f3b019d9d81c57e6d5f8afc00587ecdf676001c09d0361b0ec3b00ec5873b03828040d3f81052e2c762c0206060609add89fc48081819d814622eedbf92a404c47601007b01d8001ecec0e0667e0357e765c1fb13fa90108ec380a0376056a407b13f89013b00c0d5ff6983f69fd4808a1ebbb02b52022b116bb6fe0a901008ed0a4043b0aa404143c760004ecff601dabf0381d80c09d80003020a366b1b1a007d8030300357fd8b83926b1716001835f741d1b0ba3a767476000c381b032190ec3b00ec5870723bb1e3a0a86ec37d87cecf86cb765033b3b3b00bd819ececec02f6022ec02f61d8050032064000028702 (by decide +kernel)) (heap 34 12 (by decide) p8 (heap 36 12 (by decide) p6 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p10 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000a08000004440000008200000141000002810000000000000000000004000000020000000100000008c0 11 0 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 4 8 (by decide) (@Direct.sound 22 _ _ _ 8 _ 0x4b85476000b8d4361286fe0c2c00e1d0b47437f061600704d516039058006c240756836afd5f81b04897474dba0d87606c12243b28680c24ec1d80c2470286c060a395f80e0e0d01828d86ca068705e13e5c76030e988ed500440101d210d8a00ecec060d8e83a363a3a00307c801b1d0746c747401816e801d0057e64695f8000d5f990b1f68e807d5f9d00066cd81b0d81903207c3206415f800000afc00c80afc060cd9b03274e864320019048535b541935d54641180118018ea0017f9b5fe0901200024b0a0c9614645128000028912 (by decide +kernel)) (heap 32 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x29be00a6f3ff2a166e6f3ff2a166e1ff9d0b412d2190f50ffce85949690c87a8b422016898188326b493302895d2190ed0cc8625748643b45a5a5a0b0881122005a5a0b220f3d4b4f33ff7a16521e7a969e67fef42d24379ffb50b17379ffb50b170a2d00b44c1ad04f3b40ae9e66628879da0574f3332445a0169682c1e9107511d074eba75d0eba75d000a4400eba75d0eba75d05a541d54683a01c88 (by decide +kernel)) (heap 34 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x2295851704948175034e9440a62d00a776888910599f99051603e7d9f80522721f00a440c0267e0148837705089390f543ff47d614f581ac82bbf6a129c49ca88013bf6a129c48d49e993a2167445941b382a7861024e0a440d97f822217ac1d48474142e30b04efd6cb677e120e4464fad8288868820197820fd81442e4efd6cb677e120e44d96192c0d116082452ecd8280111047a743298a8877e04c1cd9618d8111059ac53bf6a065c43bf6a065c42cd62800361a3a1b0d0740e446677e742d98464677e76a160401c2c1477e542cdc3bf2bd0b0883931909170a0f9c81439007400a74ec0a060c84ec0a499999984646664646220e1b050a937ce40a007c00a06c3605164a00362c946c03a6d6cb600036006c038522 (by decide +kernel)) (heap 36 12 (by decide) (@Direct.sound 23 _ _ _ 12 _ 0x861418d87d6132b4d0bb4dad5ac5b036005a0a800015f829df950b570efc285b0a98f50002ff00287400e80708a6333c39c8508671566881dd4a12997f8bfcb2ff14248823158ce945180e4740c0b40420885c59823bc2d0954c5a57e8a06d115bb1919df9d8ecefcdcd07221daea12030bab0977e766fc8c2308e9df9b9a0e088958cd146363b3b0906111136b0ad93bf4e60e8c1c000024887335cb0a6b00939e40dc8239b6678e0127200922019d657ea6f071dfbda859841595f83529b25a193bf0a542c4672bf57e44c1415f9f071dfb5e858afc5a6f3bf0a742cb3d742c2c287f7cd95ff205003a0e9d1d15fabf028afd49e0e332bf0c3b295f80e0e2bf3d094c61dec987061f84b7628187b2bf3e0e7b642283dfa57eaa3b968f63d800fcafd5f8260a0e3f7cff2721a0160169682c015f81bf4afce80030e8fa0360afc0dfa57e7c0019d3a0743a06c0d8210d81b057e00002bf00dabf00120de836f46c57eafc0a44b42d0006836346c57e030d80cfc028522 (by decide +kernel)) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p11 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000308000004440000048200000141000002810000000000000000000004000000020000000100000008c0 11 0 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 3 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x453bf2a16dcefca85b70cfcb0914d8342c77e742d04861df9d0b5121800e001c110848433f5d09011000700e9d5fe02ff64bfc5fec85fe0bfc1201c0c597f8a1290e4dfc6a120c814820644a410001c19f9612037f1e84999a67eaa1207c05fe002c00e0070d007000e00ad0c806839e8e81b0568640341cf4740d9f0d9f0d8001c51f6c0283a400507480e28fb60381c00c18afc9c4e4657e440c57eafc361f15f9f0d9f7cfbe8cafc062bf15f8afd5f8afc060655f8afc57eafc57e030092bf57e009057e2bf0181b03219057e0afc004830e6b628326ba28c80c000c00775280007e9bf4060000cb0a0c9614642954a000028306 (by decide +kernel)) (heap 4 11 (by decide) (@Direct.sound 21 _ _ _ 11 _ 0x266a8b034741d00090586e104801c1280048005c0a7b05c4a7b02b0dc2090b4b41200700580b03674683602057eafc3600c183438053d80c1473d80c0c72bf01c1c1a03057b3d940d0181bd9eca0000880203a627bd41d213dca019e53d80b4125a5a0906c74741b1d074048d8e8e8363a0e80900a8b814b4173d968003806a773b8001ece4f672004801cb6d035d34000090d9af9a0d86c36000093a74e9d03769a4321d41a4321d45a001680006ed04890b7400e802bf3234afc0006afcc858fb47403eafce8003366c0d86c0c81903e190320afc0000057e0064057e03066cd8193a7436640e40c80306 (by decide +kernel)) (heap 10 11 (by decide) (@Direct.sound 21 _ _ _ 11 _ 0x81682a000057e086706433832bf02d02c2bf450afc14000024015f81bf4afce80030e8fa0360afc0dfa57e7c0019d3a0743a06c0d8210d81b057e00002bf00dabf00120c6836346c57e0305379ff950b37379ff950b370ffce85a09690c87a87fe742ca4b48643d45a01681935a4998144ae90c8768664312ba4321da2d00b4b416075d3ae875d3ae82d2a0eaa341d00e0 (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x4162a5635f35f158f8b86eb0ab0ac5a1a5cb090d4dfc9bf901b2cecac7c5cb758558562d0d2e5858a4d686c447c149ad0d9b4406a6fe4dfc8360a4d68129bf937f20360a6f3ff2a166e6f3ff2a166e1ff9d0b412d2190f50ffce85949690c87a8b402d0326b493302895d2190ed0cc8625748643b45a0169682c0eba75d0eba75d05a541d54683a01c32 (by decide +kernel)) (heap 36 11 (by decide) (@Direct.sound 27 _ _ _ 11 _ 0x5332f816369847015162849a9bfbe85b79bfbe85b795f99dd071a8d37f5d0b1b4351a6feba16368004930dc2090a45257e19109082e053dc105c4a7b8200012640c84c370824c80700399137aaa5a788b06527aaa5a788b0646c75328e8999843ad41d00323e39f5f1ba8b9eac0c2e7a77ebe341d1f1cfaf8dd45cf5606173d3bf5f1a0e8f8e7d846ea0e7af033e3e39f611ba839ebc0cf9677ec635f741d3a7afbcfaf85cf4efd8468f9677ec6361747ce81c83381eeb381ee8dd6e671d0060c0090495f80190162a5635f35f158f8b86eb0ab16ab01a5cb090d4dfc9bf90192cecac7c5cb758558562d0d2e5858a4d6864447c149ad0c994406a6fe4dfc8320a4d68129bf937f20320a6f3ff2a166e6f3ff2a166e1ff9d0b412d2190f50ffce85949690c87a8b402d0326b493302895d2190ed0cc8625748643b45a0169682c0eba75d0eba75d05a541d54683a01cc866a8b034741d000b0586e105801c1280058005c0a7b05c4a7b02b0dc20b0b4b41600700480903674683602057eafc3600c18 (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p12 : Invalid 11 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000308000004440000048200000141000002810000000000000000000004000000020000000100000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 3 1 (by decide) (@Direct.sound 23 _ _ _ 1 _ 0x2324be5ba4c02ba290a83962c77d2ae966ae8dcdc6c1109362c4849e8030c8a9ae875515d50c92e9632a70754e0eab94e3a007058521507f497a6455f6948541d48541d23213290a83a464c9652150748d8c814010b0e1c2859e80c0085811303950b03d038755f8073d03801c0b8b0a42a0fe92f4d8abed290a83a90a83a46c2652150748d9b2ca42a0e91b1b0b82858985bd0061e9e81bd08983bd0060a0f40e07a0702802121c385093d01801090226072a1207a070eabf00e7a0700380c309fc0e30c054443d01e81c0019e81c00602c1e81c3a220bc57e15073d03801c036064321e87a002c3801c0c8170b82bf0000480090e (by decide +kernel)) (heap 4 4 (by decide) (@Direct.sound 20 _ _ _ 4 _ 0x2abe6511902eabe6d11b0b80024000048090007a0a7b0f454f60b412007004809000c8002415f9757eafc00057e64057e03012001701624c81736170000000018312 (by decide +kernel)) (heap 32 11 (by decide) p11 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p13 : Invalid 12 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011000000248000004440000088200000141000006810000000000000800000004000000020000000100000000c0 11 2 :=
  (@Direct.sound 27 _ _ _ 11 _ 0x4b0742cb07237f3a742ce41bf9d3a16246d96859c8c9bf9d2a16007272326fe74a8581c81c9fe4039028bfcb092bd001800ce44437772cc046ee0e4db91ae4d8e50f2011a1db96602ecbfdd8481c8ac782801111e80c3a0e9d1d17faff01a23a08e80030d9b37efa1e80300019b9066e40f5bd503390b73eb3012def2016e7d66025bde4066e419b903d6f740ce43d0001873c8336006c39004839396ac2c706dc9b72726c6dc815c8e3050b1ef9effa09003706e1882aaf2e4e400dc110515e5c86e39e43838ab92c1444373726b9808dcc0003f400672725b9e51f2cc660965fe58486dc9b1c9b1b721e1e59808000f900917728f966025cbfdd8481de4622f89905067e09021d0361b0e43900e458910dc8d8e46c86393b0b0e43a0e9d1d17faff018cc1b381b303605cb504a02e5a8250d8114b9360604074e40672e8e9b741b0e40d82c59cf3cbb0c6c7e8606f9f0065c8319b6ec4a421ec2d80565b4b91ae136d6360647e867618d837cf8032e418f616c02b2da4cdb7625211c8d709b6b1b032cdd7625210f617402b2ea5c9b7b0ba015975266ebb12908e4d996b84eb58e865ae13ad63a1939e574723301e5980a10b601c0f9660285c8cfce40a0207035fe094301fe4020720516c0381f2cc050b919f9c8145d1c8cc0796602840207035fe0b4301fe402072050e4e8081352d37f00a8969885a6fe01511c9d01026a5a620392a0284d4b437f03a25a421686fe074472540509a9690839251803b6975d7a0d928c01db4baebd06d75f7a36bafbd1b00a1c8010a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p14 : Invalid 11 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248000004440000008200000141000006810000000000000000000004000000020000000100000000c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 2 0 (by decide) (@Direct.sound 25 _ _ _ 0 _ 0x7911809720cdc0eee433cf2190e9c9d0c8bce0e8bce0e8bce3a2f38e80720ce4e4e7900a05f93939e402801804c73c8050e4039060a77e542c5c3bf3a16821b01c800303000d108643007200030b1a0c963464e50c298e403872072070e0d8c80176c6c02e7207201c390f4bfa1e807393d02870e (by decide +kernel)) (heap 3 0 (by decide) (@Direct.sound 25 _ _ _ 0 _ 0x7911809720c0dceee433cf2190e9c9d0c8bce0e8bce0e8bce3a2f38e80720ce4e4e7900e05f93939e403800064c73c8070e4039060a77e542c5c03bf3a16821b1c800303000d1002190c7200030b1a0c963464e50c298e402872072050a0d8c80176c6c02e72072014390f4bfa1e805393d03850a (by decide +kernel)) (heap 4 2 (by decide) (@Direct.sound 26 _ _ _ 2 _ 0x4dd937640220a28c801051464e432640c8640e42e6ed9bb601105146c00828a367264b9b3606c361739e42c1a67ecfcff20b034cfd9f9fe4160583900a721cf201c8b01434dfce598082e393c259415723ac141a6fe72cc04050b8e4f0365055c8eb05003d01d8e4f9f3fc804002876393e7cff20100f400050390281738220a980b9c020a986bb4d2068283481a0a35da3904b9c11074c25ce01074c25da490341c1240d0712ed1c873c81c81559d06559d191ae537f6a16dc37f6a16dcd7280000e143d02fe81e9c81c02f21cf21c8070e7d005810a (by decide +kernel)) (heap 33 11 (by decide) (@Direct.sound 27 _ _ _ 11 _ 0x8a77eefd197d0be4b9dfbbf465f42f9e51f233012e1dfbbf465d42c10818236e79061fec04db9042063bf77e8cba858310305cf20c3f9809b1b720c40c0ae430829e800c02046e67e19f7ec24106e68010505c83414e402046e68010705c8341c3733f0cfbf61208e793fc81c00100f6e4660207b00bfc3906264145fe01007c81b90cbfc01f3c8401030172020a340003e40080b901071a060001f3ca1e40027a00301081f228dcf0000f91582b4cfc33efd84f3c8020235002303032d48041f9372cc410b00839bb9e40020000c06207c8a373c0003e432d4804179372cc410b00829bb9e40022b05699f867dfb09e79004046a00660600003e4ff2070a612b95fe00300393c2c05572ace0a04143c1d091e3905215090009c86c6c6617740d9b1b1985df0d81c80400377206ee40e40081c80140087207272090020f904be91d4be91d01e48121e0018000c08a8d86c6c360066dc800fd01f226006486c5c366f1ab00cbb90006232a39368ca8d876e4ec72763b07258481c801c82418 (by decide +kernel)) (heap 36 11 (by decide) p13 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p15 : Invalid 11 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218000004440000008200000141000002810000000000000400000004000000020000000100000000c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 2 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x1477d1df36005c477d1df3a642e170000170b8006c53bf6a16ce1dfb50b670d8a0000060000b16 (by decide +kernel)) (heap 3 0 (by decide) (@Direct.sound 20 _ _ _ 0 _ 0x1437cd84e13600005c437ce990c8f2d3819a054190b9384e864363c34e0668150192e170004602815f9b57eafcd81c0015f9957eafcc807019c6000181900058b00057e02c0162cc8170b80082500005000058b12 (by decide +kernel)) (heap 4 0 (by decide) (@Direct.sound 20 _ _ _ 0 _ 0x1437cd84e13600005c437ce990c8f2d3819a054190b9384e864363c34e0668150192e170004602815fabf36afcd8240015fabf32afcc809019c6000181900058b00057e02c0162cc8170b80082500005000058b0e (by decide +kernel)) (heap 5 0 (by decide) (@Direct.sound 18 _ _ _ 0 _ 0x132190b990c85cc8642e5c00001227f02802457eafcc80900389fc0a00715f9957e01c0028024038000009000e (by decide +kernel)) (heap 10 1 (by decide) (@Direct.sound 31 _ _ _ 1 _ 0x8d2bf160e12328b8d2bf160e12328b852bf02e173e7cbabf00babf2e2a362bf03c980e80357eafcb87930a8d8afc0e80357eafcbabfe4025c1a57e3c1c24650064547457e643c98c874018000600c81d57e0643aafc0c9f03a1d0000058300001990c8190c8171a57e2c1c246500640f2632a8e8afcc874018000600c8755f81903aafc0c9f03a1d0000058300001990c8190c8170ac99322bf00e8640c81d0c8190babf57e72010039015f8000afc17f9d5fe03390080afc17f9d5fe03057e007201039008afd5ff201015f990005805c057e64016017002eafd5f9c8033205c2e002bf000c80315f80064018000302 (by decide +kernel)) (heap 33 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0x44fe0305042869bfb7f4200b08dc50d37f005a7f07828257e2bf1a303610d384834dfdbfa10058427f018282146e2869bf802d3f83c1412bf15f8d181b0869c1c00859a77ed77051626fe00b0010b00277ed77051621669bf802c0042c052f2f7a00c0b0080816010106899df9f071e91d3104cefcf838f4868e988095df62212025a27b41d2577d8884809689ed0749ed1d27b474ec0601b0093f80142ca0a083b06f09bf8d884a7f018282099bfa88fe90719fb33333f3119070060137f1b10957e9838392b150090703dccccdfdc47fc8386c2c04d7d683a9b0ad1f3bd80c3b06f09bf8d883a7f018282099bfa88fe90919fb33333f31190700d8049fc00a16d050400c026fe3620eafd309072562a0121207b9999bfb88ff9090d85809afad0753615a3e77b018261c983724ec1435c674d63a06c7261306e49d8286b8ce9ac740d9ae33e6b1f0d9ae33e6b1f0d872721c80439390390080720c1b54efddfa36a165c4b436c877eefd1b50b2e21b54b436c805374ec6060110b175d53ba06cec65374180442c5d754ee81b5d7d4ef86d75f53be1b0061b0321904fe09fc04fe0302 (by decide +kernel)) (heap 34 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x20efddf82c077eefc1602bf36f848afcdbe0e02d3474efddf8ee681820e9dfbbf1dcd0304b4d0bcbde803000000c0040c0720010000030010301c80041d46cefc390103677e1c8083a80e800ce4000225ca77ed42c1d90efda8583b24b9401118a1258d109bd10327b2084de88193d918a1258d015904841494f06e0e95904841494f06e0e86e3a1b8e800c3e1b3e1b0e802b4821082b28d9d00569042105651b009c4e08d297b6350327481a8193a44694bdb0162c360643209fc13f8027f1607b33d9d8000b000162c0800000900e000b02 (by decide +kernel)) (heap 37 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x11183a13f80142ca0a441b035537f5b10909092267e0c44cfc88907001bfad884abf57e840e8c01f2a18b050a80881ba19fb3f3e02c3e0fbe74121b035537f5b10709072267e0c44cfc889070460e84fe0050b68291000dfd6c41d5fabf42094600f950c5828540374110cfd9f9f0161f7ce9f0070d93f87f782910744cdfcc4b590724740a9012267ecfcf80b3e7c3b018744cdfcc4b5907246c9fc3fbc14883a054809133f67e7c059f3e1d80c36a899df97a60e5e24662099df97a60e5e236a9198803905800640cabf15f86c32afc36193a190cabf057e000003057e0041a7f13fa7f013f82c0b375d894843d85d006cba9766dec2e80365d499baec4a423b36659b6ec4a421ec2d80365b4bb1d86363f43037cf8032ec28d709b6b1b032f616c01b2da4cdb7625211d83f433b0c6c1be7c01976146b84db58d8196b84eb58e865ae13ad63a193bececc8081352d37f0068969885a6fe00d11d9901026a5a6205d1d8c407b6202842d80705ed880a17633f3b018081c155f81d0c07fb0081d80c5b00e0bdb10142ec67e7603174763101ed880a10081c155f8250c07fb0081d80cec880a10d4b437f05a25a421686fe0b45d9101421a969083b251805b6975d7a0d928c02db4baebd06d75f7a36bafbd1b0061d80106 (by decide +kernel)) (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p16 : Invalid 11 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208000004440000008200000141000002810000000000000000000004000000020000000100000000c0 10 6 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 8 (by decide) p15 (heap 6 8 (by decide) p14 (heap 8 0 (by decide) p12 (heap 32 11 (by decide) p10 (heap 35 11 (by decide) p9 (heap 36 11 (by decide) p3 (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p17 : Invalid 14 6 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020000028100000140800000a04000004440000008200000141000002810000200000001000000008000000060000000100000000c0 13 22 :=
  (@Direct.sound 27 _ _ _ 13 _ 0x4b191b685aa1dfbbf6a6169a258b1a166e04eb84efdab4efddf990b77e0c2ddf9c985914689b8983832bf095f8c414995f8901221d911d0b0333f0a1227f0284cfcb0967e58486894180936841cdc4120497f8779fb0713197fbbf0d83aff02d074fe005097faff000ebfc003868a67fe5460e27f02842eb0757e220a2a0e2e0e1a22690b1b0c446df16f8b1b7d3012d0421025a0908180062c3bf7a6162c2c1164275c277ed5a77eefcc85bbf0616efce4c2c887b36858561460e32d2b16062c220acb250d095fabf693505226c3111911059a1e6816032bf67e060a1832bf0857e0051df1cafc00644f9f0067e0024b95804c1c607044240f8002428ec41770260ad81a12bf02a3442ec8400a69d8309fc0a133f7612cfce848688260ae9ace3aee100c20a9a23b8bb37f565859f3405f460028303162803050b0908858d8d9a0493f89fc021318984fe0508f7c4c9fc02441449ed26298b8e22ec5c7065fe0704bfd7f81c887b33f3e127b642283dfa67eca6b969b66d800b954cfcf6b0b19fa93c24e667e18d6533f01c2467e7a1698c3ed930e0c6f0864fe08087ef9f0cafd5f828006638803224ed0d5d090fb2e805304f10357424bf2d2766807b0ed11c81014c64c60c9fd10809210657eafc22240d76388141819106ac036839e4bc42e8161bfab2c2c10dfce9b9a0040c1760d033a0b27d7c0c0e0889e08009d3784cfc4cc27d018182e8968374d00c911d341f19223a68f834381a1c000418a57e095f8afc15f80557eafd5f80141a00305045c33f019f800c2277077015d09652ff0ee5fe6e6107000ee12ba124a5fe1dc1dcbfcdcc20e00bfdb9b8d4bfcd848765fe765fe0fac1cec25fe2ff3b1d97f83fb073b097f8bfd7f81828765fe1d97faff6fa83800055fe0772ff5fe742d7f81dcbfd7f9d09188731332ff3a12383ef9f7c327f008bfc310d074310d074310d1d0c4347400244ec38050d138a77e9fcb90305a680609dfa7f2e40c0527f013f8043a00044fe0122770050488e79169a3df201401439e43bc9c80122 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p18 : Invalid 14 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000028100000140800000a04000004440000008200000141000002810000000000003000000008000000060000000100000000c0 13 6 :=
  (@Direct.sound 28 _ _ _ 13 _ 0x8e4e3ab0b4c2c98d87130e077e085b7f3212005033bf5fe270b6febfc4a12193f820212ff2cbfd509222909611491a1130e04c84661982811c1d8277e76342fb4fe01011aefb000244913105cc077283b20c0c3aea0e5e2366fedfdbfa32ea1239bfa980cdfdbf8dfcfda83b7f150909bfb7f6fe8404b7f6fe84b096fe2a12448c052ff77e05070420a1987065feefc560edfd7f854253f805097faff0bac1d7f800722019344882327045bf9b1b37f1bf810a1032208b210822c90864e0a9c000569df83585f60c3bc809b1b0806a0e440178cb800184a22e11861a10afd60645583209885910ce000cc0e15f840afc00021400015f80488525a0fa13e525a427d9f9f09000706c30104c92ff350c1c509838c0e0050b0667e34244fe05099f9612cfcb090d11d62718ad097fe185a7f220a345d87942d34550677e3bf3e069a21a238716125e1646944bc6cdfdbfb7f465f424737f73019bfb7f1bf9fb5076fe3a12137f6fedfd08096fedfd09612dfc742488b270657e12bf0882932bf520244b81f0962e08b09006e411b4468d48b8309fc0a133f7612cfca848689b0f196d092c2818a4a010514dfdbfa9584a7f4f5c20adfdbfa32fa126debbf5607e81030af5dfad81857a5bb47d8c40471177cdd4dfdbfb1584b7f2c24dc5df2c24b1aa008030a595521050e198c8401b41406d05020405090a3083831df9f032f0bb494dfdbfa12c24f410508ab34250260a0841412260480c00828060a853f8dfc1214257e2bf06fe090a0982aef96f93000048800bfc574ab1eb1b8c5685b7f5fe884826ffeb7f006dfc7d2120ba020a060a09adcfa0d0103053a29a857054949012a107693bf6a123c5ba2d640c79cdfcba848040ba4c5c9fdbd70828105477b366fedfd1975090620bd830ee20208dbb02bb0c2060c414e869620ee2063cc04a3a0474702f400616d0305d242c74b944b42c5badfd8ac240b75bf9613caff07ec0410580da0a740a4dd006682a9806d052dd01b09a507c6c66947c143814382b0904c14d860850877e00357eafc30d0502800018040c08406058280000e077c0583022437f02142067be802cbcdfdbfa12c257f85d60e0350704151704c40d2bd0b4170300c1422762c564fe8d60bea7f0eb03049fd7f80513fa3582aff020e5c280d202593f85dea7f27ec0cc4051893f81401ec027f13f8253f80140ccfc4fe5c253faff00bd80108ec380c0527f03bc153faff00a27f19fa7f4c253faff560bea7f0eb03143d727f03bc145622d7a9fc9fb030084fe8d60a09fc2e0a0a1e13f80144fe7d3f8027f67e09013f804289fc03d00850af8a0e858451d18813f827f048122 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p19 : Invalid 13 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000140800000a04000004440000008200000141000002810000000000001000000008000000060000000100000000c0 12 8 :=
  (@query _ _ _ 12 _ 0 (by decide) (heap 5 8 (by decide) (@Direct.sound 21 _ _ _ 8 _ 0x136012ff000e165070401d83784dfc6c42c8890b04379bfb7f04c0cf5999bd3119090137f1b10b67e984832b1503008f80143dccfe6fedfc130303606006be341d0d8468f9d4fe010ec1bc26fe3621244484821bcdfdbf826067acccde988c8486c025fe001c2da0e08004dfc6c4259fa6160cac540c023e0050f733f9bfb7f04c0c0d81801af8d0743611a3e753f8045fe3b0c1c102869bfa16fe00c21a3714dfc0180606080067e309060d37f42dfc0184bfc5618382050d1b8a6fe00c0303040033f18583059a77edf507162009bf8030040c77edf5071621668026fe00c0103014bcbdc8010af8060615f00c0c1a2677e7c247a474c4133bf3e123d21a3a6200527f4feb25a0a5a07341d0527f4feb25a0a5a07341d0734741cd1d13f804130e4cafd5fb4857ed26a0a1ae33a6b1d0363930995fabf690afda4d41435c674d63a06cd719f358f86cd719f358f86c15f8afc15f81415f8afc057e050057e048dd3b19180540c1d748ee81b3b188dd4601503075d23ba06c75f23be1b1d7c8ef86c002 (by decide +kernel)) (heap 6 8 (by decide) (@Direct.sound 19 _ _ _ 8 _ 0x4d8b82ae5bd71404080ae53d71404b850720b0e4e4371b1cc19070546f040143b1c9c8141c8648c9ccc24e4e40a26beb41d4d8568f9de40a722ff061010c1837210f340cd00c1c8004140e0df0e4160afcdabf15f800b0bc9cf2072090a (by decide +kernel)) (heap 10 8 (by decide) (@Direct.sound 25 _ _ _ 8 _ 0x13657e6cefddfa32ea17e81de06afc18641412bf15f9b1b3bf77e8cba85fa07781abf06190504afc0a57e1841c77eefd197d0b57e5cefddfa32fa16afd5fa357e014b8500940406a02720004377a19f703041b9a15ffa7c828257e010341c12bf0dcd0affd3e41412bf0dde867dc0c10040d0904afd5f9f57e0700500f657ed4140f6015fabf0ec15fb13206004028afc30657eaffb000840c04afc6801070200002afc0257e340c0084810000157eafd0abf00a72000457fe81de0628dcf0000157e2b05695fabf0105f433ee06350afc0a0c140cb5257eaffd2e414dcb31042cafc3c829b95fabf00a0000115ffa077818a373c000055f865a92bf57fe9720a6e598821657e1e414dcafd5f8051582b4afd5f8082fa19f7031a857e05060a0000055f81f57e070a61495ff62bf0020afcd0b0154afd59c1c282878018f0afc14950300a2bf0d8d8cc2ee81b3636330bbe1b015f81400372bf0372bf015f805015f801c0282bf015fabf0060140abf04be91d4be91d01e4815fa43c00103d008506141b06146c3b2bf3b0afcec7615f8581802bf057e00302 (by decide +kernel)) (heap 33 8 (by decide) (@Direct.sound 21 _ _ _ 8 _ 0x16a15c152504042840cb1b0f196d0b2e2c6c29ed9703e12c7c11e1605f099f9b0a311772bfc9d6026239009b04c2066e364580808008942eb03f4dcc206240b6e6483db0aba7cf36c0dcd002160bb0081a1608dcbfc33efd83823becff6070004d80f91d02160433010a4200046fe0bf4dcc2064d502d95c206afc0cda1136cb1d2b84b628db9840db5dd60ae8ab61d212d8a360a77eb85b3f133090606012b1500b0b36031b0c04c6c195878cf858f25b34e41b02042ee6f5fe760208e4026c5605330114384becfd9f8615848026602241b614a63603012ffbc7b0702531b03b0c02c1058008010357e2bf15f82bf00a1ee420103060417b18621030615f8050f42bf03aafc15f8050b8068130504cfc067e003058a04c1405881831502c00a5fe001c541c10740009de4e4008 (by decide +kernel)) (heap 34 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x42cee0ed750b3b2646ee103ba942d1a2736ccf1c195f82016afc88283060f667e7c24f6c84507bf4cfd94f72d3ecfb00373a99f9ef61633f527849cccfc31eca67e03848cfcf42d3187fb261c18fe10c9fc1010fdf3e195fabf05000cc71006446616b20ec82c482432c9f5b07420cefcc838b450805c4061f81309365868bb8066304efcc83bb961688b8d13b18809710335822209991998464646464662121b0703064227f03924df15f9101cf801c883c930f3b40ae9e6462c879da0574f323264260d882c4c71006440ef51d3104401002d8a3a42004fe27f0087650d01859d83b01858e052d9df879031ccfc0709069df879035b2d940d0e03c27c384fe0116c741d5b1d1d000ad8e83ab63a3a00122 (by decide +kernel)) (heap 36 13 (by decide) p18 (heap 37 13 (by decide) p17 (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p20 : Invalid 14 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001010000028080000140800000a04000004440000008200000141000002810000000000002000000018000000060000000100000000c0 13 6 :=
  (@query _ _ _ 13 _ 0 (by decide) (heap 5 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x116684877e7e12241e805108cc42c58a1df9f848f94050dfc00a000504877e7e16241e805059a4233109162877e7e163e501437f002800141670dfc0c1430b386fe060a180030818061030c3c2ac031e15601861bf80153f8027f008515f800afc0e14000a00054be91d4be91d03e1e48123e1e000e (by decide +kernel)) (heap 9 8 (by decide) (@Direct.sound 21 _ _ _ 8 _ 0x859ff9617ea7f07581821ff96165ca93f86f382964fe285dee69fc18182008127f0280bd804fe27f002a7f002898c9fc00a9fd7f805ec0021058024fe1de70513f864febfc6c17d4fe0eb03142e793f8779c142b256bdcd3f83030084ff980c1413f8014543c27f00289fcfa7f004fecfc0e027f008513f807a010a9fcea7f1409fcd27f67e070003850af8a0e858451d11804fe09fc4fe0902 (by decide +kernel)) (heap 33 14 (by decide) (@Direct.sound 22 _ _ _ 14 _ 0x100cefd9f8181868962c685f6760b0d13446b09df80818efcfc2d31a239bf9d86fe162819d84766fe37f002b7f06fedfcec7c0c89d870d138a03090011105d864a023494430ae8f613bf01031df9f85a634472569ee1e0ec0616396c06123804efc040c8863b12f5c6e12b1d4848360d10ca42ba828a1c25177eefc32d030175051288667fc81deb01146e799f8001432d499f81819b964288580c0cdccfd9f801c560ad33f67e0083f219f7ec044a015ca0a0000567e7d9f81c2185267e9fc67e050019f8216033f5129281872276134a0f9d8cd28f8287028702d314660981850a10efddf865a06afc00a09030210181606050000503e060946260160c08d7687b00084346e29bf83cb09ec00209bf8ac309040277eefc08c068c1c20615f0030122 (by decide +kernel)) (heap 36 14 (by decide) (@Direct.sound 26 _ _ _ 14 _ 0xa63010199f8193f8014219f82467e0b67e00767e0070d126169a2eddf824603d81301ec128808688484ffce4b85abf392a0a2c3442078216560ad3bf77e0084bbf57e0612efc15184911c160497f8779fb0713197f81283aff6fe1b074fe005097faff000ebfc003868891d2421123a49080600bd80a02380376efc023013b019d177d80a03df61822021a219528795878cd848e53008c1470677e2564253f8014277eefc30b4255f8005013050002a9854815090d10c4c2a25032906c345ffb3f03030d11a3479002020d10c287028bff1681828861b19a50141846ca69484143814381421ff8b40d5f834142820c2009850c08b387fe0650702232808f09311010d124a1cb00182868865632d2bf6fe63a82b7f46b0923c912bfe454142d34450b9e560ad3bf77e0084bbf57e0612efc1d1849103d1842473feac55a2b25695fb7fb5d415bfda3d84914ad27f223cc4106ca57e5aea0aa7440982ad09df80212afc002808c14380da903068a226099600182834430a6fe184b3f041cb2bf00aafc02abf028a1e68792740afd5f80515f8195f805095f80557e0155f8050c2872bf00a2bf095f9f57e00affb0080afc0e155f81e8042a585507d2c6a8f8afc90afc057e090e456c26d41107d6c66d47c14381438330d0853013698215219f8007efb0c0901260f5942c22060420300b0103e06025389805810a (by decide +kernel)) (heap 37 14 (by decide) (@Direct.sound 23 _ _ _ 14 _ 0x154a3753ff7fec490b7fe5859ba25c38716160762809dcbbecea2021a258dd4ffdffb1242dff96166e88b09695fb7f11d415bfa3584910570b2b19680da0e04da0e0d12c761c060297fb7f068382105033bf5fe170b5fedfc560e9fc0284bfd7f85d60ebfc0039104590841164843a7064e0028e00c7603ed3f804056bb3b3c297d800122282f6592d6425d1e9dfa92c2d09df401840c77e7e063e506884c688677ea4b0b399df8efcfc0c34428c1a2443063516fe761bf858a067611d9bf8dfc00adfc1bfb7f3b1f032224b490844969242060028d00819d8ec22201021e35601bd1288b92c95a57edfed35056ff68f61244100c34257e05226402ea0a44061267e3400848933f0002824cfc6818010b1267e000567ecfd0801c67e18333f67e9fc00a12bf000a00050002b3f0220901003911e6819a01857edfc0c143060cafc215f801437c72bf0019119223b683e324476d1f06870343800a (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p21 : Invalid 14 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001002000028080000140800000a04000004440000008200000141000002810000000000000000000018000000060000002100000000c0 13 0 :=
  (@Direct.sound 27 _ _ _ 13 _ 0x419578c0dff8d0b5fedfd5838dfdbf97bacfc517c375fff29858182f3eab01143d772077ac04e8a2cb09aa360236e103f5aee062c47429c8f4005018083105ec51b9eec000bd8004e80e9240f04ffcc849510ffcb18cb5267e060606066e5bd6bb818b11d2b143ba58c8510ff6e8b387bb741203035b74b058c502610b28a420a1c23114857e0da4144888006d07050342438ca0604cb520103ecdcb31042c02066eefb0009d6fed77031621648020010767e0073a3fe99ec15a101e8c20e299f8020e3bbcaff27ec079f46c0450b9ee433efd809d060a8801ba0a2815ea0aa6e80850b6c96360ad0afc44147c1001d5f80703001d5fabfe5105092c5c0d6148c8cafc02874d0b37f06fedfcee3e17efadfc07858bfc2eb07001073b3c292280a00002857c00c042637a1c2060537f06fedfcee3e13d864a022c752120d8699f9f67e070861499fa7f19f8140067e08580cfd44a4a061c2be00602117fcb3d82b52039194057fb7f5b07e57f83ac0450b9e5fe19f7ec1cf8aec05011df162a08e51ac04500cc154df0575ff562ad1592b5cdebfdec057fde3d83a14ad7684798820d95cde3d80a9e10e91841b297fde3d83a9c859ba0b055a92ff000fd80a022c894826580c8ca022c5400014088a56d82c6c55a1f349fc14140020014fe064febfc1054ffe8e061058b89ac2979793f80513f9d4fe2813f9a4fecfc0e00070a440140467e7852f90bac0451d342cdfc6ffe80f09f43d3bbd3e1205000005098cdfc28c0c0a67e1d083fa1e9dde9f09163a90906c35d9fec0e14c2176afc00a007678580aaed59c0c081603010982ad099f8020fc800106444c132c0746107060a0000a0afceabf140afc12bfec0200010a000522 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p22 : Invalid 13 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000140800000a04000004440000008200000141000002810000000000000000000018000000060000000100000000c0 12 0 :=
  (@query _ _ _ 12 _ 0 (by decide) (heap 6 8 (by decide) (@Direct.sound 26 _ _ _ 8 _ 0x2ab93636362636390095c8004e40272226c68e402e83900888f4061bc25b91414b72a9414e793ef9f7cb720539028997f9c820eafce428296e4505246c5c4c5c8993bf1509e4009c87201e4b4079250104efc742792e39e42472012c21e477e0902727f900e5bf8240e40a043b721fc25b9141464042139019c9784f971c814e495cf2b25a025a27b41d2573cac96809689ed0749ed1d27b474e40a0a5fe183abf0414b2ff39041d5f9c8505e4008a1e68792741c80079037237f00611c814e40fc800430a1dc8004e42e4ff201cb7f0181c8140f20003020a12e4d003f407c8180192e4b000c4b0aa0fa58d51f392472072070a08ca8368ca8d9cf24dc93072072070a (by decide +kernel)) (heap 33 13 (by decide) p21 (heap 34 13 (by decide) (@Direct.sound 22 _ _ _ 13 _ 0x2efc5d57c3db07b62e5e300e838741c7be1c4ed04c78b9bf9d091e97c394c26561e3360e28493f9a13f81d7f81d3f9f0428d91636342bf03abf00e0b741b071f0a8db1341b07c4c57f81f1003845eca60309fc0e0857e076fe0d14520d8b1cb136885aa6bf46689723071d582a0624b0a068f66513a21c53a41b070d838344318c91ea2c4b91868860e838712d1dd23b04007221b346cdde9f090f01ed8366ef4f84878d9a03db0a60309fc0e0857e07003913d46b03531614cfcc820e00d202599f8007e40008a16163dcc060604a606021d00e0df04fe09ec05215070020667e25641fb00084a677e050606399fb3f0c2507e40008624a1cb2b0f09d070dea35818a77e050606a63657b980c0d4e530701942120a1ca615215d2540c0b08a0f858c51f13f8213f809fc06044afaa0ea58551d098057e0afd5f8030e97d23a97d23a07c3c90091f0f00042be283a16114746982200bc001c310c7100018122 (by decide +kernel)) (heap 36 13 (by decide) p20 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p23 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048800000a04000004440000008200000941000002810000000000000000000008000000060000000100000000c0 8 0 :=
  (@Direct.sound 29 _ _ _ 8 _ 0x2581df830b3b1a808c9df830b03beda2690119f961250aefb15013b3b00080d5760bb3b0ec00f7d8e81770760105763b33f76121d800439bb0fdf1c7fb3b0d0071dd9d95160e760e02c76480170769071102e60537f6fe8404f6761d8001408599f9612a82c37f6fe8404f61501068d1733f76121d9d837f048103b4c02c9058048ec141cecec3b0021e8ec0f721028383022bd8c35283831d8010ef61d8010e600161fbe38ff6761a00e32390c09be5476033b1b1d0746c747400a766fb3b001604d8d8cc2ee81b3636330bbe1b03b008006eec0ddd81d80103b0018010ec0ecec0e00428987260dd93b030d719d358e81b1c984c1bb276061ae33a6b1d0366b8cf9ac7c366b8cf9ac7c361d9d876010ecec0ec0201d85153ff2c2cb8b3ff2c2fb6fe2bc80820b01b40cec501021776dff13901047601017b01d8001ecec00226333f007d81301ec4fe640420082dd875979013b0ddb7f35e407b4fe3202285cf761d65e4042b256bb6ff8bc808047662f2021d8001150f1d80013b3fd8076afc0a0760302760000c08295b60b1b15687c9760c04001f600c0c003ed3faa03d84162e26b0a5656ec009d9dec50764bb57e05000281051b02c6c6801f600c0c00d148162e2c00312bea8ecea58551d0983b03b3b03830366c0d86c0c9d3a0743a1903b00876010005616bb1c8082d76390105600ececec3b03b0021df676760760760042f63376440cddd8d8df61bec3e767c363df1efb376033b3b3b013d819ececec05f600605d8027b0ecec0606c0c8643b0ec0048702 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p24 : Invalid 12 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041800000a04000004440000008200000141000002810000000000000800000008000000060000000100000000c0 8 0 :=
  (@Direct.sound 28 _ _ _ 8 _ 0x8542437f021420e1704c42528142065e6fedfd09617e85c0c14206097f85a128b8482437f021420e0545c131074a05081979bfb7f42585fa170305081825fe1684a2e0e0bb43bf3e0e5e4a6fedfd096162ff0a8083bf3e0e5e176929bfb7f425858bfc140414026020060272000140802c0af40062a06082e0681bfbc9e840c133f019f801c0616286fe723a1030b0b0a83a9fc4fe014e80050b81a06fef27a10304cfc067e007005815e800c540c100c2c50dfce4742061616150753f89fc029d000a353bf3206ee5829df9903772cd414027f13fa7f013f82c0f6025f48ea5f48e80f24090f001400281059c0bfc9840430b3817f861010c0074610b03a308586561e13a16ac3c2742c30bfc007d80014082cd090efcfc1c086fedfc0c0c005c40458a1df9f838f94050000105fe00104877e7e120437f6fe06060b3400b8808b143bf3f091f280a000020bfc0027200014080081abf0105f42e062858e9a6fe0dfdbf9d8f83800818140000010582ad495f8082fa003164484132c01841458a82e0b2842c098cbfc384240a6fe0dfdbf9d8f83abf0105163a90106c34cfc0fb3f038530a4cff9067e01067e48580cfd44a4a0e0c0b060672779141c9ae59f80c000604000080081abf0105f42e0628e9a166fe0dfdbf9dc7c240040c0a00000084c65fe1c20e0537f06fedfcee3e12afc041458ea4041b0d33f03ecfc0e14c2933fe419f80419f9216033f51292838302c18182c156a4afc0417d0018b2242099600c20a2c541705942161c9de450726b967e03000181000020a16e8018f80063e16e812fa4752fa4740f8792048f87800a030a0d830a3627f4fe0c9fc1813f809fc0604366c0d86c0c9d3a0743a19015f81415f814001585a57e350505a57e35050560057e2bf15f82bf015f805057eafc57e2bf015f80afc02814c9932636194c99326361900f42c37f0f070161bf878381e80537f120e9cb0dfc483a72c2800537f12129cb0dfc484a72c2803d0b0dfc3c240586fe1e1207a000f40214588ed91db0322c47748ee86402869bf8350b01a6fe0d42c028000c4060000302 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p25 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000a04000004440000008200000141000002810000000000000000000008000000060000000100000000c0 11 1 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 4 8 (by decide) p24 (heap 7 8 (by decide) p23 (heap 35 12 (by decide) p22 (heap 36 12 (by decide) p19 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p26 : Invalid 13 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000140100000a04000004440000008200000141000002810000000000000000000010000000060000000100000008c0 12 0 :=
  (@Direct.sound 25 _ _ _ 12 _ 0x59f8bb62ed87b62ed938b051627a8d48db604b8b85828f6c582d16daa1ed8b0a366b1b1a00bc805363df5f1b1f370d8ddaced840c900723a0af907ed5b680b4d8d8d951b0d8029b760054fe05ecd826131f18b014509766802a7f02f66c133f1755b0f6c1ed8028f6d78cb80028713b4131e2e5fe741c7a5b0e146c0b1b1a00bc8053603640143887b63db3628c88e2d816d68c98b66c0147c2d91b128d8a8daab4a99f8907361e3119030ea56964b2aa0cc6967548cb4c8b4c8d188c8189b59f89075200a01436b41c640cc8ad360f0886d356ad00500a1bb4028a8dad356a7f02da014d9d48b8028b0eb2b4b800a6c152bf5b2bf420a52bf420aafd0828acb657eafc0a226cafc0a695fa105742bf39053257e84155fbc8281995fa1051209857e84155fa105015f8144cafc0a4913257e84155fa1051596572bf15fac0c57e841552bf420aafd5c34495fa1052c2bf420a2a056242bf390515fa10515f81415fabf02817a9df99093724014dc3bf32126e54efcc849b800a6e77e6424dc905ea0028005002805000a9fc0a014225e5bd0715f2f2cbc69cb160adfdbfa36a0e1df2e4c3c65c5828a0200a14bfc029f24155e01b4de31602870be5c480786d3a3f7a26b4b07b4f86d6162c143c1d13c512d09aec858b050f16e88c116ea66fedfd1b5072e21b44b436c8e8f613018028200abfc1c20a416a8b835ac72b4dc28c3c756162c14396ea6b495a5ba1e346756871d4b2aa0ac6967548cb488b4a8b0719030e9ad25696e80851657e841453a04fa95fa10557eafd5fb49a828195fa105095fa1050c2872bf420a2bf4485a57e84142e188648cafd0828afd0828afd0abf02886432bf02813682f54161df9f032f09802920b0efcf819782f541368f4f858507a7c0c29ccec14cc6c140886d527160a2e77ef42c5c109c5828b8daa77ef42c5c10efda858b9dfb50b170a0028f916b116b13e4034340000504c0600a08d9a366e77e7c1c3c07b60d9b9df9f070f1b3407b60028014b59fda7db092d67f69f6c1c2d35687569b064569b5a00c3119032d356864569b5a00c3ab4d831190300282bf36afc57e002c280522 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p27 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040900000a04000004440000008200000141000002810000000000000000000008000000060000000100000008c0 8 0 :=
  (@Direct.sound 27 _ _ _ 8 _ 0x154efda9859b877e726160b05051dfbd30b16161df9c985ac8067e58495e800c5c0c1df1c1d81c44d84ec699f9d09741ef8580a19bd0185a5a075d69685060e0425a0e8425a0e8425a3a10968e80500a264cafc00a2428292058480d42609326fe2a13e800c0000028cfcb0957e05a4155178486fe3a122c94141a24cfca8496177cb7c58002835f741d1b0ba3a727472001448ee2d00b4b40e33002d803e003002d2d0380d8e83a363a3a0144654766d1951b0edd9d8ecec760ecb0703b003b03851374ec66601507175d13ba06cec61375980541c5d744ee81b5d7c4ef86d75f13be1b00a0a57e0414b00cd031300da06595f8017d0018a161601809bfe23d8481098740cfc0485050061be383b038199f80357e0505084c0ae5031cafd5f860a0be800c31250e58784580a1806e818a057a81898d94dff11ec244e130000c14384c2242b242828961541f4b1aa3e7648ec0ec120c4afaa393a9615474260e40e4e412152fa4752fa4740f8792048f8780062a36b4d003b4b7d01da26b495a583a917003163d45697000c006257d501ee0ea58551d04c14800a0000005060afc0657e840cdcafc6c6d5f86d5f87c57e7c363df1efab2bf018afc57e2bf15f80d5f81957e2bf15f8afc06afc00c095f80255f82bf15f80c0d8190c82bf057e00241855613b6276c00cab09dd13ba1904a1a6fe0d42c069bf8350b04a00b40e000070a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p28 : Invalid 12 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000a04000004440000008200000141000002810000000000000000000000000000060000000100000008c0 11 0 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 3 8 (by decide) p27 (heap 35 12 (by decide) p26 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p29 : Invalid 14 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810000008080000300100000304000004440000048200000141000002810000000000002000000010000000060000000100000008c0 13 1 :=
  (@Direct.sound 26 _ _ _ 13 _ 0x8a12d3ff7b0b7731b205a16cb90e82886d3ff7b0b3282507484006d0b655a8e889584e157e841509687085b6816abf420a1937847739003a0a2a014efd57d7faff55f1cac090b7f469848a8398ccabe0e54a84f52c0dd3d9f4e42916abf420a8dbf8242d6fe071326461e0eafd0828c4dfc641d91944064c8efd187839979237a0e4c241cc8190b40b5bf81cc802dc2ff54bfc5fea805b85fee43a0a2ff00e01c327300070f9dbe38efb340031b7cabb059916000e1b3bbfcb7f0587f90599030d21065fe01c038645cf2bf77e23a82abfe45414537f57e0d09328805293165cc02ca44595202db47fe5aafd08286472a5427a960600657effcc75051a72724fd4ffc9071bf9d096a6fedd096f37f6fe1a12dfc6da12dfcd5a12ee32c6d37f7e848ca1646e27332b2e66fe36d09656426d2b150b22d9526fe6ad092ac82b21042bf39054203ff241cb55fa1050ca32a244c28ca898490a1c1224dfc284922948542438127fe5096feb4684990320efccbc91bd090323bf24242d06fe2c05992437f730b7f726fee4e8038900e64146c9b1b1aec04809030094524d8b8b0024c8a366b1b1ae4048090300957fc8a82926b1716004990eabf420a1774721d056fe75272b023aa8eb3f469839d39ba66eaa5fea805b85fee43a0a7448edd19fa34c1ceac751132bf420a1d29bfa34c25257e8414547473025c07512646330b7f1a12a8e8993230f0b57e8414626fe320ec80562d57e84141187858016f855d81cf9c81c321c99ffbd42d04e63affdea1682731d1c2bf058e3a9bac864336934c87cdcf85c8f438467a1c8c58612d338819d190cda1f373e1c59e7e6c2e47a1c233d0e46ac30d799c40ce90fdfa1682f8afc163bec7a190cdaf9e8708cf43918b0c25a671030dc588fe787cdcf02a997d4af82e997d683b0fdfa1682f8afc163bec7a190cdaf9e8708cf4391ab0c35e671030dc43f9ec59e7e68154cbea57c174cbeb41d467375cdd54beee2e5d6f0f9b9f1e2cf3f36372e86e2c47f3c3e6e78154cc2a584174cc2b474dc43f9ec59e7e68154cc2a584174cc2b4746201c9bf837684b30e4cfc1bb41d32749a0ecc0e4361c99f8db41c6c0e4dfc6da12361c86c0c022060033f5e838d8681bfaf4246c03f3638e21f30b1a07be3df5eec060ae0eab83abcae3a00030a02b16abf420a0993230f0957e84146267e3212c918784800dbe55d82c3fc82c4c9918785abf420a3133f19096402b16abf420a08c3c2c002df2aec121fe412398522d57e84146fedfc7086858e6148b55fa1051bf8e16fe1a12002c04801c038ca0613cb1031d37f5a0eb28184f2c40c74dfd683a2d075bfad1d6feb4745a3a00532 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p30 : Invalid 13 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000100100000304000004440000048200000141000002810000000000000000000010000000060000000100000008c0 11 1032 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 4 12 (by decide) (@Direct.sound 23 _ _ _ 12 _ 0x101252ff5fe0024143bf0930b1dfb530b570091df84985a08077ef4c2d595867e58396abf42afc0aed69d05067e741dd089b39d91bbf04abf79051d2377e0901bfda09071df6545819ef9db90285a0dfed049688819f9f8380109683a421683a10968e9085a3a0051b3d0746cf47400a720503062cbfc50757e001511264009325fe6838029cc02ca4005a37f136abf028009057858a7213c009024cfca839601bfab0b7f54dfd52c0243bb5af4140f80f402467e5838168dfc48486feac2dfd537f54b0090e024067e7e0e0000168141afba3b3a3617474360ec03bec061d2bea83a9615474e4c8e4003851cdd0b18180440c5d75cee81b0b19cdd06011031ceeaeba06d75f73be1b73bebaf86c00a (by decide +kernel)) (heap 32 13 (by decide) (@Direct.sound 21 _ _ _ 13 _ 0x452d84c6cad8ec241209cc31d9565a225b5a016add615cac2b169a152c0edb40c0a8cda560ad2bf7ff69a82abf2d3505324805193164c8c9c85632259575a003ff39093239b9232a731cc2e6e63770a32a7385dad7fe5aea1264e6735a723a2e0b5b030a0e4c4ad3e123ebad2c4859df93093ecfc5839f1cdc9195399e6173731bb8519539c2ed6bff2d7507327339ad793d1705ad81850b59f970b3f770dafa0e049ad465c1c320efddf970bb86d7d0bb4077e5c2efddc36be84da0f67b5afa0e2ce03c382d581ace03c382d58199076b5eba0a1263219b52b4465c2d19709322104cafcb4d414c87337ad77192d6568126b5197090195f96ba82910e66f5aee16701e1c16ac0cc8 (by decide +kernel)) (heap 36 13 (by decide) p29 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p31 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000304000004440000048200000141000002810000000000000000000008000000060000000100000008c0 11 0 :=
  (@Direct.sound 28 _ _ _ 11 _ 0x450efc24c2c77ed4c2d5c007297faff000e01c77e126168201dfbd30b56560b40e5aafd0abf02bb5a7414113673b2377e0757ef20a3a67e7425d08ddf81c06ff681c1c77d9516067be76e40a222d0b406ff681c2d0380109683a109683a10968e8425a3a0051b3d0746cf47400a720503062cbfc50957e001511264007325fe6848029cc02ca4005a37f0f6abf028007057858a7213c007024cfca849601bfab0b7f54dfd52c01c4bb5af4143e03d001c2d038168dfc38486feac2dfd537f54b0071201c02d03800005a0506bee8ece8d85d1d0d83b00efb01894afaa0ea58551d39323900121473742c60601103175d73ba06c2c67374180440c5d75cee81b5d7dcef86d75f73be1b0028295f894414b37f06b0973362c2cb1f2ff3c2d5f800554e801809bfe23d8481398565602d03daafc0a33f67e7c0721d0500e0667ecfd1801d5f8d510509ccefc72559848e5febfc003abf57e986a0a9850e730b902be4e828dfc1ac2453bf1c976612e636537fc47b09739cc1c2654818494ac3c2ec5415306c5a1681c62b4129ec3b5a7414067e07026fae0b406257d50752c2a8e81ce033072000e1d81df6000c2a57d50752c2a8e9cb30720720242a5f48ea5f48e9d003a07cbc90247cbc007014ffd6c2cdcb67feb61682730acb6b4000f6805b6da06b55f969a8292014721595d6805a5a0b0262657e1ad1e41549cce614953bf03abf3905000e0afcb5d414c9dd6bd81df81c002d0596da16da01c06a07c6b6db43c60e72e80f8d6db6878c1ce5d06a108750874b40a0afc0657e840cdcafc6c6d5f86d5f87c57e7c363df1efab2bf018afc57e2bf15f80d5f81957e2bf15f8afc06afc00c095f80255f82bf15f80c0d8190c82bf057e00241855673b6e76c0cab39dd73ba190018cc4943437f1183940d0dfc460e50c6624a00ec06000030a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p32 : Invalid 12 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000304000004440000048200000141000002810000000000000000000000000000060000000100000008c0 11 0 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 3 11 (by decide) p31 (heap 10 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0xaa57eb657e8414a57e84155fa1051596cafd5f81444d95f814d2bf420ae857e720a64afd082abf79050332bf420a24130afd082abf420a02bf028995f81492264afd082abf420a2b2cae57e2bf5818afd082aa57e84155fab86892bf420a5857e8414540ac4857e720a2bf420a2bf0282bf57e05051657e841453a04fa95fa10557eafd5fb49a828195fa105095fa1050c2872bf420a2bf4485a57e84142e188648cafd0828afd0828afd0abf02886432bf0282bf36afc57e002c28 (by decide +kernel)) (heap 32 12 (by decide) (@Direct.sound 22 _ _ _ 12 _ 0x2296c2636d6c76120904e618edab2d112dad005bac2b958562d342a581db6da060546ed2b05695fbffb5d4155f96ba829b24028c98b6646de42b1912dabad001ff9c849b1cdc9195399e6173731bb8519539c2ed6bff2d7509327339ad793d1705ad818507262569f091f5d696242cefc9849f6fe2c1cf8e6e48ca9cc730b9b98ddc28ca9ce176b5ff96ba8399399cd69c8e8b82d6c0c2837f2e16feee1b5f41ed024d6a32e0e1b077eefcb85dc36be85da03bf2e177eee1b5f426d07b3dad7d0716701e1c16ac0d6701e1c16ac0cd83b5af5d050931b0dda95a232e168cb849b1082657e5aea0a64399bd6bb8d96b2b40935a8cb8480cafcb4d414887337ad770b380f0e0b56066c2e (by decide +kernel)) (heap 35 11 (by decide) p30 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p33 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000304000004440000048200000141000002810000000000000000000000000000060000000100000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 3 2 (by decide) (@Direct.sound 24 _ _ _ 2 _ 0x4dba35d0000980640cb1d15d0dcee018cdfc3a42c2c4848196ba51b7c6be1d328e0ea383a9c8e3a00031ce0b2c6026c41903157da26c41903c491909c6248c993264b8c491b8320281bf81c1c28580dfc0ee20072a1600afd5f80313f8240bb9c16d8c04d8832062afb44d88320789236138c491b366cd9718923706c2e001d87688448000380a06fe07070a12037f03b8801ca84802bf57e00c4fe0b00c19332c03298c1e8057e0afd5f8000c4fe27f05831803b0c2031c4036064321d876001c18000c0d64b01735b2c1700000e01c015f9757e2bf00e00030e (by decide +kernel)) (heap 32 11 (by decide) p32 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p34 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204000004440000008200000141000002810000000000000000000000000000060000000100000000c0 10 2 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 8 0 (by decide) p33 (heap 32 11 (by decide) p28 (heap 35 11 (by decide) p25 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p35 : Invalid 13 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000110800000202000004440000088200000141000002810000000000001000000008000000020000000500000000c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 5 12 (by decide) (@Direct.sound 21 _ _ _ 12 _ 0x2040333f0487361192020c00007600111ba2c1d33f048b4dfc74240087c3fd8070d81b21286fe2a1252bf3ed85800013b008b448b2ff2c1c038380df0483afbd0747617a3e77b0488800017faff4207000503a3a3e8e8e83e747d01d6aa803a680580010000058139002 (by decide +kernel)) (heap 6 12 (by decide) (@Direct.sound 23 _ _ _ 12 _ 0x551b72ec40793900233f2c24a465ae50f2007913013976203c810159073c810139003c889b727a03c91db919fbb09746dc9d010e4f40797602b27a390b80f26c0467e742465ca1e400f213010331ab95d101e4d880b4e11c9b29b95d10167e09e4d80a9f4721701e4488081c8101e4c880ac80ccbfc4ed07290263943c801e426020720044dcf2ec4053727200793944c8d8db936020e3c0c3c0c0d8db94a4c07939003c8cfcb09e551b7266603c838f03e400834499fbb092cd591b726404b1c9a17266602cfc127234573c99010e3943c82e4021bf950901bff20503c801393fc801390203caa0394a4c04564b935cafb936020133726c0597287905c80437f3a12037fe40a079130100eb15cb56b90203cf27c042239391010e4008a86b544867e5424e42602720043937c9c8000b000162c0f26f9390006079002 (by decide +kernel)) (heap 8 12 (by decide) (@Direct.sound 24 _ _ _ 12 _ 0x12c0efc18587a0119f961257a2e0e3277e0c2c00021e807d1118ee0f40662f47667eec240137a3bbe2ccffdf40e5be6ef4027a0e18c7a01137a2231cc37f6fe8404fa001c0010f403e9e8e06599f9612a98c37f6fe84049e8041a245ccfdd84817177a0100600163fbe2ccffdf40e32420f9e81cf4f4027a6fd3d00020ce81b0d87a1e807a2c0f26f939001604f402 (by decide +kernel)) (heap 32 13 (by decide) (@Direct.sound 17 _ _ _ 13 _ 0xc3f2794ceb6409d42c990f515e80367649865916370990311d649052392ff5395927d659dfaeb20aaec809081938c5090f6bd01ab8592704ba82ed04e14201210357a44df21138df55d2faae97d3819dfaeb20a4f112ea6d54c2841923cc479ba1504c0d596156c2cbfcb070447924144e26065471742ff1d07007be3df2f00532299df9d09210efca84970a77e5424b80063bf3a1222530bfcb0714840039d9d8245244290bfc741c03a77d0f597a7ac8f43d0380332 (by decide +kernel)) (heap 36 12 (by decide) (@Direct.sound 15 _ _ _ 12 _ 0x818784ac5e20656c09103262b67700b15b0ec2cd5b1a2b336c1b626098d85617cde13e1bbe1b1edd8d9a8597185d009682e8071168ec1c24e9ec120dae8062d00b3a000006d39a0058178180101a1027f0a1011010461b010680fc0c4fe4800020004158a8584000c1301d8013b0008 (by decide +kernel)) (heap 37 13 (by decide) (@Direct.sound 19 _ _ _ 13 _ 0x9ec7d3183195ac899ff9db22ff36c95b01b6510132c8e4ffced90c84abf32ded2d3465efa0b0345904c6c295b62ad0f9a4fe1a0a001000a7f32ad91912b22b196858b47be82d1642551b64310642c0c816ead04c7838905dd37a22e2a8049d248a081500c4041582a36100030cba36c87709593592b08756c6443f3d3b2b643b584055f808c822b2b01f4ecdf916475197a2c0d1640d959615d9c808b76310115d98809d9d8243b86bb220201d9d801320a77e5427b2e1df9d093131bbec020a80ec03df600132 (by decide +kernel)) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p36 : Invalid 13 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000110800000202000004440000088200000141000002810000000000000000000018000000020000000500000000c0 12 0 :=
  (@Direct.sound 28 _ _ _ 12 _ 0xa6161d710316c8b6cd898b93193fbff0414187d1c0cdc2ca406dd142c9adb373f45b60742c1f63698d8594022db1eda7b444e32a42242c40cd958ec891dc54809d1b549c706ec23b65d88cc04006760136b4c2d044024d81bb086530bbec02220783631a604206c49e40abc251b602e1035a32234db570478904702af0957236d1b633f25d41c38ac2411c6c23913c70240c9937a00308b6941c9667e15070018240c6c1f0526d8efc0a0d41d1812064db24a2192280de800308644a5101933f0a83800cf81e8009360a7fe585a7f31052e2cffcb0bf5bf8708182637a27f040c0da0e158b7a18f60028441deb7f27181888f4067a000cf403e8199f807f44fe8c0f93d26021014c6f40ef081fa27f040c2b0ef4143c177a5809eb7f0e103f53fa303e7d5c0450f1de81de1030580b5eb7f071818047aac6061e85c6067a7fd00f790081e80419e801e8041a57d50752c2a8e8a41e87a010e0ae4b724809b73c92202592dc81e07c8eb97602f60db913301e4d8080102e44cc07912202aae4901046c38f881f2000f9003c81b91301e7939310308db947ca6901e4725b93943c801e41438d48db97602383c0ce490115ca3e534808881f3ca69013637572480f21103371b7222067a07fd3d0058002c182207c9a1727ee5d880f26e1c781f264404dc38f8819c90ba1c78184b976e4dcc041b8b97602084019c9dd42207c8440cdc09dc6e499809b83e00c12d2ff13941cee188644dc84c04e42602727f9002090761f0315c9d120ec3e062b93bc8010d94b4efc1867d094fe0c60a6c2d0e0d9df830cea12afc5440c702838284fe48304440cf4ffa1e8030d8a2a0788004fe0b6257eeed85800013b0087464110cfd9f9f00e177ce97003000005810ade6c9c7d60e246e1088889011684a23a7444480f671013b51980877405537474be0eb212563e5688bdf05a128855b1d012e9d01dd3a32365fe583aa67e1d073a0bfcb07067e1d073a0a36631b1a3d03fa01c0c7a07e7d130124c62e2c1e81c13742ff2c1c3657e6c2c002444808cfd9f9f00e152423ab79d1faabc8af24040d791caf360b28a08c6167148cbc88bc889138fba0e04d04b5d91011b80219232ff150717f8a838bfd7fa103957fe7ad859a9ff9eb6126a022bc90122bc9012a179b1901d1d8040481d032361b07c143e07a00244afaa0ea58551d1483d0f4021c00001604a8 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p37 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010800000202000004440000088200000141000002810000000000000000000008000000020000000500000000c0 11 4 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 4 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0xad3474efddf8ee682820e9dfbbf1dcd0504b4d0bcbc9fc0280efddf82c077eefc1602ff36f848bfcdbe0e00060020600000ec0020180081800003b00083a8d9df8760206cefc3b0107501d0029d800044b14efda8593b21dfb50b2764962802231424b1a2137a20a4f64109bd10527b231424b1a02b209081929e2dc1d2b209081929e2dc1d2dc74b71d00287c367c361d02569042103651b3a04ad2084206ca3601389c11a52f6c6a0a4e90350527488d297b602c586c0c8643d0f403d1607933c9c8000b000162c0800000900e000b02 (by decide +kernel)) (heap 9 10 (by decide) (@Direct.sound 18 _ _ _ 10 _ 0x40000c0027f3b0020193f840340286800081b0180023200213f81400827f004fe0501484fe278c144fe00010e8000c00089fcd8190c800344476000006000302 (by decide +kernel)) (heap 35 12 (by decide) p36 (heap 36 10 (by decide) p35 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p38 : Invalid 13 4 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080800001104000002020000044400000882000001410000028100000000000000000000100000000a0000000500000000c0 10 0 :=
  (@Direct.sound 27 _ _ _ 10 _ 0x5527f020427f322c560472480990dc46551301016b02392404c8b0327f01604fe64299b20d903040c1632269d87a32ab02392404c801a24784f86891c004010004390099068d8d08fc4c18081b90084d1724809cf20106420818365082461be8410306c8d151a19dc92022b924040d9bccb46b02392404c80020e4021b20c15681b20cc4053f836c83cac801110332040808fa6a80cbe84004440cc9903168d98d90319325400400b03320340060009905762dd96022bb2c04ec29a2e8ecb0103b0081bb0084d1765809d83765808aecb010d76580876010ec0265082064208180601600288a800288162a0e40200400990b7cd128b010f469bfb50716f8bf0ad8434533c2160adfde820edfde820e1f1d05832ce068908d2384c444480997228160210c62c048c0421220101010acfd7c1c58c850699fb5071619fb507160d0efcfee858efcfee848160a160a1917dd5ae868a67742c0d9fb5641d9fbd641ce8051034ac62e8b01086316024602109110888083053ff3dba163ff3dba12058185819d19fb1da0e642206cfd90701f4211030b46c0581800432dfd741c5828741606fec3683990882b7f6c1c07d0844142d1b0160a00100099157a6de820657a081fa08180c6defa031136f4066bd040dd1e8606397a181fa18180e6f4303120663d0c0fd0c0c0f407e89bd019244cbd040fd040c310c5de8013d040d57a081fa5c344bd040cb1e82062a02c48f43033d3c0cf4061efa030516f410314e80785e8207e801037a081fa08185e82061850ef41033d080b5e86060e188648de86067a1819e86067a18187a6fd3d00020c2861654004599f9e0eafc640d50881a12202001189d033f5d0700008186843f0381c01c17ce87040044c0042361838726fe3507006000467e7838dfc7a0e1d89a67eaa0e00041f4220a001001ea0002726f939001604008 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p39 : Invalid 12 3 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104000002020000044400000882000001410000028100000000000000000000000000000a0000000500000000c0 11 0 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 3 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0xaa0022c50c2ccfcf095fe320aa88890111050008e86219fae84800044c0042361838726fe350900a000467e7848dfc7a121d79a67eaa120004030d087e0700e0382f9d0e08008fa1103000800f500013b37d9d800b02004677a4e4e320226f7d0d87cf4f86c37a1073d3d3df400819f4f4f7d002032f7d0021e80100320640000281060640c80000b02 (by decide +kernel)) (heap 9 10 (by decide) (@Direct.sound 26 _ _ _ 10 _ 0x1549fcd93f820a527f04153f820a0b1b27f4fe0511364fe05349fc1057427f2c14724fe582a7f2c1407327f2c14481984fe582a7f2c1404fe054fe264fe052489927f04153f820a18962e4fe0044fe082aa4fe082a7f2e1a249fc1052c27f041454058909fcb0513f960a27f02827f4fe0505164fe0828a7403ca4fe082a7f002064fe082a7f041424fe0828614393f820a27f080b49fcb05070c432464fe58289fcb0513f8e0a27f1c1413f9b4fe27f0002144fe4e272311013327f4fe1b0f89fcf86c327f08389fc4fe27f4fe0040ca7f13f89fd3f80100927f4fe00413f801003206400001810a (by decide +kernel)) (heap 35 10 (by decide) p38 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p40 : Invalid 14 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000810000008080000300100000302000004440000048200000141000002810000000000002000000010000000020000000500000008c0 13 1 :=
  (@Direct.sound 26 _ _ _ 13 _ 0x11405a06c8169ff9d85bb9ad9721d0300da06cab51d012b006d3ff3b0b32a25074a409c2afd081a12d0e10b6d02d57e840c326f08ee7200740c54029dfaafaff5feabe39581216fe8d3091506639857c1ca9501ea582ba7b1e948722d57e840d1b7f0485adfc0e264c8c3c1d5fa103189bf8c839232880c991dfa30f0732f246f41c984839903216816b7f039906e005fea97f8bfd50dc00bfdc8740c5fe01c038645800386caeff6dfc161fec1664e6000e1f3b7c772726800a36f95720b32061a520cbfc038070c839e57eefc4750357fd8a818a6feafc1a1264102ca445952025293165cc05b68ffcb55fa1030c8e54a80f52c1400cafdff98ea06341fa9c9c9ff920e37f3a12d4dfdba12de6fedfc3425bf8ab425bf9db424dc649b4ac562c836549bf8ab424ab231b4dfdfa12328591b89cccacb99bf9db42595902c8410afd581a101ff920e5aafd0818651951226146544c24850e09126fe1424914a42a121c093ff284b7f5a3424c819077e65e48de848191df921216837f1602cc921bfb985bfb937f727401c4807320a366b1b1aec048090300957fd8a81926b171600499146c8b1b1ae40480903009052458b8b0024c8755fa1030774721d036fe75272b023aa8eb3f469839d3374e6e8a5fea86e005fee43a067448edd19fa34c1ceac751132bf42061d29bfa34c25257e840c54740b9cc007512646330b7f1a12a8e8993230f0b57e840c626fe320e495802d57e840c118785801f3b0396f855c81c321c99ff9d42d44e63affcea16a2731d1c2bf058e3a9bac8e4736935c87ddcf85c8f438467a1c8c58612d338829d391cda1f773e1bd9e7e6c2e47a1c233d0e46ac30d799c414e90fcfa16a2f8afc163bec7a391cdaf9e8708cf43918b0c25a671050dc578fe787ddcf02a997d4af82e997d683b0fcfa16a2f8afc163bec7a391cdaf9e8708cf4391ab0c35e671050dc43f9ebd9e7e68154cbea57c174cbeb41d467375cdd54beedee5d6f0fbb9f1decf3f36372e86e2bc7f3c3eee78154cc2a584174cc2b474dc43f9ebd9e7e68154cc2a584174cc2b4746201c9bf877684b30e4cfc3bb41d3274ba0ecc0e4761c99f9db41cec0e4dfceda12761c8ec0c0220a0033f5e839d8e81bfaf424ec03f35f7de1f30b3a0fbe7df5ee40a0ae0eab83abcae3a000506ac016abf42060993230f0957e840c6267e321249187848007fb058dbe55c82c4c9918785abf42063133f190924ac016abf420608c3c2c003fd8242df2ae412290e62d57e840c6fedfc7086858a4398b55fa1031bf8e16fe1a12002c04801c038ca0613cb1053d37f5a0eb28184f2c414f4dfd683a2d075bfad1d6feb4745a3a00332 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p41 : Invalid 13 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000100100000302000004440000048200000141000002810000000000000000000010000000020000000500000008c0 11 1032 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 4 12 (by decide) (@Direct.sound 23 _ _ _ 12 _ 0x809297faff00120a77ed4c2c5c3bf2930b0048efde985ab2b0efca4c2d44033f2c1cb55fa157e0376b4e81833f3a0ee844d9cec8ddf8255fab030d2377e0901bfda090f7cedd80c772725458285a0dfed049688819f9f8380109683a421683a10968e9085a3a0033b018d8e83a363a3a00303062cbfc50757e000c11264009325fe68380b290129cc005a37f136abf018009057858a0f390009024cfca839601bfab0b7f54dfd52c0243bb5af40c0f80f402467e5838168dfc48486feac2dfd537f54b0090e024067e7e0e00001680c4afaa0ea58551d3b323b000e0c6bee8e4e8d85d1d0d8390393902871cdd2b1818044145d75cee81b2b19cdd06011051ceeaeba06d75f73be1b73bebaf86c006 (by decide +kernel)) (heap 32 13 (by decide) (@Direct.sound 21 _ _ _ 13 _ 0x452d8446c8d95968086c74504824e61aecda0168dd615cac2b169a152c16db40c0a8cda1602d2bf7ff69a81abf2d3503324958c89645c398c98b26464e45a003ff39093239f9232a731cc2e7e63770a32a7385dad7fe5a6a1264e6735a723a2e0b5b05060e4c4ad3e123ebad2c4859df93093ecfc5839f1cfc9195399e6173f31bb8519539c2ed6bff2d3507327339ad793d1705ad82830b59f970b3f770da7a0e049ad465c1c320efddf970bb86d3d0bb4077e5c2efddc369e84da0f67b5a7a0e0ce03c382d5828ce03c382d58299076b5eba061263219b52b4465c2d19709322104cafcb4d40cc87337ad37192d6568126b5197090195f96ba81910e66f5a6e06701e1c16ac14c8 (by decide +kernel)) (heap 36 13 (by decide) p40 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p42 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000302000004440000048200000141000002810000000000000000000008000000020000000500000008c0 11 0 :=
  (@Direct.sound 28 _ _ _ 11 _ 0x114efda9858b877e52616001ca5febfc0038071dfbd30b56561df94985a8802d0396abf42afc06ed69d03044d9cec8ddf81d5fab030d33f3a12e846efc0e037fb40e1ef9dbb018ee4e4a8b05111685a037fb40e1681c0084b41d084b41d084b474212d1d0019d80c6c741d1b1d1d0018183165fe284abf000608932003992ff342405948094e6002d1bf87b55f80c00382bc2c5079c800381267e5424b00dfd585bfaa6fea9600e25dad7a061f01e800e1681c0b46fe1c2437f5616fea9bfaa58038900e01681c00002d01895f541d4b0aa3a766476002418d7dd1c9d1b0ba3a1b07207272051239ba56303008828baeb9dd03656339ba0c0220a2ebae7740daebee77c36bafb9df0d800c14afc4a20659bfa3584b99b161658f97f9e16afc0018a740acac030137fbc7b09027301681ed57e0319fb3f3e0390e818070333f67e8c00eafc6a88184e677e392a8c2472ff5fe001d5fabf0c35030c2873985c815f2740c24a561e1762a0619bfa35848a77e392e8c25cc6ca6ff78f612e7398384ca9050362d0b40e315a094f61dad3a06033f03806fae0b40a257d50752c2a8e9db30760760241a57d50752c2a8e81ce033072000e1c8727200141a5f48ea5f48e9d003a07c3c90247c3c007014ffc6c2cdc36561b3ff1b0b09398b4000f6805b6da06b55f969a819256170e63916805a5a0b0262657e1ad1e40c49495399cc3bf03abf3903000e0afcb5d40cc9dd69d81df81c002d0596da16da01c06a078eb6db43d60e72e80f1d6db687ac1ce5d06a108750874b4060afc0657e8414dcafc6c6d5f86d5f87c57e7c363df1efab2bf028afc57e2bf15f8155f81957e2bf15f8afc0aafc00c095f80255f82bf15f8140d8190c82bf057e00242835673b6e76c0cab39dd73ba190007c2c943437f1183940d0dfc460e503e164a00e40a0000506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p43 : Invalid 12 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000302000004440000048200000141000002810000000000000000000000000000020000000500000008c0 11 0 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 3 11 (by decide) p42 (heap 10 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0xaa57e3657e58194afd081abf2c0c561b2bf57e03113657e0334afcb03742bf160664afd081abf160606657e840c482615fa10357e840c057e03132bf019244c95fa10357e840c56585cafc57eb0515f9606a95fa10357e2e1a24afcb032c2bf42062a02c4857e2c0c57e840c57e03057eafc060a2cafd0818a7401f52bf4206afd5fabf693503032bf2c0c257e840c30a1cafcb0315f8202d2bf42060e188648cafd0818afd0818afd0abf01886432bf0182bf36afc57e002c18 (by decide +kernel)) (heap 32 12 (by decide) (@Direct.sound 22 _ _ _ 12 _ 0x2296c2236c6cacb404363a282412730d76ed001bac2b958562d342a582db6da060546ed0b01695fbffb5d40d5f96ba819b24ac644b62e1cc64c5b3236f22d001ff9c849b1cfc9195399e6173f31bb8519539c2ed6bff2d3509327339ad793d1705ad828307262569f091f5d696242cefc9849f6fe2c1cf8e7e48ca9cc730b9f98ddc28ca9ce176b5ff969a8399399cd69c8e8b82d6c141837f2e16feee1b4f41ed024d6a32e0e1b077eefcb85dc369e85da03bf2e177eee1b4f426d07b3dad3d0706701e1c16ac146701e1c16ac14d83b5af5d030931b0dda95a232e168cb849b1082657e5aea0664399bd69b8d96b2b40935a8cb8480cafcb4d40c887337ad3703380f0e0b560a6c2e (by decide +kernel)) (heap 35 11 (by decide) p41 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p44 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000302000004440000048200000141000002810000000000000000000000000000020000000500000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 3 1 (by decide) (@Direct.sound 24 _ _ _ 1 _ 0x4dba75d00009806414b1d15d0dcee01acdfcba42c2c4848196ba51b7cebe1d328e0ea383a9c8e3a00051ce0b2d60262f1905157da262f1905bc91909c5e48c993264b8bc91b8320281bf81c1c28580dfc0ee20072a1600afd5f8053d048177382db58098bc641455f6898bc6416f246c271792366cd9b2e2f246e0d85c00390e51089000070140dfc0e0e142406fe077100395090057eafc029e82c03064cdb00ca6b07a015f82bf57e00053d3d05835803b0d202fbc036064321c872001c2800141d65b01775b6c1700000e01c015f9757e2bf00e00050e (by decide +kernel)) (heap 32 11 (by decide) p43 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p45 : Invalid 11 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000004440000008a00000141000002810000000000000000000001000000020000000500000000c0 10 0 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x10b03ac0b0020a2ff048b42a121f00012000010000008188c362301d005fe02ff048053a0004771805fe0900000000207600105652b384b001857e0900e867e0243dd4fe1f00315a2f4b9c40cb0a56e800489fcea7f1409fcd27f5fe090004853c740601900117f8243a19f8092f34ad7de2ff048c57ab11ff8fd71d002403a1dc0090f59e503340d49215030016030001002e0220e074017f80bfc12014568bd4a206cc9c0db58000021d9bec9065d37d8506fb03b000160528d85b60002ff02813b33d876067b003b15f80c000280760240819000000000060414efca85ab877e142d854c7a80017f80140e81d001818b2ff14251082330da000800d80cfc0285050b0a1294f1694eed107cfb3f00a7c028199f8050963c84646a4f4c09382a306c341d361a3a00c164a00362c946c03a6d6cb60000d81b001850d6d5064d7551904601180063a8005fe6d7f82404800092c283258519144a00000a24481f3a1e970fa3d03f4e9eb33b8ddebb8012064e81d0cfbeaf077ef4efbeaf077ef4efbeaf077effbeaf077effa77d0060ee1f4b87db4f40c0b5dc3e970fb6be818066d0c968190005800b03d01205c770fa5c3edafa0603b87d2e1f6d3d03b4037686cb40d85cf401200240f40581eb3260dea6003d00480016da07be99f40181902e6c2e07a02403d0f448903c88c04b90eee3707219e790c874e4e8645e70745e70745e71d179c740390e727273c80302fc9c9cf200c04c18039e40187201c87053bf2a162e1df9d0b010d80e400381800e88030180390003858d064b1a32720614c7201439039028506c6400bb6360173903900a1c87a5fd0f4029c9e80c285024e136006f9b0000b84e13a190d85a22e903340a80c97037ce990c85a22e903340a832170b800230140afcdabf36afc06000afccabf32afc0180ce30001c0c8002c58002bf01600b16640b85c004128000280002c58902 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p46 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242000004440000008600000141000006810000000000000000000000000000030000000500000000c0 0 0 :=
  (@Direct.sound 30 _ _ _ 0 _ 0x589826260b90dc84cfd6839b39620f89903e45091ae405803360ba10ba11caa14efddff28859b44cfcdb5cb333c403206bfd50dc371cb132066ce5dfbbfe510b36c4c81a4c618c7273c8c8db3fe5307748989903361e95310c472051d98c76631d8e793b7c78066ce58990367e6d2e5dff28849b546f959b6297faa1b86e3962640cd81705c726d126e59fad07546ce413bfe510948d9be4a67fca60e97288d89b962640c9318631c9cf24c640cd9c8706631dbac63b7412044668382829f750223341c1414fba31be2824088cd7c3828286824723be8efa383ac6f8a09022335f0e0a0a1a091c8efa3be8e0e830a4e4731751cc5d4e3412391e147851c74446e191b99f8ab41c683737f156848d1b8640141b1c0146c700c70758e0eb398e3a0141b3f3a0ee844db935cf24c640c01652ffe4e405829df84848b9df84848b8058efc242404c61df8484a098c72728e683a8e683a8e68ea39a3a00f9006170dcf20243a08237201758808dc805d62396207899030706e42e7935fe4f889372efc284aaf80c29898c20c298c2c48989899389c82836a67e6e0a098ccfc74a0e6e0a098ccfc74a0e6e67e24283f2310c472c4c81f21de7914246b900e00c0c01c11600386f90cc4c818244c8012bff93901204662023311c802450783c009024cfca839639620f8990339e4393a07403900061c2ec4311cb13206310c472c4c819cf202c630c6391372c4c8192e7926320626e58990324c618c7273c93190311c1d050705054299f8d074141c14150a67e341d4e67e34759f8d1d006728a30054506ba341b451802a2835d1a0d86be346c35f1a3600cb9c8a77e12162e77e12162e00394bff93900e01c77e121602630efc242d04c6391136e4d33f3a12e8e79263206728e683a8e683a8e68ea39a3a00f90060662640c122640075ffc9c80702331011988e400e283c1e00381267e5424b1cb107c4c819cf21c9d03a01c800312228c015141ae8d06d14600a8a0d7468361af8d1b0d7c68d80305165ffc9c80714e818cc618cc63967fcf20c4c818070333fe7900e12ffe4e4038614394854244253180186425318028639e42be283a16114743400050697d23a97d23bc9cf20f24090f001c39061419061464e50c572dfca85871cb7f2a161dca18a00002830075e720179322337f0e16859000a641ae9425d16320140b00140b14178050bd2bc58c8b5e486c640537f2a120e00a0dfce84a1230014002e1600281628002de17a578b1b16bc90d8d85c14dfca8583802837f3a16848c005000306e4119083d0001601d21000005002e05c000038506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p47 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000004440000008600000141000002810000000000000000000000000000030000000500000000c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 0 (by decide) (@Direct.sound 24 _ _ _ 0 _ 0x26c96cd9ad9400853ff17f8d6d04840c77ecb68242060880192d81b156da465c0c331fb4db61b83a6e0e9b8e9b8e8032e1830021220655b15b0d92f9b6d9f9b8dc760ccfc2a424ec232e061b0ac0864e066c3e6db77eefc05856036062b0232e066cf9b6c140032708cb8180030c18308cb8180003006171500305400c00ed6922d247602e0564121030ac95b43270367ec8ec00cd8209081b3f65f05400c91d0e9b2a00601b067ecfc0585600325c3158119703157da465c0ed246c331bb4d8d9b5a48ec6c2e0a001938465c0c001860c18465c0c000180300cafc061801860c0183060f40074018030006560ac1e8001818ac01e830600b6d000181902e6c2e00000906 (by decide +kernel)) (heap 6 0 (by decide) p46 (heap 35 11 (by decide) (@Direct.sound 25 _ _ _ 11 _ 0x2a9df9b30b372bf1aaa0633f2c24a5fe2e0ea4a9df9285831df9b30b12161615f9f57e03152126f800c74d8019a67e7425d0cfce849c83b1383a61dc8081ccbfccc1cf20cc07627077233e84801d000a262cbfd50902040c92264dfc5424540c118282857e7d5f9f57e00c00233f2c255179bf8e84abf1aaa060d1a67e5424b0acac00315025890cfca8486468481f000281d848f4001d00006030030a0d83074d830a360b2bf018b0001b57e03020d6ecdf6035d37d8a0df607606c01811919093031a075d3a0d8c8c849818d03ae9d06c1d7ce8d8ebe746c008a8b0a8180818a7402c2c2c000d5f9f57e033e0044ccfc03fa4d20612ff170715081865438540c1350e58440c32bf3eafc57e02bf038308b4bfccc1c9c0c43246111e490904c48081be0e0087471d1c38774161600a04c02c68324c1b322c68c8842c537f1a859710dfc6a165c4842c500000000502 (by decide +kernel)) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p48 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000004440000008200000141000002810000000000000000000000000000020000000500000000c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 2 10 (by decide) p47 (heap 3 10 (by decide) p45 (heap 10 0 (by decide) p44 (heap 34 11 (by decide) p39 (heap 35 11 (by decide) p37 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p49 : Invalid 11 5 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100000004c0000048200000141000002810000000000000400000002000000020000000100000000c0 10 14 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 5 0 (by decide) (@Direct.sound 18 _ _ _ 0 _ 0x4c8642e64321732190b970005802cf4062bf57e640580240127a0315f9957e0240000001802c048000b0012 (by decide +kernel)) (heap 7 1 (by decide) (@Direct.sound 26 _ _ _ 1 _ 0x4dd937640220628c801031464ec32640c8640ec2e6ed9bb601103146c00818a367664b9b3606c36173bec2c1a67ecfcff60b034cfd9f9fec160583b006761df601d8b01434dfced88082e3b3c1d8415763ac0c1a6fe76c404050b8ecf0561055d8eb03003d01d8ecf9f3fd8040018763b3e7cff60100f4000303b01805ce0881a60b9c0206986bb4d2068183481a0635da3b04b9c11094c973804253025da49034241240d0912ed1d877d81d80d59d06559d191ae537f6a16dc37f6a16dcd728000120c13f8174fe027f3b04803ec3bec3b0121da7f0058106 (by decide +kernel)) (heap 9 0 (by decide) (@Direct.sound 15 _ _ _ 0 _ 0x13227f0b89fcc85d3f89fc4fe00027f000013f82404fe27f0162c02e009fc13f800b12 (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0xa5da3a77e6e684820e9df9b9a12092ed000b1e836f46c57eafc060d94efda85a710efda85a710d94036245049df8484820a093bf090904362450501b0d80c007a441d44741d3ae9d743ae9d7400181b36064e9d0c86400320b06 (by decide +kernel)) (heap 36 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x2345cefc5858f05cefc5858f0d0028686fe04184142e0908395449fc1a07070686fe041841405170484142a24fe0d038285c5c17150d59012e06ac809717151e82403d2339bfb7f089858082802b002339bfb7f0898585c33f03ecfc00a000013e740ec03807a46737f6fe1130b01070046737f6fe1130b0b867e07d9f80140560000027ce81d805093281dfa503670940c077e940d9cca128182ff5fe242d97f8f818a3abfc485b2ff1f03147404fa01e8041806c3606c037d87607607603022b54efddfa36a352cb95a213f910d4808efddfa36a352cb95aa56884fe442a40457e58485c761582e08b0902e00022b05c11612171d80380008bfd7f890b65fe3e0628eaff1216cbfc7c0c51d0121d0ec062706c2c245b58c8b684978322da125e2dac2bf773b81207c367c3607a2a125278c11010125278c110103d15012d6d5ee357b896b0002436064321c87201c8b12 (by decide +kernel)) (heap 37 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0x55aa1df82cb81df82cb95aa0360e86fe225a1633f016381d60587437f112d0b0d867e02c703ac0b0e87602475a2003a19f80b01698a8e80d867e07d9f80143e0f77d00e743b00e32d101d00cfc0586c33f03ecfc00a02d3151d01eefa1f0053a1d8050b1657e5849e807a010658b1d1ee963a3dd2c4c4c0093b3bec0ec062c443a83a1036f016206074206de1d405081827f0b305061a8490884040a161f0ec0627f0b307060490884040a16351f0ec0606b59df86e12ee1df86e12ee35ac2bf773b812001c80301907c1607400e80701907c1601d03a005111e80c3a0d9d1b15fabf019a747451b3b07b612b2d9d146cec1ed84acb63a15b3e1d6cf875b02df09368b49d8e9e8699b8d41b0926d805be126d1690d3371a836124db1d8e9e87400903201913f89fc3206c893f86c00c9b049fc3600643264c806400013f800009fc13f890c8640c864032643df40000000160090206cc800643903912 (by decide +kernel)) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p50 : Invalid 11 4 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001080000004c0000048200000141000002810000000000000000000006000000020000000100000000c0 10 6 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x2160758160c40c5fe0916854243e00024000023b8c02ff04800000001031186c4603a00bfc05fe090067400080000040e40020aca5670960030afc1201d0cfc0487c1eefa01c5fe090e867e024ccd2b6798bfc123166ac47fe3f5c7400900e877002456293f9738839614add00093d3be8a0f4d7abfc1200090678ea0c01200209fd9e507340d48215070016170001002e0220a074017f80bfc1200c56293fa5107664e06dac000010e79366832e9be42837c81c8000b02946c2db00017f80c09cf26439033c801c8afc060000c039012040c80000000005020a77e542c5c3bf0a1682a63d4000bfc0061d003a01c0c597f8a1288411986d0084006c067e00c1828585094278b42774883e7d9f8033e00c0ccfc0184b1e4232352726049c0d18361a3a1b0d0740e0b25001b164a3601d36361b0001b003601c186b628326ba28c803000c0031d4002ff36bfc1202400049614192c28c822500000312240f9d04fe9fcb847a0e753f89fcdc9fd98dcee0048193a074329fd3fa7f5e0a7c753fa7f4febc14f8ea7f4fe9fd7829f7d3fa7f5e0a7df4fe740383b853fa7f2e1b4f41c0b5dc29fd3f970dafa0e019b4325a0640016002c00129fc0b8ee14fe9fcb86d7d0701dc29fd3f970da7a0f6806ed0d9681b0b89fc012002400169fc04fe193fb3064c0000253f80016da027f4fe9fcc80703205cd85c00129fc013f827f12240f623012ec281b8ddd867b0cf61d3b3a19179c1d179c1d179c745e71d00ec29d9d9d807ec0bf6767601fb0000c18ec03f61d80761414efca858b8077e742d84363b000a06002820043218ec000a1634192c68c9db18131d8030ec0ec060c1b19002ed8d805cec0ec0187609fcba7f04fe00cec4fe07060c09384d821be6c0002e1384e864363ca4e0668150192e86f9d32191e12703340a832170b800230140afcdabf57e6c0e000afccabf57e640380ce3000140c8002c58002bf01600b16640b85c000128000180002c58902 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p51 : Invalid 11 4 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000004c0000048200000141000002810000000000000000000002000000060000000100000000c0 10 2 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x2160758160040c5fe0916854243e00024000020000011dc6017f82400031186c4603a00bfc05fe090067400080000040e40020aca5670960030afc1201d0cfc0487bbe87c0145fe090e867e024c4d2b6388bfc123162ac47fe3f5c7400900e877002456a93f9738829614add00093d3be8a0f4d7abfc1200090678e80c01200209fd9e505340d48215050016070001002e0220e074017f80bfc1200c56a93fa5105664e06dac000010e79366832e9be42837c81c8000b02946c2db00017f80c09cf26439033c801c8afc060000c039012040c80000000005020a77e542c5c3bf0a1682a63d4000bfc0060740e80140c597f8a1288411986d0004006c067e00c1828585094278b42774883e7d9f8033e00c0ccfc0184b1e4232352726049c0d18361a0e9b0d1d00a0b25001b164a3601d36361b00006c0d8014186b628326ba28c803000c0031d4002ff36bfc1202400049614192c28c822500000312240f9d04fe5c29fc7a0a753f89fd98dc9fcdcee0048193a074329fd3faf073e4fe753fa7f5e0e7c9fcea7f4febc1cfbe9fd3faf073efa7f3a9fc0283b853f970a7fb4f4140b5dc29fcb853fdafa0a019b4325a0640016002c00129fc0b8ee14fe5c29fed7d0501dc29fcb853fda7a0b6806ed0d9681b0b89fc012002400169fc04fecc193f864c0000253f80016da027f4fe653f80503205cd85c00129fc013f827f12240f623012ec39b80ddd867b0cf61d3b3a19179c1d179c1d179c745e71d00ec39d9d9d805ec0bf67676017b0030018ec02f61d80761c14efca858b8077e742c84363b000e06003820003018ec000e1634192c68c9d918131d8030ec0ec060c1b19002ed8d805cec0ec0187609fcba7f04fe00cec4fe05060c09384d801be6c0002e1384e864363ca4e0668150192e06f9d32191e12703340a832170b800230140afcdabf36afc0a000afccabf32afc0280ce30001c0c8002c58002bf01600b16640b85c000128000180002c58902 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p52 : Invalid 12 5 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000009020000004c0000048200000141000002810000000000000800000002000000020000000500000000c0 11 1 :=
  (@Direct.sound 29 _ _ _ 11 _ 0x450bb4009df832f2137f6fe84b0b13f91030013bf065e176909bfb7f4258589fc10304fe9fc00a5e6fedfd09616bfc2eb090415090dfc08508280d4242e09083a127f0b4170704c0c4fe9fc00e5e6fedfd09616bfc2eb09042437f021420a0350902a2e09082a127f0b4170500c0cf403d0083018a858a00c0c1620e00297f80091509042c00d0060608b867e033f0028740009decec0080c542c5026060b10500681303045c33f019f8014014bfc0048a84821603a0004ef6760046a77e6425dcb053bf3212ee59a828057e017c23a17c23a03c10043c0afc02027f0083ecefb03b0583030b3813f9303013030c2ce04fe1818018186001181800c0c32bf013f8041827f00603bf3f051f282859a1df9f8281090dfc00600ba818b04000304fe00c077e7e0e3e5050efcfc1c08486fe003059a0175031608000609fc019e807a01062ff0bac2400424e4f0a58a008058e9a6fe0dfdbf9d8f82a7f4fedfc0782800030582ad497f8009e40101162a000062252099602710808b04c64fe1c20e0537f06fedfcec7c1790d9c0458ea4241b0d33f3ecfc0e12c2933ff467e030019f8216033f51292828902f800809e9df4507a6bd67e0900048300018bfc2eb0900109393c296280203a6859bf837f6fe771f074fe9fdbf80f070000613193f87082814dfc1bfb7f3b8f83f21b3808b1d4848361a67e7d9f81c2585267fe8cfc060033f042c067ea2525051205f001010582ad497f8009e40101162a000062252099603710808b1e9df4507a6bd67e0900048300018285ba0d848f80d848f85ba00be11d0be11d03e1e08023e1e0002232a0da32a3677d93764c1d81d824186cd81b0d8193a740e87432072010e402000ac2d72090105ae412020ac01c9c9c87207200439e4e4e40e40e400834c9932636194c99326361900f42c37f0f090161bf878481e80537f12129cb0dfc484a72c2800537f12169cb0dfc485a72c2803d0b0dfc3c2c0586fe1e1607a0004fe0106 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p53 : Invalid 11 4 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020000004c0000048200000141000002810000000000000000000002000000020000000500000000c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 9 0 (by decide) (@Direct.sound 22 _ _ _ 0 _ 0x10f9d02e4fef40cea7f0dc6e00048193a074322d0745a0e8b4745a3a27f0183d9ed69e81816bd9ed6be818066d0c968190005800b0004a7f02e3d9ed6be8180f67b5a7a076806ed0d9681b0b89fc012002400169fc00c19e60003b01a7f0002db404fe27f0181902e1704fe09fc013f8906 (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x154efcc859b9df990b370efcc859b920bd400cdc3bf32166e48019b82f50003001800c018003f40600c4c00c905ea826d05877e7c14bc05ea82c3bf3e0a5e09b4027f3e0e149fcf8285399d81998d818000c5653b6a76c00cab29dd53ba1904a1a6fe0d42c069bf8350b04a00b4120000906 (by decide +kernel)) (heap 36 11 (by decide) p52 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p54 : Invalid 10 5 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0000009200000141000002810000000000000100000002000000020000000100000000c0 0 0 :=
  (@Direct.sound 26 _ _ _ 0 _ 0x4000048032a01c0295002a0150b85c2ea62e7c016002cb8a60f40497001627f00e5c2ea62e7c016002cb8a60f40497001627f00a5c0c182e5c0c183d01973d01970a970b85d4c5cf802c0059714c09fc039700167a024b818305cb8183027f029713f814b8a62e5cf802c0059714c09fc039700167a00cb854b85c2ea62e7c016002cb8a604fe014b800b3d0125c0c182e5c0c1813f814b89fc0a5c53172e7c016002cb8a604fe014b800b3d0065c2a5c2e060c172e060c1e80cb9e80cb8a62e5cf802c0059714c1e8032e002c4fe01cb8a62e5cf802c0059714c1e8032e002c4fe014b8540a827f059e82c00004fe09f7d320913fa7f32070000f40e27f329fc0a0001e81400004fe03f4cfa03000480350d37f00580d37f00583501d80c06ca6fed42c386fed42c386ca003203003d04805c00058300380d434dfc01600d37f00583501c81406ca6fed42c386fed42c386ca0032050013f81c02e0002c2801406ca6fed42c386fed42c386ca00320706a1a6fe00b0069bf802c1a80e40e0009fc0a017000161c006036537f6a161c37f6a161c3650019048350d37f00580d37f005835007609000f40601700016240a807a0b0005fbe970489fd3f9703800b13f974fe050016000bf4bfa030005802c01600b16 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p55 : Invalid 10 4 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0000008a00000141000002810000000000000000000003000000020000000100000000c0 0 0 :=
  (@Direct.sound 28 _ _ _ 0 _ 0x5635c57e5c6619802e5c48ce00a1200092e05c2e1b00d805cb8d06cb8d06cb8d1d2e3474d81c80706c38363838d803061d0b02859d0f802c321d0c8afd90afc900afc121901dbeecec009067ecfc058643a0640019f80900067e02400b81e1c3380b4584805ed3c3967005ab0b00bda172d02e0002c0058000901219000060c2a742c0a16743e00b0b8742e2bf642bf6402bf0485c076fbb3b002417faff016170e8170005fe0240017f80900b8540f0e59c016ac240327870ce00b561768066d0c968190a800240048000b016002bf57e02466198000004802415fabf0120000050018640001830000b6d00b81c80030601985a000300c1857e0903302d000060660198664b302f17800481980c050efd7829b877ebc0cdc0efd782a098c0efd7819498c5a01681ad24cc0a490ccc64916805a5a0b045300032d1d0368a600065a3a06cf86cf86c0060640b9b0b801981e99f40600030605c0a990a800090120000024048000009000481500000058912 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p56 : Invalid 10 4 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0000008600000141000002810000000000000000000002000000030000000100000000c0 0 0 :=
  (@Direct.sound 27 _ _ _ 0 _ 0x59858d715f9719802e5c48ce00a1200092e05c2e1b00d805cb8d06cb8d06cb8d1d2e3474d81c80706c38363838d803061d0b02859d0f802c321d0c8afd90afc900afc121901dbeecec009067ecfc058643a0640019f80900067e02400b81e1c3380b4584805ed3c3967005ab0b00bda172d02e0002c0058000901219000060c2a742c0a16743e00b0b8742e2bf642bf6402bf0485c076fbb3b002417faff016170e8170005fe0240017f80900b8540f0e59c016ac240327870ce00b561768066d0c968190a800240048000b01603300afd5f809198000004802415fabf0120000070018640001830000b6d00b81c80030601885a000300c1857e0903102d000060620188624b102f17800481880c050efd7839b877ebc0cdc0efd783a098c0efd7819498c5a01681ad24cc0a490ccc60916805a5a0b045300032d1d0368a600065a3a06cf86cf86c0060640b9b0b801881e99f40600030605c0a990a800090120000024048000009000481500000058912 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p57 : Invalid 10 4 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0000008200000141000002810000000000000000000002000000020000000100000000c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 2 0 (by decide) p56 (heap 3 0 (by decide) p55 (heap 4 0 (by decide) p54 (heap 33 10 (by decide) p53 (heap 34 10 (by decide) p51 (heap 35 10 (by decide) p50 (heap 36 10 (by decide) p49 (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p58 : Invalid 10 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440000008200000141000002810000000000000000000000000000020000000100000000c0 9 2 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 3 8 (by decide) p57 (heap 33 8 (by decide) p48 (heap 34 10 (by decide) p34 (heap 35 10 (by decide) p16 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p59 : Invalid 13 5 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000110800000204000004420000088200000141000002810000000000001000000008000000040000000300000000c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 5 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x1158646c7437f0122d09b6232021d8045a3a0c808dfc04858b0741901169bf80905a136c464043a361937f0122b01d8043677e3bf00a2053bf1df80511b07a01000087a001e402 (by decide +kernel)) (heap 6 12 (by decide) (@Direct.sound 23 _ _ _ 12 _ 0x551b72cc40793900233f2c24a465ae50f200791b013966203c810119073c810139003c889b726a03c91db919fbb09746dc95010e4d40796602327a390b80f24c0467e742565ca1e400f21b010331ab955101e49880a4e11c9b09b95510167e09e498089f4721701e4488081c8101e4c8808c80ccbfd4ed07090a63943c801e436020720044dcf2cc4053727200793944c8d8db926020e3c0c3c0c0d8db96a6c07939003c8cfcb09e551b7267603c838f03e400834499fbb092cd591b726404b1c9a17267602cfc127234573c99010e3943c82e4021bf950901bff20503c801393fc801390203caa0396a6c04564b935cafb926020133724c0597287905c80437f3a12037fe40a0791b0100eb15cb56b90203cf27c042239391010e4008a86b544867e5424e43602720043937c9c8000b000162c0f26f9390006079002 (by decide +kernel)) (heap 11 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x105fe52ff0b83aff1bae0e08817f82ff2900146c140a625fe4c1de41300050b0500d6000021c8041985fe09110dfc048bfc120bfda9bf80917f925fe0180c011aaa17fab1a17f80241c6030040002 (by decide +kernel)) (heap 34 13 (by decide) (@Direct.sound 22 _ _ _ 13 _ 0x57f95d91db0e1c580a626500bfc7072b92ff5fe7fb070d93d3a0e5e96530e2f6531f8430703d5160228d83d008684fe052c9fd5054fe642593632b887fe6424a9ff855e9d8d65ff990932054dfcd8d9bf8785bfb505321928096cc20617a3b6536cffcc9b54efcab21d0909cb49c4e9070756da126432320d642e4021b265ea282f18183c049643636321c7d6021d2f8153741d641c2d91d398c84636146c68009e8053f9903644c5829905a30e510605602dfcdbe11d2859df0a89da7a7d037582a91db52101dc2044c5829f5607aa2c043a0d729198b743c25c5ba0b162a2fa604fe0180280805800a2d37f0f0b7f6a0a12b2ff3f583a902d000f015267e0858304c582810655766dd9202576480f648084c6ddf6011136ec026bb2405d1d92027976480f648081e6ec901120e63b2407b24040ec03d89bb009244cbb2407b2404314c5dd8053b2405576480f65c344bb2404b1d92022a1ac48ec9013b3404ec021df60132 (by decide +kernel)) (heap 37 13 (by decide) (@Direct.sound 20 _ _ _ 13 _ 0x2190cc43ff0eef432dfa3677eefccd42cc918ca9036c464041200e809186f819015277ea5f344777a03bf3350b691e8f94808046c6d57201e40205c804326560c809e8efccf42c5202190c80bff53085af41df99e858a4042f6dc804b8c9654ac64333db654a364832026800087a7a0103d0082b90c859ba8986c0c2eb202d854279757f2e8002605800dfa362861040641df99a84948ee4fe027f1df99e848a93f83bf33d090c8081dc9fc77e66a12d2013f8d8c80809fc4fe010f40200010f40029fcc80260180000020001000f201321bf4308236280517b6ec025c011b7601ec02046d5760105761d807b32 (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p60 : Invalid 13 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000110800000204000004420000088200000141000002810000000000000000000018000000040000000300000000c0 12 0 :=
  (@Direct.sound 29 _ _ _ 12 _ 0x8a4a913d73543069012c48bc638c0a40792404db9e491012c6c5d524af35410b0b05617f8e0e5bb240550bfc161e065470521151c40c74dee59808baaf60b3bf36161c89d8086049012bc930106360a6ea81d28b3bf36161c89d8086049012a35c89101372ea95e5c92025d56272a966fe11038f081b337f16b20a540a026a308186ccfcd867e6c6ccfd9f8785a838cfcb33f67ecfd1b51a8e5bb240467e0032a46516f4e40095465230b0053b3b00950333f650767e4a0fd9202499ff236025d50c189017fe9fd785f624044fe9fc9d5e411c9881970d508b176aaeff947cb690177eefd18d424baa6e31c60d20238580858580b05bb240552ff0b83f2879002547c238781688901050e0b45b966022ea8e2f2900ab05ec90154acbfda848781951281a27fe0a0affd3fad051a7fe9fd741429ff96e490115ca3e5b4808081f3c834809b3bf77e8c6a12388baa6eae4901e4040cdc5d52ca1b19a04c2365348414385622900ab071222002ac1c1405010a11818513f9d052f250ba43ff050701032a0a360f4021a2deaa0e7a07f40cdffd4e12cffd4a0fe8003080f40216f4f40ffa7a00b0005830f400254362201032ea8742d3fa954d48fdd027917b65fe4c1f9662025d51bac1cb9df8de521c78186049012a25c99101372ea9737f0881c7840d99bf8b59052a0c2ebc2c85d3bf1bca438f030c0920254778381d20aec04c17927b010636162ea8c5a6f72cc045d503a0e852002a1006543b56400819513f955401032ea973508de3db9276025d52e06b2176010c76012a749fc4115840c91d0340488981560e441f0f8bfc067c01952f36063a901123aec90117fa9ca0e1d5262c1c37081c32fb52022d0544543a193b76480aae43602540ea9503b2404e43602543a5f0aa6e83ac82958f95a22f7c1682a23a055b04aa4636146c68f402007d0333ff4541cf402488c5c583d009513741b3bf3616007262c1cec901393fc8012a1d8b85605a224040360038ac0b444808762e005800e2b54efd1bbf6a3514b95aa1bf950d5838efd1bbf6a3514b95aa56a86fe542ac1cec90100e8bfc06241d87c0c57274483b0f818ae4ef2004a8ab9362636e41012b92c0790404e7900889b720135c8202e8e4b013cb92c0792c040f372580890731c9603c960207201e44dc804918a62e44cb92c0792c04e4039c8202ab92c0792e1a25c820258e4b011509624725809c9e0272010e7900828b725808a1e93a0e4b01e40381b9040791a0217258086143b92c04e4202d72580938621923725809c9602725809c96021c9be4e4003812a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p61 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050800000a04000004420000088200000141000002810000000000000000000008000000040000000300000000c0 0 0 :=
  (@Direct.sound 25 _ _ _ 0 _ 0x9b25d3659aeb54008543f19f8d75bc6ba0d858599250b7fe84133f02219f92121b2dd0e8abad375aedb0b2d4ad365ba39c1f3df7383e7be88f7d11efbb9ce3e1f19f833f02219f92120003326c911c1c574d9a23838ae80486284952ba54ae86c984d96eb7f776e3b363649bf874849d9b1b34dfc3a424ecd86fea848742b162b16077183d7424e884d96ebff7fe02c2b162b1603a1b24562c6cd158b02ae8ed6bd7424426cb7454a1277e56c249c3869df95b09270e1dfac241df9db0902a3628460a4ed8d921df9db0902a118283b63728d9a1dfac2400bc7be090f1ef824322a6277ec4c8482a6277ec4c84801d9b5aca45aca4766c0640ac59dc6fa0e858562ceaebb8c1eba12dfd93dbb3137f626424e81664942dbf9f04cfc18867ec849f36583e6cb2a626fec4c8480741bfb7f016158b158b001b3225b158b0d6c562c0ed6bd742c56169dad7ae84daca474b52b4d963a6cb5aca4766c74322a5093bf2b6164e1c34efcad8593870efd6160efced858151b142305276c6c90efced8581508c141db1b946cd0efd616005e3df05878f7c16098ccfc142531890836c8d9a1ada0a5f26d08b6036c86b68287c9b46ed08b61f5e800776171616bb903830b067e1a12562c158b07a740e8e87a3a3a0f9d0f4075aaa00e9a0161b24562c6cd158b007a742ad9ffda0a08495e236487ff6828212178815b1b34016da0088b9542b0512a76361aa86ef05491d028d1b11172a8560a254ec6c3550dde0a923a051a36ec6cb550fd60a92dbb1b2d543f582a4b6e8d07c0ad9f02b6e8d6c440000141d6b66941975ae9a5190d94dfda85976c6c90dfda85876c6ea3668000480900036580000012000912 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p62 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010800000204000004420000088200000141000002810000000000000000000008000000040000000300000000c0 11 2 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 4 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x8ac2d06ba2520232363a1bf80b0e4022d06ba252020ac323a361bf80b0e4022d1d0a4046fe02c3a14808b4dfc05858b01b3bf1df80410efc77e01046c2a13f804013f8004003d8043653bf77e8c6a163897f80e123bf77e8c6a16388d94bfc0707070e013f8004371b074194920254ccdfc5ac8381b0652480831b0700e4021d0672c80953337f16b20e1b8d80d8339640418d848072010e8056c2d07041d02d07040ad80013f8043b37d9d800502000640366432000002c0f267939000160002c58100002 (by decide +kernel)) (heap 7 10 (by decide) (@Direct.sound 28 _ _ _ 10 _ 0x551b76c4c07b3b00276c4c07b0602320efb060233f2c24a465aed0f6007b19013b003d866357692603d9130149c203b0603d9b301191d9b09bb4930167e09ec88089f4761501ec89808226dd9480f6476ececa407b6202327a3b0a80f6440467eec25d1b76440419f9d09597687b003d864040ccafd4ed05090a63b43d801ec32020760044ddf6c4c0537677d80103636ed89901eced1323636ec880818d030d033b003d9d8301ed501db1320201d62bb6ad760c07bece8084476a26020ac9766bb5f7644040266ec880b2ed0f62bb0886fe742406ffd81c0f632027600467e584f6a8dbb63901ec0c681f6004ecd0bb6390167e093b1a2bbece80871da1ec576110dfca8480dffb0381ec00834499fbb092cd591b76c404b1d9fec008a84b544867e5424ec3202760043b37d9d8000b000162c0f66fb3b000607b0020aecb765809b77d96602598dd9d86818040bb2c0411b76c7203d9130115060da07d8e8dbb63901ec8809db1017b0000fb003d81bb1901efb3b330308dbb47d97901ec731bb3bed0f6004ecb0115da3ecbc808181f7d815809b1babb2c07b0303371b7606060a1c6a46ddb1011c1a0627f03e9fc4fe00b00058300c0fb342ecfddf6c4c04dc18d03ec89809b8306d033b3ba80c0fb03033702771bb2f2026e3b217418d030976edd91c80837176c404108030f80300b4afd4e5053386219137619013b0c809d9fec008240d8740c57674481b0e818aecef60043beccf6760002c00058b02 (by decide +kernel)) (heap 10 0 (by decide) p61 (heap 35 12 (by decide) p60 (heap 36 10 (by decide) p59 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p63 : Invalid 12 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010200000204000004420000088200000141000002810000000000000000000000000000040000000b00000000c0 11 0 :=
  (@Direct.sound 26 _ _ _ 11 _ 0x23db176cafc5db176c446d2022ca82d16d8f6c58d48db604b89ea264fe24047b62c5636146c68f402007d363df5f1b1f370d8d81922f276c200c09017c83f7de36d006c6c6c3617f804d951b2ff04fe015ffd804d8982c1f18719011424bfcd09fc02bffb009b041ed95f8baad87b60c808f6d78c98032021c131e2768b93f9d051e96c381636146c68f402007d36036419010e21ed8f6cd8a32238b605b5a3262d9b064047c2d91b128d8a8daabca95f8905361e0e0f808752bcb2595506634b3aa465e645e646838c8c044deafc482a937fbd7848640436b41c6460264579b07844379abd68320219010dde1901151b5e6afbfb008004d9d48b832022c3acaf2e00026c1572b6465b7248095cbb01e490139e402226dc804d72480ba39020265c9d80f204040cdc810112098e4ec079120207201137201248c32b9132e5d80f2ec04e4e520e72480aae5d80f2ae1a25c920258e5d808a835891c810139120272010e7900817a832026e77e6424dc9019013705ea77e6424dc90efcc849b9df9909372a03602064040002001013f80400f6010cb3f0715f2f2c5e5978c3a22d202dfd1b7f6a0a1df2e4c3c64c5a4045011e804293f89fc027c900da0aaf378c397f804385f2e2423c379d1fbd135e582de7c36b11169010f0744f144b426bb2222d2021e2dd11822dd4cdfd1b7f6a0a5c43689686d91d1ec182c09fc0208f4029fc1c20a416a8b835ec72bcdc28c3c75622320214b7535e4af2dd0f1a33abc38ea595505634b3aa465e445e545838fb2021535e4af2dd010a2dcbb01149f13a0e5d80f3cf2d5358081b924042e5d8086143b92404e51016b90202370c43246e44809c89013943c804773bb900813682c3bf3e0e5e0bd50984fe0124161df9f072f04da0bd50cfcf5f0b0a67e7af83850135e582935e5828190daa77ef42c5c1112b4808b877ed42c5c29dfb50b17044ad2022e77ef42c5c11b541e8047c8bc881a1a2f227c80005fe010305817f80411b3407b6366e77e7c143c1b373bf3e0a1e03db1b341e8040c8097abfbcfb6125eafef3ed8285e6af0eaf360c8af36bc3a0e0707c04bcd5e1915e6d78741c3abcd80e0f8080010e4df272002c080042a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p64 : Invalid 11 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204000004420000008a00000141000002810000000000000000000001000000040000000300000000c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 0 (by decide) (@Direct.sound 24 _ _ _ 0 _ 0x26c96cd9ad9400853ff17f8d6d04841c77ecb682420e0880392d81b156da465c1c331fb4db61b83a6e0e9b8e9b8e8072e1830021220e55b15b0d92f9b6cdccfcdc760ccfc2a424ec232e0e1b0ac0864e0e6c3e6db77eefc05856036062b0232e0e6cf9b6c140072708cb8380070c18308cb838000700e171500705401c00ed6922d247602e0564121070ac95b43270767ec8ec01cd8209083b3f65f05401c91d0e9b2a00e01b067ecfc0585600325c3158119707157da465c1ed246c331bb4d8d9b5a48ec6c2e0a003938465c1c003860c18465c1c000380700c195f81c30070c0183060f4007403807000e560ac1e8003818ac01e830600b6d000381902e6c2e0000090e (by decide +kernel)) (heap 4 0 (by decide) (@Direct.sound 16 _ _ _ 0 _ 0x1077c1df36005c077c1df3a642e170000170b8006c53bf6a16ce1dfb50b670d8a00000e0000b16 (by decide +kernel)) (heap 6 0 (by decide) (@Direct.sound 25 _ _ _ 0 _ 0x7911809721ddc6e0e433cf2190e9c9d0c8bce0e8bce0e8bce3a2f38e80721ce4e4e7900605f93939e401809830073c8030e40390e0a77e542c5c3bf3a16021b01c800703001d100603007200070b1a0c963464e40c298e402872072050a0d8c80176c6c02e72072014390f4bfa1e805393d01850a (by decide +kernel)) (heap 34 11 (by decide) (@Direct.sound 25 _ _ _ 11 _ 0x229df96617eaf4c1cb9df97d0b2e1df96616165052256abd02e0e16d051df9750b040c0c1f1f2bf05854445c0ab05220f84df0038ed500074001827f0009d0e4018197fa13b008500505ec0268084252b3402505f7d4c3eb07002060215fabf03b008502ca0be8501840fb1f4808a1eb8cdeb4808f0014145622d02ac14580800ab05000505050f007c001895f541d4b0aa3a27f2427f013f8242979b111d0afc0a001c0e8193b2d83e121f039000e057c50742c228e88409fc13f8140800002c281e82849427acc414049427acc4140f41407c367c3600b5ad5b8b56e05ac00040723bb1e3a0686ec37d87cecf86cb765073b3b3b007d819ececec01f6022ec01f61d8030032064000018502 (by decide +kernel)) (heap 36 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0x4b037f0616160b02c6429bf830b00f80117f961252bf57e076010abcbc005013f8004ef27200444dd500072a0e4018ecbfdd84819c48ca5fe090000a5be864fe013e000506c001c15f8144800000a7c04809fc02000010ec020e15940901018182c595f82400b80008899aa19fb3f3e024d8d95f82404fe0013e740e401809012c597f96122b0cfd9f9f0123870093b3202cc48b97fbb0903dd00e05b0004bcb0001205fe092c0240af8a0e858451d01804fe09fc4fe0502742f0001000d819036643200009fccc27f66829980000e09fc04fe07026cb7403201b3219000001607b33d9d800b02640002 (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p65 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000244000004420000008600000141000006810000000000000000000000000000050000000300000000c0 0 0 :=
  (@Direct.sound 30 _ _ _ 0 _ 0x589826260b90dc84cfd6839b39620f89903e45091ae405803360ba10ba11caa14efddff28859b44cfcdb5cb333c403206bfd50dc371cb132066ce5dfbbfe510b36c4c81a4c618c7273c8c8db3fe5307748989903361e95310c472051d98c76631d8e793b7c78066ce58990367e6d2e5dff28849b546f959b6297faa1b86e3962640cd81705c726d126e59fad07546ce413bfe510948d9be4a67fca60e97288d89b962640c9318631c9cf24c640cd9c8706631dbac63b7412044668392829f750223341c9414fba31be2824088cd7c3928286824723be8efa383ac6f8a09022335f0e4a0a1a091c8efa3be8e0e830a4e4731751cc5d4e3412391e147851c74446e191b99f8ab41c683737f156848d1b8640141b1c0146c700c70758e0eb398e3a0141b3f3a0ee844db935cf24c640c01652ffe4e405829df84848b9df84848b8058efc242404c61df8484a098c72728e683a8e683a8e68ea39a3a00f9006170dcf20243a08237201758808dc805d62396207899030706e42e7935fe4f889372efc284aaf80c29898c20c298c2c48989899389c82836a67e6e0a098ccfc74a0e6e0a098ccfc74a0e6e67e24283f2310c472c4c81f21de7914246b900e00c0c01c11600386f90cc4c818244c8012bff93901204662023311c802450783c009024cfca839639620f8990339e4393a07403900061c2ec4311cb13206310c472c4c819cf202c630c6391372c4c8192e7926320626e58990324c618c7273c93190311c1d050725054299f8d074141c94150a67e341d4e67e34759f8d1d006728a30054506ba341b451802a2835d1a0d86be346c35f1a3600cb9c8a77e12162e77e12162e00394bff93900e01c77e121602630efc242d04c6391136e4d33f3a12e8e79263206728e683a8e683a8e68ea39a3a00f90060662640c122640075ffc9c80702331011988e400e283c1e00381267e5424b1cb107c4c819cf21c9d03a01c800312228c015141ae8d06d14600a8a0d7468361af8d1b0d7c68d80305165ffc9c80714e818cc618cc63967fcf20c4c818070333fe7900e12ffe4e4038614394854244253180186425318028639e42be283a16114743400050697d23a97d23bc9cf20f24090f001c39061419061464e50c572dfca85871cb7f2a161dca18a00002830075e720179322337f0e16859000a641ae9425d16320140b00140b54178050bd2bc58c8b5e486c640537f2a120e00a0dfce84a1230014002e16002816a8002de17a578b1b16bc90d8d85c14dfca8583802837f3a16848c005000306e4119083d0001601d21000005002e05c000038506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p66 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204000004420000008600000141000002810000000000000000000000000000050000000300000000c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 0 (by decide) (@Direct.sound 24 _ _ _ 0 _ 0x26c96cd9ad9400853ff17f8d6d04841477ecb682420a0880292d81b156da465c14331fb4db61b83a6e0e9b8e9b8e8052e1830021220a55b15b0d92f9b6cdccfcdc760ccfc2a424ec232e0a1b0ac0864e0a6c3e6db77eefc05856036062b0232e0a6cf9b6c140052708cb8280050c18308cb828000500a171500505401400ed6922d247602e0564121050ac95b43270567ec8ec014d8209082b3f65f05401491d0e9b2a00a01b067ecfc0585600325c3158119705157da465c16d246c331bb4d8d9b5a48ec6c2e0a002938465c14002860c18465c14000280500cafc0a1830050c0183060f4007402805000a560ac1e8002818ac01e830600b6d000281902e6c2e0000090a (by decide +kernel)) (heap 6 0 (by decide) p65 (heap 35 11 (by decide) (@Direct.sound 25 _ _ _ 11 _ 0x2a9df9b30b372bf1aaa0a33f2c24a5fe2e0ea4a9df9285851df9b30b12161615f9f57e05152126f801474d8029a67e7425d0cfce849c83b1383861d88081ccbfccc1df20cc07627077233e84801d0006262cbfd50902041492264dfc54245414018282857e7d5f9f57e01400233f2c255179bf8e84abf1aaa0a0d1a67e5424b0acac00515025890cfca8486468481f000181d848f4001d0000a030030a0d83074d830a360b2bf028b0001b57e05020d6ecdf6035d37d8a0df607606c02811919093051a075d3a0d8c8c849828d03ae9d06c1d7ce8d8ebe746c008a8b0a8280828a7402c2c2c00155f9f57e053e0044ccfc03fa4d20a12ff17071508286543854141350e58441432bf3eafc57e02bf038508b4bfccc1c9c0c43246111e490900c08081be0e0087471d1c38774161600604c02c68324c1b322c68c8842c537f1a859710dfc6a165c4842c500000000302 (by decide +kernel)) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p67 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000204000004420000008200000141000002810000000000000000000000000000040000000300000000c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 2 10 (by decide) p66 (heap 3 10 (by decide) p64 (heap 33 11 (by decide) p63 (heap 35 11 (by decide) p62 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p68 : Invalid 13 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001080000040400000a02000004420000108200000141000002810000000000000000000010000000080000000700000000c0 12 0 :=
  (@Direct.sound 25 _ _ _ 12 _ 0x2cfc5db576c3db576c1c65602ac4f51a91b6c8d7177a2c047b6ac168b6d50f6d5851b158d8d0013d00a7f363df5f5b1f372d8dde1db0bd9200383202f907efbdeda00dad8d951b2d857e013657e2bf3d00f20136260307c60c6c045092bf34afcf403c804da267e2eab69ed93db064047b6bc65c019014e2768273c5de9d071e96d3851b12c6c68009e8053f9b01b20c80a710f6c7b66e51911c5b42dad19316cd836023e16c8d8946c546d55e54cfc4839b4f03074043a95e592caa8331a59d5232f322f3234046c20226f67e241d49bfdebc2432021b5a0236101322bcd93c221bcd5eb439010c8086ef0d808a8daf357dfc8040026cea45c1b01161d657970001360abb5b7658095db901ecb011196ddf6011136ec026bb2c05d1d830132ece407b0602066ec1808904c767203d8b0103b0089bb009244cbb7203db90111865776769053b2c05576e407b570d12ecb012c76e404541ac48ec1809d8b013b00877d8042bd4efcc849b920c809b877e6424dca9df99093701901373bf32126e48af50190100c80800100080013d00f2010b97d65fe4f2be5f5978c3862d202dfdbfa36a0e5df2e4c3c65c5a4045111e804abd3d009f24155e21b4de30657e012f17cb8908f0de747ef44d7960f79f2dac0c4ac04bc1d53c512d29aec8189580978b754688b75337f6fe8da839712da25a5b64747b060307a01447a01f49c20a496a8b835ec72bcdc28d3c7560636021cb7535e4af2dd4f1a33abd38ea595505634b3aa465e445e545818ed2021d35e4af2dd090a2ddb90114e813e2edc80f7df6d1348081bb2c042edc8086143bb2c04ed104b5d83011b8621923762c04ec5809da1ec02399cdd80429b417aa2b0efcf829784c7a0124561df9f052f05ea8a6d0bfcf5f0b1502ff3d7c14544d7960e4d7960e05c36a8394ac055cefde85aba20394ac055c6d53bf7a16ae8877ed42d5cefda85ab85027f008f917822f04f900d0d0002bf008180c0afc0288d9a366e77e7c1d3c27b60d9b9df9f074f1b3427b604fe01036025ecfef3ed8497b3fbcfb60e179abc3abcd8322bcdaf0e8280c1d012f357864579b5e1d050eaf360183a0200043b37d9d800b020012e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p69 : Invalid 12 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000a02000004420000008a00000141000002810000000000000000000001000000080000000700000000c0 11 0 :=
  (@Direct.sound 27 _ _ _ 11 _ 0xaa77ed4c2cdc3bf3930b0195f81011dfbd30b161619f961252ff000a2e0a3bf3930b59003be395f801c44d80ec699f9d09741ef8193f804332ff0285f78075d7de05060e0621a0e8621a0e8621a3a18868e80044fe0113262cbfd509ec000920584824c9bf8a84aff000a06a0300000afc0233f2c243ca16a8bc0437f1d090657e84041a24cfca8496177cb7c180002057c50742c228e88409fc13f82408ee2f00bef00e3306ad803e005002fbc0382d8e83ab63a3a001018506c1851b0ecafcec2bf3b1d857e160e00afc15f801c081ba7632300a8383ae81dd03676301ba8c02a0e0eba07740d8ebe077c363af81df0d800415d9d0404b37f46b0903013682965fe0017b00022858587400c04dfed1ec24080c33f002010100286f8e57e0070333f002f60904042033bf054612397f8005efb0c01010c4943961e10632021850e530a902a1237f46b0914efc1d184818d14dfed1ec240e030701b520e2585507d2c6a8f8afc90afc057e090a057c50742c228e80c027f04fe27f04814be91d4be91d03e1e48123e1e000a2a36bcd06c16f2f5fe05bc4d792bcb07522e0d828b1ea2bcb8002800502be283a16114746980200bc00142f0bef0003810ec2eed6829bbb1b1bec37d87cecf86c7be3df5eec0a767676027b033d9d9d80bec00c0bb004f61d9d8140d8190c8761d80090a04580ed81db0322c07740ee86402869bf8350b01a6fe0d42c028000bc0e0000702 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p70 : Invalid 12 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000a02000004420000008200000141000002810000000000000000000000000000080000000700000000c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 3 11 (by decide) p69 (heap 35 12 (by decide) p68 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p71 : Invalid 11 2 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000004420000008200000141000002810000000000000000000000000000000000000700000000c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 34 8 (by decide) p70 (endRules (by decide +kernel))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p72 : Invalid 11 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000108000000460000048200000141000002810000000000000000000004000000020000000300000000c0 10 6 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x4b037f0616160b02c5fe58494afd5f81c8043af2f001c6409bf830b00f80103d0009decec00889baa000a54076031d97fbb0903389194bfc120001cb7d1de804f8001c1b02bf038900140000039f01207a010000087201070aca0c8082c2c162cafc122266a867ecfcf809363657e09002e000207a0013e7403b01819012c597f96122b0cfd9f9f012381c09393602cc48b97fbb0903dd01e07b0004bcb0001205fe092c0241af9a0e8d84d1d0580f43d3d03813a05c00040d96e80640366432000002c0806c0c81b32190000f5cc7acd07730000143d03d0281e4cf272002c0990000829df966169fd7a60a5cefcbe85970efcb30b0b283912b549fc0b8285b41c77e5d42c10b0b07c7cafc163b54015111702ac1c883e137c00a01d00061e8004e81d80c0cbfd09c804380283f2033c04212959a01283a7f4fe987d60a0042c2c2bf57e072010e0a1e00f800302ca0e9fc0214207c8dac0450f5c6e4feda023c005071588b40ab071602002ac1c00141c4afaa0ea58551d3d247a07a090e5e6c64742bf03800503a064ecb60f8487c0ec002835f341d1b09a3a2507a1e81c0800002c381e86849427acc41c049427acc41c0f43407c367c3605b5ad7b8b5ee2dac00042733b9164a06a6e790d87ce4f86cb72505393939e401819e4e4e79006032e790061c80300320640000187027623012ec29b8dc1d867b0cf61d3b3a19179c1d179c1d179c745e71d00ec29d9d9d803ec0bf6767600fb0030600ec01f61d80761414efca858b877e742c843603b000a060028200c0600ec000a1634192c68c9d918131d8070ec0ec0e1c1b19002ed8d805cec0ec0387609fcba7f04fe01cec4fe030e1c08bbe2ef9b002e0bbe2ef9d32170b80002b95c0036a9dfb50b670efda85b386d5000005000058b02 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p73 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000184000000460000048200000541000002810000000000000000000000000000060000000300000000c0 0 0 :=
  (@Direct.sound 30 _ _ _ 0 _ 0x58982625cbb0dd84cfd6839b3b620f8990314246bb01600cdf60ba10bc91daa14efddff68859b44cfcdb5db333c403206bfd50dc371db132066ceddfbbfed10b36c4c81a4c618c76763237db3fed307748989903361e95310c476051d98c76631d8ecedf1601f66ced8990367e6d2eddff68849b546d66df6297faa1b86e3b62640cd81705c766d126ed9fad07546cec13bfed10948d9beca67fda60e97688d89bb62640c9318631d9d8b1903ecd9d8716631dbac63b74930426e8392829f758213741c9414fba31be2a26084dd7c3928286a22713be4ef9383ac6f8a89821375f0e4a0a1a889c4ef93be4e0e8b1a2e2731749cc5d2e3511389e127849c74246e391b99f9ab41ce83737f356849d1b8e40143a9c014ea700c70758e0eb398e3a0141b3f3a0ee844dbb35d8b1903ec01652ffec3b05829df94848b9df94848b8058efca42484c61df9484b098c76764ee83a4ee83a4ee8e93ba3a00c01f6170dd809ec3a08237601758818dd845d623b6207899030706ec2efb35f3fd889376efc284aaf82c69898c22c698c2c44989899389c82836a67e6e0a098ccfcf4a0e6e0a898ccfcf4a0e6e67e24283f6310c476c4c81f61dec5091aec0380303007045800e766fb0cc4c818244c8012bffb0ec1204662063311d802450783c009024cfca83963b620f899033b0ece81d00ec00187ec2ec4311db13206310c476c4c819d80bec630c63b1376c4c8192ec58c81f626ed8990324c618c76762c640fb09c1d250725056299f9d074941c94158a67e741d2e67e74759f9d1d006764a3005652eba741b251802b2975d3a0daebe746d75f3a3600cb9d8a77e52162e77e52162e00394bffb0ec0e01c77e521642630efca42d84c63b1136ecd33f3a12e8ec58c81f6764ee83a4ee83a4ee8e93ba3a00c01f60662640c122640075ffd8760702331031988ec00e283c1e00381267e5424b1db107c4c819d876740e8076000c4f6128c01594bae9d06c94600aca5d74e836baf9d1b5d7ce8d80305165ffd8760714e818cc618cc63b67fd9d8c4c818070333fecec0e12ffec3b03861439485424425318018622531802863b5af9a0ead84d1d09000141f697d23a97d23bd9d9d8f24090f001c3b563419563464ed8e576dfca85971db7f2a165ddb1ca00002830075e76014cf62b37f2e16c59000a641ae9425d16320140b00140b44178050bd2bc58c8b5e486c640537f2a120e00a0dfce84912b0014002e1600281688002de17a578b1b16bc90d8d85c14dfca8583802837f3a1644ac005000306ec159483d0001601d29000005002e05c000038506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p74 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104000000460000048200000141000002810000000000000000000000000000060000000300000000c0 10 2 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 0 (by decide) (@Direct.sound 24 _ _ _ 0 _ 0x26c96c59adb400853ff17f8d6d04841477ecb682420a0880292d81b156da465c14131fb45b61b83a6e0e9b8e9b8e8052e1830021220a2b655b0d92f8b6ddccfddc360ccfc2a4246c232e0a1b02c0864e0a6c3e2db77eefc05816036060b0232e0a6cf8b6c540050708cb8280050c18308cb828000500a1715005054014006d6b22d643602e01641210502c55b43270567ec9ec014d8209082b3f65f05401491d0e8b2a00a01b067ecfc0581600325c3058119705157da465c16d646c131bb458d8b5ac86c6c2e2a002838465c14002860c18465c14000280504cafc0a9930054c0183061f400014e805000a1602c0e80028182c00e830600b6d000281902e6c2e0000090a (by decide +kernel)) (heap 7 0 (by decide) p73 (heap 35 11 (by decide) (@Direct.sound 25 _ _ _ 11 _ 0x2a9df9b30b372bf1aaa0a33f2c24a5fe2e0ea4a9df9285851df9b30b12060615f9f57e05152126f801474d8029a67e7425d0cfce849c83b1383865d88081ccbfccc1df20cc07627077233e84801d0006262cbfd50902041492264dfc542454140180810afcfabf3eafc02800467e584aa2f37f1d0957e3554141a34cfca84961595800a2a04b1219f95090c8d0903e000303b011e8003a0001406006141b060e9b06146c0657e050600036afc0a0458dcf26c06ba6f9341be40e40d8050232321260a3406ba341b1919093051a035d1a0d81af8d1b0d7c68d80115161505010514e80181818002abf3eafc0a7c008999f8074fe4d20a12ff17071508286543854140350e18441432bf3eafc57e02bf038508b4bfccc1c9c0c43246111e490900c08081be060087431d0c18374181800600c00c28320c1b320c28c8842d537f1a858710dfc6a161c4842d500000000302 (by decide +kernel)) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p75 : Invalid 11 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000102000000460000048200000141000002810000000000000000000000000000020000000700000000c0 10 0 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x154efda9859b877e72616072bf060233f2c24a5fe001c5c1c77ef4c2c585877e72616b20077c70afc02889b05d8d33f3a12e83df077a010ccbfc0e17de01575f78141828108683a108683a10868e8421a3a0013d008993165fea84f2000491264dfc54257f800701612035058000057e0119f96121e50b545e050dfc7424395fa301068933f2a12585df2df0e0000835f341d1b09a3a2507a1e82408ee2f00bef00a33062d803e007002fbc028058683a161a3a001058d06c58d1b0ecafcec2bf3b1d815f960a00afc057e014085ba7632300a8287ae85dd03676305ba8c02a0a1eba17740d9ebe177c367af85df0d800415c9f4404b37f46b090b003683965fe001f9000229d00b0b00c04dfed0ec24082c33f046030100386f8e15f8050333f003f20b440420b3bf0d4612397f8007e790c03010c2872985481509092872c3c21c6404337f46b0914efc3d184858d54dfed0ec242e0b0701b520a2585507d2c6a8f8afc90afc057e090e0d7cd0746c268e82c07a1e9e8240a5f48ea5f48e81f0f24091f0f0007151b5e68360f797aff03de26bc95e583a91706c1c58f515e5c001c003815f141d0b08a3a34c05001700070bc2fbc000a043919b9220aeee4ec6f9e4361f393e1b3ef9f7d9b9029c9c9cf20240cf27273c80b01312e790048727205036064321c8720024381360bb6176c0c9b05dd0bba1902a1a6fe0d42c069bf8350b02a0002f0280001408 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p76 : Invalid 10 4 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460000008a00000141000002810000000000000000000001000000020000000300000000c0 0 0 :=
  (@Direct.sound 26 _ _ _ 0 _ 0x16619850d715f9700b9712338028480024b8170b86c0360172e341b2e341b2e3474b8d1d3607601c1b0e0d8e0e3601428742c0a16743e00b0c874322bf642bf2402bf04864076fbb3b002419fb3f016190e81900067e0240019f809002e07870ce02d1612017b4f0e59c016ac2c02f685cb40b8000b001600024048640002850a9d0b02859d0f802c2e1d0b8afd90afd900afc121701dbeecec00905febfc0585c3a05c0017f8090005fe02402e1503c3967005ab0900c9e1c33802d585da019b4325a0642a000900120002c0580cc3300afd5f8090000012009057eafc04800001400e190000a140002db402e07600142805e1680014030615f8240bc0b40002817805e1792bc0bc5e001205e050143bf5e0e6e1dfaf053703bf5e0e526303bf5e0a026316805a06b49333182433028245a0169682c114c001434740da298002868e81b3e1b3e1b00281902e6c2e005e027f329fc0a00050a05c0a990a800090120000024048000009000481500000058912 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p77 : Invalid 10 3 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000460000008200000141000002810000000000000000000000000000020000000300000000c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 3 0 (by decide) p76 (heap 33 10 (by decide) p75 (heap 34 10 (by decide) p74 (heap 35 10 (by decide) p72 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p78 : Invalid 10 2 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000420000008200000141000002810000000000000000000000000000000000000300000000c0 9 0 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 2 8 (by decide) p77 (heap 33 10 (by decide) p71 (heap 34 8 (by decide) p67 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p79 : Invalid 9 2 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008200000141000000810000000000000000000000000000000000000100000000c0 6 0 :=
  (@query _ _ _ 6 _ 0 (by decide) (heap 33 9 (by decide) p78 (heap 34 9 (by decide) p58 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p80 : Invalid 8 1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000810000000000000000000000000000000000000000000000c0 7 0 :=
  (@query _ _ _ 7 _ 0 (by decide) (heap 33 6 (by decide) p79 (endRules (by decide +kernel))))
theorem ready : Invalid 8 1 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000810000000000000000000000000000000000000000000000c0 7 0 := p80
end DomOne.D0

/- Verified search trees. -/
namespace DomOne.D1
/- 40332 states, 248267 bits. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p0 : Invalid 12 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000a10000005080000028400000141000000830000000000000c00000002000000010000000040000000c0 11 5 :=
  (@Direct.sound 23 _ _ _ 11 _ 0x11a3d0000f03c0ce4f801c8010600340f030254206000c2d0058afd5fabf057e00909c74270753f824271312650c8311998582ff5fe740499c743383a9fc1209ca42c0dc62200013f89fc13e9e8040c2041f0f8740be040740f9d0c080e4f80800b0d9d0367c3a6c0000081d800051233547277eefc38de8583c65c8e342473877eefc38da8597282d4a165c2bf2c244e0000127cda234245febfce8090e81e81c0e733ed808739c1c746124c48b731c83390867084e848afd5f9f048671d0ce0e80912baa84603695f5474da3074df613000766fb00896d2d2cc6017733cc06c03dcdf36bab02ee679800049c9abe021962684833547200d5602074d074d1d00080480bc024b84afd5f9f0489fcea7f124fe09c374121d386e824f40dfa640641e9eabf57e7413c9de7d009e9e81c3d3df457e0be4162ce81b0e86c00f4020c295865b0f86c1d80e806c00012ddf543dd7ae9106dbbaa878dbd7c88e9b67e444f13a204fe4404c13c6270819c374126e1ba09036683668d8010e1b3b0c9d9b0cf67676007633077d9bec0207667b0026c0c86c33d8761af62b0766fb0087667b0085126cd866d49e036311b00f8005864e9d0cda93c074d80009fd541cd86c32d4250c800013faa8386cc8002c336a4f06c360d4250c8360009fd541cd86400e000304fe0703b0ec0004fe2a0e00703b37d8044fe073d0001850003800001c00180512 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p1 : Invalid 11 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000310000005080000068400000141000000830000000000000400000002000000010000000040000000c0 3 0 :=
  (@Direct.sound 28 _ _ _ 3 _ 0x13bb219012ba0ea8c9efa1f32193d14e703c2532cd57a5454559ce4c0a65f01e127a64003807bd7b0828ec16c3bbd1fe8282d9ebd8415b87616c09eed800e0e000361ea6105f5ebc14d9e807f40029e992e01ddea9ce0784a61590f566abd2a2a2ace7262632095d07270001e8784fa98414c9efbe8073217f43239d4bdebd841477ab200f09f47fa0a6479c7af61056e1dd590f4a8a8a6571e8259670000784faf5e0a64f7df4002990b801c03debd8414760b21dde8ff414164f5ec20adc3b0b204f76400707000190f53082faf5e0a64f403fa0014cfa17f7d0003d3d059efa7a0090f4038024f40029efa003c0f030357a6ce0e00340f03f40280030b5342c06b00007a7a013d00f40e07a07f41ce703c1d33cdd7a7474579ce4c0e65f01e0e7a001c14e703c2532cd57a5454559ce4c0a65f01e127a0024f7d05354b203d061efa1d74d06cebe68e9b26000121c00e7be81e80090e0681780f7d03d4c20a4c4c1682123d4c20a7a01cf7d003839ea1d7a761053d1ee829e9d8415b86e06714007a75e0a7a0014f4f40029ea77a98f43df40e7a7a00000c0f41615eb6e832f5d746ccaff5fe092311826a11485fe0903d4a313805fe09f403d04870e4bf21c81e81403973205cd864bfbe8000240b81e8302 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p2 : Invalid 11 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000005080000028400000141000000830000000000000400000002000000010000000040000000c0 10 11 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 5 0 (by decide) (@Direct.sound 18 _ _ _ 0 _ 0x25cc9902e6cd864b8007a0500000289fc4a01280f40a27f13f89fc04fe027f00e0014032000c0000a0afc57eafd5f82bf057e0c1992e00002bf01a7f0060cc97000015f80d3f8030609930981209930981200009fc13f8000050057e050e (by decide +kernel)) (heap 6 0 (by decide) (@Direct.sound 20 _ _ _ 0 _ 0x79393bcf2030c9c97e4e4ef3c80c0cf25f9036027f029c8721c80f937cf2033932027f13f994fe050a07209fcca7f13f809fc0a1ce40012140e4bf21c802c13f80b04fe07162c0e4b805d3f80027f02f20027f02850e (by decide +kernel)) (heap 8 3 (by decide) p1 (heap 32 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x80b292bf57eafc15f802400000048ec2947ce8ebe941d0058001b0f404802283b3bec060d002c881a908c001403a074127a6fd3d03d05850360031b5ba036763a009fd3f8649f49fc000a9fd3f991b589f5f3a1f4fe740029b197c3ac80d990360cbe1b641b0ca7f4fe00005013fa7f00a0194fe0024281b32000afc01a7f0060d18d8cc6c36065184d84190c8cc1cd20c8640d8657f81e8000bfc5febfc17e9efa0b02618000000060640320070a (by decide +kernel)) (heap 34 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x793faa020641c0663d0a32342400710074d074d1d000802c26248c1ca0283a3007a00143a7f00386c362bf0057e09057e000300a6fb37d8044e372cc9c602cc2739980b082324831200c260f89fc03e9e804f8b7d24250100f40028700ec0a0acd4ba3248170ab9298080d332104d31c8cd448e31923e993014105470f8f8b1054603e280280000e60dd01214361b473180036683668d80136683668d8010e01d1474ce52e8006188683a68e8004066726d0c520a61671530104fe753fad27f0660dd4fe090ecc74374140090d9174d06d8be68d80bfc5febfc16056bad41b5afb51d36cfd8ca4cd0c890cfc2e1639140404fea40ce5607306e8096e0dd4fe090c4341b346c008700e43fcf203393206ccf21fe79019be4cf21c8779e406720073c801409922d916c0cb1758ba19028005fe2ff00182bf0281360ac0193a1b32ac06ccaff272ff2617faff3a090f7d15fabf3a09e4ef3e80400f7d0382bf57e741202ff5fe6c004fbe9efbe8afc17c82c586c0b5d220dad7c88e9b26005febfcd824382bf57e6c121cc431b01200018740d87436007a01066c0121886c0c9d0c80010a (by decide +kernel)) (heap 36 11 (by decide) p0 (heap 37 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0xb3545e000067e02cf800c3a07a024e4fe5010520a05ca4a859657e58483ba74b753f970b09fc00a2bb05e400500005891dd2c5ba4e260ec2600480cfc0580000009fcea7f038107e9e804f4f7d03d00e2cdf66fb3b0016044723221b466084442c01e200cc7a9de930100ec048eb9866057eafcf824738e8e7075bfaa86600048a4895fabf3e090e888039e80030a74000e1becdf60100004fe1d4fe9fc0028002c158b741207c361d037e82cd802c38ae3170d082ab2b932b014520643420a0a47d3f81c11138980e88803a7f03f677b0080071ae3a35c1d5f2f00900386c362bf0057e09057e000300a45d22e81b62fb17c3601e81409f0d8560d8741d80d800001c59ad84b6000713f8263626360644c744c74366400a09fc4fe027f4fe0500e001404fe01413fa7f0ca7f04fe9fc0a001403810ecec00060afc01a7f04fe0c1f26ce409779366790d86436720a5d3664c9c99025be414b6190003900e400012 (by decide +kernel)) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p3 : Invalid 13 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000141000000a08000005080000028400000141000000830000000000001800000006000000010000000040000000c0 12 4 :=
  (@Direct.sound 23 _ _ _ 12 _ 0x11e1c18146628c800e00a0e133b906899c060a0c786874818f08e0906086f4260a6650a4a14533380141c316f9b25f57e5c2d21424e4004834efce81b52502e1139984a0e4cefce81a51e83a0633f01cc1c20b0127ce45612a0e063023e0184083e2814002414c3c60b077e03033840efc0694741d03152a18670f250300541c3e130902c90a0e0ee9d2dd4fe5c2c27f0028aec1790014000122c19ae2c289ba1909c5b42414f68e8bd843a29ed0a4bea067251d17af8292fa819c95f3a005d00241a126527254809c8b5404b2ff07584f3ca61f5808a19d98dec6f1010796974818d43f49bf97740c67e0398384160242b4ca41d3551424da688d2a4bfc004f67698e808c40c8729393942c05c227130b41c42332307aea160003381df01624394839194246fe7dd030e9218452981d66120098481f00121f03a1f0e8066363b00800400120ce9d00e15b01400e11b014163000712baa83695f5474dfa9de9307a07a090ed5d3ae9b8eb6344de161628b0be53ba6a349a859d1d236e9eb5bdd1707c22d0b1c6dabe7dd371f6c6a24928586b67cf86b6dc36f81f0d84de565628b0be538d469350b074ba74e868cd60e81bff5a16757a8dbe85a5707c22d0b1b86dd03a066b0740ddfad0b17aba6c01740a6fe740d506a24928580ae077c1c2c6fe740c0000607a0712 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p4 : Invalid 12 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000a08000005080000028400000141000000830000000000000800000006000000010000000040000000c0 11 4 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 5 3 (by decide) (@Direct.sound 18 _ _ _ 3 _ 0x11ca4c3931b0ae2b1b0c8e5261c98d857158d864c95c560d95c560d99002800fd0028789811ce8eb30b8c5ba94323775984a190024050f13000fd008e7475985c62dd4a191bbacc250c8012001403933c801000a (by decide +kernel)) (heap 7 3 (by decide) (@Direct.sound 16 _ _ _ 3 _ 0x1426c3601b0c9f00d81b0c801d8014003b3bd80400ec00ecef60100ecdf6010ec3b33d87605026c0c86c33d876076090a (by decide +kernel)) (heap 34 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x5bd301d6839b97591b800e0742c31360e04f5190401d483890a160ee9816d073b3bb31d8098cc041eb41c3e9fc0e7c00e27f00388cc49a3249a10e1464ea160472294e2608a0d386a44fa64c2505270c92829327be2696fa7c64f0938489dd2e3742ee969ba068d0dd2e2e346be7400008afcdabf27095fa9857e1c83b06e80b0057e000b0a1d2baa83695f5474dfa9deb307a1e8000c2873613899200638d8c706da89c00b0e (by decide +kernel)) (heap 36 12 (by decide) p3 (heap 37 12 (by decide) (@Direct.sound 21 _ _ _ 12 _ 0x4b8b0a2768c83a0637f6fe84b0be4cb912d070fc87097d0b00e8197aa18da0eba6fedfd080b02f14dfdbfa12c2d7f83ac248805d0740ce4f800060a0cf8485ca4d4246476e4018dfdbfa101600b41d03522350902010501e36300c436b696c9bc49a160771d0ee0ea7f058d47226121cfba3ef617cc5beca191bbef61d432004877f4747ec21d0efe8525f5031928e8fd7c1497d40c64af9d007e80161c87030c8c8c8e50b2858a1bf8440c15805fe00244c22c9165072203e031838416024461a466fe1103003a00027f13f814186be341d0d8468f9df4027ce807ce800037f6fe7c05800220a00c57e6d5fabf009fe8eb30b8c5bab4723775982a39002457e0726f957e01057e050fe9efa07a02c381d8000b0e (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p5 : Invalid 12 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040400000a08000005080000028400000141000000830000000000000000000006000000090000000040000000c0 11 0 :=
  (@Direct.sound 27 _ _ _ 11 _ 0x154de99df990b36120e6e92e9df990b37002ff03866a77e642d9f85384a913d4641d030b8e8393160e04818efcc859bd20e818884839b86d00a77e740c524e67e1fb095210a0ae2c1c1a2677e740d4804fe01cf970458381d17f8074fe0700389930845fe01ce4142493a0cd102ff03834ffce818544c583ad44ffce8195190740c6fe4455613c9372356123ac456241cc834042b17aa230740cbc67747e10b8c8d0700ccfc29c2795e180aa2f9d53bf2ee81979bf91055848685232483a2849933f0fd84f624101088262c1c4233015584800500b121a13bf3ee8199ce3a3b015612ba02ac243e14246e106588289fcea7f324fe0ac374121c3a001c57e6d5fb384afdcc2bf0e41d837405802bf0005850e95d542301b4afaa3a6d183a6fb058003b37d804386c0038a9595d99585fe072a1fcfa12000708c4c64583aea63226322da0e44481833f038982c0cfc0e889598cce17f81c98c416ab9c57808693c1c7dd07000e2a23229951c54202274c693d98c8e83a70e1370af0160e16304210b2824684d001509064c8613c1f4319e3e00713f9d4feb49fc1993753f8243801c4aeaa0da57d51d36b4a124e13f9602cc0350dc5bb882c0d9a0d9a360043895b5403b1d3b730c81985ce1a6021374d99073136d53b730c81985ce1a602136c320ec74edcc320661738698084db0c9d094669000c05b26e8090672b00e65a76e6190330b9c34c0416c9ba0246b2d0bcdbb8824c4341b346c00819363419363464002810e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p6 : Invalid 11 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218000005080000028400000141000000830000000000000400000006000000010000000040000000c0 0 0 :=
  (@Direct.sound 29 _ _ _ 0 _ 0x21ac86719891901581d01e9909dc0e061cad961ddccff3016ee96c76116371b1b0267d02351a0b0315033613f4fe261d47501b0ee03a771d0018016800c320b33543a77f682c57e966c98386b6efed058ce76cb942d023de136009c0a416800c2d52f0030a6cf4f400a3a86a00325c15942074efed058cc5643395fa59b260e2b23bfb4162e90ccac833dd9032019c66e85a30a805031381480b54bc00c2864be3178ac9904fe64f400a642e4ee07030e564b0eee6ff980b774b23b08b1b8d8c8133e811a8d058182819909fa7f130ea3a80c87701d3b8e800c11ee6c0c8f588f60018640b484e13e642d2537c750d4065d435019000b4006642e0b33543a77f682c57e966c98386b2efed058ce764b942d023de132009c0a416800c2d52f0030a64f4f400a6411ee6c0c8f588f600186c0b484e13e6c2d2537c750d406dd43501b000b4006192e02c04fe6d3f9b00e027f369fc0e027f13f9b4fe6c0e06c0e86c013f9b4fe070a0029000243d059e8002428027280001802400ba000019e8031701b171b001a9c1b538d8745e0018005a00313f9b4fe6c0e05a00030a09fcca7f3209fc0a1c03aa80740361ba0b04fe6d3f81c4e39b4144c1881c0b9377b058e836e8d86c0e0b33543a77f682c57e964c9838efed058ba416804e05202d12f0030a1e801403607436009fcda7f038502d0001851d9d065d9d190c8014381915f8afcb9b15f9957e5d5f872000c57e2bfe4cf3c80c15fabf2eafc03831319131902e26362636192e5c00a0014039390136968090e6400b8642e001e99f40a014000a000050a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p7 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208000005080000028400000141000000830000000000000000000006000000010000000040000000c0 10 3 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 0 (by decide) p6 (heap 6 3 (by decide) (@Direct.sound 25 _ _ _ 3 _ 0x10e4b8791a809bb9667772ee0121900499390c868e81d1474033cc048679e4781bf72779e4781bf72779e4781bf7f9e4781bf7f93bc8010770f25c3ce66a02066ee1e4b879cdd4040339864c9981900cf30016190016002c0e44fe0939e406bb937cf2035dde4df2007937ce6010b8ee1e4b879ccd4040770f25c3ce6ea039806f30d9b33036019e6002c0c97e401200240e44fe0b00372cc9b94c006609390049cf2035dc9be7901aeef26f90020019e60243937ce60139e4cf20040c81736192e1c80900033339824392fc80112 (by decide +kernel)) (heap 34 11 (by decide) p5 (heap 36 11 (by decide) p4 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p8 : Invalid 11 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212000005080000028400000141000000830000000000000400000002000000010000000440000000c0 4 0 :=
  (@Direct.sound 30 _ _ _ 4 _ 0x13219364cd30d48006640027d6ba1f5d32190c807c1b746e8843e740000082b00913f800c019903262b260e89fc0800990c80983e591a9093f81cc86c4c4c0033200747a02e2e2600e042800008acac013217361b364cd30d480066c000c98ac983a27f020021903a1966986a40030006640c80643264c81900c85db58336b036012640fa038c87c1b746e8843e740000081d13f810010066403a1b66986a400300060065d6a49fc0e641311648c64006646c13eba74200dab2b004325cd87642b2b82cd62964068c80004c89fc0e003320711ba2474200cad093f81c006644c2b2b004c85c03a3d01717130070234000045656008640c864c990320191b04fae9d08032acac01321715f80afd5f8afc57eafd5fabf057e00900a015f9b09057e130d2bf57e02457e2bf0062bf15f80afc18002801a00180d0003001801d80115f9957e2bf057e09060027f13f82c001800000000906268d82683600b004fe9fcd81c189fc03874d8074d801c00000038100200afc003810ec008280005800c003262b260e89fc08008009fd3f9b0383133cc9857e0090013f824182b4c000c0060027f013f89fc0a0c0000001800702 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p9 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000005080000028400000141000000830000000000000000000002000000010000000440000000c0 10 1 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 4 (by decide) p8 (heap 6 0 (by decide) (@Direct.sound 29 _ _ _ 0 _ 0x794b90713905068ae53f85c37737db3b9bf8485f2191280d9189a391bf84859939e59394f15c064e4ae4141619d5866f81cbe724a2b0d31b7f91c1de4cf20e7075ce0ebb9ce3a01419c960693cdfc5849c8c9bf8b0904a0364341cf2024e41ce0db9c6c0283e42fc87208c072e206720313f87227f45c82808e40672779019c80c0b0349e6fe2c2ce464dfc58582501b21a0e790160382b2b94fe0e1a61ed930721d106860ae5a5b2d8e40028339e439016720e706dce3601419cf2679390390583e400283055f3288c8725d57cda236192e011b2341cf20243904fe5d3f827f013c800506254419b24ee544a41c066fe5d21605939e5d464e4a2b94ba28974db932e7075ce0ebb9ce3a01ce4537f2a124ee46fe74241818e7900e39c1b738d807e42fc8a6fe542c9dc8dfce8583031cf201c030600e182d031100739e4038e706dce3601ce4038017032170039048706 (by decide +kernel)) (heap 8 0 (by decide) (@Direct.sound 26 _ _ _ 0 _ 0x5c4d4d6cfa37f350b772d66df4001800c2a49f5b237f3b485b1641bfba1664f5e6b8b064f429a12eb9dc299747b0e2f5a82b5016da0030c800c6704e6737750000c55f680076b2325a90bb2cda338fbb8336b2770647b0e2f5a82b5016da399cf50000c322a1a9bf91e848dfd6120dfc8d4244801bd6a0a0dfd61207bc80300060030bb3827339bba800062afb4003b591b2d485d96ed19c7ddc1bb593b8363d8717ad415a80b6d1cce7a80006064bfaa86a6fe47a1637f585837f2350b12006f5a82837f58581ef200c137a98787034c158a9cdeb5057302818fa00019ef2779006000c7339ea01ec38bd6a0ad405b6800c00067a003000b805c00f40a01e8906 (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x8a77e542cdeb877e742c08ded8a5bd4002712681a2096e50003030032622b03179207698497103090000316c776c01a3a1a0ea5140151401c346c341b0a006a8f400d51e80161603901870d8190d86403758001201900048906 (by decide +kernel)) (heap 36 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x43e00304c1ce97f8246c06f82c4fe27f058d8c0c0c000243a0027f4fe7403833a00027f13f814189a00074740002024fe01c1ebbe2dd0ee8f5c0011d02ff0485e0244d8568f9d4d7d683a00b00200afc003810ec008067060c0d9000afc123a19f80900013f9d4fe07020c798b0a1f18300090f81d0f8740331b1d8040020009067400012726c04b2ff0487433f0125e697f82400481d00121b01d036160d87c360000030038139640cd0940002c016130074004fe9fce80706333cccc00afc021d0013fa7f13f89fc0a0c56980f51f13f8042dd0c0301b1d06c1b1d1b000000bd75588bac8e86debeac45d641d360f093fbe8385d6427f5d0700c982c984feba0e1d13f810010013fa7f3607062436064361900000ec021d99ecec005813b015f8244830000006000702 (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p10 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201000005080000028400000141000000830000000000000000000002000000010000000040000004c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 3 (by decide) (@Direct.sound 26 _ _ _ 3 _ 0x86544309a7239e5881856466064141bfba166401bf87485a1642a3258321a6bad0975be214cba3d80184679ae6c24324e0e9383a5c4e3a001411f131aa19b31505157da66cc5417364646719b232ce3eee0ce6c9dc191ec00c233cc18d50b9b0b0c8a9bfac241a6fe56c241bfac2406fe76c24e4002bf0489fd3f8142706c9c6c002998050b88f898d50cd98a828abed33662a0b9b236338cd91b671f7706f364ee0d8f6006119e60c6a85cd858192e00761da2112003743bb0287605054dfd6160d37f2b6160dfd616037f3b616720015f82c4fe9fc0a09830ee7918c0d30fa03300a069d4319985420a2bf15fabf15f82d3f8753fa7f000a138364e36001418d503d80184679ae6c240cc0286c0c86c33d876076090a00141d65dd902eeb6eed864b8000090120031d4066673048000512 (by decide +kernel)) (heap 4 1 (by decide) (@Direct.sound 21 _ _ _ 1 _ 0x2abe651190000061755f3688d8190c8642e0003321b0325c018000740160030000605c021a0145c421a00381c9c99e4e40e4160c7a0a3b000f454b639001800c002d05819032644fe9fc00489e4cf3c9c9cf20b0609fcba7f4fe000b0390013f99013f817939e41600cc8170b805d5f8027f2e9fc0a5c2e050a640b9b0c970004fe5d3fa7f13f809fc0a1c00048906 (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x961bcb4efc18583277e0c2c4d87c9681a8b400121682cb41c0e664c932bd01c15306b4449c93982823330cc09cb4168092d002d2d01623ac51d4758ae81d2d13f9d4fe03061ae9a3404c7a075af595d84ea100386cd7cd1a0e9a421d03a1b263d03ad7acaec27d0801ce9a421f00e9bf52ea00543203d0c14f4000e9bf4121cd1b0d06c2d0e363688d800000c32d8ea23a06c361b0c80003361d03666d1534cb64682d0002d0596827f329fc13f80374195db20168506249c260eefdd0b77e5a16f6363bf742cd8c729df9685a16c0d35f284be2897d59740ab842e2c24363df1ef8d8038259384c1c04b8ac5384c1c14c6f156366d5b124b6362e81570804b2e2c2c360a77eb091df9509470efd61203bf3a12e2639401ba3600e0070c8964e1307012e29384c1f10531dc558e9d56c492d8e8ba055c2012cb8b0b0366453bf5858efca85a3877eb0b01df9d0b7131ca003323d0001c4731986d121cd42403746c01c12c2e8157085c5848001c00381ad8a0c9ae8a366406010ea013f9b4fe070004870a (by decide +kernel)) (heap 34 11 (by decide) (@Direct.sound 18 _ _ _ 11 _ 0x114efca8597003bf3a16c5425800e8bfc02800140c2ff00a1121280d308490b5905000000a1b2701b9360a0c2bf05891d05820e0e0544300cb23ed8281d003a050d7c36993321290993321291af86c0036050b0a0d806c325851b32743664d81900000c800b0a (by decide +kernel)) (heap 36 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x10002d05418000127677d80c0e80afc57e2bf57e090e2bf15fabf57e0afc15f83066c03d013d9df6030333c381431940afc1200005a05c58b83424b016050afc120c60eda1207ce81d640240360743601d9df6031245d741b62fba361b01236b7406cec74013fa7f0c93e93f800153fa7f3236b13ebe743e9fce80053632f875901b3206c197c36c836194fe9fc0000a027f4fe0140329fc004850366400032afc005fe0153f994fe050a (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p11 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001880000028400000341000000830000000000000000000002000000010000000040000004c0 10 0 :=
  (@Direct.sound 32 _ _ _ 10 _ 0x13b8ed9faf0b3b14d37f573b3becec67ebc2c67e02cec6c0ed1d8b0b0bf658fbe7df0127617ec360126c1b3b362c02c58361d8ec06760ec066cecbf6763b019d80ec0605fb0a8eceee96db1d9ebb3b1dea0b424361dbb5febc256f6ba763b3b2ff5e12b6b5d3b2ff01216849d3b36ecf42dbb5febc256f68edfec1d050d8ecf476765febc256d6be765fe0242d090e9beced9faf0b0ec67ebc2c67e02c3b0edd9ddd1d9d8ef505a12076ecece8ecec77a82d0b03b074143b01d073b2e2e3b360a77d8762fbec34f63b01bd8367698ec066c3b00eeed9ff60606077760cffb430319ff62e06076ececd1d9d8ee699ff6840c01bb67fda0818d1d8d33fed440c199ff6840c67fd80ced9f80cecb817ec0b8743b361d0df61d8000b07df60dd8a68ec6c0ed1d8b090ecec67fd80fb2e767676027b3b3b007d9df6ece63a19ec76331b033d9d8760317d9df677d800907d854d3d8ec06f60d9da63b019b0ec03bbb5ffd818181ddd82ffed0c0c5ffd8b8181dbb3b3476763b9a5ffda103006ed7ff68206347634bffb5103065ffda10317ff6033b5fe033b32067b0321d0ecd87437d8760002c1f7d837629a3b1b03b4762c243b3b17ff603ec2fd95ececec05f6767600fb3bec00eeec1e0a0777600f07035766ce0a1d8027b1d8cc6c0cbb398e867b3b3b0ec0624003b0682807600d0703e7cf80b0ecec01876030edd9ddd1d9d8ee507678480761d8093befb3becefb00160cd876643619ec3b03b04833b0bf7d877d82bfec0e000c3870b00dffb0280321bff60500ececefb0018300e0e0edd898b1657e09090223b5d0503b83b02849d81d8000c39df677d800c18d8ca23205db1b446c325fb03b00a1d82bf2eafc15f8053b001870a1601bff60706437fec0e001d9d9df6003060141c1dbb13162cafc12223b5d0703b83b02848483b03b0001853becefb001831b1944640bb63688d864bf607601c3b057e5d5f82bf00e760030a1f13bec1c01ccf6001cc9dab37f2e16c59034d74a12e8a25d161d076a40070c80700b007002d16201c314b11632645b12436320e83b52002c01c320a00e37f2a120e00380dfce849176ac001c0385c0b007002d1007c4314b116366c5b12436360e83b52002c01c0c971401c6fe542c1c00701bf9d0b22ed5800ddf6183d00071acadda91c8e83800700b03a0ed4800e001c00e005c0c85c03b3bec061c28 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p12 : Invalid 10 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001880000028400000341000000830000000000000000000002000000010000000040000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 4 3 (by decide) (@Direct.sound 24 _ _ _ 3 _ 0x4b81774bba173b7377db9f207339caec5a0a1d973b2a39bbedcf90399ce5762d0502fd970a9774bba193b7377db9f207339caec5a0a1d85caf7df601c3b0029df7d801df676a40c003b14849d874e9d3a0b00ec0a39bbedcf90399ce5762d050ec0028a6efb53a40a65395d8b41c3b000e77d81d8760b0bd8057bec0ecec17d8072e0542e15ec3b000ec5872e1d950b8543b000160540b8540004830e (by decide +kernel)) (heap 32 10 (by decide) p11 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p13 : Invalid 11 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001180000028400000141000000830000000000000200000002000000010000000040000004c0 10 0 :=
  (@Direct.sound 27 _ _ _ 10 _ 0x80170f4b8000302e7a00cb8b14dfda859386fed42c9c2c5005c036a801b388080186f9000d9c41b540400c37c80d802b0b4dfed0582d37fb4160ac0067d0365a0300b950e80d86fe37f6a16dfed05970361bf8dfda85b7fb4165c0e802e05c013f970365a032e153d7618281275d52d269bfb7f6a165c21baa5a1a058197042d269bfb7f6a165c23d5618281275d50dd52d0d02c0cb820b85c00181b5400d9c40400c37c8006ce20daa020061be40170b97001970a81b5400d9c40400c37c8006ce20daa020061be406c01585a6ff682c169bfda0b056002fe81b2d019702e1b5400d9c40400c37c8006ce20daa020061be40000cb85c2a002c032027f0183000000a027f00c9689fc581903619000058503d05807a7a2c00019e803001800c0060192d13f8b0325a0030601703901827f001827f4fe5c120c13f974fe07060c3a0000003667d000e001d9df6033d33e9e80090a06400627f4fe27f4fe9fce81c2e9fd3f89fd3fa7f3a07329fcb8027f4fe27f4fe9fcd81c3b05817013fa7f02890325c0013f803001830e8000000d99f40048007677d80cf4cfa7a001c281900189fc4fe9fd3f9d0489fcba7f13fa7f4fe7412653f974fe009fc4fe9fd3f9b0489fcec1605c04fe9fc0a1c0c970004fe00c0060c016019000618862001d82c3a74321b360640582b0b4dfed0582d37fb4160ac0006cb4060190361900005850325a00306017039018000306640b9b0c970000b800302e0642e000070a24c81736192e00017000605c0c85c000121438 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p14 : Invalid 10 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001180000028400000141000000830000000000000200000002000000010000000040000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 3 3 (by decide) (@Direct.sound 17 _ _ _ 3 _ 0x205a0064b4061502e553f827f4fe6c121d82c001605c04fe9fc0a5c00b4280000502e0642e000090a05400a86609fcaa7f0280050a5c0a990b950003b028000512 (by decide +kernel)) (heap 4 4 (by decide) (@Direct.sound 17 _ _ _ 4 _ 0x205a0064b4061502e553f827f4fe6c0e1d82c001605c04fe9fc0a5c00b4280000502e0642e000070a05400a86a09fcaa7f0280050a5c0a990b950003b02800050e (by decide +kernel)) (heap 5 5 (by decide) (@Direct.sound 17 _ _ _ 5 _ 0x12b682c2b6a7f0028b039019e805c0f41da0014580000cf41600304fe00501654a81e81413fa7f2a0245952a07a0504fe553f807160540e406000b06 (by decide +kernel)) (heap 32 10 (by decide) p13 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p15 : Invalid 10 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001080000028400000141000000830000000000000000000002000000010000000040000000c0 9 6 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 4 0 (by decide) p14 (heap 7 0 (by decide) p12 (heap 32 10 (by decide) p10 (heap 33 10 (by decide) p9 (heap 35 10 (by decide) p7 (heap 36 10 (by decide) p2 (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p16 : Invalid 13 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000141000000a08000005040000028400000141000000830000000000001800000004000000030000000040000000c0 12 4 :=
  (@Direct.sound 24 _ _ _ 12 _ 0x47261c6e5261e53064a3014e2ca169899c98b7cb2bf2e562542792d0bc17010909ccc91831b06b093a32906673310218cfd9fa97ce99fab95950957e74741e0e0d3bf5768181866071d42c33bf576818caa261e115c2d030fbecfcb33f0009fe468315386c21ab09091309f09122df520902a0e05705a40c0827290b1de77ece060ef3bf67032bc9fa0e8784570b40c271683c940c13f89fc4fe014f8e0c0a9c2c00c287404c9fc0c14e865f0a7f03053ebb0a7f02ef9d0175d4fe1d2e00008597f96124dc8af0b5474652168185c4c5e10b09e4989b92c5849938758d090185a06be3d4c02400c28cfd9fb97ce99fbb9d9d093e9fc00185033028d1252b97fbb092cacd445c6322f4c06d052e362e12c24b1f0070c0c2806c01829a277e5ed035f171317842c257fbb0919817406d0506422601b414378d09b84c182864a77e7ed030e98ea22716860a4c01828cfcfb3f1267e091d8060a00305125c7cbbe170458485c58f8f74986e938b8b3d9e8d8dc0305360018285424009050626690739676c0417f82f902e02a82c39d404521ea162f9bf97b40c3efb3f2ccfc0020bcdc8acb01341612be12ff0709188266672b1021b267e7d9fa933f048ec030500182890c834321624161aa332c05742528d2a4bfc5fe99d84f60004220981c790b1481838c4ad050983c29c4c2b050f83930d840d00b120b4c648415c7cb99d4246fe7ed030eb2122d1e68183094fa86b8dec5b50910b686d6b577358287cdad36005307082c0184e13e749be1d005e6feb4c0c00e9d0016041aeba0d8d7dd1d37eb77aec1e87a00030a243cbb6ba0e8587e4ac12b1606a5b1399fa70346c5a0e8586db0d8099b7abfc3f46c261e115c2d036fe742c1db09bc2c10b1606cfd3ba3a47b57fba789ba3c20b85a0639b9b1574e9d345a0f35033a68d9f3e1aeda5e1743f5d221b9b157cf9f345a0f35030d74d8000dfce85837f3a16c9f41a1df15c1e061683c940c0016000502 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p17 : Invalid 12 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000a08000005040000028400000141000000830000000000000800000004000000030000000040000000c0 11 8 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 5 0 (by decide) (@Direct.sound 20 _ _ _ 0 _ 0x40c3831d1b88369be980889090d8cefd6818d02dbd8cc403be047e00183343bf0066c55c26d5636235a4436d569b82217a082911b032383018dc4741b4df4c04448486c677eb40c6816dec66201df023f000c19a1df803362ae136ab1b11ad22b4dc10db510bd041488d81936337f5a06340baf633100ef811f80060cd0dfc0186cd8cdfd6818d02ebd8cc403be047e001833437f0061b37aad6f910bd041488d96b7c8dea217a082911b0ae1365709b2b158d9b360655709d558e88d6910db55a6e0885e820a447432ab84eaac7446b48ad370436d442f4105223a1937aad6f910bd041488e96b7c8dea217a082911d0ae13a5709d2b158e9d3a1904fe27f04fe054fe0504fe27f013f8153f8140000a (by decide +kernel)) (heap 7 2 (by decide) (@Direct.sound 14 _ _ _ 2 _ 0x13676193b3619ececec00ec760efb37d8040eccf6004d8190d867b0ecc4ec460ecdf6010eccf60112 (by decide +kernel)) (heap 9 2 (by decide) (@Direct.sound 18 _ _ _ 2 _ 0x29fc0ca7f2ee53f838097001d82c4ffc9be53f80413f80b01868c9b9d84fe1f0d8740da7f04834640cdcec27f0f86c3a06d3f81d6bae89e189e101c4a19a40c02508d8b3a62e971398bac5d62e9789cc5d2e36c6e9152de120ba02427317d8bec5f2f13988bba6c62391d09262609e189d2038951348012029c6c53836090e06c2636064d94c743209fc01604d8190d864004fe0106 (by decide +kernel)) (heap 34 12 (by decide) (@Direct.sound 19 _ _ _ 12 _ 0x5bc3035616ef897649dc1d1903d492080efa50b1fc1be0b0e9e855a76d8f843d60e7cead75fcf715d055a76d8f7c2c60e3dc51d5febfc038ccc81c32c866d0706906b9322472180e6d4432681f08b3150b065e30904dd7b8e83dc06e8ce666306eacac2eeb331cc60652cac0090e0b4f2199c2730de24ac2f0bdbede64ac2f0bdbe68d06fb785cde171a35f310020e758ae87473ac51dc457eafce82c587333cc1bae4b7c42249ce377c97602f2775e4e63a0b353cbeee739e5f797de5f779ce797ddc75e6f98a96f8845f49ce377c9760239cf30bcc2f30bbce73c9ddf3ae67273d339c2039ca0924d0de98519c542c067333183742561775998e6303282560048704cc43206259684f50dba1b131104819d13d4d88ba74d06d2cb427a86df3627a9b317cf9a3600046bae86d0c92060401c03098185c2920128082368c76ebad5dfb5f84d5d3b743756aefdaf86a80be7cf8d9aa02f836864903023a6c0e0184c0c2e149009404174dd5abbf6be1aa02e9d3a366a80ba0da19240c0ba1b720019b86e59845180bb09ce7606d0c92060401c0309816fa4804a023f06ea7f0382b8d8ae0d800712 (by decide +kernel)) (heap 36 12 (by decide) p16 (heap 37 12 (by decide) (@Direct.sound 24 _ _ _ 12 _ 0x12ca968ca462321637f32166c342dc86f42c31190b6f2e9bf80b0fa7f0006145fe58494b42260c12bf5a5a17073e00e181851bcdfcc858bfc16240130f0811bc2d030e4fa13fc801c0013e2c50a163236e477032cdfc0587f18896878408de16818347d0b006b48878d8c0304fe27f13f8050ea7f0001851109dcd9b8cdfcfac20e018280c15b13727f0289d8765feec25d3a8c4c00c143e00e18185069bf975841d7f838489190051c01f000a7c00a1e80030a7400bba0f0030a2224afd5f9f03874b4aad3b6c7c21eb073e756babe5b8ae8aad3b6c7be1630716e28eaff5fe01d116e827dd738e8e7058dd03b000e1302ca16280ee84abf01da0ec426fe0206072e4e859b0301fd095feec246c2c1f43b0b018287c0029f00280bfc5fe19d8481337b58858907c0000084e21b344cdfc040c0175f3a683abb09d347cefa0112f8901d03e744c2241f0f875bfad03002c280020b148fd3144f40cafd5f8180212145b1d225a6e2d001836e86c58a47e98a27a0657eafc0c010b0a2d8e912d3716800c1b74362c523f4c513d032bf57e060084853a2c523f4c513d032bf57e060085853adcd9b8b400675b1574e9d341b07d4db1fad910b63e44b4dc5a00306df36dcd9b8b40067db157cf9f346c57e0014091748ba06d8bec5f0d807a05026fb37d9d800502 (by decide +kernel)) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p18 : Invalid 13 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008100000140800000a0800000504000002840000014100000083000000000000100000000c000000030000000040000000c0 12 4 :=
  (@Direct.sound 26 _ _ _ 12 _ 0x114efddfa32c2c4aee407012ccfc75849719d93585971b90e1e43d60718081a10639677eefd19616cfc2758482b8ba6021a121ca1092cafce8e83c1f91a0681c0413d9d3dcf7083f606f67b85e467a730fc81890f46120c9f19bfb7f7ed096e76206000386061414efd681808be337f6fedda125c25620614cfc761848200041c33bf5a061c226068187efb3f2ccfc0027f9003900604984907c98c91f0904800a03379dfb7030101379dfb703046c0d0309ccfed0ec2410f25030b5725d08489fc0a000ef8ae00614000f74f74700c29d4fe00030a0600cbfd7fa10003f67676028a72065090878c3c66fe022a109e46826772879240c08e2161e095876d0b1e49bf8021202ca1451cafd69685c1c00e4606141424f0e15b396878c6521f4c0d091e56561a1238001c3030a131667e3ac24253bf2e303126fe023a1095fe2ff0429200a0a18d2a4cfc76184f61d04043960068c1921946a4efcf8c0c3a63a48dc91305ad60a243632202c2365224685480a0cdfc3d09060005391aff2283807061605cb3f392b09e7d070468c8e7912c041c0005060001c67e13ac246c36058a273c537f0042471217f820c91699e186c64405846ca448d0a901419bf86a120c068c212392c45a67f687613e80e0a3cc43306c21605a000c28e000018509931b753f922e4ba592c2a89be5ba4e3138be3753f92262713893f82f0dd4fe090e843a1f03a3c61c0603f1f00000e1c030a1c05fe77c83f27db0117f8bfc10a596142cd11fba12bf01ca0fc8cc043845f0b7f6fe99bb425f847c40c38fdd37f2e68187efb3f2ccfc00272b440ce824f85bfb7f4c9da1221cb906206ec181828f269ee107ec0c33002bd8da842f656a46852f2019c1e60624000284c1d64a5fe0083f6000439908983298383db0c0d460e1c144c00050f8b0503c5018382ff5429664a2c2ba828f37f3e681871eb202f20b08ea0a05a0140002805f020e818408e818103400146be68220e8d84d1f3a0e0501b4c6c0a90bfc003f3c80b0126054842c231805be3200680800000b0e14f40dfa640641e9eaff5fe740fc9de7d009e9e8243d3df45fe0be4162ce81b0e86c00f4020c2a5d48f99f82ce9e23697523e67e093a788d87babee8cfc16cfc1274365c2e978b8ba170ba5e2e2e81efafbe33f05b3f04874d807e3001829f06e3e0262124a64c3b99f82dd8cc01c3030a1d09000051c9881800c9984a64c1f8c0060a7c1b8f87733f04bb198038606143a1207262060005000e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p19 : Invalid 12 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041800000a0800000504000002840000014100000083000000000000080000000c000000030000000040000000c0 3 0 :=
  (@Direct.sound 25 _ _ _ 3 _ 0x5e8895c26db574cac1a506c26c375f7e84a4efc6848677e4cd0909ba5277e34049396b2f440c23db360277e3425df8d0124db60809bdb6c99106c49fbe9cfcfe7e27c2512793849fda4d424d8f5b376dd36642773d9dc1f606f40246db0761c8c2c260c6feb63793b83ec0cd84332ff15b0d42b424ae0ab030dbdb1e0e0059bf4ad8600c000002e00485e568818169dc1e6063bf1a1266005361935b77fc9217cad1031db28f9ccee0f30372d9e3e3176c181a123db1ed9e23e49692165e684a76cf3f7d39f9fcfc4f848d9909dcd9ac9790d5b366dd9ecee0fb037adba760f41ee326f4c9fc2829b6e0126d2f21dc1f6066db374a4dfc6809272d65e88184dfc68092df37c349a84998014d824e611f0c346120c89bf8d097f84dfc12dfc6849b05d1f0f1747c3c5d34361220abe36322427d282a2c00051224ae0ab03068c2419bf8d090d991676076dd3b0e4616fadc6ded9b84eef9b004c06c6cc84ee6cd64bc86ae9d3aecf67707d81bd75d3b07a0f71937a64fe1414eb70093a9790ee0fb033ad9ba5277e34049396b2f440c277e340496f9be1a4d424cc00a1b6b3569d87230b7d6ee80260e8ec1e83dc64de993f85053edc0244bc87707d818dbaeb02e9d3af67d81746b661b4002c260c660050d9967b99ac3c38b604c1be4207cad1031c5b28f8cee0f3030f16dedb8dbdb000001700242824e611f0c346120c89df8d097f84efc12efc6849b05b1f0f16c7c3c5b34361220abe36322427d282a2c00051224ae0ab03068c2419df8d0936359ab4ec39185beb76c01306c760f41ee326f4c9fc2829f6e01225e43b83ec0c6db75816cd9b7b3ec0b635b30da00161306330029b0c8019a8041e8053d00a06c19a8c6ca4ac6cd0339497f9360c250101da5636681b70dc3f0dd4fe0b1e95c60030556574cac0022606818619f82120005000286c0d0305e83050993f8144fe000c280038700c28dd293bf1a0249ca597a20613bf1a024b7cdf0924a1235b30da001613063300281b13033f042405fe0503b43c1c00000024280014f400061406e9dc2760771b1dc1b001606417f9212352eaf2f4c64e93072d7819905968386bc0c4d6d69b801836d865312167a0e5af03362cb41c35e066db3700336d8d9b3668320bd3644d7569b801836e996cdc00ceb63a74e9a32027f028000502 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p20 : Invalid 12 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000a0800000504000002840000014100000083000000000000000000000c000000030000000040000000c0 11 0 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 4 3 (by decide) p19 (heap 7 2 (by decide) (@Direct.sound 24 _ _ _ 2 _ 0x1798c7b3b463eede83a30589093676136d19a8df676145097c512fab2683b264b638ae2c2437da37fb46ff65bfd8043b2e3ec680a5063d971f6340528491bc518d9b46c49248d89a0ec992d8e20b8b0b4a360a1c28588c3950b009bb118ec0fd89bbd96ef6013103864ecb8fb1a02941d971f6340714a124771463a751b124923a2683b264b63882e2c2d283667b143850911872a1201376231d81fb00cf3088f40620709bb13a47607ec4ddecb77b008252683b264b638ae2c240c40e7676070360643619ec3b0eccf6010e (by decide +kernel)) (heap 34 12 (by decide) (@Direct.sound 17 _ _ _ 12 _ 0x1546c726df010dc98c4dca166c6898183849c24f4304818ae4215c213a0e230f8840fb3f03abf57e7c0ef60df03898b33f542491239357c0413544d8961212b8b2a25fe57c83970c6845e1930156125c4e12e085584960319e3e0184f07c038843a1f03a01c4aeaa13532c818902904c6606170ac805a0248da329baab327cd7e152ea9ba1b2b327cd7c25405f3e7d2c95017c13532c81891d362904c6606170ac805a024ba6cacc9f35f0950174e9d4b25405d04d4cb20625d0d8a49d3724c228c0498ce713026a6590312052098cc0b7d6402d0102a078b7710482b8d8ae0d80090e (by decide +kernel)) (heap 36 12 (by decide) p18 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p21 : Invalid 11 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000218000005040000028400000141000000830000000000000400000004000000030000000040000000c0 0 0 :=
  (@Direct.sound 30 _ _ _ 0 _ 0x2260ed6458581bfb606642e0c86feef071bf8d032d6b053254764589064137f01f66413076b22c5c190dfdde0e37f1a065ad60a64a8ec8b0b037f6c0cc8483209bf80fb3202a2226c8444d90540173d0b0bd414fc0b0bd414fc5cf41f8fc00326263d0066432640c864192b5a1ea9003378018755ad0019bc7aa400c3aea1dfbbc1cee077eef073b9d40642e2ee052c2c381a764b0bb814b0b0e069d92c6c6c6416e9e8d81a066409a8feb06877c170581991e8d81a066416e826a3fac1a1df05c1606646af865abe19750cfdde0ee7033f7783b9cea0c85cf42c2f5053f02c2f5053f173d07e3f000c192b5a1ea9003378018655ad0019bc7aa400c322a82823e05047d54190b4858f8ea1dfbbc1cee0c85a42c7c1dfbbc1cee75065d433f77839dc0cfdde0e773a8320ec2b16b582968ac5ad60a0ec5a0033217366c0d86c192b5a1ea9003378018755ad0019bc7aa400c3aea1dfbbc1cee077eef073b9d406cc8c95ad0f548019bc00c36ad6800cde3d520061b1541411f02823eaa0d85a42c7c750efdde0e7706c2d2163e0efdde0e773a836ea1bfbbc1cee06feef073b9d41b076158b5ac14b4562d6b050762d001864b827f0289fc4fe27f00a27f02827f13f89fc02801b0b0b00d51b0d00b0030a002c06a8d8680580185036161600161e82c01602e51707cf8014001876030b945c1f3e005005800061d80c0542c0dfcd0b01606fe68580a803d0065c685a163c0b42c78b8d03c3c003076158b52c14b4562d4b050762d001827f13f89fc13f809fc0280000b0057e5c0c85c15f8002c2990b990b97011c1b4e471b11c1b0380238369c8e36238360700058030a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p22 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208000005040000028400000141000000830000000000000000000004000000030000000040000000c0 10 1 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 0 (by decide) p21 (heap 6 0 (by decide) (@Direct.sound 28 _ _ _ 0 _ 0x5ddb8d8b2f31c920a1273c9c8f03327251c9d14743b1d73c8e0674e4cf2763a39e47030326473c9c81cc8965a0ea59683a965a3a965a3a072030a0ef81e6790b3be0b9c0a3273c9e0664e5ecf473c8e060643933c9c99391616e5be5074ae793bc8b0b72df283a57f93bcf2721c82ce7900e8721c82c18141c8f030e7939039c9de7901f264e4e4e7901273c9de790061c9c81c3a06cf86c0e4061439393903f2171df03ccf21677c1738146ce793c0cd9cbd9e8e791c0c0d8726f93936722c2dcb7ca0e95cf27791616e5be5074aff2779e4e439059cf201d0e4390583028391e061cf27207393bcf203e433c97e43913f827f442e44fe0513f8140e4e7901673c9de790061c9c81c04c679839e40e4ef2030a1d0367c36072030a001cf2779e40184dc873c9cf27207039393903a575506d2bea8e9b62026000121c9be790185394fe653f89fc04fe090a072030a0640b8642e000064e40e00720b17c97e4e4004830a (by decide +kernel)) (heap 35 11 (by decide) p20 (heap 36 11 (by decide) p17 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p23 : Invalid 11 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201000005040000028400000141000000830000000000000000000000000000030000000040000004c0 10 0 :=
  (@Direct.sound 29 _ _ _ 10 _ 0x154efca985bb8028cfcb09297f8b83a7160a3bf3a6166540f500153f81444d93f815d33f3a12e938b0519f8256b2363d1708b80a4e160a177c2f0050ccbfc9838901305c22e0284c2400270b0500280144c9802b244c9bf8a84aff0f070340cb4127160a0054fe27f13f80519f9612a9bc26fe3a120141a24cfca84964e2c142e2e0296aa36b6d04b1219f8240123dda195a6c74919b62d3a12b4723a0a0050ae0e95c740280afcd81d0d82bf000585f4dfa7a07a0b0a06c0e86c03b3bec061402828b158b2ff0f0754e938b05138b050180ab073a18f0a7ac58287be7be5c0500a9fc4fe27f00a0667e8c0fe84c152c960284562a72ff17074c28727160a0250b8e41419c05941d302bf3e0843e0afc057e070a5c5df2b153160a5a45a5fe4c1c9d11b5b68310c899647368484e160a310ad36180bd1d89ad2c1ce8b4b070be13e5e00a158a3dd1ac60e5f581ac60e5f58ac51ee85e2f00506ba68220d8d7cd1d365c34a0213f9a0eac04c1bb682c1d06dd1b0d81c280190361902d058002c28244c0320eee1935b9e48819b9bc6e2c484b7f2e90b0c8589093203a05a3c37f2e90b52c85c583228c86c69ae9425d53b2f7458512e8d907600690bcfa31c57161219470751c1d471d471d000382ba2253583c59f413188c838abed13188c83e248c888f9892328909f2c8370671249906e0c8d907600690bcfa31c406b07817161619050e142c0330dfdad8480e542c06fef6c2544007804fe9fc039e8244706d1c6c000e188070003705a1692112002f006eb35a070b40e1715d1129ac1e2cfa098c4641c55f6898c4641f1246c447cc491b4484f9641b8378920c83706c6c83b003485e7d18e203583c0b8b0b0325c50e14240330dfdad8580e542406fef6c2d44007804fe9fc039e82c03261e6b73c8d606181c183d016c45090b44a1ac3e09817210713f8753fa7f00039e9e82c4706d1c6c000e03583c02641d801a42f3e8c715c584806201c00039b032743666d6e02d02d0487035927640b9ad93b6192e000f0009012000d65e00c4ce20900003890a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p24 : Invalid 12 5 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410000008010000010c0000028400000141000000830000000000000800000002000000030000000040000004c0 10 532 :=
  (@Direct.sound 26 _ _ _ 10 _ 0x2131e9df9f093bdd74667e3c2c13b0b2e55c77e5c25bc6eeb9dcee4d700b96f9618b8b48a1201d81185300a8db900633f0163cb8c24b828b8589092e00ba03b2e5c58e4065c2c4b652e793d0936b025b27bd96cec2ad82c2939e4f42d31b0ec74ca0854942bf0182bf019b0019b1d53374004c04c00302db5716e8242eece99410a92857e030d9b1b8019b6cdc6dc80336d8057e030066c0d8ce767306ead661f75d98e7303296b300242e6c17faa84ad7df8eff1b3b273bf839b159e939dfc1c7b3d00706dd00121b567a4e77f073aacf49cefe0e75b0073ad8e9d741b03bfdb1ecf401c1b7cdb600e7db1f3ee8d80afc57e01c01853d3d3d37e814b8d436dece5b002187850afc064b60816d8840d50ae90a05ba50b2432378dd11b4c3d0b4c2bf019b19319c99a886a682f87916710b0d8ea9874cfc19a0633f066818cfc19a06ee1dc0f70ccfc681bd8ddd9ec12821533f1a0614cfd9f8d0367e6818cfc6819382272a19f80319fb3f224e0019f97681b3f0103067e030589ea1e77e742c4fe36b5a41477e542cdd21b409c0a405a2da0120c2d0b8b2ba6e91b0172a0a8b86e91b0170eba3406cebe3474d9d36ee93b000ee363b83600b0628d89bd0d8b43d3be8140dea1f40a889bd0b82245a07a00cf7d37e8140d81d0d807a6fd02832e5e1813b092e5d2a2e01aa152402da50939018ae565306ead661f75594e5302a96b3002467e00c2d1ce3639c1b04832e07444641364ba9805df5caad54bc26e5848abad2efae54aad5e5372c2d3a64d685c0f4003d3be814b8a4744e9935a17523e746d3740174e9935a0da4e802e29c46e30e1b4dba0e67276820a9a1be1067150b02e29ac1b6e6b5a746626f4382b7537a4c3c940c001800cb40c1ad241b6a671ab4d85099d37a36de80303858c03361400318707d871f0060032ece91b03b9d9cc1ba95987dd76739cc0ea4acc0092e3aa66e8009809800605b6802e805c5ba0b0f4dfa050b4738d8e706c160cb85c5803d0cfc0483850b064cfc0480000e542c00600093e1b0e81b04802bf00600f90738d8e706c160c3d33e81400c81d82c1cc8682c1cdb736366dd0656c07b237363a75d19015fabf320b006140d99014e3629c1b0581d0c86c0c8241bb098d81976531d0c96800c28 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p25 : Invalid 11 5 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110000010c0000028400000141000000830000000000000400000002000000030000000040000004c0 10 4 :=
  (@Direct.sound 24 _ _ _ 10 _ 0x971600f433f0160e14241933f0160000395090018002cf86c3a06c1600afc01803e41ce3639c1b04830f4cfa05078704ca1e030713f8340e0e01838e07009cc42c1a84e000f7499c38000e3dcf60006058b76d048760001c59f0d8740d87203121b0321b0cfa1e87a67d02890c800760b07321a0b0736dcd8d9b74190f656c0dcd8e9d7464057e655f82401850682151200079bf9d0b00142c2669bf950b000e6403a160000ecec0a7ce874000a02bf0060030ec06274c9fc9904a0a4c7738980263b03df1b02f0502a0b8b76d0486e361b8360024360643619f7d08dc801efa6fd0287a67d0283036640538d8a706c12074321b0320b0675b34064eba68d993664aa22e0007419746400a0c017400ea99ba0026026001816dab8b74121e9bf40a0b13d43cefce8589fc6d6a4828efca859ba43681381480b45b4024185a01b03a1b00f4dfa0506168e71b1ce0d82418ec2636065d94c74325a0030a27f13f9d4fe9fc0e27f02e9fc4fe753fa7f03994fe5d3f89fc4fe6d3fa7f0389fcb416005c4fe9fc048532640b9b3617015f8afc038030a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p26 : Invalid 11 4 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010c0000028400000141000000830000000000000000000002000000030000000040000004c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 2 10 (by decide) (@Direct.sound 15 _ _ _ 10 _ 0x80b402d00afc57e01fd3df40fd9df60300c9857e09090740483a01d06dd1b0d9b04874e864366c0c8070c81736192e00000680d002bf32afc120240480000912 (by decide +kernel)) (heap 4 10 (by decide) p25 (heap 9 10 (by decide) (@Direct.sound 16 _ _ _ 10 _ 0x202d0086213fa7f0289fc4fe0513fa7f4fe6d3f8141327f00e8054a06e93fa10504fe27f0289fcda7f0289fcca7f028 (by decide +kernel)) (heap 32 10 (by decide) (@Direct.sound 21 _ _ _ 10 _ 0x2ab6d2efae54aad5e1372c245236274c9ad360a6b06db9ad69d1989bd0e0add4de930f050300060032d61c1f61c7c019b1d53374004c04c00302db5716e82c2e74441904d92ea60177d72a556af29b96166d48f9b1b49d01b130d74b590dea1bbad6c2897eeb70c6c4dfec00ccbadc1c2c6019d6c280067461c1f61c7c0186c05d00b8b74161703d000f4efa050f4dfa052e369ba013a64d68274c9ad06d3740000c2e09446e30e1b4db6009b6a6520b48d8e67276824a9a1be146715090d82c4f50f3bf3a1227f1b5ad20a3bf2a126e90da04e05202d16d00b061685c535836dcd6b4e8cc4de87056ea6f49878a8180030019681835a4836d4ce3569b0a133a6f46dbd006070b18066c2800630e0fb0e3e00c00601b03a1b00f4dfa05065d9d23601cce4ed04153437c20ce2a160ee767306ea5661f75d9ce7303a92b300240b4738d8e706c160cb8 (by decide +kernel)) (heap 33 10 (by decide) (@Direct.sound 24 _ _ _ 10 _ 0x154cfc909572f5db33f1c243d76e19b860606818f5c340c7aed99f9212deb93b86f73602d0b8010c3c2857e03240ba029df8d070933f2612480681833bf1a0e1d21b01a061757e7a77d0297390197132bf3d43e814bb3f4fe4c2475d2068de5e19bfa75d9fa7f242413b092ebae12b2f442b781c0c75d70122d0b84d767e3848fae1a9dfb7341d5d71a6fedd705ba50b2418585799f8d499f9309f4f8e0a9638baecfc26264975c1d46c4efdf9a0eeebaf1c7623b33f2424dd2baf1334cfc9092e0d068182da5092e191bc6f88e4065d30542d30afc060000cf4019719742ec67266a25a9a0be1e559c42c15caca60dd1acc3eeab29ca60550d66004970b875d1a03675f1a3a6ce9b7749d800771b1dc1b005830001fa6fd029704a2371870da6db004db532905a46c73393b41254d0df0a338a8486c1627a879df9d0913f8dad69051df950937486d0270290168b6805830b43229ac1b6e6b5a746626f4382b7537a4c3c540c001800cb40c1ad241b6a671ab4d85099d37a36de80303858c03361400318707d871f00600300d81d0d807a6fd028319d23601cce4ed04153437c20ce2a160ee767306ea5661f75d9ce7303a92b300240b4738d8e706c160c2e (by decide +kernel)) (heap 36 10 (by decide) p24 (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p27 : Invalid 10 4 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c0000028400000141000000830000000000000000000002000000030000000040000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 3 2 (by decide) (@Direct.sound 27 _ _ _ 2 _ 0x44803899599faa859b9bc6e00ecfcb8585c00e5c0101e10a99f970b2e17160b9082c170d8d35b16eb6096d9d97b62c29393a8d8d30760052179918e201c2e01c0bc464ac1f9320038abad0074f926c42e1dd7c5267a57c4447ce94c1b82e9f24d889306e0b8d30760052179918e202b07800385c2e2c007007c33f4212001c064cfd0848007813f81c03801c038000b82d00d6848003c1681cb40e150bc464ac1f9320038abad0074f926c4321dd9c5267a59c4447ce94c1b8329f24d881306e0c8d30760052179918e202b0780038172a5c5800e00f867e842c00380c99fa10b000f027f0380701e1c29287958039681c70380f4001c0b82e01f001c4fe6d3f81c03801c0560f00930760052179918e201c003801ed2f69681682438005402a000090e (by decide +kernel)) (heap 4 3 (by decide) (@Direct.sound 23 _ _ _ 3 _ 0x2d938e97024243ae5c4e009090b80765c0003855b271d3204848764c89c012121900ec2e170b854000e5c3205ca81386dc9d030681804e0012120f5a74243a9fc0028027f00e01d9df6760500381d876050ec363b00e6c001c3b00e0001c803000600000240b404806c00487a0703b028000713f974fe5c00e76076050e1c95e43900e5402e54b854000048030a (by decide +kernel)) (heap 32 10 (by decide) p26 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p28 : Invalid 10 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001040000028400000141000000830000000000000000000000000000030000000040000000c0 9 2 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 3 0 (by decide) p27 (heap 32 10 (by decide) p23 (heap 35 10 (by decide) p22 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p29 : Invalid 12 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000a08000005020000028400000141000000830000000000000800000004000000010000000240000000c0 11 9 :=
  (@Direct.sound 26 _ _ _ 11 _ 0x2d601bf830b00185c05ef80b0b2ff2c24a020a12bf57e001c7d871f1c30b01bf830b00f800db93f937d3fb5800627f13fa7f013f807161af8d0743611a3e77d008ec40422216009fc0067a9de93011ac2ff5fe84123b87784fbbf00048732ff0488df36f8005327f1093fa20a6df01a021d3e743a00023230140282bf001201c00383018485070657e0070bba7c37400006baf9d341d5d84e9a3e77d009d3a005000c6c2bf15f804c8011be6df0009f0125e5e0106c741d1b1d1d0008ebe741d1d84e8f9d0008ebe741d1d84e8e8010e9b057e0afc15fabf15f80400280afc020c017f83942790c053005c2f7c57e0909881585806020a33f67e7c04abf57e001c139885800afc57e094fe7d3fb58006dc6a002ae360627f3a9fcea7f00008001413fa7f07e9e8046b0bfcb0954ae00068485b1a1233f67e7c048f037be0247b1a9358487940c5febfd0824370bdf00488d00d60eaecba06b00024bcb0054485fe09004895f541d4b0aa3e74338a029832001209fc3a9fc013f81409d000874d800000400ea7f4fe000702dd460281d0367c362bf009b00083108585fe0ed090790e12002c1f809c0017d3d009f3e01c0210143ee9f0dd0000182c0415903280828105000a04414101056c61f8292b01055401051b7537477400200f6fbdbeafc72bf0081af8d0743611a3e74002b5f6a0ead85a8f9d720149c86661200000c38bae979a0daebe5e68e9b000ad74d28fac8e86d6be6947d641d360f293f9a8187d6427f3503033162c584fe4a06074284fe090013f9b4fe030a043627213627fb495481b5db3613813fda4aa40c3601b0c9b13909d13fda0a240daee9d09c09fed0512061d003664000e0753f80c003a9fc060009fc1e0e009fc01e1227f000a00c03a9fc0606d3f801c001827f4fe194fe09fc4fe050002803026c0c86c3200001d8043b33d9d800b0276027f028507c87207ad86c33c82d6c3619e79039000e79394fe0be4e790581c8001c0835fe09362ff049b0caff049b17f824d8657f82436bfc121b3664329fc5febfce80b13f8bfceaff012009fc5827f120002c0000e024bcbc022596836965a360010048000b000e5e5e0112cb41b4b2d1b00080050028014057e0106 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p30 : Invalid 12 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000a0800000502000002840000014100000083000000000000000000000c000000010000000240000000c0 11 1 :=
  (@Direct.sound 26 _ _ _ 11 _ 0x2a945677e585845a0e160c017943c804b3bf2c2c733f18582009b41c57eafc00380a87bf242f67a121f8d97be7c0f0b018232839500cfed0c3f8484ca0e09088400e000cfa7f0019f000e143014018bfce8cf11f66642400e9fc4fe9fc04fe02c3fa7a011319d8d85865fe8403800858008584197f8941f9008e2160a1ad68d8e065601283802838afd5f80071528aca468482b9497be7c15090933f2858d8f42cec9a162858b5ca0629050b006a0e2584ad33fb430fe1201025ad5b1c0c1eab5ece062bf3eafc502bf15fb7f521200030e1f000e257d50752c2a8f9d4fe9fc9813f809fc121c3a003c2f7405872f360474afc57e010d941c1884226590b4243e00112bea83a961547cea7f6604fe027f13f81439d00089931d0e9b4c98e874d9b03600033c47d99909000019e23eccc8480007153ff32166e16d958dc8ce026cffcc859127f37c40cac2ff16839a0300c2d07060e8c1c784d01808001d5f801c00e26000fc9c84c0492372004ba2251527f0f8818b292ad070029603572480970c1a0e583e01c00001602403835d347b2934927f62061d0d8d7cd1eca4d249fd88181d369fd18020fa7f0187b2934927f620607d3f80c058a2c04583e9fc061d4fe003036000c082c01b0322c06cc9d0d994fe9fc5fe757fa7f03f677b008027f13f81401c0dc9c9de4021d9dec02027f4fe27f4fe9fc5fe0b0162f91d06f91d1b3900e035e5811000243a06c3a1b0013f81c49b00082c035d020d8d7c08e9b0600e4df2010a01412b6a83295d546ccabf47295f802bf057e655fabf038136064e8643200706 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p31 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000208000005020000028400000141000000830000000000000000000004000000010000000240000000c0 10 3 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 1 (by decide) (@Direct.sound 27 _ _ _ 1 _ 0xb6bc0c86405025fe190e80046d780a04bfc32190c81d00080640c805cbc3219032078327400264002032080c8190c80604b3383e742c228f9d22f9d44000002438075bf9d039903a1b00c972f0c81e0c990321d0009900080c864320203201810cce0f9d0b08a3e758be75100000090e037f3a7412640e86c0325cc990032074320640e8640c85d3fa7f13fa7f4fe27f4fe9fcec0200913f81987500040e89fd3f80070213f9d13f89fc12000400e27f0213f9d13f89fc0e0661d400103a27f4fe002400087272010ec0200740021b000874002006c00200027f03c9cf272011601b000043600009c99e4ac537f6a164e1bfb50b27158a0e400281000a0640b8642eafc15f802bf1604b827f0015f850000285000028502 (by decide +kernel)) (heap 8 0 (by decide) (@Direct.sound 26 _ _ _ 0 _ 0x5c4f4d6cfa37f350b770d66df4001800c2a49f5b237f3b485b1641bfba1664f5e6b8b064f429a12eb9dc299747b0e2f5e82bd016da0030c800c6704e673f550000c55f680076b2325a90bb2cda338fbb8336b2770647b0e2f5e82bd016da399cfd0000c322a1e9bf91e848dfd6120dfc8d4244801bd4a0a0dfd61207bc80300060030bb3827339faa800062afb4003b591b2d485d96ed19c7ddc1bb593b8363d8717af415e80b6d1cce7e80006064bfaa87a6fe47a1637f585837f2350b12006f5282837f58581ef200c137a98787034c158a9cdea5057302818fa00019ef2779006000c7339fa01ec38bd7a0af405b6800c00067a003000b805c00f40a01e8906 (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x229df950b77000c77e742c881819f9612000c57e2bf0588624308c188818aed0edf6e5c03001800c440cfcfc24001969682c0018193000d916818086206037f75090f800c14000c32d4818018afcfabf140afc57ecfd7848000c3800319f961237f7d090d33f3f090006000c4383a871d03c1c00c344c0c4c003001800edf6e5c03198c8006000c0018d7c083a361023e75a80d2f25958280000706000c4fe2327f720a9fd6cd8da7f0d1f12c593f87d3f9b5efaf7d593f8144fe27f13f89baac9fc0a9fc329fc4fe27f011093f89baac9fc0a27f13f8140d8190d8653f827f013f81c28336064361900d96000a06400028506 (by decide +kernel)) (heap 35 11 (by decide) p30 (heap 36 11 (by decide) p29 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p32 : Invalid 12 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000a02000005020000028400000141000000830000000000000000000008000000010000000640000000c0 11 0 :=
  (@Direct.sound 27 _ _ _ 11 _ 0x553bf2a616ee1dfac98586cafc6808cfcb09297f8007320d011df9d30b06061dfac985b4802ef86057e05113633b3a67e7425d1906808993f8049fc1052ef86e32f801a021ccbfc0e17805f7c6d78044b19eabeb41d4b19eabeb41d4b19eac2b4752c67ab0ad1d0008d8e83a363a3a00113262cbfd509ec000b224c9bf8a84aff000e070301071650119a55199385ca905000015f80467e58487942d5378464646848dfc7424d95fad01068933f2a1258c834245df2df36f800041afba0e8d85d1f3a9fdd813f809fc4fe0512a4bea16ba919ed075497d42d752fa6c677c0e99ed1f4d8cf087ce80cd00011ed785e011f4b41780402f0085e011b0a507c6c69484fbd005e010e178052bea83a961547cedee45e05e09022575506d2bea8e9b57eb657eb7b42bf5b2dca057e48280afc0057e050266ead8c8c0020a2eba67740dad8c66ea3000828bae99dd036baf99df0daebe677c360010576651012cdfc1ac24cc0cda0e597f8007ec000aa74f31933d090fc21a83c2c063636020c04040ac1406426ff68f612840c5a7829993c29ccc0cc1c67e0641a0200726f86057e050333f003f615640421eccefc5598499397f8007efb4c15014c2872b85481509012870c3c26c5405337f06b096253bf1766126636537fb47b09338183c20a66060f584144b0aa0fa58d5213eafc90afc057e090e000386161c4afaa0ea58551f3a19c503cc19000704fe1d4fe009fc0a052fa4752fa474e87cbc91906808247cbc641a02001c54a579abd7f81ef135e4af2c0070bc02257d50752c2a8f9dbd982f02f2f048100c9196c8cbe15b00dc1d12575509b196c8c88360648cb6465f0ad806e0e8ba6cab59f35f0952174e9d4b25485d04d8cb64645d0da319baaad67cd7e132e99ba1b2ad67cd7c25485f3e7d2c95217c13632d91911d36c409e3064cfd9831283b32dce6600c9196c2f7d6c0370704d8cb6464406eab27f028238368e360005020381ddb776f414ec37d9d9405bb0ff66c7be3df6eec0a767676027b0375bbb02f619ececec05f6002ec013d81baddd814ecec0a06c0c86c33d87600242815633b6676c0cab19dd33ba1b32009434dfc1a8580d37f06a16094009fc0a0000502 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p33 : Invalid 11 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000005020000028400000141000000830000000000000000000000000000010000000640000000c0 10 1 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 0 (by decide) (@Direct.sound 28 _ _ _ 0 _ 0xb89a0f0afd5fb9074ac8b20324862848037f4e90b62c837f742cc8583228c869ae9425d2fc8512e876071016dab8b090c9b83a6e0e9f1b8e8001467c4e6a8138b45c1455f6938b45c16d2464271692324e3e6e0cda48dc190ec0e202db473540b8b0b0c82869bf95b091bfac241bf9db09310037f5848077d8050121b8366e3600050b40285d9f139aa04e2d1705157da4e2d1705b491b09c5a48d938f9b8376923706c3b03880b6d1cd502e2c2c0c970013f827f44224026ea327f02827f0280a1a6fe56c2c6feb0b06fe76c2cc400dfd61601df6014058061cafd5f8e60e19309a650e64e172a4143d016b45093b0ef7d80017939e40586e0d9b8d80014735401d81c405b6ae2c2402d00a1b0321b0ca7f04fe027f0485000281acb3b2039d4005cd6d9db0c970000120242d33682413f974fe27f012000512 (by decide +kernel)) (heap 35 11 (by decide) p32 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p34 : Invalid 12 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040100000a0100000502000002840000014100000083000000000000000000000000000001000000024000000cc0 11 0 :=
  (@Direct.sound 28 _ _ _ 11 _ 0x553ff550b375a766fe58494cfd6ad5c1d091033b0a6105061e2a06848819d9ffae85a490c5a226c69bf9d0974848819e809091037215a8c8e1840440c2a0768a90910311626fe4fd849c878703061e2a061999f9f83800d0910310fb41f43ed07d0fb47d0fb47c01da2642440c78a819244c9df852a12cfcead3c1cdc5f98ac562063c540cdc21590c84780b70b2d1bf9612a8be13bf0a7426d370d126fe5424b21220628968bc33bf298ddf8a77e522a1dfb7828942440cdc8612f09103057082a7f1e881935158ac40c192b45eccefce6377e29df9c8e877ede0a25091030622d37f27ec241c3c540c185c2560196930c5be4c3850e3a0fa1c74851be8a1d8001876b4006321a0018000c00636302108d94091a172000383001ad84283eb630a427dc802d04832d05184c190576975f0d0741461306415da5d7c341d5d8434757610d1d0060a2ccfcead3c1c38c8c0314e90912219e90c62c88197818ccefed36331c38c8c032f090c5ee7094304a71bd8fea1637f6fe86d2642440c980f6819bfb7f4b681c267eb56ae0e00c30a1c86306440c30a087862c39941c35a8614230f8489043842c1924fe7e8819a93ff370829a8ccefed36331c182ba7fe7e105070dc45ecc045e1052d2122060c45d37fb418381838d1806041c28c035b1ad0856cab48d0a10402087082832d2f0e13e1877cbc384f861df46fa290c5ee709430864517b9c250c00c14246ad67e7e0f681ad2459091030018b61020fad8c0909f7200b4b4120c0e264306e825be24121f3187c9fa0e84eea1031d10df02a5be2417d0f98c3e4fd071ce430a1850c21e739091df3a2cd485f4739c85f42fa17c3ce7217d1c7419083814326cd006985cc1d42c078643c2010c5ba0f31fba8c1c8dd072180a07980028316ba141b5af851d36eb94efda85838877ed42c1c4eb94000298002968e81b05300052d1d0367c367c360050609230e415df9685bbf742d6c6d2c53bf2d0b42d83bf742cd81a6be5097c512f8b0e98ca805c58486d7bebdf6b00502c098720a05b105e261c828098dde2c6cd8b5e486c6c1d3195000585c58586c14efca84839dfac241df9d0941258a1dfac2401375ac01400a190b0261c82816c40261c82de0263b78b1d3a2d7921b1d074c654001617161606cc8a77e542c1cefd6160efce85a092c50efd6160006448e63319a24035090f4000504dd6b00502c03a632a01716120005000a06b628326ba28d9906002b280f4dfa0500048506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p35 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000209000005020000028400000141000000830000000000000000000004000000010000000240000004c0 2 0 :=
  (@Direct.sound 27 _ _ _ 2 _ 0x46497c9245ba4c02ba290a4a81962c77d2ae966ae8dd06feac15bad6e366fe6d2166c589093d00a0b07a0b5cb090c84ba5075515d50c92e924ba58e8883100f849e803004ae5848654e0ea9c1d5729c74393919faf051a391bfab053925000500182c290a4a81fa4bd322afb4a4292a06c4c84a4642662642523264c96626425236321d1106201f0b3d00600b0583d04ae58586429bf91b090e1c28587a00c6fe46c2408981ca8581e8030ea7f0019e8030ec0629c1b538d80d8e4940030006171614852540fd25e9b157da521495036264252361331321291b366cb31321291b1b0e8883100f859e80300582c1e82572c2c0c97142c4c2de8050f4f4019e81bd08983a5e8050507a00cf40016143d0060537f236161c385090f4018dfc8d85811303950903d0061d4fe0033d0061d80c0615f8606328874828d68c128a888023031e80f40180030e81427f049e8030028a706d4e361c9286c000c160f4161d1106201f093d0060095cb09000061b0321b0cfbe846e400f7d37e8143d33e8141800300727f2d09fc0627f0ca7f13f9427f3a28e89fcca7f0189fc4fe27f4fe034fe27f01a7f0ba7f13f89fd3f80d3f8018309fd3f9d4fe034fe27f0189fd3f80c029902e190ba7f0098e40013f81c00e0027f038706 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p36 : Invalid 11 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201000005020000028400000141000000830000000000000000000000000000010000000240000004c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 2 (by decide) p35 (heap 32 11 (by decide) p34 (heap 35 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0x2a9df9530b370afc018cfcb09297fda007421091031df9d30b0606057e00cfa7f001889b27f0019a67e7425d2108488186667e74240b4076a116a20623c27d1c1c80031508d7f81ca42200b4061680c0049685a0300018995a60094153165fea849244c9bf8a84992ff34242d03010046060afc01a7f3e9fdac00319f9612a8bc26fe3a122bf006331267e5424b19068488c8c218018580090cfca848646849685a0310e0ea1c7439052ec000c3a06c3a1b57e0615fbb41c0dc800afc00a002bf0a0c001828b2189e3e54ce20e58f97f9e1629d3c9e8486c1e16030141070616085808c0c67f6831321201c57e00db837d3fb580060667f6807090c721183a1397fda0070c287290a8484943860265070c961541f4b1aa427d5f9215f80afc121c3e00e185870d988e91aff038ac1c188648c22048481680cb42d01979705016307470058c1d1d7970508e470720ae50e3943b905000c5ae8106d6be0474da7f0200372040d8cdb05f0f2073883800e0604dd464fe054dd230050741b746c36070627f1193fb9054feb66c6d3f868f8962c9fc3e9fcdaf7d7beac9fc0a27f13f89fc4dd564fe054fe194fe27f13f808849fc4dd564fe0513f89fc0a06c0c86c329fc13f809fc0e1419b0321b0ca7f009629dfb50b070efda858389628e40013f81400a0027f028506 (by decide +kernel)) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p37 : Invalid 11 4 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000010a0000028400000141000000830000000000000000000002000000010000000240000004c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 10 (by decide) (@Direct.sound 21 _ _ _ 10 _ 0x8a6fe542db85fe5848a0018dfce8591030bfcb090006088042ff5d090006000c440bfcfc24001969682c00181801864c00307267e350909454042206033f750905fe584833f1e84999a5feaa12000c00062ff2c2467efa121a5fe7e12007000621c1b438d8741e001800313f89fc0e9fd6c653f868e8964fe1d4fe653f81c4fe27f13f89fc0e9fc2e9fc4fe27f00309fc4fe0713fa7f03827f2e9fc4fe027f028706640b8642e0048b500014000028506 (by decide +kernel)) (heap 4 10 (by decide) (@Direct.sound 21 _ _ _ 10 _ 0x126a8b034a433f16160b0b7c1200304a19f8b0b00159581585be0913f80c001802c0589fc0183438052b37f1a858e4fe0383834dfc7a16acaca0184c42c00080025728000280304f29ec09fc061705df3b6826d2d048965a362596836024393901600a706d4e360140d8193a190038302a15968003806a77000acc84fe0300065b6af0bdf3a0904fe653f827f032027f02830b6d02d038313f974fe9fc00160720027f32027f02f273c82c0b809fc4fe5d3f8142a7f2e9fd3f89fc04fe050e0c000a000706 (by decide +kernel)) (heap 9 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x40b4150000244fe00313f80338327f02d02c0301d4fe00313f809fc0e0c4fe653f827f032027f02834fe027f0383053793fb1033709fd881832d0303d45a09fc0627f0196819327f2d245a06130303b49fc065a027f0189fcea7f0189fc0627f329fc13f819013f81418 (by decide +kernel)) (heap 32 10 (by decide) (@Direct.sound 19 _ _ _ 10 _ 0x21d25150acb71320d3bf390b3205b683b3b5a741c1853b2b1d02db41d9dad7a0e0c526b432223a0a4d686511f3a1a9bf20322935a04a6fc80c829bc9fd8819b84fec40c1968181ea2d04fe0313f80cb40c993f96922d03298181da4fe032d013f80c4fe753f80c4fe030353b800566427f0180032db40a8565a000e2f0bdf3a0b02e (by decide +kernel)) (heap 36 10 (by decide) (@Direct.sound 24 _ _ _ 10 _ 0x1270d2b33f350b3abb2549fd753072e1333f350b1b4148d5ddf9212172c5a5f1c05458a12008159582019f84859702e130b7c125dbf921633f7b0b00e5c43d4582e9b54b4f101713fa74c1cd8d92d94a8a45424dac2665f0d8b4bf20d89fd3a60e2c292844242d31b013f8030353b800566427f0180032db5785ef9d0485c05383aa70755ca71d00a0965a0da596836965a36965a360070600493f809fc0185c0e928a8565b899069df9c859702db41d9dad3a0e0c29d958e816da0eced6bd07062935a17111d0526b42e88f9d0d4df9017149ad02537e405c14de4fec40cdc27f62060cb40c0f516827f0189fc065a064c9fcb49168194c0c0ed27f0196809fc0627f3a9fc0627f01970d4ee00159909fc06000cb6d02a159680038bc2f7ce82c2e1354581a5219f8b090585be0b0018250cfc584800acac0ac2df0589fc06000c0120244fe00c053836a71b00a06c0c9d0c801c185b681681c18 (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p38 : Invalid 10 4 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a0000028400000141000000830000000000000000000002000000010000000240000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 3 1 (by decide) (@Direct.sound 22 _ _ _ 1 _ 0x200073733f742c2e5f7b3f742cb81a3606c51b02fbc0121700381781c0bcbc0e17a5785cb9781702fbc001617067eb09067eb090bef00039781c2a1781c02f03de17a57864c9781902fbc001605ca827f0389fd3f8060c9fc4fe753f81c4fe9fc0e27f0380a6fe542c5c37f3a160c0c00739e40c180386e46d03110070039cb9c1b738d80700380cfd6160cfd61617de0044005f79781c000e005f780240bc0e27f2e9fc4fe027f028702e0642e01c9cf2090e0070332d0002a9fc0013f81400a0027f02850e (by decide +kernel)) (heap 4 1 (by decide) (@Direct.sound 16 _ _ _ 1 _ 0x201502e553f827f4fe6c0e0090e40120009004fe091209fc1224000b8190b800090a00502d04827f01209fc0e2449702a642e54000048027f04890e (by decide +kernel)) (heap 32 10 (by decide) p37 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p39 : Invalid 13 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004100000040800001801000001060000028400000141000000830000000000001000000008000000030000000240000004c0 12 1 :=
  (@Direct.sound 26 _ _ _ 12 _ 0x8a02d3bf550b773bf550b372b5d72c0c26d3bf450b77e8a165c8941d12000b96a7f01938d449fc065c2e1bbe2f0031500a6feabaafd5faae8d8375a25d3a2d91d67e8530975d19759fb5091dd077d700dd3d99fbd091916a7f01a167e09172c0c0189930034fe0300182e2c0ed0b8743b6875d801b7f3a0cfc018cfc120030060030001800300185c015faa57e2bf5400afc018afc01f20300600c57e5c006003007d97330728c0ce4ef203e407c97030d120c195f803e4062bf2e4e793fac0d3f960644a4feb034fe58197134cca48aecc00c9280180356b816da3bf2d4fe030b8efae0180193fac0c69900364efc90713fac0da99f9a84b7e4df533f4feb0367e76121766697d1b4cfcd4241b13333f350919f9d848cc2aba58f821bf824f80efc9072d4fe030b8d84d07c6c66909f140390e8283024efca12cfd68d092e05c1bf9700605c2e37f242400600c01972433f72fb3f7267ee4e803890065c146c6bb00600c0c00d3f960648b00900197146c9b1b7273c80f9060606e406493626aee4e430339019764dfc5c03006002e2c0c00937f283807e43035cb031b75700c0196eae01970da7f0193b56c5cb0367e6d22f2046d51b5fe853075fed41cd99b626d8afd5002bf00600cd891edb17fa14c1d7fa50736b23224feb03363688993f82061b29150736533f42984a49fc103152e5819b0b13a93db54af66f6dd4cfca849b11264232fb3f1a12a8d802e2c0c5cb0336899fa5094c14893fac0c58a4542452e5819b13260069fc0600300b53f80c0018000c007c80c0184c4c4c9fcb0319998018dfc0e9fc062e2c0c13f960664efcad1736060dfc0e0000c0065b6af7ceaf0031af9a0e8d84d1f3a28000e0c2e75d341b3af9a3a6cb0b0558596004b2d06d2cb41b4b2d1b4b2d1b0028302d4fe0304c9801a7f01800c0060003001f20313260069fc0600300b53f80c0018000c007c80c662d4fe030018cc5a9fc06003000600c007c80c018030018032e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p40 : Invalid 12 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040800000801000001060000028400000141000000830000000000000000000008000000030000000240000004c0 10 520 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 11 (by decide) (@Direct.sound 24 _ _ _ 11 _ 0x57f960e52e5c03050dfca42c5cb031bf94859100bfcb072d4fe030060bfce83ba11366f242dfc129fcb03172c0c42dfc12000c0067790197745e00616800cb4440bfcfc1c006003001803e4df20303060c00d3fac0c24c99f8a83992bf341c4d33330030001da9fc060bfcb074feb0314c8018cfc741c092ff2a0e5972c0c067eabecfd533f54b0090e00c5cb8062ff2c1c0061219faafb3f54cfd52c0243803017f9f83800c0061d0361d0d8000707c9be4e4003835706d5c6c01800ceb6683275d346cc971584001b0327432005066c0c86c32005a0506 (by decide +kernel)) (heap 32 12 (by decide) (@Direct.sound 21 _ _ _ 12 _ 0x452d8446b87493333330aebda00efc16017b57c27d7801db68181517b52c45a4fe581a7f2c0cb92355331900332273337f22f6800efce424b8361341f1b19a427c500eced69d05062e2c0c2df5c035cd819707262569d091d5d696242cdfc9849d5fe2c1ce8361341f1b19a427c500eced6bd050616803024d6ae6c0c2e000ed0001da000c00600cb82e6d6061262e17b42e95a2e6c0d736065c420993f9606644e666fe5685d085cd81972d6568126b5716060327f2c0c889cccdecad1716060032e0a77eaa166e1dfa285b3331685ab8b0300060032db6d09898993f960633330031bf8253f80c5c581827f2c0cc9df95a2e6c0c1bf8240001800cb6d5ef9d5e00606b53f96064934cce400cb4000616eae018d7cd0746c268f9d140009060032e (by decide +kernel)) (heap 36 12 (by decide) p39 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p41 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000001060000028400000141000000830000000000000000000004000000030000000240000004c0 10 0 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x8a1bf948582ff2c24a5cb806b960637f290b22017f96125a9fc0600c11366f242dfc0e9fcb0305fe7425d2e581885bf81c001800cef2032ee8bc00c445a16800317f9f84800c006003007c9be406060c1801a7f581849933f15093257e68489a66660060003b53f80c17f96129fd60629900319f8e848125fe5424b2e58180cfd57d9faa67ea9600e24018b9700c5fe584800c2433f55f67ea99faa58038900602ff3f09001800c3a06c3a1b000120f937c9c800906ae0dab8d8030018293fac0cb003660065958b1f2bf3c2d3fac0c74b96062e5818940400c0801b30ef88e006000ed4fe030f74f75700c0cb96069fd60610fcc00c7c9587a972e01a7f58182872e581800d12801b31b2801b3801b30031586eae5dd1a5600186c5a00318ad04a7b2e2c0c00602ff03800c0067c0e87c3a005a05061d0361d0d801d8141a575506d2bea8e9b62033000050e4df2030e5c685a0abc0b41578b8d0bcbc00c3ad9a0c9d74d1b32561170006c0c9d0c80141829dfaa859b877e8a16cccc5a0b9b03b4001800cb6db40d6a7f2c0c926998c801968000c2dd5c0309898993f960633330031bf81d3f80c5cd81827f2c0cc9dd95a2e2c0c1bf81c0001800cb6d5ef9d5e00635f341d1b09a3e7450001c1800c360643619002d028313f89fc0a9fc6c653f868e8164fe1d4fe653f8144fe27f13f89fc0a9fc2e9fc4fe27f00309fc4fe0513fa7f02827f2e9fc4fe027f038506640b8642e0000506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p42 : Invalid 11 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001060000028400000141000000830000000000000000000000000000030000000240000004c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 10 (by decide) p41 (heap 9 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x113f8cfc12527f581a7f58189fd3f8144427f018cfc1227f5818cfc12724fe034fed8189fcfa7f0187327f019483309fc069fc0627f0189fc0627f01827f01924427f581a7f58189fd3fac0c67e09549fd6069fc1a24cfc1227f58189fd6062a12c4867e0913f80c4fe0313f9d4fe0313fa7f01828b27f5818a13fac0c4feb0313fac0d3faafa7f5818193fac0c24feb030c284feb0313fa7f581845a4fe032762188648c9fc10313f80c4fe03172e4fe0313f9b4fe584fe09fc0a0c4fe653f89fc13f81418 (by decide +kernel)) (heap 32 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x114b6111b21d24cccccc2bb36803bf0580657c27d7801db6da0605466d4b11693f96069fcb033248d54cc6400cc89cccdfc8cda003bf3909320d84d07c6c66909f1403b3b5a741418b8b030b7d700d73606641c9895a74247575a5890b37f2612759f8b073a0d84d07c6c66909f1403b3b5af41418003b40935ab9b030c8003b4000768003001803320b9b5818498c866d0ca568b9b035cd8199108264fe5819913999bf95a194217360664b595a049ad5c58180c9fcb0322273337b2b45c581800cc829dfaa859b877e8a16cccc5a0b8b03b4001800cb6db42626264fe5818cccc00c6fe094fe0317160609fcb033277e568b9b0306fe09000060032db57be75780181ad4fe581924d33390032d000185bab80635f341d1b09a3e745000241800c2e (by decide +kernel)) (heap 35 10 (by decide) p40 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p43 : Invalid 10 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001060000028400000141000000830000000000000000000000000000030000000240000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 3 2 (by decide) (@Direct.sound 25 _ _ _ 2 _ 0x15202e5a441c3ab80301533f2e165c001970b05cb05c25b295b025b2f50a4ea361d852031c40185c018ce0aeac000c55d6801a6c42e62917ab109c74dc174d886e0b8761480c7115800185c2c0cfd084800c1933f42120000c04fe0300600300615670595600062aeb400d362193148bd5884e3a6e0ca6c4370643b0a406388ac000c0b95003900dc8480e406720302c0cfd085800c1933f42160000c04fe030060385216c00c1d1705c0030f4000c4fe6d3f80c01800c5600ec29018e200c0019c97e4e400383006001500a80027f038706 (by decide +kernel)) (heap 32 10 (by decide) p42 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p44 : Invalid 10 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001020000028400000141000000830000000000000000000000000000010000000240000000c0 9 0 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 2 0 (by decide) p43 (heap 3 0 (by decide) p38 (heap 32 10 (by decide) p36 (heap 33 10 (by decide) p33 (heap 35 10 (by decide) p31 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p45 : Invalid 12 6 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042000000a10000004010000008c00000141000000830000080000000400000001000000010000000040000002c0 11 18 :=
  (@Direct.sound 25 _ _ _ 11 _ 0x9b543a60e99b5406c1d06c0d5e2e9bf8092603a57e484b3f2a1633f350b19f830b19f931c0eb2a161d06c0d5e2e9bf809261b00e95f9212cfca858cfcd42c67e0c2c67e4c703aca8580cd31600e8174afc90967e142c67e7a1633f061633f2608c1d01b0cfd9f827f01809fc060c3a67eafd5fb50b09deb3f5e0a0cfd9f9f4700b26378ea77400160cd3160e80174afc90967e142c67e7a1633f061633f261b0cfd9f827f01809fc060c3a67eafd5fb50b09deb3f5e0a0cfd9f9f4700b2608c1d0378e87740016000b41b005a0d805a6c361b10875087405a07ceb6db43d6066ae80f9d6db687ac0cd5d05a2d058009000b4002d09804c026013000019b001802c059b0049b0049b00185a092d0484c000185a0b2d0585a09261d06a5a6fe0240c9d169bf80906a0c86e761e95f80967e024d80144fe6c7a57e0259f809361b9d800a27f3600b0c86ec80d8d9e805b65afb3b01f3e002402d7a67e02405800513f809fc126416d96becec07cf800900b5e99f80901606ec80d8d9e8000a27f013f824c800c005802c32b6174dfc048bfc5d37f0122d85fe0002406a5a6fe024169bf80906a01a9686fe0b05a1bf82c1a81740b60fb3f0012027f048b60fb3f00122e8013f824f7d3e073d3fe81403db40600c01968024012168090e79058b0f7d360703d37e814f40c8003032000c99d800b3b00167607627b3bec07d9df603260720339039018926 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p46 : Invalid 12 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000a10000004010000008c00000141000000830000000000000c00000001000000010000000040000002c0 11 2 :=
  (@Direct.sound 22 _ _ _ 11 _ 0x8d06981a6340729a628786be4ce4d333807031ca3d1e0451c4c1e1afb33934ce534c513807031ca3d1e0471c4c164dd05937403740dd0dd1bf80b11940328265c5c1b8a9d929c2cb8764a70b2e371500242628021b7307731c1a60da069f15f670ce261506c0286d0373873898760a96ccfc3858afc0485a57ecfd9f930967e6a161eb3f3e0a04c0f8740e800900683a0604a840c00185a0091bfb7f00593098a0086dcc154c706983e81a7c57d9c33898287d0373873898760a96ccfc3858afc0485a57ecfd9f930967e6a161eb3f3e0a04c2a0d803e1d03a002401a0681a12b10300061680246fedfc0164c001682600b41300b4984c26000b26843a843a03503e75b6da1f303397407ceb6db43e60672e8351682400b49801693002604c00164c02604c02604c0d806c3606c360030b4b405969680b0980b000185a5a02cb4b40584c3b004819036190000e240c81b0c80005124c0cc660e406009260dcad4dc6a6e1b94009fc06000c017faff3a0240f7d36070d802c05febfce80903d37e8143600b02ce0b3813f80c00019e803001800c187075871d00600b0b463836c71b0061c2d18e0db1c6c01851d9d065d9d190c9904bb3a0cbb3a3219320926 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p47 : Invalid 11 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000210000004010000008c00000141000000830000000000000400000001000000010000000040000002c0 10 15 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 5 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x4017f8090e41600bfc0481c824f7d32070017f8090e41600bfc0481c824f4cfa05000067a00c1319013190320343406400e098c8098c834340640c80050b42d0001816800c385a0030a1b361700b864c817002e07be80240062cc9902e6cd85c02e001703d3d01600312005d3f802bf00a014280174fe00afc038070e (by decide +kernel)) (heap 8 9 (by decide) (@Direct.sound 15 _ _ _ 9 _ 0x13d3d0033e8070033e805000d9680c0325a7a0fd33e87a0064b4061fd33e87a0064b4061402e7be87a1e8306640b8642fe87a000b12 (by decide +kernel)) (heap 33 9 (by decide) (@Direct.sound 21 _ _ _ 9 _ 0x4015f809169a77e1425be21df85096f8969a02e05c3a9613f80cee04fe033b8ea5804fe0300006170b83d6c02e721101b3a00121702e3d6c02e721101b3a00121702e0b65b0b65b064c9901b94eff905b38877fc82d9c4372803e1b3e1b0e81298004928d9d02530009251b01201b003601c0d81b00285cd8064361936640000160c04fe00c001f2002c18 (by decide +kernel)) (heap 36 11 (by decide) p46 (heap 37 11 (by decide) p45 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p48 : Invalid 11 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202000004010000008c00000141000000830000000000000000000001000000010000000440000002c0 9 28 :=
  (@Direct.sound 24 _ _ _ 9 _ 0x2a9683606af55bc3a5fe484b7f2a16540d81abd56f2d0e97f9212dfca859506f2e97f9212dfc2859524350909fc060c3a6febfd7fb50b2a0de5d2ff2425bf850b2a48484fe03061d37f5febfda859506a00b4002a27f0f40180300654e406544c0e0639554c0e0639554c9fc13f824018032a2b0da069f14cea950bb43681b9d522122d2ff6fedfc984b7f370b2a0d0740c085081951587d034f8a6754a87d0373aa44245a5fedfdbf93096fe6e16541768681a06842c40ca8016800054331983901950b382ce04fe03000067a00c0060032a0b65b0b65b054a9505b94eff905b38877fc82d9c4b72803e1b3e1b0e81298004928d9d02530009251b012540d801b00e06c0d8014a86c0321b0c9b3200000b0600033d006098c8098c81901a1a03200704c6404c641a1a032064002950006115f6115f0c897a9dfb5096710efda84b3892f5019056169bfb50905a6fed424158002d0b8a77e6a166e77e6a166e1df9e859b9105aaf5dfaf05370efcf42cdc8bd77ebc14dc16a8b4001800cb40c1ad246517b5049a0b7aefcf829780186517b505bd77e7c14bc126801968000c61c1d61c7401800c03206c320000b0600017a9dfb50b6710efda85b3882f5007c367c361d06530009651b3a0ca60012ca360240b40160c2a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p49 : Invalid 10 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110000008c00000141000000830000000000000200000001000000010000000040000002c0 9 12 :=
  (@Direct.sound 25 _ _ _ 9 _ 0x400120024000616968092d2d012002c058027f006000f900120c02e7be87a1e830600b034cfd9f9f4700b13fa7f0120d33f67e7d1c02c0584fe9fc048000030b4125a090b41201d8903901890c8170c85fd0f4001624c9902e6cd85c02e001703d3d0160031227f4fe0243a000004800240efb057e07167201c82c49efa7be81402fefa7be814cfa5cf7d3df40a1682400b81e830e064b8002bf0060030627f4fe0243a000004800240efb057e05167201c82c49e9efa073d02fe9efa0733e97f4f4f7d039e9682400b81e830a064b8002bf0060030601d01b0cfcf80b03619f9f01607400009fc01800c3b018250d37f00580d37f005825000168240004801700bfbc801ef273c82c00f44830325c0012002c19900b8642e64b80000906640b8642e020d400024000048906640b8642e020d400024000048906000000c0120242db4048064b4f4182b0b4dfda8582d37f6a160ac001680640d864000160c2d0048300b402d00120050b8169e99f6d02da16da5a052db400615b194464002ed8da236192e00000007a67d028050b402d0a15b194464002ed8da236192e00000007a67d038070b402d0e1c000295002a05a16800050aa7f03d2fe81400a00000c0061c80c2827f4fe27f13f89ff90180500000a809fd3f950161400002a027f2a9fc0485000385000a0030a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p50 : Invalid 10 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000008c00000141000000830000000000000000000003000000010000000040000002c0 9 4 :=
  (@Direct.sound 25 _ _ _ 9 _ 0x404fe27f4fe27f048005a027f4fe27f000a140c8003ecefb018008ca04fe091d027f048000168019036190000e25d9d065d9d190c99048005d3f802bf00a01428a969bf9530b06fe74c2ce40027f05819e6050cf30282bf00a260c3b9e423034c2bf00a069d4118b81da0a27f13fa7f13f82c540050cc3b9e600143706cdc6c00286c0c86c33d8760760512001432005cd864b8000680002fa67d0280500002850537f12165c037f12160a8160036afc029b00a061c725828657e0142400a020482620a0000700000e1900c85cd864b9902e00005c001850b037f06160c9bf830b00b400121682cb41c26de8f02381ad1109b98280dc05a024b400b4b4058168c706d8e3600c39e99f43d00325a030e16800c38d8ca23200176c6d11b0c9700000003d33e8140285a016850b889eb41c01ed32001cc88e537f0e16859034d74a12e8a25d161d02ac20038640380580380162b100e18a588b19322d8921b190740ab0800b0070c828038dfca8483800e037f3a12848e5000700e1702c01c00b1401f10c52c458d9b16c490d8d83a055840058038192e28038dfca8583800e037f3a16848e5001ad4c1e8003816465b0938683800700b03a05584007000e007002e0642e000090e142e00000c2a640b85c2e150001970c8172a1c8003000b41607273c82c0000180003392fc9c81c82c19700012240002a00720b00601500af2007273c82c3303302801981428306 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p51 : Invalid 10 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000008c00000141000000830000000000000000000001000000030000000040000002c0 9 0 :=
  (@Direct.sound 25 _ _ _ 9 _ 0x1013f89fd3f89fc120016809fd3f89fc00387032000fb3bec0600032813f8247409fc1200005a00640d86400028976741976746432641200174fe00afc038070e0a6fe242cb806fe242c1502c00afc00a005030e392c1c32bf00e120050102413107000028000050c80642e6c325cc81700002e000c38a969bf9530b06fe74c2ce40027f05818e2070c710382bf00e260c3b9e403034c2bf00e069d4018b81da0e27f13fa7f13f82c540070c43b8e2001c3706cdc6c00386c0c86c33d8760760712001c32005cd864b8000680003fa67d0380700003870b037f06160c9bf830b00b400121682cb41c26de8f02281ad1109b98380dc05a024b400b4b4058168c706d8e3600c29e99f43d00325a030a16800c28d8ca23200176c6d11b0c9700000003d33e81c0385a016870f889eb41c01ed32001cc88e537f0e16859034d74a12e8a25d161d02ac2003864038058038016ab100e18a588b19322d8921b190740ab0800b0070c828038dfca8483800e037f3a12848e5000700e1702c01c00b5401f10c52c458d9b16c490d8d83a055840058038192e28038dfca8583800e037f3a16848e5001ad4c1e8003816465b0939683800700b03a05584007000e007002e0642e000090e142e00000c2a640b85c2e150001970c8172a1c8003000b41607273c82c0000180003392fc9c81c82c19700012240002a00720b00601500af2007273c82c3103103801881c38306 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p52 : Invalid 10 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000008c00000141000000830000000000000000000001000000010000000040000002c0 9 0 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 2 9 (by decide) p51 (heap 3 9 (by decide) p50 (heap 4 9 (by decide) p49 (heap 32 9 (by decide) (@Direct.sound 25 _ _ _ 9 _ 0x258b0dfcd42cddf06fe0c2c2adfcd42cddf06fe0c2c2a037f3d0b37220b55eb7f5e0a6e3a326fe0c2c00a837f3d0b3722f5bfaf053705aa3a326fe0c2c00aa10ea10e80f40f1d6db687ac0cf5d01e3adb6d0f5819eba0f45a0b00006540060090125401654016540061682cb41654b6db41c381b6f4781141d51b6f47811c1d5037c0c18ada06517b5049a0b7adfcf82978019d110db98382dc05a0242a1945ed416f5bf9f052f049a006744436e60a0b70168090aa10ea10e80d40f1d6db6878c0ce5d01e3adb6d0f1819cba0d45a0902a0150a8150a800c2d2d0165a5a02ca830e0eb0e3a00c016168c706d8e3600c385a31c1b638d8030a5400365a0300c969e83f4cfa1e80192d0187f4cfa1e80192d01852a5a168000c0b40061c2d001852a000c22bec22be1912f53bf6a12ce21dfb50967125ea0320ac2d37f6a120b4dfda8482b0005a1514efcd42cdcefcd42cdc3bf3d0b37220b55ebbf5e0a6e1df9e859b917aefd7829b82d51680030019681835a48ca2f6a093416f5df9f052f0030ca2f6a0b7aefcf8297824d0032d00018c383ac38e80300180640d864000160ca80017a9dfb50b6710efda85b3882f5007c367c361d06530009651b3a0ca60012ca360240b40160ca8 (by decide +kernel)) (heap 33 9 (by decide) p48 (heap 34 9 (by decide) (@Direct.sound 26 _ _ _ 9 _ 0xadaa0361bf950b6fe0c2ca950703aca85894c9bf850b6fe0c2ca9427a6a854016800abf8e8774001606c00121682c2a00513f800513f8027f049e9bf40a00d3f950f4dfa052bd800b2a0d00287868cef4781142a82c9831513f82401a7f2a221b730702a8150ae9aa0052a0042840c2d0125403a000a87c3a07400480150e8152d2d01654067ecfce80903d37e8143600b00185a31c1b638d8030a543918ba2d96c152a1500d8153a001201b0360052a0067d00be99f43d00325a030a54015f8090e41600afc0481c824f4cfa0504c6404c641a1a03206400285a0030a5400c87ce80d00140320a16028b0b1e8140de8142240160838a3d3be814f40a01d9df603002801802800050a8a1602ab0b1e81c0de814224056083aa3d3be81cf40e7a67d3d0f40a1ca81d9df6030030070000e7a67d3d0f40e140c800ca8 (by decide +kernel)) (heap 35 9 (by decide) (@Direct.sound 26 _ _ _ 9 _ 0x56d501b0dfca85b7f061654a8381d6542c4a64dfc285b7f061654a13f3542a00b40055fc753ba000b03600090b4161500289fc00289fc013f824f7d36070069fca87be9b0395ec0059506807868144ef47811c2a82c9831513f82401a7f2a221b730502a8150af9aa0072a0842c40c2d0125403a000a87c3a07400480150e8152d2d01654067ecfce80903df4d81c3600b00185a31c1b638d8030e543918ba2d96c152a1500d8153a001206c00d8072a0067d00fe99f43d00325a030e54015f8090e41600afc0481c824f7d320704c6404c640c80d0d01900385a0030e5400c87ce80d00140320a16028b0b1e81c0de8142240160838a3d3be81cf40e01d9df603003801803800070a8a1602ab0b1e8140de814224056083aa3d3be814f40a7a67d3d0f40e14a81d9df6030030050000a7a67d3d0f40a1c0c800ca8 (by decide +kernel)) (heap 36 10 (by decide) p47 (endRules (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p53 : Invalid 9 5 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c00000141000000830000000000000001000001000000010000000040000000d0 4 0 :=
  (@Direct.sound 29 _ _ _ 4 _ 0x2540f4a802b0b4cfc5b33f6a160ba40cb85c5a67e2d99fb50b05d2065c1582e1df7d80279018540002e5a7a0ed012132e07a00b0340ba40c0681748180b01c80c2a4c0561699f8b667ed42c17481950a8b4cfc5b33f6a160ba40ca82b0543befb2a027901950561699fb50b05a67ed42c158002d2d2f685a000c4da024260000024f41207a017005807a0003392fc9c800906002402d0496809b404800b01601700580000f9006000c02a7be87a1e8307695b4006005a140b4389003a003b000a0009002a015003d0287be9503892e5400004fe0300183b4ada0016fa07002d0a0540b8540003851200740076001c0012005402a007a050f4afa05125ca800009fc0600307695b4002df40a005a1c0a8170a800070a240e80d85fe74e82c0d85fe74e82c0e800000180240160681748180d02e903016039018000c0581a148480d0a424058000b4120024352d0002be87a00c0f401890a8000b121702a5ca85c2a000009061702a5ca85c2a0000090604c0184c390181e82cf7d2a0702d0a7a57d0281687003d00600b0006000c0481687a07098152601c00b42801d814000a000140a8170a800070a004c3500028050a240b43d0284c0a9300a005a1c000381502e150000e1400ec0e000700261a8001c038712 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p54 : Invalid 9 4 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c00000141000000830000000000000000000001000000010000000040000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 4 4 (by decide) p53 (heap 32 9 (by decide) p52 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p55 : Invalid 9 3 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008400000141000000830000000000000000000000000000010000000040000000c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 3 0 (by decide) p54 (heap 33 9 (by decide) p44 (heap 34 9 (by decide) p28 (heap 35 9 (by decide) p15 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p56 : Invalid 8 2 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000830000000000000000000000000000000000000040000000c0 7 0 :=
  (@query _ _ _ 7 _ 0 (by decide) (heap 34 8 (by decide) p55 (endRules (by decide +kernel))))
theorem ready : Invalid 8 2 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041000000830000000000000000000000000000000000000040000000c0 7 0 := p56
end DomOne.D1

/- Verified search trees. -/
namespace DomOne.D2
/- 51209 states, 277240 bits. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p0 : Invalid 12 6 0x42000000a10000005080000020100000045000000830000080000000400000002000000008000000040000001c0 11 17 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 6 8 (by decide) (@Direct.sound 13 _ _ _ 8 _ 0x21c9c9c80c3273c81957e000afc1f272679e4000a (by decide +kernel)) (heap 7 8 (by decide) (@Direct.sound 13 _ _ _ 8 _ 0x10ecececefb01864032afc0015f85eccf667bec0006 (by decide +kernel)) (heap 9 8 (by decide) (@Direct.sound 23 _ _ _ 8 _ 0x89fc0e03ba07742d00b09ff94fe1602c68d16818302060034fe00c38783ba3c1dd0b4b813ff29fc2c058d1a2d2b05c2060e069fc0189fc4feb972e01827f00e1e0ee8f07742d2e04ffca7f0b0163468b4ac170818381a7f0061c07740ee85a01613ff29fc2c058d1a2d0306040c0069fc0189fc4feb972e01809fc1209fc13f81db4000a00727793bc80c36151dd1a0366c2a3ba3406cd85477c68366c2a3be341b036027f0609fc13f81db40006000300006000c001dd0741dd0741dd1d07747401875b3a0b52819b6c1c4d4168743501b02db6d0b528181b06c05b68033ad9d05a940ddb60e27a0b43a1e80d816db685a940c0d83602db40180b27fe45818bb651b644fe050818bb651b644fe6cd64593f854120ab033227f0e83916062ed146db0ebaf4050818bb40bd4150482ac0c3664767a4fe1d6de816e45818bb45054120ab0336191d9e93f875b7a02840c5da05ea0a824156066c329fd3f82dc8b03176ca00a103176817a82a0905581802dc8b031768a00a103176817a82a0905581801c8030281800c2e0600505172e5dd5c000c4fe17138d84e0d9383609012 (by decide +kernel)) (heap 32 12 (by decide) (@Direct.sound 22 _ _ _ 12 _ 0x1002d7d16be802d0184400220001684168401680cb438b4380ee81685868680019101040c13f910b4e8b4e802d0185a0740b40001910089ec000c8800ed0227b000322003b40002d0181680cb401680c0b4065a1680c881d81040c006082064402d02d002d0185a0740b4000191222bf0b40e8168000300061681d02d000061681b0b6d2d02db40065a06c0b40001917300676ceb60f607a0ce3a7a02d365a3d07474f401d0d968740e9bb6db5cc00f606e0a9b81b82a6e000605a032db401806c00cb41280196801680cb4b40d81680003225c5a5c17740b4acb4b4000c01040c0b40d85b696816da00322 (by decide +kernel)) (heap 35 12 (by decide) (@Direct.sound 23 _ _ _ 12 _ 0x513a9344e945d49a276a22a6c5d6a4e03f6800148aa6c5d6a4e03f68000c8801b9040c57e08041031d75901020602bf04020818eba02081bae8230647945034608806e410300c0be02093f83030102060000c10082060082060afc12ee738e8e7075ce0e82488881aad06568066045a1033a5a4535103a89b5a09a89d44dad00ec08b42065a1680c116840c8805a105a1005a032d0e2d0e03ba05a161a1a0006449c346d39b9bad2552581978504db8b8b8954d6069e372d12028be7848be782d128be7948be780e805b6da2a77f692a9032b82877f692a9034b954241db476d016da00c2d3a2d3a0045a1030b8b4b82ee81695868680019103b158281c8ac0c306040c4fe0700003727f939010309ed01dd1c06e8a05300009fc1a98537ce80050003030300c0001a98537ce8003bc9c01c1c80030030617c00818001d1c03c1b1e0d85a1e8033d3d05dcf268186e0361b05a00033d00600300678b8d85c1b2e0d800922 (by decide +kernel)) (heap 37 12 (by decide) (@Direct.sound 21 _ _ _ 12 _ 0x264f447ba88547ad82e5032c3d11981db916060a06744559252540d747a0f40c67000c03e3efda33f5d33f5f7a52f0522445a5648f4a4a82ae9399f8bc0c3adc00537740006032e5033a014140f8fbf68cfd74cfcfee9cbc0d70245940c227403a0090b06885803720818afc640408180afc1008206008206044165006e7932340c20c06f977c0602a024fe0c1653202040c20001860c03003000610b0820601c07740ee85a09ff94fe1600b1a345a002069fc00600c8801b9040c5e4667ecfc5f133f060605f01049fc183202040c000fda33f00600304020818020818111286f44b2ba4a4a81ae8f41e818ce001807c7dfb467eba67ebef4a5e0a44118000e158ab9e4ff203e4ff200c8b52503c0d284a066c3be238140c889fc89d2501f03a00144a1bd12cae91e9495055d2733f17818ee002807c7dfb467eba67e7f74e5e064400e158abb3edfc060b81910430252503c15284a0a4c3be2381414889fc89d2501f03a000d280e2818b02aad56703140395030b402d01875bf800c00674e80003221b00e03ba07742d013ff29fc2c058d1a2d00060081a7f00600e01e0d8f06c2d03d0067a7be82ee79340c01b0d82d0006000cf40180316 (by decide +kernel)) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p1 : Invalid 12 5 0x41000000a10000005080000020100000045000000830000000000000c00000002000000008000000040000001c0 11 1 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 5 8 (by decide) (@Direct.sound 26 _ _ _ 8 _ 0x201d80500e401800c5febfcdaff36000c0b4b40d816da0000c4a6be946d35f4a3626ba941b4d7528369fc120bda8701dd03ba7c5a6a7a040819e805b9e4d03e47818585a02819a028576a163468b4d40061bd02040c024140c019e99bbea6efa8c0af40f4187a0300181eb9bbea6efa8c0af40f418004b37274966ff277935038e40187c0bc0d7641cd1478365c0ac0d765d3b07740361cd15d3b077c0e86c50298a0f0001c0027f0606ed000281e80c02dd06018000303768000c1c1b071b0e4143e0006004862dd2437c1de83a0ef47c374281c000c2d03605b6da016da00c3ad8d030ba0b43a3a03605b6da03b0ec05b680315f9957eafd9c01e2d03c1b02d57e06c1b0000c0480bfc5fe06d7f81b0b43d0067a0bfce79340c17faff17f82ff02d00067a00d7f8030fed83bd3d0f4187a0300181681902db6d00b6d0062dd1b6c6df0dc50336362b747417157ed02a2a2c14dab747417157ed02a2a2c0cd997475b1b7c37140cd8e991d1f64fb6c86436e86e2819b741d75e8c8add1d05c55fb40a8a8b050db61b8a066db075b7a0cab747417157ed02a2a2c0c36d86e2819b6c1d6de832000c02d2d03205b68000312 (by decide +kernel)) (heap 32 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x9716da05b6816da00032227f220005a745a74008b4206110000605a0740b4000018032205a05a005a032d221203a2d227551b3510002f11090741109078881cdd112d2411000b488cad1a8364405a032d250302d0186c11169d056040ad0819b0b400b4066c168d9ee20ddb376c5a3601b2d2d002d018446ba683635f3474dda15ad2baad1695b415aa0556872c0c0b40eb6340d20b43a00d816db683b0ec05b680312005a05a005a032d2d03605a00000c0191000182bf36afdd8b4140dd857e0ee00f1681e0d81681b06c0003125a06c0b40000180322 (by decide +kernel)) (heap 35 12 (by decide) (@Direct.sound 22 _ _ _ 12 _ 0x456e4e81a5a568bba89789d1165df7d8afc5a0a5d117c54d2a975b0b8c0d2da12d50f1cf22bf168183cc1c0c5c2281962e8806e410315f8c808103015f8201040c01040c0885c00b8c7200c250308910d032f5454ba4b096f9fbf680153bf0064abb4582910e8404e2c2065ea8e978baa62f0ba000305c61785c0c170128289612df3f7ed002a1df8149d578b035df5c540581844b9901808105095959580a3202040c22e6a1595958060be0810055e1040cb55da2d57680f0705fe443a07400e32560dc84b9040cb7424fe493f8b745d7d9893202040c057e08041030b75a86890208196eb5044037208180605f01049fc18c808103000060804103004103022006e7932340c2b7430b740dd2ee80c06813f83030102060000c30601801802f97082062716a709dd02db6d4b2d2d05b6803000e3dd1ee9b1eb4f5d1e363c1d1e36dadb5a01ee9b3d0067a02ee79340c001b0d800b407680033d0060030069afad1b4d7d68d89aead06d35d5a0d80922 (by decide +kernel)) (heap 37 12 (by decide) (@Direct.sound 20 _ _ _ 12 _ 0x5c8e887f510683fb061e5031c1d10320b9484b9e4e81f28790a06447b60a818ed44d130f111e98261e48063b018031eefbec1a070522172909762e3031728191341a87a60a828e9442b0f112b3c130f240dcf203031e00a73cf20d03819126120556872c0ccc150d0eb032c00283910039040c031f0093f83000180003000600082060587747753f824884994cf999a2ca67eccd10b9901808105095959580a3202040c22e6a1595958060be0810055e1040cb55da2d57680f0705fe440e7932340c237c301be5df018050127f06004081800030c18060060030898410301c0ee83ba16827fe53f8b00b1a345a000d3f800c019102507924eb5385cc143a20000720a06745741b8060e4060b8140d28e40182818453f910003b6800014095d687056c143d0181e80c90031423a0d0309c0f2503016058f3ba3eeda01d910745a6cdfc01805220bc140ce8a034482575a1c15b035c54120a066cf41bd060f1033601c18e837a0c1e20648e8028a10138501026061b02d0007030249250536000076d00001b3f0018275a9c2e60602e05030a1785c0c1700a0a0b1e77416e8fbb680724407569f0dfc0a00d72eeae560006115d7ccef874cefaebe1d36bae99dd002d02d0186cceeaeba05a005a030d9e9e87a0c3d01800cf42d2d03616da5b6816da00312 (by decide +kernel)) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p2 : Invalid 12 5 0x40100000a10000005080000020100000045000000830000000000000400000002000000008000000040000009c0 11 0 :=
  (@Direct.sound 23 _ _ _ 11 _ 0x9113f916d69db4157971f3adad055e5c1db4002db4006046d088000030006000c88afc2d03a05a0000c00185a0740b4000185a06c2db4b40b6d0019681b02d00006440b41cc5ae503730442244738680f1681e0e8168a81a1a0006442d03a05a0000c000605a06c2db4b40b6d001910000605a0740b40001910000606cd9b0b40e816800003006111c1a21680005000a441c1a21680003000644b40060000c00060031b09a0f8d8cd213ec8000a0c006b5f341d5b09a3e75900014191000180070b40e4400061681d02d0000600245a0014122d0006361341f1b19a427d9000141801c2d0361696805a000c01910b42d03616da5a05b6800cb400b40e816800003006000c2d0361696805a000c019696da05a0642db4b40b6d0018722168000c2d03605a0000c2d07316b140dcc0e72d01e2d03c1d02d5503434000c2d03616da5a05b6800c02d03a05a0000c0b400281680035af9a0ead84d1f3ac8000a0c2d00e5a5b68168190b6d2d02db4006242d3206c33685a05a0640b400018722 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p3 : Invalid 12 5 0x80000031000000508000006010000004500000083000000000000040000000a000000008000000040000001c0 11 0 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 4 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x200bb93a062903343c77d81d80300a0b85c606680520a0f1cf2072014018cd50b000031c80300181bd0defbe87a0cfba003c7babeeda01d80303a2d366fe00c028061785c0c0000a7a743d3df4019f741e3dd03abeeda01c80500ead3e1bf81401ae5dd5cac000c0f40e01e3b0f9acd054c1e390f9acd031083a606b72d60639036b7434ce4afda094d329acc145e737036b740e415ac34ce4afda094d329acc0d715349aac0c4fe07000e01e3b0b92cd054c1e390b92cd031084a604b72960629034b7424ce4afda09493292cc145e537034b740a4152c24ce4afda09493292cc0d7152492ac0c57e0900121716da05b6816da0030b40e816800032d03a05a0000c0b6d0e80b4f8fadb406001c3ab4300032d00a000702db43ab4300032d0061d0169f1f5b68140038001cbed1901f0eb7f02d06fe05b402d02832d00386400004870b53fb3169281b30640d866d4fecc5a4a06cc005a9fd9c01e2d03c1b02d4fe06c1b0000c0b40c85b696816da0030e (by decide +kernel)) (heap 5 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x219001b90061e0600181703035078281d00006001fd37e9bf7df4019e873c80c03df4f40187a0c003800900035a006b4002d01969681b02d000065a06c0b4000189fcca7f4fece00f1681e0d816a7f0360d8000601cb6d0b4b40c8168000312 (by decide +kernel)) (heap 9 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x20642bb93a060503342b85c606682202828350d0fb03006b72740dadab43c77d89fc5a0a0b8c0dada1ad50f1cf227f1681a7f3a0e0ae05718e40186a063586b7c7dfb400a9df803355da2c1457185e170315c06a0a3586b7c7dfb400a877e053755e2c0d77d7350360627f13f8070000627f0b40d8168000030069fcda7f762d25037613f83b803c5a0783605a06c1b0000c38 (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 16 _ _ _ 11 _ 0x20005a105a1005a032d2e2d2e0bba05a561a1a000666d00b40e816800031a45a0014691680031af9a0e8d84d1f3a08000a0c0038 (by decide +kernel)) (heap 35 11 (by decide) (@Direct.sound 17 _ _ _ 11 _ 0xb65709f36adf0c86a061b56f86435030d8078ec2e4b34153078e42e4b340c42129812dca5818a40d2dd093392bf682524ca4b3051794dc0d2dd029054b093392bf682524ca4b3035c54924ab0315f8240b4321685a06c0b400018 (by decide +kernel)) (heap 36 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x1379b6ef36c2209b41d526d9104fa0ea936c12dc9d034b4ad0f1df62bf168282e3034b684b543c73c8afc5a060f30701700b8c7200c250312c25be7efda0054efc0192aed160a0b8c2f0b8182e0250512c25be7efda00543bf0293aaf1606bbeb8a80b0315f8078ec2e4b34153078e42e4b340c42129812dca5818a40d2dd093392bf682524ca4b3051794dc0d2dd029054b093392bf682524ca4b3035c54924ab0315f82400b8b4b82ee8169586868001da1900b8b4b82ee8169596968001da2bf36afdd8b4140dd857e0ee00f1681e0d81681b06c0003125a06c0b400018 (by decide +kernel)) (heap 37 11 (by decide) (@Direct.sound 20 _ _ _ 11 _ 0x1379b2ef3642209b41d526c9104fa0ea936412dc9d034b4ad0f1df62bf168282e3034b684b543c73c8afc5a062e30701700b8c7200c250312c25be7efda0054efc0192aed160a0b8c2f0b8182e0250512c25be7efda00543bf0293aaf1606bbeb8a80b0315f991b2b84f9956f86435030cab7c321a8186403c7617259a0a983c7217259a0621094c096e52c0c520696e8499c95fb4129265259828bca6e0696e81482a58499c95fb412926525981ae2a49255818afc12640002d082d0802d019697169705dd02d2b0d0d00032d3200030b40d85b696816da0032d03605a0000cb40d816800030038 (by decide +kernel)) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p4 : Invalid 11 5 0x310000005080000060100000045000000830000000000000400000002000000008000000040000001c0 3 0 :=
  (@query _ _ _ 3 _ 0 (by decide) (heap 5 3 (by decide) (@Direct.sound 21 _ _ _ 3 _ 0x4b40d816800032e17000605c770078b40f06c0b40d836000181681902d000060005a016801680cb4004968190b6d2d02db4006005c3b058170e416 (by decide +kernel)) (heap 6 3 (by decide) (@Direct.sound 9 _ _ _ 3 _ 0x1e792fcf21cf20 (by decide +kernel)) (heap 7 3 (by decide) (@Direct.sound 9 _ _ _ 3 _ 0x1efb2fdf61df60 (by decide +kernel)) (heap 35 11 (by decide) p3 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p5 : Invalid 11 6 0x230000005080000020100000045000000830000040000000400000002000000008000000040000001c0 8 0 :=
  (@Direct.sound 28 _ _ _ 8 _ 0x8701dd03ba16809ff94fe1602c68d1680030040d3f8030038783ba3c1dd0b43817ff2bfc2c058d1a2d0b038185c206bfc0187a0240e1e0ee8f07742d0e05ffcaff0b0163468b42c0e0617081aff006056b4e8b4e82b02056840c04700f06c78361681e8033d3df41773c9a0600d86c16800300067a00c0181b0d7a1b361af4dfa7a1e8303d01800c00e1e0ee8f07742d0e05ffcaff0b0163468b42c0e0617081aff0061e8090380ee81dd0b404ffca7f0b0163468b4001802069fc018070f0774783ba168702ffe57f8580b1a345a1607030b840d7f80302b5a745a74158102b42060238078363c1b0b40f4019e9efa0bb9e4d03006c360b400180033d00600c0d86bd0d9b0d7a6fd3d0f4181e80c006001fb4000a2ff5fe740028298537ce800503b6800140361af4366c35e9bf4f43d0601fb4000a2ff5fe7400280076d0002a98537ce800500d86bd0d9b0d7a6fd3d0f4180090c0090c00030061a8c014b5c9b35180296b937c80c06dad99b9b8001875b0ed80656cc0db6e6e00061d6c3b60193ae87740c9d743ba0640c809fc1801fb400062ff5fe740018298537ce800303b68000c03d01807ed00018bfd7f9d0006001db40006a614df3a000c03d018098c0098c000300600300006000c2e2d2e0bba05b6da561a1a0b6d0062bf03ad9a1a3a057e13743e0b457e1d1d0f80d816db6abf0152c815f84d51b0afc26a8d80b6d00617169705dd02db6d2b0d0d05b680303ad9a1a57e2901374afc1f05a1d1d2bf07c06c0b6db4152bf14809aa57e1b04d52bf0d80b6d00601c005e0b40bc06c02db6d00d83600b6d0061c005e0b40bc06c02db6d00d83600b6d00600a30057d2eba741b051802be975d3a0daebe746d75f3a3600c09d93ac83b0138e9e80b4c9687474f401b0c9686c0d99b6db41d802a6e00a9b800181680cb6d00613b27590560271d3d016992d0e8e9e8036192d0d81b336db682b0054dc01537000302d0196da00c0036cb6d325c0d9b0b4c9700364b6d00c990b42eaff957e0001680c2d01800c018032d15f82bf006afc185c0b8642e05c01391c6c4706d1c1b048027238d88e0da3836090000a0030e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p6 : Invalid 11 5 0x210000005080000020100000045000000830000000000000400000002000000008000000040000001c0 10 14 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 5 8 (by decide) p5 (heap 6 8 (by decide) (@Direct.sound 22 _ _ _ 8 _ 0x437c9cf206c000019c80ce401864e790329fc0013f830039039039018001c80c587203390e4e79029c99e4e43939e40a0f939e40a73c9c97e793903901827f390281c9c80c385002e0642e000643273c806400006005ce404f25f9390e4e7902830e (by decide +kernel)) (heap 7 8 (by decide) (@Direct.sound 19 _ _ _ 8 _ 0x13b37d9befb00067677d80fb3bec061900ca7f0004fe1403b00ec3b00a0767667b33df6000c487677d80cec3b3bec067667b3b0ecefb0185ecefb019df65fb2fdf676000c13f9d80c0ec018706005c0c85c003b33d99efb0006005cec04f65fb3b0ecefb01850e (by decide +kernel)) (heap 8 3 (by decide) p4 (heap 32 11 (by decide) p2 (heap 36 11 (by decide) p1 (heap 37 11 (by decide) p0 (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p7 : Invalid 13 6 0x8200000141000000a08000005080000020100000045000000830000100000000800000006000000008000000040000001c0 12 17 :=
  (@Direct.sound 24 _ _ _ 12 _ 0x1145e3eb4b45f3168978fad2d17ec5a2178b95868c0c5ca0df09588b8889402ee4e818240cd7f93a06d6d5af9729d95dc9d030c819a225e3bec4fe2d052e507603ecefb02061c2ac032eec8ab1d640cb94168b8882e04dc0cd0024140a82415606745c606d6d0d6a878e7913f8b40d3f95073a5d44e04981831773c80c0d58eb20a2dd2ee79118196e9728bc0c1c2ac052dd2a0c8a8b95c19b819a00c82835148aec0c22073c991a0615be180df2ef80c068093f83002040c0001860c03003001845c208180e07741dd0b413ff29fc58058d1a2d00069fc00600c88667453ba885015edf0c4f28a064c9d1190b060204142cc640408184442d9820408206054f27a12541100e790d0300df05f0a82010f84127f06004081800030402081800c22c10304e13ba27742d019ff2cfd2c258d1a2d00103001b3f0064403618e8c360db90061b5702b8c7200c35031ac35be3efda0054dfc019aaed160abbeb9a81b033621220e1606395d44622a26683969206743070ab00ca84b41a066c6c2f030d86c01801997ce8c1c28c030d81d0bbe1ba01d0b40000acfce800c2201d83760ddf6840cd86620636ae30bc2e062b80d4146b0d6f8fbf680150dfc0a6eabc581aefae6a06c0cd88489385828e575104cd5e2a4e5a4829d0cb41c2ac052a1170454040d05022c2065e11521171030d8e56ba0d80600a0c1c28c053601d0bdf0dd00e85a0000367e7400611039e4cb900a646818afc008103015f9ee9ee8601802830030017c78401478410303ad9b1a15f80cafc0d9d0afc0d9f168affd02040cf40015f9cf3c991a07c80300000601505015f8afdb0540c57ed82a0a168afc306f41801800ce8000c019d6cd8d0afc0657e06ce857e06cf8b457fe8102067a000afce79e4c8d03e40180000c02a0a00afc57ed82a062bf6c15050b457e1837a0c00ce8000c00600c89b04e13ba27742d019ff2cfd2c258d1a2d00103001b3f00604e01e0d8f06c2d03d0067a7be82ee79340c01b0d82d0001800cf4018030e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p8 : Invalid 13 5 0x8100000141000000a08000005080000020100000045000000830000000000001800000006000000008000000040000001c0 12 1 :=
  (@Direct.sound 28 _ _ _ 12 _ 0x590b060dc9a0617420c9ffbecc82f21c3c8399f8204127fe4185d14c83010206174222160c9fcec07cf2640c2e86040208185d140054181040c2e9500ba0180fb60f4b5a832604e0627540c9822261e3a267870f187958c9c0c39476032111031c38ba149a1c4474dd1e1878382021e103e79e4081030e1747284c3c744cf031088828e174705268711165006e7932340c20c06f977c0601a024fe0c1653202040c20001860c0300300061070820609c27744ee85a09ff94fe9604b1a345a002069fc00600c8828a5d07cc1a252e83f60d100e790d0300df05f0282011584127f06004081800030402081800c20c10300e03ba07742d019ff2cfc2c058d1a2d00103001b3f006441597666e850899a561a30304a1e5632703e791c0c1c0c1ba280310a0870dd320533f1e583d2533f060f8e45b90f8606110ad070b03e47030e5be394361b0e22242a94c72b44621f03834407031ca07871115dc9d030c819aef23c0c8cee8a1fbd21e5772740c0a066ba38afdad37503c0cdc6ba261b44b95aeb5d683c0cd740390061503088a4fe7db07a5a4fe0c03b000005228242063421a0e818000c0e9f1f00cfc19115c19b819a00c82835148aec0cd822064671d91034db05720a1a067034db1416b940d1b6027030baa062db07be76136ef1ef826dab85c606682202828350d0fb033603812e066e57412890704043c2069caef6006edfc606743056938582f6382872c395d07051cae8650d2090828d083a0a1b7ff30d5a2bad3400f050355a6ce066c0b52da12d50aab43d6066c0db0db14568f80d8a0870c01436c6bad3400f050755aece066c14cfc038183e01e12060580b07ba0367e759f80cfc67e0030001890005c0c00a8280000c3a0000c2295d541b4afaa3a6c500f6c1e9693f832604e0627540c980380ee81dd0b4067fcb3f0b0163468b40040c006cfc01813817836bc1b0b400f4019e82bb9e4d03006c360b40c18300c0067a00c01872f1732023060204141baacac050233202040c2f1735037559580634374306e830ac441418180a0608444140182bad56215d6ab101e8d0df03d1b09ef80f087843ad1206e969705dd02db6d5fe15868682db4018cfcdb3f0124e342f06d78361687a00cf415dcf26818150150d86c16818306019e80300180322 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p9 : Invalid 12 5 0x41000000a08000005080000020100000045000000830000000000000800000006000000008000000040000001c0 11 1 :=
  (@query _ _ _ 11 _ 0 (by decide) (heap 5 8 (by decide) (@Direct.sound 26 _ _ _ 8 _ 0x201d805039006000c5fe05aa3abfc3a5a3a6d7f816a80daff0e9680d85a2ff3d0067a0bfc2a39e4ff20305fe15000c0b54d80b54d82d17f800cf4018034fe01c00ec0281c803000605aa5fe1d3a5a5fe1d3616a97f806ce9697f806c2d17f9e8033d02a5fe1cf27f9018152ff000605aa6c05aa6c168bfc0067a00c01a7f00e01c99be66e4ef266f99b93bc8519b90cc15c80305dd0a6e05b031c2a18d80c2d0506a8d8dc0b606385dd0a150c6c06070506a8d81cd0341528d7439a07054a35d0d8a04b15c871c87258a01602807054a05a0a0140b01d054a05a0a027f0674d801680014e9b002d0002803030300c00019d36005a00033a6c00b40007797050ac5050e056282875e5c14070707235c838e41dc8d000c02e1be7861dd2e1be7861dd0dd0a0600a0c0305005060061681b02db6d00b6d0060b1b7a0d9916032f4019041030cda07a00cf4f40e793bc80c0f406000305805801040cb40019e803000600c58dbd06cc8b0197a00c82081866d03d0067a7a073c9de40607a03000182c02c0082065a000cf4018003006 (by decide +kernel)) (heap 32 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x25c5b6816da05b68000cc8bfcc800169d169d0022d081864000181681d02d00000600cc816816801680cb4c8480e8b4c9d546cd64000bc64241d064241e320734464b49064002d3232b46a0d9101680cb4d40c0b4061b0645a74058102b42066c2d002d019b05a367b88376cddb168d806cb4b400b406194aeaa0da57d51d376896b52f2b45a96d09728555a9eb0302d03adad03882d0e803605b6da06c1b016da00c38016816801680c2d03605a00000c01da0000c15f9b57e8c5a8a068c2bf0470078b40f06c0b40d8360001872d03605a00000c018 (by decide +kernel)) (heap 36 12 (by decide) p8 (heap 37 12 (by decide) p7 (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p10 : Invalid 11 5 0x218000005080000020100000045000000830000000000000400000006000000008000000040000001c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 5 3 (by decide) (@Direct.sound 19 _ _ _ 3 _ 0xfa5c1319131902ea636a63617472d01e2d03c1b02d5506c1b0000cb9683b3b00c0b8239680f1681e0d816aa8360d8000607676027939012 (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x85ba5a9c27740b6db53f8965a5a0b6d0062101d6cd2d2bf05f1374afc0b45f1d1d2bf00d816db6a102a95f81354afc7609aa57e3b016da00c00eb6340f80691f80b40e83f006c0b6db405e02f06c1783602db40189c0c34a044c168ece836ece8d9681c4e1a50226260b476741b76746cb40e1c0a99ea2600a84b5d340f0c0f08360dd02a5be241740286820733bacee8381e181e174362c6817438d040e677d9df0703c303c23a6c040c941418180e050cf5001407860784021c1b438d8050601d74d190eba68cda3b098c801d6cd0a600c875b342980325a5a24d8190d86400b40c816db6805b680312 (by decide +kernel)) (heap 33 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x201efa030ec062b197f80d58c2ff341c0443c3c2000eeda000312ba883695f4474dfa983d03d01873a6c037680000c465fe03061a060ef20311000c5ae8506d6be1474d9b00766fb028300185c34a0217f9a0eac02d05bade5e6f7ceda051d06dd1b0d81c4fe527f1e1e12b2b15034fe6d3f994fe527f1e1e12b2b150313f994fe0f5027f2b00109fd3f800c4fe00030ee832e8c8643901875ad9a0cad74d1b32bfc0a4cbfc000a4c4dc85b89ec005002e22e017f814028000506 (by decide +kernel)) (heap 34 11 (by decide) (@Direct.sound 21 _ _ _ 11 _ 0x20077a1b0ef4dfa7a1e830ed83bdc930b9063b61ddee5585c831c77146cfc7f1f8039062b185fe6838bfc0aac60443c3c20026eda00050e87a6c3a1bf43d0f4f43d0614e9b00dda000050b8694042ff341d580620b75bcbcdef9db4063a0dba361b0380cbfc0a0c340c30e0eb0e3a00c520b75d806726a88ec8c02020a4b937c9aa23b2300808292ef26f9e4029b1b1c9aa23b0014e40028300289fca4fe3c3c256562a0a9fcda7f329fca4fe3c3c256562a0a27f329fc1ea04fe5600213fa7f0c180dd05d1b4100c05409fc189fc0d8680c9b0d01905a0b21b0d0640c809fc18774197464321d9df6030e (by decide +kernel)) (heap 36 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x10e2d05030e00e03ba07742d02c0bff95fe1602c68d1680030c181035fe00cf4dfa6fdf7d0067a1cf20300f7d3d0061e8303e583d252ff062c01c0c2e2818b01c07740ee85a027fe53f8580b1a345a000c01034fe00c05c1f00181e0da181e0d85a007a00cf410c0bb9e4d03002f03086c2086c1680030c18300cf4018031180ea81a301c07740ee85a05817ff2bfc2c058d1a2d00061830206bfc01819052e4940ceaa295d697156c145e2a0675507aa452bad2e2ad81ae2a29150301ecc380ee81dd3e2d0cfd02040cf402dcf2681f24a06160682a06683a05d9858d1a2d0007986f4081030291503006238078363c1b0b40f4019e9efa0bb9e4d03006c360b400060033d00600c3e583d252ff060b000f74ef20ee4018743d361d0dfa1e87a7a1e830a3db017006c02801c0c16000001895d441b4afa23a6fd4c1e81e80c38f6c01701b0060d74d06ce9b1af9a3a6c1800000a0c02d03605a0000c032190b40f4019e873c80c00b4001800cf40180312 (by decide +kernel)) (heap 37 11 (by decide) (@Direct.sound 25 _ _ _ 11 _ 0x101040c01b54afc3a74b4afc3a6c6d52bf00d9d2d2bf00d85a0affd0067a054afc39e4ff20302a57e000c1b54d81b54d82d0006afcf4018036aeba0db57dd1b3b03b575d06dabee8d9c81c15f82bf15f81b57e06c2d057fe8033d057e73c9a060afc57e0afc0b4001abf3d00600c3fa6fd37efbe8033d0e7901807be9e8030f418239684f1689e0e816aa85a5a000602e0f80bc2f06d7c2f06c2d003d0067a05e15dcf2681801780bc360bc360b40c18300c0067a00c01801de86c3bd37e9e87a0fb1d06fb1d1b3b00e01efa03e4741be4746ce403aed9e80d80e3600c4fe653fa7f670078b40f06c0b53f81b06c000300e (by decide +kernel)) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p11 : Invalid 11 4 0x208000005080000020100000045000000830000000000000000000006000000008000000040000001c0 10 6 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 8 (by decide) p10 (heap 6 8 (by decide) (@Direct.sound 21 _ _ _ 8 _ 0x43939e790dfa0000337c9cf206c000018723c0c8ce4c0ae414340ce069b9e43fe80000ce400e007153584cd6003bc80c4dc80c213626724007200303926e792414e4d8724dcf24829c9be406726790e43939e40a0c0e4b8190b872000b0e (by decide +kernel)) (heap 7 8 (by decide) (@Direct.sound 20 _ _ _ 8 _ 0x10ecefb37d9befb00f41f66fb37df6000c0149811032338ec881a6ecff67fbec03d06760070038a9ac0266b0deeb7bbd8b77d80c4dd9377d920610026c4ce4823763745bb16ef7d9284dd800c6b92bb3bec4818b8ecefb12062e6b928170bbb3bec067667b0ec3b3bec06140ecb8190b876000b0e (by decide +kernel)) (heap 32 11 (by decide) (@Direct.sound 23 _ _ _ 11 _ 0x200030c8000c001800cc8dad3b680ae2e3e75b5a02b8b83b68005b6800c000627f3201a0019d0c8935d68064126bad00c81ab41040ed0b4916041030019900006190b40e81680000300600030b40d816800003006dad37680ae3a6c02db4b400b6d001807015f9b57e8c5a8a068c2bf0470078b40f06c0b40d8360001876d69bb40571d36016da5a005b6800c220680067436e26bad00d8e26bad00d81ab41040ed0b4916041030019b000060640b40e81680000300605a00140b4001ad7cd0756c268f9d64000506007089681d02d00000600c00061681b02d00000600c04fe6d3fbb169281bb09fc1dc01e2d03c1b02d0360d800061db5a6ed00b8e9b00b6d2d002db400601681d02d00000600c0b400281680035af9a0ead84d1f3ac8000a0c00e05a019001866db4b4000065b6800300180322 (by decide +kernel)) (heap 36 11 (by decide) p9 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p12 : Invalid 11 4 0x204000005080000020100000045000000830000000000000000000002000000048000000040000001c0 10 2 :=
  (@Direct.sound 30 _ _ _ 10 _ 0x114293f8f6c1e9693f8307c726dc87d3032e1a80245c13f9f6c1e9693f83364c00003dd3bc93b90061700b81700000b81b02e96002e2d1302002e00170b000846fe00c0190211bf8030015f8afd5f81b57e0141c0961e39e40062bf00a002732e60602ed80f7c4b1f000062bf057e00140e019448e794607c0c029283801819c3800062bf02ee790181b3003070c54040d610315f9f57e7d5f80515f9d57e01457e6d5f80557eafc57e2bf3a6c57e00070a002bf00a2bf32afc57e0640006141326642457e641326642457e655f80500002800074d80001c0015f8050000a64002d0e11000c81b03296000c80005c057e0140000a19000b438440ba18a5d15916104d8833a006e4787702b22c209b1060061e1301f03106172e05c0b8001f031065c3e6f0fc74f98255f7e3a2db80e8b2e07e03723c3b815916104d883000075a75a03101bc0993361299316120ac8b0826c418007c0c4180900905093723c3b856458413620ce9d015916104d8830e80ac8b0826c41817056458413620c2e5cb82b22c209b10605c0d002b22be09b106005c03d3d0065cc431001d0038570b6b837580362eb01e00000000004ba0dba366c00d824b80ac8b0826c41802b22c209b10788629621b366206c00056457c13620c0c970f87cd80192e0ac8b0826c4180ac8b0826c41807a7a00c030f098000f818830741b746cd801b048000ac8af826c41801b031060006cb40601d9df6030e06b2cec81735b676c325c2328000003fa7a1e830360190693f8019013f830ecbf67601c004870a1d84311d82c14ec029d9df67a0fb3bec061d89bb3becf419d8a95d83760ddf6840c3b00a763a0df63a36760240c8190c8007601403b00a0761c15d9dbbfec062e3beceddff603717606017761d17761d1e177677b3bec0606ec1bbed30345d8b80dda4bb4977da503003761ba370f030f760ddefb4e685c760033b03435d9df6760301aecefb3b019d81a0f9d9b3e766fb3bec061ad8aececc9ae8aecdf667bedcc2980067677d87677df600c18abe651193b3b2eabe6d11b3b33d97efb236468000067677d827f2e9fc13f8036cd802e02a0000ec3832274f8f804fe0c000ec3b00a3db057006c02801e9e8030000f4f4018001b0018000000030c80001c57e1757e64b82bf000b8afd5f82c29700b8000afc069fc018322 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p13 : Invalid 11 4 0x202000005080000020100000045000000830000000000000000000002000000008000000440000001c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 4 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x40001800074d80001c0015f8030000600afc0180000c3200168700f4b805fd0f40f4f40287a7a1e8506abe6511939392eabe6d11b3933c97e793364680000a7273c827f2e9fc13f8056cd802e02a0000e438502e1700015f80d3f8050a1902e64b8642e00000506 (by decide +kernel)) (heap 10 1 (by decide) (@Direct.sound 27 _ _ _ 1 _ 0x81742f4ba2b22c209af0a7400dc8f0ee0564584135e1400c3c2603e05e142e5c0b8170003e05e14b87cde1f8e9f304abefc745f700b2e07e03a6e4787702b22c209af0a0000eb4eb400de02f13266c253262c2415916104d785000f817850120120a126e478770ac8b0826bc29d3a02b22c209af0a1d015916104d78502e0ac8b0826bc285cb970564584135e140b81a0056457c135e1400b807a7a014b9785e003a0070ae16d70eeb00bac0780360000000009741b746cd801b0497015916104d78500564584135e16f0bd2bc366cbc0d8000ac8af826bc28192e1f0f9b00325c15916104d785015916104d78500f4f4028061e130001f02f0a0e836e8d9b00360900015915f04d785003605e14000d9681403939e40a1c0d659d902e6b6ced864b84650000007f4f43d0a06c0320d27f0032027f0a1c97e4e40380090e (by decide +kernel)) (heap 33 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x400c81b032b44c0800c89600320005c57272eff9028b8e4e5dff2057172063905dc8745dc874785dc9de4e790281b906e794c1510b80dca4b94973ca5053900dc86e8dc3c0c3dc83779e539a171c8014e40d0d7273c9c81406b939e4e40a720683e726cf9c9be4e790286b62b939326ba2b937c99e79730a60029c9cf21c9cf3c8050a01e9e80500000000a0006c00a19000038 (by decide +kernel)) (heap 36 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x2000ca816da000c0018553f800ca8c626e6301c82c0c306040ca8bfd72e5c032a27f001950390060032a000030006000c2be9e80f90060032bc80ce4019501ea9d8aa6bc7aa154de9e80f90060032a05b68000c2a9fce800ca8a947461b1536e401951081aa000ca8293f8270307c03c640c2b0561f74069fcea7f013f89fc00600030e5439006000ca86a0d8000300061a001800300061503df407c8e837c8e8d9c8095db3d01b01c6c01950f418000060030a80155feb972e0195072f418f406153d01800ca87a03001950e40e40e406543d01800ca827030580000060d74d06c6be68e9b2c007a030e3db015c06c01835d341b3a6c6be68e9b06000002832a0150d81502a000054a9500f4f4029500f4f402950003d3d0f428640c864003900601c8030390e0032a (by decide +kernel)) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p14 : Invalid 10 5 0x1180000020100000045000000830000000000000200000002000000008000000040000001c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 3 4 (by decide) (@Direct.sound 24 _ _ _ 4 _ 0x5b2b7ce9756e8640a061756e8640a06170000120168016805a005a032d0b968000c2d03205a0000cb40c85b696816da0032d03855b2b7ce9956e8640a061956e8640a061900b42a150a81681902d00006540004970c81746b46aac80005a016801680cb42e5a0ec5aca06ec0ee1a03c5a0783605a2a0d836000185a0642db4b40b6d0018540b446b46aab80005a016801680cb4b805a06c0b40001816800502d000606c0e86c0002830b40e1500171c9d03048180b81718180090503a0000c000001801681b02d000061681902d00000600c00039006003000001800050360000c012000024002d00b400b4065a5a0640b4000189fcba7f2e026d2db40b40b85b696816da0030e1df657bec3bec04f3c95e790e790120172a170a815000000a0030e (by decide +kernel)) (heap 4 3 (by decide) (@Direct.sound 24 _ _ _ 3 _ 0x4000e3656f9d2eadd0c8140c2eadd0c8140c2e00168016805a005a032d0b968000c2d03216da5a05b6800cb40c81680003003854000e5c3205d1ad1aab200016805a005a032d0b9683b169281bb03b8680f1681e0d8168a8360d80006168190b6d2d02db4006156cadf3a655ba1902818655ba19028186402d0a8542a05a0640b400019500b446b46aab80005a016801680cb4b805a06c0b40001816800502d000606c0e86c000283000e1500171c9d03048180b81718180090503a0000c000001801681b02d000061681902d00000600c00039006003000001800050360000c00e0001c0002d00b400b4065a5a0640b4000189fcb9713f81ed2db40b40b85b696816da003121df657bec3bec03f3c95e790e7900e05c2a05ca815000000a00312 (by decide +kernel)) (heap 5 1 (by decide) (@Direct.sound 23 _ _ _ 1 _ 0x2da32da325b6972a64c96972ada2eda2e5b685cb968540f4019e9e9cf203394fe7273c8141801e9e87a17939e4e40614000b4065a5a1680c02d2d0b40605a03000b400600c2d0018030018032d00067a00c00609fd3f9503939e40a00c0ada1c9cf20500060542a0009fc02800c28150a80027f00a0030a (by decide +kernel)) (heap 32 10 (by decide) (@Direct.sound 25 _ _ _ 10 _ 0x85a06c0b6db402db4018169681b02db6d00b6d00605a5a06c0b6db402db40185a5a015ad2baad1695b415aa0556872c0c2d03ad8d0be01a47e02d03a0fc01b02db6d05780bc3b05e1d80b6d00606074a06182d0e004f05a09e036016db680ec3b005b680302d00c800c325b6da00030b6d0065a5a06074a06182d0e004f05a09e036016db680ec3b005b680300ad6959568b4ada0ad502ab4396061681d6c685f00d23f01681d07e00d816db682bc05e1d82f0ec05b680302d00c800c325b6da00030b6d00605a0168b02d00b45ad6cd0656ba68d997b94014b800a5cf7280000a0c02d2f680192e000c00600c2e5b6da0000c00600c2db413f9680c2d0018b06 (by decide +kernel)) (heap 33 10 (by decide) (@Direct.sound 25 _ _ _ 10 _ 0x417f9d003b68bfc018720300dda000317f9d003b68bfc0181c80c03768000c03d3d0f4287603000390180340030680060033b33d858a006ce001b382c5076000c280000afc0614000f9f0d874e81bb40a0190058027f002e64b80005c04fe1419b36170c9902e00afc060afc00a0afc0614282bf0ac50050700141c5628e42e0642eafc02b140141c00507158a390015f814028000506 (by decide +kernel)) (heap 34 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x403018e8bfd7f82ff067677d80c0376800140c063a2ff5fe0bfc187677d80c03768001403d3d0f4199000e418001f3e1b0e9d037680c03200b00000600d000c1a001800ce4cf2562802b3800ace2b141c80050600002bf0283004fe005cc970000b809fc185366c2e193205c0390182bf00182bf028306 (by decide +kernel)) (heap 37 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x102d02d002d019689fd3f9b012016816801680cb44fe6d3f80700060dad376825c74d805b6968016da0036d69bb412e3a6c02db4b400b6d001802c05805a05a005a032d002d3a2d3a00b4061681d02d000060afc0385a0740b400018000c0b40d85b696816da003000ec0287000e4061c2d03605a0000c00c8642d03d0067a1cf203002d00060033d00600c4805a745a7401680c2d03a05a0000c15f80700b40b400b4065a05a0740b400018000c0b40d85b696816da00303b3b33d99efb00061c003901890b40d816800030032190b40f4019e873c80c00b4001800cf4018030e0007a7a1e830d864d864003b00a07601403b160007a7a1e850d864d864003900607200c039160030361b0b6d325c361b0b4c970c8642db40c8642d0ba7fe53f8001680c0b40600300600cb44fe09fd3f80306 (by decide +kernel)) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p15 : Invalid 10 4 0x1080000020100000045000000830000000000000000000002000000008000000040000001c0 9 7 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 4 8 (by decide) p14 (heap 33 8 (by decide) p13 (heap 34 10 (by decide) p12 (heap 35 10 (by decide) p11 (heap 36 10 (by decide) p6 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p16 : Invalid 12 5 0x41000000908000001040000060100000045000000830000000000000800000004000000028000000040000001c0 11 12 :=
  (@Direct.sound 27 _ _ _ 11 _ 0x552d2b247a121415749cdfc5e064cf4f79340c3d0064c00dc82062ff0402081932859401b9e4c8d0308301be5df0180a8095f830c18060064c00dc82062f2337f6fe2f89bf830302f808257e0c10082064c2da6ae91e8485055d2737f178193320680e9280f81d000be9ef27f9019efa7a00c9889b36203f68001400dc82062ff0402081937401b9040c0302f808257e0c10082064c5d7406ba6d6866045a10302d01da08b4206130000dc9fe4e4040c27b40774701ba2814c0002bf062604df3a0016f27007072000c980e64200066c0076801680ca4001680c2d0181680cb42d0184c57e0afc0eda000500393bc9de4061b0a8ee8d01b36151dd1a0366c2a3be341b36151df1a0d81b015f8300064fb3b3bec064c4c3e0069854c7681b9e406060147a698039040c031f0095f8300064c24c8b9901808105085858580a0be0810055e1040c981cf264681846f86037cbbe0300a0257e0c306018019303830d06f4183c40c91d0051420270a0204c0c9800076d00002fa7a1e833d3de4ff2033df4f4019317c55300dc82062ff04020819354742027161032f5530b9901808105085858580a0be0810055e1040c9fa7bc9a061e803262ea6cc4803720818bfc10082064cb006e410300c0be02095f8304020819300373c991a0615ba185ba06e9774060340afc1860c030032616b42605b680005a7408b42064c02d02d019303a267739b8bd32f4c3a260132d02d02d01930f5cddf5377d46057a07a0c00259b93a4b37f93bc9a81c7200c3e05e06bb20e68a3c1b2e05606bb2e9d83ba01b0e68ae9d83be074362814c5078000e0015f830376800141c1b071b0e4143e00064c00de86f7df43d067be9e87a0cd81e8720c03df4f43d060000cf7937c9b0053639000a0c0000f419e9efbe87a1e83061e9300526e43206c33e9300526e400f40281e805064cecefb019d87677d80ceccf6761d9df6030bd9df6032601fb4000a27f4fe740028098137ce800503b6800140361af4366c35e9bf4f43d0601fb4000a27f4fe7400280076d0002898137ce800500d86bd0d9b0d7a6fd3d0f4180090c0090c00030061a8c014b5c9b35180296b937c80c06dad99b9b8001875b0ed80656cc0db6e6e00061d6c3b60193ae87740c9d743ba0640c80afc1800326 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p17 : Invalid 12 4 0x4080000090800000104000006010000004500000083000000000000000000000c000000028000000040000001c0 11 4 :=
  (@Direct.sound 29 _ _ _ 11 _ 0x228bc2d4cb17818384580658aa64e049818b9530c5dcf20303e7911818708b014ba62c749052e54cb01cf264681856f86037cbbe0301a0257e0c30601801931d32160c040828598204082064c039e4340c037c17c2a08043e104afc18201040c988489385828e54d104cd5e2a4e5a482930cb41c22c052a1170454040d05022c2065e11521171032601cf265c80532340c5fe7ba7ba180600a0c00c98742ef86e80742d00002fa7bc9fe4067be9e8032632160c1b9340c2f84195ff7d8905e438790737f04082e55f830830201040c2153130f1f133c0c4222063843a63c61e0e08087840c3953e79e4081032111051d31c42ca00dcf26468184180df2ef80c03404afc1860c03003260a1c073c8681806f82f8141008ac2095f8304020819301c09703372a609448382021e1034e54fb003767e30326182b49c2c17b1c143961ca983828e54c328690484146841d05261efa7a1e833e07a1c8300f7d3d0f41800033de4ff20b9000a0c0000f4187a070f4e81f0efa1e81e8030e4cbc5cc808c180810506e8b0b014686e860dd0605888283030140c1088828032632035a1b2202d01969a8181680c260c802d69d02056840c9805a05a03260b44cf7106e99ba62d130099681681680c9807266f99b93bc99be66e4ef21466e433057200c177429b816c0c70a8636030b4141aa363702d818e1774285431b0181c141aa3607340d054a35d0e681c1528d74362812c5721c721c96280580a01c1528168280502c0741528168280afc19d36005a00053a6c00b4000b797050ad5050e056a82875e5c14070707235c838e41dc8d000c98a9ac0666b0deeb7bbd9b77d80c4dd9377d920610066c4cec82376374dbb36ef7d928cdd800c6b92bb3becc819b8ecefb32066e6b928371bbb3bec067667b0ec3b3bec06149801de86c3bd37e9e87a0c3b60ef724c2e418ed8777b9561720c71dc51b3f1fc7e00e418ac613f9a0e27f02ab18110f0f08009bb6800143a1e9b0e86fd0f43d3d0f41853a6c03768000142e1a50109fcd075601882dd6f2f37be76d018e836e8d86c0e0327f02830d030c383ac38e8031482dd76019c9aa23b2300808292e4df26a88ec8c02020a4bbc9be7900a6c6c726a88ec00539000a0c00a2bf295f8f0f085858282abf36afccabf295f8f0f0858582828afccabf07a815f95800857eafc30603741746d040301502bf062bf0361a0326c340641682c86c341903202bf061dd065d190c87677d80c3ad6cd0656ba68d994fe05264fe00052626e42dc4f60028017117009fc0a01400028326 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p18 : Invalid 11 4 0x108000001040000060100000045000000830000000000000000000004000000028000000040000001c0 10 1 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 9 (by decide) (@Direct.sound 24 _ _ _ 9 _ 0x100c063a2ff5fe0bfc19d9df60300dda000503018e8bfd7f82ff061d9df60300dda000500f4f43d06640039060007cf86c3a740dda0300c802c0000180340030680060033933c958a00ace002b38ac507200141800009fc0a0c015f8017325c0002e02bf0614d9b0b864c81700e40609fc00609fc0a0c1827f0ac50050700141c5628e42e0642e9fc02b140141c00507158a390013f814028000506 (by decide +kernel)) (heap 9 2 (by decide) (@Direct.sound 27 _ _ _ 2 _ 0x8174314ba3b32c20db1067400dc8f0ee07665841b620c00c3c2603e0620c2e5c0b8170003e0620cb87cde1f8e9f304abefc745b701d175c0fc06e4787703b32c20db1060000eb4eb4062037813266c253262c241d996106d883000f818830120120a126e478770eccb0836c419d3a03b32c20db1061d01d996106d88302e0eccb0836c4185cb9707665841b620c0b81a0076657c1b620c00b807a7a00cb98862003a0070ae16d706eb006d5d603c00000000009741b746cd801b049701d996106d883007665841b620f10c52c4366cc40d8000eccaf836c418192e1f0f9b00325c1d996106d88301d996106d88300f4f4018061e130001f031060e836e8d9b0036090001d995f06d88300360620c000d9680c03b3bec061c0d659d902e6b6ced864b84650000007f4f43d0606c0320d2bf003202bf061d97ecec0380090e (by decide +kernel)) (heap 34 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x1003206c0ca5800c8b44c0800c8001315d9dbbfec062e3beceddff603717686057761d57761d5e577677b3bec0606ed1bbedb0345dab90ddb4bb6977db503043761ba372f232f768ddefb4f695c760033b03435d9df6760301aecefb3b019d81a0f9d9b3e766fb3bec061ad8aececc9ae8aecdf667bedcc2980067677d87677df600c19303d3d0060006c00600000000c320000726 (by decide +kernel)) (heap 35 11 (by decide) p17 (heap 36 11 (by decide) p16 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p19 : Invalid 11 3 0x101000001040000060100000045000000830000000000000000000000000000028000000040000005c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 9 (by decide) (@Direct.sound 24 _ _ _ 9 _ 0x258004237fb40600c8108dfed018000d613f87401b1d8e804fe35806b0000090703c061ac3c5a162c9fc12120449ceb981835c0d61ac7c0b4060e88bad83b3171705a032ba6dd317db1b0f5b223606cecc5c5c1680ca36eb23a06c12000014b40c9686c640e9b9d56bb0303a6e755aec0c36320074f591eb21d0064b4061c6c65119000bb63688d864b800000009fcca7f0480142d00b44890f5a0ebc00a66d1cc500542c800532069ae9425d144ba2c3a158c00050c80502c00502d105e0142f4af16137c6c66f2436320e85630005800a190500507005000a04e62800a000140285c2c00502d10005bc2f4af16137c6c6ef2436360e85630005800a064b8a00a0e00a001409cc50014000d6860ac8c8cd349a8287a000a00140b00e856300014002801400b8190b800172d038506 (by decide +kernel)) (heap 34 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x44e17432a7288ca88c81905273bfb5981ab804e77f6b3037121ea0073d1d073d1d0e073d740e9680c0c23212d440d9000e4320da413870818219726eadc1c8c1c23755dd2d0e281c2a0061b051d373aad7606074dceab5d8186c14074f5b1eb61d006cb40613149cefed6606ae0139dfdacc0dc4c7a811cf4751cf475391cf5d03a5a03030cc84b59036402398cc36984e1e2060c65c9bab72733270cdd7774b43ca470a80186c1474dceab5d8181d373aad76061b0501d3d6c7ad87401b2d0186b6a8326baa8d99118010ea001ca8daff0380d9680c0c8000192d018726 (by decide +kernel)) (heap 35 11 (by decide) (@Direct.sound 28 _ _ _ 11 _ 0x8a1c1938186940898c85a05a0001400296bb3a0dbb3a365a071500337005375a02081940c2161040c1040c0060c0c00506062d11363408206e81040cb430617c0081866041030018208180ee83a0ee83a0ee8e83ba3a00ed13020819244c80f0706113082060381810f150301c0c08a45414b404103545e117840783da0d12041032c0820602f97082065a4862dd2437c1de83a0ef47c374281c000c2d001800030001800c6c2683e3633484fb2000283001ad7cd0756c268f9d640005065a0a30057d2eba741b051802be975d3a0daebe746d75f3a3600c381533d44c015096ba681e181e106c1ba054b7c482e8050d040e67759dd0703c303c2e86c58d02e871a081ccefb3be0e0786078474d80818a82830301c0a19ea00280f0c0f08043836871b00a0c262a0650ba5d0b414581845c20818a74f27a120308b040c060060c1c20c0301802830708301405f1e10051e1040ed03d1a1be07a3613df01e10f0875a2426242f5168980035a0604103081841c2081861438184182060a0870c00c30a0870c01435a07a3437c0f46c27be03c21e10eb4484ed2e1be7861dd2e1be7861dd0dd0a0600a0c0305005060064c22175a0006ad04103b42d24581040c006130b4002ad7cd0756c268f9d640005064c4e061a502260b476741b76746cb40e1c0a99ea2600a84b5d340f0c0f08360dd02a5be241740286820733bacee8381e181e174362c6817438d040e677d9df0703c303c23a6c040c541418180e050cf5001407860784021c1b438d805064c0b402d16b5b34195ae9a3665ee50052e002973dca000028326 (by decide +kernel)) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p20 : Invalid 10 3 0x1040000020100000045000000830000000000000000000000000000028000000040000001c0 8 8 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 32 10 (by decide) p19 (heap 35 10 (by decide) p18 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p21 : Invalid 12 5 0x41000000908000001020000060100000045000000830000000000000800000004000000008000000240000001c0 11 10 :=
  (@Direct.sound 27 _ _ _ 11 _ 0xaa5a5648485035d1e83d03267a00cf43d0064c640408180bfc10082064ca1653202040c20001860c03003263202040c000fda37f0060030402081930b69aba424281ae8f41e8193320680e9280f81d0007e8033d3df4f4019311366c407ed00018c808103017f8201040c9ba0c0408180003040208193175d1ae9b5a0198116840c0b4076822d08184c003030300c0001898137ce8003bc9c01c1c800326398a80019b001da0005a03290005a030b40605a032d0b4061315f82bf03b68000c00060000c00193e4e4064c4c3b40c76030063d34c3e00a9854c0018000300064c24c990102061173502c2c2c0305f040802af082064c02040c0001860c030032607061a0c7a032400c508e8340c9800076d000019e80cf4019e9efa7a00c98be2a9b202040c05fe080410326a8e841a065eaa63202040c22e6a0585858060be0810055e1040c9fa00cf43d0064c5d4d9893202040c05fe0804103265990102060000c10082064c0c04081800030c18060064c2d6816da13000b4e80116840c985a005a03260744cee73717a65e98744c0265a5a005a032607a0300b7418060000c0dda00030706c1c6c39050f80019303d3a1e9efa00cf4f4067bd80c00e4067bd9becd8019b1d80030a00c03df4f43d0a7a7befa1e8030a1e9300526e43206c33e9300526e400f40281e805064ce406721c9cf2053933c9c87273c8141f273c8149807ed000189fd3f9d000602604df3a000c0eda000300f40601fb4000627f4fe7400180076d0001898137ce800300f4060263002630000c01800c0001800326 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p22 : Invalid 12 4 0x4080000090800000102000006010000004500000083000000000000000000000c000000008000000240000001c0 11 2 :=
  (@Direct.sound 27 _ _ _ 11 _ 0x8a2f0b532c2c346062e54c3171d80fb3bec0818708b00cba62c749032e54cb17818384580a58aa60102060000c30601801931d3202040c22216cc1020410326004081800030402081931091070b031ca9a2311513341cb4903261838458065425a0d033636178193002040c05fe7ba7ba180600a0c00c98742f7c37403a1680000fd0067a7be9e80326320c0408185f08885832bf3b01f3c89030830201040c21531e30f0b09381872a676032111031d31c4261e3e26781884441470874c594c80810308000618300c00c982870040818000304020819305868c0cdca9825150b09381a72a7c9cf2381930c15a0e1607c8e061cb0e54c1c0c72a61948242063421a0e81930f4f4067bd80c00e4067bd9fec176000c280300f7d3d0f4287a070f4e81f0efa1e81e8030e4c233202040c2f1735037458580634374306e8302c441418180a0608444140193195a3506c880b4065a6a0605a03098322d3a02c0815a1032616801680c982d133dc41ba66e98b44c0265a5a005a032600c0c0c030000674d80168000ce9b002d0001de5c142b54143815aa0a1d7970501c1c1c8d720e39077234003262a6b199ac007790189b9018466c4cec800e40060724dcf24829c9b0e49b9e49053937c80ce4cf21c87273c81419300f7d0187603158c9fc06ac613f9a0e0221e1e1000776d0001895d441b4afa23a6fd4c1e81e80c39d3601bb4000062327f01830d030779018880062d742836b5f0a3a6cd803b37d8141800c2e1a50109fcd075601682dd6f2f37be76d028e836e8d86c0e2bf295f8f0f085858281abf36afccabf295f8f0f0858582818afccabf07a815f95800857eafc0062bf00018774197464321c80c3ad6cd0656ba68d994fe05264fe00052626e42dc4f60028017117009fc0a01400028326 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p23 : Invalid 11 4 0x108000001020000060100000045000000830000000000000000000004000000008000000240000001c0 10 1 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 9 (by decide) (@Direct.sound 25 _ _ _ 9 _ 0x417f9d003b68bfc018720300dda000317f9d003b68bfc0181c80c03768000c03d3d0f4287603000390180340030680060033b33d858a006ce001b382c5076000c2800009fc0614000f9f0d874e81bb40a019005802bf002e64b80005c057e1419b36170c9902e009fc0609fc00a09fc06142827f0ac50050700141c5628e42e0642e9fc02b140141c00507158a390013f814028000506 (by decide +kernel)) (heap 9 1 (by decide) (@Direct.sound 27 _ _ _ 1 _ 0x81742f4ba3b32c20daf0a7400dc8f0ee07665841b5e1400c3c2603e05e142e5c0b8170003e05e14b87cde1f8e9f304abefc745f700bae07e03a6e4787703b32c20daf0a0000eb4eb400de02f13266c253262c241d996106d785000f817850120120a126e478770eccb0836bc29d3a03b32c20daf0a1d01d996106d78502e0eccb0836bc285cb9707665841b5e140b81a0076657c1b5e1400b807a7a014b9785e003a0070ae16d70eeb02bac0780360000000009741b746cd801b049701d996106d785007665841b5e16f0bd2bc366cbc0d8000eccaf836bc28192e1f0f9b00325c1d996106d78501d996106d78500f4f4028061e130001f02f0a0e836e8d9b0036090001d995f06d785003605e14000d9681403939e40a1c0d659d902e6b6ced864b84650000007f4f43d0a06c0320d2bf003202bf0a1c97e4e40380090e (by decide +kernel)) (heap 33 11 (by decide) (@Direct.sound 22 _ _ _ 11 _ 0x1003206c0cad1302003225800c8001315c9cbbfe40a2e393977fc815c5ca18e457721d57721d5e577277939e40a06e51b9e5b0544ae4372d2e5a5cf2d414e443721ba372f232f728dde794f695c720053903435c9cf2720501ae4e7939029c81a0f9c9b3e726f939e40a1ad8ae4e4c9ae8ae4df2679e5cc29800a7273c87273cf201429303d3d00a000000014000d8014320000726 (by decide +kernel)) (heap 35 11 (by decide) p22 (heap 36 11 (by decide) p21 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p24 : Invalid 11 3 0x101000001020000060100000045000000830000000000000000000000000000008000000240000005c0 10 0 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 3 9 (by decide) (@Direct.sound 24 _ _ _ 9 _ 0x258004237fb40a0c8108dfed0280000d613f87401b763a004fe35806b0000090703c061ac3c5a162c9fc12224e75cc141ae06b0d63e05a050900e88bad83b3171705a052ba6dd317db1b0f5b223607662e2e0b40a51b7591d0366c1200000cb40c9686c640e9b9d56bb0503a6e755aec1436320074f591eb21d0064b40a1c6c65119000bb63688d864b800000009fcca7f04800c2d00b44890f5a0ebc00a66d1cc500542c800532069ae9425d144ba2c3a158c00050c80502c00502d105e0142f4af16137c6c66f2436320e85630005800a190500507005000a04e62800a000140285c2c00502d10005bc2f4af16137c6c6ef2436360e85630005800a064b8a00a0e00a001409cc50014000d6860ac8c8cd349a8287a000a00140b00e856300014002801400b8190b800172d038506 (by decide +kernel)) (heap 33 11 (by decide) (@Direct.sound 19 _ _ _ 11 _ 0x11385d0ca9ca232a232064149cefed660aae139dfdacc15c487a8001cf4741cf474381cf5d03a5a050308c84b5105640e4320da41387082800865c9bab707230708dd57ba5a1c503854014360a3a6e755aec140e9b9d56bb050d8280e9eb63d6c3a00d96814262939dfdacc155c273bfb5982b898f500239e8ea39e8ea7239eba074b40a06199096b20ac91cc661b4c270f1050018cb93756e4e664e19baef74b43ca470a80286c1474dceab5d8281d373aad760a1b0501d3d6c7ad87401b2d0286b6a8326baa8d99118043a8001ca8daff0380d968140c8000192d028726 (by decide +kernel)) (heap 35 11 (by decide) (@Direct.sound 28 _ _ _ 11 _ 0x8a1c1938694089898c85a05a0000c00196bb3a0dbb3a365a071500337005375a02081940c2161040c1040c0060c0c00506062d11363408206e81040cb430617c0081866041030018208180ee83a0ee83a0ee8e83ba3a00ed13020819244c80f0706113082060381810f150301c0c08a45414b404103545e117840783da0d12041032c0820602f97082065a4862dd2437c1de83a0ef47c374281c000c2d001800030001800c6c2683e3633484fb2000283001ad7cd0756c268f9d640005065a0a30057d2eba741b051802be975d3a0daebe746d75f3a3600c381533d44c015096ba681e181e106c1ba054b7c482e8050d040e67759dd0703c303c2e86c58d02e871a081ccefb3be0e0786078474d80818a82830301c0a19ea00280f0c0f08043836871b00a0c262a0652ba5d0b414581845c20818a74f27a120308b040c060060c1c20c0301802830708301405f1e10051e1040ed03d1a1be07a3613df01e10f0875a2426242f5168980c05a0604103081841c2081861438184182060a0870c00c30a0870c01435a07a3437c0f46c27be03c21e10eb4484ed2e1be7861dd2e1be7861dd0dd0a0600a0c0305005060064c22175a0006ad04103b42d24581040c006130b4001ad7cd0756c268f9d640005064c4e1a50226260b476741b76746cb40e1c0a99ea2600a84b5d340f0c0f08360dd02a5be241740286820733bacee8381e181e174362c6817438d040e677d9df0703c303c23a6c040c541418180e050cf5001407860784021c1b438d805064c0b402d16b5b34195ae9a3665ee50052e002973dca000028326 (by decide +kernel)) (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p25 : Invalid 10 3 0x1020000020100000045000000830000000000000000000000000000008000000240000001c0 8 8 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 32 10 (by decide) p24 (heap 35 10 (by decide) p23 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p26 : Invalid 12 5 0x41000000908000001010000060100000045000000830000000000000800000004000000008000000040000003c0 11 8 :=
  (@Direct.sound 32 _ _ _ 11 _ 0x10e80a8019b8029bad041033a1301040c265000c2161040c260208184c64ce00184c0000b41e06940503369968175a6801e0a02ab459c0ce940395030dd000a0c0c7402d000a0a16805a0309da1b044d8d02081ba041032d0c185f00206082066c270d1b4e6e6eb414496065e34136e2e2e0513581878dcb4481a2f1e122f1e0b45a2f1e522f1e03a016db68a9dfda0a240cae1a1dfda0a240c2e5509074d1d3405b6803b4261981040c006082066c00b40b400b4061681d02d0000613001dd0741dd0741dd1d07747401875b3a0b42819b6c1c4d4168743501b02db6d0b428181b06c05b68033ad9d05a140ddb60e27a0b43a1e80d816db685a140c0d83602db401937b00676ceb60f607a0ce3a7a02d365a3d07474f401d0d968740e9bb6db5ec00f606e0a9b81b82a6e000605a032db4018016805a26041032489901e0e0c2261040c0703021e0a060381810482829682f97082066c00e2d0e03ba05b6da161a1a0b6d006035ad6bead16b5b435ca0556a72c0c2d09daaea2d57502081aa2f08bc203c1ed041033a1209b50d12041032df6a260208184c017cb84103038b4380ee816db685868682db4019306bae83635f7474dda15ad2baad1695b415ea0556872c0c0b40eb6340f20b43a00d816db683b0ec05b68031201218b7490df077a0e83bd1f0dd0a0700030b40d816db6805b68030eb6b40e2e82d0e8e80d816db680ec3b016da00c98000302d03a05a0000cc800030366cd85a0740b4000018030c8e0d90b400028005320e0d90b400018003325a0030000600030018d84d07c6c66909f640005060035af9a0ead84d1f3ac8000a0cc8000c00e16807000061681d02d0000600f11680051e22d0006361341f1b19a427d900014180070b40d85a5a016800300613b6db4b8b4b82ee816db695868682db4018bfc0eb66868e817f84dd0f82d17f874743e03605b6dabfc054b205fe13546c2ff09aa3602db40185c5a5c17740b6db4ac343416da00c0eb668697f8a404dd2ff07c1687474bfc1f01b02db6d054bfc52026a97f86c1354bfc3602db401807001782d02f01b00b6db40360d802db40187001782d02f01b00b6db40360d802db4018028c015f4bae9d06c14600afa5d74e836baf9d1b5d7ce8d80302764eb20ec04e3a7a02d325a1d1d3d006c325a1b03666db6d07600a9b802a6e000605a032db40184ec9d6415809c74f405a64b43a3a7a00d864b43606ccdb6da0ac015370054dc000c0b4065b680326 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p27 : Invalid 12 4 0x4080000090800000101000006010000004500000083000000000000000000000c000000008000000040000003c0 11 0 :=
  (@Direct.sound 24 _ _ _ 11 _ 0x8aa0650ba5b0b41540ca574b616828b0308b8410314e9e4f4240611608180c00c18384180603005060e1060280be3c200a3c2081da07a3437c0f46c27be03c21e10eb449b002dd2d2e0bba05b6dacfc2b2d2d05b68030985cffe6d8012d80015d683c0cd0575a6801e0a06ab4d9c0c360005ad0b0ad1685b405aa0556872c0c36292bd45a26000d69b1495ea2d130180b4d8604103081841c2081861438184182060a0870c00c30a0870c01435a07a3437c0f46c27be03c21e10eb449b02416e969705dd02db6d67e15969682db401800d75a0f033435d69a0078283aad767032d09a575506d2bea8e9bb40b5a1715a2d0b680b940aad4e58181681d6d681c41687401b02db6d0360d80b6d0061c0b86f9e18774b86f9e187743742818028300c14014180185a06c0b6db402db4019300d000ce86c48aeb40360915d6806c0d5a08207685a48b02081800cd8000302605a0740b40000180302d000a05a000d6be683ab61347ceb20002830039302dd2d0e03ba05b6daafc0b0d0d05b68031480eb669697f82f89ba5fe05a2f8e8e97f806c0b6db548154bfc09aa5fe3b04d52ff1d80b6d0060075b1a07c0348fc05a0741f803605b6da02f0178360bc1b016da00c4e061a502260b476741b76746cb40e270d281131305a3b3a0dbb3a365a070e054cf513005425ae9a078607841b06e8152df120ba0143410399dd67741c0f0c0f0ba1b16340ba1c6820733becef8381e181e11d3602060a0a0c0c0702867a800a03c303c2010e0da1c6c028300eba68c875d3466d1d84c6400eb6685300643ad9a14c0192d2d126c0c86c32005a0640b6db402db4018926 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p28 : Invalid 11 4 0x108000001010000060100000045000000830000000000000000000004000000008000000040000003c0 10 6 :=
  (@query _ _ _ 10 _ 0 (by decide) (heap 4 9 (by decide) (@Direct.sound 25 _ _ _ 9 _ 0x85a06c0b6db402db401805a06c0b6db402db401da01681b02db6d00b6d007685a5a015ad2baad1695b415aa0556872c0c2d03ad8d0be01a47e02d03a0fc01b02db6d05780bc3b05e1d80b6d00606070a06182d0e000f05a01e036016db680ec3b005b680302d00c800c325b6da00030b6d0065a5a06070a06182d0e000f05a01e036016db680ec3b005b680300ad6959568b4ada0ad502ab4396061681d6c685f00d23f01681d07e00d816db682bc05e1d82f0ec05b680302d00c800c325b6da00030b6d00605a0168b02d00b45ad6cd0656ba68d997b94014b800a5cf7280000a0c02d2f680192e000c00600c2e5b6da0000c00600c2db415f9680c2d0018b06 (by decide +kernel)) (heap 35 11 (by decide) p27 (heap 36 11 (by decide) p26 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p29 : Invalid 11 3 0x102000001010000060100000045000000830000000000000000000000000000008000000440000003c0 10 0 :=
  (@Direct.sound 29 _ _ _ 10 _ 0x450e0c9c34a044c4c6c2d2eaedb56b5ba2ba56b5ba245a5c51780b4b89c34a044c4c169702d2e29c2e85c4e1117111702e0a4e77f6b3055709cefed660ae263d4008e7a3a8e7a3a9c8e7ae81d2d0281866425ac82b24731986d309c3c41400632e4dd5b939993866ebbdd2d0f291c2a00a1b051d373aad760a074dceab5d8286c14074f5b1eb61d006cb40a5c2c00211bfda050640846ff681400006b0afc3a00dbb1d002bf1ac03580000383c061c0d61e2d0b1657e0711273ae60a0d703586b1f02d0284807445d6c1d98b8b82d0295d36e98bed8d87ad911b03b3171705a0528dbac8e81b36070000065a064b43632074dceab5d8281d373aad760a1b19003a7ac8f590e80325a0512130b4000180032d04c180b4b40000613ac1b2758d8168700b4382939dfdacc155c273bfb5982b890f500039e8e839e8e87039eba074b40a06119096a20ac81c8641b48270e1050010cb93756e0e460e11baaf74b438a070a80286c1474dceab5d8281d373aad760a1b0501d3d6c7ad87401b2d0286b6a8326baa8d99118063a8011ca8dabf1380d968140c8000192d02871b194464002ed8da236192e00000002bf32afc0e0030b402d0e1c9aa0066e00a6eb404103281842c208182081800c181800a0c0c5a226c681040dd0208196860c2f801030cc082060030410301dd0741dd0741dd1d07747401da26041032489901e0e0c2261040c0703021e2a06038181148a8296808206a8bc22f080f07b41a2408206581040c05f2e1040cb490c5ba486f83bd0741de8f86e8503800185a0030000600030018d84d07c6c66909f640005060035af9a0ead84d1f3ac8000a0cb414600afa5d74e8360a30057d2eba741b5d7ce8daebe746c01828b0308b8410314e9e4f4240611608180c00c18384180603005060e1060280be3c200a3c2081da0604103081841c2081861438184182060a0870c00c30a0870c01435a07a3437c0f46c27be03c21e10eb4496970df3c30ee970df3c30ee86e85030050601828028300300d5a08207685a48b02081800c5af9a0ead84d1f3ac8000a0c0e054cf513005425ae9a078607841b06e8152df120ba0143410399dd67741c0f0c0f0ba1b16340ba1c6820733becef8381e181e11d3602062a0a0c0c0702867a800a03c303c2010e0da1c6c028316b66832b5d346ccbdca00a5c0052e7b94000050607ad075e0053368e62802a16400299034d74a12e8a25d161d0ac6000286402816002816882f00a17a578b09be36337921b190742b18002c0050c828028380280050273140050000a0142e1600281688002de17a578b09be36377921b1b0742b18002c0050325c500507005000a04e62800a0006b43056464669a4d4143d0005000a0580742b18000a001400a005c0c85c000b9681c28326 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p30 : Invalid 10 3 0x1010000020100000045000000830000000000000000000000000000008000000040000003c0 8 8 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 33 10 (by decide) p29 (heap 34 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x450e0c9c0c34a044c6c2d2e2edb56a5ba0ba56a5ba245a5c51780b4b89c0c34a044c169702d2e29c2e85c4e1117111702e0a4e77f6b30357009cefed6606e263d408e7a3a8e7a3a9c8e7ae81d2d0181866425ac81b2011cc661b4c270f1030632e4dd5b939993866ebbba5a1e52385400c360a3a6e755aec0c0e9b9d56bb030d8280e9eb63d6c3a00d9680cb858004237fb40600c8108dfed018000d615f87401b1d8e8057e35806b0000070780c381ac3c5a162cafc0e120449ceb981835c0d61ac7c0b4060e88bad83b3171705a032ba6dd317db1b0f5b223606cecc5c5c1680ca36eb23a06c0e000014b40c9686c640e9b9d56bb0303a6e755aec0c36320074f591eb21d0064b40624261680005000a5a09800d6968000142758364eb1b02d0e0168705273bfb5981ab804e77f6b3037121ea0073d1d073d1d0e073d740e9680c0c23212d440d9000e4320da413870818219726eadc1c8c1c23755dd2d0e281c2a0061b051d373aad7606074dceab5d8186c14074f5b1eb61d006cb4061adaa0c9aeaa3664460063a80472a36afc4e0365a03032000064b4061c6c65119000bb63688d864b80000000afccabf0380142d00b438726 (by decide +kernel)) (heap 35 10 (by decide) p28 (endRules (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p31 : Invalid 11 5 0x210000005100000020900000045000000830000000000000600000001000000008000000040000001c0 10 6 :=
  (@Direct.sound 28 _ _ _ 10 _ 0x20007200c2a06000050005c0c00a8280000c3a0000c3d0484c189e5140c980eb66c6857e032bf036742bf0367c5a2bff4081033d00057e73cf264681f200c00006015050057e2bf6c150315fb60a8285a2bf0c1bd060067400060030067a09000b40b400b4061681b02d00000600ed0015dc9d030c819a15c19b819a00c82835148aec0c1c0ee83ba16827fe53f8b00b1a345a000d3f800c01875b36342bf0195f81b3a15f81b3e2d15ffa040819e8002bf39e7932340f90060000300a82802bf15fb60a818afdb054142d15f860de830033a000300180303ed83d2d660c98138189d503261384ee89dd0b413ff29fd2c0963468b40040d3f800c0184e342f06d78361687a00cf415dcf26818150150d86c16818306019e803001803000060afcdabf462d45034615f823803c5a0783605a06c1b0000c49681b02d00000600c1636f41b322c065e80320820619b40f4019e9e81cf27790181e80c00060b00b0020819680033d006000c0185a0740b400001803000185a06c0b400001803015f9b57e8c5a8a068c2bf0470078b40f06c0b40d8360001896d69bb40571d36016da5a005b6800c02d03a05a00000c01816800502d0006b5f341d5b09a3e75900014185a5a000c03816806400619b6d2d0000196da000c00600c0ecb8190b876000b121c97032170e40016244c644c640ba98da98d85cb4ca39680f1681e0d816aa8360d8000617b41d9d80605c11cb4078b40f06c0b5541b06c000303b3b017c9c80b12 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p32 : Invalid 10 5 0x1100000020900000045000000830000000000000200000001000000008000000040000001c0 9 15 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 5 1 (by decide) (@Direct.sound 23 _ _ _ 1 _ 0x2da32da325b6972a64c96972ada2eda2e5b685cb968540f4019e9e9cf203394fe7273c8141801e9e87a17939e4e4061402d2d00b4061680c2d2d002d0185a0302d00185a00300018030018032d00067a00c00609fd3f9503939e40a00c2a001e9e80502a027f13f81c1854003d3d00a05404fe27f038332642a172e0540001800030a (by decide +kernel)) (heap 33 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x20000c000361b0d83c35c7400000700057e00c0001802bf006000030c816800700f4b805fd0f40f4f40287a7a1e8506abe6511939392eabe6d11b3933c97e7900cd91a000a7273c827f2e9fc13f8056cd8054005c000e448502e1700015f80d3f8050a1902e64b8642e00000506 (by decide +kernel)) (heap 34 10 (by decide) (@Direct.sound 21 _ _ _ 10 _ 0x10000a0001b0d86c1e19c7400000700057e0140002802bf00a000050c816800700f4b805fd0f40f4f40187a7a1e830aabe651193b3b2eabe6d11b3b33d97efb008d91a00067677d827f2e9fc13f8036cd8054005c000ec4832e01700015f80d3f80306 (by decide +kernel)) (heap 36 10 (by decide) p31 (heap 37 10 (by decide) (@Direct.sound 26 _ _ _ 10 _ 0x20381dd07742d04ffca7f160163468b4001a7f0018033d5b2d1bf56cb46cf56cb41bf56cb41b000607a2c7ba3dd363d69eba3c6c783a3c6db5b6b403dd367a00cf405dcf2681800361b001680ed00067a00c00600c2d03a05a00000c01805a05a005a032d2d03605a00000c018230647945034600b4e8b4e80116840c0e2d0e03ba05a161a1a000601c07740ee85a09ff94fe1600b1a345a002069fc00600c4700f06c78361687a00cf4f41773c9a061980d86c168000cf401800c0181c5a1c07740b42c3434000c01040c0b40d85b696816da0033b33d99efb0001f272679e4000a02ff17f81b5fe06c2d0f4019e82ff39e4d0305febfc5fe0bfc0b40019e8035fe00c3fb60ef4f43d061e80c00605a0640b6db402db4018702d0b40b40d85b696816da0030b40e816800003006000c2d0361696805a000c019696da05a0642db4b40b6d0018b3d2fe97f7d0067a1cf2030f4f407c80303d3d0060030f7df4f4f40183ecbf65fbecec001827f3b0181d803120f9392fcf2720720304fe72050393901890a (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p33 : Invalid 11 5 0x210000005080000020900000045000000830000000000000400000003000000008000000040000001c0 10 0 :=
  (@Direct.sound 27 _ _ _ 10 _ 0x960b940cb01c8b0305033a0f8fbf68cfd74cfd7de94bc14065ca0674028281f1f7ed19fae99f9fdd39781ae048b2818320f8fbf68cfd74cfd7de94bc14000e4ff200c77c4702818320f8fbf68cfd74cfcfee9cbc0c0017030077c470282874e800033d763a37ebb1d1b3d763a0dfaec741bf4000600907739c747383ae7074121e2e361706cb836002400d801968210032d002d0185a06c0b40001da02c9ff916062ed946d913f8142062ed946d913f9b359164fe150482ac0cc89fc3a0e45818bb451b6c3aebd0142062ed02f5054120ab030d991d9e93f875b7a05b916062ed14150482ac0cd864767a4fe1d6de80a103176817a82a09055819b0ca7f4fe0b722c0c5db2802840c5da05ea0a8241560600b722c0c5da2802840c5da05ea0a82415606007200c0a060030b818014145cb97757000313f85c4e36138364e0d8240483830f2818e016e50f2140c5b4a1e48efb0681c14172818b681650f0c73c8340e0658005070b0ee8eea7f048275a9c2e60a02e0170281a51c8030503058163cee8fbb68076441d169b37f00601413ad4e173030170281850bc2e060b80505058f3ba0b747ddb40392203ab4f86fe05006b977572b00033d3b1d1bf4ec746cf4ec741bf4ec741b000607a242c18b845032c09afad1b4d7d68d89aead06d35d5a0d8091d1b6c6df0dc50336362b747417157ed02a2a2c14dab747417157ed02a2a2c0cd997475b1b7c37140cd8e991d1f64fb6c86436e86e2819b741d75e8c8add1d05c55fb40a8a8b050db61b8a066db075b7a0cab747417157ed02a2a2c0c36d86e2819b6c1d6de832000c02d2d03205b6800031205a00030b40d816800030b41cc5ae50373039c34078b40f0740b4540d0d00030b40d85b696816da00300b40e8168000302d000a05a000d6be683ab61347ceb20002830b40e5a5b68168190b6d2d02db40061c2d3206c33685a05a0640b4000187000b8190b8007667b33df6000c00b9d809ecbf6761d9df6030a1c00b8190b800190c9cf201900001801739013c97e4e43939e40a0c385c0b8642e05c01391c6c4706d1c1b048027238d88e0da3836090000a0030e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p34 : Invalid 10 4 0x1080000020900000045000000830000000000000000000003000000008000000040000001c0 9 7 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 4 4 (by decide) (@Direct.sound 24 _ _ _ 4 _ 0x5b2b7ce9756e8640a061756e8640a06170000120168016805a005a032d0b968000c2d03205a0000cb40c85b696816da0032d03855b2b7ce9956e8640a061956e8640a061900b42a150a81681902d00006540004970c81746b46aac80005a016801680cb42e5a0ec5aca06ec0ee1a03c5a0783605a2a0d836000185a0642db4b40b6d0018540b446b46aab80005a016801680cb4b805a06c0b40001816800502d000606c0e86c0002830b40e1500171c9d03048180b81718180090503a0000c000001801681b02d000061681902d00000600c00039006003000001800050360000c012000024002d00b400b4065a5a0640b4000189fcba7f2e026d2db40b40b85b696816da0030e1df657bec3bec04f3c95e790e790120172a170a815000000a0030e (by decide +kernel)) (heap 36 10 (by decide) p33 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p35 : Invalid 10 4 0x1040000020900000045000000830000000000000000000001000000028000000040000001c0 9 3 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 3 3 (by decide) (@Direct.sound 26 _ _ _ 3 _ 0x732e0ec21bdcf28819b855c00a00645f11259832e00a8dcda1b81970b05cb05c25b291b036da2f10a4e2361d80108cf30c180dd45d0b6100c05419830b801403c48d5006fa2f8561088ee24b30602356122cc0df45f0ac2111dc49660c3348bc5984e3a6e0ba6cc3705c3b002119e608d5018301ba8ba1584030150660c2e1600c8be224b3060d0733f0781801917c449660c0641ccfc1e060027f00a56077a7a1e83000a75b1a03275b1a032747593b0b21d7468320640cc18540f1235401be8be1584223b892cc1808d584880df45f0ac2111dc49660f30cd22f166138e9b8329b30dc190ec008467982354060c06ea2e856100c054198302e5400ec03761203b43766fb436fb3bec067677d80c0b00645f1125983068399f83c0c00c8be224b3060320e67e0f030013f8052b03bd3d0f4180e10943b9e4460607a00c180c740cc180701c00c84e1c000313f9b4fe014eed83bd3d0f418005046a80ec0084679860c06ea2e85b080602a0cc181d6c680c9d6c680c9d1d64ec2c875d1a0c81903306765fb3b0ecefb01850028005400a972a00000b0a (by decide +kernel)) (heap 4 3 (by decide) (@Direct.sound 23 _ _ _ 3 _ 0x100032191583201bb4000a172e174c005c2a0005c2e2b05c03768001436331b0cb3005ca801702d036331b0bb30170a801d9df60303b3bec0601d9df603002d003b3bec06066d000287677d80cf4b97f403f677d80c0002e0642e01d9df6030e002c13f89fc0289fcaa7f13f8052e9fcaa7f004fe27f00a27fecefb01807002e0540e40609fc006000706 (by decide +kernel)) (heap 33 10 (by decide) (@Direct.sound 25 _ _ _ 10 _ 0x2000c002800513f8050440005000a000515f86d5f8afc57e2bf057e005057e0c030657e02bf06121593130513f9d4fe005000a2959313052f34005000a001400280640d86400ec0a0c000a001685a49a200061d485c48006000c006019036190000a0c33649ca472a4a8284ca4a829164e7975193928ae52e8a25d36e4cb1c1d6383ace638e8053914a4a8293b9149505022639e4028c706d8e3601790bf229495052772292a0a044c73c80500c0143060b44c4c014e7900a31c1b638d8053900a06b20ec81735b076c325c0e7900a072005120c02e01700000000180000027f03830a (by decide +kernel)) (heap 34 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x1140a60f8f9bf80303e3e6fe00d44017804fe27f03808caef80b620c6e1b8f8031061b0d01f8366c3407e0d9b0d06cd8683607c00afc181930f15b9e42b030c0e0c2312be0595f830b44a0ac3e0a4e1c0522a0627f0ea7f004fe0701a702f01f00620c4706d1c6c000e0001c00dc1685a48405e02dd4f1f27be76d0187cf86c3a740dda030d8193a1b3369701682f80d819b4061c3592764002e0b8d00620c2e6b64ed8190c8642e05c171a00c41990d8192e0561e015f8003c027f13f81c000360620c0c82bf00e95f801f002bf060000712 (by decide +kernel)) (heap 36 10 (by decide) (@Direct.sound 28 _ _ _ 10 _ 0x146a801eeb5af603b3b67fd80d3260a003013f8753f8027f0380f75ad7b01d9db3fec0699305004fe753f8014150610004ddb4000a0001bb40000a0653fa7f3209fc4fe070027761b27761b2e27766fb3bec060143b00280141a00078e7900189fd3f9d03b1ddf630300a009fc4fe0704e650cc0c1a804fe01436b4d803b12efb140c0281646a80360006c00286c236a0d805c5c000cd990c91b5064236a3a1d0c8640b8b8001846d46c3606404800064002d1201e9700bfa1e81e9e8030f4f43d0614c710002e9fc0e40c8000f902e001c830a09930981209930981200005ed04fe09fc00005bb006bb3becec06035d9df6760305bb003a7664e9d99ecefb018017015f830a (by decide +kernel)) (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p36 : Invalid 10 4 0x1020000020900000045000000830000000000000000000001000000008000000240000001c0 9 1 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 2 1 (by decide) (@Direct.sound 23 _ _ _ 1 _ 0x10000a6e2f00a172fbcbc02970346c0d8a3605f785e0142e00140bc02817978050bd2bc2e5cbc0b817de0178050b81780502f00a17de00014bc028542f00a017805bc2f4af0c992f03205f7805e0140b9504fe0513fa7f00c193f89fcea7f0289fd3f8144fe05014a4a828b8525414489800a73c81802860dc8da262600a0053963836c71b00a00500bc028178050bef0042002fbcbc0280005002fbc2f00a05e0144fe5d3f89fc04fe070a6b24ec9c9c9735b276ce4cf25f9e4000a7273c80051200140c710002a9fc0ec0013f81c00e0027f03870a (by decide +kernel)) (heap 3 3 (by decide) (@Direct.sound 26 _ _ _ 3 _ 0x399707610de3b019b855c00600032e00a83a065c2c172c17096ca46c0db68bc429388d876004233cc00617001807891aa000602356122cc00619a45e2cc271d3705d3661b82e1d80108cf3046a800185c2c000c1a0f818000c0641f030013f8033d0180030018540f12354000c046ac244003cc3348bc5984e3a6e0ca6cc370643b002119e608d5000302e5400e4037212039019c80c0b00030683e06000301907c0c004fe00cf4060384250e3b0181e8000601c070000c4fe6d3f8033d018003046a80ec0084679800c0006725f9390e4e7902830018005400a972a00000b06 (by decide +kernel)) (heap 4 3 (by decide) (@Direct.sound 23 _ _ _ 3 _ 0x800190c8ac1900dda00030b970ba6002e150002e171582e01bb400061b198d8659802e5400b81681b198d85d980b85400e40601c80c039018016801c80c0cda00030e4067a5cbfa01f939e40a000170321700e4e790287001609fc4fe00c4fe553f89fc01974fe553f8027f13f80313ff20300e005c0a809fc0609fc00a00070a (by decide +kernel)) (heap 33 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x8a05f07c7cdfc0281f1f37f00a2200bc027f13f81c04612be02d7851b86e3e00bc286c3407e0d9b0d01f8366c341b361a0d81f002bf0a064c3c56efb0ac143038308c4af81657e142d1282b0f8293870148a8289fc3a9fc013f81c069c0bc07c0178519c1b671b000380007003705a16b2901780b753c7c9ef9db40a1f3e1b0e9d037681436064e86ccda5c05a0be036066d02870d649d9000b82e3a00bc285cd6c9db032190c85c0b82e3a00bc2990d8192e0561e015f8003c027f13f81c0003605e140c82bf00e95f801f002bf0a0000712 (by decide +kernel)) (heap 34 10 (by decide) (@Direct.sound 25 _ _ _ 10 _ 0x113f81818003000627f0060880006000c0006000c0306001848566c0c0c4fe753f800c0018a566c0c0cc4d000c0018003000672727206790e40028300018005a16926880b74d8061d485c48006000c006019036190000a0c33649dda90a4a8180ca4a818164efb75193b28aed2e8a25d36eccb1c1d6383ace638e8033b14a4a8193bb14950302063bec018c706d8e3600fb0bf629495032776292a06040c77d80300c00c3060b40c0c00cefb00631c1b638d8033b00606b20ec81735b076c325c0efb006076003121402e01700000000280000027f038506 (by decide +kernel)) (heap 36 10 (by decide) (@Direct.sound 28 _ _ _ 10 _ 0x146a801eeb5af60393967fc815b06069fc0c0c01eeb5af60393967fc815b0606009fcea7f001827f0ea7f004fe07054184000776d000180006ed000018194fe9fcc827f13f81c009dc86c9dc86cb89dc9be4e7902803001872003068001e3b3bec15d8338189fd3f9d0391dcf230500603219140c19a060d4027f0061b5a6c01c8973c8a0a00c013f89fc0e0591aa00d8001b00061b08da83600f2c8a412d846066cc8648da83211b51d0e86401e5914825b08c0c236a361b0326404800064002d1201e9700bfa1e81e9e8050f4f43d0a0cbef0002e9fc0ec0c80017b02e001d850609930981209930981200005ed04fe09fc00005b9006b939e4e40a035c9cf2720505b9003a7264e9c99e4e79028017015f8506 (by decide +kernel)) (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p37 : Invalid 10 4 0x1010000020900000045000000830000000000000000000001000000008000000040000003c0 9 0 :=
  (@query _ _ _ 9 _ 0 (by decide) (heap 4 1 (by decide) (@Direct.sound 26 _ _ _ 1 _ 0x5bbaddd0b85a17012d6a5cad16a5b425ca12828169702d2e0030ab76dbb605a25ad4b95a2d4b684b94250500bda05a5cb4b85404b5a972b45a96d097284a0a017b40b85c2a0003b40b4c9685c3205cadb6db685a00050001800032db6d0002d05568bd40c00b401556ab940c2d00b406005a05a0000c57e0301ad6b5ead16b5b435ca1281816800304b5a972b45a96d097284a0a05a001400b4062bf018005a00302d00181d03e1d0000a0c00605a032db49d73ab804e02d2e5a1d00642e5a190325edb6d0000057e0300065b680702d00a968056db6d00002816da00500605a540b854b95b40b400b458302d2a05c2a5cada05a005a2c0a8170a800152d028706 (by decide +kernel)) (heap 33 10 (by decide) (@Direct.sound 24 _ _ _ 10 _ 0x258004237fb40a0c8108dfed02800009615f87401b763a0057e25804b0000090703c0612c3c5a162cafc12224e65cc1412e04b0963e05a050900e88bad83b3171705a052ba6dd317db1b0f5b223607662e2e0b40a51b7591d0366c1200000cb40c9686c640e9b9d56bb0503a6e755aec1436320074f591eb21d0064b40a1c6c65119000bb63688d864b80000000afccabf04800c2d00b44890f5a0ebc00a66d1cc500542c800532069ae9425d144ba2c3a158c00050c80502c00502d105e0142f4af16137c6c66f2436320e85630005800a190500507005000a04e62800a000140285c2c00502d10005bc2f4af16137c6c6ef2436360e85630005800a064b8a00a0e00a001409cc50014000d6860ac8c8cd24928287a000a00140b00e856300014002801400b8190b800172d038506 (by decide +kernel)) (heap 34 10 (by decide) (@Direct.sound 22 _ _ _ 10 _ 0x4b000846ff680c0190211bfda0300012c2bf0e80363b1d00afc4b00960000120e0780c25878b42c595f82424089399730304b812c258f81680c1d1175b07662e2e0b406574dba62fb6361eb6446c0d9d98b8b82d01946dd64740d82400002968192d0d8c81d373aad7606074dceab5d8186c6400e9eb23d643a00c9680c38d8ca23200176c6d11b0c97000000015f9957e0900285a0168912 (by decide +kernel)) (heap 36 10 (by decide) (@Direct.sound 28 _ _ _ 10 _ 0x21681d6ce82d2a066db0713505a1d0d406c0b6db42d2a060ec3b016da00ed000180242d0125b6da0025d683c0cd0975a6801e0a0aab559c0cb4b40001800900eba68c875d3466d1d84c6400eb6685300643ad9a14c0192d2d16000168540c00b400a8285a01680c00b40b400b4061681d02d000061d6ce82d2a06edb0713d05a1d0f406c0b6db42d2a060ec3b016da00c04b5a9795a2d4b684b942aad4f58185a075b5a07174168747406c0b6db40360d80b6d0060000c2d03a05a0000c01e22d000a3c45a000c6c2683e3633484fb200028300385a06c2d2d00b40018032db42764eb20ac04e3a7a02d325a1d1d3d006c325a1b03666db6d05600a9b802a6e000605a032db4019b0321b0c801681902db6d00b6d0061c02d2f680192e000c00600c2e5b6da0000c00600c2db415f9680c2d0018706 (by decide +kernel)) (endRules (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p38 : Invalid 9 5 0x1900000045000000830000000000000100000001000000008000000040000001c0 1 0 :=
  (@Direct.sound 29 _ _ _ 1 _ 0x9b361500001fa54ed5bb16bb05c0c16bb05c0c3b56ec0eca85403d2a0b68989034584a0a034584a0a02da262401d814a816da540b45da1315b4be32168b33f004c0c4a0a54168b33f004c0c4a0a5415b4be3200a950ec01f6052a05b6952db4a84c0016d1312068b09414068b0941405b44c4800af6052a16952d2a13002d176da05b6972db42a5a5cb42a4c0f4f40067bd80c00e4067bd97ecec00185000601efa7a1e8500e7939e4f42872adc8b5cf200c16b9e401872adc8073c97e4e400283e4018000c00000f41800c3d3d0f4280140b42d000b4b4167a7befa1e80030a1c9cf27bc82f90062c3a000004fe00c0001809fc0180000c2d000e01e9500afa1e81e9e8050f4f43d0a0cb9c9c9532725f92bcf2014e4e790e4e79e402f257939000a0c28150a80009fc060050a1d0000027f0060000c04fe00c0000616800900f4a8057d0f40f4f40287a7a1e85065ce4e4a99392fc95e7900a7273c87273cf201792bc9c800506140a8540004fe030028503a2d450302d4503000d800e80003036003a0000c0e8b5940c0b5940c00000b40b4004fe03000602da2b15034584a06034584a0602da2b15007203000602da26240d16128280d16128280b68989007605000a00005a0302d01801680c002d0189fc0616816da05b6805a00cb41ca00018ecec03120b5d8100c00605a00cb4482d760403072800063b3b00c0060032d0b40617de00057de400f40281e8050654000028300a85ca85c2a000005060150b950b85400000a0c0098132db42d09fbd814f43900a07a7a1e8503d3d0f4280721c0f4f43d0a01c89002d0b400b43d00a005000a0014018000192d02da13002a150980192d02da542e0549f27273c814000b40b9681400e43800005cb40a0001c000a8170a807273c8143815000a004c0ec0a000142830000325a05b42600542a1300325a05b4a85c0a93e4e4e7902800168172d02801c890002a05c2a01c9cf2050e054002800005cb40a0002400981d81400028506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p39 : Invalid 9 4 0x900000045000000830000000000000000000001000000008000000040000001c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 4 1 (by decide) p38 (heap 32 9 (by decide) p37 (heap 33 9 (by decide) p36 (heap 34 9 (by decide) p35 (heap 35 9 (by decide) p34 (heap 36 9 (by decide) p32 (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p40 : Invalid 9 3 0x100000045000000830000000000000000000000000000008000000040000001c0 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 3 8 (by decide) p39 (heap 32 8 (by decide) p30 (heap 33 8 (by decide) p25 (heap 34 8 (by decide) p20 (heap 35 9 (by decide) p15 (endRules (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p41 : Invalid 11 6 0x120000001100000060800000045000000830000040000000200000001010000008000000040000000c8 10 14 :=
  (@Direct.sound 30 _ _ _ 10 _ 0x4000604ca8039006250315fa64dd4c000c265404412060250515fa64dd4c000c261112061b22240c36000c00018001c9206162c163a07a0c000607a003000601c33099984c00189932601800c98afc15f81b57e06c2d057e2bf39e4d03033006660afc15f82bf02d0006afccc01803265b6969900d8f5a0f1b1ee8f74dda0000032604d100b722c0c59a285442236066c268808a40c59a054b0a88446c0cd84c0ac856402d996cc3306066030019984c164164002d00b400b4065a1315b91606acd14005206acd06b58540203606000240048009265a13266c7ad078d8f747ba6ed0000018001bdd76018032605a06ce9d3768000300196932d2d0eb2b401305a1d00640b40260260000769681902db40001930b4b40c85b696da05b6800c98264c98062bf057e06d5f81b0b415f8afce79340c0cc019982bf057e0afc0b4001abf3300600cb81d80532264c980607200c0006192e5c0ec02800cb930bb3330cc1930bb3330cc19713264c0332264c9806643900600033233836ce0db7338d8030b85c4e36138364e0d82404fe09fc0da7f03616827f13f9cf26818198033304fe09fc13f81680034fe6600c018130bb3330cc181980c9836270030eb2b40c41687401902db6d06206200b6d0062bf057e06d5f81b0b415f8afce79340c0cc019982bf057e0afc0b4001abf3300600c0261766661983033019306c4e0060190c85a01cf2030330066667980168003001998030067595a0620b43a00c816db6831031005b6803000dda0001426176666198326176666198300e4df26f90186cb4064d9680c83d4590d968320640f418006ed00006066030cc06000c0f4006000c03877df605cec05876014000e4c39e7902e7202c000e0720326 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p42 : Invalid 10 5 0x1100000020800000045000000830000000000000200000001010000008000000040000000c8 8 22 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 0 9 (by decide) (@Direct.sound 23 _ _ _ 9 _ 0x805a5a0640b6db402db4018000c2d03605a000030061681902d000018032db6d0005c5a020602e2d0004142d00b4065a005a0640b6db402db4018000302d03205a00000300600c76131902eeca6361700485c2a5c2b685a05a000c03da56d0b4002e5a03002d121ed2b685a00172d028016890e (by decide +kernel)) (heap 5 9 (by decide) (@Direct.sound 29 _ _ _ 9 _ 0x400062bf057e06d5f81b0b457e0afce79340c0cc019982bf057e0afc0b457e0033300600c15f82bf036afc0d85a2bf057e73c9a0606600ccc15f82bf057e05a2bf0019980300604f6c5d9998660c0cc0600300b40d81680000c02d02d002d0181681902d000019681902db6d00b6d0060005a06c0b400006000c0b40c9b3666d0000600302e5a0240a87607677d80c00a9d8090e150e40e4060054e404870a805400001854cc2a00000cb8ce0cb38c8030a8000032e33832ce3200c2a0006666198303301800c2d02e05b6da016da00c033330cc180726790186402e6c0b81703d06001980c00181e800c0018070c866540c867997b6d2d03205b6800030a85c00b8666656d001815f4b4b40c816da0000c00cccc3306066030018016816801680cb4b4b40b85b696da05b6800c3b3b05f2720b16542a00009fc067a03065402a0009fc067a050a (by decide +kernel)) (heap 33 9 (by decide) (@Direct.sound 23 _ _ _ 9 _ 0x9601edc8030df206540000600032a3b00032a327aabdb90061be40ca8007c3a6ce81b005884540066030330180000c0018000c2a7a1e87a6cd9e87039007e800c00654390195070994daa3c13bbecec48195039007e800c006540762a9932601950e4981b3349541380039006000ca81d0d81b00125a150019513264c032a1acc00615001950a9503301800ca80000c00e40186c320640048003001950000677d8001c0b8190b801d814181c807203e4bf2721c9cf20507c87205f90e400283009aa0057e0afc1800135400afc15f8300000e401800300018 (by decide +kernel)) (heap 34 10 (by decide) (@Direct.sound 23 _ _ _ 10 _ 0x100f874d9d03600b07b7a0423a09abf015f80afc2930e86c0d80090000a4cb4000981c990366432000c98000155f990320acd07a6cd9e870b85c2e04d500afc057e140009805cbc170b9680132c767676cffb018032eced9ff6030ec0ec02f605071d9377d9d805003b3bed481813bb09bb26efb3b01876014efb00a4c15f82bf0028006c3206400481d8050003932c2d2733f17818324e67e2f030015fabf00a05b32d98660c2b0bb3330cc186cb4064d9680c83d4590d968320640f418382250ee790981858b058e81e8304e13809889c3800062bf36afd5f8053302bb62ecccc330600053b2fd9d87677d80c2800526 (by decide +kernel)) (heap 35 10 (by decide) (@Direct.sound 20 _ _ _ 10 _ 0x21acc0064c0f171b0b8365c1b001219135f5a369afad1b135d5a0da6bab41b0129c8e36238368e0d824276969681b0b6d2db40b6d001930eccf667bec001930321939e4032000032609c8e36238368e0d824264c985c4e36138364e0d82409805b32d98660c0cc06003000b402d002d01968000304d7528ca6ba94644d6d28329ada50640496da5a06c0b6d00006000c2d2d03216da5b6816da003b4b40c816da0000c02e760240b9c80926 (by decide +kernel)) (heap 37 10 (by decide) p41 (endRules (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p43 : Invalid 9 5 0x1800000045000000830000000000000100000001010000008000000040000000c8 8 6 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 0 3 (by decide) (@Direct.sound 26 _ _ _ 3 _ 0x1b4b43acad03105a1d00640b6db418818802db401da56d2769687595a0620b43a00c816db6831031005b68032d27685a000c0b6d2d02e05b6da016da00cb40b402d1605a0168b02a05c2a0001418168132d00604cb6db40b401816da01680c2d0018906 (by decide +kernel)) (heap 5 1 (by decide) (@Direct.sound 21 _ _ _ 1 _ 0x40098168540b42a130a8542601502a5a0542a542a1300e79019c8030330cc00000181e800c0000180003000002d2d0b4b400b40065a0030018030018003000607be930001804c000f7d03830098001efa0706 (by decide +kernel)) (heap 33 9 (by decide) (@Direct.sound 20 _ _ _ 9 _ 0x100018000009013f80300006027f006000030b400e725793903939e40a001c89065402a0009fc067a050a005ca8054b9500000160c002e5402a00000506 (by decide +kernel)) (heap 34 9 (by decide) (@Direct.sound 19 _ _ _ 9 _ 0x80014000004809fc0280005013f8050000285a0073b2bd9d81d9df603000ec4852a1500004fe033d0183002e5402a5ca800000b0a (by decide +kernel)) (heap 35 9 (by decide) (@Direct.sound 21 _ _ _ 9 _ 0x40018005b32d98660c0cc06003000b402d002d01968024b6d2d03605b6800030006169681902db40001da5a0642db4b6d02db40060173b01605ce4058190cca8190cf32f6da5a0640b6d00006150b80170ccccada00302a9fcb4b40c816da0000c00cccc3306066030018016816801680cb4b4b40b85b696da05b6800c3b3b05f2720b16 (by decide +kernel)) (heap 36 9 (by decide) (@Direct.sound 23 _ _ _ 9 _ 0x8001c8030018000500000600014000186c000180046176666198303301800300c8642d00e790181980333000b4001800ccc01803000b40b400b40605a0640b4000065a0640b6db402db401805a06c0b4000065a5a06c0b6d00006000302d03205a00003002d03605a0000302d000a05a000ed3769680030e5a1903805a0170b400bda000032d006000c01801500a801d9df60300121c02a01500390180090e0000c2a05402a19854001970019c1967190061500065c00670659c6401854000cccc33060660300185a05c0b6db402db401806666198300e4cf2030c805cd81702e07a0c003301800303d001800300e (by decide +kernel)) (heap 37 9 (by decide) (@Direct.sound 25 _ _ _ 9 _ 0x8000c57e0afc0dabf036168afc15f9cf268181980333057e0afc15f8168afc0066600c0182bf057e06d5f81b0b457e0afce79340c0cc019982bf057e0afc0b457e0033300600c09ed8bb3330cc181980c00601681b02d00001805a05a005a0302d03205a000032d03205b6da016da00c000b40d81680000c001816819366ccda0000c00605cb4058150ec0ecefb0180153b0161c2a1c81c80c00a9c80b0e (by decide +kernel)) (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p44 : Invalid 9 4 0xc00000045000000830000000000000000000001010000018000000040000000c8 8 2 :=
  (@Direct.sound 30 _ _ _ 8 _ 0xb3540058b3dac6dd0002800c0f4dfbe8050f4dfbe81c02c59ed636e8001403d00f40a0173df4b9efa070000a1d801400a0d0003c73c800c3df4d800140f7d00a07be81c1399433030003d02801d36000140c866d41900b8b8001992e17336a0b866d46c36170b9702e2e000619b5190c8170480005a01c31c4000afa07205c0007c815000e4185000dda00014003768000500000a87a1e80005404fe0c38585a4e67e2f030649ccfc5e06007be80502d996cc33063585d9998660c365a0326cb40641ea2c86cb419032027f060e08943b9e42606162c163a027f0609c27013113870000cf4dfbe8053306bb62ecccc330600053b2fd9d87677d80c28005000b9500a972a000002c285c5805f07c7ccfc018323e3e67e00c00bc1efa0701c0e05740c418d60f02d00620c361a03f064d8680fc19361a0c9b0d0640f8013f830787024a1e16e79058180606381c0e1c0e0ae809fc181705c03e05849c3800067a6fdf40e034e03c03c01883000e001c005c16806b400f005a8d8f0f03dd37680c3a74321b36066d019697b4b400b9680c38005402a5ca8000540121c0006001400287a05000028005000289fc329fc4fe27f13f827f002827f060109fc04fe0c02c58b014f403d0280050b162c052f34005000a0014002800017003b0283000280016806b40c000c00600005c000283088247248a0a73c85ce4a393628d9c970706c1c1b0e071b00a727273c80501c19071900bc85793939e4028044120e7900a038320e32014e402801502e150000e14180152e5402a0000070a00152d002e5a03098152605400b9680c27e87be8053b3bec0607677d80c3b3bec067be80502d120132a4c0ecefb0187be8051654098575098007677d80c0002890e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p45 : Invalid 9 4 0xa00000045000000830000000000000000000001010000008000000140000000c8 8 0 :=
  (@Direct.sound 31 _ _ _ 8 _ 0xb3540058b3dac6dd000187a0303d37efa00c02c59ed636e8000c03d00f4061e9bf7d03805cf7d2e7be81c0001800c39001834000f01d9d9d9d80c3df4d8000c0f7d00603219285866818001e80c00e9b0000607be81c0c866d419000785ba0000cc970b99b505c336a361b0b85c00785ba0000c336a321902e5c12000168070ccec002be801e80fb00ec061c0037680003000dda0000c00002a1e87a0027f001870b0b41be40c1906f903003df4018066030330189fc0060e089438ec48189fc00609c27000033d37efa00ccc033018000ce4bf2721c9cf20506000c002e5402a5ca800000b0601e80c00180030f4060000300060003000601000300b162c033d00f406000c2c58b00cc4d000c0018003000672727205f90e400283000180016806b40c02c6c5b600c006017032170000a0c423b24122819df6173b28ecd8a36765c1c1b0706c381c6c019d9d9df600c070641c6401f615ececefb0060210483bec0180e0c838c8033b00600540b8540003830a0054b9500a800001c185c5805f07c7ccfc028323e3e67e01400bc1efa0701c0e05740bc28d60f02d005e14361a03f064d8680fc19361a0c9b0d0640f8013f850787024a1e16efb05828060a381c0e1c0e0ae809fc281705c03e05849c38000a7a6fdf40e034e03c03c01785000e001c005c16806b400f005a8d8f0f03dd3768143a74321b36066d029697b4b400b9681438005402a5ca8000540121c002a5a005cb40a1302a4c0a80172d0284fd0f7d00672030390187273c814f7d00605a2402654981c9cf2050f7d0062ca8130aea13000e4060000c487cc0006543333006542b68064320640c81999998030a80030330060666600c33330a953302a0666606600c2a06600c0cc01866168000333006016800c0065a044111685a000c670659c6401800c261980300cc01e6199985cb9981703333033006054987a033df43d3d37e80cf7d019e80c03300606600c330b4000333300605a0000c00cccccc018198033d2be9e87a0506000c0a8170a800050605f780013f40e400f40a0140002830e (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p46 : Invalid 9 4 0x800000045000000830000000000000000000001010000008000000040000000c8 8 0 :=
  (@query _ _ _ 8 _ 0 (by decide) (heap 1 8 (by decide) p45 (heap 2 8 (by decide) p44 (heap 4 8 (by decide) p43 (heap 33 8 (by decide) (@Direct.sound 25 _ _ _ 8 _ 0x9601edc8030df2064c000060003263b000326327a9bdb90061be40c98007c3a6ce81b005884540066030330180000c0018000c267a1e87a6cd9e87039007e800c0064c390193070994da63c13bbecec48193039007e800c0064c076269932601930e4981b33494c1380039006000c981d0d81b00125a130019313264c03261acc0061300193099303301800c980000c00e40186c320640048003001930000677d8001c0b8190b801d8141930e403901f25f9390e4e790283e43902fc8720014193026a8013f827f060004d50027f04fe0c000039006000c00064c2c0060f4a060c8307a50300000ca7f00183805878b44fe003005340c05c000030000000600000cb42d00e1680700000065a56d0b4002e5a05002d121ed2208822240cb6d2d28b4d8a365a5c01805ed2e33836ce0db7338d8032d2d2db4001800c670659c6401da15b4b4b6d00060030088220b6d0b400633832ce3200cb401801502e150000a0c38 (by decide +kernel)) (heap 34 8 (by decide) (@Direct.sound 28 _ _ _ 8 _ 0x4b00f6eced9ff6034e67e2f0326000050001931d800193193d4dedd9db3fec069ccfc5e064c003e1d36740d802c422a00b665b30cc18561766661983000018003000184cf43d0f4d9b3d0e076014d9680c9b2d01907a8b21b2d0640c81e83001930ec0a4c1c269a650f06ee79e7909819303b00a58b058e81e830019301d89a64c98064c3b3bed481bb3494c1380009bb26efb3b0193113870000c981d0d81b00125a130019313264c03261acc006130019309930aed8bb3330cc1800c980001400ec0286c3206400480050019303b03b00bd97ecec3b3bec06140b8190b801d81419300c81b3219000673c8001f90e40bf21c8005064c09aa013f809fc28001354027f013f8500000ec0280050001930b0007c67f680c01901f19fda030000ca7f00283805878b44fe005001399ca0602e016058e81680c00000a000014b42d00e16807000000a5a56d0b4002e5a03002d121ed2208822240cb6d2d28b4d8a365a5c01805ed2e33836ce0db7338d8032d2d2db4001800c670659c6401da15b4b4b6d00060030088220b6d0b400633832ce3200cb401801502e150000a0c38 (by decide +kernel)) (heap 35 8 (by decide) (@Direct.sound 23 _ _ _ 8 _ 0x4359800ca81e2e361706cb83600243226beb46d35f5a3626bab41b4d756836025391c6c4706d1c1b04856d2d2d03616da5b6816da0032a1d99eccf7d80032a0643273c806400006541391c6c4706d1c1b04854a950b89c6c2706c9c1b0481500b665b30cc181980c0060016805a005a032d0000609aea5194d7528c89ada506535b4a0c8092db4b40d816da0000c00185a5a0642db4b6d02db400769681902db40001805cec048173901216169399f8bc0c192733f17818009fd3f80502d996cc33061585d9998660c365a0326cb40641ea2c86cb41903207a0c1c1128773c84c0c2c582c740f4182709c04c44e1c000313f9b4fe9fc0299815db176666198300029d97ecec3b3bec06140028585a0df2060c837c818009fd3f80300cc06066033d0018382250e3b12067a00304e138000189fcda7f4fe00ccc033018000ce4bf2721c9cf20506000c26 (by decide +kernel)) (heap 36 8 (by decide) p42 (endRules (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p47 : Invalid 8 5 0x45000000830000000000000008000000110000008000000040000000c8 3 0 :=
  (@Direct.sound 28 _ _ _ 3 _ 0x1002616930ec980670019998660ccccfb0193000018540a86603001953bec019c80ce40613b40001816da5a05c0b6db402db401805a2c0b4584426066670019998660c33019333cccfb0193e4064c220000c2604cce0033330cc1800c99999f6030064f9e4e4064c0b402d160540b8540002830880003098130cc060032677d80327c80ce4064c0b402d160540b85400028308969681902db4000185a5a0640b6d00006000c001602c000a80762f3330cc180054039161980300185a04ed0018132db6d0b400605b6805a030b400624180003000006169681702db400018054ec0581539016013d426004c0000a000c48015000e418039c00666619833333ec066666198300002e5a03000120000c00019c95e4e400283000a15261303b3bec061efa01449502615d426001d9df6030000a24003b0180066033901819803003901800033b2bd9d80030a000c0000b968140004854984c0e4e790287be80312540985750980072030000624bef00027e81c801e81402800050600442216811b400885a1cf20300e4e7939018503939e4e40614330066606600c33006001685a005a000c0066600c00236801c9cf205006011b40e4e7902800306 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p48 : Invalid 8 4 0x45000000830000000000000000000000010000008000000040000000c8 3 0 :=
  (@query _ _ _ 3 _ 0 (by decide) (heap 4 3 (by decide) p47 (heap 35 8 (by decide) p46 (endRules (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem p49 : Invalid 8 3 0x45000000830000000000000000000000000000008000000040000000c0 0 0 :=
  (@query _ _ _ 0 _ 0 (by decide) (heap 3 3 (by decide) p48 (heap 32 8 (by decide) p40 (endRules (by decide +kernel)))))
theorem ready : Invalid 8 3 0x45000000830000000000000000000000000000008000000040000000c0 0 0 := p49
end DomOne.D2

/- Final step. -/
open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1.H4 := by
  exact DomOne.applyThree DomOne.D0.ready DomOne.D1.ready DomOne.D2.ready
