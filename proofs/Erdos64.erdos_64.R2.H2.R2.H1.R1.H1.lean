import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2_H1_R1

/-! A verifier for the six dominating vertices argument.
The nonedge tests use simple paths, as in @longvvy's MarkedExtension1.
Here the verifier also tests two-edge extensions to an unused vertex.
It computes all required short paths and reads only branching decisions.
-/

namespace DomSix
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

def pack (p d : ℕ) :=
  if d = 1 ∨ d = 5 then p <<< 32 else if d = 2 ∨ d = 6 then p else 0

def fast (g : Nat) : Nat → Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ _ => 0) (fun _ ih d seen m =>
    if Nat.beq m 0 then 0 else
      let j := pick m
      let b := bit j
      if Nat.beq (Nat.land m b) 0 then 0 else
      let w := Nat.lor seen b
      let p := cut (row g j) w
      let present := if Nat.beq (Nat.land d 3) 1 then Nat.shiftLeft p 32 else
        if Nat.beq (Nat.land d 3) 2 then p else 0
      let later := if Nat.ble 6 d then 0 else ih (Nat.add d 1) w p
      Nat.lor (Nat.lor present later) (ih d seen (Nat.xor m b))
)

def blocked (g x : ℕ) := fast g 32 1 (bit x) (row g x)

def enable (u j : ℕ) := if j < 6 then max u (j+1) else u

def spare (p : ℕ) :=
  let b := bit (pick p)
  b ||| bit (pick (cut p b))

def todo (n u g x : ℕ) :=
  let roots := (bit (u+1)-1) &&& 63
  let old := cut ((bit n-1) ^^^ 63 ||| roots) (bit x ||| spare (row g x))
  let old := if u < 6 then old ||| bit u else old
  let fresh := if x < 6 then bit x else roots
  cut (old ||| (fresh <<< 32)) (blocked g x)

def order (n k : ℕ) := if k < 32 then n else n+1
def label (k : ℕ) := if k < 32 then k else k-32
def add (n g x k : ℕ) := if k < 32 then put g x k else put (put g x n) n (k-32)
def Active (n u g x : ℕ) :=
  todo n (enable u x) g x

def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,_,_,_,_,_,_ => 0
  | f+1,n,u,g,x,h,w =>
    if h = 0 then w else
      let k := Nat.log2 h
      let y := w &&& 31
      let m := order n k
      let v := enable u (label k)
      let p := add n g x k
      if y < m ∧ m ≤ 32 then
        let z := check f m (enable v y) p y (Active m v p y) (w >>> 5)
        check f n u g x (cut h (bit k)) z
      else 0

def start (f n u g w : ℕ) :=
  let x := w &&& 31
  if x < n then check f n (enable u x) g x (Active n u g x) (w >>> 5) else 0

end DomSix

/- Valid partial embeddings and their extensions. -/
namespace DomSix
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
  refine ⟨by omega,by omega,?_,s.deg,?_,?_,s.avoid⟩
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

theorem State.rename (s : State G f n u g) {i j : ℕ} (a : i < 6) (b : j < 6)
    (c : u ≤ i) (d : u ≤ j) :
    State G (f ∘ Equiv.swap i j) n u g := by
  let σ := Equiv.swap i j
  have lo := s.lo
  have bound (x m : ℕ) (hm : 6 ≤ m) (hx : x < m) : σ x < m := by
    simp only [σ,Equiv.swap_apply_def]; split_ifs <;> omega
  refine ⟨lo,s.hi,?_,s.deg,?_,?_,s.avoid⟩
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

end DomSix

/- Path scan equations. -/
namespace DomSix

theorem fast_step (g f d seen m : ℕ) (hd : 1 ≤ d) (dh : d ≤ 6) :
    fast g (f+1) d seen m =
    if m = 0 then 0 else if m.testBit (pick m) then
      let b := bit (pick m)
      let w := seen ||| b
      let p := cut (row g (pick m)) w
      let later := if 6 ≤ d then 0 else fast g f (d+1) w p
      pack p d ||| later ||| fast g f d seen (m ^^^ b)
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
  have present (p : ℕ) : (if Nat.beq (Nat.land d 3) 1 then Nat.shiftLeft p 32
      else if Nat.beq (Nat.land d 3) 2 then p else 0) = pack p d := by
    interval_cases d <;> simp [pack]
  have step : fast g (f+1) d seen m =
      if Nat.beq m 0 then 0 else
      if Nat.beq (Nat.land m (bit (pick m))) 0 then 0 else
      let w := Nat.lor seen (bit (pick m))
      let p := cut (row g (pick m)) w
      let mark := if Nat.beq (Nat.land d 3) 1 then Nat.shiftLeft p 32 else
        if Nat.beq (Nat.land d 3) 2 then p else 0
      let later := if Nat.ble 6 d then 0 else fast g f (Nat.add d 1) w p
      Nat.lor (Nat.lor mark later) (fast g f d seen (Nat.xor m (bit (pick m)))) := by rfl
  rw [step]
  simp only [matchbit,present,ite_not]
  simp only [Nat.beq_eq,Nat.ble_eq]
  rfl

end DomSix

/- The path search can only exclude impossible extensions. -/
namespace DomSix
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

theorem State.fast_sound (s : State G f n u g)
    {k : ℕ} (edge : Close G f n x k) (fuel : ℕ)
    (p : Path G f n x d seen l) (e : Next G f n seen m l)
    (hd : 1 ≤ d) (dh : d ≤ 6)
    (hit : (fast g fuel d seen m).testBit k = true) : False := by
  induction fuel generalizing d seen m l with
  | zero => change Nat.testBit 0 k = true at hit; simp at hit
  | succ f' ih =>
    rw [fast_step _ _ _ _ _ hd dh] at hit
    split at hit
    · simp at hit
    split at hit
    · rename_i hj
      obtain ⟨p',e'⟩ := p.add s e hj
      simp only [Nat.testBit_or,Bool.or_eq_true] at hit
      rcases hit with (a|a)|a
      · unfold pack at a
        split at a
        · rename_i size
          obtain ⟨le,z⟩ := (testshift _ _).mp a
          obtain ⟨p'',_⟩ := p'.add s e' z
          exact p''.finish s edge (.inr ⟨le,by omega⟩) (by rw [label,if_neg le.not_gt];rfl)
        split at a
        · rename_i size
          obtain ⟨p'',_⟩ := p'.add s e' a
          have lt := ((e' k a).1.trans_le s.hi)
          exact p''.finish s edge (.inl ⟨lt,by omega⟩) (by rw [label,if_pos lt];rfl)
        · simp at a
      · split at a
        · simp at a
        exact ih p' e' (by omega) (by omega) a
      · exact ih p (next_small e hj) hd dh a
    · simp at hit

theorem State.no_block (s : State G f n u g) (hx : x < n)
    {k : ℕ} (edge : Close G f n x k) : (blocked g x).testBit k = false := by
  apply Bool.eq_false_iff.mpr
  have p : Path G f n x 1 (bit x) [f x] :=
    ⟨rfl,by simp,by simp,rfl,by
      intro v hv; exact ⟨x,hx,(List.mem_singleton.mp hv).symm,(single _ _).mpr rfl⟩⟩
  refine s.fast_sound edge 32 p ?_ le_rfl (by decide)
  intro j h
  obtain ⟨_,jn,_,_,e⟩ := s.pos _ (hx.trans_le s.hi) _ h
  have ne : x ≠ j := fun eq => e.ne (congrArg f eq)
  exact ⟨jn,Bool.eq_false_iff.mpr (mt (single _ _).mp ne),List.isChain_pair.mpr e.symm⟩

end DomSix

/- Coverage of possible next vertices by the mask of branches. -/
namespace DomSix
open SimpleGraph Finset

def Closed (n u g x h : ℕ) :=
  ∀ k, h.testBit k = true → order n k ≤ 32 ∧
    Dead (order n k) (enable u (label k)) (add n g x k)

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

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : ℕ → V} {n u g x : ℕ}

lemma State.old (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Closed n u g x (todo n u g x))
    {i : ℕ} (le : i < n) (lt : i < 6 → i ≤ u)
    (e : G.Adj (f x) (f i)) (free : (spare (row g x)).testBit i = false ∨ (i = u ∧ u < 6)) :
    False := by
  have ld := le.trans_le s.hi
  have rel : Close G f n x i := by rwa [Close,if_pos ld]
  have q : (todo n u g x).testBit i = true := by
    unfold todo
    apply (testcut _ _ _).mpr
    refine ⟨?_,s.no_block xn rel⟩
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
  obtain ⟨_,dead⟩ := closed _ q
  rw [order,label,DomSix.add,if_pos ld,if_pos ld,if_pos ld] at dead
  exact dead G f ((s.more i).add xn le (fun p => (xa p).trans_le (en _ _).1) (en _ _).2 e)

lemma State.fresh (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Closed n u g x (todo n u g x))
    {v : V} (fresh : ∀ i < n, f i ≠ v) (e : G.Adj (f x) v)
    {i : ℕ} (root : i < 6) (available : i ≤ u) (via : G.Adj v (f i))
    (self : x < 6 → i = x) : False := by
  have req : Close G f n x (i+32) := by
    rw [Close,if_neg (by omega),Nat.add_sub_cancel]
    exact ⟨v,fresh,e,via⟩
  have q : (todo n u g x).testBit (i+32) = true := by
    unfold todo
    apply (testcut _ _ _).mpr
    refine ⟨?_,s.no_block xn req⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    rw [testshift,Nat.add_sub_cancel]
    refine ⟨by omega,?_⟩
    split
    · exact (single _ _).mpr (self (by assumption)).symm
    · rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨(below _ _).mpr (by omega),(rootbit _).mpr root⟩
  obtain ⟨room,dead⟩ := closed _ q
  have k : ¬ i+32 < 32 := by omega
  simp only [order,label,DomSix.add,if_neg k,Nat.add_sub_cancel] at room dead
  have le := s.lo
  let t := (s.more i).grow fresh (by omega)
  have a : G.Adj (Function.update f n v x) (Function.update f n v n) := by
    simpa [Function.update_of_ne xn.ne]
  have b : G.Adj (Function.update f n v n) (Function.update f n v i) := by
    simpa [Function.update_of_ne (show i ≠ n by omega)]
  exact dead G _ ((t.add (i:=x) (j:=n) (by omega) (by omega)
    (fun h => (xa h).trans_le (en _ _).1) (by omega) a).add
    (i:=n) (j:=i) (by omega) (by omega) (by omega) (en _ _).2 b)

lemma State.next (s : State G f n u g) (xn : x < n) (xa : x < 6 → x < u)
    (closed : Closed n u g x (todo n u g x)) : False := by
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
      apply (s.rename un idle.1 le_rfl idle.2).old xn xa closed (i:=u)
        (by omega) (by omega) _ (Or.inr ⟨rfl,un⟩)
      simpa [fix]
    · apply s.old xn xa closed le (by omega) e
      left
      apply Bool.eq_false_iff.mpr
      change ¬ (bit a ||| bit b).testBit i = true
      rw [Nat.testBit_or,Bool.or_eq_true,single,single]
      rintro (rfl|rfl)
      · exact ne rfl
      · exact nf rfl
  push Not at old
  by_cases xr : x < 6
  · exact s.fresh xn xa closed old e xr (xa xr).le e.symm (fun _ => rfl)
  obtain ⟨i,root,k⟩ := s.cover v
  have via := k.resolve_left (Ne.symm (old i (by omega)))
  by_cases idle : u ≤ i
  · have un : u < 6 := by omega
    have fix : Equiv.swap u i x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    refine (s.rename un root le_rfl idle).fresh xn xa closed (v:=v) ?_
      (by simpa [fix]) un le_rfl (by simpa) (fun h => (xr h).elim)
    intro j hj
    apply old
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  exact s.fresh xn xa closed old e root (by omega) via (fun h => (xr h).elim)

end DomSix

/- Correctness of the stream of choices. -/
namespace DomSix
open SimpleGraph

lemma visit {n u g x : ℕ} (xn : x < n)
    (kids : Closed n (enable u x) g x (Active n u g x)) : Dead n u g := by
  intro V _ G _ f s
  exact (s.more x).next xn (en _ _).2 kids

lemma done_zero (n u g x : ℕ) : Closed n u g x 0 := by
  intro k h
  simp at h

lemma gather {n u g x m k : ℕ} (room : order n k ≤ 32)
    (child : Dead (order n k) (enable u (label k)) (add n g x k))
    (rest : Closed n u g x (cut m (bit k))) : Closed n u g x m := by
  intro j h
  by_cases e : k = j
  · subst j; exact ⟨room,child⟩
  exact rest j ((testcut _ _ _).mpr ⟨h,Bool.eq_false_iff.mpr (mt (single _ _).mp e)⟩)

theorem verify {fuel n u g x m w : ℕ} (ok : 0 < check fuel n u g x m w) :
    0 < w ∧ Closed n u g x m := by
  induction fuel generalizing n u g x m w with
  | zero => simp [check] at ok
  | succ f ih =>
    rw [check] at ok
    split at ok
    · rename_i h
      subst m
      exact ⟨ok,done_zero _ _ _ _⟩
    simp only at ok
    split at ok
    · rename_i h
      obtain ⟨pass,rest⟩ := ih ok
      obtain ⟨pos,kids⟩ := ih pass
      have p : 0 < w := by
        by_contra! bad
        simp [Nat.eq_zero_of_le_zero bad] at pos
      exact ⟨p,gather h.2 (visit h.1 kids) rest⟩
    · simp at ok

theorem sound {fuel n u g w : ℕ} (ok : 0 < start fuel n u g w) : Dead n u g := by
  simp only [start] at ok
  split at ok
  · rename_i lt
    exact visit lt (verify ok).2
  · simp at ok

lemma close {n u g x m : ℕ} (e : m = 0) : Closed n u g x m := by
  subst m; exact done_zero _ _ _ _

end DomSix

/- Initial states for six roots. -/
namespace DomSix
open SimpleGraph Finset
open scoped Classical

def triSeed := 0x30000000500000006

lemma triBits (i j : Fin 32) (h : Hit triSeed i.val j.val) :
    (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) ∨
    (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
    (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) := by
  revert i j
  unfold Hit
  decide +kernel

theorem triStart (cert : Dead 6 3 triSeed)
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ x, 3 ≤ G.degree x)
    (D : Finset V) (six : D.card = 6)
    (dom : ∀ v ∉ D, ∃ d ∈ D, G.Adj v d)
    (a b c : V) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : Goal G := by
  by_contra no
  have ne₁ := ab.ne
  have ne₂ := bc.ne
  have ne₃ := ca.ne
  let T : Finset V := {a,b,c}
  have card : T.card = 3 := by simp [T,ne₁,ne₂,Ne.symm ne₃]
  have sub : T ⊆ D := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have left : (D \ T).card = 3 := by rw [card_sdiff_of_subset sub,six,card]
  obtain ⟨d,e,t,de,dt,et,eq⟩ := Finset.card_eq_three.mp left
  have all : ∀ x ∈ ({d,e,t} : Finset V), x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    intro x h
    rw [←eq] at h
    simpa [T] using (mem_sdiff.mp h).2
  obtain ⟨da,db,dc⟩ := all d (by simp)
  obtain ⟨ea,eb,ec⟩ := all e (by simp)
  obtain ⟨ta,tb,tc⟩ := all t (by simp)
  let f (i : ℕ) := if i=0 then a else if i=1 then b else if i=2 then c else
    if i=3 then d else if i=4 then e else t
  have inj : ∀ i < 6, ∀ j < 6, f i = f j → i = j := by
    intro i h j k
    unfold f
    split_ifs <;> grind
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
  apply cert G f
  refine ⟨le_rfl,by decide,inj,deg,cov,?_,no⟩
  intro i hi j h
  have hj := ((testrow _ _ _).mp h).1
  have bits := triBits ⟨i,hi⟩ ⟨j,hj⟩ h
  simp only at bits
  rcases bits with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    refine ⟨by decide,by decide,by decide,by decide,?_⟩
  · exact ab
  · exact ab.symm
  · exact ca.symm
  · exact ca
  · exact bc
  · exact bc.symm

end DomSix

/- Proof of the triangular-root case. -/
namespace DomSix
/- size 24269 -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part0 : Dead 7 5 0x80000000000000008000000540000000b0000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 18 _ _ _ 0x52a495284a9254a12a4952a4952a495494a12a4952941d0842505421094152a4952a4a12a4952941d09415094152b515285a8a94a0e94a92451d4951d49425295248a3a92a3a9285254952506 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 9 _ _ _ 0x2942506498c64a8c8498c64a8c852549524c7 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 15 _ _ _ 0x50842505425054a128325492a50842549520c9524aa49926529284a5284a52a49149524c7 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 15 _ _ _ 0x28421282a1282a5094192a495284212a4a9064a925524c932949425294252a49149524c7 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 22 _ _ _ 0x5282a0e9415282a5084a0e941d49424ea4a12749d2849d2941ca7524e74a8e8524e7221282a5492a509524a83a1282a5492a509524a83a50941d09415094152b515285a8a94a0e6 (by decide +kernel)) (@gather _ _ _ _ _ 4 (by decide) (@sound 12 _ _ _ 0x27524e74a8e8524e7221084a0a94a50742109415294a0e8421282a1084a0a9524a952509524a94a0e6 (by decide +kernel)) (@gather _ _ _ _ _ 2 (by decide) (@sound 18 _ _ _ 0x5282a0e9415282a5084a0e941d49424ea4a12749d2849d2941ca9524a9425492a509524a9524a9524aa4a509524a94a0e6 (by decide +kernel)) (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part1 : Dead 6 5 0x8000000140000000b0000000500000006 :=
  (@visit _ _ _ 3 (by decide) (@gather _ _ _ _ _ 35 (by decide) part0 (@gather _ _ _ _ _ 5 (by decide) (@sound 16 _ _ _ 0x14a0a83a0e9414e64a0a83a5053a0e64a0a832505419283a4e741d064a0a8320c84a0e9415064190941cc1 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part2 : Dead 7 5 0x1c0000000000000040000000440000004b0000000500000006 :=
  (@sound 21 _ _ _ 0x507420e751ce9428e74a1495250722528225492a9284a9254a50742528225282250942109525054a92552509524aa4a129425492a5492a0e94250842549415495254941d2a49549524ea39cea59d2b5a88b52d47425492a5492a5492a92a49d4739d4b3a5475ad443a8ea4a1293a8eb3a54759d2a3a8e75a9284a925525493a5492a5492a5492a92a49d293ad6a22d495ad445a92a39cea4a0e4 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part3 : Dead 8 5 0x500000008c0000000000000080000000440000004b0000000500000006 :=
  (@sound 21 _ _ _ 0x15a8a94ad454a16a2a56a2a528425095a8a85a8a84ad454290a4ad454290a4a06a495294a96a4954b5156a4a96a2a96a4a1295a92a4914b5156a4a96a2a96a4a1294ad4c5a5245294b5ad455a92a5296a2ad495294b5ad455294b5156c5956a4a1492a52952d492a52b52549225295a98b4a48b5152b5152b5156a2a94952529525492a96a2ad8b2a96c5954952d455b16552d8b2a92a5a8aa5a8ab52507 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part4 : Dead 7 4 0xc0000000000000000000000440000004b0000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 36 (by decide) part3 (@gather _ _ _ _ _ 4 (by decide) part2 (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part5 : Dead 7 5 0x1c0000000000000040000000440000004b0000000500000006 :=
  (@sound 21 _ _ _ 0x507420e751ce9428e74a1495250722528225492a9284a9254a50742528225282250942109525054a92552509524aa4a129425492a5492a0e94250842549415495254941d2a49549524ea39cea59d2b5a88b52d47425492a5492a5492a92a49d4739d4b3a5475ad443a8ea4a1293a8eb3a54759d2a3a8e75a9284a925525493a5492a5492a5492a92a49d293ad6a22d495ad445a92a39cea4a0e4 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part6 : Dead 8 5 0x48000000980000000000000040000000c40000000b0000000500000006 :=
  (@sound 22 _ _ _ 0x294a5054a5492a56a2a92a4a129524ab5152b5156b5252942d454ad455250b5150b515485212b5150b5a9684ad455210b5154852548429282a529524aa529284a52a4954a525094a5492a529524aa52d4452d4552d8b2ad495296a2296a2ad8b2a96c5958c5a94952d4552d4552507 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part7 : Dead 8 5 0x500000009800000000000000c0000000440000000b0000000500000006 :=
  (@sound 20 _ _ _ 0x52940d2a49549425492a5284316a4a14c5a128225281a5492a9284a9254a50862d494298b42504529254a14a4954a4a9294252a4a1085a92842d495290a52d49429484a9485214940d2b5152b5152a48d4b5116c5956b62d4952d4452d445b16553165525095a8a95a8a95246a5296a2a96a22d495294b5154b5156b52d4952d4552507 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part8 : Dead 8 6 0x60000000980000008000000040000000440000000b0000000500000006 :=
  (@sound 24 _ _ _ 0x5084a9282a9254a50a49509421094a10a4a0a8421282a92542925425084254940d294a0a94a9254ad45525494252a4956a2a56a2ad6a4a5285a8a95a8aa4a16a2a16a2a90a4256a2a16b52d095a8aa4216a2a90a4a90852505529254a14a4954a4a9294252a4a1085a92842d495290a52d49429484a9485214940d4a48d494254a4a9295252a49149429494a92a4954a5a88b62caa4a94b5116a4a14a4a549524aa5a8ab5a8ac5954952d455ad4c595495ad4562caa52507 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part9 : Dead 7 5 0x180000000000000040000000440000000b0000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 37 (by decide) part8 (@gather _ _ _ _ _ 36 (by decide) part7 (@gather _ _ _ _ _ 35 (by decide) part6 (@gather _ _ _ _ _ 33 (by decide) (@sound 16 _ _ _ 0x294a069524aa4a12a495294218b5250a62d094110842505524a8524a84a1084a9281a52a4914b5156a4a96a2ad494252a4912a525494a9295248a5a8ab5154952d454ad4552507 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 17 _ _ _ 0x14a5034a92552509524a94a10c5a928531684a08842549415492a528524a84a1084a50852505524a94a96a4954b5156a4a96a2ad49429254a54b524aa5246a5a8ab5154952d454ad4552507 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 16 _ _ _ 0x27524e74a8e8524e721d493a9273a54741caa4ad454a16a2a54941d083a4e93a8e849d2751d073a4e74a94b51d4a5a8e85256a2a50a52d495296a2ad493ad454a9285296a4a94b5156a49ce3 (by decide +kernel)) (@gather _ _ _ _ _ 2 (by decide) part5 (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part10 : Dead 8 5 0x51000000880000000000000080000000440000000b0000000500000086 :=
  (@sound 19 _ _ _ 0x14a5034a92552509524a94a10c5a928531684a088525094112a49529425492a1284212852528411295246a52d8b5158b5254a5b16a2a96a2a9284a54b524aa5a8ab5254b5156a4a129524694a96a495295292a4a5494a9244a96a2a54952506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part11 : Dead 9 5 0x9000000141000000880000000000000100000000440000000b0000000500000086 :=
  (@sound 16 _ _ _ 0x5492a5492a9491a96a2a96a2a92a5a8a952d45525094a925529494a5496b16a52dac5a52352d4552d455216883dcd42d4b42d0b5254a5216862d4b4316a4a96a2a94952d4552d8b2ad4b62caa4ad2b4ad4b4ad4b4b1655a54c595695a906 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part12 : Dead 8 4 0x41000000880000000000000000000000440000000b0000000500000086 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 36 (by decide) part11 (@gather _ _ _ _ _ 32 (by decide) (@sound 12 _ _ _ 0x5492a5492a96a2ad4952d455292652d455a8cb531664a96a2ad4962d2f7358b52d4c5a4c8 (by decide +kernel)) (@gather _ _ _ _ _ 4 (by decide) part10 (close (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part13 : Dead 8 4 0x42000000880000000000000000000000440000000b0000008500000006 :=
  (@sound 20 _ _ _ 0x294a069524aa4a12a495294218b5250a62d09411094152a49509524a84a1084a9281a52a48d4a5b16a2b16a4a94b62d4552d45525094a5492296a2ad4952d455a9284a5491a529524894a9495252a4a5492296a2a52a4a9283252a4954b5156a4a96a2a9493296a2ad465a98b3254b5156a4b1697b9ac5a96a62d264252a4952a525494a549524aa5a8aa5a8aa4a96a2a54b5154942529524aa529294a92d62d4a5b58b4a46a5a8aa5a8aa42d107b9a85a9685a16a4a94a42d0c5a96862d4952d455292a5a8aa5b1655a96c595495a5695a9695a96962cab4a98b2ad2b520c7 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part14 : Dead 8 5 0x58000000880000000000000080000000c40000000b0000000500000006 :=
  (@sound 22 _ _ _ 0x294a5054a5492a56a2a92a4a129524ab5152b5156b5252942d454ad455250b5150b515485212b5150b5a9684ad455210b5154852548429282a529524aa529284a52a4954a525094a5492a529524aa52d4452d4552d8b2ad495296a2296a2ad8b2a96c5958c5a94952d4552d4552506 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part15 : Dead 9 5 0x9000000148000000880000000000000100000000c40000000b0000000500000006 :=
  (@sound 17 _ _ _ 0xa52a5a9254a52a4914b5114a5a8aa62cab5254b5116a2a92a52d455a8ac5954c5958c5a9494296a2ad485a98b4254b5156a42d4c5a12a62caa4210a62caa5a12a5a8ab5214b5156a4298b2a90c5858b4316552d6b62caa5a18b2b1685b1655a926 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part16 : Dead 8 4 0x48000000880000000000000000000000c40000000b0000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 36 (by decide) part15 (@gather _ _ _ _ _ 33 (by decide) (@sound 12 _ _ _ 0x294a5492296a2ad4952d455a926529495a58b52d2c5a8c8 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 11 _ _ _ 0x52952d492a96a2ad4952d455a926529495a58b52d2c5a8c8 (by decide +kernel)) (@gather _ _ _ _ _ 4 (by decide) part14 (close (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part17 : Dead 8 5 0x500000008c0000000000000080000000440000004b0000000500000006 :=
  (@sound 21 _ _ _ 0x15a8a94ad454a16a2a56a2a528425095a8a85a8a84ad454290a4ad454290a4a06a495294a96a4954b5156a4a96a2a96a4a1295a92a4914b5156a4a96a2a96a4a1294ad4c5a5245294b5ad455a92a5296a2ad495294b5ad455294b5156c5956a4a1492a52952d492a52b52549225295a98b4a48b5152b5152b5156a2a94952529525492a96a2ad8b2a96c5954952d455b16552d8b2a92a5a8aa5a8ab52507 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part18 : Dead 8 5 0x500000009800000000000000c0000000440000000b0000000500000006 :=
  (@sound 20 _ _ _ 0x52940d2a49549425492a5284316a4a14c5a128225281a5492a9284a9254a50862d494298b42504529254a14a4954a4a9294252a4a1085a92842d495290a52d49429484a9485214940d2b5152b5152a48d4b5116c5956b62d4952d4452d445b16553165525095a8a95a8a95246a5296a2a96a22d495294b5154b5156b52d4952d4552507 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part19 : Dead 8 6 0x50000000a80000004000000080000000440000000b0000000500000006 :=
  (@sound 24 _ _ _ 0xa149425044a9254a509524a84a1084a1494a104425054a925425492a1284212a4a0694a5054a5492a56a2a92a4a129524ab5152b5156b5252942d454ad455250b5150b515485212b5150b5a9684ad455210b5154852548429282a5492a509524aa5252a4a1295250842d494216a4a9485296a4a94852149429484a06a5246a4a12a525494a549524aa4a14a4a5495248a52d4562caa4a94b5156a4a14a4a5495248a5296a2a94b5a8ac595495294b5156b531655254a5ad4562caa52507 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part20 : Dead 9 5 0x4800000050000001880000000000000080000001440000000b0000000500000006 :=
  (@sound 17 _ _ _ 0xa52a5a9254a52a4914b5114a5a8aa62cab5254b5116a2a92a52d455a8ac5954c5958c5a9493a96a2ad475a98b3a54b5156a3ad4c59d2a62caa39cea62caa59d2a5a8ab51d4b5156a3a98b2a8ec5858b3b16552d6b62caa59d8b2b1675b1655a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part21 : Dead 9 6 0x6000000050000001880000010000000080000000440000000b0000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 14 _ _ _ 0x2a5a8aa5a8ac5954c5954752d455b16552d8b2a94b51d6c5954b3acec594ec62d4c594ec594eb62cab61d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 14 _ _ _ 0x2a52d445a8ea5a8ab62caa5b1655296a3ad8b29d6752d8b2b18b5316759d6761d49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 12 _ _ _ 0xa94b5116a3a96a2a96a2b1655316551d6c595675ad8b1a96c595675b16462d49 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 11 _ _ _ 0xa96a2a98b2a98b2ad4759d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 11 _ _ _ 0xa96a2a98b2a98b2ad4759d49 (by decide +kernel)) (@gather _ _ _ _ _ 7 (by decide) (@sound 19 _ _ _ 0xad6a22d6a2a56b5114a5a8ab5a94c595495ad455296a2ad6a62caa5254a62caa62caa4a52d4b58b5252d4b58b52d695ad2b5a96b4b1656b16d62d2c5952a5ad2c595ac5b58b4b1654a923 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 12 _ _ _ 0x14a54b524a94a5492296a2294b5154c5956a4a96a22d455254a5a8ab5158b2a98b2b18b52927 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 14 _ _ _ 0x14a5491a529524a94a94952529525492a96a2a52a4a927 (by decide +kernel)) (@gather _ _ _ _ _ 0 (by decide) (@sound 14 _ _ _ 0x14a5491a529524a94a94952529525492a54b5152a4a927 (by decide +kernel)) (close (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part22 : Dead 8 5 0x50000000880000000000000080000000440000000b0000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 37 (by decide) part21 (@gather _ _ _ _ _ 35 (by decide) part20 (@gather _ _ _ _ _ 33 (by decide) (@sound 18 _ _ _ 0x294a9234a52a495295292a4a52a4a92552d454a549524e94a5492a94a4a52a4b58b5296d62d291a94b62d45528eb3b16a59d8b5254a5b16a2a94752d4553165531655a8eb3aceb52ceb52d8b2aceb52ceb62cab3a928 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 18 _ _ _ 0x14a5491a529524a94a94952529525492a54b5152a4a9274a5492a94a4a52a4b58b5296d62d291a94b62d45528eb3b16a59d8b5254a5b16a2a94752d4553165531655a8eb3aceb52ceb52d8b2aceb52ceb62cab3a928 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) part19 (@gather _ _ _ _ _ 4 (by decide) part18 (@gather _ _ _ _ _ 2 (by decide) part17 (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part23 : Dead 7 4 0x80000000000000000000000440000000b0000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 36 (by decide) part22 (@gather _ _ _ _ _ 35 (by decide) part16 (@gather _ _ _ _ _ 33 (by decide) part13 (@gather _ _ _ _ _ 32 (by decide) part12 (@gather _ _ _ _ _ 4 (by decide) part9 (@gather _ _ _ _ _ 2 (by decide) part4 (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part24 : Dead 6 4 0x40000000b0000000500000006 :=
  (@visit _ _ _ 3 (by decide) (@gather _ _ _ _ _ 35 (by decide) part23 (@gather _ _ _ _ _ 4 (by decide) part1 (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part25 : Dead 8 5 0x20000001c000000000000004000000040000000430000008500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0xa9491a529524894a9492ad4552d455256a2a50a524894a9492a5295246b5154b515495a8a9425492a5285296c5a8ab5214a5b16a2ad485a92a5a8aa5254a5b16a2a54c5a90a5a8aa5254a5b16a2a54c5a907 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 16 _ _ _ 0x52a4954a4a5ac5a92d62d492252a524aa525094a5491a96a2ad4952d455a928529244a54b5248a4a92852d455290a5a8ab52108521ac5a92a5a8aa5214a5b16a2a14c5a927 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 15 _ _ _ 0x5294a92452d455a92a5a8ab52509524aa5252d62d496b16a491295292552928529234ad495246a4a92852d455290a5a8ab52108521ac5a92a5a8aa5214a5b16a2a14c5a927 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 15 _ _ _ 0x29524aa5252d62d496b16a4914a48d4a5b16a2ad493a5492a9494b58b525ac5a924529245296c5a8ab524ea5246a524875296c5a8ab5254a5b16a2ad495a8e8 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0xa5284252840129421294200a5246a52488529234ad495246a4a928529244a54b5248a4a9284a9254a507 (by decide +kernel)) (@gather _ _ _ _ _ 4 (by decide) (@sound 15 _ _ _ 0x14a5084a508025492a9494b58b525ac5a924529245296c5a8ab52509524aa5252d62d496b16a4912952925529284a52a48d4b5156a4a96a2ad49429492252a524a94a5491ad4552d455256a2a507 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 15 _ _ _ 0x14a5084a508025492a9494b58b525ac5a924529235296c5a8ab525094a5492296a2ad4952d455a9284a925529296b16a4b58b524894a9492a949429491a529524894a9492ad4552d455256a2a507 (by decide +kernel)) (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part26 : Dead 7 5 0x1c000000000000004000000040000000430000000500000006 :=
  (@visit _ _ _ 1 (by decide) (@gather _ _ _ _ _ 33 (by decide) part25 (@gather _ _ _ _ _ 5 (by decide) (@sound 18 _ _ _ 0x5295254b5a925425094a92a5ad492a0e94a92a5ad492a1295254b5a925425074a54952d6a494e94a92a5ad4929d47425094a92a5ad492a10a49d295254b5a92542508524ea49ce0 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part27 : Dead 9 5 0x10000000540000008c000000000000018000000040000000c30000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x2a52d4452d455b18c5956a5a90b5a88a5a88a42d6a1a90a52d8b5154a5b16a2a96a2ad4b62cab52d8b2a90c62c8b429684350c42d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 12 _ _ _ 0x15ad435b16562d485ad43521686214b42d8b2a10862d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0xad6a1ad8b2b16a42d6a2296a2290a5a88b6318b2b16a5b18c5956a42d8c62cab4318b52d8c62cab42d8b2ad0d62d49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 14 _ _ _ 0x54a5a88a5a8ab6318b2ad4b5216b5b1ac5950842d8c6b16852d6b6358b2a18c5910b42d49 (by decide +kernel)) (@gather _ _ _ _ _ 7 (by decide) (@sound 13 _ _ _ 0x5494a96a5252452d445b18c5958b52d8c62cab5254b5116a5a928 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0x14a94922949225492a9294a9492292952d4a4a48a5a8ab5256b50d4b511495ad435254b5154b51528 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 15 _ _ _ 0x29524aa5252d62d496b16a4912a4954a4a5ac5a92d62d49225492a9294a9492294b5116b5b1ac5958c6b16a5ad6c6b1655b1655a92b5a88b62cac5a92b5a86b62cac5a92a52d445ad445ad435b16552928 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 11 _ _ _ 0x52a4954a4a5ac5a92d62d49229492294b62d4552928 (by decide +kernel)) (close (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part28 : Dead 8 5 0x540000008c000000000000008000000040000000c30000000500000006 :=
  (@visit _ _ _ 4 (by decide) (@gather _ _ _ _ _ 36 (by decide) part27 (@gather _ _ _ _ _ 5 (by decide) (@sound 18 _ _ _ 0xa5492a12a4952a4952a495494a509524a9429285210a4a1485250b52504 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part29 : Dead 10 5 0x10800000290000001440000008c000000000000010000000240000000c30000000500000006 :=
  (@sound 21 _ _ _ 0x54a5a88b5b1ac5956b52d6c6b1656b16a5394c5a9ac7354b5114a5a88b5b1ac5956b52d6c6b1656b16a5394c5a9ac7354b5116a1ad8b2ad6a5b16562d4a7298b531cd52d4452d455b16552d8b2a94b50d6b62c6c631ae6b0ad6b9ac5b18c6b9ac2b1ac2b16a5ad6c5918d615ac5a96b62c6b5ad8b22d8c5ad8b5b16b62c8c6b0ab62d49 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part30 : Dead 9 5 0x90000001440000008c000000000000010000000040000000c30000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x56a2a94a5b16a2a94c5a96a2296a2ad8b2a96c5954a5a86b5b1ac5954b5b1ac5954b5054b5056c5958d6156c6b0ab531615b18b5b16b62d6c5916a5b1655b16562d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 17 _ _ _ 0x2b50d6c5956b52d8b2b16a5394c5a98e6a96a22d6c6b16552d6c6b16552d415ad6c6316562d4b5ad8c62cab5ad6c6b1656358562d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) part29 (@gather _ _ _ _ _ 33 (by decide) (@sound 17 _ _ _ 0x15296a22d6c6b1655ad4b5b1ac595ac5a94e5316a6b1cd52d445298b52d445ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 17 _ _ _ 0xa94b5116b6358b2ad6a5ad8d62cad62d4a7298b5358e6a96a22d455294b62d455ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 17 _ _ _ 0xa56a2a56a2a5491ad454a56a2a5491ad434a96a2294a52d8b5154952d455296c5a8aa4a96a2296a2a56a1ad435294a5b16a2a94b62d455a94962d495a923 (by decide +kernel)) (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part31 : Dead 8 4 0x440000008c000000000000000000000040000000c30000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 36 (by decide) part30 (@gather _ _ _ _ _ 4 (by decide) part28 (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part32 : Dead 9 5 0x8000000580000008c0000000000000080000001c0000000430000000500000006 :=
  (@sound 19 _ _ _ 0x14a52a4954a4a1294a9254a52a4954a5a88a5a8ab52d8b2ad495ad8d62caa5ad8d62caa4a94b5114b5156c5956a5a92a5a8aa5a8a94294b5114b5156a5b1655a92b5b1ac595294adac5a54b5b1ac5952c5852b4ad485ad8d62caa5ad8d62caa42d6c6b1656b1685a18852d6c6b1656b1685a18852d0b4316a4a94b5114b5156c5956a5a92b5b1ac595294adac5a54b5b1ac5952c62c895a56a4296a2ad485ad8d62caa5ad8d62caa4296a2ad485b16542d0c5850a631645a90b42d085a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part33 : Dead 8 5 0x580000008c0000000000000080000000c0000000430000000500000006 :=
  (@visit _ _ _ 3 (by decide) (@gather _ _ _ _ _ 35 (by decide) part32 (@gather _ _ _ _ _ 5 (by decide) (@sound 17 _ _ _ 0x52941529524aa4ad45525285a8a95a8a94252a4956a2a92a4a50a4ad454ad455250b515495a8a95250842505 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part34 : Dead 9 4 0x81000001480000008c0000000000000000000000c0000000430000000500000106 :=
  (@sound 19 _ _ _ 0x14a5295248a5ad455a92a5ad4552d4552d4b62d4552d4952d455a92a5a96c5a8ac5a9296b12a4a58b4a5894b58b5248b50d6c5b1ac595ac5a98b6b18b5b9ac5b58b2b9ac6b9a56b16a5b16c6b16562dac62d6e6b16d62cab5b1ac5958c62d8b62d6c5b1656b1ac5a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part35 : Dead 9 4 0x82000001480000008c0000000000000000000000c0000000430000010500000006 :=
  (@sound 19 _ _ _ 0x294a52a4914b5a8ab5254b5a8aa5a8aa5a96c5a8aa5a92a5a8ab5254b52d8b5158b5252d625494b1694b1296b16a4914b50d6c5b1ac595ac5a98b62dac62d6e6b16d62cae6b1ae695ac5a96c5b1ac5958b62dac62d6e6b16d62cab5b1ac5958c62d8b62d6c5b1656b1ac5a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part36 : Dead 9 5 0x90000001480000008c0000000000000100000000c0000000430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 15 _ _ _ 0x152d4a0a96a1a94c6354b5adac5288a62caa62caa5a98b50d8b0ad8c5ad8b5b16b62c8b52d8b2b20f7360f7360f741ee6b0ab641ee6c1ee6c1ee83dcd6156a5b1655b16562d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 17 _ _ _ 0x152d435b1655ad4b62cac5a94e6b16a639aa5a88a5a86a5318d52d6b6b14a22d6b62cac5a96b5b1655ad6b5b1ac5958d615cd639ac62d49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 18 _ _ _ 0x152d435b1655ad4b62cac5a94e6b16a639aa5a88a5a9415ad6c5918d6158c6b16a62c2c635cd615cd62d8c6b9ac2b1ac2b16a5ad6c5918b0ad8c5ad8b5b16b62c8c6b0ab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 15 _ _ _ 0x2962caa531655258b2a98b2a94962d2c5952c595295a92c5952b4a92c5952b4a923 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 17 _ _ _ 0xa5294a92452d6a2ad4952d6a2a96a2a96a5b16a2a96a4a96a2ad4952d4b62d4562d494b5895252c5a52c4a5ac5a924 (by decide +kernel)) (@gather _ _ _ _ _ 0 (by decide) (@sound 17 _ _ _ 0xa5294a92452d6a2ad4952d6a2a96a2a96a5b16a2a96a4a96a2ad4952d4b62d4562d494b5895252c5a52c4a5ac5a924 (by decide +kernel)) (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part37 : Dead 8 4 0x480000008c0000000000000000000000c0000000430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 36 (by decide) part36 (@gather _ _ _ _ _ 33 (by decide) part35 (@gather _ _ _ _ _ 32 (by decide) part34 (@gather _ _ _ _ _ 4 (by decide) part33 (close (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part38 : Dead 9 5 0x10000000540000008c000000000000018000000040000000c30000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x2a52d4452d455b18c5956a5a90b5a88a5a88a42d6a1a90a52d8b5154a5b16a2a96a2ad4b62cab52d8b2a90c62c8b429684350c42d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 12 _ _ _ 0x15ad435b16562d485ad43521686214b42d8b2a10862d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0xad6a1ad8b2b16a42d6a2296a2290a5a88b6318b2b16a5b18c5956a42d8c62cab4318b52d8c62cab42d8b2ad0d62d49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 14 _ _ _ 0x54a5a88a5a8ab6318b2ad4b5216b5b1ac5950842d8c6b16852d6b6358b2a18c5910b42d49 (by decide +kernel)) (@gather _ _ _ _ _ 7 (by decide) (@sound 13 _ _ _ 0x5494a96a5252452d445b18c5958b52d8c62cab5254b5116a5a928 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0x14a94922949225492a9294a9492292952d4a4a48a5a8ab5256b50d4b511495ad435254b5154b51528 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 15 _ _ _ 0x29524aa5252d62d496b16a4912a4954a4a5ac5a92d62d49225492a9294a9492294b5116b5b1ac5958c6b16a5ad6c6b1655b1655a92b5a88b62cac5a92b5a86b62cac5a92a52d445ad445ad435b16552928 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 11 _ _ _ 0x52a4954a4a5ac5a92d62d49229492294b62d4552928 (by decide +kernel)) (close (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part39 : Dead 8 5 0x540000008c000000000000008000000040000000c30000000500000006 :=
  (@visit _ _ _ 4 (by decide) (@gather _ _ _ _ _ 36 (by decide) part38 (@gather _ _ _ _ _ 5 (by decide) (@sound 18 _ _ _ 0xa5492a12a4952a4952a495494a509524a9429285210a4a1485250b52504 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part40 : Dead 9 5 0x8000000580000008c0000000000000080000001c0000000430000000500000006 :=
  (@sound 19 _ _ _ 0x14a52a4954a4a1294a9254a52a4954a5a88a5a8ab52d8b2ad495ad8d62caa5ad8d62caa4a94b5114b5156c5956a5a92a5a8aa5a8a94294b5114b5156a5b1655a92b5b1ac595294adac5a54b5b1ac5952c5852b4ad485ad8d62caa5ad8d62caa42d6c6b1656b1685a18852d6c6b1656b1685a18852d0b4316a4a94b5114b5156c5956a5a92b5b1ac595294adac5a54b5b1ac5952c62c895a56a4296a2ad485ad8d62caa5ad8d62caa4296a2ad485b16542d0c5850a631645a90b42d085a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part41 : Dead 8 5 0x580000008c0000000000000080000000c0000000430000000500000006 :=
  (@visit _ _ _ 3 (by decide) (@gather _ _ _ _ _ 35 (by decide) part40 (@gather _ _ _ _ _ 5 (by decide) (@sound 17 _ _ _ 0x52941529524aa4ad45525285a8a95a8a94252a4956a2a92a4a50a4ad454ad455250b515495a8a95250842505 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part42 : Dead 9 6 0x8000000700000008c000000800000008000000140000000430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 15 _ _ _ 0xa94b5158b2a9495296a1ad8b2292b5156a2ad8b22d4c5956a5b1645258b2a58c58d2b531654ad4c5952c5952c59569631655ad48 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 14 _ _ _ 0x2a52d435b1655254a5a8ac5954a4a96a2a96a2ad8b2ad4b62caa62cab5258b2a58c58d2b531654ad4c5952c5952c59569631655ad48 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 13 _ _ _ 0x5485214a5a8ac595485296a2b1655210862d4c5954b4316552d09 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 14 _ _ _ 0xa94b50d4c595485296a1a98b2a90c5a96b6358b2ad0c62c6852d8d62cab4318b1a149 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 10 _ _ _ 0x54852d455216a2a90b50d09 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 10 _ _ _ 0x54852d455216a2a90b50d09 (by decide +kernel)) (@gather _ _ _ _ _ 6 (by decide) (@sound 12 _ _ _ 0x2a5a8ab5152a5a8ab5152a5a8aa5a8ab62cab52d8b2a98b2ad495a8ab5156c5916a62cab52d8b22928 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 13 _ _ _ 0xa54a49129529245296a1a98b2a92a52d4562caa4a94b5158b2a9495296a1ad8b22928 (by decide +kernel)) (@gather _ _ _ _ _ 4 (by decide) (@sound 13 _ _ _ 0xa54a49529529255296a1a98b2a92a52d4562caa4a94b50d6c595495296a2b16552928 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 11 _ _ _ 0xa52a524a94a94922d434a928 (by decide +kernel)) (close (by decide +kernel)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part43 : Dead 8 6 0x700000008c000000800000008000000040000000430000000500000006 :=
  (@visit _ _ _ 3 (by decide) (@gather _ _ _ _ _ 35 (by decide) part42 (@gather _ _ _ _ _ 7 (by decide) (@sound 10 _ _ _ 0x285a90b421485256a62cab5216a62cab52103 (by decide +kernel)) (@gather _ _ _ _ _ 2 (by decide) (@sound 16 _ _ _ 0xad454a56a2a50b5152b51529421284ad4542d454256a2a1485256a2a14852503 (by decide +kernel)) (close (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part44 : Dead 9 5 0x81000001500000008c000000000000008000000040000000430000000500000106 :=
  (@sound 20 _ _ _ 0x14a5491a96a2ad4952d45529296b16a4adac4a9244a5492296a2a54b515494a9215296a22d6c6b1655ad4b5b1ac595ac5a94e5316a6b1cd52d445a8aa52d8b5156b6358b2b16a4a94b5116b6358b2ad6a5ad8d62cad62d4a7298b5358e6a96a2294a5a8ab5ad495a8aa52d8b5154a52d455298b52d4362cab62cab531655a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part45 : Dead 9 5 0x82000001500000008c000000000000008000000040000000430000010500000006 :=
  (@sound 20 _ _ _ 0x14a52a48d4b5156a4a96a2a9494b58b5256d62549225492296a2a54b515494a9205296a22d6c6b1655ad4b5b1ac595ac5a94e5316a6b1cd52d445294b62d445ad8d62cac5a92a52d445ad8d62cab5a96b6358b2b58b529ca62d4d639aa5a88a5296a2ad6b5254a52d8b5114a52d4552d6a5a94b5316a52d4462cab62cab531655a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part46 : Dead 9 5 0x90000001500000008c000000000000018000000040000000430000000500000006 :=
  (@sound 19 _ _ _ 0x14a5491a96a2ad4952d45529296b16a4adac4a9244a52a48d4b5156a4a96a2a9494b58b5256d625492256a2256a225492ad444a56a225492a96a2a96a2292a5a8aa5a88a4a96a2a96a2ad4a4a96a2296a2258b5256a4954b5156a5282b62c8c6b0ac6358b52d6c62cab62cac62d6f5b58b7b96c5918b52d8b22d6c62cab62c8d6156a4ad6a52d4b5116b6318c5956c5958c5adeb6b16f72d8b2316a5b16463585739ac5a96b6318c5956c5916c591ac2ad4952d455a94a0ad6a52d4b5116c5916c5918b52d8b22d8b2316a5b1655a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part47 : Dead 9 6 0xe0000001500000018c000001000000008000000040000000430000000500000006 :=
  (@sound 20 _ _ _ 0x29529255296a2a98b2ad8b2298b2b16552d8b2292a52d4562cab62c8a5316562caa5b1645254a5a8aa52d4562caa62caa5292c5954c5954c5958b2a92c5958b2a56c5912c595695316562ca95b1644b1655a54c5958b2a58b2b1654a58b2b1654a96c5912b62c894a925 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part48 : Dead 9 6 0xa0000001500000008c000001000000008000000040000000430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 13 _ _ _ 0x54b5282a5a941631655ad6b6358b235855a98c5956b5ad6c6b1646b0ab5318b2b18b2ad49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0x54a5296c5a8aa5294b62d4552d4a0ad6c58d6c6b5855a96b62c8c6b0ab52d6c5918d6b0ab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 11 _ _ _ 0x152d4a0ad6c5918d6156a5ad8b1ad8d6b0ab52d6c5918d6b0ab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 12 _ _ _ 0x2a5294b62d4552d6a5a94b5316a52d445ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 11 _ _ _ 0x2a5294b62d455298b52d435ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 6 (by decide) part47 (@gather _ _ _ _ _ 4 (by decide) (@sound 15 _ _ _ 0x295a8895a889524ab511295a889524aa5a8aa5a88a4a96a2a96a2292a5a8aa5a8ab5292a5a88a5a88962d495a925 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 10 _ _ _ 0xa5492296a2a54b515494a920 (by decide +kernel)) (@gather _ _ _ _ _ 0 (by decide) (@sound 10 _ _ _ 0x14a5492296a2a54b515494a921 (by decide +kernel)) (close (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part49 : Dead 8 5 0x500000008c000000000000008000000040000000430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 37 (by decide) part48 (@gather _ _ _ _ _ 36 (by decide) part46 (@gather _ _ _ _ _ 33 (by decide) part45 (@gather _ _ _ _ _ 32 (by decide) part44 (@gather _ _ _ _ _ 5 (by decide) part43 (@gather _ _ _ _ _ 3 (by decide) part41 (@gather _ _ _ _ _ 2 (by decide) part39 (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part50 : Dead 7 4 0xc000000000000000000000040000000430000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 36 (by decide) part49 (@gather _ _ _ _ _ 35 (by decide) part37 (@gather _ _ _ _ _ 34 (by decide) part31 (@gather _ _ _ _ _ 4 (by decide) part26 (close (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part51 : Dead 9 5 0x100000004c00000094000000000000014000000080000000c30000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x2a52d4452d455b18c5956a5a90b5a88a5a88a42d6a1a90a52d8b5154a5b16a2a96a2ad4b62cab52d8b2a90c62c8b429684350c42d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 12 _ _ _ 0x15ad435b16562d485ad43521686214b42d8b2a10862d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0xad6a1ad8b2b16a42d6a2296a2290a5a88b6318b2b16a5b18c5956a42d8c62cab4318b52d8c62cab42d8b2ad0d62d49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 14 _ _ _ 0x54a5a88a5a8ab6318b2ad4b5216b5b1ac5950842d8c6b16852d6b6358b2a18c5910b42d49 (by decide +kernel)) (@gather _ _ _ _ _ 6 (by decide) (@sound 13 _ _ _ 0x5494a96a5252452d445b18c5958b52d8c62cab5254b5116a5a928 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0x14a94922949225492a9294a9492292952d4a4a48a5a8ab5256b50d4b511495ad435254b5154b51528 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 15 _ _ _ 0x29524aa5252d62d496b16a4912a4954a4a5ac5a92d62d49225492a9294a9492294b5116b5b1ac5958c6b16a5ad6c6b1655b1655a92b5a88b62cac5a92b5a86b62cac5a92a52d445ad445ad435b16552928 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 11 _ _ _ 0x52a4954a4a5ac5a92d62d49229492294b62d4552928 (by decide +kernel)) (close (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part52 : Dead 8 5 0x4c00000094000000000000004000000080000000c30000000500000006 :=
  (@visit _ _ _ 4 (by decide) (@gather _ _ _ _ _ 36 (by decide) part51 (@gather _ _ _ _ _ 5 (by decide) (@sound 18 _ _ _ 0xa5492a12a4952a4952a495494a509524a9429285210a4a1485250b52504 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part53 : Dead 10 5 0x108000002500000004c00000184000000000000010000000280000000c30000000500000006 :=
  (@sound 21 _ _ _ 0x54a5a88b5b1ac5956b52d6c6b1656b16a5394c5a9ac7354b5114a5a88b5b1ac5956b52d6c6b1656b16a5394c5a9ac7354b5116a1ad8b2ad6a5b16562d4a7298b531cd52d4452d455b16552d8b2a94b50d6b62c6c631ae6b0ad6b9ac5b18c6b9ac2b1ac2b16a5ad6c5918d615ac5a96b62c6b5ad8b22d8c5ad8b5b16b62c8c6b0ab62d49 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part54 : Dead 9 5 0x500000004c00000184000000000000010000000080000000c30000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x56a2a94a5b16a2a94c5a96a2296a2ad8b2a96c5954a5a86b5b1ac5954b5b1ac5954b5054b5056c5958d6156c6b0ab531615b18b5b16b62d6c5916a5b1655b16562d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 17 _ _ _ 0x2b50d6c5956b52d8b2b16a5394c5a98e6a96a22d6c6b16552d6c6b16552d415ad6c6316562d4b5ad8c62cab5ad6c6b1656358562d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) part53 (@gather _ _ _ _ _ 33 (by decide) (@sound 17 _ _ _ 0x15296a22d6c6b1655ad4b5b1ac595ac5a94e5316a6b1cd52d445298b52d445ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 17 _ _ _ 0xa94b5116b6358b2ad6a5ad8d62cad62d4a7298b5358e6a96a22d455294b62d455ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 17 _ _ _ 0xa56a2a56a2a5491ad454a56a2a5491ad434a96a2294a52d8b5154952d455296c5a8aa4a96a2296a2a56a1ad435294a5b16a2a94b62d455a94962d495a923 (by decide +kernel)) (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part55 : Dead 8 4 0x4c00000084000000000000000000000080000000c30000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 36 (by decide) part54 (@gather _ _ _ _ _ 4 (by decide) part52 (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part56 : Dead 9 5 0x880000014400000094000000000000004000000100000000c30000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x15a8aa5296c5a8aa5316a5a86b5b1ac5954b5b1ac5954b5054b5156c5954b62caa52d4452d415b165635855b1ac2ad4c5856c5916a5b1655b16562d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 15 _ _ _ 0x2a5a8ab5a94e6b16a7358b5114b5156b529cd62d4e6b16a2294a5a8ab5a94e6b16b7358a5114b5156c5954b62caa52d445ad8b2318c6b9ac2b5ae6b16c631ae6b0ac6b0ac5a96b5b163635856b16a5ad8b22d6b62c6b62c8c6b0ab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0x15294b5156b529cd62d6e6b14a22d6c6b16552d6c6b16552d415ad6c6316562d4b5ad8c62cab5ad6c6b1656358562d49 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 11 _ _ _ 0xa96a2ad6a539ac5a9cd62d445298b52d435ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 11 _ _ _ 0x54b5156b529cd62d4e6b16a22d455294b62d455ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 17 _ _ _ 0xa56a2a56a2a54922d454a56a2a54922d444a96a1a94a52d8b5154952d455296c5a8aa4a96a1a96a2a56a22d445294a5b16a2a94b62d455a94962d495a924 (by decide +kernel)) (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part57 : Dead 10 4 0x48000000880000014400000284000000000000000000000300000000c30000000500000006 :=
  (@sound 15 _ _ _ 0x152d455a82b5ad8b231ac2b58b52d6c62cab62cac62d6f5b58b7b96c5918b52d6b62c8b5b18b2ad8b1b5855a90b5ad8b2b168635856b16d6214b5b18b2ad8b2b18b5bd6d62dee5b16462d4b5ad8b2ad6c62c8b62c6c6b0ab5314d52d8a631ae6b0ac5318c635cd615aa62d09 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part58 : Dead 11 5 0x20800000450000000880000014400000284000000000000020000000500000000c30000000500000006 :=
  (@sound 20 _ _ _ 0x2b5b18b2ad6b6b16c5918d615685b1656316b7adac5bdcb62c8b62c6c635cd6158b42d6b5b1646358563585631ae6b0ac62d8d615ac5b1ac2b58b631ae6b0ae6b16b7adac5b5ae6bdcb62c8c6b5ac2a108635885b16c6b5ac2b5ac5b56e6b10a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part59 : Dead 10 5 0x50000000880000014400000284000000000000020000000100000000c30000000500000006 :=
  (@visit _ _ _ 9 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 18 _ _ _ 0x56b631655ad6c58d6c591ac2ad4b62cab5b1ac5958b52d6b62d8d6b16562c2c635cd615cd6296c635cd615cd6296c635cd615cd6298b631ae6b0ac531ac2b58a6b168 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 16 _ _ _ 0x15ad6c58d6d62d8b2318d735855b18d735855b18d7358562d0b5ad8b1b1ac2b18b635856b16b7adac5b5ee5b164635ad6158c6b10d62d8d6b585631ac431ac2b18d6b10d6b9a843dcd6b16a (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) part58 (@gather _ _ _ _ _ 33 (by decide) (@sound 16 _ _ _ 0x56b5b16c6b58b2b1685ad8b2318d735856316c635cd615cd62d6f5b58b735ee5b164635ac5b5ee6b10a (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 16 _ _ _ 0x56b5b16c6b58b2b1685ad8b2318d735856316c635cd615cd62d6f5b58b735ee5b164635ac5b5ee6b10a (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0xa96a2ad4152d445a82b62c6a5b16352d8b1ad4b62c8b6b16c5918b52d8b2ad6c6b16562d48 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 12 _ _ _ 0xa96a2ad415ad6c5918d615ac5a96b631655b1656316b7adac5bdcb62c8c5a96b5b1645ad8c5956c58dac2ad48 (by decide +kernel)) (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part60 : Dead 9 4 0x880000014400000084000000000000000000000100000000c30000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 36 (by decide) part59 (@gather _ _ _ _ _ 35 (by decide) part57 (@gather _ _ _ _ _ 4 (by decide) part56 (close (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part61 : Dead 8 3 0x4400000084000000000000000000000000000000c30000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 35 (by decide) part60 (@gather _ _ _ _ _ 3 (by decide) part55 (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part62 : Dead 9 5 0x8000000580000008c0000000000000080000001c0000000430000000500000006 :=
  (@sound 19 _ _ _ 0x14a52a4954a4a1294a9254a52a4954a5a88a5a8ab52d8b2ad495ad8d62caa5ad8d62caa4a94b5114b5156c5956a5a92a5a8aa5a8a94294b5114b5156a5b1655a92b5b1ac595294adac5a54b5b1ac5952c5852b4ad485ad8d62caa5ad8d62caa42d6c6b1656b1685a18852d6c6b1656b1685a18852d0b4316a4a94b5114b5156c5956a5a92b5b1ac595294adac5a54b5b1ac5952c62c895a56a4296a2ad485ad8d62caa5ad8d62caa4296a2ad485b16542d0c5850a631645a90b42d085a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part63 : Dead 8 5 0x580000008c0000000000000080000000c0000000430000000500000006 :=
  (@visit _ _ _ 3 (by decide) (@gather _ _ _ _ _ 35 (by decide) part62 (@gather _ _ _ _ _ 5 (by decide) (@sound 17 _ _ _ 0x52941529524aa4ad45525285a8a95a8a94252a4956a2a92a4a50a4ad454ad455250b515495a8a95250842505 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part64 : Dead 9 4 0x81000001480000008c0000000000000000000000c0000000430000000500000106 :=
  (@sound 19 _ _ _ 0x14a5295248a5ad455a92a5ad4552d4552d4b62d4552d4952d455a92a5a96c5a8ac5a9296b12a4a58b4a5894b58b5248b50d6c5b1ac595ac5a98b6b18b5b9ac5b58b2b9ac6b9a56b16a5b16c6b16562dac62d6e6b16d62cab5b1ac5958c62d8b62d6c5b1656b1ac5a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part65 : Dead 9 4 0x82000001480000008c0000000000000000000000c0000000430000010500000006 :=
  (@sound 19 _ _ _ 0x294a52a4914b5a8ab5254b5a8aa5a8aa5a96c5a8aa5a92a5a8ab5254b52d8b5158b5252d625494b1694b1296b16a4914b50d6c5b1ac595ac5a98b62dac62d6e6b16d62cae6b1ae695ac5a96c5b1ac5958b62dac62d6e6b16d62cab5b1ac5958c62d8b62d6c5b1656b1ac5a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part66 : Dead 9 5 0x90000001480000008c0000000000000100000000c0000000430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 15 _ _ _ 0x152d4a0a96a1a94c6354b5adac5288a62caa62caa5a98b50d8b0ad8c5ad8b5b16b62c8b52d8b2b20f7360f7360f741ee6b0ab641ee6c1ee6c1ee83dcd6156a5b1655b16562d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 17 _ _ _ 0x152d435b1655ad4b62cac5a94e6b16a639aa5a88a5a86a5318d52d6b6b14a22d6b62cac5a96b5b1655ad6b5b1ac5958d615cd639ac62d49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 18 _ _ _ 0x152d435b1655ad4b62cac5a94e6b16a639aa5a88a5a9415ad6c5918d6158c6b16a62c2c635cd615cd62d8c6b9ac2b1ac2b16a5ad6c5918b0ad8c5ad8b5b16b62c8c6b0ab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 15 _ _ _ 0x2962caa531655258b2a98b2a94962d2c5952c595295a92c5952b4a92c5952b4a923 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 17 _ _ _ 0xa5294a92452d6a2ad4952d6a2a96a2a96a5b16a2a96a4a96a2ad4952d4b62d4562d494b5895252c5a52c4a5ac5a924 (by decide +kernel)) (@gather _ _ _ _ _ 0 (by decide) (@sound 17 _ _ _ 0xa5294a92452d6a2ad4952d6a2a96a2a96a5b16a2a96a4a96a2ad4952d4b62d4562d494b5895252c5a52c4a5ac5a924 (by decide +kernel)) (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part67 : Dead 8 4 0x480000008c0000000000000000000000c0000000430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 36 (by decide) part66 (@gather _ _ _ _ _ 33 (by decide) part65 (@gather _ _ _ _ _ 32 (by decide) part64 (@gather _ _ _ _ _ 4 (by decide) part63 (close (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part68 : Dead 9 5 0x100000004c00000094000000000000014000000080000000c30000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x2a52d4452d455b18c5956a5a90b5a88a5a88a42d6a1a90a52d8b5154a5b16a2a96a2ad4b62cab52d8b2a90c62c8b429684350c42d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 12 _ _ _ 0x15ad435b16562d485ad43521686214b42d8b2a10862d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0xad6a1ad8b2b16a42d6a2296a2290a5a88b6318b2b16a5b18c5956a42d8c62cab4318b52d8c62cab42d8b2ad0d62d49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 14 _ _ _ 0x54a5a88a5a8ab6318b2ad4b5216b5b1ac5950842d8c6b16852d6b6358b2a18c5910b42d49 (by decide +kernel)) (@gather _ _ _ _ _ 6 (by decide) (@sound 13 _ _ _ 0x5494a96a5252452d445b18c5958b52d8c62cab5254b5116a5a928 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0x14a94922949225492a9294a9492292952d4a4a48a5a8ab5256b50d4b511495ad435254b5154b51528 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 15 _ _ _ 0x29524aa5252d62d496b16a4912a4954a4a5ac5a92d62d49225492a9294a9492294b5116b5b1ac5958c6b16a5ad6c6b1655b1655a92b5a88b62cac5a92b5a86b62cac5a92a52d445ad445ad435b16552928 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 11 _ _ _ 0x52a4954a4a5ac5a92d62d49229492294b62d4552928 (by decide +kernel)) (close (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part69 : Dead 8 5 0x4c00000094000000000000004000000080000000c30000000500000006 :=
  (@visit _ _ _ 4 (by decide) (@gather _ _ _ _ _ 36 (by decide) part68 (@gather _ _ _ _ _ 5 (by decide) (@sound 18 _ _ _ 0xa5492a12a4952a4952a495494a509524a9429285210a4a1485250b52504 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part70 : Dead 9 5 0x10000000580000009400000000000001c000000080000000430000000500000006 :=
  (@sound 19 _ _ _ 0x14a52a4954a4a1294a9254a52a4954a5a86a5a8ab52d8b2ad495296a1a96a2ad8b2ad4b5256b6358b2a96b6358b2a92a5a8aa5a8a94294b50d4b5156a5b1655a92b5b1ac595294adac5a54b5b1ac5952c5852b4ad485296a1a96a2ad8b2ad4b5256b6358b2a5295b58b4a96b6358b2a58c58d2b4ad485ad8d62caa5ad8d62caa42d6c6b1656b1685a18852d6c6b1656b1685a18852d0b4316a4a96a2ad4852d455a90b5b1ac5954b5b1ac595485b16542d0c5850a631635a90b42d085a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part71 : Dead 8 5 0x580000009400000000000000c000000080000000430000000500000006 :=
  (@visit _ _ _ 4 (by decide) (@gather _ _ _ _ _ 36 (by decide) part70 (@gather _ _ _ _ _ 5 (by decide) (@sound 17 _ _ _ 0x52941529524aa4ad45525284a5492ad45525494a16a2a56a2a50a4ad455256a2a50b515495256a2a50842505 (by decide +kernel)) (close (by decide +kernel)))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part72 : Dead 9 6 0x100000006800000094000000800000014000000080000000430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 15 _ _ _ 0x15296a2b1655292a52d4462c8a4ad455a8ac5916a62cab531645258b2a58c5912b531654b1654b1655a58c5956b531654ad48 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 13 _ _ _ 0x5485214a5a8ac595485296a2b1655210862d4c5954b4316552d09 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0x2a52d445b1655254a5a8ac5954a4a96a2a96a2ad8b2ad4b62caa62cab5258b2a58c5912b531654ad4c5952c5952c59569631655ad48 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 14 _ _ _ 0xa94b5114c595485296a231655290c5a96b6358b2ad0c62c8852d8d62cab4318b22149 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 11 _ _ _ 0x54b515485216a2a90b51109 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 11 _ _ _ 0x54b515485216a2a90b51109 (by decide +kernel)) (@gather _ _ _ _ _ 6 (by decide) (@sound 12 _ _ _ 0xa96a2ad454a96a2ad454a96a2a96a2ad8b2ad4b62caa62cab5256a2ad4562c8b531655a98b22928 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0x294a94a49129529492294b5114c595495296a2b1655292a52d4562caa4a94b5118b22928 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 13 _ _ _ 0xa54a49529529255296a2298b2a92a52d445b1655254a5a8ac595495296a2b16552928 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 11 _ _ _ 0x14a54a495295294922d444a928 (by decide +kernel)) (close (by decide +kernel)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part73 : Dead 8 6 0x6800000094000000800000004000000080000000430000000500000006 :=
  (@visit _ _ _ 4 (by decide) (@gather _ _ _ _ _ 36 (by decide) part72 (@gather _ _ _ _ _ 7 (by decide) (@sound 11 _ _ _ 0x285a90b531655a90b421485258b2ad4b52104 (by decide +kernel)) (@gather _ _ _ _ _ 2 (by decide) (@sound 15 _ _ _ 0xa56a2a56a2a50b5152b51529421284ad454290a4ad4542d454256a2a14852504 (by decide +kernel)) (close (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part74 : Dead 9 5 0x810000014800000094000000000000004000000080000000430000000500000106 :=
  (@sound 22 _ _ _ 0x14a52a4914b5a8aa5a96c5a8aa5a8aa5a92a5a96c5a8ac5a92a5a8ab5252d625494b169625296b16a491295246a5a8a952d455252a4854b5156b529cd62d4e6b16a22d455296c5a8ab5b1ac5958b5254b5156b529cd62d4e6b16a2294a5a8ab5ad495a8aa52d8b5154a52d455294b62d4462cab62cab531655a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part75 : Dead 9 5 0x820000014800000094000000000000004000000080000000430000010500000006 :=
  (@sound 22 _ _ _ 0x294a52a4914b5a8ab5254b5a8aa5a96c5a8aa5a8aa5a92a5a96c5a8ac5a92a5a8ab5252d625494b169625296b16a4912a48d4b5152a5a8aa4a5490296a2ad6a539ac5a9cd62d445298b52d435ad8d62cac5a92a5a8ab5a94e6b16a7358b5114a52d455ad6a4a94c5a96a1a94a5a8aa5294b62d4462cab62cab531655a928 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part76 : Dead 9 5 0x880000014800000094000000000000004000000180000000430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 12 _ _ _ 0x2a5a8ab529415ad4a5a96a1ad8b1ad8b1b16a5ad6c6b1645b18c5918b52d8b2ad49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 15 _ _ _ 0x2b5a94b52d435ad8c631655b1656316b7b9ac5bdcd62c8c5a96c58d8d615ce6b16a5ad8c631655b1635b18c591ac2ad49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 14 _ _ _ 0xa96a2ad4a5056b5b18c5918d6158c6b16a5ad8c5956c5958c5adee6b16f7358b2316a5ad6c631645ad8c5956c58dac2ad49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 15 _ _ _ 0x295a8895a889524ab511295a889524aa5a8aa5a86a4a96a2a96b5a88a4a96a2a96a2ad4a4a96a1a96b5a88962d495a925 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 17 _ _ _ 0xa5294a92452d6a2ad4952d6a2a96a5b16a2a96a2a96a4a96a5b16a2b16a4a96a2ad494b5895252c5a5894a5ac5a924 (by decide +kernel)) (@gather _ _ _ _ _ 0 (by decide) (@sound 17 _ _ _ 0x5294a92452d6a2a96a5b16a2a96a2a96a4a96a5b16a2b16a4a96a2ad494b5895252c5a5894a5ac5a924 (by decide +kernel)) (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part77 : Dead 9 6 0xe00000014800000194000001000000004000000080000000430000000500000006 :=
  (@sound 20 _ _ _ 0x29529255296a2a98b2b1655316562c8a62c8a4a94b5154a5a8ac5954a62caa5254a5a8ac5958b2298b2b1655298b2292c5954c5958b2a98b2a92c5958b2a58b2258b2ad2a62cac5952c5958b2a52c5958b2a54c5958b2a58b2258b2ad2a62c894b1644a925 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part78 : Dead 9 6 0xa00000014800000094000001000000004000000080000000430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 13 _ _ _ 0x152d4a0a96a5058c5956b5b58b62c6d6156a63165631655a98c5956b5b1ac591ac2ad49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 14 _ _ _ 0x54a52d4c5a8aa5296a62d4552d4a0ad6c5916c6b5855a96b62c6c6b5855b16a5ad8b1b1ac2ad49 (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 11 _ _ _ 0x152d4a0ad6c58d8d6156a5ad8b1b16c6b5855a96b62c8c6b5855ad49 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 11 _ _ _ 0x54a52d4c5a8aa5294b62d445ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 11 _ _ _ 0x2a5296a62d455294b62d445ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 6 (by decide) part77 (@gather _ _ _ _ _ 3 (by decide) (@sound 15 _ _ _ 0x295a8895a889524ab511295a889524aa5a8aa5a86a4a96a2a96b5a88a4a96a2a96a2ad4a4a96a1a96b5a88962d495a925 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 10 _ _ _ 0xa5491a96a2a54b515494a920 (by decide +kernel)) (@gather _ _ _ _ _ 0 (by decide) (@sound 10 _ _ _ 0x14a5491a96a2a54b515494a921 (by decide +kernel)) (close (by decide +kernel))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part79 : Dead 8 5 0x4800000094000000000000004000000080000000430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 37 (by decide) part78 (@gather _ _ _ _ _ 35 (by decide) part76 (@gather _ _ _ _ _ 33 (by decide) part75 (@gather _ _ _ _ _ 32 (by decide) part74 (@gather _ _ _ _ _ 5 (by decide) part73 (@gather _ _ _ _ _ 4 (by decide) part71 (@gather _ _ _ _ _ 2 (by decide) part69 (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part80 : Dead 9 5 0x540000004800000184000000000000010000000080000001430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x15a8aa5296c5a8aa5316a5a86b5b1ac5954b5b1ac5954b5054b5156c5954b62caa52d4452d415b165635855b1ac2ad4b62c8c5856a5b1655b16562d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 15 _ _ _ 0x2a5a8ab5a94e6b16a7358b5114b5156b529cd62d4e6b16a2294a5a8ab5a94e6b16b7358a5114b5156c5954b62caa52d445ad8b2318c6b9ac2b5ae6b16c631ae6b0ac6b0ac5a96b5b163635856b16a5ad8b22d6b62c6b62c8c6b0ab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0x15294b5156b529cd62d6e6b14a22d6c6b16552d6c6b16552d415ad6c6316562d4b5ad8c62cab5ad6c6b1656358562d49 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 11 _ _ _ 0xa96a2ad6a539ac5a9cd62d445298b52d435ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 11 _ _ _ 0x54b5156b529cd62d4e6b16a22d455294b62d455ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 18 _ _ _ 0xa56a2a56a2a54922d454a56a2a54922d444a94a52d8b5154b50d495296c5a8aa5a8aa4ad445a88a5294b62d455296c5a8ab5292a5a86a5a8a962d495a924 (by decide +kernel)) (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part81 : Dead 10 4 0x108000002440000004800000184000000000000000000000280000001430000000500000006 :=
  (@sound 15 _ _ _ 0x152d455a82b5ad8b231ac2b58b52d6c62cab62cac62d6f5b58b7b96c5918b52d6b62c8b5b18b2ad8b1b5855a8eb5ad8b2b167635856b16d61d4b5b18b2ad8b2b18b5bd6d62dee5b16462d4b5ad8b2ad6c62c8b62c6c6b0ab5314d52d8a631ae6b0ac5318c635cd615aa62ce9 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part82 : Dead 11 5 0x20800000510000002440000004800000184000000000000020000000480000001430000000500000006 :=
  (@sound 21 _ _ _ 0x2b5b18b2ad6b6b16c5918d615675ad6b62c8c6b0ac6b0ac635cd6158c5b1ac2b58b635856b16c635cd615cd62d6f5b58b6b5cd7b96c5916c5958c5adeb6b16f72d8b22d8b1b18d7358562cec6b5ac29ce7635875b16c6b5ac2b5ac5b56e6b0ea (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part83 : Dead 10 5 0x110000002440000004800000184000000000000020000000080000001430000000500000006 :=
  (@visit _ _ _ 9 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 18 _ _ _ 0x56b631655ad6c58d6c591ac2ad4b5b1ac5956c5958b52d6b62d8d6b16562c2c635cd615cd6296c635cd615cd6296c635cd615cd6298b631ae6b0ac531ac2b58a6b167 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 16 _ _ _ 0x15ad6c58d6d62d8b2318d735855b18d735855b18d7358562ceb5ad8b1b1ac2b18b635856b16b7adac5b5ee5b164635ad6158c6b0ed62d8d6b585631ac3b1ac2b18d6b0ed6b9a73bdcd6b16a (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) part82 (@gather _ _ _ _ _ 33 (by decide) (@sound 16 _ _ _ 0x56b5b16c6b58b2b1675ad8b2318d735856316c635cd615cd62d6f5b58b735ee5b164635ac5b5ee6b0ea (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 16 _ _ _ 0x56b5b16c6b58b2b1675ad8b2318d735856316c635cd615cd62d6f5b58b735ee5b164635ac5b5ee6b0ea (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0xa96a2ad4152d445a82b62c6a5b16352d8b1ad4b62c8b6b16c5918b52d8b2ad6c6b16562d47 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) (@sound 12 _ _ _ 0xa96a2ad415ad6c5918d615ac5a96b631655b1656316b7adac5bdcb62c8c5a96b5b1645ad8c5956c58dac2ad47 (by decide +kernel)) (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part84 : Dead 9 4 0x440000004800000184000000000000000000000080000001430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 36 (by decide) part83 (@gather _ _ _ _ _ 35 (by decide) part81 (@gather _ _ _ _ _ 4 (by decide) part80 (close (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part85 : Dead 9 5 0x540000004800000184000000000000010000000080000001430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 17 _ _ _ 0x15a8aa5296c5a8aa5316a5a86b5b1ac5954b5b1ac5954b5054b5156c5954b62caa52d4452d415b165635855b1ac2ad4b62c8c5856a5b1655b16562d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 15 _ _ _ 0x2a5a8ab5a94e6b16a7358b5114b5156b529cd62d4e6b16a2294a5a8ab5a94e6b16b7358a5114b5156c5954b62caa52d445ad8b2318c6b9ac2b5ae6b16c631ae6b0ac6b0ac5a96b5b163635856b16a5ad8b22d6b62c6b62c8c6b0ab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 14 _ _ _ 0x15294b5156b529cd62d6e6b14a22d6c6b16552d6c6b16552d415ad6c6316562d4b5ad8c62cab5ad6c6b1656358562d49 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 11 _ _ _ 0xa96a2ad6a539ac5a9cd62d445298b52d435ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 11 _ _ _ 0x54b5156b529cd62d4e6b16a22d455294b62d455ad8d62cab62d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 18 _ _ _ 0xa56a2a56a2a54922d454a56a2a54922d444a94a52d8b5154b50d495296c5a8aa5a8aa4ad445a88a5294b62d455296c5a8ab5292a5a86a5a8a962d495a924 (by decide +kernel)) (close (by decide +kernel)))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part86 : Dead 9 6 0xf00000014800000184000001000000010000000080000000430000000500000006 :=
  (@sound 21 _ _ _ 0x54a48d4a5a86a52d435296b5b1ac5954b6358b2a92a52d4362cab62caa62caa5316562caa4a94b50d8b2b165531655316562caa5256c5958b2a96c5954c595494b1655b1654b16562ca95b16562ca95258b2a58b2a54c5956c5952c5952b5ad8d62cab4a98b2b1654b1654ad8d62cab4a923 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part87 : Dead 9 6 0x700000004800000184000001000000010000000080000000430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 15 _ _ _ 0x54a5a88a5296a2296a22d8b2294b62c8a5a8ac5858b6b5855a96b62cad6b0ab5a98b0b1ac22d49 (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 15 _ _ _ 0x15296a2a94a5a8aa5a8ab62caa52d8b2a96a2316162dac2ad4c5858d6156a5ad8b2b5855ad49 (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 16 _ _ _ 0x152d4352d4352d455b1655296c5954b5114b5116c5914a5b16452d455ad8c5956b631645a96b631655b58b62c8c6b0ab52d6c62c8b5b1ac595ac2ad49 (by decide +kernel)) (@gather _ _ _ _ _ 33 (by decide) (@sound 10 _ _ _ 0x54b50d4a52d455294b5116c58d49 (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 9 _ _ _ 0x152d435296a2a94b5116c58d49 (by decide +kernel)) (@gather _ _ _ _ _ 8 (by decide) part86 (@gather _ _ _ _ _ 2 (by decide) (@sound 17 _ _ _ 0xa56a2a56a2a5491ad454a56a2a5491ad434a96a2294a52d8b5154952d455296c5a8aa4a96a2296a2a56a1ad435294a5b16a2a94b62d455a94962d495a923 (by decide +kernel)) (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part88 : Dead 10 5 0x18000000d00000014800000184000000000000030000000280000000430000000500000006 :=
  (@sound 22 _ _ _ 0x54a5a86b5b1ac5956b6358b2ad6a5ad8d62cad62d4b5b1ac595ac5a94e6b16a529cd62d44529cd52dcd62941631645b1656316b7adac5bdcb62c8c6b585635ac2b5cd2b58d734ad635cd2b5cd2b9ac5a98c5918d615ee6bdcd6b16a63163635857b9af735ac5a98c5918c5918c58d6b62c8e6b1cd62d49 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part89 : Dead 11 5 0x20400000410000000d00000014800000184000000000000030000000080000004430000000500000006 :=
  (@sound 15 _ _ _ 0xb18b1ad8b2b18b5bd6d62dee5b164635ac2b1ad615cd62d2c5858d615ac5a58c5918c5916c5912b62cac62d6f5b58b7b96c5916c5918c6b9ac2b16963585631ac5b1ad6158d6b0ad734ad635cd2b58d734ad734ae6b16c635cd6158b6b12a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part90 : Dead 10 5 0x10000000d00000014800000184000000000000030000000080000000430000000500000006 :=
  (@visit _ _ _ 9 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 14 _ _ _ 0x163164631645b1644b18b2318b22d8b2258b0b18b1a56b62c8b62cac6b585635855b1ad6158c635cd6156c6b0ab4ad6c5916c5958d6b0ac635cd6156c6b585635855b1ac2ad2c4a5cd625cd625c94b5c94b5296b16a (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 12 _ _ _ 0x2c5858d615ac5a58c58d8d615ee6bdcd6b16962c2c62c69635854b1ac2a5ac7b9af735ac6a56a (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 15 _ _ _ 0x2c62c6b62cac62d6f5b58b7b96c5918d6b0ac6b5857358b4b18b1b1ac2bdcd7b9ad62d2c62c8c62c8b62c895b1656316b7b9ac5bdcd62c8b62c8c631ae6b0af735ee6b169635ac2b18c6b9ac2a58d6b0ac6b0a97b9af735ce6b16a (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) part89 (@gather _ _ _ _ _ 8 (by decide) (@sound 16 _ _ _ 0xad6c6b16552d6c6b1655316b5288b62cac62d6f5b58b7b96c5916c5918c6b9ac2b16a5b1656316b7adac5bdcb62c8b62c8c631ae6b0af735ee6b16a5b1645b16462d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 17 _ _ _ 0x54b5282a539aa5b9ac5282b5b1ac5954b5b1ac5954c5ad4a2318b1b1615b1645318b1b18b1ad8b2298b0b18b1a96c5956c59549 (by decide +kernel)) (@gather _ _ _ _ _ 3 (by decide) part88 (@gather _ _ _ _ _ 2 (by decide) (@sound 22 _ _ _ 0x2a52d435ad8d62cab5b1ac5956b52d6c6b1656b16a5ad8d62cad62d4a7358b5294e6b16a2296a5058c5918d6158c6b16a631645b1656316b7b9ac5bdcd62c8c6b585635ac2b9ac5a98b0b1ac2b58b5318b2318b231615ad8b22d49 (by decide +kernel)) (close (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part91 : Dead 9 5 0xd00000014800000184000000000000010000000080000000430000000500000006 :=
  (@visit _ _ _ 4 (by decide) (@gather _ _ _ _ _ 36 (by decide) part90 (@gather _ _ _ _ _ 5 (by decide) (@sound 19 _ _ _ 0xa529524a94a5492a94b50d4b5154b62caa5254a5a86a5a8ab62caa5292a5a8aa5a8a95b16552d8b2a92b62ca94ad8b2a54b62ca94ad8b2a5494a924 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 10 _ _ _ 0x5294a925529494a5496b16a52dac5a524 (by decide +kernel)) (close (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part92 : Dead 10 5 0x101000002500000004800000184000000000000010000000080000000430000000500000206 :=
  (@sound 22 _ _ _ 0x15296a22d6c6b1655ad4b5b1ac595ac5a94e5316a6b1cd52d445296a2ad6b51d4b5116c5b1ac595ac5a98b6b18b62d6e6b16d62cae6b1ae695ac5a96c5b1ac5958b6b18b62d6e6b16d62cac6316c5b16b62d8b2ad6c6b1656b1ac5a8eb5154a52d8b5154a5a86a5294b62d455b16c6b1655ad8d62cab52d8b6358b2ad475ad8d62cab62ceb5b164631ae6b0ac62d8c6b9ac2b9ac5adeb6b16e6bdcb62c8c6b5876bdcd62d4b5b1ac5956c59d6b5ad8d62cab62ced61dac3b58b6b0ed62d49 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part93 : Dead 10 5 0x102000002500000004800000184000000000000010000000080000000430000020500000006 :=
  (@sound 22 _ _ _ 0xa94b5116b6358b2ad6a5ad8d62cad62d4a7298b5358e6a96a2294a5a8ab5ad4752d445b16c6b1656b16a62dac62d8b5b9ac5b58b2b9ac6b9a56b16a5b16c6b16562dac62d8b5b9ac5b58b2b18c5b16c5ad8b62cab5b1ac595ac6b16a3a94c5a96a2294a5a86a5294b62d455b16c6b1655ad8d62cab52d8b6358b2ad475ad8d62cab62ceb5b164631ae6b0ac62d8c6b9ac2b9ac5adeb6b16e6bdcb62c8c6b5876bdcd62d4b5b1ac5956c59d6b5ad8d62cab62ced61dac3b58b6b0ed62d49 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part94 : Dead 10 5 0x108000002500000004c00000184000000000000010000000280000000c30000000500000006 :=
  (@sound 21 _ _ _ 0x54a5a88b5b1ac5956b52d6c6b1656b16a5394c5a9ac7354b5114a5a88b5b1ac5956b52d6c6b1656b16a5394c5a9ac7354b5116a1ad8b2ad6a5b16562d4a7298b531cd52d4452d455b16552d8b2a94b50d6b62c6c631ae6b0ad6b9ac5b18c6b9ac2b1ac2b16a5ad6c5918d615ac5a96b62c6b5ad8b22d8c5ad8b5b16b62c8c6b0ab62d49 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part95 : Dead 10 5 0x108000002500000004800000184000000000000010000000280000000430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 16 _ _ _ 0x56c5918c6b9ac2ad8c6b9ac2ad2b5b16362dac2ad2b62c8b5b165635856b0ab635855b5856b0ab4b12b6256c4b12c6b0ad6152c4b52b6b0a96b5854b16a (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 18 _ _ _ 0xad6c5918c7b9ac7b9ac6c1ee83dce6b0b07ba0f739ac5b18f7358f7358d83dd07b9cd6158d6158b4ad6c58d8b6b0ab4b18f7358f7358d83dd07b9cd615294b20f741ee735895b18f7358f7358d83dd07b9cd6158d6158b6b0ab6b12a (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 18 _ _ _ 0x56b62c8c63dcd63dcd6360f741ee7358583dd07b9cd62d8c7b9ac7b9ac6c1ee83dce6b0ac6b0ac5a56c5918c6b9ac2ad8c6b9ac2ad2c4b1ac2b5897258b6258d615896b16a (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 13 _ _ _ 0x15296a2a94a5a8aa52d4562caa62cab5296a2316162dac2ad4c5858d6156a5ad8b2b5855ad49 (by decide +kernel)) (@gather _ _ _ _ _ 2 (by decide) part94 (close (by decide +kernel))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part96 : Dead 10 6 0x130000002500000004800000184000002000000030000000080000000430000000500000006 :=
  (@sound 19 _ _ _ 0x2b5b1ac5954b5b1ac5954b5054b5118b2294c5914b5156b6358b2a96b6358b2a98b5a94462dac62d8b5b9ac5b58b2b18d735855a98b6b18b62d6e6b16d62cac635cd6156a62dac62d8b5b9ac5b58b2b16d6316c5adcd62dac5956c58d6d62d8b2316a5b163631ae6b0ab631ae6b0ab52d8b2ad8b0ad47 (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part97 : Dead 10 5 0x110000002500000004800000184000000000000030000000080000000430000000500000006 :=
  (@visit _ _ _ 9 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 18 _ _ _ 0x56b5b18c5958c5916c5918d6b58559d6c5916c5918b62d8b3ad6c58d8d6156c6b0ac5ad8b23585631ac3b18d7358561dac5b1ac2b5cd2b58d734ad635cd2b5cd2b9ac3b16a (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) (@sound 16 _ _ _ 0x2b5b18b2ad8b2b18b5bd6d62dee5b16462ceb62c8b62c8c5b16c59d6c58d8d6158c5b1ac2b58b5bd6d62daf72d8b231ad6b0a7635856b0ed639a75b1ad6b0a76318d735853bdcd7b9ae6b16a (by decide +kernel)) (@gather _ _ _ _ _ 34 (by decide) (@sound 16 _ _ _ 0x56b631655b1656316b7adac5bdcb62c8c59d6b5b18c5958c5916c5918d6b58559d8769d6c3b18c635cd6158c6b9ac2b0ed3b16a (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) part96 (@gather _ _ _ _ _ 3 (by decide) (@sound 18 _ _ _ 0x15a86b62cab5a96c5958b529ca62d4c7354b5114a5a8ac5954c5956a52d445b164635856b16a5ad8b1b18f7358f7358d83dd07b9cd6160f741ee7358b631ee6b1ee6b1b07ba0f739ac2b1ac2b16a5b1645ad8b1ad8b22d6c6b0ab62d47 (by decide +kernel)) (@gather _ _ _ _ _ 1 (by decide) (@sound 16 _ _ _ 0x2a5a88b62d8d62cad62d4c5b58c5b16b7358b6b1657358d734ad62d4b62d8d62cac5b58c5b16b7358b6b1656318b62d8b5b16c5956b6358b2b58d62d47 (by decide +kernel)) (@gather _ _ _ _ _ 0 (by decide) (@sound 16 _ _ _ 0x2a5a88b62d8d62cad62d4c5b58c5b16b7358b6b1657358d734ad62d4b62d8d62cac5b58c5b16b7358b6b1656318b62d8b5b16c5956b6358b2b58d62d47 (by decide +kernel)) (close (by decide +kernel))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part98 : Dead 11 6 0x8800000120000002500000044800000184000002000000010000000480000000430000000500000006 :=
  (@sound 22 _ _ _ 0x2b62d8d62cac5b58c5b16b7358b6b1656318b62d8b5b16c5956b6358b2b58d62d2b62d8d62cac5b58c5b16b7358b6b1656318b62d8b5b16c5956b6358b2b58d62d2b5b1645b1635b1645ad8d6156c5a56c5956c585695ad8b231ac2ad8d6158b5b1636258c631ae6b0ac5b12c6b0ac635ac4b52e6b16a (by decide +kernel))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part99 : Dead 10 6 0x120000002500000004800000184000002000000010000000080000000430000000500000006 :=
  (@visit _ _ _ 7 (by decide) (@gather _ _ _ _ _ 37 (by decide) (@sound 16 _ _ _ 0x56c5956c585695ad8b2b5855ad2b5b1655b1656b0ac6b08b6b0ad6156c6b08b4ad6c585ac2b1ac22d8b6ad2d615296b0ad6152d615896b18b635844a56a (by decide +kernel)) (@gather _ _ _ _ _ 36 (by decide) (@sound 18 _ _ _ 0xad6b4ad6b4ad6c5916c58d6c5916b635855b1695ad8b2b5855ad2c635cd6158d615896b0a96b16c635cd6158d615896a58b6b0a96b0ad6152d6b0a94b16a (by decide +kernel)) (@gather _ _ _ _ _ 35 (by decide) part98 (@gather _ _ _ _ _ 33 (by decide) (@sound 19 _ _ _ 0x56c5b1ac5958b6b18b62d6e6b16d62cac6316c5b16b62d8b2ad6c6b1656b1ac5a56b5a56b5ad8d62cac635cd615cd6256a (by decide +kernel)) (@gather _ _ _ _ _ 32 (by decide) (@sound 19 _ _ _ 0x56c5b1ac5958b6b18b62d6e6b16d62cac6316c5b16b62d8b2ad6c6b1656b1ac5a56b5a56b5ad8d62cac635cd615cd6256a (by decide +kernel)) (@gather _ _ _ _ _ 8 (by decide) (@sound 16 _ _ _ 0x15294a5b16a2a94a52d8b5156b6358b2a96b6358b2a98b5a9445ad8b1ad8b2b1ac2ad8d6b0ac635cd6156c6b0ac6b5855a96b62c6b62cac6b585631ae6b0ab635855b1ad6158d6156a5b1655b16562d49 (by decide +kernel)) (@gather _ _ _ _ _ 5 (by decide) (@sound 14 _ _ _ 0x15296a1a94a5a86a5a88c5914a62c8a5a8ac5858b6b5855a96b62cad6b0ab5a98b0b1ac22d49 (by decide +kernel)) (@gather _ _ _ _ _ 2 (by decide) (@sound 17 _ _ _ 0x56a2a94a5b16a2a94c5a96a2296a2ad8b2a96c5954a5a86b5b1ac5954b5b1ac5954b5054b5056c5958d6156c6b0ab531615b18b5b16b62d6c5916a5b1655b16562d49 (by decide +kernel)) (close (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part100 : Dead 9 5 0x500000004800000184000000000000010000000080000000430000000500000006 :=
  (@visit _ _ _ 8 (by decide) (@gather _ _ _ _ _ 37 (by decide) part99 (@gather _ _ _ _ _ 36 (by decide) part97 (@gather _ _ _ _ _ 35 (by decide) part95 (@gather _ _ _ _ _ 33 (by decide) part93 (@gather _ _ _ _ _ 32 (by decide) part92 (@gather _ _ _ _ _ 7 (by decide) part91 (@gather _ _ _ _ _ 5 (by decide) part87 (@gather _ _ _ _ _ 2 (by decide) part85 (close (by decide +kernel)))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part101 : Dead 8 4 0x4800000084000000000000000000000080000000430000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 36 (by decide) part100 (@gather _ _ _ _ _ 34 (by decide) part84 (@gather _ _ _ _ _ 4 (by decide) part79 (@gather _ _ _ _ _ 3 (by decide) part67 (close (by decide +kernel)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part102 : Dead 7 3 0x4000000000000000000000000000000430000000500000006 :=
  (@visit _ _ _ 6 (by decide) (@gather _ _ _ _ _ 35 (by decide) part101 (@gather _ _ _ _ _ 34 (by decide) part61 (@gather _ _ _ _ _ 3 (by decide) part50 (close (by decide +kernel))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem part103 : Dead 6 3 0x30000000500000006 :=
  (@visit _ _ _ 2 (by decide) (@gather _ _ _ _ _ 34 (by decide) part102 (@gather _ _ _ _ _ 3 (by decide) part24 (close (by decide +kernel)))))
theorem ready : Dead 6 3 0x30000000500000006 := part103
end DomSix

open SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H2_R2_H1_R1.H1 := by
  intro n G inst deg D six dom a b c ha hb hc ab bc ca
  exact DomSix.triStart DomSix.ready G deg D six dom a b c ha hb hc ab bc ca
