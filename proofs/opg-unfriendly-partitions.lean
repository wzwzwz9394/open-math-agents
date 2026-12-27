import OMAStatements.S_opg_unfriendly_partitions

namespace Net
inductive Bank | t (k : ℕ) | r (k : ℕ) (s : Bool) | a (k : ℕ) (s b : Bool) | u (i k : ℕ) (b : Bool) | h (i k p : ℕ) (b : Bool) deriving DecidableEq,Countable
open Bank
def cap : ℕ → ℕ | 0 => 2 | k+1 => 100*((k+1)*cap k+1)^2
def m (k : ℕ) := k*cap k+1
def out (i : ℕ) : ℕ → ℕ | 0 => 0 | k+1 => if i=k then 5*m k else cap k+1
def leaves : ℕ → ℕ | 0 => 0 | k+1 => 6*m k+1
lemma cap_even (k) : cap k % 2 = 0 := by cases k <;> simp [cap,Nat.mul_mod]
lemma stepcap (k) : (5*m k) * (6*m k+2) + 10*m k + 2 < cap (k+1) := by
  simp only [cap,m,Nat.succ_mul]; nlinarith [Nat.zero_le (k*cap k),Nat.zero_le (cap k)]
lemma cap_le_m {k} (hk : 0 < k) : cap k + 1 ≤ m k := by unfold m; cases k <;> simp_all [Nat.succ_mul]
lemma cap_inc (k) : cap k < cap (k+1) := by
  rcases Nat.eq_zero_or_pos k with rfl|h
  · decide
  · have := cap_le_m h; have := stepcap k; omega
lemma cap_mono : Monotone cap := monotone_nat_of_le_succ fun k => (cap_inc k).le
lemma m_mono : Monotone m := fun _ _ h => Nat.add_le_add_right (Nat.mul_le_mul h (cap_mono h)) _
lemma cell_sizes {i k} (h : i < k) : 0 < out i k ∧ 0 < leaves k ∧ out i k * (leaves k+1) ≤ cap k ∧ 8*m i+1 < cap k ∧ leaves k < cap k := by
  cases k with
  | zero => omega
  | succ k =>
    have h' := m_mono (show i ≤ k by omega); have p := stepcap k
    have pm : 0 < m k := Nat.zero_lt_succ _
    simp only [out,leaves, Nat.add_assoc, Nat.reduceAdd]
    split_ifs with e
    · omega
    · have sm := cap_le_m (show 0 < k by omega)
      have := Nat.mul_le_mul_right (6*m k+2) (show cap k + 1 ≤ 5*m k by omega); omega
lemma odd_input {i k} (h : i<k) : (out i k * (leaves k+1) + out i (k+1)) % 2 = 1 := by
  cases k with
  | zero => omega
  | succ k =>
    have ht : out i (k+1+1) = cap (k+1)+1 := if_neg (by omega)
    rw [ht,Nat.add_mod,Nat.mul_mod]; simp [leaves, Nat.add_mod, Nat.mul_mod, cap_even]
def size : Bank → ℕ | .t k => 8*m k | .r k s => (if s then 6 else 4)*m k | .a k s _ => (if s then 3 else 2)*m k | .u i k _ => if i<k then cap k else 0 | .h i k p s => if i<k ∧ p<out i k then (if s then leaves k else 1) else 0
def valid : Bank → Prop | .u i k _ => i<k | .h i k p _ => i<k ∧ p<out i k | _ => True
lemma valid_v {g} (j : Fin (size g)) : valid g := by
  cases g <;> simp [valid] <;> by_contra hh <;> have hj := j.isLt <;> simp_all [size] <;> split_ifs at hj <;> omega
def users (k : ℕ) (b : Bool) := (List.range k).map fun i => u i k b
def stars (i k : ℕ) (b : Bool) := (List.range (out i k)).map fun p => h i k p b
def switches (i k : ℕ) := [u i k false,u i k true]
def lefts (i k : ℕ) := if k=i+1 then [r i true] else switches i (k-1)
def nb : Bank → List Bank
  | .t _ => []
  | .r k true => stars k (k+1) false ++ [r k false] ++ users k true
  | .r k false => [r k true,a k false false,a k false true] ++ users k false
  | .a k false b => [t k,r k false,a k true b] ++ users k false
  | .a k true b => [a k false b] ++ users k true
  | .u i k b => stars i k false ++ stars i k true ++ stars i (k+1) false ++ [r k b,a k b false,a k b true]
  | .h i k p true => [t i,h i k p false] ++ switches i k
  | .h i k p false => lefts i k ++ [h i k p true] ++ switches i k
@[simp] lemma mem_users {k b g} : g ∈ users k b ↔ ∃ i < k, g = u i k b := by simp [users,eq_comm]
@[simp] lemma mem_stars {i k b g} : g ∈ stars i k b ↔ ∃ p < out i k, g = h i k p b := by simp [stars,eq_comm]
@[simp] lemma users_nd (k b) : (users k b).Nodup := List.Nodup.map (by intro i j e; simpa using e : Function.Injective (fun i => u i k b)) List.nodup_range
@[simp] lemma stars_nd (i k b) : (stars i k b).Nodup := List.Nodup.map (by intro p q e; simpa using e : Function.Injective (fun p => h i k p b)) List.nodup_range
set_option maxHeartbeats 2000000 in
lemma nb_nd {g} (v : valid g) : (nb g).Nodup := by
  cases g <;> repeat' cases_type Bool
  all_goals simp_all [valid,nb,switches,lefts,List.nodup_append]
  all_goals try split_ifs
  all_goals (try simp_all [switches,List.nodup_append]) <;> grind

def Raw : Bank → Bank → Prop
  | .t i, .a k s _ => i=k ∧ s=false
  | .t i, .h j _ _ b => i=j ∧ b=true
  | .t _, _ => False
  | x,y => y∈nb x
def Rel (x y : Bank) := Raw x y ∧ Raw y x ∧ x ≠ y
abbrev V := Σ g, Fin (size g)
instance : Infinite V := Infinite.of_injective (fun k : ℕ => (⟨t k, ⟨0, by simp [size,m]⟩⟩ : V)) (by
  intro a b e
  exact Bank.t.inj (congrArg Sigma.fst e))
def graph : SimpleGraph V where
  Adj x y := Rel x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,Ne.symm h.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2 rfl⟩
set_option maxHeartbeats 4000000 in
lemma rel_correct {x y : Bank} (hx : valid x) (hy : valid y) : Rel x y ↔ Raw x y := by
  refine ⟨And.left,fun hxy => ⟨hxy,?_⟩⟩
  cases x <;> cases y <;> repeat' cases_type Bool
  all_goals simp_all [Raw,nb,lefts,switches,valid] <;> split_ifs at * <;> grind

def sum (f : Bank → ℤ) (l : List Bank) : ℤ := (l.map f).sum
def w (b : Bank) : ℤ := size b
@[simp] lemma sa (f) (a b : List Bank) : sum f (a++b) = sum f a + sum f b := by simp [sum]
@[simp] lemma sc (f a b) : sum f (a::b) = f a + sum f b := rfl
@[simp] lemma sn (f) : sum f [] = 0 := rfl
lemma sum_const {f : Bank → ℤ} {l : List Bank} {n : ℤ} (h : ∀ x∈l, f x = n) : sum f l = l.length*n := by
  induction l with
  | nil => simp
  | cons x l ih => rw [sc,h _ (by simp),ih (by aesop)]; simp; ring
@[simp] lemma wu (k b) : sum w (users k b) = m k - (1:ℤ) := by
  rw [sum_const (n := (cap k : ℤ))]; simp [users,m]; intro g hg; obtain ⟨i,hi,rfl⟩ := mem_users.mp hg; simp [w,size,hi]
lemma ws {i k} (hi : i<k) (b) : sum w (stars i k b) = (out i k : ℤ) * (if b then (leaves k : ℤ) else 1) := by
  rw [sum_const (n := if b then (leaves k : ℤ) else 1)]; simp [stars]; intro g hg; obtain ⟨p,hp,rfl⟩ := mem_stars.mp hg; cases b <;> simp [w,size,hi,hp]

def Force (n x y : ℤ) : Prop := (0 < y → x = -n) ∧ (y < 0 → x = n)
def pol (s : Bool) (n : ℤ) := if s then n else -n
def Mono (x : Bank → ℤ) (l : List Bank) (b : Bool) := ∀ g∈l, x g = pol b (w g)
lemma mono_sum {x l b} (h : Mono x l b) : sum x l = pol b (sum w l) := by
  induction l with
  | nil => cases b <;> simp [pol]
  | cons g l ih => have hh := h g (by simp); have hd := ih (fun g hg => h _ (by simp [hg])); cases b <;> simp_all [pol] <;> omega
structure Play where
  x : Bank → ℤ
  bound : ∀ l, -(sum w l) ≤ sum x l ∧ sum x l ≤ sum w l
  nz : ∀ l, sum w l % 2 = 1 → sum x l ≠ 0
  law : ∀ g, valid g → (∀ i, g ≠ t i) → Force (w g) (x g) (sum x (nb g))
  term : ∀ i b, (∀ k, i<k → Mono x (stars i k true) b) → x (t i) = pol (!b) (w (t i))
lemma Play.one (p : Play) (g) : -w g ≤ p.x g ∧ p.x g ≤ w g := by simpa using p.bound [g]

def Good {V : Type} (G : SimpleGraph V) (c : V → Bool) := ∀ v,
  Cardinal.mk {w : V // G.Adj v w ∧ c w = c v} ≤ Cardinal.mk {w : V // G.Adj v w ∧ c w ≠ c v}
def votes (c : V → Bool) (b : Bank) := (Finset.univ.filter fun j : Fin (size b) => c ⟨b,j⟩).card
def mass (c : V → Bool) (b : Bank) : ℤ := 2 * (votes c b : ℤ) - w b
lemma mass_bound (c : V → Bool) (b) : -w b ≤ mass c b ∧ mass c b ≤ w b := by
  have h : votes c b ≤ size b := by simpa [votes] using (Finset.card_filter_le Finset.univ (fun j : Fin (size b) => c ⟨b,j⟩ = true))
  unfold mass w; omega
lemma mass_const (c : V → Bool) (b) (s : Bool) (h : ∀ j, c ⟨b,j⟩ = s) : mass c b = pol s (w b) := by cases s <;> simp [mass,votes,h,w,pol] <;> omega
lemma const_mass (c : V → Bool) (b) (s : Bool) (h : mass c b = pol s (w b)) : ∀ j, c ⟨b,j⟩ = s := by
  let t := Finset.univ.filter fun j : Fin (size b) => c ⟨b,j⟩
  have he : votes c b = t.card := rfl
  unfold mass pol w at h
  cases s <;> simp only [Bool.false_eq_true, if_false, if_true] at h
  · have ht' := Finset.card_eq_zero.mp (show t.card = 0 by omega)
    intro j; by_contra hn
    have hj : j ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using hn⟩
    simpa [ht'] using hj
  · have ht : t = Finset.univ := Finset.eq_univ_of_card t (by simpa using (show t.card = size b by omega))
    intro j; have hj : j ∈ t := ht ▸ Finset.mem_univ _; exact (Finset.mem_filter.mp hj).2
lemma sum_dedup (l : List Bank) (f : Bank → ℤ) (hl : l.Nodup) : ∑ g ∈ l.toFinset, f g = sum f l := by
  induction l with | nil => simp | cons a l ih => simp_all
lemma local_force (c : V → Bool) (good : Good graph c) (b : Bank) (hb : valid b) (nt : ∀ i,b ≠ t i) : Force (w b) (mass c b) (sum (mass c) (nb b)) := by
  classical
  let s := (nb b).toFinset
  have mem (j : Fin (size b)) (y : V) : graph.Adj ⟨b,j⟩ y ↔ y.1 ∈ s := by
    change Rel b y.1 ↔ _
    rw [rel_correct hb (valid_v y.2)]; cases b <;> simp_all [s,Raw]
  let t := s.sigma fun a => (Finset.univ : Finset (Fin (size a)))
  let a := t.filter fun v => c v
  let d := t.filter fun v => !(c v)
  have cover : ∀ w, w ∈ t ↔ w.1 ∈ s := by simp [t]
  have ac : a = s.sigma (fun k => Finset.univ.filter fun j : Fin (size k) => c ⟨k,j⟩) := by ext w; simp [a,cover]
  have za : a.card = ∑ k ∈ s, votes c k := by rw [ac,Finset.card_sigma]; rfl
  have zt : t.card = ∑ k ∈ s, size k := by simp [t]
  have split : a.card + d.card = t.card := by simpa [a,d] using Finset.card_filter_add_card_filter_not (s := t) (fun v => c v = true)
  have eq : sum (mass c) (nb b) = (a.card : ℤ) - d.card := by
    rw [← sum_dedup _ _ (nb_nd hb)]; change (∑ k ∈ s, mass c k) = _
    simp only [mass,w, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← za, ← zt]; omega
  have counts (j : Fin (size b)) (p : Bool → Prop) [DecidablePred p] :
      Cardinal.mk {w : V // graph.Adj ⟨b,j⟩ w ∧ p (c w)} = ((t.filter fun w => p (c w)).card : Cardinal) := by
    let e : {w : V // graph.Adj ⟨b,j⟩ w ∧ p (c w)} ≃ ↥(t.filter fun w => p (c w)) := Equiv.subtypeEquivRight fun _ => by simp [cover,mem]
    rw [Cardinal.mk_congr e, Cardinal.mk_fintype, Fintype.card_coe]
  have minority (j : Fin (size b)) : if c ⟨b,j⟩ then a.card ≤ d.card else d.card ≤ a.card := by
    have hh := good (⟨b,j⟩ : V)
    rw [counts j (· = c ⟨b,j⟩), counts j (· ≠ c ⟨b,j⟩)] at hh
    cases e : c ⟨b,j⟩ <;> simpa [e,a,d] using hh
  rw [eq]; constructor
  · intro h; apply mass_const c b false; intro j; have hj := minority j; cases e : c ⟨b,j⟩ <;> simp [e] at hj ⊢; omega
  · intro h; apply mass_const c b true; intro j; have hj := minority j; cases e : c ⟨b,j⟩ <;> simp [e] at hj ⊢; omega
lemma infinite_force {c : V → Bool} (good : Good graph c) {v : V} {b : Bool}
    (read : ℕ ↪ V) (hr : ∀ i, graph.Adj v (read i) ∧ c (read i) = b)
    (s : Finset V) (hs : ∀ w, graph.Adj v w → c w ≠ b → w ∈ s) : c v ≠ b := by
  intro e
  let S := {w : V // graph.Adj v w ∧ c w = c v}
  let D := {w : V // graph.Adj v w ∧ c w ≠ c v}
  have : Finite D := Finite.of_injective (fun w : D => (⟨w.val,hs w.val w.property.1 (e ▸ w.property.2)⟩ : ↥s)) (by intro x y h; exact Subtype.ext (congrArg (fun t : ↥s => t.val) h))
  have : Infinite S := Infinite.of_injective (fun i : ℕ => (⟨read i,(hr i).1,(hr i).2.trans e.symm⟩ : S)) (by intro x y h; exact read.injective (congrArg Subtype.val h))
  have : Finite S := Cardinal.lt_aleph0_iff_finite.mp (lt_of_le_of_lt (good v) (Cardinal.lt_aleph0_iff_finite.mpr (inferInstance : Finite D)))
  exact not_finite S
lemma realize (c : V → Bool) (good : Good graph c) : Nonempty Play := by
  refine ⟨⟨mass c,?_,?_,local_force c good,?_⟩⟩
  · intro l; induction l with | nil => simp | cons g l ih => have := mass_bound c g; simp; omega
  · intro l; have he : sum (mass c) l = 2*sum (fun g => (votes c g : ℤ)) l - sum w l := by
      induction l with | nil => simp | cons g l ih => simp [mass,ih]; ring
    omega
  · intro i b readers; apply mass_const; intro j; classical
    have all k (hk : i<k) p (hp : p<out i k) := const_mass c _ _ (readers _ hk (h i k p true) (mem_stars.mpr ⟨p,hp,rfl⟩))
    let k (n : ℕ) := i+n+1
    have hk n : i < k n := by dsimp [k]; omega
    let z (n) : Fin (size (h i (k n) 0 true)) := ⟨0,by simp [size,hk n,(cell_sizes (hk n)).1,(cell_sizes (hk n)).2.1]⟩
    let r : ℕ ↪ V := ⟨fun n => ⟨h i (k n) 0 true,z n⟩,by
      intro a b e; have he := congrArg Sigma.fst e; change h i (i+a+1) 0 true = h i (i+b+1) 0 true at he; simpa using he⟩
    have hr n : graph.Adj ⟨t i,j⟩ (r n) ∧ c (r n) = b := ⟨(rel_correct (x:=t i) trivial (valid_v (z n))).2 ⟨rfl,rfl⟩,all _ (hk n) _ (cell_sizes (hk n)).1 _⟩
    let exc := ([a i false false,a i false true].toFinset).sigma fun g => (Finset.univ : Finset (Fin (size g)))
    have hh := infinite_force good r hr exc (by
      rintro ⟨g,l⟩ ha hc; have vr := valid_v l; have hx : Raw (t i) g := ha.1
      cases g with
      | a n s d => obtain ⟨rfl,rfl⟩ := hx; cases d <;> simp [exc]
      | h j k p s => obtain ⟨rfl,rfl⟩ := hx; exact False.elim (hc (all _ vr.1 _ vr.2 l))
      | _ => exact hx.elim)
    cases b <;> simpa using hh

structure Column (m : ℤ) where
  (term ref inv a a' b b' u v head : ℤ)
  pos : 1 ≤ m
  ub : -(m-1) ≤ u ∧ u ≤ m-1
  vb : -(m-1) ≤ v ∧ v ≤ m-1
  rb : -(4*m) ≤ ref ∧ ref ≤ 4*m
  ab : -(2*m) ≤ a ∧ a ≤ 2*m
  bb : -(2*m) ≤ b ∧ b ≤ 2*m
  ifo : Force (6*m) inv (head + ref + v)
  rf : Force (4*m) ref (inv + a + b + u)
  af : Force (2*m) a (term + ref + a' + u)
  bf : Force (2*m) b (term + ref + b' + u)
  apf : Force (3*m) a' (a+v)
  bpf : Force (3*m) b' (b+v)
  inz : head + ref + v ≠ 0
  anz : term + ref + a' + u ≠ 0
  bnz : term + ref + b' + u ≠ 0

def col (p : Play) (k : ℕ) : Column (m k) := by
  let x := p.x
  refine ⟨x (t k),x (r k false),x (r k true),x (a k false false),x (a k true false),x (a k false true),x (a k true true),sum x (users k false),sum x (users k true),sum x (stars k (k+1) false),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [m]; positivity
  · simpa using p.bound (users k false)
  · simpa using p.bound (users k true)
  · simpa [w,size] using p.one (r k false)
  · simpa [w,size] using p.one (a k false false)
  · simpa [w,size] using p.one (a k false true)
  · simpa [w,size,nb,add_assoc] using p.law (r k true) trivial (by simp)
  · simpa [w,size,nb,add_assoc] using p.law (r k false) trivial (by simp)
  · simpa [w,size,nb,add_assoc] using p.law (a k false false) trivial (by simp)
  · simpa [w,size,nb,add_assoc] using p.law (a k false true) trivial (by simp)
  · simpa [w,size,nb] using p.law (a k true false) trivial (by simp)
  · simpa [w,size,nb] using p.law (a k true true) trivial (by simp)
  · have hz := p.nz (nb (r k true)) (by simp [nb,ws (Nat.lt_succ_self k),w,size,out]; omega)
    simpa [nb,add_assoc] using hz
  · have hz := p.nz (nb (a k false false)) (by simp [nb,w,size]; omega)
    simpa [nb,add_assoc] using hz
  · have hz := p.nz (nb (a k false true)) (by simp [nb,w,size]; omega)
    simpa [nb,add_assoc] using hz
section
variable {m : ℤ}
def Column.yes (x : Column m) : Prop := (0 < x.ref ↔ 0 < x.a) ∨ (0 < x.ref ↔ 0 < x.b)
lemma Column.rails (x : Column m) :
    ((x.ref = 4*m ∧ x.inv = -(6*m)) ∨ (x.ref = -(4*m) ∧ x.inv = 6*m)) ∧
    ((x.a = 2*m ∧ x.a' = -(3*m)) ∨ (x.a = -(2*m) ∧ x.a' = 3*m)) ∧
    ((x.b = 2*m ∧ x.b' = -(3*m)) ∨ (x.b = -(2*m) ∧ x.b' = 3*m)) := by
  have inv := x.ifo; have rf := x.rf; have af := x.af; have bf := x.bf; have ap := x.apf; have bp := x.bpf
  have := x.pos; have := x.ub; have := x.vb; have := x.ab; have := x.bb
  unfold Force at *
  constructor
  · rcases lt_or_gt_of_ne x.inz with h|h
    · right; have hi := inv.2 h; exact ⟨rf.1 (by omega),hi⟩
    · left; have hi := inv.1 h; exact ⟨rf.2 (by omega),hi⟩
  constructor
  · rcases lt_or_gt_of_ne x.anz with h|h
    · left; have ha := af.2 h; exact ⟨ha,ap.1 (by omega)⟩
    · right; have ha := af.1 h; exact ⟨ha,ap.2 (by omega)⟩
  · rcases lt_or_gt_of_ne x.bnz with h|h
    · left; have hb := bf.2 h; exact ⟨hb,bp.1 (by omega)⟩
    · right; have hb := bf.1 h; exact ⟨hb,bp.2 (by omega)⟩
def Column.guess (x : Column m) := decide (0 < x.ref)
lemma Column.fidelity (x : Column m) (s : Bool) (h : x.head = pol s (5*m)) : x.guess = s := by
  have := x.rb; have := x.vb; have := x.pos; have := x.ifo
  rcases x.rails.1 with h1|h1 <;> cases s <;> simp [Column.guess,pol,Force] at * <;> omega
set_option maxHeartbeats 800000 in
lemma Column.decode (x : Column m) : (x.term = pol (!x.guess) (8*m) → x.yes) ∧ (x.yes → (if x.guess then x.term ≤ -2 else 2 ≤ x.term)) := by
  have p := x.pos; have u := x.ub; have af := x.af; have bf := x.bf; have ha := x.anz; have hb := x.bnz
  rcases x.rails with ⟨r|r,a|a,b|b⟩ <;> simp [Column.yes, Column.guess, pol,r.1,a.1,b.1,a.2,b.2,Force] at * <;> split_ifs <;> omega
set_option maxHeartbeats 800000 in
lemma Column.switch (x : Column m) {l d U V : ℤ} (hl : -2*m < l ∧ l < 2*m) (hn : l ≠ 0)
    (hu : Force d U (l + x.ref + x.a + x.b)) (hv : Force d V (l + x.inv + x.a' + x.b')) :
    (x.yes → U+V = 0) ∧ (¬x.yes → U = V ∧ Force d U l) := by
  have p := x.pos
  rcases x.rails with ⟨r|r,a|a,b|b⟩ <;> simp [Column.yes, r.1,r.2,a.1,a.2,b.1,b.2,Force] at * <;> omega
end
lemma left_bound {i k} (hi : i<k) : sum w (lefts i k) < leaves k := by
  cases k with
  | zero => omega
  | succ k =>
    by_cases e : i=k
    · subst i; simp [lefts,size,w,leaves]
    · have ha : i < k := by omega
      have hw : (cap k : ℤ) + 1 ≤ m k := by exact_mod_cast cap_le_m (show 0<k by omega)
      simp [lefts,Ne.symm e,switches,size,w,ha,leaves]; omega
def whole (i k : ℕ) := stars i k false ++ stars i k true
def input (i k : ℕ) := whole i k ++ stars i (k+1) false
lemma weight_whole {i k} (hi : i<k) : sum w (whole i k) = ((out i k * (leaves k+1) : ℕ) : ℤ) := by simp [whole,ws hi]; ring
lemma weight_input {i k} (hi : i<k) : sum w (input i k) = ((out i k * (leaves k+1) + out i (k+1) : ℕ) : ℤ) := by simp [input,weight_whole hi,ws (Nat.lt_succ_of_lt hi)]
lemma input_nz (p : Play) {i k} (hi : i<k) : sum p.x (input i k) ≠ 0 := p.nz _ (by rw [weight_input hi]; exact_mod_cast odd_input hi)
lemma switching (p : Play) {i k} (hi : i<k) : ((col p k).yes → sum p.x (switches i k)=0) ∧ (¬(col p k).yes → ∀ b, 0 < pol b (sum p.x (input i k)) → sum p.x (switches i k) = pol (!b) (2*cap k)) := by
  let l := sum p.x (input i k)
  have hn : out i (k+1) = cap k+1 := if_neg (Nat.ne_of_lt hi)
  have hw := p.bound (input i k); rw [weight_input hi,hn] at hw
  have ha := (cell_sizes hi).2.2.1; have hm := cap_le_m (show 0<k by omega)
  have hlim : -2*(m k : ℤ)<l ∧ l<2*(m k : ℤ) := by dsimp [l]; omega
  have hu := p.law (u i k false) hi (by simp); have hv := p.law (u i k true) hi (by simp)
  have sw := (col p k).switch (d:=(cap k : ℤ)) (U:=p.x (u i k false)) (V:=p.x (u i k true)) hlim (input_nz p hi) (by simpa [col,l,input,whole,w,size,hi,nb,add_assoc] using hu) (by simpa [col,l,input,whole,w,size,hi,nb,add_assoc] using hv)
  constructor
  · simpa [switches] using sw.1
  · intro no b pos; have hh := sw.2 no; change 0 < pol b l at pos
    cases b <;> simp [pol,switches,Force] at * <;> omega
lemma agree (p : Play) {i k} (hi : i<k) (b : Bool) (hm : sum p.x (switches i k) = pol (!b) (2*cap k)) : ∀ z, Mono p.x (stars i k z) b := by
  intro z g hg; obtain ⟨j,hj,rfl⟩ := mem_stars.mp hg
  have law := p.law (h i k j z) ⟨hi,hj⟩ (by simp)
  have B := p.bound (lefts i k); have C := p.one (h i k j false); have L := p.one (h i k j true); have T := p.one (t i)
  have A := cell_sizes hi; have B' := left_bound hi
  cases b <;> cases z <;> simp [w,size,nb,hi,hj,pol,hm,Force] at * <;> omega
lemma cancel (p : Play) {i k} (hi : i<k) (b : Bool) (hm : sum p.x (switches i k) = 0) (ht : 2 ≤ pol b (p.x (t i))) : Mono p.x (stars i k false) b := by
  intro g hg; obtain ⟨j,hj,rfl⟩ := mem_stars.mp hg
  have cl := p.law (h i k j false) ⟨hi,hj⟩ (by simp); have rl := p.law (h i k j true) ⟨hi,hj⟩ (by simp)
  have B := p.bound (lefts i k); have B' := left_bound hi; have C := p.one (h i k j false)
  cases b <;> simp [w,size,nb,hi,hj,pol,hm,Force] at * <;> omega
lemma copy_pos (p : Play) {i k b} (hi : i<k) (tail : Mono p.x (stars i (k+1) false) b) : 0 < pol b (sum p.x (input i k)) := by
  have he := mono_sum tail; have bd := p.bound (whole i k); have hw := weight_whole hi; have hw' := ws (Nat.lt_succ_of_lt hi) false
  have hn : out i (k+1) = cap k+1 := if_neg (Nat.ne_of_lt hi)
  have lt : (out i k : ℤ)*((leaves k : ℤ)+1) ≤ (cap k : ℤ) := by exact_mod_cast (cell_sizes hi).2.2.1
  cases b <;> simp [pol,input,hw',hw,hn] at * <;> omega
lemma chain_contra (Y : ℕ → Prop) (s : ℕ → Bool) (O R : ℕ → ℕ → Bool → Prop)
    (unique : ∀ {i k a b}, i<k → O i k a → O i k b → a=b) (head : ∀ {i b}, O i (i+1) b → b=s i)
    (allread : ∀ {i b}, b=s i → (∀ k, i<k → R i k b) → Y i) (init : ∀ {i k}, i<k → ¬Y k → ∃ b, O i k b ∧ R i k b)
    (copy : ∀ {i k b}, i<k → ¬Y k → O i (k+1) b → O i k b) (yes : ∀ {i k}, i<k → Y i → Y k → O i k (!(s i))) : False := by
  have tail {i} (yi : Y i) : ∀ j, i<j → ¬Y j := by
    intro j hj yj
    have back {k} (n : ℕ) (hk : i<k) (yk : Y (k+n)) : O i k (!(s i)) := by
      induction n generalizing k with
      | zero => exact yes hk yi yk
      | succ n ih =>
        by_cases y : Y k
        · exact yes hk yi y
        · exact copy hk y (ih (by omega) (by rwa [show k+1+n = k+(n+1) by omega]))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
    have hh := head (back n (Nat.lt_succ_self i) yj); cases s i <;> simp_all
  have next (i) (no : ∀ j, i<j → ¬Y j) : Y i := by
    obtain ⟨b,ho,hr⟩ := init (i:=i) (k:=i+1) (by omega) (no _ (by omega))
    apply allread (head ho); intro k hk
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega); clear hk
    suffices hh : O i (i+1+n) b ∧ R i (i+1+n) b from hh.2
    induction n with
    | zero => exact ⟨ho,hr⟩
    | succ n ih =>
      have ht : i < i+1+n+1 := by omega
      obtain ⟨d,hd,rd⟩ := init ht (no _ ht)
      have he := unique (by omega : i < i+1+n) (copy (by omega) (no _ (by omega)) hd) ih.1
      subst d; exact ⟨hd,rd⟩
  by_cases hy : ∃ i,Y i
  · obtain ⟨i,hi⟩ := hy; exact tail hi (i+1) (by omega) (next _ fun j hj => tail hi j (by omega))
  · exact hy ⟨0,next 0 fun j _ h => hy ⟨j,h⟩⟩
lemma impossible (p : Play) : False := by
  apply chain_contra (fun i => (col p i).yes) (fun i => (col p i).guess) (fun i k => Mono p.x (stars i k false)) (fun i k => Mono p.x (stars i k true))
  · intro i k b d hi hb hd; have eq := (mono_sum hb).symm.trans (mono_sum hd); have := (cell_sizes hi).1; cases b <;> cases d <;> simp [pol,ws hi] at * <;> omega
  · intro i b hb; symm; apply (col p i).fidelity; simpa [col,ws (Nat.lt_succ_self i),out] using mono_sum hb
  · intro i b e ha; subst b; apply (col p i).decode.1; simpa [col,w,size] using p.term _ _ ha
  · intro i k hi no; have hn := input_nz p hi
    obtain ⟨b,hb⟩ : ∃ b, 0 < pol b (sum p.x (input i k)) := by rcases lt_or_gt_of_ne hn with h|h; exact ⟨false,by simp [pol,h]⟩; exact ⟨true,h⟩
    have he := agree p hi b ((switching p hi).2 no b hb); exact ⟨b,he false,he true⟩
  · intro i k b hi no ho; exact agree p hi b ((switching p hi).2 no b (copy_pos p hi ho)) false
  · intro i k hi yi yk; apply cancel p hi _ ((switching p hi).1 yk); have hh := (col p i).decode.2 yi
    change 2 ≤ pol (!(col p i).guess) (col p i).term
    cases e : (col p i).guess <;> simp [e,pol] at * <;> omega
end Net

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_unfriendly_partitions.main) := by
  intro h
  obtain ⟨c,hc⟩ := h Net.V Net.graph
  exact Net.impossible (Net.realize c hc).some
