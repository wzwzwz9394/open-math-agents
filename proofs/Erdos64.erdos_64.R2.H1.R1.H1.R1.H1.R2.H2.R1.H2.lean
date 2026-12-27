import OMAReductions.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H2_R1

/-!
# Four linked ports suffice

Start with a nonempty packing of vertex-disjoint pentagons. If four ports
on each pentagon have links to other members, a finite subcubic graph
contains a power-of-two cycle. More generally the links need only form a
matching on a finite set of pentagons. No coverage assumption is used.

The starting point is the four-good-port theorem and the AAB idea in
the imported reduction, project note 2409042, and the earlier pentagon
cover argument. We use the reduction's ring realization (forbidden),
two-block exclusion (small_ring) and matching extraction (read_matching).
Here the incoming links need not have both neighboring ports linked.

A and B denote adjacent and diagonal turns. Try B,A,A repeatedly.
If an obstructing five-ring exists, delay B by one turn. Two such
obstructions in succession would give a square, a six-ring with one
to four diagonals, or an eight-ring. If the last A closes a triangle,
either traverse it in a different order or bypass it with a marked A.
In the latter case its spare vertex gives a second possible ring length.
This resolves the residue obstruction even on long strings of A turns.
The track bounds show that all returns fall into these short cases.
Thus in a counterexample we could keep adding fresh blocks forever.
-/
-- uses note #2409042
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos64.erdos_64.R2.H1.R1.H1.R1.H1.R2.H2.R1.lean#L1-L784 (via LTS Wiki)


/- Arithmetic of pentagon rings with a single optional triangular detour. -/
namespace PortRings

/-- The choices 2 or 5 at an adjacent turn and 3 or 4 at a diagonal turn
give a power-of-two cycle on this ring. -/
def Wins (r b : ℕ) : Prop :=
  ∃ i j k : ℕ, i+b ≤ r ∧ j ≤ b ∧ 2 ≤ k ∧ 2*r+b+3*i+j = 2^k

lemma interval {r b k : ℕ} (hb : 2 ≤ b) (hr : b ≤ r)
    (lo : 2*r+b ≤ 2^k) (hi : 2^k ≤ 5*r-b) : Wins r b := by
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at lo <;> omega
  let i := min (r-b) ((2^k - (2*r+b))/3)
  refine ⟨i,2^k-(2*r+b)-3*i,k,?_,?_,hk,?_⟩ <;> unfold i <;> omega

lemma miss {r b : ℕ} (hb : 2 ≤ b) (hr : b ≤ r)
    (hn : ¬ Wins r b) :
    ∃ k : ℕ, 2^k < 2*r+b ∧ 5*r-b < 2*2^k := by
  obtain ⟨k,hd,hu⟩ := exists_nat_pow_near
    (by omega : 1 ≤ 2*r+b-1) (by decide : 1 < (2:ℕ))
  rw [pow_succ] at hu
  refine ⟨k,by omega,?_⟩
  by_contra! bad
  exact hn (interval (k := k+1) hb hr (by rw [pow_succ];omega) (by rw [pow_succ];omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos64.erdos_64.R4.H2.R1.H2.R1.H1.lean#L50-L56 (via LTS Wiki)
lemma residues (k : ℕ) : 2^k % 7 = 1 ∨ 2^k % 7 = 2 ∨ 2^k % 7 = 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    omega

lemma spaced {r b : ℕ} (hb : 2 ≤ b) (hr : b ≤ r)
    (space : 3*b ≤ r + 4) : Wins r b := by
  by_contra hn
  obtain ⟨k,l,u⟩ := miss hb hr hn
  have := residues k
  omega

lemma small {r b : ℕ} (size : 2 ≤ r ∧ r ≤ 8) (hr : b ≤ r)
    (except : ¬ ((r=3 ∧ (b=0 ∨ b=3)) ∨ (r=5 ∧ b=1) ∨
      (r=6 ∧ (b=0 ∨ 5 ≤ b)) ∨ (r=7 ∧ 4 ≤ b))) : Wins r b := by
  have all : ∀ n m : Fin 9,
      let r := n.val
      let b := m.val
      2 ≤ r → b ≤ r →
      ¬ ((r=3 ∧ (b=0 ∨ b=3)) ∨ (r=5 ∧ b=1) ∨
         (r=6 ∧ (b=0 ∨ 5 ≤ b)) ∨ (r=7 ∧ 4 ≤ b)) →
      ∃ i : Fin 9, ∃ j : Fin 9, ∃ k : Fin 4,
        i.val+b ≤ r ∧ j.val ≤ b ∧ 2*r+b+3*i.val+j.val = 2^(k.val+2) := by
    decide +kernel
  obtain ⟨i,j,k,l,u,e⟩ := all ⟨r,by omega⟩ ⟨b,by omega⟩ size.1 hr except
  exact ⟨_,_,_,l,u,by omega,e⟩

lemma single {r : ℕ} (hr : 5 ≤ r) : Wins r 1 ∨ Wins (r+1) 1 := by
  obtain ⟨k,l,u⟩ := exists_nat_pow_near
    (by omega : 1 ≤ 2*r+2) (by decide : 1 < (2:ℕ))
  rw [pow_succ] at u
  have hk : 2 ≤ k + 1 := by
    by_contra! h
    have : k = 0 := by omega
    rw [this,pow_zero] at u
    omega
  by_cases a : (2^(k+1)-(2*r+1)) % 3 ≤ 1
  · left
    refine ⟨(2^(k+1)-(2*r+1))/3,(2^(k+1)-(2*r+1))%3,k+1,?_,a,hk,?_⟩ <;>
      rw [pow_succ] <;> omega
  · right
    rw [pow_succ] at a
    refine ⟨(2^(k+1)-(2*r+3))/3,0,k+1,?_,by decide,hk,?_⟩ <;>
      rw [pow_succ] <;> omega

/-- One edge can be replaced by the two other edges of an all-A
triangle. At either endpoint, at least one of its two turns is B. -/
lemma triangle {r b d c : ℕ} (hr : 2 ≤ r) (space : 3*c ≤ r)
    (bl : c ≤ b) (bu : b ≤ c+2) (dl : c ≤ d) (du : d ≤ c+2)
    (swap : 2*c+2 ≤ b+d) : Wins r b ∨ Wins (r+1) d := by
  by_cases hs : r ≤ 4
  · by_cases h : r = 3
    · right; apply small <;> omega
    · left; apply small <;> omega
  by_cases h : b ≤ 1
  · by_cases g : d ≤ 1
    · rw [show b = 1 by omega,show d = 1 by omega]
      exact single (by omega)
    · right; apply spaced <;> omega
  by_cases g : d ≤ 1
  · left; apply spaced <;> omega
  by_contra! hn
  obtain ⟨p,l,u⟩ := miss (by omega) (by omega) hn.1
  obtain ⟨q,v,w⟩ := miss (by omega) (by omega) hn.2
  exact hn.1 (interval (k := q) (by omega) (by omega) (by omega) (by omega))

end PortRings

/- Paths in a system of linked pentagons. -/
namespace PortRings

variable {I : Type}

/-- Count diagonal turns on a list with two specified outside neighbors. -/
def toll (c : I → I → I → ℕ) (x z : I) : List I → ℕ
  | [] => 0
  | y :: l => c x y (l.headD z) + toll c y z l

lemma toll_end (c : I → I → I → ℕ) (x z w : I) (l : List I) :
    toll c x w (l ++ [z]) = toll c x z l + c (l.getLast?.getD x) z w := by
  induction l generalizing x with
  | nil => simp [toll]
  | cons y l ih =>
    simp only [List.cons_append,toll,ih]
    cases l <;> simp [List.headD,add_assoc]
    simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),Option.getD_some]

lemma toll_append (c : I → I → I → ℕ) (x y z : I) (l r : List I) :
    toll c x z (l ++ y :: r) =
      toll c x y l + c (l.getLast?.getD x) y (r.headD z) + toll c y z r := by
  induction l generalizing x with
  | nil => simp [toll]
  | cons v l ih =>
    simp only [List.cons_append,toll,ih]
    cases l <;> simp [List.headD,add_assoc]
    simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),Option.getD_some]

lemma toll_le (c : I → I → I → ℕ) (bnd : ∀ x y z, c x y z ≤ 1) (x z : I) (l : List I) :
    toll c x z l ≤ l.length := by
  induction l generalizing x with
  | nil => simp [toll]
  | cons y l ih =>
    simp only [List.length_cons,toll]
    have := bnd x y (l.headD z)
    specialize ih y
    omega

lemma toll_by_steps (c : I → I → I → ℕ) (x z : I) (l : List I) (w : ℕ → I)
    (f : ℕ → ℕ) (vals : ∀ i, i < l.length → w i = l[i]?.getD z)
    (endpt : w l.length = z)
    (cnt : ∀ i, i < l.length → f (i+1) = f i +
      c (if i=0 then x else w (i-1)) (w i) (w (i+1))) :
    f l.length = f 0 + toll c x z l := by
  induction l generalizing x w f with
  | nil => simp [toll]
  | cons y l ih =>
    have v0 : w 0 = y := by simpa using vals 0 (by simp)
    have v1 : w 1 = l.headD z := by
      cases l with
      | nil => exact endpt
      | cons h t => simpa using vals 1 (by simp)
    have step := cnt 0 (by simp)
    simp only [zero_add,if_true,v0,v1] at step
    have rec' := ih y (fun i => w (i+1)) (fun i => f (i+1))
      (fun i h => by simpa using vals (i+1) (by simp [h]))
      endpt (by
        intro i hi
        have := cnt (i+1) (by simp [hi])
        cases i <;> simpa [v0] using this)
    simp only [List.length_cons,toll]
    rw [rec',step,Nat.add_assoc]

/-- The edge relation is that of the contracted pentagons.
A turn costs zero for two adjacent ports and one for two diagonal ports. -/
structure Board (I : Type) where
  E : I → I → Prop
  c : I → I → I → ℕ
  rev : ∀ {x y}, E x y → E y x
  ne : ∀ {x y}, E x y → x ≠ y
  sym : ∀ x y z, c x y z = c z y x
  bound : ∀ x y z, c x y z ≤ 1
  pick : ∀ {x y}, E x y → ∀ t : ℕ, t ≤ 1 → ∃ z, E y z ∧ x ≠ z ∧ c x y z = t
  split : ∀ {x y z}, E x y → E y z → c x y z = 0 →
    ∃ w, E y w ∧ w ≠ x ∧ w ≠ z ∧ (c x y w = 0 ∨ c z y w = 0)
  switch : ∀ {x y z w}, E x y → E y z → E y w → c x y z = 0 →
    1 ≤ c w y x + c w y z
  forbid : ∀ (x z : I) (l : List I), l ≠ [] → (x :: l ++ [z]).Nodup →
    (x :: l ++ [z]).IsChain E → E z x →
    ¬ Wins (l.length + 2) (c z x (l.headD z) + toll c x z l + c (l.getLast?.getD x) z x)

end PortRings

/- Obtain the board from links at all but at most one port of each pentagon. -/

namespace PortRings
open SimpleGraph Function
open OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H2_R1

variable {V I : Type} {G : SimpleGraph V}
    {C : I → (cycleGraph 5).Copy G} {M : I × Fin 5 → I × Fin 5}
    (apart : ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j)))
    (back : Involutive M)
    (wire : ∀ u, (M u).1 ≠ u.1 → G.Adj (C (M u).1 (M u).2) (C u.1 u.2))
    (no : ¬ ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G)

def charge (p : I → I → Fin 5) (x y z : I) : ℕ :=
  if (cycleGraph 5).Adj (p y x) (p y z) then 0 else 1

include apart back wire no in
lemma ring_bound (E : I → I → Prop) (p : I → I → Fin 5)
    (adj : ∀ {x y}, E x y → M (x,p x y) = (y,p y x))
    (rev : ∀ {x y}, E x y → E y x)
    (x z : I) (l : List I) (nz : l ≠ []) (nd : (x :: l ++ [z]).Nodup)
    (path : (x :: l ++ [z]).IsChain E) (zx : E z x) :
    ¬ Wins (l.length + 2) (charge p z x (l.headD z) + toll (charge p) x z l +
      charge p (l.getLast?.getD x) z x) := by
  intro victory
  let P := x :: l ++ [z]
  let r := l.length+1
  have size : P.length = r+1 := by simp [P,r]
  have large : 2 ≤ r := by have := List.length_pos_iff.mpr nz; unfold r; omega
  let w (i : ℕ) := P[i]?.getD x
  have get (i : ℕ) (hi : i < P.length) : w i = P[i] := by
    simp only [w,List.getElem?_eq_getElem hi,Option.getD_some]
  have first : w 0 = x := by simp [w,P]
  have last : w r = z := by simp [w,r,P]
  have wrap : w (r+1) = x := by simp [w,←size]
  have unique (i j : ℕ) (hi : i ≤ r) (hj : j ≤ r) (eq : w i = w j) : i = j := by
    rw [get i (by omega),get j (by omega)] at eq
    exact (List.getElem_inj nd).mp eq
  let u (i : ℕ) := (w i,p (w i) (w (i+1)))
  have link (i : ℕ) (hi : i < r) : M (u i) = (w (i+1),p (w (i+1)) (w i)) := by
    apply adj
    rw [get i (by omega),get (i+1) (by omega)]
    exact path.getElem i (show i+1 < P.length by omega)
  let y := (x,p x z)
  have my : M y = (z,p z x) := adj (rev zx)
  have ne : u 0 ≠ y := by
    intro h
    have d := link 0 (by omega)
    rw [h,my] at d
    have e : w r = w 1 := last.trans (congrArg Prod.fst d)
    have := unique r 1 le_rfl (by omega) e
    omega
  apply forbidden apart back wire no r u w y (by omega) unique
    (fun i hi => ⟨rfl,by rw [link _ hi]⟩) first.symm (by rw [my];exact last.symm) ne
  intro f hf cnt q hq
  let F (i : ℕ) := if i ≤ r then f i else f r + q
  have eq : F P.length = F 0 + toll (charge p) z x P := by
    apply toll_by_steps (w := w) _ _ _ _ _ (fun _ _ => rfl) (by rw [size,wrap])
    intro i hi
    by_cases h : i = r
    · subst i
      have hh := link (r-1) (by omega)
      rw [my,hh,show r-1+1=r by omega,last] at hq
      simp only [F,show ¬ r+1 ≤ r by omega,if_false,le_refl,if_true,
        show ¬ r = 0 by omega,last,wrap,charge]
      rw [hq]
      simp [SimpleGraph.adj_comm]
    · simp only [F,if_pos (show i+1 ≤ r by omega),if_pos (show i ≤ r by omega)]
      rw [cnt i (by omega)]
      cases i with
      | zero => simp [u,y,first,charge,SimpleGraph.adj_comm]
      | succ i =>
        simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,link i (by omega)]
        simp [u,charge,SimpleGraph.adj_comm]
  have total : f r + q = charge p z x (l.headD z) + toll (charge p) x z l +
      charge p (l.getLast?.getD x) z x := by
    rw [size] at eq
    have first' : (l ++ [z]).headD x = l.headD z := by cases l <;> rfl
    simp only [F,show ¬ r+1 ≤ r by omega,if_false,Nat.zero_le,if_true,hf,zero_add] at eq
    rw [eq]
    change toll (charge p) z x (x :: (l ++ [z])) = _
    rw [toll,toll_end,first',add_assoc]
  rw [total]
  exact victory


/- A matching with at most one missing link at each pentagon
provides all the board operations. -/
include apart back wire no in
lemma get_board [Nonempty I]
    (live : ∀ x (i j : Fin 5), i ≠ j → (M (x,i)).1 ≠ x ∨ (M (x,j)).1 ≠ x) :
    ∃ B : Board I, ∃ x y, B.E x y := by
  classical
  let E (x y : I) := x ≠ y ∧ ∃ t : Fin 5, (M (x,t)).1 = y
  have rev {x y : I} (e : E x y) : E y x := by
    obtain ⟨ne,t,h⟩ := e
    refine ⟨ne.symm,(M (x,t)).2,?_⟩
    rw [←h,Prod.mk.eta,back]
  let p (x y : I) := if h : E x y then h.2.choose else (0:Fin 5)
  have val {x y : I} (h : E x y) : (M (x,p x y)).1 = y := by
    rw [show p x y = h.2.choose by exact dif_pos h]
    exact h.2.choose_spec
  have choosePort (x : I) (i : Fin 5) (hi : (M (x,i)).1 ≠ x) :
      ∃ y, E x y ∧ p x y = i := by
    let y := (M (x,i)).1
    have e : E x y := ⟨hi.symm,i,rfl⟩
    refine ⟨y,e,?_⟩
    by_contra diff
    apply small_ring apart back wire no 1 (fun _ => (x,p x y))
      (fun i => if i=0 then x else y) (x,i) (by decide) _ _ rfl rfl
      (fun eq => diff (congrArg Prod.snd eq))
    · intro a b ha hb eq
      have xy : y ≠ x := hi
      split at eq <;> split at eq <;> first | contradiction | omega | exact (xy eq.symm).elim
    · intro a ha
      have : a = 0 := by omega
      subst a
      exact ⟨rfl,val e⟩
  have move {x y : I} (e : E x y) : M (x,p x y) = (y,p y x) := by
    let t := (M (x,p x y)).2
    have eq : M (x,p x y) = (y,t) := Prod.ext (val e) rfl
    have a : M (y,t) = (x,p x y) := by rw [←eq,back]
    obtain ⟨u,d,b⟩ := choosePort y t (by rw [a];exact e.1)
    have k := val d
    rw [b,a] at k
    change x = u at k
    subst u
    rw [eq,b]
  have ex {x : I} {i j : Fin 5} (ne : i ≠ j) :
      ∃ y, E x y ∧ (p x y = i ∨ p x y = j) := by
    rcases live x i j ne with h|h
    · obtain ⟨y,e,f⟩ := choosePort x i h
      exact ⟨y,e,Or.inl f⟩
    · obtain ⟨y,e,f⟩ := choosePort x j h
      exact ⟨y,e,Or.inr f⟩
  obtain ⟨root⟩ := ‹Nonempty I›
  obtain ⟨next,e,_⟩ := ex (x := root) (i := 0) (j := 1) (by decide)
  refine ⟨⟨E,charge p,@rev,fun {_ _} e => e.1,?_,?_,?_,?_,?_,
    ring_bound apart back wire no E p @move @rev⟩,root,next,e⟩
  · intros
    simp [charge,SimpleGraph.adj_comm]
  · intros
    unfold charge
    split <;> omega
  · intro x y xy t ht
    have ports : ∀ a : Fin 5, ∀ b : Fin 2, ∃ i j : Fin 5, i ≠ j ∧
        ∀ k : Fin 5, k = i ∨ k = j → a ≠ k ∧
        (if (cycleGraph 5).Adj a k then 0 else 1) = b.val := by decide
    obtain ⟨i,j,d,h⟩ := ports (p y x) ⟨t,by omega⟩
    obtain ⟨z,g,v⟩ := ex (x := y) d
    exact ⟨z,g,fun f => (h _ v).1 (congrArg (p y) f),(h _ v).2⟩
  · intro x y z _ _ a
    have ports : ∀ u v : Fin 5, (cycleGraph 5).Adj u v →
        ∃ i j : Fin 5, i ≠ j ∧ ∀ k : Fin 5, k = i ∨ k = j →
        k ≠ u ∧ k ≠ v ∧ ((cycleGraph 5).Adj u k ∨ (cycleGraph 5).Adj v k) := by decide
    obtain ⟨i,j,d,h⟩ := ports (p y x) (p y z) (by unfold charge at a;split at a <;> simp_all only [Nat.one_ne_zero])
    obtain ⟨w,g,v⟩ := ex (x := y) d
    obtain ⟨nx,nz,q⟩ := h _ v
    refine ⟨w,g,fun f => nx (congrArg (p y) f),fun f => nz (congrArg (p y) f),?_⟩
    rcases q with q|q
    · exact Or.inl (if_pos q)
    · exact Or.inr (if_pos q)
  · intro x y z w _ _ _ h
    have test : ∀ a b d : Fin 5, (if (cycleGraph 5).Adj a b then (0:ℕ) else 1) = 0 →
        1 ≤ (if (cycleGraph 5).Adj d a then (0:ℕ) else 1) +
          (if (cycleGraph 5).Adj d b then (0:ℕ) else 1) := by decide
    exact test _ _ _ h

end PortRings

/- A triangular detour can be used at any edge of a ring. -/

namespace PortRings.Board

variable {I : Type} {B : Board I} {x y z d : I} {l : List I}

/-- A triangle having three adjacent turns. -/
structure Alt (B : Board I) (x z d : I) : Prop where
  xz : B.E x z
  xd : B.E x d
  zd : B.E z d
  tx : B.c z x d = 0
  tz : B.c x z d = 0
  td : B.c x d z = 0

lemma Alt.symm (h : B.Alt x z d) : B.Alt z x d :=
  ⟨B.rev h.xz,h.zd,h.xd,h.tz,h.tx,(B.sym _ _ _).trans h.td⟩

def count (B : Board I) (x z : I) (l : List I) :=
  B.c z x (l.headD z) + toll B.c x z l + B.c (l.getLast?.getD x) z x

lemma count_ge (B : Board I) (x z : I) (l : List I) :
    toll B.c x z l ≤ B.count x z l := by unfold count; omega

lemma lastD_cons (x y : I) (l : List I) :
    (x::l).getLast?.getD y = l.getLast?.getD x := by
  cases l
  · rfl
  · simp [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]

lemma headD_append (x y : I) (l : List I) : (l ++ [x]).headD y = l.headD x := by
  cases l <;> rfl

lemma head_link (h : (x :: l ++ [z]).IsChain B.E) : B.E x (l.headD z) := by
  cases l <;> exact (List.isChain_cons_cons.mp h).1

lemma last_link (h : (x :: l ++ [z]).IsChain B.E) : B.E (l.getLast?.getD x) z := by
  have a := (List.isChain_append.mp (show ((x :: l) ++ [z]).IsChain B.E from h)).2.2
  rw [←lastD_cons x x l,List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
  simp only [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),List.head?_cons,
    Option.mem_def,Option.some.injEq,forall_eq'] at a
  exact a

/- The two cycles have the same internal turns, except that the detour adds
one free adjacent turn. At both ends at least one of the two routes uses B. -/
lemma detour (alt : B.Alt x z d) (ne : l ≠ [])
    (nd : (x :: l ++ [z]).Nodup) (chain : (x :: l ++ [z]).IsChain B.E)
    (out : d ∉ x :: l ++ [z]) (bound : 3 * toll B.c x z l ≤ l.length+2) : False := by
  have normal : ¬ Wins (l.length+2) (B.count x z l) :=
    B.forbid x z l ne nd chain (B.rev alt.xz)
  have longer : ¬ Wins (l.length+2+1) (B.count d z (x::l)) := by
    apply B.forbid d z (x::l) (List.cons_ne_nil _ _) (List.nodup_cons.mpr ⟨out,nd⟩)
      (List.isChain_cons_cons.mpr ⟨B.rev alt.xd,chain⟩) alt.zd
  have change' : B.count d z (x::l) =
      B.c d x (l.headD z) + toll B.c x z l + B.c (l.getLast?.getD x) z d := by
    simp only [count,List.headD_cons,toll,lastD_cons]
    rw [B.sym z d x,alt.td,zero_add]
  have swap1 := B.switch (B.rev alt.xz) alt.xd (head_link chain) alt.tx
  rw [B.sym _ x z,B.sym _ x d] at swap1
  have swap2 := B.switch alt.xz alt.zd (B.rev (last_link chain)) alt.tz
  have := B.bound z x (l.headD z)
  have := B.bound d x (l.headD z)
  have := B.bound (l.getLast?.getD x) z x
  have := B.bound (l.getLast?.getD x) z d
  apply Or.elim (triangle (r := l.length+2) (b := B.count x z l)
    (d := B.count d z (x::l)) (by omega) bound _ _ _ _ _) normal longer <;>
    (try rw [change']) <;> (try unfold count) <;> omega

/-- A cyclic list, open at any one link, with a given count. -/
def Loop (B : Board I) (t : List I) (k : ℕ) : Prop :=
  ∃ x z l, t = x :: l ++ [z] ∧ l ≠ [] ∧ (x :: l ++ [z]).Nodup ∧
    (x :: l ++ [z]).IsChain B.E ∧ B.E z x ∧ B.count x z l = k

variable {k : ℕ}

lemma Loop.rotate (h : B.Loop (x :: l) k) : B.Loop (l ++ [x]) k := by
  obtain ⟨v,z,m,eq,ne,nd,chain,back,cnt⟩ := h
  cases m with
  | nil => contradiction
  | cons y m =>
    have eq' : x :: l = v :: y :: (m ++ [z]) := eq
    cases eq'
    refine ⟨y,x,m ++ [z],rfl,by simp,?_,?_,(List.isChain_cons_cons.mp chain).1,?_⟩
    · rw [←List.cons_append]
      rw [List.nodup_append]
      have p := List.nodup_cons.mp nd
      exact ⟨p.2,by simp,by have : x ∉ y :: m ++ [z] := p.1; simp at this ⊢;grind⟩
    · have t := (List.isChain_cons_cons.mp chain).2
      rw [←List.cons_append,List.isChain_append]
      refine ⟨t,by simp,?_⟩
      have last : (y :: (m ++ [z])).getLast? = some z := by exact (show ((y :: m) ++ [z]).getLast? = some z from List.getLast?_concat)
      simp [last,back]
    · rw [←cnt]
      simp only [count,toll,toll_end,List.headD_cons,headD_append,
        lastD_cons,show (m ++ [z]).getLast? = some z by simp,Option.getD_some]
      omega

lemma Loop.move (a b : List I) (h : B.Loop (a ++ b) k) :
    B.Loop (b ++ a) k := by
  induction a generalizing b with
  | nil => simpa using h
  | cons x a ih =>
    have t : B.Loop (x :: (a ++ b)) k := h
    have g := t.rotate
    rw [List.append_assoc] at g
    simpa using ih (b ++ [x]) g

lemma Loop.no_detour {t : List I} (h : B.Loop t k) (low : k ≤ 1)
    (edge : [x,z] <:+: t) (alt : B.Alt x z d) (out : d ∉ t) : False := by
  obtain ⟨u,v,rfl⟩ := edge
  have rot := Loop.move u ([x,z] ++ v) (by simpa using h : B.Loop (u ++ ([x,z] ++ v)) k)
  have rot' : B.Loop (x::z::(v ++ u)) k := rot
  obtain ⟨a,b,m,e,ne,nd,chain,bk,cnt⟩ := rot'.rotate
  change z :: ((v ++ u) ++ [x]) = a :: (m ++ [b]) at e
  obtain ⟨rfl,g⟩ := List.cons.inj e
  obtain ⟨rfl,t⟩ := List.append_inj g (by simpa only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] using congrArg List.length g)
  have : x=b := (List.cons.inj t).1
  subst b
  apply detour alt.symm ne nd chain
  · simp at out
    simp [out]
  · have := B.count_ge z x (v ++ u)
    have := List.length_pos_iff.mpr ne
    omega

end PortRings.Board

/- Small rings and exceptional five-rings. -/
namespace PortRings.Board

variable {I : Type} {B : Board I}
    {a b c d e f g h x y z : I}

lemma count_le (B : Board I) (x z : I) (l : List I) :
    B.count x z l ≤ l.length + 2 := by
  have := toll_le B.c B.bound x z l
  have := B.bound z x (l.headD z)
  have := B.bound (l.getLast?.getD x) z x
  unfold count
  omega

lemma square (ab : B.E a b) (bc : B.E b c) (cd : B.E c d) (da : B.E d a)
    (ac : a ≠ c) (bd : b ≠ d) : False := by
  apply B.forbid a d [b,c] (by simp) _ _ da
  · exact small (by norm_num) (B.count_le a d [b,c]) (by simp)
  · simp [ac,bd,B.ne ab,B.ne bc,B.ne cd,(B.ne da).symm]
  · simp [ab,bc,cd]

lemma octagon (nd : [a,b,c,d,e,f,g,h].Nodup)
    (ab : B.E a b) (bc : B.E b c) (cd : B.E c d) (de : B.E d e)
    (ef : B.E e f) (fg : B.E f g) (gh : B.E g h) (ha : B.E h a) : False := by
  apply B.forbid a h [b,c,d,e,f,g] (by simp) nd _ ha
  · exact small (by norm_num) (B.count_le a h [b,c,d,e,f,g]) (by simp)
  · simp [ab,bc,cd,de,ef,fg,gh]

lemma hexagon (nd : [a,b,c,d,e,f].Nodup)
    (ab : B.E a b) (bc : B.E b c) (cd : B.E c d)
    (de : B.E d e) (ef : B.E e f) (fa : B.E f a)
    (turns : 1 ≤ B.c f a b + B.c a b c + B.c b c d + B.c c d e + B.c d e f + B.c e f a ∧
      B.c f a b + B.c a b c + B.c b c d + B.c c d e + B.c d e f + B.c e f a ≤ 4) : False := by
  apply B.forbid a f [b,c,d,e] (by simp) nd _ fa
  · apply small (by norm_num) (B.count_le a f [b,c,d,e])
    simp [count,toll,add_assoc] at turns ⊢
    omega
  · simp [ab,bc,cd,de,ef]

lemma double (u : B.Alt x y a) (v : B.Alt x y b) : a = b := by
  by_contra ne
  exact square (B.rev u.xd) v.xd (B.rev v.zd) u.zd ne (B.ne u.xz)

structure Five (B : Board I) (a b c d e : I) : Prop where
  nd : [a,b,c,d,e].Nodup
  ab : B.E a b
  bc : B.E b c
  cd : B.E c d
  de : B.E d e
  ea : B.E e a
  cost : B.c e a b + B.c a b c + B.c b c d + B.c c d e + B.c d e a = 1

lemma Five.loop (p : B.Five a b c d e) : B.Loop [a,b,c,d,e] 1 := by
  refine ⟨a,e,[b,c,d],rfl,by simp,p.nd,?_,p.ea,?_⟩
  · simp [p.ab,p.bc,p.cd,p.de]
  · simpa [count,toll,add_assoc] using p.cost

lemma Five.rot (p : B.Five a b c d e) : B.Five b c d e a := by
  refine ⟨?_,p.bc,p.cd,p.de,p.ea,p.ab,?_⟩
  · have nd := p.nd
    simp at nd ⊢
    grind
  · have := p.cost
    omega

lemma Five.rev (p : B.Five a b c d e) : B.Five a e d c b := by
  refine ⟨?_,B.rev p.ea,B.rev p.de,B.rev p.cd,B.rev p.bc,B.rev p.ab,?_⟩
  · have nd := p.nd
    simp at nd ⊢
    grind
  · have := p.cost
    rw [B.sym b a e,B.sym a e d,B.sym e d c,B.sym d c b,B.sym c b a]
    omega

lemma Five.ban (p : B.Five a b c d e) (q : B.Alt a b f) : False := by
  have nd := p.nd
  simp at nd
  apply p.loop.no_detour le_rfl (show [a,b] <:+: [a,b,c,d,e] from ⟨[],[c,d,e],rfl⟩) q
  have nfa := (B.ne q.xd).symm
  have nfb := (B.ne q.zd).symm
  have nfc : f ≠ c := by
    rintro rfl
    exact square q.xd p.cd p.de p.ea (by grind) (by grind)
  have nfd : f ≠ d := by
    rintro rfl
    exact square p.ab p.bc p.cd (B.rev q.xd) (by grind) (by grind)
  have nfe : f ≠ e := by
    rintro rfl
    exact square p.bc p.cd p.de (B.rev q.zd) (by grind) (by grind)
  simp [nfa,nfb,nfc,nfd,nfe]


lemma Five.noChord (p : B.Five a b c d e) : ¬ B.E a c := by
  intro ac
  have nd := p.nd
  simp at nd
  exact square ac p.cd p.de p.ea (by grind) (by grind)

/-- A failed five-ring cannot be followed by one more failure after
delaying B one turn. The rings share one or two edges, up to a square. -/
lemma Five.exclusive (p : B.Five a b c d e) (q : B.Five a b f g h)
    (diff : e ≠ h) (far : B.c f g h = 1 ∨ B.c g h a = 1) : False := by
  have np := p.nd
  have nq := q.nd
  simp at np nq
  have ch : c ≠ h := by rintro rfl; exact p.noChord (B.rev q.ea)
  have ef : e ≠ f := by rintro rfl; exact p.rot.rot.rot.rot.noChord (B.rev q.bc)
  have df : d ≠ f := by rintro rfl; exact p.rot.noChord q.bc
  have dh : d ≠ h := by rintro rfl; exact p.rev.noChord (B.rev q.ea)
  have cg : c ≠ g := by
    rintro rfl
    exact square p.ab p.bc q.de q.ea (by grind) (by grind)
  have eg : e ≠ g := by
    rintro rfl
    exact square q.ab q.bc q.cd p.ea (by grind) (by grind)
  have dg : d ≠ g := by
    rintro rfl
    exact square (B.rev p.ea) (B.rev p.de) q.de q.ea (by grind) diff
  by_cases eq : c = f
  · subst f
    refine hexagon ?_ (B.rev p.ea) (B.rev p.de) (B.rev p.cd) q.cd q.de q.ea ?_
    · simp
      grind
    · have := p.cost
      have := q.cost
      have := B.bound h a e
      have := B.bound d c g
      rw [B.sym a e d,B.sym e d c]
      omega
  · apply octagon _ (B.rev p.ea) (B.rev p.de) (B.rev p.cd) (B.rev p.bc)
      q.bc q.cd q.de q.ea
    simp
    grind

end PortRings.Board

/- Extend a track and preserve the alternate detours available to it. -/

namespace PortRings.Board

variable {I : Type} {B : Board I} {x y z a b w : I} {l m : List I} {s d s' d' : ℕ}

lemma Alt.turn (h : B.Alt a b w) : B.Alt w a b :=
  ⟨B.rev h.xd,B.rev h.zd,h.xz,h.td,(B.sym _ _ _).trans h.tx,(B.sym _ _ _).trans h.tz⟩

/-- A usable spare triangle. Only state (2,0) can have a spare detour
at the newest link. Lists are written from the newest end. -/
def Mark (B : Board I) (x : I) (p : List I) (s d : ℕ) (q : List I) : Prop :=
  ∃ a b w, [a,b] <:+: q ∧ B.Alt a b w ∧ w ∉ p ∧ (a=x → s=2 ∧ d=0)

/-- The upper and lower bounds apply to every initial segment in reverse
order. State s allows a new diagonal when s = 2. State d counts the initial
adjacent turns without a spare triangle. -/
structure Track (B : Board I) (x y : I) (l : List I) (s d : ℕ) : Prop where
  nd : (x :: y :: l).Nodup
  chain : (x :: y :: l).IsChain B.E
  high : ∀ z m, m ++ [z] <+: y :: l →
    3 * toll B.c x z m + s ≤ m.length + 2
  low : ∀ z m, m ++ [z] <+: y :: l →
    m.length ≤ 4 * toll B.c x z m + d ∨ B.Mark x (x::y::l) s d (x::m ++ [z])

lemma head_of_prefix (h : m ++ [z] <+: y :: l) : m.headD z = y := by
  cases m <;> exact (List.cons_prefix_cons.mp h).1

lemma front {u v : List I} (ch : v.IsChain B.E) (pr : u <+: v) : u.IsChain B.E := by
  obtain ⟨t,rfl⟩ := pr
  exact ch.left_of_append

lemma Track.edge (T : B.Track x y l s d) : B.E x y :=
  (List.isChain_cons_cons.mp T.chain).1

lemma start (e : B.E x y) : B.Track x y [] 2 2 := by
  refine ⟨by simp [B.ne e],by simp [e],?_,?_⟩
  · intro z m h
    have := h.length_le
    simp at this
    subst m
    simp [toll]
  · intro z m h
    left
    have := h.length_le
    simp at this
    subst m
    simp

/-- A proposed turn cannot hit the third vertex of a reserved triangle
except possibly at the immediately preceding edge. -/
lemma Track.reserve (T : B.Track x y l s d) (zx : B.E z x)
    (rate : 3 * B.c z x y ≤ s+1)
    (edge : [a,b] <:+: x :: y :: l) (alt : B.Alt a b z)
    (out : z ∉ x :: y :: l) : a=x ∧ b=y := by
  obtain ⟨u,v,eq⟩ := edge
  cases u with
  | nil =>
    change a :: b :: v = x :: y :: l at eq
    exact ⟨(List.cons.inj eq).1,(List.cons.inj (List.cons.inj eq).2).1⟩
  | cons p u =>
    change p :: (u ++ [a,b] ++ v) = x :: y :: l at eq
    obtain ⟨rfl,g⟩ := List.cons.inj eq
    have pref : u ++ [a] <+: y :: l := ⟨b :: v,by simpa [List.append_assoc] using g⟩
    have pref' : p :: u ++ [a] <+: p :: y :: l := List.cons_prefix_cons.mpr ⟨rfl,pref⟩
    have high := T.high a u pref
    have nb : b ∉ p :: u ++ [a] := by
      have k := T.nd
      rw [←g] at k
      have k' : ((p :: u ++ [a]) ++ b::v).Nodup := by simpa [List.append_assoc] using k
      exact fun r => (List.nodup_append.mp k').2.2 b r b (by simp) rfl
    apply False.elim
    apply detour alt.turn (l := p::u) (by simp)
    · exact List.nodup_cons.mpr ⟨fun h => out (pref'.subset h), T.nd.sublist pref'.sublist⟩
    · exact List.isChain_cons_cons.mpr ⟨zx,front T.chain pref'⟩
    · exact fun h => (List.mem_cons.mp h).elim (B.ne alt.zd) nb
    · rw [toll,head_of_prefix pref,List.length_cons]
      omega

lemma Track.extend (T : B.Track x y l s d) (zx : B.E z x) (fresh : z ∉ x::y::l)
    (cap : s' ≤ 2) (rate : 3 * B.c z x y + s' ≤ s+1)
    (step :
      (d+1 ≤ 4 * B.c z x y + d' ∧ (s=2 → d=0 → B.c z x y = 1)) ∨
      (s'=2 ∧ d'=0 ∧ ∃ w, B.Alt z x w ∧ w ∉ x::y::l)) :
    B.Track z x (y::l) s' d' := by
  refine ⟨List.nodup_cons.mpr ⟨fresh,T.nd⟩,List.isChain_cons_cons.mpr ⟨zx,T.chain⟩,?_,?_⟩
  · rintro w (_|⟨v,m⟩) h
    · simpa [toll] using cap
    · obtain ⟨rfl,pref⟩ := List.cons_prefix_cons.mp h
      have high := T.high w m pref
      rw [toll,head_of_prefix pref,List.length_cons]
      omega
  · rintro w (_|⟨v,m⟩) h
    · left; simp
    · obtain ⟨rfl,pref⟩ := List.cons_prefix_cons.mp h
      rcases step with ⟨bound,gate⟩|⟨rfl,rfl,u,tri,out⟩
      · rcases T.low w m pref with low|⟨a,b,q,edge,alt,out,atHead⟩
        · left
          rw [toll,head_of_prefix pref,List.length_cons]
          omega
        · have pr : v :: m ++ [w] <+: v :: y :: l := List.cons_prefix_cons.mpr ⟨rfl,pref⟩
          have sub : [a,b] <:+: v :: y :: l := edge.trans pr.isInfix
          have nz : a ≠ z := by
            intro e
            exact fresh (e ▸ sub.subset (by simp : a ∈ [a,b]))
          have nq : q ≠ z := by
            rintro rfl
            obtain ⟨rfl,rfl⟩ := T.reserve zx (by omega) sub alt out
            have p := atHead rfl
            have eq := gate p.1 p.2
            rw [B.sym,alt.tx] at eq
            contradiction
          right
          refine ⟨a,b,q,?_,alt,fun h => (List.mem_cons.mp h).elim nq out,fun e => (nz e).elim⟩
          obtain ⟨u,t,g⟩ := edge
          exact ⟨z::u,t,congrArg (List.cons z) g⟩
      · right
        exact ⟨z,v,u,⟨[],m ++ [w],rfl⟩,tri,
          (fun h => (List.mem_cons.mp h).elim (B.ne tri.xd).symm out),fun _ => ⟨rfl,rfl⟩⟩

end PortRings.Board

/- All returns, including those when a pentagon has one missing link. -/

namespace PortRings.Board

variable {I : Type} {B : Board I} {x y z w : I} {l : List I} {s d : ℕ}

/-- Any failed move returns around an all-adjacent triangle or a five-ring
with one diagonal. The new vertex is z and the last two are x,y. -/
lemma Track.hit (T : B.Track x y l s d)
    (zx : B.E z x) (zy : z ≠ y)
    (gate : (B.c z x y = 1 ∧ s = 2 ∧ d ≤ 3) ∨ (B.c z x y = 0 ∧ d ≤ 2))
    (old : z ∈ x::y::l) :
    (∃ r, l = z::r ∧ B.Alt x y z) ∨
    ∃ a b r, l = a::b::z::r ∧ B.Five x y a b z := by
  have hz : z ∈ l := by simpa [B.ne zx,zy] using old
  obtain ⟨m,r,rfl⟩ := List.mem_iff_append.mp hz
  have pr : (y::m) ++ [z] <+: y::(m ++ z::r) := ⟨r,by simp⟩
  have pr' : (x::y::m) ++ [z] <+: x::y::(m ++ z::r) :=
    List.cons_prefix_cons.mpr ⟨rfl,pr⟩
  have nd := T.nd.sublist pr'.sublist
  have ch := front T.chain pr'
  have high := T.high z _ pr
  have low := T.low z _ pr
  let k := B.count x z (y::m)
  have miss : ¬ Wins ((y::m).length+2) k := B.forbid x z _ (by simp) nd ch zx
  have ku : k ≤ (y::m).length + 2 := B.count_le _ _ _
  have loop : B.Loop (x::y::m ++ [z]) k :=
    ⟨x,z,y::m,rfl,by simp,nd,ch,zx,rfl⟩
  have eq : k = B.c z x y + toll B.c x z (y::m) + B.c ((y::m).getLast?.getD x) z x := rfl
  have bound := B.bound ((y::m).getLast?.getD x) z x
  have smallk : k ≤ 1 := by
    by_contra! big
    exact miss (spaced big ku (by omega))
  have space : (y::m).length ≤ 4 * toll B.c x z (y::m) + d := by
    rcases low with h|⟨a,b,u,edge,alt,free,_⟩
    · exact h
    · exact (loop.no_detour smallk edge alt (fun h => free (pr'.subset h))).elim
  have size : 2 ≤ (y::m).length+2 ∧ (y::m).length+2 ≤ 8 := by omega
  have cases' : (m.length = 0 ∧ k = 0) ∨ (m.length = 2 ∧ k = 1) := by
    by_contra hn
    apply miss
    apply small size ku
    rw [List.length_cons] at *
    omega
  rcases cases' with ⟨h,hk⟩|⟨h,hk⟩
  · have := List.length_eq_zero_iff.mp h
    subst m
    left
    refine ⟨r,rfl,?_⟩
    have v : B.c z x y + B.c x y z + B.c y z x = 0 := by simpa [k,count,toll] using hk
    obtain ⟨e,f⟩ := (show B.E x y ∧ B.E y z by simpa using ch)
    exact ⟨e,B.rev zx,f,by rw [B.sym];omega,by omega,by rw [B.sym];omega⟩
  · obtain ⟨a,b,rfl⟩ := List.length_eq_two.mp h
    obtain ⟨e,f,g,j⟩ := (show B.E x y ∧ B.E y a ∧ B.E a b ∧ B.E b z by simpa using ch)
    right
    refine ⟨a,b,r,rfl,nd,e,f,g,j,zx,?_⟩
    simpa [k,count,toll,add_assoc] using hk

lemma Track.advanceB (T : B.Track x y l 2 d) (bound : d ≤ 3)
    (zx : B.E z x) (turn : B.c z x y = 1) (fresh : z ∉ x::y::l) :
    B.Track z x (y::l) 0 0 :=
  T.extend zx fresh (by decide) (by omega) (Or.inl ⟨by omega,by intros;omega⟩)

lemma Track.advanceA (T : B.Track x y l s d) (_bound : d ≤ 2)
    (safe : s ≠ 2 ∨ d ≠ 0)
    (zx : B.E z x) (turn : B.c z x y = 0) (fresh : z ∉ x::y::l) :
    B.Track z x (y::l) (min (s+1) 2) (d+1) :=
  T.extend zx fresh (by omega) (by omega) (Or.inl ⟨by omega,by intros;omega⟩)

lemma Track.mark (T : B.Track x y l 2 d)
    (turn : B.c z x y = 0) (fresh : z ∉ x::y::l)
    (tri : B.Alt z x w) (free : w ∉ x::y::l) :
    B.Track z x (y::l) 2 0 :=
  T.extend tri.xz fresh (by decide) (by omega) (Or.inr ⟨rfl,rfl,w,tri,free⟩)

end PortRings.Board

/- The flexible BAA schedule. An obstruction delays the next B or supplies a marked edge. -/

namespace PortRings.Board

variable {I : Type} {B : Board I} {x y u v w z : I} {l : List I} {d : ℕ}

/-- At x, no five-ring can start with a B turn from the port to y. -/
def Clear (B : Board I) (x y : I) (l : List I) : Prop :=
  ¬ ∃ a b e t, l = a::t ∧ B.Five x y a b e ∧ B.c e x y = 1

/-- A completed round leaves either the ordinary pair of adjacent turns
or an endpoint that cannot be obstructed by a five-ring. -/
def Ready (B : Board I) (x y : I) (l : List I) : Prop :=
  (B.Track x y l 2 2 ∧
    ∀ a b t, l = a :: b :: t → B.c x y a = 0 ∧ B.c y a b = 0) ∨
  (∃ d, d ≤ 3 ∧ B.Track x y l 2 d ∧ B.Clear x y l)

def Longer (B : Board I) (l : List I) : Prop :=
  ∃ x y t, B.Ready x y t ∧ l.length < t.length

/-- If there is any potential five-ring obstruction, just turn A.
No obstruction can then remain at the next endpoint. -/
lemma delay (T : B.Track x y l 2 2)
    (last : ∀ a b t, l = a :: b :: t → B.c x y a = 0 ∧ B.c y a b = 0)
    (bad : ¬ B.Clear x y l) : B.Longer l := by
  unfold Clear at bad
  obtain ⟨a,b,e,_,_,p,be⟩ := not_not.mp bad
  obtain ⟨u,xu,yu,turn⟩ := B.pick (B.rev T.edge) 0 (by decide)
  have t : B.c u x y = 0 := (B.sym _ _ _).trans turn
  have eu : e ≠ u := by rintro rfl; omega
  have fresh : u ∉ x :: y :: l := by
    intro h
    rcases T.hit (B.rev xu) yu.symm (Or.inr ⟨t,le_rfl⟩) h with
      ⟨_,_,tri⟩|⟨j,k,r,hist,q⟩
    · exact p.ban tri
    · obtain ⟨f,g⟩ := last _ _ _ hist
      have := q.cost
      exact p.exclusive q eu (by omega)
  have clear : B.Clear u x (y::l) := by
    rintro ⟨a',b',e',t',eq,q,turn'⟩
    obtain ⟨rfl,_⟩ := List.cons.inj eq
    exact p.exclusive q.rot eu (Or.inr turn')
  exact ⟨u,x,y :: l,Or.inr ⟨3,le_rfl,T.advanceA le_rfl (by decide) (B.rev xu) t fresh,clear⟩,
    by simp⟩

/-- The B step always succeeds at a clear endpoint. -/
lemma Clear.first (clear : B.Clear x y l) (T : B.Track x y l 2 d) (bound : d ≤ 3)
    (ux : B.E u x) (uy : u ≠ y) (t : B.c u x y = 1) :
    B.Track u x (y::l) 0 0 := by
  apply T.advanceB bound ux t
  intro old
  rcases T.hit ux uy (Or.inl ⟨t,rfl,bound⟩) old with
    ⟨_,_,tri⟩|⟨a,b,r,hist,q⟩
  · rw [B.sym,tri.tx] at t
    contradiction
  · exact clear ⟨a,b,u,b::u::r,hist,q,t⟩

/-- The A step just after the B cannot close a triangle. -/
lemma Clear.second (clear : B.Clear x y l) (T : B.Track u x (y::l) 0 0)
    (t : B.c u x y = 1) (vu : B.E v u) (vx : v ≠ x) (a : B.c v u x = 0) :
    B.Track v u (x::y::l) 1 1 := by
  apply T.advanceA (by decide) (by decide) vu a
  intro old
  rcases T.hit vu vx (Or.inr ⟨a,by decide⟩) old with
    ⟨r,hist,tri⟩|⟨j,k,r,hist,q⟩
  · obtain ⟨rfl,_⟩ := List.cons.inj hist
    rw [tri.tz] at t
    contradiction
  · obtain ⟨rfl,rest⟩ := List.cons.inj hist
    exact clear ⟨k,v,u,v::r,rest,q.rot,t⟩

/-- After B,A, the last A either succeeds or closes an all-A triangle. -/
lemma Clear.last (clear : B.Clear x y l) (T : B.Track v u (x::y::l) 1 1)
    (t : B.c u x y = 1) (a : B.c v u x = 0)
    (wv : B.E w v) (wu : w ≠ u) (b : B.c w v u = 0) :
    B.Longer l ∨ (x=w ∧ B.Alt v u x) := by
  by_cases old : w ∈ v::u::x::y::l
  · rcases T.hit wv wu (Or.inr ⟨b,by decide⟩) old with
      ⟨r,hist,tri⟩|⟨j,k,r,hist,q⟩
    · obtain ⟨rfl,_⟩ := List.cons.inj hist
      exact Or.inr ⟨rfl,tri⟩
    · obtain ⟨rfl,rest⟩ := List.cons.inj hist
      obtain ⟨rfl,rest'⟩ := List.cons.inj rest
      exact (clear ⟨w,v,u,r,rest',q.rot.rot,t⟩).elim
  left
  refine ⟨w,v,u::x::y::l,Or.inl ⟨T.advanceA (by decide) (by decide) wv b old,?_⟩,by simp; omega⟩
  intro i j r eq
  obtain ⟨rfl,rest⟩ := List.cons.inj eq
  obtain ⟨rfl,_⟩ := List.cons.inj rest
  exact ⟨b,a⟩

/-- Bypassing a triangle gives a marked adjacent turn. If both choices
from the root into the triangle would be diagonal, the other exits
from the two adjacent ports in u cannot both be missing. -/
lemma Clear.resolve (clear : B.Clear x y l)
    (T : B.Track x y l 2 d) (bound : d ≤ 3)
    (U : B.Track u x (y::l) 0 0) (V : B.Track v u (x::y::l) 1 1)
    (t : B.c u x y = 1) (tri : B.Alt v u x) :
    B.Longer l := by
  have nu := (List.nodup_cons.mp U.nd).1
  have nv : v ∉ x::y::l :=
    fun h => (List.nodup_cons.mp V.nd).1 (List.mem_cons_of_mem u h)
  have vy : v ≠ y := fun e => nv (by simp [e])
  by_cases turn : B.c v x y = 0
  · have clear' : B.Clear v x (y::l) := by
      rintro ⟨_,_,_,_,_,p,_⟩
      exact p.ban tri.turn.symm
    exact ⟨v,x,y::l,Or.inr ⟨0,by decide,T.mark turn nv tri.turn.symm nu,clear'⟩,by simp⟩
  have diag : B.c v x y = 1 := by have := B.bound v x y;omega
  obtain ⟨w,uw,wx,wv,h⟩ := B.split (B.rev tri.zd) (B.rev tri.xz)
    ((B.sym _ _ _).trans tri.tz)
  rcases h with left|right
  · have a : B.c w u x = 0 := (B.sym _ _ _).trans left
    have W := clear.second U t (B.rev uw) wx a
    obtain ⟨z,wz,uz,b⟩ := B.pick (B.rev W.edge) 0 (by decide)
    rcases clear.last W t a (B.rev wz) uz.symm ((B.sym _ _ _).trans b) with
      win|⟨_,alt⟩
    · exact win
    · exact (wv (double alt.turn.turn tri.turn.turn)).elim
  · have V' := clear.first T bound tri.xd vy diag
    have a : B.c u v x = 0 := tri.tx
    have U' := clear.second V' diag (B.rev tri.xz) (B.ne tri.zd) a
    rcases clear.last U' diag a (B.rev uw) wv ((B.sym _ _ _).trans right) with
      win|⟨eq,_⟩
    · exact win
    · exact (wx eq.symm).elim

lemma Ready.grow (ready : B.Ready x y l) : B.Longer l := by
  have get : B.Longer l ∨ ∃ d, d ≤ 3 ∧ B.Track x y l 2 d ∧ B.Clear x y l := by
    rcases ready with ⟨T,last⟩ | good
    · by_cases h : B.Clear x y l
      · exact Or.inr ⟨2,by decide,T,h⟩
      · exact Or.inl (delay T last h)
    · exact Or.inr good
  rcases get with result|⟨d,bound,T,clear⟩
  · exact result
  obtain ⟨u,xu,yu,b⟩ := B.pick (B.rev T.edge) 1 le_rfl
  have t : B.c u x y = 1 := (B.sym _ _ _).trans b
  have U := clear.first T bound (B.rev xu) yu.symm t
  obtain ⟨v,uv,xv,a⟩ := B.pick (B.rev U.edge) 0 (by decide)
  have s : B.c v u x = 0 := (B.sym _ _ _).trans a
  have V := clear.second U t (B.rev uv) xv.symm s
  obtain ⟨w,vw,uw,a'⟩ := B.pick (B.rev V.edge) 0 (by decide)
  rcases clear.last V t s (B.rev vw) uw.symm ((B.sym _ _ _).trans a') with
    win|⟨_,tri⟩
  · exact win
  · exact clear.resolve T bound U V t tri

lemma impossible [Fintype I] (e : B.E x y) : False := by
  have long (n : ℕ) : ∃ x y l, B.Ready x y l ∧ n ≤ l.length := by
    induction n with
    | zero => exact ⟨x,y,[],Or.inl ⟨start e,by simp⟩,le_rfl⟩
    | succ n ih =>
      obtain ⟨a,b,l,h,r⟩ := ih
      obtain ⟨u,v,m,k,t⟩ := h.grow
      exact ⟨u,v,m,k,by omega⟩
  obtain ⟨a,b,l,ready,len⟩ := long (Fintype.card I)
  have nd : (a::b::l).Nodup := by
    rcases ready with ⟨T,_⟩|⟨_,_,T,_⟩ <;> exact T.nd
  have := Fintype.card_le_of_injective _ nd.injective_get
  simp only [Fintype.card_fin,List.length_cons] at this
  omega

end PortRings.Board

/- Four linked ports suffice without any condition on the destination port. -/
open SimpleGraph
namespace PortRings
open OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H2_R1

/-- A nonempty finite packing of disjoint pentagons with a matching of
links at four or more ports of each pentagon has a power-of-two cycle. -/
theorem four_matched_ports {V I : Type} {G : SimpleGraph V}
    [Nonempty I] [Fintype I] (C : I → (cycleGraph 5).Copy G)
    (apart : ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j)))
    (M : I × Fin 5 → I × Fin 5) (back : Function.Involutive M)
    (wire : ∀ u, (M u).1 ≠ u.1 → G.Adj (C (M u).1 (M u).2) (C u.1 u.2))
    (live : ∀ x (i j : Fin 5), i ≠ j → (M (x,i)).1 ≠ x ∨ (M (x,j)).1 ≠ x) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  by_contra no
  obtain ⟨B,x,y,e⟩ := get_board apart back wire no live
  exact Board.impossible e

/-- In a subcubic graph four links per pentagon suffice, even if the
packing does not cover the graph. -/
theorem four_linked_ports {V I : Type} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] [Nonempty I] [Fintype I]
    (sub : ∀ v, G.degree v ≤ 3) (C : I → (cycleGraph 5).Copy G)
    (apart : ∀ i j, i ≠ j → Disjoint (Set.range (C i)) (Set.range (C j)))
    (linked :
      let live (i : I) (a : Fin 5) := ∃ j, j ≠ i ∧ ∃ b, G.Adj (C i a) (C j b)
      ∀ i a b, a ≠ b → live i a ∨ live i b) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨M,back,wire,val⟩ := read_matching sub C apart
  apply four_matched_ports C apart M back wire
  intro x i j ne
  have out (t : Fin 5) (h : ∃ y, y ≠ x ∧ ∃ q, G.Adj (C x t) (C y q)) :
      (M (x,t)).1 ≠ x := by
    obtain ⟨y,n,q,e⟩ := h
    rw [val (x,t) (y,q) ⟨n,e⟩]
    exact n
  exact (linked x i j ne).imp (out i) (out j)

end PortRings

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R2_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro n G _ _ cubic _ _ _ _ _ _ _ _ _ pack _ _
  obtain ⟨m,hm,C,apart,linked⟩ := pack
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨k,hk,cycle⟩ :=
    PortRings.four_linked_ports (fun x => (cubic x).le) C apart linked
  have large : 2 < 2^k :=
    lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨x,w,h,len⟩ := (cycleGraph_isContained_iff large).mp cycle
  exact ⟨k,x,w,hk,h,len⟩
