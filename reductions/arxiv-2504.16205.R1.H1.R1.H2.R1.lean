import OMAReductions.R_arxiv_2504_16205_R1_H1_R1
import Mathlib

/-!
# Gluing single-spoke bicirculants along one rim step at a time

Bonvicini, Pisanski and Žitnik, On the Hamiltonian Bicirculants,
https://arxiv.org/abs/2510.23420, Lemma 3.3 and Proposition 4.1.
The original conjecture is Conjecture 1 of https://arxiv.org/abs/2504.16205.

A cyclic list on a subgroup can be extended to the subgroup obtained by
adding any one rim step. The cosets are taken in consecutive order, keeping
the most recently inserted coset as an initial segment which is itself
cyclic. In that segment a rim edge is always available in either layer:
choose an interior vertex in that layer and use uniqueness of the spoke.
Cut there and insert the reversed translated segment. This also works for
involutions, and there is no requirement on regularity during the gluing.

We can bypass the quintic construction and induction on valence altogether.
Fix an inner rim step b distinct from its negative. If no cycle spans G,
every non-involutory outer step a must give an exceptional cubic component
with b. Thus every such a generates the same subgroup as b. Any extra
outer step inside this subgroup closes a spanning path. A step outside
must be an involution and joins two copies of the path at both ends.
No edge of that type in the second layer is required.

The only remaining ingredients are the cubic I-graph classification
(Bonvicini and Pisanski) and the paths in exceptional generalized Petersen
graphs (Alspach and Liu, Theorem 4.2), stated here in component coordinates.
See also Theorems 3.1 and 3.2 in Bonvicini, Pisanski and Žitnik,
All generalized rose window graphs are hamiltonian, arXiv:2504.16205.
-/

namespace OMA.R_arxiv_2504_16205_R1_H1_R1_H2_R1
open OMA.R_arxiv_2504_16205_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/280014
-- Credit: @zxcipo753 (walk_of_chain and hamiltonianCycle_of_chain)

private lemma walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) {u v : V},
      l.IsChain G.Adj → l.head? = some u → l.getLast? = some v →
      ∃ p : G.Walk u v, p.support = l
  | [], _, _, _, hu, _ => by simp at hu
  | [a], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: t, u, v, hch, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.isChain_cons_cons] at hch
    have hv' : (b :: t).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hv
    obtain ⟨q, hq⟩ := walk_of_chain (b :: t) hch.2 rfl hv'
    exact ⟨SimpleGraph.Walk.cons hch.1 q, by simp [hq]⟩

private lemma hamiltonianCycle_of_chain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : List V} {u v : V}
    (hch : l.IsChain G.Adj) (hnodup : l.Nodup)
    (hu : l.head? = some u) (hv : l.getLast? = some v)
    (hadj : G.Adj v u) (hall : ∀ w : V, w ∈ l) (hcard : 3 ≤ Fintype.card V) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨q, hq⟩ := walk_of_chain l hch hu hv
  let p : G.Walk v v := SimpleGraph.Walk.cons hadj q
  have hlen_l : l.length = Fintype.card V := by
    have hperm := List.perm_of_nodup_nodup_toFinset_eq hnodup Finset.univ.nodup_toList (by
      ext w
      simp [hall w])
    simpa [Finset.length_toList] using hperm.length_eq
  have hqlen : q.length + 1 = l.length := by
    rw [← hq, SimpleGraph.Walk.length_support]
  have hplen : p.length = Fintype.card V := by
    simp only [p, SimpleGraph.Walk.length_cons]
    omega
  have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hq ▸ hnodup)
  have hcyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    simpa [p] using hqpath
  refine ⟨v, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hcyc, hplen⟩



section
variable {V : Type} {G : SimpleGraph V}

lemma rotate_cycle {a b : List V}
    (hl : ((a ++ b) ++ (a ++ b)).IsChain G.Adj) :
    ((b ++ a) ++ (b ++ a)).IsChain G.Adj := by
  have h := List.isChain_append.mp hl
  have eq : ((a ++ b) ++ (a ++ b)).head? = (a ++ b).head? := by
    rw [List.head?_append]
    cases (a ++ b).head? <;> rfl
  have h3 := h.1.append hl (by rw [eq]; exact h.2.2)
  have h4 : (a ++ (((b ++ a) ++ (b ++ a)) ++ b)).IsChain G.Adj := by
    simpa only [List.append_assoc] using h3
  exact (List.isChain_append.mp (List.isChain_append.mp h4).2.1).1

lemma join_ends {s t : List V} {a b u v : V}
    (hs : s.IsChain G.Adj) (ht : t.IsChain G.Adj)
    (s1 : s.head? = some a) (s2 : s.getLast? = some b)
    (t1 : t.head? = some u) (t2 : t.getLast? = some v)
    (bu : G.Adj b u) (va : G.Adj v a) :
    ((s ++ t) ++ (s ++ t)).IsChain G.Adj := by
  have h := hs.append ht (by simpa [s2,t1])
  exact h.append h (by simpa [List.getLast?_append,List.head?_append,t2,s1])

lemma insert_copy (f : V → V) (fi : Function.Injective f)
    (fg : ∀ x y, G.Adj x y → G.Adj (f x) (f y))
    {a b t : List V} {u v : V}
    (hs : ((a ++ b) ++ (a ++ b)).IsChain G.Adj)
    (hc : ((a ++ b ++ t) ++ (a ++ b ++ t)).IsChain G.Adj)
    (hn : (a ++ b ++ t).Nodup)
    (hu : a.getLast? = some u) (hv : b.head? = some v)
    (eu : G.Adj u (f u)) (ev : G.Adj v (f v))
    (fresh : ∀ w ∈ a ++ b, f w ∉ a ++ b ++ t) :
    let s' := ((b ++ a).map f).reverse
    let t' := (b ++ t) ++ a
    (s' ++ s').IsChain G.Adj ∧ ((s' ++ t') ++ (s' ++ t')).IsChain G.Adj ∧
      (s' ++ t').Nodup := by
  have h1 := rotate_cycle hs
  rw [List.append_assoc a b t] at hc hn
  have h2 := rotate_cycle hc
  have h3 : (((b ++ a).map f).reverse ++ ((b ++ a).map f).reverse).IsChain G.Adj := by
    rw [← List.reverse_append,← List.map_append,List.isChain_reverse,List.isChain_map]
    exact h1.imp fun {x y} h => (fg x y h).symm
  refine ⟨h3,?_,?_⟩
  · exact join_ends (List.isChain_append.mp h3).1 (List.isChain_append.mp h2).1
      (by simp [hu]) (by simp [hv])
      (by simp [List.head?_append,hv]) (by simp [List.getLast?_append,hu]) ev.symm eu
  · have ht := List.nodup_append_comm.mp hn
    rw [← List.append_assoc a b t] at hn
    have hab := List.nodup_append_comm.mp (List.nodup_append.mp hn).1
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (hab.map fi),ht,?_⟩
    intro x hx y hy h
    subst y
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact fresh w (by simp only [List.mem_append] at hw ⊢;tauto)
      (by simp only [List.mem_append] at hy ⊢;tauto)
end


variable {m : ℕ} {G : SimpleGraph (ZMod m × Fin 2)}

lemma rim_cut (i : Fin 2) {s : List (ZMod m × Fin 2)}
    (hs : s.IsChain G.Adj) (hn : s.Nodup)
    (room : ∀ a b : ZMod m × Fin 2, ∃ w ∈ s, w.2 = i ∧ w ≠ a ∧ w ≠ b)
    (one : ∀ x y z, G.Adj x y → G.Adj x z → y.2 ≠ x.2 → z.2 ≠ x.2 → y = z) :
    ∃ (a b : List (ZMod m × Fin 2)) (u v : ZMod m × Fin 2),
      s = a ++ b ∧ a.getLast? = some u ∧ b.head? = some v ∧ u.2 = i ∧ v.2 = i := by
  obtain ⟨w,hw,wi,wl,wr⟩ := room (s.head?.getD (0,0)) (s.getLast?.getD (0,0))
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hw
  obtain ⟨v,t,rfl⟩ : ∃ v t, b = v :: t := by
    cases b with
    | nil => simp at wr
    | cons v t => exact ⟨v,t,rfl⟩
  have ane : a ≠ [] := by rintro rfl; simp at wl
  obtain ⟨u,hu⟩ : ∃ u, a.getLast? = some u := by
    cases h : a.getLast? with
    | none => exact (ane (List.getLast?_eq_none_iff.mp h)).elim
    | some u => exact ⟨u,rfl⟩
  by_cases ui : u.2 = i
  · exact ⟨a,w::v::t,u,w,rfl,hu,rfl,ui,wi⟩
  have uw := (List.isChain_append.mp hs).2.2 u hu w rfl
  have wv := (List.isChain_cons_cons.mp (List.isChain_append.mp hs).2.1).1
  have vi : v.2 = i := by
    by_contra bad
    have eq := one w u v uw.symm wv (by rwa [wi]) (by rwa [wi])
    have um : u ∈ a := by
      obtain ⟨q,hq⟩ := List.getLast?_eq_some_iff.mp hu
      simp [hq]
    exact (List.nodup_append.mp hn).2.2 u um v (by simp) eq
  exact ⟨a ++ [w],v::t,w,v,by simp,by simp,rfl,wi,vi⟩

section Coset
variable [NeZero m]

lemma spoke_unique (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    {c : ZMod m} (sp : ∀ y, G.Adj (0,0) (y,1) ↔ y = c) :
    ∀ x y z, G.Adj x y → G.Adj x z → y.2 ≠ x.2 → z.2 ≠ x.2 → y = z := by
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ hy hz yi zi
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at yi zi
  · rw [adj_iff_base inv] at hy hz
    replace hy := (sp _).mp hy
    replace hz := (sp _).mp hz
    exact Prod.ext (by change y = z;linear_combination hy - hz) rfl
  · rw [SimpleGraph.adj_comm,adj_iff_base inv] at hy hz
    replace hy := (sp _).mp hy
    replace hz := (sp _).mp hz
    exact Prod.ext (by change y = z;linear_combination hz - hy) rfl


lemma coset_period (S : AddSubgroup (ZMod m)) (r : ZMod m) :
    ∃ n : ℕ, 0 < n ∧ (n : ZMod m) * r ∈ S ∧
      (∀ k : ℕ, 0 < k → (k : ZMod m) * r ∈ S → n ≤ k) := by
  classical
  have h : ∃ k : ℕ, 0 < k ∧ (k : ZMod m) * r ∈ S := ⟨m,NeZero.pos m,by simp⟩
  exact ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun k pos hk => Nat.find_min' h ⟨pos,hk⟩⟩

lemma coset_group (S : AddSubgroup (ZMod m)) (r : ZMod m) {n : ℕ}
    (hn : 0 < n) (nr : (n : ZMod m) * r ∈ S) :
    ∃ T : AddSubgroup (ZMod m), S ≤ T ∧ r ∈ T ∧
      ∀ x, x ∈ T ↔ ∃ j : ℕ, j < n ∧ x - (j : ZMod m) * r ∈ S := by
  let T : AddSubgroup (ZMod m) :=
    { carrier := {x | ∃ a : ZMod m, x - a * r ∈ S}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro x y ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨a+b,by rw [add_mul,add_sub_add_comm];exact S.add_mem ha hb⟩
      neg_mem' := by
        rintro x ⟨a,ha⟩
        exact ⟨-a,by convert S.neg_mem ha using 1;ring⟩ }
  refine ⟨T,fun x hx => ⟨0,by simpa using hx⟩,⟨1,by simp⟩,fun x => ?_⟩
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a.val % n,Nat.mod_lt _ hn,?_⟩
    have h := S.nsmul_mem nr (a.val / n)
    rw [nsmul_eq_mul] at h
    have e : (a.val % n : ℕ) + n * (a.val / n) = a.val := Nat.mod_add_div _ _
    have ez := congrArg (fun t : ℕ => (t : ZMod m)) e
    push_cast at ez
    rw [ZMod.natCast_zmod_val] at ez
    convert S.add_mem ha h using 1
    linear_combination -r * ez
  · rintro ⟨j,_,hj⟩
    exact ⟨j,hj⟩

end Coset

lemma room_three {S : AddSubgroup (ZMod m)} {r : ZMod m}
    (hr : r ∈ S) (ne : r ≠ -r) (off : Fin 2 → ZMod m) (t : ZMod m)
    {s : List (ZMod m × Fin 2)}
    (hs : ∀ w : ZMod m × Fin 2, w ∈ s ↔ w.1 - off w.2 - t ∈ S)
    (i : Fin 2) (a b : ZMod m × Fin 2) :
    ∃ w ∈ s, w.2 = i ∧ w ≠ a ∧ w ≠ b := by
  let W (x : ZMod m) := (x + t + off i,i)
  have mem (x) (hx : x ∈ S) : W x ∈ s := (hs _).mpr (by simpa [W] using hx)
  have inj : Function.Injective W := by
    intro x y h
    simpa [W] using h
  have rz : r ≠ 0 := by intro e; rw [e,neg_zero] at ne; contradiction
  have e1 : W r ≠ W 0 := inj.ne rz
  have e2 : W (-r) ≠ W 0 := inj.ne (neg_ne_zero.mpr rz)
  have e3 : W r ≠ W (-r) := inj.ne ne
  by_cases q : W 0 ≠ a ∧ W 0 ≠ b
  · exact ⟨_,mem 0 S.zero_mem,rfl,q⟩
  by_cases u : W r ≠ a ∧ W r ≠ b
  · exact ⟨_,mem r hr,rfl,u⟩
  exact ⟨_,mem _ (S.neg_mem hr),rfl,by grind⟩


variable [NeZero m]

set_option maxHeartbeats 800000 in
theorem grow (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    (one : ∀ x y z, G.Adj x y → G.Adj x z → y.2 ≠ x.2 → z.2 ≠ x.2 → y = z)
    (S : AddSubgroup (ZMod m)) (off : Fin 2 → ZMod m) {r g : ZMod m}
    (hg : g ∈ S) (ne : g ≠ -g) (i : Fin 2) (edge : G.Adj (0,i) (r,i))
    (l : List (ZMod m × Fin 2)) (lc : (l ++ l).IsChain G.Adj) (ln : l.Nodup)
    (lm : ∀ w : ZMod m × Fin 2, w ∈ l ↔ w.1 - off w.2 ∈ S) :
    ∃ T : AddSubgroup (ZMod m), S ≤ T ∧ r ∈ T ∧
      ∃ L : List (ZMod m × Fin 2), (L ++ L).IsChain G.Adj ∧ L.Nodup ∧
        ∀ w : ZMod m × Fin 2, w ∈ L ↔ w.1 - off w.2 ∈ T := by
  obtain ⟨n,pos,nr,least⟩ := coset_period S r
  obtain ⟨T,le,rt,cover⟩ := coset_group S r pos nr
  let f (w : ZMod m × Fin 2) := (w.1 + r, w.2)
  have fi : Function.Injective f := by
    rintro ⟨x,j⟩ ⟨y,k⟩ h
    simpa [f] using h
  have fg : ∀ x y, G.Adj x y → G.Adj (f x) (f y) := adj_add inv r
  have jump (u : ZMod m × Fin 2) (h : u.2 = i) : G.Adj u (f u) := by
    rcases u with ⟨x,j⟩
    change j = i at h
    subst j
    simpa [f,add_comm] using adj_add inv x _ _ edge
  let P (k : ℕ) (w : ZMod m × Fin 2) := w.1 - off w.2 - (k : ZMod m)*r ∈ S
  have move (k : ℕ) (w) : P (k+1) (f w) ↔ P k w := by
    unfold P f
    dsimp
    push_cast
    rw [show w.1 + r - off w.2 - ((k : ZMod m)+1)*r =
      w.1 - off w.2 - (k : ZMod m)*r by ring]
  have aux (k : ℕ) (hk : k < n) :
      ∃ s t : List (ZMod m × Fin 2), (s ++ s).IsChain G.Adj ∧
        ((s ++ t) ++ (s ++ t)).IsChain G.Adj ∧ (s ++ t).Nodup ∧
        (∀ w, w ∈ s ↔ P k w) ∧ (∀ w, w ∈ s ++ t ↔ ∃ j ≤ k, P j w) := by
    induction k with
    | zero =>
      refine ⟨l,[],lc,by simpa,by simpa,?_,?_⟩ <;> intro w <;> simp [P,lm]
    | succ k ih =>
      obtain ⟨s,t,sc,stc,stn,sm,stm⟩ := ih (by omega)
      obtain ⟨a,b,u,v,rfl,hu,hv,ui,vi⟩ := rim_cut i (List.isChain_append.mp sc).1
        (List.nodup_append.mp stn).1 (room_three hg ne off ((k:ZMod m)*r) sm i) one
      have fresh : ∀ w ∈ a ++ b, f w ∉ a ++ b ++ t := by
        intro w hw h
        obtain ⟨j,hj,hj'⟩ := (stm _).mp h
        have hq := (move k w).mpr ((sm w).mp hw)
        have hs : ((↑(k+1-j : ℕ) : ZMod m) * r) ∈ S := by
          rw [Nat.cast_sub (by omega : j ≤ k+1)]
          unfold P at hq hj'
          convert S.sub_mem hj' hq using 1
          push_cast
          ring
        have := least _ (by omega : 0 < k+1-j) hs
        omega
      obtain ⟨cc,cc',nd⟩ := insert_copy f fi fg sc stc stn hu hv (jump u ui) (jump v vi) fresh
      let z := ((b ++ a).map f).reverse
      have zm (w) : w ∈ z ↔ P (k+1) w := by
        simp only [z,List.mem_reverse,List.mem_map,List.mem_append]
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact (move k y).mpr ((sm y).mp (by simpa [or_comm] using hy))
        · intro h
          let y := (w.1-r,w.2)
          have e : f y = w := by simp [y,f]
          have hy := (sm y).mpr ((move k y).mp (e.symm ▸ h))
          exact ⟨y,by simpa [or_comm] using hy,e⟩
      refine ⟨z, (b ++ t) ++ a,cc,cc',nd,zm,?_⟩
      intro w
      have rot : w ∈ (b ++ t) ++ a ↔ w ∈ a ++ b ++ t := by
        simp only [List.mem_append];tauto
      rw [List.mem_append,rot,zm,stm]
      constructor
      · rintro (h|⟨j,hj,h⟩)
        · exact ⟨_,le_rfl,h⟩
        · exact ⟨j,by omega,h⟩
      · rintro ⟨j,hj,h⟩
        rcases eq_or_ne j (k+1) with rfl|hj'
        · exact Or.inl h
        · exact Or.inr ⟨j,by omega,h⟩
  obtain ⟨s,t,_,c,h,mem⟩ := aux (n-1) (by omega)
  refine ⟨T,le,rt,s ++ t,c,h,?_⟩
  intro w
  rw [mem.2,cover]
  exact exists_congr fun j => and_congr_left' (by omega)


theorem span_all (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    (conn : G.Connected) (c : ZMod m) (sp : ∀ y, G.Adj (0,0) (y,1) ↔ y = c)
    (S : AddSubgroup (ZMod m)) {g : ZMod m} (hg : g ∈ S) (ne : g ≠ -g)
    (seed : ∃ l : List (ZMod m × Fin 2), (l ++ l).IsChain G.Adj ∧ l.Nodup ∧
      ∀ w : ZMod m × Fin 2, w ∈ l ↔ w.1 - (if w.2 = 0 then 0 else c) ∈ S) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  classical
  let off (i : Fin 2) := if i = 0 then 0 else c
  let A : Set (AddSubgroup (ZMod m)) := {T | g ∈ T ∧
    ∃ l : List (ZMod m × Fin 2), (l ++ l).IsChain G.Adj ∧ l.Nodup ∧
      ∀ w : ZMod m × Fin 2, w ∈ l ↔ w.1 - off w.2 ∈ T}
  obtain ⟨U,hu⟩ := (Set.toFinite A).exists_maximal ⟨S,hg,seed⟩
  obtain ⟨gu,l,lc,ln,lm⟩ := hu.prop
  have rim (r : ZMod m) (i : Fin 2) (edge : G.Adj (0,i) (r,i)) : r ∈ U := by
    obtain ⟨T,le,rt,good⟩ := grow inv (spoke_unique inv sp) U off gu ne i edge l lc ln lm
    exact hu.le_of_ge (y := T) ⟨le gu,good⟩ le rt
  let pos (w : ZMod m × Fin 2) := w.1 - off w.2
  have step (u v) (h : G.Adj u v) : pos v - pos u ∈ U := by
    rcases u with ⟨x,i⟩
    rcases v with ⟨y,j⟩
    by_cases ij : i = j
    · subst j
      simpa [pos] using rim (y-x) i ((adj_iff_base inv x y i i).mp h)
    have cases := (by decide : ∀ i j : Fin 2, i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) i j ij
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have e := (sp _).mp ((adj_iff_base inv x y 0 1).mp h)
      have eq : pos (y,1) - pos (x,0) = 0 := by simp [pos,off,← e]
      rw [eq]; exact U.zero_mem
    · have e := (sp _).mp ((adj_iff_base inv y x 0 1).mp h.symm)
      have eq : pos (y,0) - pos (x,1) = 0 := by simp [pos,off,← e]
      rw [eq]; exact U.zero_mem
  have along (u v) (p : G.Walk u v) : pos u ∈ U → pos v ∈ U := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro mem
      exact ih (by simpa using U.add_mem (step _ _ h) mem)
  have all (w) : w ∈ l := by
    obtain ⟨p⟩ := conn.preconnected (0,0) w
    exact (lm _).mpr (along _ _ p (by simp [pos,off]))
  have nn : l ≠ [] := List.ne_nil_of_mem (all (0,0))
  have ends := List.isChain_append.mp lc
  have hcard : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    have hm : 1 < m := by
      by_contra! hm
      have e : g = -g := ZMod.val_injective m (by have := g.val_lt;have := (-g).val_lt;omega)
      exact ne e
    simp [ZMod.card]
    omega
  exact hamiltonianCycle_of_chain ends.1 ln (List.head?_eq_some_head nn)
    (List.getLast?_eq_some_getLast nn) (ends.2.2 _ (List.getLast?_eq_some_getLast nn)
      _ (List.head?_eq_some_head nn)) all hcard


lemma rim_choice (R : Finset (ZMod m)) (size : 3 ≤ R.card) (nz : 0 ∉ R) :
    ∃ a ∈ R, a ≠ -a ∧ ∃ t ∈ R, t ≠ a ∧ t ≠ -a := by
  have ex : ∃ a ∈ R, a ≠ -a := by
    by_contra! h
    have small : R.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have e (x) (hx : x ∈ R) : x.val = m - x.val := by
        have : NeZero x := ⟨by rintro rfl;exact nz hx⟩
        exact (congrArg ZMod.val (h x hx)).trans (ZMod.val_neg_of_ne_zero x)
      apply ZMod.val_injective
      have ea := e a ha
      have eb := e b hb
      omega
    omega
  obtain ⟨a,ha,na⟩ := ex
  obtain ⟨t,ht,h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,-a} : Finset _).card < R.card by rw [Finset.card_pair na];omega)
  exact ⟨a,ha,na,t,ht,by simpa using h⟩

lemma double_path (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    {c t : ZMod m} (S : AddSubgroup (ZMod m)) (ht : t ∉ S) (neg : t = -t)
    (edge : G.Adj (0,0) (t,0)) {l : List (ZMod m × Fin 2)} {w : ZMod m}
    (ch : l.IsChain G.Adj) (nd : l.Nodup) (first : l.head? = some (0,0))
    (last : l.getLast? = some (w,0))
    (mem : ∀ x : ZMod m × Fin 2, x ∈ l ↔ x.1 - (if x.2 = 0 then 0 else c) ∈ S) :
    ∃ T : AddSubgroup (ZMod m), S ≤ T ∧
      ∃ z : List (ZMod m × Fin 2), (z ++ z).IsChain G.Adj ∧ z.Nodup ∧
        ∀ x : ZMod m × Fin 2, x ∈ z ↔ x.1 - (if x.2 = 0 then 0 else c) ∈ T := by
  have two : (↑(2 : ℕ) : ZMod m) * t ∈ S := by
    have h : t + t = 0 := eq_neg_iff_add_eq_zero.mp neg
    simp [two_mul,h]
  obtain ⟨T,le,_,cover⟩ := coset_group S t (by decide : 0 < 2) two
  let f (x : ZMod m × Fin 2) := (x.1+t,x.2)
  have fi : Function.Injective f := by rintro ⟨x,i⟩ ⟨y,j⟩ h;simpa [f] using h
  have tr : (l.map f).reverse.IsChain G.Adj := by
    rw [List.isChain_reverse,List.isChain_map]
    exact ch.imp fun {x y} h => (adj_add inv t x y h).symm
  let pos (x : ZMod m × Fin 2) := x.1 - (if x.2 = 0 then 0 else c)
  have mt (x) : x ∈ (l.map f).reverse ↔ pos x - t ∈ S := by
    simp only [List.mem_reverse,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      convert (mem y).mp hy using 1
      unfold pos f
      dsimp
      ring
    · intro h
      refine ⟨(x.1-t,x.2),(mem _).mpr ?_,by simp [f]⟩
      convert h using 1
      unfold pos
      dsimp
      ring
  refine ⟨T,le,l ++ (l.map f).reverse,?_,?_,?_⟩
  · exact join_ends ch tr first last
      (show (l.map f).reverse.head? = some (w+t,0) by simp [last,f])
      (show (l.map f).reverse.getLast? = some (t,0) by simp [first,f])
      (by simpa [add_comm] using adj_add inv w _ _ edge) edge.symm
  · refine List.nodup_append.mpr ⟨nd,List.nodup_reverse.mpr (nd.map fi),?_⟩
    rintro x hx y hy rfl
    have h : pos x ∈ S := (mem _).mp hx
    exact ht (by simpa using S.sub_mem h ((mt _).mp hy))
  · intro x
    rw [List.mem_append,mt,mem,cover]
    change pos x ∈ S ∨ pos x - t ∈ S ↔ ∃ j : ℕ, j < 2 ∧ pos x - j * t ∈ S
    constructor
    · rintro (h|h)
      · exact ⟨0,by decide,by simpa⟩
      · exact ⟨1,by decide,by simpa⟩
    · rintro ⟨j,hj,h⟩
      interval_cases j
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)


/-- The connected I-graph classification on the component of the origin. -/
def H1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (c a b : ZMod m),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2)) →
    G.Adj (0,0) (c,1) → G.Adj (0,0) (a,0) → G.Adj (0,1) (b,1) →
    a ≠ -a → b ≠ -b →
    ¬ (AddSubgroup.zmultiples a = AddSubgroup.zmultiples b ∧
      addOrderOf a % 6 = 5 ∧ 3*a ≠ 0 ∧
      (a = 2*b ∨ a = -(2*b) ∨ b = 2*a ∨ b = -(2*a))) →
    ∃ l : List (ZMod m × Fin 2), (l ++ l).IsChain G.Adj ∧ l.Nodup ∧
      ∀ w : ZMod m × Fin 2, w ∈ l ↔
        w.1 - (if w.2 = 0 then 0 else c) ∈ AddSubgroup.closure ({a,b} : Set (ZMod m))

/-- Alspach–Liu paths for two nonadjacent vertices in the first rim. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (c a b : ZMod m),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2)) →
    G.Adj (0,0) (c,1) → G.Adj (0,0) (a,0) → G.Adj (0,1) (b,1) →
    a ≠ -a → b ≠ -b →
    (AddSubgroup.zmultiples a = AddSubgroup.zmultiples b ∧
      addOrderOf a % 6 = 5 ∧ 3*a ≠ 0 ∧
      (a = 2*b ∨ a = -(2*b) ∨ b = 2*a ∨ b = -(2*a))) →
    ∀ t ∈ AddSubgroup.zmultiples a, t ≠ 0 → t ≠ a → t ≠ -a →
    ∃ l : List (ZMod m × Fin 2), l.IsChain G.Adj ∧ l.Nodup ∧ l.head? = some (0,0) ∧
      l.getLast? = some (t,0) ∧ ∀ w : ZMod m × Fin 2, w ∈ l ↔
        w.1 - (if w.2 = 0 then 0 else c) ∈ AddSubgroup.zmultiples a


set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R1_H1_R1.H2 := by
  intro cubic paths m _ G d inv reg degree conn spoke _ _ _
  obtain ⟨c,sp⟩ := spoke
  have spoke0 := (sp c).mpr rfl
  obtain ⟨R,S,T,hR,hS,hT,_,_,nr,nt,rs,ts⟩ := bicirculant_representation G d inv reg
  have sc : S = {c} := by
    ext x
    simpa using ((hS 0 x).symm.trans (sp x))
  rw [sc,Finset.card_singleton] at rs ts
  obtain ⟨a,ha,na,t,ht,ta,tn⟩ := rim_choice R (by omega) nr
  obtain ⟨b,hb,nb,_⟩ := rim_choice T (by omega) nt
  have inner : G.Adj (0,1) (b,1) := (hT _ _).mpr (by simpa using hb)
  have outer (x) (h : x ∈ R) : G.Adj (0,0) (x,0) := (hR _ _).mpr (by simpa using h)
  by_contra no
  have exceptional (a : ZMod m) (ha : a ∈ R) (na : a ≠ -a) :
      (AddSubgroup.zmultiples a = AddSubgroup.zmultiples b ∧
      addOrderOf a % 6 = 5 ∧ 3*a ≠ 0 ∧
      (a = 2*b ∨ a = -(2*b) ∨ b = 2*a ∨ b = -(2*a))) := by
    by_contra good
    have cycle := cubic m G c a b inv spoke0 (outer a ha) inner na nb good
    exact no (span_all inv conn c sp _ (AddSubgroup.subset_closure (by simp :
      a ∈ ({a,b} : Set (ZMod m)))) na cycle)
  have e := exceptional a ha na
  have path := paths m G c a b inv spoke0 (outer a ha) inner na nb e
  let U := AddSubgroup.zmultiples a
  have au : a ∈ U := AddSubgroup.mem_zmultiples a
  have tz : t ≠ 0 := by rintro rfl;exact nr ht
  by_cases inside : t ∈ U
  · obtain ⟨l,ch,nd,first,last,mem⟩ := path t inside tz ta tn
    have lc : (l ++ l).IsChain G.Adj := ch.append ch (by
      simpa [first,last] using (outer t ht).symm)
    exact no (span_all inv conn c sp U au na ⟨l,lc,nd,mem⟩)
  · have invol : t = -t := by
      by_contra neu
      have eq := (exceptional t ht neu).1.trans e.1.symm
      exact inside (show t ∈ AddSubgroup.zmultiples a by
        rw [← eq];exact AddSubgroup.mem_zmultiples t)
    have az : a ≠ 0 := by rintro rfl;exact nr ha
    have dz : 2*a ≠ 0 := by
      rw [two_mul]
      exact fun h => na (eq_neg_iff_add_eq_zero.mpr h)
    have da : 2*a ≠ a := by simpa [two_mul] using az
    have dn : 2*a ≠ -a := by
      intro h
      exact e.2.2.1 (by linear_combination h)
    obtain ⟨l,ch,nd,first,last,mem⟩ := path (2*a) (by rw [two_mul];exact U.add_mem au au) dz da dn
    obtain ⟨V,le,seed⟩ := double_path inv U inside invol (outer t ht) ch nd first last mem
    exact no (span_all inv conn c sp V (le au) na seed)

end OMA.R_arxiv_2504_16205_R1_H1_R1_H2_R1
