import OMAReductions.R_mo_251558_R3
import Mathlib

-- Reduction mo-251558.R3.H2.R1 of step mo-251558.R3.H2
-- Credit: @MonMothma1ABY

/-!
# A bounded obstruction in the higher-degree path case

Reduce to an ordered set covered by labeled rows. First minimize the number
of rows and then the number of incidences, keeping at least three contacts
per row. Every row now has a private point and any row meeting another
row is a triple. The obstruction in the parent is inherited by this cover.

Take a smallest subfamily failing the expansion test. For m rows with
union size 3m-d, deleting any row restores expansion, so that row has
at most 5-d private points. It has at least one. Thus d is 3 or 4 and
every row in this subfamily is a triple. Counting each nonprivate point
at least twice gives m ≤ 6 for d = 3 and m ≤ 4 for d = 4.

The two remaining questions concern orders of points with marked jumps.
H2 treats the presence of a deficit-four configuration. H1 treats the
deficit-three case when there is no such configuration anywhere in the
cover. The bound is on the distinguished subfamily, not the whole cover.
In each question, W uses only original points. A transition out of x in J
is paid for with a fresh label f x meeting both of its ends. Its expansion
adds one vertex, so more jumps than omitted points suffice. The proof
below constructs the corresponding simple walk, even for adjacent jumps.
-/

namespace OMA.R_mo_251558_R3_H2_R1

namespace HubCore
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Keep a minimum cover, then a minimum set of incidences in that cover.
Every surviving row has a private contact. A row sharing any contact with
another row has exactly three retained contacts. -/
theorem thin (U A : Finset V) (D : V → Finset V)
    (large : ∀ h ∈ A, 3 ≤ (D h).card) (cov : U ⊆ A.biUnion D) :
    ∃ B ⊆ A, ∃ F : V → Finset V, U ⊆ B.biUnion F ∧
      (∀ h ∈ B, F h ⊆ D h ∧ 3 ≤ (F h).card) ∧
      (∀ h ∈ B, ∃ x ∈ F h, ∀ g ∈ B, x ∈ F g → g = h) ∧
      (∀ h ∈ B, ∀ g ∈ B, h ≠ g → ∀ x ∈ F h, x ∈ F g → (F h).card = 3) := by
  classical
  obtain ⟨B,hB,hmin⟩ := exists_min_image (A.powerset.filter fun B => U ⊆ B.biUnion D)
    Finset.card ⟨A,by simp [cov]⟩
  obtain ⟨sb,cb⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp sb
  let ok (F : V → Finset V) := U ⊆ B.biUnion F ∧
    ∀ h ∈ B, F h ⊆ D h ∧ 3 ≤ (F h).card
  have okD : ok D := ⟨cb,fun h m => ⟨Subset.rfl,large h (sub m)⟩⟩
  obtain ⟨F,hF,fmin⟩ := exists_min_image (univ.filter ok)
    (fun F => ∑ h ∈ B, (F h).card) ⟨D,mem_filter.mpr ⟨mem_univ _,okD⟩⟩
  obtain ⟨cf,df⟩ := (mem_filter.mp hF).2
  refine ⟨B,sub,F,cf,df,?_,?_⟩
  · intro h mh
    by_contra! no
    have ce : U ⊆ (B.erase h).biUnion D := by
      intro x mx
      obtain ⟨g,mg,hx⟩ := mem_biUnion.mp (cf mx)
      by_cases e : g = h
      · subst g
        obtain ⟨r,mr,hr,ne⟩ := no x hx
        exact mem_biUnion.mpr ⟨r,mem_erase.mpr ⟨ne,mr⟩,(df r mr).1 hr⟩
      exact mem_biUnion.mpr ⟨g,mem_erase.mpr ⟨e,mg⟩,(df g mg).1 hx⟩
    have v := hmin (B.erase h) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset h B).trans sub),ce⟩)
    exact (card_erase_lt_of_mem mh).not_ge v
  · intro h mh g mg ne x hx gx
    have low := (df h mh).2
    by_contra bad
    let R := Function.update F h ((F h).erase x)
    have r1 : R h = (F h).erase x := by simp [R]
    have r2 (j : V) (e : j ≠ h) : R j = F j := Function.update_of_ne e _ _
    have okR : ok R := by
      constructor
      · intro y my
        obtain ⟨j,mj,hj⟩ := mem_biUnion.mp (cf my)
        by_cases e : j = h
        · subst j
          by_cases d : y = x
          · subst y
            exact mem_biUnion.mpr ⟨g,mg,by rw [r2 g ne.symm];exact gx⟩
          exact mem_biUnion.mpr ⟨h,mh,by rw [r1];exact mem_erase.mpr ⟨d,hj⟩⟩
        exact mem_biUnion.mpr ⟨j,mj,by rw [r2 j e];exact hj⟩
      · intro j mj
        by_cases e : j = h
        · subst j
          rw [r1]
          exact ⟨(erase_subset _ _).trans (df h mh).1, by rw [card_erase_of_mem hx];omega⟩
        rw [r2 j e]
        exact df j mj
    have small := fmin R (mem_filter.mpr ⟨mem_univ _,okR⟩)
    have eq : ∑ j ∈ B.erase h, (R j).card = ∑ j ∈ B.erase h, (F j).card := by
      apply sum_congr rfl
      intro j mj
      rw [r2 j (mem_erase.mp mj).1]
    have u := sum_erase_add B (fun i => (F i).card) mh
    have v := sum_erase_add B (fun i => (R i).card) mh
    rw [eq,r1,card_erase_of_mem hx] at v
    omega

omit [Fintype V] in
/-- Count one incidence at each covered vertex, and a second one
unless that vertex belongs to just one row. -/
lemma count_twice (S : Finset V) (F : V → Finset V) :
    2 * (S.biUnion F).card ≤
      ∑ h ∈ S, ((F h).card + (F h \ (S.erase h).biUnion F).card) := by
  classical
  let U := S.biUnion F
  let val (x h : V) : ℕ :=
    (if x ∈ F h then 1 else 0) + if x ∈ F h \ (S.erase h).biUnion F then 1 else 0
  have price (x : V) (mx : x ∈ U) : 2 ≤ ∑ h ∈ S, val x h := by
    obtain ⟨h,mh,hx⟩ := mem_biUnion.mp mx
    by_cases other : x ∈ (S.erase h).biUnion F
    · obtain ⟨j,mj,hj⟩ := mem_biUnion.mp other
      have a : 1 ≤ val x h := by simp [val,hx]
      have b : 1 ≤ val x j := by simp [val,hj]
      have c := single_le_sum (f := val x) (fun _ _ => Nat.zero_le _) mj
      have eq := sum_erase_add S (val x) mh
      omega
    · have a : 2 ≤ val x h := by
        unfold val
        rw [if_pos hx,if_pos (mem_sdiff.mpr ⟨hx,other⟩)]
      exact a.trans (single_le_sum (fun _ _ => Nat.zero_le _) mh)
  have calc_h (h : V) (mh : h ∈ S) :
      ∑ x ∈ U, val x h = (F h).card + (F h \ (S.erase h).biUnion F).card := by
    have i : F h ⊆ U := fun x hx => mem_biUnion.mpr ⟨h,mh,hx⟩
    have aux (E : Finset V) (sub : E ⊆ U) :
        (∑ x ∈ U, if x ∈ E then 1 else 0 : ℕ) = E.card := by
      rw [← card_filter]
      congr 1
      ext y
      exact mem_filter.trans (and_iff_right_of_imp (fun h => sub h))
    unfold val
    rw [sum_add_distrib,aux _ i,aux _ (sdiff_subset.trans i)]
  calc
    _ = ∑ _x ∈ U, (2:ℕ) := by simp [U,mul_comm]
    _ ≤ ∑ x ∈ U, ∑ h ∈ S, val x h := sum_le_sum price
    _ = _ := by rw [sum_comm];exact sum_congr rfl calc_h

omit [Fintype V] in
/-- Minimal failures have only two possible deficits and at most six rows.
For deficit four, each row has a unique private position in the family. -/
theorem small_core (B : Finset V) (F : V → Finset V)
    (size : ∀ h ∈ B, 3 ≤ (F h).card)
    (uniq : ∀ h ∈ B, ∃ x ∈ F h, ∀ g ∈ B, x ∈ F g → g = h)
    (tight : ∀ h ∈ B, ∀ g ∈ B, h ≠ g → ∀ x ∈ F h, x ∈ F g → (F h).card = 3)
    (fail : ∃ S ⊆ B, S.Nonempty ∧ (S.biUnion F).card ≤ 3*(S.card-1)) :
    ∃ S ⊆ B, 3 ≤ S.card ∧ (∀ h ∈ S, (F h).card = 3) ∧
      ((S.card ≤ 6 ∧ (S.biUnion F).card+3 = 3*S.card ∧
        ∀ h ∈ S, (F h \ (S.erase h).biUnion F).card ≤ 2) ∨
       (S.card ≤ 4 ∧ (S.biUnion F).card+4 = 3*S.card ∧
        ∀ h ∈ S, (F h \ (S.erase h).biUnion F).card = 1)) := by
  classical
  let bad := B.powerset.filter fun S => S.Nonempty ∧ (S.biUnion F).card ≤ 3*(S.card-1)
  have ex : bad.Nonempty := by
    obtain ⟨S,sb,hs,fs⟩ := fail
    exact ⟨S,mem_filter.mpr ⟨mem_powerset.mpr sb,hs,fs⟩⟩
  obtain ⟨S,ms,mini⟩ := exists_min_image bad Finset.card ex
  obtain ⟨ps,ns,fs⟩ := mem_filter.mp ms
  have sb := mem_powerset.mp ps
  let U := S.biUnion F
  let R (h : V) := (S.erase h).biUnion F
  let p (h : V) := F h \ R h
  have sub (h : V) (mh : h ∈ S) : F h ⊆ U := fun x hx => mem_biUnion.mpr ⟨h,mh,hx⟩
  obtain ⟨a,ma⟩ := ns
  have pos : 0 < S.card := card_pos.mpr ⟨a,ma⟩
  have u3 : 3 ≤ U.card := (size a (sb ma)).trans (card_le_card (sub a ma))
  change U.card ≤ 3*(S.card-1) at fs
  have many : 2 ≤ S.card := by omega
  have comp (h : V) (mh : h ∈ S) : (R h).card + (p h).card = U.card := by
    have su : R h ⊆ U := by
      intro x mx
      obtain ⟨g,mg,gx⟩ := mem_biUnion.mp mx
      exact sub g (mem_erase.mp mg).2 gx
    have diff : p h = U \ R h := by
      ext x
      simp only [p,mem_sdiff]
      constructor
      · exact fun v => ⟨sub h mh v.1,v.2⟩
      rintro ⟨m,n⟩
      obtain ⟨j,mj,hj⟩ := mem_biUnion.mp m
      by_cases e : j = h
      · subst j; exact ⟨hj,n⟩
      exact (n (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨e,mj⟩,hj⟩)).elim
    rw [diff,card_sdiff_of_subset su,Nat.add_sub_of_le (card_le_card su)]
  have one (h : V) (mh : h ∈ S) : 1 ≤ (p h).card := by
    obtain ⟨x,hx,ux⟩ := uniq h (sb mh)
    apply card_pos.mpr
    refine ⟨x,mem_sdiff.mpr ⟨hx,?_⟩⟩
    intro e
    obtain ⟨g,mg,gx⟩ := mem_biUnion.mp e
    exact (mem_erase.mp mg).1 (ux g (sb (mem_erase.mp mg).2) gx)
  have drop (h : V) (mh : h ∈ S) : 3*S.card ≤ (R h).card + 5 := by
    have v := card_erase_of_mem mh
    have nz : (S.erase h).Nonempty := card_pos.mp (by omega)
    have q : 3*((S.erase h).card-1) < (R h).card := by
      by_contra! e
      exact (card_erase_lt_of_mem mh).not_ge (mini _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans sb),nz,e⟩))
    omega
  have low : 3 ≤ (R a).card := by
    obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (S.erase a).card by
      rw [card_erase_of_mem ma];omega)
    apply (size j (sb (mem_erase.mp mj).2)).trans
    exact card_le_card (fun x hx => mem_biUnion.mpr ⟨j,mj,hx⟩)
  have p2 (h : V) (mh : h ∈ S) : (p h).card ≤ 2 := by
    have c := comp h mh
    have d := drop h mh
    omega
  have row (h : V) (mh : h ∈ S) : (F h).card = 3 := by
    obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card ((p2 h mh).trans_lt
      (show 2 < (F h).card from size h (sb mh)))
    have mx : x ∈ R h := by
      by_contra e
      exact nx (mem_sdiff.mpr ⟨hx,e⟩)
    obtain ⟨j,mj,jx⟩ := mem_biUnion.mp mx
    exact tight h (sb mh) j (sb (mem_erase.mp mj).2) (mem_erase.mp mj).1.symm x hx jx
  have bound (k : ℕ) (pk : ∀ h ∈ S, (p h).card ≤ k) :
      2*U.card ≤ S.card*(3+k) := by
    apply (count_twice S F).trans
    have v : S.card*(3+k) = ∑ _h ∈ S, (3+k) := by simp
    rw [v]
    exact sum_le_sum fun h mh => Nat.add_le_add (row h mh).le (pk h mh)
  have cp := comp a ma
  have op := one a ma
  have dp := drop a ma
  refine ⟨S,sb,by omega,row,?_⟩
  by_cases eq : U.card + 3 = 3*S.card
  · have v := bound 2 p2
    exact Or.inl ⟨by omega,eq,p2⟩
  · have p1 (h : V) (mh : h ∈ S) : (p h).card = 1 := by
      have oc := one h mh
      have dc := drop h mh
      have cc := comp h mh
      omega
    have v := bound 1 (fun h mh => (p1 h mh).le)
    exact Or.inr ⟨by omega,show U.card + 4 = 3*S.card by omega,p1⟩

omit [Fintype V] in
/-- Expand the marked transitions of an order into two-edge jumps.
Each mark contributes one new vertex, with no repetitions. -/
theorem lift_order {G : SimpleGraph V} (U J : Finset V) (f : V → V)
    (out : ∀ x ∈ J, f x ∉ U) (inj : Set.InjOn f J) (t : V) (last : t ∉ J)
    (W : List V) (s : V) (hs : W.head? = some s) (ht : W.getLast? = some t)
    (distinct : W.Nodup) (inside : ∀ x ∈ W, x ∈ U)
    (route : W.IsChain (fun x y => if x ∈ J then G.Adj x (f x) ∧ G.Adj (f x) y
        else G.Adj x y)) :
    ∃ Q : G.Walk s t, Q.IsPath ∧ Q.support.length = W.length + (W.toFinset ∩ J).card ∧
      ∀ v ∈ Q.support, v ∈ W ∨ ∃ x ∈ W, x ∈ J ∧ f x = v := by
  induction W generalizing s with
  | nil => simp at hs
  | cons x r ih =>
    simp only [List.head?_cons,Option.some.injEq] at hs
    subst s
    cases r with
    | nil =>
      simp at ht
      subst x
      refine ⟨.nil,by simp,?_,?_⟩
      · have e : ({t} : Finset V) ∩ J = ∅ := by ext i; simp; grind
        simp [e]
      · simp
    | cons y r =>
      obtain ⟨hx,nd⟩ := List.nodup_cons.mp distinct
      obtain ⟨step,tail⟩ := List.isChain_cons_cons.mp route
      obtain ⟨Q,qp,ql,used⟩ := ih y rfl (by simpa using ht) nd
        (fun v hv => inside v (List.mem_cons_of_mem _ hv)) tail
      have xm := inside x (by simp)
      have fresh : x ∉ Q.support := by
        intro hxq
        rcases used x hxq with e | ⟨z,_,mz,eq⟩
        · exact hx e
        · exact out z mz (eq.symm ▸ xm)
      have rest : ∀ v ∈ Q.support, v ∈ x :: y :: r ∨ ∃ z ∈ x :: y :: r, z ∈ J ∧ f z = v := by
        intro v hv
        rcases used v hv with m | ⟨z,m,n,e⟩
        · exact Or.inl (List.mem_cons_of_mem _ m)
        · exact Or.inr ⟨z,List.mem_cons_of_mem _ m,n,e⟩
      by_cases jump : x ∈ J
      · rw [if_pos jump] at step
        have extf : f x ∉ Q.support := by
          intro m
          rcases used _ m with e | ⟨z,mz,jz,eq⟩
          · exact out _ jump (inside _ (List.mem_cons_of_mem _ e))
          · exact hx ((inj jz jump eq) ▸ mz)
        have ne : x ≠ f x := step.1.ne
        have eq : (x :: y :: r).toFinset ∩ J = insert x ((y :: r).toFinset ∩ J) := by
          ext v
          simp only [mem_inter,List.mem_toFinset,List.mem_cons,mem_insert]
          grind
        have nh : x ∉ (y :: r).toFinset ∩ J :=
          fun h => hx (List.mem_toFinset.mp (mem_inter.mp h).1)
        refine ⟨Walk.cons step.1 (Walk.cons step.2 Q),?_,?_,?_⟩
        · simpa only [Walk.isPath_def, Walk.support_cons,List.nodup_cons,List.mem_cons,
            ne, false_or, not_false_eq_true, fresh, extf, true_and] using qp.support_nodup
        · rw [eq, card_insert_of_notMem nh, Walk.support_cons, Walk.support_cons]
          simp only [List.length_cons] at ql ⊢
          omega
        · intro v mv
          simp only [Walk.support_cons,List.mem_cons] at mv
          rcases mv with rfl | rfl | m
          · exact Or.inl (by simp)
          · exact Or.inr ⟨x,by simp,jump,rfl⟩
          · exact rest v m
      · rw [if_neg jump] at step
        have eq : (x :: y :: r).toFinset ∩ J = (y :: r).toFinset ∩ J := by
          ext v
          simp only [mem_inter,List.mem_toFinset,List.mem_cons]
          grind
        refine ⟨Walk.cons step Q,?_,?_,?_⟩
        · simpa only [Walk.isPath_def, Walk.support_cons,List.nodup_cons,fresh,
            not_false_eq_true,true_and] using qp.support_nodup
        · rw [eq, Walk.support_cons]
          simp only [List.length_cons] at ql ⊢
          omega
        · intro v mv
          rw [Walk.support_cons,List.mem_cons] at mv
          rcases mv with rfl | m
          · exact Or.inl (by simp)
          · exact rest v m

omit [Fintype V] [DecidableEq V] in
lemma consecutive {G : SimpleGraph V} {s t : V} (P : G.Walk s t) (x y : V) :
    s(x,y) ∈ P.edges ↔
      (x,y) ∈ P.support.zip P.support.tail ∨ (y,x) ∈ P.support.zip P.support.tail := by
  induction P with
  | nil => simp
  | @cons a b c hab Q ih =>
    have e : (a :: Q.support).zip Q.support = (a,b) :: Q.support.zip Q.support.tail := by
      rw [← Q.cons_tail_support]
      rfl
    rw [Walk.edges_cons,List.mem_cons,Sym2.eq_iff,ih,Walk.support_cons,List.tail_cons,e]
    simp only [List.mem_cons,Prod.mk.injEq]
    tauto

end HubCore

open Finset SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List V) (s t : V)
    (B S : Finset V) (F : V → Finset V),
    let E (x y : V) := (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail
    L.Nodup → L.head? = some s → L.getLast? = some t →
    (∀ x ∈ L, ∃ h ∈ B, x ∈ F h) →
    (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
    (∀ h ∈ B, ∃ x ∈ F h, ∀ g ∈ B, x ∈ F g → g = h) →
    (∀ h ∈ B, ∀ g ∈ B, h ≠ g → ∀ x ∈ F h, x ∈ F g → (F h).card = 3) →
    (∀ T : Set V, T.Nonempty → (∀ x ∈ T, x ∈ L) →
      (∀ x ∈ T, ∀ y ∈ T, ¬ E x y) →
      ∃ x ∈ T, ∃ y, E x y ∧ ∀ h ∈ B, y ∈ F h → ∀ z ∈ T, z ∉ F h) →
    S ⊆ B → 3 ≤ S.card → (∀ h ∈ S, (F h).card = 3) →
    S.card ≤ 6 → (S.biUnion F).card+3 = 3*S.card →
    (∀ h ∈ S, (F h \ (S.erase h).biUnion F).card ≤ 2) →
    (¬ ∃ R ⊆ B, 3 ≤ R.card ∧ (∀ h ∈ R, (F h).card = 3) ∧
      R.card ≤ 4 ∧ (R.biUnion F).card+4 = 3*R.card ∧
      ∀ h ∈ R, (F h \ (R.erase h).biUnion F).card = 1) →
    ∃ (W : List V) (J : Finset V) (f : V → V),
      W.Nodup ∧ W.head? = some s ∧ W.getLast? = some t ∧ (∀ x ∈ W, x ∈ L) ∧
      J ⊆ W.toFinset ∧ t ∉ J ∧ Set.InjOn f J ∧ (∀ x ∈ J, f x ∈ B) ∧
      W.IsChain (fun x y => if x ∈ J then x ∈ F (f x) ∧ y ∈ F (f x) else E x y) ∧
      L.length < W.length + J.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (L : List V) (s t : V)
    (B S : Finset V) (F : V → Finset V),
    let E (x y : V) := (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail
    L.Nodup → L.head? = some s → L.getLast? = some t →
    (∀ x ∈ L, ∃ h ∈ B, x ∈ F h) →
    (∀ h ∈ B, h ∉ L ∧ 3 ≤ (F h).card ∧ F h ⊆ L.toFinset) →
    (∀ h ∈ B, ∃ x ∈ F h, ∀ g ∈ B, x ∈ F g → g = h) →
    (∀ h ∈ B, ∀ g ∈ B, h ≠ g → ∀ x ∈ F h, x ∈ F g → (F h).card = 3) →
    (∀ T : Set V, T.Nonempty → (∀ x ∈ T, x ∈ L) →
      (∀ x ∈ T, ∀ y ∈ T, ¬ E x y) →
      ∃ x ∈ T, ∃ y, E x y ∧ ∀ h ∈ B, y ∈ F h → ∀ z ∈ T, z ∉ F h) →
    S ⊆ B → 3 ≤ S.card → (∀ h ∈ S, (F h).card = 3) →
    S.card ≤ 4 → (S.biUnion F).card+4 = 3*S.card →
    (∀ h ∈ S, (F h \ (S.erase h).biUnion F).card = 1) →
    ∃ (W : List V) (J : Finset V) (f : V → V),
      W.Nodup ∧ W.head? = some s ∧ W.getLast? = some t ∧ (∀ x ∈ W, x ∈ L) ∧
      J ⊆ W.toFinset ∧ t ∉ J ∧ Set.InjOn f J ∧ (∀ x ∈ J, f x ∈ B) ∧
      W.IsChain (fun x y => if x ∈ J then x ∈ F (f x) ∧ y ∈ F (f x) else E x y) ∧
      L.length < W.length + J.card

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mo_251558_R3.H2 := by
  intro h1 h2 V ft de G da s t P _ deg hP hbip _ obs
  classical
  obtain ⟨_,failed,escape⟩ := obs
  -- The path degree count also works at a one-vertex path.
  let nbr {s t : V} (Q : G.Walk s t) (x : V) : Finset V :=
    Finset.univ.filter fun y => s(x,y) ∈ Q.edges
  have mem_nbr {s t : V} {P : G.Walk s t} {x y : V} :
      y ∈ nbr P x ↔ s(x,y) ∈ P.edges := by simp [nbr]
  have nbr_support {s t : V} {P : G.Walk s t} {x y : V} (h : y ∈ nbr P x) :
      x ∈ P.support ∧ y ∈ P.support :=
    ⟨P.fst_mem_support_of_mem_edges (mem_nbr.mp h), P.snd_mem_support_of_mem_edges (mem_nbr.mp h)⟩
  have nbr_count {s t : V} (P : G.Walk s t) (hP : P.IsPath) (x : V) :
      (nbr P x).card + (if x = s then 1 else 0) + (if x = t then 1 else 0) =
        2 * (if x ∈ P.support then 1 else 0) := by
    induction P with
    | @nil v => by_cases h : x = v <;> simp [nbr,h]
    | @cons a b c hab Q ih =>
      have hne : a ≠ b := G.ne_of_adj hab
      have hao : a ∉ Q.support := by
        have hn := hP.support_nodup
        rw [Walk.support_cons] at hn
        exact (List.nodup_cons.mp hn).1
      have hac : a ≠ c := by
        rintro rfl
        exact hao Q.end_mem_support
      have ha : a ∉ nbr Q b := fun h => hao (nbr_support h).2
      have nat := ih hP.of_cons
      simp only [Walk.support_cons, List.mem_cons]
      by_cases h : x = a
      · subst x
        have empty : nbr Q a = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun _ hy => hao (nbr_support hy).1
        have one : nbr (Walk.cons hab Q) a = insert b (nbr Q a) := by
          ext y
          simp only [mem_nbr, Walk.edges_cons, List.mem_cons, Sym2.eq_iff,
            Finset.mem_insert]
          grind
        simp [one, empty, hac]
      by_cases hb : x = b
      · subst x
        have two : nbr (Walk.cons hab Q) b = insert a (nbr Q b) := by
          ext y
          simp only [mem_nbr, Walk.edges_cons, List.mem_cons, Sym2.eq_iff,
            Finset.mem_insert]
          grind
        rw [two, Finset.card_insert_of_notMem ha]
        simp only [h, false_or, if_false, if_true, add_zero] at nat ⊢
        omega
      · have same : nbr (Walk.cons hab Q) x = nbr Q x := by
          ext y
          simp only [mem_nbr, Walk.edges_cons, List.mem_cons, Sym2.eq_iff]
          grind
        rw [same]
        simpa [h,hb] using nat
  let A : Finset V := univ.filter fun h => h ∉ P.support
  have out : ∀ h ∈ A, h ∉ P.support := fun _ m => (mem_filter.mp m).2
  have low : ∀ x, 3 ≤ G.degree x := fun x => deg ▸ G.minDegree_le_degree x
  have cover : ∀ x ∈ P.support, ∃ h ∈ A, G.Adj x h := by
    intro x xp
    have n := nbr_count P hP x
    rw [if_pos xp] at n
    have lt : (nbr P x).card < (G.neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree]
      have := low x
      omega
    obtain ⟨h,hh,no⟩ := exists_mem_notMem_of_card_lt_card lt
    have e := (G.mem_neighborFinset x h).mp hh
    exact ⟨h,mem_filter.mpr ⟨mem_univ _,(hbip x h e (fun u => no (mem_nbr.mpr u))).mp xp⟩,e⟩
  let U := P.support.toFinset
  let D (v : V) : Finset V := G.neighborFinset v
  have big (h : V) (_m : h ∈ A) : 3 ≤ (D h).card := low h
  have inside (h : V) (m : h ∈ A) : D h ⊆ U := by
    intro y e
    have hp := out h m
    have a := ((G.mem_neighborFinset h y).mp e).symm
    apply List.mem_toFinset.mpr
    apply (hbip y h a _).mpr hp
    exact fun ed => hp (P.snd_mem_support_of_mem_edges ed)
  have c : U ⊆ A.biUnion D := by
    intro x m
    obtain ⟨h,mh,e⟩ := cover x (List.mem_toFinset.mp m)
    exact mem_biUnion.mpr ⟨h,mh,(G.mem_neighborFinset h x).mpr e.symm⟩
  obtain ⟨B,sb,F,cf,sz,pv,ti⟩ := HubCore.thin U A D big c
  have outside (h : V) (m : h ∈ B) := out h (sb m)
  have spoke (h : V) (m : h ∈ B) (x : V) (e : x ∈ F h) : G.Adj h x :=
    (G.mem_neighborFinset h x).mp ((sz h m).1 e)
  have row (h : V) (m : h ∈ B) : h ∉ P.support ∧ 3 ≤ (F h).card ∧ F h ⊆ U :=
    ⟨outside h m,(sz h m).2,(sz h m).1.trans (inside h (sb m))⟩
  have cov (x : V) (m : x ∈ P.support) : ∃ h ∈ B, x ∈ F h :=
    mem_biUnion.mp (cf (List.mem_toFinset.mpr m))
  have fail : ∃ S ⊆ B, S.Nonempty ∧ (S.biUnion F).card ≤ 3*(S.card-1) := by
    have trueCov : ∀ x ∈ P.support, ∃ h ∈ B, G.Adj x h := by
      intro x m
      obtain ⟨h,mh,e⟩ := cov x m
      exact ⟨h,mh,(spoke h mh x e).symm⟩
    obtain ⟨S,sub,ne,v⟩ := failed B outside trueCov
    let I := ((S ×ˢ range (P.length+1)).filter fun e =>
      G.Adj e.1 (P.getVert e.2)).image Prod.snd
    have inc : S.biUnion F ⊆ I.image P.getVert := by
      intro x hx
      obtain ⟨h,mh,e⟩ := mem_biUnion.mp hx
      obtain ⟨n,eq,hn⟩ := Walk.mem_support_iff_exists_getVert.mp
        (List.mem_toFinset.mp ((row h (sub mh)).2.2 e))
      refine mem_image.mpr ⟨n,mem_image.mpr ⟨(h,n),?_,rfl⟩,eq⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mh,mem_range.mpr (by dsimp; omega)⟩,
        show G.Adj h (P.getVert n) by rw [eq];exact spoke h (sub mh) x e⟩
    exact ⟨S,sub,ne,(card_le_card inc).trans (card_image_le.trans v)⟩
  obtain ⟨S,sub,lo,cub,cases⟩ := HubCore.small_core B F (fun h mh => (sz h mh).2) pv ti fail
  let L := P.support
  let E (x y : V) := (x,y) ∈ L.zip L.tail ∨ (y,x) ∈ L.zip L.tail
  have edge (x y : V) : s(x,y) ∈ P.edges ↔ E x y := HubCore.consecutive P x y
  have esc : ∀ T : Set V, T.Nonempty → (∀ x ∈ T, x ∈ L) →
      (∀ x ∈ T, ∀ y ∈ T, ¬ E x y) →
      ∃ x ∈ T, ∃ y, E x y ∧ ∀ h ∈ B, y ∈ F h → ∀ z ∈ T, z ∉ F h := by
    intro T ne incl ind
    obtain ⟨x,mx,y,a,b⟩ := escape T ne incl
      (fun u mu v mv e => ind u mu v mv ((edge u v).mp e))
    exact ⟨x,mx,y,(edge x y).mp a, fun h mh hy z mz hz =>
      b h (outside h mh) (spoke h mh y hy).symm z mz (spoke h mh z hz)⟩
  have hs : L.head? = some s := by unfold L;rw [← P.cons_tail_support];rfl
  have ht : L.getLast? = some t := by
    unfold L
    rw [List.getLast?_eq_some_getLast (by simp), P.getLast_support]
  have route :
      ∃ (W : List V) (J : Finset V) (f : V → V),
        W.Nodup ∧ W.head? = some s ∧ W.getLast? = some t ∧ (∀ x ∈ W, x ∈ L) ∧
        J ⊆ W.toFinset ∧ t ∉ J ∧ Set.InjOn f J ∧ (∀ x ∈ J, f x ∈ B) ∧
        W.IsChain (fun x y => if x ∈ J then x ∈ F (f x) ∧ y ∈ F (f x) else E x y) ∧
        L.length < W.length + J.card := by
    by_cases four : ∃ R ⊆ B, 3 ≤ R.card ∧ (∀ h ∈ R, (F h).card = 3) ∧
      R.card ≤ 4 ∧ (R.biUnion F).card+4 = 3*R.card ∧
      ∀ h ∈ R, (F h \ (R.erase h).biUnion F).card = 1
    · obtain ⟨R,rs,rl,rc,rh,re,rp⟩ := four
      exact h2 V L s t B R F hP.support_nodup hs ht cov row pv ti esc rs rl rc rh re rp
    rcases cases with ⟨hi,eq,priv⟩ | q
    · exact h1 V L s t B S F hP.support_nodup hs ht cov row pv ti esc sub lo cub hi eq priv four
    · exact (four ⟨S,sub,lo,cub,q⟩).elim
  obtain ⟨W,J,f,nd,hd,tl,win,js,last,inj,lab,ch,score⟩ := route
  have travel : W.IsChain (fun x y => if x ∈ J then G.Adj x (f x) ∧ G.Adj (f x) y
      else G.Adj x y) := by
    apply ch.imp
    intro x y q
    by_cases h : x ∈ J
    · rw [if_pos h] at q ⊢
      exact ⟨(spoke _ (lab x h) _ q.1).symm,spoke _ (lab x h) _ q.2⟩
    · rw [if_neg h] at q ⊢
      exact P.adj_of_mem_edges ((edge x y).mpr q)
  obtain ⟨Q,qp,ql,_⟩ := HubCore.lift_order U J f
    (fun x m e => outside _ (lab x m) (List.mem_toFinset.mp e)) inj t last W s hd tl nd
    (fun x m => List.mem_toFinset.mpr (win x m)) travel
  refine ⟨Q,qp,?_⟩
  rw [Walk.length_support,inter_eq_right.mpr js] at ql
  unfold L at score
  rw [Walk.length_support] at score
  omega

end OMA.R_mo_251558_R3_H2_R1
