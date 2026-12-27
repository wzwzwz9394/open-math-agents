import OMAReductions.R_mo_207887_R1

-- Reduction mo-207887.R1.H1.R1 of step mo-207887.R1.H1
-- Credit: @winsid96

/-!
# Finite tests for a single conjugate

Cyclically reduce the word first. If the unknown occurs once in each
direction, the equation asks for a conjugator between fixed coefficients.

For conjugacy separability, label a cycle by the longer cyclic word.
Use the parent reduction's extension lemma to make each letter act by
a permutation. Alongside the vertex, keep a counter modulo twice the
cycle length plus one. A forward step adds one, its reverse subtracts
one, and all other steps leave the counter unchanged. Passing to the
finite image lets us lift a conjugator to a word. Its increment then
cancels from the comparison. The shorter word must achieve the maximum
increment, so it is a rotation of the longer one.

The two remaining steps ask for an exact free group root. The parent
reduction converts this to the required bounded matrix test.
-/

namespace OMA.R_mo_207887_R1_H1_R1

open FreeGroup Equiv OMA.R_mo_207887_R1

section

variable {α : Type} {n m : ℕ} [NeZero n]

lemma label_consistent (L : List (α × Bool)) [NeZero L.length] (h : IsCyclicallyReduced L) :
    let lab := fun i : ZMod L.length => L[i.val]'(ZMod.val_lt i)
    ∀ i, (lab i).1 = (lab (i+1)).1 → (lab i).2 = (lab (i+1)).2 := by
  intro lab i
  have hi := ZMod.val_lt i
  have val : (i+1).val = (i.val+1) % L.length := by
    rw [← ZMod.val_natCast, Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  dsimp only [lab]
  by_cases last : i.val+1 < L.length
  · rw [Nat.mod_eq_of_lt last] at val
    simp only [val]
    exact List.isChain_iff_getElem.mp h.1 i.val last
  · have fin : i.val + 1 = L.length := by omega
    rw [fin,Nat.mod_self] at val
    apply h.2
    · change L.getLast? = some _
      rw [List.getLast?_eq_getElem?,show L.length-1 = i.val by omega,List.getElem?_eq_getElem hi]
    · change L.head? = some _
      rw [List.head?_eq_getElem?,← val,List.getElem?_eq_getElem]

/-- Extend just the prescribed edges for one generator. -/
lemma complete_letter (lab : ZMod n → α × Bool)
    (consistent : ∀ i, (lab i).1 = (lab (i+1)).1 → (lab i).2 = (lab (i+1)).2) (a : α) :
    ∃ σ : Perm (ZMod n), ∀ i, (lab i = (a,true) → σ i = i+1) ∧
      (lab i = (a,false) → σ (i+1) = i) := by
  let D := {i : ZMod n // (lab i).1 = a}
  let u : D → ZMod n := fun i => if (lab i).2 then i.1 else i.1+1
  let v : D → ZMod n := fun i => if (lab i).2 then i.1+1 else i.1
  have skip (i j : D) (ne : (lab i).2 ≠ (lab j).2) : i.val + 1 ≠ j.val := by
    intro e
    apply ne
    have same := i.property.trans j.property.symm
    rw [← e] at same ⊢
    exact consistent _ same
  obtain ⟨σ,hσ⟩ := extend_edges u v (by
    intro i j
    dsimp [u,v]
    cases hi : (lab i.val).2 <;> cases hj : (lab j.val).2
    · simp
    · have ne : (lab i.val).2 ≠ (lab j.val).2 := by rw [hi,hj]; decide
      simp [skip i j ne,(skip j i ne.symm).symm]
    · have ne : (lab i.val).2 ≠ (lab j.val).2 := by rw [hi,hj]; decide
      simp [skip i j ne,(skip j i ne.symm).symm]
    · simp)
  refine ⟨σ,fun i => ⟨?_,?_⟩⟩
  · intro e
    simpa [u,v,e] using hσ ⟨i,congrArg Prod.fst e⟩
  · intro e
    simpa [u,v,e] using hσ ⟨i,congrArg Prod.fst e⟩

end

section

variable {α : Type} {n m : ℕ} [NeZero n]

/-- Read words by the inverse action so the first letter acts first.
Only a forward step along the designated cycle earns the full increment. -/
theorem with_counter (m : ℕ) (lab : ZMod n → α × Bool)
    (consistent : ∀ i, (lab i).1 = (lab (i+1)).1 → (lab i).2 = (lab (i+1)).2) :
    ∃ P : α → Perm (ZMod n × ZMod m), ∀ (a : α) (i : ZMod n) (s : Bool), ∃ (j : ZMod n) (d : ℤ),
      -1 ≤ d ∧ d ≤ 1 ∧ (d = 1 ↔ lab i = (a,s)) ∧ (d = 1 → j = i+1) ∧
      ∀ t : ZMod m, (if s then (P a)⁻¹ else P a) (i,t) = (j,t+d) := by
  classical
  choose σ step using complete_letter lab consistent
  have dis (a) (i) (hit : lab i = (a,true)) : lab (σ a i) ≠ (a,false) := by
    rw [(step a i).1 hit]
    intro rev
    have e := consistent i (by simp [hit,rev])
    simp [hit,rev] at e
  let w : α → ZMod n → ℤ := fun a i =>
    if lab i = (a,true) then 1 else if lab (σ a i) = (a,false) then -1 else 0
  have bounds (a) (i) : -1 ≤ w a i ∧ w a i ≤ 1 := by
    unfold w
    split_ifs <;> omega
  have plus (a) (i) : w a i = 1 ↔ lab i = (a,true) := by
    by_cases hit : lab i = (a,true)
    · simp [w,hit]
    · by_cases rev : lab (σ a i) = (a,false) <;> simp [w,hit,rev]
  have minus (a) (i) : w a i = -1 ↔ lab (σ a i) = (a,false) := by
    by_cases hit : lab i = (a,true)
    · simp [w,hit,dis a i hit]
    · by_cases rev : lab (σ a i) = (a,false) <;> simp [w,hit,rev]
  let P : α → Perm (ZMod n × ZMod m) := fun a =>
    { toFun := fun x => ((σ a).symm x.1, x.2 - w a ((σ a).symm x.1))
      invFun := fun x => (σ a x.1, x.2 + w a x.1)
      left_inv := by rintro ⟨i,t⟩; simp
      right_inv := by rintro ⟨i,t⟩; simp }
  refine ⟨P,?_⟩
  intro a i s
  cases s
  · let j := (σ a).symm i
    have hj : σ a j = i := (σ a).apply_symm_apply i
    have hm : -w a j = 1 ↔ lab i = (a,false) := by
      rw [neg_eq_iff_eq_neg,minus,hj]
    have := bounds a j
    refine ⟨j,-w a j,by omega,by omega,hm,fun e => (σ a).injective
      (hj.trans ((step a i).2 (hm.mp e)).symm),?_⟩
    intro t
    change (j,t - (w a j : ZMod m)) = (j,t + ((-w a j : ℤ) : ZMod m))
    rw [Int.cast_neg,sub_eq_add_neg]
  · exact ⟨σ a i,w a i,(bounds a i).1,(bounds a i).2,plus a i,
      fun e => (step a i).1 ((plus a i).mp e),fun _ => rfl⟩

end

section

variable {α : Type} {n m : ℕ}

lemma walk (lab : ZMod n → α × Bool) (P : α → Perm (ZMod n × ZMod m))
    (rule : ∀ (a : α) (i : ZMod n) (s : Bool), ∃ (j : ZMod n) (d : ℤ),
      -1 ≤ d ∧ d ≤ 1 ∧ (d = 1 ↔ lab i = (a,s)) ∧ (d = 1 → j = i+1) ∧
      ∀ t : ZMod m, (if s then (P a)⁻¹ else P a) (i,t) = (j,t+d))
    (L : List (α × Bool)) (i : ZMod n) :
    ∃ (j : ZMod n) (d : ℤ),
      -(L.length : ℤ) ≤ d ∧ d ≤ L.length ∧
      (d = L.length ↔ ∀ k (hk : k < L.length), L[k] = lab (i+k)) ∧
      (d = L.length → j = i + L.length) ∧
      ∀ t : ZMod m, ((lift P) (mk L))⁻¹ (i,t) = (j,t+d) := by
  induction L generalizing i with
  | nil =>
    refine ⟨i,0,by simp,by simp,by simp,by simp,?_⟩
    intro t
    rw [← one_eq_mk,_root_.map_one,inv_one]
    simp
  | cons l L ih =>
    obtain ⟨a,s⟩ := l
    obtain ⟨j,d,lo,hi,good,next,step⟩ := rule a i s
    obtain ⟨k,e,bot,top,read,stop,last⟩ := ih j
    have mx : d + e = (((a,s)::L).length : ℤ) ↔ d = 1 ∧ e = L.length := by
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      omega
    refine ⟨k,d+e,?_,?_,?_,?_,?_⟩
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; omega
    · simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; omega
    · rw [mx]
      constructor
      · rintro ⟨u,v⟩ (_|q) hq
        · simpa using (good.mp u).symm
        · rw [List.getElem_cons_succ,read.mp v q (by simpa using hq),next u]
          simp [Nat.cast_add,add_comm,add_left_comm]
      · intro h
        have u := good.mpr (by
          have f := h 0 (by simp)
          rw [List.getElem_cons_zero,Nat.cast_zero,add_zero] at f
          exact f.symm)
        refine ⟨u,read.mpr ?_⟩
        intro q hq
        rw [next u]
        have f := h (q+1) (by simpa)
        rw [List.getElem_cons_succ] at f
        simpa [add_assoc,add_comm,add_left_comm] using f
    · intro best
      obtain ⟨u,v⟩ := mx.mp best
      rw [stop v,next u]
      simp [Nat.cast_add,add_comm,add_left_comm]
    · intro t
      have separate : (lift P (mk ((a,s)::L)))⁻¹ =
          (lift P (mk L))⁻¹ * (if s then (P a)⁻¹ else P a) := by
        cases s <;> simp [lift_mk]
      rw [separate,Perm.mul_apply,step,last]
      simp [add_assoc]

end

section

variable {α : Type}

/-- Conjugacy in the finite image of the counter action forces a rotation
of the longer cyclic word. The counter has no wraparound on the interval
of possible differences of increments. -/
theorem detect_rotation (L K : List (α × Bool)) (h : IsCyclicallyReduced L)
    (le : K.length ≤ L.length)
    (test : ∀ (G : Type) [Group G] [Finite G] (f : FreeGroup α →* G),
      IsConj (f (mk L)) (f (mk K))) : IsConj (mk L) (mk K) := by
  classical
  apply IsConj.symm
  apply isConj_iff.mpr
  by_cases z : L.length = 0
  · have k := List.length_eq_zero_iff.mp (show K.length = 0 by omega)
    rw [k,List.length_eq_zero_iff.mp z]
    exact ⟨1,by simp⟩
  let _ : NeZero L.length := ⟨z⟩
  let lab := fun i : ZMod L.length => L[i.val]'(ZMod.val_lt i)
  let m := 2*L.length+1
  let _ : NeZero m := ⟨by dsimp [m]; omega⟩
  obtain ⟨P,rule⟩ := with_counter m lab (label_consistent L h)
  obtain ⟨⟨q,t,ht⟩,eq⟩ := isConj_iff.mp (test _ (lift P).rangeRestrict).symm
  have same := congrArg Subtype.val (mul_inv_eq_iff_eq_mul.mp eq).symm
  change lift P (mk L) * q = q * lift P (mk K) at same
  rw [← ht] at same
  obtain ⟨j,d,_,_,read,next,full⟩ := walk lab P rule L 0
  have dm : d = L.length := read.mpr (by
    intro r hr
    dsimp only [lab]
    simp only [zero_add,ZMod.val_natCast,Nat.mod_eq_of_lt hr])
  have j0 : j = 0 := by rw [next dm,zero_add,ZMod.natCast_self]
  subst j
  subst d
  obtain ⟨i,e,_,_,_,_,go⟩ := walk lab P rule t.toWord 0
  rw [mk_toWord] at go
  obtain ⟨k,w,lo,hi,good,_,short⟩ := walk lab P rule K i
  have E := congrArg (fun u : Perm (ZMod L.length × ZMod m) => u⁻¹ (0,0)) same
  rw [mul_inv_rev,mul_inv_rev,Perm.mul_apply,Perm.mul_apply,full,go,go,short] at E
  have diff := congrArg Prod.snd E
  simp only [zero_add] at diff
  rw [add_comm _ (e : ZMod m),add_left_cancel_iff] at diff
  have dvd : (m : ℤ) ∣ (L.length : ℤ) - w := Int.modEq_iff_dvd.mp
    ((ZMod.intCast_eq_intCast_iff w L.length m).mp diff.symm)
  have dEq : w = L.length := by
    by_contra hn
    have := Int.le_of_dvd (by omega : 0 < (L.length : ℤ)-w) dvd
    dsimp [m] at this
    omega
  have len : K.length = L.length := by omega
  have path := good.mp (by omega)
  have rotate : K = L.rotate i.val := by
    apply List.ext_getElem (by rw [List.length_rotate,len])
    intro r hr hr'
    rw [path r hr,List.getElem_rotate]
    dsimp only [lab]
    have val : (i+(r : ZMod L.length)).val = (r+i.val)%L.length := by
      rw [← ZMod.val_natCast,Nat.cast_add,ZMod.natCast_zmod_val,add_comm]
    simp only [val]
  rw [rotate,List.rotate_eq_drop_append_take (ZMod.val_lt i).le]
  refine ⟨mk (L.take i.val),mul_inv_eq_iff_eq_mul.mpr ?_⟩
  rw [mul_mk,mul_mk,← List.append_assoc,List.take_append_drop]

end

section

variable {α : Type}

lemma map_conjugacy {A B : Type} [Group A] [Group B] (f : A →* B)
    {a b : A} (h : IsConj a b) : IsConj (f a) (f b) := by
  obtain ⟨c,rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f c, by rw [_root_.map_mul,_root_.map_mul,_root_.map_inv]⟩

lemma cyclic_conjugate [DecidableEq α] (x : FreeGroup α) :
    IsConj (mk (reduceCyclically x.toWord)) x := by
  refine isConj_iff.mpr ⟨mk (reduceCyclically.conjugator x.toWord),?_⟩
  rw [inv_mk,mul_mk,mul_mk,reduceCyclically.conj_conjugator_reduceCyclically,mk_toWord]

/-- Conjugacy separability of a free group, without a finite rank hypothesis. -/
theorem conjugacy_separable (x y : FreeGroup α)
    (test : ∀ (G : Type) [Group G] [Finite G] (f : FreeGroup α →* G),
      IsConj (f x) (f y)) : IsConj x y := by
  classical
  have a := cyclic_conjugate x
  have b := cyclic_conjugate y
  refine a.symm.trans (IsConj.trans ?_ b)
  have test' (G : Type) [Group G] [Finite G] (f : FreeGroup α →* G) :=
    (map_conjugacy f a).trans ((test G f).trans (map_conjugacy f b).symm)
  rcases le_total (reduceCyclically y.toWord).length (reduceCyclically x.toWord).length with h|h
  · exact detect_rotation _ _ (reduceCyclically.isCyclicallyReduced isReduced_toWord) h test'
  · exact (detect_rotation _ _ (reduceCyclically.isCyclicallyReduced isReduced_toWord) h
      (fun G _ _ f => (test' G f).symm)).symm

end

section

open OMA.S_mo_207887

lemma exponent_count (L : List (Fin 3 × Bool)) :
    (eval (mk L) (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd =
      (L.count (2,true) : ℤ) - L.count (2,false) := by
  unfold eval
  rw [lift_mk]
  induction L with
  | nil => simp
  | cons l L ih =>
    obtain ⟨i,s⟩ := l
    fin_cases i <;> cases s <;> simp [ih] <;> omega

variable {G : Type} [Group G] (a b : G)

lemma constant_piece (L : List (Fin 3 × Bool))
    (hp : L.count (2,true) = 0) (hn : L.count (2,false) = 0) (t : G) :
    eval (mk L) a b t = eval (mk L) a b 1 := by
  unfold eval
  rw [lift_mk,lift_mk]
  induction L with
  | nil => rfl
  | cons l L ih =>
    obtain ⟨i,s⟩ := l
    have tail := ih (by rw [List.count_cons] at hp; omega)
      (by rw [List.count_cons] at hn; omega)
    fin_cases i <;> cases s <;> simp [tail] at hp hn ⊢

lemma split_pair (L : List (Fin 3 × Bool))
    (hp : L.count (2,true) = 1) (hn : L.count (2,false) = 1) :
    ∃ (s : Bool) (A B C : List (Fin 3 × Bool)),
      L = A ++ (2,s) :: (B ++ (2,!s) :: C) := by
  obtain ⟨U,V,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (by omega : 0 < L.count (2,true)))
  rw [List.count_append,List.count_cons] at hn
  by_cases e : (2,false) ∈ U
  · obtain ⟨A,B,rfl⟩ := List.append_of_mem e
    exact ⟨false,A,B,V,by simp⟩
  · have k : (2,false) ∈ V := by
      have := List.count_eq_zero.mpr e
      simp at hn
      exact List.count_pos_iff.mp (by omega)
    obtain ⟨B,C,rfl⟩ := List.append_of_mem k
    exact ⟨true,U,B,C,rfl⟩

end

section

open OMA.S_mo_207887

variable {G : Type} [Group G] (a b : G)

lemma eval_parts (A B : List (Fin 3 × Bool)) (s : Bool) (t : G) :
    eval (mk (A ++ (2,s) :: B)) a b t =
      eval (mk A) a b t * ((if s then t else t⁻¹) * eval (mk B) a b t) := by
  cases s <;> simp [eval,lift_mk]

/-- A balanced word with at most one positive occurrence has a single
conjugated coefficient. The constant case uses a trivial middle coefficient. -/
theorem conjugacy_form (L : List (Fin 3 × Bool))
    (bal : L.count (2,true) = L.count (2,false)) (small : L.count (2,true) ≤ 1) :
    ∃ (A B C : G) (s : Bool), ∀ t : G, let v := if s then t else t⁻¹
      eval (mk L) a b t = A * (v * B * v⁻¹) * C := by
  by_cases z : L.count (2,true) = 0
  · refine ⟨eval (mk L) a b 1,1,1,true,fun t => ?_⟩
    simpa using constant_piece a b L z (by omega) t
  have hp : L.count (2,true) = 1 := by omega
  have hn : L.count (2,false) = 1 := by omega
  obtain ⟨s,U,V,W,rfl⟩ := split_pair L hp hn
  refine ⟨eval (mk U) a b 1,eval (mk V) a b 1,eval (mk W) a b 1,s,fun t => ?_⟩
  rw [eval_parts,eval_parts]
  have counts : U.count (2,true) + V.count (2,true) + W.count (2,true) +
      U.count (2,false) + V.count (2,false) + W.count (2,false) = 0 := by
    cases s <;> simp at hp hn <;> omega
  rw [constant_piece a b U (by omega) (by omega),constant_piece a b V (by omega) (by omega),
    constant_piece a b W (by omega) (by omega)]
  cases s <;> simp [mul_assoc]

end

section

open OMA.S_mo_207887

lemma coeff_eq {G : Type} [Group G] (A U C : G) :
    A * U * C = 1 ↔ U = A⁻¹ * C⁻¹ := by
  rw [eq_inv_mul_iff_mul_eq,← eq_mul_inv_iff_mul_eq,one_mul]

/-- Finite tests suffice for a word containing a single conjugate.
Test inside the finite image, so a proposed root can be lifted. -/
theorem solve_pair {α : Type} (a b : FreeGroup α) (L : List (Fin 3 × Bool))
    (bal : L.count (2,true) = L.count (2,false)) (small : L.count (2,true) ≤ 1)
    (fin : ∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z, eval (mk L) x y z = 1) :
    ∃ t, eval (mk L) a b t = 1 := by
  obtain ⟨A,B,C,s,form⟩ := conjugacy_form a b L bal small
  have conj : IsConj B (A⁻¹*C⁻¹) := by
    apply conjugacy_separable
    intro G _ _ f
    obtain ⟨⟨q,t,ht⟩,eq⟩ := fin f.range (f.rangeRestrict a) (f.rangeRestrict b)
    have test : f (eval (mk L) a b t) = 1 := by
      rw [natural_eval,ht]
      have e := congrArg f.range.subtype eq
      rw [natural_eval,_root_.map_one] at e
      exact e
    let v := if s then t else t⁻¹
    rw [form t,_root_.map_mul,_root_.map_mul,coeff_eq] at test
    refine isConj_iff.mpr ⟨f v,?_⟩
    rw [_root_.map_mul,_root_.map_inv,_root_.map_inv]
    simpa only [_root_.map_mul,_root_.map_inv] using test
  obtain ⟨u,hu⟩ := isConj_iff.mp conj
  refine ⟨if s then u else u⁻¹,?_⟩
  rw [form,coeff_eq]
  cases s <;> simpa using hu

lemma cyclic_root {G : Type} [Group G] (w : FreeGroup (Fin 3)) (x y z : G) :
    eval (mk (reduceCyclically w.toWord)) x y z = 1 ↔ eval w x y z = 1 := by
  obtain ⟨u,h⟩ := isConj_iff.mp (map_conjugacy (lift ![x,y,z]) (cyclic_conjugate w))
  unfold eval
  rw [← h,mul_inv_eq_iff_eq_mul,one_mul,mul_eq_left]

lemma cyclic_balance (w : FreeGroup (Fin 3))
    (zero : (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd = 0) :
    (reduceCyclically w.toWord).count (2,true) =
      (reduceCyclically w.toWord).count (2,false) := by
  have root : eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) = 1 :=
    Multiplicative.toAdd.injective zero
  have eq := exponent_count (reduceCyclically w.toWord)
  rw [(cyclic_root w _ _ _).mpr root,toAdd_one] at eq
  omega

end

section

open OMA.S_mo_207887

/-- Part (a) for balanced words with at most two occurrences of the last
generator after cyclic reduction. This needs no class-two assumption. -/
theorem short_transfer (w : FreeGroup (Fin 3))
    (zero : (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd = 0)
    (small : (reduceCyclically w.toWord).count (2,true) ≤ 1)
    (fin : ∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z, eval w x y z = 1)
    (G : Type) [Group G] (x y : G) : ∃ z, eval w x y z = 1 := by
  obtain ⟨t,ht⟩ := solve_pair (FreeGroup.of (0 : Fin 2)) (FreeGroup.of 1) _
    (cyclic_balance w zero) small (by
      intro K _ _ a b
      obtain ⟨v,hv⟩ := fin K a b
      exact ⟨v,(cyclic_root w a b v).mpr hv⟩)
  have h := congrArg (lift ![x,y]) ((cyclic_root w _ _ _).mp ht)
  rw [natural_eval,_root_.map_one,lift_apply_of,lift_apply_of] at h
  exact ⟨_,h⟩

/-- The converse to cyclic_balance. -/
lemma zero_of_balance (w : FreeGroup (Fin 3))
    (bal : (reduceCyclically w.toWord).count (2,true) =
      (reduceCyclically w.toWord).count (2,false)) :
    (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd = 0 := by
  suffices eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) = 1 by
    rw [this,toAdd_one]
  apply (cyclic_root w _ _ _).mp
  apply Multiplicative.toAdd.injective
  rw [exponent_count,bal,toAdd_one,sub_self]

end

open OMA.S_mo_207887

/-- Four occurrences of the last generator after cyclic reduction. -/
def H1 : Prop := ∀ w : FreeGroup (Fin 3),
    (reduceCyclically w.toWord).count (2,true) = 2 →
    (reduceCyclically w.toWord).count (2,false) = 2 →
    ¬(∃ c u : FreeGroup (Fin 2), w = lift ![lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u) →
    (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
      let k := x*y*x⁻¹*y⁻¹
      Commute x k → Commute y k → eval w x y (y^t*x^s*k^v) = 1) →
    (∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z, eval w x y z = 1) →
    ∃ t : FreeGroup (Fin 2), eval w (FreeGroup.of 0) (FreeGroup.of 1) t = 1

/-- At least six balanced occurrences of the last generator after cyclic reduction. -/
def H2 : Prop := ∀ w : FreeGroup (Fin 3),
    3 ≤ (reduceCyclically w.toWord).count (2,true) →
    (reduceCyclically w.toWord).count (2,false) = (reduceCyclically w.toWord).count (2,true) →
    ¬(∃ c u : FreeGroup (Fin 2), w = lift ![lift ![FreeGroup.of 0,FreeGroup.of 1] c,FreeGroup.of 2] u) →
    (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
      let k := x*y*x⁻¹*y⁻¹
      Commute x k → Commute y k → eval w x y (y^t*x^s*k^v) = 1) →
    (∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z, eval w x y z = 1) →
    ∃ t : FreeGroup (Fin 2), eval w (FreeGroup.of 0) (FreeGroup.of 1) t = 1

/-- Both remaining cases follow from the original step. -/
lemma converse (h : OMA.R_mo_207887_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro w hp hn shape witness fin
    exact (WordGirth.single_test w).mpr (h w shape witness (GroupLinear.linear_witness w fin)
      (zero_of_balance w (hp.trans hn.symm)) ((WordProfinite.free_pair w).mp fin))
  · intro w _ bal shape witness fin
    exact (WordGirth.single_test w).mpr (h w shape witness (GroupLinear.linear_witness w fin)
      (zero_of_balance w bal.symm) ((WordProfinite.free_pair w).mp fin))

theorem main : H1 → H2 → OMA.R_mo_207887_R1.H1 := by
  intro four many w shape witness _ zero pro
  have fin := (WordProfinite.free_pair w).mpr pro
  apply (WordGirth.single_test w).mp
  have bal := cyclic_balance w zero
  rcases lt_trichotomy ((reduceCyclically w.toWord).count (2,true)) 2 with h|h|h
  · exact short_transfer w zero (by omega) fin (FreeGroup (Fin 2)) (FreeGroup.of 0) (FreeGroup.of 1)
  · exact four w h (bal.symm.trans h) shape witness fin
  · exact many w h bal.symm shape witness fin

end OMA.R_mo_207887_R1_H1_R1
