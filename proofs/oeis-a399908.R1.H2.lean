import OMAReductions.R_oeis_a399908_R1

/-!
# Kernel verification of the first 32 infinite greedy quasi-barrycade rows

The input specifies finite prefixes. For each row the verifier records all
earlier nonempty prefix sums through 719400. It checks each selected label,
all smaller unused labels, and the first sum beyond this cutoff. Bits are
split into chunks to keep evaluation within the checker memory limit.
The finite-prefix theorem in the parent reduction then determines every
subsequent label in these 32 rows.
-/

namespace BarryCert
open OMA.S_oeis_a399908 OMA.R_oeis_a399908_R1

def prior (a : ℕ → ℕ → ℕ) (r x : ℕ) : Prop :=
  ∃ s < r, ∃ j, 0 < j ∧ partialSum a s j=x

def covered (used block v : ℕ) : Bool :=
  let low := 2^v-1
  (((used ||| (block &&& low) ||| 1) &&& low) == low)

theorem cover_sound {used block v : ℕ} (hc : covered used block v=true) (q : ℕ) (l : q < v) :
    used.testBit q=true ∨ block.testBit q=true ∨ q=0 := by
  simp only [covered,beq_iff_eq] at hc
  have h := congrArg (fun x : ℕ => x.testBit q) hc
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,decide_eq_true l,
    Bool.and_true,Bool.or_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  tauto

def walk (used block room : ℕ) : List ℕ → Bool
  | [] => covered used block (room+1)
  | v::xs => decide (0 < v ∧ v ≤ room) && !used.testBit v && !block.testBit v &&
    covered used block v && walk (used ||| 2^v) (block >>> v) (room-v) xs

theorem walk_sound {a : ℕ → ℕ → ℕ} (g : greedy a) (r : ℕ) (xs : List ℕ)
    (k used block room : ℕ)
    (hu : ∀ q, used.testBit q=true ↔ ∃ i < k, a r i=q)
    (hb : ∀ q ≤ room, block.testBit q=true ↔ prior a r (partialSum a r k+q))
    (ok : walk used block room xs=true) :
    (∀ i (hi : i < xs.length), a r (k+i)=xs[i]) ∧
      partialSum a r k+room < partialSum a r (k+xs.length+1) := by
  induction xs generalizing k used block room with
  | nil =>
    refine ⟨by simp,?_⟩
    simp only [List.length_nil,Nat.add_zero,sum_step]
    have real := (g r k).1
    by_contra! h
    have vroom : a r k ≤ room := by omega
    rcases cover_sound ok (a r k) (by omega) with seen|hit|zero
    · obtain ⟨i,hi,eq⟩ := (hu _).mp seen
      exact real.2.1 i hi eq
    · obtain ⟨s,hs,j,hj,eq⟩ := (hb _ vroom).mp hit
      exact real.2.2 s hs j hj eq.symm
    · have := real.1;omega
  | cons v xs ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨⟨⟨vp,vr⟩,fresh⟩,free⟩,lower⟩,rest⟩ := ok
    have adm : allowed a r k v := by
      refine ⟨vp,?_,?_⟩
      · intro i hi e
        have yes := (hu v).mpr ⟨i,hi,e⟩
        simp [fresh] at yes
      · intro s hs j hj e
        have yes := (hb v vr).mpr ⟨s,hs,j,hj,e.symm⟩
        simp [free] at yes
    have value : a r k=v := by
      have best := (g r k).2 adm
      have real := (g r k).1
      by_contra ne
      rcases cover_sound lower (a r k) (by omega) with old|hit|zero
      · obtain ⟨i,hi,e⟩ := (hu _).mp old
        exact real.2.1 i hi e
      · obtain ⟨s,hs,j,hj,e⟩ := (hb _ (by omega)).mp hit
        exact real.2.2 s hs j hj e.symm
      · have := real.1;omega
    have nextUsed (q : ℕ) : (used ||| 2^v).testBit q=true ↔ ∃ i < k+1, a r i=q := by
      simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,hu]
      constructor
      · rintro (⟨i,hi,e⟩|e)
        · exact ⟨i,by omega,e⟩
        · exact ⟨k,by omega,by omega⟩
      · rintro ⟨i,hi,e⟩
        rcases lt_or_eq_of_le (show i ≤ k by omega) with lt|rfl
        · exact Or.inl ⟨i,lt,e⟩
        · right;omega
    have nextBlock (q : ℕ) (hq : q ≤ room-v) :
        (block >>> v).testBit q=true ↔ prior a r (partialSum a r (k+1)+q) := by
      rw [Nat.testBit_shiftRight,hb _ (by omega),sum_step,value,Nat.add_assoc]
    obtain ⟨entries,last⟩ := ih (k+1) _ _ _ nextUsed nextBlock rest
    refine ⟨?_,?_⟩
    · intro i hi
      cases i with
      | zero => simpa using value
      | succ i =>
        have e := entries i (by simpa using hi)
        simpa only [List.getElem_cons_succ,show k+(i+1)=k+1+i by omega] using e
    · rw [sum_step,value] at last
      simpa only [List.length_cons,show k+(xs.length+1)=k+1+xs.length by omega,
        show partialSum a r k+v+(room-v)=partialSum a r k+room by omega] using last

/-- Every set bit is a nonempty prefix sum, measured from the start of the list. -/
def marks : List ℕ → ℕ
  | [] => 0
  | v::xs => (marks xs ||| 1) <<< v

theorem marks_sound {a : ℕ → ℕ → ℕ} (g : greedy a) (r : ℕ) (xs : List ℕ) (k : ℕ)
    (h : ∀ i (hi : i < xs.length), a r (k+i)=xs[i]) (x : ℕ) :
    (marks xs).testBit x=true ↔
      ∃ j, 0 < j ∧ j ≤ xs.length ∧ partialSum a r (k+j)=partialSum a r k+x := by
  induction xs generalizing k x with
  | nil => simp [marks]
  | cons v xs ih =>
    have first : a r k=v := by
      have e := h 0 (by simp)
      change a r (k+0)=v at e
      exact e
    have rest (i : ℕ) (hi : i < xs.length) : a r (k+1+i)=xs[i] := by
      have e := h (i+1) (by simpa using hi)
      simpa only [List.getElem_cons_succ,show k+(i+1)=k+1+i by omega] using e
    rw [marks,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_or,
      Bool.or_eq_true,Nat.testBit_one_eq_true_iff_self_eq_zero,ih _ rest]
    simp only [List.length_cons]
    constructor
    · rintro ⟨le,⟨j,pos,bound,e⟩|zero⟩
      · refine ⟨j+1,by omega,by omega,?_⟩
        rw [sum_step,first] at e
        rw [show k+(j+1)=k+1+j by omega];omega
      · exact ⟨1,by omega,by omega,by rw [sum_step,first];omega⟩
    · rintro ⟨j,pos,bound,e⟩
      have le := (sum_increasing g r).monotone (show k+1 ≤ k+j by omega)
      rw [sum_step,first] at le
      refine ⟨by omega,?_⟩
      by_cases small : j=1
      · subst j;rw [sum_step,first] at e;right;omega
      · left
        refine ⟨j-1,by omega,by omega,?_⟩
        rw [show k+1+(j-1)=k+j by omega,e,sum_step,first];omega

def shape (r : ℕ) (L : List ℕ) : Bool :=
  match r with
  | 0 => true
  | 1 => L[0]? == some 2
  | 2 => L[0]? == some 4 && L[1]? == some 3 && L[2]? == some 1
  | _+3 => match L with
    | [] => false
    | f::l => decide (f-2 ≤ l.length) && (l.take (f-2)).all (fun v => decide (v+1 < f))

def localClaim (a : ℕ → ℕ → ℕ) (r : ℕ) : Prop :=
  (r=1 → a r 0=2) ∧ (r=2 → a r 0=4 ∧ a r 1=3 ∧ a r 2=1) ∧
  (3 ≤ r → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0)

theorem shape_sound {a : ℕ → ℕ → ℕ} (r : ℕ) (L : List ℕ)
    (entries : ∀ i (hi : i < L.length), a r i=L[i]) (ok : shape r L=true) : localClaim a r := by
  have get (i v : ℕ) (eq : L[i]?=some v) : a r i=v := by
    obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp eq
    exact (entries i hi).trans e
  rcases r with _|r
  · simp [localClaim]
  rcases r with _|r
  · simp only [shape,beq_iff_eq] at ok
    exact ⟨fun _ => get 0 2 ok,by omega,by omega⟩
  rcases r with _|r
  · simp only [shape,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨by omega,fun _ => ⟨get 0 4 ok.1.1,get 1 3 ok.1.2,get 2 1 ok.2⟩,by omega⟩
  cases L with
  | nil => simp [shape] at ok
  | cons f l =>
    simp only [shape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    have head : a (r+3) 0=f := by exact entries 0 (by simp)
    refine ⟨by omega,by omega,?_⟩
    intro _ i pos hi
    rw [head] at hi ⊢
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have ht : t < (l.take (f-2)).length := by simp;omega
    have inc := ok.2 _ (List.getElem_mem ht)
    have eq := entries (t+1) (by simp;omega)
    simpa only [List.getElem_take,List.getElem_cons_succ,eq] using inc

def verify (M r F : ℕ) : List (List ℕ) → Bool
  | [] => true
  | xs::rest => shape r xs && walk 0 F M xs && verify M (r+1) (F ||| marks xs) rest

theorem verify_sound {a : ℕ → ℕ → ℕ} (g : greedy a) (M : ℕ) (rows : List (List ℕ)) (r F : ℕ)
    (bits : ∀ x ≤ M, F.testBit x=true ↔ prior a r x) (ok : verify M r F rows=true) :
    ∀ s, r ≤ s → s < r+rows.length → localClaim a s := by
  induction rows generalizing r F with
  | nil => intro s le lt;simp at lt;omega
  | cons xs rows ih =>
    change (shape r xs && walk 0 F M xs && verify M (r+1) (F ||| marks xs) rows)=true at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨t,last⟩ := walk_sound g r xs 0 0 F M (by simp) (by simpa [partialSum] using bits) ok.1.2
    simp only [Nat.zero_add,show partialSum a r 0=0 by simp [partialSum]] at t last
    have next (x : ℕ) (hx : x ≤ M) : (F ||| marks xs).testBit x=true ↔ prior a (r+1) x := by
      rw [Nat.testBit_or,Bool.or_eq_true,bits _ hx]
      have m := marks_sound g r xs 0 (by simpa using t) x
      simp only [Nat.zero_add,show partialSum a r 0=0 by simp [partialSum]] at m
      rw [m]
      constructor
      · rintro (⟨s,hs,j,pos,e⟩|⟨j,pos,limit,e⟩)
        · exact ⟨s,by omega,j,pos,e⟩
        · exact ⟨r,by omega,j,pos,e⟩
      · rintro ⟨s,hs,j,pos,e⟩
        rcases lt_or_eq_of_le (show s ≤ r by omega) with lt|rfl
        · exact Or.inl ⟨_,lt,j,pos,e⟩
        · right
          refine ⟨j,pos,?_,e⟩
          by_contra! high
          have le := (sum_increasing g s).monotone (show xs.length+1 ≤ j by omega)
          omega
    intro s le lt
    by_cases eq : s=r
    · subst s;exact shape_sound _ xs t ok.1.1
    · apply ih (r+1) _ next ok.2 s (by omega)
      simp only [List.length_cons] at lt;omega

end BarryCert

namespace BarryChunks
open BarryCert

def labels : List ℕ → ℕ
  | [] => 0
  | v::xs => 2^v ||| labels xs

theorem cover_eq (U B b n : ℕ) (h : ∀ q < n, B.testBit q=b.testBit q) :
    covered U B n=covered U b n := by
  have mask : B &&& (2^n-1) = b &&& (2^n-1) := by
    apply Nat.eq_of_testBit_eq
    intro q
    by_cases l : q < n <;> simp [l,h]
  simp only [covered,mask]

theorem stitch (xs ys : List ℕ) (U B b room : ℕ) (fit : xs.sum ≤ room)
    (equal : ∀ q ≤ xs.sum, B.testBit q=b.testBit q)
    (short : walk U b xs.sum xs=true)
    (next : walk (U ||| labels xs) (B >>> xs.sum) (room-xs.sum) ys=true) :
    walk U B room (xs++ys)=true := by
  induction xs generalizing U B b room with
  | nil => simpa [labels] using next
  | cons v xs ih =>
    simp only [List.sum_cons] at fit equal short next
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at short
    obtain ⟨⟨⟨⟨⟨pos,_⟩,fresh⟩,free⟩,lower⟩,rest⟩ := short
    simp only [List.cons_append,walk,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
    refine ⟨⟨⟨⟨⟨pos,by omega⟩,fresh⟩,by rw [equal _ (by omega)];exact free⟩,?_⟩,?_⟩
    · rwa [cover_eq U B b v (fun q h => equal _ (by omega))]
    · apply ih (U ||| 2^v) (B >>> v) (b >>> v) (room-v) (by omega)
      · intro q h;simp only [Nat.testBit_shiftRight];exact equal _ (by omega)
      · simpa only [Nat.add_sub_cancel_left] using rest
      · simpa only [labels,←Nat.or_assoc,Nat.shiftRight_add,Nat.sub_sub] using next

def chunkWalk (U B room : ℕ) : List (List ℕ) → Bool
  | [] => covered U B (room+1)
  | l::ls => let n:=l.sum
    decide (n ≤ room) && walk U (B &&& (2^(n+1)-1)) n l &&
      chunkWalk (U ||| labels l) (B >>> n) (room-n) ls

theorem chunk_walk_sound (ls : List (List ℕ)) (U B room : ℕ) (h : chunkWalk U B room ls=true) :
    walk U B room ls.flatten=true := by
  induction ls generalizing U B room with
  | nil => exact h
  | cons l ls ih =>
    simp only [chunkWalk,Bool.and_eq_true,decide_eq_true_eq] at h
    apply stitch l ls.flatten _ _ _ room h.1.1 _ h.1.2 (ih _ _ _ h.2)
    intro q hq;simp [show q < l.sum+1 by omega]

theorem marks_append (xs ys : List ℕ) :
    marks (xs++ys)=marks xs ||| (marks ys <<< xs.sum) := by
  induction xs with
  | nil => simp [marks]
  | cons v xs ih =>
    simp only [List.cons_append,List.sum_cons,marks,ih,Nat.shiftLeft_or_distrib,
      show v+xs.sum=xs.sum+v by omega,Nat.shiftLeft_add]
    ac_rfl

def chunkMarks : List (List ℕ) → ℕ
  | [] => 0
  | l::ls => marks l ||| (chunkMarks ls <<< l.sum)

theorem chunk_marks_eq (ls : List (List ℕ)) : chunkMarks ls=marks ls.flatten := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.flatten_cons,marks_append,chunkMarks,ih]

def audit (M r F : ℕ) : List (List (List ℕ)) → Bool
  | [] => true
  | ls::rs => shape r ls.flatten && chunkWalk 0 F M ls &&
    audit M (r+1) (F ||| chunkMarks ls) rs

theorem audit_sound (M : ℕ) (rs : List (List (List ℕ))) (r F : ℕ) (h : audit M r F rs=true) :
    verify M r F (rs.map List.flatten)=true := by
  induction rs generalizing r F with
  | nil => rfl
  | cons ls rs ih =>
    simp only [audit,Bool.and_eq_true] at h
    simp only [List.map_cons,verify,Bool.and_eq_true]
    refine ⟨⟨h.1.1,chunk_walk_sound ls _ _ _ h.1.2⟩,?_⟩
    rw [←chunk_marks_eq]
    exact ih _ _ h.2

end BarryChunks

namespace BarryNumerical
open BarryCert BarryChunks

def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, code => code % 2^w :: unpack w n (code >>> w)

def row0 : List (List ℕ) :=
  [List.range' 1 32,
    List.range' 33 32,
    List.range' 65 32,
    List.range' 97 32,
    List.range' 129 32,
    List.range' 161 32,
    List.range' 193 32,
    List.range' 225 32,
    List.range' 257 32,
    List.range' 289 32,
    List.range' 321 32,
    List.range' 353 32,
    List.range' 385 32,
    List.range' 417 32,
    List.range' 449 32,
    List.range' 481 32,
    List.range' 513 32,
    List.range' 545 32,
    List.range' 577 32,
    List.range' 609 32,
    List.range' 641 32,
    List.range' 673 32,
    List.range' 705 32,
    List.range' 737 32,
    List.range' 769 32,
    List.range' 801 32,
    List.range' 833 32,
    List.range' 865 32,
    List.range' 897 32,
    List.range' 929 32,
    List.range' 961 32,
    List.range' 993 32,
    List.range' 1025 32,
    List.range' 1057 32,
    List.range' 1089 32,
    List.range' 1121 32,
    List.range' 1153 32,
    List.range' 1185 15]

def row1 : List (List ℕ) :=
  [List.range' 2 32,
    List.range' 34 32,
    List.range' 66 32,
    List.range' 98 32,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row2 : List (List ℕ) :=
  [unpack 6 32 0x8607de75c6da6585d65544d24503ce34c2ca2481c61410c4,
    List.range' 34 32,
    List.range' 66 32,
    List.range' 98 32,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row3 : List (List ℕ) :=
  [unpack 6 32 0x8607de75c6da6585d65544d24503ce34c2481c318508404b,
    List.range' 34 32,
    List.range' 66 32,
    List.range' 98 32,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row4 : List (List ℕ) :=
  [unpack 6 32 0x8607de75c6da6585d65544d23ce30d2ca1092031c6042151,
    List.range' 34 32,
    List.range' 66 32,
    List.range' 98 32,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row5 : List (List ℕ) :=
  [unpack 6 32 0x8607dc6da6585d65544d23ce41124d3072ca2010861440de,
    List.range' 34 32,
    List.range' 66 32,
    List.range' 98 32,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row6 : List (List ℕ) :=
  [unpack 6 32 0x7de75c6da6585d44d654e34c3d241120a2451c40810cb1a8,
    unpack 7 32 0x8301fbe7af1dba72e1bb66ad19b262c17ae5ab15aa52992a44685120,
    List.range' 66 32,
    List.range' 98 32,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row7 : List (List ℕ) :=
  [unpack 6 32 0x7de75a65c6d85565d44d138d30b40f2881841470c90814b4,
    unpack 7 32 0x8301fbe7af1dba72e1bb66ac98b05eb962d56a94a750992a446890a0,
    List.range' 66 32,
    List.range' 98 32,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row8 : List (List ℕ) :=
  [unpack 7 32 0x3e78e9c3668a18325cb15264880e1a30791101420a062c3010e084cb,
    unpack 6 32 0xffef7cefae78df6d74cf2c70beeb2dae9aa6927a258a3860,
    unpack 7 32 0xc382fdebb72ddab362bd6ab529d2a3427ce9b324c88f1a2c4870a0c0,
    List.range' 98 32,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row9 : List (List ℕ) :=
  [unpack 7 32 0x3e78e9a386cc15325ca132458890123840f16186051a0850106103e6,
    unpack 6 32 0xffef7cefae78df6d74c73cb0bedbacaeaa689e69648e2821,
    unpack 7 32 0xbf7aedcb76acd8af5aad4a74a8d09f3a6cb992a4c88f16344870a041,
    unpack 8 32 0x81807f7e7d7c7b7a797877767574737271706f6e6d6c6b6a6968676463626160,
    List.range' 130 32,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row10 : List (List ℕ) :=
  [unpack 8 32 0x1e1f1b1d1918171c1a141516120f130c1106100a050907080e040b03020d0182,
    unpack 6 32 0xffef7cefae78db7d73d32c70beeb2baada689e59a48a3860,
    unpack 7 32 0xbf7aedcb766d58af5aad3a94a8d09d3e6cc972a4c88f1a2c483021c2,
    unpack 7 32 0xfffbefcf7ebcf8efdbaf4e5cf8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0,
    unpack 8 32 0xa1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a8988878685848380,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row11 : List (List ℕ) :=
  [unpack 8 32 0x231b1d1e1a18171c1913141112160b15100f07050a090806040e010c02030d84,
    unpack 6 32 0xffef7bf3adf9e36d74cf2c70beeaeab6ca689e69618227e4,
    unpack 7 32 0xbf7aedcb56ecd8af5aa55a74a8cfa13a6cc972a4c88f1a2c281121c1,
    unpack 7 32 0xfffbefcf7ebcf8efdbaf3e9cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0,
    unpack 8 32 0xa1a09f9e9d9c9b9a999897969594939291908f8e8d8c8b8a8988878685818280,
    List.range' 162 32,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row12 : List (List ℕ) :=
  [unpack 8 32 0x221d201c191b18171615121a0f1110130b0d040508030c0a010602140e0709a6,
    unpack 7 32 0x82f9ebc76e9c376ce5ab466c98b05eb95ad58a94a64a8d4274884f1f,
    unpack 7 32 0xbf7aedcb76acd8af5a9d2ab528d09d3e6cc972a4c88f1a2c48709fc0,
    unpack 7 32 0xfffbefcf7ebcf8efdbaf4e7cb8f0dfbb6ebd9ab4e8cf97364c78b061,
    unpack 8 32 0x9f9e9d9c9b9a999897969492959391908f8e8d8c8b8a89888786848583828180,
    unpack 8 32 0xc1c0bfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a4a3a2a1a0,
    List.range' 194 32,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row13 : List (List ℕ) :=
  [unpack 8 32 0x231f1d1c1b151418171312111a19100c0f0e08040d0906050b03010a071602cb,
    unpack 6 32 0xffdfbcebbe78df6d74c31cf2beeb6caeaa648a79689a181e,
    unpack 7 32 0xbf7aedcb76acd8af5aad4a74a8d09f3a6cc972a2c9911e344830e140,
    unpack 7 32 0xfffbefcf7ebcf8efdbaf4e7cb8f0dfbb66dd7a7568cd933e5c78b0e0,
    unpack 8 32 0x9f9e9d9c9b9a999897969594939291908f8e8d8c8b898a888786858483828180,
    List.range' 160 32,
    unpack 8 32 0xe1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdccc9c8c7c6c5c4c3c2c1c0,
    List.range' 226 32,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row14 : List (List ℕ) :=
  [unpack 8 32 0x1d231c1b1a161e1915131210180f0e1711080c0a050b04030607090102140dec,
    unpack 6 32 0xffef7bf37eb6d74e78cb3c70beeb6caeaa689e592282685f,
    unpack 7 32 0xbf7aedcb76acd8af5aad4a54e8519d367cb992a4c88f16344870a0c0,
    unpack 7 32 0xfffbefcf7ebcf6ebe3bf4e7cb8f0dfbb6ecd7a7567d19b2e4c78b0e0,
    unpack 8 32 0x9f9e9d9c9b9a999897969594939291908e8f8d8c8b8a88898786858384828180,
    unpack 8 32 0xbfbebdbcbbbab9b7b5b8b6b4b3b2b1b0afaeadacabaaa9a7a8a6a5a4a3a2a1a0,
    unpack 8 32 0xdfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c7c8c6c5c4c3c2c1c0,
    unpack 9 32 0x80c01fefe7ebf1f6fa7cbe1eef67abd1e6f278bc1deee76ba9d2e873b99cae471b89c2e0,
    List.range' 258 32,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row15 : List (List ℕ) :=
  [unpack 9 32 0x120783a1c0d06c32180b8502216098481e0d0602c2005070240e01020280606040082b1a,
    unpack 6 32 0xffef7cebbe78df6d35cb3c31bedbabb2aa678e2a2696181f,
    unpack 7 32 0xbf7ae5db76acd8af5aad4a74a8ce9f426cc972a4498f1a1c5890a0c0,
    unpack 7 32 0xfffbefcf7ebcf8efdbaf3e9cb8f0dfb776cd7a7568cf9b2e4c78b0e0,
    unpack 8 32 0xa09e9d9c9a9b999897969594939291908d8c8f8e8b8a89878886858483828180,
    unpack 8 32 0xbebfbdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a5a6a4a3a2a19f,
    unpack 8 32 0xdedfdddcdbdad9d8d7d6d5d4d3d2d1d0cecccfcdcbcac9c8c7c6c5c4c3c2c1c0,
    List.range' 224 32,
    unpack 9 32 0x90c823f1e8ec7237188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c060500,
    List.range' 290 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row16 : List (List ℕ) :=
  [unpack 9 32 0xf07c341d1186c32160b8382018098302a120583410070a0101e03010240205030282341,
    unpack 6 32 0xfbdffbf3ae78df6d73cb4c70baaa6cb6fae89e19649a281c,
    unpack 7 32 0xbb82f5cb76acd8af52b55a74a8d09b3e64e972a4c79116343890a0c0,
    unpack 7 32 0xfffbefcf5efcf8ebdfb74e7cb8f0dfbb6ecd7a7567d19b2e4c78b0df,
    unpack 8 32 0xa09e9d9c9a9b999897969495939291908f8e8d8c8b8a89888786858483828180,
    unpack 8 32 0xbfbebdbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a7a8a6a4a5a3a19fa2,
    unpack 8 32 0xdfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c4c5c3c2c1c0,
    List.range' 224 32,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a090581c0a0300,
    List.range' 288 32,
    List.range' 322 32,
    List.range' 354 32,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row17 : List (List ℕ) :=
  [unpack 9 32 0xf0603a1c0b868441b0c8482c140a8201c130683c080a058181809038400205088080772,
    unpack 7 32 0x80f9ebc76e1d396ed5b3364c1a315ca56ac56bd5284e95226468501f,
    unpack 7 32 0xbd7eedcb56ecd7b15aad4a54e8d09d3e6cc9726547911a2c385120bf,
    unpack 7 32 0xfffbe7bf5f7cf8efdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0,
    unpack 8 32 0x9f9e9d9b9c9a999897969594929391908f8e8d8c8b8a89888785868384828180,
    unpack 8 32 0xbfbebdbcb9b8bbbab7b6b5b4b3b2b1b0afaeadacabaaa9a8a5a7a6a4a3a2a1a0,
    unpack 8 32 0xdfdedddcdbdad9d8d7d6d5d4d3d1d2d0cfcecdcbcccac9c8c6c7c5c4c3c2c1c0,
    unpack 8 32 0xfffefdfcfaf8fbf9f7f6f5f4f3f2f1f0efeeedeceaebe9e8e7e6e5e4e3e2e1e0,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c8542e130883c1a0b0481c0a0300,
    unpack 9 32 0x9fcfa7b3c9dcea73389bcda6b3499cca633097cb65d2c95caa532893c9a4b2491c8a4320,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8945a1d0a8340,
    unpack 9 32 0xc0e02ff7ebedf2f77abcde2ef76badd2e770b7dbadb6cb5daad368b3d9acb64b1d8ac360,
    List.range' 386 32,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row18 : List (List ℕ) :=
  [unpack 9 32 0xd0843c190b87c38220d86026100782c2212040380604050340c1503830120501050038a,
    unpack 6 32 0xffef7cefae78df6d74cf2c2ebedc6ca6ba27aa09258e6756,
    unpack 7 32 0xbd7eedcb76ac57ad66ad4a74a8cfa13664e952e4498f1a2c3890a0c0,
    unpack 7 32 0xfffbefcf7ebcf8efdbaf4e7cb8efe1bb6ecd7ab4e8cf9b265c78b061,
    unpack 8 32 0x9f9d9e9c9a9b999897969594939291908f8e8d8b8c8a89888786848382858180,
    unpack 8 32 0xbebfbdbcbbbab9b8b7b6b5b4b3b2b1b0afadaeacabaaa9a8a7a6a5a3a4a2a1a0,
    unpack 8 32 0xdfdddedcdbdad9d7d8d6d5d4d2d3d1d0cfcecdcccbcac9c8c5c4c7c6c3c2c1c0,
    unpack 8 32 0xfffefdfcfbfaf9f8f6f7f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0,
    unpack 9 32 0x8fc7a3b1c8dc6a33188b45e2b1489c4a231087c3a1b0c85c2a1308834120f0581c0a0300,
    unpack 9 32 0x9fcfa7b3c9dce675389bcda6b3499cca633097cba5b2c95caa532893c9a4b2491c8a4320,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a9d4aa151a7d3a9b4ca5d2a9348a3d1a8b44a1d0a8340,
    unpack 9 32 0xbfdfaf97dbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360,
    unpack 9 32 0xd0e833f9ecee73379acce632f96cae532792c8e431f8ec6e331788c3e1b0b84c1e0b0380,
    List.range' 418 32,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row19 : List (List ℕ) :=
  [unpack 9 32 0x11080221a10850201b0e0601e190685c10160604c0609090082a050701002060502c0fbc,
    unpack 6 32 0xffef7bebce78df5d33cb1db0bafa2daeaa63b2696791f75e,
    unpack 7 32 0xbf7aedcb766d57ad62a53ab4a8cfa13274d97225498d1e2c38906140,
    unpack 8 32 0x807e7d7c797b7a77787675747372716f6e6d706c6a6b69686667656463626061,
    unpack 8 32 0xa09e9d9c9b9a999897969594929391908f8e8d8c8b8a8988878685848382817f,
    unpack 8 32 0xbfbdbebcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a3a4a1a29f,
    unpack 8 32 0xdde0dfdcdbdad9d8d7d6d5d4d3d2d1cfd0cecdcccbc9cac8c7c6c5c4c3c2c1c0,
    unpack 8 32 0xfffefdfcfbfaf9f8f6f7f5f4f3f2f0f1efeeedebeceae9e8e7e6e5e4e3e2e1de,
    unpack 9 32 0x8ec823d1c8dc6a33188bc5a2b1489c4a230f8843a1b0c85c2a130883c1a0b0481c0a0300,
    unpack 9 32 0x9fcfa7b3c9dcea73389bcda6b3499cca632f984ba5b2c95caa532893c9a4b2491c8a431f,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a954ea350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a8340,
    unpack 9 32 0xbfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5da6d568b3d9acb64b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3398cbe572d94c9e4b2390c7e3b1b8cc5e2b1388c3e1b0b84c1e0b0380,
    unpack 9 32 0xe0f037fbedeeeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab53a8d3e9b4ba4d1e8745a0,
    List.range' 450 32,
    List.range' 482 32,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row20 : List (List ℕ) :=
  [unpack 9 32 0xf08838210c050340f0e85c2c0e09840320d0a81c180b010240a110181024010302015fa,
    unpack 7 32 0x7cf5e3b80e9cb86ed5b3466b993160bd6aa52b142b4a9d324407cda3,
    unpack 7 32 0xbf7ae5bbb6ac59af5aad4a5469d09f3a6cc972a4c88f1a24585061bf,
    unpack 7 32 0xfffbe7df7ebcf8efdbaf4e7c796ee1bf6ecd5af469cf9b2e4c58f0e0,
    unpack 8 32 0x9f9e9d9c9b9a999896979594939291908f8e8d8c8b8a89878886858483828081,
    unpack 8 32 0xbfbebdbcbbb8b9bab7b6b5b4b3b2b1b0afaeacadaaaba8a7a9a6a5a4a3a2a1a0,
    unpack 8 32 0xe0dedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2c1c0,
    unpack 8 32 0xfdfcfffefbfaf9f8f7f5f6f4f3f2f1f0efeeedeceaebe9e8e7e6e5e4e3e2e1df,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc562d1489c4a230f8843a1b0c8542e130883c1a0b0481c0a0300,
    unpack 9 32 0x9f4f27f3d9dcea73389bcda6b3499cca6330974be5b2c95caa532893c9a4b2491c8a4320,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a9d4aa350a753e9b4ca5d2a9348a3d1a8b44a1d0a8340,
    unpack 9 32 0xbfdfafb7cbddeaf378bbddaeb74b9dc6e570b7dbadb6cb5daad368b3d9acb64b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3398cbe5b2b94c9e4b2390c7e3b1b8cc5e2b1189c3e1b0b84c1e0b0380,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb69b5d9ecb63b0d7ebb5bacd5eab53a8d3e9b4ba4d1e8b43a0,
    unpack 9 32 0xeff7bbbdcedf67b5d8ebf5babd4e9f4ba3d0e7f3b9bcce5f2b93c8e3f1b8bc4e1f0b81c1,
    unpack 10 32 0x806007fdfe7f5fc7edf87ddf67d5f47cdf27c5f07bdee7b5ec7adea7a5e879de6795e478de2785e0,
    List.range' 514 32,
    List.range' 546 32,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row21 : List (List ℕ) :=
  [unpack 10 32 0x801e05c1d0701b0601a04c1503c10030190241602811014060200203803034010480402c1401e26,
    unpack 6 32 0xffeefdebce39df5d32db1c33beeaeab69b289e68df8a5864,
    unpack 7 32 0xbf76f5cb76ac59af5aad4a7469509f2e6ca9d324c88f1a2c48706042,
    unpack 7 32 0xfdffefcf7ebcf8efdbaf2e3d39f0dfb7769d9ab5e8cd9f2e4c78b0e0,
    unpack 8 32 0x9f9e9d9b9c9a999897969594939291908f8e8d8b8c8a89878886858483828180,
    unpack 8 32 0xc0bebdb8b7b6b9bcbbbab5b3b4b2b1b0afaeacadabaaa9a8a7a6a5a4a3a2a1a0,
    unpack 8 32 0xdfdedddcdbdad9d7d8d6d5d4d3d2d1d0cecfcdcccbcac9c8c7c6c5c4c3c2c1bf,
    unpack 8 32 0xfffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e4e5e3e1e2e0,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc5a27128ac52231087c3a1b0b8642a130883c1a0b0481c0a0300,
    unpack 9 32 0x9fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2b964aa532893c964d2491c8a4121,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aa952aad4ea350a7d3a9b4ca5d2a9348a3d1a8945a1d0a8340,
    unpack 9 32 0xbfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9ac965b1d8ac360,
    unpack 9 32 0xcf67f3b9ccde6b3398cbe5b2b94c9e4b2390c7e3b1b8cc5e2b1387c461b0b84c1e0b0380,
    List.range' 416 32,
    unpack 9 32 0xeff7bbbdcedf6bb3d8eb75fabd4e9f4ba3d0e7f3b9bcce572f93c8e3f1b8bc4e1f0b83c0,
    unpack 9 32 0xffffbfbfcfdfebf3f8fbfdbebf4f9fcbe3eff87bbdbecf5fabd3e8f3f9bcbe4f1f8bc3e0,
    unpack 10 32 0x87e1e8761c86e1a8661885e168561484e128461083a0f8360c82e0a8260881e068160480e0280600,
    unpack 10 32 0x906408fe3e8f63c8ee3a8e6388de368d6348ce328c6308be2e8b62c8ae2a8a62889e2488e2288620,
    List.range' 578 32,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row22 : List (List ℕ) :=
  [unpack 10 32 0x781c06c210641505c100680b0480f0580e0340901c11020020600a0141301801030140100307e48,
    unpack 7 32 0x80f5e3f74edcb86ecdb3568c98315cb57a652b15a54ea922240a0ea3,
    unpack 7 32 0xbf8aedcb56ecd8af56b54a74a8cd9d427cc972644a8f1a245870a0be,
    unpack 7 32 0xfff3f7df7ebcf8efcfb74e5d78efe1bb6ecd7ab4e8cd9f2e4c78705e,
    unpack 8 32 0x9f9e9d9c9b9a999897969594929190938f8d8b8e8c8a89888687858482838180,
    unpack 8 32 0xbec0bfbcbbbab9b8b7b6b5b4b3b2b1b0afaeadacabaaa9a8a7a6a5a4a2a3a1a0,
    unpack 8 32 0xdfdedddcdbdad9d8d7d5d6d4d3d2d1d0cfcecdcccbcac9c8c6c7c4c5c2c1c3bd,
    List.range' 224 32,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc5a2b1489c4a230f8843a1b0c85c2a13088341e090581c0a0300,
    unpack 9 32 0x9fcfa793d9dcea73389b4de6b3499cc6653097cba5b2c95caa532893c92472692c8a4320,
    unpack 9 32 0xafd7abb5cadd6ab358abd56ad54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a8340,
    unpack 9 32 0xbfdfafb7cbddeaf378bbdd6ed74b9dcae370b7dbadb6cb5daad368b3d96c766b258ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3199cbe5b2b94c9e4b2390c7e3b1b8cc5e2b1388c3e1b0b84c1e0b0380,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63afd86bb5bacd5eab53a8d3e9b4ba4d1e8b43a0,
    unpack 9 32 0xeff7bbbdbee76bb3d8ebf5babd4e9f4ba3d0e7f3b9bcce5f2b93c8e3f1b8bc4e1f0b83c0,
    unpack 9 32 0xffffbfbfcfdfebf3f8fbfdbebf4f9fcbe3f0f7fbbdbecf5fabd3e7f479bcbe4f1f8bc3e0,
    unpack 10 32 0x8821e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881e068160480e0280201,
    unpack 10 32 0x8fe3e8f63c8ee3a8e6388de358da348ce328c6308be2e8b62c8ae2a8a62889e268962488e228861f,
    unpack 10 32 0x9866097e5e9765c96e5a9665895e569565494e529465093e4e9364c92e4a926469164490e4290640,
    List.range' 610 32,
    List.range' 642 32,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row23 : List (List ℕ) :=
  [unpack 10 32 0x741e0881b05c1c0341a0641505003044130400b0300502418010120200703c0a018010081603a85,
    unpack 6 32 0xf3bffdfb9eb8df5cf6cb0bf1bb4b6baa9b289e692095f863,
    unpack 7 32 0xbd7eedcb76abd9b15aad4a34e9509f3a64d972a4c7911a2458706140,
    unpack 8 32 0x7e807c7d7b7a797778767574737271706f6e6c6d6a6b68696665636764626160,
    unpack 8 32 0xa19e9d9c9b9a999897969594939291908f8e8d8c8a8b88898786858483827f81,
    unpack 8 32 0xc0bebdbcbbbab8b9b7b6b4b5b3b2b1b0afaeadacabaaa9a8a6a7a5a4a3a2a09f,
    unpack 8 32 0xdfdedddcdbdad9d8d7d5d6d4d3d2d1d0cfcecdcbccc8c9cac7c6c5c4c3c2c1bf,
    unpack 8 32 0xfffefdfcfafbf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e6e7e5e4e2e3e1e0,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc5a2b148944e231087c3a190d85c2a130883c1a0b0481c0a0101,
    List.range' 288 32,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d269548a351e8b43a0d128540,
    unpack 9 32 0xbfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b359ecb64b1d8ac360,
    List.range' 384 32,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab53a8d369f4ba4d1e8b43a0,
    List.range' 448 32,
    unpack 9 32 0xffffbfbfcfdfebf3f8fbfdbebf4f9fcbe3f0f7fbbdbecf5fabd3e8f3f9bcbe4f1f87c5e0,
    List.range' 512 32,
    List.range' 544 32,
    List.range' 576 32,
    List.range' 608 32,
    unpack 10 32 0xa86a0a7e9ea769ca6e9aa6698a5e96a5694a4e92a4690a3e8ea368ca2e8aa2688a1e86a0e82a0680,
    List.range' 674 32,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row24 : List (List ℕ) :=
  [unpack 10 32 0x94200601e070170501b02c100581901c0e0300d04c06044050201503c0300804068010241202aae,
    unpack 6 32 0xffdfbaf3be78df6d35cf1c2fbb2a299268ddaabb67b2285f,
    unpack 7 32 0xbd86edcb76acd7b15aad4a74a8ce9f3684c97265488d1e2c1890e140,
    unpack 7 32 0xfffbefcf7ebcf7f1dbaf4e7cb8eee1bf6ecd7ab4e8cb9b3e4c78b05f,
    unpack 8 32 0xa09e9d9c9b9a999897949695939291908e8f8c8d8a8889868b87858483828180,
    unpack 8 32 0xbfbebdbcbbbab9b8b7b3b6b4b5b2b1b0afadaeacaba9aaa8a7a6a5a4a3a29fa1,
    List.range' 192 32,
    unpack 8 32 0xfffefdfcfbfaf9f8f7f6f5f4f3f1f2f0efeeedecebeae8e9e6e7e4e3e5e2e1e0,
    List.range' 256 32,
    unpack 9 32 0x9fcfa7b3b9e4ea73389bcda6b3499cc6653097cba5b2c95caa53289349e4b239248a4320,
    unpack 9 32 0xafd7abb5cadd6aaf56acd62ab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a8340,
    unpack 9 32 0xbfdfafb7cbddeaf378bbddaeb74b9dcae36fb85badb6cb5da6d568b3d9ac965b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3196cce5f2b94c9e4b2390c7e3b1b8cc5e2b1189c3e1b0b84c1e0b0380,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab51a9d3e9b4ba4d1e8b43a0,
    unpack 9 32 0xeff7bbbdcedf6bb3d8ebf5babd4e9f4ba3d0e7f3b9bcbe672b93c8e3f1b8bc4e1f0b83c0,
    unpack 9 32 0xffffbfbfcfdfebf3f8fbfdbebf4f9fcbe3f0f7fbbdbecf5fabd3e8f3f9bcbe4f178fc3e0,
    unpack 10 32 0x87e1e8761c86a1b8661885e168561484e128461083a0f8360c82e0a8260881e068160480e0280600,
    unpack 10 32 0x8fe3e8f63c8ee3a8e6388de368d6338d2328c6308be2e8b62c8ae2a8a62889e268962488e2288620,
    unpack 10 32 0x97e5e9765c96e5a9665895e569565494a539465093e4e9364c92e4a9264891e469164490e4290640,
    unpack 10 32 0x9fe7e9f67c9ee799ea789de769d6749ce729c6709be6e9b66c9ae6a9a26999e669966498e6298660,
    List.range' 640 32,
    unpack 10 32 0xb06c0afebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeacaaeaaaa6a8a9ea6a96a4a8ea2a86a0,
    List.range' 706 32,
    List.range' 738 32,
    List.range' 770 32,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row25 : List (List ℕ) :=
  [unpack 10 32 0x90120781d0681907c10054110380f0500c0341702802060080040506c0904c030100b0181601f09,
    unpack 6 32 0xfbff7bf39d36e35eb7cb3c2eaefb31aad9a9a259e28e1720,
    unpack 7 32 0xbb7b25cb56ebd9b15aad4a74a8cea13e64d97224ca8d1e2c4870a0c0,
    unpack 8 32 0x7e817d7c7b7a7978777675747372716f706d6e6b6c6a6869676665636261605f,
    unpack 8 32 0x9f9e9d9c9b9a999896979594939291908f8d8e8c8b8a8987868883848582807f,
    unpack 8 32 0xbfc1bdbcbbbab9b8b7b6b5b4b2b3b1b0afaeadacabaaa9a8a7a5a6a3a4a2a1a0,
    unpack 8 32 0xdfdedddcdbd9dad8d7d6d5d4d3d2d1d0cfcecdcccacbc9c7c8c6c5c4c3c2bec0,
    unpack 8 32 0xfffefdfcfbfaf9f8f6f7f5f4f3f2f1f0efeeedecebe9eae8e7e6e5e4e2e3e0e1,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc5a2b148944e230e87c421b0c85c2a130883c1a0b0481c060500,
    unpack 9 32 0x9fcfa7b3c9dcea71399bcda6b3499cca633097cba592d95caa532893c9a4b2491c8a4320,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a994da5d2a9348a3d1a8b44a1d0a8340,
    unpack 9 32 0xbf5fef97dbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3398cbe5b2b94c9e4b2390c7e3b1b8bc662b1189c3e170786c260b0380,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab51a9d3e9b4ba4d1e8b43a0,
    List.range' 448 32,
    unpack 9 32 0xffffbfbfcfdfebf3f8fbfdbebf4f9fcbe3f0f7fbbdbecf5fabd1e9f3f9bcbe4f1f8bc3e0,
    List.range' 512 32,
    unpack 10 32 0x8fe3e8f63c8ee3a8e6388de368d6348ce328c6308be2e8b62c8ae2a8a62889e26896238922288620,
    List.range' 576 32,
    List.range' 608 32,
    List.range' 640 32,
    List.range' 672 32,
    unpack 10 32 0xb7edeb76dcb6edab66d8b5ed6b56d4b4ed2b46d0b3eceb36ccb2ecab26c8b1ec5b1ac4b0ec2b06c0,
    List.range' 736 32,
    unpack 10 32 0xc8720c7f1ec771cc6f1ac6718c5f16c5714c4f12c4710c3f0ec370cc2f0ac1f06c1704c0f02c0700,
    List.range' 802 32,
    List.range' 834 32,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row26 : List (List ℕ) :=
  [unpack 10 32 0x602107c170881604c0d0681b0440f0180e05412050070201c0040901410028040081902c0303349,
    unpack 7 32 0x7d01ebc76e9c3772d993562d172f60b59ac56a53a64aa122a4680e9e,
    unpack 7 32 0xc17aedcb76acd8ad5ead4a74a8d09f325ce95364c88b1e1c47f06146,
    unpack 8 32 0x807e7d7c7b7a7978767775737472716e6d706f6b6c6a6867666569646362615f,
    unpack 8 32 0x9f9d9e9a9c9b999896959793949290918f8e8c8b8a898d88878684858382817f,
    unpack 8 32 0xc0bebdbcbbbab9b8b7b6b4b5b3b2b1b0afadaeabacaaa9a8a7a5a6a4a3a2a1a0,
    unpack 8 32 0xdedfdddcdbdad9d7d8d6d5d4d3d1d0d2cfcecdcccbcac9c8c7c5c6c3c4c2c1bf,
    unpack 8 32 0xfffefdfcfbf9faf8f7f6f5f4f3f2f0f1efeeedece9ebeae8e7e6e5e4e3e2e1e0,
    unpack 9 32 0x8fc7a3b1c8dc6a31168cc5e2b1489c4a231087c3a1b0c85c2a130883c1a0b048140e0101,
    unpack 9 32 0x9fcfa7b3c9dcea71399bcda6b3499cca632f984ba5b2c95caa532893c9a4b249148e4121,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a9d4aa34da7d429d4ca5d2a9348a3d1a8b44a150e8340,
    unpack 9 32 0xbfdfafb7cbddeaf378bbddae975b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3398cbe5b2b94c9e4b2390c7e3b198dc5e2b1388c3e1b0b84c1e070580,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b0d7ebb5babd66ab51a9d3e9747a6d268b43a0,
    unpack 9 32 0xeff7bbbdcedf6bb3d8ebf5babd4e9f4ba3d0e7f3b9bcce5f2b91c9e3f1b8bc4e1f0b83c0,
    List.range' 480 32,
    unpack 10 32 0x87e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8220981e068160480e0280600,
    List.range' 544 32,
    unpack 10 32 0x97e5e9765c96e5a9665895e569565494e529465093e4e9364c92e4a9264891e46916439124290640,
    List.range' 608 32,
    List.range' 640 32,
    List.range' 672 32,
    List.range' 704 32,
    unpack 10 32 0xbfefebf6fcbeefabe6f8bdef6bd6f4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee5b9ae4b8ee2b86e0,
    List.range' 768 32,
    unpack 10 32 0xcff3ecf73ccef3ace738cdf36cd734ccf32cc730cbf2ecb72ccaf2aca727ca326c9724c8f22c8720,
    unpack 10 32 0xd8760d7f5ed775cd6f5ad6758d5f56d5754d4f52d4750d3f4ed374cd2f4ad1f46d1744d0f42d0740,
    List.range' 866 32,
    List.range' 898 32,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row27 : List (List ℕ) :=
  [unpack 10 32 0x6c1e0701707418068120641f0540801c1003c1104c0e034090280201814030030141602c040079e,
    unpack 6 32 0xfbff3bf7ae77e35d33cacdb18aebf0b6baa3a66927961828,
    unpack 7 32 0xc17aedab96ec59af5a9d5a9469509d3e54d932e44c8f1a2c38506240,
    unpack 7 32 0xfffbefbf9ebc77ebe7b74e7cb8efe1bb6ecd7ab4e8cf9b2e3c5930df,
    unpack 8 32 0x9f9e9d9c9b9a989799939695949291908f8e8d8a8c8b89878886858483828180,
    unpack 8 32 0xbebfbcbdbbbab9b8b6b7b5b4b3b2b1b0afaeadabaaaca9a8a7a6a5a4a3a2a1a0,
    unpack 8 32 0xdfdedddcdbdad9d8d7d6d5d4d3d2d0d1cfcecdcccbcac9c8c7c5c6c4c3c2c1c0,
    unpack 8 32 0xfffefdfcfbfaf9f8f7f6f5f4eff0f3f2f1eeedecebe9eae8e7e4e6e5e3e2e1e0,
    unpack 9 32 0x8fc7a3b1c8dc6a31198bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a0300,
    unpack 9 32 0x9fcfa7b3c9dcea71399b4de69339acca633097cb65d2c95caa532893c9a4b2491c8a4320,
    unpack 9 32 0xafd7abb5cadd6ab358aa55aaf55a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a8340,
    unpack 9 32 0xbfdfafb7cbddeaf376bc5deeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3398cbe5b2b94c9e4b2390c7e3b1b8cc5e2b1388c3e1b0b84c1e070580,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab53a8d3e9b4ba3d268b43a0,
    unpack 9 32 0xeff7bb9ddedf6bb3d8ebf5babd4e9f4b9fcee8f439bcce5f2b93c8e3f1b8bc4e1f0b83c0,
    unpack 9 32 0xffffbfbfcfdfebf3f8fbfdbebf4f9fcbe3f0f7fbbdbecf5fabd3e7f479bcbe4f1f87c5e0,
    unpack 10 32 0x87e1e8761c86e1a8661885e168561484e128420e8460f8360c82e0a8260881e068160480e0280201,
    unpack 10 32 0x8fe3e8f63c8ee3a8e6388de368d6348ce328c6308be2e8b62c8ae2a8a62889e268962488e2288221,
    unpack 10 32 0x97e5e9765c96a5b9665895e569565494e529465093e4e9364c92e4a9264891e46916439124290640,
    List.range' 608 32,
    unpack 10 32 0xa7e9ea769ca6e9aa6698a5e96a5694a4a93a4690a3e8ea368ca2e8aa2688a1a87a1684a0e82a0680,
    unpack 10 32 0xafebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeaeab6abab2aaaa6a8a9ea6a96a4a8ea2a86a0,
    unpack 10 32 0xb7edeb76dcb6edab66d8b5ed6b56d4b4ed2b46d0b3eceb36ccb2acbb26c8b1ec6b16c4b0ec2b06c0,
    unpack 10 32 0xbfefebf6fcbeefabe6f8bdef6bd6f4bcef1bcaf0bbeeebb6ecbaeeaba6e8b9ee6b96e4b8ee2b82e1,
    List.range' 768 32,
    unpack 10 32 0xcff3ecf73ccef3ace738cdf36cd734ccf32cc730cbf2ecb72ccaf2aca728c9f26c9325c8f22c8720,
    List.range' 832 32,
    List.range' 864 32,
    unpack 10 32 0xe87a0e7f9ce6f9ae6798e5f96e5794e4f92e4790e3f8ee378ce2f8ae2788e1f86e1784e0f82e0780,
    List.range' 930 32,
    List.range' 962 32,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row28 : List (List ℕ) :=
  [unpack 10 32 0x701b0641a03c11080150501604c0e030180240a0480b05c0501c100340600c24004040081f023c8,
    unpack 7 32 0x7f21f3c76e9cb86ccdab26ebd72c62c15aa52d16a644951a75084e9e,
    unpack 7 32 0xbd7ee5bbb6acd7b15aad4a54e7d19d426cb99265458f0624686f6042,
    unpack 8 32 0x7e817c7d7b7a797877767574737172706f6e6d6c6b6a69686766646563626160,
    unpack 8 32 0x9ea09d9b9a989c9996979593949291908f8d8e8c8b8a8988878685848382807f,
    unpack 8 32 0xc1bfc0bcbbbab9b8b7b6b5b4b3b2b1b0afaeadacaba9aaa8a7a6a5a4a3a29fa1,
    unpack 8 32 0xdfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcccbcac9c8c7c6c5c4c3c2bebd,
    unpack 8 32 0xfffefdfcfbfaf9f8f7f6f5f4f2f1f0f3efeeedecebeae9e7e8e6e5e4e3e2e1e0,
    unpack 9 32 0x8fc7a3b1c8cc6a37188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b048140e0300,
    unpack 9 32 0x9fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c9a4b249148e4320,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a351e8543a0d168940,
    unpack 9 32 0xc05fafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3398cbe5b2b94c9e4b238fc863b1b8cc5e2b1388c3e1b0985c1e0b037f,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab53a8d3e9b4ba4d1e8745a0,
    unpack 9 32 0xeff7bbbdcedf6bb3d8ebf5babd4e9f4ba3d0e7f379dcce5f2b93c8e3f1b8bc4e1f0b83c0,
    unpack 9 32 0xffffbf9fdfdfebf3f8fb7dfebf4f9fc7e5f0f7fbbdbecf5fabd3e8f3f93c7e6f2f8bc3e0,
    unpack 10 32 0x87e1e8761c86e1a8661885e1585a1484e128461083e0e8360c82e0a8260881e068160480e0280600,
    unpack 10 32 0x8fe3e8f63c8ee3a8e6388de358da348ce328c6308be2e8b62c8ae2a8a62889e2588e268922288620,
    unpack 10 32 0x97e5e9765c96e5a9625995e569565494e529465093e4e9364c92e4a9264891e469164490e4290640,
    unpack 10 32 0x9fe7e9f67c9ee7a9e6789de769d6749ce729c66f9c26e9b66c9ae6a9a66899e669966498e6298660,
    unpack 10 32 0xa7e9ea769ba729aa6698a5e96a5694a4e92a4690a3e8ea368ca2e8aa2688a1e86a1684a0e82a0680,
    unpack 10 32 0xafebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a7aa2a6a96a4a8ea2a86a0,
    unpack 10 32 0xb82deb76dcb6edab66d8b5ed6b56d4b4ed2b46d0b3eceb36ccb2ecab26c8b1ec6b16c4b0ec2b02c1,
    unpack 10 32 0xbfefebf6fcbeefabe6f8bdef5bdaf4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee6b96e4b8ee2b86df,
    unpack 10 32 0xc7f1ec771cc6f1ac6718c5f16c5714c4f12c4710c3f0ec370cc2f0ac2708c1b07c1704c0f02c0700,
    unpack 10 32 0xcff3ecf73ccef39ceb38cdf36cd734ccf32cc730cbf2ecb72ccaf2aca728c9f26c9724c8f22c8720,
    List.range' 832 32,
    List.range' 864 32,
    List.range' 896 32,
    unpack 10 32 0xeffbeef7bceefbaee7b8edfb6ed7b4ecfb1ecbb0ebfaeeb7aceafaaea7a8e9fa6e97a4e8fa2e87a0,
    unpack 10 32 0xf87e0f7fdef77dcf6fdaf67d8f5fd6f57d4f4fd2f47d0f3fcef37ccf2fcaf27c6f17c4f0fc2f07c0,
    List.range' 994 32,
    List.range' 1026 32,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row29 : List (List ℕ) :=
  [unpack 11 32 0x420700d8250340440c81802e03c0681402601c0900e01605402006010028080160040240280103c00c06415,
    unpack 7 32 0x7901d3f70edf366ed5cb466c98af60b16a852ad5245c811a64e88e9f,
    unpack 7 32 0xbd76e5bb566fd6b15ead3a94a8cf9d3284d932a5c78d16241850dec8,
    unpack 8 32 0x807e7d7c7b7a7978777675747372716f706d6e6b6a696c666465686362606761,
    unpack 8 32 0x9f9e9d9c9b9a9998979695949392918f908e8d8c8b8a8988878583868482817f,
    unpack 8 32 0xbfbebdbcbbbab9b7b8b6b5b4b3b1b2b0afadacabaeaaa9a8a6a5a3a7a4a2a1a0,
    unpack 8 32 0xe0dedddcdbdad9d7d8d6d5d4d3d2d0d1cecfcdcbcccac9c7c6c8c5c4c3c2c1c0,
    unpack 8 32 0xfffdfefcfbfaf9f8f6f7f5f4f3f2f1eff0eeedecebeae9e8e7e5e6e4e3e2e1df,
    unpack 9 32 0x8fc7a391d8dc6a33188bc5a2b1489c4a231087c3a150d8642e130883c1a090382c0a0300,
    unpack 9 32 0x9fcfa7b3c9dcea73389bcda6b3499cca633097cb6572e964aa532893c9a4b239248a4320,
    unpack 9 32 0xafd76b95baf56ab358abd5aab54a9d4aa151a7d3a9b4ca5d269548a3d1a8945a1d0a8340,
    unpack 9 32 0xbfdfaf97dbddeaf378bbddaeb73ba5cae370b7dbadb6cb5daad368b359ec965b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3398cbe5b2b94c9e4b238fc863b1b8cc5e2b1388c361f0b84c1e0b0380,
    unpack 9 32 0xdfefb7bbcddeeb71b9dbedb6bb4d9ecb63b0d7ebb5bacd5eab53a8d3e9b4ba4d1e8b43a0,
    unpack 9 32 0xeff7bbbdcedf6bb3d8ebf5babd4e9f4ba3d0e7f3b99cde5f2b93c8e3f178dc4e1f0b83c0,
    unpack 9 32 0xffffbfbfcfdfebf3f8fbfdbebf4f9fcbe3eef7fc3dbecf5fabd3e8f3f9bcbe4f1f8bc3e0,
    unpack 10 32 0x87e1e8761c86e1a8661885e168561484e1184a1083a0f8360b8260c82a0881e068160480e0280600,
    unpack 10 32 0x8fe3e8f63c8ee3a8e6388de368d6348ce328c6308ba2f8b62c8ae2a8a62889e268962488e2288620,
    List.range' 576 32,
    unpack 10 32 0x9fe7e9f67c9ee7a9e6789de769d6749ce729c6709ba6f9b66c9ae6a9a66899e669966498e6298660,
    List.range' 640 32,
    unpack 10 32 0xafebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeaeab6acaaea9aaaa8a9ea6a96a4a8ea2a86a0,
    List.range' 704 32,
    List.range' 736 32,
    List.range' 768 32,
    List.range' 800 32,
    unpack 10 32 0xd7f5ed775cd6f5ad6758d5f56d5754d4f52d4750d3f4ed374bd334ad2748d1f46d1744d0f42d0740,
    List.range' 864 32,
    unpack 10 32 0xe7f9ee779ce6f9ae6798e5f96e5794e4f92e4790e3f8de3b8ce2f8ae2788e1f86e1784e0f82e0780,
    unpack 10 32 0xeffbeef7bceefbaee7b8edfb6ed7b4ecfb2ec7b0ebfadebbaceafaaea7a8e9fa6e97a4e8fa2e87a0,
    List.range' 960 32,
    List.range' 992 32,
    unpack 11 32 0x8430820fc1e83b0720dc1a8330620bc1682704a08c1081f03a06c0c81702a04c0880f01a02c0480700a00c00,
    List.range' 1058 32,
    List.range' 1090 32,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row30 : List (List ℕ) :=
  [unpack 11 32 0x420780e01b0300740801501a0300a00f0260480481700a038040030320280100402202c030070340040b454,
    unpack 7 32 0x78fa13a7ae1db96ed1b3360bdab254ad8ac509d2a64889729407d6a3,
    unpack 7 32 0xbf76e5eb76acd7ab62b54a54e8cea1367cb992a4c88f0e2458319fc0,
    unpack 7 32 0xfffbefcf7ebcf8efdbaf4e5cf8f0dfbb66dd7ab4e7d19b2e4c58f0e0,
    unpack 8 32 0x9f9e9d9c9b9a999897969495939291908f8d8b8c8e878a898688848583828180,
    unpack 8 32 0xbfbebdbcbab9b5b8b6bbb7b3b2b4afb1aeadb0acabaaa9a8a7a6a4a5a3a2a1a0,
    unpack 8 32 0xdcdedddbdfdad9d8d7d6d5d4d3d2d1d0cfcecbcdcccac9c8c6c7c5c4c3c2c1c0,
    unpack 8 32 0xfffefdfcfbfaf9f8f7f6f4f5f3f2f1f0efeeecedebeae9e8e6e7e5e4e3e2e1e0,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc5629138b44a231087c3a1b0c8542e130883c1a07058240a0300,
    unpack 9 32 0x9fcfa7b3c9dcea73389bcda6b3499cca633097cba5b2c95caa532893c964d2491c8a4320,
    unpack 9 32 0xafd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca552e9348a3d168d44a1d0a8340,
    unpack 9 32 0xbfdfafb7cbdde6f578bbddaeb74b95c6e173b7dbadb6cb5daad368b3d9acb64b1d8ac360,
    unpack 9 32 0xcfe7b3b9bce66b3398cbe5b2b94c9e472590c7e3b1b8cc5e2b1189c3e1b0b84c1e0b0380,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab53a8d3e974da4d1e8b43a0,
    unpack 9 32 0xeff7bbbdced76fb3d8ebf5babd4e9f4ba3d0e6f3f9dcce5f2b93c8e3f1b8bc4e1f0b83c0,
    List.range' 480 32,
    unpack 10 32 0x87e1e8761c86e1a8661885e168561484e128461083e0e8360b8320a8260881e06816038120280600,
    unpack 10 32 0x8fe3e8f23d8ee3a8e6378e2368d6348ce328c6308be2e8b62a8a62c8ae2889e268962488e2288620,
    unpack 10 32 0x97e5e9765b9725a9665895e569565494e529465093e4e9364c92e4a9264891e469164490a4390640,
    unpack 10 32 0x9fe7e9f67b9f27a9e6789de769d6749ce729c6709be6e9b66b9a66c9aa6899e669966498e6298660,
    unpack 10 32 0xa7a9fa769ca6e9aa6698a5e96a5694a4e92a4690a3e8ea368ca2e8aa2688a1e86a1684a0e82a0680,
    unpack 10 32 0xafebeaf6bcaeebaae6b8adeb5adab4aceb2ac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0,
    List.range' 704 32,
    unpack 10 32 0xbfefebf6fcbeefabe6f8bdef6bd6f4bcef2bc6f0bbeedbbaecbaeeaba6e8b9ee6b96e4b8ee1b8ae0,
    unpack 10 32 0xc7f1ec771cc6f1ac6718c5f16c5714c4f12c4710c3f0ec370cc2f0ac2708c1b07c1704c0f02c0700,
    unpack 10 32 0xcff3ecf73bcf33ace738cdf36cd734ccf32cc730cbf2ecb72ccaf2aca728c9f25c9b24c8f22c8720,
    unpack 10 32 0xd7f5ed775cd6f5ad6758d5f56d5754d4f52d4750d3f4ed334dd2f4ad2748d1f46d1744d0f42d0740,
    unpack 10 32 0xe037edf77cdef7ade778ddf76dd774dcf72dc770dbf6edb76cdaf6ada768d9f66d9764d8f62d8760,
    unpack 10 32 0xe7f9ee779ce6f9ae6798e5f96e5794e4f92e4790e3f8ee378ce2f8ae2788e1f86e1784e0f82e077f,
    List.range' 928 32,
    List.range' 960 32,
    unpack 10 32 0xffffeff7fcfeffafe7f7fe3f6fd7f4fcff2fc7f0fbfeefb7ecfafeafa7e8f9fe6f97e4f8fe2f87e0,
    unpack 11 32 0x83f07a0ec1c83706a0cc1882f05a0ac1482704a08c1081f03a0640d81702a04c0880f01a02c0480700a00c00,
    List.range' 1056 32,
    unpack 11 32 0x8c31822fc5e8bb1722dc5a8b31622bc568ab14a28c5089f13a26c4c89712a24c4888f11a22c4488710a20c40,
    List.range' 1122 32,
    List.range' 1154 32,
    List.range' 1186 14]

def row31 : List (List ℕ) :=
  [unpack 11 32 0x260940c81803406c0f8120180540b00601e044050090380400a00801a010028170060040700b04200803caf,
    unpack 6 32 0xffef7ce3be77d76cf2d3ac6eb6cbeba70aa79a38a4a2075e,
    unpack 7 32 0xbd6f05abb66e54b15ead3a15a64e974a8cd9f263ca8d222c3890a0c0,
    unpack 8 32 0x817e7d7c7b7a78797775747672736f71706e6d6c6b6a6966686765636462615f,
    unpack 8 32 0x9d9f9e9c9b999a9897949695939291908f8e8d8c8a89878b888685848283807f,
    unpack 8 32 0xbfbebdbcbabbb9b8b7b6b5b4b3b2b1b0afaeadacaba9aaa8a6a7a5a4a3a2a1a0,
    unpack 8 32 0xdfdedddcdbd9dad8d7d6d5d4d3d2d1d0cfcecccbcdcac9c6c8c7c5c4c3c2c1c0,
    unpack 9 32 0x803f9fafc7dbe9f2f77c3d9eaf479bc9e0f1773b5deec75ba9d2e872b9dcce471b89c2e0,
    unpack 9 32 0x8fc7a3b1c8dc6a33188bc5a2b1489c4a211187c3a1b0c85c2a13078441a0b0481c0604ff,
    unpack 9 32 0x9fcfa7b3c9dcea73389b4de69329acce633097cba5b2c95caa532893c964d2491c8a4320,
    unpack 9 32 0xafd7abb5cadd66b558abd5aab54a9d4aa350a7d3a9b4ca552e9348a3d1a8b43a250a8340,
    unpack 9 32 0xbfdfafb7cbddeaf179bbddaeb74b9dcae370b7dbadb6cb5daad368b3d92cd65b1d8ac360,
    unpack 9 32 0xcfe7b3b9ccde6b3398cbe5b2b93ca647258fc76431b8cc5e2b1388c3e1b0b84c1e0b0380,
    unpack 9 32 0xdfefb7bbcddeeb73b8dbedb6bb4d9ecb63b0d7ebb5bacd5eab53a8d3e974da4d1e8b43a0,
    unpack 9 32 0xeff7bb9ddedf6bb3d8ebf5babd4e9f47a5d0e7f3b9bcce5f2b93c8e3f1b8bc4e1f0b83c0,
    List.range' 480 32,
    unpack 10 32 0x87e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881e068160480e0280201,
    unpack 10 32 0x8fe3e8f63c8ee3a8e6388da378d6348ce328c6308be2e8b62c8ae298aa2889e268962488e2288620,
    unpack 10 32 0x97a5f9765b9725a96256966579565494e529425193e4e9364c92e4a9264891e469164490e4290640,
    unpack 10 32 0x9fe7e9f67b9f27a9e6789de769d6749ce729c6709be6e9b66c9ae6a9a66899e669966498e6298660,
    List.range' 640 32,
    unpack 10 32 0xafebeaf6bbaf2baae6b8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0,
    List.range' 704 32,
    unpack 10 32 0xbfefebf6fcbeefabe6f8bdaf7bd6f4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee6b96e4b8ee2b86e0,
    List.range' 768 32,
    List.range' 800 32,
    List.range' 832 32,
    List.range' 864 32,
    unpack 10 32 0xe7f9ee779ce6f9ae6399e5f96e5794e4f92e4790e3f8ee378ce2f8ae2788e1f86e1784e0f82e0780,
    List.range' 928 32,
    unpack 10 32 0xf7fdef77dcf6bdbf67d8f5fd6f57d4f4fd2f47d0f3fcef37ccf2fcaf27c8f1fc6f17c4f0fc2f07c0,
    unpack 10 32 0xffffeff7fcfebfbfe7f8fdff6fd7f4fcff2fc7f0fbfeefb7ecfafeafa7e8f9fe6f97e4f8fe2f87e0,
    List.range' 1024 32,
    List.range' 1056 32,
    List.range' 1088 32,
    unpack 11 32 0x8ff1fa3ec7c8f71ea3cc788ef1da3ac748e71ca38c708df1ba36c6c8d71aa34c688cf19a32c648c718a30461,
    List.range' 1152 32,
    List.range' 1184 14]

def table := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31]
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem verified : audit 719400 0 0 table=true := by decide +kernel

end BarryNumerical

theorem OMA.solution : OMA.R_oeis_a399908_R1.H2 := by
  intro a g
  have ok := BarryChunks.audit_sound 719400 _ 0 0 BarryNumerical.verified
  have all := BarryCert.verify_sound g 719400 _ 0 0 (by simp [BarryCert.prior]) ok
  have range (s : ℕ) (hs : s < 32) : BarryCert.localClaim a s :=
    all s (by omega) (by
      rw [List.length_map]
      change s < 32
      exact hs)
  exact ⟨⟨(range 1 (by decide)).1 rfl,(range 2 (by decide)).2.1 rfl⟩,
    fun r hr bound => (range r bound).2.2 hr⟩
