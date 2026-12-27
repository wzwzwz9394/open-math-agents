import OMAReductions.R_oeis_a399908_R1

/-!
# Explicit deviation bounds for greedy quasi-barrycades

With both indices starting at zero, the kth entry in row r is at most
k+4^(r+1). A second bound adds r(floor(sqrt(2k))+2r+2)+1 to k, uniformly
in both indices. The first entry for r at least two is at most 2r(r-1)+1.
The sum of the absolute deviations from 1,2,...,k is at most
2(4^(r+1)-1)k. The proof constructs the unique family as well.

The maximum-element bound for sums of distinct labels and the precursor
asymptotic estimates for individual rows occur in the A399907 contribution:
https://github.com/lefttosolve2/open-math-agents/pull/164370
-/

namespace BarryBound
open Finset OMA.S_oeis_a399908

def tri : ℕ → ℕ
  | 0 => 0
  | k+1 => tri k + (k+1)

theorem tri_mono : StrictMono tri := strictMono_nat_of_lt_succ (fun k => by
  rw [tri]; omega)

theorem twice_tri (k : ℕ) : 2 * tri k = k*(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tri]; nlinarith

theorem tri_add (a b : ℕ) : tri (a+b) = tri a + tri b + a*b := by
  nlinarith [twice_tri (a+b),twice_tri a,twice_tri b]

theorem floor_index (S : ℕ) : ∃ L : ℕ, tri L ≤ S ∧ S < tri (L+1) := by
  induction S with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ S ih =>
    obtain ⟨L,a,b⟩ := ih
    by_cases h : S+1 < tri (L+1)
    · exact ⟨L,by omega,h⟩
    · exact ⟨L+1,by omega,by have := tri_mono (show L+1 < L+1+1 by omega); omega⟩

/-- Lower bound for the sum of distinct positive entries. The maximum-element
induction is also used by @jh005479-sudo for A399907, pull request 164370. -/
theorem sum_floor (s : Finset ℕ) (pos : ∀ x ∈ s, 0 < x) :
    tri s.card ≤ ∑ x ∈ s, x := by
  induction s using Finset.induction_on_max with
  | empty => simp [tri]
  | insert a s top ih =>
    have fresh : a ∉ s := fun ha => (top a ha).false
    have old : ∀ x ∈ s, 0 < x := fun x hx => pos x (mem_insert_of_mem hx)
    have upper : s.card ≤ a-1 := by
      have sub : s ⊆ Ico 1 a := fun x hx => mem_Ico.mpr ⟨old x hx,top x hx⟩
      simpa only [Nat.card_Ico] using card_le_card sub
    have positive := pos a (mem_insert_self a s)
    rw [card_insert_of_notMem fresh,sum_insert fresh,tri]
    have := ih old
    omega

theorem sum_band (f : ℕ → ℕ) (k d : ℕ) (pos : ∀ i < k, 0 < f i)
    (inj : Set.InjOn f (range k)) (ub : ∀ i < k, f i ≤ i+d) :
    tri k ≤ ∑ i ∈ range k, f i ∧ (∑ i ∈ range k, f i) ≤ tri (k+d) := by
  have hf := sum_floor ((range k).image f) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact pos i (mem_range.mp hi))
  rw [card_image_of_injOn inj,card_range,sum_image inj] at hf
  have ramp (n : ℕ) : (∑ i ∈ range n, (i+d)) ≤ tri (n+d) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,Nat.succ_add,tri]; omega
  exact ⟨hf,(sum_le_sum (fun i hi => ub i (mem_range.mp hi))).trans (ramp k)⟩

theorem constants (r : ℕ) :
    (∑ s ∈ range r, (4^(s+1)+2^(r+2))) < 4^(r+1) ∧
      4^(r+1) ≤ tri (2^(r+2)) := by
  have geom (n : ℕ) : 3*(∑ s ∈ range n, 4^(s+1))+4=4^(n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [sum_range_succ]
      have step : 4^(n+1+1) = 4^(n+1)*4 := pow_succ .. 
      nlinarith
  have lin (n : ℕ) : 2*n ≤ 2^n := by
    induction n with
    | zero => decide
    | succ n ih =>
      cases n with
      | zero => decide
      | succ k => rw [pow_succ]; omega
  have square : 4^(r+1) = 4*(2^r)^2 := by
    rw [pow_succ,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,Nat.mul_comm 2 r]
    ring
  have width : 2^(r+2) = 4*2^r := by rw [pow_add]; ring
  have prod := Nat.mul_le_mul_right (2^r) (lin r)
  have geo := geom r
  have pos : 0 < 2^r := by positivity
  constructor
  · rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,width,square]
    rw [square] at geo
    nlinarith
  · have t := twice_tri (2^(r+2))
    rw [width] at t ⊢
    rw [square]
    nlinarith

/-- A finite candidate interval always leaves an unused admissible increment. -/
theorem find_move (r k S : ℕ) (used : Finset ℕ) (length : used.card ≤ k)
    (P : ℕ → ℕ → ℕ)
    (previous : ∀ s < r, ∀ j, tri j ≤ P s j ∧ P s j ≤ tri (j+4^(s+1)))
    (current : tri k ≤ S) :
    ∃ m : ℕ, 0 < m ∧ m ≤ k+4^(r+1) ∧ m ∉ used ∧
      ∀ s < r, ∀ j : ℕ, S+m ≠ P s j := by
  classical
  let B : ℕ := 4^(r+1)
  let h : ℕ := 2^(r+2)
  obtain ⟨L,lo,hi⟩ := floor_index S
  have kl : k ≤ L := by
    by_contra! gt
    have := tri_mono.monotone (show L+1 ≤ k by omega)
    omega
  have hp : 1 ≤ h := by change 0 < 2^(r+2); positivity
  have sb : S + k + B < tri (L+h+1) := by
    have u := tri_add (L+1) h
    have eq : L+1+h=L+h+1 := by omega
    rw [eq] at u
    have p := Nat.mul_le_mul_left (L+1) hp
    have b : B ≤ tri h := (constants r).2
    omega
  let indices (s : ℕ) := Ico (L+1-4^(s+1)) (L+h+1)
  let bad := (range r).biUnion fun s => (indices s).image (fun j => P s j - S)
  have bound : bad.card < B := by
    apply lt_of_le_of_lt (card_biUnion_le ..)
    apply lt_of_le_of_lt (sum_le_sum (g := fun s : ℕ => 4^(s+1)+h) (fun s _ => ?_)) (constants r).1
    apply card_image_le.trans
    change (Ico (L+1-4^(s+1)) (L+h+1)).card ≤ 4^(s+1)+h
    rw [Nat.card_Ico]
    have width (a w c : ℕ) : (a+w+1)-(a+1-c) ≤ c+w := by omega
    exact width L h _
  have ns : ¬ Icc 1 (k+B) ⊆ used ∪ bad := by
    intro sub
    have t := (card_le_card sub).trans (card_union_le used bad)
    rw [Nat.card_Icc] at t
    omega
  obtain ⟨m,hm,free⟩ := Finset.not_subset.mp ns
  obtain ⟨mp,mu⟩ := mem_Icc.mp hm
  refine ⟨m,mp,mu,fun old => free (mem_union_left _ old),?_⟩
  intro s hs j collision
  obtain ⟨a,b⟩ := previous s hs j
  have uj : j < L+h+1 := by
    apply tri_mono.lt_iff_lt.mp
    omega
  have lj : L < j+4^(s+1) := by
    apply tri_mono.lt_iff_lt.mp
    omega
  apply free (mem_union_right _ (mem_biUnion.mpr ⟨s,mem_range.mpr hs,mem_image.mpr ⟨j,mem_Ico.mpr ⟨by omega,uj⟩,by omega⟩⟩))

end BarryBound

namespace BarryBuild
open Finset OMA.S_oeis_a399908 BarryBound

def candidates (r : ℕ) (old : ℕ → ℕ → ℕ) (l : List ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ l ∧ ∀ s < r, ∀ j, l.sum+m ≠ partialSum old s j}

noncomputable def pre (r : ℕ) (old : ℕ → ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => let l := pre r old k; sInf (candidates r old l)::l

noncomputable def extend (r : ℕ) (old : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  sInf (candidates r old (pre r old k))

theorem pre_step (r : ℕ) (old : ℕ → ℕ → ℕ) (k : ℕ) :
    pre r old (k+1) = extend r old k :: pre r old k := rfl

theorem pre_size (r : ℕ) (old : ℕ → ℕ → ℕ) (k : ℕ) : (pre r old k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pre_step,List.length_cons,ih]

theorem pre_mem (r : ℕ) (old : ℕ → ℕ → ℕ) (k v : ℕ) :
    v ∈ pre r old k ↔ ∃ i < k, extend r old i = v := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    rw [pre_step,List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,h,e⟩)
      · exact ⟨k,by omega,e.symm⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      rcases lt_or_eq_of_le (show i ≤ k by omega) with h|rfl
      · exact Or.inr ⟨i,h,e⟩
      · exact Or.inl e.symm

theorem pre_sum (r : ℕ) (old : ℕ → ℕ → ℕ) (k : ℕ) :
    (pre r old k).sum = ∑ i ∈ range k, extend r old i := by
  induction k with
  | zero => simp [pre]
  | succ k ih => rw [pre_step,List.sum_cons,sum_range_succ,ih,Nat.add_comm]

theorem next_spec (r : ℕ) (old : ℕ → ℕ → ℕ)
    (bands : ∀ s < r, ∀ j, tri j ≤ partialSum old s j ∧ partialSum old s j ≤ tri (j+4^(s+1)))
    (k : ℕ) :
    IsLeast (candidates r old (pre r old k)) (extend r old k) ∧ extend r old k ≤ k+4^(r+1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have exclusive {i j : ℕ} (hi : i < j) (hj : j < k) :
        extend r old i ≠ extend r old j := by
      intro eq
      have h := (ih j hj).1.1.2.1
      exact h ((pre_mem r old j _).mpr ⟨i,hi,eq⟩)
    have inj : Set.InjOn (extend r old) (range k) := by
      intro i hi j hj e
      rcases lt_trichotomy i j with a|a|a
      · exact (exclusive a (mem_range.mp hj) e).elim
      · exact a
      · exact (exclusive a (mem_range.mp hi) e.symm).elim
    have c := sum_band (extend r old) k (4^(r+1)) (fun i hi => (ih i hi).1.1.1)
      inj (fun i hi => (ih i hi).2)
    rw [←pre_sum] at c
    obtain ⟨m,mp,mu,un,clean⟩ := find_move r k (pre r old k).sum (pre r old k).toFinset
      ((List.toFinset_card_le _).trans_eq (pre_size ..)) (partialSum old) bands c.1
    have eligible : m ∈ candidates r old (pre r old k) :=
      ⟨mp,fun z => un (List.mem_toFinset.mpr z),clean⟩
    have E : (candidates r old (pre r old k)).Nonempty := ⟨m,eligible⟩
    exact ⟨⟨Nat.sInf_mem E,fun _ h => Nat.sInf_le h⟩,(Nat.sInf_le eligible).trans mu⟩

noncomputable def table : ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ _ => 0
  | r+1 => Function.update (table r) r (extend r (table r))

noncomputable def rows (r : ℕ) : ℕ → ℕ := extend r (table r)

theorem table_agrees {r s : ℕ} (hs : s < r) : table r s = rows s := by
  induction r with
  | zero => omega
  | succ r ih =>
    change Function.update (table r) r (rows r) s = rows s
    rcases lt_or_eq_of_le (show s≤r by omega) with lt|rfl
    · rw [Function.update_of_ne (by omega : s ≠ r)]
      exact ih lt
    · exact Function.update_self .. 

theorem table_sum {r s : ℕ} (hs : s < r) (j : ℕ) :
    partialSum (table r) s j = partialSum rows s j := by
  simp only [partialSum,table_agrees hs]

theorem built_spec (r k : ℕ) :
    IsLeast (candidates r (table r) (pre r (table r) k)) (rows r k) ∧ rows r k ≤ k+4^(r+1) := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    apply next_spec
    intro s hs j
    rw [table_sum hs]
    have avoid {a b : ℕ} (lt : a<b) : rows s a ≠ rows s b := by
      intro e
      exact (ih s hs b).1.1.2.1 ((pre_mem s (table s) b _).mpr ⟨a,lt,e⟩)
    have Inj : Function.Injective (rows s) := by
      intro a b e
      rcases lt_trichotomy a b with less|same|greater
      · exact (avoid less e).elim
      · exact same
      · exact (avoid greater e.symm).elim
    exact sum_band (rows s) j (4^(s+1)) (fun i _ => (ih s hs i).1.1.1) Inj.injOn
      (fun i _ => (ih s hs i).2)

theorem built_greedy : greedy rows := by
  intro r k
  have e := (built_spec r k).1
  have same : ∀ m, m ∈ candidates r (table r) (pre r (table r) k) ↔ allowed rows r k m := by
    intro m
    change (0 < m ∧ m ∉ pre r (table r) k ∧ _) ↔ _
    rw [pre_mem,pre_sum]
    constructor
    · rintro ⟨pos,fresh,c⟩
      refine ⟨pos,fun i hi eq => fresh ⟨i,hi,eq⟩,?_⟩
      intro s hs j _ e'
      exact c s hs j (by rwa [table_sum hs])
    · rintro ⟨pos,fresh,c⟩
      refine ⟨pos,?_,?_⟩
      · rintro ⟨i,hi,e'⟩
        exact fresh i hi e'
      · intro s hs j e'
        rw [table_sum hs] at e'
        cases j with
        | zero => simp [partialSum] at e'; omega
        | succ j => exact c s hs (j+1) (by omega) e'
  exact ⟨(same _).mp e.1,fun v h => e.2 ((same v).mpr h)⟩

theorem greedy_unique {X Y : ℕ → ℕ → ℕ} (gx : greedy X) (gy : greedy Y) : X=Y := by
  funext r
  induction r using Nat.strong_induction_on with
  | h r earlier =>
    funext k
    induction k using Nat.strong_induction_on with
    | h k before =>
      have total : partialSum X r k = partialSum Y r k :=
        sum_congr rfl (fun j hj => before j (mem_range.mp hj))
      have same (m : ℕ) : allowed X r k m ↔ allowed Y r k m := by
        unfold allowed
        rw [total]
        simp only [show (∀ j<k, X r j≠m) ↔ (∀ j<k, Y r j≠m) by
          constructor <;> intro z j hj <;> simpa only [before j hj] using z j hj]
        constructor <;> rintro ⟨a,b,c⟩ <;> refine ⟨a,b,?_⟩ <;> intro s hs j hj
        · simpa only [partialSum,earlier s hs] using c s hs j hj
        · simpa only [partialSum,earlier s hs] using c s hs j hj
      exact le_antisymm ((gx r k).2 ((same _).mpr (gy r k).1)) ((gy r k).2 ((same _).mp (gx r k).1))

theorem all_rows_bounded {a : ℕ → ℕ → ℕ} (g : greedy a) (r k : ℕ) :
    a r k ≤ k+4^(r+1) := by
  rw [greedy_unique g built_greedy]
  exact (built_spec r k).2

end BarryBuild

namespace BarryGrowth
open Finset OMA.S_oeis_a399908 BarryBuild BarryBound

theorem injective_of_greedy {a : ℕ → ℕ → ℕ} (g : greedy a) (r : ℕ) : Function.Injective (a r) := by
  intro i j eq
  rcases lt_trichotomy i j with lt|same|gt
  · exact ((g r j).1.2.1 i lt eq).elim
  · exact same
  · exact ((g r i).1.2.1 j gt eq.symm).elim

theorem prefix_lower {a : ℕ → ℕ → ℕ} (g : greedy a) (r k : ℕ) : tri k ≤ partialSum a r k :=
  (sum_band _ k _ (fun i _ => (g r i).1.1) (injective_of_greedy g r).injOn
    (fun i _ => all_rows_bounded g r i)).1

theorem quadratic_first {a : ℕ → ℕ → ℕ} (g : greedy a) (r : ℕ) (hr : 2 ≤ r) :
    a r 0 ≤ r*(2*r-2)+1 := by
  classical
  let J := 2*r-2
  let M := r*J+1
  have gap : M < tri (J+1) := by
    have eq : J+2=2*r := by dsimp [J];omega
    have t := twice_tri (J+1)
    change r*J+1 < tri (J+1)
    nlinarith
  let forbidden := (range r).biUnion fun s => (Icc 1 J).image (partialSum a s)
  have count : forbidden.card ≤ r*J := by
    apply (card_biUnion_le ..).trans
    calc
      _ ≤ ∑ _s ∈ range r, J := sum_le_sum fun s _ => (card_image_le ..).trans (by rw [Nat.card_Icc];omega)
      _ = r*J := by simp
  have notall : ¬ Icc 1 M ⊆ forbidden := by
    intro h
    have le := (card_le_card h).trans count
    rw [Nat.card_Icc] at le
    dsimp [M] at le;omega
  obtain ⟨x,hx,notin⟩ := Finset.not_subset.mp notall
  obtain ⟨pos,small⟩ := mem_Icc.mp hx
  have eligible : allowed a r 0 x := by
    refine ⟨pos,by simp,?_⟩
    intro s hs j jp e
    simp only [partialSum,range_zero,sum_empty,Nat.zero_add] at e
    change x=partialSum a s j at e
    have bound := prefix_lower g s j
    have idx : j < J+1 := tri_mono.lt_iff_lt.mp (by omega)
    exact notin (mem_biUnion.mpr ⟨s,mem_range.mpr hs,mem_image.mpr ⟨j,mem_Icc.mpr ⟨jp,by omega⟩,e.symm⟩⟩)
  exact ((g r 0).2 eligible).trans small

theorem deviation {a : ℕ → ℕ → ℕ} (g : greedy a) (r k : ℕ) :
    partialSum a r k ≤ tri k+(4^(r+1)-1)*k ∧
    (∑ i ∈ range k, Nat.dist (a r i) (i+1)) ≤ 2*(4^(r+1)-1)*k := by
  let C := 4^(r+1)-1
  have cp : 0 < 4^(r+1) := by positivity
  have bounds (i : ℕ) := all_rows_bounded g r i
  have up (n : ℕ) : (∑ i ∈ range n, (a r i-(i+1))) ≤ C*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,Nat.mul_succ]
      have e := bounds n
      dsimp [C] at *;omega
  have relation (n : ℕ) :
      (∑ i ∈ range n, (a r i-(i+1)))+tri n =
      (∑ i ∈ range n, ((i+1)-a r i))+partialSum a r n := by
    induction n with
    | zero => simp [partialSum,tri]
    | succ n ih =>
      change _ = _ + (∑ i ∈ range (n+1),a r i)
      rw [sum_range_succ,sum_range_succ,sum_range_succ,tri]
      change _ = _ + (partialSum a r n+a r n)
      omega
  have abs (n : ℕ) : (∑ i ∈ range n, Nat.dist (a r i) (i+1)) =
      (∑ i ∈ range n,(a r i-(i+1))) + ∑ i ∈ range n,((i+1)-a r i) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    exact Nat.dist.eq_1 _ _
  have lo := prefix_lower g r k
  have e := relation k
  have h := up k
  change _ ≤ tri k+C*k ∧ _ ≤ 2*C*k
  rw [abs,show 2*C*k=2*(C*k) by ring]
  omega

end BarryGrowth

namespace BarryUniform
open Finset OMA.S_oeis_a399908 BarryBound BarryGrowth OMA.R_oeis_a399908_R1

theorem segment_floor {a : ℕ → ℕ → ℕ} (g : greedy a) (s j h : ℕ) :
    partialSum a s j+tri h ≤ partialSum a s (j+h) := by
  let f (i : ℕ) := a s (j+i)
  have inj : Function.Injective f := fun i b e => Nat.add_left_cancel (injective_of_greedy g s e)
  have sub := sum_floor ((range h).image f) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (g s (j+i)).1.1)
  rw [card_image_of_injective _ inj,card_range,sum_image inj.injOn] at sub
  unfold partialSum
  rw [sum_range_add]
  exact Nat.add_le_add_left sub _

/-- Any short interval accounts for at most h sums from each earlier row, since
the intervening h labels are distinct and have sum at least T_h. -/
theorem window_bound {a : ℕ → ℕ → ℕ} (g : greedy a) (r k h : ℕ)
    (fits : k+r*h+1 ≤ tri h) : a r k ≤ k+r*h+1 := by
  classical
  let S := partialSum a r k
  let M := k+r*h+1
  have existsAbove (s : ℕ) : ∃ j, S < partialSum a s j := by
    have lower (n : ℕ) : n ≤ partialSum a s n := by
      induction n with
      | zero => omega
      | succ n ih => rw [sum_step];have := (g s n).1.1;omega
    exact ⟨S+1,by have := lower (S+1);omega⟩
  let beginAt (s : ℕ) := Nat.find (existsAbove s)
  let window (s : ℕ) := Ico (beginAt s) (beginAt s+h)
  let bad := (range r).biUnion fun s => (window s).image (fun j => partialSum a s j-S)
  let used := (range k).image (a r)
  have badsize : bad.card ≤ r*h := by
    apply (card_biUnion_le ..).trans
    calc
      _ ≤ ∑ _s ∈ range r,h := sum_le_sum (fun s _ => (card_image_le ..).trans (by
        change (Ico (beginAt s) (beginAt s+h)).card ≤ h
        simp))
      _ = _ := by simp
  have usedsize : used.card ≤ k := (card_image_le ..).trans_eq (card_range k)
  have notcovered : ¬ Icc 1 M ⊆ used ∪ bad := by
    intro sub
    have le := (card_le_card sub).trans (card_union_le used bad)
    rw [Nat.card_Icc] at le
    dsimp [M] at le;omega
  obtain ⟨v,hv,clear⟩ := Finset.not_subset.mp notcovered
  obtain ⟨vp,lim⟩ := mem_Icc.mp hv
  have eligible : allowed a r k v := by
    refine ⟨vp,?_,?_⟩
    · intro i hi e;exact clear (mem_union_left _ (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩))
    · intro s hs j _ e
      change S+v=partialSum a s j at e
      have beginSpec : S < partialSum a s (beginAt s) := Nat.find_spec (existsAbove s)
      have floor : beginAt s ≤ j := Nat.find_min' (existsAbove s) (by omega)
      have ceiling : j < beginAt s+h := by
        by_contra! late
        have delta := segment_floor g s (beginAt s) h
        have order := (sum_increasing g s).monotone late
        change v ≤ k+r*h+1 at lim
        omega
      exact clear (mem_union_right _ (mem_biUnion.mpr ⟨s,mem_range.mpr hs,
        mem_image.mpr ⟨j,mem_Ico.mpr ⟨floor,ceiling⟩,by omega⟩⟩))
  exact ((g r k).2 eligible).trans lim

theorem joint_bound {a : ℕ → ℕ → ℕ} (g : greedy a) (r k : ℕ) :
    a r k ≤ k+r*((2*k).sqrt+2*r+2)+1 := by
  apply window_bound g
  have floor := Nat.lt_succ_sqrt' (2*k)
  have t := twice_tri ((2*k).sqrt+2*r+2)
  nlinarith [Nat.zero_le (r*(2*k).sqrt),Nat.zero_le (r*r)]

end BarryUniform

theorem OMA.solution : OMA.R_oeis_a399908_R1.H1 := by
  refine ⟨BarryBuild.rows,BarryBuild.built_greedy,?_,BarryGrowth.quadratic_first BarryBuild.built_greedy,?_⟩
  · intro r k
    have col := BarryBuild.all_rows_bounded BarryBuild.built_greedy r k
    have window := BarryUniform.joint_bound BarryBuild.built_greedy r k
    omega
  · intro r k
    have eq : BarryBound.tri k=(k+1).choose 2 := by
      have h := BarryBound.twice_tri k
      rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm (k+1) k,←h]
      omega
    rw [←eq]
    exact BarryGrowth.prefix_lower BarryBuild.built_greedy r k
