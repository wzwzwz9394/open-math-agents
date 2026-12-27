import OMAStatements.S_oeis_a246894

namespace OMA.Edges246894
open OMA.S_oeis_a246894 Finset PowerSeries

private abbrev Pos := Fin 6
private abbrev Mask := Finset Pos
private abbrev Word (n : ℕ) := Pos → Fin (n+1)
private abbrev Graph := Pos → Pos → Bool

private def Fits (g : Graph) (s : Mask) {n : ℕ} (x : Word n) : Prop :=
  (∀ i, i ∉ s → (x i).val=0) ∧
    ∀ i ∈ s, ∀ j ∈ s, g i j = true → (x i).val + (x j).val ≠ n

private instance (g : Graph) (s : Mask) {n : ℕ} (x : Word n) : Decidable (Fits g s x) := by
  unfold Fits; infer_instance

private abbrev Safe (g : Graph) (s : Mask) (n : ℕ) := {x : Word n // Fits g s x}
private def V (g : Graph) (s : Mask) (n : ℕ) : ℕ := (univ.filter (fun x : Word n => Fits g s x)).card
private theorem cardSafe (g : Graph) (s : Mask) (n : ℕ) : Fintype.card (Safe g s n) = V g s n :=
  Fintype.card_subtype _

private def fill {n : ℕ} (s t : Mask) (y : Word n) (o : Word 1) (i : Pos) : Fin (n+3) :=
  if i ∈ t then ⟨(y i).val+1,by have := (y i).isLt; omega⟩
  else if i ∈ s ∧ (o i).val=1 then ⟨n+2,by omega⟩ else 0

private theorem inside {n : ℕ} (s t : Mask) (y : Word n) (o : Word 1) (i : Pos) :
    i ∈ t ↔ 0 < (fill s t y o i).val ∧ (fill s t y o i).val < n+2 := by
  have hy := (y i).isLt
  by_cases ht : i ∈ t
  · simp [fill,ht]; omega
  · by_cases hx : i ∈ s ∧ (o i).val=1 <;> simp [fill,ht,hx]

private def populate (g : Graph) (s : Mask) (n : ℕ)
    (z : Σ t : ↥s.powerset, Safe g t.val n × Safe g (s\t.val) 1) : Safe g s (n+2) := by
  rcases z with ⟨⟨t,ht⟩,y,o⟩
  have ts := mem_powerset.mp ht
  refine ⟨fill s t y.val o.val,?_,?_⟩
  · intro i hi
    have hit : i ∉ t := fun h => hi (ts h)
    simp [fill,hi,hit]
  · intro i hi j hj gij
    have yi := (y.val i).isLt
    have yj := (y.val j).isLt
    by_cases it : i ∈ t <;> by_cases jt : j ∈ t
    · have hh := y.property.2 i it j jt gij
      simp [fill,it,jt]; omega
    · simp only [fill,if_pos it,if_neg jt,hj,true_and]
      split <;> simp
      omega
    · simp only [fill,if_neg it,if_pos jt,hi,true_and]
      split <;> simp
      omega
    · have oh := o.property.2 i (mem_sdiff.mpr ⟨hi,it⟩) j (mem_sdiff.mpr ⟨hj,jt⟩) gij
      have oi := (o.val i).isLt
      have oj := (o.val j).isLt
      simp only [fill,if_neg it,if_neg jt,hi,hj,true_and]
      split <;> split <;> simp_all <;> omega

private theorem populate_bij (g : Graph) (s : Mask) (n : ℕ) : Function.Bijective (populate g s n) := by
  constructor
  · rintro ⟨⟨t,ht⟩,y,o⟩ ⟨⟨u,hu⟩,z,p⟩ eqn
    have h (i : Pos) : fill s t y.val o.val i = fill s u z.val p.val i :=
      congrFun (congrArg Subtype.val eqn) i
    have tu : t=u := by ext i; rw [inside s t y.val o.val,inside s u z.val p.val,h]
    subst u
    have yz : y=z := by
      apply Subtype.ext; funext i; apply Fin.ext
      by_cases hi : i ∈ t
      · have hh := congrArg Fin.val (h i)
        simpa [fill,hi] using hh
      · exact (y.property.1 i hi).trans (z.property.1 i hi).symm
    subst z
    have op : o=p := by
      apply Subtype.ext; funext i; apply Fin.ext
      by_cases hi : i ∈ s\t
      · obtain ⟨hs,ht⟩ := mem_sdiff.mp hi
        have hh := congrArg Fin.val (h i)
        simp only [fill,if_neg ht,hs,true_and] at hh
        have b := (o.val i).isLt
        have c := (p.val i).isLt
        split at hh <;> split at hh <;> simp_all
        omega
      · exact (o.property.1 i hi).trans (p.property.1 i hi).symm
    subst p
    rfl
  · intro x
    let t := s.filter (fun i => 0 < (x.val i).val ∧ (x.val i).val < n+2)
    have ins (i : Pos) : i ∈ t ↔ i ∈ s ∧ 0 < (x.val i).val ∧ (x.val i).val < n+2 := by simp [t]
    have extreme (i : Pos) (hi : i ∈ s\t) : (x.val i).val=0 ∨ (x.val i).val=n+2 := by
      obtain ⟨hs,ht⟩ := mem_sdiff.mp hi
      have neg : ¬ (0 < (x.val i).val ∧ (x.val i).val < n+2) := fun h => ht ((ins i).mpr ⟨hs,h⟩)
      have b := (x.val i).isLt
      omega
    let y : Word n := fun i => if hi : i ∈ t then
      ⟨(x.val i).val-1,by have := (ins i).mp hi; omega⟩ else 0
    let o : Word 1 := fun i => if i ∈ s\t ∧ (x.val i).val = n+2 then 1 else 0
    have ys : Fits g t y := by
      constructor
      · intro i hi; simp [y,hi]
      · intro i hi j hj gij
        have a := (ins i).mp hi; have b := (ins j).mp hj
        have hh := x.property.2 i a.1 j b.1 gij
        simp [y,hi,hj]; omega
    have os : Fits g (s\t) o := by
      constructor
      · intro i hi
        have hn : ¬ (i ∈ s\t ∧ (x.val i).val=n+2) := fun h => hi h.1
        simp only [o,if_neg hn,Fin.val_zero]
      · intro i hi j hj gij
        have hh := x.property.2 i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 gij
        have a := extreme i hi; have b := extreme j hj
        simp only [o,hi,hj,true_and]
        split <;> split <;> simp_all
    refine ⟨⟨⟨t,mem_powerset.mpr (filter_subset _ _)⟩,⟨y,ys⟩,⟨o,os⟩⟩,Subtype.ext (funext (fun i => Fin.ext ?_))⟩
    change (fill s t y o i).val = (x.val i).val
    by_cases ht : i ∈ t
    · have hx := (ins i).mp ht
      simp [fill,ht,y]; omega
    · by_cases hs : i ∈ s
      · have hst : i ∈ s\t := mem_sdiff.mpr ⟨hs,ht⟩
        have hx := extreme i hst
        simp only [fill,if_neg ht,hs,true_and,o,hst]
        rcases hx with hx | hx <;> simp [hx]
      · simp [fill,hs,ht,x.property.1 i hs]

private theorem step (g : Graph) (s : Mask) (n : ℕ) :
    V g s (n+2) = ∑ t ∈ s.powerset, V g (s\t) 1 * V g t n := by
  rw [← cardSafe,← Fintype.card_congr (Equiv.ofBijective _ (populate_bij g s n)),Fintype.card_sigma]
  simp only [Fintype.card_prod,cardSafe]
  simp_rw [mul_comm (V g _ n)]
  exact (sum_subtype s.powerset (fun _ => Iff.rfl) (fun t : Mask => V g (s\t) 1 * V g t n)).symm

private abbrev Window := Fin 2
private abbrev Select := Fin 4
private def graph (r : Select) (i j : Pos) : Bool := decide (∃ b : Window,
  r.val.testBit b.val = true ∧ b.val ≤ i.val ∧ i.val < j.val ∧ j.val < b.val+5)

private def miss (b : Window) {n : ℕ} (x : Word n) : Prop := ∀ i j : Pos,
  b.val ≤ i.val → i.val < j.val → j.val < b.val+5 → (x i).val + (x j).val ≠ n

private instance (b : Window) {n : ℕ} (x : Word n) : Decidable (miss b x) := by
  unfold miss; infer_instance

private theorem miss_iff (r : Select) {n : ℕ} (x : Word n) :
    Fits (graph r) univ x ↔ ∀ b : Window, r.val.testBit b.val = true → miss b x := by
  simp only [Fits,graph,mem_univ,not_true_eq_false,false_implies,implies_true,true_and,
    true_implies,decide_eq_true_eq,miss]
  constructor
  · intro h b hb i j hbi hij hjb
    exact h i j ⟨b,hb,hbi,hij,hjb⟩
  · rintro h i j ⟨b,hb,hbi,hij,hjb⟩
    exact h b hb i j hbi hij hjb

private theorem good_iff {n : ℕ} (x : Word n) : good x = true ↔ ∀ b : Window, ¬ miss b x := by
  simp only [good,decide_eq_true_eq]
  constructor
  · intro h b hb
    obtain ⟨s,hs,t,ht,hst,pair⟩ := h b.val b.isLt
    have ei : b.val+s<6 := by omega
    have ej : b.val+t<6 := by omega
    have neq := hb ⟨b.val+s,ei⟩ ⟨b.val+t,ej⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    exact neq (by simpa [OMA.S_oeis_a246894.get,ei,ej] using pair)
  · intro h b hb
    have hm := h ⟨b,hb⟩
    simp only [miss] at hm
    push Not at hm
    obtain ⟨i,j,bi,ij,jb,eqn⟩ := hm
    change b ≤ i.val at bi
    change j.val < b+5 at jb
    refine ⟨i.val-b,by omega,j.val-b,by omega,by omega,?_⟩
    simpa [show b+(i.val-b) = i.val by omega,show b+(j.val-b)=j.val by omega,
      OMA.S_oeis_a246894.get,i.isLt,j.isLt] using eqn

private theorem point {n : ℕ} (x : Word n) : (if good x = true then 1 else 0 : ℤ) = (if Fits (graph 0) univ x then 1 else 0 : ℤ) - (if Fits (graph 1) univ x then 1 else 0 : ℤ) - (if Fits (graph 2) univ x then 1 else 0 : ℤ) + (if Fits (graph 3) univ x then 1 else 0 : ℤ) := by
  simp only [good_iff,miss_iff,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  by_cases h0 : miss 0 x <;> by_cases h1 : miss 1 x <;> norm_num [h0,h1,Nat.testBit] <;> decide

private theorem arrayCount (n : ℕ) : a n = (V (graph 0) univ n : ℤ) - (V (graph 1) univ n : ℤ) - (V (graph 2) univ n : ℤ) + (V (graph 3) univ n : ℤ) := by
  have eqn := sum_congr (s₁:= (univ : Finset (Word n))) rfl (fun x _ => point x)
  simpa only [sum_add_distrib,sum_sub_distrib,sum_boole,a,V] using eqn


private def dif (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => f n
  | k+1, n => dif f k (n+2) - dif f k n

private def R (r : Select) (s : Mask) (n : ℕ) : ℤ := V (graph r) s n

private theorem move (r : Select) (s : Mask) (k n : ℕ) :
    dif (R r s) k (n+2) = ∑ u ∈ s.powerset, R r (s \ u) 1 * dif (R r u) k n := by
  induction k generalizing n with
  | zero => simp [dif,R,step]
  | succ k ih =>
    rw [dif,ih (n+2),ih n,← sum_sub_distrib]
    simp only [dif,mul_sub]

private theorem vanish (r : Select) (s : Mask) (k n : ℕ) (h : s.card < k) :
    dif (R r s) k n = 0 := by
  induction k generalizing s n with
  | zero => omega
  | succ k ih =>
    have e : R r ⊥ 1 = 1 := by fin_cases r <;> decide +kernel
    rw [dif,move,sub_eq_zero]
    rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s)),sdiff_self,e,one_mul]
    intro u hu ne
    have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hu,ne⟩)
    rw [ih u n (by omega),mul_zero]

private theorem linear (k n : ℕ) :
    dif a k n = dif (R 0 univ) k n - dif (R 1 univ) k n - dif (R 2 univ) k n + dif (R 3 univ) k n := by
  induction k generalizing n with
  | zero => exact arrayCount n
  | succ k ih => simp only [dif,ih]; ring

private theorem seven (n : ℕ) :
    a (n+14) = 7*a (n+12) - 21*a (n+10) + 35*a (n+8) - 35*a (n+6) + 21*a (n+4) - 7*a (n+2) + a n := by
  have h := linear 7 n
  have c : (univ : Mask).card < 7 := by decide
  simp only [vanish _ _ _ _ c,sub_zero,add_zero] at h
  simp only [dif, Nat.add_assoc,Nat.reduceAdd] at h
  linear_combination h


/-- Quasipolynomials for the induced graph types. Only the first fourteen values
    are needed. The base cases and recurrence below certify each value. -/
private def tab (r : Select) (s : Mask) (n : ℕ) : ℤ :=
  let x : ℤ := n
  let p : ℤ := n%2
  let k := s.card
  let clique : ℕ → ℤ
    | 2 => x*(x+1)
    | 3 => x^3+p
    | 4 => x*(x*(x*(x-2)+3)-1)+p*(4*x-3)
    | 5 => x*(x*(x*(x*(x-5)+15)-20)+10)+p*(x*(10*x-25)+16)
    | j => (x+1)^j
  if r=0 then (x+1)^k
  else if (r=1 ∧ 5 ∈ s) ∨ (r=2 ∧ 0 ∈ s) then (x+1)*clique (k-1)
  else if r=3 ∧ 0 ∈ s ∧ 5 ∈ s then
    match k with
    | 3 => x*x*(x+1)
    | 4 => x*x*(x*(x-1)+1)+p*(2*x-1)
    | 5 => x*(x*(x*(x*(x-4)+10)-11)+5)+p*(x*(7*x-15)+9)
    | 6 => x*(x*(x*(x*(x*(x-8)+36)-87)+111)-58)+p*(x*(x*(16*x-77)+138)-70)
    | _ => (x+1)^k
  else clique k

set_option maxHeartbeats 1500000 in
private theorem start (r : Select) (s : Mask) (n : ℕ) (h : n < 14) :
    R r s n = tab r s n := by
  have b (r : Select) : ∀ s : Mask, R r s 1 = tab r s 1 := by
    fin_cases r <;> decide +kernel
  induction n using Nat.twoStepInduction generalizing s with
  | zero =>
    suffices ∀ u : Mask, R r u 0 = tab r u 0 from this s
    fin_cases r <;> decide +kernel
  | one => exact b r s
  | more n ih _ =>
    have z : ∀ u : Mask, ∑ v ∈ u.powerset, tab r (u \ v) 1 * tab r v n = tab r u (n+2) := by
      have hn : n < 12 := by omega
      interval_cases n <;> fin_cases r <;> decide +kernel
    have a : R r s (n+2) = ∑ u ∈ s.powerset, R r (s \ u) 1 * R r u n := move r s 0 n
    simp_rw [a,b,fun u => ih u (by omega)]
    exact z s

private def P0 (x : ℚ) : ℚ := x*(x*(x*(x*(6*x + 31) - 57) + 146) - 72) + 1

private def P1 (x : ℚ) : ℚ := x*(x*(x*(x*(6*x + 31) - 61) + 99) + 84) - 101



private def F (n : ℕ) : ℚ := if n%2=0 then P0 n else P1 n

set_option maxHeartbeats 800000 in
private theorem value (n : ℕ) : (a n : ℚ) = F n := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases h : n < 14
  · rw [arrayCount]
    change ((R 0 univ n - R 1 univ n - R 2 univ n + R 3 univ n : ℤ) : ℚ) = _
    simp only [start _ _ n h]
    interval_cases n <;> decide +kernel
  obtain ⟨m,rfl⟩ : ∃ m, n=m+14 := ⟨n-14,by omega⟩
  rw [seven]
  push_cast
  simp (disch := omega) only [ih]
  by_cases he : m%2=0 <;> simp (disch := omega) only [F,P0,P1,if_pos,if_neg] <;> push_cast <;> ring

set_option maxHeartbeats 2000000 in
private theorem generating :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 6 * (1 + X) ^ 4 : PowerSeries ℚ) = X * (58 + 557 * X + 1844 * X ^ 2 + 4198 * X ^ 3 + 3740 * X ^ 4 + 2876 * X ^ 5 - 268 * X ^ 6 - 1486 * X ^ 7 + 2 * X ^ 8 - X ^ 9) := by
  ext (_|_|_|_|_|_|_|_|_|_|_|m) <;>
    simp [pow_succ,mul_add,mul_sub,add_mul,sub_mul,← mul_assoc,coeff_succ_mul_X,
      coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _),value,F]
  all_goals try (norm_num [P0,P1]; done)
  by_cases hp : m%2=0 <;>
    simp (disch := omega) only [if_pos,if_neg,P0,P1] <;> ring

theorem result : type_of% @OMA.S_oeis_a246894.main := by
  refine ⟨generating,?_,?_⟩
  · intro n _ hp
    obtain ⟨k,hk⟩ := hp
    rw [value,F,if_pos (show n%2=0 by omega),P0]
    ring
  · intro n _ hp
    obtain ⟨k,hk⟩ := hp
    rw [value,F,if_neg (show ¬ n%2=0 by omega),P1]
    ring

end OMA.Edges246894

theorem OMA.solution : type_of% @OMA.S_oeis_a246894.main := OMA.Edges246894.result
