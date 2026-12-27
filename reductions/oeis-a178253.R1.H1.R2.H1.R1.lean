import OMAReductions.R_oeis_a178253_R1_H1_R2
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! In this near-collision leaf, the remaining lower and upper cases are separated by
the solved family with bit positions 0, a, b, and a+b. For that entire family
the smallest common exponent cutoff is 17, verified below. The disjoint-block lemmas below follow @mythintios,
reductions/oeis-a178253.R1.H1.R2.lean. -/
namespace OMA.R_oeis_a178253_R1_H1_R2_H1_R1

private theorem wt_shift (x k : ℕ) :
    (Nat.digits 2 (2^k*x)).sum = (Nat.digits 2 x).sum := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero hx)]
  simp

private theorem wt_pack_pair (x y w : ℕ) (hx : x < 2^w) :
    (Nat.digits 2 (x + 2^w*y)).sum = (Nat.digits 2 x).sum + (Nat.digits 2 y).sum := by
  by_cases hy : y = 0
  · simp [hy]
  have hlen : (Nat.digits 2 x).length ≤ w :=
    (Nat.digits_length_le_iff (by decide) x).mpr hx
  have he := Nat.digits_append_zeroes_append_digits (b := 2) (n := x) (m := y)
    (k := w - (Nat.digits 2 x).length) (by decide) (Nat.pos_of_ne_zero hy)
  rw [Nat.add_sub_of_le hlen] at he
  rw [← he]
  simp

private theorem wt_packed (w : ℕ) (xs : List (ℕ × ℕ))
    (hsmall : ∀ p ∈ xs, p.2 < 2^w)
    (hsep : xs.Pairwise fun p q => p.1 + w ≤ q.1) :
    (Nat.digits 2 ((xs.map fun p => 2^p.1 * p.2).sum)).sum =
      (xs.map fun p => (Nat.digits 2 p.2).sum).sum := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsep
    have hp : p.2 < 2^w := hsmall p (by simp)
    have hsmall' : ∀ q ∈ xs, q.2 < 2^w := fun q hq => hsmall q (by simp [hq])
    let z := (xs.map fun q => 2^(q.1 - (p.1 + w)) * q.2).sum
    have hz : (xs.map fun q => 2^q.1 * q.2).sum = 2^(p.1 + w) * z := by
      unfold z
      rw [← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro q hq
      have hh := hhead q hq
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hh]
    have hpow : (((p :: xs).map fun q => 2^q.1 * q.2).sum) = 2^p.1 * (p.2 + 2^w * z) := by
      change 2^p.1 * p.2 + (xs.map fun q => 2^q.1 * q.2).sum = _
      rw [hz, pow_add, mul_add, mul_assoc]
    rw [hpow, wt_shift, wt_pack_pair _ _ _ hp]
    have hzwt := congrArg (fun x => (Nat.digits 2 x).sum) hz
    rw [wt_shift] at hzwt
    rw [← hzwt, ih hsmall' htail]
    rfl

private theorem wt_packed_unordered (w : ℕ) (xs : List (ℕ × ℕ))
    (hw : 0 < w) (hsmall : ∀ p ∈ xs, p.2 < 2^w)
    (hsep : xs.Pairwise fun p q => p.1 + w ≤ q.1 ∨ q.1 + w ≤ p.1) :
    (Nat.digits 2 ((xs.map fun p => 2^p.1 * p.2).sum)).sum =
      (xs.map fun p => (Nat.digits 2 p.2).sum).sum := by
  let le : (ℕ × ℕ) → (ℕ × ℕ) → Bool := fun p q => decide (p.1 ≤ q.1)
  let ys := xs.mergeSort le
  have hp : ys.Perm xs := List.mergeSort_perm xs le
  have hsorted : ys.Pairwise fun p q => p.1 ≤ q.1 := by
    have hh := List.pairwise_mergeSort (le := le)
      (fun p q r hpq hqr => decide_eq_true (Nat.le_trans (of_decide_eq_true hpq) (of_decide_eq_true hqr)))
      (fun p q => by simpa [le] using le_total p.1 q.1) xs
    simpa [le, ys] using hh
  have hsep' := (hp.pairwise_iff (fun {x y} h => h.symm)).mpr hsep
  have hy : ys.Pairwise fun p q => p.1 + w ≤ q.1 := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have h₁ := List.pairwise_iff_getElem.mp hsorted i j hi hj hij
    have h₂ := List.pairwise_iff_getElem.mp hsep' i j hi hj hij
    omega
  have hwt := wt_packed w ys (fun p h => hsmall p (hp.mem_iff.mp h)) hy
  rw [(hp.map (fun p => 2^p.1 * p.2)).sum_eq,
    (hp.map (fun p => (Nat.digits 2 p.2).sum)).sum_eq] at hwt
  exact hwt

private theorem horner_weight (c : List ℕ) (k : ℕ) (h : ∀ n∈c, n<2^k) :
    (Nat.digits 2 (c.foldr (fun n v => n + 2^k*v) 0)).sum =
      (c.map (fun n => (Nat.digits 2 n).sum)).sum := by
  induction c with
  | nil => simp
  | cons n c ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [wt_pack_pair _ _ _ (h n (by simp)),ih (fun m hm => h m (by simp [hm]))]

private theorem plus_two (k : ℕ) (hk : 12≤k) :
    (Nat.digits 2 (((1+2^k)*(1+4*2^k))^4)).sum = 29 := by
  let cs : List ℕ := [1, 20, 166, 740, 1921, 2960, 2656, 1280, 256]
  have mx (n : ℕ) (hn : n∈cs) : n<2^12 := by
    simp [cs] at hn
    omega
  have v := horner_weight cs k (fun n hn => (mx n hn).trans_le (Nat.pow_le_pow_right (by decide) hk))
  have eval : cs.foldr (fun n v => n+2^k*v) 0 = ((1+2^k)*(1+4*2^k))^4 := by
    dsimp [cs]
    ring
  rw [←eval,v]
  decide

private theorem double_plus (k : ℕ) (hk : 6≤k) :
    (Nat.digits 2 (((1+2^k)*(1+2*(2^k)^2))^3)).sum = 23 := by
  let cs : List ℕ := [1, 3, 9, 19, 30, 42, 44, 36, 24, 8]
  have mx (n : ℕ) (hn : n∈cs) : n<2^6 := by
    simp [cs] at hn
    omega
  have v := horner_weight cs k (fun n hn => (mx n hn).trans_le (Nat.pow_le_pow_right (by decide) hk))
  have eval : cs.foldr (fun n v => n+2^k*v) 0 = ((1+2^k)*(1+2*(2^k)^2))^3 := by
    dsimp [cs]
    ring
  rw [←eval,v]
  decide

private theorem double_minus (k : ℕ) (hk : 8≤k) :
    (Nat.digits 2 (((1+2*2^k)*(1+2*(2^k)^2))^3)).sum = 23 := by
  let cs : List ℕ := [1, 6, 18, 44, 84, 120, 152, 144, 96, 64]
  have mx (n : ℕ) (hn : n∈cs) : n<2^8 := by
    simp [cs] at hn
    omega
  have v := horner_weight cs k (fun n hn => (mx n hn).trans_le (Nat.pow_le_pow_right (by decide) hk))
  have eval : cs.foldr (fun n v => n+2^k*v) 0 = ((1+2*2^k)*(1+2*(2^k)^2))^3 := by
    dsimp [cs]
    ring
  rw [←eval,v]
  decide


theorem binomial_fourteen (X : ℕ) : ([1,14,91,364,1001,2002,3003,3432,3003,2002,1001,364,91,14,1] : List ℕ).foldr (fun c n => c+X*n) 0 = (1+X)^14 := by
  simp only [List.foldr_cons,List.foldr_nil]
  ring

theorem horner_scale (cs : List ℕ) (a X : ℕ) :
    (cs.map (a*·)).foldr (fun c n => c+X*n) 0 = a*(cs.foldr (fun c n => c+X*n) 0) := by
  induction cs with
  | nil => simp
  | cons n cs ih =>
    simp only [List.map_cons,List.foldr_cons,ih]
    ring

set_option maxRecDepth 16000 in
private theorem base_one (k : ℕ) (hk : 34≤k) :
    (Nat.digits 2 ((3*(1+2^k))^14)).sum = 227 := by
  let cs : List ℕ := [4782969, 66961566, 435250179, 1741000716, 4787751969, 9575503938, 14363255907, 16415149608, 14363255907, 9575503938, 4787751969, 1741000716, 435250179, 66961566, 4782969]
  have mx (n : ℕ) (hn : n∈cs) : n<2^34 := by
    simp [cs] at hn
    omega
  have v := horner_weight cs k (fun n hn => (mx n hn).trans_le (Nat.pow_le_pow_right (by decide) hk))
  let bs : List ℕ := [1,14,91,364,1001,2002,3003,3432,3003,2002,1001,364,91,14,1]
  have cf : cs=bs.map ((3^14)*·) := by decide
  have ev := horner_scale bs (3^14) (2^k)
  have val := congrArg (fun t : ℕ => 3^14*t) (binomial_fourteen (2^k))
  have eval : cs.foldr (fun n v => n+2^k*v) 0 = (3*(1+2^k))^14 := by
    exact (congrArg (fun l : List ℕ => l.foldr (fun c v => c+2^k*v) 0) cf).trans
      (ev.trans (val.trans (mul_pow 3 (1+2^k) 14).symm))
  rw [←eval,v]
  decide

private theorem square_weight (a b : ℕ) (ha : 2≤a) (hb : a<b)
    (e1 : b≠a+2) (e2 : b+1≠2*a) (e3 : b≠2*a+1) :
    (Nat.digits 2 (((1+2^a)*(1+2^b))^2)).sum = 9 := by
  let xs : List (ℕ×ℕ) := [(0,1),(a+1,1),(a+a,1),(b+1,1),(a+b+2,1),(a+a+b+1,1),(b+b,1),(a+b+b+1,1),(a+a+b+b,1)]
  have sep : xs.Pairwise (fun p q => p.1+1≤q.1 ∨ q.1+1≤p.1) := by
    simp [xs,List.pairwise_cons]
    repeat' apply And.intro <;> omega
  have small (p : ℕ×ℕ) (hp : p∈xs) : p.2<2^1 := by
    simp [xs] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact (by decide : 1<2^1)
  have wt := wt_packed_unordered 1 xs (by decide) small sep
  have ex : (xs.map (fun p => 2^p.1*p.2)).sum = ((1+2^a)*(1+2^b))^2 := by
    simp [xs,pow_add]
    ring
  rw [←ex,wt]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_case (a b : ℕ) (ha : a<12) (hb : b<34) (ap : 0<a) (ab : a<b) :
    ∃ m : ℕ, 1 ≤ m ∧ m≤17 ∧ Odd (Nat.digits 2 (((1+2^a)*(1+2^b))^m)).sum := by
  let tab : Array (Array ℕ) := #[#[2,4,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[4,2,4,5,2,3,3,7,4,6,5,6,6,6,7,8,9,10,9,12,9,10,11,12,11,11,14,14,17,14,14,13,14,15],
    #[2,4,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,5,3,4,2,2,2,7,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,2,2,2,4,2,3,9,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,3,3,2,2,4,2,3,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,3,2,2,3,2,4,2,3,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,7,2,7,9,3,2,4,2,5,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,4,2,2,2,2,3,2,4,2,4,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,6,2,2,3,3,2,5,2,4,2,5,2,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,5,2,2,2,2,2,2,4,2,4,2,4,2,2,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2,2,2],
    #[2,6,2,2,2,3,3,2,2,5,2,4,2,4,2,2,2,2,2,2,2,3,2,3,2,2,2,2,2,2,2,2,2,2]]
  have cert : ∀ i : Fin 12, ∀ j : Fin 34, 0 < i.val → i.val<j.val →
      let m := (tab[i.val]!)[j.val]!
      1 ≤ m ∧ m≤17 ∧ (Nat.digits 2 (((1+2^i.val)*(1+2^j.val))^m)).sum%2=1 := by decide
  obtain ⟨lo,hi,odd⟩ := cert ⟨a,ha⟩ ⟨b,hb⟩ ap ab
  exact ⟨_,lo,hi,Nat.odd_iff.mpr odd⟩

/-- Every four-bit rectangle has an odious power of exponent at most 17. -/
theorem has_odious_power (a b : ℕ) (ha : 0<a) (hb : a<b) :
    ∃ m : ℕ, 1 ≤ m ∧ m≤17 ∧ Odd (Nat.digits 2 (((1+2^a)*(1+2^b))^m)).sum := by
  by_cases sm : a<12 ∧ b<34
  · exact small_case a b sm.1 sm.2 ha hb
  by_cases one : a=1
  · subst a
    refine ⟨14,by decide,by decide,?_⟩
    change Odd (Nat.digits 2 ((3*(1+2^b))^14)).sum
    rw [base_one b (by omega)]
    decide
  by_cases d1 : b=a+2
  · have p : 2^b=4*2^a := by rw [d1,pow_add];ring
    refine ⟨4,by decide,by decide,?_⟩
    rw [p,plus_two a (by omega)]
    decide
  by_cases d2 : b+1=2*a
  · let k := a-1
    have u : a=k+1 := by dsimp [k];omega
    have v : b=k*2+1 := by dsimp [k];omega
    have p : 2^a=2*2^k := by rw [u,pow_add];ring
    have q : 2^b=2*(2^k)^2 := by rw [v,pow_add,pow_mul];ring
    refine ⟨3,by decide,by decide,?_⟩
    rw [p,q,double_minus k (by dsimp [k];omega)]
    decide
  by_cases d3 : b=2*a+1
  · have q : 2^b=2*(2^a)^2 := by rw [show b=a*2+1 by omega,pow_add,pow_mul];ring
    refine ⟨3,by decide,by decide,?_⟩
    rw [q,double_plus a (by omega)]
    decide
  refine ⟨2,by decide,by decide,?_⟩
  rw [square_weight a b (by omega) hb d1 d2 d3]
  decide

set_option maxRecDepth 16000 in
theorem exponent_seventeen_is_needed :
    (∀ m : Fin 17, 0 < m.val → Even (Nat.digits 2 (((1+2^1)*(1+2^28))^m.val)).sum) ∧
    Odd (Nat.digits 2 (((1+2^1)*(1+2^28))^17)).sum := by decide


/-- The upper binary position is below the sum of the two inner positions. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → (a,b,c) ≠ (1,2,3) → c<a+b →
    (∃ i j i' j' : ℕ, i+j ≤ 24 ∧ i'+j' ≤ 24 ∧
      (i ≠ i' ∨ j ≠ j') ∧
      ((j*b+i*a : ℕ) : ℤ) - ((j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((j*b+i*a : ℕ) : ℤ) - ((j'*b+i'*a : ℕ) : ℤ)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

/-- The upper binary position exceeds the sum of the two inner positions. -/
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → a < b → b < c → (a,b,c) ≠ (1,2,3) → a+b<c →
    (∃ i j i' j' : ℕ, i+j ≤ 24 ∧ i'+j' ≤ 24 ∧
      (i ≠ i' ∨ j ≠ j') ∧
      ((j*b+i*a : ℕ) : ℤ) - ((j'*b+i'*a : ℕ) : ℤ) < 42 ∧
      -42 < ((j*b+i*a : ℕ) : ℤ) - ((j'*b+i'*a : ℕ) : ℤ)) →
    ∃ m : ℕ, 0 < m ∧ Odd (Nat.digits 2 ((1+2^a+2^b+2^c)^m)).sum

theorem main : H1 → H2 → OMA.R_oeis_a178253_R1_H1_R2.H1 := by
  intro low high a b c ha hb hc ne collision
  obtain lt | eq | gt := lt_trichotomy c (a+b)
  · exact low a b c ha hb hc ne lt collision
  · obtain ⟨m,hm,_,odd⟩ := has_odious_power a b ha hb
    have identity : 1+2^a+2^b+2^c = (1+2^a)*(1+2^b) := by rw [eq,pow_add];ring
    exact ⟨m,hm,identity ▸ odd⟩
  · exact high a b c ha hb hc ne gt collision

end OMA.R_oeis_a178253_R1_H1_R2_H1_R1
