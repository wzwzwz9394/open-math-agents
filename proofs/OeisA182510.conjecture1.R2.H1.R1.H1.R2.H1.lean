import OMAReductions.R_OeisA182510_conjecture1_R2_H1_R1_H1_R2
import Mathlib

-- Credit: @parton69, @MrSeizy and @marcusbuffett for the weighted boundary and lift.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/beed875e93493a527fb560ec3fb4aa568646a158/reductions/OeisA182510.conjecture1.R2.H1.R1.lean#L703-L917
-- Credit: @para1lel for the displacement table, https://github.com/lefttosolve2/open-math-agents/pull/356625
-- Credit: @TheBeems for the fixed-first-seed target.

/-!
At a block boundary the first seed of the walk is determined by the
actual quotient. Take the second seed from the next displacement.
The two errors are multiples of eight. Thus every forcing term is
unchanged, and the error evolves by (x,y) ↦ (y,y-x). After the full
block it is back at its starting point.

The weighted-sum calculation below is the private argument from
the parent reduction. We need its equality before dividing by 2.
-/

namespace FixedSeedTransfer
open OeisA182510 OMA.R_OeisA182510_conjecture1_R2

private theorem bit_add_power (k : ℕ) (b : Bool) (x c : ℤ) :
    Int.bit b x + 2^(k+1)*c = Int.bit b (x+2^k*c) := by
  cases b <;> simp [Int.bit_val,pow_succ] <;> ring

private theorem testBit_add_power (k : ℕ) (x c : ℤ) :
    (x+2^(k+1)*c).testBit k=x.testBit k := by
  induction k generalizing x with
  | zero =>
    induction x using Int.bitCasesOn with
    | h b x => rw [bit_add_power,Int.testBit_bit_zero,Int.testBit_bit_zero]
  | succ k ih =>
    induction x using Int.bitCasesOn with
    | h b x => rw [bit_add_power,Int.testBit_bit_succ,Int.testBit_bit_succ,ih]

private def contribution (x y : ℤ) (l : ℕ) : ℤ :=
  if y.testBit l then (if x.testBit l then -1 else 1) else 0

private theorem xor_difference_bits (l : ℕ) (x y : ℤ) (hy : 0 ≤ y) (ht : y < 2^l) :
    Int.xor x y-x = ∑ i ∈ Finset.range l, (2:ℤ)^i*contribution x y i := by
  induction l generalizing x y with
  | zero =>
    have hzero : y=0 := by simpa using (by omega : y=0)
    subst y
    cases x <;> simp [Int.xor]
  | succ l ih =>
    induction x using Int.bitCasesOn with
    | h b x =>
      induction y using Int.bitCasesOn with
      | h c y =>
        have hy' : 0 ≤ y := by cases c <;> simp [Int.bit_val] at hy <;> omega
        have ht' : y < 2^l := by
          rw [pow_succ] at ht
          cases c <;> simp [Int.bit_val] at ht <;> omega
        have hsum : (∑ i ∈ Finset.range l, (2:ℤ)^(i+1)*
            contribution (Int.bit b x) (Int.bit c y) (i+1)) =
            2*(∑ i ∈ Finset.range l, (2:ℤ)^i*contribution x y i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [contribution,Int.testBit_bit_succ,pow_succ]
          ring
        rw [Finset.sum_range_succ',hsum,← ih x y hy' ht']
        rw [Int.lxor_bit]
        simp only [contribution,Int.testBit_bit_zero]
        cases b <;> cases c <;> simp [Int.bit_val] <;> ring

private def period (l : ℕ) : ℕ := 3*2^(l+1)

private def response (i : ℕ) : ℤ :=
  match i%6 with
  | 1 | 2 => 1
  | 4 | 5 => -1
  | _ => 0

private def phase (offset i : ℕ) : ℤ := response ((offset+6-i%6)%6)

private def weighted (offset l i : ℕ) : ℤ := phase offset i * contribution (a i) (i+1:ℕ) l

private theorem weighted_periodic (offset l : ℕ)
    (ha : ∀ i, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    ∀ n, weighted offset l (n+period l)=weighted offset l n := by
  intro n
  obtain ⟨c,hc⟩ := ha n
  have hq : period l=6*2^l := by unfold period; rw [pow_succ]; ring
  have hshift : (n+period l)%6=n%6 := by rw [hq]; omega
  have hp : ((n+period l+1:ℕ):ℤ) = ((n+1:ℕ):ℤ)+2^(l+1)*3 := by
    unfold period
    push_cast
    ring
  unfold weighted phase contribution
  rw [hshift,hc,hp,testBit_add_power,testBit_add_power]

private theorem periodic_prefix_sum (offset l r : ℕ)
    (ha : ∀ i, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    (∑ i ∈ Finset.range (r*period l), weighted offset l i) =
      (r:ℤ)*∑ i ∈ Finset.range (period l), weighted offset l i := by
  have hrepeat (n t : ℕ) : weighted offset l (n+t*period l)=weighted offset l n := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul,← add_assoc,weighted_periodic offset l ha,ih]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    have he (i : ℕ) : weighted offset l (r*period l+i)=weighted offset l i := by rw [add_comm]; exact hrepeat i r
    simp only [he,Nat.cast_succ,add_mul,one_mul]

private theorem response_rec (n : ℕ) : response (n+2) = response (n+1)-response n := by
  have h := Nat.mod_lt n (by decide : 0 < 6)
  have h₁ : (n+1)%6=(n%6+1)%6 := by omega
  have h₂ : (n+2)%6=(n%6+2)%6 := by omega
  unfold response
  rw [h₁,h₂]
  interval_cases h : n%6 <;> decide

private def force (i : ℕ) : ℤ := Int.xor (a i) ((i+1:ℕ):ℤ)-a i

private theorem response_sum (n : ℕ) :
    a n = ∑ i ∈ Finset.range n, response (n-i)*force i := by
  have hs (r : ℕ) : a r = ∑ i ∈ Finset.range r, response (r-i)*force i := by
    induction r using Nat.twoStepInduction with
    | zero => rfl
    | one => decide +kernel
    | more r h₀ h₁ =>
      have heq : (∑ i ∈ Finset.range r, response (r+2-i)*force i) =
          (∑ i ∈ Finset.range r, response (r+1-i)*force i)-
          (∑ i ∈ Finset.range r, response (r-i)*force i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi := Finset.mem_range.mp hi
        rw [show r+2-i=(r-i)+2 by omega,show r+1-i=(r-i)+1 by omega,response_rec,sub_mul]
      have step : a (r+2)=a (r+1)-a r+force (r+1) := by
        have h : a (r+2)=Int.xor (a (r+1)) ((r:ℤ)+2)-a r := rfl
        rw [h]
        unfold force
        push_cast
        rw [show (r:ℤ)+1+1=(r:ℤ)+2 by ring]
        ring
      rw [Finset.sum_range_succ,Finset.sum_range_succ,heq,
        show r+1+1-(r+1)=1 by omega,show r+1+1-r=2 by omega]
      rw [step,h₁,h₀]
      conv_lhs => rw [Finset.sum_range_succ]
      rw [show r+1-r=1 by omega]
      have hresp₁ : response 1=1 := rfl
      have hresp₂ : response 2=1 := rfl
      simp only [hresp₁,hresp₂,one_mul]
      ring
  exact hs n

private theorem response_at_period {P i : ℕ} (offset : ℕ) (hP : P%6=0) (hi : i ≤ P) :
    response (P+offset-i)=phase offset i := by
  have hm : (P+offset-i)%6=(offset+6-i%6)%6 := by
    have hi6 : i%6 < 6 := Nat.mod_lt _ (by decide)
    omega
  unfold phase
  unfold response
  rw [hm,Nat.mod_mod]

private theorem boundary_sum_by_bit (k offset : ℕ) (hk : 0 < k) :
    (∑ i ∈ Finset.range (3*2^k), response (3*2^k+offset-i)*force i) =
      ∑ l ∈ Finset.range (k+2), (2:ℤ)^l*∑ i ∈ Finset.range (3*2^k), weighted offset l i := by
  let P : ℕ := 3*2^k
  have hP : P%6=0 := by
    have he : P=6*2^(k-1) := by
      dsimp [P]
      have hp : (2:ℕ)^k = 2^(k-1)*2 := by
        nth_rw 1 [show k=(k-1)+1 by omega]
        rw [pow_succ]
      rw [hp]
      ring
    omega
  have hsize : P < 2^(k+2) := by
    dsimp [P]
    rw [pow_add]
    have h : 0 < (2:ℕ)^k := by positivity
    norm_num only [Nat.reducePow]
    omega
  calc
    _ = ∑ i ∈ Finset.range P, ∑ l ∈ Finset.range (k+2), (2:ℤ)^l*weighted offset l i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.mp hi
      rw [response_at_period offset hP (by omega)]
      unfold force
      have hcast : ((i+1:ℕ):ℤ) < 2^(k+2) := by exact_mod_cast (show i+1 < 2^(k+2) by omega)
      rw [xor_difference_bits (k+2) (a i) (i+1:ℕ) (by positivity) hcast,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      unfold weighted
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]; rfl

private def bitSum (offset n l : ℕ) : ℤ := ∑ i ∈ Finset.range n, weighted offset l i

private def boundaryWeight (offset k : ℕ) : ℤ :=
  (∑ l ∈ Finset.range k, bitSum offset (period l) l) + 2*bitSum offset (3*2^k) k +
    4*bitSum offset (3*2^k) (k+1)

private theorem low_bit_contribution (offset : ℕ) {k l : ℕ} (hl : l < k)
    (ha : ∀ i, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    (2:ℤ)^l * bitSum offset (3*2^k) l = (2:ℤ)^(k-1) * bitSum offset (period l) l := by
  let q := 2^(k-(l+1))
  have he : k-(l+1)+(l+1)=k := by omega
  have hp : q*period l = 3*2^k := by
    dsimp [q,period]
    rw [mul_left_comm,← pow_add,he]
  have hcast : (q:ℤ) = (2:ℤ)^(k-(l+1)) := by dsimp [q]
  unfold bitSum
  rw [← hp,periodic_prefix_sum offset l q ha,hcast,← mul_assoc,← pow_add]
  rw [show l+(k-(l+1))=k-1 by omega]

private theorem boundary_weight_eq (k offset : ℕ) (hk : 0 < k)
    (ha : ∀ l i : ℕ, ∃ c : ℤ, a (i+period l)=a i+2^(l+1)*c) :
    (∑ i ∈ Finset.range (3*2^k), response (3*2^k+offset-i)*force i) =
      (2:ℤ)^(k-1)*boundaryWeight offset k := by
  rw [boundary_sum_by_bit k offset hk,Finset.sum_range_succ,Finset.sum_range_succ]
  change (∑ l ∈ Finset.range k, (2:ℤ)^l*bitSum offset (3*2^k) l) +
    (2:ℤ)^k*bitSum offset (3*2^k) k + (2:ℤ)^(k+1)*bitSum offset (3*2^k) (k+1) = _
  have hsum : (∑ l ∈ Finset.range k, (2:ℤ)^l*bitSum offset (3*2^k) l) =
      (2:ℤ)^(k-1)*(∑ l ∈ Finset.range k, bitSum offset (period l) l) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    exact low_bit_contribution offset (Finset.mem_range.mp hl) (ha l)
  have hp : (2:ℤ)^k=(2:ℤ)^(k-1)*2 := by
    nth_rw 1 [show k=(k-1)+1 by omega]
    rw [pow_succ]
  rw [hsum,pow_succ _ k,hp]
  unfold boundaryWeight
  ring

private theorem endpoint (k : ℕ) :
    a (3*2^k + 3*2^k) = (2:ℤ)^k * boundaryWeight 0 (k+1) := by
  have he : 3*2^k + 3*2^k = (3:ℕ)*2^(k+1) := by ring
  rw [he, response_sum]
  have hl (l i : ℕ) : ∃ c : ℤ, a (i + period l) = a i + 2^(l+1)*c := by
    obtain ⟨s,hs⟩ := lifts (l+1)
    exact ⟨s i,hs i⟩
  simpa only [add_zero, Nat.add_sub_cancel] using boundary_weight_eq (k+1) 0 (by omega) hl

end FixedSeedTransfer

namespace FixedSeedTransfer
open OeisA182510 OMA.R_OeisA182510_conjecture1_R2

private def F (x y : ℤ) := Int.xor x y - x

-- Removing a multiple of eight from the first input leaves this difference
-- invariant when all active mask bits are among the first three.
private theorem low (x y : ℤ) (hy : 0 ≤ y) (hy' : y < 8) :
    F x y = F (x % 8) y := by
  have shift := upper_digits 3 (x%8) y (x/8) 0
  have hz (z : ℤ) : Int.xor z 0 = z := by cases z <;> simp [Int.xor]
  have drop : y / 2^3 = 0 := Int.ediv_eq_zero_of_lt hy (by norm_num; exact hy')
  have decomp : x%8 + 2^3*(x/8) = x := by norm_num; omega
  simp only [drop, hz, mul_zero, add_zero, decomp] at shift
  unfold F
  norm_num at shift
  omega

private def err (x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | j+1 => let z := err x y j; (z.2,z.2-z.1)

private theorem full_turn (x y : ℤ) (m : ℕ) :
    err x y (6*m) = (x,y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    simp only [err,ih,Prod.mk.injEq]
    constructor <;> ring

private def step (u v : ℕ → ℤ) (j : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, p.2-p.1 + (F ((u j + p.2)%8) ((v j+3)%8) - F (u j%8) (v j)))

private theorem return_error (D u v : ℕ → ℤ) (P : ℕ) (hp : 6 ∣ P)
    (hd : ∀ j < P, D (j+2) = D (j+1) - D j +
      (F ((u j + D (j+1))%8) ((v j+3)%8) - F (u j%8) (v j))) :
    (Nat.rec (motive := fun _ => ℤ × ℤ) (D 0 % 8, D 1 % 8) (step u v) P).1 -
      D 0 % 8 = D P - D 0 := by
  let e := err (D 0 / 8) (D 1 / 8)
  let w := Nat.rec (motive := fun _ => ℤ × ℤ) (D 0 % 8, D 1 % 8) (step u v)
  have he (j : ℕ) (hj : j ≤ P) :
      (w j).1 + 8*(e j).1 = D j ∧ (w j).2 + 8*(e j).2 = D (j+1) := by
    induction j with
    | zero =>
      change D 0%8 + 8*(D 0/8) = D 0 ∧ D 1%8 + 8*(D 1/8) = D 1
      omega
    | succ j ih =>
      obtain ⟨h0,h1⟩ := ih (by omega)
      have same : (u j+(w j).2)%8 = (u j+D (j+1))%8 := by omega
      refine ⟨h1, ?_⟩
      change (w j).2 - (w j).1 +
        (F ((u j+(w j).2)%8) ((v j+3)%8) - F (u j%8) (v j)) +
        8*((e j).2 - (e j).1) = D (j+2)
      rw [same, hd j (by omega)]
      omega
  have done : e P = (D 0 / 8, D 1 / 8) := by
    obtain ⟨m,hm⟩ := hp
    rw [hm]
    exact full_turn _ _ m
  have h := (he P le_rfl).1
  rw [done] at h
  change (w P).1 - D 0%8 = D P - D 0
  simp only at h
  omega

-- Read one step of the actual difference sequence from the upper digits.
private theorem block_step (k : ℕ) (hk : k ≠ 0) (D : ℕ → ℤ)
    (lift : ∀ i, a (i + 3*2^k) = a i + (2:ℤ)^k * D i)
    (j : ℕ) (hj : j < 3*2^k) :
    let u := a (j+1) / 2^k
    let v := ((j+2:ℕ) : ℤ) / 2^k
    D (j+2) = D (j+1) - D j +
      (F ((u + D (j+1))%8) ((v+3)%8) - F (u%8) v) := by
  intro u v
  let M := (2 : ℤ)^k
  let P := 3*2^k
  let y := ((j+2:ℕ) : ℤ)
  have hM : 0 < M := by unfold M; positivity
  have hP : (P:ℤ) = 3*M := by unfold P M; push_cast; rfl
  have hv : 0 ≤ v ∧ v ≤ 3 := by
    change 0 ≤ y / M ∧ y / M ≤ 3
    have large : 1 < M := one_lt_pow₀ (by decide : (1:ℤ) < 2) hk
    have le : y ≤ (P : ℤ) + 1 := by unfold y P; omega
    refine ⟨Int.ediv_nonneg (by unfold y; positivity) hM.le, ?_⟩
    have : y / M < 4 := (Int.ediv_lt_iff_lt_mul hM).mpr (by omega)
    omega
  have rel (n : ℕ) : a (n+2) + a n = Int.xor (a (n+1)) ((n+2:ℕ):ℤ) := by
    rw [a, sub_add_cancel]
    push_cast
    rfl
  have shifted : a (j+2+P) + a (j+P) = Int.xor (a (j+1+P)) (y+M*3) := by
    rw [show j+2+P = j+P+2 by omega, show j+1+P = j+P+1 by omega, rel]
    have mask : ((j+P+2:ℕ):ℤ) = y+M*3 := by unfold y; push_cast; rw [hP]; ring
    rw [mask]
  change a (j+2+3*2^k) + a (j+3*2^k) = Int.xor (a (j+1+3*2^k)) (y+M*3) at shifted
  rw [lift,lift,lift] at shifted
  have step_eq : Int.xor (u+D (j+1)) (v+3) - Int.xor u v =
      D (j+1) + (F ((u+D (j+1))%8) ((v+3)%8) - F (u%8) v) := by
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ v+3) (by omega : v+3 < 8),
      ← low _ _ (by omega) (by omega), ← low _ _ hv.1 (by omega)]
    unfold F
    ring
  have t : Int.xor (a (j+1)+M*D (j+1)) (y+M*3) - Int.xor (a (j+1)) y =
      M * (Int.xor (u+D (j+1)) (v+3) - Int.xor u v) :=
    upper_digits k (a (j+1)) y (D (j+1)) 3
  rw [step_eq, ← shifted, ← rel] at t
  apply mul_left_cancel₀ hM.ne'
  unfold M at *
  linear_combination t

theorem transfer : OMA.R_OeisA182510_conjecture1_R2_H1_R1_H1_R2.H1 := by
  intro k hk
  let P := 3*2^k
  let M := (2:ℤ)^k
  let u := fun j => a (j+1) / M
  let v := fun j : ℕ => ((j+2:ℕ):ℤ) / M
  obtain ⟨D,lift⟩ := lifts k
  have hM : 0 < M := by unfold M; positivity
  have hp : 6 ∣ P := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact ⟨2^m, by unfold P; rw [pow_succ]; ring⟩
  have h0 : a P = M * D 0 := by
    simpa only [Nat.zero_add, a_0, zero_add] using lift 0
  have hq : a P / M = D 0 := by
    rw [h0, Int.mul_ediv_cancel_left _ hM.ne']
  have out : boundaryWeight 0 (k+1) = D 0 + D P := by
    apply mul_left_cancel₀ hM.ne'
    change (2:ℤ)^k * boundaryWeight 0 (k+1) = M * (D 0 + D P)
    rw [← endpoint, lift, mul_add, ← h0]
  have ret := return_error D u v P hp (block_step k (by omega) D lift)
  refine ⟨D 1%8, by omega, by omega, ?_⟩
  change boundaryWeight 0 (k+1) = 2*(a P / M) +
    ((Nat.rec (motive := fun _ => ℤ × ℤ) ((a P / M)%8,D 1%8) (step u v) P).1 - (a P / M)%8)
  rw [hq,ret,out]
  ring

end FixedSeedTransfer

theorem OMA.solution : OMA.R_OeisA182510_conjecture1_R2_H1_R1_H1_R2.H1 :=
  FixedSeedTransfer.transfer

