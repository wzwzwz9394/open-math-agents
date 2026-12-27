import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
## Finite Chebyshev grid via integer prime statistics

Both remaining assertions are over natural numbers. They require only
ordinary primes. We prove the prime-square contribution separately by
a kernel-checked sieve up to 5701631, using the bit-counting lemmas
of the parent reduction. Higher prime powers can be discarded.

The scale D is 10^10 times 2^34. Repeated squaring of a fixed-point
mantissa extracts 34 binary digits. The proof of floorLog accounts
for every downward rounding, including the initial mantissa.

For comparison, the range of the target lies in the computational
tables of Büthe (arXiv:1511.02032, Table 1). No table entry is used
in the proof.
-/

open Finset Real Chebyshev
open OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1 (pattern weight thetaBefore)

/-- Prefix computation. Each complete square interval needs only a
prime count and a sum of prime offsets. These two totals can be
accumulated in one pass. Check at the square and at its midpoint
with the next square, rounded down. -/
def H1 : Prop :=
  let D := 171798691840000000000
  let cost := fun m : ℕ =>
    let initial := (281474976710656*m / 2^m.log2, m.log2)
    let step := fun s : ℕ × ℕ =>
      let b := if 2 * 281474976710656^2 ≤ s.1^2 then 1 else 0
      (s.1^2 / (281474976710656 * 2^b), 2*s.2 + b)
    6931471803 * (step^[34] initial).2
  let block := fun i : ℕ =>
    let P := (Finset.Ioc (i^2) ((i+1)^2)).filter Nat.Prime
    let loss := ∑ p ∈ P, ((i+1)^2-p)
    (P.card * cost ((i+1)^2), D*loss / i^2 + 1)
  ∀ k : ℕ, 1224000 ≤ k → k ≤ 5656854 → ∀ a ∈ ({k^2, k^2+k} : Finset ℕ), a ≤ 32000000000000 →
    let gain := ∑ i ∈ Finset.Ico 1 k, (block i).1
    let loss := ∑ i ∈ Finset.Ico 1 k, (block i).2
    let tail := ((Finset.Ioc (k^2) a).filter Nat.Prime).card * cost (k^2)
    1000 * (D*a + loss) ≤ 1825*D*k + 1000*(gain+tail)

/-- Local computation. Count ordinary primes in a final interval of
length at most the integer square root. No sums of offsets here. -/
def H2 : Prop :=
  let D := 171798691840000000000
  let cost := fun m : ℕ =>
    let initial := (281474976710656*m / 2^m.log2, m.log2)
    let step := fun s : ℕ × ℕ =>
      let b := if 2 * 281474976710656^2 ≤ s.1^2 then 1 else 0
      (s.1^2 / (281474976710656 * 2^b), 2*s.2 + b)
    6931471803 * (step^[34] initial).2
  ∀ n : ℕ, 1500000000000 ≤ n → n ≤ 32000000000000 →
    (if n < 2000000000000 then 40000 else if n < 5000000000000 then 250000 else 2000000) ∣ n →
    let k := Nat.sqrt n
    let a := if n < k^2+k then k^2 else k^2+k
    1000*D*n ≤ 1000*D*a + 25*D*k + 1000*((Finset.Ioc a n).filter Nat.Prime).card * cost a

lemma multiple {p : ℕ} (hp : 0 < p) (n j : ℕ) (hj : j < p*n) (d : p ∣ j) :
    ((2^(p*n)-1)/(2^p-1)).testBit j = true := by
  induction n generalizing j with
  | zero => simp at hj
  | succ n ih =>
    let z := (2^(p*n)-1)/(2^p-1)
    have two : 1 < 2^p := one_lt_pow₀ (by decide) hp.ne'
    rw [pattern hp]
    change (2^p*z+1).testBit j = true
    by_cases l : j = 0
    · subst j
      have t := Nat.testBit_mod_two_pow (2^p*z+1) p 0
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt two, decide_eq_true hp] at t
      exact (show (2^p*z+1).testBit 0 = (1:ℕ).testBit 0 by simpa using t.symm).trans (by decide)
    · have jp := Nat.le_of_dvd (by omega : 0 < j) d
      have m := ih (j-p) (by rw [Nat.mul_succ] at hj;omega) (Nat.dvd_sub d (dvd_refl p))
      have t : ((2^p*z+1)/2^p).testBit (j-p) = (2^p*z+1).testBit (j-p+p) := by rw [Nat.testBit_div_two_pow]
      rw [Nat.sub_add_cancel jp,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt two, add_zero] at t
      exact t.symm.trans m

lemma covered (j : ℕ) (hi : j < 5701632) (ds : List ℕ) :
    let muls (p : ℕ) := (2^(p*(5701632/p+1))-1)/(2^p-1)
    ∀ z : ℕ, (ds.foldl (fun t p => t ||| muls p) z).testBit j = false →
      z.testBit j = false ∧ ∀ d ∈ ds, 0 < d → ¬d ∣ j := by
  intro muls
  induction ds with
  | nil => simp
  | cons p ds ih =>
    intro z hz
    rw [List.foldl_cons] at hz
    obtain ⟨a,b⟩ := ih _ hz
    rw [Nat.testBit_or,Bool.or_eq_false_iff] at a
    refine ⟨a.1,?_⟩
    intro d hd hp
    rcases List.mem_cons.mp hd with rfl|m
    · intro div
      have t := multiple hp (5701632/d+1) j (hi.trans (Nat.lt_mul_div_succ _ hp)) div
      exact Bool.false_ne_true (a.2.symm.trans t)
    · exact b d m hp

lemma survivor (ds : List ℕ) (good : ∀ p : ℕ, p < 2401 → p.Prime → p ∈ ds) :
    let muls (p : ℕ) := (2^(p*(5701632/p+1))-1)/(2^p-1)
    let tab := (2^5701632-1) ^^^ ds.foldl (fun t p => t ||| muls p) 0
    ∀ j, 4096 ≤ j → j < 5701632 → tab.testBit j = true → Nat.Prime j := by
  intro muls tab j lo hi h
  have aux (b i n : ℕ) (u : i < n) (v : ((2^n-1) ^^^ b).testBit i = true) : b.testBit i = false := by
    rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true u] at v
    cases e : b.testBit i
    · rfl
    · rw [e] at v; contradiction
  have q := aux (ds.foldl (fun t p => t ||| muls p) 0) j 5701632 hi h
  by_contra np
  have u := Nat.minFac_sq_le_self (by omega : 0 < j) np
  have v : j.minFac < 2401 := by nlinarith
  have t := Nat.minFac_prime (by omega : j ≠ 1)
  exact (covered j hi ds 0 q).2 _ (good _ v t) t.pos (Nat.minFac_dvd _)

lemma cheapPrice (a k : ℕ) (ha : 1 ≤ a) :
    ((k*693147 + 1000000 - (2^k*1000000+a-1)/a : ℕ):ℝ) ≤ 1000000 * log (a:ℝ) := by
  let q := (2^k*1000000+a-1)/a
  have a1 : (1:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have ap : 0 < (a:ℝ) := by linarith
  by_cases c : q ≤ k*693147+1000000
  · have r : 2^k*1000000 ≤ q*a := by
      have h : 2^k*1000000+a-1 < (q+1)*a :=
        (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self q)
      rw [add_mul,one_mul] at h
      omega
    have u : (2:ℝ)^k / a ≤ (q:ℝ) / 1000000 :=
      (div_le_div_iff₀ ap (by norm_num)).mpr (by exact_mod_cast r)
    have t := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2^k/a by positivity)
    rw [log_div (by positivity) ap.ne',log_pow] at t
    rw [Nat.cast_sub c]
    push_cast
    linarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) k)]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge c),Nat.cast_zero]
    exact mul_nonneg (by norm_num) (log_nonneg a1)

lemma lowerStep (tab a r : ℕ) (ha : 4096 ≤ a)
    (rate : (r:ℝ) ≤ 1000000 * log a)
    (valid : ∀ p : ℕ, a ≤ p → p < a+4096 → tab.testBit p = true → p.Prime) :
    let z := (tab >>> a) % 2^4096
    let count := ((List.range 16).map fun i => ((z >>> i) &&& ((2^4096-1)/65535)) % 65535).sum
    1000000 * theta ((a-1:ℕ):ℝ) + ((count*r:ℕ):ℝ) ≤
      1000000 * theta ((a+4096-1:ℕ):ℝ) := by
  intro z count
  have ew : count = ∑ i ∈ range 4096, (z >>> i) % 2 := weight z
  rw [← thetaBefore,← thetaBefore,sum_range_add, mul_add,ew,Nat.cast_mul,Nat.cast_sum,sum_mul]
  apply add_le_add (le_refl _)
  rw [mul_sum]
  apply sum_le_sum
  intro i mi
  have il := mem_range.mp mi
  by_cases h : (z >>> i)%2 = 1
  · have u : tab.testBit (a+i) = true := by
      rw [Nat.shiftRight_eq_div_pow] at h
      have e := decide_eq_true h
      rw [← Nat.testBit_eq_decide_div_mod_eq] at e
      unfold z at e
      rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true il] at e
      exact e
    rw [if_pos (valid (a+i) (by omega) (by omega) u),h,Nat.cast_one,one_mul]
    exact rate.trans (mul_le_mul_of_nonneg_left (log_le_log
      (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast (show a ≤ a+i by omega))) (by norm_num))
  · rw [show (z >>> i)%2=0 by omega,Nat.cast_zero,zero_mul]
    split
    · exact mul_nonneg (by norm_num) (log_nonneg (by exact_mod_cast (show 1 ≤ a+i by omega)))
    · simp

lemma runLower (cnt cost : ℕ → ℕ)
    (h : ∀ a : ℕ, 4096 ≤ a → a+4096 ≤ 5701632 →
      1000000 * theta ((a-1:ℕ):ℝ) + ((cnt a * cost a : ℕ) : ℝ) ≤
        1000000 * theta ((a+4096-1:ℕ):ℝ)) :
  let adv (s : ℕ × ℕ) :=
    let a := s.1
    let y := s.2 + cnt a * cost a
    if a+4096 ≤ 1224000 ∨ 99*1000000*(a+4096) ≤ 100*s.2 then (a+4096,y) else s
  ∀ (n : ℕ), n ≤ 1391 →
    let s := adv^[n] (4096,0)
    4096 ≤ s.1 ∧ s.1 ≤ 4096*(n+1) ∧ (s.2:ℝ) ≤ 1000000 * theta ((s.1-1:ℕ):ℝ) ∧
    (∀ t : ℝ, 1224000 ≤ t → t < s.1 → 0.99*t ≤ theta t) := by
  intro adv n
  induction n with
  | zero =>
    intro hn
    simp only [Function.iterate_zero_apply]
    refine ⟨le_rfl,by norm_num,?_,?_⟩
    · rw [Nat.cast_zero]
      exact mul_nonneg (by norm_num) (theta_nonneg _)
    · intro t l u
      norm_num at u
      linarith
  | succ n ih =>
    intro hn
    let s := adv^[n] (4096,0)
    let a := s.1
    let y := s.2 + cnt a * cost a
    obtain ⟨lo,hi,prev,done⟩ := ih (by omega)
    change 4096 ≤ a at lo
    change a ≤ 4096*(n+1) at hi
    change (s.2:ℝ) ≤ 1000000 * theta ((a-1:ℕ):ℝ) at prev
    rw [Function.iterate_succ_apply']
    by_cases next : a+4096 ≤ 1224000 ∨ 99*1000000*(a+4096) ≤ 100*s.2
    · have step : adv s = (a+4096,y) := if_pos next
      rw [step]
      have stepBound : (y:ℝ) ≤ 1000000 * theta ((a+4096-1:ℕ):ℝ) := by
        unfold y
        rw [Nat.cast_add]
        exact (add_le_add prev le_rfl).trans (h a lo (by omega))
      refine ⟨show 4096 ≤ a+4096 by omega,show a+4096 ≤ 4096*(n+1+1) by omega,stepBound,?_⟩
      intro t tl tu
      by_cases early : t < a
      · exact done t tl early
      have j : theta ((a-1:ℕ):ℝ) ≤ theta t := by
        apply theta_mono
        exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) (le_of_not_gt early)
      have l : 1224000 < a+4096 := by
        have q := tl.trans_lt tu
        exact_mod_cast q
      have d : 99*1000000*((a:ℝ)+4096) ≤ 100*s.2 := by exact_mod_cast next.resolve_left l.not_ge
      push_cast at tu
      linarith only [tu,prev,j,d]
    · have step : adv s = s := if_neg next
      rw [step]
      exact ⟨lo,show a ≤ 4096*(n+1+1) by omega,prev,done⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
theorem squareLower : ∀ t : ℝ, 1224000 ≤ t → t ≤ 5700000 → 0.99*t ≤ theta t := by
  let seeds : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
  let ds := (List.range 2401).filter (fun p =>
    decide (2 ≤ p) && seeds.all (fun d => decide (p ≤ d ∨ ¬ d ∣ p)))
  let muls (p : ℕ) := (2^(p*(5701632/p+1))-1)/(2^p-1)
  let tab := (2^5701632-1) ^^^ ds.foldl (fun t p => t ||| muls p) 0
  let count (a : ℕ) :=
    let z := (tab >>> a) % 2^4096
    ((List.range 16).map fun i => ((z >>> i) &&& ((2^4096-1)/65535)) % 65535).sum
  let cost := fun m : ℕ =>
    let l := m.log2
    let k := if 1000000 * 2^l ≤ 693147 * m then l+1 else l
    k*693147 + 1000000 - (2^k*1000000+m-1)/m
  let adv (s : ℕ × ℕ) :=
    let a := s.1
    let y := s.2 + count a * cost a
    if a+4096 ≤ 1224000 ∨ 99*1000000*(a+4096) ≤ 100*s.2 then (a+4096,y) else s
  have good : ∀ p : ℕ, p < 2401 → p.Prime → p ∈ ds := by
    intro p hp h
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hp, ?_⟩
    simp only [decide_eq_true h.two_le, Bool.true_and]
    apply (List.all_iff_forall_prop (l:=seeds) (p:=fun d : ℕ => p ≤ d ∨ ¬d ∣ p)).mpr
    intro d hd
    have u : ∀ x ∈ seeds, 2 ≤ x := by
      exact (List.all_iff_forall_prop (l:=seeds) (p:=fun x => 2 ≤ x)).mp (by decide +kernel)
    exact or_iff_not_imp_left.mpr fun v dv => by
      have e := (Nat.dvd_prime h).mp dv
      have := u d hd
      omega
  have run : 5701631 < (adv^[1391] (4096,0)).1 := by
    decide +kernel
  intro t ht tu
  have result := runLower count cost (fun a ha am =>
    lowerStep tab a (cost a) ha (cheapPrice a _ (by omega)) (fun p l r => survivor ds good p (by omega) (by omega))) 1391 le_rfl
  refine result.2.2.2 t ht ?_
  have e : (5700000:ℝ) < ((adv^[1391] (4096,0)).1:ℝ) := by
    exact_mod_cast ((by decide : 5700000 ≤ 5701631).trans_lt run)
  exact tu.trans_lt e

lemma digits (B m : ℕ) (bp : 0 < B) (mp : 0 < m) :
    let start := (B*m/2^m.log2,m.log2)
    let step := fun s : ℕ × ℕ =>
      let b := if 2*B^2 ≤ s.1^2 then 1 else 0
      (s.1^2 / (B*2^b),2*s.2+b)
    ∀ i : ℕ, let y := step^[i] start
      B ≤ y.1 ∧ (y.2:ℝ)*log 2 + log y.1 - log B ≤ 2^i * log m := by
  intro start step i
  have br : 0 < (B:ℝ) := by exact_mod_cast bp
  induction i with
  | zero =>
    let k := m.log2
    have a : B ≤ start.1 := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^k)).2
      (Nat.mul_le_mul_left B (Nat.log2_self_le mp.ne'))
    have p : 0 < (start.1:ℝ) := by exact_mod_cast bp.trans_le a
    have d : (start.1:ℝ) * 2^k ≤ (B:ℝ)*m := by
      exact_mod_cast Nat.div_mul_le_self (B*m) (2^k)
    have e := log_le_log (by positivity) d
    rw [log_mul p.ne' (by positivity),log_pow,log_mul br.ne' (by positivity)] at e
    refine ⟨a,?_⟩
    change (k:ℝ)*log 2 + log start.1 - log B ≤ (2:ℝ)^0 * log m
    linarith
  | succ i ih =>
    let s := step^[i] start
    let b := if 2*B^2 ≤ s.1^2 then 1 else 0
    let z := s.1^2/(B*2^b)
    obtain ⟨a,h⟩ := ih
    change B ≤ s.1 at a
    change (s.2:ℝ)*log 2 + log s.1 - log B ≤ (2:ℝ)^i * log m at h
    have p : 0 < (s.1:ℝ) := by exact_mod_cast bp.trans_le a
    have w : B ≤ z := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < B*2^b)).2
      unfold b
      split <;> norm_num <;> nlinarith
    have t : 0 < (z:ℝ) := by exact_mod_cast bp.trans_le w
    have d : (z:ℝ)*((B:ℝ)*2^b) ≤ (s.1:ℝ)^2 := by
      exact_mod_cast Nat.div_mul_le_self (s.1^2) (B*2^b)
    have e := log_le_log (by positivity) d
    rw [log_mul t.ne' (by positivity),log_mul br.ne' (by positivity),log_pow,log_pow] at e
    rw [Function.iterate_succ_apply']
    refine ⟨w,?_⟩
    change ((2*s.2+b:ℕ):ℝ)*log 2 + log z - log B ≤ (2:ℝ)^(i+1)*log m
    rw [pow_succ]
    push_cast at e ⊢
    linarith

lemma floorLog (m : ℕ) (hm : 0 < m) :
    let cost := fun m : ℕ =>
      let initial := (281474976710656*m / 2^m.log2, m.log2)
      let step := fun s : ℕ × ℕ =>
        let b := if 2 * 281474976710656^2 ≤ s.1^2 then 1 else 0
        (s.1^2 / (281474976710656 * 2^b), 2*s.2 + b)
      6931471803 * (step^[34] initial).2
    (cost m:ℝ) ≤ 171798691840000000000 * log m := by
  intro cost
  let start := (281474976710656*m/2^m.log2,m.log2)
  let step := fun s : ℕ × ℕ =>
      let b := if 2 * 281474976710656^2 ≤ s.1^2 then 1 else 0
      (s.1^2 / (281474976710656 * 2^b), 2*s.2 + b)
  let y := step^[34] start
  obtain ⟨a,h⟩ := digits 281474976710656 m (by norm_num) hm 34
  change 281474976710656 ≤ y.1 at a
  change (y.2:ℝ)*log 2 + log y.1 - log (281474976710656:ℕ) ≤ (2:ℝ)^34 * log m at h
  have d := Real.log_le_log (by norm_num : 0 < ((281474976710656:ℕ):ℝ))
    (show ((281474976710656:ℕ):ℝ) ≤ y.1 by exact_mod_cast a)
  change ((6931471803*y.2:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [d,h,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) y.2)]

lemma thetaDiff (a b : ℕ) (ab : a ≤ b) :
    theta (b:ℝ) - theta (a:ℝ) = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, log p := by
  have e : Finset.Ioc 0 b = Finset.Ioc 0 a ∪ Finset.Ioc a b := by
    ext p
    simp only [mem_Ioc,mem_union]
    omega
  have d : Disjoint ((Finset.Ioc 0 a).filter Nat.Prime)
      ((Finset.Ioc a b).filter Nat.Prime) := by
    simp only [Finset.disjoint_left, mem_filter, mem_Ioc]
    intros
    omega
  unfold theta
  rw [Nat.floor_natCast,Nat.floor_natCast,e,filter_union,Finset.sum_union d,add_sub_cancel_left]

lemma countStep {D : ℝ} (dp : 0 ≤ D) {a b r : ℕ} (ap : 0 < a) (ab : a ≤ b)
    (price : (r:ℝ) ≤ D*log a) :
    ((((Finset.Ioc a b).filter Nat.Prime).card*r:ℕ):ℝ) ≤ D * (theta b - theta a) := by
  rw [thetaDiff a b ab,Nat.cast_mul,← nsmul_eq_mul, ← Finset.sum_const,Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have w := (mem_Ioc.mp (mem_filter.mp hp).1).1
  exact price.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by exact_mod_cast ap) (by exact_mod_cast w.le)) dp)

/-- On (a,b] the cost of replacing each logarithm by log b is
controlled by two integer sums, the prime count and the sum of primes. -/
lemma blockStep (D : ℕ) {a b r : ℕ} (ap : 0 < a) (ab : a ≤ b)
    (price : (r:ℝ) ≤ (D:ℝ)*log b) :
    let P := (Finset.Ioc a b).filter Nat.Prime
    let loss := ∑ p ∈ P, (b-p)
    ((P.card*r:ℕ):ℝ) ≤ (D:ℝ) * (theta b - theta a) + ((D*loss / a + 1 : ℕ):ℝ) := by
  intro P loss
  have e : ((P.card*r:ℕ):ℝ) ≤ (D:ℝ) * (theta b - theta a) + (D:ℝ) * loss / a := by
    rw [thetaDiff a b ab]
    change _ ≤ (D:ℝ) * (∑ p ∈ P, log p) + (D:ℝ) * ((∑ p ∈ P, (b-p) : ℕ):ℝ) / a
    rw [Nat.cast_mul, ← nsmul_eq_mul, ← Finset.sum_const, Nat.cast_sum,
        Finset.mul_sum, Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨l,u⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have ar : (0:ℝ) < a := by exact_mod_cast ap
    have pr : (a:ℝ) < p := by exact_mod_cast l
    have br : (p:ℝ) ≤ b := by exact_mod_cast u
    have pp : 0 < (p:ℝ) := by linarith
    have t := Real.log_le_sub_one_of_pos (div_pos (pp.trans_le br) pp)
    rw [Real.log_div (by linarith) pp.ne'] at t
    have d : (b:ℝ)/p - 1 ≤ (b-p:ℝ)/a := by
      rw [div_sub_one pp.ne']
      exact div_le_div_of_nonneg_left (by linarith) ar pr.le
    rw [Nat.cast_sub u]
    apply price.trans
    rw [mul_div_assoc]
    linarith only [mul_le_mul_of_nonneg_left (t.trans d) (Nat.cast_nonneg (α:=ℝ) D)]
  apply e.trans
  apply add_le_add (le_refl _)
  rw [div_le_iff₀ (by exact_mod_cast ap : 0 < (a:ℝ))]
  exact_mod_cast show D*loss ≤ (D*loss/a+1)*a from
    ((Nat.div_lt_iff_lt_mul ap).mp (Nat.lt_succ_self (D*loss/a))).le

lemma prefixBound (D : ℕ) (cost : ℕ → ℕ)
    (price : ∀ m, 0 < m → (cost m:ℝ) ≤ (D:ℝ) * log m) :
    let block := fun i : ℕ =>
      let P := (Finset.Ioc (i^2) ((i+1)^2)).filter Nat.Prime
      let loss := ∑ p ∈ P, ((i+1)^2-p)
      (P.card * cost ((i+1)^2), D*loss / i^2 + 1)
    ∀ k : ℕ, 1 ≤ k →
    ((∑ i ∈ Finset.Ico 1 k, (block i).1:ℕ):ℝ) ≤ (D:ℝ)*theta (k^2:ℕ) +
      ((∑ i ∈ Finset.Ico 1 k, (block i).2:ℕ):ℝ) := by
  intro block k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self,sum_empty,Nat.cast_zero,add_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (theta_nonneg _)
  | succ i hi ih =>
    rw [Finset.sum_Ico_succ_top hi, Finset.sum_Ico_succ_top hi,Nat.cast_add,Nat.cast_add]
    have u : ((block i).1:ℝ) ≤ (D:ℝ)*(theta ((i+1)^2:ℕ) - theta (i^2:ℕ)) +
        ((block i).2:ℝ) := blockStep D (show 0 < i^2 by positivity)
          (by nlinarith) (price ((i+1)^2) (by positivity))
    linarith only [u,ih]

lemma rootRange (n : ℕ) (lo : 1500000000000 ≤ n) (hi : n ≤ 32000000000000) :
    1224000 ≤ Nat.sqrt n ∧ Nat.sqrt n ≤ 5656854 ∧ Nat.sqrt n ^ 2 ≤ n := by
  have e := Nat.sqrt_le n
  have u := Nat.lt_succ_sqrt n
  rw [Nat.succ_eq_add_one] at u
  constructor
  · by_contra! a
    have t := Nat.mul_self_le_mul_self (show n.sqrt+1 ≤ 1224000 by omega)
    omega
  constructor
  · by_contra! a
    have d := Nat.mul_self_le_mul_self (show 5656855 ≤ n.sqrt by omega)
    omega
  · rwa [sq]

lemma squarePart (squareLower : ∀ t : ℝ, 1224000 ≤ t → t ≤ 5700000 → 0.99*t ≤ theta t)
    (n : ℕ) (lo : 1500000000000 ≤ n) (hi : n ≤ 32000000000000) :
    theta n + 0.99*n.sqrt ≤ psi n := by
  have h : (1500000000000 : ℝ) ≤ n := by exact_mod_cast lo
  have g : (n:ℝ) ≤ 32000000000000 := by exact_mod_cast hi
  have np : 0 < (n:ℝ) := by linarith
  have hp : 2 ≤ (n:ℝ) := by linarith
  have l : 1224000 ≤ √(n:ℝ) := by
    nlinarith [sq_sqrt np.le,sqrt_nonneg (n:ℝ)]
  have u : √(n:ℝ) ≤ 5700000 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have k : (n.sqrt:ℝ) ≤ √(n:ℝ) := by
    have t : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast (rootRange n lo hi).2.2
    nlinarith [sq_sqrt np.le,sqrt_nonneg (n:ℝ)]
  have w : 2 ≤ log n/log 2 := by
    apply (le_div_iff₀ (by linarith [log_two_gt_d9] : 0 < log 2)).mpr
    have t := log_le_log (by norm_num : (0:ℝ) < 2^2) (show (2:ℝ)^2 ≤ n by linarith)
    rw [log_pow] at t
    push_cast at t
    exact t
  rw [psi_eq_theta_add_sum_theta hp]
  apply add_le_add (le_refl _)
  have m : 2 ∈ Finset.Icc 2 ⌊log n/log 2⌋₊ := Finset.mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by push_cast; exact w)⟩
  apply le_trans _ (Finset.single_le_sum (f:=fun r : ℕ => theta ((n:ℝ)^(1/(r:ℝ)))) (fun _ _ => theta_nonneg _) m)
  rw [Nat.cast_ofNat,← Real.sqrt_eq_rpow]
  linarith [squareLower _ l u]

theorem criterion (squareLower : ∀ t : ℝ, 1224000 ≤ t → t ≤ 5700000 → 0.99*t ≤ theta t)
    (anchors : H1) (last : H2) : ∀ n : ℕ, 1500000000000 ≤ n → n ≤ 32000000000000 →
    (if n < 2000000000000 then 40000 else if n < 5000000000000 then 250000 else 2000000) ∣ n →
    (n : ℝ) - psi n ≤ 0.86 * √(n:ℝ) := by
  intro n lo hi mesh
  obtain ⟨l,u,s⟩ := rootRange n lo hi
  let D : ℕ := 171798691840000000000
  let cost := fun m : ℕ =>
    let initial := (281474976710656*m / 2^m.log2, m.log2)
    let step := fun s : ℕ × ℕ =>
      let b := if 2 * 281474976710656^2 ≤ s.1^2 then 1 else 0
      (s.1^2 / (281474976710656 * 2^b), 2*s.2 + b)
    6931471803 * (step^[34] initial).2
  let block := fun i : ℕ =>
    let P := (Finset.Ioc (i^2) ((i+1)^2)).filter Nat.Prime
    let loss := ∑ p ∈ P, ((i+1)^2-p)
    (P.card * cost ((i+1)^2), D*loss / i^2 + 1)
  let k := Nat.sqrt n
  let a := if n < k^2+k then k^2 else k^2+k
  have ab : k^2 ≤ a := by unfold a; split <;> omega
  have an : a ≤ n := by unfold a k; split <;> omega
  have am : a ∈ ({k^2,k^2+k} : Finset ℕ) := by unfold a; split <;> simp
  have kp : 0 < k := by unfold k;omega
  have ap : 0 < a := (show 0 < k^2 by positivity).trans_le ab
  have dp : 0 < (D:ℝ) := by unfold D; norm_num
  let gain := ∑ i ∈ Finset.Ico 1 k, (block i).1
  let loss := ∑ i ∈ Finset.Ico 1 k, (block i).2
  let tail := ((Finset.Ioc (k^2) a).filter Nat.Prime).card * cost (k^2)
  let part := ((Finset.Ioc a n).filter Nat.Prime).card * cost a
  have p : ∀ m : ℕ, 0 < m → (cost m:ℝ) ≤ (D:ℝ) * log m := by
    intro m hm
    rw [show (D:ℝ) = 171798691840000000000 by unfold D; norm_num]
    exact floorLog m hm
  have g : (gain:ℝ) ≤ (D:ℝ)*theta (k^2:ℕ) + loss :=
    prefixBound D cost p k kp
  have t : (tail:ℝ) ≤ (D:ℝ)*(theta a - theta (k^2:ℕ)) :=
    countStep dp.le (by positivity) ab (p _ (by positivity))
  have y : (part:ℝ) ≤ (D:ℝ)*(theta n - theta a) := countStep dp.le ap an (p _ ap)
  have a1 : 1000 * ((D:ℝ)*a + loss) ≤ 1825*D*k + 1000*((gain:ℝ)+tail) := by
    exact_mod_cast (show 1000*(D*a+loss) ≤ 1825*D*k+1000*(gain+tail) from
      anchors k l u a am (an.trans hi))
  have e : 1000*D*n ≤ 1000*D*a + 25*D*k + 1000*part := by
    unfold part
    rw [← mul_assoc 1000]
    exact last n lo hi mesh
  have a2 : 1000*(D:ℝ)*n ≤ 1000*(D:ℝ)*a + 25*(D:ℝ)*k + 1000*(part:ℝ) := by exact_mod_cast e
  have z : (n:ℝ) - theta n ≤ 1.85*k := by
    apply le_of_mul_le_mul_left _ dp
    linear_combination a1 / 1000 + a2 / 1000 + g + t + y
  have root : (k:ℝ) ≤ √(n:ℝ) := by
    have h : (k:ℝ)^2 ≤ n := by unfold k; exact_mod_cast s
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),sqrt_nonneg (n:ℝ)]
  have q : theta n + 0.99*k ≤ psi n := squarePart squareLower n lo hi
  linarith only [z,root,q]
theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact criterion squareLower

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
