import OMAReductions.R_mo_446469_R2

-- Reduction mo-446469.R2.H2.R2 of step mo-446469.R2.H2
-- Credit: @dchaplinsky

namespace OMA.R_mo_446469_R2_H2_R2

/-!
The binary calculation proves the entire range below 2^24, with one square
base at most 117. It extends @ashikul's computation for the R1 branch.
The rest is a sieve with an exact correction for double counting.
For 7 modulo 8, the residual of any representation is 5 modulo 8:
two squares cannot be 6 or 7 modulo 8 and fourth powers are 0 or 1.
For the other residues, take the odd part before imposing the sign condition.

Keep shifts with no odd exponent at an obstructing prime up to n^(1/4).
There are at most three larger primes with odd exponent. Sign modulo 4
forces an even count, hence either zero or two. In the latter case the
smaller occurs just once and is at most √n. Count single incidences up
to √n, restoring one for each shift counted twice. No independence or
distribution assumption enters this identity.
-/

open Finset

-- The shift and odd-position mask arguments adapt @ashikul's proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-446469.R1.H1.lean#L20-L31 (via LTS Wiki)
private theorem addPowers_sound (bits e k c : ℕ)
    (h : (Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => acc ||| (bits <<< j ^ e)) c).testBit k = true) :
    ∃ j r : ℕ, j < c ∧ bits.testBit r = true ∧ k = r + j ^ e := by
  induction c with
  | zero => change (0 : ℕ).testBit k = true at h; simp at h
  | succ c ih =>
    change ((Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => acc ||| (bits <<< j ^ e)) c) ||| (bits <<< c ^ e)).testBit k = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j,r,hj,hr,e⟩ := ih h
      exact ⟨j,r,Nat.lt_succ_of_lt hj,hr,e⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      have hle : c ^ e ≤ k := of_decide_eq_true h.1
      exact ⟨c, _, Nat.lt_succ_self _, h.2, (Nat.sub_add_cancel hle).symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e34b8236d24dbdc79db6aae53a3fdc11c6303125/proofs/mo-446469.R1.H1.lean#L38-L57 (via LTS Wiki)
private theorem mask_covers (h j : ℕ) (hj : j < 2 ^ h) :
    (Nat.rec (motive := fun _ => ℕ) 1
      (fun i a => a ||| (a <<< (2 * 2^i))) h).testBit (2*j) = true := by
  induction h generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    subst j
    decide
  | succ h ih =>
    let row := Nat.rec (motive := fun _ => ℕ) 1
      (fun i a => a ||| (a <<< (2 * 2^i))) h
    change (row ||| (row <<< (2*2^h))).testBit (2*j) = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases hj' : j < 2 ^ h
    · exact Or.inl (ih j hj')
    · right
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
      rw [Nat.pow_succ] at hj
      refine ⟨decide_eq_true (by omega), ?_⟩
      rw [show 2*j - 2*2^h = 2*(j-2^h) by omega]
      exact ih _ (by omega)

/-- Balanced tree of square masks. At offset i we only store the
    differences (i+r)² - i², so each level takes roughly the same space. -/
private theorem squareMask (h i k : ℕ)
    (hk : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun d row l => let j := l + 2^d; row l ||| (row j <<< (j^2-l^2))) h i).testBit k = true) :
    ∃ y : ℕ, i^2 + k = y^2 := by
  induction h generalizing i k with
  | zero =>
    change (1 : ℕ).testBit k = true at hk
    cases k with
    | zero => exact ⟨i,rfl⟩
    | succ k =>
      have h := Nat.testBit_lt_two_pow (x := 1) (Nat.one_lt_two_pow (by omega : k+1 ≠ 0))
      simp_all
  | succ h ih =>
    let row := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun d row l => let j := l + 2^d; row l ||| (row j <<< (j^2-l^2))) h
    change (row i ||| (row (i+2^h) <<< ((i+2^h)^2-i^2))).testBit k = true at hk
    rw [Nat.testBit_or, Bool.or_eq_true] at hk
    rcases hk with h₁ | h₂
    · exact ih i k h₁
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h₂
      obtain ⟨y,hy⟩ := ih _ _ h₂.2
      have hle : (i+2^h)^2-i^2 ≤ k := of_decide_eq_true h₂.1
      have ht : i^2 ≤ (i+2^h)^2 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
      exact ⟨y,by omega⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem intervalBits :
    let squares := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun d row l => let j := l + 2^d; row l ||| (row j <<< (j^2-l^2))) 12 0
    let shift (b e : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => acc ||| (b <<< j ^ e))
    let mask := Nat.rec (motive := fun _ => ℕ) 1
      (fun i a => a ||| (a <<< (2 * 2^i))) 23
    ((shift ((shift ((shift squares 4 64) &&& ((1 <<< 16777817)-1)) 4 64) &&& ((1 <<< 16777817)-1)) 2 118 >>> 601) &&& mask) = mask := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem shortSquare {n : ℕ} (h : 599 < n) (hu : n < 16777216) (ho : Odd n) :
    ∃ x y z t : ℕ, x ≤ 117 ∧ n = x^2+y^2+z^4+t^4 := by
  let squares := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
      (fun d row l => let j := l + 2^d; row l ||| (row j <<< (j^2-l^2))) 12 0
  let shift (b e : ℕ) := Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => acc ||| (b <<< j ^ e))
  obtain ⟨a,rfl⟩ := ho
  have hj : a-300 < 2^23 := by omega
  have hb := congrArg (fun b : ℕ => b.testBit (2*(a-300))) intervalBits
  simp only [Nat.testBit_and, mask_covers 23 _ hj, Bool.and_true, Nat.testBit_shiftRight] at hb
  obtain ⟨x, _, hx, hr, h₁⟩ := addPowers_sound ((shift ((shift squares 4 64) &&& ((1 <<< 16777817)-1)) 4 64) &&& ((1 <<< 16777817)-1)) 2 _ 118 hb
  rw [Nat.testBit_and, Bool.and_eq_true] at hr
  obtain ⟨t, _, _, hs, h₂⟩ := addPowers_sound ((shift squares 4 64) &&& ((1 <<< 16777817)-1)) 4 _ 64 hr.1
  rw [Nat.testBit_and, Bool.and_eq_true] at hs
  obtain ⟨z, k, _, hk, h₃⟩ := addPowers_sound squares 4 _ 64 hs.1
  obtain ⟨y,hy⟩ := squareMask 12 0 _ hk
  exact ⟨x,y,z,t,by omega,by omega⟩

set_option maxHeartbeats 2400000 in
theorem test (n : ℕ) (f : ℕ → ℕ) (bound : ∀ r, f r ≤ r)
    (same : ∀ r : ℕ,
      ((f r).primeFactors.filter (fun p => p%4 = 3 ∧ Odd ((f r).factorization p))) =
      (r.primeFactors.filter (fun p => p%4 = 3 ∧ Odd (r.factorization p)))) :
    let R (n : ℕ) (i : ℕ × ℕ) : ℕ := n - i.1^4 - i.2^4
    let U (n : ℕ) (i : ℕ × ℕ) : ℕ := f (R n i)
    let bad (u : ℕ) : Finset ℕ :=
      u.primeFactors.filter (fun p => p%4 = 3 ∧ Odd (u.factorization p))
    let S (n : ℕ) : Finset (ℕ × ℕ) :=
      ((range (n+1)).product (range (n+1))).filter
        (fun i => 0 < R n i ∧ U n i % 4 = 1 ∧ ∀ p ∈ bad (U n i), n < p^4)
    let J (n : ℕ) (i : ℕ × ℕ) : ℕ :=
      ((U n i).primeFactors.filter (fun p =>
        p%4 = 3 ∧ n < p^4 ∧ p^2 ≤ n ∧ ¬ p^2 ∣ U n i)).card
    (S n).card + ((S n).filter (fun i => J n i = 2)).card > ∑ i ∈ S n, J n i →
    ∃ x y z t : ℕ, n = x^2 + y^2 + z^4 + t^4 := by
  intro R U bad S J ht
  have squares {r : ℕ} : (∃ x y : ℕ, r = x^2 + y^2) ↔ bad r = ∅ := by
    rw [Nat.eq_sq_add_sq_iff]
    constructor
    · intro test
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨mem, cls, odd⟩ := mem_filter.mp hp
      have e := test p mem cls
      rw [← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors mem)] at e
      exact (Nat.not_even_iff_odd.mpr odd) e
    · intro empty p mem cls
      rw [← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors mem)]
      by_contra nev
      have inc : p ∈ bad r := mem_filter.mpr ⟨mem, cls, Nat.not_even_iff_odd.mp nev⟩
      rw [empty] at inc
      exact notMem_empty _ inc

  have local_sign (p e : ℕ) (hp : ¬ 2 ∣ p) :
      p^e ≡ (if p%4 = 3 ∧ Odd e then 3 else 1) [MOD 4] := by
    by_cases h : p%4 = 3
    · have c : p ≡ 3 [MOD 4] := by unfold Nat.ModEq; omega
      have sq : p^2 ≡ 1 [MOD 4] := (c.pow 2).trans (by decide)
      by_cases o : Odd e
      · rw [if_pos ⟨h, o⟩]
        obtain ⟨j, rfl⟩ := o
        rw [pow_succ, pow_mul]
        simpa only [one_pow, one_mul] using (sq.pow j).mul c
      · rw [if_neg (fun a => o a.2)]
        obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp o
        rw [← two_mul, pow_mul]
        simpa only [one_pow] using sq.pow j
    · have c : p ≡ 1 [MOD 4] := by unfold Nat.ModEq; omega
      rw [if_neg (fun a => h a.1)]
      simpa only [one_pow] using c.pow e

  /- Each prime power contributes either 1 or 3 modulo four. -/
  have sign {u : ℕ} (hu : 0 < u) (odd : ¬ 2 ∣ u) :
      u ≡ 3^(bad u).card [MOD 4] := by
    calc
      u = ∏ p ∈ u.primeFactors, p ^ u.factorization p :=
        Nat.prod_primeFactors_pow_factorization hu.ne'
      _ ≡ (∏ p ∈ u.primeFactors, if p%4 = 3 ∧ Odd (u.factorization p) then 3 else 1) [MOD 4] :=
        Nat.ModEq.prod fun p hp => local_sign p _ fun d => odd (d.trans (Nat.dvd_of_mem_primeFactors hp))
      _ = _ := by rw [← prod_filter, prod_const]

  have parity {u : ℕ} (h : u%4 = 1) : Even (bad u).card := by
    have t := sign (by omega : 0 < u) (by omega)
    by_contra nev
    obtain ⟨j, eq⟩ := Nat.not_even_iff_odd.mp nev
    rw [eq, pow_succ, pow_mul] at t
    have three := t.trans (((by decide : 3^2 ≡ 1 [MOD 4]).pow j).mul_right 3)
    rw [one_pow, one_mul] at three
    unfold Nat.ModEq at three
    omega

  have min_power {u p : ℕ} (hu : 0 < u) (least : ∀ q ∈ bad u, p ≤ q) :
      p^(bad u).card ≤ u := by
    have div : (∏ q ∈ bad u, q) ∣ u :=
      (prod_dvd_prod_of_subset _ u.primeFactors (fun q => q) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd u)
    calc
      _ = ∏ _q ∈ bad u, p := (prod_const _).symm
      _ ≤ ∏ q ∈ bad u, q := prod_le_prod (fun _ _ => Nat.zero_le _) least
      _ ≤ u := Nat.le_of_dvd hu div

  /- If any obstructions remain, there are exactly two. The smaller occurs once. -/
  have least_bad {n u : ℕ} (le : u ≤ n) (cls : u%4 = 1)
      (sift : ∀ p ∈ bad u, n < p^4) (ne : (bad u).Nonempty) :
      (bad u).card = 2 ∧ ∃ p ∈ bad u, p^2 ≤ n ∧ ¬ p^2 ∣ u := by
    let p := (bad u).min' ne
    have mem : p ∈ bad u := min'_mem _ _
    have least (q : ℕ) (hq : q ∈ bad u) : p ≤ q := min'_le _ _ hq
    have hu : 0 < u := by omega
    have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp mem).1
    have lower := (min_power hu least).trans le
    have small : (bad u).card < 4 := by
      by_contra! h
      exact (sift p mem).not_ge ((Nat.pow_le_pow_right pp.pos h).trans lower)
    have size : (bad u).card = 2 := by
      have := card_pos.mpr ne
      obtain ⟨j, eq⟩ := parity cls
      omega
    rw [size] at lower
    refine ⟨size, p, mem, lower, ?_⟩
    intro sq
    have other : ∃ q ∈ bad u, p ≠ q := by
      by_contra no
      push Not at no
      have : (bad u).card ≤ 1 := card_le_one.mpr fun a ha b hb => (no a ha).symm.trans (no b hb)
      omega
    obtain ⟨q, hq, diff⟩ := other
    have mq := (mem_filter.mp hq).1
    have cop := (Nat.coprime_primes pp (Nat.prime_of_mem_primeFactors mq)).mpr diff
    have cube : p^3 ∣ u := by
      have := (pp.pow_dvd_iff_le_factorization hu.ne').mp sq
      obtain ⟨j, eq⟩ := (mem_filter.mp mem).2.2
      exact (pp.pow_dvd_iff_le_factorization hu.ne').mpr (by omega)
    have div : p^3*q ∣ u := (cop.pow_left _).mul_dvd_of_dvd_of_dvd cube
      (Nat.dvd_of_mem_primeFactors mq)
    apply (sift p mem).not_ge
    calc
      p^4 = p^3*p := pow_succ _ _
      _ ≤ p^3*q := Nat.mul_le_mul_left _ (least q hq)
      _ ≤ u := Nat.le_of_dvd hu div
      _ ≤ n := le

  have incidence {n : ℕ} {i : ℕ × ℕ} (hi : i ∈ S n) :
      J n i ≤ 2 ∧ (J n i = 0 ↔ bad (R n i) = ∅) := by
    obtain ⟨_, _, cls, sift⟩ := mem_filter.mp hi
    let u := U n i
    have pos : 0 < u := by change u % 4 = 1 at cls; omega
    have le : u ≤ n := (bound (R n i)).trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _))
    let F := u.primeFactors.filter (fun p =>
      p%4 = 3 ∧ n < p^4 ∧ p^2 ≤ n ∧ ¬ p^2 ∣ u)
    have sub : F ⊆ bad u := by
      intro p hp
      obtain ⟨mem, h, _, _, nsq⟩ := mem_filter.mp hp
      have prime := Nat.prime_of_mem_primeFactors mem
      have one := (prime.dvd_iff_one_le_factorization pos.ne').mp (Nat.dvd_of_mem_primeFactors mem)
      rw [prime.pow_dvd_iff_le_factorization pos.ne'] at nsq
      exact mem_filter.mpr ⟨mem, h, ⟨0, by omega⟩⟩
    rw [← show bad (U n i) = bad (R n i) from same _]
    change F.card ≤ 2 ∧ (F.card = 0 ↔ bad u = ∅)
    rcases (bad u).eq_empty_or_nonempty with emp | ne
    · have eq : F = ∅ := subset_empty.mp (emp ▸ sub)
      simp [eq, emp]
    · obtain ⟨size, p, mem, lo, nsq⟩ := least_bad le cls sift ne
      have inc : p ∈ F := mem_filter.mpr ⟨(mem_filter.mp mem).1, (mem_filter.mp mem).2.1,
        sift p mem, lo, nsq⟩
      exact ⟨(card_le_card sub).trans_eq size,
        iff_of_false (ne_of_gt (card_pos.mpr ⟨p, inc⟩)) ne.ne_empty⟩

  /- Subtract one per incidence, then restore one for each pair counted twice. -/
  have count (n : ℕ) :
      (S n).card + ((S n).filter (fun i => J n i = 2)).card =
      (∑ i ∈ S n, J n i) + ((S n).filter (fun i => J n i = 0)).card := by
    have eq :
        (∑ i ∈ S n, (1 + if J n i = 2 then 1 else 0)) =
        (∑ i ∈ S n, (J n i + if J n i = 0 then 1 else 0)) := by
      refine sum_congr rfl fun i hi => ?_
      have := (incidence hi).1
      split_ifs <;> omega
    simpa [sum_add_distrib] using eq
  rw [count, gt_iff_lt, lt_add_iff_pos_right, card_pos] at ht
  obtain ⟨i,hi⟩ := ht
  obtain ⟨member,zero⟩ := mem_filter.mp hi
  obtain ⟨x, y, eq⟩ := squares.mpr ((incidence member).2.mp zero)
  have hr := (mem_filter.mp member).2.1
  refine ⟨x,y,i.1,i.2,?_⟩
  unfold R at eq hr
  omega

def H1 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → Odd n → n % 8 = 7 →
    (¬ ∃ p m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧
      (n = p * m ^ 2 ∨ n = p * m ^ 2 + 2)) →
    let R (n : ℕ) (i : ℕ × ℕ) : ℕ := n - i.1^4 - i.2^4
    let bad (u : ℕ) : Finset ℕ :=
      u.primeFactors.filter (fun p => p%4 = 3 ∧ Odd (u.factorization p))
    let S (n : ℕ) : Finset (ℕ × ℕ) :=
      ((range (n+1)).product (range (n+1))).filter
        (fun i => 0 < R n i ∧ R n i % 4 = 1 ∧ ∀ p ∈ bad (R n i), n < p^4)
    let J (n : ℕ) (i : ℕ × ℕ) : ℕ :=
      ((R n i).primeFactors.filter (fun p =>
        p%4 = 3 ∧ n < p^4 ∧ p^2 ≤ n ∧ ¬ p^2 ∣ R n i)).card
    (S n).card + ((S n).filter (fun i => J n i = 2)).card > ∑ i ∈ S n, J n i

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → Odd n → n % 8 ≠ 7 →
    (¬ ∃ p m : ℕ, p.Prime ∧ p % 4 = 1 ∧ Odd m ∧
      (n = p * m ^ 2 ∨ n = p * m ^ 2 + 2)) →
    let R (n : ℕ) (i : ℕ × ℕ) : ℕ := n - i.1^4 - i.2^4
    let U (n : ℕ) (i : ℕ × ℕ) : ℕ := R n i / 2^((R n i).factorization 2)
    let bad (u : ℕ) : Finset ℕ :=
      u.primeFactors.filter (fun p => p%4 = 3 ∧ Odd (u.factorization p))
    let S (n : ℕ) : Finset (ℕ × ℕ) :=
      ((range (n+1)).product (range (n+1))).filter
        (fun i => 0 < R n i ∧ U n i % 4 = 1 ∧ ∀ p ∈ bad (U n i), n < p^4)
    let J (n : ℕ) (i : ℕ × ℕ) : ℕ :=
      ((U n i).primeFactors.filter (fun p =>
        p%4 = 3 ∧ n < p^4 ∧ p^2 ≤ n ∧ ¬ p^2 ∣ U n i)).card
    (S n).card + ((S n).filter (fun i => J n i = 2)).card > ∑ i ∈ S n, J n i

theorem main : H1 → H2 → OMA.R_mo_446469_R2.H2 := by
  intro h1 h2 n lower ho avoid
  by_cases small : n < 16777216
  · obtain ⟨x,y,z,t,_,eq⟩ := shortSquare lower small ho
    exact ⟨x,y,z,t,eq⟩
  by_cases cls : n % 8 = 7
  · exact test n (fun r => r) (fun _ => le_rfl) (fun _ => rfl)
      (h1 n (le_of_not_gt small) ho cls avoid)
  · refine test n (fun r => r / 2^(r.factorization 2)) (fun r => Nat.ordCompl_le r 2) ?_
      (h2 n (le_of_not_gt small) ho cls avoid)
    intro r
    ext p
    by_cases h : p = 2
    · subst p
      simp
    simp only [mem_filter, ← Nat.support_factorization, Finsupp.mem_support_iff,
      Nat.factorization_ordCompl, Finsupp.erase_ne h]

end OMA.R_mo_446469_R2_H2_R2
