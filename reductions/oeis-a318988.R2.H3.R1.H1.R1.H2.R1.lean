import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1
-- Credit: @AvPrince26
-- Source: https://oeis.org/A318988
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/374269
-- Reuse: https://github.com/lefttosolve2/open-math-agents/pull/376680
-- Only the largest odd prime may escape a fixed list. From 4096 on,
-- bound the opposite linear factor using the other 21 primes alone.
-- Otherwise combine the two even factors to bound the smaller support.
-- The resulting finite exclusion and the larger supports remain open.

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1 (exchange even_bound)

-- Keep i symbolic in the bound so the kernel need not expand a huge power.
def H1 : Prop :=
  ∀ i : ℕ, i = 2^37 → ∀ k : ℕ, 1268393623316648 ≤ k → k+4 ≤ (2^186)^i →
    k%4 = 0 → k%3 ≠ 1 →
    let y := (k+1)*(k+3)/3
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i/3 else i)
    y.primeFactors.card = 22 → 3 ∣ y →
    (∃ r ∈ y.primeFactors, (∀ q ∈ y.primeFactors, q ≤ r) ∧
      (∀ q ∈ y.primeFactors.erase r, q ≤ 239) ∧
      (4096 ≤ r → ∀ q ∈ y.primeFactors.erase r, q ≤ 113)) →
    F (k+4) = F (k+1) → F (k+3) ≠ F k

def H2 : Prop :=
  ∀ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) → (∀ q ∈ Q, q.Prime) →
    Disjoint P Q → 2 ∈ P → 23 ≤ Q.card →
    (3 ∉ Q → 140 ≤ Q.card) →
    ∀ d : ℕ, (d = 1 ∨ d = 3) → (d = 3 → 3 ∉ Q) →
    let A := ∏ p ∈ P, p
    let B := ∏ q ∈ Q, q
    let T := ∏ p ∈ P, (p-1)
    let V := ∏ q ∈ Q, (q-1)
    let g := Nat.gcd T (2*V)
    B*T = 2*A*V + d*g →
    let x := A*((2*V)/g)
    let y := B*(T/g)
    x.primeFactors = P → y.primeFactors = Q → 32 ∣ x →
    let k := Nat.sqrt ((if d = 3 then y else 3*y)+1) - 2
    let F := fun i : ℕ => Nat.totient (if 3 ∣ i then i/3 else i)
    1268393623316648 ≤ k → k % 4 = 0 →
    d = (if k%3 = 1 then 3 else 1) →
    k*(k+4) = (if d = 3 then x else 3*x) → F (k+3) ≠ F k

lemma even_pred {S : Finset ℕ} (h : ∀ q ∈ S, q.Prime ∧ 2 < q) :
    2^S.card ∣ ∏ q ∈ S, (q-1) := by
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro q hq
  obtain ⟨pq,big⟩ := h q hq
  have odd : ¬ 2 ∣ q := by
    intro d
    rcases (Nat.dvd_prime pq).mp d with e | e <;> omega
  omega

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
lemma second_cap {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q ∧ 2 < q)
    (hc : Q.card = 22) (hd : 4*(∏ q ∈ Q, (q-1)) < ∏ q ∈ Q, q)
    {r : ℕ} (hr : r ∈ Q) (top : ∀ q ∈ Q, q ≤ r) :
    ∀ q ∈ Q.erase r, q ≤ 239 ∧ (4096 ≤ r → q ≤ 113) := by
  intro q hm
  obtain ⟨ne,hqQ⟩ := mem_erase.mp hm
  have lt : q < r := lt_of_le_of_ne (top q hqQ) ne
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  let U := (Q.erase r).erase q
  have u : U.card = 20 := by
    unfold U
    rw [card_erase_of_mem hm, card_erase_of_mem hr, hc]
  have v := exchange (fun p => p) (fun p => p-1) U S
    (by rw [u]; decide) (fun p _ => Nat.sub_le _ _) (by
      intro p hp hn s hs _
      have ps := hq p (mem_of_mem_erase (mem_of_mem_erase hp))
      have pl : 73 < p := by
        by_contra! le
        have test : ∀ z : Fin 74, z.val.Prime → 2 < z.val → z.val ∈ S := by decide
        exact hn (test ⟨p, by omega⟩ ps.1 ps.2)
      have sl : 0 < s ∧ s ≤ 73 := by simp [S] at hs; omega
      have eq : p*(s-1)+p = (p-1)*s+s := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (s-1).succ = s by omega, show (p-1).succ = p by omega]
      omega)
  let A := ∏ p ∈ S, p
  let B := ∏ p ∈ S, (p-1)
  have cut {a b : ℕ} (ar : a ≤ r) (bq : b ≤ q) (ba : 1 < a) (bb : 1 < b)
      (num : a*b*A ≤ 4*(a-1)*(b-1)*B) : False := by
    have comp {c d : ℕ} (le : c ≤ d) (pos : 1 < c) : d*(c-1) ≤ (d-1)*c := by
      have e : d*(c-1)+d = (d-1)*c+c := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (c-1).succ = c by omega, show (d-1).succ = d by omega]
      omega
    have t := Nat.mul_le_mul_right A (Nat.mul_le_mul (comp ar ba) (comp bq bb))
    have w := Nat.mul_le_mul_left ((r-1)*(q-1)) num
    have gain : r*q*A ≤ 4*(r-1)*(q-1)*B := by
      apply Nat.le_of_mul_le_mul_right _
        (Nat.mul_pos (Nat.sub_pos_of_lt ba) (Nat.sub_pos_of_lt bb))
      nlinarith only [t,w]
    rw [← mul_prod_erase Q (fun p => p) hr, ← mul_prod_erase Q (fun p => p-1) hr,
        ← mul_prod_erase (Q.erase r) (fun p => p) hm,
        ← mul_prod_erase (Q.erase r) (fun p => p-1) hm] at hd
    apply (not_le_of_gt hd)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < B by decide)
    refine le_trans (b := r*q*((∏ p ∈ U, (p-1))*A)) ?_ ?_
    · simpa only [A, B, U, mul_comm, mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (r*q) v
    · simpa only [A, B, U, mul_comm, mul_assoc, mul_left_comm] using
        Nat.mul_le_mul_left (∏ p ∈ U, (p-1)) gain
  constructor
  · by_contra! hi
    exact cut (a := 241) (b := 240) (by omega) hi (by decide) (by decide) (by decide)
  · intro big
    by_contra! hi
    have lq : 127 ≤ q := by
      by_contra! low
      have test : ∀ i : Fin 127, i.val.Prime → i.val ≤ 113 := by decide
      exact (not_le_of_gt hi) (test ⟨q,low⟩ (hq q hqQ).1)
    exact cut big lq (by decide) (by decide) (by decide)

-- Two primes from 89 onwards would already make the Euler ratio too large.
set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
lemma one_large {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q ∧ 2 < q ∧ q ≤ 113)
    (hc : Q.card = 21) (hd : 4095*(∏ q ∈ Q, (q-1)) < 1024*∏ q ∈ Q, q)
    {r : ℕ} (hr : r ∈ Q) (top : ∀ q ∈ Q, q ≤ r) :
    ∀ q ∈ Q.erase r, q ≤ 83 := by
  intro q hm
  obtain ⟨ne,hqQ⟩ := mem_erase.mp hm
  have lt : q < r := lt_of_le_of_ne (top q hqQ) ne
  by_contra! hi
  have gap : ∀ z : Fin 97, z.val.Prime → 83 < z.val → z.val = 89 := by decide
  have lq : 89 ≤ q := by
    by_contra! e
    have := gap ⟨q, by omega⟩ (hq q hqQ).1 hi
    change q = 89 at this
    omega
  have lr : 97 ≤ r := by
    by_contra! e
    have := gap ⟨r,e⟩ (hq r hr).1 (by simpa using hi.trans lt)
    change r = 89 at this
    omega
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71}
  let U := (Q.erase r).erase q
  have u : U.card = 19 := by
    unfold U
    rw [card_erase_of_mem hm, card_erase_of_mem hr, hc]
  have v := exchange (fun p => p) (fun p => p-1) U S
    (by rw [u]; decide) (fun p _ => Nat.sub_le _ _) (by
      intro p hp hn s hs _
      have ps := hq p (mem_of_mem_erase (mem_of_mem_erase hp))
      have pl : 71 < p := by
        by_contra! le
        have test : ∀ z : Fin 72, z.val.Prime → 2 < z.val → z.val ∈ S := by decide
        exact hn (test ⟨p, by omega⟩ ps.1 ps.2.1)
      have sl : 0 < s ∧ s ≤ 71 := by simp [S] at hs; omega
      have eq : p*(s-1)+p = (p-1)*s+s := by
        rw [← Nat.mul_succ, ← Nat.succ_mul,
          show (s-1).succ = s by omega, show (p-1).succ = p by omega]
      omega)
  let A := ∏ p ∈ S, p
  let B := ∏ p ∈ S, (p-1)
  have gain : 1024*(r*q*A) ≤ 4095*(r-1)*(q-1)*B := by
    have num : 1024*(97*89*A) ≤ 4095*96*88*B := by decide
    have t := Nat.mul_le_mul (show r*96 ≤ (r-1)*97 by omega)
      (show q*88 ≤ (q-1)*89 by omega)
    have t' := Nat.mul_le_mul_right A t
    have t'' := Nat.mul_le_mul_left ((r-1)*(q-1)) num
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 96*88 by decide)
    nlinarith only [t', t'']
  rw [← mul_prod_erase Q (fun p => p) hr, ← mul_prod_erase Q (fun p => p-1) hr,
      ← mul_prod_erase (Q.erase r) (fun p => p) hm,
      ← mul_prod_erase (Q.erase r) (fun p => p-1) hm] at hd
  apply (not_le_of_gt hd)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B by decide)
  refine le_trans (b := 1024*(r*q*((∏ p ∈ U, (p-1))*A))) ?_ ?_
  · simpa only [A, B, U, mul_comm, mul_assoc, mul_left_comm] using
      Nat.mul_le_mul_left (1024*(r*q)) v
  · simpa only [A, B, U, mul_comm, mul_assoc, mul_left_comm] using
      Nat.mul_le_mul_left (∏ p ∈ U, (p-1)) gain

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2048 in
lemma tail_cap {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q ∧ 2 < q ∧ q ≤ 113)
    (hc : Q.card = 21) (hd : 4095*(∏ q ∈ Q, (q-1)) < 1024*∏ q ∈ Q, q) :
    ¬ 2^39 ∣ ∏ q ∈ Q, (q-1) := by
  have ne : Q.Nonempty := card_pos.mp (by omega)
  let r := Q.max' ne
  have hr : r ∈ Q := max'_mem Q ne
  have upper := one_large hq hc hd hr (fun p hp => le_max' Q p hp)
  let S : Finset ℕ := {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83}
  have sub : Q.erase r ⊆ S := by
    intro p hp
    have test : ∀ z : Fin 84, z.val.Prime → 2 < z.val → z.val ∈ S := by decide
    have pp := hq p (mem_of_mem_erase hp)
    exact test ⟨p,Nat.lt_succ_of_le (upper p hp)⟩ pp.1 pp.2.1
  have div : 4 ∣ ∏ p ∈ S \ Q.erase r, (p-1) := by
    have sc : (S \ Q.erase r).card = 2 := by
      rw [card_sdiff_of_subset sub, card_erase_of_mem hr, hc]
      decide
    have test : ∀ p ∈ S, Nat.Prime p ∧ 2 < p := by decide
    simpa only [sc, show (2:ℕ)^2 = 4 by decide] using even_pred (S := S \ Q.erase r)
      (fun p hp => test p (mem_sdiff.mp hp).1)
  have no : ∀ z : Fin 114, z.val.Prime →
      ¬ 2^41 ∣ (z.val-1)*(∏ p ∈ S, (p-1)) := by decide
  intro yes
  apply no ⟨r, Nat.lt_succ_of_le (hq r hr).2.2⟩ (hq r hr).1
  change 2^41 ∣ (r-1)*(∏ p ∈ S, (p-1))
  rw [← Finset.prod_sdiff sub, mul_left_comm, mul_prod_erase Q (fun p => p-1) hr]
  rw [show (2:ℕ)^41 = 4*2^39 by decide]
  exact Nat.mul_dvd_mul div yes

lemma split_dvd {a b k n : ℕ} (h : 2^(k+n) ∣ a*b) (ha : ¬ 2^(k+1) ∣ a) :
    2^n ∣ b := by
  induction k generalizing a with
  | zero =>
    rw [zero_add] at h
    have cp : Nat.Coprime 2 a := Nat.prime_two.coprime_iff_not_dvd.mpr (by simpa using ha)
    exact (cp.pow_left n).dvd_of_dvd_mul_left h
  | succ k ih =>
    by_cases two : 2 ∣ a
    · obtain ⟨w,rfl⟩ := two
      rw [Nat.succ_add,pow_succ',Nat.mul_assoc] at h
      refine ih (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h) ?_
      intro bad
      apply ha
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 2 bad
    · have cp := Nat.prime_two.coprime_iff_not_dvd.mpr two
      exact (pow_dvd_pow (2:ℕ) (Nat.le_add_left n (k+1))).trans
        ((cp.pow_left _).dvd_of_dvd_mul_left h)

lemma peel {U : Finset ℕ} {n b : ℕ} (u : ∀ q ∈ U, ¬ 8 ∣ q-1)
    (div : 2^(2*U.card+n) ∣ (∏ q ∈ U, (q-1))*b) : 2^n ∣ b := by
  induction U using Finset.induction_on with
  | empty => simpa using div
  | @insert p S hp ih =>
    rw [prod_insert hp,card_insert_of_notMem hp,mul_assoc,
        show 2*(S.card+1)+n = 2+(2*S.card+n) by omega] at div
    exact ih (fun q h => u q (mem_insert_of_mem h))
      (split_dvd div (u p (mem_insert_self _ _)))

-- It suffices to inspect the nine possible primes congruent to 1 modulo 8.
set_option maxRecDepth 2048 in
lemma broad_cap {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q ∧ 2 < q ∧ q ≤ 239)
    (hc : Q.card = 21) : ¬ 2^61 ∣ ∏ q ∈ Q, (q-1) := by
  let S : Finset ℕ := {17,41,73,89,97,113,137,193,233}
  let A := Q ∩ S
  have aq : A ⊆ Q := inter_subset_left
  have asub : A ⊆ S := inter_subset_right
  have rest : ∀ q ∈ Q \ A, ¬ 8 ∣ q-1 := by
    intro q hq' h
    obtain ⟨pq,big,le⟩ := hq q (mem_sdiff.mp hq').1
    have test : ∀ i : Fin 30, (8*i.val+1).Prime → 8*i.val+1 ∈ S := by decide
    obtain ⟨m,hm⟩ := h
    have e : 8*m+1 = q := by omega
    apply (mem_sdiff.mp hq').2
    exact mem_inter.mpr ⟨(mem_sdiff.mp hq').1, e ▸ test ⟨m,by omega⟩ (by change Nat.Prime (8*m+1); rwa [e])⟩
  intro d
  rw [← prod_sdiff aq,show 61 = 2*(Q \ A).card+(19+2*A.card) by
    rw [card_sdiff_of_subset aq,hc]; have := card_le_card aq; omega] at d
  have dv := peel rest d
  have extra : 2^(2*(S \ A).card) ∣ ∏ p ∈ S \ A, (p-1) := by
    rw [pow_mul,← Finset.prod_const]
    have test : ∀ p ∈ S, 2^2 ∣ p-1 := by decide
    apply Finset.prod_dvd_prod_of_dvd
    exact fun p hp => test p (mem_sdiff.mp hp).1
  apply (show ¬ 2^37 ∣ ∏ p ∈ S, (p-1) by decide)
  rw [← prod_sdiff asub,show 37 = 2*(S \ A).card+(19+2*A.card) by
    rw [card_sdiff_of_subset asub]
    have := card_le_card asub
    have sz : S.card = 9 := by decide
    omega, pow_add]
  exact Nat.mul_dvd_mul extra dv

-- A product of m omitted factors, all at least z, loses at most m/z
-- of its size on replacing each factor by its predecessor.
lemma loss {W : Finset ℕ} {z : ℕ} (pz : 0 < z) (low : ∀ p ∈ W, z ≤ p) :
    z*(∏ p ∈ W, p) ≤ z*(∏ p ∈ W, (p-1)) + W.card*(∏ p ∈ W, p) := by
  induction W using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have le := low p (mem_insert_self _ _)
    have prev := ih (fun q h => low q (mem_insert_of_mem h))
    have step (x : ℕ) : (p-1)*x+x = p*x := by
      rw [← Nat.succ_mul, show (p-1).succ = p by omega]
    rw [prod_insert hp, prod_insert hp, card_insert_of_notMem hp]
    nlinarith only [Nat.mul_le_mul_left (p-1) prev,
      Nat.mul_le_mul_right (∏ q ∈ S, q) le, step (z*(∏ q ∈ S, q)),
      step (S.card*(∏ q ∈ S, q)), Nat.zero_le (S.card*(∏ q ∈ S, q))]

lemma strict_loss {W : Finset ℕ} (hw : ∀ p ∈ W, 0 < p) (ne : W.Nonempty) :
    (∏ p ∈ W, (p-1)) < ∏ p ∈ W, p := by
  obtain ⟨p,hp⟩ := ne
  have pos : 0 < ∏ q ∈ W.erase p, q :=
    Finset.prod_pos fun q hq => hw q (mem_of_mem_erase hq)
  rw [← mul_prod_erase W (fun q => q-1) hp, ← mul_prod_erase W (fun q => q) hp]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (p-1)
    (show (∏ q ∈ W.erase p, (q-1)) ≤ ∏ q ∈ W.erase p, q from
      Finset.prod_le_prod' fun q _ => Nat.sub_le q 1))
    (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (hw p hp) (by decide)) pos)

-- The affine error is at most 3 but each even factor is a multiple of 4.
lemma next_bound {L R G H m z u : ℕ} (pu : 2 ≤ u)
    (pr : 0 < R) (pz : 0 < z) (zh : z ≤ H) (lt : G < H)
    (cost : z*H ≤ z*G+m*H)
    (low : 2*u*(R*H) ≤ 2*u*(L*G)+3*R)
    (high : 2*u*(L*G) ≤ 2*u*(R*H)+3*R) :
    z ≤ (m+1)*L := by
  have step : 3*R < 2*u*R :=
    Nat.mul_lt_mul_of_pos_right (by omega) pr
  have large : R < L := by
    by_contra! h
    nlinarith only [step,low,Nat.mul_le_mul_left (2*u*G) h,
      Nat.mul_le_mul_left (2*u*R) (show G+1 ≤ H from lt)]
  have up : L*G < R*H+R := by
    by_contra! h
    nlinarith only [high,step,Nat.mul_le_mul_left (2*u) h]
  by_contra! bad
  have ds := Nat.mul_le_mul_left (z*H) (show R+1 ≤ L from large)
  nlinarith only [Nat.mul_lt_mul_of_pos_left up pz, Nat.mul_le_mul_left L cost,
    ds, Nat.mul_le_mul zh large.le, Nat.mul_le_mul_right H bad.le]

lemma extend {W : Finset ℕ} {u B V O : ℕ}
    (hw : ∀ p ∈ W, 2 < p) (hc : W.card ≤ 37)
    (pu : 2 ≤ u) (pv : 0 < V)
    (eq : B*(u*(∏ p ∈ W, (p-1))) = V*O)
    (lo : 2*u*(∏ p ∈ W, p) ≤ O+3) (hi : O ≤ 2*u*(∏ p ∈ W, p)+3)
    {X : Finset ℕ} (sub : X ⊆ W) (small : X.card < W.card) :
    ∃ z ∈ W \ X, z ≤ (38*B)*(∏ p ∈ X, p) := by
  let S := W \ X
  have n : S.card ≤ 37 := (card_le_card sdiff_subset).trans hc
  have ne : S.Nonempty := by
    apply card_pos.mp
    unfold S
    rw [card_sdiff_of_subset sub]
    omega
  let z := S.min' ne
  have hz : z ∈ S := min'_mem S ne
  have pz : 0 < z := lt_trans (by decide) (hw z (mem_sdiff.mp hz).1)
  have ps : ∀ p ∈ S, 0 < p :=
    fun p h => lt_trans (by decide) (hw p (mem_sdiff.mp h).1)
  let A := ∏ p ∈ X, p
  let T := ∏ p ∈ X, (p-1)
  let H := ∏ p ∈ S, p
  let G := ∏ p ∈ S, (p-1)
  have pos : 0 < A := Finset.prod_pos fun p h => lt_trans (by decide) (hw p (sub h))
  have ge : V ≤ V*A := by simpa using Nat.mul_le_mul_left V (show 1 ≤ A from pos)
  have dl : z ≤ H := Nat.le_of_dvd (Finset.prod_pos ps)
    (Finset.dvd_prod_of_mem (fun p => p) hz)
  have e : B*(u*(G*T)) = V*O := by
    rw [← Finset.prod_sdiff sub] at eq
    exact eq
  have e' : 2*u*(H*A) ≤ O+3 := by rw [← Finset.prod_sdiff sub] at lo; exact lo
  have e'' : O ≤ 2*u*(H*A)+3 := by rw [← Finset.prod_sdiff sub] at hi; exact hi
  have s : 2*u*(2*V*A*H) ≤ 2*u*(B*T*G)+3*(2*V*A) := by
    nlinarith only [ge,e,Nat.mul_le_mul_left V e']
  have t : 2*u*(B*T*G) ≤ 2*u*(2*V*A*H)+3*(2*V*A) := by
    nlinarith only [ge,e,Nat.mul_le_mul_left V e'']
  have step := next_bound pu (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) pv) pos) pz dl (strict_loss ps ne)
    (loss pz (fun q h => min'_le S q h)) s t
  have ta : T ≤ A := Finset.prod_le_prod' fun p _ => Nat.sub_le p 1
  refine ⟨z,hz,step.trans ?_⟩
  rw [mul_assoc 38]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left B ta)

lemma grow {W : Finset ℕ} {C : ℕ}
    (step : ∀ X ⊆ W, X.card < W.card →
      ∃ z ∈ W \ X, z ≤ C*(∏ p ∈ X, p)) :
    C*(∏ p ∈ W, p) ≤ C^(2^W.card) := by
  have build (i : ℕ) (hi : i ≤ W.card) :
      ∃ X ⊆ W, X.card = i ∧ C*(∏ p ∈ X, p) ≤ C^(2^i) := by
    induction i with
    | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
    | succ i ih =>
      obtain ⟨X,hx,xc,b⟩ := ih (by omega)
      obtain ⟨z,hz,zb⟩ := step X hx (by omega)
      obtain ⟨mem,out⟩ := mem_sdiff.mp hz
      refine ⟨insert z X, insert_subset mem hx, ?_, ?_⟩
      · rw [card_insert_of_notMem out,xc]
      · rw [prod_insert out, pow_succ 2, pow_mul, sq, Nat.mul_left_comm C z]
        exact Nat.mul_le_mul (zb.trans b) b
  obtain ⟨X,hx,hc,b⟩ := build W.card le_rfl
  rwa [Finset.eq_of_subset_of_card_le hx hc.ge] at b

lemma even_parts {E : ℕ} (pos : 0 < E) (div : 4 ∣ E) :
    let W := E.primeFactors.erase 2
    let u := E / ∏ p ∈ E.primeFactors, p
    (∀ p ∈ W, p.Prime ∧ 2 < p) ∧ E = 2*u*(∏ p ∈ W, p) ∧
    E.totient = u*(∏ p ∈ W, (p-1)) ∧ 2 ∣ u ∧ (8 ∣ E → 4 ∣ u) := by
  intro W u
  have two := Nat.prime_two.mem_primeFactors (show 2 ∣ E by omega) pos.ne'
  have hw (p : ℕ) (hp : p ∈ W) : p.Prime ∧ 2 < p := by
    obtain ⟨ne,h⟩ := mem_erase.mp hp
    have pr := Nat.prime_of_mem_primeFactors h
    exact ⟨pr,lt_of_le_of_ne pr.two_le (Ne.symm ne)⟩
  let A := ∏ p ∈ W, p
  have ex : E = 2*u*A := by
    have e : E = u*(∏ p ∈ E.primeFactors, p) :=
      (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd E)).symm
    rw [← mul_prod_erase E.primeFactors (fun p => p) two] at e
    rw [Nat.mul_comm 2, Nat.mul_assoc]
    exact e
  have et : E.totient = u*(∏ p ∈ W, (p-1)) := by
    have e : E.totient = u*(∏ p ∈ E.primeFactors, (p-1)) :=
      Nat.totient_eq_div_primeFactors_mul E
    rw [← mul_prod_erase E.primeFactors (fun p => p-1) two,
      show 2-1 = (1:ℕ) by decide, one_mul] at e
    exact e
  have ca : Nat.Coprime 2 A := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have odd (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ 2 < p) :
        ¬ 2 ∣ ∏ p ∈ S, p := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p S h ih =>
        rw [prod_insert h]
        intro d
        rcases Nat.prime_two.dvd_mul.mp d with dp | ds
        · obtain ⟨pr,big⟩ := hs p (mem_insert_self _ _)
          rcases (Nat.dvd_prime pr).mp dp with e | e <;> omega
        · exact ih (fun q hq => hs q (mem_insert_of_mem hq)) ds
    exact odd W hw
  have e : E = 2*(u*A) := by rw [← Nat.mul_assoc]; exact ex
  refine ⟨hw,ex,et,ca.dvd_of_dvd_mul_right (show 2 ∣ u*A by omega),?_⟩
  intro eight
  have c4 : Nat.Coprime 4 A := ca.pow_left 2
  exact c4.dvd_of_dvd_mul_right (show 4 ∣ u*A by omega)

lemma side_bound {i : ℕ} (hi37 : i = 2^37) {E O y C : ℕ} (pe : 0 < E)
    (py : 0 < y) (fe : 4 ∣ E) (co : E.Coprime O)
    (lo : E ≤ O+3) (hi : O ≤ E+3)
    (eq : E.totient = O.totient) (dy : O ∣ y)
    (bc : 38*(∏ p ∈ y.primeFactors, p) ≤ C)
    (small : (E.primeFactors.erase 2).card ≤ 37) :
    6*E ≤ C^i := by
  let W := E.primeFactors.erase 2
  let u := E/∏ p ∈ E.primeFactors, p
  let B := ∏ p ∈ O.primeFactors, p
  let V := ∏ p ∈ O.primeFactors, (p-1)
  let v := O/B
  have pos : 0 < B := Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos
  have pv : 0 < V := Finset.prod_pos fun _ h =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  have vb : V ≤ B := Finset.prod_le_prod' fun p _ => Nat.sub_le p 1
  have bound : 38*B ≤ C := by
    have sub : O.primeFactors ⊆ y.primeFactors := by
      intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).mem_primeFactors
        ((Nat.dvd_of_mem_primeFactors hp).trans dy) py.ne'
    have dv : B ∣ ∏ p ∈ y.primeFactors, p :=
      ⟨∏ p ∈ y.primeFactors \ O.primeFactors, p, by
        rw [← Finset.prod_sdiff sub, Nat.mul_comm]⟩
    exact (Nat.mul_le_mul_left 38 (Nat.le_of_dvd
      (Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos) dv)).trans bc
  obtain ⟨hw,ee,et,du,_⟩ := even_parts pe fe
  have prod : O = v*B := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O)).symm
  have cross : u*(∏ p ∈ W, (p-1)) = v*V := by
    rw [← et, eq]
    exact Nat.totient_eq_div_primeFactors_mul O
  have cp : u.Coprime v :=
    Nat.Coprime.of_dvd (show u ∣ E from ⟨∏ p ∈ E.primeFactors, p,(Nat.div_mul_cancel (Nat.prod_primeFactors_dvd E)).symm⟩)
      (show v ∣ O from ⟨B,prod⟩) co
  have dv : u ∣ V := cp.dvd_of_dvd_mul_left ⟨∏ p ∈ W, (p-1),cross.symm⟩
  have hu : 2 ≤ u := by
    have up : 0 < u := by
      by_contra! h
      have zero : u = 0 := Nat.eq_zero_of_le_zero h
      change E = 2*u*(∏ p ∈ W, p) at ee
      rw [zero, mul_zero, zero_mul] at ee
      omega
    exact Nat.le_of_dvd up du
  have e : B*(u*(∏ p ∈ W, (p-1))) = V*O := by rw [cross,prod]; ac_rfl
  change E = 2*u*(∏ p ∈ W, p) at ee
  rw [ee] at lo hi
  have grow' : C*(∏ p ∈ W, p) ≤ C^(2^W.card) := by
    apply grow
    intro X hx lt
    obtain ⟨z,hz,hb⟩ := extend (W := W) (fun p h => (hw p h).2)
      small hu pv e lo hi hx lt
    exact ⟨z,hz,hb.trans (Nat.mul_le_mul_right _ bound)⟩
  have ub := (Nat.le_of_dvd pv dv).trans vb
  rw [ee, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right _ (show 6*(2*u) ≤ C by omega)).trans
    (grow'.trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by decide) small).trans hi37.ge)))

lemma recover {A B T V g x y : ℕ} (a : 0 < A) (b : 0 < B) (t : 0 < T)
    (eg : g = T.gcd (2*V)) (ex : x = A*(2*V/g)) (ey : y = B*(T/g))
    (det : B*T = 2*A*V+g)
    (tx : x.totient = x/A*T) (ty : y.totient = y/B*V) :
    y = x+1 ∧ x.totient = 2*y.totient := by
  have hg : 0 < g := eg.symm ▸ Nat.gcd_pos_of_pos_left _ t
  have et : T/g*g = T := Nat.div_mul_cancel (by rw [eg]; exact Nat.gcd_dvd_left _ _)
  have ev : (2*V)/g*g = 2*V := Nat.div_mul_cancel (by rw [eg]; exact Nat.gcd_dvd_right _ _)
  constructor
  · apply mul_right_cancel₀ hg.ne'
    rw [ey, ex, Nat.mul_assoc B, et, Nat.add_mul, Nat.mul_assoc A, ev, det]
    ring
  · rw [tx, ty, ex, ey, Nat.mul_div_cancel_left _ a, Nat.mul_div_cancel_left _ b]
    apply mul_right_cancel₀ hg.ne'
    calc
      _ = ((2*V)/g*g)*T := by ring
      _ = 2*((T/g*g)*V) := by rw [ev, et]; ring
      _ = _ := by ring

-- Recover the missing linear comparison before choosing the smaller side.
lemma linear {E D O J x y : ℕ} (ep : 0 < E) (ge : E.gcd D = 4)
    (go : O.Coprime J) (xx : x = E*D) (yy : y = O*J)
    (eq : x.totient = 2*y.totient) (h : E.totient = O.totient) :
    D.totient = J.totient ∧ E.totient*D.totient = y.totient := by
  have e := Nat.totient_gcd_mul_totient_mul E D
  rw [ge, show Nat.totient 4 = 2 by decide, ← xx, eq, yy, Nat.totient_mul go, ← h] at e
  have ed : D.totient = J.totient := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 4) (Nat.totient_pos.mpr ep))
    nlinarith only [e]
  rw [yy, Nat.totient_mul go, h, ed]
  exact ⟨rfl,rfl⟩

lemma even_gcd {E D : ℕ} (a : 4 ∣ E) (b : 4 ∣ D)
    (s : 3*E = D+4 ∨ 3*E+4 = D) : E.gcd D = 4 := by
  apply Nat.dvd_antisymm _ (Nat.dvd_gcd a b)
  have f : E.gcd D ∣ 3*E := dvd_mul_of_dvd_right (Nat.gcd_dvd_left E D) 3
  have g := Nat.gcd_dvd_right E D
  rcases s with h | h
  · exact (Nat.dvd_add_right g).mp (show E.gcd D ∣ D+4 from h ▸ f)
  · exact (Nat.dvd_add_right f).mp (show E.gcd D ∣ 3*E+4 from h.symm ▸ g)

lemma odd_gcd {z j : ℕ} (odd : ¬ 2 ∣ z)
    (s : 3*z = j+2 ∨ 3*z+2 = j) : z.Coprime j := by
  have f : z.gcd j ∣ 3*z := dvd_mul_of_dvd_right (Nat.gcd_dvd_left z j) 3
  have g := Nat.gcd_dvd_right z j
  have two : z.gcd j ∣ 2 := by
    rcases s with h | h
    · rw [h] at f
      exact (Nat.dvd_add_right g).mp f
    · exact (Nat.dvd_add_right f).mp (show z.gcd j ∣ 3*z+2 from h.symm ▸ g)
  rcases (Nat.dvd_prime Nat.prime_two).mp two with h | h
  · exact h
  · exact False.elim (odd (h ▸ Nat.gcd_dvd_left z j))

lemma high_power {E : ℕ} (he : 0 < E) (fe : 4 ∣ E)
    (many : 38 ≤ (E.primeFactors.erase 2).card) :
    2^39 ∣ E.totient ∧ (8 ∣ E → 2^40 ∣ E.totient) := by
  obtain ⟨hw,_,et,du,fu⟩ := even_parts he fe
  have dt := (pow_dvd_pow (2:ℕ) many).trans (even_pred hw)
  rw [et]
  constructor
  · rw [show (2:ℕ)^39 = 2*2^38 by decide]
    exact Nat.mul_dvd_mul du dt
  · intro eight
    rw [show (2:ℕ)^40 = 4*2^38 by decide]
    exact Nat.mul_dvd_mul (fu eight) dt

-- At least one of the odd parts has at most 37 distinct prime factors.
lemma split_count {E D y : ℕ} (ep : 0 < E) (dp : 0 < D)
    (ef : 4 ∣ E) (df : 4 ∣ D) (eight : 8 ∣ E ∨ 8 ∣ D)
    (eq : E.totient*D.totient = y.totient) (no : ¬ 2^79 ∣ y.totient) :
    (E.primeFactors.erase 2).card ≤ 37 ∨ (D.primeFactors.erase 2).card ≤ 37 := by
  by_contra! h
  obtain ⟨a,b⟩ := high_power ep ef h.1
  obtain ⟨c,d⟩ := high_power dp df h.2
  apply no
  rw [← eq]
  rcases eight with he | hd
  · rw [show (2:ℕ)^79 = 2^40*2^39 by decide]
    exact Nat.mul_dvd_mul (b he) c
  · rw [show (2:ℕ)^79 = 2^39*2^40 by decide]
    exact Nat.mul_dvd_mul a (d hd)

lemma budget {O : ℕ} {S : Finset ℕ} {n : ℕ}
    (odd : ¬ 2 ∣ O) (sub : O.primeFactors ⊆ S)
    (no : ¬ 2^n ∣ ∏ p ∈ S, (p-1)) : ¬ 2^n ∣ O.totient := by
  let v := O / ∏ p ∈ O.primeFactors, p
  have dv : v ∣ O := ⟨_,(Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O)).symm⟩
  have cp := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬ 2 ∣ v from fun h => odd (h.trans dv))
  intro d
  rw [Nat.totient_eq_div_primeFactors_mul] at d
  apply no
  rw [← Finset.prod_sdiff sub]
  exact dvd_mul_of_dvd_right ((cp.pow_left n).dvd_of_dvd_mul_left d) _

lemma rad_limit {O : ℕ} {S : Finset ℕ} (sub : O.primeFactors ⊆ S)
    (sp : ∀ p ∈ S, 0 < p) (b : 38*(∏ p ∈ S, p) ≤ 2^186) :
    38*(∏ p ∈ O.primeFactors, p) ≤ 2^186 := by
  have dvd : (∏ p ∈ O.primeFactors, p) ∣ ∏ p ∈ S, p := by
    rw [← Finset.prod_sdiff sub]
    exact dvd_mul_left _ _
  exact (Nat.mul_le_mul_left 38 (Nat.le_of_dvd (Finset.prod_pos sp) dvd)).trans b

lemma opposite {i : ℕ} (hi37 : i = 2^37) {E O N : ℕ} {S : Finset ℕ}
    (ep : 0 < E) (op : 0 < O) (ef : 4 ∣ E) (co : E.Coprime O)
    (near : E ≤ O+3 ∧ O ≤ E+3) (ce : N ≤ 6*E) (h : E.totient = O.totient)
    (odd : ¬ 2 ∣ O) (sub : O.primeFactors ⊆ S)
    (sp : ∀ p ∈ S, 0 < p) (b : 38*(∏ p ∈ S, p) ≤ 2^186)
    (no : ¬ 2^39 ∣ ∏ p ∈ S, (p-1)) : N ≤ (2^186)^i := by
  have small : (E.primeFactors.erase 2).card ≤ 37 := by
    by_contra! many
    apply budget odd sub no
    rw [← h]
    exact (high_power ep ef many).1
  exact ce.trans (side_bound hi37 ep op ef co near.1 near.2 h (dvd_refl O)
    (rad_limit sub sp b) small)

set_option maxHeartbeats 1000000 in
lemma paired {i : ℕ} (hi37 : i = 2^37) {E D O J x y N : ℕ} (ep : 0 < E) (dp : 0 < D)
    (yp : 0 < y) (gap : y = x+1)
    (ef : 4 ∣ E) (df : 4 ∣ D) (eight : 8 ∣ E ∨ 8 ∣ D)
    (ne : E ≤ O+3 ∧ O ≤ E+3) (nd : D ≤ J+3 ∧ J ≤ D+3)
    (ce : N ≤ 6*E) (cd : N ≤ 6*D)
    (ge : E.gcd D = 4) (go : O.Coprime J)
    (xx : x = E*D) (yy : y = O*J)
    (eq : x.totient = 2*y.totient) (h : E.totient = O.totient)
    {r : ℕ} (hr : r ∈ y.primeFactors)
    (pc : ∀ q ∈ y.primeFactors, Nat.Prime q ∧ 2 < q)
    (hc : y.primeFactors.card = 22)
    (low : ∀ q ∈ y.primeFactors.erase r, q ≤ 239)
    (high : 4096 ≤ r → ∀ q ∈ y.primeFactors.erase r, q ≤ 113)
    (hd : 4*(∏ q ∈ y.primeFactors, (q-1)) < ∏ q ∈ y.primeFactors, q)
    (odd : ¬ 2 ∣ y) :
    D.totient = J.totient ∧ N ≤ (2^186)^i := by
  obtain ⟨eq',tot⟩ := linear ep ge go xx yy eq h
  have co : x.Coprime y := by rw [gap, Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
  have ox : O ∣ y := ⟨J,yy⟩
  have jy : J ∣ y := by rw [yy]; exact dvd_mul_left _ _
  have eo := Nat.Coprime.of_dvd (show E ∣ x from ⟨D,xx⟩) ox co
  have dj := Nat.Coprime.of_dvd (show D ∣ x by rw [xx]; exact dvd_mul_left _ _) jy co
  refine ⟨eq',?_⟩
  let S := y.primeFactors.erase r
  let B := ∏ p ∈ S, p
  let V := ∏ p ∈ S, (p-1)
  have size : S.card = 21 := by unfold S; rw [card_erase_of_mem hr,hc]
  have sp (p : ℕ) (hp : p ∈ S) : 0 < p := (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos
  have b : B ≤ 239^21 := by
    have le : B ≤ ∏ _p ∈ S, (239:ℕ) := Finset.prod_le_prod' low
    rwa [prod_const,size] at le
  by_cases big : 4096 ≤ r
  · have no : ¬ 2^39 ∣ V := by
      have dens : 4095*V < 1024*B := by
        rw [← mul_prod_erase y.primeFactors (fun q => q-1) hr,
            ← mul_prod_erase y.primeFactors (fun q => q) hr] at hd
        change 4*((r-1)*V) < r*B at hd
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le r)
        nlinarith only [Nat.mul_lt_mul_of_pos_left hd (by decide : 0 < 1024),
          Nat.mul_le_mul_right V (show 4095*r ≤ 4096*(r-1) by omega)]
      exact tail_cap (Q := S) (fun q hq => ⟨(pc q (mem_of_mem_erase hq)).1,
        (pc q (mem_of_mem_erase hq)).2, high big q hq⟩) size dens
    have bd : 38*B ≤ 2^186 := (Nat.mul_le_mul_left 38 b).trans (by decide)
    have sub {w : ℕ} (d : w ∣ y) (nr : ¬ r ∣ w) : w.primeFactors ⊆ S := by
      intro p hp
      have dp := Nat.dvd_of_mem_primeFactors hp
      exact mem_erase.mpr ⟨fun e => nr (e ▸ dp),
        (Nat.prime_of_mem_primeFactors hp).mem_primeFactors (dp.trans d) yp.ne'⟩
    by_cases dr : r ∣ O
    · have nj : ¬ r ∣ J := by
        intro dv
        have one := Nat.dvd_gcd dr dv
        rw [go.gcd_eq_one] at one
        exact (pc r hr).1.not_dvd_one one
      exact opposite hi37 dp (Nat.pos_of_dvd_of_pos jy yp) df dj nd cd eq'
        (fun d => odd (d.trans jy)) (sub jy nj) sp bd no
    · exact opposite hi37 ep (Nat.pos_of_dvd_of_pos ox yp) ef eo ne ce h
        (fun d => odd (d.trans ox)) (sub ox dr) sp bd no
  · have no : ¬ 2^79 ∣ y.totient := by
      apply budget odd (Finset.Subset.refl _)
      rw [← mul_prod_erase y.primeFactors (fun q => q-1) hr]
      intro dv
      have excl := broad_cap (Q := S) (fun q hq => ⟨(pc q (mem_of_mem_erase hq)).1,
        (pc q (mem_of_mem_erase hq)).2,low q hq⟩) size
      have high' := split_dvd (a := V) (b := r-1) (k := 60) (n := 19)
        (by rw [Nat.mul_comm]; exact dv) excl
      have lr := (pc r hr).2
      have bad := Nat.le_of_dvd (show 0 < r-1 by omega) high'
      omega
    have cap : 38*(∏ p ∈ y.primeFactors, p) ≤ 2^186 := by
      rw [← mul_prod_erase y.primeFactors (fun p => p) hr]
      exact (Nat.mul_le_mul_left 38 (Nat.mul_le_mul (show r ≤ 4096 by omega) b)).trans (by decide)
    rcases split_count ep dp ef df eight tot no with l | r'
    · exact ce.trans (side_bound hi37 ep yp ef eo ne.1 ne.2 h ox cap l)
    · exact cd.trans (side_bound hi37 dp yp df dj nd.1 nd.2 eq' jy cap r')

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1.H2 := by
  intro finite rest P Q pp pq dis two hcard force d choice exclude A B T V g det
    x y xp yq h32 k F hk hm cond mult heq
  by_cases many : 23 ≤ Q.card
  · exact rest P Q pp pq dis two many force d choice exclude det xp yq h32 hk hm cond mult heq
  have hc : Q.card = 22 := by omega
  have threeQ : 3 ∈ Q := by
    by_contra miss
    have := force miss
    omega
  have hd : d = 1 := choice.resolve_right fun h => exclude h threeQ
  have ha : 0 < A := Finset.prod_pos fun p h => (pp p h).pos
  have hb : 0 < B := Finset.prod_pos fun p h => (pq p h).pos
  have ht : 0 < T := Finset.prod_pos fun p h => Nat.sub_pos_of_lt (pp p h).one_lt
  rw [hd,one_mul] at det
  have tx : x.totient = x/A*T := by rw [Nat.totient_eq_div_primeFactors_mul x,xp]
  have ty : y.totient = y/B*V := by rw [Nat.totient_eq_div_primeFactors_mul y,yq]
  obtain ⟨gap,eq⟩ := recover (x := x) (y := y) ha hb ht (g := g) rfl rfl rfl det tx ty
  have yp : 0 < y := by omega
  have count : y.primeFactors.card = 22 := by rw [yq]; exact hc
  have odd : ¬ 2 ∣ y := by omega
  have pc (q : ℕ) (hq : q ∈ y.primeFactors) : q.Prime ∧ 2 < q := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have ne : q ≠ 2 := by rintro rfl; exact odd (Nat.dvd_of_mem_primeFactors hq)
    exact ⟨pr,lt_of_le_of_ne pr.two_le (Ne.symm ne)⟩
  have dens : 4*(∏ q ∈ y.primeFactors, (q-1)) < ∏ q ∈ y.primeFactors, q := by
    rw [yq]
    have ev := even_bound x (by omega)
    rw [eq,ty] at ev
    by_contra! h
    have prod : y = y/B*B := (Nat.div_mul_cancel (by
      have u := Nat.prod_primeFactors_dvd y
      rw [yq] at u
      exact u)).symm
    have bad : y ≤ 4*(y/B*V) := by
      rw [Nat.mul_left_comm 4]
      exact prod.le.trans (Nat.mul_le_mul_left (y/B) h)
    omega
  have ne : y.primeFactors.Nonempty := card_pos.mp (by omega)
  let r := y.primeFactors.max' ne
  have hr : r ∈ y.primeFactors := max'_mem _ ne
  have top (q : ℕ) (hq : q ∈ y.primeFactors) : q ≤ r := le_max' _ q hq
  have both := second_cap pc count dens hr top
  have low := fun q hq => (both q hq).1
  have high (h : 4096 ≤ r) (q : ℕ) (hq : q ∈ y.primeFactors.erase r) := (both q hq).2 h
  have three : 3 ∣ y := Nat.dvd_of_mem_primeFactors (by rw [yq]; exact threeQ)
  have rem : k%3 ≠ 1 := by intro h; rw [if_pos h] at cond; omega
  rw [hd,if_neg (by decide : (1:ℕ) ≠ 3)] at mult
  have prod : (k+1)*(k+3)/3 = y := by
    have id : (k+1)*(k+3) = 3*y := by
      rw [gap,Nat.mul_add 3 x 1,← mult]
      ring
    rw [id,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  obtain ⟨i,hi37⟩ : ∃ i : ℕ, i = 2^37 := ⟨_,rfl⟩
  have finish (bound : k+4 ≤ (2^186)^i) (other : F (k+4) = F (k+1)) : False := by
    apply finite i hi37 k hk bound hm rem _ _ _ other heq
    · rw [prod]; exact count
    · rw [prod]; exact three
    · rw [prod]; exact ⟨r,hr,top,low,high⟩
  rcases (show k%3 = 0 ∨ k%3 = 2 by omega) with rem0 | rem2
  · let z := k/3+1
    let j := k+1
    let E := z-1
    let D := j+3
    have es : E+1 = z := by unfold E z; omega
    have e : 3*E = k := by unfold E z; omega
    have d' : D = k+4 := rfl
    have l : 3*z = j+2 := by unfold z j; omega
    have xx : x = E*D := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [← mult, ← Nat.mul_assoc,e,d']
    have yy : y = z*j := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [gap,Nat.mul_add,← mult,← Nat.mul_assoc,l]
      unfold j
      ring
    have ef : 4 ∣ E := by omega
    have df : 4 ∣ D := by omega
    have ge := even_gcd ef df (Or.inr (by omega))
    have go := odd_gcd (show ¬ 2 ∣ z by omega) (Or.inl l)
    have first : E.totient = z.totient := by
      unfold F at heq
      rw [if_pos (show 3 ∣ k+3 by omega), if_pos (show 3 ∣ k by omega),
          show (k+3)/3 = z by omega, show k/3 = E by omega] at heq
      exact heq.symm
    have hj : D ≤ j+3 ∧ j ≤ D+3 := by unfold D; omega
    have hz : E ≤ z+3 ∧ z ≤ E+3 := by omega
    obtain ⟨second,bound⟩ := paired hi37 (N := D) (by omega) (by omega) yp gap ef df
      (by omega) hz hj (by omega) (by omega) ge go xx yy eq first hr pc count low high dens odd
    apply finish bound
    unfold F
    rw [if_neg (show ¬ 3 ∣ k+4 by omega),if_neg (show ¬ 3 ∣ k+1 by omega)]
    exact second
  · let z := (k+1)/3
    let j := k+3
    let E := z+1
    let D := j-3
    have es : E = z+1 := rfl
    have js : j = k+3 := rfl
    have e : 3*E = k+4 := by unfold E z; omega
    have d' : D = k := by unfold D j; omega
    have l : 3*z+2 = j := by unfold z j; omega
    have xx : x = D*E := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [← mult, Nat.mul_left_comm 3 D,e,d']
    have yy : y = j*z := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [gap,Nat.mul_add,← mult,Nat.mul_left_comm 3 j,show 3*z = k+1 by omega]
      unfold j
      ring
    have ef : 4 ∣ E := by omega
    have df : 4 ∣ D := by omega
    have ge : D.gcd E = 4 := by
      rw [Nat.gcd_comm]
      exact even_gcd ef df (Or.inl (by omega))
    have go := odd_gcd (show ¬ 2 ∣ z by omega) (Or.inr l)
    have first : D.totient = j.totient := by
      unfold F at heq
      rw [if_neg (show ¬ 3 ∣ k+3 by omega),if_neg (show ¬ 3 ∣ k by omega)] at heq
      rw [d']
      exact heq.symm
    have hj : D ≤ j+3 ∧ j ≤ D+3 := by unfold D; omega
    have hz : E ≤ z+3 ∧ z ≤ E+3 := by omega
    obtain ⟨second,bound⟩ := paired hi37 (N := j+1) (by omega) (by omega) yp gap df ef
      (by omega) hj hz (by omega) (by omega) ge go.symm xx yy eq first hr pc count low high dens odd
    apply finish (show k+4 ≤ (2^186)^i from bound)
    unfold F
    rw [if_pos (show 3 ∣ k+4 by omega),if_pos (show 3 ∣ k+1 by omega),
      show (k+4)/3 = E by omega, show (k+1)/3 = z by omega]
    exact second

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1
