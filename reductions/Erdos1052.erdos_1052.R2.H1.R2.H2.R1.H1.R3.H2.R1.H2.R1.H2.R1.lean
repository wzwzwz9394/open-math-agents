import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1

-- Credit: @ywy0728qq-eng
/-
For the simple odd primes T of a unitary perfect number, a chain starts
at p when (p+1)/2 is not in T. Count only two types of exceptions.

* A: p+1 has an odd prime divisor outside T. Such a divisor occurs
  repeatedly in n, since p+1 divides 2n. Count p only once, regardless
  of how many such divisors there are or how often they occur.
* E: p is 7 modulo 24, and p+1 is a power of two or a power of two
  times one large element of T congruent to 1 modulo 3.

Each prime in T occurs just once in the full product of the unitary
divisor sums of the prime powers. Away from the exceptional sets and
their small corrections, a start consumes at least two such occurrences.
The proof gives #starts ≤ 2*(3*#A + #E + M + 4) for each cutoff M.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (T.filter (fun p => ∃ q ∈ (p+1).primeFactors, q ≠ 2 ∧ q ∉ T)).card ≤ K

def H2 : Prop :=
  ∃ M J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ E : Finset ℕ, (∀ p ∈ E, p ∈ T ∧ p % 24 = 7 ∧ ∃ k : ℕ, 3 ≤ k ∧
      (p+1 = 2^k ∨ ∃ q ∈ T, M < q ∧ q % 3 = 1 ∧ p+1 = 2^k * q)) → E.card ≤ J

set_option maxHeartbeats 1200000 in
/-- Outside the exceptional set, a non-start costs at least one simple
prime and a start at least two. -/
theorem count_with_exceptions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (bad : ℕ → Prop) [DecidablePred bad]
    (clean : let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
             ∀ p ∈ T, ¬bad p → ∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ∈ T)
    (cut : let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
           ∀ p ∈ T, p % 4 = 3 → ¬bad p →
             ∃ u : ℕ, 1 < u ∧ ¬2 ∣ u ∧ u ∣ p+1 ∧ u ∉ T) :
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (T.filter (fun p => (p+1)/2 ∉ T)).card ≤ 2 * (T.filter bad).card := by
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let W (x : ℕ) := ∑ q ∈ T, x.factorization q
  have wm (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) : W (x*y) = W x + W y := by
    simp only [W, Nat.factorization_mul hx hy, Finsupp.add_apply, sum_add_distrib]
  have wt (x : ℕ) (hx : x ≠ 0) (q : ℕ) (hq : q ∈ T) (hd : q ∣ x) : 1 ≤ W x := by
    have pos := (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization_pos_of_dvd hx hd
    exact le_trans pos (single_le_sum (f := fun p => x.factorization p)
      (fun _ _ => Nat.zero_le _) hq)
  let F (p : ℕ) := 1 + p ^ n.factorization p
  have hF (p : ℕ) (hp : p ∈ T) : F p = p+1 := by
    unfold F
    rw [(mem_filter.mp hp).2.2, pow_one, add_comm]
  have hnprod : (∏ p ∈ n.primeFactors, F p) = 2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have hcost (p : ℕ) (hp : p ∈ T) :
      1 + (if (p+1)/2 ∉ T then 1 else 0) ≤
      W (F p) + 2 * (if bad p then 1 else 0) := by
    by_cases hb : bad p
    · rw [if_pos hb]
      split <;> omega
    rw [if_neg hb, hF p hp]
    obtain ⟨hm, h2, _⟩ := mem_filter.mp hp
    have prime := Nat.prime_of_mem_primeFactors hm
    obtain ⟨t, ht⟩ := prime.odd_of_ne_two h2
    have pp := prime.two_le
    have source (x : ℕ) (hx : 1 < x) (ho : ¬2 ∣ x) (hd : x ∣ p+1) :
        ∃ q, q ∣ x ∧ q ∈ T := by
      obtain ⟨q, hq, hqx⟩ := Nat.exists_prime_and_dvd hx.ne'
      have ne : q ≠ 2 := by intro eq; rw [eq] at hqx; exact ho hqx
      exact ⟨q, hqx, clean p hp hb q
        (Nat.mem_primeFactors.mpr ⟨hq, hqx.trans hd, by omega⟩) ne⟩
    have one (x : ℕ) (hx : 1 < x) (ho : ¬2 ∣ x) (hd : x ∣ p+1) : 1 ≤ W x := by
      obtain ⟨q, hqx, hq⟩ := source x hx ho hd
      exact wt x (by omega) q hq hqx
    have two (x : ℕ) (hx : 1 < x) (ho : ¬2 ∣ x) (hd : x ∣ p+1) (hxt : x ∉ T) :
        2 ≤ W x := by
      obtain ⟨q, hqx, hq⟩ := source x hx ho hd
      obtain ⟨b, hxb⟩ := hqx
      have hq1 := (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).one_lt
      have hb0 : b ≠ 0 := by intro z; rw [z, mul_zero] at hxb; omega
      have hb1 : b ≠ 1 := by
        intro e
        rw [e, mul_one] at hxb
        exact hxt (hxb.symm ▸ hq)
      have db : b ∣ x := ⟨q, hxb.trans (mul_comm q b)⟩
      have wb := one b (by omega) (fun h => ho (h.trans db)) (db.trans hd)
      have wq := wt q (by omega) q hq dvd_rfl
      rw [hxb, wm q b (by omega) hb0]
      omega
    by_cases he : p % 4 = 3
    · obtain ⟨u, big, odd, hu, hnot⟩ := cut p hp he hb
      have htwo := two u big odd hu hnot
      obtain ⟨b, eb⟩ := hu
      have hb0 : b ≠ 0 := by intro z; rw [z, mul_zero] at eb; omega
      have hle : W u ≤ W (p+1) := by
        rw [eb, wm u b (by omega) hb0]
        omega
      split <;> omega
    have odd : ¬ 2 ∣ (p+1)/2 := by omega
    have big : 1 < (p+1)/2 := by omega
    have e : p+1 = 2*((p+1)/2) := by omega
    have hd : (p+1)/2 ∣ p+1 := ⟨2, by omega⟩
    have hle : W ((p+1)/2) ≤ W (p+1) := by
      conv_rhs => rw [e, wm 2 _ (by decide) (by omega)]
      omega
    split
    · rename_i h
      have := two _ big odd hd h
      omega
    · have := one _ big odd hd
      omega
  have distrib (S : Finset ℕ) (hs : ∀ q ∈ S, q ≠ 2) :
      (∑ p ∈ n.primeFactors, ∑ q ∈ S, (F p).factorization q) =
      ∑ q ∈ S, n.factorization q := by
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    have fne : ∀ p ∈ n.primeFactors, F p ≠ 0 := by
      intro p _
      dsimp [F]
      omega
    rw [← Nat.factorization_prod_apply fne, hnprod,
      Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm (hs q hq)), zero_add]
  have total : (∑ p ∈ n.primeFactors, W (F p)) = T.card := by
    unfold W
    rw [distrib T (fun _ h => (mem_filter.mp h).2.1)]
    rw [show (∑ p ∈ T, n.factorization p) = ∑ _ ∈ T, 1 from
      sum_congr rfl (fun p h => (mem_filter.mp h).2.2)]
    simp
  have subtotal : (∑ p ∈ T, W (F p)) ≤ ∑ p ∈ n.primeFactors, W (F p) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have count := sum_le_sum hcost
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← card_filter, ← card_filter] at count
  simp only [sum_const, smul_eq_mul, mul_one] at count
  change (T.filter (fun p => (p+1)/2 ∉ T)).card ≤ 2 * (T.filter (fun i => bad i)).card
  omega

/-- A set of simple odd primes can divide at most that many distinct
terms p+1 from the simple part of the unitary divisor sum. -/
theorem count_hits {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Q : Finset ℕ) :
    let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Q ⊆ T → (T.filter (fun p => ∃ q ∈ Q, q ∣ p+1)).card ≤ Q.card := by
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let H := T.filter (fun p => ∃ q ∈ Q, q ∣ p+1)
  let F (p : ℕ) := 1 + p ^ n.factorization p
  have fne : ∀ p ∈ n.primeFactors, F p ≠ 0 := by
    intro p _
    dsimp [F]
    omega
  have hnprod : (∏ p ∈ n.primeFactors, F p) = 2*n :=
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  change Q ⊆ T → H.card ≤ Q.card
  intro sub
  calc
    _ = ∑ _ ∈ H, 1 := by simp
    _ ≤ ∑ p ∈ H, ∑ q ∈ Q, (F p).factorization q := by
      apply sum_le_sum
      intro p hp
      obtain ⟨ht, q, hq, hd⟩ := mem_filter.mp hp
      obtain ⟨hm, _, he⟩ := mem_filter.mp ht
      have prime := Nat.prime_of_mem_primeFactors (mem_filter.mp (sub hq)).1
      apply le_trans _ (single_le_sum (f := fun j => (F p).factorization j)
        (fun _ _ => Nat.zero_le _) hq)
      apply prime.factorization_pos_of_dvd (fne p hm)
      unfold F
      rw [he, pow_one, add_comm]
      exact hd
    _ ≤ ∑ p ∈ n.primeFactors, ∑ q ∈ Q, (F p).factorization q :=
      sum_le_sum_of_subset_of_nonneg
        (fun _ h => (mem_filter.mp (mem_filter.mp h).1).1) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ _ ∈ Q, 1 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      obtain ⟨_, h2, he⟩ := mem_filter.mp (sub hq)
      rw [← Nat.factorization_prod_apply fne, hnprod,
        Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_apply, if_neg (Ne.symm h2), zero_add, he]
    _ = _ := by simp

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨K, hK⟩ ⟨M, J, hJ⟩
  refine ⟨2 * (3*K + J + M + 4), ?_⟩
  intro n hn hfour
  let T := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let A := T.filter (fun p => ∃ q ∈ (p+1).primeFactors, q ≠ 2 ∧ q ∉ T)
  let D := T.filter (fun p => p % 3 = 2)
  let special := fun p : ℕ => p % 24 = 7 ∧ ∃ k : ℕ, 3 ≤ k ∧
    (p+1 = 2^k ∨ ∃ q ∈ T, M < q ∧ q % 3 = 1 ∧ p+1 = 2^k * q)
  let E := T.filter special
  let Q := T.filter (fun q => q ≤ M ∨ q % 3 = 2)
  let Y := T.filter (fun p => ∃ q ∈ Q, q ∣ p+1)
  let bad := fun p : ℕ => p = 3 ∨ p % 3 = 2 ∨ special p ∨ p ∈ Y ∨ p ∈ A
  have ha : A.card ≤ K := hK n hn hfour
  have he : E.card ≤ J := hJ n hn hfour E (fun _ h => mem_filter.mp h)
  have clean : ∀ p ∈ T, ¬bad p → ∀ q ∈ (p+1).primeFactors, q ≠ 2 → q ∈ T := by
    intro p hp good q hq h2
    by_contra hqt
    have a : p ∈ A := mem_filter.mpr ⟨hp, q, hq, h2, hqt⟩
    exact good (Or.inr (Or.inr (Or.inr (Or.inr a))))
  have cut : ∀ p ∈ T, p % 4 = 3 → ¬bad p →
      ∃ u : ℕ, 1 < u ∧ ¬2 ∣ u ∧ u ∣ p+1 ∧ u ∉ T := by
    intro p hp h4 good
    have prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have h3 : ¬3 ∣ p := by
      intro hd
      exact good (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd).symm)
    have h32 : p % 3 ≠ 2 := fun h => good (Or.inr (Or.inl h))
    have h31 : p % 3 = 1 := by omega
    obtain ⟨k, u, ho, eu⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p+1 ≠ 0)
    have du : u ∣ p+1 := ⟨2^k, eu.trans (mul_comm _ _)⟩
    obtain ⟨z, hz⟩ := ho
    by_cases rest : 1 < u ∧ u ∉ T
    · exact ⟨u, rest.1, by omega, du, rest.2⟩
    have cls : u = 1 ∨ (u ∈ T ∧ M < u ∧ u % 3 = 1) := by
      by_cases one : u = 1
      · exact Or.inl one
      have ut : u ∈ T := by
        by_contra ne
        exact rest ⟨by omega, ne⟩
      have uq : u ∉ Q := by
        intro h
        have py : p ∈ Y := mem_filter.mpr ⟨hp, u, h, du⟩
        exact good (Or.inr (Or.inr (Or.inr (Or.inl py))))
      have large : M < u := by
        by_contra! h
        exact uq (mem_filter.mpr ⟨ut, Or.inl h⟩)
      have h2 : u % 3 ≠ 2 := fun h => uq (mem_filter.mpr ⟨ut, Or.inr h⟩)
      have h0 : ¬3 ∣ u := fun h => (show ¬3 ∣ p+1 by omega) (h.trans du)
      exact Or.inr ⟨ut, large, by omega⟩
    have umod : u % 3 = 1 := by
      rcases cls with h | h
      · simp [h]
      · exact h.2.2
    have k3 : 3 ≤ k := by
      by_contra! h
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> norm_num at eu <;> omega
    have d8 : 8 ∣ p+1 := by
      rw [eu]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℕ) k3) _
    have ep : special p := by
      refine ⟨by omega, k, k3, ?_⟩
      rcases cls with h | h
      · exact Or.inl (by rw [eu, h, mul_one])
      · exact Or.inr ⟨u, h.1, h.2.1, h.2.2, eu⟩
    exact (good (Or.inr (Or.inr (Or.inl ep)))).elim
  -- If 3 is simple, at most one simple p contributes a factor 3.
  -- Otherwise every such p belongs to A, even if 3 occurs very often.
  have hd : D.card ≤ 1 + K := by
    by_cases ht : 3 ∈ T
    · have hs : ({3} : Finset ℕ) ⊆ T := singleton_subset_iff.mpr ht
      have hsub : D ⊆ T.filter (fun p => ∃ q ∈ ({3} : Finset ℕ), q ∣ p+1) := by
        intro p hp
        obtain ⟨hp, hr⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨hp, 3, mem_singleton_self _, by omega⟩
      have h := (card_le_card hsub).trans (count_hits hn {3} hs)
      rw [card_singleton] at h
      omega
    · have hsub : D ⊆ A := by
        intro p hp
        obtain ⟨hp, hr⟩ := mem_filter.mp hp
        have h3 : 3 ∈ (p+1).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three, by omega, by omega⟩
        exact mem_filter.mpr ⟨hp, 3, h3, by decide, ht⟩
      have := (card_le_card hsub).trans ha
      omega
  have hy : Y.card ≤ Q.card := count_hits hn Q (filter_subset _ _)
  have hq : Q.card ≤ M + 1 + D.card := by
    have sub : Q ⊆ range (M+1) ∪ D := by
      intro q hq'
      obtain ⟨ht, h | h⟩ := mem_filter.mp hq'
      · exact mem_union_left _ (mem_range.mpr (by omega))
      · exact mem_union_right _ (mem_filter.mpr ⟨ht, h⟩)
    simpa using (card_le_card sub).trans (card_union_le _ _)
  have hbad : (T.filter bad).card ≤ 3*K + J + M + 4 := by
    have sub : T.filter bad ⊆ insert 3 (D ∪ E ∪ (Y ∪ A)) := by
      intro p hp
      obtain ⟨ht, h | h | h | h⟩ := mem_filter.mp hp
      · exact mem_insert.mpr (Or.inl h)
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ht, h⟩)))
      · exact mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨ht, h⟩)))
      · exact mem_insert_of_mem (mem_union_right _ (mem_union.mpr h))
    have h₁ := (card_le_card sub).trans (card_insert_le ..)
    have h₂ := card_union_le (D ∪ E) (Y ∪ A)
    have h₃ := card_union_le D E
    have h₄ := card_union_le Y A
    omega
  exact (count_with_exceptions hn bad clean cut).trans (Nat.mul_le_mul_left 2 hbad)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1
