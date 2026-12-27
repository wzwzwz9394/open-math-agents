import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1.R1.H4.R41.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H1.R1.H1.R1.H4.R41.H4
-- Credit: @MonMothma1ABY

/-!
# Three possible shapes for the exponent of two in the 19 mod 24 case

Write m for the exponent of two, D for its radical and k for the number of
distinct primes dividing m. Let S(d) collect the primes outside 1 mod 24 in
(2^d + 1)/3. We prove

    2^k - 1 ≤ |S(D)| ≤ 7 - t,

where t counts prime factors of m/D outside 1 mod 3, with multiplicity.

For each nonempty subset of the prime divisors of m, the normalized power
sum associated to their product is squarefree. It has an odd number of
prime factors congruent to 3 mod 8. Intersecting the corresponding sets
amounts to taking gcds. Pairing subsets modulo two shows that every nonempty
subset contributes a new prime. Taking a singleton aside gives the sharper
bound |S(p)| + 2^k ≤ |S(D)| + 2 for each prime p dividing m.

For the upper bound use the eleven factors of three in the unitary balance.
The initial power sum and the forced successors of 17 and 83 account for
four. Every prime in S(D) requires another factor, directly or through
a divisor of its successor. Further layers account for t more. This uses
the balance and uniqueness lemmas of @adammcarter and extends the layer
argument from the reduction by @Pixelstorm44.

This leaves the cases k = 1, 2, 3. In the last case, for p congruent to
19 mod 24 we get exactly one exceptional prime, of the form (24v+6)p+1.
The three remaining uniform size bounds are hypotheses.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41_H4_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow kernel_balance_one exists_prime_mod3 exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (budget_kernel3)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (3 ∣ n ∨ (Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
        n.factorization p = 1 → ∃ c : ℕ, Odd c ∧ p + 1 = 2 ^ c)) →
    (∀ P ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ P) →
      P ∣ 2 ^ padicValNat 2 n + 1 ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    let m := padicValNat 2 n
    let S := fun d : ℕ => ((2^d+1)/3 : ℕ).primeFactors.filter fun q => q%24 ≠ 1
    m.primeFactors.card = 1 →
    ∀ p ∈ m.primeFactors, p%24 = 19 →
    (S p).card ≤ 7 →
    (∏ q ∈ S p, q) % 24 = 19 →
    Odd ((S p).filter fun q => q%8 = 3).card →
    (∀ q ∈ S p, q%8 = 3 → ∃ v : ℕ, q = (8*v+6)*p+1) → p ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (3 ∣ n ∨ (Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
        n.factorization p = 1 → ∃ c : ℕ, Odd c ∧ p + 1 = 2 ^ c)) →
    (∀ P ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ P) →
      P ∣ 2 ^ padicValNat 2 n + 1 ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    let m := padicValNat 2 n
    let S := fun d : ℕ => ((2^d+1)/3 : ℕ).primeFactors.filter fun q => q%24 ≠ 1
    let D := ∏ r ∈ m.primeFactors, r
    let t := ((m/D).primeFactorsList.filter fun r => r%3 != 1).length
    m.primeFactors.card = 2 →
    3 ≤ (S D).card → (S D).card + t ≤ 7 →
    ∀ p ∈ m.primeFactors, p%24 = 19 →
    (S p).card + 2 ≤ (S D).card → (S p).card + t ≤ 5 →
    (∏ q ∈ S p, q) % 24 = 19 →
    Odd ((S p).filter fun q => q%8 = 3).card →
    (∀ q ∈ S p, q%8 = 3 → ∃ v : ℕ, q = (8*v+6)*p+1) → p ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (3 ∣ n ∨ (Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
        n.factorization p = 1 → ∃ c : ℕ, Odd c ∧ p + 1 = 2 ^ c)) →
    (∀ P ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ P) →
      P ∣ 2 ^ padicValNat 2 n + 1 ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    padicValNat 2 n % 2 = 1 →
    262 ≤ padicValNat 2 n →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      padicValNat 2 n % (2 * d) ≠ d) →
    (((padicValNat 2 n).primeFactors.filter (fun p => p % 3 = 2)).card ≤ 7) →
    ((padicValNat 2 n).primeFactorsList.filter (fun p => p % 3 != 1)).length ≤ 7 →
    let m := padicValNat 2 n
    let S := fun d : ℕ => ((2^d+1)/3 : ℕ).primeFactors.filter fun q => q%24 ≠ 1
    let D := ∏ r ∈ m.primeFactors, r
    let t := ((m/D).primeFactorsList.filter fun r => r%3 != 1).length
    m.primeFactors.card = 3 →
    (S D).card = 7 → t = 0 →
    ∀ p ∈ m.primeFactors, p%24 = 19 →
    ∀ q : ℕ, S p = {q} → q%24 = 19 → (∃ v : ℕ, q = (24*v+6)*p+1) → p ≤ A

/-- Odd cardinalities on all nonempty faces force a new element at each face. -/
lemma face_bound (U : Finset ℕ) (R : Finset ℕ → Finset ℕ)
    (mono : ∀ A B, A ⊆ B → B ⊆ U → R A ⊆ R B)
    (meet : ∀ A B, A ⊆ U → B ⊆ U → R A ∩ R B ⊆ R (A ∩ B))
    (empty : R ∅ = ∅) (odd : ∀ A ⊆ U, A.Nonempty → Odd (R A).card) :
    ∀ W ⊆ U, 2 ^ U.card + (R W).card ≤ (R U).card + 2 ^ W.card := by
  intro W hw
  have fresh (A : Finset ℕ) (ha : A ⊆ U) (hne : A.Nonempty) :
      ∃ q ∈ R A, ∀ B ⊂ A, q ∉ R B := by
    let f (q : ℕ) (B : Finset ℕ) : ZMod 2 := if q ∈ R B then 1 else 0
    have count : (∑ B ∈ A.powerset, ∑ q ∈ R A, f q B) = 1 := by
      have step (B) (hb : B ∈ A.powerset) :
          ∑ q ∈ R A, f q B = if B = ∅ then 0 else 1 := by
        by_cases h : B = ∅
        · simp [f, h, empty]
        have sub := mono B A (mem_powerset.mp hb) ha
        have eq : (R A).filter (fun q => q ∈ R B) = R B := by
          ext q
          exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨sub h,h⟩⟩
        simp only [f, sum_boole, eq, if_neg h]
        obtain ⟨k, hk⟩ := odd B ((mem_powerset.mp hb).trans ha) (nonempty_iff_ne_empty.mpr h)
        rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
        rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
      rw [sum_congr rfl step]
      have he : (∅ : Finset ℕ) ∈ A.powerset := mem_powerset.mpr (empty_subset _)
      have eq : (∑ B ∈ A.powerset, if B = ∅ then (0 : ZMod 2) else 1) + 1 =
          ∑ _B ∈ A.powerset, (1 : ZMod 2) := by
        have singleton : (∑ B ∈ A.powerset, if B = ∅ then (1 : ZMod 2) else 0) = 1 := by
          rw [sum_ite_eq' _ ∅ (fun _ => (1 : ZMod 2)), if_pos he]
        conv_lhs => rhs; rw [← singleton]
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro B _
        split_ifs <;> simp
      rw [sum_const, card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide, zero_pow (card_pos.mpr hne).ne'] at eq
      exact add_right_cancel (eq.trans (show (0 : ZMod 2) = 1 + 1 by decide))
    rw [sum_comm] at count
    by_contra! no
    have van (q) (hq : q ∈ R A) : (∑ B ∈ A.powerset, f q B) = 0 := by
      obtain ⟨D,hd,hqd⟩ := no q hq
      obtain ⟨i,hi,hni⟩ := exists_of_ssubset hd
      have same (B : Finset ℕ) (hb : B ∈ (A.erase i).powerset) :
          f q (insert i B) = f q B := by
        have hba := (mem_powerset.mp hb).trans (erase_subset i A)
        have hia : insert i B ⊆ A := insert_subset hi hba
        have iff : q ∈ R (insert i B) ↔ q ∈ R B := by
          refine ⟨fun h => ?_, fun h => mono _ _ (subset_insert _ _) (hia.trans ha) h⟩
          have sub : D ∩ insert i B ⊆ B := by
            intro x hx
            obtain ⟨h1,h2⟩ := mem_inter.mp hx
            rcases mem_insert.mp h2 with rfl | h
            · contradiction
            exact h
          exact mono _ _ sub (hba.trans ha)
            (meet D _ (hd.1.trans ha) (hia.trans ha) (mem_inter.mpr ⟨hqd,h⟩))
        simp only [f, iff]
      rw [← insert_erase hi, sum_powerset_insert (notMem_erase i A), sum_congr rfl same]
      rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    rw [sum_eq_zero van] at count
    exact zero_ne_one count
  let s := U.powerset \ W.powerset
  have pick (A) (ha : A ∈ s) : ∃ q ∈ R A, ∀ B ⊂ A, q ∉ R B :=
    fresh A (mem_powerset.mp (mem_sdiff.mp ha).1) (nonempty_iff_ne_empty.mpr fun h =>
      (mem_sdiff.mp ha).2 (mem_powerset.mpr (by rw [h]; exact empty_subset _)))
  choose! q hq hnew using pick
  have le : s.card ≤ (R U \ R W).card := by
    apply card_le_card_of_injOn q
    · intro A ha
      have h1 := mem_powerset.mp (mem_sdiff.mp (show A ∈ s from ha)).1
      refine mem_sdiff.mpr ⟨mono A U h1 (Subset.refl U) (hq A ha), fun h => ?_⟩
      have h2 := meet A W h1 hw (mem_inter.mpr ⟨hq A ha,h⟩)
      apply hnew A ha (A ∩ W) ⟨inter_subset_left, ?_⟩ h2
      exact fun h3 => (mem_sdiff.mp (show A ∈ s from ha)).2
        (mem_powerset.mpr (h3.trans inter_subset_right))
    intro A ha B hb eq
    have h1 := mem_powerset.mp ((mem_sdiff.mp (show A ∈ s from ha)).1)
    have h2 := mem_powerset.mp ((mem_sdiff.mp (show B ∈ s from hb)).1)
    have hm : q A ∈ R (A ∩ B) :=
      meet A B h1 h2 (mem_inter.mpr ⟨hq A ha, eq.symm ▸ hq B hb⟩)
    have sa : A ⊆ A ∩ B := by
      by_contra h
      exact hnew A ha _ ⟨inter_subset_left,h⟩ hm
    have sb : B ⊆ A ∩ B := by
      by_contra h
      exact hnew B hb _ ⟨inter_subset_right,h⟩ (eq ▸ hm)
    exact Subset.antisymm (sa.trans inter_subset_right) (sb.trans inter_subset_left)
  have h1 : s.card + W.powerset.card = U.powerset.card :=
    card_sdiff_add_card_eq_card (powerset_mono.mpr hw)
  have h2 := card_sdiff_add_card_eq_card (mono W U hw (Subset.refl U))
  rw [card_powerset, card_powerset] at h1
  omega

lemma odd_lift {n d : ℕ} (hn : Odd n) (hd : d ∣ n) :
    2^d+1 ∣ 2^n+1 := by
  obtain ⟨r,rfl⟩ := hd
  have hr := hn.of_dvd_nat (dvd_mul_left r d)
  have h := hr.add_dvd_pow_add_pow ((2 : ℤ)^d) 1
  rw [one_pow, ← pow_mul] at h
  exact_mod_cast h

lemma neg_two {n q : ℕ} (hn : Odd n) (hq : q.Prime) (hd : q ∣ 2^n+1) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have h2 : q ≠ 2 := by
    rintro rfl
    have hh := dvd_pow_self 2 (show n ≠ 0 by have := Nat.odd_iff.mp hn; omega)
    omega
  let _ : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff h2).mp
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  obtain ⟨k, rfl⟩ := hn
  refine ⟨2^(k+1), ?_⟩
  rw [← pow_two, ← pow_mul, show (k+1)*2 = 2*k+1+1 by omega, pow_succ,
    eq_neg_of_add_eq_zero_left h]
  ring

lemma lifted_meet {q d e : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hqd : 3*q ∣ 2^d+1) (hqe : 3*q ∣ 2^e+1) :
    3*q ∣ 2^(d.gcd e)+1 := by
  have diff (k : ℕ) : 2^(2*k)-1 = (2^k+1)*(2^k-1) := by
    rw [mul_comm 2, pow_mul]
    simpa using Nat.sq_sub_sq (2^k) 1
  have lift (k : ℕ) (h : 3*q ∣ 2^k+1) : 3*q ∣ 2^(2*k)-1 := by
    rw [diff]
    exact h.mul_right _
  have both := Nat.dvd_gcd (lift _ hqd) (lift _ hqe)
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, diff] at both
  have no (r : ℕ) (hp : r.Prime) (hr : r ≠ 2) (h : r ∣ 3*q) :
      r.Coprime (2^(d.gcd e)-1) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h1
    have hh := h1.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.gcd_dvd_left d e))
    have h2' := h.trans hqd
    have h3 : r ∣ 2 := by
      have := Nat.dvd_sub h2' hh
      have : 2^d+1-(2^d-1)=2 := by
        have : 0 < 2^d := by positivity
        omega
      rwa [← this]
    exact hr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3)
  exact ((no 3 Nat.prime_three (by decide) (dvd_mul_right _ _)).mul_left
    (no q hq h2 (dvd_mul_left _ _))).dvd_of_dvd_mul_right both

lemma gcd_subprod (A B : Finset ℕ) (ha : ∀ p ∈ A, p.Prime) (hb : ∀ p ∈ B, p.Prime) :
    (∏ p ∈ A, p).gcd (∏ p ∈ B, p) = ∏ p ∈ A ∩ B, p := by
  have cop : (∏ p ∈ A \ B, p).Coprime (∏ p ∈ B \ A, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
    obtain ⟨pa,pb⟩ := mem_sdiff.mp hp
    obtain ⟨qb,_⟩ := mem_sdiff.mp hq
    exact (Nat.coprime_primes (ha _ pa) (hb _ qb)).mpr (fun g => pb (g.symm ▸ qb))
  rw [← prod_inter_mul_prod_sdiff A B, ← prod_inter_mul_prod_sdiff B A,
    inter_comm B A, Nat.gcd_mul_left, cop.gcd_eq_one, mul_one]

lemma no_nine (A : Finset ℕ) (ha : ∀ p ∈ A, p.Prime) :
    ¬9 ∣ ∏ p ∈ A, p := by
  have no : ¬3 ∣ ∏ p ∈ A.erase 3, p := by
    refine Nat.prime_three.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr ?_)
    intro p hp
    exact (Nat.coprime_primes Nat.prime_three (ha _ (mem_of_mem_erase hp))).mpr (ne_of_mem_erase hp).symm
  by_cases h : 3 ∈ A
  · rw [← mul_prod_erase A (fun i => i) h]
    intro e
    exact no (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) e)
  rw [erase_eq_of_notMem h] at no
  exact fun e => no (dvd_trans (by decide : 3 ∣ 9) e)

lemma no_twentyseven {d : ℕ} (no : ¬9 ∣ d) : ¬27 ∣ 2^d + 1 := by
  have hpow : 2^d % 27 = 2^(d%18) % 27 := by
    have h := (show (2:ℕ)^18 ≡ 1 [MOD 27] by decide).pow (d/18)
    rw [← pow_mul, one_pow] at h
    have h' := h.mul_left (2^(d%18))
    rw [← pow_add, Nat.mod_add_div, mul_one] at h'
    exact h'
  have possible : ∀ i : Fin 18, (2^i.val + 1) % 27 = 0 → i.val = 9 := by decide +kernel
  intro hd
  have h9 : d%18 = 9 := by
    apply possible ⟨d%18, Nat.mod_lt _ (by decide)⟩
    change (2^(d%18) + 1) % 27 = 0
    rw [Nat.add_mod, ← hpow, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hd
  omega

lemma res_product (A : Finset ℕ) (ha : ∀ p ∈ A, p % 8 = 1 ∨ p % 8 = 3) :
    (∏ p ∈ A, p) % 8 = 3 ^ (A.filter fun p => p % 8 = 3).card % 8 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have hrec := ih (fun q hq => ha _ (mem_insert_of_mem hq))
    rw [prod_insert hp, Nat.mul_mod, hrec, filter_insert]
    rcases ha p (mem_insert_self ..) with h | h
    · simp [h]
    · rw [if_pos h, card_insert_of_notMem (by simp [hp]), pow_succ', Nat.mul_mod 3, h]

lemma sum_three {m : ℕ} (hm : Odd m) : 3 ∣ 2^m+1 := by
  simpa using odd_lift hm (one_dvd m)

lemma qmem {q m : ℕ} (hm : Odd m) :
    q ∈ (((2^m+1)/3 : ℕ).primeFactors.filter fun p => p % 8 = 3) ↔
      q.Prime ∧ q % 8 = 3 ∧ 3*q ∣ 2^m+1 := by
  have h0 : (2^m+1)/3 ≠ 0 := by
    have := Nat.le_of_dvd (by positivity) (sum_three hm)
    omega
  rw [mem_filter, Nat.mem_primeFactors, Nat.dvd_div_iff_mul_dvd (sum_three hm)]
  tauto

lemma quotient_sq {m d : ℕ} (hm : Odd m)
  (ns : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q*q ∣ 2^m+1)
  (hd : d ∣ m) (h9 : ¬ 9 ∣ d) :
  Squarefree ((2^d+1)/3 : ℕ) := by
  have odd := hm.of_dvd_nat hd
  have h3 := sum_three odd
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq h
  have h' := (Nat.dvd_div_iff_mul_dvd h3).mp h
  by_cases q3 : q = 3
  · subst q; exact no_twentyseven h9 h'
  have f := h.trans ((Nat.div_dvd_of_dvd h3).trans (odd_lift hm hd))
  have q2 : q ≠ 2 := by
    rintro rfl
    have := dvd_pow_self 2 (show m ≠ 0 by have := Nat.odd_iff.mp hm; omega)
    omega
  exact ns q hq q2 q3 f

lemma qodd {m d : ℕ} (hm : Odd m)
    (ns : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q*q ∣ 2^m+1)
    (hd : d ∣ m) (hd1 : d ≠ 1) (h9 : ¬ 9 ∣ d) :
    Odd ((((2^d+1)/3 : ℕ).primeFactors.filter fun p => p % 8 = 3).card) := by
  have odd := hm.of_dvd_nat hd
  have hl : 3 ≤ d := by have := Nat.odd_iff.mp odd; omega
  let L := (2^d+1)/3
  have h3 := sum_three odd
  have val : 3*L = 2^d+1 := Nat.mul_div_cancel' h3
  have sq : Squarefree L := quotient_sq hm ns hd h9
  have h8 : 8 ∣ 2^d := pow_dvd_pow 2 hl
  have cm : L % 8 = 3 := by omega
  have he := res_product L.primeFactors (fun q hq =>
    neg_two odd (Nat.prime_of_mem_primeFactors hq)
      ((Nat.dvd_of_mem_primeFactors hq).trans (Nat.div_dvd_of_dvd h3)))
  rw [Nat.prod_primeFactors_of_squarefree sq, cm] at he
  change Odd (L.primeFactors.filter fun p => p % 8 = 3).card
  by_contra h
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
  have h1 := (show (3:ℕ)^2 ≡ 1 [MOD 8] from by decide).pow k
  rw [← pow_mul, two_mul, ← hk, one_pow] at h1
  change _ % 8 = 1 at h1
  omega

lemma exceptional_product {p : ℕ} (h : p%24 = 19)
    (sq : Squarefree ((2^p+1)/3 : ℕ)) :
    (∏ q ∈ (((2^p+1)/3 : ℕ).primeFactors.filter fun r => r % 24 ≠ 1), q) % 24 = 19 := by
  let N := (2^p+1)/3
  have h8 : 8 ∣ 2^p := pow_dvd_pow 2 (show 3 ≤ p by omega)
  have h9 : 2^p % 9 = 2 := by
    have e := (show (2 : ℕ)^6 ≡ 1 [MOD 9] by decide).pow (p/6)
    rw [← pow_mul,one_pow] at e
    have ee := e.mul_right 2
    rw [← pow_succ, show 6*(p/6)+1 = p by omega, one_mul] at ee
    exact ee
  have hn : N%24 = 19 := by unfold N; omega
  let X := N.primeFactors.filter fun r => r%24 ≠ 1
  let Y := N.primeFactors.filter fun r => ¬r%24 ≠ 1
  have eq : (∏ q ∈ X, q) * (∏ q ∈ Y, q) = N :=
    (prod_filter_mul_prod_filter_not N.primeFactors (fun q => q%24 ≠ 1)
      (fun q => q)).trans (Nat.prod_primeFactors_of_squarefree sq)
  have rest : (∏ r ∈ Y, r) % 24 = 1 := by
    apply prod_induction (fun i : ℕ => i) (fun z => z%24 = 1)
    · intro x y hx hy
      rw [Nat.mul_mod, hx, hy]
    · decide
    · intro x hx
      exact not_not.mp (mem_filter.mp hx).2
  rw [← eq, Nat.mul_mod, rest, mul_one, Nat.mod_mod] at hn
  exact hn

lemma rigid {p q : ℕ} (h : p%24 = 19) (h19 : q%24 = 19)
    (e : ∃ v : ℕ, q = (8*v+6)*p+1) :
    ∃ v : ℕ, q = (24*v+6)*p+1 := by
  obtain ⟨v,rfl⟩ := e
  rw [Nat.add_mod, Nat.mul_mod,h] at h19
  have hv : 24*(v/3)+6 = 8*v+6 := by omega
  exact ⟨v/3, by rw [hv]⟩
/-- Every nonempty subset of the primes of m needs its own divisor
congruent to three modulo eight in the normalized power sum. -/
lemma many_roots (m : ℕ) (hm : Odd m)
    (ns : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q*q ∣ 2^m+1) :
    ∀ W ⊆ m.primeFactors, 2 ^ m.primeFactors.card +
      (((2^(∏ p ∈ W, p)+1)/3 : ℕ).primeFactors.filter fun p => p % 8 = 3).card ≤
      (((2^m+1)/3 : ℕ).primeFactors.filter fun p => p % 8 = 3).card + 2 ^ W.card := by
  intro W hw
  let U := m.primeFactors
  let D (A : Finset ℕ) := ∏ p ∈ A, p
  let R (A : Finset ℕ) := ((2^(D A)+1)/3 : ℕ).primeFactors.filter fun p => p % 8 = 3
  have prime (A) (ha : A ⊆ U) (p) (hp : p ∈ A) := Nat.prime_of_mem_primeFactors (ha hp)
  have div (A) (ha : A ⊆ U) : D A ∣ m :=
    (prod_dvd_prod_of_subset A U (fun i => i) ha).trans (Nat.prod_primeFactors_dvd m)
  have root (A) (ha : A ⊆ U) (q) : q ∈ R A ↔
      q.Prime ∧ q%8 = 3 ∧ 3*q ∣ 2^(D A)+1 := qmem (hm.of_dvd_nat (div A ha))
  have m1 (A B) (hab : A ⊆ B) (hb : B ⊆ U) : R A ⊆ R B := by
    intro q hq
    obtain ⟨hp,h8,hdiv⟩ := (root A (hab.trans hb) q).mp hq
    exact (root B hb q).mpr ⟨hp,h8,hdiv.trans (odd_lift (hm.of_dvd_nat (div B hb))
      (prod_dvd_prod_of_subset A B (fun i => i) hab))⟩
  have m2 (A B) (ha : A ⊆ U) (hb : B ⊆ U) : R A ∩ R B ⊆ R (A ∩ B) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_inter.mp hq
    obtain ⟨hp,h8,hdiv⟩ := (root A ha q).mp h1
    have hd := lifted_meet hp (by omega) hdiv ((root B hb q).mp h2).2.2
    rw [show (D A).gcd (D B) = D (A ∩ B) from gcd_subprod A B (prime A ha) (prime B hb)] at hd
    exact (root _ (inter_subset_left.trans ha) q).mpr ⟨hp,h8,hd⟩
  have base : R ∅ = ∅ := by
    have h : D ∅ = 1 := prod_empty
    simp [R,h]
  have odd (A) (ha : A ⊆ U) (hne : A.Nonempty) : Odd (R A).card := by
    apply qodd hm ns (div A ha) _ (no_nine A (prime A ha))
    intro e
    obtain ⟨p,hp⟩ := hne
    have h : p ∣ D A := dvd_prod_of_mem (fun i => i) hp
    rw [e] at h
    exact (prime A ha p hp).not_dvd_one h
  apply (face_bound U R m1 m2 base odd W hw).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro q hq
  obtain ⟨hp,h8,hdiv⟩ := (root U (Subset.refl U) q).mp hq
  exact (qmem hm).mpr ⟨hp,h8,hdiv.trans (odd_lift hm (div U (Subset.refl U)))⟩

/-- Each root outside 3 in the indicated residue classes uses a separate
factor of three, immediately or one step further down the divisor chain. -/
lemma root_budget {m j : ℕ} {P T : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hj : 3^(1+j) ∣ 2^m+1)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2^m+1 ∧ (q%8 = 3 ∨ q%3 = 2)) :
    T.card + j ≤ 7 := by
  have hk := prime_dvd_prime_pow (e := 11) Nat.prime_three
  obtain ⟨down, root, uniq, excl, _, _, via, _⟩ := facts hP hk E
  have out {p : ℕ} (hp : p ≠ 3) : p ∉ ({3} : Finset ℕ) := by simpa
  have h67 : 67 ∈ P := via 67 (by norm_num) (by decide) (out (by decide)) (by norm_num)
  have h661 : 661 ∈ P := via 661 (by norm_num) (by decide) (out (by decide)) (by norm_num)
  have h17 : 17 ∈ P := down 17 (by norm_num) (by decide) (out (by decide)) _ h67 (by norm_num)
  have h331 : 331 ∈ P := down 331 (by norm_num) (by decide) (out (by decide)) _ h661 (by norm_num)
  have h83 : 83 ∈ P := down 83 (by norm_num) (by decide) (out (by decide)) _ h331 (by norm_num)
  have inP (q) (h : q ∈ T) : q ∈ P := by
    obtain ⟨p,x,y,d,_⟩ := hT q h
    exact root q p x (out y) d
  have free (q) (h : q ∈ T) : ∀ r ∈ P, ¬ q ∣ r + 1 := by
    obtain ⟨p,x,y,d,_⟩ := hT q h
    exact excl q p x (out y) d
  have pay (q) (h : q ∈ T) :
      ∃ r ∈ P, r % 3 = 2 ∧ (r = q ∨ r ∣ q+1) := by
    by_cases h2 : q%3 = 2
    · exact ⟨q,inP q h,h2,Or.inl rfl⟩
    obtain ⟨prime,_,ne,_,mod⟩ := hT q h
    have nz : ¬3 ∣ q := fun h3 =>
      ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp h3).symm
    have h8 := mod.resolve_right h2
    have e4 : 4 * ((q+1)/4) = q+1 := by omega
    obtain ⟨r,pr,dr,mr⟩ := exists_prime_mod3 ((q+1)/4) (by omega)
    have rn : r ≠ 2 := by rintro rfl; omega
    have rd : r ∣ q+1 := by rw [← e4]; exact dr.mul_left _
    exact ⟨r,down r pr rn (out (by omega)) q (inP q h) rd,mr,Or.inr rd⟩
  choose! f fp fm fe using pay
  have inj : Set.InjOn f ↑T := by
    intro x hx y hy h
    have hfp := hP _ (fp _ hx)
    have fn : f x ≠ 3 := by have := fm _ hx; omega
    have ex := fe _ hx
    have ey := fe _ hy
    rw [← h] at ey
    rcases ex with e|e <;> rcases ey with e'|e'
    · exact e.symm.trans e'
    · exact False.elim (free x hx y (inP y hy) (e ▸ e'))
    · exact False.elim (free y hy x (inP x hx) (e' ▸ e))
    · exact uniq _ hfp.1 hfp.2 (out fn) _ (inP x hx) _ (inP y hy) e e'
  have separate (q) (h : q ∈ T) : f q ≠ 17 ∧ f q ≠ 83 := by
    have hfp := hP _ (fp q h)
    have fn : f q ≠ 3 := by have := fm q h; omega
    have key (r : ℕ) (hr : r ∈ P) (dr : f q ∣ r+1) : q = r := by
      rcases fe q h with e|e
      · exact False.elim (free q h r hr (e ▸ dr))
      exact uniq _ hfp.1 hfp.2 (out fn) q (inP q h) r hr e dr
    constructor
    · intro h17'
      have eq := key 67 h67 (by rw [h17']; norm_num)
      have hd := (hT q h).2.2.2.1
      rw [eq] at hd
      exact S_sq hP hk E (by norm_num : Nat.Prime 67) (by decide) (out (by decide))
        ((mul_dvd_mul hd (by norm_num : 67 ∣ 1 + 3^11)).mul_right _)
    · intro h83'
      have eq := key 331 h331 (by rw [h83']; norm_num)
      exact free q h 661 h661 (by rw [eq]; norm_num)
  let X : Finset ℕ := {17,83}
  have dis : Disjoint (T.image f) X := by
    apply Finset.disjoint_left.mpr
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    simp [X, (separate q hq).1, (separate q hq).2]
  have sub : T.image f ∪ X ⊆ P := by
    apply union_subset
    · intro x hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      exact fp q hq
    · exact insert_subset h17 (singleton_subset_iff.mpr h83)
  have image : 3 ^ T.card ∣ ∏ p ∈ T.image f, (p+1) := by
    rw [prod_image inj, ← prod_const]
    apply prod_dvd_prod_of_dvd
    intro q h
    have := fm _ h
    omega
  have forced : 3^3 ∣ ∏ p ∈ X, (p+1) := by norm_num [X, prod_insert]
  by_contra! h
  apply budget_kernel3 hP h3P E sub
  rw [prod_union dis]
  apply Dvd.dvd.trans (pow_dvd_pow 3 (show 11 + 1 ≤ (1+j)+(T.card+3) by omega))
  rw [pow_add, pow_add 3 T.card]
  exact mul_dvd_mul hj (mul_dvd_mul image forced)

/-- Move a set of charges from a divisor of m up to m. Each additional
factor outside 1 mod 3 contributes a further charge, even with repetition. -/
lemma lift_budget {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : Odd m) (ns : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ¬ q*q ∣ 2^m+1)
    (L : List ℕ) {d j : ℕ} {T : Finset ℕ} (hd : d * L.prod ∣ m)
    (hj : 3^(1+j) ∣ 2^d+1)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2^d+1 ∧ (q%8 = 3 ∨ q%3 = 2)) :
    T.card + j + (L.filter fun p => p % 3 != 1).length ≤ 7 := by
  induction L generalizing d j T with
  | nil =>
    simp only [List.prod_nil, mul_one] at hd
    have h := odd_lift hm hd
    apply root_budget hP h3P E (hj.trans h)
    intro q hq
    obtain ⟨a,b,c,r,t⟩ := hT q hq
    exact ⟨a,b,c,r.trans h,t⟩
  | cons p L ih =>
    rw [List.prod_cons, ← mul_assoc] at hd
    have mul : d*p ∣ m := (dvd_mul_right _ _).trans hd
    have hop := hm.of_dvd_nat ((dvd_mul_left p d).trans mul)
    obtain ⟨Q,eq,mod⟩ := exists_quot_mod (z := 2^d) hop
    have prod : 2^(d*p)+1 = (2^d+1)*Q := by rw [pow_mul, add_comm _ 1]; exact eq
    have dv : 2^d+1 ∣ 2^(d*p)+1 := ⟨Q,prod⟩
    have move (q) (hq : q ∈ T) : q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2^(d*p)+1 ∧
        (q%8 = 3 ∨ q%3 = 2) := by
      obtain ⟨a,b,c,r,t⟩ := hT q hq
      exact ⟨a,b,c,r.trans dv,t⟩
    have rem : Q % 3 = p % 3 :=
      Nat.ModEq.of_dvd (sum_three (hm.of_dvd_nat ((dvd_mul_right d p).trans mul))) mod
    by_cases h1 : p%3 = 1
    · simpa [h1] using ih hd (hj.trans dv) move
    have len : ((p::L).filter fun x => x%3 != 1).length =
        (L.filter fun x => x%3 != 1).length + 1 := by simp [h1]
    rw [len]
    by_cases h0 : p%3 = 0
    · have hj' : 3^(1+(j+1)) ∣ 2^(d*p)+1 := by
        rw [← add_assoc, pow_succ, prod]
        exact mul_dvd_mul hj (Nat.dvd_of_mod_eq_zero (rem.trans h0))
      have := ih hd hj' move
      omega
    obtain ⟨q,hq,qQ,qmod⟩ := exists_prime_mod3 Q (by omega)
    have new : q ∣ 2^(d*p)+1 := qQ.trans (prod ▸ dvd_mul_left Q (2^d+1))
    have q2 : q ≠ 2 := by
      rintro rfl
      have : d*p ≠ 0 := by have := Nat.odd_iff.mp (hm.of_dvd_nat mul); omega
      have := dvd_pow_self 2 this
      omega
    have fresh : q ∉ T := by
      intro hqT
      apply ns q hq q2 (by omega)
      apply Dvd.dvd.trans _ (odd_lift hm mul)
      rw [prod]
      exact mul_dvd_mul (hT q hqT).2.2.2.1 qQ
    have h := ih (T := insert q T) hd (hj.trans dv) (by
      intro r hr
      rcases mem_insert.mp hr with rfl|hr
      · exact ⟨hq,q2,by omega,new,.inr qmod⟩
      exact move _ hr)
    rw [card_insert_of_notMem fresh] at h
    omega

lemma smem {q m : ℕ} (hm : Odd m) :
    q ∈ (((2^m+1)/3 : ℕ).primeFactors.filter fun p => p % 24 ≠ 1) ↔
      q.Prime ∧ q % 24 ≠ 1 ∧ 3*q ∣ 2^m+1 := by
  have h0 : (2^m+1)/3 ≠ 0 := by
    have := Nat.le_of_dvd (by positivity) (sum_three hm)
    omega
  rw [mem_filter, Nat.mem_primeFactors, Nat.dvd_div_iff_mul_dvd (sum_three hm)]
  tauto

lemma extra_count {d m : ℕ} (hm : Odd m) (hd : d ∣ m) :
    let R (u : ℕ) := ((2^u+1)/3 : ℕ).primeFactors.filter fun p => p%8 = 3
    let S (u : ℕ) := ((2^u+1)/3 : ℕ).primeFactors.filter fun p => p%24 ≠ 1
    (S d).card + (R m).card ≤ (S m).card + (R d).card := by
  intro R S
  have sub (u) : R u ⊆ S u := by
    intro q hq
    obtain ⟨h,h8⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨h,by omega⟩
  have le : S d \ R d ⊆ S m \ R m := by
    intro q hq
    obtain ⟨h,no⟩ := mem_sdiff.mp hq
    obtain ⟨hp,h24,hdv⟩ := (smem (hm.of_dvd_nat hd)).mp h
    refine mem_sdiff.mpr ⟨(smem hm).mpr ⟨hp,h24,hdv.trans (odd_lift hm hd)⟩, fun e => ?_⟩
    exact no ((qmem (hm.of_dvd_nat hd)).mpr ⟨hp,((qmem hm).mp e).2.1,hdv⟩)
  have := card_le_card le
  have := card_sdiff_add_card_eq_card (sub d)
  have := card_sdiff_add_card_eq_card (sub m)
  omega

/-- The squarefree faces and the remaining layers spend the same seven
units. In particular there are at most three distinct prime divisors of m.
At three, no prime outside 1 mod 3 can occur a second time. -/
lemma radical_budget {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p)
    (hm : Odd m) :
    let D := ∏ p ∈ m.primeFactors, p
    let R := (((2^D+1)/3 : ℕ).primeFactors.filter fun p => p % 24 ≠ 1)
    let t := ((m/D).primeFactorsList.filter fun p => p % 3 != 1).length
    2 ^ m.primeFactors.card ≤ R.card + 1 ∧ R.card + t ≤ 7 ∧
      2 ^ m.primeFactors.card + t ≤ 8 ∧ m.primeFactors.card ≤ 3 ∧
    ∀ W ⊆ m.primeFactors, 2 ^ m.primeFactors.card +
      (((2^(∏ p ∈ W, p)+1)/3 : ℕ).primeFactors.filter fun p => p % 24 ≠ 1).card ≤
      R.card + 2 ^ W.card := by
  intro D R t
  have hk := prime_dvd_prime_pow (e := 11) Nat.prime_three
  have ns (q) (hp : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) : ¬ q*q ∣ 2^m+1 := by
    intro hd
    exact S_sq hP hk E hp h2 (by simpa) ((hd.mul_right _).mul_right _)
  have dm : D ∣ m := Nat.prod_primeFactors_dvd m
  have od := hm.of_dvd_nat dm
  have lift := odd_lift hm dm
  have allW :
    ∀ W ⊆ m.primeFactors, 2 ^ m.primeFactors.card +
      (((2^(∏ p ∈ W, p)+1)/3 : ℕ).primeFactors.filter fun p => p % 24 ≠ 1).card ≤
      R.card + 2 ^ W.card := by
    have h := many_roots D od (fun q hp h2 h3 e => ns q hp h2 h3 (e.trans lift))
    have same : D.primeFactors = m.primeFactors :=
      Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    rw [same] at h
    intro W hw
    have e := extra_count od (prod_dvd_prod_of_subset W m.primeFactors (fun i => i) hw)
    have := h W hw
    dsimp only [R] at *
    omega
  have low : 2 ^ m.primeFactors.card ≤ R.card + 1 := by
    simpa using allW ∅ (empty_subset _)
  have hmd : D*(m/D) = m := Nat.mul_div_cancel' dm
  have div : D * (m/D).primeFactorsList.prod ∣ m := by
    have ne : m/D ≠ 0 := by
      intro e
      rw [e,mul_zero] at hmd
      have := Nat.odd_iff.mp hm
      omega
    rw [Nat.prod_primeFactorsList ne,hmd]
  have charged (q) (hq : q ∈ R.erase 3) :
      q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2^D+1 ∧ (q%8 = 3 ∨ q%3 = 2) := by
    obtain ⟨h3,hr⟩ := mem_erase.mp hq
    obtain ⟨hp,h8,hd⟩ := (smem od).mp hr
    have hd' := (dvd_mul_left q 3).trans hd
    have h := neg_two od hp hd'
    have h0 : ¬ 3 ∣ q := fun e => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp e).symm
    exact ⟨hp,by omega,h3,hd',by omega⟩
  have high : R.card + t ≤ 7 := by
    by_cases h : 3 ∈ R
    · have he : 3^(1+1) ∣ 2^D+1 := ((smem od).mp h).2.2
      have cap := lift_budget hP h3P E hm ns _ div he charged
      have pos := card_pos.mpr (show R.Nonempty from ⟨3,h⟩)
      rw [card_erase_of_mem h] at cap
      change _ + t ≤ 7 at cap
      omega
    · have he : 3^(1+0) ∣ 2^D+1 := by simpa using sum_three od
      have cap := lift_budget hP h3P E hm ns _ div he charged
      rw [erase_eq_of_notMem h] at cap
      exact cap
  refine ⟨low, high, by omega, ?_,allW⟩
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ m.primeFactors.card from h)
  omega

lemma progression {p q : ℕ} (hp : p.Prime) (hp19 : p%24 = 19)
    (hq : q.Prime) (hq8 : q%8 = 3) (hd : 3*q ∣ 2^p+1) :
    ∃ v : ℕ, q = (8*v+6)*p+1 := by
  have q3 : q ≠ 3 := by
    rintro rfl
    have e := (show (2 : ℕ)^6 ≡ 1 [MOD 9] by decide).pow (p/6)
    rw [← pow_mul,one_pow] at e
    have ee := e.mul_right 2
    rw [← pow_succ, show 6*(p/6)+1 = p by omega, one_mul] at ee
    change 2^p % 9 = 2 at ee
    change 9 ∣ 2^p+1 at hd
    omega
  have h2 : q % 2 = 1 := by omega
  have fer := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr h2))
  rw [Nat.totient_prime hq] at fer
  have dv : q ∣ 2^(q-1)-1 :=
    (Nat.modEq_iff_dvd' (show 1 ≤ 2^(q-1) from Nat.one_le_pow _ _ (by decide))).mp fer.symm
  have sq : q ∣ 2^(2*p)-1 := by
    rw [mul_comm 2, pow_mul, show (2^p)^2-1=(2^p+1)*(2^p-1) by
      simpa using Nat.sq_sub_sq (2^p) 1]
    exact ((dvd_mul_left q 3).trans hd).mul_right _
  have h : p ∣ q-1 := by
    by_contra n
    have hx := Nat.dvd_gcd sq dv
    rw [Nat.pow_sub_one_gcd_pow_sub_one,
      (hp.coprime_iff_not_dvd.mpr n).gcd_mul_right_cancel,
      Nat.gcd_eq_left (show 2 ∣ q-1 by omega)] at hx
    exact q3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hx)
  obtain ⟨k,hk⟩ := h
  have mod : (p*k)%8 = 2 := by omega
  rw [Nat.mul_mod,show p%8 = 3 by omega] at mod
  have ek : 8*(k/8)+6 = k := by omega
  use k/8
  rw [ek,mul_comm k p]
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n h aux top only val odd low sieve distinct count p hlist p19
  have hn : n ≠ 0 := h.2.ne'
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr h2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hr)
    have lt : ¬ 2 ≤ n.factorization r := fun e =>
      hr3 ((only r).mp ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn).mpr e⟩)
    omega
  obtain ⟨hP,E⟩ := kernel_balance_one h h3 (by decide) simple
  rw [val,Nat.factorization_def n Nat.prime_two] at E
  have out : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  let m := padicValNat 2 n
  let S := fun d : ℕ => ((2^d+1)/3 : ℕ).primeFactors.filter fun q => q%24 ≠ 1
  let D := ∏ r ∈ m.primeFactors, r
  let t := ((m/D).primeFactorsList.filter fun r => r%3 != 1).length
  have hm : Odd m := Nat.odd_iff.mpr odd
  have pm : p ∈ m.primeFactors := by
    have hp := (List.mem_filter.mp hlist).1
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,
      Nat.dvd_of_mem_primeFactorsList hp,by unfold m; omega⟩
  have hp := Nat.prime_of_mem_primeFactors pm
  have hd := Nat.dvd_of_mem_primeFactors pm
  have ns (q) (hq : q.Prime) (h2 : q ≠ 2) (hq3 : q ≠ 3) : ¬ q*q ∣ 2^m+1 := by
    intro e
    exact S_sq hP (prime_dvd_prime_pow (e := 11) Nat.prime_three) E hq h2 (by simpa)
      ((e.mul_right _).mul_right _)
  have hnine : ¬ 9 ∣ p := by omega
  have prod : (∏ q ∈ S p, q)%24 = 19 := exceptional_product p19 (quotient_sq hm ns hd hnine)
  have eq : (S p).filter (fun q => q%8 = 3) =
      ((2^p+1)/3 : ℕ).primeFactors.filter (fun q => q%8 = 3) := by
    ext q
    simp only [S,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩
  have parity : Odd ((S p).filter fun q => q%8 = 3).card := by
    rw [eq]
    exact qodd hm ns hd hp.ne_one hnine
  have form (q) (hq : q ∈ S p) (h8 : q%8 = 3) : ∃ v : ℕ, q = (8*v+6)*p+1 := by
    obtain ⟨hq',_,hd'⟩ := (smem (hm.of_dvd_nat hd)).mp hq
    exact progression hp p19 hq' h8 hd'
  obtain ⟨lower,upper,_,rank,faces⟩ := radical_budget hP out E hm
  have single : 2^m.primeFactors.card + (S p).card ≤ (S D).card + 2 := by
    simpa only [prod_singleton,card_singleton,pow_one] using
      faces {p} (singleton_subset_iff.mpr pm)
  change 2^m.primeFactors.card ≤ (S D).card + 1 at lower
  change (S D).card + t ≤ 7 at upper
  change m.primeFactors.card ≤ 3 at rank
  have nonzero := card_pos.mpr (show m.primeFactors.Nonempty from ⟨p,pm⟩)
  rcases (show m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 ∨ m.primeFactors.card = 3 by omega)
    with k|k|k
  · rw [k] at single
    exact (hA n h aux top only val odd low sieve distinct count k p pm p19 (show (S p).card ≤ 7 by omega)
      prod parity form).trans (le_max_left _ _)
  · rw [k] at lower single
    exact (hB n h aux top only val odd low sieve distinct count k (show 3 ≤ (S D).card by omega) upper p pm p19
      (show (S p).card + 2 ≤ (S D).card by omega)
      (show (S p).card + t ≤ 5 by omega) prod parity form).trans
      ((le_max_left B C).trans (le_max_right A _))
  · rw [k] at lower single
    have sz : (S p).card = 1 := by
      obtain ⟨v,hv⟩ := parity
      have := card_filter_le (S p) (fun q => q%8 = 3)
      omega
    obtain ⟨q,hq⟩ := card_eq_one.mp sz
    have q19 : q%24 = 19 := by rwa [hq,prod_singleton] at prod
    have prog := rigid p19 q19 (form q (by rw [hq]; simp) (by omega))
    exact (hC n h aux top only val odd low sieve distinct count k
      (show (S D).card = 7 by omega) (show t = 0 by omega)
      p pm p19 q hq q19 prog).trans ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1_H4_R41_H4_R1
