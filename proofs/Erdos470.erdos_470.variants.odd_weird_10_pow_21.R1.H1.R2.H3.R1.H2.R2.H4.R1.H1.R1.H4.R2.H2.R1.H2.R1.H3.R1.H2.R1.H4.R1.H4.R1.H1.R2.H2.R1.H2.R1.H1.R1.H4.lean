import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Tauto

-- Credit: @ordinarybob
-- Ordered factorisation and divisor-coverage engine adapted from merged Erdos470 proofs,
-- accelerated with structural-fuel fastGcd and direct rem=2 checkLastFast verification.

/-
Closes remainder H4 (e5>=3, e11=1, e11>=3, e67>=2, p1<=1065, p1>=1455, and p1 in [1231..1453]).
-/

set_option maxHeartbeats 400000000 in
section
set_option maxRecDepth 2048 in
section

namespace OMA.OddWeirdSplit_H4

open Finset ArithmeticFunction
open scoped BigOperators

def LIMIT : ℕ := 10 ^ 21

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]

lemma powSum_mono_ratio {p : ℕ} (_hp : 2 ≤ p) {a b : ℕ} (hab : a ≤ b) :
    powSum p a * p ^ b ≤ powSum p b * p ^ a := by
  induction hab with
  | refl => exact le_refl _
  | @step m hm ih =>
    rw [powSum, pow_succ]
    have h1 := Nat.mul_le_mul_right p ih
    have h2 : powSum p a * (p ^ m * p) = powSum p a * p ^ m * p := by ring
    have h3 : (powSum p m * p + 1) * p ^ a = powSum p m * p ^ a * p + p ^ a := by ring
    omega

lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]; ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]; ring
  have hsu : 1 ≤ sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hu0)
  omega

-- Subset-sum coverage parameterized by C.

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero => exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        exact ⟨dvd_mul_of_dvd_left hd1 _, lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))⟩
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        rw [pow_succ, ← mul_assoc, mul_comm p d]
        exact ⟨mul_dvd_mul hd1 dvd_rfl, Nat.mul_lt_mul_of_pos_right hd2 hp.pos⟩
    · rw [pow_succ']
      calc p * p ^ k * S = p * (p ^ k * S) := by ring
        _ ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
        _ ≤ SA + p * SE := Nat.le_add_left _ _
    · exact covered_mul_add hp.two_le hC hdisj hSA hSE hcovA hcovE hstepA hSE_ge2C

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

inductive Grow (C : ℕ) (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow C P P
  | step {D : Finset ℕ} {d : ℕ} : Grow C P D → d ∉ D →
      2 * C + d ≤ (∑ x ∈ D, x) + 1 → Grow C P (insert d D)

lemma Grow.covered {C : ℕ} {P D : Finset ℕ} (h : Grow C P D)
    (hP : Covered P C ((∑ x ∈ P, x) - C)) (hCP : C ≤ ∑ x ∈ P, x) :
    Covered D C ((∑ x ∈ D, x) - C) ∧ C ≤ ∑ x ∈ D, x := by
  induction h with
  | start => exact ⟨hP, hCP⟩
  | @step D d hD hd hb ih =>
    have hge : C ≤ ∑ x ∈ insert d D, x := by rw [Finset.sum_insert hd]; omega
    refine ⟨?_, hge⟩
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - C = (∑ x ∈ D, x) - C + d by omega]
    exact subsetSumIntervalInsert hd ih.1 (by omega)

lemma checkGreedy_grow {C : ℕ} {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy C (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow C P D → Grow C P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy C (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.step hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]; tauto
    rwa [heq] at hg

def baseNumberB : ℕ := 165825

def baseDivsB : List ℕ :=
  let ds := ((([1, 3, 9]).flatMap (fun x => [x, x * 5, x * 25])).flatMap (fun x => [x, x * 11])).flatMap (fun x => [x, x * 67])
  insSort (ds.filter (· < baseNumberB))

def checkBaseB (C pmax k : ℕ) : Bool :=
  let M := baseNumberB
  let ds := baseDivsB
  let pref := ds.take k
  let S := ds.sum
  strictlyInc ds &&
  ds.all (fun d => M % d == 0 && decide (d < M)) &&
  pref.all (fun d => decide (2 * C + pmax * d ≤ S + 1)) &&
  decide (2 * M + 3 * C ≤ 3 * S) &&
  decide (2 * C ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) C (pref.sum - C) &&
  checkGreedy C pref.sum (ds.drop k)

def Extendable (C pmax : ℕ) (P : Finset ℕ) (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow C P D ∧
    (∀ d ∈ P, 2 * C + pmax * d ≤ (∑ x ∈ D, x) + 1) ∧
    2 * m + 3 * C ≤ 3 * ∑ d ∈ D, d

lemma baseSeedB {C pmax k : ℕ} (hchk : checkBaseB C pmax k = true) :
    ∃ P : Finset ℕ, C ≤ ∑ d ∈ P, d ∧
      Covered P C ((∑ d ∈ P, d) - C) ∧ Extendable C pmax P baseNumberB := by
  set M := baseNumberB with hM
  set ds := baseDivsB with hds
  set pref := ds.take k with hpref
  set rest := ds.drop k with hrest
  simp only [checkBaseB, ← hM, ← hds, ← hpref, ← hrest, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsmall⟩, hratio⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop k ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hsumP : ∑ d ∈ pref.toFinset, d = pref.sum := by simpa using List.sum_toFinset id hpnd
  have hsumD : ∑ d ∈ ds.toFinset, d = ds.sum := by simpa using List.sum_toFinset id hnd
  refine ⟨pref.toFinset, by omega, ?_, ds.toFinset, ?_, ?_, ?_, hsumD.symm ▸ hratio⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_grow (by rwa [hsumP]) hrnd hdisj .start
  · intro d hd
    rw [hsumD]
    exact hsmall d (List.mem_toFinset.mp hd)

lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

lemma grow_union_of_small {C : ℕ} {P D E : Finset ℕ} (hD : Grow C P D)
    (hsmall : ∀ d ∈ E, 2 * C + d ≤ (∑ x ∈ D, x) + 1) :
    Grow C P (D ∪ E) := by
  induction E using Finset.induction_on with
  | empty => simpa using hD
  | @insert d E _ ih =>
    have hg := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx))
    have hd := hsmall d (Finset.mem_insert_self d E)
    have hsum := Finset.sum_le_sum_of_subset (f := id) (Finset.subset_union_left (s₁ := D) (s₂ := E))
    change (∑ x ∈ D, x) ≤ ∑ x ∈ D ∪ E, x at hsum
    rw [Finset.union_insert]
    by_cases hm : d ∈ D ∪ E
    · simpa [Finset.insert_eq_of_mem hm] using hg
    · exact hg.step hm (by omega)

lemma grow_union_image {C : ℕ} {P D E : Finset ℕ} {p : ℕ} (hC : 1 ≤ C) (hp : 0 < p) (hD : Grow C P D)
    (hE : Grow C P E) (hsmall : ∀ d ∈ P, 2 * C + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow C P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply grow_union_of_small hD
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hsmall x hx
  | @step E d _ _ hstep ih =>
    rw [Finset.image_insert, Finset.union_insert]
    by_cases hd : p * d ∈ D ∪ E.image (p * ·)
    · simpa [Finset.insert_eq_of_mem hd] using ih
    · apply ih.step hd
      have hsum := Finset.sum_le_sum_of_subset (f := id)
        (Finset.subset_union_right (s₁ := D) (s₂ := E.image (p * ·)))
      change (∑ x ∈ E.image (p * ·), x) ≤ ∑ x ∈ D ∪ E.image (p * ·), x at hsum
      rw [scale_sum hp] at hsum
      have hb := Nat.mul_le_mul_left p hstep
      nlinarith only [hb, hsum, hp, hC]

lemma extend_once {C pmax : ℕ} {P : Finset ℕ} {m p : ℕ} (hC : 1 ≤ C) (hp : 0 < p) (hple : p ≤ pmax)
    (hm : Extendable C pmax P m) : Extendable C pmax P (m * p) := by
  obtain ⟨D, hD, hg, hsmall, hmass⟩ := hm
  have hs : ∀ d ∈ P, 2 * C + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have h1 := hsmall d hd
    have h2 := Nat.mul_le_mul_right d hple
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id) (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, grow_union_image hC hp hg hg hs, ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hd)
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_mul_of_dvd_left h1 _, h2.trans_le (Nat.le_mul_of_pos_right m hp)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hx)
      rw [mul_comm p x]
      exact Nat.mem_properDivisors.mpr
        ⟨mul_dvd_mul h1 dvd_rfl, Nat.mul_lt_mul_of_pos_right h2 hp⟩
  · intro d hd
    have := hsmall d hd
    omega
  · have hpm := Nat.mul_le_mul_left p hmass
    nlinarith only [hpm, hSE, hp]

lemma extend_pow {C pmax : ℕ} {P : Finset ℕ} {m p : ℕ} (hC : 1 ≤ C) (hp : 0 < p) (hple : p ≤ pmax)
    (hm : Extendable C pmax P m) (k : ℕ) : Extendable C pmax P (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend_once hC hp hple ih

structure TailData (n m s a : ℕ) : Prop where
  prime : s.Prime
  exp : 1 ≤ a
  free : ¬ s ∣ m
  eq_mul : n = m * s ^ a
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma TailData.m_pos {n m s a : ℕ} (h : TailData n m s a) : 0 < m := by
  have hp := h.abundant.pos
  rw [h.eq_mul] at hp
  exact Nat.pos_of_mul_pos_right hp

lemma TailData.sigma_mul {n m s a d b : ℕ} (h : TailData n m s a) (hd : d ∣ m) :
    sigma 1 (d * s ^ b) = sigma 1 d * powSum s b := by
  have hc := h.prime.coprime_iff_not_dvd.mpr (fun hs => h.free (hs.trans hd))
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right b), powSum_eq_sigma h.prime]

lemma TailData.sigma_eq {n m s a : ℕ} (h : TailData n m s a) :
    sigma 1 n = sigma 1 m * powSum s a := by
  conv_lhs => rw [h.eq_mul]
  exact h.sigma_mul dvd_rfl

lemma TailData.eq_of_nondef {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ n) (hnd : 2 * d ≤ sigma 1 d) : d = n := by
  have hle := Nat.le_of_dvd h.abundant.pos hd
  by_contra hne
  exact (not_le_of_gt (sigma_deficient h.primitive hd (lt_of_le_of_ne hle hne))) hnd

lemma TailData.prefix_deficient {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ m) : sigma 1 d < 2 * d := by
  have hpow : s ≤ s ^ a := by simpa using Nat.pow_le_pow_right h.prime.pos h.exp
  have hp := h.prime.two_le
  have hlt : m < n := by
    rw [h.eq_mul]
    have := Nat.mul_lt_mul_of_pos_left (show 1 < s ^ a by omega) h.m_pos
    simpa using this
  exact sigma_deficient h.primitive ((dvd_mul_of_dvd_left hd _).trans h.eq_mul.symm.dvd)
    ((Nat.le_of_dvd h.m_pos hd).trans_lt hlt)

lemma TailData.tail_ratio {n m s a : ℕ} (h : TailData n m s a) :
    2 * m * (s - 1) < sigma 1 m * s := by
  have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
  rw [← sigma_one_apply, h.sigma_eq] at hab
  rw [h.eq_mul] at hab
  have hpos : 0 < s - 1 := by have := h.prime.two_le; omega
  have hx := Nat.mul_lt_mul_of_pos_right hab hpos
  have hy := Nat.mul_le_mul_left (sigma 1 m) (sigma_prime_pow_mul_pred_lt h.prime a).le
  rw [← powSum_eq_sigma h.prime] at hy
  apply Nat.lt_of_mul_lt_mul_right (a := s ^ a)
  linarith only [hx, hy]

lemma TailData.tail_gap_lt {n m s a : ℕ} (h : TailData n m s a) :
    s * (2 * m - sigma 1 m) < 2 * m := by
  have hm := h.prefix_deficient (d := m) dvd_rfl
  have hs := h.prime.two_le
  have hh := h.tail_ratio
  zify [hm.le, show 1 ≤ s by omega] at hh ⊢
  linarith only [hh]

lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']

-- Primality test & prime-stepped tail bounds.

def oddAtLeast (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p

def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d = 0 then false
    else trial p fuel (d + 2)

def sieveProduct : ℕ := 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130

def isPrimeB (p : ℕ) : Bool :=
  if p < 2 then false
  else if p = 2 then true
  else if p % 2 = 0 then false
  else if p < 10000 then trial p 50 3
  else if p.gcd sieveProduct ≠ 1 then false
  else if p < 349 * 349 then true
  else trial p 10000 349

def sieveFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347]

lemma sieveProduct_eq : sieveProduct = sieveFactors.prod := by decide +kernel

lemma sieveFactors_small : ∀ x ∈ sieveFactors, 0 < x ∧ x < 349 := by
  have h : sieveFactors.all (fun x => decide (0 < x ∧ x < 349)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

lemma prime_not_dvd_prod_of_lt {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hsmall : ∀ x ∈ ps, 0 < x ∧ x < p) : ¬ p ∣ ps.prod := by
  induction ps with
  | nil => simpa using hp.not_dvd_one
  | cons q qs ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hd | hd
    · exact (not_le_of_gt (hsmall q (by simp)).2) (Nat.le_of_dvd (hsmall q (by simp)).1 hd)
    · exact ih (fun x hx => hsmall x (by simp [hx])) hd

lemma trial_of_prime {p : ℕ} (hp : p.Prime) (fuel d : ℕ) (hd : 2 ≤ d) :
    trial p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [trial]
    split
    · rfl
    · rename_i h
      rw [if_neg]
      · exact ih (d + 2) (by omega)
      · intro hmod
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · omega
        · subst d; have := hp.two_le; nlinarith

lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  unfold isPrimeB
  have hp2 : 2 ≤ p := hp.two_le
  rw [if_neg (by omega)]
  by_cases h2 : p = 2
  · rw [if_pos h2]
  · rw [if_neg h2]
    have hodd : p % 2 ≠ 0 := by
      intro hmod
      exact h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero hmod)).symm
    rw [if_neg hodd]
    split
    · exact trial_of_prime hp _ _ (by decide)
    · rename_i hlo
      have hnd : ¬ p ∣ sieveProduct := by
        rw [sieveProduct_eq]
        exact prime_not_dvd_prod_of_lt hp _ (fun x hx =>
          ⟨(sieveFactors_small x hx).1, (sieveFactors_small x hx).2.trans_le (by omega)⟩)
      rw [if_neg (not_not.mpr (hp.coprime_iff_not_dvd.mpr hnd))]
      split
      · rfl
      · exact trial_of_prime hp _ _ (by decide)

lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq; omega

lemma oddAtLeast_ge (x : ℕ) : x ≤ oddAtLeast x := by unfold oddAtLeast; split <;> omega
lemma oddAtLeast_le {x p : ℕ} (hle : x ≤ p) (hp : Odd p) : oddAtLeast x ≤ p := by
  obtain ⟨a, ha⟩ := hp; unfold oddAtLeast; split <;> omega
lemma oddAtLeast_odd (x : ℕ) : Odd (oddAtLeast x) := by
  refine ⟨x / 2, ?_⟩; unfold oddAtLeast; split <;> omega

def oddNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => p * oddNum k (p + 2)

def oddDen : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => (p - 1) * oddDen k (p + 2)

def dead (k lo m T : ℕ) : Bool :=
  let N := oddNum k lo
  decide (LIMIT ≤ m * N) || decide (T * N ≤ 2 * m * oddDen k lo)

def modCoeff (hmax Q T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, a, b, u, v =>
    if b = 0 || hmax * v ≥ T then 0
    else if b * Q + hmax * v < T then v
    else
      let q := a / b
      let r := a % b
      if r = 0 then 0
      else modCoeff hmax Q T fuel r (b % r) (u + q * v) (v + (b / r) * (u + q * v))

def fastGcd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, b => if b = 0 then a else fastGcd fuel b (a % b)

lemma fastGcd_dvd : ∀ (fuel a b : ℕ), fastGcd fuel a b ∣ a ∧ fastGcd fuel a b ∣ b
  | 0, _, _ => ⟨one_dvd _, one_dvd _⟩
  | fuel + 1, a, b => by
    rw [fastGcd]
    split
    · rename_i hb; subst hb; exact ⟨dvd_rfl, dvd_zero a⟩
    · have ih := fastGcd_dvd fuel b (a % b)
      refine ⟨?_, ih.1⟩
      have hmod : b * (a / b) + a % b = a := Nat.div_add_mod a b
      conv_rhs => rw [← hmod]
      exact dvd_add (dvd_mul_of_dvd_left ih.1 _) ih.2

def skipExcess (holes : List ℕ) (hmax m T : ℕ) : Bool :=
  let g := fastGcd 120 (2 * m) T
  if hmax < g || holes.all (fun e => decide (e % g ≠ 0)) then true
  else if 1000000000 ≤ m then
    let Q := (LIMIT - 1) / m
    let v := modCoeff hmax Q T 40 T (2 * m - T) 0 1
    decide (0 < v) && decide ((v * (2 * m) % T) * Q + hmax * v < T)
  else false

def checkPowers (holes : List ℕ) (hmax m T p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let N := m * p ^ e
    let S := T * powSum p e
    if LIMIT ≤ N then true
    else if 2 * N ≤ S then
      let ex := S - 2 * N
      decide (hmax < ex) || holes.all (· != ex)
    else checkPowers holes hmax m T p fuel (e + 1)

def checkLast (C : ℕ) (holes : List ℕ) (hmax : ℕ) (done : Bool) (lo m T : ℕ) : Bool :=
  let g := 2 * m - T
  let hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m)
  if hi < lo then true
  else decide ((hi + 1) * (3 * C) ≤ 2 * m) &&
    (if done then true else
      let p := (T - 1) / g
      let q := T / g + 1
      decide (hmax < g) &&
      (if p < lo || LIMIT ≤ m * p || hmax < T - p * g || holes.all (· != (T - p * g)) then true else !isPrimeB p) &&
      (if q < lo || 2 * m ≤ q * g || LIMIT ≤ m * q * q then true
        else if !isPrimeB q then true else checkPowers holes hmax m T q 20 2))

def scanPow (test : ℕ → ℕ → Bool) (p m T reserve : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, P, S =>
    let M := m * P
    let R := T * S
    if LIMIT ≤ M * reserve || 2 * M ≤ R then true
    else test M R && scanPow test p m T reserve k (P * p) (S * p + 1)

def walkOdd (prune test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, lo =>
    if test lo then walkOdd prune test cnt (lo + 2) else prune lo

def scanOdd (prune test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, cnt =>
    if prune lo then true
    else if cnt ≤ 24 then walkOdd prune test cnt lo
    else
      let mid := cnt / 2
      scanOdd prune test fuel lo mid && scanOdd prune test fuel (lo + 2 * mid) (cnt - mid)

def sizeCovered (C : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, lo, m =>
    let b := (2 * m) / (3 * C)
    decide (2 ≤ b) && decide (LIMIT ≤ m * oddNum (k + 1) b) &&
      sizeCovered C k (lo + 2) (m * lo)

def coverAhead (C k lo m T : ℕ) : Bool :=
  let b := (2 * m) / (3 * C)
  decide (2 ≤ b) && dead k b m T && sizeCovered C (k - 1) (lo + 2) (m * lo)

def scanCap (k m T : ℕ) : ℕ :=
  let b := 2 * m * k / (2 * m - T) + 2
  if dead k b m T then b else (LIMIT - 1) / m

def checkTail (C bigM : ℕ) (holes : List ℕ) (hmax : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | 0, done, _, _, _ => done
  | 1, done, lo, m, T =>
    if 2 * m ≤ T || dead 1 lo m T then true
    else if done && (decide (bigM ≤ m) || (decide (3 * C + 1 ≤ 2 * m - T) && decide ((3 * C) * (3 * C) ≤ 2 * m))) then true
    else checkLast C holes hmax done lo m T
  | k + 2, done, lo, m, T =>
    if 2 * m ≤ T then true
    else
      let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
      if dead (k + 2) first m T then true
      else
        let enough := done || skipExcess holes hmax m T
        if enough && (decide (bigM ≤ m) || coverAhead C (k + 2) first m T) then true
        else
          let bDense := (2 * m) / (3 * C)
          let k2Short := decide (k = 0) && enough && decide (2 ≤ bDense) && dead 2 bDense m T && decide ((3 * C) * (3 * C) ≤ 2 * m)
          if k2Short then
            let cut := (2 * m + 3 * C) / (2 * m - T)
            if cut < first then true
            else
              scanOdd (fun p => dead 2 p m T)
                (fun p => if !isPrimeB p then true else
                  decide ((p + 1) * (3 * C) ≤ 2 * m) &&
                  scanPow (checkTail C bigM holes hmax 1 enough (p + 2)) p m T
                    (oddNum 1 (p + 2)) 20 p (p + 1))
                64 first ((cut - first) / 2 + 1)
          else
            let upper := scanCap (k + 2) m T
            scanOdd (fun p => dead (k + 2) p m T)
              (fun p => if !isPrimeB p then true else
                decide ((p + 1) * (3 * C) ≤ 2 * m) &&
                scanPow (checkTail C bigM holes hmax (k + 1) enough (p + 2)) p m T
                  (oddNum (k + 1) (p + 2)) 20 p (p + 1))
              64 first ((upper - first) / 2 + 1)

-- Soundness proofs.

def Dense (C m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
    2 * m + 3 * C ≤ 3 * ∑ d ∈ D, d ∧
    Covered D C ((∑ d ∈ D, d) - C)

lemma Extendable.dense {C pmax : ℕ} {P : Finset ℕ} {m : ℕ} (h : Extendable C pmax P m)
    (hCP : C ≤ ∑ d ∈ P, d) (hP : Covered P C ((∑ d ∈ P, d) - C)) : Dense C m := by
  obtain ⟨D, hD, hGrow, _, hmass⟩ := h
  exact ⟨D, hD, hmass, (hGrow.covered hP hCP).1⟩

private lemma dense_arith {C m p S : ℕ} (hstep : (p + 1) * (3 * C) ≤ 2 * m)
    (hmass : 2 * m + 3 * C ≤ 3 * S) :
    (p + 2) * C ≤ S + 1 ∧ 2 * C ≤ S := by
  have h : 3 * ((p + 2) * C) ≤ 3 * S := calc
    3 * ((p + 2) * C) = (p + 1) * (3 * C) + 3 * C := by ring
    _ ≤ 2 * m + 3 * C := Nat.add_le_add_right hstep _
    _ ≤ _ := hmass
  have hS := Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  exact ⟨hS.trans (Nat.le_succ _), (Nat.mul_le_mul_right C (Nat.le_add_left 2 p)).trans hS⟩

lemma Dense.liftPow {C m p e : ℕ} (hC : 1 ≤ C) (hm : Dense C m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hstep : (p + 1) * (3 * C) ≤ 2 * m) : Dense C (m * p ^ e) := by
  obtain ⟨D, hD, hmass, hcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 3 * C ≤ 3 * S at hmass
  obtain ⟨hstep', hS⟩ := dense_arith hstep hmass
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ p ∣ d := by
    intro d hd; obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hh => hfree (hh.trans h1)⟩
  obtain ⟨E, T, hE, hsum, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hp hC
    hdvd rfl hcov hS haux rfl hcov hstep' e
  refine ⟨E, fun d hd => Nat.mem_properDivisors.mpr (hE d hd), ?_, by rwa [hsum]⟩
  rw [hsum]
  have hmul := Nat.mul_le_mul_left (p ^ e) (show 2 * m + 3 * C ≤ 3 * S from hmass)
  have hpos := Nat.one_le_pow e p hp.pos
  nlinarith only [hmul, hT, hpos]

structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant

lemma Dense.toPseudo {C n : ℕ} (hd : Dense C n) (h : Problem n) (h3 : 1 ≤ n.factorization 3)
    (hex : C ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨D, hD, hmass, hcov⟩ := hd
  let u := ordCompl[3] n
  have heq : n = 3 ^ n.factorization 3 * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu : 0 < u := by
    have hn := h.abundant.pos; rw [heq] at hn; exact Nat.pos_of_mul_pos_left hn
  have hup : 3 ≤ 3 ^ n.factorization 3 := Nat.le_self_pow (by omega) 3
  have hge : 3 * u ≤ n := heq ▸ Nat.mul_le_mul_right u hup
  have hdef := sigma_deficient h.primitive (heq ▸ dvd_mul_left u (3 ^ n.factorization 3)) (show u < n by omega)
  have hlt := excess_lt_sigma_ordCompl3 h.abundant.pos.ne' h3 h.primitive
  change sigma 1 n - 2 * n < sigma 1 u at hlt
  obtain ⟨E, hE, hsum⟩ := hcov _ hex (by omega)
  exact pseudoperfect_of_excess_subset h.abundant (hE.trans hD) hsum

abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos; rw [h.eq_mul] at hh; exact Nat.pos_of_mul_pos_right hh

lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : m < n := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := h.prime p (by simp)
    have he := h.exp p (by simp)
    have hpos : 0 < numProd n ps := numProd_pos (fun q hq => h.prime q (by simp [hq]))
    have htwo : 2 ≤ p ^ n.factorization p * numProd n ps :=
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans (Nat.le_mul_of_pos_right _ hpos)
    calc m < m * (p ^ n.factorization p * numProd n ps) := by
           simpa using Nat.mul_lt_mul_of_pos_left (show 1 < _ by omega) (h.m_pos P)
         _ = n := h.eq_mul.symm

lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

lemma Rest.tailOddNum {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo : ∀ p ∈ ps, lo ≤ p) : oddNum ps.length lo ≤ numProd n ps := by
  induction ps generalizing lo m with
  | nil => simp [oddNum, numProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle : lo ≤ p := hlo p (by simp)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    exact Nat.mul_le_mul (hle.trans hpow) (ih h.push (h.lower_next hle))

lemma Rest.tailOddBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    oddNum ps.length lo ≤ numProd n ps ∧
      sigProd n ps * oddDen ps.length lo ≤ numProd n ps * oddNum ps.length lo := by
  induction ps generalizing lo m with
  | nil => simp [oddNum, oddDen, numProd, sigProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle : lo ≤ p := hlo p (by simp)
    obtain ⟨hN, hR⟩ := ih h.push (by omega : 1 ≤ lo + 2) (h.lower_next hle)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    have hratio := (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
      zify [hlo0, show 1 ≤ p by omega]
      nlinarith only [show (lo : ℤ) ≤ p by exact_mod_cast hle]
    have hs : sigma 1 (p ^ n.factorization p) * (lo - 1) ≤ p ^ n.factorization p * lo := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc sigma 1 (p ^ n.factorization p) * (lo - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (lo - 1) := by ring
        _ ≤ (p ^ n.factorization p * p) * (lo - 1) := Nat.mul_le_mul_right _ hratio
        _ ≤ p ^ n.factorization p * lo * (p - 1) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
    refine ⟨Nat.mul_le_mul (hle.trans hpow) hN, ?_⟩
    simp only [List.length_cons, oddNum, oddDen]
    change sigma 1 (p ^ n.factorization p) * sigProd n ps * ((lo - 1) * oddDen ps.length (lo + 2)) ≤
      p ^ n.factorization p * numProd n ps * (lo * oddNum ps.length (lo + 2))
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps * ((lo - 1) * oddDen ps.length (lo + 2)) =
        (sigma 1 (p ^ n.factorization p) * (lo - 1)) * (sigProd n ps * oddDen ps.length (lo + 2)) := by ring
      _ ≤ (p ^ n.factorization p * lo) * (numProd n ps * oddNum ps.length (lo + 2)) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps * (lo * oddNum ps.length (lo + 2)) := by ring

lemma oddDen_pos (k : ℕ) {lo : ℕ} (hlo : 2 ≤ lo) : 0 < oddDen k lo := by
  induction k generalizing lo with
  | zero => simp [oddDen]
  | succ k ih =>
    simp only [oddDen]
    exact Nat.mul_pos (by omega) (ih (by omega : 2 ≤ lo + 2))

lemma dead_sound {n m lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hlo0 : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (htest : dead ps.length lo m (sigma 1 m) = true) : False := by
  obtain ⟨hn, hr⟩ := h.tailOddBounds (by omega) hlo
  simp only [dead, Bool.or_eq_true, decide_eq_true_eq] at htest
  rcases htest with hsz | hratio
  · have hl := hsz.trans (Nat.mul_le_mul_left m hn)
    exact (not_le_of_gt P.size) (h.eq_mul ▸ hl)
  · have hab := P.abund
    rw [h.sigma_eq] at hab
    nth_rw 1 [h.eq_mul] at hab
    have hx := Nat.mul_lt_mul_of_pos_right hab (oddDen_pos ps.length hlo0)
    have hy := Nat.mul_le_mul_left (sigma 1 m) hr
    have hz := Nat.mul_le_mul_right (numProd n ps) hratio
    linarith only [hx, hy, hz]

lemma Rest.cut_le {n m p : ℕ} {ps : List ℕ} (P : Problem n)
    (h : Rest n m (p :: ps)) (hne : ps ≠ []) :
    sigma 1 m / (2 * m - sigma 1 m) + 1 ≤ p := by
  have hdef := h.deficient P (by simp)
  have hd : m * p ∣ m * p ^ n.factorization p := by
    simpa using mul_dvd_mul_left m (pow_dvd_pow p (h.exp p (by simp)))
  have hdef' := sigma_deficient P.primitive (hd.trans h.push.m_dvd)
    ((Nat.le_of_dvd (h.push.m_pos P) hd).trans_lt (h.push.m_lt P hne))
  have hsig : sigma 1 (m * p) = sigma 1 m * (p + 1) := by
    simpa [powSum] using h.sigma_mul_head 1
  rw [hsig] at hdef'
  have h := congrArg (p * ·) (Nat.sub_add_cancel hdef.le)
  have hlt : sigma 1 m < p * (2 * m - sigma 1 m) := by linarith only [h, hdef']
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt

lemma Rest.head_mul_le {n m p : ℕ} {ps : List ℕ}
    (P : Problem n) (h : Rest n m (p :: ps)) : m * p ≤ n := by
  have hd : m * p ∣ m * p ^ n.factorization p := by
    simpa using mul_dvd_mul_left m (pow_dvd_pow p (h.exp p (by simp)))
  exact Nat.le_of_dvd P.abundant.pos (hd.trans h.push.m_dvd)

lemma Rest.head_upper {n m p : ℕ} {ps : List ℕ}
    (P : Problem n) (h : Rest n m (p :: ps)) :
    p ≤ scanCap (p :: ps).length m (sigma 1 m) := by
  unfold scanCap; dsimp only
  split
  · rename_i ht
    by_contra! hh
    apply dead_sound P h (Nat.le_add_left 2 _) _ ht
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hh.le
    · exact hh.le.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le
  · apply (Nat.le_div_iff_mul_le (h.m_pos P)).mpr
    rw [mul_comm]
    exact (h.head_mul_le P).trans (Nat.le_sub_one_of_lt P.size)

lemma Rest.dense_of_large {C bigM n m : ℕ} {ps : List ℕ} (hC : 1 ≤ C)
    (hbigOk : LIMIT * (3 * C) + bigM * (3 * C) ≤ 2 * bigM * bigM)
    (h : Rest n m ps) (P : Problem n) (hm : Dense C m) (hbig : bigM ≤ m) : Dense C n := by
  induction ps generalizing m with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    exact he ▸ hm
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle := h.head_mul_le P
    have hmp : m * p < LIMIT := hle.trans_lt P.size
    have hstep : (p + 1) * (3 * C) ≤ 2 * m := by
      have hm_pos : 0 < m := h.m_pos P
      have h1 : m * ((p + 1) * (3 * C)) ≤ (LIMIT + m) * (3 * C) := by
        have : m * (p + 1) ≤ LIMIT + m := by nlinarith only [hmp]
        nlinarith only [this]
      have h2 : (LIMIT + m) * (3 * C) ≤ m * (2 * m) := by
        have hlim : 0 < LIMIT := by decide
        have hbm_pos : 0 < bigM := by nlinarith only [hbigOk, hC, hlim]
        have h3C : 3 * C ≤ 2 * bigM := by nlinarith only [hbigOk, hbm_pos]
        nlinarith only [hbigOk, hbig, h3C]
      exact Nat.le_of_mul_le_mul_left (h1.trans h2) hm_pos
    exact ih h.push (hm.liftPow hC hp (h.free _ (by simp)) hstep)
      (hbig.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)))

def ExcessAdmissible (C : ℕ) (holes : List ℕ) (n : ℕ) : Prop :=
  C ≤ sigma 1 n - 2 * n ∨ sigma 1 n - 2 * n ∉ holes

lemma excess_of_gt_hmax {C hmax n : ℕ} {holes : List ℕ}
    (hhm : ∀ e ∈ holes, e ≤ hmax) (hgt : hmax < sigma 1 n - 2 * n) :
    ExcessAdmissible C holes n :=
  Or.inr (fun hm => by have := hhm _ hm; omega)

lemma checkPowers_sound {C hmax n m s a b fuel : ℕ} {holes : List ℕ}
    (hhm : ∀ e ∈ holes, e ≤ hmax) (h : TailData n m s a)
    (hn : n < LIMIT) (hba : b ≤ a) (hc : checkPowers holes hmax m (sigma 1 m) s fuel b = true) :
    ExcessAdmissible C holes n := by
  induction fuel generalizing b with
  | zero => simp [checkPowers] at hc
  | succ fuel ih =>
    have hdiv : m * s ^ b ∣ n := by rw [h.eq_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow s hba)
    have hN := Nat.le_of_dvd h.abundant.pos hdiv
    have hS : sigma 1 (m * s ^ b) = sigma 1 m * powSum s b := h.sigma_mul dvd_rfl
    rw [checkPowers, if_neg (show ¬ LIMIT ≤ m * s ^ b by omega)] at hc
    by_cases hnd : 2 * (m * s ^ b) ≤ sigma 1 m * powSum s b
    · rw [if_pos hnd] at hc
      have hsame := h.eq_of_nondef hdiv (by rwa [hS])
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at hc
      rw [← hsame]
      rcases hc with hgt | hnot
      · exact excess_of_gt_hmax hhm (by rwa [hS])
      · exact Or.inr (fun hmem => hnot _ hmem (by rw [hS]))
    · rw [if_neg hnd] at hc
      apply ih _ hc
      by_contra! hlt
      have he : b = a := by omega
      subst b
      have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
      rw [← sigma_one_apply, h.sigma_eq, h.eq_mul] at hab
      omega

lemma skipExcess_sound {C hmax : ℕ} {holes : List ℕ} {n m : ℕ} {ps : List ℕ}
    (hhm : ∀ e ∈ holes, e ≤ hmax) (P : Problem n) (h : Rest n m ps)
    (ht : skipExcess holes hmax m (sigma 1 m) = true) : ExcessAdmissible C holes n := by
  let T := sigma 1 m
  let E := sigma 1 n - 2 * n
  let Q := numProd n ps
  have he : 0 < E := by have := P.abund; omega
  have hEQ : E + (2 * m) * Q = T * sigProd n ps := by
    have hsum := Nat.sub_add_cancel P.abund.le
    change E + 2 * n = sigma 1 n at hsum
    rw [h.sigma_eq] at hsum
    convert hsum using 1
    rw [h.eq_mul, mul_assoc]
  change skipExcess holes hmax m T = true at ht
  unfold skipExcess at ht; dsimp only at ht
  split at ht
  · rename_i hg
    set g := fastGcd 120 (2 * m) T with hg'
    have hgd := fastGcd_dvd 120 (2 * m) T
    have h1 : g ∣ (2 * m) * Q := hgd.1.trans (dvd_mul_right _ _)
    have h2 : g ∣ T * sigProd n ps := hgd.2.trans (dvd_mul_right _ _)
    have hE : g ∣ E := by
      have hh := Nat.dvd_sub h2 h1
      rwa [← hEQ, Nat.add_sub_cancel] at hh
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
    rcases hg with hh | hh
    · exact excess_of_gt_hmax hhm (hh.trans_le (Nat.le_of_dvd he hE))
    · right; intro hmem
      have hneq := List.all_eq_true.mp hh E hmem
      simp [Nat.mod_eq_zero_of_dvd hE] at hneq
  · split at ht
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      let v := modCoeff hmax ((LIMIT - 1) / m) T 40 T (2 * m - T) 0 1
      change 0 < v ∧ (v * (2 * m) % T) * ((LIMIT - 1) / m) + hmax * v < T at ht
      have hQ : Q ≤ (LIMIT - 1) / m := by
        apply (Nat.le_div_iff_mul_le (h.m_pos P)).mpr
        rw [Nat.mul_comm, ← h.eq_mul]
        exact Nat.le_sub_one_of_lt P.size
      apply excess_of_gt_hmax hhm
      by_contra! hE
      have hh : v * E + (v * (2 * m) % T) * Q < T := calc
        _ ≤ hmax * v + (v * (2 * m) % T) * ((LIMIT - 1) / m) := by
          rw [mul_comm hmax v]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ hE) (Nat.mul_le_mul_left _ hQ)
        _ < T := by simpa [add_comm] using ht.2
      let A := v * (2 * m)
      have hmod : (v * E + A % T * Q) % T = 0 := by
        have hsum : v * E + A * Q = T * (v * sigProd n ps) := by
          have h := congrArg (v * ·) hEQ
          simp only [Nat.mul_add, A] at h ⊢
          linarith only [h]
        have h0 : (v * E + A * Q) % T = 0 := by rw [hsum, Nat.mul_mod_right]
        have hcong : A % T ≡ A [MOD T] := by simp [Nat.ModEq]
        have h0' : v * E + A * Q ≡ 0 [MOD T] := by simpa [Nat.ModEq] using h0
        simpa [Nat.ModEq] using ((Nat.ModEq.refl (v * E)).add (hcong.mul_right Q)).trans h0'
      have hpos := Nat.mul_pos ht.1 he
      change (v * E + (v * (2 * m) % T) * Q) % T = 0 at hmod
      rw [Nat.mod_eq_of_lt hh] at hmod
      omega
    · simp at ht

lemma Rest.all_ge_head {n m p b : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hb : b ≤ p) : ∀ q ∈ p :: ps, b ≤ q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hb
  · exact hb.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le

lemma Rest.floor_push {n m m₀ p lo : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hm : m₀ ≤ m) (hlo : lo ≤ p) : m₀ * lo ≤ m * p ^ n.factorization p := by
  have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by
    have := h.exp p (by simp); omega) p
  exact Nat.mul_le_mul hm (hlo.trans hpow)

lemma cap_lift {C b m p : ℕ} (hb : b = 2 * m / (3 * C)) (hp : p < b) :
    (p + 1) * (3 * C) ≤ 2 * m := by
  have hdiv := Nat.mul_div_le (2 * m) (3 * C)
  have hp1 : p + 1 ≤ b := hp
  have hmul := Nat.mul_le_mul_right (3 * C) hp1
  rw [hb] at hmul
  rw [Nat.mul_comm] at hdiv
  exact hmul.trans hdiv

lemma sizeCovered_sound {C n m m₀ lo : ℕ} {ps : List ℕ} (hC : 1 ≤ C) (P : Problem n) (h : Rest n m ps)
    (hm : Dense C m) (hm₀ : m₀ ≤ m) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : sizeCovered C ps.length lo m₀ = true) : Dense C n := by
  induction ps generalizing m m₀ lo with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    rwa [he]
  | cons p ps ih =>
    simp only [List.length_cons, sizeCovered, Bool.and_eq_true, decide_eq_true_eq] at hc
    set b := 2 * m₀ / (3 * C) with hb
    have hplo := hlo p (by simp)
    have hpb : p < b := by
      by_contra! hle
      have hN := h.tailOddNum (h.all_ge_head hle)
      exact (not_le_of_gt P.size) (hc.1.2.trans (h.eq_mul ▸ Nat.mul_le_mul hm₀ hN))
    have hstep := (cap_lift hb hpb).trans (Nat.mul_le_mul_left 2 hm₀)
    exact ih h.push (hm.liftPow hC (h.prime p (by simp)) (h.free p (by simp)) hstep)
      (h.floor_push hm₀ hplo) (h.lower_next hplo) hc.2

lemma coverAhead_sound {C n m p lo : ℕ} {ps : List ℕ} (hC : 1 ≤ C) (P : Problem n)
    (h : Rest n m (p :: ps)) (hm : Dense C m) (hlo : lo ≤ p)
    (hc : coverAhead C (p :: ps).length lo m (sigma 1 m) = true) : Dense C n := by
  simp only [coverAhead, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
    Nat.add_sub_cancel] at hc
  let b := 2 * m / (3 * C)
  have hpb : p < b := by
    by_contra! hle
    exact dead_sound P h hc.1.1 (h.all_ge_head hle) hc.1.2
  have hstep := cap_lift (rfl : b = 2 * m / (3 * C)) hpb
  exact sizeCovered_sound hC P h.push (hm.liftPow hC (h.prime p (by simp)) (h.free p (by simp)) hstep)
    (h.floor_push le_rfl hlo) (h.lower_next hlo) hc.2

lemma scanPow_sound {n m p : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m (p :: ps))
    (hne : ps ≠ []) {reserve : ℕ} (hres : reserve ≤ numProd n ps)
    {test : ℕ → ℕ → Bool} {fuel e : ℕ} (he : e ≤ n.factorization p)
    (hc : scanPow test p m (sigma 1 m) reserve fuel (p ^ e) (powSum p e) = true) :
    test (m * p ^ n.factorization p) (sigma 1 (m * p ^ n.factorization p)) = true := by
  induction fuel generalizing e with
  | zero => simp [scanPow] at hc
  | succ fuel ih =>
    have hp := h.prime p (by simp)
    have hdiv := mul_dvd_mul_left m (pow_dvd_pow p he)
    have hlt := (Nat.le_of_dvd (h.push.m_pos P) hdiv).trans_lt (h.push.m_lt P hne)
    have hdef := sigma_deficient P.primitive (hdiv.trans h.push.m_dvd) hlt
    rw [h.sigma_mul_head e] at hdef
    have hpm := Nat.pow_le_pow_right hp.pos he
    have hsize : m * p ^ e * reserve < LIMIT :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left m hpm) hres).trans_lt (h.push.eq_mul ▸ P.size)
    simp only [scanPow, not_le.mpr hsize, not_le.mpr hdef, decide_false, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
    by_cases hh : e = n.factorization p
    · rw [← hh, h.sigma_mul_head e]; exact hc.1
    · apply ih (e := e + 1) (by omega)
      simpa only [pow_succ, powSum] using hc.2

lemma walkOdd_sound {prune test : ℕ → Bool} {lo i cnt : ℕ} (hi : i < cnt)
    (hp : ∀ q, lo ≤ q → q ≤ lo + 2 * i → prune q = true → False)
    (hc : walkOdd prune test cnt lo = true) : test (lo + 2 * i) = true := by
  induction cnt generalizing lo i with
  | zero => omega
  | succ cnt ih =>
    rw [walkOdd] at hc
    by_cases hh : test lo = true
    · rw [if_pos hh] at hc
      cases i with
      | zero => simpa using hh
      | succ i =>
        rw [show lo + 2 * (i + 1) = lo + 2 + 2 * i by omega] at hp ⊢
        exact ih (by omega) (fun z hz => hp z (by omega)) hc
    · rw [if_neg hh] at hc
      exact (hp lo le_rfl (by omega) hc).elim

lemma scanOdd_sound {prune test : ℕ → Bool} {fuel lo i cnt : ℕ} (hi : i < cnt)
    (hp : ∀ q, lo ≤ q → q ≤ lo + 2 * i → prune q = true → False)
    (hc : scanOdd prune test fuel lo cnt = true) : test (lo + 2 * i) = true := by
  induction fuel generalizing lo i cnt with
  | zero => simp [scanOdd] at hc
  | succ fuel ih =>
    rw [scanOdd, if_neg (fun h => hp lo le_rfl (by omega) h)] at hc
    split at hc
    · exact walkOdd_sound hi hp hc
    · simp only [Bool.and_eq_true] at hc
      by_cases hleft : i < cnt / 2
      · exact ih hleft hp hc.1
      · have heq : lo + 2 * i = (lo + 2 * (cnt / 2)) + 2 * (i - cnt / 2) := by omega
        rw [heq] at hp ⊢
        exact ih (by omega) (fun z hz => hp z (by omega)) hc.2

lemma Rest.tailData_one {n m p : ℕ} (P : Problem n) (h : Rest n m [p]) :
    TailData n m p (n.factorization p) :=
  ⟨h.prime p (by simp), h.exp p (by simp), h.free p (by simp), by simpa [numProd] using h.eq_mul,
    P.abundant, P.primitive⟩

lemma dense_k1_fast {C n m q : ℕ} (hC : 1 ≤ C) (P : Problem n) (h : Rest n m [q])
    (hm : Dense C m) (hgap : 3 * C + 1 ≤ 2 * m - sigma 1 m)
    (h2m : (3 * C) * (3 * C) ≤ 2 * m) : Dense C n := by
  have ht := h.tailData_one P
  have htail : q * (2 * m - sigma 1 m) < 2 * m := ht.tail_gap_lt
  have hq : q * (3 * C + 1) < 2 * m := (Nat.mul_le_mul_left q hgap).trans_lt htail
  have hstep : (q + 1) * (3 * C) ≤ 2 * m := by
    by_cases h3 : 3 * C ≤ q
    · nlinarith only [hq, h3]
    · nlinarith only [h2m, h3]
  exact ht.eq_mul ▸ hm.liftPow hC ht.prime ht.free hstep

lemma dense_k2_fast {C n m p q : ℕ} (hC : 1 ≤ C) (P : Problem n) (h : Rest n m [p, q])
    (hm : Dense C m) (hstep : (p + 1) * (3 * C) ≤ 2 * m)
    (hcut : 2 * m + (3 * C + 1) ≤ p * (2 * m - sigma 1 m))
    (h2m : (3 * C) * (3 * C) ≤ 2 * m) : Dense C n := by
  have hp := h.prime p (by simp)
  have ha : 1 ≤ n.factorization p := h.exp p (by simp)
  set M := m * p ^ n.factorization p
  set R := sigma 1 M
  have hM : Dense C M := hm.liftPow hC hp (h.free p (by simp)) hstep
  have h2M : (3 * C) * (3 * C) ≤ 2 * M :=
    h2m.trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _)))
  have hdef : sigma 1 m < 2 * m := h.deficient P (by simp)
  have hR_eq : R = sigma 1 m * sigma 1 (p ^ n.factorization p) := by
    rw [show R = sigma 1 (m * p ^ n.factorization p) from rfl, h.sigma_mul_head, powSum_eq_sigma hp]
  have hratio : sigma 1 (p ^ n.factorization p) * (p - 1) ≤ p ^ n.factorization p * p :=
    (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
  have hRmul : R * (p - 1) ≤ sigma 1 m * p ^ n.factorization p * p := by
    rw [hR_eq, mul_assoc]
    calc sigma 1 m * (sigma 1 (p ^ n.factorization p) * (p - 1))
        ≤ sigma 1 m * (p ^ n.factorization p * p) := Nat.mul_le_mul_left _ hratio
      _ = sigma 1 m * p ^ n.factorization p * p := by ring
  have hpa : p ≤ p ^ n.factorization p := Nat.le_self_pow (by omega) p
  have hp2 : 2 ≤ p := hp.two_le
  have hgap : 3 * C + 1 ≤ 2 * M - R := by
    have hMdef : R < 2 * M := h.push.deficient P (by simp)
    have hmul : (3 * C + 1) * (p - 1) < (2 * M - R) * (p - 1) := by
      have h1 : (p : ℤ) * (3 * C + 1) ≤ (p ^ n.factorization p : ℤ) * (3 * C + 1) := by
        exact_mod_cast Nat.mul_le_mul_right _ hpa
      have h2 : (p ^ n.factorization p : ℤ) * (2 * m + (3 * C + 1)) ≤
          (p ^ n.factorization p : ℤ) * (p * (2 * m - sigma 1 m)) := by
        have := Nat.mul_le_mul_left (p ^ n.factorization p) hcut
        zify [hdef.le] at this
        exact this
      have hR' : (R : ℤ) * (p - 1) ≤ (sigma 1 m : ℤ) * p ^ n.factorization p * p := by
        zify [show 1 ≤ p by omega] at hRmul
        exact hRmul
      have hM_eq : (M : ℤ) = (m : ℤ) * (p ^ n.factorization p : ℤ) := by push_cast [M]; rfl
      zify [hMdef.le, show 1 ≤ p by omega]
      rw [hM_eq]
      nlinarith only [h1, h2, hR']
    have hpos : 0 < p - 1 := by omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_right hmul)
  exact dense_k1_fast hC P h.push hM hgap h2M

lemma checkLast_sound {C hmax : ℕ} {holes : List ℕ} {n m p lo : ℕ} {done : Bool}
    (hC : 1 ≤ C) (hhm : ∀ e ∈ holes, e ≤ hmax) (P : Problem n)
    (h : Rest n m [p]) (hlo : lo ≤ p) (hm : Dense C m)
    (hdone : done = true → ExcessAdmissible C holes n)
    (hc : checkLast C holes hmax done lo m (sigma 1 m) = true) :
    Dense C n ∧ ExcessAdmissible C holes n := by
  let a := n.factorization p
  have ht : TailData n m p a := h.tailData_one P
  let T := sigma 1 m
  let g := 2 * m - T
  have hdef : T < 2 * m := h.deficient P (by simp)
  have hg : 0 < g := by omega
  have hge : g + T = 2 * m := by omega
  have htail : p * g < 2 * m := ht.tail_gap_lt
  have hmul := h.head_mul_le P
  set hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m) with hhi
  have hpHi : p ≤ hi := by
    apply le_min
    · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le (h.m_pos P)).mpr (by
        rw [mul_comm]; exact hmul.trans (Nat.le_sub_one_of_lt P.size))
  change (if hi < lo then true else _) = true at hc
  rw [if_neg (not_lt.mpr (hlo.trans hpHi))] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hstep := (Nat.mul_le_mul_right (3 * C) (Nat.add_le_add_right hpHi 1)).trans hc.1
  have hd : Dense C n := ht.eq_mul ▸ hm.liftPow hC ht.prime ht.free (by simpa using hstep)
  refine ⟨hd, ?_⟩
  cases done with
  | true => exact hdone rfl
  | false =>
    have hh := hc.2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hh
    have hgap : hmax < g := hh.1.1
    by_cases ha : a = 1
    · have hn : n = m * p := by rw [ht.eq_mul, ha, pow_one]
      have hs : sigma 1 n = T * (p + 1) := by
        have := ht.sigma_eq; rwa [ha, powSum, powSum, one_mul] at this
      have hab := P.abund; rw [hs, hn] at hab
      have heq := congrArg (p * ·) hge
      have hsg : p * g < T := by linarith only [hab, heq]
      have he : sigma 1 n - 2 * n = T - p * g := by
        have hident : T * (p + 1) = 2 * (m * p) + (T - p * g) := by
          linarith only [heq, Nat.sub_add_cancel hsg.le]
        rw [hs, hn, hident, Nat.add_sub_cancel_left]
      by_cases hgt : hmax < sigma 1 n - 2 * n
      · exact excess_of_gt_hmax hhm hgt
      · right; intro hmem
        have hpEq : (T - 1) / g = p := by
          apply le_antisymm
          · apply Nat.lt_succ_iff.mp
            apply (Nat.div_lt_iff_lt_mul hg).mpr
            change T - 1 < (p + 1) * g
            rw [add_mul, one_mul]; omega
          · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
        have hsz : m * p < LIMIT := hmul.trans_lt P.size
        have hlin := hh.1.2
        change (if ((T - 1) / g < lo || LIMIT ≤ m * ((T - 1) / g) ||
            hmax < T - ((T - 1) / g) * g || holes.all (· != (T - ((T - 1) / g) * g))) then true
          else !isPrimeB ((T - 1) / g)) = true at hlin
        rw [hpEq, ← he] at hlin
        have hall : holes.all (· != (sigma 1 n - 2 * n)) = false := by
          rw [Bool.eq_false_iff]
          intro h; exact absurd rfl (bne_iff_ne.mp (List.all_eq_true.mp h _ hmem))
        simp [not_lt.mpr hlo, not_le.mpr hsz, hgt, hall, isPrimeB_of_prime ht.prime] at hlin
    · have h2 : 2 ≤ a := by have := ht.exp; omega
      have hp2 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right ht.prime.pos h2
      have hp_lt : p < p ^ a := by
        calc p = p * 1 := by simp
          _ < p * p := Nat.mul_lt_mul_of_pos_left ht.prime.one_lt ht.prime.pos
          _ = p ^ 2 := (pow_two p).symm
          _ ≤ p ^ a := hp2
      have hdvd : m * p ∣ n := by
        rw [ht.eq_mul]; simpa using mul_dvd_mul_left m (pow_dvd_pow p ht.exp)
      have hdef' := sigma_deficient P.primitive hdvd (by
        rw [ht.eq_mul]; exact Nat.mul_lt_mul_of_pos_left hp_lt (h.m_pos P))
      have hs : sigma 1 (m * p) = T * (p + 1) := by simpa [powSum] using h.sigma_mul_head 1
      rw [hs] at hdef'
      have heq := congrArg (p * ·) hge
      have hsg : T < p * g := by linarith only [hdef', heq]
      have hpEq : T / g + 1 = p := by
        apply le_antisymm ((Nat.div_lt_iff_lt_mul hg).mpr hsg)
        have hh : (p - 1) * g ≤ T := by
          have : (p - 1) * g + g = p * g := by rw [← Nat.add_one_mul, Nat.sub_add_cancel ht.prime.pos]
          omega
        have := (Nat.le_div_iff_mul_le hg).mpr hh; omega
      have hsz : m * p * p < LIMIT := by
        have hle : m * p ^ 2 ≤ n := ht.eq_mul ▸ Nat.mul_le_mul_left _ hp2
        simpa [pow_two, mul_assoc] using hle.trans_lt P.size
      have hpow := hh.2
      change (if (T / g + 1 < lo || 2 * m ≤ (T / g + 1) * g || LIMIT ≤ m * (T / g + 1) * (T / g + 1)) then true
        else if !isPrimeB (T / g + 1) then true else checkPowers holes hmax m T (T / g + 1) 20 2) = true at hpow
      rw [hpEq] at hpow
      simp [not_lt.mpr hlo, not_le.mpr htail, not_le.mpr hsz, isPrimeB_of_prime ht.prime] at hpow
      exact checkPowers_sound hhm ht P.size h2 hpow

lemma checkTail_sound {C bigM hmax : ℕ} {holes : List ℕ} {n : ℕ}
    (hC : 1 ≤ C) (hbigOk : LIMIT * (3 * C) + bigM * (3 * C) ≤ 2 * bigM * bigM)
    (hhm : ∀ e ∈ holes, e ≤ hmax) (P : Problem n) :
    ∀ {ps m lo done}, Rest n m ps → 2 ≤ lo → (∀ p ∈ ps, lo ≤ p) → Dense C m →
      (done = true → ExcessAdmissible C holes n) →
      checkTail C bigM holes hmax ps.length done lo m (sigma 1 m) = true →
      Dense C n ∧ ExcessAdmissible C holes n
  | [], m, _, done, h, _, _, hm, hd, hc => by
    have he : n = m := by simpa [numProd] using h.eq_mul
    simp only [List.length_nil, checkTail] at hc
    exact ⟨he ▸ hm, hd hc⟩
  | [p], m, lo, done, h, hlo0, hlo, hm, hd, hc => by
    have hdef := h.deficient P (by simp)
    have hdead : ¬ dead 1 lo m (sigma 1 m) = true := fun hh => dead_sound P h hlo0 hlo hh
    rw [List.length_cons, List.length_nil, checkTail] at hc
    have hb : ¬ (decide (2 * m ≤ sigma 1 m) || dead 1 lo m (sigma 1 m)) = true := by
      simp [not_le.mpr hdef, hdead]
    rw [if_neg hb] at hc
    by_cases hw : done = true ∧ (bigM ≤ m ∨ (3 * C + 1 ≤ 2 * m - sigma 1 m ∧ (3 * C) * (3 * C) ≤ 2 * m))
    · rcases hw with ⟨hd1, hbig | ⟨hgap, h2m⟩⟩
      · exact ⟨h.dense_of_large hC hbigOk P hm hbig, hd hd1⟩
      · exact ⟨dense_k1_fast hC P h hm hgap h2m, hd hd1⟩
    · have hwf : (done && (decide (bigM ≤ m) || (decide (3 * C + 1 ≤ 2 * m - sigma 1 m) && decide ((3 * C) * (3 * C) ≤ 2 * m)))) = false := by
        cases done <;> simp_all
      simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hc
      exact checkLast_sound hC hhm P h (hlo p (by simp)) hm hd hc
  | p :: q :: ps, m, lo, done, h, hlo0, hlo, hm, hd, hc => by
    let k := (p :: q :: ps).length
    let T := sigma 1 m
    let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
    have hl₁ : lo ≤ first := (le_max_left _ _).trans (oddAtLeast_ge _)
    have hl₂ : first ≤ p := oddAtLeast_le
      (max_le (hlo p (by simp)) (h.cut_le P (by simp))) (h.odd p (by simp))
    have hdef := h.deficient P (by simp)
    have hdead : ¬ dead k first m T = true :=
      fun hh => dead_sound P h (hlo0.trans hl₁) (h.all_ge_head hl₂) hh
    let enough := done || skipExcess holes hmax m T
    have hEnough : enough = true → ExcessAdmissible C holes n := by
      intro he; simp only [enough, Bool.or_eq_true] at he
      rcases he with h1 | h2
      · exact hd h1
      · exact skipExcess_sound hhm P h h2
    rw [List.length_cons, List.length_cons, checkTail, if_neg (not_le.mpr hdef)] at hc
    change (if dead k first m T then true else _) = true at hc
    rw [if_neg hdead] at hc
    change (if enough && (decide (bigM ≤ m) || coverAhead C k first m T) then true else _) = true at hc
    split at hc
    · rename_i htest
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htest
      obtain ⟨he, hw | hw⟩ := htest
      · exact ⟨h.dense_of_large hC hbigOk P hm hw, hEnough he⟩
      · exact ⟨coverAhead_sound hC P h hm hl₂ hw, hEnough he⟩
    · dsimp only at hc
      split at hc
      · rename_i hk2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk2
        obtain ⟨⟨⟨⟨hps0, hen⟩, hb2⟩, hdead2⟩, h2m⟩ := hk2
        have hpsnil : ps = [] := List.eq_nil_of_length_eq_zero hps0
        subst hpsnil
        let bDense := 2 * m / (3 * C)
        have hpb : p < bDense := by
          by_contra! hle
          exact dead_sound P h hb2 (h.all_ge_head hle) hdead2
        have hstepP : (p + 1) * (3 * C) ≤ 2 * m := cap_lift (rfl : bDense = 2 * m / (3 * C)) hpb
        let cut := (2 * m + 3 * C) / (2 * m - T)
        by_cases hpcut : cut < p
        · have hcutIneq : 2 * m + (3 * C + 1) ≤ p * (2 * m - T) := by
            have := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * m - T)).mp hpcut
            omega
          exact ⟨dense_k2_fast hC P h hm hstepP hcutIneq h2m, hEnough hen⟩
        · have hp_le_cut : p ≤ cut := not_lt.mp hpcut
          have hcut_ge_first : ¬ cut < first := not_lt.mpr (hl₂.trans hp_le_cut)
          change (if cut < first then true else _) = true at hc
          rw [if_neg hcut_ge_first] at hc
          have hpI : ∃ i, p = first + 2 * i := by
            obtain ⟨a, ha⟩ := h.odd p (by simp)
            obtain ⟨b, hb⟩ := oddAtLeast_odd (max lo (T / (2 * m - T) + 1))
            exact ⟨a - b, by change first = 2 * b + 1 at hb; omega⟩
          obtain ⟨i, hi⟩ := hpI
          have hi' : i < (cut - first) / 2 + 1 := by omega
          have hpDead (z : ℕ) (hz₀ : first ≤ z) (hz : z ≤ first + 2 * i)
              (ht : dead 2 z m T = true) : False :=
            dead_sound P h ((hlo0.trans hl₁).trans hz₀) (h.all_ge_head (hi ▸ hz)) ht
          have ht := scanOdd_sound hi' hpDead hc
          rw [← hi] at ht
          have hp := h.prime p (by simp)
          simp only [isPrimeB_of_prime hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.and_eq_true, decide_eq_true_eq] at ht
          have hnext := h.lower_next (lo := p) le_rfl
          have hres := h.push.tailOddNum hnext
          have hpw := scanPow_sound P h (by simp) hres (e := 1) (h.exp p (by simp))
            (by simpa [powSum] using ht.2)
          exact checkTail_sound hC hbigOk hhm P h.push (by omega) hnext
            (hm.liftPow hC hp (h.free p (by simp)) ht.1) hEnough hpw
      · let test := fun z =>
          if !isPrimeB z then true else
            decide ((z + 1) * (3 * C) ≤ 2 * m) &&
              scanPow (checkTail C bigM holes hmax (q :: ps).length enough (z + 2)) z m T
                (oddNum (q :: ps).length (z + 2)) 20 z (z + 1)
        change scanOdd (fun z => dead k z m T) test 64 first ((scanCap k m T - first) / 2 + 1) = true at hc
        have hpI : ∃ i, p = first + 2 * i := by
          obtain ⟨a, ha⟩ := h.odd p (by simp)
          obtain ⟨b, hb⟩ := oddAtLeast_odd (max lo (T / (2 * m - T) + 1))
          exact ⟨a - b, by change first = 2 * b + 1 at hb; omega⟩
        obtain ⟨i, hi⟩ := hpI
        have hupper := h.head_upper P
        have hi' : i < (scanCap k m T - first) / 2 + 1 := by
          change p ≤ scanCap k m T at hupper; omega
        have hpDead (z : ℕ) (hz₀ : first ≤ z) (hz : z ≤ first + 2 * i)
            (ht : dead k z m T = true) : False :=
          dead_sound P h ((hlo0.trans hl₁).trans hz₀) (h.all_ge_head (hi ▸ hz)) ht
        have ht := scanOdd_sound hi' hpDead hc
        rw [← hi] at ht
        have hp := h.prime p (by simp)
        simp only [test, isPrimeB_of_prime hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at ht
        have hnext := h.lower_next (lo := p) le_rfl
        have hres := h.push.tailOddNum hnext
        have hpw := scanPow_sound P h (by simp) hres (e := 1) (h.exp p (by simp))
          (by simpa [powSum] using ht.2)
        exact checkTail_sound hC hbigOk hhm P h.push (by omega) hnext
          (hm.liftPow hC hp (h.free p (by simp)) ht.1) hEnough hpw


def holesB : List ℕ := [2, 7, 22]
def bigMB : ℕ := 189737659610

def checkHolesB (C hmax : ℕ) (holes : List ℕ) : Bool :=
  let M := baseNumberB
  let ds := baseDivsB.filter (· < C)
  strictlyInc ds &&
    ds.all (fun x => M % x == 0 && decide (x < M)) &&
    holes.all (fun e => decide (e ≤ hmax)) &&
    (List.range' 1 (C - 1)).all (fun x => decide (x ∈ holes) || (subsetMask ds).testBit x)

lemma checkHolesB_hmax {C hmax : ℕ} {holes : List ℕ}
    (hc : checkHolesB C hmax holes = true) : ∀ e ∈ holes, e ≤ hmax := by
  simp only [checkHolesB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

lemma smallPseudoB {C hmax n : ℕ} {holes : List ℕ} (P : Problem n)
    (hc : checkHolesB C hmax holes = true)
    (hd : baseNumberB ∣ n)
    (he : sigma 1 n - 2 * n < C) (hmem : sigma 1 n - 2 * n ∉ holes) : n.Pseudoperfect := by
  set M := baseNumberB with hM
  set ds := baseDivsB.filter (· < C) with hds
  let e := sigma 1 n - 2 * n
  have he₀ : 1 ≤ e := by have := P.abund; omega
  have her : e ∈ List.range' 1 (C - 1) := List.mem_range'_1.mpr ⟨he₀, by omega⟩
  simp only [checkHolesB, ← hM, ← hds, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  have hbits := (hc.2 e her).resolve_left hmem
  obtain ⟨A, hA, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hc.1.1.1) hbits
  refine pseudoperfect_of_excess_subset P.abundant (t := A) ?_ hsum
  intro x hx
  have hxx := hc.1.1.2 x (List.mem_toFinset.mp (hA hx))
  exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxx.1).trans hd,
    hxx.2.trans_le (Nat.le_of_dvd P.abundant.pos hd)⟩

lemma prod_pairs_pos {L : List (ℕ × ℕ)} (hp : ∀ x ∈ L, x.1.Prime) :
    0 < (L.map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hp a (by simp)).pos _) (ih fun x hx => hp x (by simp [hx]))

lemma not_dvd_prod_pairs {p : ℕ} (hp : p.Prime) {L : List (ℕ × ℕ)}
    (hpr : ∀ x ∈ L, x.1.Prime) (hlt : ∀ x ∈ L, p < x.1) :
    ¬ p ∣ (L.map fun (q, e) => q ^ e).prod := by
  induction L with
  | nil => simpa using hp.not_dvd_one
  | cons a L ih =>
    intro h
    simp only [List.map_cons, List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hd | hd
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (hpr a (by simp))).mp (hp.dvd_of_dvd_pow hd)
      exact (hlt a (by simp)).ne heq
    · exact ih (fun x hx => hpr x (by simp [hx])) (fun x hx => hlt x (by simp [hx])) hd

lemma factorization_prod_pairs {L : List (ℕ × ℕ)}
    (hpr : ∀ x ∈ L, x.1.Prime) (hpair : L.Pairwise (fun x y => x.1 < y.1))
    {p e : ℕ} (hmem : (p, e) ∈ L) :
    ((L.map (fun (q, f) => q ^ f : ℕ × ℕ → ℕ)).prod).factorization p = e := by
  induction L with
  | nil => simp at hmem
  | cons a L ih =>
    rcases a with ⟨q, f⟩
    have ha := hpr (q, f) (by simp)
    have hLpr : ∀ x ∈ L, x.1.Prime := fun x hx => hpr x (by simp [hx])
    have hp_cons := List.pairwise_cons.mp hpair
    have hpos1 : q ^ f ≠ 0 := (pow_pos ha.pos _).ne'
    have hpos2 : (L.map (fun (q, f) => q ^ f : ℕ × ℕ → ℕ)).prod ≠ 0 := (prod_pairs_pos hLpr).ne'
    rw [List.map_cons, List.prod_cons, Nat.factorization_mul hpos1 hpos2, Finsupp.add_apply,
      ha.factorization_pow, Finsupp.single_apply]
    rcases List.mem_cons.mp hmem with hEq | hmem'
    · simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hnd : ¬ p ∣ (L.map (fun (q, f) => q ^ f : ℕ × ℕ → ℕ)).prod :=
        not_dvd_prod_pairs ha hLpr hp_cons.1
      rw [if_pos rfl, Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · have hne : q ≠ p := (hp_cons.1 (p, e) hmem').ne
      rw [if_neg hne, zero_add]
      exact ih hLpr hp_cons.2 hmem'

lemma rest_of_pairs {e0 : ℕ} {rest : List (ℕ × ℕ)}
    (hall : ∀ x ∈ (3, e0) :: rest, x.1.Prime ∧ Odd x.1 ∧ 1 ≤ x.2)
    (hpair : ((3, e0) :: rest).Pairwise (fun x y => x.1 < y.1)) :
    let n := (((3, e0) :: rest).map fun (p, e) => p ^ e).prod
    n.factorization 3 = e0 ∧ Rest n (3 ^ e0) (rest.map Prod.fst) := by
  intro n
  have hpr : ∀ x ∈ (3, e0) :: rest, x.1.Prime := fun x hx => (hall x hx).1
  have hfac : ∀ x ∈ (3, e0) :: rest, n.factorization x.1 = x.2 := fun x hx =>
    factorization_prod_pairs hpr hpair hx
  have h3 : n.factorization 3 = e0 := hfac (3, e0) (by simp)
  have hpc := List.pairwise_cons.mp hpair
  refine ⟨h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.pairwise_map.mpr hpc.2
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact (hall x (by simp [hx])).1
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    exact (hall x (by simp [hx])).2.1
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    rw [hfac x (by simp [hx])]
    exact (hall x (by simp [hx])).2.2
  · intro p hp hd
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    have hpx := (hall x (by simp [hx])).1
    have heq := (Nat.prime_dvd_prime_iff_eq hpx Nat.prime_three).mp (hpx.dvd_of_dvd_pow hd)
    exact (hpc.1 x hx).ne heq.symm
  · have hmap : (rest.map Prod.fst).map (fun p => p ^ n.factorization p) =
        rest.map (fun (p, e) => p ^ e) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      simp only [Function.comp_apply, hfac x (by simp [hx])]
    change n = 3 ^ e0 * numProd n (rest.map Prod.fst)
    rw [numProd, hmap]
    simp [n]



def checkLastFast (lo m T : ℕ) : Bool :=
  let g := 2 * m - T
  let hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m)
  if hi < lo then true
  else decide ((hi + 1) * 72 ≤ 2 * m) &&
    let p := (T - 1) / g
    let q := T / g + 1
    decide (22 < g) &&
    (p < lo || LIMIT ≤ m * p || 22 < T - p * g || holesB.all (· != (T - p * g))) &&
    (q < lo || 2 * m ≤ q * g || LIMIT ≤ m * q * q)

private lemma checkLastFast_imp {lo m T : ℕ} (h : checkLastFast lo m T = true) :
    checkLast 24 holesB 22 false lo m T = true := by
  unfold checkLastFast at h
  unfold checkLast
  dsimp only at h ⊢
  split at h
  · rename_i hlt; rw [if_pos hlt]
  · rename_i hlt; rw [if_neg hlt]
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
    rw [if_pos h3, if_pos h4]
    exact ⟨h1, ⟨h2, rfl⟩, rfl⟩

def scanPowFast (p m T reserve : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, P, S =>
    let M := m * P
    let R := T * S
    if LIMIT ≤ M * reserve || 2 * M ≤ R then true
    else (if dead 1 (p + 2) M R then true else checkLastFast (p + 2) M R) &&
      scanPowFast p m T reserve k (P * p) (S * p + 1)

def checkRem2Fast (lo m T : ℕ) : Bool :=
  if 2 * m ≤ T then true
  else
    let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
    if dead 2 first m T then true
    else if skipExcess holesB 22 m T then
      checkTail 24 bigMB holesB 22 2 true lo m T
    else
      let upper := scanCap 2 m T
      scanOdd (fun p => dead 2 p m T)
        (fun p => decide ((p + 1) * 72 ≤ 2 * m) && scanPowFast p m T (p + 2) 20 p (p + 1))
        64 first ((upper - first) / 2 + 1)

def check_p1_ge2_range (lo cnt : ℕ) : Bool :=
  scanOdd (fun _ => false)
    (fun p1 => if !isPrimeB p1 then true else
      scanPow (checkTail 24 bigMB holesB 22 2 false (p1 + 2)) p1 1824075 3644732
        (oddNum 2 (p1 + 2)) 20 (p1 * p1) (p1 * p1 + p1 + 1))
    64 lo cnt

def check_p1_range (lo cnt : ℕ) : Bool :=
  scanOdd (fun _ => false)
    (fun p1 => if !isPrimeB p1 then true else
      checkRem2Fast (p1 + 2) (1824075 * p1) (3644732 * (p1 + 1)))
    64 lo cnt

private lemma baseB_ok : checkBaseB 24 1453 8 = true := by decide +kernel
private lemma holesB_ok : checkHolesB 24 22 holesB = true := by decide +kernel
private lemma bigMB_ok : LIMIT * (3 * 24) + bigMB * (3 * 24) ≤ 2 * bigMB * bigMB := by decide +kernel

private lemma scanPowFast_sound {n m p q : ℕ} (P : Problem n) (h : Rest n m [p, q])
    (hm : Dense 24 m) (hstep : (p + 1) * 72 ≤ 2 * m) (hnext : p + 2 ≤ q)
    (hc : scanPowFast p m (sigma 1 m) (p + 2) 20 p (p + 1) = true) :
    Dense 24 n ∧ ExcessAdmissible 24 holesB n := by
  have hres : p + 2 ≤ numProd n [q] := by
    have := h.push.tailOddNum (lo := p + 2) (by intro z hz; simp at hz; subst hz; exact hnext)
    simpa [oddNum] using this
  have hp := h.prime p (by simp)
  have he : 1 ≤ n.factorization p := h.exp p (by simp)
  have hgen : ∀ (fuel b : ℕ), b ≤ n.factorization p →
      scanPowFast p m (sigma 1 m) (p + 2) fuel (p ^ b) (powSum p b) = true →
      (if dead 1 (p + 2) (m * p ^ n.factorization p) (sigma 1 (m * p ^ n.factorization p)) then true
       else checkLastFast (p + 2) (m * p ^ n.factorization p) (sigma 1 (m * p ^ n.factorization p))) = true := by
    intro fuel
    induction fuel with
    | zero => intro _ _ hc'; simp [scanPowFast] at hc'
    | succ fuel ih =>
      intro b hb hc'
      have hdiv := mul_dvd_mul_left m (pow_dvd_pow p hb)
      have hlt := (Nat.le_of_dvd (h.push.m_pos P) hdiv).trans_lt (h.push.m_lt P (by simp))
      have hdef := sigma_deficient P.primitive (hdiv.trans h.push.m_dvd) hlt
      rw [h.sigma_mul_head b] at hdef
      have hpm := Nat.pow_le_pow_right hp.pos hb
      have hsize : m * p ^ b * (p + 2) < LIMIT :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left m hpm) hres).trans_lt (h.push.eq_mul ▸ P.size)
      simp only [scanPowFast, not_le.mpr hsize, not_le.mpr hdef, decide_false, Bool.or_self,
        Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc'
      by_cases hh : b = n.factorization p
      · rw [← hh, h.sigma_mul_head b]; exact hc'.1
      · exact ih (b + 1) (by omega) (by simpa only [pow_succ, powSum] using hc'.2)
  have hres1 := hgen 20 1 he (by simpa only [pow_one, powSum, one_mul] using hc)
  have hdead : ¬ dead 1 (p + 2) (m * p ^ n.factorization p) (sigma 1 (m * p ^ n.factorization p)) = true :=
    fun hd => dead_sound P h.push (by omega) (by intro z hz; simp at hz; subst hz; exact hnext) hd
  rw [if_neg hdead] at hres1
  exact checkLast_sound (by decide : 1 ≤ 24) (checkHolesB_hmax holesB_ok) P h.push hnext
    (hm.liftPow (by decide) hp (h.free p (by simp)) (by simpa using hstep)) (by simp)
    (checkLastFast_imp hres1)

private lemma checkRem2Fast_sound {n m p q lo : ℕ} (P : Problem n) (h : Rest n m [p, q])
    (hlo0 : 2 ≤ lo) (hlo : ∀ z ∈ [p, q], lo ≤ z) (hm : Dense 24 m)
    (hc : checkRem2Fast lo m (sigma 1 m) = true) :
    Dense 24 n ∧ ExcessAdmissible 24 holesB n := by
  let T := sigma 1 m
  let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
  have hl1 : lo ≤ first := (le_max_left _ _).trans (oddAtLeast_ge _)
  have hl2 : first ≤ p := oddAtLeast_le
    (max_le (hlo p (by simp)) (h.cut_le P (by simp))) (h.odd p (by simp))
  have hdef := h.deficient P (by simp)
  have hdead : ¬ dead 2 first m T = true :=
    fun hh => dead_sound P h (hlo0.trans hl1) (h.all_ge_head hl2) hh
  unfold checkRem2Fast at hc
  rw [if_neg (not_le.mpr hdef)] at hc
  change (if dead 2 first m T then true else _) = true at hc
  rw [if_neg hdead] at hc
  by_cases hsk : skipExcess holesB 22 m T = true
  · rw [if_pos hsk] at hc
    exact checkTail_sound (done := true) (by decide : 1 ≤ 24) bigMB_ok (checkHolesB_hmax holesB_ok)
      P h hlo0 hlo hm (fun _ => skipExcess_sound (checkHolesB_hmax holesB_ok) P h hsk)
      (by simpa only [List.length_cons, List.length_nil] using hc)
  · rw [if_neg hsk] at hc
    have hupper := h.head_upper P
    obtain ⟨a, ha⟩ := h.odd p (by simp)
    obtain ⟨b, hb⟩ := oddAtLeast_odd (max lo (T / (2 * m - T) + 1))
    have hp_eq : p = first + 2 * (a - b) := by change first = 2 * b + 1 at hb; omega
    have hi : a - b < (scanCap 2 m T - first) / 2 + 1 := by
      change p ≤ scanCap 2 m T at hupper; omega
    have hpDead (z : ℕ) (hz0 : first ≤ z) (hz : z ≤ first + 2 * (a - b))
        (ht : dead 2 z m T = true) : False :=
      dead_sound P h ((hlo0.trans hl1).trans hz0) (h.all_ge_head (hp_eq ▸ hz)) ht
    have ht := scanOdd_sound hi hpDead hc
    rw [← hp_eq] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
    have hnext : p + 2 ≤ q := h.lower_next (le_refl p) q (by simp)
    exact scanPowFast_sound P h hm ht.1 hnext ht.2

private lemma dense_core_p1 {p1 f1 : ℕ} (hp1_pos : 0 < p1) (hp1_le : p1 ≤ 1453) :
    Dense 24 (1824075 * p1 ^ f1) := by
  obtain ⟨A, hCP, hcover, hbase⟩ := baseSeedB baseB_ok
  have h1 := extend_once (by decide : 1 ≤ 24) (p := 11) (by decide) (by decide) hbase
  have h2 := extend_pow (by decide : 1 ≤ 24) (p := p1) hp1_pos hp1_le h1 f1
  have heq : baseNumberB * 11 = 1824075 := by decide
  rw [heq] at h2
  exact h2.dense hCP hcover

private lemma finish_from_check {n : ℕ} (P : Problem n) (h3 : n.factorization 3 = 2)
    (hdvd : baseNumberB ∣ n) (hDE : Dense 24 n ∧ ExcessAdmissible 24 holesB n) : n.Pseudoperfect := by
  rcases hDE.2 with he | he
  · exact hDE.1.toPseudo P (by omega) he
  · by_cases hlarge : 24 ≤ sigma 1 n - 2 * n
    · exact hDE.1.toPseudo P (by omega) hlarge
    · exact smallPseudoB P holesB_ok hdvd (not_le.mp hlarge) he

private lemma sig9 : sigma 1 (3 ^ 2) = 13 := by rw [← powSum_eq_sigma Nat.prime_three]; decide

private lemma sig225 : sigma 1 225 = 403 := by
  have hm : 225 = 3 ^ 2 * 5 ^ 2 := by decide
  have hc : Nat.Coprime (3 ^ 2) (5 ^ 2) := by decide
  rw [hm, isMultiplicative_sigma.map_mul_of_coprime hc,
    ← powSum_eq_sigma Nat.prime_three, ← powSum_eq_sigma (by decide : Nat.Prime 5)]
  decide

private lemma sig2475 : sigma 1 2475 = 4836 := by
  have hm : 2475 = 225 * 11 ^ 1 := by decide
  have hc : Nat.Coprime 225 (11 ^ 1) := by decide
  rw [hm, isMultiplicative_sigma.map_mul_of_coprime hc, sig225,
    ← powSum_eq_sigma (by decide : Nat.Prime 11)]
  decide

private lemma sig27225 : sigma 1 27225 = 53599 := by
  have hm : 27225 = 225 * 11 ^ 2 := by decide
  have hc : Nat.Coprime 225 (11 ^ 2) := by decide
  rw [hm, isMultiplicative_sigma.map_mul_of_coprime hc, sig225,
    ← powSum_eq_sigma (by decide : Nat.Prime 11)]
  decide

private lemma sig1824075 : sigma 1 1824075 = 3644732 := by
  have hm : 1824075 = 27225 * 67 ^ 1 := by decide
  have hc : Nat.Coprime 27225 (67 ^ 1) := by decide
  rw [hm, isMultiplicative_sigma.map_mul_of_coprime hc, sig27225,
    ← powSum_eq_sigma (by decide : Nat.Prime 67)]
  decide

private lemma solve_p1_band {n p1 p2 p3 lo cnt : ℕ} (P : Problem n) (h3 : n.factorization 3 = 2)
    (h3m : Rest n 1824075 [p1, p2, p3])
    (hlo_odd : Odd lo) (hp1_lo : lo ≤ p1) (hp1_hi : p1 ≤ 1453)
    (hcnt : (p1 - lo) / 2 < cnt)
    (hc1 : check_p1_range lo cnt = true)
    (hc2 : check_p1_ge2_range lo cnt = true) : n.Pseudoperfect := by
  have h4 := h3m.push
  have hp1_pr := h3m.prime p1 (by simp)
  have hp1_odd := h3m.odd p1 (by simp)
  obtain ⟨a, ha⟩ := hp1_odd
  obtain ⟨b, hb⟩ := hlo_odd
  have hi : a - b < cnt := by omega
  have hp1_eq : lo + 2 * (a - b) = p1 := by omega
  have hnext := h3m.lower_next (le_refl p1)
  have hdvd : baseNumberB ∣ 1824075 := by decide
  by_cases hf1 : n.factorization p1 = 1
  · unfold check_p1_range at hc1
    have ht := scanOdd_sound hi (fun _ _ _ hf => Bool.false_ne_true hf) hc1
    rw [hp1_eq] at ht
    simp only [isPrimeB_of_prime hp1_pr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht
    have hm1 : 1824075 * p1 ^ n.factorization p1 = 1824075 * p1 := by rw [hf1, pow_one]
    have hsig1 : sigma 1 (1824075 * p1 ^ n.factorization p1) = 3644732 * (p1 + 1) := by
      rw [h3m.sigma_mul_head, hf1, sig1824075]; simp [powSum]
    have hDE := checkRem2Fast_sound P h4 (by omega) hnext (dense_core_p1 hp1_pr.pos hp1_hi)
      (by rw [hsig1, hm1]; exact ht)
    exact finish_from_check P h3 (hdvd.trans h3m.m_dvd) hDE
  · have hf2 : 2 ≤ n.factorization p1 := by have := h3m.exp p1 (by simp); omega
    unfold check_p1_ge2_range at hc2
    have ht := scanOdd_sound hi (fun _ _ _ hf => Bool.false_ne_true hf) hc2
    rw [hp1_eq] at ht
    simp only [isPrimeB_of_prime hp1_pr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht
    have hB : oddNum 2 (p1 + 2) ≤ numProd n [p2, p3] := h4.tailOddNum hnext
    have hpw := scanPow_sound P h3m (by simp) hB (e := 2) hf2 (by
      rw [sig1824075]
      have hsq : p1 ^ 2 = p1 * p1 := pow_two p1
      have hps : powSum p1 2 = p1 * p1 + p1 + 1 := by simp [powSum]; ring
      rwa [hsq, hps])
    have hDE := checkTail_sound (done := false) (by decide : 1 ≤ 24) bigMB_ok (checkHolesB_hmax holesB_ok)
      P h4 (by omega) hnext (dense_core_p1 hp1_pr.pos hp1_hi) (by simp)
      (by simpa only [List.length_cons, List.length_nil] using hpw)
    exact finish_from_check P h3 (hdvd.trans h3m.m_dvd) hDE

def check_e5_ge3 : Bool :=
  let resv := oddNum 3 69
  scanPow (fun m5 T5 =>
    scanPow (fun m11 T11 =>
      scanPow (checkTail 24 bigMB holesB 22 3 false 69) 67 m11 T11 resv 20 67 68)
      11 m5 T5 (67 * resv) 20 11 12)
    5 9 13 (11 * (67 * resv)) 20 125 156

def check_52_111 : Bool :=
  scanPow (checkTail 24 bigMB holesB 22 3 false 69) 67 2475 4836 (oddNum 3 69) 20 67 68

def check_52_11ge3 : Bool :=
  let resv := oddNum 3 69
  scanPow (fun m11 T11 =>
    scanPow (checkTail 24 bigMB holesB 22 3 false 69) 67 m11 T11 resv 20 67 68)
    11 225 403 (67 * resv) 20 1331 1464

def check_52_112_67ge2 : Bool :=
  scanPow (checkTail 24 bigMB holesB 22 3 false 69) 67 27225 53599 (oddNum 3 69) 20 4489 4557

private lemma ok_e5_ge3 : check_e5_ge3 = true := by decide +kernel
private lemma ok_52_111 : check_52_111 = true := by decide +kernel
private lemma ok_52_11ge3 : check_52_11ge3 = true := by decide +kernel
private lemma ok_52_112_67ge2 : check_52_112_67ge2 = true := by decide +kernel
private lemma ok_b4_1 : check_p1_range 1231 112 = true := by decide +kernel
private lemma ok_b4_2 : check_p1_ge2_range 1231 112 = true := by decide +kernel

private lemma dense_core {e5 e11 e67 : ℕ} (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he67 : 1 ≤ e67) :
    Dense 24 (3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 67 ^ e67) := by
  obtain ⟨A, hCP, hcover, hbase⟩ := baseSeedB baseB_ok
  have h1 := extend_pow (by decide : 1 ≤ 24) (p := 5) (by decide) (by decide) hbase (e5 - 2)
  have h2 := extend_pow (by decide : 1 ≤ 24) (p := 11) (by decide) (by decide) h1 (e11 - 1)
  have h3 := extend_pow (by decide : 1 ≤ 24) (p := 67) (by decide) (by decide) h2 (e67 - 1)
  have heq : baseNumberB * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 67 ^ (e67 - 1) =
      3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 67 ^ e67 := by
    have h5e : 5 ^ 2 * 5 ^ (e5 - 2) = 5 ^ e5 := by rw [← pow_add, Nat.add_sub_of_le he5]
    calc baseNumberB * 5 ^ (e5 - 2) * 11 ^ (e11 - 1) * 67 ^ (e67 - 1)
        = 3 ^ 2 * (5 ^ 2 * 5 ^ (e5 - 2)) * (11 * 11 ^ (e11 - 1)) * (67 * 67 ^ (e67 - 1)) := by
          unfold baseNumberB; ring
      _ = 3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 67 ^ e67 := by
          rw [h5e, ← pow_eq_one_mul he11, ← pow_eq_one_mul he67]
  exact heq ▸ h3.dense hCP hcover

private lemma base_dvd_core {e5 e11 e67 : ℕ} (he5 : 2 ≤ e5) (he11 : 1 ≤ e11) (he67 : 1 ≤ e67) :
    baseNumberB ∣ 3 ^ 2 * 5 ^ e5 * 11 ^ e11 * 67 ^ e67 := by
  have hb : baseNumberB = 3 ^ 2 * 5 ^ 2 * 11 ^ 1 * 67 ^ 1 := by decide
  rw [hb]
  exact Nat.mul_dvd_mul
    (Nat.mul_dvd_mul
      (Nat.mul_dvd_mul dvd_rfl (pow_dvd_pow 5 he5))
      (pow_dvd_pow 11 he11))
    (pow_dvd_pow 67 he67)

private lemma solve_e5_ge3 {n p1 p2 p3 : ℕ} (P : Problem n) (h3 : n.factorization 3 = 2)
    (h : Rest n (3 ^ 2) [5, 11, 67, p1, p2, p3])
    (he5 : 3 ≤ n.factorization 5) (hlo : ∀ q ∈ [p1, p2, p3], 69 ≤ q) : n.Pseudoperfect := by
  have h1 := h.push
  have h2 := h1.push
  have h3' := h2.push
  have he11 := h1.exp 11 (by simp)
  have he67 := h2.exp 67 (by simp)
  have hB3 : oddNum 3 69 ≤ numProd n [p1, p2, p3] := h3'.tailOddNum hlo
  have hB2 : 67 * oddNum 3 69 ≤ numProd n [67, p1, p2, p3] :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) 67) hB3
  have hB1 : 11 * (67 * oddNum 3 69) ≤ numProd n [11, 67, p1, p2, p3] :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) 11) hB2
  have hc0 : check_e5_ge3 = true := ok_e5_ge3
  unfold check_e5_ge3 at hc0; dsimp only at hc0
  have hc1 := scanPow_sound P h (by simp) hB1 (e := 3) he5 (by
    rw [sig9]; simpa only [show (3 : ℕ) ^ 2 = 9 by decide, show (5 : ℕ) ^ 3 = 125 by decide,
      show powSum 5 3 = 156 by decide] using hc0)
  have hc2 := scanPow_sound P h1 (by simp) hB2 (e := 1) he11 (by simpa only [pow_one, powSum, one_mul] using hc1)
  have hc3 := scanPow_sound P h2 (by simp) hB3 (e := 1) he67 (by simpa only [pow_one, powSum, one_mul] using hc2)
  have hDE := checkTail_sound (done := false) (by decide : 1 ≤ 24) bigMB_ok (checkHolesB_hmax holesB_ok)
    P h3' (by decide) hlo (dense_core (by omega) he11 he67) (by simp)
    (by simpa only [List.length_cons, List.length_nil] using hc3)
  exact finish_from_check P h3 ((base_dvd_core (by omega) he11 he67).trans h3'.m_dvd) hDE

private lemma solve_52_111 {n p1 p2 p3 : ℕ} (P : Problem n) (h3 : n.factorization 3 = 2)
    (h : Rest n (3 ^ 2) [5, 11, 67, p1, p2, p3])
    (he5 : n.factorization 5 = 2) (he11 : n.factorization 11 = 1)
    (hlo : ∀ q ∈ [p1, p2, p3], 69 ≤ q) : n.Pseudoperfect := by
  have h2 := h.push.push
  have hm : 3 ^ 2 * 5 ^ n.factorization 5 * 11 ^ n.factorization 11 = 2475 := by rw [he5, he11]; decide
  have h2m : Rest n 2475 [67, p1, p2, p3] := hm ▸ h2
  have h3' := h2m.push
  have he67 := h2m.exp 67 (by simp)
  have hB3 : oddNum 3 69 ≤ numProd n [p1, p2, p3] := h3'.tailOddNum hlo
  have hc0 : check_52_111 = true := ok_52_111
  unfold check_52_111 at hc0
  have hc3 := scanPow_sound P h2m (by simp) hB3 (e := 1) he67 (by
    rw [sig2475]; simpa only [pow_one, powSum, one_mul] using hc0)
  have hden : Dense 24 (2475 * 67 ^ n.factorization 67) := by
    have hd := dense_core (e5 := 2) (e11 := 1) (e67 := n.factorization 67) le_rfl le_rfl he67
    simpa [show (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 1 = 2475 by decide] using hd
  have hDE := checkTail_sound (done := false) (by decide : 1 ≤ 24) bigMB_ok (checkHolesB_hmax holesB_ok)
    P h3' (by decide) hlo hden (by simp) (by simpa only [List.length_cons, List.length_nil] using hc3)
  have hdvd : baseNumberB ∣ 2475 * 67 ^ n.factorization 67 := by
    have hb := base_dvd_core (e5 := 2) (e11 := 1) (e67 := n.factorization 67) le_rfl le_rfl he67
    simpa [show (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 1 = 2475 by decide] using hb
  exact finish_from_check P h3 (hdvd.trans h3'.m_dvd) hDE

private lemma solve_52_11ge3 {n p1 p2 p3 : ℕ} (P : Problem n) (h3 : n.factorization 3 = 2)
    (h : Rest n (3 ^ 2) [5, 11, 67, p1, p2, p3])
    (he5 : n.factorization 5 = 2) (he11 : 3 ≤ n.factorization 11)
    (hlo : ∀ q ∈ [p1, p2, p3], 69 ≤ q) : n.Pseudoperfect := by
  have h1 := h.push
  have hm : 3 ^ 2 * 5 ^ n.factorization 5 = 225 := by rw [he5]; decide
  have h1m : Rest n 225 [11, 67, p1, p2, p3] := hm ▸ h1
  have h2 := h1m.push
  have h3' := h2.push
  have he67 := h2.exp 67 (by simp)
  have hB3 : oddNum 3 69 ≤ numProd n [p1, p2, p3] := h3'.tailOddNum hlo
  have hB2 : 67 * oddNum 3 69 ≤ numProd n [67, p1, p2, p3] :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) 67) hB3
  have hc0 : check_52_11ge3 = true := ok_52_11ge3
  unfold check_52_11ge3 at hc0; dsimp only at hc0
  have hc2 := scanPow_sound P h1m (by simp) hB2 (e := 3) he11 (by
    rw [sig225]; simpa only [show (11 : ℕ) ^ 3 = 1331 by decide, show powSum 11 3 = 1464 by decide] using hc0)
  have hc3 := scanPow_sound P h2 (by simp) hB3 (e := 1) he67 (by simpa only [pow_one, powSum, one_mul] using hc2)
  have hden : Dense 24 (225 * 11 ^ n.factorization 11 * 67 ^ n.factorization 67) := by
    have hd := dense_core (e5 := 2) (e11 := n.factorization 11) (e67 := n.factorization 67) le_rfl (by omega) he67
    simpa [show (3 : ℕ) ^ 2 * 5 ^ 2 = 225 by decide] using hd
  have hDE := checkTail_sound (done := false) (by decide : 1 ≤ 24) bigMB_ok (checkHolesB_hmax holesB_ok)
    P h3' (by decide) hlo hden (by simp) (by simpa only [List.length_cons, List.length_nil] using hc3)
  have hdvd : baseNumberB ∣ 225 * 11 ^ n.factorization 11 * 67 ^ n.factorization 67 := by
    have hb := base_dvd_core (e5 := 2) (e11 := n.factorization 11) (e67 := n.factorization 67) le_rfl (by omega) he67
    simpa [show (3 : ℕ) ^ 2 * 5 ^ 2 = 225 by decide] using hb
  exact finish_from_check P h3 (hdvd.trans h3'.m_dvd) hDE

private lemma solve_52_112_67ge2 {n p1 p2 p3 : ℕ} (P : Problem n) (h3 : n.factorization 3 = 2)
    (h : Rest n (3 ^ 2) [5, 11, 67, p1, p2, p3])
    (he5 : n.factorization 5 = 2) (he11 : n.factorization 11 = 2) (he67 : 2 ≤ n.factorization 67)
    (hlo : ∀ q ∈ [p1, p2, p3], 69 ≤ q) : n.Pseudoperfect := by
  have h2 := h.push.push
  have hm : 3 ^ 2 * 5 ^ n.factorization 5 * 11 ^ n.factorization 11 = 27225 := by rw [he5, he11]; decide
  have h2m : Rest n 27225 [67, p1, p2, p3] := hm ▸ h2
  have h3' := h2m.push
  have hB3 : oddNum 3 69 ≤ numProd n [p1, p2, p3] := h3'.tailOddNum hlo
  have hc0 : check_52_112_67ge2 = true := ok_52_112_67ge2
  unfold check_52_112_67ge2 at hc0
  have hc3 := scanPow_sound P h2m (by simp) hB3 (e := 2) he67 (by
    rw [sig27225]; simpa only [show (67 : ℕ) ^ 2 = 4489 by decide, show powSum 67 2 = 4557 by decide] using hc0)
  have hden : Dense 24 (27225 * 67 ^ n.factorization 67) := by
    have hd := dense_core (e5 := 2) (e11 := 2) (e67 := n.factorization 67) le_rfl (by decide) (by omega)
    simpa [show (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 = 27225 by decide] using hd
  have hDE := checkTail_sound (done := false) (by decide : 1 ≤ 24) bigMB_ok (checkHolesB_hmax holesB_ok)
    P h3' (by decide) hlo hden (by simp) (by simpa only [List.length_cons, List.length_nil] using hc3)
  have hdvd : baseNumberB ∣ 27225 * 67 ^ n.factorization 67 := by
    have hb := base_dvd_core (e5 := 2) (e11 := 2) (e67 := n.factorization 67) le_rfl (by decide) (by omega)
    simpa [show (3 : ℕ) ^ 2 * 5 ^ 2 * 11 ^ 2 = 27225 by decide] using hb
  exact finish_from_check P h3 (hdvd.trans h3'.m_dvd) hDE

end OMA.OddWeirdSplit_H4

open OMA.OddWeirdSplit_H4 ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H1_R1.H4
  intro hband
  dsimp only
  intro h1455 xs ys ⟨hslots, hfold, hlen⟩ ⟨hpr, hpair⟩ hnlt hweird hprim
  rcases xs with _ | ⟨⟨a0, e0⟩, _ | ⟨⟨a1, e1⟩, _ | ⟨⟨a2, e2⟩, _ | ⟨⟨a3, e3⟩, _ | ⟨xx, xs⟩⟩⟩⟩⟩ <;>
    simp at hslots
  obtain ⟨⟨_, rfl, _, he0⟩, ⟨_, rfl, he1⟩, ⟨_, rfl, he2⟩, ⟨_, rfl, he3⟩⟩ := hslots
  have he0' : e0 = 2 := he0.symm
  subst he0'
  rcases ys with _ | ⟨⟨p1, f1⟩, _ | ⟨⟨p2, f2⟩, _ | ⟨⟨p3, f3⟩, _ | ⟨yx, ys⟩⟩⟩⟩ <;>
    simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hfold
  obtain ⟨hp1_ge, hp1_gt2, hp1_pr, hp1_odd, hf1,
    hp2_ge, hp2_gt2, hp2_pr, hp2_odd, hf2,
    hp3_ge, hp3_gt2, hp3_pr, hp3_odd, hf3, _⟩ := hfold
  let L : List (ℕ × ℕ) := [(3, 2), (5, e1), (11, e2), (67, e3), (p1, f1), (p2, f2), (p3, f3)]
  have hall : ∀ x ∈ L, x.1.Prime ∧ Odd x.1 ∧ 1 ≤ x.2 := by
    intro x hx
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Nat.prime_three, ⟨1, rfl⟩, by decide⟩
    · exact ⟨show Nat.Prime 5 by decide, ⟨2, rfl⟩, by omega⟩
    · exact ⟨show Nat.Prime 11 by decide, ⟨5, rfl⟩, by omega⟩
    · exact ⟨show Nat.Prime 67 by decide, ⟨33, rfl⟩, by omega⟩
    · exact ⟨hp1_pr, hp1_odd, by omega⟩
    · exact ⟨hp2_pr, hp2_odd, by omega⟩
    · exact ⟨hp3_pr, hp3_odd, by omega⟩
  have hpairL : L.Pairwise (fun x y => x.1 < y.1) := by simpa [L] using hpair
  obtain ⟨hfac3, hrest0⟩ := rest_of_pairs hall hpairL
  set n := (L.map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod
  have hP : Problem n := ⟨hnlt, hweird.1, hprim⟩
  have hfac5 : n.factorization 5 = e1 :=
    factorization_prod_pairs (fun x hx => (hall x hx).1) hpairL (by simp [L])
  have hfac11 : n.factorization 11 = e2 :=
    factorization_prod_pairs (fun x hx => (hall x hx).1) hpairL (by simp [L])
  have hfac67 : n.factorization 67 = e3 :=
    factorization_prod_pairs (fun x hx => (hall x hx).1) hpairL (by simp [L])
  have hrest : Rest n (3 ^ 2) [5, 11, 67, p1, p2, p3] := by simpa [L] using hrest0
  have hlo69 : ∀ q ∈ [p1, p2, p3], 69 ≤ q := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> omega
  by_cases he5_3 : 3 ≤ e1
  · exact hweird.2 (solve_e5_ge3 hP hfac3 hrest (by change 3 ≤ n.factorization 5; rw [hfac5]; omega) hlo69)
  · have he5_2 : e1 = 2 := by omega
    subst he5_2
    by_cases he11_1 : e2 = 1
    · exact hweird.2 (solve_52_111 hP hfac3 hrest hfac5 (by change n.factorization 11 = 1; rw [hfac11]; omega) hlo69)
    · by_cases he11_3 : 3 ≤ e2
      · exact hweird.2 (solve_52_11ge3 hP hfac3 hrest hfac5 (by change 3 ≤ n.factorization 11; rw [hfac11]; omega) hlo69)
      · have he11_2 : e2 = 2 := by omega
        subst he11_2
        by_cases hp1_1455 : 1455 ≤ p1
        · exact h1455 [(3, 2), (5, 2), (11, 2), (67, e3)] [(p1, f1), (p2, f2), (p3, f3)]
            ⟨by simp [Nat.prime_three, show Nat.Prime 5 by decide, show Nat.Prime 11 by decide,
                show Nat.Prime 67 by decide, he3],
              by simp [hp1_1455, hp1_gt2, hp1_pr, hp1_odd, hf1, hp2_ge, hp2_gt2, hp2_pr, hp2_odd, hf2,
                hp3_ge, hp3_gt2, hp3_pr, hp3_odd, hf3],
              rfl⟩
            ⟨hpr, hpair⟩ hnlt hweird hprim
        · by_cases he67_2 : 2 ≤ e3
          · exact hweird.2 (solve_52_112_67ge2 hP hfac3 hrest hfac5 hfac11
              (by change 2 ≤ n.factorization 67; rw [hfac67]; omega) hlo69)
          · have he67_1 : e3 = 1 := by omega
            subst he67_1
            by_cases hp1_1067 : 1067 ≤ p1
            · by_cases hp1_1229 : p1 ≤ 1229
              · exact hband p1 f1 p2 f2 p3 f3 hp1_1067 hp1_1229 hp2_ge hp3_ge
                  hp1_pr hp2_pr hp3_pr hp1_odd hp2_odd hp3_odd hf1 hf2 hf3 hnlt hweird hprim
              · have hp1_lo4 : 1231 ≤ p1 := by obtain ⟨k, hk⟩ := hp1_odd; omega
                have hp1_hi4 : p1 ≤ 1453 := by obtain ⟨k, hk⟩ := hp1_odd; omega
                have h3' := hrest.push.push.push
                have hm : 3 ^ 2 * 5 ^ n.factorization 5 * 11 ^ n.factorization 11 * 67 ^ n.factorization 67 = 1824075 := by
                  rw [hfac5, hfac11, hfac67]; decide
                have h3m : Rest n 1824075 [p1, p2, p3] := hm ▸ h3'
                exact hweird.2 (solve_p1_band hP hfac3 h3m ⟨615, rfl⟩ hp1_lo4 hp1_hi4 (by omega) ok_b4_1 ok_b4_2)
            · have hp1_le1065 : p1 ≤ 1065 := by obtain ⟨k, hk⟩ := hp1_odd; omega
              have h3' := hrest.push.push.push
              have hm : 3 ^ 2 * 5 ^ n.factorization 5 * 11 ^ n.factorization 11 * 67 ^ n.factorization 67 = 1824075 := by
                rw [hfac5, hfac11, hfac67]; decide
              have h3m : Rest n 1824075 [p1, p2, p3] := hm ▸ h3'
              have h4 := h3m.push
              have hdef := sigma_deficient hprim (by
                have hd : 1824075 * p1 ∣ 1824075 * p1 ^ n.factorization p1 :=
                  mul_dvd_mul_left _ (by simpa using pow_dvd_pow p1 (h3m.exp p1 (by simp)))
                exact hd.trans h4.m_dvd) (by
                have hd : 1824075 * p1 ∣ 1824075 * p1 ^ n.factorization p1 :=
                  mul_dvd_mul_left _ (by simpa using pow_dvd_pow p1 (h3m.exp p1 (by simp)))
                exact (Nat.le_of_dvd (h4.m_pos hP) hd).trans_lt (h4.m_lt hP (by simp)))
              have hsig1 : sigma 1 (1824075 * p1) = sigma 1 1824075 * (p1 + 1) := by
                simpa [powSum] using h3m.sigma_mul_head 1
              rw [hsig1, sig1824075] at hdef
              omega

end
end
