import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2.R3.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3.H2.R3.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3_H3_R2

open Finset
open scoped Classical

-- A simple odd prime belongs to C precisely when it divides the product for C.
private theorem closed_block {n : ℕ} (h2 : 2 ∈ n.primeFactors) :
    ∃ C : Finset ℕ, C ⊆ n.primeFactors ∧ 2 ∈ C ∧
      (∀ p ∈ C, p ≠ 2 → n.factorization p = 1) ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
        (p ∈ C ↔ p ∣ ∏ x ∈ C, (1 + x ^ n.factorization x))) ∧
      ∀ t ∈ n.primeFactors, t ≠ 2 → n.factorization t = 1 →
        ∀ u : ℕ, Relation.ReflTransGen (fun a b =>
          a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u →
          u ∣ 1 + 2 ^ n.factorization 2 → t ∈ C := by
  let edge := fun a b : ℕ =>
    a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1
  let rise := fun p => ∃ u : ℕ, Relation.ReflTransGen edge p u ∧
      u ∣ 1 + 2 ^ n.factorization 2
  let C := n.primeFactors.filter fun p => p = 2 ∨ (n.factorization p = 1 ∧ rise p)
  have tC : 2 ∈ C := mem_filter.mpr ⟨h2, Or.inl rfl⟩
  refine ⟨C, filter_subset _ _, tC, ?_, ?_, ?_⟩
  · intro p hp hp2
    exact ((mem_filter.mp hp).2.resolve_left hp2).1
  · intro p hp hp2 ep
    have pp := Nat.prime_of_mem_primeFactors hp
    rw [Prime.dvd_finsetProd_iff pp.prime]
    constructor
    · intro h
      obtain ⟨u, hu, hdiv⟩ := ((mem_filter.mp h).2.resolve_left hp2).2
      rcases hu.cases_head with rfl|⟨c, ⟨_, hc, ec, hpc⟩, rest⟩
      · exact ⟨2, tC, hdiv⟩
      · exact ⟨c, mem_filter.mpr ⟨hc, Or.inr ⟨ec, u, rest, hdiv⟩⟩,
          by simpa only [ec, pow_one, Nat.add_comm] using hpc⟩
    · rintro ⟨x, hx, hd⟩
      refine mem_filter.mpr ⟨hp, Or.inr ⟨ep, ?_⟩⟩
      obtain ⟨hxm, h⟩ := mem_filter.mp hx
      rcases h with rfl|⟨ex, u, hu, huD⟩
      · exact ⟨p, .refl, hd⟩
      · have xp := Nat.prime_of_mem_primeFactors hxm
        by_cases hx2 : x = 2
        · subst x
          exact ⟨p, .refl, hd⟩
        have hd' : p ∣ x + 1 := by simpa only [ex, pow_one, Nat.add_comm] using hd
        have hle := Nat.le_of_dvd (by omega : 0 < x + 1) hd'
        have hne : p ≠ x := by
          intro he
          subst x
          exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl _)).mpr hd')
        obtain ⟨i, hi⟩ := pp.odd_of_ne_two hp2
        obtain ⟨j, hj⟩ := xp.odd_of_ne_two hx2
        exact ⟨u, Relation.ReflTransGen.head ⟨by omega, hxm, ex, hd'⟩ hu, huD⟩
  · intro t ht _ et u hu hd
    exact mem_filter.mpr ⟨ht, Or.inr ⟨et, u, hu, hd⟩⟩


private theorem partial_ratio {n : ℕ} (hn : 0 < n)
    (heq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (C : Finset ℕ) (hC : C ⊆ n.primeFactors) :
    ∏ p ∈ C, (1 + p ^ n.factorization p) ≤ 2 * ∏ p ∈ C, p ^ n.factorization p := by
  have hpos : 0 < ∏ p ∈ n.primeFactors \ C, p ^ n.factorization p := by
    apply prod_pos
    intro p hp
    exact pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ (∏ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p)) *
          ∏ p ∈ C, (1 + p ^ n.factorization p) :=
      Nat.mul_le_mul_right _ (prod_le_prod' fun _ _ => Nat.le_add_left _ _)
    _ = 2 * n := (prod_sdiff hC).trans heq
    _ = _ := by
      rw [mul_left_comm _ 2, prod_sdiff hC, ← Nat.prod_primeFactors_pow_factorization hn.ne']

private theorem product_pow_dvd {X k : ℕ} (R : Finset ℕ)
    (hR : ∀ r ∈ R, Nat.Prime r) (hd : ∀ r ∈ R, r ^ k ∣ X) : (∏ r ∈ R, r) ^ k ∣ X := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert r R hr ih =>
    rw [prod_insert hr, mul_pow]
    have hp : Nat.Coprime r (∏ p ∈ R, p) := by
      refine Nat.coprime_prod_right_iff.mpr fun p h => ?_
      exact (Nat.coprime_primes (hR r (mem_insert_self _ _))
        (hR p (mem_insert_of_mem h))).mpr fun e => hr (e.symm ▸ h)
    exact ((hp.pow_left k).pow_right k).mul_dvd_of_dvd_of_dvd
      (hd r (mem_insert_self _ _)) (ih (fun p h => hR p (mem_insert_of_mem h))
        (fun p h => hd p (mem_insert_of_mem h)))

-- Charge the outputs to the powers of two contributed outside C.
-- The simple primes in C cancel even when several paths share a supplier.
private theorem cut_bound {n : ℕ} (hn : 0 < n)
    (heq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (C R : Finset ℕ) (hC : C ⊆ n.primeFactors) (h2 : 2 ∈ C)
    (hs : ∀ p ∈ C, p ≠ 2 → n.factorization p = 1)
    (hR : R ⊆ n.primeFactors) (hd : Disjoint R C)
    (hsupply : ∀ p ∈ C.erase 2, p ∣ ∏ x ∈ C, (1 + x ^ n.factorization x))
    (k : ℕ) (hpow : ∀ r ∈ R, r ^ k ∣ ∏ x ∈ C, (1 + x ^ n.factorization x)) :
    (∏ r ∈ R, r) ^ k ≤ 2 ^ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2) := by
  let V := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  let X := ∏ p ∈ C, (1 + p ^ n.factorization p)
  have hp (p : ℕ) (h : p ∈ C.erase 2) := Nat.prime_of_mem_primeFactors (hC (mem_of_mem_erase h))
  have hr (r : ℕ) (h : r ∈ R) := Nat.prime_of_mem_primeFactors (hR h)
  have hc : Nat.Coprime (∏ r ∈ R, r) (∏ p ∈ C.erase 2, p) := by
    refine Nat.coprime_prod_left_iff.mpr fun r h => Nat.coprime_prod_right_iff.mpr fun p g => ?_
    exact (Nat.coprime_primes (hr r h) (hp p g)).mpr fun e =>
      disjoint_left.mp hd h (e.symm ▸ mem_of_mem_erase g)
  have hodd : Nat.Coprime 2 ((∏ r ∈ R, r) ^ k * ∏ p ∈ C.erase 2, p) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      refine Nat.coprime_prod_right_iff.mpr fun r h => ?_
      exact (Nat.coprime_primes Nat.prime_two (hr r h)).mpr fun e =>
        disjoint_left.mp hd h (e ▸ h2)
    · refine Nat.coprime_prod_right_iff.mpr fun p g => ?_
      exact (Nat.coprime_primes Nat.prime_two (hp p g)).mpr (ne_of_mem_erase g).symm
  have hx : 2 ^ (∑ p ∈ C, V p) ∣ X := by
    have hv : X.factorization 2 = ∑ p ∈ C, V p := by
      unfold X V
      rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply]
    rw [← hv]
    exact Nat.ordProj_dvd X 2
  have hy := (hc.pow_left k).mul_dvd_of_dvd_of_dvd (product_pow_dvd R hr hpow)
    (prod_primes_dvd X (fun p h => (hp p h).prime) hsupply)
  have hz := (hodd.pow_left _).mul_dvd_of_dvd_of_dvd hx hy
  have hxpos : 0 < X := prod_pos fun _ _ => by omega
  have hu := (Nat.le_of_dvd hxpos hz).trans (partial_ratio hn heq C hC)
  have hyC : (∏ p ∈ C, p ^ n.factorization p) =
      2 ^ n.factorization 2 * ∏ p ∈ C.erase 2, p := by
    rw [← mul_prod_erase _ _ h2]
    congr 1
    refine prod_congr rfl fun p h => ?_
    rw [hs p (mem_of_mem_erase h) (ne_of_mem_erase h), pow_one]
  rw [hyC, ← mul_assoc, ← mul_assoc, mul_comm 2 (2 ^ _), ← pow_succ] at hu
  have hsum : n.factorization 2 + 1 = ∑ p ∈ C, V p + ∑ p ∈ n.primeFactors \ C, V p := by
    have h := congrArg (fun a : ℕ => a.factorization 2) heq
    rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.add_comm] at h
    rw [add_comm (∑ p ∈ C, V p), sum_sdiff hC]
    exact h.symm
  rw [hsum, pow_add] at hu
  have pos : 0 < ∏ p ∈ C.erase 2, p :=
    prod_pos fun p h => (Nat.prime_of_mem_primeFactors (hC (mem_of_mem_erase h))).pos
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hu pos) (by positivity)

private theorem odd_output {r a x : ℕ} (hr : r.Prime) (h3 : 3 < r)
    (he : x = 2 ^ a * r) : x / 2 ^ (x.factorization 2) = r := by
  rw [he]
  have hnr : ¬2 ∣ r := fun d => (by omega : 2 ≠ r) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp d)
  rw [Nat.factorization_mul (by positivity) hr.ne_zero, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnr, add_zero]
  exact Nat.mul_div_cancel_left _ (by positivity)

private theorem output_dvd {n r p : ℕ} (hp : n.factorization p = 1)
    (h : (p+1) / 2 ^ (p+1).factorization 2 = r) :
    r ∣ 1 + p ^ n.factorization p := by
  rw [hp, pow_one, Nat.add_comm, ← h]
  exact Nat.div_dvd_of_dvd (Nat.ordProj_dvd _ _)

private theorem two_outputs {n r : ℕ} {C : Finset ℕ}
    (hs : ∀ p ∈ C, p ≠ 2 → n.factorization p = 1)
    (h : ∃ x ∈ C.erase 2, ∃ y ∈ C.erase 2, x ≠ y ∧
      (x+1) / 2 ^ (x+1).factorization 2 = r ∧ (y+1) / 2 ^ (y+1).factorization 2 = r) :
    r ^ 2 ∣ ∏ p ∈ C, (1 + p ^ n.factorization p) := by
  obtain ⟨x, hx, y, hy, hne, ex, ey⟩ := h
  obtain ⟨hx2, hxC⟩ := mem_erase.mp hx
  obtain ⟨hy2, hyC⟩ := mem_erase.mp hy
  rw [sq, ← mul_prod_erase _ _ hxC]
  exact mul_dvd_mul (output_dvd (hs x hxC hx2) ex)
    ((output_dvd (hs y hyC hy2) ey).trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hne.symm, hyC⟩)))

private theorem large_tail {T : Finset ℕ} {m : ℕ} (hT : 2 ^ m + m ≤ T.card) :
    ∃ R : Finset ℕ, R ⊆ T ∧ R.card = m ∧ ∀ r ∈ R, 2 ^ m ≤ r := by
  have h : (T.filter fun r => r < 2 ^ m).card ≤ 2 ^ m := by
    simpa only [card_range] using card_le_card (show (T.filter fun r => r < 2 ^ m) ⊆
      range (2 ^ m) from fun r hr => mem_range.mpr (mem_filter.mp hr).2)
  have he := card_filter_add_card_filter_not (s := T) (fun r => r < 2 ^ m)
  obtain ⟨R, hR, hcard⟩ := exists_subset_card_eq
    (show m ≤ (T.filter fun r => ¬r < 2 ^ m).card by omega)
  exact ⟨R, hR.trans (filter_subset _ _), hcard, fun r hr => le_of_not_gt (mem_filter.mp (hR hr)).2⟩

private theorem large_load {R : Finset ℕ} {m W k : ℕ}
    (hm : R.card = m) (hr : ∀ r ∈ R, 2 ^ m ≤ r)
    (h : (∏ r ∈ R, r) ^ k ≤ 2 ^ W) : m * m * k ≤ W := by
  have hl : (∏ _r ∈ R, (2 : ℕ) ^ m) ≤ ∏ r ∈ R, r := prod_le_prod' hr
  rw [prod_const, hm, ← pow_mul] at hl
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hl k).trans h

private theorem classify {n : ℕ} (hn : 0 < n)
    (heq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h2 : 2 ∈ n.primeFactors) :
    ∃ C : Finset ℕ, C ⊆ n.primeFactors ∧ 2 ∈ C ∧
      (∀ p ∈ C, p ≠ 2 → n.factorization p = 1) ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
        (p ∈ C ↔ p ∣ ∏ x ∈ C, (1 + x ^ n.factorization x))) ∧
      ∀ r ∈ n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
          ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
          (u ∣ 1 + 2 ^ n.factorization 2 ∧ ¬8 ∣ u + 1)),
        (r ∈ n.primeFactors ∧ 3 < r ∧ 2 ≤ n.factorization r ∧ r ∉ C) ∧
        ((∃ x ∈ C.erase 2, ∃ y ∈ C.erase 2, x ≠ y ∧
      (x+1) / 2 ^ (x+1).factorization 2 = r ∧ (y+1) / 2 ^ (y+1).factorization 2 = r) ∨
          (∃ t ∈ C.erase 2, (t+1) / 2 ^ (t+1).factorization 2 = r ∧
      (∀ x ∈ C.erase 2, (x+1) / 2 ^ (x+1).factorization 2 = r → x = t) ∧
      ∃ s ∈ n.primeFactors \ C, n.factorization s = 1 ∧ s < t ∧
      (s+1) / 2 ^ (s+1).factorization 2 = r)) := by
  obtain ⟨C, hC, h2C, hs, hc, ht⟩ := closed_block h2
  refine ⟨C, hC, h2C, hs, hc, ?_⟩
  intro r hr
  obtain ⟨hrn, h3, s, hsn, t, htn, hst, es, et, h8, a, k, ea, ek, u, _, path, du, _⟩ :=
    mem_filter.mp hr
  have rp := Nat.prime_of_mem_primeFactors hrn
  have os := odd_output rp h3 ea
  have ot := odd_output (x := t+1) rp h3 (a := 2 * (k+1) + a) (by
    rw [ek, ea, pow_add 2 (2*(k+1)) a, pow_mul 2 2 (k+1)]
    ring)
  have hs2 : s ≠ 2 := by
    have hl : r ≤ s+1 := Nat.le_of_dvd (by omega) (ea ▸ dvd_mul_left _ _)
    omega
  have ht2 : t ≠ 2 := by omega
  have htC : t ∈ C.erase 2 := mem_erase.mpr ⟨ht2, ht t htn ht2 et u path du⟩
  have hr2 : 2 ≤ n.factorization r := by
    apply (rp.pow_dvd_iff_le_factorization hn.ne').mp
    have hp := (Nat.coprime_primes rp Nat.prime_two).mpr (by omega)
    apply (hp.pow_left 2).dvd_of_dvd_mul_left
    rw [← heq, sq, ← mul_prod_erase _ _ hsn]
    exact mul_dvd_mul (output_dvd es os)
      ((output_dvd et ot).trans (dvd_prod_of_mem _ (mem_erase.mpr ⟨hst.ne', htn⟩)))
  have hrC : r ∉ C := fun h => by
    have := hs r h (by omega)
    omega
  refine ⟨⟨hrn, h3, hr2, hrC⟩, ?_⟩
  by_cases hu : ∀ x ∈ C.erase 2, (x+1) / 2 ^ (x+1).factorization 2 = r → x = t
  · have hsc : s ∉ C := fun h => hst.ne (hu s (mem_erase.mpr ⟨hs2, h⟩) os)
    exact Or.inr ⟨t, htC, ot, hu, s, mem_sdiff.mpr ⟨hsn, hsc⟩, es, hst, os⟩
  · push Not at hu
    obtain ⟨x, hx, ox, ne⟩ := hu
    exact Or.inl ⟨x, hx, t, htC, ne, ox, ot⟩

-- A large set of targets forces one of two configurations of large primes.
private theorem large_config {n : ℕ} (hn : 0 < n)
    (heq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h2 : 2 ∈ n.primeFactors) (a b : ℕ)
    (hlarge : 2 ^ a + a + (2 ^ b + b) ≤ (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
          ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
          (u ∣ 1 + 2 ^ n.factorization 2 ∧ ¬8 ∣ u + 1))).card) :
    ∃ C : Finset ℕ, C ⊆ n.primeFactors ∧ 2 ∈ C ∧
      (∀ p ∈ C, p ≠ 2 → n.factorization p = 1) ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
        (p ∈ C ↔ p ∣ ∏ x ∈ C, (1 + x ^ n.factorization x))) ∧
      ((∃ R : Finset ℕ, R.card = a ∧
      (∀ r ∈ R, 2 ^ a ≤ r ∧ (r ∈ n.primeFactors ∧ 3 < r ∧ 2 ≤ n.factorization r ∧ r ∉ C) ∧
        (∃ x ∈ C.erase 2, ∃ y ∈ C.erase 2, x ≠ y ∧
          (x+1) / 2 ^ (x+1).factorization 2 = r ∧ (y+1) / 2 ^ (y+1).factorization 2 = r)) ∧
      a * a * 2 ≤ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2) ∧
      (∏ r ∈ R, r) ^ 2 ≤ 2 ^ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2)) ∨
       (∃ R : Finset ℕ, R.card = b ∧
      (∀ r ∈ R, 2 ^ b ≤ r ∧ (r ∈ n.primeFactors ∧ 3 < r ∧ 2 ≤ n.factorization r ∧ r ∉ C) ∧
        (∃ t ∈ C.erase 2, (t+1) / 2 ^ (t+1).factorization 2 = r ∧
          (∀ x ∈ C.erase 2, (x+1) / 2 ^ (x+1).factorization 2 = r → x = t) ∧
          ∃ s ∈ n.primeFactors \ C, n.factorization s = 1 ∧ s < t ∧
          (s+1) / 2 ^ (s+1).factorization 2 = r)) ∧
      b * b ≤ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2) ∧
      (∏ r ∈ R, r) ≤ 2 ^ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2))) := by
  obtain ⟨C, hC, h2C, hs, hc, hT⟩ := classify hn heq h2
  refine ⟨C, hC, h2C, hs, hc, ?_⟩
  have supply : ∀ p ∈ C.erase 2, p ∣ ∏ x ∈ C, (1 + x ^ n.factorization x) := by
    intro p hp
    obtain ⟨ne, hp⟩ := mem_erase.mp hp
    exact (hc p (hC hp) ne (hs p hp ne)).mp hp
  let T := n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
          ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
          (u ∣ 1 + 2 ^ n.factorization 2 ∧ ¬8 ∣ u + 1))
  let same := fun r : ℕ => ∃ x ∈ C.erase 2, ∃ y ∈ C.erase 2, x ≠ y ∧
      (x+1) / 2 ^ (x+1).factorization 2 = r ∧ (y+1) / 2 ^ (y+1).factorization 2 = r
  change 2 ^ a + a + (2 ^ b + b) ≤ T.card at hlarge
  by_cases hh : 2 ^ a + a ≤ (T.filter same).card
  · obtain ⟨R, hR, hcard, hr⟩ := large_tail hh
    have h (r : ℕ) (g : r ∈ R) := (hT r (mem_filter.mp (hR g)).1).1
    have hd (r : ℕ) (g : r ∈ R) : same r := (mem_filter.mp (hR g)).2
    have bound := cut_bound hn heq C R hC h2C hs
      (fun r g => (h r g).1) (disjoint_left.mpr fun {r} g => (h r g).2.2.2) supply
      2 (fun r g => two_outputs hs (hd r g))
    exact Or.inl ⟨R, hcard, fun r g => ⟨hr r g, h r g, hd r g⟩,
      large_load hcard hr bound, bound⟩
  · have splitCard := card_filter_add_card_filter_not (s := T) same
    obtain ⟨R, hR, hcard, hr⟩ := large_tail
      (show 2 ^ b + b ≤ (T.filter fun r => ¬same r).card by omega)
    have h (r : ℕ) (g : r ∈ R) := (hT r (mem_filter.mp (hR g)).1).1
    have hd (r : ℕ) (g : r ∈ R) :=
      (hT r (mem_filter.mp (hR g)).1).2.resolve_left (mem_filter.mp (hR g)).2
    have bound := cut_bound hn heq C R hC h2C hs
      (fun r g => (h r g).1) (disjoint_left.mpr fun {r} g => (h r g).2.2.2) supply
      1 (by
        intro r g
        obtain ⟨t, ht, ot, _⟩ := hd r g
        obtain ⟨ht2, htC⟩ := mem_erase.mp ht
        rw [pow_one]
        exact (output_dvd (hs t htC ht2) ot).trans (dvd_prod_of_mem _ htC))
    have load := large_load hcard hr bound
    rw [mul_one] at load
    rw [pow_one] at bound
    exact Or.inr ⟨R, hcard, fun r g => ⟨hr r g, h r g, hd r g⟩, load, bound⟩

/-- Exclude one scale of repeated odd parts inside the block containing 2. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ m : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ^ 2 ∣ n → q.Prime → q ≠ 2 → q ^ 2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32,
      33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2 * q + 1 < n.factorization 2 + 1 →
    ∀ C : Finset ℕ, (C ⊆ n.primeFactors ∧ 2 ∈ C ∧
      (∀ p ∈ C, p ≠ 2 → n.factorization p = 1) ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
        (p ∈ C ↔ p ∣ ∏ x ∈ C, (1 + x ^ n.factorization x)))) →
    ¬ (∃ R : Finset ℕ, R.card = m ∧
      (∀ r ∈ R, 2 ^ m ≤ r ∧ (r ∈ n.primeFactors ∧ 3 < r ∧ 2 ≤ n.factorization r ∧ r ∉ C) ∧
        (∃ x ∈ C.erase 2, ∃ y ∈ C.erase 2, x ≠ y ∧
          (x+1) / 2 ^ (x+1).factorization 2 = r ∧ (y+1) / 2 ^ (y+1).factorization 2 = r)) ∧
      m * m * 2 ≤ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2) ∧
      (∏ r ∈ R, r) ^ 2 ≤ 2 ^ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2))

/-- Exclude one scale of unique odd parts matched to smaller suppliers outside the block. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ m : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    3 ^ 2 ∣ n → q.Prime → q ≠ 2 → q ^ 2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32,
      33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2 * q + 1 < n.factorization 2 + 1 →
    ∀ C : Finset ℕ, (C ⊆ n.primeFactors ∧ 2 ∈ C ∧
      (∀ p ∈ C, p ≠ 2 → n.factorization p = 1) ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 →
        (p ∈ C ↔ p ∣ ∏ x ∈ C, (1 + x ^ n.factorization x)))) →
    ¬ (∃ R : Finset ℕ, R.card = m ∧
      (∀ r ∈ R, 2 ^ m ≤ r ∧ (r ∈ n.primeFactors ∧ 3 < r ∧ 2 ≤ n.factorization r ∧ r ∉ C) ∧
        (∃ t ∈ C.erase 2, (t+1) / 2 ^ (t+1).factorization 2 = r ∧
          (∀ x ∈ C.erase 2, (x+1) / 2 ^ (x+1).factorization 2 = r → x = t) ∧
          ∃ s ∈ n.primeFactors \ C, n.factorization s = 1 ∧ s < t ∧
          (s+1) / 2 ^ (s+1).factorization 2 = r)) ∧
      m * m ≤ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2) ∧
      (∏ r ∈ R, r) ≤ 2 ^ (∑ p ∈ n.primeFactors \ C, (1 + p ^ n.factorization p).factorization 2))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3.H3 := by
  intro h1 h2 q
  obtain ⟨a, ha⟩ := h1 q
  obtain ⟨b, hb⟩ := h2 q
  refine ⟨2 ^ a + a + (2 ^ b + b), ?_⟩
  intro n hn S hS h3 hq hne hres hgap
  have hd := ((hS 3).mp h3).2.2
  obtain ⟨pq, hq2, hqd⟩ := (hS q).mp hq
  have h2n : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩
  apply le_of_not_gt
  intro hmany
  obtain ⟨C, hC, h2C, hs, hc, classes⟩ := large_config hn.2
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn) h2n a b hmany.le
  exact classes.elim (ha n hn hd pq hq2 hqd hne hres hgap C ⟨hC, h2C, hs, hc⟩)
    (hb n hn hd pq hq2 hqd hne hres hgap C ⟨hC, h2C, hs, hc⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3_H3_R2
