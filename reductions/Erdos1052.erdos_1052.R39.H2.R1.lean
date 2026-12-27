import OMAReductions.R_Erdos1052_erdos_1052_R39

namespace OMA.R_Erdos1052_erdos_1052_R39_H2_R1

open Finset

/-- The largest odd prime in a squarefree block cannot divide its shifted product. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ), p.Prime → 2 < p →
    (∀ q ∈ S, q.Prime ∧ 2 < q ∧ q ≤ p) → ¬ p ∣ ∏ q ∈ S, (1 + q)

lemma shifted : H1 := by
  intro S p hp hp2 h hd
  obtain ⟨q, hq, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
  obtain ⟨hqpr, hq2, hle⟩ := h q hq
  obtain ⟨k, hk⟩ := hdiv
  have hk1 : k = 1 := by
    by_cases h0 : k = 0
    · subst k; simp at hk
    by_contra hne
    have := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
    omega
  rw [hk1, mul_one] at hk
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨b, hb⟩ := hqpr.odd_of_ne_two (by omega)
  omega

/-- Search only powerful seeds. Certify termination by membership in every
predicate containing the terminal states and closed under the reverse step.
At each forward step replace the largest prime factor outside D by its successor.
The parameter L enforces strict descent of the selected primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (B : Finset ℕ) (e : ℕ → ℕ), 2 ∈ B → 4 ≤ e 2 →
    (∀ p ∈ B, p.Prime ∧ 2 ≤ e p) →
    (let D := 2 * ∏ p ∈ B, p ^ e p
     ∃ L : ℕ, ∀ P : ℕ → ℕ → Prop, (∀ l : ℕ, P l D) →
       (∀ l p c : ℕ, p.Prime → 2 < p → p < l → ¬ p ∣ D →
         (∀ r : ℕ, r.Prime → ¬ r ∣ D → r ∣ p * c → r ≤ p) →
         P p ((1 + p) * c) → P l (p * c)) →
       P L (∏ p ∈ B, (1 + p ^ e p))) →
    e 2 ≤ A

lemma descend (h : H1) (D : ℕ) (S : Finset ℕ) (C L : ℕ)
    (hs : ∀ q ∈ S, q.Prime ∧ 2 < q ∧ q < L ∧ ¬ q ∣ D)
    (he : C * ∏ q ∈ S, (1 + q) = D * ∏ q ∈ S, q) 
    (P : ℕ → ℕ → Prop) (doneP : ∀ l : ℕ, P l D)
    (step : ∀ l p c : ℕ, p.Prime → 2 < p → p < l → ¬ p ∣ D →
      (∀ r : ℕ, r.Prime → ¬ r ∣ D → r ∣ p * c → r ≤ p) →
      P p ((1 + p) * c) → P l (p * c)) : P L C := by
  induction S using Finset.strongInductionOn generalizing C L with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let p := S.max' hn
      have hm : p ∈ S := S.max'_mem hn
      have hmax : ∀ q ∈ S, q ≤ p := fun q hq => S.le_max' q hq
      obtain ⟨hp, ho, hl, hd⟩ := hs p hm
      have hdvd : p ∣ C * ∏ q ∈ S, (1 + q) := by
        rw [he]
        exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun q => q) hm) _
      obtain ⟨c, rfl⟩ := (hp.dvd_mul.mp hdvd).resolve_right
        (h S p hp ho fun q hq => ⟨(hs q hq).1, (hs q hq).2.1, hmax q hq⟩)
      refine step L p c hp ho hl hd ?_ ?_
      · intro r hr hrD hrC
        have ht := dvd_mul_of_dvd_left hrC (∏ q ∈ S, (1 + q))
        rw [he] at ht
        obtain ⟨q, hq, hdq⟩ := (hr.prime.dvd_finsetProd_iff _).mp
          ((hr.dvd_mul.mp ht).resolve_left hrD)
        exact (Nat.le_of_dvd (hs q hq).1.pos hdq).trans (hmax q hq)
      · apply ih (S.erase p) (erase_ssubset hm)
        · intro q hq
          obtain ⟨hne, hmem⟩ := mem_erase.mp hq
          exact ⟨(hs q hmem).1, (hs q hmem).2.1, lt_of_le_of_ne (hmax q hmem) hne,
            (hs q hmem).2.2.2⟩
        · rw [← mul_prod_erase S (fun q => 1 + q) hm,
              ← mul_prod_erase S (fun q => q) hm] at he
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          convert he using 1 <;> ring
    · rw [not_nonempty_iff_eq_empty.mp hn] at he
      simp at he
      subst C
      exact doneP L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R39.H2 := by
  rintro h ⟨A, ha⟩
  refine ⟨A, ?_⟩
  intro n hn hv he _
  let e : ℕ → ℕ := n.factorization
  let B := n.primeFactors.filter (fun p => e p ≠ 1)
  let S := n.primeFactors.filter (fun p => ¬ e p ≠ 1)
  have h2 : e 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hb : 2 ∈ B := by
    have hd : 2 ∣ n := by
      by_contra hnd
      have : e 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn.2.ne'⟩, by omega⟩
  have hB : ∀ p ∈ B, p.Prime ∧ 2 ≤ e p := by
    intro p hp
    obtain ⟨hm, hne⟩ := mem_filter.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hm
    have : 0 < e p := hpr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
    exact ⟨hpr, by omega⟩
  rw [← h2]
  apply ha B e hb (by omega) hB
  refine ⟨n + 1, descend h _ S _ _ ?_ ?_⟩
  · intro q hq
    obtain ⟨hm, hne⟩ := mem_filter.mp hq
    have hpr := Nat.prime_of_mem_primeFactors hm
    have hqt : 2 < q := lt_of_le_of_ne hpr.two_le (by rintro rfl; omega)
    refine ⟨hpr, hqt, Nat.lt_succ_of_le (Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hm)), ?_⟩
    intro hd
    obtain hd | hd := hpr.dvd_mul.mp hd
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    obtain ⟨p, hp, hqp⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hd
    have hEq := (Nat.prime_dvd_prime_iff_eq hpr (hB p hp).1).mp (hpr.dvd_of_dvd_pow hqp)
    subst p
    exact hne (mem_filter.mp hp).2
  · have hs : ∀ q ∈ S, e q = 1 := fun q hq => not_not.mp (mem_filter.mp hq).2
    have split (f : ℕ → ℕ) : (∏ p ∈ B, f p) * ∏ p ∈ S, f p = ∏ p ∈ n.primeFactors, f p :=
      prod_filter_mul_prod_filter_not _ _ _
    have hn' : (∏ p ∈ B, p ^ e p) * ∏ q ∈ S, q = n := by
      refine Eq.trans ?_ (OMA.R_Erdos1052_erdos_1052_R39.prod_primeFactors_pow_self hn.2.ne')
      exact (congrArg (fun x => (∏ p ∈ B, p ^ e p) * x)
        (prod_congr (s₁ := S) (s₂ := S) rfl (fun q hq => (show q = q ^ e q by rw [hs q hq, pow_one])))).trans
        (split (fun p => p ^ e p))
    rw [mul_assoc, hn', ← he]
    refine Eq.trans ?_ (split (fun p => 1 + p ^ e p))
    congr 1
    exact prod_congr rfl fun q hq => by rw [hs q hq, pow_one]

end OMA.R_Erdos1052_erdos_1052_R39_H2_R1
