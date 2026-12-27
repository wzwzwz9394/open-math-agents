import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1.R2
-- Credit: @aasper03

/-!
Sharp reduction of `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1`
to **only** the midpoint signed balance `10 * |S j (j/2)| ≤ A j (j/2)` at `i = j / 2`,
dropping the unnecessary `∀ i, 0 < i → i < j` uniformity required by `...H1.R1`.

Both `0 < A j (j/2)` and `(pairs j).card ≤ 3 * A j (j/2)` are proved unconditionally
from `dyadic_primes_lower` (via Erdős's elementary `centralBinom` bound) and Cauchy–Schwarz.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2

open Finset
open scoped BigOperators

private lemma bool_partition (s : Finset ℕ) (i : ℕ) :
    (s.filter fun p => p.testBit i = false).card +
      (s.filter fun p => p.testBit i = true).card = s.card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := s)
    (fun p => p.testBit i = false)
  have hnot : (s.filter fun p => ¬ p.testBit i = false) =
      (s.filter fun p => p.testBit i = true) := by
    ext p; cases hp : p.testBit i <;> simp [hp]
  rw [hnot] at h
  exact h

private lemma offDiag_abs_eq (s : Finset ℕ) (i : ℕ) :
    (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then (-1 : ℤ) else 1) else 0|) =
      ((s.filter (fun p => p.testBit i = false)).card : ℤ) *
        (((s.filter (fun p => p.testBit i = false)).card : ℤ) - 1) +
      ((s.filter (fun p => p.testBit i = true)).card : ℤ) *
        (((s.filter (fun p => p.testBit i = true)).card : ℤ) - 1) := by
  classical
  set F := s.filter (fun p => p.testBit i = false)
  set T := s.filter (fun p => p.testBit i = true)
  have h1 : (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then
        (if z.1.testBit i then (-1 : ℤ) else 1) else 0|) =
      ∑ z ∈ s.offDiag, if z.1.testBit i = z.2.testBit i then (1 : ℤ) else 0 := by
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z.1.testBit i = z.2.testBit i
    · cases h₁ : z.1.testBit i <;> cases h₂ : z.2.testBit i <;> simp
    · simp [h]
  rw [h1]
  have inner (a : ℕ) :
      (∑ b ∈ s, if a.testBit i = b.testBit i then (1 : ℤ) else 0) =
        if a.testBit i then (T.card : ℤ) else (F.card : ℤ) := by
    rw [← Finset.sum_filter]
    have hf : s.filter (fun b => a.testBit i = b.testBit i) =
        if a.testBit i then T else F := by
      ext b; cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [hb, F, T]
    rw [hf]
    cases a.testBit i <;> simp
  have hprod : (∑ z ∈ s ×ˢ s, if z.1.testBit i = z.2.testBit i then (1 : ℤ) else 0) =
      (F.card : ℤ) * (F.card : ℤ) + (T.card : ℤ) * (T.card : ℤ) := by
    rw [Finset.sum_product]
    have hsum : (∑ a ∈ s, ∑ b ∈ s, if a.testBit i = b.testBit i then (1 : ℤ) else 0) =
        ∑ a ∈ s, (if a.testBit i then (T.card : ℤ) else (F.card : ℤ)) :=
      Finset.sum_congr rfl (fun a _ => inner a)
    rw [hsum]
    have hsplit := Finset.sum_filter_add_sum_filter_not s
      (fun a => a.testBit i = false)
      (fun a => if a.testBit i then (T.card : ℤ) else (F.card : ℤ))
    have hnot : (s.filter fun a => ¬ a.testBit i = false) = T := by
      ext a; cases ha : a.testBit i <;> simp [ha, T]
    rw [hnot] at hsplit
    rw [← hsplit]
    have hFsum : (∑ a ∈ F, if a.testBit i then (T.card : ℤ) else (F.card : ℤ)) =
        (F.card : ℤ) * (F.card : ℤ) := by
      trans (∑ _a ∈ F, (F.card : ℤ))
      · apply Finset.sum_congr rfl; intro a ha; simp [(Finset.mem_filter.mp ha).2]
      · simp
    have hTsum : (∑ a ∈ T, if a.testBit i then (T.card : ℤ) else (F.card : ℤ)) =
        (T.card : ℤ) * (T.card : ℤ) := by
      trans (∑ _a ∈ T, (T.card : ℤ))
      · apply Finset.sum_congr rfl; intro a ha; simp [(Finset.mem_filter.mp ha).2]
      · simp
    rw [hFsum, hTsum]
  have hdiag : (∑ z ∈ s ×ˢ s, if z.1.testBit i = z.2.testBit i then (1 : ℤ) else 0) =
      (∑ z ∈ s.offDiag, if z.1.testBit i = z.2.testBit i then (1 : ℤ) else 0) + (s.card : ℤ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (s ×ˢ s)
      (fun z : ℕ × ℕ => z.1 ≠ z.2)
      (fun z => if z.1.testBit i = z.2.testBit i then (1 : ℤ) else 0)
    have hoff : (s ×ˢ s).filter (fun z : ℕ × ℕ => z.1 ≠ z.2) = s.offDiag := by
      ext z; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]; tauto
    have hdg : (∑ z ∈ (s ×ˢ s).filter (fun z : ℕ × ℕ => ¬ z.1 ≠ z.2),
        if z.1.testBit i = z.2.testBit i then (1 : ℤ) else 0) = (s.card : ℤ) := by
      have hset : (s ×ˢ s).filter (fun z : ℕ × ℕ => ¬ z.1 ≠ z.2) = s.image (fun a => (a, a)) := by
        ext z; rcases z with ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, not_not,
          Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨ha, _⟩, hab⟩ => ⟨a, ha, rfl, hab⟩, fun ⟨c, hc, hca, hcb⟩ => by subst hca; subst hcb; exact ⟨⟨hc, hc⟩, rfl⟩⟩
      rw [hset, Finset.sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).1)]
      simp
    rw [hoff, hdg] at hsplit
    exact hsplit.symm
  have hcard : (s.card : ℤ) = (F.card : ℤ) + (T.card : ℤ) := by
    exact_mod_cast (bool_partition s i).symm
  linarith

/-- For a prime `p` with `2 * m / 3 < p ≤ m` and `m ≥ 4`, `p` does not divide `m.centralBinom`. -/
private lemma factorization_centralBinom_eq_zero_of_large {m p : ℕ} (hm : 4 ≤ m) (hp : p.Prime)
    (hlo : 2 * m < 3 * p) (hhi : p ≤ m) :
    (m.centralBinom).factorization p = 0 := by
  have hm_pos : 0 < m := by omega
  have hfact : m.centralBinom = (2 * m).choose m := rfl
  have hchoose : (2 * m).choose m * (m.factorial * m.factorial) = (2 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [Nat.mul_sub_left_distrib, show 2 * m - m = m by omega, mul_assoc] using this
  have hne_c : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hne_f : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hf_eq : ((2 * m).choose m).factorization p + 2 * (m.factorial).factorization p =
      ((2 * m).factorial).factorization p := by
    have h1 := Nat.factorization_mul hne_c (mul_ne_zero hne_f hne_f)
    have h2 := Nat.factorization_mul hne_f hne_f
    have h3 := congrArg (fun f : ℕ →₀ ℕ => f p) (h1.symm.trans (by rw [hchoose]))
    simp only [Finsupp.add_apply, h2] at h3
    omega
  have hp_gt : 2 * m < p * p := by
    have hp3 : 3 ≤ p := by omega
    nlinarith
  have hlog_m : Nat.log p m < 2 := by
    apply Nat.log_lt_of_lt_pow hm_pos.ne'
    simpa [sq] using lt_of_le_of_lt (by omega : m ≤ 2 * m) hp_gt
  have hlog_2m : Nat.log p (2 * m) < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    simpa [sq] using hp_gt
  have hvm : (m.factorial).factorization p = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, padicValNat_factorial (b := 2) hlog_m,
      show Finset.Ico 1 2 = {1} by decide]
    simp only [Finset.sum_singleton, pow_one]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  have hv2m : ((2 * m).factorial).factorization p = 2 := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, padicValNat_factorial (b := 2) hlog_2m,
      show Finset.Ico 1 2 = {1} by decide]
    simp only [Finset.sum_singleton, pow_one]
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hfact]
  omega

/-- Elementary Erdős lower bound on primes in `[m, 2m)`. -/
private lemma centralBinom_le_dyadic_bound {m : ℕ} (hm : 9 ≤ m) :
    4 ^ m < m * ((2 * m) ^ (Nat.sqrt (2 * m) + 1) * 4 ^ (2 * m / 3) *
      (2 * m) ^ ((2 * m).primesBelow \ m.primesBelow).card) := by
  have h4 := Nat.four_pow_lt_mul_centralBinom m (by omega)
  have hcb_pos : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hprod_eq : m.centralBinom =
      ∏ p ∈ (2 * m).primesBelow, p ^ (m.centralBinom.factorization p) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hcb_pos]
    rw [Finsupp.prod]
    apply Finset.prod_subset
    · intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      have hdvd : p ∣ m.centralBinom := Nat.dvd_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
      have hcdvd : m.centralBinom ∣ (2 * m).factorial :=
        ⟨m.factorial * m.factorial, by
          have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
          simpa [Nat.centralBinom, Nat.mul_sub_left_distrib, show 2 * m - m = m by omega, mul_assoc] using this.symm⟩
      have hle : p ≤ 2 * m := (hpr.dvd_factorial).mp (hdvd.trans hcdvd)
      have hlt : p < 2 * m := by
        rcases lt_or_eq_of_le hle with h | heq
        · exact h
        · exfalso
          have h2 : 2 ∣ p := by rw [heq]; exact dvd_mul_right 2 m
          rcases (Nat.dvd_prime hpr).mp h2 with h2' | h2' <;> omega
      exact Nat.mem_primesBelow.mpr ⟨hlt, hpr⟩
    · intro p _ hnot
      have : m.centralBinom.factorization p = 0 := by
        rwa [Finsupp.notMem_support_iff] at hnot
      simp [this]
  let S := (2 * m).primesBelow
  let P1 := S.filter (fun p => p ≤ Nat.sqrt (2 * m))
  let P2 := S.filter (fun p => Nat.sqrt (2 * m) < p ∧ p ≤ 2 * m / 3)
  let P3 := S.filter (fun p => 2 * m / 3 < p ∧ p < m)
  let P4 := S.filter (fun p => m ≤ p)
  have h1 : ∏ p ∈ P1, p ^ (m.centralBinom.factorization p) ≤ (2 * m) ^ (Nat.sqrt (2 * m) + 1) := by
    calc ∏ p ∈ P1, p ^ (m.centralBinom.factorization p)
        ≤ ∏ _p ∈ P1, (2 * m) := Finset.prod_le_prod' (fun p _ =>
            Nat.pow_factorization_choose_le (by omega : 0 < 2 * m))
      _ = (2 * m) ^ P1.card := Finset.prod_const _
      _ ≤ (2 * m) ^ (Nat.sqrt (2 * m) + 1) := by
        apply Nat.pow_le_pow_right (by omega)
        have hsub : P1 ⊆ Finset.range (Nat.sqrt (2 * m) + 1) := by
          intro p hp; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hp).2; omega)
        simpa using Finset.card_le_card hsub
  have h2 : ∏ p ∈ P2, p ^ (m.centralBinom.factorization p) ≤ 4 ^ (2 * m / 3) := by
    calc ∏ p ∈ P2, p ^ (m.centralBinom.factorization p)
        ≤ ∏ p ∈ P2, p := by
          apply Finset.prod_le_prod'
          intro p hp
          have hpr : p.Prime := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
          have hgt : Nat.sqrt (2 * m) < p := (Finset.mem_filter.mp hp).2.1
          have hsq : 2 * m < p * p := by
            have := Nat.lt_succ_sqrt (2 * m)
            have : Nat.sqrt (2 * m) + 1 ≤ p := hgt
            nlinarith
          have hv : m.centralBinom.factorization p ≤ 1 := by
            by_contra hcon
            push Not at hcon
            have hle1 : p ^ (m.centralBinom.factorization p) ≤ 2 * m :=
              Nat.pow_factorization_choose_le (p := p) (n := 2 * m) (k := m) (by omega)
            have hle2 : p * p ≤ p ^ (m.centralBinom.factorization p) := by
              rw [← sq]; exact Nat.pow_le_pow_right hpr.pos hcon
            omega
          calc p ^ (m.centralBinom.factorization p) ≤ p ^ 1 := Nat.pow_le_pow_right hpr.pos hv
            _ = p := pow_one p
      _ ≤ primorial (2 * m / 3) := by
          unfold primorial
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            have hpr := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
            have hle := (Finset.mem_filter.mp hp).2.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
          · intro p hp _
            exact (Finset.mem_filter.mp hp).2.pos
      _ ≤ 4 ^ (2 * m / 3) := primorial_le_four_pow _
  have h3 : ∏ p ∈ P3, p ^ (m.centralBinom.factorization p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1
    have hgt := (Finset.mem_filter.mp hp).2.1
    have hlt := (Finset.mem_filter.mp hp).2.2
    rw [factorization_centralBinom_eq_zero_of_large (by omega) hpr (by omega) (le_of_lt hlt), pow_zero]
  have h4p : ∏ p ∈ P4, p ^ (m.centralBinom.factorization p) ≤
      (2 * m) ^ ((2 * m).primesBelow \ m.primesBelow).card := by
    calc ∏ p ∈ P4, p ^ (m.centralBinom.factorization p)
        ≤ ∏ _p ∈ P4, (2 * m) := Finset.prod_le_prod' (fun p _ =>
            Nat.pow_factorization_choose_le (by omega : 0 < 2 * m))
      _ = (2 * m) ^ P4.card := Finset.prod_const _
      _ ≤ (2 * m) ^ ((2 * m).primesBelow \ m.primesBelow).card := by
        apply Nat.pow_le_pow_right (by omega)
        apply Finset.card_le_card
        intro p hp
        have hmem := (Finset.mem_filter.mp hp).1
        have hge := (Finset.mem_filter.mp hp).2
        refine Finset.mem_sdiff.mpr ⟨hmem, fun hm' => ?_⟩
        exact absurd (Nat.lt_of_mem_primesBelow hm') (by omega)
  have hbound : m.centralBinom ≤
      (2 * m) ^ (Nat.sqrt (2 * m) + 1) * 4 ^ (2 * m / 3) *
      (2 * m) ^ ((2 * m).primesBelow \ m.primesBelow).card := by
    have hsplit : m.centralBinom ≤
        (∏ p ∈ P1, p ^ (m.centralBinom.factorization p)) *
        (∏ p ∈ P2, p ^ (m.centralBinom.factorization p)) *
        (∏ p ∈ P3, p ^ (m.centralBinom.factorization p)) *
        (∏ p ∈ P4, p ^ (m.centralBinom.factorization p)) := by
      have hsub : S ⊆ ((P1 ∪ P2) ∪ P3) ∪ P4 := by
        intro p hp
        by_cases h1' : p ≤ Nat.sqrt (2 * m)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1'⟩)))
        · by_cases h2' : p ≤ 2 * m / 3
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega, h2'⟩)))
          · by_cases h3' : p < m
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega, h3'⟩))
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, by omega⟩)
      have hd12 : Disjoint P1 P2 := Finset.disjoint_filter.mpr (fun p _ a b => by omega)
      have hd123 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_left.mpr fun p hp hp3 => by
        have hgt := (Finset.mem_filter.mp hp3).2.1
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · have hle := (Finset.mem_filter.mp hp1).2
          have hsq : Nat.sqrt (2 * m) ≤ 2 * m / 3 := by
            have := Nat.sqrt_le (2 * m)
            have hle' : Nat.sqrt (2 * m) * 3 ≤ 2 * m := by
              by_cases hs : Nat.sqrt (2 * m) ≤ 3
              · omega
              · nlinarith
            omega
          exact absurd hgt (by omega)
        · exact absurd hgt (by have := (Finset.mem_filter.mp hp2).2.2; omega)
      have hd1234 : Disjoint ((P1 ∪ P2) ∪ P3) P4 := Finset.disjoint_left.mpr fun p hp hp4 => by
        have hge := (Finset.mem_filter.mp hp4).2
        rcases Finset.mem_union.mp hp with hp12 | hp3
        · rcases Finset.mem_union.mp hp12 with hp1 | hp2
          · have hle := (Finset.mem_filter.mp hp1).2
            have : Nat.sqrt (2 * m) < m := by
              rw [Nat.sqrt_lt]; nlinarith
            exact absurd hge (by omega)
          · exact absurd hge (by have := (Finset.mem_filter.mp hp2).2.2; omega)
        · exact absurd hge (by have := (Finset.mem_filter.mp hp3).2.2; omega)
      have hpos_mem : ∀ p ∈ ((P1 ∪ P2) ∪ P3) ∪ P4, 1 ≤ p ^ (m.centralBinom.factorization p) := by
        intro p hp
        have hpr : p.Prime := by
          rcases Finset.mem_union.mp hp with h | h
          · rcases Finset.mem_union.mp h with h | h
            · rcases Finset.mem_union.mp h with h | h
              · exact Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp h).1
              · exact Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp h).1
            · exact Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp h).1
          · exact Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp h).1
        exact Nat.one_le_pow _ _ hpr.pos
      calc m.centralBinom = ∏ p ∈ S, p ^ (m.centralBinom.factorization p) := hprod_eq
        _ ≤ ∏ p ∈ ((P1 ∪ P2) ∪ P3) ∪ P4, p ^ (m.centralBinom.factorization p) :=
            Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => hpos_mem p hp)
        _ = (∏ p ∈ P1, p ^ (m.centralBinom.factorization p)) *
            (∏ p ∈ P2, p ^ (m.centralBinom.factorization p)) *
            (∏ p ∈ P3, p ^ (m.centralBinom.factorization p)) *
            (∏ p ∈ P4, p ^ (m.centralBinom.factorization p)) := by
            rw [Finset.prod_union hd1234, Finset.prod_union hd123, Finset.prod_union hd12]
    calc m.centralBinom
        ≤ _ := hsplit
      _ = (∏ p ∈ P1, p ^ (m.centralBinom.factorization p)) *
          (∏ p ∈ P2, p ^ (m.centralBinom.factorization p)) *
          (∏ p ∈ P4, p ^ (m.centralBinom.factorization p)) := by rw [h3, mul_one]
      _ ≤ (2 * m) ^ (Nat.sqrt (2 * m) + 1) * 4 ^ (2 * m / 3) *
          (2 * m) ^ ((2 * m).primesBelow \ m.primesBelow).card := by
          gcongr
  exact lt_of_lt_of_le h4 (Nat.mul_le_mul_left m hbound)

/-- For all `j ≥ 32`, there are at least `22 * 2^(j/4)` primes in `[2^j, 2^(j+1))`. -/
private lemma dyadic_primes_lower (j : ℕ) (hj : 32 ≤ j) :
    22 * 2 ^ (j / 4) ≤ ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card := by
  by_contra hcon
  push Not at hcon
  let m := 2 ^ j
  have hm4 : 9 ≤ m := by
    have : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    change 9 ≤ 2 ^ j; omega
  have hcb := centralBinom_le_dyadic_bound hm4
  have h2m : 2 * m = 2 ^ (j + 1) := by simp [m, pow_succ, mul_comm]
  have h4m : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  have h4q : 4 ^ (2 * m / 3) ≤ 2 ^ (4 * m / 3) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hcard : ((2 * m).primesBelow \ m.primesBelow).card ≤ 22 * 2 ^ (j / 4) := le_of_lt hcon
  have hlt : 2 ^ (2 * m) <
      2 ^ ((j + 1) * (1 + (Nat.sqrt (2 * m) + 1) + 22 * 2 ^ (j / 4)) + 4 * m / 3) := by
    calc 2 ^ (2 * m) = 4 ^ m := h4m.symm
      _ < m * ((2 * m) ^ (Nat.sqrt (2 * m) + 1) * 4 ^ (2 * m / 3) *
          (2 * m) ^ ((2 * m).primesBelow \ m.primesBelow).card) := hcb
      _ ≤ (2 * m) * ((2 * m) ^ (Nat.sqrt (2 * m) + 1) * 2 ^ (4 * m / 3) *
          (2 * m) ^ (22 * 2 ^ (j / 4))) := by
          gcongr
          · omega
          · omega
      _ = (2 * m) ^ (1 + (Nat.sqrt (2 * m) + 1) + 22 * 2 ^ (j / 4)) * 2 ^ (4 * m / 3) := by
          ring
      _ = 2 ^ ((j + 1) * (1 + (Nat.sqrt (2 * m) + 1) + 22 * 2 ^ (j / 4)) + 4 * m / 3) := by
          rw [h2m, ← pow_mul, ← pow_add]
  have hexp : 2 * m < (j + 1) * (1 + (Nat.sqrt (2 * m) + 1) + 22 * 2 ^ (j / 4)) + 4 * m / 3 :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  have hsqrt_le : Nat.sqrt (2 * m) ≤ 2 ^ (j / 2 + 1) := by
    have hsq : 2 * m ≤ 2 ^ (j / 2 + 1) * 2 ^ (j / 2 + 1) := by
      rw [h2m, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    by_contra h
    push Not at h
    have h1 : 2 ^ (j / 2 + 1) + 1 ≤ Nat.sqrt (2 * m) := h
    have h2 : Nat.sqrt (2 * m) * Nat.sqrt (2 * m) ≤ 2 * m := Nat.sqrt_le (2 * m)
    have h3 : (2 ^ (j / 2 + 1) + 1) * (2 ^ (j / 2 + 1) + 1) ≤ Nat.sqrt (2 * m) * Nat.sqrt (2 * m) :=
      Nat.mul_le_mul h1 h1
    have h4 : (2 ^ (j / 2 + 1) + 1) * (2 ^ (j / 2 + 1) + 1) ≤ 2 ^ (j / 2 + 1) * 2 ^ (j / 2 + 1) :=
      h3.trans (h2.trans hsq)
    have hlt' : 2 ^ (j / 2 + 1) * 2 ^ (j / 2 + 1) < (2 ^ (j / 2 + 1) + 1) * (2 ^ (j / 2 + 1) + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _)
    omega
  have hq_le : 2 ^ (j / 4) ≤ 2 ^ (j / 2 + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hconst_le : 2 ≤ 2 ^ (j / 2 + 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hsum_le : 1 + (Nat.sqrt (2 * m) + 1) + 22 * 2 ^ (j / 4) ≤ 24 * 2 ^ (j / 2 + 1) := by
    omega
  have hlin_le : 72 * (j + 1) ≤ 2 ^ (j - (j / 2 + 1)) := by
    have hge : 72 * (j + 1) ≤ 2 ^ (j / 2 - 1) := by
      have hind : ∀ k : ℕ, 16 ≤ k → 144 * (k + 2) ≤ 2 ^ (k - 1) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => decide
        | succ k hk ih =>
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
          omega
      have := hind (j / 2) (by omega)
      omega
    exact le_trans hge (Nat.pow_le_pow_right (by decide) (by omega))
  have hmul_le : 3 * (j + 1) * (1 + (Nat.sqrt (2 * m) + 1) + 22 * 2 ^ (j / 4)) ≤ 2 * m := by
    calc 3 * (j + 1) * (1 + (Nat.sqrt (2 * m) + 1) + 22 * 2 ^ (j / 4))
        ≤ 3 * (j + 1) * (24 * 2 ^ (j / 2 + 1)) := Nat.mul_le_mul_left _ hsum_le
      _ = 72 * (j + 1) * 2 ^ (j / 2 + 1) := by ring
      _ ≤ 2 ^ (j - (j / 2 + 1)) * 2 ^ (j / 2 + 1) := Nat.mul_le_mul_right _ hlin_le
      _ = 2 ^ j := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 * m := by simp [m]
  have h3 := Nat.mul_lt_mul_of_pos_left hexp (by decide : 0 < 3)
  rw [Nat.mul_add] at h3
  have hdiv : 3 * (4 * m / 3) ≤ 4 * m := Nat.mul_div_le _ _
  nlinarith

private lemma four_le_dyadic_primes (j : ℕ) (hj : 32 ≤ j) :
    4 ≤ ((2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow).card := by
  have h1 := dyadic_primes_lower j hj
  have h2 : 1 ≤ 2 ^ (j / 4) := Nat.one_le_pow _ _ (by decide)
  omega

/-- Upper midpoint signed balance: primes do not excessively agree on bit `0` at `i = j / 2`. -/
def H1 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let S := fun j i => ∑ z ∈ pairs j, sigma i z
  ∃ J : ℕ, ∀ j ≥ J, 10 * S j (j/2) ≤ A j (j/2)

/-- Lower midpoint signed balance: primes do not excessively agree on bit `1` at `i = j / 2`. -/
def H2 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let sigma := fun (i : ℕ) (z : ℕ × ℕ) =>
    (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then -1 else 1) else 0 : ℤ)
  let A := fun j i => ∑ z ∈ pairs j, |sigma i z|
  let S := fun j i => ∑ z ∈ pairs j, sigma i z
  ∃ J : ℕ, ∀ j ≥ J, -10 * S j (j/2) ≤ A j (j/2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  rcases h1 with ⟨J1, hJ1⟩
  rcases h2 with ⟨J2, hJ2⟩
  refine ⟨max J1 (max J2 32), ?_⟩
  intro j hj
  have hj1 : J1 ≤ j := by omega
  have hj2 : J2 ≤ j := by omega
  have hj32 : 32 ≤ j := by omega
  set s : Finset ℕ := (2 * 2 ^ j).primesBelow \ (2 ^ j).primesBelow
  set i : ℕ := j / 2
  set F := s.filter (fun p => p.testBit i = false)
  set T := s.filter (fun p => p.testBit i = true)
  have hM : (4 : ℤ) ≤ (s.card : ℤ) := by exact_mod_cast four_le_dyadic_primes j hj32
  have hcard : (F.card : ℤ) + (T.card : ℤ) = (s.card : ℤ) := by
    exact_mod_cast bool_partition s i
  have hA : (∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0|) =
      (F.card : ℤ) * ((F.card : ℤ) - 1) + (T.card : ℤ) * ((T.card : ℤ) - 1) :=
    offDiag_abs_eq s i
  have hcs : (s.card : ℤ) ^ 2 - 2 * (s.card : ℤ) ≤
      2 * ((F.card : ℤ) * ((F.card : ℤ) - 1) + (T.card : ℤ) * ((T.card : ℤ) - 1)) := by
    nlinarith [sq_nonneg ((F.card : ℤ) - (T.card : ℤ)), hcard]
  have hoff : (s.offDiag.card : ℤ) = (s.card : ℤ) * ((s.card : ℤ) - 1) := by
    rw [Finset.offDiag_card]
    have hle : s.card ≤ s.card * s.card := Nat.le_mul_self _
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hA_pos : 0 < ∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0| := by
    rw [hA]
    nlinarith [hcs, hM]
  have hCard_le : (s.offDiag.card : ℤ) ≤ 3 * ∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0| := by
    rw [hoff, hA]
    nlinarith [hcs, hM]
  have hup := hJ1 j hj1
  have hlo := hJ2 j hj2
  have habs : 10 * |∑ z ∈ s.offDiag,
      (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0)| ≤
      ∑ z ∈ s.offDiag,
      |if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0| := by
    have hup' : 10 * (∑ z ∈ s.offDiag,
        (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0)) ≤
        ∑ z ∈ s.offDiag,
        |if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0| := by
      simpa [s, i] using hup
    have hlo' : -10 * (∑ z ∈ s.offDiag,
        (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0)) ≤
        ∑ z ∈ s.offDiag,
        |if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0| := by
      simpa [s, i] using hlo
    by_cases hnonneg : 0 ≤ ∑ z ∈ s.offDiag,
        (if z.1.testBit i = z.2.testBit i then (if z.1.testBit i then (-1 : ℤ) else 1) else 0)
    · rw [abs_of_nonneg hnonneg]; exact hup'
    · rw [abs_of_neg (lt_of_not_ge hnonneg)]; linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa [s, i] using hA_pos
  · simpa [s, i] using hCard_le
  · simpa [s, i] using habs

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R2
