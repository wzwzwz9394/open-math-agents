import OMAReductions.R_oeis_a039650_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
For odd arguments, the backward trees from the proper preimages of the
specified primes have height at most four. Enumerate inverse totients by
growing a partial product a, tracking the remaining totient ratio t.
-/

open OMA.S_oeis_a039650

private def cost (a d : ℕ) := if d ∣ a then d else d - 1

private lemma cost_spec {d : ℕ} (hd : d.Prime) (a : ℕ) :
    (d * a).totient = cost a d * a.totient := by
  unfold cost
  split
  · exact Nat.totient_mul_of_prime_of_dvd hd ‹_›
  · exact Nat.totient_mul_of_prime_of_not_dvd hd ‹_›

/-- Check P on all completions of a by odd factors. Exhausting the
fuel fails the check, so the choice of fuel needs no a priori bound. -/
private def cover (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, a, t =>
    (t != 1 || P a) && (List.range' 3 t).all fun d =>
      if cost a d ∣ t ∧ d.Prime then cover P f (d * a) (t / cost a d)
      else true

private lemma cover_ok (P : ℕ → Bool) (f a t n : ℕ) (ha : 0 < a)
    (hn : Odd n) (he : (a*n).totient = t*a.totient) (hc : cover P f a t) :
    P (a*n) := by
  induction f generalizing a t n with
  | zero => simp [cover] at hc
  | succ f ih =>
    rw [cover, Bool.and_eq_true] at hc
    have hat := Nat.totient_pos.mpr ha
    have ht : 0 < t := by
      have h := Nat.totient_pos.mpr (Nat.mul_pos ha hn.pos)
      rw [he] at h
      exact Nat.pos_of_mul_pos_right h
    by_cases h1 : n = 1
    · subst n
      rw [mul_one] at he ⊢
      have ht1 : t = 1 := Nat.eq_of_mul_eq_mul_right hat (he.symm.trans (one_mul _).symm)
      simpa [ht1] using hc.1
    obtain ⟨d, hd, m, hdm⟩ := Nat.exists_prime_and_dvd h1
    subst n
    have hodd := Nat.odd_mul.mp hn
    have hd3 : 3 ≤ d := by
      have := hd.two_le
      obtain ⟨i, hi⟩ := hodd.1
      omega
    have heq : (d*a*m).totient = t*a.totient := by
      rw [mul_comm d a, mul_assoc]
      exact he
    have hdv : cost a d ∣ t := by
      have h := Nat.totient_dvd_of_dvd (dvd_mul_right (d*a) m)
      rw [heq, cost_spec hd a] at h
      exact Nat.dvd_of_mul_dvd_mul_right hat h
    have hb := Nat.le_of_dvd ht hdv
    have hmem : d ∈ List.range' 3 t := by
      rw [List.mem_range'_1]
      unfold cost at hb
      split at hb <;> omega
    have hsub := List.all_eq_true.mp hc.2 d hmem
    rw [if_pos ⟨hdv, hd⟩] at hsub
    rw [mul_left_comm, ← mul_assoc]
    apply ih _ _ _ (Nat.mul_pos hd.pos ha) hodd.2 _ hsub
    rw [heq, cost_spec hd a, ← mul_assoc, Nat.div_mul_cancel hdv]

private lemma all_pre (P : ℕ → Bool) {y n : ℕ} (hn : Odd n)
    (hy : phiPlusOne n = y) (hc : cover P 10 1 (y-1)) : P n := by
  have he : (1*n).totient = (y-1)*Nat.totient 1 := by
    simp [← hy, phiPlusOne]
  simpa using cover_ok P 10 1 (y-1) n (by decide) hn he hc

private def tree : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, y => decide (2 < y) && cover (tree f) 10 1 (y-1)

private lemma above_two {n : ℕ} (h : 2 < phiPlusOne n) : 2 < n := by
  by_contra! hle
  interval_cases n <;> simp [phiPlusOne, Nat.totient_two] at h

private lemma tree_ok (f y n k : ℕ) (ht : tree f y) (hn : Odd n)
    (hh : (phiPlusOne^[k]) n = y) : k < f := by
  induction f generalizing y k with
  | zero => simp [tree] at ht
  | succ f ih =>
    rw [tree, Bool.and_eq_true, decide_eq_true_eq] at ht
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply'] at hh
      have hz : Odd ((phiPlusOne^[k]) n) := by
        have hx := above_two (hh.symm ▸ ht.1 : 2 < phiPlusOne ((phiPlusOne^[k]) n))
        cases k with
        | zero => exact hn
        | succ j =>
          rw [Function.iterate_succ_apply'] at hx ⊢
          obtain ⟨i, hi⟩ := Nat.totient_even (above_two hx)
          exact ⟨i, congrArg (· + 1) (hi.trans (two_mul i).symm)⟩
      exact Nat.succ_lt_succ (ih _ _ (all_pre (tree f) hz hh ht.2) rfl)

set_option maxRecDepth 4000 in
private lemma certificate : (List.range' 3 298).all (fun p =>
    if p % 4 = 3 ∧ p.Prime then cover (fun n => n == p || tree 5 n) 10 1 (p-1)
    else true) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a039650_R1_H2_R1.H1 := by
  intro p q e hb hp hr hq ho he hφ
  have hm : p ∈ List.range' 3 298 := by rw [List.mem_range'_1]; omega
  have hc := List.all_eq_true.mp certificate p hm
  rw [if_pos ⟨hr, hp⟩] at hc
  have ht := all_pre (fun n => n == p || tree 5 n) (ho.pow) hφ hc
  have hne : q^e ≠ p := by
    intro h
    have hd : q ∣ p := h ▸ dvd_pow_self q (by omega : e ≠ 0)
    have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    have hl : q^1 < q^e := pow_lt_pow_right₀ hq.one_lt (by omega)
    rw [pow_one, h, hqp] at hl
    exact lt_irrefl _ hl
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at ht
  exact ⟨4, fun n k hn hh _ => Nat.le_of_lt_succ (tree_ok 5 _ n k ht hn hh)⟩
