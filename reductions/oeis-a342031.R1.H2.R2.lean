import OMAReductions.R_oeis_a342031_R1

/-!
A modular obstruction for six consecutive integers with distinct prime exponents.
The squares of 2, 3, 5 and 7 divide 44100, so exact divisibility by any of these
primes is determined by a residue modulo 44100.
-/

namespace OMA.R_oeis_a342031_R1_H2_R2

open OMA.S_oeis_a342031

private def primePairs : List (ℕ × ℕ) :=
  [(2, 3), (2, 5), (2, 7), (3, 5), (3, 7), (5, 7)]

private def occursOnce (p m : ℕ) : Bool :=
  (m % p == 0) && (m % (p ^ 2) != 0)

/-- The window starting at this residue contains a common exponent of one
for a pair of primes in {2, 3, 5, 7}. -/
private def excluded (r : ℕ) : Bool :=
  (List.range 6).any fun i =>
    primePairs.any fun (p, q) => occursOnce p (r + i) && occursOnce q (r + i)

private theorem pairProperties {p q : ℕ} (h : (p, q) ∈ primePairs) :
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ^ 2 ∣ 44100 ∧ q ^ 2 ∣ 44100 := by
  simp only [primePairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

private theorem add_remainder {d n i : ℕ} (hd : d ∣ 44100) :
    (n % 44100 + i) % d = (n + i) % d := by
  rw [Nat.add_mod (n % 44100) i, Nat.mod_mod_of_dvd _ hd, ← Nat.add_mod]

private theorem transfer {p n i : ℕ} (h : p ^ 2 ∣ 44100) :
    occursOnce p (n % 44100 + i) = occursOnce p (n + i) := by
  unfold occursOnce
  rw [add_remainder (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) h), add_remainder h]

private theorem exponent_one {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime)
    (h : occursOnce p m = true) : p ∈ m.primeFactors ∧ m.factorization p = 1 := by
  have ⟨hd, hn⟩ : p ∣ m ∧ ¬ p ^ 2 ∣ m := by
    simpa only [occursOnce, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      Nat.dvd_iff_mod_eq_zero] using h
  have hlo : 1 ≤ m.factorization p :=
    (hp.pow_dvd_iff_le_factorization hm).mp (by simpa only [pow_one] using hd)
  have hhi : ¬ 2 ≤ m.factorization p :=
    fun hle => hn ((hp.pow_dvd_iff_le_factorization hm).mpr hle)
  exact ⟨hp.mem_primeFactors hd hm, by omega⟩

/-- Every positive start in an excluded residue class fails the six-term condition. -/
theorem no_run_of_excluded {n : ℕ} (hn : 0 < n) (h : excluded (n % 44100) = true) :
    ¬ ∀ i : ℕ, i < 6 → DistinctExps (n + i) := by
  intro hall
  obtain ⟨i, hi, hw⟩ := List.any_eq_true.mp h
  obtain ⟨⟨p, q⟩, hpq, hw⟩ := List.any_eq_true.mp hw
  obtain ⟨hp, hq, hne, hp₂, hq₂⟩ := pairProperties hpq
  have ⟨hpw, hqw⟩ : occursOnce p (n % 44100 + i) = true ∧
      occursOnce q (n % 44100 + i) = true := by
    simpa only [Bool.and_eq_true] using hw
  rw [transfer hp₂] at hpw
  rw [transfer hq₂] at hqw
  obtain ⟨hpm, hpf⟩ := exponent_one (by omega) hp hpw
  obtain ⟨hqm, hqf⟩ := exponent_one (by omega) hq hqw
  exact hne (hall i (List.mem_range.mp hi) p hpm q hqm (hpf.trans hqf.symm))

private def blockCount (b : ℕ) : ℕ :=
  ((List.range 2100).map (2100 * b + ·)).countP excluded

private theorem count_in_blocks (k : ℕ) :
    (List.range (2100 * k)).countP excluded =
      ((List.range k).map blockCount).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, List.range_add, List.countP_append, ih]
    simp only [List.range_succ (n := k), List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_singleton, blockCount]

private def blockCounts : List ℕ := [1618, 1618, 1611, 1609, 1631, 1607, 1610, 1626, 1590, 1617, 1622, 1613, 1594, 1622, 1610, 1611, 1631, 1605, 1615, 1618, 1614]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
private theorem blockCount_eq (b : ℕ) (hb : b < 21) :
    blockCount b = blockCounts[b]! := by
  interval_cases b <;> decide +kernel

/-- Exactly 33892 of the 44100 residues are excluded by these four primes. -/
theorem excluded_residue_count : (List.range 44100).countP excluded = 33892 := by
  change (List.range (2100 * 21)).countP excluded = _
  rw [count_in_blocks]
  have heq : (List.range 21).map blockCount =
      (List.range 21).map (fun b => blockCounts[b]!) := by
    apply List.map_congr_left
    intro b hb
    exact blockCount_eq b (List.mem_range.mp hb)
  rw [heq]
  decide +kernel


/-- Surviving starts whose window has two terms divisible by 2 exactly once. -/
def H1 : Prop :=
  ∀ n : ℕ, 25 < n → (n % 4 = 1 ∨ n % 4 = 2) → excluded (n % 44100) = false →
    ¬ ∀ i : ℕ, i < 6 → DistinctExps (n + i)

/-- Surviving starts whose window has one term divisible by 2 exactly once. -/
def H2 : Prop :=
  ∀ n : ℕ, 25 < n → (n % 4 = 0 ∨ n % 4 = 3) → excluded (n % 44100) = false →
    ¬ ∀ i : ℕ, i < 6 → DistinctExps (n + i)

theorem main : H1 → H2 → OMA.R_oeis_a342031_R1.H2 := by
  intro h1 h2 n hn
  cases h : excluded (n % 44100) with
  | true => exact no_run_of_excluded (by omega) h
  | false =>
    by_cases h4 : n % 4 = 1 ∨ n % 4 = 2
    · exact h1 n hn h4 h
    · exact h2 n hn (by omega) h

end OMA.R_oeis_a342031_R1_H2_R2
