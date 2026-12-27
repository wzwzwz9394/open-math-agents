import OMAReductions.R_Erdos1135_erdos_1135_R3_H1_R3

-- Reduction Erdos1135.erdos_1135.R3.H1.R3.H2.R1 of step Erdos1135.erdos_1135.R3.H1.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1135_erdos_1135_R3_H1_R3_H2_R1

open Finset Function CollatzConjecture
open scoped Classical

/-- A finite trapped segment supplies a minimum of a cycle. Use the
first positive return to that minimum, never a multiple of the period. -/
private lemma firstReturn {m H : ℕ}
    (h : ∀ k ≤ H, 1 < collatzStep^[k] m ∧ collatzStep^[k] m ≤ H) :
    ∃ n p : ℕ, 1 < n ∧ 0 < p ∧ collatzStep^[p] n = n ∧
      (∀ j, n ≤ collatzStep^[j] n) ∧ (∀ j, 0 < j → j < p → n < collatzStep^[j] n) := by
  have hs : (Ioc 1 H).card < (range (H + 1)).card := by
    rw [Nat.card_Ioc, card_range]; omega
  have hm : Set.MapsTo (fun j : ℕ => collatzStep^[j] m)
      (↑(range (H + 1))) (↑(Ioc 1 H)) := by
    intro j hj
    exact mem_Ioc.mpr (h j (Nat.le_of_lt_succ (mem_range.mp hj)))
  obtain ⟨i, hi, j, hj, hij, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hs hm
  obtain ⟨a, b, hab, hb, heq⟩ : ∃ a b : ℕ, a < b ∧ b ≤ H ∧
      collatzStep^[a] m = collatzStep^[b] m := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, Nat.le_of_lt_succ (mem_range.mp hj), he⟩
    · exact ⟨j, i, hgt, Nat.le_of_lt_succ (mem_range.mp hi), he.symm⟩
  let z := collatzStep^[a] m
  have hp : IsPeriodicPt collatzStep (b-a) z := by
    change collatzStep^[b-a] (collatzStep^[a] m) = collatzStep^[a] m
    rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, heq]
  obtain ⟨u, hu, hmin⟩ := (range (b-a)).exists_min_image
    (fun j => collatzStep^[j] z) ⟨0, mem_range.mpr (by omega)⟩
  let n := collatzStep^[u] z
  have hn : 1 < n := by
    have := mem_range.mp hu
    change 1 < collatzStep^[u] (collatzStep^[a] m)
    rw [← iterate_add_apply]
    exact (h _ (by omega)).1
  have low (k : ℕ) : n ≤ collatzStep^[k] n := by
    change n ≤ collatzStep^[k] (collatzStep^[u] z)
    rw [← iterate_add_apply, ← hp.iterate_mod_apply (k+u)]
    exact hmin _ (mem_range.mpr (Nat.mod_lt _ (by omega)))
  have ret : ∃ p : ℕ, 0 < p ∧ collatzStep^[p] n = n :=
    ⟨b-a, by omega, hp.apply_iterate u⟩
  refine ⟨n, Nat.find ret, hn, (Nat.find_spec ret).1, (Nat.find_spec ret).2, low, ?_⟩
  intro k hk hkp
  exact lt_of_le_of_ne (low k) (fun e => Nat.find_min ret hkp ⟨hk, e.symm⟩)

/-- The minimum is odd, is 3 modulo 4, and cannot be a multiple of 3. -/
private lemma classes {n p : ℕ} (hn : 1 < n) (hp : 0 < p)
    (hr : collatzStep^[p] n = n) (low : ∀ j, n ≤ collatzStep^[j] n) :
    ¬Even n ∧ (n % 12 = 7 ∨ n % 12 = 11) := by
  have ho : ¬Even n := by
    intro h
    have h1 := low 1
    rw [iterate_one, collatzStep, if_pos h] at h1
    omega
  have h4 : n % 4 = 3 := by
    have hodd := ho
    rw [Nat.even_iff] at hodd
    by_contra he
    have h1 : Even (3*n+1) := by rw [Nat.even_iff]; omega
    have h2 : Even ((3*n+1)/2) := by rw [Nat.even_iff]; omega
    have h3 := low 3
    simp only [iterate_succ_apply', iterate_zero_apply] at h3
    simp only [collatzStep, if_neg ho, if_pos h1, if_pos h2] at h3
    omega
  have h3 : ∀ j : ℕ, collatzStep^[j] n % 3 = 0 → 2 ^ j * collatzStep^[j] n = n := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', collatzStep]
      split
      · rename_i hv
        rw [Nat.even_iff] at hv
        intro hm
        rw [pow_succ, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hv)]
        exact ih (by omega)
      · omega
  have hnm : n % 3 ≠ 0 := by
    intro he
    have heq := h3 p (by rw [hr]; exact he)
    rw [hr] at heq
    have hh : (1 : ℕ) < 2 ^ p := one_lt_pow₀ (by decide) hp.ne'
    have := Nat.mul_lt_mul_of_pos_right hh (show 0 < n by omega)
    omega
  exact ⟨ho, by omega⟩

/-- With e divisions and q odd steps the accumulated additive error
is at most q/(3*n) times the scaled terminal value. The inequality is
written without division. Each new odd step costs at most one such unit
because the whole orbit is bounded below by n. -/
private lemma accumulate {n : ℕ} (ho : ¬Even n) (low : ∀ j, n ≤ collatzStep^[j] n)
    (k : ℕ) :
    ∃ e q : ℕ, e + q = k + 1 ∧ 0 < q ∧
      3 ^ q * n < 2 ^ e * collatzStep^[k+1] n ∧
      3*n * (2 ^ e * collatzStep^[k+1] n) ≤
        3*n * (3 ^ q * n) + q * (2 ^ e * collatzStep^[k+1] n) := by
  induction k with
  | zero =>
    refine ⟨0, 1, rfl, by decide, ?_, ?_⟩
    · simp [collatzStep, ho]
    · simp [collatzStep, ho]
      nlinarith
  | succ k ih =>
    obtain ⟨e, q, heq, hq, hl, hu⟩ := ih
    rw [iterate_succ_apply', collatzStep]
    by_cases hx : Even (collatzStep^[k+1] n)
    · rw [if_pos hx]
      refine ⟨e+1, q, by omega, hq, ?_⟩
      rw [pow_succ, mul_assoc, Nat.mul_div_cancel' (even_iff_two_dvd.mp hx)]
      exact ⟨hl,hu⟩
    · rw [if_neg hx]
      refine ⟨e, q+1, by omega, by omega, ?_, ?_⟩
      · rw [pow_succ]
        have hh : 0 < 2 ^ e := by positivity
        linarith only [hl, hh]
      · rw [pow_succ]
        have hm := Nat.mul_le_mul_left (2 ^ e) (low (k+1))
        have hpos : 0 ≤ (q+1) * 2 ^ e := Nat.zero_le _
        linarith only [hu, hm, hpos]

/-- A one-sided power gap now leaves a polynomial search window at
each prescribed first-return time. -/
private lemma window
    (gap : ∀ e q : ℕ, 0 < q → 3 ^ q < 2 ^ e →
      2 ^ e ≤ (e + q) ^ 14 * (2 ^ e - 3 ^ q))
    {n p : ℕ} (hn : 1 < n) (hp : 0 < p) (ho : ¬Even n)
    (hr : collatzStep^[p] n = n) (low : ∀ j, n ≤ collatzStep^[j] n) :
    3 * n ≤ p ^ 15 := by
  obtain ⟨e, q, heq, hq, hl, hu⟩ := accumulate ho low (p-1)
  rw [Nat.sub_add_cancel hp] at heq
  rw [Nat.sub_add_cancel hp, hr] at hl hu
  have hlt : 3 ^ q < 2 ^ e := (Nat.mul_lt_mul_right (by omega : 0 < n)).mp hl
  have hbound : 3*n * 2 ^ e ≤ 3*n * 3 ^ q + q * 2 ^ e := by
    apply (Nat.mul_le_mul_right_iff (by omega : 0 < n)).mp
    simpa only [add_mul, mul_assoc] using hu
  have hdiff : 3*n * (2 ^ e - 3 ^ q) ≤ q * 2 ^ e := by
    rw [Nat.mul_sub]; omega
  have hg := gap e q hq hlt
  rw [heq] at hg
  apply (Nat.mul_le_mul_right_iff (Nat.sub_pos_of_lt hlt)).mp
  calc
    _ ≤ q * 2 ^ e := hdiff
    _ ≤ p * (p ^ 14 * (2 ^ e - 3 ^ q)) :=
      Nat.mul_le_mul (by omega) hg
    _ = _ := by rw [← mul_assoc, ← pow_succ']

/-- One-sided separation of powers. For background on logarithmic
estimates see Simons and de Weger, Theoretical and computational bounds
for m-cycles of the 3n+1 problem, Lemma 12. -/
def H1 : Prop :=
  ∀ e q : ℕ, 0 < q → 3 ^ q < 2 ^ e →
    2 ^ e ≤ (e + q) ^ 14 * (2 ^ e - 3 ^ q)

/-- First-return test for minima congruent to 1 modulo 3.
Only finitely many n need testing at each given p. -/
def H2 : Prop :=
  ∀ p n : ℕ, 0 < p → n % 12 = 7 → 3 * n ≤ p ^ 15 →
    (∀ j, 0 < j → j < p → n < collatzStep^[j] n) →
    collatzStep^[p] n ≠ n

/-- The analogous test for minima congruent to 2 modulo 3. -/
def H3 : Prop :=
  ∀ p n : ℕ, 0 < p → n % 12 = 11 → 3 * n ≤ p ^ 15 →
    (∀ j, 0 < j → j < p → n < collatzStep^[j] n) →
    collatzStep^[p] n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_Erdos1135_erdos_1135_R3_H1_R3.H2 := by
  intro gap h7 h11 M J
  let X := J + 1
  let H := 65536 * X ^ 4
  have empty : ((Ioc (X^4) H).filter fun m => m%2 = 1 ∧
      ∀ k ≤ H, 1 < collatzStep^[k] m ∧ collatzStep^[k] m ≤ H) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro m hm
    obtain ⟨n, p, hn, hp, hr, low, hfirst⟩ := firstReturn (mem_filter.mp hm).2.2
    obtain ⟨ho, hcases⟩ := classes hn hp hr low
    have hw := window gap hn hp ho hr low
    rcases hcases with h | h
    · exact h7 p n hp h hw hfirst hr
    · exact h11 p n hp h hw hfirst hr
  refine ⟨X, Nat.le_succ J, ?_⟩
  dsimp only
  rw [empty, card_empty, mul_zero]
  exact pow_pos (Nat.succ_pos J) _

end OMA.R_Erdos1135_erdos_1135_R3_H1_R3_H2_R1
