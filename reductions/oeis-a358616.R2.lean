import OMAStatements.S_oeis_a358616
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# First minima in the Gilbreath array via prime residues

Sources: https://oeis.org/A358616 and https://oeis.org/A036262
Credit: @micmor624

Take the binary digit of each odd prime in the twos place and apply
the binomial transform modulo two. The resulting sequence is the digit
in the twos place of column one of the array. Each vertical run of
d zeros flanked by ones gives a horizontal run of d+1 ones followed
by a zero. Only the last column needs a size estimate to turn its
zero digit into a zero value.

The gap condition is also necessary for recurrence under the column bound.
A second formula at dyadic displacements reads the residue of an
entry modulo four directly from two entries in any earlier row whose
distance from it is a power of two.
-/

namespace OMA.R_oeis_a358616_R2

open OMA.S_oeis_a358616

/-- Between successive ones in the binary binomial transform of the
odd prime residues, every gap length occurs arbitrarily late. -/
def H1 : Prop :=
  let b := fun n : ℕ =>
    (∑ i ∈ Finset.range (n + 1), n.choose i * (Nat.nth Nat.Prime (1 + i) / 2)) % 2
  ∀ d B : ℕ, ∃ n : ℕ, B ≤ n ∧ b n = 1 ∧ b (n + d + 1) = 1 ∧
    ∀ i : ℕ, i < d → b (n + i + 1) = 0

/-- Each fixed column beyond the first eventually has entries below four. -/
def H2 : Prop := ∀ k : ℕ, 0 < k → ∃ B : ℕ, ∀ n : ℕ, B ≤ n → row n k < 4

lemma infinitely_many_primes : (Set.ofPred Nat.Prime).Infinite :=
  fun h => Nat.not_bddAbove_setOfPred_prime h.bddAbove

lemma odd_prime (j : ℕ) (hj : 0 < j) : Nat.nth Nat.Prime j % 2 = 1 := by
  have h := Nat.nth_strictMono infinitely_many_primes hj
  rw [Nat.nth_prime_zero_eq_two] at h
  have hp := Nat.nth_mem_of_infinite infinitely_many_primes j
  rcases Nat.mod_two_eq_zero_or_one (Nat.nth Nat.Prime j) with h0 | h1
  · have he := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0)
    omega
  · exact h1

lemma same_parity (n i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    row n i % 2 = row n j % 2 := by
  induction n generalizing i j with
  | zero => rw [row, row, odd_prime i hi, odd_prime j hj]
  | succ n ih =>
    have h₁ := ih (i + 1) i (by omega) hi
    have h₂ := ih (j + 1) j (by omega) hj
    rw [row, row]
    unfold Nat.dist
    omega

lemma even_entry (n j : ℕ) (hn : 0 < n) (hj : 0 < j) : row n j % 2 = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have h := same_parity n (j + 1) j (by omega) hj
    rw [row]
    unfold Nat.dist
    omega

lemma odd_leading (n : ℕ) (hn : 0 < n) : row n 0 % 2 = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row]
    by_cases h : n = 0
    · subst n
      rw [row, row, Nat.nth_prime_one_eq_three, Nat.nth_prime_zero_eq_two]
      decide
    · change Nat.dist (row n 1) (row n 0) % 2 = 1
      have h₀ := ih (by omega)
      have h₁ := even_entry n 1 (by omega) (by omega)
      unfold Nat.dist
      omega

/-- The middle displacement occurs twice in a second difference.
Its contribution vanishes modulo four because it is even. -/
lemma double_step (a b c d e f : ℕ)
    (hab : (a + d) % 4 = b % 4) (hbc : (b + e) % 4 = c % 4)
    (hde : (d + f) % 4 = e % 4) (hd : d % 2 = 0) :
    (a + f) % 4 = c % 4 := by
  omega

/-- Closed formula modulo four, valid from any starting row. -/
lemma dyadic_shift (r n j : ℕ) (hj : 0 < j) :
    (row n j + row (n + 2 ^ r) j) % 4 = row n (j + 2 ^ r) % 4 := by
  induction r generalizing n j with
  | zero =>
    rw [Nat.pow_zero, row]
    have h := same_parity n (j + 1) j (by omega) hj
    unfold Nat.dist
    omega
  | succ r ih =>
    have h₁ := ih n j hj
    have h₂ := ih n (j + 2 ^ r) (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
    have h₃ := ih (n + 2 ^ r) j hj
    have h₄ := even_entry (n + 2 ^ r) j
      (by have hp : 0 < 2 ^ r := Nat.pow_pos (by decide)
          omega) hj
    rw [Nat.pow_succ, Nat.mul_two, ← Nat.add_assoc, ← Nat.add_assoc j]
    exact double_step _ _ _ _ _ _ h₁ h₂ h₃ h₄

lemma prime_shift (r j : ℕ) (hj : 0 < j) :
    (Nat.nth Nat.Prime j + row (2 ^ r) j) % 4 = Nat.nth Nat.Prime (j + 2 ^ r) % 4 := by
  have h := dyadic_shift r 0 j hj
  rw [Nat.zero_add, row, row] at h
  exact h

lemma pascal_step (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ Finset.range (n + 2), (n + 1).choose i * f i) =
    (∑ i ∈ Finset.range (n + 1), n.choose i * f (i + 1)) +
    (∑ i ∈ Finset.range (n + 1), n.choose i * f i) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_succ_succ, Nat.add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, one_mul]
  rw [Nat.add_assoc]
  congr 1
  rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero]
  rw [Finset.sum_range_succ' (fun i => n.choose i * f i) n]
  rw [Nat.choose_zero_right, one_mul]

lemma half_bit (a b : ℕ) (h : a % 2 = b % 2) :
    Nat.dist a b / 2 % 2 = (a / 2 + b / 2) % 2 := by
  unfold Nat.dist
  omega

/-- A single binary digit throughout the array can be read from the
binomial transform of the odd primes divided by two. -/
lemma pascal_bit (n j : ℕ) (hj : 0 < j) :
    row n j / 2 % 2 =
    (∑ i ∈ Finset.range (n + 1), n.choose i * (Nat.nth Nat.Prime (j + i) / 2)) % 2 := by
  induction n generalizing j with
  | zero => simp [row]
  | succ n ih =>
    rw [row, half_bit _ _ (same_parity n (j + 1) j (by omega) hj)]
    rw [pascal_step n (fun i => Nat.nth Nat.Prime (j + i) / 2)]
    have h₁ := ih (j + 1) (by omega)
    have h₂ := ih j hj
    simp only [Nat.add_assoc j 1, Nat.add_comm 1] at h₁
    omega

/-- Reconstruct the next column of binary digits from adjacent digits
of the current one. -/
lemma next_column (n j : ℕ) (hj : 0 < j) :
    row n (j + 1) / 2 % 2 =
    (row n j / 2 % 2 + row (n + 1) j / 2 % 2) % 2 := by
  conv_rhs => rw [row]
  rw [half_bit _ _ (same_parity n (j + 1) j (by omega) hj)]
  omega

/-- A vertical word consisting of a one, d zeros and a one
turns into d+1 ones followed by a zero along the horizontal row. -/
lemma vertical_gap (n j d : ℕ) (hj : 0 < j)
    (hs : row n j / 2 % 2 = 1)
    (he : row (n + d + 1) j / 2 % 2 = 1)
    (hm : ∀ i : ℕ, i < d → row (n + i + 1) j / 2 % 2 = 0) :
    row n (j + d + 1) / 2 % 2 = 0 ∧
    ∀ i : ℕ, j ≤ i → i ≤ j + d → row n i / 2 % 2 = 1 := by
  induction d generalizing j with
  | zero =>
    rw [Nat.add_zero] at he ⊢
    constructor
    · rw [next_column n j hj, hs, he]
    · intro i hi hi'
      have : i = j := by omega
      exact this.symm ▸ hs
  | succ d ih =>
    have hs' : row n (j + 1) / 2 % 2 = 1 := by
      rw [next_column n j hj, hs, hm 0 (by omega)]
    have he' : row (n + d + 1) (j + 1) / 2 % 2 = 1 := by
      rw [next_column _ j hj, hm d (by omega), Nat.add_assoc n d 1, he]
    have hm' : ∀ i : ℕ, i < d → row (n + i + 1) (j + 1) / 2 % 2 = 0 := by
      intro i hi
      rw [next_column _ j hj, hm i (by omega), Nat.add_assoc n i 1, hm (i + 1) (by omega)]
    obtain ⟨hz, ho⟩ := ih (j + 1) (by omega) hs' he' hm'
    rw [show j + d.succ = j + 1 + d by omega]
    refine ⟨hz, ?_⟩
    intro i hi hi'
    by_cases h : i = j
    · subst i
      exact hs
    exact ho i (by omega) hi'

lemma column_gap (h : H1) (d B : ℕ) :
    ∃ n : ℕ, B ≤ n ∧ row n 1 / 2 % 2 = 1 ∧ row (n + d + 1) 1 / 2 % 2 = 1 ∧
      ∀ i : ℕ, i < d → row (n + i + 1) 1 / 2 % 2 = 0 := by
  obtain ⟨n, hn, hs, he, hm⟩ := h d B
  refine ⟨n, hn, ?_, ?_, ?_⟩
  · rw [pascal_bit n 1 (by decide)]
    exact hs
  · rw [pascal_bit _ 1 (by decide)]
    exact he
  · intro i hi
    rw [pascal_bit _ 1 (by decide)]
    exact hm i hi

/-- A stronger conclusion for all positions beyond the first. -/
lemma first_zero_late (h₁ : H1) (h₂ : H2) (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ row n k = 0 ∧ ∀ j : ℕ, j < k → 0 < row n j := by
  obtain ⟨B, hb⟩ := h₂ k hk
  by_cases hk₁ : k = 1
  · subst k
    obtain ⟨n, hn, _, _, hm⟩ := column_gap h₁ 1 (B + N)
    have h := hm 0 (by decide)
    rw [Nat.add_zero] at h
    have he := even_entry (n + 1) 1 (by omega) (by decide)
    have ht := hb (n + 1) (by omega)
    refine ⟨n + 1, by omega, by omega, ?_⟩
    intro j hj
    have h₀ := odd_leading (n + 1) (by omega)
    have : j = 0 := by omega
    subst j
    omega
  obtain ⟨n, hn, hs, he, hm⟩ := column_gap h₁ (k - 2) (B + N + 1)
  obtain ⟨hz, ho⟩ := vertical_gap n 1 (k - 2) (by decide) hs he hm
  rw [show 1 + (k - 2) + 1 = k by omega] at hz
  have ht := hb n (by omega)
  have hp := even_entry n k (by omega) hk
  refine ⟨n, by omega, by omega, ?_⟩
  intro j hj
  by_cases h : j = 0
  · subst j
    have h₀ := odd_leading n (by omega)
    omega
  have h₃ := ho j (by omega) (by omega)
  omega

lemma next_row (n j : ℕ) (hj : 0 < j) :
    row (n + 1) j / 2 % 2 =
    (row n j / 2 % 2 + row n (j + 1) / 2 % 2) % 2 := by
  have h := next_column n j hj
  omega

/-- In a row starting with d zero bits after the leading column,
the next bit reaches column one exactly d rows later. -/
lemma zeros_transpose (n d : ℕ)
    (hz : ∀ j : ℕ, 0 < j → j ≤ d → row n j / 2 % 2 = 0)
    (he : row n (d + 1) / 2 % 2 = 1) :
    row (n + d) 1 / 2 % 2 = 1 ∧
    ∀ i : ℕ, i < d → row (n + i) 1 / 2 % 2 = 0 := by
  induction d generalizing n with
  | zero =>
    refine ⟨he, ?_⟩
    intro i hi
    omega
  | succ d ih =>
    have hz' : ∀ j : ℕ, 0 < j → j ≤ d → row (n + 1) j / 2 % 2 = 0 := by
      intro j hj hj'
      rw [next_row _ _ hj, hz j hj (by omega), hz (j + 1) (by omega) (by omega)]
    have he' : row (n + 1) (d + 1) / 2 % 2 = 1 := by
      rw [next_row _ _ (by omega), hz (d + 1) (by omega) (by omega), he]
    obtain ⟨h, h'⟩ := ih (n + 1) hz' he'
    rw [show n + d.succ = n + 1 + d by omega]
    refine ⟨h, ?_⟩
    intro i hi
    cases i with
    | zero => exact hz 1 (by decide) (by omega)
    | succ i =>
      rw [show n + i.succ = n + 1 + i by omega]
      exact h' i (by omega)

lemma bounded_prefix (h : H2) (k : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ j : ℕ, 0 < j → j ≤ k → row n j < 4 := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    intro n hn j hj hj'
    omega
  | succ k ih =>
    obtain ⟨B, hb⟩ := ih
    obtain ⟨C, hc⟩ := h (k + 1) (by omega)
    refine ⟨B + C, ?_⟩
    intro n hn j hj hj'
    by_cases he : j = k + 1
    · subst j
      exact hc n (by omega)
    exact hb n (by omega) j hj (by omega)

/-- Under the column bound, the gap condition on transformed bits is also necessary
for arbitrarily late occurrences of all positions beyond the first. -/
theorem gaps_iff_recurrence (h₂ : H2) : H1 ↔
    ∀ k N : ℕ, 0 < k → ∃ n : ℕ, N ≤ n ∧
      (∀ j : ℕ, row n k ≤ row n j) ∧ (∀ j : ℕ, j < k → row n k < row n j) := by
  constructor
  · intro h₁ k N hk
    obtain ⟨n, hn, hz, ho⟩ := first_zero_late h₁ h₂ k hk N
    exact ⟨n, hn, by rw [hz]; exact fun _ => Nat.zero_le _, by rw [hz]; exact ho⟩
  intro h d B
  obtain ⟨C, hc⟩ := bounded_prefix h₂ (d + 1)
  obtain ⟨n, hn, _, ho⟩ := h (d + 2) (C + B + 1) (by omega)
  have hn' : 0 < n := by omega
  have ht : ∀ j : ℕ, 0 < j → j ≤ d + 1 → row n j = 2 := by
    intro j hj hj'
    have hb := hc n (by omega) j hj hj'
    have he := even_entry n j hn' hj
    have hp := ho j (by omega)
    omega
  have hz : row n (d + 2) = 0 := by
    have he := even_entry n (d + 2) hn' (by omega)
    have hp := ho 1 (by omega)
    rw [ht 1 (by decide) (by omega)] at hp
    omega
  have hz' : ∀ j : ℕ, 0 < j → j ≤ d → row (n + 1) j / 2 % 2 = 0 := by
    intro j hj hj'
    rw [next_row _ _ hj, ht j hj (by omega), ht (j + 1) (by omega) (by omega)]
  have he' : row (n + 1) (d + 1) / 2 % 2 = 1 := by
    rw [next_row _ _ (by omega), ht (d + 1) (by omega) (by omega), hz]
  obtain ⟨he, hm⟩ := zeros_transpose (n + 1) d hz' he'
  refine ⟨n, by omega, ?_, ?_, ?_⟩
  · dsimp only
    rw [← pascal_bit n 1 (by decide), ht 1 (by decide) (by omega)]
  · dsimp only
    rw [← pascal_bit (n + d + 1) 1 (by decide), show n + d + 1 = n + 1 + d by omega]
    exact he
  · intro i hi
    dsimp only
    rw [← pascal_bit (n + i + 1) 1 (by decide), show n + i + 1 = n + 1 + i by omega]
    exact hm i hi

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a358616.main := by
  intro h₁ h₂ k hk
  by_cases hk₁ : k = 1
  · subst k
    refine ⟨0, ?_, ?_⟩
    · intro j
      change row 0 0 ≤ row 0 j
      rw [row, row, Nat.nth_prime_zero_eq_two]
      exact (Nat.nth_mem_of_infinite infinitely_many_primes j).two_le
    · intro j hj
      omega
  obtain ⟨n, _, hz, ho⟩ := first_zero_late h₁ h₂ (k - 1) (by omega) 0
  refine ⟨n, ?_, ?_⟩
  · intro j
    rw [hz]
    exact Nat.zero_le _
  · intro j hj
    rw [hz]
    exact ho j hj

end OMA.R_oeis_a358616_R2
