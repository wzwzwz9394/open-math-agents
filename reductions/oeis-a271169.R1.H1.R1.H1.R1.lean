import OMAReductions.R_oeis_a271169_R1_H1_R1

-- PROVENANCE by Grace
-- Reduction oeis-a271169.R1.H1.R1.H1.R1 of step oeis-a271169.R1.H1.R1.H1
-- Credit: @jeremymccartycollective-ai

/-!
Split the adjacent-hole residue statement
  rep n := exists t u v w x y z, t^5 + 2*u^5 + 3*v^5 + 4*w^5 + 5*x^5 + 7*y^5 + 14*z^5 = n
  for 1 <= n, if neither n nor n-1 is represented, then n % 32 is in {3, 10, 24, 28, 30, 31}.

A one-witness bitset mask (the existence half of the bitset-mask method of
proofs/oeis-a271169.R1.H2.R1.H1.lean) is built by OR-ing shifted copies of the
previous mask, one layer per coefficient. A single kernel identity certifies that
every n in 1 .. 150000 is either represented, or has n-1 represented, or has
n % 32 in the allowed residue set. Soundness turns set bits into representations.
Hence main proves 1 <= n <= 150000 directly.

* H1: finite range 150000 < n <= 300000, same adjacent-hole implication.
* H2: tail 300000 < n, same adjacent-hole implication.
-/

namespace OMA.R_oeis_a271169_R1_H1_R1_H1_R1

/-- n is a sum of one fifth power for each coefficient in the list. -/
private def SumPow : List ℕ → ℕ → Prop
  | [], n => n = 0
  | c :: cs, n => ∃ j r : ℕ, SumPow cs r ∧ n = r + c * j ^ 5

private def collect (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => collect g k ||| g k

private def layer (c k : ℕ) (b : ℕ) : ℕ :=
  collect (fun j => b <<< (c * j ^ 5)) k

/-- Mask of the 7-term form, coordinates bounded by k. -/
private def mask7 (k : ℕ) : ℕ :=
  layer 1 k (layer 2 k (layer 3 k (layer 4 k (layer 5 k (layer 7 k (layer 14 k 1))))))

private def ones (k : ℕ) := (1 <<< k) - 1

/-- One period of the allowed residues mod 32: bits 3, 10, 24, 28, 30, 31. -/
private def pat : ℕ :=
  (1 <<< 3) ||| (1 <<< 10) ||| (1 <<< 24) ||| (1 <<< 28) ||| (1 <<< 30) ||| (1 <<< 31)

private def dbl (s b : ℕ) : ℕ := b ||| (b <<< s)

/-- Periodic bitmask of n with n % 32 in {3, 10, 24, 28, 30, 31}, covering well past 150000. -/
private def good32 : ℕ :=
  dbl 131072 (dbl 65536 (dbl 32768 (dbl 16384 (dbl 8192 (dbl 4096 (dbl 2048 (dbl 1024 (dbl 512 (dbl 256 (dbl 128 (dbl 64 (dbl 32 pat))))))))))))

/-- Certificate: for every bit n <= 150000, n is set in mask7 11, or n-1 is set in mask7 11,
or n is set in good32. -/
private lemma certificate :
    (((mask7 11 ||| (mask7 11 <<< 1)) ||| good32) &&& ones 150001) = ones 150001 := by
  decide +kernel

private lemma zero_sound : ∀ n, Nat.testBit 1 n = true → SumPow [] n := by
  intro n h
  change Nat.testBit (2 ^ 0) n = true at h
  have e : 0 = n := by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using h
  exact e.symm

private lemma shift_sound {b d : ℕ} {cs : List ℕ}
    (h : ∀ n, b.testBit n = true → SumPow cs n) :
    ∀ n, (b <<< d).testBit n = true → ∃ r, SumPow cs r ∧ n = r + d := by
  intro n hn
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
  exact ⟨n - d, h (n - d) hn.2, by omega⟩

private lemma collect_sound {g : ℕ → ℕ} {k c : ℕ} {cs : List ℕ}
    (h : ∀ j < k, ∀ n, (g j).testBit n = true → ∃ r, SumPow cs r ∧ n = r + c * j ^ 5) :
    ∀ n, (collect g k).testBit n = true → SumPow (c :: cs) n := by
  induction k with
  | zero =>
    intro n hn
    simp [collect] at hn
  | succ k ih =>
    intro n hn
    simp only [collect, Nat.testBit_or, Bool.or_eq_true] at hn
    rcases hn with ha | hb
    · exact ih (fun j hj => h j (Nat.lt_succ_of_lt hj)) n ha
    · obtain ⟨r, hr, he⟩ := h k (Nat.lt_succ_self k) n hb
      exact ⟨k, r, hr, he⟩

private lemma layer_sound {b : ℕ} {c k : ℕ} {cs : List ℕ}
    (h : ∀ n, b.testBit n = true → SumPow cs n) :
    ∀ n, (layer c k b).testBit n = true → SumPow (c :: cs) n := by
  apply collect_sound
  intro j _
  exact shift_sound h

private lemma mask7_sound (k : ℕ) :
    ∀ n, (mask7 k).testBit n = true → SumPow [1, 2, 3, 4, 5, 7, 14] n := by
  unfold mask7
  apply layer_sound
  apply layer_sound
  apply layer_sound
  apply layer_sound
  apply layer_sound
  apply layer_sound
  apply layer_sound
  exact zero_sound

private lemma sumPow_exists {m : ℕ} (h : SumPow [1, 2, 3, 4, 5, 7, 14] m) :
    ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = m := by
  obtain ⟨t, r1, ⟨u, r2, ⟨v, r3, ⟨w, r4, ⟨x, r5, ⟨y, r6, ⟨z, r7, h7, e7⟩, e6⟩, e5⟩, e4⟩, e3⟩, e2⟩, e1⟩ := h
  simp only [SumPow] at h7
  subst h7
  exact ⟨t, u, v, w, x, y, z, by omega⟩

private lemma mask_rep {n : ℕ} (h : (mask7 11).testBit n = true) :
    ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n :=
  sumPow_exists (mask7_sound 11 n h)

private lemma pat_lt : pat < 2 ^ 32 := by decide +kernel

private lemma pat_good :
    ∀ n, pat.testBit n = true → n % 32 ∈ ({3, 10, 24, 28, 30, 31} : Finset ℕ) := by
  intro n h
  by_cases hn : n < 32
  · interval_cases n <;> revert h <;> decide
  · have hf : pat.testBit n = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le pat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hf] at h

private lemma dbl_good {s b : ℕ} (hs : s % 32 = 0)
    (hb : ∀ n, b.testBit n = true → n % 32 ∈ ({3, 10, 24, 28, 30, 31} : Finset ℕ)) :
    ∀ n, (dbl s b).testBit n = true → n % 32 ∈ ({3, 10, 24, 28, 30, 31} : Finset ℕ) := by
  intro n hn
  simp only [dbl, Nat.testBit_or, Bool.or_eq_true] at hn
  rcases hn with ha | hsft
  · exact hb n ha
  · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hsft
    have hres := hb (n - s) hsft.2
    have hmod : (n - s) % 32 = n % 32 := by omega
    rwa [hmod] at hres

private lemma good32_good :
    ∀ n, good32.testBit n = true → n % 32 ∈ ({3, 10, 24, 28, 30, 31} : Finset ℕ) := by
  unfold good32
  repeat apply dbl_good (by decide)
  exact pat_good

private lemma covered {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 150000) :
    ((mask7 11).testBit n = true ∨ (mask7 11).testBit (n - 1) = true) ∨ good32.testBit n = true := by
  have e1 : (ones 150001).testBit n = decide (n < 150001) := by
    rw [ones, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have hb := congrArg (fun x : ℕ => x.testBit n) certificate
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, e1,
    decide_eq_true (show n < 150001 by omega), Bool.and_true] at hb
  have hs : (mask7 11 <<< 1).testBit n = (mask7 11).testBit (n - 1) := by
    rw [Nat.testBit_shiftLeft, decide_eq_true (show 1 ≤ n by omega), Bool.true_and]
  rw [hs] at hb
  rw [← Bool.or_eq_true, ← Bool.or_eq_true]
  exact hb

/-- Certified prefix: the adjacent-hole residue claim holds for every n with 1 ≤ n ≤ 150000. -/
private lemma prefix_claim {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 150000)
    (hn : ¬ ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n)
    (hp : ¬ ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n - 1) :
    n % 32 ∈ ({3, 10, 24, 28, 30, 31} : Finset ℕ) := by
  rcases covered h1 h2 with (hb | hb) | hg
  · exact (hn (mask_rep hb)).elim
  · exact (hp (mask_rep hb)).elim
  · exact good32_good n hg

/-- Finite range 150000 < n ≤ 300000: adjacent holes of the 7-term form have n % 32 in the allowed set. -/
def H1 : Prop :=
  let rep := fun n : ℕ => ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n
  ∀ n : ℕ, 150000 < n → n ≤ 300000 → ¬ rep n → ¬ rep (n - 1) →
    n % 32 ∈ ({3, 10, 24, 28, 30, 31} : Finset ℕ)

/-- Tail 300000 < n: adjacent holes of the 7-term form have n % 32 in the allowed set. -/
def H2 : Prop :=
  let rep := fun n : ℕ => ∃ t u v w x y z : ℕ,
      t ^ 5 + 2 * u ^ 5 + 3 * v ^ 5 + 4 * w ^ 5 + 5 * x ^ 5 + 7 * y ^ 5 + 14 * z ^ 5 = n
  ∀ n : ℕ, 300000 < n → ¬ rep n → ¬ rep (n - 1) →
    n % 32 ∈ ({3, 10, 24, 28, 30, 31} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a271169_R1_H1_R1.H1 := by
  intro h1 h2 n hn hrep hprev
  by_cases ha : n ≤ 150000
  · exact prefix_claim hn ha hrep hprev
  · by_cases hb : n ≤ 300000
    · exact h1 n (by omega) hb hrep hprev
    · exact h2 n (by omega) hrep hprev

end OMA.R_oeis_a271169_R1_H1_R1_H1_R1
