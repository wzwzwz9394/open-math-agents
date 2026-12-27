import OMAStatements.S_oeis_a330853

-- Reduction oeis-a330853.R1 of A330853: First occurrences of gaps between primes 6k+1: gap sizes.
-- Credit: @djinyus
-- Proved here: every gap is a positive multiple of 6, and each of 6, 12, ..., 420 occurs
-- (explicit first occurrences). Left as hypotheses: the larger multiples of 6, split by parity of k.

namespace OMA.R_oeis_a330853_R1

open OMA.S_oeis_a330853

def H1 : Prop := ∀ k : ℕ, 70 < k → Even k → ∃ p q : ℕ, ConsecPrimes p q ∧ q = p + 6 * k

def H2 : Prop := ∀ k : ℕ, 70 < k → Odd k → ∃ p q : ℕ, ConsecPrimes p q ∧ q = p + 6 * k

theorem sub (g : ℕ) (hg : g ∈ gaps) : 0 < g ∧ 6 ∣ g := by
  obtain ⟨p, q, ⟨_, _, hp6, hq6, hlt, _⟩, rfl⟩ := hg
  constructor <;> omega

theorem wit (p k : ℕ) (hp : p.Prime) (hq : (p + 6 * k).Prime) (h1 : p % 6 = 1) (hk : 0 < k)
    (hc : ∀ j, 0 < j → j < k → ¬ (p + 6 * j).Prime) : ConsecPrimes p (p + 6 * k) := by
  refine ⟨hp, hq, h1, by omega, by omega, ?_⟩
  intro m hm1 hm2 hmp hm6
  have hm : m = p + 6 * ((m - p) / 6) := by omega
  exact hc ((m - p) / 6) (by omega) (by omega) (hm ▸ hmp)

theorem w1 : ConsecPrimes 7 (7 + 6 * 1) :=
  wit 7 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w2 : ConsecPrimes 19 (19 + 6 * 2) :=
  wit 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w3 : ConsecPrimes 43 (43 + 6 * 3) :=
  wit 43 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w4 : ConsecPrimes 283 (283 + 6 * 4) :=
  wit 283 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w5 : ConsecPrimes 241 (241 + 6 * 5) :=
  wit 241 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w6 : ConsecPrimes 1951 (1951 + 6 * 6) :=
  wit 1951 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w7 : ConsecPrimes 1489 (1489 + 6 * 7) :=
  wit 1489 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w8 : ConsecPrimes 2389 (2389 + 6 * 8) :=
  wit 2389 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w9 : ConsecPrimes 1327 (1327 + 6 * 9) :=
  wit 1327 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w10 : ConsecPrimes 4363 (4363 + 6 * 10) :=
  wit 4363 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w11 : ConsecPrimes 10177 (10177 + 6 * 11) :=
  wit 10177 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w12 : ConsecPrimes 16759 (16759 + 6 * 12) :=
  wit 16759 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w13 : ConsecPrimes 7789 (7789 + 6 * 13) :=
  wit 7789 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w14 : ConsecPrimes 22189 (22189 + 6 * 14) :=
  wit 22189 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w15 : ConsecPrimes 24247 (24247 + 6 * 15) :=
  wit 24247 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w16 : ConsecPrimes 38461 (38461 + 6 * 16) :=
  wit 38461 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w17 : ConsecPrimes 43441 (43441 + 6 * 17) :=
  wit 43441 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w18 : ConsecPrimes 75403 (75403 + 6 * 18) :=
  wit 75403 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w19 : ConsecPrimes 40237 (40237 + 6 * 19) :=
  wit 40237 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w20 : ConsecPrimes 118927 (118927 + 6 * 20) :=
  wit 118927 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w21 : ConsecPrimes 100801 (100801 + 6 * 21) :=
  wit 100801 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w22 : ConsecPrimes 171271 (171271 + 6 * 22) :=
  wit 171271 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w23 : ConsecPrimes 204163 (204163 + 6 * 23) :=
  wit 204163 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w24 : ConsecPrimes 250279 (250279 + 6 * 24) :=
  wit 250279 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w25 : ConsecPrimes 195541 (195541 + 6 * 25) :=
  wit 195541 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w26 : ConsecPrimes 590437 (590437 + 6 * 26) :=
  wit 590437 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w27 : ConsecPrimes 69499 (69499 + 6 * 27) :=
  wit 69499 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w28 : ConsecPrimes 577639 (577639 + 6 * 28) :=
  wit 577639 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w29 : ConsecPrimes 480169 (480169 + 6 * 29) :=
  wit 480169 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w30 : ConsecPrimes 1278817 (1278817 + 6 * 30) :=
  wit 1278817 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w31 : ConsecPrimes 2322763 (2322763 + 6 * 31) :=
  wit 2322763 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w32 : ConsecPrimes 1164607 (1164607 + 6 * 32) :=
  wit 1164607 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w33 : ConsecPrimes 1382221 (1382221 + 6 * 33) :=
  wit 1382221 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w34 : ConsecPrimes 1207699 (1207699 + 6 * 34) :=
  wit 1207699 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w35 : ConsecPrimes 2754151 (2754151 + 6 * 35) :=
  wit 2754151 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w36 : ConsecPrimes 1889803 (1889803 + 6 * 36) :=
  wit 1889803 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w37 : ConsecPrimes 2314369 (2314369 + 6 * 37) :=
  wit 2314369 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w38 : ConsecPrimes 2345989 (2345989 + 6 * 38) :=
  wit 2345989 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w39 : ConsecPrimes 5065063 (5065063 + 6 * 39) :=
  wit 5065063 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w40 : ConsecPrimes 3506479 (3506479 + 6 * 40) :=
  wit 3506479 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w41 : ConsecPrimes 4069867 (4069867 + 6 * 41) :=
  wit 4069867 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w42 : ConsecPrimes 1467937 (1467937 + 6 * 42) :=
  wit 1467937 42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w43 : ConsecPrimes 10395019 (10395019 + 6 * 43) :=
  wit 10395019 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w44 : ConsecPrimes 10141489 (10141489 + 6 * 44) :=
  wit 10141489 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w45 : ConsecPrimes 1526659 (1526659 + 6 * 45) :=
  wit 1526659 45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w46 : ConsecPrimes 8466583 (8466583 + 6 * 46) :=
  wit 8466583 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w47 : ConsecPrimes 3975721 (3975721 + 6 * 47) :=
  wit 3975721 47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w48 : ConsecPrimes 15720073 (15720073 + 6 * 48) :=
  wit 15720073 48 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w49 : ConsecPrimes 18116977 (18116977 + 6 * 49) :=
  wit 18116977 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w50 : ConsecPrimes 25061677 (25061677 + 6 * 50) :=
  wit 25061677 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w51 : ConsecPrimes 18078751 (18078751 + 6 * 51) :=
  wit 18078751 51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w52 : ConsecPrimes 11962651 (11962651 + 6 * 52) :=
  wit 11962651 52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w53 : ConsecPrimes 14808691 (14808691 + 6 * 53) :=
  wit 14808691 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w54 : ConsecPrimes 44688829 (44688829 + 6 * 54) :=
  wit 44688829 54 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w55 : ConsecPrimes 14466637 (14466637 + 6 * 55) :=
  wit 14466637 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w56 : ConsecPrimes 19097257 (19097257 + 6 * 56) :=
  wit 19097257 56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w57 : ConsecPrimes 38737759 (38737759 + 6 * 57) :=
  wit 38737759 57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w58 : ConsecPrimes 45034219 (45034219 + 6 * 58) :=
  wit 45034219 58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w59 : ConsecPrimes 83984809 (83984809 + 6 * 59) :=
  wit 83984809 59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w60 : ConsecPrimes 82489039 (82489039 + 6 * 60) :=
  wit 82489039 60 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w61 : ConsecPrimes 59668681 (59668681 + 6 * 61) :=
  wit 59668681 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w62 : ConsecPrimes 63805801 (63805801 + 6 * 62) :=
  wit 63805801 62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w63 : ConsecPrimes 30097861 (30097861 + 6 * 63) :=
  wit 30097861 63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w64 : ConsecPrimes 141601267 (141601267 + 6 * 64) :=
  wit 141601267 64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w65 : ConsecPrimes 92134579 (92134579 + 6 * 65) :=
  wit 92134579 65 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w66 : ConsecPrimes 93602473 (93602473 + 6 * 66) :=
  wit 93602473 66 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w67 : ConsecPrimes 215895139 (215895139 + 6 * 67) :=
  wit 215895139 67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w68 : ConsecPrimes 44291251 (44291251 + 6 * 68) :=
  wit 44291251 68 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w69 : ConsecPrimes 54470113 (54470113 + 6 * 69) :=
  wit 54470113 69 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem w70 : ConsecPrimes 53328199 (53328199 + 6 * 70) :=
  wit 53328199 70 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by intro j h1 h2; interval_cases j <;> norm_num)

theorem small (k : ℕ) (h0 : 0 < k) (hk : k ≤ 70) : ∃ p q : ℕ, ConsecPrimes p q ∧ q = p + 6 * k := by
  interval_cases k
  · exact ⟨_, _, w1, rfl⟩
  · exact ⟨_, _, w2, rfl⟩
  · exact ⟨_, _, w3, rfl⟩
  · exact ⟨_, _, w4, rfl⟩
  · exact ⟨_, _, w5, rfl⟩
  · exact ⟨_, _, w6, rfl⟩
  · exact ⟨_, _, w7, rfl⟩
  · exact ⟨_, _, w8, rfl⟩
  · exact ⟨_, _, w9, rfl⟩
  · exact ⟨_, _, w10, rfl⟩
  · exact ⟨_, _, w11, rfl⟩
  · exact ⟨_, _, w12, rfl⟩
  · exact ⟨_, _, w13, rfl⟩
  · exact ⟨_, _, w14, rfl⟩
  · exact ⟨_, _, w15, rfl⟩
  · exact ⟨_, _, w16, rfl⟩
  · exact ⟨_, _, w17, rfl⟩
  · exact ⟨_, _, w18, rfl⟩
  · exact ⟨_, _, w19, rfl⟩
  · exact ⟨_, _, w20, rfl⟩
  · exact ⟨_, _, w21, rfl⟩
  · exact ⟨_, _, w22, rfl⟩
  · exact ⟨_, _, w23, rfl⟩
  · exact ⟨_, _, w24, rfl⟩
  · exact ⟨_, _, w25, rfl⟩
  · exact ⟨_, _, w26, rfl⟩
  · exact ⟨_, _, w27, rfl⟩
  · exact ⟨_, _, w28, rfl⟩
  · exact ⟨_, _, w29, rfl⟩
  · exact ⟨_, _, w30, rfl⟩
  · exact ⟨_, _, w31, rfl⟩
  · exact ⟨_, _, w32, rfl⟩
  · exact ⟨_, _, w33, rfl⟩
  · exact ⟨_, _, w34, rfl⟩
  · exact ⟨_, _, w35, rfl⟩
  · exact ⟨_, _, w36, rfl⟩
  · exact ⟨_, _, w37, rfl⟩
  · exact ⟨_, _, w38, rfl⟩
  · exact ⟨_, _, w39, rfl⟩
  · exact ⟨_, _, w40, rfl⟩
  · exact ⟨_, _, w41, rfl⟩
  · exact ⟨_, _, w42, rfl⟩
  · exact ⟨_, _, w43, rfl⟩
  · exact ⟨_, _, w44, rfl⟩
  · exact ⟨_, _, w45, rfl⟩
  · exact ⟨_, _, w46, rfl⟩
  · exact ⟨_, _, w47, rfl⟩
  · exact ⟨_, _, w48, rfl⟩
  · exact ⟨_, _, w49, rfl⟩
  · exact ⟨_, _, w50, rfl⟩
  · exact ⟨_, _, w51, rfl⟩
  · exact ⟨_, _, w52, rfl⟩
  · exact ⟨_, _, w53, rfl⟩
  · exact ⟨_, _, w54, rfl⟩
  · exact ⟨_, _, w55, rfl⟩
  · exact ⟨_, _, w56, rfl⟩
  · exact ⟨_, _, w57, rfl⟩
  · exact ⟨_, _, w58, rfl⟩
  · exact ⟨_, _, w59, rfl⟩
  · exact ⟨_, _, w60, rfl⟩
  · exact ⟨_, _, w61, rfl⟩
  · exact ⟨_, _, w62, rfl⟩
  · exact ⟨_, _, w63, rfl⟩
  · exact ⟨_, _, w64, rfl⟩
  · exact ⟨_, _, w65, rfl⟩
  · exact ⟨_, _, w66, rfl⟩
  · exact ⟨_, _, w67, rfl⟩
  · exact ⟨_, _, w68, rfl⟩
  · exact ⟨_, _, w69, rfl⟩
  · exact ⟨_, _, w70, rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330853.main := by
  intro h1 h2
  ext g
  constructor
  · exact sub g
  · rintro ⟨h0, k, rfl⟩
    have hex : ∃ p q : ℕ, ConsecPrimes p q ∧ q = p + 6 * k := by
      by_cases hk : k ≤ 70
      · exact small k (by omega) hk
      · rcases Nat.even_or_odd k with he | ho
        · exact h1 k (by omega) he
        · exact h2 k (by omega) ho
    obtain ⟨p, q, hc, rfl⟩ := hex
    exact ⟨p, p + 6 * k, hc, by omega⟩

end OMA.R_oeis_a330853_R1
