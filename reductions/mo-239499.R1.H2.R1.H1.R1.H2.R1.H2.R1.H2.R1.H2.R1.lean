import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Aligned-sign tail of the same-branch semiprime case for MO 239499.

The branch cofactor `c` carries a primitive Gaussian quotient `(u, v)` with
`sigma * n * (u - v) - 2 * (u + v) = eps`.  Writing `x = u - v` this is the
same as the exact representation `8 * c = 4 * x ^ 2 + (sigma * n * x - eps) ^ 2`.
Composing it with `p * q = 4 + n ^ 2` by the Brahmagupta identity gives
`(x * (4 + n ^ 2) - n * sigma * eps) ^ 2 + 4 = 8 * B`, while the branch value
`B = 2 ^ m + eps * 2 ^ ((m + 1) / 2) + 1` satisfies
`8 * B = (2 ^ ((m + 3) / 2) + 2 * eps) ^ 2 + 4`.  So the two quantities agree up
to sign, and the minus sign is impossible: it forces `4 + n ^ 2` to divide `32`,
against `p * q ∣ 2 ^ (m + 1) - sigma * n`.  The scalar `x` is positive, so the
remaining cases are `x = 1` (H1) and `2 <= x` (H2).
-/

namespace OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem brahmagupta (N X Y s e : ℤ) (hs : s ^ 2 = 1) (he : e ^ 2 = 1)
    (hY : 2 * Y = s * N * X - e) :
    (X * (4 + N ^ 2) - N * s * e) ^ 2 + 4 = 4 * (4 + N ^ 2) * (X ^ 2 + Y ^ 2) := by
  have h4 : 4 * Y ^ 2 = (s * N * X - e) ^ 2 := by
    linear_combination (2 * Y + s * N * X - e) * hY
  linear_combination (N ^ 2 * e ^ 2 - (4 + N ^ 2) * X ^ 2 * N ^ 2) * hs - 4 * he
    - (4 + N ^ 2) * h4

/-- Aligned-sign tail with scalar `x = 1`. -/
def H1 : Prop := ∀ m p q n a b c : ℕ, ∀ ε σ x : ℤ,
  n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 247 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 →
  (8 * a * b * m + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  p * q = 4 + n ^ 2 →
  c % 8 = 5 → ¬ 25 ∣ c → (n - 1) ^ 2 + 4 ≤ 8 * c →
  (((ε = -1 ∧ (m % 8 = 3 ∨ m % 8 = 5)) ∨ (ε = 1 ∧ (m % 8 = 1 ∨ m % 8 = 7))) →
    5 ∣ c ∧ c % 40 = 5) →
  (((ε = -1 ∧ (m % 8 = 1 ∨ m % 8 = 7)) ∨ (ε = 1 ∧ (m % 8 = 3 ∨ m % 8 = 5))) →
    ¬ 5 ∣ c) →
  (m % 9 = 3 →
    ((ε = -1 ∧ (m % 24 = 9 ∨ m % 24 = 15)) ∨ (ε = 1 ∧ (m % 24 = 3 ∨ m % 24 = 21))) →
    13 ∣ c) →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  (ε = 1 ∨ ε = -1) → (σ = 1 ∨ σ = -1) →
  ((p : ℤ) * (q : ℤ) ∣ (2 : ℤ) ^ (m + 1) - σ * (n : ℤ)) →
  (∃ u v : ℤ, u ^ 2 + v ^ 2 = (c : ℤ) ∧ Int.gcd u v = 1 ∧
    σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε ∧ u - v = x) →
  8 * (c : ℤ) = 4 * x ^ 2 + (σ * (n : ℤ) * x - ε) ^ 2 →
  x * (4 + (n : ℤ) ^ 2) - (n : ℤ) * σ * ε = (2 : ℤ) ^ ((m + 3) / 2) + 2 * ε →
  x = 1 → False

/-- Aligned-sign tail with scalar `2 <= x`. -/
def H2 : Prop := ∀ m p q n a b c : ℕ, ∀ ε σ x : ℤ,
  n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 247 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 →
  (8 * a * b * m + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  p * q = 4 + n ^ 2 →
  c % 8 = 5 → ¬ 25 ∣ c → (n - 1) ^ 2 + 4 ≤ 8 * c →
  (((ε = -1 ∧ (m % 8 = 3 ∨ m % 8 = 5)) ∨ (ε = 1 ∧ (m % 8 = 1 ∨ m % 8 = 7))) →
    5 ∣ c ∧ c % 40 = 5) →
  (((ε = -1 ∧ (m % 8 = 1 ∨ m % 8 = 7)) ∨ (ε = 1 ∧ (m % 8 = 3 ∨ m % 8 = 5))) →
    ¬ 5 ∣ c) →
  (m % 9 = 3 →
    ((ε = -1 ∧ (m % 24 = 9 ∨ m % 24 = 15)) ∨ (ε = 1 ∧ (m % 24 = 3 ∨ m % 24 = 21))) →
    13 ∣ c) →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  (ε = 1 ∨ ε = -1) → (σ = 1 ∨ σ = -1) →
  ((p : ℤ) * (q : ℤ) ∣ (2 : ℤ) ^ (m + 1) - σ * (n : ℤ)) →
  (∃ u v : ℤ, u ^ 2 + v ^ 2 = (c : ℤ) ∧ Int.gcd u v = 1 ∧
    σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε ∧ u - v = x) →
  8 * (c : ℤ) = 4 * x ^ 2 + (σ * (n : ℤ) * x - ε) ^ 2 →
  x * (4 + (n : ℤ) ^ 2) - (n : ℤ) * σ * ε = (2 : ℤ) ^ ((m + 3) / 2) + 2 * ε →
  2 ≤ x → False

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hone htwo m p q n a b c B ε σ hn hm_odd hm9 hmr3 hm_mod9 hm247
    hp hq hp4 hq4 hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9
    hdioph hpell hsq_lb hBeps hBc hc8 hnot25 h5yes h5no h13yes hcpr hsig hdvd hgauss
    hbc hbB hmul
  obtain ⟨u, v, huv, hgcd, hlin⟩ := hgauss
  set t : ℕ := (m + 1) / 2 with ht
  have hεb : ε = 1 ∨ ε = -1 := by
    rcases hBeps with ⟨he, _⟩ | ⟨he, _⟩
    · exact Or.inr he
    · exact Or.inl he
  have hεsq : ε ^ 2 = 1 := by rcases hεb with he | he <;> rw [he] <;> norm_num
  have hσsq : σ ^ 2 = 1 := by rcases hsig with he | he <;> rw [he] <;> norm_num
  have hmulZ : (p : ℤ) * (q : ℤ) = 4 + (n : ℤ) ^ 2 := by exact_mod_cast hmul
  have hBprod : (B : ℤ) = (4 + (n : ℤ) ^ 2) * (c : ℤ) := by
    have h : ((p * q * c : ℕ) : ℤ) = ((B : ℕ) : ℤ) := by exact_mod_cast hBc
    push_cast at h
    rw [← h, hmulZ]
  have hms : 2 * (2 : ℤ) ^ m = ((2 : ℤ) ^ t) ^ 2 := by
    rw [← pow_mul, show t * 2 = m + 1 by omega, pow_succ]
    ring
  have hpow1 : (2 : ℤ) ^ (t + 1) = 2 * (2 : ℤ) ^ t := by rw [pow_succ]; ring
  have hBpow : 8 * (B : ℤ) = ((2 : ℤ) ^ (t + 1) + 2 * ε) ^ 2 + 4 := by
    rcases hBeps with ⟨he, hB⟩ | ⟨he, hB⟩
    · have hle : (2 : ℕ) ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hBn : (B : ℤ) = (2 : ℤ) ^ m - (2 : ℤ) ^ t + 1 := by
        rw [hB]; push_cast [hle]; ring
      rw [hBn, he, hpow1]
      linear_combination 4 * hms
    · have hBn : (B : ℤ) = (2 : ℤ) ^ m + (2 : ℤ) ^ t + 1 := by
        rw [hB]; push_cast; ring
      rw [hBn, he, hpow1]
      linear_combination 4 * hms
  have hY : 2 * (u + v) = σ * (n : ℤ) * (u - v) - ε := by linear_combination -hlin
  have hbrah := brahmagupta (n : ℤ) (u - v) (u + v) σ ε hσsq hεsq hY
  have h1 : 4 * (4 + (n : ℤ) ^ 2) * ((u - v) ^ 2 + (u + v) ^ 2) = 8 * (B : ℤ) := by
    rw [hBprod]
    linear_combination (8 * (4 + (n : ℤ) ^ 2)) * huv
  have hWZ : ((u - v) * (4 + (n : ℤ) ^ 2) - (n : ℤ) * σ * ε) ^ 2
      = ((2 : ℤ) ^ (t + 1) + 2 * ε) ^ 2 := by
    have hcomb := hbrah.trans h1
    rw [hBpow] at hcomb
    linarith
  have hcrep : 8 * (c : ℤ) = 4 * (u - v) ^ 2 + (σ * (n : ℤ) * (u - v) - ε) ^ 2 := by
    linear_combination (-8 : ℤ) * huv + (2 * (u + v) + σ * (n : ℤ) * (u - v) - ε) * hY
  have hdvdP : (4 + (n : ℤ) ^ 2) ∣ ((2 : ℤ) ^ t) ^ 2 - σ * (n : ℤ) := by
    have h2 : ((2 : ℤ) ^ t) ^ 2 = (2 : ℤ) ^ (m + 1) := by
      rw [← pow_mul]; congr 1; omega
    rw [h2, ← hmulZ]
    exact_mod_cast hdvd
  have hPpos : (0 : ℤ) < 4 + (n : ℤ) ^ 2 := by positivity
  have hsplit : (u - v) * (4 + (n : ℤ) ^ 2) - (n : ℤ) * σ * ε
        = (2 : ℤ) ^ (t + 1) + 2 * ε
      ∨ (u - v) * (4 + (n : ℤ) ^ 2) - (n : ℤ) * σ * ε
        = -((2 : ℤ) ^ (t + 1) + 2 * ε) := by
    have hz : ((u - v) * (4 + (n : ℤ) ^ 2) - (n : ℤ) * σ * ε
          - ((2 : ℤ) ^ (t + 1) + 2 * ε)) *
        ((u - v) * (4 + (n : ℤ) ^ 2) - (n : ℤ) * σ * ε
          + ((2 : ℤ) ^ (t + 1) + 2 * ε)) = 0 := by
      linear_combination hWZ
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hmexp : (m + 3) / 2 = t + 1 := by omega
  have hc5 : (5 : ℤ) ≤ (c : ℤ) := by
    have : 5 ≤ c := by omega
    exact_mod_cast this
  rcases hsplit with hgood | hbad
  · -- aligned sign: the derived scalar identity
    have h4n : (4 : ℕ) ≤ 2 ^ (t + 1) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ t + 1 by omega)
      simpa using h
    have h4z : (4 : ℤ) ≤ (2 : ℤ) ^ (t + 1) := by exact_mod_cast h4n
    have h2e : (-2 : ℤ) ≤ 2 * ε := by rcases hεb with he | he <;> rw [he] <;> norm_num
    have hZpos : (0 : ℤ) < (2 : ℤ) ^ (t + 1) + 2 * ε := by linarith
    have hZsq : ((2 : ℤ) ^ (t + 1) + 2 * ε) ^ 2 + 4 = 8 * ((4 + (n : ℤ) ^ 2) * (c : ℤ)) := by
      rw [← hBprod, ← hBpow]
    have hnZ : (n : ℤ) < (2 : ℤ) ^ (t + 1) + 2 * ε := by
      by_contra hcon
      push Not at hcon
      have hsq : ((2 : ℤ) ^ (t + 1) + 2 * ε) * ((2 : ℤ) ^ (t + 1) + 2 * ε)
          ≤ (n : ℤ) * (n : ℤ) := mul_self_le_mul_self (le_of_lt hZpos) hcon
      have hp1 : (0 : ℤ) ≤ ((c : ℤ) - 5) * (4 + (n : ℤ) ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      linarith [hsq, hp1, hZsq, sq_nonneg ((n : ℤ))]
    have hnse : -(n : ℤ) ≤ (n : ℤ) * σ * ε := by
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
      rcases hsig with hs | hs <;> rcases hεb with he | he <;>
        rw [hs, he] <;> linarith
    have hxpos : 1 ≤ u - v := by
      by_contra hcon
      push Not at hcon
      have hle0 : (u - v) * (4 + (n : ℤ) ^ 2) ≤ 0 * (4 + (n : ℤ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [zero_mul] at hle0
      linarith [hgood, hnZ, hnse, hle0]
    rcases eq_or_lt_of_le hxpos with hx1 | hx2
    · exact hone m p q n a b c ε σ (u - v) hn hm_odd hm9 hmr3 hm_mod9 hm247
        hp hq hp4 hq4 hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9
        hdioph hpell hsq_lb hmul hc8 hnot25 hbc h5yes h5no h13yes hcpr hεb hsig hdvd
        ⟨u, v, huv, hgcd, hlin, rfl⟩ hcrep (by rw [hmexp]; exact hgood) hx1.symm
    · exact htwo m p q n a b c ε σ (u - v) hn hm_odd hm9 hmr3 hm_mod9 hm247
        hp hq hp4 hq4 hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9
        hdioph hpell hsq_lb hmul hc8 hnot25 hbc h5yes h5no h13yes hcpr hεb hsig hdvd
        ⟨u, v, huv, hgcd, hlin, rfl⟩ hcrep (by rw [hmexp]; exact hgood) hx2
  · -- opposite sign is impossible
    exfalso
    rw [hpow1] at hbad
    have hd1 : (4 + (n : ℤ) ^ 2) ∣ 4 * ((2 : ℤ) ^ t) ^ 2 + 4 * (σ * (n : ℤ)) := by
      refine ⟨(u - v) ^ 2 * (4 + (n : ℤ) ^ 2)
        - 2 * ((n : ℤ) * σ * ε - 2 * ε) * (u - v) + 1, ?_⟩
      linear_combination ((n : ℤ) ^ 2 * ε ^ 2) * hσsq
        + ((n : ℤ) ^ 2 - 4 * (n : ℤ) * σ + 4) * hεsq
        + (2 * (2 : ℤ) ^ t - (u - v) * (4 + (n : ℤ) ^ 2) + (n : ℤ) * σ * ε - 2 * ε) * hbad
    have hd2 : (4 + (n : ℤ) ^ 2) ∣ 4 * ((2 : ℤ) ^ t) ^ 2 - 4 * (σ * (n : ℤ)) := by
      have h := hdvdP.mul_left 4
      have he : 4 * (((2 : ℤ) ^ t) ^ 2 - σ * (n : ℤ))
          = 4 * ((2 : ℤ) ^ t) ^ 2 - 4 * (σ * (n : ℤ)) := by ring
      rwa [he] at h
    have hA : (4 + (n : ℤ) ^ 2) ∣ 8 * (σ * (n : ℤ)) := by
      have h := dvd_sub hd1 hd2
      have he : 4 * ((2 : ℤ) ^ t) ^ 2 + 4 * (σ * (n : ℤ))
          - (4 * ((2 : ℤ) ^ t) ^ 2 - 4 * (σ * (n : ℤ))) = 8 * (σ * (n : ℤ)) := by ring
      rwa [he] at h
    have hA2 : (4 + (n : ℤ) ^ 2) ∣ 8 * (n : ℤ) := by
      have h := hA.mul_left σ
      have he : σ * (8 * (σ * (n : ℤ))) = 8 * (n : ℤ) := by
        linear_combination 8 * (n : ℤ) * hσsq
      rwa [he] at h
    have h32 : (4 + (n : ℤ) ^ 2) ∣ 32 := by
      have hx : (4 + (n : ℤ) ^ 2) ∣ 8 * (n : ℤ) * (n : ℤ) := hA2.mul_right _
      have hy : (4 + (n : ℤ) ^ 2) ∣ 8 * (4 + (n : ℤ) ^ 2) := (dvd_refl _).mul_left 8
      have h := dvd_sub hy hx
      have he : 8 * (4 + (n : ℤ) ^ 2) - 8 * (n : ℤ) * (n : ℤ) = 32 := by ring
      rwa [he] at h
    have hle : (4 : ℤ) + (n : ℤ) ^ 2 ≤ 32 := Int.le_of_dvd (by norm_num) h32
    have hnsq : ((n : ℤ)) ^ 2 ≤ 28 := by linarith
    have hnn : n ^ 2 ≤ 28 := by exact_mod_cast hnsq
    have hstep : 4 * 248 * 1 ≤ 4 * m * a := Nat.mul_le_mul (by omega) ha1
    have hpge : 993 ≤ p := by linarith [hstep]
    have hq993 : 993 ≤ q := le_trans hpge (le_of_lt hpltq)
    have hprod : 993 * 993 ≤ p * q := Nat.mul_le_mul hpge hq993
    have hfin : p * q = 4 + n ^ 2 := hmul
    linarith [hprod, hfin, hnn]

end OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
