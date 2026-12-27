import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Reduction mo-239499.R1.H2.R2.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1
-- Credit: @bigdegenenergy

/-!
The parent core keeps two free signs: the Aurifeuillian sign `ε`, which selects
the factor `2 ^ m + ε * 2 ^ ((m + 1) / 2) + 1` of `2 ^ (2 * m) + 1`, and the
alignment sign `σ`, which fixes the orientation of the two quotient coordinates.
Those two signs never interact with each other, so the core splits into the four
sign branches.  Each branch also receives two facts that the parent data already
forces but does not state: the prime gap parameter `d` is at least three
(because `d` is odd and does not divide `a`), and the semiprime `p * q` is the
candidate `4 + n ^ 2` (Vieta, from the sum and product of the Fermat factors
`s` and `t`).
-/

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1

/-- The parent core with the Aurifeuillian sign `ε` and the alignment sign `σ`
fixed, enriched with `3 ≤ d` and with `p * q = 4 + n ^ 2`. -/
private def Body (ε σ : ℤ) : Prop := ∀ m a d s t c u v : ℕ,
  let b := a + d
  let p := 4 * m * a + 1
  let q := 4 * m * b + 1
  let n := t - s
  let X : ℤ := (2 : ℤ) ^ ((m + 1) / 2) + ε
  700 < m → m % 2 = 1 → ¬ 9 ∣ m →
  (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) →
  1 ≤ a → 0 < d → d % 2 = 1 → ¬ d ∣ a → 3 ≤ d → 6 ≤ a * b →
  27 ≤ s → s ≤ t → s + t = 4 * m * a + 2 * m * d + 1 →
  s * t = (m * d) ^ 2 + 1 → m ∣ s ^ 2 + 1 - s → p * q = 4 + n ^ 2 →
  n % 2 = 1 → p.Prime → q.Prime →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  (∀ z : ℕ, a * b = z ^ 2 → (16 * m - 15) * a < b) →
  (ε = -1 ∨ ε = 1) → (σ = 1 ∨ σ = -1) →
  c % 8 = 5 → ¬ 25 ∣ c → 1589 < c → 4 * m.minFac < c →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  53 ≤ v → v % 2 = 1 → v < 4 * u →
  16 * u ^ 2 + 1 = 8 * c + v ^ 2 → 4 * m ∣ v ^ 2 + 3 →
  X = ((p : ℤ) + q) * u - (m : ℤ) * d * v →
  2 * σ * n = ((p : ℤ) + q) * v - 16 * ((m : ℤ) * d) * u →
  (2 : ℤ) ^ m + ε * 2 ^ ((m + 1) / 2) + 1 = (c : ℤ) * (4 + (n : ℤ) ^ 2) →
  False

/-- Aurifeuillian sign `-1`, alignment sign `1`. -/
def H1 : Prop := Body (-1) 1

/-- Aurifeuillian sign `-1`, alignment sign `-1`. -/
def H2 : Prop := Body (-1) (-1)

/-- Aurifeuillian sign `1`, alignment sign `1`. -/
def H3 : Prop := Body 1 1

/-- Aurifeuillian sign `1`, alignment sign `-1`. -/
def H4 : Prop := Body 1 (-1)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 m a d s t c u v ε σ
  dsimp only
  intro hm700 hm2 hm9 hmr hm3 ha hd0 hdodd hnd hab6 hs27 hst hsum hprod hsm hnodd
    hp hq hop hoq hmod3 hmod9 hsquare hε hσ hc8 hc25 hc1589 hcmin hcr hv53 hvodd
    hvu huc hvm hlinX hlin hbranch
  have hd3 : 3 ≤ d := by
    have hd1 : d ≠ 1 := by
      rintro rfl
      exact hnd (one_dvd a)
    omega
  have hpq : (4 * m * a + 1) * (4 * m * (a + d) + 1) = 4 + (t - s) ^ 2 := by
    obtain ⟨e, rfl⟩ : ∃ e, t = s + e := ⟨t - s, by omega⟩
    have hts : s + e - s = e := by omega
    rw [hts]
    have hA : (s : ℤ) + ((s : ℤ) + (e : ℤ))
        = 4 * (m : ℤ) * a + 2 * (m : ℤ) * d + 1 := by exact_mod_cast hsum
    have hB : (s : ℤ) * ((s : ℤ) + (e : ℤ)) = ((m : ℤ) * d) ^ 2 + 1 := by
      exact_mod_cast hprod
    have hgoal : (4 * (m : ℤ) * a + 1) * (4 * (m : ℤ) * (a + d) + 1)
        = 4 + (e : ℤ) ^ 2 := by
      linear_combination
        (-(2 * (s : ℤ) + (e : ℤ) + 4 * (m : ℤ) * a + 2 * (m : ℤ) * d + 1)) * hA + 4 * hB
    exact_mod_cast hgoal
  rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl
  · exact h1 m a d s t c u v hm700 hm2 hm9 hmr hm3 ha hd0 hdodd hnd hd3 hab6 hs27 hst
      hsum hprod hsm hpq hnodd hp hq hop hoq hmod3 hmod9 hsquare (Or.inl rfl)
      (Or.inl rfl) hc8 hc25 hc1589 hcmin hcr hv53 hvodd hvu huc hvm hlinX hlin hbranch
  · exact h2 m a d s t c u v hm700 hm2 hm9 hmr hm3 ha hd0 hdodd hnd hd3 hab6 hs27 hst
      hsum hprod hsm hpq hnodd hp hq hop hoq hmod3 hmod9 hsquare (Or.inl rfl)
      (Or.inr rfl) hc8 hc25 hc1589 hcmin hcr hv53 hvodd hvu huc hvm hlinX hlin hbranch
  · exact h3 m a d s t c u v hm700 hm2 hm9 hmr hm3 ha hd0 hdodd hnd hd3 hab6 hs27 hst
      hsum hprod hsm hpq hnodd hp hq hop hoq hmod3 hmod9 hsquare (Or.inr rfl)
      (Or.inl rfl) hc8 hc25 hc1589 hcmin hcr hv53 hvodd hvu huc hvm hlinX hlin hbranch
  · exact h4 m a d s t c u v hm700 hm2 hm9 hmr hm3 ha hd0 hdodd hnd hd3 hab6 hs27 hst
      hsum hprod hsm hpq hnodd hp hq hop hoq hmod3 hmod9 hsquare (Or.inr rfl)
      (Or.inr rfl) hc8 hc25 hc1589 hcmin hcr hv53 hvodd hvu huc hvm hlinX hlin hbranch

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
