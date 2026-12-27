import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A prime pair for each even number from 10102 through 10700.
The low byte stores the smaller summand at 10102, the next byte at 10104, and so on. -/

private def leftPrime (i : ℕ) : ℕ :=
  (0xd07050305031f1311130d0b0d07050305030705030705030d0b110705030d07050305031f0d0b6d07050307050307050305031f070503171d1311170d0b11070503250705031d1d2b17171311110d0b0b07050303111d0d0b170705030d0b0b070503030d0b130705030b17070503130d0b0d0705030503030503611311130d0b0d0705030503031d5343171d1311170d0b110705031f070503172f1311290d0b290705030d0b17070503250d0b130705030705030503030b11070503130705030b0b070503030d0b1f07050311110d0b0b0705030305036d07050307050307050305034313113d0d0b490705030d0b2b07050313111f0d0b2b0705030d0b0d0705030503130705030705030503130705030b0b07050303070503171d1311170d0b110705030d0705030503 >>> (8 * i)) % 256

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem pairs : ∀ i : Fin 300,
    let m := 5051 + i.val
    let p := leftPrime i.val
    3 ≤ p ∧ p ≤ m ∧ (p = 3 ∨ p = 5 ∨ Nat.Coprime p 30) ∧
    Nat.Coprime (2 * m - p) 30 ∧ Nat.Coprime p p.sqrt.factorial ∧
    Nat.Coprime (2 * m - p) (2 * m - p).sqrt.factorial := by
  decide +kernel

private theorem noDivisor {p : ℕ} (hp : Nat.Coprime p p.sqrt.factorial)
    (r : ℕ) (_ : r.Prime)
    (hr7 : 7 ≤ r) (h : r ^ 2 ≤ p) : ¬ r ∣ p := by
  intro hd
  have hr : r ≤ p.sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using h)
  have hg := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) hr)
  rw [Nat.coprime_iff_gcd_eq_one.mp hp] at hg
  have := Nat.eq_one_of_dvd_one hg
  omega

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hl hu
  have h := pairs ⟨m - 5051, by omega⟩
  dsimp only at h
  rw [show 5051 + (m-5051) = m by omega] at h
  obtain ⟨ha, hb, hc, hd, hp, hq⟩ := h
  exact ⟨_, ha, hb, hc, hd, noDivisor hp, noDivisor hq⟩
