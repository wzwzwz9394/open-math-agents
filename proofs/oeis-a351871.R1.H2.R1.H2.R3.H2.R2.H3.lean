import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2

-- Step oeis-a351871.R1.H2.R1.H2.R3.H2.R2.H3: hypothesis H3 of reduction oeis-a351871.R1.H2.R1.H2.R3.H2.R2
-- Credit: @amp2600
-- H3 := ∀ (b v : ℕ → ℕ), 3 ≤ 3 → 0 < 3 →     (∀ i ≤ 3 + 1, 0 < b i) → ¬ (Odd (b 0) ∧ Odd (b 1)) →     b 3 = b 0 + v 0 → b 4 = b 1 + v 1 → v 3 = v 0 → v 4 = v 1 →     (∀ i ≤ 3 + 1, Even (v i)) →     (b 1).gcd (b 2) = 1 →     (∀ i < 3, let g := (b i).gcd (b (i + 1))       g * b (i + 2) = g^2 + b i + b (i + 1) ∧       g * v (i + 2) = v i + v (i + 1) ∧       ∀ k ≤ 1 + ((b i : ℤ) * v (i + 1) - (b (i + 1) : ℤ) * v i).natAbs,         (b i + k * v i).gcd (b (i + 1) + k * v (i + 1)) = g) →     v 0 = 0

open Finset

-- Rotate the unit phase to the front as in the period-three discussion
-- of @LiamQuatrevaux in #381043. Only one shifted divisibility is needed.
private lemma slopes (x y z u v w g h : ℕ)
    (hz : z = 1 + x + y) (hw : w = u + v)
    (hg : g * u = v + w) (hh : h * v = w + u)
    (ha : g * (x + u) = g ^ 2 + y + z)
    (hb : h * (y + v) = h ^ 2 + z + (x + u)) (hd : g ∣ v) :
    w = 0 := by
  by_contra hne
  have hu : 0 < u := by
    by_contra! h
    rw [show u = 0 by omega, mul_zero] at hg
    omega
  have hv : 0 < v := by
    by_contra! h
    rw [show v = 0 by omega, mul_zero] at hh
    omega
  have hgl : 2 ≤ g := by
    by_contra! h
    have := Nat.mul_le_mul_right u (show g ≤ 1 by omega)
    omega
  have hhl : 2 ≤ h := by
    by_contra! hh'
    have := Nat.mul_le_mul_right v (show h ≤ 1 by omega)
    omega
  have hg' : g ≤ 5 := by
    by_contra! h'
    have := Nat.mul_le_mul_right u (show 6 ≤ g by omega)
    have := Nat.mul_le_mul_right v hhl
    omega
  have hh' : h ≤ 5 := by
    by_contra! h'
    have := Nat.mul_le_mul_right v (show 6 ≤ h by omega)
    have := Nat.mul_le_mul_right u hgl
    omega
  interval_cases g <;> interval_cases h <;> norm_num at * <;> omega

theorem OMA.solution : OMA.R_oeis_a351871_R1_H2_R1_H2_R3_H2_R2.H3 := by
  intro b v _ _ _ _ hb3 hb4 hv3 hv4 _ hu hr
  obtain ⟨a0,c0,_⟩ := hr 0 (by decide)
  obtain ⟨a1,c1,_⟩ := hr 1 (by decide)
  obtain ⟨a2,c2,d2⟩ := hr 2 (by decide)
  norm_num at a0 c0
  norm_num [hu, hv3] at a1 c1
  norm_num [hv3,hv4] at c2
  norm_num [hb4] at a2
  refine slopes (b 1) (b 2) (b 3) (v 1) (v 2) (v 0)
    ((b 2).gcd (b 3)) ((b 0).gcd (b 1)) ?_ c1 c2 c0 a2 ?_ ?_
  · exact a1
  · rw [Nat.mul_add, a0, c0, hb3]
    omega
  · have hs := d2 1 (by omega)
    norm_num at hs
    have hd := Nat.gcd_dvd_left (b 2 + v 2) (b 3 + v 3)
    rw [hs] at hd
    exact (Nat.dvd_add_right (Nat.gcd_dvd_left (b 2) (b 3))).mp hd
