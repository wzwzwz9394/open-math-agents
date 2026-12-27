import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R3

-- Step oeis-a351871.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction oeis-a351871.R1.H2.R1.H2.R3
-- Credit: @bdolan02
-- Source: https://oeis.org/A351871 (Robert Gerbicz's conjecture, stated by Sudharsan Rajendiran).
-- Reduction by @LiamQuatrevaux. The same assertion on the R2 branch is also
-- addressed by @LiamQuatrevaux in https://github.com/lefttosolve2/open-math-agents/pull/379970.
-- Here a monotone weighted sum and two contracting differences suffice.
-- The argument works for any multipliers at least two, without assumptions
-- about their behavior on translated pairs.

private theorem flat_cycle {P : ℕ} (f : ℕ → ℕ) (wrap : f P = f 0)
    (down : ∀ i < P, f (i + 1) ≤ f i) : ∀ i ≤ P, f i = f 0 := by
  have bound {i j : ℕ} (h : i ≤ j) (hj : j ≤ P) : f j ≤ f i := by
    induction h with
    | refl => exact le_rfl
    | @step j _ ih => exact (down j hj).trans (ih (by omega))
  intro i hi
  exact le_antisymm (bound (Nat.zero_le i) hi) (wrap ▸ bound hi le_rfl)

private theorem collapse {P : ℕ} (hP : 0 < P) (d : ℕ → ℕ)
    (wrap : d P = d 0) (step : ∀ i < P, d i = 2 * d (i + 1)) : d 0 = 0 := by
  have h := flat_cycle d wrap (fun i hi => by have := step i hi; omega) 1 hP
  have h0 : d 0 = 2 * d 1 := step 0 hP
  omega

private theorem no_positive_drift {P : ℕ} (b v g : ℕ → ℕ) (hP : 0 < P)
    (hb : b P = b 0 + v 0) (hb' : b (P + 1) = b 1 + v 1)
    (hv : v P = v 0) (hv' : v (P + 1) = v 1)
    (ge : ∀ i < P, 2 ≤ g i)
    (base : ∀ i < P, g i * b (i+1+1) = g i ^ 2 + b i + b (i+1))
    (speed : ∀ i < P, g i * v (i+1+1) = v i + v (i+1)) : v 0 = 0 := by
  by_contra nz
  -- The loss in this sum at step i is (g i - 2) * v (i + 2).
  let w (i : ℕ) := v i + 2 * v (i+1)
  have uniform : ∀ i ≤ P, w i = w 0 := by
    apply flat_cycle w (by simp [w, hv, hv'])
    intro i hi
    have h := Nat.mul_le_mul_right (v (i+1+1)) (ge i hi)
    rw [speed i hi] at h
    dsimp [w]
    omega
  have avg (i : ℕ) (hi : i < P) : 2 * v (i+1+1) = v i + v (i+1) := by
    have h := (uniform i hi.le).trans (uniform (i+1) hi).symm
    dsimp [w] at h
    omega
  have two (i : ℕ) (hi : i < P) : g i = 2 := by
    have pos : 0 < v (i+1+1) := by
      have h := uniform i hi.le
      dsimp [w] at h
      have := avg i hi
      omega
    exact Nat.eq_of_mul_eq_mul_right pos ((speed i hi).trans (avg i hi).symm)
  -- Cyclic first differences of v decay by a factor of two.
  have equal : v 0 = v 1 := by
    apply Nat.eq_of_dist_eq_zero
    apply collapse hP (fun i => Nat.dist (v i) (v (i+1))) (by simp [hv, hv'])
    intro i hi
    have := avg i hi
    simp only [Nat.dist]
    omega
  -- The differences of b have the same contraction after centering at 4/3.
  -- A periodic difference would have to equal that nonintegral value.
  let d (i : ℕ) := Nat.dist (3 * b (i+1)) (3 * b i + 4)
  have wrap : d P = d 0 := by
    dsimp [d, Nat.dist]
    omega
  have step (i : ℕ) (hi : i < P) : d i = 2 * d (i+1) := by
    have h := base i hi
    rw [two i hi] at h
    norm_num at h
    dsimp [d, Nat.dist]
    omega
  have h := collapse hP d wrap step
  dsimp [d, Nat.dist] at h
  omega

theorem OMA.solution : OMA.R_oeis_a351871_R1_H2_R1_H2_R3.H1 := by
  intro P b v _ hP pos _ hb hb' hv hv' _ even step
  apply no_positive_drift b v (fun i => (b i).gcd (b (i+1))) hP hb hb' hv hv'
  · intro i hi
    have h := Nat.gcd_pos_of_pos_left (b (i+1)) (pos i (by omega))
    obtain ⟨k, hk⟩ := even i hi
    omega
  · exact fun i hi => (step i hi).1
  · exact fun i hi => (step i hi).2.1
