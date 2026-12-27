import OMAReductions.R_mo_509588_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_509588_R1_H1_R1

-- Exact prime support at unbounded cutoffs.
def H1 : Prop :=
  ∀ B : ℕ, ∃ k n : ℕ, B < k ∧ 0 < n ∧
    ∀ q : ℕ, q.Prime → (q ∣ n * (n + 1) ↔ q ≤ Nat.nth Nat.Prime k)

-- Existence of a prime that divides the current coefficient for the first time.
def H2 : Prop :=
  ∀ (d : ℤ) (a : Pell.Solution₁ d), Pell.IsFundamental a →
    ∀ j : ℕ, 2 < j → ∃ r : ℕ, r.Prime ∧ (r : ℤ) ∣ (a ^ j).y ∧
      ∀ i : ℕ, 0 < i → i < j → ¬ (r : ℤ) ∣ (a ^ i).y

-- The first vanishing index modulo a prime is bounded by the number of slopes.
def H3 : Prop :=
  ∀ (d : ℤ) (a : Pell.Solution₁ d) (j r : ℕ), r.Prime →
    (∀ i : ℕ, 0 < i → i < j → ¬ (r : ℤ) ∣ (a ^ i).y) → j ≤ r + 1

theorem main : H1 → H2 → H3 → OMA.R_mo_509588_R1.H1 := by
  intro hCutoffs hPrimitive hRank B
  obtain ⟨k, n, hk, hn, hs⟩ := hCutoffs B
  let p := Nat.nth Nat.Prime k
  have hp : 2 ≤ p := (Nat.prime_nth_prime k).two_le
  let m := n * (n + 1)
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨d, t, hdPos, ht, hdt, hd⟩ := Nat.sq_mul_squarefree_of_pos hm
  have hmdt : m = d * t ^ 2 := by simpa [mul_comm] using hdt.symm
  have hSupport : m.primeFactors = (primorial p).primeFactors := by
    ext r
    rw [Nat.mem_primeFactors_of_ne_zero hm.ne', Nat.mem_primeFactors_of_ne_zero
      (primorial_ne_zero p)]
    exact and_congr_right fun hr => (hs r hr).trans hr.dvd_primorial_iff.symm
  have hP : primorial p ∣ m := by
    rw [← Nat.prod_primeFactors_of_squarefree (squarefree_primorial p), ← hSupport]
    exact Nat.prod_primeFactors_dvd m
  have hUpper : m ∣ primorial p ^ m :=
    (Nat.dvd_pow_self_iff hm.ne' (primorial_ne_zero p)).mpr hSupport.le
  have hdP : d ∣ primorial p := by
    rw [← Nat.prod_primeFactors_of_squarefree hd]
    refine (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero p)).mpr ?_
    rw [← hSupport]
    exact Nat.primeFactors_mono ⟨t ^ 2, hmdt⟩ hm.ne'
  let x := 2 * n + 1
  have hEqI : (n : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * (t : ℤ) ^ 2 := by
    exact_mod_cast hmdt
  let b : Pell.Solution₁ (d : ℤ) :=
    Pell.Solution₁.mk (x : ℤ) (2 * (t : ℤ)) (by
      simp only [x, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      nlinarith only [hEqI])
  have hbx : 1 < b.x := by
    change 1 < (x : ℤ)
    dsimp [x]
    exact_mod_cast (show 1 < 2 * n + 1 by omega)
  have hby : 0 < b.y := by
    change 0 < 2 * (t : ℤ)
    positivity
  have hNotSquare := Pell.Solution₁.d_nonsquare_of_one_lt_x hbx
  have hdLarge : 1 < d := by
    by_contra! hsmall
    have hdOne : d = 1 := by omega
    apply hNotSquare
    refine ⟨1, ?_⟩
    simp [hdOne]
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hbx) hNotSquare
  obtain ⟨j, hj⟩ := ha.eq_pow_of_nonneg (lt_trans (by norm_num) hbx) hby.le
  have hjPos : 0 < j := by
    by_contra! hjz
    interval_cases j
    rw [pow_zero] at hj
    simp [hj] at hby
  have hjBound : j ≤ max 6 (p + 1) := by
    by_contra! hLarge
    have hgt : 2 < j := lt_of_le_of_lt (le_trans (by decide +kernel) (le_max_left 6 _)) hLarge
    obtain ⟨r, hr, hry, hEarlier⟩ := hPrimitive _ a ha j hgt
    have hRankBound := hRank _ a j r hr hEarlier
    rw [← hj] at hry
    change (r : ℤ) ∣ 2 * (t : ℤ) at hry
    have hrt : r ∣ 2 * t := by exact_mod_cast hry
    have hrp : r ≤ p := by
      rcases hr.dvd_mul.mp hrt with hTwo | hT
      · exact (Nat.le_of_dvd (by decide +kernel) hTwo).trans (by omega)
      · apply (hs r hr).mp
        change r ∣ m
        rw [hmdt, pow_two]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hT t) d
    omega
  refine ⟨k, hk, d, hdLarge, hdP, a, ha, j, hjPos, hjBound, x, t, ⟨n, rfl⟩, ht,
    ?_, ?_, hmdt ▸ hP, hmdt ▸ hUpper⟩
  · rw [← hj]
    rfl
  · rw [← hj]
    rfl

-- A Pell witness recovers the same cutoff in the prime support formulation.
theorem cutoffs_of_pell (h : OMA.R_mo_509588_R1.H1) : H1 := by
  intro B
  obtain ⟨k, hk, d, hd, _, a, _, j, _, _, x, t, ⟨n, hn⟩, ht,
    hx, hy, hLower, hUpper⟩ := h B
  have heq := (a ^ j).prop_x
  rw [hx, hy, hn] at heq
  push_cast at heq
  have hm : n * (n + 1) = d * t ^ 2 := by
    exact_mod_cast (show (n : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * (t : ℤ) ^ 2 by
      nlinarith only [heq])
  have hpos : 0 < n := by
    by_contra! hz
    have hdt : 0 < d * t ^ 2 := Nat.mul_pos (by omega) (pow_pos ht 2)
    simp [Nat.eq_zero_of_le_zero hz] at hm
    omega
  refine ⟨k, n, hk, hpos, ?_⟩
  intro q hq
  rw [hm, ← hq.dvd_primorial_iff]
  exact ⟨fun hqM => hq.dvd_of_dvd_pow (hqM.trans hUpper), fun hqP => hqP.trans hLower⟩

end OMA.R_mo_509588_R1_H1_R1
