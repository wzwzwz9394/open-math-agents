import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
The large valuation branch, split by the shift, with a cubic digit window.

Write `n = s + 2 * 3 ^ v * w` with `s = 2` or `s = 8`, `v` the shifted valuation and `w` the
`3`-free part. Then `2 ^ n = 2 ^ s + 3 ^ (v + 1) * t`, and the binomial expansion of
`(1 + 3 ^ (v + 1) * u) ^ w` to third order gives `t` modulo `3 ^ (3 * (v + 1))`. This is the
explicit function `shiftedCubic s v w`. The parent only reads `t` modulo `3 ^ (2 * (v + 1))`.

Here the valuation is at least `16`, and the free part is above `177000`, so every exponent in
this branch is above `2 + 2 * 3 ^ 16 * 177000`. The two shifts give the two hypotheses. In each,
the cubic window of `3 * (v + 1)` digits above position `v + 1` holds no digit `2`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

/-- The fourteen open classes modulo `162`. -/
private def classes : Finset ℕ :=
  {2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150}

/-- The shifted `3`-adic valuation around the exponent `s`. -/
private def val (s n : ℕ) : ℕ := padicValNat 3 ((n - s) / 2)

/-- The `3`-free part around the exponent `s`. -/
private def free (s n : ℕ) : ℕ := (n - s) / 2 / 3 ^ val s n

private def unitStep (v u : ℕ) : ℕ :=
  u + 3 ^ (v + 1) * u ^ 2 + 3 ^ (2 * v + 1) * u ^ 3

private def unitMod (m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | v + 1 => unitStep v (unitMod m v) % m

private theorem fourPowUnit (m v : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ v) = 1 + 3 ^ (v + 1) * u ∧ u ≡ unitMod m v [MOD m] := by
  induction v with
  | zero =>
    exact ⟨1, by norm_num, (Nat.mod_modEq _ _).symm⟩
  | succ v ih =>
    obtain ⟨u, hpow, hu⟩ := ih
    refine ⟨unitStep v u, ?_, ?_⟩
    · rw [pow_succ 3 v, pow_mul, hpow]
      unfold unitStep
      rw [show 2 * v + 1 = v + (v + 1) by omega, pow_add 3 v (v + 1)]
      simp only [pow_succ]
      ring
    · have hstep : unitStep v u ≡ unitStep v (unitMod m v) [MOD m] :=
        (hu.add ((Nat.ModEq.refl _).mul (hu.pow 2))).add
          ((Nat.ModEq.refl _).mul (hu.pow 3))
      exact hstep.trans (Nat.mod_modEq _ _).symm

/-- Third order binomial expansion with an explicit remainder. -/
private theorem expansion3 (a : ℕ) : ∀ w : ℕ,
    ∃ c, (1 + a) ^ w = 1 + a * w + a ^ 2 * w.choose 2 + a ^ 3 * w.choose 3 + a ^ 4 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := expansion3 a w
    refine ⟨w.choose 3 + c + a * c, ?_⟩
    rw [pow_succ, hc, Nat.choose_succ_succ, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- The quotient above the shifted valuation, computed modulo the cube of the scale. -/
private def shiftedCubic (s v w : ℕ) : ℕ :=
  let a := 3 ^ (v + 1)
  let u := unitMod (a ^ 3) v
  (2 ^ s * (u * w + a * u ^ 2 * w.choose 2 + a ^ 2 * u ^ 3 * w.choose 3)) % a ^ 3

theorem shiftedCubic_digit (s v w i : ℕ)
    (hs : 2 ^ s < 3 ^ (v + 1)) (hi : i < 3 * (v + 1))
    (hd : shiftedCubic s v w / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  let a : ℕ := 3 ^ (v + 1)
  obtain ⟨u, hu, hm⟩ := fourPowUnit (a ^ 3) v
  obtain ⟨c, hc⟩ := expansion3 (a * u) w
  let t := 2 ^ s * (u * w + a * u ^ 2 * w.choose 2 + a ^ 2 * u ^ 3 * w.choose 3 +
    a ^ 3 * (u ^ 4 * c))
  have hn : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s + a * t := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl, pow_mul, hu,
      show 3 ^ (v + 1) = a from rfl, hc]
    dsimp only [t]
    ring
  have hq : 2 ^ (s + 2 * (3 ^ v * w)) / a = t := by
    rw [hn, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add]
  have hmod : t % a ^ 3 = shiftedCubic s v w := by
    have ha : a ^ 3 * (u ^ 4 * c) ≡ 0 [MOD a ^ 3] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_right _ _
    have ht := ((hm.mul (Nat.ModEq.refl w)).add
      (((Nat.ModEq.refl a).mul (hm.pow 2)).mul (Nat.ModEq.refl (w.choose 2)))).add
      (((Nat.ModEq.refl (a ^ 2)).mul (hm.pow 3)).mul (Nat.ModEq.refl (w.choose 3)))
    have ht' := (Nat.ModEq.refl (2 ^ s)).mul (ht.add ha)
    simpa only [Nat.ModEq, shiftedCubic, a, t, add_zero] using ht'
  have ha3 : a ^ 3 = 3 ^ (3 * (v + 1)) := by dsimp only [a]; rw [← pow_mul, Nat.mul_comm]
  apply digitTwo (i := v + 1 + i)
  rw [pow_add 3 (v + 1) i, ← Nat.div_div_eq_div_mul, ← show a = 3 ^ (v + 1) from rfl, hq,
    digitModPow t (3 * (v + 1)) i hi, ← ha3, hmod]
  exact hd

/-- The conditions of the parent branch that both hypotheses keep. -/
private def Remaining (n : ℕ) : Prop :=
  2353220748 < n ∧ n % 162 ∈ classes ∧
    177000 < free 2 n ∧ 177000 < free 8 n ∧
    (∀ i < 48, 2 ^ n / 3 ^ i % 3 ≠ 2) ∧
    2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6) = 729 ∧
    (∀ i < 24, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 23)) / 3 ^ i % 3 ≠ 2)

/-- No digit `2` in the cubic window above the shifted valuation. -/
private def CubicClean (s n : ℕ) : Prop :=
  ∀ i < 3 * (val s n + 1), shiftedCubic s (val s n) (free s n) / 3 ^ i % 3 ≠ 2

/-- Shift `2`: the valuation of `(n - 2) / 2` is at least `16`. -/
def H1 : Prop :=
  ∀ n : ℕ, Remaining n → 16 ≤ val 2 n → CubicClean 2 n →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Shift `8`: the valuation of `(n - 8) / 2` is at least `16`. -/
def H2 : Prop :=
  ∀ n : ℕ, Remaining n → 16 ≤ val 8 n → CubicClean 8 n →
    2 ∈ Nat.digits 3 (2 ^ n)

private theorem cubicClean_of_no_two (s n : ℕ) (hs : s ≤ 8) (hn : s ≤ n)
    (heven : n % 2 = 0) (hseven : s % 2 = 0) (hv : 16 ≤ val s n)
    (hno : 2 ∉ Nat.digits 3 (2 ^ n)) : CubicClean s n := by
  intro i hi hd
  have hfac : 3 ^ val s n * free s n = (n - s) / 2 :=
    Nat.mul_div_cancel' pow_padicValNat_dvd
  have hdec : s + 2 * (3 ^ val s n * free s n) = n := by
    rw [hfac]
    omega
  have hm : 2 ^ s < 3 ^ (val s n + 1) := by
    calc
      2 ^ s ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hs
      _ < 3 ^ 17 := by decide
      _ ≤ 3 ^ (val s n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hno (hdec ▸ shiftedCubic_digit s (val s n) (free s n) i hm hi hd)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 n hr hv _ _
  have hr' : Remaining n := hr
  obtain ⟨hn, hc, -, -, -, -, -⟩ := hr'
  have hc' : n % 162 ∈ ({2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150} : Finset ℕ) :=
    hc
  have heven : n % 2 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
    omega
  by_contra hno
  rcases hv with hv | hv
  · exact hno (h1 n hr hv
      (cubicClean_of_no_two 2 n (by decide) (by omega) heven (by decide) hv hno))
  · exact hno (h2 n hr hv
      (cubicClean_of_no_two 8 n (by decide) (by omega) heven (by decide) hv hno))

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
