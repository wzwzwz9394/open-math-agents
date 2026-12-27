import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-! Extend the bounded range and apply a quadratic digit test above large shifted valuations. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2 (digitTwo digitModPow)

private def classes : Finset ℕ :=
  {2, 8, 20, 24, 26, 56, 62, 72, 74, 78, 80, 96, 126, 150}

private def val (s n : ℕ) : ℕ := padicValNat 3 ((n - s) / 2)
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

private theorem expansion (a : ℕ) : ∀ w : ℕ,
    ∃ c, (1 + a) ^ w = 1 + a * w + a ^ 2 * w.choose 2 + a ^ 3 * c
  | 0 => ⟨0, by simp⟩
  | w + 1 => by
    obtain ⟨c, hc⟩ := expansion a w
    refine ⟨w.choose 2 + c + a * c, ?_⟩
    rw [pow_succ, hc, Nat.choose_succ_succ, Nat.choose_one_right]
    ring

/-- The quotient above the shifted valuation, computed modulo the square of the scale. -/
private def shiftedQuad (s v w : ℕ) : ℕ :=
  let a := 3 ^ (v + 1)
  let u := unitMod (a ^ 2) v
  (2 ^ s * (u * w + a * u ^ 2 * w.choose 2)) % a ^ 2

theorem shiftedQuad_digit (s v w i : ℕ)
    (hs : 2 ^ s < 3 ^ (v + 1)) (hi : i < 2 * (v + 1))
    (hd : shiftedQuad s v w / 3 ^ i % 3 = 2) :
    2 ∈ Nat.digits 3 (2 ^ (s + 2 * (3 ^ v * w))) := by
  let a : ℕ := 3 ^ (v + 1)
  obtain ⟨u, hu, hm⟩ := fourPowUnit (a ^ 2) v
  obtain ⟨c, hc⟩ := expansion (a * u) w
  let t := 2 ^ s * (u * w + a * u ^ 2 * w.choose 2 + a ^ 2 * (u ^ 3 * c))
  have hn : 2 ^ (s + 2 * (3 ^ v * w)) = 2 ^ s + a * t := by
    rw [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 from rfl, pow_mul, hu,
      show 3 ^ (v + 1) = a from rfl, hc]
    dsimp only [t]
    ring
  have hq : 2 ^ (s + 2 * (3 ^ v * w)) / a = t := by
    rw [hn, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hs, zero_add]
  have hmod : t % a ^ 2 = shiftedQuad s v w := by
    have ha : a ^ 2 * (u ^ 3 * c) ≡ 0 [MOD a ^ 2] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_right _ _
    have ht := (hm.mul (Nat.ModEq.refl w)).add
      (((Nat.ModEq.refl a).mul (hm.pow 2)).mul (Nat.ModEq.refl (w.choose 2)))
    have ht' := (Nat.ModEq.refl (2 ^ s)).mul (ht.add ha)
    simpa only [Nat.ModEq, shiftedQuad, a, t, add_zero] using ht'
  have ha2 : a ^ 2 = 3 ^ (2 * (v + 1)) := by dsimp only [a]; rw [← pow_mul, Nat.mul_comm]
  apply digitTwo (i := v + 1 + i)
  rw [pow_add 3 (v + 1) i, ← Nat.div_div_eq_div_mul, ← show a = 3 ^ (v + 1) from rfl, hq,
    digitModPow t (2 * (v + 1)) i hi, ← ha2, hmod]
  exact hd

/-- A bounded interval above the previous verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, 2324522934 < n → n ≤ 2353220748 → n % 162 ∈ classes →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Shared conditions for the two unbounded branches. -/
private def Remaining (n : ℕ) : Prop :=
  2353220748 < n ∧ n % 162 ∈ classes ∧
    177000 < free 2 n ∧ 177000 < free 8 n ∧
    (∀ i < 48, 2 ^ n / 3 ^ i % 3 ≠ 2) ∧
    2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 6) = 729 ∧
    (∀ i < 24, (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 23)) / 3 ^ i % 3 ≠ 2)

private def QuadClean (s n : ℕ) : Prop :=
  16 ≤ val s n → ∀ i < 2 * (val s n + 1),
    shiftedQuad s (val s n) (free s n) / 3 ^ i % 3 ≠ 2

/-- Both shifted valuations are below 16. The low 48 digits cover their quadratic windows. -/
def H2 : Prop :=
  ∀ n : ℕ, Remaining n → val 2 n < 16 → val 8 n < 16 →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- One shifted valuation is at least 16. Check twice its valuation scale above the shift. -/
def H3 : Prop :=
  ∀ n : ℕ, Remaining n → (16 ≤ val 2 n ∨ 16 ≤ val 8 n) → QuadClean 2 n → QuadClean 8 n →
    2 ∈ Nat.digits 3 (2 ^ n)

private theorem quadClean_of_no_two (s n : ℕ) (hs : s ≤ 8) (hn : s ≤ n)
    (heven : n % 2 = 0) (hseven : s % 2 = 0)
    (hno : 2 ∉ Nat.digits 3 (2 ^ n)) : QuadClean s n := by
  intro hv i hi hd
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
  exact hno (hdec ▸ shiftedQuad_digit s (val s n) (free s n) i hm hi hd)

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hBound hLow hHigh n hn hr
  dsimp only
  intro hw2 hw8 _ _ _ hpref _
  by_cases hb : n ≤ 2353220748
  · exact hBound n hn hb hr
  by_contra hno
  have heven : n % 2 = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    omega
  have htail (i : ℕ) (_ : i < 48) (hi : 2 ^ n / 3 ^ i % 3 = 2) : False :=
    hno (digitTwo hi)
  have htop (i : ℕ) (_ : i < 24)
      (hi : (2 ^ n / 3 ^ (Nat.log 3 (2 ^ n) - 23)) / 3 ^ i % 3 = 2) : False := by
    apply hno
    apply digitTwo (i := (Nat.log 3 (2 ^ n) - 23) + i)
    rw [pow_add, ← Nat.div_div_eq_div_mul]
    exact hi
  have hrem : Remaining n := ⟨by omega, hr, hw2, hw8, htail, hpref, htop⟩
  by_cases h : 16 ≤ val 2 n ∨ 16 ≤ val 8 n
  · exact hno (hHigh n hrem h
      (quadClean_of_no_two 2 n (by decide) (by omega) heven (by decide) hno)
      (quadClean_of_no_two 8 n (by decide) (by omega) heven (by decide) hno))
  · exact hno (hLow n hrem (by omega) (by omega))

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
