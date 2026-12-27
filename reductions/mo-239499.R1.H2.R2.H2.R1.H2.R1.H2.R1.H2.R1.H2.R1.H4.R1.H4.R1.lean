import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

private theorem branch_dvd {m p q c : ℕ} {e : ℤ}
    (hm : m % 2 = 1) (he : e = -1 ∨ e = 1)
    (hB : (p * q : ℤ) * c =
      (2 : ℤ) ^ m + e * (2 : ℤ) ^ ((m + 1) / 2) + 1) :
    p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨
    p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 := by
  rcases he with rfl | rfl
  · left
    refine ⟨c, ?_⟩
    have hpow : (2 : ℕ) ^ ((m + 1) / 2) ≤ 2 ^ m :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    have h : ((2 ^ m - 2 ^ ((m + 1) / 2) + 1 : ℕ) : ℤ) = (p * q : ℤ) * c := by
      push_cast [Nat.cast_sub hpow]
      simpa [sub_eq_add_neg] using hB.symm
    exact_mod_cast h
  · right
    refine ⟨c, ?_⟩
    have h : ((2 ^ m + 2 ^ ((m + 1) / 2) + 1 : ℕ) : ℤ) = (p * q : ℤ) * c := by
      push_cast
      simpa using hB.symm
    exact_mod_cast h

private theorem divisor_congruence {m p q n r : ℕ} {e s d : ℤ}
    (hm : m % 2 = 1) (hr : r.Prime) (hrm : r ∣ m)
    (hp : p.Prime) (hq : q.Prime)
    (hmp : 4 * m ∣ p - 1) (hmq : 4 * m ∣ q - 1)
    (he : e = -1 ∨ e = 1) (hs : s = 1 ∨ s = -1)
    (hN : p * q = 4 + n ^ 2)
    (hquot : (p * q : ℤ) * d =
      2 * (2 : ℤ) ^ ((m + 1) / 2) + e * (s * (n : ℤ) + 2)) :
    let sign : ℤ := if r % 8 = 1 ∨ r % 8 = 7 then 1 else -1
    let A := 2 * sign * (2 : ℤ) ^ ((m / r + 1) / 2)
    (r : ℤ) ∣ (d - 2 * e - A) ^ 2 + 3 := by
  let _ : Fact r.Prime := ⟨hr⟩
  let u := m / r
  let Y : ZMod r := 2 ^ ((u + 1) / 2)
  have hmu : r * u = m := Nat.mul_div_cancel' hrm
  have hu : u % 2 = 1 := by
    have hh := hm
    rw [← hmu, Nat.mul_mod] at hh
    by_contra! h
    have hu0 : u % 2 = 0 := by omega
    simp [hu0] at hh
  have hr2 : r ≠ 2 := by
    intro h
    rw [h] at hrm
    omega
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hr.two_le
    omega
  have hrodd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have hdecomp : (m + 1) / 2 = r / 2 * u + (u + 1) / 2 := by
    have hru : r / 2 * 2 + 1 = r := by omega
    have hsplit := congrArg (fun a : ℕ => a * u) hru
    change (r / 2 * 2 + 1) * u = r * u at hsplit
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 u, ← Nat.mul_assoc, one_mul, hmu] at hsplit
    omega
  let sign : ℤ := if r % 8 = 1 ∨ r % 8 = 7 then 1 else -1
  have heuler : (2 : ZMod r) ^ (r / 2) = (sign : ZMod r) := by
    dsimp only [sign]
    by_cases hclass : r % 8 = 1 ∨ r % 8 = 7
    · rw [if_pos hclass, Int.cast_one]
      exact (ZMod.euler_criterion r h2).mp ((ZMod.exists_sq_eq_two_iff hr2).mpr hclass)
    · rw [if_neg hclass, Int.cast_neg, Int.cast_one]
      rcases ZMod.pow_div_two_eq_neg_one_or_one r h2 with h | h
      · exact (hclass ((ZMod.exists_sq_eq_two_iff hr2).mp ((ZMod.euler_criterion r h2).mpr h))).elim
      · exact h
  have hsignpow : (sign : ZMod r) ^ u = (sign : ZMod r) := by
    have huodd : Odd u := Nat.odd_iff.mpr hu
    dsimp only [sign]
    split_ifs <;> simp [huodd.neg_one_pow]
  have hXY : (2 : ZMod r) ^ ((m + 1) / 2) = (sign : ZMod r) * Y := by
    rw [hdecomp, pow_add, pow_mul, heuler, hsignpow]
  have hcast_one (a : ℕ) (ha : a.Prime) (h : 4 * m ∣ a - 1) : (a : ZMod r) = 1 := by
    have hdiv : r ∣ a - 1 := hrm.trans ((dvd_mul_left m 4).trans h)
    have hz := (ZMod.natCast_eq_zero_iff (a - 1) r).mpr hdiv
    push_cast [show 1 ≤ a by have := ha.two_le; omega] at hz
    exact sub_eq_zero.mp hz
  have hn : (n : ZMod r) ^ 2 = -3 := by
    have hz := congrArg (fun a : ℕ => (a : ZMod r)) hN
    push_cast at hz
    rw [hcast_one p hp hmp, hcast_one q hq hmq, one_mul] at hz
    linear_combination -hz
  have hqz := congrArg (fun a : ℤ => (a : ZMod r)) hquot
  push_cast at hqz
  rw [hcast_one p hp hmp, hcast_one q hq hmq, one_mul, one_mul] at hqz
  rw [hXY] at hqz
  have hes : ((e : ZMod r) * (s : ZMod r)) ^ 2 = 1 := by
    rcases he with h | h <;> rcases hs with g | g <;> simp [h, g]
  change (r : ℤ) ∣ (d - 2 * e - 2 * sign * (2 : ℤ) ^ ((u + 1) / 2)) ^ 2 + 3
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  change ((d : ZMod r) - 2 * (e : ZMod r) - 2 * (sign : ZMod r) * Y) ^ 2 + 3 = 0
  have hsub : (d : ZMod r) - 2 * (e : ZMod r) - 2 * (sign : ZMod r) * Y =
      ((e : ZMod r) * (s : ZMod r)) * (n : ZMod r) := by linear_combination hqz
  rw [hsub, mul_pow, hes, one_mul, hn]
  ring

private def Window (lo hi : ℕ) : Prop := ∀ m p q n : ℕ,
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  lo < m → m ≤ hi → p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

def H1 : Prop := Window 578 590
def H2 : Prop := Window 590 631
def H3 : Prop := Window 631 700

def H4 : Prop := ∀ m p q n c : ℕ, ∀ e s d : ℤ,
  n % 2 = 1 → m % 2 = 1 → ¬ 9 ∣ m →
  (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) → 700 < m →
  p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (e = -1 ∨ e = 1) → (s = 1 ∨ s = -1) →
  0 < d → d % 2 = 1 → (m.Prime → 39 ≤ d) →
  (p * q : ℤ) * c = (2 : ℤ) ^ m + e * (2 : ℤ) ^ ((m + 1) / 2) + 1 →
  (p * q : ℤ) * d = 2 * (2 : ℤ) ^ ((m + 1) / 2) + e * (s * n + 2) →
  (p * q : ℤ) ∣ (2 : ℤ) ^ (m + 1) - s * n →
  12 * (m : ℤ) ^ 2 * d ^ 2 ≤ c →
  c % 8 = 5 → ¬ 25 ∣ c →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  (∀ r : ℕ, r.Prime → r ∣ m →
    let sign : ℤ := if r % 8 = 1 ∨ r % 8 = 7 then 1 else -1
    let A := 2 * sign * (2 : ℤ) ^ ((m / r + 1) / 2)
    (r : ℤ) ∣ (d - 2 * e - A) ^ 2 + 3) →
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m p q n c e s d hn hm hm9 hmr hlo hp hq hpq hmod hmp hmq
    he hs hd hdodd hsmall hB hquot halign hlarge hc8 hc25 hcprime
  have hbranch := branch_dvd hm he hB
  by_cases h590 : m ≤ 590
  · exact h1 m p q n hm hm9 hmr hlo h590 hp hq hpq hmod hmp hmq hbranch
  by_cases h631 : m ≤ 631
  · exact h2 m p q n hm hm9 hmr (by omega) h631 hp hq hpq hmod hmp hmq hbranch
  by_cases h700 : m ≤ 700
  · exact h3 m p q n hm hm9 hmr (by omega) h700 hp hq hpq hmod hmp hmq hbranch
  intro hN
  exact h4 m p q n c e s d hn hm hm9 hmr (by omega) hp hq hpq hmod hmp hmq
    he hs hd hdodd hsmall hB hquot halign hlarge hc8 hc25 hcprime
    (fun r hr hrm => divisor_congruence hm hr hrm hp hq hmp hmq he hs hN hquot) hN

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
