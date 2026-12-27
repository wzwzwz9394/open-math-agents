import OMAReductions.R_mo_214595_R1_H2_R3_H2_R1

import Mathlib

-- Credit: @bigdegenenergy

/-! Construct a periodic witness from a prime divisor and verify witness soundness. -/

namespace OMA.P_mo_214595_R1_H2_R3_H2_R1_H1

open OMA.R_mo_214595_R1_H2_R3_H2_R1

private theorem pow_congr_exponent {p m e f : ℕ}
    (cycle : 10 ^ m ≡ 1 [MOD p]) (residue : e ≡ f [MOD m]) :
    10 ^ e ≡ 10 ^ f [MOD p] := by
  have reduce (x : ℕ) : 10 ^ x ≡ 10 ^ (x % m) [MOD p] := by
    calc
      10 ^ x = 10 ^ (x % m) * (10 ^ m) ^ (x / m) := by
        rw [← pow_mul, ← pow_add, Nat.mod_add_div]
      _ ≡ 10 ^ (x % m) * 1 ^ (x / m) [MOD p] :=
        (Nat.ModEq.refl _).mul (cycle.pow _)
      _ = 10 ^ (x % m) := by simp
  change e % m = f % m at residue
  exact ((reduce e).trans (by rw [residue])).trans (reduce f).symm

private theorem inner_cycle {a s m e : ℕ} (seed : 2 ^ (3 + 6 * a) ≡ e [MOD m])
    (cycle : e * 2 ^ (6 * s) ≡ e [MOD m]) (j : ℕ) :
    2 ^ (3 + 6 * (a + s * j)) ≡ e [MOD m] := by
  induction j with
  | zero => simpa using seed
  | succ n ih =>
    have index : 3 + 6 * (a + s * (n + 1)) = (3 + 6 * (a + s * n)) + 6 * s := by ring
    rw [index, pow_add]
    exact (ih.mul (Nat.ModEq.refl _)).trans cycle

private def wideWitness (t : ℕ) : Prop :=
  ∃ p k a s m e : ℕ, 1000000000 ≤ p ∧ p < 2 ^ (3 + 6 * a) ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
    a ≤ t ∧ s ∣ t - a ∧ 0 < s ∧ s ≤ m ∧ e < m ∧ m < p ∧
    (10 ^ m ≡ 1 [MOD p]) ∧ (2 ^ (3 + 6 * a) ≡ e [MOD m]) ∧
    (e * 2 ^ (6 * s) ≡ e [MOD m]) ∧ (10 ^ e + k ≡ 0 [MOD p])

private theorem sound (t : ℕ) (h : wideWitness t) :
    ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬ (10 ^ 2 ^ (3 + 6 * t) + k).Prime := by
  obtain ⟨p, k, a, s, m, e, hp, hp', hk, hat, ⟨j, hj⟩, _, _, _, _, ho, hs, hc, hit⟩ := h
  have ht : t = a + s * j := by omega
  have d : p ∣ 10 ^ 2 ^ (3 + 6 * t) + k := by
    apply Nat.modEq_zero_iff_dvd.mp
    rw [ht]
    exact ((pow_congr_exponent ho (inner_cycle hs hc j)).add (Nat.ModEq.refl k)).trans hit
  have bound : 2 ^ (3 + 6 * a) ≤ 2 ^ (3 + 6 * t) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have big : 2 ^ (3 + 6 * t) < (10 : ℕ) ^ 2 ^ (3 + 6 * t) :=
    Nat.lt_pow_self (by decide)
  exact ⟨k, hk, Nat.not_prime_of_dvd_of_lt d (by omega)
    (lt_of_lt_of_le ((lt_of_lt_of_le hp' bound).trans big) (Nat.le_add_right _ _))⟩

private theorem fixed_exponent (m r : ℕ) (hm : 0 < m) (hsize : m ≤ 2 ^ r) :
    ∃ s : ℕ, 0 < s ∧ s ≤ m ∧
      (((2 ^ r) % m) * 2 ^ (6 * s) ≡ (2 ^ r) % m [MOD m]) := by
  let u := ordProj[2] m
  let d := ordCompl[2] m
  let e := 2 ^ r % m
  let s := d.totient
  have hd : 0 < d := Nat.ordCompl_pos 2 hm.ne'
  have hud : u.Coprime d := (Nat.coprime_ordCompl Nat.prime_two hm.ne').pow_left _
  have power_dvd : u ∣ 2 ^ r :=
    Nat.pow_dvd_pow 2 (Nat.factorization_le_of_le_pow hsize)
  have eu : u ∣ e := (Nat.dvd_mod_iff (Nat.ordProj_dvd m 2)).mpr power_dvd
  have cycleD : 2 ^ (6 * s) ≡ 1 [MOD d] := by
    rw [Nat.mul_comm 6, pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient
      (Nat.coprime_ordCompl Nat.prime_two hm.ne')).pow 6
  have cycleU : (e * 2 ^ (6 * s)) ≡ e [MOD u] := by
    have hu0 := Nat.modEq_zero_iff_dvd.mpr eu
    have h := hu0.mul_right (2 ^ (6 * s))
    rw [zero_mul] at h
    exact h.trans hu0.symm
  have cycle : (e * 2 ^ (6 * s)) ≡ e [MOD u * d] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hud).mp ⟨cycleU, ?_⟩
    simpa only [mul_one] using cycleD.mul_left e
  rw [show u * d = m from Nat.ordProj_mul_ordCompl_eq_self m 2] at cycle
  exact ⟨s, Nat.totient_pos.mpr hd, (Nat.totient_le d).trans (Nat.ordCompl_le m 2), cycle⟩

private def widePrimeDivisor (t : ℕ) : Prop :=
  ∃ p k : ℕ, 1000000000 ≤ p ∧ p < 2 ^ (3 + 6 * t) ∧ p.Prime ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧ p ∣ 10 ^ 2 ^ (3 + 6 * t) + k

private theorem complete (t : ℕ) (h : widePrimeDivisor t) : wideWitness t := by
  obtain ⟨p, k, hp, hpBound, prime, hk, hd⟩ := h
  let m := p - 1
  let r := 3 + 6 * t
  let e := 2 ^ r % m
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : m < p := by dsimp [m]; omega
  have cop : Nat.Coprime 10 p := prime.coprime_iff_not_dvd.mpr
    (fun h => (by omega : ¬ p ≤ 10) (Nat.le_of_dvd (by decide) h)) |>.symm
  have ord : 10 ^ m ≡ 1 [MOD p] := by
    simpa only [m, Nat.totient_prime prime] using Nat.ModEq.pow_totient cop
  have seed : 2 ^ r ≡ e [MOD m] := (Nat.mod_modEq _ _).symm
  obtain ⟨s, hs, hsm, cycle⟩ := fixed_exponent m r hm (le_of_lt (hm'.trans hpBound))
  have hit : 10 ^ e + k ≡ 0 [MOD p] :=
    ((pow_congr_exponent ord seed).symm.add_right k).trans hd.modEq_zero_nat
  exact ⟨p, k, t, s, m, e, hp, hpBound, hk, le_rfl, by simp, hs, hsm,
    Nat.mod_lt _ hm, hm', ord, seed, cycle, hit⟩

theorem verified : H1 := by
  intro t
  exact ⟨complete t, sound t⟩

end OMA.P_mo_214595_R1_H2_R3_H2_R1_H1

theorem OMA.solution : OMA.R_mo_214595_R1_H2_R3_H2_R1.H1 :=
  OMA.P_mo_214595_R1_H2_R3_H2_R1_H1.verified
