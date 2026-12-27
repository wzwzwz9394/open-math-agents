import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA_a000043_H1

private def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | k + 1, m =>
    let x := powMod b k m
    (x * x * b) % m

private lemma powMod_eq (b k m : ℕ) : powMod b k m = b ^ (2 ^ k - 1) % m := by
  induction k with
  | zero => simp [powMod]
  | succ k ih =>
    simp only [powMod, ih]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + (2 ^ k - 1) + 1 := by omega
    rw [hexp, pow_add, pow_add, pow_one]
    simp [Nat.mul_mod]

private lemma sq_powMod_eq (b p : ℕ) (hp : 1 ≤ p) :
    (powMod b (p - 1) (2 ^ p - 1) * powMod b (p - 1) (2 ^ p - 1)) % (2 ^ p - 1) =
    b ^ (2 ^ p - 2) % (2 ^ p - 1) := by
  rw [powMod_eq]
  have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have hexp : 2 ^ p - 2 = (2 ^ (p - 1) - 1) + (2 ^ (p - 1) - 1) := by omega
  rw [hexp, pow_add]
  simp [Nat.mul_mod]

private def candidates : List (ℕ × ℕ) :=
  [(101, 25), (109, 27), (113, 7), (137, 17), (149, 37), (157, 39),
   (173, 43), (181, 45), (193, 3), (197, 49), (229, 57), (233, 29),
   (241, 15), (269, 67), (277, 69), (281, 35), (293, 73)]

set_option maxRecDepth 8000 in
private lemma candidates_fail :
    ∀ x ∈ candidates,
      (powMod x.2 (x.1 - 1) (2 ^ x.1 - 1) * powMod x.2 (x.1 - 1) (2 ^ x.1 - 1)) % (2 ^ x.1 - 1) ≠ 1 := by
  decide

private lemma odd_part_unique (n a u a' u' : ℕ) (hu : Odd u) (hu' : Odd u')
    (h1 : n = 2 ^ a * u) (h2 : n = 2 ^ a' * u') : u = u' := by
  have heq : 2 ^ a * u = 2 ^ a' * u' := h1.symm.trans h2
  have hnu : ¬ 2 ∣ u := by
    rcases hu with ⟨k, rfl⟩; omega
  have hnu' : ¬ 2 ∣ u' := by
    rcases hu' with ⟨k, rfl⟩; omega
  by_contra hne
  rcases lt_trichotomy a a' with hlt | rfl | hgt
  · have hdiv : 2 ∣ u := by
      have hsub : 2 ^ a * u = 2 ^ a * (2 ^ (a' - a) * u') := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]; exact heq
      have hu_eq : u = 2 ^ (a' - a) * u' := Nat.eq_of_mul_eq_mul_left (by positivity) hsub
      rw [hu_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u'
    exact hnu hdiv
  · exact hne (Nat.eq_of_mul_eq_mul_left (by positivity) heq)
  · have hdiv : 2 ∣ u' := by
      have hsub : 2 ^ a' * (2 ^ (a - a') * u) = 2 ^ a' * u' := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]; exact heq
      have hu'_eq : u' = 2 ^ (a - a') * u := (Nat.eq_of_mul_eq_mul_left (by positivity) hsub).symm
      rw [hu'_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u
    exact hnu' hdiv

set_option maxRecDepth 4000 in
private lemma prime_mem_list (p : ℕ) (hp : p.Prime) (h1 : 101 ≤ p) (h2 : p ≤ 300) (h4 : p % 4 = 1) :
    p ∈ [101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293] := by
  have hdec : ∀ k ∈ List.range 50,
      let n := 101 + 4 * k
      n ∉ [101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293] →
      ∃ d ∈ List.range 18, 2 ≤ d ∧ d < n ∧ n % d = 0 := by decide
  by_contra hnot
  have hk : (p - 101) / 4 ∈ List.range 50 := List.mem_range.mpr (by omega)
  have hpeq : 101 + 4 * ((p - 101) / 4) = p := by omega
  have hnot' : 101 + 4 * ((p - 101) / 4) ∉ [101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293] := by
    rwa [hpeq]
  obtain ⟨d, _, hd2, hdn, hdvd⟩ := hdec ((p - 101) / 4) hk hnot'
  rw [hpeq] at hdn hdvd
  have hdiv : d ∣ p := Nat.dvd_of_mod_eq_zero hdvd
  rcases hp.eq_one_or_self_of_dvd d hdiv with rfl | rfl <;> omega

end OMA_a000043_H1

open OMA_a000043_H1 in
theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p a u hp300 hp h101 h4 ha hu hu3 hdecomp _ hmod _
  exfalso
  have hmem := prime_mem_list p hp h101 hp300 h4
  have hMgt : 1 < 2 ^ p - 1 := by
    have : 4 ≤ 2 ^ p := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hmod1 : u ^ (2 ^ p - 2) % (2 ^ p - 1) = 1 := by
    rw [Nat.ModEq] at hmod
    rw [hmod, Nat.mod_eq_of_lt hMgt]
  have hpow1 : (powMod u (p - 1) (2 ^ p - 1) * powMod u (p - 1) (2 ^ p - 1)) % (2 ^ p - 1) = 1 := by
    rw [sq_powMod_eq u p (by omega), hmod1]
  have hcase : (p, u) ∈ candidates := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : u = 25 := odd_part_unique 100 a u 2 25 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 27 := odd_part_unique 108 a u 2 27 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 7 := odd_part_unique 112 a u 4 7 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 17 := odd_part_unique 136 a u 3 17 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 37 := odd_part_unique 148 a u 2 37 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 39 := odd_part_unique 156 a u 2 39 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 43 := odd_part_unique 172 a u 2 43 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 45 := odd_part_unique 180 a u 2 45 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 3 := odd_part_unique 192 a u 6 3 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 49 := odd_part_unique 196 a u 2 49 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 57 := odd_part_unique 228 a u 2 57 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 29 := odd_part_unique 232 a u 3 29 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 15 := odd_part_unique 240 a u 4 15 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 1 := odd_part_unique 256 a u 8 1 hu (by decide) hdecomp (by norm_num); omega
    · have : u = 67 := odd_part_unique 268 a u 2 67 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 69 := odd_part_unique 276 a u 2 69 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 35 := odd_part_unique 280 a u 3 35 hu (by decide) hdecomp (by norm_num); subst this; decide
    · have : u = 73 := odd_part_unique 292 a u 2 73 hu (by decide) hdecomp (by norm_num); subst this; decide
  exact candidates_fail (p, u) hcase hpow1
