import OMAReductions.R_oeis_a160026_R1_H2_R1
import Mathlib

private lemma fourth_pow_mod_30_of_prime_gt_five {p : ℕ} (hp : p.Prime) (hgt : 5 < p) :
    p ^ 4 % 30 = 1 := by
  have hnd2 : ¬ 2 ∣ p := fun hd =>
    absurd ((hp.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)) (by omega)
  have hnd3 : ¬ 3 ∣ p := fun hd =>
    absurd ((hp.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)) (by omega)
  have hnd5 : ¬ 5 ∣ p := fun hd =>
    absurd ((hp.eq_one_or_self_of_dvd 5 hd).resolve_left (by decide)) (by omega)
  have hm2 : p % 2 = 1 := by omega
  have hm3 : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hm5 : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
  have hp4_2 : p ^ 4 % 2 = 1 := by
    have hq : p = 2 * (p / 2) + 1 := by omega
    rw [hq]; ring_nf; omega
  have hp4_3 : p ^ 4 % 3 = 1 := by
    rcases hm3 with h | h <;>
      (have hq : p = 3 * (p / 3) + (p % 3) := (Nat.div_add_mod p 3).symm;
       rw [h] at hq; rw [hq]; ring_nf; omega)
  have hp4_5 : p ^ 4 % 5 = 1 := by
    rcases hm5 with h | h | h | h <;>
      (have hq : p = 5 * (p / 5) + (p % 5) := (Nat.div_add_mod p 5).symm;
       rw [h] at hq; rw [hq]; ring_nf; omega)
  omega

private lemma not_dvd_13_of_mod {p : ℕ} (h13 : p % 13 ∉ ({1, 5, 8, 12} : Finset ℕ)) :
    ¬ 13 ∣ p ^ 4 + 17 ^ 4 + 3 ^ 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h13
  have hr : p % 13 = 0 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 4 ∨ p % 13 = 6 ∨
      p % 13 = 7 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 11 := by omega
  have hmod : (p ^ 4 + 17 ^ 4 + 3 ^ 4) % 13 ≠ 0 := by
    rcases hr with h | h | h | h | h | h | h | h | h <;>
      (have hq : p = 13 * (p / 13) + (p % 13) := (Nat.div_add_mod p 13).symm;
       rw [h] at hq; rw [hq]; ring_nf; omega)
  intro hd
  omega

theorem OMA.solution : OMA.R_oeis_a160026_R1_H2_R1.H1 := by
  intro p hp hgt h13
  have hp4 := fourth_pow_mod_30_of_prime_gt_five hp hgt
  have hmod30 : (p ^ 4 + 17 ^ 4 + 3 ^ 4) % 30 = 23 := by omega
  refine ⟨hmod30, ?_⟩
  intro hsieve
  set N := p ^ 4 + 17 ^ 4 + 3 ^ 4
  by_contra hnp
  set q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by dsimp [N]; omega)
  have hqd : q ∣ N := Nat.minFac_dvd N
  have hqsq : q ^ 2 ≤ N := Nat.minFac_sq_le_self (by dsimp [N]; omega) hnp
  by_cases hq7 : 7 ≤ q
  · by_cases hq13 : q = 13
    · rw [hq13] at hqd
      exact not_dvd_13_of_mod h13 hqd
    · exact hsieve q hq hq7 hq13 hqsq hqd
  · have := hq.two_le
    dsimp [N] at hqd
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6) with h | h | h | h | h
    · rw [h] at hqd; omega
    · rw [h] at hqd; omega
    · rw [h] at hq; exact absurd hq (by norm_num)
    · rw [h] at hqd; omega
    · rw [h] at hq; exact absurd hq (by norm_num)
