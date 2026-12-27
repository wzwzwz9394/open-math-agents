import OMAReductions.R_oeis_a090257_R1_H2_R1
import Mathlib

open OMA.S_oeis_a090257

private lemma sInf_eq_of_mem_of_lt {S : Set ℕ} {a : ℕ}
    (ha : a ∈ S) (hmin : ∀ x < a, x ∉ S) : sInf S = a := by
  apply le_antisymm (Nat.sInf_le ha)
  by_contra! hlt
  exact hmin (sInf S) hlt (Nat.sInf_mem ⟨a, ha⟩)

private lemma not_prime_11 (m v : ℕ) (hv : 11 * 10 ^ (Nat.digits 10 m).length + m = v) (hnp : ¬ v.Prime) :
    ¬ (11 * 10 ^ (Nat.digits 10 m).length + m).Prime := by
  rwa [hv]

private lemma s2_fst : (s 2).1 = 1181 := by
  have hk :
      sInf {m : ℕ | 0 < m ∧ IsSquare m ∧ (11 * 10 ^ (Nat.digits 10 m).length + m).Prime} = 81 := by
    apply sInf_eq_of_mem_of_lt
    · refine ⟨by decide, ⟨9, by decide⟩, ?_⟩
      have hlen : (Nat.digits 10 81).length = 2 := by decide
      rw [hlen]; norm_num
    · rintro x hx ⟨hpos, ⟨r, rfl⟩, hp⟩
      have hr : r < 9 := by nlinarith
      rcases (by omega :
          r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · omega
      · exact not_prime_11 1 111 (by decide) (by norm_num) hp
      · exact not_prime_11 4 114 (by decide) (by norm_num) hp
      · exact not_prime_11 9 119 (by decide) (by norm_num) hp
      · exact not_prime_11 16 1116 (by decide) (by norm_num) hp
      · exact not_prime_11 25 1125 (by decide) (by norm_num) hp
      · exact not_prime_11 36 1136 (by decide) (by norm_num) hp
      · exact not_prime_11 49 1149 (by decide) (by norm_num) hp
      · exact not_prime_11 64 1164 (by decide) (by norm_num) hp
  dsimp only [s]
  rw [hk]
  decide

theorem OMA.solution : OMA.R_oeis_a090257_R1_H2_R1.H1 := by
  intro n hn1 hle
  rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
  · refine ⟨81, by decide, ⟨9, by decide⟩, ?_⟩
    have hlen : (Nat.digits 10 81).length = 2 := by decide
    change (11 * 10 ^ (Nat.digits 10 81).length + 81).Prime
    rw [hlen]; norm_num
  · refine ⟨729, by decide, ⟨27, by decide⟩, ?_⟩
    rw [s2_fst]
    have hlen : (Nat.digits 10 729).length = 3 := by decide
    rw [hlen]; norm_num
