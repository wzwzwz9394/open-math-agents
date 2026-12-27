import OMAReductions.R_oeis_a185956_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem table (r : ℕ) (hr : r.Prime) (hu : r ≤ 300) (hl : 3 < r) :
    ∃ s : ℕ, r ≤ s ∧ s.Prime ∧ (r * s - 2).Prime := by
  have candidates : ∀ i : Fin 301, let n := i.val
      3 < n → n.Prime →
      n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13 ∨ n = 17 ∨ n = 19 ∨ n = 23 ∨ n = 29 ∨ n = 31 ∨ n = 37 ∨ n = 41 ∨ n = 43 ∨ n = 47 ∨ n = 53 ∨ n = 59 ∨ n = 61 ∨ n = 67 ∨ n = 71 ∨ n = 73 ∨ n = 79 ∨ n = 83 ∨ n = 89 ∨ n = 97 ∨ n = 101 ∨ n = 103 ∨ n = 107 ∨ n = 109 ∨ n = 113 ∨ n = 127 ∨ n = 131 ∨ n = 137 ∨ n = 139 ∨ n = 149 ∨ n = 151 ∨ n = 157 ∨ n = 163 ∨ n = 167 ∨ n = 173 ∨ n = 179 ∨ n = 181 ∨ n = 191 ∨ n = 193 ∨ n = 197 ∨ n = 199 ∨ n = 211 ∨ n = 223 ∨ n = 227 ∨ n = 229 ∨ n = 233 ∨ n = 239 ∨ n = 241 ∨ n = 251 ∨ n = 257 ∨ n = 263 ∨ n = 269 ∨ n = 271 ∨ n = 277 ∨ n = 281 ∨ n = 283 ∨ n = 293 := by
    decide +kernel
  rcases candidates ⟨r, by omega⟩ hl hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨5, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by decide, by norm_num, by norm_num⟩
  · exact ⟨43, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by decide, by norm_num, by norm_num⟩
  · exact ⟨71, by decide, by norm_num, by norm_num⟩
  · exact ⟨107, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by decide, by norm_num, by norm_num⟩
  · exact ⟨73, by decide, by norm_num, by norm_num⟩
  · exact ⟨71, by decide, by norm_num, by norm_num⟩
  · exact ⟨97, by decide, by norm_num, by norm_num⟩
  · exact ⟨109, by decide, by norm_num, by norm_num⟩
  · exact ⟨113, by decide, by norm_num, by norm_num⟩
  · exact ⟨89, by decide, by norm_num, by norm_num⟩
  · exact ⟨157, by decide, by norm_num, by norm_num⟩
  · exact ⟨113, by decide, by norm_num, by norm_num⟩
  · exact ⟨103, by decide, by norm_num, by norm_num⟩
  · exact ⟨107, by decide, by norm_num, by norm_num⟩
  · exact ⟨127, by decide, by norm_num, by norm_num⟩
  · exact ⟨167, by decide, by norm_num, by norm_num⟩
  · exact ⟨127, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by decide, by norm_num, by norm_num⟩
  · exact ⟨149, by decide, by norm_num, by norm_num⟩
  · exact ⟨139, by decide, by norm_num, by norm_num⟩
  · exact ⟨179, by decide, by norm_num, by norm_num⟩
  · exact ⟨163, by decide, by norm_num, by norm_num⟩
  · exact ⟨163, by decide, by norm_num, by norm_num⟩
  · exact ⟨181, by decide, by norm_num, by norm_num⟩
  · exact ⟨227, by decide, by norm_num, by norm_num⟩
  · exact ⟨173, by decide, by norm_num, by norm_num⟩
  · exact ⟨251, by decide, by norm_num, by norm_num⟩
  · exact ⟨199, by decide, by norm_num, by norm_num⟩
  · exact ⟨191, by decide, by norm_num, by norm_num⟩
  · exact ⟨223, by decide, by norm_num, by norm_num⟩
  · exact ⟨257, by decide, by norm_num, by norm_num⟩
  · exact ⟨229, by decide, by norm_num, by norm_num⟩
  · exact ⟨211, by decide, by norm_num, by norm_num⟩
  · exact ⟨223, by decide, by norm_num, by norm_num⟩
  · exact ⟨233, by decide, by norm_num, by norm_num⟩
  · exact ⟨271, by decide, by norm_num, by norm_num⟩
  · exact ⟨233, by decide, by norm_num, by norm_num⟩
  · exact ⟨239, by decide, by norm_num, by norm_num⟩
  · exact ⟨271, by decide, by norm_num, by norm_num⟩
  · exact ⟨281, by decide, by norm_num, by norm_num⟩
  · exact ⟨257, by decide, by norm_num, by norm_num⟩
  · exact ⟨443, by decide, by norm_num, by norm_num⟩
  · exact ⟨389, by decide, by norm_num, by norm_num⟩
  · exact ⟨373, by decide, by norm_num, by norm_num⟩
  · exact ⟨307, by decide, by norm_num, by norm_num⟩
  · exact ⟨353, by decide, by norm_num, by norm_num⟩
  · exact ⟨337, by decide, by norm_num, by norm_num⟩
  · exact ⟨293, by decide, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a185956_R1_H2_R1.H1 := by
  intro r hr hu hl
  obtain ⟨s, hle, hs, hx⟩ := table r hr hu hl
  have ht : 9 < r * s := by nlinarith
  have hm : r * s - 2 + 2 = r * s := by omega
  -- Every composite in this range has least prime divisor at most s.
  -- If this least prime divides r*s, it must be r (possibly equal to s).
  have small (n : ℕ) (hn : 1 < n) (hb : n ≤ r * s) (hc : ¬ n.Prime)
      (hd : n.minFac ∣ r * s) : n.minFac = r := by
    have hp := Nat.minFac_prime (n := n) (by omega)
    rcases hp.dvd_mul.mp hd with h|h
    · exact ((Nat.dvd_prime hr).mp h).resolve_left hp.ne_one
    · have he := ((Nat.dvd_prime hs).mp h).resolve_left hp.ne_one
      have hsqr := Nat.minFac_sq_le_self (by omega : 0 < n) hc
      rw [he, sq] at hsqr
      exact he.trans (le_antisymm (le_of_mul_le_mul_right (hsqr.trans hb) hs.pos) hle)
  have hc := Nat.not_prime_mul hr.ne_one hs.ne_one
  refine ⟨r*s-2, by omega, hx, by rw [hm]; exact hc, ?_, ?_⟩
  · rw [hm]
    exact small _ (by omega) (le_refl _) hc (Nat.minFac_dvd _)
  · intro y hy hlt _ hny hd
    rw [hm] at hd
    exact small _ (by omega) (by omega) hny hd
