import OMAReductions.R_oeis_a351902_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Verify one explicit representation per input, including a root of the
congruence and the two consecutive squares surrounding m. -/

private def Represented (n : ℕ) : Prop :=
  ∃ w d m : ℕ, 0 < w ∧ 0 < d ∧ 0 < m ∧ ¬ IsSquare m ∧
    (∃ k : ℤ, (m : ℤ) ∣ k^2+k-1) ∧ n = w^2 + 1 + d^2*m

private theorem certify (n w d m k r : ℕ)
    (h : 0 < w ∧ 0 < d ∧ 0 < m ∧ r*r < m ∧ m < (r+1)*(r+1) ∧
      (m : ℤ) ∣ (k:ℤ)^2+k-1 ∧ n = w^2+1+d^2*m := by decide +kernel) :
    Represented n := by
  obtain ⟨hw, hd, hm, hl, hu, hk, he⟩ := h
  refine ⟨w, d, m, hw, hd, hm, ?_, ⟨k, hk⟩, he⟩
  rintro ⟨s, hs⟩
  rcases le_or_gt s r with h | h
  · exact (not_le_of_gt hl) (hs.trans_le (Nat.mul_le_mul h h))
  · exact (not_le_of_gt hu) ((Nat.mul_le_mul h h).trans_eq hs.symm)

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a351902_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi hr
  obtain ⟨i, bound, hn⟩ : ∃ i : ℕ, i ≤ 36 ∧ n = 262151 + 8 * i :=
    ⟨n / 8 - 32768, by omega, by omega⟩
  subst n
  interval_cases i
  · exact certify 262151 507 1 5101 1676 71
  · exact certify 262159 497 1 15149 536 123
  · exact certify 262167 511 1 1045 337 32
  · exact certify 262175 495 1 17149 1598 130
  · exact certify 262183 511 1 1061 459 32
  · exact certify 262191 511 1 1069 275 32
  · exact certify 262199 507 1 5149 2151 71
  · exact certify 262207 499 1 13205 897 114
  · exact certify 262215 455 1 55189 1979 234
  · exact certify 262223 509 3 349 143 18
  · exact certify 262231 511 1 1109 406 33
  · exact certify 262239 507 1 5189 2437 72
  · exact certify 262247 465 1 46021 711 214
  · exact certify 262255 395 1 106229 2503 325
  · exact certify 262263 509 1 3181 1041 56
  · exact certify 262271 495 1 17245 1852 131
  · exact certify 262279 427 1 79949 1810 282
  · exact certify 262287 509 1 3205 362 56
  · exact certify 262295 507 1 5245 1772 72
  · exact certify 262303 511 1 1181 533 34
  · exact certify 262311 511 1 1189 34 34
  · exact certify 262319 507 1 5269 707 72
  · exact certify 262327 511 1 1205 292 34
  · exact certify 262335 505 1 7309 85 85
  · exact certify 262343 501 1 11341 106 106
  · exact certify 262351 511 1 1229 484 35
  · exact certify 262359 507 1 5309 1345 72
  · exact certify 262367 355 3 15149 536 123
  · exact certify 262375 505 1 7349 1601 85
  · exact certify 262383 509 1 3301 1370 57
  · exact certify 262391 477 1 34861 417 186
  · exact certify 262399 503 1 9389 539 96
  · exact certify 262407 505 1 7381 810 85
  · exact certify 262415 495 1 17389 2210 131
  · exact certify 262423 511 1 1301 267 36
  · exact certify 262431 507 1 5381 2364 73
  · exact certify 262439 193 3 25021 2762 158
