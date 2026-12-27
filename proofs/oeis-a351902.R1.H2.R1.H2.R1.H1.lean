import OMAReductions.R_oeis_a351902_R1_H2_R1_H2_R1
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
private theorem multipleOfFour (n : ℕ) (lo : 262144 ≤ n) (hi : n ≤ 262444)
    (hr : 4 ∣ n) : Represented n := by
  obtain ⟨i, bound, hn⟩ : ∃ i : ℕ, i ≤ 75 ∧ n = 262144 + 4 * i :=
    ⟨n / 4 - 65536, by omega, by omega⟩
  subst n
  interval_cases i
  · exact certify 262144 508 1 4079 622 63
  · exact certify 262148 486 1 25951 1031 161
  · exact certify 262152 500 1 12151 817 110
  · exact certify 262156 512 1 11 3 3
  · exact certify 262160 510 1 2059 150 45
  · exact certify 262164 512 1 19 4 4
  · exact certify 262168 506 1 6131 1210 78
  · exact certify 262172 510 1 2071 337 45
  · exact certify 262176 512 1 31 12 5
  · exact certify 262180 422 1 84095 2577 289
  · exact certify 262184 492 1 20119 1382 141
  · exact certify 262188 506 1 6151 2076 78
  · exact certify 262192 506 1 6155 2192 78
  · exact certify 262196 510 1 2095 817 45
  · exact certify 262200 512 1 55 7 7
  · exact certify 262204 512 1 59 25 7
  · exact certify 262208 504 1 8191 394 90
  · exact certify 262212 510 1 2111 1032 45
  · exact certify 262216 512 1 71 8 8
  · exact certify 262220 450 1 59719 810 244
  · exact certify 262224 512 1 79 29 8
  · exact certify 262228 506 1 6191 1482 78
  · exact certify 262232 510 1 2131 435 46
  · exact certify 262236 506 1 6199 2887 78
  · exact certify 262240 512 1 95 42 9
  · exact certify 262244 498 1 14239 1890 119
  · exact certify 262248 506 1 6211 2624 78
  · exact certify 262252 500 1 12251 247 110
  · exact certify 262256 510 1 2155 952 46
  · exact certify 262260 508 1 4195 497 64
  · exact certify 262264 502 1 10259 441 101
  · exact certify 262268 354 1 136951 827 370
  · exact certify 262272 496 1 16255 127 127
  · exact certify 262276 512 1 131 11 11
  · exact certify 262280 510 1 2179 658 46
  · exact certify 262284 512 1 139 63 11
  · exact certify 262288 274 1 187211 967 432
  · exact certify 262292 506 3 695 202 26
  · exact certify 262296 512 1 151 27 12
  · exact certify 262300 512 1 155 12 12
  · exact certify 262304 498 1 14299 918 119
  · exact certify 262308 506 1 6271 2296 79
  · exact certify 262312 484 1 28055 167 167
  · exact certify 262316 498 1 14311 267 119
  · exact certify 262320 480 1 31919 1795 178
  · exact certify 262324 512 1 179 74 13
  · exact certify 262328 504 1 8311 2361 91
  · exact certify 262332 506 1 6295 2482 79
  · exact certify 262336 512 1 191 88 13
  · exact certify 262340 510 1 2239 520 47
  · exact certify 262344 512 1 199 61 14
  · exact certify 262348 506 1 6311 2191 79
  · exact certify 262352 510 1 2251 255 47
  · exact certify 262356 512 1 211 32 14
  · exact certify 262360 508 1 4295 582 65
  · exact certify 262364 502 3 1151 558 33
  · exact certify 262368 486 1 26171 1263 161
  · exact certify 262372 500 1 12371 1592 111
  · exact certify 262376 492 1 20311 793 142
  · exact certify 262380 490 1 22279 1146 149
  · exact certify 262384 512 1 239 15 15
  · exact certify 262388 504 1 8371 91 91
  · exact certify 262392 510 1 2291 266 47
  · exact certify 262396 512 1 251 117 15
  · exact certify 262400 510 1 2299 641 47
  · exact certify 262404 508 1 4339 1838 65
  · exact certify 262408 494 1 18371 1823 135
  · exact certify 262412 510 1 2311 107 48
  · exact certify 262416 512 1 271 16 16
  · exact certify 262420 470 1 41519 1134 203
  · exact certify 262424 498 1 14419 1615 120
  · exact certify 262428 434 1 74071 2090 272
  · exact certify 262432 506 1 6395 3157 79
  · exact certify 262436 504 1 8419 1418 91
  · exact certify 262440 512 1 295 92 17
  · exact certify 262444 508 1 4379 933 66

theorem OMA.solution : OMA.R_oeis_a351902_R1_H2_R1_H2_R1.H1 := by
  rintro n lo hi ⟨a, b, h⟩
  apply multipleOfFour n lo hi
  rw [h]
  exact dvd_mul_of_dvd_left (dvd_pow_self 4 (Nat.succ_ne_zero a)) _
