import OMAReductions.R_oeis_a077085_R2
import Mathlib

-- Credit: @jmillertasirio
open ArithmeticFunction OMA.S_oeis_a077085

private def total (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total p n + p^n

private theorem total_eq (p n : ℕ) : (∑ i ∈ Finset.range n, p^i) = total p n := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [Finset.sum_range_succ, ih, total]

private def Value (n s t : ℕ) : Prop := sigma 1 n = s ∧ n.totient = t

private theorem val1 : Value 1 1 1 := by simp [Value]

private theorem extend (p j m a b : ℕ) {n s t : ℕ} (h : Value n s t)
    (check : p.Prime ∧ (p^(j+1)).Coprime n ∧ p^(j+1)*n = m ∧
        total p (j+2)*s = a ∧ p^j*(p-1)*t = b) : Value m a b := by
  obtain ⟨hp, hc, rfl, rfl, rfl⟩ := check
  unfold Value
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply_prime_pow hp,
      total_eq, Nat.totient_mul hc, Nat.totient_prime_pow_succ hp, h.1, h.2]
  exact ⟨rfl, rfl⟩

private theorem prev {x y s t u z k : ℕ} (hx : Value x s t) (hy : Value y u z)
    (e : s + t = y) (h : f^[k] z = 12960) : f^[k + 1] x = 12960 := by
  have hop : f x = z := by rw [f, hx.1, hx.2, e, hy.2]
  rw [Function.iterate_succ_apply, hop, h]

private theorem endPt : f^[0] 12960 = 12960 := rfl

private theorem val89 : Value 89 90 88 :=
  extend 89 0 89 90 88 val1 (by decide +kernel)
private theorem val267 : Value 267 360 176 :=
  extend 3 0 267 360 176 val89 (by decide +kernel)
private theorem val534 : Value 534 1080 176 :=
  extend 2 0 534 1080 176 val267 (by decide +kernel)
private theorem val157 : Value 157 158 156 :=
  extend 157 0 157 158 156 val1 (by decide +kernel)
private theorem val1256 : Value 1256 2370 624 :=
  extend 2 2 1256 2370 624 val157 (by decide +kernel)
private theorem val13 : Value 13 14 12 :=
  extend 13 0 13 14 12 val1 (by decide +kernel)
private theorem val39 : Value 39 56 24 :=
  extend 3 0 39 56 24 val13 (by decide +kernel)
private theorem val624 : Value 624 1736 192 :=
  extend 2 3 624 1736 192 val39 (by decide +kernel)
private theorem val241 : Value 241 242 240 :=
  extend 241 0 241 242 240 val1 (by decide +kernel)
private theorem val1928 : Value 1928 3630 960 :=
  extend 2 2 1928 3630 960 val241 (by decide +kernel)
private theorem val5 : Value 5 6 4 :=
  extend 5 0 5 6 4 val1 (by decide +kernel)
private theorem val15 : Value 15 24 8 :=
  extend 3 0 15 24 8 val5 (by decide +kernel)
private theorem val960 : Value 960 3048 256 :=
  extend 2 5 960 3048 256 val15 (by decide +kernel)
private theorem val59 : Value 59 60 58 :=
  extend 59 0 59 60 58 val1 (by decide +kernel)
private theorem val413 : Value 413 480 348 :=
  extend 7 0 413 480 348 val59 (by decide +kernel)
private theorem val3304 : Value 3304 7200 1392 :=
  extend 2 2 3304 7200 1392 val413 (by decide +kernel)
private theorem val29 : Value 29 30 28 :=
  extend 29 0 29 30 28 val1 (by decide +kernel)
private theorem val87 : Value 87 120 56 :=
  extend 3 0 87 120 56 val29 (by decide +kernel)
private theorem val1392 : Value 1392 3720 448 :=
  extend 2 3 1392 3720 448 val87 (by decide +kernel)
private theorem val521 : Value 521 522 520 :=
  extend 521 0 521 522 520 val1 (by decide +kernel)
private theorem val4168 : Value 4168 7830 2080 :=
  extend 2 2 4168 7830 2080 val521 (by decide +kernel)
private theorem val65 : Value 65 84 48 :=
  extend 5 0 65 84 48 val13 (by decide +kernel)
private theorem val2080 : Value 2080 5292 768 :=
  extend 2 4 2080 5292 768 val65 (by decide +kernel)
private theorem val101 : Value 101 102 100 :=
  extend 101 0 101 102 100 val1 (by decide +kernel)
private theorem val505 : Value 505 612 400 :=
  extend 5 0 505 612 400 val101 (by decide +kernel)
private theorem val1515 : Value 1515 2448 800 :=
  extend 3 0 1515 2448 800 val505 (by decide +kernel)
private theorem val6060 : Value 6060 17136 1600 :=
  extend 2 1 6060 17136 1600 val1515 (by decide +kernel)
private theorem val25 : Value 25 31 20 :=
  extend 5 1 25 31 20 val1 (by decide +kernel)
private theorem val1600 : Value 1600 3937 640 :=
  extend 2 5 1600 3937 640 val25 (by decide +kernel)
private theorem val199 : Value 199 200 198 :=
  extend 199 0 199 200 198 val1 (by decide +kernel)
private theorem val4577 : Value 4577 4800 4356 :=
  extend 23 0 4577 4800 4356 val199 (by decide +kernel)
private theorem val121 : Value 121 133 110 :=
  extend 11 1 121 133 110 val1 (by decide +kernel)
private theorem val1089 : Value 1089 1729 660 :=
  extend 3 1 1089 1729 660 val121 (by decide +kernel)
private theorem val4356 : Value 4356 12103 1320 :=
  extend 2 1 4356 12103 1320 val1089 (by decide +kernel)
private theorem val433 : Value 433 434 432 :=
  extend 433 0 433 434 432 val1 (by decide +kernel)
private theorem val13423 : Value 13423 13888 12960 :=
  extend 31 0 13423 13888 12960 val433 (by decide +kernel)
private theorem reach4356 : f^[1] 4356 = 12960 :=
  prev val4356 val13423 rfl endPt
private theorem reach1600 : f^[2] 1600 = 12960 :=
  prev val1600 val4577 rfl reach4356
private theorem reach2080 : f^[3] 2080 = 12960 :=
  prev val2080 val6060 rfl reach1600
private theorem reach1392 : f^[4] 1392 = 12960 :=
  prev val1392 val4168 rfl reach2080
private theorem reach960 : f^[5] 960 = 12960 :=
  prev val960 val3304 rfl reach1392
private theorem reach624 : f^[6] 624 = 12960 :=
  prev val624 val1928 rfl reach960
private theorem reach534 : f^[7] 534 = 12960 :=
  prev val534 val1256 rfl reach624
private theorem val139 : Value 139 140 138 :=
  extend 139 0 139 140 138 val1 (by decide +kernel)
private theorem val556 : Value 556 980 276 :=
  extend 2 1 556 980 276 val139 (by decide +kernel)
private theorem reach556 : f^[7] 556 = 12960 :=
  prev val556 val1256 rfl reach624
private theorem val557 : Value 557 558 556 :=
  extend 557 0 557 558 556 val1 (by decide +kernel)
private theorem val1114 : Value 1114 1674 556 :=
  extend 2 0 1114 1674 556 val557 (by decide +kernel)
private theorem reach557 : f^[8] 557 = 12960 :=
  prev val557 val1114 rfl reach556
private theorem val145 : Value 145 180 112 :=
  extend 5 0 145 180 112 val29 (by decide +kernel)
private theorem val580 : Value 580 1260 224 :=
  extend 2 1 580 1260 224 val145 (by decide +kernel)
private theorem val53 : Value 53 54 52 :=
  extend 53 0 53 54 52 val1 (by decide +kernel)
private theorem val371 : Value 371 432 312 :=
  extend 7 0 371 432 312 val53 (by decide +kernel)
private theorem val1484 : Value 1484 3024 624 :=
  extend 2 1 1484 3024 624 val371 (by decide +kernel)
private theorem reach580 : f^[7] 580 = 12960 :=
  prev val580 val1484 rfl reach624
private theorem val351 : Value 351 560 216 :=
  extend 3 2 351 560 216 val13 (by decide +kernel)
private theorem val702 : Value 702 1680 216 :=
  extend 2 0 702 1680 216 val351 (by decide +kernel)
private theorem val79 : Value 79 80 78 :=
  extend 79 0 79 80 78 val1 (by decide +kernel)
private theorem val237 : Value 237 320 156 :=
  extend 3 0 237 320 156 val79 (by decide +kernel)
private theorem val1896 : Value 1896 4800 624 :=
  extend 2 2 1896 4800 624 val237 (by decide +kernel)
private theorem reach702 : f^[7] 702 = 12960 :=
  prev val702 val1896 rfl reach624
private theorem val71 : Value 71 72 70 :=
  extend 71 0 71 72 70 val1 (by decide +kernel)
private theorem val355 : Value 355 432 280 :=
  extend 5 0 355 432 280 val71 (by decide +kernel)
private theorem val710 : Value 710 1296 280 :=
  extend 2 0 710 1296 280 val355 (by decide +kernel)
private theorem val197 : Value 197 198 196 :=
  extend 197 0 197 198 196 val1 (by decide +kernel)
private theorem val1576 : Value 1576 2970 784 :=
  extend 2 2 1576 2970 784 val197 (by decide +kernel)
private theorem val49 : Value 49 57 42 :=
  extend 7 1 49 57 42 val1 (by decide +kernel)
private theorem val784 : Value 784 1767 336 :=
  extend 2 3 784 1767 336 val49 (by decide +kernel)
private theorem val701 : Value 701 702 700 :=
  extend 701 0 701 702 700 val1 (by decide +kernel)
private theorem val2103 : Value 2103 2808 1400 :=
  extend 3 0 2103 2808 1400 val701 (by decide +kernel)
private theorem val7 : Value 7 8 6 :=
  extend 7 0 7 8 6 val1 (by decide +kernel)
private theorem val175 : Value 175 248 120 :=
  extend 5 1 175 248 120 val7 (by decide +kernel)
private theorem val1400 : Value 1400 3720 480 :=
  extend 2 2 1400 3720 480 val175 (by decide +kernel)
private theorem val525 : Value 525 992 240 :=
  extend 3 0 525 992 240 val175 (by decide +kernel)
private theorem val4200 : Value 4200 14880 960 :=
  extend 2 2 4200 14880 960 val525 (by decide +kernel)
private theorem reach1400 : f^[6] 1400 = 12960 :=
  prev val1400 val4200 rfl reach960
private theorem reach784 : f^[7] 784 = 12960 :=
  prev val784 val2103 rfl reach1400
private theorem reach710 : f^[8] 710 = 12960 :=
  prev val710 val1576 rfl reach784
private theorem val41 : Value 41 42 40 :=
  extend 41 0 41 42 40 val1 (by decide +kernel)
private theorem val369 : Value 369 546 240 :=
  extend 3 1 369 546 240 val41 (by decide +kernel)
private theorem val738 : Value 738 1638 240 :=
  extend 2 0 738 1638 240 val369 (by decide +kernel)
private theorem val313 : Value 313 314 312 :=
  extend 313 0 313 314 312 val1 (by decide +kernel)
private theorem val939 : Value 939 1256 624 :=
  extend 3 0 939 1256 624 val313 (by decide +kernel)
private theorem val1878 : Value 1878 3768 624 :=
  extend 2 0 1878 3768 624 val939 (by decide +kernel)
private theorem reach738 : f^[7] 738 = 12960 :=
  prev val738 val1878 rfl reach624
private theorem val739 : Value 739 740 738 :=
  extend 739 0 739 740 738 val1 (by decide +kernel)
private theorem val1478 : Value 1478 2220 738 :=
  extend 2 0 1478 2220 738 val739 (by decide +kernel)
private theorem reach739 : f^[8] 739 = 12960 :=
  prev val739 val1478 rfl reach738
private theorem val37 : Value 37 38 36 :=
  extend 37 0 37 38 36 val1 (by decide +kernel)
private theorem val185 : Value 185 228 144 :=
  extend 5 0 185 228 144 val37 (by decide +kernel)
private theorem val740 : Value 740 1596 288 :=
  extend 2 1 740 1596 288 val185 (by decide +kernel)
private theorem val471 : Value 471 632 312 :=
  extend 3 0 471 632 312 val157 (by decide +kernel)
private theorem val1884 : Value 1884 4424 624 :=
  extend 2 1 1884 4424 624 val471 (by decide +kernel)
private theorem reach740 : f^[7] 740 = 12960 :=
  prev val740 val1884 rfl reach624
private theorem val17 : Value 17 18 16 :=
  extend 17 0 17 18 16 val1 (by decide +kernel)
private theorem val187 : Value 187 216 160 :=
  extend 11 0 187 216 160 val17 (by decide +kernel)
private theorem val748 : Value 748 1512 320 :=
  extend 2 1 748 1512 320 val187 (by decide +kernel)
private theorem val229 : Value 229 230 228 :=
  extend 229 0 229 230 228 val1 (by decide +kernel)
private theorem val1832 : Value 1832 3450 912 :=
  extend 2 2 1832 3450 912 val229 (by decide +kernel)
private theorem val19 : Value 19 20 18 :=
  extend 19 0 19 20 18 val1 (by decide +kernel)
private theorem val57 : Value 57 80 36 :=
  extend 3 0 57 80 36 val19 (by decide +kernel)
private theorem val912 : Value 912 2480 288 :=
  extend 2 3 912 2480 288 val57 (by decide +kernel)
private theorem val173 : Value 173 174 172 :=
  extend 173 0 173 174 172 val1 (by decide +kernel)
private theorem val2768 : Value 2768 5394 1376 :=
  extend 2 3 2768 5394 1376 val173 (by decide +kernel)
private theorem val43 : Value 43 44 42 :=
  extend 43 0 43 44 42 val1 (by decide +kernel)
private theorem val1376 : Value 1376 2772 672 :=
  extend 2 4 1376 2772 672 val43 (by decide +kernel)
private theorem val287 : Value 287 336 240 :=
  extend 7 0 287 336 240 val41 (by decide +kernel)
private theorem val861 : Value 861 1344 480 :=
  extend 3 0 861 1344 480 val287 (by decide +kernel)
private theorem val3444 : Value 3444 9408 960 :=
  extend 2 1 3444 9408 960 val861 (by decide +kernel)
private theorem reach1376 : f^[6] 1376 = 12960 :=
  prev val1376 val3444 rfl reach960
private theorem reach912 : f^[7] 912 = 12960 :=
  prev val912 val2768 rfl reach1376
private theorem reach748 : f^[8] 748 = 12960 :=
  prev val748 val1832 rfl reach912
private theorem val263 : Value 263 264 262 :=
  extend 263 0 263 264 262 val1 (by decide +kernel)
private theorem val789 : Value 789 1056 524 :=
  extend 3 0 789 1056 524 val263 (by decide +kernel)
private theorem val395 : Value 395 480 312 :=
  extend 5 0 395 480 312 val79 (by decide +kernel)
private theorem val1580 : Value 1580 3360 624 :=
  extend 2 1 1580 3360 624 val395 (by decide +kernel)
private theorem reach789 : f^[7] 789 = 12960 :=
  prev val789 val1580 rfl reach624
private theorem val137 : Value 137 138 136 :=
  extend 137 0 137 138 136 val1 (by decide +kernel)
private theorem val411 : Value 411 552 272 :=
  extend 3 0 411 552 272 val137 (by decide +kernel)
private theorem val822 : Value 822 1656 272 :=
  extend 2 0 822 1656 272 val411 (by decide +kernel)
private theorem reach822 : f^[6] 822 = 12960 :=
  prev val822 val1928 rfl reach960
private theorem val823 : Value 823 824 822 :=
  extend 823 0 823 824 822 val1 (by decide +kernel)
private theorem val1646 : Value 1646 2472 822 :=
  extend 2 0 1646 2472 822 val823 (by decide +kernel)
private theorem reach823 : f^[7] 823 = 12960 :=
  prev val823 val1646 rfl reach822
private theorem val841 : Value 841 871 812 :=
  extend 29 1 841 871 812 val1 (by decide +kernel)
private theorem val1683 : Value 1683 2808 960 :=
  extend 3 1 1683 2808 960 val187 (by decide +kernel)
private theorem reach841 : f^[6] 841 = 12960 :=
  prev val841 val1683 rfl reach960
private theorem val213 : Value 213 288 140 :=
  extend 3 0 213 288 140 val71 (by decide +kernel)
private theorem val852 : Value 852 2016 280 :=
  extend 2 1 852 2016 280 val213 (by decide +kernel)
private theorem val2296 : Value 2296 5040 960 :=
  extend 2 2 2296 5040 960 val287 (by decide +kernel)
private theorem reach852 : f^[6] 852 = 12960 :=
  prev val852 val2296 rfl reach960
private theorem val853 : Value 853 854 852 :=
  extend 853 0 853 854 852 val1 (by decide +kernel)
private theorem val1706 : Value 1706 2562 852 :=
  extend 2 0 1706 2562 852 val853 (by decide +kernel)
private theorem reach853 : f^[7] 853 = 12960 :=
  prev val853 val1706 rfl reach852
private theorem val225 : Value 225 403 120 :=
  extend 3 1 225 403 120 val25 (by decide +kernel)
private theorem val900 : Value 900 2821 240 :=
  extend 2 1 900 2821 240 val225 (by decide +kernel)
set_option maxRecDepth 8000 in
private theorem val3061 : Value 3061 3062 3060 :=
  extend 3061 0 3061 3062 3060 val1 (by decide +kernel)
private theorem val85 : Value 85 108 64 :=
  extend 5 0 85 108 64 val17 (by decide +kernel)
private theorem val765 : Value 765 1404 384 :=
  extend 3 1 765 1404 384 val85 (by decide +kernel)
private theorem val3060 : Value 3060 9828 768 :=
  extend 2 1 3060 9828 768 val765 (by decide +kernel)
private theorem val883 : Value 883 884 882 :=
  extend 883 0 883 884 882 val1 (by decide +kernel)
private theorem val2649 : Value 2649 3536 1764 :=
  extend 3 0 2649 3536 1764 val883 (by decide +kernel)
private theorem val10596 : Value 10596 24752 3528 :=
  extend 2 1 10596 24752 3528 val2649 (by decide +kernel)
private theorem val441 : Value 441 741 252 :=
  extend 3 1 441 741 252 val49 (by decide +kernel)
private theorem val3528 : Value 3528 11115 1008 :=
  extend 2 2 3528 11115 1008 val441 (by decide +kernel)
private theorem val449 : Value 449 450 448 :=
  extend 449 0 449 450 448 val1 (by decide +kernel)
private theorem val12123 : Value 12123 18000 8064 :=
  extend 3 2 12123 18000 8064 val449 (by decide +kernel)
private theorem val63 : Value 63 104 36 :=
  extend 3 1 63 104 36 val7 (by decide +kernel)
private theorem val8064 : Value 8064 26520 2304 :=
  extend 2 6 8064 26520 2304 val63 (by decide +kernel)
private theorem val1201 : Value 1201 1202 1200 :=
  extend 1201 0 1201 1202 1200 val1 (by decide +kernel)
private theorem val3603 : Value 3603 4808 2400 :=
  extend 3 0 3603 4808 2400 val1201 (by decide +kernel)
private theorem val28824 : Value 28824 72120 9600 :=
  extend 2 2 28824 72120 9600 val3603 (by decide +kernel)
private theorem val75 : Value 75 124 40 :=
  extend 3 0 75 124 40 val25 (by decide +kernel)
private theorem val9600 : Value 9600 31620 2560 :=
  extend 2 6 9600 31620 2560 val75 (by decide +kernel)
private theorem val1709 : Value 1709 1710 1708 :=
  extend 1709 0 1709 1710 1708 val1 (by decide +kernel)
private theorem val8545 : Value 8545 10260 6832 :=
  extend 5 0 8545 10260 6832 val1709 (by decide +kernel)
private theorem val34180 : Value 34180 71820 13664 :=
  extend 2 1 34180 71820 13664 val8545 (by decide +kernel)
private theorem val61 : Value 61 62 60 :=
  extend 61 0 61 62 60 val1 (by decide +kernel)
private theorem val427 : Value 427 496 360 :=
  extend 7 0 427 496 360 val61 (by decide +kernel)
private theorem val13664 : Value 13664 31248 5760 :=
  extend 2 4 13664 31248 5760 val427 (by decide +kernel)
private theorem val257 : Value 257 258 256 :=
  extend 257 0 257 258 256 val1 (by decide +kernel)
private theorem val2313 : Value 2313 3354 1536 :=
  extend 3 1 2313 3354 1536 val257 (by decide +kernel)
private theorem val37008 : Value 37008 103974 12288 :=
  extend 2 3 37008 103974 12288 val2313 (by decide +kernel)
private theorem val3 : Value 3 4 2 :=
  extend 3 0 3 4 2 val1 (by decide +kernel)
private theorem val12288 : Value 12288 32764 4096 :=
  extend 2 11 12288 32764 4096 val3 (by decide +kernel)
private theorem val97 : Value 97 98 96 :=
  extend 97 0 97 98 96 val1 (by decide +kernel)
private theorem val1843 : Value 1843 1960 1728 :=
  extend 19 0 1843 1960 1728 val97 (by decide +kernel)
private theorem val9215 : Value 9215 11760 6912 :=
  extend 5 0 9215 11760 6912 val1843 (by decide +kernel)
private theorem val36860 : Value 36860 82320 13824 :=
  extend 2 1 36860 82320 13824 val9215 (by decide +kernel)
private theorem val27 : Value 27 40 18 :=
  extend 3 2 27 40 18 val1 (by decide +kernel)
private theorem val13824 : Value 13824 40920 4608 :=
  extend 2 8 13824 40920 4608 val27 (by decide +kernel)
private theorem val271 : Value 271 272 270 :=
  extend 271 0 271 272 270 val1 (by decide +kernel)
private theorem val1897 : Value 1897 2176 1620 :=
  extend 7 0 1897 2176 1620 val271 (by decide +kernel)
private theorem val5691 : Value 5691 8704 3240 :=
  extend 3 0 5691 8704 3240 val1897 (by decide +kernel)
private theorem val45528 : Value 45528 130560 12960 :=
  extend 2 2 45528 130560 12960 val5691 (by decide +kernel)
private theorem reach13824 : f^[1] 13824 = 12960 :=
  prev val13824 val45528 rfl endPt
private theorem reach12288 : f^[2] 12288 = 12960 :=
  prev val12288 val36860 rfl reach13824
private theorem reach13664 : f^[3] 13664 = 12960 :=
  prev val13664 val37008 rfl reach12288
private theorem reach9600 : f^[4] 9600 = 12960 :=
  prev val9600 val34180 rfl reach13664
private theorem reach8064 : f^[5] 8064 = 12960 :=
  prev val8064 val28824 rfl reach9600
private theorem reach3528 : f^[6] 3528 = 12960 :=
  prev val3528 val12123 rfl reach8064
private theorem reach3060 : f^[7] 3060 = 12960 :=
  prev val3060 val10596 rfl reach3528
private theorem reach900 : f^[8] 900 = 12960 :=
  prev val900 val3061 rfl reach3060
private theorem val83 : Value 83 84 82 :=
  extend 83 0 83 84 82 val1 (by decide +kernel)
private theorem val913 : Value 913 1008 820 :=
  extend 11 0 913 1008 820 val83 (by decide +kernel)
private theorem val457 : Value 457 458 456 :=
  extend 457 0 457 458 456 val1 (by decide +kernel)
private theorem val1828 : Value 1828 3206 912 :=
  extend 2 1 1828 3206 912 val457 (by decide +kernel)
private theorem reach913 : f^[8] 913 = 12960 :=
  prev val913 val1828 rfl reach912
private theorem val916 : Value 916 1610 456 :=
  extend 2 1 916 1610 456 val229 (by decide +kernel)
private theorem val1033 : Value 1033 1034 1032 :=
  extend 1033 0 1033 1034 1032 val1 (by decide +kernel)
private theorem val2066 : Value 2066 3102 1032 :=
  extend 2 0 2066 3102 1032 val1033 (by decide +kernel)
private theorem val129 : Value 129 176 84 :=
  extend 3 0 129 176 84 val43 (by decide +kernel)
private theorem val1032 : Value 1032 2640 336 :=
  extend 2 2 1032 2640 336 val129 (by decide +kernel)
private theorem val31 : Value 31 32 30 :=
  extend 31 0 31 32 30 val1 (by decide +kernel)
private theorem val93 : Value 93 128 60 :=
  extend 3 0 93 128 60 val31 (by decide +kernel)
private theorem val2976 : Value 2976 8064 960 :=
  extend 2 4 2976 8064 960 val93 (by decide +kernel)
private theorem reach1032 : f^[6] 1032 = 12960 :=
  prev val1032 val2976 rfl reach960
private theorem reach916 : f^[7] 916 = 12960 :=
  prev val916 val2066 rfl reach1032
private theorem val11 : Value 11 12 10 :=
  extend 11 0 11 12 10 val1 (by decide +kernel)
private theorem val77 : Value 77 96 60 :=
  extend 7 0 77 96 60 val11 (by decide +kernel)
private theorem val231 : Value 231 384 120 :=
  extend 3 0 231 384 120 val77 (by decide +kernel)
private theorem val924 : Value 924 2688 240 :=
  extend 2 1 924 2688 240 val231 (by decide +kernel)
private theorem val183 : Value 183 248 120 :=
  extend 3 0 183 248 120 val61 (by decide +kernel)
private theorem val2928 : Value 2928 7688 960 :=
  extend 2 3 2928 7688 960 val183 (by decide +kernel)
private theorem reach924 : f^[6] 924 = 12960 :=
  prev val924 val2928 rfl reach960
private theorem val931 : Value 931 1140 756 :=
  extend 7 1 931 1140 756 val19 (by decide +kernel)
private theorem reach931 : f^[7] 931 = 12960 :=
  prev val931 val1896 rfl reach624
private theorem val67 : Value 67 68 66 :=
  extend 67 0 67 68 66 val1 (by decide +kernel)
private theorem val469 : Value 469 544 396 :=
  extend 7 0 469 544 396 val67 (by decide +kernel)
private theorem val938 : Value 938 1632 396 :=
  extend 2 0 938 1632 396 val469 (by decide +kernel)
private theorem val169 : Value 169 183 156 :=
  extend 13 1 169 183 156 val1 (by decide +kernel)
private theorem val507 : Value 507 732 312 :=
  extend 3 0 507 732 312 val169 (by decide +kernel)
private theorem val2028 : Value 2028 5124 624 :=
  extend 2 1 2028 5124 624 val507 (by decide +kernel)
private theorem reach938 : f^[7] 938 = 12960 :=
  prev val938 val2028 rfl reach624
private theorem val961 : Value 961 993 930 :=
  extend 31 1 961 993 930 val1 (by decide +kernel)
private theorem val641 : Value 641 642 640 :=
  extend 641 0 641 642 640 val1 (by decide +kernel)
private theorem val1923 : Value 1923 2568 1280 :=
  extend 3 0 1923 2568 1280 val641 (by decide +kernel)
private theorem val1280 : Value 1280 3066 512 :=
  extend 2 7 1280 3066 512 val5 (by decide +kernel)
private theorem val1789 : Value 1789 1790 1788 :=
  extend 1789 0 1789 1790 1788 val1 (by decide +kernel)
private theorem val3578 : Value 3578 5370 1788 :=
  extend 2 0 3578 5370 1788 val1789 (by decide +kernel)
private theorem val149 : Value 149 150 148 :=
  extend 149 0 149 150 148 val1 (by decide +kernel)
private theorem val447 : Value 447 600 296 :=
  extend 3 0 447 600 296 val149 (by decide +kernel)
private theorem val1788 : Value 1788 4200 592 :=
  extend 2 1 1788 4200 592 val447 (by decide +kernel)
private theorem val599 : Value 599 600 598 :=
  extend 599 0 599 600 598 val1 (by decide +kernel)
private theorem val4792 : Value 4792 9000 2392 :=
  extend 2 2 4792 9000 2392 val599 (by decide +kernel)
private theorem val23 : Value 23 24 22 :=
  extend 23 0 23 24 22 val1 (by decide +kernel)
private theorem val299 : Value 299 336 264 :=
  extend 13 0 299 336 264 val23 (by decide +kernel)
private theorem val2392 : Value 2392 5040 1056 :=
  extend 2 2 2392 5040 1056 val299 (by decide +kernel)
private theorem val127 : Value 127 128 126 :=
  extend 127 0 127 128 126 val1 (by decide +kernel)
private theorem val381 : Value 381 512 252 :=
  extend 3 0 381 512 252 val127 (by decide +kernel)
private theorem val6096 : Value 6096 15872 2016 :=
  extend 2 3 6096 15872 2016 val381 (by decide +kernel)
private theorem val2016 : Value 2016 6552 576 :=
  extend 2 4 2016 6552 576 val63 (by decide +kernel)
private theorem val891 : Value 891 1452 540 :=
  extend 3 3 891 1452 540 val11 (by decide +kernel)
private theorem val7128 : Value 7128 21780 2160 :=
  extend 2 2 7128 21780 2160 val891 (by decide +kernel)
private theorem val135 : Value 135 240 72 :=
  extend 3 2 135 240 72 val5 (by decide +kernel)
private theorem val2160 : Value 2160 7440 576 :=
  extend 2 3 2160 7440 576 val135 (by decide +kernel)
private theorem val167 : Value 167 168 166 :=
  extend 167 0 167 168 166 val1 (by decide +kernel)
private theorem val501 : Value 501 672 332 :=
  extend 3 0 501 672 332 val167 (by decide +kernel)
private theorem val8016 : Value 8016 20832 2656 :=
  extend 2 3 8016 20832 2656 val501 (by decide +kernel)
private theorem val2656 : Value 2656 5292 1312 :=
  extend 2 4 2656 5292 1312 val83 (by decide +kernel)
private theorem val1651 : Value 1651 1792 1512 :=
  extend 13 0 1651 1792 1512 val127 (by decide +kernel)
private theorem val6604 : Value 6604 12544 3024 :=
  extend 2 1 6604 12544 3024 val1651 (by decide +kernel)
private theorem val189 : Value 189 320 108 :=
  extend 3 2 189 320 108 val7 (by decide +kernel)
private theorem val3024 : Value 3024 9920 864 :=
  extend 2 3 3024 9920 864 val189 (by decide +kernel)
private theorem val337 : Value 337 338 336 :=
  extend 337 0 337 338 336 val1 (by decide +kernel)
private theorem val10784 : Value 10784 21294 5376 :=
  extend 2 4 10784 21294 5376 val337 (by decide +kernel)
private theorem val21 : Value 21 32 12 :=
  extend 3 0 21 32 12 val7 (by decide +kernel)
private theorem val5376 : Value 5376 16352 1536 :=
  extend 2 7 5376 16352 1536 val21 (by decide +kernel)
private theorem val559 : Value 559 616 504 :=
  extend 13 0 559 616 504 val43 (by decide +kernel)
private theorem val17888 : Value 17888 38808 8064 :=
  extend 2 4 17888 38808 8064 val559 (by decide +kernel)
private theorem reach5376 : f^[6] 5376 = 12960 :=
  prev val5376 val17888 rfl reach8064
private theorem reach3024 : f^[7] 3024 = 12960 :=
  prev val3024 val10784 rfl reach5376
private theorem reach2656 : f^[8] 2656 = 12960 :=
  prev val2656 val6604 rfl reach3024
private theorem reach2160 : f^[9] 2160 = 12960 :=
  prev val2160 val8016 rfl reach2656
private theorem reach2016 : f^[10] 2016 = 12960 :=
  prev val2016 val7128 rfl reach2160
private theorem reach2392 : f^[11] 2392 = 12960 :=
  prev val2392 val6096 rfl reach2016
private theorem reach1788 : f^[12] 1788 = 12960 :=
  prev val1788 val4792 rfl reach2392
private theorem reach1280 : f^[13] 1280 = 12960 :=
  prev val1280 val3578 rfl reach1788
private theorem reach961 : f^[14] 961 = 12960 :=
  prev val961 val1923 rfl reach1280
private theorem val481 : Value 481 532 432 :=
  extend 13 0 481 532 432 val37 (by decide +kernel)
private theorem val962 : Value 962 1596 432 :=
  extend 2 0 962 1596 432 val481 (by decide +kernel)
private theorem reach962 : f^[7] 962 = 12960 :=
  prev val962 val2028 rfl reach624
private theorem val255 : Value 255 432 128 :=
  extend 3 0 255 432 128 val85 (by decide +kernel)
private theorem val1020 : Value 1020 3024 256 :=
  extend 2 1 1020 3024 256 val255 (by decide +kernel)
private theorem val205 : Value 205 252 160 :=
  extend 5 0 205 252 160 val41 (by decide +kernel)
private theorem val3280 : Value 3280 7812 1280 :=
  extend 2 3 3280 7812 1280 val205 (by decide +kernel)
private theorem reach1020 : f^[14] 1020 = 12960 :=
  prev val1020 val3280 rfl reach1280
private theorem val1021 : Value 1021 1022 1020 :=
  extend 1021 0 1021 1022 1020 val1 (by decide +kernel)
private theorem val2042 : Value 2042 3066 1020 :=
  extend 2 0 2042 3066 1020 val1021 (by decide +kernel)
private theorem reach1021 : f^[15] 1021 = 12960 :=
  prev val1021 val2042 rfl reach1020
private theorem val343 : Value 343 400 294 :=
  extend 7 2 343 400 294 val1 (by decide +kernel)
private theorem val1029 : Value 1029 1600 588 :=
  extend 3 0 1029 1600 588 val343 (by decide +kernel)
private theorem val547 : Value 547 548 546 :=
  extend 547 0 547 548 546 val1 (by decide +kernel)
private theorem val2188 : Value 2188 3836 1092 :=
  extend 2 1 2188 3836 1092 val547 (by decide +kernel)
private theorem val91 : Value 91 112 72 :=
  extend 7 0 91 112 72 val13 (by decide +kernel)
private theorem val273 : Value 273 448 144 :=
  extend 3 0 273 448 144 val91 (by decide +kernel)
private theorem val1092 : Value 1092 3136 288 :=
  extend 2 1 1092 3136 288 val273 (by decide +kernel)
private theorem val107 : Value 107 108 106 :=
  extend 107 0 107 108 106 val1 (by decide +kernel)
private theorem val3424 : Value 3424 6804 1696 :=
  extend 2 4 3424 6804 1696 val107 (by decide +kernel)
private theorem val1696 : Value 1696 3402 832 :=
  extend 2 4 1696 3402 832 val53 (by decide +kernel)
private theorem val73 : Value 73 74 72 :=
  extend 73 0 73 74 72 val1 (by decide +kernel)
private theorem val2117 : Value 2117 2220 2016 :=
  extend 29 0 2117 2220 2016 val73 (by decide +kernel)
private theorem val4234 : Value 4234 6660 2016 :=
  extend 2 0 4234 6660 2016 val2117 (by decide +kernel)
private theorem reach1696 : f^[11] 1696 = 12960 :=
  prev val1696 val4234 rfl reach2016
private theorem reach1092 : f^[12] 1092 = 12960 :=
  prev val1092 val3424 rfl reach1696
private theorem reach1029 : f^[13] 1029 = 12960 :=
  prev val1029 val2188 rfl reach1092
private theorem reach1033 : f^[7] 1033 = 12960 :=
  prev val1033 val2066 rfl reach1032
private theorem val47 : Value 47 48 46 :=
  extend 47 0 47 48 46 val1 (by decide +kernel)
private theorem val517 : Value 517 576 460 :=
  extend 11 0 517 576 460 val47 (by decide +kernel)
private theorem val1034 : Value 1034 1728 460 :=
  extend 2 0 1034 1728 460 val517 (by decide +kernel)
private theorem reach1034 : f^[13] 1034 = 12960 :=
  prev val1034 val2188 rfl reach1092
private theorem val1065 : Value 1065 1728 560 :=
  extend 3 0 1065 1728 560 val355 (by decide +kernel)
private theorem val143 : Value 143 168 120 :=
  extend 11 0 143 168 120 val13 (by decide +kernel)
private theorem val2288 : Value 2288 5208 960 :=
  extend 2 3 2288 5208 960 val143 (by decide +kernel)
private theorem reach1065 : f^[6] 1065 = 12960 :=
  prev val1065 val2288 rfl reach960
private theorem val2389 : Value 2389 2390 2388 :=
  extend 2389 0 2389 2390 2388 val1 (by decide +kernel)
private theorem val597 : Value 597 800 396 :=
  extend 3 0 597 800 396 val199 (by decide +kernel)
private theorem val2388 : Value 2388 5600 792 :=
  extend 2 1 2388 5600 792 val597 (by decide +kernel)
private theorem val799 : Value 799 864 736 :=
  extend 17 0 799 864 736 val47 (by decide +kernel)
private theorem val6392 : Value 6392 12960 2944 :=
  extend 2 2 6392 12960 2944 val799 (by decide +kernel)
private theorem val2944 : Value 2944 6120 1408 :=
  extend 2 6 2944 6120 1408 val23 (by decide +kernel)
private theorem val941 : Value 941 942 940 :=
  extend 941 0 941 942 940 val1 (by decide +kernel)
private theorem val7528 : Value 7528 14130 3760 :=
  extend 2 2 7528 14130 3760 val941 (by decide +kernel)
private theorem val235 : Value 235 288 184 :=
  extend 5 0 235 288 184 val47 (by decide +kernel)
private theorem val3760 : Value 3760 8928 1472 :=
  extend 2 3 3760 8928 1472 val235 (by decide +kernel)
private theorem val325 : Value 325 434 240 :=
  extend 5 1 325 434 240 val13 (by decide +kernel)
private theorem val10400 : Value 10400 27342 3840 :=
  extend 2 4 10400 27342 3840 val325 (by decide +kernel)
private theorem val3840 : Value 3840 12264 1024 :=
  extend 2 7 3840 12264 1024 val15 (by decide +kernel)
private theorem val151 : Value 151 152 150 :=
  extend 151 0 151 152 150 val1 (by decide +kernel)
private theorem val1661 : Value 1661 1824 1500 :=
  extend 11 0 1661 1824 1500 val151 (by decide +kernel)
private theorem val13288 : Value 13288 27360 6000 :=
  extend 2 2 13288 27360 6000 val1661 (by decide +kernel)
private theorem val125 : Value 125 156 100 :=
  extend 5 2 125 156 100 val1 (by decide +kernel)
private theorem val375 : Value 375 624 200 :=
  extend 3 0 375 624 200 val125 (by decide +kernel)
private theorem val6000 : Value 6000 19344 1600 :=
  extend 2 3 6000 19344 1600 val375 (by decide +kernel)
private theorem val1309 : Value 1309 1728 960 :=
  extend 7 0 1309 1728 960 val187 (by decide +kernel)
private theorem val20944 : Value 20944 53568 7680 :=
  extend 2 3 20944 53568 7680 val1309 (by decide +kernel)
private theorem val7680 : Value 7680 24552 2048 :=
  extend 2 8 7680 24552 2048 val15 (by decide +kernel)
private theorem val133 : Value 133 160 108 :=
  extend 7 0 133 160 108 val19 (by decide +kernel)
private theorem val3325 : Value 3325 4960 2160 :=
  extend 5 1 3325 4960 2160 val133 (by decide +kernel)
private theorem val26600 : Value 26600 74400 8640 :=
  extend 2 2 26600 74400 8640 val3325 (by decide +kernel)
private theorem val8640 : Value 8640 30480 2304 :=
  extend 2 5 8640 30480 2304 val135 (by decide +kernel)
private theorem val683 : Value 683 684 682 :=
  extend 683 0 683 684 682 val1 (by decide +kernel)
private theorem val2049 : Value 2049 2736 1364 :=
  extend 3 0 2049 2736 1364 val683 (by decide +kernel)
private theorem val32784 : Value 32784 84816 10912 :=
  extend 2 3 32784 84816 10912 val2049 (by decide +kernel)
private theorem val341 : Value 341 384 300 :=
  extend 11 0 341 384 300 val31 (by decide +kernel)
private theorem val10912 : Value 10912 24192 4800 :=
  extend 2 4 10912 24192 4800 val341 (by decide +kernel)
private theorem val453 : Value 453 608 300 :=
  extend 3 0 453 608 300 val151 (by decide +kernel)
private theorem val28992 : Value 28992 77216 9600 :=
  extend 2 5 28992 77216 9600 val453 (by decide +kernel)
private theorem reach10912 : f^[5] 10912 = 12960 :=
  prev val10912 val28992 rfl reach9600
private theorem reach8640 : f^[6] 8640 = 12960 :=
  prev val8640 val32784 rfl reach10912
private theorem reach7680 : f^[7] 7680 = 12960 :=
  prev val7680 val26600 rfl reach8640
private theorem reach6000 : f^[8] 6000 = 12960 :=
  prev val6000 val20944 rfl reach7680
private theorem reach3840 : f^[9] 3840 = 12960 :=
  prev val3840 val13288 rfl reach6000
private theorem reach3760 : f^[10] 3760 = 12960 :=
  prev val3760 val10400 rfl reach3840
private theorem reach2944 : f^[11] 2944 = 12960 :=
  prev val2944 val7528 rfl reach3760
private theorem reach2388 : f^[12] 2388 = 12960 :=
  prev val2388 val6392 rfl reach2944
private theorem reach1089 : f^[13] 1089 = 12960 :=
  prev val1089 val2389 rfl reach2388
private theorem val1093 : Value 1093 1094 1092 :=
  extend 1093 0 1093 1094 1092 val1 (by decide +kernel)
private theorem val2186 : Value 2186 3282 1092 :=
  extend 2 0 2186 3282 1092 val1093 (by decide +kernel)
private theorem reach1093 : f^[13] 1093 = 12960 :=
  prev val1093 val2186 rfl reach1092
private theorem val549 : Value 549 806 360 :=
  extend 3 1 549 806 360 val61 (by decide +kernel)
private theorem val1098 : Value 1098 2418 360 :=
  extend 2 0 1098 2418 360 val549 (by decide +kernel)
private theorem val463 : Value 463 464 462 :=
  extend 463 0 463 464 462 val1 (by decide +kernel)
private theorem val1389 : Value 1389 1856 924 :=
  extend 3 0 1389 1856 924 val463 (by decide +kernel)
private theorem val2778 : Value 2778 5568 924 :=
  extend 2 0 2778 5568 924 val1389 (by decide +kernel)
private theorem reach1098 : f^[7] 1098 = 12960 :=
  prev val1098 val2778 rfl reach924
private theorem val563 : Value 563 564 562 :=
  extend 563 0 563 564 562 val1 (by decide +kernel)
private theorem val1126 : Value 1126 1692 562 :=
  extend 2 0 1126 1692 562 val563 (by decide +kernel)
private theorem val1127 : Value 1127 1368 924 :=
  extend 7 1 1127 1368 924 val23 (by decide +kernel)
private theorem val2254 : Value 2254 4104 924 :=
  extend 2 0 2254 4104 924 val1127 (by decide +kernel)
private theorem reach1126 : f^[7] 1126 = 12960 :=
  prev val1126 val2254 rfl reach924
private theorem val1136 : Value 1136 2232 560 :=
  extend 2 3 1136 2232 560 val71 (by decide +kernel)
private theorem val349 : Value 349 350 348 :=
  extend 349 0 349 350 348 val1 (by decide +kernel)
private theorem val2792 : Value 2792 5250 1392 :=
  extend 2 2 2792 5250 1392 val349 (by decide +kernel)
private theorem reach1136 : f^[5] 1136 = 12960 :=
  prev val1136 val2792 rfl reach1392

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a077085_R2.H1 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide, reach534⟩
  · exact ⟨7, by decide, reach556⟩
  · exact ⟨8, by decide, reach557⟩
  · exact ⟨7, by decide, reach580⟩
  · exact ⟨6, by decide, reach624⟩
  · exact ⟨7, by decide, reach702⟩
  · exact ⟨8, by decide, reach710⟩
  · exact ⟨7, by decide, reach738⟩
  · exact ⟨8, by decide, reach739⟩
  · exact ⟨7, by decide, reach740⟩
  · exact ⟨8, by decide, reach748⟩
  · exact ⟨7, by decide, reach784⟩
  · exact ⟨7, by decide, reach789⟩
  · exact ⟨6, by decide, reach822⟩
  · exact ⟨7, by decide, reach823⟩
  · exact ⟨6, by decide, reach841⟩
  · exact ⟨6, by decide, reach852⟩
  · exact ⟨7, by decide, reach853⟩
  · exact ⟨8, by decide, reach900⟩
  · exact ⟨7, by decide, reach912⟩
  · exact ⟨8, by decide, reach913⟩
  · exact ⟨7, by decide, reach916⟩
  · exact ⟨6, by decide, reach924⟩
  · exact ⟨7, by decide, reach931⟩
  · exact ⟨7, by decide, reach938⟩
  · exact ⟨5, by decide, reach960⟩
  · exact ⟨14, by decide, reach961⟩
  · exact ⟨7, by decide, reach962⟩
  · exact ⟨14, by decide, reach1020⟩
  · exact ⟨15, by decide, reach1021⟩
  · exact ⟨13, by decide, reach1029⟩
  · exact ⟨6, by decide, reach1032⟩
  · exact ⟨7, by decide, reach1033⟩
  · exact ⟨13, by decide, reach1034⟩
  · exact ⟨6, by decide, reach1065⟩
  · exact ⟨13, by decide, reach1089⟩
  · exact ⟨12, by decide, reach1092⟩
  · exact ⟨13, by decide, reach1093⟩
  · exact ⟨7, by decide, reach1098⟩
  · exact ⟨7, by decide, reach1126⟩
  · exact ⟨5, by decide, reach1136⟩
