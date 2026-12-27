import OMAReductions.R_oeis_a084673_R1_H2_R1_H1_R1

-- Reduction oeis-a084673.R1.H2.R1.H1.R1.H1.R1 of step oeis-a084673.R1.H2.R1.H1.R1.H1
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a084673_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a084673

/- Source: https://oeis.org/A084673 and https://oeis.org/A037055
There is a witness for each index without using the premise about long primes.
We exhibit the altered digit and position explicitly in every case. For
97 indices we prove primality here, using short Lucas certificates.
The remaining 203 primality checks are independent of any digit-count
or minimality problem. They are grouped by size to allow separate verification.
The witnesses do not need to be the least primes in the family. -/

/- Lucas certificates use Mathlib.NumberTheory.LucasPrimality (Bolton Bailey).
The modular lifting technique also occurs in the OMA proof of oeis-a187553.R1.H1. -/

theorem lower_power (p a e t : ℕ) (h : e < 2^t) :
    Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
      (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) t e = a^e % p := by
  induction t generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    subst e
    simp
  | succ t ih =>
    rw [pow_succ] at h
    have hr := ih (e/2) (by omega)
    dsimp only
    rw [hr]
    have hmod := Nat.mod_modEq (a^(e/2)) p
    have eq := (hmod.mul hmod).mul_right (a^(e%2))
    rw [← pow_add, ← pow_add, show e/2+e/2+e%2 = e by omega] at eq
    exact eq

theorem lower_lucas (p t a : ℕ) (f : List ℕ)
    (hf : ∀ q ∈ f, Nat.Prime q)
    (hc : let r := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1%p)
            (fun _ g i => let x := g (i/2); x*x*a^(i%2)%p) t
          1 < p ∧ p < 2^t ∧ p-1 ∣ f.prod^50 ∧ r (p-1) = 1 ∧
          f.all (fun q => r ((p-1)/q) != 1) = true) :
    p.Prime := by
  obtain ⟨hp,hu,hd,hpow,hall⟩ := hc
  have hcast (e : ℕ) : (a : ZMod p)^e = 1 ↔ a^e % p = 1 := by
    rw [← Nat.cast_pow, ← (Nat.cast_one : ((1 : ℕ) : ZMod p) = 1),
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  apply lucas_primality p (a : ZMod p)
  · rw [hcast, ← lower_power p a _ t (by omega)]
    exact hpow
  · intro q hq hdiv
    have hmem : q ∈ f := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun v hv => Nat.prime_iff.mp (hf v hv)) (hq.dvd_of_dvd_pow (hdiv.trans hd))
    have hle := Nat.div_le_self (p-1) q
    rw [Ne, hcast, ← lower_power p a _ t (by omega)]
    exact bne_iff_ne.mp (List.all_eq_true.mp hall q hmem)

private theorem prNil : ∀ q ∈ ([] : List ℕ), Nat.Prime q := by simp

private theorem prCons {x : ℕ} {l : List ℕ} (h : x.Prime) (hl : ∀ q ∈ l, Nat.Prime q) :
    ∀ q ∈ x :: l, Nat.Prime q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  exact hl _ hq

theorem raiseDigit (n a b : ℕ) (h : 1 ≤ a ∧ a ≤ 8 ∧ b ≤ n)
    (hp : Nat.Prime (repunit (n+1) + a*10^b)) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n :=
  ⟨_, hp, Or.inr ⟨a, b, h.1, h.2.1, h.2.2, rfl⟩⟩

theorem clearDigit (n b : ℕ) (h : 1 ≤ b ∧ b ≤ n)
    (hp : Nat.Prime (repunit (n+1) - 10^b)) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n :=
  ⟨_, hp, Or.inl ⟨b, h.1, h.2, rfl⟩⟩

/- Recursive Lucas certificates in increasing order. The lists contain the
distinct prime factors of p−1 and each small leaf is checked directly. -/
private theorem pc0 : Nat.Prime 2 := by norm_num
private theorem pc1 : Nat.Prime 3 := by norm_num
private theorem pc2 : Nat.Prime 5 := by norm_num
private theorem pc3 : Nat.Prime 7 := by norm_num
private theorem pc4 : Nat.Prime 11 := by norm_num
private theorem pc5 : Nat.Prime 13 := by norm_num
private theorem pc6 : Nat.Prime 17 := by norm_num
private theorem pc7 : Nat.Prime 19 := by norm_num
private theorem pc8 : Nat.Prime 23 := by norm_num
private theorem pc9 : Nat.Prime 29 := by norm_num
private theorem pc10 : Nat.Prime 31 := by norm_num
private theorem pc11 : Nat.Prime 37 := by norm_num
private theorem pc12 : Nat.Prime 41 := by norm_num
private theorem pc13 : Nat.Prime 43 := by norm_num
private theorem pc14 : Nat.Prime 47 := by norm_num
private theorem pc15 : Nat.Prime 53 := by norm_num
private theorem pc16 : Nat.Prime 59 := by norm_num
private theorem pc17 : Nat.Prime 61 := by norm_num
private theorem pc18 : Nat.Prime 67 := by norm_num
private theorem pc19 : Nat.Prime 71 := by norm_num
private theorem pc20 : Nat.Prime 73 := by norm_num
private theorem pc21 : Nat.Prime 79 := by norm_num
private theorem pc22 : Nat.Prime 83 := by norm_num
private theorem pc23 : Nat.Prime 89 := by norm_num
private theorem pc24 : Nat.Prime 97 := by norm_num
private theorem pc25 : Nat.Prime 101 := by norm_num
private theorem pc26 : Nat.Prime 103 := by norm_num
private theorem pc27 : Nat.Prime 107 := by norm_num
private theorem pc28 : Nat.Prime 109 := by norm_num
private theorem pc29 : Nat.Prime 113 := by norm_num
private theorem pc30 : Nat.Prime 127 := by norm_num
private theorem pc31 : Nat.Prime 131 := by norm_num
private theorem pc32 : Nat.Prime 137 := by norm_num
private theorem pc33 : Nat.Prime 139 := by norm_num
private theorem pc34 : Nat.Prime 149 := by norm_num
private theorem pc35 : Nat.Prime 151 := by norm_num
private theorem pc36 : Nat.Prime 157 := by norm_num
private theorem pc37 : Nat.Prime 163 := by norm_num
private theorem pc38 : Nat.Prime 167 := by norm_num
private theorem pc39 : Nat.Prime 173 := by norm_num
private theorem pc40 : Nat.Prime 179 := by norm_num
private theorem pc41 : Nat.Prime 181 := by norm_num
private theorem pc42 : Nat.Prime 191 := by norm_num
private theorem pc43 : Nat.Prime 193 := by norm_num
private theorem pc44 : Nat.Prime 197 := by norm_num
private theorem pc45 : Nat.Prime 199 := by norm_num
private theorem pc46 : Nat.Prime 211 := by norm_num
private theorem pc47 : Nat.Prime 223 := by norm_num
private theorem pc48 : Nat.Prime 227 := by norm_num
private theorem pc49 : Nat.Prime 229 := by norm_num
private theorem pc50 : Nat.Prime 233 := by norm_num
private theorem pc51 : Nat.Prime 239 := by norm_num
private theorem pc52 : Nat.Prime 241 := by norm_num
private theorem pc53 : Nat.Prime 251 := by norm_num
private theorem pc54 : Nat.Prime 257 := by norm_num
private theorem pc55 : Nat.Prime 263 := by norm_num
private theorem pc56 : Nat.Prime 269 := by norm_num
private theorem pc57 : Nat.Prime 271 := by norm_num
private theorem pc58 : Nat.Prime 277 := by norm_num
private theorem pc59 : Nat.Prime 281 := by norm_num
private theorem pc60 : Nat.Prime 283 := by norm_num
private theorem pc61 : Nat.Prime 293 := by norm_num
private theorem pc62 : Nat.Prime 307 := by norm_num
private theorem pc63 : Nat.Prime 311 := by norm_num
private theorem pc64 : Nat.Prime 313 := by norm_num
private theorem pc65 : Nat.Prime 317 := by norm_num
private theorem pc66 : Nat.Prime 331 := by norm_num
private theorem pc67 : Nat.Prime 337 := by norm_num
private theorem pc68 : Nat.Prime 347 := by norm_num
private theorem pc69 : Nat.Prime 349 := by norm_num
private theorem pc70 : Nat.Prime 353 := by norm_num
private theorem pc71 : Nat.Prime 359 := by norm_num
private theorem pc72 : Nat.Prime 367 := by norm_num
private theorem pc73 : Nat.Prime 373 := by norm_num
private theorem pc74 : Nat.Prime 379 := by norm_num
private theorem pc75 : Nat.Prime 383 := by norm_num
private theorem pc76 : Nat.Prime 389 := by norm_num
private theorem pc77 : Nat.Prime 397 := by norm_num
private theorem pc78 : Nat.Prime 401 := by norm_num
private theorem pc79 : Nat.Prime 409 := by norm_num
private theorem pc80 : Nat.Prime 419 := by norm_num
private theorem pc81 : Nat.Prime 421 := by norm_num
private theorem pc82 : Nat.Prime 431 := by norm_num
private theorem pc83 : Nat.Prime 433 := by norm_num
private theorem pc84 : Nat.Prime 439 := by norm_num
private theorem pc85 : Nat.Prime 443 := by norm_num
private theorem pc86 : Nat.Prime 449 := by norm_num
private theorem pc87 : Nat.Prime 457 := by norm_num
private theorem pc88 : Nat.Prime 461 := by norm_num
private theorem pc89 : Nat.Prime 463 := by norm_num
private theorem pc90 : Nat.Prime 467 := by norm_num
private theorem pc91 : Nat.Prime 479 := by norm_num
private theorem pc92 : Nat.Prime 487 := by norm_num
private theorem pc93 : Nat.Prime 491 := by norm_num
private theorem pc94 : Nat.Prime 499 := by norm_num
private theorem pc95 : Nat.Prime 503 := by norm_num
private theorem pc96 : Nat.Prime 509 := by norm_num
private theorem pc97 : Nat.Prime 521 := by norm_num
private theorem pc98 : Nat.Prime 523 := by norm_num
private theorem pc99 : Nat.Prime 541 := by norm_num
private theorem pc100 : Nat.Prime 547 := by norm_num
private theorem pc101 : Nat.Prime 557 := by norm_num
private theorem pc102 : Nat.Prime 563 := by norm_num
private theorem pc103 : Nat.Prime 569 := by norm_num
private theorem pc104 : Nat.Prime 571 := by norm_num
private theorem pc105 : Nat.Prime 577 := by norm_num
private theorem pc106 : Nat.Prime 587 := by norm_num
private theorem pc107 : Nat.Prime 593 := by norm_num
private theorem pc108 : Nat.Prime 599 := by norm_num
private theorem pc109 : Nat.Prime 601 := by norm_num
private theorem pc110 : Nat.Prime 607 := by norm_num
private theorem pc111 : Nat.Prime 613 := by norm_num
private theorem pc112 : Nat.Prime 617 := by norm_num
private theorem pc113 : Nat.Prime 619 := by norm_num
private theorem pc114 : Nat.Prime 631 := by norm_num
private theorem pc115 : Nat.Prime 641 := by norm_num
private theorem pc116 : Nat.Prime 647 := by norm_num
private theorem pc117 : Nat.Prime 653 := by norm_num
private theorem pc118 : Nat.Prime 659 := by norm_num
private theorem pc119 : Nat.Prime 661 := by norm_num
private theorem pc120 : Nat.Prime 673 := by norm_num
private theorem pc121 : Nat.Prime 677 := by norm_num
private theorem pc122 : Nat.Prime 683 := by norm_num
private theorem pc123 : Nat.Prime 691 := by norm_num
private theorem pc124 : Nat.Prime 701 := by norm_num
private theorem pc125 : Nat.Prime 709 := by norm_num
private theorem pc126 : Nat.Prime 719 := by norm_num
private theorem pc127 : Nat.Prime 727 := by norm_num
private theorem pc128 : Nat.Prime 733 := by norm_num
private theorem pc129 : Nat.Prime 739 := by norm_num
private theorem pc130 : Nat.Prime 743 := by norm_num
private theorem pc131 : Nat.Prime 751 := by norm_num
private theorem pc132 : Nat.Prime 757 := by norm_num
private theorem pc133 : Nat.Prime 761 := by norm_num
private theorem pc134 : Nat.Prime 769 := by norm_num
private theorem pc135 : Nat.Prime 773 := by norm_num
private theorem pc136 : Nat.Prime 787 := by norm_num
private theorem pc137 : Nat.Prime 797 := by norm_num
private theorem pc138 : Nat.Prime 809 := by norm_num
private theorem pc139 : Nat.Prime 811 := by norm_num
private theorem pc140 : Nat.Prime 821 := by norm_num
private theorem pc141 : Nat.Prime 823 := by norm_num
private theorem pc142 : Nat.Prime 827 := by norm_num
private theorem pc143 : Nat.Prime 829 := by norm_num
private theorem pc144 : Nat.Prime 853 := by norm_num
private theorem pc145 : Nat.Prime 857 := by norm_num
private theorem pc146 : Nat.Prime 859 := by norm_num
private theorem pc147 : Nat.Prime 863 := by norm_num
private theorem pc148 : Nat.Prime 877 := by norm_num
private theorem pc149 : Nat.Prime 883 := by norm_num
private theorem pc150 : Nat.Prime 887 := by norm_num
private theorem pc151 : Nat.Prime 907 := by norm_num
private theorem pc152 : Nat.Prime 911 := by norm_num
private theorem pc153 : Nat.Prime 919 := by norm_num
private theorem pc154 : Nat.Prime 929 := by norm_num
private theorem pc155 : Nat.Prime 937 := by norm_num
private theorem pc156 : Nat.Prime 941 := by norm_num
private theorem pc157 : Nat.Prime 947 := by norm_num
private theorem pc158 : Nat.Prime 953 := by norm_num
private theorem pc159 : Nat.Prime 971 := by norm_num
private theorem pc160 : Nat.Prime 983 := by norm_num
private theorem pc161 : Nat.Prime 991 := by norm_num
private theorem pc162 : Nat.Prime 997 := by norm_num
private theorem pc163 : Nat.Prime 1009 :=
  lower_lucas _ 10 11 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc164 : Nat.Prime 1013 :=
  lower_lucas _ 10 3 [2, 11, 23]
    (prCons pc0 (prCons pc4 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc165 : Nat.Prime 1019 :=
  lower_lucas _ 10 2 [2, 509]
    (prCons pc0 (prCons pc96 prNil)) (by decide +kernel)
private theorem pc166 : Nat.Prime 1021 :=
  lower_lucas _ 10 10 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc167 : Nat.Prime 1031 :=
  lower_lucas _ 11 14 [2, 5, 103]
    (prCons pc0 (prCons pc2 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc168 : Nat.Prime 1033 :=
  lower_lucas _ 11 5 [2, 3, 43]
    (prCons pc0 (prCons pc1 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc169 : Nat.Prime 1039 :=
  lower_lucas _ 11 3 [2, 3, 173]
    (prCons pc0 (prCons pc1 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc170 : Nat.Prime 1049 :=
  lower_lucas _ 11 3 [2, 131]
    (prCons pc0 (prCons pc31 prNil)) (by decide +kernel)
private theorem pc171 : Nat.Prime 1051 :=
  lower_lucas _ 11 7 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc172 : Nat.Prime 1061 :=
  lower_lucas _ 11 2 [2, 5, 53]
    (prCons pc0 (prCons pc2 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc173 : Nat.Prime 1063 :=
  lower_lucas _ 11 3 [2, 3, 59]
    (prCons pc0 (prCons pc1 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc174 : Nat.Prime 1069 :=
  lower_lucas _ 11 6 [2, 3, 89]
    (prCons pc0 (prCons pc1 (prCons pc23 prNil))) (by decide +kernel)
private theorem pc175 : Nat.Prime 1087 :=
  lower_lucas _ 11 3 [2, 3, 181]
    (prCons pc0 (prCons pc1 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc176 : Nat.Prime 1091 :=
  lower_lucas _ 11 2 [2, 5, 109]
    (prCons pc0 (prCons pc2 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc177 : Nat.Prime 1093 :=
  lower_lucas _ 11 5 [2, 3, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc178 : Nat.Prime 1097 :=
  lower_lucas _ 11 3 [2, 137]
    (prCons pc0 (prCons pc32 prNil)) (by decide +kernel)
private theorem pc179 : Nat.Prime 1103 :=
  lower_lucas _ 11 5 [2, 19, 29]
    (prCons pc0 (prCons pc7 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc180 : Nat.Prime 1109 :=
  lower_lucas _ 11 2 [2, 277]
    (prCons pc0 (prCons pc58 prNil)) (by decide +kernel)
private theorem pc181 : Nat.Prime 1117 :=
  lower_lucas _ 11 2 [2, 3, 31]
    (prCons pc0 (prCons pc1 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc182 : Nat.Prime 1123 :=
  lower_lucas _ 11 2 [2, 3, 11, 17]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc183 : Nat.Prime 1129 :=
  lower_lucas _ 11 11 [2, 3, 47]
    (prCons pc0 (prCons pc1 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc184 : Nat.Prime 1151 :=
  lower_lucas _ 11 17 [2, 5, 23]
    (prCons pc0 (prCons pc2 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc185 : Nat.Prime 1153 :=
  lower_lucas _ 11 5 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc186 : Nat.Prime 1163 :=
  lower_lucas _ 11 5 [2, 7, 83]
    (prCons pc0 (prCons pc3 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc187 : Nat.Prime 1171 :=
  lower_lucas _ 11 2 [2, 3, 5, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc188 : Nat.Prime 1181 :=
  lower_lucas _ 11 7 [2, 5, 59]
    (prCons pc0 (prCons pc2 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc189 : Nat.Prime 1193 :=
  lower_lucas _ 11 3 [2, 149]
    (prCons pc0 (prCons pc34 prNil)) (by decide +kernel)
private theorem pc190 : Nat.Prime 1201 :=
  lower_lucas _ 11 11 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc191 : Nat.Prime 1223 :=
  lower_lucas _ 11 5 [2, 13, 47]
    (prCons pc0 (prCons pc5 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc192 : Nat.Prime 1229 :=
  lower_lucas _ 11 2 [2, 307]
    (prCons pc0 (prCons pc62 prNil)) (by decide +kernel)
private theorem pc193 : Nat.Prime 1237 :=
  lower_lucas _ 11 2 [2, 3, 103]
    (prCons pc0 (prCons pc1 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc194 : Nat.Prime 1249 :=
  lower_lucas _ 11 7 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc195 : Nat.Prime 1259 :=
  lower_lucas _ 11 2 [2, 17, 37]
    (prCons pc0 (prCons pc6 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc196 : Nat.Prime 1277 :=
  lower_lucas _ 11 2 [2, 11, 29]
    (prCons pc0 (prCons pc4 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc197 : Nat.Prime 1279 :=
  lower_lucas _ 11 3 [2, 3, 71]
    (prCons pc0 (prCons pc1 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc198 : Nat.Prime 1283 :=
  lower_lucas _ 11 2 [2, 641]
    (prCons pc0 (prCons pc115 prNil)) (by decide +kernel)
private theorem pc199 : Nat.Prime 1289 :=
  lower_lucas _ 11 6 [2, 7, 23]
    (prCons pc0 (prCons pc3 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc200 : Nat.Prime 1297 :=
  lower_lucas _ 11 10 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc201 : Nat.Prime 1307 :=
  lower_lucas _ 11 2 [2, 653]
    (prCons pc0 (prCons pc117 prNil)) (by decide +kernel)
private theorem pc202 : Nat.Prime 1321 :=
  lower_lucas _ 11 13 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc203 : Nat.Prime 1327 :=
  lower_lucas _ 11 3 [2, 3, 13, 17]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc204 : Nat.Prime 1361 :=
  lower_lucas _ 11 3 [2, 5, 17]
    (prCons pc0 (prCons pc2 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc205 : Nat.Prime 1367 :=
  lower_lucas _ 11 5 [2, 683]
    (prCons pc0 (prCons pc122 prNil)) (by decide +kernel)
private theorem pc206 : Nat.Prime 1373 :=
  lower_lucas _ 11 2 [2, 7]
    (prCons pc0 (prCons pc3 prNil)) (by decide +kernel)
private theorem pc207 : Nat.Prime 1381 :=
  lower_lucas _ 11 2 [2, 3, 5, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc208 : Nat.Prime 1399 :=
  lower_lucas _ 11 13 [2, 3, 233]
    (prCons pc0 (prCons pc1 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc209 : Nat.Prime 1409 :=
  lower_lucas _ 11 3 [2, 11]
    (prCons pc0 (prCons pc4 prNil)) (by decide +kernel)
private theorem pc210 : Nat.Prime 1423 :=
  lower_lucas _ 11 3 [2, 3, 79]
    (prCons pc0 (prCons pc1 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc211 : Nat.Prime 1429 :=
  lower_lucas _ 11 6 [2, 3, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc212 : Nat.Prime 1433 :=
  lower_lucas _ 11 3 [2, 179]
    (prCons pc0 (prCons pc40 prNil)) (by decide +kernel)
private theorem pc213 : Nat.Prime 1439 :=
  lower_lucas _ 11 7 [2, 719]
    (prCons pc0 (prCons pc126 prNil)) (by decide +kernel)
private theorem pc214 : Nat.Prime 1447 :=
  lower_lucas _ 11 3 [2, 3, 241]
    (prCons pc0 (prCons pc1 (prCons pc52 prNil))) (by decide +kernel)
private theorem pc215 : Nat.Prime 1451 :=
  lower_lucas _ 11 2 [2, 5, 29]
    (prCons pc0 (prCons pc2 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc216 : Nat.Prime 1453 :=
  lower_lucas _ 11 2 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc217 : Nat.Prime 1459 :=
  lower_lucas _ 11 3 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc218 : Nat.Prime 1471 :=
  lower_lucas _ 11 6 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc219 : Nat.Prime 1481 :=
  lower_lucas _ 11 3 [2, 5, 37]
    (prCons pc0 (prCons pc2 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc220 : Nat.Prime 1483 :=
  lower_lucas _ 11 2 [2, 3, 13, 19]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc221 : Nat.Prime 1487 :=
  lower_lucas _ 11 5 [2, 743]
    (prCons pc0 (prCons pc130 prNil)) (by decide +kernel)
private theorem pc222 : Nat.Prime 1489 :=
  lower_lucas _ 11 14 [2, 3, 31]
    (prCons pc0 (prCons pc1 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc223 : Nat.Prime 1499 :=
  lower_lucas _ 11 2 [2, 7, 107]
    (prCons pc0 (prCons pc3 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc224 : Nat.Prime 1511 :=
  lower_lucas _ 11 11 [2, 5, 151]
    (prCons pc0 (prCons pc2 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc225 : Nat.Prime 1523 :=
  lower_lucas _ 11 2 [2, 761]
    (prCons pc0 (prCons pc133 prNil)) (by decide +kernel)
private theorem pc226 : Nat.Prime 1543 :=
  lower_lucas _ 11 5 [2, 3, 257]
    (prCons pc0 (prCons pc1 (prCons pc54 prNil))) (by decide +kernel)
private theorem pc227 : Nat.Prime 1549 :=
  lower_lucas _ 11 2 [2, 3, 43]
    (prCons pc0 (prCons pc1 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc228 : Nat.Prime 1553 :=
  lower_lucas _ 11 3 [2, 97]
    (prCons pc0 (prCons pc24 prNil)) (by decide +kernel)
private theorem pc229 : Nat.Prime 1559 :=
  lower_lucas _ 11 19 [2, 19, 41]
    (prCons pc0 (prCons pc7 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc230 : Nat.Prime 1567 :=
  lower_lucas _ 11 3 [2, 3, 29]
    (prCons pc0 (prCons pc1 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc231 : Nat.Prime 1571 :=
  lower_lucas _ 11 2 [2, 5, 157]
    (prCons pc0 (prCons pc2 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc232 : Nat.Prime 1579 :=
  lower_lucas _ 11 3 [2, 3, 263]
    (prCons pc0 (prCons pc1 (prCons pc55 prNil))) (by decide +kernel)
private theorem pc233 : Nat.Prime 1583 :=
  lower_lucas _ 11 5 [2, 7, 113]
    (prCons pc0 (prCons pc3 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc234 : Nat.Prime 1597 :=
  lower_lucas _ 11 11 [2, 3, 7, 19]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc235 : Nat.Prime 1601 :=
  lower_lucas _ 11 3 [2, 5]
    (prCons pc0 (prCons pc2 prNil)) (by decide +kernel)
private theorem pc236 : Nat.Prime 1613 :=
  lower_lucas _ 11 3 [2, 13, 31]
    (prCons pc0 (prCons pc5 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc237 : Nat.Prime 1619 :=
  lower_lucas _ 11 2 [2, 809]
    (prCons pc0 (prCons pc138 prNil)) (by decide +kernel)
private theorem pc238 : Nat.Prime 1621 :=
  lower_lucas _ 11 2 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc239 : Nat.Prime 1627 :=
  lower_lucas _ 11 3 [2, 3, 271]
    (prCons pc0 (prCons pc1 (prCons pc57 prNil))) (by decide +kernel)
private theorem pc240 : Nat.Prime 1637 :=
  lower_lucas _ 11 2 [2, 409]
    (prCons pc0 (prCons pc79 prNil)) (by decide +kernel)
private theorem pc241 : Nat.Prime 1663 :=
  lower_lucas _ 11 3 [2, 3, 277]
    (prCons pc0 (prCons pc1 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc242 : Nat.Prime 1669 :=
  lower_lucas _ 11 2 [2, 3, 139]
    (prCons pc0 (prCons pc1 (prCons pc33 prNil))) (by decide +kernel)
private theorem pc243 : Nat.Prime 1693 :=
  lower_lucas _ 11 2 [2, 3, 47]
    (prCons pc0 (prCons pc1 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc244 : Nat.Prime 1697 :=
  lower_lucas _ 11 3 [2, 53]
    (prCons pc0 (prCons pc15 prNil)) (by decide +kernel)
private theorem pc245 : Nat.Prime 1699 :=
  lower_lucas _ 11 3 [2, 3, 283]
    (prCons pc0 (prCons pc1 (prCons pc60 prNil))) (by decide +kernel)
private theorem pc246 : Nat.Prime 1709 :=
  lower_lucas _ 11 3 [2, 7, 61]
    (prCons pc0 (prCons pc3 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc247 : Nat.Prime 1721 :=
  lower_lucas _ 11 3 [2, 5, 43]
    (prCons pc0 (prCons pc2 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc248 : Nat.Prime 1723 :=
  lower_lucas _ 11 3 [2, 3, 7, 41]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc249 : Nat.Prime 1733 :=
  lower_lucas _ 11 2 [2, 433]
    (prCons pc0 (prCons pc83 prNil)) (by decide +kernel)
private theorem pc250 : Nat.Prime 1741 :=
  lower_lucas _ 11 2 [2, 3, 5, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc251 : Nat.Prime 1747 :=
  lower_lucas _ 11 2 [2, 3, 97]
    (prCons pc0 (prCons pc1 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc252 : Nat.Prime 1753 :=
  lower_lucas _ 11 7 [2, 3, 73]
    (prCons pc0 (prCons pc1 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc253 : Nat.Prime 1759 :=
  lower_lucas _ 11 6 [2, 3, 293]
    (prCons pc0 (prCons pc1 (prCons pc61 prNil))) (by decide +kernel)
private theorem pc254 : Nat.Prime 1777 :=
  lower_lucas _ 11 5 [2, 3, 37]
    (prCons pc0 (prCons pc1 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc255 : Nat.Prime 1783 :=
  lower_lucas _ 11 10 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc256 : Nat.Prime 1789 :=
  lower_lucas _ 11 6 [2, 3, 149]
    (prCons pc0 (prCons pc1 (prCons pc34 prNil))) (by decide +kernel)
private theorem pc257 : Nat.Prime 1801 :=
  lower_lucas _ 11 11 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc258 : Nat.Prime 1811 :=
  lower_lucas _ 11 6 [2, 5, 181]
    (prCons pc0 (prCons pc2 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc259 : Nat.Prime 1831 :=
  lower_lucas _ 11 3 [2, 3, 5, 61]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc260 : Nat.Prime 1847 :=
  lower_lucas _ 11 5 [2, 13, 71]
    (prCons pc0 (prCons pc5 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc261 : Nat.Prime 1867 :=
  lower_lucas _ 11 2 [2, 3, 311]
    (prCons pc0 (prCons pc1 (prCons pc63 prNil))) (by decide +kernel)
private theorem pc262 : Nat.Prime 1873 :=
  lower_lucas _ 11 10 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc263 : Nat.Prime 1877 :=
  lower_lucas _ 11 2 [2, 7, 67]
    (prCons pc0 (prCons pc3 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc264 : Nat.Prime 1889 :=
  lower_lucas _ 11 3 [2, 59]
    (prCons pc0 (prCons pc16 prNil)) (by decide +kernel)
private theorem pc265 : Nat.Prime 1901 :=
  lower_lucas _ 11 2 [2, 5, 19]
    (prCons pc0 (prCons pc2 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc266 : Nat.Prime 1907 :=
  lower_lucas _ 11 2 [2, 953]
    (prCons pc0 (prCons pc158 prNil)) (by decide +kernel)
private theorem pc267 : Nat.Prime 1913 :=
  lower_lucas _ 11 3 [2, 239]
    (prCons pc0 (prCons pc51 prNil)) (by decide +kernel)
private theorem pc268 : Nat.Prime 1931 :=
  lower_lucas _ 11 2 [2, 5, 193]
    (prCons pc0 (prCons pc2 (prCons pc43 prNil))) (by decide +kernel)
private theorem pc269 : Nat.Prime 1933 :=
  lower_lucas _ 11 5 [2, 3, 7, 23]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc270 : Nat.Prime 1951 :=
  lower_lucas _ 11 3 [2, 3, 5, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc271 : Nat.Prime 1979 :=
  lower_lucas _ 11 2 [2, 23, 43]
    (prCons pc0 (prCons pc8 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc272 : Nat.Prime 1987 :=
  lower_lucas _ 11 2 [2, 3, 331]
    (prCons pc0 (prCons pc1 (prCons pc66 prNil))) (by decide +kernel)
private theorem pc273 : Nat.Prime 1993 :=
  lower_lucas _ 11 5 [2, 3, 83]
    (prCons pc0 (prCons pc1 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc274 : Nat.Prime 1997 :=
  lower_lucas _ 11 2 [2, 499]
    (prCons pc0 (prCons pc94 prNil)) (by decide +kernel)
private theorem pc275 : Nat.Prime 1999 :=
  lower_lucas _ 11 3 [2, 3, 37]
    (prCons pc0 (prCons pc1 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc276 : Nat.Prime 2003 :=
  lower_lucas _ 11 5 [2, 7, 11, 13]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc277 : Nat.Prime 2011 :=
  lower_lucas _ 11 3 [2, 3, 5, 67]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc278 : Nat.Prime 2027 :=
  lower_lucas _ 11 2 [2, 1013]
    (prCons pc0 (prCons pc164 prNil)) (by decide +kernel)
private theorem pc279 : Nat.Prime 2029 :=
  lower_lucas _ 11 2 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc280 : Nat.Prime 2039 :=
  lower_lucas _ 11 7 [2, 1019]
    (prCons pc0 (prCons pc165 prNil)) (by decide +kernel)
private theorem pc281 : Nat.Prime 2053 :=
  lower_lucas _ 12 2 [2, 3, 19]
    (prCons pc0 (prCons pc1 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc282 : Nat.Prime 2069 :=
  lower_lucas _ 12 2 [2, 11, 47]
    (prCons pc0 (prCons pc4 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc283 : Nat.Prime 2081 :=
  lower_lucas _ 12 3 [2, 5, 13]
    (prCons pc0 (prCons pc2 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc284 : Nat.Prime 2083 :=
  lower_lucas _ 12 2 [2, 3, 347]
    (prCons pc0 (prCons pc1 (prCons pc68 prNil))) (by decide +kernel)
private theorem pc285 : Nat.Prime 2099 :=
  lower_lucas _ 12 2 [2, 1049]
    (prCons pc0 (prCons pc170 prNil)) (by decide +kernel)
private theorem pc286 : Nat.Prime 2111 :=
  lower_lucas _ 12 7 [2, 5, 211]
    (prCons pc0 (prCons pc2 (prCons pc46 prNil))) (by decide +kernel)
private theorem pc287 : Nat.Prime 2129 :=
  lower_lucas _ 12 3 [2, 7, 19]
    (prCons pc0 (prCons pc3 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc288 : Nat.Prime 2141 :=
  lower_lucas _ 12 2 [2, 5, 107]
    (prCons pc0 (prCons pc2 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc289 : Nat.Prime 2143 :=
  lower_lucas _ 12 3 [2, 3, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc290 : Nat.Prime 2161 :=
  lower_lucas _ 12 23 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc291 : Nat.Prime 2221 :=
  lower_lucas _ 12 2 [2, 3, 5, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc292 : Nat.Prime 2237 :=
  lower_lucas _ 12 2 [2, 13, 43]
    (prCons pc0 (prCons pc5 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc293 : Nat.Prime 2243 :=
  lower_lucas _ 12 2 [2, 19, 59]
    (prCons pc0 (prCons pc7 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc294 : Nat.Prime 2251 :=
  lower_lucas _ 12 7 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc295 : Nat.Prime 2273 :=
  lower_lucas _ 12 3 [2, 71]
    (prCons pc0 (prCons pc19 prNil)) (by decide +kernel)
private theorem pc296 : Nat.Prime 2287 :=
  lower_lucas _ 12 19 [2, 3, 127]
    (prCons pc0 (prCons pc1 (prCons pc30 prNil))) (by decide +kernel)
private theorem pc297 : Nat.Prime 2293 :=
  lower_lucas _ 12 2 [2, 3, 191]
    (prCons pc0 (prCons pc1 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc298 : Nat.Prime 2311 :=
  lower_lucas _ 12 3 [2, 3, 5, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 prNil))))) (by decide +kernel)
private theorem pc299 : Nat.Prime 2347 :=
  lower_lucas _ 12 3 [2, 3, 17, 23]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc300 : Nat.Prime 2351 :=
  lower_lucas _ 12 13 [2, 5, 47]
    (prCons pc0 (prCons pc2 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc301 : Nat.Prime 2371 :=
  lower_lucas _ 12 2 [2, 3, 5, 79]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc302 : Nat.Prime 2377 :=
  lower_lucas _ 12 5 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc303 : Nat.Prime 2381 :=
  lower_lucas _ 12 3 [2, 5, 7, 17]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc304 : Nat.Prime 2393 :=
  lower_lucas _ 12 3 [2, 13, 23]
    (prCons pc0 (prCons pc5 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc305 : Nat.Prime 2411 :=
  lower_lucas _ 12 6 [2, 5, 241]
    (prCons pc0 (prCons pc2 (prCons pc52 prNil))) (by decide +kernel)
private theorem pc306 : Nat.Prime 2441 :=
  lower_lucas _ 12 6 [2, 5, 61]
    (prCons pc0 (prCons pc2 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc307 : Nat.Prime 2447 :=
  lower_lucas _ 12 5 [2, 1223]
    (prCons pc0 (prCons pc191 prNil)) (by decide +kernel)
private theorem pc308 : Nat.Prime 2467 :=
  lower_lucas _ 12 2 [2, 3, 137]
    (prCons pc0 (prCons pc1 (prCons pc32 prNil))) (by decide +kernel)
private theorem pc309 : Nat.Prime 2477 :=
  lower_lucas _ 12 2 [2, 619]
    (prCons pc0 (prCons pc113 prNil)) (by decide +kernel)
private theorem pc310 : Nat.Prime 2521 :=
  lower_lucas _ 12 17 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc311 : Nat.Prime 2549 :=
  lower_lucas _ 12 2 [2, 7, 13]
    (prCons pc0 (prCons pc3 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc312 : Nat.Prime 2579 :=
  lower_lucas _ 12 2 [2, 1289]
    (prCons pc0 (prCons pc199 prNil)) (by decide +kernel)
private theorem pc313 : Nat.Prime 2593 :=
  lower_lucas _ 12 7 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc314 : Nat.Prime 2609 :=
  lower_lucas _ 12 3 [2, 163]
    (prCons pc0 (prCons pc37 prNil)) (by decide +kernel)
private theorem pc315 : Nat.Prime 2621 :=
  lower_lucas _ 12 2 [2, 5, 131]
    (prCons pc0 (prCons pc2 (prCons pc31 prNil))) (by decide +kernel)
private theorem pc316 : Nat.Prime 2647 :=
  lower_lucas _ 12 3 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc317 : Nat.Prime 2663 :=
  lower_lucas _ 12 5 [2, 11]
    (prCons pc0 (prCons pc4 prNil)) (by decide +kernel)
private theorem pc318 : Nat.Prime 2671 :=
  lower_lucas _ 12 7 [2, 3, 5, 89]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc319 : Nat.Prime 2677 :=
  lower_lucas _ 12 2 [2, 3, 223]
    (prCons pc0 (prCons pc1 (prCons pc47 prNil))) (by decide +kernel)
private theorem pc320 : Nat.Prime 2683 :=
  lower_lucas _ 12 2 [2, 3, 149]
    (prCons pc0 (prCons pc1 (prCons pc34 prNil))) (by decide +kernel)
private theorem pc321 : Nat.Prime 2689 :=
  lower_lucas _ 12 19 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc322 : Nat.Prime 2693 :=
  lower_lucas _ 12 2 [2, 673]
    (prCons pc0 (prCons pc120 prNil)) (by decide +kernel)
private theorem pc323 : Nat.Prime 2711 :=
  lower_lucas _ 12 7 [2, 5, 271]
    (prCons pc0 (prCons pc2 (prCons pc57 prNil))) (by decide +kernel)
private theorem pc324 : Nat.Prime 2713 :=
  lower_lucas _ 12 5 [2, 3, 113]
    (prCons pc0 (prCons pc1 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc325 : Nat.Prime 2719 :=
  lower_lucas _ 12 3 [2, 3, 151]
    (prCons pc0 (prCons pc1 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc326 : Nat.Prime 2741 :=
  lower_lucas _ 12 2 [2, 5, 137]
    (prCons pc0 (prCons pc2 (prCons pc32 prNil))) (by decide +kernel)
private theorem pc327 : Nat.Prime 2749 :=
  lower_lucas _ 12 6 [2, 3, 229]
    (prCons pc0 (prCons pc1 (prCons pc49 prNil))) (by decide +kernel)
private theorem pc328 : Nat.Prime 2753 :=
  lower_lucas _ 12 3 [2, 43]
    (prCons pc0 (prCons pc13 prNil)) (by decide +kernel)
private theorem pc329 : Nat.Prime 2777 :=
  lower_lucas _ 12 3 [2, 347]
    (prCons pc0 (prCons pc68 prNil)) (by decide +kernel)
private theorem pc330 : Nat.Prime 2789 :=
  lower_lucas _ 12 2 [2, 17, 41]
    (prCons pc0 (prCons pc6 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc331 : Nat.Prime 2797 :=
  lower_lucas _ 12 2 [2, 3, 233]
    (prCons pc0 (prCons pc1 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc332 : Nat.Prime 2803 :=
  lower_lucas _ 12 2 [2, 3, 467]
    (prCons pc0 (prCons pc1 (prCons pc90 prNil))) (by decide +kernel)
private theorem pc333 : Nat.Prime 2819 :=
  lower_lucas _ 12 2 [2, 1409]
    (prCons pc0 (prCons pc209 prNil)) (by decide +kernel)
private theorem pc334 : Nat.Prime 2833 :=
  lower_lucas _ 12 5 [2, 3, 59]
    (prCons pc0 (prCons pc1 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc335 : Nat.Prime 2843 :=
  lower_lucas _ 12 2 [2, 7, 29]
    (prCons pc0 (prCons pc3 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc336 : Nat.Prime 2887 :=
  lower_lucas _ 12 5 [2, 3, 13, 37]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc337 : Nat.Prime 2897 :=
  lower_lucas _ 12 3 [2, 181]
    (prCons pc0 (prCons pc41 prNil)) (by decide +kernel)
private theorem pc338 : Nat.Prime 2927 :=
  lower_lucas _ 12 5 [2, 7, 11, 19]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc339 : Nat.Prime 2939 :=
  lower_lucas _ 12 2 [2, 13, 113]
    (prCons pc0 (prCons pc5 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc340 : Nat.Prime 2953 :=
  lower_lucas _ 12 13 [2, 3, 41]
    (prCons pc0 (prCons pc1 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc341 : Nat.Prime 2957 :=
  lower_lucas _ 12 2 [2, 739]
    (prCons pc0 (prCons pc129 prNil)) (by decide +kernel)
private theorem pc342 : Nat.Prime 2963 :=
  lower_lucas _ 12 2 [2, 1481]
    (prCons pc0 (prCons pc219 prNil)) (by decide +kernel)
private theorem pc343 : Nat.Prime 2969 :=
  lower_lucas _ 12 3 [2, 7, 53]
    (prCons pc0 (prCons pc3 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc344 : Nat.Prime 3023 :=
  lower_lucas _ 12 5 [2, 1511]
    (prCons pc0 (prCons pc224 prNil)) (by decide +kernel)
private theorem pc345 : Nat.Prime 3041 :=
  lower_lucas _ 12 3 [2, 5, 19]
    (prCons pc0 (prCons pc2 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc346 : Nat.Prime 3061 :=
  lower_lucas _ 12 6 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc347 : Nat.Prime 3067 :=
  lower_lucas _ 12 2 [2, 3, 7, 73]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc348 : Nat.Prime 3079 :=
  lower_lucas _ 12 6 [2, 3, 19]
    (prCons pc0 (prCons pc1 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc349 : Nat.Prime 3089 :=
  lower_lucas _ 12 3 [2, 193]
    (prCons pc0 (prCons pc43 prNil)) (by decide +kernel)
private theorem pc350 : Nat.Prime 3109 :=
  lower_lucas _ 12 6 [2, 3, 7, 37]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc351 : Nat.Prime 3137 :=
  lower_lucas _ 12 3 [2, 7]
    (prCons pc0 (prCons pc3 prNil)) (by decide +kernel)
private theorem pc352 : Nat.Prime 3169 :=
  lower_lucas _ 12 7 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc353 : Nat.Prime 3181 :=
  lower_lucas _ 12 7 [2, 3, 5, 53]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc354 : Nat.Prime 3191 :=
  lower_lucas _ 12 11 [2, 5, 11, 29]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc355 : Nat.Prime 3203 :=
  lower_lucas _ 12 2 [2, 1601]
    (prCons pc0 (prCons pc235 prNil)) (by decide +kernel)
private theorem pc356 : Nat.Prime 3229 :=
  lower_lucas _ 12 6 [2, 3, 269]
    (prCons pc0 (prCons pc1 (prCons pc56 prNil))) (by decide +kernel)
private theorem pc357 : Nat.Prime 3259 :=
  lower_lucas _ 12 3 [2, 3, 181]
    (prCons pc0 (prCons pc1 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc358 : Nat.Prime 3271 :=
  lower_lucas _ 12 3 [2, 3, 5, 109]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc359 : Nat.Prime 3301 :=
  lower_lucas _ 12 6 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc360 : Nat.Prime 3307 :=
  lower_lucas _ 12 2 [2, 3, 19, 29]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc361 : Nat.Prime 3319 :=
  lower_lucas _ 12 6 [2, 3, 7, 79]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc362 : Nat.Prime 3323 :=
  lower_lucas _ 12 2 [2, 11, 151]
    (prCons pc0 (prCons pc4 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc363 : Nat.Prime 3329 :=
  lower_lucas _ 12 3 [2, 13]
    (prCons pc0 (prCons pc5 prNil)) (by decide +kernel)
private theorem pc364 : Nat.Prime 3331 :=
  lower_lucas _ 12 3 [2, 3, 5, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc365 : Nat.Prime 3359 :=
  lower_lucas _ 12 11 [2, 23, 73]
    (prCons pc0 (prCons pc8 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc366 : Nat.Prime 3373 :=
  lower_lucas _ 12 5 [2, 3, 281]
    (prCons pc0 (prCons pc1 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc367 : Nat.Prime 3391 :=
  lower_lucas _ 12 3 [2, 3, 5, 113]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc29 prNil)))) (by decide +kernel)
private theorem pc368 : Nat.Prime 3407 :=
  lower_lucas _ 12 5 [2, 13, 131]
    (prCons pc0 (prCons pc5 (prCons pc31 prNil))) (by decide +kernel)
private theorem pc369 : Nat.Prime 3413 :=
  lower_lucas _ 12 2 [2, 853]
    (prCons pc0 (prCons pc144 prNil)) (by decide +kernel)
private theorem pc370 : Nat.Prime 3449 :=
  lower_lucas _ 12 3 [2, 431]
    (prCons pc0 (prCons pc82 prNil)) (by decide +kernel)
private theorem pc371 : Nat.Prime 3457 :=
  lower_lucas _ 12 7 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc372 : Nat.Prime 3463 :=
  lower_lucas _ 12 3 [2, 3, 577]
    (prCons pc0 (prCons pc1 (prCons pc105 prNil))) (by decide +kernel)
private theorem pc373 : Nat.Prime 3467 :=
  lower_lucas _ 12 2 [2, 1733]
    (prCons pc0 (prCons pc249 prNil)) (by decide +kernel)
private theorem pc374 : Nat.Prime 3469 :=
  lower_lucas _ 12 2 [2, 3, 17]
    (prCons pc0 (prCons pc1 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc375 : Nat.Prime 3491 :=
  lower_lucas _ 12 2 [2, 5, 349]
    (prCons pc0 (prCons pc2 (prCons pc69 prNil))) (by decide +kernel)
private theorem pc376 : Nat.Prime 3517 :=
  lower_lucas _ 12 2 [2, 3, 293]
    (prCons pc0 (prCons pc1 (prCons pc61 prNil))) (by decide +kernel)
private theorem pc377 : Nat.Prime 3533 :=
  lower_lucas _ 12 2 [2, 883]
    (prCons pc0 (prCons pc149 prNil)) (by decide +kernel)
private theorem pc378 : Nat.Prime 3541 :=
  lower_lucas _ 12 7 [2, 3, 5, 59]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc379 : Nat.Prime 3583 :=
  lower_lucas _ 12 3 [2, 3, 199]
    (prCons pc0 (prCons pc1 (prCons pc45 prNil))) (by decide +kernel)
private theorem pc380 : Nat.Prime 3607 :=
  lower_lucas _ 12 5 [2, 3, 601]
    (prCons pc0 (prCons pc1 (prCons pc109 prNil))) (by decide +kernel)
private theorem pc381 : Nat.Prime 3623 :=
  lower_lucas _ 12 5 [2, 1811]
    (prCons pc0 (prCons pc258 prNil)) (by decide +kernel)
private theorem pc382 : Nat.Prime 3637 :=
  lower_lucas _ 12 2 [2, 3, 101]
    (prCons pc0 (prCons pc1 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc383 : Nat.Prime 3671 :=
  lower_lucas _ 12 13 [2, 5, 367]
    (prCons pc0 (prCons pc2 (prCons pc72 prNil))) (by decide +kernel)
private theorem pc384 : Nat.Prime 3673 :=
  lower_lucas _ 12 5 [2, 3, 17]
    (prCons pc0 (prCons pc1 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc385 : Nat.Prime 3697 :=
  lower_lucas _ 12 5 [2, 3, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc386 : Nat.Prime 3719 :=
  lower_lucas _ 12 7 [2, 11, 13]
    (prCons pc0 (prCons pc4 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc387 : Nat.Prime 3739 :=
  lower_lucas _ 12 7 [2, 3, 7, 89]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc388 : Nat.Prime 3821 :=
  lower_lucas _ 12 3 [2, 5, 191]
    (prCons pc0 (prCons pc2 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc389 : Nat.Prime 3823 :=
  lower_lucas _ 12 3 [2, 3, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc390 : Nat.Prime 3881 :=
  lower_lucas _ 12 13 [2, 5, 97]
    (prCons pc0 (prCons pc2 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc391 : Nat.Prime 3889 :=
  lower_lucas _ 12 11 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc392 : Nat.Prime 3919 :=
  lower_lucas _ 12 3 [2, 3, 653]
    (prCons pc0 (prCons pc1 (prCons pc117 prNil))) (by decide +kernel)
private theorem pc393 : Nat.Prime 3989 :=
  lower_lucas _ 12 2 [2, 997]
    (prCons pc0 (prCons pc162 prNil)) (by decide +kernel)
private theorem pc394 : Nat.Prime 4001 :=
  lower_lucas _ 12 3 [2, 5]
    (prCons pc0 (prCons pc2 prNil)) (by decide +kernel)
private theorem pc395 : Nat.Prime 4007 :=
  lower_lucas _ 12 5 [2, 2003]
    (prCons pc0 (prCons pc276 prNil)) (by decide +kernel)
private theorem pc396 : Nat.Prime 4027 :=
  lower_lucas _ 12 3 [2, 3, 11, 61]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc397 : Nat.Prime 4051 :=
  lower_lucas _ 12 10 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc398 : Nat.Prime 4073 :=
  lower_lucas _ 12 3 [2, 509]
    (prCons pc0 (prCons pc96 prNil)) (by decide +kernel)
private theorem pc399 : Nat.Prime 4079 :=
  lower_lucas _ 12 11 [2, 2039]
    (prCons pc0 (prCons pc280 prNil)) (by decide +kernel)
private theorem pc400 : Nat.Prime 4091 :=
  lower_lucas _ 12 2 [2, 5, 409]
    (prCons pc0 (prCons pc2 (prCons pc79 prNil))) (by decide +kernel)
private theorem pc401 : Nat.Prime 4093 :=
  lower_lucas _ 12 2 [2, 3, 11, 31]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc402 : Nat.Prime 4153 :=
  lower_lucas _ 13 5 [2, 3, 173]
    (prCons pc0 (prCons pc1 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc403 : Nat.Prime 4177 :=
  lower_lucas _ 13 5 [2, 3, 29]
    (prCons pc0 (prCons pc1 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc404 : Nat.Prime 4211 :=
  lower_lucas _ 13 6 [2, 5, 421]
    (prCons pc0 (prCons pc2 (prCons pc81 prNil))) (by decide +kernel)
private theorem pc405 : Nat.Prime 4217 :=
  lower_lucas _ 13 3 [2, 17, 31]
    (prCons pc0 (prCons pc6 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc406 : Nat.Prime 4243 :=
  lower_lucas _ 13 2 [2, 3, 7, 101]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc407 : Nat.Prime 4273 :=
  lower_lucas _ 13 5 [2, 3, 89]
    (prCons pc0 (prCons pc1 (prCons pc23 prNil))) (by decide +kernel)
private theorem pc408 : Nat.Prime 4283 :=
  lower_lucas _ 13 2 [2, 2141]
    (prCons pc0 (prCons pc288 prNil)) (by decide +kernel)
private theorem pc409 : Nat.Prime 4349 :=
  lower_lucas _ 13 2 [2, 1087]
    (prCons pc0 (prCons pc175 prNil)) (by decide +kernel)
private theorem pc410 : Nat.Prime 4357 :=
  lower_lucas _ 13 2 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc411 : Nat.Prime 4373 :=
  lower_lucas _ 13 2 [2, 1093]
    (prCons pc0 (prCons pc177 prNil)) (by decide +kernel)
private theorem pc412 : Nat.Prime 4391 :=
  lower_lucas _ 13 14 [2, 5, 439]
    (prCons pc0 (prCons pc2 (prCons pc84 prNil))) (by decide +kernel)
private theorem pc413 : Nat.Prime 4409 :=
  lower_lucas _ 13 3 [2, 19, 29]
    (prCons pc0 (prCons pc7 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc414 : Nat.Prime 4421 :=
  lower_lucas _ 13 3 [2, 5, 13, 17]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc415 : Nat.Prime 4423 :=
  lower_lucas _ 13 3 [2, 3, 11, 67]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc416 : Nat.Prime 4447 :=
  lower_lucas _ 13 3 [2, 3, 13, 19]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc417 : Nat.Prime 4457 :=
  lower_lucas _ 13 3 [2, 557]
    (prCons pc0 (prCons pc101 prNil)) (by decide +kernel)
private theorem pc418 : Nat.Prime 4463 :=
  lower_lucas _ 13 5 [2, 23, 97]
    (prCons pc0 (prCons pc8 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc419 : Nat.Prime 4481 :=
  lower_lucas _ 13 3 [2, 5, 7]
    (prCons pc0 (prCons pc2 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc420 : Nat.Prime 4493 :=
  lower_lucas _ 13 2 [2, 1123]
    (prCons pc0 (prCons pc182 prNil)) (by decide +kernel)
private theorem pc421 : Nat.Prime 4513 :=
  lower_lucas _ 13 7 [2, 3, 47]
    (prCons pc0 (prCons pc1 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc422 : Nat.Prime 4517 :=
  lower_lucas _ 13 2 [2, 1129]
    (prCons pc0 (prCons pc183 prNil)) (by decide +kernel)
private theorem pc423 : Nat.Prime 4549 :=
  lower_lucas _ 13 6 [2, 3, 379]
    (prCons pc0 (prCons pc1 (prCons pc74 prNil))) (by decide +kernel)
private theorem pc424 : Nat.Prime 4567 :=
  lower_lucas _ 13 3 [2, 3, 761]
    (prCons pc0 (prCons pc1 (prCons pc133 prNil))) (by decide +kernel)
private theorem pc425 : Nat.Prime 4597 :=
  lower_lucas _ 13 5 [2, 3, 383]
    (prCons pc0 (prCons pc1 (prCons pc75 prNil))) (by decide +kernel)
private theorem pc426 : Nat.Prime 4637 :=
  lower_lucas _ 13 2 [2, 19, 61]
    (prCons pc0 (prCons pc7 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc427 : Nat.Prime 4643 :=
  lower_lucas _ 13 5 [2, 11, 211]
    (prCons pc0 (prCons pc4 (prCons pc46 prNil))) (by decide +kernel)
private theorem pc428 : Nat.Prime 4649 :=
  lower_lucas _ 13 3 [2, 7, 83]
    (prCons pc0 (prCons pc3 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc429 : Nat.Prime 4663 :=
  lower_lucas _ 13 3 [2, 3, 7, 37]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc430 : Nat.Prime 4673 :=
  lower_lucas _ 13 3 [2, 73]
    (prCons pc0 (prCons pc20 prNil)) (by decide +kernel)
private theorem pc431 : Nat.Prime 4691 :=
  lower_lucas _ 13 2 [2, 5, 7, 67]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc432 : Nat.Prime 4703 :=
  lower_lucas _ 13 5 [2, 2351]
    (prCons pc0 (prCons pc300 prNil)) (by decide +kernel)
private theorem pc433 : Nat.Prime 4751 :=
  lower_lucas _ 13 19 [2, 5, 19]
    (prCons pc0 (prCons pc2 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc434 : Nat.Prime 4813 :=
  lower_lucas _ 13 2 [2, 3, 401]
    (prCons pc0 (prCons pc1 (prCons pc78 prNil))) (by decide +kernel)
private theorem pc435 : Nat.Prime 4817 :=
  lower_lucas _ 13 3 [2, 7, 43]
    (prCons pc0 (prCons pc3 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc436 : Nat.Prime 4877 :=
  lower_lucas _ 13 2 [2, 23, 53]
    (prCons pc0 (prCons pc8 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc437 : Nat.Prime 4967 :=
  lower_lucas _ 13 5 [2, 13, 191]
    (prCons pc0 (prCons pc5 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc438 : Nat.Prime 4969 :=
  lower_lucas _ 13 11 [2, 3, 23]
    (prCons pc0 (prCons pc1 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc439 : Nat.Prime 5011 :=
  lower_lucas _ 13 2 [2, 3, 5, 167]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc38 prNil)))) (by decide +kernel)
private theorem pc440 : Nat.Prime 5059 :=
  lower_lucas _ 13 2 [2, 3, 281]
    (prCons pc0 (prCons pc1 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc441 : Nat.Prime 5099 :=
  lower_lucas _ 13 2 [2, 2549]
    (prCons pc0 (prCons pc311 prNil)) (by decide +kernel)
private theorem pc442 : Nat.Prime 5147 :=
  lower_lucas _ 13 2 [2, 31, 83]
    (prCons pc0 (prCons pc10 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc443 : Nat.Prime 5167 :=
  lower_lucas _ 13 6 [2, 3, 7, 41]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc444 : Nat.Prime 5197 :=
  lower_lucas _ 13 7 [2, 3, 433]
    (prCons pc0 (prCons pc1 (prCons pc83 prNil))) (by decide +kernel)
private theorem pc445 : Nat.Prime 5231 :=
  lower_lucas _ 13 7 [2, 5, 523]
    (prCons pc0 (prCons pc2 (prCons pc98 prNil))) (by decide +kernel)
private theorem pc446 : Nat.Prime 5233 :=
  lower_lucas _ 13 10 [2, 3, 109]
    (prCons pc0 (prCons pc1 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc447 : Nat.Prime 5279 :=
  lower_lucas _ 13 7 [2, 7, 13, 29]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc448 : Nat.Prime 5303 :=
  lower_lucas _ 13 5 [2, 11, 241]
    (prCons pc0 (prCons pc4 (prCons pc52 prNil))) (by decide +kernel)
private theorem pc449 : Nat.Prime 5309 :=
  lower_lucas _ 13 2 [2, 1327]
    (prCons pc0 (prCons pc203 prNil)) (by decide +kernel)
private theorem pc450 : Nat.Prime 5323 :=
  lower_lucas _ 13 5 [2, 3, 887]
    (prCons pc0 (prCons pc1 (prCons pc150 prNil))) (by decide +kernel)
private theorem pc451 : Nat.Prime 5347 :=
  lower_lucas _ 13 3 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc452 : Nat.Prime 5351 :=
  lower_lucas _ 13 11 [2, 5, 107]
    (prCons pc0 (prCons pc2 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc453 : Nat.Prime 5407 :=
  lower_lucas _ 13 3 [2, 3, 17, 53]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc454 : Nat.Prime 5419 :=
  lower_lucas _ 13 3 [2, 3, 7, 43]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc455 : Nat.Prime 5437 :=
  lower_lucas _ 13 5 [2, 3, 151]
    (prCons pc0 (prCons pc1 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc456 : Nat.Prime 5503 :=
  lower_lucas _ 13 3 [2, 3, 7, 131]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc31 prNil)))) (by decide +kernel)
private theorem pc457 : Nat.Prime 5557 :=
  lower_lucas _ 13 2 [2, 3, 463]
    (prCons pc0 (prCons pc1 (prCons pc89 prNil))) (by decide +kernel)
private theorem pc458 : Nat.Prime 5569 :=
  lower_lucas _ 13 13 [2, 3, 29]
    (prCons pc0 (prCons pc1 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc459 : Nat.Prime 5653 :=
  lower_lucas _ 13 5 [2, 3, 157]
    (prCons pc0 (prCons pc1 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc460 : Nat.Prime 5659 :=
  lower_lucas _ 13 2 [2, 3, 23, 41]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc461 : Nat.Prime 5669 :=
  lower_lucas _ 13 3 [2, 13, 109]
    (prCons pc0 (prCons pc5 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc462 : Nat.Prime 5683 :=
  lower_lucas _ 13 2 [2, 3, 947]
    (prCons pc0 (prCons pc1 (prCons pc157 prNil))) (by decide +kernel)
private theorem pc463 : Nat.Prime 5693 :=
  lower_lucas _ 13 2 [2, 1423]
    (prCons pc0 (prCons pc210 prNil)) (by decide +kernel)
private theorem pc464 : Nat.Prime 5737 :=
  lower_lucas _ 13 5 [2, 3, 239]
    (prCons pc0 (prCons pc1 (prCons pc51 prNil))) (by decide +kernel)
private theorem pc465 : Nat.Prime 5749 :=
  lower_lucas _ 13 2 [2, 3, 479]
    (prCons pc0 (prCons pc1 (prCons pc91 prNil))) (by decide +kernel)
private theorem pc466 : Nat.Prime 5779 :=
  lower_lucas _ 13 2 [2, 3, 107]
    (prCons pc0 (prCons pc1 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc467 : Nat.Prime 5801 :=
  lower_lucas _ 13 3 [2, 5, 29]
    (prCons pc0 (prCons pc2 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc468 : Nat.Prime 5813 :=
  lower_lucas _ 13 2 [2, 1453]
    (prCons pc0 (prCons pc216 prNil)) (by decide +kernel)
private theorem pc469 : Nat.Prime 5821 :=
  lower_lucas _ 13 6 [2, 3, 5, 97]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc470 : Nat.Prime 5857 :=
  lower_lucas _ 13 7 [2, 3, 61]
    (prCons pc0 (prCons pc1 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc471 : Nat.Prime 5861 :=
  lower_lucas _ 13 3 [2, 5, 293]
    (prCons pc0 (prCons pc2 (prCons pc61 prNil))) (by decide +kernel)
private theorem pc472 : Nat.Prime 5879 :=
  lower_lucas _ 13 11 [2, 2939]
    (prCons pc0 (prCons pc339 prNil)) (by decide +kernel)
private theorem pc473 : Nat.Prime 5903 :=
  lower_lucas _ 13 5 [2, 13, 227]
    (prCons pc0 (prCons pc5 (prCons pc48 prNil))) (by decide +kernel)
private theorem pc474 : Nat.Prime 5927 :=
  lower_lucas _ 13 5 [2, 2963]
    (prCons pc0 (prCons pc342 prNil)) (by decide +kernel)
private theorem pc475 : Nat.Prime 5939 :=
  lower_lucas _ 13 2 [2, 2969]
    (prCons pc0 (prCons pc343 prNil)) (by decide +kernel)
private theorem pc476 : Nat.Prime 5953 :=
  lower_lucas _ 13 7 [2, 3, 31]
    (prCons pc0 (prCons pc1 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc477 : Nat.Prime 5981 :=
  lower_lucas _ 13 3 [2, 5, 13, 23]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc478 : Nat.Prime 6007 :=
  lower_lucas _ 13 3 [2, 3, 7, 11, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc5 prNil))))) (by decide +kernel)
private theorem pc479 : Nat.Prime 6043 :=
  lower_lucas _ 13 5 [2, 3, 19, 53]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc480 : Nat.Prime 6053 :=
  lower_lucas _ 13 2 [2, 17, 89]
    (prCons pc0 (prCons pc6 (prCons pc23 prNil))) (by decide +kernel)
private theorem pc481 : Nat.Prime 6079 :=
  lower_lucas _ 13 17 [2, 3, 1013]
    (prCons pc0 (prCons pc1 (prCons pc164 prNil))) (by decide +kernel)
private theorem pc482 : Nat.Prime 6091 :=
  lower_lucas _ 13 7 [2, 3, 5, 7, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc9 prNil))))) (by decide +kernel)
private theorem pc483 : Nat.Prime 6131 :=
  lower_lucas _ 13 2 [2, 5, 613]
    (prCons pc0 (prCons pc2 (prCons pc111 prNil))) (by decide +kernel)
private theorem pc484 : Nat.Prime 6133 :=
  lower_lucas _ 13 5 [2, 3, 7, 73]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc485 : Nat.Prime 6163 :=
  lower_lucas _ 13 3 [2, 3, 13, 79]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc486 : Nat.Prime 6173 :=
  lower_lucas _ 13 2 [2, 1543]
    (prCons pc0 (prCons pc226 prNil)) (by decide +kernel)
private theorem pc487 : Nat.Prime 6263 :=
  lower_lucas _ 13 5 [2, 31, 101]
    (prCons pc0 (prCons pc10 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc488 : Nat.Prime 6277 :=
  lower_lucas _ 13 2 [2, 3, 523]
    (prCons pc0 (prCons pc1 (prCons pc98 prNil))) (by decide +kernel)
private theorem pc489 : Nat.Prime 6287 :=
  lower_lucas _ 13 7 [2, 7, 449]
    (prCons pc0 (prCons pc3 (prCons pc86 prNil))) (by decide +kernel)
private theorem pc490 : Nat.Prime 6337 :=
  lower_lucas _ 13 10 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc491 : Nat.Prime 6379 :=
  lower_lucas _ 13 2 [2, 3, 1063]
    (prCons pc0 (prCons pc1 (prCons pc173 prNil))) (by decide +kernel)
private theorem pc492 : Nat.Prime 6389 :=
  lower_lucas _ 13 2 [2, 1597]
    (prCons pc0 (prCons pc234 prNil)) (by decide +kernel)
private theorem pc493 : Nat.Prime 6449 :=
  lower_lucas _ 13 3 [2, 13, 31]
    (prCons pc0 (prCons pc5 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc494 : Nat.Prime 6481 :=
  lower_lucas _ 13 7 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc495 : Nat.Prime 6491 :=
  lower_lucas _ 13 2 [2, 5, 11, 59]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc496 : Nat.Prime 6547 :=
  lower_lucas _ 13 2 [2, 3, 1091]
    (prCons pc0 (prCons pc1 (prCons pc176 prNil))) (by decide +kernel)
private theorem pc497 : Nat.Prime 6553 :=
  lower_lucas _ 13 10 [2, 3, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc498 : Nat.Prime 6577 :=
  lower_lucas _ 13 5 [2, 3, 137]
    (prCons pc0 (prCons pc1 (prCons pc32 prNil))) (by decide +kernel)
private theorem pc499 : Nat.Prime 6637 :=
  lower_lucas _ 13 2 [2, 3, 7, 79]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc500 : Nat.Prime 6653 :=
  lower_lucas _ 13 2 [2, 1663]
    (prCons pc0 (prCons pc241 prNil)) (by decide +kernel)
private theorem pc501 : Nat.Prime 6701 :=
  lower_lucas _ 13 2 [2, 5, 67]
    (prCons pc0 (prCons pc2 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc502 : Nat.Prime 6719 :=
  lower_lucas _ 13 11 [2, 3359]
    (prCons pc0 (prCons pc365 prNil)) (by decide +kernel)
private theorem pc503 : Nat.Prime 6737 :=
  lower_lucas _ 13 3 [2, 421]
    (prCons pc0 (prCons pc81 prNil)) (by decide +kernel)
private theorem pc504 : Nat.Prime 6793 :=
  lower_lucas _ 13 10 [2, 3, 283]
    (prCons pc0 (prCons pc1 (prCons pc60 prNil))) (by decide +kernel)
private theorem pc505 : Nat.Prime 6803 :=
  lower_lucas _ 13 2 [2, 19, 179]
    (prCons pc0 (prCons pc7 (prCons pc40 prNil))) (by decide +kernel)
private theorem pc506 : Nat.Prime 6827 :=
  lower_lucas _ 13 2 [2, 3413]
    (prCons pc0 (prCons pc369 prNil)) (by decide +kernel)
private theorem pc507 : Nat.Prime 6841 :=
  lower_lucas _ 13 22 [2, 3, 5, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc508 : Nat.Prime 6911 :=
  lower_lucas _ 13 7 [2, 5, 691]
    (prCons pc0 (prCons pc2 (prCons pc123 prNil))) (by decide +kernel)
private theorem pc509 : Nat.Prime 6971 :=
  lower_lucas _ 13 2 [2, 5, 17, 41]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc510 : Nat.Prime 6977 :=
  lower_lucas _ 13 3 [2, 109]
    (prCons pc0 (prCons pc28 prNil)) (by decide +kernel)
private theorem pc511 : Nat.Prime 6983 :=
  lower_lucas _ 13 5 [2, 3491]
    (prCons pc0 (prCons pc375 prNil)) (by decide +kernel)
private theorem pc512 : Nat.Prime 6991 :=
  lower_lucas _ 13 6 [2, 3, 5, 233]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc50 prNil)))) (by decide +kernel)
private theorem pc513 : Nat.Prime 7001 :=
  lower_lucas _ 13 3 [2, 5, 7]
    (prCons pc0 (prCons pc2 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc514 : Nat.Prime 7027 :=
  lower_lucas _ 13 2 [2, 3, 1171]
    (prCons pc0 (prCons pc1 (prCons pc187 prNil))) (by decide +kernel)
private theorem pc515 : Nat.Prime 7043 :=
  lower_lucas _ 13 2 [2, 7, 503]
    (prCons pc0 (prCons pc3 (prCons pc95 prNil))) (by decide +kernel)
private theorem pc516 : Nat.Prime 7109 :=
  lower_lucas _ 13 2 [2, 1777]
    (prCons pc0 (prCons pc254 prNil)) (by decide +kernel)
private theorem pc517 : Nat.Prime 7151 :=
  lower_lucas _ 13 7 [2, 5, 11, 13]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc518 : Nat.Prime 7177 :=
  lower_lucas _ 13 10 [2, 3, 13, 23]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc519 : Nat.Prime 7193 :=
  lower_lucas _ 13 3 [2, 29, 31]
    (prCons pc0 (prCons pc9 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc520 : Nat.Prime 7219 :=
  lower_lucas _ 13 2 [2, 3, 401]
    (prCons pc0 (prCons pc1 (prCons pc78 prNil))) (by decide +kernel)
private theorem pc521 : Nat.Prime 7247 :=
  lower_lucas _ 13 5 [2, 3623]
    (prCons pc0 (prCons pc381 prNil)) (by decide +kernel)
private theorem pc522 : Nat.Prime 7253 :=
  lower_lucas _ 13 2 [2, 7, 37]
    (prCons pc0 (prCons pc3 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc523 : Nat.Prime 7349 :=
  lower_lucas _ 13 2 [2, 11, 167]
    (prCons pc0 (prCons pc4 (prCons pc38 prNil))) (by decide +kernel)
private theorem pc524 : Nat.Prime 7369 :=
  lower_lucas _ 13 7 [2, 3, 307]
    (prCons pc0 (prCons pc1 (prCons pc62 prNil))) (by decide +kernel)
private theorem pc525 : Nat.Prime 7433 :=
  lower_lucas _ 13 3 [2, 929]
    (prCons pc0 (prCons pc154 prNil)) (by decide +kernel)
private theorem pc526 : Nat.Prime 7477 :=
  lower_lucas _ 13 2 [2, 3, 7, 89]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc527 : Nat.Prime 7541 :=
  lower_lucas _ 13 2 [2, 5, 13, 29]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc528 : Nat.Prime 7547 :=
  lower_lucas _ 13 2 [2, 7, 11]
    (prCons pc0 (prCons pc3 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc529 : Nat.Prime 7577 :=
  lower_lucas _ 13 3 [2, 947]
    (prCons pc0 (prCons pc157 prNil)) (by decide +kernel)
private theorem pc530 : Nat.Prime 7643 :=
  lower_lucas _ 13 2 [2, 3821]
    (prCons pc0 (prCons pc388 prNil)) (by decide +kernel)
private theorem pc531 : Nat.Prime 7649 :=
  lower_lucas _ 13 3 [2, 239]
    (prCons pc0 (prCons pc51 prNil)) (by decide +kernel)
private theorem pc532 : Nat.Prime 7673 :=
  lower_lucas _ 13 3 [2, 7, 137]
    (prCons pc0 (prCons pc3 (prCons pc32 prNil))) (by decide +kernel)
private theorem pc533 : Nat.Prime 7699 :=
  lower_lucas _ 13 3 [2, 3, 1283]
    (prCons pc0 (prCons pc1 (prCons pc198 prNil))) (by decide +kernel)
private theorem pc534 : Nat.Prime 7741 :=
  lower_lucas _ 13 7 [2, 3, 5, 43]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc535 : Nat.Prime 7753 :=
  lower_lucas _ 13 10 [2, 3, 17, 19]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc536 : Nat.Prime 7841 :=
  lower_lucas _ 13 12 [2, 5, 7]
    (prCons pc0 (prCons pc2 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc537 : Nat.Prime 7867 :=
  lower_lucas _ 13 3 [2, 3, 19, 23]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc538 : Nat.Prime 7907 :=
  lower_lucas _ 13 2 [2, 59, 67]
    (prCons pc0 (prCons pc16 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc539 : Nat.Prime 7927 :=
  lower_lucas _ 13 3 [2, 3, 1321]
    (prCons pc0 (prCons pc1 (prCons pc202 prNil))) (by decide +kernel)
private theorem pc540 : Nat.Prime 7949 :=
  lower_lucas _ 13 2 [2, 1987]
    (prCons pc0 (prCons pc272 prNil)) (by decide +kernel)
private theorem pc541 : Nat.Prime 7951 :=
  lower_lucas _ 13 6 [2, 3, 5, 53]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc542 : Nat.Prime 8017 :=
  lower_lucas _ 13 5 [2, 3, 167]
    (prCons pc0 (prCons pc1 (prCons pc38 prNil))) (by decide +kernel)
private theorem pc543 : Nat.Prime 8087 :=
  lower_lucas _ 13 5 [2, 13, 311]
    (prCons pc0 (prCons pc5 (prCons pc63 prNil))) (by decide +kernel)
private theorem pc544 : Nat.Prime 8353 :=
  lower_lucas _ 14 5 [2, 3, 29]
    (prCons pc0 (prCons pc1 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc545 : Nat.Prime 8363 :=
  lower_lucas _ 14 2 [2, 37, 113]
    (prCons pc0 (prCons pc11 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc546 : Nat.Prime 8387 :=
  lower_lucas _ 14 2 [2, 7, 599]
    (prCons pc0 (prCons pc3 (prCons pc108 prNil))) (by decide +kernel)
private theorem pc547 : Nat.Prime 8419 :=
  lower_lucas _ 14 3 [2, 3, 23, 61]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc548 : Nat.Prime 8447 :=
  lower_lucas _ 14 5 [2, 41, 103]
    (prCons pc0 (prCons pc12 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc549 : Nat.Prime 8521 :=
  lower_lucas _ 14 13 [2, 3, 5, 71]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc550 : Nat.Prime 8581 :=
  lower_lucas _ 14 6 [2, 3, 5, 11, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc5 prNil))))) (by decide +kernel)
private theorem pc551 : Nat.Prime 8669 :=
  lower_lucas _ 14 2 [2, 11, 197]
    (prCons pc0 (prCons pc4 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc552 : Nat.Prime 8707 :=
  lower_lucas _ 14 5 [2, 3, 1451]
    (prCons pc0 (prCons pc1 (prCons pc215 prNil))) (by decide +kernel)
private theorem pc553 : Nat.Prime 8747 :=
  lower_lucas _ 14 2 [2, 4373]
    (prCons pc0 (prCons pc411 prNil)) (by decide +kernel)
private theorem pc554 : Nat.Prime 8779 :=
  lower_lucas _ 14 11 [2, 3, 7, 11, 19]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc7 prNil))))) (by decide +kernel)
private theorem pc555 : Nat.Prime 8783 :=
  lower_lucas _ 14 5 [2, 4391]
    (prCons pc0 (prCons pc412 prNil)) (by decide +kernel)
private theorem pc556 : Nat.Prime 8861 :=
  lower_lucas _ 14 2 [2, 5, 443]
    (prCons pc0 (prCons pc2 (prCons pc85 prNil))) (by decide +kernel)
private theorem pc557 : Nat.Prime 8867 :=
  lower_lucas _ 14 2 [2, 11, 13, 31]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc558 : Nat.Prime 8887 :=
  lower_lucas _ 14 3 [2, 3, 1481]
    (prCons pc0 (prCons pc1 (prCons pc219 prNil))) (by decide +kernel)
private theorem pc559 : Nat.Prime 8963 :=
  lower_lucas _ 14 2 [2, 4481]
    (prCons pc0 (prCons pc419 prNil)) (by decide +kernel)
private theorem pc560 : Nat.Prime 9001 :=
  lower_lucas _ 14 7 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc561 : Nat.Prime 9067 :=
  lower_lucas _ 14 3 [2, 3, 1511]
    (prCons pc0 (prCons pc1 (prCons pc224 prNil))) (by decide +kernel)
private theorem pc562 : Nat.Prime 9091 :=
  lower_lucas _ 14 3 [2, 3, 5, 101]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc563 : Nat.Prime 9133 :=
  lower_lucas _ 14 6 [2, 3, 761]
    (prCons pc0 (prCons pc1 (prCons pc133 prNil))) (by decide +kernel)
private theorem pc564 : Nat.Prime 9151 :=
  lower_lucas _ 14 3 [2, 3, 5, 61]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc565 : Nat.Prime 9209 :=
  lower_lucas _ 14 3 [2, 1151]
    (prCons pc0 (prCons pc184 prNil)) (by decide +kernel)
private theorem pc566 : Nat.Prime 9221 :=
  lower_lucas _ 14 2 [2, 5, 461]
    (prCons pc0 (prCons pc2 (prCons pc88 prNil))) (by decide +kernel)
private theorem pc567 : Nat.Prime 9227 :=
  lower_lucas _ 14 2 [2, 7, 659]
    (prCons pc0 (prCons pc3 (prCons pc118 prNil))) (by decide +kernel)
private theorem pc568 : Nat.Prime 9241 :=
  lower_lucas _ 14 13 [2, 3, 5, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 prNil))))) (by decide +kernel)
private theorem pc569 : Nat.Prime 9413 :=
  lower_lucas _ 14 3 [2, 13, 181]
    (prCons pc0 (prCons pc5 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc570 : Nat.Prime 9437 :=
  lower_lucas _ 14 2 [2, 7, 337]
    (prCons pc0 (prCons pc3 (prCons pc67 prNil))) (by decide +kernel)
private theorem pc571 : Nat.Prime 9539 :=
  lower_lucas _ 14 2 [2, 19, 251]
    (prCons pc0 (prCons pc7 (prCons pc53 prNil))) (by decide +kernel)
private theorem pc572 : Nat.Prime 9551 :=
  lower_lucas _ 14 11 [2, 5, 191]
    (prCons pc0 (prCons pc2 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc573 : Nat.Prime 9601 :=
  lower_lucas _ 14 13 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc574 : Nat.Prime 9689 :=
  lower_lucas _ 14 3 [2, 7, 173]
    (prCons pc0 (prCons pc3 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc575 : Nat.Prime 9733 :=
  lower_lucas _ 14 2 [2, 3, 811]
    (prCons pc0 (prCons pc1 (prCons pc139 prNil))) (by decide +kernel)
private theorem pc576 : Nat.Prime 9901 :=
  lower_lucas _ 14 2 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc577 : Nat.Prime 9907 :=
  lower_lucas _ 14 2 [2, 3, 13, 127]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc578 : Nat.Prime 9967 :=
  lower_lucas _ 14 3 [2, 3, 11, 151]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc35 prNil)))) (by decide +kernel)
private theorem pc579 : Nat.Prime 9973 :=
  lower_lucas _ 14 11 [2, 3, 277]
    (prCons pc0 (prCons pc1 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc580 : Nat.Prime 10061 :=
  lower_lucas _ 14 3 [2, 5, 503]
    (prCons pc0 (prCons pc2 (prCons pc95 prNil))) (by decide +kernel)
private theorem pc581 : Nat.Prime 10091 :=
  lower_lucas _ 14 2 [2, 5, 1009]
    (prCons pc0 (prCons pc2 (prCons pc163 prNil))) (by decide +kernel)
private theorem pc582 : Nat.Prime 10151 :=
  lower_lucas _ 14 7 [2, 5, 7, 29]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc583 : Nat.Prime 10259 :=
  lower_lucas _ 14 2 [2, 23, 223]
    (prCons pc0 (prCons pc8 (prCons pc47 prNil))) (by decide +kernel)
private theorem pc584 : Nat.Prime 10433 :=
  lower_lucas _ 14 3 [2, 163]
    (prCons pc0 (prCons pc37 prNil)) (by decide +kernel)
private theorem pc585 : Nat.Prime 10453 :=
  lower_lucas _ 14 5 [2, 3, 13, 67]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc586 : Nat.Prime 10477 :=
  lower_lucas _ 14 2 [2, 3, 97]
    (prCons pc0 (prCons pc1 (prCons pc24 prNil))) (by decide +kernel)
private theorem pc587 : Nat.Prime 10487 :=
  lower_lucas _ 14 5 [2, 7, 107]
    (prCons pc0 (prCons pc3 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc588 : Nat.Prime 10513 :=
  lower_lucas _ 14 7 [2, 3, 73]
    (prCons pc0 (prCons pc1 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc589 : Nat.Prime 10559 :=
  lower_lucas _ 14 23 [2, 5279]
    (prCons pc0 (prCons pc447 prNil)) (by decide +kernel)
private theorem pc590 : Nat.Prime 10639 :=
  lower_lucas _ 14 6 [2, 3, 197]
    (prCons pc0 (prCons pc1 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc591 : Nat.Prime 10663 :=
  lower_lucas _ 14 3 [2, 3, 1777]
    (prCons pc0 (prCons pc1 (prCons pc254 prNil))) (by decide +kernel)
private theorem pc592 : Nat.Prime 10709 :=
  lower_lucas _ 14 2 [2, 2677]
    (prCons pc0 (prCons pc319 prNil)) (by decide +kernel)
private theorem pc593 : Nat.Prime 10853 :=
  lower_lucas _ 14 2 [2, 2713]
    (prCons pc0 (prCons pc324 prNil)) (by decide +kernel)
private theorem pc594 : Nat.Prime 10867 :=
  lower_lucas _ 14 2 [2, 3, 1811]
    (prCons pc0 (prCons pc1 (prCons pc258 prNil))) (by decide +kernel)
private theorem pc595 : Nat.Prime 10891 :=
  lower_lucas _ 14 2 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc596 : Nat.Prime 10937 :=
  lower_lucas _ 14 3 [2, 1367]
    (prCons pc0 (prCons pc205 prNil)) (by decide +kernel)
private theorem pc597 : Nat.Prime 10957 :=
  lower_lucas _ 14 5 [2, 3, 11, 83]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc598 : Nat.Prime 10987 :=
  lower_lucas _ 14 2 [2, 3, 1831]
    (prCons pc0 (prCons pc1 (prCons pc259 prNil))) (by decide +kernel)
private theorem pc599 : Nat.Prime 11117 :=
  lower_lucas _ 14 3 [2, 7, 397]
    (prCons pc0 (prCons pc3 (prCons pc77 prNil))) (by decide +kernel)
private theorem pc600 : Nat.Prime 11171 :=
  lower_lucas _ 14 2 [2, 5, 1117]
    (prCons pc0 (prCons pc2 (prCons pc181 prNil))) (by decide +kernel)
private theorem pc601 : Nat.Prime 11173 :=
  lower_lucas _ 14 5 [2, 3, 7, 19]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc602 : Nat.Prime 11261 :=
  lower_lucas _ 14 2 [2, 5, 563]
    (prCons pc0 (prCons pc2 (prCons pc102 prNil))) (by decide +kernel)
private theorem pc603 : Nat.Prime 11437 :=
  lower_lucas _ 14 2 [2, 3, 953]
    (prCons pc0 (prCons pc1 (prCons pc158 prNil))) (by decide +kernel)
private theorem pc604 : Nat.Prime 11503 :=
  lower_lucas _ 14 3 [2, 3, 71]
    (prCons pc0 (prCons pc1 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc605 : Nat.Prime 11519 :=
  lower_lucas _ 14 7 [2, 13, 443]
    (prCons pc0 (prCons pc5 (prCons pc85 prNil))) (by decide +kernel)
private theorem pc606 : Nat.Prime 11549 :=
  lower_lucas _ 14 2 [2, 2887]
    (prCons pc0 (prCons pc336 prNil)) (by decide +kernel)
private theorem pc607 : Nat.Prime 11681 :=
  lower_lucas _ 14 3 [2, 5, 73]
    (prCons pc0 (prCons pc2 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc608 : Nat.Prime 11731 :=
  lower_lucas _ 14 3 [2, 3, 5, 17, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc8 prNil))))) (by decide +kernel)
private theorem pc609 : Nat.Prime 11789 :=
  lower_lucas _ 14 2 [2, 7, 421]
    (prCons pc0 (prCons pc3 (prCons pc81 prNil))) (by decide +kernel)
private theorem pc610 : Nat.Prime 11813 :=
  lower_lucas _ 14 2 [2, 2953]
    (prCons pc0 (prCons pc340 prNil)) (by decide +kernel)
private theorem pc611 : Nat.Prime 11833 :=
  lower_lucas _ 14 5 [2, 3, 17, 29]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc612 : Nat.Prime 11933 :=
  lower_lucas _ 14 2 [2, 19, 157]
    (prCons pc0 (prCons pc7 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc613 : Nat.Prime 11959 :=
  lower_lucas _ 14 3 [2, 3, 1993]
    (prCons pc0 (prCons pc1 (prCons pc273 prNil))) (by decide +kernel)
private theorem pc614 : Nat.Prime 11981 :=
  lower_lucas _ 14 2 [2, 5, 599]
    (prCons pc0 (prCons pc2 (prCons pc108 prNil))) (by decide +kernel)
private theorem pc615 : Nat.Prime 11987 :=
  lower_lucas _ 14 2 [2, 13, 461]
    (prCons pc0 (prCons pc5 (prCons pc88 prNil))) (by decide +kernel)
private theorem pc616 : Nat.Prime 12041 :=
  lower_lucas _ 14 3 [2, 5, 7, 43]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc617 : Nat.Prime 12119 :=
  lower_lucas _ 14 7 [2, 73, 83]
    (prCons pc0 (prCons pc20 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc618 : Nat.Prime 12163 :=
  lower_lucas _ 14 5 [2, 3, 2027]
    (prCons pc0 (prCons pc1 (prCons pc278 prNil))) (by decide +kernel)
private theorem pc619 : Nat.Prime 12211 :=
  lower_lucas _ 14 2 [2, 3, 5, 11, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc11 prNil))))) (by decide +kernel)
private theorem pc620 : Nat.Prime 12263 :=
  lower_lucas _ 14 5 [2, 6131]
    (prCons pc0 (prCons pc483 prNil)) (by decide +kernel)
private theorem pc621 : Nat.Prime 12373 :=
  lower_lucas _ 14 2 [2, 3, 1031]
    (prCons pc0 (prCons pc1 (prCons pc167 prNil))) (by decide +kernel)
private theorem pc622 : Nat.Prime 12457 :=
  lower_lucas _ 14 10 [2, 3, 173]
    (prCons pc0 (prCons pc1 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc623 : Nat.Prime 12503 :=
  lower_lucas _ 14 5 [2, 7, 19, 47]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc624 : Nat.Prime 12511 :=
  lower_lucas _ 14 3 [2, 3, 5, 139]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc625 : Nat.Prime 12553 :=
  lower_lucas _ 14 5 [2, 3, 523]
    (prCons pc0 (prCons pc1 (prCons pc98 prNil))) (by decide +kernel)
private theorem pc626 : Nat.Prime 12601 :=
  lower_lucas _ 14 11 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc627 : Nat.Prime 12611 :=
  lower_lucas _ 14 2 [2, 5, 13, 97]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc628 : Nat.Prime 12619 :=
  lower_lucas _ 14 2 [2, 3, 701]
    (prCons pc0 (prCons pc1 (prCons pc124 prNil))) (by decide +kernel)
private theorem pc629 : Nat.Prime 12703 :=
  lower_lucas _ 14 3 [2, 3, 29, 73]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc630 : Nat.Prime 12781 :=
  lower_lucas _ 14 2 [2, 3, 5, 71]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc631 : Nat.Prime 12899 :=
  lower_lucas _ 14 2 [2, 6449]
    (prCons pc0 (prCons pc493 prNil)) (by decide +kernel)
private theorem pc632 : Nat.Prime 12941 :=
  lower_lucas _ 14 2 [2, 5, 647]
    (prCons pc0 (prCons pc2 (prCons pc116 prNil))) (by decide +kernel)
private theorem pc633 : Nat.Prime 12973 :=
  lower_lucas _ 14 14 [2, 3, 23, 47]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc634 : Nat.Prime 13007 :=
  lower_lucas _ 14 5 [2, 7, 929]
    (prCons pc0 (prCons pc3 (prCons pc154 prNil))) (by decide +kernel)
private theorem pc635 : Nat.Prime 13049 :=
  lower_lucas _ 14 3 [2, 7, 233]
    (prCons pc0 (prCons pc3 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc636 : Nat.Prime 13109 :=
  lower_lucas _ 14 2 [2, 29, 113]
    (prCons pc0 (prCons pc9 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc637 : Nat.Prime 13229 :=
  lower_lucas _ 14 2 [2, 3307]
    (prCons pc0 (prCons pc360 prNil)) (by decide +kernel)
private theorem pc638 : Nat.Prime 13397 :=
  lower_lucas _ 14 2 [2, 17, 197]
    (prCons pc0 (prCons pc6 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc639 : Nat.Prime 13417 :=
  lower_lucas _ 14 5 [2, 3, 13, 43]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc640 : Nat.Prime 13613 :=
  lower_lucas _ 14 2 [2, 41, 83]
    (prCons pc0 (prCons pc12 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc641 : Nat.Prime 13723 :=
  lower_lucas _ 14 2 [2, 3, 2287]
    (prCons pc0 (prCons pc1 (prCons pc296 prNil))) (by decide +kernel)
private theorem pc642 : Nat.Prime 13829 :=
  lower_lucas _ 14 2 [2, 3457]
    (prCons pc0 (prCons pc371 prNil)) (by decide +kernel)
private theorem pc643 : Nat.Prime 13831 :=
  lower_lucas _ 14 6 [2, 3, 5, 461]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc88 prNil)))) (by decide +kernel)
private theorem pc644 : Nat.Prime 13877 :=
  lower_lucas _ 14 2 [2, 3469]
    (prCons pc0 (prCons pc374 prNil)) (by decide +kernel)
private theorem pc645 : Nat.Prime 13883 :=
  lower_lucas _ 14 2 [2, 11, 631]
    (prCons pc0 (prCons pc4 (prCons pc114 prNil))) (by decide +kernel)
private theorem pc646 : Nat.Prime 14009 :=
  lower_lucas _ 14 3 [2, 17, 103]
    (prCons pc0 (prCons pc6 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc647 : Nat.Prime 14087 :=
  lower_lucas _ 14 5 [2, 7043]
    (prCons pc0 (prCons pc515 prNil)) (by decide +kernel)
private theorem pc648 : Nat.Prime 14149 :=
  lower_lucas _ 14 6 [2, 3, 131]
    (prCons pc0 (prCons pc1 (prCons pc31 prNil))) (by decide +kernel)
private theorem pc649 : Nat.Prime 14251 :=
  lower_lucas _ 14 3 [2, 3, 5, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc650 : Nat.Prime 14303 :=
  lower_lucas _ 14 5 [2, 7151]
    (prCons pc0 (prCons pc517 prNil)) (by decide +kernel)
private theorem pc651 : Nat.Prime 14387 :=
  lower_lucas _ 14 2 [2, 7193]
    (prCons pc0 (prCons pc519 prNil)) (by decide +kernel)
private theorem pc652 : Nat.Prime 14519 :=
  lower_lucas _ 14 13 [2, 7, 17, 61]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc653 : Nat.Prime 14699 :=
  lower_lucas _ 14 2 [2, 7349]
    (prCons pc0 (prCons pc523 prNil)) (by decide +kernel)
private theorem pc654 : Nat.Prime 14827 :=
  lower_lucas _ 14 2 [2, 3, 7, 353]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc70 prNil)))) (by decide +kernel)
private theorem pc655 : Nat.Prime 14831 :=
  lower_lucas _ 14 11 [2, 5, 1483]
    (prCons pc0 (prCons pc2 (prCons pc220 prNil))) (by decide +kernel)
private theorem pc656 : Nat.Prime 14957 :=
  lower_lucas _ 14 2 [2, 3739]
    (prCons pc0 (prCons pc387 prNil)) (by decide +kernel)
private theorem pc657 : Nat.Prime 14983 :=
  lower_lucas _ 14 3 [2, 3, 11, 227]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc48 prNil)))) (by decide +kernel)
private theorem pc658 : Nat.Prime 15017 :=
  lower_lucas _ 14 3 [2, 1877]
    (prCons pc0 (prCons pc263 prNil)) (by decide +kernel)
private theorem pc659 : Nat.Prime 15121 :=
  lower_lucas _ 14 11 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc660 : Nat.Prime 15131 :=
  lower_lucas _ 14 2 [2, 5, 17, 89]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc661 : Nat.Prime 15161 :=
  lower_lucas _ 14 3 [2, 5, 379]
    (prCons pc0 (prCons pc2 (prCons pc74 prNil))) (by decide +kernel)
private theorem pc662 : Nat.Prime 15217 :=
  lower_lucas _ 14 10 [2, 3, 317]
    (prCons pc0 (prCons pc1 (prCons pc65 prNil))) (by decide +kernel)
private theorem pc663 : Nat.Prime 15287 :=
  lower_lucas _ 14 5 [2, 7643]
    (prCons pc0 (prCons pc530 prNil)) (by decide +kernel)
private theorem pc664 : Nat.Prime 15797 :=
  lower_lucas _ 14 2 [2, 11, 359]
    (prCons pc0 (prCons pc4 (prCons pc71 prNil))) (by decide +kernel)
private theorem pc665 : Nat.Prime 15913 :=
  lower_lucas _ 14 5 [2, 3, 13, 17]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc666 : Nat.Prime 15919 :=
  lower_lucas _ 14 6 [2, 3, 7, 379]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc74 prNil)))) (by decide +kernel)
private theorem pc667 : Nat.Prime 15973 :=
  lower_lucas _ 14 7 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc668 : Nat.Prime 16007 :=
  lower_lucas _ 14 5 [2, 53, 151]
    (prCons pc0 (prCons pc15 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc669 : Nat.Prime 16061 :=
  lower_lucas _ 14 12 [2, 5, 11, 73]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc670 : Nat.Prime 16069 :=
  lower_lucas _ 14 2 [2, 3, 13, 103]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc26 prNil)))) (by decide +kernel)
private theorem pc671 : Nat.Prime 16111 :=
  lower_lucas _ 14 7 [2, 3, 5, 179]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc40 prNil)))) (by decide +kernel)
private theorem pc672 : Nat.Prime 16301 :=
  lower_lucas _ 14 2 [2, 5, 163]
    (prCons pc0 (prCons pc2 (prCons pc37 prNil))) (by decide +kernel)
private theorem pc673 : Nat.Prime 16333 :=
  lower_lucas _ 14 2 [2, 3, 1361]
    (prCons pc0 (prCons pc1 (prCons pc204 prNil))) (by decide +kernel)
private theorem pc674 : Nat.Prime 16361 :=
  lower_lucas _ 14 3 [2, 5, 409]
    (prCons pc0 (prCons pc2 (prCons pc79 prNil))) (by decide +kernel)
private theorem pc675 : Nat.Prime 16369 :=
  lower_lucas _ 14 7 [2, 3, 11, 31]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc676 : Nat.Prime 16447 :=
  lower_lucas _ 15 3 [2, 3, 2741]
    (prCons pc0 (prCons pc1 (prCons pc326 prNil))) (by decide +kernel)
private theorem pc677 : Nat.Prime 16561 :=
  lower_lucas _ 15 7 [2, 3, 5, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc678 : Nat.Prime 16567 :=
  lower_lucas _ 15 3 [2, 3, 11, 251]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc53 prNil)))) (by decide +kernel)
private theorem pc679 : Nat.Prime 16649 :=
  lower_lucas _ 15 3 [2, 2081]
    (prCons pc0 (prCons pc283 prNil)) (by decide +kernel)
private theorem pc680 : Nat.Prime 16651 :=
  lower_lucas _ 15 2 [2, 3, 5, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc681 : Nat.Prime 16811 :=
  lower_lucas _ 15 7 [2, 5, 41]
    (prCons pc0 (prCons pc2 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc682 : Nat.Prime 16903 :=
  lower_lucas _ 15 3 [2, 3, 313]
    (prCons pc0 (prCons pc1 (prCons pc64 prNil))) (by decide +kernel)
private theorem pc683 : Nat.Prime 16943 :=
  lower_lucas _ 15 5 [2, 43, 197]
    (prCons pc0 (prCons pc13 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc684 : Nat.Prime 16963 :=
  lower_lucas _ 15 2 [2, 3, 11, 257]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc54 prNil)))) (by decide +kernel)
private theorem pc685 : Nat.Prime 17053 :=
  lower_lucas _ 15 2 [2, 3, 7, 29]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc686 : Nat.Prime 17321 :=
  lower_lucas _ 15 3 [2, 5, 433]
    (prCons pc0 (prCons pc2 (prCons pc83 prNil))) (by decide +kernel)
private theorem pc687 : Nat.Prime 17539 :=
  lower_lucas _ 15 3 [2, 3, 37, 79]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc688 : Nat.Prime 17713 :=
  lower_lucas _ 15 7 [2, 3, 41]
    (prCons pc0 (prCons pc1 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc689 : Nat.Prime 17749 :=
  lower_lucas _ 15 2 [2, 3, 17, 29]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc690 : Nat.Prime 17977 :=
  lower_lucas _ 15 5 [2, 3, 7, 107]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc27 prNil)))) (by decide +kernel)
private theorem pc691 : Nat.Prime 18149 :=
  lower_lucas _ 15 2 [2, 13, 349]
    (prCons pc0 (prCons pc5 (prCons pc69 prNil))) (by decide +kernel)
private theorem pc692 : Nat.Prime 18181 :=
  lower_lucas _ 15 2 [2, 3, 5, 101]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc693 : Nat.Prime 18229 :=
  lower_lucas _ 15 2 [2, 3, 7, 31]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc694 : Nat.Prime 18269 :=
  lower_lucas _ 15 2 [2, 4567]
    (prCons pc0 (prCons pc424 prNil)) (by decide +kernel)
private theorem pc695 : Nat.Prime 18353 :=
  lower_lucas _ 15 3 [2, 31, 37]
    (prCons pc0 (prCons pc10 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc696 : Nat.Prime 18397 :=
  lower_lucas _ 15 6 [2, 3, 7, 73]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc697 : Nat.Prime 18427 :=
  lower_lucas _ 15 2 [2, 3, 37, 83]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc698 : Nat.Prime 18443 :=
  lower_lucas _ 15 2 [2, 9221]
    (prCons pc0 (prCons pc566 prNil)) (by decide +kernel)
private theorem pc699 : Nat.Prime 18457 :=
  lower_lucas _ 15 5 [2, 3, 769]
    (prCons pc0 (prCons pc1 (prCons pc134 prNil))) (by decide +kernel)
private theorem pc700 : Nat.Prime 18461 :=
  lower_lucas _ 15 2 [2, 5, 13, 71]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc701 : Nat.Prime 18671 :=
  lower_lucas _ 15 7 [2, 5, 1867]
    (prCons pc0 (prCons pc2 (prCons pc261 prNil))) (by decide +kernel)
private theorem pc702 : Nat.Prime 18749 :=
  lower_lucas _ 15 2 [2, 43, 109]
    (prCons pc0 (prCons pc13 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc703 : Nat.Prime 18913 :=
  lower_lucas _ 15 7 [2, 3, 197]
    (prCons pc0 (prCons pc1 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc704 : Nat.Prime 19069 :=
  lower_lucas _ 15 2 [2, 3, 7, 227]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc48 prNil)))) (by decide +kernel)
private theorem pc705 : Nat.Prime 19301 :=
  lower_lucas _ 15 2 [2, 5, 193]
    (prCons pc0 (prCons pc2 (prCons pc43 prNil))) (by decide +kernel)
private theorem pc706 : Nat.Prime 19387 :=
  lower_lucas _ 15 2 [2, 3, 359]
    (prCons pc0 (prCons pc1 (prCons pc71 prNil))) (by decide +kernel)
private theorem pc707 : Nat.Prime 19751 :=
  lower_lucas _ 15 7 [2, 5, 79]
    (prCons pc0 (prCons pc2 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc708 : Nat.Prime 20047 :=
  lower_lucas _ 15 3 [2, 3, 13, 257]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc54 prNil)))) (by decide +kernel)
private theorem pc709 : Nat.Prime 20123 :=
  lower_lucas _ 15 2 [2, 10061]
    (prCons pc0 (prCons pc580 prNil)) (by decide +kernel)
private theorem pc710 : Nat.Prime 20183 :=
  lower_lucas _ 15 5 [2, 10091]
    (prCons pc0 (prCons pc581 prNil)) (by decide +kernel)
private theorem pc711 : Nat.Prime 20411 :=
  lower_lucas _ 15 6 [2, 5, 13, 157]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc36 prNil)))) (by decide +kernel)
private theorem pc712 : Nat.Prime 20443 :=
  lower_lucas _ 15 2 [2, 3, 3407]
    (prCons pc0 (prCons pc1 (prCons pc368 prNil))) (by decide +kernel)
private theorem pc713 : Nat.Prime 20887 :=
  lower_lucas _ 15 3 [2, 3, 59]
    (prCons pc0 (prCons pc1 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc714 : Nat.Prime 20897 :=
  lower_lucas _ 15 3 [2, 653]
    (prCons pc0 (prCons pc117 prNil)) (by decide +kernel)
private theorem pc715 : Nat.Prime 20939 :=
  lower_lucas _ 15 2 [2, 19, 29]
    (prCons pc0 (prCons pc7 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc716 : Nat.Prime 20947 :=
  lower_lucas _ 15 3 [2, 3, 3491]
    (prCons pc0 (prCons pc1 (prCons pc375 prNil))) (by decide +kernel)
private theorem pc717 : Nat.Prime 21139 :=
  lower_lucas _ 15 2 [2, 3, 13, 271]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc57 prNil)))) (by decide +kernel)
private theorem pc718 : Nat.Prime 21193 :=
  lower_lucas _ 15 11 [2, 3, 883]
    (prCons pc0 (prCons pc1 (prCons pc149 prNil))) (by decide +kernel)
private theorem pc719 : Nat.Prime 21499 :=
  lower_lucas _ 15 3 [2, 3, 3583]
    (prCons pc0 (prCons pc1 (prCons pc379 prNil))) (by decide +kernel)
private theorem pc720 : Nat.Prime 22013 :=
  lower_lucas _ 15 2 [2, 5503]
    (prCons pc0 (prCons pc456 prNil)) (by decide +kernel)
private theorem pc721 : Nat.Prime 22039 :=
  lower_lucas _ 15 6 [2, 3, 3673]
    (prCons pc0 (prCons pc1 (prCons pc384 prNil))) (by decide +kernel)
private theorem pc722 : Nat.Prime 22349 :=
  lower_lucas _ 15 2 [2, 37, 151]
    (prCons pc0 (prCons pc11 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc723 : Nat.Prime 22481 :=
  lower_lucas _ 15 3 [2, 5, 281]
    (prCons pc0 (prCons pc2 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc724 : Nat.Prime 22699 :=
  lower_lucas _ 15 12 [2, 3, 13, 97]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc725 : Nat.Prime 22721 :=
  lower_lucas _ 15 3 [2, 5, 71]
    (prCons pc0 (prCons pc2 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc726 : Nat.Prime 22871 :=
  lower_lucas _ 15 7 [2, 5, 2287]
    (prCons pc0 (prCons pc2 (prCons pc296 prNil))) (by decide +kernel)
private theorem pc727 : Nat.Prime 22921 :=
  lower_lucas _ 15 7 [2, 3, 5, 191]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc42 prNil)))) (by decide +kernel)
private theorem pc728 : Nat.Prime 23201 :=
  lower_lucas _ 15 3 [2, 5, 29]
    (prCons pc0 (prCons pc2 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc729 : Nat.Prime 23333 :=
  lower_lucas _ 15 2 [2, 19, 307]
    (prCons pc0 (prCons pc7 (prCons pc62 prNil))) (by decide +kernel)
private theorem pc730 : Nat.Prime 23459 :=
  lower_lucas _ 15 2 [2, 37, 317]
    (prCons pc0 (prCons pc11 (prCons pc65 prNil))) (by decide +kernel)
private theorem pc731 : Nat.Prime 23627 :=
  lower_lucas _ 15 2 [2, 11813]
    (prCons pc0 (prCons pc610 prNil)) (by decide +kernel)
private theorem pc732 : Nat.Prime 24007 :=
  lower_lucas _ 15 17 [2, 3, 4001]
    (prCons pc0 (prCons pc1 (prCons pc394 prNil))) (by decide +kernel)
private theorem pc733 : Nat.Prime 24083 :=
  lower_lucas _ 15 2 [2, 12041]
    (prCons pc0 (prCons pc616 prNil)) (by decide +kernel)
private theorem pc734 : Nat.Prime 24097 :=
  lower_lucas _ 15 5 [2, 3, 251]
    (prCons pc0 (prCons pc1 (prCons pc53 prNil))) (by decide +kernel)
private theorem pc735 : Nat.Prime 24239 :=
  lower_lucas _ 15 13 [2, 12119]
    (prCons pc0 (prCons pc617 prNil)) (by decide +kernel)
private theorem pc736 : Nat.Prime 24533 :=
  lower_lucas _ 15 2 [2, 6133]
    (prCons pc0 (prCons pc484 prNil)) (by decide +kernel)
private theorem pc737 : Nat.Prime 24547 :=
  lower_lucas _ 15 2 [2, 3, 4091]
    (prCons pc0 (prCons pc1 (prCons pc400 prNil))) (by decide +kernel)
private theorem pc738 : Nat.Prime 25037 :=
  lower_lucas _ 15 2 [2, 11, 569]
    (prCons pc0 (prCons pc4 (prCons pc103 prNil))) (by decide +kernel)
private theorem pc739 : Nat.Prime 25147 :=
  lower_lucas _ 15 2 [2, 3, 11, 127]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc740 : Nat.Prime 25309 :=
  lower_lucas _ 15 13 [2, 3, 19, 37]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc741 : Nat.Prime 25693 :=
  lower_lucas _ 15 2 [2, 3, 2141]
    (prCons pc0 (prCons pc1 (prCons pc288 prNil))) (by decide +kernel)
private theorem pc742 : Nat.Prime 25799 :=
  lower_lucas _ 15 7 [2, 12899]
    (prCons pc0 (prCons pc631 prNil)) (by decide +kernel)
private theorem pc743 : Nat.Prime 25849 :=
  lower_lucas _ 15 7 [2, 3, 359]
    (prCons pc0 (prCons pc1 (prCons pc71 prNil))) (by decide +kernel)
private theorem pc744 : Nat.Prime 25903 :=
  lower_lucas _ 15 5 [2, 3, 1439]
    (prCons pc0 (prCons pc1 (prCons pc213 prNil))) (by decide +kernel)
private theorem pc745 : Nat.Prime 25931 :=
  lower_lucas _ 15 2 [2, 5, 2593]
    (prCons pc0 (prCons pc2 (prCons pc313 prNil))) (by decide +kernel)
private theorem pc746 : Nat.Prime 26053 :=
  lower_lucas _ 15 2 [2, 3, 13, 167]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc38 prNil)))) (by decide +kernel)
private theorem pc747 : Nat.Prime 26111 :=
  lower_lucas _ 15 7 [2, 5, 7, 373]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc73 prNil)))) (by decide +kernel)
private theorem pc748 : Nat.Prime 26189 :=
  lower_lucas _ 15 2 [2, 6547]
    (prCons pc0 (prCons pc496 prNil)) (by decide +kernel)
private theorem pc749 : Nat.Prime 26417 :=
  lower_lucas _ 15 3 [2, 13, 127]
    (prCons pc0 (prCons pc5 (prCons pc30 prNil))) (by decide +kernel)
private theorem pc750 : Nat.Prime 26701 :=
  lower_lucas _ 15 22 [2, 3, 5, 89]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc751 : Nat.Prime 26861 :=
  lower_lucas _ 15 2 [2, 5, 17, 79]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc752 : Nat.Prime 27067 :=
  lower_lucas _ 15 2 [2, 3, 13, 347]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc68 prNil)))) (by decide +kernel)
private theorem pc753 : Nat.Prime 27277 :=
  lower_lucas _ 15 6 [2, 3, 2273]
    (prCons pc0 (prCons pc1 (prCons pc295 prNil))) (by decide +kernel)
private theorem pc754 : Nat.Prime 27479 :=
  lower_lucas _ 15 7 [2, 11, 1249]
    (prCons pc0 (prCons pc4 (prCons pc194 prNil))) (by decide +kernel)
private theorem pc755 : Nat.Prime 27617 :=
  lower_lucas _ 15 3 [2, 863]
    (prCons pc0 (prCons pc147 prNil)) (by decide +kernel)
private theorem pc756 : Nat.Prime 27773 :=
  lower_lucas _ 15 2 [2, 53, 131]
    (prCons pc0 (prCons pc15 (prCons pc31 prNil))) (by decide +kernel)
private theorem pc757 : Nat.Prime 27961 :=
  lower_lucas _ 15 13 [2, 3, 5, 233]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc50 prNil)))) (by decide +kernel)
private theorem pc758 : Nat.Prime 28019 :=
  lower_lucas _ 15 2 [2, 14009]
    (prCons pc0 (prCons pc646 prNil)) (by decide +kernel)
private theorem pc759 : Nat.Prime 28109 :=
  lower_lucas _ 15 2 [2, 7027]
    (prCons pc0 (prCons pc514 prNil)) (by decide +kernel)
private theorem pc760 : Nat.Prime 28351 :=
  lower_lucas _ 15 6 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc761 : Nat.Prime 28621 :=
  lower_lucas _ 15 13 [2, 3, 5, 53]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc762 : Nat.Prime 28793 :=
  lower_lucas _ 15 3 [2, 59, 61]
    (prCons pc0 (prCons pc16 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc763 : Nat.Prime 28879 :=
  lower_lucas _ 15 3 [2, 3, 4813]
    (prCons pc0 (prCons pc1 (prCons pc434 prNil))) (by decide +kernel)
private theorem pc764 : Nat.Prime 29021 :=
  lower_lucas _ 15 2 [2, 5, 1451]
    (prCons pc0 (prCons pc2 (prCons pc215 prNil))) (by decide +kernel)
private theorem pc765 : Nat.Prime 29179 :=
  lower_lucas _ 15 13 [2, 3, 1621]
    (prCons pc0 (prCons pc1 (prCons pc238 prNil))) (by decide +kernel)
private theorem pc766 : Nat.Prime 29363 :=
  lower_lucas _ 15 2 [2, 53, 277]
    (prCons pc0 (prCons pc15 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc767 : Nat.Prime 29473 :=
  lower_lucas _ 15 5 [2, 3, 307]
    (prCons pc0 (prCons pc1 (prCons pc62 prNil))) (by decide +kernel)
private theorem pc768 : Nat.Prime 30169 :=
  lower_lucas _ 15 7 [2, 3, 419]
    (prCons pc0 (prCons pc1 (prCons pc80 prNil))) (by decide +kernel)
private theorem pc769 : Nat.Prime 30911 :=
  lower_lucas _ 15 17 [2, 5, 11, 281]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc59 prNil)))) (by decide +kernel)
private theorem pc770 : Nat.Prime 31013 :=
  lower_lucas _ 15 2 [2, 7753]
    (prCons pc0 (prCons pc535 prNil)) (by decide +kernel)
private theorem pc771 : Nat.Prime 31223 :=
  lower_lucas _ 15 5 [2, 67, 233]
    (prCons pc0 (prCons pc18 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc772 : Nat.Prime 31247 :=
  lower_lucas _ 15 5 [2, 17, 919]
    (prCons pc0 (prCons pc6 (prCons pc153 prNil))) (by decide +kernel)
private theorem pc773 : Nat.Prime 31873 :=
  lower_lucas _ 15 11 [2, 3, 83]
    (prCons pc0 (prCons pc1 (prCons pc22 prNil))) (by decide +kernel)
private theorem pc774 : Nat.Prime 32363 :=
  lower_lucas _ 15 2 [2, 11, 1471]
    (prCons pc0 (prCons pc4 (prCons pc218 prNil))) (by decide +kernel)
private theorem pc775 : Nat.Prime 32603 :=
  lower_lucas _ 15 2 [2, 16301]
    (prCons pc0 (prCons pc672 prNil)) (by decide +kernel)
private theorem pc776 : Nat.Prime 33073 :=
  lower_lucas _ 16 5 [2, 3, 13, 53]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc777 : Nat.Prime 33083 :=
  lower_lucas _ 16 2 [2, 7, 17, 139]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc778 : Nat.Prime 33329 :=
  lower_lucas _ 16 3 [2, 2083]
    (prCons pc0 (prCons pc284 prNil)) (by decide +kernel)
private theorem pc779 : Nat.Prime 33343 :=
  lower_lucas _ 16 3 [2, 3, 5557]
    (prCons pc0 (prCons pc1 (prCons pc457 prNil))) (by decide +kernel)
private theorem pc780 : Nat.Prime 33457 :=
  lower_lucas _ 16 10 [2, 3, 17, 41]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc781 : Nat.Prime 33749 :=
  lower_lucas _ 16 2 [2, 11, 13, 59]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc782 : Nat.Prime 34487 :=
  lower_lucas _ 16 5 [2, 43, 401]
    (prCons pc0 (prCons pc13 (prCons pc78 prNil))) (by decide +kernel)
private theorem pc783 : Nat.Prime 34871 :=
  lower_lucas _ 16 7 [2, 5, 11, 317]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc65 prNil)))) (by decide +kernel)
private theorem pc784 : Nat.Prime 35759 :=
  lower_lucas _ 16 11 [2, 19, 941]
    (prCons pc0 (prCons pc7 (prCons pc156 prNil))) (by decide +kernel)
private theorem pc785 : Nat.Prime 36209 :=
  lower_lucas _ 16 3 [2, 31, 73]
    (prCons pc0 (prCons pc10 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc786 : Nat.Prime 36269 :=
  lower_lucas _ 16 2 [2, 9067]
    (prCons pc0 (prCons pc561 prNil)) (by decide +kernel)
private theorem pc787 : Nat.Prime 36299 :=
  lower_lucas _ 16 2 [2, 18149]
    (prCons pc0 (prCons pc691 prNil)) (by decide +kernel)
private theorem pc788 : Nat.Prime 36887 :=
  lower_lucas _ 16 5 [2, 18443]
    (prCons pc0 (prCons pc698 prNil)) (by decide +kernel)
private theorem pc789 : Nat.Prime 36919 :=
  lower_lucas _ 16 3 [2, 3, 7, 293]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc61 prNil)))) (by decide +kernel)
private theorem pc790 : Nat.Prime 37019 :=
  lower_lucas _ 16 2 [2, 83, 223]
    (prCons pc0 (prCons pc22 (prCons pc47 prNil))) (by decide +kernel)
private theorem pc791 : Nat.Prime 37039 :=
  lower_lucas _ 16 3 [2, 3, 6173]
    (prCons pc0 (prCons pc1 (prCons pc486 prNil))) (by decide +kernel)
private theorem pc792 : Nat.Prime 37511 :=
  lower_lucas _ 16 11 [2, 5, 11, 31]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc793 : Nat.Prime 37573 :=
  lower_lucas _ 16 5 [2, 3, 31, 101]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc794 : Nat.Prime 37591 :=
  lower_lucas _ 16 6 [2, 3, 5, 7, 179]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc40 prNil))))) (by decide +kernel)
private theorem pc795 : Nat.Prime 37897 :=
  lower_lucas _ 16 5 [2, 3, 1579]
    (prCons pc0 (prCons pc1 (prCons pc232 prNil))) (by decide +kernel)
private theorem pc796 : Nat.Prime 38501 :=
  lower_lucas _ 16 2 [2, 5, 7, 11]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc797 : Nat.Prime 38593 :=
  lower_lucas _ 16 5 [2, 3, 67]
    (prCons pc0 (prCons pc1 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc798 : Nat.Prime 38677 :=
  lower_lucas _ 16 5 [2, 3, 11, 293]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc61 prNil)))) (by decide +kernel)
private theorem pc799 : Nat.Prime 38767 :=
  lower_lucas _ 16 5 [2, 3, 7, 13, 71]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc19 prNil))))) (by decide +kernel)
private theorem pc800 : Nat.Prime 38791 :=
  lower_lucas _ 16 6 [2, 3, 5, 431]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc82 prNil)))) (by decide +kernel)
private theorem pc801 : Nat.Prime 38921 :=
  lower_lucas _ 16 6 [2, 5, 7, 139]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc802 : Nat.Prime 39341 :=
  lower_lucas _ 16 2 [2, 5, 7, 281]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc59 prNil)))) (by decide +kernel)
private theorem pc803 : Nat.Prime 39371 :=
  lower_lucas _ 16 2 [2, 5, 31, 127]
    (prCons pc0 (prCons pc2 (prCons pc10 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc804 : Nat.Prime 40387 :=
  lower_lucas _ 16 2 [2, 3, 53, 127]
    (prCons pc0 (prCons pc1 (prCons pc15 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc805 : Nat.Prime 40771 :=
  lower_lucas _ 16 10 [2, 3, 5, 151]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc35 prNil)))) (by decide +kernel)
private theorem pc806 : Nat.Prime 40823 :=
  lower_lucas _ 16 5 [2, 20411]
    (prCons pc0 (prCons pc711 prNil)) (by decide +kernel)
private theorem pc807 : Nat.Prime 41351 :=
  lower_lucas _ 16 7 [2, 5, 827]
    (prCons pc0 (prCons pc2 (prCons pc142 prNil))) (by decide +kernel)
private theorem pc808 : Nat.Prime 41681 :=
  lower_lucas _ 16 3 [2, 5, 521]
    (prCons pc0 (prCons pc2 (prCons pc97 prNil))) (by decide +kernel)
private theorem pc809 : Nat.Prime 42667 :=
  lower_lucas _ 16 7 [2, 3, 13, 547]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc100 prNil)))) (by decide +kernel)
private theorem pc810 : Nat.Prime 42841 :=
  lower_lucas _ 16 23 [2, 3, 5, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc6 prNil))))) (by decide +kernel)
private theorem pc811 : Nat.Prime 43019 :=
  lower_lucas _ 16 2 [2, 137, 157]
    (prCons pc0 (prCons pc32 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc812 : Nat.Prime 43283 :=
  lower_lucas _ 16 2 [2, 17, 19, 67]
    (prCons pc0 (prCons pc6 (prCons pc7 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc813 : Nat.Prime 44741 :=
  lower_lucas _ 16 2 [2, 5, 2237]
    (prCons pc0 (prCons pc2 (prCons pc292 prNil))) (by decide +kernel)
private theorem pc814 : Nat.Prime 44753 :=
  lower_lucas _ 16 3 [2, 2797]
    (prCons pc0 (prCons pc331 prNil)) (by decide +kernel)
private theorem pc815 : Nat.Prime 44987 :=
  lower_lucas _ 16 2 [2, 83, 271]
    (prCons pc0 (prCons pc22 (prCons pc57 prNil))) (by decide +kernel)
private theorem pc816 : Nat.Prime 45119 :=
  lower_lucas _ 16 7 [2, 17, 1327]
    (prCons pc0 (prCons pc6 (prCons pc203 prNil))) (by decide +kernel)
private theorem pc817 : Nat.Prime 45289 :=
  lower_lucas _ 16 14 [2, 3, 17, 37]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc818 : Nat.Prime 45779 :=
  lower_lucas _ 16 2 [2, 47, 487]
    (prCons pc0 (prCons pc14 (prCons pc92 prNil))) (by decide +kernel)
private theorem pc819 : Nat.Prime 46279 :=
  lower_lucas _ 16 3 [2, 3, 857]
    (prCons pc0 (prCons pc1 (prCons pc145 prNil))) (by decide +kernel)
private theorem pc820 : Nat.Prime 46619 :=
  lower_lucas _ 16 6 [2, 11, 13, 163]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc37 prNil)))) (by decide +kernel)
private theorem pc821 : Nat.Prime 46649 :=
  lower_lucas _ 16 15 [2, 7, 17]
    (prCons pc0 (prCons pc3 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc822 : Nat.Prime 47087 :=
  lower_lucas _ 16 5 [2, 13, 1811]
    (prCons pc0 (prCons pc5 (prCons pc258 prNil))) (by decide +kernel)
private theorem pc823 : Nat.Prime 47881 :=
  lower_lucas _ 16 29 [2, 3, 5, 7, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc7 prNil))))) (by decide +kernel)
private theorem pc824 : Nat.Prime 47977 :=
  lower_lucas _ 16 7 [2, 3, 1999]
    (prCons pc0 (prCons pc1 (prCons pc275 prNil))) (by decide +kernel)
private theorem pc825 : Nat.Prime 48221 :=
  lower_lucas _ 16 2 [2, 5, 2411]
    (prCons pc0 (prCons pc2 (prCons pc305 prNil))) (by decide +kernel)
private theorem pc826 : Nat.Prime 48799 :=
  lower_lucas _ 16 3 [2, 3, 2711]
    (prCons pc0 (prCons pc1 (prCons pc323 prNil))) (by decide +kernel)
private theorem pc827 : Nat.Prime 49033 :=
  lower_lucas _ 16 10 [2, 3, 227]
    (prCons pc0 (prCons pc1 (prCons pc48 prNil))) (by decide +kernel)
private theorem pc828 : Nat.Prime 49069 :=
  lower_lucas _ 16 2 [2, 3, 29, 47]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc829 : Nat.Prime 49117 :=
  lower_lucas _ 16 2 [2, 3, 4093]
    (prCons pc0 (prCons pc1 (prCons pc401 prNil))) (by decide +kernel)
private theorem pc830 : Nat.Prime 49417 :=
  lower_lucas _ 16 5 [2, 3, 29, 71]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc831 : Nat.Prime 49877 :=
  lower_lucas _ 16 2 [2, 37, 337]
    (prCons pc0 (prCons pc11 (prCons pc67 prNil))) (by decide +kernel)
private theorem pc832 : Nat.Prime 50131 :=
  lower_lucas _ 16 2 [2, 3, 5, 557]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc101 prNil)))) (by decide +kernel)
private theorem pc833 : Nat.Prime 50423 :=
  lower_lucas _ 16 5 [2, 17, 1483]
    (prCons pc0 (prCons pc6 (prCons pc220 prNil))) (by decide +kernel)
private theorem pc834 : Nat.Prime 51431 :=
  lower_lucas _ 16 7 [2, 5, 37, 139]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc835 : Nat.Prime 51539 :=
  lower_lucas _ 16 2 [2, 73, 353]
    (prCons pc0 (prCons pc20 (prCons pc70 prNil))) (by decide +kernel)
private theorem pc836 : Nat.Prime 51637 :=
  lower_lucas _ 16 5 [2, 3, 13, 331]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc66 prNil)))) (by decide +kernel)
private theorem pc837 : Nat.Prime 51817 :=
  lower_lucas _ 16 10 [2, 3, 17, 127]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc838 : Nat.Prime 51899 :=
  lower_lucas _ 16 2 [2, 7, 11, 337]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc67 prNil)))) (by decide +kernel)
private theorem pc839 : Nat.Prime 52379 :=
  lower_lucas _ 16 2 [2, 26189]
    (prCons pc0 (prCons pc748 prNil)) (by decide +kernel)
private theorem pc840 : Nat.Prime 52579 :=
  lower_lucas _ 16 2 [2, 3, 23, 127]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc841 : Nat.Prime 53017 :=
  lower_lucas _ 16 5 [2, 3, 47]
    (prCons pc0 (prCons pc1 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc842 : Nat.Prime 53197 :=
  lower_lucas _ 16 2 [2, 3, 11, 13, 31]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc10 prNil))))) (by decide +kernel)
private theorem pc843 : Nat.Prime 53897 :=
  lower_lucas _ 16 3 [2, 6737]
    (prCons pc0 (prCons pc503 prNil)) (by decide +kernel)
private theorem pc844 : Nat.Prime 54001 :=
  lower_lucas _ 16 11 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc845 : Nat.Prime 54011 :=
  lower_lucas _ 16 2 [2, 5, 11, 491]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc93 prNil)))) (by decide +kernel)
private theorem pc846 : Nat.Prime 54323 :=
  lower_lucas _ 16 2 [2, 157, 173]
    (prCons pc0 (prCons pc36 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc847 : Nat.Prime 54367 :=
  lower_lucas _ 16 5 [2, 3, 13, 17, 41]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc848 : Nat.Prime 54493 :=
  lower_lucas _ 16 2 [2, 3, 19, 239]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc51 prNil)))) (by decide +kernel)
private theorem pc849 : Nat.Prime 54541 :=
  lower_lucas _ 16 2 [2, 3, 5, 101]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc850 : Nat.Prime 54959 :=
  lower_lucas _ 16 7 [2, 27479]
    (prCons pc0 (prCons pc754 prNil)) (by decide +kernel)
private theorem pc851 : Nat.Prime 55603 :=
  lower_lucas _ 16 2 [2, 3, 3089]
    (prCons pc0 (prCons pc1 (prCons pc349 prNil))) (by decide +kernel)
private theorem pc852 : Nat.Prime 55621 :=
  lower_lucas _ 16 2 [2, 3, 5, 103]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc26 prNil)))) (by decide +kernel)
private theorem pc853 : Nat.Prime 55897 :=
  lower_lucas _ 16 5 [2, 3, 17, 137]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc32 prNil)))) (by decide +kernel)
private theorem pc854 : Nat.Prime 56039 :=
  lower_lucas _ 16 7 [2, 28019]
    (prCons pc0 (prCons pc758 prNil)) (by decide +kernel)
private theorem pc855 : Nat.Prime 56951 :=
  lower_lucas _ 16 13 [2, 5, 17, 67]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc856 : Nat.Prime 58043 :=
  lower_lucas _ 16 2 [2, 29021]
    (prCons pc0 (prCons pc764 prNil)) (by decide +kernel)
private theorem pc857 : Nat.Prime 58889 :=
  lower_lucas _ 16 3 [2, 17, 433]
    (prCons pc0 (prCons pc6 (prCons pc83 prNil))) (by decide +kernel)
private theorem pc858 : Nat.Prime 59263 :=
  lower_lucas _ 16 3 [2, 3, 7, 17, 83]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 (prCons pc22 prNil))))) (by decide +kernel)
private theorem pc859 : Nat.Prime 59441 :=
  lower_lucas _ 16 3 [2, 5, 743]
    (prCons pc0 (prCons pc2 (prCons pc130 prNil))) (by decide +kernel)
private theorem pc860 : Nat.Prime 59629 :=
  lower_lucas _ 16 2 [2, 3, 4969]
    (prCons pc0 (prCons pc1 (prCons pc438 prNil))) (by decide +kernel)
private theorem pc861 : Nat.Prime 60493 :=
  lower_lucas _ 16 2 [2, 3, 71]
    (prCons pc0 (prCons pc1 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc862 : Nat.Prime 61099 :=
  lower_lucas _ 16 2 [2, 3, 17, 599]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc108 prNil)))) (by decide +kernel)
private theorem pc863 : Nat.Prime 61169 :=
  lower_lucas _ 16 3 [2, 3823]
    (prCons pc0 (prCons pc389 prNil)) (by decide +kernel)
private theorem pc864 : Nat.Prime 62773 :=
  lower_lucas _ 16 5 [2, 3, 5231]
    (prCons pc0 (prCons pc1 (prCons pc445 prNil))) (by decide +kernel)
private theorem pc865 : Nat.Prime 62971 :=
  lower_lucas _ 16 10 [2, 3, 5, 2099]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc285 prNil)))) (by decide +kernel)
private theorem pc866 : Nat.Prime 63311 :=
  lower_lucas _ 16 17 [2, 5, 13, 487]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc92 prNil)))) (by decide +kernel)
private theorem pc867 : Nat.Prime 63977 :=
  lower_lucas _ 16 3 [2, 11, 727]
    (prCons pc0 (prCons pc4 (prCons pc127 prNil))) (by decide +kernel)
private theorem pc868 : Nat.Prime 64171 :=
  lower_lucas _ 16 7 [2, 3, 5, 23, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc10 prNil))))) (by decide +kernel)
private theorem pc869 : Nat.Prime 64817 :=
  lower_lucas _ 16 3 [2, 4051]
    (prCons pc0 (prCons pc397 prNil)) (by decide +kernel)
private theorem pc870 : Nat.Prime 64921 :=
  lower_lucas _ 16 7 [2, 3, 5, 541]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc99 prNil)))) (by decide +kernel)
private theorem pc871 : Nat.Prime 65437 :=
  lower_lucas _ 16 6 [2, 3, 7, 19, 41]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc872 : Nat.Prime 65677 :=
  lower_lucas _ 17 2 [2, 3, 13, 421]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc81 prNil)))) (by decide +kernel)
private theorem pc873 : Nat.Prime 67261 :=
  lower_lucas _ 17 2 [2, 3, 5, 19, 59]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc16 prNil))))) (by decide +kernel)
private theorem pc874 : Nat.Prime 67741 :=
  lower_lucas _ 17 6 [2, 3, 5, 1129]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc183 prNil)))) (by decide +kernel)
private theorem pc875 : Nat.Prime 68147 :=
  lower_lucas _ 17 2 [2, 13, 2621]
    (prCons pc0 (prCons pc5 (prCons pc315 prNil))) (by decide +kernel)
private theorem pc876 : Nat.Prime 68213 :=
  lower_lucas _ 17 2 [2, 17053]
    (prCons pc0 (prCons pc685 prNil)) (by decide +kernel)
private theorem pc877 : Nat.Prime 68791 :=
  lower_lucas _ 17 3 [2, 3, 5, 2293]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc297 prNil)))) (by decide +kernel)
private theorem pc878 : Nat.Prime 69109 :=
  lower_lucas _ 17 2 [2, 3, 13, 443]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc85 prNil)))) (by decide +kernel)
private theorem pc879 : Nat.Prime 69539 :=
  lower_lucas _ 17 2 [2, 7, 4967]
    (prCons pc0 (prCons pc3 (prCons pc437 prNil))) (by decide +kernel)
private theorem pc880 : Nat.Prime 69833 :=
  lower_lucas _ 17 5 [2, 7, 29, 43]
    (prCons pc0 (prCons pc3 (prCons pc9 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc881 : Nat.Prime 70997 :=
  lower_lucas _ 17 2 [2, 17749]
    (prCons pc0 (prCons pc689 prNil)) (by decide +kernel)
private theorem pc882 : Nat.Prime 70999 :=
  lower_lucas _ 17 11 [2, 3, 11833]
    (prCons pc0 (prCons pc1 (prCons pc611 prNil))) (by decide +kernel)
private theorem pc883 : Nat.Prime 72091 :=
  lower_lucas _ 17 2 [2, 3, 5, 89]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc884 : Nat.Prime 72701 :=
  lower_lucas _ 17 2 [2, 5, 727]
    (prCons pc0 (prCons pc2 (prCons pc127 prNil))) (by decide +kernel)
private theorem pc885 : Nat.Prime 73243 :=
  lower_lucas _ 17 3 [2, 3, 13, 313]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc64 prNil)))) (by decide +kernel)
private theorem pc886 : Nat.Prime 74509 :=
  lower_lucas _ 17 2 [2, 3, 7, 887]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc150 prNil)))) (by decide +kernel)
private theorem pc887 : Nat.Prime 74747 :=
  lower_lucas _ 17 2 [2, 7, 19, 281]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc59 prNil)))) (by decide +kernel)
private theorem pc888 : Nat.Prime 75653 :=
  lower_lucas _ 17 2 [2, 18913]
    (prCons pc0 (prCons pc703 prNil)) (by decide +kernel)
private theorem pc889 : Nat.Prime 76039 :=
  lower_lucas _ 17 12 [2, 3, 19, 23, 29]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 (prCons pc9 prNil))))) (by decide +kernel)
private theorem pc890 : Nat.Prime 76099 :=
  lower_lucas _ 17 7 [2, 3, 11, 1153]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc185 prNil)))) (by decide +kernel)
private theorem pc891 : Nat.Prime 76369 :=
  lower_lucas _ 17 11 [2, 3, 37, 43]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc892 : Nat.Prime 76831 :=
  lower_lucas _ 17 29 [2, 3, 5, 13, 197]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc44 prNil))))) (by decide +kernel)
private theorem pc893 : Nat.Prime 77773 :=
  lower_lucas _ 17 2 [2, 3, 6481]
    (prCons pc0 (prCons pc1 (prCons pc494 prNil))) (by decide +kernel)
private theorem pc894 : Nat.Prime 77839 :=
  lower_lucas _ 17 3 [2, 3, 12973]
    (prCons pc0 (prCons pc1 (prCons pc633 prNil))) (by decide +kernel)
private theorem pc895 : Nat.Prime 78229 :=
  lower_lucas _ 17 2 [2, 3, 41, 53]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc896 : Nat.Prime 80629 :=
  lower_lucas _ 17 2 [2, 3, 6719]
    (prCons pc0 (prCons pc1 (prCons pc502 prNil))) (by decide +kernel)
private theorem pc897 : Nat.Prime 81197 :=
  lower_lucas _ 17 2 [2, 53, 383]
    (prCons pc0 (prCons pc15 (prCons pc75 prNil))) (by decide +kernel)
private theorem pc898 : Nat.Prime 81563 :=
  lower_lucas _ 17 2 [2, 13, 3137]
    (prCons pc0 (prCons pc5 (prCons pc351 prNil))) (by decide +kernel)
private theorem pc899 : Nat.Prime 82129 :=
  lower_lucas _ 17 13 [2, 3, 29, 59]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc900 : Nat.Prime 82339 :=
  lower_lucas _ 17 2 [2, 3, 13723]
    (prCons pc0 (prCons pc1 (prCons pc641 prNil))) (by decide +kernel)
private theorem pc901 : Nat.Prime 82847 :=
  lower_lucas _ 17 5 [2, 23, 1801]
    (prCons pc0 (prCons pc8 (prCons pc257 prNil))) (by decide +kernel)
private theorem pc902 : Nat.Prime 84317 :=
  lower_lucas _ 17 2 [2, 107, 197]
    (prCons pc0 (prCons pc27 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc903 : Nat.Prime 84463 :=
  lower_lucas _ 17 5 [2, 3, 7, 2011]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc277 prNil)))) (by decide +kernel)
private theorem pc904 : Nat.Prime 85121 :=
  lower_lucas _ 17 6 [2, 5, 7, 19]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc905 : Nat.Prime 85297 :=
  lower_lucas _ 17 15 [2, 3, 1777]
    (prCons pc0 (prCons pc1 (prCons pc254 prNil))) (by decide +kernel)
private theorem pc906 : Nat.Prime 86323 :=
  lower_lucas _ 17 2 [2, 3, 14387]
    (prCons pc0 (prCons pc1 (prCons pc651 prNil))) (by decide +kernel)
private theorem pc907 : Nat.Prime 86993 :=
  lower_lucas _ 17 3 [2, 5437]
    (prCons pc0 (prCons pc455 prNil)) (by decide +kernel)
private theorem pc908 : Nat.Prime 87697 :=
  lower_lucas _ 17 17 [2, 3, 7, 29]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc909 : Nat.Prime 91097 :=
  lower_lucas _ 17 3 [2, 59, 193]
    (prCons pc0 (prCons pc16 (prCons pc43 prNil))) (by decide +kernel)
private theorem pc910 : Nat.Prime 92153 :=
  lower_lucas _ 17 3 [2, 11519]
    (prCons pc0 (prCons pc605 prNil)) (by decide +kernel)
private theorem pc911 : Nat.Prime 92893 :=
  lower_lucas _ 17 5 [2, 3, 7741]
    (prCons pc0 (prCons pc1 (prCons pc534 prNil))) (by decide +kernel)
private theorem pc912 : Nat.Prime 92899 :=
  lower_lucas _ 17 7 [2, 3, 13, 397]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc77 prNil)))) (by decide +kernel)
private theorem pc913 : Nat.Prime 94483 :=
  lower_lucas _ 17 2 [2, 3, 29, 181]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc41 prNil)))) (by decide +kernel)
private theorem pc914 : Nat.Prime 94547 :=
  lower_lucas _ 17 2 [2, 41, 1153]
    (prCons pc0 (prCons pc12 (prCons pc185 prNil))) (by decide +kernel)
private theorem pc915 : Nat.Prime 95479 :=
  lower_lucas _ 17 17 [2, 3, 15913]
    (prCons pc0 (prCons pc1 (prCons pc665 prNil))) (by decide +kernel)
private theorem pc916 : Nat.Prime 95891 :=
  lower_lucas _ 17 2 [2, 5, 43, 223]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc47 prNil)))) (by decide +kernel)
private theorem pc917 : Nat.Prime 96443 :=
  lower_lucas _ 17 2 [2, 48221]
    (prCons pc0 (prCons pc825 prNil)) (by decide +kernel)
private theorem pc918 : Nat.Prime 97613 :=
  lower_lucas _ 17 2 [2, 23, 1061]
    (prCons pc0 (prCons pc8 (prCons pc172 prNil))) (by decide +kernel)
private theorem pc919 : Nat.Prime 97729 :=
  lower_lucas _ 17 13 [2, 3, 509]
    (prCons pc0 (prCons pc1 (prCons pc96 prNil))) (by decide +kernel)
private theorem pc920 : Nat.Prime 97919 :=
  lower_lucas _ 17 23 [2, 173, 283]
    (prCons pc0 (prCons pc39 (prCons pc60 prNil))) (by decide +kernel)
private theorem pc921 : Nat.Prime 98641 :=
  lower_lucas _ 17 17 [2, 3, 5, 137]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc32 prNil)))) (by decide +kernel)
private theorem pc922 : Nat.Prime 100847 :=
  lower_lucas _ 17 5 [2, 50423]
    (prCons pc0 (prCons pc833 prNil)) (by decide +kernel)
private theorem pc923 : Nat.Prime 102451 :=
  lower_lucas _ 17 3 [2, 3, 5, 683]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc122 prNil)))) (by decide +kernel)
private theorem pc924 : Nat.Prime 102911 :=
  lower_lucas _ 17 7 [2, 5, 41, 251]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc53 prNil)))) (by decide +kernel)
private theorem pc925 : Nat.Prime 103079 :=
  lower_lucas _ 17 7 [2, 51539]
    (prCons pc0 (prCons pc835 prNil)) (by decide +kernel)
private theorem pc926 : Nat.Prime 103613 :=
  lower_lucas _ 17 2 [2, 25903]
    (prCons pc0 (prCons pc744 prNil)) (by decide +kernel)
private theorem pc927 : Nat.Prime 104393 :=
  lower_lucas _ 17 3 [2, 13049]
    (prCons pc0 (prCons pc635 prNil)) (by decide +kernel)
private theorem pc928 : Nat.Prime 104759 :=
  lower_lucas _ 17 7 [2, 52379]
    (prCons pc0 (prCons pc839 prNil)) (by decide +kernel)
private theorem pc929 : Nat.Prime 106207 :=
  lower_lucas _ 17 6 [2, 3, 31, 571]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc104 prNil)))) (by decide +kernel)
private theorem pc930 : Nat.Prime 107021 :=
  lower_lucas _ 17 7 [2, 5, 5351]
    (prCons pc0 (prCons pc2 (prCons pc452 prNil))) (by decide +kernel)
private theorem pc931 : Nat.Prime 108131 :=
  lower_lucas _ 17 6 [2, 5, 11, 983]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc160 prNil)))) (by decide +kernel)
private theorem pc932 : Nat.Prime 108263 :=
  lower_lucas _ 17 5 [2, 7, 11, 19, 37]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc7 (prCons pc11 prNil))))) (by decide +kernel)
private theorem pc933 : Nat.Prime 108439 :=
  lower_lucas _ 17 3 [2, 3, 11, 31, 53]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc10 (prCons pc15 prNil))))) (by decide +kernel)
private theorem pc934 : Nat.Prime 109567 :=
  lower_lucas _ 17 5 [2, 3, 2029]
    (prCons pc0 (prCons pc1 (prCons pc279 prNil))) (by decide +kernel)
private theorem pc935 : Nat.Prime 109751 :=
  lower_lucas _ 17 11 [2, 5, 439]
    (prCons pc0 (prCons pc2 (prCons pc84 prNil))) (by decide +kernel)
private theorem pc936 : Nat.Prime 109789 :=
  lower_lucas _ 17 10 [2, 3, 7, 1307]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc201 prNil)))) (by decide +kernel)
private theorem pc937 : Nat.Prime 109919 :=
  lower_lucas _ 17 17 [2, 54959]
    (prCons pc0 (prCons pc850 prNil)) (by decide +kernel)
private theorem pc938 : Nat.Prime 113513 :=
  lower_lucas _ 17 3 [2, 7, 2027]
    (prCons pc0 (prCons pc3 (prCons pc278 prNil))) (by decide +kernel)
private theorem pc939 : Nat.Prime 113903 :=
  lower_lucas _ 17 5 [2, 56951]
    (prCons pc0 (prCons pc855 prNil)) (by decide +kernel)
private theorem pc940 : Nat.Prime 113989 :=
  lower_lucas _ 17 6 [2, 3, 7, 23, 59]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc16 prNil))))) (by decide +kernel)
private theorem pc941 : Nat.Prime 115751 :=
  lower_lucas _ 17 11 [2, 5, 463]
    (prCons pc0 (prCons pc2 (prCons pc89 prNil))) (by decide +kernel)
private theorem pc942 : Nat.Prime 116797 :=
  lower_lucas _ 17 5 [2, 3, 9733]
    (prCons pc0 (prCons pc1 (prCons pc575 prNil))) (by decide +kernel)
private theorem pc943 : Nat.Prime 117517 :=
  lower_lucas _ 17 6 [2, 3, 7, 1399]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc208 prNil)))) (by decide +kernel)
private theorem pc944 : Nat.Prime 117541 :=
  lower_lucas _ 17 10 [2, 3, 5, 653]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc117 prNil)))) (by decide +kernel)
private theorem pc945 : Nat.Prime 118093 :=
  lower_lucas _ 17 2 [2, 3, 13, 757]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc132 prNil)))) (by decide +kernel)
private theorem pc946 : Nat.Prime 118163 :=
  lower_lucas _ 17 5 [2, 11, 41, 131]
    (prCons pc0 (prCons pc4 (prCons pc12 (prCons pc31 prNil)))) (by decide +kernel)
private theorem pc947 : Nat.Prime 118543 :=
  lower_lucas _ 17 6 [2, 3, 23, 859]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc146 prNil)))) (by decide +kernel)
private theorem pc948 : Nat.Prime 121403 :=
  lower_lucas _ 17 2 [2, 101, 601]
    (prCons pc0 (prCons pc25 (prCons pc109 prNil))) (by decide +kernel)
private theorem pc949 : Nat.Prime 123419 :=
  lower_lucas _ 17 2 [2, 23, 2683]
    (prCons pc0 (prCons pc8 (prCons pc320 prNil))) (by decide +kernel)
private theorem pc950 : Nat.Prime 124309 :=
  lower_lucas _ 17 2 [2, 3, 1151]
    (prCons pc0 (prCons pc1 (prCons pc184 prNil))) (by decide +kernel)
private theorem pc951 : Nat.Prime 125093 :=
  lower_lucas _ 17 2 [2, 11, 2843]
    (prCons pc0 (prCons pc4 (prCons pc335 prNil))) (by decide +kernel)
private theorem pc952 : Nat.Prime 126601 :=
  lower_lucas _ 17 11 [2, 3, 5, 211]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc46 prNil)))) (by decide +kernel)
private theorem pc953 : Nat.Prime 127649 :=
  lower_lucas _ 17 3 [2, 3989]
    (prCons pc0 (prCons pc393 prNil)) (by decide +kernel)
private theorem pc954 : Nat.Prime 127669 :=
  lower_lucas _ 17 2 [2, 3, 10639]
    (prCons pc0 (prCons pc1 (prCons pc590 prNil))) (by decide +kernel)
private theorem pc955 : Nat.Prime 128761 :=
  lower_lucas _ 17 14 [2, 3, 5, 29, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc11 prNil))))) (by decide +kernel)
private theorem pc956 : Nat.Prime 128767 :=
  lower_lucas _ 17 5 [2, 3, 11, 1951]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc270 prNil)))) (by decide +kernel)
private theorem pc957 : Nat.Prime 130201 :=
  lower_lucas _ 17 13 [2, 3, 5, 7, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc10 prNil))))) (by decide +kernel)
private theorem pc958 : Nat.Prime 131783 :=
  lower_lucas _ 18 10 [2, 7, 9413]
    (prCons pc0 (prCons pc3 (prCons pc569 prNil))) (by decide +kernel)
private theorem pc959 : Nat.Prime 134839 :=
  lower_lucas _ 18 3 [2, 3, 11, 227]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc48 prNil)))) (by decide +kernel)
private theorem pc960 : Nat.Prime 134887 :=
  lower_lucas _ 18 3 [2, 3, 22481]
    (prCons pc0 (prCons pc1 (prCons pc723 prNil))) (by decide +kernel)
private theorem pc961 : Nat.Prime 135019 :=
  lower_lucas _ 18 2 [2, 3, 13, 577]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc105 prNil)))) (by decide +kernel)
private theorem pc962 : Nat.Prime 135841 :=
  lower_lucas _ 18 7 [2, 3, 5, 283]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc60 prNil)))) (by decide +kernel)
private theorem pc963 : Nat.Prime 136333 :=
  lower_lucas _ 18 2 [2, 3, 7, 541]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc99 prNil)))) (by decide +kernel)
private theorem pc964 : Nat.Prime 137359 :=
  lower_lucas _ 18 6 [2, 3, 13, 587]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc106 prNil)))) (by decide +kernel)
private theorem pc965 : Nat.Prime 138959 :=
  lower_lucas _ 18 7 [2, 17, 61, 67]
    (prCons pc0 (prCons pc6 (prCons pc17 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc966 : Nat.Prime 142111 :=
  lower_lucas _ 18 6 [2, 3, 5, 1579]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc232 prNil)))) (by decide +kernel)
private theorem pc967 : Nat.Prime 142327 :=
  lower_lucas _ 18 3 [2, 3, 7907]
    (prCons pc0 (prCons pc1 (prCons pc538 prNil))) (by decide +kernel)
private theorem pc968 : Nat.Prime 144169 :=
  lower_lucas _ 18 23 [2, 3, 6007]
    (prCons pc0 (prCons pc1 (prCons pc478 prNil))) (by decide +kernel)
private theorem pc969 : Nat.Prime 144439 :=
  lower_lucas _ 18 6 [2, 3, 7, 19, 181]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc41 prNil))))) (by decide +kernel)
private theorem pc970 : Nat.Prime 144583 :=
  lower_lucas _ 18 3 [2, 3, 24097]
    (prCons pc0 (prCons pc1 (prCons pc734 prNil))) (by decide +kernel)
private theorem pc971 : Nat.Prime 144883 :=
  lower_lucas _ 18 2 [2, 3, 2683]
    (prCons pc0 (prCons pc1 (prCons pc320 prNil))) (by decide +kernel)
private theorem pc972 : Nat.Prime 147793 :=
  lower_lucas _ 18 5 [2, 3, 3079]
    (prCons pc0 (prCons pc1 (prCons pc348 prNil))) (by decide +kernel)
private theorem pc973 : Nat.Prime 147863 :=
  lower_lucas _ 18 7 [2, 11, 13, 47]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc974 : Nat.Prime 148171 :=
  lower_lucas _ 18 2 [2, 3, 5, 11, 449]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc86 prNil))))) (by decide +kernel)
private theorem pc975 : Nat.Prime 149711 :=
  lower_lucas _ 18 7 [2, 5, 11, 1361]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc204 prNil)))) (by decide +kernel)
private theorem pc976 : Nat.Prime 150649 :=
  lower_lucas _ 18 17 [2, 3, 6277]
    (prCons pc0 (prCons pc1 (prCons pc488 prNil))) (by decide +kernel)
private theorem pc977 : Nat.Prime 152717 :=
  lower_lucas _ 18 2 [2, 73, 523]
    (prCons pc0 (prCons pc20 (prCons pc98 prNil))) (by decide +kernel)
private theorem pc978 : Nat.Prime 154153 :=
  lower_lucas _ 18 5 [2, 3, 2141]
    (prCons pc0 (prCons pc1 (prCons pc288 prNil))) (by decide +kernel)
private theorem pc979 : Nat.Prime 156727 :=
  lower_lucas _ 18 3 [2, 3, 8707]
    (prCons pc0 (prCons pc1 (prCons pc552 prNil))) (by decide +kernel)
private theorem pc980 : Nat.Prime 156887 :=
  lower_lucas _ 18 5 [2, 47, 1669]
    (prCons pc0 (prCons pc14 (prCons pc242 prNil))) (by decide +kernel)
private theorem pc981 : Nat.Prime 157177 :=
  lower_lucas _ 18 13 [2, 3, 37, 59]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc982 : Nat.Prime 157207 :=
  lower_lucas _ 18 5 [2, 3, 7, 19, 197]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc44 prNil))))) (by decide +kernel)
private theorem pc983 : Nat.Prime 158507 :=
  lower_lucas _ 18 2 [2, 41, 1933]
    (prCons pc0 (prCons pc12 (prCons pc269 prNil))) (by decide +kernel)
private theorem pc984 : Nat.Prime 159209 :=
  lower_lucas _ 18 3 [2, 7, 2843]
    (prCons pc0 (prCons pc3 (prCons pc335 prNil))) (by decide +kernel)
private theorem pc985 : Nat.Prime 160481 :=
  lower_lucas _ 18 3 [2, 5, 17, 59]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc986 : Nat.Prime 161047 :=
  lower_lucas _ 18 5 [2, 3, 23, 389]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc76 prNil)))) (by decide +kernel)
private theorem pc987 : Nat.Prime 161141 :=
  lower_lucas _ 18 3 [2, 5, 7, 1151]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc184 prNil)))) (by decide +kernel)
private theorem pc988 : Nat.Prime 163151 :=
  lower_lucas _ 18 7 [2, 5, 13, 251]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc53 prNil)))) (by decide +kernel)
private theorem pc989 : Nat.Prime 167891 :=
  lower_lucas _ 18 2 [2, 5, 103, 163]
    (prCons pc0 (prCons pc2 (prCons pc26 (prCons pc37 prNil)))) (by decide +kernel)
private theorem pc990 : Nat.Prime 168253 :=
  lower_lucas _ 18 14 [2, 3, 7, 2003]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc276 prNil)))) (by decide +kernel)
private theorem pc991 : Nat.Prime 170609 :=
  lower_lucas _ 18 3 [2, 10663]
    (prCons pc0 (prCons pc591 prNil)) (by decide +kernel)
private theorem pc992 : Nat.Prime 170669 :=
  lower_lucas _ 18 2 [2, 42667]
    (prCons pc0 (prCons pc809 prNil)) (by decide +kernel)
private theorem pc993 : Nat.Prime 170711 :=
  lower_lucas _ 18 7 [2, 5, 43, 397]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc77 prNil)))) (by decide +kernel)
private theorem pc994 : Nat.Prime 171401 :=
  lower_lucas _ 18 3 [2, 5, 857]
    (prCons pc0 (prCons pc2 (prCons pc145 prNil))) (by decide +kernel)
private theorem pc995 : Nat.Prime 171757 :=
  lower_lucas _ 18 7 [2, 3, 13, 367]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc72 prNil)))) (by decide +kernel)
private theorem pc996 : Nat.Prime 174487 :=
  lower_lucas _ 18 3 [2, 3, 13, 2237]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc292 prNil)))) (by decide +kernel)
private theorem pc997 : Nat.Prime 175069 :=
  lower_lucas _ 18 2 [2, 3, 1621]
    (prCons pc0 (prCons pc1 (prCons pc238 prNil))) (by decide +kernel)
private theorem pc998 : Nat.Prime 175781 :=
  lower_lucas _ 18 2 [2, 5, 11, 17, 47]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc6 (prCons pc14 prNil))))) (by decide +kernel)
private theorem pc999 : Nat.Prime 176227 :=
  lower_lucas _ 18 2 [2, 3, 23, 1277]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc196 prNil)))) (by decide +kernel)
private theorem pc1000 : Nat.Prime 176857 :=
  lower_lucas _ 18 5 [2, 3, 7369]
    (prCons pc0 (prCons pc1 (prCons pc524 prNil))) (by decide +kernel)
private theorem pc1001 : Nat.Prime 177511 :=
  lower_lucas _ 18 3 [2, 3, 5, 61, 97]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc17 (prCons pc24 prNil))))) (by decide +kernel)
private theorem pc1002 : Nat.Prime 179261 :=
  lower_lucas _ 18 2 [2, 5, 8963]
    (prCons pc0 (prCons pc2 (prCons pc559 prNil))) (by decide +kernel)
private theorem pc1003 : Nat.Prime 179951 :=
  lower_lucas _ 18 7 [2, 5, 59, 61]
    (prCons pc0 (prCons pc2 (prCons pc16 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc1004 : Nat.Prime 181157 :=
  lower_lucas _ 18 2 [2, 45289]
    (prCons pc0 (prCons pc817 prNil)) (by decide +kernel)
private theorem pc1005 : Nat.Prime 182653 :=
  lower_lucas _ 18 2 [2, 3, 31, 491]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc93 prNil)))) (by decide +kernel)
private theorem pc1006 : Nat.Prime 182953 :=
  lower_lucas _ 18 5 [2, 3, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc1007 : Nat.Prime 187559 :=
  lower_lucas _ 18 7 [2, 7, 13397]
    (prCons pc0 (prCons pc3 (prCons pc638 prNil))) (by decide +kernel)
private theorem pc1008 : Nat.Prime 188519 :=
  lower_lucas _ 18 7 [2, 11, 19, 41]
    (prCons pc0 (prCons pc4 (prCons pc7 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc1009 : Nat.Prime 188707 :=
  lower_lucas _ 18 3 [2, 3, 7, 4493]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc420 prNil)))) (by decide +kernel)
private theorem pc1010 : Nat.Prime 189017 :=
  lower_lucas _ 18 3 [2, 23627]
    (prCons pc0 (prCons pc731 prNil)) (by decide +kernel)
private theorem pc1011 : Nat.Prime 192887 :=
  lower_lucas _ 18 5 [2, 96443]
    (prCons pc0 (prCons pc917 prNil)) (by decide +kernel)
private theorem pc1012 : Nat.Prime 193619 :=
  lower_lucas _ 18 2 [2, 131, 739]
    (prCons pc0 (prCons pc31 (prCons pc129 prNil))) (by decide +kernel)
private theorem pc1013 : Nat.Prime 193763 :=
  lower_lucas _ 18 2 [2, 19, 5099]
    (prCons pc0 (prCons pc7 (prCons pc441 prNil))) (by decide +kernel)
private theorem pc1014 : Nat.Prime 194413 :=
  lower_lucas _ 18 2 [2, 3, 17, 953]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc158 prNil)))) (by decide +kernel)
private theorem pc1015 : Nat.Prime 196429 :=
  lower_lucas _ 18 2 [2, 3, 16369]
    (prCons pc0 (prCons pc1 (prCons pc675 prNil))) (by decide +kernel)
private theorem pc1016 : Nat.Prime 200033 :=
  lower_lucas _ 18 3 [2, 7, 19, 47]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc1017 : Nat.Prime 200351 :=
  lower_lucas _ 18 7 [2, 5, 4007]
    (prCons pc0 (prCons pc2 (prCons pc395 prNil))) (by decide +kernel)
private theorem pc1018 : Nat.Prime 203317 :=
  lower_lucas _ 18 6 [2, 3, 16943]
    (prCons pc0 (prCons pc1 (prCons pc683 prNil))) (by decide +kernel)
private theorem pc1019 : Nat.Prime 203977 :=
  lower_lucas _ 18 5 [2, 3, 2833]
    (prCons pc0 (prCons pc1 (prCons pc334 prNil))) (by decide +kernel)
private theorem pc1020 : Nat.Prime 204509 :=
  lower_lucas _ 18 2 [2, 29, 41, 43]
    (prCons pc0 (prCons pc9 (prCons pc12 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc1021 : Nat.Prime 205111 :=
  lower_lucas _ 18 3 [2, 3, 5, 43, 53]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 (prCons pc15 prNil))))) (by decide +kernel)
private theorem pc1022 : Nat.Prime 207269 :=
  lower_lucas _ 18 2 [2, 51817]
    (prCons pc0 (prCons pc837 prNil)) (by decide +kernel)
private theorem pc1023 : Nat.Prime 208787 :=
  lower_lucas _ 18 2 [2, 104393]
    (prCons pc0 (prCons pc927 prNil)) (by decide +kernel)
private theorem pc1024 : Nat.Prime 209249 :=
  lower_lucas _ 18 6 [2, 13, 503]
    (prCons pc0 (prCons pc5 (prCons pc95 prNil))) (by decide +kernel)
private theorem pc1025 : Nat.Prime 210031 :=
  lower_lucas _ 18 6 [2, 3, 5, 7001]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc513 prNil)))) (by decide +kernel)
private theorem pc1026 : Nat.Prime 212897 :=
  lower_lucas _ 18 3 [2, 6653]
    (prCons pc0 (prCons pc500 prNil)) (by decide +kernel)
private theorem pc1027 : Nat.Prime 214043 :=
  lower_lucas _ 18 2 [2, 107021]
    (prCons pc0 (prCons pc930 prNil)) (by decide +kernel)
private theorem pc1028 : Nat.Prime 214589 :=
  lower_lucas _ 18 2 [2, 11, 4877]
    (prCons pc0 (prCons pc4 (prCons pc436 prNil))) (by decide +kernel)
private theorem pc1029 : Nat.Prime 215659 :=
  lower_lucas _ 18 2 [2, 3, 11981]
    (prCons pc0 (prCons pc1 (prCons pc614 prNil))) (by decide +kernel)
private theorem pc1030 : Nat.Prime 216233 :=
  lower_lucas _ 18 3 [2, 151, 179]
    (prCons pc0 (prCons pc35 (prCons pc40 prNil))) (by decide +kernel)
private theorem pc1031 : Nat.Prime 216263 :=
  lower_lucas _ 18 5 [2, 108131]
    (prCons pc0 (prCons pc931 prNil)) (by decide +kernel)
private theorem pc1032 : Nat.Prime 216421 :=
  lower_lucas _ 18 2 [2, 3, 5, 3607]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc380 prNil)))) (by decide +kernel)
private theorem pc1033 : Nat.Prime 219503 :=
  lower_lucas _ 18 5 [2, 109751]
    (prCons pc0 (prCons pc935 prNil)) (by decide +kernel)
private theorem pc1034 : Nat.Prime 219787 :=
  lower_lucas _ 18 2 [2, 3, 7, 5233]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc446 prNil)))) (by decide +kernel)
private theorem pc1035 : Nat.Prime 220391 :=
  lower_lucas _ 18 13 [2, 5, 22039]
    (prCons pc0 (prCons pc2 (prCons pc721 prNil))) (by decide +kernel)
private theorem pc1036 : Nat.Prime 222991 :=
  lower_lucas _ 18 3 [2, 3, 5, 7433]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc525 prNil)))) (by decide +kernel)
private theorem pc1037 : Nat.Prime 226549 :=
  lower_lucas _ 18 18 [2, 3, 7, 29, 31]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 (prCons pc10 prNil))))) (by decide +kernel)
private theorem pc1038 : Nat.Prime 227303 :=
  lower_lucas _ 18 5 [2, 29, 3919]
    (prCons pc0 (prCons pc9 (prCons pc392 prNil))) (by decide +kernel)
private theorem pc1039 : Nat.Prime 228713 :=
  lower_lucas _ 18 6 [2, 11, 23, 113]
    (prCons pc0 (prCons pc4 (prCons pc8 (prCons pc29 prNil)))) (by decide +kernel)
private theorem pc1040 : Nat.Prime 230059 :=
  lower_lucas _ 18 2 [2, 3, 12781]
    (prCons pc0 (prCons pc1 (prCons pc630 prNil))) (by decide +kernel)
private theorem pc1041 : Nat.Prime 231559 :=
  lower_lucas _ 18 3 [2, 3, 38593]
    (prCons pc0 (prCons pc1 (prCons pc797 prNil))) (by decide +kernel)
private theorem pc1042 : Nat.Prime 237053 :=
  lower_lucas _ 18 2 [2, 59263]
    (prCons pc0 (prCons pc858 prNil)) (by decide +kernel)
private theorem pc1043 : Nat.Prime 242807 :=
  lower_lucas _ 18 5 [2, 121403]
    (prCons pc0 (prCons pc948 prNil)) (by decide +kernel)
private theorem pc1044 : Nat.Prime 245741 :=
  lower_lucas _ 18 2 [2, 5, 11, 1117]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc181 prNil)))) (by decide +kernel)
private theorem pc1045 : Nat.Prime 247001 :=
  lower_lucas _ 18 3 [2, 5, 13, 19]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc1046 : Nat.Prime 248797 :=
  lower_lucas _ 18 2 [2, 3, 6911]
    (prCons pc0 (prCons pc1 (prCons pc508 prNil))) (by decide +kernel)
private theorem pc1047 : Nat.Prime 251861 :=
  lower_lucas _ 18 2 [2, 5, 7, 257]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc54 prNil)))) (by decide +kernel)
private theorem pc1048 : Nat.Prime 253321 :=
  lower_lucas _ 18 14 [2, 3, 5, 2111]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc286 prNil)))) (by decide +kernel)
private theorem pc1049 : Nat.Prime 253871 :=
  lower_lucas _ 18 14 [2, 5, 53, 479]
    (prCons pc0 (prCons pc2 (prCons pc15 (prCons pc91 prNil)))) (by decide +kernel)
private theorem pc1050 : Nat.Prime 255209 :=
  lower_lucas _ 18 3 [2, 19, 23, 73]
    (prCons pc0 (prCons pc7 (prCons pc8 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc1051 : Nat.Prime 255361 :=
  lower_lucas _ 18 13 [2, 3, 5, 7, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc7 prNil))))) (by decide +kernel)
private theorem pc1052 : Nat.Prime 260893 :=
  lower_lucas _ 18 2 [2, 3, 7247]
    (prCons pc0 (prCons pc1 (prCons pc521 prNil))) (by decide +kernel)
private theorem pc1053 : Nat.Prime 261281 :=
  lower_lucas _ 18 3 [2, 5, 23, 71]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc1054 : Nat.Prime 263567 :=
  lower_lucas _ 19 5 [2, 131783]
    (prCons pc0 (prCons pc958 prNil)) (by decide +kernel)
private theorem pc1055 : Nat.Prime 264113 :=
  lower_lucas _ 19 3 [2, 17, 971]
    (prCons pc0 (prCons pc6 (prCons pc159 prNil))) (by decide +kernel)
private theorem pc1056 : Nat.Prime 269897 :=
  lower_lucas _ 19 3 [2, 11, 3067]
    (prCons pc0 (prCons pc4 (prCons pc347 prNil))) (by decide +kernel)
private theorem pc1057 : Nat.Prime 272257 :=
  lower_lucas _ 19 5 [2, 3, 709]
    (prCons pc0 (prCons pc1 (prCons pc125 prNil))) (by decide +kernel)
private theorem pc1058 : Nat.Prime 274187 :=
  lower_lucas _ 19 2 [2, 11, 103]
    (prCons pc0 (prCons pc4 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc1059 : Nat.Prime 275573 :=
  lower_lucas _ 19 2 [2, 11, 6263]
    (prCons pc0 (prCons pc4 (prCons pc487 prNil))) (by decide +kernel)
private theorem pc1060 : Nat.Prime 276461 :=
  lower_lucas _ 19 2 [2, 5, 23, 601]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc109 prNil)))) (by decide +kernel)
private theorem pc1061 : Nat.Prime 281249 :=
  lower_lucas _ 19 3 [2, 11, 17, 47]
    (prCons pc0 (prCons pc4 (prCons pc6 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc1062 : Nat.Prime 281509 :=
  lower_lucas _ 19 6 [2, 3, 23459]
    (prCons pc0 (prCons pc1 (prCons pc730 prNil))) (by decide +kernel)
private theorem pc1063 : Nat.Prime 281971 :=
  lower_lucas _ 19 2 [2, 3, 5, 13, 241]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc52 prNil))))) (by decide +kernel)
private theorem pc1064 : Nat.Prime 283519 :=
  lower_lucas _ 19 6 [2, 3, 19, 829]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc143 prNil)))) (by decide +kernel)
private theorem pc1065 : Nat.Prime 283553 :=
  lower_lucas _ 19 3 [2, 8861]
    (prCons pc0 (prCons pc556 prNil)) (by decide +kernel)
private theorem pc1066 : Nat.Prime 289717 :=
  lower_lucas _ 19 2 [2, 3, 7, 3449]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc370 prNil)))) (by decide +kernel)
private theorem pc1067 : Nat.Prime 290993 :=
  lower_lucas _ 19 3 [2, 13, 1399]
    (prCons pc0 (prCons pc5 (prCons pc208 prNil))) (by decide +kernel)
private theorem pc1068 : Nat.Prime 291971 :=
  lower_lucas _ 19 6 [2, 5, 7, 43, 97]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc13 (prCons pc24 prNil))))) (by decide +kernel)
private theorem pc1069 : Nat.Prime 293257 :=
  lower_lucas _ 19 15 [2, 3, 4073]
    (prCons pc0 (prCons pc1 (prCons pc398 prNil))) (by decide +kernel)
private theorem pc1070 : Nat.Prime 294731 :=
  lower_lucas _ 19 2 [2, 5, 29473]
    (prCons pc0 (prCons pc2 (prCons pc767 prNil))) (by decide +kernel)
private theorem pc1071 : Nat.Prime 295123 :=
  lower_lucas _ 19 2 [2, 3, 101, 487]
    (prCons pc0 (prCons pc1 (prCons pc25 (prCons pc92 prNil)))) (by decide +kernel)
private theorem pc1072 : Nat.Prime 295199 :=
  lower_lucas _ 19 7 [2, 103, 1433]
    (prCons pc0 (prCons pc26 (prCons pc212 prNil))) (by decide +kernel)
private theorem pc1073 : Nat.Prime 301211 :=
  lower_lucas _ 19 7 [2, 5, 7, 13, 331]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc66 prNil))))) (by decide +kernel)
private theorem pc1074 : Nat.Prime 301753 :=
  lower_lucas _ 19 10 [2, 3, 11, 127]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc1075 : Nat.Prime 303571 :=
  lower_lucas _ 19 3 [2, 3, 5, 3373]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc366 prNil)))) (by decide +kernel)
private theorem pc1076 : Nat.Prime 307253 :=
  lower_lucas _ 19 2 [2, 11, 6983]
    (prCons pc0 (prCons pc4 (prCons pc511 prNil))) (by decide +kernel)
private theorem pc1077 : Nat.Prime 309671 :=
  lower_lucas _ 19 13 [2, 5, 173, 179]
    (prCons pc0 (prCons pc2 (prCons pc39 (prCons pc40 prNil)))) (by decide +kernel)
private theorem pc1078 : Nat.Prime 309823 :=
  lower_lucas _ 19 5 [2, 3, 51637]
    (prCons pc0 (prCons pc1 (prCons pc836 prNil))) (by decide +kernel)
private theorem pc1079 : Nat.Prime 310169 :=
  lower_lucas _ 19 3 [2, 137, 283]
    (prCons pc0 (prCons pc32 (prCons pc60 prNil))) (by decide +kernel)
private theorem pc1080 : Nat.Prime 313567 :=
  lower_lucas _ 19 5 [2, 3, 11, 4751]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc433 prNil)))) (by decide +kernel)
private theorem pc1081 : Nat.Prime 316633 :=
  lower_lucas _ 19 5 [2, 3, 79, 167]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc38 prNil)))) (by decide +kernel)
private theorem pc1082 : Nat.Prime 321367 :=
  lower_lucas _ 19 3 [2, 3, 19, 2819]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc333 prNil)))) (by decide +kernel)
private theorem pc1083 : Nat.Prime 322351 :=
  lower_lucas _ 19 3 [2, 3, 5, 7, 307]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc62 prNil))))) (by decide +kernel)
private theorem pc1084 : Nat.Prime 323251 :=
  lower_lucas _ 19 10 [2, 3, 5, 431]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc82 prNil)))) (by decide +kernel)
private theorem pc1085 : Nat.Prime 333667 :=
  lower_lucas _ 19 2 [2, 3, 37, 167]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc38 prNil)))) (by decide +kernel)
private theorem pc1086 : Nat.Prime 336221 :=
  lower_lucas _ 19 2 [2, 5, 16811]
    (prCons pc0 (prCons pc2 (prCons pc681 prNil))) (by decide +kernel)
private theorem pc1087 : Nat.Prime 339121 :=
  lower_lucas _ 19 11 [2, 3, 5, 157]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc36 prNil)))) (by decide +kernel)
private theorem pc1088 : Nat.Prime 341339 :=
  lower_lucas _ 19 2 [2, 170669]
    (prCons pc0 (prCons pc992 prNil)) (by decide +kernel)
private theorem pc1089 : Nat.Prime 342803 :=
  lower_lucas _ 19 2 [2, 171401]
    (prCons pc0 (prCons pc994 prNil)) (by decide +kernel)
private theorem pc1090 : Nat.Prime 344153 :=
  lower_lucas _ 19 3 [2, 43019]
    (prCons pc0 (prCons pc811 prNil)) (by decide +kernel)
private theorem pc1091 : Nat.Prime 344629 :=
  lower_lucas _ 19 2 [2, 3, 3191]
    (prCons pc0 (prCons pc1 (prCons pc354 prNil))) (by decide +kernel)
private theorem pc1092 : Nat.Prime 347167 :=
  lower_lucas _ 19 3 [2, 3, 2143]
    (prCons pc0 (prCons pc1 (prCons pc289 prNil))) (by decide +kernel)
private theorem pc1093 : Nat.Prime 352007 :=
  lower_lucas _ 19 5 [2, 73, 2411]
    (prCons pc0 (prCons pc20 (prCons pc305 prNil))) (by decide +kernel)
private theorem pc1094 : Nat.Prime 354181 :=
  lower_lucas _ 19 10 [2, 3, 5, 5903]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc473 prNil)))) (by decide +kernel)
private theorem pc1095 : Nat.Prime 364873 :=
  lower_lucas _ 19 5 [2, 3, 23, 661]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc119 prNil)))) (by decide +kernel)
private theorem pc1096 : Nat.Prime 366733 :=
  lower_lucas _ 19 2 [2, 3, 61, 167]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc38 prNil)))) (by decide +kernel)
private theorem pc1097 : Nat.Prime 366869 :=
  lower_lucas _ 19 2 [2, 41, 2237]
    (prCons pc0 (prCons pc12 (prCons pc292 prNil))) (by decide +kernel)
private theorem pc1098 : Nat.Prime 367049 :=
  lower_lucas _ 19 3 [2, 11, 43, 97]
    (prCons pc0 (prCons pc4 (prCons pc13 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc1099 : Nat.Prime 367321 :=
  lower_lucas _ 19 7 [2, 3, 5, 3061]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc346 prNil)))) (by decide +kernel)
private theorem pc1100 : Nat.Prime 368653 :=
  lower_lucas _ 19 7 [2, 3, 31, 991]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc161 prNil)))) (by decide +kernel)
private theorem pc1101 : Nat.Prime 371491 :=
  lower_lucas _ 19 2 [2, 3, 5, 7, 29, 61]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc9 (prCons pc17 prNil)))))) (by decide +kernel)
private theorem pc1102 : Nat.Prime 371573 :=
  lower_lucas _ 19 2 [2, 92893]
    (prCons pc0 (prCons pc911 prNil)) (by decide +kernel)
private theorem pc1103 : Nat.Prime 375119 :=
  lower_lucas _ 19 17 [2, 187559]
    (prCons pc0 (prCons pc1007 prNil)) (by decide +kernel)
private theorem pc1104 : Nat.Prime 376639 :=
  lower_lucas _ 19 6 [2, 3, 62773]
    (prCons pc0 (prCons pc1 (prCons pc864 prNil))) (by decide +kernel)
private theorem pc1105 : Nat.Prime 381817 :=
  lower_lucas _ 19 5 [2, 3, 5303]
    (prCons pc0 (prCons pc1 (prCons pc448 prNil))) (by decide +kernel)
private theorem pc1106 : Nat.Prime 381917 :=
  lower_lucas _ 19 2 [2, 95479]
    (prCons pc0 (prCons pc915 prNil)) (by decide +kernel)
private theorem pc1107 : Nat.Prime 382519 :=
  lower_lucas _ 19 7 [2, 3, 79, 269]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc56 prNil)))) (by decide +kernel)
private theorem pc1108 : Nat.Prime 391249 :=
  lower_lucas _ 19 7 [2, 3, 11, 13, 19]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc7 prNil))))) (by decide +kernel)
private theorem pc1109 : Nat.Prime 397897 :=
  lower_lucas _ 19 7 [2, 3, 59, 281]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc59 prNil)))) (by decide +kernel)
private theorem pc1110 : Nat.Prime 399277 :=
  lower_lucas _ 19 5 [2, 3, 3697]
    (prCons pc0 (prCons pc1 (prCons pc385 prNil))) (by decide +kernel)
private theorem pc1111 : Nat.Prime 404113 :=
  lower_lucas _ 19 7 [2, 3, 8419]
    (prCons pc0 (prCons pc1 (prCons pc547 prNil))) (by decide +kernel)
private theorem pc1112 : Nat.Prime 409081 :=
  lower_lucas _ 19 22 [2, 3, 5, 7, 487]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc92 prNil))))) (by decide +kernel)
private theorem pc1113 : Nat.Prime 411083 :=
  lower_lucas _ 19 5 [2, 7, 29363]
    (prCons pc0 (prCons pc3 (prCons pc766 prNil))) (by decide +kernel)
private theorem pc1114 : Nat.Prime 411479 :=
  lower_lucas _ 19 17 [2, 233, 883]
    (prCons pc0 (prCons pc50 (prCons pc149 prNil))) (by decide +kernel)
private theorem pc1115 : Nat.Prime 414539 :=
  lower_lucas _ 19 2 [2, 207269]
    (prCons pc0 (prCons pc1022 prNil)) (by decide +kernel)
private theorem pc1116 : Nat.Prime 423133 :=
  lower_lucas _ 19 2 [2, 3, 37, 953]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc158 prNil)))) (by decide +kernel)
private theorem pc1117 : Nat.Prime 423389 :=
  lower_lucas _ 19 3 [2, 7, 15121]
    (prCons pc0 (prCons pc3 (prCons pc659 prNil))) (by decide +kernel)
private theorem pc1118 : Nat.Prime 424829 :=
  lower_lucas _ 19 2 [2, 106207]
    (prCons pc0 (prCons pc929 prNil)) (by decide +kernel)
private theorem pc1119 : Nat.Prime 425989 :=
  lower_lucas _ 19 2 [2, 3, 11833]
    (prCons pc0 (prCons pc1 (prCons pc611 prNil))) (by decide +kernel)
private theorem pc1120 : Nat.Prime 435181 :=
  lower_lucas _ 19 7 [2, 3, 5, 7253]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc522 prNil)))) (by decide +kernel)
private theorem pc1121 : Nat.Prime 438961 :=
  lower_lucas _ 19 7 [2, 3, 5, 31, 59]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc16 prNil))))) (by decide +kernel)
private theorem pc1122 : Nat.Prime 439157 :=
  lower_lucas _ 19 2 [2, 109789]
    (prCons pc0 (prCons pc936 prNil)) (by decide +kernel)
private theorem pc1123 : Nat.Prime 443567 :=
  lower_lucas _ 19 5 [2, 131, 1693]
    (prCons pc0 (prCons pc31 (prCons pc243 prNil))) (by decide +kernel)
private theorem pc1124 : Nat.Prime 446951 :=
  lower_lucas _ 19 13 [2, 5, 7, 1277]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc196 prNil)))) (by decide +kernel)
private theorem pc1125 : Nat.Prime 454513 :=
  lower_lucas _ 19 5 [2, 3, 17, 557]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc101 prNil)))) (by decide +kernel)
private theorem pc1126 : Nat.Prime 456499 :=
  lower_lucas _ 19 2 [2, 3, 7, 3623]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc381 prNil)))) (by decide +kernel)
private theorem pc1127 : Nat.Prime 459691 :=
  lower_lucas _ 19 3 [2, 3, 5, 7, 11, 199]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc45 prNil)))))) (by decide +kernel)
private theorem pc1128 : Nat.Prime 471589 :=
  lower_lucas _ 19 2 [2, 3, 13, 3023]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc344 prNil)))) (by decide +kernel)
private theorem pc1129 : Nat.Prime 478801 :=
  lower_lucas _ 19 29 [2, 3, 5, 7, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc7 prNil))))) (by decide +kernel)
private theorem pc1130 : Nat.Prime 479881 :=
  lower_lucas _ 19 7 [2, 3, 5, 31, 43]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc13 prNil))))) (by decide +kernel)
private theorem pc1131 : Nat.Prime 483139 :=
  lower_lucas _ 19 2 [2, 3, 23, 389]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc76 prNil)))) (by decide +kernel)
private theorem pc1132 : Nat.Prime 490627 :=
  lower_lucas _ 19 2 [2, 3, 97, 281]
    (prCons pc0 (prCons pc1 (prCons pc24 (prCons pc59 prNil)))) (by decide +kernel)
private theorem pc1133 : Nat.Prime 492467 :=
  lower_lucas _ 19 2 [2, 13, 31, 47]
    (prCons pc0 (prCons pc5 (prCons pc10 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc1134 : Nat.Prime 492721 :=
  lower_lucas _ 19 13 [2, 3, 5, 2053]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc281 prNil)))) (by decide +kernel)
private theorem pc1135 : Nat.Prime 493919 :=
  lower_lucas _ 19 37 [2, 17, 73, 199]
    (prCons pc0 (prCons pc6 (prCons pc20 (prCons pc45 prNil)))) (by decide +kernel)
private theorem pc1136 : Nat.Prime 494023 :=
  lower_lucas _ 19 3 [2, 3, 137, 601]
    (prCons pc0 (prCons pc1 (prCons pc32 (prCons pc109 prNil)))) (by decide +kernel)
private theorem pc1137 : Nat.Prime 497813 :=
  lower_lucas _ 19 2 [2, 7, 23, 773]
    (prCons pc0 (prCons pc3 (prCons pc8 (prCons pc135 prNil)))) (by decide +kernel)
private theorem pc1138 : Nat.Prime 499033 :=
  lower_lucas _ 19 7 [2, 3, 29, 239]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc51 prNil)))) (by decide +kernel)
private theorem pc1139 : Nat.Prime 500173 :=
  lower_lucas _ 19 2 [2, 3, 41681]
    (prCons pc0 (prCons pc1 (prCons pc808 prNil))) (by decide +kernel)
private theorem pc1140 : Nat.Prime 527671 :=
  lower_lucas _ 20 6 [2, 3, 5, 11, 13, 41]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc5 (prCons pc12 prNil)))))) (by decide +kernel)
private theorem pc1141 : Nat.Prime 532099 :=
  lower_lucas _ 20 3 [2, 3, 7, 41, 103]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc12 (prCons pc26 prNil))))) (by decide +kernel)
private theorem pc1142 : Nat.Prime 550993 :=
  lower_lucas _ 20 5 [2, 3, 13, 883]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc149 prNil)))) (by decide +kernel)
private theorem pc1143 : Nat.Prime 562781 :=
  lower_lucas _ 20 2 [2, 5, 19, 1481]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc219 prNil)))) (by decide +kernel)
private theorem pc1144 : Nat.Prime 567107 :=
  lower_lucas _ 20 2 [2, 283553]
    (prCons pc0 (prCons pc1065 prNil)) (by decide +kernel)
private theorem pc1145 : Nat.Prime 577757 :=
  lower_lucas _ 20 2 [2, 144439]
    (prCons pc0 (prCons pc969 prNil)) (by decide +kernel)
private theorem pc1146 : Nat.Prime 584849 :=
  lower_lucas _ 20 3 [2, 11, 3323]
    (prCons pc0 (prCons pc4 (prCons pc362 prNil))) (by decide +kernel)
private theorem pc1147 : Nat.Prime 585919 :=
  lower_lucas _ 20 15 [2, 3, 43, 757]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc132 prNil)))) (by decide +kernel)
private theorem pc1148 : Nat.Prime 587297 :=
  lower_lucas _ 20 3 [2, 18353]
    (prCons pc0 (prCons pc695 prNil)) (by decide +kernel)
private theorem pc1149 : Nat.Prime 588397 :=
  lower_lucas _ 20 5 [2, 3, 49033]
    (prCons pc0 (prCons pc1 (prCons pc827 prNil))) (by decide +kernel)
private theorem pc1150 : Nat.Prime 590399 :=
  lower_lucas _ 20 17 [2, 295199]
    (prCons pc0 (prCons pc1072 prNil)) (by decide +kernel)
private theorem pc1151 : Nat.Prime 591067 :=
  lower_lucas _ 20 2 [2, 3, 7, 4691]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc431 prNil)))) (by decide +kernel)
private theorem pc1152 : Nat.Prime 596663 :=
  lower_lucas _ 20 5 [2, 11, 37, 733]
    (prCons pc0 (prCons pc4 (prCons pc11 (prCons pc128 prNil)))) (by decide +kernel)
private theorem pc1153 : Nat.Prime 598219 :=
  lower_lucas _ 20 2 [2, 3, 179, 557]
    (prCons pc0 (prCons pc1 (prCons pc40 (prCons pc101 prNil)))) (by decide +kernel)
private theorem pc1154 : Nat.Prime 628709 :=
  lower_lucas _ 20 2 [2, 157177]
    (prCons pc0 (prCons pc981 prNil)) (by decide +kernel)
private theorem pc1155 : Nat.Prime 644729 :=
  lower_lucas _ 20 3 [2, 7, 29, 397]
    (prCons pc0 (prCons pc3 (prCons pc9 (prCons pc77 prNil)))) (by decide +kernel)
private theorem pc1156 : Nat.Prime 649577 :=
  lower_lucas _ 20 3 [2, 81197]
    (prCons pc0 (prCons pc897 prNil)) (by decide +kernel)
private theorem pc1157 : Nat.Prime 657403 :=
  lower_lucas _ 20 2 [2, 3, 109567]
    (prCons pc0 (prCons pc1 (prCons pc934 prNil))) (by decide +kernel)
private theorem pc1158 : Nat.Prime 682679 :=
  lower_lucas _ 20 7 [2, 341339]
    (prCons pc0 (prCons pc1088 prNil)) (by decide +kernel)
private theorem pc1159 : Nat.Prime 691451 :=
  lower_lucas _ 20 10 [2, 5, 13829]
    (prCons pc0 (prCons pc2 (prCons pc642 prNil))) (by decide +kernel)
private theorem pc1160 : Nat.Prime 700277 :=
  lower_lucas _ 20 2 [2, 175069]
    (prCons pc0 (prCons pc997 prNil)) (by decide +kernel)
private theorem pc1161 : Nat.Prime 704867 :=
  lower_lucas _ 20 2 [2, 197, 1789]
    (prCons pc0 (prCons pc44 (prCons pc256 prNil))) (by decide +kernel)
private theorem pc1162 : Nat.Prime 706669 :=
  lower_lucas _ 20 2 [2, 3, 58889]
    (prCons pc0 (prCons pc1 (prCons pc857 prNil))) (by decide +kernel)
private theorem pc1163 : Nat.Prime 710053 :=
  lower_lucas _ 20 18 [2, 3, 7, 79, 107]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc21 (prCons pc27 prNil))))) (by decide +kernel)
private theorem pc1164 : Nat.Prime 728873 :=
  lower_lucas _ 20 3 [2, 31, 2939]
    (prCons pc0 (prCons pc10 (prCons pc339 prNil))) (by decide +kernel)
private theorem pc1165 : Nat.Prime 744043 :=
  lower_lucas _ 20 3 [2, 3, 13, 9539]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc571 prNil)))) (by decide +kernel)
private theorem pc1166 : Nat.Prime 745873 :=
  lower_lucas _ 20 5 [2, 3, 41, 379]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc74 prNil)))) (by decide +kernel)
private theorem pc1167 : Nat.Prime 759001 :=
  lower_lucas _ 20 14 [2, 3, 5, 11, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc8 prNil))))) (by decide +kernel)
private theorem pc1168 : Nat.Prime 761993 :=
  lower_lucas _ 20 3 [2, 7, 11, 1237]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc193 prNil)))) (by decide +kernel)
private theorem pc1169 : Nat.Prime 768263 :=
  lower_lucas _ 20 5 [2, 11, 47, 743]
    (prCons pc0 (prCons pc4 (prCons pc14 (prCons pc130 prNil)))) (by decide +kernel)
private theorem pc1170 : Nat.Prime 792223 :=
  lower_lucas _ 20 3 [2, 3, 29, 157]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc36 prNil)))) (by decide +kernel)
private theorem pc1171 : Nat.Prime 792703 :=
  lower_lucas _ 20 5 [2, 3, 47, 937]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc155 prNil)))) (by decide +kernel)
private theorem pc1172 : Nat.Prime 795931 :=
  lower_lucas _ 20 2 [2, 3, 5, 43, 617]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 (prCons pc112 prNil))))) (by decide +kernel)
private theorem pc1173 : Nat.Prime 814771 :=
  lower_lucas _ 20 2 [2, 3, 5, 11, 823]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc141 prNil))))) (by decide +kernel)
private theorem pc1174 : Nat.Prime 822167 :=
  lower_lucas _ 20 5 [2, 411083]
    (prCons pc0 (prCons pc1113 prNil)) (by decide +kernel)
private theorem pc1175 : Nat.Prime 830447 :=
  lower_lucas _ 20 5 [2, 277, 1499]
    (prCons pc0 (prCons pc58 (prCons pc223 prNil))) (by decide +kernel)
private theorem pc1176 : Nat.Prime 834809 :=
  lower_lucas _ 20 3 [2, 13, 23, 349]
    (prCons pc0 (prCons pc5 (prCons pc8 (prCons pc69 prNil)))) (by decide +kernel)
private theorem pc1177 : Nat.Prime 854999 :=
  lower_lucas _ 20 13 [2, 17, 25147]
    (prCons pc0 (prCons pc6 (prCons pc739 prNil))) (by decide +kernel)
private theorem pc1178 : Nat.Prime 866857 :=
  lower_lucas _ 20 5 [2, 3, 19, 1901]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc265 prNil)))) (by decide +kernel)
private theorem pc1179 : Nat.Prime 869299 :=
  lower_lucas _ 20 3 [2, 3, 144883]
    (prCons pc0 (prCons pc1 (prCons pc971 prNil))) (by decide +kernel)
private theorem pc1180 : Nat.Prime 879353 :=
  lower_lucas _ 20 3 [2, 109919]
    (prCons pc0 (prCons pc937 prNil)) (by decide +kernel)
private theorem pc1181 : Nat.Prime 880909 :=
  lower_lucas _ 20 2 [2, 3, 7, 10487]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc587 prNil)))) (by decide +kernel)
private theorem pc1182 : Nat.Prime 896927 :=
  lower_lucas _ 20 5 [2, 277, 1619]
    (prCons pc0 (prCons pc58 (prCons pc237 prNil))) (by decide +kernel)
private theorem pc1183 : Nat.Prime 909091 :=
  lower_lucas _ 20 7 [2, 3, 5, 7, 13, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc11 prNil)))))) (by decide +kernel)
private theorem pc1184 : Nat.Prime 919319 :=
  lower_lucas _ 20 7 [2, 673, 683]
    (prCons pc0 (prCons pc120 (prCons pc122 prNil))) (by decide +kernel)
private theorem pc1185 : Nat.Prime 932471 :=
  lower_lucas _ 20 7 [2, 5, 7, 11, 173]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc39 prNil))))) (by decide +kernel)
private theorem pc1186 : Nat.Prime 937127 :=
  lower_lucas _ 20 5 [2, 233, 2011]
    (prCons pc0 (prCons pc50 (prCons pc277 prNil))) (by decide +kernel)
private theorem pc1187 : Nat.Prime 939157 :=
  lower_lucas _ 20 5 [2, 3, 61, 1283]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc198 prNil)))) (by decide +kernel)
private theorem pc1188 : Nat.Prime 941323 :=
  lower_lucas _ 20 2 [2, 3, 156887]
    (prCons pc0 (prCons pc1 (prCons pc980 prNil))) (by decide +kernel)
private theorem pc1189 : Nat.Prime 946391 :=
  lower_lucas _ 20 19 [2, 5, 17, 19, 293]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc7 (prCons pc61 prNil))))) (by decide +kernel)
private theorem pc1190 : Nat.Prime 984367 :=
  lower_lucas _ 20 5 [2, 3, 18229]
    (prCons pc0 (prCons pc1 (prCons pc693 prNil))) (by decide +kernel)
private theorem pc1191 : Nat.Prime 987353 :=
  lower_lucas _ 20 3 [2, 123419]
    (prCons pc0 (prCons pc949 prNil)) (by decide +kernel)
private theorem pc1192 : Nat.Prime 997097 :=
  lower_lucas _ 20 3 [2, 23, 5419]
    (prCons pc0 (prCons pc8 (prCons pc454 prNil))) (by decide +kernel)
private theorem pc1193 : Nat.Prime 1017781 :=
  lower_lucas _ 20 18 [2, 3, 5, 16963]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc684 prNil)))) (by decide +kernel)
private theorem pc1194 : Nat.Prime 1055489 :=
  lower_lucas _ 21 3 [2, 7, 19, 31]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc1195 : Nat.Prime 1075619 :=
  lower_lucas _ 21 2 [2, 23, 67, 349]
    (prCons pc0 (prCons pc8 (prCons pc18 (prCons pc69 prNil)))) (by decide +kernel)
private theorem pc1196 : Nat.Prime 1082381 :=
  lower_lucas _ 21 2 [2, 5, 13, 23, 181]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc8 (prCons pc41 prNil))))) (by decide +kernel)
private theorem pc1197 : Nat.Prime 1102249 :=
  lower_lucas _ 21 17 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc1198 : Nat.Prime 1121297 :=
  lower_lucas _ 21 3 [2, 11, 23, 277]
    (prCons pc0 (prCons pc4 (prCons pc8 (prCons pc58 prNil)))) (by decide +kernel)
private theorem pc1199 : Nat.Prime 1121443 :=
  lower_lucas _ 21 2 [2, 3, 7, 26701]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc750 prNil)))) (by decide +kernel)
private theorem pc1200 : Nat.Prime 1128731 :=
  lower_lucas _ 21 2 [2, 5, 41, 2753]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc328 prNil)))) (by decide +kernel)
private theorem pc1201 : Nat.Prime 1145077 :=
  lower_lucas _ 21 5 [2, 3, 37, 2579]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc312 prNil)))) (by decide +kernel)
private theorem pc1202 : Nat.Prime 1163011 :=
  lower_lucas _ 21 2 [2, 3, 5, 38767]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc799 prNil)))) (by decide +kernel)
private theorem pc1203 : Nat.Prime 1169249 :=
  lower_lucas _ 21 3 [2, 61, 599]
    (prCons pc0 (prCons pc17 (prCons pc108 prNil))) (by decide +kernel)
private theorem pc1204 : Nat.Prime 1180799 :=
  lower_lucas _ 21 7 [2, 590399]
    (prCons pc0 (prCons pc1150 prNil)) (by decide +kernel)
private theorem pc1205 : Nat.Prime 1187387 :=
  lower_lucas _ 21 2 [2, 19, 31247]
    (prCons pc0 (prCons pc7 (prCons pc772 prNil))) (by decide +kernel)
private theorem pc1206 : Nat.Prime 1194329 :=
  lower_lucas _ 21 3 [2, 337, 443]
    (prCons pc0 (prCons pc67 (prCons pc85 prNil))) (by decide +kernel)
private theorem pc1207 : Nat.Prime 1198651 :=
  lower_lucas _ 21 3 [2, 3, 5, 61, 131]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc17 (prCons pc31 prNil))))) (by decide +kernel)
private theorem pc1208 : Nat.Prime 1200889 :=
  lower_lucas _ 21 22 [2, 3, 13, 1283]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc198 prNil)))) (by decide +kernel)
private theorem pc1209 : Nat.Prime 1245113 :=
  lower_lucas _ 21 3 [2, 11, 14149]
    (prCons pc0 (prCons pc4 (prCons pc648 prNil))) (by decide +kernel)
private theorem pc1210 : Nat.Prime 1248593 :=
  lower_lucas _ 21 3 [2, 73, 1069]
    (prCons pc0 (prCons pc20 (prCons pc174 prNil))) (by decide +kernel)
private theorem pc1211 : Nat.Prime 1256777 :=
  lower_lucas _ 21 3 [2, 17, 9241]
    (prCons pc0 (prCons pc6 (prCons pc568 prNil))) (by decide +kernel)
private theorem pc1212 : Nat.Prime 1267831 :=
  lower_lucas _ 21 3 [2, 3, 5, 14087]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc647 prNil)))) (by decide +kernel)
private theorem pc1213 : Nat.Prime 1285469 :=
  lower_lucas _ 21 2 [2, 321367]
    (prCons pc0 (prCons pc1082 prNil)) (by decide +kernel)
private theorem pc1214 : Nat.Prime 1289129 :=
  lower_lucas _ 21 3 [2, 161141]
    (prCons pc0 (prCons pc987 prNil)) (by decide +kernel)
private theorem pc1215 : Nat.Prime 1422221 :=
  lower_lucas _ 21 3 [2, 5, 17, 47, 89]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc14 (prCons pc23 prNil))))) (by decide +kernel)
private theorem pc1216 : Nat.Prime 1453609 :=
  lower_lucas _ 21 7 [2, 3, 13, 1553]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc228 prNil)))) (by decide +kernel)
private theorem pc1217 : Nat.Prime 1475743 :=
  lower_lucas _ 21 3 [2, 3, 67, 3671]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc383 prNil)))) (by decide +kernel)
private theorem pc1218 : Nat.Prime 1491247 :=
  lower_lucas _ 21 3 [2, 3, 82847]
    (prCons pc0 (prCons pc1 (prCons pc901 prNil))) (by decide +kernel)
private theorem pc1219 : Nat.Prime 1510057 :=
  lower_lucas _ 21 5 [2, 3, 6991]
    (prCons pc0 (prCons pc1 (prCons pc512 prNil))) (by decide +kernel)
private theorem pc1220 : Nat.Prime 1512029 :=
  lower_lucas _ 21 2 [2, 7, 54001]
    (prCons pc0 (prCons pc3 (prCons pc844 prNil))) (by decide +kernel)
private theorem pc1221 : Nat.Prime 1524143 :=
  lower_lucas _ 21 5 [2, 19, 2111]
    (prCons pc0 (prCons pc7 (prCons pc286 prNil))) (by decide +kernel)
private theorem pc1222 : Nat.Prime 1530077 :=
  lower_lucas _ 21 2 [2, 382519]
    (prCons pc0 (prCons pc1107 prNil)) (by decide +kernel)
private theorem pc1223 : Nat.Prime 1536527 :=
  lower_lucas _ 21 5 [2, 768263]
    (prCons pc0 (prCons pc1169 prNil)) (by decide +kernel)
private theorem pc1224 : Nat.Prime 1543067 :=
  lower_lucas _ 21 2 [2, 7, 19, 5801]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc467 prNil)))) (by decide +kernel)
private theorem pc1225 : Nat.Prime 1545809 :=
  lower_lucas _ 21 3 [2, 11, 8783]
    (prCons pc0 (prCons pc4 (prCons pc555 prNil))) (by decide +kernel)
private theorem pc1226 : Nat.Prime 1582967 :=
  lower_lucas _ 21 5 [2, 7, 11, 19, 541]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc7 (prCons pc99 prNil))))) (by decide +kernel)
private theorem pc1227 : Nat.Prime 1630093 :=
  lower_lucas _ 21 2 [2, 3, 135841]
    (prCons pc0 (prCons pc1 (prCons pc962 prNil))) (by decide +kernel)
private theorem pc1228 : Nat.Prime 1653439 :=
  lower_lucas _ 21 3 [2, 3, 275573]
    (prCons pc0 (prCons pc1 (prCons pc1059 prNil))) (by decide +kernel)
private theorem pc1229 : Nat.Prime 1658617 :=
  lower_lucas _ 21 10 [2, 3, 69109]
    (prCons pc0 (prCons pc1 (prCons pc878 prNil))) (by decide +kernel)
private theorem pc1230 : Nat.Prime 1664701 :=
  lower_lucas _ 21 2 [2, 3, 5, 31, 179]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc40 prNil))))) (by decide +kernel)
private theorem pc1231 : Nat.Prime 1704809 :=
  lower_lucas _ 21 3 [2, 7, 4349]
    (prCons pc0 (prCons pc3 (prCons pc409 prNil))) (by decide +kernel)
private theorem pc1232 : Nat.Prime 1739603 :=
  lower_lucas _ 21 2 [2, 19, 45779]
    (prCons pc0 (prCons pc7 (prCons pc818 prNil))) (by decide +kernel)
private theorem pc1233 : Nat.Prime 1766461 :=
  lower_lucas _ 21 6 [2, 3, 5, 59, 499]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc16 (prCons pc94 prNil))))) (by decide +kernel)
private theorem pc1234 : Nat.Prime 1779601 :=
  lower_lucas _ 21 11 [2, 3, 5, 1483]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc220 prNil)))) (by decide +kernel)
private theorem pc1235 : Nat.Prime 1784557 :=
  lower_lucas _ 21 2 [2, 3, 19, 2609]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc314 prNil)))) (by decide +kernel)
private theorem pc1236 : Nat.Prime 1910567 :=
  lower_lucas _ 21 5 [2, 7, 239, 571]
    (prCons pc0 (prCons pc3 (prCons pc51 (prCons pc104 prNil)))) (by decide +kernel)
private theorem pc1237 : Nat.Prime 1939961 :=
  lower_lucas _ 21 3 [2, 5, 11, 4409]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc413 prNil)))) (by decide +kernel)
private theorem pc1238 : Nat.Prime 1964561 :=
  lower_lucas _ 21 6 [2, 5, 13, 1889]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc264 prNil)))) (by decide +kernel)
private theorem pc1239 : Nat.Prime 1965751 :=
  lower_lucas _ 21 6 [2, 3, 5, 2621]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc315 prNil)))) (by decide +kernel)
private theorem pc1240 : Nat.Prime 1977757 :=
  lower_lucas _ 21 2 [2, 3, 11, 14983]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc657 prNil)))) (by decide +kernel)
private theorem pc1241 : Nat.Prime 1986553 :=
  lower_lucas _ 21 5 [2, 3, 17, 541]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc99 prNil)))) (by decide +kernel)
private theorem pc1242 : Nat.Prime 2042401 :=
  lower_lucas _ 21 19 [2, 3, 5, 23, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc11 prNil))))) (by decide +kernel)
private theorem pc1243 : Nat.Prime 2058607 :=
  lower_lucas _ 21 3 [2, 3, 11, 37, 281]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc11 (prCons pc59 prNil))))) (by decide +kernel)
private theorem pc1244 : Nat.Prime 2063921 :=
  lower_lucas _ 21 6 [2, 5, 25799]
    (prCons pc0 (prCons pc2 (prCons pc742 prNil))) (by decide +kernel)
private theorem pc1245 : Nat.Prime 2130683 :=
  lower_lucas _ 22 2 [2, 37, 28793]
    (prCons pc0 (prCons pc11 (prCons pc762 prNil))) (by decide +kernel)
private theorem pc1246 : Nat.Prime 2135729 :=
  lower_lucas _ 22 3 [2, 7, 19069]
    (prCons pc0 (prCons pc3 (prCons pc704 prNil))) (by decide +kernel)
private theorem pc1247 : Nat.Prime 2181031 :=
  lower_lucas _ 22 3 [2, 3, 5, 72701]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc884 prNil)))) (by decide +kernel)
private theorem pc1248 : Nat.Prime 2181217 :=
  lower_lucas _ 22 7 [2, 3, 22721]
    (prCons pc0 (prCons pc1 (prCons pc725 prNil))) (by decide +kernel)
private theorem pc1249 : Nat.Prime 2211919 :=
  lower_lucas _ 22 3 [2, 3, 368653]
    (prCons pc0 (prCons pc1 (prCons pc1100 prNil))) (by decide +kernel)
private theorem pc1250 : Nat.Prime 2258791 :=
  lower_lucas _ 22 3 [2, 3, 5, 17, 43, 103]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc13 (prCons pc26 prNil)))))) (by decide +kernel)
private theorem pc1251 : Nat.Prime 2306159 :=
  lower_lucas _ 22 7 [2, 433, 2663]
    (prCons pc0 (prCons pc83 (prCons pc317 prNil))) (by decide +kernel)
private theorem pc1252 : Nat.Prime 2354701 :=
  lower_lucas _ 22 2 [2, 3, 5, 47, 167]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc14 (prCons pc38 prNil))))) (by decide +kernel)
private theorem pc1253 : Nat.Prime 2362691 :=
  lower_lucas _ 22 2 [2, 5, 11, 47, 457]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc14 (prCons pc87 prNil))))) (by decide +kernel)
private theorem pc1254 : Nat.Prime 2370737 :=
  lower_lucas _ 22 3 [2, 148171]
    (prCons pc0 (prCons pc974 prNil)) (by decide +kernel)
private theorem pc1255 : Nat.Prime 2409689 :=
  lower_lucas _ 22 3 [2, 301211]
    (prCons pc0 (prCons pc1073 prNil)) (by decide +kernel)
private theorem pc1256 : Nat.Prime 2466449 :=
  lower_lucas _ 22 3 [2, 154153]
    (prCons pc0 (prCons pc978 prNil)) (by decide +kernel)
private theorem pc1257 : Nat.Prime 2490227 :=
  lower_lucas _ 22 2 [2, 1245113]
    (prCons pc0 (prCons pc1209 prNil)) (by decide +kernel)
private theorem pc1258 : Nat.Prime 2493167 :=
  lower_lucas _ 22 5 [2, 13, 95891]
    (prCons pc0 (prCons pc5 (prCons pc916 prNil))) (by decide +kernel)
private theorem pc1259 : Nat.Prime 2549597 :=
  lower_lucas _ 22 2 [2, 7, 23, 37, 107]
    (prCons pc0 (prCons pc3 (prCons pc8 (prCons pc11 (prCons pc27 prNil))))) (by decide +kernel)
private theorem pc1260 : Nat.Prime 2553457 :=
  lower_lucas _ 22 5 [2, 3, 53197]
    (prCons pc0 (prCons pc1 (prCons pc842 prNil))) (by decide +kernel)
private theorem pc1261 : Nat.Prime 2557999 :=
  lower_lucas _ 22 11 [2, 3, 142111]
    (prCons pc0 (prCons pc1 (prCons pc966 prNil))) (by decide +kernel)
private theorem pc1262 : Nat.Prime 2596933 :=
  lower_lucas _ 22 2 [2, 3, 13, 31, 179]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc10 (prCons pc40 prNil))))) (by decide +kernel)
private theorem pc1263 : Nat.Prime 2638973 :=
  lower_lucas _ 22 2 [2, 7, 307]
    (prCons pc0 (prCons pc3 (prCons pc62 prNil))) (by decide +kernel)
private theorem pc1264 : Nat.Prime 2651717 :=
  lower_lucas _ 22 2 [2, 19, 23, 37, 41]
    (prCons pc0 (prCons pc7 (prCons pc8 (prCons pc11 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc1265 : Nat.Prime 2700419 :=
  lower_lucas _ 22 6 [2, 7, 192887]
    (prCons pc0 (prCons pc3 (prCons pc1011 prNil))) (by decide +kernel)
private theorem pc1266 : Nat.Prime 2702803 :=
  lower_lucas _ 22 2 [2, 3, 41, 10987]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc598 prNil)))) (by decide +kernel)
private theorem pc1267 : Nat.Prime 2749283 :=
  lower_lucas _ 22 2 [2, 23, 59, 1013]
    (prCons pc0 (prCons pc8 (prCons pc16 (prCons pc164 prNil)))) (by decide +kernel)
private theorem pc1268 : Nat.Prime 2771729 :=
  lower_lucas _ 22 3 [2, 107, 1619]
    (prCons pc0 (prCons pc27 (prCons pc237 prNil))) (by decide +kernel)
private theorem pc1269 : Nat.Prime 2795927 :=
  lower_lucas _ 22 5 [2, 7, 19, 23, 457]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc8 (prCons pc87 prNil))))) (by decide +kernel)
private theorem pc1270 : Nat.Prime 2819711 :=
  lower_lucas _ 22 11 [2, 5, 281971]
    (prCons pc0 (prCons pc2 (prCons pc1063 prNil))) (by decide +kernel)
private theorem pc1271 : Nat.Prime 2827507 :=
  lower_lucas _ 22 2 [2, 3, 11, 42841]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc810 prNil)))) (by decide +kernel)
private theorem pc1272 : Nat.Prime 2843567 :=
  lower_lucas _ 22 5 [2, 11, 29, 4457]
    (prCons pc0 (prCons pc4 (prCons pc9 (prCons pc417 prNil)))) (by decide +kernel)
private theorem pc1273 : Nat.Prime 2857259 :=
  lower_lucas _ 22 2 [2, 17, 19, 4423]
    (prCons pc0 (prCons pc6 (prCons pc7 (prCons pc415 prNil)))) (by decide +kernel)
private theorem pc1274 : Nat.Prime 2862589 :=
  lower_lucas _ 22 2 [2, 3, 149, 1601]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc235 prNil)))) (by decide +kernel)
private theorem pc1275 : Nat.Prime 2925721 :=
  lower_lucas _ 22 11 [2, 3, 5, 7, 43]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc13 prNil))))) (by decide +kernel)
private theorem pc1276 : Nat.Prime 2934983 :=
  lower_lucas _ 22 5 [2, 17, 86323]
    (prCons pc0 (prCons pc6 (prCons pc906 prNil))) (by decide +kernel)
private theorem pc1277 : Nat.Prime 2983493 :=
  lower_lucas _ 22 2 [2, 745873]
    (prCons pc0 (prCons pc1166 prNil)) (by decide +kernel)
private theorem pc1278 : Nat.Prime 2996603 :=
  lower_lucas _ 22 2 [2, 7, 214043]
    (prCons pc0 (prCons pc3 (prCons pc1027 prNil))) (by decide +kernel)
private theorem pc1279 : Nat.Prime 3062509 :=
  lower_lucas _ 22 2 [2, 3, 255209]
    (prCons pc0 (prCons pc1 (prCons pc1050 prNil))) (by decide +kernel)
private theorem pc1280 : Nat.Prime 3129803 :=
  lower_lucas _ 22 2 [2, 13, 17, 73, 97]
    (prCons pc0 (prCons pc5 (prCons pc6 (prCons pc20 (prCons pc24 prNil))))) (by decide +kernel)
private theorem pc1281 : Nat.Prime 3153571 :=
  lower_lucas _ 22 2 [2, 3, 5, 7, 15017]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc658 prNil))))) (by decide +kernel)
private theorem pc1282 : Nat.Prime 3232511 :=
  lower_lucas _ 22 14 [2, 5, 323251]
    (prCons pc0 (prCons pc2 (prCons pc1084 prNil))) (by decide +kernel)
private theorem pc1283 : Nat.Prime 3397091 :=
  lower_lucas _ 22 2 [2, 5, 61, 5569]
    (prCons pc0 (prCons pc2 (prCons pc17 (prCons pc458 prNil)))) (by decide +kernel)
private theorem pc1284 : Nat.Prime 3448693 :=
  lower_lucas _ 22 2 [2, 3, 13, 7369]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc524 prNil)))) (by decide +kernel)
private theorem pc1285 : Nat.Prime 3508651 :=
  lower_lucas _ 22 11 [2, 3, 5, 23, 113]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc29 prNil))))) (by decide +kernel)
private theorem pc1286 : Nat.Prime 3575609 :=
  lower_lucas _ 22 3 [2, 446951]
    (prCons pc0 (prCons pc1124 prNil)) (by decide +kernel)
private theorem pc1287 : Nat.Prime 3586859 :=
  lower_lucas _ 22 2 [2, 11, 19, 8581]
    (prCons pc0 (prCons pc4 (prCons pc7 (prCons pc550 prNil)))) (by decide +kernel)
private theorem pc1288 : Nat.Prime 3605813 :=
  lower_lucas _ 22 2 [2, 7, 18397]
    (prCons pc0 (prCons pc3 (prCons pc696 prNil))) (by decide +kernel)
private theorem pc1289 : Nat.Prime 3615587 :=
  lower_lucas _ 22 2 [2, 13, 19, 563]
    (prCons pc0 (prCons pc5 (prCons pc7 (prCons pc102 prNil)))) (by decide +kernel)
private theorem pc1290 : Nat.Prime 3696097 :=
  lower_lucas _ 22 5 [2, 3, 38501]
    (prCons pc0 (prCons pc1 (prCons pc796 prNil))) (by decide +kernel)
private theorem pc1291 : Nat.Prime 3756629 :=
  lower_lucas _ 22 2 [2, 939157]
    (prCons pc0 (prCons pc1187 prNil)) (by decide +kernel)
private theorem pc1292 : Nat.Prime 3799597 :=
  lower_lucas _ 22 5 [2, 3, 316633]
    (prCons pc0 (prCons pc1 (prCons pc1081 prNil))) (by decide +kernel)
private theorem pc1293 : Nat.Prime 3837569 :=
  lower_lucas _ 22 3 [2, 7, 4283]
    (prCons pc0 (prCons pc3 (prCons pc408 prNil))) (by decide +kernel)
private theorem pc1294 : Nat.Prime 3838621 :=
  lower_lucas _ 22 13 [2, 3, 5, 63977]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc867 prNil)))) (by decide +kernel)
private theorem pc1295 : Nat.Prime 3959981 :=
  lower_lucas _ 22 3 [2, 5, 17, 19, 613]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc7 (prCons pc111 prNil))))) (by decide +kernel)
private theorem pc1296 : Nat.Prime 3966433 :=
  lower_lucas _ 22 5 [2, 3, 79, 523]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc98 prNil)))) (by decide +kernel)
private theorem pc1297 : Nat.Prime 3975031 :=
  lower_lucas _ 22 3 [2, 3, 5, 29, 1523]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc225 prNil))))) (by decide +kernel)
private theorem pc1298 : Nat.Prime 3999379 :=
  lower_lucas _ 22 2 [2, 3, 23, 73, 397]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc20 (prCons pc77 prNil))))) (by decide +kernel)
private theorem pc1299 : Nat.Prime 4002577 :=
  lower_lucas _ 22 5 [2, 3, 61, 1367]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc205 prNil)))) (by decide +kernel)
private theorem pc1300 : Nat.Prime 4122169 :=
  lower_lucas _ 22 11 [2, 3, 171757]
    (prCons pc0 (prCons pc1 (prCons pc995 prNil))) (by decide +kernel)
private theorem pc1301 : Nat.Prime 4127843 :=
  lower_lucas _ 22 2 [2, 2063921]
    (prCons pc0 (prCons pc1244 prNil)) (by decide +kernel)
private theorem pc1302 : Nat.Prime 4129507 :=
  lower_lucas _ 22 2 [2, 3, 383, 599]
    (prCons pc0 (prCons pc1 (prCons pc75 (prCons pc108 prNil)))) (by decide +kernel)
private theorem pc1303 : Nat.Prime 4145803 :=
  lower_lucas _ 22 2 [2, 3, 43, 16069]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc670 prNil)))) (by decide +kernel)
private theorem pc1304 : Nat.Prime 4168063 :=
  lower_lucas _ 22 3 [2, 3, 231559]
    (prCons pc0 (prCons pc1 (prCons pc1041 prNil))) (by decide +kernel)
private theorem pc1305 : Nat.Prime 4172929 :=
  lower_lucas _ 22 13 [2, 3, 10867]
    (prCons pc0 (prCons pc1 (prCons pc594 prNil))) (by decide +kernel)
private theorem pc1306 : Nat.Prime 4175291 :=
  lower_lucas _ 22 2 [2, 5, 7, 8521]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc549 prNil)))) (by decide +kernel)
private theorem pc1307 : Nat.Prime 4352063 :=
  lower_lucas _ 23 5 [2, 11, 13, 15217]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc662 prNil)))) (by decide +kernel)
private theorem pc1308 : Nat.Prime 4362403 :=
  lower_lucas _ 23 2 [2, 3, 11, 157, 421]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc36 (prCons pc81 prNil))))) (by decide +kernel)
private theorem pc1309 : Nat.Prime 4402429 :=
  lower_lucas _ 23 2 [2, 3, 366869]
    (prCons pc0 (prCons pc1 (prCons pc1097 prNil))) (by decide +kernel)
private theorem pc1310 : Nat.Prime 4460971 :=
  lower_lucas _ 23 2 [2, 3, 5, 17, 8747]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc553 prNil))))) (by decide +kernel)
private theorem pc1311 : Nat.Prime 4554007 :=
  lower_lucas _ 23 3 [2, 3, 759001]
    (prCons pc0 (prCons pc1 (prCons pc1167 prNil))) (by decide +kernel)
private theorem pc1312 : Nat.Prime 4637041 :=
  lower_lucas _ 23 13 [2, 3, 5, 139]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc1313 : Nat.Prime 4730009 :=
  lower_lucas _ 23 3 [2, 463, 1277]
    (prCons pc0 (prCons pc89 (prCons pc196 prNil))) (by decide +kernel)
private theorem pc1314 : Nat.Prime 4819379 :=
  lower_lucas _ 23 2 [2, 2409689]
    (prCons pc0 (prCons pc1255 prNil)) (by decide +kernel)
private theorem pc1315 : Nat.Prime 4831391 :=
  lower_lucas _ 23 11 [2, 5, 483139]
    (prCons pc0 (prCons pc2 (prCons pc1131 prNil))) (by decide +kernel)
private theorem pc1316 : Nat.Prime 4973347 :=
  lower_lucas _ 23 3 [2, 3, 7, 59, 223]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc16 (prCons pc47 prNil))))) (by decide +kernel)
private theorem pc1317 : Nat.Prime 5030087 :=
  lower_lucas _ 23 5 [2, 1051, 2393]
    (prCons pc0 (prCons pc171 (prCons pc304 prNil))) (by decide +kernel)
private theorem pc1318 : Nat.Prime 5077421 :=
  lower_lucas _ 23 2 [2, 5, 253871]
    (prCons pc0 (prCons pc2 (prCons pc1049 prNil))) (by decide +kernel)
private theorem pc1319 : Nat.Prime 5112293 :=
  lower_lucas _ 23 2 [2, 19, 137, 491]
    (prCons pc0 (prCons pc7 (prCons pc32 (prCons pc93 prNil)))) (by decide +kernel)
private theorem pc1320 : Nat.Prime 5132221 :=
  lower_lucas _ 23 6 [2, 3, 5, 23, 3719]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc386 prNil))))) (by decide +kernel)
private theorem pc1321 : Nat.Prime 5343727 :=
  lower_lucas _ 23 3 [2, 3, 401, 2221]
    (prCons pc0 (prCons pc1 (prCons pc78 (prCons pc291 prNil)))) (by decide +kernel)
private theorem pc1322 : Nat.Prime 5400839 :=
  lower_lucas _ 23 11 [2, 2700419]
    (prCons pc0 (prCons pc1265 prNil)) (by decide +kernel)
private theorem pc1323 : Nat.Prime 5428463 :=
  lower_lucas _ 23 5 [2, 13, 208787]
    (prCons pc0 (prCons pc5 (prCons pc1023 prNil))) (by decide +kernel)
private theorem pc1324 : Nat.Prime 5489041 :=
  lower_lucas _ 23 11 [2, 3, 5, 22871]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc726 prNil)))) (by decide +kernel)
private theorem pc1325 : Nat.Prime 5554763 :=
  lower_lucas _ 23 2 [2, 41, 67741]
    (prCons pc0 (prCons pc12 (prCons pc874 prNil))) (by decide +kernel)
private theorem pc1326 : Nat.Prime 5753509 :=
  lower_lucas _ 23 2 [2, 3, 113, 4243]
    (prCons pc0 (prCons pc1 (prCons pc29 (prCons pc406 prNil)))) (by decide +kernel)
private theorem pc1327 : Nat.Prime 5783321 :=
  lower_lucas _ 23 3 [2, 5, 144583]
    (prCons pc0 (prCons pc2 (prCons pc970 prNil))) (by decide +kernel)
private theorem pc1328 : Nat.Prime 5873437 :=
  lower_lucas _ 23 2 [2, 3, 163151]
    (prCons pc0 (prCons pc1 (prCons pc988 prNil))) (by decide +kernel)
private theorem pc1329 : Nat.Prime 6111613 :=
  lower_lucas _ 23 2 [2, 3, 13, 1451]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc215 prNil)))) (by decide +kernel)
private theorem pc1330 : Nat.Prime 6139121 :=
  lower_lucas _ 23 3 [2, 5, 13, 5903]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc473 prNil)))) (by decide +kernel)
private theorem pc1331 : Nat.Prime 6190343 :=
  lower_lucas _ 23 5 [2, 283, 10937]
    (prCons pc0 (prCons pc60 (prCons pc596 prNil))) (by decide +kernel)
private theorem pc1332 : Nat.Prime 6301837 :=
  lower_lucas _ 23 5 [2, 3, 193, 907]
    (prCons pc0 (prCons pc1 (prCons pc43 (prCons pc151 prNil)))) (by decide +kernel)
private theorem pc1333 : Nat.Prime 6385739 :=
  lower_lucas _ 23 2 [2, 821, 3889]
    (prCons pc0 (prCons pc140 (prCons pc391 prNil))) (by decide +kernel)
private theorem pc1334 : Nat.Prime 6537397 :=
  lower_lucas _ 23 5 [2, 3, 71, 7673]
    (prCons pc0 (prCons pc1 (prCons pc19 (prCons pc532 prNil)))) (by decide +kernel)
private theorem pc1335 : Nat.Prime 6555407 :=
  lower_lucas _ 23 5 [2, 11, 13, 22921]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc727 prNil)))) (by decide +kernel)
private theorem pc1336 : Nat.Prime 6685907 :=
  lower_lucas _ 23 2 [2, 193, 17321]
    (prCons pc0 (prCons pc43 (prCons pc686 prNil))) (by decide +kernel)
private theorem pc1337 : Nat.Prime 6704267 :=
  lower_lucas _ 23 2 [2, 61, 179, 307]
    (prCons pc0 (prCons pc17 (prCons pc40 (prCons pc62 prNil)))) (by decide +kernel)
private theorem pc1338 : Nat.Prime 7036187 :=
  lower_lucas _ 23 2 [2, 97, 36269]
    (prCons pc0 (prCons pc24 (prCons pc786 prNil))) (by decide +kernel)
private theorem pc1339 : Nat.Prime 7430651 :=
  lower_lucas _ 23 2 [2, 5, 353, 421]
    (prCons pc0 (prCons pc2 (prCons pc70 (prCons pc81 prNil)))) (by decide +kernel)
private theorem pc1340 : Nat.Prime 7430677 :=
  lower_lucas _ 23 2 [2, 3, 11, 41, 1373]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc12 (prCons pc206 prNil))))) (by decide +kernel)
private theorem pc1341 : Nat.Prime 7569697 :=
  lower_lucas _ 23 5 [2, 3, 29, 2719]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc325 prNil)))) (by decide +kernel)
private theorem pc1342 : Nat.Prime 7736749 :=
  lower_lucas _ 23 2 [2, 3, 644729]
    (prCons pc0 (prCons pc1 (prCons pc1155 prNil))) (by decide +kernel)
private theorem pc1343 : Nat.Prime 7843229 :=
  lower_lucas _ 23 2 [2, 71, 27617]
    (prCons pc0 (prCons pc19 (prCons pc755 prNil))) (by decide +kernel)
private theorem pc1344 : Nat.Prime 8132617 :=
  lower_lucas _ 23 5 [2, 3, 23, 1637]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc240 prNil)))) (by decide +kernel)
private theorem pc1345 : Nat.Prime 8239151 :=
  lower_lucas _ 23 13 [2, 5, 367, 449]
    (prCons pc0 (prCons pc2 (prCons pc72 (prCons pc86 prNil)))) (by decide +kernel)
private theorem pc1346 : Nat.Prime 8530451 :=
  lower_lucas _ 24 2 [2, 5, 170609]
    (prCons pc0 (prCons pc2 (prCons pc991 prNil))) (by decide +kernel)
private theorem pc1347 : Nat.Prime 8852611 :=
  lower_lucas _ 24 2 [2, 3, 5, 13, 22699]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc724 prNil))))) (by decide +kernel)
private theorem pc1348 : Nat.Prime 8889889 :=
  lower_lucas _ 24 23 [2, 3, 7, 13229]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc637 prNil)))) (by decide +kernel)
private theorem pc1349 : Nat.Prime 8905681 :=
  lower_lucas _ 24 17 [2, 3, 5, 7, 19, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc7 (prCons pc10 prNil)))))) (by decide +kernel)
private theorem pc1350 : Nat.Prime 9229751 :=
  lower_lucas _ 24 11 [2, 5, 36919]
    (prCons pc0 (prCons pc2 (prCons pc789 prNil))) (by decide +kernel)
private theorem pc1351 : Nat.Prime 9442091 :=
  lower_lucas _ 24 2 [2, 5, 7, 134887]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc960 prNil)))) (by decide +kernel)
private theorem pc1352 : Nat.Prime 9452537 :=
  lower_lucas _ 24 3 [2, 911, 1297]
    (prCons pc0 (prCons pc152 (prCons pc200 prNil))) (by decide +kernel)
private theorem pc1353 : Nat.Prime 9779779 :=
  lower_lucas _ 24 3 [2, 3, 20123]
    (prCons pc0 (prCons pc1 (prCons pc709 prNil))) (by decide +kernel)
private theorem pc1354 : Nat.Prime 9934129 :=
  lower_lucas _ 24 11 [2, 3, 149, 463]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc89 prNil)))) (by decide +kernel)
private theorem pc1355 : Nat.Prime 10191647 :=
  lower_lucas _ 24 5 [2, 1759, 2897]
    (prCons pc0 (prCons pc253 (prCons pc337 prNil))) (by decide +kernel)
private theorem pc1356 : Nat.Prime 10551613 :=
  lower_lucas _ 24 2 [2, 3, 19, 46279]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc819 prNil)))) (by decide +kernel)
private theorem pc1357 : Nat.Prime 10838689 :=
  lower_lucas _ 24 29 [2, 3, 7, 127]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc1358 : Nat.Prime 10858901 :=
  lower_lucas _ 24 2 [2, 5, 13, 8353]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc544 prNil)))) (by decide +kernel)
private theorem pc1359 : Nat.Prime 10945663 :=
  lower_lucas _ 24 5 [2, 3, 7, 13, 20047]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc708 prNil))))) (by decide +kernel)
private theorem pc1360 : Nat.Prime 11564719 :=
  lower_lucas _ 24 3 [2, 3, 11, 137, 1279]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc32 (prCons pc197 prNil))))) (by decide +kernel)
private theorem pc1361 : Nat.Prime 11812459 :=
  lower_lucas _ 24 10 [2, 3, 7, 281249]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1061 prNil)))) (by decide +kernel)
private theorem pc1362 : Nat.Prime 12463211 :=
  lower_lucas _ 24 6 [2, 5, 17, 167, 439]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc38 (prCons pc84 prNil))))) (by decide +kernel)
private theorem pc1363 : Nat.Prime 12597971 :=
  lower_lucas _ 24 6 [2, 5, 7, 11, 16361]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc674 prNil))))) (by decide +kernel)
private theorem pc1364 : Nat.Prime 12602971 :=
  lower_lucas _ 24 2 [2, 3, 5, 233, 601]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc50 (prCons pc109 prNil))))) (by decide +kernel)
private theorem pc1365 : Nat.Prime 12674867 :=
  lower_lucas _ 24 2 [2, 47, 134839]
    (prCons pc0 (prCons pc14 (prCons pc959 prNil))) (by decide +kernel)
private theorem pc1366 : Nat.Prime 12678847 :=
  lower_lucas _ 24 3 [2, 3, 719, 2939]
    (prCons pc0 (prCons pc1 (prCons pc126 (prCons pc339 prNil)))) (by decide +kernel)
private theorem pc1367 : Nat.Prime 12732383 :=
  lower_lucas _ 24 5 [2, 13, 31, 15797]
    (prCons pc0 (prCons pc5 (prCons pc10 (prCons pc664 prNil)))) (by decide +kernel)
private theorem pc1368 : Nat.Prime 12753947 :=
  lower_lucas _ 24 2 [2, 83, 76831]
    (prCons pc0 (prCons pc22 (prCons pc892 prNil))) (by decide +kernel)
private theorem pc1369 : Nat.Prime 12769307 :=
  lower_lucas _ 24 2 [2, 11, 73, 7951]
    (prCons pc0 (prCons pc4 (prCons pc20 (prCons pc541 prNil)))) (by decide +kernel)
private theorem pc1370 : Nat.Prime 12779671 :=
  lower_lucas _ 24 3 [2, 3, 5, 425989]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1119 prNil)))) (by decide +kernel)
private theorem pc1371 : Nat.Prime 12995699 :=
  lower_lucas _ 24 2 [2, 71, 1289]
    (prCons pc0 (prCons pc19 (prCons pc199 prNil))) (by decide +kernel)
private theorem pc1372 : Nat.Prime 13066951 :=
  lower_lucas _ 24 3 [2, 3, 5, 13, 6701]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc501 prNil))))) (by decide +kernel)
private theorem pc1373 : Nat.Prime 13086187 :=
  lower_lucas _ 24 2 [2, 3, 2181031]
    (prCons pc0 (prCons pc1 (prCons pc1247 prNil))) (by decide +kernel)
private theorem pc1374 : Nat.Prime 13241329 :=
  lower_lucas _ 24 11 [2, 3, 19, 14519]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc652 prNil)))) (by decide +kernel)
private theorem pc1375 : Nat.Prime 13441133 :=
  lower_lucas _ 24 2 [2, 19, 176857]
    (prCons pc0 (prCons pc7 (prCons pc1000 prNil))) (by decide +kernel)
private theorem pc1376 : Nat.Prime 13643743 :=
  lower_lucas _ 24 3 [2, 3, 7, 563, 577]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc102 (prCons pc105 prNil))))) (by decide +kernel)
private theorem pc1377 : Nat.Prime 13655231 :=
  lower_lucas _ 24 13 [2, 5, 29, 47087]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc822 prNil)))) (by decide +kernel)
private theorem pc1378 : Nat.Prime 13935281 :=
  lower_lucas _ 24 6 [2, 5, 373, 467]
    (prCons pc0 (prCons pc2 (prCons pc73 (prCons pc90 prNil)))) (by decide +kernel)
private theorem pc1379 : Nat.Prime 13998601 :=
  lower_lucas _ 24 13 [2, 3, 5, 7, 11, 101]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc25 prNil)))))) (by decide +kernel)
private theorem pc1380 : Nat.Prime 14092787 :=
  lower_lucas _ 24 2 [2, 31, 227303]
    (prCons pc0 (prCons pc10 (prCons pc1038 prNil))) (by decide +kernel)
private theorem pc1381 : Nat.Prime 14135881 :=
  lower_lucas _ 24 17 [2, 3, 5, 11, 10709]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc592 prNil))))) (by decide +kernel)
private theorem pc1382 : Nat.Prime 14280883 :=
  lower_lucas _ 24 3 [2, 3, 7, 11, 30911]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc769 prNil))))) (by decide +kernel)
private theorem pc1383 : Nat.Prime 14300329 :=
  lower_lucas _ 24 11 [2, 3, 7, 85121]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc904 prNil)))) (by decide +kernel)
private theorem pc1384 : Nat.Prime 14331949 :=
  lower_lucas _ 24 10 [2, 3, 1194329]
    (prCons pc0 (prCons pc1 (prCons pc1206 prNil))) (by decide +kernel)
private theorem pc1385 : Nat.Prime 14383813 :=
  lower_lucas _ 24 5 [2, 3, 1198651]
    (prCons pc0 (prCons pc1 (prCons pc1207 prNil))) (by decide +kernel)
private theorem pc1386 : Nat.Prime 15549097 :=
  lower_lucas _ 24 5 [2, 3, 59, 79, 139]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc21 (prCons pc33 prNil))))) (by decide +kernel)
private theorem pc1387 : Nat.Prime 16277809 :=
  lower_lucas _ 24 13 [2, 3, 339121]
    (prCons pc0 (prCons pc1 (prCons pc1087 prNil))) (by decide +kernel)
private theorem pc1388 : Nat.Prime 16653313 :=
  lower_lucas _ 24 17 [2, 3, 13, 139]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc1389 : Nat.Prime 16806649 :=
  lower_lucas _ 25 7 [2, 3, 700277]
    (prCons pc0 (prCons pc1 (prCons pc1160 prNil))) (by decide +kernel)
private theorem pc1390 : Nat.Prime 17066653 :=
  lower_lucas _ 25 2 [2, 3, 1422221]
    (prCons pc0 (prCons pc1 (prCons pc1215 prNil))) (by decide +kernel)
private theorem pc1391 : Nat.Prime 17545471 :=
  lower_lucas _ 25 6 [2, 3, 5, 584849]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1146 prNil)))) (by decide +kernel)
private theorem pc1392 : Nat.Prime 17662573 :=
  lower_lucas _ 25 5 [2, 3, 490627]
    (prCons pc0 (prCons pc1 (prCons pc1132 prNil))) (by decide +kernel)
private theorem pc1393 : Nat.Prime 18263761 :=
  lower_lucas _ 25 7 [2, 3, 5, 76099]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc890 prNil)))) (by decide +kernel)
private theorem pc1394 : Nat.Prime 18286613 :=
  lower_lucas _ 25 2 [2, 653, 7001]
    (prCons pc0 (prCons pc117 (prCons pc513 prNil))) (by decide +kernel)
private theorem pc1395 : Nat.Prime 18329923 :=
  lower_lucas _ 25 2 [2, 3, 13, 26111]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc747 prNil)))) (by decide +kernel)
private theorem pc1396 : Nat.Prime 18334319 :=
  lower_lucas _ 25 11 [2, 569, 16111]
    (prCons pc0 (prCons pc103 (prCons pc671 prNil))) (by decide +kernel)
private theorem pc1397 : Nat.Prime 19496779 :=
  lower_lucas _ 25 3 [2, 3, 7, 23, 20183]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc710 prNil))))) (by decide +kernel)
private theorem pc1398 : Nat.Prime 19621897 :=
  lower_lucas _ 25 5 [2, 3, 7, 116797]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc942 prNil)))) (by decide +kernel)
private theorem pc1399 : Nat.Prime 19893697 :=
  lower_lucas _ 25 5 [2, 3, 103613]
    (prCons pc0 (prCons pc1 (prCons pc926 prNil))) (by decide +kernel)
private theorem pc1400 : Nat.Prime 20383463 :=
  lower_lucas _ 25 5 [2, 11, 29, 43, 743]
    (prCons pc0 (prCons pc4 (prCons pc9 (prCons pc13 (prCons pc130 prNil))))) (by decide +kernel)
private theorem pc1401 : Nat.Prime 20603417 :=
  lower_lucas _ 25 3 [2, 223, 11549]
    (prCons pc0 (prCons pc47 (prCons pc606 prNil))) (by decide +kernel)
private theorem pc1402 : Nat.Prime 20930579 :=
  lower_lucas _ 25 2 [2, 173, 60493]
    (prCons pc0 (prCons pc39 (prCons pc861 prNil))) (by decide +kernel)
private theorem pc1403 : Nat.Prime 21717803 :=
  lower_lucas _ 25 2 [2, 10858901]
    (prCons pc0 (prCons pc1358 prNil)) (by decide +kernel)
private theorem pc1404 : Nat.Prime 21763309 :=
  lower_lucas _ 25 2 [2, 3, 7, 97, 2671]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc24 (prCons pc318 prNil))))) (by decide +kernel)
private theorem pc1405 : Nat.Prime 21778931 :=
  lower_lucas _ 25 2 [2, 5, 23, 179]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc40 prNil)))) (by decide +kernel)
private theorem pc1406 : Nat.Prime 23012993 :=
  lower_lucas _ 25 3 [2, 163, 1103]
    (prCons pc0 (prCons pc37 (prCons pc179 prNil))) (by decide +kernel)
private theorem pc1407 : Nat.Prime 23036617 :=
  lower_lucas _ 25 5 [2, 3, 23, 4637]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc426 prNil)))) (by decide +kernel)
private theorem pc1408 : Nat.Prime 23185237 :=
  lower_lucas _ 25 2 [2, 3, 37, 79, 661]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc21 (prCons pc119 prNil))))) (by decide +kernel)
private theorem pc1409 : Nat.Prime 24177781 :=
  lower_lucas _ 25 2 [2, 3, 5, 11, 12211]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc619 prNil))))) (by decide +kernel)
private theorem pc1410 : Nat.Prime 24404353 :=
  lower_lucas _ 25 5 [2, 3, 7, 1297]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc200 prNil)))) (by decide +kernel)
private theorem pc1411 : Nat.Prime 24996479 :=
  lower_lucas _ 25 7 [2, 13, 31, 31013]
    (prCons pc0 (prCons pc5 (prCons pc10 (prCons pc770 prNil)))) (by decide +kernel)
private theorem pc1412 : Nat.Prime 25417643 :=
  lower_lucas _ 25 2 [2, 179, 70999]
    (prCons pc0 (prCons pc40 (prCons pc882 prNil))) (by decide +kernel)
private theorem pc1413 : Nat.Prime 25464767 :=
  lower_lucas _ 25 5 [2, 12732383]
    (prCons pc0 (prCons pc1367 prNil)) (by decide +kernel)
private theorem pc1414 : Nat.Prime 26002967 :=
  lower_lucas _ 25 5 [2, 11, 29, 53, 769]
    (prCons pc0 (prCons pc4 (prCons pc9 (prCons pc15 (prCons pc134 prNil))))) (by decide +kernel)
private theorem pc1415 : Nat.Prime 26175577 :=
  lower_lucas _ 25 5 [2, 3, 7, 37, 4211]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc11 (prCons pc404 prNil))))) (by decide +kernel)
private theorem pc1416 : Nat.Prime 26608411 :=
  lower_lucas _ 25 2 [2, 3, 5, 59, 5011]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc16 (prCons pc439 prNil))))) (by decide +kernel)
private theorem pc1417 : Nat.Prime 26682533 :=
  lower_lucas _ 25 2 [2, 43, 53, 2927]
    (prCons pc0 (prCons pc13 (prCons pc15 (prCons pc338 prNil)))) (by decide +kernel)
private theorem pc1418 : Nat.Prime 26914633 :=
  lower_lucas _ 25 5 [2, 3, 1121443]
    (prCons pc0 (prCons pc1 (prCons pc1199 prNil))) (by decide +kernel)
private theorem pc1419 : Nat.Prime 27496193 :=
  lower_lucas _ 25 3 [2, 19, 5653]
    (prCons pc0 (prCons pc7 (prCons pc459 prNil))) (by decide +kernel)
private theorem pc1420 : Nat.Prime 28256413 :=
  lower_lucas _ 25 2 [2, 3, 2354701]
    (prCons pc0 (prCons pc1 (prCons pc1252 prNil))) (by decide +kernel)
private theorem pc1421 : Nat.Prime 28497869 :=
  lower_lucas _ 25 3 [2, 7, 1017781]
    (prCons pc0 (prCons pc3 (prCons pc1193 prNil))) (by decide +kernel)
private theorem pc1422 : Nat.Prime 28522993 :=
  lower_lucas _ 25 5 [2, 3, 461, 1289]
    (prCons pc0 (prCons pc1 (prCons pc88 (prCons pc199 prNil)))) (by decide +kernel)
private theorem pc1423 : Nat.Prime 28650563 :=
  lower_lucas _ 25 2 [2, 241, 59441]
    (prCons pc0 (prCons pc52 (prCons pc859 prNil))) (by decide +kernel)
private theorem pc1424 : Nat.Prime 29078971 :=
  lower_lucas _ 25 2 [2, 3, 5, 89, 10891]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc23 (prCons pc595 prNil))))) (by decide +kernel)
private theorem pc1425 : Nat.Prime 29574959 :=
  lower_lucas _ 25 7 [2, 7, 349, 6053]
    (prCons pc0 (prCons pc3 (prCons pc69 (prCons pc480 prNil)))) (by decide +kernel)
private theorem pc1426 : Nat.Prime 29912651 :=
  lower_lucas _ 25 2 [2, 5, 19, 23, 37]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc8 (prCons pc11 prNil))))) (by decide +kernel)
private theorem pc1427 : Nat.Prime 29933669 :=
  lower_lucas _ 25 2 [2, 17, 479, 919]
    (prCons pc0 (prCons pc6 (prCons pc91 (prCons pc153 prNil)))) (by decide +kernel)
private theorem pc1428 : Nat.Prime 30941821 :=
  lower_lucas _ 25 2 [2, 3, 5, 7, 13, 1889]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc264 prNil)))))) (by decide +kernel)
private theorem pc1429 : Nat.Prime 31074053 :=
  lower_lucas _ 25 2 [2, 709, 10957]
    (prCons pc0 (prCons pc125 (prCons pc597 prNil))) (by decide +kernel)
private theorem pc1430 : Nat.Prime 31468963 :=
  lower_lucas _ 25 3 [2, 3, 7, 53, 67, 211]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc15 (prCons pc18 (prCons pc46 prNil)))))) (by decide +kernel)
private theorem pc1431 : Nat.Prime 32593751 :=
  lower_lucas _ 25 11 [2, 5, 7, 149]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc34 prNil)))) (by decide +kernel)
private theorem pc1432 : Nat.Prime 32855659 :=
  lower_lucas _ 25 2 [2, 3, 11, 497813]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1137 prNil)))) (by decide +kernel)
private theorem pc1433 : Nat.Prime 33328579 :=
  lower_lucas _ 25 2 [2, 3, 5554763]
    (prCons pc0 (prCons pc1 (prCons pc1325 prNil))) (by decide +kernel)
private theorem pc1434 : Nat.Prime 33861677 :=
  lower_lucas _ 26 2 [2, 29, 83, 3517]
    (prCons pc0 (prCons pc9 (prCons pc22 (prCons pc376 prNil)))) (by decide +kernel)
private theorem pc1435 : Nat.Prime 35340181 :=
  lower_lucas _ 26 10 [2, 3, 5, 37, 15919]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 (prCons pc666 prNil))))) (by decide +kernel)
private theorem pc1436 : Nat.Prime 35613397 :=
  lower_lucas _ 26 2 [2, 3, 7, 13, 1553]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc228 prNil))))) (by decide +kernel)
private theorem pc1437 : Nat.Prime 35663137 :=
  lower_lucas _ 26 7 [2, 3, 371491]
    (prCons pc0 (prCons pc1 (prCons pc1101 prNil))) (by decide +kernel)
private theorem pc1438 : Nat.Prime 37437137 :=
  lower_lucas _ 26 3 [2, 11, 347, 613]
    (prCons pc0 (prCons pc4 (prCons pc68 (prCons pc111 prNil)))) (by decide +kernel)
private theorem pc1439 : Nat.Prime 37811023 :=
  lower_lucas _ 26 3 [2, 3, 6301837]
    (prCons pc0 (prCons pc1 (prCons pc1332 prNil))) (by decide +kernel)
private theorem pc1440 : Nat.Prime 38311703 :=
  lower_lucas _ 26 5 [2, 11, 13, 97, 1381]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc24 (prCons pc207 prNil))))) (by decide +kernel)
private theorem pc1441 : Nat.Prime 38516381 :=
  lower_lucas _ 26 3 [2, 5, 7, 59, 4663]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc16 (prCons pc429 prNil))))) (by decide +kernel)
private theorem pc1442 : Nat.Prime 39148649 :=
  lower_lucas _ 26 3 [2, 7, 11, 1297]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc200 prNil)))) (by decide +kernel)
private theorem pc1443 : Nat.Prime 39682861 :=
  lower_lucas _ 26 2 [2, 3, 5, 7, 94483]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc913 prNil))))) (by decide +kernel)
private theorem pc1444 : Nat.Prime 40650151 :=
  lower_lucas _ 26 6 [2, 3, 5, 457, 593]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc87 (prCons pc107 prNil))))) (by decide +kernel)
private theorem pc1445 : Nat.Prime 41020093 :=
  lower_lucas _ 26 2 [2, 3, 53, 21499]
    (prCons pc0 (prCons pc1 (prCons pc15 (prCons pc719 prNil)))) (by decide +kernel)
private theorem pc1446 : Nat.Prime 41528407 :=
  lower_lucas _ 26 5 [2, 3, 29, 31, 7699]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc10 (prCons pc533 prNil))))) (by decide +kernel)
private theorem pc1447 : Nat.Prime 41861159 :=
  lower_lucas _ 26 7 [2, 20930579]
    (prCons pc0 (prCons pc1402 prNil)) (by decide +kernel)
private theorem pc1448 : Nat.Prime 43557863 :=
  lower_lucas _ 26 5 [2, 21778931]
    (prCons pc0 (prCons pc1405 prNil)) (by decide +kernel)
private theorem pc1449 : Nat.Prime 44152457 :=
  lower_lucas _ 26 3 [2, 23, 10433]
    (prCons pc0 (prCons pc8 (prCons pc584 prNil))) (by decide +kernel)
private theorem pc1450 : Nat.Prime 44176547 :=
  lower_lucas _ 26 2 [2, 1847, 11959]
    (prCons pc0 (prCons pc260 (prCons pc613 prNil))) (by decide +kernel)
private theorem pc1451 : Nat.Prime 44310767 :=
  lower_lucas _ 26 5 [2, 61, 263, 1381]
    (prCons pc0 (prCons pc17 (prCons pc55 (prCons pc207 prNil)))) (by decide +kernel)
private theorem pc1452 : Nat.Prime 44343029 :=
  lower_lucas _ 26 2 [2, 929, 11933]
    (prCons pc0 (prCons pc154 (prCons pc612 prNil))) (by decide +kernel)
private theorem pc1453 : Nat.Prime 44584063 :=
  lower_lucas _ 26 5 [2, 3, 7430677]
    (prCons pc0 (prCons pc1 (prCons pc1340 prNil))) (by decide +kernel)
private theorem pc1454 : Nat.Prime 44870363 :=
  lower_lucas _ 26 2 [2, 19, 1180799]
    (prCons pc0 (prCons pc7 (prCons pc1204 prNil))) (by decide +kernel)
private theorem pc1455 : Nat.Prime 45678811 :=
  lower_lucas _ 26 2 [2, 3, 5, 31, 49117]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc829 prNil))))) (by decide +kernel)
private theorem pc1456 : Nat.Prime 47733041 :=
  lower_lucas _ 26 3 [2, 5, 596663]
    (prCons pc0 (prCons pc2 (prCons pc1152 prNil))) (by decide +kernel)
private theorem pc1457 : Nat.Prime 50376169 :=
  lower_lucas _ 26 11 [2, 3, 17, 269]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc56 prNil)))) (by decide +kernel)
private theorem pc1458 : Nat.Prime 53487257 :=
  lower_lucas _ 26 3 [2, 6685907]
    (prCons pc0 (prCons pc1336 prNil)) (by decide +kernel)
private theorem pc1459 : Nat.Prime 55156117 :=
  lower_lucas _ 26 5 [2, 3, 23, 337, 593]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc67 (prCons pc107 prNil))))) (by decide +kernel)
private theorem pc1460 : Nat.Prime 55532669 :=
  lower_lucas _ 26 2 [2, 19, 211, 3463]
    (prCons pc0 (prCons pc7 (prCons pc46 (prCons pc372 prNil)))) (by decide +kernel)
private theorem pc1461 : Nat.Prime 56361493 :=
  lower_lucas _ 26 5 [2, 3, 11, 142327]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc967 prNil)))) (by decide +kernel)
private theorem pc1462 : Nat.Prime 56436271 :=
  lower_lucas _ 26 12 [2, 3, 5, 11, 19, 9001]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc7 (prCons pc560 prNil)))))) (by decide +kernel)
private theorem pc1463 : Nat.Prime 57300877 :=
  lower_lucas _ 26 2 [2, 3, 83, 127, 151]
    (prCons pc0 (prCons pc1 (prCons pc22 (prCons pc30 (prCons pc35 prNil))))) (by decide +kernel)
private theorem pc1464 : Nat.Prime 57535253 :=
  lower_lucas _ 26 2 [2, 14383813]
    (prCons pc0 (prCons pc1385 prNil)) (by decide +kernel)
private theorem pc1465 : Nat.Prime 57789803 :=
  lower_lucas _ 26 2 [2, 7, 4127843]
    (prCons pc0 (prCons pc3 (prCons pc1301 prNil))) (by decide +kernel)
private theorem pc1466 : Nat.Prime 59102269 :=
  lower_lucas _ 26 2 [2, 3, 17, 289717]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1066 prNil)))) (by decide +kernel)
private theorem pc1467 : Nat.Prime 62621899 :=
  lower_lucas _ 26 2 [2, 3, 467, 22349]
    (prCons pc0 (prCons pc1 (prCons pc90 (prCons pc722 prNil)))) (by decide +kernel)
private theorem pc1468 : Nat.Prime 63137849 :=
  lower_lucas _ 26 3 [2, 1847, 4273]
    (prCons pc0 (prCons pc260 (prCons pc407 prNil))) (by decide +kernel)
private theorem pc1469 : Nat.Prime 66778891 :=
  lower_lucas _ 26 2 [2, 3, 5, 17, 23, 5693]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc8 (prCons pc463 prNil)))))) (by decide +kernel)
private theorem pc1470 : Nat.Prime 67102249 :=
  lower_lucas _ 26 13 [2, 3, 2795927]
    (prCons pc0 (prCons pc1 (prCons pc1269 prNil))) (by decide +kernel)
private theorem pc1471 : Nat.Prime 71215511 :=
  lower_lucas _ 27 11 [2, 5, 433, 16447]
    (prCons pc0 (prCons pc2 (prCons pc83 (prCons pc676 prNil)))) (by decide +kernel)
private theorem pc1472 : Nat.Prime 75804341 :=
  lower_lucas _ 27 2 [2, 5, 1163, 3259]
    (prCons pc0 (prCons pc2 (prCons pc186 (prCons pc357 prNil)))) (by decide +kernel)
private theorem pc1473 : Nat.Prime 76049203 :=
  lower_lucas _ 27 3 [2, 3, 12674867]
    (prCons pc0 (prCons pc1 (prCons pc1365 prNil))) (by decide +kernel)
private theorem pc1474 : Nat.Prime 76866731 :=
  lower_lucas _ 27 2 [2, 5, 71, 108263]
    (prCons pc0 (prCons pc2 (prCons pc19 (prCons pc932 prNil)))) (by decide +kernel)
private theorem pc1475 : Nat.Prime 77470721 :=
  lower_lucas _ 27 6 [2, 5, 15131]
    (prCons pc0 (prCons pc2 (prCons pc660 prNil))) (by decide +kernel)
private theorem pc1476 : Nat.Prime 78027689 :=
  lower_lucas _ 27 3 [2, 17, 33749]
    (prCons pc0 (prCons pc6 (prCons pc781 prNil))) (by decide +kernel)
private theorem pc1477 : Nat.Prime 78738661 :=
  lower_lucas _ 27 6 [2, 3, 5, 7, 11, 13, 19, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc7 (prCons pc8 prNil)))))))) (by decide +kernel)
private theorem pc1478 : Nat.Prime 78946459 :=
  lower_lucas _ 27 2 [2, 3, 149, 233, 379]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc50 (prCons pc74 prNil))))) (by decide +kernel)
private theorem pc1479 : Nat.Prime 85685723 :=
  lower_lucas _ 27 2 [2, 919, 46619]
    (prCons pc0 (prCons pc153 (prCons pc820 prNil))) (by decide +kernel)
private theorem pc1480 : Nat.Prime 88049491 :=
  lower_lucas _ 27 2 [2, 3, 5, 2934983]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1276 prNil)))) (by decide +kernel)
private theorem pc1481 : Nat.Prime 89617657 :=
  lower_lucas _ 27 7 [2, 3, 29, 128761]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc955 prNil)))) (by decide +kernel)
private theorem pc1482 : Nat.Prime 92840989 :=
  lower_lucas _ 27 2 [2, 3, 7736749]
    (prCons pc0 (prCons pc1 (prCons pc1342 prNil))) (by decide +kernel)
private theorem pc1483 : Nat.Prime 94834609 :=
  lower_lucas _ 27 17 [2, 3, 11, 43, 4177]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc13 (prCons pc403 prNil))))) (by decide +kernel)
private theorem pc1484 : Nat.Prime 95466083 :=
  lower_lucas _ 27 2 [2, 47733041]
    (prCons pc0 (prCons pc1456 prNil)) (by decide +kernel)
private theorem pc1485 : Nat.Prime 96380041 :=
  lower_lucas _ 27 11 [2, 3, 5, 59, 13613]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc16 (prCons pc640 prNil))))) (by decide +kernel)
private theorem pc1486 : Nat.Prime 99990001 :=
  lower_lucas _ 27 13 [2, 3, 5, 11, 101]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc25 prNil))))) (by decide +kernel)
private theorem pc1487 : Nat.Prime 101809189 :=
  lower_lucas _ 27 6 [2, 3, 13, 211, 1031]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc46 (prCons pc167 prNil))))) (by decide +kernel)
private theorem pc1488 : Nat.Prime 103634441 :=
  lower_lucas _ 27 3 [2, 5, 7, 13, 71, 401]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc19 (prCons pc78 prNil)))))) (by decide +kernel)
private theorem pc1489 : Nat.Prime 103781959 :=
  lower_lucas _ 27 3 [2, 3, 7, 457, 5407]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc87 (prCons pc453 prNil))))) (by decide +kernel)
private theorem pc1490 : Nat.Prime 105164407 :=
  lower_lucas _ 27 3 [2, 3, 67, 9689]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc574 prNil)))) (by decide +kernel)
private theorem pc1491 : Nat.Prime 110731891 :=
  lower_lucas _ 27 2 [2, 3, 5, 23, 160481]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc985 prNil))))) (by decide +kernel)
private theorem pc1492 : Nat.Prime 114390179 :=
  lower_lucas _ 27 7 [2, 7, 17, 23, 20897]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc8 (prCons pc714 prNil))))) (by decide +kernel)
private theorem pc1493 : Nat.Prime 114700507 :=
  lower_lucas _ 27 2 [2, 3, 151, 126601]
    (prCons pc0 (prCons pc1 (prCons pc35 (prCons pc952 prNil)))) (by decide +kernel)
private theorem pc1494 : Nat.Prime 117444053 :=
  lower_lucas _ 27 2 [2, 11, 431, 563]
    (prCons pc0 (prCons pc4 (prCons pc82 (prCons pc102 prNil)))) (by decide +kernel)
private theorem pc1495 : Nat.Prime 120962321 :=
  lower_lucas _ 27 3 [2, 5, 1512029]
    (prCons pc0 (prCons pc2 (prCons pc1220 prNil))) (by decide +kernel)
private theorem pc1496 : Nat.Prime 120974827 :=
  lower_lucas _ 27 3 [2, 3, 7, 411479]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1114 prNil)))) (by decide +kernel)
private theorem pc1497 : Nat.Prime 121496359 :=
  lower_lucas _ 27 3 [2, 3, 547, 37019]
    (prCons pc0 (prCons pc1 (prCons pc100 (prCons pc790 prNil)))) (by decide +kernel)
private theorem pc1498 : Nat.Prime 121499449 :=
  lower_lucas _ 27 23 [2, 3, 7, 73, 9907]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc20 (prCons pc577 prNil))))) (by decide +kernel)
private theorem pc1499 : Nat.Prime 130283113 :=
  lower_lucas _ 27 15 [2, 3, 5428463]
    (prCons pc0 (prCons pc1 (prCons pc1323 prNil))) (by decide +kernel)
private theorem pc1500 : Nat.Prime 131729417 :=
  lower_lucas _ 27 3 [2, 7, 13, 31, 449]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc10 (prCons pc86 prNil))))) (by decide +kernel)
private theorem pc1501 : Nat.Prime 132045449 :=
  lower_lucas _ 27 3 [2, 3109, 5309]
    (prCons pc0 (prCons pc350 (prCons pc449 prNil))) (by decide +kernel)
private theorem pc1502 : Nat.Prime 133871071 :=
  lower_lucas _ 27 11 [2, 3, 5, 239, 18671]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc51 (prCons pc701 prNil))))) (by decide +kernel)
private theorem pc1503 : Nat.Prime 135244189 :=
  lower_lucas _ 28 2 [2, 3, 449, 2789]
    (prCons pc0 (prCons pc1 (prCons pc86 (prCons pc330 prNil)))) (by decide +kernel)
private theorem pc1504 : Nat.Prime 139281253 :=
  lower_lucas _ 28 2 [2, 3, 11, 853, 1237]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc144 (prCons pc193 prNil))))) (by decide +kernel)
private theorem pc1505 : Nat.Prime 139519657 :=
  lower_lucas _ 28 5 [2, 3, 23, 173, 487]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc39 (prCons pc92 prNil))))) (by decide +kernel)
private theorem pc1506 : Nat.Prime 140374867 :=
  lower_lucas _ 28 2 [2, 3, 313, 74747]
    (prCons pc0 (prCons pc1 (prCons pc64 (prCons pc887 prNil)))) (by decide +kernel)
private theorem pc1507 : Nat.Prime 147541463 :=
  lower_lucas _ 28 5 [2, 31, 97, 24533]
    (prCons pc0 (prCons pc10 (prCons pc24 (prCons pc736 prNil)))) (by decide +kernel)
private theorem pc1508 : Nat.Prime 150427999 :=
  lower_lucas _ 28 3 [2, 3, 7, 67, 103, 173]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc18 (prCons pc26 (prCons pc39 prNil)))))) (by decide +kernel)
private theorem pc1509 : Nat.Prime 156343217 :=
  lower_lucas _ 28 3 [2, 53, 331, 557]
    (prCons pc0 (prCons pc15 (prCons pc66 (prCons pc101 prNil)))) (by decide +kernel)
private theorem pc1510 : Nat.Prime 163407481 :=
  lower_lucas _ 28 7 [2, 3, 5, 53, 25693]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 (prCons pc741 prNil))))) (by decide +kernel)
private theorem pc1511 : Nat.Prime 163724917 :=
  lower_lucas _ 28 6 [2, 3, 13643743]
    (prCons pc0 (prCons pc1 (prCons pc1376 prNil))) (by decide +kernel)
private theorem pc1512 : Nat.Prime 164080373 :=
  lower_lucas _ 28 2 [2, 41020093]
    (prCons pc0 (prCons pc1445 prNil)) (by decide +kernel)
private theorem pc1513 : Nat.Prime 167809769 :=
  lower_lucas _ 28 6 [2, 7, 2996603]
    (prCons pc0 (prCons pc3 (prCons pc1278 prNil))) (by decide +kernel)
private theorem pc1514 : Nat.Prime 168727301 :=
  lower_lucas _ 28 2 [2, 5, 7, 41, 5879]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc12 (prCons pc472 prNil))))) (by decide +kernel)
private theorem pc1515 : Nat.Prime 174848857 :=
  lower_lucas _ 28 10 [2, 3, 7, 13, 11437]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc603 prNil))))) (by decide +kernel)
private theorem pc1516 : Nat.Prime 175104821 :=
  lower_lucas _ 28 2 [2, 5, 11, 795931]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc1172 prNil)))) (by decide +kernel)
private theorem pc1517 : Nat.Prime 176125603 :=
  lower_lucas _ 28 2 [2, 3, 79, 371573]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc1102 prNil)))) (by decide +kernel)
private theorem pc1518 : Nat.Prime 176576567 :=
  lower_lucas _ 28 5 [2, 23, 3838621]
    (prCons pc0 (prCons pc8 (prCons pc1294 prNil))) (by decide +kernel)
private theorem pc1519 : Nat.Prime 178459907 :=
  lower_lucas _ 28 2 [2, 1789, 49877]
    (prCons pc0 (prCons pc256 (prCons pc831 prNil))) (by decide +kernel)
private theorem pc1520 : Nat.Prime 182701481 :=
  lower_lucas _ 28 6 [2, 5, 13, 73, 4813]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc20 (prCons pc434 prNil))))) (by decide +kernel)
private theorem pc1521 : Nat.Prime 184925749 :=
  lower_lucas _ 28 6 [2, 3, 7, 71, 101, 307]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc19 (prCons pc25 (prCons pc62 prNil)))))) (by decide +kernel)
private theorem pc1522 : Nat.Prime 186444319 :=
  lower_lucas _ 28 6 [2, 3, 31074053]
    (prCons pc0 (prCons pc1 (prCons pc1429 prNil))) (by decide +kernel)
private theorem pc1523 : Nat.Prime 189133111 :=
  lower_lucas _ 28 13 [2, 3, 5, 79, 8867]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc21 (prCons pc557 prNil))))) (by decide +kernel)
private theorem pc1524 : Nat.Prime 189994529 :=
  lower_lucas _ 28 3 [2, 19, 211, 1481]
    (prCons pc0 (prCons pc7 (prCons pc46 (prCons pc219 prNil)))) (by decide +kernel)
private theorem pc1525 : Nat.Prime 191077937 :=
  lower_lucas _ 28 3 [2, 7, 47, 36299]
    (prCons pc0 (prCons pc3 (prCons pc14 (prCons pc787 prNil)))) (by decide +kernel)
private theorem pc1526 : Nat.Prime 194237707 :=
  lower_lucas _ 28 2 [2, 3, 13, 2490227]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1257 prNil)))) (by decide +kernel)
private theorem pc1527 : Nat.Prime 195019571 :=
  lower_lucas _ 28 2 [2, 5, 359, 54323]
    (prCons pc0 (prCons pc2 (prCons pc71 (prCons pc846 prNil)))) (by decide +kernel)
private theorem pc1528 : Nat.Prime 198195883 :=
  lower_lucas _ 28 3 [2, 3, 2957, 11171]
    (prCons pc0 (prCons pc1 (prCons pc341 (prCons pc600 prNil)))) (by decide +kernel)
private theorem pc1529 : Nat.Prime 198353341 :=
  lower_lucas _ 28 2 [2, 3, 5, 367321]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1099 prNil)))) (by decide +kernel)
private theorem pc1530 : Nat.Prime 207626197 :=
  lower_lucas _ 28 2 [2, 3, 29, 251, 2377]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc53 (prCons pc302 prNil))))) (by decide +kernel)
private theorem pc1531 : Nat.Prime 213357337 :=
  lower_lucas _ 28 11 [2, 3, 8889889]
    (prCons pc0 (prCons pc1 (prCons pc1348 prNil))) (by decide +kernel)
private theorem pc1532 : Nat.Prime 218443549 :=
  lower_lucas _ 28 2 [2, 3, 131, 138959]
    (prCons pc0 (prCons pc1 (prCons pc31 (prCons pc965 prNil)))) (by decide +kernel)
private theorem pc1533 : Nat.Prime 218802817 :=
  lower_lucas _ 28 5 [2, 3, 63311]
    (prCons pc0 (prCons pc1 (prCons pc866 prNil))) (by decide +kernel)
private theorem pc1534 : Nat.Prime 223348271 :=
  lower_lucas _ 28 11 [2, 5, 1999, 11173]
    (prCons pc0 (prCons pc2 (prCons pc275 (prCons pc601 prNil)))) (by decide +kernel)
private theorem pc1535 : Nat.Prime 225076493 :=
  lower_lucas _ 28 2 [2, 31, 1039, 1747]
    (prCons pc0 (prCons pc10 (prCons pc169 (prCons pc251 prNil)))) (by decide +kernel)
private theorem pc1536 : Nat.Prime 226587457 :=
  lower_lucas _ 28 5 [2, 3, 109, 401]
    (prCons pc0 (prCons pc1 (prCons pc28 (prCons pc78 prNil)))) (by decide +kernel)
private theorem pc1537 : Nat.Prime 230535869 :=
  lower_lucas _ 28 2 [2, 5779, 9973]
    (prCons pc0 (prCons pc466 (prCons pc579 prNil))) (by decide +kernel)
private theorem pc1538 : Nat.Prime 231418247 :=
  lower_lucas _ 28 5 [2, 17, 53, 167, 769]
    (prCons pc0 (prCons pc6 (prCons pc15 (prCons pc38 (prCons pc134 prNil))))) (by decide +kernel)
private theorem pc1539 : Nat.Prime 233858717 :=
  lower_lucas _ 28 2 [2, 7, 13, 601, 1069]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc109 (prCons pc174 prNil))))) (by decide +kernel)
private theorem pc1540 : Nat.Prime 243829541 :=
  lower_lucas _ 28 2 [2, 5, 271, 44987]
    (prCons pc0 (prCons pc2 (prCons pc57 (prCons pc815 prNil)))) (by decide +kernel)
private theorem pc1541 : Nat.Prime 243997333 :=
  lower_lucas _ 28 2 [2, 3, 59, 344629]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc1091 prNil)))) (by decide +kernel)
private theorem pc1542 : Nat.Prime 250932653 :=
  lower_lucas _ 28 2 [2, 89, 704867]
    (prCons pc0 (prCons pc23 (prCons pc1161 prNil))) (by decide +kernel)
private theorem pc1543 : Nat.Prime 252192949 :=
  lower_lucas _ 28 6 [2, 3, 7, 113, 163]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc29 (prCons pc37 prNil))))) (by decide +kernel)
private theorem pc1544 : Nat.Prime 254701127 :=
  lower_lucas _ 28 5 [2, 23, 43, 128767]
    (prCons pc0 (prCons pc8 (prCons pc13 (prCons pc956 prNil)))) (by decide +kernel)
private theorem pc1545 : Nat.Prime 254709619 :=
  lower_lucas _ 28 10 [2, 3, 449, 94547]
    (prCons pc0 (prCons pc1 (prCons pc86 (prCons pc914 prNil)))) (by decide +kernel)
private theorem pc1546 : Nat.Prime 255764429 :=
  lower_lucas _ 28 2 [2, 653, 97919]
    (prCons pc0 (prCons pc117 (prCons pc920 prNil))) (by decide +kernel)
private theorem pc1547 : Nat.Prime 265059283 :=
  lower_lucas _ 28 5 [2, 3, 44176547]
    (prCons pc0 (prCons pc1 (prCons pc1450 prNil))) (by decide +kernel)
private theorem pc1548 : Nat.Prime 271075291 :=
  lower_lucas _ 29 2 [2, 3, 5, 1259, 7177]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc195 (prCons pc518 prNil))))) (by decide +kernel)
private theorem pc1549 : Nat.Prime 272700697 :=
  lower_lucas _ 29 7 [2, 3, 23, 494023]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc1136 prNil)))) (by decide +kernel)
private theorem pc1550 : Nat.Prime 274072867 :=
  lower_lucas _ 29 2 [2, 3, 45678811]
    (prCons pc0 (prCons pc1 (prCons pc1455 prNil))) (by decide +kernel)
private theorem pc1551 : Nat.Prime 288225529 :=
  lower_lucas _ 29 26 [2, 3, 1549, 7753]
    (prCons pc0 (prCons pc1 (prCons pc227 (prCons pc535 prNil)))) (by decide +kernel)
private theorem pc1552 : Nat.Prime 298152839 :=
  lower_lucas _ 29 17 [2, 9967, 14957]
    (prCons pc0 (prCons pc578 (prCons pc656 prNil))) (by decide +kernel)
private theorem pc1553 : Nat.Prime 299048593 :=
  lower_lucas _ 29 5 [2, 3, 47, 71, 1867]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc19 (prCons pc261 prNil))))) (by decide +kernel)
private theorem pc1554 : Nat.Prime 300772471 :=
  lower_lucas _ 29 12 [2, 3, 5, 19, 527671]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc1140 prNil))))) (by decide +kernel)
private theorem pc1555 : Nat.Prime 308130743 :=
  lower_lucas _ 29 5 [2, 29, 421, 12619]
    (prCons pc0 (prCons pc9 (prCons pc81 (prCons pc628 prNil)))) (by decide +kernel)
private theorem pc1556 : Nat.Prime 315687157 :=
  lower_lucas _ 29 2 [2, 3, 29, 47, 19301]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc14 (prCons pc705 prNil))))) (by decide +kernel)
private theorem pc1557 : Nat.Prime 318269051 :=
  lower_lucas _ 29 2 [2, 5, 11, 73, 7927]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc20 (prCons pc539 prNil))))) (by decide +kernel)
private theorem pc1558 : Nat.Prime 319493323 :=
  lower_lucas _ 29 2 [2, 3, 19, 23, 4513]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 (prCons pc421 prNil))))) (by decide +kernel)
private theorem pc1559 : Nat.Prime 327407347 :=
  lower_lucas _ 29 2 [2, 3, 7, 23, 12553]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc625 prNil))))) (by decide +kernel)
private theorem pc1560 : Nat.Prime 337454603 :=
  lower_lucas _ 29 2 [2, 168727301]
    (prCons pc0 (prCons pc1514 prNil)) (by decide +kernel)
private theorem pc1561 : Nat.Prime 348801797 :=
  lower_lucas _ 29 2 [2, 7, 1779601]
    (prCons pc0 (prCons pc3 (prCons pc1234 prNil))) (by decide +kernel)
private theorem pc1562 : Nat.Prime 356799479 :=
  lower_lucas _ 29 7 [2, 7, 733, 4967]
    (prCons pc0 (prCons pc3 (prCons pc128 (prCons pc437 prNil)))) (by decide +kernel)
private theorem pc1563 : Nat.Prime 364805689 :=
  lower_lucas _ 29 7 [2, 3, 13, 1169249]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1203 prNil)))) (by decide +kernel)
private theorem pc1564 : Nat.Prime 389555107 :=
  lower_lucas _ 29 2 [2, 3, 229, 283519]
    (prCons pc0 (prCons pc1 (prCons pc49 (prCons pc1064 prNil)))) (by decide +kernel)
private theorem pc1565 : Nat.Prime 399033983 :=
  lower_lucas _ 29 5 [2, 6971, 28621]
    (prCons pc0 (prCons pc509 (prCons pc761 prNil))) (by decide +kernel)
private theorem pc1566 : Nat.Prime 400522919 :=
  lower_lucas _ 29 11 [2, 67, 521, 5737]
    (prCons pc0 (prCons pc18 (prCons pc97 (prCons pc464 prNil)))) (by decide +kernel)
private theorem pc1567 : Nat.Prime 401657471 :=
  lower_lucas _ 29 13 [2, 5, 17, 2362691]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc1253 prNil)))) (by decide +kernel)
private theorem pc1568 : Nat.Prime 418921729 :=
  lower_lucas _ 29 11 [2, 3, 19, 1511]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc224 prNil)))) (by decide +kernel)
private theorem pc1569 : Nat.Prime 427751017 :=
  lower_lucas _ 29 10 [2, 3, 7, 11, 211, 1097]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc46 (prCons pc178 prNil)))))) (by decide +kernel)
private theorem pc1570 : Nat.Prime 434541869 :=
  lower_lucas _ 29 2 [2, 71, 1530077]
    (prCons pc0 (prCons pc19 (prCons pc1222 prNil))) (by decide +kernel)
private theorem pc1571 : Nat.Prime 442329221 :=
  lower_lucas _ 29 7 [2, 5, 47, 569, 827]
    (prCons pc0 (prCons pc2 (prCons pc14 (prCons pc103 (prCons pc142 prNil))))) (by decide +kernel)
private theorem pc1572 : Nat.Prime 449914151 :=
  lower_lucas _ 29 7 [2, 5, 7, 1285469]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc1213 prNil)))) (by decide +kernel)
private theorem pc1573 : Nat.Prime 467368049 :=
  lower_lucas _ 29 3 [2, 7, 4172929]
    (prCons pc0 (prCons pc3 (prCons pc1305 prNil))) (by decide +kernel)
private theorem pc1574 : Nat.Prime 475197721 :=
  lower_lucas _ 29 14 [2, 3, 5, 3959981]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1295 prNil)))) (by decide +kernel)
private theorem pc1575 : Nat.Prime 481445851 :=
  lower_lucas _ 29 3 [2, 3, 5, 37, 223, 389]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 (prCons pc47 (prCons pc76 prNil)))))) (by decide +kernel)
private theorem pc1576 : Nat.Prime 484230917 :=
  lower_lucas _ 29 2 [2, 13, 1229, 7577]
    (prCons pc0 (prCons pc5 (prCons pc192 (prCons pc529 prNil)))) (by decide +kernel)
private theorem pc1577 : Nat.Prime 493821311 :=
  lower_lucas _ 29 7 [2, 5, 5407, 9133]
    (prCons pc0 (prCons pc2 (prCons pc453 (prCons pc563 prNil)))) (by decide +kernel)
private theorem pc1578 : Nat.Prime 498962839 :=
  lower_lucas _ 29 3 [2, 3, 11, 19, 397897]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc7 (prCons pc1109 prNil))))) (by decide +kernel)
private theorem pc1579 : Nat.Prime 506013751 :=
  lower_lucas _ 29 3 [2, 3, 5, 11, 29, 47]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc9 (prCons pc14 prNil)))))) (by decide +kernel)
private theorem pc1580 : Nat.Prime 519420449 :=
  lower_lucas _ 29 3 [2, 17, 67, 14251]
    (prCons pc0 (prCons pc6 (prCons pc18 (prCons pc649 prNil)))) (by decide +kernel)
private theorem pc1581 : Nat.Prime 520483111 :=
  lower_lucas _ 29 6 [2, 3, 5, 7, 41, 61, 991]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc12 (prCons pc17 (prCons pc161 prNil))))))) (by decide +kernel)
private theorem pc1582 : Nat.Prime 533976847 :=
  lower_lucas _ 29 3 [2, 3, 13, 1109, 6173]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc180 (prCons pc486 prNil))))) (by decide +kernel)
private theorem pc1583 : Nat.Prime 538806043 :=
  lower_lucas _ 30 3 [2, 3, 29933669]
    (prCons pc0 (prCons pc1 (prCons pc1427 prNil))) (by decide +kernel)
private theorem pc1584 : Nat.Prime 544184107 :=
  lower_lucas _ 30 3 [2, 3, 31, 2925721]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc1275 prNil)))) (by decide +kernel)
private theorem pc1585 : Nat.Prime 548904101 :=
  lower_lucas _ 30 2 [2, 5, 5489041]
    (prCons pc0 (prCons pc2 (prCons pc1324 prNil))) (by decide +kernel)
private theorem pc1586 : Nat.Prime 556066453 :=
  lower_lucas _ 30 2 [2, 3, 127, 364873]
    (prCons pc0 (prCons pc1 (prCons pc30 (prCons pc1095 prNil)))) (by decide +kernel)
private theorem pc1587 : Nat.Prime 561104783 :=
  lower_lucas _ 30 5 [2, 7, 433, 1889]
    (prCons pc0 (prCons pc3 (prCons pc83 (prCons pc264 prNil)))) (by decide +kernel)
private theorem pc1588 : Nat.Prime 579870061 :=
  lower_lucas _ 30 2 [2, 3, 5, 7, 11, 313, 401]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc64 (prCons pc78 prNil))))))) (by decide +kernel)
private theorem pc1589 : Nat.Prime 580017367 :=
  lower_lucas _ 30 3 [2, 3, 149, 216263]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc1031 prNil)))) (by decide +kernel)
private theorem pc1590 : Nat.Prime 596305679 :=
  lower_lucas _ 30 7 [2, 298152839]
    (prCons pc0 (prCons pc1552 prNil)) (by decide +kernel)
private theorem pc1591 : Nat.Prime 616261487 :=
  lower_lucas _ 30 5 [2, 308130743]
    (prCons pc0 (prCons pc1555 prNil)) (by decide +kernel)
private theorem pc1592 : Nat.Prime 639939581 :=
  lower_lucas _ 30 2 [2, 5, 7, 23, 353, 563]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc8 (prCons pc70 (prCons pc102 prNil)))))) (by decide +kernel)
private theorem pc1593 : Nat.Prime 647401273 :=
  lower_lucas _ 30 10 [2, 3, 7, 31, 124309]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 (prCons pc950 prNil))))) (by decide +kernel)
private theorem pc1594 : Nat.Prime 653252069 :=
  lower_lucas _ 30 2 [2, 7, 1979, 11789]
    (prCons pc0 (prCons pc3 (prCons pc271 (prCons pc609 prNil)))) (by decide +kernel)
private theorem pc1595 : Nat.Prime 665301179 :=
  lower_lucas _ 30 2 [2, 41, 199, 40771]
    (prCons pc0 (prCons pc12 (prCons pc45 (prCons pc805 prNil)))) (by decide +kernel)
private theorem pc1596 : Nat.Prime 671895673 :=
  lower_lucas _ 30 13 [2, 3, 7, 3999379]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1298 prNil)))) (by decide +kernel)
private theorem pc1597 : Nat.Prime 675223097 :=
  lower_lucas _ 30 3 [2, 41, 2058607]
    (prCons pc0 (prCons pc12 (prCons pc1243 prNil))) (by decide +kernel)
private theorem pc1598 : Nat.Prime 675228299 :=
  lower_lucas _ 30 6 [2, 31, 227, 47977]
    (prCons pc0 (prCons pc10 (prCons pc48 (prCons pc824 prNil)))) (by decide +kernel)
private theorem pc1599 : Nat.Prime 678153913 :=
  lower_lucas _ 30 7 [2, 3, 28256413]
    (prCons pc0 (prCons pc1 (prCons pc1420 prNil))) (by decide +kernel)
private theorem pc1600 : Nat.Prime 679069109 :=
  lower_lucas _ 30 2 [2, 1009, 168253]
    (prCons pc0 (prCons pc163 (prCons pc990 prNil))) (by decide +kernel)
private theorem pc1601 : Nat.Prime 717936767 :=
  lower_lucas _ 30 7 [2, 23, 401, 38921]
    (prCons pc0 (prCons pc8 (prCons pc78 (prCons pc801 prNil)))) (by decide +kernel)
private theorem pc1602 : Nat.Prime 756202961 :=
  lower_lucas _ 30 3 [2, 5, 9452537]
    (prCons pc0 (prCons pc2 (prCons pc1352 prNil))) (by decide +kernel)
private theorem pc1603 : Nat.Prime 787626107 :=
  lower_lucas _ 30 2 [2, 163, 1279, 1889]
    (prCons pc0 (prCons pc37 (prCons pc197 (prCons pc264 prNil)))) (by decide +kernel)
private theorem pc1604 : Nat.Prime 798067967 :=
  lower_lucas _ 30 5 [2, 399033983]
    (prCons pc0 (prCons pc1565 prNil)) (by decide +kernel)
private theorem pc1605 : Nat.Prime 837117943 :=
  lower_lucas _ 30 3 [2, 3, 139519657]
    (prCons pc0 (prCons pc1 (prCons pc1505 prNil))) (by decide +kernel)
private theorem pc1606 : Nat.Prime 837399697 :=
  lower_lucas _ 30 10 [2, 3, 7, 1021, 2441]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc166 (prCons pc306 prNil))))) (by decide +kernel)
private theorem pc1607 : Nat.Prime 845567221 :=
  lower_lucas _ 30 2 [2, 3, 5, 14092787]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1380 prNil)))) (by decide +kernel)
private theorem pc1608 : Nat.Prime 864328463 :=
  lower_lucas _ 30 5 [2, 41, 281, 37511]
    (prCons pc0 (prCons pc12 (prCons pc59 (prCons pc792 prNil)))) (by decide +kernel)
private theorem pc1609 : Nat.Prime 880755443 :=
  lower_lucas _ 30 2 [2, 7, 5659, 11117]
    (prCons pc0 (prCons pc3 (prCons pc460 (prCons pc599 prNil)))) (by decide +kernel)
private theorem pc1610 : Nat.Prime 913525979 :=
  lower_lucas _ 30 2 [2, 5981, 76369]
    (prCons pc0 (prCons pc477 (prCons pc891 prNil))) (by decide +kernel)
private theorem pc1611 : Nat.Prime 939602429 :=
  lower_lucas _ 30 2 [2, 797, 294731]
    (prCons pc0 (prCons pc137 (prCons pc1070 prNil))) (by decide +kernel)
private theorem pc1612 : Nat.Prime 967698569 :=
  lower_lucas _ 30 3 [2, 120962321]
    (prCons pc0 (prCons pc1495 prNil)) (by decide +kernel)
private theorem pc1613 : Nat.Prime 975271859 :=
  lower_lucas _ 30 2 [2, 11, 701, 5749]
    (prCons pc0 (prCons pc4 (prCons pc124 (prCons pc465 prNil)))) (by decide +kernel)
private theorem pc1614 : Nat.Prime 981370717 :=
  lower_lucas _ 30 2 [2, 3, 23, 47, 75653]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc14 (prCons pc888 prNil))))) (by decide +kernel)
private theorem pc1615 : Nat.Prime 982349503 :=
  lower_lucas _ 30 3 [2, 3, 163724917]
    (prCons pc0 (prCons pc1 (prCons pc1511 prNil))) (by decide +kernel)
private theorem pc1616 : Nat.Prime 1038511567 :=
  lower_lucas _ 30 5 [2, 3, 271, 212897]
    (prCons pc0 (prCons pc1 (prCons pc57 (prCons pc1026 prNil)))) (by decide +kernel)
private theorem pc1617 : Nat.Prime 1056753619 :=
  lower_lucas _ 30 2 [2, 3, 176125603]
    (prCons pc0 (prCons pc1 (prCons pc1517 prNil))) (by decide +kernel)
private theorem pc1618 : Nat.Prime 1061758853 :=
  lower_lucas _ 30 2 [2, 7, 11, 492467]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc1133 prNil)))) (by decide +kernel)
private theorem pc1619 : Nat.Prime 1075130263 :=
  lower_lucas _ 31 5 [2, 3, 23, 2596933]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc1262 prNil)))) (by decide +kernel)
private theorem pc1620 : Nat.Prime 1084324513 :=
  lower_lucas _ 31 7 [2, 3, 23, 397, 1237]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc77 (prCons pc193 prNil))))) (by decide +kernel)
private theorem pc1621 : Nat.Prime 1170757363 :=
  lower_lucas _ 31 3 [2, 3, 23, 2447, 3467]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc307 (prCons pc373 prNil))))) (by decide +kernel)
private theorem pc1622 : Nat.Prime 1192473413 :=
  lower_lucas _ 31 2 [2, 13, 3041, 7541]
    (prCons pc0 (prCons pc5 (prCons pc345 (prCons pc527 prNil)))) (by decide +kernel)
private theorem pc1623 : Nat.Prime 1196990273 :=
  lower_lucas _ 31 3 [2, 19, 984367]
    (prCons pc0 (prCons pc7 (prCons pc1190 prNil))) (by decide +kernel)
private theorem pc1624 : Nat.Prime 1209701971 :=
  lower_lucas _ 31 2 [2, 3, 5, 13441133]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1375 prNil)))) (by decide +kernel)
private theorem pc1625 : Nat.Prime 1316790941 :=
  lower_lucas _ 31 2 [2, 5, 23, 2862589]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc1274 prNil)))) (by decide +kernel)
private theorem pc1626 : Nat.Prime 1335474013 :=
  lower_lucas _ 31 6 [2, 3, 29, 3837569]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc1293 prNil)))) (by decide +kernel)
private theorem pc1627 : Nat.Prime 1374809651 :=
  lower_lucas _ 31 2 [2, 5, 27496193]
    (prCons pc0 (prCons pc2 (prCons pc1419 prNil))) (by decide +kernel)
private theorem pc1628 : Nat.Prime 1377681779 :=
  lower_lucas _ 31 2 [2, 11, 62621899]
    (prCons pc0 (prCons pc4 (prCons pc1467 prNil))) (by decide +kernel)
private theorem pc1629 : Nat.Prime 1401477227 :=
  lower_lucas _ 31 2 [2, 107, 1783, 3673]
    (prCons pc0 (prCons pc27 (prCons pc255 (prCons pc384 prNil)))) (by decide +kernel)
private theorem pc1630 : Nat.Prime 1413481159 :=
  lower_lucas _ 31 3 [2, 3, 26175577]
    (prCons pc0 (prCons pc1 (prCons pc1415 prNil))) (by decide +kernel)
private theorem pc1631 : Nat.Prime 1427679257 :=
  lower_lucas _ 31 3 [2, 178459907]
    (prCons pc0 (prCons pc1519 prNil)) (by decide +kernel)
private theorem pc1632 : Nat.Prime 1429939603 :=
  lower_lucas _ 31 3 [2, 3, 7, 13, 290993]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc1067 prNil))))) (by decide +kernel)
private theorem pc1633 : Nat.Prime 1442388091 :=
  lower_lucas _ 31 2 [2, 3, 5, 11, 13, 336221]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc5 (prCons pc1086 prNil)))))) (by decide +kernel)
private theorem pc1634 : Nat.Prime 1451585587 :=
  lower_lucas _ 31 5 [2, 3, 11, 131, 167891]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc31 (prCons pc989 prNil))))) (by decide +kernel)
private theorem pc1635 : Nat.Prime 1463983999 :=
  lower_lucas _ 31 3 [2, 3, 243997333]
    (prCons pc0 (prCons pc1 (prCons pc1541 prNil))) (by decide +kernel)
private theorem pc1636 : Nat.Prime 1483377949 :=
  lower_lucas _ 31 10 [2, 3, 13, 109, 359]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc28 (prCons pc71 prNil))))) (by decide +kernel)
private theorem pc1637 : Nat.Prime 1599458897 :=
  lower_lucas _ 31 3 [2, 7, 14280883]
    (prCons pc0 (prCons pc3 (prCons pc1382 prNil))) (by decide +kernel)
private theorem pc1638 : Nat.Prime 1669100813 :=
  lower_lucas _ 31 2 [2, 1901, 219503]
    (prCons pc0 (prCons pc265 (prCons pc1033 prNil))) (by decide +kernel)
private theorem pc1639 : Nat.Prime 1728656927 :=
  lower_lucas _ 31 5 [2, 864328463]
    (prCons pc0 (prCons pc1608 prNil)) (by decide +kernel)
private theorem pc1640 : Nat.Prime 1766966261 :=
  lower_lucas _ 31 2 [2, 5, 23, 61, 62971]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc17 (prCons pc865 prNil))))) (by decide +kernel)
private theorem pc1641 : Nat.Prime 1786953767 :=
  lower_lucas _ 31 5 [2, 13, 23, 239, 12503]
    (prCons pc0 (prCons pc5 (prCons pc8 (prCons pc51 (prCons pc623 prNil))))) (by decide +kernel)
private theorem pc1642 : Nat.Prime 1804501757 :=
  lower_lucas _ 31 2 [2, 61, 463, 15973]
    (prCons pc0 (prCons pc17 (prCons pc89 (prCons pc667 prNil)))) (by decide +kernel)
private theorem pc1643 : Nat.Prime 1827051959 :=
  lower_lucas _ 31 13 [2, 913525979]
    (prCons pc0 (prCons pc1610 prNil)) (by decide +kernel)
private theorem pc1644 : Nat.Prime 1835208113 :=
  lower_lucas _ 31 3 [2, 114700507]
    (prCons pc0 (prCons pc1493 prNil)) (by decide +kernel)
private theorem pc1645 : Nat.Prime 1871805233 :=
  lower_lucas _ 31 3 [2, 11, 29, 366733]
    (prCons pc0 (prCons pc4 (prCons pc9 (prCons pc1096 prNil)))) (by decide +kernel)
private theorem pc1646 : Nat.Prime 1955948063 :=
  lower_lucas _ 31 5 [2, 383, 2553457]
    (prCons pc0 (prCons pc75 (prCons pc1260 prNil))) (by decide +kernel)
private theorem pc1647 : Nat.Prime 2001353447 :=
  lower_lucas _ 31 5 [2, 163, 6139121]
    (prCons pc0 (prCons pc37 (prCons pc1330 prNil))) (by decide +kernel)
private theorem pc1648 : Nat.Prime 2056457353 :=
  lower_lucas _ 31 5 [2, 3, 85685723]
    (prCons pc0 (prCons pc1 (prCons pc1479 prNil))) (by decide +kernel)
private theorem pc1649 : Nat.Prime 2152529053 :=
  lower_lucas _ 32 2 [2, 3, 17, 10551613]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1356 prNil)))) (by decide +kernel)
private theorem pc1650 : Nat.Prime 2155224173 :=
  lower_lucas _ 32 2 [2, 538806043]
    (prCons pc0 (prCons pc1583 prNil)) (by decide +kernel)
private theorem pc1651 : Nat.Prime 2305050581 :=
  lower_lucas _ 32 2 [2, 5, 7, 67, 245741]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc18 (prCons pc1044 prNil))))) (by decide +kernel)
private theorem pc1652 : Nat.Prime 2371577447 :=
  lower_lucas _ 32 5 [2, 7, 8087, 20947]
    (prCons pc0 (prCons pc3 (prCons pc543 (prCons pc716 prNil)))) (by decide +kernel)
private theorem pc1653 : Nat.Prime 2446876039 :=
  lower_lucas _ 32 3 [2, 3, 409, 997097]
    (prCons pc0 (prCons pc1 (prCons pc79 (prCons pc1192 prNil)))) (by decide +kernel)
private theorem pc1654 : Nat.Prime 2662807339 :=
  lower_lucas _ 32 2 [2, 3, 79, 569, 1097]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc103 (prCons pc178 prNil))))) (by decide +kernel)
private theorem pc1655 : Nat.Prime 2882255291 :=
  lower_lucas _ 32 2 [2, 5, 288225529]
    (prCons pc0 (prCons pc2 (prCons pc1551 prNil))) (by decide +kernel)
private theorem pc1656 : Nat.Prime 2909345287 :=
  lower_lucas _ 32 6 [2, 3, 17, 28522993]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1422 prNil)))) (by decide +kernel)
private theorem pc1657 : Nat.Prime 2923115641 :=
  lower_lucas _ 32 14 [2, 3, 5, 73, 113, 2953]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc20 (prCons pc29 (prCons pc340 prNil)))))) (by decide +kernel)
private theorem pc1658 : Nat.Prime 2965052183 :=
  lower_lucas _ 32 5 [2, 19, 78027689]
    (prCons pc0 (prCons pc7 (prCons pc1476 prNil))) (by decide +kernel)
private theorem pc1659 : Nat.Prime 3217936207 :=
  lower_lucas _ 32 3 [2, 3, 10853, 49417]
    (prCons pc0 (prCons pc1 (prCons pc593 (prCons pc830 prNil)))) (by decide +kernel)
private theorem pc1660 : Nat.Prime 3335258831 :=
  lower_lucas _ 32 7 [2, 5, 421, 792223]
    (prCons pc0 (prCons pc2 (prCons pc81 (prCons pc1170 prNil)))) (by decide +kernel)
private theorem pc1661 : Nat.Prime 3497974937 :=
  lower_lucas _ 32 3 [2, 19, 23012993]
    (prCons pc0 (prCons pc7 (prCons pc1406 prNil))) (by decide +kernel)
private theorem pc1662 : Nat.Prime 3512439559 :=
  lower_lucas _ 32 6 [2, 3, 241, 269897]
    (prCons pc0 (prCons pc1 (prCons pc52 (prCons pc1056 prNil)))) (by decide +kernel)
private theorem pc1663 : Nat.Prime 3698240239 :=
  lower_lucas _ 32 3 [2, 3, 7, 11, 571, 4673]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc104 (prCons pc430 prNil)))))) (by decide +kernel)
private theorem pc1664 : Nat.Prime 3743610467 :=
  lower_lucas _ 32 2 [2, 1871805233]
    (prCons pc0 (prCons pc1645 prNil)) (by decide +kernel)
private theorem pc1665 : Nat.Prime 4024069601 :=
  lower_lucas _ 32 3 [2, 5, 5030087]
    (prCons pc0 (prCons pc2 (prCons pc1317 prNil))) (by decide +kernel)
private theorem pc1666 : Nat.Prime 4129316239 :=
  lower_lucas _ 32 3 [2, 3, 131, 1627, 3229]
    (prCons pc0 (prCons pc1 (prCons pc31 (prCons pc239 (prCons pc356 prNil))))) (by decide +kernel)
private theorem pc1667 : Nat.Prime 4191864893 :=
  lower_lucas _ 32 2 [2, 19, 55156117]
    (prCons pc0 (prCons pc7 (prCons pc1459 prNil))) (by decide +kernel)
private theorem pc1668 : Nat.Prime 4354866653 :=
  lower_lucas _ 33 2 [2, 19, 57300877]
    (prCons pc0 (prCons pc7 (prCons pc1463 prNil))) (by decide +kernel)
private theorem pc1669 : Nat.Prime 4394551181 :=
  lower_lucas _ 33 2 [2, 5, 53, 4145803]
    (prCons pc0 (prCons pc2 (prCons pc15 (prCons pc1303 prNil)))) (by decide +kernel)
private theorem pc1670 : Nat.Prime 4474663657 :=
  lower_lucas _ 33 5 [2, 3, 186444319]
    (prCons pc0 (prCons pc1 (prCons pc1522 prNil))) (by decide +kernel)
private theorem pc1671 : Nat.Prime 4626513293 :=
  lower_lucas _ 33 2 [2, 83, 13935281]
    (prCons pc0 (prCons pc22 (prCons pc1378 prNil))) (by decide +kernel)
private theorem pc1672 : Nat.Prime 4830094271 :=
  lower_lucas _ 33 7 [2, 5, 1409, 342803]
    (prCons pc0 (prCons pc2 (prCons pc209 (prCons pc1089 prNil)))) (by decide +kernel)
private theorem pc1673 : Nat.Prime 4961054419 :=
  lower_lucas _ 33 2 [2, 3, 29, 1721, 16567]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc247 (prCons pc678 prNil))))) (by decide +kernel)
private theorem pc1674 : Nat.Prime 5111893169 :=
  lower_lucas _ 33 3 [2, 319493323]
    (prCons pc0 (prCons pc1558 prNil)) (by decide +kernel)
private theorem pc1675 : Nat.Prime 5186666209 :=
  lower_lucas _ 33 11 [2, 3, 19, 2843567]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc1272 prNil)))) (by decide +kernel)
private theorem pc1676 : Nat.Prime 5238517553 :=
  lower_lucas _ 33 3 [2, 327407347]
    (prCons pc0 (prCons pc1559 prNil)) (by decide +kernel)
private theorem pc1677 : Nat.Prime 5538255683 :=
  lower_lucas _ 33 2 [2, 17, 37, 4402429]
    (prCons pc0 (prCons pc6 (prCons pc11 (prCons pc1309 prNil)))) (by decide +kernel)
private theorem pc1678 : Nat.Prime 5653924637 :=
  lower_lucas _ 33 2 [2, 1413481159]
    (prCons pc0 (prCons pc1630 prNil)) (by decide +kernel)
private theorem pc1679 : Nat.Prime 5671166723 :=
  lower_lucas _ 33 2 [2, 13, 31, 7036187]
    (prCons pc0 (prCons pc5 (prCons pc10 (prCons pc1338 prNil)))) (by decide +kernel)
private theorem pc1680 : Nat.Prime 5855935997 :=
  lower_lucas _ 33 2 [2, 1463983999]
    (prCons pc0 (prCons pc1635 prNil)) (by decide +kernel)
private theorem pc1681 : Nat.Prime 5894097019 :=
  lower_lucas _ 33 3 [2, 3, 982349503]
    (prCons pc0 (prCons pc1 (prCons pc1615 prNil))) (by decide +kernel)
private theorem pc1682 : Nat.Prime 6235362173 :=
  lower_lucas _ 33 2 [2, 13, 61, 1965751]
    (prCons pc0 (prCons pc5 (prCons pc17 (prCons pc1239 prNil)))) (by decide +kernel)
private theorem pc1683 : Nat.Prime 6277451057 :=
  lower_lucas _ 33 3 [2, 149, 1021, 2579]
    (prCons pc0 (prCons pc34 (prCons pc166 (prCons pc312 prNil)))) (by decide +kernel)
private theorem pc1684 : Nat.Prime 6453827563 :=
  lower_lucas _ 33 2 [2, 3, 7, 13, 29, 197, 2069]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc9 (prCons pc44 (prCons pc282 prNil))))))) (by decide +kernel)
private theorem pc1685 : Nat.Prime 6559840127 :=
  lower_lucas _ 33 7 [2, 7, 31, 1489, 10151]
    (prCons pc0 (prCons pc3 (prCons pc10 (prCons pc222 (prCons pc582 prNil))))) (by decide +kernel)
private theorem pc1686 : Nat.Prime 6718956731 :=
  lower_lucas _ 33 2 [2, 5, 671895673]
    (prCons pc0 (prCons pc2 (prCons pc1596 prNil))) (by decide +kernel)
private theorem pc1687 : Nat.Prime 6991334657 :=
  lower_lucas _ 33 3 [2, 23, 1187387]
    (prCons pc0 (prCons pc8 (prCons pc1205 prNil))) (by decide +kernel)
private theorem pc1688 : Nat.Prime 7056623773 :=
  lower_lucas _ 33 2 [2, 3, 11, 17, 12941]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc6 (prCons pc632 prNil))))) (by decide +kernel)
private theorem pc1689 : Nat.Prime 7787414003 :=
  lower_lucas _ 33 2 [2, 54011, 72091]
    (prCons pc0 (prCons pc845 (prCons pc883 prNil))) (by decide +kernel)
private theorem pc1690 : Nat.Prime 8098454719 :=
  lower_lucas _ 33 6 [2, 3, 449914151]
    (prCons pc0 (prCons pc1 (prCons pc1572 prNil))) (by decide +kernel)
private theorem pc1691 : Nat.Prime 8248857907 :=
  lower_lucas _ 33 3 [2, 3, 1374809651]
    (prCons pc0 (prCons pc1 (prCons pc1627 prNil))) (by decide +kernel)
private theorem pc1692 : Nat.Prime 8384473597 :=
  lower_lucas _ 33 2 [2, 3, 19, 41, 896927]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc12 (prCons pc1182 prNil))))) (by decide +kernel)
private theorem pc1693 : Nat.Prime 8789102363 :=
  lower_lucas _ 34 2 [2, 4394551181]
    (prCons pc0 (prCons pc1669 prNil)) (by decide +kernel)
private theorem pc1694 : Nat.Prime 8899478111 :=
  lower_lucas _ 34 17 [2, 5, 173, 491, 10477]
    (prCons pc0 (prCons pc2 (prCons pc39 (prCons pc93 (prCons pc586 prNil))))) (by decide +kernel)
private theorem pc1695 : Nat.Prime 9331977103 :=
  lower_lucas _ 34 6 [2, 3, 7, 761, 291971]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc133 (prCons pc1068 prNil))))) (by decide +kernel)
private theorem pc1696 : Nat.Prime 10560946343 :=
  lower_lucas _ 34 5 [2, 47, 151, 744043]
    (prCons pc0 (prCons pc14 (prCons pc35 (prCons pc1165 prNil)))) (by decide +kernel)
private theorem pc1697 : Nat.Prime 10733502223 :=
  lower_lucas _ 34 5 [2, 3, 596305679]
    (prCons pc0 (prCons pc1 (prCons pc1590 prNil))) (by decide +kernel)
private theorem pc1698 : Nat.Prime 10808010137 :=
  lower_lucas _ 34 3 [2, 7, 11, 17545471]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc1391 prNil)))) (by decide +kernel)
private theorem pc1699 : Nat.Prime 10951173133 :=
  lower_lucas _ 34 2 [2, 3, 3301, 276461]
    (prCons pc0 (prCons pc1 (prCons pc359 (prCons pc1060 prNil)))) (by decide +kernel)
private theorem pc1700 : Nat.Prime 13084143899 :=
  lower_lucas _ 34 2 [2, 7, 31, 5197, 5801]
    (prCons pc0 (prCons pc3 (prCons pc10 (prCons pc444 (prCons pc467 prNil))))) (by decide +kernel)
private theorem pc1701 : Nat.Prime 13096088153 :=
  lower_lucas _ 34 3 [2, 7, 233858717]
    (prCons pc0 (prCons pc3 (prCons pc1539 prNil))) (by decide +kernel)
private theorem pc1702 : Nat.Prime 13151685997 :=
  lower_lucas _ 34 2 [2, 3, 17, 137, 9227]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc32 (prCons pc567 prNil))))) (by decide +kernel)
private theorem pc1703 : Nat.Prime 13212958621 :=
  lower_lucas _ 34 2 [2, 3, 5, 17, 761993]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc1168 prNil))))) (by decide +kernel)
private theorem pc1704 : Nat.Prime 13374680471 :=
  lower_lucas _ 34 11 [2, 5, 17, 3391, 23201]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc367 (prCons pc728 prNil))))) (by decide +kernel)
private theorem pc1705 : Nat.Prime 13547779967 :=
  lower_lucas _ 34 5 [2, 7, 967698569]
    (prCons pc0 (prCons pc3 (prCons pc1612 prNil))) (by decide +kernel)
private theorem pc1706 : Nat.Prime 14095915133 :=
  lower_lucas _ 34 2 [2, 13, 271075291]
    (prCons pc0 (prCons pc5 (prCons pc1548 prNil))) (by decide +kernel)
private theorem pc1707 : Nat.Prime 14426794861 :=
  lower_lucas _ 34 2 [2, 3, 5, 1091, 220391]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc176 (prCons pc1035 prNil))))) (by decide +kernel)
private theorem pc1708 : Nat.Prime 16050453703 :=
  lower_lucas _ 34 3 [2, 3, 37, 1051, 68791]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc171 (prCons pc877 prNil))))) (by decide +kernel)
private theorem pc1709 : Nat.Prime 16315967389 :=
  lower_lucas _ 34 2 [2, 3, 7, 194237707]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1526 prNil)))) (by decide +kernel)
private theorem pc1710 : Nat.Prime 16952581117 :=
  lower_lucas _ 34 6 [2, 3, 37, 137, 92899]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc32 (prCons pc912 prNil))))) (by decide +kernel)
private theorem pc1711 : Nat.Prime 17617854971 :=
  lower_lucas _ 35 2 [2, 5, 17, 103634441]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc1488 prNil)))) (by decide +kernel)
private theorem pc1712 : Nat.Prime 17769993431 :=
  lower_lucas _ 35 7 [2, 5, 7, 23, 479881]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc8 (prCons pc1130 prNil))))) (by decide +kernel)
private theorem pc1713 : Nat.Prime 18243138913 :=
  lower_lucas _ 35 11 [2, 3, 31, 401, 15287]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc78 (prCons pc663 prNil))))) (by decide +kernel)
private theorem pc1714 : Nat.Prime 21037488139 :=
  lower_lucas _ 35 2 [2, 3, 397, 887, 3319]
    (prCons pc0 (prCons pc1 (prCons pc77 (prCons pc150 (prCons pc361 prNil))))) (by decide +kernel)
private theorem pc1715 : Nat.Prime 21217646893 :=
  lower_lucas _ 35 15 [2, 3, 13, 17, 37, 216233]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 (prCons pc11 (prCons pc1030 prNil)))))) (by decide +kernel)
private theorem pc1716 : Nat.Prime 21241056803 :=
  lower_lucas _ 35 2 [2, 7, 19, 113, 706669]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc29 (prCons pc1162 prNil))))) (by decide +kernel)
private theorem pc1717 : Nat.Prime 21604554943 :=
  lower_lucas _ 35 3 [2, 3, 181, 19893697]
    (prCons pc0 (prCons pc1 (prCons pc41 (prCons pc1399 prNil)))) (by decide +kernel)
private theorem pc1718 : Nat.Prime 22879033649 :=
  lower_lucas _ 35 3 [2, 1429939603]
    (prCons pc0 (prCons pc1632 prNil)) (by decide +kernel)
private theorem pc1719 : Nat.Prime 22911012413 :=
  lower_lucas _ 35 2 [2, 281, 20383463]
    (prCons pc0 (prCons pc59 (prCons pc1400 prNil))) (by decide +kernel)
private theorem pc1720 : Nat.Prime 24334775317 :=
  lower_lucas _ 35 5 [2, 3, 20887, 32363]
    (prCons pc0 (prCons pc1 (prCons pc713 (prCons pc774 prNil)))) (by decide +kernel)
private theorem pc1721 : Nat.Prime 24960929687 :=
  lower_lucas _ 35 5 [2, 7, 11, 809, 200351]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc138 (prCons pc1017 prNil))))) (by decide +kernel)
private theorem pc1722 : Nat.Prime 25815310253 :=
  lower_lucas _ 35 2 [2, 6453827563]
    (prCons pc0 (prCons pc1684 prNil)) (by decide +kernel)
private theorem pc1723 : Nat.Prime 26348640349 :=
  lower_lucas _ 35 2 [2, 3, 40387, 54367]
    (prCons pc0 (prCons pc1 (prCons pc804 (prCons pc847 prNil)))) (by decide +kernel)
private theorem pc1724 : Nat.Prime 27949430849 :=
  lower_lucas _ 35 3 [2, 113, 1723, 2243]
    (prCons pc0 (prCons pc29 (prCons pc248 (prCons pc293 prNil)))) (by decide +kernel)
private theorem pc1725 : Nat.Prime 28042857107 :=
  lower_lucas _ 35 2 [2, 11, 1447, 880909]
    (prCons pc0 (prCons pc4 (prCons pc214 (prCons pc1181 prNil)))) (by decide +kernel)
private theorem pc1726 : Nat.Prime 28326452743 :=
  lower_lucas _ 35 3 [2, 3, 7, 17, 97, 136333]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 (prCons pc24 (prCons pc963 prNil)))))) (by decide +kernel)
private theorem pc1727 : Nat.Prime 28433993347 :=
  lower_lucas _ 35 2 [2, 3, 11, 761, 188707]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc133 (prCons pc1009 prNil))))) (by decide +kernel)
private theorem pc1728 : Nat.Prime 28454843743 :=
  lower_lucas _ 35 6 [2, 3, 13, 364805689]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1563 prNil)))) (by decide +kernel)
private theorem pc1729 : Nat.Prime 29124324301 :=
  lower_lucas _ 35 10 [2, 3, 5, 37, 233, 11261]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 (prCons pc50 (prCons pc602 prNil)))))) (by decide +kernel)
private theorem pc1730 : Nat.Prime 30753530333 :=
  lower_lucas _ 35 2 [2, 7, 17, 9229751]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc1350 prNil)))) (by decide +kernel)
private theorem pc1731 : Nat.Prime 31732538003 :=
  lower_lucas _ 35 2 [2, 11, 1442388091]
    (prCons pc0 (prCons pc4 (prCons pc1633 prNil))) (by decide +kernel)
private theorem pc1732 : Nat.Prime 32179362071 :=
  lower_lucas _ 35 37 [2, 5, 3217936207]
    (prCons pc0 (prCons pc2 (prCons pc1659 prNil))) (by decide +kernel)
private theorem pc1733 : Nat.Prime 33251275429 :=
  lower_lucas _ 35 2 [2, 3, 7, 31, 12769307]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 (prCons pc1369 prNil))))) (by decide +kernel)
private theorem pc1734 : Nat.Prime 33643925197 :=
  lower_lucas _ 35 5 [2, 3, 7, 400522919]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1566 prNil)))) (by decide +kernel)
private theorem pc1735 : Nat.Prime 34051446673 :=
  lower_lucas _ 35 5 [2, 3, 757, 937127]
    (prCons pc0 (prCons pc1 (prCons pc132 (prCons pc1186 prNil)))) (by decide +kernel)
private theorem pc1736 : Nat.Prime 35397045653 :=
  lower_lucas _ 36 2 [2, 17, 137, 3799597]
    (prCons pc0 (prCons pc6 (prCons pc32 (prCons pc1292 prNil)))) (by decide +kernel)
private theorem pc1737 : Nat.Prime 35420962571 :=
  lower_lucas _ 36 2 [2, 5, 7, 506013751]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc1579 prNil)))) (by decide +kernel)
private theorem pc1738 : Nat.Prime 36779285813 :=
  lower_lucas _ 36 2 [2, 47, 4969, 39371]
    (prCons pc0 (prCons pc14 (prCons pc438 (prCons pc803 prNil)))) (by decide +kernel)
private theorem pc1739 : Nat.Prime 37696473391 :=
  lower_lucas _ 36 3 [2, 3, 5, 347, 433, 8363]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc68 (prCons pc83 (prCons pc545 prNil)))))) (by decide +kernel)
private theorem pc1740 : Nat.Prime 38688935447 :=
  lower_lucas _ 36 5 [2, 7, 1621, 1704809]
    (prCons pc0 (prCons pc3 (prCons pc238 (prCons pc1231 prNil)))) (by decide +kernel)
private theorem pc1741 : Nat.Prime 38898225529 :=
  lower_lucas _ 36 13 [2, 3, 41, 43, 919319]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc13 (prCons pc1184 prNil))))) (by decide +kernel)
private theorem pc1742 : Nat.Prime 39554849717 :=
  lower_lucas _ 36 2 [2, 409, 24177781]
    (prCons pc0 (prCons pc79 (prCons pc1409 prNil))) (by decide +kernel)
private theorem pc1743 : Nat.Prime 40140578801 :=
  lower_lucas _ 36 3 [2, 5, 7, 97, 147793]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc24 (prCons pc972 prNil))))) (by decide +kernel)
private theorem pc1744 : Nat.Prime 40463595101 :=
  lower_lucas _ 36 2 [2, 5, 19, 1279, 16651]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc197 (prCons pc680 prNil))))) (by decide +kernel)
private theorem pc1745 : Nat.Prime 47422590121 :=
  lower_lucas _ 36 43 [2, 3, 5, 131729417]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1500 prNil)))) (by decide +kernel)
private theorem pc1746 : Nat.Prime 48204751811 :=
  lower_lucas _ 36 2 [2, 5, 37, 130283113]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc1499 prNil)))) (by decide +kernel)
private theorem pc1747 : Nat.Prime 48994963547 :=
  lower_lucas _ 36 2 [2, 1733, 14135881]
    (prCons pc0 (prCons pc249 (prCons pc1381 prNil))) (by decide +kernel)
private theorem pc1748 : Nat.Prime 51539697389 :=
  lower_lucas _ 36 2 [2, 19, 678153913]
    (prCons pc0 (prCons pc7 (prCons pc1599 prNil))) (by decide +kernel)
private theorem pc1749 : Nat.Prime 52320189529 :=
  lower_lucas _ 36 7 [2, 3, 257, 2827507]
    (prCons pc0 (prCons pc1 (prCons pc54 (prCons pc1271 prNil)))) (by decide +kernel)
private theorem pc1750 : Nat.Prime 53396868667 :=
  lower_lucas _ 36 2 [2, 3, 8899478111]
    (prCons pc0 (prCons pc1 (prCons pc1694 prNil))) (by decide +kernel)
private theorem pc1751 : Nat.Prime 54960791969 :=
  lower_lucas _ 36 3 [2, 137, 757, 16561]
    (prCons pc0 (prCons pc32 (prCons pc132 (prCons pc677 prNil)))) (by decide +kernel)
private theorem pc1752 : Nat.Prime 57581783057 :=
  lower_lucas _ 36 3 [2, 7, 4027, 127669]
    (prCons pc0 (prCons pc3 (prCons pc396 (prCons pc954 prNil)))) (by decide +kernel)
private theorem pc1753 : Nat.Prime 60617998277 :=
  lower_lucas _ 36 2 [2, 11, 1377681779]
    (prCons pc0 (prCons pc4 (prCons pc1628 prNil))) (by decide +kernel)
private theorem pc1754 : Nat.Prime 67026366653 :=
  lower_lucas _ 36 2 [2, 7, 19, 1847, 68213]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc260 (prCons pc876 prNil))))) (by decide +kernel)
private theorem pc1755 : Nat.Prime 68499801113 :=
  lower_lucas _ 36 3 [2, 37, 231418247]
    (prCons pc0 (prCons pc11 (prCons pc1538 prNil))) (by decide +kernel)
private theorem pc1756 : Nat.Prime 69591296011 :=
  lower_lucas _ 37 2 [2, 3, 5, 19, 151, 179, 4517]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc35 (prCons pc40 (prCons pc422 prNil))))))) (by decide +kernel)
private theorem pc1757 : Nat.Prime 72615674311 :=
  lower_lucas _ 37 6 [2, 3, 5, 1021, 2370737]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc166 (prCons pc1254 prNil))))) (by decide +kernel)
private theorem pc1758 : Nat.Prime 75166416671 :=
  lower_lucas _ 37 11 [2, 5, 181, 41528407]
    (prCons pc0 (prCons pc2 (prCons pc41 (prCons pc1446 prNil)))) (by decide +kernel)
private theorem pc1759 : Nat.Prime 77482857779 :=
  lower_lucas _ 37 2 [2, 29, 2677, 499033]
    (prCons pc0 (prCons pc9 (prCons pc319 (prCons pc1138 prNil)))) (by decide +kernel)
private theorem pc1760 : Nat.Prime 80977959061 :=
  lower_lucas _ 37 10 [2, 3, 5, 53, 25464767]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 (prCons pc1413 prNil))))) (by decide +kernel)
private theorem pc1761 : Nat.Prime 82068430943 :=
  lower_lucas _ 37 5 [2, 79, 519420449]
    (prCons pc0 (prCons pc21 (prCons pc1580 prNil))) (by decide +kernel)
private theorem pc1762 : Nat.Prime 82179395567 :=
  lower_lucas _ 37 5 [2, 47, 61, 14331949]
    (prCons pc0 (prCons pc14 (prCons pc17 (prCons pc1384 prNil)))) (by decide +kernel)
private theorem pc1763 : Nat.Prime 84550303337 :=
  lower_lucas _ 37 3 [2, 827, 12779671]
    (prCons pc0 (prCons pc142 (prCons pc1370 prNil))) (by decide +kernel)
private theorem pc1764 : Nat.Prime 86185173601 :=
  lower_lucas _ 37 13 [2, 3, 5, 431, 27773]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc82 (prCons pc756 prNil))))) (by decide +kernel)
private theorem pc1765 : Nat.Prime 88640296447 :=
  lower_lucas _ 37 5 [2, 3, 13, 521, 2181217]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc97 (prCons pc1248 prNil))))) (by decide +kernel)
private theorem pc1766 : Nat.Prime 89665517101 :=
  lower_lucas _ 37 2 [2, 3, 5, 67, 4460971]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc18 (prCons pc1310 prNil))))) (by decide +kernel)
private theorem pc1767 : Nat.Prime 90038643571 :=
  lower_lucas _ 37 3 [2, 3, 5, 5167, 193619]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc443 (prCons pc1012 prNil))))) (by decide +kernel)
private theorem pc1768 : Nat.Prime 92353172759 :=
  lower_lucas _ 37 7 [2, 7, 11, 17, 2777, 12703]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc6 (prCons pc329 (prCons pc629 prNil)))))) (by decide +kernel)
private theorem pc1769 : Nat.Prime 97934706907 :=
  lower_lucas _ 37 2 [2, 3, 1669, 9779779]
    (prCons pc0 (prCons pc1 (prCons pc242 (prCons pc1353 prNil)))) (by decide +kernel)
private theorem pc1770 : Nat.Prime 99239067217 :=
  lower_lucas _ 37 7 [2, 3, 8887, 25849]
    (prCons pc0 (prCons pc1 (prCons pc558 (prCons pc743 prNil)))) (by decide +kernel)
private theorem pc1771 : Nat.Prime 99245322167 :=
  lower_lucas _ 37 5 [2, 239, 207626197]
    (prCons pc0 (prCons pc51 (prCons pc1530 prNil))) (by decide +kernel)
private theorem pc1772 : Nat.Prime 101584827167 :=
  lower_lucas _ 37 5 [2, 10513, 4831391]
    (prCons pc0 (prCons pc588 (prCons pc1315 prNil))) (by decide +kernel)
private theorem pc1773 : Nat.Prime 111799517761 :=
  lower_lucas _ 37 23 [2, 3, 5, 7, 293, 701]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc61 (prCons pc124 prNil)))))) (by decide +kernel)
private theorem pc1774 : Nat.Prime 112414217131 :=
  lower_lucas _ 37 2 [2, 3, 5, 20443, 61099]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc712 (prCons pc862 prNil))))) (by decide +kernel)
private theorem pc1775 : Nat.Prime 123117991231 :=
  lower_lucas _ 37 3 [2, 3, 5, 13, 315687157]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc1556 prNil))))) (by decide +kernel)
private theorem pc1776 : Nat.Prime 133059410851 :=
  lower_lucas _ 37 2 [2, 3, 5, 269, 1801, 1831]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc56 (prCons pc257 (prCons pc259 prNil)))))) (by decide +kernel)
private theorem pc1777 : Nat.Prime 134996979809 :=
  lower_lucas _ 37 3 [2, 73, 57789803]
    (prCons pc0 (prCons pc20 (prCons pc1465 prNil))) (by decide +kernel)
private theorem pc1778 : Nat.Prime 148175520401 :=
  lower_lucas _ 38 3 [2, 5, 19, 19496779]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc1397 prNil)))) (by decide +kernel)
private theorem pc1779 : Nat.Prime 155666584573 :=
  lower_lucas _ 38 6 [2, 3, 17, 89, 269, 31873]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc23 (prCons pc56 (prCons pc773 prNil)))))) (by decide +kernel)
private theorem pc1780 : Nat.Prime 164434676311 :=
  lower_lucas _ 38 3 [2, 3, 5, 1827051959]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1643 prNil)))) (by decide +kernel)
private theorem pc1781 : Nat.Prime 174948331823 :=
  lower_lucas _ 38 5 [2, 11, 19, 149, 255361]
    (prCons pc0 (prCons pc4 (prCons pc7 (prCons pc34 (prCons pc1051 prNil))))) (by decide +kernel)
private theorem pc1782 : Nat.Prime 182574282617 :=
  lower_lucas _ 38 3 [2, 11, 83, 24996479]
    (prCons pc0 (prCons pc4 (prCons pc22 (prCons pc1411 prNil)))) (by decide +kernel)
private theorem pc1783 : Nat.Prime 184898753231 :=
  lower_lucas _ 38 22 [2, 5, 6841, 2702803]
    (prCons pc0 (prCons pc2 (prCons pc507 (prCons pc1266 prNil)))) (by decide +kernel)
private theorem pc1784 : Nat.Prime 209901586357 :=
  lower_lucas _ 38 2 [2, 3, 7, 11, 3605813]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc1288 prNil))))) (by decide +kernel)
private theorem pc1785 : Nat.Prime 211233355079 :=
  lower_lucas _ 38 13 [2, 619, 1873, 91097]
    (prCons pc0 (prCons pc113 (prCons pc262 (prCons pc909 prNil)))) (by decide +kernel)
private theorem pc1786 : Nat.Prime 212727412283 :=
  lower_lucas _ 38 2 [2, 7, 11, 97, 139, 102451]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc24 (prCons pc33 (prCons pc923 prNil)))))) (by decide +kernel)
private theorem pc1787 : Nat.Prime 218722323719 :=
  lower_lucas _ 38 7 [2, 103, 1061758853]
    (prCons pc0 (prCons pc26 (prCons pc1618 prNil))) (by decide +kernel)
private theorem pc1788 : Nat.Prime 239695482563 :=
  lower_lucas _ 38 2 [2, 41, 2923115641]
    (prCons pc0 (prCons pc12 (prCons pc1657 prNil))) (by decide +kernel)
private theorem pc1789 : Nat.Prime 241624306277 :=
  lower_lucas _ 38 2 [2, 228713, 264113]
    (prCons pc0 (prCons pc1039 (prCons pc1055 prNil))) (by decide +kernel)
private theorem pc1790 : Nat.Prime 265670716967 :=
  lower_lucas _ 38 5 [2, 19, 6991334657]
    (prCons pc0 (prCons pc7 (prCons pc1687 prNil))) (by decide +kernel)
private theorem pc1791 : Nat.Prime 267493609421 :=
  lower_lucas _ 38 10 [2, 5, 13374680471]
    (prCons pc0 (prCons pc2 (prCons pc1704 prNil))) (by decide +kernel)
private theorem pc1792 : Nat.Prime 272119183337 :=
  lower_lucas _ 38 3 [2, 7, 11, 13, 211, 161047]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc46 (prCons pc986 prNil)))))) (by decide +kernel)
private theorem pc1793 : Nat.Prime 299168043319 :=
  lower_lucas _ 39 19 [2, 3, 59, 4051, 69539]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc397 (prCons pc879 prNil))))) (by decide +kernel)
private theorem pc1794 : Nat.Prime 320270178649 :=
  lower_lucas _ 39 13 [2, 3, 7, 19, 23, 4362403]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc8 (prCons pc1308 prNil)))))) (by decide +kernel)
private theorem pc1795 : Nat.Prime 353827877723 :=
  lower_lucas _ 39 2 [2, 11, 739, 21763309]
    (prCons pc0 (prCons pc4 (prCons pc129 (prCons pc1404 prNil)))) (by decide +kernel)
private theorem pc1796 : Nat.Prime 357932922059 :=
  lower_lucas _ 39 2 [2, 1997, 89617657]
    (prCons pc0 (prCons pc274 (prCons pc1481 prNil))) (by decide +kernel)
private theorem pc1797 : Nat.Prime 364264543421 :=
  lower_lucas _ 39 2 [2, 5, 37, 439, 1121297]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc84 (prCons pc1198 prNil))))) (by decide +kernel)
private theorem pc1798 : Nat.Prime 374531865557 :=
  lower_lucas _ 39 2 [2, 205111, 456499]
    (prCons pc0 (prCons pc1021 (prCons pc1126 prNil))) (by decide +kernel)
private theorem pc1799 : Nat.Prime 376964733911 :=
  lower_lucas _ 39 17 [2, 5, 37696473391]
    (prCons pc0 (prCons pc2 (prCons pc1739 prNil))) (by decide +kernel)
private theorem pc1800 : Nat.Prime 465989188817 :=
  lower_lucas _ 39 3 [2, 29124324301]
    (prCons pc0 (prCons pc1729 prNil)) (by decide +kernel)
private theorem pc1801 : Nat.Prime 479002122821 :=
  lower_lucas _ 39 2 [2, 5, 13, 17, 29, 137, 27277]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc6 (prCons pc9 (prCons pc32 (prCons pc753 prNil))))))) (by decide +kernel)
private theorem pc1802 : Nat.Prime 482469699949 :=
  lower_lucas _ 39 6 [2, 3, 23, 31, 577, 97729]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc10 (prCons pc105 (prCons pc919 prNil)))))) (by decide +kernel)
private theorem pc1803 : Nat.Prime 485867754367 :=
  lower_lucas _ 39 7 [2, 3, 80977959061]
    (prCons pc0 (prCons pc1 (prCons pc1760 prNil))) (by decide +kernel)
private theorem pc1804 : Nat.Prime 494170555871 :=
  lower_lucas _ 39 11 [2, 5, 107, 1489, 310169]
    (prCons pc0 (prCons pc2 (prCons pc27 (prCons pc222 (prCons pc1079 prNil))))) (by decide +kernel)
private theorem pc1805 : Nat.Prime 495906809063 :=
  lower_lucas _ 39 5 [2, 7, 2477, 14300329]
    (prCons pc0 (prCons pc3 (prCons pc309 (prCons pc1383 prNil)))) (by decide +kernel)
private theorem pc1806 : Nat.Prime 537452589389 :=
  lower_lucas _ 39 2 [2, 11, 13, 939602429]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc1611 prNil)))) (by decide +kernel)
private theorem pc1807 : Nat.Prime 549054668693 :=
  lower_lucas _ 39 2 [2, 20939, 6555407]
    (prCons pc0 (prCons pc715 (prCons pc1335 prNil))) (by decide +kernel)
private theorem pc1808 : Nat.Prime 557757699607 :=
  lower_lucas _ 40 3 [2, 3, 47, 61, 1200889]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc17 (prCons pc1208 prNil))))) (by decide +kernel)
private theorem pc1809 : Nat.Prime 587430094039 :=
  lower_lucas _ 40 3 [2, 3, 17, 3533, 1630093]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc377 (prCons pc1227 prNil))))) (by decide +kernel)
private theorem pc1810 : Nat.Prime 618624644503 :=
  lower_lucas _ 40 5 [2, 3, 23, 71, 63137849]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc19 (prCons pc1468 prNil))))) (by decide +kernel)
private theorem pc1811 : Nat.Prime 619862862233 :=
  lower_lucas _ 40 3 [2, 77482857779]
    (prCons pc0 (prCons pc1759 prNil)) (by decide +kernel)
private theorem pc1812 : Nat.Prime 641234910991 :=
  lower_lucas _ 40 3 [2, 3, 5, 37, 113, 5112293]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 (prCons pc29 (prCons pc1319 prNil)))))) (by decide +kernel)
private theorem pc1813 : Nat.Prime 683669222261 :=
  lower_lucas _ 40 2 [2, 5, 158507, 215659]
    (prCons pc0 (prCons pc2 (prCons pc983 (prCons pc1029 prNil)))) (by decide +kernel)
private theorem pc1814 : Nat.Prime 689813154343 :=
  lower_lucas _ 40 10 [2, 3, 13, 37, 8852611]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc11 (prCons pc1347 prNil))))) (by decide +kernel)
private theorem pc1815 : Nat.Prime 702592076569 :=
  lower_lucas _ 40 7 [2, 3, 67, 293, 1491247]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc61 (prCons pc1218 prNil))))) (by decide +kernel)
private theorem pc1816 : Nat.Prime 703391504113 :=
  lower_lucas _ 40 5 [2, 3, 11, 191, 1223, 1901]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc42 (prCons pc191 (prCons pc265 prNil)))))) (by decide +kernel)
private theorem pc1817 : Nat.Prime 713522780587 :=
  lower_lucas _ 40 2 [2, 3, 7, 11, 101, 2083, 2447]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc25 (prCons pc284 (prCons pc307 prNil))))))) (by decide +kernel)
private theorem pc1818 : Nat.Prime 715865844119 :=
  lower_lucas _ 40 17 [2, 357932922059]
    (prCons pc0 (prCons pc1796 prNil)) (by decide +kernel)
private theorem pc1819 : Nat.Prime 731216584849 :=
  lower_lucas _ 40 23 [2, 3, 9151, 1664701]
    (prCons pc0 (prCons pc1 (prCons pc564 (prCons pc1230 prNil)))) (by decide +kernel)
private theorem pc1820 : Nat.Prime 747521292209 :=
  lower_lucas _ 40 3 [2, 24083, 1939961]
    (prCons pc0 (prCons pc733 (prCons pc1237 prNil))) (by decide +kernel)
private theorem pc1821 : Nat.Prime 793212222589 :=
  lower_lucas _ 40 6 [2, 3, 16007, 4129507]
    (prCons pc0 (prCons pc1 (prCons pc668 (prCons pc1302 prNil)))) (by decide +kernel)
private theorem pc1822 : Nat.Prime 841387357823 :=
  lower_lucas _ 40 5 [2, 11, 67, 22013, 25931]
    (prCons pc0 (prCons pc4 (prCons pc18 (prCons pc720 (prCons pc745 prNil))))) (by decide +kernel)
private theorem pc1823 : Nat.Prime 864711282389 :=
  lower_lucas _ 40 2 [2, 2083, 103781959]
    (prCons pc0 (prCons pc284 (prCons pc1489 prNil))) (by decide +kernel)
private theorem pc1824 : Nat.Prime 872805269251 :=
  lower_lucas _ 40 3 [2, 3, 5, 617, 628709]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc112 (prCons pc1154 prNil))))) (by decide +kernel)
private theorem pc1825 : Nat.Prime 999999000001 :=
  lower_lucas _ 40 31 [2, 3, 5, 7, 11, 13, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc11 prNil))))))) (by decide +kernel)
private theorem pc1826 : Nat.Prime 1017433099051 :=
  lower_lucas _ 40 13 [2, 3, 5, 31, 218802817]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc1533 prNil))))) (by decide +kernel)
private theorem pc1827 : Nat.Prime 1023116105863 :=
  lower_lucas _ 40 3 [2, 3, 19, 269, 1123, 3301]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc56 (prCons pc182 (prCons pc359 prNil)))))) (by decide +kernel)
private theorem pc1828 : Nat.Prime 1065865630259 :=
  lower_lucas _ 40 2 [2, 11, 13, 211, 17662573]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc46 (prCons pc1392 prNil))))) (by decide +kernel)
private theorem pc1829 : Nat.Prime 1106382040069 :=
  lower_lucas _ 41 2 [2, 3, 31, 131, 587, 38677]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc31 (prCons pc106 (prCons pc798 prNil)))))) (by decide +kernel)
private theorem pc1830 : Nat.Prime 1165881349837 :=
  lower_lucas _ 41 2 [2, 3, 7, 4626513293]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1671 prNil)))) (by decide +kernel)
private theorem pc1831 : Nat.Prime 1177504311757 :=
  lower_lucas _ 41 2 [2, 3, 1741, 56361493]
    (prCons pc0 (prCons pc1 (prCons pc250 (prCons pc1461 prNil)))) (by decide +kernel)
private theorem pc1832 : Nat.Prime 1219658124859 :=
  lower_lucas _ 41 2 [2, 3, 73, 17713, 157207]
    (prCons pc0 (prCons pc1 (prCons pc20 (prCons pc688 (prCons pc982 prNil))))) (by decide +kernel)
private theorem pc1833 : Nat.Prime 1330899549097 :=
  lower_lucas _ 41 5 [2, 3, 13, 229, 2221, 8387]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc49 (prCons pc291 (prCons pc546 prNil)))))) (by decide +kernel)
private theorem pc1834 : Nat.Prime 1449156836993 :=
  lower_lucas _ 41 3 [2, 59, 239, 673, 1193]
    (prCons pc0 (prCons pc16 (prCons pc51 (prCons pc120 (prCons pc189 prNil))))) (by decide +kernel)
private theorem pc1835 : Nat.Prime 1449745837663 :=
  lower_lucas _ 41 3 [2, 3, 241624306277]
    (prCons pc0 (prCons pc1 (prCons pc1789 prNil))) (by decide +kernel)
private theorem pc1836 : Nat.Prime 1456340304583 :=
  lower_lucas _ 41 5 [2, 3, 269, 300772471]
    (prCons pc0 (prCons pc1 (prCons pc56 (prCons pc1554 prNil)))) (by decide +kernel)
private theorem pc1837 : Nat.Prime 1597491007517 :=
  lower_lucas _ 41 2 [2, 87697, 4554007]
    (prCons pc0 (prCons pc908 (prCons pc1311 prNil))) (by decide +kernel)
private theorem pc1838 : Nat.Prime 1742746606151 :=
  lower_lucas _ 41 22 [2, 5, 11, 8447, 375119]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc548 (prCons pc1103 prNil))))) (by decide +kernel)
private theorem pc1839 : Nat.Prime 1851298956233 :=
  lower_lucas _ 41 3 [2, 11, 21037488139]
    (prCons pc0 (prCons pc4 (prCons pc1714 prNil))) (by decide +kernel)
private theorem pc1840 : Nat.Prime 1927325454853 :=
  lower_lucas _ 41 2 [2, 3, 7, 257, 12753947]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc54 (prCons pc1368 prNil))))) (by decide +kernel)
private theorem pc1841 : Nat.Prime 1932030400141 :=
  lower_lucas _ 41 14 [2, 3, 5, 10733502223]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1697 prNil)))) (by decide +kernel)
private theorem pc1842 : Nat.Prime 2188196620829 :=
  lower_lucas _ 41 2 [2, 17, 32179362071]
    (prCons pc0 (prCons pc6 (prCons pc1732 prNil))) (by decide +kernel)
private theorem pc1843 : Nat.Prime 2361437526521 :=
  lower_lucas _ 42 3 [2, 5, 11503, 5132221]
    (prCons pc0 (prCons pc2 (prCons pc604 (prCons pc1320 prNil)))) (by decide +kernel)
private theorem pc1844 : Nat.Prime 2374201064591 :=
  lower_lucas _ 42 11 [2, 5, 59, 4024069601]
    (prCons pc0 (prCons pc2 (prCons pc16 (prCons pc1665 prNil)))) (by decide +kernel)
private theorem pc1845 : Nat.Prime 2403727048601 :=
  lower_lucas _ 42 6 [2, 5, 307, 39148649]
    (prCons pc0 (prCons pc2 (prCons pc62 (prCons pc1442 prNil)))) (by decide +kernel)
private theorem pc1846 : Nat.Prime 2480395241437 :=
  lower_lucas _ 42 2 [2, 3, 7, 37, 798067967]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc11 (prCons pc1604 prNil))))) (by decide +kernel)
private theorem pc1847 : Nat.Prime 2644894876681 :=
  lower_lucas _ 42 11 [2, 3, 5, 7, 487, 647, 3331]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc92 (prCons pc116 (prCons pc364 prNil))))))) (by decide +kernel)
private theorem pc1848 : Nat.Prime 2675062060037 :=
  lower_lucas _ 42 2 [2, 1033, 647401273]
    (prCons pc0 (prCons pc168 (prCons pc1593 prNil))) (by decide +kernel)
private theorem pc1849 : Nat.Prime 2678605487801 :=
  lower_lucas _ 42 3 [2, 5, 11, 19, 177511]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc7 (prCons pc1001 prNil))))) (by decide +kernel)
private theorem pc1850 : Nat.Prime 2700891067117 :=
  lower_lucas _ 42 5 [2, 3, 11, 37, 239, 241, 9601]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc11 (prCons pc51 (prCons pc52 (prCons pc573 prNil))))))) (by decide +kernel)
private theorem pc1851 : Nat.Prime 2742923134207 :=
  lower_lucas _ 42 3 [2, 3, 31, 1993, 2466449]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc273 (prCons pc1256 prNil))))) (by decide +kernel)
private theorem pc1852 : Nat.Prime 2824677530011 :=
  lower_lucas _ 42 2 [2, 3, 5, 7, 1699, 2638973]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc245 (prCons pc1263 prNil)))))) (by decide +kernel)
private theorem pc1853 : Nat.Prime 3206038237091 :=
  lower_lucas _ 42 2 [2, 5, 13, 23, 199, 443, 12163]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc8 (prCons pc45 (prCons pc85 (prCons pc618 prNil))))))) (by decide +kernel)
private theorem pc1854 : Nat.Prime 3464253939763 :=
  lower_lucas _ 42 2 [2, 3, 7, 11, 191, 13086187]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc42 (prCons pc1373 prNil)))))) (by decide +kernel)
private theorem pc1855 : Nat.Prime 4391951997751 :=
  lower_lucas _ 42 6 [2, 3, 5, 5855935997]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1680 prNil)))) (by decide +kernel)
private theorem pc1856 : Nat.Prime 4584678656861 :=
  lower_lucas _ 43 3 [2, 5, 6977, 32855659]
    (prCons pc0 (prCons pc2 (prCons pc510 (prCons pc1432 prNil)))) (by decide +kernel)
private theorem pc1857 : Nat.Prime 4600171453091 :=
  lower_lucas _ 43 2 [2, 5, 17, 97, 1583, 176227]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc24 (prCons pc233 (prCons pc999 prNil)))))) (by decide +kernel)
private theorem pc1858 : Nat.Prime 5095028569621 :=
  lower_lucas _ 43 2 [2, 3, 5, 11, 65677, 117541]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc872 (prCons pc944 prNil)))))) (by decide +kernel)
private theorem pc1859 : Nat.Prime 5671943379967 :=
  lower_lucas _ 43 5 [2, 3, 53, 281, 1753, 36209]
    (prCons pc0 (prCons pc1 (prCons pc15 (prCons pc59 (prCons pc252 (prCons pc785 prNil)))))) (by decide +kernel)
private theorem pc1860 : Nat.Prime 5722371662951 :=
  lower_lucas _ 43 11 [2, 5, 44741, 2557999]
    (prCons pc0 (prCons pc2 (prCons pc813 (prCons pc1261 prNil)))) (by decide +kernel)
private theorem pc1861 : Nat.Prime 5871438179791 :=
  lower_lucas _ 43 3 [2, 3, 5, 29, 11681, 577757]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc607 (prCons pc1145 prNil)))))) (by decide +kernel)
private theorem pc1862 : Nat.Prime 5873976237947 :=
  lower_lucas _ 43 2 [2, 1699, 1728656927]
    (prCons pc0 (prCons pc245 (prCons pc1639 prNil))) (by decide +kernel)
private theorem pc1863 : Nat.Prime 5913402504551 :=
  lower_lucas _ 43 11 [2, 5, 17, 887, 7843229]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc150 (prCons pc1343 prNil))))) (by decide +kernel)
private theorem pc1864 : Nat.Prime 6126094958527 :=
  lower_lucas _ 43 5 [2, 3, 757, 1481, 303571]
    (prCons pc0 (prCons pc1 (prCons pc132 (prCons pc219 (prCons pc1075 prNil))))) (by decide +kernel)
private theorem pc1865 : Nat.Prime 6226663382921 :=
  lower_lucas _ 43 3 [2, 5, 155666584573]
    (prCons pc0 (prCons pc2 (prCons pc1779 prNil))) (by decide +kernel)
private theorem pc1866 : Nat.Prime 6327228149269 :=
  lower_lucas _ 43 2 [2, 3, 13, 179, 226587457]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc40 (prCons pc1536 prNil))))) (by decide +kernel)
private theorem pc1867 : Nat.Prime 6617871151841 :=
  lower_lucas _ 43 3 [2, 5, 13, 233, 13655231]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc50 (prCons pc1377 prNil))))) (by decide +kernel)
private theorem pc1868 : Nat.Prime 6770760229439 :=
  lower_lucas _ 43 13 [2, 157, 1283, 16806649]
    (prCons pc0 (prCons pc36 (prCons pc198 (prCons pc1389 prNil)))) (by decide +kernel)
private theorem pc1869 : Nat.Prime 6898131543431 :=
  lower_lucas _ 43 7 [2, 5, 689813154343]
    (prCons pc0 (prCons pc2 (prCons pc1814 prNil))) (by decide +kernel)
private theorem pc1870 : Nat.Prime 7125025629829 :=
  lower_lucas _ 43 2 [2, 3, 23, 25815310253]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc1722 prNil)))) (by decide +kernel)
private theorem pc1871 : Nat.Prime 7255645778383 :=
  lower_lucas _ 43 5 [2, 3, 17, 14303, 4973347]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc650 (prCons pc1316 prNil))))) (by decide +kernel)
private theorem pc1872 : Nat.Prime 8814537937571 :=
  lower_lucas _ 44 2 [2, 5, 31, 28433993347]
    (prCons pc0 (prCons pc2 (prCons pc10 (prCons pc1727 prNil)))) (by decide +kernel)
private theorem pc1873 : Nat.Prime 8851262040947 :=
  lower_lucas _ 44 2 [2, 13, 31, 2579, 137359]
    (prCons pc0 (prCons pc5 (prCons pc10 (prCons pc312 (prCons pc964 prNil))))) (by decide +kernel)
private theorem pc1874 : Nat.Prime 9041973746917 :=
  lower_lucas _ 44 5 [2, 3, 11, 68499801113]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1755 prNil)))) (by decide +kernel)
private theorem pc1875 : Nat.Prime 9092954808953 :=
  lower_lucas _ 44 3 [2, 7, 727, 223348271]
    (prCons pc0 (prCons pc3 (prCons pc127 (prCons pc1534 prNil)))) (by decide +kernel)
private theorem pc1876 : Nat.Prime 9576071605829 :=
  lower_lucas _ 44 2 [2, 7, 13, 1367, 2749283]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc205 (prCons pc1267 prNil))))) (by decide +kernel)
private theorem pc1877 : Nat.Prime 10447170930689 :=
  lower_lucas _ 44 3 [2, 29, 6091, 28879]
    (prCons pc0 (prCons pc9 (prCons pc482 (prCons pc763 prNil)))) (by decide +kernel)
private theorem pc1878 : Nat.Prime 11008806629837 :=
  lower_lucas _ 44 2 [2, 879353, 3129803]
    (prCons pc0 (prCons pc1180 (prCons pc1280 prNil))) (by decide +kernel)
private theorem pc1879 : Nat.Prime 11079995383217 :=
  lower_lucas _ 44 3 [2, 97, 13417, 532099]
    (prCons pc0 (prCons pc24 (prCons pc639 (prCons pc1141 prNil)))) (by decide +kernel)
private theorem pc1880 : Nat.Prime 12924947818813 :=
  lower_lucas _ 44 11 [2, 3, 5669, 189994529]
    (prCons pc0 (prCons pc1 (prCons pc461 (prCons pc1524 prNil)))) (by decide +kernel)
private theorem pc1881 : Nat.Prime 12984638483891 :=
  lower_lucas _ 44 2 [2, 5, 48799, 26608411]
    (prCons pc0 (prCons pc2 (prCons pc826 (prCons pc1416 prNil)))) (by decide +kernel)
private theorem pc1882 : Nat.Prime 13053467276803 :=
  lower_lucas _ 44 2 [2, 3, 173, 4191864893]
    (prCons pc0 (prCons pc1 (prCons pc39 (prCons pc1667 prNil)))) (by decide +kernel)
private theorem pc1883 : Nat.Prime 13283535848351 :=
  lower_lucas _ 44 13 [2, 5, 265670716967]
    (prCons pc0 (prCons pc2 (prCons pc1790 prNil))) (by decide +kernel)
private theorem pc1884 : Nat.Prime 13993255110397 :=
  lower_lucas _ 44 2 [2, 3, 79, 103, 569, 251861]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc26 (prCons pc103 (prCons pc1047 prNil)))))) (by decide +kernel)
private theorem pc1885 : Nat.Prime 15590082137099 :=
  lower_lucas _ 44 6 [2, 7, 79, 14095915133]
    (prCons pc0 (prCons pc3 (prCons pc21 (prCons pc1706 prNil)))) (by decide +kernel)
private theorem pc1886 : Nat.Prime 20288195717903 :=
  lower_lucas _ 45 5 [2, 7, 1449156836993]
    (prCons pc0 (prCons pc3 (prCons pc1834 prNil))) (by decide +kernel)
private theorem pc1887 : Nat.Prime 21985997023247 :=
  lower_lucas _ 45 5 [2, 193, 1709, 33328579]
    (prCons pc0 (prCons pc43 (prCons pc246 (prCons pc1433 prNil)))) (by decide +kernel)
private theorem pc1888 : Nat.Prime 22215587474797 :=
  lower_lucas _ 45 2 [2, 3, 1851298956233]
    (prCons pc0 (prCons pc1 (prCons pc1839 prNil))) (by decide +kernel)
private theorem pc1889 : Nat.Prime 22303672659329 :=
  lower_lucas _ 45 3 [2, 4391, 39682861]
    (prCons pc0 (prCons pc412 (prCons pc1443 prNil))) (by decide +kernel)
private theorem pc1890 : Nat.Prime 24061927676747 :=
  lower_lucas _ 45 2 [2, 277, 1229, 35340181]
    (prCons pc0 (prCons pc58 (prCons pc192 (prCons pc1435 prNil)))) (by decide +kernel)
private theorem pc1891 : Nat.Prime 25063933297243 :=
  lower_lucas _ 45 2 [2, 3, 7, 3637, 164080373]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc382 (prCons pc1512 prNil))))) (by decide +kernel)
private theorem pc1892 : Nat.Prime 25094825071697 :=
  lower_lucas _ 45 3 [2, 17, 46649, 1977757]
    (prCons pc0 (prCons pc6 (prCons pc821 (prCons pc1240 prNil)))) (by decide +kernel)
private theorem pc1893 : Nat.Prime 26613908476543 :=
  lower_lucas _ 45 3 [2, 3, 2711, 2833, 64171]
    (prCons pc0 (prCons pc1 (prCons pc323 (prCons pc334 (prCons pc868 prNil))))) (by decide +kernel)
private theorem pc1894 : Nat.Prime 26740407281249 :=
  lower_lucas _ 45 3 [2, 37, 1151, 19621897]
    (prCons pc0 (prCons pc11 (prCons pc184 (prCons pc1398 prNil)))) (by decide +kernel)
private theorem pc1895 : Nat.Prime 36756569751163 :=
  lower_lucas _ 46 11 [2, 3, 6126094958527]
    (prCons pc0 (prCons pc1 (prCons pc1864 prNil))) (by decide +kernel)
private theorem pc1896 : Nat.Prime 37139286270791 :=
  lower_lucas _ 46 17 [2, 5, 11, 19, 17769993431]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc7 (prCons pc1712 prNil))))) (by decide +kernel)
private theorem pc1897 : Nat.Prime 42356872977281 :=
  lower_lucas _ 46 3 [2, 5, 11503, 5753509]
    (prCons pc0 (prCons pc2 (prCons pc604 (prCons pc1326 prNil)))) (by decide +kernel)
private theorem pc1898 : Nat.Prime 43214257073873 :=
  lower_lucas _ 46 3 [2, 2700891067117]
    (prCons pc0 (prCons pc1850 prNil)) (by decide +kernel)
private theorem pc1899 : Nat.Prime 45156589766117 :=
  lower_lucas _ 46 2 [2, 6389, 1766966261]
    (prCons pc0 (prCons pc492 (prCons pc1640 prNil))) (by decide +kernel)
private theorem pc1900 : Nat.Prime 46468045682899 :=
  lower_lucas _ 46 2 [2, 3, 7, 1106382040069]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1829 prNil)))) (by decide +kernel)
private theorem pc1901 : Nat.Prime 47421620565499 :=
  lower_lucas _ 46 2 [2, 3, 29, 101, 13877, 64817]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc25 (prCons pc644 (prCons pc869 prNil)))))) (by decide +kernel)
private theorem pc1902 : Nat.Prime 49813307063369 :=
  lower_lucas _ 46 3 [2, 6226663382921]
    (prCons pc0 (prCons pc1865 prNil)) (by decide +kernel)
private theorem pc1903 : Nat.Prime 53989308156491 :=
  lower_lucas _ 46 2 [2, 5, 7, 449, 1597, 1075619]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc86 (prCons pc234 (prCons pc1195 prNil)))))) (by decide +kernel)
private theorem pc1904 : Nat.Prime 61237164914707 :=
  lower_lucas _ 46 2 [2, 3, 11, 26053, 35613397]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc746 (prCons pc1436 prNil))))) (by decide +kernel)
private theorem pc1905 : Nat.Prime 72286402534769 :=
  lower_lucas _ 47 3 [2, 193, 20443, 1145077]
    (prCons pc0 (prCons pc43 (prCons pc712 (prCons pc1201 prNil)))) (by decide +kernel)
private theorem pc1906 : Nat.Prime 81002458450811 :=
  lower_lucas _ 47 6 [2, 5, 13, 59, 10560946343]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc16 (prCons pc1696 prNil))))) (by decide +kernel)
private theorem pc1907 : Nat.Prime 82777578521173 :=
  lower_lucas _ 47 11 [2, 3, 6898131543431]
    (prCons pc0 (prCons pc1 (prCons pc1869 prNil))) (by decide +kernel)
private theorem pc1908 : Nat.Prime 91215375848057 :=
  lower_lucas _ 47 3 [2, 29, 61, 1481, 4352063]
    (prCons pc0 (prCons pc9 (prCons pc17 (prCons pc219 (prCons pc1307 prNil))))) (by decide +kernel)
private theorem pc1909 : Nat.Prime 102792219594247 :=
  lower_lucas _ 47 5 [2, 3, 7, 13, 797, 78738661]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc137 (prCons pc1477 prNil)))))) (by decide +kernel)
private theorem pc1910 : Nat.Prime 110581930960673 :=
  lower_lucas _ 47 3 [2, 73, 113, 418921729]
    (prCons pc0 (prCons pc20 (prCons pc29 (prCons pc1568 prNil)))) (by decide +kernel)
private theorem pc1911 : Nat.Prime 116031230900161 :=
  lower_lucas _ 47 7 [2, 3, 5, 179, 675228299]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc40 (prCons pc1598 prNil))))) (by decide +kernel)
private theorem pc1912 : Nat.Prime 122644500914321 :=
  lower_lucas _ 47 12 [2, 5, 7, 11, 59, 337454603]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc16 (prCons pc1560 prNil)))))) (by decide +kernel)
private theorem pc1913 : Nat.Prime 123247264467851 :=
  lower_lucas _ 47 10 [2, 5, 31223, 78946459]
    (prCons pc0 (prCons pc2 (prCons pc771 (prCons pc1478 prNil)))) (by decide +kernel)
private theorem pc1914 : Nat.Prime 128374099678417 :=
  lower_lucas _ 47 5 [2, 3, 379, 7056623773]
    (prCons pc0 (prCons pc1 (prCons pc74 (prCons pc1688 prNil)))) (by decide +kernel)
private theorem pc1915 : Nat.Prime 133602068202509 :=
  lower_lucas _ 47 2 [2, 19, 29, 60617998277]
    (prCons pc0 (prCons pc7 (prCons pc9 (prCons pc1753 prNil)))) (by decide +kernel)
private theorem pc1916 : Nat.Prime 135393785697253 :=
  lower_lucas _ 47 2 [2, 3, 19, 61, 383, 25417643]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc17 (prCons pc75 (prCons pc1412 prNil)))))) (by decide +kernel)
private theorem pc1917 : Nat.Prime 142736759565811 :=
  lower_lucas _ 48 2 [2, 3, 5, 21139, 225076493]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc717 (prCons pc1535 prNil))))) (by decide +kernel)
private theorem pc1918 : Nat.Prime 144371566060483 :=
  lower_lucas _ 48 2 [2, 3, 24061927676747]
    (prCons pc0 (prCons pc1 (prCons pc1890 prNil))) (by decide +kernel)
private theorem pc1919 : Nat.Prime 147575363444521 :=
  lower_lucas _ 48 28 [2, 3, 5, 11, 111799517761]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc1773 prNil))))) (by decide +kernel)
private theorem pc1920 : Nat.Prime 170479172792641 :=
  lower_lucas _ 48 14 [2, 3, 5, 59, 7109, 423389]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc16 (prCons pc516 (prCons pc1117 prNil)))))) (by decide +kernel)
private theorem pc1921 : Nat.Prime 171521484324149 :=
  lower_lucas _ 48 2 [2, 7, 29, 211233355079]
    (prCons pc0 (prCons pc3 (prCons pc9 (prCons pc1785 prNil)))) (by decide +kernel)
private theorem pc1922 : Nat.Prime 190002075605609 :=
  lower_lucas _ 48 3 [2, 7, 37, 6491, 381817]
    (prCons pc0 (prCons pc3 (prCons pc11 (prCons pc495 (prCons pc1105 prNil))))) (by decide +kernel)
private theorem pc1923 : Nat.Prime 191171067611131 :=
  lower_lucas _ 48 2 [2, 3, 5, 23, 92353172759]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc1768 prNil))))) (by decide +kernel)
private theorem pc1924 : Nat.Prime 267500158540309 :=
  lower_lucas _ 48 6 [2, 3, 31, 239695482563]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc1788 prNil)))) (by decide +kernel)
private theorem pc1925 : Nat.Prime 299644780752139 :=
  lower_lucas _ 49 2 [2, 3, 71, 703391504113]
    (prCons pc0 (prCons pc1 (prCons pc19 (prCons pc1816 prNil)))) (by decide +kernel)
private theorem pc1926 : Nat.Prime 305701502618383 :=
  lower_lucas _ 49 3 [2, 3, 13, 115751, 200351]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc941 (prCons pc1017 prNil))))) (by decide +kernel)
private theorem pc1927 : Nat.Prime 374122167223807 :=
  lower_lucas _ 49 3 [2, 3, 274187, 75804341]
    (prCons pc0 (prCons pc1 (prCons pc1058 (prCons pc1472 prNil)))) (by decide +kernel)
private theorem pc1928 : Nat.Prime 406114359592141 :=
  lower_lucas _ 49 11 [2, 3, 5, 53897, 41861159]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc843 (prCons pc1447 prNil))))) (by decide +kernel)
private theorem pc1929 : Nat.Prime 412603600762237 :=
  lower_lucas _ 49 6 [2, 3, 13, 2644894876681]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1847 prNil)))) (by decide +kernel)
private theorem pc1930 : Nat.Prime 439911884266781 :=
  lower_lucas _ 49 2 [2, 5, 773, 28454843743]
    (prCons pc0 (prCons pc2 (prCons pc135 (prCons pc1728 prNil)))) (by decide +kernel)
private theorem pc1931 : Nat.Prime 485686014622957 :=
  lower_lucas _ 49 2 [2, 3, 7, 1927325454853]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1840 prNil)))) (by decide +kernel)
private theorem pc1932 : Nat.Prime 501795229238929 :=
  lower_lucas _ 49 14 [2, 3, 209249, 16653313]
    (prCons pc0 (prCons pc1 (prCons pc1024 (prCons pc1388 prNil)))) (by decide +kernel)
private theorem pc1933 : Nat.Prime 542655709495253 :=
  lower_lucas _ 49 2 [2, 17, 89, 89665517101]
    (prCons pc0 (prCons pc6 (prCons pc23 (prCons pc1766 prNil)))) (by decide +kernel)
private theorem pc1934 : Nat.Prime 571635922604423 :=
  lower_lucas _ 50 5 [2, 13, 21985997023247]
    (prCons pc0 (prCons pc5 (prCons pc1887 prNil))) (by decide +kernel)
private theorem pc1935 : Nat.Prime 580396109915551 :=
  lower_lucas _ 50 3 [2, 3, 5, 83, 613, 76049203]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc22 (prCons pc111 (prCons pc1473 prNil)))))) (by decide +kernel)
private theorem pc1936 : Nat.Prime 597927601029553 :=
  lower_lucas _ 50 5 [2, 3, 1153, 34871, 309823]
    (prCons pc0 (prCons pc1 (prCons pc185 (prCons pc783 (prCons pc1078 prNil))))) (by decide +kernel)
private theorem pc1937 : Nat.Prime 609250881842419 :=
  lower_lucas _ 50 13 [2, 3, 43, 2361437526521]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc1843 prNil)))) (by decide +kernel)
private theorem pc1938 : Nat.Prime 652546429267589 :=
  lower_lucas _ 50 2 [2, 17, 8017, 1196990273]
    (prCons pc0 (prCons pc6 (prCons pc542 (prCons pc1623 prNil)))) (by decide +kernel)
private theorem pc1939 : Nat.Prime 905601946122031 :=
  lower_lucas _ 50 3 [2, 3, 5, 131, 2081, 110731891]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc31 (prCons pc283 (prCons pc1491 prNil)))))) (by decide +kernel)
private theorem pc1940 : Nat.Prime 1121341704648377 :=
  lower_lucas _ 50 3 [2, 25309, 5538255683]
    (prCons pc0 (prCons pc740 (prCons pc1677 prNil))) (by decide +kernel)
private theorem pc1941 : Nat.Prime 1135603937391559 :=
  lower_lucas _ 51 3 [2, 3, 383, 494170555871]
    (prCons pc0 (prCons pc1 (prCons pc75 (prCons pc1804 prNil)))) (by decide +kernel)
private theorem pc1942 : Nat.Prime 1378788245987017 :=
  lower_lucas _ 51 7 [2, 3, 257, 797, 5147, 54493]
    (prCons pc0 (prCons pc1 (prCons pc54 (prCons pc137 (prCons pc442 (prCons pc848 prNil)))))) (by decide +kernel)
private theorem pc1943 : Nat.Prime 1427367595658111 :=
  lower_lucas _ 51 7 [2, 5, 142736759565811]
    (prCons pc0 (prCons pc2 (prCons pc1917 prNil))) (by decide +kernel)
private theorem pc1944 : Nat.Prime 1624725428367037 :=
  lower_lucas _ 51 2 [2, 3, 135393785697253]
    (prCons pc0 (prCons pc1 (prCons pc1916 prNil))) (by decide +kernel)
private theorem pc1945 : Nat.Prime 1626100893551807 :=
  lower_lucas _ 51 5 [2, 7, 43, 1381, 1955948063]
    (prCons pc0 (prCons pc3 (prCons pc13 (prCons pc207 (prCons pc1646 prNil))))) (by decide +kernel)
private theorem pc1946 : Nat.Prime 1696689616748611 :=
  lower_lucas _ 51 7 [2, 3, 5, 11, 86993, 59102269]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc907 (prCons pc1466 prNil)))))) (by decide +kernel)
private theorem pc1947 : Nat.Prime 1858721827315961 :=
  lower_lucas _ 51 3 [2, 5, 46468045682899]
    (prCons pc0 (prCons pc2 (prCons pc1900 prNil))) (by decide +kernel)
private theorem pc1948 : Nat.Prime 1873547303035411 :=
  lower_lucas _ 51 2 [2, 3, 5, 1481, 82339, 170711]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc219 (prCons pc900 (prCons pc993 prNil)))))) (by decide +kernel)
private theorem pc1949 : Nat.Prime 1942744058491829 :=
  lower_lucas _ 51 2 [2, 485686014622957]
    (prCons pc0 (prCons pc1931 prNil)) (by decide +kernel)
private theorem pc1950 : Nat.Prime 1949905573235717 :=
  lower_lucas _ 51 2 [2, 983, 495906809063]
    (prCons pc0 (prCons pc160 (prCons pc1805 prNil))) (by decide +kernel)
private theorem pc1951 : Nat.Prime 1957911758761787 :=
  lower_lucas _ 51 2 [2, 33083, 152717, 193763]
    (prCons pc0 (prCons pc777 (prCons pc977 (prCons pc1013 prNil)))) (by decide +kernel)
private theorem pc1952 : Nat.Prime 2107154508604939 :=
  lower_lucas _ 51 3 [2, 3, 13, 23, 29, 1038511567]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc8 (prCons pc9 (prCons pc1616 prNil)))))) (by decide +kernel)
private theorem pc1953 : Nat.Prime 2436686157552847 :=
  lower_lucas _ 52 6 [2, 3, 406114359592141]
    (prCons pc0 (prCons pc1 (prCons pc1928 prNil))) (by decide +kernel)
private theorem pc1954 : Nat.Prime 2537015987471633 :=
  lower_lucas _ 52 3 [2, 598219, 265059283]
    (prCons pc0 (prCons pc1153 (prCons pc1547 prNil))) (by decide +kernel)
private theorem pc1955 : Nat.Prime 2573996221606951 :=
  lower_lucas _ 52 11 [2, 3, 5, 7, 41, 233, 352007]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc12 (prCons pc50 (prCons pc1093 prNil))))))) (by decide +kernel)
private theorem pc1956 : Nat.Prime 2684800240939919 :=
  lower_lucas _ 52 7 [2, 1248593, 1075130263]
    (prCons pc0 (prCons pc1210 (prCons pc1619 prNil))) (by decide +kernel)
private theorem pc1957 : Nat.Prime 3199044596370769 :=
  lower_lucas _ 52 14 [2, 3, 22215587474797]
    (prCons pc0 (prCons pc1 (prCons pc1888 prNil))) (by decide +kernel)
private theorem pc1958 : Nat.Prime 3294421758774823 :=
  lower_lucas _ 52 3 [2, 3, 13, 659, 1559, 6043, 6803]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc118 (prCons pc229 (prCons pc479 (prCons pc505 prNil))))))) (by decide +kernel)
private theorem pc1959 : Nat.Prime 3308629300959793 :=
  lower_lucas _ 52 5 [2, 3, 10259, 6718956731]
    (prCons pc0 (prCons pc1 (prCons pc583 (prCons pc1686 prNil)))) (by decide +kernel)
private theorem pc1960 : Nat.Prime 4411811021542469 :=
  lower_lucas _ 52 2 [2, 37, 7219, 4129316239]
    (prCons pc0 (prCons pc11 (prCons pc520 (prCons pc1666 prNil)))) (by decide +kernel)
private theorem pc1961 : Nat.Prime 4423432455393463 :=
  lower_lucas _ 52 3 [2, 3, 7, 71, 673, 19387, 37897]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc19 (prCons pc120 (prCons pc706 (prCons pc795 prNil))))))) (by decide +kernel)
private theorem pc1962 : Nat.Prime 6412296810021049 :=
  lower_lucas _ 53 11 [2, 3, 23, 6235362173]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc1682 prNil)))) (by decide +kernel)
private theorem pc1963 : Nat.Prime 6498901713468149 :=
  lower_lucas _ 53 2 [2, 1624725428367037]
    (prCons pc0 (prCons pc1944 prNil)) (by decide +kernel)
private theorem pc1964 : Nat.Prime 7312796952923221 :=
  lower_lucas _ 53 2 [2, 3, 5, 11, 11079995383217]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc1879 prNil))))) (by decide +kernel)
private theorem pc1965 : Nat.Prime 7478116247952611 :=
  lower_lucas _ 53 6 [2, 5, 13, 263, 218722323719]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc55 (prCons pc1787 prNil))))) (by decide +kernel)
private theorem pc1966 : Nat.Prime 7537654654121069 :=
  lower_lucas _ 53 2 [2, 19, 139, 713522780587]
    (prCons pc0 (prCons pc7 (prCons pc33 (prCons pc1817 prNil)))) (by decide +kernel)
private theorem pc1967 : Nat.Prime 7648693593025741 :=
  lower_lucas _ 53 6 [2, 3, 5, 251, 344153, 1475743]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc53 (prCons pc1090 (prCons pc1217 prNil)))))) (by decide +kernel)
private theorem pc1968 : Nat.Prime 8094537060345187 :=
  lower_lucas _ 53 2 [2, 3, 11, 122644500914321]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1912 prNil)))) (by decide +kernel)
private theorem pc1969 : Nat.Prime 10048698436229309 :=
  lower_lucas _ 54 2 [2, 151, 33343, 498962839]
    (prCons pc0 (prCons pc35 (prCons pc779 (prCons pc1578 prNil)))) (by decide +kernel)
private theorem pc1970 : Nat.Prime 10652492717428631 :=
  lower_lucas _ 54 22 [2, 5, 43, 293, 84550303337]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc61 (prCons pc1763 prNil))))) (by decide +kernel)
private theorem pc1971 : Nat.Prime 10783424372987029 :=
  lower_lucas _ 54 6 [2, 3, 7, 128374099678417]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1914 prNil)))) (by decide +kernel)
private theorem pc1972 : Nat.Prime 13295405210161807 :=
  lower_lucas _ 54 3 [2, 3, 2287, 51899, 691451]
    (prCons pc0 (prCons pc1 (prCons pc296 (prCons pc838 (prCons pc1159 prNil))))) (by decide +kernel)
private theorem pc1973 : Nat.Prime 16348503521979479 :=
  lower_lucas _ 54 7 [2, 163, 414539, 120974827]
    (prCons pc0 (prCons pc37 (prCons pc1115 (prCons pc1496 prNil)))) (by decide +kernel)
private theorem pc1974 : Nat.Prime 19695135291020713 :=
  lower_lucas _ 55 5 [2, 3, 563, 485867754367]
    (prCons pc0 (prCons pc1 (prCons pc102 (prCons pc1803 prNil)))) (by decide +kernel)
private theorem pc1975 : Nat.Prime 19911689298080399 :=
  lower_lucas _ 55 7 [2, 7, 13, 409, 267493609421]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc79 (prCons pc1791 prNil))))) (by decide +kernel)
private theorem pc1976 : Nat.Prime 30887954659283413 :=
  lower_lucas _ 55 2 [2, 3, 2573996221606951]
    (prCons pc0 (prCons pc1 (prCons pc1955 prNil))) (by decide +kernel)
private theorem pc1977 : Nat.Prime 33784127757201449 :=
  lower_lucas _ 55 3 [2, 11, 182653, 191077937]
    (prCons pc0 (prCons pc4 (prCons pc1005 (prCons pc1525 prNil)))) (by decide +kernel)
private theorem pc1978 : Nat.Prime 40659989158673147 :=
  lower_lucas _ 56 2 [2, 1545809, 13151685997]
    (prCons pc0 (prCons pc1225 (prCons pc1702 prNil))) (by decide +kernel)
private theorem pc1979 : Nat.Prime 40881636250054807 :=
  lower_lucas _ 56 6 [2, 3, 33457, 58043, 3508651]
    (prCons pc0 (prCons pc1 (prCons pc780 (prCons pc856 (prCons pc1285 prNil))))) (by decide +kernel)
private theorem pc1980 : Nat.Prime 45161570631503611 :=
  lower_lucas _ 56 2 [2, 3, 5, 501795229238929]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1932 prNil)))) (by decide +kernel)
private theorem pc1981 : Nat.Prime 57571921375349681 :=
  lower_lucas _ 56 3 [2, 5, 13, 103, 537452589389]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc26 (prCons pc1806 prNil))))) (by decide +kernel)
private theorem pc1982 : Nat.Prime 84184680621843359 :=
  lower_lucas _ 57 19 [2, 67, 107, 5871438179791]
    (prCons pc0 (prCons pc18 (prCons pc27 (prCons pc1861 prNil)))) (by decide +kernel)
private theorem pc1983 : Nat.Prime 87540221020885883 :=
  lower_lucas _ 57 2 [2, 43, 18329923, 55532669]
    (prCons pc0 (prCons pc13 (prCons pc1395 (prCons pc1460 prNil)))) (by decide +kernel)
private theorem pc1984 : Nat.Prime 109712502111556237 :=
  lower_lucas _ 57 6 [2, 3, 43, 311, 683669222261]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc63 (prCons pc1813 prNil))))) (by decide +kernel)
private theorem pc1985 : Nat.Prime 117954315562317713 :=
  lower_lucas _ 57 3 [2, 983, 1193, 13831, 454513]
    (prCons pc0 (prCons pc160 (prCons pc189 (prCons pc643 (prCons pc1125 prNil))))) (by decide +kernel)
private theorem pc1986 : Nat.Prime 140170927919667823 :=
  lower_lucas _ 57 3 [2, 3, 167, 4283, 1209701971]
    (prCons pc0 (prCons pc1 (prCons pc38 (prCons pc408 (prCons pc1624 prNil))))) (by decide +kernel)
private theorem pc1987 : Nat.Prime 162037309998332473 :=
  lower_lucas _ 58 7 [2, 3, 11, 179, 12511, 274072867]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc40 (prCons pc624 (prCons pc1550 prNil)))))) (by decide +kernel)
private theorem pc1988 : Nat.Prime 194327365015108111 :=
  lower_lucas _ 58 3 [2, 3, 5, 4817, 102911, 13066951]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc435 (prCons pc924 (prCons pc1372 prNil)))))) (by decide +kernel)
private theorem pc1989 : Nat.Prime 203307064715142533 :=
  lower_lucas _ 58 2 [2, 47, 1321, 2347, 348801797]
    (prCons pc0 (prCons pc14 (prCons pc202 (prCons pc299 (prCons pc1561 prNil))))) (by decide +kernel)
private theorem pc1990 : Nat.Prime 243868356857103287 :=
  lower_lucas _ 58 5 [2, 7, 11, 71, 22303672659329]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc19 (prCons pc1889 prNil))))) (by decide +kernel)
private theorem pc1991 : Nat.Prime 243959934952038883 :=
  lower_lucas _ 58 2 [2, 3, 40659989158673147]
    (prCons pc0 (prCons pc1 (prCons pc1978 prNil))) (by decide +kernel)
private theorem pc1992 : Nat.Prime 267371026244846003 :=
  lower_lucas _ 58 2 [2, 59, 2693, 841387357823]
    (prCons pc0 (prCons pc16 (prCons pc322 (prCons pc1822 prNil)))) (by decide +kernel)
private theorem pc1993 : Nat.Prime 291945567428497813 :=
  lower_lucas _ 59 2 [2, 3, 216421, 112414217131]
    (prCons pc0 (prCons pc1 (prCons pc1032 (prCons pc1774 prNil)))) (by decide +kernel)
private theorem pc1994 : Nat.Prime 295733428700632133 :=
  lower_lucas _ 59 2 [2, 7, 107, 109, 199, 1481, 438961]
    (prCons pc0 (prCons pc3 (prCons pc27 (prCons pc28 (prCons pc45 (prCons pc219 (prCons pc1121 prNil))))))) (by decide +kernel)
private theorem pc1995 : Nat.Prime 299278675283752261 :=
  lower_lucas _ 59 7 [2, 3, 5, 17, 854999, 114390179]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc1177 (prCons pc1492 prNil)))))) (by decide +kernel)
private theorem pc1996 : Nat.Prime 320232933417534997 :=
  lower_lucas _ 59 2 [2, 3, 25037, 1065865630259]
    (prCons pc0 (prCons pc1 (prCons pc738 (prCons pc1828 prNil)))) (by decide +kernel)
private theorem pc1997 : Nat.Prime 331403506305189427 :=
  lower_lucas _ 59 2 [2, 3, 55621, 36779285813]
    (prCons pc0 (prCons pc1 (prCons pc852 (prCons pc1738 prNil)))) (by decide +kernel)
private theorem pc1998 : Nat.Prime 370119011518858669 :=
  lower_lucas _ 59 2 [2, 3, 11, 19, 147575363444521]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc7 (prCons pc1919 prNil))))) (by decide +kernel)
private theorem pc1999 : Nat.Prime 396179521499277757 :=
  lower_lucas _ 59 6 [2, 3, 223, 248797, 198353341]
    (prCons pc0 (prCons pc1 (prCons pc47 (prCons pc1046 (prCons pc1529 prNil))))) (by decide +kernel)
private theorem pc2000 : Nat.Prime 417239221407839339 :=
  lower_lucas _ 59 2 [2, 457, 16333, 27949430849]
    (prCons pc0 (prCons pc87 (prCons pc673 (prCons pc1724 prNil)))) (by decide +kernel)
private theorem pc2001 : Nat.Prime 444641830339037693 :=
  lower_lucas _ 59 2 [2, 17, 13241329, 493821311]
    (prCons pc0 (prCons pc6 (prCons pc1374 (prCons pc1577 prNil)))) (by decide +kernel)
private theorem pc2002 : Nat.Prime 472977788600820287 :=
  lower_lucas _ 59 5 [2, 7, 33784127757201449]
    (prCons pc0 (prCons pc3 (prCons pc1977 prNil))) (by decide +kernel)
private theorem pc2003 : Nat.Prime 491407207311787969 :=
  lower_lucas _ 59 14 [2, 3, 5821, 14699, 29912651]
    (prCons pc0 (prCons pc1 (prCons pc469 (prCons pc653 (prCons pc1426 prNil))))) (by decide +kernel)
private theorem pc2004 : Nat.Prime 511127168278351643 :=
  lower_lucas _ 59 2 [2, 17, 311, 6385739, 7569697]
    (prCons pc0 (prCons pc6 (prCons pc63 (prCons pc1333 (prCons pc1341 prNil))))) (by decide +kernel)
private theorem pc2005 : Nat.Prime 554425012948034513 :=
  lower_lucas _ 59 3 [2, 17, 2897, 354181, 1986553]
    (prCons pc0 (prCons pc6 (prCons pc337 (prCons pc1094 (prCons pc1241 prNil))))) (by decide +kernel)
private theorem pc2006 : Nat.Prime 578902443233182429 :=
  lower_lucas _ 60 2 [2, 3, 79, 65437, 9331977103]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc871 (prCons pc1695 prNil))))) (by decide +kernel)
private theorem pc2007 : Nat.Prime 587164904211021047 :=
  lower_lucas _ 60 5 [2, 491, 597927601029553]
    (prCons pc0 (prCons pc93 (prCons pc1936 prNil))) (by decide +kernel)
private theorem pc2008 : Nat.Prime 587678105256199117 :=
  lower_lucas _ 60 2 [2, 3, 6827, 38791, 184925749]
    (prCons pc0 (prCons pc1 (prCons pc506 (prCons pc800 (prCons pc1521 prNil))))) (by decide +kernel)
private theorem pc2009 : Nat.Prime 591466857401264267 :=
  lower_lucas _ 60 2 [2, 295733428700632133]
    (prCons pc0 (prCons pc1994 prNil)) (by decide +kernel)
private theorem pc2010 : Nat.Prime 714238909203854351 :=
  lower_lucas _ 60 7 [2, 5, 3181, 10453, 12457, 34487]
    (prCons pc0 (prCons pc2 (prCons pc353 (prCons pc585 (prCons pc622 (prCons pc782 prNil)))))) (by decide +kernel)
private theorem pc2011 : Nat.Prime 745905289198168543 :=
  lower_lucas _ 60 5 [2, 3, 17, 7312796952923221]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1964 prNil)))) (by decide +kernel)
private theorem pc2012 : Nat.Prime 859014695796363097 :=
  lower_lucas _ 60 5 [2, 3, 127, 277, 1017433099051]
    (prCons pc0 (prCons pc1 (prCons pc30 (prCons pc58 (prCons pc1826 prNil))))) (by decide +kernel)
private theorem pc2013 : Nat.Prime 898857370292567159 :=
  lower_lucas _ 60 11 [2, 11, 283, 144371566060483]
    (prCons pc0 (prCons pc4 (prCons pc60 (prCons pc1918 prNil)))) (by decide +kernel)
private theorem pc2014 : Nat.Prime 1109162560493495537 :=
  lower_lucas _ 60 3 [2, 7, 137, 72286402534769]
    (prCons pc0 (prCons pc3 (prCons pc32 (prCons pc1905 prNil)))) (by decide +kernel)
private theorem pc2015 : Nat.Prime 1593012188038970207 :=
  lower_lucas _ 61 5 [2, 2129, 374122167223807]
    (prCons pc0 (prCons pc287 (prCons pc1927 prNil))) (by decide +kernel)
private theorem pc2016 : Nat.Prime 1880601556341598757 :=
  lower_lucas _ 61 2 [2, 399277, 1177504311757]
    (prCons pc0 (prCons pc1110 (prCons pc1831 prNil))) (by decide +kernel)
private theorem pc2017 : Nat.Prime 2301563851149019861 :=
  lower_lucas _ 61 2 [2, 3, 5, 13, 19, 41, 281, 20939, 214589]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc7 (prCons pc12 (prCons pc59 (prCons pc715 (prCons pc1028 prNil))))))))) (by decide +kernel)
private theorem pc2018 : Nat.Prime 2439599349520388831 :=
  lower_lucas _ 62 31 [2, 5, 243959934952038883]
    (prCons pc0 (prCons pc2 (prCons pc1991 prNil))) (by decide +kernel)
private theorem pc2019 : Nat.Prime 2634755227313123417 :=
  lower_lucas _ 62 3 [2, 101, 5939, 549054668693]
    (prCons pc0 (prCons pc25 (prCons pc475 (prCons pc1807 prNil)))) (by decide +kernel)
private theorem pc2020 : Nat.Prime 2763452226016784689 :=
  lower_lucas _ 62 11 [2, 3, 57571921375349681]
    (prCons pc0 (prCons pc1 (prCons pc1981 prNil))) (by decide +kernel)
private theorem pc2021 : Nat.Prime 3431832053233343693 :=
  lower_lucas _ 62 2 [2, 43, 67, 222991, 1335474013]
    (prCons pc0 (prCons pc13 (prCons pc18 (prCons pc1036 (prCons pc1626 prNil))))) (by decide +kernel)
private theorem pc2022 : Nat.Prime 3944026841192406211 :=
  lower_lucas _ 62 2 [2, 3, 5, 11, 307253, 38898225529]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc1076 (prCons pc1741 prNil)))))) (by decide +kernel)
private theorem pc2023 : Nat.Prime 4458192223320340849 :=
  lower_lucas _ 62 17 [2, 3, 7, 260893, 16952581117]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1052 (prCons pc1710 prNil))))) (by decide +kernel)
private theorem pc2024 : Nat.Prime 5379540656863652287 :=
  lower_lucas _ 63 3 [2, 3, 7, 68147, 69833, 26914633]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc875 (prCons pc880 (prCons pc1418 prNil)))))) (by decide +kernel)
private theorem pc2025 : Nat.Prime 5846387289317245109 :=
  lower_lucas _ 63 2 [2, 4421, 40823, 8098454719]
    (prCons pc0 (prCons pc414 (prCons pc806 (prCons pc1690 prNil)))) (by decide +kernel)
private theorem pc2026 : Nat.Prime 6168205977871443367 :=
  lower_lucas _ 63 5 [2, 3, 7, 31, 1201, 946391, 4168063]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 (prCons pc190 (prCons pc1189 (prCons pc1304 prNil))))))) (by decide +kernel)
private theorem pc2027 : Nat.Prime 7316174442303584983 :=
  lower_lucas _ 63 3 [2, 3, 45161570631503611]
    (prCons pc0 (prCons pc1 (prCons pc1980 prNil))) (by decide +kernel)
private theorem pc2028 : Nat.Prime 7326506006708518781 :=
  lower_lucas _ 63 3 [2, 5, 17, 337, 3919, 16315967389]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc67 (prCons pc392 (prCons pc1709 prNil)))))) (by decide +kernel)
private theorem pc2029 : Nat.Prime 7882168742994070103 :=
  lower_lucas _ 63 5 [2, 880755443, 4474663657]
    (prCons pc0 (prCons pc1609 (prCons pc1670 prNil))) (by decide +kernel)
private theorem pc2030 : Nat.Prime 8791807250636729783 :=
  lower_lucas _ 63 5 [2, 41, 863, 182953, 679069109]
    (prCons pc0 (prCons pc12 (prCons pc147 (prCons pc1006 (prCons pc1600 prNil))))) (by decide +kernel)
private theorem pc2031 : Nat.Prime 9606988002526049911 :=
  lower_lucas _ 64 3 [2, 3, 5, 320232933417534997]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1996 prNil)))) (by decide +kernel)
private theorem pc2032 : Nat.Prime 10837848813329644937 :=
  lower_lucas _ 64 3 [2, 43, 83, 4002577, 94834609]
    (prCons pc0 (prCons pc13 (prCons pc22 (prCons pc1299 (prCons pc1483 prNil))))) (by decide +kernel)
private theorem pc2033 : Nat.Prime 10937876181589230007 :=
  lower_lucas _ 64 3 [2, 3, 7, 97, 2684800240939919]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc24 (prCons pc1956 prNil))))) (by decide +kernel)
private theorem pc2034 : Nat.Prime 11130932639748673369 :=
  lower_lucas _ 64 11 [2, 3, 23, 79, 37591, 28650563]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc21 (prCons pc794 (prCons pc1423 prNil)))))) (by decide +kernel)
private theorem pc2035 : Nat.Prime 12803952982974743081 :=
  lower_lucas _ 64 3 [2, 5, 17, 33861677, 556066453]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc1434 (prCons pc1586 prNil))))) (by decide +kernel)
private theorem pc2036 : Nat.Prime 13855372161135278573 :=
  lower_lucas _ 64 2 [2, 1582967, 2188196620829]
    (prCons pc0 (prCons pc1226 (prCons pc1842 prNil))) (by decide +kernel)
private theorem pc2037 : Nat.Prime 16837355664725377433 :=
  lower_lucas _ 64 3 [2, 7, 29, 101, 409081, 250932653]
    (prCons pc0 (prCons pc3 (prCons pc9 (prCons pc25 (prCons pc1112 (prCons pc1542 prNil)))))) (by decide +kernel)
private theorem pc2038 : Nat.Prime 18033285530302491899 :=
  lower_lucas _ 64 2 [2, 103, 87540221020885883]
    (prCons pc0 (prCons pc26 (prCons pc1983 prNil))) (by decide +kernel)
private theorem pc2039 : Nat.Prime 18986625797855722621 :=
  lower_lucas _ 65 10 [2, 3, 5, 23, 1931, 7125025629829]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc268 (prCons pc1870 prNil)))))) (by decide +kernel)
private theorem pc2040 : Nat.Prime 36659956258210913041 :=
  lower_lucas _ 65 13 [2, 3, 5, 7, 389, 550993, 101809189]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc76 (prCons pc1142 (prCons pc1487 prNil))))))) (by decide +kernel)
private theorem pc2041 : Nat.Prime 40891529917434390533 :=
  lower_lucas _ 66 2 [2, 13, 561104783, 1401477227]
    (prCons pc0 (prCons pc5 (prCons pc1587 (prCons pc1629 prNil)))) (by decide +kernel)
private theorem pc2042 : Nat.Prime 41648247239276321641 :=
  lower_lucas _ 66 19 [2, 3, 5, 17, 31, 2161, 101584827167]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc10 (prCons pc290 (prCons pc1772 prNil))))))) (by decide +kernel)
private theorem pc2043 : Nat.Prime 50453063199032799131 :=
  lower_lucas _ 66 2 [2, 5, 7, 53, 1942744058491829]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc15 (prCons pc1949 prNil))))) (by decide +kernel)
private theorem pc2044 : Nat.Prime 105062084630691645619 :=
  lower_lucas _ 67 2 [2, 3, 7, 113, 7255645778383]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc29 (prCons pc1871 prNil))))) (by decide +kernel)
private theorem pc2045 : Nat.Prime 111107226283288626421 :=
  lower_lucas _ 67 2 [2, 3, 5, 31, 19911689298080399]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc1975 prNil))))) (by decide +kernel)
private theorem pc2046 : Nat.Prime 133311951554191837613 :=
  lower_lucas _ 67 2 [2, 37, 139, 8669, 747521292209]
    (prCons pc0 (prCons pc11 (prCons pc33 (prCons pc551 (prCons pc1820 prNil))))) (by decide +kernel)
private theorem pc2047 : Nat.Prime 171845096107269228923 :=
  lower_lucas _ 68 2 [2, 579870061, 148175520401]
    (prCons pc0 (prCons pc1588 (prCons pc1778 prNil))) (by decide +kernel)
private theorem pc2048 : Nat.Prime 260674855821959337931 :=
  lower_lucas _ 68 2 [2, 3, 5, 17, 511127168278351643]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc2004 prNil))))) (by decide +kernel)
private theorem pc2049 : Nat.Prime 290190921991049374457 :=
  lower_lucas _ 68 3 [2, 7, 19, 814771, 17617854971]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc1173 (prCons pc1711 prNil))))) (by decide +kernel)
private theorem pc2050 : Nat.Prime 367450718042092330091 :=
  lower_lucas _ 69 2 [2, 5, 53, 373, 1858721827315961]
    (prCons pc0 (prCons pc2 (prCons pc15 (prCons pc73 (prCons pc1947 prNil))))) (by decide +kernel)
private theorem pc2051 : Nat.Prime 411695620913703084911 :=
  lower_lucas _ 69 7 [2, 5, 7, 79, 85297, 872805269251]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc21 (prCons pc905 (prCons pc1824 prNil)))))) (by decide +kernel)
private theorem pc2052 : Nat.Prime 538824410019661057111 :=
  lower_lucas _ 69 6 [2, 3, 5, 7, 13, 2436686157552847]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc1953 prNil)))))) (by decide +kernel)
private theorem pc2053 : Nat.Prime 640284235688214277921 :=
  lower_lucas _ 70 11 [2, 3, 5, 444641830339037693]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc2001 prNil)))) (by decide +kernel)
private theorem pc2054 : Nat.Prime 1078579048180551713179 :=
  lower_lucas _ 70 2 [2, 3, 241, 745905289198168543]
    (prCons pc0 (prCons pc1 (prCons pc52 (prCons pc2011 prNil)))) (by decide +kernel)
private theorem pc2055 : Nat.Prime 1454695155839012508719 :=
  lower_lucas _ 71 7 [2, 11, 113, 1571, 381917, 975271859]
    (prCons pc0 (prCons pc4 (prCons pc29 (prCons pc231 (prCons pc1106 (prCons pc1613 prNil)))))) (by decide +kernel)
private theorem pc2056 : Nat.Prime 1579060730335089501953 :=
  lower_lucas _ 71 3 [2, 6168205977871443367]
    (prCons pc0 (prCons pc2026 prNil)) (by decide +kernel)
private theorem pc2057 : Nat.Prime 1667870377871405034799 :=
  lower_lucas _ 71 3 [2, 3, 3431832053233343693]
    (prCons pc0 (prCons pc1 (prCons pc2021 prNil))) (by decide +kernel)
private theorem pc2058 : Nat.Prime 2146008560446583381453 :=
  lower_lucas _ 71 2 [2, 822167, 652546429267589]
    (prCons pc0 (prCons pc1174 (prCons pc1938 prNil))) (by decide +kernel)
private theorem pc2059 : Nat.Prime 2606748558219593379311 :=
  lower_lucas _ 72 11 [2, 5, 260674855821959337931]
    (prCons pc0 (prCons pc2 (prCons pc2048 prNil))) (by decide +kernel)
private theorem pc2060 : Nat.Prime 3279788658771281296489 :=
  lower_lucas _ 72 7 [2, 3, 191, 33073, 2403727048601]
    (prCons pc0 (prCons pc1 (prCons pc42 (prCons pc776 (prCons pc1845 prNil))))) (by decide +kernel)
private theorem pc2061 : Nat.Prime 3771567668898484544993 :=
  lower_lucas _ 72 3 [2, 7, 16837355664725377433]
    (prCons pc0 (prCons pc3 (prCons pc2037 prNil))) (by decide +kernel)
private theorem pc2062 : Nat.Prime 3841705414129285667527 :=
  lower_lucas _ 72 3 [2, 3, 640284235688214277921]
    (prCons pc0 (prCons pc1 (prCons pc2053 prNil))) (by decide +kernel)
private theorem pc2063 : Nat.Prime 4577754269142549405353 :=
  lower_lucas _ 72 3 [2, 13, 563, 13883, 2258791, 2493167]
    (prCons pc0 (prCons pc5 (prCons pc102 (prCons pc645 (prCons pc1250 (prCons pc1258 prNil)))))) (by decide +kernel)
private theorem pc2064 : Nat.Prime 6619436607617561577821 :=
  lower_lucas _ 73 2 [2, 5, 43, 5783321, 1330899549097]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc1327 (prCons pc1833 prNil))))) (by decide +kernel)
private theorem pc2065 : Nat.Prime 13238873215235123155643 :=
  lower_lucas _ 74 2 [2, 6619436607617561577821]
    (prCons pc0 (prCons pc2064 prNil)) (by decide +kernel)
private theorem pc2066 : Nat.Prime 15578979087554471104013 :=
  lower_lucas _ 74 3 [2, 7, 19, 41, 714238909203854351]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc12 (prCons pc2010 prNil))))) (by decide +kernel)
private theorem pc2067 : Nat.Prime 17946113132843479739819 :=
  lower_lucas _ 74 2 [2, 13, 31, 1429, 175781, 88640296447]
    (prCons pc0 (prCons pc5 (prCons pc10 (prCons pc211 (prCons pc998 (prCons pc1765 prNil)))))) (by decide +kernel)
private theorem pc2068 : Nat.Prime 23050232484775714005163 :=
  lower_lucas _ 75 2 [2, 3, 3841705414129285667527]
    (prCons pc0 (prCons pc1 (prCons pc2062 prNil))) (by decide +kernel)
private theorem pc2069 : Nat.Prime 23583998935479232648117 :=
  lower_lucas _ 75 7 [2, 3, 1128731, 580396109915551]
    (prCons pc0 (prCons pc1 (prCons pc1200 (prCons pc1935 prNil)))) (by decide +kernel)
private theorem pc2070 : Nat.Prime 41786392085941336711513 :=
  lower_lucas _ 76 5 [2, 3, 478801, 10191647, 356799479]
    (prCons pc0 (prCons pc1 (prCons pc1129 (prCons pc1355 (prCons pc1562 prNil))))) (by decide +kernel)
private theorem pc2071 : Nat.Prime 42509356416333026257789 :=
  lower_lucas _ 76 10 [2, 3, 23, 79, 2211919, 97934706907]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc21 (prCons pc1249 (prCons pc1769 prNil)))))) (by decide +kernel)
private theorem pc2072 : Nat.Prime 191152515728455804990297 :=
  lower_lucas _ 78 5 [2, 3, 1427679257, 619862862233]
    (prCons pc0 (prCons pc1 (prCons pc1631 (prCons pc1811 prNil)))) (by decide +kernel)
private theorem pc2073 : Nat.Prime 218105707225762595456183 :=
  lower_lucas _ 78 5 [2, 7, 15578979087554471104013]
    (prCons pc0 (prCons pc3 (prCons pc2066 prNil))) (by decide +kernel)
private theorem pc2074 : Nat.Prime 258774342243530252851693 :=
  lower_lucas _ 78 2 [2, 3, 71, 101, 1093, 305701502618383]
    (prCons pc0 (prCons pc1 (prCons pc19 (prCons pc25 (prCons pc177 (prCons pc1926 prNil)))))) (by decide +kernel)
private theorem pc2075 : Nat.Prime 265101609729673240098613 :=
  lower_lucas _ 78 2 [2, 3, 41, 538824410019661057111]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc2052 prNil)))) (by decide +kernel)
private theorem pc2076 : Nat.Prime 338667208356386568860987 :=
  lower_lucas _ 79 2 [2, 101, 5059, 331403506305189427]
    (prCons pc0 (prCons pc25 (prCons pc440 (prCons pc1997 prNil)))) (by decide +kernel)
private theorem pc2077 : Nat.Prime 449645015520916637510831 :=
  lower_lucas _ 79 19 [2, 5, 7, 73, 311, 509, 51431, 10808010137]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc20 (prCons pc63 (prCons pc96 (prCons pc834 (prCons pc1698 prNil)))))))) (by decide +kernel)
private theorem pc2078 : Nat.Prime 660153352998214320168653 :=
  lower_lucas _ 80 2 [2, 14827, 11130932639748673369]
    (prCons pc0 (prCons pc654 (prCons pc2034 prNil))) (by decide +kernel)
private theorem pc2079 : Nat.Prime 1458333589512210893020823 :=
  lower_lucas _ 81 5 [2, 657403, 1109162560493495537]
    (prCons pc0 (prCons pc1157 (prCons pc2014 prNil))) (by decide +kernel)
private theorem pc2080 : Nat.Prime 5752120658256991780585217 :=
  lower_lucas _ 83 3 [2, 149, 2882255291, 52320189529]
    (prCons pc0 (prCons pc34 (prCons pc1655 (prCons pc1749 prNil)))) (by decide +kernel)
private theorem pc2081 : Nat.Prime 6396996910672569605484503 :=
  lower_lucas _ 83 5 [2, 295123, 10837848813329644937]
    (prCons pc0 (prCons pc1071 (prCons pc2032 prNil))) (by decide +kernel)
private theorem pc2082 : Nat.Prime 7106399964624604832085817 :=
  lower_lucas _ 83 7 [2, 3, 223, 743, 3697, 301753, 533976847]
    (prCons pc0 (prCons pc1 (prCons pc47 (prCons pc130 (prCons pc385 (prCons pc1074 (prCons pc1582 prNil))))))) (by decide +kernel)
private theorem pc2083 : Nat.Prime 10013294594806903850027789 :=
  lower_lucas _ 84 2 [2, 7, 61169, 5846387289317245109]
    (prCons pc0 (prCons pc3 (prCons pc863 (prCons pc2025 prNil)))) (by decide +kernel)
private theorem pc2084 : Nat.Prime 11300217855626012021793797 :=
  lower_lucas _ 84 2 [2, 59, 2843, 11564719, 1456340304583]
    (prCons pc0 (prCons pc16 (prCons pc335 (prCons pc1360 (prCons pc1836 prNil))))) (by decide +kernel)
private theorem pc2085 : Nat.Prime 13244445247179454011553457 :=
  lower_lucas _ 84 3 [2, 4817, 171845096107269228923]
    (prCons pc0 (prCons pc435 (prCons pc2047 prNil))) (by decide +kernel)
private theorem pc2086 : Nat.Prime 17380926820367989807673573 :=
  lower_lucas _ 84 2 [2, 17, 43, 593, 941, 10652492717428631]
    (prCons pc0 (prCons pc6 (prCons pc13 (prCons pc107 (prCons pc156 (prCons pc1970 prNil)))))) (by decide +kernel)
private theorem pc2087 : Nat.Prime 17609049603550265108597647 :=
  lower_lucas _ 84 3 [2, 3, 11, 105164407, 2537015987471633]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1490 (prCons pc1954 prNil))))) (by decide +kernel)
private theorem pc2088 : Nat.Prime 23827906652643024892817221 :=
  lower_lucas _ 85 6 [2, 3, 5, 7, 13, 1454695155839012508719]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc2055 prNil)))))) (by decide +kernel)
private theorem pc2089 : Nat.Prime 87881882040069269554006567 :=
  lower_lucas _ 87 5 [2, 3, 13, 254709619, 4423432455393463]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1545 (prCons pc1961 prNil))))) (by decide +kernel)
private theorem pc2090 : Nat.Prime 89701981805183808812835257 :=
  lower_lucas _ 87 3 [2, 67, 8248857907, 20288195717903]
    (prCons pc0 (prCons pc18 (prCons pc1691 (prCons pc1886 prNil)))) (by decide +kernel)
private theorem pc2091 : Nat.Prime 91121048162008189898821429 :=
  lower_lucas _ 87 2 [2, 3, 241, 5857, 5379540656863652287]
    (prCons pc0 (prCons pc1 (prCons pc52 (prCons pc470 (prCons pc2024 prNil))))) (by decide +kernel)
private theorem pc2092 : Nat.Prime 124371226649178256000130951 :=
  lower_lucas _ 87 13 [2, 5, 997, 544184107, 4584678656861]
    (prCons pc0 (prCons pc2 (prCons pc162 (prCons pc1584 (prCons pc1856 prNil))))) (by decide +kernel)
private theorem pc2093 : Nat.Prime 465975262132402013490612661 :=
  lower_lucas _ 89 2 [2, 3, 5, 461, 947, 5569, 24007, 133059410851]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc88 (prCons pc157 (prCons pc458 (prCons pc732 (prCons pc1776 prNil)))))))) (by decide +kernel)
private theorem pc2094 : Nat.Prime 1081312675317957468342693859 :=
  lower_lucas _ 90 3 [2, 3, 11, 239, 593, 127649, 905601946122031]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc51 (prCons pc107 (prCons pc953 (prCons pc1939 prNil))))))) (by decide +kernel)
private theorem pc2095 : Nat.Prime 1293688256239136919036164983 :=
  lower_lucas _ 91 5 [2, 3, 7, 11, 277, 181157, 1658617, 33643925197]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc58 (prCons pc1004 (prCons pc1229 (prCons pc1734 prNil)))))))) (by decide +kernel)
private theorem pc2096 : Nat.Prime 4346742439588489660447090837 :=
  lower_lucas _ 92 2 [2, 3, 11, 31, 653252069, 1626100893551807]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc10 (prCons pc1594 (prCons pc1945 prNil)))))) (by decide +kernel)
private theorem pc2097 : Nat.Prime 7404904172828233502802168709 :=
  lower_lucas _ 93 2 [2, 3, 6553, 159209, 591466857401264267]
    (prCons pc0 (prCons pc1 (prCons pc497 (prCons pc984 (prCons pc2009 prNil))))) (by decide +kernel)
private theorem pc2098 : Nat.Prime 12877723778704153416919078829 :=
  lower_lucas _ 94 2 [2, 932471, 28042857107, 123117991231]
    (prCons pc0 (prCons pc1185 (prCons pc1725 (prCons pc1775 prNil)))) (by decide +kernel)
private theorem pc2099 : Nat.Prime 13019456999550639565002291211 :=
  lower_lucas _ 94 7 [2, 3, 5, 193, 18334319, 40881636250054807]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc43 (prCons pc1396 (prCons pc1979 prNil)))))) (by decide +kernel)
private theorem pc2100 : Nat.Prime 14681464027913182555139698183 :=
  lower_lucas _ 94 3 [2, 3, 254701127, 9606988002526049911]
    (prCons pc0 (prCons pc1 (prCons pc1544 (prCons pc2031 prNil)))) (by decide +kernel)
private theorem pc2101 : Nat.Prime 27911661539963995413259449977 :=
  lower_lucas _ 95 3 [2, 194413, 17946113132843479739819]
    (prCons pc0 (prCons pc1014 (prCons pc2067 prNil))) (by decide +kernel)
private theorem pc2102 : Nat.Prime 49670844687806626339432441303 :=
  lower_lucas _ 96 6 [2, 3, 7, 313567, 3771567668898484544993]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1080 (prCons pc2061 prNil))))) (by decide +kernel)
private theorem pc2103 : Nat.Prime 53791867372078304278466009159 :=
  lower_lucas _ 96 11 [2, 13, 41, 149, 338667208356386568860987]
    (prCons pc0 (prCons pc5 (prCons pc12 (prCons pc34 (prCons pc2076 prNil))))) (by decide +kernel)
private theorem pc2104 : Nat.Prime 152506208847251182873616518417 :=
  lower_lucas _ 97 5 [2, 3, 193, 117444053, 140170927919667823]
    (prCons pc0 (prCons pc1 (prCons pc43 (prCons pc1494 (prCons pc1986 prNil))))) (by decide +kernel)
private theorem pc2105 : Nat.Prime 218782302418458533288137603837 :=
  lower_lucas _ 98 5 [2, 3, 89, 227, 99245322167, 9092954808953]
    (prCons pc0 (prCons pc1 (prCons pc23 (prCons pc48 (prCons pc1771 (prCons pc1875 prNil)))))) (by decide +kernel)
private theorem pc2106 : Nat.Prime 248442761884935538404075939769 :=
  lower_lucas _ 98 13 [2, 3, 37, 181, 317, 937, 1433, 26861, 1669100813]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc41 (prCons pc65 (prCons pc155 (prCons pc212 (prCons pc751 (prCons pc1638 prNil))))))))) (by decide +kernel)
private theorem pc2107 : Nat.Prime 284406747935050229457272118421 :=
  lower_lucas _ 98 2 [2, 3, 5, 13109, 14426794861, 25063933297243]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc636 (prCons pc1707 (prCons pc1891 prNil)))))) (by decide +kernel)
private theorem pc2108 : Nat.Prime 300809388758386398948998396047 :=
  lower_lucas _ 98 5 [2, 3, 44584063, 41648247239276321641]
    (prCons pc0 (prCons pc1 (prCons pc1453 (prCons pc2042 prNil)))) (by decide +kernel)
private theorem pc2109 : Nat.Prime 344601037420250293102251854357 :=
  lower_lucas _ 99 2 [2, 461, 6079, 12601, 2439599349520388831]
    (prCons pc0 (prCons pc88 (prCons pc481 (prCons pc626 (prCons pc2018 prNil))))) (by decide +kernel)
private theorem pc2110 : Nat.Prime 805817211990988477753529055091 :=
  lower_lucas _ 100 2 [2, 3, 5, 7, 13, 131, 229, 3279788658771281296489]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc31 (prCons pc49 (prCons pc2060 prNil)))))))) (by decide +kernel)
private theorem pc2111 : Nat.Prime 1780404934869288237317154180937 :=
  lower_lucas _ 101 7 [2, 3, 827, 89701981805183808812835257]
    (prCons pc0 (prCons pc1 (prCons pc142 (prCons pc2090 prNil)))) (by decide +kernel)
private theorem pc2112 : Nat.Prime 3229922086140900162130733600261 :=
  lower_lucas _ 102 3 [2, 5, 11, 14681464027913182555139698183]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc2100 prNil)))) (by decide +kernel)
private theorem pc2113 : Nat.Prime 3914015447987453844033972847871 :=
  lower_lucas _ 102 7 [2, 5, 99239067217, 3944026841192406211]
    (prCons pc0 (prCons pc2 (prCons pc1770 (prCons pc2022 prNil)))) (by decide +kernel)
private theorem pc2114 : Nat.Prime 5191725761614232524547025032551 :=
  lower_lucas _ 103 7 [2, 3, 5, 1283, 5953, 443567, 4175291, 2446876039]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc198 (prCons pc476 (prCons pc1123 (prCons pc1306 (prCons pc1653 prNil)))))))) (by decide +kernel)
private theorem pc2115 : Nat.Prime 9936580103080640806554355119671 :=
  lower_lucas _ 103 7 [2, 5, 439, 209901586357, 10783424372987029]
    (prCons pc0 (prCons pc2 (prCons pc84 (prCons pc1784 (prCons pc1971 prNil))))) (by decide +kernel)
private theorem pc2116 : Nat.Prime 12549383392321709968941531042343 :=
  lower_lucas _ 104 3 [2, 3, 1913, 35397045653, 30887954659283413]
    (prCons pc0 (prCons pc1 (prCons pc267 (prCons pc1736 (prCons pc1976 prNil))))) (by decide +kernel)
private theorem pc2117 : Nat.Prime 20947248883525989251773132123343 :=
  lower_lucas _ 105 5 [2, 13, 157, 18427, 24547, 837399697, 13547779967]
    (prCons pc0 (prCons pc5 (prCons pc36 (prCons pc697 (prCons pc737 (prCons pc1606 (prCons pc1705 prNil))))))) (by decide +kernel)
private theorem pc2118 : Nat.Prime 23363727986258443499669259878227 :=
  lower_lucas _ 105 2 [2, 3, 17, 6577, 492721, 1786953767, 39554849717]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc498 (prCons pc1134 (prCons pc1641 (prCons pc1742 prNil))))))) (by decide +kernel)
private theorem pc2119 : Nat.Prime 29788501638367590107536490914507 :=
  lower_lucas _ 105 3 [2, 3, 59, 27067, 242807, 12803952982974743081]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc752 (prCons pc1043 (prCons pc2035 prNil)))))) (by decide +kernel)
private theorem pc2120 : Nat.Prime 30050277584210121116279695844983 :=
  lower_lucas _ 105 3 [2, 3, 500173, 10013294594806903850027789]
    (prCons pc0 (prCons pc1 (prCons pc1139 (prCons pc2083 prNil)))) (by decide +kernel)
private theorem pc2121 : Nat.Prime 57035126669007380450734205898829 :=
  lower_lucas _ 106 6 [2, 3, 7, 1510057, 449645015520916637510831]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1219 (prCons pc2077 prNil))))) (by decide +kernel)
private theorem pc2122 : Nat.Prime 67991347153352432128182504435433 :=
  lower_lucas _ 106 5 [2, 3, 11, 97, 103, 773, 411695620913703084911]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc24 (prCons pc26 (prCons pc135 (prCons pc2051 prNil))))))) (by decide +kernel)
private theorem pc2123 : Nat.Prime 77823253483089113120774746891181 :=
  lower_lucas _ 106 2 [2, 5, 29, 13007, 18461, 53487257, 10447170930689]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc634 (prCons pc700 (prCons pc1458 (prCons pc1877 prNil))))))) (by decide +kernel)
private theorem pc2124 : Nat.Prime 130852518861717299048624826167653 :=
  lower_lucas _ 107 2 [2, 3, 11, 587, 1579, 156727, 139281253, 48994963547]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc106 (prCons pc232 (prCons pc979 (prCons pc1504 (prCons pc1747 prNil)))))))) (by decide +kernel)
private theorem pc2125 : Nat.Prime 174411500145202299238195640261443 :=
  lower_lucas _ 108 2 [2, 3, 2521, 5913402504551, 1949905573235717]
    (prCons pc0 (prCons pc1 (prCons pc310 (prCons pc1863 (prCons pc1950 prNil))))) (by decide +kernel)
private theorem pc2126 : Nat.Prime 251035630980260845068570439210891 :=
  lower_lucas _ 108 2 [2, 3, 5, 263, 54960791969, 578902443233182429]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc55 (prCons pc1751 (prCons pc2006 prNil)))))) (by decide +kernel)
private theorem pc2127 : Nat.Prime 653353471355785716464909741696059 :=
  lower_lucas _ 110 2 [2, 3, 11, 13, 43, 167, 21193, 1667870377871405034799]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc13 (prCons pc38 (prCons pc718 (prCons pc2057 prNil)))))))) (by decide +kernel)
private theorem pc2128 : Nat.Prime 754100959806935613063832756440349 :=
  lower_lucas _ 110 2 [2, 3, 20947248883525989251773132123343]
    (prCons pc0 (prCons pc1 (prCons pc2117 prNil))) (by decide +kernel)
private theorem pc2129 : Nat.Prime 1111111111111111111111111111111121 :=
  lower_lucas _ 110 6 [2, 5, 7, 1543, 1567, 1102249, 1543067, 482469699949]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc226 (prCons pc230 (prCons pc1197 (prCons pc1224 (prCons pc1802 prNil)))))))) (by decide +kernel)
private theorem pc2130 : Nat.Prime 1140591334794913927651253551108901 :=
  lower_lucas _ 110 3 [2, 5, 43, 233, 1055489, 1078579048180551713179]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc50 (prCons pc1194 (prCons pc2054 prNil)))))) (by decide +kernel)
private theorem pc2131 : Nat.Prime 2991644474949421391247113498686607 :=
  lower_lucas _ 112 5 [2, 28109, 1451585587, 36659956258210913041]
    (prCons pc0 (prCons pc759 (prCons pc1634 (prCons pc2040 prNil)))) (by decide +kernel)
private theorem pc2132 : Nat.Prime 3072240855673175604811437996580591 :=
  lower_lucas _ 112 17 [2, 3, 5, 13, 109, 6287, 9437, 74509, 16348503521979479]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc28 (prCons pc489 (prCons pc570 (prCons pc886 (prCons pc1973 prNil))))))))) (by decide +kernel)
private theorem pc2133 : Nat.Prime 4450735276933673689721881466011441 :=
  lower_lucas _ 112 14 [2, 3, 5, 91215375848057, 203307064715142533]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1908 (prCons pc1989 prNil))))) (by decide +kernel)
private theorem pc2134 : Nat.Prime 5326111541349428371523904761113417 :=
  lower_lucas _ 113 5 [2, 3, 837117943, 265101609729673240098613]
    (prCons pc0 (prCons pc1 (prCons pc1605 (prCons pc2075 prNil)))) (by decide +kernel)
private theorem pc2135 : Nat.Prime 8606986892791812371373091406903543 :=
  lower_lucas _ 113 5 [2, 13, 7787414003, 42509356416333026257789]
    (prCons pc0 (prCons pc5 (prCons pc1689 (prCons pc2071 prNil)))) (by decide +kernel)
private theorem pc2136 : Nat.Prime 10344036463257314538560162288512747 :=
  lower_lucas _ 113 2 [2, 3, 29, 281, 14831, 364264543421, 13053467276803]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc59 (prCons pc655 (prCons pc1797 (prCons pc1882 prNil))))))) (by decide +kernel)
private theorem pc2137 : Nat.Prime 11111111111111111111111111101111111 :=
  lower_lucas _ 114 3 [2, 3, 5, 37, 113903, 87881882040069269554006567]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 (prCons pc939 (prCons pc2089 prNil)))))) (by decide +kernel)
private theorem pc2138 : Nat.Prime 21585610192270535982588244227242591 :=
  lower_lucas _ 115 41 [2, 5, 139, 293, 12611, 253321, 5873437, 2824677530011]
    (prCons pc0 (prCons pc2 (prCons pc33 (prCons pc61 (prCons pc627 (prCons pc1048 (prCons pc1328 (prCons pc1852 prNil)))))))) (by decide +kernel)
private theorem pc2139 : Nat.Prime 29533030295530594711353081160688527 :=
  lower_lucas _ 115 3 [2, 3, 7, 83, 18181, 465975262132402013490612661]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc22 (prCons pc692 (prCons pc2093 prNil)))))) (by decide +kernel)
private theorem pc2140 : Nat.Prime 44474389615091414681610384790202297 :=
  lower_lucas _ 116 3 [2, 11, 1777, 284406747935050229457272118421]
    (prCons pc0 (prCons pc4 (prCons pc254 (prCons pc2107 prNil)))) (by decide +kernel)
private theorem pc2141 : Nat.Prime 67809017202623891853831763723623329 :=
  lower_lucas _ 116 3 [2, 1256777, 639939581, 2634755227313123417]
    (prCons pc0 (prCons pc1211 (prCons pc1592 (prCons pc2019 prNil)))) (by decide +kernel)
private theorem pc2142 : Nat.Prime 71211764430938779035550103456183057 :=
  lower_lucas _ 116 3 [2, 4450735276933673689721881466011441]
    (prCons pc0 (prCons pc2133 prNil)) (by decide +kernel)
private theorem pc2143 : Nat.Prime 111111111111111111101111111111111111 :=
  lower_lucas _ 117 17 [2, 5, 373, 29788501638367590107536490914507]
    (prCons pc0 (prCons pc2 (prCons pc73 (prCons pc2119 prNil)))) (by decide +kernel)
private theorem pc2144 : Nat.Prime 161098305443042479644841676833649801 :=
  lower_lucas _ 117 3 [2, 5, 41, 434541869, 3497974937, 12924947818813]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc1570 (prCons pc1661 (prCons pc1880 prNil)))))) (by decide +kernel)
private theorem pc2145 : Nat.Prime 298043043991389292552583282544814421 :=
  lower_lucas _ 118 2 [2, 5, 11, 67, 233, 299048593, 290190921991049374457]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc18 (prCons pc50 (prCons pc1553 (prCons pc2049 prNil))))))) (by decide +kernel)
private theorem pc2146 : Nat.Prime 339683583082730363431902092432129309 :=
  lower_lucas _ 119 2 [2, 173, 193, 2749, 585919, 1579060730335089501953]
    (prCons pc0 (prCons pc39 (prCons pc43 (prCons pc327 (prCons pc1147 (prCons pc2056 prNil)))))) (by decide +kernel)
private theorem pc2147 : Nat.Prime 389515589675511146508581561358453443 :=
  lower_lucas _ 119 2 [2, 7, 877, 204509, 263567, 5238517553, 16050453703]
    (prCons pc0 (prCons pc3 (prCons pc148 (prCons pc1020 (prCons pc1054 (prCons pc1676 (prCons pc1708 prNil))))))) (by decide +kernel)
private theorem pc2148 : Nat.Prime 395079880814756622361956263428053989 :=
  lower_lucas _ 119 2 [2, 16649, 834809, 7106399964624604832085817]
    (prCons pc0 (prCons pc679 (prCons pc1176 (prCons pc2082 prNil)))) (by decide +kernel)
private theorem pc2149 : Nat.Prime 482703292578213139057521352494675431 :=
  lower_lucas _ 119 7 [2, 5, 17, 23, 12373, 728873, 133871071, 353827877723]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc8 (prCons pc621 (prCons pc1164 (prCons pc1502 (prCons pc1795 prNil)))))))) (by decide +kernel)
private theorem pc2150 : Nat.Prime 1111111111111111111111111111151111111 :=
  lower_lucas _ 120 13 [2, 5, 41, 311, 4217, 792703, 2606748558219593379311]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc63 (prCons pc405 (prCons pc1171 (prCons pc2059 prNil))))))) (by decide +kernel)
private theorem pc2151 : Nat.Prime 2216292865514076148153299893157184309 :=
  lower_lucas _ 121 7 [2, 3, 37, 6133, 37437137, 481445851, 45156589766117]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc484 (prCons pc1438 (prCons pc1575 (prCons pc1899 prNil))))))) (by decide +kernel)
private theorem pc2152 : Nat.Prime 2399284629294929423842986975003317011 :=
  lower_lucas _ 121 10 [2, 3, 5, 2803, 1653439, 5752120658256991780585217]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc332 (prCons pc1228 (prCons pc2080 prNil)))))) (by decide +kernel)
private theorem pc2153 : Nat.Prime 2552214453740709628780845427681223819 :=
  lower_lucas _ 121 2 [2, 7, 2467, 26740407281249, 2763452226016784689]
    (prCons pc0 (prCons pc3 (prCons pc308 (prCons pc1894 (prCons pc2020 prNil))))) (by decide +kernel)
private theorem pc2154 : Nat.Prime 3792069859890332368844120560944182711 :=
  lower_lucas _ 122 11 [2, 5, 127, 4463, 5671943379967, 117954315562317713]
    (prCons pc0 (prCons pc2 (prCons pc30 (prCons pc418 (prCons pc1859 (prCons pc1985 prNil)))))) (by decide +kernel)
private theorem pc2155 : Nat.Prime 3876684686928580535690628042957820187 :=
  lower_lucas _ 122 2 [2, 401657471, 548904101, 8791807250636729783]
    (prCons pc0 (prCons pc1567 (prCons pc1585 (prCons pc2030 prNil)))) (by decide +kernel)
private theorem pc2156 : Nat.Prime 4525283855361410638832053239292705469 :=
  lower_lucas _ 122 2 [2, 272257, 649577, 6396996910672569605484503]
    (prCons pc0 (prCons pc1057 (prCons pc1156 (prCons pc2081 prNil)))) (by decide +kernel)
private theorem pc2157 : Nat.Prime 5733503900610107058386787954095787869 :=
  lower_lucas _ 123 2 [2, 97, 28351, 4961054419, 105062084630691645619]
    (prCons pc0 (prCons pc24 (prCons pc760 (prCons pc1673 (prCons pc2044 prNil))))) (by decide +kernel)
private theorem pc2158 : Nat.Prime 11111111111111011111111111111111111111 :=
  lower_lucas _ 124 3 [2, 3, 5, 11, 223, 78229, 23827906652643024892817221]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc47 (prCons pc895 (prCons pc2088 prNil))))))) (by decide +kernel)
private theorem pc2159 : Nat.Prime 14613256181392437241067860496807239613 :=
  lower_lucas _ 124 2 [2, 3203, 1140591334794913927651253551108901]
    (prCons pc0 (prCons pc355 (prCons pc2130 prNil))) (by decide +kernel)
private theorem pc2160 : Nat.Prime 22312764859302666727741256374296124207 :=
  lower_lucas _ 125 6 [2, 3, 331, 32603, 344601037420250293102251854357]
    (prCons pc0 (prCons pc1 (prCons pc66 (prCons pc775 (prCons pc2109 prNil))))) (by decide +kernel)
private theorem pc2161 : Nat.Prime 34719782853380947692503080563509928731 :=
  lower_lucas _ 125 2 [2, 5, 89, 9967, 3914015447987453844033972847871]
    (prCons pc0 (prCons pc2 (prCons pc23 (prCons pc578 (prCons pc2113 prNil))))) (by decide +kernel)
private theorem pc2162 : Nat.Prime 40428400352907592360600955234157860977 :=
  lower_lucas _ 125 5 [2, 3, 283, 6379, 3966433, 47422590121, 2480395241437]
    (prCons pc0 (prCons pc1 (prCons pc60 (prCons pc491 (prCons pc1296 (prCons pc1745 (prCons pc1846 prNil))))))) (by decide +kernel)
private theorem pc2163 : Nat.Prime 42383488882622692995859150241169591787 :=
  lower_lucas _ 125 2 [2, 3, 11, 163, 359, 2381, 44343029, 859014695796363097]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc37 (prCons pc71 (prCons pc303 (prCons pc1452 (prCons pc2012 prNil)))))))) (by decide +kernel)
private theorem pc2164 : Nat.Prime 48408600812395859397254375492021055203 :=
  lower_lucas _ 126 2 [2, 23, 17066653, 167809769, 367450718042092330091]
    (prCons pc0 (prCons pc8 (prCons pc1390 (prCons pc1513 (prCons pc2050 prNil))))) (by decide +kernel)
private theorem pc2165 : Nat.Prime 52940995741945990851331794998623739183 :=
  lower_lucas _ 126 5 [2, 11, 1121341704648377, 2146008560446583381453]
    (prCons pc0 (prCons pc4 (prCons pc1940 (prCons pc2058 prNil)))) (by decide +kernel)
private theorem pc2166 : Nat.Prime 111111111111111111111111111111111111131 :=
  lower_lucas _ 127 2 [2, 5, 13, 31, 12549383392321709968941531042343]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc10 (prCons pc2116 prNil))))) (by decide +kernel)
private theorem pc2167 : Nat.Prime 130267014060094464614268085686111129659 :=
  lower_lucas _ 127 2 [2, 7, 127, 151, 1613, 300809388758386398948998396047]
    (prCons pc0 (prCons pc3 (prCons pc30 (prCons pc35 (prCons pc236 (prCons pc2108 prNil)))))) (by decide +kernel)
private theorem pc2168 : Nat.Prime 133876589155816000366447538245776745243 :=
  lower_lucas _ 127 2 [2, 3, 22312764859302666727741256374296124207]
    (prCons pc0 (prCons pc1 (prCons pc2160 prNil))) (by decide +kernel)
private theorem pc2169 : Nat.Prime 164044702176889384684788152692809921439 :=
  lower_lucas _ 127 6 [2, 3, 7, 103079, 3464253939763, 10937876181589230007]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc925 (prCons pc1854 (prCons pc2033 prNil)))))) (by decide +kernel)
private theorem pc2170 : Nat.Prime 197742422223653877715057836296879240957 :=
  lower_lucas _ 128 2 [2, 13, 1153, 118163, 27911661539963995413259449977]
    (prCons pc0 (prCons pc5 (prCons pc185 (prCons pc946 (prCons pc2101 prNil))))) (by decide +kernel)
private theorem pc2171 : Nat.Prime 1111111111111111111111111117111111111111 :=
  lower_lucas _ 130 6 [2, 3, 5, 71, 3232511, 53791867372078304278466009159]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc19 (prCons pc1282 (prCons pc2103 prNil)))))) (by decide +kernel)
private theorem pc2172 : Nat.Prime 2327023029607393052869017628917289589263 :=
  lower_lucas _ 131 3 [2, 3, 61, 8530451, 248442761884935538404075939769]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc1346 (prCons pc2106 prNil))))) (by decide +kernel)
private theorem pc2173 : Nat.Prime 4224347233598966750967362969769112071227 :=
  lower_lucas _ 132 2 [2, 84463, 261281, 717936767, 133311951554191837613]
    (prCons pc0 (prCons pc903 (prCons pc1053 (prCons pc1601 (prCons pc2046 prNil))))) (by decide +kernel)
private theorem pc2174 : Nat.Prime 6047995790874768864885111465396126619373 :=
  lower_lucas _ 133 2 [2, 567107, 475197721, 1219658124859, 4600171453091]
    (prCons pc0 (prCons pc1144 (prCons pc1574 (prCons pc1832 (prCons pc1857 prNil))))) (by decide +kernel)
private theorem pc2175 : Nat.Prime 11111111111111111111111111111111111611111 :=
  lower_lucas _ 134 19 [2, 3, 5, 311, 787, 80629, 149711, 41786392085941336711513]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc63 (prCons pc136 (prCons pc896 (prCons pc975 (prCons pc2070 prNil)))))))) (by decide +kernel)
private theorem pc2176 : Nat.Prime 17005848311234233483494973921531614722303 :=
  lower_lucas _ 134 5 [2, 43, 197742422223653877715057836296879240957]
    (prCons pc0 (prCons pc13 (prCons pc2170 prNil))) (by decide +kernel)
private theorem pc2177 : Nat.Prime 21725579783779337725337908854563322524101 :=
  lower_lucas _ 134 2 [2, 3, 5, 7001, 10344036463257314538560162288512747]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc513 (prCons pc2136 prNil))))) (by decide +kernel)
private theorem pc2178 : Nat.Prime 28845187477830302443546498944838911267923 :=
  lower_lucas _ 135 2 [2, 61, 607, 389515589675511146508581561358453443]
    (prCons pc0 (prCons pc17 (prCons pc110 (prCons pc2147 prNil)))) (by decide +kernel)
private theorem pc2179 : Nat.Prime 50145252405963305974980481576674800907731 :=
  lower_lucas _ 136 2 [2, 5, 61, 9551, 8606986892791812371373091406903543]
    (prCons pc0 (prCons pc2 (prCons pc17 (prCons pc572 (prCons pc2135 prNil))))) (by decide +kernel)
private theorem pc2180 : Nat.Prime 111101111111111111111111111111111111111111 :=
  lower_lucas _ 137 7 [2, 5, 11, 31, 101, 18397, 35759, 37039, 13238873215235123155643]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc10 (prCons pc25 (prCons pc696 (prCons pc784 (prCons pc791 (prCons pc2065 prNil))))))))) (by decide +kernel)
private theorem pc2181 : Nat.Prime 366378058504841340893083917888247038271663 :=
  lower_lucas _ 139 3 [2, 3, 7, 17, 4703, 6277451057, 17380926820367989807673573]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 (prCons pc432 (prCons pc1683 (prCons pc2086 prNil))))))) (by decide +kernel)
private theorem pc2182 : Nat.Prime 644040117513107033052941415632133425034097 :=
  lower_lucas _ 139 5 [2, 3, 103, 130267014060094464614268085686111129659]
    (prCons pc0 (prCons pc1 (prCons pc26 (prCons pc2167 prNil)))) (by decide +kernel)
private theorem pc2183 : Nat.Prime 765509250585948121486354961748465791273393 :=
  lower_lucas _ 140 3 [2, 103, 157, 70997, 6412296810021049, 6498901713468149]
    (prCons pc0 (prCons pc26 (prCons pc36 (prCons pc881 (prCons pc1962 (prCons pc1963 prNil)))))) (by decide +kernel)
private theorem pc2184 : Nat.Prime 1111111111111111111111111111111111141111111 :=
  lower_lucas _ 140 6 [2, 3, 5, 41, 29179, 9442091, 3743610467, 291945567428497813]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 (prCons pc765 (prCons pc1351 (prCons pc1664 (prCons pc1993 prNil)))))))) (by decide +kernel)
private theorem pc2185 : Nat.Prime 2433424486981191161773062190469926146296849 :=
  lower_lucas _ 141 3 [2, 2135729, 71211764430938779035550103456183057]
    (prCons pc0 (prCons pc1246 (prCons pc2142 prNil))) (by decide +kernel)
private theorem pc2186 : Nat.Prime 5456777753698399590592011739443497262390461 :=
  lower_lucas _ 142 2 [2, 5, 61, 4423, 43283, 23363727986258443499669259878227]
    (prCons pc0 (prCons pc2 (prCons pc17 (prCons pc415 (prCons pc812 (prCons pc2118 prNil)))))) (by decide +kernel)
private theorem pc2187 : Nat.Prime 7824568564817291381499750160552603699554443 :=
  lower_lucas _ 143 2 [2, 7, 144169, 3876684686928580535690628042957820187]
    (prCons pc0 (prCons pc3 (prCons pc968 (prCons pc2155 prNil)))) (by decide +kernel)
private theorem pc2188 : Nat.Prime 11111111111111111111111111111110111111111111 :=
  lower_lucas _ 143 3 [2, 3, 5, 29, 5323, 2399284629294929423842986975003317011]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc450 (prCons pc2152 prNil)))))) (by decide +kernel)
private theorem pc2189 : Nat.Prime 11597514189450086930141259517129511455545101 :=
  lower_lucas _ 144 3 [2, 5, 563, 3821, 4643, 44870363, 258774342243530252851693]
    (prCons pc0 (prCons pc2 (prCons pc102 (prCons pc388 (prCons pc427 (prCons pc1454 (prCons pc2074 prNil))))))) (by decide +kernel)
private theorem pc2190 : Nat.Prime 11764208477996555504167413188166153284951479 :=
  lower_lucas _ 144 6 [2, 3, 13, 33329, 4525283855361410638832053239292705469]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc778 (prCons pc2156 prNil))))) (by decide +kernel)
private theorem pc2191 : Nat.Prime 12686657017818910345802218338549010424030233 :=
  lower_lucas _ 144 5 [2, 3, 7, 11, 1910567, 57035126669007380450734205898829]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc1236 (prCons pc2121 prNil)))))) (by decide +kernel)
private theorem pc2192 : Nat.Prime 21016681192218217725865296248006662840463671 :=
  lower_lucas _ 144 3 [2, 3, 5, 591067, 395079880814756622361956263428053989]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1151 (prCons pc2148 prNil))))) (by decide +kernel)
private theorem pc2193 : Nat.Prime 26079866802703387147828993058136068269500953 :=
  lower_lucas _ 145 3 [2, 2651717, 95466083, 12877723778704153416919078829]
    (prCons pc0 (prCons pc1264 (prCons pc1484 (prCons pc2098 prNil)))) (by decide +kernel)
private theorem pc2194 : Nat.Prime 44253067403461125218067512551610106721605253 :=
  lower_lucas _ 145 2 [2, 3, 37, 72615674311, 152506208847251182873616518417]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc1757 (prCons pc2104 prNil))))) (by decide +kernel)
private theorem pc2195 : Nat.Prime 52782656716259175218620975881007908480230561 :=
  lower_lucas _ 146 11 [2, 5, 13, 41, 4730009, 130852518861717299048624826167653]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc12 (prCons pc1313 (prCons pc2124 prNil)))))) (by decide +kernel)
private theorem pc2196 : Nat.Prime 111111111111111111111111111111111111111151111 :=
  lower_lucas _ 147 3 [2, 3, 5, 7, 389, 2371, 77470721, 7404904172828233502802168709]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc76 (prCons pc301 (prCons pc1475 (prCons pc2097 prNil)))))))) (by decide +kernel)
private theorem pc2197 : Nat.Prime 203428758684877579917397228414559603781466549 :=
  lower_lucas _ 148 7 [2, 3, 13, 665301179, 653353471355785716464909741696059]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1595 (prCons pc2127 prNil))))) (by decide +kernel)
private theorem pc2198 : Nat.Prime 376822833353493354917745227821432703021813897 :=
  lower_lucas _ 149 3 [2, 13, 29, 37, 83, 167, 1201, 1259, 174487, 4830094271, 191171067611131]
    (prCons pc0 (prCons pc5 (prCons pc9 (prCons pc11 (prCons pc22 (prCons pc38 (prCons pc190 (prCons pc195 (prCons pc996 (prCons pc1672 (prCons pc1923 prNil))))))))))) (by decide +kernel)
private theorem pc2199 : Nat.Prime 571705893079477439837205150879974259456223379 :=
  lower_lucas _ 149 2 [2, 11, 562781, 1957911758761787, 23583998935479232648117]
    (prCons pc0 (prCons pc4 (prCons pc1143 (prCons pc1951 (prCons pc2069 prNil))))) (by decide +kernel)
private theorem pc2200 : Nat.Prime 695908959249525600673501315060062106691004239 :=
  lower_lucas _ 149 7 [2, 37, 73, 239, 7949, 67809017202623891853831763723623329]
    (prCons pc0 (prCons pc11 (prCons pc20 (prCons pc51 (prCons pc540 (prCons pc2141 prNil)))))) (by decide +kernel)
private theorem pc2201 : Nat.Prime 1111111111111111111111111111111111181111111111 :=
  lower_lucas _ 150 23 [2, 5, 13, 163, 1297, 40428400352907592360600955234157860977]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc37 (prCons pc200 (prCons pc2162 prNil)))))) (by decide +kernel)
private theorem pc2202 : Nat.Prime 3077039604261317333413550478275221438306241317 :=
  lower_lucas _ 152 2 [2, 3, 19695135291020713, 13019456999550639565002291211]
    (prCons pc0 (prCons pc1 (prCons pc1974 (prCons pc2099 prNil)))) (by decide +kernel)
private theorem pc2203 : Nat.Prime 11111111111111111131111111111111111111111111111 :=
  lower_lucas _ 153 6 [2, 3, 5, 29, 751, 17005848311234233483494973921531614722303]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc131 (prCons pc2176 prNil)))))) (by decide +kernel)
private theorem pc2204 : Nat.Prime 12893601651734026819173431660238795618376994077 :=
  lower_lucas _ 154 2 [2, 3, 641, 5167, 64921, 22911012413, 218105707225762595456183]
    (prCons pc0 (prCons pc1 (prCons pc115 (prCons pc443 (prCons pc870 (prCons pc1719 (prCons pc2073 prNil))))))) (by decide +kernel)
private theorem pc2205 : Nat.Prime 21712810179356066755018633590837260276981070509 :=
  lower_lucas _ 154 2 [2, 156343217, 34719782853380947692503080563509928731]
    (prCons pc0 (prCons pc1509 (prCons pc2161 prNil))) (by decide +kernel)
private theorem pc2206 : Nat.Prime 32226722051078871813578978338429728115113474677 :=
  lower_lucas _ 155 2 [2, 439, 2287, 38516381, 5095028569621, 40891529917434390533]
    (prCons pc0 (prCons pc84 (prCons pc296 (prCons pc1441 (prCons pc1858 (prCons pc2041 prNil)))))) (by decide +kernel)
private theorem pc2207 : Nat.Prime 111111111111111111111111111111111113111111111111 :=
  lower_lucas _ 157 7 [2, 5, 1039, 3413, 10513, 298043043991389292552583282544814421]
    (prCons pc0 (prCons pc2 (prCons pc169 (prCons pc369 (prCons pc588 (prCons pc2145 prNil)))))) (by decide +kernel)
private theorem pc2208 : Nat.Prime 147372197368108374626459885550103915747252433303 :=
  lower_lucas _ 157 5 [2, 431, 5927, 28845187477830302443546498944838911267923]
    (prCons pc0 (prCons pc82 (prCons pc474 (prCons pc2178 prNil)))) (by decide +kernel)
private theorem pc2209 : Nat.Prime 160461429465452537403418536796682481470499962477 :=
  lower_lucas _ 157 2 [2, 13, 151, 710053, 1056753619, 57581783057, 472977788600820287]
    (prCons pc0 (prCons pc5 (prCons pc35 (prCons pc1163 (prCons pc1617 (prCons pc1752 (prCons pc2002 prNil))))))) (by decide +kernel)
private theorem pc2210 : Nat.Prime 360671449093448134660694756552603252105442774671 :=
  lower_lucas _ 158 11 [2, 5, 193, 32593751, 5733503900610107058386787954095787869]
    (prCons pc0 (prCons pc2 (prCons pc43 (prCons pc1431 (prCons pc2157 prNil))))) (by decide +kernel)
private theorem pc2211 : Nat.Prime 419237061873620778645546132577825827430968966541 :=
  lower_lucas _ 159 6 [2, 3, 5, 13, 174948331823, 3072240855673175604811437996580591]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc1781 (prCons pc2132 prNil)))))) (by decide +kernel)
private theorem pc2212 : Nat.Prime 1111111111111111111117111111111111111111111111111 :=
  lower_lucas _ 160 6 [2, 3, 5, 23, 3696097, 48408600812395859397254375492021055203]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc1290 (prCons pc2164 prNil)))))) (by decide +kernel)
private theorem pc2213 : Nat.Prime 1401312974104011274435615616910101652310694432111 :=
  lower_lucas _ 160 7 [2, 5, 7, 45119, 439157, 198195883, 5671166723, 898857370292567159]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc816 (prCons pc1122 (prCons pc1528 (prCons pc1679 (prCons pc2013 prNil)))))))) (by decide +kernel)
private theorem pc2214 : Nat.Prime 1493683930898619467202736305902809737736040743771 :=
  lower_lucas _ 161 3 [2, 3, 5, 43, 53, 18457, 14613256181392437241067860496807239613]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 (prCons pc15 (prCons pc699 (prCons pc2159 prNil))))))) (by decide +kernel)
private theorem pc2215 : Nat.Prime 5025516153424831156054014611665400239360037493599 :=
  lower_lucas _ 162 11 [2, 7, 13, 23, 421, 118093, 981370717, 13084143899, 1880601556341598757]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc8 (prCons pc81 (prCons pc945 (prCons pc1614 (prCons pc1700 (prCons pc2016 prNil))))))))) (by decide +kernel)
private theorem pc2216 : Nat.Prime 11111101111111111111111111111111111111111111111111 :=
  lower_lucas _ 163 6 [2, 3, 5, 7, 11, 13, 37, 47, 1297, 164044702176889384684788152692809921439]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc11 (prCons pc14 (prCons pc200 (prCons pc2169 prNil)))))))))) (by decide +kernel)
private theorem pc2217 : Nat.Prime 18715729717702738150431398122378981702405605202061 :=
  lower_lucas _ 164 3 [2, 5, 23, 21717803, 580017367, 3229922086140900162130733600261]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc1403 (prCons pc1589 (prCons pc2112 prNil)))))) (by decide +kernel)
private theorem pc2218 : Nat.Prime 80680972548979194887415272689980641050540527035561 :=
  lower_lucas _ 166 3 [2, 5, 92840989, 21725579783779337725337908854563322524101]
    (prCons pc0 (prCons pc2 (prCons pc1482 (prCons pc2177 prNil)))) (by decide +kernel)
private theorem pc2219 : Nat.Prime 111111111111111111111111111111111111111111181111111 :=
  lower_lucas _ 167 6 [2, 3, 5, 439, 3467, 2433424486981191161773062190469926146296849]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc84 (prCons pc373 (prCons pc2185 prNil)))))) (by decide +kernel)
private theorem pc2220 : Nat.Prime 480050543473942180729179097525963557802672360547939 :=
  lower_lucas _ 169 2 [2, 101, 151, 150649, 2056457353, 190002075605609, 267371026244846003]
    (prCons pc0 (prCons pc25 (prCons pc35 (prCons pc976 (prCons pc1648 (prCons pc1922 (prCons pc1992 prNil))))))) (by decide +kernel)
private theorem pc2221 : Nat.Prime 519024712237070853108792999810201769760629068101003 :=
  lower_lucas _ 169 2 [2, 31, 157, 811, 376964733911, 174411500145202299238195640261443]
    (prCons pc0 (prCons pc10 (prCons pc36 (prCons pc139 (prCons pc1799 (prCons pc2125 prNil)))))) (by decide +kernel)
private theorem pc2222 : Nat.Prime 806472374033751616039208153424602167878403176061177 :=
  lower_lucas _ 170 5 [2, 3, 23, 1433, 1524143, 618624644503, 1081312675317957468342693859]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc212 (prCons pc1221 (prCons pc1810 (prCons pc2094 prNil))))))) (by decide +kernel)
private theorem pc2223 : Nat.Prime 1111111111111111111111111111111111111111211111111111 :=
  lower_lucas _ 170 29 [2, 5, 71, 4153, 376822833353493354917745227821432703021813897]
    (prCons pc0 (prCons pc2 (prCons pc19 (prCons pc402 (prCons pc2198 prNil))))) (by decide +kernel)
private theorem pc2224 : Nat.Prime 3034247554851610123463532895794836317515800844127669 :=
  lower_lucas _ 172 2 [2, 3, 13, 37, 13212958621, 30753530333, 1293688256239136919036164983]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc11 (prCons pc1703 (prCons pc1730 (prCons pc2095 prNil))))))) (by decide +kernel)
private theorem pc2225 : Nat.Prime 6875846639747642277103207443258277388100944171199131 :=
  lower_lucas _ 173 2 [2, 5, 37, 271, 18749, 13998601, 56436271, 243829541, 18986625797855722621]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc57 (prCons pc702 (prCons pc1379 (prCons pc1462 (prCons pc1540 (prCons pc2039 prNil))))))))) (by decide +kernel)
private theorem pc2226 : Nat.Prime 11911111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 173 6 [2, 3, 5, 1181, 6704267, 50145252405963305974980481576674800907731]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc188 (prCons pc1337 (prCons pc2179 prNil)))))) (by decide +kernel)
private theorem pc2227 : Nat.Prime 19254117785859976164818985828585959954444428644786721 :=
  lower_lucas _ 174 7 [2, 3, 5, 163, 563, 82068430943, 5326111541349428371523904761113417]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc37 (prCons pc102 (prCons pc1761 (prCons pc2134 prNil))))))) (by decide +kernel)
private theorem pc2228 : Nat.Prime 79829515223176393555274946313450444360006703717535467 :=
  lower_lucas _ 176 2 [2, 167, 41351, 293257, 163407481, 26348640349, 4577754269142549405353]
    (prCons pc0 (prCons pc38 (prCons pc807 (prCons pc1069 (prCons pc1510 (prCons pc1723 (prCons pc2063 prNil))))))) (by decide +kernel)
private theorem pc2229 : Nat.Prime 107316420218153995014855109810857705339268910008950409 :=
  lower_lucas _ 177 19 [2, 3, 39341, 2549597, 299168043319, 49670844687806626339432441303]
    (prCons pc0 (prCons pc1 (prCons pc802 (prCons pc1259 (prCons pc1793 (prCons pc2102 prNil)))))) (by decide +kernel)
private theorem pc2230 : Nat.Prime 111111111111111111111101111111111111111111111111111111 :=
  lower_lucas _ 177 7 [2, 5, 11, 653, 255764429, 6047995790874768864885111465396126619373]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc117 (prCons pc1546 (prCons pc2174 prNil)))))) (by decide +kernel)
private theorem pc2231 : Nat.Prime 208447941506061007601838473659851010820988334665409063 :=
  lower_lucas _ 178 3 [2, 3, 37, 1723, 7547, 117517, 2965052183, 90038643571, 2301563851149019861]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc248 (prCons pc528 (prCons pc943 (prCons pc1658 (prCons pc1767 (prCons pc2017 prNil))))))))) (by decide +kernel)
private theorem pc2232 : Nat.Prime 486399911698564438467403274118306965797779556598870999 :=
  lower_lucas _ 179 11 [2, 11, 23, 103, 787626107, 1192473413, 9936580103080640806554355119671]
    (prCons pc0 (prCons pc4 (prCons pc8 (prCons pc26 (prCons pc1603 (prCons pc1622 (prCons pc2115 prNil))))))) (by decide +kernel)
private theorem pc2233 : Nat.Prime 489580459462430614225894108433643810182659168609313737 :=
  lower_lucas _ 179 5 [2, 3, 2927, 164434676311, 42383488882622692995859150241169591787]
    (prCons pc0 (prCons pc1 (prCons pc338 (prCons pc1780 (prCons pc2163 prNil))))) (by decide +kernel)
private theorem pc2234 : Nat.Prime 813574796168443472005775989249589423319157824221196929 :=
  lower_lucas _ 180 3 [2, 15161, 419237061873620778645546132577825827430968966541]
    (prCons pc0 (prCons pc661 (prCons pc2211 prNil))) (by decide +kernel)
private theorem pc2235 : Nat.Prime 1111111111111111111111111111111111711111111111111111111 :=
  lower_lucas _ 180 6 [2, 3, 5, 15017, 18286613, 40140578801, 5722371662951, 587164904211021047]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc658 (prCons pc1394 (prCons pc1743 (prCons pc1860 (prCons pc2007 prNil)))))))) (by decide +kernel)
private theorem pc2236 : Nat.Prime 4275344653728984133751342382083563363230203846341943183 :=
  lower_lucas _ 182 5 [2, 11, 35420962571, 182574282617, 30050277584210121116279695844983]
    (prCons pc0 (prCons pc4 (prCons pc1737 (prCons pc1782 (prCons pc2120 prNil))))) (by decide +kernel)
private theorem pc2237 : Nat.Prime 11111111111111111111111111111111111111111111111111111141 :=
  lower_lucas _ 183 2 [2, 5, 29, 31, 347, 1447, 4447, 108439, 2552214453740709628780845427681223819]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc10 (prCons pc68 (prCons pc214 (prCons pc416 (prCons pc933 (prCons pc2153 prNil))))))))) (by decide +kernel)
private theorem pc2238 : Nat.Prime 12303542538258914654294159588645730673152918853989316313 :=
  lower_lucas _ 184 3 [2, 1907, 806472374033751616039208153424602167878403176061177]
    (prCons pc0 (prCons pc266 (prCons pc2222 prNil))) (by decide +kernel)
private theorem pc2239 : Nat.Prime 12446231657144270401048194075548433550129373193456410849 :=
  lower_lucas _ 184 3 [2, 8789102363, 44253067403461125218067512551610106721605253]
    (prCons pc0 (prCons pc1693 (prCons pc2194 prNil))) (by decide +kernel)
private theorem pc2240 : Nat.Prime 111111111111111111111111111111111111111111111611111111111 :=
  lower_lucas _ 187 37 [2, 5, 13, 719, 247001, 3586859, 18263761, 50376169, 1458333589512210893020823]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc126 (prCons pc1045 (prCons pc1287 (prCons pc1393 (prCons pc1457 (prCons pc2079 prNil))))))))) (by decide +kernel)
private theorem pc2241 : Nat.Prime 141057829337235557124118617912566997179266586743300564189 :=
  lower_lucas _ 187 6 [2, 3, 73, 163, 571, 941323, 3153571, 21585610192270535982588244227242591]
    (prCons pc0 (prCons pc1 (prCons pc20 (prCons pc37 (prCons pc104 (prCons pc1188 (prCons pc1281 (prCons pc2138 prNil)))))))) (by decide +kernel)
private theorem pc2242 : Nat.Prime 182978640447300788212129469608006445668753339533116574071 :=
  lower_lucas _ 187 11 [2, 5, 457, 1123, 16061, 75166416671, 29533030295530594711353081160688527]
    (prCons pc0 (prCons pc2 (prCons pc87 (prCons pc182 (prCons pc669 (prCons pc1758 (prCons pc2139 prNil))))))) (by decide +kernel)
private theorem pc2243 : Nat.Prime 279243644250671024656351762204449654371303449603939063567 :=
  lower_lucas _ 188 6 [2, 3, 11, 53, 79829515223176393555274946313450444360006703717535467]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc15 (prCons pc2228 prNil))))) (by decide +kernel)
private theorem pc2244 : Nat.Prime 511385256208604700639217348997942045446476053915715700709 :=
  lower_lucas _ 189 2 [2, 1559, 7741, 347167, 67102249, 195019571, 318269051, 7326506006708518781]
    (prCons pc0 (prCons pc229 (prCons pc534 (prCons pc1092 (prCons pc1470 (prCons pc1527 (prCons pc1557 (prCons pc2028 prNil)))))))) (by decide +kernel)
private theorem pc2245 : Nat.Prime 516748786606874415480354702723120688272422591867551285147 :=
  lower_lucas _ 189 2 [2, 3, 7, 12303542538258914654294159588645730673152918853989316313]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc2238 prNil)))) (by decide +kernel)
private theorem pc2246 : Nat.Prime 1111111112111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 190 13 [2, 5, 11, 3329, 3034247554851610123463532895794836317515800844127669]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc363 (prCons pc2224 prNil))))) (by decide +kernel)
private theorem pc2247 : Nat.Prime 2997211319418292401631508519432958479838477012369307211743 :=
  lower_lucas _ 191 3 [2, 3, 7, 484230917, 147372197368108374626459885550103915747252433303]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1576 (prCons pc2208 prNil))))) (by decide +kernel)
private theorem pc2248 : Nat.Prime 3356080883723074326864325370014082920724524793200516026421 :=
  lower_lucas _ 192 6 [2, 3, 5, 61, 193, 2155224173, 28326452743, 77823253483089113120774746891181]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc17 (prCons pc43 (prCons pc1650 (prCons pc1726 (prCons pc2123 prNil)))))))) (by decide +kernel)
private theorem pc2249 : Nat.Prime 7582358927382429234274926621212719646134495754498168780291 :=
  lower_lucas _ 193 2 [2, 5, 17, 196429, 48204751811, 267500158540309, 17609049603550265108597647]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc1015 (prCons pc1746 (prCons pc1924 (prCons pc2087 prNil))))))) (by decide +kernel)
private theorem pc2250 : Nat.Prime 11111111111111311111111111111111111111111111111111111111111 :=
  lower_lucas _ 193 15 [2, 3, 5, 13, 953, 12597971, 793212222589, 2991644474949421391247113498686607]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc158 (prCons pc1363 (prCons pc1821 (prCons pc2131 prNil)))))))) (by decide +kernel)
private theorem pc2251 : Nat.Prime 12871401683218079803585849074369640209278985267519023026811 :=
  lower_lucas _ 194 6 [2, 5, 6327228149269, 203428758684877579917397228414559603781466549]
    (prCons pc0 (prCons pc2 (prCons pc1866 (prCons pc2197 prNil)))) (by decide +kernel)
private theorem pc2252 : Nat.Prime 15833653145674889983249337687617022573061666818755779316211 :=
  lower_lucas _ 194 2 [2, 5, 7, 307, 1951, 427751017, 1170757363, 754100959806935613063832756440349]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc62 (prCons pc270 (prCons pc1569 (prCons pc1621 (prCons pc2128 prNil)))))))) (by decide +kernel)
private theorem pc2253 : Nat.Prime 29972113194182924016315085194329584798384770123693072117431 :=
  lower_lucas _ 195 7 [2, 5, 2997211319418292401631508519432958479838477012369307211743]
    (prCons pc0 (prCons pc2 (prCons pc2247 prNil))) (by decide +kernel)
private theorem pc2254 : Nat.Prime 30700511537246784314909227090842942686092731986395864421957 :=
  lower_lucas _ 195 3 [2, 7, 13, 5077421, 8132617, 12678847, 161098305443042479644841676833649801]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc1318 (prCons pc1344 (prCons pc1366 (prCons pc2144 prNil))))))) (by decide +kernel)
private theorem pc2255 : Nat.Prime 111111111111111111111111111111111111111111111111111151111111 :=
  lower_lucas _ 197 12 [2, 3, 5, 13, 1453609, 5025516153424831156054014611665400239360037493599]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc1216 (prCons pc2215 prNil)))))) (by decide +kernel)
private theorem pc2256 : Nat.Prime 1111111111111111111111111111111111111111181111111111111111111 :=
  lower_lucas _ 200 13 [2, 5, 7, 223, 237053, 230535869, 299644780752139, 4346742439588489660447090837]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc47 (prCons pc1042 (prCons pc1537 (prCons pc1925 (prCons pc2096 prNil)))))))) (by decide +kernel)
private theorem pc2257 : Nat.Prime 1124922988730611827175433713913575307967358797313576015912151 :=
  lower_lucas _ 200 7 [2, 5, 13, 100847, 23185237, 1084324513, 51539697389, 13244445247179454011553457]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc922 (prCons pc1408 (prCons pc1620 (prCons pc1748 (prCons pc2085 prNil)))))))) (by decide +kernel)
private theorem pc2258 : Nat.Prime 1837436610610102467942568120416185375704443622772532698417647 :=
  lower_lucas _ 201 3 [2, 3, 35663137, 174848857, 5456777753698399590592011739443497262390461]
    (prCons pc0 (prCons pc1 (prCons pc1437 (prCons pc1515 (prCons pc2186 prNil))))) (by decide +kernel)
private theorem pc2259 : Nat.Prime 6574621959237343852728468113083497698882314266929651580539119 :=
  lower_lucas _ 203 3 [2, 3, 157, 423133, 467368049, 11764208477996555504167413188166153284951479]
    (prCons pc0 (prCons pc1 (prCons pc36 (prCons pc1116 (prCons pc1573 (prCons pc2190 prNil)))))) (by decide +kernel)
private theorem pc2260 : Nat.Prime 7858755254144847024118759591262030008283010475414802220043651 :=
  lower_lucas _ 203 10 [2, 3, 5, 59, 1378788245987017, 644040117513107033052941415632133425034097]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc16 (prCons pc1942 (prCons pc2182 prNil)))))) (by decide +kernel)
private theorem pc2261 : Nat.Prime 11111111111111111111011111111111111111111111111111111111111111 :=
  lower_lucas _ 203 13 [2, 3, 5, 11, 41, 101, 271, 3541, 9091, 27961, 55897, 830447, 3756629, 191152515728455804990297]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc12 (prCons pc25 (prCons pc57 (prCons pc378 (prCons pc562 (prCons pc757 (prCons pc853 (prCons pc1175 (prCons pc1291 (prCons pc2072 prNil)))))))))))))) (by decide +kernel)
private theorem pc2262 : Nat.Prime 17159004986586078715380653141960412449033013168057539850082097 :=
  lower_lucas _ 204 3 [2, 5861, 182978640447300788212129469608006445668753339533116574071]
    (prCons pc0 (prCons pc471 (prCons pc2242 prNil))) (by decide +kernel)
private theorem pc2263 : Nat.Prime 50939994325600974008365969765690120284231054956994789548744257 :=
  lower_lucas _ 205 7 [2, 3, 29, 37, 11987, 6875846639747642277103207443258277388100944171199131]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc11 (prCons pc615 (prCons pc2225 prNil)))))) (by decide +kernel)
private theorem pc2264 : Nat.Prime 111111111111111111111111111111111111111111111111131111111111111 :=
  lower_lucas _ 207 17 [2, 5, 13, 269, 2447, 869299, 1493683930898619467202736305902809737736040743771]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc56 (prCons pc307 (prCons pc1179 (prCons pc2214 prNil))))))) (by decide +kernel)
private theorem pc2265 : Nat.Prime 592171730205508317546930077788213003015279636606021634392017139 :=
  lower_lucas _ 209 2 [2, 3, 31, 83, 5347, 17539, 2306159, 24404353, 11008806629837, 660153352998214320168653]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc22 (prCons pc451 (prCons pc687 (prCons pc1251 (prCons pc1410 (prCons pc1878 (prCons pc2078 prNil)))))))))) (by decide +kernel)
private theorem pc2266 : Nat.Prime 1086006861531993174527343601432228049107973239001579596728904897 :=
  lower_lucas _ 210 5 [2, 3, 179, 33251275429, 2374201064591, 44474389615091414681610384790202297]
    (prCons pc0 (prCons pc1 (prCons pc40 (prCons pc1733 (prCons pc1844 (prCons pc2140 prNil)))))) (by decide +kernel)
private theorem pc2267 : Nat.Prime 1111111111111111111111111112111111111111111111111111111111111111 :=
  lower_lucas _ 210 11 [2, 5, 11, 101, 709, 141057829337235557124118617912566997179266586743300564189]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc25 (prCons pc125 (prCons pc2241 prNil)))))) (by decide +kernel)
private theorem pc2268 : Nat.Prime 2549184826369099175921153696385499384827761861281896951527024149 :=
  lower_lucas _ 211 2 [2, 3, 89, 6617871151841, 360671449093448134660694756552603252105442774671]
    (prCons pc0 (prCons pc1 (prCons pc23 (prCons pc1867 (prCons pc2210 prNil))))) (by decide +kernel)
private theorem pc2269 : Nat.Prime 11111111111111111111111111111111111111111111111111111171111111111 :=
  lower_lucas _ 213 19 [2, 5, 13, 6574621959237343852728468113083497698882314266929651580539119]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc2259 prNil)))) (by decide +kernel)
private theorem pc2270 : Nat.Prime 15173370945291664898766334310604027345454665705239187807141266771 :=
  lower_lucas _ 214 10 [2, 5, 7, 11, 113, 53017, 675223097, 695908959249525600673501315060062106691004239]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc29 (prCons pc841 (prCons pc1597 (prCons pc2200 prNil)))))))) (by decide +kernel)
private theorem pc2271 : Nat.Prime 32896409099649104114400513971619801164315046105215656303062572693 :=
  lower_lucas _ 215 2 [2, 4079, 471589, 4275344653728984133751342382083563363230203846341943183]
    (prCons pc0 (prCons pc399 (prCons pc1128 (prCons pc2236 prNil)))) (by decide +kernel)
private theorem pc2272 : Nat.Prime 41561773602621065993833223414209524169439534052126185849757636751 :=
  lower_lucas _ 215 6 [2, 3, 5, 1321, 1932030400141, 21712810179356066755018633590837260276981070509]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc202 (prCons pc1841 (prCons pc2205 prNil)))))) (by decide +kernel)
private theorem pc2273 : Nat.Prime 91540062433810944481487163729415329049776254877286319357166999491 :=
  lower_lucas _ 216 2 [2, 5, 11, 31, 1777, 31468963, 480050543473942180729179097525963557802672360547939]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc10 (prCons pc254 (prCons pc1430 (prCons pc2220 prNil))))))) (by decide +kernel)
private theorem pc2274 : Nat.Prime 111111111111111111111111111111111111111111111111111111011111111111 :=
  lower_lucas _ 217 7 [2, 5, 11, 23, 4093, 8779, 493919, 3308629300959793, 67991347153352432128182504435433]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc8 (prCons pc401 (prCons pc554 (prCons pc1135 (prCons pc1959 (prCons pc2122 prNil))))))))) (by decide +kernel)
private theorem pc2275 : Nat.Prime 378168894727230374331323757913470785314406898543244889457961164037 :=
  lower_lucas _ 218 5 [2, 3, 13, 17, 16903, 179261, 1804501757, 26079866802703387147828993058136068269500953]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 (prCons pc682 (prCons pc1002 (prCons pc1642 (prCons pc2193 prNil)))))))) (by decide +kernel)
private theorem pc2276 : Nat.Prime 584795321637426900584796374269005847953216374269005847953216374269 :=
  lower_lucas _ 219 2 [2, 3, 19, 139, 5111893169, 7478116247952611, 482703292578213139057521352494675431]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc33 (prCons pc1674 (prCons pc1965 (prCons pc2149 prNil))))))) (by decide +kernel)
private theorem pc2277 : Nat.Prime 977292415593498852674926889227585663132252942124154278186103426247 :=
  lower_lucas _ 220 6 [2, 3, 37, 5813, 40463595101, 18715729717702738150431398122378981702405605202061]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc468 (prCons pc1744 (prCons pc2217 prNil)))))) (by decide +kernel)
private theorem pc2278 : Nat.Prime 1111111111111111111171111111111111111111111111111111111111111111111 :=
  lower_lucas _ 220 6 [2, 3, 5, 113, 391249, 279243644250671024656351762204449654371303449603939063567]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc29 (prCons pc1108 (prCons pc2243 prNil)))))) (by decide +kernel)
private theorem pc2279 : Nat.Prime 11111101111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 223 11 [2, 3, 5, 7, 11, 13, 37, 47881, 5400839, 30941821, 10048698436229309, 124371226649178256000130951]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc11 (prCons pc823 (prCons pc1322 (prCons pc1428 (prCons pc1969 (prCons pc2092 prNil)))))))))))) (by decide +kernel)
private theorem pc2280 : Nat.Prime 11385659340239411693956768382231139942066761749484289552062468316503 :=
  lower_lucas _ 223 5 [2, 6163, 24239, 77839, 489580459462430614225894108433643810182659168609313737]
    (prCons pc0 (prCons pc485 (prCons pc735 (prCons pc894 (prCons pc2233 prNil))))) (by decide +kernel)
private theorem pc2281 : Nat.Prime 14657476333151748292208278944043490415709207071261055421698463700787 :=
  lower_lucas _ 224 3 [2, 3, 7, 23, 15173370945291664898766334310604027345454665705239187807141266771]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc2270 prNil))))) (by decide +kernel)
private theorem pc2282 : Nat.Prime 27442475253783937949063639236987154446821154115034161529182287413617 :=
  lower_lucas _ 225 5 [2, 7, 167, 113989, 12871401683218079803585849074369640209278985267519023026811]
    (prCons pc0 (prCons pc3 (prCons pc38 (prCons pc940 (prCons pc2251 prNil))))) (by decide +kernel)
private theorem pc2283 : Nat.Prime 37925461953701022051894604966750731492374526060804194373459461486267 :=
  lower_lucas _ 225 2 [2, 41, 43, 2053, 7649, 53989308156491, 12686657017818910345802218338549010424030233]
    (prCons pc0 (prCons pc12 (prCons pc13 (prCons pc281 (prCons pc531 (prCons pc1903 (prCons pc2191 prNil))))))) (by decide +kernel)
private theorem pc2284 : Nat.Prime 111111111111111111111111311111111111111111111111111111111111111111111 :=
  lower_lucas _ 227 19 [2, 5, 19, 584795321637426900584796374269005847953216374269005847953216374269]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc2276 prNil)))) (by decide +kernel)
private theorem pc2285 : Nat.Prime 1111111111111111111111111111111111115111111111111111111111111111111111 :=
  lower_lucas _ 230 13 [2, 5, 7, 2251, 435181, 29078971, 71215511, 7824568564817291381499750160552603699554443]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc294 (prCons pc1120 (prCons pc1424 (prCons pc1471 (prCons pc2187 prNil)))))))) (by decide +kernel)
private theorem pc2286 : Nat.Prime 1194649617203513301852446926650252065135037200007534469308992944287157 :=
  lower_lucas _ 230 5 [2, 3, 56039, 592171730205508317546930077788213003015279636606021634392017139]
    (prCons pc0 (prCons pc1 (prCons pc854 (prCons pc2265 prNil)))) (by decide +kernel)
private theorem pc2287 : Nat.Prime 6327430481279083023791093467298822240869140693462217088080799717382473 :=
  lower_lucas _ 232 5 [2, 7, 1483377949, 133602068202509, 50453063199032799131, 11300217855626012021793797]
    (prCons pc0 (prCons pc3 (prCons pc1636 (prCons pc1915 (prCons pc2043 (prCons pc2084 prNil)))))) (by decide +kernel)
private theorem pc2288 : Nat.Prime 10226387836770371994390434968877456379015894786387150366939386252248609 :=
  lower_lucas _ 233 7 [2, 3, 109, 977292415593498852674926889227585663132252942124154278186103426247]
    (prCons pc0 (prCons pc1 (prCons pc28 (prCons pc2277 prNil)))) (by decide +kernel)
private theorem pc2289 : Nat.Prime 11111111111111111111111111111111111111111111117111111111111111111111111 :=
  lower_lucas _ 233 7 [2, 5, 7, 577, 104759, 3062509, 5343727, 160461429465452537403418536796682481470499962477]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc105 (prCons pc928 (prCons pc1279 (prCons pc1321 (prCons pc2209 prNil)))))))) (by decide +kernel)
private theorem pc2290 : Nat.Prime 100110149725803805638184155936529139422003570211644621258456984484874817 :=
  lower_lucas _ 236 5 [2, 3, 19, 27442475253783937949063639236987154446821154115034161529182287413617]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc2282 prNil)))) (by decide +kernel)
private theorem pc2291 : Nat.Prime 111111111111111111111111111111113111111111111111111111111111111111111111 :=
  lower_lucas _ 237 11 [2, 5, 241, 10559, 2819711, 2983493, 519024712237070853108792999810201769760629068101003]
    (prCons pc0 (prCons pc2 (prCons pc52 (prCons pc589 (prCons pc1270 (prCons pc1277 (prCons pc2221 prNil))))))) (by decide +kernel)
private theorem pc2292 : Nat.Prime 156233335001874702091686597526622983447406095377342766440680265808702897 :=
  lower_lucas _ 237 5 [2, 3, 601, 2609, 5059, 27961, 404113, 9576071605829, 3792069859890332368844120560944182711]
    (prCons pc0 (prCons pc1 (prCons pc109 (prCons pc314 (prCons pc440 (prCons pc757 (prCons pc1111 (prCons pc1876 (prCons pc2154 prNil))))))))) (by decide +kernel)
private theorem pc2293 : Nat.Prime 492409076773804596131384146814118389146571147978054307843836026692232397 :=
  lower_lucas _ 239 2 [2, 37, 47, 118543, 44310767, 641234910991, 21016681192218217725865296248006662840463671]
    (prCons pc0 (prCons pc11 (prCons pc14 (prCons pc947 (prCons pc1451 (prCons pc1812 (prCons pc2192 prNil))))))) (by decide +kernel)
private theorem pc2294 : Nat.Prime 891090581729799304419912985823054073082290896058400913459581019892497869 :=
  lower_lucas _ 240 2 [2, 3, 11, 61, 55603, 22879033649, 15590082137099, 61237164914707, 91121048162008189898821429]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc17 (prCons pc851 (prCons pc1718 (prCons pc1885 (prCons pc1904 (prCons pc2091 prNil))))))))) (by decide +kernel)
private theorem pc2295 : Nat.Prime 991090100000991090100000991090100000991090100000991090100000991090100001 :=
  lower_lucas _ 240 23 [2, 3, 5, 7, 11, 13, 19, 73, 137, 3169, 9901, 52579, 98641, 333667, 99990001, 999999000001, 3199044596370769]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc7 (prCons pc20 (prCons pc32 (prCons pc352 (prCons pc576 (prCons pc840 (prCons pc921 (prCons pc1085 (prCons pc1486 (prCons pc1825 (prCons pc1957 prNil))))))))))))))))) (by decide +kernel)
private theorem pc2296 : Nat.Prime 1111111111111111111111111111141111111111111111111111111111111111111111111 :=
  lower_lucas _ 240 3 [2, 3, 5, 223, 82129, 113513, 1784557, 189133111, 52782656716259175218620975881007908480230561]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc47 (prCons pc899 (prCons pc938 (prCons pc1235 (prCons pc1523 (prCons pc2195 prNil))))))))) (by decide +kernel)
private theorem pc2297 : Nat.Prime 2176227100826202684865958512563991095225689947442268123093909772023633883 :=
  lower_lucas _ 241 2 [2, 3, 29, 4597, 12263, 272700697, 813574796168443472005775989249589423319157824221196929]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc425 (prCons pc620 (prCons pc1549 (prCons pc2234 prNil))))))) (by decide +kernel)
private theorem pc2298 : Nat.Prime 3260278612661421374720115808306712652646255408605231836439633884557537121 :=
  lower_lucas _ 241 3 [2, 5, 269, 467, 1429, 81002458450811, 1401312974104011274435615616910101652310694432111]
    (prCons pc0 (prCons pc2 (prCons pc56 (prCons pc90 (prCons pc211 (prCons pc1906 (prCons pc2213 prNil))))))) (by decide +kernel)
private theorem pc2299 : Nat.Prime 10066821509467326848523690343569794885034635271501649978491483856747875871 :=
  lower_lucas _ 243 6 [2, 3, 5, 23, 4637041, 6190343, 176576567, 554425012948034513, 5191725761614232524547025032551]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc1312 (prCons pc1331 (prCons pc1518 (prCons pc2005 (prCons pc2114 prNil))))))))) (by decide +kernel)
private theorem pc2300 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111116111111 :=
  lower_lucas _ 243 7 [2, 3, 5, 26417, 12463211, 1124922988730611827175433713913575307967358797313576015912151]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc749 (prCons pc1362 (prCons pc2257 prNil)))))) (by decide +kernel)
private theorem pc2301 : Nat.Prime 29705051242026138737477360973555564814858587415654638731599696265715886163 :=
  lower_lucas _ 245 2 [2, 311, 1087, 200033, 588397, 44152457, 2001353447, 4224347233598966750967362969769112071227]
    (prCons pc0 (prCons pc63 (prCons pc175 (prCons pc1016 (prCons pc1149 (prCons pc1449 (prCons pc1647 (prCons pc2173 prNil)))))))) (by decide +kernel)
private theorem pc2302 : Nat.Prime 30002914958066437096155084913674981781139090247207061140231079660585766549 :=
  lower_lucas _ 245 2 [2, 641, 424829, 1739603, 15833653145674889983249337687617022573061666818755779316211]
    (prCons pc0 (prCons pc115 (prCons pc1118 (prCons pc1232 (prCons pc2252 prNil))))) (by decide +kernel)
private theorem pc2303 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111121111111111 :=
  lower_lucas _ 246 12 [2, 3, 5, 41, 271, 373, 1487, 1163011, 516748786606874415480354702723120688272422591867551285147]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 (prCons pc57 (prCons pc73 (prCons pc221 (prCons pc1202 (prCons pc2245 prNil))))))))) (by decide +kernel)
private theorem pc2304 : Nat.Prime 159448379636281932422830808772408935215838801902542253113240341588888578349 :=
  lower_lucas _ 247 2 [2, 7, 3615587, 4819379, 571635922604423, 571705893079477439837205150879974259456223379]
    (prCons pc0 (prCons pc3 (prCons pc1289 (prCons pc1314 (prCons pc1934 (prCons pc2199 prNil)))))) (by decide +kernel)
private theorem pc2305 : Nat.Prime 394698255157423425578262546174762125229072999836989620619984125484837469179 :=
  lower_lucas _ 248 2 [2, 3, 11, 43, 36887, 73243, 17159004986586078715380653141960412449033013168057539850082097]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc13 (prCons pc788 (prCons pc885 (prCons pc2262 prNil))))))) (by decide +kernel)
private theorem pc2306 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111112111111111111111 :=
  lower_lucas _ 250 7 [2, 5, 43, 6111613, 24334775317, 47421620565499, 366378058504841340893083917888247038271663]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc1329 (prCons pc1720 (prCons pc1901 (prCons pc2181 prNil))))))) (by decide +kernel)
private theorem pc2307 : Nat.Prime 4115226348559670781893004115226337448559670781893004115226337448559670781893 :=
  lower_lucas _ 252 14 [2, 3, 7, 13, 5233, 7867, 91540062433810944481487163729415329049776254877286319357166999491]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc446 (prCons pc537 (prCons pc2273 prNil))))))) (by decide +kernel)
private theorem pc2308 : Nat.Prime 5737794928268622949976435483543494011559259318616034130218615246848210427091 :=
  lower_lucas _ 252 2 [2, 5, 47, 17977, 213357337, 542655709495253, 3294421758774823, 1780404934869288237317154180937]
    (prCons pc0 (prCons pc2 (prCons pc14 (prCons pc690 (prCons pc1531 (prCons pc1933 (prCons pc1958 (prCons pc2111 prNil)))))))) (by decide +kernel)
private theorem pc2309 : Nat.Prime 7482705562968784682652824520013185326455839673501141943484288440092977741283 :=
  lower_lucas _ 253 2 [2, 3, 19, 53, 76039, 2305050581, 609250881842419, 11597514189450086930141259517129511455545101]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc15 (prCons pc889 (prCons pc1651 (prCons pc1937 (prCons pc2189 prNil)))))))) (by decide +kernel)
private theorem pc2310 : Nat.Prime 11111111111111111111111111111111111111111111111117111111111111111111111111111 :=
  lower_lucas _ 253 19 [2, 5, 1023116105863, 1086006861531993174527343601432228049107973239001579596728904897]
    (prCons pc0 (prCons pc2 (prCons pc1827 (prCons pc2266 prNil)))) (by decide +kernel)
private theorem pc2311 : Nat.Prime 24385575022755883245773836005508362356870920723921408641936700860824174359733 :=
  lower_lucas _ 254 2 [2, 40650151, 24960929687, 465989188817, 12893601651734026819173431660238795618376994077]
    (prCons pc0 (prCons pc1444 (prCons pc1721 (prCons pc1800 (prCons pc2204 prNil))))) (by decide +kernel)
private theorem pc2312 : Nat.Prime 53586797041550547025717344108591448220978726339590055441338038273917704853053 :=
  lower_lucas _ 255 5 [2, 3, 7, 1063, 243868356857103287, 370119011518858669, 2216292865514076148153299893157184309]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc173 (prCons pc1990 (prCons pc1998 (prCons pc2151 prNil))))))) (by decide +kernel)
private theorem pc2313 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111112111 :=
  lower_lucas _ 256 3 [2, 3, 5, 37, 101, 991090100000991090100000991090100000991090100000991090100000991090100001]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 (prCons pc25 (prCons pc2295 prNil)))))) (by decide +kernel)
private theorem pc2314 : Nat.Prime 1111111114111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 260 3 [2, 3, 5, 4115226348559670781893004115226337448559670781893004115226337448559670781893]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc2307 prNil)))) (by decide +kernel)
private theorem pc2315 : Nat.Prime 1167335615830838779794664835022764523547790862495926830132916243037818561462083 :=
  lower_lucas _ 260 2 [2, 3, 92153, 147863, 4391951997751, 8094537060345187, 133876589155816000366447538245776745243]
    (prCons pc0 (prCons pc1 (prCons pc910 (prCons pc973 (prCons pc1855 (prCons pc1968 (prCons pc2168 prNil))))))) (by decide +kernel)
private theorem pc2316 : Nat.Prime 1338397415215807320560869994089582628803729174473230291978016950711089188989821 :=
  lower_lucas _ 260 2 [2, 3, 5, 89, 509, 492409076773804596131384146814118389146571147978054307843836026692232397]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc23 (prCons pc96 (prCons pc2293 prNil)))))) (by decide +kernel)
private theorem pc2317 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111116111111111111111 :=
  lower_lucas _ 263 3 [2, 3, 5, 947, 26682533, 14657476333151748292208278944043490415709207071261055421698463700787]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc157 (prCons pc1417 (prCons pc2281 prNil)))))) (by decide +kernel)
private theorem pc2318 : Nat.Prime 55294068180459386942444605465236535870035867339905343301226847200671387044820667 :=
  lower_lucas _ 265 2 [2, 11, 67, 11731, 84317, 37925461953701022051894604966750731492374526060804194373459461486267]
    (prCons pc0 (prCons pc4 (prCons pc18 (prCons pc608 (prCons pc902 (prCons pc2283 prNil)))))) (by decide +kernel)
private theorem pc2319 : Nat.Prime 111111111111111111111111115111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 266 13 [2, 3, 5, 3448693, 76866731, 67026366653, 208447941506061007601838473659851010820988334665409063]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1284 (prCons pc1474 (prCons pc1754 (prCons pc2231 prNil))))))) (by decide +kernel)
private theorem pc2320 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111811111111111111111 :=
  lower_lucas _ 270 11 [2, 5, 281509, 394698255157423425578262546174762125229072999836989620619984125484837469179]
    (prCons pc0 (prCons pc2 (prCons pc1062 (prCons pc2305 prNil)))) (by decide +kernel)
private theorem pc2321 : Nat.Prime 1572998950203373428004295150631421077545540355220540801253784322340901536271218453 :=
  lower_lucas _ 270 2 [2, 9209, 845567221, 5653924637, 2678605487801, 13283535848351, 251035630980260845068570439210891]
    (prCons pc0 (prCons pc565 (prCons pc1607 (prCons pc1678 (prCons pc1849 (prCons pc1883 (prCons pc2126 prNil))))))) (by decide +kernel)
private theorem pc2322 : Nat.Prime 11111111111111111111111111111111111111111111111111171111111111111111111111111111111 :=
  lower_lucas _ 273 41 [2, 5, 239, 219787, 5186666209, 8384473597, 486399911698564438467403274118306965797779556598870999]
    (prCons pc0 (prCons pc2 (prCons pc51 (prCons pc1034 (prCons pc1675 (prCons pc1692 (prCons pc2232 prNil))))))) (by decide +kernel)
private theorem pc2323 : Nat.Prime 111101111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 276 7 [2, 5, 11, 211, 1487, 6637, 140374867, 21217646893, 212727412283, 765509250585948121486354961748465791273393]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc46 (prCons pc221 (prCons pc499 (prCons pc1506 (prCons pc1715 (prCons pc1786 (prCons pc2183 prNil)))))))))) (by decide +kernel)
private theorem pc2324 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111141111111111 :=
  lower_lucas _ 280 3 [2, 3, 5, 797, 5683, 18269, 203977, 9934129, 557757699607, 1165881349837, 339683583082730363431902092432129309]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc137 (prCons pc462 (prCons pc694 (prCons pc1019 (prCons pc1354 (prCons pc1808 (prCons pc1830 (prCons pc2146 prNil))))))))))) (by decide +kernel)
private theorem pc2325 : Nat.Prime 2900187212014853819239301659628941869566881720478755828502614752236701957913776662737 :=
  lower_lucas _ 281 3 [2, 2609, 322351, 1964561, 8814537937571, 12446231657144270401048194075548433550129373193456410849]
    (prCons pc0 (prCons pc314 (prCons pc1083 (prCons pc1238 (prCons pc1872 (prCons pc2239 prNil)))))) (by decide +kernel)
private theorem pc2326 : Nat.Prime 7721266028244918105852714970696425336707610358370107583265820521021061354847515428721 :=
  lower_lucas _ 282 31 [2, 3, 5, 7, 11, 59, 127, 419, 3881, 203317, 31732538003, 38688935447, 170479172792641, 805817211990988477753529055091]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc16 (prCons pc30 (prCons pc80 (prCons pc390 (prCons pc1018 (prCons pc1731 (prCons pc1740 (prCons pc1920 (prCons pc2110 prNil)))))))))))))) (by decide +kernel)
private theorem pc2327 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111101 :=
  lower_lucas _ 283 2 [2, 3, 5, 7, 11, 13, 29, 37, 43, 101, 127, 239, 281, 1933, 2689, 4649, 9901, 226549, 459691, 909091, 10838689, 121499449, 4458192223320340849]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc9 (prCons pc11 (prCons pc13 (prCons pc25 (prCons pc30 (prCons pc51 (prCons pc59 (prCons pc269 (prCons pc321 (prCons pc428 (prCons pc576 (prCons pc1037 (prCons pc1127 (prCons pc1183 (prCons pc1357 (prCons pc1498 (prCons pc2023 prNil))))))))))))))))))))))) (by decide +kernel)
private theorem pc2328 : Nat.Prime 12223211671528517350982359682865408316795466331307353917739490335762996017834588866957 :=
  lower_lucas _ 283 5 [2, 3, 299278675283752261, 378168894727230374331323757913470785314406898543244889457961164037]
    (prCons pc0 (prCons pc1 (prCons pc1995 (prCons pc2275 prNil)))) (by decide +kernel)
private theorem pc2329 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111113111111111111111111111111 :=
  lower_lucas _ 286 7 [2, 5, 7, 1536527, 8239151, 8905681, 731216584849, 19254117785859976164818985828585959954444428644786721]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc1223 (prCons pc1345 (prCons pc1349 (prCons pc1819 (prCons pc2227 prNil)))))))) (by decide +kernel)
private theorem pc2330 : Nat.Prime 121436889855526532138880084714374363215308820082747096747555778999432933441655039084463 :=
  lower_lucas _ 286 5 [2, 7, 7430651, 1167335615830838779794664835022764523547790862495926830132916243037818561462083]
    (prCons pc0 (prCons pc3 (prCons pc1339 (prCons pc2315 prNil)))) (by decide +kernel)
private theorem pc2331 : Nat.Prime 1111115111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 290 7 [2, 5, 7, 29, 18243138913, 30002914958066437096155084913674981781139090247207061140231079660585766549]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc9 (prCons pc1713 (prCons pc2302 prNil)))))) (by decide +kernel)
private theorem pc2332 : Nat.Prime 3138114080677084515029416838297971024098111504913047097537889040240130999944675048757663 :=
  lower_lucas _ 291 3 [2, 3, 37, 4421, 29574959, 53396868667, 25094825071697, 80680972548979194887415272689980641050540527035561]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc414 (prCons pc1425 (prCons pc1750 (prCons pc1892 (prCons pc2218 prNil)))))))) (by decide +kernel)
private theorem pc2333 : Nat.Prime 6486197039400797138906087586717610397206127256137826903939718171006894643552767151628007 :=
  lower_lucas _ 292 6 [2, 3, 7, 61, 1033, 2647, 6793, 179951, 96380041, 7858755254144847024118759591262030008283010475414802220043651]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc17 (prCons pc168 (prCons pc316 (prCons pc504 (prCons pc1003 (prCons pc1485 (prCons pc2260 prNil)))))))))) (by decide +kernel)
private theorem pc2334 : Nat.Prime 8252747821095388731954473547662053112474519873288417584623418147794780961155054432080179 :=
  lower_lucas _ 293 2 [2, 3, 461, 2771729, 150427999, 13993255110397, 511385256208604700639217348997942045446476053915715700709]
    (prCons pc0 (prCons pc1 (prCons pc88 (prCons pc1268 (prCons pc1508 (prCons pc1884 (prCons pc2244 prNil))))))) (by decide +kernel)
private theorem pc2335 : Nat.Prime 11111111111111111111411111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 293 11 [2, 5, 7, 151, 102792219594247, 10226387836770371994390434968877456379015894786387150366939386252248609]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc35 (prCons pc1909 (prCons pc2288 prNil)))))) (by decide +kernel)
private theorem pc2336 : Nat.Prime 14781459193348135522414918848508800603533005865089989644347572104536612877351783167081363 :=
  lower_lucas _ 293 2 [2, 3, 41, 189017, 7648693593025741, 41561773602621065993833223414209524169439534052126185849757636751]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc1010 (prCons pc1967 (prCons pc2272 prNil)))))) (by decide +kernel)
private theorem pc2337 : Nat.Prime 67784335987030310253193036320237721927700418762968346735249609122420115903284082319293527 :=
  lower_lucas _ 296 5 [2, 309671, 2042401, 53586797041550547025717344108591448220978726339590055441338038273917704853053]
    (prCons pc0 (prCons pc1077 (prCons pc1242 (prCons pc2312 prNil)))) (by decide +kernel)
private theorem pc2338 : Nat.Prime 78766376011329765809730325796384691193429985038944588645913275723656746338926090658670909 :=
  lower_lucas _ 296 2 [2, 3, 179, 12223211671528517350982359682865408316795466331307353917739490335762996017834588866957]
    (prCons pc0 (prCons pc1 (prCons pc40 (prCons pc2328 prNil)))) (by decide +kernel)
private theorem pc2339 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111113111 :=
  lower_lucas _ 296 13 [2, 5, 317, 376639, 10945663, 3335258831, 2549184826369099175921153696385499384827761861281896951527024149]
    (prCons pc0 (prCons pc2 (prCons pc65 (prCons pc1104 (prCons pc1359 (prCons pc1660 (prCons pc2268 prNil))))))) (by decide +kernel)
private theorem pc2340 : Nat.Prime 145690378043350716352518730144141176634253720365620208555988552540991623650410284009596613 :=
  lower_lucas _ 297 2 [2, 19, 367049, 3512439559, 13855372161135278573, 107316420218153995014855109810857705339268910008950409]
    (prCons pc0 (prCons pc7 (prCons pc1098 (prCons pc1662 (prCons pc2036 (prCons pc2229 prNil)))))) (by decide +kernel)
private theorem pc2341 : Nat.Prime 187591454069079876950451707978556344281334513054670984377671297866851411410426835004974989 :=
  lower_lucas _ 297 2 [2, 3, 139, 2857259, 7537654654121069, 162037309998332473, 32226722051078871813578978338429728115113474677]
    (prCons pc0 (prCons pc1 (prCons pc33 (prCons pc1273 (prCons pc1966 (prCons pc1987 (prCons pc2206 prNil))))))) (by decide +kernel)
private theorem pc2342 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111711111111111111111111111111111 :=
  lower_lucas _ 300 12 [2, 3, 5, 1835208113, 396179521499277757, 50939994325600974008365969765690120284231054956994789548744257]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1644 (prCons pc1999 (prCons pc2263 prNil)))))) (by decide +kernel)
private theorem pc2343 : Nat.Prime 7890355720945325196705648283422142460459278237094602866451863417797913453806790366658310323 :=
  lower_lucas _ 302 2 [2, 3, 11, 41, 1696689616748611, 156233335001874702091686597526622983447406095377342766440680265808702897]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc12 (prCons pc1946 (prCons pc2292 prNil)))))) (by decide +kernel)
private theorem pc2344 : Nat.Prime 11111111111111111111114111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 303 13 [2, 5, 7, 311, 1267831, 320270178649, 374531865557, 3356080883723074326864325370014082920724524793200516026421]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc63 (prCons pc1212 (prCons pc1794 (prCons pc1798 (prCons pc2248 prNil)))))))) (by decide +kernel)
private theorem pc2345 : Nat.Prime 47619727900922394129439991999885712700657628442315842607275346790668438125306551998366643333 :=
  lower_lucas _ 305 5 [2, 3, 175104821, 702592076569, 1194649617203513301852446926650252065135037200007534469308992944287157]
    (prCons pc0 (prCons pc1 (prCons pc1516 (prCons pc1815 (prCons pc2286 prNil))))) (by decide +kernel)
private theorem pc2346 : Nat.Prime 64962799342092270587641046537984303223027532467567049185596531110323753591351141447401408027 :=
  lower_lucas _ 305 2 [2, 587430094039, 55294068180459386942444605465236535870035867339905343301226847200671387044820667]
    (prCons pc0 (prCons pc1809 (prCons pc2318 prNil))) (by decide +kernel)
private theorem pc2347 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111151111111111111111111111 :=
  lower_lucas _ 306 7 [2, 3, 5, 7, 4357, 121436889855526532138880084714374363215308820082747096747555778999432933441655039084463]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc410 (prCons pc2330 prNil)))))) (by decide +kernel)
private theorem pc2348 : Nat.Prime 127476026502520368261850281618694481180590121177864633525818925709929650295714313750631646759 :=
  lower_lucas _ 306 7 [2, 23, 12995699, 28497869, 7482705562968784682652824520013185326455839673501141943484288440092977741283]
    (prCons pc0 (prCons pc8 (prCons pc1371 (prCons pc1421 (prCons pc2309 prNil))))) (by decide +kernel)
private theorem pc2349 : Nat.Prime 180298645063813814331563301328144023887559780465578747274711832042671702947293071895487622953 :=
  lower_lucas _ 307 3 [2, 13, 97, 3397091, 389555107, 439911884266781, 30700511537246784314909227090842942686092731986395864421957]
    (prCons pc0 (prCons pc5 (prCons pc24 (prCons pc1283 (prCons pc1564 (prCons pc1930 (prCons pc2254 prNil))))))) (by decide +kernel)
private theorem pc2350 : Nat.Prime 215410713243555738025505504593636253541007797128473334873872814661475701726549419672532351659 :=
  lower_lucas _ 307 2 [2, 7, 218443549, 21604554943, 3260278612661421374720115808306712652646255408605231836439633884557537121]
    (prCons pc0 (prCons pc3 (prCons pc1532 (prCons pc1717 (prCons pc2298 prNil))))) (by decide +kernel)
private theorem pc2351 : Nat.Prime 254952053005040736523700563237388962361180242355729267051637851419859300591428627501263293519 :=
  lower_lucas _ 307 13 [2, 127476026502520368261850281618694481180590121177864633525818925709929650295714313750631646759]
    (prCons pc0 (prCons pc2348 prNil)) (by decide +kernel)
private theorem pc2352 : Nat.Prime 1111111111111111111111118111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 310 11 [2, 5, 38311703, 2900187212014853819239301659628941869566881720478755828502614752236701957913776662737]
    (prCons pc0 (prCons pc2 (prCons pc1440 (prCons pc2325 prNil)))) (by decide +kernel)
private theorem pc2353 : Nat.Prime 3168026385422648052513238486447113335381638425033204269622865137260386281383404505930877525887 :=
  lower_lucas _ 311 5 [2, 13, 66778891, 9041973746917, 26613908476543, 7582358927382429234274926621212719646134495754498168780291]
    (prCons pc0 (prCons pc5 (prCons pc1469 (prCons pc1874 (prCons pc1893 (prCons pc2249 prNil)))))) (by decide +kernel)
private theorem pc2354 : Nat.Prime 11111111111111111111111111171111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 313 19 [2, 5, 1129, 171521484324149, 5737794928268622949976435483543494011559259318616034130218615246848210427091]
    (prCons pc0 (prCons pc2 (prCons pc183 (prCons pc1921 (prCons pc2308 prNil))))) (by decide +kernel)
private theorem pc2355 : Nat.Prime 111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111 :=
  lower_lucas _ 316 13 [2, 5, 29, 83, 1471, 3138114080677084515029416838297971024098111504913047097537889040240130999944675048757663]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc22 (prCons pc218 (prCons pc2332 prNil)))))) (by decide +kernel)
private theorem pc2356 : Nat.Prime 142951138032580067303660442807230085459892974246725558347631800126093166071805689115808847186789 :=
  lower_lucas _ 317 2 [2, 3, 37, 71, 587297, 7721266028244918105852714970696425336707610358370107583265820521021061354847515428721]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc19 (prCons pc1148 (prCons pc2326 prNil)))))) (by decide +kernel)
private theorem pc2357 : Nat.Prime 151893783929892500648380326588971919493039266649317740047133345736794163513816897919406604395179 :=
  lower_lucas _ 317 3 [2, 3, 37573, 135019, 210031, 8851262040947, 36756569751163, 412603600762237, 1593012188038970207, 111107226283288626421]
    (prCons pc0 (prCons pc1 (prCons pc793 (prCons pc961 (prCons pc1025 (prCons pc1873 (prCons pc1895 (prCons pc1929 (prCons pc2015 (prCons pc2045 prNil)))))))))) (by decide +kernel)
private theorem pc2358 : Nat.Prime 470689355151879427184782214222547549568839595019817931075438206739113525072863922608898949714903 :=
  lower_lucas _ 318 3 [2, 3, 19, 97, 2789, 59629, 84184680621843359, 587678105256199117, 7882168742994070103, 218782302418458533288137603837]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc24 (prCons pc330 (prCons pc860 (prCons pc1982 (prCons pc2008 (prCons pc2029 (prCons pc2105 prNil)))))))))) (by decide +kernel)
private theorem pc2359 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111 :=
  lower_lucas _ 320 7 [2, 5, 7, 1766461, 43214257073873, 29705051242026138737477360973555564814858587415654638731599696265715886163]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc1233 (prCons pc1898 (prCons pc2301 prNil)))))) (by decide +kernel)
private theorem pc2360 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111411111111111111111111111111111111111 :=
  lower_lucas _ 323 23 [2, 5, 47, 19751, 2130683, 23036617, 24385575022755883245773836005508362356870920723921408641936700860824174359733]
    (prCons pc0 (prCons pc2 (prCons pc14 (prCons pc707 (prCons pc1245 (prCons pc1407 (prCons pc2311 prNil))))))) (by decide +kernel)
private theorem pc2361 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111 :=
  lower_lucas _ 326 7 [2, 5, 866857, 6537397, 82179395567, 12984638483891, 1837436610610102467942568120416185375704443622772532698417647]
    (prCons pc0 (prCons pc2 (prCons pc1178 (prCons pc1334 (prCons pc1762 (prCons pc1881 (prCons pc2258 prNil))))))) (by decide +kernel)
private theorem pc2362 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111 :=
  lower_lucas _ 330 17 [2, 5, 563, 3271, 49069, 194327365015108111, 6327430481279083023791093467298822240869140693462217088080799717382473]
    (prCons pc0 (prCons pc2 (prCons pc102 (prCons pc358 (prCons pc828 (prCons pc1988 (prCons pc2287 prNil))))))) (by decide +kernel)
private theorem pc2363 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111131111111111111111111 :=
  lower_lucas _ 333 6 [2, 3, 5, 7, 42356872977281, 109712502111556237, 11385659340239411693956768382231139942066761749484289552062468316503]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc1897 (prCons pc1984 (prCons pc2280 prNil))))))) (by decide +kernel)
private theorem pc2364 : Nat.Prime 29951595974590570325761160871169567612737984209192927192681471694033615114080954381242607368412598983 :=
  lower_lucas _ 334 5 [2, 130201, 132045449, 1316790941, 4354866653, 34051446673, 1449745837663, 3077039604261317333413550478275221438306241317]
    (prCons pc0 (prCons pc957 (prCons pc1501 (prCons pc1625 (prCons pc1668 (prCons pc1735 (prCons pc1835 (prCons pc2202 prNil)))))))) (by decide +kernel)
private theorem pc2365 : Nat.Prime 34497657521827591471170075424486492188403811035851056710774172173520960431539056565465958946444155651 :=
  lower_lucas _ 334 14 [2, 3, 5, 6337, 97613, 417239221407839339, 891090581729799304419912985823054073082290896058400913459581019892497869]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc490 (prCons pc918 (prCons pc2000 (prCons pc2294 prNil))))))) (by decide +kernel)
private theorem pc2366 : Nat.Prime 111111111111111111111111011111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 336 7 [2, 5, 11, 101, 147541463, 67784335987030310253193036320237721927700418762968346735249609122420115903284082319293527]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc25 (prCons pc1507 (prCons pc2337 prNil)))))) (by decide +kernel)
private theorem pc2367 : Nat.Prime 475803918650268548965170730071630354630700338439913428668010948788752314161479065034964818468902480061 :=
  lower_lucas _ 338 2 [2, 5, 11, 682679, 3168026385422648052513238486447113335381638425033204269622865137260386281383404505930877525887]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc1158 (prCons pc2353 prNil))))) (by decide +kernel)
private theorem pc2368 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111111111111 :=
  lower_lucas _ 339 17 [2, 5, 616261487, 180298645063813814331563301328144023887559780465578747274711832042671702947293071895487622953]
    (prCons pc0 (prCons pc2 (prCons pc1591 (prCons pc2349 prNil)))) (by decide +kernel)
private theorem pc2369 : Nat.Prime 11111111111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 343 17 [2, 3, 5, 7, 11, 13, 37, 751, 77773, 15549097, 1572998950203373428004295150631421077545540355220540801253784322340901536271218453]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc11 (prCons pc131 (prCons pc893 (prCons pc1386 (prCons pc2321 prNil))))))))))) (by decide +kernel)
private theorem pc2370 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111 :=
  lower_lucas _ 346 7 [2, 5, 281, 2675062060037, 14781459193348135522414918848508800603533005865089989644347572104536612877351783167081363]
    (prCons pc0 (prCons pc2 (prCons pc59 (prCons pc1848 (prCons pc2336 prNil))))) (by decide +kernel)
private theorem pc2371 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711 :=
  lower_lucas _ 349 3 [2, 3, 5, 29, 233, 311, 20603417, 5894097019, 4411811021542469, 32896409099649104114400513971619801164315046105215656303062572693]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc50 (prCons pc63 (prCons pc1401 (prCons pc1681 (prCons pc1960 (prCons pc2271 prNil)))))))))) (by decide +kernel)
private theorem pc2372 : Nat.Prime 4704077857385296613082744881782407610986176847959004373173781218378143455357098371300438942853409145874049 :=
  lower_lucas _ 352 11 [2, 3, 409, 29951595974590570325761160871169567612737984209192927192681471694033615114080954381242607368412598983]
    (prCons pc0 (prCons pc1 (prCons pc79 (prCons pc2364 prNil)))) (by decide +kernel)
private theorem pc2373 : Nat.Prime 11111111111111111111111111111111111111111111111611111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 353 6 [2, 3, 5, 73, 211, 433, 1033, 50131, 54541, 2742923134207, 5873976237947, 23050232484775714005163, 52940995741945990851331794998623739183]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc20 (prCons pc46 (prCons pc83 (prCons pc168 (prCons pc832 (prCons pc849 (prCons pc1851 (prCons pc1862 (prCons pc2068 (prCons pc2165 prNil))))))))))))) (by decide +kernel)
private theorem pc2374 : Nat.Prime 111111111111111111111111191111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 356 7 [2, 5, 43, 43557863, 715865844119, 82777578521173, 100110149725803805638184155936529139422003570211644621258456984484874817]
    (prCons pc0 (prCons pc2 (prCons pc13 (prCons pc1448 (prCons pc1818 (prCons pc1907 (prCons pc2290 prNil))))))) (by decide +kernel)
private theorem pc2375 : Nat.Prime 4111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 361 3 [2, 3, 5, 29, 131, 188519, 4122169, 135244189, 2152529053, 159448379636281932422830808772408935215838801902542253113240341588888578349]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc31 (prCons pc1008 (prCons pc1300 (prCons pc1503 (prCons pc1649 (prCons pc2304 prNil)))))))))) (by decide +kernel)
private theorem pc2376 : Nat.Prime 11111111111111111111111111111111111111111111111101111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 363 3 [2, 3, 5, 7, 11, 13, 37, 101, 9901, 23333, 47619727900922394129439991999885712700657628442315842607275346790668438125306551998366643333]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc11 (prCons pc25 (prCons pc576 (prCons pc729 (prCons pc2345 prNil))))))))))) (by decide +kernel)
private theorem pc2377 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111111111111111 :=
  lower_lucas _ 366 6 [2, 3, 5, 353, 719, 1459, 67261, 1289129, 86185173601, 1338397415215807320560869994089582628803729174473230291978016950711089188989821]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc70 (prCons pc126 (prCons pc217 (prCons pc873 (prCons pc1214 (prCons pc1764 (prCons pc2316 prNil)))))))))) (by decide +kernel)
private theorem pc2378 : Nat.Prime 1111111115111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 369 7 [2, 5, 41, 230059, 1427367595658111, 8252747821095388731954473547662053112474519873288417584623418147794780961155054432080179]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc1040 (prCons pc1943 (prCons pc2334 prNil)))))) (by decide +kernel)
private theorem pc2379 : Nat.Prime 11111111111111111111111111119111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 373 3 [2, 3, 5, 367, 521, 13295405210161807, 145690378043350716352518730144141176634253720365620208555988552540991623650410284009596613]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc72 (prCons pc97 (prCons pc1972 (prCons pc2340 prNil))))))) (by decide +kernel)
private theorem pc2380 : Nat.Prime 15873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015973015873 :=
  lower_lucas _ 373 5 [2, 3, 7, 11, 103, 2107154508604939, 491407207311787969, 10066821509467326848523690343569794885034635271501649978491483856747875871]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc26 (prCons pc1952 (prCons pc2003 (prCons pc2299 prNil)))))))) (by decide +kernel)
private theorem pc2381 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111112111111111111111111111111111111111111111111 :=
  lower_lucas _ 376 7 [2, 3, 5, 7, 11, 13, 37, 125093, 123247264467851, 6486197039400797138906087586717610397206127256137826903939718171006894643552767151628007]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc11 (prCons pc951 (prCons pc1913 (prCons pc2333 prNil)))))))))) (by decide +kernel)
private theorem pc2382 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111118111111111 :=
  lower_lucas _ 379 7 [2, 5, 7, 15873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015873015973015873]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc2380 prNil)))) (by decide +kernel)
private theorem pc2383 : Nat.Prime 2052932303451045334892075928345204049033634254117813635802267969792315500534710925842520918316496881869458732873603 :=
  lower_lucas _ 380 2 [2, 31, 69591296011, 475803918650268548965170730071630354630700338439913428668010948788752314161479065034964818468902480061]
    (prCons pc0 (prCons pc10 (prCons pc1756 (prCons pc2367 prNil)))) (by decide +kernel)
private theorem pc2384 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111117111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 383 11 [2, 5, 61, 44753, 864711282389, 470689355151879427184782214222547549568839595019817931075438206739113525072863922608898949714903]
    (prCons pc0 (prCons pc2 (prCons pc17 (prCons pc814 (prCons pc1823 (prCons pc2358 prNil)))))) (by decide +kernel)
private theorem pc2385 : Nat.Prime 12380014611470153137969242567529444901897745352147499549031041245419724366395256375155592905712997951886408520897243 :=
  lower_lucas _ 383 3 [2, 3, 17, 81563, 37811023, 182701481, 215410713243555738025505504593636253541007797128473334873872814661475701726549419672532351659]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc898 (prCons pc1439 (prCons pc1520 (prCons pc2350 prNil))))))) (by decide +kernel)
private theorem pc2386 : Nat.Prime 16926025084379280986301030464664089338957591632250546298000137849447682063564400090451142917185340491128860840844131 :=
  lower_lucas _ 383 12 [2, 3, 5, 19, 43, 13096088153, 479002122821, 1873547303035411, 2176227100826202684865958512563991095225689947442268123093909772023633883]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc13 (prCons pc1701 (prCons pc1801 (prCons pc1948 (prCons pc2297 prNil))))))))) (by decide +kernel)
private theorem pc2387 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111111111111111111111111 :=
  lower_lucas _ 386 7 [2, 5, 7, 13, 17, 257, 457, 4704077857385296613082744881782407610986176847959004373173781218378143455357098371300438942853409145874049]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc6 (prCons pc54 (prCons pc87 (prCons pc2372 prNil)))))))) (by decide +kernel)
private theorem pc2388 : Nat.Prime 1111111111111111111111111111111111111111112111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 389 13 [2, 5, 101, 193, 197, 211, 3975031, 34497657521827591471170075424486492188403811035851056710774172173520960431539056565465958946444155651]
    (prCons pc0 (prCons pc2 (prCons pc25 (prCons pc43 (prCons pc44 (prCons pc46 (prCons pc1297 (prCons pc2365 prNil)))))))) (by decide +kernel)
private theorem pc2389 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111211111111111111111 :=
  lower_lucas _ 396 3 [2, 3, 5, 16277809, 6559840127, 184898753231, 187591454069079876950451707978556344281334513054670984377671297866851411410426835004974989]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1387 (prCons pc1685 (prCons pc1783 (prCons pc2341 prNil))))))) (by decide +kernel)
private theorem pc2390 : Nat.Prime 293880208662010488093710675097928638452271938560033706080439850729108313277385619774293983209561594784312399015579827241 :=
  lower_lucas _ 397 3 [2, 5, 29, 1082381, 272119183337, 1597491007517, 110581930960673, 116031230900161, 18033285530302491899, 2327023029607393052869017628917289589263]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc1196 (prCons pc1792 (prCons pc1837 (prCons pc1910 (prCons pc1911 (prCons pc2038 (prCons pc2172 prNil)))))))))) (by decide +kernel)
private theorem pc2391 : Nat.Prime 1111111111111111111111111711111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 399 21 [2, 3, 5, 29, 89, 7477, 2662807339, 3698240239, 64962799342092270587641046537984303223027532467567049185596531110323753591351141447401408027]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc23 (prCons pc526 (prCons pc1654 (prCons pc1663 (prCons pc2346 prNil))))))))) (by decide +kernel)
private theorem pc2392 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111 :=
  lower_lucas _ 406 7 [2, 5, 677, 2909345287, 37139286270791, 151893783929892500648380326588971919493039266649317740047133345736794163513816897919406604395179]
    (prCons pc0 (prCons pc2 (prCons pc121 (prCons pc1656 (prCons pc1896 (prCons pc2357 prNil)))))) (by decide +kernel)
private theorem pc2393 : Nat.Prime 11111111111111111111111171111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 413 17 [2, 5, 13, 43, 337, 1697, 88049491, 21241056803, 142951138032580067303660442807230085459892974246725558347631800126093166071805689115808847186789]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc13 (prCons pc67 (prCons pc244 (prCons pc1480 (prCons pc1716 (prCons pc2356 prNil))))))))) (by decide +kernel)
private theorem pc2394 : Nat.Prime 111111111111111111111111111111111111111111111111111111211111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 416 6 [2, 3, 5, 101, 987353, 12380014611470153137969242567529444901897745352147499549031041245419724366395256375155592905712997951886408520897243]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc25 (prCons pc1191 (prCons pc2385 prNil)))))) (by decide +kernel)
private theorem pc2395 : Nat.Prime 11111111111111011111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 423 3 [2, 3, 5, 11, 97, 239, 2311, 4649, 30169, 909091, 26002967, 121496359, 2371577447, 7316174442303584983, 29972113194182924016315085194329584798384770123693072117431]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc24 (prCons pc51 (prCons pc298 (prCons pc428 (prCons pc768 (prCons pc1183 (prCons pc1414 (prCons pc1497 (prCons pc1652 (prCons pc2027 (prCons pc2253 prNil))))))))))))))) (by decide +kernel)
private theorem pc2396 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111141111111111111111111111 :=
  lower_lucas _ 429 3 [2, 3, 5, 509, 252192949, 442329221, 756202961, 10951173133, 78766376011329765809730325796384691193429985038944588645913275723656746338926090658670909]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc96 (prCons pc1543 (prCons pc1571 (prCons pc1602 (prCons pc1699 (prCons pc2338 prNil))))))))) (by decide +kernel)
private theorem pc2397 : Nat.Prime 14916233676120504722801473097848543971761937649791476728683207631794736164374987961942190901594160798589102271741299413923929590913 :=
  lower_lucas _ 433 10 [2, 3, 17, 134996979809, 16926025084379280986301030464664089338957591632250546298000137849447682063564400090451142917185340491128860840844131]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1777 (prCons pc2386 prNil))))) (by decide +kernel)
private theorem pc2398 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111116111111111111111111111111111111111111111111 :=
  lower_lucas _ 446 7 [2, 5, 17, 181, 431, 7841, 520483111, 2052932303451045334892075928345204049033634254117813635802267969792315500534710925842520918316496881869458732873603]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc41 (prCons pc82 (prCons pc536 (prCons pc1581 (prCons pc2383 prNil)))))))) (by decide +kernel)
private theorem pc2399 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 456 7 [2, 3, 5, 11, 23, 49813307063369, 293880208662010488093710675097928638452271938560033706080439850729108313277385619774293983209561594784312399015579827241]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc8 (prCons pc1902 (prCons pc2390 prNil))))))) (by decide +kernel)
private theorem pc2400 : Nat.Prime 1111111111111111111111111111111111111111111141111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 459 6 [2, 3, 5, 11812459, 1599458897, 6770760229439, 1135603937391559, 254952053005040736523700563237388962361180242355729267051637851419859300591428627501263293519]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1361 (prCons pc1637 (prCons pc1868 (prCons pc1941 (prCons pc2351 prNil)))))))) (by decide +kernel)
private theorem pc2401 : Nat.Prime 111111111111111111111111111111111111111111111111911111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 466 7 [2, 5, 7, 13, 31, 659, 3575609, 57535253, 1742746606151, 3206038237091, 7890355720945325196705648283422142460459278237094602866451863417797913453806790366658310323]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc10 (prCons pc118 (prCons pc1286 (prCons pc1464 (prCons pc1838 (prCons pc1853 (prCons pc2343 prNil))))))))))) (by decide +kernel)
private theorem pc2402 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111511111111111111111111111111111111111111111111111111111111111111111111111 :=
  lower_lucas _ 486 12 [2, 3, 5, 61, 71, 4549, 12602971, 14916233676120504722801473097848543971761937649791476728683207631794736164374987961942190901594160798589102271741299413923929590913]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc17 (prCons pc19 (prCons pc423 (prCons pc1364 (prCons pc2397 prNil)))))))) (by decide +kernel)

/- Indices 118 through 194, excluding those certified above. -/
def H1 : Prop := ∀ p ∈ ([
    repunit 119 + 8*10^1,
    repunit 122 - 10^117,
    repunit 124 + 7*10^1,
    repunit 127 + 3*10^7,
    repunit 129 - 10^109,
    repunit 131 + 6*10^0,
    repunit 132 + 4*10^10,
    repunit 133 + 4*10^8,
    repunit 134 - 10^80,
    repunit 136 + 6*10^0,
    repunit 137 - 10^101,
    repunit 140 - 10^138,
    repunit 142 + 1*10^23,
    repunit 143 + 3*10^17,
    repunit 144 - 10^109,
    repunit 145 + 6*10^10,
    repunit 146 - 10^56,
    repunit 148 + 1*10^6,
    repunit 149 - 10^15,
    repunit 150 - 10^101,
    repunit 151 + 7*10^18,
    repunit 152 - 10^91,
    repunit 153 - 10^25,
    repunit 154 + 1*10^15,
    repunit 155 + 3*10^20,
    repunit 156 + 5*10^7,
    repunit 157 + 6*10^58,
    repunit 158 - 10^89,
    repunit 159 + 4*10^40,
    repunit 160 + 4*10^26,
    repunit 161 - 10^101,
    repunit 162 - 10^134,
    repunit 163 + 3*10^27,
    repunit 164 - 10^15,
    repunit 165 + 2*10^17,
    repunit 166 + 3*10^40,
    repunit 167 + 8*10^7,
    repunit 168 - 10^106,
    repunit 169 + 6*10^31,
    repunit 170 - 10^6,
    repunit 171 + 5*10^6,
    repunit 172 + 4*10^7,
    repunit 173 + 6*10^33,
    repunit 174 - 10^62,
    repunit 175 + 1*10^6,
    repunit 176 - 10^113,
    repunit 177 - 10^167,
    repunit 178 + 3*10^30,
    repunit 179 + 8*10^104,
    repunit 180 - 10^64,
    repunit 181 + 6*10^19,
    repunit 182 - 10^17,
    repunit 183 + 8*10^31,
    repunit 184 + 4*10^9,
    repunit 185 - 10^37,
    repunit 186 - 10^161,
    repunit 187 + 4*10^27,
    repunit 188 + 3*10^17,
    repunit 189 + 8*10^22,
    repunit 190 + 7*10^9,
    repunit 191 + 2*10^2,
    repunit 192 - 10^80,
    repunit 193 + 7*10^25,
    repunit 194 - 10^26,
    repunit 195 - 10^151] : List ℕ), Nat.Prime p

/- Indices 195 through 249, excluding those certified above. -/
def H2 : Prop := ∀ p ∈ ([
    repunit 196 + 6*10^13,
    repunit 197 + 2*10^37,
    repunit 198 + 1*10^6,
    repunit 199 + 7*10^21,
    repunit 200 - 10^137,
    repunit 201 - 10^53,
    repunit 202 + 6*10^6,
    repunit 203 + 2*10^24,
    repunit 204 - 10^131,
    repunit 205 + 4*10^38,
    repunit 206 - 10^199,
    repunit 207 + 4*10^23,
    repunit 208 + 3*10^5,
    repunit 209 - 10^95,
    repunit 210 - 10^163,
    repunit 211 + 7*10^46,
    repunit 212 - 10^180,
    repunit 213 + 5*10^10,
    repunit 214 + 6*10^10,
    repunit 215 - 10^119,
    repunit 216 - 10^177,
    repunit 217 + 7*10^32,
    repunit 218 - 10^59,
    repunit 219 - 10^167,
    repunit 220 + 3*10^76,
    repunit 221 - 10^181,
    repunit 222 - 10^206,
    repunit 223 + 4*10^51,
    repunit 224 - 10^209,
    repunit 225 - 10^211,
    repunit 226 + 6*10^34,
    repunit 227 - 10^223,
    repunit 228 - 10^215,
    repunit 229 + 4*10^2,
    repunit 230 - 10^32,
    repunit 231 - 10^127,
    repunit 232 + 1*10^12,
    repunit 233 - 10^169,
    repunit 234 - 10^208,
    repunit 235 + 7*10^22,
    repunit 236 - 10^207,
    repunit 237 + 8*10^46,
    repunit 238 + 3*10^5,
    repunit 239 + 2*10^59,
    repunit 240 - 10^208,
    repunit 241 + 7*10^58,
    repunit 242 + 8*10^11,
    repunit 243 + 7*10^1,
    repunit 244 + 1*10^16,
    repunit 245 + 6*10^17,
    repunit 246 - 10^76,
    repunit 247 + 3*10^19,
    repunit 248 - 10^237,
    repunit 249 - 10^23,
    repunit 250 + 6*10^32] : List ℕ), Nat.Prime p

/- Indices 250 through 295, excluding those certified above. -/
def H3 : Prop := ∀ p ∈ ([
    repunit 251 - 10^147,
    repunit 252 - 10^144,
    repunit 253 + 3*10^42,
    repunit 254 + 2*10^13,
    repunit 255 + 2*10^3,
    repunit 256 + 4*10^20,
    repunit 257 - 10^143,
    repunit 258 - 10^129,
    repunit 259 + 6*10^27,
    repunit 260 - 10^235,
    repunit 261 + 7*10^46,
    repunit 262 + 3*10^82,
    repunit 263 - 10^151,
    repunit 264 - 10^244,
    repunit 265 + 7*10^33,
    repunit 266 + 3*10^43,
    repunit 267 - 10^43,
    repunit 268 + 4*10^9,
    repunit 269 - 10^225,
    repunit 270 - 10^128,
    repunit 271 + 6*10^19,
    repunit 272 - 10^237,
    repunit 273 - 10^155,
    repunit 274 + 1*10^60,
    repunit 275 + 2*10^7,
    repunit 276 - 10^142,
    repunit 277 + 4*10^54,
    repunit 278 - 10^169,
    repunit 279 + 2*10^19,
    repunit 280 + 4*10^51,
    repunit 281 + 2*10^30,
    repunit 282 - 10^188,
    repunit 283 + 3*10^25,
    repunit 284 - 10^199,
    repunit 285 - 10^53,
    repunit 286 + 7*10^11,
    repunit 287 + 8*10^32,
    repunit 288 - 10^54,
    repunit 289 + 3*10^37,
    repunit 290 - 10^183,
    repunit 291 - 10^247,
    repunit 292 + 4*10^60,
    repunit 293 + 3*10^68,
    repunit 294 - 10^286,
    repunit 295 + 1*10^16,
    repunit 296 + 3*10^4] : List ℕ), Nat.Prime p

/- Indices 296 through 332, excluding those certified above. -/
def H4 : Prop := ∀ p ∈ ([
    repunit 297 - 10^13,
    repunit 298 + 4*10^12,
    repunit 299 + 8*10^25,
    repunit 300 - 10^295,
    repunit 301 + 7*10^13,
    repunit 302 + 3*10^2,
    repunit 303 + 7*10^1,
    repunit 304 + 4*10^12,
    repunit 305 - 10^269,
    repunit 306 - 10^303,
    repunit 307 + 7*10^42,
    repunit 308 - 10^105,
    repunit 309 - 10^223,
    repunit 310 + 3*10^29,
    repunit 311 + 5*10^29,
    repunit 312 - 10^154,
    repunit 313 + 3*10^18,
    repunit 314 - 10^278,
    repunit 315 - 10^227,
    repunit 316 + 4*10^2,
    repunit 317 - 10^125,
    repunit 318 - 10^317,
    repunit 319 + 7*10^25,
    repunit 320 - 10^127,
    repunit 321 - 10^101,
    repunit 322 + 1*10^15,
    repunit 323 + 6*10^18,
    repunit 324 - 10^320,
    repunit 325 + 3*10^63,
    repunit 326 - 10^283,
    repunit 327 + 2*10^1,
    repunit 328 + 1*10^5,
    repunit 329 - 10^135,
    repunit 330 - 10^289,
    repunit 331 + 7*10^22,
    repunit 332 - 10^191,
    repunit 333 + 8*10^56] : List ℕ), Nat.Prime p

set_option maxHeartbeats 3000000 in
theorem block33 (n : ℕ) (hl : 33 ≤ n) (hu : n ≤ 47) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 33 1 1 (by decide) pc2129
  · exact clearDigit 34 7 (by decide) pc2137
  · exact clearDigit 35 16 (by decide) pc2143
  · exact raiseDigit 36 4 7 (by decide) pc2150
  · exact clearDigit 37 23 (by decide) pc2158
  · exact raiseDigit 38 2 1 (by decide) pc2166
  · exact raiseDigit 39 6 12 (by decide) pc2171
  · exact raiseDigit 40 5 5 (by decide) pc2175
  · exact clearDigit 41 37 (by decide) pc2180
  · exact raiseDigit 42 3 7 (by decide) pc2184
  · exact clearDigit 43 12 (by decide) pc2188
  · exact raiseDigit 44 4 4 (by decide) pc2196
  · exact raiseDigit 45 7 10 (by decide) pc2201
  · exact raiseDigit 46 2 28 (by decide) pc2203
  · exact raiseDigit 47 2 12 (by decide) pc2207

set_option maxHeartbeats 3000000 in
theorem block48 (n : ℕ) (hl : 48 ≤ n) (hu : n ≤ 62) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 48 6 27 (by decide) pc2212
  · exact clearDigit 49 43 (by decide) pc2216
  · exact raiseDigit 50 7 7 (by decide) pc2219
  · exact raiseDigit 51 1 11 (by decide) pc2223
  · exact raiseDigit 52 8 50 (by decide) pc2226
  · exact clearDigit 53 31 (by decide) pc2230
  · exact raiseDigit 54 6 20 (by decide) pc2235
  · exact raiseDigit 55 3 1 (by decide) pc2237
  · exact raiseDigit 56 5 11 (by decide) pc2240
  · exact raiseDigit 57 1 48 (by decide) pc2246
  · exact raiseDigit 58 2 44 (by decide) pc2250
  · exact raiseDigit 59 4 7 (by decide) pc2255
  · exact raiseDigit 60 7 19 (by decide) pc2256
  · exact clearDigit 61 41 (by decide) pc2261
  · exact raiseDigit 62 2 13 (by decide) pc2264

set_option maxHeartbeats 3000000 in
theorem block63 (n : ℕ) (hl : 63 ≤ n) (hu : n ≤ 77) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 63 1 36 (by decide) pc2267
  · exact raiseDigit 64 6 10 (by decide) pc2269
  · exact clearDigit 65 11 (by decide) pc2274
  · exact raiseDigit 66 6 46 (by decide) pc2278
  · exact clearDigit 67 61 (by decide) pc2279
  · exact raiseDigit 68 2 44 (by decide) pc2284
  · exact raiseDigit 69 4 33 (by decide) pc2285
  · exact raiseDigit 70 6 24 (by decide) pc2289
  · exact raiseDigit 71 2 39 (by decide) pc2291
  · exact raiseDigit 72 3 43 (by decide) pc2296
  · exact raiseDigit 73 5 6 (by decide) pc2300
  · exact raiseDigit 74 1 10 (by decide) pc2303
  · exact raiseDigit 75 1 15 (by decide) pc2306
  · exact raiseDigit 76 6 27 (by decide) pc2310
  · exact raiseDigit 77 1 3 (by decide) pc2313

set_option maxHeartbeats 3000000 in
theorem block78 (n : ℕ) (hl : 78 ≤ n) (hu : n ≤ 92) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 78 3 69 (by decide) pc2314
  · exact raiseDigit 79 5 15 (by decide) pc2317
  · exact raiseDigit 80 4 54 (by decide) pc2319
  · exact raiseDigit 81 7 17 (by decide) pc2320
  · exact raiseDigit 82 6 31 (by decide) pc2322
  · exact clearDigit 83 79 (by decide) pc2323
  · exact raiseDigit 84 3 10 (by decide) pc2324
  · exact clearDigit 85 1 (by decide) pc2327
  · exact raiseDigit 86 2 24 (by decide) pc2329
  · exact raiseDigit 87 4 81 (by decide) pc2331
  · exact raiseDigit 88 3 68 (by decide) pc2335
  · exact raiseDigit 89 2 3 (by decide) pc2339
  · exact raiseDigit 90 6 29 (by decide) pc2342
  · exact raiseDigit 91 3 69 (by decide) pc2344
  · exact raiseDigit 92 4 22 (by decide) pc2347

set_option maxHeartbeats 3000000 in
theorem block93 (n : ℕ) (hl : 93 ≤ n) (hu : n ≤ 107) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 93 7 69 (by decide) pc2352
  · exact raiseDigit 94 6 67 (by decide) pc2354
  · exact raiseDigit 95 8 40 (by decide) pc2355
  · exact raiseDigit 96 7 22 (by decide) pc2359
  · exact raiseDigit 97 3 35 (by decide) pc2360
  · exact raiseDigit 98 5 18 (by decide) pc2361
  · exact raiseDigit 99 1 23 (by decide) pc2362
  · exact raiseDigit 100 2 19 (by decide) pc2363
  · exact clearDigit 101 77 (by decide) pc2366
  · exact raiseDigit 102 1 26 (by decide) pc2368
  · exact clearDigit 103 49 (by decide) pc2369
  · exact raiseDigit 104 8 19 (by decide) pc2370
  · exact raiseDigit 105 6 2 (by decide) pc2371
  · exact raiseDigit 106 5 59 (by decide) pc2373
  · exact raiseDigit 107 8 82 (by decide) pc2374

set_option maxHeartbeats 3000000 in
theorem block108 (n : ℕ) (hl : 108 ≤ n) (hu : n ≤ 117) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 108 3 108 (by decide) pc2375
  · exact clearDigit 109 61 (by decide) pc2376
  · exact raiseDigit 110 4 42 (by decide) pc2377
  · exact raiseDigit 111 4 102 (by decide) pc2378
  · exact raiseDigit 112 8 84 (by decide) pc2379
  · exact raiseDigit 113 1 42 (by decide) pc2381
  · exact raiseDigit 114 7 9 (by decide) pc2382
  · exact raiseDigit 115 6 51 (by decide) pc2384
  · exact raiseDigit 116 8 32 (by decide) pc2387
  · exact raiseDigit 117 1 75 (by decide) pc2388

set_option maxHeartbeats 3000000 in
theorem block118 (n : ℕ) (hl : 118 ≤ n) (hu : n ≤ 132) (h : H1) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 118 8 1 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 119 1 17 (by decide) pc2389
  · exact raiseDigit 120 6 95 (by decide) pc2391
  · exact clearDigit 121 117 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 122 8 13 (by decide) pc2392
  · exact raiseDigit 123 7 1 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 124 6 100 (by decide) pc2393
  · exact raiseDigit 125 1 71 (by decide) pc2394
  · exact raiseDigit 126 3 7 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 127 113 (by decide) pc2395
  · exact clearDigit 128 109 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 129 3 22 (by decide) pc2396
  · exact raiseDigit 130 6 0 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 131 4 10 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 132 4 8 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block133 (n : ℕ) (hl : 133 ≤ n) (hu : n ≤ 147) (h : H1) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact clearDigit 133 80 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 134 5 42 (by decide) pc2398
  · exact raiseDigit 135 6 0 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 136 101 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 137 1 64 (by decide) pc2399
  · exact raiseDigit 138 3 94 (by decide) pc2400
  · exact clearDigit 139 138 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 140 8 92 (by decide) pc2401
  · exact raiseDigit 141 1 23 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 142 3 17 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 143 109 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 144 6 10 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 145 56 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 146 4 71 (by decide) pc2402
  · exact raiseDigit 147 1 6 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block148 (n : ℕ) (hl : 148 ≤ n) (hu : n ≤ 162) (h : H1) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact clearDigit 148 15 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 149 101 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 150 7 18 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 151 91 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 152 25 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 153 1 15 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 154 3 20 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 155 5 7 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 156 6 58 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 157 89 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 158 4 40 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 159 4 26 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 160 101 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 161 134 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 162 3 27 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block163 (n : ℕ) (hl : 163 ≤ n) (hu : n ≤ 177) (h : H1) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact clearDigit 163 15 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 164 2 17 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 165 3 40 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 166 8 7 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 167 106 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 168 6 31 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 169 6 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 170 5 6 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 171 4 7 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 172 6 33 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 173 62 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 174 1 6 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 175 113 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 176 167 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 177 3 30 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block178 (n : ℕ) (hl : 178 ≤ n) (hu : n ≤ 192) (h : H1) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 178 8 104 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 179 64 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 180 6 19 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 181 17 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 182 8 31 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 183 4 9 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 184 37 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 185 161 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 186 4 27 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 187 3 17 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 188 8 22 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 189 7 9 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 190 2 2 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 191 80 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 192 7 25 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block193 (n : ℕ) (hl : 193 ≤ n) (hu : n ≤ 194) (h : H1) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact clearDigit 193 26 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 194 151 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block195 (n : ℕ) (hl : 195 ≤ n) (hu : n ≤ 209) (h : H2) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 195 6 13 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 196 2 37 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 197 1 6 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 198 7 21 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 199 137 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 200 53 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 201 6 6 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 202 2 24 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 203 131 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 204 4 38 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 205 199 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 206 4 23 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 207 3 5 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 208 95 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 209 163 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block210 (n : ℕ) (hl : 210 ≤ n) (hu : n ≤ 224) (h : H2) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 210 7 46 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 211 180 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 212 5 10 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 213 6 10 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 214 119 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 215 177 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 216 7 32 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 217 59 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 218 167 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 219 3 76 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 220 181 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 221 206 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 222 4 51 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 223 209 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 224 211 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block225 (n : ℕ) (hl : 225 ≤ n) (hu : n ≤ 239) (h : H2) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 225 6 34 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 226 223 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 227 215 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 228 4 2 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 229 32 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 230 127 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 231 1 12 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 232 169 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 233 208 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 234 7 22 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 235 207 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 236 8 46 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 237 3 5 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 238 2 59 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 239 208 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block240 (n : ℕ) (hl : 240 ≤ n) (hu : n ≤ 249) (h : H2) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 240 7 58 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 241 8 11 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 242 7 1 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 243 1 16 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 244 6 17 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 245 76 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 246 3 19 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 247 237 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 248 23 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 249 6 32 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block250 (n : ℕ) (hl : 250 ≤ n) (hu : n ≤ 264) (h : H3) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact clearDigit 250 147 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 251 144 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 252 3 42 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 253 2 13 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 254 2 3 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 255 4 20 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 256 143 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 257 129 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 258 6 27 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 259 235 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 260 7 46 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 261 3 82 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 262 151 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 263 244 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 264 7 33 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block265 (n : ℕ) (hl : 265 ≤ n) (hu : n ≤ 279) (h : H3) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 265 3 43 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 266 43 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 267 4 9 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 268 225 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 269 128 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 270 6 19 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 271 237 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 272 155 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 273 1 60 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 274 2 7 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 275 142 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 276 4 54 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 277 169 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 278 2 19 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 279 4 51 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block280 (n : ℕ) (hl : 280 ≤ n) (hu : n ≤ 294) (h : H3) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 280 2 30 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 281 188 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 282 3 25 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 283 199 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 284 53 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 285 7 11 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 286 8 32 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 287 54 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 288 3 37 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 289 183 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 290 247 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 291 4 60 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 292 3 68 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 293 286 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 294 1 16 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block295 (n : ℕ) (hl : 295 ≤ n) (hu : n ≤ 295) (h : H3) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 295 3 4 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block296 (n : ℕ) (hl : 296 ≤ n) (hu : n ≤ 310) (h : H4) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact clearDigit 296 13 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 297 4 12 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 298 8 25 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 299 295 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 300 7 13 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 301 3 2 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 302 7 1 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 303 4 12 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 304 269 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 305 303 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 306 7 42 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 307 105 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 308 223 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 309 3 29 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 310 5 29 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block311 (n : ℕ) (hl : 311 ≤ n) (hu : n ≤ 325) (h : H4) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact clearDigit 311 154 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 312 3 18 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 313 278 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 314 227 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 315 4 2 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 316 125 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 317 317 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 318 7 25 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 319 127 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 320 101 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 321 1 15 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 322 6 18 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 323 320 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 324 3 63 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 325 283 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 3000000 in
theorem block326 (n : ℕ) (hl : 326 ≤ n) (hu : n ≤ 332) (h : H4) :
    ∃ c : ℕ, c.Prime ∧ c ∈ candidateSet n := by
  interval_cases n
  · exact raiseDigit 326 2 1 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 327 1 5 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 328 135 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 329 289 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 330 7 22 (by decide) (h _ (by decide +kernel))
  · exact clearDigit 331 191 (by decide) (h _ (by decide +kernel))
  · exact raiseDigit 332 8 56 (by decide) (h _ (by decide +kernel))

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a084673_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hl hu _
  by_cases hn47 : n ≤ 47
  · exact block33 n (by omega) hn47
  by_cases hn62 : n ≤ 62
  · exact block48 n (by omega) hn62
  by_cases hn77 : n ≤ 77
  · exact block63 n (by omega) hn77
  by_cases hn92 : n ≤ 92
  · exact block78 n (by omega) hn92
  by_cases hn107 : n ≤ 107
  · exact block93 n (by omega) hn107
  by_cases hn117 : n ≤ 117
  · exact block108 n (by omega) hn117
  by_cases hn132 : n ≤ 132
  · exact block118 n (by omega) hn132 h1
  by_cases hn147 : n ≤ 147
  · exact block133 n (by omega) hn147 h1
  by_cases hn162 : n ≤ 162
  · exact block148 n (by omega) hn162 h1
  by_cases hn177 : n ≤ 177
  · exact block163 n (by omega) hn177 h1
  by_cases hn192 : n ≤ 192
  · exact block178 n (by omega) hn192 h1
  by_cases hn194 : n ≤ 194
  · exact block193 n (by omega) hn194 h1
  by_cases hn209 : n ≤ 209
  · exact block195 n (by omega) hn209 h2
  by_cases hn224 : n ≤ 224
  · exact block210 n (by omega) hn224 h2
  by_cases hn239 : n ≤ 239
  · exact block225 n (by omega) hn239 h2
  by_cases hn249 : n ≤ 249
  · exact block240 n (by omega) hn249 h2
  by_cases hn264 : n ≤ 264
  · exact block250 n (by omega) hn264 h3
  by_cases hn279 : n ≤ 279
  · exact block265 n (by omega) hn279 h3
  by_cases hn294 : n ≤ 294
  · exact block280 n (by omega) hn294 h3
  by_cases hn295 : n ≤ 295
  · exact block295 n (by omega) hn295 h3
  by_cases hn310 : n ≤ 310
  · exact block296 n (by omega) hn310 h4
  by_cases hn325 : n ≤ 325
  · exact block311 n (by omega) hn325 h4
  exact block326 n (by omega) hu h4

end OMA.R_oeis_a084673_R1_H2_R1_H1_R1_H1_R1
