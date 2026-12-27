import OMAReductions.R_oeis_a265433_R1

-- Reduction oeis-a265433.R1.H2.R1 of step oeis-a265433.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_oeis_a265433_R1_H2_R1

/- OEIS A265433, A137269. The unrestricted digit replacement argument
does not preserve primality. Instead, compare all competing products to
one certified prime at either of the two largest product levels.
We verify both conclusions of A265433 for every eligible n ≤ 210.
For larger n there is one prime existence question per residue. -/
open OMA.S_oeis_a265433

/- For each decimal digit d, d³/3^d is at most one. Among digits other
than 2, 3 and 4 its maximum is 125/243, attained by 5. This sharp gap
applies to arbitrary lists, including ones with zero digits. -/
theorem prod_cube (l : List ℕ) (hl : ∀ d ∈ l, d < 10) :
    l.prod ^ 3 ≤ 3 ^ l.sum := by
  induction l with
  | nil => simp
  | cons d l ih =>
    rw [List.sum_cons, List.prod_cons, mul_pow, pow_add]
    refine Nat.mul_le_mul ?_ (ih (fun _ hx => hl _ (List.mem_cons_of_mem _ hx)))
    have hd := hl d List.mem_cons_self
    interval_cases d <;> decide

theorem forbidden_digit (l : List ℕ) (hl : ∀ d ∈ l, d < 10)
    (d : ℕ) (hd : d ∈ l) (hbad : ¬ (d = 2 ∨ d = 3 ∨ d = 4)) :
    243 * l.prod ^ 3 ≤ 125 * 3 ^ l.sum := by
  have he := List.perm_cons_erase hd
  rw [he.prod_eq, he.sum_eq, List.prod_cons, List.sum_cons, mul_pow, pow_add,
    ← mul_assoc, ← mul_assoc]
  refine Nat.mul_le_mul ?_ (prod_cube _ (fun x hx => hl _ (List.mem_of_mem_erase hx)))
  have hb := hl d hd
  interval_cases d <;> first | decide | exact (hbad (by decide)).elim

/-- A single prime exceeding the cutoff proves both nonemptiness and the
restriction on every maximizer, regardless of the unconstrained optimum. -/
theorem witness_dominates (n p : ℕ) (hlt : p < 10^n) (hp : p.Prime)
    (hs : dsum p = n) (hprod : 125 * 3^n < 243 * dprod p ^ 3) :
    (S n).Nonempty ∧ ∀ q ∈ S n, ∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3 ∨ d = 4 := by
  let F := (Finset.range (10^n)).filter (fun x => x.Prime ∧ dsum x = n)
  have hpF : p ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp, hs⟩
  constructor
  · obtain ⟨q,hq,he⟩ := Finset.exists_mem_eq_sup F ⟨p,hpF⟩ dprod
    obtain ⟨hr,hpr,hsq⟩ := Finset.mem_filter.mp hq
    exact ⟨q,Finset.mem_filter.mpr ⟨hr,hpr,hsq,he.symm⟩⟩
  intro q hq d hd
  obtain ⟨_,_,hsq,he⟩ := Finset.mem_filter.mp hq
  have hle : dprod p ≤ dprod q := he.symm ▸ (Finset.le_sup (f := dprod) hpF : dprod p ≤ Mp n)
  by_contra hb
  have hbound := forbidden_digit _ (fun _ hx => Nat.digits_lt_base (by decide : 1 < 10) hx) d hd hb
  change 243 * dprod q ^ 3 ≤ 125 * 3 ^ dsum q at hbound
  rw [hsq] at hbound
  exact (not_lt_of_ge hbound) (hprod.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)))

theorem prod_pos_size (p n : ℕ) (hs : dsum p = n) (hp : 0 < dprod p) : p < 10^n := by
  have hlen (l : List ℕ) (h : 0 < l.prod) : l.length ≤ l.sum := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.prod_cons] at h
      have hd : 0 < d := Nat.pos_of_mul_pos_right h
      have hl : 0 < l.prod := Nat.pos_of_mul_pos_left h
      rw [List.length_cons, List.sum_cons]
      have := ih hl
      omega
  apply lt_of_lt_of_le (Nat.lt_base_pow_length_digits (b := 10) (m := p) (by decide))
  exact Nat.pow_le_pow_right (by decide) ((hlen _ hp).trans hs.le)

/-- After changing two 3s into three 2s the product is multiplied by 8/9.
Both possible second levels still beat the forbidden-digit bound. -/
theorem threshold (u t P : ℕ) (ht : t ≤ 5) (h : 2^t * 3^u ≤ P) :
    125 * 3^(2*t+3*u) < 243 * P^3 := by
  have ha : 125 * 3^(2*t) < 243 * (2^t)^3 := by interval_cases t <;> decide
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left 243 (Nat.pow_le_pow_left h 3))
  rw [pow_add, mul_pow, ← mul_assoc, ← mul_assoc, pow_mul' 3 3 u]
  exact Nat.mul_lt_mul_of_pos_right ha (by positivity)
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
private theorem pc89 : Nat.Prime 467 := by norm_num
private theorem pc90 : Nat.Prime 479 := by norm_num
private theorem pc91 : Nat.Prime 487 := by norm_num
private theorem pc92 : Nat.Prime 491 := by norm_num
private theorem pc93 : Nat.Prime 499 := by norm_num
private theorem pc94 : Nat.Prime 503 := by norm_num
private theorem pc95 : Nat.Prime 509 := by norm_num
private theorem pc96 : Nat.Prime 521 := by norm_num
private theorem pc97 : Nat.Prime 541 := by norm_num
private theorem pc98 : Nat.Prime 547 := by norm_num
private theorem pc99 : Nat.Prime 563 := by norm_num
private theorem pc100 : Nat.Prime 569 := by norm_num
private theorem pc101 : Nat.Prime 571 := by norm_num
private theorem pc102 : Nat.Prime 587 := by norm_num
private theorem pc103 : Nat.Prime 593 := by norm_num
private theorem pc104 : Nat.Prime 599 := by norm_num
private theorem pc105 : Nat.Prime 601 := by norm_num
private theorem pc106 : Nat.Prime 607 := by norm_num
private theorem pc107 : Nat.Prime 617 := by norm_num
private theorem pc108 : Nat.Prime 619 := by norm_num
private theorem pc109 : Nat.Prime 631 := by norm_num
private theorem pc110 : Nat.Prime 641 := by norm_num
private theorem pc111 : Nat.Prime 643 := by norm_num
private theorem pc112 : Nat.Prime 653 := by norm_num
private theorem pc113 : Nat.Prime 659 := by norm_num
private theorem pc114 : Nat.Prime 661 := by norm_num
private theorem pc115 : Nat.Prime 673 := by norm_num
private theorem pc116 : Nat.Prime 677 := by norm_num
private theorem pc117 : Nat.Prime 683 := by norm_num
private theorem pc118 : Nat.Prime 691 := by norm_num
private theorem pc119 : Nat.Prime 701 := by norm_num
private theorem pc120 : Nat.Prime 709 := by norm_num
private theorem pc121 : Nat.Prime 719 := by norm_num
private theorem pc122 : Nat.Prime 727 := by norm_num
private theorem pc123 : Nat.Prime 733 := by norm_num
private theorem pc124 : Nat.Prime 739 := by norm_num
private theorem pc125 : Nat.Prime 743 := by norm_num
private theorem pc126 : Nat.Prime 751 := by norm_num
private theorem pc127 : Nat.Prime 757 := by norm_num
private theorem pc128 : Nat.Prime 761 := by norm_num
private theorem pc129 : Nat.Prime 769 := by norm_num
private theorem pc130 : Nat.Prime 773 := by norm_num
private theorem pc131 : Nat.Prime 809 := by norm_num
private theorem pc132 : Nat.Prime 811 := by norm_num
private theorem pc133 : Nat.Prime 821 := by norm_num
private theorem pc134 : Nat.Prime 827 := by norm_num
private theorem pc135 : Nat.Prime 829 := by norm_num
private theorem pc136 : Nat.Prime 839 := by norm_num
private theorem pc137 : Nat.Prime 853 := by norm_num
private theorem pc138 : Nat.Prime 857 := by norm_num
private theorem pc139 : Nat.Prime 859 := by norm_num
private theorem pc140 : Nat.Prime 863 := by norm_num
private theorem pc141 : Nat.Prime 877 := by norm_num
private theorem pc142 : Nat.Prime 881 := by norm_num
private theorem pc143 : Nat.Prime 883 := by norm_num
private theorem pc144 : Nat.Prime 887 := by norm_num
private theorem pc145 : Nat.Prime 907 := by norm_num
private theorem pc146 : Nat.Prime 911 := by norm_num
private theorem pc147 : Nat.Prime 919 := by norm_num
private theorem pc148 : Nat.Prime 929 := by norm_num
private theorem pc149 : Nat.Prime 937 := by norm_num
private theorem pc150 : Nat.Prime 947 := by norm_num
private theorem pc151 : Nat.Prime 967 := by norm_num
private theorem pc152 : Nat.Prime 971 := by norm_num
private theorem pc153 : Nat.Prime 977 := by norm_num
private theorem pc154 : Nat.Prime 983 := by norm_num
private theorem pc155 : Nat.Prime 991 := by norm_num
private theorem pc156 : Nat.Prime 997 := by norm_num
private theorem pc157 : Nat.Prime 1009 :=
  lower_lucas _ 10 11 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc158 : Nat.Prime 1013 :=
  lower_lucas _ 10 3 [2, 11, 23]
    (prCons pc0 (prCons pc4 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc159 : Nat.Prime 1021 :=
  lower_lucas _ 10 10 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc160 : Nat.Prime 1033 :=
  lower_lucas _ 11 5 [2, 3, 43]
    (prCons pc0 (prCons pc1 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc161 : Nat.Prime 1039 :=
  lower_lucas _ 11 3 [2, 3, 173]
    (prCons pc0 (prCons pc1 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc162 : Nat.Prime 1049 :=
  lower_lucas _ 11 3 [2, 131]
    (prCons pc0 (prCons pc31 prNil)) (by decide +kernel)
private theorem pc163 : Nat.Prime 1051 :=
  lower_lucas _ 11 7 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc164 : Nat.Prime 1061 :=
  lower_lucas _ 11 2 [2, 5, 53]
    (prCons pc0 (prCons pc2 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc165 : Nat.Prime 1087 :=
  lower_lucas _ 11 3 [2, 3, 181]
    (prCons pc0 (prCons pc1 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc166 : Nat.Prime 1091 :=
  lower_lucas _ 11 2 [2, 5, 109]
    (prCons pc0 (prCons pc2 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc167 : Nat.Prime 1093 :=
  lower_lucas _ 11 5 [2, 3, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc168 : Nat.Prime 1097 :=
  lower_lucas _ 11 3 [2, 137]
    (prCons pc0 (prCons pc32 prNil)) (by decide +kernel)
private theorem pc169 : Nat.Prime 1103 :=
  lower_lucas _ 11 5 [2, 19, 29]
    (prCons pc0 (prCons pc7 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc170 : Nat.Prime 1117 :=
  lower_lucas _ 11 2 [2, 3, 31]
    (prCons pc0 (prCons pc1 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc171 : Nat.Prime 1123 :=
  lower_lucas _ 11 2 [2, 3, 11, 17]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc172 : Nat.Prime 1151 :=
  lower_lucas _ 11 17 [2, 5, 23]
    (prCons pc0 (prCons pc2 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc173 : Nat.Prime 1153 :=
  lower_lucas _ 11 5 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc174 : Nat.Prime 1171 :=
  lower_lucas _ 11 2 [2, 3, 5, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc175 : Nat.Prime 1181 :=
  lower_lucas _ 11 7 [2, 5, 59]
    (prCons pc0 (prCons pc2 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc176 : Nat.Prime 1187 :=
  lower_lucas _ 11 2 [2, 593]
    (prCons pc0 (prCons pc103 prNil)) (by decide +kernel)
private theorem pc177 : Nat.Prime 1193 :=
  lower_lucas _ 11 3 [2, 149]
    (prCons pc0 (prCons pc34 prNil)) (by decide +kernel)
private theorem pc178 : Nat.Prime 1201 :=
  lower_lucas _ 11 11 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc179 : Nat.Prime 1229 :=
  lower_lucas _ 11 2 [2, 307]
    (prCons pc0 (prCons pc62 prNil)) (by decide +kernel)
private theorem pc180 : Nat.Prime 1249 :=
  lower_lucas _ 11 7 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc181 : Nat.Prime 1259 :=
  lower_lucas _ 11 2 [2, 17, 37]
    (prCons pc0 (prCons pc6 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc182 : Nat.Prime 1277 :=
  lower_lucas _ 11 2 [2, 11, 29]
    (prCons pc0 (prCons pc4 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc183 : Nat.Prime 1279 :=
  lower_lucas _ 11 3 [2, 3, 71]
    (prCons pc0 (prCons pc1 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc184 : Nat.Prime 1289 :=
  lower_lucas _ 11 6 [2, 7, 23]
    (prCons pc0 (prCons pc3 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc185 : Nat.Prime 1301 :=
  lower_lucas _ 11 2 [2, 5, 13]
    (prCons pc0 (prCons pc2 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc186 : Nat.Prime 1303 :=
  lower_lucas _ 11 6 [2, 3, 7, 31]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc187 : Nat.Prime 1307 :=
  lower_lucas _ 11 2 [2, 653]
    (prCons pc0 (prCons pc112 prNil)) (by decide +kernel)
private theorem pc188 : Nat.Prime 1321 :=
  lower_lucas _ 11 13 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc189 : Nat.Prime 1327 :=
  lower_lucas _ 11 3 [2, 3, 13, 17]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc190 : Nat.Prime 1367 :=
  lower_lucas _ 11 5 [2, 683]
    (prCons pc0 (prCons pc117 prNil)) (by decide +kernel)
private theorem pc191 : Nat.Prime 1381 :=
  lower_lucas _ 11 2 [2, 3, 5, 23]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc192 : Nat.Prime 1399 :=
  lower_lucas _ 11 13 [2, 3, 233]
    (prCons pc0 (prCons pc1 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc193 : Nat.Prime 1409 :=
  lower_lucas _ 11 3 [2, 11]
    (prCons pc0 (prCons pc4 prNil)) (by decide +kernel)
private theorem pc194 : Nat.Prime 1423 :=
  lower_lucas _ 11 3 [2, 3, 79]
    (prCons pc0 (prCons pc1 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc195 : Nat.Prime 1427 :=
  lower_lucas _ 11 2 [2, 23, 31]
    (prCons pc0 (prCons pc8 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc196 : Nat.Prime 1433 :=
  lower_lucas _ 11 3 [2, 179]
    (prCons pc0 (prCons pc40 prNil)) (by decide +kernel)
private theorem pc197 : Nat.Prime 1439 :=
  lower_lucas _ 11 7 [2, 719]
    (prCons pc0 (prCons pc121 prNil)) (by decide +kernel)
private theorem pc198 : Nat.Prime 1453 :=
  lower_lucas _ 11 2 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc199 : Nat.Prime 1459 :=
  lower_lucas _ 11 3 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc200 : Nat.Prime 1471 :=
  lower_lucas _ 11 6 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc201 : Nat.Prime 1481 :=
  lower_lucas _ 11 3 [2, 5, 37]
    (prCons pc0 (prCons pc2 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc202 : Nat.Prime 1483 :=
  lower_lucas _ 11 2 [2, 3, 13, 19]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc203 : Nat.Prime 1489 :=
  lower_lucas _ 11 14 [2, 3, 31]
    (prCons pc0 (prCons pc1 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc204 : Nat.Prime 1493 :=
  lower_lucas _ 11 2 [2, 373]
    (prCons pc0 (prCons pc73 prNil)) (by decide +kernel)
private theorem pc205 : Nat.Prime 1523 :=
  lower_lucas _ 11 2 [2, 761]
    (prCons pc0 (prCons pc128 prNil)) (by decide +kernel)
private theorem pc206 : Nat.Prime 1531 :=
  lower_lucas _ 11 2 [2, 3, 5, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc207 : Nat.Prime 1543 :=
  lower_lucas _ 11 5 [2, 3, 257]
    (prCons pc0 (prCons pc1 (prCons pc54 prNil))) (by decide +kernel)
private theorem pc208 : Nat.Prime 1553 :=
  lower_lucas _ 11 3 [2, 97]
    (prCons pc0 (prCons pc24 prNil)) (by decide +kernel)
private theorem pc209 : Nat.Prime 1559 :=
  lower_lucas _ 11 19 [2, 19, 41]
    (prCons pc0 (prCons pc7 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc210 : Nat.Prime 1571 :=
  lower_lucas _ 11 2 [2, 5, 157]
    (prCons pc0 (prCons pc2 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc211 : Nat.Prime 1579 :=
  lower_lucas _ 11 3 [2, 3, 263]
    (prCons pc0 (prCons pc1 (prCons pc55 prNil))) (by decide +kernel)
private theorem pc212 : Nat.Prime 1601 :=
  lower_lucas _ 11 3 [2, 5]
    (prCons pc0 (prCons pc2 prNil)) (by decide +kernel)
private theorem pc213 : Nat.Prime 1607 :=
  lower_lucas _ 11 5 [2, 11, 73]
    (prCons pc0 (prCons pc4 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc214 : Nat.Prime 1609 :=
  lower_lucas _ 11 7 [2, 3, 67]
    (prCons pc0 (prCons pc1 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc215 : Nat.Prime 1613 :=
  lower_lucas _ 11 3 [2, 13, 31]
    (prCons pc0 (prCons pc5 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc216 : Nat.Prime 1619 :=
  lower_lucas _ 11 2 [2, 809]
    (prCons pc0 (prCons pc131 prNil)) (by decide +kernel)
private theorem pc217 : Nat.Prime 1663 :=
  lower_lucas _ 11 3 [2, 3, 277]
    (prCons pc0 (prCons pc1 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc218 : Nat.Prime 1667 :=
  lower_lucas _ 11 2 [2, 7, 17]
    (prCons pc0 (prCons pc3 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc219 : Nat.Prime 1697 :=
  lower_lucas _ 11 3 [2, 53]
    (prCons pc0 (prCons pc15 prNil)) (by decide +kernel)
private theorem pc220 : Nat.Prime 1699 :=
  lower_lucas _ 11 3 [2, 3, 283]
    (prCons pc0 (prCons pc1 (prCons pc60 prNil))) (by decide +kernel)
private theorem pc221 : Nat.Prime 1723 :=
  lower_lucas _ 11 3 [2, 3, 7, 41]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc222 : Nat.Prime 1733 :=
  lower_lucas _ 11 2 [2, 433]
    (prCons pc0 (prCons pc83 prNil)) (by decide +kernel)
private theorem pc223 : Nat.Prime 1777 :=
  lower_lucas _ 11 5 [2, 3, 37]
    (prCons pc0 (prCons pc1 (prCons pc11 prNil))) (by decide +kernel)
private theorem pc224 : Nat.Prime 1787 :=
  lower_lucas _ 11 2 [2, 19, 47]
    (prCons pc0 (prCons pc7 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc225 : Nat.Prime 1811 :=
  lower_lucas _ 11 6 [2, 5, 181]
    (prCons pc0 (prCons pc2 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc226 : Nat.Prime 1823 :=
  lower_lucas _ 11 5 [2, 911]
    (prCons pc0 (prCons pc146 prNil)) (by decide +kernel)
private theorem pc227 : Nat.Prime 1867 :=
  lower_lucas _ 11 2 [2, 3, 311]
    (prCons pc0 (prCons pc1 (prCons pc63 prNil))) (by decide +kernel)
private theorem pc228 : Nat.Prime 1871 :=
  lower_lucas _ 11 14 [2, 5, 11, 17]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc229 : Nat.Prime 1877 :=
  lower_lucas _ 11 2 [2, 7, 67]
    (prCons pc0 (prCons pc3 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc230 : Nat.Prime 1879 :=
  lower_lucas _ 11 6 [2, 3, 313]
    (prCons pc0 (prCons pc1 (prCons pc64 prNil))) (by decide +kernel)
private theorem pc231 : Nat.Prime 1889 :=
  lower_lucas _ 11 3 [2, 59]
    (prCons pc0 (prCons pc16 prNil)) (by decide +kernel)
private theorem pc232 : Nat.Prime 1973 :=
  lower_lucas _ 11 2 [2, 17, 29]
    (prCons pc0 (prCons pc6 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc233 : Nat.Prime 1987 :=
  lower_lucas _ 11 2 [2, 3, 331]
    (prCons pc0 (prCons pc1 (prCons pc66 prNil))) (by decide +kernel)
private theorem pc234 : Nat.Prime 2017 :=
  lower_lucas _ 11 5 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc235 : Nat.Prime 2029 :=
  lower_lucas _ 11 2 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc236 : Nat.Prime 2053 :=
  lower_lucas _ 12 2 [2, 3, 19]
    (prCons pc0 (prCons pc1 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc237 : Nat.Prime 2083 :=
  lower_lucas _ 12 2 [2, 3, 347]
    (prCons pc0 (prCons pc1 (prCons pc68 prNil))) (by decide +kernel)
private theorem pc238 : Nat.Prime 2087 :=
  lower_lucas _ 12 5 [2, 7, 149]
    (prCons pc0 (prCons pc3 (prCons pc34 prNil))) (by decide +kernel)
private theorem pc239 : Nat.Prime 2113 :=
  lower_lucas _ 12 5 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc240 : Nat.Prime 2137 :=
  lower_lucas _ 12 10 [2, 3, 89]
    (prCons pc0 (prCons pc1 (prCons pc23 prNil))) (by decide +kernel)
private theorem pc241 : Nat.Prime 2141 :=
  lower_lucas _ 12 2 [2, 5, 107]
    (prCons pc0 (prCons pc2 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc242 : Nat.Prime 2153 :=
  lower_lucas _ 12 3 [2, 269]
    (prCons pc0 (prCons pc56 prNil)) (by decide +kernel)
private theorem pc243 : Nat.Prime 2161 :=
  lower_lucas _ 12 23 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc244 : Nat.Prime 2207 :=
  lower_lucas _ 12 5 [2, 1103]
    (prCons pc0 (prCons pc169 prNil)) (by decide +kernel)
private theorem pc245 : Nat.Prime 2213 :=
  lower_lucas _ 12 2 [2, 7, 79]
    (prCons pc0 (prCons pc3 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc246 : Nat.Prime 2221 :=
  lower_lucas _ 12 2 [2, 3, 5, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc247 : Nat.Prime 2269 :=
  lower_lucas _ 12 2 [2, 3, 7]
    (prCons pc0 (prCons pc1 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc248 : Nat.Prime 2273 :=
  lower_lucas _ 12 3 [2, 71]
    (prCons pc0 (prCons pc19 prNil)) (by decide +kernel)
private theorem pc249 : Nat.Prime 2281 :=
  lower_lucas _ 12 7 [2, 3, 5, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc250 : Nat.Prime 2287 :=
  lower_lucas _ 12 19 [2, 3, 127]
    (prCons pc0 (prCons pc1 (prCons pc30 prNil))) (by decide +kernel)
private theorem pc251 : Nat.Prime 2293 :=
  lower_lucas _ 12 2 [2, 3, 191]
    (prCons pc0 (prCons pc1 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc252 : Nat.Prime 2311 :=
  lower_lucas _ 12 3 [2, 3, 5, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 prNil))))) (by decide +kernel)
private theorem pc253 : Nat.Prime 2333 :=
  lower_lucas _ 12 2 [2, 11, 53]
    (prCons pc0 (prCons pc4 (prCons pc15 prNil))) (by decide +kernel)
private theorem pc254 : Nat.Prime 2339 :=
  lower_lucas _ 12 2 [2, 7, 167]
    (prCons pc0 (prCons pc3 (prCons pc38 prNil))) (by decide +kernel)
private theorem pc255 : Nat.Prime 2347 :=
  lower_lucas _ 12 3 [2, 3, 17, 23]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc256 : Nat.Prime 2357 :=
  lower_lucas _ 12 2 [2, 19, 31]
    (prCons pc0 (prCons pc7 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc257 : Nat.Prime 2377 :=
  lower_lucas _ 12 5 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc258 : Nat.Prime 2393 :=
  lower_lucas _ 12 3 [2, 13, 23]
    (prCons pc0 (prCons pc5 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc259 : Nat.Prime 2399 :=
  lower_lucas _ 12 11 [2, 11, 109]
    (prCons pc0 (prCons pc4 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc260 : Nat.Prime 2417 :=
  lower_lucas _ 12 3 [2, 151]
    (prCons pc0 (prCons pc35 prNil)) (by decide +kernel)
private theorem pc261 : Nat.Prime 2423 :=
  lower_lucas _ 12 5 [2, 7, 173]
    (prCons pc0 (prCons pc3 (prCons pc39 prNil))) (by decide +kernel)
private theorem pc262 : Nat.Prime 2437 :=
  lower_lucas _ 12 2 [2, 3, 7, 29]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc263 : Nat.Prime 2459 :=
  lower_lucas _ 12 2 [2, 1229]
    (prCons pc0 (prCons pc179 prNil)) (by decide +kernel)
private theorem pc264 : Nat.Prime 2521 :=
  lower_lucas _ 12 17 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc265 : Nat.Prime 2539 :=
  lower_lucas _ 12 2 [2, 3, 47]
    (prCons pc0 (prCons pc1 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc266 : Nat.Prime 2543 :=
  lower_lucas _ 12 5 [2, 31, 41]
    (prCons pc0 (prCons pc10 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc267 : Nat.Prime 2579 :=
  lower_lucas _ 12 2 [2, 1289]
    (prCons pc0 (prCons pc184 prNil)) (by decide +kernel)
private theorem pc268 : Nat.Prime 2677 :=
  lower_lucas _ 12 2 [2, 3, 223]
    (prCons pc0 (prCons pc1 (prCons pc47 prNil))) (by decide +kernel)
private theorem pc269 : Nat.Prime 2683 :=
  lower_lucas _ 12 2 [2, 3, 149]
    (prCons pc0 (prCons pc1 (prCons pc34 prNil))) (by decide +kernel)
private theorem pc270 : Nat.Prime 2687 :=
  lower_lucas _ 12 5 [2, 17, 79]
    (prCons pc0 (prCons pc6 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc271 : Nat.Prime 2693 :=
  lower_lucas _ 12 2 [2, 673]
    (prCons pc0 (prCons pc115 prNil)) (by decide +kernel)
private theorem pc272 : Nat.Prime 2707 :=
  lower_lucas _ 12 2 [2, 3, 11, 41]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc273 : Nat.Prime 2713 :=
  lower_lucas _ 12 5 [2, 3, 113]
    (prCons pc0 (prCons pc1 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc274 : Nat.Prime 2731 :=
  lower_lucas _ 12 3 [2, 3, 5, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 prNil))))) (by decide +kernel)
private theorem pc275 : Nat.Prime 2749 :=
  lower_lucas _ 12 6 [2, 3, 229]
    (prCons pc0 (prCons pc1 (prCons pc49 prNil))) (by decide +kernel)
private theorem pc276 : Nat.Prime 2789 :=
  lower_lucas _ 12 2 [2, 17, 41]
    (prCons pc0 (prCons pc6 (prCons pc12 prNil))) (by decide +kernel)
private theorem pc277 : Nat.Prime 2791 :=
  lower_lucas _ 12 6 [2, 3, 5, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc278 : Nat.Prime 2819 :=
  lower_lucas _ 12 2 [2, 1409]
    (prCons pc0 (prCons pc193 prNil)) (by decide +kernel)
private theorem pc279 : Nat.Prime 2837 :=
  lower_lucas _ 12 2 [2, 709]
    (prCons pc0 (prCons pc120 prNil)) (by decide +kernel)
private theorem pc280 : Nat.Prime 2843 :=
  lower_lucas _ 12 2 [2, 7, 29]
    (prCons pc0 (prCons pc3 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc281 : Nat.Prime 2861 :=
  lower_lucas _ 12 2 [2, 5, 11, 13]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc282 : Nat.Prime 2909 :=
  lower_lucas _ 12 2 [2, 727]
    (prCons pc0 (prCons pc122 prNil)) (by decide +kernel)
private theorem pc283 : Nat.Prime 2917 :=
  lower_lucas _ 12 5 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc284 : Nat.Prime 2939 :=
  lower_lucas _ 12 2 [2, 13, 113]
    (prCons pc0 (prCons pc5 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc285 : Nat.Prime 2957 :=
  lower_lucas _ 12 2 [2, 739]
    (prCons pc0 (prCons pc124 prNil)) (by decide +kernel)
private theorem pc286 : Nat.Prime 2963 :=
  lower_lucas _ 12 2 [2, 1481]
    (prCons pc0 (prCons pc201 prNil)) (by decide +kernel)
private theorem pc287 : Nat.Prime 3049 :=
  lower_lucas _ 12 11 [2, 3, 127]
    (prCons pc0 (prCons pc1 (prCons pc30 prNil))) (by decide +kernel)
private theorem pc288 : Nat.Prime 3079 :=
  lower_lucas _ 12 6 [2, 3, 19]
    (prCons pc0 (prCons pc1 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc289 : Nat.Prime 3137 :=
  lower_lucas _ 12 3 [2, 7]
    (prCons pc0 (prCons pc3 prNil)) (by decide +kernel)
private theorem pc290 : Nat.Prime 3169 :=
  lower_lucas _ 12 7 [2, 3, 11]
    (prCons pc0 (prCons pc1 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc291 : Nat.Prime 3181 :=
  lower_lucas _ 12 7 [2, 3, 5, 53]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc292 : Nat.Prime 3187 :=
  lower_lucas _ 12 2 [2, 3, 59]
    (prCons pc0 (prCons pc1 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc293 : Nat.Prime 3203 :=
  lower_lucas _ 12 2 [2, 1601]
    (prCons pc0 (prCons pc212 prNil)) (by decide +kernel)
private theorem pc294 : Nat.Prime 3209 :=
  lower_lucas _ 12 3 [2, 401]
    (prCons pc0 (prCons pc78 prNil)) (by decide +kernel)
private theorem pc295 : Nat.Prime 3221 :=
  lower_lucas _ 12 10 [2, 5, 7, 23]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc296 : Nat.Prime 3251 :=
  lower_lucas _ 12 6 [2, 5, 13]
    (prCons pc0 (prCons pc2 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc297 : Nat.Prime 3259 :=
  lower_lucas _ 12 3 [2, 3, 181]
    (prCons pc0 (prCons pc1 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc298 : Nat.Prime 3271 :=
  lower_lucas _ 12 3 [2, 3, 5, 109]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc299 : Nat.Prime 3307 :=
  lower_lucas _ 12 2 [2, 3, 19, 29]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc300 : Nat.Prime 3319 :=
  lower_lucas _ 12 6 [2, 3, 7, 79]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc301 : Nat.Prime 3329 :=
  lower_lucas _ 12 3 [2, 13]
    (prCons pc0 (prCons pc5 prNil)) (by decide +kernel)
private theorem pc302 : Nat.Prime 3371 :=
  lower_lucas _ 12 2 [2, 5, 337]
    (prCons pc0 (prCons pc2 (prCons pc67 prNil))) (by decide +kernel)
private theorem pc303 : Nat.Prime 3373 :=
  lower_lucas _ 12 5 [2, 3, 281]
    (prCons pc0 (prCons pc1 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc304 : Nat.Prime 3389 :=
  lower_lucas _ 12 3 [2, 7, 11]
    (prCons pc0 (prCons pc3 (prCons pc4 prNil))) (by decide +kernel)
private theorem pc305 : Nat.Prime 3391 :=
  lower_lucas _ 12 3 [2, 3, 5, 113]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc29 prNil)))) (by decide +kernel)
private theorem pc306 : Nat.Prime 3407 :=
  lower_lucas _ 12 5 [2, 13, 131]
    (prCons pc0 (prCons pc5 (prCons pc31 prNil))) (by decide +kernel)
private theorem pc307 : Nat.Prime 3413 :=
  lower_lucas _ 12 2 [2, 853]
    (prCons pc0 (prCons pc137 prNil)) (by decide +kernel)
private theorem pc308 : Nat.Prime 3541 :=
  lower_lucas _ 12 7 [2, 3, 5, 59]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc309 : Nat.Prime 3559 :=
  lower_lucas _ 12 3 [2, 3, 593]
    (prCons pc0 (prCons pc1 (prCons pc103 prNil))) (by decide +kernel)
private theorem pc310 : Nat.Prime 3571 :=
  lower_lucas _ 12 2 [2, 3, 5, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc6 prNil))))) (by decide +kernel)
private theorem pc311 : Nat.Prime 3613 :=
  lower_lucas _ 12 2 [2, 3, 7, 43]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc312 : Nat.Prime 3643 :=
  lower_lucas _ 12 2 [2, 3, 607]
    (prCons pc0 (prCons pc1 (prCons pc106 prNil))) (by decide +kernel)
private theorem pc313 : Nat.Prime 3719 :=
  lower_lucas _ 12 7 [2, 11, 13]
    (prCons pc0 (prCons pc4 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc314 : Nat.Prime 3739 :=
  lower_lucas _ 12 7 [2, 3, 7, 89]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc315 : Nat.Prime 3767 :=
  lower_lucas _ 12 5 [2, 7, 269]
    (prCons pc0 (prCons pc3 (prCons pc56 prNil))) (by decide +kernel)
private theorem pc316 : Nat.Prime 3779 :=
  lower_lucas _ 12 2 [2, 1889]
    (prCons pc0 (prCons pc231 prNil)) (by decide +kernel)
private theorem pc317 : Nat.Prime 3821 :=
  lower_lucas _ 12 3 [2, 5, 191]
    (prCons pc0 (prCons pc2 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc318 : Nat.Prime 3847 :=
  lower_lucas _ 12 5 [2, 3, 641]
    (prCons pc0 (prCons pc1 (prCons pc110 prNil))) (by decide +kernel)
private theorem pc319 : Nat.Prime 3889 :=
  lower_lucas _ 12 11 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc320 : Nat.Prime 3911 :=
  lower_lucas _ 12 13 [2, 5, 17, 23]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc321 : Nat.Prime 3917 :=
  lower_lucas _ 12 2 [2, 11, 89]
    (prCons pc0 (prCons pc4 (prCons pc23 prNil))) (by decide +kernel)
private theorem pc322 : Nat.Prime 3943 :=
  lower_lucas _ 12 3 [2, 3, 73]
    (prCons pc0 (prCons pc1 (prCons pc20 prNil))) (by decide +kernel)
private theorem pc323 : Nat.Prime 4001 :=
  lower_lucas _ 12 3 [2, 5]
    (prCons pc0 (prCons pc2 prNil)) (by decide +kernel)
private theorem pc324 : Nat.Prime 4073 :=
  lower_lucas _ 12 3 [2, 509]
    (prCons pc0 (prCons pc95 prNil)) (by decide +kernel)
private theorem pc325 : Nat.Prime 4157 :=
  lower_lucas _ 13 2 [2, 1039]
    (prCons pc0 (prCons pc161 prNil)) (by decide +kernel)
private theorem pc326 : Nat.Prime 4159 :=
  lower_lucas _ 13 3 [2, 3, 7, 11]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc327 : Nat.Prime 4217 :=
  lower_lucas _ 13 3 [2, 17, 31]
    (prCons pc0 (prCons pc6 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc328 : Nat.Prime 4229 :=
  lower_lucas _ 13 2 [2, 7, 151]
    (prCons pc0 (prCons pc3 (prCons pc35 prNil))) (by decide +kernel)
private theorem pc329 : Nat.Prime 4243 :=
  lower_lucas _ 13 2 [2, 3, 7, 101]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc330 : Nat.Prime 4271 :=
  lower_lucas _ 13 7 [2, 5, 7, 61]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc17 prNil)))) (by decide +kernel)
private theorem pc331 : Nat.Prime 4363 :=
  lower_lucas _ 13 2 [2, 3, 727]
    (prCons pc0 (prCons pc1 (prCons pc122 prNil))) (by decide +kernel)
private theorem pc332 : Nat.Prime 4373 :=
  lower_lucas _ 13 2 [2, 1093]
    (prCons pc0 (prCons pc167 prNil)) (by decide +kernel)
private theorem pc333 : Nat.Prime 4391 :=
  lower_lucas _ 13 14 [2, 5, 439]
    (prCons pc0 (prCons pc2 (prCons pc84 prNil))) (by decide +kernel)
private theorem pc334 : Nat.Prime 4409 :=
  lower_lucas _ 13 3 [2, 19, 29]
    (prCons pc0 (prCons pc7 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc335 : Nat.Prime 4423 :=
  lower_lucas _ 13 3 [2, 3, 11, 67]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc336 : Nat.Prime 4441 :=
  lower_lucas _ 13 21 [2, 3, 5, 37]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc337 : Nat.Prime 4507 :=
  lower_lucas _ 13 2 [2, 3, 751]
    (prCons pc0 (prCons pc1 (prCons pc126 prNil))) (by decide +kernel)
private theorem pc338 : Nat.Prime 4519 :=
  lower_lucas _ 13 3 [2, 3, 251]
    (prCons pc0 (prCons pc1 (prCons pc53 prNil))) (by decide +kernel)
private theorem pc339 : Nat.Prime 4547 :=
  lower_lucas _ 13 2 [2, 2273]
    (prCons pc0 (prCons pc248 prNil)) (by decide +kernel)
private theorem pc340 : Nat.Prime 4583 :=
  lower_lucas _ 13 5 [2, 29, 79]
    (prCons pc0 (prCons pc9 (prCons pc21 prNil))) (by decide +kernel)
private theorem pc341 : Nat.Prime 4603 :=
  lower_lucas _ 13 2 [2, 3, 13, 59]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc342 : Nat.Prime 4643 :=
  lower_lucas _ 13 5 [2, 11, 211]
    (prCons pc0 (prCons pc4 (prCons pc46 prNil))) (by decide +kernel)
private theorem pc343 : Nat.Prime 4691 :=
  lower_lucas _ 13 2 [2, 5, 7, 67]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc344 : Nat.Prime 4801 :=
  lower_lucas _ 13 7 [2, 3, 5]
    (prCons pc0 (prCons pc1 (prCons pc2 prNil))) (by decide +kernel)
private theorem pc345 : Nat.Prime 4889 :=
  lower_lucas _ 13 3 [2, 13, 47]
    (prCons pc0 (prCons pc5 (prCons pc14 prNil))) (by decide +kernel)
private theorem pc346 : Nat.Prime 4909 :=
  lower_lucas _ 13 6 [2, 3, 409]
    (prCons pc0 (prCons pc1 (prCons pc79 prNil))) (by decide +kernel)
private theorem pc347 : Nat.Prime 4933 :=
  lower_lucas _ 13 2 [2, 3, 137]
    (prCons pc0 (prCons pc1 (prCons pc32 prNil))) (by decide +kernel)
private theorem pc348 : Nat.Prime 4937 :=
  lower_lucas _ 13 3 [2, 617]
    (prCons pc0 (prCons pc107 prNil)) (by decide +kernel)
private theorem pc349 : Nat.Prime 4951 :=
  lower_lucas _ 13 6 [2, 3, 5, 11]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 prNil)))) (by decide +kernel)
private theorem pc350 : Nat.Prime 5051 :=
  lower_lucas _ 13 2 [2, 5, 101]
    (prCons pc0 (prCons pc2 (prCons pc25 prNil))) (by decide +kernel)
private theorem pc351 : Nat.Prime 5059 :=
  lower_lucas _ 13 2 [2, 3, 281]
    (prCons pc0 (prCons pc1 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc352 : Nat.Prime 5087 :=
  lower_lucas _ 13 5 [2, 2543]
    (prCons pc0 (prCons pc266 prNil)) (by decide +kernel)
private theorem pc353 : Nat.Prime 5107 :=
  lower_lucas _ 13 2 [2, 3, 23, 37]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc354 : Nat.Prime 5179 :=
  lower_lucas _ 13 2 [2, 3, 863]
    (prCons pc0 (prCons pc1 (prCons pc140 prNil))) (by decide +kernel)
private theorem pc355 : Nat.Prime 5297 :=
  lower_lucas _ 13 3 [2, 331]
    (prCons pc0 (prCons pc66 prNil)) (by decide +kernel)
private theorem pc356 : Nat.Prime 5323 :=
  lower_lucas _ 13 5 [2, 3, 887]
    (prCons pc0 (prCons pc1 (prCons pc144 prNil))) (by decide +kernel)
private theorem pc357 : Nat.Prime 5393 :=
  lower_lucas _ 13 3 [2, 337]
    (prCons pc0 (prCons pc67 prNil)) (by decide +kernel)
private theorem pc358 : Nat.Prime 5413 :=
  lower_lucas _ 13 5 [2, 3, 11, 41]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc359 : Nat.Prime 5449 :=
  lower_lucas _ 13 7 [2, 3, 227]
    (prCons pc0 (prCons pc1 (prCons pc48 prNil))) (by decide +kernel)
private theorem pc360 : Nat.Prime 5591 :=
  lower_lucas _ 13 11 [2, 5, 13, 43]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc361 : Nat.Prime 5779 :=
  lower_lucas _ 13 2 [2, 3, 107]
    (prCons pc0 (prCons pc1 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc362 : Nat.Prime 5791 :=
  lower_lucas _ 13 6 [2, 3, 5, 193]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc43 prNil)))) (by decide +kernel)
private theorem pc363 : Nat.Prime 5813 :=
  lower_lucas _ 13 2 [2, 1453]
    (prCons pc0 (prCons pc198 prNil)) (by decide +kernel)
private theorem pc364 : Nat.Prime 5827 :=
  lower_lucas _ 13 2 [2, 3, 971]
    (prCons pc0 (prCons pc1 (prCons pc152 prNil))) (by decide +kernel)
private theorem pc365 : Nat.Prime 5879 :=
  lower_lucas _ 13 11 [2, 2939]
    (prCons pc0 (prCons pc284 prNil)) (by decide +kernel)
private theorem pc366 : Nat.Prime 6079 :=
  lower_lucas _ 13 17 [2, 3, 1013]
    (prCons pc0 (prCons pc1 (prCons pc158 prNil))) (by decide +kernel)
private theorem pc367 : Nat.Prime 6133 :=
  lower_lucas _ 13 5 [2, 3, 7, 73]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc368 : Nat.Prime 6173 :=
  lower_lucas _ 13 2 [2, 1543]
    (prCons pc0 (prCons pc207 prNil)) (by decide +kernel)
private theorem pc369 : Nat.Prime 6199 :=
  lower_lucas _ 13 3 [2, 3, 1033]
    (prCons pc0 (prCons pc1 (prCons pc160 prNil))) (by decide +kernel)
private theorem pc370 : Nat.Prime 6247 :=
  lower_lucas _ 13 5 [2, 3, 347]
    (prCons pc0 (prCons pc1 (prCons pc68 prNil))) (by decide +kernel)
private theorem pc371 : Nat.Prime 6287 :=
  lower_lucas _ 13 7 [2, 7, 449]
    (prCons pc0 (prCons pc3 (prCons pc86 prNil))) (by decide +kernel)
private theorem pc372 : Nat.Prime 6299 :=
  lower_lucas _ 13 2 [2, 47, 67]
    (prCons pc0 (prCons pc14 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc373 : Nat.Prime 6361 :=
  lower_lucas _ 13 19 [2, 3, 5, 53]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc374 : Nat.Prime 6397 :=
  lower_lucas _ 13 2 [2, 3, 13, 41]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc375 : Nat.Prime 6427 :=
  lower_lucas _ 13 3 [2, 3, 7, 17]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc376 : Nat.Prime 6451 :=
  lower_lucas _ 13 3 [2, 3, 5, 43]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc377 : Nat.Prime 6547 :=
  lower_lucas _ 13 2 [2, 3, 1091]
    (prCons pc0 (prCons pc1 (prCons pc166 prNil))) (by decide +kernel)
private theorem pc378 : Nat.Prime 6607 :=
  lower_lucas _ 13 3 [2, 3, 367]
    (prCons pc0 (prCons pc1 (prCons pc72 prNil))) (by decide +kernel)
private theorem pc379 : Nat.Prime 6691 :=
  lower_lucas _ 13 2 [2, 3, 5, 223]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc47 prNil)))) (by decide +kernel)
private theorem pc380 : Nat.Prime 6793 :=
  lower_lucas _ 13 10 [2, 3, 283]
    (prCons pc0 (prCons pc1 (prCons pc60 prNil))) (by decide +kernel)
private theorem pc381 : Nat.Prime 6833 :=
  lower_lucas _ 13 3 [2, 7, 61]
    (prCons pc0 (prCons pc3 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc382 : Nat.Prime 6961 :=
  lower_lucas _ 13 13 [2, 3, 5, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc383 : Nat.Prime 7151 :=
  lower_lucas _ 13 7 [2, 5, 11, 13]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc384 : Nat.Prime 7177 :=
  lower_lucas _ 13 10 [2, 3, 13, 23]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc8 prNil)))) (by decide +kernel)
private theorem pc385 : Nat.Prime 7193 :=
  lower_lucas _ 13 3 [2, 29, 31]
    (prCons pc0 (prCons pc9 (prCons pc10 prNil))) (by decide +kernel)
private theorem pc386 : Nat.Prime 7219 :=
  lower_lucas _ 13 2 [2, 3, 401]
    (prCons pc0 (prCons pc1 (prCons pc78 prNil))) (by decide +kernel)
private theorem pc387 : Nat.Prime 7243 :=
  lower_lucas _ 13 2 [2, 3, 17, 71]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc388 : Nat.Prime 7309 :=
  lower_lucas _ 13 6 [2, 3, 7, 29]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 prNil)))) (by decide +kernel)
private theorem pc389 : Nat.Prime 7417 :=
  lower_lucas _ 13 5 [2, 3, 103]
    (prCons pc0 (prCons pc1 (prCons pc26 prNil))) (by decide +kernel)
private theorem pc390 : Nat.Prime 7507 :=
  lower_lucas _ 13 2 [2, 3, 139]
    (prCons pc0 (prCons pc1 (prCons pc33 prNil))) (by decide +kernel)
private theorem pc391 : Nat.Prime 7517 :=
  lower_lucas _ 13 2 [2, 1879]
    (prCons pc0 (prCons pc230 prNil)) (by decide +kernel)
private theorem pc392 : Nat.Prime 7561 :=
  lower_lucas _ 13 13 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc393 : Nat.Prime 7603 :=
  lower_lucas _ 13 2 [2, 3, 7, 181]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc41 prNil)))) (by decide +kernel)
private theorem pc394 : Nat.Prime 7669 :=
  lower_lucas _ 13 2 [2, 3, 71]
    (prCons pc0 (prCons pc1 (prCons pc19 prNil))) (by decide +kernel)
private theorem pc395 : Nat.Prime 7691 :=
  lower_lucas _ 13 2 [2, 5, 769]
    (prCons pc0 (prCons pc2 (prCons pc129 prNil))) (by decide +kernel)
private theorem pc396 : Nat.Prime 7753 :=
  lower_lucas _ 13 10 [2, 3, 17, 19]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc397 : Nat.Prime 7757 :=
  lower_lucas _ 13 2 [2, 7, 277]
    (prCons pc0 (prCons pc3 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc398 : Nat.Prime 7759 :=
  lower_lucas _ 13 3 [2, 3, 431]
    (prCons pc0 (prCons pc1 (prCons pc82 prNil))) (by decide +kernel)
private theorem pc399 : Nat.Prime 7823 :=
  lower_lucas _ 13 5 [2, 3911]
    (prCons pc0 (prCons pc320 prNil)) (by decide +kernel)
private theorem pc400 : Nat.Prime 7841 :=
  lower_lucas _ 13 12 [2, 5, 7]
    (prCons pc0 (prCons pc2 (prCons pc3 prNil))) (by decide +kernel)
private theorem pc401 : Nat.Prime 7927 :=
  lower_lucas _ 13 3 [2, 3, 1321]
    (prCons pc0 (prCons pc1 (prCons pc188 prNil))) (by decide +kernel)
private theorem pc402 : Nat.Prime 7933 :=
  lower_lucas _ 13 2 [2, 3, 661]
    (prCons pc0 (prCons pc1 (prCons pc114 prNil))) (by decide +kernel)
private theorem pc403 : Nat.Prime 7963 :=
  lower_lucas _ 13 5 [2, 3, 1327]
    (prCons pc0 (prCons pc1 (prCons pc189 prNil))) (by decide +kernel)
private theorem pc404 : Nat.Prime 8111 :=
  lower_lucas _ 13 11 [2, 5, 811]
    (prCons pc0 (prCons pc2 (prCons pc132 prNil))) (by decide +kernel)
private theorem pc405 : Nat.Prime 8179 :=
  lower_lucas _ 13 2 [2, 3, 29, 47]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc406 : Nat.Prime 8209 :=
  lower_lucas _ 14 7 [2, 3, 19]
    (prCons pc0 (prCons pc1 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc407 : Nat.Prime 8243 :=
  lower_lucas _ 14 2 [2, 13, 317]
    (prCons pc0 (prCons pc5 (prCons pc65 prNil))) (by decide +kernel)
private theorem pc408 : Nat.Prime 8263 :=
  lower_lucas _ 14 3 [2, 3, 17]
    (prCons pc0 (prCons pc1 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc409 : Nat.Prime 8287 :=
  lower_lucas _ 14 3 [2, 3, 1381]
    (prCons pc0 (prCons pc1 (prCons pc191 prNil))) (by decide +kernel)
private theorem pc410 : Nat.Prime 8291 :=
  lower_lucas _ 14 2 [2, 5, 829]
    (prCons pc0 (prCons pc2 (prCons pc135 prNil))) (by decide +kernel)
private theorem pc411 : Nat.Prime 8461 :=
  lower_lucas _ 14 6 [2, 3, 5, 47]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc14 prNil)))) (by decide +kernel)
private theorem pc412 : Nat.Prime 8543 :=
  lower_lucas _ 14 5 [2, 4271]
    (prCons pc0 (prCons pc330 prNil)) (by decide +kernel)
private theorem pc413 : Nat.Prime 8563 :=
  lower_lucas _ 14 2 [2, 3, 1427]
    (prCons pc0 (prCons pc1 (prCons pc195 prNil))) (by decide +kernel)
private theorem pc414 : Nat.Prime 8669 :=
  lower_lucas _ 14 2 [2, 11, 197]
    (prCons pc0 (prCons pc4 (prCons pc44 prNil))) (by decide +kernel)
private theorem pc415 : Nat.Prime 8681 :=
  lower_lucas _ 14 15 [2, 5, 7, 31]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc416 : Nat.Prime 8819 :=
  lower_lucas _ 14 2 [2, 4409]
    (prCons pc0 (prCons pc334 prNil)) (by decide +kernel)
private theorem pc417 : Nat.Prime 8839 :=
  lower_lucas _ 14 3 [2, 3, 491]
    (prCons pc0 (prCons pc1 (prCons pc92 prNil))) (by decide +kernel)
private theorem pc418 : Nat.Prime 9011 :=
  lower_lucas _ 14 2 [2, 5, 17, 53]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc419 : Nat.Prime 9103 :=
  lower_lucas _ 14 6 [2, 3, 37, 41]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc420 : Nat.Prime 9133 :=
  lower_lucas _ 14 6 [2, 3, 761]
    (prCons pc0 (prCons pc1 (prCons pc128 prNil))) (by decide +kernel)
private theorem pc421 : Nat.Prime 9277 :=
  lower_lucas _ 14 5 [2, 3, 773]
    (prCons pc0 (prCons pc1 (prCons pc130 prNil))) (by decide +kernel)
private theorem pc422 : Nat.Prime 9337 :=
  lower_lucas _ 14 5 [2, 3, 389]
    (prCons pc0 (prCons pc1 (prCons pc76 prNil))) (by decide +kernel)
private theorem pc423 : Nat.Prime 9413 :=
  lower_lucas _ 14 3 [2, 13, 181]
    (prCons pc0 (prCons pc5 (prCons pc41 prNil))) (by decide +kernel)
private theorem pc424 : Nat.Prime 9419 :=
  lower_lucas _ 14 2 [2, 17, 277]
    (prCons pc0 (prCons pc6 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc425 : Nat.Prime 9473 :=
  lower_lucas _ 14 3 [2, 37]
    (prCons pc0 (prCons pc11 prNil)) (by decide +kernel)
private theorem pc426 : Nat.Prime 9479 :=
  lower_lucas _ 14 7 [2, 7, 677]
    (prCons pc0 (prCons pc3 (prCons pc116 prNil))) (by decide +kernel)
private theorem pc427 : Nat.Prime 9643 :=
  lower_lucas _ 14 2 [2, 3, 1607]
    (prCons pc0 (prCons pc1 (prCons pc213 prNil))) (by decide +kernel)
private theorem pc428 : Nat.Prime 9973 :=
  lower_lucas _ 14 11 [2, 3, 277]
    (prCons pc0 (prCons pc1 (prCons pc58 prNil))) (by decide +kernel)
private theorem pc429 : Nat.Prime 10037 :=
  lower_lucas _ 14 2 [2, 13, 193]
    (prCons pc0 (prCons pc5 (prCons pc43 prNil))) (by decide +kernel)
private theorem pc430 : Nat.Prime 10103 :=
  lower_lucas _ 14 5 [2, 5051]
    (prCons pc0 (prCons pc350 prNil)) (by decide +kernel)
private theorem pc431 : Nat.Prime 10211 :=
  lower_lucas _ 14 6 [2, 5, 1021]
    (prCons pc0 (prCons pc2 (prCons pc159 prNil))) (by decide +kernel)
private theorem pc432 : Nat.Prime 10303 :=
  lower_lucas _ 14 3 [2, 3, 17, 101]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc433 : Nat.Prime 10399 :=
  lower_lucas _ 14 6 [2, 3, 1733]
    (prCons pc0 (prCons pc1 (prCons pc222 prNil))) (by decide +kernel)
private theorem pc434 : Nat.Prime 10457 :=
  lower_lucas _ 14 3 [2, 1307]
    (prCons pc0 (prCons pc187 prNil)) (by decide +kernel)
private theorem pc435 : Nat.Prime 10651 :=
  lower_lucas _ 14 7 [2, 3, 5, 71]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc436 : Nat.Prime 10687 :=
  lower_lucas _ 14 5 [2, 3, 13, 137]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc32 prNil)))) (by decide +kernel)
private theorem pc437 : Nat.Prime 10723 :=
  lower_lucas _ 14 2 [2, 3, 1787]
    (prCons pc0 (prCons pc1 (prCons pc224 prNil))) (by decide +kernel)
private theorem pc438 : Nat.Prime 10861 :=
  lower_lucas _ 14 2 [2, 3, 5, 181]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc41 prNil)))) (by decide +kernel)
private theorem pc439 : Nat.Prime 11057 :=
  lower_lucas _ 14 3 [2, 691]
    (prCons pc0 (prCons pc118 prNil)) (by decide +kernel)
private theorem pc440 : Nat.Prime 11161 :=
  lower_lucas _ 14 7 [2, 3, 5, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc441 : Nat.Prime 11171 :=
  lower_lucas _ 14 2 [2, 5, 1117]
    (prCons pc0 (prCons pc2 (prCons pc170 prNil))) (by decide +kernel)
private theorem pc442 : Nat.Prime 11329 :=
  lower_lucas _ 14 7 [2, 3, 59]
    (prCons pc0 (prCons pc1 (prCons pc16 prNil))) (by decide +kernel)
private theorem pc443 : Nat.Prime 11369 :=
  lower_lucas _ 14 3 [2, 7, 29]
    (prCons pc0 (prCons pc3 (prCons pc9 prNil))) (by decide +kernel)
private theorem pc444 : Nat.Prime 11783 :=
  lower_lucas _ 14 5 [2, 43, 137]
    (prCons pc0 (prCons pc13 (prCons pc32 prNil))) (by decide +kernel)
private theorem pc445 : Nat.Prime 11909 :=
  lower_lucas _ 14 2 [2, 13, 229]
    (prCons pc0 (prCons pc5 (prCons pc49 prNil))) (by decide +kernel)
private theorem pc446 : Nat.Prime 12329 :=
  lower_lucas _ 14 3 [2, 23, 67]
    (prCons pc0 (prCons pc8 (prCons pc18 prNil))) (by decide +kernel)
private theorem pc447 : Nat.Prime 12347 :=
  lower_lucas _ 14 2 [2, 6173]
    (prCons pc0 (prCons pc368 prNil)) (by decide +kernel)
private theorem pc448 : Nat.Prime 12517 :=
  lower_lucas _ 14 6 [2, 3, 7, 149]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc34 prNil)))) (by decide +kernel)
private theorem pc449 : Nat.Prime 12611 :=
  lower_lucas _ 14 2 [2, 5, 13, 97]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc450 : Nat.Prime 12907 :=
  lower_lucas _ 14 2 [2, 3, 239]
    (prCons pc0 (prCons pc1 (prCons pc51 prNil))) (by decide +kernel)
private theorem pc451 : Nat.Prime 12953 :=
  lower_lucas _ 14 3 [2, 1619]
    (prCons pc0 (prCons pc216 prNil)) (by decide +kernel)
private theorem pc452 : Nat.Prime 12967 :=
  lower_lucas _ 14 3 [2, 3, 2161]
    (prCons pc0 (prCons pc1 (prCons pc243 prNil))) (by decide +kernel)
private theorem pc453 : Nat.Prime 13007 :=
  lower_lucas _ 14 5 [2, 7, 929]
    (prCons pc0 (prCons pc3 (prCons pc148 prNil))) (by decide +kernel)
private theorem pc454 : Nat.Prime 13037 :=
  lower_lucas _ 14 2 [2, 3259]
    (prCons pc0 (prCons pc297 prNil)) (by decide +kernel)
private theorem pc455 : Nat.Prime 13259 :=
  lower_lucas _ 14 6 [2, 7, 947]
    (prCons pc0 (prCons pc3 (prCons pc150 prNil))) (by decide +kernel)
private theorem pc456 : Nat.Prime 13381 :=
  lower_lucas _ 14 10 [2, 3, 5, 223]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc47 prNil)))) (by decide +kernel)
private theorem pc457 : Nat.Prime 13649 :=
  lower_lucas _ 14 3 [2, 853]
    (prCons pc0 (prCons pc137 prNil)) (by decide +kernel)
private theorem pc458 : Nat.Prime 13933 :=
  lower_lucas _ 14 2 [2, 3, 43]
    (prCons pc0 (prCons pc1 (prCons pc13 prNil))) (by decide +kernel)
private theorem pc459 : Nat.Prime 14149 :=
  lower_lucas _ 14 6 [2, 3, 131]
    (prCons pc0 (prCons pc1 (prCons pc31 prNil))) (by decide +kernel)
private theorem pc460 : Nat.Prime 14197 :=
  lower_lucas _ 14 11 [2, 3, 7, 13]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 prNil)))) (by decide +kernel)
private theorem pc461 : Nat.Prime 14303 :=
  lower_lucas _ 14 5 [2, 7151]
    (prCons pc0 (prCons pc383 prNil)) (by decide +kernel)
private theorem pc462 : Nat.Prime 14447 :=
  lower_lucas _ 14 5 [2, 31, 233]
    (prCons pc0 (prCons pc10 (prCons pc50 prNil))) (by decide +kernel)
private theorem pc463 : Nat.Prime 14503 :=
  lower_lucas _ 14 3 [2, 3, 2417]
    (prCons pc0 (prCons pc1 (prCons pc260 prNil))) (by decide +kernel)
private theorem pc464 : Nat.Prime 14533 :=
  lower_lucas _ 14 2 [2, 3, 7, 173]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc39 prNil)))) (by decide +kernel)
private theorem pc465 : Nat.Prime 14929 :=
  lower_lucas _ 14 7 [2, 3, 311]
    (prCons pc0 (prCons pc1 (prCons pc63 prNil))) (by decide +kernel)
private theorem pc466 : Nat.Prime 15013 :=
  lower_lucas _ 14 2 [2, 3, 139]
    (prCons pc0 (prCons pc1 (prCons pc33 prNil))) (by decide +kernel)
private theorem pc467 : Nat.Prime 15121 :=
  lower_lucas _ 14 11 [2, 3, 5, 7]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 prNil)))) (by decide +kernel)
private theorem pc468 : Nat.Prime 15683 :=
  lower_lucas _ 14 2 [2, 7841]
    (prCons pc0 (prCons pc400 prNil)) (by decide +kernel)
private theorem pc469 : Nat.Prime 15907 :=
  lower_lucas _ 14 2 [2, 3, 11, 241]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc52 prNil)))) (by decide +kernel)
private theorem pc470 : Nat.Prime 16193 :=
  lower_lucas _ 14 5 [2, 11, 23]
    (prCons pc0 (prCons pc4 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc471 : Nat.Prime 17207 :=
  lower_lucas _ 15 5 [2, 7, 1229]
    (prCons pc0 (prCons pc3 (prCons pc179 prNil))) (by decide +kernel)
private theorem pc472 : Nat.Prime 17257 :=
  lower_lucas _ 15 5 [2, 3, 719]
    (prCons pc0 (prCons pc1 (prCons pc121 prNil))) (by decide +kernel)
private theorem pc473 : Nat.Prime 17393 :=
  lower_lucas _ 15 3 [2, 1087]
    (prCons pc0 (prCons pc165 prNil)) (by decide +kernel)
private theorem pc474 : Nat.Prime 17417 :=
  lower_lucas _ 15 3 [2, 7, 311]
    (prCons pc0 (prCons pc3 (prCons pc63 prNil))) (by decide +kernel)
private theorem pc475 : Nat.Prime 17497 :=
  lower_lucas _ 15 5 [2, 3]
    (prCons pc0 (prCons pc1 prNil)) (by decide +kernel)
private theorem pc476 : Nat.Prime 17957 :=
  lower_lucas _ 15 2 [2, 67]
    (prCons pc0 (prCons pc18 prNil)) (by decide +kernel)
private theorem pc477 : Nat.Prime 18307 :=
  lower_lucas _ 15 11 [2, 3, 113]
    (prCons pc0 (prCons pc1 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc478 : Nat.Prime 18583 :=
  lower_lucas _ 15 3 [2, 3, 19, 163]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc37 prNil)))) (by decide +kernel)
private theorem pc479 : Nat.Prime 18617 :=
  lower_lucas _ 15 3 [2, 13, 179]
    (prCons pc0 (prCons pc5 (prCons pc40 prNil))) (by decide +kernel)
private theorem pc480 : Nat.Prime 18749 :=
  lower_lucas _ 15 2 [2, 43, 109]
    (prCons pc0 (prCons pc13 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc481 : Nat.Prime 18839 :=
  lower_lucas _ 15 7 [2, 9419]
    (prCons pc0 (prCons pc424 prNil)) (by decide +kernel)
private theorem pc482 : Nat.Prime 19051 :=
  lower_lucas _ 15 2 [2, 3, 5, 127]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc30 prNil)))) (by decide +kernel)
private theorem pc483 : Nat.Prime 19267 :=
  lower_lucas _ 15 3 [2, 3, 13, 19]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc484 : Nat.Prime 19469 :=
  lower_lucas _ 15 2 [2, 31, 157]
    (prCons pc0 (prCons pc10 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc485 : Nat.Prime 20071 :=
  lower_lucas _ 15 3 [2, 3, 5, 223]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc47 prNil)))) (by decide +kernel)
private theorem pc486 : Nat.Prime 20233 :=
  lower_lucas _ 15 5 [2, 3, 281]
    (prCons pc0 (prCons pc1 (prCons pc59 prNil))) (by decide +kernel)
private theorem pc487 : Nat.Prime 20479 :=
  lower_lucas _ 15 3 [2, 3, 3413]
    (prCons pc0 (prCons pc1 (prCons pc307 prNil))) (by decide +kernel)
private theorem pc488 : Nat.Prime 20717 :=
  lower_lucas _ 15 2 [2, 5179]
    (prCons pc0 (prCons pc354 prNil)) (by decide +kernel)
private theorem pc489 : Nat.Prime 20759 :=
  lower_lucas _ 15 7 [2, 97, 107]
    (prCons pc0 (prCons pc24 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc490 : Nat.Prime 20771 :=
  lower_lucas _ 15 2 [2, 5, 31, 67]
    (prCons pc0 (prCons pc2 (prCons pc10 (prCons pc18 prNil)))) (by decide +kernel)
private theorem pc491 : Nat.Prime 20929 :=
  lower_lucas _ 15 7 [2, 3, 109]
    (prCons pc0 (prCons pc1 (prCons pc28 prNil))) (by decide +kernel)
private theorem pc492 : Nat.Prime 20981 :=
  lower_lucas _ 15 2 [2, 5, 1049]
    (prCons pc0 (prCons pc2 (prCons pc162 prNil))) (by decide +kernel)
private theorem pc493 : Nat.Prime 21683 :=
  lower_lucas _ 15 2 [2, 37, 293]
    (prCons pc0 (prCons pc11 (prCons pc61 prNil))) (by decide +kernel)
private theorem pc494 : Nat.Prime 21727 :=
  lower_lucas _ 15 3 [2, 3, 17, 71]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc495 : Nat.Prime 22259 :=
  lower_lucas _ 15 2 [2, 31, 359]
    (prCons pc0 (prCons pc10 (prCons pc71 prNil))) (by decide +kernel)
private theorem pc496 : Nat.Prime 22279 :=
  lower_lucas _ 15 3 [2, 3, 47, 79]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc497 : Nat.Prime 22343 :=
  lower_lucas _ 15 5 [2, 11171]
    (prCons pc0 (prCons pc441 prNil)) (by decide +kernel)
private theorem pc498 : Nat.Prime 22433 :=
  lower_lucas _ 15 3 [2, 701]
    (prCons pc0 (prCons pc119 prNil)) (by decide +kernel)
private theorem pc499 : Nat.Prime 22739 :=
  lower_lucas _ 15 2 [2, 11369]
    (prCons pc0 (prCons pc443 prNil)) (by decide +kernel)
private theorem pc500 : Nat.Prime 23053 :=
  lower_lucas _ 15 2 [2, 3, 17, 113]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc29 prNil)))) (by decide +kernel)
private theorem pc501 : Nat.Prime 23473 :=
  lower_lucas _ 15 5 [2, 3, 163]
    (prCons pc0 (prCons pc1 (prCons pc37 prNil))) (by decide +kernel)
private theorem pc502 : Nat.Prime 23869 :=
  lower_lucas _ 15 2 [2, 3, 13, 17]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc503 : Nat.Prime 23887 :=
  lower_lucas _ 15 3 [2, 3, 1327]
    (prCons pc0 (prCons pc1 (prCons pc189 prNil))) (by decide +kernel)
private theorem pc504 : Nat.Prime 24317 :=
  lower_lucas _ 15 2 [2, 6079]
    (prCons pc0 (prCons pc366 prNil)) (by decide +kernel)
private theorem pc505 : Nat.Prime 24659 :=
  lower_lucas _ 15 2 [2, 12329]
    (prCons pc0 (prCons pc446 prNil)) (by decide +kernel)
private theorem pc506 : Nat.Prime 25801 :=
  lower_lucas _ 15 7 [2, 3, 5, 43]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc507 : Nat.Prime 26153 :=
  lower_lucas _ 15 3 [2, 7, 467]
    (prCons pc0 (prCons pc3 (prCons pc89 prNil))) (by decide +kernel)
private theorem pc508 : Nat.Prime 26261 :=
  lower_lucas _ 15 2 [2, 5, 13, 101]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc25 prNil)))) (by decide +kernel)
private theorem pc509 : Nat.Prime 27043 :=
  lower_lucas _ 15 2 [2, 3, 4507]
    (prCons pc0 (prCons pc1 (prCons pc337 prNil))) (by decide +kernel)
private theorem pc510 : Nat.Prime 28069 :=
  lower_lucas _ 15 7 [2, 3, 2339]
    (prCons pc0 (prCons pc1 (prCons pc254 prNil))) (by decide +kernel)
private theorem pc511 : Nat.Prime 28289 :=
  lower_lucas _ 15 6 [2, 13, 17]
    (prCons pc0 (prCons pc5 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc512 : Nat.Prime 28447 :=
  lower_lucas _ 15 3 [2, 3, 11, 431]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc82 prNil)))) (by decide +kernel)
private theorem pc513 : Nat.Prime 28751 :=
  lower_lucas _ 15 14 [2, 5, 23]
    (prCons pc0 (prCons pc2 (prCons pc8 prNil))) (by decide +kernel)
private theorem pc514 : Nat.Prime 28807 :=
  lower_lucas _ 15 11 [2, 3, 4801]
    (prCons pc0 (prCons pc1 (prCons pc344 prNil))) (by decide +kernel)
private theorem pc515 : Nat.Prime 29063 :=
  lower_lucas _ 15 10 [2, 11, 1321]
    (prCons pc0 (prCons pc4 (prCons pc188 prNil))) (by decide +kernel)
private theorem pc516 : Nat.Prime 29147 :=
  lower_lucas _ 15 2 [2, 13, 19, 59]
    (prCons pc0 (prCons pc5 (prCons pc7 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc517 : Nat.Prime 29581 :=
  lower_lucas _ 15 10 [2, 3, 5, 17, 29]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc9 prNil))))) (by decide +kernel)
private theorem pc518 : Nat.Prime 29669 :=
  lower_lucas _ 15 2 [2, 7417]
    (prCons pc0 (prCons pc389 prNil)) (by decide +kernel)
private theorem pc519 : Nat.Prime 29819 :=
  lower_lucas _ 15 6 [2, 17, 877]
    (prCons pc0 (prCons pc6 (prCons pc141 prNil))) (by decide +kernel)
private theorem pc520 : Nat.Prime 30091 :=
  lower_lucas _ 15 21 [2, 3, 5, 17, 59]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc16 prNil))))) (by decide +kernel)
private theorem pc521 : Nat.Prime 30389 :=
  lower_lucas _ 15 2 [2, 71, 107]
    (prCons pc0 (prCons pc19 (prCons pc27 prNil))) (by decide +kernel)
private theorem pc522 : Nat.Prime 30773 :=
  lower_lucas _ 15 3 [2, 7, 157]
    (prCons pc0 (prCons pc3 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc523 : Nat.Prime 30839 :=
  lower_lucas _ 15 7 [2, 17, 907]
    (prCons pc0 (prCons pc6 (prCons pc145 prNil))) (by decide +kernel)
private theorem pc524 : Nat.Prime 30941 :=
  lower_lucas _ 15 2 [2, 5, 7, 13, 17]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc6 prNil))))) (by decide +kernel)
private theorem pc525 : Nat.Prime 30983 :=
  lower_lucas _ 15 5 [2, 7, 2213]
    (prCons pc0 (prCons pc3 (prCons pc245 prNil))) (by decide +kernel)
private theorem pc526 : Nat.Prime 31327 :=
  lower_lucas _ 15 6 [2, 3, 23, 227]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc48 prNil)))) (by decide +kernel)
private theorem pc527 : Nat.Prime 31769 :=
  lower_lucas _ 15 6 [2, 11, 19]
    (prCons pc0 (prCons pc4 (prCons pc7 prNil))) (by decide +kernel)
private theorem pc528 : Nat.Prime 32099 :=
  lower_lucas _ 15 2 [2, 11, 1459]
    (prCons pc0 (prCons pc4 (prCons pc199 prNil))) (by decide +kernel)
private theorem pc529 : Nat.Prime 32717 :=
  lower_lucas _ 15 2 [2, 8179]
    (prCons pc0 (prCons pc405 prNil)) (by decide +kernel)
private theorem pc530 : Nat.Prime 32957 :=
  lower_lucas _ 16 12 [2, 7, 11, 107]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc27 prNil)))) (by decide +kernel)
private theorem pc531 : Nat.Prime 33053 :=
  lower_lucas _ 16 2 [2, 8263]
    (prCons pc0 (prCons pc408 prNil)) (by decide +kernel)
private theorem pc532 : Nat.Prime 33149 :=
  lower_lucas _ 16 2 [2, 8287]
    (prCons pc0 (prCons pc409 prNil)) (by decide +kernel)
private theorem pc533 : Nat.Prime 33503 :=
  lower_lucas _ 16 5 [2, 7, 2393]
    (prCons pc0 (prCons pc3 (prCons pc258 prNil))) (by decide +kernel)
private theorem pc534 : Nat.Prime 33679 :=
  lower_lucas _ 16 3 [2, 3, 1871]
    (prCons pc0 (prCons pc1 (prCons pc228 prNil))) (by decide +kernel)
private theorem pc535 : Nat.Prime 33827 :=
  lower_lucas _ 16 2 [2, 13, 1301]
    (prCons pc0 (prCons pc5 (prCons pc185 prNil))) (by decide +kernel)
private theorem pc536 : Nat.Prime 33829 :=
  lower_lucas _ 16 2 [2, 3, 2819]
    (prCons pc0 (prCons pc1 (prCons pc278 prNil))) (by decide +kernel)
private theorem pc537 : Nat.Prime 34429 :=
  lower_lucas _ 16 2 [2, 3, 19, 151]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc35 prNil)))) (by decide +kernel)
private theorem pc538 : Nat.Prime 34963 :=
  lower_lucas _ 16 2 [2, 3, 5827]
    (prCons pc0 (prCons pc1 (prCons pc364 prNil))) (by decide +kernel)
private theorem pc539 : Nat.Prime 35507 :=
  lower_lucas _ 16 2 [2, 41, 433]
    (prCons pc0 (prCons pc12 (prCons pc83 prNil))) (by decide +kernel)
private theorem pc540 : Nat.Prime 35591 :=
  lower_lucas _ 16 17 [2, 5, 3559]
    (prCons pc0 (prCons pc2 (prCons pc309 prNil))) (by decide +kernel)
private theorem pc541 : Nat.Prime 35593 :=
  lower_lucas _ 16 5 [2, 3, 1483]
    (prCons pc0 (prCons pc1 (prCons pc202 prNil))) (by decide +kernel)
private theorem pc542 : Nat.Prime 38167 :=
  lower_lucas _ 16 3 [2, 3, 6361]
    (prCons pc0 (prCons pc1 (prCons pc373 prNil))) (by decide +kernel)
private theorem pc543 : Nat.Prime 38351 :=
  lower_lucas _ 16 11 [2, 5, 13, 59]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc16 prNil)))) (by decide +kernel)
private theorem pc544 : Nat.Prime 38669 :=
  lower_lucas _ 16 2 [2, 7, 1381]
    (prCons pc0 (prCons pc3 (prCons pc191 prNil))) (by decide +kernel)
private theorem pc545 : Nat.Prime 38707 :=
  lower_lucas _ 16 2 [2, 3, 6451]
    (prCons pc0 (prCons pc1 (prCons pc376 prNil))) (by decide +kernel)
private theorem pc546 : Nat.Prime 39953 :=
  lower_lucas _ 16 3 [2, 11, 227]
    (prCons pc0 (prCons pc4 (prCons pc48 prNil))) (by decide +kernel)
private theorem pc547 : Nat.Prime 41519 :=
  lower_lucas _ 16 7 [2, 20759]
    (prCons pc0 (prCons pc489 prNil)) (by decide +kernel)
private theorem pc548 : Nat.Prime 41543 :=
  lower_lucas _ 16 5 [2, 20771]
    (prCons pc0 (prCons pc490 prNil)) (by decide +kernel)
private theorem pc549 : Nat.Prime 41687 :=
  lower_lucas _ 16 5 [2, 19, 1097]
    (prCons pc0 (prCons pc7 (prCons pc168 prNil))) (by decide +kernel)
private theorem pc550 : Nat.Prime 42433 :=
  lower_lucas _ 16 10 [2, 3, 13, 17]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc551 : Nat.Prime 42641 :=
  lower_lucas _ 16 3 [2, 5, 13, 41]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc12 prNil)))) (by decide +kernel)
private theorem pc552 : Nat.Prime 42929 :=
  lower_lucas _ 16 3 [2, 2683]
    (prCons pc0 (prCons pc269 prNil)) (by decide +kernel)
private theorem pc553 : Nat.Prime 43499 :=
  lower_lucas _ 16 2 [2, 7, 13, 239]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc51 prNil)))) (by decide +kernel)
private theorem pc554 : Nat.Prime 43891 :=
  lower_lucas _ 16 3 [2, 3, 5, 7, 11, 19]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc7 prNil)))))) (by decide +kernel)
private theorem pc555 : Nat.Prime 44729 :=
  lower_lucas _ 16 3 [2, 5591]
    (prCons pc0 (prCons pc360 prNil)) (by decide +kernel)
private theorem pc556 : Nat.Prime 45191 :=
  lower_lucas _ 16 11 [2, 5, 4519]
    (prCons pc0 (prCons pc2 (prCons pc338 prNil))) (by decide +kernel)
private theorem pc557 : Nat.Prime 45481 :=
  lower_lucas _ 16 13 [2, 3, 5, 379]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc74 prNil)))) (by decide +kernel)
private theorem pc558 : Nat.Prime 46649 :=
  lower_lucas _ 16 15 [2, 7, 17]
    (prCons pc0 (prCons pc3 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc559 : Nat.Prime 48673 :=
  lower_lucas _ 16 15 [2, 3, 13]
    (prCons pc0 (prCons pc1 (prCons pc5 prNil))) (by decide +kernel)
private theorem pc560 : Nat.Prime 48823 :=
  lower_lucas _ 16 5 [2, 3, 79, 103]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc26 prNil)))) (by decide +kernel)
private theorem pc561 : Nat.Prime 49057 :=
  lower_lucas _ 16 5 [2, 3, 7, 73]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc20 prNil)))) (by decide +kernel)
private theorem pc562 : Nat.Prime 49459 :=
  lower_lucas _ 16 3 [2, 3, 8243]
    (prCons pc0 (prCons pc1 (prCons pc407 prNil))) (by decide +kernel)
private theorem pc563 : Nat.Prime 49663 :=
  lower_lucas _ 16 3 [2, 3, 31, 89]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc564 : Nat.Prime 49747 :=
  lower_lucas _ 16 3 [2, 3, 8291]
    (prCons pc0 (prCons pc1 (prCons pc410 prNil))) (by decide +kernel)
private theorem pc565 : Nat.Prime 50069 :=
  lower_lucas _ 16 2 [2, 12517]
    (prCons pc0 (prCons pc448 prNil)) (by decide +kernel)
private theorem pc566 : Nat.Prime 50971 :=
  lower_lucas _ 16 2 [2, 3, 5, 1699]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc220 prNil)))) (by decide +kernel)
private theorem pc567 : Nat.Prime 52583 :=
  lower_lucas _ 16 5 [2, 61, 431]
    (prCons pc0 (prCons pc17 (prCons pc82 prNil))) (by decide +kernel)
private theorem pc568 : Nat.Prime 53047 :=
  lower_lucas _ 16 3 [2, 3, 7, 421]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc81 prNil)))) (by decide +kernel)
private theorem pc569 : Nat.Prime 53527 :=
  lower_lucas _ 16 3 [2, 3, 11, 811]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc132 prNil)))) (by decide +kernel)
private theorem pc570 : Nat.Prime 54583 :=
  lower_lucas _ 16 5 [2, 3, 11, 827]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc134 prNil)))) (by decide +kernel)
private theorem pc571 : Nat.Prime 55009 :=
  lower_lucas _ 16 7 [2, 3, 191]
    (prCons pc0 (prCons pc1 (prCons pc42 prNil))) (by decide +kernel)
private theorem pc572 : Nat.Prime 55663 :=
  lower_lucas _ 16 3 [2, 3, 9277]
    (prCons pc0 (prCons pc1 (prCons pc421 prNil))) (by decide +kernel)
private theorem pc573 : Nat.Prime 57367 :=
  lower_lucas _ 16 3 [2, 3, 3187]
    (prCons pc0 (prCons pc1 (prCons pc292 prNil))) (by decide +kernel)
private theorem pc574 : Nat.Prime 57527 :=
  lower_lucas _ 16 5 [2, 7, 587]
    (prCons pc0 (prCons pc3 (prCons pc102 prNil))) (by decide +kernel)
private theorem pc575 : Nat.Prime 57809 :=
  lower_lucas _ 16 3 [2, 3613]
    (prCons pc0 (prCons pc311 prNil)) (by decide +kernel)
private theorem pc576 : Nat.Prime 59083 :=
  lower_lucas _ 16 2 [2, 3, 43, 229]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc49 prNil)))) (by decide +kernel)
private theorem pc577 : Nat.Prime 59141 :=
  lower_lucas _ 16 3 [2, 5, 2957]
    (prCons pc0 (prCons pc2 (prCons pc285 prNil))) (by decide +kernel)
private theorem pc578 : Nat.Prime 59197 :=
  lower_lucas _ 16 2 [2, 3, 4933]
    (prCons pc0 (prCons pc1 (prCons pc347 prNil))) (by decide +kernel)
private theorem pc579 : Nat.Prime 60779 :=
  lower_lucas _ 16 2 [2, 30389]
    (prCons pc0 (prCons pc521 prNil)) (by decide +kernel)
private theorem pc580 : Nat.Prime 61231 :=
  lower_lucas _ 16 7 [2, 3, 5, 13, 157]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc36 prNil))))) (by decide +kernel)
private theorem pc581 : Nat.Prime 61547 :=
  lower_lucas _ 16 2 [2, 30773]
    (prCons pc0 (prCons pc522 prNil)) (by decide +kernel)
private theorem pc582 : Nat.Prime 61819 :=
  lower_lucas _ 16 3 [2, 3, 10303]
    (prCons pc0 (prCons pc1 (prCons pc432 prNil))) (by decide +kernel)
private theorem pc583 : Nat.Prime 61967 :=
  lower_lucas _ 16 5 [2, 30983]
    (prCons pc0 (prCons pc525 prNil)) (by decide +kernel)
private theorem pc584 : Nat.Prime 62869 :=
  lower_lucas _ 16 2 [2, 3, 13, 31]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc10 prNil)))) (by decide +kernel)
private theorem pc585 : Nat.Prime 62927 :=
  lower_lucas _ 16 5 [2, 73, 431]
    (prCons pc0 (prCons pc20 (prCons pc82 prNil))) (by decide +kernel)
private theorem pc586 : Nat.Prime 64171 :=
  lower_lucas _ 16 7 [2, 3, 5, 23, 31]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc10 prNil))))) (by decide +kernel)
private theorem pc587 : Nat.Prime 64217 :=
  lower_lucas _ 16 3 [2, 23, 349]
    (prCons pc0 (prCons pc8 (prCons pc69 prNil))) (by decide +kernel)
private theorem pc588 : Nat.Prime 64279 :=
  lower_lucas _ 16 29 [2, 3, 3571]
    (prCons pc0 (prCons pc1 (prCons pc310 prNil))) (by decide +kernel)
private theorem pc589 : Nat.Prime 65099 :=
  lower_lucas _ 16 2 [2, 11, 269]
    (prCons pc0 (prCons pc4 (prCons pc56 prNil))) (by decide +kernel)
private theorem pc590 : Nat.Prime 65167 :=
  lower_lucas _ 16 5 [2, 3, 10861]
    (prCons pc0 (prCons pc1 (prCons pc438 prNil))) (by decide +kernel)
private theorem pc591 : Nat.Prime 66107 :=
  lower_lucas _ 17 2 [2, 33053]
    (prCons pc0 (prCons pc531 prNil)) (by decide +kernel)
private theorem pc592 : Nat.Prime 70607 :=
  lower_lucas _ 17 5 [2, 43, 821]
    (prCons pc0 (prCons pc13 (prCons pc133 prNil))) (by decide +kernel)
private theorem pc593 : Nat.Prime 70729 :=
  lower_lucas _ 17 22 [2, 3, 7, 421]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc81 prNil)))) (by decide +kernel)
private theorem pc594 : Nat.Prime 71471 :=
  lower_lucas _ 17 7 [2, 5, 7, 1021]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc159 prNil)))) (by decide +kernel)
private theorem pc595 : Nat.Prime 72701 :=
  lower_lucas _ 17 2 [2, 5, 727]
    (prCons pc0 (prCons pc2 (prCons pc122 prNil))) (by decide +kernel)
private theorem pc596 : Nat.Prime 73571 :=
  lower_lucas _ 17 2 [2, 5, 7, 1051]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc163 prNil)))) (by decide +kernel)
private theorem pc597 : Nat.Prime 73771 :=
  lower_lucas _ 17 2 [2, 3, 5, 2459]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc263 prNil)))) (by decide +kernel)
private theorem pc598 : Nat.Prime 75611 :=
  lower_lucas _ 17 2 [2, 5, 7561]
    (prCons pc0 (prCons pc2 (prCons pc392 prNil))) (by decide +kernel)
private theorem pc599 : Nat.Prime 76673 :=
  lower_lucas _ 17 3 [2, 599]
    (prCons pc0 (prCons pc104 prNil)) (by decide +kernel)
private theorem pc600 : Nat.Prime 77339 :=
  lower_lucas _ 17 2 [2, 38669]
    (prCons pc0 (prCons pc544 prNil)) (by decide +kernel)
private theorem pc601 : Nat.Prime 77719 :=
  lower_lucas _ 17 6 [2, 3, 12953]
    (prCons pc0 (prCons pc1 (prCons pc451 prNil))) (by decide +kernel)
private theorem pc602 : Nat.Prime 79609 :=
  lower_lucas _ 17 14 [2, 3, 31, 107]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc27 prNil)))) (by decide +kernel)
private theorem pc603 : Nat.Prime 79631 :=
  lower_lucas _ 17 13 [2, 5, 7963]
    (prCons pc0 (prCons pc2 (prCons pc403 prNil))) (by decide +kernel)
private theorem pc604 : Nat.Prime 79939 :=
  lower_lucas _ 17 3 [2, 3, 4441]
    (prCons pc0 (prCons pc1 (prCons pc336 prNil))) (by decide +kernel)
private theorem pc605 : Nat.Prime 80651 :=
  lower_lucas _ 17 2 [2, 5, 1613]
    (prCons pc0 (prCons pc2 (prCons pc215 prNil))) (by decide +kernel)
private theorem pc606 : Nat.Prime 81019 :=
  lower_lucas _ 17 2 [2, 3, 7, 643]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc111 prNil)))) (by decide +kernel)
private theorem pc607 : Nat.Prime 85889 :=
  lower_lucas _ 17 3 [2, 11, 61]
    (prCons pc0 (prCons pc4 (prCons pc17 prNil))) (by decide +kernel)
private theorem pc608 : Nat.Prime 86629 :=
  lower_lucas _ 17 2 [2, 3, 7219]
    (prCons pc0 (prCons pc1 (prCons pc386 prNil))) (by decide +kernel)
private theorem pc609 : Nat.Prime 89459 :=
  lower_lucas _ 17 2 [2, 44729]
    (prCons pc0 (prCons pc555 prNil)) (by decide +kernel)
private theorem pc610 : Nat.Prime 91499 :=
  lower_lucas _ 17 2 [2, 11, 4159]
    (prCons pc0 (prCons pc4 (prCons pc326 prNil))) (by decide +kernel)
private theorem pc611 : Nat.Prime 91867 :=
  lower_lucas _ 17 2 [2, 3, 61, 251]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc53 prNil)))) (by decide +kernel)
private theorem pc612 : Nat.Prime 94781 :=
  lower_lucas _ 17 2 [2, 5, 7, 677]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc116 prNil)))) (by decide +kernel)
private theorem pc613 : Nat.Prime 95813 :=
  lower_lucas _ 17 2 [2, 17, 1409]
    (prCons pc0 (prCons pc6 (prCons pc193 prNil))) (by decide +kernel)
private theorem pc614 : Nat.Prime 99131 :=
  lower_lucas _ 17 6 [2, 5, 23, 431]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc82 prNil)))) (by decide +kernel)
private theorem pc615 : Nat.Prime 100519 :=
  lower_lucas _ 17 6 [2, 3, 11, 1523]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc205 prNil)))) (by decide +kernel)
private theorem pc616 : Nat.Prime 100549 :=
  lower_lucas _ 17 2 [2, 3, 7, 19]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc617 : Nat.Prime 101737 :=
  lower_lucas _ 17 7 [2, 3, 157]
    (prCons pc0 (prCons pc1 (prCons pc36 prNil))) (by decide +kernel)
private theorem pc618 : Nat.Prime 102911 :=
  lower_lucas _ 17 7 [2, 5, 41, 251]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc53 prNil)))) (by decide +kernel)
private theorem pc619 : Nat.Prime 103123 :=
  lower_lucas _ 17 3 [2, 3, 17, 337]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc67 prNil)))) (by decide +kernel)
private theorem pc620 : Nat.Prime 104033 :=
  lower_lucas _ 17 3 [2, 3251]
    (prCons pc0 (prCons pc296 prNil)) (by decide +kernel)
private theorem pc621 : Nat.Prime 104729 :=
  lower_lucas _ 17 12 [2, 13, 19, 53]
    (prCons pc0 (prCons pc5 (prCons pc7 (prCons pc15 prNil)))) (by decide +kernel)
private theorem pc622 : Nat.Prime 105167 :=
  lower_lucas _ 17 5 [2, 52583]
    (prCons pc0 (prCons pc567 prNil)) (by decide +kernel)
private theorem pc623 : Nat.Prime 110183 :=
  lower_lucas _ 17 5 [2, 89, 619]
    (prCons pc0 (prCons pc23 (prCons pc108 prNil))) (by decide +kernel)
private theorem pc624 : Nat.Prime 110977 :=
  lower_lucas _ 17 5 [2, 3, 17]
    (prCons pc0 (prCons pc1 (prCons pc6 prNil))) (by decide +kernel)
private theorem pc625 : Nat.Prime 112249 :=
  lower_lucas _ 17 26 [2, 3, 1559]
    (prCons pc0 (prCons pc1 (prCons pc209 prNil))) (by decide +kernel)
private theorem pc626 : Nat.Prime 115597 :=
  lower_lucas _ 17 2 [2, 3, 13, 19]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc7 prNil)))) (by decide +kernel)
private theorem pc627 : Nat.Prime 117881 :=
  lower_lucas _ 17 3 [2, 5, 7, 421]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc81 prNil)))) (by decide +kernel)
private theorem pc628 : Nat.Prime 118471 :=
  lower_lucas _ 17 3 [2, 3, 5, 11, 359]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc71 prNil))))) (by decide +kernel)
private theorem pc629 : Nat.Prime 119179 :=
  lower_lucas _ 17 3 [2, 3, 2207]
    (prCons pc0 (prCons pc1 (prCons pc244 prNil))) (by decide +kernel)
private theorem pc630 : Nat.Prime 119677 :=
  lower_lucas _ 17 2 [2, 3, 9973]
    (prCons pc0 (prCons pc1 (prCons pc428 prNil))) (by decide +kernel)
private theorem pc631 : Nat.Prime 121591 :=
  lower_lucas _ 17 3 [2, 3, 5, 7, 193]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc43 prNil))))) (by decide +kernel)
private theorem pc632 : Nat.Prime 122653 :=
  lower_lucas _ 17 5 [2, 3, 3407]
    (prCons pc0 (prCons pc1 (prCons pc306 prNil))) (by decide +kernel)
private theorem pc633 : Nat.Prime 124477 :=
  lower_lucas _ 17 2 [2, 3, 11, 23, 41]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc8 (prCons pc12 prNil))))) (by decide +kernel)
private theorem pc634 : Nat.Prime 125803 :=
  lower_lucas _ 17 3 [2, 3, 29, 241]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc52 prNil)))) (by decide +kernel)
private theorem pc635 : Nat.Prime 136379 :=
  lower_lucas _ 18 6 [2, 11, 6199]
    (prCons pc0 (prCons pc4 (prCons pc369 prNil))) (by decide +kernel)
private theorem pc636 : Nat.Prime 138251 :=
  lower_lucas _ 18 2 [2, 5, 7, 79]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc21 prNil)))) (by decide +kernel)
private theorem pc637 : Nat.Prime 138461 :=
  lower_lucas _ 18 2 [2, 5, 7, 23, 43]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc8 (prCons pc13 prNil))))) (by decide +kernel)
private theorem pc638 : Nat.Prime 140893 :=
  lower_lucas _ 18 2 [2, 3, 59, 199]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc45 prNil)))) (by decide +kernel)
private theorem pc639 : Nat.Prime 141157 :=
  lower_lucas _ 18 2 [2, 3, 1307]
    (prCons pc0 (prCons pc1 (prCons pc187 prNil))) (by decide +kernel)
private theorem pc640 : Nat.Prime 141397 :=
  lower_lucas _ 18 2 [2, 3, 11783]
    (prCons pc0 (prCons pc1 (prCons pc444 prNil))) (by decide +kernel)
private theorem pc641 : Nat.Prime 145121 :=
  lower_lucas _ 18 3 [2, 5, 907]
    (prCons pc0 (prCons pc2 (prCons pc145 prNil))) (by decide +kernel)
private theorem pc642 : Nat.Prime 145303 :=
  lower_lucas _ 18 5 [2, 3, 61, 397]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc77 prNil)))) (by decide +kernel)
private theorem pc643 : Nat.Prime 145903 :=
  lower_lucas _ 18 5 [2, 3, 24317]
    (prCons pc0 (prCons pc1 (prCons pc504 prNil))) (by decide +kernel)
private theorem pc644 : Nat.Prime 151241 :=
  lower_lucas _ 18 7 [2, 5, 19, 199]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc45 prNil)))) (by decide +kernel)
private theorem pc645 : Nat.Prime 153719 :=
  lower_lucas _ 18 11 [2, 151, 509]
    (prCons pc0 (prCons pc35 (prCons pc95 prNil))) (by decide +kernel)
private theorem pc646 : Nat.Prime 154877 :=
  lower_lucas _ 18 2 [2, 31, 1249]
    (prCons pc0 (prCons pc10 (prCons pc180 prNil))) (by decide +kernel)
private theorem pc647 : Nat.Prime 159337 :=
  lower_lucas _ 18 5 [2, 3, 2213]
    (prCons pc0 (prCons pc1 (prCons pc245 prNil))) (by decide +kernel)
private theorem pc648 : Nat.Prime 160877 :=
  lower_lucas _ 18 2 [2, 37, 1087]
    (prCons pc0 (prCons pc11 (prCons pc165 prNil))) (by decide +kernel)
private theorem pc649 : Nat.Prime 162343 :=
  lower_lucas _ 18 3 [2, 3, 29, 311]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc63 prNil)))) (by decide +kernel)
private theorem pc650 : Nat.Prime 172411 :=
  lower_lucas _ 18 3 [2, 3, 5, 7, 821]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc133 prNil))))) (by decide +kernel)
private theorem pc651 : Nat.Prime 172633 :=
  lower_lucas _ 18 5 [2, 3, 7193]
    (prCons pc0 (prCons pc1 (prCons pc385 prNil))) (by decide +kernel)
private theorem pc652 : Nat.Prime 174829 :=
  lower_lucas _ 18 2 [2, 3, 17, 857]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc138 prNil)))) (by decide +kernel)
private theorem pc653 : Nat.Prime 181913 :=
  lower_lucas _ 18 3 [2, 22739]
    (prCons pc0 (prCons pc499 prNil)) (by decide +kernel)
private theorem pc654 : Nat.Prime 182443 :=
  lower_lucas _ 18 5 [2, 3, 13, 2339]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc254 prNil)))) (by decide +kernel)
private theorem pc655 : Nat.Prime 182933 :=
  lower_lucas _ 18 2 [2, 19, 29, 83]
    (prCons pc0 (prCons pc7 (prCons pc9 (prCons pc22 prNil)))) (by decide +kernel)
private theorem pc656 : Nat.Prime 187963 :=
  lower_lucas _ 18 5 [2, 3, 31327]
    (prCons pc0 (prCons pc1 (prCons pc526 prNil))) (by decide +kernel)
private theorem pc657 : Nat.Prime 188261 :=
  lower_lucas _ 18 2 [2, 5, 9413]
    (prCons pc0 (prCons pc2 (prCons pc423 prNil))) (by decide +kernel)
private theorem pc658 : Nat.Prime 190249 :=
  lower_lucas _ 18 13 [2, 3, 7927]
    (prCons pc0 (prCons pc1 (prCons pc401 prNil))) (by decide +kernel)
private theorem pc659 : Nat.Prime 194911 :=
  lower_lucas _ 18 6 [2, 3, 5, 73, 89]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc20 (prCons pc23 prNil))))) (by decide +kernel)
private theorem pc660 : Nat.Prime 195443 :=
  lower_lucas _ 18 2 [2, 13, 7517]
    (prCons pc0 (prCons pc5 (prCons pc391 prNil))) (by decide +kernel)
private theorem pc661 : Nat.Prime 198017 :=
  lower_lucas _ 18 6 [2, 7, 13, 17]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc6 prNil)))) (by decide +kernel)
private theorem pc662 : Nat.Prime 201757 :=
  lower_lucas _ 18 5 [2, 3, 17, 23, 43]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc8 (prCons pc13 prNil))))) (by decide +kernel)
private theorem pc663 : Nat.Prime 204007 :=
  lower_lucas _ 18 3 [2, 3, 11, 281]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc59 prNil)))) (by decide +kernel)
private theorem pc664 : Nat.Prime 208379 :=
  lower_lucas _ 18 2 [2, 43, 2423]
    (prCons pc0 (prCons pc13 (prCons pc261 prNil))) (by decide +kernel)
private theorem pc665 : Nat.Prime 215381 :=
  lower_lucas _ 18 3 [2, 5, 11, 89]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc666 : Nat.Prime 217397 :=
  lower_lucas _ 18 2 [2, 17, 23, 139]
    (prCons pc0 (prCons pc6 (prCons pc8 (prCons pc33 prNil)))) (by decide +kernel)
private theorem pc667 : Nat.Prime 226313 :=
  lower_lucas _ 18 3 [2, 28289]
    (prCons pc0 (prCons pc511 prNil)) (by decide +kernel)
private theorem pc668 : Nat.Prime 234187 :=
  lower_lucas _ 18 2 [2, 3, 23, 1697]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc219 prNil)))) (by decide +kernel)
private theorem pc669 : Nat.Prime 236107 :=
  lower_lucas _ 18 3 [2, 3, 13, 1009]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc157 prNil)))) (by decide +kernel)
private theorem pc670 : Nat.Prime 238181 :=
  lower_lucas _ 18 2 [2, 5, 11909]
    (prCons pc0 (prCons pc2 (prCons pc445 prNil))) (by decide +kernel)
private theorem pc671 : Nat.Prime 241489 :=
  lower_lucas _ 18 7 [2, 3, 13, 43]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc13 prNil)))) (by decide +kernel)
private theorem pc672 : Nat.Prime 242603 :=
  lower_lucas _ 18 2 [2, 101, 1201]
    (prCons pc0 (prCons pc25 (prCons pc178 prNil))) (by decide +kernel)
private theorem pc673 : Nat.Prime 246569 :=
  lower_lucas _ 18 3 [2, 7, 17, 37]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc11 prNil)))) (by decide +kernel)
private theorem pc674 : Nat.Prime 267139 :=
  lower_lucas _ 19 2 [2, 3, 17, 97]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc24 prNil)))) (by decide +kernel)
private theorem pc675 : Nat.Prime 268997 :=
  lower_lucas _ 19 2 [2, 7, 13, 739]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc124 prNil)))) (by decide +kernel)
private theorem pc676 : Nat.Prime 272179 :=
  lower_lucas _ 19 2 [2, 3, 15121]
    (prCons pc0 (prCons pc1 (prCons pc467 prNil))) (by decide +kernel)
private theorem pc677 : Nat.Prime 282917 :=
  lower_lucas _ 19 2 [2, 70729]
    (prCons pc0 (prCons pc593 prNil)) (by decide +kernel)
private theorem pc678 : Nat.Prime 284723 :=
  lower_lucas _ 19 2 [2, 29, 4909]
    (prCons pc0 (prCons pc9 (prCons pc346 prNil))) (by decide +kernel)
private theorem pc679 : Nat.Prime 284749 :=
  lower_lucas _ 19 7 [2, 3, 61, 389]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc76 prNil)))) (by decide +kernel)
private theorem pc680 : Nat.Prime 289643 :=
  lower_lucas _ 19 2 [2, 97, 1493]
    (prCons pc0 (prCons pc24 (prCons pc204 prNil))) (by decide +kernel)
private theorem pc681 : Nat.Prime 292493 :=
  lower_lucas _ 19 3 [2, 83, 881]
    (prCons pc0 (prCons pc22 (prCons pc142 prNil))) (by decide +kernel)
private theorem pc682 : Nat.Prime 294383 :=
  lower_lucas _ 19 5 [2, 11, 13381]
    (prCons pc0 (prCons pc4 (prCons pc456 prNil))) (by decide +kernel)
private theorem pc683 : Nat.Prime 299857 :=
  lower_lucas _ 19 5 [2, 3, 6247]
    (prCons pc0 (prCons pc1 (prCons pc370 prNil))) (by decide +kernel)
private theorem pc684 : Nat.Prime 315937 :=
  lower_lucas _ 19 10 [2, 3, 1097]
    (prCons pc0 (prCons pc1 (prCons pc168 prNil))) (by decide +kernel)
private theorem pc685 : Nat.Prime 327499 :=
  lower_lucas _ 19 2 [2, 3, 54583]
    (prCons pc0 (prCons pc1 (prCons pc570 prNil))) (by decide +kernel)
private theorem pc686 : Nat.Prime 328121 :=
  lower_lucas _ 19 3 [2, 5, 13, 631]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc109 prNil)))) (by decide +kernel)
private theorem pc687 : Nat.Prime 337301 :=
  lower_lucas _ 19 2 [2, 5, 3373]
    (prCons pc0 (prCons pc2 (prCons pc303 prNil))) (by decide +kernel)
private theorem pc688 : Nat.Prime 337891 :=
  lower_lucas _ 19 2 [2, 3, 5, 7, 1609]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc214 prNil))))) (by decide +kernel)
private theorem pc689 : Nat.Prime 343433 :=
  lower_lucas _ 19 3 [2, 42929]
    (prCons pc0 (prCons pc552 prNil)) (by decide +kernel)
private theorem pc690 : Nat.Prime 345739 :=
  lower_lucas _ 19 7 [2, 3, 29, 1987]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc233 prNil)))) (by decide +kernel)
private theorem pc691 : Nat.Prime 348757 :=
  lower_lucas _ 19 2 [2, 3, 29063]
    (prCons pc0 (prCons pc1 (prCons pc515 prNil))) (by decide +kernel)
private theorem pc692 : Nat.Prime 368447 :=
  lower_lucas _ 19 5 [2, 13, 37, 383]
    (prCons pc0 (prCons pc5 (prCons pc11 (prCons pc75 prNil)))) (by decide +kernel)
private theorem pc693 : Nat.Prime 376477 :=
  lower_lucas _ 19 5 [2, 3, 137, 229]
    (prCons pc0 (prCons pc1 (prCons pc32 (prCons pc49 prNil)))) (by decide +kernel)
private theorem pc694 : Nat.Prime 381943 :=
  lower_lucas _ 19 6 [2, 3, 11, 643]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc111 prNil)))) (by decide +kernel)
private theorem pc695 : Nat.Prime 383587 :=
  lower_lucas _ 19 3 [2, 3, 7, 9133]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc420 prNil)))) (by decide +kernel)
private theorem pc696 : Nat.Prime 423233 :=
  lower_lucas _ 19 3 [2, 17, 389]
    (prCons pc0 (prCons pc6 (prCons pc76 prNil))) (by decide +kernel)
private theorem pc697 : Nat.Prime 434593 :=
  lower_lucas _ 19 5 [2, 3, 503]
    (prCons pc0 (prCons pc1 (prCons pc94 prNil))) (by decide +kernel)
private theorem pc698 : Nat.Prime 442333 :=
  lower_lucas _ 19 6 [2, 3, 11, 1117]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc170 prNil)))) (by decide +kernel)
private theorem pc699 : Nat.Prime 446951 :=
  lower_lucas _ 19 13 [2, 5, 7, 1277]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc182 prNil)))) (by decide +kernel)
private theorem pc700 : Nat.Prime 447323 :=
  lower_lucas _ 19 2 [2, 191, 1171]
    (prCons pc0 (prCons pc42 (prCons pc174 prNil))) (by decide +kernel)
private theorem pc701 : Nat.Prime 448997 :=
  lower_lucas _ 19 2 [2, 112249]
    (prCons pc0 (prCons pc625 prNil)) (by decide +kernel)
private theorem pc702 : Nat.Prime 453667 :=
  lower_lucas _ 19 2 [2, 3, 75611]
    (prCons pc0 (prCons pc1 (prCons pc598 prNil))) (by decide +kernel)
private theorem pc703 : Nat.Prime 474787 :=
  lower_lucas _ 19 2 [2, 3, 13, 2029]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc235 prNil)))) (by decide +kernel)
private theorem pc704 : Nat.Prime 488311 :=
  lower_lucas _ 19 3 [2, 3, 5, 41, 397]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 (prCons pc77 prNil))))) (by decide +kernel)
private theorem pc705 : Nat.Prime 490571 :=
  lower_lucas _ 19 2 [2, 5, 49057]
    (prCons pc0 (prCons pc2 (prCons pc561 prNil))) (by decide +kernel)
private theorem pc706 : Nat.Prime 493139 :=
  lower_lucas _ 19 2 [2, 246569]
    (prCons pc0 (prCons pc673 prNil)) (by decide +kernel)
private theorem pc707 : Nat.Prime 513473 :=
  lower_lucas _ 19 3 [2, 71, 113]
    (prCons pc0 (prCons pc19 (prCons pc29 prNil))) (by decide +kernel)
private theorem pc708 : Nat.Prime 529117 :=
  lower_lucas _ 20 2 [2, 3, 7, 6299]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc372 prNil)))) (by decide +kernel)
private theorem pc709 : Nat.Prime 558683 :=
  lower_lucas _ 20 2 [2, 31, 9011]
    (prCons pc0 (prCons pc10 (prCons pc418 prNil))) (by decide +kernel)
private theorem pc710 : Nat.Prime 571777 :=
  lower_lucas _ 20 5 [2, 3, 1489]
    (prCons pc0 (prCons pc1 (prCons pc203 prNil))) (by decide +kernel)
private theorem pc711 : Nat.Prime 579287 :=
  lower_lucas _ 20 5 [2, 289643]
    (prCons pc0 (prCons pc680 prNil)) (by decide +kernel)
private theorem pc712 : Nat.Prime 585019 :=
  lower_lucas _ 20 3 [2, 3, 7, 4643]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc342 prNil)))) (by decide +kernel)
private theorem pc713 : Nat.Prime 589109 :=
  lower_lucas _ 20 2 [2, 13, 11329]
    (prCons pc0 (prCons pc5 (prCons pc442 prNil))) (by decide +kernel)
private theorem pc714 : Nat.Prime 600101 :=
  lower_lucas _ 20 2 [2, 5, 17, 353]
    (prCons pc0 (prCons pc2 (prCons pc6 (prCons pc70 prNil)))) (by decide +kernel)
private theorem pc715 : Nat.Prime 602909 :=
  lower_lucas _ 20 2 [2, 19, 7933]
    (prCons pc0 (prCons pc7 (prCons pc402 prNil))) (by decide +kernel)
private theorem pc716 : Nat.Prime 608887 :=
  lower_lucas _ 20 3 [2, 3, 33827]
    (prCons pc0 (prCons pc1 (prCons pc535 prNil))) (by decide +kernel)
private theorem pc717 : Nat.Prime 625007 :=
  lower_lucas _ 20 5 [2, 47, 61, 109]
    (prCons pc0 (prCons pc14 (prCons pc17 (prCons pc28 prNil)))) (by decide +kernel)
private theorem pc718 : Nat.Prime 626617 :=
  lower_lucas _ 20 5 [2, 3, 967]
    (prCons pc0 (prCons pc1 (prCons pc151 prNil))) (by decide +kernel)
private theorem pc719 : Nat.Prime 647659 :=
  lower_lucas _ 20 2 [2, 3, 11, 3271]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc298 prNil)))) (by decide +kernel)
private theorem pc720 : Nat.Prime 653819 :=
  lower_lucas _ 20 2 [2, 11, 113, 263]
    (prCons pc0 (prCons pc4 (prCons pc29 (prCons pc55 prNil)))) (by decide +kernel)
private theorem pc721 : Nat.Prime 659371 :=
  lower_lucas _ 20 3 [2, 3, 5, 31, 709]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc120 prNil))))) (by decide +kernel)
private theorem pc722 : Nat.Prime 674603 :=
  lower_lucas _ 20 2 [2, 337301]
    (prCons pc0 (prCons pc687 prNil)) (by decide +kernel)
private theorem pc723 : Nat.Prime 741547 :=
  lower_lucas _ 20 2 [2, 3, 13, 3169]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc290 prNil)))) (by decide +kernel)
private theorem pc724 : Nat.Prime 756331 :=
  lower_lucas _ 20 3 [2, 3, 5, 17, 1483]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc6 (prCons pc202 prNil))))) (by decide +kernel)
private theorem pc725 : Nat.Prime 781883 :=
  lower_lucas _ 20 5 [2, 31, 12611]
    (prCons pc0 (prCons pc10 (prCons pc449 prNil))) (by decide +kernel)
private theorem pc726 : Nat.Prime 812717 :=
  lower_lucas _ 20 2 [2, 199, 1021]
    (prCons pc0 (prCons pc45 (prCons pc159 prNil))) (by decide +kernel)
private theorem pc727 : Nat.Prime 835661 :=
  lower_lucas _ 20 2 [2, 5, 7, 47, 127]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc14 (prCons pc30 prNil))))) (by decide +kernel)
private theorem pc728 : Nat.Prime 848383 :=
  lower_lucas _ 20 7 [2, 3, 141397]
    (prCons pc0 (prCons pc1 (prCons pc640 prNil))) (by decide +kernel)
private theorem pc729 : Nat.Prime 883411 :=
  lower_lucas _ 20 3 [2, 3, 5, 11, 2677]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc268 prNil))))) (by decide +kernel)
private theorem pc730 : Nat.Prime 893903 :=
  lower_lucas _ 20 5 [2, 446951]
    (prCons pc0 (prCons pc699 prNil)) (by decide +kernel)
private theorem pc731 : Nat.Prime 931267 :=
  lower_lucas _ 20 3 [2, 3, 7, 19, 389]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc76 prNil))))) (by decide +kernel)
private theorem pc732 : Nat.Prime 931873 :=
  lower_lucas _ 20 5 [2, 3, 17, 571]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc101 prNil)))) (by decide +kernel)
private theorem pc733 : Nat.Prime 962837 :=
  lower_lucas _ 20 2 [2, 7, 137, 251]
    (prCons pc0 (prCons pc3 (prCons pc32 (prCons pc53 prNil)))) (by decide +kernel)
private theorem pc734 : Nat.Prime 1007771 :=
  lower_lucas _ 20 2 [2, 5, 179, 563]
    (prCons pc0 (prCons pc2 (prCons pc40 (prCons pc99 prNil)))) (by decide +kernel)
private theorem pc735 : Nat.Prime 1026947 :=
  lower_lucas _ 20 2 [2, 513473]
    (prCons pc0 (prCons pc707 prNil)) (by decide +kernel)
private theorem pc736 : Nat.Prime 1037317 :=
  lower_lucas _ 20 2 [2, 3, 7, 53, 233]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc15 (prCons pc50 prNil))))) (by decide +kernel)
private theorem pc737 : Nat.Prime 1091033 :=
  lower_lucas _ 21 3 [2, 136379]
    (prCons pc0 (prCons pc635 prNil)) (by decide +kernel)
private theorem pc738 : Nat.Prime 1101421 :=
  lower_lucas _ 21 2 [2, 3, 5, 29, 211]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc46 prNil))))) (by decide +kernel)
private theorem pc739 : Nat.Prime 1115407 :=
  lower_lucas _ 21 3 [2, 3, 61967]
    (prCons pc0 (prCons pc1 (prCons pc583 prNil))) (by decide +kernel)
private theorem pc740 : Nat.Prime 1139393 :=
  lower_lucas _ 21 3 [2, 19, 937]
    (prCons pc0 (prCons pc7 (prCons pc149 prNil))) (by decide +kernel)
private theorem pc741 : Nat.Prime 1184357 :=
  lower_lucas _ 21 2 [2, 17, 17417]
    (prCons pc0 (prCons pc6 (prCons pc474 prNil))) (by decide +kernel)
private theorem pc742 : Nat.Prime 1186847 :=
  lower_lucas _ 21 5 [2, 23, 25801]
    (prCons pc0 (prCons pc8 (prCons pc506 prNil))) (by decide +kernel)
private theorem pc743 : Nat.Prime 1244713 :=
  lower_lucas _ 21 5 [2, 3, 7, 31, 239]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 (prCons pc51 prNil))))) (by decide +kernel)
private theorem pc744 : Nat.Prime 1246841 :=
  lower_lucas _ 21 3 [2, 5, 7, 61, 73]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc17 (prCons pc20 prNil))))) (by decide +kernel)
private theorem pc745 : Nat.Prime 1272361 :=
  lower_lucas _ 21 7 [2, 3, 5, 23, 461]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc88 prNil))))) (by decide +kernel)
private theorem pc746 : Nat.Prime 1282201 :=
  lower_lucas _ 21 11 [2, 3, 5, 2137]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc240 prNil)))) (by decide +kernel)
private theorem pc747 : Nat.Prime 1305251 :=
  lower_lucas _ 21 6 [2, 5, 23, 227]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc48 prNil)))) (by decide +kernel)
private theorem pc748 : Nat.Prime 1325123 :=
  lower_lucas _ 21 2 [2, 23, 28807]
    (prCons pc0 (prCons pc8 (prCons pc514 prNil))) (by decide +kernel)
private theorem pc749 : Nat.Prime 1343057 :=
  lower_lucas _ 21 3 [2, 11, 13, 587]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc102 prNil)))) (by decide +kernel)
private theorem pc750 : Nat.Prime 1349207 :=
  lower_lucas _ 21 5 [2, 674603]
    (prCons pc0 (prCons pc722 prNil)) (by decide +kernel)
private theorem pc751 : Nat.Prime 1364431 :=
  lower_lucas _ 21 17 [2, 3, 5, 45481]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc557 prNil)))) (by decide +kernel)
private theorem pc752 : Nat.Prime 1371301 :=
  lower_lucas _ 21 2 [2, 3, 5, 7, 653]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc112 prNil))))) (by decide +kernel)
private theorem pc753 : Nat.Prime 1377659 :=
  lower_lucas _ 21 2 [2, 37, 18617]
    (prCons pc0 (prCons pc11 (prCons pc479 prNil))) (by decide +kernel)
private theorem pc754 : Nat.Prime 1458343 :=
  lower_lucas _ 21 3 [2, 3, 81019]
    (prCons pc0 (prCons pc1 (prCons pc606 prNil))) (by decide +kernel)
private theorem pc755 : Nat.Prime 1459589 :=
  lower_lucas _ 21 2 [2, 13, 28069]
    (prCons pc0 (prCons pc5 (prCons pc510 prNil))) (by decide +kernel)
private theorem pc756 : Nat.Prime 1461511 :=
  lower_lucas _ 21 3 [2, 3, 5, 5413]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc358 prNil)))) (by decide +kernel)
private theorem pc757 : Nat.Prime 1526351 :=
  lower_lucas _ 21 14 [2, 5, 7, 89]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc23 prNil)))) (by decide +kernel)
private theorem pc758 : Nat.Prime 1531111 :=
  lower_lucas _ 21 3 [2, 3, 5, 7, 23, 317]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc8 (prCons pc65 prNil)))))) (by decide +kernel)
private theorem pc759 : Nat.Prime 1531861 :=
  lower_lucas _ 21 2 [2, 3, 5, 11, 211]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc46 prNil))))) (by decide +kernel)
private theorem pc760 : Nat.Prime 1534789 :=
  lower_lucas _ 21 2 [2, 3, 1579]
    (prCons pc0 (prCons pc1 (prCons pc211 prNil))) (by decide +kernel)
private theorem pc761 : Nat.Prime 1545587 :=
  lower_lucas _ 21 2 [2, 7, 53, 2083]
    (prCons pc0 (prCons pc3 (prCons pc15 (prCons pc237 prNil)))) (by decide +kernel)
private theorem pc762 : Nat.Prime 1584137 :=
  lower_lucas _ 21 3 [2, 198017]
    (prCons pc0 (prCons pc661 prNil)) (by decide +kernel)
private theorem pc763 : Nat.Prime 1592159 :=
  lower_lucas _ 21 7 [2, 29, 97, 283]
    (prCons pc0 (prCons pc9 (prCons pc24 (prCons pc60 prNil)))) (by decide +kernel)
private theorem pc764 : Nat.Prime 1665197 :=
  lower_lucas _ 21 2 [2, 13, 31, 1033]
    (prCons pc0 (prCons pc5 (prCons pc10 (prCons pc160 prNil)))) (by decide +kernel)
private theorem pc765 : Nat.Prime 1673053 :=
  lower_lucas _ 21 2 [2, 3, 107, 1303]
    (prCons pc0 (prCons pc1 (prCons pc27 (prCons pc186 prNil)))) (by decide +kernel)
private theorem pc766 : Nat.Prime 1706981 :=
  lower_lucas _ 21 3 [2, 5, 11, 7759]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc398 prNil)))) (by decide +kernel)
private theorem pc767 : Nat.Prime 1708339 :=
  lower_lucas _ 21 2 [2, 3, 284723]
    (prCons pc0 (prCons pc1 (prCons pc678 prNil))) (by decide +kernel)
private theorem pc768 : Nat.Prime 1814669 :=
  lower_lucas _ 21 2 [2, 453667]
    (prCons pc0 (prCons pc702 prNil)) (by decide +kernel)
private theorem pc769 : Nat.Prime 1910669 :=
  lower_lucas _ 21 2 [2, 631, 757]
    (prCons pc0 (prCons pc109 (prCons pc127 prNil))) (by decide +kernel)
private theorem pc770 : Nat.Prime 1912457 :=
  lower_lucas _ 21 5 [2, 7, 13, 37, 71]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc11 (prCons pc19 prNil))))) (by decide +kernel)
private theorem pc771 : Nat.Prime 1914673 :=
  lower_lucas _ 21 5 [2, 3, 113, 353]
    (prCons pc0 (prCons pc1 (prCons pc29 (prCons pc70 prNil)))) (by decide +kernel)
private theorem pc772 : Nat.Prime 1926973 :=
  lower_lucas _ 21 7 [2, 3, 53527]
    (prCons pc0 (prCons pc1 (prCons pc569 prNil))) (by decide +kernel)
private theorem pc773 : Nat.Prime 1945457 :=
  lower_lucas _ 21 3 [2, 121591]
    (prCons pc0 (prCons pc631 prNil)) (by decide +kernel)
private theorem pc774 : Nat.Prime 1973431 :=
  lower_lucas _ 21 3 [2, 3, 5, 7309]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc388 prNil)))) (by decide +kernel)
private theorem pc775 : Nat.Prime 2008823 :=
  lower_lucas _ 21 5 [2, 17, 59083]
    (prCons pc0 (prCons pc6 (prCons pc576 prNil))) (by decide +kernel)
private theorem pc776 : Nat.Prime 2151977 :=
  lower_lucas _ 22 3 [2, 268997]
    (prCons pc0 (prCons pc675 prNil)) (by decide +kernel)
private theorem pc777 : Nat.Prime 2204809 :=
  lower_lucas _ 22 7 [2, 3, 91867]
    (prCons pc0 (prCons pc1 (prCons pc611 prNil))) (by decide +kernel)
private theorem pc778 : Nat.Prime 2253179 :=
  lower_lucas _ 22 2 [2, 149, 7561]
    (prCons pc0 (prCons pc34 (prCons pc392 prNil))) (by decide +kernel)
private theorem pc779 : Nat.Prime 2264299 :=
  lower_lucas _ 22 3 [2, 3, 17, 79, 281]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc21 (prCons pc59 prNil))))) (by decide +kernel)
private theorem pc780 : Nat.Prime 2288641 :=
  lower_lucas _ 22 14 [2, 3, 5, 149]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc34 prNil)))) (by decide +kernel)
private theorem pc781 : Nat.Prime 2298293 :=
  lower_lucas _ 22 2 [2, 37, 53, 293]
    (prCons pc0 (prCons pc11 (prCons pc15 (prCons pc61 prNil)))) (by decide +kernel)
private theorem pc782 : Nat.Prime 2315227 :=
  lower_lucas _ 22 3 [2, 3, 19, 23, 883]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 (prCons pc143 prNil))))) (by decide +kernel)
private theorem pc783 : Nat.Prime 2337463 :=
  lower_lucas _ 22 5 [2, 3, 31, 59, 71]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc16 (prCons pc19 prNil))))) (by decide +kernel)
private theorem pc784 : Nat.Prime 2599427 :=
  lower_lucas _ 22 2 [2, 241, 5393]
    (prCons pc0 (prCons pc52 (prCons pc357 prNil))) (by decide +kernel)
private theorem pc785 : Nat.Prime 2766943 :=
  lower_lucas _ 22 3 [2, 3, 153719]
    (prCons pc0 (prCons pc1 (prCons pc645 prNil))) (by decide +kernel)
private theorem pc786 : Nat.Prime 2769493 :=
  lower_lucas _ 22 5 [2, 3, 11, 20981]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc492 prNil)))) (by decide +kernel)
private theorem pc787 : Nat.Prime 2834759 :=
  lower_lucas _ 22 7 [2, 47, 53, 569]
    (prCons pc0 (prCons pc14 (prCons pc15 (prCons pc100 prNil)))) (by decide +kernel)
private theorem pc788 : Nat.Prime 2848723 :=
  lower_lucas _ 22 11 [2, 3, 474787]
    (prCons pc0 (prCons pc1 (prCons pc703 prNil))) (by decide +kernel)
private theorem pc789 : Nat.Prime 2966189 :=
  lower_lucas _ 22 2 [2, 741547]
    (prCons pc0 (prCons pc723 prNil)) (by decide +kernel)
private theorem pc790 : Nat.Prime 3097541 :=
  lower_lucas _ 22 2 [2, 5, 154877]
    (prCons pc0 (prCons pc2 (prCons pc646 prNil))) (by decide +kernel)
private theorem pc791 : Nat.Prime 3106459 :=
  lower_lucas _ 22 10 [2, 3, 57527]
    (prCons pc0 (prCons pc1 (prCons pc574 prNil))) (by decide +kernel)
private theorem pc792 : Nat.Prime 3159371 :=
  lower_lucas _ 22 2 [2, 5, 315937]
    (prCons pc0 (prCons pc2 (prCons pc684 prNil))) (by decide +kernel)
private theorem pc793 : Nat.Prime 3319633 :=
  lower_lucas _ 22 5 [2, 3, 23053]
    (prCons pc0 (prCons pc1 (prCons pc500 prNil))) (by decide +kernel)
private theorem pc794 : Nat.Prime 3388493 :=
  lower_lucas _ 22 2 [2, 263, 3221]
    (prCons pc0 (prCons pc55 (prCons pc295 prNil))) (by decide +kernel)
private theorem pc795 : Nat.Prime 3405929 :=
  lower_lucas _ 22 3 [2, 271, 1571]
    (prCons pc0 (prCons pc57 (prCons pc210 prNil))) (by decide +kernel)
private theorem pc796 : Nat.Prime 3567593 :=
  lower_lucas _ 22 3 [2, 7, 19, 479]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc90 prNil)))) (by decide +kernel)
private theorem pc797 : Nat.Prime 3767221 :=
  lower_lucas _ 22 6 [2, 3, 5, 20929]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc491 prNil)))) (by decide +kernel)
private theorem pc798 : Nat.Prime 3809539 :=
  lower_lucas _ 22 2 [2, 3, 19, 47, 79]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc14 (prCons pc21 prNil))))) (by decide +kernel)
private theorem pc799 : Nat.Prime 3836113 :=
  lower_lucas _ 22 5 [2, 3, 7, 233]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc50 prNil)))) (by decide +kernel)
private theorem pc800 : Nat.Prime 4055071 :=
  lower_lucas _ 22 12 [2, 3, 5, 29, 59, 79]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc16 (prCons pc21 prNil)))))) (by decide +kernel)
private theorem pc801 : Nat.Prime 4109071 :=
  lower_lucas _ 22 6 [2, 3, 5, 7, 17, 1151]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc6 (prCons pc172 prNil)))))) (by decide +kernel)
private theorem pc802 : Nat.Prime 4158569 :=
  lower_lucas _ 22 3 [2, 19, 109, 251]
    (prCons pc0 (prCons pc7 (prCons pc28 (prCons pc53 prNil)))) (by decide +kernel)
private theorem pc803 : Nat.Prime 4171841 :=
  lower_lucas _ 22 3 [2, 5, 13037]
    (prCons pc0 (prCons pc2 (prCons pc454 prNil))) (by decide +kernel)
private theorem pc804 : Nat.Prime 4233433 :=
  lower_lucas _ 23 5 [2, 3, 7, 113, 223]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc29 (prCons pc47 prNil))))) (by decide +kernel)
private theorem pc805 : Nat.Prime 4285019 :=
  lower_lucas _ 23 2 [2, 593, 3613]
    (prCons pc0 (prCons pc103 (prCons pc311 prNil))) (by decide +kernel)
private theorem pc806 : Nat.Prime 4338337 :=
  lower_lucas _ 23 5 [2, 3, 45191]
    (prCons pc0 (prCons pc1 (prCons pc556 prNil))) (by decide +kernel)
private theorem pc807 : Nat.Prime 4433333 :=
  lower_lucas _ 23 2 [2, 313, 3541]
    (prCons pc0 (prCons pc64 (prCons pc308 prNil))) (by decide +kernel)
private theorem pc808 : Nat.Prime 4537987 :=
  lower_lucas _ 23 11 [2, 3, 756331]
    (prCons pc0 (prCons pc1 (prCons pc724 prNil))) (by decide +kernel)
private theorem pc809 : Nat.Prime 4634297 :=
  lower_lucas _ 23 3 [2, 579287]
    (prCons pc0 (prCons pc711 prNil)) (by decide +kernel)
private theorem pc810 : Nat.Prime 4836521 :=
  lower_lucas _ 23 6 [2, 5, 13, 71, 131]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc19 (prCons pc31 prNil))))) (by decide +kernel)
private theorem pc811 : Nat.Prime 4927141 :=
  lower_lucas _ 23 6 [2, 3, 5, 31, 883]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc143 prNil))))) (by decide +kernel)
private theorem pc812 : Nat.Prime 5129177 :=
  lower_lucas _ 23 5 [2, 13, 149, 331]
    (prCons pc0 (prCons pc5 (prCons pc34 (prCons pc66 prNil)))) (by decide +kernel)
private theorem pc813 : Nat.Prime 5138891 :=
  lower_lucas _ 23 2 [2, 5, 23, 22343]
    (prCons pc0 (prCons pc2 (prCons pc8 (prCons pc497 prNil)))) (by decide +kernel)
private theorem pc814 : Nat.Prime 5300467 :=
  lower_lucas _ 23 7 [2, 3, 883411]
    (prCons pc0 (prCons pc1 (prCons pc729 prNil))) (by decide +kernel)
private theorem pc815 : Nat.Prime 5428543 :=
  lower_lucas _ 23 3 [2, 3, 7, 17, 7603]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 (prCons pc393 prNil))))) (by decide +kernel)
private theorem pc816 : Nat.Prime 5686861 :=
  lower_lucas _ 23 2 [2, 3, 5, 94781]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc612 prNil)))) (by decide +kernel)
private theorem pc817 : Nat.Prime 5692699 :=
  lower_lucas _ 23 2 [2, 3, 11, 28751]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc513 prNil)))) (by decide +kernel)
private theorem pc818 : Nat.Prime 5875301 :=
  lower_lucas _ 23 2 [2, 5, 41, 1433]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc196 prNil)))) (by decide +kernel)
private theorem pc819 : Nat.Prime 6318743 :=
  lower_lucas _ 23 5 [2, 3159371]
    (prCons pc0 (prCons pc792 prNil)) (by decide +kernel)
private theorem pc820 : Nat.Prime 6454633 :=
  lower_lucas _ 23 10 [2, 3, 131, 2053]
    (prCons pc0 (prCons pc1 (prCons pc31 (prCons pc236 prNil)))) (by decide +kernel)
private theorem pc821 : Nat.Prime 6478499 :=
  lower_lucas _ 23 2 [2, 13, 67, 3719]
    (prCons pc0 (prCons pc5 (prCons pc18 (prCons pc313 prNil)))) (by decide +kernel)
private theorem pc822 : Nat.Prime 6492809 :=
  lower_lucas _ 23 3 [2, 7, 23, 71]
    (prCons pc0 (prCons pc3 (prCons pc8 (prCons pc19 prNil)))) (by decide +kernel)
private theorem pc823 : Nat.Prime 6586519 :=
  lower_lucas _ 23 6 [2, 3, 37, 29669]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc518 prNil)))) (by decide +kernel)
private theorem pc824 : Nat.Prime 6652579 :=
  lower_lucas _ 23 3 [2, 3, 41, 27043]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc509 prNil)))) (by decide +kernel)
private theorem pc825 : Nat.Prime 6884147 :=
  lower_lucas _ 23 2 [2, 37, 41, 2269]
    (prCons pc0 (prCons pc11 (prCons pc12 (prCons pc247 prNil)))) (by decide +kernel)
private theorem pc826 : Nat.Prime 6931403 :=
  lower_lucas _ 23 2 [2, 193, 17957]
    (prCons pc0 (prCons pc43 (prCons pc476 prNil))) (by decide +kernel)
private theorem pc827 : Nat.Prime 7083211 :=
  lower_lucas _ 23 7 [2, 3, 5, 236107]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc669 prNil)))) (by decide +kernel)
private theorem pc828 : Nat.Prime 7274411 :=
  lower_lucas _ 23 2 [2, 5, 11, 13, 5087]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc5 (prCons pc352 prNil))))) (by decide +kernel)
private theorem pc829 : Nat.Prime 7421539 :=
  lower_lucas _ 23 2 [2, 3, 227, 5449]
    (prCons pc0 (prCons pc1 (prCons pc48 (prCons pc359 prNil)))) (by decide +kernel)
private theorem pc830 : Nat.Prime 7555993 :=
  lower_lucas _ 23 10 [2, 3, 37, 67, 127]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc18 (prCons pc30 prNil))))) (by decide +kernel)
private theorem pc831 : Nat.Prime 7604819 :=
  lower_lucas _ 23 2 [2, 13, 292493]
    (prCons pc0 (prCons pc5 (prCons pc681 prNil))) (by decide +kernel)
private theorem pc832 : Nat.Prime 7771909 :=
  lower_lucas _ 23 2 [2, 3, 647659]
    (prCons pc0 (prCons pc1 (prCons pc719 prNil))) (by decide +kernel)
private theorem pc833 : Nat.Prime 7866127 :=
  lower_lucas _ 23 3 [2, 3, 31, 37, 127]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc11 (prCons pc30 prNil))))) (by decide +kernel)
private theorem pc834 : Nat.Prime 8257577 :=
  lower_lucas _ 23 3 [2, 29, 35593]
    (prCons pc0 (prCons pc9 (prCons pc541 prNil))) (by decide +kernel)
private theorem pc835 : Nat.Prime 8267351 :=
  lower_lucas _ 23 7 [2, 5, 7, 13, 23, 79]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc8 (prCons pc21 prNil)))))) (by decide +kernel)
private theorem pc836 : Nat.Prime 8341943 :=
  lower_lucas _ 23 5 [2, 7, 41, 14533]
    (prCons pc0 (prCons pc3 (prCons pc12 (prCons pc464 prNil)))) (by decide +kernel)
private theorem pc837 : Nat.Prime 8534041 :=
  lower_lucas _ 24 7 [2, 3, 5, 19, 197]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc44 prNil))))) (by decide +kernel)
private theorem pc838 : Nat.Prime 8633413 :=
  lower_lucas _ 24 6 [2, 3, 79939]
    (prCons pc0 (prCons pc1 (prCons pc604 prNil))) (by decide +kernel)
private theorem pc839 : Nat.Prime 9024779 :=
  lower_lucas _ 24 2 [2, 7, 89, 7243]
    (prCons pc0 (prCons pc3 (prCons pc23 (prCons pc387 prNil)))) (by decide +kernel)
private theorem pc840 : Nat.Prime 9349853 :=
  lower_lucas _ 24 2 [2, 2337463]
    (prCons pc0 (prCons pc783 prNil)) (by decide +kernel)
private theorem pc841 : Nat.Prime 9381863 :=
  lower_lucas _ 24 5 [2, 7, 313, 2141]
    (prCons pc0 (prCons pc3 (prCons pc64 (prCons pc241 prNil)))) (by decide +kernel)
private theorem pc842 : Nat.Prime 9724427 :=
  lower_lucas _ 24 2 [2, 79, 61547]
    (prCons pc0 (prCons pc21 (prCons pc581 prNil))) (by decide +kernel)
private theorem pc843 : Nat.Prime 10075669 :=
  lower_lucas _ 24 2 [2, 3, 41, 20479]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc487 prNil)))) (by decide +kernel)
private theorem pc844 : Nat.Prime 10086767 :=
  lower_lucas _ 24 5 [2, 163, 30941]
    (prCons pc0 (prCons pc37 (prCons pc524 prNil))) (by decide +kernel)
private theorem pc845 : Nat.Prime 10241887 :=
  lower_lucas _ 24 3 [2, 3, 1706981]
    (prCons pc0 (prCons pc1 (prCons pc766 prNil))) (by decide +kernel)
private theorem pc846 : Nat.Prime 10251977 :=
  lower_lucas _ 24 3 [2, 7, 26153]
    (prCons pc0 (prCons pc3 (prCons pc507 prNil))) (by decide +kernel)
private theorem pc847 : Nat.Prime 10441147 :=
  lower_lucas _ 24 14 [2, 3, 19, 67, 1367]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc18 (prCons pc190 prNil))))) (by decide +kernel)
private theorem pc848 : Nat.Prime 10772603 :=
  lower_lucas _ 24 2 [2, 23, 234187]
    (prCons pc0 (prCons pc8 (prCons pc668 prNil))) (by decide +kernel)
private theorem pc849 : Nat.Prime 11293169 :=
  lower_lucas _ 24 6 [2, 17, 41519]
    (prCons pc0 (prCons pc6 (prCons pc547 prNil))) (by decide +kernel)
private theorem pc850 : Nat.Prime 11726581 :=
  lower_lucas _ 24 2 [2, 3, 5, 195443]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc660 prNil)))) (by decide +kernel)
private theorem pc851 : Nat.Prime 11750603 :=
  lower_lucas _ 24 2 [2, 5875301]
    (prCons pc0 (prCons pc818 prNil)) (by decide +kernel)
private theorem pc852 : Nat.Prime 11868679 :=
  lower_lucas _ 24 3 [2, 3, 659371]
    (prCons pc0 (prCons pc1 (prCons pc721 prNil))) (by decide +kernel)
private theorem pc853 : Nat.Prime 12260867 :=
  lower_lucas _ 24 2 [2, 67, 91499]
    (prCons pc0 (prCons pc18 (prCons pc610 prNil))) (by decide +kernel)
private theorem pc854 : Nat.Prime 12266719 :=
  lower_lucas _ 24 3 [2, 3, 47, 43499]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc553 prNil)))) (by decide +kernel)
private theorem pc855 : Nat.Prime 12278083 :=
  lower_lucas _ 24 2 [2, 3, 853, 2399]
    (prCons pc0 (prCons pc1 (prCons pc137 (prCons pc259 prNil)))) (by decide +kernel)
private theorem pc856 : Nat.Prime 12578897 :=
  lower_lucas _ 24 3 [2, 11, 71471]
    (prCons pc0 (prCons pc4 (prCons pc594 prNil))) (by decide +kernel)
private theorem pc857 : Nat.Prime 12723611 :=
  lower_lucas _ 24 2 [2, 5, 1272361]
    (prCons pc0 (prCons pc2 (prCons pc745 prNil))) (by decide +kernel)
private theorem pc858 : Nat.Prime 12911863 :=
  lower_lucas _ 24 5 [2, 3, 2151977]
    (prCons pc0 (prCons pc1 (prCons pc776 prNil))) (by decide +kernel)
private theorem pc859 : Nat.Prime 13574129 :=
  lower_lucas _ 24 3 [2, 848383]
    (prCons pc0 (prCons pc728 prNil)) (by decide +kernel)
private theorem pc860 : Nat.Prime 13841987 :=
  lower_lucas _ 24 2 [2, 461, 15013]
    (prCons pc0 (prCons pc88 (prCons pc466 prNil))) (by decide +kernel)
private theorem pc861 : Nat.Prime 14179019 :=
  lower_lucas _ 24 2 [2, 7, 433, 2339]
    (prCons pc0 (prCons pc3 (prCons pc83 (prCons pc254 prNil)))) (by decide +kernel)
private theorem pc862 : Nat.Prime 14340331 :=
  lower_lucas _ 24 11 [2, 3, 5, 159337]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc647 prNil)))) (by decide +kernel)
private theorem pc863 : Nat.Prime 14776163 :=
  lower_lucas _ 24 2 [2, 17, 434593]
    (prCons pc0 (prCons pc6 (prCons pc697 prNil))) (by decide +kernel)
private theorem pc864 : Nat.Prime 14980027 :=
  lower_lucas _ 24 3 [2, 3, 17, 53, 163]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc15 (prCons pc37 prNil))))) (by decide +kernel)
private theorem pc865 : Nat.Prime 15274463 :=
  lower_lucas _ 24 5 [2, 7, 1091033]
    (prCons pc0 (prCons pc3 (prCons pc737 prNil))) (by decide +kernel)
private theorem pc866 : Nat.Prime 15312673 :=
  lower_lucas _ 24 10 [2, 3, 37, 479]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc90 prNil)))) (by decide +kernel)
private theorem pc867 : Nat.Prime 15421253 :=
  lower_lucas _ 24 2 [2, 7, 11, 50069]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc565 prNil)))) (by decide +kernel)
private theorem pc868 : Nat.Prime 16066619 :=
  lower_lucas _ 24 2 [2, 31, 479, 541]
    (prCons pc0 (prCons pc10 (prCons pc90 (prCons pc97 prNil)))) (by decide +kernel)
private theorem pc869 : Nat.Prime 16534703 :=
  lower_lucas _ 24 5 [2, 8267351]
    (prCons pc0 (prCons pc835 prNil)) (by decide +kernel)
private theorem pc870 : Nat.Prime 16578647 :=
  lower_lucas _ 24 5 [2, 7, 59, 20071]
    (prCons pc0 (prCons pc3 (prCons pc16 (prCons pc485 prNil)))) (by decide +kernel)
private theorem pc871 : Nat.Prime 17323937 :=
  lower_lucas _ 25 3 [2, 7, 77339]
    (prCons pc0 (prCons pc3 (prCons pc600 prNil))) (by decide +kernel)
private theorem pc872 : Nat.Prime 17848829 :=
  lower_lucas _ 25 2 [2, 19, 23, 10211]
    (prCons pc0 (prCons pc7 (prCons pc8 (prCons pc431 prNil)))) (by decide +kernel)
private theorem pc873 : Nat.Prime 18268781 :=
  lower_lucas _ 25 3 [2, 5, 41, 22279]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc496 prNil)))) (by decide +kernel)
private theorem pc874 : Nat.Prime 19337341 :=
  lower_lucas _ 25 2 [2, 3, 5, 11, 83, 353]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc22 (prCons pc70 prNil)))))) (by decide +kernel)
private theorem pc875 : Nat.Prime 19408241 :=
  lower_lucas _ 25 3 [2, 5, 242603]
    (prCons pc0 (prCons pc2 (prCons pc672 prNil))) (by decide +kernel)
private theorem pc876 : Nat.Prime 19687267 :=
  lower_lucas _ 25 2 [2, 3, 47, 7757]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc397 prNil)))) (by decide +kernel)
private theorem pc877 : Nat.Prime 20436181 :=
  lower_lucas _ 25 7 [2, 3, 5, 43, 89]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc13 (prCons pc23 prNil))))) (by decide +kernel)
private theorem pc878 : Nat.Prime 20983681 :=
  lower_lucas _ 25 14 [2, 3, 5, 3643]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc312 prNil)))) (by decide +kernel)
private theorem pc879 : Nat.Prime 22586339 :=
  lower_lucas _ 25 2 [2, 11293169]
    (prCons pc0 (prCons pc849 prNil)) (by decide +kernel)
private theorem pc880 : Nat.Prime 23773231 :=
  lower_lucas _ 25 3 [2, 3, 5, 13, 521]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc96 prNil))))) (by decide +kernel)
private theorem pc881 : Nat.Prime 23837701 :=
  lower_lucas _ 25 6 [2, 3, 5, 181, 439]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc41 (prCons pc84 prNil))))) (by decide +kernel)
private theorem pc882 : Nat.Prime 24694181 :=
  lower_lucas _ 25 3 [2, 5, 7, 23, 7669]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc8 (prCons pc394 prNil))))) (by decide +kernel)
private theorem pc883 : Nat.Prime 25122221 :=
  lower_lucas _ 25 2 [2, 5, 73, 17207]
    (prCons pc0 (prCons pc2 (prCons pc20 (prCons pc471 prNil)))) (by decide +kernel)
private theorem pc884 : Nat.Prime 26346077 :=
  lower_lucas _ 25 2 [2, 6586519]
    (prCons pc0 (prCons pc823 prNil)) (by decide +kernel)
private theorem pc885 : Nat.Prime 27820567 :=
  lower_lucas _ 25 5 [2, 3, 1545587]
    (prCons pc0 (prCons pc1 (prCons pc761 prNil))) (by decide +kernel)
private theorem pc886 : Nat.Prime 29437129 :=
  lower_lucas _ 25 13 [2, 3, 7, 19469]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc484 prNil)))) (by decide +kernel)
private theorem pc887 : Nat.Prime 29631223 :=
  lower_lucas _ 25 3 [2, 3, 19, 23, 3767]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 (prCons pc315 prNil))))) (by decide +kernel)
private theorem pc888 : Nat.Prime 30690617 :=
  lower_lucas _ 25 3 [2, 11, 348757]
    (prCons pc0 (prCons pc4 (prCons pc691 prNil))) (by decide +kernel)
private theorem pc889 : Nat.Prime 30833347 :=
  lower_lucas _ 25 2 [2, 3, 5138891]
    (prCons pc0 (prCons pc1 (prCons pc813 prNil))) (by decide +kernel)
private theorem pc890 : Nat.Prime 31064591 :=
  lower_lucas _ 25 19 [2, 5, 3106459]
    (prCons pc0 (prCons pc2 (prCons pc791 prNil))) (by decide +kernel)
private theorem pc891 : Nat.Prime 31668487 :=
  lower_lucas _ 25 5 [2, 3, 59, 89459]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc609 prNil)))) (by decide +kernel)
private theorem pc892 : Nat.Prime 33344323 :=
  lower_lucas _ 25 3 [2, 3, 11, 59, 8563]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc16 (prCons pc413 prNil))))) (by decide +kernel)
private theorem pc893 : Nat.Prime 34961119 :=
  lower_lucas _ 26 3 [2, 3, 31, 187963]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc656 prNil)))) (by decide +kernel)
private theorem pc894 : Nat.Prime 35447021 :=
  lower_lucas _ 26 2 [2, 5, 7, 67, 3779]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc18 (prCons pc316 prNil))))) (by decide +kernel)
private theorem pc895 : Nat.Prime 36303587 :=
  lower_lucas _ 26 2 [2, 11, 37, 103, 433]
    (prCons pc0 (prCons pc4 (prCons pc11 (prCons pc26 (prCons pc83 prNil))))) (by decide +kernel)
private theorem pc896 : Nat.Prime 36391601 :=
  lower_lucas _ 26 3 [2, 5, 7, 41, 317]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc12 (prCons pc65 prNil))))) (by decide +kernel)
private theorem pc897 : Nat.Prime 39651541 :=
  lower_lucas _ 26 2 [2, 3, 5, 23, 59, 487]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc16 (prCons pc91 prNil)))))) (by decide +kernel)
private theorem pc898 : Nat.Prime 40634003 :=
  lower_lucas _ 26 2 [2, 383, 53047]
    (prCons pc0 (prCons pc75 (prCons pc568 prNil))) (by decide +kernel)
private theorem pc899 : Nat.Prime 40693591 :=
  lower_lucas _ 26 3 [2, 3, 5, 7, 7177]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc384 prNil))))) (by decide +kernel)
private theorem pc900 : Nat.Prime 41437901 :=
  lower_lucas _ 26 2 [2, 5, 7, 59197]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc578 prNil)))) (by decide +kernel)
private theorem pc901 : Nat.Prime 42433333 :=
  lower_lucas _ 26 5 [2, 3, 101, 157, 223]
    (prCons pc0 (prCons pc1 (prCons pc25 (prCons pc36 (prCons pc47 prNil))))) (by decide +kernel)
private theorem pc902 : Nat.Prime 43687489 :=
  lower_lucas _ 26 14 [2, 3, 13, 23, 761]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc8 (prCons pc128 prNil))))) (by decide +kernel)
private theorem pc903 : Nat.Prime 46123351 :=
  lower_lucas _ 26 6 [2, 3, 5, 7, 13, 31, 109]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc10 (prCons pc28 prNil))))))) (by decide +kernel)
private theorem pc904 : Nat.Prime 47474717 :=
  lower_lucas _ 26 2 [2, 11868679]
    (prCons pc0 (prCons pc852 prNil)) (by decide +kernel)
private theorem pc905 : Nat.Prime 49975969 :=
  lower_lucas _ 26 11 [2, 3, 7, 31, 2399]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc10 (prCons pc259 prNil))))) (by decide +kernel)
private theorem pc906 : Nat.Prime 51496589 :=
  lower_lucas _ 26 2 [2, 11, 13, 197, 457]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc44 (prCons pc87 prNil))))) (by decide +kernel)
private theorem pc907 : Nat.Prime 51507493 :=
  lower_lucas _ 26 2 [2, 3, 31, 138461]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc637 prNil)))) (by decide +kernel)
private theorem pc908 : Nat.Prime 52473227 :=
  lower_lucas _ 26 2 [2, 13, 193, 10457]
    (prCons pc0 (prCons pc5 (prCons pc43 (prCons pc434 prNil)))) (by decide +kernel)
private theorem pc909 : Nat.Prime 54285431 :=
  lower_lucas _ 26 7 [2, 5, 5428543]
    (prCons pc0 (prCons pc2 (prCons pc815 prNil))) (by decide +kernel)
private theorem pc910 : Nat.Prime 55449197 :=
  lower_lucas _ 26 2 [2, 11, 197, 6397]
    (prCons pc0 (prCons pc4 (prCons pc44 (prCons pc374 prNil)))) (by decide +kernel)
private theorem pc911 : Nat.Prime 57695329 :=
  lower_lucas _ 26 7 [2, 3, 22259]
    (prCons pc0 (prCons pc1 (prCons pc495 prNil))) (by decide +kernel)
private theorem pc912 : Nat.Prime 59920109 :=
  lower_lucas _ 26 2 [2, 14980027]
    (prCons pc0 (prCons pc864 prNil)) (by decide +kernel)
private theorem pc913 : Nat.Prime 60678619 :=
  lower_lucas _ 26 3 [2, 3, 7, 11, 13, 10103]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc430 prNil)))))) (by decide +kernel)
private theorem pc914 : Nat.Prime 66603079 :=
  lower_lucas _ 26 3 [2, 3, 23, 160877]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc648 prNil)))) (by decide +kernel)
private theorem pc915 : Nat.Prime 72693787 :=
  lower_lucas _ 27 3 [2, 3, 11, 1101421]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc738 prNil)))) (by decide +kernel)
private theorem pc916 : Nat.Prime 76363319 :=
  lower_lucas _ 27 7 [2, 19, 881, 2281]
    (prCons pc0 (prCons pc7 (prCons pc142 (prCons pc249 prNil)))) (by decide +kernel)
private theorem pc917 : Nat.Prime 77283379 :=
  lower_lucas _ 27 2 [2, 3, 229, 18749]
    (prCons pc0 (prCons pc1 (prCons pc49 (prCons pc480 prNil)))) (by decide +kernel)
private theorem pc918 : Nat.Prime 79054861 :=
  lower_lucas _ 27 6 [2, 3, 5, 139, 9479]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc33 (prCons pc426 prNil))))) (by decide +kernel)
private theorem pc919 : Nat.Prime 82878863 :=
  lower_lucas _ 27 5 [2, 11, 3767221]
    (prCons pc0 (prCons pc4 (prCons pc797 prNil))) (by decide +kernel)
private theorem pc920 : Nat.Prime 83065841 :=
  lower_lucas _ 27 3 [2, 5, 11, 13, 53, 137]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc5 (prCons pc15 (prCons pc32 prNil)))))) (by decide +kernel)
private theorem pc921 : Nat.Prime 85435391 :=
  lower_lucas _ 27 13 [2, 5, 41, 208379]
    (prCons pc0 (prCons pc2 (prCons pc12 (prCons pc664 prNil)))) (by decide +kernel)
private theorem pc922 : Nat.Prime 91430453 :=
  lower_lucas _ 27 2 [2, 101, 226313]
    (prCons pc0 (prCons pc25 (prCons pc667 prNil))) (by decide +kernel)
private theorem pc923 : Nat.Prime 93573677 :=
  lower_lucas _ 27 2 [2, 7, 43, 77719]
    (prCons pc0 (prCons pc3 (prCons pc13 (prCons pc601 prNil)))) (by decide +kernel)
private theorem pc924 : Nat.Prime 101788889 :=
  lower_lucas _ 27 3 [2, 12723611]
    (prCons pc0 (prCons pc857 prNil)) (by decide +kernel)
private theorem pc925 : Nat.Prime 105830833 :=
  lower_lucas _ 27 5 [2, 3, 2204809]
    (prCons pc0 (prCons pc1 (prCons pc777 prNil))) (by decide +kernel)
private theorem pc926 : Nat.Prime 108348703 :=
  lower_lucas _ 27 5 [2, 3, 7, 11, 33503]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc533 prNil))))) (by decide +kernel)
private theorem pc927 : Nat.Prime 114877423 :=
  lower_lucas _ 27 3 [2, 3, 11, 677, 857]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc116 (prCons pc138 prNil))))) (by decide +kernel)
private theorem pc928 : Nat.Prime 114923929 :=
  lower_lucas _ 27 22 [2, 3, 7, 53, 12907]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc15 (prCons pc450 prNil))))) (by decide +kernel)
private theorem pc929 : Nat.Prime 116143891 :=
  lower_lucas _ 27 2 [2, 3, 5, 157, 24659]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc36 (prCons pc505 prNil))))) (by decide +kernel)
private theorem pc930 : Nat.Prime 119261071 :=
  lower_lucas _ 27 3 [2, 3, 5, 1325123]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc748 prNil)))) (by decide +kernel)
private theorem pc931 : Nat.Prime 124454327 :=
  lower_lucas _ 27 5 [2, 347, 389, 461]
    (prCons pc0 (prCons pc68 (prCons pc76 (prCons pc88 prNil)))) (by decide +kernel)
private theorem pc932 : Nat.Prime 125902087 :=
  lower_lucas _ 27 5 [2, 3, 20983681]
    (prCons pc0 (prCons pc1 (prCons pc878 prNil))) (by decide +kernel)
private theorem pc933 : Nat.Prime 128532953 :=
  lower_lucas _ 27 3 [2, 16066619]
    (prCons pc0 (prCons pc868 prNil)) (by decide +kernel)
private theorem pc934 : Nat.Prime 129223249 :=
  lower_lucas _ 27 17 [2, 3, 7, 11, 34963]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc538 prNil))))) (by decide +kernel)
private theorem pc935 : Nat.Prime 131644897 :=
  lower_lucas _ 27 5 [2, 3, 1371301]
    (prCons pc0 (prCons pc1 (prCons pc752 prNil))) (by decide +kernel)
private theorem pc936 : Nat.Prime 133319629 :=
  lower_lucas _ 27 2 [2, 3, 13, 269, 353]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc56 (prCons pc70 prNil))))) (by decide +kernel)
private theorem pc937 : Nat.Prime 150323323 :=
  lower_lucas _ 28 2 [2, 3, 601, 41687]
    (prCons pc0 (prCons pc1 (prCons pc105 (prCons pc549 prNil)))) (by decide +kernel)
private theorem pc938 : Nat.Prime 154253279 :=
  lower_lucas _ 28 11 [2, 1553, 49663]
    (prCons pc0 (prCons pc208 (prCons pc563 prNil))) (by decide +kernel)
private theorem pc939 : Nat.Prime 156548479 :=
  lower_lucas _ 28 3 [2, 3, 17, 1534789]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc760 prNil)))) (by decide +kernel)
private theorem pc940 : Nat.Prime 161763197 :=
  lower_lucas _ 28 2 [2, 7, 89, 139, 467]
    (prCons pc0 (prCons pc3 (prCons pc23 (prCons pc33 (prCons pc89 prNil))))) (by decide +kernel)
private theorem pc941 : Nat.Prime 176447309 :=
  lower_lucas _ 28 3 [2, 701, 62927]
    (prCons pc0 (prCons pc119 (prCons pc585 prNil))) (by decide +kernel)
private theorem pc942 : Nat.Prime 184337983 :=
  lower_lucas _ 28 3 [2, 3, 653, 15683]
    (prCons pc0 (prCons pc1 (prCons pc112 (prCons pc468 prNil)))) (by decide +kernel)
private theorem pc943 : Nat.Prime 185672519 :=
  lower_lucas _ 28 7 [2, 41, 2264299]
    (prCons pc0 (prCons pc12 (prCons pc779 prNil))) (by decide +kernel)
private theorem pc944 : Nat.Prime 205064801 :=
  lower_lucas _ 28 3 [2, 5, 29, 8839]
    (prCons pc0 (prCons pc2 (prCons pc9 (prCons pc417 prNil)))) (by decide +kernel)
private theorem pc945 : Nat.Prime 206703239 :=
  lower_lucas _ 28 13 [2, 7, 17, 37, 23473]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc11 (prCons pc501 prNil))))) (by decide +kernel)
private theorem pc946 : Nat.Prime 206929451 :=
  lower_lucas _ 28 2 [2, 5, 7, 13, 73, 89]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc20 (prCons pc23 prNil)))))) (by decide +kernel)
private theorem pc947 : Nat.Prime 231333871 :=
  lower_lucas _ 28 3 [2, 3, 5, 29, 53, 173]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc15 (prCons pc39 prNil)))))) (by decide +kernel)
private theorem pc948 : Nat.Prime 238603649 :=
  lower_lucas _ 28 3 [2, 29, 64279]
    (prCons pc0 (prCons pc9 (prCons pc588 prNil))) (by decide +kernel)
private theorem pc949 : Nat.Prime 243343333 :=
  lower_lucas _ 28 6 [2, 3, 2253179]
    (prCons pc0 (prCons pc1 (prCons pc778 prNil))) (by decide +kernel)
private theorem pc950 : Nat.Prime 250748483 :=
  lower_lucas _ 28 2 [2, 37, 3388493]
    (prCons pc0 (prCons pc11 (prCons pc794 prNil))) (by decide +kernel)
private theorem pc951 : Nat.Prime 251113231 :=
  lower_lucas _ 28 3 [2, 3, 5, 139, 6691]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc33 (prCons pc379 prNil))))) (by decide +kernel)
private theorem pc952 : Nat.Prime 255195217 :=
  lower_lucas _ 28 5 [2, 3, 37, 211, 227]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc46 (prCons pc48 prNil))))) (by decide +kernel)
private theorem pc953 : Nat.Prime 259520633 :=
  lower_lucas _ 28 3 [2, 7, 4634297]
    (prCons pc0 (prCons pc3 (prCons pc809 prNil))) (by decide +kernel)
private theorem pc954 : Nat.Prime 265746031 :=
  lower_lucas _ 28 6 [2, 3, 5, 11, 59, 13649]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc16 (prCons pc457 prNil)))))) (by decide +kernel)
private theorem pc955 : Nat.Prime 299237317 :=
  lower_lucas _ 29 2 [2, 3, 7, 72701]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc595 prNil)))) (by decide +kernel)
private theorem pc956 : Nat.Prime 308506559 :=
  lower_lucas _ 29 7 [2, 154253279]
    (prCons pc0 (prCons pc938 prNil)) (by decide +kernel)
private theorem pc957 : Nat.Prime 315562339 :=
  lower_lucas _ 29 7 [2, 3, 7, 13, 64217]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc587 prNil))))) (by decide +kernel)
private theorem pc958 : Nat.Prime 330694061 :=
  lower_lucas _ 29 2 [2, 5, 16534703]
    (prCons pc0 (prCons pc2 (prCons pc869 prNil))) (by decide +kernel)
private theorem pc959 : Nat.Prime 335835211 :=
  lower_lucas _ 29 10 [2, 3, 5, 47, 238181]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc14 (prCons pc670 prNil))))) (by decide +kernel)
private theorem pc960 : Nat.Prime 341309959 :=
  lower_lucas _ 29 3 [2, 3, 11, 19, 47, 5791]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc7 (prCons pc14 (prCons pc362 prNil)))))) (by decide +kernel)
private theorem pc961 : Nat.Prime 350611687 :=
  lower_lucas _ 29 3 [2, 3, 6492809]
    (prCons pc0 (prCons pc1 (prCons pc822 prNil))) (by decide +kernel)
private theorem pc962 : Nat.Prime 353920471 :=
  lower_lucas _ 29 6 [2, 3, 5, 907, 13007]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc145 (prCons pc453 prNil))))) (by decide +kernel)
private theorem pc963 : Nat.Prime 360919301 :=
  lower_lucas _ 29 2 [2, 5, 7, 73, 1009]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc20 (prCons pc157 prNil))))) (by decide +kernel)
private theorem pc964 : Nat.Prime 367045493 :=
  lower_lucas _ 29 2 [2, 11, 8341943]
    (prCons pc0 (prCons pc4 (prCons pc836 prNil))) (by decide +kernel)
private theorem pc965 : Nat.Prime 376054507 :=
  lower_lucas _ 29 2 [2, 3, 587, 35591]
    (prCons pc0 (prCons pc1 (prCons pc102 (prCons pc540 prNil)))) (by decide +kernel)
private theorem pc966 : Nat.Prime 398461649 :=
  lower_lucas _ 29 3 [2, 13, 541, 3541]
    (prCons pc0 (prCons pc5 (prCons pc97 (prCons pc308 prNil)))) (by decide +kernel)
private theorem pc967 : Nat.Prime 421462229 :=
  lower_lucas _ 29 2 [2, 11, 401, 23887]
    (prCons pc0 (prCons pc4 (prCons pc78 (prCons pc503 prNil)))) (by decide +kernel)
private theorem pc968 : Nat.Prime 423323333 :=
  lower_lucas _ 29 2 [2, 105830833]
    (prCons pc0 (prCons pc925 prNil)) (by decide +kernel)
private theorem pc969 : Nat.Prime 433343333 :=
  lower_lucas _ 29 2 [2, 83, 1305251]
    (prCons pc0 (prCons pc22 (prCons pc747 prNil))) (by decide +kernel)
private theorem pc970 : Nat.Prime 444363011 :=
  lower_lucas _ 29 6 [2, 5, 7, 13, 488311]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc704 prNil))))) (by decide +kernel)
private theorem pc971 : Nat.Prime 450344179 :=
  lower_lucas _ 29 2 [2, 3, 17, 490571]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc705 prNil)))) (by decide +kernel)
private theorem pc972 : Nat.Prime 452840293 :=
  lower_lucas _ 29 2 [2, 3, 12578897]
    (prCons pc0 (prCons pc1 (prCons pc856 prNil))) (by decide +kernel)
private theorem pc973 : Nat.Prime 473922487 :=
  lower_lucas _ 29 3 [2, 3, 659, 39953]
    (prCons pc0 (prCons pc1 (prCons pc113 (prCons pc546 prNil)))) (by decide +kernel)
private theorem pc974 : Nat.Prime 481090721 :=
  lower_lucas _ 29 3 [2, 5, 11, 41, 59, 113]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc12 (prCons pc16 (prCons pc29 prNil)))))) (by decide +kernel)
private theorem pc975 : Nat.Prime 498395047 :=
  lower_lucas _ 29 3 [2, 3, 83065841]
    (prCons pc0 (prCons pc1 (prCons pc920 prNil))) (by decide +kernel)
private theorem pc976 : Nat.Prime 517434553 :=
  lower_lucas _ 29 5 [2, 3, 373, 19267]
    (prCons pc0 (prCons pc1 (prCons pc73 (prCons pc483 prNil)))) (by decide +kernel)
private theorem pc977 : Nat.Prime 519735877 :=
  lower_lucas _ 29 2 [2, 3, 11, 23, 193, 887]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc8 (prCons pc43 (prCons pc144 prNil)))))) (by decide +kernel)
private theorem pc978 : Nat.Prime 610694407 :=
  lower_lucas _ 30 5 [2, 3, 7, 47, 103123]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc14 (prCons pc619 prNil))))) (by decide +kernel)
private theorem pc979 : Nat.Prime 674963897 :=
  lower_lucas _ 30 5 [2, 67, 89, 14149]
    (prCons pc0 (prCons pc18 (prCons pc23 (prCons pc459 prNil)))) (by decide +kernel)
private theorem pc980 : Nat.Prime 699744011 :=
  lower_lucas _ 30 10 [2, 5, 7, 204007]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc663 prNil)))) (by decide +kernel)
private theorem pc981 : Nat.Prime 741438193 :=
  lower_lucas _ 30 5 [2, 3, 11, 127, 11057]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc30 (prCons pc439 prNil))))) (by decide +kernel)
private theorem pc982 : Nat.Prime 771197719 :=
  lower_lucas _ 30 3 [2, 3, 128532953]
    (prCons pc0 (prCons pc1 (prCons pc933 prNil))) (by decide +kernel)
private theorem pc983 : Nat.Prime 824239613 :=
  lower_lucas _ 30 2 [2, 7, 29437129]
    (prCons pc0 (prCons pc3 (prCons pc886 prNil))) (by decide +kernel)
private theorem pc984 : Nat.Prime 847509251 :=
  lower_lucas _ 30 6 [2, 5, 7, 19, 71, 359]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc7 (prCons pc19 (prCons pc71 prNil)))))) (by decide +kernel)
private theorem pc985 : Nat.Prime 849031577 :=
  lower_lucas _ 30 3 [2, 127, 835661]
    (prCons pc0 (prCons pc30 (prCons pc727 prNil))) (by decide +kernel)
private theorem pc986 : Nat.Prime 926938603 :=
  lower_lucas _ 30 2 [2, 3, 51496589]
    (prCons pc0 (prCons pc1 (prCons pc906 prNil))) (by decide +kernel)
private theorem pc987 : Nat.Prime 930100543 :=
  lower_lucas _ 30 3 [2, 3, 7, 23, 962837]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc733 prNil))))) (by decide +kernel)
private theorem pc988 : Nat.Prime 940476871 :=
  lower_lucas _ 30 11 [2, 3, 5, 2687, 3889]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc270 (prCons pc319 prNil))))) (by decide +kernel)
private theorem pc989 : Nat.Prime 944988817 :=
  lower_lucas _ 30 5 [2, 3, 19687267]
    (prCons pc0 (prCons pc1 (prCons pc876 prNil))) (by decide +kernel)
private theorem pc990 : Nat.Prime 984841783 :=
  lower_lucas _ 30 5 [2, 3, 19, 89, 113, 859]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc23 (prCons pc29 (prCons pc139 prNil)))))) (by decide +kernel)
private theorem pc991 : Nat.Prime 1153071587 :=
  lower_lucas _ 31 2 [2, 47, 12266719]
    (prCons pc0 (prCons pc14 (prCons pc854 prNil))) (by decide +kernel)
private theorem pc992 : Nat.Prime 1172658101 :=
  lower_lucas _ 31 2 [2, 5, 11726581]
    (prCons pc0 (prCons pc2 (prCons pc850 prNil))) (by decide +kernel)
private theorem pc993 : Nat.Prime 1291749103 :=
  lower_lucas _ 31 6 [2, 3, 7, 10251977]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc846 prNil)))) (by decide +kernel)
private theorem pc994 : Nat.Prime 1314675491 :=
  lower_lucas _ 31 2 [2, 5, 37, 1117, 3181]
    (prCons pc0 (prCons pc2 (prCons pc11 (prCons pc170 (prCons pc291 prNil))))) (by decide +kernel)
private theorem pc995 : Nat.Prime 1384687897 :=
  lower_lucas _ 31 5 [2, 3, 57695329]
    (prCons pc0 (prCons pc1 (prCons pc911 prNil))) (by decide +kernel)
private theorem pc996 : Nat.Prime 1488478543 :=
  lower_lucas _ 31 6 [2, 3, 89, 563, 4951]
    (prCons pc0 (prCons pc1 (prCons pc23 (prCons pc99 (prCons pc349 prNil))))) (by decide +kernel)
private theorem pc997 : Nat.Prime 1665292393 :=
  lower_lucas _ 31 10 [2, 3, 17, 19, 23869]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc7 (prCons pc502 prNil))))) (by decide +kernel)
private theorem pc998 : Nat.Prime 1720251779 :=
  lower_lucas _ 31 2 [2, 7, 8819, 13933]
    (prCons pc0 (prCons pc3 (prCons pc416 (prCons pc458 prNil)))) (by decide +kernel)
private theorem pc999 : Nat.Prime 1775826313 :=
  lower_lucas _ 31 5 [2, 3, 13, 33679]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc534 prNil)))) (by decide +kernel)
private theorem pc1000 : Nat.Prime 1849472083 :=
  lower_lucas _ 31 5 [2, 3, 73, 6427]
    (prCons pc0 (prCons pc1 (prCons pc20 (prCons pc375 prNil)))) (by decide +kernel)
private theorem pc1001 : Nat.Prime 1862197741 :=
  lower_lucas _ 31 2 [2, 3, 5, 13, 541, 1471]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc97 (prCons pc200 prNil)))))) (by decide +kernel)
private theorem pc1002 : Nat.Prime 1876818773 :=
  lower_lucas _ 31 2 [2, 8179, 57367]
    (prCons pc0 (prCons pc405 (prCons pc573 prNil))) (by decide +kernel)
private theorem pc1003 : Nat.Prime 1952728457 :=
  lower_lucas _ 31 3 [2, 7, 29, 227, 5297]
    (prCons pc0 (prCons pc3 (prCons pc9 (prCons pc48 (prCons pc355 prNil))))) (by decide +kernel)
private theorem pc1004 : Nat.Prime 2148070153 :=
  lower_lucas _ 32 5 [2, 3, 4889, 18307]
    (prCons pc0 (prCons pc1 (prCons pc345 (prCons pc477 prNil)))) (by decide +kernel)
private theorem pc1005 : Nat.Prime 2193293257 :=
  lower_lucas _ 32 15 [2, 3, 7, 11, 1186847]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc742 prNil))))) (by decide +kernel)
private theorem pc1006 : Nat.Prime 2527303307 :=
  lower_lucas _ 32 2 [2, 11, 114877423]
    (prCons pc0 (prCons pc4 (prCons pc927 prNil))) (by decide +kernel)
private theorem pc1007 : Nat.Prime 2842953481 :=
  lower_lucas _ 32 29 [2, 3, 5, 2687, 2939]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc270 (prCons pc284 prNil))))) (by decide +kernel)
private theorem pc1008 : Nat.Prime 3183023359 :=
  lower_lucas _ 32 3 [2, 3, 3389, 17393]
    (prCons pc0 (prCons pc1 (prCons pc304 (prCons pc473 prNil)))) (by decide +kernel)
private theorem pc1009 : Nat.Prime 3506116871 :=
  lower_lucas _ 32 11 [2, 5, 350611687]
    (prCons pc0 (prCons pc2 (prCons pc961 prNil))) (by decide +kernel)
private theorem pc1010 : Nat.Prime 3720658303 :=
  lower_lucas _ 32 3 [2, 3, 206703239]
    (prCons pc0 (prCons pc1 (prCons pc945 prNil))) (by decide +kernel)
private theorem pc1011 : Nat.Prime 4308559729 :=
  lower_lucas _ 33 13 [2, 3, 11, 1061, 7691]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc164 (prCons pc395 prNil))))) (by decide +kernel)
private theorem pc1012 : Nat.Prime 4333333343 :=
  lower_lucas _ 33 5 [2, 13, 43, 983, 3943]
    (prCons pc0 (prCons pc5 (prCons pc13 (prCons pc154 (prCons pc322 prNil))))) (by decide +kernel)
private theorem pc1013 : Nat.Prime 4432333333 :=
  lower_lucas _ 33 5 [2, 3, 7, 107, 493139]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc27 (prCons pc706 prNil))))) (by decide +kernel)
private theorem pc1014 : Nat.Prime 5669932903 :=
  lower_lucas _ 33 3 [2, 3, 944988817]
    (prCons pc0 (prCons pc1 (prCons pc989 prNil))) (by decide +kernel)
private theorem pc1015 : Nat.Prime 5871199507 :=
  lower_lucas _ 33 2 [2, 3, 673, 839, 1733]
    (prCons pc0 (prCons pc1 (prCons pc115 (prCons pc136 (prCons pc222 prNil))))) (by decide +kernel)
private theorem pc1016 : Nat.Prime 5936643571 :=
  lower_lucas _ 33 2 [2, 3, 5, 11, 13, 125803]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc5 (prCons pc634 prNil)))))) (by decide +kernel)
private theorem pc1017 : Nat.Prime 6226670389 :=
  lower_lucas _ 33 10 [2, 3, 29, 4217, 4243]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc327 (prCons pc329 prNil))))) (by decide +kernel)
private theorem pc1018 : Nat.Prime 7012233743 :=
  lower_lucas _ 33 5 [2, 3506116871]
    (prCons pc0 (prCons pc1009 prNil)) (by decide +kernel)
private theorem pc1019 : Nat.Prime 7125763823 :=
  lower_lucas _ 33 5 [2, 53, 59, 1139393]
    (prCons pc0 (prCons pc15 (prCons pc16 (prCons pc740 prNil)))) (by decide +kernel)
private theorem pc1020 : Nat.Prime 7176621871 :=
  lower_lucas _ 33 3 [2, 3, 5, 11, 293, 2749]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc61 (prCons pc275 prNil)))))) (by decide +kernel)
private theorem pc1021 : Nat.Prime 7428225319 :=
  lower_lucas _ 33 3 [2, 3, 43, 283, 101737]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc60 (prCons pc617 prNil))))) (by decide +kernel)
private theorem pc1022 : Nat.Prime 7602817553 :=
  lower_lucas _ 33 3 [2, 11, 2293, 18839]
    (prCons pc0 (prCons pc4 (prCons pc251 (prCons pc481 prNil)))) (by decide +kernel)
private theorem pc1023 : Nat.Prime 8044689721 :=
  lower_lucas _ 33 7 [2, 3, 5, 31, 461, 4691]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc88 (prCons pc343 prNil)))))) (by decide +kernel)
private theorem pc1024 : Nat.Prime 8583335833 :=
  lower_lucas _ 33 5 [2, 3, 547, 653819]
    (prCons pc0 (prCons pc1 (prCons pc98 (prCons pc720 prNil)))) (by decide +kernel)
private theorem pc1025 : Nat.Prime 8773173029 :=
  lower_lucas _ 34 2 [2, 2193293257]
    (prCons pc0 (prCons pc1005 prNil)) (by decide +kernel)
private theorem pc1026 : Nat.Prime 8985370549 :=
  lower_lucas _ 34 6 [2, 3, 7, 11, 9724427]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc842 prNil))))) (by decide +kernel)
private theorem pc1027 : Nat.Prime 9377381521 :=
  lower_lucas _ 34 11 [2, 3, 5, 13, 23, 43, 1013]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc8 (prCons pc13 (prCons pc158 prNil))))))) (by decide +kernel)
private theorem pc1028 : Nat.Prime 9593983073 :=
  lower_lucas _ 34 3 [2, 131, 2288641]
    (prCons pc0 (prCons pc31 (prCons pc780 prNil))) (by decide +kernel)
private theorem pc1029 : Nat.Prime 11156615429 :=
  lower_lucas _ 34 2 [2, 7, 23, 17323937]
    (prCons pc0 (prCons pc3 (prCons pc8 (prCons pc871 prNil)))) (by decide +kernel)
private theorem pc1030 : Nat.Prime 12055372157 :=
  lower_lucas _ 34 2 [2, 43, 53, 919, 1439]
    (prCons pc0 (prCons pc13 (prCons pc15 (prCons pc147 (prCons pc197 prNil))))) (by decide +kernel)
private theorem pc1031 : Nat.Prime 14884785431 :=
  lower_lucas _ 34 17 [2, 5, 1488478543]
    (prCons pc0 (prCons pc2 (prCons pc996 prNil))) (by decide +kernel)
private theorem pc1032 : Nat.Prime 16617770201 :=
  lower_lucas _ 34 6 [2, 5, 601, 138251]
    (prCons pc0 (prCons pc2 (prCons pc105 (prCons pc636 prNil)))) (by decide +kernel)
private theorem pc1033 : Nat.Prime 18627571099 :=
  lower_lucas _ 35 2 [2, 3, 61, 151, 283, 397]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc35 (prCons pc60 (prCons pc77 prNil)))))) (by decide +kernel)
private theorem pc1034 : Nat.Prime 18645259889 :=
  lower_lucas _ 35 3 [2, 599, 1945457]
    (prCons pc0 (prCons pc104 (prCons pc773 prNil))) (by decide +kernel)
private theorem pc1035 : Nat.Prime 19341785429 :=
  lower_lucas _ 35 3 [2, 7, 17, 40634003]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc898 prNil)))) (by decide +kernel)
private theorem pc1036 : Nat.Prime 20478108551 :=
  lower_lucas _ 35 17 [2, 5, 101, 4055071]
    (prCons pc0 (prCons pc2 (prCons pc25 (prCons pc800 prNil)))) (by decide +kernel)
private theorem pc1037 : Nat.Prime 21124916833 :=
  lower_lucas _ 35 13 [2, 3, 19, 29, 61, 6547]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc9 (prCons pc17 (prCons pc377 prNil)))))) (by decide +kernel)
private theorem pc1038 : Nat.Prime 25014287143 :=
  lower_lucas _ 35 3 [2, 3, 13, 1453, 73571]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc198 (prCons pc596 prNil))))) (by decide +kernel)
private theorem pc1039 : Nat.Prime 27171446173 :=
  lower_lucas _ 35 2 [2, 3, 13, 47, 89, 3203]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc14 (prCons pc23 (prCons pc293 prNil)))))) (by decide +kernel)
private theorem pc1040 : Nat.Prime 31383715651 :=
  lower_lucas _ 35 3 [2, 3, 5, 7, 1879, 15907]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc230 (prCons pc469 prNil)))))) (by decide +kernel)
private theorem pc1041 : Nat.Prime 31686120731 :=
  lower_lucas _ 35 2 [2, 5, 11, 2417, 119179]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc260 (prCons pc629 prNil))))) (by decide +kernel)
private theorem pc1042 : Nat.Prime 33345362627 :=
  lower_lucas _ 35 2 [2, 499, 3137, 10651]
    (prCons pc0 (prCons pc93 (prCons pc289 (prCons pc435 prNil)))) (by decide +kernel)
private theorem pc1043 : Nat.Prime 33808661839 :=
  lower_lucas _ 35 3 [2, 3, 7, 17, 61, 353, 733]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc6 (prCons pc17 (prCons pc70 (prCons pc123 prNil))))))) (by decide +kernel)
private theorem pc1044 : Nat.Prime 34333343333 :=
  lower_lucas _ 35 2 [2, 8583335833]
    (prCons pc0 (prCons pc1024 prNil)) (by decide +kernel)
private theorem pc1045 : Nat.Prime 35619861427 :=
  lower_lucas _ 36 2 [2, 3, 5936643571]
    (prCons pc0 (prCons pc1 (prCons pc1016 prNil))) (by decide +kernel)
private theorem pc1046 : Nat.Prime 39697953569 :=
  lower_lucas _ 36 3 [2, 7, 13, 37, 368447]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc11 (prCons pc692 prNil))))) (by decide +kernel)
private theorem pc1047 : Nat.Prime 39793746463 :=
  lower_lucas _ 36 3 [2, 3, 41, 161763197]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc940 prNil)))) (by decide +kernel)
private theorem pc1048 : Nat.Prime 40250681113 :=
  lower_lucas _ 36 7 [2, 3, 4391, 381943]
    (prCons pc0 (prCons pc1 (prCons pc333 (prCons pc694 prNil)))) (by decide +kernel)
private theorem pc1049 : Nat.Prime 42333334333 :=
  lower_lucas _ 36 6 [2, 3, 19, 185672519]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc943 prNil)))) (by decide +kernel)
private theorem pc1050 : Nat.Prime 45614259073 :=
  lower_lucas _ 36 5 [2, 3, 31, 73, 17497]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc20 (prCons pc475 prNil))))) (by decide +kernel)
private theorem pc1051 : Nat.Prime 51669964121 :=
  lower_lucas _ 36 3 [2, 5, 1291749103]
    (prCons pc0 (prCons pc2 (prCons pc993 prNil))) (by decide +kernel)
private theorem pc1052 : Nat.Prime 54405304183 :=
  lower_lucas _ 36 5 [2, 3, 335835211]
    (prCons pc0 (prCons pc1 (prCons pc959 prNil))) (by decide +kernel)
private theorem pc1053 : Nat.Prime 58630101239 :=
  lower_lucas _ 36 13 [2, 19, 1531, 1007771]
    (prCons pc0 (prCons pc7 (prCons pc206 (prCons pc734 prNil)))) (by decide +kernel)
private theorem pc1054 : Nat.Prime 78385742891 :=
  lower_lucas _ 37 2 [2, 5, 7, 13, 103, 701, 1193]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc26 (prCons pc119 (prCons pc177 prNil))))))) (by decide +kernel)
private theorem pc1055 : Nat.Prime 82105011151 :=
  lower_lucas _ 37 3 [2, 3, 5, 2713, 201757]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc273 (prCons pc662 prNil))))) (by decide +kernel)
private theorem pc1056 : Nat.Prime 84669421663 :=
  lower_lucas _ 37 3 [2, 3, 7, 83, 299857]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc22 (prCons pc683 prNil))))) (by decide +kernel)
private theorem pc1057 : Nat.Prime 89991876631 :=
  lower_lucas _ 37 3 [2, 3, 5, 397, 7555993]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc77 (prCons pc830 prNil))))) (by decide +kernel)
private theorem pc1058 : Nat.Prime 156272701303 :=
  lower_lucas _ 38 5 [2, 3, 23, 29, 53, 71, 1153]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc9 (prCons pc15 (prCons pc19 (prCons pc173 prNil))))))) (by decide +kernel)
private theorem pc1059 : Nat.Prime 172239071351 :=
  lower_lucas _ 38 7 [2, 5, 2357, 1461511]
    (prCons pc0 (prCons pc2 (prCons pc256 (prCons pc756 prNil)))) (by decide +kernel)
private theorem pc1060 : Nat.Prime 206501720371 :=
  lower_lucas _ 38 2 [2, 3, 5, 11, 43, 73, 311, 641]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc13 (prCons pc20 (prCons pc63 (prCons pc110 prNil)))))))) (by decide +kernel)
private theorem pc1061 : Nat.Prime 223264785031 :=
  lower_lucas _ 38 6 [2, 3, 5, 7, 409, 2599427]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc79 (prCons pc784 prNil)))))) (by decide +kernel)
private theorem pc1062 : Nat.Prime 238300572203 :=
  lower_lucas _ 38 2 [2, 7, 11, 311, 2153, 2311]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc63 (prCons pc242 (prCons pc252 prNil)))))) (by decide +kernel)
private theorem pc1063 : Nat.Prime 240245282917 :=
  lower_lucas _ 38 2 [2, 3, 31, 193, 1115407]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc43 (prCons pc739 prNil))))) (by decide +kernel)
private theorem pc1064 : Nat.Prime 332355404021 :=
  lower_lucas _ 39 2 [2, 5, 16617770201]
    (prCons pc0 (prCons pc2 (prCons pc1032 prNil))) (by decide +kernel)
private theorem pc1065 : Nat.Prime 334333333343 :=
  lower_lucas _ 39 5 [2, 2017, 82878863]
    (prCons pc0 (prCons pc234 (prCons pc919 prNil))) (by decide +kernel)
private theorem pc1066 : Nat.Prime 353611111111 :=
  lower_lucas _ 39 11 [2, 3, 5, 29, 101, 1307, 3079]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc25 (prCons pc187 (prCons pc288 prNil))))))) (by decide +kernel)
private theorem pc1067 : Nat.Prime 354463995181 :=
  lower_lucas _ 39 2 [2, 3, 5, 383, 3049, 5059]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc75 (prCons pc287 (prCons pc351 prNil)))))) (by decide +kernel)
private theorem pc1068 : Nat.Prime 356270574949 :=
  lower_lucas _ 39 2 [2, 3, 17, 19, 2789, 32957]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc7 (prCons pc276 (prCons pc530 prNil)))))) (by decide +kernel)
private theorem pc1069 : Nat.Prime 423334333333 :=
  lower_lucas _ 39 2 [2, 3, 1303, 9024779]
    (prCons pc0 (prCons pc1 (prCons pc186 (prCons pc839 prNil)))) (by decide +kernel)
private theorem pc1070 : Nat.Prime 465774726293 :=
  lower_lucas _ 39 2 [2, 37, 1061, 2966189]
    (prCons pc0 (prCons pc11 (prCons pc164 (prCons pc789 prNil)))) (by decide +kernel)
private theorem pc1071 : Nat.Prime 538621189807 :=
  lower_lucas _ 39 33 [2, 3, 7, 19, 674963897]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc979 prNil))))) (by decide +kernel)
private theorem pc1072 : Nat.Prime 853256824253 :=
  lower_lucas _ 40 2 [2, 7, 19, 47, 4157, 8209]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc14 (prCons pc325 (prCons pc406 prNil)))))) (by decide +kernel)
private theorem pc1073 : Nat.Prime 985260133813 :=
  lower_lucas _ 40 2 [2, 3, 82105011151]
    (prCons pc0 (prCons pc1 (prCons pc1055 prNil))) (by decide +kernel)
private theorem pc1074 : Nat.Prime 999328625497 :=
  lower_lucas _ 40 10 [2, 3, 397, 34961119]
    (prCons pc0 (prCons pc1 (prCons pc77 (prCons pc893 prNil)))) (by decide +kernel)
private theorem pc1075 : Nat.Prime 1073349098483 :=
  lower_lucas _ 40 2 [2, 26261, 20436181]
    (prCons pc0 (prCons pc508 (prCons pc877 prNil))) (by decide +kernel)
private theorem pc1076 : Nat.Prime 1108333333333 :=
  lower_lucas _ 41 2 [2, 3, 31, 12260867]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc853 prNil)))) (by decide +kernel)
private theorem pc1077 : Nat.Prime 1133350336879 :=
  lower_lucas _ 41 3 [2, 3, 379, 498395047]
    (prCons pc0 (prCons pc1 (prCons pc74 (prCons pc975 prNil)))) (by decide +kernel)
private theorem pc1078 : Nat.Prime 1135750701061 :=
  lower_lucas _ 41 2 [2, 3, 5, 1321, 1592159]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc188 (prCons pc763 prNil))))) (by decide +kernel)
private theorem pc1079 : Nat.Prime 1251746734129 :=
  lower_lucas _ 41 7 [2, 3, 11, 73, 109, 401, 743]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc20 (prCons pc28 (prCons pc78 (prCons pc125 prNil))))))) (by decide +kernel)
private theorem pc1080 : Nat.Prime 1334839132709 :=
  lower_lucas _ 41 2 [2, 241, 1384687897]
    (prCons pc0 (prCons pc52 (prCons pc995 prNil))) (by decide +kernel)
private theorem pc1081 : Nat.Prime 1441471697503 :=
  lower_lucas _ 41 5 [2, 3, 240245282917]
    (prCons pc0 (prCons pc1 (prCons pc1063 prNil))) (by decide +kernel)
private theorem pc1082 : Nat.Prime 1481414669461 :=
  lower_lucas _ 41 2 [2, 3, 5, 11, 17, 97, 151241]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc6 (prCons pc24 (prCons pc644 prNil))))))) (by decide +kernel)
private theorem pc1083 : Nat.Prime 1621402404719 :=
  lower_lucas _ 41 11 [2, 31, 37, 401, 751, 2347]
    (prCons pc0 (prCons pc10 (prCons pc11 (prCons pc78 (prCons pc126 (prCons pc255 prNil)))))) (by decide +kernel)
private theorem pc1084 : Nat.Prime 1875272415637 :=
  lower_lucas _ 41 7 [2, 3, 156272701303]
    (prCons pc0 (prCons pc1 (prCons pc1058 prNil))) (by decide +kernel)
private theorem pc1085 : Nat.Prime 1956484254757 :=
  lower_lucas _ 41 2 [2, 3, 233, 699744011]
    (prCons pc0 (prCons pc1 (prCons pc50 (prCons pc980 prNil)))) (by decide +kernel)
private theorem pc1086 : Nat.Prime 2032066119913 :=
  lower_lucas _ 41 5 [2, 3, 84669421663]
    (prCons pc0 (prCons pc1 (prCons pc1056 prNil))) (by decide +kernel)
private theorem pc1087 : Nat.Prime 2098310732957 :=
  lower_lucas _ 41 2 [2, 115597, 4537987]
    (prCons pc0 (prCons pc626 (prCons pc808 prNil))) (by decide +kernel)
private theorem pc1088 : Nat.Prime 2108946733561 :=
  lower_lucas _ 41 7 [2, 3, 5, 1952728457]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1003 prNil)))) (by decide +kernel)
private theorem pc1089 : Nat.Prime 2176245042863 :=
  lower_lucas _ 41 5 [2, 11, 17, 43, 199, 61819]
    (prCons pc0 (prCons pc4 (prCons pc6 (prCons pc13 (prCons pc45 (prCons pc582 prNil)))))) (by decide +kernel)
private theorem pc1090 : Nat.Prime 2398676505859 :=
  lower_lucas _ 42 2 [2, 3, 137, 227, 4285019]
    (prCons pc0 (prCons pc1 (prCons pc32 (prCons pc48 (prCons pc805 prNil))))) (by decide +kernel)
private theorem pc1091 : Nat.Prime 2794648357759 :=
  lower_lucas _ 42 6 [2, 3, 465774726293]
    (prCons pc0 (prCons pc1 (prCons pc1070 prNil))) (by decide +kernel)
private theorem pc1092 : Nat.Prime 3603492044161 :=
  lower_lucas _ 42 37 [2, 3, 5, 1876818773]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1002 prNil)))) (by decide +kernel)
private theorem pc1093 : Nat.Prime 4071395847037 :=
  lower_lucas _ 42 2 [2, 3, 7, 449, 15421253]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc86 (prCons pc867 prNil))))) (by decide +kernel)
private theorem pc1094 : Nat.Prime 4143597029833 :=
  lower_lucas _ 42 15 [2, 3, 13, 43, 113, 937, 2917]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc13 (prCons pc29 (prCons pc149 (prCons pc283 prNil))))))) (by decide +kernel)
private theorem pc1095 : Nat.Prime 4243333333333 :=
  lower_lucas _ 42 2 [2, 3, 353611111111]
    (prCons pc0 (prCons pc1 (prCons pc1066 prNil))) (by decide +kernel)
private theorem pc1096 : Nat.Prime 4364776645759 :=
  lower_lucas _ 42 3 [2, 3, 89, 1423, 1914673]
    (prCons pc0 (prCons pc1 (prCons pc23 (prCons pc194 (prCons pc771 prNil))))) (by decide +kernel)
private theorem pc1097 : Nat.Prime 4433333333333 :=
  lower_lucas _ 43 2 [2, 1108333333333]
    (prCons pc0 (prCons pc1076 prNil)) (by decide +kernel)
private theorem pc1098 : Nat.Prime 4911825270683 :=
  lower_lucas _ 43 2 [2, 11, 223264785031]
    (prCons pc0 (prCons pc4 (prCons pc1061 prNil))) (by decide +kernel)
private theorem pc1099 : Nat.Prime 6602566025641 :=
  lower_lucas _ 43 7 [2, 3, 5, 13, 859, 4927141]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc139 (prCons pc811 prNil)))))) (by decide +kernel)
private theorem pc1100 : Nat.Prime 6764549535001 :=
  lower_lucas _ 43 7 [2, 3, 5, 150323323]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc937 prNil)))) (by decide +kernel)
private theorem pc1101 : Nat.Prime 9355019301541 :=
  lower_lucas _ 44 2 [2, 3, 5, 11, 137, 313, 110183]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc32 (prCons pc64 (prCons pc623 prNil))))))) (by decide +kernel)
private theorem pc1102 : Nat.Prime 9715781192063 :=
  lower_lucas _ 44 5 [2, 11, 383, 1153071587]
    (prCons pc0 (prCons pc4 (prCons pc75 (prCons pc991 prNil)))) (by decide +kernel)
private theorem pc1103 : Nat.Prime 10418215427537 :=
  lower_lucas _ 44 3 [2, 7, 157, 223, 311, 8543]
    (prCons pc0 (prCons pc3 (prCons pc36 (prCons pc47 (prCons pc63 (prCons pc412 prNil)))))) (by decide +kernel)
private theorem pc1104 : Nat.Prime 12192396719479 :=
  lower_lucas _ 44 3 [2, 3, 2032066119913]
    (prCons pc0 (prCons pc1 (prCons pc1086 prNil))) (by decide +kernel)
private theorem pc1105 : Nat.Prime 12271519349651 :=
  lower_lucas _ 44 7 [2, 5, 11, 23, 1609, 602909]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc8 (prCons pc214 (prCons pc715 prNil)))))) (by decide +kernel)
private theorem pc1106 : Nat.Prime 13685620758527 :=
  lower_lucas _ 44 5 [2, 367, 18645259889]
    (prCons pc0 (prCons pc72 (prCons pc1034 prNil))) (by decide +kernel)
private theorem pc1107 : Nat.Prime 15262973138431 :=
  lower_lucas _ 44 6 [2, 3, 5, 827, 205064801]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc134 (prCons pc944 prNil))))) (by decide +kernel)
private theorem pc1108 : Nat.Prime 17437138673351 :=
  lower_lucas _ 44 13 [2, 5, 11, 61, 519735877]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc17 (prCons pc977 prNil))))) (by decide +kernel)
private theorem pc1109 : Nat.Prime 22863030422017 :=
  lower_lucas _ 45 5 [2, 3, 14884785431]
    (prCons pc0 (prCons pc1 (prCons pc1031 prNil))) (by decide +kernel)
private theorem pc1110 : Nat.Prime 23599835448011 :=
  lower_lucas _ 45 2 [2, 5, 269, 8773173029]
    (prCons pc0 (prCons pc2 (prCons pc56 (prCons pc1025 prNil)))) (by decide +kernel)
private theorem pc1111 : Nat.Prime 28248550266229 :=
  lower_lucas _ 45 2 [2, 3, 211, 11156615429]
    (prCons pc0 (prCons pc1 (prCons pc46 (prCons pc1029 prNil)))) (by decide +kernel)
private theorem pc1112 : Nat.Prime 35048908555613 :=
  lower_lucas _ 45 3 [2, 7, 1251746734129]
    (prCons pc0 (prCons pc3 (prCons pc1079 prNil))) (by decide +kernel)
private theorem pc1113 : Nat.Prime 38185160091503 :=
  lower_lucas _ 46 5 [2, 1613, 20233, 585019]
    (prCons pc0 (prCons pc215 (prCons pc486 (prCons pc712 prNil)))) (by decide +kernel)
private theorem pc1114 : Nat.Prime 42334333333333 :=
  lower_lucas _ 46 5 [2, 3, 167, 21124916833]
    (prCons pc0 (prCons pc1 (prCons pc38 (prCons pc1037 prNil)))) (by decide +kernel)
private theorem pc1115 : Nat.Prime 43333333333343 :=
  lower_lucas _ 46 5 [2, 13, 2221, 2287, 328121]
    (prCons pc0 (prCons pc5 (prCons pc246 (prCons pc250 (prCons pc686 prNil))))) (by decide +kernel)
private theorem pc1116 : Nat.Prime 54516033650929 :=
  lower_lucas _ 46 13 [2, 3, 1135750701061]
    (prCons pc0 (prCons pc1 (prCons pc1078 prNil))) (by decide +kernel)
private theorem pc1117 : Nat.Prime 61339757628137 :=
  lower_lucas _ 46 3 [2, 13, 23, 43, 53, 2579, 4363]
    (prCons pc0 (prCons pc5 (prCons pc8 (prCons pc13 (prCons pc15 (prCons pc267 (prCons pc331 prNil))))))) (by decide +kernel)
private theorem pc1118 : Nat.Prime 72167452095841 :=
  lower_lucas _ 47 13 [2, 3, 5, 107, 887, 1584137]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc27 (prCons pc144 (prCons pc762 prNil)))))) (by decide +kernel)
private theorem pc1119 : Nat.Prime 82761851240293 :=
  lower_lucas _ 47 2 [2, 3, 7, 985260133813]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc1073 prNil)))) (by decide +kernel)
private theorem pc1120 : Nat.Prime 86519992548389 :=
  lower_lucas _ 47 2 [2, 7, 67, 101, 137, 49747]
    (prCons pc0 (prCons pc3 (prCons pc18 (prCons pc25 (prCons pc32 (prCons pc564 prNil)))))) (by decide +kernel)
private theorem pc1121 : Nat.Prime 107601134817947 :=
  lower_lucas _ 47 6 [2, 7, 11, 31, 118471, 190249]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc10 (prCons pc628 (prCons pc658 prNil)))))) (by decide +kernel)
private theorem pc1122 : Nat.Prime 131933962462903 :=
  lower_lucas _ 47 3 [2, 3, 349, 100549, 626617]
    (prCons pc0 (prCons pc1 (prCons pc69 (prCons pc616 (prCons pc718 prNil))))) (by decide +kernel)
private theorem pc1123 : Nat.Prime 133357176591871 :=
  lower_lucas _ 47 6 [2, 3, 5, 7, 11, 23, 233, 10772603]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc8 (prCons pc50 (prCons pc848 prNil)))))))) (by decide +kernel)
private theorem pc1124 : Nat.Prime 178338241698017 :=
  lower_lucas _ 48 3 [2, 19, 521, 29631223]
    (prCons pc0 (prCons pc7 (prCons pc96 (prCons pc887 prNil)))) (by decide +kernel)
private theorem pc1125 : Nat.Prime 343333433333333 :=
  lower_lucas _ 49 2 [2, 13, 6602566025641]
    (prCons pc0 (prCons pc5 (prCons pc1099 prNil))) (by decide +kernel)
private theorem pc1126 : Nat.Prime 355157497781549 :=
  lower_lucas _ 49 2 [2, 7, 11, 67, 1153, 2539, 5879]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc18 (prCons pc173 (prCons pc265 (prCons pc365 prNil))))))) (by decide +kernel)
private theorem pc1127 : Nat.Prime 373651144085767 :=
  lower_lucas _ 49 5 [2, 3, 29, 229, 9377381521]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc49 (prCons pc1027 prNil))))) (by decide +kernel)
private theorem pc1128 : Nat.Prime 443332333333333 :=
  lower_lucas _ 49 2 [2, 3, 71, 983, 176447309]
    (prCons pc0 (prCons pc1 (prCons pc19 (prCons pc154 (prCons pc941 prNil))))) (by decide +kernel)
private theorem pc1129 : Nat.Prime 489805485586363 :=
  lower_lucas _ 49 2 [2, 3, 11, 1579, 47474717]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc211 (prCons pc904 prNil))))) (by decide +kernel)
private theorem pc1130 : Nat.Prime 516736544587961 :=
  lower_lucas _ 49 3 [2, 5, 31, 59, 659, 345739]
    (prCons pc0 (prCons pc2 (prCons pc10 (prCons pc16 (prCons pc113 (prCons pc690 prNil)))))) (by decide +kernel)
private theorem pc1131 : Nat.Prime 576759402558481 :=
  lower_lucas _ 50 17 [2, 3, 5, 37, 79, 83, 1423, 6961]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc11 (prCons pc21 (prCons pc22 (prCons pc194 (prCons pc382 prNil)))))))) (by decide +kernel)
private theorem pc1132 : Nat.Prime 749660553317033 :=
  lower_lucas _ 50 3 [2, 7, 5813, 8461, 272179]
    (prCons pc0 (prCons pc3 (prCons pc363 (prCons pc411 (prCons pc676 prNil))))) (by decide +kernel)
private theorem pc1133 : Nat.Prime 783449296041917 :=
  lower_lucas _ 50 2 [2, 7, 17, 31, 233, 853, 267139]
    (prCons pc0 (prCons pc3 (prCons pc6 (prCons pc10 (prCons pc50 (prCons pc137 (prCons pc674 prNil))))))) (by decide +kernel)
private theorem pc1134 : Nat.Prime 843581428422269 :=
  lower_lucas _ 50 2 [2, 103, 1153, 1775826313]
    (prCons pc0 (prCons pc26 (prCons pc173 (prCons pc999 prNil)))) (by decide +kernel)
private theorem pc1135 : Nat.Prime 849594076128397 :=
  lower_lucas _ 50 5 [2, 3, 23599835448011]
    (prCons pc0 (prCons pc1 (prCons pc1110 prNil))) (by decide +kernel)
private theorem pc1136 : Nat.Prime 1123760497460203 :=
  lower_lucas _ 50 2 [2, 3, 7, 43, 223, 930100543]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc13 (prCons pc47 (prCons pc987 prNil)))))) (by decide +kernel)
private theorem pc1137 : Nat.Prime 1190511904797619 :=
  lower_lucas _ 51 10 [2, 3, 13, 15262973138431]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1107 prNil)))) (by decide +kernel)
private theorem pc1138 : Nat.Prime 1342081594975741 :=
  lower_lucas _ 51 6 [2, 3, 5, 1349207, 16578647]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc750 (prCons pc870 prNil))))) (by decide +kernel)
private theorem pc1139 : Nat.Prime 1815309703457221 :=
  lower_lucas _ 51 2 [2, 3, 5, 4073, 7428225319]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc324 (prCons pc1021 prNil))))) (by decide +kernel)
private theorem pc1140 : Nat.Prime 1945361111111111 :=
  lower_lucas _ 51 7 [2, 5, 7, 11, 101, 25014287143]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc25 (prCons pc1038 prNil)))))) (by decide +kernel)
private theorem pc1141 : Nat.Prime 2433334333333333 :=
  lower_lucas _ 52 7 [2, 3, 11, 13, 199, 7125763823]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc45 (prCons pc1019 prNil)))))) (by decide +kernel)
private theorem pc1142 : Nat.Prime 2629136400322841 :=
  lower_lucas _ 52 3 [2, 5, 173, 839, 452840293]
    (prCons pc0 (prCons pc2 (prCons pc39 (prCons pc136 (prCons pc972 prNil))))) (by decide +kernel)
private theorem pc1143 : Nat.Prime 2655363725025527 :=
  lower_lucas _ 52 5 [2, 47, 28248550266229]
    (prCons pc0 (prCons pc14 (prCons pc1111 prNil))) (by decide +kernel)
private theorem pc1144 : Nat.Prime 2871050031360701 :=
  lower_lucas _ 52 3 [2, 5, 7, 631, 2347, 2769493]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc109 (prCons pc255 (prCons pc786 prNil)))))) (by decide +kernel)
private theorem pc1145 : Nat.Prime 2874433908045977 :=
  lower_lucas _ 52 3 [2, 31, 61, 181, 1879, 558683]
    (prCons pc0 (prCons pc10 (prCons pc17 (prCons pc41 (prCons pc230 (prCons pc709 prNil)))))) (by decide +kernel)
private theorem pc1146 : Nat.Prime 3148184412322309 :=
  lower_lucas _ 52 2 [2, 3, 4157, 7012233743]
    (prCons pc0 (prCons pc1 (prCons pc325 (prCons pc1018 prNil)))) (by decide +kernel)
private theorem pc1147 : Nat.Prime 3292276380770449 :=
  lower_lucas _ 52 11 [2, 3, 22863030422017]
    (prCons pc0 (prCons pc1 (prCons pc1109 prNil))) (by decide +kernel)
private theorem pc1148 : Nat.Prime 3460556415350887 :=
  lower_lucas _ 52 3 [2, 3, 576759402558481]
    (prCons pc0 (prCons pc1 (prCons pc1131 prNil))) (by decide +kernel)
private theorem pc1149 : Nat.Prime 3860354771794429 :=
  lower_lucas _ 52 7 [2, 3, 241, 1334839132709]
    (prCons pc0 (prCons pc1 (prCons pc52 (prCons pc1080 prNil)))) (by decide +kernel)
private theorem pc1150 : Nat.Prime 4411793380925053 :=
  lower_lucas _ 52 2 [2, 3, 199, 7602817553]
    (prCons pc0 (prCons pc1 (prCons pc45 (prCons pc1022 prNil)))) (by decide +kernel)
private theorem pc1151 : Nat.Prime 5165180134769729 :=
  lower_lucas _ 53 3 [2, 19, 107, 39697953569]
    (prCons pc0 (prCons pc7 (prCons pc27 (prCons pc1046 prNil)))) (by decide +kernel)
private theorem pc1152 : Nat.Prime 5702835652431611 :=
  lower_lucas _ 53 2 [2, 5, 7, 11, 43, 172239071351]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc4 (prCons pc13 (prCons pc1059 prNil)))))) (by decide +kernel)
private theorem pc1153 : Nat.Prime 5878474307965711 :=
  lower_lucas _ 53 7 [2, 3, 5, 11, 23, 113, 1259, 1814669]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc8 (prCons pc29 (prCons pc181 (prCons pc768 prNil)))))))) (by decide +kernel)
private theorem pc1154 : Nat.Prime 10263718698856529 :=
  lower_lucas _ 54 3 [2, 172411, 3720658303]
    (prCons pc0 (prCons pc650 (prCons pc1010 prNil))) (by decide +kernel)
private theorem pc1155 : Nat.Prime 10328336067880889 :=
  lower_lucas _ 54 3 [2, 67, 1912457, 10075669]
    (prCons pc0 (prCons pc18 (prCons pc770 (prCons pc843 prNil)))) (by decide +kernel)
private theorem pc1156 : Nat.Prime 11707763165939839 :=
  lower_lucas _ 54 3 [2, 3, 21683, 89991876631]
    (prCons pc0 (prCons pc1 (prCons pc493 (prCons pc1057 prNil)))) (by decide +kernel)
private theorem pc1157 : Nat.Prime 20067770842564231 :=
  lower_lucas _ 55 15 [2, 3, 5, 31, 227, 31686120731]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc48 (prCons pc1041 prNil)))))) (by decide +kernel)
private theorem pc1158 : Nat.Prime 20398464779366767 :=
  lower_lucas _ 55 5 [2, 3, 97, 35048908555613]
    (prCons pc0 (prCons pc1 (prCons pc24 (prCons pc1112 prNil)))) (by decide +kernel)
private theorem pc1159 : Nat.Prime 23344333333333333 :=
  lower_lucas _ 55 2 [2, 3, 1945361111111111]
    (prCons pc0 (prCons pc1 (prCons pc1140 prNil))) (by decide +kernel)
private theorem pc1160 : Nat.Prime 26470760285550319 :=
  lower_lucas _ 55 3 [2, 3, 4411793380925053]
    (prCons pc0 (prCons pc1 (prCons pc1150 prNil))) (by decide +kernel)
private theorem pc1161 : Nat.Prime 33334333334333333 :=
  lower_lucas _ 55 2 [2, 7, 1190511904797619]
    (prCons pc0 (prCons pc3 (prCons pc1137 prNil))) (by decide +kernel)
private theorem pc1162 : Nat.Prime 39270107226610789 :=
  lower_lucas _ 56 2 [2, 3, 11, 1246841, 238603649]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc744 (prCons pc948 prNil))))) (by decide +kernel)
private theorem pc1163 : Nat.Prime 42333333323333333 :=
  lower_lucas _ 56 2 [2, 7, 541, 2794648357759]
    (prCons pc0 (prCons pc3 (prCons pc97 (prCons pc1091 prNil)))) (by decide +kernel)
private theorem pc1164 : Nat.Prime 80282374909698739 :=
  lower_lucas _ 57 2 [2, 3, 7, 977, 1956484254757]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc153 (prCons pc1085 prNil))))) (by decide +kernel)
private theorem pc1165 : Nat.Prime 159023746303938983 :=
  lower_lucas _ 58 5 [2, 919, 86519992548389]
    (prCons pc0 (prCons pc147 (prCons pc1120 prNil))) (by decide +kernel)
private theorem pc1166 : Nat.Prime 210607354770291163 :=
  lower_lucas _ 58 2 [2, 3, 17, 53, 107, 367, 330694061]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc15 (prCons pc27 (prCons pc72 (prCons pc958 prNil))))))) (by decide +kernel)
private theorem pc1167 : Nat.Prime 226418915144405341 :=
  lower_lucas _ 58 6 [2, 3, 5, 7, 389, 599, 771197719]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc76 (prCons pc104 (prCons pc982 prNil))))))) (by decide +kernel)
private theorem pc1168 : Nat.Prime 325001075001075001 :=
  lower_lucas _ 59 23 [2, 3, 5, 11, 569, 683, 337891]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc100 (prCons pc117 (prCons pc688 prNil))))))) (by decide +kernel)
private theorem pc1169 : Nat.Prime 326420282248666433 :=
  lower_lucas _ 59 3 [2, 379, 503, 1877, 2791, 5107]
    (prCons pc0 (prCons pc74 (prCons pc94 (prCons pc229 (prCons pc277 (prCons pc353 prNil)))))) (by decide +kernel)
private theorem pc1170 : Nat.Prime 333434333333333333 :=
  lower_lucas _ 59 2 [2, 29, 2874433908045977]
    (prCons pc0 (prCons pc9 (prCons pc1145 prNil))) (by decide +kernel)
private theorem pc1171 : Nat.Prime 423333333433333333 :=
  lower_lucas _ 59 2 [2, 3, 419, 9355019301541]
    (prCons pc0 (prCons pc1 (prCons pc80 (prCons pc1101 prNil)))) (by decide +kernel)
private theorem pc1172 : Nat.Prime 588919422173299549 :=
  lower_lucas _ 60 2 [2, 3, 104729, 376477, 1244713]
    (prCons pc0 (prCons pc1 (prCons pc621 (prCons pc693 (prCons pc743 prNil))))) (by decide +kernel)
private theorem pc1173 : Nat.Prime 710214699186292757 :=
  lower_lucas _ 60 2 [2, 1663, 174829, 610694407]
    (prCons pc0 (prCons pc217 (prCons pc652 (prCons pc978 prNil)))) (by decide +kernel)
private theorem pc1174 : Nat.Prime 912557701423947581 :=
  lower_lucas _ 60 2 [2, 5, 107, 263, 1621402404719]
    (prCons pc0 (prCons pc2 (prCons pc27 (prCons pc55 (prCons pc1083 prNil))))) (by decide +kernel)
private theorem pc1175 : Nat.Prime 1010678540739008149 :=
  lower_lucas _ 60 6 [2, 3, 7, 157, 2843, 8985370549]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc36 (prCons pc280 (prCons pc1026 prNil)))))) (by decide +kernel)
private theorem pc1176 : Nat.Prime 1280752234522389829 :=
  lower_lucas _ 61 2 [2, 3, 23, 2963, 50971, 10241887]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc286 (prCons pc566 (prCons pc845 prNil)))))) (by decide +kernel)
private theorem pc1177 : Nat.Prime 1305309896233084493 :=
  lower_lucas _ 61 2 [2, 19, 31, 1667, 332355404021]
    (prCons pc0 (prCons pc7 (prCons pc10 (prCons pc218 (prCons pc1064 prNil))))) (by decide +kernel)
private theorem pc1178 : Nat.Prime 1489728128467004099 :=
  lower_lucas _ 61 2 [2, 103, 77283379, 93573677]
    (prCons pc0 (prCons pc26 (prCons pc917 (prCons pc923 prNil)))) (by decide +kernel)
private theorem pc1179 : Nat.Prime 1504099456134518011 :=
  lower_lucas _ 61 2 [2, 3, 5, 19, 67, 71, 673, 824239613]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc7 (prCons pc18 (prCons pc19 (prCons pc115 (prCons pc983 prNil)))))))) (by decide +kernel)
private theorem pc1180 : Nat.Prime 2333433333333433333 :=
  lower_lucas _ 62 2 [2, 3, 397, 489805485586363]
    (prCons pc0 (prCons pc1 (prCons pc77 (prCons pc1129 prNil)))) (by decide +kernel)
private theorem pc1181 : Nat.Prime 2468959209345598621 :=
  lower_lucas _ 62 6 [2, 3, 5, 7, 5878474307965711]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc1153 prNil))))) (by decide +kernel)
private theorem pc1182 : Nat.Prime 2613882336740442401 :=
  lower_lucas _ 62 3 [2, 5, 73, 571, 78385742891]
    (prCons pc0 (prCons pc2 (prCons pc20 (prCons pc101 (prCons pc1054 prNil))))) (by decide +kernel)
private theorem pc1183 : Nat.Prime 4343333333333333333 :=
  lower_lucas _ 62 3 [2, 7, 59, 2629136400322841]
    (prCons pc0 (prCons pc3 (prCons pc16 (prCons pc1142 prNil)))) (by decide +kernel)
private theorem pc1184 : Nat.Prime 5208478960376427493 :=
  lower_lucas _ 63 5 [2, 3, 29, 59, 1926973, 131644897]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc16 (prCons pc772 (prCons pc935 prNil)))))) (by decide +kernel)
private theorem pc1185 : Nat.Prime 7158971353620930667 :=
  lower_lucas _ 63 13 [2, 3, 379, 3148184412322309]
    (prCons pc0 (prCons pc1 (prCons pc74 (prCons pc1146 prNil)))) (by decide +kernel)
private theorem pc1186 : Nat.Prime 7738637017510520503 :=
  lower_lucas _ 63 3 [2, 3, 17, 19, 229, 17437138673351]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc7 (prCons pc49 (prCons pc1108 prNil)))))) (by decide +kernel)
private theorem pc1187 : Nat.Prime 12802340924053548493 :=
  lower_lucas _ 64 2 [2, 3, 23, 2693, 9473, 79054861]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc271 (prCons pc425 (prCons pc918 prNil)))))) (by decide +kernel)
private theorem pc1188 : Nat.Prime 23343333333433333333 :=
  lower_lucas _ 65 2 [2, 3, 7, 23, 643, 863, 444363011]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc8 (prCons pc111 (prCons pc140 (prCons pc970 prNil))))))) (by decide +kernel)
private theorem pc1189 : Nat.Prime 32163123601344118153 :=
  lower_lucas _ 65 5 [2, 3, 7, 11, 199, 1459589, 59920109]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc45 (prCons pc755 (prCons pc912 prNil))))))) (by decide +kernel)
private theorem pc1190 : Nat.Prime 34191048965006097481 :=
  lower_lucas _ 65 23 [2, 3, 5, 29, 8669, 1133350336879]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc414 (prCons pc1077 prNil)))))) (by decide +kernel)
private theorem pc1191 : Nat.Prime 35321350762527233197 :=
  lower_lucas _ 65 2 [2, 3, 13, 226418915144405341]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1167 prNil)))) (by decide +kernel)
private theorem pc1192 : Nat.Prime 38256575246371164827 :=
  lower_lucas _ 66 2 [2, 11, 13, 71, 1307, 1441471697503]
    (prCons pc0 (prCons pc4 (prCons pc5 (prCons pc19 (prCons pc187 (prCons pc1081 prNil)))))) (by decide +kernel)
private theorem pc1193 : Nat.Prime 40264744845242759669 :=
  lower_lucas _ 66 2 [2, 17, 31, 9103, 2098310732957]
    (prCons pc0 (prCons pc6 (prCons pc10 (prCons pc419 (prCons pc1087 prNil))))) (by decide +kernel)
private theorem pc1194 : Nat.Prime 47884161324522128101 :=
  lower_lucas _ 66 13 [2, 3, 5, 11, 33149, 39793746463]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc532 (prCons pc1047 prNil)))))) (by decide +kernel)
private theorem pc1195 : Nat.Prime 51103231279741064537 :=
  lower_lucas _ 66 3 [2, 7, 912557701423947581]
    (prCons pc0 (prCons pc3 (prCons pc1174 prNil))) (by decide +kernel)
private theorem pc1196 : Nat.Prime 51298238791198024069 :=
  lower_lucas _ 66 2 [2, 3, 47, 101, 3779, 238300572203]
    (prCons pc0 (prCons pc1 (prCons pc14 (prCons pc25 (prCons pc316 (prCons pc1062 prNil)))))) (by decide +kernel)
private theorem pc1197 : Nat.Prime 70599758062633612499 :=
  lower_lucas _ 66 2 [2, 7, 59, 79631, 1073349098483]
    (prCons pc0 (prCons pc3 (prCons pc16 (prCons pc603 (prCons pc1075 prNil))))) (by decide +kernel)
private theorem pc1198 : Nat.Prime 83249804445856514651 :=
  lower_lucas _ 67 2 [2, 5, 2221, 749660553317033]
    (prCons pc0 (prCons pc2 (prCons pc246 (prCons pc1132 prNil)))) (by decide +kernel)
private theorem pc1199 : Nat.Prime 92506732508544689603 :=
  lower_lucas _ 67 2 [2, 12347, 182933, 20478108551]
    (prCons pc0 (prCons pc447 (prCons pc655 (prCons pc1036 prNil)))) (by decide +kernel)
private theorem pc1200 : Nat.Prime 97843651766207403439 :=
  lower_lucas _ 67 6 [2, 3, 19, 131, 6652579, 984841783]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc31 (prCons pc824 (prCons pc990 prNil)))))) (by decide +kernel)
private theorem pc1201 : Nat.Prime 133141609415774618287 :=
  lower_lucas _ 67 3 [2, 3, 17, 1305309896233084493]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1177 prNil)))) (by decide +kernel)
private theorem pc1202 : Nat.Prime 141165453294978679673 :=
  lower_lucas _ 67 3 [2, 7, 653, 3860354771794429]
    (prCons pc0 (prCons pc3 (prCons pc112 (prCons pc1149 prNil)))) (by decide +kernel)
private theorem pc1203 : Nat.Prime 190192400579511023669 :=
  lower_lucas _ 68 2 [2, 13, 23, 159023746303938983]
    (prCons pc0 (prCons pc5 (prCons pc8 (prCons pc1165 prNil)))) (by decide +kernel)
private theorem pc1204 : Nat.Prime 202375890939095514779 :=
  lower_lucas _ 68 2 [2, 53, 719, 2655363725025527]
    (prCons pc0 (prCons pc15 (prCons pc121 (prCons pc1143 prNil)))) (by decide +kernel)
private theorem pc1205 : Nat.Prime 211928104575163399183 :=
  lower_lucas _ 68 3 [2, 3, 35321350762527233197]
    (prCons pc0 (prCons pc1 (prCons pc1191 prNil))) (by decide +kernel)
private theorem pc1206 : Nat.Prime 243333333343333333333 :=
  lower_lucas _ 68 2 [2, 3, 257, 2707, 9715781192063]
    (prCons pc0 (prCons pc1 (prCons pc54 (prCons pc272 (prCons pc1102 prNil))))) (by decide +kernel)
private theorem pc1207 : Nat.Prime 279147806110143986227 :=
  lower_lucas _ 68 2 [2, 3, 79, 588919422173299549]
    (prCons pc0 (prCons pc1 (prCons pc21 (prCons pc1172 prNil)))) (by decide +kernel)
private theorem pc1208 : Nat.Prime 333343333333433333333 :=
  lower_lucas _ 69 2 [2, 47, 2087, 849594076128397]
    (prCons pc0 (prCons pc14 (prCons pc238 (prCons pc1135 prNil)))) (by decide +kernel)
private theorem pc1209 : Nat.Prime 433333323333333323333 :=
  lower_lucas _ 69 2 [2, 97, 389, 2871050031360701]
    (prCons pc0 (prCons pc24 (prCons pc76 (prCons pc1144 prNil)))) (by decide +kernel)
private theorem pc1210 : Nat.Prime 598433575572414891347 :=
  lower_lucas _ 70 2 [2, 12967, 65099, 354463995181]
    (prCons pc0 (prCons pc452 (prCons pc589 (prCons pc1067 prNil)))) (by decide +kernel)
private theorem pc1211 : Nat.Prime 628665270213075729779 :=
  lower_lucas _ 70 2 [2, 211, 1489728128467004099]
    (prCons pc0 (prCons pc46 (prCons pc1178 prNil))) (by decide +kernel)
private theorem pc1212 : Nat.Prime 673908128127408723739 :=
  lower_lucas _ 70 2 [2, 3, 7, 127, 271, 1673053, 5686861]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc30 (prCons pc57 (prCons pc765 (prCons pc816 prNil))))))) (by decide +kernel)
private theorem pc1213 : Nat.Prime 937980755926263524599 :=
  lower_lucas _ 70 6 [2, 3, 5779, 7507, 3603492044161]
    (prCons pc0 (prCons pc1 (prCons pc361 (prCons pc390 (prCons pc1092 prNil))))) (by decide +kernel)
private theorem pc1214 : Nat.Prime 1314723821938633304971 :=
  lower_lucas _ 71 2 [2, 3, 5, 6478499, 6764549535001]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc821 (prCons pc1100 prNil))))) (by decide +kernel)
private theorem pc1215 : Nat.Prime 1411906821982350000917 :=
  lower_lucas _ 71 2 [2, 7, 71, 710214699186292757]
    (prCons pc0 (prCons pc3 (prCons pc19 (prCons pc1173 prNil)))) (by decide +kernel)
private theorem pc1216 : Nat.Prime 1666568266522467746621 :=
  lower_lucas _ 71 2 [2, 5, 7, 13, 41, 4547, 4911825270683]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc5 (prCons pc12 (prCons pc339 (prCons pc1098 prNil))))))) (by decide +kernel)
private theorem pc1217 : Nat.Prime 3333334333334333333333 :=
  lower_lucas _ 72 2 [2, 47, 1097, 1181, 13685620758527]
    (prCons pc0 (prCons pc14 (prCons pc168 (prCons pc175 (prCons pc1106 prNil))))) (by decide +kernel)
private theorem pc1218 : Nat.Prime 4027898605962099166003 :=
  lower_lucas _ 72 2 [2, 3, 227, 2766943, 356270574949]
    (prCons pc0 (prCons pc1 (prCons pc48 (prCons pc785 (prCons pc1068 prNil))))) (by decide +kernel)
private theorem pc1219 : Nat.Prime 4333433323333333333333 :=
  lower_lucas _ 72 5 [2, 3, 241, 433, 3460556415350887]
    (prCons pc0 (prCons pc1 (prCons pc52 (prCons pc83 (prCons pc1148 prNil))))) (by decide +kernel)
private theorem pc1220 : Nat.Prime 7917449356513783483213 :=
  lower_lucas _ 73 2 [2, 3, 101, 3097541, 2108946733561]
    (prCons pc0 (prCons pc1 (prCons pc25 (prCons pc790 (prCons pc1088 prNil))))) (by decide +kernel)
private theorem pc1221 : Nat.Prime 8333583333333333335833 :=
  lower_lucas _ 73 5 [2, 3, 11, 13, 20067770842564231]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc1157 prNil))))) (by decide +kernel)
private theorem pc1222 : Nat.Prime 13282268757876242041501 :=
  lower_lucas _ 74 2 [2, 3, 5, 11, 19, 29, 85889, 5669932903]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc7 (prCons pc9 (prCons pc607 (prCons pc1014 prNil)))))))) (by decide +kernel)
private theorem pc1223 : Nat.Prime 23067460365240269328781 :=
  lower_lucas _ 75 2 [2, 3, 5, 259520633, 1481414669461]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc953 (prCons pc1082 prNil))))) (by decide +kernel)
private theorem pc1224 : Nat.Prime 33334333333333333343333 :=
  lower_lucas _ 75 2 [2, 8333583333333333335833]
    (prCons pc0 (prCons pc1221 prNil)) (by decide +kernel)
private theorem pc1225 : Nat.Prime 34850287512393416617093 :=
  lower_lucas _ 75 5 [2, 3, 7, 11, 43, 20398464779366767]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc13 (prCons pc1158 prNil)))))) (by decide +kernel)
private theorem pc1226 : Nat.Prime 37165864349421250829101 :=
  lower_lucas _ 75 10 [2, 3, 5, 11, 13, 53, 997, 1531861, 3567593]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc5 (prCons pc15 (prCons pc156 (prCons pc759 (prCons pc796 prNil))))))))) (by decide +kernel)
private theorem pc1227 : Nat.Prime 40777308364693680298543 :=
  lower_lucas _ 76 3 [2, 3, 23, 337, 1009, 19051, 45614259073]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc67 (prCons pc157 (prCons pc482 (prCons pc1050 prNil))))))) (by decide +kernel)
private theorem pc1228 : Nat.Prime 43233333333333333433333 :=
  lower_lucas _ 76 2 [2, 3, 17, 211928104575163399183]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1205 prNil)))) (by decide +kernel)
private theorem pc1229 : Nat.Prime 44481203416470709575319 :=
  lower_lucas _ 76 3 [2, 3, 1123, 341309959, 19341785429]
    (prCons pc0 (prCons pc1 (prCons pc171 (prCons pc960 (prCons pc1035 prNil))))) (by decide +kernel)
private theorem pc1230 : Nat.Prime 45332199570357395310497 :=
  lower_lucas _ 76 3 [2, 7, 202375890939095514779]
    (prCons pc0 (prCons pc3 (prCons pc1204 prNil))) (by decide +kernel)
private theorem pc1231 : Nat.Prime 153823837882695084828931 :=
  lower_lucas _ 78 2 [2, 3, 5, 53, 601, 5129177, 31383715651]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 (prCons pc105 (prCons pc812 (prCons pc1040 prNil))))))) (by decide +kernel)
private theorem pc1232 : Nat.Prime 165728255367499629150667 :=
  lower_lucas _ 78 5 [2, 3, 282917, 1665197, 58630101239]
    (prCons pc0 (prCons pc1 (prCons pc677 (prCons pc764 (prCons pc1053 prNil))))) (by decide +kernel)
private theorem pc1233 : Nat.Prime 167104720676149247964337 :=
  lower_lucas _ 78 5 [2, 3, 7, 13, 38256575246371164827]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc1192 prNil))))) (by decide +kernel)
private theorem pc1234 : Nat.Prime 176767676775252525260101 :=
  lower_lucas _ 78 2 [2, 3, 5, 11, 53, 1010678540739008149]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc4 (prCons pc15 (prCons pc1175 prNil)))))) (by decide +kernel)
private theorem pc1235 : Nat.Prime 249558138662468723686939 :=
  lower_lucas _ 78 3 [2, 3, 149, 279147806110143986227]
    (prCons pc0 (prCons pc1 (prCons pc34 (prCons pc1207 prNil)))) (by decide +kernel)
private theorem pc1236 : Nat.Prime 269962026532612541636401 :=
  lower_lucas _ 78 11 [2, 3, 5, 16193, 25122221, 184337983]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc470 (prCons pc883 (prCons pc942 prNil)))))) (by decide +kernel)
private theorem pc1237 : Nat.Prime 433334333333333333233333 :=
  lower_lucas _ 79 5 [2, 3, 7, 11, 13, 37, 325001075001075001]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc11 (prCons pc1168 prNil))))))) (by decide +kernel)
private theorem pc1238 : Nat.Prime 649517739629465833775767 :=
  lower_lucas _ 80 3 [2, 3, 13, 347, 57809, 122653, 376054507]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc68 (prCons pc575 (prCons pc632 (prCons pc965 prNil))))))) (by decide +kernel)
private theorem pc1239 : Nat.Prime 668418882704596991857349 :=
  lower_lucas _ 80 2 [2, 167104720676149247964337]
    (prCons pc0 (prCons pc1233 prNil)) (by decide +kernel)
private theorem pc1240 : Nat.Prime 710220222908245282882661 :=
  lower_lucas _ 80 2 [2, 5, 11, 625007, 5165180134769729]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc717 (prCons pc1151 prNil))))) (by decide +kernel)
private theorem pc1241 : Nat.Prime 824399338600981142324443 :=
  lower_lucas _ 80 2 [2, 3, 13, 317, 34429, 107601134817947]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc65 (prCons pc537 (prCons pc1121 prNil)))))) (by decide +kernel)
private theorem pc1242 : Nat.Prime 962563420570655618737271 :=
  lower_lucas _ 80 7 [2, 5, 1009, 1201, 1973431, 40250681113]
    (prCons pc0 (prCons pc2 (prCons pc157 (prCons pc178 (prCons pc774 (prCons pc1048 prNil)))))) (by decide +kernel)
private theorem pc1243 : Nat.Prime 1863301395282682519421989 :=
  lower_lucas _ 81 2 [2, 3, 17, 31, 1399, 210607354770291163]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc10 (prCons pc192 (prCons pc1166 prNil)))))) (by decide +kernel)
private theorem pc1244 : Nat.Prime 2205064821017968942368311 :=
  lower_lucas _ 81 37 [2, 5, 13, 67, 9337, 217397, 9593983073]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc18 (prCons pc422 (prCons pc666 (prCons pc1028 prNil))))))) (by decide +kernel)
private theorem pc1245 : Nat.Prime 2233333343333333333333333 :=
  lower_lucas _ 81 2 [2, 7, 13, 19, 113, 2543, 1123760497460203]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc7 (prCons pc29 (prCons pc266 (prCons pc1136 prNil))))))) (by decide +kernel)
private theorem pc1246 : Nat.Prime 2343433333333333333333333 :=
  lower_lucas _ 81 6 [2, 3, 7, 13, 37, 79, 223, 3292276380770449]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc5 (prCons pc11 (prCons pc21 (prCons pc47 (prCons pc1147 prNil)))))))) (by decide +kernel)
private theorem pc1247 : Nat.Prime 2346169010960150126494453 :=
  lower_lucas _ 81 2 [2, 3, 59, 109, 1777, 5702835652431611]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc28 (prCons pc223 (prCons pc1152 prNil)))))) (by decide +kernel)
private theorem pc1248 : Nat.Prime 3159730506386515929910037 :=
  lower_lucas _ 82 2 [2, 43, 481090721, 38185160091503]
    (prCons pc0 (prCons pc13 (prCons pc974 (prCons pc1113 prNil)))) (by decide +kernel)
private theorem pc1249 : Nat.Prime 3333333333333333343433333 :=
  lower_lucas _ 82 2 [2, 11, 569, 133141609415774618287]
    (prCons pc0 (prCons pc4 (prCons pc100 (prCons pc1201 prNil)))) (by decide +kernel)
private theorem pc1250 : Nat.Prime 4144067852457387516948313 :=
  lower_lucas _ 82 5 [2, 3, 13, 13282268757876242041501]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc1222 prNil)))) (by decide +kernel)
private theorem pc1251 : Nat.Prime 4385571993231707597833919 :=
  lower_lucas _ 82 11 [2, 59, 37165864349421250829101]
    (prCons pc0 (prCons pc16 (prCons pc1226 prNil))) (by decide +kernel)
private theorem pc1252 : Nat.Prime 6217009190143056341692273 :=
  lower_lucas _ 83 5 [2, 3, 227, 190192400579511023669]
    (prCons pc0 (prCons pc1 (prCons pc48 (prCons pc1203 prNil)))) (by decide +kernel)
private theorem pc1253 : Nat.Prime 8771143986463415195667839 :=
  lower_lucas _ 83 13 [2, 4385571993231707597833919]
    (prCons pc0 (prCons pc1251 prNil)) (by decide +kernel)
private theorem pc1254 : Nat.Prime 15925015993266000091000091 :=
  lower_lucas _ 84 6 [2, 5, 11, 193, 229, 353, 843581428422269]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc43 (prCons pc49 (prCons pc70 (prCons pc1134 prNil))))))) (by decide +kernel)
private theorem pc1255 : Nat.Prime 16906588431922344162720389 :=
  lower_lucas _ 84 3 [2, 13, 37, 66603079, 131933962462903]
    (prCons pc0 (prCons pc5 (prCons pc11 (prCons pc914 (prCons pc1122 prNil))))) (by decide +kernel)
private theorem pc1256 : Nat.Prime 23333333334333333334333333 :=
  lower_lucas _ 85 2 [2, 3, 11, 176767676775252525260101]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc1234 prNil)))) (by decide +kernel)
private theorem pc1257 : Nat.Prime 66642283558626287309186561 :=
  lower_lucas _ 86 3 [2, 5, 14340331, 1815309703457221]
    (prCons pc0 (prCons pc2 (prCons pc862 (prCons pc1139 prNil)))) (by decide +kernel)
private theorem pc1258 : Nat.Prime 85707052844772493565587183 :=
  lower_lucas _ 87 10 [2, 3, 13, 31, 727, 589109, 82761851240293]
    (prCons pc0 (prCons pc1 (prCons pc5 (prCons pc10 (prCons pc122 (prCons pc713 (prCons pc1119 prNil))))))) (by decide +kernel)
private theorem pc1259 : Nat.Prime 86696531245845144501637387 :=
  lower_lucas _ 87 5 [2, 3, 11, 59, 308506559, 72167452095841]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc16 (prCons pc956 (prCons pc1118 prNil)))))) (by decide +kernel)
private theorem pc1260 : Nat.Prime 112756675776377122800883619 :=
  lower_lucas _ 87 2 [2, 33829, 1666568266522467746621]
    (prCons pc0 (prCons pc536 (prCons pc1216 prNil))) (by decide +kernel)
private theorem pc1261 : Nat.Prime 136714018903114074426835283 :=
  lower_lucas _ 87 2 [2, 31, 2205064821017968942368311]
    (prCons pc0 (prCons pc10 (prCons pc1244 prNil))) (by decide +kernel)
private theorem pc1262 : Nat.Prime 148393212143150045995477481 :=
  lower_lucas _ 87 3 [2, 5, 1364431, 49975969, 54405304183]
    (prCons pc0 (prCons pc2 (prCons pc751 (prCons pc905 (prCons pc1052 prNil))))) (by decide +kernel)
private theorem pc1263 : Nat.Prime 222403018571361197778658123 :=
  lower_lucas _ 88 2 [2, 3, 37, 199, 311, 659, 683, 100519, 119261071]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc45 (prCons pc63 (prCons pc113 (prCons pc117 (prCons pc615 (prCons pc930 prNil))))))))) (by decide +kernel)
private theorem pc1264 : Nat.Prime 234333333233333333333333333 :=
  lower_lucas _ 88 2 [2, 41, 34850287512393416617093]
    (prCons pc0 (prCons pc12 (prCons pc1225 prNil))) (by decide +kernel)
private theorem pc1265 : Nat.Prime 369922746302118454111316341 :=
  lower_lucas _ 89 7 [2, 3, 5, 3821, 741438193, 2176245042863]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc317 (prCons pc981 (prCons pc1089 prNil)))))) (by decide +kernel)
private theorem pc1266 : Nat.Prime 433333333332343333333333333 :=
  lower_lucas _ 89 2 [2, 3, 43, 661, 141165453294978679673]
    (prCons pc0 (prCons pc1 (prCons pc13 (prCons pc114 (prCons pc1202 prNil))))) (by decide +kernel)
private theorem pc1267 : Nat.Prime 433333333333343333333333333 :=
  lower_lucas _ 89 2 [2, 13, 571777, 7771909, 1875272415637]
    (prCons pc0 (prCons pc5 (prCons pc710 (prCons pc832 (prCons pc1084 prNil))))) (by decide +kernel)
private theorem pc1268 : Nat.Prime 485624121802818384273906283 :=
  lower_lucas _ 89 5 [2, 3, 11, 47, 61, 2521, 473922487, 2148070153]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc14 (prCons pc17 (prCons pc264 (prCons pc973 (prCons pc1004 prNil)))))))) (by decide +kernel)
private theorem pc1269 : Nat.Prime 497572164756825383422090259 :=
  lower_lucas _ 89 2 [2, 2437, 2837, 14929, 46649, 51669964121]
    (prCons pc0 (prCons pc262 (prCons pc279 (prCons pc465 (prCons pc558 (prCons pc1051 prNil)))))) (by decide +kernel)
private theorem pc1270 : Nat.Prime 694903111640061777456327691 :=
  lower_lucas _ 90 2 [2, 3, 5, 9381863, 2468959209345598621]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc841 (prCons pc1181 prNil))))) (by decide +kernel)
private theorem pc1271 : Nat.Prime 771170067932545058365397773 :=
  lower_lucas _ 90 5 [2, 3, 211, 4373, 7738637017510520503]
    (prCons pc0 (prCons pc1 (prCons pc46 (prCons pc332 (prCons pc1186 prNil))))) (by decide +kernel)
private theorem pc1272 : Nat.Prime 1002803102280248967141101183 :=
  lower_lucas _ 90 5 [2, 7, 19, 73771, 51103231279741064537]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc597 (prCons pc1195 prNil))))) (by decide +kernel)
private theorem pc1273 : Nat.Prime 1552461523085879716258318631 :=
  lower_lucas _ 91 14 [2, 5, 13, 43, 1367, 29581, 59141, 60779, 1910669]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc13 (prCons pc190 (prCons pc517 (prCons pc577 (prCons pc579 (prCons pc769 prNil))))))))) (by decide +kernel)
private theorem pc1274 : Nat.Prime 1885876831750682182532682097 :=
  lower_lucas _ 91 5 [2, 3, 931873, 421462229, 33345362627]
    (prCons pc0 (prCons pc1 (prCons pc732 (prCons pc967 (prCons pc1042 prNil))))) (by decide +kernel)
private theorem pc1275 : Nat.Prime 2388752388752398989898989899 :=
  lower_lucas _ 91 2 [2, 641, 1863301395282682519421989]
    (prCons pc0 (prCons pc110 (prCons pc1243 prNil))) (by decide +kernel)
private theorem pc1276 : Nat.Prime 2678190127500797825351534899 :=
  lower_lucas _ 92 2 [2, 3, 353, 2113, 598433575572414891347]
    (prCons pc0 (prCons pc1 (prCons pc70 (prCons pc239 (prCons pc1210 prNil))))) (by decide +kernel)
private theorem pc1277 : Nat.Prime 3433333333333433333333333333 :=
  lower_lucas _ 92 3 [2, 23, 283, 255195217, 516736544587961]
    (prCons pc0 (prCons pc8 (prCons pc60 (prCons pc952 (prCons pc1130 prNil))))) (by decide +kernel)
private theorem pc1278 : Nat.Prime 3831136506306403782749355487 :=
  lower_lucas _ 92 7 [2, 3, 7, 593, 153823837882695084828931]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc103 (prCons pc1231 prNil))))) (by decide +kernel)
private theorem pc1279 : Nat.Prime 4069474631113154541643243367 :=
  lower_lucas _ 92 5 [2, 491, 4144067852457387516948313]
    (prCons pc0 (prCons pc92 (prCons pc1250 prNil))) (by decide +kernel)
private theorem pc1280 : Nat.Prime 4323333333333333343333333333 :=
  lower_lucas _ 92 2 [2, 3, 7, 11, 668418882704596991857349]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc1239 prNil))))) (by decide +kernel)
private theorem pc1281 : Nat.Prime 4961293734160593403238879237 :=
  lower_lucas _ 93 2 [2, 11, 112756675776377122800883619]
    (prCons pc0 (prCons pc4 (prCons pc1260 prNil))) (by decide +kernel)
private theorem pc1282 : Nat.Prime 6110842797426853642172228347 :=
  lower_lucas _ 93 2 [2, 3, 67, 6133, 241489, 10263718698856529]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc367 (prCons pc671 (prCons pc1154 prNil)))))) (by decide +kernel)
private theorem pc1283 : Nat.Prime 6864191068616754866441174611 :=
  lower_lucas _ 93 15 [2, 3, 5, 13, 19, 7917449356513783483213]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc7 (prCons pc1220 prNil)))))) (by decide +kernel)
private theorem pc1284 : Nat.Prime 15287868456081359104039209203 :=
  lower_lucas _ 94 2 [2, 11, 694903111640061777456327691]
    (prCons pc0 (prCons pc4 (prCons pc1270 prNil))) (by decide +kernel)
private theorem pc1285 : Nat.Prime 19869794219227882580658049891 :=
  lower_lucas _ 95 7 [2, 3, 5, 29, 31, 102911, 7158971353620930667]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc9 (prCons pc10 (prCons pc618 (prCons pc1185 prNil))))))) (by decide +kernel)
private theorem pc1286 : Nat.Prime 33433333333333433333333333333 :=
  lower_lucas _ 95 2 [2, 101, 251, 9643, 34191048965006097481]
    (prCons pc0 (prCons pc25 (prCons pc53 (prCons pc427 (prCons pc1190 prNil))))) (by decide +kernel)
private theorem pc1287 : Nat.Prime 38712618938377157663076327113 :=
  lower_lucas _ 95 3 [2, 7, 19, 4373, 116143891, 538621189807]
    (prCons pc0 (prCons pc3 (prCons pc7 (prCons pc332 (prCons pc929 (prCons pc1071 prNil)))))) (by decide +kernel)
private theorem pc1288 : Nat.Prime 42973396520566864333333459799 :=
  lower_lucas _ 96 17 [2, 883, 38707, 628665270213075729779]
    (prCons pc0 (prCons pc143 (prCons pc545 (prCons pc1211 prNil)))) (by decide +kernel)
private theorem pc1289 : Nat.Prime 43433333333333333333333323333 :=
  lower_lucas _ 96 2 [2, 3, 7, 41, 157, 569, 709, 2333, 12192396719479]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc12 (prCons pc36 (prCons pc100 (prCons pc120 (prCons pc253 (prCons pc1104 prNil))))))))) (by decide +kernel)
private theorem pc1290 : Nat.Prime 58575273643821383019671853751 :=
  lower_lucas _ 96 26 [2, 3, 5, 727, 14303, 7274411, 206501720371]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc122 (prCons pc461 (prCons pc828 (prCons pc1060 prNil))))))) (by decide +kernel)
private theorem pc1291 : Nat.Prime 67043161884509095000831165067 :=
  lower_lucas _ 96 2 [2, 103, 3159730506386515929910037]
    (prCons pc0 (prCons pc26 (prCons pc1248 prNil))) (by decide +kernel)
private theorem pc1292 : Nat.Prime 93404346072709278477584709553 :=
  lower_lucas _ 97 5 [2, 3, 313, 6217009190143056341692273]
    (prCons pc0 (prCons pc1 (prCons pc64 (prCons pc1252 prNil)))) (by decide +kernel)
private theorem pc1293 : Nat.Prime 96678117472887471494187814883 :=
  lower_lucas _ 97 2 [2, 19, 3917, 649517739629465833775767]
    (prCons pc0 (prCons pc7 (prCons pc321 (prCons pc1238 prNil)))) (by decide +kernel)
private theorem pc1294 : Nat.Prime 233333334333333433333333333333 :=
  lower_lucas _ 98 2 [2, 3, 11, 37, 15925015993266000091000091]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc11 (prCons pc1254 prNil))))) (by decide +kernel)
private theorem pc1295 : Nat.Prime 236167341430489203778677462889 :=
  lower_lucas _ 98 13 [2, 3, 89, 271, 45332199570357395310497]
    (prCons pc0 (prCons pc1 (prCons pc23 (prCons pc57 (prCons pc1230 prNil))))) (by decide +kernel)
private theorem pc1296 : Nat.Prime 332010811072216433594749499923 :=
  lower_lucas _ 99 2 [2, 3, 7, 29, 41, 233, 14447, 55449197, 35619861427]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc9 (prCons pc12 (prCons pc50 (prCons pc462 (prCons pc910 (prCons pc1045 prNil))))))))) (by decide +kernel)
private theorem pc1297 : Nat.Prime 362267126072991258393935715641 :=
  lower_lucas _ 99 6 [2, 5, 2269, 99131, 40264744845242759669]
    (prCons pc0 (prCons pc2 (prCons pc247 (prCons pc614 (prCons pc1193 prNil))))) (by decide +kernel)
private theorem pc1298 : Nat.Prime 433333333333333343333333333333 :=
  lower_lucas _ 99 2 [2, 7, 13, 42641, 156548479, 178338241698017]
    (prCons pc0 (prCons pc3 (prCons pc5 (prCons pc551 (prCons pc939 (prCons pc1124 prNil)))))) (by decide +kernel)
private theorem pc1299 : Nat.Prime 450100736266208552306856813617 :=
  lower_lucas _ 99 3 [2, 398461649, 70599758062633612499]
    (prCons pc0 (prCons pc966 (prCons pc1197 prNil))) (by decide +kernel)
private theorem pc1300 : Nat.Prime 1358356324421378963496753604153 :=
  lower_lucas _ 101 5 [2, 3, 17, 369922746302118454111316341]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc1265 prNil)))) (by decide +kernel)
private theorem pc1301 : Nat.Prime 2433333333334333333333333333333 :=
  lower_lucas _ 101 2 [2, 3, 7, 103, 55009, 3809539, 1342081594975741]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc26 (prCons pc571 (prCons pc798 (prCons pc1138 prNil))))))) (by decide +kernel)
private theorem pc1302 : Nat.Prime 4333333343333333333333333333333 :=
  lower_lucas _ 102 2 [2, 7, 43, 14197, 48673, 5208478960376427493]
    (prCons pc0 (prCons pc3 (prCons pc13 (prCons pc460 (prCons pc559 (prCons pc1184 prNil)))))) (by decide +kernel)
private theorem pc1303 : Nat.Prime 4903431372549019607843137255049 :=
  lower_lucas _ 102 6 [2, 7, 11, 31, 281, 617, 733, 2579, 783449296041917]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc10 (prCons pc59 (prCons pc107 (prCons pc123 (prCons pc267 (prCons pc1133 prNil))))))))) (by decide +kernel)
private theorem pc1304 : Nat.Prime 6146822129700691565455465715309 :=
  lower_lucas _ 103 2 [2, 83, 360919301, 51298238791198024069]
    (prCons pc0 (prCons pc22 (prCons pc963 (prCons pc1196 prNil)))) (by decide +kernel)
private theorem pc1305 : Nat.Prime 6996229224605014479653080739053 :=
  lower_lucas _ 103 2 [2, 3, 2834759, 1862197741, 12271519349651]
    (prCons pc0 (prCons pc1 (prCons pc787 (prCons pc1001 (prCons pc1105 prNil))))) (by decide +kernel)
private theorem pc1306 : Nat.Prime 7964928303951041640651998069309 :=
  lower_lucas _ 103 2 [2, 11, 1526351, 27171446173, 4364776645759]
    (prCons pc0 (prCons pc4 (prCons pc757 (prCons pc1039 (prCons pc1096 prNil))))) (by decide +kernel)
private theorem pc1307 : Nat.Prime 11711551514473163875581393416263 :=
  lower_lucas _ 104 5 [2, 3, 173, 421, 6287, 1665292393, 853256824253]
    (prCons pc0 (prCons pc1 (prCons pc39 (prCons pc81 (prCons pc371 (prCons pc997 (prCons pc1072 prNil))))))) (by decide +kernel)
private theorem pc1308 : Nat.Prime 12765441590096988259315977539561 :=
  lower_lucas _ 104 3 [2, 5, 3371, 20717, 172633, 26470760285550319]
    (prCons pc0 (prCons pc2 (prCons pc302 (prCons pc488 (prCons pc651 (prCons pc1160 prNil)))))) (by decide +kernel)
private theorem pc1309 : Nat.Prime 14369311096250596882136762475049 :=
  lower_lucas _ 104 11 [2, 3, 7, 19, 2423, 145121, 12802340924053548493]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc261 (prCons pc641 (prCons pc1187 prNil))))))) (by decide +kernel)
private theorem pc1310 : Nat.Prime 18498215525987645594553310028497 :=
  lower_lucas _ 104 10 [2, 3, 7, 19, 1229, 447323, 299237317, 5871199507]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc7 (prCons pc179 (prCons pc700 (prCons pc955 (prCons pc1015 prNil)))))))) (by decide +kernel)
private theorem pc1311 : Nat.Prime 23333333333333433333333333333433 :=
  lower_lucas _ 105 19 [2, 3, 11, 37, 2388752388752398989898989899]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc11 (prCons pc1275 prNil))))) (by decide +kernel)
private theorem pc1312 : Nat.Prime 30043769671694072469706643577863 :=
  lower_lucas _ 105 5 [2, 29, 89, 23837701, 101788889, 2398676505859]
    (prCons pc0 (prCons pc9 (prCons pc23 (prCons pc881 (prCons pc924 (prCons pc1090 prNil)))))) (by decide +kernel)
private theorem pc1313 : Nat.Prime 46620430415183091452412464372873 :=
  lower_lucas _ 106 3 [2, 1097, 4229, 6454633, 206929451, 940476871]
    (prCons pc0 (prCons pc168 (prCons pc328 (prCons pc820 (prCons pc946 (prCons pc988 prNil)))))) (by decide +kernel)
private theorem pc1314 : Nat.Prime 129929647732178626111610797899847 :=
  lower_lucas _ 107 5 [2, 3, 17, 19, 67043161884509095000831165067]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc7 (prCons pc1291 prNil))))) (by decide +kernel)
private theorem pc1315 : Nat.Prime 207983283286035583615858493726017 :=
  lower_lucas _ 108 7 [2, 3, 17, 29, 2377, 117881, 2613882336740442401]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc9 (prCons pc257 (prCons pc627 (prCons pc1182 prNil))))))) (by decide +kernel)
private theorem pc1316 : Nat.Prime 233333333333323333333333333334333 :=
  lower_lucas _ 108 2 [2, 13, 19, 236167341430489203778677462889]
    (prCons pc0 (prCons pc5 (prCons pc7 (prCons pc1295 prNil)))) (by decide +kernel)
private theorem pc1317 : Nat.Prime 311907296782151724505296717704863 :=
  lower_lucas _ 108 7 [2, 3, 1973, 215381, 40777308364693680298543]
    (prCons pc0 (prCons pc1 (prCons pc232 (prCons pc665 (prCons pc1227 prNil))))) (by decide +kernel)
private theorem pc1318 : Nat.Prime 333433333333333333333333333343333 :=
  lower_lucas _ 109 2 [2, 17, 4903431372549019607843137255049]
    (prCons pc0 (prCons pc6 (prCons pc1303 prNil))) (by decide +kernel)
private theorem pc1319 : Nat.Prime 431079332887517906464102874251471 :=
  lower_lucas _ 109 3 [2, 3, 5, 14369311096250596882136762475049]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc1309 prNil)))) (by decide +kernel)
private theorem pc1320 : Nat.Prime 443333333333333233333333333333333 :=
  lower_lucas _ 109 2 [2, 3, 5323, 771170067932545058365397773]
    (prCons pc0 (prCons pc1 (prCons pc356 (prCons pc1271 prNil)))) (by decide +kernel)
private theorem pc1321 : Nat.Prime 465432178350967596194616394807237 :=
  lower_lucas _ 109 2 [2, 3, 23, 317, 32099, 165728255367499629150667]
    (prCons pc0 (prCons pc1 (prCons pc8 (prCons pc65 (prCons pc528 (prCons pc1232 prNil)))))) (by decide +kernel)
private theorem pc1322 : Nat.Prime 530182796221314893674125976818373 :=
  lower_lucas _ 109 2 [2, 3, 457, 96678117472887471494187814883]
    (prCons pc0 (prCons pc1 (prCons pc87 (prCons pc1293 prNil)))) (by decide +kernel)
private theorem pc1323 : Nat.Prime 732476881902186161821219292314627 :=
  lower_lucas _ 110 5 [2, 3, 1307, 93404346072709278477584709553]
    (prCons pc0 (prCons pc1 (prCons pc187 (prCons pc1292 prNil)))) (by decide +kernel)
private theorem pc1324 : Nat.Prime 1294609554014971997369128161611593 :=
  lower_lucas _ 110 11 [2, 3, 7, 89, 6607, 12055372157, 4071395847037]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc23 (prCons pc378 (prCons pc1030 (prCons pc1093 prNil))))))) (by decide +kernel)
private theorem pc1325 : Nat.Prime 1595373994168764123333290774036539 :=
  lower_lucas _ 111 3 [2, 3, 59, 263, 18268781, 937980755926263524599]
    (prCons pc0 (prCons pc1 (prCons pc16 (prCons pc55 (prCons pc873 (prCons pc1213 prNil)))))) (by decide +kernel)
private theorem pc1326 : Nat.Prime 1641104516913742424480634655853981 :=
  lower_lucas _ 111 10 [2, 5, 7, 67, 1026947, 4338337, 39270107226610789]
    (prCons pc0 (prCons pc2 (prCons pc3 (prCons pc18 (prCons pc735 (prCons pc806 (prCons pc1162 prNil))))))) (by decide +kernel)
private theorem pc1327 : Nat.Prime 2150428349170156820174298107503367 :=
  lower_lucas _ 111 5 [2, 53, 1021, 19869794219227882580658049891]
    (prCons pc0 (prCons pc15 (prCons pc159 (prCons pc1285 prNil)))) (by decide +kernel)
private theorem pc1328 : Nat.Prime 3070703777313949168695849464730503 :=
  lower_lucas _ 112 5 [2, 83, 18498215525987645594553310028497]
    (prCons pc0 (prCons pc22 (prCons pc1310 prNil))) (by decide +kernel)
private theorem pc1329 : Nat.Prime 3307630407688503141922119312066973 :=
  lower_lucas _ 112 5 [2, 3, 29, 101, 359, 971, 269962026532612541636401]
    (prCons pc0 (prCons pc1 (prCons pc9 (prCons pc25 (prCons pc71 (prCons pc152 (prCons pc1236 prNil))))))) (by decide +kernel)
private theorem pc1330 : Nat.Prime 3333333333333333343334333333333333 :=
  lower_lucas _ 112 2 [2, 107, 1571, 2113, 2346169010960150126494453]
    (prCons pc0 (prCons pc27 (prCons pc210 (prCons pc239 (prCons pc1247 prNil))))) (by decide +kernel)
private theorem pc1331 : Nat.Prime 4233333333333334333333333333333333 :=
  lower_lucas _ 112 2 [2, 3, 283, 661, 1885876831750682182532682097]
    (prCons pc0 (prCons pc1 (prCons pc60 (prCons pc114 (prCons pc1274 prNil))))) (by decide +kernel)
private theorem pc1332 : Nat.Prime 13230521630754012567688477248267893 :=
  lower_lucas _ 114 2 [2, 3307630407688503141922119312066973]
    (prCons pc0 (prCons pc1329 prNil)) (by decide +kernel)
private theorem pc1333 : Nat.Prime 31619800058908120657693140669126947 :=
  lower_lucas _ 115 6 [2, 23, 239, 419, 6864191068616754866441174611]
    (prCons pc0 (prCons pc8 (prCons pc51 (prCons pc80 (prCons pc1283 prNil))))) (by decide +kernel)
private theorem pc1334 : Nat.Prime 33343333433333333333333333333333333 :=
  lower_lucas _ 115 2 [2, 653, 12765441590096988259315977539561]
    (prCons pc0 (prCons pc112 (prCons pc1308 prNil))) (by decide +kernel)
private theorem pc1335 : Nat.Prime 42333433333333333333333333333333333 :=
  lower_lucas _ 116 2 [2, 3, 23773231, 148393212143150045995477481]
    (prCons pc0 (prCons pc1 (prCons pc880 (prCons pc1262 prNil)))) (by decide +kernel)
private theorem pc1336 : Nat.Prime 67128039391632608628594242835149687 :=
  lower_lucas _ 116 5 [2, 11, 19, 151, 4937, 608887, 32163123601344118153]
    (prCons pc0 (prCons pc4 (prCons pc7 (prCons pc35 (prCons pc348 (prCons pc716 (prCons pc1189 prNil))))))) (by decide +kernel)
private theorem pc1337 : Nat.Prime 333433333334333333333333333333333333 :=
  lower_lucas _ 119 2 [2, 17, 8633413, 10418215427537, 54516033650929]
    (prCons pc0 (prCons pc6 (prCons pc838 (prCons pc1103 (prCons pc1116 prNil))))) (by decide +kernel)
private theorem pc1338 : Nat.Prime 443333333333333333333323333333333333 :=
  lower_lucas _ 119 2 [2, 3, 11, 38351, 315562339, 92506732508544689603]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc543 (prCons pc957 (prCons pc1199 prNil)))))) (by decide +kernel)
private theorem pc1339 : Nat.Prime 572710824132667063953374745311779319 :=
  lower_lucas _ 119 7 [2, 7, 15274463, 2678190127500797825351534899]
    (prCons pc0 (prCons pc3 (prCons pc865 (prCons pc1276 prNil)))) (by decide +kernel)
private theorem pc1340 : Nat.Prime 1322875679996629877879309556505286147 :=
  lower_lucas _ 120 2 [2, 133319629, 4961293734160593403238879237]
    (prCons pc0 (prCons pc936 (prCons pc1281 prNil))) (by decide +kernel)
private theorem pc1341 : Nat.Prime 1896453138298879226725071206146166813 :=
  lower_lucas _ 121 2 [2, 41, 89, 129929647732178626111610797899847]
    (prCons pc0 (prCons pc12 (prCons pc23 (prCons pc1314 prNil)))) (by decide +kernel)
private theorem pc1342 : Nat.Prime 3433333333333333333333333333333343333 :=
  lower_lucas _ 122 2 [2, 49459, 4308559729, 4027898605962099166003]
    (prCons pc0 (prCons pc562 (prCons pc1011 (prCons pc1218 prNil)))) (by decide +kernel)
private theorem pc1343 : Nat.Prime 4333333233333333333334333333333333333 :=
  lower_lucas _ 122 2 [2, 3, 17, 29, 732476881902186161821219292314627]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc9 (prCons pc1323 prNil))))) (by decide +kernel)
private theorem pc1344 : Nat.Prime 4558089520502062599695918935123461431 :=
  lower_lucas _ 122 7 [2, 5, 89, 643, 7964928303951041640651998069309]
    (prCons pc0 (prCons pc2 (prCons pc23 (prCons pc111 (prCons pc1306 prNil))))) (by decide +kernel)
private theorem pc1345 : Nat.Prime 6184846990507301329511919060093099673 :=
  lower_lucas _ 123 5 [2, 3, 4109071, 251113231, 83249804445856514651]
    (prCons pc0 (prCons pc1 (prCons pc801 (prCons pc951 (prCons pc1198 prNil))))) (by decide +kernel)
private theorem pc1346 : Nat.Prime 12119961794726679029218999368841339351 :=
  lower_lucas _ 124 3 [2, 3, 5, 53, 71, 331, 1279, 16906588431922344162720389]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc15 (prCons pc19 (prCons pc66 (prCons pc183 (prCons pc1255 prNil)))))))) (by decide +kernel)
private theorem pc1347 : Nat.Prime 22802889264609892822858299910755759601 :=
  lower_lucas _ 125 11 [2, 3, 5, 31, 43, 113, 4069474631113154541643243367]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc10 (prCons pc13 (prCons pc29 (prCons pc1279 prNil))))))) (by decide +kernel)
private theorem pc1348 : Nat.Prime 24333333333333333343333333333333333333 :=
  lower_lucas _ 125 2 [2, 3, 11, 157, 547, 991, 3049, 60678619, 11707763165939839]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc36 (prCons pc98 (prCons pc155 (prCons pc287 (prCons pc913 (prCons pc1156 prNil))))))))) (by decide +kernel)
private theorem pc1349 : Nat.Prime 43333343333333333333333333333333333333 :=
  lower_lucas _ 126 3 [2, 13, 1723, 70607, 781883, 673908128127408723739]
    (prCons pc0 (prCons pc5 (prCons pc221 (prCons pc592 (prCons pc725 (prCons pc1212 prNil)))))) (by decide +kernel)
private theorem pc1350 : Nat.Prime 243333334333333333333333333333333333333 :=
  lower_lucas _ 128 2 [2, 3, 33808661839, 66642283558626287309186561]
    (prCons pc0 (prCons pc1 (prCons pc1043 (prCons pc1257 prNil)))) (by decide +kernel)
private theorem pc1351 : Nat.Prime 255636605952215725231181057861144256353 :=
  lower_lucas _ 128 3 [2, 19, 313, 10037, 162343, 824399338600981142324443]
    (prCons pc0 (prCons pc7 (prCons pc64 (prCons pc429 (prCons pc649 (prCons pc1241 prNil)))))) (by decide +kernel)
private theorem pc1352 : Nat.Prime 433333333433333333333333333333333333333 :=
  lower_lucas _ 129 2 [2, 1849472083, 58575273643821383019671853751]
    (prCons pc0 (prCons pc1000 (prCons pc1290 prNil))) (by decide +kernel)
private theorem pc1353 : Nat.Prime 1026234544753086419753086419753086419753 :=
  lower_lucas _ 130 5 [2, 3, 80651, 530182796221314893674125976818373]
    (prCons pc0 (prCons pc1 (prCons pc605 (prCons pc1322 prNil)))) (by decide +kernel)
private theorem pc1354 : Nat.Prime 2433333333333333333333433333333333333333 :=
  lower_lucas _ 131 5 [2, 3, 11, 53, 31619800058908120657693140669126947]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc15 (prCons pc1333 prNil))))) (by decide +kernel)
private theorem pc1355 : Nat.Prime 3433333334333333333333333333333333333333 :=
  lower_lucas _ 132 2 [2, 19, 23, 617, 41543, 79609, 962563420570655618737271]
    (prCons pc0 (prCons pc7 (prCons pc8 (prCons pc107 (prCons pc548 (prCons pc602 (prCons pc1242 prNil))))))) (by decide +kernel)
private theorem pc1356 : Nat.Prime 7353455026401109892673348533671173796651 :=
  lower_lucas _ 133 2 [2, 3, 5, 13, 86629, 133357176591871, 326420282248666433]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc5 (prCons pc608 (prCons pc1123 (prCons pc1169 prNil))))))) (by decide +kernel)
private theorem pc1357 : Nat.Prime 12314814537037037037037037037037037037037 :=
  lower_lucas _ 134 6 [2, 3, 1026234544753086419753086419753086419753]
    (prCons pc0 (prCons pc1 (prCons pc1353 prNil))) (by decide +kernel)
private theorem pc1358 : Nat.Prime 18672280184995027096475999412008814376723 :=
  lower_lucas _ 134 2 [2, 3, 1123, 8681, 7176621871, 44481203416470709575319]
    (prCons pc0 (prCons pc1 (prCons pc171 (prCons pc415 (prCons pc1020 (prCons pc1229 prNil)))))) (by decide +kernel)
private theorem pc1359 : Nat.Prime 20526810316552450894441912550279181024283 :=
  lower_lucas _ 134 3 [2, 3, 61, 157, 13230521630754012567688477248267893]
    (prCons pc0 (prCons pc1 (prCons pc17 (prCons pc36 (prCons pc1332 prNil))))) (by decide +kernel)
private theorem pc1360 : Nat.Prime 31363842274417212840718157466740286340673 :=
  lower_lucas _ 135 3 [2, 61, 17848829, 450100736266208552306856813617]
    (prCons pc0 (prCons pc17 (prCons pc872 (prCons pc1299 prNil)))) (by decide +kernel)
private theorem pc1361 : Nat.Prime 31488556110726670055367117615998442852157 :=
  lower_lucas _ 135 2 [2, 3, 3271, 7753, 15312673, 72693787, 10328336067880889]
    (prCons pc0 (prCons pc1 (prCons pc298 (prCons pc396 (prCons pc866 (prCons pc915 (prCons pc1155 prNil))))))) (by decide +kernel)
private theorem pc1362 : Nat.Prime 34680671646599468961454561704782069621863 :=
  lower_lucas _ 135 5 [2, 3, 19, 23, 367, 6793, 7823, 6931403, 97843651766207403439]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc8 (prCons pc72 (prCons pc380 (prCons pc399 (prCons pc826 (prCons pc1200 prNil))))))))) (by decide +kernel)
private theorem pc1363 : Nat.Prime 43333333333333333333333433333333333333333 :=
  lower_lucas _ 135 2 [2, 7, 3319633, 46123351, 125902087, 80282374909698739]
    (prCons pc0 (prCons pc3 (prCons pc793 (prCons pc903 (prCons pc932 (prCons pc1164 prNil)))))) (by decide +kernel)
private theorem pc1364 : Nat.Prime 44333333333333333333333333333333332333333 :=
  lower_lucas _ 136 6 [2, 3, 7, 29147, 36391601, 497572164756825383422090259]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc516 (prCons pc896 (prCons pc1269 prNil)))))) (by decide +kernel)
private theorem pc1365 : Nat.Prime 66792748082125881580927793463195418592767 :=
  lower_lucas _ 136 3 [2, 3, 3181, 1343057, 10441147, 249558138662468723686939]
    (prCons pc0 (prCons pc1 (prCons pc291 (prCons pc749 (prCons pc847 (prCons pc1235 prNil)))))) (by decide +kernel)
private theorem pc1366 : Nat.Prime 95007783927026379013783072639513503665681 :=
  lower_lucas _ 137 3 [2, 5, 2861, 108348703, 3831136506306403782749355487]
    (prCons pc0 (prCons pc2 (prCons pc281 (prCons pc926 (prCons pc1278 prNil))))) (by decide +kernel)
private theorem pc1367 : Nat.Prime 123160861899314705366651475301675086145699 :=
  lower_lucas _ 137 3 [2, 3, 20526810316552450894441912550279181024283]
    (prCons pc0 (prCons pc1 (prCons pc1359 prNil))) (by decide +kernel)
private theorem pc1368 : Nat.Prime 267017751609926465213476277680653113012773 :=
  lower_lucas _ 138 2 [2, 3, 11, 113, 131, 317, 431079332887517906464102874251471]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc29 (prCons pc31 (prCons pc65 (prCons pc1319 prNil))))))) (by decide +kernel)
private theorem pc1369 : Nat.Prime 305028882362249633748004997326766812680787 :=
  lower_lucas _ 138 2 [2, 3, 113, 14179019, 8044689721, 1314723821938633304971]
    (prCons pc0 (prCons pc1 (prCons pc29 (prCons pc861 (prCons pc1023 (prCons pc1214 prNil)))))) (by decide +kernel)
private theorem pc1370 : Nat.Prime 343334333333333333333333333333333333333333 :=
  lower_lucas _ 138 2 [2, 2848723, 19408241, 1552461523085879716258318631]
    (prCons pc0 (prCons pc788 (prCons pc875 (prCons pc1273 prNil)))) (by decide +kernel)
private theorem pc1371 : Nat.Prime 443333323333333333333333333333333333333333 :=
  lower_lucas _ 139 2 [2, 3, 12314814537037037037037037037037037037037]
    (prCons pc0 (prCons pc1 (prCons pc1357 prNil))) (by decide +kernel)
private theorem pc1372 : Nat.Prime 711619915140097436319558081075394712007659 :=
  lower_lucas _ 140 2 [2, 5300467, 67128039391632608628594242835149687]
    (prCons pc0 (prCons pc814 (prCons pc1336 prNil))) (by decide +kernel)
private theorem pc1373 : Nat.Prime 987344692356637409152619115798337847486431 :=
  lower_lucas _ 140 12 [2, 3, 5, 23, 349, 547, 1172658101, 710220222908245282882661]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc8 (prCons pc69 (prCons pc98 (prCons pc992 (prCons pc1240 prNil)))))))) (by decide +kernel)
private theorem pc1374 : Nat.Prime 990750741726500205894853972632269952957811 :=
  lower_lucas _ 140 2 [2, 3, 5, 41, 617, 3183023359, 136714018903114074426835283]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc12 (prCons pc107 (prCons pc1008 (prCons pc1261 prNil))))))) (by decide +kernel)
private theorem pc1375 : Nat.Prime 2629502440835208463426032694380720180571817 :=
  lower_lucas _ 141 3 [2, 76673, 12911863, 332010811072216433594749499923]
    (prCons pc0 (prCons pc599 (prCons pc858 (prCons pc1296 prNil)))) (by decide +kernel)
private theorem pc1376 : Nat.Prime 3433333333333333333333333333333333433333333 :=
  lower_lucas _ 142 2 [2, 17, 38167, 1322875679996629877879309556505286147]
    (prCons pc0 (prCons pc6 (prCons pc542 (prCons pc1340 prNil)))) (by decide +kernel)
private theorem pc1377 : Nat.Prime 3895311157546238227196697546439570362680083 :=
  lower_lucas _ 142 7 [2, 3, 19, 79, 3251, 517434553, 85707052844772493565587183]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc21 (prCons pc296 (prCons pc976 (prCons pc1258 prNil))))))) (by decide +kernel)
private theorem pc1378 : Nat.Prime 4233333333333343333333333333333333333333333 :=
  lower_lucas _ 142 2 [2, 3, 373, 883, 26346077, 849031577, 47884161324522128101]
    (prCons pc0 (prCons pc1 (prCons pc73 (prCons pc143 (prCons pc884 (prCons pc985 (prCons pc1194 prNil))))))) (by decide +kernel)
private theorem pc1379 : Nat.Prime 12934967780691004658546663159244436663278593 :=
  lower_lucas _ 144 3 [2, 11, 83, 10687, 1294609554014971997369128161611593]
    (prCons pc0 (prCons pc4 (prCons pc22 (prCons pc436 (prCons pc1324 prNil))))) (by decide +kernel)
private theorem pc1380 : Nat.Prime 18933775148741502832090454341132366139905841 :=
  lower_lucas _ 144 3 [2, 5, 19, 67, 893903, 207983283286035583615858493726017]
    (prCons pc0 (prCons pc2 (prCons pc7 (prCons pc18 (prCons pc730 (prCons pc1315 prNil)))))) (by decide +kernel)
private theorem pc1381 : Nat.Prime 33333433333333333333333333333333333334333333 :=
  lower_lucas _ 145 2 [2, 7, 1867, 55663, 51507493, 222403018571361197778658123]
    (prCons pc0 (prCons pc3 (prCons pc227 (prCons pc572 (prCons pc907 (prCons pc1263 prNil)))))) (by decide +kernel)
private theorem pc1382 : Nat.Prime 42333333333333333433333333333333333333333333 :=
  lower_lucas _ 145 11 [2, 3, 19, 821, 105167, 2150428349170156820174298107503367]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc133 (prCons pc622 (prCons pc1327 prNil)))))) (by decide +kernel)
private theorem pc1383 : Nat.Prime 46854875197356586354767131774022898201423579 :=
  lower_lucas _ 146 2 [2, 3, 11, 163, 191, 22802889264609892822858299910755759601]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc37 (prCons pc42 (prCons pc1347 prNil)))))) (by decide +kernel)
private theorem pc1384 : Nat.Prime 48271204194857213370014799817447461580446617 :=
  lower_lucas _ 146 5 [2, 7, 39651541, 250748483, 86696531245845144501637387]
    (prCons pc0 (prCons pc3 (prCons pc897 (prCons pc950 (prCons pc1259 prNil))))) (by decide +kernel)
private theorem pc1385 : Nat.Prime 217268374720283537511054299004364363449110713 :=
  lower_lucas _ 148 10 [2, 3, 19, 10399, 62869, 194911, 30690617, 1504099456134518011]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc433 (prCons pc584 (prCons pc659 (prCons pc888 (prCons pc1179 prNil)))))))) (by decide +kernel)
private theorem pc1386 : Nat.Prime 249299914082959246540588642972132503211525313 :=
  lower_lucas _ 148 3 [2, 3895311157546238227196697546439570362680083]
    (prCons pc0 (prCons pc1377 prNil)) (by decide +kernel)
private theorem pc1387 : Nat.Prime 343333333333334333333333333333333333333333333 :=
  lower_lucas _ 148 2 [2, 7, 28289, 141157, 3070703777313949168695849464730503]
    (prCons pc0 (prCons pc3 (prCons pc511 (prCons pc639 (prCons pc1328 prNil))))) (by decide +kernel)
private theorem pc1388 : Nat.Prime 423433333333333333333333333333333333333333333 :=
  lower_lucas _ 149 5 [2, 3, 7, 83, 18627571099, 362267126072991258393935715641]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc22 (prCons pc1033 (prCons pc1297 prNil)))))) (by decide +kernel)
private theorem pc1389 : Nat.Prime 454256390570900508962885815825022829751060609 :=
  lower_lucas _ 149 11 [2, 3, 173, 1037317, 13574129, 485624121802818384273906283]
    (prCons pc0 (prCons pc1 (prCons pc39 (prCons pc736 (prCons pc859 (prCons pc1268 prNil)))))) (by decide +kernel)
private theorem pc1390 : Nat.Prime 1760264283809391653472465869663331830583931453 :=
  lower_lucas _ 151 2 [2, 3, 1559, 31363842274417212840718157466740286340673]
    (prCons pc0 (prCons pc1 (prCons pc209 (prCons pc1360 prNil)))) (by decide +kernel)
private theorem pc1391 : Nat.Prime 2433333333333333333333333333433333333333333333 :=
  lower_lucas _ 151 2 [2, 3, 11, 59, 67, 2298293, 231333871, 8771143986463415195667839]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc16 (prCons pc18 (prCons pc781 (prCons pc947 (prCons pc1253 prNil)))))))) (by decide +kernel)
private theorem pc1392 : Nat.Prime 4333333333333333333333333333334333333333333333 :=
  lower_lucas _ 152 2 [2, 59, 71, 327499, 129223249, 6110842797426853642172228347]
    (prCons pc0 (prCons pc16 (prCons pc19 (prCons pc685 (prCons pc934 (prCons pc1282 prNil)))))) (by decide +kernel)
private theorem pc1393 : Nat.Prime 9774546014158202523853493382579255155432440751 :=
  lower_lucas _ 153 11 [2, 5, 11, 19, 6226670389, 30043769671694072469706643577863]
    (prCons pc0 (prCons pc2 (prCons pc4 (prCons pc7 (prCons pc1017 (prCons pc1312 prNil)))))) (by decide +kernel)
private theorem pc1394 : Nat.Prime 17064280985752153744201457919151756129887342611 :=
  lower_lucas _ 154 6 [2, 5, 13, 19, 18583, 35447021, 36303587, 40693591, 373651144085767]
    (prCons pc0 (prCons pc2 (prCons pc5 (prCons pc7 (prCons pc478 (prCons pc894 (prCons pc895 (prCons pc899 (prCons pc1127 prNil))))))))) (by decide +kernel)
private theorem pc1395 : Nat.Prime 33433333333333333333333333433333333333333333333 :=
  lower_lucas _ 155 2 [2, 19, 188261, 1720251779, 1358356324421378963496753604153]
    (prCons pc0 (prCons pc7 (prCons pc657 (prCons pc998 (prCons pc1300 prNil))))) (by decide +kernel)
private theorem pc1396 : Nat.Prime 43233333333433333333333333333333333333333333333 :=
  lower_lucas _ 155 5 [2, 3, 20233, 4143597029833, 42973396520566864333333459799]
    (prCons pc0 (prCons pc1 (prCons pc486 (prCons pc1094 (prCons pc1288 prNil))))) (by decide +kernel)
private theorem pc1397 : Nat.Prime 47858990905839771902746305216695566384215375889 :=
  lower_lucas _ 156 7 [2, 3, 151, 1697, 27820567, 46620430415183091452412464372873]
    (prCons pc0 (prCons pc1 (prCons pc35 (prCons pc219 (prCons pc885 (prCons pc1313 prNil)))))) (by decide +kernel)
private theorem pc1398 : Nat.Prime 73115216030083753279615256536834570525921138687 :=
  lower_lucas _ 156 3 [2, 3, 182443, 66792748082125881580927793463195418592767]
    (prCons pc0 (prCons pc1 (prCons pc654 (prCons pc1365 prNil)))) (by decide +kernel)
private theorem pc1399 : Nat.Prime 89161895364307905034694948367541454576248481683 :=
  lower_lucas _ 156 2 [2, 3, 41, 137, 467, 683, 4603, 10723, 140893, 931267, 1280752234522389829]
    (prCons pc0 (prCons pc1 (prCons pc12 (prCons pc32 (prCons pc89 (prCons pc117 (prCons pc341 (prCons pc437 (prCons pc638 (prCons pc731 (prCons pc1176 prNil))))))))))) (by decide +kernel)
private theorem pc1400 : Nat.Prime 120247380505747824788174746024879884327151420633 :=
  lower_lucas _ 157 10 [2, 3, 7, 65167, 7866127, 465432178350967596194616394807237]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc590 (prCons pc833 (prCons pc1321 prNil)))))) (by decide +kernel)
private theorem pc1401 : Nat.Prime 434333333233333333333333333333333333333333333333 :=
  lower_lucas _ 159 5 [2, 3, 37, 101, 9349853, 22586339, 15287868456081359104039209203]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc25 (prCons pc840 (prCons pc879 (prCons pc1284 prNil))))))) (by decide +kernel)
private theorem pc1402 : Nat.Prime 2433333333333333323333333333333333333333333333333 :=
  lower_lucas _ 161 2 [2, 71, 1823, 119677, 2008823, 847509251, 23067460365240269328781]
    (prCons pc0 (prCons pc19 (prCons pc226 (prCons pc630 (prCons pc775 (prCons pc984 (prCons pc1223 prNil))))))) (by decide +kernel)
private theorem pc1403 : Nat.Prime 3433343333333333333333333333333333333333333333333 :=
  lower_lucas _ 162 2 [2, 11, 17, 23, 31, 353, 4001, 4558089520502062599695918935123461431]
    (prCons pc0 (prCons pc4 (prCons pc6 (prCons pc8 (prCons pc10 (prCons pc70 (prCons pc323 (prCons pc1344 prNil)))))))) (by decide +kernel)
private theorem pc1404 : Nat.Prime 4334333333333333333332333333333333333333333333333 :=
  lower_lucas _ 162 2 [2, 3, 53, 937, 600101, 12119961794726679029218999368841339351]
    (prCons pc0 (prCons pc1 (prCons pc15 (prCons pc149 (prCons pc714 (prCons pc1346 prNil)))))) (by decide +kernel)
private theorem pc1405 : Nat.Prime 4449129134686108520663960072001462750680587451281 :=
  lower_lucas _ 162 7 [2, 3, 5, 71, 35507, 7353455026401109892673348533671173796651]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc19 (prCons pc539 (prCons pc1356 prNil)))))) (by decide +kernel)
private theorem pc1406 : Nat.Prime 9182139341830911785033519869663322013601622528029 :=
  lower_lucas _ 163 6 [2, 3, 17, 8534041, 450344179, 11711551514473163875581393416263]
    (prCons pc0 (prCons pc1 (prCons pc6 (prCons pc837 (prCons pc971 (prCons pc1307 prNil)))))) (by decide +kernel)
private theorem pc1407 : Nat.Prime 11259743268632898005060749506672523860991855357799 :=
  lower_lucas _ 163 7 [2, 7, 11, 73115216030083753279615256536834570525921138687]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc1398 prNil)))) (by decide +kernel)
private theorem pc1408 : Nat.Prime 34333333343333333333333333333333333333333333333333 :=
  lower_lucas _ 165 2 [2, 503, 17064280985752153744201457919151756129887342611]
    (prCons pc0 (prCons pc94 (prCons pc1394 prNil))) (by decide +kernel)
private theorem pc1409 : Nat.Prime 42343333333333333333333333333333333333333333333333 :=
  lower_lucas _ 165 6 [2, 3, 19, 9774546014158202523853493382579255155432440751]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc1393 prNil)))) (by decide +kernel)
private theorem pc1410 : Nat.Prime 343333333333333333333334333333333333333333333333333 :=
  lower_lucas _ 168 2 [2, 11, 59, 761, 4583, 31769, 30833347, 38712618938377157663076327113]
    (prCons pc0 (prCons pc4 (prCons pc16 (prCons pc128 (prCons pc340 (prCons pc527 (prCons pc889 (prCons pc1287 prNil)))))))) (by decide +kernel)
private theorem pc1411 : Nat.Prime 378696216961617282761452417335890556704504677072609 :=
  lower_lucas _ 169 13 [2, 3, 83, 1760264283809391653472465869663331830583931453]
    (prCons pc0 (prCons pc1 (prCons pc22 (prCons pc1390 prNil)))) (by decide +kernel)
private theorem pc1412 : Nat.Prime 390720801755275897814020835789102603960734328757797 :=
  lower_lucas _ 169 2 [2, 13, 157, 47858990905839771902746305216695566384215375889]
    (prCons pc0 (prCons pc5 (prCons pc36 (prCons pc1397 prNil)))) (by decide +kernel)
private theorem pc1413 : Nat.Prime 434333333333333333333323333333333333333333333333333 :=
  lower_lucas _ 169 2 [2, 3, 107, 1184357, 19337341, 1641104516913742424480634655853981]
    (prCons pc0 (prCons pc1 (prCons pc27 (prCons pc741 (prCons pc874 (prCons pc1326 prNil)))))) (by decide +kernel)
private theorem pc1414 : Nat.Prime 3333433333333333333333333333333333334333333333333333 :=
  lower_lucas _ 172 2 [2, 23, 1823, 284749, 1282201, 54285431, 1002803102280248967141101183]
    (prCons pc0 (prCons pc8 (prCons pc226 (prCons pc679 (prCons pc746 (prCons pc909 (prCons pc1272 prNil))))))) (by decide +kernel)
private theorem pc1415 : Nat.Prime 3337735138433899960701506480079361995933570526143211 :=
  lower_lucas _ 172 3 [2, 3, 5, 7, 107, 109, 454256390570900508962885815825022829751060609]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc3 (prCons pc27 (prCons pc28 (prCons pc1389 prNil))))))) (by decide +kernel)
private theorem pc1416 : Nat.Prime 4433333333333333332333333333333333333333333333333333 :=
  lower_lucas _ 172 2 [2, 3, 11, 13, 14503, 95813, 265746031, 6996229224605014479653080739053]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc463 (prCons pc613 (prCons pc954 (prCons pc1305 prNil)))))))) (by decide +kernel)
private theorem pc1417 : Nat.Prime 9155899778623970148432058401596278055994456077554607 :=
  lower_lucas _ 173 5 [2, 353920471, 12934967780691004658546663159244436663278593]
    (prCons pc0 (prCons pc962 (prCons pc1379 prNil))) (by decide +kernel)
private theorem pc1418 : Nat.Prime 12843096475033676503588745446257124406919989983003273 :=
  lower_lucas _ 174 10 [2, 3, 7, 163, 66107, 2527303307, 311907296782151724505296717704863]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc37 (prCons pc591 (prCons pc1006 (prCons pc1317 prNil))))))) (by decide +kernel)
private theorem pc1419 : Nat.Prime 33343333333333333333343333333333333333333333333333333 :=
  lower_lucas _ 175 2 [2, 11, 17, 19, 24694181, 95007783927026379013783072639513503665681]
    (prCons pc0 (prCons pc4 (prCons pc6 (prCons pc7 (prCons pc882 (prCons pc1366 prNil)))))) (by decide +kernel)
private theorem pc1420 : Nat.Prime 43343333333333333333333333333333333333323333333333333 :=
  lower_lucas _ 175 2 [2, 3, 67, 2315227, 12278083, 1896453138298879226725071206146166813]
    (prCons pc0 (prCons pc1 (prCons pc18 (prCons pc782 (prCons pc855 (prCons pc1341 prNil)))))) (by decide +kernel)
private theorem pc1421 : Nat.Prime 334333333333333333333333333333333343333333333333333333 :=
  lower_lucas _ 178 2 [2, 3319, 32717, 124454327, 6184846990507301329511919060093099673]
    (prCons pc0 (prCons pc300 (prCons pc529 (prCons pc931 (prCons pc1345 prNil))))) (by decide +kernel)
private theorem pc1422 : Nat.Prime 407448251154404879549077410696440251031558398058758847 :=
  lower_lucas _ 179 5 [2, 11, 2017, 9182139341830911785033519869663322013601622528029]
    (prCons pc0 (prCons pc4 (prCons pc234 (prCons pc1406 prNil)))) (by decide +kernel)
private theorem pc1423 : Nat.Prime 433433333333333333333333333333332333333333333333333333 :=
  lower_lucas _ 179 6 [2, 3, 7, 11, 13, 23, 11161, 46854875197356586354767131774022898201423579]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc4 (prCons pc5 (prCons pc8 (prCons pc440 (prCons pc1383 prNil)))))))) (by decide +kernel)
private theorem pc1424 : Nat.Prime 2343333333333333333333333333333433333333333333333333333 :=
  lower_lucas _ 181 2 [2, 3, 37, 43891, 120247380505747824788174746024879884327151420633]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc554 (prCons pc1400 prNil))))) (by decide +kernel)
private theorem pc1425 : Nat.Prime 2596565152552429165961735065540917678850199003617006973 :=
  lower_lucas _ 181 2 [2, 145903, 4449129134686108520663960072001462750680587451281]
    (prCons pc0 (prCons pc643 (prCons pc1405 prNil))) (by decide +kernel)
private theorem pc1426 : Nat.Prime 3333333343333333333333333333333333334333333333333333333 :=
  lower_lucas _ 182 2 [2, 7, 23, 29, 827, 919, 3391, 30091, 31064591, 52473227, 1411906821982350000917]
    (prCons pc0 (prCons pc3 (prCons pc8 (prCons pc9 (prCons pc134 (prCons pc147 (prCons pc305 (prCons pc520 (prCons pc890 (prCons pc908 (prCons pc1215 prNil))))))))))) (by decide +kernel)
private theorem pc1427 : Nat.Prime 18357420216685431397040592296298317555702531207063384629 :=
  lower_lucas _ 184 2 [2, 3, 19, 3739, 10086767, 711619915140097436319558081075394712007659]
    (prCons pc0 (prCons pc1 (prCons pc7 (prCons pc314 (prCons pc844 (prCons pc1372 prNil)))))) (by decide +kernel)
private theorem pc1428 : Nat.Prime 33333333433333333333333333333333333333334333333333333333 :=
  lower_lucas _ 185 2 [2, 131, 2731, 76363319, 305028882362249633748004997326766812680787]
    (prCons pc0 (prCons pc31 (prCons pc274 (prCons pc916 (prCons pc1369 prNil))))) (by decide +kernel)
private theorem pc1429 : Nat.Prime 43233333333333333333333333333333333333333333333433333333 :=
  lower_lucas _ 185 2 [2, 3, 11, 19, 29, 53, 199, 104033, 4158569, 367045493, 999328625497, 355157497781549]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc7 (prCons pc9 (prCons pc15 (prCons pc45 (prCons pc620 (prCons pc802 (prCons pc964 (prCons pc1074 (prCons pc1126 prNil)))))))))))) (by decide +kernel)
private theorem pc1430 : Nat.Prime 145845916554398855480630813458341485390839145832737917379 :=
  lower_lucas _ 187 2 [2, 11, 19, 47, 390720801755275897814020835789102603960734328757797]
    (prCons pc0 (prCons pc4 (prCons pc7 (prCons pc14 (prCons pc1412 prNil))))) (by decide +kernel)
private theorem pc1431 : Nat.Prime 301201557696081783251561267602746450746623084419572808869 :=
  lower_lucas _ 188 2 [2, 29, 2596565152552429165961735065540917678850199003617006973]
    (prCons pc0 (prCons pc9 (prCons pc1425 prNil))) (by decide +kernel)
private theorem pc1432 : Nat.Prime 333333334333333333333333333333333333333343333333333333333 :=
  lower_lucas _ 188 2 [2, 28447, 11750603, 249299914082959246540588642972132503211525313]
    (prCons pc0 (prCons pc512 (prCons pc851 (prCons pc1386 prNil)))) (by decide +kernel)
private theorem pc1433 : Nat.Prime 388291606929510155316606929510155316606929501194743130227 :=
  lower_lucas _ 188 2 [2, 17, 947, 3329, 1377659, 2629502440835208463426032694380720180571817]
    (prCons pc0 (prCons pc6 (prCons pc150 (prCons pc301 (prCons pc753 (prCons pc1375 prNil)))))) (by decide +kernel)
private theorem pc1434 : Nat.Prime 423333333333333333333333343333333333333333333333333333333 :=
  lower_lucas _ 189 7 [2, 3, 337, 1033, 11259743268632898005060749506672523860991855357799]
    (prCons pc0 (prCons pc1 (prCons pc67 (prCons pc160 (prCons pc1407 prNil))))) (by decide +kernel)
private theorem pc1435 : Nat.Prime 1636779559523786849523627605909978845601875637125811297287 :=
  lower_lucas _ 191 3 [2, 3, 8257577, 33344323, 990750741726500205894853972632269952957811]
    (prCons pc0 (prCons pc1 (prCons pc834 (prCons pc892 (prCons pc1374 prNil))))) (by decide +kernel)
private theorem pc1436 : Nat.Prime 3333343333333333333333343333333333333333333333333333333333 :=
  lower_lucas _ 192 2 [2, 1229, 7604819, 89161895364307905034694948367541454576248481683]
    (prCons pc0 (prCons pc179 (prCons pc831 (prCons pc1399 prNil)))) (by decide +kernel)
private theorem pc1437 : Nat.Prime 4433333333333333333333333333333333332333333333333333333333 :=
  lower_lucas _ 192 2 [2, 3, 11, 13, 853, 145303, 3405929, 3836113, 1595373994168764123333290774036539]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc5 (prCons pc137 (prCons pc642 (prCons pc795 (prCons pc799 (prCons pc1325 prNil))))))))) (by decide +kernel)
private theorem pc1438 : Nat.Prime 23433333433333333333333333333333333333333333333333333333333 :=
  lower_lucas _ 194 2 [2, 3, 37, 1811, 2909, 529117, 18933775148741502832090454341132366139905841]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc225 (prCons pc282 (prCons pc708 (prCons pc1380 prNil))))))) (by decide +kernel)
private theorem pc1439 : Nat.Prime 33333333333333333334333333333334333333333333333333333333333 :=
  lower_lucas _ 195 2 [2, 11, 59, 3847, 3337735138433899960701506480079361995933570526143211]
    (prCons pc0 (prCons pc4 (prCons pc16 (prCons pc318 (prCons pc1415 prNil))))) (by decide +kernel)
private theorem pc1440 : Nat.Prime 345769214695951003490101530441792232290395027922629222986117 :=
  lower_lucas _ 198 2 [2, 3, 7, 1249, 7083211, 14776163, 31488556110726670055367117615998442852157]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc180 (prCons pc827 (prCons pc863 (prCons pc1361 prNil))))))) (by decide +kernel)
private theorem pc1441 : Nat.Prime 433333433333333333333333333333333333333333323333333333333333 :=
  lower_lucas _ 199 2 [2, 3, 31, 388291606929510155316606929510155316606929501194743130227]
    (prCons pc0 (prCons pc1 (prCons pc10 (prCons pc1433 prNil)))) (by decide +kernel)
private theorem pc1442 : Nat.Prime 1383076858783804013960406121767168929161580111690516891944469 :=
  lower_lucas _ 200 2 [2, 345769214695951003490101530441792232290395027922629222986117]
    (prCons pc0 (prCons pc1440 prNil)) (by decide +kernel)
private theorem pc1443 : Nat.Prime 2433333333333333333333333332333333333333333333333333333333333 :=
  lower_lucas _ 201 2 [2, 7, 71, 487, 4073, 6833, 4836521, 18672280184995027096475999412008814376723]
    (prCons pc0 (prCons pc3 (prCons pc19 (prCons pc91 (prCons pc324 (prCons pc381 (prCons pc810 (prCons pc1358 prNil)))))))) (by decide +kernel)
private theorem pc1444 : Nat.Prime 3343333333333343333333333333333333333333333333333333333333333 :=
  lower_lucas _ 202 2 [2, 29, 101, 1187, 3209, 1531111, 85435391, 572710824132667063953374745311779319]
    (prCons pc0 (prCons pc9 (prCons pc25 (prCons pc176 (prCons pc294 (prCons pc758 (prCons pc921 (prCons pc1339 prNil)))))))) (by decide +kernel)
private theorem pc1445 : Nat.Prime 4433333333332333333333333333333333333333333333333333333333333 :=
  lower_lucas _ 202 2 [2, 3, 7, 1708339, 91430453, 48271204194857213370014799817447461580446617]
    (prCons pc0 (prCons pc1 (prCons pc3 (prCons pc767 (prCons pc922 (prCons pc1384 prNil)))))) (by decide +kernel)
private theorem pc1446 : Nat.Prime 18150474595198213288661362367392518146286990508096035734226689 :=
  lower_lucas _ 204 3 [2, 3307, 61231, 2842953481, 123160861899314705366651475301675086145699]
    (prCons pc0 (prCons pc299 (prCons pc580 (prCons pc1007 (prCons pc1367 prNil))))) (by decide +kernel)
private theorem pc1447 : Nat.Prime 23343333333333333333333333333333333333333333334333333333333333 :=
  lower_lucas _ 204 2 [2, 3, 11, 73, 1867, 64171, 6884147, 267017751609926465213476277680653113012773]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc20 (prCons pc227 (prCons pc586 (prCons pc825 (prCons pc1368 prNil)))))))) (by decide +kernel)
private theorem pc1448 : Nat.Prime 33333333343333333333333333333333333334333333333333333333333333 :=
  lower_lucas _ 205 2 [2, 48823, 4171841, 41437901, 987344692356637409152619115798337847486431]
    (prCons pc0 (prCons pc560 (prCons pc803 (prCons pc900 (prCons pc1373 prNil))))) (by decide +kernel)
private theorem pc1449 : Nat.Prime 325325326076076076076076076076076076076076001001001001001001001 :=
  lower_lucas _ 208 7 [2, 3, 5, 491, 8111, 812717, 43687489, 255636605952215725231181057861144256353]
    (prCons pc0 (prCons pc1 (prCons pc2 (prCons pc92 (prCons pc404 (prCons pc726 (prCons pc902 (prCons pc1351 prNil)))))))) (by decide +kernel)
private theorem pc1450 : Nat.Prime 333333333333334333333333333333333333343333333333333333333333333 :=
  lower_lucas _ 208 2 [2, 7, 926938603, 12843096475033676503588745446257124406919989983003273]
    (prCons pc0 (prCons pc3 (prCons pc986 (prCons pc1418 prNil)))) (by decide +kernel)
private theorem pc1451 : Nat.Prime 433333333332333333333333333333333433333333333333333333333333333 :=
  lower_lucas _ 209 2 [2, 3, 1314675491, 9155899778623970148432058401596278055994456077554607]
    (prCons pc0 (prCons pc1 (prCons pc994 (prCons pc1417 prNil)))) (by decide +kernel)
private theorem pc1452 : Nat.Prime 2433333433333333333333333333333333333333333333333333333333333333 :=
  lower_lucas _ 211 2 [2, 3, 89, 571, 13259, 30839, 110977, 124477, 114923929, 6146822129700691565455465715309]
    (prCons pc0 (prCons pc1 (prCons pc23 (prCons pc101 (prCons pc455 (prCons pc523 (prCons pc624 (prCons pc633 (prCons pc928 (prCons pc1304 prNil)))))))))) (by decide +kernel)
private theorem pc1453 : Nat.Prime 23433333333333333333333333333333333332333333333333333333333333333 :=
  lower_lucas _ 214 2 [2, 43, 7421539, 18357420216685431397040592296298317555702531207063384629]
    (prCons pc0 (prCons pc13 (prCons pc829 (prCons pc1427 prNil)))) (by decide +kernel)
private theorem pc1454 : Nat.Prime 33333333333333333333343333333333333333333334333333333333333333333 :=
  lower_lucas _ 215 2 [2, 7, 11, 43, 17257, 145845916554398855480630813458341485390839145832737917379]
    (prCons pc0 (prCons pc3 (prCons pc4 (prCons pc13 (prCons pc472 (prCons pc1430 prNil)))))) (by decide +kernel)
private theorem pc1455 : Nat.Prime 43343333333333333333323333333333333333333333333333333333333333333 :=
  lower_lucas _ 215 2 [2, 3, 199, 18150474595198213288661362367392518146286990508096035734226689]
    (prCons pc0 (prCons pc1 (prCons pc45 (prCons pc1446 prNil)))) (by decide +kernel)
private theorem pc1456 : Nat.Prime 333433333333333333333333333333333333333333333333333333333433333333 :=
  lower_lucas _ 218 2 [2, 173, 294383, 1636779559523786849523627605909978845601875637125811297287]
    (prCons pc0 (prCons pc39 (prCons pc682 (prCons pc1435 prNil)))) (by decide +kernel)
private theorem pc1457 : Nat.Prime 433333334333333333333333333333333333333333233333333333333333333333 :=
  lower_lucas _ 219 11 [2, 3, 37, 325325326076076076076076076076076076076076001001001001001001001]
    (prCons pc0 (prCons pc1 (prCons pc11 (prCons pc1449 prNil)))) (by decide +kernel)
private theorem pc1458 : Nat.Prime 4333333333233333333333333333334333333333333333333333333333333333333 :=
  lower_lucas _ 222 5 [2, 3, 29819, 5692699, 61339757628137, 34680671646599468961454561704782069621863]
    (prCons pc0 (prCons pc1 (prCons pc519 (prCons pc817 (prCons pc1117 (prCons pc1362 prNil)))))) (by decide +kernel)
private theorem pc1459 : Nat.Prime 23343333333333333333333333333333333233333333333333333333333333333333 :=
  lower_lucas _ 224 2 [2, 11, 383587, 1383076858783804013960406121767168929161580111690516891944469]
    (prCons pc0 (prCons pc4 (prCons pc695 (prCons pc1442 prNil)))) (by decide +kernel)
private theorem pc1460 : Nat.Prime 23433333333433333333333333333333333333333333333333333333333333333333 :=
  lower_lucas _ 224 2 [2, 3, 11, 37, 283, 1181, 3203, 407448251154404879549077410696440251031558398058758847]
    (prCons pc0 (prCons pc1 (prCons pc4 (prCons pc11 (prCons pc60 (prCons pc175 (prCons pc293 (prCons pc1422 prNil)))))))) (by decide +kernel)
private theorem pc1461 : Nat.Prime 33333333333333333433333333333333333333333333333334333333333333333333 :=
  lower_lucas _ 225 2 [2, 7, 21727, 181913, 301201557696081783251561267602746450746623084419572808869]
    (prCons pc0 (prCons pc3 (prCons pc494 (prCons pc653 (prCons pc1431 prNil))))) (by decide +kernel)
private theorem pc1462 : Nat.Prime 333333333333333333343333333333333333333343333333333333333333333333333 :=
  lower_lucas _ 228 2 [2, 31, 97, 1458343, 6318743, 13841987, 217268374720283537511054299004364363449110713]
    (prCons pc0 (prCons pc10 (prCons pc24 (prCons pc754 (prCons pc819 (prCons pc860 (prCons pc1385 prNil))))))) (by decide +kernel)
private theorem pc1463 : Nat.Prime 443333333333333333333332333333333333333333333333333333333333333333333 :=
  lower_lucas _ 229 6 [2, 3, 2287, 448997, 31668487, 378696216961617282761452417335890556704504677072609]
    (prCons pc0 (prCons pc1 (prCons pc250 (prCons pc701 (prCons pc891 (prCons pc1411 prNil)))))) (by decide +kernel)

set_option maxHeartbeats 3000000 in
private theorem block5 (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 19) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨23, by decide +kernel, pc8, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨43, by decide +kernel, pc13, by decide +kernel⟩
  · exact ⟨233, by decide +kernel, pc50, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨433, by decide +kernel, pc83, by decide +kernel⟩
  · exact ⟨443, by decide +kernel, pc85, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4423, by decide +kernel, pc335, by decide +kernel⟩
  · exact ⟨22433, by decide +kernel, pc498, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨42433, by decide +kernel, pc550, by decide +kernel⟩
  · exact ⟨423233, by decide +kernel, pc696, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨442333, by decide +kernel, pc698, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block20 (n : ℕ) (hl : 20 ≤ n) (hu : n ≤ 34) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨343433, by decide +kernel, pc689, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4233433, by decide +kernel, pc804, by decide +kernel⟩
  · exact ⟨4433333, by decide +kernel, pc807, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨42433333, by decide +kernel, pc901, by decide +kernel⟩
  · exact ⟨423323333, by decide +kernel, pc968, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨243343333, by decide +kernel, pc949, by decide +kernel⟩
  · exact ⟨433343333, by decide +kernel, pc969, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4432333333, by decide +kernel, pc1013, by decide +kernel⟩
  · exact ⟨4333333343, by decide +kernel, pc1012, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨42333334333, by decide +kernel, pc1049, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block35 (n : ℕ) (hl : 35 ≤ n) (hu : n ≤ 49) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨34333343333, by decide +kernel, pc1044, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨423334333333, by decide +kernel, pc1069, by decide +kernel⟩
  · exact ⟨334333333343, by decide +kernel, pc1065, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4243333333333, by decide +kernel, pc1095, by decide +kernel⟩
  · exact ⟨4433333333333, by decide +kernel, pc1097, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨42334333333333, by decide +kernel, pc1114, by decide +kernel⟩
  · exact ⟨43333333333343, by decide +kernel, pc1115, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨443332333333333, by decide +kernel, pc1128, by decide +kernel⟩
  · exact ⟨343333433333333, by decide +kernel, pc1125, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨2433334333333333, by decide +kernel, pc1141, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block50 (n : ℕ) (hl : 50 ≤ n) (hu : n ≤ 64) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨42333333323333333, by decide +kernel, pc1163, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨23344333333333333, by decide +kernel, pc1159, by decide +kernel⟩
  · exact ⟨33334333334333333, by decide +kernel, pc1161, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨423333333433333333, by decide +kernel, pc1171, by decide +kernel⟩
  · exact ⟨333434333333333333, by decide +kernel, pc1170, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨2333433333333433333, by decide +kernel, pc1180, by decide +kernel⟩
  · exact ⟨4343333333333333333, by decide +kernel, pc1183, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨23343333333433333333, by decide +kernel, pc1188, by decide +kernel⟩
  · exact ⟨433333323333333323333, by decide +kernel, pc1209, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨243333333343333333333, by decide +kernel, pc1206, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block65 (n : ℕ) (hl : 65 ≤ n) (hu : n ≤ 79) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨333343333333433333333, by decide +kernel, pc1208, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4333433323333333333333, by decide +kernel, pc1219, by decide +kernel⟩
  · exact ⟨3333334333334333333333, by decide +kernel, pc1217, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨43233333333333333433333, by decide +kernel, pc1228, by decide +kernel⟩
  · exact ⟨33334333333333333343333, by decide +kernel, pc1224, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨433334333333333333233333, by decide +kernel, pc1237, by decide +kernel⟩
  · exact ⟨2233333343333333333333333, by decide +kernel, pc1245, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨2343433333333333333333333, by decide +kernel, pc1246, by decide +kernel⟩
  · exact ⟨3333333333333333343433333, by decide +kernel, pc1249, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨23333333334333333334333333, by decide +kernel, pc1256, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block80 (n : ℕ) (hl : 80 ≤ n) (hu : n ≤ 94) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨234333333233333333333333333, by decide +kernel, pc1264, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨433333333332343333333333333, by decide +kernel, pc1266, by decide +kernel⟩
  · exact ⟨433333333333343333333333333, by decide +kernel, pc1267, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4323333333333333343333333333, by decide +kernel, pc1280, by decide +kernel⟩
  · exact ⟨3433333333333433333333333333, by decide +kernel, pc1277, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨43433333333333333333333323333, by decide +kernel, pc1289, by decide +kernel⟩
  · exact ⟨33433333333333433333333333333, by decide +kernel, pc1286, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨233333334333333433333333333333, by decide +kernel, pc1294, by decide +kernel⟩
  · exact ⟨433333333333333343333333333333, by decide +kernel, pc1298, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨2433333333334333333333333333333, by decide +kernel, pc1301, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block95 (n : ℕ) (hl : 95 ≤ n) (hu : n ≤ 109) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨4333333343333333333333333333333, by decide +kernel, pc1302, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨23333333333333433333333333333433, by decide +kernel, pc1311, by decide +kernel⟩
  · exact ⟨233333333333323333333333333334333, by decide +kernel, pc1316, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨443333333333333233333333333333333, by decide +kernel, pc1320, by decide +kernel⟩
  · exact ⟨333433333333333333333333333343333, by decide +kernel, pc1318, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4233333333333334333333333333333333, by decide +kernel, pc1331, by decide +kernel⟩
  · exact ⟨3333333333333333343334333333333333, by decide +kernel, pc1330, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨42333433333333333333333333333333333, by decide +kernel, pc1335, by decide +kernel⟩
  · exact ⟨33343333433333333333333333333333333, by decide +kernel, pc1334, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨443333333333333333333323333333333333, by decide +kernel, pc1338, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block110 (n : ℕ) (hl : 110 ≤ n) (hu : n ≤ 124) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨333433333334333333333333333333333333, by decide +kernel, pc1337, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4333333233333333333334333333333333333, by decide +kernel, pc1343, by decide +kernel⟩
  · exact ⟨3433333333333333333333333333333343333, by decide +kernel, pc1342, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨24333333333333333343333333333333333333, by decide +kernel, pc1348, by decide +kernel⟩
  · exact ⟨43333343333333333333333333333333333333, by decide +kernel, pc1349, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨243333334333333333333333333333333333333, by decide +kernel, pc1350, by decide +kernel⟩
  · exact ⟨433333333433333333333333333333333333333, by decide +kernel, pc1352, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨2433333333333333333333433333333333333333, by decide +kernel, pc1354, by decide +kernel⟩
  · exact ⟨3433333334333333333333333333333333333333, by decide +kernel, pc1355, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨44333333333333333333333333333333332333333, by decide +kernel, pc1364, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block125 (n : ℕ) (hl : 125 ≤ n) (hu : n ≤ 139) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨43333333333333333333333433333333333333333, by decide +kernel, pc1363, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨443333323333333333333333333333333333333333, by decide +kernel, pc1371, by decide +kernel⟩
  · exact ⟨343334333333333333333333333333333333333333, by decide +kernel, pc1370, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4233333333333343333333333333333333333333333, by decide +kernel, pc1378, by decide +kernel⟩
  · exact ⟨3433333333333333333333333333333333433333333, by decide +kernel, pc1376, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨42333333333333333433333333333333333333333333, by decide +kernel, pc1382, by decide +kernel⟩
  · exact ⟨33333433333333333333333333333333333334333333, by decide +kernel, pc1381, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨423433333333333333333333333333333333333333333, by decide +kernel, pc1388, by decide +kernel⟩
  · exact ⟨343333333333334333333333333333333333333333333, by decide +kernel, pc1387, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨2433333333333333333333333333433333333333333333, by decide +kernel, pc1391, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block140 (n : ℕ) (hl : 140 ≤ n) (hu : n ≤ 154) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨4333333333333333333333333333334333333333333333, by decide +kernel, pc1392, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨43233333333433333333333333333333333333333333333, by decide +kernel, pc1396, by decide +kernel⟩
  · exact ⟨33433333333333333333333333433333333333333333333, by decide +kernel, pc1395, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨434333333233333333333333333333333333333333333333, by decide +kernel, pc1401, by decide +kernel⟩
  · exact ⟨2433333333333333323333333333333333333333333333333, by decide +kernel, pc1402, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4334333333333333333332333333333333333333333333333, by decide +kernel, pc1404, by decide +kernel⟩
  · exact ⟨3433343333333333333333333333333333333333333333333, by decide +kernel, pc1403, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨42343333333333333333333333333333333333333333333333, by decide +kernel, pc1409, by decide +kernel⟩
  · exact ⟨34333333343333333333333333333333333333333333333333, by decide +kernel, pc1408, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨434333333333333333333323333333333333333333333333333, by decide +kernel, pc1413, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block155 (n : ℕ) (hl : 155 ≤ n) (hu : n ≤ 169) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨343333333333333333333334333333333333333333333333333, by decide +kernel, pc1410, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4433333333333333332333333333333333333333333333333333, by decide +kernel, pc1416, by decide +kernel⟩
  · exact ⟨3333433333333333333333333333333333334333333333333333, by decide +kernel, pc1414, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨43343333333333333333333333333333333333323333333333333, by decide +kernel, pc1420, by decide +kernel⟩
  · exact ⟨33343333333333333333343333333333333333333333333333333, by decide +kernel, pc1419, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨433433333333333333333333333333332333333333333333333333, by decide +kernel, pc1423, by decide +kernel⟩
  · exact ⟨334333333333333333333333333333333343333333333333333333, by decide +kernel, pc1421, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨2343333333333333333333333333333433333333333333333333333, by decide +kernel, pc1424, by decide +kernel⟩
  · exact ⟨3333333343333333333333333333333333334333333333333333333, by decide +kernel, pc1426, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨43233333333333333333333333333333333333333333333433333333, by decide +kernel, pc1429, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block170 (n : ℕ) (hl : 170 ≤ n) (hu : n ≤ 184) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨33333333433333333333333333333333333333334333333333333333, by decide +kernel, pc1428, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨423333333333333333333333343333333333333333333333333333333, by decide +kernel, pc1434, by decide +kernel⟩
  · exact ⟨333333334333333333333333333333333333333343333333333333333, by decide +kernel, pc1432, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4433333333333333333333333333333333332333333333333333333333, by decide +kernel, pc1437, by decide +kernel⟩
  · exact ⟨3333343333333333333333343333333333333333333333333333333333, by decide +kernel, pc1436, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨23433333433333333333333333333333333333333333333333333333333, by decide +kernel, pc1438, by decide +kernel⟩
  · exact ⟨33333333333333333334333333333334333333333333333333333333333, by decide +kernel, pc1439, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨433333433333333333333333333333333333333333323333333333333333, by decide +kernel, pc1441, by decide +kernel⟩
  · exact ⟨2433333333333333333333333332333333333333333333333333333333333, by decide +kernel, pc1443, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4433333333332333333333333333333333333333333333333333333333333, by decide +kernel, pc1445, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block185 (n : ℕ) (hl : 185 ≤ n) (hu : n ≤ 199) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨3343333333333343333333333333333333333333333333333333333333333, by decide +kernel, pc1444, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨23343333333333333333333333333333333333333333334333333333333333, by decide +kernel, pc1447, by decide +kernel⟩
  · exact ⟨33333333343333333333333333333333333334333333333333333333333333, by decide +kernel, pc1448, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨433333333332333333333333333333333433333333333333333333333333333, by decide +kernel, pc1451, by decide +kernel⟩
  · exact ⟨333333333333334333333333333333333333343333333333333333333333333, by decide +kernel, pc1450, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨2433333433333333333333333333333333333333333333333333333333333333, by decide +kernel, pc1452, by decide +kernel⟩
  · exact ⟨23433333333333333333333333333333333332333333333333333333333333333, by decide +kernel, pc1453, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨43343333333333333333323333333333333333333333333333333333333333333, by decide +kernel, pc1455, by decide +kernel⟩
  · exact ⟨33333333333333333333343333333333333333333334333333333333333333333, by decide +kernel, pc1454, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨433333334333333333333333333333333333333333233333333333333333333333, by decide +kernel, pc1457, by decide +kernel⟩

set_option maxHeartbeats 3000000 in
private theorem block200 (n : ℕ) (hl : 200 ≤ n) (hu : n ≤ 210) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  interval_cases n
  · exact ⟨333433333333333333333333333333333333333333333333333333333433333333, by decide +kernel, pc1456, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨4333333333233333333333333333334333333333333333333333333333333333333, by decide +kernel, pc1458, by decide +kernel⟩
  · exact ⟨23343333333333333333333333333333333233333333333333333333333333333333, by decide +kernel, pc1459, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨23433333333433333333333333333333333333333333333333333333333333333333, by decide +kernel, pc1460, by decide +kernel⟩
  · exact ⟨33333333333333333433333333333333333333333333333334333333333333333333, by decide +kernel, pc1461, by decide +kernel⟩
  · exact (h (by decide)).elim
  · exact ⟨443333333333333333333332333333333333333333333333333333333333333333333, by decide +kernel, pc1463, by decide +kernel⟩
  · exact ⟨333333333333333333343333333333333333333343333333333333333333333333333, by decide +kernel, pc1462, by decide +kernel⟩
  · exact (h (by decide)).elim

theorem small_witness (n : ℕ) (hn : 4 < n) (hm : n ≤ 210) (h : n % 3 ≠ 0) :
    ∃ p < 10^n, Nat.Prime p ∧ dsum p = n ∧ 125 * 3^n < 243 * dprod p ^ 3 := by
  by_cases hn19 : n ≤ 19
  · exact block5 n (by omega) hn19 h
  by_cases hn34 : n ≤ 34
  · exact block20 n (by omega) hn34 h
  by_cases hn49 : n ≤ 49
  · exact block35 n (by omega) hn49 h
  by_cases hn64 : n ≤ 64
  · exact block50 n (by omega) hn64 h
  by_cases hn79 : n ≤ 79
  · exact block65 n (by omega) hn79 h
  by_cases hn94 : n ≤ 94
  · exact block80 n (by omega) hn94 h
  by_cases hn109 : n ≤ 109
  · exact block95 n (by omega) hn109 h
  by_cases hn124 : n ≤ 124
  · exact block110 n (by omega) hn124 h
  by_cases hn139 : n ≤ 139
  · exact block125 n (by omega) hn139 h
  by_cases hn154 : n ≤ 154
  · exact block140 n (by omega) hn154 h
  by_cases hn169 : n ≤ 169
  · exact block155 n (by omega) hn169 h
  by_cases hn184 : n ≤ 184
  · exact block170 n (by omega) hn184 h
  by_cases hn199 : n ≤ 199
  · exact block185 n (by omega) hn199 h
  exact block200 n (by omega) hm h

/-- Sum 3k+1. A prime reaching the product of five 2s and k−3 threes suffices.
The witness may also be at the absolute maximum. -/
def H1 : Prop := ∀ k : ℕ, 70 ≤ k → ∃ p : ℕ, Nat.Prime p ∧ dsum p = 3*k+1 ∧
    32 * 3^(k-3) ≤ dprod p

/-- Sum 3k+2. The corresponding product threshold has four 2s and k−2 threes. -/
def H2 : Prop := ∀ k : ℕ, 70 ≤ k → ∃ p : ℕ, Nat.Prime p ∧ dsum p = 3*k+2 ∧
    16 * 3^(k-2) ≤ dprod p

theorem all_witnesses (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 4 < n) (h : n % 3 ≠ 0) :
    (S n).Nonempty ∧ ∀ q ∈ S n, ∀ d ∈ Nat.digits 10 q, d = 2 ∨ d = 3 ∨ d = 4 := by
  by_cases hm : n ≤ 210
  · obtain ⟨p,hp,hpr,hs,hb⟩ := small_witness n hn hm h
    exact witness_dominates n p hp hpr hs hb
  have hk : 70 ≤ n/3 := by omega
  rcases (show n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 by omega) with he|he
  · obtain ⟨p,hp,hs,hb⟩ := h₁ _ hk
    have hpos : 0 < dprod p := lt_of_lt_of_le (by positivity) hb
    have hsn := hs.trans he.symm
    apply witness_dominates n p (prod_pos_size _ _ hsn hpos) hp hsn
    have hh := threshold (n/3-3) 5 (dprod p) (by decide) hb
    rwa [show 2*5 + 3*(n/3-3) = n by omega] at hh
  · obtain ⟨p,hp,hs,hb⟩ := h₂ _ hk
    have hpos : 0 < dprod p := lt_of_lt_of_le (by positivity) hb
    have hsn := hs.trans he.symm
    apply witness_dominates n p (prod_pos_size _ _ hsn hpos) hp hsn
    have hh := threshold (n/3-2) 4 (dprod p) (by decide) hb
    rwa [show 2*4 + 3*(n/3-2) = n by omega] at hh

theorem main : H1 → H2 → OMA.R_oeis_a265433_R1.H2 := by
  intro h₁ h₂ n hn h _
  exact (all_witnesses h₁ h₂ n hn h).2

end OMA.R_oeis_a265433_R1_H2_R1
