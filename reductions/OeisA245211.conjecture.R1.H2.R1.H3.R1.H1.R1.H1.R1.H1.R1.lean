import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1 (`n = m p q`, `m = r^a s^b` with two primes,
`gcd(m, F m) = 1`, some prime of `m` at most `4K`). Removes the unconditional infinite family
**`K = 4 (a+1)(b+1) + 1` prime and `a, b ≥ 2`**. From `gcd(m, F m) = 1`: `F(r^a) = P w₁`, `F(s^b) = Q w₂` with
`{P, Q} = {p, q}`, `w₁ w₂ ∣ K` and `(2 F(r^a) + w₁)(2 F(s^b) + w₂) = K r^a s^b`. Since `F(t^e) ≡ 1 (mod t)`,
`r ∣ 2 F(r^a) + w₁` forces `r ∣ w₁ + 2`. With `K` prime, `(w₁, w₂)` is `(1, 1)`, `(K, 1)` or `(1, K)`:
`(1, 1)` gives `2P + 1 = x s^b`, `2Q + 1 = y r^a`, `x y = K`, so one of `2P+1`, `2Q+1` is a prime power with exponent
`≥ 2`, and `(t^j - 1)/2` is never prime then; `(K, 1)` gives `2Q + 1 = r^j`, and `j = 1` would make `r ∣ K + 2`
although `r = 2 F(s^b) + 1 > K + 2`. The rest is split by `K` not prime (H1) and `K` prime with an exponent `1` (H2).
-/

open Finset

namespace OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1

open OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1

/-- `2 Q + 1 = t ^ j` with `t ≥ 5` odd and `j ≥ 2` leaves `Q` composite: `Q = ((t-1)/2) · (t^j - 1)/(t - 1)`. -/
theorem not_prime_of_pow (t j Q : ℕ) (ht : 5 ≤ t) (hto : Odd t) (hj : 2 ≤ j) (hQ : 2 * Q + 1 = t ^ j) :
    ¬ Q.Prime := by
  intro hQp
  obtain ⟨h, rfl⟩ := hto
  have hdvd : (2 * h + 1) - 1 ∣ (2 * h + 1) ^ j - 1 ^ j := Nat.sub_dvd_pow_sub_pow _ _ _
  rw [one_pow, Nat.add_sub_cancel] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hpow : (2 * h + 1) ^ 2 ≤ (2 * h + 1) ^ j := Nat.pow_le_pow_right (by omega) hj
  have hsq : (2 * h + 1) ^ 2 = 4 * (h * h) + 4 * h + 1 := by ring
  generalize hT : (2 * h + 1) ^ j = T at hQ hc hpow
  generalize hW : 2 * h * c = W at hc
  have e1 : 2 * Q = 2 * (h * c) := by
    have : W = 2 * (h * c) := by rw [← hW]; ring
    omega
  have hQc : Q = h * c := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) e1
  have hc2 : 2 ≤ c := by
    by_contra hlt
    push Not at hlt
    have h1 : h * c ≤ h := by
      calc h * c ≤ h * 1 := Nat.mul_le_mul_left h (by omega)
        _ = h := by ring
    have h2 : W ≤ 2 * h := by
      have : W = 2 * (h * c) := by rw [← hW]; ring
      omega
    have h3 : h ≤ h * h := Nat.le_mul_self h
    omega
  rw [hQc] at hQp
  rcases Nat.prime_mul_iff.mp hQp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega

/-- `r ∣ 2 A + w` with `A ≡ 1 (mod r)` forces `r ∣ w + 2`. -/
theorem dvd_two_add (r A w M : ℕ) (hA : A = r * M + 1) (h : r ∣ 2 * A + w) : r ∣ w + 2 := by
  have e : 2 * A + w = r * (2 * M) + (w + 2) := by rw [hA]; ring
  rw [e] at h
  exact (Nat.dvd_add_right ⟨2 * M, rfl⟩).mp h

/-- `(w₁, w₂) = (K, 1)`: `2 B + 1 = 2 Q + 1` is a power `r ^ j` of `r` (it is coprime to `s`). `j ≥ 2` makes `Q`
composite; `j = 1` makes `r ∣ 2 P + 1`, so `r ∣ K + 2`, but `r = 2 B + 1 > K + 2`. -/
theorem case_K1 (r s a b A B P Q K : ℕ) (hr : r.Prime) (hs : s.Prime) (ha : 2 ≤ a)
    (hK0 : 0 < K) (hsK : K < 2 * s) (hr5 : 5 ≤ r) (hs5 : 5 ≤ s)
    (hAr : ∃ M, A = r * M + 1) (hBs : ∃ M, B = s * M + 1) (hBge : 2 * s + 1 ≤ B) (hQ : Q.Prime)
    (hX : 2 * A + K = K * (2 * P + 1)) (hY : 2 * B + 1 = 2 * Q + 1)
    (heq : (2 * A + K) * (2 * B + 1) = K * r ^ a * s ^ b) : False := by
  obtain ⟨MA, hMA⟩ := hAr
  obtain ⟨MB, hMB⟩ := hBs
  have hsY : ¬ s ∣ 2 * B + 1 := by
    intro h
    have : s ∣ 1 + 2 := dvd_two_add s B 1 MB hMB h
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have e1 : (2 * P + 1) * (2 * B + 1) = r ^ a * s ^ b := by
    have h : K * ((2 * P + 1) * (2 * B + 1)) = K * (r ^ a * s ^ b) := by
      rw [← mul_assoc, ← hX, heq]; ring
    exact Nat.eq_of_mul_eq_mul_left hK0 h
  have hcop : Nat.Coprime (s ^ b) (2 * B + 1) :=
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsY)
  have hsP : s ^ b ∣ 2 * P + 1 := hcop.dvd_of_dvd_mul_right ⟨r ^ a, by rw [e1]; ring⟩
  obtain ⟨c, hc⟩ := hsP
  have e2 : c * (2 * B + 1) = r ^ a := by
    have h : s ^ b * (c * (2 * B + 1)) = s ^ b * r ^ a := by
      rw [← mul_assoc, ← hc, e1]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hs.pos b) h
  obtain ⟨j, hj, hjY⟩ := (Nat.dvd_prime_pow hr).mp (Dvd.intro_left c e2)
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · rw [pow_zero] at hjY; omega
    · rw [pow_one] at hjY
      -- `c r = r ^ a`, so `r ∣ c`, so `r ∣ 2 P + 1`
      have hrc : r ∣ c := by
        have h : c * r = r ^ (a - 1) * r := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a), ← e2, hjY]
        have hc' : c = r ^ (a - 1) := Nat.eq_of_mul_eq_mul_right hr.pos h
        rw [hc']; exact dvd_pow_self r (by omega)
      have hrP : r ∣ 2 * A + K := by
        rw [hX, hc]; exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hrc _) _
      have h3 := Nat.le_of_dvd (by omega) (dvd_two_add r A K MA hMA hrP)
      omega
  · have hro : Odd r := hr.odd_of_ne_two (by omega)
    exact not_prime_of_pow r j Q hr5 hro hj2 (by rw [← hY, hjY]) hQ

/-- `(w₁, w₂) = (1, 1)`: `r ∤ 2 A + 1` and `s ∤ 2 B + 1`, so `2 A + 1 = x s^b` and `2 B + 1 = y r^a` with `x y = K`;
`K` prime makes `2 P + 1` or `2 Q + 1` a pure power with exponent at least `2`. -/
theorem case_11 (r s a b A B P Q K : ℕ) (hr : r.Prime) (hs : s.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hK : K.Prime) (hr5 : 5 ≤ r) (hs5 : 5 ≤ s)
    (hAr : ∃ M, A = r * M + 1) (hBs : ∃ M, B = s * M + 1) (hP : P.Prime) (hQ : Q.Prime)
    (hX : 2 * A + 1 = 2 * P + 1) (hY : 2 * B + 1 = 2 * Q + 1)
    (heq : (2 * A + 1) * (2 * B + 1) = K * r ^ a * s ^ b) : False := by
  obtain ⟨MA, hMA⟩ := hAr
  obtain ⟨MB, hMB⟩ := hBs
  have hrX : ¬ r ∣ 2 * A + 1 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) (dvd_two_add r A 1 MA hMA h)
    omega
  have hsY : ¬ s ∣ 2 * B + 1 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) (dvd_two_add s B 1 MB hMB h)
    omega
  have cr : Nat.Coprime (r ^ a) (2 * A + 1) :=
    Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrX)
  have cs : Nat.Coprime (s ^ b) (2 * B + 1) :=
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hs).mpr hsY)
  obtain ⟨y, hy⟩ : r ^ a ∣ 2 * B + 1 := cr.dvd_of_dvd_mul_left ⟨K * s ^ b, by rw [heq]; ring⟩
  obtain ⟨x, hx⟩ : s ^ b ∣ 2 * A + 1 := cs.dvd_of_dvd_mul_right ⟨K * r ^ a, by rw [heq]; ring⟩
  have hxy : x * y = K := by
    have h : (r ^ a * s ^ b) * (x * y) = (r ^ a * s ^ b) * K := by
      have : (2 * A + 1) * (2 * B + 1) = (r ^ a * s ^ b) * (x * y) := by rw [hx, hy]; ring
      rw [← this, heq]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hr.pos a) (pow_pos hs.pos b)) h
  have hso : Odd s := hs.odd_of_ne_two (by omega)
  have hro : Odd r := hr.odd_of_ne_two (by omega)
  rcases hK.eq_one_or_self_of_dvd x ⟨y, hxy.symm⟩ with h1 | h1
  · subst h1
    exact not_prime_of_pow s b P hs5 hso hb (by rw [← hX, hx, mul_one]) hP
  · have hy1 : y = 1 := by
      have h : x * y = x * 1 := by rw [mul_one, hxy, h1]
      exact Nat.eq_of_mul_eq_mul_left (by rw [h1]; exact hK.pos) h
    subst hy1
    exact not_prime_of_pow r a Q hr5 hro ha (by rw [← hY, hy, mul_one]) hQ

/-- The pair equation `(2 A + w₁)(2 B + w₂) = K r^a s^b` with `A = P w₁`, `B = Q w₂`, `w₁ w₂ ∣ K`, `K` prime and
both exponents at least `2` has no solution. -/
theorem pair_Kprime (r s a b A B P Q w1 w2 K : ℕ) (hr : r.Prime) (hs : s.Prime) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hK : K.Prime) (hrK : K < 2 * r) (hsK : K < 2 * s) (hK9 : 9 ≤ K)
    (hAr : ∃ M, A = r * M + 1) (hBs : ∃ M, B = s * M + 1) (hAge : 2 * r + 1 ≤ A) (hBge : 2 * s + 1 ≤ B)
    (hP : P.Prime) (hQ : Q.Prime) (hA1 : A = P * w1) (hB1 : B = Q * w2) (hw : w1 * w2 ∣ K)
    (heq : (2 * A + w1) * (2 * B + w2) = K * r ^ a * s ^ b) : False := by
  have hr5 : 5 ≤ r := by omega
  have hs5 : 5 ≤ s := by omega
  rcases hK.eq_one_or_self_of_dvd w1 (Dvd.dvd.trans (Dvd.intro w2 rfl) hw) with h1 | h1
  · subst h1
    rw [one_mul] at hw
    rcases hK.eq_one_or_self_of_dvd w2 hw with h2 | h2
    · subst h2
      exact case_11 r s a b A B P Q K hr hs ha hb hK hr5 hs5 hAr hBs hP hQ
        (by rw [hA1]; ring) (by rw [hB1]; ring) heq
    · subst h2
      exact case_K1 s r b a B A Q P w2 hs hr hb hK.pos hrK hs5 hr5 hBs hAr hAge hP
        (by rw [hB1]; ring) (by rw [hA1]; ring)
        (by calc (2 * B + w2) * (2 * A + 1) = (2 * A + 1) * (2 * B + w2) := by ring
          _ = w2 * r ^ a * s ^ b := heq
          _ = w2 * s ^ b * r ^ a := by ring)
  · subst h1
    have h2 : w2 = 1 := by
      have h : w1 * w2 ∣ w1 * 1 := by rw [mul_one]; exact hw
      exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left hK.pos h)
    subst h2
    exact case_K1 r s a b A B P Q w1 hr hs ha hK.pos hsK hr5 hs5 hAr hBs hBge hQ
      (by rw [hA1]; ring) (by rw [hB1]; ring) heq

/-- Two numbers above `K`, both divisible by `ℓ`, whose product divides `K ℓ o`. -/
theorem two_same (K l o X Y : ℕ) (hl : l.Prime) (ho : o.Prime) (hlo : l ≠ o) (hK : Odd K)
    (hKl : K < 2 * l) (hX : K < X) (hY : K < Y) (hlX : l ∣ X) (hlY : l ∣ Y)
    (hdvd : X * Y ∣ K * (l * o)) : False := by
  obtain ⟨x, rfl⟩ := hlX
  obtain ⟨y, rfl⟩ := hlY
  have h1 : l * (x * y) ∣ K * o := by
    have e1 : l * x * (l * y) = l * (l * (x * y)) := by ring
    have e2 : K * (l * o) = l * (K * o) := by ring
    rw [e1, e2] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left hl.pos hdvd
  have hlK : l ∣ K := by
    have : l ∣ K * o := (Dvd.intro _ rfl).trans h1
    rcases (Nat.Prime.dvd_mul hl).mp this with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hl ho).mp h) hlo
  obtain ⟨c, hc⟩ := hlK
  have hl2 := hl.two_le
  have hc1 : c = 1 := by
    rcases c with _ | _ | c
    · subst hc; rw [mul_zero] at hK; exact absurd hK (by decide)
    · rfl
    · exfalso; rw [hc] at hKl; nlinarith
  subst hc1
  rw [mul_one] at hc
  subst hc
  have h2 : x * y ∣ o := Nat.dvd_of_mul_dvd_mul_left hl.pos h1
  have hx : 1 < x := by
    by_contra h; push Not at h; interval_cases x <;> omega
  have hy : 1 < y := by
    by_contra h; push Not at h; interval_cases y <;> omega
  rcases (Nat.dvd_prime ho).mp h2 with h | h
  · have : 1 < x * y := Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl hx⟩
    omega
  · exact Nat.not_prime_mul (by omega) (by omega) (h ▸ ho)

lemma F_split (m r : ℕ) (hr : r.Prime) (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card) *
        (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card) := by
  have hcop : (r ^ m.factorization r).Coprime (m / r ^ m.factorization r) :=
    (Nat.coprime_ordCompl hr hm).pow_left _
  have h := full_mul hcop
  rwa [Nat.mul_div_cancel' (Nat.ordProj_dvd m r)] at h

lemma F_pp_not_dvd (r e : ℕ) (hr : r.Prime) :
    ¬ r ∣ ∑ d ∈ (r ^ e).divisors, d * d.divisors.card := by
  rw [full_prime_pow hr]
  obtain ⟨M, hM⟩ := sum_mod_r r e
  rw [hM]
  intro h
  have h1 : r ∣ 1 := (Nat.dvd_add_right (dvd_mul_right r M)).mp h
  exact hr.one_lt.ne' (Nat.dvd_one.mp h1)

theorem F_pow_ge (r e : ℕ) (hr : r.Prime) (he : 0 < e) :
    2 * r + 1 ≤ ∑ d ∈ (r ^ e).divisors, d * d.divisors.card := by
  rw [full_prime_pow hr]
  have hsub : Finset.range 2 ⊆ Finset.range (e + 1) := Finset.range_subset_range.mpr (by omega)
  have h2 : ∑ j ∈ Finset.range 2, (j + 1) * r ^ j = 2 * r + 1 := by
    simp [Finset.sum_range_succ]; ring
  rw [← h2]
  exact Finset.sum_le_sum_of_subset hsub

/-- The `K` prime family: `ω(m) = 2`, `gcd(m, F m) = 1`, `K = 4 τ(m) + 1` prime, both exponents at least `2`. -/
theorem no_solution_Kprime (m p q : ℕ)
    (hsp : ∀ r ∈ m.primeFactors, ¬ r ∣ (∑ d ∈ (m / r ^ m.factorization r).divisors, d * d.divisors.card))
    (hsq : ¬ Squarefree m) (hcard : m.primeFactors.card = 2)
    (hrm : ∀ r ∈ m.primeFactors, 2 * m.divisors.card < r)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hτp : 2 * m.divisors.card < p) (hτq : 2 * m.divisors.card < q)
    (hKprime : (4 * m.divisors.card + 1).Prime) (hexp : ∀ r ∈ m.primeFactors, 2 ≤ m.factorization r) :
    (∑ d ∈ m.divisors, d * d.divisors.card) * (2 * p + 1) * (2 * q + 1) ≠
      (4 * m.divisors.card + 1) * m * p * q := by
  intro hsol
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hcard)
  -- `F m` is coprime to `m`, so it divides `K p q`
  have hcop : Nat.Coprime m (∑ d ∈ m.divisors, d * d.divisors.card) := by
    apply Nat.coprime_of_dvd
    intro k hk hkm hkF
    have hkmem : k ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk, hkm, hm0.ne'⟩
    rw [F_split m k hk hm0.ne'] at hkF
    rcases (Nat.Prime.dvd_mul hk).mp hkF with h | h
    · exact F_pp_not_dvd k _ hk h
    · exact hsp k hkmem h
  have hdvd : (∑ d ∈ m.divisors, d * d.divisors.card) ∣ (4 * m.divisors.card + 1) * (p * q) := by
    have h1 : (∑ d ∈ m.divisors, d * d.divisors.card) ∣ (4 * m.divisors.card + 1) * (p * q) * m := by
      refine ⟨(2 * p + 1) * (2 * q + 1), ?_⟩
      symm; rw [← mul_assoc, hsol]; ring
    exact hcop.symm.dvd_of_dvd_mul_right h1
  -- the two primes
  obtain ⟨r, s, hrs, hpf⟩ := Finset.card_eq_two.mp hcard
  have hrmem : r ∈ m.primeFactors := by rw [hpf]; simp
  have hsmem : s ∈ m.primeFactors := by rw [hpf]; simp
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hs := Nat.prime_of_mem_primeFactors hsmem
  have hτ : m.divisors.card = (m.factorization r + 1) * (m.factorization s + 1) := by
    rw [Nat.card_divisors hm0.ne', hpf, Finset.prod_pair hrs]
  have hmrs : m = r ^ m.factorization r * s ^ m.factorization s := by
    have h := Nat.prod_factorization_pow_eq_self hm0.ne'
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hrs] at h
    exact h.symm
  have hFm : (∑ d ∈ m.divisors, d * d.divisors.card) =
      (∑ d ∈ (r ^ m.factorization r).divisors, d * d.divisors.card) *
        (∑ d ∈ (s ^ m.factorization s).divisors, d * d.divisors.card) := by
    have hc : (r ^ m.factorization r).Coprime (s ^ m.factorization s) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hr hs).mpr hrs)
    have h := full_mul hc
    rwa [← hmrs] at h
  have ha : 0 < m.factorization r := hr.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hrmem)
  have hb : 0 < m.factorization s := hs.factorization_pos_of_dvd hm0.ne' (Nat.dvd_of_mem_primeFactors hsmem)
  have hab : 2 ≤ m.factorization r ∨ 2 ≤ m.factorization s := by
    by_contra h
    push Not at h
    apply hsq
    have e : m = r * s := by
      rw [hmrs, show m.factorization r = 1 by omega, show m.factorization s = 1 by omega, pow_one, pow_one]
    rw [e]
    exact Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hr hs).mpr hrs, hr.prime.squarefree, hs.prime.squarefree⟩
  set a := m.factorization r with hadef
  set b := m.factorization s with hbdef
  set A := ∑ d ∈ (r ^ a).divisors, d * d.divisors.card with hAdef
  set B := ∑ d ∈ (s ^ b).divisors, d * d.divisors.card with hBdef
  set K := 4 * (a + 1) * (b + 1) + 1 with hKdef
  have hKτ : 4 * m.divisors.card + 1 = K := by rw [hτ, hKdef]; ring
  rw [hKτ, hFm] at hdvd
  rw [hKτ, hFm] at hsol
  have hτ2 : 2 * m.divisors.card = 2 * (a + 1) * (b + 1) := by rw [hτ]; ring
  have hrA : K < A := by
    have := F_pow_ge r a hr ha
    have := hrm r hrmem
    omega
  have hsB : K < B := by
    have := F_pow_ge s b hs hb
    have := hrm s hsmem
    omega
  have hKp : K < 2 * p := by omega
  have hKq : K < 2 * q := by omega
  have hKo : Odd K := ⟨2 * (a + 1) * (b + 1), by rw [hKdef]; ring⟩
  have ha2 : 2 ≤ a := hexp r hrmem
  have hb2 : 2 ≤ b := hexp s hsmem
  have hKpr : K.Prime := by rw [← hKτ]; exact hKprime
  have hrK : K < 2 * r := by have := hrm r hrmem; omega
  have hsK : K < 2 * s := by have := hrm s hsmem; omega
  have hK9 : 9 ≤ K := by
    have : 1 ≤ (a + 1) * (b + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hKdef]; nlinarith
  have hAr : ∃ M, A = r * M + 1 := by rw [hAdef, full_prime_pow hr]; exact sum_mod_r r a
  have hBs : ∃ M, B = s * M + 1 := by rw [hBdef, full_prime_pow hs]; exact sum_mod_r s b
  have hAge : 2 * r + 1 ≤ A := F_pow_ge r a hr ha
  have hBge : 2 * s + 1 ≤ B := F_pow_ge s b hs hb
  have lab : ∀ Z : ℕ, K < Z → Z ∣ K * (p * q) → p ∣ Z ∨ q ∣ Z := by
    intro Z hZ hZd
    by_contra hcon
    push Not at hcon
    have hcp : Z.Coprime p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hcon.1)
    have hcq : Z.Coprime q := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq).mpr hcon.2)
    have hZK : Z ∣ K := (Nat.Coprime.mul_right hcp hcq).dvd_of_dvd_mul_right hZd
    exact absurd (Nat.le_of_dvd (by omega) hZK) (by omega)
  have dA : A ∣ K * (p * q) := (Dvd.intro B rfl).trans hdvd
  have dB : B ∣ K * (p * q) := (Dvd.intro_left A rfl).trans hdvd
  have hpq0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hE : A * B * (2 * p + 1) * (2 * q + 1) = K * (r ^ a * s ^ b) * p * q := by
    rw [hsol, ← hmrs]
  -- `w₁ w₂ ∣ K` and the pair equation, for either placement of `p`, `q`
  have finish : ∀ (P Q w1 w2 : ℕ), P.Prime → Q.Prime → 0 < P * Q → A = P * w1 → B = Q * w2 →
      A * B * (2 * P + 1) * (2 * Q + 1) = K * (r ^ a * s ^ b) * P * Q → A * B ∣ K * (P * Q) → False := by
    intro P Q w1 w2 hP hQ hPQ hA1 hB1 hE' hd'
    have hw : w1 * w2 ∣ K := by
      have : (P * Q) * (w1 * w2) ∣ (P * Q) * K := by
        have e1 : A * B = (P * Q) * (w1 * w2) := by rw [hA1, hB1]; ring
        have e2 : K * (P * Q) = (P * Q) * K := by ring
        rw [← e1, ← e2]; exact hd'
      exact Nat.dvd_of_mul_dvd_mul_left hPQ this
    refine pair_Kprime r s a b A B P Q w1 w2 K hr hs ha2 hb2 hKpr hrK hsK hK9 hAr hBs hAge hBge
      hP hQ hA1 hB1 hw ?_
    have h1 : (P * Q) * ((2 * A + w1) * (2 * B + w2)) = (P * Q) * (K * r ^ a * s ^ b) := by
      have e : (P * Q) * ((2 * A + w1) * (2 * B + w2)) = A * B * (2 * P + 1) * (2 * Q + 1) := by
        rw [hA1, hB1]; ring
      rw [e, hE']; ring
    have h2 := Nat.eq_of_mul_eq_mul_left hPQ h1
    rw [h2]
  rcases lab A hrA dA with hpA | hqA <;> rcases lab B hsB dB with hpB | hqB
  · exact two_same K p q A B hp hq hpq hKo hKp hrA hsB hpA hpB hdvd
  · obtain ⟨w1, hw1⟩ := hpA
    obtain ⟨w2, hw2⟩ := hqB
    exact finish p q w1 w2 hp hq hpq0 hw1 hw2 hE hdvd
  · obtain ⟨w1, hw1⟩ := hqA
    obtain ⟨w2, hw2⟩ := hpB
    refine finish q p w1 w2 hq hp (by rw [mul_comm]; exact hpq0) hw1 hw2 (by rw [show K * (r ^ a * s ^ b) * q * p = K * (r ^ a * s ^ b) * p * q by ring, ← hE]; ring) ?_
    rw [mul_comm q p]; exact hdvd
  · exact two_same K q p A B hq hp hpq.symm hKo hKq hrA hsB hqA hqB (by rw [mul_comm q p]; exact hdvd)

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1 outside the `K` prime family, with `K` not prime. -/
def H1 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∀ r ∈ m.primeFactors, ¬ r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → m.primeFactors.card = 2 →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * K * (e + 1) * s * (F s) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ F s → m = r ^ e * s →
    16 * (e + 1) * (K * s) * (4 * F s) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * (K * s) ^ 2 *
      (4 * F s) * r ^ 6 * r ^ (c + 1)) →
  ¬ (∀ r ∈ m.primeFactors, 4 * K < r) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ F s →
    t * (K * s) < 8 * t * (F s) +
      (2 * K * s * (K * s +
        4 * F s) + 4 * F s)) →
  ¬ K.Prime →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

/-- Step OeisA245211.conjecture.R1.H2.R1.H3.R1.H1.R1.H1.R1.H1 outside the `K` prime family, with `K` prime and an
exponent `1`. -/
def H2 : Prop := ∀ m p q : ℕ, let K := 4 * m.divisors.card + 1
  let F : ℕ → ℕ := fun s => ∑ d ∈ s.divisors, d * d.divisors.card
  4 * F m < K * m →
  (∀ a b w h ρ : ℕ, a.Coprime b → m = a * b → 0 < w → w * F a = a * h + ρ →
    a * (K * m - 4 * F m) ^ 2 < 16 * w * K ^ 3 * Nat.gcd m (F m) * m ^ 2 + 8 * F b * ρ * K * m * (K * m - 4 * F m)) →
  (∀ r e s : ℕ, r.Prime → 0 < e → ¬ r ∣ s → m = r ^ e * s → ¬ r ∣ F s →
    ¬ (2 * K * s * ((r - 1) ^ 2 * K * s + 4 * F s) + 4 * F (r ^ e) * F s ≤ K * r ^ e * s ∧
      2 * (K * r ^ e * s) + r * (4 * F (r ^ e) * F s) ≤ r * (K * r ^ e * s))) →
  (∀ r ∈ m.primeFactors, ¬ r ∣ F (m / r ^ m.factorization r)) → ¬ Squarefree m → m.primeFactors.card = 2 →
  (∀ r ∈ m.primeFactors, 2 * m.divisors.card < r ∧
    (m.factorization r % 4 = 0 ∨ m.factorization r % 4 = 1)) →
  p.Prime → q.Prime → m.Coprime p → m.Coprime q → p ≠ q →
  2 * m.divisors.card < p → 2 * m.divisors.card < q →
  (m.divisors.card % 3 ≠ 2 → p % 3 = 2 ∧ q % 3 = 2 ∧
    ∀ r ∈ m.primeFactors, m.factorization r % 6 ≠ 5 ∧
      (m.factorization r = 1 → r % 3 = 2)) →
  (∀ r e s : ℕ, r.Prime → 3 ≤ e → ¬ r ∣ s → m = r ^ e * s →
    r < 128 * K * (e + 1) * s * (F s) + 2) →
  (∀ r e s c : ℕ, r.Prime → ¬ r ∣ s → ¬ r ∣ F s → m = r ^ e * s →
    16 * (e + 1) * (K * s) * (4 * F s) < r ^ c →
    r ^ e ≤ 64 * (e + 1) * (K * s) ^ 2 *
      (4 * F s) * r ^ 6 * r ^ (c + 1)) →
  ¬ (∀ r ∈ m.primeFactors, 4 * K < r) →
  (∀ s t : ℕ, t.Prime → ¬ t ∣ s → m = s * t → ¬ t ∣ F s →
    t * (K * s) < 8 * t * (F s) +
      (2 * K * s * (K * s +
        4 * F s) + 4 * F s)) →
  K.Prime → (∃ r ∈ m.primeFactors, m.factorization r < 2) →
  (F m) * (2 * p + 1) * (2 * q + 1) ≠
    K * m * p * q

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 m p q K F h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hnot hfam
  by_cases hK : K.Prime
  swap
  · exact h1 m p q h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hnot hfam hK
  by_cases hE : ∃ r ∈ m.primeFactors, m.factorization r < 2
  · exact h2 m p q h4 h8 h7 hsp hsq hcard hrm hp hq hmp hmq hpq hτp hτq h3 h16 h17 hnot hfam hK hE
  push Not at hE
  exact no_solution_Kprime m p q hsp hsq hcard (fun r hr => (hrm r hr).1) hp hq hpq hτp hτq hK hE

end OMA.R_OeisA245211_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
