import OMAReductions.R_OeisA245211_conjecture_R1_H1_R2_H2_R1
import Mathlib

/-! Step OeisA245211.conjecture.R1.H1.R2.H2.R1.H1: `n = m p` with `m` powerful, `p ∤ m` prime, `gcd(m, F(m)) = 1`,
`m ∣ 2p+1` and `D ∣ K`, where `F(x) = ∑_{d ∣ x} d τ(d)`, `K = 2τ(m)+1` and `D = K m - 2F(m) ≥ 1`. No such `n` is a
fixed point.

The fixed-point equation gives `p D = F(m)`, and `D ∣ K` gives `D ≤ K`.
* `m = 1`: the equation reads `2p+1 = 3p`.
* Otherwise take a prime `r ∣ m` and write `m = r^a s` with `r ∤ s`. Then `a ≥ 2` and `2F(m) < K m`, together with
  `F(r^a) ≥ (a+1) r^a + a r^(a-1)` and `F(s) ≥ s τ(s)`, forces `r > 2a τ(s)`, hence `r^a > 2(a+1)τ(s) + 1 = K`
  (`prime_bound`, `pow_gt_K`, `split_at`).
* `s = 1` (`m = r^a`): `D (r-1)^2 + 2 = r^a ((r-1)^2 - 2a(r-1) + 2)` leaves no `1 ≤ D ∣ 2a+3` (`primepow_none`).
* `s > 1`: take a prime `t ∣ s`; the same split at `t` gives `t^b ∣ s` with `t^b > K`. So `F(r^a) ≥ r^a > K ≥ D` and
  `F(s) ≥ s ≥ t^b > K ≥ D`, while `p D = F(r^a) F(s)` with `p` prime: impossible (`no_split`). -/

namespace A245211PowerfulCoprime

open Finset OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1

theorem sum_closedP (r e : ℕ) :
    ((r : ℤ) - 1) ^ 2 * (((∑ j ∈ range (e + 1), (j + 1) * r ^ j : ℕ)) : ℤ) =
      ((e : ℤ) + 1) * (r : ℤ) ^ 2 * (r : ℤ) ^ e - ((e : ℤ) + 2) * r * (r : ℤ) ^ e + 1 := by
  induction e with
  | zero => simp; ring
  | succ k ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    rw [mul_add, ih]
    ring

/-- Integer core: `2 F + D = (2a+3) r^a`, `a ≥ 2`, `1 ≤ D`, `D ∣ 2a+3` is impossible. -/
theorem primepow_core (R Fn D : ℤ) (a : ℕ) (hR : 2 ≤ R) (ha : 2 ≤ a)
    (hFn : (R - 1) ^ 2 * Fn = ((a : ℤ) + 1) * R ^ 2 * R ^ a - ((a : ℤ) + 2) * R * R ^ a + 1)
    (hD1 : 1 ≤ D) (hDK : D ∣ 2 * (a : ℤ) + 3) (hE : 2 * Fn + D = (2 * (a : ℤ) + 3) * R ^ a) : False := by
  have hD2 : D ≤ 2 * (a : ℤ) + 3 := Int.le_of_dvd (by positivity) hDK
  have hid : D * (R - 1) ^ 2 + 2 = R ^ a * ((R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2) := by
    linear_combination ((R - 1) ^ 2 : ℤ) * hE - 2 * hFn
  have hN2 : R ^ 2 ≤ R ^ a := pow_le_pow_right₀ (by linarith) ha
  have hNpos : 0 < R ^ a := by positivity
  have hA : (2 : ℤ) ≤ a := by exact_mod_cast ha
  rcases lt_trichotomy R (2 * (a : ℤ) + 1) with h | h | h
  · -- bracket ≤ 0
    have hB : (R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2 ≤ 0 := by
      rcases eq_or_lt_of_le hR with h2 | h2
      · rw [← h2]; nlinarith
      · nlinarith
    have : R ^ a * ((R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hNpos.le hB
    nlinarith [sq_nonneg (R - 1)]
  · -- R = 2a+1: then D (R-1)^2 + 2 = 2 R^a
    have hid2 : D * (R - 1) ^ 2 + 2 = 2 * R ^ a := by rw [hid, h]; ring
    rcases eq_or_lt_of_le ha with h2 | h3
    · subst h2
      have hR5 : R = 5 := by rw [h]; norm_num
      subst hR5
      have hD3 : D = 3 := by nlinarith
      subst hD3
      norm_num at hDK
    · have hN3 : R ^ 3 ≤ R ^ a := pow_le_pow_right₀ (by linarith) h3
      have h4 : D * (R - 1) ^ 2 ≤ (R + 2) * (R - 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      nlinarith
  · -- bracket ≥ R + 1
    have hB : R + 1 ≤ (R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2 := by nlinarith
    have h1 : R ^ a * (R + 1) ≤ R ^ a * ((R - 1) ^ 2 - 2 * (a : ℤ) * (R - 1) + 2) :=
      mul_le_mul_of_nonneg_left hB hNpos.le
    have h2 : R ^ 2 * (R + 1) ≤ R ^ a * (R + 1) := mul_le_mul_of_nonneg_right hN2 (by linarith)
    have h3 : D * (R - 1) ^ 2 ≤ (R + 1) * (R - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith

theorem full_prime_powC {r e : ℕ} (hr : r.Prime) :
    (∑ d ∈ (r ^ e).divisors, d * d.divisors.card) = ∑ j ∈ range (e + 1), (j + 1) * r ^ j := by
  simp [Nat.divisors_prime_pow hr, mul_comm]

/-- Prime powers: for `m = r^a`, `a ≥ 2`, `2 F(m) + D = (2 τ(m) + 1) m` with `1 ≤ D ∣ 2 τ(m) + 1` is impossible. -/
theorem primepow_none (r a D : ℕ) (hr : r.Prime) (ha : 2 ≤ a) (hD1 : 1 ≤ D) (hDK : D ∣ 2 * (r ^ a).divisors.card + 1)
    (hE : 2 * (∑ d ∈ (r ^ a).divisors, d * d.divisors.card) + D = (2 * (r ^ a).divisors.card + 1) * r ^ a) : False := by
  have hc : (r ^ a).divisors.card = a + 1 := by simp [Nat.divisors_prime_pow hr]
  rw [hc, full_prime_powC hr] at hE
  rw [hc] at hDK
  exact primepow_core r _ D a (by exact_mod_cast hr.two_le) ha (sum_closedP r a) (by exact_mod_cast hD1)
    (by exact_mod_cast hDK) (by exact_mod_cast hE)

/-- `x τ(x) ≤ F(x)`. -/
theorem F_ge (x : ℕ) (hx : 0 < x) : x * x.divisors.card ≤ ∑ d ∈ x.divisors, d * d.divisors.card :=
  single_le_sum (f := fun d => d * d.divisors.card) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self x hx.ne')

theorem F_ge_self (x : ℕ) (hx : 0 < x) : x ≤ ∑ d ∈ x.divisors, d * d.divisors.card :=
  (Nat.le_mul_of_pos_right x (card_pos.2 (Nat.nonempty_divisors.2 hx.ne'))).trans (F_ge x hx)

/-- `F(r^(k+2)) ≥ (k+2) r^(k+1) + (k+3) r^(k+2)`. -/
theorem Fpow_lower (r k : ℕ) (hr : r.Prime) :
    (k + 1 + 1) * r ^ (k + 1) + (k + 2 + 1) * (r ^ (k + 1) * r) ≤
      ∑ d ∈ (r ^ (k + 1 + 1)).divisors, d * d.divisors.card := by
  rw [full_prime_powC hr, sum_range_succ, sum_range_succ, pow_succ r (k + 1)]
  omega

theorem tau_split (r a s : ℕ) (hr : r.Prime) (hrs : ¬ r ∣ s) :
    (r ^ a * s).divisors.card = (a + 1) * s.divisors.card := by
  rw [Nat.Coprime.card_divisors_mul ((hr.coprime_iff_not_dvd.2 hrs).pow_left a)]
  simp [Nat.divisors_prime_pow hr]

/-- If `m = r^a s` (`r ∤ s`, `a ≥ 2`) satisfies `2F(m) < K m`, then `r > 2a τ(s)`. -/
theorem prime_bound (r a s : ℕ) (hr : r.Prime) (hrs : ¬ r ∣ s) (hs : 0 < s) (ha : 2 ≤ a)
    (hlt : 2 * (∑ d ∈ (r ^ a * s).divisors, d * d.divisors.card) <
      (2 * (r ^ a * s).divisors.card + 1) * (r ^ a * s)) :
    2 * a * s.divisors.card < r := by
  rw [mom_mul' ((hr.coprime_iff_not_dvd.2 hrs).pow_left a), tau_split r a s hr hrs] at hlt
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 + 1 := ⟨a - 2, by omega⟩
  have := Nat.mul_le_mul (Fpow_lower r k hr) (F_ge s hs)
  rw [pow_succ r (k + 1)] at hlt this
  by_contra! hcon
  linarith [Nat.mul_le_mul_right (r ^ (k + 1) * s) hcon]

/-- `r > 2a τ(s)` with `a ≥ 2` gives `r^a > 2(a+1) τ(s) + 1`. -/
theorem pow_gt_K (r a T : ℕ) (ha : 2 ≤ a) (hT : 1 ≤ T) (h : 2 * a * T < r) : 2 * ((a + 1) * T) + 1 < r ^ a := by
  have hr1 : 1 ≤ r := by nlinarith
  have h2 : r ^ 2 ≤ r ^ a := Nat.pow_le_pow_right hr1 ha
  have h3 : 2 * ((a + 1) * T) + 1 < r * r := by nlinarith
  nlinarith [sq r]

/-- The prime-power decomposition `m = r^a s` at a prime `r ∣ m` of a powerful `m`, with `a ≥ 2` and `K < r^a`. -/
theorem split_at (m r : ℕ) (hm : 0 < m) (hr : r.Prime) (hrd : r ∣ m) (hpow : ∀ q : ℕ, q.Prime → q ∣ m → q^2 ∣ m)
    (hlt : 2 * (∑ d ∈ m.divisors, d * d.divisors.card) < (2 * m.divisors.card + 1) * m) :
    ∃ a s : ℕ, m = r ^ a * s ∧ ¬ r ∣ s ∧ 0 < s ∧ 2 ≤ a ∧ 2 * m.divisors.card + 1 < r ^ a := by
  have ha := (hr.pow_dvd_iff_le_factorization hm.ne').mp (hpow r hr hrd)
  have hrs := Nat.not_dvd_ordCompl hr hm.ne'
  have hs := Nat.ordCompl_pos r hm.ne'
  have hms := (Nat.ordProj_mul_ordCompl_eq_self m r).symm
  generalize m.factorization r = a at ha hms hrs hs
  generalize m / r ^ a = s at hms hrs hs
  subst hms
  rw [tau_split r a s hr hrs]
  exact ⟨a, s, rfl, hrs, hs, ha, pow_gt_K r a _ ha (card_pos.2 (Nat.nonempty_divisors.2 hs.ne'))
    (prime_bound r a s hr hrs hs ha hlt)⟩

/-- `p D = A B` with `p` prime and `0 < D < A, B` is impossible. -/
theorem no_split {p D A B : ℕ} (hp : p.Prime) (h : p * D = A * B) (hD : 0 < D) (hA : D < A) (hB : D < B) :
    False := by
  rcases hp.dvd_mul.1 ⟨D, h.symm⟩ with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact hB.not_ge (Nat.le_of_dvd hD ⟨x, Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (by ring))⟩)
  · exact hA.not_ge (Nat.le_of_dvd hD ⟨x, Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (by ring))⟩)

end A245211PowerfulCoprime

open A245211PowerfulCoprime OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1 in
theorem OMA.solution : OMA.R_OeisA245211_conjecture_R1_H1_R2_H2_R1.H1 := by
  intro m p hp hmp hpow hm hs hc hmdvd hlt hDK ha
  have E := fixed_eq hp hmp hm ha
  have hp2 := hp.two_le
  rcases eq_or_ne m 1 with rfl | hm1
  · simp at E; omega
  generalize hD : (2 * m.divisors.card + 1) * m - 2 * ∑ d ∈ m.divisors, d * d.divisors.card = D at hDK
  have hE : 2 * (∑ d ∈ m.divisors, d * d.divisors.card) + D = (2 * m.divisors.card + 1) * m := by omega
  have hpD : p * D = ∑ d ∈ m.divisors, d * d.divisors.card := by nlinarith
  have hDle := Nat.le_of_dvd (by omega) hDK
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨a, s, hms, hrs, hs0, ha2, hKa⟩ := split_at m r hm hr hrd hpow hlt
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [mul_one] at hms
    subst hms
    exact primepow_none r a D hr ha2 (by omega) hDK hE
  -- a prime `t ∣ s`: its full power `t^b > K` divides `s`
  obtain ⟨t, ht, hts⟩ := Nat.exists_prime_and_dvd hs1
  obtain ⟨b, s', hms', -, -, -, hKb⟩ := split_at m t hm ht (hts.trans (Dvd.intro_left _ hms.symm)) hpow hlt
  have := (Nat.le_of_dvd hs0 ((Nat.Coprime.pow b a ((Nat.coprime_primes ht hr).2 fun h => hrs (h ▸ hts))).dvd_of_dvd_mul_left
    (Dvd.intro _ (hms'.symm.trans hms)))).trans (F_ge_self s hs0)
  have := F_ge_self _ (pow_pos hr.pos a)
  rw [hms, mom_mul' ((hr.coprime_iff_not_dvd.2 hrs).pow_left a)] at hpD
  exact no_split hp hpD (by omega) (by omega) (by omega)
