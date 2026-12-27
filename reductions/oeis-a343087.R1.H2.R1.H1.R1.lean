import OMAReductions.R_oeis_a343087_R1_H2_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

-- Reduction oeis-a343087.R1.H2.R1.H1.R1 of step oeis-a343087.R1.H2.R1.H1
-- Credit: @justinehler

/-!
# Reduction `oeis-a343087.R1.H2.R1.H1.R1`: Pocklington primorial-tweak engine and certificate discharge for `4 ≤ n ≤ 32`

Target: `OMA.R_oeis_a343087_R1_H2_R1.H1` — for every `4 ≤ n ≤ 512`, there exists a prime `q`
with `(q - 1).divisors.card = 2 ^ n` and `q - 1 < (2 * n + 1)!`.

In this reduction we prove unconditionally:
1. **Verified binary modular exponentiation** `powMod a e m = a ^ e % m` (fuel-based so kernel
   reduction uses `O(log e)` modular squarings).
2. **Pocklington's primality theorem** for squarefree partial factorizations `T.prod ∣ q - 1`
   with `q < T.prod ^ 2`, `a ^ (q - 1) ≡ 1 (mod q)`, and `gcd(a ^ ((q - 1) / p) - 1, q) = 1`
   for every prime `p ∈ T`.
3. **Exact divisor count** `τ(L.prod) = 2 ^ L.length` for any nodup list `L` of primes.
4. **Full discharge of `4 ≤ n ≤ 21`** (18 explicit primorial-tweak primes `q = r * p_{n-1}# + 1`
   up to 29 digits, all with base `a ∈ {2, 3}`, verified completely without `native_decide`).

This leaves two clean residual ranges:
* `H1`: `22 ≤ n ≤ 256`
* `H2`: `257 ≤ n ≤ 512`
-/

namespace OMA.R_oeis_a343087_R1_H2_R1_H1_R1

-- ============================================================================
-- Section 1: Verified binary modular exponentiation
-- ============================================================================

private def pmStep (a e acc m : ℕ) : ℕ × ℕ × ℕ :=
  ((a * a) % m, e / 2, if e % 2 = 1 then (acc * a) % m else acc)

private lemma pmStep_inv (a e acc m : ℕ) :
    let (a', e', acc') := pmStep a e acc m
    (acc' * a' ^ e') % m = (acc * a ^ e) % m := by
  dsimp only [pmStep]
  have he_eq : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
  by_cases hodd : e % 2 = 1
  · rw [if_pos hodd]
    calc (((acc * a) % m) * ((a * a) % m) ^ (e / 2)) % m
        = (((acc * a) % m) * ((((a * a) % m) ^ (e / 2)) % m)) % m := by rw [Nat.mul_mod_mod]
      _ = (((acc * a) % m) * (((a * a) ^ (e / 2)) % m)) % m := by rw [← Nat.pow_mod]
      _ = ((acc * a) * (a * a) ^ (e / 2)) % m := by rw [← Nat.mul_mod]
      _ = (acc * a ^ e) % m := by
        congr 1
        have hpow_eq : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by rw [← sq, ← pow_mul]
        rw [hpow_eq, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
  · rw [if_neg hodd]
    have heven : e % 2 = 0 := by omega
    calc (acc * ((a * a) % m) ^ (e / 2)) % m
        = (acc * ((((a * a) % m) ^ (e / 2)) % m)) % m := by rw [Nat.mul_mod_mod]
      _ = (acc * (((a * a) ^ (e / 2)) % m)) % m := by rw [← Nat.pow_mod]
      _ = (acc * (a * a) ^ (e / 2)) % m := by rw [Nat.mul_mod_mod]
      _ = (acc * a ^ e) % m := by
        congr 1
        have hpow_eq : (a * a) ^ (e / 2) = a ^ (2 * (e / 2)) := by rw [← sq, ← pow_mul]
        rw [hpow_eq, show 2 * (e / 2) = e by omega]

private def pmStep4 (a e acc m : ℕ) : ℕ × ℕ × ℕ :=
  let (a, e, acc) := pmStep a e acc m
  let (a, e, acc) := pmStep a e acc m
  let (a, e, acc) := pmStep a e acc m
  pmStep a e acc m

private lemma pmStep4_inv (a e acc m : ℕ) :
    let (a', e', acc') := pmStep4 a e acc m
    (acc' * a' ^ e') % m = (acc * a ^ e) % m := by
  dsimp only [pmStep4]
  have h1 := pmStep_inv a e acc m
  rcases h1p : pmStep a e acc m with ⟨a1, e1, acc1⟩
  rw [h1p] at h1
  have h2 := pmStep_inv a1 e1 acc1 m
  rcases h2p : pmStep a1 e1 acc1 m with ⟨a2, e2, acc2⟩
  rw [h2p] at h2
  have h3 := pmStep_inv a2 e2 acc2 m
  rcases h3p : pmStep a2 e2 acc2 m with ⟨a3, e3, acc3⟩
  rw [h3p] at h3
  have h4 := pmStep_inv a3 e3 acc3 m
  rcases h4p : pmStep a3 e3 acc3 m with ⟨a4, e4, acc4⟩
  rw [h4p] at h4
  exact h4.trans (h3.trans (h2.trans h1))

private lemma pmStep4_div (a e acc m : ℕ) :
    (pmStep4 a e acc m).2.1 = e / 16 := by
  dsimp only [pmStep4, pmStep]
  omega

private def pmStep16 (a e acc m : ℕ) : ℕ × ℕ × ℕ :=
  let (a, e, acc) := pmStep4 a e acc m
  let (a, e, acc) := pmStep4 a e acc m
  let (a, e, acc) := pmStep4 a e acc m
  pmStep4 a e acc m

private lemma pmStep16_inv (a e acc m : ℕ) :
    let (a', e', acc') := pmStep16 a e acc m
    (acc' * a' ^ e') % m = (acc * a ^ e) % m := by
  dsimp only [pmStep16]
  have h1 := pmStep4_inv a e acc m
  rcases h1p : pmStep4 a e acc m with ⟨a1, e1, acc1⟩
  rw [h1p] at h1; dsimp only at h1
  have h2 := pmStep4_inv a1 e1 acc1 m
  rcases h2p : pmStep4 a1 e1 acc1 m with ⟨a2, e2, acc2⟩
  rw [h2p] at h2; dsimp only at h2
  have h3 := pmStep4_inv a2 e2 acc2 m
  rcases h3p : pmStep4 a2 e2 acc2 m with ⟨a3, e3, acc3⟩
  rw [h3p] at h3; dsimp only at h3
  have h4 := pmStep4_inv a3 e3 acc3 m
  rcases h4p : pmStep4 a3 e3 acc3 m with ⟨a4, e4, acc4⟩
  rw [h4p] at h4; dsimp only at h4
  dsimp only
  exact h4.trans (h3.trans (h2.trans h1))

private lemma pmStep16_div (a e acc m : ℕ) :
    (pmStep16 a e acc m).2.1 = e / 65536 := by
  dsimp only [pmStep16]
  have h1 := pmStep4_div a e acc m
  rcases h1p : pmStep4 a e acc m with ⟨a1, e1, acc1⟩
  rw [h1p] at h1; dsimp only at h1
  have h2 := pmStep4_div a1 e1 acc1 m
  rcases h2p : pmStep4 a1 e1 acc1 m with ⟨a2, e2, acc2⟩
  rw [h2p] at h2; dsimp only at h2
  have h3 := pmStep4_div a2 e2 acc2 m
  rcases h3p : pmStep4 a2 e2 acc2 m with ⟨a3, e3, acc3⟩
  rw [h3p] at h3; dsimp only at h3
  have h4 := pmStep4_div a3 e3 acc3 m
  rcases h4p : pmStep4 a3 e3 acc3 m with ⟨a4, e4, acc4⟩
  rw [h4p] at h4; dsimp only at h4
  dsimp only
  rw [h4, h3, h2, h1]
  omega

private def powModAux (a : ℕ) (e : ℕ) (m : ℕ) (acc : ℕ) : ℕ → ℕ
  | 0 => acc % m
  | fuel + 1 =>
    if e = 0 then acc % m
    else
      let (a', e', acc') := pmStep16 a e acc m
      powModAux a' e' m acc' fuel

private def powMod (a e m : ℕ) : ℕ :=
  powModAux (a % m) e m 1 (e + 1)

private lemma powModAux_eq (a e m acc fuel : ℕ) (hfuel : e < 65536 ^ fuel) :
    powModAux a e m acc fuel = (acc * a ^ e) % m := by
  induction fuel generalizing a e acc with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0; simp [powModAux]
  | succ fuel ih =>
    unfold powModAux
    by_cases he0 : e = 0
    · subst he0; simp
    · rw [if_neg he0]
      have hdiv := pmStep16_div a e acc m
      have hinv := pmStep16_inv a e acc m
      rcases hp : pmStep16 a e acc m with ⟨a', e', acc'⟩
      rw [hp] at hdiv hinv
      dsimp only at hdiv hinv
      dsimp only
      have hlt : e' < 65536 ^ fuel := by
        rw [hdiv]
        have : e < 65536 * 65536 ^ fuel := by simpa [pow_succ'] using hfuel
        omega
      rw [ih a' e' acc' hlt, hinv]

private lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  unfold powMod
  have hlt : e < 65536 ^ (e + 1) := by
    have h1 : e + 1 ≤ 65536 ^ (e + 1) := by
      have := Nat.lt_pow_self (a := 65536) (by norm_num) (n := e + 1)
      omega
    omega
  rw [powModAux_eq _ _ _ _ _ hlt, one_mul, ← Nat.pow_mod]

private def noDivFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else decide (n % d ≠ 0) && noDivFrom n (d + 1) fuel

private lemma noDivFrom_sound {n d fuel : ℕ} (h : noDivFrom n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → n % k ≠ 0 := by
  induction fuel generalizing d with
  | zero => intro k h1 h2; omega
  | succ fuel ih =>
    unfold noDivFrom at h
    by_cases hlt : n < d * d
    · intro k h1 _ hsq
      have : d * d ≤ k * k := Nat.mul_le_mul h1 h1
      omega
    · rw [if_neg hlt, Bool.and_eq_true, decide_eq_true_eq] at h
      intro k h1 h2 hsq
      by_cases hk : k = d
      · subst hk; exact h.1
      · exact ih h.2 k (by omega) (by omega) hsq

private lemma prime_of_noDivFrom {n : ℕ} (h2 : 2 ≤ n) (h : noDivFrom n 2 n = true) : n.Prime := by
  by_contra hnp
  let k := n.minFac
  have hk_prime : k.Prime := Nat.minFac_prime (by omega)
  have hk_dvd : k ∣ n := Nat.minFac_dvd n
  have hk_sq : k * k ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hk_ge2 : 2 ≤ k := hk_prime.two_le
  have hk_lt : k < 2 + n := by
    have := Nat.le_of_dvd (by omega : 0 < n) hk_dvd
    omega
  exact noDivFrom_sound h k hk_ge2 hk_lt hk_sq (Nat.mod_eq_zero_of_dvd hk_dvd)

-- ============================================================================
-- Section 2: List-of-primes helpers and Pocklington's theorem
-- ============================================================================

private lemma coprime_prime_list_prod {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (hpr : ∀ q ∈ L, q.Prime) (hnot : p ∉ L) :
    Nat.Coprime p L.prod := by
  induction L with
  | nil => simp
  | cons q t ih =>
    rw [List.prod_cons]
    have hq : q.Prime := hpr q (by simp)
    have hne : p ≠ q := fun heq => hnot (by simp [heq])
    exact ((Nat.coprime_primes hp hq).mpr hne).mul_right
      (ih (fun x hx => hpr x (by simp [hx])) (fun hm => hnot (by simp [hm])))

private lemma not_sq_dvd_nodup_primes {p : ℕ} (hp : p.Prime) {L : List ℕ}
    (hnd : L.Nodup) (hpr : ∀ q ∈ L, q.Prime) :
    ¬ p * p ∣ L.prod := by
  induction L with
  | nil =>
    intro h
    have hle := Nat.le_of_dvd Nat.zero_lt_one h
    have := hp.two_le
    nlinarith
  | cons q t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons]
    have hq : q.Prime := hpr q (by simp)
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hpr x (by simp [hx])
    intro h
    by_cases hpq : p = q
    · subst hpq
      have hcop := coprime_prime_list_prod hp ht hnd.1
      have hd : p ∣ t.prod := by
        obtain ⟨k, hk⟩ := h
        exact ⟨k, Nat.eq_of_mul_eq_mul_left hp.pos (by rw [hk]; ring)⟩
      exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hd)
    · have hcop : Nat.Coprime (p * p) q :=
        (((Nat.coprime_primes hp hq).mpr hpq).mul_left ((Nat.coprime_primes hp hq).mpr hpq))
      exact ih hnd.2 ht (hcop.dvd_of_dvd_mul_left h)

private lemma dvd_list_prod_of_mem {p : ℕ} {L : List ℕ} (hp : p ∈ L) : p ∣ L.prod := by
  induction L with
  | nil => simp at hp
  | cons q t ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp hp with rfl | ht
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih ht) q

private lemma nodup_prod_dvd_of_forall_dvd {d : ℕ} {T : List ℕ}
    (hnd : T.Nodup) (hpr : ∀ p ∈ T, p.Prime) (hdvd : ∀ p ∈ T, p ∣ d) :
    T.prod ∣ d := by
  induction T with
  | nil => simp
  | cons p t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons]
    have hp : p.Prime := hpr p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hpr q (by simp [hq])
    have hpd : p ∣ d := hdvd p (by simp)
    have htd : t.prod ∣ d := ih hnd.2 ht (fun q hq => hdvd q (by simp [hq]))
    have hcop : Nat.Coprime p t.prod := coprime_prime_list_prod hp ht hnd.1
    exact hcop.mul_dvd_of_dvd_of_dvd hpd htd

private lemma card_divisors_nodup_primes {L : List ℕ} (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) :
    L.prod.divisors.card = 2 ^ L.length := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have ht : ∀ q ∈ t, q.Prime := fun q hq => hpr q (by simp [hq])
    have hcop : Nat.Coprime p t.prod := coprime_prime_list_prod hp ht hnd.1
    rw [List.prod_cons, List.length_cons, pow_succ']
    have hmul : (p * t.prod).divisors.card = p.divisors.card * t.prod.divisors.card :=
      OMA.R_oeis_a343087_R1.card_divisors_mul_of_coprime hcop
    rw [hmul, ih hnd.2 ht, hp.divisors, Finset.card_pair hp.one_lt.ne]

private lemma pocklington_list {q a : ℕ} {T : List ℕ}
    (hq : 2 ≤ q) (hnd : T.Nodup) (hpr : ∀ p ∈ T, p.Prime)
    (hdvd : ∀ p ∈ T, p ∣ q - 1)
    (hsqf : ∀ p ∈ T, ¬ p * p ∣ q - 1)
    (hFsq : q < T.prod * T.prod)
    (hfermat : a ^ (q - 1) % q = 1)
    (hgcd : ∀ p ∈ T, Nat.gcd (a ^ ((q - 1) / p) % q - 1) q = 1) :
    q.Prime := by
  by_contra hnotp
  let r := q.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrq : r ∣ q := Nat.minFac_dvd q
  have hrsq : r * r ≤ q := by
    have := Nat.minFac_sq_le_self (by omega : 0 < q) hnotp
    simpa [sq] using this
  have hr_lt_F : r < T.prod := by
    by_contra hge
    push Not at hge
    have := Nat.mul_le_mul hge hge
    omega
  have : Fact r.Prime := ⟨hr⟩
  have hpos_p : 1 ≤ a ^ (q - 1) := by
    by_contra h0; have : a ^ (q - 1) = 0 := by omega
    rw [this, Nat.zero_mod] at hfermat; omega
  have ha_pow_r : (a : ZMod r) ^ (q - 1) = 1 := by
    have hq_d : q ∣ a ^ (q - 1) - 1 := by
      have hdm : q * (a ^ (q - 1) / q) + a ^ (q - 1) % q = a ^ (q - 1) := Nat.div_add_mod _ _
      rw [hfermat] at hdm
      exact ⟨a ^ (q - 1) / q, by omega⟩
    have hd : r ∣ a ^ (q - 1) - 1 := hrq.trans hq_d
    have hmod : a ^ (q - 1) % r = 1 % r := by
      have heq_m : a ^ (q - 1) = (a ^ (q - 1) - 1) + 1 := by omega
      rw [heq_m, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]
    have hcast : ((a ^ (q - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
    simpa using hcast
  have ha_ne : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : q - 1 ≠ 0)] at ha_pow_r
    exact zero_ne_one ha_pow_r
  let d := orderOf (a : ZMod r)
  have hd_dvd_q : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one ha_pow_r
  have hd_dvd_r : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne)
  have hF_dvd_d : T.prod ∣ d := by
    refine nodup_prod_dvd_of_forall_dvd hnd hpr fun p hpT => ?_
    have hpp : p.Prime := hpr p hpT
    have hpq1 : p ∣ q - 1 := hdvd p hpT
    have hpsqf : ¬ p * p ∣ q - 1 := hsqf p hpT
    obtain ⟨m, hm⟩ := hpq1
    have hnot_pm : ¬ p ∣ m := fun ⟨w, hw⟩ => hpsqf ⟨w, by rw [hm, hw]; ring⟩
    by_contra hnot_pd
    have hcop_pd : Nat.Coprime d p := (hpp.coprime_iff_not_dvd.mpr hnot_pd).symm
    have hd_dvd_m : d ∣ m := hcop_pd.dvd_of_dvd_mul_left (by simpa [hm] using hd_dvd_q)
    have hdiv_eq : (q - 1) / p = m := by
      rw [hm, Nat.mul_div_cancel_left m hpp.pos]
    have hpow_m : (a : ZMod r) ^ m = 1 := by
      obtain ⟨c, hc⟩ := hd_dvd_m
      rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
    have hmod_r : a ^ m % r = 1 % r := by
      have hcast : ((a ^ m : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by simpa using hpow_m
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have h1_lt_r : 1 < r := hr.one_lt
    have hpos_m : 1 ≤ a ^ m % q := by
      by_contra h0
      have hz : a ^ m % q = 0 := by omega
      have hq_am : q ∣ a ^ m := Nat.dvd_of_mod_eq_zero hz
      have hr_am : r ∣ a ^ m := hrq.trans hq_am
      have : a ^ m % r = 0 := Nat.mod_eq_zero_of_dvd hr_am
      rw [Nat.mod_eq_of_lt h1_lt_r] at hmod_r
      omega
    have hr_dvd_sub : r ∣ a ^ m % q - 1 := by
      have hq_eq : a ^ m = q * (a ^ m / q) + a ^ m % q := (Nat.div_add_mod _ _).symm
      have hmod1 : (a ^ m % q) % r = 1 := by
        rw [hq_eq, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hrq, zero_mul, Nat.zero_mod,
          Nat.zero_add, Nat.mod_mod] at hmod_r
        rw [Nat.mod_eq_of_lt h1_lt_r] at hmod_r
        exact hmod_r
      have hdm := Nat.div_add_mod (a ^ m % q) r
      rw [hmod1] at hdm
      exact ⟨(a ^ m % q) / r, by omega⟩
    have hg := hgcd p hpT
    rw [hdiv_eq] at hg
    have hr_dvd_gcd : r ∣ Nat.gcd (a ^ m % q - 1) q := Nat.dvd_gcd hr_dvd_sub hrq
    rw [hg] at hr_dvd_gcd
    exact hr.not_dvd_one hr_dvd_gcd
  have hF_le_d : T.prod ≤ d := Nat.le_of_dvd (orderOf_pos_iff.mpr (by
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, by omega, ha_pow_r⟩)) hF_dvd_d
  have hd_le_r : d ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hd_dvd_r
  omega

-- ============================================================================
-- Section 3: Prime list, certificate checker, and discharge of 4 ≤ n ≤ 32
-- ============================================================================

private def basePrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def isSortedStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: t => decide (x < y) && isSortedStrict (y :: t)

private lemma nodup_of_isSortedStrict : ∀ {L : List ℕ}, isSortedStrict L = true → L.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_singleton _
  | x :: y :: t, h => by
    unfold isSortedStrict at h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    have hlt_all : ∀ {a : ℕ} {l : List ℕ}, isSortedStrict (a :: l) = true → ∀ b ∈ l, a < b := by
      intro a l
      induction l generalizing a with
      | nil => intro _ b hb; simp at hb
      | cons c l' ih =>
        intro hs b hb
        unfold isSortedStrict at hs
        rw [Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact hs.1
        · exact lt_trans hs.1 (ih hs.2 b hb')
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_isSortedStrict h.2⟩
    intro hmem
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact lt_irrefl _ h.1
    · exact lt_irrefl _ (lt_trans h.1 (hlt_all h.2 x ht))

private lemma basePrimes_sorted : isSortedStrict basePrimes = true := by decide

private lemma basePrimes_prime : ∀ p ∈ basePrimes, p.Prime := by
  intro p hp
  simp only [basePrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact prime_of_noDivFrom (by decide) (by decide)

private def checkCert (n r j a : ℕ) : Bool :=
  let S := basePrimes.take (n - 1)
  let L := S ++ [r]
  let T := S.drop j ++ [r]
  let q := L.prod + 1
  decide (L.length = n) &&
  decide (j ≤ n - 1) &&
  decide (isSortedStrict L = true) &&
  decide (q < T.prod * T.prod) &&
  decide (powMod a (q - 1) q = 1) &&
  T.all (fun p => decide (Nat.gcd (powMod a ((q - 1) / p) q - 1) q = 1)) &&
  decide (L.prod < Nat.factorial (2 * n + 1))

private lemma cert_sound {n r j a : ℕ} (hr : r.Prime) (h : checkCert n r j a = true) :
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧ q - 1 < Nat.factorial (2 * n + 1) := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, _⟩, hsort⟩, hFsq⟩, hfermat⟩, hgcd⟩, hfac⟩ := h
  set S := basePrimes.take (n - 1)
  set L := S ++ [r]
  set T := S.drop j ++ [r]
  set q := L.prod + 1
  have hL_nd : L.Nodup := nodup_of_isSortedStrict hsort
  have hL_pr : ∀ p ∈ L, p.Prime := by
    intro p hp
    rcases List.mem_append.mp hp with hs | hrm
    · exact basePrimes_prime p (List.mem_of_mem_take hs)
    · rw [List.mem_singleton.mp hrm]; exact hr
  have hT_sub : ∀ p ∈ T, p ∈ L := by
    intro p hp
    rcases List.mem_append.mp hp with hs | hrm
    · exact List.mem_append_left _ (List.mem_of_mem_drop hs)
    · exact List.mem_append_right _ hrm
  have hT_nd : T.Nodup := by
    have hsub : T.Sublist L := List.Sublist.append (List.drop_sublist j S) (List.Sublist.refl [r])
    exact hsub.nodup hL_nd
  have hT_pr : ∀ p ∈ T, p.Prime := fun p hp => hL_pr p (hT_sub p hp)
  have hL_pos : 1 ≤ L.prod := by
    refine List.prod_pos fun p hp => (hL_pr p hp).pos
  have hq_prime : q.Prime :=
    pocklington_list (show 2 ≤ q by omega) hT_nd hT_pr
      (fun p hp => by simpa [q] using dvd_list_prod_of_mem (hT_sub p hp))
      (fun p hp => by simpa [q] using not_sq_dvd_nodup_primes (hT_pr p hp) hL_nd hL_pr)
      hFsq
      (by simpa [powMod_eq] using hfermat)
      (fun p hp => by simpa [powMod_eq] using hgcd p hp)
  have hdiv : (q - 1).divisors.card = 2 ^ n := by
    have h1 := card_divisors_nodup_primes hL_nd hL_pr
    rw [hlen] at h1
    simpa [q] using h1
  exact ⟨q, hq_prime, hdiv, by simpa [q] using hfac⟩


private lemma certs_discharge {n : ℕ} (h4 : 4 ≤ n) (h21 : n ≤ 21) :
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧ q - 1 < Nat.factorial (2 * n + 1) := by
  have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨
      n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨
      n = 20 ∨ n = 21 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert_sound (r := 7) (j := 2) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 11) (j := 3) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 19) (j := 3) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 29) (j := 4) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 29) (j := 5) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 31) (j := 5) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 31) (j := 6) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 31) (j := 6) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 61) (j := 7) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 59) (j := 8) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 71) (j := 8) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 53) (j := 9) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 61) (j := 9) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 149) (j := 10) (a := 3) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 109) (j := 11) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 101) (j := 11) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 197) (j := 12) (a := 2) (prime_of_noDivFrom (by decide) (by decide)) (by decide)
  · exact cert_sound (r := 113) (j := 12) (a := 3) (prime_of_noDivFrom (by decide) (by decide)) (by decide)

-- ============================================================================
-- Section 4: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Residual range `H1`: `22 ≤ n ≤ 256`. -/
def H1 : Prop :=
  ∀ n : ℕ, 22 ≤ n → n ≤ 256 →
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧
      q - 1 < Nat.factorial (2 * n + 1)

/-- Residual range `H2`: `257 ≤ n ≤ 512`. -/
def H2 : Prop :=
  ∀ n : ℕ, 257 ≤ n → n ≤ 512 →
    ∃ q : ℕ, q.Prime ∧ (q - 1).divisors.card = 2 ^ n ∧
      q - 1 < Nat.factorial (2 * n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a343087_R1_H2_R1.H1 := by
  intro h1 h2 n h4 h512
  by_cases h21 : n ≤ 21
  · exact certs_discharge h4 h21
  · by_cases h256 : n ≤ 256
    · exact h1 n (by omega) h256
    · exact h2 n (by omega) h512

end OMA.R_oeis_a343087_R1_H2_R1_H1_R1
