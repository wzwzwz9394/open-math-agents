import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step
-- mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Structural reduction of the undecic super-Wieferich branch
`mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`.

Suppose `n = p ^ 11 * u` divides `2 ^ n + 2`, where `p ≥ 9600000` is a prime with `p % 8 = 3`,
`p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 11 ∣ 2 ^ k + 1` (for `k := orderOf (2 : ZMod p) / 2`),
`p ^ 11 ∣ 2 ^ (u - 1) + 1`, `u % 16 ∈ {2, 6}`, `758 ≤ u`, `257 ≤ k`, `k ∣ u - 1`, and every odd
prime divisor `q ∣ n` satisfies `q % 8 ∈ {1, 3}`, `orderOf (2 : ZMod q) % 4 = 2`,
`Nat.Coprime k_q n`, and `∃ x : ZMod k_q, x ^ 11 = u`.

We prove unconditionally (once `10800000 ≤ p` is separated as the finite check `H1`):
* The exact-undecic half-order bound rises from `257 ≤ k` to `259 ≤ k` (since `2 ^ 257 + 1 < 10800000 ^ 11`).
* When `p ∣ u`, writing `u = p * v` (so `n = p ^ 12 * v`), `p` lifts to a duodecic super-Wieferich
  prime with `p ^ 12 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 12 ∣ 2 ^ k + 1`, `p ^ 12 ∣ 2 ^ (v - 1) + 1`,
  `281 ≤ k`, `k ∣ v - 1`, `v % 16 ∈ {2, 6}`, and the duodecic-residue obstruction
  `∃ x : ZMod k_q, x ^ 12 = (v : ZMod k_q)` at every odd prime `q ∣ n`. Combining these with small
  prime, order, square, coprimality, 12th-power-residue Euler obstructions, coprime size splits
  (`v = 358, 454, 934, 946`), and Pocklington/Morrison primality certificates (`Q131_565`, `Q89_311`,
  `Q93_945`) raises the duodecic cofactor bound unconditionally from `282 ≤ v` to `1126 ≤ v`.

This splits `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `9600000 ≤ p < 10800000` and `p % 8 = 3` satisfies
  `p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: duodecic super-Wieferich branch (`p ^ 12 ∣ n`, `10800000 ≤ p`, `281 ≤ k`, `1126 ≤ v`).
* `H3`: exact-undecic super-Wieferich branch (`Nat.Coprime p u`, `10800000 ≤ p`, `259 ≤ k`, `758 ≤ u`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


/-- Tail-recursive fuel-bounded binary modular exponentiation. -/
private def powModAcc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, b, e, m =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then acc * b % m else acc
      powModAcc fuel acc' (b * b % m) (e / 2) m

private theorem powModAcc_eq :
    ∀ fuel acc b e m : ℕ, e < 2 ^ fuel → acc < m →
      powModAcc fuel acc b e m = (acc * b ^ e) % m
  | 0, acc, b, e, m, he, hacc => by
    have he0 : e = 0 := by omega
    subst he0
    simp [powModAcc, Nat.mod_eq_of_lt hacc]
  | fuel + 1, acc, b, e, m, he, hacc => by
    unfold powModAcc
    by_cases h0 : e = 0
    · subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · have hmpos : 0 < m := by omega
      have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      simp only [h0, beq_iff_eq, ↓reduceIte]
      by_cases h2 : e % 2 = 1
      · simp only [h2, ↓reduceIte]
        have hacc' : acc * b % m < m := Nat.mod_lt _ hmpos
        rw [powModAcc_eq fuel (acc * b % m) (b * b % m) (e / 2) m hhalf_lt hacc']
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq, ← pow_mul]
        rw [mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
      · simp only [h2, ↓reduceIte]
        rw [powModAcc_eq fuel acc (b * b % m) (e / 2) m hhalf_lt hacc]
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← sq, ← pow_mul]
        rw [show 2 * (e / 2) = e by omega]

/-- Prime-power order lifting for Pocklington primality certificates. -/
private theorem prime_pow_dvd_orderOf_pocklington {n q a r e : ℕ}
    (_hn1 : 1 < n) (hq : q.Prime) (hqn : q ∣ n) (hr : r.Prime) (he : 1 ≤ e)
    (hre : r ^ e ∣ n - 1) (ha1 : a ^ (n - 1) % n = 1)
    (hm_pos : 1 ≤ a ^ ((n - 1) / r) % n)
    (hcop : Nat.Coprime (a ^ ((n - 1) / r) % n - 1) n) :
    r ^ e ∣ orderOf (a : ZMod q) := by
  have := Fact.mk hq
  have hcast_mod : ∀ t : ℕ, ((t % n : ℕ) : ZMod q) = (t : ZMod q) := by
    intro t
    have hdiv := Nat.div_add_mod t n
    have hq0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).2 hqn
    have h1 := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
    push_cast at h1
    rw [hq0, zero_mul, zero_add] at h1
    exact h1
  have ha_pow : (a : ZMod q) ^ (n - 1) = 1 := by
    have h1 := hcast_mod (a ^ (n - 1))
    rw [ha1] at h1
    push_cast at h1
    exact h1.symm
  have hd_dvd : orderOf (a : ZMod q) ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha_pow
  have hne : (a : ZMod q) ^ ((n - 1) / r) ≠ 1 := by
    intro heq
    set m := a ^ ((n - 1) / r) % n with hmdef
    have hm1 : (m : ZMod q) = 1 := by
      have h1 := hcast_mod (a ^ ((n - 1) / r))
      push_cast at h1
      rw [hmdef, h1, heq]
    have hm_sub : ((m - 1 : ℕ) : ZMod q) = 0 := by
      rw [Nat.cast_sub hm_pos, hm1, Nat.cast_one, sub_self]
    have hqm : q ∣ m - 1 := (ZMod.natCast_eq_zero_iff (m - 1) q).1 hm_sub
    have hqg : q ∣ Nat.gcd (m - 1) n := Nat.dvd_gcd hqm hqn
    rw [hcop.gcd_eq_one] at hqg
    exact hq.one_lt.ne' (Nat.dvd_one.1 hqg)
  obtain ⟨K, hK⟩ := hre
  by_contra hnot
  set d := orderOf (a : ZMod q) with hddef
  set g := Nat.gcd d (r ^ e) with hgdef
  have hg_dvd_re : g ∣ r ^ e := Nat.gcd_dvd_right d (r ^ e)
  obtain ⟨j, hjle, hgeq⟩ := (Nat.dvd_prime_pow hr).1 hg_dvd_re
  have hjlt : j < e := by
    by_contra hge
    have hje : j = e := by omega
    rw [hje] at hgeq
    exact hnot (hgeq ▸ Nat.gcd_dvd_left d (r ^ e))
  have hgpos : 0 < g := by rw [hgeq]; exact pow_pos hr.pos j
  have hcop_div : Nat.Coprime (d / g) (r ^ e / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hre_div : r ^ e / g = r ^ (e - j) := by
    rw [hgeq, Nat.pow_div hjle hr.pos]
  rw [hre_div] at hcop_div
  have hr_dvd_pow : r ∣ r ^ (e - j) := dvd_pow_self r (by omega)
  have hcop_r : Nat.Coprime (d / g) r := Nat.Coprime.coprime_dvd_right hr_dvd_pow hcop_div
  have hcop_re : Nat.Coprime (d / g) (r ^ e) := hcop_r.pow_right e
  have hdg_dvd_n1 : d / g ∣ r ^ e * K := by
    rw [← hK]
    exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d (r ^ e))).trans hd_dvd
  have hdg_dvd_K : d / g ∣ K := hcop_re.dvd_of_dvd_mul_left hdg_dvd_n1
  have hrj_dvd : r ^ j ∣ r ^ (e - 1) := pow_dvd_pow r (by omega)
  have hd_eq : d = r ^ j * (d / g) := by
    rw [← hgeq]
    exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left d (r ^ e))).symm
  have hd_dvd_div : d ∣ r ^ (e - 1) * K := by
    rw [hd_eq]
    exact mul_dvd_mul hrj_dvd hdg_dvd_K
  have hdiv_eq : (n - 1) / r = r ^ (e - 1) * K := by
    have hmul : n - 1 = r * (r ^ (e - 1) * K) := by
      rw [hK, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel he]
    rw [hmul, Nat.mul_div_cancel_left _ hr.pos]
  rw [← hdiv_eq] at hd_dvd_div
  exact hne (orderOf_dvd_iff_pow_eq_one.1 hd_dvd_div)

/-- Single-prime Pocklington primality test. -/
private theorem pocklington_one {n r a fuel : ℕ} (hn1 : 1 < n) (hr : r.Prime)
    (hr_dvd : r ∣ n - 1) (hsq : n < r * r) (hf : n - 1 < 2 ^ fuel)
    (h1 : powModAcc fuel 1 a (n - 1) n = 1)
    (hm_pos : 1 ≤ powModAcc fuel 1 a ((n - 1) / r) n)
    (hcop : Nat.Coprime (powModAcc fuel 1 a ((n - 1) / r) n - 1) n) :
    n.Prime := by
  have ha1 : a ^ (n - 1) % n = 1 := by
    have h := powModAcc_eq fuel 1 a (n - 1) n hf hn1
    simpa [h1] using h.symm
  have hdiv_lt : (n - 1) / r < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hf
  have hmr : powModAcc fuel 1 a ((n - 1) / r) n = a ^ ((n - 1) / r) % n := by
    simpa using powModAcc_eq fuel 1 a ((n - 1) / r) n hdiv_lt hn1
  rw [hmr] at hm_pos hcop
  by_contra hnot
  set q := n.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have := Fact.mk hq
  have hr_ord : r ∣ orderOf (a : ZMod q) := by
    simpa [pow_one] using
      prime_pow_dvd_orderOf_pocklington (e := 1) hn1 hq hqn hr (by norm_num)
        (by simpa [pow_one] using hr_dvd) ha1 hm_pos hcop
  have ha_ne0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hq0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).2 hqn
    have hdiv := Nat.div_add_mod (a ^ (n - 1)) n
    have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
    push_cast at hcast
    rw [hq0, zero_mul, zero_add, ha1, Nat.cast_one, h0, zero_pow (by omega)] at hcast
    exact one_ne_zero hcast
  have hord_q : orderOf (a : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one ha_ne0
  have hr_q : r ∣ q - 1 := hr_ord.trans hord_q
  have hq1pos : 0 < q - 1 := by have := hq.two_le; omega
  have hrle : r ≤ q - 1 := Nat.le_of_dvd hq1pos hr_q
  have hrlt : r < q := by omega
  nlinarith

/-- Two-prime-power Pocklington primality test. -/
private theorem pocklington_two {n r1 e1 r2 e2 a fuel : ℕ} (hn1 : 1 < n)
    (hr1 : r1.Prime) (hr2 : r2.Prime) (hne : r1 ≠ r2) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2)
    (hdvd : r1 ^ e1 * r2 ^ e2 ∣ n - 1) (hsq : n < (r1 ^ e1 * r2 ^ e2) * (r1 ^ e1 * r2 ^ e2))
    (hf : n - 1 < 2 ^ fuel)
    (h1 : powModAcc fuel 1 a (n - 1) n = 1)
    (hm1_pos : 1 ≤ powModAcc fuel 1 a ((n - 1) / r1) n)
    (hcop1 : Nat.Coprime (powModAcc fuel 1 a ((n - 1) / r1) n - 1) n)
    (hm2_pos : 1 ≤ powModAcc fuel 1 a ((n - 1) / r2) n)
    (hcop2 : Nat.Coprime (powModAcc fuel 1 a ((n - 1) / r2) n - 1) n) :
    n.Prime := by
  have ha1 : a ^ (n - 1) % n = 1 := by
    have h := powModAcc_eq fuel 1 a (n - 1) n hf hn1
    simpa [h1] using h.symm
  have hdiv1_lt : (n - 1) / r1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hf
  have hdiv2_lt : (n - 1) / r2 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hf
  have hmr1 : powModAcc fuel 1 a ((n - 1) / r1) n = a ^ ((n - 1) / r1) % n := by
    simpa using powModAcc_eq fuel 1 a ((n - 1) / r1) n hdiv1_lt hn1
  have hmr2 : powModAcc fuel 1 a ((n - 1) / r2) n = a ^ ((n - 1) / r2) % n := by
    simpa using powModAcc_eq fuel 1 a ((n - 1) / r2) n hdiv2_lt hn1
  rw [hmr1] at hm1_pos hcop1
  rw [hmr2] at hm2_pos hcop2
  by_contra hnot
  set q := n.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have := Fact.mk hq
  have hd1 : r1 ^ e1 ∣ orderOf (a : ZMod q) :=
    prime_pow_dvd_orderOf_pocklington hn1 hq hqn hr1 he1
      ((dvd_mul_right _ _).trans hdvd) ha1 hm1_pos hcop1
  have hd2 : r2 ^ e2 ∣ orderOf (a : ZMod q) :=
    prime_pow_dvd_orderOf_pocklington hn1 hq hqn hr2 he2
      ((dvd_mul_left _ _).trans hdvd) ha1 hm2_pos hcop2
  have hcop_rr : Nat.Coprime (r1 ^ e1) (r2 ^ e2) :=
    ((Nat.coprime_primes hr1 hr2).2 hne).pow e1 e2
  have hF_ord : r1 ^ e1 * r2 ^ e2 ∣ orderOf (a : ZMod q) := hcop_rr.mul_dvd_of_dvd_of_dvd hd1 hd2
  have ha_ne0 : (a : ZMod q) ≠ 0 := by
    intro h0
    have hq0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).2 hqn
    have hdiv := Nat.div_add_mod (a ^ (n - 1)) n
    have hcast := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
    push_cast at hcast
    rw [hq0, zero_mul, zero_add, ha1, Nat.cast_one, h0, zero_pow (by omega)] at hcast
    exact one_ne_zero hcast
  have hord_q : orderOf (a : ZMod q) ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one ha_ne0
  have hF_q : r1 ^ e1 * r2 ^ e2 ∣ q - 1 := hF_ord.trans hord_q
  have hq1pos : 0 < q - 1 := by have := hq.two_le; omega
  have hFle : r1 ^ e1 * r2 ^ e2 ≤ q - 1 := Nat.le_of_dvd hq1pos hF_q
  have hFlt : r1 ^ e1 * r2 ^ e2 < q := by omega
  have hmul_lt : (r1 ^ e1 * r2 ^ e2) * (r1 ^ e1 * r2 ^ e2) < q * q :=
    Nat.mul_lt_mul'' hFlt hFlt
  rw [sq] at hqsq
  omega

/-- Quadratic extension `(ZMod q)[√D]` represented as pairs `(a, b)` for Morrison `N + 1` primality tests. -/
private structure QExt (q D : ℕ) where
  re : ZMod q
  im : ZMod q

private theorem QExt.ext_iff {q D : ℕ} {x y : QExt q D} :
    x = y ↔ x.re = y.re ∧ x.im = y.im := by
  cases x; cases y; simp

private instance {q D : ℕ} : Zero (QExt q D) := ⟨⟨0, 0⟩⟩
private instance {q D : ℕ} : One (QExt q D) := ⟨⟨1, 0⟩⟩
private instance {q D : ℕ} : Add (QExt q D) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance {q D : ℕ} : Neg (QExt q D) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance {q D : ℕ} : Sub (QExt q D) := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance {q D : ℕ} : Mul (QExt q D) :=
  ⟨fun x y => ⟨x.re * y.re + (D : ZMod q) * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
private instance {q D : ℕ} : NatCast (QExt q D) := ⟨fun n => ⟨(n : ZMod q), 0⟩⟩
private instance {q D : ℕ} : IntCast (QExt q D) := ⟨fun z => ⟨(z : ZMod q), 0⟩⟩

private instance {q D : ℕ} : CommRing (QExt q D) where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast := Nat.cast
  intCast := Int.cast
  add_assoc a b c := by
    change (⟨(a.re + b.re) + c.re, (a.im + b.im) + c.im⟩ : QExt q D) =
      ⟨a.re + (b.re + c.re), a.im + (b.im + c.im)⟩
    rw [QExt.ext_iff]; constructor <;> ring
  zero_add a := by
    change (⟨0 + a.re, 0 + a.im⟩ : QExt q D) = a
    rw [QExt.ext_iff]; constructor <;> ring
  add_zero a := by
    change (⟨a.re + 0, a.im + 0⟩ : QExt q D) = a
    rw [QExt.ext_iff]; constructor <;> ring
  add_comm a b := by
    change (⟨a.re + b.re, a.im + b.im⟩ : QExt q D) = ⟨b.re + a.re, b.im + a.im⟩
    rw [QExt.ext_iff]; constructor <;> ring
  neg_add_cancel a := by
    change (⟨-a.re + a.re, -a.im + a.im⟩ : QExt q D) = ⟨0, 0⟩
    rw [QExt.ext_iff]; constructor <;> ring
  sub_eq_add_neg a b := by
    change (⟨a.re - b.re, a.im - b.im⟩ : QExt q D) = ⟨a.re + -b.re, a.im + -b.im⟩
    rw [QExt.ext_iff]; constructor <;> ring
  mul_assoc a b c := by
    change (⟨(a.re * b.re + (D : ZMod q) * a.im * b.im) * c.re +
        (D : ZMod q) * (a.re * b.im + a.im * b.re) * c.im,
      (a.re * b.re + (D : ZMod q) * a.im * b.im) * c.im +
        (a.re * b.im + a.im * b.re) * c.re⟩ : QExt q D) =
      ⟨a.re * (b.re * c.re + (D : ZMod q) * b.im * c.im) +
        (D : ZMod q) * a.im * (b.re * c.im + b.im * c.re),
      a.re * (b.re * c.im + b.im * c.re) +
        a.im * (b.re * c.re + (D : ZMod q) * b.im * c.im)⟩
    rw [QExt.ext_iff]; constructor <;> ring
  one_mul a := by
    change (⟨1 * a.re + (D : ZMod q) * 0 * a.im, 1 * a.im + 0 * a.re⟩ : QExt q D) = a
    rw [QExt.ext_iff]; constructor <;> ring
  mul_one a := by
    change (⟨a.re * 1 + (D : ZMod q) * a.im * 0, a.re * 0 + a.im * 1⟩ : QExt q D) = a
    rw [QExt.ext_iff]; constructor <;> ring
  left_distrib a b c := by
    change (⟨a.re * (b.re + c.re) + (D : ZMod q) * a.im * (b.im + c.im),
      a.re * (b.im + c.im) + a.im * (b.re + c.re)⟩ : QExt q D) =
      ⟨(a.re * b.re + (D : ZMod q) * a.im * b.im) + (a.re * c.re + (D : ZMod q) * a.im * c.im),
      (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re)⟩
    rw [QExt.ext_iff]; constructor <;> ring
  right_distrib a b c := by
    change (⟨(a.re + b.re) * c.re + (D : ZMod q) * (a.im + b.im) * c.im,
      (a.re + b.re) * c.im + (a.im + b.im) * c.re⟩ : QExt q D) =
      ⟨(a.re * c.re + (D : ZMod q) * a.im * c.im) + (b.re * c.re + (D : ZMod q) * b.im * c.im),
      (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re)⟩
    rw [QExt.ext_iff]; constructor <;> ring
  zero_mul a := by
    change (⟨0 * a.re + (D : ZMod q) * 0 * a.im, 0 * a.im + 0 * a.re⟩ : QExt q D) = ⟨0, 0⟩
    rw [QExt.ext_iff]; constructor <;> ring
  mul_zero a := by
    change (⟨a.re * 0 + (D : ZMod q) * a.im * 0, a.re * 0 + a.im * 0⟩ : QExt q D) = ⟨0, 0⟩
    rw [QExt.ext_iff]; constructor <;> ring
  mul_comm a b := by
    change (⟨a.re * b.re + (D : ZMod q) * a.im * b.im, a.re * b.im + a.im * b.re⟩ : QExt q D) =
      ⟨b.re * a.re + (D : ZMod q) * b.im * a.im, b.re * a.im + b.im * a.re⟩
    rw [QExt.ext_iff]; constructor <;> ring
  natCast_zero := by
    change (⟨((0 : ℕ) : ZMod q), 0⟩ : QExt q D) = ⟨0, 0⟩
    simp
  natCast_succ n := by
    change (⟨((n + 1 : ℕ) : ZMod q), 0⟩ : QExt q D) = ⟨(n : ZMod q) + 1, 0 + 0⟩
    rw [QExt.ext_iff]; simp
  intCast_ofNat n := by
    change (⟨((n : ℤ) : ZMod q), 0⟩ : QExt q D) = ⟨(n : ZMod q), 0⟩
    simp
  intCast_negSucc n := by
    change (⟨((Int.negSucc n : ℤ) : ZMod q), 0⟩ : QExt q D) = ⟨-((n + 1 : ℕ) : ZMod q), -0⟩
    rw [QExt.ext_iff]; simp

private theorem QExt.charP (q D : ℕ) : CharP (QExt q D) q := by
  constructor
  intro n
  change (⟨(n : ZMod q), 0⟩ : QExt q D) = ⟨0, 0⟩ ↔ q ∣ n
  rw [QExt.ext_iff]
  simp [ZMod.natCast_eq_zero_iff]

private theorem QExt.re_pow {q D : ℕ} (a : ZMod q) :
    ∀ k : ℕ, (⟨a, 0⟩ : QExt q D) ^ k = ⟨a ^ k, 0⟩
  | 0 => by
    simp only [pow_zero]
    rfl
  | k + 1 => by
    rw [pow_succ, QExt.re_pow a k]
    change (⟨a ^ k * a + (D : ZMod q) * 0 * 0, a ^ k * 0 + 0 * a⟩ : QExt q D) = ⟨a ^ (k + 1), 0⟩
    rw [QExt.ext_iff]
    constructor <;> ring

private theorem QExt.im_pow_odd {q D : ℕ} (k : ℕ) :
    (⟨0, 1⟩ : QExt q D) ^ (2 * k + 1) = ⟨0, (D : ZMod q) ^ k⟩ := by
  have hsq : (⟨0, 1⟩ : QExt q D) ^ 2 = ⟨(D : ZMod q), 0⟩ := by
    rw [sq]
    change (⟨0 * 0 + (D : ZMod q) * 1 * 1, 0 * 1 + 1 * 0⟩ : QExt q D) = ⟨(D : ZMod q), 0⟩
    rw [QExt.ext_iff]
    constructor <;> ring
  rw [pow_succ, pow_mul, hsq, QExt.re_pow]
  change (⟨(D : ZMod q) ^ k * 0 + (D : ZMod q) * 0 * 1,
    (D : ZMod q) ^ k * 1 + 0 * 0⟩ : QExt q D) = ⟨0, (D : ZMod q) ^ k⟩
  rw [QExt.ext_iff]
  constructor <;> ring

/-- Tail-recursive modular multiplication and exponentiation in `ℤ[√D] / (m)`. -/
private def lucasMul (D m : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * x.2 * y.2) % m, (x.1 * y.2 + x.2 * y.1) % m)

private def lucasPowAcc (D m : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, e =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then lucasMul D m acc b else acc
      lucasPowAcc D m fuel acc' (lucasMul D m b b) (e / 2)

private def QExt.ofPair (q D : ℕ) (p : ℕ × ℕ) : QExt q D :=
  ⟨(p.1 : ZMod q), (p.2 : ZMod q)⟩

private theorem lucasPowAcc_proj {q D n : ℕ} (hqn : q ∣ n) :
    ∀ fuel (acc b : ℕ × ℕ) (e : ℕ), e < 2 ^ fuel →
      QExt.ofPair q D (lucasPowAcc D n fuel acc b e) =
        QExt.ofPair q D acc * (QExt.ofPair q D b) ^ e := by
  have hcast_mod : ∀ t : ℕ, ((t % n : ℕ) : ZMod q) = (t : ZMod q) := by
    intro t
    have hdiv := Nat.div_add_mod t n
    have hq0 : (n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff n q).2 hqn
    have h1 := congrArg (fun x : ℕ => (x : ZMod q)) hdiv
    push_cast at h1
    rw [hq0, zero_mul, zero_add] at h1
    exact h1
  have hmul_proj : ∀ x y : ℕ × ℕ,
      QExt.ofPair q D (lucasMul D n x y) = QExt.ofPair q D x * QExt.ofPair q D y := by
    intro x y
    change (⟨(((x.1 * y.1 + D * x.2 * y.2) % n : ℕ) : ZMod q),
      (((x.1 * y.2 + x.2 * y.1) % n : ℕ) : ZMod q)⟩ : QExt q D) =
      ⟨(x.1 : ZMod q) * (y.1 : ZMod q) + (D : ZMod q) * (x.2 : ZMod q) * (y.2 : ZMod q),
        (x.1 : ZMod q) * (y.2 : ZMod q) + (x.2 : ZMod q) * (y.1 : ZMod q)⟩
    rw [QExt.ext_iff]
    constructor
    · exact (hcast_mod _).trans (by push_cast; rfl)
    · exact (hcast_mod _).trans (by push_cast; rfl)
  intro fuel
  induction fuel with
  | zero =>
    intro acc b e he
    have he0 : e = 0 := by omega
    subst he0
    simp [lucasPowAcc]
  | succ fuel ih =>
    intro acc b e he
    unfold lucasPowAcc
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hhalf_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      simp only [h0, beq_iff_eq, ↓reduceIte]
      by_cases h2 : e % 2 = 1
      · simp only [h2, ↓reduceIte]
        rw [ih _ _ _ hhalf_lt, hmul_proj, hmul_proj]
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        calc QExt.ofPair q D acc * QExt.ofPair q D b *
              (QExt.ofPair q D b * QExt.ofPair q D b) ^ (e / 2)
            = QExt.ofPair q D acc *
                (QExt.ofPair q D b * (QExt.ofPair q D b ^ 2) ^ (e / 2)) := by
              rw [sq, mul_assoc]
          _ = QExt.ofPair q D acc * QExt.ofPair q D b ^ e := by
              rw [← pow_mul, ← pow_succ', ← he_eq]
      · simp only [h2, ↓reduceIte]
        rw [ih _ _ _ hhalf_lt, hmul_proj]
        have he_eq : e = 2 * (e / 2) := by omega
        rw [← sq, ← pow_mul, ← he_eq]

/-- Single-prime Morrison `N + 1` primality test using norm-1 element `u + √(u ^ 2 - 1)`. -/
private theorem morrison_one {n r u fuel : ℕ} (hn1 : 1 < n) (hnodd : n % 2 = 1)
    (hr : r.Prime) (hrodd : r % 2 = 1) (hr_dvd : r ∣ n + 1) (hsq : n < r * r)
    (hu2 : 2 ≤ u) (hcopD : Nat.Coprime (u * u - 1) n) (hf : n + 1 < 2 ^ fuel)
    (h1 : lucasPowAcc (u * u - 1) n fuel (1, 0) (u, 1) (n + 1) = (1, 0))
    (hcop2 : Nat.Coprime (lucasPowAcc (u * u - 1) n fuel (1, 0) (u, 1) ((n + 1) / r)).2 n) :
    n.Prime := by
  set D := u * u - 1 with hDdef
  have hDu : D + 1 = u * u := by
    have : 4 ≤ u * u := by nlinarith
    omega
  by_contra hnot
  set q := n.minFac with hqdef
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqn : q ∣ n := Nat.minFac_dvd n
  have hqsq : q ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | ho
    · rw [h2] at hqn
      omega
    · exact ho
  have := Fact.mk hq
  have : CharP (QExt q D) q := QExt.charP q D
  set α : QExt q D := ⟨(u : ZMod q), 1⟩ with hαdef
  set αbar : QExt q D := ⟨(u : ZMod q), -1⟩ with hαbardef
  have hnorm : α * αbar = 1 := by
    change (⟨(u : ZMod q) * (u : ZMod q) + (D : ZMod q) * 1 * (-1),
      (u : ZMod q) * (-1) + 1 * (u : ZMod q)⟩ : QExt q D) = ⟨1, 0⟩
    rw [QExt.ext_iff]
    constructor
    · have hcast : (D : ZMod q) + 1 = (u : ZMod q) * (u : ZMod q) := by
        have h := congrArg (fun t : ℕ => (t : ZMod q)) hDu
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using h
      linear_combination -hcast
    · ring
  have hDne0 : (D : ZMod q) ≠ 0 := by
    intro h0
    have hqD : q ∣ D := (ZMod.natCast_eq_zero_iff D q).1 h0
    have hqg : q ∣ Nat.gcd D n := Nat.dvd_gcd hqD hqn
    rw [hcopD.gcd_eq_one] at hqg
    exact hq.one_lt.ne' (Nat.dvd_one.1 hqg)
  have hDq_sq : ((D : ZMod q) ^ ((q - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, show (q - 1) / 2 * 2 = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hDne0
  have hα_frob : α ^ q = ⟨(u : ZMod q), (D : ZMod q) ^ ((q - 1) / 2)⟩ := by
    have hsplit : α = (⟨(u : ZMod q), 0⟩ : QExt q D) + ⟨0, 1⟩ := by
      change α = ⟨(u : ZMod q) + 0, 0 + 1⟩
      rw [QExt.ext_iff]
      simp [hαdef]
    rw [hsplit, add_pow_char, QExt.re_pow, ZMod.pow_card]
    have hq_odd_eq : q = 2 * ((q - 1) / 2) + 1 := by omega
    have him_pow : (⟨0, 1⟩ : QExt q D) ^ q = ⟨0, (D : ZMod q) ^ ((q - 1) / 2)⟩ :=
      (congrArg (fun k : ℕ => (⟨0, 1⟩ : QExt q D) ^ k) hq_odd_eq).trans (QExt.im_pow_odd ((q - 1) / 2))
    rw [him_pow]
    change (⟨(u : ZMod q) + 0, 0 + (D : ZMod q) ^ ((q - 1) / 2)⟩ : QExt q D) =
      ⟨(u : ZMod q), (D : ZMod q) ^ ((q - 1) / 2)⟩
    rw [QExt.ext_iff]
    simp
  have hα_qpm1 : α ^ (q - 1) = 1 ∨ α ^ (q + 1) = 1 := by
    rcases sq_eq_one_iff.1 hDq_sq with hs1 | hsm1
    · left
      have hαq : α ^ q = α := by rw [hα_frob, hs1]
      calc α ^ (q - 1) = α ^ (q - 1) * (α * αbar) := by rw [hnorm, mul_one]
        _ = α ^ ((q - 1) + 1) * αbar := by rw [← mul_assoc, ← pow_succ]
        _ = α ^ q * αbar := by rw [Nat.sub_add_cancel hq.one_lt.le]
        _ = 1 := by rw [hαq, hnorm]
    · right
      have hαq : α ^ q = αbar := by rw [hα_frob, hsm1]
      rw [pow_succ, hαq, mul_comm, hnorm]
  have hof1 : QExt.ofPair q D (1, 0) = 1 := by
    change (⟨((1 : ℕ) : ZMod q), ((0 : ℕ) : ZMod q)⟩ : QExt q D) = ⟨1, 0⟩
    simp
  have hofu : QExt.ofPair q D (u, 1) = α := by
    change (⟨(u : ZMod q), ((1 : ℕ) : ZMod q)⟩ : QExt q D) = ⟨(u : ZMod q), 1⟩
    simp
  have hα_np1 : α ^ (n + 1) = 1 := by
    have hp := lucasPowAcc_proj (D := D) hqn fuel (1, 0) (u, 1) (n + 1) hf
    rw [h1, hof1, hofu, one_mul] at hp
    exact hp.symm
  have hα_div_ne : α ^ ((n + 1) / r) ≠ 1 := by
    intro heq
    have hdiv_lt : (n + 1) / r < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hf
    have hp := lucasPowAcc_proj (D := D) hqn fuel (1, 0) (u, 1) ((n + 1) / r) hdiv_lt
    rw [hof1, hofu, heq, one_mul] at hp
    have him0 : ((lucasPowAcc D n fuel (1, 0) (u, 1) ((n + 1) / r)).2 : ZMod q) = 0 :=
      (QExt.ext_iff.1 hp).2
    have hqim : q ∣ (lucasPowAcc D n fuel (1, 0) (u, 1) ((n + 1) / r)).2 :=
      (ZMod.natCast_eq_zero_iff _ q).1 him0
    have hqg : q ∣ Nat.gcd (lucasPowAcc D n fuel (1, 0) (u, 1) ((n + 1) / r)).2 n :=
      Nat.dvd_gcd hqim hqn
    rw [hcop2.gcd_eq_one] at hqg
    exact hq.one_lt.ne' (Nat.dvd_one.1 hqg)
  have hr_ord : r ∣ orderOf α := by
    by_contra hnotr
    have hd_np1 : orderOf α ∣ n + 1 := orderOf_dvd_of_pow_eq_one hα_np1
    have hcop_dr : Nat.Coprime (orderOf α) r :=
      ((Nat.Prime.coprime_iff_not_dvd hr).2 hnotr).symm
    obtain ⟨K, hK⟩ := hr_dvd
    have hd_K : orderOf α ∣ K := hcop_dr.dvd_of_dvd_mul_left (hK ▸ hd_np1)
    have hdivK : (n + 1) / r = K := by rw [hK, Nat.mul_div_cancel_left _ hr.pos]
    rw [← hdivK] at hd_K
    exact hα_div_ne (orderOf_dvd_iff_pow_eq_one.1 hd_K)
  have hr_le : r ≤ q + 1 := by
    rcases hα_qpm1 with hqm | hqp
    · have hd := hr_ord.trans (orderOf_dvd_of_pow_eq_one hqm)
      have := Nat.le_of_dvd (by have := hq.two_le; omega) hd
      omega
    · have hd := hr_ord.trans (orderOf_dvd_of_pow_eq_one hqp)
      exact Nat.le_of_dvd (by omega) hd
  have hqr : q < r := by
    by_contra hge
    have hle : r ≤ q := by omega
    have hmul : r * r ≤ q * q := Nat.mul_le_mul hle hle
    rw [sq] at hqsq
    omega
  omega


private theorem prime_42689 : Nat.Prime 42689 :=
  pocklington_two (n := 42689) (r1 := 2) (e1 := 6) (r2 := 23) (e2 := 1)
    (a := 3) (fuel := 18)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_45847987 : Nat.Prime 45847987 :=
  pocklington_one (n := 45847987) (r := 42689) (a := 2) (fuel := 28)
    (by norm_num) prime_42689 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_933996210097381 : Nat.Prime 933996210097381 :=
  morrison_one (n := 933996210097381) (r := 45847987) (u := 3) (fuel := 52)
    (by norm_num) (by norm_num) prime_45847987 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_14627 : Nat.Prime 14627 :=
  pocklington_two (n := 14627) (r1 := 71) (e1 := 1) (r2 := 2) (e2 := 1)
    (a := 2) (fuel := 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_567937157 : Nat.Prime 567937157 :=
  pocklington_two (n := 567937157) (r1 := 14627) (e1 := 1) (r2 := 571) (e2 := 1)
    (a := 2) (fuel := 32)
    (by norm_num) prime_14627 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R34_565 : Nat.Prime 4073236920006429591734841108124813 :=
  pocklington_two (n := 4073236920006429591734841108124813) (r1 := 933996210097381) (e1 := 1) (r2 := 567937157) (e2 := 1)
    (a := 2) (fuel := 114)
    (by norm_num) prime_933996210097381 prime_567937157 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R46_565 : Nat.Prime 5520541179031788774099726273028218798848691469 :=
  pocklington_one (n := 5520541179031788774099726273028218798848691469) (r := 4073236920006429591734841108124813) (a := 2) (fuel := 154)
    (by norm_num) prime_R34_565 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R49_565 : Nat.Prime 2285504048119160552477286677033682582723358268167 :=
  pocklington_one (n := 2285504048119160552477286677033682582723358268167) (r := 5520541179031788774099726273028218798848691469) (a := 2) (fuel := 163)
    (by norm_num) prime_R46_565 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_9341377 : Nat.Prime 9341377 :=
  morrison_one (n := 9341377) (r := 3889) (u := 4) (fuel := 26)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4125469690019 : Nat.Prime 4125469690019 :=
  pocklington_one (n := 4125469690019) (r := 9341377) (a := 2) (fuel := 44)
    (by norm_num) prime_9341377 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R24_565 : Nat.Prime 191268236894001619328953 :=
  morrison_one (n := 191268236894001619328953) (r := 4125469690019) (u := 4) (fuel := 80)
    (by norm_num) (by norm_num) prime_4125469690019 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R36_565 : Nat.Prime 120899575242246014750686489382438611 :=
  morrison_one (n := 120899575242246014750686489382438611) (r := 191268236894001619328953) (u := 2) (fuel := 119)
    (by norm_num) (by norm_num) prime_R24_565 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R114_565 : Nat.Prime 145676860718146429464504231678936009739069717780152812498242865053449096829919674553957795657076339091598409136529 :=
  pocklington_two (n := 145676860718146429464504231678936009739069717780152812498242865053449096829919674553957795657076339091598409136529) (r1 := 2285504048119160552477286677033682582723358268167) (e1 := 1) (r2 := 120899575242246014750686489382438611) (e2 := 1)
    (a := 2) (fuel := 378)
    (by norm_num) prime_R49_565 prime_R36_565 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q131_565 : Nat.Prime 55032010963083225277133748781276216891770769029556852777446173842960223493066409672741791064238834027799294487913679490115371458761 :=
  pocklington_one (n := 55032010963083225277133748781276216891770769029556852777446173842960223493066409672741791064238834027799294487913679490115371458761) (r := 145676860718146429464504231678936009739069717780152812498242865053449096829919674553957795657076339091598409136529) (a := 3) (fuel := 437)
    (by norm_num) prime_R114_565 (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)


private theorem prime_c_363257 : Nat.Prime 363257 :=
  pocklington_one (n := 363257) (r := 2671) (a := 2) (fuel := 22)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_810861401403659 : Nat.Prime 810861401403659 :=
  pocklington_two (n := 810861401403659) (r1 := 363257) (e1 := 1) (r2 := 4441) (e2 := 1)
    (a := 2) (fuel := 53)
    (by norm_num) prime_c_363257 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_337837 : Nat.Prime 337837 :=
  pocklington_one (n := 337837) (r := 599) (a := 2) (fuel := 22)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_1393915463 : Nat.Prime 1393915463 :=
  pocklington_one (n := 1393915463) (r := 337837) (a := 2) (fuel := 34)
    (by norm_num) prime_c_337837 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_1262887409479 : Nat.Prime 1262887409479 :=
  pocklington_one (n := 1262887409479) (r := 1393915463) (a := 2) (fuel := 44)
    (by norm_num) prime_c_1393915463 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R31_5 : Nat.Prime 1292321638187455252994177180183 :=
  pocklington_two (n := 1292321638187455252994177180183) (r1 := 810861401403659) (e1 := 1) (r2 := 1262887409479) (e2 := 1)
    (a := 2) (fuel := 104)
    (by norm_num) prime_c_810861401403659 prime_c_1262887409479 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_126311 : Nat.Prime 126311 :=
  pocklington_one (n := 126311) (r := 743) (a := 2) (fuel := 20)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_406072181461 : Nat.Prime 406072181461 :=
  pocklington_two (n := 406072181461) (r1 := 126311) (e1 := 1) (r2 := 4871) (e2 := 1)
    (a := 2) (fuel := 42)
    (by norm_num) prime_c_126311 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_42007034230754173811 : Nat.Prime 42007034230754173811 :=
  pocklington_one (n := 42007034230754173811) (r := 406072181461) (a := 2) (fuel := 69)
    (by norm_num) prime_c_406072181461 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q89_311 : Nat.Prime 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 :=
  pocklington_two (n := 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249) (r1 := 1292321638187455252994177180183) (e1 := 1) (r2 := 42007034230754173811) (e2 := 1)
    (a := 3) (fuel := 297)
    (by norm_num) prime_R31_5 prime_c_42007034230754173811 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_135353 : Nat.Prime 135353 :=
  pocklington_one (n := 135353) (r := 2417) (a := 2) (fuel := 21)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_12613 : Nat.Prime 12613 :=
  pocklington_one (n := 12613) (r := 1051) (a := 2) (fuel := 17)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_23900903447 : Nat.Prime 23900903447 :=
  pocklington_two (n := 23900903447) (r1 := 135353) (e1 := 1) (r2 := 12613) (e2 := 1)
    (a := 2) (fuel := 38)
    (by norm_num) prime_c_135353 prime_c_12613 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_236332133283937 : Nat.Prime 236332133283937 :=
  pocklington_one (n := 236332133283937) (r := 23900903447) (a := 2) (fuel := 51)
    (by norm_num) prime_c_23900903447 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_28433 : Nat.Prime 28433 :=
  pocklington_one (n := 28433) (r := 1777) (a := 2) (fuel := 18)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_20642359 : Nat.Prime 20642359 :=
  pocklington_one (n := 20642359) (r := 28433) (a := 2) (fuel := 28)
    (by norm_num) prime_c_28433 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_82569437 : Nat.Prime 82569437 :=
  pocklington_one (n := 82569437) (r := 20642359) (a := 2) (fuel := 30)
    (by norm_num) prime_c_20642359 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R35_17 : Nat.Prime 13804897207130180591062074509775691 :=
  pocklington_two (n := 13804897207130180591062074509775691) (r1 := 236332133283937) (e1 := 1) (r2 := 82569437) (e2 := 1)
    (a := 2) (fuel := 117)
    (by norm_num) prime_c_236332133283937 prime_c_82569437 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_46802671 : Nat.Prime 46802671 :=
  pocklington_two (n := 46802671) (r1 := 1531) (e1 := 1) (r2 := 1019) (e2 := 1)
    (a := 2) (fuel := 29)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_37608489218431457 : Nat.Prime 37608489218431457 :=
  pocklington_two (n := 37608489218431457) (r1 := 46802671) (e1 := 1) (r2 := 6211) (e2 := 1)
    (a := 2) (fuel := 59)
    (by norm_num) prime_c_46802671 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_225650935310588743 : Nat.Prime 225650935310588743 :=
  pocklington_one (n := 225650935310588743) (r := 37608489218431457) (a := 2) (fuel := 61)
    (by norm_num) prime_c_37608489218431457 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R23_21 : Nat.Prime 60328680159027142796023 :=
  pocklington_one (n := 60328680159027142796023) (r := 225650935310588743) (a := 2) (fuel := 79)
    (by norm_num) prime_c_225650935310588743 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q93_945 : Nat.Prime 295845677311385927802340822188610962995309865090692754485103015102753461634318886568104825051 :=
  pocklington_two (n := 295845677311385927802340822188610962995309865090692754485103015102753461634318886568104825051) (r1 := 13804897207130180591062074509775691) (e1 := 1) (r2 := 60328680159027142796023) (e2 := 1)
    (a := 3) (fuel := 311)
    (by norm_num) prime_R35_17 prime_R23_21 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


/-- Binomial lifting step for odd prime `p`: `(1 + p ^ m * c) ^ p = 1 + p ^ (m + 1) * d`. -/
private theorem one_add_prime_pow_mul_pow {R : Type*} [CommRing R] {p m : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hm : 1 ≤ m) (c : R) :
    ∃ d : R, (1 + (p : R) ^ m * c) ^ p = 1 + (p : R) ^ (m + 1) * d := by
  have hterm : ∀ i : ℕ, i < p →
      ∃ t : R, ((p : R) ^ m * c) ^ (i + 1) * (Nat.choose p (i + 1) : R) =
        (p : R) ^ (m + 1) * t := by
    intro i hi
    by_cases hlast : i + 1 = p
    · rw [hlast, Nat.choose_self, Nat.cast_one, mul_one, mul_pow, ← pow_mul]
      have hge : m + 1 ≤ m * p := by nlinarith
      refine ⟨(p : R) ^ (m * p - (m + 1)) * c ^ p, ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hge]
    · have hlt : i + 1 < p := by omega
      obtain ⟨k, hk⟩ := hp.dvd_choose_self (by omega : i + 1 ≠ 0) hlt
      rw [hk, Nat.cast_mul, mul_pow, ← pow_mul]
      have hge : m ≤ m * (i + 1) := by nlinarith
      refine ⟨(p : R) ^ (m * (i + 1) - m) * c ^ (i + 1) * (k : R), ?_⟩
      calc (p : R) ^ (m * (i + 1)) * c ^ (i + 1) * ((p : R) * (k : R))
          = ((p : R) ^ m * (p : R) ^ (m * (i + 1) - m)) * (p : R) * c ^ (i + 1) * (k : R) := by
            rw [← pow_add, Nat.add_sub_cancel' hge]; ring
        _ = (p : R) ^ (m + 1) * ((p : R) ^ (m * (i + 1) - m) * c ^ (i + 1) * (k : R)) := by
            rw [pow_succ]; ring
  have hsum : ∀ n : ℕ, n ≤ p →
      ∃ s : R, (∑ i ∈ Finset.range n, ((p : R) ^ m * c) ^ (i + 1) * (Nat.choose p (i + 1) : R)) =
        (p : R) ^ (m + 1) * s := by
    intro n
    induction n with
    | zero => intro _; exact ⟨0, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨s, hs⟩ := ih (by omega)
      obtain ⟨t, ht⟩ := hterm n (by omega)
      refine ⟨s + t, ?_⟩
      rw [Finset.sum_range_succ, hs, ht, mul_add]
  obtain ⟨d, hd⟩ := hsum p le_rfl
  refine ⟨d, ?_⟩
  rw [add_comm (1 : R), add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [add_comm _ (1 : R), hd]

/-- Iterated binomial lifting: `(1 + p * c) ^ (p ^ k) = 1 + p ^ (k + 1) * d`. -/
private theorem one_add_prime_mul_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (c : R) :
    ∀ k : ℕ, ∃ d : R, (1 + (p : R) * c) ^ (p ^ k) = 1 + (p : R) ^ (k + 1) * d
  | 0 => ⟨c, by simp⟩
  | k + 1 => by
    obtain ⟨d, hd⟩ := one_add_prime_mul_pow_prime_pow hp hp3 c k
    obtain ⟨d', hd'⟩ := one_add_prime_pow_mul_pow hp hp3 (by omega : 1 ≤ k + 1) d
    refine ⟨d', ?_⟩
    rw [pow_succ, pow_mul, hd, hd']



/-- If `p ≥ 3` is prime and `x : ZMod (p ^ 12)` projects to `1` in `ZMod p`, then `x ^ (p ^ 11) = 1`. -/
private theorem pow_p_eleventh_eq_one_mod_twelfth {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {x : ZMod (p ^ 12)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 12 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 11) = 1 := by
  have : NeZero (p ^ 12) := ⟨pow_ne_zero 12 hp.ne_zero⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 12 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 12)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 12 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff v p).1 hvp
  have hx_eq : x = 1 + (p : ZMod (p ^ 12)) * (c : ZMod (p ^ 12)) := by
    have ha : x - 1 = (p : ZMod (p ^ 12)) * (c : ZMod (p ^ 12)) := by
      rw [← hv_cast, hc]
      push_cast
      rfl
    linear_combination ha
  obtain ⟨d, hd⟩ := one_add_prime_mul_pow_prime_pow hp hp3 (c : ZMod (p ^ 12)) 11
  have hp12_zero : ((p : ZMod (p ^ 12)) ^ 12) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 12) (p ^ 12)).2 dvd_rfl
  rw [hx_eq, hd, hp12_zero, zero_mul, add_zero]

/-- Duodecic super-Wieferich lifting when `n = p ^ 12 * v` divides `2 ^ n + 2`. -/
private theorem duodecic_wieferich_of_dvd {v p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp8 : p % 8 = 3)
    (hv4 : v % 4 = 2) (hdvd : p ^ 12 * v ∣ 2 ^ (p ^ 12 * v) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 12 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 12 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 12 ∣ 2 ^ (v - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 12) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₁₂ : (ZMod (p ^ 12))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₁₂def
  have hu₁₂ : ((u₁₂ : ZMod (p ^ 12))) = 2 := by
    rw [hu₁₂def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 12 * v := by
    have : 1 ≤ p ^ 12 := Nat.one_le_pow 12 p hp.pos
    have : 2 ≤ v := by omega
    nlinarith
  have hM : p ^ 12 ∣ 2 ^ ((p ^ 12 * v - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 12) v).trans hdvd
  have h2nv : (2 : ZMod (p ^ 12)) ^ (p ^ 12 * v - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₁₂ ▸ u₁₂.isUnit)
  have hu₁₂_nv : u₁₂ ^ (p ^ 12 * v - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₁₂, h2nv, Units.val_neg, Units.val_one]
  set d₁₂ := orderOf u₁₂ with hd₁₂def
  have hd₁₂_2nv : d₁₂ ∣ 2 * (p ^ 12 * v - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₁₂_nv, neg_one_sq]
  have hd₁₂_phi : d₁₂ ∣ p ^ 11 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₁₂)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 12)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 12 * v - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hnv
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 12 * v - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 12 ≠ 0)).trans (dvd_mul_right (p ^ 12) v)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hnv).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₁₂_p : Nat.Coprime d₁₂ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₁₂_2nv)
  have hd₁₂_pm1 : d₁₂ ∣ p - 1 := (hcop_d₁₂_p.pow_right 11).dvd_of_dvd_mul_left hd₁₂_phi
  have hu₁₂_pm1 : u₁₂ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₁₂_pm1
  have hexp :
      p ^ 12 * v - 1 =
        (p - 1) * ((p ^ 11 + p ^ 10 + p ^ 9 + p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * v) + (v - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ v by omega]
    ring
  have hu₁₂_v : u₁₂ ^ (v - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₁₂_pm1, one_pow, one_mul] at hu₁₂_nv
    exact hu₁₂_nv
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₁₂ : d ∣ d₁₂ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₁₂ ^ d₁₂ : (ZMod (p ^ 12))ˣ) : ZMod (p ^ 12)) = 1 := by
      rw [hd₁₂def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₁₂] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 12 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₁₂_dvd_dp11 : d₁₂ ∣ d * p ^ 11 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₁₂, Units.val_one, pow_mul]
    apply pow_p_eleventh_eq_one_mod_twelfth hp hp3
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₁₂_dvd_d : d₁₂ ∣ d := (hcop_d₁₂_p.pow_right 11).dvd_of_dvd_mul_right hd₁₂_dvd_dp11
  have hd₁₂_eq_d : d₁₂ = d := Nat.dvd_antisymm hd₁₂_dvd_d hd_dvd_d₁₂
  have hd₁₂_2v : d₁₂ ∣ 2 * (v - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₁₂_v, neg_one_sq]
  have hk_v : k ∣ v - 1 := by
    rw [hd₁₂_eq_d, hd2k] at hd₁₂_2v
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₁₂_2v
  obtain ⟨q, hq⟩ := hk_v
  have hqodd : Odd q := by
    have hkq : (k * q) % 2 = 1 := by rw [← hq]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkq
    exact Nat.odd_iff.2 hkq
  have hu₁₂_k : u₁₂ ^ k = -1 := by
    have hx2 : (u₁₂ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₁₂_eq_d, hd₁₂def, pow_orderOf_eq_one]
    obtain ⟨m, hm⟩ := hqodd
    have hcalc : u₁₂ ^ (v - 1) = u₁₂ ^ k := by
      rw [hq, pow_mul, hm, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₁₂_v]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₁₂_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₁₂_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨r, hr⟩ := hk_pm1
  have hrodd : Odd r := by
    have hkr : (k * r) % 2 = 1 := by rw [← hr]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkr
    exact Nat.odd_iff.2 hkr
  have hu₁₂_half : u₁₂ ^ ((p - 1) / 2) = -1 := by
    rw [hr, pow_mul, hu₁₂_k, hrodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₁₂ ^ e = -1 → p ^ 12 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 12)) ^ e = -1 := by
      have := congrArg (fun z : (ZMod (p ^ 12))ˣ => (z : ZMod (p ^ 12))) he
      simpa [Units.val_pow_eq_pow_val, hu₁₂] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₁₂_half, to_dvd _ hu₁₂_k, to_dvd _ hu₁₂_v⟩

/-- If `p % 8 = 3` and `(p * v) % 16 ∈ {2, 6}`, then `v % 16 ∈ {2, 6}`. -/
private theorem cofactor_mod_sixteen_div {p v : ℕ} (hp8 : p % 8 = 3)
    (hpv : (p * v) % 16 = 2 ∨ (p * v) % 16 = 6) : v % 16 = 2 ∨ v % 16 = 6 := by
  have hmul : (p * v) % 16 = (p % 16 * (v % 16)) % 16 := Nat.mul_mod p v 16
  have hp16 : p % 16 = 3 ∨ p % 16 = 11 := by omega
  rcases hp16 with hp3 | hp11
  · rw [hp3] at hmul; omega
  · rw [hp11] at hmul; omega

/-- If `n = p ^ e * v` divides `2 ^ n + 2` and `q ∣ n` is an odd prime with
`orderOf (2 : ZMod q) % 4 = 2`, then `v` is an `e`-th power in `ZMod (orderOf (2 : ZMod q) / 2)`. -/
private theorem pow_residue_of_dvd {e p v q : ℕ} (he : 1 ≤ e) (hp : p.Prime) (hvpos : 0 < v)
    (hdvd : p ^ e * v ∣ 2 ^ (p ^ e * v) + 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqn : q ∣ p ^ e * v) (hord4 : orderOf (2 : ZMod q) % 4 = 2) :
    ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
      x ^ e = (v : ZMod (orderOf (2 : ZMod q) / 2)) := by
  have := Fact.mk hq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
    have hdv := (ZMod.natCast_eq_zero_iff 2 q).1 h2'
    have := Nat.le_of_dvd (by norm_num) hdv
    have := hq.two_le
    omega
  have h1le : 1 ≤ p ^ e * v := by
    have hp1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
    nlinarith
  have h1 : (2 : ZMod q) ^ (p ^ e * v - 1) = -1 := by
    have hM : q ∣ 2 ^ ((p ^ e * v - 1) + 1) + 2 := by
      rw [Nat.sub_add_cancel h1le]
      exact hqn.trans hdvd
    exact OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (Ne.isUnit h2ne)
  have hd_2n : orderOf (2 : ZMod q) ∣ 2 * (p ^ e * v - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h1]
    norm_num
  set kq := orderOf (2 : ZMod q) / 2 with hkqdef
  have hkq_dvd : kq ∣ p ^ e * v - 1 := by
    have h2 : 2 * kq ∣ 2 * (p ^ e * v - 1) := by
      rw [show 2 * kq = orderOf (2 : ZMod q) by omega]
      exact hd_2n
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  have h0 : ((p ^ e * v - 1 : ℕ) : ZMod kq) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hkq_dvd
  rw [Nat.cast_sub h1le] at h0
  push_cast at h0
  have hpv1 : (p : ZMod kq) ^ e * (v : ZMod kq) = 1 := sub_eq_zero.1 h0
  refine ⟨(p : ZMod kq) ^ (e - 1) * (v : ZMod kq), ?_⟩
  calc ((p : ZMod kq) ^ (e - 1) * (v : ZMod kq)) ^ e
      = (p : ZMod kq) ^ ((e - 1) * e) * (v : ZMod kq) ^ e := by rw [mul_pow, ← pow_mul]
    _ = (p : ZMod kq) ^ (e * (e - 1)) * (v : ZMod kq) ^ ((e - 1) + 1) := by
        rw [mul_comm (e - 1) e, Nat.sub_add_cancel he]
    _ = ((p : ZMod kq) ^ e) ^ (e - 1) * ((v : ZMod kq) ^ (e - 1) * (v : ZMod kq)) := by
        rw [pow_mul, pow_succ]
    _ = ((p : ZMod kq) ^ e * (v : ZMod kq)) ^ (e - 1) * (v : ZMod kq) := by
        rw [mul_pow]; ring
    _ = (v : ZMod kq) := by rw [hpv1, one_pow, one_mul]


/-- If `orderOf (2 : ZMod p) = 2 * k` and `0 < d < k`, then `Nat.Coprime p (2 ^ d + 1)`. -/
private theorem coprime_two_pow_add_one_of_lt_half_order {p k d : ℕ} (hp : p.Prime)
    (hord : orderOf (2 : ZMod p) = 2 * k) (hdpos : 0 < d) (hdlt : d < k) :
    Nat.Coprime p (2 ^ d + 1) := by
  refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
  have h0 : ((2 ^ d + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdv
  push_cast at h0
  have h2d : (2 : ZMod p) ^ d = -1 := eq_neg_of_add_eq_zero_left h0
  have h22d : (2 : ZMod p) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, h2d]
    norm_num
  have hord_dvd : orderOf (2 : ZMod p) ∣ 2 * d := orderOf_dvd_of_pow_eq_one h22d
  rw [hord] at hord_dvd
  have hle : 2 * k ≤ 2 * d := Nat.le_of_dvd (by omega) hord_dvd
  omega

/-- If `2 ^ a = 1` in `ZMod q` for an odd `a`, then `orderOf (2 : ZMod q) % 4 ≠ 2`. -/
private theorem order_mod_four_ne_two_of_pow_odd {q a : ℕ} (ha : a % 2 = 1)
    (hpow : (2 : ZMod q) ^ a = 1) : orderOf (2 : ZMod q) % 4 ≠ 2 := by
  intro hord
  have hd : orderOf (2 : ZMod q) ∣ a := orderOf_dvd_of_pow_eq_one hpow
  have h2d : 2 ∣ orderOf (2 : ZMod q) := by omega
  have h2a : 2 ∣ a := h2d.trans hd
  omega

/-- If `2 ^ (4 * b) = 1` and `2 ^ (2 * b) ≠ 1` in `ZMod q`, then `orderOf (2 : ZMod q) % 4 ≠ 2`. -/
private theorem order_mod_four_ne_two_of_pow_even {q b : ℕ}
    (h4 : (2 : ZMod q) ^ (4 * b) = 1) (h2 : (2 : ZMod q) ^ (2 * b) ≠ 1) :
    orderOf (2 : ZMod q) % 4 ≠ 2 := by
  intro hord
  set k := orderOf (2 : ZMod q) / 2
  have hdk : orderOf (2 : ZMod q) = 2 * k := by omega
  have hkodd : Nat.Coprime k 2 := Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))
  have hd4 : 2 * k ∣ 2 * (2 * b) := by
    rw [← hdk, show 2 * (2 * b) = 4 * b by ring]
    exact orderOf_dvd_of_pow_eq_one h4
  have hk2b : k ∣ 2 * b := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd4
  have hkb : k ∣ b := hkodd.dvd_of_dvd_mul_left hk2b
  have h2k2b : orderOf (2 : ZMod q) ∣ 2 * b := by
    rw [hdk]
    exact Nat.mul_dvd_mul_left 2 hkb
  exact h2 (orderOf_dvd_iff_pow_eq_one.1 h2k2b)

/-- Prime-factor detection for `orderOf (2 : ZMod q) / 2`. -/
private theorem prime_dvd_half_order {q ℓ a b : ℕ} (hℓ : ℓ.Prime)
    (hord : orderOf (2 : ZMod q) % 4 = 2)
    (hpow1 : (2 : ZMod q) ^ (2 * (ℓ ^ a * b)) = 1)
    (hpow2 : (2 : ZMod q) ^ (2 * b) ≠ 1) :
    ℓ ∣ orderOf (2 : ZMod q) / 2 := by
  set k := orderOf (2 : ZMod q) / 2
  have hdk : orderOf (2 : ZMod q) = 2 * k := by omega
  have hd : 2 * k ∣ 2 * (ℓ ^ a * b) := by
    rw [← hdk]
    exact orderOf_dvd_of_pow_eq_one hpow1
  have hk : k ∣ ℓ ^ a * b := Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd
  by_contra hnot
  have hcop : Nat.Coprime k ℓ := (Nat.Prime.coprime_iff_not_dvd hℓ).2 hnot |>.symm
  have hkb : k ∣ b := (hcop.pow_right a).dvd_of_dvd_mul_left hk
  have hd2b : orderOf (2 : ZMod q) ∣ 2 * b := by
    rw [hdk]
    exact Nat.mul_dvd_mul_left 2 hkb
  exact hpow2 (orderOf_dvd_iff_pow_eq_one.1 hd2b)

/-- Projecting a `d`-th power witness from `ZMod kq` to `ZMod ℓ` when `ℓ ∣ kq`. -/
private theorem not_pow_of_mod_dvd {kq ℓ d t : ℕ} (hℓ : ℓ ∣ kq)
    (hno : ∀ x : ZMod ℓ, x ^ d ≠ (t : ZMod ℓ)) :
    ¬ ∃ x : ZMod kq, x ^ d = (t : ZMod kq) := by
  rintro ⟨x, hx⟩
  have hproj := congrArg (ZMod.castHom hℓ (ZMod ℓ)) hx
  rw [map_pow, map_natCast] at hproj
  exact hno _ hproj

/-- Fermat helper for concrete odd primes: `(2 : ZMod q) ^ (q - 1) = 1`. -/
private theorem two_pow_pred_eq_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (2 : ZMod q) ^ (q - 1) = 1 := by
  have := Fact.mk hq
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h2
    have hdv := (ZMod.natCast_eq_zero_iff 2 q).1 h2'
    have := Nat.le_of_dvd (by norm_num) hdv
    have := hq.two_le
    omega
  exact ZMod.pow_card_sub_one_eq_one h2ne

/-- If `p` is prime and `p ^ e ∣ A * B` with `Nat.Coprime A B`, then `p ^ e ∣ A ∨ p ^ e ∣ B`. -/
private theorem prime_pow_dvd_mul_coprime {p e A B : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime A B) (hdvd : p ^ e ∣ A * B) : p ^ e ∣ A ∨ p ^ e ∣ B := by
  by_cases hpA : p ∣ A
  · left
    have hpB : ¬ p ∣ B := fun hB => by
      have hg : p ∣ Nat.gcd A B := Nat.dvd_gcd hpA hB
      rw [hcop.gcd_eq_one] at hg
      exact hp.one_lt.ne' (Nat.dvd_one.1 hg)
    have hcop_pB : Nat.Coprime (p ^ e) B :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpB).pow_left e
    exact hcop_pB.dvd_of_dvd_mul_right hdvd
  · right
    have hcop_pA : Nat.Coprime (p ^ e) A :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpA).pow_left e
    exact hcop_pA.dvd_of_dvd_mul_left hdvd

/-- No prime `p` divides a prime `Q` to an `e`-th power (`2 ≤ e`). -/
private theorem not_pow_dvd_prime {p Q e : ℕ} (he : 2 ≤ e) (hp : p.Prime) (hQ : Q.Prime) :
    ¬ p ^ e ∣ Q := by
  intro hdvd
  have hpQ : p ∣ Q := (dvd_pow_self p (by omega)).trans hdvd
  have hpeq : p = Q := (Nat.prime_dvd_prime_iff_eq hp hQ).1 hpQ
  subst hpeq
  have hle : p ^ e ≤ p := Nat.le_of_dvd hp.pos hdvd
  have hp2 : 2 ≤ p := hp.two_le
  have hsq_le : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
  nlinarith



/-- O(1) Euler criterion for `d`-th power non-residues modulo a prime `ℓ ∣ kq`. -/
private theorem not_pow_of_euler {kq ℓ d t g : ℕ} (hℓ : ℓ ∣ kq) (hℓp : ℓ.Prime)
    (hgd : g ∣ d) (hgl : g ∣ ℓ - 1) (ht : t % ℓ ≠ 0)
    (hpow : (t : ZMod ℓ) ^ ((ℓ - 1) / g) ≠ 1) :
    ¬ ∃ x : ZMod kq, x ^ d = (t : ZMod kq) := by
  have := Fact.mk hℓp
  rintro ⟨x, hx⟩
  have hproj := congrArg (ZMod.castHom hℓ (ZMod ℓ)) hx
  rw [map_pow, map_natCast] at hproj
  set y : ZMod ℓ := ZMod.castHom hℓ (ZMod ℓ) x
  have htne : (t : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdv := (ZMod.natCast_eq_zero_iff t ℓ).1 h0
    exact ht (Nat.mod_eq_zero_of_dvd hdv)
  have hyne : y ≠ 0 := by
    intro h0
    have hdpos : d ≠ 0 := by
      intro hd0
      rw [hd0, pow_zero] at hproj
      rw [← hproj, one_pow] at hpow
      exact hpow rfl
    rw [h0, zero_pow hdpos] at hproj
    exact htne hproj.symm
  obtain ⟨a, ha⟩ := hgd
  obtain ⟨b, hb⟩ := hgl
  have hgpos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | hp'
    · rw [zero_mul] at hb
      have := hℓp.two_le
      omega
    · exact hp'
  have hdiv : (ℓ - 1) / g = b := by rw [hb, Nat.mul_div_cancel_left _ hgpos]
  apply hpow
  rw [← hproj, ← pow_mul, ha, hdiv]
  have hexp : g * a * b = (ℓ - 1) * a := by rw [hb]; ring
  rw [hexp, pow_mul, ZMod.pow_card_sub_one_eq_one hyne, one_pow]

private theorem duodecic_cofactor_ge_566 {v p : ℕ} (hp : p.Prime) (hp108 : 10800000 ≤ p)
    (hv16 : v % 16 = 2 ∨ v % 16 = 6) (hvlo : 282 ≤ v)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 281 ≤ orderOf (2 : ZMod p) / 2)
    (hk_v : orderOf (2 : ZMod p) / 2 ∣ v - 1)
    (hpk : p ^ 12 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 12 * v ∣ 2 ^ (p ^ 12 * v) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 12 * v →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 12 * v) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 12 = (v : ZMod (orderOf (2 : ZMod q) / 2))) :
    566 ≤ v := by
  have hpos : 0 < p ^ 12 * v := by
    have : 1 ≤ p ^ 12 := Nat.one_le_pow 12 p hp.pos
    nlinarith
  have hlo : 10800000 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp108 12
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 10800000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ v := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ v := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ v := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ v := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 12 * v := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot73 : ¬ 73 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot233 : ¬ 233 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 233) (a := 29) (by norm_num) (by decide +kernel)
      (hfac 233 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot89 : ¬ 89 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot193 : ¬ 193 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 193) (b := 24) (by decide +kernel) (by decide +kernel)
      (hfac 193 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot241 : ¬ 241 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 241) (b := 6) (by decide +kernel) (by decide +kernel)
      (hfac 241 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot257 : ¬ 257 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 257) (b := 4) (by decide +kernel) (by decide +kernel)
      (hfac 257 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne402 : v ≠ 402 := by
    intro h402; subst h402
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 3) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 12 * 402 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 67) / 2) (p ^ 12 * 402) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne326 : v ≠ 326 := by
    intro h326; subst h326
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h3 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne354 : v ≠ 354 := by
    intro h354; subst h354
    have hinfo := hfac 59 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h29 : 29 ∣ orderOf (2 : ZMod 59) / 2 :=
      prime_dvd_half_order (q := 59) (ℓ := 29) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h29 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne418 : v ≠ 418 := by
    intro h418; subst h418
    have hinfo := hfac 11 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 11) / 2 :=
      prime_dvd_half_order (q := 11) (ℓ := 5) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h5 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne422 : v ≠ 422 := by
    intro h422; subst h422
    have hinfo := hfac 211 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 211) / 2 :=
      prime_dvd_half_order (q := 211) (ℓ := 3) (a := 1) (b := 35)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h3 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne498 : v ≠ 498 := by
    intro h498; subst h498
    have hinfo := hfac 83 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h41 : 41 ∣ orderOf (2 : ZMod 83) / 2 :=
      prime_dvd_half_order (q := 83) (ℓ := 41) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h41 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne502 : v ≠ 502 := by
    intro h502; subst h502
    have hinfo := hfac 251 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 251) / 2 :=
      prime_dvd_half_order (q := 251) (ℓ := 5) (a := 3) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h5 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne562 : v ≠ 562 := by
    intro h562; subst h562
    have hinfo := hfac 281 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 281) / 2 :=
      prime_dvd_half_order (q := 281) (ℓ := 5) (a := 1) (b := 28)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h5 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne358 : v ≠ 358 := by
    intro h358; subst h358
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk357 : k = 357 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk357] at hpk hord_eq
    have hfac357 : 2 ^ 357 + 1 = (2 ^ 119 + 1) * 441711766194596082395824375185729628292256976326446803078498020182982657 := by decide +kernel
    rw [hfac357] at hpk
    have hcop_pre : Nat.Coprime (p ^ 12) (2 ^ 119 + 1) := (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 12
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    have hle := Nat.le_of_dvd (by norm_num) hdvd0; norm_num at hlo; omega
  have hne454 : v ≠ 454 := by
    intro h454; subst h454
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk453 : k = 453 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk453] at hpk hord_eq
    have hfac453 : 2 ^ 453 + 1 = ((2 ^ 151 + 1) * (3 * 907)) * (517254509127776984416317604049096270061751315459 * 5789297444343221862596731102919959957963) := by decide +kernel
    rw [hfac453] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 151 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 907) := (hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 907 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 12) ((2 ^ 151 + 1) * (3 * 907)) := (hcop_sub.mul_right hcop_sm).pow_left 12
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    · have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    · have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  by_contra hlt
  if hlt_0 : v < 418 then
    have hcases : v = 290 ∨ v = 294 ∨ v = 306 ∨ v = 310 ∨ v = 322 ∨ v = 326 ∨ v = 338 ∨ v = 342 ∨ v = 354 ∨ v = 358 ∨ v = 370 ∨ v = 374 ∨ v = 386 ∨ v = 390 ∨ v = 402 ∨ v = 406 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot73 hnot233 hnot89 hnot17 hnot193 hnot241 hnot257 hne402 hne326 hne354 hne418 hne422 hne498 hne502 hne562 hne358 hne454
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot5 (by decide)
    · exact hnot7 (by decide)
    · exact hnot9 (by decide)
    · exact hnot5 (by decide)
    · exact hnot7 (by decide)
    · exact hne326 rfl
    · exact hnot13 (by decide)
    · exact hnot9 (by decide)
    · exact hne354 rfl
    · exact hne358 rfl
    · exact hnot5 (by decide)
    · exact hnot17 (by decide)
    · exact hnot193 (by decide)
    · exact hnot5 (by decide)
    · exact hne402 rfl
    · exact hnot7 (by decide)
  else if hlt_1 : v < 546 then
    have hcases : v = 418 ∨ v = 422 ∨ v = 434 ∨ v = 438 ∨ v = 450 ∨ v = 454 ∨ v = 466 ∨ v = 470 ∨ v = 482 ∨ v = 486 ∨ v = 498 ∨ v = 502 ∨ v = 514 ∨ v = 518 ∨ v = 530 ∨ v = 534 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot73 hnot233 hnot89 hnot17 hnot193 hnot241 hnot257 hne402 hne326 hne354 hne418 hne422 hne498 hne502 hne562 hne358 hne454
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne418 rfl
    · exact hne422 rfl
    · exact hnot7 (by decide)
    · exact hnot73 (by decide)
    · exact hnot5 (by decide)
    · exact hne454 rfl
    · exact hnot233 (by decide)
    · exact hnot5 (by decide)
    · exact hnot241 (by decide)
    · exact hnot9 (by decide)
    · exact hne498 rfl
    · exact hne502 rfl
    · exact hnot257 (by decide)
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hnot89 (by decide)
  else
    have hcases : v = 546 ∨ v = 550 ∨ v = 562 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot73 hnot233 hnot89 hnot17 hnot193 hnot241 hnot257 hne402 hne326 hne354 hne418 hne422 hne498 hne502 hne562 hne358 hne454
      omega
    rcases hcases with rfl | rfl | rfl
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hne562 rfl
private theorem duodecic_cofactor_ge_850 {v p : ℕ} (hp : p.Prime) (hp108 : 10800000 ≤ p)
    (hv16 : v % 16 = 2 ∨ v % 16 = 6) (hvlo : 566 ≤ v)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 281 ≤ orderOf (2 : ZMod p) / 2)
    (hk_v : orderOf (2 : ZMod p) / 2 ∣ v - 1)
    (hpk : p ^ 12 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 12 * v ∣ 2 ^ (p ^ 12 * v) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 12 * v →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 12 * v) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 12 = (v : ZMod (orderOf (2 : ZMod q) / 2))) :
    850 ≤ v := by
  have hpos : 0 < p ^ 12 * v := by
    have : 1 ≤ p ^ 12 := Nat.one_le_pow 12 p hp.pos
    nlinarith
  have hlo : 10800000 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp108 12
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 10800000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot13 : ¬ 13 ∣ v := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot5 : ¬ 5 ∣ v := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ v := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot289 : ¬ 289 ∣ v := fun h => by
    have hsq : 17 ^ 2 ∣ p ^ 12 * v := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot9 : ¬ 9 ∣ v := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 12 * v := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot361 : ¬ 361 ∣ v := fun h => by
    have hsq : 19 ^ 2 ∣ p ^ 12 * v := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot121 : ¬ 121 ∣ v := fun h => by
    have hsq : 11 ^ 2 ∣ p ^ 12 * v := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot337 : ¬ 337 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 337) (a := 21) (by norm_num) (by decide +kernel)
      (hfac 337 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot313 : ¬ 313 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 313) (b := 39) (by decide +kernel) (by decide +kernel)
      (hfac 313 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot353 : ¬ 353 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 353) (b := 22) (by decide +kernel) (by decide +kernel)
      (hfac 353 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot401 : ¬ 401 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 401) (b := 50) (by decide +kernel) (by decide +kernel)
      (hfac 401 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot409 : ¬ 409 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 409) (b := 51) (by decide +kernel) (by decide +kernel)
      (hfac 409 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne834 : v ≠ 834 := by
    intro h834; subst h834
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 3) (a := 1) (b := 23)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 12 * 834 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 139) / 2) (p ^ 12 * 834) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne614 : v ≠ 614 := by
    intro h614; subst h614
    have hinfo := hfac 307 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 307) / 2 :=
      prime_dvd_half_order (q := 307) (ℓ := 3) (a := 2) (b := 17)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h3 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne642 : v ≠ 642 := by
    intro h642; subst h642
    have hinfo := hfac 107 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h53 : 53 ∣ orderOf (2 : ZMod 107) / 2 :=
      prime_dvd_half_order (q := 107) (ℓ := 53) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h53 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne662 : v ≠ 662 := by
    intro h662; subst h662
    have hinfo := hfac 331 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 331) / 2 :=
      prime_dvd_half_order (q := 331) (ℓ := 3) (a := 1) (b := 55)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h3 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne694 : v ≠ 694 := by
    intro h694; subst h694
    have hinfo := hfac 347 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h173 : 173 ∣ orderOf (2 : ZMod 347) / 2 :=
      prime_dvd_half_order (q := 347) (ℓ := 173) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h173 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne758 : v ≠ 758 := by
    intro h758; subst h758
    have hinfo := hfac 379 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 379) / 2 :=
      prime_dvd_half_order (q := 379) (ℓ := 3) (a := 3) (b := 7)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h3 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne786 : v ≠ 786 := by
    intro h786; subst h786
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 13) (a := 1) (b := 5)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h13 (g := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne838 : v ≠ 838 := by
    intro h838; subst h838
    have hinfo := hfac 419 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h11 : 11 ∣ orderOf (2 : ZMod 419) / 2 :=
      prime_dvd_half_order (q := 419) (ℓ := 11) (a := 1) (b := 19)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h11 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne566 : v ≠ 566 := by
    intro h566; subst h566
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk565 : k = 565 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk565] at hpk hord_eq
    have hfac565 : 2 ^ 565 + 1 = ((2 ^ 113 + 1) * (11 * 19211)) * 55032010963083225277133748781276216891770769029556852777446173842960223493066409672741791064238834027799294487913679490115371458761 := by decide +kernel
    rw [hfac565] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 113 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (11 * 19211) := (hcop_lt 11 (by norm_num) (by norm_num)).mul_right (hcop_lt 19211 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 12) ((2 ^ 113 + 1) * (11 * 19211)) := (hcop_sub.mul_right hcop_sm).pow_left 12
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    exact not_pow_dvd_prime (by norm_num) hp prime_Q131_565 hdvd0
  by_contra hlt
  if hlt_0 : v < 694 then
    have hcases : v = 566 ∨ v = 578 ∨ v = 582 ∨ v = 594 ∨ v = 598 ∨ v = 610 ∨ v = 614 ∨ v = 626 ∨ v = 630 ∨ v = 642 ∨ v = 646 ∨ v = 658 ∨ v = 662 ∨ v = 674 ∨ v = 678 ∨ v = 690 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot13 hnot5 hnot7 hnot289 hnot9 hnot361 hnot121 hnot337 hnot97 hnot313 hnot17 hnot113 hnot353 hnot401 hnot409 hnot137 hne834 hne614 hne642 hne662 hne694 hne758 hne786 hne838 hne566
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne566 rfl
    · exact hnot289 (by decide)
    · exact hnot97 (by decide)
    · exact hnot9 (by decide)
    · exact hnot13 (by decide)
    · exact hnot5 (by decide)
    · exact hne614 rfl
    · exact hnot313 (by decide)
    · exact hnot5 (by decide)
    · exact hne642 rfl
    · exact hnot17 (by decide)
    · exact hnot7 (by decide)
    · exact hne662 rfl
    · exact hnot337 (by decide)
    · exact hnot113 (by decide)
    · exact hnot5 (by decide)
  else if hlt_1 : v < 822 then
    have hcases : v = 694 ∨ v = 706 ∨ v = 710 ∨ v = 722 ∨ v = 726 ∨ v = 738 ∨ v = 742 ∨ v = 754 ∨ v = 758 ∨ v = 770 ∨ v = 774 ∨ v = 786 ∨ v = 790 ∨ v = 802 ∨ v = 806 ∨ v = 818 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot13 hnot5 hnot7 hnot289 hnot9 hnot361 hnot121 hnot337 hnot97 hnot313 hnot17 hnot113 hnot353 hnot401 hnot409 hnot137 hne834 hne614 hne642 hne662 hne694 hne758 hne786 hne838 hne566
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne694 rfl
    · exact hnot353 (by decide)
    · exact hnot5 (by decide)
    · exact hnot361 (by decide)
    · exact hnot121 (by decide)
    · exact hnot9 (by decide)
    · exact hnot7 (by decide)
    · exact hnot13 (by decide)
    · exact hne758 rfl
    · exact hnot5 (by decide)
    · exact hnot9 (by decide)
    · exact hne786 rfl
    · exact hnot5 (by decide)
    · exact hnot401 (by decide)
    · exact hnot13 (by decide)
    · exact hnot409 (by decide)
  else
    have hcases : v = 822 ∨ v = 834 ∨ v = 838 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot13 hnot5 hnot7 hnot289 hnot9 hnot361 hnot121 hnot337 hnot97 hnot313 hnot17 hnot113 hnot353 hnot401 hnot409 hnot137 hne834 hne614 hne642 hne662 hne694 hne758 hne786 hne838 hne566
      omega
    rcases hcases with rfl | rfl | rfl
    · exact hnot137 (by decide)
    · exact hne834 rfl
    · exact hne838 rfl
private theorem duodecic_cofactor_ge_1126 {v p : ℕ} (hp : p.Prime) (hp108 : 10800000 ≤ p)
    (hv16 : v % 16 = 2 ∨ v % 16 = 6) (hvlo : 850 ≤ v)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 281 ≤ orderOf (2 : ZMod p) / 2)
    (hk_v : orderOf (2 : ZMod p) / 2 ∣ v - 1)
    (hpk : p ^ 12 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 12 * v ∣ 2 ^ (p ^ 12 * v) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 12 * v →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 12 * v) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 12 = (v : ZMod (orderOf (2 : ZMod q) / 2))) :
    1126 ≤ v := by
  have hpos : 0 < p ^ 12 * v := by
    have : 1 ≤ p ^ 12 := Nat.one_le_pow 12 p hp.pos
    nlinarith
  have hlo : 10800000 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp108 12
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 10800000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ v := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ v := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ v := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot23 : ¬ 23 ∣ v := fun h => by
    have h8 := (hfac 23 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ v := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 12 * v := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot433 : ¬ 433 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 433) (b := 18) (by decide +kernel) (by decide +kernel)
      (hfac 433 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot449 : ¬ 449 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 449) (b := 56) (by decide +kernel) (by decide +kernel)
      (hfac 449 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot41 : ¬ 41 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot457 : ¬ 457 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 457) (b := 19) (by decide +kernel) (by decide +kernel)
      (hfac 457 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot521 : ¬ 521 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 521) (b := 65) (by decide +kernel) (by decide +kernel)
      (hfac 521 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne978 : v ≠ 978 := by
    intro h978; subst h978
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 12 * 978 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 163) / 2) (p ^ 12 * 978) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne886 : v ≠ 886 := by
    intro h886; subst h886
    have hinfo := hfac 443 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 443) / 2 :=
      prime_dvd_half_order (q := 443) (ℓ := 13) (a := 1) (b := 17)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h13 (g := 12) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne982 : v ≠ 982 := by
    intro h982; subst h982
    have hinfo := hfac 491 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 491) / 2 :=
      prime_dvd_half_order (q := 491) (ℓ := 5) (a := 1) (b := 49)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h5 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne998 : v ≠ 998 := by
    intro h998; subst h998
    have hinfo := hfac 499 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h83 : 83 ∣ orderOf (2 : ZMod 499) / 2 :=
      prime_dvd_half_order (q := 499) (ℓ := 83) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h83 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne1046 : v ≠ 1046 := by
    intro h1046; subst h1046
    have hinfo := hfac 523 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 523) / 2 :=
      prime_dvd_half_order (q := 523) (ℓ := 3) (a := 2) (b := 29)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h3 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne1074 : v ≠ 1074 := by
    intro h1074; subst h1074
    have hinfo := hfac 179 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h89 : 89 ∣ orderOf (2 : ZMod 179) / 2 :=
      prime_dvd_half_order (q := 179) (ℓ := 89) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h89 (g := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne1094 : v ≠ 1094 := by
    intro h1094; subst h1094
    have hinfo := hfac 547 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 547) / 2 :=
      prime_dvd_half_order (q := 547) (ℓ := 3) (a := 1) (b := 91)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_euler h3 (g := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) hinfo.2.2.2
  have hne934 : v ≠ 934 := by
    intro h934; subst h934
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk933 : k = 311 ∨ k = 933 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 3 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rcases hk933 with hk311 | hk933
    · rw [hk311] at hpk
      have hfac311 : 2 ^ 311 + 1 = (3 * 64067) * 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 := by decide +kernel
      rw [hfac311] at hpk
      have hcop_pre : Nat.Coprime (p ^ 12) (3 * 64067) := ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 64067 (by norm_num) (by norm_num))).pow_left 12
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      exact not_pow_dvd_prime (by norm_num) hp prime_Q89_311 hdvd0
    · rw [hk933] at hpk hord_eq
      have hfac933 : 2 ^ 933 + 1 = ((2 ^ 311 + 1) * (3 * 1867 * 121291)) * ((194897580917406265505585947535435763750785971 * 12343567541333276505756188308377528186062869621904858161) * 10649176061980030962382889425527125072899339389979575093392630867560594428623617) := by decide +kernel
      rw [hfac933] at hpk
      have hcop_sub : Nat.Coprime p (2 ^ 311 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 1867 * 121291) := ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 1867 (by norm_num) (by norm_num))).mul_right (hcop_lt 121291 (by norm_num) (by norm_num))
      have hcop_pre : Nat.Coprime (p ^ 12) ((2 ^ 311 + 1) * (3 * 1867 * 121291)) := (hcop_sub.mul_right hcop_sm).pow_left 12
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0L with hdvd0LL | hdvd0LR
        · have hle := Nat.le_of_dvd (by norm_num) hdvd0LL; norm_num at hlo; omega
        · have hle := Nat.le_of_dvd (by norm_num) hdvd0LR; norm_num at hlo; omega
      · have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  have hne946 : v ≠ 946 := by
    intro h946; subst h946
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk945 : k = 315 ∨ k = 945 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 3 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rcases hk945 with hk315 | hk945
    · rw [hk315] at hpk hord_eq
      have hfac315 : 2 ^ 315 + 1 = (2 ^ 105 + 1) * 1645504557321206042154969182557309940163528562292731968846036993 := by decide +kernel
      rw [hfac315] at hpk
      have hcop_pre : Nat.Coprime (p ^ 12) (2 ^ 105 + 1) := (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 12
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      have hle := Nat.le_of_dvd (by norm_num) hdvd0; norm_num at hlo; omega
    · rw [hk945] at hpk hord_eq
      have hfac945 : 2 ^ 945 + 1 = ((2 ^ 315 + 1) * (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827)) * ((2762477550173827192956649073183513981683 * 535027074087349862035936711342201) * 295845677311385927802340822188610962995309865090692754485103015102753461634318886568104825051) := by decide +kernel
      rw [hfac945] at hpk
      have hcop_sub : Nat.Coprime p (2 ^ 315 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827) := ((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 379 (by norm_num) (by norm_num))).mul_right (hcop_lt 811 (by norm_num) (by norm_num))).mul_right (hcop_lt 15121 (by norm_num) (by norm_num))).mul_right (hcop_lt 69931 (by norm_num) (by norm_num))).mul_right (hcop_lt 87211 (by norm_num) (by norm_num))).mul_right (hcop_lt 119827 (by norm_num) (by norm_num))
      have hcop_pre : Nat.Coprime (p ^ 12) ((2 ^ 315 + 1) * (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827)) := (hcop_sub.mul_right hcop_sm).pow_left 12
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0L with hdvd0LL | hdvd0LR
        · have hle := Nat.le_of_dvd (by norm_num) hdvd0LL; norm_num at hlo; omega
        · have hle := Nat.le_of_dvd (by norm_num) hdvd0LR; norm_num at hlo; omega
      · exact not_pow_dvd_prime (by norm_num) hp prime_Q93_945 hdvd0R
  by_contra hlt
  if hlt_0 : v < 978 then
    have hcases : v = 850 ∨ v = 854 ∨ v = 866 ∨ v = 870 ∨ v = 882 ∨ v = 886 ∨ v = 898 ∨ v = 902 ∨ v = 914 ∨ v = 918 ∨ v = 930 ∨ v = 934 ∨ v = 946 ∨ v = 950 ∨ v = 962 ∨ v = 966 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot23 hnot9 hnot433 hnot449 hnot41 hnot457 hnot521 hnot17 hne978 hne886 hne982 hne998 hne1046 hne1074 hne1094 hne934 hne946
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot5 (by decide)
    · exact hnot7 (by decide)
    · exact hnot433 (by decide)
    · exact hnot5 (by decide)
    · exact hnot7 (by decide)
    · exact hne886 rfl
    · exact hnot449 (by decide)
    · exact hnot41 (by decide)
    · exact hnot457 (by decide)
    · exact hnot9 (by decide)
    · exact hnot5 (by decide)
    · exact hne934 rfl
    · exact hne946 rfl
    · exact hnot5 (by decide)
    · exact hnot13 (by decide)
    · exact hnot7 (by decide)
  else if hlt_1 : v < 1106 then
    have hcases : v = 978 ∨ v = 982 ∨ v = 994 ∨ v = 998 ∨ v = 1010 ∨ v = 1014 ∨ v = 1026 ∨ v = 1030 ∨ v = 1042 ∨ v = 1046 ∨ v = 1058 ∨ v = 1062 ∨ v = 1074 ∨ v = 1078 ∨ v = 1090 ∨ v = 1094 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot23 hnot9 hnot433 hnot449 hnot41 hnot457 hnot521 hnot17 hne978 hne886 hne982 hne998 hne1046 hne1074 hne1094 hne934 hne946
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne978 rfl
    · exact hne982 rfl
    · exact hnot7 (by decide)
    · exact hne998 rfl
    · exact hnot5 (by decide)
    · exact hnot13 (by decide)
    · exact hnot9 (by decide)
    · exact hnot5 (by decide)
    · exact hnot521 (by decide)
    · exact hne1046 rfl
    · exact hnot23 (by decide)
    · exact hnot9 (by decide)
    · exact hne1074 rfl
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hne1094 rfl
  else
    have hcases : v = 1106 ∨ v = 1110 ∨ v = 1122 := by
      clear hp hp108 hord_p hklo hk_v hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot23 hnot9 hnot433 hnot449 hnot41 hnot457 hnot521 hnot17 hne978 hne886 hne982 hne998 hne1046 hne1074 hne1094 hne934 hne946
      omega
    rcases hcases with rfl | rfl | rfl
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hnot17 (by decide)

/-- No prime `p` with `9600000 ≤ p < 10800000` and `p % 8 = 3` satisfies
`p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 9600000 ≤ p → p < 10800000 → p % 8 = 3 →
    ¬ p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Duodecic super-Wieferich branch (`p ^ 12 ∣ n`, writing `n = p ^ 12 * v`) with `10800000 ≤ p`,
`p % 8 = 3`, `p ^ 12 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 12 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 12 ∣ 2 ^ (v - 1) + 1`, `v % 16 ∈ {2, 6}`, `1126 ≤ v`, `281 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ v - 1`, and coprimality + duodecic-residue constraints at every odd
prime divisor `q ∣ p ^ 12 * v`. -/
def H2 : Prop :=
  ∀ v p : ℕ, p.Prime → 10800000 ≤ p → p % 8 = 3 →
    p ^ 12 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 12 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 12 ∣ 2 ^ (v - 1) + 1 →
    (v % 16 = 2 ∨ v % 16 = 6) → 1126 ≤ v →
    281 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ v - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 12 * v →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 12 * v) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 12 = (v : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 12 * v ∣ 2 ^ (p ^ 12 * v) + 2)

/-- Exact-undecic super-Wieferich branch (`p ^ 11 ∥ n`, writing `n = p ^ 11 * u` with
`Nat.Coprime p u`) with `10800000 ≤ p`, `p % 8 = 3`, `p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1`,
`p ^ 11 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, `p ^ 11 ∣ 2 ^ (u - 1) + 1`, `u % 16 ∈ {2, 6}`,
`758 ≤ u`, `259 ≤ orderOf (2 : ZMod p) / 2`, `orderOf (2 : ZMod p) / 2 ∣ u - 1`, and coprimality +
undecic-residue constraints at every odd prime divisor `q ∣ p ^ 11 * u`. -/
def H3 : Prop :=
  ∀ u p : ℕ, p.Prime → 10800000 ≤ p → p % 8 = 3 → Nat.Coprime p u →
    p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 11 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 11 ∣ 2 ^ (u - 1) + 1 →
    (u % 16 = 2 ∨ u % 16 = 6) → 758 ≤ u →
    259 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ u - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 11 * u →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 11 * u) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 11 = (u : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 11 * u ∣ 2 ^ (p ^ 11 * u) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 u p hp hp96 hp8 hw11 hpk11 hpu11 hu16 hu758 hk257 hk_u hfac hdvd
  have hp108 : 10800000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp96 (by omega) hp8 hw11
  have hp_dvd_n : p ∣ p ^ 11 * u :=
    (dvd_pow_self p (by norm_num : 11 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2.1
  set k := orderOf (2 : ZMod p) / 2 with hkdef
  have hkodd : k % 2 = 1 := by omega
  have hk_pm1 : k ∣ p - 1 := by
    have h2p : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one hp (by omega)
    have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h2p
    have h2k : 2 * k = orderOf (2 : ZMod p) := by omega
    exact (dvd_mul_left k 2).trans (h2k ▸ hd)
  have hk259 : 259 ≤ k := by
    by_contra hlt
    have hk257' : k ≤ 257 := by omega
    have hle : p ^ 11 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk11
    have hpow : 2 ^ k ≤ 2 ^ 257 := Nat.pow_le_pow_right (by norm_num) hk257'
    have hlo : 10800000 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp108 11
    norm_num at hpow hlo
    omega
  by_cases hpu_dvd : p ∣ u
  · obtain ⟨v, rfl⟩ := hpu_dvd
    have hneq12 : p ^ 11 * (p * v) = p ^ 12 * v := by ring
    rw [hneq12] at hfac hdvd
    have hv16 : v % 16 = 2 ∨ v % 16 = 6 := cofactor_mod_sixteen_div hp8 hu16
    have hvpos : 0 < v := by omega
    have hv4 : v % 4 = 2 := by omega
    obtain ⟨hw12, hpk12, hpv12⟩ := duodecic_wieferich_of_dvd hp (by omega) hp8 hv4 hdvd hp_ord4
    have hk_v : k ∣ v - 1 := by
      have hpv : p * v - 1 = (p - 1) * v + (v - 1) := by
        have : 1 ≤ p * v := by nlinarith
        zify [this, show 1 ≤ p by omega, show 1 ≤ v by omega]
        ring
      rw [hpv] at hk_u
      exact (Nat.dvd_add_right (hk_pm1.mul_right v)).1 hk_u
    have hk281 : 281 ≤ k := by
      by_contra hlt
      have hk279 : k ≤ 279 := by omega
      have hle : p ^ 12 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk12
      have hpow : 2 ^ k ≤ 2 ^ 279 := Nat.pow_le_pow_right (by norm_num) hk279
      have hlo : 10800000 ^ 12 ≤ p ^ 12 := Nat.pow_le_pow_left hp108 12
      norm_num at hpow hlo
      omega
    have hv282 : 282 ≤ v := by
      have hv1pos : 0 < v - 1 := by omega
      have hle : k ≤ v - 1 := Nat.le_of_dvd hv1pos hk_v
      omega
    have hfac_duodec : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 12 * v →
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
        Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 12 * v) ∧
        ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
          x ^ 12 = (v : ZMod (orderOf (2 : ZMod q) / 2)) := by
      intro q hq hq2 hqn
      obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
      exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp hvpos hdvd hq hq2 hqn hqord⟩
    have hv566 : 566 ≤ v :=
      duodecic_cofactor_ge_566 hp hp108 hv16 hv282 hp_ord4 hk281 hk_v hpk12 hdvd hfac_duodec
    have hv850 : 850 ≤ v :=
      duodecic_cofactor_ge_850 hp hp108 hv16 hv566 hp_ord4 hk281 hk_v hpk12 hdvd hfac_duodec
    have hv1126 : 1126 ≤ v :=
      duodecic_cofactor_ge_1126 hp hp108 hv16 hv850 hp_ord4 hk281 hk_v hpk12 hdvd hfac_duodec
    exact h2 v p hp hp108 hp8 hw12 hpk12 hpv12 hv16 hv1126 hk281 hk_v hfac_duodec hdvd
  · have hcop_pu : Nat.Coprime p u := (Nat.Prime.coprime_iff_not_dvd hp).2 hpu_dvd
    exact h3 u p hp hp108 hp8 hcop_pu hw11 hpk11 hpu11 hu16 hu758 hk259 hk_u hfac hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
