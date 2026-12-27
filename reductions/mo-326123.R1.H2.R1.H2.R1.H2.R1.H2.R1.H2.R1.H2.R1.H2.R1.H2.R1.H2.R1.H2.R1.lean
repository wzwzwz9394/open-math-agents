import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step
-- mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Structural reduction of the decic super-Wieferich branch
`mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`.

Suppose `n = p ^ 10 * y` divides `2 ^ n + 2`, where `p ≥ 8400000` is a prime with `p % 8 = 3`,
`p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 10 ∣ 2 ^ k + 1` (for `k := orderOf (2 : ZMod p) / 2`),
`p ^ 10 ∣ 2 ^ (y - 1) + 1`, `y % 16 ∈ {2, 6}`, `1318 ≤ y`, `231 ≤ k`, `k ∣ y - 1`, and every odd
prime divisor `q ∣ n` satisfies `q % 8 ∈ {1, 3}`, `orderOf (2 : ZMod q) % 4 = 2`,
`Nat.Coprime k_q n`, and `∃ x : ZMod k_q, x ^ 10 = y`.

We prove unconditionally (once `9600000 ≤ p` is separated as the finite check `H1`):
* The exact-decic half-order bound rises from `231 ≤ k` to `233 ≤ k` (since `2 ^ 231 + 1 < 9600000 ^ 10`).
* When `p ∣ y`, writing `y = p * u` (so `n = p ^ 11 * u`), `p` lifts to an undecic super-Wieferich
  prime with `p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 11 ∣ 2 ^ k + 1`, `p ^ 11 ∣ 2 ^ (u - 1) + 1`,
  `257 ≤ k`, `k ∣ u - 1`, `u % 16 ∈ {2, 6}`, and the undecic-residue obstruction
  `∃ x : ZMod k_q, x ^ 11 = (u : ZMod k_q)` at every odd prime `q ∣ n`. Combining these with small
  prime, order, square, coprimality, undecic-residue, coprime size splits (`u = 258, 262, 326, 354,
  418, 454, 498, 502, 562`), and Pocklington/Morrison primality certificates (`Q107_421`, `Q131_565`,
  `Q115_613`, `Q110_641`, `Q96_661`, `Q109_693`) raises the undecic cofactor bound unconditionally
  from `258 ≤ u` to `758 ≤ u`.

This splits `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `8400000 ≤ p < 9600000` and `p % 8 = 3` satisfies
  `p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: undecic super-Wieferich branch (`p ^ 11 ∣ n`, `9600000 ≤ p`, `257 ≤ k`, `758 ≤ u`).
* `H3`: exact-decic super-Wieferich branch (`Nat.Coprime p y`, `9600000 ≤ p`, `233 ≤ k`, `1318 ≤ y`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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



private theorem prime_1490161 : Nat.Prime 1490161 :=
  pocklington_two (n := 1490161) (r1 := 887) (e1 := 1) (r2 := 2) (e2 := 4)
    (a := 11) (fuel := 23)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_515887 : Nat.Prime 515887 :=
  pocklington_two (n := 515887) (r1 := 173) (e1 := 1) (r2 := 71) (e2 := 1)
    (a := 2) (fuel := 21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_41812567469822731 : Nat.Prime 41812567469822731 :=
  pocklington_two (n := 41812567469822731) (r1 := 1490161) (e1 := 1) (r2 := 515887) (e2 := 1)
    (a := 2) (fuel := 58)
    (by norm_num) prime_1490161 prime_515887 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_4480243 : Nat.Prime 4480243 :=
  pocklington_two (n := 4480243) (r1 := 809) (e1 := 1) (r2 := 71) (e2 := 1)
    (a := 2) (fuel := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R44_421 : Nat.Prime 11324741473661338392648119250467190083675393 :=
  pocklington_two (n := 11324741473661338392648119250467190083675393) (r1 := 41812567469822731) (e1 := 1) (r2 := 4480243) (e2 := 1)
    (a := 2) (fuel := 146)
    (by norm_num) prime_41812567469822731 prime_4480243 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R57_421 : Nat.Prime 956836139315018533013064623170886809139516682588396992753 :=
  pocklington_one (n := 956836139315018533013064623170886809139516682588396992753) (r := 11324741473661338392648119250467190083675393) (a := 2) (fuel := 192)
    (by norm_num) prime_R44_421 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R90_421 : Nat.Prime 247383013534426872950568044322039695488065683903375838530519938543871971906425482770014961 :=
  pocklington_one (n := 247383013534426872950568044322039695488065683903375838530519938543871971906425482770014961) (r := 956836139315018533013064623170886809139516682588396992753) (a := 2) (fuel := 299)
    (by norm_num) prime_R57_421 (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q107_421 : Nat.Prime 12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531 :=
  pocklington_one (n := 12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531) (r := 247383013534426872950568044322039695488065683903375838530519938543871971906425482770014961) (a := 3) (fuel := 355)
    (by norm_num) prime_R90_421 (by decide +kernel) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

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

private theorem prime_n_102877 : Nat.Prime 102877 :=
  pocklington_one (n := 102877) (r := 8573) (a := 2) (fuel := 18)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_15225797 : Nat.Prime 15225797 :=
  pocklington_one (n := 15225797) (r := 102877) (a := 2) (fuel := 25)
    (by norm_num) prime_n_102877 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_40507993 : Nat.Prime 40507993 :=
  pocklington_two (n := 40507993) (r1 := 3) (e1 := 3) (r2 := 367) (e2 := 1)
    (a := 2) (fuel := 27)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_10655475687478776278460871 : Nat.Prime 10655475687478776278460871 :=
  pocklington_two (n := 10655475687478776278460871) (r1 := 15225797) (e1 := 1) (r2 := 40507993) (e2 := 1)
    (a := 2) (fuel := 85)
    (by norm_num) prime_n_15225797 prime_n_40507993 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_1088648640038331614817790268329 : Nat.Prime 1088648640038331614817790268329 :=
  pocklington_one (n := 1088648640038331614817790268329) (r := 10655475687478776278460871) (a := 2) (fuel := 101)
    (by norm_num) prime_n_10655475687478776278460871 (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_194274307520747011226408553600192020267 : Nat.Prime 194274307520747011226408553600192020267 :=
  pocklington_one (n := 194274307520747011226408553600192020267) (r := 1088648640038331614817790268329) (a := 2) (fuel := 129)
    (by norm_num) prime_n_1088648640038331614817790268329 (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_505984444901285035076667190225076795384855437994540558201 : Nat.Prime 505984444901285035076667190225076795384855437994540558201 :=
  pocklington_one (n := 505984444901285035076667190225076795384855437994540558201) (r := 194274307520747011226408553600192020267) (a := 2) (fuel := 190)
    (by norm_num) prime_n_194274307520747011226408553600192020267 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_7676569317010980776487480263193644305174694290016947794855497953 : Nat.Prime 7676569317010980776487480263193644305174694290016947794855497953 :=
  pocklington_one (n := 7676569317010980776487480263193644305174694290016947794855497953) (r := 505984444901285035076667190225076795384855437994540558201) (a := 2) (fuel := 214)
    (by norm_num) prime_n_505984444901285035076667190225076795384855437994540558201 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q115_613 : Nat.Prime 1801922029095939478476833454693778351487548861849843826803395409273797631392047578214271011569276359421699036882003 :=
  morrison_one (n := 1801922029095939478476833454693778351487548861849843826803395409273797631392047578214271011569276359421699036882003) (r := 7676569317010980776487480263193644305174694290016947794855497953) (u := 2) (fuel := 381)
    (by norm_num) (by norm_num) prime_n_7676569317010980776487480263193644305174694290016947794855497953 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_165653 : Nat.Prime 165653 :=
  morrison_one (n := 165653) (r := 9203) (u := 2) (fuel := 19)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_3413445719 : Nat.Prime 3413445719 :=
  pocklington_one (n := 3413445719) (r := 165653) (a := 2) (fuel := 33)
    (by norm_num) prime_n_165653 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_15628625069836013 : Nat.Prime 15628625069836013 :=
  pocklington_one (n := 15628625069836013) (r := 3413445719) (a := 2) (fuel := 55)
    (by norm_num) prime_n_3413445719 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_185453320581850752144685397 : Nat.Prime 185453320581850752144685397 :=
  pocklington_one (n := 185453320581850752144685397) (r := 15628625069836013) (a := 2) (fuel := 89)
    (by norm_num) prime_n_15628625069836013 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_39373 : Nat.Prime 39373 :=
  pocklington_two (n := 39373) (r1 := 2) (e1 := 2) (r2 := 193) (e2 := 1)
    (a := 2) (fuel := 17)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_1174102859 : Nat.Prime 1174102859 :=
  morrison_one (n := 1174102859) (r := 39373) (u := 3) (fuel := 32)
    (by norm_num) (by norm_num) prime_n_39373 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_6397933040291389 : Nat.Prime 6397933040291389 :=
  morrison_one (n := 6397933040291389) (r := 1174102859) (u := 3) (fuel := 54)
    (by norm_num) (by norm_num) prime_n_1174102859 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_813228472885357873013 : Nat.Prime 813228472885357873013 :=
  pocklington_one (n := 813228472885357873013) (r := 6397933040291389) (a := 2) (fuel := 71)
    (by norm_num) prime_n_6397933040291389 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_760019462502976282864376868449 : Nat.Prime 760019462502976282864376868449 :=
  morrison_one (n := 760019462502976282864376868449) (r := 813228472885357873013) (u := 2) (fuel := 101)
    (by norm_num) (by norm_num) prime_n_813228472885357873013 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q110_641 : Nat.Prime 18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841 :=
  pocklington_two (n := 18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841) (r1 := 185453320581850752144685397) (e1 := 1) (r2 := 760019462502976282864376868449) (e2 := 1)
    (a := 3) (fuel := 365)
    (by norm_num) prime_n_185453320581850752144685397 prime_n_760019462502976282864376868449 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_719713 : Nat.Prime 719713 :=
  pocklington_two (n := 719713) (r1 := 2) (e1 := 5) (r2 := 3) (e2 := 3)
    (a := 5) (fuel := 21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_458190104142257 : Nat.Prime 458190104142257 :=
  pocklington_two (n := 458190104142257) (r1 := 47) (e1 := 1) (r2 := 719713) (e2 := 1)
    (a := 2) (fuel := 50)
    (by norm_num) (by norm_num) prime_n_719713 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_155863850574968654674745327 : Nat.Prime 155863850574968654674745327 :=
  pocklington_one (n := 155863850574968654674745327) (r := 458190104142257) (a := 2) (fuel := 89)
    (by norm_num) prime_n_458190104142257 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_913469430998186044617897818214128205342802873 : Nat.Prime 913469430998186044617897818214128205342802873 :=
  morrison_one (n := 913469430998186044617897818214128205342802873) (r := 155863850574968654674745327) (u := 4) (fuel := 151)
    (by norm_num) (by norm_num) prime_n_155863850574968654674745327 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q96_661 : Nat.Prime 135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627 :=
  pocklington_two (n := 135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627) (r1 := 661) (e1 := 1) (r2 := 913469430998186044617897818214128205342802873) (e2 := 1)
    (a := 3) (fuel := 318)
    (by norm_num) (by norm_num) prime_n_913469430998186044617897818214128205342802873 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_2119016467 : Nat.Prime 2119016467 :=
  pocklington_two (n := 2119016467) (r1 := 7) (e1 := 2) (r2 := 953) (e2 := 1)
    (a := 3) (fuel := 32)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_584493508844878263613 : Nat.Prime 584493508844878263613 :=
  pocklington_two (n := 584493508844878263613) (r1 := 3061) (e1 := 1) (r2 := 2119016467) (e2 := 1)
    (a := 2) (fuel := 70)
    (by norm_num) (by norm_num) prime_n_2119016467 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_18735627072969433797732859382272876966891 : Nat.Prime 18735627072969433797732859382272876966891 :=
  pocklington_one (n := 18735627072969433797732859382272876966891) (r := 584493508844878263613) (a := 2) (fuel := 135)
    (by norm_num) prime_n_584493508844878263613 (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_243268600297282180831840035300457948561070746393142585015673177141149 : Nat.Prime 243268600297282180831840035300457948561070746393142585015673177141149 :=
  pocklington_one (n := 243268600297282180831840035300457948561070746393142585015673177141149) (r := 18735627072969433797732859382272876966891) (a := 2) (fuel := 229)
    (by norm_num) prime_n_18735627072969433797732859382272876966891 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q109_693 : Nat.Prime 2091671735412778357621761066865852219937389830607486842752574128957931215851033988599835291357560503915249721 :=
  pocklington_one (n := 2091671735412778357621761066865852219937389830607486842752574128957931215851033988599835291357560503915249721) (r := 243268600297282180831840035300457948561070746393142585015673177141149) (a := 3) (fuel := 361)
    (by norm_num) prime_n_243268600297282180831840035300457948561070746393142585015673177141149 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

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



/-- If `p ≥ 3` is prime and `x : ZMod (p ^ 11)` projects to `1` in `ZMod p`, then `x ^ (p ^ 10) = 1`. -/
private theorem pow_p_tenth_eq_one_mod_eleventh {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {x : ZMod (p ^ 11)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 11 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 10) = 1 := by
  have : NeZero (p ^ 11) := ⟨pow_ne_zero 11 hp.ne_zero⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 11 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 11)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 11 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff v p).1 hvp
  have hx_eq : x = 1 + (p : ZMod (p ^ 11)) * (c : ZMod (p ^ 11)) := by
    have ha : x - 1 = (p : ZMod (p ^ 11)) * (c : ZMod (p ^ 11)) := by
      rw [← hv_cast, hc]
      push_cast
      rfl
    linear_combination ha
  obtain ⟨d, hd⟩ := one_add_prime_mul_pow_prime_pow hp hp3 (c : ZMod (p ^ 11)) 10
  have hp11_zero : ((p : ZMod (p ^ 11)) ^ 11) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 11) (p ^ 11)).2 dvd_rfl
  rw [hx_eq, hd, hp11_zero, zero_mul, add_zero]

/-- Undecic super-Wieferich lifting when `n = p ^ 11 * u` divides `2 ^ n + 2`. -/
private theorem undecic_wieferich_of_dvd {u p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp8 : p % 8 = 3)
    (hu4 : u % 4 = 2) (hdvd : p ^ 11 * u ∣ 2 ^ (p ^ 11 * u) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 11 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 11 ∣ 2 ^ (u - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 11) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₁₁ : (ZMod (p ^ 11))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₁₁def
  have hu₁₁ : ((u₁₁ : ZMod (p ^ 11))) = 2 := by
    rw [hu₁₁def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 11 * u := by
    have : 1 ≤ p ^ 11 := Nat.one_le_pow 11 p hp.pos
    have : 2 ≤ u := by omega
    nlinarith
  have hM : p ^ 11 ∣ 2 ^ ((p ^ 11 * u - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 11) u).trans hdvd
  have h2nu : (2 : ZMod (p ^ 11)) ^ (p ^ 11 * u - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₁₁ ▸ u₁₁.isUnit)
  have hu₁₁_nu : u₁₁ ^ (p ^ 11 * u - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₁₁, h2nu, Units.val_neg, Units.val_one]
  set d₁₁ := orderOf u₁₁ with hd₁₁def
  have hd₁₁_2nu : d₁₁ ∣ 2 * (p ^ 11 * u - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₁₁_nu, neg_one_sq]
  have hd₁₁_phi : d₁₁ ∣ p ^ 10 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₁₁)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 11)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 11 * u - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hnu
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 11 * u - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 11 ≠ 0)).trans (dvd_mul_right (p ^ 11) u)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hnu).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₁₁_p : Nat.Coprime d₁₁ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₁₁_2nu)
  have hd₁₁_pm1 : d₁₁ ∣ p - 1 := (hcop_d₁₁_p.pow_right 10).dvd_of_dvd_mul_left hd₁₁_phi
  have hu₁₁_pm1 : u₁₁ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₁₁_pm1
  have hexp :
      p ^ 11 * u - 1 =
        (p - 1) * ((p ^ 10 + p ^ 9 + p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * u) + (u - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ u by omega]
    ring
  have hu₁₁_u : u₁₁ ^ (u - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₁₁_pm1, one_pow, one_mul] at hu₁₁_nu
    exact hu₁₁_nu
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₁₁ : d ∣ d₁₁ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₁₁ ^ d₁₁ : (ZMod (p ^ 11))ˣ) : ZMod (p ^ 11)) = 1 := by
      rw [hd₁₁def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₁₁] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 11 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₁₁_dvd_dp10 : d₁₁ ∣ d * p ^ 10 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₁₁, Units.val_one, pow_mul]
    apply pow_p_tenth_eq_one_mod_eleventh hp hp3
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₁₁_dvd_d : d₁₁ ∣ d := (hcop_d₁₁_p.pow_right 10).dvd_of_dvd_mul_right hd₁₁_dvd_dp10
  have hd₁₁_eq_d : d₁₁ = d := Nat.dvd_antisymm hd₁₁_dvd_d hd_dvd_d₁₁
  have hd₁₁_2u : d₁₁ ∣ 2 * (u - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₁₁_u, neg_one_sq]
  have hk_u : k ∣ u - 1 := by
    rw [hd₁₁_eq_d, hd2k] at hd₁₁_2u
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₁₁_2u
  obtain ⟨q, hq⟩ := hk_u
  have hqodd : Odd q := by
    have hkq : (k * q) % 2 = 1 := by rw [← hq]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkq
    exact Nat.odd_iff.2 hkq
  have hu₁₁_k : u₁₁ ^ k = -1 := by
    have hx2 : (u₁₁ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₁₁_eq_d, hd₁₁def, pow_orderOf_eq_one]
    obtain ⟨m, hm⟩ := hqodd
    have hcalc : u₁₁ ^ (u - 1) = u₁₁ ^ k := by
      rw [hq, pow_mul, hm, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₁₁_u]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₁₁_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₁₁_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨r, hr⟩ := hk_pm1
  have hrodd : Odd r := by
    have hkr : (k * r) % 2 = 1 := by rw [← hr]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkr
    exact Nat.odd_iff.2 hkr
  have hu₁₁_half : u₁₁ ^ ((p - 1) / 2) = -1 := by
    rw [hr, pow_mul, hu₁₁_k, hrodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₁₁ ^ e = -1 → p ^ 11 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 11)) ^ e = -1 := by
      have := congrArg (fun z : (ZMod (p ^ 11))ˣ => (z : ZMod (p ^ 11))) he
      simpa [Units.val_pow_eq_pow_val, hu₁₁] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₁₁_half, to_dvd _ hu₁₁_k, to_dvd _ hu₁₁_u⟩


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


private theorem undecic_cofactor_ge_500 {u p : ℕ} (hp : p.Prime) (hp96 : 9600000 ≤ p)
    (hu16 : u % 16 = 2 ∨ u % 16 = 6) (hulo : 258 ≤ u)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 257 ≤ orderOf (2 : ZMod p) / 2)
    (hk_u : orderOf (2 : ZMod p) / 2 ∣ u - 1)
    (hpk : p ^ 11 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 11 * u ∣ 2 ^ (p ^ 11 * u) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 11 * u →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 11 * u) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 11 = (u : ZMod (orderOf (2 : ZMod q) / 2))) :
    500 ≤ u := by
  have hpos : 0 < p ^ 11 * u := by
    have : 1 ≤ p ^ 11 := Nat.one_le_pow 11 p hp.pos
    nlinarith
  have hlo : 9600000 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp96 11
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 9600000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ u := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ u := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ u := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ u := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 11 * u := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot73 : ¬ 73 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot233 : ¬ 233 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 233) (a := 29) (by norm_num) (by decide +kernel)
      (hfac 233 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot193 : ¬ 193 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 193) (b := 24) (by decide +kernel) (by decide +kernel)
      (hfac 193 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot241 : ¬ 241 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 241) (b := 6) (by decide +kernel) (by decide +kernel)
      (hfac 241 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne402 : u ≠ 402 := by
    intro h402; subst h402
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 3) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 11 * 402 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 67) / 2) (p ^ 11 * 402) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne278 : u ≠ 278 := by
    intro h278; subst h278
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h23 : 23 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 23) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h23 (by decide +kernel) hinfo.2.2.2
  have hne358 : u ≠ 358 := by
    intro h358; subst h358
    have hinfo := hfac 179 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h89 : 89 ∣ orderOf (2 : ZMod 179) / 2 :=
      prime_dvd_half_order (q := 179) (ℓ := 89) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h89 (by decide +kernel) hinfo.2.2.2
  have hne258 : u ≠ 258 := by
    intro h258; subst h258
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk257 : k = 257 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk257] at hpk
    have hfac257 : 2 ^ 257 + 1 = 3 * (19295501618796842483821947328899707 * 4000659204579114753312310878847043394855313) := by decide +kernel
    rw [hfac257] at hpk
    have hcop_pre : Nat.Coprime (p ^ 11) 3 := ((hcop_lt 3 (by norm_num) (by norm_num))).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  have hne262 : u ≠ 262 := by
    intro h262; subst h262
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk261 : k = 261 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk261] at hpk hord_eq
    have hfac261 : 2 ^ 261 + 1 = ((2 ^ 87 + 1) * 3) * 7981747608676504470616390714827025361123421473909419 := by decide +kernel
    rw [hfac261] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 87 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3) := (hcop_lt 3 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 11) ((2 ^ 87 + 1) * 3) := (hcop_sub.mul_right hcop_sm).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    have hle := Nat.le_of_dvd (by norm_num) hdvd0; norm_num at hlo; omega
  have hne326 : u ≠ 326 := by
    intro h326; subst h326
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk325 : k = 325 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk325] at hpk hord_eq
    have hfac325 : 2 ^ 325 + 1 = ((2 ^ 65 + 1) * (251 * 4051)) * 1822060981251060066548832019496354822175621944443673292174495408159981601 := by decide +kernel
    rw [hfac325] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 65 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (251 * 4051) := ((hcop_lt 251 (by norm_num) (by norm_num)).mul_right (hcop_lt 4051 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 11) ((2 ^ 65 + 1) * (251 * 4051)) := (hcop_sub.mul_right hcop_sm).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    have hle := Nat.le_of_dvd (by norm_num) hdvd0; norm_num at hlo; omega
  have hne354 : u ≠ 354 := by
    intro h354; subst h354
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk353 : k = 353 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk353] at hpk
    have hfac353 : 2 ^ 353 + 1 = 3 * (3803909572078746837295094051706948091 * 1607818533384485707707842837146335251451162017762519557029955613946641) := by decide +kernel
    rw [hfac353] at hpk
    have hcop_pre : Nat.Coprime (p ^ 11) 3 := ((hcop_lt 3 (by norm_num) (by norm_num))).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  have hne418 : u ≠ 418 := by
    intro h418; subst h418
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk417 : k = 417 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk417] at hpk hord_eq
    have hfac417 : 2 ^ 417 + 1 = ((2 ^ 139 + 1) * (3 * 441187 * 1694689)) * 216523392139426814898614153791726605205193546268128734540855428414059833 := by decide +kernel
    rw [hfac417] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 139 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 441187 * 1694689) := (((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 441187 (by norm_num) (by norm_num))).mul_right (hcop_lt 1694689 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 11) ((2 ^ 139 + 1) * (3 * 441187 * 1694689)) := (hcop_sub.mul_right hcop_sm).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    have hle := Nat.le_of_dvd (by norm_num) hdvd0; norm_num at hlo; omega
  have hne422 : u ≠ 422 := by
    intro h422; subst h422
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk421 : k = 421 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk421] at hpk
    have hfac421 : 2 ^ 421 + 1 = (3 * 4211) * (32983076027612611 * 12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531) := by decide +kernel
    rw [hfac421] at hpk
    have hcop_pre : Nat.Coprime (p ^ 11) (3 * 4211) := (((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 4211 (by norm_num) (by norm_num)))).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q107_421 hdvd0R
  have hne454 : u ≠ 454 := by
    intro h454; subst h454
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk453 : k = 453 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk453] at hpk hord_eq
    have hfac453 : 2 ^ 453 + 1 = ((2 ^ 151 + 1) * (3 * 907)) * (517254509127776984416317604049096270061751315459 * 5789297444343221862596731102919959957963) := by decide +kernel
    rw [hfac453] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 151 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 907) := ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 907 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 11) ((2 ^ 151 + 1) * (3 * 907)) := (hcop_sub.mul_right hcop_sm).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  have hne498 : u ≠ 498 := by
    intro h498; subst h498
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk497 : k = 497 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk497] at hpk hord_eq
    have hfac497 : 2 ^ 497 + 1 = ((2 ^ 71 + 1) * 43) * ((760732523919354406497458507771 * 8705752060803157813200086999866476019) * 608515182984165249341377295189029256213261956947549818345411) := by decide +kernel
    rw [hfac497] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 71 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (43) := (hcop_lt 43 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 11) ((2 ^ 71 + 1) * 43) := (hcop_sub.mul_right hcop_sm).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0L with hdvd0LL | hdvd0LR
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0LL; norm_num at hlo; omega
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0LR; norm_num at hlo; omega
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  by_contra hlt
  if hlt_0 : u < 375 then
    have hcases : u = 258 ∨ u = 262 ∨ u = 274 ∨ u = 278 ∨ u = 290 ∨ u = 294 ∨ u = 306 ∨ u = 310 ∨ u = 322 ∨ u = 326 ∨ u = 338 ∨ u = 342 ∨ u = 354 ∨ u = 358 ∨ u = 370 ∨ u = 374 := by
      clear hp hp96 hord_p hklo hk_u hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot73 hnot233 hnot17 hnot137 hnot193 hnot241 hne402 hne278 hne358 hne258 hne262 hne326 hne354 hne418 hne422 hne454 hne498
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne258 rfl
    · exact hne262 rfl
    · exact hnot137 (by decide)
    · exact hne278 rfl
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
  else
    have hcases : u = 386 ∨ u = 390 ∨ u = 402 ∨ u = 406 ∨ u = 418 ∨ u = 422 ∨ u = 434 ∨ u = 438 ∨ u = 450 ∨ u = 454 ∨ u = 466 ∨ u = 470 ∨ u = 482 ∨ u = 486 ∨ u = 498 := by
      clear hp hp96 hord_p hklo hk_u hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot73 hnot233 hnot17 hnot137 hnot193 hnot241 hne402 hne278 hne358 hne258 hne262 hne326 hne354 hne418 hne422 hne454 hne498
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot193 (by decide)
    · exact hnot5 (by decide)
    · exact hne402 rfl
    · exact hnot7 (by decide)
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

private theorem undecic_cofactor_ge_758 {u p : ℕ} (hp : p.Prime) (hp96 : 9600000 ≤ p)
    (hu16 : u % 16 = 2 ∨ u % 16 = 6) (hulo : 500 ≤ u)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 257 ≤ orderOf (2 : ZMod p) / 2)
    (hk_u : orderOf (2 : ZMod p) / 2 ∣ u - 1)
    (hpk : p ^ 11 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 11 * u ∣ 2 ^ (p ^ 11 * u) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 11 * u →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 11 * u) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 11 = (u : ZMod (orderOf (2 : ZMod q) / 2))) :
    758 ≤ u := by
  have hpos : 0 < p ^ 11 * u := by
    have : 1 ≤ p ^ 11 := Nat.one_le_pow 11 p hp.pos
    nlinarith
  have hlo : 9600000 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp96 11
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 9600000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ u := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ u := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ u := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ u := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 11 * u := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot121 : ¬ 121 ∣ u := fun h => by
    have hsq : 11 ^ 2 ∣ p ^ 11 * u := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot289 : ¬ 289 ∣ u := fun h => by
    have hsq : 17 ^ 2 ∣ p ^ 11 * u := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot361 : ¬ 361 ∣ u := fun h => by
    have hsq : 19 ^ 2 ∣ p ^ 11 * u := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot89 : ¬ 89 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot337 : ¬ 337 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 337) (a := 21) (by norm_num) (by decide +kernel)
      (hfac 337 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot257 : ¬ 257 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 257) (b := 4) (by decide +kernel) (by decide +kernel)
      (hfac 257 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot313 : ¬ 313 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 313) (b := 39) (by decide +kernel) (by decide +kernel)
      (hfac 313 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot353 : ¬ 353 ∣ u := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 353) (b := 22) (by decide +kernel) (by decide +kernel)
      (hfac 353 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne502 : u ≠ 502 := by
    intro h502; subst h502
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk501 : k = 501 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk501] at hpk hord_eq
    have hfac501 : 2 ^ 501 + 1 = ((2 ^ 167 + 1) * (3 * 304609)) * (253461055059360647011 * 151092646351275754169926860141067686815825706612457363611594727781012756281) := by decide +kernel
    rw [hfac501] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 167 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 304609) := ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 304609 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 11) ((2 ^ 167 + 1) * (3 * 304609)) := (hcop_sub.mul_right hcop_sm).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  have hne562 : u ≠ 562 := by
    intro h562; subst h562
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk561 : k = 561 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk561] at hpk hord_eq
    have hfac561 : 2 ^ 561 + 1 = ((2 ^ 187 + 1) * (3 * 67 * 307 * 1123 * 2857 * 6529 * 20857 * 314161)) * (315329403051396015143277251966536355249059 * 14407170630221060156595686931380920555127810203) := by decide +kernel
    rw [hfac561] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 187 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 67 * 307 * 1123 * 2857 * 6529 * 20857 * 314161) := ((((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 67 (by norm_num) (by norm_num))).mul_right (hcop_lt 307 (by norm_num) (by norm_num))).mul_right (hcop_lt 1123 (by norm_num) (by norm_num))).mul_right (hcop_lt 2857 (by norm_num) (by norm_num))).mul_right (hcop_lt 6529 (by norm_num) (by norm_num))).mul_right (hcop_lt 20857 (by norm_num) (by norm_num))).mul_right (hcop_lt 314161 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 11) ((2 ^ 187 + 1) * (3 * 67 * 307 * 1123 * 2857 * 6529 * 20857 * 314161)) := (hcop_sub.mul_right hcop_sm).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  have hne566 : u ≠ 566 := by
    intro h566; subst h566
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk565 : k = 565 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk565] at hpk hord_eq
    have hfac565 : 2 ^ 565 + 1 = ((2 ^ 113 + 1) * (11 * 19211)) * 55032010963083225277133748781276216891770769029556852777446173842960223493066409672741791064238834027799294487913679490115371458761 := by decide +kernel
    rw [hfac565] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 113 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (11 * 19211) := ((hcop_lt 11 (by norm_num) (by norm_num)).mul_right (hcop_lt 19211 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 11) ((2 ^ 113 + 1) * (11 * 19211)) := (hcop_sub.mul_right hcop_sm).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    exact not_pow_dvd_prime (by norm_num) hp prime_Q131_565 hdvd0
  have hne614 : u ≠ 614 := by
    intro h614; subst h614
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk613 : k = 613 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk613] at hpk
    have hfac613 : 2 ^ 613 + 1 = 3 * (6288254243965628477636023561015424303471232712386461634292714267317577 * 1801922029095939478476833454693778351487548861849843826803395409273797631392047578214271011569276359421699036882003) := by decide +kernel
    rw [hfac613] at hpk
    have hcop_pre : Nat.Coprime (p ^ 11) 3 := ((hcop_lt 3 (by norm_num) (by norm_num))).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q115_613 hdvd0R
  have hne642 : u ≠ 642 := by
    intro h642; subst h642
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk641 : k = 641 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk641] at hpk
    have hfac641 : 2 ^ 641 + 1 = (3 * 1283 * 32051 * 139739 * 353833 * 1078163) * (73819843823154749726309925820314356063695778208135055585507 * 18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841) := by decide +kernel
    rw [hfac641] at hpk
    have hcop_pre : Nat.Coprime (p ^ 11) (3 * 1283 * 32051 * 139739 * 353833 * 1078163) := (((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 1283 (by norm_num) (by norm_num))).mul_right (hcop_lt 32051 (by norm_num) (by norm_num))).mul_right (hcop_lt 139739 (by norm_num) (by norm_num))).mul_right (hcop_lt 353833 (by norm_num) (by norm_num))).mul_right (hcop_lt 1078163 (by norm_num) (by norm_num)))).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q110_641 hdvd0R
  have hne662 : u ≠ 662 := by
    intro h662; subst h662
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk661 : k = 661 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk661] at hpk
    have hfac661 : 2 ^ 661 + 1 = (3 * 206233 * 4611137) * ((525080618195909556719651471565666468209 * 47125791175530065246394954316793530931317846974648817) * 135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627) := by decide +kernel
    rw [hfac661] at hpk
    have hcop_pre : Nat.Coprime (p ^ 11) (3 * 206233 * 4611137) := ((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 206233 (by norm_num) (by norm_num))).mul_right (hcop_lt 4611137 (by norm_num) (by norm_num)))).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0L with hdvd0LL | hdvd0LR
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0LL; norm_num at hlo; omega
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0LR; norm_num at hlo; omega
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q96_661 hdvd0R
  have hne694 : u ≠ 694 := by
    intro h694; subst h694
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk693 : k = 693 := by
      obtain ⟨c, hc⟩ := hk_u
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk693] at hpk hord_eq
    have hfac693 : 2 ^ 693 + 1 = (2 ^ 231 + 1) * (5693305243477485776188549099017 * 2091671735412778357621761066865852219937389830607486842752574128957931215851033988599835291357560503915249721) := by decide +kernel
    rw [hfac693] at hpk
    have hcop_pre : Nat.Coprime (p ^ 11) (2 ^ 231 + 1) := (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 11
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q109_693 hdvd0R
  by_contra hlt
  if hlt_0 : u < 627 then
    have hcases : u = 502 ∨ u = 514 ∨ u = 518 ∨ u = 530 ∨ u = 534 ∨ u = 546 ∨ u = 550 ∨ u = 562 ∨ u = 566 ∨ u = 578 ∨ u = 582 ∨ u = 594 ∨ u = 598 ∨ u = 610 ∨ u = 614 ∨ u = 626 := by
      clear hp hp96 hord_p hklo hk_u hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot361 hnot89 hnot337 hnot17 hnot97 hnot113 hnot257 hnot313 hnot353 hne502 hne562 hne566 hne614 hne642 hne662 hne694
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne502 rfl
    · exact hnot257 (by decide)
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hnot89 (by decide)
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hne562 rfl
    · exact hne566 rfl
    · exact hnot289 (by decide)
    · exact hnot97 (by decide)
    · exact hnot9 (by decide)
    · exact hnot13 (by decide)
    · exact hnot5 (by decide)
    · exact hne614 rfl
    · exact hnot313 (by decide)
  else
    have hcases : u = 630 ∨ u = 642 ∨ u = 646 ∨ u = 658 ∨ u = 662 ∨ u = 674 ∨ u = 678 ∨ u = 690 ∨ u = 694 ∨ u = 706 ∨ u = 710 ∨ u = 722 ∨ u = 726 ∨ u = 738 ∨ u = 742 ∨ u = 754 := by
      clear hp hp96 hord_p hklo hk_u hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot361 hnot89 hnot337 hnot17 hnot97 hnot113 hnot257 hnot313 hnot353 hne502 hne562 hne566 hne614 hne642 hne662 hne694
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot5 (by decide)
    · exact hne642 rfl
    · exact hnot17 (by decide)
    · exact hnot7 (by decide)
    · exact hne662 rfl
    · exact hnot337 (by decide)
    · exact hnot113 (by decide)
    · exact hnot5 (by decide)
    · exact hne694 rfl
    · exact hnot353 (by decide)
    · exact hnot5 (by decide)
    · exact hnot361 (by decide)
    · exact hnot121 (by decide)
    · exact hnot9 (by decide)
    · exact hnot7 (by decide)
    · exact hnot13 (by decide)

/-- No prime `p` with `8400000 ≤ p < 9600000` and `p % 8 = 3` satisfies
`p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 8400000 ≤ p → p < 9600000 → p % 8 = 3 →
    ¬ p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Undecic super-Wieferich branch (`p ^ 11 ∣ n`, writing `n = p ^ 11 * u`) with `9600000 ≤ p`,
`p % 8 = 3`, `p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 11 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 11 ∣ 2 ^ (u - 1) + 1`, `u % 16 ∈ {2, 6}`, `758 ≤ u`, `257 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ u - 1`, and coprimality + undecic-residue constraints at every odd
prime divisor `q ∣ p ^ 11 * u`. -/
def H2 : Prop :=
  ∀ u p : ℕ, p.Prime → 9600000 ≤ p → p % 8 = 3 →
    p ^ 11 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 11 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 11 ∣ 2 ^ (u - 1) + 1 →
    (u % 16 = 2 ∨ u % 16 = 6) → 758 ≤ u →
    257 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ u - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 11 * u →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 11 * u) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 11 = (u : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 11 * u ∣ 2 ^ (p ^ 11 * u) + 2)

/-- Exact-decic super-Wieferich branch (`p ^ 10 ∥ n`, writing `n = p ^ 10 * y` with
`Nat.Coprime p y`) with `9600000 ≤ p`, `p % 8 = 3`, `p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1`,
`p ^ 10 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, `p ^ 10 ∣ 2 ^ (y - 1) + 1`, `y % 16 ∈ {2, 6}`,
`1318 ≤ y`, `233 ≤ orderOf (2 : ZMod p) / 2`, `orderOf (2 : ZMod p) / 2 ∣ y - 1`, and coprimality +
decic-residue constraints at every odd prime divisor `q ∣ p ^ 10 * y`. -/
def H3 : Prop :=
  ∀ y p : ℕ, p.Prime → 9600000 ≤ p → p % 8 = 3 → Nat.Coprime p y →
    p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 10 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 10 ∣ 2 ^ (y - 1) + 1 →
    (y % 16 = 2 ∨ y % 16 = 6) → 1318 ≤ y →
    233 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ y - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 10 * y →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 10 * y) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 10 = (y : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 10 * y ∣ 2 ^ (p ^ 10 * y) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 y p hp hp84 hp8 hw10 hpk10 hpy10 hy16 hy1318 hk231 hk_y hfac hdvd
  have hp96 : 9600000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp84 (by omega) hp8 hw10
  have hp_dvd_n : p ∣ p ^ 10 * y :=
    (dvd_pow_self p (by norm_num : 10 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2.1
  set k := orderOf (2 : ZMod p) / 2 with hkdef
  have hkodd : k % 2 = 1 := by omega
  have hk_pm1 : k ∣ p - 1 := by
    have h2p : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one hp (by omega)
    have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h2p
    have h2k : 2 * k = orderOf (2 : ZMod p) := by omega
    exact (dvd_mul_left k 2).trans (h2k ▸ hd)
  have hk233 : 233 ≤ k := by
    by_contra hlt
    have hk231' : k ≤ 231 := by omega
    have hle : p ^ 10 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk10
    have hpow : 2 ^ k ≤ 2 ^ 231 := Nat.pow_le_pow_right (by norm_num) hk231'
    have hlo : 9600000 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp96 10
    norm_num at hpow hlo
    omega
  by_cases hpy_dvd : p ∣ y
  · obtain ⟨u, rfl⟩ := hpy_dvd
    have hneq11 : p ^ 10 * (p * u) = p ^ 11 * u := by ring
    rw [hneq11] at hfac hdvd
    have hu16 : u % 16 = 2 ∨ u % 16 = 6 := cofactor_mod_sixteen_div hp8 hy16
    have hupos : 0 < u := by omega
    have hu4 : u % 4 = 2 := by omega
    obtain ⟨hw11, hpk11, hpu11⟩ := undecic_wieferich_of_dvd hp (by omega) hp8 hu4 hdvd hp_ord4
    have hk_u : k ∣ u - 1 := by
      have hpu : p * u - 1 = (p - 1) * u + (u - 1) := by
        have : 1 ≤ p * u := by nlinarith
        zify [this, show 1 ≤ p by omega, show 1 ≤ u by omega]
        ring
      rw [hpu] at hk_y
      exact (Nat.dvd_add_right (hk_pm1.mul_right u)).1 hk_y
    have hk257 : 257 ≤ k := by
      by_contra hlt
      have hk255 : k ≤ 255 := by omega
      have hle : p ^ 11 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk11
      have hpow : 2 ^ k ≤ 2 ^ 255 := Nat.pow_le_pow_right (by norm_num) hk255
      have hlo : 9600000 ^ 11 ≤ p ^ 11 := Nat.pow_le_pow_left hp96 11
      norm_num at hpow hlo
      omega
    have hu258 : 258 ≤ u := by
      have hu1pos : 0 < u - 1 := by omega
      have hle : k ≤ u - 1 := Nat.le_of_dvd hu1pos hk_u
      omega
    have hfac_undec : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 11 * u →
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
        Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 11 * u) ∧
        ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
          x ^ 11 = (u : ZMod (orderOf (2 : ZMod q) / 2)) := by
      intro q hq hq2 hqn
      obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
      exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp hupos hdvd hq hq2 hqn hqord⟩
    have hu500 : 500 ≤ u :=
      undecic_cofactor_ge_500 hp hp96 hu16 hu258 hp_ord4 hk257 hk_u hpk11 hdvd hfac_undec
    have hu758 : 758 ≤ u :=
      undecic_cofactor_ge_758 hp hp96 hu16 hu500 hp_ord4 hk257 hk_u hpk11 hdvd hfac_undec
    exact h2 u p hp hp96 hp8 hw11 hpk11 hpu11 hu16 hu758 hk257 hk_u hfac_undec hdvd
  · have hcop_py : Nat.Coprime p y := (Nat.Prime.coprime_iff_not_dvd hp).2 hpy_dvd
    exact h3 y p hp hp96 hp8 hcop_py hw10 hpk10 hpy10 hy16 hy1318 hk233 hk_y hfac hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
