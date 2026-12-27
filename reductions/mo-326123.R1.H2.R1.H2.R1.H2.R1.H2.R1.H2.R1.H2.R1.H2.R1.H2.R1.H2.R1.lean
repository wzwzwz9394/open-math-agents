import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step
-- mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Structural reduction of the nonic super-Wieferich branch
`mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`.

Suppose `n = p ^ 9 * z` divides `2 ^ n + 2`, where `p ≥ 6000000` is a prime with `p % 8 = 3`,
`p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 9 ∣ 2 ^ k + 1` (for `k := orderOf (2 : ZMod p) / 2`),
`p ^ 9 ∣ 2 ^ (z - 1) + 1`, `z % 16 ∈ {2, 6}`, `614 ≤ z`, `203 ≤ k`, `k ∣ z - 1`, and every odd
prime divisor `q ∣ n` satisfies `q % 8 ∈ {1, 3}`, `orderOf (2 : ZMod q) % 4 = 2`,
`Nat.Coprime k_q n`, and `∃ x : ZMod k_q, x ^ 9 = z`.

We prove unconditionally (once `8400000 ≤ p` is separated as the finite check `H1`):
* The nonic half-order bound rises from `203 ≤ k` to `209 ≤ k` (since `2 ^ 207 + 1 < 8400000 ^ 9`).
* Combining `z % 16 ∈ {2, 6}`, small prime and order exclusions, non-Wieferich square exclusions,
  coprimality and nonic-residue obstructions, and primitive-part exclusions of `z = 614, 642, 662,
  694, 934, 946` (using Pocklington/Morrison primality certificates for `Q70_613`, `Q115_613`,
  `Q110_641`, `Q96_661`, `Q109_693`, `Q89_311`, `Q80_933`, and `Q93_945`) raises the exact-nonic
  cofactor bound unconditionally from `614 ≤ z` to `998 ≤ z`.
* When `p ∣ z`, writing `z = p * y` (so `n = p ^ 10 * y`), `p` lifts to a decic super-Wieferich
  prime with `p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 10 ∣ 2 ^ k + 1`, `p ^ 10 ∣ 2 ^ (y - 1) + 1`,
  `231 ≤ k`, `k ∣ y - 1`, `y % 16 ∈ {2, 6}`, and the decic-residue obstruction
  `∃ x : ZMod k_q, x ^ 10 = (y : ZMod k_q)` at every odd prime `q ∣ n`. Combining these with small
  prime, order, square, coprimality, decic-residue, coprime size splits (`y = 354, 358, 454`), and
  primality certificates (`Q131_565`, `Q110_641`, `Q89_311`, `Q80_933`, `Q93_945`) raises the decic
  cofactor bound unconditionally from `232 ≤ y` to `1318 ≤ y`.

This splits `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `6000000 ≤ p < 8400000` and `p % 8 = 3` satisfies
  `p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: decic super-Wieferich branch (`p ^ 10 ∣ n`, `8400000 ≤ p`, `231 ≤ k`, `1318 ≤ y`).
* `H3`: exact-nonic super-Wieferich branch (`Nat.Coprime p z`, `8400000 ≤ p`, `209 ≤ k`, `998 ≤ z`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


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


private theorem prime_c_3981863 : Nat.Prime 3981863 :=
  pocklington_one (n := 3981863) (r := 3499) (a := 2) (fuel := 25)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_c_50354639497 : Nat.Prime 50354639497 :=
  morrison_one (n := 50354639497) (r := 3981863) (u := 4) (fuel := 39)
    (by norm_num) (by norm_num) prime_c_3981863 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_661861381548569 : Nat.Prime 661861381548569 :=
  pocklington_one (n := 661861381548569) (r := 50354639497) (a := 2) (fuel := 53)
    (by norm_num) prime_c_50354639497 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R27_33 : Nat.Prime 267532264852983376142575781 :=
  pocklington_one (n := 267532264852983376142575781) (r := 661861381548569) (a := 2) (fuel := 91)
    (by norm_num) prime_c_661861381548569 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R52_34 : Nat.Prime 3523422600408841914429613522124009684707060385688629 :=
  pocklington_one (n := 3523422600408841914429613522124009684707060385688629) (r := 267532264852983376142575781) (a := 2) (fuel := 175)
    (by norm_num) prime_R27_33 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R61_35 : Nat.Prime 3996696503812859263098746271002363515370296569883657247772833 :=
  pocklington_one (n := 3996696503812859263098746271002363515370296569883657247772833) (r := 3523422600408841914429613522124009684707060385688629) (a := 2) (fuel := 205)
    (by norm_num) prime_R52_34 (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q80_933 : Nat.Prime 10649176061980030962382889425527125072899339389979575093392630867560594428623617 :=
  morrison_one (n := 10649176061980030962382889425527125072899339389979575093392630867560594428623617) (r := 3996696503812859263098746271002363515370296569883657247772833) (u := 4) (fuel := 266)
    (by norm_num) (by norm_num) prime_R61_35 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


private theorem prime_n_5649121 : Nat.Prime 5649121 :=
  pocklington_one (n := 5649121) (r := 3923) (a := 2) (fuel := 24)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_118526862787871 : Nat.Prime 118526862787871 :=
  pocklington_two (n := 118526862787871) (r1 := 2) (e1 := 1) (r2 := 5649121) (e2 := 1)
    (a := 13) (fuel := 48)
    (by norm_num) (by norm_num) prime_n_5649121 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_n_24820602238960988669345033 : Nat.Prime 24820602238960988669345033 :=
  pocklington_one (n := 24820602238960988669345033) (r := 118526862787871) (a := 2) (fuel := 86)
    (by norm_num) prime_n_118526862787871 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_1011935953282439508049196995411 : Nat.Prime 1011935953282439508049196995411 :=
  pocklington_one (n := 1011935953282439508049196995411) (r := 24820602238960988669345033) (a := 2) (fuel := 101)
    (by norm_num) prime_n_24820602238960988669345033 (by decide +kernel) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_n_10027185908929463015674170150907686075601341000523807 : Nat.Prime 10027185908929463015674170150907686075601341000523807 :=
  morrison_one (n := 10027185908929463015674170150907686075601341000523807) (r := 1011935953282439508049196995411) (u := 2) (fuel := 174)
    (by norm_num) (by norm_num) prime_n_1011935953282439508049196995411 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q70_613 : Nat.Prime 6288254243965628477636023561015424303471232712386461634292714267317577 :=
  morrison_one (n := 6288254243965628477636023561015424303471232712386461634292714267317577) (r := 10027185908929463015674170150907686075601341000523807) (u := 4) (fuel := 233)
    (by norm_num) (by norm_num) prime_n_10027185908929463015674170150907686075601341000523807 (by norm_num)
    (by decide +kernel) (by decide +kernel) (by norm_num) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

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


/-- If `p ≥ 3` is prime and `x : ZMod (p ^ 10)` projects to `1` in `ZMod p`, then `x ^ (p ^ 9) = 1`. -/
private theorem pow_p_ninth_eq_one_mod_tenth {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {x : ZMod (p ^ 10)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 10 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 9) = 1 := by
  have : NeZero (p ^ 10) := ⟨pow_ne_zero 10 hp.ne_zero⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 10 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 10)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 10 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff v p).1 hvp
  have hx_eq : x = 1 + (p : ZMod (p ^ 10)) * (c : ZMod (p ^ 10)) := by
    have ha : x - 1 = (p : ZMod (p ^ 10)) * (c : ZMod (p ^ 10)) := by
      rw [← hv_cast, hc]
      push_cast
      rfl
    linear_combination ha
  obtain ⟨d, hd⟩ := one_add_prime_mul_pow_prime_pow hp hp3 (c : ZMod (p ^ 10)) 9
  have hp10_zero : ((p : ZMod (p ^ 10)) ^ 10) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 10) (p ^ 10)).2 dvd_rfl
  rw [hx_eq, hd, hp10_zero, zero_mul, add_zero]

/-- Decic super-Wieferich lifting when `n = p ^ 10 * y` divides `2 ^ n + 2`. -/
private theorem decic_wieferich_of_dvd {y p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp8 : p % 8 = 3)
    (hy4 : y % 4 = 2) (hdvd : p ^ 10 * y ∣ 2 ^ (p ^ 10 * y) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 10 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 10 ∣ 2 ^ (y - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 10) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₁₀ : (ZMod (p ^ 10))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₁₀def
  have hu₁₀ : ((u₁₀ : ZMod (p ^ 10))) = 2 := by
    rw [hu₁₀def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 10 * y := by
    have : 1 ≤ p ^ 10 := Nat.one_le_pow 10 p hp.pos
    have : 2 ≤ y := by omega
    nlinarith
  have hM : p ^ 10 ∣ 2 ^ ((p ^ 10 * y - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 10) y).trans hdvd
  have h2ny : (2 : ZMod (p ^ 10)) ^ (p ^ 10 * y - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₁₀ ▸ u₁₀.isUnit)
  have hu₁₀_ny : u₁₀ ^ (p ^ 10 * y - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₁₀, h2ny, Units.val_neg, Units.val_one]
  set d₁₀ := orderOf u₁₀ with hd₁₀def
  have hd₁₀_2ny : d₁₀ ∣ 2 * (p ^ 10 * y - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₁₀_ny, neg_one_sq]
  have hd₁₀_phi : d₁₀ ∣ p ^ 9 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₁₀)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 10)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 10 * y - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hny
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 10 * y - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 10 ≠ 0)).trans (dvd_mul_right (p ^ 10) y)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hny).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₁₀_p : Nat.Coprime d₁₀ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₁₀_2ny)
  have hd₁₀_pm1 : d₁₀ ∣ p - 1 := (hcop_d₁₀_p.pow_right 9).dvd_of_dvd_mul_left hd₁₀_phi
  have hu₁₀_pm1 : u₁₀ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₁₀_pm1
  have hexp :
      p ^ 10 * y - 1 =
        (p - 1) * ((p ^ 9 + p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * y) + (y - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ y by omega]
    ring
  have hu₁₀_y : u₁₀ ^ (y - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₁₀_pm1, one_pow, one_mul] at hu₁₀_ny
    exact hu₁₀_ny
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₁₀ : d ∣ d₁₀ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₁₀ ^ d₁₀ : (ZMod (p ^ 10))ˣ) : ZMod (p ^ 10)) = 1 := by
      rw [hd₁₀def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₁₀] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 10 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₁₀_dvd_dp9 : d₁₀ ∣ d * p ^ 9 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₁₀, Units.val_one, pow_mul]
    apply pow_p_ninth_eq_one_mod_tenth hp hp3
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₁₀_dvd_d : d₁₀ ∣ d := (hcop_d₁₀_p.pow_right 9).dvd_of_dvd_mul_right hd₁₀_dvd_dp9
  have hd₁₀_eq_d : d₁₀ = d := Nat.dvd_antisymm hd₁₀_dvd_d hd_dvd_d₁₀
  have hd₁₀_2y : d₁₀ ∣ 2 * (y - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₁₀_y, neg_one_sq]
  have hk_y : k ∣ y - 1 := by
    rw [hd₁₀_eq_d, hd2k] at hd₁₀_2y
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₁₀_2y
  obtain ⟨q, hq⟩ := hk_y
  have hqodd : Odd q := by
    have hkq : (k * q) % 2 = 1 := by rw [← hq]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkq
    exact Nat.odd_iff.2 hkq
  have hu₁₀_k : u₁₀ ^ k = -1 := by
    have hx2 : (u₁₀ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₁₀_eq_d, hd₁₀def, pow_orderOf_eq_one]
    obtain ⟨m, hm⟩ := hqodd
    have hcalc : u₁₀ ^ (y - 1) = u₁₀ ^ k := by
      rw [hq, pow_mul, hm, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₁₀_y]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₁₀_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₁₀_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨r, hr⟩ := hk_pm1
  have hrodd : Odd r := by
    have hkr : (k * r) % 2 = 1 := by rw [← hr]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkr
    exact Nat.odd_iff.2 hkr
  have hu₁₀_half : u₁₀ ^ ((p - 1) / 2) = -1 := by
    rw [hr, pow_mul, hu₁₀_k, hrodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₁₀ ^ e = -1 → p ^ 10 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 10)) ^ e = -1 := by
      have := congrArg (fun z : (ZMod (p ^ 10))ˣ => (z : ZMod (p ^ 10))) he
      simpa [Units.val_pow_eq_pow_val, hu₁₀] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₁₀_half, to_dvd _ hu₁₀_k, to_dvd _ hu₁₀_y⟩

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


private theorem nonic_cofactor_ge_800 {z p : ℕ} (hp : p.Prime) (hp84 : 8400000 ≤ p)
    (hz16 : z % 16 = 2 ∨ z % 16 = 6) (hzlo : 614 ≤ z)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 209 ≤ orderOf (2 : ZMod p) / 2)
    (hk_z : orderOf (2 : ZMod p) / 2 ∣ z - 1)
    (hpk : p ^ 9 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 9 * z ∣ 2 ^ (p ^ 9 * z) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 9 * z →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 9 * z) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 9 = (z : ZMod (orderOf (2 : ZMod q) / 2))) :
    800 ≤ z := by
  have hpos : 0 < p ^ 9 * z := by
    have : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p hp.pos
    nlinarith
  have hlo : 8400000 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left hp84 9
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 8400000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ z := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ z := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ z := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ z := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 9 * z := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot121 : ¬ 121 ∣ z := fun h => by
    have hsq : 11 ^ 2 ∣ p ^ 9 * z := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot361 : ¬ 361 ∣ z := fun h => by
    have hsq : 19 ^ 2 ∣ p ^ 9 * z := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot337 : ¬ 337 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 337) (a := 21) (by norm_num) (by decide +kernel)
      (hfac 337 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot313 : ¬ 313 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 313) (b := 39) (by decide +kernel) (by decide +kernel)
      (hfac 313 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot353 : ¬ 353 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 353) (b := 22) (by decide +kernel) (by decide +kernel)
      (hfac 353 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne614 : z ≠ 614 := by
    intro h614; subst h614
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk613 : k = 613 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk613] at hpk
    have hfac613 : 2 ^ 613 + 1 = 3 * (6288254243965628477636023561015424303471232712386461634292714267317577 * 1801922029095939478476833454693778351487548861849843826803395409273797631392047578214271011569276359421699036882003) := by decide +kernel
    rw [hfac613] at hpk
    have hcop_pre : Nat.Coprime (p ^ 9) (3) := (hcop_lt 3 (by norm_num) (by norm_num)).pow_left 9
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q70_613 hdvd0L
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q115_613 hdvd0R
  have hne642 : z ≠ 642 := by
    intro h642; subst h642
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk641 : k = 641 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 3 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk641] at hpk
    have hfac641 : 2 ^ 641 + 1 = (3 * 1283 * 32051 * 139739 * 353833 * 1078163) * (73819843823154749726309925820314356063695778208135055585507 * 18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841) := by decide +kernel
    rw [hfac641] at hpk
    have hcop_pre : Nat.Coprime (p ^ 9) ((3 * 1283 * 32051 * 139739 * 353833 * 1078163)) := ((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 1283 (by norm_num) (by norm_num))).mul_right (hcop_lt 32051 (by norm_num) (by norm_num))).mul_right (hcop_lt 139739 (by norm_num) (by norm_num))).mul_right (hcop_lt 353833 (by norm_num) (by norm_num))).mul_right (hcop_lt 1078163 (by norm_num) (by norm_num))).pow_left 9
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q110_641 hdvd0R
  have hne662 : z ≠ 662 := by
    intro h662; subst h662
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk661 : k = 661 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 3 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk661] at hpk
    have hfac661 : 2 ^ 661 + 1 = (3 * 206233 * 4611137) * ((525080618195909556719651471565666468209 * 47125791175530065246394954316793530931317846974648817) * 135536120925960222599337444295250965784085797842842631983396327415567571433278638148387271418627) := by decide +kernel
    rw [hfac661] at hpk
    have hcop_pre : Nat.Coprime (p ^ 9) ((3 * 206233 * 4611137)) := (((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 206233 (by norm_num) (by norm_num))).mul_right (hcop_lt 4611137 (by norm_num) (by norm_num))).pow_left 9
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
  have hne694 : z ≠ 694 := by
    intro h694; subst h694
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 231 ∨ k = 693 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 3 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; omega
      · omega
      · left; omega
    rcases hk_cases with hk231 | hk693
    ·
      rw [hk231] at hpk hord_eq
      have hfac231 : 2 ^ 231 + 1 = (2 ^ 77 + 1) * 22835963083295358096932424395464470353477107713 := by decide +kernel
      rw [hfac231] at hpk
      have hcop_pre : Nat.Coprime (p ^ 9) (2 ^ 77 + 1) := (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 9
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      have hle := Nat.le_of_dvd (by norm_num) hdvd0; norm_num at hlo; omega
    ·
      rw [hk693] at hpk hord_eq
      have hfac693 : 2 ^ 693 + 1 = (2 ^ 231 + 1) * (5693305243477485776188549099017 * 2091671735412778357621761066865852219937389830607486842752574128957931215851033988599835291357560503915249721) := by decide +kernel
      rw [hfac693] at hpk
      have hcop_pre : Nat.Coprime (p ^ 9) (2 ^ 231 + 1) := (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 9
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
      ·
        exact not_pow_dvd_prime (by norm_num) hp prime_Q109_693 hdvd0R
  have hne758 : z ≠ 758 := by
    intro h758; subst h758
    have hinfo := hfac 379 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 379) / 2 :=
      prime_dvd_half_order (q := 379) (ℓ := 7) (a := 1) (b := 27)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  have hne786 : z ≠ 786 := by
    intro h786; subst h786
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 13) (a := 1) (b := 5)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h13 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  if hlt_0 : z < 739 then
    have hcases : z = 614 ∨ z = 626 ∨ z = 630 ∨ z = 642 ∨ z = 646 ∨ z = 658 ∨ z = 662 ∨ z = 674 ∨ z = 678 ∨ z = 690 ∨ z = 694 ∨ z = 706 ∨ z = 710 ∨ z = 722 ∨ z = 726 ∨ z = 738 := by
      clear hp hp84 hord_p hklo hk_z hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot337 hnot17 hnot113 hnot313 hnot353 hne614 hne642 hne662 hne694 hne758 hne786
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact hne694 rfl
    · exact hnot353 (by decide)
    · exact hnot5 (by decide)
    · exact hnot361 (by decide)
    · exact hnot121 (by decide)
    · exact hnot9 (by decide)
  else
    have hcases : z = 742 ∨ z = 754 ∨ z = 758 ∨ z = 770 ∨ z = 774 ∨ z = 786 ∨ z = 790 := by
      clear hp hp84 hord_p hklo hk_z hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot337 hnot17 hnot113 hnot313 hnot353 hne614 hne642 hne662 hne694 hne758 hne786
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot7 (by decide)
    · exact hnot13 (by decide)
    · exact hne758 rfl
    · exact hnot5 (by decide)
    · exact hnot9 (by decide)
    · exact hne786 rfl
    · exact hnot5 (by decide)

private theorem nonic_cofactor_ge_998 {z p : ℕ} (hp : p.Prime) (hp84 : 8400000 ≤ p)
    (hz16 : z % 16 = 2 ∨ z % 16 = 6) (hzlo : 800 ≤ z)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 209 ≤ orderOf (2 : ZMod p) / 2)
    (hk_z : orderOf (2 : ZMod p) / 2 ∣ z - 1)
    (hpk : p ^ 9 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 9 * z ∣ 2 ^ (p ^ 9 * z) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 9 * z →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 9 * z) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 9 = (z : ZMod (orderOf (2 : ZMod q) / 2))) :
    998 ≤ z := by
  have hpos : 0 < p ^ 9 * z := by
    have : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p hp.pos
    nlinarith
  have hlo : 8400000 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left hp84 9
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 8400000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ z := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ z := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ z := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ z := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 9 * z := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot41 : ¬ 41 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot401 : ¬ 401 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 401) (b := 50) (by decide +kernel) (by decide +kernel)
      (hfac 401 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot409 : ¬ 409 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 409) (b := 51) (by decide +kernel) (by decide +kernel)
      (hfac 409 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot433 : ¬ 433 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 433) (b := 18) (by decide +kernel) (by decide +kernel)
      (hfac 433 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot449 : ¬ 449 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 449) (b := 56) (by decide +kernel) (by decide +kernel)
      (hfac 449 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot457 : ¬ 457 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 457) (b := 19) (by decide +kernel) (by decide +kernel)
      (hfac 457 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne834 : z ≠ 834 := by
    intro h834; subst h834
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 3) (a := 1) (b := 23)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 9 * 834 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 139) / 2) (p ^ 9 * 834) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne838 : z ≠ 838 := by
    intro h838; subst h838
    have hinfo := hfac 419 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h19 : 19 ∣ orderOf (2 : ZMod 419) / 2 :=
      prime_dvd_half_order (q := 419) (ℓ := 19) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h19 (by decide +kernel) hinfo.2.2.2
  have hne886 : z ≠ 886 := by
    intro h886; subst h886
    have hinfo := hfac 443 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 443) / 2 :=
      prime_dvd_half_order (q := 443) (ℓ := 13) (a := 1) (b := 17)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h13 (by decide +kernel) hinfo.2.2.2
  have hne934 : z ≠ 934 := by
    intro h934; subst h934
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 311 ∨ k = 933 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 4 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; omega
      · omega
      · left; omega
      · omega
    rcases hk_cases with hk311 | hk933
    ·
      rw [hk311] at hpk
      have hfac311 : 2 ^ 311 + 1 = (3 * 64067) * 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 := by decide +kernel
      rw [hfac311] at hpk
      have hcop_pre : Nat.Coprime (p ^ 9) ((3 * 64067)) := ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 64067 (by norm_num) (by norm_num))).pow_left 9
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      exact not_pow_dvd_prime (by norm_num) hp prime_Q89_311 hdvd0
    ·
      rw [hk933] at hpk hord_eq
      have hfac933 : 2 ^ 933 + 1 = ((2 ^ 311 + 1) * (3 * 1867 * 121291)) * ((194897580917406265505585947535435763750785971 * 12343567541333276505756188308377528186062869621904858161) * 10649176061980030962382889425527125072899339389979575093392630867560594428623617) := by decide +kernel
      rw [hfac933] at hpk
      have hcop_sub : Nat.Coprime p (2 ^ 311 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 1867 * 121291) := (((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 1867 (by norm_num) (by norm_num))).mul_right (hcop_lt 121291 (by norm_num) (by norm_num)))
      have hcop_pre : Nat.Coprime (p ^ 9) (((2 ^ 311 + 1) * (3 * 1867 * 121291))) := (hcop_sub.mul_right hcop_sm).pow_left 9
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      ·
        rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0L with hdvd0LL | hdvd0LR
        ·
          have hle := Nat.le_of_dvd (by norm_num) hdvd0LL; norm_num at hlo; omega
        ·
          have hle := Nat.le_of_dvd (by norm_num) hdvd0LR; norm_num at hlo; omega
      ·
        exact not_pow_dvd_prime (by norm_num) hp prime_Q80_933 hdvd0R
  have hne946 : z ≠ 946 := by
    intro h946; subst h946
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 315 ∨ k = 945 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 4 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; omega
      · omega
      · left; omega
      · omega
    rcases hk_cases with hk315 | hk945
    ·
      rw [hk315] at hpk hord_eq
      have hfac315 : 2 ^ 315 + 1 = (2 ^ 105 + 1) * (4398044413953 * 374144597562672735264563610910988956164812628295681) := by decide +kernel
      rw [hfac315] at hpk
      have hcop_pre : Nat.Coprime (p ^ 9) (2 ^ 105 + 1) := (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 9
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
    ·
      rw [hk945] at hpk hord_eq
      have hfac945 : 2 ^ 945 + 1 = ((2 ^ 315 + 1) * (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827)) * ((2762477550173827192956649073183513981683 * 535027074087349862035936711342201) * 295845677311385927802340822188610962995309865090692754485103015102753461634318886568104825051) := by decide +kernel
      rw [hfac945] at hpk
      have hcop_sub : Nat.Coprime p (2 ^ 315 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827) := (((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 379 (by norm_num) (by norm_num))).mul_right (hcop_lt 811 (by norm_num) (by norm_num))).mul_right (hcop_lt 15121 (by norm_num) (by norm_num))).mul_right (hcop_lt 69931 (by norm_num) (by norm_num))).mul_right (hcop_lt 87211 (by norm_num) (by norm_num))).mul_right (hcop_lt 119827 (by norm_num) (by norm_num)))
      have hcop_pre : Nat.Coprime (p ^ 9) (((2 ^ 315 + 1) * (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827))) := (hcop_sub.mul_right hcop_sm).pow_left 9
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      ·
        rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0L with hdvd0LL | hdvd0LR
        ·
          have hle := Nat.le_of_dvd (by norm_num) hdvd0LL; norm_num at hlo; omega
        ·
          have hle := Nat.le_of_dvd (by norm_num) hdvd0LR; norm_num at hlo; omega
      ·
        exact not_pow_dvd_prime (by norm_num) hp prime_Q93_945 hdvd0R
  have hne978 : z ≠ 978 := by
    intro h978; subst h978
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 9 * 978 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 163) / 2) (p ^ 9 * 978) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne982 : z ≠ 982 := by
    intro h982; subst h982
    have hinfo := hfac 491 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 491) / 2 :=
      prime_dvd_half_order (q := 491) (ℓ := 7) (a := 2) (b := 5)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  if hlt_0 : z < 919 then
    have hcases : z = 802 ∨ z = 806 ∨ z = 818 ∨ z = 822 ∨ z = 834 ∨ z = 838 ∨ z = 850 ∨ z = 854 ∨ z = 866 ∨ z = 870 ∨ z = 882 ∨ z = 886 ∨ z = 898 ∨ z = 902 ∨ z = 914 ∨ z = 918 := by
      clear hp hp84 hord_p hklo hk_z hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot41 hnot137 hnot401 hnot409 hnot433 hnot449 hnot457 hne834 hne838 hne886 hne934 hne946 hne978 hne982
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot401 (by decide)
    · exact hnot13 (by decide)
    · exact hnot409 (by decide)
    · exact hnot137 (by decide)
    · exact hne834 rfl
    · exact hne838 rfl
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
  else
    have hcases : z = 930 ∨ z = 934 ∨ z = 946 ∨ z = 950 ∨ z = 962 ∨ z = 966 ∨ z = 978 ∨ z = 982 ∨ z = 994 := by
      clear hp hp84 hord_p hklo hk_z hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot41 hnot137 hnot401 hnot409 hnot433 hnot449 hnot457 hne834 hne838 hne886 hne934 hne946 hne978 hne982
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot5 (by decide)
    · exact hne934 rfl
    · exact hne946 rfl
    · exact hnot5 (by decide)
    · exact hnot13 (by decide)
    · exact hnot7 (by decide)
    · exact hne978 rfl
    · exact hne982 rfl
    · exact hnot7 (by decide)

private theorem decic_cofactor_ge_642 {y p : ℕ} (hp : p.Prime) (hp84 : 8400000 ≤ p)
    (hy16 : y % 16 = 2 ∨ y % 16 = 6) (hylo : 232 ≤ y)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 231 ≤ orderOf (2 : ZMod p) / 2)
    (hk_y : orderOf (2 : ZMod p) / 2 ∣ y - 1)
    (hpk : p ^ 10 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 10 * y ∣ 2 ^ (p ^ 10 * y) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 10 * y →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 10 * y) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 10 = (y : ZMod (orderOf (2 : ZMod q) / 2))) :
    642 ≤ y := by
  have hpos : 0 < p ^ 10 * y := by
    have : 1 ≤ p ^ 10 := Nat.one_le_pow 10 p hp.pos
    nlinarith
  have hlo : 8400000 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp84 10
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 8400000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ y := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ y := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ y := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ y := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 10 * y := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot121 : ¬ 121 ∣ y := fun h => by
    have hsq : 11 ^ 2 ∣ p ^ 10 * y := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot289 : ¬ 289 ∣ y := fun h => by
    have hsq : 17 ^ 2 ∣ p ^ 10 * y := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot73 : ¬ 73 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot89 : ¬ 89 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot233 : ¬ 233 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 233) (a := 29) (by norm_num) (by decide +kernel)
      (hfac 233 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot41 : ¬ 41 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot193 : ¬ 193 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 193) (b := 24) (by decide +kernel) (by decide +kernel)
      (hfac 193 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot241 : ¬ 241 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 241) (b := 6) (by decide +kernel) (by decide +kernel)
      (hfac 241 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot257 : ¬ 257 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 257) (b := 4) (by decide +kernel) (by decide +kernel)
      (hfac 257 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot313 : ¬ 313 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 313) (b := 39) (by decide +kernel) (by decide +kernel)
      (hfac 313 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne258 : y ≠ 258 := by
    intro h258; subst h258
    have hinfo := hfac 43 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 43) / 2 :=
      prime_dvd_half_order (q := 43) (ℓ := 7) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  have hne262 : y ≠ 262 := by
    intro h262; subst h262
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 5) (a := 1) (b := 13)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne278 : y ≠ 278 := by
    intro h278; subst h278
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 3) (a := 1) (b := 23)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne326 : y ≠ 326 := by
    intro h326; subst h326
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne354 : y ≠ 354 := by
    intro h354; subst h354
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk353 : k = 353 := by
      obtain ⟨c, hc⟩ := hk_y
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk353] at hpk
    have hfac353 : 2 ^ 353 + 1 = 3 * (3803909572078746837295094051706948091 * 1607818533384485707707842837146335251451162017762519557029955613946641) := by decide +kernel
    rw [hfac353] at hpk
    have hcop_pre : Nat.Coprime (p ^ 10) (3) := (hcop_lt 3 (by norm_num) (by norm_num)).pow_left 10
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  have hne358 : y ≠ 358 := by
    intro h358; subst h358
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk357 : k = 357 := by
      obtain ⟨c, hc⟩ := hk_y
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk357] at hpk hord_eq
    have hfac357 : 2 ^ 357 + 1 = ((2 ^ 119 + 1) * (3 * 307 * 2857 * 5419 * 6529 * 428401)) * 11075231221618592513745760466207434363249588723425331 := by decide +kernel
    rw [hfac357] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 119 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 307 * 2857 * 5419 * 6529 * 428401) := ((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 307 (by norm_num) (by norm_num))).mul_right (hcop_lt 2857 (by norm_num) (by norm_num))).mul_right (hcop_lt 5419 (by norm_num) (by norm_num))).mul_right (hcop_lt 6529 (by norm_num) (by norm_num))).mul_right (hcop_lt 428401 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 10) (((2 ^ 119 + 1) * (3 * 307 * 2857 * 5419 * 6529 * 428401))) := (hcop_sub.mul_right hcop_sm).pow_left 10
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    have hle := Nat.le_of_dvd (by norm_num) hdvd0; norm_num at hlo; omega
  have hne402 : y ≠ 402 := by
    intro h402; subst h402
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 3) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 10 * 402 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 67) / 2) (p ^ 10 * 402) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne418 : y ≠ 418 := by
    intro h418; subst h418
    have hinfo := hfac 11 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 11) / 2 :=
      prime_dvd_half_order (q := 11) (ℓ := 5) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne422 : y ≠ 422 := by
    intro h422; subst h422
    have hinfo := hfac 211 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 211) / 2 :=
      prime_dvd_half_order (q := 211) (ℓ := 3) (a := 1) (b := 35)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne454 : y ≠ 454 := by
    intro h454; subst h454
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk453 : k = 453 := by
      obtain ⟨c, hc⟩ := hk_y
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk453] at hpk hord_eq
    have hfac453 : 2 ^ 453 + 1 = ((2 ^ 151 + 1) * (3 * 907)) * (517254509127776984416317604049096270061751315459 * 5789297444343221862596731102919959957963) := by decide +kernel
    rw [hfac453] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 151 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 907) := ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 907 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 10) (((2 ^ 151 + 1) * (3 * 907))) := (hcop_sub.mul_right hcop_sm).pow_left 10
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
  have hne498 : y ≠ 498 := by
    intro h498; subst h498
    have hinfo := hfac 83 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h41 : 41 ∣ orderOf (2 : ZMod 83) / 2 :=
      prime_dvd_half_order (q := 83) (ℓ := 41) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h41 (by decide +kernel) hinfo.2.2.2
  have hne502 : y ≠ 502 := by
    intro h502; subst h502
    have hinfo := hfac 251 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 251) / 2 :=
      prime_dvd_half_order (q := 251) (ℓ := 5) (a := 3) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne562 : y ≠ 562 := by
    intro h562; subst h562
    have hinfo := hfac 281 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 281) / 2 :=
      prime_dvd_half_order (q := 281) (ℓ := 5) (a := 1) (b := 28)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne566 : y ≠ 566 := by
    intro h566; subst h566
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk565 : k = 565 := by
      obtain ⟨c, hc⟩ := hk_y
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk565] at hpk hord_eq
    have hfac565 : 2 ^ 565 + 1 = ((2 ^ 113 + 1) * (11 * 19211)) * 55032010963083225277133748781276216891770769029556852777446173842960223493066409672741791064238834027799294487913679490115371458761 := by decide +kernel
    rw [hfac565] at hpk
    have hcop_sub : Nat.Coprime p (2 ^ 113 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (11 * 19211) := ((hcop_lt 11 (by norm_num) (by norm_num)).mul_right (hcop_lt 19211 (by norm_num) (by norm_num)))
    have hcop_pre : Nat.Coprime (p ^ 10) (((2 ^ 113 + 1) * (11 * 19211))) := (hcop_sub.mul_right hcop_sm).pow_left 10
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    exact not_pow_dvd_prime (by norm_num) hp prime_Q131_565 hdvd0
  have hne614 : y ≠ 614 := by
    intro h614; subst h614
    have hinfo := hfac 307 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 307) / 2 :=
      prime_dvd_half_order (q := 307) (ℓ := 3) (a := 2) (b := 17)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  if hlt_0 : y < 359 then
    have hcases : y = 242 ∨ y = 246 ∨ y = 258 ∨ y = 262 ∨ y = 274 ∨ y = 278 ∨ y = 290 ∨ y = 294 ∨ y = 306 ∨ y = 310 ∨ y = 322 ∨ y = 326 ∨ y = 338 ∨ y = 342 ∨ y = 354 ∨ y = 358 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot73 hnot89 hnot233 hnot17 hnot41 hnot97 hnot137 hnot193 hnot241 hnot257 hnot313 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566 hne614
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot121 (by decide)
    · exact hnot41 (by decide)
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
  else if hlt_1 : y < 487 then
    have hcases : y = 370 ∨ y = 374 ∨ y = 386 ∨ y = 390 ∨ y = 402 ∨ y = 406 ∨ y = 418 ∨ y = 422 ∨ y = 434 ∨ y = 438 ∨ y = 450 ∨ y = 454 ∨ y = 466 ∨ y = 470 ∨ y = 482 ∨ y = 486 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot73 hnot89 hnot233 hnot17 hnot41 hnot97 hnot137 hnot193 hnot241 hnot257 hnot313 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566 hne614
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot5 (by decide)
    · exact hnot17 (by decide)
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
  else if hlt_2 : y < 615 then
    have hcases : y = 498 ∨ y = 502 ∨ y = 514 ∨ y = 518 ∨ y = 530 ∨ y = 534 ∨ y = 546 ∨ y = 550 ∨ y = 562 ∨ y = 566 ∨ y = 578 ∨ y = 582 ∨ y = 594 ∨ y = 598 ∨ y = 610 ∨ y = 614 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot73 hnot89 hnot233 hnot17 hnot41 hnot97 hnot137 hnot193 hnot241 hnot257 hnot313 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566 hne614
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne498 rfl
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
  else
    have hcases : y = 626 ∨ y = 630 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot73 hnot89 hnot233 hnot17 hnot41 hnot97 hnot137 hnot193 hnot241 hnot257 hnot313 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566 hne614
      omega
    rcases hcases with rfl | rfl
    · exact hnot313 (by decide)
    · exact hnot5 (by decide)

private theorem decic_cofactor_ge_998 {y p : ℕ} (hp : p.Prime) (hp84 : 8400000 ≤ p)
    (hy16 : y % 16 = 2 ∨ y % 16 = 6) (hylo : 642 ≤ y)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 231 ≤ orderOf (2 : ZMod p) / 2)
    (hk_y : orderOf (2 : ZMod p) / 2 ∣ y - 1)
    (hpk : p ^ 10 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 10 * y ∣ 2 ^ (p ^ 10 * y) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 10 * y →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 10 * y) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 10 = (y : ZMod (orderOf (2 : ZMod q) / 2))) :
    998 ≤ y := by
  have hpos : 0 < p ^ 10 * y := by
    have : 1 ≤ p ^ 10 := Nat.one_le_pow 10 p hp.pos
    nlinarith
  have hlo : 8400000 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp84 10
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 8400000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ y := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ y := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ y := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ y := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 10 * y := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot121 : ¬ 121 ∣ y := fun h => by
    have hsq : 11 ^ 2 ∣ p ^ 10 * y := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot361 : ¬ 361 ∣ y := fun h => by
    have hsq : 19 ^ 2 ∣ p ^ 10 * y := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot337 : ¬ 337 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 337) (a := 21) (by norm_num) (by decide +kernel)
      (hfac 337 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot41 : ¬ 41 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot353 : ¬ 353 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 353) (b := 22) (by decide +kernel) (by decide +kernel)
      (hfac 353 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot401 : ¬ 401 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 401) (b := 50) (by decide +kernel) (by decide +kernel)
      (hfac 401 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot409 : ¬ 409 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 409) (b := 51) (by decide +kernel) (by decide +kernel)
      (hfac 409 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot433 : ¬ 433 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 433) (b := 18) (by decide +kernel) (by decide +kernel)
      (hfac 433 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot449 : ¬ 449 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 449) (b := 56) (by decide +kernel) (by decide +kernel)
      (hfac 449 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot457 : ¬ 457 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 457) (b := 19) (by decide +kernel) (by decide +kernel)
      (hfac 457 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne642 : y ≠ 642 := by
    intro h642; subst h642
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk641 : k = 641 := by
      obtain ⟨c, hc⟩ := hk_y
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk641] at hpk
    have hfac641 : 2 ^ 641 + 1 = (3 * 1283 * 32051 * 139739 * 353833 * 1078163) * (73819843823154749726309925820314356063695778208135055585507 * 18795947089943685289042850201861326689719641302766796883477502913493254840480457593719603600834006204492522841) := by decide +kernel
    rw [hfac641] at hpk
    have hcop_pre : Nat.Coprime (p ^ 10) ((3 * 1283 * 32051 * 139739 * 353833 * 1078163)) := ((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 1283 (by norm_num) (by norm_num))).mul_right (hcop_lt 32051 (by norm_num) (by norm_num))).mul_right (hcop_lt 139739 (by norm_num) (by norm_num))).mul_right (hcop_lt 353833 (by norm_num) (by norm_num))).mul_right (hcop_lt 1078163 (by norm_num) (by norm_num))).pow_left 10
    have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
    ·
      have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
    ·
      exact not_pow_dvd_prime (by norm_num) hp prime_Q110_641 hdvd0R
  have hne662 : y ≠ 662 := by
    intro h662; subst h662
    have hinfo := hfac 331 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 331) / 2 :=
      prime_dvd_half_order (q := 331) (ℓ := 3) (a := 1) (b := 55)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne694 : y ≠ 694 := by
    intro h694; subst h694
    have hinfo := hfac 347 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h173 : 173 ∣ orderOf (2 : ZMod 347) / 2 :=
      prime_dvd_half_order (q := 347) (ℓ := 173) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h173 (by decide +kernel) hinfo.2.2.2
  have hne758 : y ≠ 758 := by
    intro h758; subst h758
    have hinfo := hfac 379 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 379) / 2 :=
      prime_dvd_half_order (q := 379) (ℓ := 3) (a := 3) (b := 7)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne786 : y ≠ 786 := by
    intro h786; subst h786
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 13) (a := 1) (b := 5)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h13 (by decide +kernel) hinfo.2.2.2
  have hne834 : y ≠ 834 := by
    intro h834; subst h834
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 3) (a := 1) (b := 23)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 10 * 834 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 139) / 2) (p ^ 10 * 834) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne838 : y ≠ 838 := by
    intro h838; subst h838
    have hinfo := hfac 419 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h11 : 11 ∣ orderOf (2 : ZMod 419) / 2 :=
      prime_dvd_half_order (q := 419) (ℓ := 11) (a := 1) (b := 19)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h11 (by decide +kernel) hinfo.2.2.2
  have hne886 : y ≠ 886 := by
    intro h886; subst h886
    have hinfo := hfac 443 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 443) / 2 :=
      prime_dvd_half_order (q := 443) (ℓ := 13) (a := 1) (b := 17)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h13 (by decide +kernel) hinfo.2.2.2
  have hne934 : y ≠ 934 := by
    intro h934; subst h934
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 311 ∨ k = 933 := by
      obtain ⟨c, hc⟩ := hk_y
      have hc_le : c ≤ 4 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; omega
      · omega
      · left; omega
      · omega
    rcases hk_cases with hk311 | hk933
    ·
      rw [hk311] at hpk
      have hfac311 : 2 ^ 311 + 1 = (3 * 64067) * 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 := by decide +kernel
      rw [hfac311] at hpk
      have hcop_pre : Nat.Coprime (p ^ 10) ((3 * 64067)) := ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 64067 (by norm_num) (by norm_num))).pow_left 10
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      exact not_pow_dvd_prime (by norm_num) hp prime_Q89_311 hdvd0
    ·
      rw [hk933] at hpk hord_eq
      have hfac933 : 2 ^ 933 + 1 = ((2 ^ 311 + 1) * (3 * 1867 * 121291)) * ((194897580917406265505585947535435763750785971 * 12343567541333276505756188308377528186062869621904858161) * 10649176061980030962382889425527125072899339389979575093392630867560594428623617) := by decide +kernel
      rw [hfac933] at hpk
      have hcop_sub : Nat.Coprime p (2 ^ 311 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 1867 * 121291) := (((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 1867 (by norm_num) (by norm_num))).mul_right (hcop_lt 121291 (by norm_num) (by norm_num)))
      have hcop_pre : Nat.Coprime (p ^ 10) (((2 ^ 311 + 1) * (3 * 1867 * 121291))) := (hcop_sub.mul_right hcop_sm).pow_left 10
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      ·
        rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0L with hdvd0LL | hdvd0LR
        ·
          have hle := Nat.le_of_dvd (by norm_num) hdvd0LL; norm_num at hlo; omega
        ·
          have hle := Nat.le_of_dvd (by norm_num) hdvd0LR; norm_num at hlo; omega
      ·
        exact not_pow_dvd_prime (by norm_num) hp prime_Q80_933 hdvd0R
  have hne946 : y ≠ 946 := by
    intro h946; subst h946
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 315 ∨ k = 945 := by
      obtain ⟨c, hc⟩ := hk_y
      have hc_le : c ≤ 4 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; omega
      · omega
      · left; omega
      · omega
    rcases hk_cases with hk315 | hk945
    ·
      rw [hk315] at hpk hord_eq
      have hfac315 : 2 ^ 315 + 1 = (2 ^ 105 + 1) * (4398044413953 * 374144597562672735264563610910988956164812628295681) := by decide +kernel
      rw [hfac315] at hpk
      have hcop_pre : Nat.Coprime (p ^ 10) (2 ^ 105 + 1) := (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 10
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0L; norm_num at hlo; omega
      ·
        have hle := Nat.le_of_dvd (by norm_num) hdvd0R; norm_num at hlo; omega
    ·
      rw [hk945] at hpk hord_eq
      have hfac945 : 2 ^ 945 + 1 = ((2 ^ 315 + 1) * (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827)) * ((2762477550173827192956649073183513981683 * 535027074087349862035936711342201) * 295845677311385927802340822188610962995309865090692754485103015102753461634318886568104825051) := by decide +kernel
      rw [hfac945] at hpk
      have hcop_sub : Nat.Coprime p (2 ^ 315 + 1) := coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827) := (((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 379 (by norm_num) (by norm_num))).mul_right (hcop_lt 811 (by norm_num) (by norm_num))).mul_right (hcop_lt 15121 (by norm_num) (by norm_num))).mul_right (hcop_lt 69931 (by norm_num) (by norm_num))).mul_right (hcop_lt 87211 (by norm_num) (by norm_num))).mul_right (hcop_lt 119827 (by norm_num) (by norm_num)))
      have hcop_pre : Nat.Coprime (p ^ 10) (((2 ^ 315 + 1) * (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827))) := (hcop_sub.mul_right hcop_sm).pow_left 10
      have hdvd0 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0 with hdvd0L | hdvd0R
      ·
        rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd0L with hdvd0LL | hdvd0LR
        ·
          have hle := Nat.le_of_dvd (by norm_num) hdvd0LL; norm_num at hlo; omega
        ·
          have hle := Nat.le_of_dvd (by norm_num) hdvd0LR; norm_num at hlo; omega
      ·
        exact not_pow_dvd_prime (by norm_num) hp prime_Q93_945 hdvd0R
  have hne978 : y ≠ 978 := by
    intro h978; subst h978
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 10 * 978 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 163) / 2) (p ^ 10 * 978) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne982 : y ≠ 982 := by
    intro h982; subst h982
    have hinfo := hfac 491 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 491) / 2 :=
      prime_dvd_half_order (q := 491) (ℓ := 5) (a := 1) (b := 49)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  if hlt_0 : y < 759 then
    have hcases : y = 642 ∨ y = 646 ∨ y = 658 ∨ y = 662 ∨ y = 674 ∨ y = 678 ∨ y = 690 ∨ y = 694 ∨ y = 706 ∨ y = 710 ∨ y = 722 ∨ y = 726 ∨ y = 738 ∨ y = 742 ∨ y = 754 ∨ y = 758 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot337 hnot17 hnot41 hnot113 hnot137 hnot353 hnot401 hnot409 hnot433 hnot449 hnot457 hne642 hne662 hne694 hne758 hne786 hne834 hne838 hne886 hne934 hne946 hne978 hne982
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact hne758 rfl
  else if hlt_1 : y < 887 then
    have hcases : y = 770 ∨ y = 774 ∨ y = 786 ∨ y = 790 ∨ y = 802 ∨ y = 806 ∨ y = 818 ∨ y = 822 ∨ y = 834 ∨ y = 838 ∨ y = 850 ∨ y = 854 ∨ y = 866 ∨ y = 870 ∨ y = 882 ∨ y = 886 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot337 hnot17 hnot41 hnot113 hnot137 hnot353 hnot401 hnot409 hnot433 hnot449 hnot457 hne642 hne662 hne694 hne758 hne786 hne834 hne838 hne886 hne934 hne946 hne978 hne982
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot5 (by decide)
    · exact hnot9 (by decide)
    · exact hne786 rfl
    · exact hnot5 (by decide)
    · exact hnot401 (by decide)
    · exact hnot13 (by decide)
    · exact hnot409 (by decide)
    · exact hnot137 (by decide)
    · exact hne834 rfl
    · exact hne838 rfl
    · exact hnot5 (by decide)
    · exact hnot7 (by decide)
    · exact hnot433 (by decide)
    · exact hnot5 (by decide)
    · exact hnot7 (by decide)
    · exact hne886 rfl
  else
    have hcases : y = 898 ∨ y = 902 ∨ y = 914 ∨ y = 918 ∨ y = 930 ∨ y = 934 ∨ y = 946 ∨ y = 950 ∨ y = 962 ∨ y = 966 ∨ y = 978 ∨ y = 982 ∨ y = 994 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot337 hnot17 hnot41 hnot113 hnot137 hnot353 hnot401 hnot409 hnot433 hnot449 hnot457 hne642 hne662 hne694 hne758 hne786 hne834 hne838 hne886 hne934 hne946 hne978 hne982
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact hne978 rfl
    · exact hne982 rfl
    · exact hnot7 (by decide)

private theorem decic_cofactor_ge_1318 {y p : ℕ} (hp : p.Prime) (hp84 : 8400000 ≤ p)
    (hy16 : y % 16 = 2 ∨ y % 16 = 6) (hylo : 998 ≤ y)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 231 ≤ orderOf (2 : ZMod p) / 2)
    (hk_y : orderOf (2 : ZMod p) / 2 ∣ y - 1)
    (hpk : p ^ 10 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 10 * y ∣ 2 ^ (p ^ 10 * y) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 10 * y →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 10 * y) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 10 = (y : ZMod (orderOf (2 : ZMod q) / 2))) :
    1318 ≤ y := by
  have hpos : 0 < p ^ 10 * y := by
    have : 1 ≤ p ^ 10 := Nat.one_le_pow 10 p hp.pos
    nlinarith
  have hlo : 8400000 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp84 10
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 8400000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ y := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ y := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ y := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot23 : ¬ 23 ∣ y := fun h => by
    have h8 := (hfac 23 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ y := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 10 * y := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot601 : ¬ 601 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 601) (a := 25) (by norm_num) (by decide +kernel)
      (hfac 601 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot193 : ¬ 193 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 193) (b := 24) (by decide +kernel) (by decide +kernel)
      (hfac 193 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot521 : ¬ 521 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 521) (b := 65) (by decide +kernel) (by decide +kernel)
      (hfac 521 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot569 : ¬ 569 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 569) (b := 71) (by decide +kernel) (by decide +kernel)
      (hfac 569 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot577 : ¬ 577 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 577) (b := 36) (by decide +kernel) (by decide +kernel)
      (hfac 577 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot593 : ¬ 593 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 593) (b := 37) (by decide +kernel) (by decide +kernel)
      (hfac 593 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot641 : ¬ 641 ∣ y := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 641) (b := 16) (by decide +kernel) (by decide +kernel)
      (hfac 641 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne998 : y ≠ 998 := by
    intro h998; subst h998
    have hinfo := hfac 499 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h83 : 83 ∣ orderOf (2 : ZMod 499) / 2 :=
      prime_dvd_half_order (q := 499) (ℓ := 83) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h83 (by decide +kernel) hinfo.2.2.2
  have hne1046 : y ≠ 1046 := by
    intro h1046; subst h1046
    have hinfo := hfac 523 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 523) / 2 :=
      prime_dvd_half_order (q := 523) (ℓ := 3) (a := 2) (b := 29)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne1074 : y ≠ 1074 := by
    intro h1074; subst h1074
    have hinfo := hfac 179 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h89 : 89 ∣ orderOf (2 : ZMod 179) / 2 :=
      prime_dvd_half_order (q := 179) (ℓ := 89) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h89 (by decide +kernel) hinfo.2.2.2
  have hne1094 : y ≠ 1094 := by
    intro h1094; subst h1094
    have hinfo := hfac 547 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 547) / 2 :=
      prime_dvd_half_order (q := 547) (ℓ := 3) (a := 1) (b := 91)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne1126 : y ≠ 1126 := by
    intro h1126; subst h1126
    have hinfo := hfac 563 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h281 : 281 ∣ orderOf (2 : ZMod 563) / 2 :=
      prime_dvd_half_order (q := 563) (ℓ := 281) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h281 (by decide +kernel) hinfo.2.2.2
  have hne1142 : y ≠ 1142 := by
    intro h1142; subst h1142
    have hinfo := hfac 571 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 571) / 2 :=
      prime_dvd_half_order (q := 571) (ℓ := 3) (a := 1) (b := 95)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne1174 : y ≠ 1174 := by
    intro h1174; subst h1174
    have hinfo := hfac 587 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h293 : 293 ∣ orderOf (2 : ZMod 587) / 2 :=
      prime_dvd_half_order (q := 587) (ℓ := 293) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h293 (by decide +kernel) hinfo.2.2.2
  have hne1234 : y ≠ 1234 := by
    intro h1234; subst h1234
    have hinfo := hfac 617 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h11 : 11 ∣ orderOf (2 : ZMod 617) / 2 :=
      prime_dvd_half_order (q := 617) (ℓ := 11) (a := 1) (b := 28)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h11 (by decide +kernel) hinfo.2.2.2
  have hne1238 : y ≠ 1238 := by
    intro h1238; subst h1238
    have hinfo := hfac 619 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 619) / 2 :=
      prime_dvd_half_order (q := 619) (ℓ := 3) (a := 1) (b := 103)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne1254 : y ≠ 1254 := by
    intro h1254; subst h1254
    have hinfo := hfac 19 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 19) / 2 :=
      prime_dvd_half_order (q := 19) (ℓ := 3) (a := 2) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 10 * 1254 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 19) / 2) (p ^ 10 * 1254) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne1266 : y ≠ 1266 := by
    intro h1266; subst h1266
    have hinfo := hfac 211 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 211) / 2 :=
      prime_dvd_half_order (q := 211) (ℓ := 3) (a := 1) (b := 35)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 10 * 1266 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 211) / 2) (p ^ 10 * 1266) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne1286 : y ≠ 1286 := by
    intro h1286; subst h1286
    have hinfo := hfac 643 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h107 : 107 ∣ orderOf (2 : ZMod 643) / 2 :=
      prime_dvd_half_order (q := 643) (ℓ := 107) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h107 (by decide +kernel) hinfo.2.2.2
  have hne1298 : y ≠ 1298 := by
    intro h1298; subst h1298
    have hinfo := hfac 11 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 11) / 2 :=
      prime_dvd_half_order (q := 11) (ℓ := 5) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  if hlt_0 : y < 1123 then
    have hcases : y = 998 ∨ y = 1010 ∨ y = 1014 ∨ y = 1026 ∨ y = 1030 ∨ y = 1042 ∨ y = 1046 ∨ y = 1058 ∨ y = 1062 ∨ y = 1074 ∨ y = 1078 ∨ y = 1090 ∨ y = 1094 ∨ y = 1106 ∨ y = 1110 ∨ y = 1122 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot23 hnot9 hnot601 hnot17 hnot193 hnot521 hnot569 hnot577 hnot593 hnot641 hne998 hne1046 hne1074 hne1094 hne1126 hne1142 hne1174 hne1234 hne1238 hne1254 hne1266 hne1286 hne1298
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hnot17 (by decide)
  else if hlt_1 : y < 1251 then
    have hcases : y = 1126 ∨ y = 1138 ∨ y = 1142 ∨ y = 1154 ∨ y = 1158 ∨ y = 1170 ∨ y = 1174 ∨ y = 1186 ∨ y = 1190 ∨ y = 1202 ∨ y = 1206 ∨ y = 1218 ∨ y = 1222 ∨ y = 1234 ∨ y = 1238 ∨ y = 1250 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot23 hnot9 hnot601 hnot17 hnot193 hnot521 hnot569 hnot577 hnot593 hnot641 hne998 hne1046 hne1074 hne1094 hne1126 hne1142 hne1174 hne1234 hne1238 hne1254 hne1266 hne1286 hne1298
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne1126 rfl
    · exact hnot569 (by decide)
    · exact hne1142 rfl
    · exact hnot577 (by decide)
    · exact hnot193 (by decide)
    · exact hnot5 (by decide)
    · exact hne1174 rfl
    · exact hnot593 (by decide)
    · exact hnot5 (by decide)
    · exact hnot601 (by decide)
    · exact hnot9 (by decide)
    · exact hnot7 (by decide)
    · exact hnot13 (by decide)
    · exact hne1234 rfl
    · exact hne1238 rfl
    · exact hnot5 (by decide)
  else
    have hcases : y = 1254 ∨ y = 1266 ∨ y = 1270 ∨ y = 1282 ∨ y = 1286 ∨ y = 1298 ∨ y = 1302 ∨ y = 1314 := by
      clear hp hp84 hord_p hklo hk_y hpk hdvd hfac hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot23 hnot9 hnot601 hnot17 hnot193 hnot521 hnot569 hnot577 hnot593 hnot641 hne998 hne1046 hne1074 hne1094 hne1126 hne1142 hne1174 hne1234 hne1238 hne1254 hne1266 hne1286 hne1298
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne1254 rfl
    · exact hne1266 rfl
    · exact hnot5 (by decide)
    · exact hnot641 (by decide)
    · exact hne1286 rfl
    · exact hne1298 rfl
    · exact hnot7 (by decide)
    · exact hnot9 (by decide)


/-- No prime `p` with `6000000 ≤ p < 8400000` and `p % 8 = 3` satisfies
`p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 6000000 ≤ p → p < 8400000 → p % 8 = 3 →
    ¬ p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Decic super-Wieferich branch (`p ^ 10 ∣ n`, writing `n = p ^ 10 * y`) with `8400000 ≤ p`,
`p % 8 = 3`, `p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 10 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 10 ∣ 2 ^ (y - 1) + 1`, `y % 16 ∈ {2, 6}`, `1318 ≤ y`, `231 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ y - 1`, and coprimality + decic-residue constraints at every odd
prime divisor `q ∣ p ^ 10 * y`. -/
def H2 : Prop :=
  ∀ y p : ℕ, p.Prime → 8400000 ≤ p → p % 8 = 3 →
    p ^ 10 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 10 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 10 ∣ 2 ^ (y - 1) + 1 →
    (y % 16 = 2 ∨ y % 16 = 6) → 1318 ≤ y →
    231 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ y - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 10 * y →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 10 * y) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 10 = (y : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 10 * y ∣ 2 ^ (p ^ 10 * y) + 2)

/-- Exact-nonic super-Wieferich branch (`p ^ 9 ∥ n`, writing `n = p ^ 9 * z` with
`Nat.Coprime p z`) with `8400000 ≤ p`, `p % 8 = 3`, `p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1`,
`p ^ 9 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, `p ^ 9 ∣ 2 ^ (z - 1) + 1`, `z % 16 ∈ {2, 6}`,
`998 ≤ z`, `209 ≤ orderOf (2 : ZMod p) / 2`, `orderOf (2 : ZMod p) / 2 ∣ z - 1`, and coprimality +
nonic-residue constraints at every odd prime divisor `q ∣ p ^ 9 * z`. -/
def H3 : Prop :=
  ∀ z p : ℕ, p.Prime → 8400000 ≤ p → p % 8 = 3 → Nat.Coprime p z →
    p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 9 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 9 ∣ 2 ^ (z - 1) + 1 →
    (z % 16 = 2 ∨ z % 16 = 6) → 998 ≤ z →
    209 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ z - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 9 * z →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 9 * z) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 9 = (z : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 9 * z ∣ 2 ^ (p ^ 9 * z) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 z p hp hp6M hp8 hw9 hpk9 hpz9 hz16 hz614 hk203 hk_z hfac hdvd
  have hp84 : 8400000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp6M (by omega) hp8 hw9
  have hp_dvd_n : p ∣ p ^ 9 * z :=
    (dvd_pow_self p (by norm_num : 9 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2.1
  set k := orderOf (2 : ZMod p) / 2 with hkdef
  have hkodd : k % 2 = 1 := by omega
  have hk_pm1 : k ∣ p - 1 := by
    have h2p : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one hp (by omega)
    have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h2p
    have h2k : 2 * k = orderOf (2 : ZMod p) := by omega
    exact (dvd_mul_left k 2).trans (h2k ▸ hd)
  have hk209 : 209 ≤ k := by
    by_contra hlt
    have hk207 : k ≤ 207 := by omega
    have hle : p ^ 9 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk9
    have hpow : 2 ^ k ≤ 2 ^ 207 := Nat.pow_le_pow_right (by norm_num) hk207
    have hlo : 8400000 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left hp84 9
    norm_num at hpow hlo
    omega
  by_cases hpz_dvd : p ∣ z
  · obtain ⟨y, rfl⟩ := hpz_dvd
    have hneq10 : p ^ 9 * (p * y) = p ^ 10 * y := by ring
    rw [hneq10] at hfac hdvd
    have hy16 : y % 16 = 2 ∨ y % 16 = 6 := cofactor_mod_sixteen_div hp8 hz16
    have hypos : 0 < y := by omega
    have hy4 : y % 4 = 2 := by omega
    obtain ⟨hw10, hpk10, hpy10⟩ := decic_wieferich_of_dvd hp (by omega) hp8 hy4 hdvd hp_ord4
    have hk_y : k ∣ y - 1 := by
      have hpy : p * y - 1 = (p - 1) * y + (y - 1) := by
        have : 1 ≤ p * y := by nlinarith
        zify [this, show 1 ≤ p by omega, show 1 ≤ y by omega]
        ring
      rw [hpy] at hk_z
      exact (Nat.dvd_add_right (hk_pm1.mul_right y)).1 hk_z
    have hk231 : 231 ≤ k := by
      by_contra hlt
      have hk229 : k ≤ 229 := by omega
      have hle : p ^ 10 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk10
      have hpow : 2 ^ k ≤ 2 ^ 229 := Nat.pow_le_pow_right (by norm_num) hk229
      have hlo : 8400000 ^ 10 ≤ p ^ 10 := Nat.pow_le_pow_left hp84 10
      norm_num at hpow hlo
      omega
    have hy232 : 232 ≤ y := by
      have hy1pos : 0 < y - 1 := by omega
      have hle : k ≤ y - 1 := Nat.le_of_dvd hy1pos hk_y
      omega
    have hfac_dec : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 10 * y →
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
        Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 10 * y) ∧
        ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
          x ^ 10 = (y : ZMod (orderOf (2 : ZMod q) / 2)) := by
      intro q hq hq2 hqn
      obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
      exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp hypos hdvd hq hq2 hqn hqord⟩
    have hy642 : 642 ≤ y :=
      decic_cofactor_ge_642 hp hp84 hy16 hy232 hp_ord4 hk231 hk_y hpk10 hdvd hfac_dec
    have hy998 : 998 ≤ y :=
      decic_cofactor_ge_998 hp hp84 hy16 hy642 hp_ord4 hk231 hk_y hpk10 hdvd hfac_dec
    have hy1318 : 1318 ≤ y :=
      decic_cofactor_ge_1318 hp hp84 hy16 hy998 hp_ord4 hk231 hk_y hpk10 hdvd hfac_dec
    exact h2 y p hp hp84 hp8 hw10 hpk10 hpy10 hy16 hy1318 hk231 hk_y hfac_dec hdvd
  · have hcop_pz : Nat.Coprime p z := (Nat.Prime.coprime_iff_not_dvd hp).2 hpz_dvd
    have hz800 : 800 ≤ z :=
      nonic_cofactor_ge_800 hp hp84 hz16 hz614 hp_ord4 hk209 hk_z hpk9 hdvd hfac
    have hz998 : 998 ≤ z :=
      nonic_cofactor_ge_998 hp hp84 hz16 hz800 hp_ord4 hk209 hk_z hpk9 hdvd hfac
    exact h3 z p hp hp84 hp8 hcop_pz hw9 hpk9 hpz9 hz16 hz998 hk209 hk_z hfac hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
