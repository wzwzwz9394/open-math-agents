import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step
-- mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Structural reduction of the octic super-Wieferich branch
`mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`.

Suppose `n = p ^ 8 * w` divides `2 ^ n + 2`, where `p ≥ 4000000` is a prime with `p % 8 = 3`,
`p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 8 ∣ 2 ^ k + 1` (for `k := orderOf (2 : ZMod p) / 2`),
`p ^ 8 ∣ 2 ^ (w - 1) + 1`, `w % 16 ∈ {2, 6}`, `934 ≤ w`, `177 ≤ k`, `k ∣ w - 1`, and every odd
prime divisor `q ∣ n` satisfies `q % 8 ∈ {1, 3}`, `orderOf (2 : ZMod q) % 4 = 2`,
`Nat.Coprime k_q n`, and `∃ x : ZMod k_q, x ^ 8 = w`.

We prove unconditionally (once `6000000 ≤ p` is separated as the finite check `H1`):
* The octic half-order bound rises from `177 ≤ k` to `181 ≤ k` (since `2 ^ 179 + 1 < 6000000 ^ 8`).
* Combining `w % 16 ∈ {2, 6}`, small prime and order exclusions, non-Wieferich square exclusions,
  coprimality and octic-residue obstructions, and primitive-part exclusions of `w = 934` and
  `w = 946` (using Pocklington/Morrison primality certificates for `Q89_311`, `Q56_933`, `Q80_933`,
  and `Q93_945`) raises the exact-octic cofactor bound unconditionally from `934 ≤ w` to
  `1318 ≤ w`.
* When `p ∣ w`, writing `w = p * z` (so `n = p ^ 9 * z`), `p` lifts to a nonic super-Wieferich
  prime with `p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 9 ∣ 2 ^ k + 1`, `p ^ 9 ∣ 2 ^ (z - 1) + 1`,
  `203 ≤ k`, `k ∣ z - 1`, `z % 16 ∈ {2, 6}`, and the nonic-residue obstruction
  `∃ x : ZMod k_q, x ^ 9 = (z : ZMod k_q)` at every odd prime `q ∣ n`. Combining these with small
  prime, order, square, coprimality, nonic-residue, coprime size splits, and primality certificates
  (`Q70_277`, `Q70_353`, `Q75_501`, `Q131_565`) raises the nonic cofactor bound unconditionally
  from `204 ≤ z` to `614 ≤ z`.

This splits `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `4000000 ≤ p < 6000000` and `p % 8 = 3` satisfies
  `p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: nonic super-Wieferich branch (`p ^ 9 ∣ n`, `6000000 ≤ p`, `203 ≤ k`, `614 ≤ z`).
* `H3`: exact-octic super-Wieferich branch (`Nat.Coprime p w`, `6000000 ≤ p`, `181 ≤ k`, `1318 ≤ w`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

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


/-- Primality certificate chain for the 70-digit factor of `Φ_554(2)` (`k = 277`). -/
private theorem prime_416881 : Nat.Prime 416881 :=
  pocklington_two (n := 416881) (r1 := 193) (e1 := 1) (r2 := 3) (e2 := 3) (a := 2) (fuel := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_408283 : Nat.Prime 408283 :=
  pocklington_one (n := 408283) (r := 9721) (a := 2) (fuel := 20)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_899705878257379 : Nat.Prime 899705878257379 :=
  pocklington_two (n := 899705878257379)
    (r1 := 416881) (e1 := 1) (r2 := 408283) (e2 := 1) (a := 2) (fuel := 51)
    (by norm_num) prime_416881 prime_408283 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_16194705808632822001 : Nat.Prime 16194705808632822001 :=
  pocklington_one (n := 16194705808632822001) (r := 899705878257379) (a := 2) (fuel := 65)
    (by norm_num) prime_899705878257379 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_P31 : Nat.Prime 1604245986354756851948997682991 :=
  pocklington_one (n := 1604245986354756851948997682991)
    (r := 16194705808632822001) (a := 2) (fuel := 102)
    (by norm_num) prime_16194705808632822001 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R61 :
    Nat.Prime 1498334534147365637034212866579536294255395465722849561378133 :=
  morrison_one (n := 1498334534147365637034212866579536294255395465722849561378133)
    (r := 1604245986354756851948997682991) (u := 2) (fuel := 201)
    (by norm_num) (by norm_num) prime_P31 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q70_277 :
    Nat.Prime 3138280009399679017344631051542622769205877134953845128202334345822857 :=
  pocklington_one (n := 3138280009399679017344631051542622769205877134953845128202334345822857)
    (r := 1498334534147365637034212866579536294255395465722849561378133) (a := 3) (fuel := 232)
    (by norm_num) prime_R61 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Primality certificate chain for the 70-digit factor of `Φ_706(2)` (`k = 353`). -/
private theorem prime_184153 : Nat.Prime 184153 :=
  pocklington_one (n := 184153) (r := 7673) (a := 2) (fuel := 19)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_157944377450929 : Nat.Prime 157944377450929 :=
  pocklington_two (n := 157944377450929) (r1 := 184153) (e1 := 1) (r2 := 613) (e2 := 1)
    (a := 2) (fuel := 49)
    (by norm_num) prime_184153 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1498884876567953467267 : Nat.Prime 1498884876567953467267 :=
  pocklington_one (n := 1498884876567953467267) (r := 157944377450929) (a := 2) (fuel := 72)
    (by norm_num) prime_157944377450929 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R29 : Nat.Prime 12256423604472699404539342477 :=
  pocklington_one (n := 12256423604472699404539342477)
    (r := 1498884876567953467267) (a := 2) (fuel := 95)
    (by norm_num) prime_1498884876567953467267 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R41 : Nat.Prime 18846042748478560241290620724064241386669 :=
  morrison_one (n := 18846042748478560241290620724064241386669)
    (r := 12256423604472699404539342477) (u := 2) (fuel := 135)
    (by norm_num) (by norm_num) prime_R29 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q70_353 :
    Nat.Prime 1607818533384485707707842837146335251451162017762519557029955613946641 :=
  pocklington_one (n := 1607818533384485707707842837146335251451162017762519557029955613946641)
    (r := 18846042748478560241290620724064241386669) (a := 3) (fuel := 231)
    (by norm_num) prime_R41 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_25744871 : Nat.Prime 25744871 :=
  morrison_one (n := 25744871) (r := 6581) (u := 10) (fuel := 27)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1398619 : Nat.Prime 1398619 :=
  pocklington_two (n := 1398619) (r1 := 139) (e1 := 1) (r2 := 43) (e2 := 1)
    (a := 2) (fuel := 23)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R28_501 : Nat.Prime 1216443128099306480357114237 :=
  pocklington_two (n := 1216443128099306480357114237) (r1 := 25744871) (e1 := 1) (r2 := 1398619) (e2 := 1)
    (a := 2) (fuel := 92)
    (by norm_num) prime_25744871 prime_1398619 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_203531 : Nat.Prime 203531 :=
  morrison_one (n := 203531) (r := 2423) (u := 3) (fuel := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_5291807 : Nat.Prime 5291807 :=
  pocklington_one (n := 5291807) (r := 203531) (a := 2) (fuel := 25)
    (by norm_num) prime_203531 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_52367722073 : Nat.Prime 52367722073 :=
  pocklington_one (n := 52367722073) (r := 5291807) (a := 2) (fuel := 38)
    (by norm_num) prime_5291807 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_5198873 : Nat.Prime 5198873 :=
  pocklington_two (n := 5198873) (r1 := 127) (e1 := 1) (r2 := 43) (e2 := 1)
    (a := 2) (fuel := 25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R24_501 : Nat.Prime 178666120734165572156251 :=
  pocklington_two (n := 178666120734165572156251) (r1 := 52367722073) (e1 := 1) (r2 := 5198873) (e2 := 1)
    (a := 2) (fuel := 80)
    (by norm_num) prime_52367722073 prime_5198873 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q75_501 : Nat.Prime 151092646351275754169926860141067686815825706612457363611594727781012756281 :=
  pocklington_two (n := 151092646351275754169926860141067686815825706612457363611594727781012756281) (r1 := 1216443128099306480357114237) (e1 := 1) (r2 := 178666120734165572156251) (e2 := 1)
    (a := 3) (fuel := 249)
    (by norm_num) prime_R28_501 prime_R24_501 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)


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

private theorem prime_c_1861649 : Nat.Prime 1861649 :=
  pocklington_two (n := 1861649) (r1 := 379) (e1 := 1) (r2 := 307) (e2 := 1)
    (a := 2) (fuel := 24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_163117 : Nat.Prime 163117 :=
  pocklington_two (n := 163117) (r1 := 197) (e1 := 1) (r2 := 23) (e2 := 1)
    (a := 2) (fuel := 21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_56097545672022823 : Nat.Prime 56097545672022823 :=
  pocklington_two (n := 56097545672022823) (r1 := 1861649) (e1 := 1) (r2 := 163117) (e2 := 1)
    (a := 2) (fuel := 59)
    (by norm_num) prime_c_1861649 prime_c_163117 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_4428491 : Nat.Prime 4428491 :=
  pocklington_two (n := 4428491) (r1 := 317) (e1 := 1) (r2 := 127) (e2 := 1)
    (a := 2) (fuel := 26)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_73039 : Nat.Prime 73039 :=
  pocklington_two (n := 73039) (r1 := 47) (e1 := 1) (r2 := 37) (e2 := 1)
    (a := 2) (fuel := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_c_7505393066473397 : Nat.Prime 7505393066473397 :=
  pocklington_two (n := 7505393066473397) (r1 := 4428491) (e1 := 1) (r2 := 73039) (e2 := 1)
    (a := 2) (fuel := 56)
    (by norm_num) prime_c_4428491 prime_c_73039 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q56_933 : Nat.Prime 12343567541333276505756188308377528186062869621904858161 :=
  pocklington_two (n := 12343567541333276505756188308377528186062869621904858161) (r1 := 56097545672022823) (e1 := 1) (r2 := 7505393066473397) (e2 := 1)
    (a := 3) (fuel := 187)
    (by norm_num) prime_c_56097545672022823 prime_c_7505393066473397 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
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


/-- If `p ≥ 3` is prime and `x : ZMod (p ^ 9)` projects to `1` in `ZMod p`, then `x ^ (p ^ 8) = 1`. -/
private theorem pow_p_eighth_eq_one_mod_ninth {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {x : ZMod (p ^ 9)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 9 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 8) = 1 := by
  have : NeZero (p ^ 9) := ⟨pow_ne_zero 9 hp.ne_zero⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 9 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 9)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 9 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff v p).1 hvp
  have hx_eq : x = 1 + (p : ZMod (p ^ 9)) * (c : ZMod (p ^ 9)) := by
    have ha : x - 1 = (p : ZMod (p ^ 9)) * (c : ZMod (p ^ 9)) := by
      rw [← hv_cast, hc]
      push_cast
      rfl
    linear_combination ha
  obtain ⟨d, hd⟩ := one_add_prime_mul_pow_prime_pow hp hp3 (c : ZMod (p ^ 9)) 8
  have hp9_zero : ((p : ZMod (p ^ 9)) ^ 9) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 9) (p ^ 9)).2 dvd_rfl
  rw [hx_eq, hd, hp9_zero, zero_mul, add_zero]

/-- Nonic super-Wieferich lifting when `n = p ^ 9 * z` divides `2 ^ n + 2`. -/
private theorem nonic_wieferich_of_dvd {z p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp8 : p % 8 = 3)
    (hz4 : z % 4 = 2) (hdvd : p ^ 9 * z ∣ 2 ^ (p ^ 9 * z) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 9 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 9 ∣ 2 ^ (z - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 9) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₉ : (ZMod (p ^ 9))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₉def
  have hu₉ : ((u₉ : ZMod (p ^ 9))) = 2 := by
    rw [hu₉def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 9 * z := by
    have : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p hp.pos
    have : 2 ≤ z := by omega
    nlinarith
  have hM : p ^ 9 ∣ 2 ^ ((p ^ 9 * z - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 9) z).trans hdvd
  have h2nz : (2 : ZMod (p ^ 9)) ^ (p ^ 9 * z - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₉ ▸ u₉.isUnit)
  have hu₉_nz : u₉ ^ (p ^ 9 * z - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₉, h2nz, Units.val_neg, Units.val_one]
  set d₉ := orderOf u₉ with hd₉def
  have hd₉_2nz : d₉ ∣ 2 * (p ^ 9 * z - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₉_nz, neg_one_sq]
  have hd₉_phi : d₉ ∣ p ^ 8 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₉)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 9)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 9 * z - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hnz
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 9 * z - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 9 ≠ 0)).trans (dvd_mul_right (p ^ 9) z)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hnz).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₉_p : Nat.Coprime d₉ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₉_2nz)
  have hd₉_pm1 : d₉ ∣ p - 1 := (hcop_d₉_p.pow_right 8).dvd_of_dvd_mul_left hd₉_phi
  have hu₉_pm1 : u₉ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₉_pm1
  have hexp :
      p ^ 9 * z - 1 =
        (p - 1) * ((p ^ 8 + p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * z) + (z - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ z by omega]
    ring
  have hu₉_z : u₉ ^ (z - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₉_pm1, one_pow, one_mul] at hu₉_nz
    exact hu₉_nz
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₉ : d ∣ d₉ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₉ ^ d₉ : (ZMod (p ^ 9))ˣ) : ZMod (p ^ 9)) = 1 := by
      rw [hd₉def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₉] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 9 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₉_dvd_dp8 : d₉ ∣ d * p ^ 8 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₉, Units.val_one, pow_mul]
    apply pow_p_eighth_eq_one_mod_ninth hp hp3
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₉_dvd_d : d₉ ∣ d := (hcop_d₉_p.pow_right 8).dvd_of_dvd_mul_right hd₉_dvd_dp8
  have hd₉_eq_d : d₉ = d := Nat.dvd_antisymm hd₉_dvd_d hd_dvd_d₉
  have hd₉_2z : d₉ ∣ 2 * (z - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₉_z, neg_one_sq]
  have hk_z : k ∣ z - 1 := by
    rw [hd₉_eq_d, hd2k] at hd₉_2z
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₉_2z
  obtain ⟨q, hq⟩ := hk_z
  have hqodd : Odd q := by
    have hkq : (k * q) % 2 = 1 := by rw [← hq]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkq
    exact Nat.odd_iff.2 hkq
  have hu₉_k : u₉ ^ k = -1 := by
    have hx2 : (u₉ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₉_eq_d, hd₉def, pow_orderOf_eq_one]
    obtain ⟨m, hm⟩ := hqodd
    have hcalc : u₉ ^ (z - 1) = u₉ ^ k := by
      rw [hq, pow_mul, hm, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₉_z]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₉_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₉_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨r, hr⟩ := hk_pm1
  have hrodd : Odd r := by
    have hkr : (k * r) % 2 = 1 := by rw [← hr]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkr
    exact Nat.odd_iff.2 hkr
  have hu₉_half : u₉ ^ ((p - 1) / 2) = -1 := by
    rw [hr, pow_mul, hu₉_k, hrodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₉ ^ e = -1 → p ^ 9 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 9)) ^ e = -1 := by
      have := congrArg (fun z : (ZMod (p ^ 9))ˣ => (z : ZMod (p ^ 9))) he
      simpa [Units.val_pow_eq_pow_val, hu₉] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₉_half, to_dvd _ hu₉_k, to_dvd _ hu₉_z⟩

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


private theorem octic_cofactor_ge_1318 {w p : ℕ} (hp : p.Prime) (hp6M : 6000000 ≤ p)
    (hw16 : w % 16 = 2 ∨ w % 16 = 6) (hwlo : 934 ≤ w)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 181 ≤ orderOf (2 : ZMod p) / 2)
    (hk_w : orderOf (2 : ZMod p) / 2 ∣ w - 1)
    (hpk : p ^ 8 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 8 * w ∣ 2 ^ (p ^ 8 * w) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 8 * w →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 8 * w) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 8 = (w : ZMod (orderOf (2 : ZMod q) / 2))) :
    1318 ≤ w := by
  have hpos : 0 < p ^ 8 * w := by
    have : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p hp.pos
    nlinarith
  have hlo : 6000000 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp6M 8
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 6000000 → Nat.Coprime p q := by
    intro q hq1 hqlt
    refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hdv => ?_
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have hnot5 : ¬ 5 ∣ w := fun h => by
    have h8 := (hfac 5 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot7 : ¬ 7 ∣ w := fun h => by
    have h8 := (hfac 7 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot13 : ¬ 13 ∣ w := fun h => by
    have h8 := (hfac 13 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot23 : ¬ 23 ∣ w := fun h => by
    have h8 := (hfac 23 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).1
    omega
  have hnot9 : ¬ 9 ∣ w := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 8 * w := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot601 : ¬ 601 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 601) (a := 25) (by norm_num) (by decide +kernel)
      (hfac 601 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot193 : ¬ 193 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 193) (b := 24) (by decide +kernel) (by decide +kernel)
      (hfac 193 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot521 : ¬ 521 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 521) (b := 65) (by decide +kernel) (by decide +kernel)
      (hfac 521 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot569 : ¬ 569 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 569) (b := 71) (by decide +kernel) (by decide +kernel)
      (hfac 569 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot577 : ¬ 577 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 577) (b := 36) (by decide +kernel) (by decide +kernel)
      (hfac 577 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot593 : ¬ 593 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 593) (b := 37) (by decide +kernel) (by decide +kernel)
      (hfac 593 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot641 : ¬ 641 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 641) (b := 16) (by decide +kernel) (by decide +kernel)
      (hfac 641 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne934 : w ≠ 934 := by
    intro h934; subst h934
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 311 ∨ k = 933 := by
      obtain ⟨c, hc⟩ := hk_w
      have hc_le : c ≤ 5 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; omega
      · omega
      · left; omega
      · omega
      · omega
    rcases hk_cases with hk311 | hk933
    · rw [hk311] at hpk
      have hfac311 : 2 ^ 311 + 1 = (3 * 64067) * 21705660634091537009057064062426347801694097690583490415257025927428956675122988820368249 := by decide +kernel
      rw [hfac311] at hpk
      have hcop_pre : Nat.Coprime (p ^ 8) (3 * 64067) :=
        ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
          (hcop_lt 64067 (by norm_num) (by norm_num))).pow_left 8
      exact not_pow_dvd_prime (by norm_num) hp prime_Q89_311 (hcop_pre.dvd_of_dvd_mul_left hpk)
    · rw [hk933] at hpk hord_eq
      have hfac933 :
          2 ^ 933 + 1 =
            ((2 ^ 311 + 1) * (3 * 1867 * 121291)) *
              ((194897580917406265505585947535435763750785971 * 12343567541333276505756188308377528186062869621904858161) * 10649176061980030962382889425527125072899339389979575093392630867560594428623617) := by
        decide +kernel
      rw [hfac933] at hpk
      have hcop311 : Nat.Coprime p (2 ^ 311 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 1867 * 121291) :=
        ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
          (hcop_lt 1867 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 121291 (by norm_num) (by norm_num))
      have hcop_pre : Nat.Coprime (p ^ 8) ((2 ^ 311 + 1) * (3 * 1867 * 121291)) :=
        (hcop311.mul_right hcop_sm).pow_left 8
      have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hAB | hQ80
      · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hAB with hA | hQ56
        · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
        · exact not_pow_dvd_prime (by norm_num) hp prime_Q56_933 hQ56
      · exact not_pow_dvd_prime (by norm_num) hp prime_Q80_933 hQ80
  have hne946 : w ≠ 946 := by
    intro h946; subst h946
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 189 ∨ k = 315 ∨ k = 945 := by
      obtain ⟨c, hc⟩ := hk_w
      have hc_le : c ≤ 5 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; right; omega
      · omega
      · right; left; omega
      · omega
      · left; omega
    rcases hk_cases with hk189 | hk315 | hk945
    · rw [hk189] at hpk hord_eq
      have hfac189 : 2 ^ 189 + 1 = (2 ^ 63 + 1) * 85070591730234615856620279821087277057 := by decide +kernel
      rw [hfac189] at hpk
      have hcop63 : Nat.Coprime (p ^ 8) (2 ^ 63 + 1) :=
        (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 8
      have hdvdR := hcop63.dvd_of_dvd_mul_left hpk
      have hle := Nat.le_of_dvd (by norm_num) hdvdR; norm_num at hlo; omega
    · rw [hk315] at hpk hord_eq
      have hfac315 : 2 ^ 315 + 1 = ((2 ^ 105 + 1) * 4398044413953) * 374144597562672735264563610910988956164812628295681 := by decide +kernel
      rw [hfac315] at hpk
      have hcop105 : Nat.Coprime p (2 ^ 105 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop63 : Nat.Coprime p (2 ^ 63 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hc63_dvd : 4398044413953 ∣ 2 ^ 63 + 1 := ⟨2 ^ 21 + 1, by decide +kernel⟩
      have hcop_pre : Nat.Coprime (p ^ 8) ((2 ^ 105 + 1) * 4398044413953) :=
        (hcop105.mul_right (hcop63.coprime_dvd_right hc63_dvd)).pow_left 8
      have hdvdR := hcop_pre.dvd_of_dvd_mul_left hpk
      have hle := Nat.le_of_dvd (by norm_num) hdvdR; norm_num at hlo; omega
    · rw [hk945] at hpk hord_eq
      have hfac945 :
          2 ^ 945 + 1 =
            ((2 ^ 315 + 1) * (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827)) *
              ((2762477550173827192956649073183513981683 * 535027074087349862035936711342201) * 295845677311385927802340822188610962995309865090692754485103015102753461634318886568104825051) := by
        decide +kernel
      rw [hfac945] at hpk
      have hcop315 : Nat.Coprime p (2 ^ 315 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827) :=
        (((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 379 (by norm_num) (by norm_num))).mul_right (hcop_lt 811 (by norm_num) (by norm_num))).mul_right (hcop_lt 15121 (by norm_num) (by norm_num))).mul_right (hcop_lt 69931 (by norm_num) (by norm_num))).mul_right (hcop_lt 87211 (by norm_num) (by norm_num))).mul_right (hcop_lt 119827 (by norm_num) (by norm_num)))
      have hcop_pre : Nat.Coprime (p ^ 8) ((2 ^ 315 + 1) * (3 * 379 * 811 * 15121 * 69931 * 87211 * 119827)) :=
        (hcop315.mul_right hcop_sm).pow_left 8
      have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hAB | hQ93
      · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hAB with hA | hB
        · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
        · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
      · exact not_pow_dvd_prime (by norm_num) hp prime_Q93_945 hQ93
  have hne978 : w ≠ 978 := by
    intro h978; subst h978
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 8 * 978 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 163) / 2) (p ^ 8 * 978) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne982 : w ≠ 982 := by
    intro h982; subst h982
    have hinfo := hfac 491 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 491) / 2 :=
      prime_dvd_half_order (q := 491) (ℓ := 5) (a := 1) (b := 49)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne998 : w ≠ 998 := by
    intro h998; subst h998
    have hinfo := hfac 499 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h83 : 83 ∣ orderOf (2 : ZMod 499) / 2 :=
      prime_dvd_half_order (q := 499) (ℓ := 83) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h83 (by decide +kernel) hinfo.2.2.2
  have hne1046 : w ≠ 1046 := by
    intro h1046; subst h1046
    have hinfo := hfac 523 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 523) / 2 :=
      prime_dvd_half_order (q := 523) (ℓ := 3) (a := 2) (b := 29)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne1074 : w ≠ 1074 := by
    intro h1074; subst h1074
    have hinfo := hfac 179 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h89 : 89 ∣ orderOf (2 : ZMod 179) / 2 :=
      prime_dvd_half_order (q := 179) (ℓ := 89) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h89 (by decide +kernel) hinfo.2.2.2
  have hne1094 : w ≠ 1094 := by
    intro h1094; subst h1094
    have hinfo := hfac 547 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 547) / 2 :=
      prime_dvd_half_order (q := 547) (ℓ := 3) (a := 1) (b := 91)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne1126 : w ≠ 1126 := by
    intro h1126; subst h1126
    have hinfo := hfac 563 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h281 : 281 ∣ orderOf (2 : ZMod 563) / 2 :=
      prime_dvd_half_order (q := 563) (ℓ := 281) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h281 (by decide +kernel) hinfo.2.2.2
  have hne1142 : w ≠ 1142 := by
    intro h1142; subst h1142
    have hinfo := hfac 571 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 571) / 2 :=
      prime_dvd_half_order (q := 571) (ℓ := 3) (a := 1) (b := 95)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne1174 : w ≠ 1174 := by
    intro h1174; subst h1174
    have hinfo := hfac 587 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h293 : 293 ∣ orderOf (2 : ZMod 587) / 2 :=
      prime_dvd_half_order (q := 587) (ℓ := 293) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h293 (by decide +kernel) hinfo.2.2.2
  have hne1234 : w ≠ 1234 := by
    intro h1234; subst h1234
    have hinfo := hfac 617 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h11 : 11 ∣ orderOf (2 : ZMod 617) / 2 :=
      prime_dvd_half_order (q := 617) (ℓ := 11) (a := 1) (b := 28)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h11 (by decide +kernel) hinfo.2.2.2
  have hne1238 : w ≠ 1238 := by
    intro h1238; subst h1238
    have hinfo := hfac 619 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 619) / 2 :=
      prime_dvd_half_order (q := 619) (ℓ := 3) (a := 1) (b := 103)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne1254 : w ≠ 1254 := by
    intro h1254; subst h1254
    have hinfo := hfac 19 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 19) / 2 :=
      prime_dvd_half_order (q := 19) (ℓ := 3) (a := 2) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 8 * 1254 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 19) / 2) (p ^ 8 * 1254) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne1266 : w ≠ 1266 := by
    intro h1266; subst h1266
    have hinfo := hfac 211 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 211) / 2 :=
      prime_dvd_half_order (q := 211) (ℓ := 3) (a := 1) (b := 35)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 8 * 1266 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 211) / 2) (p ^ 8 * 1266) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne1286 : w ≠ 1286 := by
    intro h1286; subst h1286
    have hinfo := hfac 643 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h107 : 107 ∣ orderOf (2 : ZMod 643) / 2 :=
      prime_dvd_half_order (q := 643) (ℓ := 107) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h107 (by decide +kernel) hinfo.2.2.2
  have hne1298 : w ≠ 1298 := by
    intro h1298; subst h1298
    have hinfo := hfac 11 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 11) / 2 :=
      prime_dvd_half_order (q := 11) (ℓ := 5) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  if hlt_0 : w < 1123 then
    have hcases : w = 934 ∨ w = 946 ∨ w = 950 ∨ w = 962 ∨ w = 966 ∨ w = 978 ∨ w = 982 ∨ w = 994 ∨ w = 998 ∨ w = 1010 ∨ w = 1014 ∨ w = 1026 ∨ w = 1030 ∨ w = 1042 ∨ w = 1046 ∨ w = 1058 ∨ w = 1062 ∨ w = 1074 ∨ w = 1078 ∨ w = 1090 ∨ w = 1094 ∨ w = 1106 ∨ w = 1110 ∨ w = 1122 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot23 hnot9 hnot601 hnot17 hnot193 hnot521 hnot569 hnot577 hnot593 hnot641 hne934 hne946 hne978 hne982 hne998 hne1046 hne1074 hne1094 hne1126 hne1142 hne1174 hne1234 hne1238 hne1254 hne1266 hne1286 hne1298
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne934 rfl
    · exact hne946 rfl
    · exact hnot5 (by decide)
    · exact hnot13 (by decide)
    · exact hnot7 (by decide)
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
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hnot17 (by decide)
  else
    have hcases : w = 1126 ∨ w = 1138 ∨ w = 1142 ∨ w = 1154 ∨ w = 1158 ∨ w = 1170 ∨ w = 1174 ∨ w = 1186 ∨ w = 1190 ∨ w = 1202 ∨ w = 1206 ∨ w = 1218 ∨ w = 1222 ∨ w = 1234 ∨ w = 1238 ∨ w = 1250 ∨ w = 1254 ∨ w = 1266 ∨ w = 1270 ∨ w = 1282 ∨ w = 1286 ∨ w = 1298 ∨ w = 1302 ∨ w = 1314 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot23 hnot9 hnot601 hnot17 hnot193 hnot521 hnot569 hnot577 hnot593 hnot641 hne934 hne946 hne978 hne982 hne998 hne1046 hne1074 hne1094 hne1126 hne1142 hne1174 hne1234 hne1238 hne1254 hne1266 hne1286 hne1298
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact hne1254 rfl
    · exact hne1266 rfl
    · exact hnot5 (by decide)
    · exact hnot641 (by decide)
    · exact hne1286 rfl
    · exact hne1298 rfl
    · exact hnot7 (by decide)
    · exact hnot9 (by decide)

private theorem nonic_cofactor_ge_614 {z p : ℕ} (hp : p.Prime) (hp6M : 6000000 ≤ p)
    (hz16 : z % 16 = 2 ∨ z % 16 = 6) (hzlo : 204 ≤ z)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 203 ≤ orderOf (2 : ZMod p) / 2)
    (hk_z : orderOf (2 : ZMod p) / 2 ∣ z - 1)
    (hpk : p ^ 9 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 9 * z ∣ 2 ^ (p ^ 9 * z) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 9 * z →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 9 * z) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 9 = (z : ZMod (orderOf (2 : ZMod q) / 2))) :
    614 ≤ z := by
  have hpos : 0 < p ^ 9 * z := by
    have : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p hp.pos
    nlinarith
  have hlo : 6000000 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left hp6M 9
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 6000000 → Nat.Coprime p q := by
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
  have hnot289 : ¬ 289 ∣ z := fun h => by
    have hsq : 17 ^ 2 ∣ p ^ 9 * z := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot73 : ¬ 73 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot89 : ¬ 89 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot233 : ¬ 233 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 233) (a := 29) (by norm_num) (by decide +kernel)
      (hfac 233 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot41 : ¬ 41 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot193 : ¬ 193 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 193) (b := 24) (by decide +kernel) (by decide +kernel)
      (hfac 193 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot241 : ¬ 241 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 241) (b := 6) (by decide +kernel) (by decide +kernel)
      (hfac 241 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot257 : ¬ 257 ∣ z := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 257) (b := 4) (by decide +kernel) (by decide +kernel)
      (hfac 257 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne214 : z ≠ 214 := by
    intro h214; subst h214
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk213 : k = 213 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk213] at hpk hord_eq
    have hfac213 : 2 ^ 213 + 1 = (2 ^ 71 + 1) * 5575186299632655785381568384920655553888257 := by decide +kernel
    rw [hfac213] at hpk
    have hcop71 : Nat.Coprime (p ^ 9) (2 ^ 71 + 1) :=
      (coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)).pow_left 9
    have hdvdR := hcop71.dvd_of_dvd_mul_left hpk
    have hle := Nat.le_of_dvd (by norm_num) hdvdR; norm_num at hlo; omega
  have hne258 : z ≠ 258 := by
    intro h258; subst h258
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hk257 : k = 257 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk257] at hpk
    have hfac257 : 2 ^ 257 + 1 = 3 * (19295501618796842483821947328899707 * 4000659204579114753312310878847043394855313) := by decide +kernel
    rw [hfac257] at hpk
    have hcop3 : Nat.Coprime (p ^ 9) 3 := (hcop_lt 3 (by norm_num) (by norm_num)).pow_left 9
    have hdvd1 := hcop3.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hB
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
  have hne262 : z ≠ 262 := by
    intro h262; subst h262
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 13) (a := 1) (b := 5)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h13 (by decide +kernel) hinfo.2.2.2
  have hne278 : z ≠ 278 := by
    intro h278; subst h278
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hk277 : k = 277 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk277] at hpk
    have hfac277 : 2 ^ 277 + 1 = 3 * (25792643401363 * 3138280009399679017344631051542622769205877134953845128202334345822857) := by decide +kernel
    rw [hfac277] at hpk
    have hcop3 : Nat.Coprime (p ^ 9) 3 := (hcop_lt 3 (by norm_num) (by norm_num)).pow_left 9
    have hdvd1 := hcop3.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hQ
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · exact not_pow_dvd_prime (by norm_num) hp prime_Q70_277 hQ
  have hne326 : z ≠ 326 := by
    intro h326; subst h326
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk325 : k = 325 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk325] at hpk hord_eq
    have hfac325 :
        2 ^ 325 + 1 =
          ((2 ^ 65 + 1) * (251 * 4051 * 3251 * 5840251)) * (77039701412629997583280096801 * 1245660907214169781926561543788801) := by
      decide +kernel
    rw [hfac325] at hpk
    have hcop65 : Nat.Coprime p (2 ^ 65 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (251 * 4051 * 3251 * 5840251) :=
      (((hcop_lt 251 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 4051 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 3251 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 5840251 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 9) ((2 ^ 65 + 1) * (251 * 4051 * 3251 * 5840251)) :=
      (hcop65.mul_right hcop_sm).pow_left 9
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hB
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
  have hne354 : z ≠ 354 := by
    intro h354; subst h354
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hk353 : k = 353 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk353] at hpk
    have hfac353 : 2 ^ 353 + 1 = 3 * (3803909572078746837295094051706948091 * 1607818533384485707707842837146335251451162017762519557029955613946641) := by decide +kernel
    rw [hfac353] at hpk
    have hcop3 : Nat.Coprime (p ^ 9) 3 := (hcop_lt 3 (by norm_num) (by norm_num)).pow_left 9
    have hdvd1 := hcop3.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hQ
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · exact not_pow_dvd_prime (by norm_num) hp prime_Q70_353 hQ
  have hne358 : z ≠ 358 := by
    intro h358; subst h358
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk357 : k = 357 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 1 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c; omega
    rw [hk357] at hpk hord_eq
    have hfac357 :
        2 ^ 357 + 1 =
          ((2 ^ 119 + 1) * (3 * 307 * 2857 * 5419 * 6529 * 428401)) * 11075231221618592513745760466207434363249588723425331 := by
      decide +kernel
    rw [hfac357] at hpk
    have hcop119 : Nat.Coprime p (2 ^ 119 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 307 * 2857 * 5419 * 6529 * 428401) :=
      (((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 307 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 2857 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 5419 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 6529 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 428401 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 9) ((2 ^ 119 + 1) * (3 * 307 * 2857 * 5419 * 6529 * 428401)) :=
      (hcop119.mul_right hcop_sm).pow_left 9
    have hdvdR := hcop_pre.dvd_of_dvd_mul_left hpk
    have hle := Nat.le_of_dvd (by norm_num) hdvdR; norm_num at hlo; omega
  have hne402 : z ≠ 402 := by
    intro h402; subst h402
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 3) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 9 * 402 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 67) / 2) (p ^ 9 * 402) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne418 : z ≠ 418 := by
    intro h418; subst h418
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk417 : k = 417 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk417] at hpk hord_eq
    have hfac417 :
        2 ^ 417 + 1 =
          ((2 ^ 139 + 1) * (3 * 441187 * 1694689)) * (392856131525846647191238066992041449 * 551151871547616119938126402169604817) := by
      decide +kernel
    rw [hfac417] at hpk
    have hcop139 : Nat.Coprime p (2 ^ 139 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 441187 * 1694689) :=
      ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 441187 (by norm_num) (by norm_num))).mul_right
        (hcop_lt 1694689 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 9) ((2 ^ 139 + 1) * (3 * 441187 * 1694689)) :=
      (hcop139.mul_right hcop_sm).pow_left 9
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hB | hC
    · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
    · have hle := Nat.le_of_dvd (by norm_num) hC; norm_num at hlo; omega
  have hne422 : z ≠ 422 := by
    intro h422; subst h422
    have hinfo := hfac 211 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 211) / 2 :=
      prime_dvd_half_order (q := 211) (ℓ := 7) (a := 1) (b := 15)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  have hne454 : z ≠ 454 := by
    intro h454; subst h454
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk453 : k = 453 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk453] at hpk hord_eq
    have hfac453 :
        2 ^ 453 + 1 = ((2 ^ 151 + 1) * (3 * 907)) * (517254509127776984416317604049096270061751315459 * 5789297444343221862596731102919959957963) := by
      decide +kernel
    rw [hfac453] at hpk
    have hcop151 : Nat.Coprime p (2 ^ 151 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 907) :=
      (hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 907 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 9) ((2 ^ 151 + 1) * (3 * 907)) :=
      (hcop151.mul_right hcop_sm).pow_left 9
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hB
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
  have hne498 : z ≠ 498 := by
    intro h498; subst h498
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk497 : k = 497 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk497] at hpk hord_eq
    have hfac497 :
        2 ^ 497 + 1 =
          ((2 ^ 71 + 1) * 43) *
            ((760732523919354406497458507771 * 8705752060803157813200086999866476019) * 608515182984165249341377295189029256213261956947549818345411) := by
      decide +kernel
    rw [hfac497] at hpk
    have hcop71 : Nat.Coprime p (2 ^ 71 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_pre : Nat.Coprime (p ^ 9) ((2 ^ 71 + 1) * 43) :=
      (hcop71.mul_right (hcop_lt 43 (by norm_num) (by norm_num))).pow_left 9
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hAB | hQ
    · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hAB with hA | hB
      · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
      · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
    · have hle := Nat.le_of_dvd (by norm_num) hQ; norm_num at hlo; omega
  have hne502 : z ≠ 502 := by
    intro h502; subst h502
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk501 : k = 501 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk501] at hpk hord_eq
    have hfac501 :
        2 ^ 501 + 1 =
          ((2 ^ 167 + 1) * (3 * 304609)) * (253461055059360647011 * 151092646351275754169926860141067686815825706612457363611594727781012756281) := by
      decide +kernel
    rw [hfac501] at hpk
    have hcop167 : Nat.Coprime p (2 ^ 167 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (3 * 304609) :=
      (hcop_lt 3 (by norm_num) (by norm_num)).mul_right (hcop_lt 304609 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 9) ((2 ^ 167 + 1) * (3 * 304609)) :=
      (hcop167.mul_right hcop_sm).pow_left 9
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hQ
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · exact not_pow_dvd_prime (by norm_num) hp prime_Q75_501 hQ
  have hne562 : z ≠ 562 := by
    intro h562; subst h562
    have hinfo := hfac 281 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 281) / 2 :=
      prime_dvd_half_order (q := 281) (ℓ := 7) (a := 1) (b := 20)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  have hne566 : z ≠ 566 := by
    intro h566; subst h566
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk565 : k = 565 := by
      obtain ⟨c, hc⟩ := hk_z
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk565] at hpk hord_eq
    have hfac565 :
        2 ^ 565 + 1 = ((2 ^ 113 + 1) * (11 * 19211)) * 55032010963083225277133748781276216891770769029556852777446173842960223493066409672741791064238834027799294487913679490115371458761 := by
      decide +kernel
    rw [hfac565] at hpk
    have hcop113 : Nat.Coprime p (2 ^ 113 + 1) :=
      coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
    have hcop_sm : Nat.Coprime p (11 * 19211) :=
      (hcop_lt 11 (by norm_num) (by norm_num)).mul_right (hcop_lt 19211 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 9) ((2 ^ 113 + 1) * (11 * 19211)) :=
      (hcop113.mul_right hcop_sm).pow_left 9
    exact not_pow_dvd_prime (by norm_num) hp prime_Q131_565 (hcop_pre.dvd_of_dvd_mul_left hpk)
  by_contra hlt
  if hlt_0 : z < 391 then
    have hcases : z = 210 ∨ z = 214 ∨ z = 226 ∨ z = 230 ∨ z = 242 ∨ z = 246 ∨ z = 258 ∨ z = 262 ∨ z = 274 ∨ z = 278 ∨ z = 290 ∨ z = 294 ∨ z = 306 ∨ z = 310 ∨ z = 322 ∨ z = 326 ∨ z = 338 ∨ z = 342 ∨ z = 354 ∨ z = 358 ∨ z = 370 ∨ z = 374 ∨ z = 386 ∨ z = 390 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot73 hnot89 hnot233 hnot17 hnot41 hnot97 hnot113 hnot137 hnot193 hnot241 hnot257 hne214 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot5 (by decide)
    · exact hne214 rfl
    · exact hnot113 (by decide)
    · exact hnot5 (by decide)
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
    · exact hnot5 (by decide)
    · exact hnot17 (by decide)
    · exact hnot193 (by decide)
    · exact hnot5 (by decide)
  else if hlt_1 : z < 583 then
    have hcases : z = 402 ∨ z = 406 ∨ z = 418 ∨ z = 422 ∨ z = 434 ∨ z = 438 ∨ z = 450 ∨ z = 454 ∨ z = 466 ∨ z = 470 ∨ z = 482 ∨ z = 486 ∨ z = 498 ∨ z = 502 ∨ z = 514 ∨ z = 518 ∨ z = 530 ∨ z = 534 ∨ z = 546 ∨ z = 550 ∨ z = 562 ∨ z = 566 ∨ z = 578 ∨ z = 582 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot73 hnot89 hnot233 hnot17 hnot41 hnot97 hnot113 hnot137 hnot193 hnot241 hnot257 hne214 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  else
    have hcases : z = 594 ∨ z = 598 ∨ z = 610 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot289 hnot73 hnot89 hnot233 hnot17 hnot41 hnot97 hnot113 hnot137 hnot193 hnot241 hnot257 hne214 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566
      omega
    rcases hcases with rfl | rfl | rfl
    · exact hnot9 (by decide)
    · exact hnot13 (by decide)
    · exact hnot5 (by decide)

/-- No prime `p` with `4000000 ≤ p < 6000000` and `p % 8 = 3` satisfies
`p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 4000000 ≤ p → p < 6000000 → p % 8 = 3 →
    ¬ p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Nonic super-Wieferich branch (`p ^ 9 ∣ n`, writing `n = p ^ 9 * z`) with `6000000 ≤ p`,
`p % 8 = 3`, `p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 9 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 9 ∣ 2 ^ (z - 1) + 1`, `z % 16 ∈ {2, 6}`, `614 ≤ z`, `203 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ z - 1`, and coprimality + nonic-residue constraints at every odd
prime divisor `q ∣ p ^ 9 * z`. -/
def H2 : Prop :=
  ∀ z p : ℕ, p.Prime → 6000000 ≤ p → p % 8 = 3 →
    p ^ 9 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 9 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 9 ∣ 2 ^ (z - 1) + 1 →
    (z % 16 = 2 ∨ z % 16 = 6) → 614 ≤ z →
    203 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ z - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 9 * z →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 9 * z) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 9 = (z : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 9 * z ∣ 2 ^ (p ^ 9 * z) + 2)

/-- Exact-octic super-Wieferich branch (`p ^ 8 ∥ n`, writing `n = p ^ 8 * w` with
`Nat.Coprime p w`) with `6000000 ≤ p`, `p % 8 = 3`, `p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1`,
`p ^ 8 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, `p ^ 8 ∣ 2 ^ (w - 1) + 1`, `w % 16 ∈ {2, 6}`,
`1318 ≤ w`, `181 ≤ orderOf (2 : ZMod p) / 2`, `orderOf (2 : ZMod p) / 2 ∣ w - 1`, and coprimality +
octic-residue constraints at every odd prime divisor `q ∣ p ^ 8 * w`. -/
def H3 : Prop :=
  ∀ w p : ℕ, p.Prime → 6000000 ≤ p → p % 8 = 3 → Nat.Coprime p w →
    p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 8 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 8 ∣ 2 ^ (w - 1) + 1 →
    (w % 16 = 2 ∨ w % 16 = 6) → 1318 ≤ w →
    181 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ w - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 8 * w →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 8 * w) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 8 = (w : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 8 * w ∣ 2 ^ (p ^ 8 * w) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 w p hp hp4M hp8 hw8 hpk8 hpw8 hw16 hw934 hk177 hk_w hfac hdvd
  have hp6M : 6000000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp4M (by omega) hp8 hw8
  have hp_dvd_n : p ∣ p ^ 8 * w :=
    (dvd_pow_self p (by norm_num : 8 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2.1
  set k := orderOf (2 : ZMod p) / 2 with hkdef
  have hkodd : k % 2 = 1 := by omega
  have hk_pm1 : k ∣ p - 1 := by
    have h2p : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one hp (by omega)
    have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h2p
    have h2k : 2 * k = orderOf (2 : ZMod p) := by omega
    exact (dvd_mul_left k 2).trans (h2k ▸ hd)
  have hk181 : 181 ≤ k := by
    by_contra hlt
    have hk179 : k ≤ 179 := by omega
    have hle : p ^ 8 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk8
    have hpow : 2 ^ k ≤ 2 ^ 179 := Nat.pow_le_pow_right (by norm_num) hk179
    have hlo : 6000000 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp6M 8
    norm_num at hpow hlo
    omega
  by_cases hpw_dvd : p ∣ w
  · obtain ⟨z, rfl⟩ := hpw_dvd
    have hneq9 : p ^ 8 * (p * z) = p ^ 9 * z := by ring
    rw [hneq9] at hfac hdvd
    have hz16 : z % 16 = 2 ∨ z % 16 = 6 := cofactor_mod_sixteen_div hp8 hw16
    have hzpos : 0 < z := by omega
    have hz4 : z % 4 = 2 := by omega
    obtain ⟨hw9, hpk9, hpz9⟩ := nonic_wieferich_of_dvd hp (by omega) hp8 hz4 hdvd hp_ord4
    have hk_z : k ∣ z - 1 := by
      have hpz : p * z - 1 = (p - 1) * z + (z - 1) := by
        have : 1 ≤ p * z := by nlinarith
        zify [this, show 1 ≤ p by omega, show 1 ≤ z by omega]
        ring
      rw [hpz] at hk_w
      exact (Nat.dvd_add_right (hk_pm1.mul_right z)).1 hk_w
    have hk203 : 203 ≤ k := by
      by_contra hlt
      have hk201 : k ≤ 201 := by omega
      have hle : p ^ 9 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk9
      have hpow : 2 ^ k ≤ 2 ^ 201 := Nat.pow_le_pow_right (by norm_num) hk201
      have hlo : 6000000 ^ 9 ≤ p ^ 9 := Nat.pow_le_pow_left hp6M 9
      norm_num at hpow hlo
      omega
    have hz204 : 204 ≤ z := by
      have hz1pos : 0 < z - 1 := by omega
      have hle : k ≤ z - 1 := Nat.le_of_dvd hz1pos hk_z
      omega
    have hfac_non : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 9 * z →
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
        Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 9 * z) ∧
        ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
          x ^ 9 = (z : ZMod (orderOf (2 : ZMod q) / 2)) := by
      intro q hq hq2 hqn
      obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
      exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp hzpos hdvd hq hq2 hqn hqord⟩
    have hz614 : 614 ≤ z :=
      nonic_cofactor_ge_614 hp hp6M hz16 hz204 hp_ord4 hk203 hk_z hpk9 hdvd hfac_non
    exact h2 z p hp hp6M hp8 hw9 hpk9 hpz9 hz16 hz614 hk203 hk_z hfac_non hdvd
  · have hcop_pw : Nat.Coprime p w := (Nat.Prime.coprime_iff_not_dvd hp).2 hpw_dvd
    have hw1318 : 1318 ≤ w :=
      octic_cofactor_ge_1318 hp hp6M hw16 hw934 hp_ord4 hk181 hk_w hpk8 hdvd hfac
    exact h3 w p hp hp6M hp8 hcop_pw hw8 hpk8 hpw8 hw16 hw1318 hk181 hk_w hfac hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
