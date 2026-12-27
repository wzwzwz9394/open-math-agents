import OMAReductions.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step
-- mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2 (MathOverflow 326123 / OEIS A006517)
-- Credit: @bigdegenenergy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
Structural reduction of the septic super-Wieferich branch
`mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2`.

Suppose `n = p ^ 7 * v` divides `2 ^ n + 2`, where `p ≥ 2600000` is a prime with `p % 8 = 3`,
`p ^ 7 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 7 ∣ 2 ^ k + 1` (for `k := orderOf (2 : ZMod p) / 2`),
`p ^ 7 ∣ 2 ^ (v - 1) + 1`, `v % 16 ∈ {2, 6}`, `422 ≤ v`, `151 ≤ k`, `k ∣ v - 1`, and every odd
prime divisor `q ∣ n` satisfies `q % 8 ∈ {1, 3}`, `orderOf (2 : ZMod q) % 4 = 2`,
`Nat.Coprime k_q n`, and `∃ x : ZMod k_q, x ^ 7 = v`.

We prove unconditionally (once `4000000 ≤ p` is separated as the finite check `H1`):
* The septic half-order bound rises from `151 ≤ k` to `155 ≤ k` (since `2 ^ 153 + 1 < 4000000 ^ 7`).
* Combining `v % 16 ∈ {2, 6}`, small prime and order exclusions (`5, 7, 13, 73, 89, 97, 233, 241, 257`),
  non-Wieferich square exclusions (`9 ∤ v`), the septic-residue obstruction at `q = 227` (`v = 454`),
  and primitive-part exclusions of `v = 422, 498, 502, 562, 566` (using Pocklington/Morrison primality
  certificates for `Q107_421`, `Q60_497`, `Q50_167`, `Q75_501`, `Q49_187`, `Q131_565`, plus the coprime
  size split of `Φ_1122(2)`) raises the exact-septic cofactor bound unconditionally from `422 ≤ v` to
  `614 ≤ v`.
* When `p ∣ v`, writing `v = p * w` (so `n = p ^ 8 * w`), `p` lifts to an octic super-Wieferich
  prime with `p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 8 ∣ 2 ^ k + 1`, `p ^ 8 ∣ 2 ^ (w - 1) + 1`,
  `177 ≤ k`, `k ∣ w - 1`, `w % 16 ∈ {2, 6}`, and the octic-residue obstruction
  `∃ x : ZMod k_q, x ^ 8 = (w : ZMod k_q)` at every odd prime `q ∣ n`. Combining these with small
  prime, order, square (`9, 121, 361`), coprimality (`q ∈ {67, 139}`), octic-residue obstructions,
  the size exclusion at `w = 358` (`Q53 < 4000000 ^ 8`), and `prime_Q131_565` at `w = 566` raises
  the octic cofactor bound unconditionally from `178 ≤ w` to `934 ≤ w`.

This splits `mo-326123.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` into:
* `H1`: no prime `p` with `2600000 ≤ p < 4000000` and `p % 8 = 3` satisfies
  `p ^ 7 ∣ 2 ^ ((p - 1) / 2) + 1`.
* `H2`: octic super-Wieferich branch (`p ^ 8 ∣ n`, `4000000 ≤ p`, `177 ≤ k`, `934 ≤ w`).
* `H3`: exact-septic super-Wieferich branch (`Nat.Coprime p v`, `4000000 ≤ p`, `155 ≤ k`, `614 ≤ v`).
-/

namespace OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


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


private theorem prime_24707807 : Nat.Prime 24707807 :=
  pocklington_two (n := 24707807) (r1 := 139) (e1 := 1) (r2 := 61) (e2 := 1)
    (a := 3) (fuel := 27)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_3953249119 : Nat.Prime 3953249119 :=
  morrison_one (n := 3953249119) (r := 24707807) (u := 2) (fuel := 34)
    (by norm_num) (by norm_num) prime_24707807 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_123607299674536891 : Nat.Prime 123607299674536891 :=
  morrison_one (n := 123607299674536891) (r := 3953249119) (u := 2) (fuel := 59)
    (by norm_num) (by norm_num) prime_3953249119 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_R30_187 : Nat.Prime 138456026701851871409652234299 :=
  morrison_one (n := 138456026701851871409652234299) (r := 123607299674536891) (u := 3) (fuel := 99)
    (by norm_num) (by norm_num) prime_123607299674536891 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q49_187 : Nat.Prime 2191165825376888084750157716424579062015865776131 :=
  pocklington_one (n := 2191165825376888084750157716424579062015865776131) (r := 138456026701851871409652234299) (a := 3) (fuel := 163)
    (by norm_num) prime_R30_187 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_19628971 : Nat.Prime 19628971 :=
  morrison_one (n := 19628971) (r := 5647) (u := 2) (fuel := 27)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_2812085643403 : Nat.Prime 2812085643403 :=
  pocklington_one (n := 2812085643403) (r := 19628971) (a := 2) (fuel := 44)
    (by norm_num) prime_19628971 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_11248342573613 : Nat.Prime 11248342573613 :=
  pocklington_one (n := 11248342573613) (r := 2812085643403) (a := 2) (fuel := 46)
    (by norm_num) prime_2812085643403 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R23_167 : Nat.Prime 57912614113275649087721 :=
  pocklington_one (n := 57912614113275649087721) (r := 11248342573613) (a := 3) (fuel := 78)
    (by norm_num) prime_11248342573613 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_623531 : Nat.Prime 623531 :=
  pocklington_one (n := 623531) (r := 2711) (a := 2) (fuel := 22)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_1247063 : Nat.Prime 1247063 :=
  pocklington_one (n := 1247063) (r := 623531) (a := 2) (fuel := 23)
    (by norm_num) prime_623531 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_13455809771 : Nat.Prime 13455809771 :=
  pocklington_one (n := 13455809771) (r := 1247063) (a := 3) (fuel := 36)
    (by norm_num) prime_1247063 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_Q50_167 : Nat.Prime 62357403192785191176690552862561408838653121833643 :=
  pocklington_two (n := 62357403192785191176690552862561408838653121833643) (r1 := 57912614113275649087721) (e1 := 1) (r2 := 13455809771) (e2 := 1)
    (a := 3) (fuel := 168)
    (by norm_num) prime_R23_167 prime_13455809771 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_342679 : Nat.Prime 342679 :=
  pocklington_two (n := 342679) (r1 := 199) (e1 := 1) (r2 := 41) (e2 := 1)
    (a := 2) (fuel := 21)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_27798120479 : Nat.Prime 27798120479 :=
  morrison_one (n := 27798120479) (r := 342679) (u := 16) (fuel := 37)
    (by norm_num) (by norm_num) prime_342679 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_18624661718671598683 : Nat.Prime 18624661718671598683 :=
  pocklington_one (n := 18624661718671598683) (r := 27798120479) (a := 2) (fuel := 67)
    (by norm_num) prime_27798120479 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R26_497 : Nat.Prime 12308070447460688646463183 :=
  morrison_one (n := 12308070447460688646463183) (r := 18624661718671598683) (u := 2) (fuel := 86)
    (by norm_num) (by norm_num) prime_18624661718671598683 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_605249 : Nat.Prime 605249 :=
  pocklington_two (n := 605249) (r1 := 2) (e1 := 6) (r2 := 7) (e2 := 2)
    (a := 3) (fuel := 22)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem prime_1210499 : Nat.Prime 1210499 :=
  pocklington_one (n := 1210499) (r := 605249) (a := 2) (fuel := 23)
    (by norm_num) prime_605249 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_542954800463 : Nat.Prime 542954800463 :=
  pocklington_one (n := 542954800463) (r := 1210499) (a := 2) (fuel := 41)
    (by norm_num) prime_1210499 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_160714620937049 : Nat.Prime 160714620937049 :=
  pocklington_one (n := 160714620937049) (r := 542954800463) (a := 2) (fuel := 50)
    (by norm_num) prime_542954800463 (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem prime_R21_497 : Nat.Prime 158804688381833109683 :=
  morrison_one (n := 158804688381833109683) (r := 160714620937049) (u := 3) (fuel := 70)
    (by norm_num) (by norm_num) prime_160714620937049 (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)
    (by decide +kernel) (by decide +kernel)

private theorem prime_Q60_497 : Nat.Prime 608515182984165249341377295189029256213261956947549818345411 :=
  pocklington_two (n := 608515182984165249341377295189029256213261956947549818345411) (r1 := 12308070447460688646463183) (e1 := 1) (r2 := 158804688381833109683) (e2 := 1)
    (a := 3) (fuel := 201)
    (by norm_num) prime_R26_497 prime_R21_497 (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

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

/-- If `p ≥ 3` is prime and `x : ZMod (p ^ 8)` projects to `1` in `ZMod p`, then `x ^ (p ^ 7) = 1`. -/
private theorem pow_p_seventh_eq_one_mod_eighth {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {x : ZMod (p ^ 8)}
    (hx : ZMod.castHom (dvd_pow_self p (by norm_num : 8 ≠ 0)) (ZMod p) x = 1) :
    x ^ (p ^ 7) = 1 := by
  have : NeZero (p ^ 8) := ⟨pow_ne_zero 8 hp.ne_zero⟩
  have hsub : ZMod.castHom (dvd_pow_self p (by norm_num : 8 ≠ 0)) (ZMod p) (x - 1) = 0 := by
    rw [map_sub, map_one, hx, sub_self]
  set v : ℕ := (x - 1).val with hvdef
  have hv_cast : ((v : ℕ) : ZMod (p ^ 8)) = x - 1 := ZMod.natCast_zmod_val (x - 1)
  have hvp : ((v : ℕ) : ZMod p) = 0 := by
    have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 8 ≠ 0)) (ZMod p)) hv_cast
    simpa [hsub] using h1
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff v p).1 hvp
  have hx_eq : x = 1 + (p : ZMod (p ^ 8)) * (c : ZMod (p ^ 8)) := by
    have ha : x - 1 = (p : ZMod (p ^ 8)) * (c : ZMod (p ^ 8)) := by
      rw [← hv_cast, hc]
      push_cast
      rfl
    linear_combination ha
  obtain ⟨d, hd⟩ := one_add_prime_mul_pow_prime_pow hp hp3 (c : ZMod (p ^ 8)) 7
  have hp8_zero : ((p : ZMod (p ^ 8)) ^ 8) = 0 := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff (p ^ 8) (p ^ 8)).2 dvd_rfl
  rw [hx_eq, hd, hp8_zero, zero_mul, add_zero]

/-- Octic super-Wieferich lifting when `n = p ^ 8 * w` divides `2 ^ n + 2`. -/
private theorem octic_wieferich_of_dvd {w p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp8 : p % 8 = 3)
    (hw4 : w % 4 = 2) (hdvd : p ^ 8 * w ∣ 2 ^ (p ^ 8 * w) + 2)
    (hord4 : orderOf (2 : ZMod p) % 4 = 2) :
    p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1 ∧
      p ^ 8 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 ∧
      p ^ 8 ∣ 2 ^ (w - 1) + 1 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hcop2 : Nat.Coprime 2 (p ^ 8) :=
    Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  set u₈ : (ZMod (p ^ 8))ˣ := ZMod.unitOfCoprime 2 hcop2 with hu₈def
  have hu₈ : ((u₈ : ZMod (p ^ 8))) = 2 := by
    rw [hu₈def, ZMod.coe_unitOfCoprime]
    norm_num
  have hpos : 1 ≤ p ^ 8 * w := by
    have : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p hp.pos
    have : 2 ≤ w := by omega
    nlinarith
  have hM : p ^ 8 ∣ 2 ^ ((p ^ 8 * w - 1) + 1) + 2 := by
    rw [Nat.sub_add_cancel hpos]
    exact (dvd_mul_right (p ^ 8) w).trans hdvd
  have h2nw : (2 : ZMod (p ^ 8)) ^ (p ^ 8 * w - 1) = -1 :=
    OMA.R_mo_326123_R1.two_pow_eq_neg_one hM (hu₈ ▸ u₈.isUnit)
  have hu₈_nw : u₈ ^ (p ^ 8 * w - 1) = -1 := by
    ext
    rw [Units.val_pow_eq_pow_val, hu₈, h2nw, Units.val_neg, Units.val_one]
  set d₈ := orderOf u₈ with hd₈def
  have hd₈_2nw : d₈ ∣ 2 * (p ^ 8 * w - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₈_nw, neg_one_sq]
  have hd₈_phi : d₈ ∣ p ^ 7 * (p - 1) := by
    have h := orderOf_dvd_of_pow_eq_one (ZMod.pow_totient u₈)
    simpa [Nat.totient_prime_pow hp (by norm_num : 0 < 8)] using h
  have hnotp : ¬ p ∣ 2 * (p ^ 8 * w - 1) := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hnw
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2)
    · have hpn : p ∣ (p ^ 8 * w - 1) + 1 := by
        rw [Nat.sub_add_cancel hpos]
        exact (dvd_pow_self p (by norm_num : 8 ≠ 0)).trans (dvd_mul_right (p ^ 8) w)
      have hp1 : p ∣ 1 := (Nat.dvd_add_right hnw).1 hpn
      exact hp.one_lt.ne' (Nat.dvd_one.1 hp1)
  have hcop_d₈_p : Nat.Coprime d₈ p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h
    exact hnotp (h.trans hd₈_2nw)
  have hd₈_pm1 : d₈ ∣ p - 1 := (hcop_d₈_p.pow_right 7).dvd_of_dvd_mul_left hd₈_phi
  have hu₈_pm1 : u₈ ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.1 hd₈_pm1
  have hexp :
      p ^ 8 * w - 1 =
        (p - 1) * ((p ^ 7 + p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * w) + (w - 1) := by
    zify [hpos, show 1 ≤ p by omega, show 1 ≤ w by omega]
    ring
  have hu₈_w : u₈ ^ (w - 1) = -1 := by
    rw [hexp, pow_add, pow_mul, hu₈_pm1, one_pow, one_mul] at hu₈_nw
    exact hu₈_nw
  set d := orderOf (2 : ZMod p) with hddef
  set k := d / 2 with hkdef
  have hd2k : d = 2 * k := by omega
  have hkodd : Odd k := Nat.odd_iff.2 (by omega)
  have hd_dvd_d₈ : d ∣ d₈ := by
    apply orderOf_dvd_of_pow_eq_one
    have h1 : ((u₈ ^ d₈ : (ZMod (p ^ 8))ˣ) : ZMod (p ^ 8)) = 1 := by
      rw [hd₈def, pow_orderOf_eq_one, Units.val_one]
    rw [Units.val_pow_eq_pow_val, hu₈] at h1
    have h2 := congrArg (ZMod.castHom (dvd_pow_self p (by norm_num : 8 ≠ 0)) (ZMod p)) h1
    rw [map_pow, map_ofNat, map_one] at h2
    exact h2
  have hd₈_dvd_dp7 : d₈ ∣ d * p ^ 7 := by
    apply orderOf_dvd_of_pow_eq_one
    ext
    rw [Units.val_pow_eq_pow_val, hu₈, Units.val_one, pow_mul]
    apply pow_p_seventh_eq_one_mod_eighth hp hp3
    rw [map_pow, map_ofNat, hddef, pow_orderOf_eq_one]
  have hd₈_dvd_d : d₈ ∣ d := (hcop_d₈_p.pow_right 7).dvd_of_dvd_mul_right hd₈_dvd_dp7
  have hd₈_eq_d : d₈ = d := Nat.dvd_antisymm hd₈_dvd_d hd_dvd_d₈
  have hd₈_2w : d₈ ∣ 2 * (w - 1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hu₈_w, neg_one_sq]
  have hk_w : k ∣ w - 1 := by
    rw [hd₈_eq_d, hd2k] at hd₈_2w
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd₈_2w
  obtain ⟨q, hq⟩ := hk_w
  have hqodd : Odd q := by
    have hkq : (k * q) % 2 = 1 := by rw [← hq]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkq
    exact Nat.odd_iff.2 hkq
  have hu₈_k : u₈ ^ k = -1 := by
    have hx2 : (u₈ ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, ← hd2k, ← hd₈_eq_d, hd₈def, pow_orderOf_eq_one]
    obtain ⟨m, hm⟩ := hqodd
    have hcalc : u₈ ^ (w - 1) = u₈ ^ k := by
      rw [hq, pow_mul, hm, pow_add, pow_mul, hx2, one_pow, one_mul, pow_one]
    rw [← hcalc, hu₈_w]
  have hk_pm1 : k ∣ (p - 1) / 2 := by
    have h1 : 2 * k ∣ 2 * ((p - 1) / 2) := by
      rw [← hd2k, ← hd₈_eq_d, show 2 * ((p - 1) / 2) = p - 1 by omega]
      exact hd₈_pm1
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1
  obtain ⟨r, hr⟩ := hk_pm1
  have hrodd : Odd r := by
    have hkr : (k * r) % 2 = 1 := by rw [← hr]; omega
    have hk1 : k % 2 = 1 := Nat.odd_iff.1 hkodd
    rw [Nat.mul_mod, hk1, one_mul, Nat.mod_mod] at hkr
    exact Nat.odd_iff.2 hkr
  have hu₈_half : u₈ ^ ((p - 1) / 2) = -1 := by
    rw [hr, pow_mul, hu₈_k, hrodd.neg_one_pow]
  have to_dvd : ∀ e : ℕ, u₈ ^ e = -1 → p ^ 8 ∣ 2 ^ e + 1 := by
    intro e he
    have h2e : (2 : ZMod (p ^ 8)) ^ e = -1 := by
      have := congrArg (fun z : (ZMod (p ^ 8))ˣ => (z : ZMod (p ^ 8))) he
      simpa [Units.val_pow_eq_pow_val, hu₈] using this
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2e]
    ring
  exact ⟨to_dvd _ hu₈_half, to_dvd _ hu₈_k, to_dvd _ hu₈_w⟩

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


private theorem septic_cofactor_ge_614 {v p : ℕ} (hp : p.Prime) (hp4M : 4000000 ≤ p)
    (hv16 : v % 16 = 2 ∨ v % 16 = 6) (hvlo : 422 ≤ v)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 155 ≤ orderOf (2 : ZMod p) / 2)
    (hk_v : orderOf (2 : ZMod p) / 2 ∣ v - 1)
    (hpk : p ^ 7 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 7 * v ∣ 2 ^ (p ^ 7 * v) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 7 * v →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 7 * v) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 7 = (v : ZMod (orderOf (2 : ZMod q) / 2))) :
    614 ≤ v := by
  have hpos : 0 < p ^ 7 * v := by
    have : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p hp.pos
    nlinarith
  have hlo : 4000000 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp4M 7
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 4000000 → Nat.Coprime p q := by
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
    have hsq : 3 ^ 2 ∣ p ^ 7 * v := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot73 : ¬ 73 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot89 : ¬ 89 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot233 : ¬ 233 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 233) (a := 29) (by norm_num) (by decide +kernel)
      (hfac 233 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot241 : ¬ 241 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 241) (b := 6) (by decide +kernel) (by decide +kernel)
      (hfac 241 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot257 : ¬ 257 ∣ v := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 257) (b := 4) (by decide +kernel) (by decide +kernel)
      (hfac 257 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne422 : v ≠ 422 := by
    intro h422; subst h422
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hk421 : k = 421 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
    rw [hk421] at hpk
    have hfac421 :
        2 ^ 421 + 1 = (3 * 4211) * (32983076027612611 * 12996623037294014057591212988182028173802393910829199191218499846140826287303581583005154159743906016002531) := by
      decide +kernel
    rw [hfac421] at hpk
    have hcop_pre : Nat.Coprime (p ^ 7) (3 * 4211) :=
      ((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 4211 (by norm_num) (by norm_num))).pow_left 7
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hQ
    · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
    · exact not_pow_dvd_prime (by norm_num) hp prime_Q107_421 hQ
  have hne454 : v ≠ 454 := by
    intro h454; subst h454
    have hinfo := hfac 227 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h113 : 113 ∣ orderOf (2 : ZMod 227) / 2 :=
      prime_dvd_half_order (q := 227) (ℓ := 113) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h113 (by decide +kernel) hinfo.2.2.2
  have hne498 : v ≠ 498 := by
    intro h498; subst h498
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk497 : k = 497 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 3 := by nlinarith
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
    have hcop_pre : Nat.Coprime (p ^ 7) ((2 ^ 71 + 1) * 43) :=
      (hcop71.mul_right (hcop_lt 43 (by norm_num) (by norm_num))).pow_left 7
    have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
    rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hAB | hQ
    · rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hAB with hA | hB
      · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
      · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
    · exact not_pow_dvd_prime (by norm_num) hp prime_Q60_497 hQ
  have hne502 : v ≠ 502 := by
    intro h502; subst h502
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 167 ∨ k = 501 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 3 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; omega
      · omega
      · left; omega
    rcases hk_cases with hk167 | hk501
    · rw [hk167] at hpk
      have hfac167 : 2 ^ 167 + 1 = 3 * 62357403192785191176690552862561408838653121833643 := by decide +kernel
      rw [hfac167] at hpk
      have hcop3 : Nat.Coprime (p ^ 7) 3 := (hcop_lt 3 (by norm_num) (by norm_num)).pow_left 7
      exact not_pow_dvd_prime (by norm_num) hp prime_Q50_167 (hcop3.dvd_of_dvd_mul_left hpk)
    · rw [hk501] at hpk hord_eq
      have hfac501 :
          2 ^ 501 + 1 =
            ((2 ^ 167 + 1) * (3 * 304609)) * (253461055059360647011 * 151092646351275754169926860141067686815825706612457363611594727781012756281) := by
        decide +kernel
      rw [hfac501] at hpk
      have hcop167 : Nat.Coprime p (2 ^ 167 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 304609) :=
        (hcop_lt 3 (by norm_num) (by norm_num)).mul_right
          (hcop_lt 304609 (by norm_num) (by norm_num))
      have hcop_pre : Nat.Coprime (p ^ 7) ((2 ^ 167 + 1) * (3 * 304609)) :=
        (hcop167.mul_right hcop_sm).pow_left 7
      have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hQ
      · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
      · exact not_pow_dvd_prime (by norm_num) hp prime_Q75_501 hQ
  have hne562 : v ≠ 562 := by
    intro h562; subst h562
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk_cases : k = 187 ∨ k = 561 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 3 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c
      · right; omega
      · omega
      · left; omega
    rcases hk_cases with hk187 | hk561
    · rw [hk187] at hpk hord_eq
      have hfac187 : 2 ^ 187 + 1 = ((2 ^ 17 + 1) * 683) * 2191165825376888084750157716424579062015865776131 := by decide +kernel
      rw [hfac187] at hpk
      have hcop17 : Nat.Coprime p (2 ^ 17 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_pre : Nat.Coprime (p ^ 7) ((2 ^ 17 + 1) * 683) :=
        (hcop17.mul_right (hcop_lt 683 (by norm_num) (by norm_num))).pow_left 7
      exact not_pow_dvd_prime (by norm_num) hp prime_Q49_187 (hcop_pre.dvd_of_dvd_mul_left hpk)
    · rw [hk561] at hpk hord_eq
      have hfac561 :
          2 ^ 561 + 1 =
            ((2 ^ 187 + 1) * (3 * 67 * 307 * 1123 * 2857 * 6529 * 20857 * 314161)) *
              (315329403051396015143277251966536355249059 * 14407170630221060156595686931380920555127810203) := by
        decide +kernel
      rw [hfac561] at hpk
      have hcop187 : Nat.Coprime p (2 ^ 187 + 1) :=
        coprime_two_pow_add_one_of_lt_half_order hp hord_eq (by norm_num) (by norm_num)
      have hcop_sm : Nat.Coprime p (3 * 67 * 307 * 1123 * 2857 * 6529 * 20857 * 314161) :=
        (((((((hcop_lt 3 (by norm_num) (by norm_num)).mul_right
          (hcop_lt 67 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 307 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 1123 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 2857 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 6529 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 20857 (by norm_num) (by norm_num))).mul_right
          (hcop_lt 314161 (by norm_num) (by norm_num))
      have hcop_pre :
          Nat.Coprime (p ^ 7)
            ((2 ^ 187 + 1) * (3 * 67 * 307 * 1123 * 2857 * 6529 * 20857 * 314161)) :=
        (hcop187.mul_right hcop_sm).pow_left 7
      have hdvd1 := hcop_pre.dvd_of_dvd_mul_left hpk
      rcases prime_pow_dvd_mul_coprime hp (by decide +kernel) hdvd1 with hA | hB
      · have hle := Nat.le_of_dvd (by norm_num) hA; norm_num at hlo; omega
      · have hle := Nat.le_of_dvd (by norm_num) hB; norm_num at hlo; omega
  have hne566 : v ≠ 566 := by
    intro h566; subst h566
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk565 : k = 565 := by
      obtain ⟨c, hc⟩ := hk_v
      have hc_le : c ≤ 3 := by nlinarith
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
      (hcop_lt 11 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 19211 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 7) ((2 ^ 113 + 1) * (11 * 19211)) :=
      (hcop113.mul_right hcop_sm).pow_left 7
    exact not_pow_dvd_prime (by norm_num) hp prime_Q131_565 (hcop_pre.dvd_of_dvd_mul_left hpk)
  by_contra hlt
  have hcases : v = 422 ∨ v = 434 ∨ v = 438 ∨ v = 450 ∨ v = 454 ∨ v = 466 ∨ v = 470 ∨ v = 482 ∨ v = 486 ∨ v = 498 ∨ v = 502 ∨ v = 514 ∨ v = 518 ∨ v = 530 ∨ v = 534 ∨ v = 546 ∨ v = 550 ∨ v = 562 ∨ v = 566 ∨ v = 578 ∨ v = 582 ∨ v = 594 ∨ v = 598 ∨ v = 610 := by
    clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot73 hnot89 hnot233 hnot17 hnot97 hnot241 hnot257 hne422 hne454 hne498 hne502 hne562 hne566
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact hnot17 (by decide)
  · exact hnot97 (by decide)
  · exact hnot9 (by decide)
  · exact hnot13 (by decide)
  · exact hnot5 (by decide)

private theorem octic_cofactor_ge_934 {w p : ℕ} (hp : p.Prime) (hp4M : 4000000 ≤ p)
    (hw16 : w % 16 = 2 ∨ w % 16 = 6) (hwlo : 178 ≤ w)
    (hord_p : orderOf (2 : ZMod p) % 4 = 2)
    (hklo : 177 ≤ orderOf (2 : ZMod p) / 2)
    (hk_w : orderOf (2 : ZMod p) / 2 ∣ w - 1)
    (hpk : p ^ 8 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1)
    (hdvd : p ^ 8 * w ∣ 2 ^ (p ^ 8 * w) + 2)
    (hfac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 8 * w →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 8 * w) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 8 = (w : ZMod (orderOf (2 : ZMod q) / 2))) :
    934 ≤ w := by
  have hpos : 0 < p ^ 8 * w := by
    have : 1 ≤ p ^ 8 := Nat.one_le_pow 8 p hp.pos
    nlinarith
  have hlo : 4000000 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp4M 8
  have hcop_lt : ∀ q : ℕ, 1 ≤ q → q < 4000000 → Nat.Coprime p q := by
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
  have hnot9 : ¬ 9 ∣ w := fun h => by
    have hsq : 3 ^ 2 ∣ p ^ 8 * w := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot121 : ¬ 121 ∣ w := fun h => by
    have hsq : 11 ^ 2 ∣ p ^ 8 * w := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot361 : ¬ 361 ∣ w := fun h => by
    have hsq : 19 ^ 2 ∣ p ^ 8 * w := dvd_mul_of_dvd_right (by simpa using h) _
    have hw := OMA.R_mo_326123_R1.wieferich_of_sq_dvd hpos hdvd (by norm_num) (by norm_num) hsq
    norm_num at hw
  have hnot73 : ¬ 73 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 73) (a := 9) (by norm_num) (by decide +kernel)
      (hfac 73 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot89 : ¬ 89 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 89) (a := 11) (by norm_num) (by decide +kernel)
      (hfac 89 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot233 : ¬ 233 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 233) (a := 29) (by norm_num) (by decide +kernel)
      (hfac 233 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot337 : ¬ 337 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_odd (q := 337) (a := 21) (by norm_num) (by decide +kernel)
      (hfac 337 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot17 : ¬ 17 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 17) (b := 2) (by decide +kernel) (by decide +kernel)
      (hfac 17 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot41 : ¬ 41 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 41) (b := 5) (by decide +kernel) (by decide +kernel)
      (hfac 41 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot97 : ¬ 97 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 97) (b := 12) (by decide +kernel) (by decide +kernel)
      (hfac 97 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot113 : ¬ 113 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 113) (b := 7) (by decide +kernel) (by decide +kernel)
      (hfac 113 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot137 : ¬ 137 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 137) (b := 17) (by decide +kernel) (by decide +kernel)
      (hfac 137 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot193 : ¬ 193 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 193) (b := 24) (by decide +kernel) (by decide +kernel)
      (hfac 193 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot241 : ¬ 241 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 241) (b := 6) (by decide +kernel) (by decide +kernel)
      (hfac 241 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot257 : ¬ 257 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 257) (b := 4) (by decide +kernel) (by decide +kernel)
      (hfac 257 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot313 : ¬ 313 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 313) (b := 39) (by decide +kernel) (by decide +kernel)
      (hfac 313 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot353 : ¬ 353 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 353) (b := 22) (by decide +kernel) (by decide +kernel)
      (hfac 353 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot401 : ¬ 401 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 401) (b := 50) (by decide +kernel) (by decide +kernel)
      (hfac 401 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot409 : ¬ 409 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 409) (b := 51) (by decide +kernel) (by decide +kernel)
      (hfac 409 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot433 : ¬ 433 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 433) (b := 18) (by decide +kernel) (by decide +kernel)
      (hfac 433 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot449 : ¬ 449 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 449) (b := 56) (by decide +kernel) (by decide +kernel)
      (hfac 449 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hnot457 : ¬ 457 ∣ w := fun h =>
    order_mod_four_ne_two_of_pow_even (q := 457) (b := 19) (by decide +kernel) (by decide +kernel)
      (hfac 457 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right h _)).2.1
  have hne214 : w ≠ 214 := by
    intro h214; subst h214
    have hinfo := hfac 107 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h53 : 53 ∣ orderOf (2 : ZMod 107) / 2 :=
      prime_dvd_half_order (q := 107) (ℓ := 53) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h53 (by decide +kernel) hinfo.2.2.2
  have hne258 : w ≠ 258 := by
    intro h258; subst h258
    have hinfo := hfac 43 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h7 : 7 ∣ orderOf (2 : ZMod 43) / 2 :=
      prime_dvd_half_order (q := 43) (ℓ := 7) (a := 1) (b := 3)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h7 (by decide +kernel) hinfo.2.2.2
  have hne262 : w ≠ 262 := by
    intro h262; subst h262
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 5) (a := 1) (b := 13)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne278 : w ≠ 278 := by
    intro h278; subst h278
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 3) (a := 1) (b := 23)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne326 : w ≠ 326 := by
    intro h326; subst h326
    have hinfo := hfac 163 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 163) / 2 :=
      prime_dvd_half_order (q := 163) (ℓ := 3) (a := 4) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne354 : w ≠ 354 := by
    intro h354; subst h354
    have hinfo := hfac 59 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h29 : 29 ∣ orderOf (2 : ZMod 59) / 2 :=
      prime_dvd_half_order (q := 59) (ℓ := 29) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h29 (by decide +kernel) hinfo.2.2.2
  have hne358 : w ≠ 358 := by
    intro h358; subst h358
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk357 : k = 357 := by
      obtain ⟨c, hc⟩ := hk_w
      have hc_le : c ≤ 2 := by nlinarith
      have hc_pos : 1 ≤ c := by nlinarith
      interval_cases c <;> omega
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
    have hcop_pre : Nat.Coprime (p ^ 8) ((2 ^ 119 + 1) * (3 * 307 * 2857 * 5419 * 6529 * 428401)) :=
      (hcop119.mul_right hcop_sm).pow_left 8
    have hdvdQ := hcop_pre.dvd_of_dvd_mul_left hpk
    have hle := Nat.le_of_dvd (by norm_num) hdvdQ
    norm_num at hlo
    omega
  have hne402 : w ≠ 402 := by
    intro h402; subst h402
    have hinfo := hfac 67 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 67) / 2 :=
      prime_dvd_half_order (q := 67) (ℓ := 3) (a := 1) (b := 11)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 8 * 402 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 67) / 2) (p ^ 8 * 402) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne418 : w ≠ 418 := by
    intro h418; subst h418
    have hinfo := hfac 11 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 11) / 2 :=
      prime_dvd_half_order (q := 11) (ℓ := 5) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne422 : w ≠ 422 := by
    intro h422; subst h422
    have hinfo := hfac 211 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 211) / 2 :=
      prime_dvd_half_order (q := 211) (ℓ := 3) (a := 1) (b := 35)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne454 : w ≠ 454 := by
    intro h454; subst h454
    have hinfo := hfac 227 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h113 : 113 ∣ orderOf (2 : ZMod 227) / 2 :=
      prime_dvd_half_order (q := 227) (ℓ := 113) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h113 (by decide +kernel) hinfo.2.2.2
  have hne498 : w ≠ 498 := by
    intro h498; subst h498
    have hinfo := hfac 83 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h41 : 41 ∣ orderOf (2 : ZMod 83) / 2 :=
      prime_dvd_half_order (q := 83) (ℓ := 41) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h41 (by decide +kernel) hinfo.2.2.2
  have hne502 : w ≠ 502 := by
    intro h502; subst h502
    have hinfo := hfac 251 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 251) / 2 :=
      prime_dvd_half_order (q := 251) (ℓ := 5) (a := 3) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne562 : w ≠ 562 := by
    intro h562; subst h562
    have hinfo := hfac 281 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h5 : 5 ∣ orderOf (2 : ZMod 281) / 2 :=
      prime_dvd_half_order (q := 281) (ℓ := 5) (a := 1) (b := 28)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h5 (by decide +kernel) hinfo.2.2.2
  have hne566 : w ≠ 566 := by
    intro h566; subst h566
    set k := orderOf (2 : ZMod p) / 2 with hkdef
    have hord_eq : orderOf (2 : ZMod p) = 2 * k := by omega
    have hk565 : k = 565 := by
      obtain ⟨c, hc⟩ := hk_w
      have hc_le : c ≤ 3 := by nlinarith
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
      (hcop_lt 11 (by norm_num) (by norm_num)).mul_right
        (hcop_lt 19211 (by norm_num) (by norm_num))
    have hcop_pre : Nat.Coprime (p ^ 8) ((2 ^ 113 + 1) * (11 * 19211)) :=
      (hcop113.mul_right hcop_sm).pow_left 8
    exact not_pow_dvd_prime (by norm_num) hp prime_Q131_565 (hcop_pre.dvd_of_dvd_mul_left hpk)
  have hne614 : w ≠ 614 := by
    intro h614; subst h614
    have hinfo := hfac 307 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 307) / 2 :=
      prime_dvd_half_order (q := 307) (ℓ := 3) (a := 2) (b := 17)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne642 : w ≠ 642 := by
    intro h642; subst h642
    have hinfo := hfac 107 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h53 : 53 ∣ orderOf (2 : ZMod 107) / 2 :=
      prime_dvd_half_order (q := 107) (ℓ := 53) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h53 (by decide +kernel) hinfo.2.2.2
  have hne662 : w ≠ 662 := by
    intro h662; subst h662
    have hinfo := hfac 331 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 331) / 2 :=
      prime_dvd_half_order (q := 331) (ℓ := 3) (a := 1) (b := 55)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne694 : w ≠ 694 := by
    intro h694; subst h694
    have hinfo := hfac 347 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h173 : 173 ∣ orderOf (2 : ZMod 347) / 2 :=
      prime_dvd_half_order (q := 347) (ℓ := 173) (a := 1) (b := 1)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h173 (by decide +kernel) hinfo.2.2.2
  have hne758 : w ≠ 758 := by
    intro h758; subst h758
    have hinfo := hfac 379 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 379) / 2 :=
      prime_dvd_half_order (q := 379) (ℓ := 3) (a := 3) (b := 7)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h3 (by decide +kernel) hinfo.2.2.2
  have hne786 : w ≠ 786 := by
    intro h786; subst h786
    have hinfo := hfac 131 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 131) / 2 :=
      prime_dvd_half_order (q := 131) (ℓ := 13) (a := 1) (b := 5)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h13 (by decide +kernel) hinfo.2.2.2
  have hne834 : w ≠ 834 := by
    intro h834; subst h834
    have hinfo := hfac 139 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h3 : 3 ∣ orderOf (2 : ZMod 139) / 2 :=
      prime_dvd_half_order (q := 139) (ℓ := 3) (a := 1) (b := 23)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    have h3n : 3 ∣ p ^ 8 * 834 := dvd_mul_of_dvd_right (by norm_num) _
    have hg : 3 ∣ Nat.gcd (orderOf (2 : ZMod 139) / 2) (p ^ 8 * 834) := Nat.dvd_gcd h3 h3n
    rw [hinfo.2.2.1.gcd_eq_one] at hg
    norm_num at hg
  have hne838 : w ≠ 838 := by
    intro h838; subst h838
    have hinfo := hfac 419 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h11 : 11 ∣ orderOf (2 : ZMod 419) / 2 :=
      prime_dvd_half_order (q := 419) (ℓ := 11) (a := 1) (b := 19)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h11 (by decide +kernel) hinfo.2.2.2
  have hne886 : w ≠ 886 := by
    intro h886; subst h886
    have hinfo := hfac 443 (by norm_num) (by norm_num) (dvd_mul_of_dvd_right (by norm_num) _)
    have h13 : 13 ∣ orderOf (2 : ZMod 443) / 2 :=
      prime_dvd_half_order (q := 443) (ℓ := 13) (a := 1) (b := 17)
        (by norm_num) hinfo.2.1 (two_pow_pred_eq_one (by norm_num) (by norm_num))
        (by decide +kernel)
    exact not_pow_of_mod_dvd h13 (by decide +kernel) hinfo.2.2.2
  by_contra hlt
  if hlt_0 : w < 359 then
    have hcases : w = 178 ∨ w = 182 ∨ w = 194 ∨ w = 198 ∨ w = 210 ∨ w = 214 ∨ w = 226 ∨ w = 230 ∨ w = 242 ∨ w = 246 ∨ w = 258 ∨ w = 262 ∨ w = 274 ∨ w = 278 ∨ w = 290 ∨ w = 294 ∨ w = 306 ∨ w = 310 ∨ w = 322 ∨ w = 326 ∨ w = 338 ∨ w = 342 ∨ w = 354 ∨ w = 358 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot73 hnot89 hnot233 hnot337 hnot17 hnot41 hnot97 hnot113 hnot137 hnot193 hnot241 hnot257 hnot313 hnot353 hnot401 hnot409 hnot433 hnot449 hnot457 hne214 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566 hne614 hne642 hne662 hne694 hne758 hne786 hne834 hne838 hne886
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot89 (by decide)
    · exact hnot7 (by decide)
    · exact hnot97 (by decide)
    · exact hnot9 (by decide)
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
    · exact hnot17 (by decide)
    · exact hnot5 (by decide)
    · exact hnot7 (by decide)
    · exact hne326 rfl
    · exact hnot13 (by decide)
    · exact hnot9 (by decide)
    · exact hne354 rfl
    · exact hne358 rfl
  else if hlt_1 : w < 551 then
    have hcases : w = 370 ∨ w = 374 ∨ w = 386 ∨ w = 390 ∨ w = 402 ∨ w = 406 ∨ w = 418 ∨ w = 422 ∨ w = 434 ∨ w = 438 ∨ w = 450 ∨ w = 454 ∨ w = 466 ∨ w = 470 ∨ w = 482 ∨ w = 486 ∨ w = 498 ∨ w = 502 ∨ w = 514 ∨ w = 518 ∨ w = 530 ∨ w = 534 ∨ w = 546 ∨ w = 550 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot73 hnot89 hnot233 hnot337 hnot17 hnot41 hnot97 hnot113 hnot137 hnot193 hnot241 hnot257 hnot313 hnot353 hnot401 hnot409 hnot433 hnot449 hnot457 hne214 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566 hne614 hne642 hne662 hne694 hne758 hne786 hne834 hne838 hne886
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · exact hne498 rfl
    · exact hne502 rfl
    · exact hnot257 (by decide)
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
    · exact hnot89 (by decide)
    · exact hnot7 (by decide)
    · exact hnot5 (by decide)
  else if hlt_2 : w < 743 then
    have hcases : w = 562 ∨ w = 566 ∨ w = 578 ∨ w = 582 ∨ w = 594 ∨ w = 598 ∨ w = 610 ∨ w = 614 ∨ w = 626 ∨ w = 630 ∨ w = 642 ∨ w = 646 ∨ w = 658 ∨ w = 662 ∨ w = 674 ∨ w = 678 ∨ w = 690 ∨ w = 694 ∨ w = 706 ∨ w = 710 ∨ w = 722 ∨ w = 726 ∨ w = 738 ∨ w = 742 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot73 hnot89 hnot233 hnot337 hnot17 hnot41 hnot97 hnot113 hnot137 hnot193 hnot241 hnot257 hnot313 hnot353 hnot401 hnot409 hnot433 hnot449 hnot457 hne214 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566 hne614 hne642 hne662 hne694 hne758 hne786 hne834 hne838 hne886
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne562 rfl
    · exact hne566 rfl
    · exact hnot17 (by decide)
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
    · exact hne694 rfl
    · exact hnot353 (by decide)
    · exact hnot5 (by decide)
    · exact hnot361 (by decide)
    · exact hnot121 (by decide)
    · exact hnot41 (by decide)
    · exact hnot7 (by decide)
  else
    have hcases : w = 754 ∨ w = 758 ∨ w = 770 ∨ w = 774 ∨ w = 786 ∨ w = 790 ∨ w = 802 ∨ w = 806 ∨ w = 818 ∨ w = 822 ∨ w = 834 ∨ w = 838 ∨ w = 850 ∨ w = 854 ∨ w = 866 ∨ w = 870 ∨ w = 882 ∨ w = 886 ∨ w = 898 ∨ w = 902 ∨ w = 914 ∨ w = 918 ∨ w = 930 := by
      clear hpos hlo hcop_lt hnot5 hnot7 hnot13 hnot9 hnot121 hnot361 hnot73 hnot89 hnot233 hnot337 hnot17 hnot41 hnot97 hnot113 hnot137 hnot193 hnot241 hnot257 hnot313 hnot353 hnot401 hnot409 hnot433 hnot449 hnot457 hne214 hne258 hne262 hne278 hne326 hne354 hne358 hne402 hne418 hne422 hne454 hne498 hne502 hne562 hne566 hne614 hne642 hne662 hne694 hne758 hne786 hne834 hne838 hne886
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnot13 (by decide)
    · exact hne758 rfl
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
    · exact hnot449 (by decide)
    · exact hnot41 (by decide)
    · exact hnot457 (by decide)
    · exact hnot17 (by decide)
    · exact hnot5 (by decide)

/-- No prime `p` with `2600000 ≤ p < 4000000` and `p % 8 = 3` satisfies
`p ^ 7 ∣ 2 ^ ((p - 1) / 2) + 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2600000 ≤ p → p < 4000000 → p % 8 = 3 →
    ¬ p ^ 7 ∣ 2 ^ ((p - 1) / 2) + 1

/-- Octic super-Wieferich branch (`p ^ 8 ∣ n`, writing `n = p ^ 8 * w`) with `4000000 ≤ p`,
`p % 8 = 3`, `p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1`, `p ^ 8 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`,
`p ^ 8 ∣ 2 ^ (w - 1) + 1`, `w % 16 ∈ {2, 6}`, `934 ≤ w`, `177 ≤ orderOf (2 : ZMod p) / 2`,
`orderOf (2 : ZMod p) / 2 ∣ w - 1`, and coprimality + octic-residue constraints at every odd
prime divisor `q ∣ p ^ 8 * w`. -/
def H2 : Prop :=
  ∀ w p : ℕ, p.Prime → 4000000 ≤ p → p % 8 = 3 →
    p ^ 8 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 8 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 8 ∣ 2 ^ (w - 1) + 1 →
    (w % 16 = 2 ∨ w % 16 = 6) → 934 ≤ w →
    177 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ w - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 8 * w →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 8 * w) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 8 = (w : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 8 * w ∣ 2 ^ (p ^ 8 * w) + 2)

/-- Exact-septic super-Wieferich branch (`p ^ 7 ∥ n`, writing `n = p ^ 7 * v` with
`Nat.Coprime p v`) with `4000000 ≤ p`, `p % 8 = 3`, `p ^ 7 ∣ 2 ^ ((p - 1) / 2) + 1`,
`p ^ 7 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1`, `p ^ 7 ∣ 2 ^ (v - 1) + 1`, `v % 16 ∈ {2, 6}`,
`614 ≤ v`, `155 ≤ orderOf (2 : ZMod p) / 2`, `orderOf (2 : ZMod p) / 2 ∣ v - 1`, and coprimality +
septic-residue constraints at every odd prime divisor `q ∣ p ^ 7 * v`. -/
def H3 : Prop :=
  ∀ v p : ℕ, p.Prime → 4000000 ≤ p → p % 8 = 3 → Nat.Coprime p v →
    p ^ 7 ∣ 2 ^ ((p - 1) / 2) + 1 →
    p ^ 7 ∣ 2 ^ (orderOf (2 : ZMod p) / 2) + 1 →
    p ^ 7 ∣ 2 ^ (v - 1) + 1 →
    (v % 16 = 2 ∨ v % 16 = 6) → 614 ≤ v →
    155 ≤ orderOf (2 : ZMod p) / 2 →
    orderOf (2 : ZMod p) / 2 ∣ v - 1 →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 7 * v →
      (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
      Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 7 * v) ∧
      ∃ x : ZMod (orderOf (2 : ZMod q) / 2), x ^ 7 = (v : ZMod (orderOf (2 : ZMod q) / 2))) →
    ¬ (p ^ 7 * v ∣ 2 ^ (p ^ 7 * v) + 2)

theorem main : H1 → H2 → H3 → OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 v p hp hp26 hp8 hw7 hpk7 hpv7 hv16 hv422 hk151 hk_v hfac hdvd
  have hp4M : 4000000 ≤ p := by
    by_contra hlt
    exact h1 p hp hp26 (by omega) hp8 hw7
  have hp_dvd_n : p ∣ p ^ 7 * v :=
    (dvd_pow_self p (by norm_num : 7 ≠ 0)).trans (dvd_mul_right _ _)
  have hp_ord4 : orderOf (2 : ZMod p) % 4 = 2 := (hfac p hp (by omega) hp_dvd_n).2.1
  set k := orderOf (2 : ZMod p) / 2 with hkdef
  have hkodd : k % 2 = 1 := by omega
  have hk_pm1 : k ∣ p - 1 := by
    have h2p : (2 : ZMod p) ^ (p - 1) = 1 := two_pow_pred_eq_one hp (by omega)
    have hd : orderOf (2 : ZMod p) ∣ p - 1 := orderOf_dvd_of_pow_eq_one h2p
    have h2k : 2 * k = orderOf (2 : ZMod p) := by omega
    exact (dvd_mul_left k 2).trans (h2k ▸ hd)
  have hk155 : 155 ≤ k := by
    by_contra hlt
    have hk153 : k ≤ 153 := by omega
    have hle : p ^ 7 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk7
    have hpow : 2 ^ k ≤ 2 ^ 153 := Nat.pow_le_pow_right (by norm_num) hk153
    have hlo : 4000000 ^ 7 ≤ p ^ 7 := Nat.pow_le_pow_left hp4M 7
    norm_num at hpow hlo
    omega
  by_cases hpv_dvd : p ∣ v
  · obtain ⟨w, rfl⟩ := hpv_dvd
    have hneq8 : p ^ 7 * (p * w) = p ^ 8 * w := by ring
    rw [hneq8] at hfac hdvd
    have hw16 : w % 16 = 2 ∨ w % 16 = 6 := cofactor_mod_sixteen_div hp8 hv16
    have hwpos : 0 < w := by omega
    have hw4 : w % 4 = 2 := by omega
    obtain ⟨hw8, hpk8, hpw8⟩ := octic_wieferich_of_dvd hp (by omega) hp8 hw4 hdvd hp_ord4
    have hk_w : k ∣ w - 1 := by
      have hpw : p * w - 1 = (p - 1) * w + (w - 1) := by
        have : 1 ≤ p * w := by nlinarith
        zify [this, show 1 ≤ p by omega, show 1 ≤ w by omega]
        ring
      rw [hpw] at hk_v
      exact (Nat.dvd_add_right (hk_pm1.mul_right w)).1 hk_v
    have hk177 : 177 ≤ k := by
      by_contra hlt
      have hk175 : k ≤ 175 := by omega
      have hle : p ^ 8 ≤ 2 ^ k + 1 := Nat.le_of_dvd (Nat.succ_pos _) hpk8
      have hpow : 2 ^ k ≤ 2 ^ 175 := Nat.pow_le_pow_right (by norm_num) hk175
      have hlo : 4000000 ^ 8 ≤ p ^ 8 := Nat.pow_le_pow_left hp4M 8
      norm_num at hpow hlo
      omega
    have hw178 : 178 ≤ w := by
      have hw1pos : 0 < w - 1 := by omega
      have hle : k ≤ w - 1 := Nat.le_of_dvd hw1pos hk_w
      omega
    have hfac_oct : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p ^ 8 * w →
        (q % 8 = 1 ∨ q % 8 = 3) ∧ orderOf (2 : ZMod q) % 4 = 2 ∧
        Nat.Coprime (orderOf (2 : ZMod q) / 2) (p ^ 8 * w) ∧
        ∃ x : ZMod (orderOf (2 : ZMod q) / 2),
          x ^ 8 = (w : ZMod (orderOf (2 : ZMod q) / 2)) := by
      intro q hq hq2 hqn
      obtain ⟨hq8, hqord, hqcop, _⟩ := hfac q hq hq2 hqn
      exact ⟨hq8, hqord, hqcop, pow_residue_of_dvd (by norm_num) hp hwpos hdvd hq hq2 hqn hqord⟩
    have hw934 : 934 ≤ w :=
      octic_cofactor_ge_934 hp hp4M hw16 hw178 hp_ord4 hk177 hk_w hpk8 hdvd hfac_oct
    exact h2 w p hp hp4M hp8 hw8 hpk8 hpw8 hw16 hw934 hk177 hk_w hfac_oct hdvd
  · have hcop_pv : Nat.Coprime p v := (Nat.Prime.coprime_iff_not_dvd hp).2 hpv_dvd
    have hv614 : 614 ≤ v :=
      septic_cofactor_ge_614 hp hp4M hv16 hv422 hp_ord4 hk155 hk_v hpk7 hdvd hfac
    exact h3 v p hp hp4M hp8 hcop_pv hw7 hpk7 hpv7 hv16 hv614 hk155 hk_v hfac hdvd

end OMA.R_mo_326123_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
