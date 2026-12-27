import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Factors from FactorDB and the Cunningham Project. Lean checks each certificate.

namespace OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_eq (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel b e m = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [ih (e / 2) hlt]
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_add, pow_add, pow_one]
        simp only [Nat.mul_mod, Nat.mod_mod]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        simp only [Nat.mul_mod, Nat.mod_mod]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem coprime_powList_of_forall {L : List (ℕ × ℕ)} {t : ℕ}
    (h : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t) :
    Nat.Coprime (powListProd L) t := by
  induction L with
  | nil => simp [powListProd]
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    exact ((hx.1.coprime_iff_not_dvd.mpr hx.2).pow_left x.2).mul_left hxs

private theorem zmod_cast_mod_of_dvd {p N x : ℕ} (hpN : p ∣ N) :
    ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  have hdiv : x = N * (x / N) + x % N := (Nat.div_add_mod x N).symm
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
  conv_rhs => rw [hdiv]
  push_cast
  rw [hN0, zero_mul, zero_add]

private theorem pocklington_prime (fuel N a R : ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hfuel : N - 1 < 2 ^ fuel)
    (hF : powListProd L * R = N - 1)
    (hsq : N < powListProd L ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hferm : powModFuel fuel a (N - 1) N = 1)
    (hgcd : L.all (fun x => Nat.gcd (powModFuel fuel a ((N - 1) / x.1) N - 1) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hferm' : a ^ (N - 1) % N = 1 := by
    rw [← powModFuel_eq fuel a (N - 1) N hfuel]; exact hferm
  have haN : (a : ZMod p) ^ (N - 1) = 1 := by
    have h1 := zmod_cast_mod_of_dvd (x := a ^ (N - 1)) hpN
    rw [hferm'] at h1
    push_cast at h1
    exact h1.symm
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega : N - 1 ≠ 0)] at haN
    exact zero_ne_one haN
  let d := orderOf (a : ZMod p)
  have hdN : d ∣ N - 1 := orderOf_dvd_of_pow_eq_one haN
  have hdp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    intro hxt
    obtain ⟨t', ht'⟩ := hxt
    have hxpos : 0 < x.1 := (hL x hx).pos
    have hdiv_eq : (N - 1) / x.1 = d * t' := by
      have : N - 1 = x.1 * (d * t') := by rw [ht, ht']; ring
      rw [this, Nat.mul_div_cancel_left _ hxpos]
    have hpow1 : (a : ZMod p) ^ ((N - 1) / x.1) = 1 := by
      rw [hdiv_eq, pow_mul, pow_orderOf_eq_one, one_pow]
    have hqlt : (N - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    rw [List.all_eq_true] at hgcd
    have hgcdx : Nat.gcd (a ^ ((N - 1) / x.1) % N - 1) N = 1 := by
      have h1 := beq_iff_eq.mp (hgcd x hx)
      rwa [powModFuel_eq fuel a ((N - 1) / x.1) N hqlt] at h1
    set v := a ^ ((N - 1) / x.1) % N
    have hvpos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      have h0 : ((v : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [zmod_cast_mod_of_dvd hpN]
        simpa using hpow1
      rw [hvz] at h0
      simp at h0
    have hvp : p ∣ v - 1 := by
      apply (ZMod.natCast_eq_zero_iff (v - 1) p).mp
      rw [Nat.cast_sub hvpos, zmod_cast_mod_of_dvd hpN]
      push_cast
      rw [hpow1, sub_self]
    have hp1 : p ∣ 1 := hgcdx ▸ Nat.dvd_gcd hvp hpN
    exact hp.not_dvd_one hp1
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    have hF_dt : F ∣ d * t := ⟨R, by rw [← ht, ← hF]⟩
    exact hcop.dvd_of_dvd_mul_right hF_dt
  have hFp : F ∣ p - 1 := hFd.trans hdp
  have hp_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hFle : F ≤ p - 1 := Nat.le_of_dvd hp_pos hFp
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hFlt : F < p := by omega
  have hFsq : F ^ 2 < p ^ 2 := Nat.pow_lt_pow_left hFlt (by decide)
  omega

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private theorem elim_branch {m B : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = B)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : ∀ x ∈ L, L.all (fun y => checkPair m x.1 y.1) = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p * q ∣ B → p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpqdiv heq
  have hpdiv : p ∣ B := (dvd_mul_right p q).trans hpqdiv
  have hqdiv : q ∣ B := (dvd_mul_left q p).trans hpqdiv
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl


private def quadMul (N D : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  ((x.1 * y.1 + D * x.2 * y.2) % N, (x.1 * y.2 + x.2 * y.1) % N)

private def quadPow (N D : ℕ) (z : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | fuel + 1, e =>
    if e == 0 then (1, 0)
    else
      let w := quadPow N D z fuel (e / 2)
      let s := quadMul N D w w
      if e % 2 == 1 then quadMul N D s z else s

private def castPair (p D : ℕ) (z : ℕ × ℕ) : QuadraticAlgebra (ZMod p) (D : ZMod p) 0 :=
  ⟨(z.1 : ZMod p), (z.2 : ZMod p)⟩

private theorem castPair_mul {p N D : ℕ} (hpN : p ∣ N) (x y : ℕ × ℕ) :
    castPair p D (quadMul N D x y) = castPair p D x * castPair p D y := by
  ext <;> simp [quadMul, castPair, zmod_cast_mod_of_dvd hpN]

private theorem castPair_pow {p N D : ℕ} (hpN : p ∣ N) (x : ℕ × ℕ) (fuel e : ℕ)
    (he : e < 2 ^ fuel) : castPair p D (quadPow N D x fuel e) = castPair p D x ^ e := by
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by omega
    subst e
    ext <;> simp [quadPow, castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ fuel ih =>
    unfold quadPow
    by_cases he0 : e = 0
    · subst e
      ext <;> simp [castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      simp only [beq_false_of_ne he0, Bool.false_eq_true, ↓reduceIte]
      by_cases hodd : e % 2 = 1
      · simp only [beq_iff_eq.mpr hodd, ↓reduceIte, castPair_mul hpN, ih _ hlt]
        conv_rhs => rw [show e = e / 2 + e / 2 + 1 by omega, pow_succ, pow_add]
      · have hpar : e % 2 ≠ 1 := hodd
        simp only [beq_false_of_ne hpar, Bool.false_eq_true, ↓reduceIte, castPair_mul hpN, ih _ hlt]
        conv_rhs => rw [show e = e / 2 + e / 2 by omega, pow_add]

private theorem quad_pow_prime {p : ℕ} [Fact p.Prime] {D : ZMod p} (hD : D ≠ 0)
    (hp : p ≠ 2) (z : QuadraticAlgebra (ZMod p) D 0) :
    z ^ p = z ∨ z ^ p = star z := by
  let S := QuadraticAlgebra (ZMod p) D 0
  let C := algebraMap (ZMod p) S
  let root : S := ⟨0, 1⟩
  let _ : CharP S p := charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  have hpodd := Nat.odd_iff.mp ((Fact.out : Nat.Prime p).odd_of_ne_two hp)
  have hr : root ^ 2 = C D := by
    ext <;> simp [root, C, S, pow_two]
  have hroot : root ^ p = C (D ^ (p / 2)) * root := by
    calc
      root ^ p = root ^ (2 * (p / 2) + 1) :=
        congrArg (fun e : ℕ => root ^ e) (by omega)
      _ = C (D ^ (p / 2)) * root := by rw [pow_succ, pow_mul, hr, ← map_pow]
  have hz : z = C z.re + C z.im * root := by
    ext <;> simp [root, C, S]
  have hfrob : z ^ p = C z.re + C z.im * root ^ p := by
    conv_lhs => rw [hz, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
  rw [hfrob, hroot]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hD with h | h
  · left
    simpa [h, C] using hz.symm
  · right
    rw [h]
    ext <;> simp [root, C, S]

private theorem quad_order_bound {p : ℕ} [Fact p.Prime] {D : ZMod p} (hD : D ≠ 0)
    (hp : p ≠ 2) (z : QuadraticAlgebra (ZMod p) D 0) (hnorm : z.norm = 1) :
    orderOf z ∣ p - 1 ∨ orderOf z ∣ p + 1 := by
  have hconj : z * star z = 1 := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, map_one]
  rcases quad_pow_prime hD hp z with h | h
  · left
    apply orderOf_dvd_of_pow_eq_one
    have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
    have hz : z ^ (p - 1) * z = z := by
      rw [← pow_succ, Nat.sub_add_cancel hp0, h]
    calc
      z ^ (p - 1) = (z ^ (p - 1) * z) * star z := by rw [mul_assoc, hconj, mul_one]
      _ = 1 := by rw [hz, hconj]
  · right
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ, h, mul_comm, hconj]

private theorem pocklington_plus (fuel N D R : ℕ) (z : ℕ × ℕ) (L : List (ℕ × ℕ))
    (hN2 : 2 ≤ N)
    (hodd : N % 2 = 1)
    (hfuel : N + 1 < 2 ^ fuel)
    (hF : powListProd L * R = N + 1)
    (hsq : N < (powListProd L - 1) ^ 2)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hD : Nat.gcd D N = 1)
    (hnorm : (z.1 * z.1) % N = (1 + D * z.2 * z.2) % N)
    (hpow : quadPow N D z fuel (N + 1) = (1, 0))
    (hgcd : L.all (fun x =>
      let w := quadPow N D z fuel ((N + 1) / x.1)
      Nat.gcd (Nat.gcd (w.1 + N - 1) w.2) N == 1) = true) :
    N.Prime := by
  set F := powListProd L
  by_contra hnotprime
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpN : p ∣ N := Nat.minFac_dvd N
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro he
    rw [he] at hpN
    have := Nat.mod_eq_zero_of_dvd hpN
    omega
  have hD0 : (D : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff D p).mp h
    have : p ∣ 1 := hD ▸ Nat.dvd_gcd hdvd hpN
    exact hp.not_dvd_one this
  let Z := castPair p D z
  let d := orderOf Z
  have hZnorm : Z.norm = 1 := by
    have hc := congrArg (fun s : ℕ => (s : ZMod p)) hnorm
    rw [zmod_cast_mod_of_dvd hpN, zmod_cast_mod_of_dvd hpN] at hc
    push_cast at hc
    simp [Z, castPair, QuadraticAlgebra.norm_def]
    linear_combination hc
  have hdN : d ∣ N + 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← castPair_pow hpN z fuel (N + 1) hfuel, hpow]
    ext <;> simp [castPair, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  obtain ⟨t, ht⟩ := hdN
  have hnotdvd : ∀ x ∈ L, x.1.Prime ∧ ¬ x.1 ∣ t := by
    intro x hx
    refine ⟨hL x hx, ?_⟩
    rintro ⟨u, hu⟩
    have hdiv : (N + 1) / x.1 = d * u := by
      have he : N + 1 = x.1 * (d * u) := by rw [ht, hu]; ring
      rw [he, Nat.mul_div_cancel_left _ (hL x hx).pos]
    have hlt : (N + 1) / x.1 < 2 ^ fuel := (Nat.div_le_self _ _).trans_lt hfuel
    let w := quadPow N D z fuel ((N + 1) / x.1)
    have hw : castPair p D w = 1 := by
      change castPair p D (quadPow N D z fuel ((N + 1) / x.1)) = 1
      rw [castPair_pow hpN _ _ _ hlt, hdiv, pow_mul]
      change (Z ^ orderOf Z) ^ u = 1
      rw [pow_orderOf_eq_one, one_pow]
    have hre : (w.1 : ZMod p) = 1 := congrArg QuadraticAlgebra.re hw
    have him : (w.2 : ZMod p) = 0 := congrArg QuadraticAlgebra.im hw
    have hN0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
    have hp1 : p ∣ w.1 + N - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : 1 ≤ w.1 + N)]
      push_cast
      rw [hre, hN0]
      simp
    have hp0 : p ∣ w.2 := (ZMod.natCast_eq_zero_iff _ _).mp him
    rw [List.all_eq_true] at hgcd
    have hgc : Nat.gcd (Nat.gcd (w.1 + N - 1) w.2) N = 1 := beq_iff_eq.mp (hgcd x hx)
    exact hp.not_dvd_one (hgc ▸ Nat.dvd_gcd (Nat.dvd_gcd hp1 hp0) hpN)
  have hcop : Nat.Coprime F t := coprime_powList_of_forall hnotdvd
  have hFd : F ∣ d := by
    exact hcop.dvd_of_dvd_mul_right ⟨R, by rw [← ht, ← hF]⟩
  have hFle : F ≤ p + 1 := by
    rcases quad_order_bound hD0 hp2 Z hZnorm with h | h
    · have hp1 : 0 < p - 1 := by have := hp.two_le; omega
      exact (Nat.le_of_dvd hp1 (hFd.trans h)).trans (by omega)
    · exact Nat.le_of_dvd (by omega) (hFd.trans h)
  have hp_sq : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnotprime
  have hF_sq : (F - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

private theorem prime_2 : Nat.Prime 2 := by
  norm_num

private theorem prime_3 : Nat.Prime 3 := by
  norm_num

private theorem prime_5 : Nat.Prime 5 := by
  norm_num

private theorem prime_7 : Nat.Prime 7 := by
  norm_num

private theorem prime_11 : Nat.Prime 11 := by
  norm_num

private theorem prime_13 : Nat.Prime 13 := by
  norm_num

private theorem prime_17 : Nat.Prime 17 := by
  norm_num

private theorem prime_19 : Nat.Prime 19 := by
  norm_num

private theorem prime_23 : Nat.Prime 23 := by
  norm_num

private theorem prime_29 : Nat.Prime 29 := by
  norm_num

private theorem prime_31 : Nat.Prime 31 := by
  norm_num

private theorem prime_37 : Nat.Prime 37 := by
  norm_num

private theorem prime_41 : Nat.Prime 41 := by
  norm_num

private theorem prime_43 : Nat.Prime 43 := by
  norm_num

private theorem prime_47 : Nat.Prime 47 := by
  norm_num

private theorem prime_53 : Nat.Prime 53 := by
  norm_num

private theorem prime_61 : Nat.Prime 61 := by
  norm_num

private theorem prime_67 : Nat.Prime 67 := by
  norm_num

private theorem prime_71 : Nat.Prime 71 := by
  norm_num

private theorem prime_73 : Nat.Prime 73 := by
  norm_num

private theorem prime_79 : Nat.Prime 79 := by
  norm_num

private theorem prime_83 : Nat.Prime 83 := by
  norm_num

private theorem prime_89 : Nat.Prime 89 := by
  norm_num

private theorem prime_97 : Nat.Prime 97 := by
  norm_num

private theorem prime_101 : Nat.Prime 101 := by
  norm_num

private theorem prime_107 : Nat.Prime 107 := by
  norm_num

private theorem prime_109 : Nat.Prime 109 := by
  norm_num

private theorem prime_113 : Nat.Prime 113 := by
  norm_num

private theorem prime_127 : Nat.Prime 127 := by
  norm_num

private theorem prime_131 : Nat.Prime 131 := by
  norm_num

private theorem prime_139 : Nat.Prime 139 := by
  norm_num

private theorem prime_149 : Nat.Prime 149 := by
  norm_num

private theorem prime_157 : Nat.Prime 157 := by
  norm_num

private theorem prime_163 : Nat.Prime 163 := by
  norm_num

private theorem prime_167 : Nat.Prime 167 := by
  norm_num

private theorem prime_179 : Nat.Prime 179 := by
  norm_num

private theorem prime_181 : Nat.Prime 181 := by
  norm_num

private theorem prime_191 : Nat.Prime 191 := by
  norm_num

private theorem prime_227 : Nat.Prime 227 := by
  norm_num

private theorem prime_229 : Nat.Prime 229 := by
  norm_num

private theorem prime_239 : Nat.Prime 239 := by
  norm_num

private theorem prime_263 : Nat.Prime 263 := by
  norm_num

private theorem prime_269 : Nat.Prime 269 := by
  norm_num

private theorem prime_307 : Nat.Prime 307 := by
  norm_num

private theorem prime_311 : Nat.Prime 311 := by
  norm_num

private theorem prime_353 : Nat.Prime 353 := by
  norm_num

private theorem prime_373 : Nat.Prime 373 := by
  norm_num

private theorem prime_379 : Nat.Prime 379 := by
  norm_num

private theorem prime_397 : Nat.Prime 397 := by
  norm_num

private theorem prime_409 : Nat.Prime 409 := by
  norm_num

private theorem prime_421 : Nat.Prime 421 := by
  norm_num

private theorem prime_439 : Nat.Prime 439 := by
  norm_num

private theorem prime_457 : Nat.Prime 457 := by
  norm_num

private theorem prime_499 : Nat.Prime 499 := by
  norm_num

private theorem prime_509 : Nat.Prime 509 := by
  norm_num

private theorem prime_547 : Nat.Prime 547 := by
  norm_num

private theorem prime_557 : Nat.Prime 557 := by
  norm_num

private theorem prime_569 : Nat.Prime 569 := by
  norm_num

private theorem prime_587 : Nat.Prime 587 := by
  norm_num

private theorem prime_599 : Nat.Prime 599 := by
  norm_num

private theorem prime_601 : Nat.Prime 601 := by
  norm_num

private theorem prime_607 : Nat.Prime 607 := by
  norm_num

private theorem prime_617 : Nat.Prime 617 := by
  norm_num

private theorem prime_631 : Nat.Prime 631 := by
  norm_num

private theorem prime_641 : Nat.Prime 641 := by
  norm_num

private theorem prime_653 : Nat.Prime 653 := by
  norm_num

private theorem prime_691 : Nat.Prime 691 := by
  norm_num

private theorem prime_719 : Nat.Prime 719 := by
  norm_num

private theorem prime_733 : Nat.Prime 733 := by
  norm_num

private theorem prime_761 : Nat.Prime 761 := by
  norm_num

private theorem prime_769 : Nat.Prime 769 := by
  norm_num

private theorem prime_787 : Nat.Prime 787 := by
  norm_num

private theorem prime_809 : Nat.Prime 809 := by
  norm_num

private theorem prime_827 : Nat.Prime 827 := by
  norm_num

private theorem prime_881 : Nat.Prime 881 := by
  norm_num

private theorem prime_929 : Nat.Prime 929 := by
  norm_num

private theorem prime_967 : Nat.Prime 967 := by
  norm_num

private theorem prime_991 : Nat.Prime 991 := by
  norm_num

private theorem prime_1019 : Nat.Prime 1019 := by
  norm_num

private theorem prime_1033 : Nat.Prime 1033 := by
  norm_num

private theorem prime_1049 : Nat.Prime 1049 := by
  norm_num

private theorem prime_1123 : Nat.Prime 1123 := by
  norm_num

private theorem prime_1151 : Nat.Prime 1151 := by
  norm_num

private theorem prime_1181 : Nat.Prime 1181 := by
  norm_num

private theorem prime_1249 : Nat.Prime 1249 := by
  norm_num

private theorem prime_1289 : Nat.Prime 1289 := by
  norm_num

private theorem prime_1381 : Nat.Prime 1381 := by
  norm_num

private theorem prime_1409 : Nat.Prime 1409 := by
  norm_num

private theorem prime_1429 : Nat.Prime 1429 := by
  norm_num

private theorem prime_1481 : Nat.Prime 1481 := by
  norm_num

private theorem prime_1493 : Nat.Prime 1493 := by
  norm_num

private theorem prime_1523 : Nat.Prime 1523 := by
  norm_num

private theorem prime_1553 : Nat.Prime 1553 := by
  norm_num

private theorem prime_1597 : Nat.Prime 1597 := by
  norm_num

private theorem prime_1613 : Nat.Prime 1613 := by
  norm_num

private theorem prime_1637 : Nat.Prime 1637 := by
  norm_num

private theorem prime_1669 : Nat.Prime 1669 := by
  norm_num

private theorem prime_1709 : Nat.Prime 1709 := by
  norm_num

private theorem prime_1783 : Nat.Prime 1783 := by
  norm_num

private theorem prime_1831 : Nat.Prime 1831 := by
  norm_num

private theorem prime_1861 : Nat.Prime 1861 := by
  norm_num

private theorem prime_1979 : Nat.Prime 1979 := by
  norm_num

private theorem prime_2129 : Nat.Prime 2129 := by
  norm_num

private theorem prime_2137 : Nat.Prime 2137 := by
  norm_num

private theorem prime_2153 : Nat.Prime 2153 := by
  norm_num

private theorem prime_2281 : Nat.Prime 2281 := by
  norm_num

private theorem prime_2311 : Nat.Prime 2311 := by
  norm_num

private theorem prime_2339 : Nat.Prime 2339 := by
  norm_num

private theorem prime_2341 : Nat.Prime 2341 := by
  norm_num

private theorem prime_2447 : Nat.Prime 2447 := by
  norm_num

private theorem prime_2683 : Nat.Prime 2683 := by
  norm_num

private theorem prime_2749 : Nat.Prime 2749 := by
  norm_num

private theorem prime_2791 : Nat.Prime 2791 := by
  norm_num

private theorem prime_2833 : Nat.Prime 2833 := by
  norm_num

private theorem prime_2843 : Nat.Prime 2843 := by
  norm_num

private theorem prime_2927 : Nat.Prime 2927 := by
  norm_num

private theorem prime_3221 : Nat.Prime 3221 := by
  norm_num

private theorem prime_3461 : Nat.Prime 3461 := by
  norm_num

private theorem prime_3499 : Nat.Prime 3499 := by
  norm_num

private theorem prime_3617 : Nat.Prime 3617 := by
  norm_num

private theorem prime_3677 : Nat.Prime 3677 := by
  norm_num

private theorem prime_3701 : Nat.Prime 3701 := by
  norm_num

private theorem prime_3853 : Nat.Prime 3853 := by
  norm_num

private theorem prime_4019 : Nat.Prime 4019 := by
  norm_num

private theorem prime_4507 : Nat.Prime 4507 := by
  norm_num

private theorem prime_4547 : Nat.Prime 4547 := by
  norm_num

private theorem prime_4549 : Nat.Prime 4549 := by
  norm_num

private theorem prime_4861 : Nat.Prime 4861 := by
  norm_num

private theorem prime_4909 : Nat.Prime 4909 := by
  norm_num

private theorem prime_5077 : Nat.Prime 5077 := by
  norm_num

private theorem prime_5297 : Nat.Prime 5297 := by
  norm_num

private theorem prime_5399 : Nat.Prime 5399 := by
  norm_num

private theorem prime_5581 : Nat.Prime 5581 := by
  norm_num

private theorem prime_6491 : Nat.Prime 6491 := by
  norm_num

private theorem prime_6607 : Nat.Prime 6607 := by
  norm_num

private theorem prime_6947 : Nat.Prime 6947 := by
  norm_num

private theorem prime_8429 : Nat.Prime 8429 := by
  norm_num

private theorem prime_8681 : Nat.Prime 8681 := by
  norm_num

private theorem prime_9817 : Nat.Prime 9817 := by
  norm_num

private theorem prime_9871 : Nat.Prime 9871 := by
  norm_num

private theorem prime_10009 : Nat.Prime 10009 := by
  apply pocklington_prime 14 10009 2 72 [(139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_10733 : Nat.Prime 10733 := by
  apply pocklington_prime 14 10733 2 4 [(2683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2683
  · decide +kernel
  · decide +kernel

private theorem prime_10799 : Nat.Prime 10799 := by
  apply pocklington_prime 14 10799 2 2 [(5399, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5399
  · decide +kernel
  · decide +kernel

private theorem prime_11117 : Nat.Prime 11117 := by
  apply pocklington_prime 14 11117 2 28 [(397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_12281 : Nat.Prime 12281 := by
  apply pocklington_prime 14 12281 2 40 [(307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_12697 : Nat.Prime 12697 := by
  apply pocklington_prime 14 12697 2 24 [(23, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_12973 : Nat.Prime 12973 := by
  apply pocklington_prime 14 12973 2 12 [(23, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_13367 : Nat.Prime 13367 := by
  apply pocklington_prime 14 13367 3 82 [(163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_13681 : Nat.Prime 13681 := by
  apply pocklington_prime 14 13681 7 45 [(2, 4), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_13757 : Nat.Prime 13757 := by
  apply pocklington_prime 14 13757 2 76 [(181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_13997 : Nat.Prime 13997 := by
  apply pocklington_prime 14 13997 2 4 [(3499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3499
  · decide +kernel
  · decide +kernel

private theorem prime_14293 : Nat.Prime 14293 := by
  apply pocklington_prime 14 14293 2 36 [(397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_14449 : Nat.Prime 14449 := by
  apply pocklington_prime 14 14449 11 21 [(2, 4), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_15473 : Nat.Prime 15473 := by
  apply pocklington_prime 14 15473 2 16 [(967, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_967
  · decide +kernel
  · decide +kernel

private theorem prime_16301 : Nat.Prime 16301 := by
  apply pocklington_prime 14 16301 2 100 [(163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_17539 : Nat.Prime 17539 := by
  apply pocklington_prime 15 17539 3 6 [(37, 1), (79, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_79
  · decide +kernel
  · decide +kernel

private theorem prime_17971 : Nat.Prime 17971 := by
  apply pocklington_prime 15 17971 2 30 [(599, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_599
  · decide +kernel
  · decide +kernel

private theorem prime_18493 : Nat.Prime 18493 := by
  apply pocklington_prime 15 18493 2 12 [(23, 1), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_23
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_18797 : Nat.Prime 18797 := by
  apply pocklington_prime 15 18797 3 4 [(37, 1), (127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_19141 : Nat.Prime 19141 := by
  apply pocklington_prime 15 19141 2 60 [(11, 1), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_20021 : Nat.Prime 20021 := by
  apply pocklington_prime 15 20021 2 140 [(11, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_22541 : Nat.Prime 22541 := by
  apply pocklington_prime 15 22541 2 20 [(7, 2), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_24281 : Nat.Prime 24281 := by
  apply pocklington_prime 15 24281 2 40 [(607, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_607
  · decide +kernel
  · decide +kernel

private theorem prime_24793 : Nat.Prime 24793 := by
  apply pocklington_prime 15 24793 2 24 [(1033, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1033
  · decide +kernel
  · decide +kernel

private theorem prime_25163 : Nat.Prime 25163 := by
  apply pocklington_prime 15 25163 2 46 [(547, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_547
  · decide +kernel
  · decide +kernel

private theorem prime_25409 : Nat.Prime 25409 := by
  apply pocklington_prime 15 25409 2 64 [(397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_25537 : Nat.Prime 25537 := by
  apply pocklington_prime 15 25537 5 21 [(2, 6), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_25793 : Nat.Prime 25793 := by
  apply pocklington_prime 15 25793 3 13 [(2, 6), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_26417 : Nat.Prime 26417 := by
  apply pocklington_prime 15 26417 3 13 [(2, 4), (127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_27043 : Nat.Prime 27043 := by
  apply pocklington_prime 15 27043 2 6 [(4507, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4507
  · decide +kernel
  · decide +kernel

private theorem prime_28909 : Nat.Prime 28909 := by
  apply pocklington_prime 15 28909 2 36 [(11, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_11
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_30341 : Nat.Prime 30341 := by
  apply pocklington_prime 15 30341 2 20 [(37, 1), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_32603 : Nat.Prime 32603 := by
  apply pocklington_prime 15 32603 2 2 [(16301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16301
  · decide +kernel
  · decide +kernel

private theorem prime_33493 : Nat.Prime 33493 := by
  apply pocklington_prime 16 33493 2 12 [(2791, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2791
  · decide +kernel
  · decide +kernel

private theorem prime_34297 : Nat.Prime 34297 := by
  apply pocklington_prime 16 34297 2 24 [(1429, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1429
  · decide +kernel
  · decide +kernel

private theorem prime_36061 : Nat.Prime 36061 := by
  apply pocklington_prime 16 36061 2 60 [(601, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_601
  · decide +kernel
  · decide +kernel

private theorem prime_38653 : Nat.Prime 38653 := by
  apply pocklington_prime 16 38653 2 12 [(3221, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3221
  · decide +kernel
  · decide +kernel

private theorem prime_38767 : Nat.Prime 38767 := by
  apply pocklington_prime 16 38767 2 42 [(13, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_49477 : Nat.Prime 49477 := by
  apply pocklington_prime 16 49477 3 84 [(19, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_50789 : Nat.Prime 50789 := by
  apply pocklington_prime 16 50789 2 4 [(12697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_12697
  · decide +kernel
  · decide +kernel

private theorem prime_52517 : Nat.Prime 52517 := by
  apply pocklington_prime 16 52517 2 76 [(691, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_691
  · decide +kernel
  · decide +kernel

private theorem prime_52837 : Nat.Prime 52837 := by
  apply pocklington_prime 16 52837 2 84 [(17, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_55511 : Nat.Prime 55511 := by
  apply pocklington_prime 16 55511 2 70 [(13, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_64189 : Nat.Prime 64189 := by
  apply pocklington_prime 16 64189 2 36 [(1783, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1783
  · decide +kernel
  · decide +kernel

private theorem prime_65699 : Nat.Prime 65699 := by
  apply pocklington_prime 17 65699 2 214 [(307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_66701 : Nat.Prime 66701 := by
  apply pocklington_prime 17 66701 3 92 [(5, 2), (29, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_29
  · decide +kernel
  · decide +kernel

private theorem prime_67433 : Nat.Prime 67433 := by
  apply pocklington_prime 17 67433 2 8 [(8429, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_8429
  · decide +kernel
  · decide +kernel

private theorem prime_68881 : Nat.Prime 68881 := by
  apply pocklington_prime 17 68881 13 105 [(2, 4), (41, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_70451 : Nat.Prime 70451 := by
  apply pocklington_prime 17 70451 2 50 [(1409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1409
  · decide +kernel
  · decide +kernel

private theorem prime_76943 : Nat.Prime 76943 := by
  apply pocklington_prime 17 76943 2 34 [(31, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_78163 : Nat.Prime 78163 := by
  apply pocklington_prime 17 78163 2 42 [(1861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1861
  · decide +kernel
  · decide +kernel

private theorem prime_80701 : Nat.Prime 80701 := by
  apply pocklington_prime 17 80701 2 12 [(5, 2), (269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_269
  · decide +kernel
  · decide +kernel

private theorem prime_83423 : Nat.Prime 83423 := by
  apply pocklington_prime 17 83423 2 106 [(787, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_787
  · decide +kernel
  · decide +kernel

private theorem prime_88093 : Nat.Prime 88093 := by
  apply pocklington_prime 17 88093 2 36 [(2447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2447
  · decide +kernel
  · decide +kernel

private theorem prime_106307 : Nat.Prime 106307 := by
  apply pocklington_prime 17 106307 2 46 [(2311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2311
  · decide +kernel
  · decide +kernel

private theorem prime_131101 : Nat.Prime 131101 := by
  apply pocklington_prime 18 131101 3 228 [(5, 2), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_133403 : Nat.Prime 133403 := by
  apply pocklington_prime 18 133403 2 2 [(66701, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_66701
  · decide +kernel
  · decide +kernel

private theorem prime_153887 : Nat.Prime 153887 := by
  apply pocklington_prime 18 153887 2 2 [(76943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_76943
  · decide +kernel
  · decide +kernel

private theorem prime_154613 : Nat.Prime 154613 := by
  apply pocklington_prime 18 154613 2 4 [(38653, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_38653
  · decide +kernel
  · decide +kernel

private theorem prime_160969 : Nat.Prime 160969 := by
  apply pocklington_prime 18 160969 3 24 [(19, 1), (353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_353
  · decide +kernel
  · decide +kernel

private theorem prime_174763 : Nat.Prime 174763 := by
  apply pocklington_prime 18 174763 3 126 [(19, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_177043 : Nat.Prime 177043 := by
  apply pocklington_prime 18 177043 2 114 [(1553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1553
  · decide +kernel
  · decide +kernel

private theorem prime_186733 : Nat.Prime 186733 := by
  apply pocklington_prime 18 186733 5 364 [(3, 3), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_204163 : Nat.Prime 204163 := by
  apply pocklington_prime 18 204163 2 42 [(4861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4861
  · decide +kernel
  · decide +kernel

private theorem prime_205783 : Nat.Prime 205783 := by
  apply pocklington_prime 18 205783 2 6 [(34297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_34297
  · decide +kernel
  · decide +kernel

private theorem prime_205913 : Nat.Prime 205913 := by
  apply pocklington_prime 18 205913 2 56 [(3677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3677
  · decide +kernel
  · decide +kernel

private theorem prime_206299 : Nat.Prime 206299 := by
  apply pocklington_prime 18 206299 2 18 [(73, 1), (157, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_73
    · exact prime_157
  · decide +kernel
  · decide +kernel

private theorem prime_213641 : Nat.Prime 213641 := by
  apply pocklington_prime 18 213641 3 40 [(7, 2), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_256757 : Nat.Prime 256757 := by
  apply pocklington_prime 18 256757 2 4 [(64189, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_64189
  · decide +kernel
  · decide +kernel

private theorem prime_318287 : Nat.Prime 318287 := by
  apply pocklington_prime 19 318287 2 86 [(3701, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3701
  · decide +kernel
  · decide +kernel

private theorem prime_319919 : Nat.Prime 319919 := by
  apply pocklington_prime 19 319919 2 206 [(1553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1553
  · decide +kernel
  · decide +kernel

private theorem prime_334931 : Nat.Prime 334931 := by
  apply pocklington_prime 19 334931 2 10 [(33493, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_33493
  · decide +kernel
  · decide +kernel

private theorem prime_346559 : Nat.Prime 346559 := by
  apply pocklington_prime 19 346559 2 482 [(719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_719
  · decide +kernel
  · decide +kernel

private theorem prime_366019 : Nat.Prime 366019 := by
  apply pocklington_prime 19 366019 2 318 [(1151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1151
  · decide +kernel
  · decide +kernel

private theorem prime_366103 : Nat.Prime 366103 := by
  apply pocklington_prime 19 366103 2 198 [(43, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_384773 : Nat.Prime 384773 := by
  apply pocklington_prime 19 384773 3 116 [(31, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_403717 : Nat.Prime 403717 := by
  apply pocklington_prime 19 403717 2 204 [(1979, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1979
  · decide +kernel
  · decide +kernel

private theorem prime_442243 : Nat.Prime 442243 := by
  apply pocklington_prime 19 442243 2 18 [(79, 1), (311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_79
    · exact prime_311
  · decide +kernel
  · decide +kernel

private theorem prime_491537 : Nat.Prime 491537 := by
  apply pocklington_prime 19 491537 2 496 [(991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_991
  · decide +kernel
  · decide +kernel

private theorem prime_511087 : Nat.Prime 511087 := by
  apply pocklington_prime 19 511087 2 618 [(827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_827
  · decide +kernel
  · decide +kernel

private theorem prime_520363 : Nat.Prime 520363 := by
  apply pocklington_prime 19 520363 2 18 [(28909, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_28909
  · decide +kernel
  · decide +kernel

private theorem prime_525313 : Nat.Prime 525313 := by
  apply pocklington_prime 20 525313 5 513 [(2, 10)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem prime_528559 : Nat.Prime 528559 := by
  apply pocklington_prime 20 528559 2 6 [(88093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_88093
  · decide +kernel
  · decide +kernel

private theorem prime_568177 : Nat.Prime 568177 := by
  apply pocklington_prime 20 568177 3 336 [(19, 1), (89, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_19
    · exact prime_89
  · decide +kernel
  · decide +kernel

private theorem prime_589439 : Nat.Prime 589439 := by
  apply pocklington_prime 20 589439 2 398 [(1481, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1481
  · decide +kernel
  · decide +kernel

private theorem prime_614051 : Nat.Prime 614051 := by
  apply pocklington_prime 20 614051 2 50 [(12281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_12281
  · decide +kernel
  · decide +kernel

private theorem prime_653651 : Nat.Prime 653651 := by
  apply pocklington_prime 20 653651 2 34 [(5, 2), (769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_769
  · decide +kernel
  · decide +kernel

private theorem prime_669863 : Nat.Prime 669863 := by
  apply pocklington_prime 20 669863 2 2 [(334931, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_334931
  · decide +kernel
  · decide +kernel

private theorem prime_793187 : Nat.Prime 793187 := by
  apply pocklington_prime 20 793187 2 34 [(41, 1), (569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_41
    · exact prime_569
  · decide +kernel
  · decide +kernel

private theorem prime_793343 : Nat.Prime 793343 := by
  apply pocklington_prime 20 793343 2 22 [(36061, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_36061
  · decide +kernel
  · decide +kernel

private theorem prime_835759 : Nat.Prime 835759 := by
  apply pocklington_prime 20 835759 2 154 [(3, 4), (67, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3
    · exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_841873 : Nat.Prime 841873 := by
  apply pocklington_prime 20 841873 2 48 [(17539, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_17539
  · decide +kernel
  · decide +kernel

private theorem prime_850457 : Nat.Prime 850457 := by
  apply pocklington_prime 20 850457 2 8 [(106307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_106307
  · decide +kernel
  · decide +kernel

private theorem prime_858433 : Nat.Prime 858433 := by
  apply pocklington_prime 20 858433 5 51 [(2, 6), (263, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_263
  · decide +kernel
  · decide +kernel

private theorem prime_980831 : Nat.Prime 980831 := by
  apply pocklington_prime 20 980831 2 430 [(2281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2281
  · decide +kernel
  · decide +kernel

private theorem prime_1017193 : Nat.Prime 1017193 := by
  apply pocklington_prime 20 1017193 2 264 [(3853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_3853
  · decide +kernel
  · decide +kernel

private theorem prime_1053421 : Nat.Prime 1053421 := by
  apply pocklington_prime 21 1053421 2 60 [(97, 1), (181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_97
    · exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_1408349 : Nat.Prime 1408349 := by
  apply pocklington_prime 21 1408349 3 68 [(139, 1), (149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_1531297 : Nat.Prime 1531297 := by
  apply pocklington_prime 21 1531297 5 117 [(2, 5), (409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_1684409 : Nat.Prime 1684409 := by
  apply pocklington_prime 21 1684409 2 88 [(19141, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_19141
  · decide +kernel
  · decide +kernel

private theorem prime_1856861 : Nat.Prime 1856861 := by
  apply pocklington_prime 21 1856861 3 20 [(227, 1), (409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_227
    · exact prime_409
  · decide +kernel
  · decide +kernel

private theorem prime_2010971 : Nat.Prime 2010971 := by
  apply pocklington_prime 21 2010971 2 130 [(31, 1), (499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_31
    · exact prime_499
  · decide +kernel
  · decide +kernel

private theorem prime_2138657 : Nat.Prime 2138657 := by
  apply pocklington_prime 22 2138657 2 416 [(53, 1), (97, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_97
  · decide +kernel
  · decide +kernel

private theorem prime_2519131 : Nat.Prime 2519131 := by
  apply pocklington_prime 22 2519131 2 30 [(131, 1), (641, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_131
    · exact prime_641
  · decide +kernel
  · decide +kernel

private theorem prime_2622349 : Nat.Prime 2622349 := by
  apply pocklington_prime 22 2622349 2 108 [(24281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_24281
  · decide +kernel
  · decide +kernel

private theorem prime_2626753 : Nat.Prime 2626753 := by
  apply pocklington_prime 22 2626753 2 192 [(13681, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_13681
  · decide +kernel
  · decide +kernel

private theorem prime_2820977 : Nat.Prime 2820977 := by
  apply pocklington_prime 22 2820977 2 16 [(157, 1), (1123, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_1123
  · decide +kernel
  · decide +kernel

private theorem prime_3343037 : Nat.Prime 3343037 := by
  apply pocklington_prime 22 3343037 2 4 [(835759, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_835759
  · decide +kernel
  · decide +kernel

private theorem prime_3456749 : Nat.Prime 3456749 := by
  apply pocklington_prime 22 3456749 3 124 [(61, 1), (457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_61
    · exact prime_457
  · decide +kernel
  · decide +kernel

private theorem prime_3494467 : Nat.Prime 3494467 := by
  apply pocklington_prime 22 3494467 2 1494 [(2339, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2339
  · decide +kernel
  · decide +kernel

private theorem prime_4037171 : Nat.Prime 4037171 := by
  apply pocklington_prime 22 4037171 2 10 [(403717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_403717
  · decide +kernel
  · decide +kernel

private theorem prime_4380403 : Nat.Prime 4380403 := by
  apply pocklington_prime 23 4380403 2 78 [(89, 1), (631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_89
    · exact prime_631
  · decide +kernel
  · decide +kernel

private theorem prime_5124001 : Nat.Prime 5124001 := by
  apply pocklington_prime 23 5124001 5 672 [(5, 3), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_6131641 : Nat.Prime 6131641 := by
  apply pocklington_prime 23 6131641 2 120 [(37, 1), (1381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_37
    · exact prime_1381
  · decide +kernel
  · decide +kernel

private theorem prime_6312301 : Nat.Prime 6312301 := by
  apply pocklington_prime 23 6312301 3 300 [(53, 1), (397, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53
    · exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_6603299 : Nat.Prime 6603299 := by
  apply pocklington_prime 23 6603299 2 494 [(13367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_13367
  · decide +kernel
  · decide +kernel

private theorem prime_7435807 : Nat.Prime 7435807 := by
  apply pocklington_prime 23 7435807 2 42 [(177043, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_177043
  · decide +kernel
  · decide +kernel

private theorem prime_8358421 : Nat.Prime 8358421 := by
  apply pocklington_prime 23 8358421 2 60 [(7, 2), (2843, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_2843
  · decide +kernel
  · decide +kernel

private theorem prime_8468437 : Nat.Prime 8468437 := by
  apply pocklington_prime 24 8468437 3 1668 [(5077, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5077
  · decide +kernel
  · decide +kernel

private theorem prime_9283801 : Nat.Prime 9283801 := by
  apply pocklington_prime 24 9283801 2 600 [(15473, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_15473
  · decide +kernel
  · decide +kernel

private theorem prime_10219357 : Nat.Prime 10219357 := by
  apply pocklington_prime 24 10219357 3 252 [(107, 1), (379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_107
    · exact prime_379
  · decide +kernel
  · decide +kernel

private theorem prime_12828649 : Nat.Prime 12828649 := by
  apply pocklington_prime 24 12828649 3 3192 [(4019, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4019
  · decide +kernel
  · decide +kernel

private theorem prime_15767761 : Nat.Prime 15767761 := by
  apply pocklington_prime 24 15767761 2 240 [(65699, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_65699
  · decide +kernel
  · decide +kernel

private theorem prime_17852677 : Nat.Prime 17852677 := by
  apply pocklington_prime 25 17852677 2 12 [(691, 1), (2153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_691
    · exact prime_2153
  · decide +kernel
  · decide +kernel

private theorem prime_31142213 : Nat.Prime 31142213 := by
  apply pocklington_prime 25 31142213 3 1684 [(18493, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_18493
  · decide +kernel
  · decide +kernel

private theorem prime_36493619 : Nat.Prime 36493619 := by
  apply pocklington_prime 26 36493619 2 518 [(70451, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_70451
  · decide +kernel
  · decide +kernel

private theorem prime_42773141 : Nat.Prime 42773141 := by
  apply pocklington_prime 26 42773141 2 20 [(2138657, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2138657
  · decide +kernel
  · decide +kernel

private theorem prime_50512381 : Nat.Prime 50512381 := by
  apply pocklington_prime 26 50512381 2 60 [(841873, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_841873
  · decide +kernel
  · decide +kernel

private theorem prime_53090113 : Nat.Prime 53090113 := by
  apply pocklington_prime 26 53090113 2 192 [(113, 1), (2447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_113
    · exact prime_2447
  · decide +kernel
  · decide +kernel

private theorem prime_53557417 : Nat.Prime 53557417 := by
  apply pocklington_prime 26 53557417 2 2376 [(22541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_22541
  · decide +kernel
  · decide +kernel

private theorem prime_65187151 : Nat.Prime 65187151 := by
  apply pocklington_prime 26 65187151 2 150 [(7, 4), (181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_7
    · exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_72118729 : Nat.Prime 72118729 := by
  apply pocklington_prime 27 72118729 3 2376 [(127, 1), (239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_239
  · decide +kernel
  · decide +kernel

private theorem prime_85748461 : Nat.Prime 85748461 := by
  apply pocklington_prime 27 85748461 2 420 [(204163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_204163
  · decide +kernel
  · decide +kernel

private theorem prime_124347733 : Nat.Prime 124347733 := by
  apply pocklington_prime 27 124347733 3 1524 [(139, 1), (587, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_587
  · decide +kernel
  · decide +kernel

private theorem prime_132724087 : Nat.Prime 132724087 := by
  apply pocklington_prime 27 132724087 2 66 [(2010971, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2010971
  · decide +kernel
  · decide +kernel

private theorem prime_133257673 : Nat.Prime 133257673 := by
  apply pocklington_prime 27 133257673 2 4392 [(30341, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_30341
  · decide +kernel
  · decide +kernel

private theorem prime_136319461 : Nat.Prime 136319461 := by
  apply pocklington_prime 28 136319461 2 2580 [(52837, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_52837
  · decide +kernel
  · decide +kernel

private theorem prime_140385293 : Nat.Prime 140385293 := by
  apply pocklington_prime 28 140385293 3 412 [(127, 1), (2683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_2683
  · decide +kernel
  · decide +kernel

private theorem prime_178526771 : Nat.Prime 178526771 := by
  apply pocklington_prime 28 178526771 2 10 [(17852677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_17852677
  · decide +kernel
  · decide +kernel

private theorem prime_198385093 : Nat.Prime 198385093 := by
  apply pocklington_prime 28 198385093 2 7884 [(25163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_25163
  · decide +kernel
  · decide +kernel

private theorem prime_243246089 : Nat.Prime 243246089 := by
  apply pocklington_prime 28 243246089 2 248 [(980831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_980831
  · decide +kernel
  · decide +kernel

private theorem prime_254977871 : Nat.Prime 254977871 := by
  apply pocklington_prime 28 254977871 2 490 [(520363, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_520363
  · decide +kernel
  · decide +kernel

private theorem prime_394936781 : Nat.Prime 394936781 := by
  apply pocklington_prime 29 394936781 2 140 [(2820977, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2820977
  · decide +kernel
  · decide +kernel

private theorem prime_400699669 : Nat.Prime 400699669 := by
  apply pocklington_prime 29 400699669 2 12 [(2311, 1), (14449, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2311
    · exact prime_14449
  · decide +kernel
  · decide +kernel

private theorem prime_417110017 : Nat.Prime 417110017 := by
  apply pocklington_prime 29 417110017 5 87 [(2, 11), (2341, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2341
  · decide +kernel
  · decide +kernel

private theorem prime_530020063 : Nat.Prime 530020063 := by
  apply pocklington_prime 29 530020063 2 2574 [(205913, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_205913
  · decide +kernel
  · decide +kernel

private theorem prime_530901131 : Nat.Prime 530901131 := by
  apply pocklington_prime 29 530901131 2 10 [(53090113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_53090113
  · decide +kernel
  · decide +kernel

private theorem prime_580300709 : Nat.Prime 580300709 := by
  apply pocklington_prime 30 580300709 2 676 [(858433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_858433
  · decide +kernel
  · decide +kernel

private theorem prime_596304479 : Nat.Prime 596304479 := by
  apply pocklington_prime 30 596304479 2 2618 [(43, 1), (5297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_43
    · exact prime_5297
  · decide +kernel
  · decide +kernel

private theorem prime_611876101 : Nat.Prime 611876101 := by
  apply pocklington_prime 30 611876101 2 3300 [(157, 1), (1181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_157
    · exact prime_1181
  · decide +kernel
  · decide +kernel

private theorem prime_852558943 : Nat.Prime 852558943 := by
  apply pocklington_prime 30 852558943 2 102 [(8358421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_8358421
  · decide +kernel
  · decide +kernel

private theorem prime_923473501 : Nat.Prime 923473501 := by
  apply pocklington_prime 30 923473501 2 1500 [(761, 1), (809, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_761
    · exact prime_809
  · decide +kernel
  · decide +kernel

private theorem prime_1045000991 : Nat.Prime 1045000991 := by
  apply pocklington_prime 30 1045000991 2 4070 [(256757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_256757
  · decide +kernel
  · decide +kernel

private theorem prime_1061802263 : Nat.Prime 1061802263 := by
  apply pocklington_prime 30 1061802263 2 2 [(530901131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_530901131
  · decide +kernel
  · decide +kernel

private theorem prime_1071160627 : Nat.Prime 1071160627 := by
  apply pocklington_prime 30 1071160627 2 6 [(178526771, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_178526771
  · decide +kernel
  · decide +kernel

private theorem prime_1128074111 : Nat.Prime 1128074111 := by
  apply pocklington_prime 31 1128074111 2 730 [(89, 1), (97, 1), (179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_89
    · exact prime_97
    · exact prime_179
  · decide +kernel
  · decide +kernel

private theorem prime_1265955751 : Nat.Prime 1265955751 := by
  apply pocklington_prime 31 1265955751 7 1026 [(5, 3), (9871, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_9871
  · decide +kernel
  · decide +kernel

private theorem prime_1715373901 : Nat.Prime 1715373901 := by
  apply pocklington_prime 31 1715373901 2 900 [(101, 1), (113, 1), (167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_101
    · exact prime_113
    · exact prime_167
  · decide +kernel
  · decide +kernel

private theorem prime_1833137003 : Nat.Prime 1833137003 := by
  apply pocklington_prime 31 1833137003 2 21974 [(83423, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_83423
  · decide +kernel
  · decide +kernel

private theorem prime_2106655907 : Nat.Prime 2106655907 := by
  apply pocklington_prime 31 2106655907 2 802 [(2626753, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2626753
  · decide +kernel
  · decide +kernel

private theorem prime_2120080253 : Nat.Prime 2120080253 := by
  apply pocklington_prime 31 2120080253 2 4 [(530020063, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_530020063
  · decide +kernel
  · decide +kernel

private theorem prime_2776700501 : Nat.Prime 2776700501 := by
  apply pocklington_prime 32 2776700501 2 3500 [(793343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_793343
  · decide +kernel
  · decide +kernel

private theorem prime_2920693541 : Nat.Prime 2920693541 := by
  apply pocklington_prime 32 2920693541 3 5540 [(409, 1), (1289, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_409
    · exact prime_1289
  · decide +kernel
  · decide +kernel

private theorem prime_2976244409 : Nat.Prime 2976244409 := by
  apply pocklington_prime 32 2976244409 2 8 [(13757, 1), (27043, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_13757
    · exact prime_27043
  · decide +kernel
  · decide +kernel

private theorem prime_3457679737 : Nat.Prime 3457679737 := by
  apply pocklington_prime 32 3457679737 3 3192 [(31, 1), (83, 1), (421, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_31
    · exact prime_83
    · exact prime_421
  · decide +kernel
  · decide +kernel

private theorem prime_3604799537 : Nat.Prime 3604799537 := by
  apply pocklington_prime 32 3604799537 3 6448 [(191, 1), (2927, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_191
    · exact prime_2927
  · decide +kernel
  · decide +kernel

private theorem prime_4178216477 : Nat.Prime 4178216477 := by
  apply pocklington_prime 32 4178216477 2 196 [(1523, 1), (13997, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1523
    · exact prime_13997
  · decide +kernel
  · decide +kernel

private theorem prime_5442059869 : Nat.Prime 5442059869 := by
  apply pocklington_prime 33 5442059869 3 35364 [(153887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_153887
  · decide +kernel
  · decide +kernel

private theorem prime_6303162421 : Nat.Prime 6303162421 := by
  apply pocklington_prime 33 6303162421 2 7820 [(3, 5), (31, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_3
    · exact prime_31
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_10733480623 : Nat.Prime 10733480623 := by
  apply pocklington_prime 34 10733480623 2 18 [(596304479, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_596304479
  · decide +kernel
  · decide +kernel

private theorem prime_10804306087 : Nat.Prime 10804306087 := by
  apply pocklington_prime 34 10804306087 2 126 [(85748461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_85748461
  · decide +kernel
  · decide +kernel

private theorem prime_10856405213 : Nat.Prime 10856405213 := by
  apply pocklington_prime 34 10856405213 3 4484 [(373, 1), (6491, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_373
    · exact prime_6491
  · decide +kernel
  · decide +kernel

private theorem prime_15081155197 : Nat.Prime 15081155197 := by
  apply pocklington_prime 34 15081155197 2 29508 [(511087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_511087
  · decide +kernel
  · decide +kernel

private theorem prime_15736774913 : Nat.Prime 15736774913 := by
  apply pocklington_prime 34 15736774913 3 35584 [(442243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_442243
  · decide +kernel
  · decide +kernel

private theorem prime_16972160017 : Nat.Prime 16972160017 := by
  apply pocklington_prime 34 16972160017 2 336 [(50512381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_50512381
  · decide +kernel
  · decide +kernel

private theorem prime_18171481333 : Nat.Prime 18171481333 := by
  apply pocklington_prime 35 18171481333 2 23412 [(881, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_881
  · decide +kernel
  · decide +kernel

private theorem prime_22161747493 : Nat.Prime 22161747493 := by
  apply pocklington_prime 35 22161747493 2 33084 [(669863, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_669863
  · decide +kernel
  · decide +kernel

private theorem prime_26947078831 : Nat.Prime 26947078831 := by
  apply pocklington_prime 35 26947078831 2 630 [(42773141, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_42773141
  · decide +kernel
  · decide +kernel

private theorem prime_35488813859 : Nat.Prime 35488813859 := by
  apply pocklington_prime 36 35488813859 2 58 [(611876101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_611876101
  · decide +kernel
  · decide +kernel

private theorem prime_51496945757 : Nat.Prime 51496945757 := by
  apply pocklington_prime 36 51496945757 2 388 [(132724087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_132724087
  · decide +kernel
  · decide +kernel

private theorem prime_60324620789 : Nat.Prime 60324620789 := by
  apply pocklington_prime 36 60324620789 2 4 [(15081155197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_15081155197
  · decide +kernel
  · decide +kernel

private theorem prime_61941520273 : Nat.Prime 61941520273 := by
  apply pocklington_prime 36 61941520273 3 6672 [(9283801, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_9283801
  · decide +kernel
  · decide +kernel

private theorem prime_70290725429 : Nat.Prime 70290725429 := by
  apply pocklington_prime 37 70290725429 3 82852 [(397, 1), (2137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_397
    · exact prime_2137
  · decide +kernel
  · decide +kernel

private theorem prime_75207896587 : Nat.Prime 75207896587 := by
  apply pocklington_prime 37 75207896587 2 18 [(4178216477, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4178216477
  · decide +kernel
  · decide +kernel

private theorem prime_104038692997 : Nat.Prime 104038692997 := by
  apply pocklington_prime 37 104038692997 3 1596 [(65187151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_65187151
  · decide +kernel
  · decide +kernel

private theorem prime_117955793453 : Nat.Prime 117955793453 := by
  apply pocklington_prime 37 117955793453 3 70028 [(1684409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1684409
  · decide +kernel
  · decide +kernel

private theorem prime_171735689969 : Nat.Prime 171735689969 := by
  apply pocklington_prime 38 171735689969 2 16 [(10733480623, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10733480623
  · decide +kernel
  · decide +kernel

private theorem prime_275415303169 : Nat.Prime 275415303169 := by
  apply pocklington_prime 39 275415303169 7 1539 [(2, 10), (174763, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_174763
  · decide +kernel
  · decide +kernel

private theorem prime_329778040451 : Nat.Prime 329778040451 := by
  apply pocklington_prime 39 329778040451 2 44350 [(7435807, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_7435807
  · decide +kernel
  · decide +kernel

private theorem prime_343471379939 : Nat.Prime 343471379939 := by
  apply pocklington_prime 39 343471379939 2 2 [(171735689969, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_171735689969
  · decide +kernel
  · decide +kernel

private theorem prime_368140581013 : Nat.Prime 368140581013 := by
  apply pocklington_prime 39 368140581013 3 732 [(12973, 1), (38767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_12973
    · exact prime_38767
  · decide +kernel
  · decide +kernel

private theorem prime_480213946879 : Nat.Prime 480213946879 := by
  apply pocklington_prime 39 480213946879 2 564654 [(850457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_850457
  · decide +kernel
  · decide +kernel

private theorem prime_492717674609 : Nat.Prime 492717674609 := by
  apply pocklington_prime 39 492717674609 3 16592 [(139, 1), (213641, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_139
    · exact prime_213641
  · decide +kernel
  · decide +kernel

private theorem prime_664852424791 : Nat.Prime 664852424791 := by
  apply pocklington_prime 40 664852424791 2 30 [(22161747493, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_22161747493
  · decide +kernel
  · decide +kernel

private theorem prime_667055378149 : Nat.Prime 667055378149 := by
  apply pocklington_prime 40 667055378149 3 183732 [(1049, 1), (3461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1049
    · exact prime_3461
  · decide +kernel
  · decide +kernel

private theorem prime_1260132285751 : Nat.Prime 1260132285751 := by
  apply pocklington_prime 41 1260132285751 2 191958 [(5, 3), (52517, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_52517
  · decide +kernel
  · decide +kernel

private theorem prime_1689680011717 : Nat.Prime 1689680011717 := by
  apply pocklington_prime 41 1689680011717 2 8604 [(617, 1), (318287, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_617
    · exact prime_318287
  · decide +kernel
  · decide +kernel

private theorem prime_1844739406897 : Nat.Prime 1844739406897 := by
  apply pocklington_prime 41 1844739406897 2 278832 [(1249, 1), (5297, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1249
    · exact prime_5297
  · decide +kernel
  · decide +kernel

private theorem prime_2635018202833 : Nat.Prime 2635018202833 := by
  apply pocklington_prime 42 2635018202833 3 6672 [(394936781, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_394936781
  · decide +kernel
  · decide +kernel

private theorem prime_2792688414613 : Nat.Prime 2792688414613 := by
  apply pocklington_prime 42 2792688414613 3 24924 [(127, 2), (6947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_127
    · exact prime_6947
  · decide +kernel
  · decide +kernel

private theorem prime_4499006741617 : Nat.Prime 4499006741617 := by
  apply pocklington_prime 43 4499006741617 2 1785936 [(2519131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2519131
  · decide +kernel
  · decide +kernel

private theorem prime_5872367365883 : Nat.Prime 5872367365883 := by
  apply pocklington_prime 43 5872367365883 2 346 [(16972160017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16972160017
  · decide +kernel
  · decide +kernel

private theorem prime_7378957627589 : Nat.Prime 7378957627589 := by
  apply pocklington_prime 43 7378957627589 2 4 [(1844739406897, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1844739406897
  · decide +kernel
  · decide +kernel

private theorem prime_8878514532229 : Nat.Prime 8878514532229 := by
  apply pocklington_prime 44 8878514532229 3 36828 [(409, 1), (589439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_409
    · exact prime_589439
  · decide +kernel
  · decide +kernel

private theorem prime_8988357880501 : Nat.Prime 8988357880501 := by
  apply pocklington_prime 44 8988357880501 3 190500 [(929, 1), (50789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_929
    · exact prime_50789
  · decide +kernel
  · decide +kernel

private theorem prime_12763660054721 : Nat.Prime 12763660054721 := by
  apply pocklington_prime 44 12763660054721 3 44480 [(439, 1), (653651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_439
    · exact prime_653651
  · decide +kernel
  · decide +kernel

private theorem prime_16184975348609 : Nat.Prime 16184975348609 := by
  apply pocklington_prime 44 16184975348609 2 15488 [(1045000991, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1045000991
  · decide +kernel
  · decide +kernel

private theorem prime_32369950697219 : Nat.Prime 32369950697219 := by
  apply pocklington_prime 45 32369950697219 2 2 [(16184975348609, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16184975348609
  · decide +kernel
  · decide +kernel

private theorem prime_37430263948003 : Nat.Prime 37430263948003 := by
  apply pocklington_prime 46 37430263948003 2 906 [(78163, 1), (528559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_78163
    · exact prime_528559
  · decide +kernel
  · decide +kernel

private theorem prime_67121889890101 : Nat.Prime 67121889890101 := by
  apply pocklington_prime 46 67121889890101 2 503700 [(133257673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_133257673
  · decide +kernel
  · decide +kernel

private theorem prime_118996959723157 : Nat.Prime 118996959723157 := by
  apply pocklington_prime 47 118996959723157 3 489204 [(243246089, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_243246089
  · decide +kernel
  · decide +kernel

private theorem prime_126848469231149 : Nat.Prime 126848469231149 := by
  apply pocklington_prime 47 126848469231149 3 73948 [(1715373901, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1715373901
  · decide +kernel
  · decide +kernel

private theorem prime_198168459411337 : Nat.Prime 198168459411337 := by
  apply pocklington_prime 48 198168459411337 3 3048 [(24793, 1), (2622349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_24793
    · exact prime_2622349
  · decide +kernel
  · decide +kernel

private theorem prime_198984198405049 : Nat.Prime 198984198405049 := by
  apply pocklington_prime 48 198984198405049 2 3864 [(51496945757, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_51496945757
  · decide +kernel
  · decide +kernel

private theorem prime_257599472328827 : Nat.Prime 257599472328827 := by
  apply pocklington_prime 48 257599472328827 2 1298482 [(198385093, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_198385093
  · decide +kernel
  · decide +kernel

private theorem prime_273417303839929 : Nat.Prime 273417303839929 := by
  apply pocklington_prime 48 273417303839929 3 263784 [(1019, 1), (1017193, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1019
    · exact prime_1017193
  · decide +kernel
  · decide +kernel

private theorem prime_349411383010507 : Nat.Prime 349411383010507 := by
  apply pocklington_prime 49 349411383010507 2 276006 [(1265955751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1265955751
  · decide +kernel
  · decide +kernel

private theorem prime_618468313110367 : Nat.Prime 618468313110367 := by
  apply pocklington_prime 50 618468313110367 2 371526 [(4547, 1), (366103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4547
    · exact prime_366103
  · decide +kernel
  · decide +kernel

private theorem prime_679253585011429 : Nat.Prime 679253585011429 := by
  apply pocklington_prime 50 679253585011429 3 17496948 [(3617, 1), (10733, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_3617
    · exact prime_10733
  · decide +kernel
  · decide +kernel

private theorem prime_890455629445247 : Nat.Prime 890455629445247 := by
  apply pocklington_prime 50 890455629445247 2 964246 [(923473501, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_923473501
  · decide +kernel
  · decide +kernel

private theorem prime_1614746761926499 : Nat.Prime 1614746761926499 := by
  apply pocklington_prime 51 1614746761926499 2 149454 [(10804306087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10804306087
  · decide +kernel
  · decide +kernel

private theorem prime_1953447638616853 : Nat.Prime 1953447638616853 := by
  apply pocklington_prime 51 1953447638616853 2 72492 [(26947078831, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_26947078831
  · decide +kernel
  · decide +kernel

private theorem prime_3817886922696307 : Nat.Prime 3817886922696307 := by
  apply pocklington_prime 52 3817886922696307 2 102 [(37430263948003, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_37430263948003
  · decide +kernel
  · decide +kernel

private theorem prime_6996402304983061 : Nat.Prime 6996402304983061 := by
  apply pocklington_prime 53 6996402304983061 3 3066060 [(653, 1), (3494467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_653
    · exact prime_3494467
  · decide +kernel
  · decide +kernel

private theorem prime_13119786661853243 : Nat.Prime 13119786661853243 := by
  apply pocklington_prime 54 13119786661853243 2 1778 [(7378957627589, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_7378957627589
  · decide +kernel
  · decide +kernel

private theorem prime_16486263798226393 : Nat.Prime 16486263798226393 := by
  apply pocklington_prime 54 16486263798226393 2 49992 [(329778040451, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_329778040451
  · decide +kernel
  · decide +kernel

private theorem prime_24829930066167773 : Nat.Prime 24829930066167773 := by
  apply pocklington_prime 55 24829930066167773 3 29124004 [(852558943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_852558943
  · decide +kernel
  · decide +kernel

private theorem prime_34206265007285669 : Nat.Prime 34206265007285669 := by
  apply pocklington_prime 55 34206265007285669 2 50504828 [(5077, 1), (133403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5077
    · exact prime_133403
  · decide +kernel
  · decide +kernel

private theorem prime_84350684843543413 : Nat.Prime 84350684843543413 := by
  apply pocklington_prime 57 84350684843543413 3 14364 [(5872367365883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5872367365883
  · decide +kernel
  · decide +kernel

private theorem prime_122811592945248887 : Nat.Prime 122811592945248887 := by
  apply pocklington_prime 57 122811592945248887 2 3794 [(32369950697219, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_32369950697219
  · decide +kernel
  · decide +kernel

private theorem prime_142369283693215237 : Nat.Prime 142369283693215237 := by
  apply pocklington_prime 57 142369283693215237 2 633444 [(366019, 1), (614051, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_366019
    · exact prime_614051
  · decide +kernel
  · decide +kernel

private theorem prime_181490584637284519 : Nat.Prime 181490584637284519 := by
  apply pocklington_prime 58 181490584637284519 2 160885338 [(1128074111, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1128074111
  · decide +kernel
  · decide +kernel

private theorem prime_211183720451069147 : Nat.Prime 211183720451069147 := by
  apply pocklington_prime 58 211183720451069147 2 116687362 [(32603, 1), (55511, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_32603
    · exact prime_55511
  · decide +kernel
  · decide +kernel

private theorem prime_226890771544854929 : Nat.Prime 226890771544854929 := by
  apply pocklington_prime 58 226890771544854929 2 13628272 [(80701, 1), (206299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_80701
    · exact prime_206299
  · decide +kernel
  · decide +kernel

private theorem prime_348355901370793093 : Nat.Prime 348355901370793093 := by
  apply pocklington_prime 59 348355901370793093 3 1467732 [(409, 1), (580300709, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_409
    · exact prime_580300709
  · decide +kernel
  · decide +kernel

private theorem prime_803810662170276379 : Nat.Prime 803810662170276379 := by
  apply pocklington_prime 60 803810662170276379 2 637878 [(1260132285751, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1260132285751
  · decide +kernel
  · decide +kernel

private theorem prime_1269246323560063439 : Nat.Prime 1269246323560063439 := by
  apply pocklington_prime 61 1269246323560063439 2 17799238 [(10799, 1), (6603299, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10799
    · exact prime_6603299
  · decide +kernel
  · decide +kernel

private theorem prime_1315072915369045031 : Nat.Prime 1315072915369045031 := by
  apply pocklington_prime 61 1315072915369045031 2 3828770 [(343471379939, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_343471379939
  · decide +kernel
  · decide +kernel

private theorem prime_2956572086314968059 : Nat.Prime 2956572086314968059 := by
  apply pocklington_prime 62 2956572086314968059 2 14 [(211183720451069147, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_211183720451069147
  · decide +kernel
  · decide +kernel

private theorem prime_4616153863503390041 : Nat.Prime 4616153863503390041 := by
  apply pocklington_prime 63 4616153863503390041 2 280 [(16486263798226393, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_16486263798226393
  · decide +kernel
  · decide +kernel

private theorem prime_13009023869226815161 : Nat.Prime 13009023869226815161 := by
  apply pocklington_prime 64 13009023869226815161 3 151560 [(205783, 1), (417110017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_205783
    · exact prime_417110017
  · decide +kernel
  · decide +kernel

private theorem prime_25865547956113461907 : Nat.Prime 25865547956113461907 := by
  apply pocklington_prime 65 25865547956113461907 2 114 [(226890771544854929, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_226890771544854929
  · decide +kernel
  · decide +kernel

private theorem prime_29571380222412571427 : Nat.Prime 29571380222412571427 := by
  apply pocklington_prime 65 29571380222412571427 2 26 [(1061802263, 1), (1071160627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1061802263
    · exact prime_1071160627
  · decide +kernel
  · decide +kernel

private theorem prime_105857925181796387581 : Nat.Prime 105857925181796387581 := by
  apply pocklington_prime 67 105857925181796387581 2 825780 [(319919, 1), (400699669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_319919
    · exact prime_400699669
  · decide +kernel
  · decide +kernel

private theorem prime_163341526173556067101 : Nat.Prime 163341526173556067101 := by
  apply pocklington_prime 68 163341526173556067101 2 900 [(181490584637284519, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_181490584637284519
  · decide +kernel
  · decide +kernel

private theorem prime_185155691294150619421 : Nat.Prime 185155691294150619421 := by
  apply pocklington_prime 68 185155691294150619421 3 135660 [(491537, 1), (2776700501, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_491537
    · exact prime_2776700501
  · decide +kernel
  · decide +kernel

private theorem prime_207728898616807400249 : Nat.Prime 207728898616807400249 := by
  apply pocklington_prime 68 207728898616807400249 3 119084888 [(1831, 1), (2749, 1), (346559, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_1831
    · exact prime_2749
    · exact prime_346559
  · decide +kernel
  · decide +kernel

private theorem prime_298092192941655663743 : Nat.Prime 298092192941655663743 := by
  apply pocklington_prime 69 298092192941655663743 2 95078 [(1053421, 1), (2976244409, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1053421
    · exact prime_2976244409
  · decide +kernel
  · decide +kernel

private theorem prime_381822633837908972431 : Nat.Prime 381822633837908972431 := by
  apply pocklington_prime 69 381822633837908972431 2 44610 [(4037171, 1), (2120080253, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4037171
    · exact prime_2120080253
  · decide +kernel
  · decide +kernel

private theorem prime_5693409450837091392553 : Nat.Prime 5693409450837091392553 := by
  apply pocklington_prime 73 5693409450837091392553 2 6393816 [(890455629445247, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_890455629445247
  · decide +kernel
  · decide +kernel

private theorem prime_7083216645267849385001 : Nat.Prime 7083216645267849385001 := by
  apply pocklington_prime 73 7083216645267849385001 3 1186835000 [(2833, 1), (2106655907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2833
    · exact prime_2106655907
  · decide +kernel
  · decide +kernel

private theorem prime_13101615524050880551199 : Nat.Prime 13101615524050880551199 := by
  apply pocklington_prime 74 13101615524050880551199 2 195191398 [(67121889890101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_67121889890101
  · decide +kernel
  · decide +kernel

private theorem prime_27610708023890651203183 : Nat.Prime 27610708023890651203183 := by
  apply pocklington_prime 75 27610708023890651203183 2 7494282 [(67433, 1), (68881, 1), (793187, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_67433
    · exact prime_68881
    · exact prime_793187
  · decide +kernel
  · decide +kernel

private theorem prime_32056843864181470320541 : Nat.Prime 32056843864181470320541 := by
  apply pocklington_prime 75 32056843864181470320541 2 161102460 [(198984198405049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_198984198405049
  · decide +kernel
  · decide +kernel

private theorem prime_64502434019215168363033 : Nat.Prime 64502434019215168363033 := by
  apply pocklington_prime 76 64502434019215168363033 3 4916424 [(13119786661853243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_13119786661853243
  · decide +kernel
  · decide +kernel

private theorem prime_90133566917913517709497 : Nat.Prime 90133566917913517709497 := by
  apply pocklington_prime 77 90133566917913517709497 3 3048 [(29571380222412571427, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_29571380222412571427
  · decide +kernel
  · decide +kernel

private theorem prime_204962740230135290131909 : Nat.Prime 204962740230135290131909 := by
  apply pocklington_prime 78 204962740230135290131909 2 36 [(5693409450837091392553, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_5693409450837091392553
  · decide +kernel
  · decide +kernel

private theorem prime_218068526413090515605059 : Nat.Prime 218068526413090515605059 := by
  apply pocklington_prime 78 218068526413090515605059 2 6619509666 [(17971, 1), (1833137003, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_17971
    · exact prime_1833137003
  · decide +kernel
  · decide +kernel

private theorem prime_406927938325767068295577 : Nat.Prime 406927938325767068295577 := by
  apply pocklington_prime 79 406927938325767068295577 2 29798568 [(53557417, 1), (254977871, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_53557417
    · exact prime_254977871
  · decide +kernel
  · decide +kernel

private theorem prime_694786550303622241850993 : Nat.Prime 694786550303622241850993 := by
  apply pocklington_prime 80 694786550303622241850993 3 150512 [(4616153863503390041, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4616153863503390041
  · decide +kernel
  · decide +kernel

private theorem prime_979820955482707363449737 : Nat.Prime 979820955482707363449737 := by
  apply pocklington_prime 80 979820955482707363449737 2 9256 [(105857925181796387581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_105857925181796387581
  · decide +kernel
  · decide +kernel

private theorem prime_3713714829105113122459933 : Nat.Prime 3713714829105113122459933 := by
  apply pocklington_prime 82 3713714829105113122459933 3 825452159196 [(4499006741617, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4499006741617
  · decide +kernel
  · decide +kernel

private theorem prime_9758097142855842526436021 : Nat.Prime 9758097142855842526436021 := by
  apply pocklington_prime 84 9758097142855842526436021 2 26821869140 [(20021, 1), (18171481333, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_20021
    · exact prime_18171481333
  · decide +kernel
  · decide +kernel

private theorem prime_153572881555945367801472511 : Nat.Prime 153572881555945367801472511 := by
  apply pocklington_prime 87 153572881555945367801472511 2 402210 [(381822633837908972431, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_381822633837908972431
  · decide +kernel
  · decide +kernel

private theorem prime_527139582257152360326147113 : Nat.Prime 527139582257152360326147113 := by
  apply pocklington_prime 89 527139582257152360326147113 2 15410615048 [(34206265007285669, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_34206265007285669
  · decide +kernel
  · decide +kernel

private theorem prime_1286107462301499088611236017 : Nat.Prime 1286107462301499088611236017 := by
  apply pocklington_prime 91 1286107462301499088611236017 2 3226846827792 [(6607, 1), (60324620789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6607
    · exact prime_60324620789
  · decide +kernel
  · decide +kernel

private theorem prime_10613759311016587390535542417 : Nat.Prime 10613759311016587390535542417 := by
  apply pocklington_prime 94 10613759311016587390535542417 2 8070852336 [(1315072915369045031, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1315072915369045031
  · decide +kernel
  · decide +kernel

private theorem prime_35219468381230647874180972343 : Nat.Prime 35219468381230647874180972343 := by
  apply pocklington_prime 95 35219468381230647874180972343 2 18029389518814 [(1953447638616853, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1953447638616853
  · decide +kernel
  · decide +kernel

private theorem prime_88964755137216727128185684819 : Nat.Prime 88964755137216727128185684819 := by
  apply pocklington_prime 97 88964755137216727128185684819 2 70092584462 [(1269246323560063439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1269246323560063439
  · decide +kernel
  · decide +kernel

private theorem prime_169820148976265398248568678673 : Nat.Prime 169820148976265398248568678673 := by
  apply pocklington_prime 98 169820148976265398248568678673 2 16 [(10613759311016587390535542417, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_10613759311016587390535542417
  · decide +kernel
  · decide +kernel

private theorem prime_237423674885491538621076502007 : Nat.Prime 237423674885491538621076502007 := by
  apply pocklington_prime 98 237423674885491538621076502007 2 1546 [(153572881555945367801472511, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_153572881555945367801472511
  · decide +kernel
  · decide +kernel

private theorem prime_449329386292232535250647435097 : Nat.Prime 449329386292232535250647435097 := by
  apply pocklington_prime 99 449329386292232535250647435097 3 209043627862776 [(15767761, 1), (136319461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_15767761
    · exact prime_136319461
  · decide +kernel
  · decide +kernel

private theorem prime_844772633693772615371978758153 : Nat.Prime 844772633693772615371978758153 := by
  apply pocklington_prime 100 844772633693772615371978758153 2 2075976 [(406927938325767068295577, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_406927938325767068295577
  · decide +kernel
  · decide +kernel

private theorem prime_2333058913172380761753692385973 : Nat.Prime 2333058913172380761753692385973 := by
  apply pocklington_prime 101 2333058913172380761753692385973 3 2902498091868 [(803810662170276379, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_803810662170276379
  · decide +kernel
  · decide +kernel

private theorem prime_4440229063165570528694341031719 : Nat.Prime 4440229063165570528694341031719 := by
  apply pocklington_prime 102 4440229063165570528694341031719 2 1501816608402 [(2956572086314968059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2956572086314968059
  · decide +kernel
  · decide +kernel

private theorem prime_62098793561156554877994088386569 : Nat.Prime 62098793561156554877994088386569 := by
  apply pocklington_prime 106 62098793561156554877994088386569 2 21089761782712 [(6131641, 1), (480213946879, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6131641
    · exact prime_480213946879
  · decide +kernel
  · decide +kernel

private theorem prime_121053471248241914255771452074053 : Nat.Prime 121053471248241914255771452074053 := by
  apply pocklington_prime 107 121053471248241914255771452074053 2 9239583548 [(13101615524050880551199, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_13101615524050880551199
  · decide +kernel
  · decide +kernel

private theorem prime_269713294669918387873542906279953 : Nat.Prime 269713294669918387873542906279953 := by
  apply pocklington_prime 108 269713294669918387873542906279953 2 1136 [(237423674885491538621076502007, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_237423674885491538621076502007
  · decide +kernel
  · decide +kernel

private theorem prime_296904314911204768361866863639017 : Nat.Prime 296904314911204768361866863639017 := by
  apply pocklington_prime 108 296904314911204768361866863639017 3 2417559350798168 [(122811592945248887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_122811592945248887
  · decide +kernel
  · decide +kernel

private theorem prime_575563253225402647909054046710513 : Nat.Prime 575563253225402647909054046710513 := by
  apply pocklington_prime 109 575563253225402647909054046710513 3 4042748816982576 [(142369283693215237, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_142369283693215237
  · decide +kernel
  · decide +kernel

private theorem prime_919114473188091363000818664369911 : Nat.Prime 919114473188091363000818664369911 := by
  apply pocklington_prime 110 919114473188091363000818664369911 2 344361569270 [(35488813859, 1), (75207896587, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_35488813859
    · exact prime_75207896587
  · decide +kernel
  · decide +kernel

private theorem prime_1010145082205879109459017954438383 : Nat.Prime 1010145082205879109459017954438383 := by
  apply pocklington_prime 110 1010145082205879109459017954438383 2 39053689638426 [(25865547956113461907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_25865547956113461907
  · decide +kernel
  · decide +kernel

private theorem prime_42965845405183475755389522097684729 : Nat.Prime 42965845405183475755389522097684729 := by
  apply pocklington_prime 116 42965845405183475755389522097684729 3 15859585773528 [(4380403, 1), (618468313110367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_4380403
    · exact prime_618468313110367
  · decide +kernel
  · decide +kernel

private theorem prime_458830307187721731781832219556946069 : Nat.Prime 458830307187721731781832219556946069 := by
  apply pocklington_prime 119 458830307187721731781832219556946069 3 14313021866148 [(32056843864181470320541, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_32056843864181470320541
  · decide +kernel
  · decide +kernel

private theorem prime_829668758965227674886213854084617667 : Nat.Prime 829668758965227674886213854084617667 := by
  apply pocklington_prime 120 829668758965227674886213854084617667 2 9325814 [(88964755137216727128185684819, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_88964755137216727128185684819
  · decide +kernel
  · decide +kernel

private theorem prime_1103959148965448509169614606248578773 : Nat.Prime 1103959148965448509169614606248578773 := by
  apply pocklington_prime 120 1103959148965448509169614606248578773 2 3703415168546604 [(298092192941655663743, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_298092192941655663743
  · decide +kernel
  · decide +kernel

private theorem prime_2993894450911519023373739552695478797 : Nat.Prime 2993894450911519023373739552695478797 := by
  apply pocklington_prime 122 2993894450911519023373739552695478797 2 24732 [(121053471248241914255771452074053, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_121053471248241914255771452074053
  · decide +kernel
  · decide +kernel

private theorem prime_21078494270349144640203795405271495583 : Nat.Prime 21078494270349144640203795405271495583 := by
  apply pocklington_prime 124 21078494270349144640203795405271495583 2 61337650527442 [(154613, 1), (3343037, 1), (664852424791, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_154613
    · exact prime_3343037
    · exact prime_664852424791
  · decide +kernel
  · decide +kernel

private theorem prime_42619519799305844430755146753293262943 : Nat.Prime 42619519799305844430755146753293262943 := by
  apply pocklington_prime 126 42619519799305844430755146753293262943 2 686318 [(62098793561156554877994088386569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_62098793561156554877994088386569
  · decide +kernel
  · decide +kernel

private theorem prime_85239039598611688861510293506586525887 : Nat.Prime 85239039598611688861510293506586525887 := by
  apply pocklington_prime 127 85239039598611688861510293506586525887 2 2 [(42619519799305844430755146753293262943, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_42619519799305844430755146753293262943
  · decide +kernel
  · decide +kernel

private theorem prime_1251163891299967635860272509229764287909 : Nat.Prime 1251163891299967635860272509229764287909 := by
  apply pocklington_prime 130 1251163891299967635860272509229764287909 3 281779132 [(4440229063165570528694341031719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4440229063165570528694341031719
  · decide +kernel
  · decide +kernel

private theorem prime_8778333171415791489415008872975671482469 : Nat.Prime 8778333171415791489415008872975671482469 := by
  apply pocklington_prime 133 8778333171415791489415008872975671482469 3 1423916676 [(1614746761926499, 1), (3817886922696307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1614746761926499
    · exact prime_3817886922696307
  · decide +kernel
  · decide +kernel

private theorem prime_58173423339751902869230813472914416283229 : Nat.Prime 58173423339751902869230813472914416283229 := by
  apply pocklington_prime 136 58173423339751902869230813472914416283229 3 2106915305808758116 [(27610708023890651203183, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_27610708023890651203183
  · decide +kernel
  · decide +kernel

private theorem prime_949690707206591257658731804641172954333459 : Nat.Prime 949690707206591257658731804641172954333459 := by
  apply pocklington_prime 140 949690707206591257658731804641172954333459 2 101023005689016488466 [(36493619, 1), (257599472328827, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_36493619
    · exact prime_257599472328827
  · decide +kernel
  · decide +kernel

private theorem prime_7008531058606134366351354208075730417605687061 : Nat.Prime 7008531058606134366351354208075730417605687061 := by
  apply pocklington_prime 153 7008531058606134366351354208075730417605687061 3 7152869123066868651380 [(979820955482707363449737, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_979820955482707363449737
  · decide +kernel
  · decide +kernel

private theorem prime_12125649124004480225520284637217137450334954727 : Nat.Prime 12125649124004480225520284637217137450334954727 := by
  apply pocklington_prime 154 12125649124004480225520284637217137450334954727 2 55604764811565146542114 [(218068526413090515605059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_218068526413090515605059
  · decide +kernel
  · decide +kernel

private theorem prime_164309144186724605822604107161663474799516846681 : Nat.Prime 164309144186724605822604107161663474799516846681 := by
  apply pocklington_prime 157 164309144186724605822604107161663474799516846681 3 54881408440 [(2993894450911519023373739552695478797, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2993894450911519023373739552695478797
  · decide +kernel
  · decide +kernel

private theorem prime_216369969683172731782792581732918506525243702069 : Nat.Prime 216369969683172731782792581732918506525243702069 := by
  apply pocklington_prime 158 216369969683172731782792581732918506525243702069 2 235411339930988 [(919114473188091363000818664369911, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_919114473188091363000818664369911
  · decide +kernel
  · decide +kernel

private theorem prime_783733531954561074042169405795272886848798676417 : Nat.Prime 783733531954561074042169405795272886848798676417 := by
  apply pocklington_prime 160 783733531954561074042169405795272886848798676417 2 2839666596301248 [(1689680011717, 1), (163341526173556067101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_1689680011717
    · exact prime_163341526173556067101
  · decide +kernel
  · decide +kernel

private theorem prime_8466824428043025211364327026676258296637144215469 : Nat.Prime 8466824428043025211364327026676258296637144215469 := by
  apply pocklington_prime 163 8466824428043025211364327026676258296637144215469 2 49857596281030087916 [(169820148976265398248568678673, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_169820148976265398248568678673
  · decide +kernel
  · decide +kernel

private theorem prime_4337164459554189228512446723299955772556035600216861 : Nat.Prime 4337164459554189228512446723299955772556035600216861 := by
  apply pocklington_prime 172 4337164459554189228512446723299955772556035600216861 2 5134120456281728354620 [(844772633693772615371978758153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_844772633693772615371978758153
  · decide +kernel
  · decide +kernel

private theorem prime_37039384484592776011496295016981622297628544025851992941 : Nat.Prime 37039384484592776011496295016981622297628544025851992941 := by
  apply pocklington_prime 185 37039384484592776011496295016981622297628544025851992941 3 8540 [(4337164459554189228512446723299955772556035600216861, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_4337164459554189228512446723299955772556035600216861
  · decide +kernel
  · decide +kernel

private theorem prime_755329623338365767690003976874558819319370593128035091773 : Nat.Prime 755329623338365767690003976874558819319370593128035091773 := by
  apply pocklington_prime 189 755329623338365767690003976874558819319370593128035091773 3 93175291752486797196 [(6303162421, 1), (1286107462301499088611236017, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_6303162421
    · exact prime_1286107462301499088611236017
  · decide +kernel
  · decide +kernel

private theorem prime_1267414748406860844837814708626360987524116889239516863392899 : Nat.Prime 1267414748406860844837814708626360987524116889239516863392899 := by
  apply pocklington_prime 200 1267414748406860844837814708626360987524116889239516863392899 2 60128334223081455391806 [(21078494270349144640203795405271495583, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_21078494270349144640203795405271495583
  · decide +kernel
  · decide +kernel

private theorem prime_2975591535078494718909305165623136593204335955651117007329441 : Nat.Prime 2975591535078494718909305165623136593204335955651117007329441 := by
  apply pocklington_prime 201 2975591535078494718909305165623136593204335955651117007329441 3 11032424407258437715947384480 [(269713294669918387873542906279953, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_269713294669918387873542906279953
  · decide +kernel
  · decide +kernel

private theorem prime_61215612744362229891517172886374051822671685076055638391932761 : Nat.Prime 61215612744362229891517172886374051822671685076055638391932761 := by
  apply pocklington_prime 206 61215612744362229891517172886374051822671685076055638391932761 3 718164036486390269261480 [(85239039598611688861510293506586525887, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_85239039598611688861510293506586525887
  · decide +kernel
  · decide +kernel

private theorem prime_146077849095258012979038455861030312917057687842761187789973177 : Nat.Prime 146077849095258012979038455861030312917057687842761187789973177 := by
  apply pocklington_prime 207 146077849095258012979038455861030312917057687842761187789973177 3 153816235103457660264 [(949690707206591257658731804641172954333459, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_949690707206591257658731804641172954333459
  · decide +kernel
  · decide +kernel

private theorem prime_62445757679625501623613464788119810740822352982203619037814633403 : Nat.Prime 62445757679625501623613464788119810740822352982203619037814633403 := by
  apply pocklington_prime 216 62445757679625501623613464788119810740822352982203619037814633403 2 3363523878 [(527139582257152360326147113, 1), (35219468381230647874180972343, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_527139582257152360326147113
    · exact prime_35219468381230647874180972343
  · decide +kernel
  · decide +kernel

private theorem prime_278250615653964496453789380561052231353575125393909944975170902735006837 : Nat.Prime 278250615653964496453789380561052231353575125393909944975170902735006837 := by
  apply pocklington_prime 238 278250615653964496453789380561052231353575125393909944975170902735006837 3 335375549154100768164744574559696508 [(829668758965227674886213854084617667, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_829668758965227674886213854084617667
  · decide +kernel
  · decide +kernel

private theorem prime_117504538593074400427737928388882587654502667373845200897650126031087933453 : Nat.Prime 117504538593074400427737928388882587654502667373845200897650126031087933453 := by
  apply pocklington_prime 247 117504538593074400427737928388882587654502667373845200897650126031087933453 2 304624331614411328717332 [(349411383010507, 1), (1103959148965448509169614606248578773, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_349411383010507
    · exact prime_1103959148965448509169614606248578773
  · decide +kernel
  · decide +kernel

private theorem prime_714696272793328144398266086141957836924682538824991661733398808429300038647 : Nat.Prime 714696272793328144398266086141957836924682538824991661733398808429300038647 := by
  apply pocklington_prime 249 714696272793328144398266086141957836924682538824991661733398808429300038647 2 11445073282 [(62445757679625501623613464788119810740822352982203619037814633403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_62445757679625501623613464788119810740822352982203619037814633403
  · decide +kernel
  · decide +kernel

private theorem prime_13336720310605842975259952816448849283990680938489330771771124722348868478590337 : Nat.Prime 13336720310605842975259952816448849283990680938489330771771124722348868478590337 := by
  apply pocklington_prime 263 13336720310605842975259952816448849283990680938489330771771124722348868478590337 3 64415498335172784732288 [(204962740230135290131909, 1), (1010145082205879109459017954438383, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_204962740230135290131909
    · exact prime_1010145082205879109459017954438383
  · decide +kernel
  · decide +kernel

private theorem prime_18619036413957272264883441567192329032271546458004763406349665089689393272516381 : Nat.Prime 18619036413957272264883441567192329032271546458004763406349665089689393272516381 := by
  apply pocklington_prime 264 18619036413957272264883441567192329032271546458004763406349665089689393272516381 3 86051851101244988730759555775020 [(216369969683172731782792581732918506525243702069, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_216369969683172731782792581732918506525243702069
  · decide +kernel
  · decide +kernel

private theorem prime_1438162357094018237623322621379307302244907642412634963262500830763644613114911285323 : Nat.Prime 1438162357094018237623322621379307302244907642412634963262500830763644613114911285323 := by
  apply pocklington_prime 280 1438162357094018237623322621379307302244907642412634963262500830763644613114911285323 2 169858530706113519806372682085327538 [(8466824428043025211364327026676258296637144215469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_8466824428043025211364327026676258296637144215469
  · decide +kernel
  · decide +kernel

private theorem prime_19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909 : Nat.Prime 19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909 := by
  apply pocklington_prime 294 19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909 3 24720908077209746612601210650826388298724 [(783733531954561074042169405795272886848798676417, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_783733531954561074042169405795272886848798676417
  · decide +kernel
  · decide +kernel

private theorem prime_368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301 : Nat.Prime 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301 := by
  apply pocklington_prime 308 368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301 3 256139100 [(1438162357094018237623322621379307302244907642412634963262500830763644613114911285323, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1438162357094018237623322621379307302244907642412634963262500830763644613114911285323
  · decide +kernel
  · decide +kernel

private theorem prime_35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 : Nat.Prime 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 := by
  apply pocklington_prime 325 35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081 2 306312650518838066156360 [(117504538593074400427737928388882587654502667373845200897650126031087933453, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_117504538593074400427737928388882587654502667373845200897650126031087933453
  · decide +kernel
  · decide +kernel

private theorem prime_76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 : Nat.Prime 76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 := by
  apply pocklington_prime 326 76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789 3 107028301049104174417604 [(714696272793328144398266086141957836924682538824991661733398808429300038647, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_714696272793328144398266086141957836924682538824991661733398808429300038647
  · decide +kernel
  · decide +kernel

private theorem prime_1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 : Nat.Prime 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 := by
  apply pocklington_prime 340 1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117 3 49236 [(35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_35993126664437718810407630916759088734323436637974385714486768965109218225994573424912131172711081
  · decide +kernel
  · decide +kernel

private theorem prime_140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153 : Nat.Prime 140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153 := by
  apply pocklington_plus 346 140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153 5 1189979493698341317759239440885862 (70401127746718591982508256738171428749493869532210513191546785372161857888441640577209498968944566813575, 70401127746718591982508256738171428749493869532210513191546785372161857888441640577209498968944566813576) [(9758097142855842526436021, 1), (12125649124004480225520284637217137450334954727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_9758097142855842526436021
    · exact prime_12125649124004480225520284637217137450334954727
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

private theorem prime_231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 : Nat.Prime 231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 := by
  apply pocklington_prime 347 231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997 3 182427434788626762469085922560675878287738604 [(1267414748406860844837814708626360987524116889239516863392899, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1267414748406860844837814708626360987524116889239516863392899
  · decide +kernel
  · decide +kernel

private theorem prime_1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313 : Nat.Prime 1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313 := by
  apply pocklington_prime 380 1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313 5 784637716923335095479473677900958302012794430558004314113 [(2, 190)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_2
  · decide +kernel
  · decide +kernel

private theorem case_373_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 373 ∣ p - 1 → 4 * 373 ∣ q - 1 →
      p * q ∣ 2 ^ 373 - 2 ^ ((373 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1493, 1), (6996402304983061, 1), (368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1493
    · exact prime_6996402304983061
    · exact prime_368369611799940446768423995249736531020438623110694148118590026541052243923101573202476429301
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_373_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 373 ∣ p - 1 → 4 * 373 ∣ q - 1 →
      p * q ∣ 2 ^ 373 + 2 ^ ((373 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(10856405213, 1), (1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_10856405213
    · exact prime_1772157584450255523349230115817550492923148726307306855038470556766117468575068817148973690419602784117
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · decide +kernel

private theorem case_379_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 379 ∣ p - 1 → 4 * 379 ∣ q - 1 →
      p * q ∣ 2 ^ 379 - 2 ^ ((379 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (4549, 1), (10219357, 1), (273417303839929, 1), (19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_4549
    · exact prime_10219357
    · exact prime_273417303839929
    · exact prime_19374604600475631905788312572374943948829658143534071951076650300376107132677427609991909
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_379_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 379 ∣ p - 1 → 4 * 379 ∣ q - 1 →
      p * q ∣ 2 ^ 379 + 2 ^ ((379 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact prime_1231312693637327475383720003129487931408741852202045208374953444316525475550246778962497737069179202636323133325313
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    decide +kernel

private theorem case_381_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 381 ∣ p - 1 → 4 * 381 ∣ q - 1 →
      p * q ∣ 2 ^ 381 - 2 ^ ((381 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (18797, 1), (72118729, 1), (2792688414613, 1), (8988357880501, 1), (198168459411337, 1), (146077849095258012979038455861030312917057687842761187789973177, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_18797
    · exact prime_72118729
    · exact prime_2792688414613
    · exact prime_8988357880501
    · exact prime_198168459411337
    · exact prime_146077849095258012979038455861030312917057687842761187789973177
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_381_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 381 ∣ p - 1 → 4 * 381 ∣ q - 1 →
      p * q ∣ 2 ^ 381 + 2 ^ ((381 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (509, 1), (26417, 1), (124347733, 1), (140385293, 1), (118996959723157, 1), (64502434019215168363033, 1), (90133566917913517709497, 1), (2333058913172380761753692385973, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_509
    · exact prime_26417
    · exact prime_124347733
    · exact prime_140385293
    · exact prime_118996959723157
    · exact prime_64502434019215168363033
    · exact prime_90133566917913517709497
    · exact prime_2333058913172380761753692385973
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_397_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 397 ∣ p - 1 → 4 * 397 ∣ q - 1 →
      p * q ∣ 2 ^ 397 - 2 ^ ((397 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (11117, 1), (70290725429, 1), (296904314911204768361866863639017, 1), (278250615653964496453789380561052231353575125393909944975170902735006837, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_11117
    · exact prime_70290725429
    · exact prime_296904314911204768361866863639017
    · exact prime_278250615653964496453789380561052231353575125393909944975170902735006837
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_397_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 397 ∣ p - 1 → 4 * 397 ∣ q - 1 →
      p * q ∣ 2 ^ 397 + 2 ^ ((397 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(14293, 1), (25409, 1), (6312301, 1), (140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_14293
    · exact prime_25409
    · exact prime_6312301
    · exact prime_140802255493437183965016513476342857498987739064421026383093570744323715776883281154418997937889133627153
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_399_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 399 ∣ p - 1 → 4 * 399 ∣ q - 1 →
      p * q ∣ 2 ^ 399 - 2 ^ ((399 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (113, 1), (1429, 1), (2129, 1), (25537, 1), (131101, 1), (160969, 1), (525313, 1), (568177, 1), (12828649, 1), (104038692997, 1), (126848469231149, 1), (679253585011429, 1), (84350684843543413, 1), (185155691294150619421, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_113
    · exact prime_1429
    · exact prime_2129
    · exact prime_25537
    · exact prime_131101
    · exact prime_160969
    · exact prime_525313
    · exact prime_568177
    · exact prime_12828649
    · exact prime_104038692997
    · exact prime_126848469231149
    · exact prime_679253585011429
    · exact prime_84350684843543413
    · exact prime_185155691294150619421
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_399_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 399 ∣ p - 1 → 4 * 399 ∣ q - 1 →
      p * q ∣ 2 ^ 399 + 2 ^ ((399 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (229, 1), (457, 1), (1597, 1), (14449, 1), (186733, 1), (275415303169, 1), (3713714829105113122459933, 1), (449329386292232535250647435097, 1), (42965845405183475755389522097684729, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_229
    · exact prime_457
    · exact prime_1597
    · exact prime_14449
    · exact prime_186733
    · exact prime_275415303169
    · exact prime_3713714829105113122459933
    · exact prime_449329386292232535250647435097
    · exact prime_42965845405183475755389522097684729
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_403_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 403 ∣ p - 1 → 4 * 403 ∣ q - 1 →
      p * q ∣ 2 ^ 403 - 2 ^ ((403 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1613, 1), (8681, 1), (25793, 1), (49477, 1), (231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1613
    · exact prime_8681
    · exact prime_25793
    · exact prime_49477
    · exact prime_231211221365136401660508426634634156276006399514316762272841324333642070061489755389098909697453461772997
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_403_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 403 ∣ p - 1 → 4 * 403 ∣ q - 1 →
      p * q ∣ 2 ^ 403 + 2 ^ ((403 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(53, 1), (157, 1), (5581, 1), (384773, 1), (3604799537, 1), (24829930066167773, 1), (207728898616807400249, 1), (7083216645267849385001, 1), (8778333171415791489415008872975671482469, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_53
    · exact prime_157
    · exact prime_5581
    · exact prime_384773
    · exact prime_3604799537
    · exact prime_24829930066167773
    · exact prime_207728898616807400249
    · exact prime_7083216645267849385001
    · exact prime_8778333171415791489415008872975671482469
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_409_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 409 ∣ p - 1 → 4 * 409 ∣ q - 1 →
      p * q ∣ 2 ^ 409 - 2 ^ ((409 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(1637, 1), (9817, 1), (8878514532229, 1), (694786550303622241850993, 1), (13336720310605842975259952816448849283990680938489330771771124722348868478590337, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_1637
    · exact prime_9817
    · exact prime_8878514532229
    · exact prime_694786550303622241850993
    · exact prime_13336720310605842975259952816448849283990680938489330771771124722348868478590337
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_409_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 409 ∣ p - 1 → 4 * 409 ∣ q - 1 →
      p * q ∣ 2 ^ 409 + 2 ^ ((409 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (4909, 1), (1531297, 1), (1856861, 1), (2920693541, 1), (348355901370793093, 1), (18619036413957272264883441567192329032271546458004763406349665089689393272516381, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_4909
    · exact prime_1531297
    · exact prime_1856861
    · exact prime_2920693541
    · exact prime_348355901370793093
    · exact prime_18619036413957272264883441567192329032271546458004763406349665089689393272516381
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_417_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 417 ∣ p - 1 → 4 * 417 ∣ q - 1 →
      p * q ∣ 2 ^ 417 - 2 ^ ((417 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(13, 1), (557, 1), (1669, 1), (10009, 1), (8468437, 1), (575563253225402647909054046710513, 1), (458830307187721731781832219556946069, 1), (1251163891299967635860272509229764287909, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_13
    · exact prime_557
    · exact prime_1669
    · exact prime_10009
    · exact prime_8468437
    · exact prime_575563253225402647909054046710513
    · exact prime_458830307187721731781832219556946069
    · exact prime_1251163891299967635860272509229764287909
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_417_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 417 ∣ p - 1 → 4 * 417 ∣ q - 1 →
      p * q ∣ 2 ^ 417 + 2 ^ ((417 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (1408349, 1), (15736774913, 1), (61941520273, 1), (492717674609, 1), (2635018202833, 1), (12763660054721, 1), (2975591535078494718909305165623136593204335955651117007329441, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_1408349
    · exact prime_15736774913
    · exact prime_61941520273
    · exact prime_492717674609
    · exact prime_2635018202833
    · exact prime_12763660054721
    · exact prime_2975591535078494718909305165623136593204335955651117007329441
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_421_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 421 ∣ p - 1 → 4 * 421 ∣ q - 1 →
      p * q ∣ 2 ^ 421 - 2 ^ ((421 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (31142213, 1), (3457679737, 1), (164309144186724605822604107161663474799516846681, 1), (61215612744362229891517172886374051822671685076055638391932761, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_31142213
    · exact prime_3457679737
    · exact prime_164309144186724605822604107161663474799516846681
    · exact prime_61215612744362229891517172886374051822671685076055638391932761
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_421_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 421 ∣ p - 1 → 4 * 421 ∣ q - 1 →
      p * q ∣ 2 ^ 421 + 2 ^ ((421 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5442059869, 1), (13009023869226815161, 1), (76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5442059869
    · exact prime_13009023869226815161
    · exact prime_76492727843197005865284160090907981705191034057044790706811662471390236362642040538238425917141789
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_427_L :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 427 ∣ p - 1 → 4 * 427 ∣ q - 1 →
      p * q ∣ 2 ^ 427 - 2 ^ ((427 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(5, 1), (29, 1), (733, 1), (1709, 1), (117955793453, 1), (368140581013, 1), (58173423339751902869230813472914416283229, 1), (755329623338365767690003976874558819319370593128035091773, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_733
    · exact prime_1709
    · exact prime_117955793453
    · exact prime_368140581013
    · exact prime_58173423339751902869230813472914416283229
    · exact prime_755329623338365767690003976874558819319370593128035091773
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem case_427_M :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 427 ∣ p - 1 → 4 * 427 ∣ q - 1 →
      p * q ∣ 2 ^ 427 + 2 ^ ((427 + 1) / 2) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_branch [(113, 1), (3456749, 1), (5124001, 1), (667055378149, 1), (7008531058606134366351354208075730417605687061, 1), (37039384484592776011496295016981622297628544025851992941, 1)]
  · decide +kernel
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_113
    · exact prime_3456749
    · exact prime_5124001
    · exact prime_667055378149
    · exact prime_7008531058606134366351354208075730417605687061
    · exact prime_37039384484592776011496295016981622297628544025851992941
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 53, 59, 131, 137, 149, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_block : ∀ k : Fin 64,
    let m := k.val + 368
    m % 2 = 1 → ¬ 9 ∣ m → (∀ r ∈ badPrimes, ¬ r ∣ m) → m ∈ [373, 379, 381, 397, 399, 403, 409, 417, 421, 427] := by
  decide +kernel

theorem window : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro m p q n hm hm9 hmr hlo hhi hp hq hpq hmod hmp hmq hbranch
  have hbad : ∀ r ∈ badPrimes, ¬ r ∣ m := by
    intro r hr hrd
    obtain ⟨hrp, hr3, hrmod⟩ := badPrimes_prop r hr
    rcases hmr r hrp hrd with h | h
    · exact hr3 h
    · exact hrmod h
  have hh := valid_block ⟨m - 368, by omega⟩
  change (m - 368 + 368) % 2 = 1 → ¬ 9 ∣ m - 368 + 368 →
    (∀ r ∈ badPrimes, ¬ r ∣ m - 368 + 368) →
    m - 368 + 368 ∈ [373, 379, 381, 397, 399, 403, 409, 417, 421, 427] at hh
  rw [show m - 368 + 368 = m by omega] at hh
  specialize hh hm hm9 hbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hbranch with hL | hM
    · exact case_373_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_373_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_379_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_379_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_381_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_381_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_397_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_397_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_399_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_399_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_403_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_403_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_409_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_409_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_417_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_417_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_421_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_421_M p q n hp hq hpq hmod hmp hmq hM
  · rcases hbranch with hL | hM
    · exact case_427_L p q n hp hq hpq hmod hmp hmq hL
    · exact case_427_M p q n hp hq hpq hmod hmp hmq hM

end OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := OMA.P_mo_239499_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1.window
