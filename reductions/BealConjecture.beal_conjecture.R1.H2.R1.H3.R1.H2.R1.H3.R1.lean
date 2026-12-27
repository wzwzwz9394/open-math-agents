import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @Cylonyx

/-!
At reciprocal sum greater than one half, distinct prime exponents leave
five unordered pairs. In the remaining range, the square of the product
of the bases is less than the powered output. In both ranges, keeping
the next parity-dependent residues gives constraints modulo 16 or 32.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1

private theorem product_lower {p q d e : ℕ} (hp : 4 ≤ p) (hq : 4 ≤ q)
    (hd : d ≤ p - 4) (he : e ≤ q - 4) (hde : 16 ≤ d * e) :
    4 * (p + q) ≤ p * q := by
  have hle : 16 ≤ (p - 4) * (q - 4) := hde.trans (Nat.mul_le_mul hd he)
  calc
    4 * (p + q) = 4 * ((p - 4) + (q - 4)) + 32 := by omega
    _ ≤ (p - 4) * (q - 4) + 4 * ((p - 4) + (q - 4)) + 16 := by omega
    _ = ((p - 4) + 4) * ((q - 4) + 4) := by ring
    _ = p * q := by rw [Nat.sub_add_cancel hp, Nat.sub_add_cancel hq]

private theorem small_pairs {p q : ℕ} (hp : 5 ≤ p) (hq : 5 ≤ q)
    (h : p * q < 4 * (p + q)) : p ≤ 19 ∧ q ≤ 19 ∧ (p ≤ 7 ∨ q ≤ 7) := by
  have hnp : p ≤ 19 := by
    by_contra! hp'
    exact (not_le_of_gt h) (product_lower (d := 16) (e := 1)
      (by omega) (by omega) (by omega) (by omega) (by decide))
  have hnq : q ≤ 19 := by
    by_contra! hq'
    exact (not_le_of_gt h) (product_lower (d := 1) (e := 16)
      (by omega) (by omega) (by omega) (by omega) (by decide))
  refine ⟨hnp, hnq, ?_⟩
  by_contra! hc
  exact (not_le_of_gt h) (product_lower (d := 4) (e := 4)
    (by omega) (by omega) (by omega) (by omega) (by decide))

-- Specialization of the product and radical estimates in BealLean.AbcQuality.
private theorem square_product_lt {A B C p q : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hp : 0 < p)
    (hlarge : 4 * (p + q) ≤ p * q) (heq : A ^ 4 + B ^ p = C ^ q) :
    (A * B * C) ^ 2 < C ^ q := by
  have htopA : A ^ 4 < C ^ q := by
    have := pow_pos hB p
    omega
  have htopB : B ^ p < C ^ q := by
    have := pow_pos hA 4
    omega
  have hpowA : A ^ (4 * p) < C ^ (q * p) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left htopA hp.ne'
  have hpowB : B ^ (4 * p) < C ^ (q * 4) := by
    rw [Nat.mul_comm 4 p, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left htopB (by decide)
  have hpow : (A * B * C) ^ (4 * p) < C ^ (q * p + q * 4 + 4 * p) := by
    calc
      (A * B * C) ^ (4 * p) = A ^ (4 * p) * B ^ (4 * p) * C ^ (4 * p) := by
        rw [mul_pow, mul_pow]
      _ < C ^ (q * p) * C ^ (q * 4) * C ^ (4 * p) := by
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt hpowA hpowB)
          le_rfl (pow_pos hC _)
      _ = C ^ (q * p + q * 4 + 4 * p) := by rw [← pow_add, ← pow_add]
  have hexp : (q * p + q * 4 + 4 * p) * 2 ≤ q * (4 * p) := by
    nlinarith only [hlarge]
  by_contra! hle
  have hbad : C ^ (q * (4 * p)) < C ^ (q * (4 * p)) := by
    calc
      C ^ (q * (4 * p)) = (C ^ q) ^ (4 * p) := by rw [pow_mul]
      _ ≤ ((A * B * C) ^ 2) ^ (4 * p) := Nat.pow_le_pow_left hle _
      _ = ((A * B * C) ^ (4 * p)) ^ 2 := pow_right_comm _ _ _
      _ < (C ^ (q * p + q * 4 + 4 * p)) ^ 2 := Nat.pow_lt_pow_left hpow (by decide)
      _ = C ^ ((q * p + q * 4 + 4 * p) * 2) := by rw [pow_mul]
      _ ≤ C ^ (q * (4 * p)) := Nat.pow_le_pow_right hC hexp
  exact (lt_irrefl _) hbad

private theorem even_pow_zero {a n m : ℕ} (ha : Even a) (hn : m ≤ n) :
    a ^ n ≡ 0 [MOD 2 ^ m] := by
  have hd : 2 ∣ a := even_iff_two_dvd.mp ha
  exact Nat.modEq_zero_iff_dvd.mpr
    ((pow_dvd_pow_of_dvd hd m).trans (pow_dvd_pow a hn))

private theorem odd_pow_mod32 {x n : ℕ} (hn : Odd n) (hx : x % 16 = 1 ∨ x % 16 = 15) :
    x ^ n ≡ x [MOD 32] := by
  have htable : ∀ z : ZMod 32, z.val % 16 = 1 ∨ z.val % 16 = 15 → z ^ 2 = 1 := by decide
  have hz : (x : ZMod 32).val % 16 = 1 ∨ (x : ZMod 32).val % 16 = 15 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 32)] using hx
  obtain ⟨j, hj⟩ := hn
  have hcast : (x : ZMod 32) ^ n = (x : ZMod 32) := by
    rw [show n = 2 * j + 1 by omega, pow_succ, pow_mul, htable _ hz, one_pow, one_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow] using hcast)

private theorem small_prime_table :
    ∀ a b : Fin 20, 5 ≤ a.val → 5 ≤ b.val → a.val.Prime → b.val.Prime →
      a.val ≠ b.val → a.val * b.val < 4 * (a.val + b.val) →
      (min a.val b.val, max a.val b.val) ∈
        ([(5, 7), (5, 11), (5, 13), (5, 17), (5, 19)] : List (ℕ × ℕ)) := by decide


/- Lebesgue’s square-plus-one proof, using the Gaussian argument adapted
   in PR #221976 from the earlier quartic treatment in PR #33118. -/
namespace SquarePlusOne

open Zsqrtd

private theorem fourth_of_unit (e : GaussianIntˣ) : (e:GaussianInt)^4=1 := by
  have prove (v : GaussianInt) (h : IsUnit v) : v^4=1 := by
    obtain ⟨a,b⟩ := v
    have n := (norm_eq_one_iff' (by decide) (⟨a,b⟩:GaussianInt)).mpr h
    change a*a-(-1)*b*b=1 at n
    have al : -1≤a := by nlinarith [sq_nonneg b]
    have ar : a≤1 := by nlinarith [sq_nonneg b]
    have bl : -1≤b := by nlinarith [sq_nonneg a]
    have br : b≤1 := by nlinarith [sq_nonneg a]
    interval_cases a <;> interval_cases b <;> norm_num at n <;> decide
  exact prove e e.isUnit

private theorem gaussian_square_plus_one_root {x y k : ℕ} (hy : Odd y) (hk : Odd k)
    (he : x ^ 2 + 1 = y ^ k) :
    ∃ w : GaussianInt, w ^ k = ⟨1, (x : ℤ)⟩ := by
  let _ := IsBezout.toGCDDomain GaussianInt
  let z : GaussianInt := ⟨1, (x : ℤ)⟩
  have hcop : IsCoprime ((y : GaussianInt) ^ k) 2 := by
    have hc := (Nat.coprime_two_right.mpr hy).isCoprime
    simpa using (hc.pow_left (m := k)).map (Int.castRingHom GaussianInt)
  have hnorm : z.norm = (y : ℤ) ^ k := by
    have h : (x : ℤ) ^ 2 + 1 = (y : ℤ) ^ k := by exact_mod_cast he
    simp only [norm_def, z]
    linear_combination h
  have hfac : z * star z = (y : GaussianInt) ^ k := by
    rw [← norm_eq_mul_conj, hnorm, Int.cast_pow]
    rfl
  have hsum : z + star z = 2 := by
    apply Zsqrtd.ext <;> simp [z]
  have hrel : IsRelPrime z (star z) := by
    intro d hd hs
    apply hcop.isRelPrime
    · rw [← hfac]
      exact hd.trans (dvd_mul_right _ _)
    · exact hsum ▸ dvd_add hd hs
  obtain ⟨d, e, heq⟩ := exists_associated_pow_of_mul_eq_pow
    (gcd_isUnit_iff_isRelPrime.mpr hrel) hfac
  refine ⟨d * (e : GaussianInt) ^ k, ?_⟩
  have heroot : ((e : GaussianInt) ^ k) ^ k = e := by
    obtain ⟨j, rfl⟩ := hk
    rw [← pow_mul, show (2*j+1)*(2*j+1) = 4*(j*j+j)+1 by ring,
      pow_succ, pow_mul, fourth_of_unit, one_pow, one_mul]
  simpa only [mul_pow, heroot, z] using heq

private theorem re_dvd_odd_pow_re (z : GaussianInt) (k : ℕ) :
    z.re ∣ (z ^ (2 * k + 1)).re := by
  have hi : z.re ∣ (z ^ (2 * k)).im := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, im_mul, pow_two, im_mul]
      exact dvd_add (dvd_mul_of_dvd_right
        (dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)) _) (dvd_mul_of_dvd_left ih _)
  rw [pow_succ, re_mul]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hi _) _)

private theorem mul_coords (a b c d : ℤ) :
    Zsqrtd.mk (d := -1) a b * Zsqrtd.mk (d := -1) c d =
      Zsqrtd.mk (d := -1) (a*c-b*d) (a*d+b*c) := by
  apply Zsqrtd.ext <;> dsimp
  ring

/-- Squaring doubles the scale of the first nonzero real correction. Its
coefficient stays odd, which prevents cancellation in the last multiplication. -/
private theorem even_power_shape (h : ℤ) (k : ℕ) (hk : 0 < k) :
    ∃ s a b : ℤ, 0 < s ∧ (Zsqrtd.mk (d := -1) 1 (2*h))^(2*k) =
      Zsqrtd.mk (d := -1) (1+4*s*h^2*(2*a+1)) (4*s*h*b) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases one : k=1
    · subst k
      refine ⟨1,-1,1,by decide,?_⟩
      rw [show 2*1=2 by decide,sq (Zsqrtd.mk (d := -1) 1 (2*h)),mul_coords]
      apply Zsqrtd.ext <;> dsimp <;> ring
    · let m := k/2
      have hm : 0 < m := by dsimp [m]; omega
      obtain ⟨s,a,b,hs,old⟩ := ih m (by dsimp [m]; omega) hm
      let A := a+s*(h^2*(2*a+1)^2-b^2)
      let B := b*(1+4*s*h^2*(2*a+1))
      have dbl : (Zsqrtd.mk (d := -1) 1 (2*h))^(2*(2*m)) =
          Zsqrtd.mk (d := -1) (1+4*(2*s)*h^2*(2*A+1)) (4*(2*s)*h*B) := by
        rw [show 2*(2*m)=(2*m)*2 by omega,pow_mul,old,sq,mul_coords]
        dsimp [A,B]
        congr 1 <;> ring
      have halves : k=2*m ∨ k=2*m+1 := by dsimp [m]; omega
      rcases halves with eq | eq
      · exact ⟨2*s,A,B,by omega,eq ▸ dbl⟩
      · refine ⟨1,s*(2*A+1)*(1-4*h^2)-1-4*s*B,
            1+8*s*h^2*(2*A+1)+2*s*B*(1-4*h^2),by decide,?_⟩
        rw [show 2*k=2*(2*m)+2 by omega, pow_add, dbl,
          sq (Zsqrtd.mk (d := -1) 1 (2*h)), mul_coords, mul_coords]
        congr 1 <;> ring

private theorem odd_power_real {h : ℤ} (hh : h ≠ 0) {k : ℕ} (hk : 0 < k) :
    let w := (Zsqrtd.mk (d := -1) 1 (2*h))^(2*k+1)
    w.re ≠ 1 ∧ w.re ≠ -1 := by
  obtain ⟨s,a,b,hs,shape⟩ := even_power_shape h k hk
  rw [pow_succ,shape,mul_coords]
  dsimp
  have hn : 2*a+1-2*b ≠ 0 := by omega
  have realpart : (1+4*s*h^2*(2*a+1))*1-4*s*h*b*(2*h) =
      1+4*(s*h^2*(2*a+1-2*b)) := by ring
  rw [realpart]
  have : s*h^2*(2*a+1-2*b) ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (pow_ne_zero _ hh)) hn
  omega

/-- A nonzero even square plus one cannot equal an odd power of an odd base. -/
theorem square_plus_one_ne_odd_pow {x y n : ℕ} (hx : 0 < x) (ex : Even x)
    (hy : Odd y) (hn : 2 < n) (odd : Odd n) : x ^ 2 + 1 ≠ y ^ n := by
  intro he
  obtain ⟨z, power⟩ := gaussian_square_plus_one_root hy odd he
  obtain ⟨k,pk⟩ := odd
  have hk : 0<k := by omega
  have hz : z ^ (2*k+1) = Zsqrtd.mk (d := -1) 1 (x : ℤ) := by
    simpa only [pk] using power
  have div : z.re ∣ 1 := by simpa only [hz] using re_dvd_odd_pow_re z k
  have signs := Int.isUnit_iff.mp (isUnit_of_dvd_one div)
  have norm : z.norm^(2*k+1) = 1+(x:ℤ)^2 := by
    change (Zsqrtd.normMonoidHom z)^(2*k+1) = _
    rw [←map_pow,hz]
    change 1*1-(-1:ℤ)*(x:ℤ)*(x:ℤ) = _
    ring
  have normOdd : Odd z.norm := (Int.odd_pow' (by omega : 2*k+1 ≠ 0)).mp (by
    obtain ⟨j,hj⟩ := ex
    rw [norm,hj]
    exact ⟨2*(j:ℤ)^2,by push_cast; ring⟩)
  have eb : Even z.im := by
    obtain ⟨j,even | odd⟩ := Int.even_or_odd' z.im
    · exact ⟨j,by omega⟩
    · obtain ⟨t,ht⟩ := normOdd
      change z.re*z.re-(-1)*z.im*z.im=2*t+1 at ht
      rcases signs with unit | unit <;> rw [unit,odd] at ht <;> ring_nf at ht <;> omega
  obtain ⟨h,hh⟩ := eb
  have him : z.im=2*h := by omega
  have hne : h ≠ 0 := by
    rintro rfl
    have zeq : z=(z.re:GaussianInt) := Zsqrtd.ext (by simp) (by simp [him])
    have bad := congrArg Zsqrtd.im hz
    rw [zeq,←Int.cast_pow,Zsqrtd.im_intCast] at bad
    change 0=(x:ℤ) at bad
    omega
  rcases signs with pos | neg
  · have zeq : z=Zsqrtd.mk (d := -1) 1 (2*h) := Zsqrtd.ext pos him
    exact (odd_power_real hne hk).1 (by rw [←zeq,hz])
  · have zeq : -z=Zsqrtd.mk (d := -1) 1 (2*(-h)) :=
      Zsqrtd.ext (by change -z.re=1; omega) (by change -z.im=2*(-h); omega)
    apply (odd_power_real (neg_ne_zero.mpr hne) hk).2
    rw [←zeq,(show Odd (2*k+1) from ⟨k,rfl⟩).neg_pow,hz]
    rfl

end SquarePlusOne

/-- The five unordered prime pairs above reciprocal sum one half. -/
def H1 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → 1 < B → C ≠ 0 →
    5 ≤ p → p.Prime → 5 ≤ q → q.Prime → p ≠ q →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) → (Even B → C % 16 = 1) → (Even C → B % 16 = 15) →
    (Even A → B ^ p % 16 = C ^ q % 16) →
    (Even B → C % 32 = A ^ 4 % 32) → (Even C → (A ^ 4 + B) % 32 = 0) →
    (min p q, max p q) ∈ ([(5, 7), (5, 11), (5, 13), (5, 17), (5, 19)] : List (ℕ × ℕ)) →
    A ^ 4 + B ^ p ≠ C ^ q

/-- The complementary range with the strict square product bound. -/
def H2 : Prop :=
  ∀ A B C p q : ℕ, A ≠ 0 → 1 < B → C ≠ 0 →
    5 ≤ p → p.Prime → 5 ≤ q → q.Prime → p ≠ q →
    Nat.gcd A B = 1 → (A.Coprime C ∧ B.Coprime C) →
    (2 ≤ C ∧ 2 ≤ max A B) →
    ((Even A ∧ Odd B ∧ Odd C) ∨ (Odd A ∧ Even B ∧ Odd C) ∨ (Odd A ∧ Odd B ∧ Even C)) →
    (Even A → B % 8 = C % 8) → (Even B → C % 16 = 1) → (Even C → B % 16 = 15) →
    (Even A → B ^ p % 16 = C ^ q % 16) →
    (Even B → C % 32 = A ^ 4 % 32) → (Even C → (A ^ 4 + B) % 32 = 0) →
    4 * (p + q) ≤ p * q → (A * B * C) ^ 2 < C ^ q →
    A ^ 4 + B ^ p ≠ C ^ q

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro hsmall hlarge A B C p q hA hB hC hp hpp hq hqp hpq hab hcop hsize hpar hEvenA hEvenB hEvenC he
  have hpOdd := hpp.odd_of_ne_two (by omega)
  have hqOdd := hqp.odd_of_ne_two (by omega)
  have hBgt : 1 < B := by
    by_contra! hsmallB
    have hunit : B = 1 := by omega
    have hpair : Even A ∧ Odd C := by
      rcases hpar with ⟨hae, _, hco⟩ | ⟨_, hbe, _⟩ | ⟨_, _, hce⟩
      · exact ⟨hae, hco⟩
      · exact ((by decide : ¬ Even (1 : ℕ)) (hunit ▸ hbe)).elim
      · have hres := hEvenC hce
        simp [hunit] at hres
    have hunitEq : A ^ 4 + 1 = C ^ q := by simpa only [hunit, one_pow] using he
    apply SquarePlusOne.square_plus_one_ne_odd_pow (x := A ^ 2)
      (pow_pos (Nat.pos_of_ne_zero hA) 2) (hpair.1.pow_of_ne_zero (by decide))
      hpair.2 (show 2 < q by omega) (hqp.odd_of_ne_two (by omega))
    rwa [← pow_mul]
  have hA16 (ha : Even A) : B ^ p % 16 = C ^ q % 16 := by
    have hzero := even_pow_zero (n := 4) (m := 4) ha (by decide)
    have hh := hzero.add (Nat.ModEq.refl (B ^ p))
    rw [he, zero_add] at hh
    exact hh.symm
  have hB32 (hb : Even B) : C % 32 = A ^ 4 % 32 := by
    have hzero := even_pow_zero (n := p) (m := 5) hb hp
    have hh := (Nat.ModEq.refl (A ^ 4)).add hzero
    rw [he, add_zero] at hh
    exact (odd_pow_mod32 hqOdd (Or.inl (hEvenB hb))).symm.trans hh
  have hC32 (hc : Even C) : (A ^ 4 + B) % 32 = 0 := by
    have hzero := even_pow_zero (n := q) (m := 5) hc hq
    have hh := (Nat.ModEq.refl (A ^ 4)).add (odd_pow_mod32 hpOdd (Or.inr (hEvenC hc)))
    rw [he] at hh
    exact hh.symm.trans hzero
  by_cases hexp : p * q < 4 * (p + q)
  · obtain ⟨hp19, hq19, _⟩ := small_pairs hp hq hexp
    have hpair := small_prime_table ⟨p, by omega⟩ ⟨q, by omega⟩ hp hq hpp hqp hpq hexp
    exact hsmall A B C p q hA hBgt hC hp hpp hq hqp hpq hab hcop hsize hpar
      hEvenA hEvenB hEvenC hA16 hB32 hC32 hpair he
  · have hle := Nat.le_of_not_gt hexp
    have hprod := square_product_lt (Nat.pos_of_ne_zero hA) (Nat.pos_of_ne_zero hB)
      (Nat.pos_of_ne_zero hC) (by omega : 0 < p) hle he
    exact hlarge A B C p q hA hBgt hC hp hpp hq hqp hpq hab hcop hsize hpar
      hEvenA hEvenB hEvenC hA16 hB32 hC32 hle hprod he

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H3_R1_H2_R1_H3_R1
