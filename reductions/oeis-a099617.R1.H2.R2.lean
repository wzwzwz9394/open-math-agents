import OMAReductions.R_oeis_a099617_R1

-- Reduction oeis-a099617.R1.H2.R2 of step oeis-a099617.R1.H2
-- Credit: @thematthewdunlop-cpu

/-!
For odd N = pm, p prime, a failure at composite N forces a congruence
modulo p³ involving just two sums of length p. On m = r + t(p-1) the
test is affine in t, with coefficients depending only on p and r.
For example, p = 1093 and r = 363 give the constant 215 p² modulo p³,
which the test modulo p² would miss.

H1 is the finite moment identity for the zigzag recurrence. H2 is the
cubic congruence. H3 handles all residues r ≤ 15, uniformly in the
prime, including the pairs (691,11) and (3617,15).
H4 is a nonvanishing problem only on exceptional
progressions. It involves no zigzag numbers. Its finite differences
use just pd distinct bases, where d = 1 + v_p((N-1)!), because each
application of a forward difference of step p extracts a factor of p.
-/

namespace OMA.R_oeis_a099617_R1_H2_R2

open Finset

/-- Divisibility of odd zigzag numbers detected by a finite alternating sum. -/
def H1 : Prop :=
  ∀ E : ℕ → ℕ, E 0 = 1 → E 1 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j)) →
    ∀ n q : ℕ, Odd n → Odd q →
      (q ∣ E n ↔ (∑ j ∈ range q, (-1 : ZMod q)^j * (2 * (j : ZMod q))^n) = 0)

/-- The cubic obstruction on each cofactor progression is affine. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → Odd p → Odd m →
    let U := fun s : ℕ => ∑ j ∈ range p, (-1 : ZMod (p^3))^j *
      (2 * (j : ZMod (p^3)))^(p*s)
    let r := m % (p-1)
    let t := m / (p-1)
    (∑ j ∈ range (p^3), (-1 : ZMod (p^3))^j * (2 * (j : ZMod (p^3)))^(p*m)) =
      U r + t * (U (r+(p-1)) - U r)

/-- The small residues left by the recurrence are ruled out modulo p². -/
def H3 : Prop :=
  ∀ E : ℕ → ℕ, E 0 = 1 → E 1 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      2 * E (m + 1) = ∑ j ∈ range (m + 1), m.choose j * E j * E (m - j)) →
    ∀ p r : ℕ, p.Prime → Odd p → Odd r → r < p-1 → r ≤ 15 → p ∣ E r →
      (∑ j ∈ range p, (-1 : ZMod (p^2))^j * (2 * (j : ZMod (p^2)))^(p*r)) ≠ 0

/-- The remaining arithmetic problem, restricted by two short sums. -/
def H4 : Prop :=
  ∀ p m : ℕ, p.Prime → Odd p → Odd m → 17 ≤ m % (p-1) →
    let U := fun s : ℕ => ∑ j ∈ range p, (-1 : ZMod (p^3))^j *
      (2 * (j : ZMod (p^3)))^(p*s)
    let r := m % (p-1)
    let t := m / (p-1)
    U r + t * (U (r+(p-1)) - U r) = 0 →
    let d := ((p*m-1).factorial).factorization p + 1
    let f := fun a : ℕ => (2 * (a : ZMod (p^d)))^(p*m)
    (∑ i ∈ range d, (-1 : ZMod (p^d))^i * 2^(d-i) *
      ∑ j ∈ range p, (-1 : ZMod (p^d))^j * (fwdDiff p)^[i] f j) ≠ 0

section

open Polynomial

/-- For any polynomial over any commutative ring the d-th difference of
step p is p^d times another polynomial, even if p is a zero divisor. -/
private lemma difference_poly {R : Type*} [CommRing R] (p d : ℕ) (P : R[X]) :
    ∃ Q : R[X], ∀ j : ℕ, (fwdDiff p)^[d] (fun a : ℕ => P.eval (a : R)) j =
      (p : R)^d * Q.eval (j : R) := by
  induction d with
  | zero =>
    exact ⟨P, fun j => by simp⟩
  | succ d ih =>
    obtain ⟨Q, hQ⟩ := ih
    have hd := Polynomial.sub_dvd_eval_sub (X + C (p : R)) X (Q.map C)
    rw [add_sub_cancel_left, eval_map, eval_map] at hd
    change C (p : R) ∣ Q.comp (X + C (p : R)) - Q.comp X at hd
    rw [comp_X] at hd
    obtain ⟨T, hT⟩ := hd
    refine ⟨T, fun j => ?_⟩
    have he := congrArg (fun S : R[X] => S.eval (j : R)) hT
    rw [eval_sub, eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_C] at he
    rw [Function.iterate_succ_apply', fwdDiff, hQ, hQ, Nat.cast_add, ← mul_sub,
      he, pow_succ, mul_assoc]

private lemma vanishing (p d n : ℕ) :
    (fwdDiff p)^[d] (fun a : ℕ => (2 * (a : ZMod (p^d)))^n) = 0 := by
  obtain ⟨Q, hQ⟩ := difference_poly p d ((C 2 * X)^n : (ZMod (p^d))[X])
  funext j
  have h := hQ j
  simpa only [eval_pow, eval_mul, eval_C, eval_X, ← Nat.cast_pow, ZMod.natCast_self,
    zero_mul, Pi.zero_apply] using h

end

section

/-- Split the same alternating sum after q terms and after p terms. -/
private lemma shift_sum {R : Type*} [CommRing R] {p q : ℕ} (op : Odd p) (oq : Odd q)
    (f : ℕ → R) (hf : ∀ j, f (q+j) = f j) :
    (∑ j ∈ range q, (-1 : R)^j * fwdDiff p f j) +
      2 * (∑ j ∈ range q, (-1 : R)^j * f j) =
      2 * (∑ j ∈ range p, (-1 : R)^j * f j) := by
  have ha := sum_range_add (fun j => (-1 : R)^j * f j) q p
  have hb := sum_range_add (fun j => (-1 : R)^j * f j) p q
  rw [Nat.add_comm q p] at ha
  have he := ha.symm.trans hb
  simp only [pow_add, op.neg_one_pow, oq.neg_one_pow, hf, neg_mul, one_mul,
    sum_neg_distrib] at he
  simp only [fwdDiff, Nat.add_comm _ p, mul_sub, sum_sub_distrib]
  linear_combination he

/-- Telescope along the sequence of differences. -/
private lemma compress {R : Type*} [CommRing R] {p q : ℕ} (op : Odd p) (oq : Odd q)
    (d : ℕ) (f : ℕ → R) (hf : ∀ j, f (q+j) = f j)
    (hd : (fwdDiff p)^[d] f = 0)
    (hz : (∑ j ∈ range q, (-1 : R)^j * f j) = 0) :
    (∑ i ∈ range d, (-1 : R)^i * 2^(d-i) *
      ∑ j ∈ range p, (-1 : R)^j * (fwdDiff p)^[i] f j) = 0 := by
  let D (i : ℕ) := (fwdDiff p)^[i] f
  let A (b i : ℕ) := ∑ j ∈ range b, (-1 : R)^j * D i j
  have step (i : ℕ) : D (i+1) = fwdDiff p (D i) :=
    Function.iterate_succ_apply' _ _ _
  have per (i j : ℕ) : D i (q+j) = D i j := by
    induction i generalizing j with
    | zero => exact hf j
    | succ i ih =>
      rw [step, fwdDiff, fwdDiff, Nat.add_assoc, ih, ih]
  let g (i : ℕ) := (-1 : R)^i * 2^(d-i) * A q i
  calc
    _ = ∑ i ∈ range d, (g i - g (i+1)) := by
      refine sum_congr rfl fun i hi => ?_
      have hs : A q (i+1) + 2 * A q i = 2 * A p i := by
        unfold A
        rw [step]
        exact shift_sum op oq (D i) (per i)
      have := mem_range.mp hi
      change (-1 : R)^i * 2^(d-i) * A p i = g i - g (i+1)
      dsimp only [g]
      rw [show d-i = d-(i+1)+1 by omega, pow_succ (-1 : R), pow_succ (2 : R)]
      linear_combination -(-1 : R)^i * 2^(d-(i+1)) * hs
    _ = 0 := by
      rw [sum_range_sub']
      simp [g, A, D, hd, hz]

private lemma altLinear {R : Type*} [CommRing R] (b : ℕ) (hb : Odd b) :
    (∑ j ∈ range b, (-1 : R)^j * (2 * (j : R))) + 1 = (b : R) := by
  obtain ⟨k, rfl⟩ := hb
  induction k with
  | zero => simp
  | succ k ih =>
    have ho : Odd (2*k+1) := ⟨k,rfl⟩
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, sum_range_succ, sum_range_succ,
      pow_succ (-1 : R) (2*k+1), ho.neg_one_pow]
    push_cast at ih ⊢
    linear_combination ih

private lemma primeIndex {p : ℕ} (hp : p.Prime) (op : Odd p) :
    (∑ j ∈ range p, (-1 : ZMod p)^j * (2 * (j : ZMod p))^p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [ZMod.pow_card]
  intro h
  have hlin := altLinear (R := ZMod p) p op
  rw [h, zero_add, ZMod.natCast_self] at hlin
  exact one_ne_zero hlin

end

section

/-- The two short tests agree after projecting to modulus p². -/
private lemma short_period {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (j : ℕ) :
    (2 * (j : ZMod (p^2)))^(p*(r+(p-1))) = (2 * (j : ZMod (p^2)))^(p*r) := by
  have hh (a : ℕ) :
      (a : ZMod (p^2))^(p*(r+(p-1))) = (a : ZMod (p^2))^(p*r) := by
    rw [Nat.mul_add, pow_add]
    by_cases ha : p ∣ a
    · have hz : (a : ZMod (p^2))^(p*r) = 0 := by
        rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
        exact pow_dvd_pow_of_dvd_of_le ha (hp.two_le.trans (Nat.le_mul_of_pos_right p hr))
      rw [hz, zero_mul]
    · have hc : a.Coprime (p^2) :=
        (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr
          (hp.coprime_iff_not_dvd.mpr ha).symm
      have ht := Nat.ModEq.pow_totient hc
      rw [Nat.totient_prime_pow hp (by decide : 0 < 2), show 2-1 = 1 by rfl, pow_one] at ht
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht
      rw [Nat.cast_pow, Nat.cast_one] at h
      rw [h, mul_one]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hh (2*j)

private lemma project_short {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (t : ℕ) :
    let U := fun s : ℕ => ∑ j ∈ range p, (-1 : ZMod (p^3))^j *
      (2 * (j : ZMod (p^3)))^(p*s)
    U r + t * (U (r+(p-1)) - U r) = 0 →
      (∑ j ∈ range p, (-1 : ZMod (p^2))^j * (2 * (j : ZMod (p^2)))^(p*r)) = 0 := by
  dsimp only
  intro hz
  have h := congrArg (ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p^2))) hz
  simp only [map_add, map_mul, map_sub, map_pow, map_sum, map_neg, map_zero, map_one,
    map_ofNat, map_natCast, short_period hp hr, sub_self, mul_zero, add_zero] at h
  exact h

private lemma project_prime {p r : ℕ} (hp : p.Prime)
    (hz : (∑ j ∈ range p, (-1 : ZMod (p^2))^j * (2 * (j : ZMod (p^2)))^(p*r)) = 0) :
    (∑ j ∈ range p, (-1 : ZMod p)^j * (2 * (j : ZMod p))^r) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) hz
  simpa only [map_mul, map_pow, map_sum, map_neg, map_zero, map_one, map_ofNat, map_natCast,
    pow_mul, ZMod.pow_card] using h

private lemma factorial_bound {p m : ℕ} (hp : p.Prime) (hm : 3 ≤ m) :
    2 ≤ ((p*m-1).factorial).factorization p := by
  have hle : p*2 ≤ p*m-1 := by
    have := Nat.mul_le_mul_left p hm
    have := hp.pos
    omega
  have hf := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial hle) p
  rw [Nat.factorization_factorial_mul hp] at hf
  omega

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a099617_R1.H2 := by
  intro moments cubic small exceptional E h0 h1 recE k p _hk hp hd
  have test := moments E h0 h1 recE
  obtain ⟨m, hm⟩ := hd
  have hodd : Odd (p*m) := ⟨k, hm.symm⟩
  obtain ⟨op, om⟩ := Nat.odd_mul.mp hodd
  have heq : 2*k = p*m-1 := by omega
  rw [hm, heq]
  by_cases hsmall : m = 1
  · subst m
    rw [mul_one]
    have hn : ¬ p ∣ E p := fun h => primeIndex hp op ((test p p op op).mp h)
    rw [Nat.factorization_eq_zero_of_not_dvd hn]
    exact Nat.zero_le _
  have hm3 : 3 ≤ m := by obtain ⟨a, ha⟩ := om; omega
  let d := ((p*m-1).factorial).factorization p + 1
  have hd3 : 3 ≤ d := Nat.succ_le_succ (factorial_bound hp hm3)
  by_contra! hbad
  have hne : E (p*m) ≠ 0 := by
    intro hz
    rw [hz, Nat.factorization_zero] at hbad
    exact Nat.not_lt_zero _ hbad
  have hpow : p^d ∣ E (p*m) := (hp.pow_dvd_iff_le_factorization hne).mpr hbad
  have hcube : p^3 ∣ E (p*m) := (pow_dvd_pow p hd3).trans hpow
  have htest := (test (p*m) (p^3) hodd (op.pow (n := 3))).mp hcube
  rw [cubic p m hp op om] at htest
  have hor : Odd (m % (p-1)) := by
    have ht : 2 ∣ p-1 := by have := Nat.odd_iff.mp op; omega
    rw [Nat.odd_iff, Nat.mod_mod_of_dvd m ht]
    exact Nat.odd_iff.mp om
  have hr := Nat.odd_iff.mp hor
  by_cases hs : m % (p-1) ≤ 15
  · have hz := project_short (r := m % (p-1)) hp (by omega) (m/(p-1)) htest
    have hv := (test _ _ hor op).mpr (project_prime hp hz)
    exact small E h0 h1 recE p _ hp op hor (Nat.mod_lt m (by have := hp.two_le; omega)) hs hv hz
  have hlong := (test (p*m) (p^d) hodd (op.pow (n := d))).mp hpow
  apply exceptional p m hp op om (by omega) htest
  exact compress op (op.pow (n := d)) d (fun a : ℕ => (2 * (a : ZMod (p^d)))^(p*m))
    (fun j => by rw [Nat.cast_add, ZMod.natCast_self, zero_add])
    (vanishing p d (p*m)) hlong

end OMA.R_oeis_a099617_R1_H2_R2
