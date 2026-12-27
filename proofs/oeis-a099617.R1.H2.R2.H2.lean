import OMAReductions.R_oeis_a099617_R1_H2_R2

-- Credit: @thematthewdunlop-cpu

/-!
A cubic test for every odd-index multiple of an odd prime.
The binomial theorem makes each p-term block affine in its shift.
Reflection identifies shifts -1 and 0, so it is constant. Euler's
theorem modulo p² then gives affine dependence on the cofactor.
-/

open Finset

namespace CubicMoment

private lemma binomial_linear {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    (x h : R) (h2 : (n : R) * h^2 = 0) (h3 : h^3 = 0) :
    (x+h)^n = x^n + (n : R) * h * x^(n-1) := by
  have hn' := Nat.odd_iff.mp hn
  have hc : n.choose 2 = n * ((n-1)/2) := by
    rw [Nat.choose_two_right, Nat.mul_div_assoc _ (by omega : 2 ∣ n-1)]
  let f (i : ℕ) := h^i * x^(n-i) * (n.choose i : R)
  have htail : (∑ i ∈ range (n-1), f (2+i)) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    cases i with
    | zero =>
      dsimp only [f]
      rw [Nat.add_zero, hc, Nat.cast_mul]
      linear_combination x^(n-2) * (↑((n-1)/2) : R) * h2
    | succ i =>
      dsimp only [f]
      rw [show 2 + (i+1) = 3 + i by omega, pow_add, h3, zero_mul, zero_mul, zero_mul]
  rw [add_comm, add_pow]
  change (∑ i ∈ range (n+1), f i) = _
  rw [show n+1 = 2+(n-1) by omega, sum_range_add, htail, add_zero, sum_range_succ,
    sum_range_one]
  simp only [f, pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right,
    Nat.cast_one, mul_one, pow_one, Nat.choose_one_right]
  ring

private lemma affine {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    (x h t : R) (h2 : (n : R) * h^2 = 0) (h3 : h^3 = 0) :
    (x + t*h)^n = (1+t)*x^n - t*(x-h)^n := by
  have ht := binomial_linear hn x (t*h)
    (by rw [mul_pow, mul_left_comm, h2, mul_zero])
    (by rw [mul_pow, h3, mul_zero])
  have hm := binomial_linear hn x (-h)
    (by rw [neg_sq, h2])
    (by rw [show (-h)^3 = -(h^3) by ring, h3, neg_zero])
  rw [ht, sub_eq_add_neg x h, hm]
  ring

private lemma reflect_block {R : Type*} [CommRing R] {p n : ℕ} (op : Odd p) (hn : Odd n)
    (hz : (2 * (p : R))^n = 0) :
    (∑ j ∈ range p, (-1 : R)^j * (2 * (j : R) - 2*p)^n) =
      ∑ j ∈ range p, (-1 : R)^j * (2 * (j : R))^n := by
  let f := fun j : ℕ => (-1 : R)^j * (2 * (j : R))^n
  have hp := Nat.odd_iff.mp op
  have hn' := Nat.odd_iff.mp hn
  have he : (∑ j ∈ range p, f (j+1)) = ∑ j ∈ range p, f j := by
    have h := (sum_range_succ' f p).symm.trans (sum_range_succ f p)
    have h0 : f 0 = 0 := by simp [f, zero_pow (by omega : n ≠ 0)]
    have hlast : f p = 0 := by simp [f, hz]
    rwa [h0, hlast, add_zero, add_zero] at h
  refine Eq.trans ?_ he
  rw [← sum_range_reflect (fun j : ℕ => (-1 : R)^j * (2 * (j : R) - 2*p)^n) p]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  have hs : (-1 : R)^(p-1-j) = (-1 : R)^j := by
    by_cases ho : Odd j
    · have := Nat.odd_iff.mp ho
      rw [(Nat.odd_iff.mpr (by omega : (p-1-j)%2 = 1)).neg_one_pow, ho.neg_one_pow]
    · have hj' := Nat.not_odd_iff.mp ho
      rw [(Nat.even_iff.mpr (by omega : (p-1-j)%2 = 0)).neg_one_pow,
        (Nat.not_odd_iff_even.mp ho).neg_one_pow]
  have hx : 2 * ((p-1-j : ℕ) : R) - 2*p = -(2 * ((j+1 : ℕ) : R)) := by
    rw [Nat.cast_sub (by omega : j ≤ p-1), Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_one, Nat.cast_succ]
    ring
  dsimp only [f]
  rw [hs, hx, hn.neg_pow, pow_succ]
  ring

private lemma block {R : Type*} [CommRing R] {p n : ℕ} (op : Odd p) (hn : Odd n)
    (hn3 : 3 ≤ n) (h2 : (n : R) * (2*p)^2 = 0) (h3 : (2 * (p : R))^3 = 0) (t : R) :
    (∑ j ∈ range p, (-1 : R)^j * (2 * (j : R) + t*(2*p))^n) =
      ∑ j ∈ range p, (-1 : R)^j * (2 * (j : R))^n := by
  have hz : (2 * (p : R))^n = 0 := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn3
    rw [hd, pow_add, h3, zero_mul]
  calc
    _ = (1+t) * (∑ j ∈ range p, (-1 : R)^j * (2 * (j : R))^n) -
        t * (∑ j ∈ range p, (-1 : R)^j * (2 * (j : R) - 2*p)^n) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [affine hn _ _ t h2 h3]
      ring
    _ = _ := by rw [reflect_block op hn hz]; ring

private lemma collapse {R : Type*} [CommRing R] {p n : ℕ} (op : Odd p) (hn : Odd n)
    (hn3 : 3 ≤ n) (h2 : (n : R) * (2*p)^2 = 0) (h3 : (2 * (p : R))^3 = 0) :
    (∑ j ∈ range (p^3), (-1 : R)^j * (2 * (j : R))^n) =
      ∑ j ∈ range p, (-1 : R)^j * (2 * (j : R))^n := by
  let A (b : ℕ) := ∑ j ∈ range b, (-1 : R)^j * (2 * (j : R))^n
  have hs (t : ℕ) : A ((t+1)*p) = A (t*p) + (-1 : R)^t * A p := by
    unfold A
    rw [Nat.succ_mul, sum_range_add]
    congr 1
    rw [← block op hn hn3 h2 h3 (t : R), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_add, Nat.mul_comm t p, pow_mul, op.neg_one_pow, Nat.cast_add, Nat.cast_mul,
      show 2 * ((p : R) * t + j) = 2*j + (t : R)*(2*p) by ring]
    ring
  have ho : ∀ b : ℕ, Odd b → A (b*p) = A p := by
    rintro _ ⟨k, rfl⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, hs, hs, ih,
        pow_succ (-1 : R) (2*k+1)]
      ring
  rw [show p^3 = p^2*p by ring]
  exact ho _ (op.pow (n := 2))

private lemma square_zero_pow {R : Type*} [CommRing R] (x : R) (hx : (x-1)^2 = 0) (t : ℕ) :
    x^t = 1 + (t : R)*(x-1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (t : R) * hx

private lemma cube_zero (p : ℕ) : (p : ZMod (p^3))^3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- Euler's theorem at p² gives an increment with square zero at p³. -/
private lemma increment {p a : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    ((a : ZMod (p^3))^(p*(p-1)) - 1)^2 = 0 := by
  have hc : a.Coprime (p^2) :=
    (Nat.coprime_pow_right_iff (by decide : 0 < 2) _ _).mpr
      (hp.coprime_iff_not_dvd.mpr ha).symm
  have ht := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime_pow hp (by decide : 0 < 2), show 2-1 = 1 by rfl, pow_one] at ht
  obtain ⟨d, hd⟩ := ht.symm.dvd
  have h := congrArg (fun z : ℤ => (z : ZMod (p^3))) hd
  push_cast at h
  rw [h, mul_pow, ← pow_mul, show 2*2 = 3+1 by rfl,
    pow_succ (p : ZMod (p^3)) 3, cube_zero p, zero_mul, zero_mul]

private lemma term {p r : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 0 < r) (a t : ℕ) :
    (a : ZMod (p^3))^(p*(r+(p-1)*t)) = (a : ZMod (p^3))^(p*r) +
      t * ((a : ZMod (p^3))^(p*(r+(p-1))) - (a : ZMod (p^3))^(p*r)) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_add p r (p-1), pow_add, pow_add,
    pow_mul _ (p*(p-1)) t]
  by_cases ha : p ∣ a
  · have hz : (a : ZMod (p^3))^(p*r) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact (pow_dvd_pow p (hp3.trans (Nat.le_mul_of_pos_right p hr))).trans (pow_dvd_pow_of_dvd ha _)
    rw [hz]
    ring
  · rw [square_zero_pow _ (increment hp ha)]
    ring

end CubicMoment

open CubicMoment

theorem OMA.solution : OMA.R_oeis_a099617_R1_H2_R2.H2 := by
  intro p m hp op om
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp op; omega
  have hm : 0 < m := by have := Nat.odd_iff.mp om; omega
  have hn : 3 ≤ p*m := hp3.trans (Nat.le_mul_of_pos_right p hm)
  have hr : 0 < m % (p-1) := by
    by_contra! hz
    have hd := Nat.dvd_of_mod_eq_zero (Nat.eq_zero_of_le_zero hz)
    have ht : 2 ∣ p-1 := by have := Nat.odd_iff.mp op; omega
    exact om.not_two_dvd_nat (ht.trans hd)
  have h2 : ((p*m : ℕ) : ZMod (p^3)) * (2*p)^2 = 0 := by
    rw [Nat.cast_mul]
    linear_combination 4 * (m : ZMod (p^3)) * cube_zero p
  have h3 : (2 * (p : ZMod (p^3)))^3 = 0 := by rw [mul_pow, cube_zero, mul_zero]
  dsimp only
  rw [collapse op (op.mul om) hn h2 h3, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have he := term hp hp3 hr (2*j) (m/(p-1))
  rw [Nat.mod_add_div, Nat.cast_mul, Nat.cast_ofNat] at he
  rw [he]
  ring
