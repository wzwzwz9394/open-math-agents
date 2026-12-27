import OMAReductions.R_oeis_a391205_R1_H2_R2_H3_R1_H1_R1

-- Step oeis-a391205.R1.H2.R2.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a391205.R1.H2.R2.H3.R1.H1.R1
-- Credit: @gaogentleman-beep
-- H1 := ∀ p t : ℕ, p ≤ 300 → 8 ≤ p → t < 10^(p+6) →     (∀ k : Fin 15, ∀ i, i < p → k.val*2^(k.val-1)*t / 10^i % 10 ≠ 7) →     t % 10^(p+7) ≠ t % 10^6 →     let r := t % 10^6     let c := 738017280 * (t % 10^(p+6)) / 10^p     r ∈ ([13,45,58,1005,2008,20005] : List ℕ) →     (if r = 13 then 9*738017280 else if r = 45 then 738017280/12       else if r = 58 then 9*738017280 else if r = 1005 then 141*738017280       else if r = 2008 then 952*738017280 else 36*738017280) ≤ c →     (∀ k : ℕ, 1 ≤ k → k ≤ 14 → ∀ i : ℕ, i < 6 →       (k.choose 2 * 2^(k-2) * r^2 + c / (738017280 / (k*2^(k-1)))) / 10^i % 10 ≠ 7) →     ∃ k ≤ 14, ∃ i ≥ 6, (2+10^p*t)^k / 10^(p+p+i) % 10 = 7

/-!
The linear, quadratic and cubic carry blocks permit a joint prefix test.
When 8 ≤ p < 20 two finite searches check the low part and the six upper digits.
Otherwise the first twenty places force fifteen low positions, and the six-digit
test propagates them up to position p−5. The remaining eleven-digit parameter
is excluded by two simultaneous affine expressions.
The initial six-digit carry screen is due to @ckpxgfnksd-max.
Source: https://github.com/lefttosolve2/open-math-agents/pull/380938
-/

/-!
Three successive decimal blocks for the sparse branch of OEIS A391205.
The first two terms of the expansion, the modular digit argument and the
carry decoding follow the reduction oeis-a391205.R1.H2.R2.H3.R1.H1.R1
and its attribution to William7743, KeyJayY and ellisjr.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a391205.R1.H2.R1.H2.R1.lean
The extra term records the cubic block before any residue search.
-/

namespace Avoid7

private def A (k : ℕ) := k * 2^(k-1)
private def B (k : ℕ) := k.choose 2 * 2^(k-2)
private def C (k : ℕ) := k.choose 3 * 2^(k-3)
private def L (_p t k : ℕ) := A k * t
private def Y (p t k : ℕ) := B k * t^2 + L p t k / 10^p
private def Z (p t k : ℕ) := C k * t^3 + Y p t k / 10^p
private def Clear (j x : ℕ) : Prop := ∀ i : ℕ, i < j → x / 10^i % 10 ≠ 7

private lemma digit_same {x y i : ℕ} (h : x ≡ y [MOD 10^i * 10]) :
    x / 10^i % 10 = y / 10^i % 10 := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y]
  exact congrArg (· / 10^i) h

private lemma trim_digit {i p : ℕ} (hi : i < p) (x z : ℕ) :
    (x + 10^p * z) / 10^i % 10 = x / 10^i % 10 := by
  have hd : 10^i * 10 ∣ (10:ℕ)^p := by rw [← pow_succ]; exact pow_dvd_pow 10 hi
  apply digit_same
  exact (dvd_mul_of_dvd_left hd z).modEq_zero_nat.add_left x |>.trans (by rw [add_zero])

private lemma cubic_expansion (q t k : ℕ) : ∃ z : ℕ,
    (2+q*t)^k = 2^k + q * (A k * t + q * (B k * t^2 + q * (C k * t^3 + q * z))) := by
  unfold A B C
  match k with
  | 0 => exact ⟨0, by simp⟩
  | 1 => exact ⟨0, by simp [Nat.choose]⟩
  | 2 => exact ⟨0, by norm_num [Nat.choose]; ring⟩
  | n+3 =>
    induction n with
    | zero => exact ⟨0, by norm_num [Nat.choose]; ring⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨(2+q*t)*z + (n+3).choose 3 * 2^n * t^4, ?_⟩
      rw [pow_succ, hz, Nat.choose_succ_succ (n+3) 2,
        Nat.choose_succ_succ (n+3) 1, Nat.choose_one_right]
      simp only [show n + 3 - 2 = n+1 by omega, show n.succ + 3 - 2 = n+2 by omega,
        Nat.add_sub_cancel, Nat.succ_sub_one, pow_succ]
      ring

private lemma quadratic_tail {p t k : ℕ} (hp : 8 ≤ p) (hk : k ≤ 14) :
    ∃ z : ℕ, (2+10^p*t)^k / 10^(p+p) = Y p t k + 10^p * (C k * t^3 + 10^p * z) := by
  have hq : 0 < (10:ℕ)^p := by positivity
  have small : 2^k < (10:ℕ)^p :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      (lt_of_lt_of_le (by decide : 2^14 < (10:ℕ)^8)
        (Nat.pow_le_pow_right (by decide) hp))
  obtain ⟨z,hz⟩ := cubic_expansion (10^p) t k
  refine ⟨z, ?_⟩
  rw [pow_add, ← Nat.div_div_eq_div_mul, hz,
    Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt small, zero_add,
    Nat.add_mul_div_left _ _ hq]
  unfold Y L
  rw [← add_assoc, add_comm (_ / _)]

private lemma decode_carry {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 14) (t q : ℕ) :
    738017280 * t / q / (738017280 / (k*2^(k-1))) = A k * t / q := by
  let a := k * 2^(k-1)
  let d := 738017280 / a
  have hd : d * a = 738017280 := by
    unfold d a
    interval_cases k <;> decide
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hd; omega)
  change 738017280 * t / q / d = a * t / q
  rw [Nat.div_div_eq_div_mul, ← hd, mul_assoc, mul_comm q d, Nat.mul_div_mul_left _ _ hdpos]

private lemma clear_blocks {p t : ℕ} (hp : 8 ≤ p) (ht : t < 10^(p+6))
    (linear : ∀ k : Fin 15, ∀ i, i < p → k.val*2^(k.val-1)*t / 10^i % 10 ≠ 7)
    (screen : ∀ k : ℕ, 1 ≤ k → k ≤ 14 → ∀ i : ℕ, i < 6 →
      (k.choose 2 * 2^(k-2) * (t % 10^6)^2 +
        (738017280 * (t % 10^(p+6)) / 10^p) / (738017280 / (k*2^(k-1)))) / 10^i % 10 ≠ 7)
    (miss : ¬ ∃ k ≤ 14, ∃ i ≥ 6, (2+10^p*t)^k / 10^(p+p+i) % 10 = 7)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 14) :
    Clear p (L p t k) ∧ Clear p (Y p t k) ∧ Clear p (Z p t k) := by
  obtain ⟨z, hz⟩ := quadratic_tail (t := t) hp hk'
  refine ⟨linear ⟨k, by omega⟩, ?_, ?_⟩
  · intro i hi
    rcases lt_or_ge i 6 with h | h
    · have hs := screen k hk hk' i h
      rw [Nat.mod_eq_of_lt ht, decode_carry hk hk'] at hs
      change (B k * (t % 10^6)^2 + L p t k / 10^p) / 10^i % 10 ≠ 7 at hs
      have hd : 10^i * 10 ∣ (10:ℕ)^6 := by rw [← pow_succ]; exact pow_dvd_pow 10 h
      have hr := (((Nat.mod_modEq t (10^6)).pow 2).mul_left (B k)).add_right (L p t k / 10^p)
      unfold Y
      rwa [← digit_same (i := i) (hr.of_dvd hd)]
    · intro hit
      apply miss
      refine ⟨k, hk', i, h, ?_⟩
      rw [pow_add, ← Nat.div_div_eq_div_mul, hz, trim_digit hi, hit]
  · intro i hi hit
    apply miss
    refine ⟨k, hk', p+i, by omega, ?_⟩
    have hq : 0 < (10:ℕ)^p := by positivity
    rw [pow_add, ← Nat.div_div_eq_div_mul, hz,
      pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hq,
      ← add_assoc, add_comm (_ / _)]
    exact (trim_digit hi (Z p t k) z).trans hit

private lemma high_blocks {p l z : ℕ} (k : ℕ) :
    Y p (l+10^p*z) k ≡ B k*l^2 + A k*l/10^p + A k*z [MOD 10^p] ∧
    Z p (l+10^p*z) k ≡ C k*l^3 + 2*B k*l*z +
      (B k*l^2 + A k*l/10^p + A k*z)/10^p [MOD 10^p] := by
  let q := (10:ℕ)^p
  let d := B k*l^2 + A k*l/q + A k*z
  let e := 2*B k*l*z
  have hq : 0 < q := by unfold q; positivity
  have hL : L p (l+q*z) k / q = A k*l/q + A k*z := by
    unfold L
    rw [show A k * (l+q*z) = A k*l + q*(A k*z) by ring, Nat.add_mul_div_left _ _ hq]
  have hY : Y p (l+q*z) k = d + q*(e + q*(B k*z^2)) := by
    change B k * (l+q*z)^2 + L p (l+q*z) k / q = _
    rw [hL]
    unfold d e
    ring
  have cut (a b : ℕ) : a + q*b ≡ a [MOD q] :=
    (dvd_mul_right q b).modEq_zero_nat.add_left a |>.trans (by rw [add_zero])
  constructor
  · change Y p (l+q*z) k ≡ d [MOD q]
    rw [hY]
    exact cut _ _
  · change C k*(l+q*z)^3 + Y p (l+q*z) k / q ≡ C k*l^3 + e + d/q [MOD q]
    rw [hY, Nat.add_mul_div_left _ _ hq, add_comm (d/q), ← add_assoc]
    exact ((((cut l z).pow 3).mul_left (C k)).add (cut e (B k*z^2))).add_right (d/q)

private lemma carry_join {p q x y : ℕ} (h : Clear p x) (g : Clear q (y + x / 10^p)) :
    Clear (p+q) (x + 10^p * y) := by
  intro i hi
  by_cases hu : i < p
  · rw [trim_digit hu]
    exact h i hu
  rw [show i = p + (i-p) by omega, pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (by positivity), add_comm (x / 10^p)]
  exact g (i-p) (by omega)

private lemma carry_drop {p q j r x y : ℕ} (hj : j+q ≤ p)
    (hr : r < 10^j) (heq : x = r + 10^j * y) (h : Clear p x) : Clear q y := by
  intro i hi
  have hh := h (j+i) (by omega)
  rw [heq, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hr, zero_add] at hh
  exact hh

private lemma carry_bound {j k r : ℕ} (hj : 15 ≤ j) (hr : r ≤ 20005)
    (hk : 1 ≤ k) (hk' : k ≤ 14) :
    A k ≤ 114688 ∧ B k ≤ 372736 ∧ A k * r < 10^j := by
  have e : A k ≤ 114688 ∧ B k ≤ 372736 := by
    interval_cases k <;> decide
  refine ⟨e.1, e.2, ?_⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul e.1 hr)
    (lt_of_lt_of_le (by decide : 114688 * 20005 < (10 : ℕ)^15)
      (Nat.pow_le_pow_right (by decide) hj))

private lemma gap_clear {j p t r : ℕ} (hj : 15 ≤ j) (hjp : j+6 ≤ p)
    (hr : r ≤ 20005) (ht : t < 10^(p+6)) (hres : t % 10^j = r)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 14)
    (h : Clear p (L p t k) ∧ Clear p (Y p t k) ∧ Clear p (Z p t k)) :
    Clear 6 (A k * (t/10^j)) ∧ Clear 6 (2 * B k * r * (t/10^j)) := by
  let u := t / 10^j
  have et : t = r + 10^j * u := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  obtain ⟨ha, hb, hs⟩ := carry_bound hj hr hk hk'
  have hcarry : L p t k / 10^p ≤ 114688 * 10^6 := by
    apply Nat.div_le_of_le_mul
    calc
      L p t k ≤ 114688 * 10^(p+6) := Nat.mul_le_mul ha ht.le
      _ = 10^p * (114688 * 10^6) := by rw [pow_add]; ring
  have hlow : B k * r^2 + L p t k / 10^p < 10^j :=
    lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul hb (Nat.pow_le_pow_left hr 2)) hcarry)
      (lt_of_lt_of_le
        (by decide : 372736 * 20005^2 + 114688 * 10^6 < (10 : ℕ)^15)
        (Nat.pow_le_pow_right (by decide) hj))
  have eL : L p t k = A k * r + 10^j * (A k * u) := by
    unfold L
    rw [et]
    ring
  have eY : Y p t k = B k * r^2 + L p t k / 10^p +
      10^j * (2 * B k * r * u + 10^j * (B k * u^2)) := by
    unfold Y
    rw [show B k * t^2 = B k * (r + 10^j * u)^2 from
      congrArg (fun a : ℕ => B k * a^2) et]
    ring
  refine ⟨carry_drop hjp hs eL h.1, ?_⟩
  intro i hi
  have hy := carry_drop hjp hlow eY h.2.1 i hi
  rw [trim_digit (show i < j by omega)] at hy
  exact hy

private lemma carry_expand (a b c r d x u : ℕ) :
    a * (r+d*u) + d*x * (b * (r+d*u)^2 + d*x * (c * (r+d*u)^3)) =
      a*r + d * (a*u + x*b*r^2 + d*x *
        (2*b*r*u + x*c*r^3 + d *
          (b*u^2 + x*c*(3*r^2*u + 3*r*d*u^2 + d^2*u^3)))) := by
  ring

private lemma sparse_clear {p t r : ℕ} (hp : 20 ≤ p) (hr : r ≤ 20005)
    (ht : t < 10^(p+6)) (hres : t % 10^(p-5) = r)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 14)
    (h : Clear p (L p t k) ∧ Clear p (Y p t k) ∧ Clear p (Z p t k)) :
    Clear 14 (A k * (t/10^(p-5)) + 10^5 * B k * r^2) ∧
    Clear 14 (2 * B k * r * (t/10^(p-5)) + 10^5 * C k * r^3) := by
  let d := 10^(p-5)
  let u := t / d
  let a := A k * u + 10^5 * B k * r^2
  let b := 2 * B k * r * u + 10^5 * C k * r^3
  let w := B k * u^2 + 10^5 * C k * (3*r^2*u + 3*r*d*u^2 + d^2*u^3)
  have et : t = r + d*u := by
    rw [← hres]
    exact (Nat.mod_add_div _ _).symm
  have ep : (10 : ℕ)^p = d * 10^5 := by
    unfold d
    rw [← pow_add, show p-5+5 = p by omega]
  have hu : u < 10^11 := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < d by unfold d; positivity)).mpr
    unfold d
    rw [← pow_add, show 11+(p-5) = p+6 by omega]
    exact ht
  obtain ⟨ha, hb, hs⟩ := carry_bound (show 15 ≤ p-5 by omega) hr hk hk'
  have hlow : a < 10^p := by
    refine lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul ha hu.le)
      (Nat.mul_le_mul (Nat.mul_le_mul_left (10^5) hb) (Nat.pow_le_pow_left hr 2))) ?_
    exact lt_of_lt_of_le
      (by decide : 114688 * 10^11 + 10^5 * 372736 * 20005^2 < (10 : ℕ)^20)
      (Nat.pow_le_pow_right (by decide) hp)
  have ht3 : Clear (p+(p+p))
      (A k*t + 10^p * (B k*t^2 + 10^p * (C k*t^3))) := by
    apply carry_join h.1
    rw [show B k*t^2 + 10^p*(C k*t^3) + L p t k / 10^p =
        Y p t k + 10^p*(C k*t^3) by unfold Y; ac_rfl]
    exact carry_join h.2.1 h.2.2
  have e3 : A k*t + 10^p * (B k*t^2 + 10^p * (C k*t^3)) =
      A k*r + d * (a + 10^p * (b + d*w)) := by
    rw [et, ep]
    exact carry_expand (A k) (B k) (C k) r d (10^5) u
  have hc : Clear (p+p) (a + 10^p * (b + d*w)) :=
    carry_drop (by omega) hs e3 ht3
  have hd : Clear p (b + d*w) := carry_drop (by omega) hlow rfl hc
  constructor
  · intro i hi
    have hq := hc i (by omega)
    rw [trim_digit (show i < p by omega)] at hq
    exact hq
  · intro i hi
    have hq := hd i (by omega)
    unfold d at hq
    rw [trim_digit (show i < p-5 by omega)] at hq
    exact hq

/-- The three binomial coefficients for each exponent 1 through 14. -/
private def anyRow (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  f 1 0 0 || f 4 1 0 || f 12 6 1 || f 32 24 8 ||
  f 80 80 40 || f 192 240 160 || f 448 672 560 ||
  f 1024 1792 1792 || f 2304 4608 5376 || f 5120 11520 15360 ||
  f 11264 28160 42240 || f 24576 67584 112640 ||
  f 53248 159744 292864 || f 114688 372736 745472

private def seven (w x : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div x w) 10) 7

/-- A digit that remains 7 throughout an interval of possible carries. -/
private def stable (w lo hi : ℕ) : Bool :=
  seven w lo && Nat.beq (Nat.div lo w) (Nat.div hi w)

/-- Depth-first decimal prefix search. A rejected prefix covers all its extensions. -/
private def sieve (reject : ℕ → ℕ → Bool) (leaf : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, t => leaf t
  | fuel + 1, w, t =>
    (List.range 10).all fun d =>
      let u := Nat.add t (Nat.mul w d)
      reject w u || sieve reject leaf fuel (Nat.mul w 10) u

/-- Low positions in the linear and quadratic blocks. -/
private def low (w u : ℕ) : Bool :=
  anyRow fun a b _ =>
    let y := Nat.mul b (Nat.mul u u)
    seven w (Nat.mul a u) ||
      stable w y (Nat.add y (Nat.mul a 1000000))

/-- The upper six digits determine the remaining linear carry, and the
quadratic carry into the cubic block lies in a short interval. -/
private def high (q l w u : ℕ) : Bool :=
  anyRow fun a b c =>
    let y := Nat.add (Nat.add (Nat.mul b (Nat.mul l l)) (Nat.div (Nat.mul a l) q))
      (Nat.mul a u)
    let z := Nat.add (Nat.mul c (Nat.mul (Nat.mul l l) l))
      (Nat.mul (Nat.mul (Nat.mul 2 b) l) u)
    seven w y ||
      stable w (Nat.add z (Nat.div y q))
        (Nat.add z (Nat.div (Nat.add y (Nat.mul a 1000000)) q))

private def has7 : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    Nat.beq (Nat.mod x 10) 7 || has7 fuel (Nat.div x 10)

private def terminal (q l z : ℕ) : Bool :=
  let n := Nat.add 2 (Nat.mul q (Nat.add l (Nat.mul q z)))
  let d := Nat.mul (Nat.mul q q) 1000000
  has7 70 (Nat.div (Nat.pow n 2) d) ||
  has7 70 (Nat.div (Nat.pow n 3) d) ||
  has7 70 (Nat.div (Nat.pow n 4) d)

private def small (p r : ℕ) : Bool :=
  let q := Nat.pow 10 p
  sieve low (fun l => sieve (high q l) (terminal q l) 6 1 0) (p-6) 1000000 r

private def boundary (r : ℕ) : Bool :=
  sieve low (fun l => Nat.beq (Nat.mod l 1000000000000000) r) 14 1000000 r

private def gap (r w u : ℕ) : Bool :=
  (Nat.beq u 0) || anyRow fun a b _ =>
    seven w (Nat.mul a u) ||
    seven w (Nat.mul (Nat.mul (Nat.mul 2 b) r) u)

private def pair (r w u : ℕ) : Bool :=
  anyRow fun a b c =>
    seven w (Nat.add (Nat.mul a u) (Nat.mul (Nat.mul 100000 b) (Nat.mul r r))) ||
    seven w (Nat.add (Nat.mul (Nat.mul (Nat.mul 2 b) r) u)
      (Nat.mul (Nat.mul 100000 c) (Nat.mul (Nat.mul r r) r)))

private def sparse (r : ℕ) : Bool :=
  sieve (pair r) (fun u =>
      pair r 100000000000 u || pair r 1000000000000 u || pair r 10000000000000 u)
    11 1 0

private lemma anyRow_avoid {f : ℕ → ℕ → ℕ → Bool}
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 14 → f (A k) (B k) (C k) ≠ true) : anyRow f ≠ true := by
  unfold anyRow
  simp only [Bool.or_eq_true, ne_eq, not_or]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h 1 (by decide) (by decide),
    h 2 (by decide) (by decide)⟩,
    h 3 (by decide) (by decide)⟩,
    h 4 (by decide) (by decide)⟩,
    h 5 (by decide) (by decide)⟩,
    h 6 (by decide) (by decide)⟩,
    h 7 (by decide) (by decide)⟩,
    h 8 (by decide) (by decide)⟩,
    h 9 (by decide) (by decide)⟩,
    h 10 (by decide) (by decide)⟩,
    h 11 (by decide) (by decide)⟩,
    h 12 (by decide) (by decide)⟩,
    h 13 (by decide) (by decide)⟩,
    h 14 (by decide) (by decide)⟩

private lemma stable_avoid {i x a b : ℕ} (ha : a ≤ x) (hb : x ≤ b)
    (miss : x / 10^i % 10 ≠ 7) : stable (10^i) a b ≠ true := by
  intro hit
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hit
  have he : a / 10^i = b / 10^i := Nat.eq_of_beq_eq_true h2
  have hx : x / 10^i = a / 10^i :=
    le_antisymm (by rw [he]; exact Nat.div_le_div_right hb) (Nat.div_le_div_right ha)
  apply miss
  rw [hx]
  exact Nat.eq_of_beq_eq_true h1

/-- Follow the actual prefix at each depth. -/
private lemma sieve_sound {reject : ℕ → ℕ → Bool} {leaf : ℕ → Bool} {x j n : ℕ}
    (check : sieve reject leaf n (10^j) (x % 10^j) = true)
    (pass : ∀ i : ℕ, j ≤ i → i < j+n → reject (10^i) (x % 10^(i+1)) ≠ true) :
    leaf (x % 10^(j+n)) = true := by
  induction n generalizing j with
  | zero => exact check
  | succ n ih =>
    rw [sieve] at check
    have h := List.all_eq_true.mp check (x / 10^j % 10)
      (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change (reject (10^j) (x % 10^j + 10^j * (x / 10^j % 10)) ||
      sieve reject leaf n (10^j * 10) (x % 10^j + 10^j * (x / 10^j % 10))) = true at h
    rw [← Nat.mod_mul, ← pow_succ, Bool.or_eq_true] at h
    have hn := h.resolve_left (pass j le_rfl (by omega))
    rw [show j+n.succ = j+1+n by omega]
    exact ih hn (fun i hi hi' => pass i (by omega) (by omega))

private def Blocks (p t : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 14 →
    Clear p (L p t k) ∧ Clear p (Y p t k) ∧ Clear p (Z p t k)

private lemma low_correct {i p t : ℕ} (hi : i < p) (ht : t < 10^(p+6)) (hc : Blocks p t) :
    low (10^i) (t % 10^(i+1)) ≠ true := by
  apply anyRow_avoid
  intro k hk hk' hit
  let u := t % 10^(i+1)
  have hm : u ≡ t [MOD 10^i * 10] := by rw [← pow_succ]; exact Nat.mod_modEq _ _
  obtain ⟨hl,hy,_⟩ := hc k hk hk'
  rcases Bool.or_eq_true_iff.mp hit with h|h
  · apply hl i hi
    unfold L
    rw [← digit_same (hm.mul_left (A k))]
    exact Nat.eq_of_beq_eq_true h
  · have he : B k*u^2 + L p t k/10^p ≡ Y p t k [MOD 10^i * 10] :=
      ((hm.pow 2).mul_left (B k)).add_right _
    have hs := hy i hi
    rw [← digit_same he] at hs
    have hb : L p t k / 10^p ≤ A k * 10^6 := by
      apply Nat.div_le_of_le_mul
      calc
        L p t k ≤ A k * 10^(p+6) := Nat.mul_le_mul_left _ ht.le
        _ = 10^p * (A k * 10^6) := by rw [pow_add]; ring
    apply stable_avoid (Nat.le_add_right _ _) (Nat.add_le_add_left hb _) hs
    rw [sq]
    exact h


private lemma high_correct {p l z i : ℕ} (hp : 8 ≤ p) (hz : z < 10^6) (hi : i < 6)
    (hc : Blocks p (l+10^p*z)) :
    high (10^p) l (10^i) (z % 10^(i+1)) ≠ true := by
  apply anyRow_avoid
  intro k hk hk' h
  let u := z % 10^(i+1)
  let y := B k*l^2 + A k*l/10^p
  let v := C k*l^3 + 2*B k*l*u
  have hd : 10^i * 10 ∣ (10:ℕ)^p := by rw [← pow_succ]; exact pow_dvd_pow 10 (by omega)
  have hm : u ≡ z [MOD 10^i * 10] := by rw [← pow_succ]; exact Nat.mod_modEq _ _
  obtain ⟨_,hy,hz'⟩ := hc k hk hk'
  obtain ⟨ey,ez⟩ := high_blocks (p := p) (l := l) (z := z) k
  rcases Bool.or_eq_true_iff.mp h with h|h
  · have e : y + A k*u ≡ Y p (l+10^p*z) k [MOD 10^i * 10] :=
      ((hm.mul_left (A k)).add_left y).trans (ey.symm.of_dvd hd)
    apply hy i (by omega)
    rw [← digit_same e]
    have hh := Nat.eq_of_beq_eq_true h
    unfold y
    rw [sq]
    exact hh
  · have e : v + (y+A k*z)/10^p ≡ Z p (l+10^p*z) k [MOD 10^i * 10] :=
      (((hm.mul_left (2*B k*l)).add_left (C k*l^3)).add_right _).trans
        (ez.symm.of_dvd hd)
    have bad := hz' i (by omega)
    rw [← digit_same e] at bad
    have hlo : y + A k*u ≤ y + A k*z :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mod_le _ _)) _
    have hhi : y + A k*z ≤ y + A k*u + A k*10^6 := by
      have := Nat.mul_le_mul_left (A k) hz.le
      omega
    apply stable_avoid (Nat.add_le_add_left (Nat.div_le_div_right hlo) v)
        (Nat.add_le_add_left (Nat.div_le_div_right hhi) v) bad
    unfold v y
    rw [show l^3 = l*l*l by ring, sq]
    exact h

private lemma has7_spec {fuel x : ℕ} (h : has7 fuel x = true) :
    ∃ i : ℕ, x / 10^i % 10 = 7 := by
  induction fuel generalizing x with
  | zero => simp [has7] at h
  | succ n ih =>
    rw [has7, Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0, by rw [pow_zero, Nat.div_one]; exact Nat.eq_of_beq_eq_true h⟩
    · obtain ⟨i,hi⟩ := ih h
      exact ⟨i+1, by rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact hi⟩

private def Witness (p t : ℕ) : Prop :=
  ∃ k ≤ 14, ∃ i ≥ 6, (2+10^p*t)^k / 10^(p+p+i) % 10 = 7

private lemma terminal_spec {p l z : ℕ} (h : terminal (10^p) l z = true) :
    Witness p (l + 10^p*z) := by
  have go (k : ℕ) (hk : k ≤ 14)
      (hit : has7 70 ((2+10^p*(l+10^p*z))^k / (10^p*10^p*10^6)) = true) :
      Witness p (l + 10^p*z) := by
    obtain ⟨i,hi⟩ := has7_spec hit
    refine ⟨k,hk,6+i,by omega,?_⟩
    rw [pow_add, pow_add, pow_add, ← mul_assoc, ← Nat.div_div_eq_div_mul]
    exact hi
  simp only [terminal, Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact go 2 (by decide) h
  · exact go 3 (by decide) h
  · exact go 4 (by decide) h

private lemma small_spec {p t r : ℕ} (hp : 8 ≤ p) (ht : t < 10^(p+6))
    (hr : t % 10^6 = r) (hc : Blocks p t) (h : small p r = true) : Witness p t := by
  let q := (10:ℕ)^p
  let l := t % q
  let z := t / q
  have he : t = l + q*z := (Nat.mod_add_div _ _).symm
  have hz : z < 10^6 := by
    apply (Nat.div_lt_iff_lt_mul (show 0 < q by unfold q; positivity)).2
    unfold q
    rwa [mul_comm, ← pow_add]
  have lowCheck : sieve low
      (fun m => sieve (high q m) (terminal q m) 6 1 0)
      (p-6) (10^6) (t % 10^6) = true := by rw [hr]; exact h
  have hm := sieve_sound lowCheck
    (fun i _ hi => low_correct (by omega) ht hc)
  rw [show 6+(p-6) = p by omega] at hm
  have highCheck : sieve (high q l) (terminal q l) 6 (10^0) (z % 10^0) = true := by
    rw [pow_zero, Nat.mod_one]
    exact hm
  have hc' : Blocks p (l + q*z) := he ▸ hc
  have hc'' := sieve_sound highCheck (fun i _ hi => high_correct hp hz hi hc')
  rw [zero_add, Nat.mod_eq_of_lt hz] at hc''
  rw [he]
  exact terminal_spec hc''

private lemma boundary_spec {p t r : ℕ} (hp : 20 ≤ p) (ht : t < 10^(p+6))
    (hr : t % 10^6 = r) (hc : Blocks p t) (h : boundary r = true) :
    t % 10^15 = r := by
  have h' : sieve low (fun l => Nat.beq (Nat.mod l 1000000000000000) r)
      14 (10^6) (t % 10^6) = true := by rw [hr]; exact h
  have he : t % 10^(6+14) % 10^15 = r :=
    Nat.eq_of_beq_eq_true (sieve_sound h'
      (fun i _ hi => low_correct (by omega) ht hc))
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 10 (by decide : 15 ≤ 6+14))] at he

-- Inside namespace Avoid7, after gap_clear, sparse_clear and sieve_sound.

private lemma carry_pass_digit {x y i n : ℕ} (hi : i < n)
    (h : Clear n y) (hx : x ≡ y [MOD 10^(i+1)]) :
    seven (10^i) x ≠ true := by
  intro bad
  rw [pow_succ] at hx
  apply h i hi
  exact (digit_same hx).symm.trans (Nat.eq_of_beq_eq_true bad)

private lemma gap_units {u r : ℕ}
    (hg : sieve (gap r) (fun _ => false) 6 1 0 = true)
    (hc : ∀ k : ℕ, 1 ≤ k → k ≤ 14 → Clear 6 (A k*u) ∧ Clear 6 (2*B k*r*u)) :
    u % 10 = 0 := by
  by_contra hn
  have ok : sieve (gap r) (fun _ => false) 6 (10^0) (u % 10^0) = true := by
    rw [pow_zero, Nat.mod_one]
    exact hg
  have pass : ∀ i : ℕ, 0 ≤ i → i < 0+6 → gap r (10^i) (u % 10^(i+1)) ≠ true := by
    intro i _ hi bad
    unfold gap at bad
    rcases Bool.or_eq_true_iff.mp bad with hz | hz
    · have h0 : u % 10^(i+1) = 0 := Nat.eq_of_beq_eq_true hz
      have hdiv : (10 : ℕ) ∣ 10^(i+1) := by rw [pow_succ]; exact dvd_mul_left _ _
      apply hn
      rw [← Nat.mod_mod_of_dvd u hdiv, h0, Nat.zero_mod]
    · revert hz
      apply anyRow_avoid
      intro k hk hk' bad'
      obtain ⟨h1, h2⟩ := hc k hk hk'
      have hm := Nat.mod_modEq u (10^(i+1))
      rcases Bool.or_eq_true_iff.mp bad' with h | h
      · exact carry_pass_digit hi h1 (hm.mul_left (A k)) h
      · exact carry_pass_digit hi h2 (hm.mul_left (2*B k*r)) h
  have impossible := sieve_sound (x := u) (j := 0) (n := 6) ok pass
  exact Bool.false_ne_true impossible

private lemma pair_pass {r u x i : ℕ}
    (hc : ∀ k : ℕ, 1 ≤ k → k ≤ 14 →
      Clear 14 (A k * u + 10^5 * B k * r^2) ∧
      Clear 14 (2 * B k * r * u + 10^5 * C k * r^3))
    (hi : i < 14) (hm : x ≡ u [MOD 10^(i+1)]) :
    pair r (10^i) x ≠ true := by
  unfold pair
  apply anyRow_avoid
  intro k hk hk' bad
  obtain ⟨h1,h2⟩ := hc k hk hk'
  rw [pow_two] at h1
  rw [show r^3 = r*r*r by rw [pow_succ, pow_two]] at h2
  rcases Bool.or_eq_true_iff.mp bad with h | h
  · exact carry_pass_digit hi h1 ((hm.mul_left (A k)).add_right (10^5 * B k * (r*r))) h
  · exact carry_pass_digit hi h2 ((hm.mul_left (2*B k*r)).add_right (10^5 * C k * (r*r*r))) h

private lemma sparse_impossible {r u : ℕ} (hu : u < 10^11)
    (hc : ∀ k : ℕ, 1 ≤ k → k ≤ 14 →
      Clear 14 (A k * u + 10^5 * B k * r^2) ∧
      Clear 14 (2 * B k * r * u + 10^5 * C k * r^3))
    (hs : sparse r = true) : False := by
  let leaf := fun v => pair r (10^11) v || pair r (10^12) v || pair r (10^13) v
  have ok : sieve (pair r) leaf 11 (10^0) (u % 10^0) = true := by
    rw [pow_zero, Nat.mod_one]
    exact hs
  have pass : ∀ i : ℕ, 0 ≤ i → i < 0+11 → pair r (10^i) (u % 10^(i+1)) ≠ true :=
    fun i _ hi => pair_pass hc (by omega) (Nat.mod_modEq _ _)
  have bad := sieve_sound (x := u) (j := 0) (n := 11) ok pass
  change leaf (u % 10^11) = true at bad
  rw [Nat.mod_eq_of_lt hu] at bad
  unfold leaf at bad
  rcases Bool.or_eq_true_iff.mp bad with h | h
  · rcases Bool.or_eq_true_iff.mp h with h11 | h12
    · exact pair_pass (i := 11) hc (by decide) (Nat.ModEq.refl u) h11
    · exact pair_pass (i := 12) hc (by decide) (Nat.ModEq.refl u) h12
  · exact pair_pass (i := 13) hc (by decide) (Nat.ModEq.refl u) h

private lemma large_false {p t r : ℕ} (hp : 20 ≤ p) (hr : r ≤ 20005)
    (ht : t < 10^(p+6)) (hres : t % 10^15 = r)
    (hc : ∀ k : ℕ, 1 ≤ k → k ≤ 14 →
      Clear p (L p t k) ∧ Clear p (Y p t k) ∧ Clear p (Z p t k))
    (hg : sieve (gap r) (fun _ => false) 6 1 0 = true)
    (hs : sparse r = true) : False := by
  have extend : ∀ m : ℕ, 15+m ≤ p-5 → t % 10^(15+m) = r := by
    intro m
    induction m with
    | zero => intro _; exact hres
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hzero : (t / 10^(15+m)) % 10 = 0 :=
        gap_units hg fun k hk hk' =>
          gap_clear (by omega) (by omega) hr ht hprev k hk hk' (hc k hk hk')
      change t % 10^((15+m)+1) = r
      rw [Nat.mod_pow_succ, hprev, hzero, mul_zero, add_zero]
  have hlast := extend (p-20) (by omega)
  rw [show 15+(p-20) = p-5 by omega] at hlast
  have hu : t / 10^(p-5) < 10^11 := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (10 : ℕ)^(p-5))).mpr
    rw [← pow_add, show 11+(p-5) = p+6 by omega]
    exact ht
  exact sparse_impossible hu (fun k hk hk' =>
    sparse_clear hp hr ht hlast k hk hk' (hc k hk hk')) hs

private def Tested (r : ℕ) : Prop :=
  (∀ p : ℕ, 8 ≤ p → p < 20 → small p r = true) ∧
  boundary r = true ∧ sieve (gap r) (fun _ => false) 6 1 0 = true ∧
  sparse r = true

private lemma exhaust (all : ∀ r ∈ ([13,45,58,1005,2008,20005] : List ℕ), Tested r) :
    OMA.R_oeis_a391205_R1_H2_R2_H3_R1_H1_R1.H1 := by
  intro p t _ hp ht linear _
  dsimp only
  intro hr _ hs
  by_contra miss
  have hc : Blocks p t := clear_blocks hp ht linear hs miss
  obtain ⟨hsmall,hbase,hgap,hpair⟩ := all _ hr
  rcases lt_or_ge p 20 with h|h
  · exact miss (small_spec hp ht rfl hc (hsmall p hp h))
  · have hb : t % 10^6 ≤ 20005 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      omega
    exact large_false h hb ht (boundary_spec h ht rfl hc hbase) hc hgap hpair


/-!
Each computation below checks an entire decimal prefix tree with the kernel.
The split by residue and exponent keeps peak memory bounded.
-/

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_8 : small 8 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_9 : small 9 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_10 : small 10 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_11 : small 11 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_12 : small 12 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_13 : small 13 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_14 : small 14 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_15 : small 15 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_16 : small 16 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_17 : small 17 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_18 : small 18 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s13_19 : small 19 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem b13 : boundary 13 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem g13 : sieve (gap 13) (fun _ => false) 6 1 0 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem u13 : sparse 13 = true := by decide +kernel

private theorem tested13 : Tested 13 := by
  refine ⟨?_, b13, g13, u13⟩
  intro p hp hp'
  interval_cases p
  · exact s13_8
  · exact s13_9
  · exact s13_10
  · exact s13_11
  · exact s13_12
  · exact s13_13
  · exact s13_14
  · exact s13_15
  · exact s13_16
  · exact s13_17
  · exact s13_18
  · exact s13_19

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_8 : small 8 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_9 : small 9 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_10 : small 10 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_11 : small 11 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_12 : small 12 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_13 : small 13 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_14 : small 14 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_15 : small 15 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_16 : small 16 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_17 : small 17 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_18 : small 18 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s45_19 : small 19 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem b45 : boundary 45 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem g45 : sieve (gap 45) (fun _ => false) 6 1 0 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem u45 : sparse 45 = true := by decide +kernel

private theorem tested45 : Tested 45 := by
  refine ⟨?_, b45, g45, u45⟩
  intro p hp hp'
  interval_cases p
  · exact s45_8
  · exact s45_9
  · exact s45_10
  · exact s45_11
  · exact s45_12
  · exact s45_13
  · exact s45_14
  · exact s45_15
  · exact s45_16
  · exact s45_17
  · exact s45_18
  · exact s45_19

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_8 : small 8 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_9 : small 9 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_10 : small 10 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_11 : small 11 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_12 : small 12 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_13 : small 13 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_14 : small 14 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_15 : small 15 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_16 : small 16 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_17 : small 17 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_18 : small 18 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s58_19 : small 19 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem b58 : boundary 58 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem g58 : sieve (gap 58) (fun _ => false) 6 1 0 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem u58 : sparse 58 = true := by decide +kernel

private theorem tested58 : Tested 58 := by
  refine ⟨?_, b58, g58, u58⟩
  intro p hp hp'
  interval_cases p
  · exact s58_8
  · exact s58_9
  · exact s58_10
  · exact s58_11
  · exact s58_12
  · exact s58_13
  · exact s58_14
  · exact s58_15
  · exact s58_16
  · exact s58_17
  · exact s58_18
  · exact s58_19

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_8 : small 8 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_9 : small 9 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_10 : small 10 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_11 : small 11 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_12 : small 12 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_13 : small 13 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_14 : small 14 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_15 : small 15 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_16 : small 16 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_17 : small 17 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_18 : small 18 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s1005_19 : small 19 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem b1005 : boundary 1005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem g1005 : sieve (gap 1005) (fun _ => false) 6 1 0 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem u1005 : sparse 1005 = true := by decide +kernel

private theorem tested1005 : Tested 1005 := by
  refine ⟨?_, b1005, g1005, u1005⟩
  intro p hp hp'
  interval_cases p
  · exact s1005_8
  · exact s1005_9
  · exact s1005_10
  · exact s1005_11
  · exact s1005_12
  · exact s1005_13
  · exact s1005_14
  · exact s1005_15
  · exact s1005_16
  · exact s1005_17
  · exact s1005_18
  · exact s1005_19

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_8 : small 8 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_9 : small 9 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_10 : small 10 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_11 : small 11 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_12 : small 12 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_13 : small 13 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_14 : small 14 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_15 : small 15 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_16 : small 16 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_17 : small 17 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_18 : small 18 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s2008_19 : small 19 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem b2008 : boundary 2008 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem g2008 : sieve (gap 2008) (fun _ => false) 6 1 0 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem u2008 : sparse 2008 = true := by decide +kernel

private theorem tested2008 : Tested 2008 := by
  refine ⟨?_, b2008, g2008, u2008⟩
  intro p hp hp'
  interval_cases p
  · exact s2008_8
  · exact s2008_9
  · exact s2008_10
  · exact s2008_11
  · exact s2008_12
  · exact s2008_13
  · exact s2008_14
  · exact s2008_15
  · exact s2008_16
  · exact s2008_17
  · exact s2008_18
  · exact s2008_19

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_8 : small 8 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_9 : small 9 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_10 : small 10 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_11 : small 11 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_12 : small 12 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_13 : small 13 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_14 : small 14 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_15 : small 15 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_16 : small 16 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_17 : small 17 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_18 : small 18 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem s20005_19 : small 19 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem b20005 : boundary 20005 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem g20005 : sieve (gap 20005) (fun _ => false) 6 1 0 = true := by decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 10000 in
private theorem u20005 : sparse 20005 = true := by decide +kernel

private theorem tested20005 : Tested 20005 := by
  refine ⟨?_, b20005, g20005, u20005⟩
  intro p hp hp'
  interval_cases p
  · exact s20005_8
  · exact s20005_9
  · exact s20005_10
  · exact s20005_11
  · exact s20005_12
  · exact s20005_13
  · exact s20005_14
  · exact s20005_15
  · exact s20005_16
  · exact s20005_17
  · exact s20005_18
  · exact s20005_19

end Avoid7

theorem OMA.solution : OMA.R_oeis_a391205_R1_H2_R2_H3_R1_H1_R1.H1 := by
  apply Avoid7.exhaust
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Avoid7.tested13
  · exact Avoid7.tested45
  · exact Avoid7.tested58
  · exact Avoid7.tested1005
  · exact Avoid7.tested2008
  · exact Avoid7.tested20005
