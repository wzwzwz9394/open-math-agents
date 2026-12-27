import OMAReductions.R_oeis_a182580_R1_H1_R1

-- Reduction oeis-a182580.R1.H1.R1.H3.R1 of step oeis-a182580.R1.H1.R1.H3
-- Credit: @czm111111
-- Source: https://oeis.org/A182580
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378320

/-!
# Two-index exclusions for the dense Zeckendorf square problem

The first cut must be 1 or 2. For a first cut of 2 set u = 2k+1,
L = F(u-1)+F(u+1), h = 2(k+1-q). Once 3h+2 ≤ u, a square z² would
force a nonzero multiple of L strictly between 0 and L. In detail,
write w = L-z, reflect the Fibonacci terms across u, and compare
2Lw-w² to the resulting multiple of L plus its signed remainder.
The sign changes according as the last index lies above or below u.
The bound F(h+1)² ≤ F(2h+1) controls the quadratic error.

H1 and H2 retain only the two free cuts. Both use ordinary equalities
with no truncated difference of Fibonacci values.
-/

namespace OMA.R_oeis_a182580_R1_H1_R1_H3_R1

open Nat

/-- First cut at one. -/
def H1 : Prop :=
  ∀ k q r z : ℕ, 12 < k → 1 ≤ q → q ≤ r → r ≤ 2*k+1 →
    z^2 + fib (4*k+3-2*q) + fib (4*k+2-2*r) + 1 ≠ fib (4*k+3)

/-- First cut at two. The second cut now has an upper bound of order 2k/3. -/
def H2 : Prop :=
  ∀ k q r z : ℕ, 12 < k → 2 ≤ q → q ≤ r → r ≤ 2*k+1 → 6*q < 4*k+7 →
    z^2 + fib (4*k+3-2*q) + fib (4*k+2-2*r) ≠ (fib (2*k)+fib (2*k+2))^2 + 1

lemma step (a b c : ℕ) (h : b = a+1) (g : c = b+1) :
    fib c = fib a + fib b := by
  subst b c
  exact fib_add_two

/-- The even and odd reflection identities, proved in tandem. -/
lemma mirror (u L i : ℕ) (e : L = fib (u-1) + fib (u+1)) (hi : 2*i < u) :
    fib (u+2*i) = L * fib (2*i) + fib (u-2*i) ∧
    fib (u+(2*i+1)) + fib (u-(2*i+1)) = L * fib (2*i+1) := by
  induction i with
  | zero => simp [e, add_comm]
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    have m := step (u+2*i) (u+(2*i+1)) (u+2*(i+1)) (by omega) (by omega)
    have n := step (u-2*(i+1)) (u-(2*i+1)) (u-2*i) (by omega) (by omega)
    have p := step (u+(2*i+1)) (u+2*(i+1)) (u+(2*(i+1)+1)) (by omega) (by omega)
    have q := step (u-(2*(i+1)+1)) (u-2*(i+1)) (u-(2*i+1)) (by omega) (by omega)
    rw [step (2*i+1) (2*(i+1)) (2*(i+1)+1) (by omega) rfl,
      step (2*i) (2*i+1) (2*(i+1)) rfl (by omega)]
    simp only [mul_add L]
    constructor <;> omega

lemma no_multiple (L x y : ℕ) (h : L*x < L*y) (h' : L*y < L*x + L) : False := by
  have hxy : x < y := by
    by_contra! e
    exact h.not_ge (Nat.mul_le_mul_left L e)
  have := Nat.mul_le_mul_left L (show x+1 ≤ y from hxy)
  rw [Nat.mul_succ] at this
  omega

lemma gap (L A B z : ℕ) (hz : z < L) (eq : z^2 + A + B = L^2+1) :
    ∃ w : ℕ, 0 < w ∧ L*w ≤ A+B ∧ L*(2*w)+1 = A+B+w^2 := by
  let w := L-z
  have hw : L = w+z := by unfold w; omega
  refine ⟨w, by omega, ?_, ?_⟩ <;> rw [hw] at eq ⊢ <;> nlinarith

/-- For an odd positive shift j below h, the negative remainder
dominates even the square of the possible displacement w. -/
lemma upper (u L h j w : ℕ) (e : L = fib (u-1) + fib (u+1))
    (hh : 2 ≤ h) (hu : 3*h+2 ≤ u) (hj : 0 < j) (hjh : j < h)
    (a : fib (u+h) = L * fib h + fib (u-h))
    (b : fib (u+j) + fib (u-j) = L * fib j)
    (hw : L*w ≤ fib (u+h) + fib (u+j))
    (eq : L*(2*w)+1 = fib (u+h) + fib (u+j) + w^2) : False := by
  have large := fib_mono (by omega : 3 ≤ u+1)
  have f3 : fib 3 = 2 := by decide
  have far := fib_mono (by omega : u-h+1 ≤ u-j)
  have small := fib_mono (by omega : u-j ≤ u-1)
  have recu := step (u-h-1) (u-h) (u-h+1) (by omega) (by omega)
  have wl : w ≤ fib h + fib j := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < L)
    rw [mul_add]
    omega
  have ww : w ≤ fib (h+1) := by
    have := fib_mono (by omega : j ≤ h-1)
    have := step (h-1) h (h+1) (by omega) rfl
    omega
  have sq := Nat.pow_le_pow_left ww 2
  have m := fib_mono (by omega : 2*h+1 ≤ u-h-1)
  rw [fib_two_mul_add_one] at m
  apply no_multiple L (2*w) (fib h + fib j) <;> rw [mul_add L (fib h)] <;> omega

/-- When the last index is below u, the remainder is positive.
Adding the square of w still leaves it below L. -/
lemma lower (u L h b w : ℕ) (e : L = fib (u-1) + fib (u+1))
    (hh : 2 ≤ h) (hu : 3*h+2 ≤ u) (hb : b < u)
    (a : fib (u+h) = L * fib h + fib (u-h))
    (hw : L*w ≤ fib (u+h) + fib b)
    (eq : L*(2*w)+1 = fib (u+h) + fib b + w^2) : False := by
  have f3 : fib 3 = 2 := by decide
  have lo := fib_mono (by omega : 3 ≤ u-h)
  have mid := fib_mono (by omega : u-h ≤ u-2)
  have hi := fib_mono (by omega : b ≤ u-1)
  have c := step (u-2) (u-1) u (by omega) (by omega)
  have d := step (u-1) u (u+1) (by omega) rfl
  have wl : w ≤ fib h + 1 := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < L)
    rw [Nat.mul_succ]
    omega
  have ww : w ≤ fib (h+1) := by
    have pos := fib_pos.mpr (by omega : 0 < h-1)
    have := step (h-1) h (h+1) (by omega) rfl
    omega
  have sq := Nat.pow_le_pow_left ww 2
  have m := fib_mono (by omega : 2*h+1 ≤ u-1)
  rw [fib_two_mul_add_one] at m
  apply no_multiple L (fib h) (2*w) <;> omega

/-- A large second cut is impossible for p=2. If q exceeds k even
the distance to the previous square is too large. Otherwise reflect
at u and distinguish the two possible sides of the last index. -/
lemma second_cut (k q r z : ℕ) (hk : 12 < k) (hqr : q ≤ r)
    (hz : z < fib (2*k) + fib (2*k+2))
    (eq : z^2 + fib (4*k+3-2*q) + fib (4*k+2-2*r) =
        (fib (2*k)+fib (2*k+2))^2 + 1) : 6*q < 4*k+7 := by
  let u := 2*k+1
  let L := fib (2*k) + fib (2*k+2)
  have e : L = fib (u-1) + fib (u+1) := by
    unfold L u
    rw [Nat.add_sub_cancel]
  obtain ⟨w,hw,hle,he⟩ := gap L _ _ z hz eq
  by_contra! late
  by_cases hq : k < q
  · have a := fib_mono (by omega : 4*k+3-2*q ≤ 2*k+1)
    have b := fib_mono (by omega : 4*k+2-2*r ≤ 2*k)
    have c := fib_add_two (n := 2*k)
    have d := fib_pos.mpr (by omega : 0 < 2*k)
    have low : L ≤ L*w := by simpa using Nat.mul_le_mul_left L hw
    unfold L at hle low
    omega
  let h := 2*(k+1-q)
  have hh : 2 ≤ h := by unfold h; omega
  have hu : 3*h+2 ≤ u := by unfold h u; omega
  have a := (mirror u L (k+1-q) e (by omega)).1
  rw [show 4*k+3-2*q = u+h by unfold u h; omega] at hle he
  by_cases hr : k < r
  · exact lower u L h (4*k+2-2*r) w e hh hu (by omega) a hle he
  let j := 2*(k-r)+1
  have hj : 0 < j := by unfold j; omega
  have hjh : j < h := by unfold j h; omega
  have b := (mirror u L (k-r) e (by omega)).2
  rw [show 4*k+2-2*r = u+j by unfold u j; omega] at hle he
  exact upper u L h j w e hh hu hj hjh a b hle he

lemma first_cut (k p q r : ℕ) (hk : 12 < k) (hpq : p ≤ q) (hqr : q ≤ r)
    (big : fib (4*k+4-2*p) + fib (4*k+3-2*q) + fib (4*k+2-2*r) > fib (4*k)+1) :
    p ≤ 2 := by
  by_contra! h
  have a := fib_mono (by omega : 4*k+4-2*p ≤ 4*k-2)
  have b := fib_mono (by omega : 4*k+3-2*q ≤ 4*k-3)
  have c := fib_mono (by omega : 4*k+2-2*r ≤ 4*k-2)
  have d := step (4*k-3) (4*k-2) (4*k-1) (by omega) (by omega)
  have e := step (4*k-2) (4*k-1) (4*k) (by omega) (by omega)
  omega

theorem main : H1 → H2 → OMA.R_oeis_a182580_R1_H1_R1.H3 := by
  intro h1 h2 k hk p q r hp hpq hqr hr big
  rintro ⟨z,hz⟩
  rw [← pow_two z] at hz
  have cut := first_cut k p q r hk hpq hqr big
  have cap := OMA.R_oeis_a182580_R1.square_cap k
  have a := fib_mono (by omega : 4*k+3-2*q ≤ 4*k+1)
  have b := fib_mono (by omega : 4*k+2-2*r ≤ 4*k)
  have c := fib_add_two (n := 4*k)
  have d := step (4*k+1) (4*k+2) (4*k+3) rfl rfl
  have pos := fib_pos.mpr (by omega : 0 < 4*k+1)
  rcases (show p = 1 ∨ p = 2 by omega) with rfl | rfl
  · rw [show 4*k+4-2*1 = 4*k+2 by omega] at hz big
    exact h1 k q r z hk hpq hqr hr (by omega)
  · rw [show 4*k+4-2*2 = 4*k by omega] at hz big
    have eq : z^2 + fib (4*k+3-2*q) + fib (4*k+2-2*r) =
        (fib (2*k)+fib (2*k+2))^2 + 1 := by omega
    have lt : z < fib (2*k) + fib (2*k+2) := by
      by_contra! e
      have := Nat.pow_le_pow_left e 2
      omega
    exact h2 k q r z hk hpq hqr hr (second_cut k q r z hk hqr lt eq) eq

end OMA.R_oeis_a182580_R1_H1_R1_H3_R1
