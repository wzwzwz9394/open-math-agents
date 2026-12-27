import OMAStatements.S_fractran_time_vampire
import Mathlib

/-!
# Time Vampire as a single orbit avoiding two families of squares

Credit: @Zac0dev.
Program by Jason Yuen and two-counter dynamics by Shawn Ligocki.
Source: https://wiki.bbchallenge.org/wiki/Fractran#Size_24:_Time_Vampire

Write Q(d) = (2d-1)² + [0,48,40](d mod 3). For return counter f(d),
set S(d) = Q(d) + 24(f(d) - floor(d/3) - 2). The map T starts at 49.
Given x, take the first threshold q strictly above x and put T(x) = 7q - 6x.
Only three candidates for q need to be examined. The input itself determines
them via an integer square root. In particular the jump uses no time index.

Theorem transfer proves both directions. A failed scan forces a visit to a
square threshold and conversely a visit to either listed family forces a
failed scan. The two possible offsets come from a bound and a congruence
on the preceding jump. Avoidance of these two square families remains open.

The first hit at Q(i) also carries a finite arithmetic certificate independent
of the program. Its reverse threshold indices g start at i, end at 4 and
decrease by one to six each time. Every prefix of length h gives a weighted
sum modulo 168·6^h, with the residual integer nonnegative and exactly zero
at the final prefix. In particular any initial part of a candidate certificate
is testable on its own. Theorem guarded_transfer proves that requiring this
certificate still gives an equivalence.

The initial FRACTRAN transition lemmas through orbit_exists below are from
@Antimony67, reductions/fractran-time-vampire.R1.lean. The coordinate S builds
on that contributor's high-step translation in the problem notes. We use only
the raw transitions and do not require the original clock or terminal sieve.
-/

namespace OMA.R_fractran_time_vampire_R2
open OMA.S_fractran_time_vampire

-- Coprimality helpers adapted from @chrisneeley for a different FRACTRAN program.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/fractran-23-no47.R1.H1.lean#L15-L56 (via LTS Wiki)
private lemma not_dvd_pow_coprime {p q n : ℕ} (hp : p.Prime) (h : ¬ p ∣ q) : ¬ p ∣ q ^ n :=
  fun hd => h (hp.dvd_of_dvd_pow hd)

private lemma not_dvd_mul_of_not_dvd {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a * b :=
  fun h => (hp.dvd_mul.mp h).elim ha hb

private lemma mod_ne_zero_of_not_dvd {d x : ℕ} (h : ¬ d ∣ x) : x % d ≠ 0 :=
  fun hm => h (Nat.dvd_of_mod_eq_zero hm)

private lemma not_dvd_of_prime_not_dvd_mul {p d x c : ℕ} (hp : p.Prime)
    (hd : p ∣ d) (hc : ¬ p ∣ c) (hx : ¬ p ∣ x) : ¬ d ∣ x * c :=
  fun h => not_dvd_mul_of_not_dvd hp hx hc (dvd_trans hd h)


section States

variable (V : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
variable (hV : ∀ a b c d e, V a b c d e = 2^a * 3^b * 5^c * 7^d * 11^e)
include hV

private lemma no2 {b c d e : ℕ} : ¬ 2 ∣ V 0 b c d e := by
  rw [hV]
  simp only [pow_zero, one_mul]
  repeat' apply not_dvd_mul_of_not_dvd (by decide : Nat.Prime 2)
  all_goals apply not_dvd_pow_coprime (by decide : Nat.Prime 2); decide

private lemma no3 {a c d e : ℕ} : ¬ 3 ∣ V a 0 c d e := by
  rw [hV]
  simp only [pow_zero, mul_one]
  repeat' apply not_dvd_mul_of_not_dvd (by decide : Nat.Prime 3)
  all_goals apply not_dvd_pow_coprime (by decide : Nat.Prime 3); decide

private lemma no5 {a b d e : ℕ} : ¬ 5 ∣ V a b 0 d e := by
  rw [hV]
  simp only [pow_zero, mul_one]
  repeat' apply not_dvd_mul_of_not_dvd (by decide : Nat.Prime 5)
  all_goals apply not_dvd_pow_coprime (by decide : Nat.Prime 5); decide

private lemma no7 {a b c e : ℕ} : ¬ 7 ∣ V a b c 0 e := by
  rw [hV]
  simp only [pow_zero, mul_one]
  repeat' apply not_dvd_mul_of_not_dvd (by decide : Nat.Prime 7)
  all_goals apply not_dvd_pow_coprime (by decide : Nat.Prime 7); decide

private lemma no11 {a b c d : ℕ} : ¬ 11 ∣ V a b c d 0 := by
  rw [hV]
  simp only [pow_zero, mul_one]
  repeat' apply not_dvd_mul_of_not_dvd (by decide : Nat.Prime 11)
  all_goals apply not_dvd_pow_coprime (by decide : Nat.Prime 11); decide

private lemma ruleA (a b c d e : ℕ) :
    step (V a (b+1) (c+1) d e) = some (V (a+1) b c (d+1) e) := by
  have he : V a (b+1) (c+1) d e * 14 = 15 * V (a+1) b c (d+1) e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, he]
  have hp : (15 * V (a+1) b c (d+1) e) % 15 = 0 := Nat.mul_mod_right 15 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 15)]

private lemma ruleB (a b d e : ℕ) :
    step (V (a+1) (b+1) 0 d (e+1)) = some (V a b 0 d e) := by
  have h0 : (V (a+1) (b+1) 0 d (e+1) * 14) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5)
      (by decide) (by decide) (no5 V hV))
  have he : V (a+1) (b+1) 0 d (e+1) * 1 = 66 * V a b 0 d e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, ↓reduceIte, he]
  have hp : (66 * V a b 0 d e) % 66 = 0 := Nat.mul_mod_right 66 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 66)]

private lemma ruleC (a c d e : ℕ) :
    step (V (a+1) 0 c d e) = some (V a 2 c d e) := by
  have h0 : (V (a+1) 0 c d e * 14) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h1 : (V (a+1) 0 c d e * 1) % 66 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have he : V (a+1) 0 c d e * 9 = 2 * V a 2 c d e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, ↓reduceIte, he]
  have hp : (2 * V a 2 c d e) % 2 = 0 := Nat.mul_mod_right 2 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma ruleCzero (a b d : ℕ) :
    step (V (a+1) b 0 d 0) = some (V a (b+2) 0 d 0) := by
  have h0 : (V (a+1) b 0 d 0 * 14) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5)
      (by decide) (by decide) (no5 V hV))
  have h1 : (V (a+1) b 0 d 0 * 1) % 66 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 11)
      (by decide) (by decide) (no11 V hV))
  have he : V (a+1) b 0 d 0 * 9 = 2 * V a (b+2) 0 d 0 := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, ↓reduceIte, he]
  have hp : (2 * V a (b+2) 0 d 0) % 2 = 0 := Nat.mul_mod_right 2 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma ruleD (b d e : ℕ) :
    step (V 0 (b+1) 0 d e) = some (V 0 b 0 d (e+2)) := by
  have h0 : (V 0 (b+1) 0 d e * 14) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5)
      (by decide) (by decide) (no5 V hV))
  have h1 : (V 0 (b+1) 0 d e * 1) % 66 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  have h2 : (V 0 (b+1) 0 d e * 9) % 2 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  have he : V 0 (b+1) 0 d e * 121 = 3 * V 0 b 0 d (e+2) := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, h2, ↓reduceIte, he]
  have hp : (3 * V 0 b 0 d (e+2)) % 3 = 0 := Nat.mul_mod_right 3 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

private lemma ruleE (c d e : ℕ) :
    step (V 0 0 c (d+1) e) = some (V 0 0 (c+1) d e) := by
  have h0 : (V 0 0 c (d+1) e * 14) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h1 : (V 0 0 c (d+1) e * 1) % 66 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  have h2 : (V 0 0 c (d+1) e * 9) % 2 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  have h3 : (V 0 0 c (d+1) e * 121) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have he : V 0 0 c (d+1) e * 5 = 7 * V 0 0 (c+1) d e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, h2, h3, ↓reduceIte, he]
  have hp : (7 * V 0 0 (c+1) d e) % 7 = 0 := Nat.mul_mod_right 7 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 7)]

private lemma ruleF (c e : ℕ) :
    step (V 0 0 c 0 (e+1)) = some (V 1 0 (c+1) 0 e) := by
  have h0 : (V 0 0 c 0 (e+1) * 14) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h1 : (V 0 0 c 0 (e+1) * 1) % 66 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  have h2 : (V 0 0 c 0 (e+1) * 9) % 2 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  have h3 : (V 0 0 c 0 (e+1) * 121) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h4 : (V 0 0 c 0 (e+1) * 5) % 7 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7)
      (by decide) (by decide) (no7 V hV))
  have he : V 0 0 c 0 (e+1) * 10 = 11 * V 1 0 (c+1) 0 e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, h2, h3, h4, ↓reduceIte, he]
  have hp : (11 * V 1 0 (c+1) 0 e) % 11 = 0 := Nat.mul_mod_right 11 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 11)]

private lemma ruleStop (c : ℕ) :
    step (V 0 0 c 0 0) = none := by
  have h0 : (V 0 0 c 0 0 * 14) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h1 : (V 0 0 c 0 0 * 1) % 66 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  have h2 : (V 0 0 c 0 0 * 9) % 2 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  have h3 : (V 0 0 c 0 0 * 121) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h4 : (V 0 0 c 0 0 * 5) % 7 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7)
      (by decide) (by decide) (no7 V hV))
  have h5 : (V 0 0 c 0 0 * 10) % 11 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 11)
      (by decide) (by decide) (no11 V hV))
  simp only [step, program, List.findSome?_cons, h0, h1, h2, h3, h4, h5, ↓reduceIte, List.findSome?_nil]

omit hV in
private lemma tick {t x y : ℕ} (h : run t = some x) (j : step x = some y) :
    run (t+1) = some y := by
  rw [run, h, Option.bind_some, j]

/-- Convert every 7 to a 5 before using an 11. -/
theorem sevens (d c e t : ℕ) (h : run t = some (V 0 0 c d e)) :
    run (t+d) = some (V 0 0 (c+d) 0 e) := by
  induction d generalizing c t with
  | zero => simpa using h
  | succ d ih =>
    have u := tick h (ruleE V hV c d e)
    have w := ih (c+1) (t+1) u
    rwa [show t+1+d=t+(d+1) by omega, show c+1+d=c+(d+1) by omega] at w

/-- Each remaining 3 produces two 11s. -/
theorem threes (b d e t : ℕ) (h : run t = some (V 0 b 0 d e)) :
    run (t+b) = some (V 0 0 0 d (e+2*b)) := by
  induction b generalizing e t with
  | zero => simpa using h
  | succ b ih =>
    have w := ih (e+2) (t+1) (tick h (ruleD V hV b d e))
    rwa [show t+1+b=t+(b+1) by omega, show e+2+2*b=e+2*(b+1) by omega] at w

/-- Consume two 5s in three instructions, or a final single 5 in one. -/
theorem fives (c a d e t : ℕ) (h : run t = some (V a 2 c d e)) :
    ∃ x y s : ℕ, y ≤ 2 ∧ 2*x+y = 2*a+2+c ∧ s+x = a+2*c ∧
      run (t+s) = some (V x y 0 (d+c) e) := by
  induction c using Nat.strong_induction_on generalizing a d t with
  | h c ih =>
    match c with
    | 0 => exact ⟨a, 2, 0, by omega, by omega, by omega, by simpa using h⟩
    | 1 => exact ⟨a+1, 1, 1, by omega, by omega, by omega, tick h (ruleA V hV a 1 0 d e)⟩
    | c+2 =>
      have u := tick h (ruleA V hV a 1 (c+1) d e)
      have v := tick u (ruleA V hV (a+1) 0 c (d+1) e)
      have w := tick v (ruleC V hV (a+1) c (d+2) e)
      obtain ⟨x,y,s,hy,hs,ht,hw⟩ := ih c (by omega) (a+1) (d+2) (t+3) w
      refine ⟨x,y,s+3,hy,by omega,by omega,?_⟩
      rwa [show t+3+s=t+(s+3) by omega, show d+2+c=d+(c+2) by omega] at hw

/-- The last phase takes exactly a instructions before the residual 3s.
Each use of the second fraction spends an 11. -/
theorem twos (a b d e t : ℕ) (hb : e = 0 ∨ b ≤ 2) (h : run t = some (V a b 0 d e)) :
    ∃ x y i : ℕ, x+3*i=b+2*a ∧ e=y+i ∧ (y=0 ∨ x ≤ 2) ∧
      run (t+a) = some (V 0 x 0 d y) := by
  induction a generalizing b e t with
  | zero => exact ⟨b,e,0,by omega,by omega,hb,by simpa using h⟩
  | succ a ih =>
    rw [show t+(a+1)=t+1+a by omega]
    cases e with
    | zero =>
      obtain ⟨x,y,i,hx,hy,hz,hr⟩ :=
        ih (b+2) 0 (t+1) (Or.inl rfl) (tick h (ruleCzero V hV a b d))
      exact ⟨x,y,i,by omega,hy,hz,hr⟩
    | succ e =>
      cases b with
      | zero =>
        obtain ⟨x,y,i,hx,hy,hz,hr⟩ :=
          ih 2 (e+1) (t+1) (Or.inr le_rfl) (tick h (ruleC V hV a 0 d (e+1)))
        exact ⟨x,y,i,by omega,hy,hz,hr⟩
      | succ b =>
        obtain ⟨x,y,i,hx,hy,hz,hr⟩ :=
          ih b e (t+1) (Or.inr (by omega)) (tick h (ruleB V hV a b d e))
        exact ⟨x,y,i+1,by omega,by omega,hz,hr⟩

/-- At this point no 7 or 11 remains. The failed scan is separate. -/
theorem finish (d t : ℕ) (h : run t = some (V 0 0 0 d 0)) :
    run (t+d) = some (5^d) ∧ run (t+d+1) = none := by
  have u := sevens V hV d 0 0 t h
  rw [zero_add] at u
  constructor
  · rw [u,hV]; simp
  · rw [run,u,Option.bind_some,ruleStop V hV d]

/-- The exact elapsed time between consecutive visits to the two-counter states. -/
theorem returnStep (d e t : ℕ) (he : 0 < e) (h : run t = some (V 0 0 0 d e)) :
    let i := min (e-1) (d/3+1)
    run (t+(4*d+7-3*i)) = some (V 0 0 0 (d+1) (e+2*d+5-7*i)) := by
  cases e with
  | zero => omega
  | succ e =>
    intro i
    have u := sevens V hV d 0 (e+1) t h
    rw [zero_add] at u
    have v := tick u (ruleF V hV d e)
    have w := tick v (ruleC V hV 0 (d+1) 0 e)
    obtain ⟨x,y,s,hy,hp,hq,hs⟩ := fives V hV (d+1) 0 0 e (t+d+2) w
    rw [zero_add] at hs
    obtain ⟨j,r,b,hj,hr,hb,ht⟩ :=
      twos V hV x y (d+1) e (t+d+2+s) (Or.inr hy) hs
    have hi : i = b := by dsimp [i]; omega
    have hh := threes V hV j (d+1) r (t+d+2+s+x) ht
    rwa [show t+d+2+s+x+j=t+(4*d+7-3*i) by omega,
      show r+2*j=e+1+2*d+5-7*i by omega] at hh

end States

/-- The elapsed time and the next counter are given by linear formulas. -/
theorem jump (d e t : ℕ) (he : 0 < e) (h : run t = some (7^d * 11^e)) :
    let i := min (e-1) (d/3+1)
    run (t+(4*d+7-3*i)) = some (7^(d+1) * 11^(e+2*d+5-7*i)) := by
  let V := fun a b c u v : ℕ => 2^a * 3^b * 5^c * 7^u * 11^v
  have h' : run t = some (V 0 0 0 d e) := by simpa [V] using h
  simpa [V] using returnStep V (by intros; rfl) d e t he h'

theorem stop (d t : ℕ) (h : run t = some (7^d * 11^0)) :
    run (t+d) = some (5^d) ∧ run (t+d+1) = none := by
  let V := fun a b c u v : ℕ => 2^a * 3^b * 5^c * 7^u * 11^v
  exact finish V (by intros; rfl) d t (by simpa [V] using h)

theorem stays {n m : ℕ} (hn : run n = none) (h : n ≤ m) : run m = none := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact hn
  | succ k ih => rw [← Nat.add_assoc, run, ih (by omega)]; rfl

/-- The k-th return counter is continued arithmetically even past a possible
first zero. All claims about execution use only the prefix up to that zero. -/
theorem orbit_exists :
    ∃ f : ℕ → ℕ, f 0 = 4 ∧ ∀ d, f (d+1) =
      f d + 2*d + 5 - 7*min (f d-1) (d/3+1) := by
  exact ⟨Nat.rec 4 (fun d e => e+2*d+5-7*min (e-1) (d/3+1)), rfl, fun _ => rfl⟩

section Orbit

variable (f : ℕ → ℕ) (fz : f 0 = 4)
variable (fs : ∀ d, f (d+1) = f d + 2*d + 5 - 7*min (f d-1) (d/3+1))
include fs

include fz

theorem visit (d : ℕ) (hp : ∀ j < d, 0 < f j) :
    ∃ t : ℕ, d ≤ t ∧ run t = some (7^d * 11^(f d)) := by
  induction d with
  | zero =>
    rw [fz]
    exact ⟨3, by decide, by decide⟩
  | succ d ih =>
    obtain ⟨t,ht,hr⟩ := ih (fun j hj => hp j (by omega))
    refine ⟨t+(4*d+7-3*min (f d-1) (d/3+1)),by omega,?_⟩
    rw [fs d]
    exact jump d (f d) t (hp d (by omega)) hr

theorem forever_iff : (∀ n, run n ≠ none) ↔ ∀ d, 0 < f d := by
  constructor
  · intro h d
    by_contra bad
    have hz : ∃ i : ℕ, f i = 0 := ⟨d,by omega⟩
    obtain ⟨t,_,hr⟩ := visit f fz fs (Nat.find hz)
      (fun j hj => Nat.pos_of_ne_zero (Nat.find_min hz hj))
    rw [Nat.find_spec hz] at hr
    exact h _ (stop _ t hr).2
  · intro h n hn
    obtain ⟨t,ht,hr⟩ := visit f fz fs n (fun j _ => h j)
    have he := stays hn ht
    rw [hr] at he
    cases he

end Orbit

section Gates

variable (Q : ℕ → ℤ)
  (hq : ∀ d : ℕ, Q d = (2 * (d : ℤ) - 1)^2 +
    (if d % 3 = 0 then 0 else if d % 3 = 1 then 48 else 40))
include hq

theorem gate_delta (d : ℕ) :
    Q (d+1) = Q d + 24 * (((d+1)/3 : ℕ) + (2 : ℤ) - 2 * (d%3 : ℕ)) := by
  rw [hq, hq]
  push_cast
  have h : (2 * ((d : ℤ) + 1) - 1)^2 = (2 * (d : ℤ) - 1)^2 + 8 * d := by ring
  split_ifs <;> omega

theorem gate_mono {i j : ℕ} (hi : 3 ≤ i) (hij : i ≤ j) : Q i ≤ Q j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have := gate_delta Q hq j
    omega

theorem gate_three (k : ℕ) : Q (3*k) = (6*(k:ℤ)-1)^2 := by
  rw [hq, if_pos (show 3*k % 3 = 0 by omega)]
  push_cast
  ring

theorem gate_bounds {x : ℤ} (hx : 49 ≤ x) :
    let k := (x.toNat.sqrt+1)/6
    1 ≤ k ∧ Q (3*k) ≤ x ∧ x < Q (3*(k+1)) := by
  intro k
  have h6 : 6*k ≤ x.toNat.sqrt+1 ∧ x.toNat.sqrt+1 < 6*(k+1) := by dsimp [k]; omega
  have hlow : 7 ≤ x.toNat.sqrt := Nat.le_sqrt.mpr (by omega)
  have h₁ : Q (3*k) ≤ x := by
    rw [gate_three Q hq, sq]
    have h : (6*k-1)*(6*k-1) ≤ x.toNat := Nat.le_sqrt.mp (by omega)
    have h' := (Int.le_toNat (by omega : 0 ≤ x)).mp h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h'
    exact h'
  have h₂ : x < Q (3*(k+1)) := by
    rw [gate_three Q hq, sq]
    have h : x.toNat < (6*(k+1)-1)*(6*(k+1)-1) := Nat.sqrt_lt.mp (by omega)
    have h' := (Int.toNat_lt (by omega : 0 ≤ x)).mp h
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h'
    push_cast at h'
    exact h'
  exact ⟨by omega, h₁, h₂⟩

theorem gate_reachable {x : ℤ} (hx : 49 ≤ x) :
    ∃ d : ℕ, 4 ≤ d ∧ Q (d-1) ≤ x ∧ x < Q d := by
  let k := (x.toNat.sqrt+1)/6
  obtain ⟨hk,h₁,h₂⟩ : 1 ≤ k ∧ Q (3*k) ≤ x ∧ x < Q (3*(k+1)) := gate_bounds Q hq hx
  by_cases ha : x < Q (3*k+1)
  · exact ⟨3*k+1, by omega, by simpa using h₁, ha⟩
  by_cases hb : x < Q (3*k+2)
  · exact ⟨3*k+2, by omega, by rw [show 3*k+2-1=3*k+1 by omega]; omega, hb⟩
  exact ⟨3*(k+1), by omega, by rw [show 3*(k+1)-1=3*k+2 by omega]; omega, h₂⟩

theorem gate_residue (d : ℕ) : Q d % 24 = 1 := by
  induction d with
  | zero => norm_num [hq]
  | succ d ih =>
    have := gate_delta Q hq d
    omega

theorem seven_gap {j : ℕ} (hj : 13 ≤ j) :
    Q j + 6*(Q j - Q (j-1)) < Q (j+7) := by
  have h := gate_delta Q hq (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
  have h0 := gate_delta Q hq j
  have h1 := gate_delta Q hq (j+1)
  have h2 := gate_delta Q hq (j+2)
  have h3 := gate_delta Q hq (j+3)
  have h4 := gate_delta Q hq (j+4)
  have h5 := gate_delta Q hq (j+5)
  have h6 := gate_delta Q hq (j+6)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6
  rcases (by omega : j%3=0 ∨ j%3=1 ∨ j%3=2) with h|h|h <;> omega

theorem small_gap {j : ℕ} (hj : 4 ≤ j) (hlt : j < 13) :
    Q j + 6*(Q j - Q (j-1)) < Q 18 := by
  by_cases h : j ≤ 10
  · have a := gate_delta Q hq (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at a
    have b := gate_mono Q hq (by omega : 3 ≤ j) h
    have c : Q 10 = 409 := by norm_num [hq]
    have e : Q 18 = 1225 := by norm_num [hq]
    omega
  rcases (by omega : j=11 ∨ j=12) with rfl|rfl <;> norm_num [hq]

set_option maxHeartbeats 1200000 in
theorem gap_filter {k j : ℕ} (h : j < 3*k)
    (hb : 3*k ≤ j+6) (hm : (Q (3*k) - Q j) % 144 = 0) :
    (j+1=3*k ∧ k%6=2) ∨ (j+5=3*k ∧ k%6=5) := by
  have h0 := gate_delta Q hq j
  have h1 := gate_delta Q hq (j+1)
  have h2 := gate_delta Q hq (j+2)
  have h3 := gate_delta Q hq (j+3)
  have h4 := gate_delta Q hq (j+4)
  have h5 := gate_delta Q hq (j+5)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5
  rcases (by omega : 3*k=j+1 ∨ 3*k=j+2 ∨ 3*k=j+3 ∨ 3*k=j+4 ∨
      3*k=j+5 ∨ 3*k=j+6) with a|a|a|a|a|a <;> rw [a] at hm <;> omega

variable (T : ℤ → ℤ)
  (ht : ∀ x : ℤ,
    let k := (x.toNat.sqrt+1)/6
    T x = 7 * (if x < Q (3*k+1) then Q (3*k+1)
      else if x < Q (3*k+2) then Q (3*k+2) else Q (3*k+3)) - 6*x)
include ht

theorem gate_advance (x : ℤ) (hx : 49 ≤ x) {d : ℕ} (hd : 4 ≤ d)
    (hl : Q (d-1) ≤ x) (hu : x < Q d) :
    T x = 7*Q d - 6*x := by
  let k := (x.toNat.sqrt+1)/6
  obtain ⟨hk,h₁,h₂⟩ : 1 ≤ k ∧ Q (3*k) ≤ x ∧ x < Q (3*(k+1)) := gate_bounds Q hq hx
  have dlo : 3*k < d := by
    by_contra! bad
    have := gate_mono Q hq (by omega : 3 ≤ d) bad
    omega
  have dhi : d ≤ 3*k+3 := by
    by_contra! bad
    have := gate_mono Q hq (by omega : 3 ≤ 3*(k+1)) (by omega : 3*(k+1) ≤ d-1)
    omega
  rw [ht]
  change 7 * (if x < Q (3*k+1) then Q (3*k+1)
      else if x < Q (3*k+2) then Q (3*k+2) else Q (3*k+3)) - 6*x = _
  rcases (by omega : d=3*k+1 ∨ d=3*k+2 ∨ d=3*k+3) with h|h|h
  · rw [h] at hu ⊢
    rw [if_pos hu]
  · rw [h] at hu hl ⊢
    rw [show 3*k+2-1=3*k+1 by omega] at hl
    rw [if_neg (not_lt.mpr hl), if_pos hu]
  · rw [h] at hl ⊢
    rw [show 3*k+3-1=3*k+2 by omega] at hl
    have hle := gate_mono Q hq (by omega : 3 ≤ 3*k+1) (by omega : 3*k+1 ≤ 3*k+2)
    rw [if_neg (not_lt.mpr (hle.trans hl)), if_neg (not_lt.mpr hl)]

theorem visit_bounds (n : ℕ) :
    49 ≤ T^[n] 49 ∧ T^[n] 49 % 7 = 0 ∧ T^[n] 49 % 24 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨d,hd,hl,hu⟩ := gate_reachable Q hq ih.1
    rw [Function.iterate_succ_apply', gate_advance Q hq T ht _ ih.1 hd hl hu]
    have := gate_residue Q hq d
    omega

/-- A hit on a square threshold has precisely two possible last jumps. -/
theorem landing {n k : ℕ} (hk : 1 ≤ k) (hit : T^[n] 49 = Q (3*k)) :
    (∃ z : ℕ, k = 42*z+20) ∨ (∃ z : ℕ, k = 42*z+41) := by
  have hu := (visit_bounds Q hq T ht n).2.1
  rw [hit, gate_three Q hq] at hu
  have hp : Prime (7 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have h₇ : (7 : ℤ) ∣ 6*(k:ℤ)-1 := hp.dvd_of_dvd_pow (Int.dvd_of_emod_eq_zero hu)
  have h₆ : 6 ≤ k := by omega
  have hlo := gate_mono Q hq (by omega : 3 ≤ 18) (by omega : 18 ≤ 3*k)
  have hi : Q 18 = 1225 := by norm_num [hq]
  cases n with
  | zero =>
    rw [Function.iterate_zero_apply] at hit
    omega
  | succ n =>
    obtain ⟨hx,_,hr⟩ := visit_bounds Q hq T ht n
    obtain ⟨j,hj,hl,hu⟩ := gate_reachable Q hq hx
    rw [Function.iterate_succ_apply', gate_advance Q hq T ht _ hx hj hl hu] at hit
    have hju : j < 3*k := by
      by_contra! bad
      have := gate_mono Q hq (by omega : 3 ≤ 3*k) bad
      omega
    have hjl : 3*k ≤ j + 6 := by
      by_contra! bad
      by_cases hjb : 13 ≤ j
      · have h1 := seven_gap Q hq hjb
        have h2 := gate_mono Q hq (by omega : 3 ≤ j+7) (by omega : j+7 ≤ 3*k)
        omega
      · have := small_gap Q hq hj (by omega)
        omega
    have hmod := gate_residue Q hq j
    rcases gap_filter Q hq hju hjl (by omega) with h|h
    · exact Or.inl ⟨k/42,by omega⟩
    · exact Or.inr ⟨k/42,by omega⟩

omit ht in
set_option maxHeartbeats 800000 in
/-- A gap of seven can occur only if the jump starts at a square threshold. -/
theorem six_gate {x : ℤ} {j : ℕ} (hj : 4 ≤ j)
    (hl : Q (j-1) ≤ x) (hm : x % 24 = 1)
    (hs : ∀ k : ℕ, 1 ≤ k → x ≠ Q (3*k)) :
    7*Q j - 6*x < Q (j+6) := by
  have h := gate_delta Q hq (j-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
  have h0 := gate_delta Q hq j
  have h1 := gate_delta Q hq (j+1)
  have h2 := gate_delta Q hq (j+2)
  have h3 := gate_delta Q hq (j+3)
  have h4 := gate_delta Q hq (j+4)
  have h5 := gate_delta Q hq (j+5)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 h5
  by_cases hcase : j%3=1
  · have hc := hs ((j-1)/3) (by omega)
    rw [show 3*((j-1)/3)=j-1 by omega] at hc
    have := gate_residue Q hq (j-1)
    omega
  · rcases (by omega : j%3=0 ∨ j%3=2) with h'|h' <;> omega

theorem reverse_word (n : ℕ) {i : ℕ} (hi : 4 ≤ i)
    (hl : Q (i-1) ≤ T^[n] 49) (hu : T^[n] 49 ≤ Q i)
    (hp : ∀ r < n, ∀ k : ℕ, 1 ≤ k → T^[r] 49 ≠ Q (3*k)) :
    4+n ≤ i ∧ i ≤ 4+6*n ∧ ∃ g : ℕ → ℕ, g 0=i ∧ g n=4 ∧
      ∀ r < n, g (r+1) < g r ∧ g r ≤ g (r+1)+6 ∧
        T^[n-r] 49 = 7*Q (g (r+1)) - 6*T^[n-(r+1)] 49 := by
  induction n generalizing i with
  | zero =>
    rw [Function.iterate_zero_apply] at hl
    have he : i=4 := by
      by_contra bad
      have := gate_mono Q hq (by omega : 3 ≤ 4) (by omega : 4 ≤ i-1)
      have : Q 4 = 97 := by norm_num [hq]
      omega
    exact ⟨by omega,by omega,fun _ => 4,he.symm,rfl,fun r hr => by omega⟩
  | succ n ih =>
    obtain ⟨hx,_,hm⟩ := visit_bounds Q hq T ht n
    obtain ⟨j,hj,hlo,hup⟩ := gate_reachable Q hq hx
    have he : T^[n+1] 49 = 7*Q j - 6*T^[n] 49 := by
      rw [Function.iterate_succ_apply',gate_advance Q hq T ht _ hx hj hlo hup]
    have huj : j < i := by
      by_contra! bad
      have := gate_mono Q hq (by omega : 3 ≤ i) bad
      omega
    have hlj : i ≤ j+6 := by
      by_contra! bad
      have := gate_mono Q hq (by omega : 3 ≤ j+6) (by omega : j+6 ≤ i-1)
      have := six_gate Q hq hj hlo hm (hp n (by omega))
      omega
    obtain ⟨ha,hb,g,hg,hf,hrest⟩ := ih hj hlo hup.le (fun r hr => hp r (by omega))
    refine ⟨by omega,by omega,fun r => if r=0 then i else g (r-1),
      by simp,by simp [hf],?_⟩
    intro r hr
    cases r with
    | zero => simpa [hg] using (show j < i ∧ i ≤ j+6 ∧
        T^[n+1] 49 = 7*Q j - 6*T^[n] 49 from ⟨huj,hlj,he⟩)
    | succ r => simpa using hrest r (by omega)

omit ht hq in
theorem prefix_formula (n : ℕ) (g : ℕ → ℕ)
    (hw : ∀ r < n, g (r+1) < g r ∧ g r ≤ g (r+1)+6 ∧
        T^[n-r] 49 = 7*Q (g (r+1)) - 6*T^[n-(r+1)] 49)
    (h : ℕ) (hh : h ≤ n) :
    T^[n] 49 = 7*(∑ r ∈ Finset.range h, (-6 : ℤ)^r * Q (g (r+1))) +
      (-6 : ℤ)^h * T^[n-h] 49 := by
  induction h with
  | zero => simp
  | succ h ih =>
    specialize ih (by omega)
    rw [(hw h hh).2.2] at ih
    rw [Finset.sum_range_succ,pow_succ]
    calc
      _ = _ := ih
      _ = _ := by ring

theorem congruence_filter (n : ℕ) {i : ℕ} (hi : 4 ≤ i)
    (he : T^[n] 49 = Q i)
    (hp : ∀ r < n, ∀ k : ℕ, 1 ≤ k → T^[r] 49 ≠ Q (3*k)) :
    4+n ≤ i ∧ i ≤ 4+6*n ∧ ∃ g : ℕ → ℕ, g 0=i ∧ g n=4 ∧
      (∀ r < n, g (r+1) < g r ∧ g r ≤ g (r+1)+6) ∧
      ∀ h ≤ n, ∃ b : ℤ, 0 ≤ b ∧ (h=n → b=0) ∧
        Q i = 7*(∑ r ∈ Finset.range h, (-6 : ℤ)^r * Q (g (r+1))) +
          (-6 : ℤ)^h * (49 + 168*b) := by
  have hl : Q (i-1) ≤ T^[n] 49 := by
    rw [he]
    exact gate_mono Q hq (by omega) (by omega)
  obtain ⟨ha,hb,g,hg,hf,hw⟩ := reverse_word Q hq T ht n hi hl he.le hp
  refine ⟨ha,hb,g,hg,hf,fun r hr => ⟨(hw r hr).1,(hw r hr).2.1⟩,?_⟩
  intro h hh
  have hval := visit_bounds Q hq T ht (n-h)
  refine ⟨(T^[n-h] 49 - 49)/168, by omega, ?_, ?_⟩
  · rintro rfl
    norm_num
  · have hr : 49 + 168*((T^[n-h] 49 - 49)/168) = T^[n-h] 49 := by omega
    rw [hr, ← he]
    exact prefix_formula Q T n g hw h hh

omit ht in
theorem initial_gates (d : ℕ) (h : d < 4) : Q d ≤ 49 := by
  rcases (by omega : d=0 ∨ d=1 ∨ d=2 ∨ d=3) with rfl|rfl|rfl|rfl <;> norm_num [hq]

variable (f : ℕ → ℕ) (fz : f 0 = 4)
  (fs : ∀ d, f (d+1) = f d + 2*d + 5 - 7*min (f d-1) (d/3+1))
  (S : ℕ → ℤ)
  (hs : ∀ d, S d = Q d + 24*((f d : ℤ) - (d/3 : ℕ) - 2))

include fs hs
omit ht in
theorem state_step (d : ℕ) (hp : 0 < f d) :
    (Q d ≤ S d ∧ S (d+1) = S d) ∨
    (S d < Q d ∧ S (d+1) = 7*Q d - 6*S d) := by
  have h := gate_delta Q hq d
  have hb := fs d
  rw [hs d, hs (d+1)]
  omega

include fz

/-- Decoding the state at a return index. A high transition leaves it alone.
The low transitions are precisely the jumps of the autonomous map. -/
theorem synchronized (d : ℕ) (hp : ∀ i < d, 0 < f i) :
    (∃ n, T^[n] 49 = S d) ∧ Q (d-1) ≤ S d := by
  induction d with
  | zero =>
    have e : S 0 = 49 := by norm_num [hs,hq,fz]
    exact ⟨⟨0, by simp [e]⟩, by norm_num [e,hq]⟩
  | succ d ih =>
    obtain ⟨⟨n,hn⟩,hl⟩ := ih (fun j hj => hp j (by omega))
    rw [Nat.add_sub_cancel]
    rcases state_step Q hq f fs S hs d (hp d (by omega)) with h|h
    · exact ⟨⟨n, hn.trans h.2.symm⟩, h.2.symm ▸ h.1⟩
    · have hx := (visit_bounds Q hq T ht n).1
      rw [hn] at hx
      have hd : 4 ≤ d := by
        by_contra! bad
        have := initial_gates Q hq d bad
        omega
      refine ⟨⟨n+1,?_⟩,by omega⟩
      rw [Function.iterate_succ_apply', hn, gate_advance Q hq T ht _ hx hd hl h.1, h.2]

/-- The converse synchronization uses monotonicity of the thresholds. -/
theorem realize (hp : ∀ i, 0 < f i) (n : ℕ) :
    ∃ d : ℕ, 4 ≤ d ∧ Q (d-1) ≤ T^[n] 49 ∧ T^[n] 49 < Q d ∧ S d = T^[n] 49 := by
  have plateau (a j : ℕ) (x : ℤ) (hx : 49 ≤ x) (ha : S a = x)
      (haj : a ≤ j) (hj : Q (j-1) ≤ x) : S j = x := by
    suffices ∀ i, a ≤ i → i ≤ j → S i = x from this j haj le_rfl
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => ha
    | succ i hi ih =>
      intro hij
      have hiq : Q i ≤ x := by
        by_cases h : i < 4
        · exact (initial_gates Q hq i h).trans hx
        · exact (gate_mono Q hq (by omega : 3 ≤ i) (by omega : i ≤ j-1)).trans hj
      have := state_step Q hq f fs S hs i (hp i)
      have := ih (by omega)
      omega
  induction n with
  | zero =>
    obtain ⟨d,hd,hl,hu⟩ := gate_reachable Q hq (le_refl 49)
    exact ⟨d,hd,hl,hu, plateau 0 d 49 le_rfl (by norm_num [hs,hq,fz]) (by omega) hl⟩
  | succ n ih =>
    obtain ⟨i,hi,hl,hu,hm⟩ := ih
    have hh := (visit_bounds Q hq T ht n).1
    have he : T^[n+1] 49 = 7*Q i - 6*T^[n] 49 := by
      rw [Function.iterate_succ_apply', gate_advance Q hq T ht _ hh hi hl hu]
    have hx := (visit_bounds Q hq T ht (n+1)).1
    obtain ⟨j,hj,hlo,hup⟩ := gate_reachable Q hq hx
    have hij : i < j := by
      by_contra! bad
      have := gate_mono Q hq (by omega : 3 ≤ j) bad
      omega
    have := state_step Q hq f fs S hs i (hp i)
    exact ⟨j,hj,hlo,hup,plateau (i+1) j _ hx (by omega) hij hlo⟩

theorem no_hit (hp : ∀ d, 0 < f d) (n k : ℕ) (hk : 1 ≤ k) :
    T^[n] 49 ≠ Q (3*k) := by
  intro he
  obtain ⟨j,hj,hl,hu,hm⟩ := realize Q hq T ht f fz fs S hs hp n
  have hu' : 3*k < j := by
    by_contra! bad
    have := gate_mono Q hq (by omega : 3 ≤ j) bad
    omega
  have e := gate_delta Q hq (3*k)
  have hj' : j = 3*k+1 := by
    by_contra bad
    have := gate_mono Q hq (by omega : 3 ≤ 3*k+1) (by omega : 3*k+1 ≤ j-1)
    omega
  rw [hj'] at hm
  have := hp (3*k+1)
  rw [hs] at hm
  omega

omit ht fs hs fz in
theorem eq_odd (z : ℕ) :
    Q (3*(42*z+20)) = (252*(z:ℤ)+119)^2 := by
  rw [gate_three Q hq]
  push_cast
  ring

omit ht fs hs fz in
theorem eq_even (z : ℕ) :
    Q (3*(42*z+41)) = (252*(z:ℤ)+245)^2 := by
  rw [gate_three Q hq]
  push_cast
  ring

theorem transfer :
    (∀ d : ℕ, 0 < f d) ↔
      (∀ z n : ℕ, T^[n] 49 ≠ (252*(z:ℤ)+119)^2) ∧
      (∀ z n : ℕ, T^[n] 49 ≠ (252*(z:ℤ)+245)^2) := by
  constructor
  · intro hp
    constructor
    · intro z n
      rw [← eq_odd Q hq]
      exact no_hit Q hq T ht f fz fs S hs hp n _ (by omega)
    · intro z n
      rw [← eq_even Q hq]
      exact no_hit Q hq T ht f fz fs S hs hp n _ (by omega)
  · rintro ⟨ho,he⟩ d
    by_contra bad
    have ex : ∃ i : ℕ, f i = 0 := ⟨d,by omega⟩
    have lift (j : ℕ) (hj : f j = 0) (hp : ∀ i < j, 0 < f i) : False := by
      cases j with
      | zero => omega
      | succ i =>
        obtain ⟨⟨n,hn⟩,hl⟩ := synchronized Q hq T ht f fz fs S hs (i+1) hp
        rw [Nat.add_sub_cancel] at hl
        have e := gate_delta Q hq i
        have b := hs (i+1)
        have hb := (visit_bounds Q hq T ht n).1
        have hi : 3 ≤ i := by
          by_contra! hc
          have h1 : Q 0 = 1 := by norm_num [hq]
          have heq : i = 0 := by omega
          subst i
          omega
        have hi' : i=3*(i/3) := by omega
        have hn' : T^[n] 49 = Q (3*(i/3)) := by rw [← hi']; omega
        rcases landing Q hq T ht (by omega : 1 ≤ i/3) hn' with ⟨z,hz⟩|⟨z,hz⟩
        · rw [hz, eq_odd Q hq] at hn'
          exact ho z n hn'
        · rw [hz, eq_even Q hq] at hn'
          exact he z n hn'
    exact lift (Nat.find ex) (Nat.find_spec ex)
      (fun i hi => Nat.pos_of_ne_zero (Nat.find_min ex hi))

/-- We may require the whole prefix filter at the first square hit without
weakening either implication of the nonhalting equivalence. -/
theorem guarded_transfer :
    let eligible : ℕ → ℕ → Prop := fun i n =>
      4+n ≤ i ∧ i ≤ 4+6*n ∧ ∃ g : ℕ → ℕ, g 0=i ∧ g n=4 ∧
        (∀ r < n, g (r+1) < g r ∧ g r ≤ g (r+1)+6) ∧
        ∀ h ≤ n, ∃ b : ℤ, 0 ≤ b ∧ (h=n → b=0) ∧
          Q i = 7*(∑ r ∈ Finset.range h, (-6 : ℤ)^r * Q (g (r+1))) +
            (-6 : ℤ)^h * (49 + 168*b)
    (∀ d : ℕ, 0 < f d) ↔
      (∀ z n : ℕ, eligible (126*z+60) n → T^[n] 49 ≠ (252*(z:ℤ)+119)^2) ∧
      (∀ z n : ℕ, eligible (126*z+123) n → T^[n] 49 ≠ (252*(z:ℤ)+245)^2) := by
  intro eligible
  rw [transfer Q hq T ht f fz fs S hs]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨fun z n _ => h₁ z n,fun z n _ => h₂ z n⟩
  · rintro ⟨h₁,h₂⟩
    have avoid (n k : ℕ) (hk : 1 ≤ k) : T^[n] 49 ≠ Q (3*k) := by
      classical
      intro he
      have ex : ∃ r : ℕ, ∃ m : ℕ, 1 ≤ m ∧ T^[r] 49 = Q (3*m) := ⟨n,k,hk,he⟩
      let s := Nat.find ex
      obtain ⟨m,hm,hv⟩ := Nat.find_spec ex
      have hp : ∀ r < s, ∀ a : ℕ, 1 ≤ a → T^[r] 49 ≠ Q (3*a) := by
        intro r hr a ha hy
        exact Nat.find_min ex hr ⟨a,ha,hy⟩
      change T^[s] 49 = Q (3*m) at hv
      rcases landing Q hq T ht hm hv with ⟨z,hz⟩|⟨z,hz⟩
      · have hy : eligible (3*m) s :=
          congruence_filter Q hq T ht s (by omega) hv hp
        rw [show 3*m=126*z+60 by omega] at hy
        rw [hz,eq_odd Q hq] at hv
        exact h₁ z s hy hv
      · have hy : eligible (3*m) s :=
          congruence_filter Q hq T ht s (by omega) hv hp
        rw [show 3*m=126*z+123 by omega] at hy
        rw [hz,eq_even Q hq] at hv
        exact h₂ z s hy hv
    constructor
    · intro z n
      rw [← eq_odd Q hq]
      exact avoid n _ (by omega)
    · intro z n
      rw [← eq_even Q hq]
      exact avoid n _ (by omega)

end Gates

def H1 : Prop :=
  let Q : ℕ → ℤ := fun d =>
    (2 * (d : ℤ) - 1)^2 + (if d % 3 = 0 then 0 else if d % 3 = 1 then 48 else 40)
  let T : ℤ → ℤ := fun x =>
    let k := (x.toNat.sqrt+1)/6
    7 * (if x < Q (3*k+1) then Q (3*k+1)
      else if x < Q (3*k+2) then Q (3*k+2) else Q (3*k+3)) - 6*x
  let eligible : ℕ → ℕ → Prop := fun i n =>
    4+n ≤ i ∧ i ≤ 4+6*n ∧ ∃ g : ℕ → ℕ, g 0=i ∧ g n=4 ∧
      (∀ r < n, g (r+1) < g r ∧ g r ≤ g (r+1)+6) ∧
      ∀ h ≤ n, ∃ b : ℤ, 0 ≤ b ∧ (h=n → b=0) ∧
        Q i = 7*(∑ r ∈ Finset.range h, (-6 : ℤ)^r * Q (g (r+1))) +
          (-6 : ℤ)^h * (49 + 168*b)
  ∀ z n : ℕ, eligible (126*z+60) n → T^[n] 49 ≠ (252*(z:ℤ)+119)^2

def H2 : Prop :=
  let Q : ℕ → ℤ := fun d =>
    (2 * (d : ℤ) - 1)^2 + (if d % 3 = 0 then 0 else if d % 3 = 1 then 48 else 40)
  let T : ℤ → ℤ := fun x =>
    let k := (x.toNat.sqrt+1)/6
    7 * (if x < Q (3*k+1) then Q (3*k+1)
      else if x < Q (3*k+2) then Q (3*k+2) else Q (3*k+3)) - 6*x
  let eligible : ℕ → ℕ → Prop := fun i n =>
    4+n ≤ i ∧ i ≤ 4+6*n ∧ ∃ g : ℕ → ℕ, g 0=i ∧ g n=4 ∧
      (∀ r < n, g (r+1) < g r ∧ g r ≤ g (r+1)+6) ∧
      ∀ h ≤ n, ∃ b : ℤ, 0 ≤ b ∧ (h=n → b=0) ∧
        Q i = 7*(∑ r ∈ Finset.range h, (-6 : ℤ)^r * Q (g (r+1))) +
          (-6 : ℤ)^h * (49 + 168*b)
  ∀ z n : ℕ, eligible (126*z+123) n → T^[n] 49 ≠ (252*(z:ℤ)+245)^2

theorem equivalent : (∀ n, run n ≠ none) ↔ H1 ∧ H2 := by
  obtain ⟨f,fz,fs⟩ := orbit_exists
  let Q : ℕ → ℤ := fun d =>
    (2 * (d : ℤ) - 1)^2 + (if d % 3 = 0 then 0 else if d % 3 = 1 then 48 else 40)
  let T : ℤ → ℤ := fun x =>
    let k := (x.toNat.sqrt+1)/6
    7 * (if x < Q (3*k+1) then Q (3*k+1)
      else if x < Q (3*k+2) then Q (3*k+2) else Q (3*k+3)) - 6*x
  let S : ℕ → ℤ := fun d => Q d + 24*((f d : ℤ) - (d/3 : ℕ) - 2)
  exact (forever_iff f fz fs).trans
    (guarded_transfer Q (fun _ => rfl) T (fun _ => rfl) f fz fs S (fun _ => rfl))

theorem main : H1 → H2 → type_of% @OMA.S_fractran_time_vampire.main := by
  intro h₁ h₂
  exact equivalent.mpr ⟨h₁,h₂⟩

end OMA.R_fractran_time_vampire_R2
