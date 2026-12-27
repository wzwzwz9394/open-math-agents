import OMAStatements.S_fenrir_fractran_22
import Mathlib

/-!
# Fenrir, holdout 29

Source: https://wiki.bbchallenge.org/wiki/Fractran#Size_22:_Fenrir
Credit: @Antimony67. Program as stated by @thatoneguy006.
The exponent of 2 is the height. The exponent of 11 drives the walk.
These are in the opposite order in the statement of the Hydra problem.
We derive the transition and elapsed time from the original five fractions,
including the exceptional transition at height zero, and then work with
prefixes of the deterministic parity sequence.

At visit j the height a and the exponent x of 11 obey 3t+17=23x+31a
in the original time t. A first failed scan can occur only at 115r+75,
with last state 11^(15r+11). Looking three visits back leaves just two
possibilities for the height and x modulo 48.

Put w=3x+4. The identity 2w_next + 27b = 5w, b=x mod 2, translates
those two cases into finite equations in powers of 2 and 5. Dividing
backwards by five recovers the prefix from either equation. Thus the
conjunction of the two avoidance statements is equivalent to the goal.
The lemma few_words bounds the frequency of low counts over a complete
set of seeds. It makes no randomness assumption on the fixed seed.
-/

namespace OMA.R_fenrir_fractran_22_R1
open OMA.S_fenrir_fractran_22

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


private lemma no49 {a c : ℕ} : ¬ 49 ∣ V a 0 c 1 0 := by
  intro h
  have e : V a 0 c 1 0 = 7 * V a 0 c 0 0 := by simp only [hV]; ring
  rw [e] at h
  apply no7 V hV (a:=a) (b:=0) (c:=c) (e:=0)
  obtain ⟨j,hj⟩ := h
  exact ⟨j,by omega⟩

private lemma cancel35 (a b c d e : ℕ) :
    step (V a (b+1) (c+1) d e) = some (V a b c d e) := by
  have he : V a (b+1) (c+1) d e * 1 = 15 * V a b c d e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, he]
  have hp : (15 * V a b c d e) % 15 = 0 := Nat.mul_mod_right 15 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 15)]

private lemma split77 (a b d e : ℕ) :
    step (V a b 0 (d+1) (e+1)) = some (V a (b+3) 0 d e) := by
  have h0 : (V a b 0 (d+1) (e+1) * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5)
      (by decide) (by decide) (no5 V hV))
  have he : V a b 0 (d+1) (e+1) * 27 = 77 * V a (b+3) 0 d e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, ↓reduceIte, he]
  have hp : (77 * V a (b+3) 0 d e) % 77 = 0 := Nat.mul_mod_right 77 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 77)]

private lemma split77Zero (a c d e : ℕ) :
    step (V a 0 c (d+1) (e+1)) = some (V a 3 c d e) := by
  have h0 : (V a 0 c (d+1) (e+1) * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have he : V a 0 c (d+1) (e+1) * 27 = 77 * V a 3 c d e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, ↓reduceIte, he]
  have hp : (77 * V a 3 c d e) % 77 = 0 := Nat.mul_mod_right 77 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 77)]

private lemma expand3 (a b d : ℕ) :
    step (V a (b+1) 0 d 0) = some (V a b 0 (d+2) 0) := by
  have h0 : (V a (b+1) 0 d 0 * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5)
      (by decide) (by decide) (no5 V hV))
  have h1 : (V a (b+1) 0 d 0 * 27) % 77 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 11)
      (by decide) (by decide) (no11 V hV))
  have he : V a (b+1) 0 d 0 * 49 = 3 * V a b 0 (d+2) 0 := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, ↓reduceIte, he]
  have hp : (3 * V a b 0 (d+2) 0) % 3 = 0 := Nat.mul_mod_right 3 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

private lemma expandBare (a b e : ℕ) :
    step (V a (b+1) 0 0 e) = some (V a b 0 2 e) := by
  have h0 : (V a (b+1) 0 0 e * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5)
      (by decide) (by decide) (no5 V hV))
  have h1 : (V a (b+1) 0 0 e * 27) % 77 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7)
      (by decide) (by decide) (no7 V hV))
  have he : V a (b+1) 0 0 e * 49 = 3 * V a b 0 2 e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, ↓reduceIte, he]
  have hp : (3 * V a b 0 2 e) % 3 = 0 := Nat.mul_mod_right 3 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

private lemma expandLast (a e : ℕ) :
    step (V a 1 0 0 e) = some (V a 0 0 2 e) := by
  have h0 : (V a 1 0 0 e * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 5)
      (by decide) (by decide) (no5 V hV))
  have h1 : (V a 1 0 0 e * 27) % 77 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7)
      (by decide) (by decide) (no7 V hV))
  have he : V a 1 0 0 e * 49 = 3 * V a 0 0 2 e := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, ↓reduceIte, he]
  have hp : (3 * V a 0 0 2 e) % 3 = 0 := Nat.mul_mod_right 3 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

private lemma convert49 (a c d : ℕ) :
    step (V a 0 c (d+2) 0) = some (V (a+1) 0 (c+1) d 0) := by
  have h0 : (V a 0 c (d+2) 0 * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h1 : (V a 0 c (d+2) 0 * 27) % 77 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 11)
      (by decide) (by decide) (no11 V hV))
  have h2 : (V a 0 c (d+2) 0 * 49) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have he : V a 0 c (d+2) 0 * 10 = 49 * V (a+1) 0 (c+1) d 0 := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, h2, ↓reduceIte, he]
  have hp : (49 * V (a+1) 0 (c+1) d 0) % 49 = 0 := Nat.mul_mod_right 49 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 49)]

private lemma emit11 (a c e : ℕ) :
    step (V (a+1) 0 c 0 e) = some (V a 1 c 0 (e+1)) := by
  have h0 : (V (a+1) 0 c 0 e * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h1 : (V (a+1) 0 c 0 e * 27) % 77 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7)
      (by decide) (by decide) (no7 V hV))
  have h2 : (V (a+1) 0 c 0 e * 49) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h3 : (V (a+1) 0 c 0 e * 10) % 49 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7)
      (by decide) (by decide) (no7 V hV))
  have he : V (a+1) 0 c 0 e * 33 = 2 * V a 1 c 0 (e+1) := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, h2, h3, ↓reduceIte, he]
  have hp : (2 * V a 1 c 0 (e+1)) % 2 = 0 := Nat.mul_mod_right 2 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma emitOther (a c : ℕ) :
    step (V (a+1) 0 c 1 0) = some (V a 1 c 1 1) := by
  have h0 : (V (a+1) 0 c 1 0 * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h1 : (V (a+1) 0 c 1 0 * 27) % 77 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 11)
      (by decide) (by decide) (no11 V hV))
  have h2 : (V (a+1) 0 c 1 0 * 49) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h3 : (V (a+1) 0 c 1 0 * 10) % 49 ≠ 0 := by
    apply mod_ne_zero_of_not_dvd
    exact fun hd => no49 V hV ((show Nat.Coprime 49 10 by decide).dvd_of_dvd_mul_right hd)
  have he : V (a+1) 0 c 1 0 * 33 = 2 * V a 1 c 1 1 := by
    simp only [hV]; ring
  simp only [step, program, List.findSome?_cons, h0, h1, h2, h3, ↓reduceIte, he]
  have hp : (2 * V a 1 c 1 1) % 2 = 0 := Nat.mul_mod_right 2 _
  simp [hp, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

private lemma ruleStop (e : ℕ) :
    step (V 0 0 0 0 e) = none := by
  have h0 : (V 0 0 0 0 e * 1) % 15 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h1 : (V 0 0 0 0 e * 27) % 77 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7)
      (by decide) (by decide) (no7 V hV))
  have h2 : (V 0 0 0 0 e * 49) % 3 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 3)
      (by decide) (by decide) (no3 V hV))
  have h3 : (V 0 0 0 0 e * 10) % 49 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 7)
      (by decide) (by decide) (no7 V hV))
  have h4 : (V 0 0 0 0 e * 33) % 2 ≠ 0 :=
    mod_ne_zero_of_not_dvd (not_dvd_of_prime_not_dvd_mul (by decide : Nat.Prime 2)
      (by decide) (by decide) (no2 V hV))
  simp only [step, program, List.findSome?_cons, h0, h1, h2, h3, h4, ↓reduceIte, List.findSome?_nil]

omit hV in
private lemma tick {t x y : ℕ} (h : run t = some x) (j : step x = some y) :
    run (t+1) = some y := by
  rw [run, h, Option.bind_some, j]

/-- One pair of 11s can be spent in three instructions. -/
theorem spend (k a b r t : ℕ) (h : run t = some (V a b 0 2 (2*k+r))) :
    run (t+3*k) = some (V a (b+5*k) 0 2 r) := by
  induction k generalizing b t with
  | zero => simpa using h
  | succ k ih =>
    rw [show 2*(k+1)+r=2*k+r+1+1 by omega] at h
    have u := tick h (split77 V hV a b 1 (2*k+r+1))
    have v := tick u (split77 V hV a (b+3) 0 (2*k+r))
    have w := tick v (expandBare V hV a (b+5) (2*k+r))
    have z := ih (b+5) (t+3) w
    rwa [show t+3+3*k=t+3*(k+1) by omega, show b+5+5*k=b+5*(k+1) by omega] at z

theorem expand (b a d t : ℕ) (h : run t = some (V a b 0 d 0)) :
    run (t+b) = some (V a 0 0 (d+2*b) 0) := by
  induction b generalizing d t with
  | zero => simpa using h
  | succ b ih =>
    have u := ih (d+2) (t+1) (tick h (expand3 V hV a b d))
    rwa [show t+1+b=t+(b+1) by omega,show d+2+2*b=d+2*(b+1) by omega] at u

theorem convert (k a c d t : ℕ) (h : run t = some (V a 0 c (2*k+d) 0)) :
    run (t+k) = some (V (a+k) 0 (c+k) d 0) := by
  induction k generalizing a c t with
  | zero => simpa using h
  | succ k ih =>
    rw [show 2*(k+1)+d=2*k+d+2 by omega] at h
    have u := ih (a+1) (c+1) (t+1) (tick h (convert49 V hV a c (2*k+d)))
    rwa [show t+1+k=t+(k+1) by omega, show a+1+k=a+(k+1) by omega,
      show c+1+k=c+(k+1) by omega] at u

theorem empty0 (c a e t : ℕ) (h : run t = some (V (a+c) 0 c 0 e)) :
    run (t+2*c) = some (V a 0 0 0 (e+c)) := by
  induction c generalizing t e with
  | zero => simpa using h
  | succ c ih =>
    have u := tick h (emit11 V hV (a+c) (c+1) e)
    have v := tick u (cancel35 V hV (a+c) 0 c 0 (e+1))
    have w := ih (e+1) (t+2) v
    rwa [show t+2+2*c=t+2*(c+1) by omega,show e+1+c=e+(c+1) by omega] at w

theorem empty1 (c a e t : ℕ) (h : run t = some (V (a+c) 1 c 0 e)) :
    run (t+2*c) = some (V a 1 0 0 (e+c)) := by
  induction c generalizing t e with
  | zero => simpa using h
  | succ c ih =>
    have u := tick h (cancel35 V hV (a+c+1) 0 c 0 e)
    have v := tick u (emit11 V hV (a+c) c e)
    have w := ih (e+1) (t+2) v
    rwa [show t+2+2*c=t+2*(c+1) by omega,show e+1+c=e+(c+1) by omega] at w

/-- An even argument first reaches a pure 2,11 state. -/
theorem even_split (k a t : ℕ) (h : run t = some (V a 0 0 2 (2*k))) :
    run (t+(23*k+3)) = some (V a 0 0 0 (5*k+1)) := by
  have u := spend V hV k a 0 0 t h
  rw [zero_add] at u
  have v := expand V hV (5*k) a 2 _ u
  rw [show 2+2*(5*k)=2*(5*k+1)+0 by omega] at v
  have w := convert V hV (5*k+1) a 0 0 _ v
  rw [zero_add] at w
  have y := empty0 V hV (5*k+1) a 0 _ w
  rwa [zero_add, show t+3*k+5*k+(5*k+1)+2*(5*k+1) = t+(23*k+3) by omega] at y

theorem even_down (k a t : ℕ) (h : run t = some (V (a+1) 0 0 2 (2*k))) :
    run (t+(23*k+5)) = some (V a 0 0 2 (5*k+2)) := by
  have u := even_split V hV k (a+1) t h
  have v := tick u (emit11 V hV a 0 (5*k+1))
  have w := tick v (expandLast V hV a (5*k+2))
  rwa [show t+(23*k+3)+1+1=t+(23*k+5) by omega] at w

theorem even_stop (k t : ℕ) (h : run t = some (V 0 0 0 2 (2*k))) :
    run (t+(23*k+3)) = some (11^(5*k+1)) ∧ run (t+(23*k+4)) = none := by
  have u := even_split V hV k 0 t h
  constructor
  · rw [u,hV]; simp
  · rw [show t+(23*k+4)=t+(23*k+3)+1 by omega, run,u,Option.bind_some,ruleStop V hV]

theorem odd_up (k a t : ℕ) (h : run t = some (V a 0 0 2 (2*k+1))) :
    run (t+(23*k+13)) = some (V (a+2) 0 0 2 (5*k)) := by
  have u := spend V hV k a 0 1 t h
  rw [zero_add] at u
  have v := tick u (split77 V hV a (5*k) 1 0)
  have p := expand V hV (5*k+3) a 1 _ v
  rw [show 1+2*(5*k+3)=2*(5*k+3)+1 by omega] at p
  have q := convert V hV (5*k+3) a 0 1 _ p
  rw [zero_add,show a+(5*k+3)=a+2+5*k+1 by omega] at q
  have b := tick q (emitOther V hV (a+2+5*k) (5*k+3))
  have c := tick b (cancel35 V hV (a+2+5*k) 0 (5*k+2) 1 1)
  have d := tick c (split77Zero V hV (a+2+5*k) (5*k+2) 0 0)
  have e := tick d (cancel35 V hV (a+2+5*k) 2 (5*k+1) 0 0)
  have f := tick e (cancel35 V hV (a+2+5*k) 1 (5*k) 0 0)
  have g := empty1 V hV (5*k) (a+2) 0 _ f
  rw [zero_add] at g
  have r := tick g (expandLast V hV (a+2) (5*k))
  rwa [show t+3*k+1+(5*k+3)+(5*k+3)+1+1+1+1+1+2*(5*k)+1=t+(23*k+13) by omega] at r

end States

theorem nextEven (k a t : ℕ) (h : run t = some (2^(a+1)*49*11^(2*k))) :
    run (t+(23*k+5)) = some (2^a*49*11^(5*k+2)) := by
  let V := fun a b c d e : ℕ => 2^a * 3^b * 5^c * 7^d * 11^e
  have h' : run t = some (V (a+1) 0 0 2 (2*k)) := by simpa [V, show (7:ℕ)^2=49 by decide] using h
  simpa [V, show (7:ℕ)^2 = 49 by decide] using even_down V (by intros; rfl) k a t h'

theorem nextOdd (k a t : ℕ) (h : run t = some (2^a*49*11^(2*k+1))) :
    run (t+(23*k+13)) = some (2^(a+2)*49*11^(5*k)) := by
  let V := fun a b c d e : ℕ => 2^a * 3^b * 5^c * 7^d * 11^e
  have h' : run t = some (V a 0 0 2 (2*k+1)) := by simpa [V, show (7:ℕ)^2=49 by decide] using h
  simpa [V, show (7:ℕ)^2 = 49 by decide] using odd_up V (by intros; rfl) k a t h'

theorem lastEven (k t : ℕ) (h : run t = some (2^0*49*11^(2*k))) :
    run (t+(23*k+3)) = some (11^(5*k+1)) ∧ run (t+(23*k+4)) = none := by
  let V := fun a b c d e : ℕ => 2^a * 3^b * 5^c * 7^d * 11^e
  exact even_stop V (by intros; rfl) k t (by simpa [V, show (7:ℕ)^2 = 49 by decide] using h)

theorem stays {n m : ℕ} (hn : run n = none) (h : n ≤ m) : run m = none := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact hn
  | succ k ih => rw [← Nat.add_assoc, run, ih (by omega)]; rfl

open Finset

theorem orbit_exists :
    ∃ x c : ℕ → ℕ, x 0 = 1 ∧ c 0 = 0 ∧
      (∀ n, 2*x (n+1) + 9*(x n%2) = 5*x n+4) ∧
      (∀ n, c (n+1) = c n + x n%2) := by
  let x := Nat.rec (motive:=fun _ => ℕ) 1
    (fun _ z => if z%2=0 then 5*(z/2)+2 else 5*(z/2))
  let c := Nat.rec (motive:=fun _ => ℕ) 0 (fun n b => b+x n%2)
  refine ⟨x,c,rfl,rfl,?_,fun _ => rfl⟩
  intro n
  change 2*(if x n%2=0 then 5*(x n/2)+2 else 5*(x n/2)) + 9*(x n%2) = 5*x n+4
  split <;> omega

section Orbit

variable (x c : ℕ → ℕ) (hx : x 0 = 1) (hc : c 0 = 0)
variable (xs : ∀ n, 2*x (n+1) + 9*(x n%2) = 5*x n+4)
variable (cs : ∀ n, c (n+1) = c n + x n%2)
include hx hc xs cs

/-- Every return before a descent occurs at an explicitly determined
instruction count. The height a satisfies a+n=3*c(n). -/
theorem visit (n : ℕ) (hp : ∀ j ≤ n, j ≤ 3*c j) :
    ∃ a t : ℕ, a+n = 3*c n ∧ n ≤ t ∧
      3*t+17 = 23*x n + 31*a ∧ run t = some (2^a*49*11^(x n)) := by
  induction n with
  | zero =>
    rw [hx,hc]
    exact ⟨0,2,by decide,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨a,t,ha,ht,htm,hr⟩ := ih (fun j hj => hp j (by omega))
    have h1 := hp (n+1) le_rfl
    have h2 := xs n
    have h3 := cs n
    let k := x n / 2
    have h4 : x n / 2 = k := rfl
    by_cases h : x n%2=0
    · have he : x n = 2*k := by omega
      have hu : x (n+1) = 5*k+2 := by omega
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
      refine ⟨b,t+(23*k+5),by omega,by omega,by omega,?_⟩
      rw [he] at hr
      rw [hu]
      exact nextEven k b t hr
    · have he : x n = 2*k+1 := by omega
      have hu : x (n+1) = 5*k := by omega
      refine ⟨a+2,t+(23*k+13),by omega,by omega,by omega,?_⟩
      rw [he] at hr
      rw [hu]
      exact nextOdd k a t hr

theorem exitClock (n : ℕ) (hp : ∀ j ≤ n, j ≤ 3*c j) (hf : 3*c (n+1) < n+1) :
    ∃ r : ℕ, n=3*c n ∧ x n=6*r+4 ∧
      run (115*r+74) = some (11^(15*r+11)) ∧ run (115*r+75) = none ∧
      ∀ j < 115*r+75, run j ≠ none := by
  obtain ⟨a,t,ha,ht,hc',hr⟩ := visit x c hx hc xs cs n hp
  have hs := cs n
  have hh : a = 0 := by omega
  have hv : x n = 6*(x n/6)+4 := by omega
  let r := x n/6
  refine ⟨r, by omega, hv, ?_⟩
  rw [hh, show x n = 2*(3*r+2) by unfold r; omega] at hr
  have h := lastEven (3*r+2) t hr
  have hn : t+(23*(3*r+2)+3) = 115*r+74 := by unfold r; omega
  rw [hn, show 5*(3*r+2)+1 = 15*r+11 by omega,
    show t+(23*(3*r+2)+4)=115*r+75 by omega] at h
  refine ⟨h.1,h.2,?_⟩
  intro j hj hz
  have hu := stays hz (show j ≤ 115*r+74 by omega)
  rw [h.1] at hu
  cases hu

theorem prefix_iff : (∀ t, run t ≠ none) ↔ ∀ j, j ≤ 3*c j := by
  constructor
  · intro h j
    induction j with
    | zero => omega
    | succ j ih =>
      by_contra hh
      have hx' : ∃ n, 3*c n < n := ⟨j+1,by omega⟩
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hx' ≠ 0 by
        have := Nat.find_spec hx'; omega)
      have hbad := Nat.find_spec hx'
      rw [hn] at hbad
      have hp (i : ℕ) (hi : i ≤ n) : i ≤ 3*c i :=
        le_of_not_gt (Nat.find_min hx' (show i < Nat.find hx' by omega))
      obtain ⟨r,_,_,_,h0,_⟩ := exitClock x c hx hc xs cs n hp hbad
      exact h _ h0
  · intro h t hn
    obtain ⟨a,u,_,hu,_,hr⟩ := visit x c hx hc xs cs t (fun i _ => h i)
    have he := stays hn hu
    rw [hr] at he
    cases he

omit hx hc xs cs in
theorem code_step (b : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ range (n+1), 2^i * 5^(n+1-1-i) * b i) =
    5 * (∑ i ∈ range n, 2^i * 5^(n-1-i) * b i) + 2^n * b n := by
  rw [sum_range_succ, mul_sum]
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [show n+1-1-i=n-1-i+1 by omega,pow_succ]
    ring
  · simp

/-- An orbit prefix gives an exact equality of integers in powers of 2 and 5. -/
theorem encode (n : ℕ) :
    (∑ i ∈ range n, x i%2) = c n ∧
    7*5^n = 2^n*(3*x n+4)+27*(∑ i ∈ range n, 2^i * 5^(n-1-i) * (x i%2)) := by
  induction n with
  | zero => simp [hx,hc]
  | succ n ih =>
    constructor
    · rw [sum_range_succ,ih.1,cs n]
    · rw [code_step (fun i => x i%2),pow_succ,pow_succ]
      have h := congrArg (fun y : ℕ => 2^n*y) (xs n)
      nlinarith only [ih.2, h]

/-- Reverse the equality one digit at a time. The preceding endpoint is
integral since 5 divides the numerator and does not divide the power of 2. -/
theorem decode (b : ℕ → ℕ) (n w : ℕ) (hb : ∀ i < n, b i ≤ 1)
    (he : 7*5^n = 2^n*w+27*(∑ i ∈ range n, 2^i * 5^(n-1-i) * b i)) :
    w = 3*x n+4 ∧ (∑ i ∈ range n, b i) = c n := by
  induction n generalizing w with
  | zero => simp [hx,hc] at *; omega
  | succ n ih =>
    rw [code_step,pow_succ,pow_succ] at he
    let h := ∑ i ∈ range n, 2^i * 5^(n-1-i) * b i
    have hr : 5*(7*5^n) = 2^n * (2*w+27*b n) + 5*(27*h) := by
      unfold h
      nlinarith only [he]
    have hd : 5 ∣ 2^n * (2*w+27*b n) := by omega
    have hp : Nat.Prime 5 := by decide
    have hn : ¬ 5 ∣ 2^n := not_dvd_pow_coprime hp (by decide)
    obtain ⟨y,hy⟩ := (hp.dvd_mul.mp hd).resolve_left hn
    have hprev : 7*5^n = 2^n*y+27*h := by
      rw [hy] at hr
      nlinarith only [hr]
    obtain ⟨hval,hcnt⟩ := ih y (fun i h => hb i (by omega)) hprev
    have hstep := xs n
    have bit := hb n (by omega)
    have hdigit : b n = x n % 2 := by omega
    rw [sum_range_succ, hcnt, cs n]
    constructor <;> omega

omit hx hc xs cs in
private lemma quotient48 (x u v r : ℕ) (hr : r < 48)
    (he : x + 48*u = 48*v + r) : ∃ z : ℕ, x = 48*z + r :=
  ⟨v-u,by omega⟩

omit hx hc xs cs in
private lemma finalBits (m a c0 c1 c2 c3 c4 a0 a1 a2 a3 : ℕ)
    (ha : a+3*m=3*c0) (h1 : 3*m+1 ≤ 3*c1)
    (h3 : 3*m+3 ≤ 3*c3) (hf : 3*c4 < 3*m+4)
    (b0 : c1=c0+a0) (b1 : c2=c1+a1) (b2 : c3=c2+a2) (b3 : c4=c3+a3)
    (hb : a0 < 2) :
    a1=0 ∧ a2=0 ∧ a3=0 ∧ ((c0=m ∧ a=0 ∧ a0=1) ∨ (c0=m+1 ∧ a=3 ∧ a0=0)) := by
  omega

omit hx hc xs cs in
private lemma lastResidue (y t a r b : ℕ) (hclock : 3*t+17=23*y+31*a)
    (hp : 8*r+225*b=125*y+156)
    (hb : r%2=0) :
    (a=0 → b=1 → ∃ z : ℕ, y=48*z+25) ∧
    (a=3 → b=0 → ∃ z : ℕ, y=48*z+4) := by
  have he : r=2*(r/2) := by simpa [hb] using (Nat.mod_add_div r 2).symm
  constructor
  · intro hz ho
    apply quotient48 y (47*y+t) (7*(r/2)+24) 25 (by decide)
    linarith only [hp,hclock,hz,ho,he]
  · intro hz ho
    apply quotient48 y (47*y+t+43) (7*(r/2)) 4 (by decide)
    linarith only [hp,hclock,hz,ho,he]

set_option maxHeartbeats 500000 in
/-- If the height would first become negative on the next step, inspect
the three preceding parities. Heights at multiples of three are divisible
by three. Only height zero or three can lead to this event. -/
theorem predecessor (m : ℕ) (hp : ∀ j ≤ 3*m+3, j ≤ 3*c j)
    (hf : 3*c (3*m+4) < 3*m+4) :
    (c (3*m) = m ∧ ∃ z : ℕ, x (3*m) = 48*z+25) ∨
    (c (3*m) = m+1 ∧ ∃ z : ℕ, x (3*m) = 48*z+4) := by
  obtain ⟨a,t,ha,_,hclock,_⟩ :=
    visit x c hx hc xs cs (3*m) (fun j h => hp j (by omega))
  have c₀ := cs (3*m)
  have c₁ := cs (3*m+1)
  have c₂ := cs (3*m+2)
  have c₃ := cs (3*m+3)
  have x₀ := xs (3*m)
  have x₁ := xs (3*m+1)
  have x₂ := xs (3*m+2)
  rw [show 3*m+1+1=3*m+2 by omega] at c₁ x₁
  rw [show 3*m+2+1=3*m+3 by omega] at c₂ x₂
  rw [show 3*m+3+1=3*m+4 by omega] at c₃
  have h₁ := hp (3*m+1) (by omega)
  have h₃ := hp (3*m+3) le_rfl
  obtain ⟨hu,hv,hw,split⟩ :=
    finalBits m a _ _ _ _ _ _ _ _ _ ha h₁ h₃ hf c₀ c₁ c₂ c₃ (Nat.mod_lt _ (by decide))
  have hu' : 8*x (3*m+3)+225*(x (3*m)%2) = 125*x (3*m)+156 := by
    linarith only [x₀,x₁,x₂,hu,hv]
  have hr := lastResidue _ _ _ _ _ hclock hu' hw
  rcases split with ⟨h,hz,ho⟩ | ⟨h,hz,ho⟩
  · exact Or.inl ⟨h,hr.1 hz ho⟩
  · exact Or.inr ⟨h,hr.2 hz ho⟩

omit hx hc in
set_option maxHeartbeats 1000000 in
theorem forced (m z : ℕ)
    (h : (c (3*m) = m ∧ x (3*m) = 48*z+25) ∨
      (c (3*m) = m+1 ∧ x (3*m) = 48*z+4)) :
    3*c (3*m+4) < 3*m+4 := by
  have c₀ := cs (3*m)
  have c₁ := cs (3*m+1)
  have c₂ := cs (3*m+2)
  have c₃ := cs (3*m+3)
  have x₀ := xs (3*m)
  have x₁ := xs (3*m+1)
  have x₂ := xs (3*m+2)
  rw [show 3*m+1+1=3*m+2 by omega] at c₁ x₁
  rw [show 3*m+2+1=3*m+3 by omega] at c₂ x₂
  rw [show 3*m+3+1=3*m+4 by omega] at c₃
  rcases h with h|h <;> omega

end Orbit

/-! For comparison, vary the initial 11-exponent over a full residue system.
These finite counts do not assume that a fixed orbit has random parities. -/
section Seeds
variable (T : ℕ → ℕ) (hs : ∀ x, 2*T x + 9*(x%2) = 5*x+4)
include hs

theorem lift_pair (x y : ℕ) : T (x+2*y) = T x+5*y := by
  have hu := hs (x+2*y)
  have hv := hs x
  omega

theorem lift_block (n x y : ℕ) : T^[n] (x+2^n*y) = T^[n] x + 5^n*y := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply T n x,
      pow_succ' 2 n, mul_assoc 2, lift_pair T hs,
      show 5*(2^n*y)=2^n*(5*y) by ring, ih, pow_succ]
    ring

theorem prefix_lift (n x i : ℕ) (h : i < n) :
    T^[i] (x+2^n) % 2 = T^[i] x % 2 := by
  have hz : 2^n=2^i*(2*2^(n-i-1)) := by
    rw [← pow_succ',← pow_add,show i+(n-i-1+1)=n by omega]
  rw [hz, lift_block T hs,
    show 5^i*(2*2^(n-i-1))=2*(5^i*2^(n-i-1)) by ring]
  omega

theorem end_flip (n x : ℕ) :
    T^[n] (x+2^n) % 2 + T^[n] x % 2 = 1 := by
  have h := lift_block T hs n x 1
  simp only [mul_one] at h
  have ho : 5^n%2 = 1 := by
    clear h
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  omega

/-- Count each zero bit with weight two, and each one bit with weight one. -/
theorem seed_sum (n : ℕ) :
    (∑ x ∈ range (2^n), 2^(∑ i ∈ range n, (1-(T^[i] x)%2))) = 3^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ 2 n, mul_two, sum_range_add, ← sum_add_distrib,
      pow_succ 3 n, ← ih, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    have he : (∑ i ∈ range n, (1-(T^[i] (x+2^n))%2)) =
        ∑ i ∈ range n, (1-(T^[i] x)%2) := by
      exact sum_congr rfl fun i hi => by rw [prefix_lift T hs n x i (mem_range.mp hi)]
    rw [Nat.add_comm (2^n) x, sum_range_succ, sum_range_succ, he,
      pow_add, pow_add]
    have hf := end_flip T hs n x
    rcases show (T^[n] x%2 = 0 ∧ T^[n] (x+2^n)%2=1) ∨
        (T^[n] x%2 = 1 ∧ T^[n] (x+2^n)%2=0) from by omega with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
      rw [h₁,h₂] <;> norm_num <;> ring

theorem few_words (m : ℕ) :
    ((range (2^(3*m+1))).filter fun x =>
       (∑ i ∈ range (3*m+1), T^[i] x % 2) ≤ m).card * 2^(2*m+1) ≤ 3^(3*m+1) := by
  let A := (range (2^(3*m+1))).filter fun x =>
       (∑ i ∈ range (3*m+1), T^[i] x % 2) ≤ m
  let w := fun x : ℕ => 2^(∑ i ∈ range (3*m+1), (1-(T^[i] x)%2))
  have cmp (x : ℕ) (hx : x ∈ A) : 2^(2*m+1) ≤ w x := by
    have ht : (∑ i ∈ range (3*m+1), (1-(T^[i] x)%2)) +
        (∑ i ∈ range (3*m+1), T^[i] x % 2) = 3*m+1 := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _i ∈ range (3*m+1), (1:ℕ) := by
          apply sum_congr rfl
          intro i hi
          omega
        _ = _ := by simp
    have hv := (mem_filter.mp hx).2
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
      2*m+1 ≤ ∑ i ∈ range (3*m+1), (1-(T^[i] x)%2))
  calc
    _ = ∑ _x ∈ A, 2^(2*m+1) := by simp [A]
    _ ≤ ∑ x ∈ A, w x := sum_le_sum cmp
    _ ≤ ∑ x ∈ range (2^(3*m+1)), w x :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := seed_sum T hs _

end Seeds

section Descent
variable (x c : ℕ → ℕ) (hx : x 0 = 1) (hc : c 0 = 0)
variable (xs : ∀ n, 2*x (n+1) + 9*(x n%2) = 5*x n+4)
variable (cs : ∀ n, c (n+1) = c n + x n%2)
include hx hc xs cs

theorem descent (h : ¬ (∀ t : ℕ, run t ≠ none)) :
    ∃ n : ℕ, (∀ j ≤ n, j ≤ 3*c j) ∧ 3*c (n+1) < n+1 := by
  have hn : ¬ (∀ j, j ≤ 3*c j) := mt (prefix_iff x c hx hc xs cs).mpr h
  push Not at hn
  have bad := Nat.find_spec hn
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hn ≠ 0 by omega)
  rw [he] at bad
  exact ⟨n,fun _ hj => le_of_not_gt (Nat.find_min hn (by omega)),bad⟩

theorem terminal (h : ¬ (∀ t : ℕ, run t ≠ none)) :
    ∃ m z : ℕ, (c (3*m)=m ∧ x (3*m)=48*z+25) ∨
      (c (3*m)=m+1 ∧ x (3*m)=48*z+4) := by
  obtain ⟨n,hp,hf⟩ := descent x c hx hc xs cs h
  obtain ⟨r,hc',he,_⟩ := exitClock x c hx hc xs cs n hp hf
  have hn : n ≠ 0 := by intro e; rw [e,hx] at he; omega
  let m := c n - 1
  have heq : n = 3*m+3 := by unfold m; omega
  have hs := predecessor x c hx hc xs cs m (fun j hj => hp j (by omega))
    (by rw [show 3*m+4=n+1 by omega]; exact hf)
  rcases hs with ⟨hv,z,hz⟩ | ⟨hv,z,hz⟩
  · exact ⟨m,z,Or.inl ⟨hv,hz⟩⟩
  · exact ⟨m,z,Or.inr ⟨hv,hz⟩⟩

end Descent

/-- In the original units, a first failed scan has a fixed residue, and the
immediately preceding number is a pure power of 11 with a restricted exponent. -/
theorem firstFailure (t : ℕ) (hstop : run t = none) (prev : ∀ i < t, run i ≠ none) :
    ∃ r : ℕ, t = 115*r+75 ∧ run (t-1) = some (11^(15*r+11)) := by
  obtain ⟨x,c,hx,hc,xs,cs⟩ := orbit_exists
  obtain ⟨n,hp,hf⟩ := descent x c hx hc xs cs (fun h => h t hstop)
  obtain ⟨r,_,_,heq,hbad,hs⟩ := exitClock x c hx hc xs cs n hp hf
  have ht : t = 115*r+75 := by
    rcases lt_trichotomy t (115*r+75) with h|h|h
    · exact False.elim (hs _ h hstop)
    · exact h
    · exact False.elim (prev _ h hbad)
  exact ⟨r,ht,by rw [ht, show 115*r+75-1 = 115*r+74 by omega]; exact heq⟩

/-- A height-zero prefix followed by parity pattern 1000. -/
def H1 : Prop :=
  ∀ m z : ℕ, ∀ b : ℕ → ℕ, (∀ i < 3*m, b i ≤ 1) →
    (∑ i ∈ range (3*m), b i) = m →
    7*5^(3*m) ≠ 2^(3*m)*(144*z+79) +
      27*(∑ i ∈ range (3*m), 2^i * 5^(3*m-1-i) * b i)

/-- A height-three prefix followed by four even steps. -/
def H2 : Prop :=
  ∀ m z : ℕ, ∀ b : ℕ → ℕ, (∀ i < 3*m, b i ≤ 1) →
    (∑ i ∈ range (3*m), b i) = m+1 →
    7*5^(3*m) ≠ 2^(3*m)*(144*z+16) +
      27*(∑ i ∈ range (3*m), 2^i * 5^(3*m-1-i) * b i)

theorem main : H1 → H2 → type_of% @OMA.S_fenrir_fractran_22.main := by
  intro h₁ h₂
  obtain ⟨x,c,hx,hc,xs,cs⟩ := orbit_exists
  by_contra h
  obtain ⟨m,z,ht⟩ := terminal x c hx hc xs cs h
  obtain ⟨hcnt,hcode⟩ := encode x c hx hc xs cs (3*m)
  have hbit : ∀ i < 3*m, x i % 2 ≤ 1 := fun i _ => by omega
  rcases ht with ⟨hv,hz⟩ | ⟨hv,hz⟩
  · apply h₁ m z (fun i => x i%2) hbit (hcnt.trans hv)
    rwa [show 3*x (3*m)+4=144*z+79 by omega] at hcode
  · apply h₂ m z (fun i => x i%2) hbit (hcnt.trans hv)
    rwa [show 3*x (3*m)+4=144*z+16 by omega] at hcode

/-- The disjunction of the two types of witness is exact. In particular,
each equation on its own would be sufficient to refute nonhalting. -/
theorem necessary (h : ∀ n : ℕ, run n ≠ none) : H1 ∧ H2 := by
  obtain ⟨x,c,hx,hc,xs,cs⟩ := orbit_exists
  have hp := (prefix_iff x c hx hc xs cs).mp h
  constructor
  · intro m z b hb hc' he
    obtain ⟨hw,hs⟩ := decode x c hx hc xs cs b (3*m) (144*z+79) hb he
    exact (not_lt_of_ge (hp _)) (forced x c xs cs m z (Or.inl ⟨by omega,by omega⟩))
  · intro m z b hb hc' he
    obtain ⟨hw,hs⟩ := decode x c hx hc xs cs b (3*m) (144*z+16) hb he
    exact (not_lt_of_ge (hp _)) (forced x c xs cs m z (Or.inr ⟨by omega,by omega⟩))

end OMA.R_fenrir_fractran_22_R1

