import OMAStatements.S_fractran_time_vampire
import Mathlib

/-!
# Return times and halting candidates for Time Vampire

Credit: @Antimony67. Source: https://wiki.bbchallenge.org/wiki/Fractran#Size_24:_Time_Vampire
The program is due to Jason Yuen. The two-counter return rules are due
to Shawn Ligocki. The original Lean statement is by @thatoneguy006.

The first part verifies the compressed dynamics on exact positive
integers. A clock in original instructions and a congruence invariant
then locate the only possible final visits. Reading the last few visits
backwards gives two explicit earlier targets. Theorem firstFailure locates any first failed scan at 63m(99m-2),
where m modulo 12 belongs to {1,3,4,5,6,8,9,10}. The theorem necessary
establishes the converse of the reduction, so a counterexample to
either avoidance statement suffices for halting. No halting verdict
is claimed.
-/

namespace OMA.R_fractran_time_vampire_R1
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

theorem balance (d : ℕ) :
    f (d+1) + 7*min (f d-1) (d/3+1) = f d + 2*d + 5 := by
  rw [fs d]
  omega

theorem branch (d : ℕ) (h : 0 < f d) :
    (f (d+1) + 6*f d = 2*d+12 ∧ d/3+1 ≥ f d) ∨
    (f (d+1) + d/3+2 = f d+2*(d%3) ∧ d/3+2 ≤ f d) := by
  have := balance f fs d
  omega

include fz

theorem bounded (d : ℕ) : f d ≤ 2*d+4 := by
  induction d with
  | zero => omega
  | succ d ih =>
    have := balance f fs d
    omega

/-- The variable r counts uses of the second fraction. -/
theorem square (d : ℕ) : ∃ r : ℕ, (d+2)^2 = f d + 7*r := by
  induction d with
  | zero => exact ⟨0, by omega⟩
  | succ d ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r+min (f d-1) (d/3+1),?_⟩
    nlinarith only [balance f fs d, hr]

/-- The clock counts individual successful multiplications. -/
theorem visit (d : ℕ) (hp : ∀ j < d, 0 < f j) :
    ∃ t : ℕ, d ≤ t ∧ run t = some (7^d * 11^(f d)) ∧
      7*t = 11*d^2 + 23*d + 9 + 3*f d := by
  induction d with
  | zero =>
    rw [fz]
    exact ⟨3, by decide, by decide, by decide⟩
  | succ d ih =>
    obtain ⟨t,ht,hr,hc⟩ := ih (fun j hj => hp j (by omega))
    let i := min (f d-1) (d/3+1)
    have hj := jump d (f d) t (hp d (by omega)) hr
    have hl : 4*d+7-3*i+3*i=4*d+7 := by dsimp [i]; omega
    refine ⟨t+(4*d+7-3*i),by dsimp [i]; omega,?_,?_⟩
    · rw [fs d]; exact hj
    · have hb := balance f fs d
      change f (d+1) + 7*i = _ at hb
      nlinarith only [hc,hb,hl]

theorem firstZero (d : ℕ) (hz : f d = 0) (hp : ∀ j < d, 0 < f j) :
    ∃ n : ℕ, run n = none ∧ (∀ j < n, run j ≠ none) ∧
      7*n = 11*d^2 + 30*d + 16 := by
  obtain ⟨t,_,hr,hc⟩ := visit f fz fs d hp
  rw [hz] at hr hc
  obtain ⟨hh,hn⟩ := stop d t hr
  refine ⟨t+d+1,hn,?_,by omega⟩
  intro j hj he
  have e := stays he (show j ≤ t+d by omega)
  rw [hh] at e
  cases e

theorem forever_iff : (∀ n, run n ≠ none) ↔ ∀ d, 0 < f d := by
  constructor
  · intro h
    by_contra! hn
    have hz : ∃ d, f d = 0 := by obtain ⟨d,hd⟩ := hn; exact ⟨d,by omega⟩
    obtain ⟨n,h0,_⟩ := firstZero f fz fs (Nat.find hz) (Nat.find_spec hz)
      (fun j hj => Nat.pos_of_ne_zero (Nat.find_min hz hj))
    exact h n h0
  · intro h n hn
    obtain ⟨t,ht,hr,_⟩ := visit f fz fs n (fun j _ => h j)
    have he := stays hn ht
    rw [hr] at he
    cases he

omit fz in
/-- Inverting a nonzero transition either gives one affine equation or
a translated value. We only need the necessary conditions here. -/
theorem preceding (i : ℕ) (hi : 0 < i) (hp : 0 < f (i-1)) :
    f i + 6*f (i-1) = 2*i+10 ∨
    f i + (i-1)/3+2 = f (i-1) + 2*((i-1)%3) := by
  have h := branch f fs (i-1) hp
  rw [Nat.sub_add_cancel hi] at h
  omega

theorem multiple_seven (d : ℕ) (hd : f d = 0) : 7 ∣ d+2 := by
  obtain ⟨r,hr⟩ := square f fz fs d
  rw [hd,zero_add] at hr
  exact (by decide : Nat.Prime 7).dvd_of_dvd_pow (show 7 ∣ (d+2)^2 from ⟨r,hr⟩)

theorem last_visit (d : ℕ) (hd : f d = 0) (hp : ∀ i < d, 0 < f i) :
    ∃ k : ℕ, 6 ≤ k ∧ 7 ∣ k+1 ∧ d=3*k+1 ∧ f (3*k)=k+2 := by
  have h7 := multiple_seven f fz fs d hd
  cases d with
  | zero => omega
  | succ n =>
    have h := branch f fs n (hp n (by omega))
    have hm : n % 3 = 0 := by omega
    refine ⟨n/3,by omega,by omega,by omega,?_⟩
    rw [show 3*(n/3) = n by omega]
    omega

omit fz in
set_option maxHeartbeats 2000000 in
/-- The last translated run has length one or five. -/
theorem terminal_cases (k : ℕ) (hk : 6 ≤ k) (hy : f (3*k) = k+2)
    (hp : ∀ i < 3*k+1, 0 < f i) (hb : f (3*k-6) ≤ 2*(3*k-6)+4) :
    (k%6=2 ∧ 6*f (3*k-1)=5*k+8) ∨
    (k%6=5 ∧ 6*f (3*k-5)=k+7) := by
  have prev (i : ℕ) (hi : 0 < i) (hl : i ≤ 3*k) :=
    preceding f fs i hi (hp _ (by omega))
  rcases prev (3*k) (by omega) (by omega) with w | w
  · left; omega
  have h₁ : f (3*k-1) = 2*k-1 := by omega
  have h₂ : f (3*k-2) = 3*k-2 := by
    have h := prev (3*k-1) (by omega) (by omega)
    rw [show 3*k-1-1=3*k-2 by omega] at h
    omega
  have h₃ : f (3*k-3) = 4*k-1 := by
    have h := prev (3*k-2) (by omega) (by omega)
    rw [show 3*k-2-1=3*k-3 by omega] at h
    omega
  have h₄ : f (3*k-4) = 5*k-5 := by
    have h := prev (3*k-3) (by omega) (by omega)
    rw [show 3*k-3-1=3*k-4 by omega] at h
    omega
  have a := prev (3*k-4) (by omega) (by omega)
  rw [show 3*k-4-1=3*k-5 by omega] at a
  have b := prev (3*k-5) (by omega) (by omega)
  rw [show 3*k-5-1=3*k-6 by omega] at b
  right
  omega

theorem targets (d : ℕ) (hd : f d = 0) (hp : ∀ i < d, 0 < f i) :
    (∃ z : ℕ, d = 126*z+61 ∧ f (126*z+59) = 35*z+18) ∨
    (∃ z : ℕ, d = 126*z+124 ∧ f (126*z+118) = 7*z+8) := by
  obtain ⟨k,hk,h7,rfl,hy⟩ := last_visit f fz fs d hd hp
  rcases terminal_cases f fs k hk hy hp (bounded f fz fs (3*k-6)) with h | h
  · left
    have hx : k = 42*(k/42)+20 := by omega
    refine ⟨k/42,by omega,?_⟩
    rw [show 126*(k/42)+59=3*k-1 by omega]
    omega
  · right
    have hx : k = 42*(k/42)+41 := by omega
    refine ⟨k/42,by omega,?_⟩
    rw [show 126*(k/42)+118=3*k-5 by omega]
    omega

theorem candidate_clock (d : ℕ) (hd : f d = 0) (hp : ∀ i < d, 0 < f i) :
    ∃ m : ℕ, 0 < m ∧ d+2 = 63*m ∧
      run (63*m*(99*m-2)) = none ∧ ∀ j < 63*m*(99*m-2), run j ≠ none := by
  obtain ⟨n,h,hprev,ht⟩ := firstZero f fz fs d hd hp
  obtain ⟨m,hm,hv⟩ : ∃ m : ℕ, 0 < m ∧ d+2 = 63*m := by
    rcases targets f fz fs d hd hp with ⟨z,he,_⟩ | ⟨z,he,_⟩
    · exact ⟨2*z+1,by omega,by omega⟩
    · exact ⟨2*z+2,by omega,by omega⟩
  have hsq := congrArg (fun x : ℕ => x^2) hv
  have mul := congrArg (fun x : ℕ => m*x) (Nat.sub_add_cancel (show 2 ≤ 99*m by omega))
  have e : n = 63*m*(99*m-2) := by nlinarith only [ht, hsq, hv, mul]
  exact ⟨m,hm,hv,e ▸ h,e ▸ hprev⟩

set_option maxHeartbeats 2000000 in
/-- A second backward pass excludes two of the six residue classes. -/
theorem odd_sieve (z : ℕ) (h : f (126*z+59) = 35*z+18)
    (hp : ∀ i < 126*z+59, 0 < f i) :
    z%6=0 ∨ z%6=1 ∨ z%6=2 ∨ z%6=4 := by
  by_contra hn
  have hb := bounded f fz fs (126*z+53)
  have p0 := preceding f fs (126*z+59) (by omega) (hp _ (by omega))
  rw [show 126*z+59-1 = 126*z+58 by omega] at p0
  rcases p0 with p0 | p0
  · omega
  have p1 := preceding f fs (126*z+58) (by omega) (hp _ (by omega))
  rw [show 126*z+58-1 = 126*z+57 by omega] at p1
  rcases p1 with p1 | p1
  · omega
  have p2 := preceding f fs (126*z+57) (by omega) (hp _ (by omega))
  rw [show 126*z+57-1 = 126*z+56 by omega] at p2
  rcases p2 with p2 | p2
  · omega
  have p3 := preceding f fs (126*z+56) (by omega) (hp _ (by omega))
  rw [show 126*z+56-1 = 126*z+55 by omega] at p3
  rcases p3 with p3 | p3
  · omega
  have p4 := preceding f fs (126*z+55) (by omega) (hp _ (by omega))
  rw [show 126*z+55-1 = 126*z+54 by omega] at p4
  rcases p4 with p4 | p4
  · omega
  have p5 := preceding f fs (126*z+54) (by omega) (hp _ (by omega))
  rw [show 126*z+54-1 = 126*z+53 by omega] at p5
  rcases p5 with p5 | p5
  · omega
  omega

omit fz in
theorem odd_hit (z : ℕ) (h : f (126*z+59) = 35*z+18) :
    f (126*z+61) = 0 := by
  have h59 := balance f fs (126*z+59)
  rw [show 126*z+59+1 = 126*z+60 by omega] at h59
  have h60 := balance f fs (126*z+60)
  rw [show 126*z+60+1 = 126*z+61 by omega] at h60
  omega

set_option maxHeartbeats 2000000 in
/-- A second backward pass excludes two of the six residue classes. -/
theorem even_sieve (z : ℕ) (h : f (126*z+118) = 7*z+8)
    (hp : ∀ i < 126*z+118, 0 < f i) :
    z%6=1 ∨ z%6=2 ∨ z%6=3 ∨ z%6=4 := by
  by_contra hn
  have hb := bounded f fz fs (126*z+112)
  have p0 := preceding f fs (126*z+118) (by omega) (hp _ (by omega))
  rw [show 126*z+118-1 = 126*z+117 by omega] at p0
  rcases p0 with p0 | p0
  · omega
  have p1 := preceding f fs (126*z+117) (by omega) (hp _ (by omega))
  rw [show 126*z+117-1 = 126*z+116 by omega] at p1
  rcases p1 with p1 | p1
  · omega
  have p2 := preceding f fs (126*z+116) (by omega) (hp _ (by omega))
  rw [show 126*z+116-1 = 126*z+115 by omega] at p2
  rcases p2 with p2 | p2
  · omega
  have p3 := preceding f fs (126*z+115) (by omega) (hp _ (by omega))
  rw [show 126*z+115-1 = 126*z+114 by omega] at p3
  rcases p3 with p3 | p3
  · omega
  have p4 := preceding f fs (126*z+114) (by omega) (hp _ (by omega))
  rw [show 126*z+114-1 = 126*z+113 by omega] at p4
  rcases p4 with p4 | p4
  · omega
  have p5 := preceding f fs (126*z+113) (by omega) (hp _ (by omega))
  rw [show 126*z+113-1 = 126*z+112 by omega] at p5
  rcases p5 with p5 | p5
  · omega
  omega

omit fz in
set_option maxHeartbeats 1500000 in
theorem even_hit (z : ℕ) (h : f (126*z+118) = 7*z+8) :
    f (126*z+124) = 0 := by
  have h118 := balance f fs (126*z+118)
  rw [show 126*z+118+1 = 126*z+119 by omega] at h118
  have h119 := balance f fs (126*z+119)
  rw [show 126*z+119+1 = 126*z+120 by omega] at h119
  have h120 := balance f fs (126*z+120)
  rw [show 126*z+120+1 = 126*z+121 by omega] at h120
  have h121 := balance f fs (126*z+121)
  rw [show 126*z+121+1 = 126*z+122 by omega] at h121
  have h122 := balance f fs (126*z+122)
  rw [show 126*z+122+1 = 126*z+123 by omega] at h122
  have h123 := balance f fs (126*z+123)
  rw [show 126*z+123+1 = 126*z+124 by omega] at h123
  omega

set_option maxHeartbeats 1700000 in
/-- The index in original instruction scans has quadratic form
63m(99m-2). It is the first missing result, including the failed scan. -/
theorem sparse_clock (n : ℕ) (hn : run n = none) (hprev : ∀ j < n, run j ≠ none) :
    ∃ m : ℕ, 0 < m ∧ n = 63*m*(99*m-2) ∧
      (m%12=1 ∨ m%12=3 ∨ m%12=4 ∨ m%12=5 ∨ m%12=6 ∨ m%12=8 ∨ m%12=9 ∨ m%12=10) := by
  have hx : ∃ d, f d = 0 := by
    by_contra h
    apply (forever_iff f fz fs).mpr _ n hn
    intro j
    exact Nat.pos_of_ne_zero (fun e => h ⟨j,e⟩)
  let d := Nat.find hx
  have hd : f d = 0 := Nat.find_spec hx
  have hp : ∀ j < d, 0 < f j := fun j hj => Nat.pos_of_ne_zero (Nat.find_min hx hj)
  obtain ⟨m,hm,he,h0,hl⟩ := candidate_clock f fz fs d hd hp
  have hh : n = 63*m*(99*m-2) := by
    rcases lt_trichotomy n (63*m*(99*m-2)) with h|h|h
    · exact False.elim (hl _ h hn)
    · exact h
    · exact False.elim (hprev _ h h0)
  refine ⟨m,hm,hh,?_⟩
  rcases targets f fz fs d hd hp with ⟨z,hz,hy⟩ | ⟨z,hz,hy⟩
  · have hv := odd_sieve f fz fs z hy (fun j hj => hp j (by omega))
    omega
  · have hv := even_sieve f fz fs z hy (fun j hj => hp j (by omega))
    omega

end Orbit

/-- An exact necessary condition in the time variable of the original program. -/
theorem firstFailure (n : ℕ) (hn : run n = none) (hp : ∀ j < n, run j ≠ none) :
    ∃ m : ℕ, 0 < m ∧ n = 63*m*(99*m-2) ∧
      (m%12=1 ∨ m%12=3 ∨ m%12=4 ∨ m%12=5 ∨ m%12=6 ∨ m%12=8 ∨ m%12=9 ∨ m%12=10) := by
  obtain ⟨f, hz, hs⟩ := orbit_exists
  exact sparse_clock f hz hs n hn hp

/-- The odd parameter case. It suffices to test one earlier return. -/
def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 = 4 →
    (∀ d, f (d+1) = f d + 2*d + 5 - 7*min (f d-1) (d/3+1)) →
    ∀ z : ℕ, (z%6=0 ∨ z%6=1 ∨ z%6=2 ∨ z%6=4) → f (126*z+59) ≠ 35*z+18

/-- The even parameter case uses a different target six returns before a stop. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, f 0 = 4 →
    (∀ d, f (d+1) = f d + 2*d + 5 - 7*min (f d-1) (d/3+1)) →
    ∀ z : ℕ, (z%6=1 ∨ z%6=2 ∨ z%6=3 ∨ z%6=4) → f (126*z+118) ≠ 7*z+8

theorem main : H1 → H2 → type_of% @OMA.S_fractran_time_vampire.main := by
  intro h₁ h₂
  obtain ⟨f, hz, hs⟩ := orbit_exists
  apply (forever_iff f hz hs).mpr
  intro j
  by_contra hj
  have hx : ∃ d, f d = 0 := ⟨j, by omega⟩
  let d := Nat.find hx
  have hd : f d = 0 := Nat.find_spec hx
  have hp : ∀ i < d, 0 < f i := fun i hi => Nat.pos_of_ne_zero (Nat.find_min hx hi)
  rcases targets f hz hs d hd hp with ⟨z,e,h⟩ | ⟨z,e,h⟩
  · exact h₁ f hz hs z (odd_sieve f hz hs z h (fun i hi => hp i (by omega))) h
  · exact h₂ f hz hs z (even_sieve f hz hs z h (fun i hi => hp i (by omega))) h

/-- Conversely, an equality in either arithmetic task forces a stop. -/
theorem necessary (h : ∀ n : ℕ, run n ≠ none) : H1 ∧ H2 := by
  constructor
  · intro f hz hs z _ he
    exact (Nat.ne_of_gt ((forever_iff f hz hs).mp h _)) (odd_hit f hs z he)
  · intro f hz hs z _ he
    exact (Nat.ne_of_gt ((forever_iff f hz hs).mp h _)) (even_hit f hs z he)

end OMA.R_fractran_time_vampire_R1

