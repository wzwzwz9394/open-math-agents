import OMAReductions.R_fractran_23_no323_R1

-- The six guards are evaluated in program order. Modular inverses
-- certify failure of a guard using just one factor of its denominator.
namespace OMA.P_fractran_23_no323_R1_H1

open OMA.S_fractran_23_no323

def UnitAt (p a : Nat) : Prop := 1 < p ∧ ∃ x : Nat, a * x % p = 1

theorem UnitAt.prod {p a b : Nat} (h : UnitAt p a) (g : UnitAt p b) :
    UnitAt p (a*b) := by
  obtain ⟨hp,x,hx⟩ := h
  obtain ⟨_,y,hy⟩ := g
  refine ⟨hp,x*y,?_⟩
  rw [show a*b*(x*y) = a*x*(b*y) by ac_rfl, Nat.mul_mod, hx, hy]
  exact Nat.mod_eq_of_lt hp

theorem UnitAt.power {p a : Nat} (h : UnitAt p a) (n : Nat) : UnitAt p (a^n) := by
  induction n with
  | zero => exact ⟨h.1,1,Nat.mod_eq_of_lt h.1⟩
  | succ n ih => rw [Nat.pow_succ]; exact ih.prod h

theorem UnitAt.misses {p a q : Nat} (h : UnitAt p a) (d : p ∣ q) : a % q ≠ 0 := by
  intro e
  obtain ⟨_,x,hx⟩ := h
  have hp := Nat.dvd_trans d (Nat.dvd_of_mod_eq_zero e)
  have hz := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hp (Nat.dvd_mul_right a x))
  rw [hz] at hx
  exact Nat.zero_ne_one hx

theorem missFour {a : Nat} (h : UnitAt 3 a) : a * 4 % 15 ≠ 0 :=
  (h.prod (show UnitAt 3 4 from ⟨by decide,1,rfl⟩)).misses (by decide)

theorem missOne {a : Nat} (h : UnitAt 3 a) : a * 1 % 6 ≠ 0 := by
  rw [Nat.mul_one]; exact h.misses (by decide)

theorem missTwentyOne {a : Nat} (h : UnitAt 2 a) : a * 21 % 2 ≠ 0 :=
  (h.prod (show UnitAt 2 21 from ⟨by decide,1,rfl⟩)).misses (by decide)

theorem missCube {a : Nat} (h : UnitAt 3 a) : a * 1331 % 3 ≠ 0 :=
  (h.prod (show UnitAt 3 1331 from ⟨by decide,2,rfl⟩)).misses (by decide)

theorem missFive {a : Nat} (h : UnitAt 7 a) : a * 5 % 7 ≠ 0 :=
  (h.prod (show UnitAt 7 5 from ⟨by decide,3,rfl⟩)).misses (by decide)

theorem halt (c : Nat) : step (5^c) = none := by
  have h2 := (show UnitAt 2 5 from ⟨by decide,1,rfl⟩).power c
  have h3 := (show UnitAt 3 5 from ⟨by decide,2,rfl⟩).power c
  have h7 := (show UnitAt 7 5 from ⟨by decide,3,rfl⟩).power c
  have h11 := (show UnitAt 11 5 from ⟨by decide,9,rfl⟩).power c
  have h : 5^c * 2 % 11 ≠ 0 :=
    (h11.prod (show UnitAt 11 2 from ⟨by decide,6,rfl⟩)).misses (by decide)
  simp only [step, program, List.findSome?_cons, if_neg (missFour h3),
    if_neg (missOne h3), if_neg (missTwentyOne h2), if_neg (missCube h3),
    if_neg (missFive h7), if_neg h]
  <;> rfl

theorem enter (c e : Nat) : step (5^c * 11^(e+1)) = some (2 * 5^c * 11^e) := by
  have h2 := ((show UnitAt 2 5 from ⟨by decide,1,rfl⟩).power c).prod
    ((show UnitAt 2 11 from ⟨by decide,1,rfl⟩).power (e+1))
  have h3 := ((show UnitAt 3 5 from ⟨by decide,2,rfl⟩).power c).prod
    ((show UnitAt 3 11 from ⟨by decide,2,rfl⟩).power (e+1))
  have h7 := ((show UnitAt 7 5 from ⟨by decide,3,rfl⟩).power c).prod
    ((show UnitAt 7 11 from ⟨by decide,2,rfl⟩).power (e+1))
  have e1 : 5^c * 11^(e+1) * 2 = 11 * (2 * 5^c * 11^e) := by
    rw [Nat.pow_succ]; ac_rfl
  simp only [step, program, List.findSome?_cons, if_neg (missFour h3),
    if_neg (missOne h3), if_neg (missTwentyOne h2), if_neg (missCube h3),
    if_neg (missFive h7), e1, Nat.mul_mod_right, if_true,
    Nat.mul_div_cancel_left _ (by decide : 0 < 11)]

theorem makeTriple {a : Nat} (h : UnitAt 3 a) :
    step (2*a) = some (3*7*a) := by
  have h3 := (show UnitAt 3 2 from ⟨by decide,2,rfl⟩).prod h
  have e : 2*a*21 = 2*(3*7*a) := by
    rw [show 21 = 3*7 by rfl]; ac_rfl
  simp only [step, program, List.findSome?_cons, if_neg (missFour h3),
    if_neg (missOne h3), e, Nat.mul_mod_right, if_true,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem eatFive (a : Nat) : step (3*5*a) = some (4*a) := by
  have e : 3*5*a*4 = 15*(4*a) := by rw [show 15 = 3*5 by rfl]; ac_rfl
  simp only [step, program, List.findSome?_cons, e, Nat.mul_mod_right, if_true,
    Nat.mul_div_cancel_left _ (by decide : 0 < 15)]
  <;> rfl

theorem eatTwo {a : Nat} (h : UnitAt 5 a) : step (6*a) = some a := by
  have h4 : 6*a*4 % 15 ≠ 0 :=
    (((show UnitAt 5 6 from ⟨by decide,1,rfl⟩).prod h).prod
      (show UnitAt 5 4 from ⟨by decide,4,rfl⟩)).misses (by decide)
  simp only [step, program, List.findSome?_cons, if_neg h4, Nat.mul_one,
    Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 6)]

theorem endTriple (d e : Nat) :
    step (3 * (7^d * 11^e)) = some (7^d * 11^(e+3)) := by
  have h5 := (show UnitAt 5 3 from ⟨by decide,2,rfl⟩).prod
    (((show UnitAt 5 7 from ⟨by decide,3,rfl⟩).power d).prod
     ((show UnitAt 5 11 from ⟨by decide,1,rfl⟩).power e))
  have h2 := (show UnitAt 2 3 from ⟨by decide,1,rfl⟩).prod
    (((show UnitAt 2 7 from ⟨by decide,1,rfl⟩).power d).prod
     ((show UnitAt 2 11 from ⟨by decide,1,rfl⟩).power e))
  have h4 : 3 * (7^d * 11^e) * 4 % 15 ≠ 0 :=
    (h5.prod (show UnitAt 5 4 from ⟨by decide,4,rfl⟩)).misses (by decide)
  have h1 : 3 * (7^d * 11^e) * 1 % 6 ≠ 0 := by rw [Nat.mul_one]; exact h2.misses (by decide)
  have ex : 3 * (7^d * 11^e) * 1331 = 3 * (7^d * 11^(e+3)) := by
    rw [Nat.pow_add, show 1331 = 11^3 by rfl]; ac_rfl
  simp only [step, program, List.findSome?_cons, if_neg h4,
    if_neg h1, if_neg (missTwentyOne h2), ex, Nat.mul_mod_right, if_true,
    Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

theorem convertSeven {a : Nat} (h : UnitAt 3 a) (g : UnitAt 2 a) :
    step (7*a) = some (5*a) := by
  have h3 := (show UnitAt 3 7 from ⟨by decide,1,rfl⟩).prod h
  have h2 := (show UnitAt 2 7 from ⟨by decide,1,rfl⟩).prod g
  have e : 7*a*5 = 7*(5*a) := by ac_rfl
  simp only [step, program, List.findSome?_cons, if_neg (missFour h3),
    if_neg (missOne h3), if_neg (missTwentyOne h2), if_neg (missCube h3),
    e, Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 7)]

-- Four counters in the order 2,5,7,11. A leading 3 denotes the
-- intermediate state in which the first two instructions can apply.
def value (a c d e : Nat) := 2^a * 5^c * 7^d * 11^e

theorem unitThree (a c d e : Nat) : UnitAt 3 (value a c d e) :=
  ((((show UnitAt 3 2 from ⟨by decide,2,rfl⟩).power a).prod
      ((show UnitAt 3 5 from ⟨by decide,2,rfl⟩).power c)).prod
      ((show UnitAt 3 7 from ⟨by decide,1,rfl⟩).power d)).prod
      ((show UnitAt 3 11 from ⟨by decide,2,rfl⟩).power e)

theorem advance {t x y : Nat} (h : run t = some x) (g : step x = some y) :
    run (t+1) = some y := by
  rw [run, h]; exact g

theorem triple {t a c d e : Nat} (h : run t = some (value (a+1) c d e)) :
    run (t+1) = some (3 * value a c (d+1) e) := by
  apply advance h
  rw [show value (a+1) c d e = 2 * value a c d e by
    unfold value; rw [Nat.pow_succ]; ring, makeTriple (unitThree a c d e)]
  unfold value; rw [Nat.pow_succ 7 d]; congr 1; ring

theorem first {c e t : Nat} (h : run t = some (5^c * 11^(e+1))) :
    run (t+2) = some (3 * value 0 c 1 e) := by
  have g : run (t+1) = some (value 1 c 0 e) := by
    simpa only [value, Nat.pow_zero, Nat.pow_one, Nat.mul_one] using advance h (enter c e)
  exact triple g

theorem burnFive {t a c d e : Nat} (h : run t = some (3 * value a (c+1) d e)) :
    run (t+1) = some (value (a+1+1) c d e) := by
  apply advance h
  rw [show 3 * value a (c+1) d e = 3*5 * value a c d e by
    unfold value; rw [Nat.pow_succ 5 c]; ring, eatFive]
  unfold value
  rw [Nat.pow_succ 2 (a+1), Nat.pow_succ 2 a, show 4 = 2*2 by rfl]
  congr 1; ring

theorem consume {t a c d e : Nat} (h : run t = some (3 * value a c d e)) :
    run (t+2*c) = some (3 * value (a+c) 0 (d+c) e) := by
  induction c generalizing t a d with
  | zero => exact h
  | succ c ih =>
    have g := ih (triple (burnFive h))
    rw [show t+2*(c+1) = t+1+1+2*c by omega,
      show a+(c+1) = a+1+c by omega, show d+(c+1) = d+1+c by omega]
    exact g

theorem burnTwo {t a d e : Nat} (h : run t = some (3 * value (a+1) 0 d e)) :
    run (t+1) = some (value a 0 d e) := by
  have h5 : UnitAt 5 (value a 0 d e) :=
    ((((show UnitAt 5 2 from ⟨by decide,3,rfl⟩).power a).prod
        (show UnitAt 5 (5^0) from ⟨by decide,1,rfl⟩)).prod
        ((show UnitAt 5 7 from ⟨by decide,3,rfl⟩).power d)).prod
        ((show UnitAt 5 11 from ⟨by decide,1,rfl⟩).power e)
  apply advance h
  rw [show 3 * value (a+1) 0 d e = 6 * value a 0 d e by
    unfold value; rw [Nat.pow_succ 2 a, show 6 = 3*2 by rfl]; ring]
  exact eatTwo h5

theorem pairs (k r : Nat) {t d e : Nat}
    (h : run t = some (3 * value (2*k+r) 0 d e)) :
    run (t+2*k) = some (3 * value r 0 (d+k) e) := by
  induction k generalizing t d with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at h
    exact h
  | succ k ih =>
    rw [show 2*(k+1)+r = 2*k+r+1+1 by omega] at h
    have g := ih (triple (burnTwo h))
    rw [show t+2*(k+1) = t+1+1+2*k by omega, show d+(k+1) = d+1+k by omega]
    exact g

theorem swapSeven {t c d e : Nat} (h : run t = some (value 0 c (d+1) e)) :
    run (t+1) = some (value 0 (c+1) d e) := by
  have h2 : UnitAt 2 (value 0 c d e) :=
    (((show UnitAt 2 (2^0) from ⟨by decide,1,rfl⟩).prod
        ((show UnitAt 2 5 from ⟨by decide,1,rfl⟩).power c)).prod
        ((show UnitAt 2 7 from ⟨by decide,1,rfl⟩).power d)).prod
        ((show UnitAt 2 11 from ⟨by decide,1,rfl⟩).power e)
  apply advance h
  rw [show value 0 c (d+1) e = 7 * value 0 c d e by
    unfold value; rw [Nat.pow_succ 7 d]; ring, convertSeven (unitThree 0 c d e) h2]
  unfold value; rw [Nat.pow_succ 5 c]; congr 1; ring

theorem finish {t c d e : Nat} (h : run t = some (value 0 c d e)) :
    run (t+d) = some (5^(c+d) * 11^e) := by
  induction d generalizing t c with
  | zero =>
    simpa only [value, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.add_zero] using h
  | succ d ih =>
    rw [show t+(d+1) = t+1+d by omega, show c+(d+1) = c+1+d by omega]
    exact ih (swapSeven h)

theorem finalTriple {t d e : Nat} (h : run t = some (3 * value 0 0 d e)) :
    run (t+1) = some (value 0 0 d (e+3)) := by
  apply advance h
  simpa only [value, Nat.pow_zero, Nat.one_mul] using endTriple d e

end OMA.P_fractran_23_no323_R1_H1

open OMA.S_fractran_23_no323 OMA.P_fractran_23_no323_R1_H1

theorem OMA.solution : OMA.R_fractran_23_no323_R1.H1 := by
  intro t c e h
  refine ⟨?_,?_,?_⟩
  · intro hz
    rw [run, h, hz, Nat.pow_zero, Nat.mul_one, Option.bind_some, halt]
  · intro k u hc he
    rw [hc,he] at h
    have g := consume (first h)
    rw [Nat.zero_add] at g
    have a := finish (finalTriple (pairs k 0 g))
    rw [show t+2+2*(2*k)+2*k+1+(1+2*k+k) = t+(9*k+4) by omega,
      Nat.zero_add, show 1+2*k+k = 3*k+1 by omega] at a
    exact a
  · intro k u hc he
    rw [hc,he] at h
    have g := consume (first h)
    rw [Nat.zero_add] at g
    have a := finish (burnTwo (pairs k 1 g))
    rw [show t+2+2*(2*k+1)+2*k+1+(1+(2*k+1)+k) = t+(9*k+7) by omega,
      Nat.zero_add, show 1+(2*k+1)+k = 3*k+2 by omega] at a
    exact a
