import OMAReductions.R_mo_462058_R2_H3_R1_H1_R1

-- Credit: @MonMothma1ABY
-- Source: https://mathoverflow.net/questions/462058
-- Step mo-462058.R2.H3.R1.H1.R1.H3

/-!
# The remaining three-term patterns in the two-layer walk test

Normalize the three consecutive binomial coefficients to D, g, E.
Their determinant k = g² − DE divides the sum of the coefficients
in the first equation. Up to negation, three patterns remain.

Two patterns lead to powers of 2 + √3. The section Thirds uses
quadratic reciprocity with a modulus tailored to the exponent.
For the third, a Pell equation leads to the sequence U with
recurrence U(n+2) = 66 U(n+1) − U(n). Its Jacobi symbols agree
with those of the indices for odd arguments. A largest prime
divisor argument forces the square term to have index one.

The sole residual triple is 7, 8, 9 in row 254. In Row we shift the
next coefficients into the interval [0,4] and rule out cancellation
using bounds and reachable residues. The search is checked in the
kernel, including the contributions of all unassigned indices.
-/
open scoped NumberTheorySymbols

namespace Pulse

def seq : ℕ → ℕ × ℕ
 | 0 => (1,0)
 | n+1 => let (x,u) := seq n; (33*x+1088*u,x+33*u)

def X (n : ℕ) := (seq n).1
def U (n : ℕ) := (seq n).2

@[simp] theorem X_zero : X 0 = 1 := by rfl
@[simp] theorem U_zero : U 0 = 0 := by rfl
@[simp] theorem X_one : X 1 = 33 := by rfl
@[simp] theorem U_one : U 1 = 1 := by rfl

theorem X_succ (n : ℕ) : X (n+1) = 33*X n+1088*U n := by rfl
theorem U_succ (n : ℕ) : U (n+1) = X n+33*U n := by rfl

theorem add_both (n m : ℕ) :
    X (n+m) = X n * X m + 1088 * U n * U m ∧
    U (n+m) = X n * U m + U n * X m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.add_succ, X_succ, U_succ, ih.1, ih.2]
    constructor <;> ring

theorem X_add (n m : ℕ) : X (n+m) = X n * X m + 1088 * U n * U m := (add_both n m).1
theorem U_add (n m : ℕ) : U (n+m) = X n * U m + U n * X m := (add_both n m).2

theorem norm (n : ℕ) : X n ^ 2 = 1088 * U n ^ 2 + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [X_succ, U_succ]
    linear_combination ih

theorem U_pos {n : ℕ} (h : 0 < n) : 0 < U n := by
  cases n with
  | zero => omega
  | succ m => rw [U_succ]; have := norm m; nlinarith

theorem U_mod (n : ℕ) : U n % 4 = n % 4 := by
  have : X n % 4 = 1 ∧ U n % 4 = n % 4 := by
    induction n with
    | zero => simp
    | succ n ih => rw [X_succ, U_succ]; constructor <;> omega
  exact this.2

theorem reflect (i j : ℕ) :
    U (i+j+j) + U i = 2 * U (i+j) * X j := by
  rw [U_add (i+j), X_add, U_add]
  symm
  linear_combination U i * norm j

theorem translate (i j : ℕ) :
    U (i+j+j) = U i + 2 * X (i+j) * U j := by
  rw [U_add (i+j), X_add, U_add]
  linear_combination U i * norm j

theorem U_odd {n : ℕ} (hn : Odd n) : Odd (U n) :=
  Nat.odd_iff.mpr (by have := U_mod n; rw [Nat.odd_iff] at hn; omega)

private theorem flipJ {i j : ℕ} (hi : Odd i) (hj : Odd j)
    (h : jacobiSym (U i) (U j) = jacobiSym i j) :
    jacobiSym (U j) (U i) = jacobiSym j i := by
  rw [← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp (U_odd hj)) (Nat.odd_iff.mp (U_odd hi)),
      ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hj) (Nat.odd_iff.mp hi),
      U_mod, U_mod, h]

theorem sameJ (i j : ℕ) (hi : Odd i) (hj : Odd j) :
    jacobiSym (U i) (U j) = jacobiSym i j := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    induction j using Nat.strong_induction_on with
    | h j jh =>
      have down : ∀ a b : ℕ, Odd a → Odd b → b ≤ a →
          (∀ t < a, Odd t → jacobiSym (U t) (U b) = jacobiSym t b) →
          jacobiSym (U a) (U b) = jacobiSym a b := by
        intro a b ha hb ba rec
        have bp := Nat.odd_iff.mp hb
        have ap := Nat.odd_iff.mp ha
        have ubp := U_pos (show 0 < b by omega)
        by_cases eq : a = b
        · subst a
          by_cases one : b = 1
          · simp [one]
          have ub : 1 < U b := by
            obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
            rw [U_succ]
            have := U_pos (show 0 < n by omega)
            omega
          rw [jacobiSym.mod_left, Int.emod_self, jacobiSym.zero_left ub,
              jacobiSym.mod_left, Int.emod_self, jacobiSym.zero_left (show 1 < b by omega)]
        by_cases big : b+b ≤ a
        · let t := a - (b+b)
          have et : a = t+b+b := by dsimp [t]; omega
          have eu : jacobiSym (U a) (U b) = jacobiSym (U t) (U b) := by
            apply jacobiSym.mod_left'
            rw [← ZMod.intCast_eq_intCast_iff', et, translate]
            push_cast
            simp
          have en : jacobiSym a b = jacobiSym t b := by
            apply jacobiSym.mod_left'
            rw [← ZMod.intCast_eq_intCast_iff', et]
            push_cast
            simp
          rw [eu,en,rec t (by omega) (Nat.odd_iff.mpr (by omega))]
        · let t := b+b-a
          let v := a-b
          have ev : t+v=b := by dsimp [t,v]; omega
          have ea : t+v+v=a := by dsimp [t,v]; omega
          have e := reflect t v
          rw [ea,ev] at e
          have eu : jacobiSym (U a) (U b) = jacobiSym (-(U t : ℤ)) (U b) := by
            apply jacobiSym.mod_left'
            rw [← ZMod.intCast_eq_intCast_iff', Int.cast_neg, eq_neg_iff_add_eq_zero,
              Int.cast_natCast, Int.cast_natCast, ← Nat.cast_add, e]
            simp
          have en : jacobiSym a b = jacobiSym (-(t : ℤ)) b := by
            apply jacobiSym.mod_left'
            rw [← ZMod.intCast_eq_intCast_iff', Int.cast_neg, eq_neg_iff_add_eq_zero,
              Int.cast_natCast, Int.cast_natCast, ← Nat.cast_add, show a+t=b+b by omega]
            simp
          have sign : jacobiSym (-1) (U b) = jacobiSym (-1) b := by
            rw [jacobiSym.mod_right _ (U_odd hb), jacobiSym.mod_right (-1) hb]
            simpa using congrArg (jacobiSym (-1)) (U_mod b)
          rw [eu,en, neg_eq_neg_one_mul,neg_eq_neg_one_mul (t:ℤ), jacobiSym.mul_left,
            jacobiSym.mul_left, sign, rec t (by omega) (Nat.odd_iff.mpr (by omega))]
      rcases le_total j i with le | le
      · exact down i j hi hj le (fun t ht hot => ih t ht j hot hj)
      · exact flipJ hj hi (down j i hj hi le (fun t ht hot => flipJ hi hot (jh t ht hot)))

theorem nonsquare {p : ℕ} (hp : p.Prime) (ho : Odd p) : ¬ IsSquare (U p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ringChar.eq (ZMod p) p]
    have := Nat.odd_iff.mp ho; omega)
  let m := if Odd a.val then a.val else a.val+p
  have om : Odd m := by
    dsimp [m]; split_ifs with h
    · exact h
    · exact (Nat.not_odd_iff_even.mp h).add_odd ho
  have am : (m : ZMod p) = a := by dsimp [m]; split <;> simp
  have hj : jacobiSym (U m) (U p) = -1 := by
    rw [sameJ _ _ om ho, ← jacobiSym.legendreSym.to_jacobiSym]
    rw [legendreSym.eq_neg_one_iff', am]
    exact ha
  rintro ⟨x,hx⟩
  rw [hx,← pow_two,jacobiSym.pow_right] at hj
  nlinarith [sq_nonneg (jacobiSym (U m) x)]

end Pulse

namespace Pulse

/- The multiplier at q*m, reduced modulo a divisor of U q. Keeping the
   extra factor X q avoids subtracting one from the exponent at m = 0. -/
private lemma multiplier (q m : ℕ) :
    ∃ w : ℕ, U (q*m) = U q * w ∧ ∀ p : ℕ, (U q : ZMod p) = 0 →
      (X (q*m) : ZMod p) = (X q : ZMod p)^m ∧
      (w : ZMod p) * X q = (m : ZMod p) * (X q : ZMod p)^m := by
  induction m with
  | zero =>
    refine ⟨0, by simp, ?_⟩
    intro p _
    simp
  | succ m ih =>
    obtain ⟨w, ew, hw⟩ := ih
    refine ⟨X (q*m) + w * X q, ?_, ?_⟩
    · rw [Nat.mul_succ, U_add, ew]
      ring
    · intro p hp
      obtain ⟨hx, hw'⟩ := hw p hp
      constructor
      · rw [Nat.mul_succ, X_add]
        push_cast
        rw [hx, hp, pow_succ]
        ring
      · push_cast
        rw [hx, pow_succ]
        linear_combination (X q : ZMod p) * hw'

private lemma norm_mod (p i : ℕ) :
    (X i : ZMod p)^2 = 1088 * (U i : ZMod p)^2 + 1 := by
  simpa using congrArg (fun a : ℕ => (a : ZMod p)) (norm i)

private lemma add_mod (p i j : ℕ) :
    (U (i+j) : ZMod p) = (X i : ZMod p) * U j + (U i : ZMod p) * X j := by
  simpa using congrArg (fun a : ℕ => (a : ZMod p)) (U_add i j)

private lemma unit_at_zero {p : ℕ} [Fact p.Prime] {i : ℕ}
    (h : (U i : ZMod p) = 0) : (X i : ZMod p) ≠ 0 := by
  intro e
  have hn := norm_mod p i
  simp [e,h] at hn

/- The first positive zero modulo p divides every zero. If a prime
   index q is a zero, this first index must therefore be q itself. -/
private lemma first_zero {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hz : (U q : ZMod p) = 0) (n : ℕ) (h : (U n : ZMod p) = 0) : q ∣ n := by
  have ex : ∃ d : ℕ, 0 < d ∧ (U d : ZMod p) = 0 := ⟨q, hq.pos, hz⟩
  let d := Nat.find ex
  have hd : 0 < d ∧ (U d : ZMod p) = 0 := Nat.find_spec ex
  have divides (a : ℕ) (ha : (U a : ZMod p) = 0) : d ∣ a := by
    obtain ⟨w, ew, _⟩ := multiplier d (a/d)
    have hu : (U (d*(a/d)) : ZMod p) = 0 := by rw [ew, Nat.cast_mul, hd.2, zero_mul]
    have hz' := add_mod p (a%d) (d*(a/d))
    rw [Nat.mod_add_div, ha, hu, mul_zero, zero_add] at hz'
    have hr := (mul_eq_zero.mp hz'.symm).resolve_right (unit_at_zero hu)
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    have le : d ≤ a%d := Nat.find_min' ex ⟨Nat.pos_of_ne_zero hn, hr⟩
    exact (Nat.mod_lt a hd.1).not_ge le
  have dne : d ≠ 1 := by
    intro e
    have z := hd.2
    simp [e] at z
  have eq := ((Nat.dvd_prime hq).mp (divides q hz)).resolve_left dne
  exact eq ▸ divides n h

/- In odd characteristic, the ratios X i / U i for i = 1,...,q-1 are
   distinct nonzero residues. The zero index fills the remaining slot 0.
   For equality q = p we use a second coordinate (X i + 1) / U i. -/
private lemma rank_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ho : Odd q)
    (hdiv : p ∣ U q) : q ≤ p ∧ (q = p → p = 17) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (U q) p).mpr hdiv
  have oddq := Nat.odd_iff.mp ho
  have np : ¬p ∣ 2 := by
    intro h
    have e := ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h).resolve_left hp.ne_one
    rw [e] at hdiv
    have := U_mod q
    omega
  have two : (2 : ZMod p) ≠ 0 := by
    intro e
    apply np
    exact (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using e)
  let x : ℕ → ZMod p := fun i => X i
  let u : ℕ → ZMod p := fun i => U i
  have nu (i : Fin q) (hi : i.val ≠ 0) : u i.val ≠ 0 := by
    intro h
    exact i.isLt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) (first_zero hq hz i.val h))
  have nx (i : Fin q) (hi : i.val ≠ 0) : x i.val ≠ 0 := by
    intro h
    have h2 : (U (i.val+i.val) : ZMod p) = 0 := by
      rw [add_mod]
      change x i.val * u i.val + u i.val * x i.val = 0
      simp [h]
    rw [← two_mul] at h2
    have div := first_zero hq hz _ h2
    have nq : ¬q ∣ 2 := by
      intro hq2
      have le := Nat.le_of_dvd (by decide : 0 < 2) hq2
      have := hq.two_le
      omega
    exact i.isLt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi)
      ((hq.dvd_mul.mp div).resolve_left nq))
  let R : Fin q → ZMod p := fun i => x i.val / u i.val
  have sep (i j : Fin q) (lt : i.val < j.val) : R i ≠ R j := by
    intro e
    have j0 : j.val ≠ 0 := by omega
    by_cases i0 : i.val = 0
    · have ez : R i = 0 := by simp [R, u, i0]
      exact div_ne_zero (nx j j0) (nu j j0) (e.symm.trans ez)
    have eq : x i.val * u j.val = x j.val * u i.val :=
      (div_eq_div_iff (nu i i0) (nu j j0)).mp e
    let d := j.val - i.val
    have ed : i.val + d = j.val := by dsimp [d]; omega
    have cross : x i.val * u (i.val+d) - x (i.val+d) * u i.val = u d := by
      unfold x u
      rw [U_add, X_add]
      push_cast
      linear_combination (U d : ZMod p) * norm_mod p i.val
    rw [ed, eq, sub_self] at cross
    exact (nu ⟨d,by dsimp [d]; omega⟩ (by change d ≠ 0; dsimp [d]; omega)) cross.symm
  have inj : Function.Injective R := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (sep i j h e).elim
    · exact Fin.ext h
    · exact (sep j i h e.symm).elim
  refine ⟨by simpa only [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective R inj, ?_⟩
  intro same
  by_cases hd : (1088 : ZMod p) = 0
  · have dv := (ZMod.natCast_eq_zero_iff 1088 p).mp (by simpa using hd)
    rw [show (1088 : ℕ) = 2^6*17 by decide] at dv
    have div17 := (hp.dvd_mul.mp dv).resolve_left (fun h => np (hp.dvd_of_dvd_pow h))
    exact ((Nat.dvd_prime (by decide : Nat.Prime 17)).mp div17).resolve_left hp.ne_one
  exfalso
  let T : Fin q → ZMod p := fun i => (x i.val + 1) / u i.val
  let g : ZMod p → ZMod p := fun t => (t^2 + 1088)/(2*t)
  have factor (i : Fin q) : g (T i) = R i := by
    by_cases i0 : i.val = 0
    · simp [g, T, R, u, i0]
    have hu := nu i i0
    have normi : x i.val ^ 2 = 1088 * u i.val ^ 2 + 1 := norm_mod p i.val
    have hn : x i.val + 1 ≠ 0 := by
      intro he
      apply mul_ne_zero hd (pow_ne_zero 2 hu)
      linear_combination (x i.val - 1) * he - normi
    symm
    change R i = (T i ^ 2 + 1088) / (2 * T i)
    apply (eq_div_iff (mul_ne_zero two (show T i ≠ 0 from div_ne_zero hn hu))).mpr
    unfold R T
    field_simp [hu]
    linear_combination normi
  have it : Function.Injective T := by
    intro i j e
    apply inj
    rw [← factor, ← factor j, e]
  have st : Function.Surjective T := by
    have bij : Function.Bijective T := (Fintype.bijective_iff_injective_and_card T).mpr
      ⟨it, by simpa only [Fintype.card_fin, ZMod.card] using same⟩
    exact bij.2
  obtain ⟨i, hi⟩ := st 32
  let one : Fin q := ⟨1,hq.one_lt⟩
  have g32 : g 32 = 33 := by
    have h32 : (32 : ZMod p) ≠ 0 := by
      rw [show (32 : ZMod p) = 2^5 by norm_num]
      exact pow_ne_zero _ two
    apply (div_eq_iff (mul_ne_zero two h32)).mpr
    norm_num
  have io : i = one := inj (by rw [← factor, hi, g32]; simp [R, one, x, u])
  have h34 : T one = 34 := by norm_num [T, one, x, u]
  rw [io,h34] at hi
  apply two
  linear_combination hi

/- At q = 2 the factor 3 of 66 suffices. At the discriminant prime
   17, remove one copy of 17 before applying the coprimality argument. -/
private lemma seed (q : ℕ) (hq : q.Prime) :
    ∃ a b : ℕ, U q = a*b ∧ ¬IsSquare a ∧
      ∀ p : ℕ, p.Prime → p ∣ a → q < p ∧ ¬p ∣ b := by
  by_cases e2 : q = 2
  · subst q
    refine ⟨3,22,by decide,?_,?_⟩
    · rintro ⟨t,ht⟩
      rcases le_or_gt t 1 with h|h <;> nlinarith
    · intro p hp h
      have eq := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hp.ne_one
      subst p
      decide
  have ho : Odd q := by
    have nd : ¬2 ∣ q := by
      intro h
      exact e2 (((Nat.dvd_prime hq).mp h).resolve_left (by decide)).symm
    exact Nat.odd_iff.mpr (by omega)
  by_cases e17 : q = 17
  · subst q
    let a := U 17 / 17
    have ha : U 17 = a*17 ∧ a % 17 ≠ 0 ∧ a % 3 = 2 := by
      unfold a
      decide +kernel
    refine ⟨a,17,ha.1,?_,?_⟩
    · rintro ⟨t,ht⟩
      have hm := ha.2.2
      rw [ht, Nat.mul_mod] at hm
      have small := Nat.mod_lt t (by decide : 0 < 3)
      rcases (by omega : t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2) with h|h|h <;>
        norm_num [h] at hm
    · intro p hp hd
      have np : p ≠ 17 := by
        intro h
        subst p
        exact ha.2.1 (Nat.mod_eq_zero_of_dvd hd)
      have dv : p ∣ U 17 := ha.1.symm ▸ dvd_mul_of_dvd_left hd 17
      have le := (rank_bound hp hq ho dv).1
      exact ⟨by omega, fun h =>
        np (((Nat.dvd_prime (by decide : Nat.Prime 17)).mp h).resolve_left hp.ne_one)⟩
  refine ⟨U q,1,by simp,nonsquare hq ho,?_⟩
  intro p hp hd
  obtain ⟨le, eq⟩ := rank_bound hp hq ho hd
  exact ⟨lt_of_le_of_ne le (fun h => e17 (h.trans (eq h))), hp.not_dvd_one⟩

theorem one_of_square {n : ℕ} (hn : 0 < n) (sq : IsSquare (U n)) : n = 1 := by
  by_contra ne
  let S := (Finset.range (n+1)).filter fun p => Nat.Prime p ∧ p ∣ n
  have mem (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd)), hp, hd⟩
  have nonempty : S.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ne
    exact ⟨p,mem p hp hd⟩
  let q := S.max' nonempty
  have inside : q ∈ S := S.max'_mem nonempty
  obtain ⟨hq,m,eq⟩ := (Finset.mem_filter.mp inside).2
  obtain ⟨a,b,hab,ns,large⟩ := seed q hq
  obtain ⟨w,uw,hw⟩ := multiplier q m
  have cp : a.Coprime (b*w) := by
    by_contra bad
    have ng : Nat.gcd a (b*w) ≠ 1 := bad
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ng
    let _ : Fact p.Prime := ⟨hp⟩
    have ha := hd.trans (Nat.gcd_dvd_left a (b*w))
    have hb := hd.trans (Nat.gcd_dvd_right a (b*w))
    obtain ⟨lt,nb⟩ := large p hp ha
    have pw := (hp.dvd_mul.mp hb).resolve_left nb
    have pu : p ∣ U q := by rw [hab]; exact dvd_mul_of_dvd_left ha b
    have hz := (ZMod.natCast_eq_zero_iff (U q) p).mpr pu
    have e := (hw p hz).2
    rw [(ZMod.natCast_eq_zero_iff w p).mpr pw, zero_mul] at e
    have pm := (ZMod.natCast_eq_zero_iff m p).mp
      ((mul_eq_zero.mp e.symm).resolve_right (pow_ne_zero m (unit_at_zero hz)))
    have pn : p ∣ n := by rw [eq]; exact dvd_mul_of_dvd_right pm q
    exact lt.not_ge (S.le_max' p (mem p hp pn))
  obtain ⟨t, ht⟩ := sq
  have e : a*(b*w) = t^2 := by
    rw [pow_two, ← ht, eq, uw, hab, mul_assoc]
  have factor : ∃ d : ℕ, a = d^2 := by
    refine exists_eq_pow_of_mul_eq_pow ?_ e
    change IsUnit (Nat.gcd a (b*w))
    rw [cp.gcd_eq_one]
    exact isUnit_one
  obtain ⟨d, hd⟩ := factor
  exact ns ⟨d, by rw [hd, pow_two]⟩

end Pulse


namespace Pulse

private theorem pellAux (x s : ℕ) (e : x^2=17*s^2+1) :
    ∃ n, x = X n ∧ s = 8*U n := by
  induction s using Nat.strong_induction_on generalizing x with
  | h s ih =>
    by_cases hz : s=0
    · subst s
      exact ⟨0,by rw [X_zero]; nlinarith,by simp⟩
    have big : 8 ≤ s := by
      by_contra! hs
      have := show x ≤ 32 by nlinarith
      have check : ∀ a : Fin 33, ∀ b : Fin 8, b.val ≠ 0 → a.val^2 ≠ 17*b.val^2+1 := by decide
      exact check ⟨x, by omega⟩ ⟨s,hs⟩ hz e
    have xp : 4*s < x := by nlinarith
    have e1 : 136*s ≤ 33*x := by nlinarith
    have e2 : 8*x ≤ 33*s := by nlinarith
    let v := 33*x-136*s
    let t := 33*s-8*x
    have hv : v+136*s=33*x := Nat.sub_add_cancel e1
    have ht : t+8*x=33*s := Nat.sub_add_cancel e2
    have small : t<s := by omega
    have et : v^2=17*t^2+1 := by
      zify at hv ht e ⊢
      linear_combination e + (v+33*x-136*s)*hv - 17*(t+33*s-8*x)*ht
    obtain ⟨n,en,eu⟩ := ih t small v et
    rw [en] at hv
    rw [eu] at ht
    exact ⟨n+1,by rw [X_succ]; omega,by rw [U_succ]; omega⟩

theorem unique (classify : ∀ n, 0 < n → IsSquare (U n) → n = 1)
    (D E g : ℕ) (de : D < E) (h : D*E+1=g^2)
    (e : 2*D^2+g^2=2*E^2) : D=7 ∧ E=9 ∧ g=8 := by
  have modD : D % 2 = 1 ∧ E % 2 = 1 := by
    have t : D*E % 2 = 1 := by omega
    rw [Nat.mul_mod] at t
    rcases Nat.mod_two_eq_zero_or_one D with dh|dh <;>
      rcases Nat.mod_two_eq_zero_or_one E with eh|eh <;>
        rw [dh,eh] at t <;> norm_num at t
    all_goals omega
  obtain ⟨r,er⟩ : ∃ r, E=D+2*r := ⟨(E-D)/2,by omega⟩
  let s := D+r
  have h1 : (r+4*s)^2 = 17*s^2+1 := by
    dsimp [s]
    rw [er] at e h
    nlinarith
  have h2 : g^2=8*r*s := by dsimp [s]; rw [er] at e; nlinarith
  obtain ⟨n,em,es⟩ := pellAux _ _ h1
  have np : 0<n := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,U_zero] at es
    dsimp [s] at es
    omega
  have cop : (U n).Coprime r := by
    apply Nat.coprime_of_dvd'
    intro p _ pu pr
    have ps : p ∣ s := es.symm ▸ dvd_mul_of_dvd_right pu 8
    have hv : p ∣ (r+4*s)^2 := dvd_pow (dvd_add pr (dvd_mul_of_dvd_right ps _)) (by decide)
    rw [h1] at hv
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow ps (by decide : 2≠0)) 17)).mp hv
  rw [es] at h2
  have h8 : 8 ∣ g := by
    have hv : 8^2 ∣ g^2 := ⟨r*U n,by rw [h2]; ring⟩
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hv
  obtain ⟨v,ev⟩ := h8
  have prod : U n * r = v^2 := by
    rw [ev] at h2
    nlinarith
  obtain ⟨y,hy⟩ := exists_eq_pow_of_mul_eq_pow (show IsUnit (Nat.gcd (U n) r) by
      rw [cop.gcd_eq_one]; exact isUnit_one) prod
  have hn := classify n np ⟨y,by rw [hy,sq]⟩
  rw [hn,X_one] at em
  rw [hn,U_one] at es
  rw [hn,U_one] at h2
  have hr : r = 1 := by omega
  have hd : D = 7 := by dsimp [s] at es; omega
  have he : E = 9 := by omega
  exact ⟨hd,he,by rw [hd,he] at h; nlinarith⟩

end Pulse


namespace Thirds

private def U (n : ℕ) : ℤ := ((⟨2,1⟩ : Zsqrtd 3) ^ n).re
private def V (n : ℕ) : ℤ := ((⟨2,1⟩ : Zsqrtd 3) ^ n).im

private theorem ua (n m : ℕ) : U (n+m) = U n * U m + 3 * V n * V m := by
  unfold U V
  rw [pow_add, Zsqrtd.re_mul]

private theorem va (n m : ℕ) : V (n+m) = U n * V m + V n * U m := by
  unfold U V
  rw [pow_add, Zsqrtd.im_mul]

private theorem un (n : ℕ) : U n ^ 2 - 3*V n ^ 2 = 1 := by
  induction n with
  | zero => change (1 : ℤ)^2 - 3*0^2 = 1; norm_num
  | succ n ih =>
    rw [ua, va, show U 1 = 2 by rfl, show V 1 = 1 by rfl]
    linear_combination ih

private theorem pell (u v : ℤ) (hu : 0 < u) (hv : 0 ≤ v)
    (h : u^2 - 3*v^2 = 1) : ∃ r : ℕ, U r = u ∧ V r = v := by
  by_cases vz : v = 0
  · subst v
    exact ⟨0, show (1:ℤ) = u by nlinarith, show (0:ℤ) = 0 by rfl⟩
  have vp : 1 ≤ v := by omega
  have up : 0 < 2*u-3*v := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad (show 0 ≤ 2*u+3*v by omega)]
  have us : u ≤ 2*v := by
    by_contra! bad
    nlinarith [mul_le_mul_of_nonneg_right bad.le (show 0 ≤ 2*v+u by omega)]
  have vu : v < u := by nlinarith
  obtain ⟨r, ur, vr⟩ := pell (2*u-3*v) (2*v-u) up (by omega) (by linear_combination h)
  refine ⟨r+1, ?_, ?_⟩
  · rw [ua, ur, vr, show U 1 = 2 by rfl, show V 1 = 1 by rfl]; ring
  · rw [va, ur, vr, show U 1 = 2 by rfl, show V 1 = 1 by rfl]; ring
termination_by v.toNat
decreasing_by omega

private theorem period (p t n : ℕ) (ht : 0 < t)
    (hu : (U t : ZMod p) = 1) (hv : (V t : ZMod p) = 0) :
    (U n : ZMod p) = U (n%t) ∧ (V n : ZMod p) = V (n%t) := by
  by_cases h : n < t
  · simp [Nat.mod_eq_of_lt h]
  have e : n = n-t+t := (Nat.sub_add_cancel (by omega)).symm
  obtain ⟨a,b⟩ := period p t (n-t) ht hu hv
  have me : (n-t)%t = n%t := by
    calc
      _ = (n-t+t)%t := by rw [Nat.add_mod_right]
      _ = n%t := by rw [← e]
  rw [me] at a b
  have x := ua (n-t) t
  have y := va (n-t) t
  rw [← e] at x y
  rw [x,y]
  push_cast
  simp [hu,hv,a,b]
termination_by n
decreasing_by omega

private theorem four (r : ℕ) (g : ℤ)
    (h : g^2 = 1+2*V r*(U r+V r) ∨ g^2 = 3+2*U r*(3*V r-U r)) : 4 ∣ r := by
  have test : ∀ (i : Fin 8) (z : ZMod 56),
      let u := (U i.val : ZMod 56)
      let v := (V i.val : ZMod 56)
      z^2 = 1+2*v*(u+v) ∨ z^2 = 3+2*u*(3*v-u) → i.val%4 = 0 := by
    decide +kernel
  obtain ⟨a,b⟩ := period 56 8 r (by decide) (by decide +kernel) (by decide +kernel)
  have hr : r%8%4 = 0 := by
    apply test ⟨r%8, by omega⟩ (g : ZMod 56)
    dsimp only
    rw [← a, ← b]
    rcases h with h|h
    · left; simpa using congrArg (fun z : ℤ => (z : ZMod 56)) h
    · right; simpa using congrArg (fun z : ℤ => (z : ZMod 56)) h
  omega

private theorem three (r : ℕ) (g : ℤ)
    (h : g^2 = 3+2*U r*(3*V r-U r)) : 3 ∣ r := by
  have test : ∀ (i : Fin 3) (z : ZMod 5),
      let u := (U i.val : ZMod 5)
      let v := (V i.val : ZMod 5)
      z^2 = 3+2*u*(3*v-u) → i.val = 0 := by decide +kernel
  obtain ⟨a,b⟩ := period 5 3 r (by decide) (by decide +kernel) (by decide +kernel)
  apply Nat.dvd_of_mod_eq_zero
  apply test ⟨r%3, by omega⟩ (g : ZMod 5)
  dsimp only
  rw [← a, ← b]
  simpa using congrArg (fun z : ℤ => (z : ZMod 5)) h

private theorem split3 (r : ℕ) (hr : 0 < r) :
    ∃ j s : ℕ, r = 3^j * s ∧ ¬ 3 ∣ s := by
  by_cases h : 3 ∣ r
  · obtain ⟨j,s,hj,hs⟩ := split3 (r/3) (by omega)
    refine ⟨j+1,s,?_,hs⟩
    rw [pow_succ, mul_right_comm, ← hj]
    omega
  exact ⟨0,r, by simp, h⟩
termination_by r
decreasing_by omega


private theorem residues (j : ℕ) :
    let a := U (2*3^j)
    let b := 3*V (2*3^j)
    a%12 = 7 ∧ b%12 = 0 ∧
      (0 < j → ((5*a+3*b)%17 = 5 ∨ (5*a+3*b)%17 = 7) ∧
               ((5*a-3*b)%17 = 5 ∨ (5*a-3*b)%17 = 7)) := by
  dsimp only
  have small : (2*3^j)%12 = 2 ∨ (2*3^j)%12 = 6 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ, ← mul_assoc]; omega
  obtain ⟨a,b⟩ := period 12 12 (2*3^j) (by decide) (by decide +kernel) (by decide +kernel)
  have a' := (ZMod.intCast_eq_intCast_iff' _ _ _).mp a
  have b' := (ZMod.intCast_eq_intCast_iff' _ _ _).mp b
  norm_num at a' b'
  refine ⟨?_,?_,?_⟩
  · rw [a']
    rcases small with e|e <;> rw [e] <;> decide +kernel
  · have vb : V (2*3^j)%12 = 4 ∨ V (2*3^j)%12 = 0 := by
      rw [b']
      rcases small with e|e <;> rw [e] <;> decide +kernel
    omega
  intro hj
  have idx : (2*3^j)%18 = 6 ∨ (2*3^j)%18 = 0 := by
    obtain _|j := j
    · omega
    obtain _|j := j
    · decide
    · rw [pow_succ,pow_succ]; right
      rw [show 2*(3^j*3*3) = 3^j*18 by ring]
      simp
  obtain ⟨x,y⟩ := period 17 18 (2*3^j) (by decide) (by decide +kernel) (by decide +kernel)
  have x' := (ZMod.intCast_eq_intCast_iff' _ _ _).mp x
  have y' := (ZMod.intCast_eq_intCast_iff' _ _ _).mp y
  norm_num at x' y'
  rcases idx with e|e
  · rw [e,show U 6%17=8 by decide +kernel] at x'
    rw [e,show V 6%17=15 by decide +kernel] at y'
    omega
  · rw [e,show U 0%17=1 by decide +kernel] at x'
    rw [e,show V 0%17=0 by decide +kernel] at y'
    omega

private theorem swap (M : ℕ) (h : M%8 = 1) (z c k : ℤ)
    (hz : z%2=1) (he : (M : ℤ) = c+z*k) :
    jacobiSym z M = jacobiSym c z.natAbs := by
  have hm : Odd M := Nat.odd_iff.mpr (by omega)
  have hn : jacobiSym (-1) M = 1 := by
    rw [jacobiSym.mod_right _ hm]
    norm_num
    all_goals rw [show M%4=1 by omega]
    all_goals norm_num
  have ha : Odd z.natAbs := Nat.odd_iff.mpr (by omega)
  have e : jacobiSym z M = jacobiSym (z.natAbs : ℤ) M := by
    rcases Int.natAbs_eq z with eq|eq
    · exact congrArg (fun x => jacobiSym x M) eq
    · calc
        _ = jacobiSym ((-1)*(z.natAbs : ℤ)) M :=
          congrArg (fun x => jacobiSym x M) (by rw [neg_one_mul]; exact eq)
        _ = _ := by rw [jacobiSym.mul_left, hn, one_mul]
  rw [e,jacobiSym.quadratic_reciprocity_one_mod_four' ha (show M%4=1 by omega)]
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  rcases Int.natAbs_eq z with eq|eq
  · exact ⟨-k,by rw [he]; linear_combination -k*eq⟩
  · exact ⟨k,by rw [he]; linear_combination -k*eq⟩

private theorem jA (M : ℕ) (a : ℤ) (ma : (M : ℤ) = 4*a^2-3)
    (hm : M%8 = 1) (ha : a%12=7) (hp : 0 ≤ a) : jacobiSym a M = 1 := by
  rw [swap M hm a (-3) (4*a) (by omega) (by rw [ma]; ring)]
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (show a.natAbs%2=1 by omega))]
  change jacobiSym (-3) (a.natAbs%12) = 1
  rw [show a.natAbs%12=7 by omega]
  norm_num

private theorem jL (M : ℕ) (a b : ℤ) (ma : (M : ℤ) = 4*a^2-3)
    (ab : 3*a^2-b^2=3) (hm : M%8 = 1) (ha : a%12=7) (hb : b%12=0) :
    jacobiSym (a+b) M = -1 := by
  rw [swap M hm (a+b) 3 (-2*(a-b)) (by omega) (by rw [ma]; linear_combination 2*ab)]
  rw [jacobiSym.mod_right _ (Nat.odd_iff.mpr (show (a+b).natAbs%2=1 by omega))]
  change jacobiSym 3 ((a+b).natAbs%12) = -1
  have hh : (a+b).natAbs%12=7 ∨ (a+b).natAbs%12=5 := by omega
  rcases hh with e|e <;> rw [e] <;> norm_num

private theorem jR (M : ℕ) (a b : ℤ) (ma : (M : ℤ) = 4*a^2-3)
    (ab : 3*a^2-b^2=3) (hm : M%8 = 1) (ha : a%12=7) (hb : b%12=0)
    (hc : (5*a+3*b)%17=5 ∨ (5*a+3*b)%17=7) :
    jacobiSym (5*a+3*b) M = -1 := by
  rw [swap M hm (5*a+3*b) 51 (-2*(5*a-3*b)) (by omega) (by rw [ma]; linear_combination 18*ab)]
  let L := (5*a+3*b).natAbs
  have hL : L%204=107 ∨ L%204=143 ∨ L%204=97 ∨ L%204=61 := by
    unfold L
    omega
  have hodd : Odd L := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right _ hodd]
  change jacobiSym 51 (L%204) = -1
  rcases hL with e|e|e|e <;> rw [e] <;> norm_num


private theorem nn (n : ℕ) : 0 ≤ U n ∧ 0 ≤ V n := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [ua,va, show U 1 = 2 by rfl,show V 1 = 1 by rfl]
    omega

private theorem cyc (M t s : ℕ) (ht : 0 < t) (hs : ¬ 3 ∣ s)
    (e : 2*(U t : ZMod M) = 1) :
    2*(U (2*t*s) : ZMod M) = -1 ∧
    ((V (2*t*s) : ZMod M) = V t ∨ (V (2*t*s) : ZMod M) = -(V t : ZMod M)) := by
  have n : (U t : ZMod M)^2 - 3*(V t : ZMod M)^2 = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod M)) (un t)
  have x : (U (2*t) : ZMod M) = -(U t : ZMod M) := by
    rw [two_mul,ua]
    push_cast
    linear_combination -(n) + ((U t : ZMod M)+1)*e
  have y : (V (2*t) : ZMod M) = V t := by
    rw [two_mul,va]
    push_cast
    linear_combination (V t : ZMod M)*e
  have x' : (U (4*t) : ZMod M) = -(U t : ZMod M) := by
    rw [show 4*t = 2*t+2*t by omega,ua]
    push_cast
    rw [x,y]
    linear_combination -n + ((U t : ZMod M)+1)*e
  have y' : (V (4*t) : ZMod M) = -(V t : ZMod M) := by
    rw [show 4*t = 2*t+2*t by omega,va]
    push_cast
    rw [x,y]
    linear_combination -(V t : ZMod M)*e
  have h6 : (U (6*t) : ZMod M) = 1 ∧ (V (6*t) : ZMod M) = 0 := by
    rw [show 6*t=4*t+2*t by omega,ua,va]
    push_cast
    rw [x',y',x,y]
    constructor
    · linear_combination n
    · ring
  obtain ⟨u,v⟩ := period M (6*t) (2*t*s) (by omega) h6.1 h6.2
  have rem : 2*t*s%(6*t) = 2*t ∨ 2*t*s%(6*t) = 4*t := by
    rw [show 6*t=2*t*3 by omega, Nat.mul_mod_mul_left]
    rcases (show s%3=1 ∨ s%3=2 by omega) with h|h <;> rw [h] <;> omega
  rw [u,v]
  rcases rem with h|h
  · rw [h,x,y,mul_neg,e]; simp
  · rw [h,x',y',mul_neg,e]; simp

private theorem orbit (M w s : ℕ) (hw : 0 < w) (hs : ¬ 3 ∣ s)
    (hm : (M : ℤ) = 4*(U w)^2-3) :
    2*(U (2*(2*w)*s) : ZMod M) = -1 ∧
    let t := 2*(U w : ZMod M)*(V (2*(2*w)*s) : ZMod M)
    t = 3*(V w : ZMod M) ∨ t = -(3*(V w : ZMod M)) := by
  have m : 4*(U w : ZMod M)^2-3 = 0 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod M)) hm.symm
  have n : (U w : ZMod M)^2 - 3*(V w : ZMod M)^2 = 1 := by
    simpa using congrArg (fun z : ℤ => (z : ZMod M)) (un w)
  have e : 2*(U (2*w) : ZMod M) = 1 := by
    rw [two_mul w,ua]
    push_cast
    linear_combination m - 2*n
  have f : 2*(U w : ZMod M)*(V (2*w) : ZMod M) = 3*(V w : ZMod M) := by
    rw [two_mul w,va]
    push_cast
    linear_combination (V w : ZMod M)*m
  obtain ⟨x,y⟩ := cyc M (2*w) s (by omega) hs e
  refine ⟨x,?_⟩
  dsimp only
  rcases y with h|h
  · exact Or.inl (by rw [h,f])
  · exact Or.inr (by rw [h,mul_neg,f])


private theorem impossible (M : ℕ) (g c a e L : ℤ)
    (hc : jacobiSym c M = 1) (ha : jacobiSym a M = 1) (he : jacobiSym e M = 1)
    (hL : jacobiSym L M = -1)
    (eq : (c : ZMod M)*a*(g : ZMod M)^2 = (e : ZMod M)*L) : False := by
  have ee : ((c*a*g^2 : ℤ) : ZMod M) = ((e*L : ℤ) : ZMod M) := by
    push_cast
    exact eq
  have j := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff' _ _ _).mp ee)
  rw [jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.mul_left, hc, ha, he, hL] at j
  nlinarith [sq_nonneg (jacobiSym g M)]

private theorem reject (r : ℕ) (g : ℤ) (rp : 0 < r)
    (hg : g^2 = 1+2*V r*(U r+V r) ∨ g^2 = 3+2*U r*(3*V r-U r)) : False := by
  obtain ⟨u,hu⟩ := four r g hg
  obtain ⟨j,s,hs,ns⟩ := split3 u (by omega)
  let w := 2*3^j
  let a := U w
  let b := 3*V w
  have ab : 3*a^2-b^2 = 3 := by
    unfold a b
    linear_combination 3*un w
  have pos : 0 ≤ a := (nn w).1
  have ha : a%12=7 := (residues j).1
  have hb : b%12=0 := (residues j).2.1
  let M := (4*a^2-3).toNat
  have ma : (M : ℤ) = 4*a^2-3 := by
    have ha1 : 1 ≤ a := by omega
    exact Int.toNat_of_nonneg (by nlinarith)
  have mm : M%24 = 1 := by
    obtain ⟨k,hk⟩ : ∃ k : ℤ, a = 12*k+7 := ⟨a/12,by omega⟩
    have eq : (M : ℤ) = 24*(24*k^2+28*k+8)+1 := by rw [ma,hk]; ring
    omega
  have h8 : M%8=1 := by omega
  have hm : Odd M := Nat.odd_iff.mpr (by omega)
  have j2 : jacobiSym 2 M = 1 := by
    rw [jacobiSym.mod_right _ hm]
    change jacobiSym 2 (M%8) = 1
    rw [h8]; norm_num
  have j3 : jacobiSym 3 M = 1 := by
    rw [jacobiSym.mod_right _ hm]
    change jacobiSym 3 (M%12) = 1
    rw [show M%12=1 by omega]; norm_num
  have j6 : jacobiSym 6 M = 1 := by
    rw [jacobiSym.mod_right _ hm]
    change jacobiSym 6 (M%24) = 1
    rw [mm]; norm_num
  have ja := jA M a ma h8 ha pos
  obtain ⟨x,y⟩ := orbit M w s (by unfold w; positivity) ns ma
  have er : 2*(2*w)*s = 2*r := by unfold w; rw [hu,hs]; ring
  rw [er] at x y
  have vb : (b : ZMod M) = 3*(V w : ZMod M) := by unfold b; push_cast; rfl
  have ys : 2*(a : ZMod M)*(V (2*r) : ZMod M) = b ∨
      2*(a : ZMod M)*(V (2*r) : ZMod M) = -(b : ZMod M) := by
    rw [vb]
    exact y
  rcases hg with h|h
  · have k : 3*g^2 = 2+U (2*r)+3*V (2*r) := by
      rw [two_mul r,ua,va,h]
      linear_combination -un r
    have c : 3*(g : ZMod M)^2 = 2+U (2*r)+3*V (2*r) := by
      simpa using congrArg (fun z : ℤ => (z : ZMod M)) k
    rcases ys with f|f
    · apply impossible M g 6 a 3 (a+b) j6 ja j3 (jL M a b ma ab h8 ha hb)
      push_cast
      linear_combination 2*(a : ZMod M)*c + (a : ZMod M)*x + 3*f
    · apply impossible M g 6 a 3 (a+ -b) j6 ja j3
        (jL M a (-b) ma (by rw [neg_sq]; exact ab) h8 ha (by omega))
      push_cast
      linear_combination 2*(a : ZMod M)*c + (a : ZMod M)*x + 3*f
  · have hj : 0 < j := by
      have div := three r g h
      by_contra! hn
      rw [show j = 0 by omega,pow_zero,one_mul] at hs
      omega
    have rb : ((5*a+3*b)%17=5 ∨ (5*a+3*b)%17=7) ∧
               ((5*a-3*b)%17=5 ∨ (5*a-3*b)%17=7) := (residues j).2.2 hj
    have k : g^2 = 2-U (2*r)+3*V (2*r) := by
      rw [two_mul r,ua,va,h]
      linear_combination -un r
    have c : (g : ZMod M)^2 = 2-U (2*r)+3*V (2*r) := by
      simpa using congrArg (fun z : ℤ => (z : ZMod M)) k
    rcases ys with f|f
    · apply impossible M g 2 a 1 (5*a+3*b) j2 ja (jacobiSym.one_left _) (jR M a b ma ab h8 ha hb rb.1)
      push_cast
      linear_combination 2*(a : ZMod M)*c - (a : ZMod M)*x + 3*f
    · apply impossible M g 2 a 1 (5*a+3*(-b)) j2 ja (jacobiSym.one_left _)
        (jR M a (-b) ma (by rw [neg_sq]; exact ab) h8 ha (by omega)
          (by rw [mul_neg,← sub_eq_add_neg]; exact rb.2))
      push_cast
      linear_combination 2*(a : ZMod M)*c - (a : ZMod M)*x + 3*f


theorem first (D E g : ℕ) (hd : 0 < D) (h : D*E+1=g^2)
    (e : 2*E^2 = D^2+2*g^2) : False := by
  have dv : 2 ∣ D^2 := by omega
  obtain ⟨v,hv⟩ := Nat.prime_two.dvd_of_dvd_pow dv
  subst D
  have h' : 2*(v : ℤ)*E+1=(g : ℤ)^2 := by exact_mod_cast h
  have e' : 2*(E : ℤ)^2 = (2*(v : ℤ))^2 + 2*(g : ℤ)^2 := by exact_mod_cast e
  have u : 0 < (E : ℤ) - v := by
    have : v < E := by nlinarith
    omega
  have z : ((E : ℤ)-v)^2 - 3*(v : ℤ)^2 = 1 := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
    linear_combination e' - 2*h'
  obtain ⟨r,x,y⟩ := pell _ _ u (by omega) z
  apply reject r (g : ℤ)
  · by_contra! hz
    rw [show r=0 by omega,show V 0 = 0 by rfl] at y
    omega
  · left
    rw [x,y]
    linear_combination -h'

theorem second (D E g : ℕ) (he : 0 < E) (h : D*E+3=g^2)
    (e : E^2 = 2*D^2+2*g^2) : False := by
  have ev : 2 ∣ E^2 := by omega
  obtain ⟨u,hu⟩ := Nat.prime_two.dvd_of_dvd_pow ev
  subst E
  have d3 : (D+u)^2+3 = 3*u^2 := by nlinarith
  obtain ⟨v,hv⟩ := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ (D+u)^2 by omega)
  have z : (u : ℤ)^2-3*(v : ℤ)^2 = 1 := by
    rw [hv] at d3
    have c : u^2 = 3*v^2+1 := by nlinarith
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact_mod_cast c)
  obtain ⟨r,x,y⟩ := pell _ _ (by omega) (by omega) z
  apply reject r (g : ℤ)
  · by_contra! hz
    rw [show r=0 by omega,show V 0 = 0 by rfl] at y
    omega
  · right
    rw [x,y,show 3*(v : ℤ)-u = D by omega]
    have h' : (D : ℤ)*(2*u)+3=(g : ℤ)^2 := by exact_mod_cast h
    linear_combination -h'

end Thirds

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-462058.R2.H3.R1.H1.R1.H1.lean
-- Reuse the normalization and cancellation lemmas from @MonMothma1ABY's sibling proof.
namespace GDivide

theorem normalize (m n : ℕ) (hm : 1 ≤ m) (hn : m + 3 ≤ n)
    (u : n ∣ m * (m + 1)) (v : m + 1 ∣ n * (n - 1)) :
    ∃ A B D E g : ℕ, 0 < A ∧ 0 < B ∧ 0 < D ∧ 0 < E ∧ 0 < g ∧ A.Coprime B ∧
      m + 1 = g * A ∧ n = g * B ∧ m = B * D ∧ n - 1 = A * E := by
  obtain ⟨g, A, B, gp, ab, ma, nb⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left n (Nat.succ_pos m))
  have ua : B ∣ m * A := by
    apply (mul_dvd_mul_iff_right gp.ne').mp
    rw [← nb, mul_assoc, ← ma]
    exact u
  have vb : A ∣ B * (n - 1) := by
    apply (mul_dvd_mul_iff_right gp.ne').mp
    rw [← ma, mul_right_comm B, ← nb]
    exact v
  obtain ⟨D, md⟩ := ab.symm.dvd_of_dvd_mul_right ua
  obtain ⟨E, ne⟩ := ab.dvd_of_dvd_mul_left vb
  have ap : 0 < A := Nat.pos_of_mul_pos_right (by rw [← ma]; omega : 0 < A * g)
  have bp : 0 < B := Nat.pos_of_mul_pos_right (by rw [← nb]; omega : 0 < B * g)
  have dp : 0 < D := Nat.pos_of_mul_pos_left (by rw [← md]; omega : 0 < B * D)
  have ep : 0 < E := Nat.pos_of_mul_pos_left (by rw [← ne]; omega : 0 < A * E)
  exact ⟨A, B, D, E, g, ap, bp, dp, ep, gp, ab, ma.trans (mul_comm _ _),
    nb.trans (mul_comm _ _), md, ne⟩

end GDivide

namespace GDet

/-- After cancelling the common scale, both ratios have the same
    positive integral parameter k. Their determinant is exactly k. -/
theorem ratios (A B D E g : ℕ) (a : 0 < A) (_b : 0 < B) (h : 0 < g)
    (ab : A.Coprime B) (u : B*D+1 = g*A) (v : A*E+1 = g*B) :
    ∃ k : ℕ, 0 < k ∧ g+D = k*A ∧ g+E = k*B ∧ D*E+k = g^2 ∧ k.Coprime g := by
  have cross : B*(g+D) = A*(g+E) := by
    nlinarith only [u,v]
  have ad : A ∣ g+D :=
    ab.dvd_of_dvd_mul_left (by rw [cross]; exact dvd_mul_right _ _)
  obtain ⟨k, hk⟩ := ad
  rw [mul_comm A k] at hk
  have kp : 0 < k := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z, zero_mul] at hk
    omega
  have hk' : g+E = k*B := by
    apply Nat.eq_of_mul_eq_mul_left a
    rw [← cross,hk]
    ring
  have det : D*E+k = g^2 := by
    apply Nat.eq_of_mul_eq_mul_left a
    linear_combination D*v + g*u - hk
  have eq : g*(A+B) = k*(A*B)+1 := by
    linear_combination B*hk - u
  have cop : k.Coprime g := by
    apply Nat.coprime_of_dvd'
    intro p _ pk pg
    have dv : p ∣ k*(A*B)+1 := eq ▸ (dvd_mul_of_dvd_left pg (A+B))
    have one : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left pk _)).mp dv
    exact one
  exact ⟨k,kp,hk,hk',det,cop⟩

theorem cancel (m n A B D E g : ℕ) (x y z : ℤ)
    (pa : 0 < A) (pb : 0 < B) (pg : 0 < g)
    (ma : m+1=g*A) (nb : n=g*B) (md : m=B*D) (ne : n-1=A*E)
    (hn : 1 ≤ n)
    (eq : x * ((m:ℤ) * (m+1))^2 + y * ((n:ℤ) * (m+1))^2 +
      z * ((n:ℤ) * (n-1))^2 = 0) :
    x * (D:ℤ)^2 + y * (g:ℤ)^2 + z * (E:ℤ)^2 = 0 := by
  have h₁ : (m:ℤ)+1=g*(A:ℤ) := by exact_mod_cast ma
  have h₂ : (n:ℤ)-1=A*(E:ℤ) := by
    simpa [Nat.cast_sub hn] using congrArg (Nat.cast : ℕ → ℤ) ne
  rw [h₁,h₂,md,nb] at eq
  push_cast at eq
  apply (mul_eq_zero.mp (show ((A:ℤ)*B*g)^2 *
    (x * (D:ℤ)^2 + y * (g:ℤ)^2 + z * (E:ℤ)^2) = 0 by
      linear_combination eq)).resolve_left
  positivity

end GDet

namespace Signed

private theorem noRatio (D E : ℕ) (hd : 0<D) (e : E^2=2*D^2) : False := by
  induction D using Nat.strong_induction_on generalizing E with
  | h D ih =>
    have halve (x : ℕ) (h : x^2%2=0) : ∃ y, x=2*y := by
      obtain ⟨t,ht⟩ := (Nat.even_pow.mp (Nat.even_iff.mpr h)).1
      exact ⟨t, by omega⟩
    obtain ⟨s,rfl⟩ := halve E (by omega)
    have eq : D^2=2*s^2 := by nlinarith
    obtain ⟨t,rfl⟩ := halve D (by omega)
    exact ih t (by omega) s (by omega) (by nlinarith)

set_option maxHeartbeats 1800000 in
private theorem patterns (a b c : ℕ) (x y z : ℤ)
    (pa : 0 < a) (ab : a < b) (bc : b < c)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hz : |z| ≤ 2) (nx : x ≠ 0) (nz : 0 < z)
    (ex : ¬ ((x = -z ∧ y = -z) ∨ (x = -z ∧ y = -2*z) ∨ (x = -2*z ∧ y = -z)))
    (eq : x*a + y*b + z*c = 0) :
    c=2*a ∨
    (x=1 ∧ y= -2 ∧ z=1 ∧ a+c=2*b) ∨
    (x=2 ∧ y= -2 ∧ z=1 ∧ 2*a+c=2*b) ∨
    (x= -2 ∧ y= -2 ∧ z=1 ∧ c=2*a+2*b) ∨
    (x= -1 ∧ y= -2 ∧ z=2 ∧ 2*c=a+2*b) ∨
    (x= -2 ∧ y= -1 ∧ z=2 ∧ 2*a+b=2*c) := by
  obtain ⟨lx,ux⟩ := abs_le.mp hx
  obtain ⟨ly,uy⟩ := abs_le.mp hy
  obtain ⟨lz,uz⟩ := abs_le.mp hz
  interval_cases z <;> interval_cases x <;> interval_cases y <;>
    omega

theorem force (D E g k A B : ℕ) (x y z : ℤ)
    (pd : 0<D) (dg : D < g) (ge : g < E)
    (kp : 0 < k) (ka : g+D=k*A) (kb : g+E=k*B)
    (det : D*E+k=g^2) (cop : k.Coprime g)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hz : |z| ≤ 2) (nx : x ≠ 0) (nz : 0 < z)
    (ex : ¬ ((x = -z ∧ y = -z) ∨ (x = -z ∧ y = -2*z) ∨ (x = -2*z ∧ y = -z)))
    (eq : x * (D:ℤ)^2 + y * (g:ℤ)^2 + z * (E:ℤ)^2 = 0) :
    D=7 ∧ E=9 ∧ g=8 ∧ k=1 ∧ x= -2 ∧ y= -1 ∧ z=2 := by
  have dv : (k:ℤ) ∣ x+y+z := by
    have d0 : (D : ZMod k) = -(g:ZMod k) := by
      rw [eq_neg_iff_add_eq_zero,add_comm,← Nat.cast_add,ka]
      simp
    have e0 : (E : ZMod k) = -(g:ZMod k) := by
      rw [eq_neg_iff_add_eq_zero,add_comm,← Nat.cast_add,kb]
      simp
    have h := congrArg (Int.cast : ℤ → ZMod k) eq
    push_cast at h
    rw [d0,e0] at h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have gu : IsUnit (g:ZMod k) := (ZMod.unitOfCoprime g cop.symm).isUnit
    apply (gu.pow 2).mul_left_cancel
    push_cast
    linear_combination h
  rcases patterns (D^2) (g^2) (E^2) x y z (by positivity) (by nlinarith)
    (by nlinarith) hx hy hz nx nz ex (by push_cast; exact eq) with
    e | ⟨rfl,rfl,rfl,e⟩ | ⟨rfl,rfl,rfl,e⟩ | ⟨rfl,rfl,rfl,e⟩ |
      ⟨rfl,rfl,rfl,e⟩ | ⟨rfl,rfl,rfl,e⟩
  · exact (noRatio D E pd e).elim
  · have div : k ∣ E-D := by
      rw [show E-D=g+E-(g+D) by omega,ka,kb]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
    have le := Nat.le_of_dvd (show 0 < E-D by omega) div
    have bd : E ≤ D+2 := by
      by_contra! hh
      nlinarith [show k+D ≤ E by omega, mul_nonneg (show 0 ≤ (E:ℤ)-D-3 by omega)
        (show 0 ≤ (E:ℤ)-D by omega)]
    have diff : E=D+2 := by
      rcases (show E=D+1 ∨ E=D+2 by omega) with hd|hd
      · rw [hd] at e
        ring_nf at e
        omega
      · exact hd
    rw [diff] at e
    rcases (show g≤D+1 ∨ D+2≤g by omega) with h|h <;> nlinarith
  · norm_num at dv
    have one : k = 1 := Nat.eq_one_of_dvd_one (by exact_mod_cast dv)
    have q := Nat.mul_le_mul (show 2 ≤ E-D by omega) (show 2 ≤ E-D by omega)
    have diff : 2+D ≤ E := by omega
    nlinarith [Nat.mul_le_mul_left (D+2+E) diff]
  · norm_num at dv
    have ck : k ∣ 3 := by exact_mod_cast dv
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ck with h|h
    · subst k
      have contradiction3 : ∀ a b : ZMod 3, b^2 = 2*a^2 + 2*(a*b+1) → False := by decide
      exfalso
      apply contradiction3 D E
      have ee := congrArg (Nat.cast : ℕ → ZMod 3) e
      rw [← det] at ee
      push_cast at ee
      exact ee
    · subst k
      exact (Thirds.second D E g (by omega) det e).elim
  · norm_num at dv
    have one : k=1 := Nat.eq_one_of_dvd_one (by exact_mod_cast dv)
    subst k
    exact (Thirds.first D E g pd det e).elim
  · norm_num at dv
    have one : k=1 := Nat.eq_one_of_dvd_one (by exact_mod_cast dv)
    subst k
    obtain ⟨d',e',g'⟩ := Pulse.unique (fun _ => Pulse.one_of_square) D E g (by omega) det e
    exact ⟨d',e',g',rfl,rfl,rfl,rfl⟩

end Signed


namespace Row

open Finset

def W (i : ℕ) : ℤ :=
  2 * (Nat.choose 254 i : ℤ) *
    (((i : ℤ)+1) * Nat.choose 256 (254-i) +
      (((254-i : ℕ) : ℤ)+1) * Nat.choose 256 i)

private def weight (i : ℕ) : ℕ := (Nat.fast_choose 255 i)^2

/- Each instruction names a coefficient to remove, then the moduli to test.
   The final unused coefficients remain available when computing every bound. -/
private abbrev Plan := List (ℕ × List ℕ)

private def dot (xs : Plan) (k : ℕ → ℕ) : ℕ :=
  ((xs.map Prod.fst).map (fun i => k i * weight i)).sum

private theorem dot_cons (q : ℕ × List ℕ) (xs : Plan) (k : ℕ → ℕ) :
    dot (q :: xs) k = k q.1 * weight q.1 + dot xs k := by
  simp [dot]

private def rot (m a s : ℕ) : ℕ :=
  ((a <<< (s%m)) ||| (a >>> (m - s%m))) % (2^m)

private theorem rot_ok (m a t s : ℕ) (hm : 0 < m)
    (h : a.testBit (t%m) = true) :
    (rot m a s).testBit ((t+s)%m) = true := by
  have ht := Nat.mod_lt t hm
  have hs := Nat.mod_lt s hm
  rw [rot, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.add_mod t s m]
  by_cases small : t%m + s%m < m
  · rw [Nat.mod_eq_of_lt small]
    have e : t%m + s%m - s%m = t%m := by omega
    have ge : s%m ≤ t%m + s%m := by omega
    simp [e, ge, small, h]
  · have ge : m ≤ t%m + s%m := by omega
    have lo : t%m + s%m - m < m := by omega
    have e' : m - s%m + (t%m + s%m - m) = t%m := by omega
    rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt lo]
    simp [e', lo, h]

private def push (m w a : ℕ) : ℕ :=
  if w%m = 0 then a else
    rot m a (0*w) ||| rot m a (1*w) ||| rot m a (2*w) |||
      rot m a (3*w) ||| rot m a (4*w)

private theorem push_ok (m w a t j : ℕ) (hm : 0 < m)
    (h : a.testBit (t%m) = true) (hj : j ≤ 4) :
    (push m w a).testBit ((t+j*w)%m) = true := by
  rw [push]
  split
  · next hz =>
      have e : (t+j*w)%m = t%m := by
        rw [Nat.add_mod, Nat.mul_mod, hz]
        simp
      rw [e]
      exact h
  · have hit := rot_ok m a t (j*w) hm h
    simp only [Nat.testBit_or, Bool.or_eq_true]
    interval_cases j <;> tauto

private def mask (m : ℕ) : Plan → ℕ
  | [] => 1
  | q :: xs => push m (weight q.1) (mask m xs)

private def fits (xs : Plan) (t m : ℕ) : Bool :=
  if m = 0 then true else (mask m xs).testBit (t%m)

private theorem fits_ok (xs : Plan) (m : ℕ) (k : ℕ → ℕ) (hk : ∀ i, k i ≤ 4) :
    fits xs (dot xs k) m = true := by
  by_cases hn : m = 0
  · simp [fits, hn]
  unfold fits
  rw [if_neg hn]
  induction xs with
  | nil => simp [mask, dot]
  | cons q xs ih =>
    rw [dot_cons, add_comm, mask]
    exact push_ok m _ _ _ _ (Nat.pos_of_ne_zero hn) ih (hk _)

private theorem room (xs : Plan) (k : ℕ → ℕ) (hk : ∀ i, k i ≤ 4) :
    dot xs k ≤ dot xs (fun _ => 4) := by
  induction xs with
  | nil => simp [dot]
  | cons q xs ih =>
    rw [dot_cons, dot_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (hk _)) ih

private def branch (q : ℕ × List ℕ) (xs : Plan)
    (next : ℕ → Bool) (t k : ℕ) : Bool :=
  let v := k * weight q.1
  let u := t - v
  Nat.ble v t && Nat.ble u (dot xs (fun _ => 4)) &&
    q.2.all (fits xs u) && next u

private def possible : Plan → ℕ → Bool
  | [], _ => true
  | q :: xs, t =>
    let f := branch q xs (possible xs) t
    f 0 || f 1 || f 2 || f 3 || f 4

private theorem possible_ok (xs : Plan) (k : ℕ → ℕ) (hk : ∀ i, k i ≤ 4) :
    possible xs (dot xs k) = true := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have take : branch q xs (possible xs) (dot (q :: xs) k) (k q.1) = true := by
      have e : dot (q :: xs) k - k q.1 * weight q.1 = dot xs k := by
        rw [dot_cons]
        omega
      have le : k q.1 * weight q.1 ≤ dot (q :: xs) k := by
        rw [dot_cons]
        omega
      have ok : q.2.all (fits xs (dot xs k)) = true :=
        List.all_eq_true.mpr fun m _ => fits_ok xs m k hk
      simp only [branch, e, Nat.ble_eq_true_of_le le, Nat.ble_eq_true_of_le (room xs k hk),
        ok, ih, Bool.true_and]
    rw [possible]
    simp only [Bool.or_eq_true]
    have h := hk q.1
    interval_cases k q.1 <;> tauto

private def table : Plan := [
  (0, [16129,63001]), (1, [16129]), (2, [63001]), (3, [63001]), (4, [63001]), (5, [25]), (6, []), (7, []),
  (8, [58081]), (9, [58081,57121]), (10, [58081,57121]), (11, [58081,57121]), (12, [58081,57121]), (13, [58081]), (14, [58081]), (15, [57121]),
  (16, [57121]), (17, [54289]), (18, [54289]), (19, [54289]), (20, [54289]), (21, [54289]), (22, [54289]), (23, [52441]),
  (24, [52441]), (25, [52441]), (26, [52441]), (27, [51529]), (28, [51529]), (29, [49729]), (30, [49729]), (31, [49729]),
  (32, [49729]), (121, [121]), (122, [121]), (123, [121]), (125, [25]), (127, [16129]), (126, []), (124, []),
  (120, []), (119, [12769]), (118, [12769]), (117, [12769]), (116, [12769]), (115, [12769]), (114, [12769]), (113, [12769]),
  (112, []), (111, [11881]), (110, [11881]), (109, [11881]), (33, [11881]), (34, [11881]), (35, [11881]), (36, [11881]),
  (37, [11881,11449,44521]), (108, [11449]), (107, [11449]), (38, [11449,44521]), (39, [11449,44521]), (40, [11449,44521]), (41, [11449,44521]), (42, [44521]),
  (43, [44521]), (44, [44521]), (51, [289]), (68, [289]), (85, [289]), (102, [289]), (106, []), (105, []),
  (104, [10609]), (103, [10609]), (45, [10609]), (46, [10609]), (47, [10609,10201]), (48, [10609,10201]), (49, []), (50, []),
  (52, []), (53, []), (54, []), (55, []), (56, []), (57, []), (58, []), (59, []),
  (60, []), (61, []), (62, []), (63, []), (64, []), (65, []), (66, []), (67, []),
  (69, []), (70, []), (71, []), (72, []), (73, []), (74, []), (75, []), (76, []),
  (77, []), (78, []), (79, []), (80, []), (81, []), (82, []), (83, []), (84, []),
  (86, []), (87, []), (88, []), (89, []), (90, []), (91, []), (92, []), (93, []),
  (94, []), (95, []), (96, []), (97, []), (98, []), (99, []), (100, []), (101, [])]

private def goal : ℕ :=
  112348167813224245145952251110361235324965882185174474270797621453267990144574748436650407678321489162993296019786653619104902504934702618672414143194112

private theorem dot_eq (k : ℕ → ℕ) :
    dot table k = ∑ i ∈ range 128, k i * weight i := by
  have nodup : (table.map Prod.fst).Nodup := by decide +kernel
  have covers : (table.map Prod.fst).toFinset = range 128 := by decide +kernel
  rw [← covers, List.sum_toFinset _ nodup]
  rfl

set_option maxHeartbeats 5000000 in
private theorem goal_eq : (goal : ℤ) =
    (-2 : ℤ) * W 118 + (-1) * W 119 + 2 * W 120 +
      (dot table (fun _ => 2) : ℤ) := by
  unfold W
  simp only [Nat.choose_eq_fast_choose]
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 6000 in
private theorem exhausted : possible table goal = false := by
  decide +kernel

theorem impossible (b : ℕ → ℤ) (hb : ∀ i ≤ 127, |b i| ≤ 2) :
    (-2 : ℤ) * W 118 + (-1) * W 119 + 2 * W 120 +
      (∑ i ∈ Finset.range 128, b i * (Nat.choose 255 i : ℤ)^2) ≠ 0 := by
  intro eq
  let k := fun i => if i ≤ 127 then (2 - b i).toNat else 0
  have hk (i : ℕ) : k i ≤ 4 := by
    by_cases hi : i ≤ 127
    · have h := abs_le.mp (hb i hi)
      rw [show k i = (2 - b i).toNat by simp [k, hi]]
      omega
    · simp [k, hi]
  have key : (dot table k : ℤ) = (goal : ℤ) := by
    rw [goal_eq, dot_eq, dot_eq, Nat.cast_sum, Nat.cast_sum, eq_neg_of_add_eq_zero_left eq,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' : i ≤ 127 := by have := mem_range.mp hi; omega
    have ck : (k i : ℤ) = 2 - b i := by
      have h := abs_le.mp (hb i hi')
      simp only [k, if_pos hi']
      omega
    simp only [Nat.cast_mul, ck, weight, Nat.cast_pow, Nat.cast_ofNat,
      Nat.choose_eq_fast_choose]
    ring
  have e : dot table k = goal := by exact_mod_cast key
  have h := possible_ok table k hk
  rw [e, exhausted] at h
  exact Bool.false_ne_true h

end Row


theorem OMA.solution : OMA.R_mo_462058_R2_H3_R1_H1_R1.H3 := by
  intro d l x y z b hd hl _ hx hy hz nx nz ex hb _ _ m n W u v eq
  have hm : 1 ≤ m := by unfold m; omega
  have hn : m+3 ≤ n := by unfold m n; omega
  obtain ⟨A,B,D,E,g,pa,pb,pd,pe,pg,ab,ma,nb,md,ne⟩ :=
    GDivide.normalize m n hm hn u v
  have basic := GDet.cancel m n A B D E g x y z pa pb pg ma nb md ne (by omega) eq
  obtain ⟨k,kp,ka,kb,det,cop⟩ := GDet.ratios A B D E g pa pb pg ab
    (by rw [← md,ma]) (by rw [← ne,← nb]; omega)
  have dg : D < g := by
    by_contra! h
    have := Nat.mul_le_mul_left B h
    nlinarith only [hn,nb,md,this]
  have ge : g < E := by
    by_contra! h
    have := Nat.mul_le_mul_left A h
    rw [← ne, mul_comm A g, ← ma] at this
    omega
  have vals : D=7 ∧ E=9 ∧ g=8 ∧ k=1 ∧
      ((x= -2 ∧ y= -1 ∧ z=2) ∨ (x=2 ∧ y=1 ∧ z= -2)) := by
    rcases lt_or_gt_of_ne nz with zn|zp
    · obtain ⟨d',e',g',k',xf,yf,zf⟩ :=
        Signed.force D E g k A B (-x) (-y) (-z) pd dg ge kp ka kb det cop
          (by rwa [abs_neg]) (by rwa [abs_neg]) (by rwa [abs_neg]) (neg_ne_zero.mpr nx)
          (by omega) (by omega) (by linear_combination -basic)
      exact ⟨d',e',g',k',.inr (by omega)⟩
    · obtain ⟨d',e',g',k',v'⟩ :=
        Signed.force D E g k A B x y z pd dg ge kp ka kb det cop hx hy hz nx zp ex basic
      exact ⟨d',e',g',k',.inl v'⟩
  obtain ⟨rfl,rfl,rfl,rfl,sign⟩ := vals
  have hl' : l = 118 := by
    unfold m at ma
    omega
  have hd' : d = 254 := by
    unfold n at nb
    omega
  subst d l
  have hb' : ∀ i ≤ 127, |b i| ≤ 2 := hb
  rcases sign with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Row.impossible b hb'
  · intro h
    apply Row.impossible (fun i => -b i) (by simpa only [abs_neg] using hb')
    simp only [neg_mul, Finset.sum_neg_distrib]
    change (2 : ℤ) * Row.W 118 + 1 * Row.W 119 + -2 * Row.W 120 +
      (∑ i ∈ Finset.range 128, b i * (Nat.choose 255 i : ℤ)^2) = 0 at h
    linear_combination -h
