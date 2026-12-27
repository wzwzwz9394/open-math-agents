import OMAReductions.R_oeis_a262536_R1

/-!
# A short search for possible violations of Sun's first inequality

Order x ≤ y. A violation requires z = y+d with 0 < nd < x.
Set r = floor((x^n/(nd))^(1/(n-1))). The two secant estimates in
sandwich leave room for the full error 2^n at both ends, so every
violation must satisfy y ≤ r < y+d.

For d=1 this determines y outright, including the exceptional triple.
For d≥2 the increment (y+d)^n-y^n is monotone in y. It suffices to
test its last value below x^n+2^n-2 among the d candidates.
Thus for fixed smaller summand x, n and d are bounded and only one
comparison per pair is needed, with no initial bound on y or z.

Both tests remain open. The theorem necessary proves the converse.
-/

-- Reduction oeis-a262536.R1.H1.R1 of step oeis-a262536.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a262536_R1_H1_R1

open OMA.S_oeis_a262536

/-- Unit separation. The larger summand is recovered from x and n alone. -/
def H1 : Prop := ∀ n x : ℕ, 3 < n → n < x → ¬ (n = 5 ∧ x = 13) →
    let r := Nat.nthRoot (n-1) (x^n/n)
    (2 : ℤ)^n - 2 ≤ |(x : ℤ)^n + (r : ℤ)^n - ((r+1 : ℕ) : ℤ)^n|

/-- Larger separation. Search only the last d positions up to r.
The condition at the last crossing is a one-sided inequality. -/
def H2 : Prop := ∀ n x d : ℕ, 3 < n → 2 ≤ d → n*d < x →
    let r := Nat.nthRoot (n-1) (x^n/(n*d))
    let a := r-d
    let j := Nat.findGreatest
      (fun i => (a+i+d)^n + 2 < x^n + (a+i)^n + 2^n) d
    let y := a+j
    0 < j → x ≤ y → (y+d)^n + 2^n ≤ x^n + y^n + 2

/-- Quantitative bounds at both ends of the secant. -/
theorem sandwich (y d k : ℕ) (hd : 0 < d) :
    y^(k+2) + (k+2)*d*y^(k+1) + y^k ≤ (y+d)^(k+2) ∧
    (y+d)^(k+2) + y^k ≤ y^(k+2) + (k+2)*d*(y+d)^(k+1) := by
  induction k with
  | zero =>
    simp only [pow_zero,zero_add,pow_one]
    constructor <;> nlinarith
  | succ k ih =>
    obtain ⟨lo,hi⟩ := ih
    have t : y^(k+2+1) = y^(k+2)*y := pow_succ _ _
    have s : (y+d)^(k+2+1) = (y+d)^(k+2)*(y+d) := pow_succ _ _
    have uy : y^(k+2) = y^(k+1)*y := pow_succ _ _
    have uz : (y+d)^(k+2) = (y+d)^(k+1)*(y+d) := pow_succ _ _
    constructor
    · rw [show k+1+2 = k+2+1 by omega,t,s,uy,uz]
      rw [uy,uz] at lo hi
      linarith only [Nat.mul_le_mul_right (y+d) lo, pow_succ y k,
        Nat.zero_le ((k+2)*d^2*y^(k+1)), Nat.zero_le (d*y^k)]
    · rw [show k+1+2 = k+2+1 by omega,t,s,uy,uz]
      rw [uy,uz] at lo hi
      linarith only [Nat.mul_le_mul_right y hi, pow_succ y k,
        Nat.zero_le ((k+2)*d^2*(y+d)^(k+1))]

private lemma monotone (n d a b : ℕ) (ab : a ≤ b) :
    (a+d)^n + b^n ≤ (b+d)^n + a^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.pow_le_pow_left (Nat.le_add_right b d) n
    have u := Nat.pow_le_pow_left (Nat.add_le_add_right ab d) n
    simp only [pow_succ]
    obtain ⟨c,bc⟩ := Nat.exists_eq_add_of_le ab
    subst b
    linarith only [Nat.mul_le_mul_right a ih,Nat.mul_le_mul_left d u,
      Nat.mul_le_mul_left c h]

private lemma defect (n x y z : ℕ) :
    (2 : ℤ)^n - 2 ≤ |(x : ℤ)^n + (y : ℤ)^n - (z : ℤ)^n| ↔
      z^n + 2^n ≤ x^n + y^n + 2 ∨ x^n + y^n + 2^n ≤ z^n + 2 := by
  rw [le_abs]
  rw [show (2:ℤ)^n = ((2^n : ℕ) : ℤ) by push_cast; rfl,
    ← Int.natCast_pow,← Int.natCast_pow,← Int.natCast_pow]
  omega

private lemma small (y n : ℕ) (hy : y ≤ 3) (hn : 4 ≤ n) :
    3*y^n ≤ (y+1)^n := by
  induction n, hn using Nat.le_induction with
  | base => interval_cases y <;> decide
  | succ n _ ih =>
    rw [pow_succ,pow_succ,← mul_assoc]
    exact Nat.mul_le_mul ih (by omega)

private lemma locate {n x y d : ℕ} (hn : 3 < n) (hd : 0 < d)
    (hxy : x ≤ y) (hy : 4 ≤ y)
    (lo : (y+d)^n + 2 < x^n + y^n + 2^n)
    (hi : x^n + y^n + 2 < (y+d)^n + 2^n) :
    n*d < x ∧ y ≤ Nat.nthRoot (n-1) (x^n/(n*d)) ∧
      Nat.nthRoot (n-1) (x^n/(n*d)) < y+d := by
  have hp : 0 < n*d := Nat.mul_pos (by omega) hd
  have rem : 2^n ≤ y^(n-2) := by
    calc
      _ ≤ 2^(2*(n-2)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 4^(n-2) := by rw [pow_mul]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hy _
  have h := sandwich y d (n-2) hd
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n), show n-2+1 = n-1 by omega] at h
  have lower : n*d*y^(n-1) < x^n := by omega
  have upper : x^n < n*d*(y+d)^(n-1) := by omega
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have cmp := Nat.mul_le_mul bad (Nat.pow_le_pow_left hxy (n-1))
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)] at cmp
    exact lower.not_ge cmp
  · rw [Nat.le_nthRoot_iff (by omega),Nat.le_div_iff_mul_le hp,mul_comm]
    exact lower.le
  · rw [Nat.nthRoot_lt_iff (by omega), Nat.div_lt_iff_lt_mul hp,mul_comm]
    exact upper

private lemma unit_root : Nat.nthRoot (5-1) (13^5/5) = 16 := by
  have lower : 16 ≤ Nat.nthRoot (5-1) (13^5/5) :=
    (Nat.le_nthRoot_iff (by decide : 5-1 ≠ 0)).mpr (by decide)
  have upper : Nat.nthRoot (5-1) (13^5/5) < 17 :=
    (Nat.nthRoot_lt_iff (by decide : 5-1 ≠ 0)).mpr (by decide)
  omega

private lemma ordered (unit : H1) (wide : H2) {n x y z : ℕ} (hn : 3 < n)
    (hx : 0 < x) (hxy : x ≤ y) (hz : 0 < z)
    (ne : s(x,y) ≠ s(1,z)) (exc : ¬ Exception n x y z) :
    (2 : ℤ)^n - 2 ≤ |(x : ℤ)^n + (y : ℤ)^n - (z : ℤ)^n| := by
  rw [defect]
  rcases lt_trichotomy y z with lt | eq | gt
  · have xy := Nat.pow_le_pow_left hxy n
    have yz := Nat.pow_le_pow_left (show y+1 ≤ z by omega) n
    by_cases tiny : y ≤ 3
    · right
      by_cases one : y = 1
      · subst y
        rw [one_pow] at xy ⊢
        rw [show 1+1=2 by decide] at yz
        omega
      have a := Nat.pow_le_pow_left (by omega : 2 ≤ y) n
      have b := small y n tiny hn
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    have hd : 0 < d := by omega
    by_contra! bad
    obtain ⟨cut,l,u⟩ := locate hn hd hxy (by omega) bad.2 bad.1
    by_cases single : d = 1
    · subst d
      simp only [mul_one] at cut l u
      have ry : Nat.nthRoot (n-1) (x^n/n) = y := by omega
      have ok : ¬ (n = 5 ∧ x = 13) := by
        rintro ⟨rfl,rfl⟩
        rw [unit_root] at ry
        subst y
        exact exc ⟨rfl,rfl,rfl⟩
      have solved := unit n x hn cut ok
      dsimp only at solved
      rw [ry, defect] at solved
      omega
    let r := Nat.nthRoot (n-1) (x^n/(n*d))
    let a := r-d
    let P (i : ℕ) := (a+i+d)^n + 2 < x^n + (a+i)^n + 2^n
    have ds : d < x := by nlinarith
    have low : a < y := by unfold a r; omega
    have bound : y-a ≤ d := by unfold a r; omega
    have present : P (y-a) := by
      unfold P
      rw [Nat.add_sub_of_le low.le]
      exact bad.2
    have large : y-a ≤ Nat.findGreatest P d := Nat.le_findGreatest bound present
    have le : y ≤ a + Nat.findGreatest P d := by omega
    have result := wide n x d hn (by omega) cut
    change 0 < Nat.findGreatest P d → x ≤ a + Nat.findGreatest P d →
      (a + Nat.findGreatest P d + d)^n + 2^n ≤ x^n + (a + Nat.findGreatest P d)^n + 2 at result
    have cross := result (by omega) (hxy.trans le)
    have m := monotone n d _ _ le
    omega
  · subst z
    have two : 2 ≤ x := by
      by_contra! h
      exact ne (by rw [show x = 1 by omega])
    have b := Nat.pow_le_pow_left two n
    omega
  · have h := monotone n 1 1 z hz
    rw [one_pow,show 1+1 = 2 by decide] at h
    have b := Nat.pow_le_pow_left (show z+1 ≤ y by omega) n
    omega

theorem main : H1 → H2 → OMA.R_oeis_a262536_R1.H1 := by
  intro unit wide n x y z hn hx hy hz ne exc
  rcases le_total x y with le | le
  · exact ordered unit wide hn hx le hz ne exc
  · rw [add_comm ((x:ℤ)^n)]
    apply ordered unit wide hn hy le hz
    · rwa [Sym2.eq_swap (a := y) (b := x)]
    · unfold Exception at *
      rwa [Sym2.eq_swap (a := y) (b := x)]

/-- The selected arithmetic tests are necessary, too. -/
theorem necessary (sol : OMA.R_oeis_a262536_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro n x hn hx ne
    let r := Nat.nthRoot (n-1) (x^n/n)
    have xr : x ≤ r := by
      unfold r
      rw [Nat.le_nthRoot_iff (by omega),Nat.le_div_iff_mul_le (by omega)]
      have h := Nat.mul_le_mul_left (x^(n-1)) hx.le
      rwa [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
    apply sol n x r (r+1) hn (by omega) (by omega) (by omega)
    · rw [Ne, Sym2.eq_iff]
      omega
    · rintro ⟨e,f,g⟩
      rw [Sym2.eq_iff] at f
      omega
  · intro n x d hn hd cut
    let r := Nat.nthRoot (n-1) (x^n/(n*d))
    let a := r-d
    let P (i : ℕ) := (a+i+d)^n + 2 < x^n + (a+i)^n + 2^n
    let j := Nat.findGreatest P d
    let y := a+j
    change 0 < j → x ≤ y → (y+d)^n + 2^n ≤ x^n + y^n + 2
    intro hj hy
    have h : (y+d)^n + 2 < x^n + y^n + 2^n :=
      Nat.findGreatest_of_ne_zero (P := P) (n := d) (m := j) rfl hj.ne'
    have ne : s(x,y) ≠ s(1,y+d) := by rw [Ne,Sym2.eq_iff]; omega
    have exc : ¬ Exception n x y (y+d) := by
      rintro ⟨e,f,g⟩
      rw [Sym2.eq_iff] at f
      omega
    have b := sol n x y (y+d) hn (by omega) (by omega) (by omega) ne exc
    rw [defect] at b
    omega


end OMA.R_oeis_a262536_R1_H1_R1
