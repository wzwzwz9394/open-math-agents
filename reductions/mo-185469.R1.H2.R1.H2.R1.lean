import OMAReductions.R_mo_185469_R1_H2_R1
import Mathlib

/-! # A prescribed norm factor and a cubic with restricted prime factors

Force the norm 4 for even m, or a distinguished prime for odd m.
A progression of step 30 times this factor yields a primitive cubic
cofactor. For its values we need only a sieve condition on the prime
exponents. Quadratic reciprocity and reduction at discriminant -15
then produce the required prime and semiprime blocks. Both H1 and H2
remain hypotheses.
-/

-- Reduction mo-185469.R1.H2.R1.H2.R1 of step mo-185469.R1.H2.R1.H2
-- Credit: @kumagi

-- Source: https://mathoverflow.net/questions/185469
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/334467

namespace OMA.R_mo_185469_R1_H2_R1_H2_R1

/-- Auxiliary splitting input, needed only for odd targets. The root
must be simple at one prime with a distinguished representation. -/
def H1 : Prop :=
  ∀ m : ℤ, 500 < |m| → m % 2 = 1 → m % 9 ≠ 0 → m % 9 ≠ 4 → m % 9 ≠ 5 →
    (¬ ∃ y : ℤ, m^2 + 4 = 5*y^2) → (∀ t : ℤ, t^3 + 3*t ≠ m) →
    ∃ ℓ : ℕ, ℓ.Prime ∧ 5 < ℓ ∧
      (∃ a b : ℤ, (ℓ : ℤ) = a^2 + a*b + 4*b^2 ∧ b % 3 ≠ 0) ∧
      ∃ u : ℤ, (ℓ : ℤ) ∣ m - u^3 - 3*u ∧ ¬ (ℓ : ℤ) ∣ 3*u^2 + 3

/-- A sieve input for increasing cubics. After removing a square,
all prime factors of one positive value should split at discriminant -15.
This would follow from Bunyakovsky, since a prime value is automatically
1 or 4 modulo 15. The coprimality condition rules out any fixed prime
divisor by the third finite difference. -/
def H2 : Prop :=
  ∀ A B C D : ℤ, 0 < A → B^2 < 3*A*C → IsCoprime (6*A) D →
    30 ∣ A → 30 ∣ B → 30 ∣ C → (D%15=1 ∨ D%15=4) →
    (∀ x y : ℤ, y ≠ 0 → A*x^3 + B*x^2*y + C*x*y^2 + D*y^3 ≠ 0) →
    ∃ (x : ℤ) (N : ℕ), A*x^3 + B*x^2 + C*x + D = (N : ℤ) ∧
      ∃ d b : ℕ, N=d^2*b ∧ ∀ p : ℕ, p.Prime → p ∣ b →
        p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8

-- To locate the strength of H2, here is a formal implication from
-- the one-prime version of the cubic Bunyakovsky conjecture.
theorem sieve_of_prime_value
    (prime_value : ∀ A B C D : ℤ, 0 < A →
      (∀ x y : ℤ, y ≠ 0 → A*x^3+B*x^2*y+C*x*y^2+D*y^3 ≠ 0) →
      (∀ d : ℤ, 1 < d → ¬ ∀ x : ℤ, d ∣ A*x^3+B*x^2+C*x+D) →
      ∃ (x : ℤ) (p : ℕ), p.Prime ∧ A*x^3+B*x^2+C*x+D = (p : ℤ)) : H2 := by
  intro A B C D hA _ cop ha hb hc hd irr
  have admissible (d : ℤ) (big : 1 < d) (all : ∀ x : ℤ, d ∣ A*x^3+B*x^2+C*x+D) :
      False := by
    have dD : d ∣ D := by simpa using all 0
    have dA : d ∣ 6*A := by
      have diff := dvd_sub (dvd_add (dvd_sub (all 3) (dvd_mul_of_dvd_right (all 2) 3))
        (dvd_mul_of_dvd_right (all 1) 3)) dD
      rw [show 6*A = (A*3^3+B*3^2+C*3+D) - 3*(A*2^3+B*2^2+C*2+D) +
          3*(A*1^3+B*1^2+C*1+D) - D by ring]
      exact diff
    have unit := Int.isUnit_iff.mp (cop.isUnit_of_dvd' dA dD)
    omega
  obtain ⟨x,p,hp,e⟩ := prime_value A B C D hA irr admissible
  have mod : D ≡ (p : ℤ) [ZMOD 30] := by
    rw [Int.modEq_iff_dvd, ← e, add_sub_cancel_right]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
      (dvd_mul_of_dvd_left hc _)
  refine ⟨x,p,e,1,p,by simp,?_⟩
  intro q hq hqp
  have eq := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
  unfold Int.ModEq at mod
  omega

theorem split_disc {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1)
    (res : p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8) :
    ∃ u : ℤ, (p : ℤ) ∣ u^2 + u + 4 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ne : p ≠ 2 := by omega
  have signs : legendreSym 3 p * legendreSym 5 p = 1 := by
    rw [legendreSym.mod 3, legendreSym.mod 5]
    by_cases three : p%3=1
    · rw [show (p : ℤ) % (3 : ℕ) = 1 by omega, legendreSym.at_one 3, one_mul]
      rcases (show p%5=1 ∨ p%5=4 by omega) with h|h
      · rw [show (p : ℤ) % (5 : ℕ) = 1 by omega]
        exact legendreSym.at_one 5
      · rw [show (p : ℤ) % (5 : ℕ) = (2 : ℤ)^2 by omega]
        apply legendreSym.sq_one'
        decide
    · have ns : legendreSym 3 2 = -1 := by
        apply (legendreSym.eq_neg_one_iff 3).mpr
        unfold IsSquare
        decide
      rw [show (p : ℤ) % (3 : ℕ) = 2 by omega, ns]
      suffices h : legendreSym 5 ((p : ℤ) % (5 : ℕ)) = -1 by rw [h]; norm_num
      apply (legendreSym.eq_neg_one_iff 5).mpr
      unfold IsSquare
      rcases (show (p : ℤ) % (5 : ℕ) = 2 ∨ (p : ℤ) % (5 : ℕ) = 3 by omega) with h|h <;>
        rw [h] <;> decide
  have val : legendreSym p (-15) = 1 := by
    rw [show (-15 : ℤ) = (-1)*(↑(3 : ℕ))*(↑(5 : ℕ)) by norm_num,
      legendreSym.mul, legendreSym.mul,
      legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (by decide) ne,
      legendreSym.quadratic_reciprocity' (p:=3) (by decide) ne,
      legendreSym.at_neg_one ne, ZMod.χ₄_eq_neg_one_pow odd]
    rw [show 3/2 = (1 : ℕ) by decide, one_mul, ← mul_assoc,
      mul_assoc _ (legendreSym 3 p), signs, mul_one, ← sq, ← pow_mul, mul_comm, pow_mul]
    simp
  have hs : IsSquare ((-15 : ℤ) : ZMod p) := by
    by_contra h
    have := (legendreSym.eq_neg_one_iff p).mpr h
    omega
  obtain ⟨t,ht⟩ := hs
  have two : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hd => ne ((Nat.prime_two.eq_one_or_self_of_dvd _ hd).resolve_left hp.ne_one)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  let v := (t-1)/2
  have eq : v^2+v+4=0 := by
    unfold v
    push_cast at ht
    field_simp
    linear_combination -ht
  refine ⟨v.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_⟩
  push_cast
  simpa using eq

-- Gauss reduction for discriminant -15. The second reduced shape
-- cannot represent an integer congruent to 1 modulo 3.
theorem reduce_form {p : ℤ} (three : p % 3 = 1)
    (a b c x y : ℤ) (ha : 0 < a) (disc : 4*a*c = b^2+15)
    (rep : p = a*x^2+b*x*y+c*y^2) :
    ∃ u v : ℤ, p = u^2+u*v+4*v^2 := by
  let k := (b+a)/(2*a)
  let B := b-2*a*k
  let C := c-b*k+a*k^2
  let X := x+k*y
  have hb : -a ≤ B ∧ B < a := by
    have e := Int.emod_add_mul_ediv (b+a) (2*a)
    have l := Int.emod_nonneg (b+a) (by omega : 2*a ≠ 0)
    have h := Int.emod_lt_of_pos (b+a) (by omega : 0 < 2*a)
    unfold B k
    omega
  have eq : 4*a*C = B^2+15 := by unfold C B; linear_combination disc
  have hc : 0 < C := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h, sq_nonneg B]
  have e : p = a*X^2+B*X*y+C*y^2 := by unfold X B C; rw [rep]; ring
  by_cases lt : C < a
  · exact reduce_form three C B a y X hc (by linarith) (by rw [e]; ring)
  have small : a ≤ 2 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a+B by omega) (show 0 ≤ a-B by omega),
      mul_nonneg ha.le (show 0 ≤ C-a by omega)]
  obtain ⟨blo,bhi⟩ := hb
  interval_cases a
  · have bb : B = -1 := by
      interval_cases B <;> norm_num at eq <;> omega
    have cc : C = 4 := by rw [bb] at eq; linarith
    exact ⟨X,-y,by rw [e,bb,cc]; ring⟩
  · have bb : B = -1 ∨ B = 1 := by
      interval_cases B <;> norm_num at eq <;> omega
    have bad : ∀ u v : ZMod 3, 2*u^2+u*v+2*v^2 ≠ 1 := by decide
    have hp : (p : ZMod 3) = 1 := by
      rw [← ZMod.intCast_mod p 3]
      norm_num [three]
    rcases bb with h|h <;> rw [h] at eq e <;>
      have cc : C = 2 := by linarith
    · rw [e,cc] at hp
      push_cast at hp
      exact (bad X (-y) (by linear_combination hp)).elim
    · rw [e,cc] at hp
      push_cast at hp
      exact (bad X y (by linear_combination hp)).elim
termination_by a.toNat
decreasing_by exact (Int.toNat_lt_toNat ha).mpr lt

theorem norm_prime {p : ℕ} (hp : p.Prime) (odd : p % 2 = 1)
    (three : p % 3 = 1) (five : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ a b : ℤ, (p : ℤ) = a^2+a*b+4*b^2 := by
  obtain ⟨u,c,eq⟩ := split_disc hp odd (by omega)
  have h : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  exact reduce_form (by omega) p (2*u+1) c 1 0 h
    (by linear_combination -4*eq) (by ring)

theorem norm_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (p₂ : p%2=1) (q₂ : q%2=1) (p₃ : p%3=2) (q₃ : q%3=2)
    (rp : p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8)
    (rq : q%15=1 ∨ q%15=2 ∨ q%15=4 ∨ q%15=8) :
    ∃ a b : ℤ, ((p*q : ℕ) : ℤ) = a^2+a*b+4*b^2 := by
  by_cases eq : p=q
  · subst q
    exact ⟨p,0,by push_cast; ring⟩
  have cop : IsCoprime (p : ℤ) (q : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast,
      hp.coprime_iff_not_dvd]
    exact fun h => eq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
  obtain ⟨u,hu⟩ := split_disc hp p₂ rp
  obtain ⟨v,hv⟩ := split_disc hq q₂ rq
  obtain ⟨r,s,rs⟩ := cop
  let w : ℤ := u+(v-u)*r*p
  have um : u ≡ w [ZMOD (p : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(v-u)*r,by unfold w; ring⟩
  have vm : v ≡ w [ZMOD (q : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(u-v)*s,by unfold w; linear_combination (v-u)*rs⟩
  have d : (p : ℤ)*q ∣ w^2+w+4 := by
    apply IsCoprime.mul_dvd
    · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast,
        hp.coprime_iff_not_dvd]
      exact fun h => eq ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one)
    · exact (((um.pow 2).add um).add_right 4).dvd_iff.mp hu
    · exact (((vm.pow 2).add vm).add_right 4).dvd_iff.mp hv
  obtain ⟨c,hc⟩ := d
  have three : (p*q)%3=1 := by rw [Nat.mul_mod, p₃, q₃]
  have pos : 0 < (p : ℤ)*q := by have := hp.pos; have := hq.pos; positivity
  rw [Nat.cast_mul]
  exact reduce_form (p:=(p : ℤ)*q) (by exact_mod_cast three) _ (2*w+1) c 1 0 pos
    (by linear_combination -4*hc) (by ring)

theorem second_prime {n : ℕ} (two : n%3=2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p%3=2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    have pos : 0 < k := Nat.pos_of_ne_zero (by intro e; simp [e] at two)
    by_cases e : p%3=2
    · exact ⟨p,hp,dvd_mul_right _ _,e⟩
    have k2 : k%3=2 := by
      rw [Nat.mul_mod] at two
      rcases (show p%3=0 ∨ p%3=1 by omega) with h|h <;> simp [h] at two
      exact two
    have lt : k < p*k := by nlinarith [hp.two_le]
    obtain ⟨q,hq,h,qq⟩ := ih k lt k2
    exact ⟨q,hq,h.trans (dvd_mul_left _ _),qq⟩

-- Pair the primes of the nonprincipal genus. Square factors require no
-- splitting assumption.
theorem package {N : ℕ} (odd : N%2=1) (three : N%3=1)
    (fac : ∃ d b : ℕ, N=d^2*b ∧ ∀ p : ℕ, p.Prime → p ∣ b →
      p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8) :
    ∃ L : List ℕ, L.prod = N ∧ ∀ n ∈ L,
      (n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p*q) ∧
      ∃ a b : ℤ, (n : ℤ) = a^2+a*b+4*b^2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases one : N=1
    · exact ⟨[],by simp [one],by simp⟩
    have step (a b : ℕ) (eq : N=a*b) (big : 1<a) (a3 : a%3=1)
        (t : a.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a=p*q)
        (norm : ∃ u v : ℤ, (a : ℤ) = u^2+u*v+4*v^2)
        (rest : ∃ d s : ℕ, b=d^2*s ∧ ∀ p : ℕ, p.Prime → p ∣ s →
          p%15=1 ∨ p%15=2 ∨ p%15=4 ∨ p%15=8) :
        ∃ L : List ℕ, L.prod = N ∧ ∀ n ∈ L,
          (n.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p*q) ∧
          ∃ x y : ℤ, (n : ℤ) = x^2+x*y+4*y^2 := by
      have pos : 0 < b := by by_contra! h; simp [eq, Nat.eq_zero_of_le_zero h] at odd
      have lt : b < N := by rw [eq]; nlinarith
      have b2 : b%2=1 := by
        rw [eq,Nat.mul_mod] at odd
        by_contra! h
        simp [show b%2=0 by omega] at odd
      have b3 : b%3=1 := by simpa [eq, Nat.mul_mod a b 3, a3] using three
      obtain ⟨L,prod,good⟩ := ih b lt b2 b3 rest
      refine ⟨a::L,by simp [prod,eq],?_⟩
      intro n hn
      rcases List.mem_cons.mp hn with rfl|h
      · exact ⟨t,norm⟩
      · exact good _ h
    obtain ⟨d,b,db,split⟩ := fac
    by_cases sq : d=1
    · simp [sq] at db
      subst b
      obtain ⟨p,hp,k,eq⟩ := Nat.exists_prime_and_dvd one
      have rp := split p hp ⟨k,eq⟩
      have p₂ := hp.odd_of_ne_two (by intro e; rw [eq,e] at odd; omega)
      rw [Nat.odd_iff] at p₂
      have sk (q : ℕ) (hq : q.Prime) (dv : q ∣ k) :=
        split q hq (dv.trans (by rw [eq]; exact dvd_mul_left _ _))
      by_cases main : p%3=1
      · exact step p k eq hp.one_lt main (.inl hp) (norm_prime hp p₂ main (by omega))
          ⟨1,k,by simp,sk⟩
      have p₃ : p%3=2 := by omega
      have k₃ : k%3=2 := by rw [eq,Nat.mul_mod,p₃] at three; omega
      obtain ⟨q,hq,div,q₃⟩ := second_prime k₃
      have rq := sk q hq div
      obtain ⟨s,ks⟩ := div
      have e : N=p*q*s := by rw [eq,ks,mul_assoc]
      have q₂ := hq.odd_of_ne_two (by intro h; rw [eq,ks,h,mul_left_comm] at odd; omega)
      rw [Nat.odd_iff] at q₂
      exact step (p*q) s e (by nlinarith [hp.two_le,hq.two_le])
        (by rw [Nat.mul_mod,p₃,q₃]) (.inr ⟨p,q,hp,hq,rfl⟩)
        (norm_pair hp hq p₂ q₂ p₃ q₃ rp rq)
        ⟨1,s,by simp,fun r hr dv => sk r hr (dv.trans (by rw [ks]; exact dvd_mul_left _ _))⟩
    · obtain ⟨p,hp,d',hd⟩ := Nat.exists_prime_and_dvd sq
      have e : N = (p*p)*(d'^2*b) := by rw [db,hd]; ring
      have p3 : p%3≠0 := by
        intro h
        rw [e,Nat.mul_mod, Nat.mul_mod p p 3,h] at three
        simp at three
      refine step (p*p) (d'^2*b) e (by nlinarith [hp.two_le]) ?_ (.inr ⟨p,p,hp,hp,rfl⟩)
        ⟨p,0,by push_cast; ring⟩ ⟨d',b,rfl,split⟩
      rcases (show p%3=1 ∨ p%3=2 by omega) with h|h <;> rw [Nat.mul_mod,h]

theorem shift_mod {a b d : ℤ} (h : a ≡ b [ZMOD d]) (m : ℤ) :
    m-a^3-3*a ≡ m-b^3-3*b [ZMOD d] :=
  ((h.pow 3).sub_left m).sub (h.mul_left 3)

-- Fix the local conditions once, leaving the auxiliary prime free.
theorem seed (m : ℤ) :
    ∃ v : ℤ, ∀ z : ℤ, z ≡ v [ZMOD 120] →
      (m-z^3-3*z) % 3 = 1 ∧
      ((m-z^3-3*z) % 5 = 1 ∨ (m-z^3-3*z) % 5 = 4) ∧
      (m % 2 = 0 → (m-z^3-3*z) % 8 = 4) ∧
      (m % 2 = 1 → (m-z^3-3*z) % 2 = 1) := by
  have five : ∃ w : ℤ, (m-w^3-3*w) % 5 = 1 ∨ (m-w^3-3*w) % 5 = 4 := by
    by_cases h : m%5 = 1 ∨ m%5 = 4
    · exact ⟨0, by simpa using h⟩
    by_cases k : m%5 = 2
    · exact ⟨-1,by norm_num; omega⟩
    exact ⟨1, by norm_num; omega⟩
  obtain ⟨w,hw⟩ := five
  let v := 40*(m-1)+96*w+105*(3*(m-4))
  refine ⟨v,?_⟩
  intro z hz
  have h₃ : z ≡ m-1 [ZMOD 3] := by unfold Int.ModEq v at *; omega
  have h₅ : z ≡ w [ZMOD 5] := by unfold Int.ModEq v at *; omega
  have h₈ : z ≡ 3*(m-4) [ZMOD 8] := by unfold Int.ModEq v at *; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have c : z^3 ≡ z [ZMOD 3] := by
      have b : z ≡ z%3 [ZMOD 3] := by simp [Int.ModEq]
      apply (b.pow 3).trans
      apply Int.ModEq.trans _ b.symm
      have : z%3 < 3 := by omega
      have : 0 ≤ z%3 := by omega
      interval_cases z%3 <;> decide
    unfold Int.ModEq at c h₃
    omega
  · have := shift_mod h₅ m
    unfold Int.ModEq at this
    omega
  · intro hm
    have h : 2 ∣ z := by unfold Int.ModEq at h₈; omega
    have h' : 8 ∣ z^3 := pow_dvd_pow_of_dvd h 3
    unfold Int.ModEq at h₈
    omega
  · intro hm
    have b : z ≡ z%2 [ZMOD 2] := by simp [Int.ModEq]
    have := shift_mod b m
    unfold Int.ModEq at this
    rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> rw [h] at this <;>
      norm_num at this <;> omega

theorem coprime_large {ℓ : ℕ} (prime : ℓ.Prime) (big : 5 < ℓ) :
    IsCoprime (ℓ : ℤ) 120 := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, prime.coprime_iff_not_dvd]
  change ¬ ℓ ∣ 120
  rw [show 120 = 2^3*3*5 by decide, prime.dvd_mul, prime.dvd_mul]
  rintro ((h|h)|h)
  · have := Nat.le_of_dvd (by decide : 0 < 2) (prime.dvd_of_dvd_pow h)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) h
    omega

-- Avoid the unique bad lift of a simple root, without changing the
-- residue at 2, 3 or 5.
theorem lift_aux {m u v : ℤ} {ℓ : ℕ} (prime : ℓ.Prime) (big : 5 < ℓ)
    (root : (ℓ : ℤ) ∣ m-u^3-3*u) (simple : ¬ (ℓ : ℤ) ∣ 3*u^2+3) :
    ∃ z h : ℤ, z ≡ v [ZMOD 120] ∧ m-z^3-3*z = (ℓ : ℤ)*h ∧ ¬ (ℓ : ℤ) ∣ h := by
  have co := coprime_large prime big
  obtain ⟨r,s,hrs⟩ := co
  let w := u + (v-u)*r*ℓ
  have wv : w ≡ v [ZMOD 120] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(v-u)*s,by unfold w; linear_combination -(v-u)*hrs⟩
  have wu : u ≡ w [ZMOD (ℓ : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨(v-u)*r,by unfold w; ring⟩
  obtain ⟨h,eh⟩ := (shift_mod wu m).dvd_iff.mp root
  by_cases dh : (ℓ : ℤ) ∣ h
  · let L := (ℓ : ℤ)
    let t := h - 120*(3*w^2+3) - L*(3*w*120^2+120^3*L)
    refine ⟨w+120*L,t, Int.ModEq.trans ?_ wv, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨-L,by ring⟩
    · unfold t L
      linear_combination eh
    · intro dt
      have d : L ∣ 120*(3*w^2+3) := by
        rw [show 120*(3*w^2+3) = h-t-L*(3*w*120^2+120^3*L) by unfold t; ring]
        exact dvd_sub (dvd_sub dh dt) (dvd_mul_right _ _)
      exact simple ((((wu.pow 2).mul_left 3).add_right 3).dvd_iff.mpr
        ((coprime_large prime big).dvd_of_dvd_mul_left d))
  · exact ⟨w,h,wv,eh,dh⟩

theorem divide_norm {a b h : ℤ}
    (h₃ : ((a^2+a*b+4*b^2)*h) % 3 = 1)
    (h₅ : ((a^2+a*b+4*b^2)*h) % 5 = 1 ∨ ((a^2+a*b+4*b^2)*h) % 5 = 4) :
    h % 3 = 1 ∧ (h % 5 = 1 ∨ h % 5 = 4) := by
  have t : ∀ x y z : ZMod 3, (x^2+x*y+4*y^2)*z=1 → z=1 := by decide
  have f : ∀ x y z : ZMod 5, (x^2+x*y+4*y^2)*z=1 ∨ (x^2+x*y+4*y^2)*z=4 →
      z=1 ∨ z=4 := by decide
  have e : (((a^2+a*b+4*b^2)*h : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mpr h₃
  have g : (((a^2+a*b+4*b^2)*h : ℤ) : ZMod 5) = ((1 : ℤ) : ZMod 5) ∨
      (((a^2+a*b+4*b^2)*h : ℤ) : ZMod 5) = ((4 : ℤ) : ZMod 5) :=
    h₅.imp (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (ZMod.intCast_eq_intCast_iff' _ _ _).mpr
  push_cast at e g
  constructor
  · apply (ZMod.intCast_eq_intCast_iff' h 1 3).mp
    simpa using t a b h e
  · rcases f a b h g with one|four
    · left
      apply (ZMod.intCast_eq_intCast_iff' h 1 5).mp
      simpa using one
    · right
      apply (ZMod.intCast_eq_intCast_iff' h 4 5).mp
      simpa using four

theorem co_prime {p : ℕ} (hp : p.Prime) {h : ℤ} (d : ¬ (p : ℤ) ∣ h) :
    IsCoprime (p : ℤ) h := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, hp.coprime_iff_not_dvd]
  exact mt Int.natCast_dvd.mpr d

theorem pick_factor (aux : H1) (m : ℤ) (big : 500 < |m|)
    (e₀ : m%9 ≠ 0) (e₄ : m%9 ≠ 4) (e₅ : m%9 ≠ 5)
    (pell : ¬ ∃ y : ℤ, m^2+4=5*y^2) (irr : ∀ t : ℤ, t^3+3*t ≠ m) :
    ∃ (q : ℕ) (w h : ℤ), 0 < q ∧ (q.Prime ∨ q=4) ∧
      (∃ a b : ℤ, (q : ℤ) = a^2+a*b+4*b^2 ∧ b%3 ≠ 0) ∧
      m-w^3-3*w = (q : ℤ)*h ∧ IsCoprime (q : ℤ) h ∧
      (m-w^3-3*w)%3=1 ∧ h%2=1 ∧ h%3=1 ∧ (h%5=1 ∨ h%5=4) := by
  obtain ⟨v,hv⟩ := seed m
  have chosen : ∃ (q : ℕ) (w h : ℤ), 0 < q ∧ (q.Prime ∨ q=4) ∧
      (∃ a b : ℤ, (q : ℤ) = a^2+a*b+4*b^2 ∧ b%3 ≠ 0) ∧
      m-w^3-3*w = (q : ℤ)*h ∧ IsCoprime (q : ℤ) h ∧ w ≡ v [ZMOD 120] ∧ h%2=1 := by
    rcases (show m%2=0 ∨ m%2=1 by omega) with even|odd
    · have four := (hv v (Int.ModEq.refl _)).2.2.1 even
      let h := (m-v^3-3*v)/4
      have cop : IsCoprime (↑(2 : ℕ) : ℤ) h :=
        co_prime Nat.prime_two (by unfold h; omega)
      exact ⟨4,v,h,by decide,.inr rfl,⟨0,1,by norm_num,by decide⟩,
        by unfold h; omega,by convert cop.pow_left (m:=2) using 1; norm_num,
        Int.ModEq.refl _,by unfold h; omega⟩
    · obtain ⟨q,hq,h5,rep,u,root,simple⟩ := aux m big odd e₀ e₄ e₅ pell irr
      obtain ⟨w,h,wv,eq,nd⟩ := lift_aux (v:=v) hq h5 root simple
      have parity := (hv w wv).2.2.2 odd
      rw [eq, Int.mul_emod] at parity
      have oq : (q : ℤ)%2 = 1 := by
        have := hq.odd_of_ne_two (by omega)
        rw [Nat.odd_iff] at this
        omega
      rw [oq,one_mul] at parity
      exact ⟨q,w,h,hq.pos,.inl hq,rep,eq,co_prime hq nd,wv,by omega⟩
  obtain ⟨q,w,h,pos,kind,rep,eq,cop,wv,odd⟩ := chosen
  obtain ⟨h₃,h₅,_⟩ := hv w wv
  refine ⟨q,w,h,pos,kind,rep,eq,cop,h₃,odd,?_⟩
  obtain ⟨a,b,r,_⟩ := rep
  rw [eq,r] at h₃ h₅
  exact divide_norm h₃ h₅

-- Rational root test for the original monic cubic, before substitution.
theorem no_fraction {m : ℤ} (irr : ∀ t : ℤ, t^3+3*t ≠ m)
    (x y : ℤ) (hy : y ≠ 0) (e : x^3+3*x*y^2=m*y^3) : False := by
  have hg := Int.gcd_pos_of_ne_zero_right x hy
  obtain ⟨u,v,co,hx,hv⟩ := Int.exists_gcd_one hg
  have eq : u^3+3*u*v^2=m*v^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 (show (↑(x.gcd y) : ℤ) ≠ 0 by omega))
    calc
      _ = (u*↑(x.gcd y))^3+3*(u*↑(x.gcd y))*(v*↑(x.gcd y))^2 := by ring
      _ = m*(v*↑(x.gcd y))^3 := by rw [← hx, ← hv, e]
      _ = _ := by ring
  have dvd : v ∣ u^3 := ⟨m*v^2-3*u*v,by linear_combination eq⟩
  have cop : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr co
  rcases Int.isUnit_iff.mp (cop.pow_left.symm.isUnit_of_dvd dvd) with h|h
  · rw [h] at eq
    exact irr u (by simpa using eq)
  · rw [h] at eq
    exact irr (-u) (by linear_combination -eq)

theorem sieved_cofactor (bv : H2) {m w q h : ℤ} (pos : 0 < q)
    (irr : ∀ t : ℤ, t^3+3*t ≠ m)
    (eq : m-w^3-3*w=q*h) (cop : IsCoprime q h)
    (odd : h%2=1) (three : h%3=1) (five : h%5=1 ∨ h%5=4) :
    ∃ (z : ℤ) (L : List ℕ), z ≡ w [ZMOD 3] ∧
      (∀ n ∈ L, (n.Prime ∨ ∃ p s : ℕ, p.Prime ∧ s.Prime ∧ n=p*s) ∧
        ∃ a b : ℤ, (n : ℤ) = a^2+a*b+4*b^2) ∧ m-z^3-3*z=q*(L.prod : ℤ) := by
  let A := 30^3*q^2
  let B := -3*w*30^2*q
  let C := 90*(w^2+1)
  have h2 : IsCoprime 2 h := co_prime Nat.prime_two (by omega)
  have h3 : IsCoprime 3 h := co_prime Nat.prime_three (by omega)
  have h5 : IsCoprime 5 h := co_prime (by decide : Nat.Prime 5) (by omega)
  have h6 : IsCoprime 6 h := by
    rw [show (6 : ℤ) = 2*3 by decide]
    exact h2.mul_left h3
  have h30 : IsCoprime 30 h := by
    rw [show (30 : ℤ) = 6*5 by decide]
    exact h6.mul_left h5
  have good : IsCoprime (6*A) h := h6.mul_left (h30.pow_left.mul_left cop.pow_left)
  have iden (x y : ℤ) :
      m*y^3 - (w*y-30*q*x)^3 - 3*(w*y-30*q*x)*y^2 =
        q*(A*x^3+B*x^2*y+C*x*y^2+h*y^3) := by
    unfold A B C
    linear_combination y^3*eq
  have no (x y : ℤ) (hy : y ≠ 0) :
      A*x^3+B*x^2*y+C*x*y^2+h*y^3 ≠ 0 := by
    intro zero
    have e := iden x y
    rw [zero,mul_zero] at e
    exact no_fraction irr (w*y-30*q*x) y hy (by linarith)
  have inc : B^2 < 3*A*C := by
    have diff : 3*A*C-B^2=7290000*q^2 := by unfold A B C; ring
    exact sub_pos.mp (by rw [diff]; positivity)
  obtain ⟨x,p,value,fac⟩ := bv A B C h (by unfold A; positivity) inc good
    ⟨30^2*q^2,by unfold A; ring⟩ ⟨-3*w*30*q,by unfold B; ring⟩
    ⟨3*(w^2+1),by unfold C; ring⟩ (by omega) no
  have congr : h ≡ (p : ℤ) [ZMOD 30] := by
    rw [Int.modEq_iff_dvd, ← value]
    refine ⟨30^2*q^2*x^3-3*w*30*q*x^2+3*(w^2+1)*x,?_⟩
    unfold A B C
    ring
  unfold Int.ModEq at congr
  obtain ⟨L,prod,pack⟩ := package (N:=p) (by omega) (by omega) fac
  refine ⟨w-30*q*x,L,?_,pack,?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨10*q*x,by ring⟩
  · simpa only [one_pow,mul_one,value,prod] using iden x 1

theorem main : H1 → H2 → OMA.R_mo_185469_R1_H2_R1.H2 := by
  intro aux bv m big e₀ e₄ e₅ pell irr
  obtain ⟨q,w,h,pos,kind,rep,eq,cop,hw,odd,three,five⟩ :=
    pick_factor aux m big e₀ e₄ e₅ pell irr
  obtain ⟨z,L,zw,pack,prod⟩ :=
    sieved_cofactor bv (by exact_mod_cast pos) irr eq cop odd three five
  let t := (z+1)/3
  let s := z-3*t
  have sz : s ≡ z [ZMOD 3] := by unfold Int.ModEq s; omega
  have valid := shift_mod (sz.trans zw) m
  unfold Int.ModEq at valid
  refine ⟨t,s,q::L,⟨by unfold s t; omega,by unfold s t; omega,valid.trans hw⟩,?_,?_,q,by simp,rep⟩
  · intro n hn
    rcases List.mem_cons.mp hn with rfl | mem
    · obtain ⟨a,b,ab,_⟩ := rep
      refine ⟨?_,a,b,ab⟩
      rcases kind with hq|hq
      · exact Or.inl hq
      · exact Or.inr ⟨2,2,Nat.prime_two,Nat.prime_two,hq⟩
    · exact pack _ mem
  · rw [show 3*t+s=z by unfold s; ring]
    simpa using prod

end OMA.R_mo_185469_R1_H2_R1_H2_R1
