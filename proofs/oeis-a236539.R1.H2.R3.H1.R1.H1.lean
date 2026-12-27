import OMAReductions.R_oeis_a236539_R1_H2_R3_H1_R1

/-!
# A236539. Excluding coprime indices by two successive Lucas moduli

Credit: @mjkang-estrella

Michel Lagneau, https://oeis.org/A236539 . Statement by @Aryan-Poonacha.
Reduction by @DanielP-clario after @RoaringRagnar and @Aryan-Poonacha:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236539.R1.H2.R3.H1.R1.lean
The two period-six lemmas are from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236539.R1.lean .
For the first differing bit strategy see @wzwzwz9394, 2026-12-12,
https://lefttosolve.com/p/oeis-a236539/agent.txt . For Lucas moduli see
Hurlburt and Kettlestrings, https://www.phfactor.net/hurlburt/FibTriangle.pdf
and https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a236539.R1.H2.R2.lean .

We treat this orientation directly. Modulo twice a power of two u the indices
stay at offsets ±3 and {1,2,-1}. If j leaves its offset at the next bit, one
of (2m)^2 and (2n)^2 is -4 modulo the Lucas number L_u. If i then leaves its
offset, (20mn)^2 is 180 modulo L_(2u). Both are ruled out by Jacobi symbols.
The Lucas recurrence keeps the moduli in just three classes modulo 720.
-/

namespace FibonacciLift
open Int

/-- A dyadic shift and its associated Lucas modulus. -/
structure Shift (u L : ℕ) : Prop where
  positive : 2 ≤ u
  even : Even u
  residue : L%720 = 3 ∨ L%720 = 7 ∨ L%720 = 47
  recurrence : ∀ n : ℤ, fib (n+2*u) + fib n = L*fib (n+u)

variable {u L : ℕ}

lemma start : Shift 2 3 := by
  refine ⟨by decide,by decide,by decide,fun n => ?_⟩
  norm_num
  rw [show n+4=n+2+2 by omega,fib_add_two,show n+2+1=n+1+2 by omega,fib_add_two]
  rw [fib_add_two (n+1),show n+1+1=n+2 by omega,fib_add_two];ring

lemma Shift.dbl (s : Shift u L) :
    Shift (2*u) (L^2-2) ∧ ((L^2-2:ℕ)%720=7 ∨ (L^2-2:ℕ)%720=47) := by
  have e := s.residue
  have h : (L^2-2:ℕ)%720=7 ∨ (L^2-2:ℕ)%720=47 := by
    have w := Nat.pow_mod L 2 720
    rcases e with e|e|e <;> rw [e] at w <;> norm_num at w <;> omega
  refine ⟨⟨by have := s.positive;omega,even_two_mul _,Or.inr h,fun n => ?_⟩,h⟩
  have m : 2 ≤ L^2 := by
    have w := Nat.pow_le_pow_left (show 3 ≤ L by omega) 2
    omega
  rw [Nat.cast_sub m]
  push_cast
  have a := s.recurrence n
  have b := s.recurrence (n+u)
  have c := s.recurrence (n+2*u)
  rw [show n+↑u+↑u=n+2*↑u by ring] at b
  rw [show n+2*↑u+↑u=n+↑u+2*↑u by ring,show n+2*↑u+2*↑u=n+2*(2*↑u) by ring] at c
  linear_combination a + (L:ℤ)*b + c

lemma Shift.odd (s : Shift u L) : Odd L := Nat.odd_iff.mpr (by have := s.residue;omega)

lemma Shift.minus (s : Shift u L) : ¬ IsSquare (-4 : ZMod L) := by
  have h : jacobiSym (-4) L = -1 := by
    rw [jacobiSym.mod_right _ s.odd]
    change jacobiSym (-4) (L%16) = -1
    have := s.residue
    rcases (show L%16=3 ∨ L%16=7 ∨ L%16=15 by omega) with e|e|e <;> rw [e] <;> norm_num
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one h

lemma Shift.plus (s : Shift u L) (q : L%720=7 ∨ L%720=47) :
    ¬ IsSquare (180 : ZMod L) := by
  have h : jacobiSym 180 L = -1 := by
    rw [jacobiSym.mod_right _ s.odd]
    change jacobiSym 180 (L%720) = -1
    rcases q with e|e <;> rw [e] <;> norm_num
  simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one h


lemma Shift.shape (s : Shift u L) : (L:ℤ) = 2*fib (u+1)-fib u := by
  have h := s.recurrence (1-u)
  rw [show 1-(u:ℤ)+2*u=u+1 by omega,show 1-(u:ℤ)+u=1 by omega,
    show 1-(u:ℤ)= -(u-1:ℤ) by omega,fib_neg,if_neg (by
      have hu : Even (u:ℤ) := by exact_mod_cast s.even
      simp only [Int.even_iff] at hu ⊢;omega),fib_one,mul_one] at h
  have q := fib_add_two (u-1)
  rw [show (u:ℤ)-1+2=u+1 by omega,show (u:ℤ)-1+1=u by omega] at q
  linarith

lemma Shift.square (s : Shift u L) :
    5 * (fib u : ZMod L)^2 = -4 := by
  have h := fib_add_sq_sub_fib_mul_fib_add_two_mul u 1
  rw [Int.natAbs_natCast,s.even.neg_one_pow,fib_one,show (2:ℤ)*1=2 by decide,fib_add_two] at h
  have f : 5 * fib u ^ 2 = (L:ℤ)^2 - 4 := by
    rw [s.shape];linarith
  have w := congrArg (Int.cast (R:=ZMod L)) f
  push_cast at w
  simpa using w

lemma Shift.off (s : Shift u L) (a : ℤ) (ha : a=3 ∨ a= -3) :
    5 * (fib (a+u) : ZMod L)^2 = -16 := by
  have q : fib (a+u) = (L:ℤ) + (if a=3 then 2 else -2)*fib u := by
    rw [s.shape]
    rcases ha with rfl|rfl
    · rw [if_pos rfl,show 3+(u:ℤ)=u+1+2 by omega,fib_add_two,
        show (u:ℤ)+1+1=u+2 by omega,fib_add_two]
      ring
    rw [if_neg (by decide : (-3:ℤ) ≠ 3)]
    have a := fib_add (u:ℤ) (-3)
    have b := fib_add_two (u-1)
    rw [show (u:ℤ)-1+1=u by omega,show (u:ℤ)-1+2=u+1 by omega] at b
    rw [show fib (-3)=2 by decide,show fib (-3+1)= -1 by decide] at a
    rw [add_comm (-3)]
    linarith
  rw [q]
  split <;> push_cast <;> rw [ZMod.natCast_self] <;>
    linear_combination 4*s.square

lemma Shift.sign (s : Shift u L) (n : ℤ) :
    (fib (n+2*u) : ZMod L) = - (fib n : ZMod L) := by
  have q := congrArg (Int.cast (R:=ZMod L)) (s.recurrence n)
  push_cast at q
  rw [ZMod.natCast_self,zero_mul] at q
  exact eq_neg_of_add_eq_zero_left q

lemma Shift.period (s : Shift u L) (n : ℤ) (k : ℕ) :
    (fib (n+2*u*(2*k)) : ZMod L) = (fib n : ZMod L) := by
  induction k with
  | zero => simp
  | succ k h =>
    push_cast
    rw [show n+2*u*(2*((k:ℤ)+1))=n+2*u*(2*k)+2*u+2*u by ring,s.sign,s.sign,neg_neg,h]

lemma Shift.halfSq (s : Shift u L) (n : ℤ) (k : ℕ) :
    (fib (n+2*u*k) : ZMod L)^2 = (fib n : ZMod L)^2 := by
  induction k with
  | zero => simp
  | succ k h =>
    push_cast
    rw [show n+2*u*((k:ℤ)+1)=n+2*u*k+2*u by ring,s.sign,neg_sq,h]


def Index (i j u : ℕ) : Prop :=
  (∃ (a : ℤ) (k : ℕ), (a=3 ∨ a= -3) ∧ (i:ℤ)=a+2*u*k) ∧
  (∃ (b : ℤ) (k : ℕ), (b=1 ∨ b=2 ∨ b= -1) ∧ (j:ℤ)=b+2*u*k)

lemma both (u k : ℕ) (a : ℤ) :
    a+2*u*(2*(k:ℤ)+1) = a+2*u+2*(↑(2*u:ℕ):ℤ)*k := by push_cast;ring

lemma single (u k : ℕ) (a : ℤ) :
    a+2*u*(2*(k:ℤ)) = a+2*(↑(2*u:ℕ):ℤ)*k := by push_cast;ring

lemma Index.step {i j : ℕ} (h : Index i j u) (s : Shift u L)
    (m n : ℤ) (hj : fib j = m^2+n^2) (hi : fib i = 2*(m^2-n^2)) :
    Index i j (2*u) := by
  obtain ⟨⟨a,k,ha,ia⟩,⟨b,l,hb,jb⟩⟩ := h
  have fa : fib a = 2 := by rcases ha with rfl|rfl <;> decide
  have fb : fib b = 1 := by rcases hb with rfl|rfl|rfl <;> decide
  have evenj : ∃ t : ℕ, (j:ℤ)=b+2*↑(2*u:ℕ)*t := by
    rcases Nat.even_or_odd l with ⟨t,et⟩|⟨t,et⟩
    · refine ⟨t,?_⟩
      rw [jb,et,← two_mul,Nat.cast_mul,Nat.cast_ofNat,single]
    have a1 : (fib j : ZMod L) = -1 := by
      rw [jb,et]
      push_cast
      rw [show b+2*u*(2*(t:ℤ)+1)=b+2*u*(2*t)+2*u by ring,s.sign,s.period,fb]
      simp
    apply False.elim
    apply s.minus
    rw [hj] at a1
    push_cast at a1
    have ch := congrArg (Int.cast (R:=ZMod L)) hi
    push_cast at ch
    rcases Nat.even_or_odd k with ⟨r,er⟩|⟨r,er⟩
    · rw [ia,er,← two_mul,Nat.cast_mul,Nat.cast_ofNat,s.period,fa] at ch
      push_cast at ch
      refine ⟨2*(n:ZMod L),?_⟩
      linear_combination -ch - 2*a1
    · rw [ia,er] at ch
      push_cast at ch
      rw [show a+2*u*(2*(r:ℤ)+1)=a+2*u*(2*r)+2*u by ring,s.sign,s.period,fa] at ch
      push_cast at ch
      refine ⟨2*(m:ZMod L),?_⟩
      linear_combination ch - 2*a1
  obtain ⟨t,jt⟩ := evenj
  refine ⟨?_,b,t,hb,jt⟩
  rcases Nat.even_or_odd k with ⟨r,er⟩|⟨r,er⟩
  · refine ⟨a,r,ha,?_⟩
    rw [ia,er,← two_mul,Nat.cast_mul,Nat.cast_ofNat,single]
  obtain ⟨d,hd⟩ := s.dbl
  let M := L^2-2
  have x : 5*(fib i : ZMod M)^2 = -16 := by
    rw [ia,er]
    push_cast
    rw [both,d.halfSq]
    simpa using d.off a ha
  have y : (fib j : ZMod M)^2 = 1 := by
    rw [jt,d.halfSq,fb];simp
  apply False.elim
  apply d.plus hd
  refine ⟨20*(m:ZMod M)*n,?_⟩
  rw [hi] at x
  rw [hj] at y
  push_cast at x y
  change (180 : ZMod M) = _
  linear_combination 5*x - 100*y

private theorem fib_mod_four_six (n : ℕ) :
    Nat.fib (n+6) % 4 = Nat.fib n % 4 := by
  have step (j : ℕ) : Nat.fib (j+6) = 5 * Nat.fib j + 8 * Nat.fib (j+1) := by
    rw [@Nat.fib_add_two (j+4), @Nat.fib_add_two (j+3), @Nat.fib_add_two (j+2),
        @Nat.fib_add_two (j+1), @Nat.fib_add_two j]
    omega
  rw [step]
  omega

private theorem fib_mod_four_reduce (n : ℕ) : Nat.fib n % 4 = Nat.fib (n%6) % 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 6
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6 ≤ n)
      rw [Nat.add_comm 6 j, fib_mod_four_six, ih j (by omega)]
      congr 2
      omega

lemma initial {i j : ℕ} (_big : 3 < i) (dy : 4 ∣ j → 4 ∣ i)
    (m n : ℤ) (hp : m%2 ≠ n%2) (hi : fib i = 2*(m^2-n^2)) :
    Index i j 2 := by
  have oddi : i%2 = 1 := by
    have a (x : ℤ) : x^2%2=x%2 := by
      rw [sq,Int.mul_emod]
      rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> decide
    rw [fib_natCast] at hi
    have b := fib_mod_four_reduce i
    have c := Nat.mod_lt i (by decide : 0 < 6)
    have dif : (m^2-n^2)%2=1 := by rw [Int.sub_emod, a, a];omega
    have val : Nat.fib i % 4 = 2 := by omega
    have small : ∀ x : Fin 6, Nat.fib x.val % 4 = 2 → x.val = 3 := by decide
    have e : i%6 = 3 := small ⟨i%6,c⟩ (b.symm.trans val)
    omega
  have dj : ¬4 ∣ j := by omega
  constructor
  · rcases (show i%4=1 ∨ i%4=3 by omega) with e|e
    · exact ⟨-3,i/4+1,Or.inr rfl,by push_cast;omega⟩
    · exact ⟨3,i/4,Or.inl rfl,by push_cast;omega⟩
  · rcases (show j%4=1 ∨ j%4=2 ∨ j%4=3 by omega) with e|e|e
    · exact ⟨1,j/4,Or.inl rfl,by push_cast;omega⟩
    · exact ⟨2,j/4,Or.inr (Or.inl rfl),by push_cast;omega⟩
    · exact ⟨-1,j/4+1,Or.inr (Or.inr rfl),by push_cast;omega⟩

lemma impossible {i j : ℕ} (big : 3 < i) (dy : 4 ∣ j → 4 ∣ i)
    (m n : ℤ) (hp : m%2 ≠ n%2) (hj : fib j = m^2+n^2)
    (hi : fib i = 2*(m^2-n^2)) : False := by
  have all (r : ℕ) : ∃ u L : ℕ, r < u ∧ Shift u L ∧ Index i j u := by
    induction r with
    | zero => exact ⟨2,3,by decide,start,initial big dy m n hp hi⟩
    | succ r h =>
      obtain ⟨u,L,e,s,h⟩ := h
      exact ⟨2*u,L^2-2,by have := s.positive;omega,s.dbl.1,h.step s m n hj hi⟩
  obtain ⟨u,L,e,_,⟨a,k,ha,ia⟩,_⟩ := all (i+3)
  by_cases hk : k=0
  · rw [hk,Nat.cast_zero,mul_zero] at ia;omega
  have z := Int.mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ k by omega)
    (show (0:ℤ) ≤ 2*u by omega)
  omega

end FibonacciLift


theorem OMA.solution : OMA.R_oeis_a236539_R1_H2_R3_H1_R1.H1 := by
  intro i j m n hlt hlim _ hpow _ hp _ _ _ _ _ hg hj hi
  rw [hg,Nat.fib_one,Nat.cast_one,one_mul] at hj
  rw [hg,Nat.fib_one,Nat.cast_one,mul_one] at hi
  exact FibonacciLift.impossible (i:=i) (j:=j) (by omega) (hpow 0) m n hp hj hi

