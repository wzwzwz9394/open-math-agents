import OMAStatements.S_oeis_a245688
import Mathlib

-- Reduction oeis-a245688.R1 of OEIS A245688
-- Credit: @kumagi
-- Source: https://oeis.org/A245688
-- Source: https://github.com/PythonProgrammer77/open-math-agents/blob/9ced6b97802b075ce1418a30049b74299b5e9481/research/oeis-a245688/FibonacciNorm.lean
-- Credit: @PythonProgrammer77 for the Fibonacci coordinate identities and pair classification.

/-!
The two large Fibonacci factors need not be prime. We use a divisibility
test for peeling their canonical representations off n+i simultaneously.
The first group of lemmas through five_norm adapts FibonacciNorm.lean,
expanding its auxiliary definitions. The simultaneous divisibility
argument below works even when the two norms share factors.
For middle factor 5 a separate argument handles the small coordinates.
The residual odd-index branch requires primes of opposite signs in
one and the same factor. In particular, two odd prime powers (each
optionally doubled) cannot give such an obstruction.
-/

namespace OMA.R_oeis_a245688_R1
open OMA.S_oeis_a245688

theorem F2 (n : ℕ) : (Nat.fib (n+2) : ℤ)=(Nat.fib n : ℤ)+(Nat.fib (n+1) : ℤ) := by simp [Nat.fib_add_two]
theorem L2 (n : ℕ) : (lucas (n+2) : ℤ)=(lucas n : ℤ)+(lucas (n+1) : ℤ) := by simp [lucas,add_comm]

theorem lucas_fib (n : ℕ) : (lucas n : ℤ)=2*(Nat.fib (n+1) : ℤ)-(Nat.fib n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [L2,h0,h1,show n+2+1=(n+1)+2 by omega,F2 (n+1),F2 n]; ring

theorem cross_small (m d : ℕ) : ((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)-(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))=
    (-1:ℤ)^m*(Nat.fib d : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have neg : ((Nat.fib ((m+1)+1) : ℤ)*(Nat.fib (m+1+d) : ℤ)-(Nat.fib (m+1) : ℤ)*
        (Nat.fib ((m+1+d)+1) : ℤ)) = -((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)-(Nat.fib m : ℤ)*
        (Nat.fib ((m+d)+1) : ℤ)) := by
      simp only [show m+1+d=(m+d)+1 by omega,F2]
      ring
    rw [neg,ih,pow_succ]; ring

theorem twist_small (m d : ℕ) : (2*((Nat.fib m : ℤ)*(Nat.fib (m+d) : ℤ)-(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+
    ((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ)))=-(-1:ℤ)^m*(lucas d : ℤ) := by
  induction m with
  | zero => simp [lucas_fib]; ring
  | succ m ih =>
    have neg : (2*((Nat.fib (m+1) : ℤ)*(Nat.fib (m+1+d) : ℤ)-(Nat.fib ((m+1)+1) : ℤ)*(Nat.fib ((m+1+d)+1) : ℤ))+
        ((Nat.fib ((m+1)+1) : ℤ)*(Nat.fib (m+1+d) : ℤ)+(Nat.fib (m+1) : ℤ)*
        (Nat.fib ((m+1+d)+1) : ℤ))) = -(2*((Nat.fib m : ℤ)*(Nat.fib (m+d) : ℤ)-(Nat.fib (m+1) : ℤ)*
        (Nat.fib ((m+d)+1) : ℤ))+((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib m : ℤ)*
        (Nat.fib ((m+d)+1) : ℤ))) := by
      simp only [show m+1+d=(m+d)+1 by omega,F2]
      ring
    rw [neg,ih,pow_succ]; ring

theorem dot_large (m n : ℕ) : ((Nat.fib m : ℤ)*(Nat.fib n : ℤ)+(Nat.fib (m+1) : ℤ)*(Nat.fib (n+1) : ℤ))=
    (Nat.fib (m+n+1) : ℤ) := by
  have ht := Nat.fib_add m n
  rw [show m+n+1=m+(n+1) by omega]
  norm_cast
  simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm] using ht.symm

theorem twist_large (m n : ℕ) : 2*((Nat.fib (m+1) : ℤ)*(Nat.fib n : ℤ)+(Nat.fib m : ℤ)*(Nat.fib (n+1) : ℤ))-
    ((Nat.fib m : ℤ)*(Nat.fib n : ℤ)-(Nat.fib (m+1) : ℤ)*(Nat.fib (n+1) : ℤ))=(lucas (m+n+1) : ℤ) := by
  rw [lucas_fib,← dot_large m n,
    show m+n+1+1=(m+1)+n+1 by omega,← dot_large (m+1) n]
  simp only [F2]
  ring

private theorem Lpos (n : ℕ) : 0<(lucas n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h0 h1 => rw [L2]; omega

private theorem Fnonneg (n : ℕ) : 0≤(Nat.fib n : ℤ) := by simp

theorem addL (r d : ℕ) : (lucas (r+d+1) : ℤ)=(Nat.fib r : ℤ)*(lucas d : ℤ)+(Nat.fib (r+1) : ℤ)*
    (lucas (d+1) : ℤ) := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => rw [show 1+d+1=d+2 by omega,L2]; simp
  | more r h0 h1 =>
    rw [show r+2+d+1=(r+d+1)+2 by omega,L2,h0,show r+d+1+1=r+1+d+1 by omega,h1,
      show r+2+1=(r+1)+2 by omega,F2 (r+1),F2 r]
    ring

theorem coordinate_bound {a b B : ℤ} (minB : 13≤B) (small : a^2+b^2<B) :
    |a+2*b|≤B-6 := by
  by_contra! high
  have pos : 0≤B-5 := by omega
  have le : B-5 ≤ |a+2*b| := by omega
  have sq := mul_self_le_mul_self pos le
  have sqabs : |a+2*b| * |a+2*b|=(a+2*b)^2 := by rw [←sq_abs (a+2*b)]; ring
  rw [sqabs] at sq
  nlinarith [sq_nonneg (2*a-b),mul_nonneg (show 0≤B-13 by omega) (show 0≤B-2 by omega),
    show a^2+b^2+1≤B by omega]

theorem dominant {c v S T B e : ℤ} (td : 1≤T) (sb : B*T≤S) (big : 6≤B)
    (vb : |v|≤B-6) (unit : |e|≤5) (eq : c*S+v*T=e) : c=0 := by
  by_contra nonzero
  have cpos : 1≤ |c| := by have := abs_pos.mpr nonzero; omega
  have spos : 0≤S := le_trans (mul_nonneg (by omega) (by omega)) sb
  have high : S ≤ |c*S| := by rw [abs_mul,abs_of_nonneg spos]; nlinarith [mul_nonneg (show 0≤ |c| - 1 by omega) spos]
  have bound : |c*S| ≤ |e| + |v| * T := by
    rw [show c*S=e+(-(v*T)) by linarith]
    simpa [abs_mul,abs_of_nonneg (show 0≤T by omega)] using abs_add_le e (-(v*T))
  nlinarith [mul_le_mul_of_nonneg_right vb (show 0≤T by omega)]

theorem Lbound (m d : ℕ) (dp : 0<d) : (Nat.fib (2*m+1) : ℤ)*(lucas d : ℤ) ≤ (lucas (m+(m+d)+1) : ℤ) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt dp)
  rw [show m+(m+(t+1))+1=2*m+(t+1)+1 by omega,addL]
  have mon : (lucas (t+1) : ℤ)≤(lucas (t+1+1) : ℤ) := by rw [L2]; have:=Lpos t; omega
  nlinarith [mul_le_mul_of_nonneg_left mon (Fnonneg (2*m+1)),mul_nonneg (Fnonneg (2*m)) (Lpos (t+1)).le]

/-- If the two larger factors use their canonical Gaussian factors, and their
orientations agree, a unit imaginary coordinate forces the remaining norm to
be five and the larger indices to differ by two. -/
theorem same_pair {m d : ℕ} {a b e : ℤ} (dp : 0<d) (minB : 13≤(Nat.fib (2*m+1) : ℤ))
    (small : a^2+b^2<(Nat.fib (2*m+1) : ℤ)) (unit : |e|=1)
    (coord : a*((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+b*((Nat.fib m : ℤ)*
        (Nat.fib (m+d) : ℤ)-(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))=e) :
    a^2+b^2=5 ∧ d=1 := by
  let sg:= -(-1:ℤ)^m
  have one : |sg|=1 := by simp [sg,abs_pow]
  have lo := twist_small m d
  change 2*((Nat.fib m : ℤ)*(Nat.fib (m+d) : ℤ)-(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+((Nat.fib (m+1) : ℤ)*
      (Nat.fib (m+d) : ℤ)+(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))=sg*(lucas d : ℤ) at lo
  have hi := twist_large m (m+d)
  have eq : (2*a-b)*(lucas (m+(m+d)+1) : ℤ)+((a+2*b)*sg)*(lucas d : ℤ)=5*e := by
    linear_combination 5*coord-(2*a-b)*hi-(a+2*b)*lo
  have absent := dominant (show 1≤(lucas d : ℤ) by have:=Lpos d; omega) (Lbound m d dp) (by omega : 6≤(Nat.fib (2*m+1) : ℤ))
    (show |(a+2*b)*sg|≤(Nat.fib (2*m+1) : ℤ)-6 by rw [abs_mul,one,mul_one]; exact coordinate_bound minB small)
    (show |5*e|≤5 by rw [abs_mul,unit]; decide) eq
  have e1 : a*(sg*(lucas d : ℤ))=e := by rw [←lo]; linear_combination coord+((Nat.fib m : ℤ)*(Nat.fib (m+d) : ℤ)-
      (Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))*absent
  have abse := congrArg abs e1
  simp only [abs_mul,one,one_mul,abs_of_pos (Lpos d),unit] at abse
  have ap : 0< |a| := by by_contra! h; have zz : |a|=0 := le_antisymm h (abs_nonneg _); rw [zz,zero_mul] at abse; omega
  have ld := Lpos d
  have la : (lucas d : ℤ)=1 := by nlinarith [mul_nonneg (show 0≤ |a| - 1 by omega) ld.le]
  rw [la,mul_one] at abse
  have di : d=1 := by
    by_contra! no
    obtain ⟨t,ht⟩ : ∃ t:ℕ, d=t+2 := ⟨d-2,by omega⟩
    rw [ht,L2] at la; have:=Lpos t; have:=Lpos (t+1); omega
  refine ⟨?_,di⟩
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at abse
    have bb : b=2 := by omega
    norm_num [abse,bb]
  · rw [abs_of_nonpos h] at abse
    have aa : a= -1 := by omega
    have bb : b= -2 := by omega
    norm_num [aa,bb]

theorem opposite_pair {m d : ℕ} {a b e : ℤ} (dp : 0<d)
    (minB : 13≤(Nat.fib (2*m+1) : ℤ)) (lower : 1<a^2+b^2) (small : a^2+b^2<(Nat.fib (2*m+1) : ℤ))
    (unit : |e|=1) (coord : b*((Nat.fib m : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+
        a*((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)-(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))=e) : False := by
  let sg:=(-1:ℤ)^m
  have one : |sg|=1 := by simp [sg,abs_pow]
  have dp' : 1≤(Nat.fib d : ℤ) := by
    have := Nat.fib_pos.mpr dp
    change 1≤(Nat.fib d : ℤ)
    omega
  have bound : (Nat.fib (2*m+1) : ℤ)*(Nat.fib d : ℤ) ≤ (Nat.fib (m+(m+d)+1) : ℤ) := by
    rw [show m+(m+d)+1=2*m+d+1 by omega,← dot_large]
    have mono : (Nat.fib d : ℤ) ≤ (Nat.fib (d+1) : ℤ) := by exact_mod_cast Nat.fib_le_fib_succ (n:=d)
    nlinarith [mul_nonneg (Fnonneg (2*m)) (Fnonneg d),mul_le_mul_of_nonneg_left mono (Fnonneg (2*m+1))]
  have ab : |a| ≤ (Nat.fib (2*m+1) : ℤ)-6 := by
    have t := coordinate_bound (a:=a) (b:=0) minB (by nlinarith [sq_nonneg b])
    simpa using t
  rw [dot_large,cross_small] at coord
  have eq : b*(Nat.fib (m+(m+d)+1) : ℤ)+(a*sg)*(Nat.fib d : ℤ)=e := by simpa [sg,mul_assoc] using coord
  have zero := dominant dp' bound (by omega : 6≤(Nat.fib (2*m+1) : ℤ))
    (show |a*sg|≤(Nat.fib (2*m+1) : ℤ)-6 by rw [abs_mul,one,mul_one]; exact ab) (by omega : |e|≤5) eq
  rw [zero,zero_mul,zero_add] at eq
  have ah := congrArg abs eq
  simp only [abs_mul,one,mul_one,abs_of_nonneg (Fnonneg d),unit] at ah
  have le := mul_le_mul_of_nonneg_left dp' (abs_nonneg a)
  rw [mul_one] at le
  rw [zero] at lower
  rcases le_total 0 a with h|h
  · rw [abs_of_nonneg h] at ah le
    have lim : a≤1 := by omega
    interval_cases a <;> norm_num at lower
  · rw [abs_of_nonpos h] at ah le
    have lim : -1≤a := by omega
    interval_cases a <;> norm_num at lower

theorem pair_norm (m n : ℕ) : (Nat.fib (2*m+1) : ℤ)*(Nat.fib (2*n+1) : ℤ)=((Nat.fib m : ℤ)*(Nat.fib n : ℤ)-
    (Nat.fib (m+1) : ℤ)*(Nat.fib (n+1) : ℤ)) ^ 2+((Nat.fib (m+1) : ℤ)*(Nat.fib n : ℤ)+(Nat.fib m : ℤ)*
    (Nat.fib (n+1) : ℤ)) ^ 2 := by
  rw [show 2*m+1=m+m+1 by omega,show 2*n+1=n+n+1 by omega,←dot_large m m,←dot_large n n]
  ring

theorem five_norm (m d : ℕ) : 5*((Nat.fib (2*m+1) : ℤ)*(Nat.fib (2*(m+d)+1) : ℤ))=
    (lucas (m+(m+d)+1) : ℤ)^2+(lucas d : ℤ)^2 := by
  calc
    _ = (2*((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))-((Nat.fib m : ℤ)*
        (Nat.fib (m+d) : ℤ)-(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ)))^2+((2*((Nat.fib m : ℤ)*(Nat.fib (m+d) : ℤ)-
        (Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib m : ℤ)*
        (Nat.fib ((m+d)+1) : ℤ))))^2 := by
      rw [pair_norm]; ring
    _ = _ := by
      rw [twist_large,twist_small,mul_pow,neg_sq,←pow_mul,Nat.mul_comm m 2,pow_mul]
      norm_num

-- Simultaneously peel off both oriented factors by an integral identity.
theorem coordinates {A B C n a b c f : ℤ} (prod : n^2+1=A*B*C)
    (hb : a^2+b^2=B) (hc : c^2+f^2=C)
    (h₁ : B ∣ n*a+b) (h₂ : C ∣ n*c+f) :
    ∃ u v : ℤ, u^2+v^2=A ∧ u*(b*c+a*f)+v*(a*c-b*f)=1 := by
  let X := a*c-b*f
  let Y := b*c+a*f
  let D := B*C
  have hn : n^2+1=A*D := by rw [prod, mul_assoc]
  have hd : D ∣ n^2+1 := ⟨A, by rw [hn, mul_comm]⟩
  have nz : D ≠ 0 := by
    intro h
    rw [h, mul_zero] at hn
    nlinarith [sq_nonneg n]
  have norm : X^2+Y^2=D := by unfold X Y D; rw [← hb, ← hc]; ring
  have hv : D ∣ X-n*Y := by
    rw [show X-n*Y = (n^2+1)*a*c-(n*a+b)*(n*c+f) by unfold X Y; ring]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd a) c) (mul_dvd_mul h₁ h₂)
  have hu : D ∣ n*X+Y := by
    rw [show n*X+Y = n*(X-n*Y)+(n^2+1)*Y by ring]
    exact dvd_add (dvd_mul_of_dvd_right hv n) (dvd_mul_of_dvd_left hd Y)
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  refine ⟨u, v, ?_, ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    calc
      D^2*(u^2+v^2) = (D*u)^2+(D*v)^2 := by ring
      _ = (n^2+1)*(X^2+Y^2) := by rw [← hu, ← hv]; ring
      _ = D^2*A := by rw [norm, hn]; ring
  · change u*Y+v*X=1
    apply mul_left_cancel₀ nz
    calc
      D*(u*Y+v*X) = (D*u)*Y+(D*v)*X := by ring
      _ = X^2+Y^2 := by rw [← hu, ← hv]; ring
      _ = D*1 := by rw [norm, mul_one]

theorem half_norm (m : ℕ) : (Nat.fib m : ℤ)^2+(Nat.fib (m+1) : ℤ)^2=(Nat.fib (2*m+1) : ℤ) := by
  simpa only [sq, two_mul] using dot_large m m

-- For middle factor 5 the coordinate classification has a short direct proof.
theorem tiny_pair {c f u v : ℤ} (lb : 2≤c) (inc : c≤f) (ub : f≤2*c)
    (lo : 1<u^2+v^2) (sm : u^2+v^2<5)
    (h : u*(2*c+f)+v*(c-2*f)=1 ∨ v*(c+2*f)+u*(2*c-f)=1) : False := by
  have hu : -2≤u ∧ u≤2 := by constructor <;> nlinarith [sq_nonneg v]
  have hv : -2≤v ∧ v≤2 := by constructor <;> nlinarith [sq_nonneg u]
  obtain ⟨_,_⟩ := hu
  obtain ⟨_,_⟩ := hv
  interval_cases u <;> interval_cases v <;> norm_num at * <;> omega

theorem small_middle {m d : ℕ} {u v : ℤ} (dp : 0<d) (lt : ¬13≤(Nat.fib (2*m+1) : ℤ))
    (lo : 1<u^2+v^2) (sm : u^2+v^2<(Nat.fib (2*m+1) : ℤ))
    (h : u*((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+v*((Nat.fib m : ℤ)*
        (Nat.fib (m+d) : ℤ)-(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))=1 ∨
         v*((Nat.fib m : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+u*((Nat.fib (m+1) : ℤ)*
             (Nat.fib (m+d) : ℤ)-(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))=1) : False := by
  have hm : m=2 := by
    have a : 1 < m := by
      by_contra! he
      have t := Nat.fib_mono (show 2*m+1≤3 by omega)
      rw [show Nat.fib 3=2 by decide] at t
      omega
    by_contra ne
    have t := Nat.fib_mono (show 7≤2*m+1 by omega)
    rw [show Nat.fib 7=13 by decide] at t
    omega
  subst m
  have lb : 2≤(Nat.fib (2+d) : ℤ) := by
    have t := Nat.fib_mono (show 3≤2+d by omega)
    rw [show Nat.fib 3=2 by decide] at t
    exact_mod_cast t
  have inc : (Nat.fib (2+d) : ℤ)≤(Nat.fib ((2+d)+1) : ℤ) := by exact_mod_cast Nat.fib_mono (Nat.le_succ _)
  have ub : (Nat.fib ((2+d)+1) : ℤ)≤2*(Nat.fib (2+d) : ℤ) := by
    have w := Nat.fib_mono (show 1+d≤2+d by omega)
    rw [show 2+d+1=1+d+2 by omega, F2, show 1+d+1=2+d by omega]
    omega
  rw [show (Nat.fib (2*2+1) : ℤ)=5 by decide] at sm
  apply tiny_pair lb inc ub lo sm
  simpa only [show (Nat.fib 2 : ℤ)=1 by decide, show (Nat.fib (2+1) : ℤ)=2 by decide, one_mul] using h

theorem aligned {m d n A : ℕ} (dp : 0<d)
    (lo : 1<A) (sm : A<Nat.fib (2*m+1))
    (prod : n^2+1=A*Nat.fib (2*m+1)*Nat.fib (2*(m+d)+1))
    (hB : (Nat.fib (2*m+1) : ℤ) ∣ n*(Nat.fib m : ℤ)+(Nat.fib (m+1) : ℤ) ∨ (Nat.fib (2*m+1) : ℤ) ∣ n*(Nat.fib m : ℤ)-
        (Nat.fib (m+1) : ℤ))
    (hC : (Nat.fib (2*(m+d)+1) : ℤ) ∣ n*(Nat.fib (m+d) : ℤ)+(Nat.fib ((m+d)+1) : ℤ) ∨
          (Nat.fib (2*(m+d)+1) : ℤ) ∣ n*(Nat.fib (m+d) : ℤ)-(Nat.fib ((m+d)+1) : ℤ)) :
    n=lucas (2*(m+1)) := by
  have hp : (n:ℤ)^2+1=A*(Nat.fib (2*m+1) : ℤ)*(Nat.fib (2*(m+d)+1) : ℤ) := by exact_mod_cast prod

  have same (u v : ℤ) (hs : u^2+v^2=A)
      (h : u*((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+v*((Nat.fib m : ℤ)*
          (Nat.fib (m+d) : ℤ)-(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))=1) : (A:ℤ)=5 ∧ d=1 := by
    have small : u^2+v^2<(Nat.fib (2*m+1) : ℤ) := by rw [hs]; exact_mod_cast sm
    have lower : 1<u^2+v^2 := by rw [hs]; exact_mod_cast lo
    by_cases mb : 13≤(Nat.fib (2*m+1) : ℤ)
    case neg => exact (small_middle dp mb lower small (.inl h)).elim
    rw [← hs]
    exact same_pair dp mb small (by simp : |(1:ℤ)|=1) h
  have opp (u v : ℤ) (hs : u^2+v^2=A)
      (h : v*((Nat.fib m : ℤ)*(Nat.fib (m+d) : ℤ)+(Nat.fib (m+1) : ℤ)*(Nat.fib ((m+d)+1) : ℤ))+
          u*((Nat.fib (m+1) : ℤ)*(Nat.fib (m+d) : ℤ)-(Nat.fib m : ℤ)*(Nat.fib ((m+d)+1) : ℤ))=1) : False := by
    have small : u^2+v^2<(Nat.fib (2*m+1) : ℤ) := by rw [hs]; exact_mod_cast sm
    have lower : 1<u^2+v^2 := by rw [hs]; exact_mod_cast lo
    by_cases mb : 13≤(Nat.fib (2*m+1) : ℤ)
    case neg => exact small_middle dp mb lower small (.inr h)
    exact opposite_pair dp mb lower small (by simp : |(1:ℤ)|=1) h
  have neg (t : ℕ) : (Nat.fib t : ℤ)^2+(-(Nat.fib (t+1) : ℤ))^2=(Nat.fib (2*t+1) : ℤ) := by rw [neg_sq, half_norm]
  have result : (A:ℤ)=5 ∧ d=1 := by
    simp only [sub_eq_add_neg] at hB hC
    rcases hB with hb | hb <;> rcases hC with hc | hc
    · obtain ⟨u,v,hs,h⟩ := coordinates hp (half_norm m) (half_norm (m+d)) hb hc
      exact same u v hs h
    · obtain ⟨u,v,hs,h⟩ := coordinates hp (half_norm m) (neg (m+d)) hb hc
      exact (opp u v hs (by linear_combination h)).elim
    · obtain ⟨u,v,hs,h⟩ := coordinates hp (neg m) (half_norm (m+d)) hb hc
      exact (opp (-u) v (by rw [neg_sq, hs]) (by linear_combination h)).elim
    · obtain ⟨u,v,hs,h⟩ := coordinates hp (neg m) (neg (m+d)) hb hc
      exact same (-u) v (by rw [neg_sq, hs]) (by linear_combination h)
  obtain ⟨ha, rfl⟩ := result
  have eq := five_norm m 1
  rw [show m+(m+1)+1=2*(m+1) by omega, show (lucas 1 : ℤ)=1 by decide] at eq
  rw [ha, mul_assoc, eq] at hp
  have zp : 0≤(lucas (2*(m+1)) : ℤ) := by positivity
  have zn : 0≤(n:ℤ) := by positivity
  have out : (n:ℤ)=(lucas (2*(m+1)) : ℤ) := by nlinarith
  exact_mod_cast out

-- The exponent of 2 in a divisor of n²+1 never exceeds one.
theorem four_excluded (n : ℕ) : ¬ 4 ∣ n^2+1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have hh := Nat.mod_lt n (by decide : 0<4)
  interval_cases n%4 <;> decide

theorem obstructing_prime {B : ℕ} {u v : ℤ} (four : ¬ 4 ∣ B)
    (prod : (B:ℤ) ∣ u*v) (diff : (2:ℤ) ∣ u-v)
    (common : ∀ p : ℕ, p.Prime → p ∣ B → (p:ℤ) ∣ u → (p:ℤ) ∣ v → p=2)
    (miss : ¬ (B:ℤ) ∣ u) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ B ∧ (p:ℤ) ∣ v ∧ ¬ (p:ℤ) ∣ u := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd] at miss
  push Not at miss
  obtain ⟨p,k,prime,pow,fail⟩ := miss
  have pos : 0<k := Nat.pos_of_ne_zero (fun h => fail (by simp [h]))
  have pb : p ∣ B := dvd_trans (by simpa using Nat.pow_dvd_pow p pos) pow
  have pv : (p:ℤ) ∣ v := by
    rw [Int.natCast_dvd]
    by_contra h
    rw [Int.natCast_dvd, Int.natAbs_mul] at prod
    exact fail (((prime.coprime_iff_not_dvd.mpr h).pow_left k).dvd_of_dvd_mul_right
      (dvd_trans pow prod))
  have odd : p ≠ 2 := by
    rintro rfl
    have h : k=1 := by
      by_contra ne
      exact four (dvd_trans (Nat.pow_dvd_pow 2 (show 2≤k by omega)) pow)
    rw [h, pow_one] at fail
    apply fail
    apply Int.natCast_dvd.mp
    rw [show u=u-v+v by ring]
    exact dvd_add diff pv
  exact ⟨p,prime,odd,pb,pv,fun pu => odd (common p prime pb pu pv)⟩

theorem split_signs {n r : ℕ} (div : Nat.fib (2*r+1) ∣ n^2+1)
    (miss : ¬ ((Nat.fib (2*r+1) : ℤ) ∣ n*(Nat.fib r : ℤ)+
        (Nat.fib (r+1) : ℤ) ∨ (Nat.fib (2*r+1) : ℤ) ∣ n*(Nat.fib r : ℤ)-(Nat.fib (r+1) : ℤ))) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠2 ∧ q≠2 ∧ p≠q ∧
      p ∣ Nat.fib (2*r+1) ∧ q ∣ Nat.fib (2*r+1) ∧
      (p:ℤ) ∣ n*(Nat.fib r : ℤ)+(Nat.fib (r+1) : ℤ) ∧ (q:ℤ) ∣ n*(Nat.fib r : ℤ)-(Nat.fib (r+1) : ℤ) := by
  let B := Nat.fib (2*r+1)
  let u : ℤ := n*(Nat.fib r : ℤ)+(Nat.fib (r+1) : ℤ)
  let v : ℤ := n*(Nat.fib r : ℤ)-(Nat.fib (r+1) : ℤ)
  have norm : Nat.fib r^2+Nat.fib (r+1)^2=B := by exact_mod_cast half_norm r
  have four : ¬ 4 ∣ B := fun h => four_excluded n (dvd_trans h div)
  have prod : (B:ℤ) ∣ u*v := by
    have hd : (B:ℤ) ∣ (n:ℤ)^2+1 := by exact_mod_cast div
    rw [show u*v=((n:ℤ)^2+1)*(Nat.fib r : ℤ)^2-B by
      unfold u v B; rw [← half_norm]; ring]
    exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_refl _)
  have diff : u-v=2*(Nat.fib (r+1) : ℤ) := by unfold u v; ring
  have common (p : ℕ) (prime : p.Prime) (pb : p ∣ B)
      (pu : (p:ℤ) ∣ u) (pv : (p:ℤ) ∣ v) : p=2 := by
    have hm := dvd_sub pu pv
    rw [diff] at hm
    have hd : p ∣ 2*Nat.fib (r+1) := by exact_mod_cast hm
    rcases prime.dvd_mul.mp hd with two | hn
    · exact ((Nat.prime_two.eq_one_or_self_of_dvd p two).resolve_left prime.ne_one)
    have hr : p ∣ Nat.fib r := by
      apply prime.dvd_of_dvd_pow (n:=2)
      rw [Nat.dvd_add_iff_left (dvd_pow hn (by decide : 2≠0)), norm]
      exact pb
    exact (prime.ne_one ((Nat.fib_coprime_fib_succ r).coprime_dvd_left hr |>.eq_one_of_dvd hn)).elim
  obtain ⟨q,hq,q2,qb,qv,nqu⟩ := obstructing_prime four prod ⟨_,diff⟩ common
    (fun hu => miss (.inl hu))
  obtain ⟨p,hp,p2,pb,pu,_⟩ := obstructing_prime four (u:=v) (v:=u)
    (by rw [mul_comm]; exact prod) ⟨-(Nat.fib (r+1) : ℤ), by linear_combination -diff⟩
    (fun k hk kb kv ku => common k hk kb ku kv) (fun hv => miss (.inr hv))
  exact ⟨p,q,hp,hq,p2,q2,fun eq => nqu (eq ▸ pu),pb,qb,pu,qv⟩

-- Even indices must be twice a number prime to 30.
theorem even_filter {n j : ℕ} (hd : Nat.fib j ∣ n^2+1) (ev : j%2=0) :
    ∃ t : ℕ, j=2*t ∧ ¬2 ∣ t ∧ ¬3 ∣ t ∧ ¬5 ∣ t := by
  refine ⟨j/2, by omega, ?_, ?_, ?_⟩
  · intro h
    have bad : 3 ∣ n^2+1 := dvd_trans (Nat.fib_dvd 4 j (by omega)) hd
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at bad
    have hh := Nat.mod_lt n (by decide : 0<3)
    interval_cases n%3 <;> contradiction
  · intro h
    exact four_excluded n (dvd_trans (by decide : 4 ∣ Nat.fib 6)
      (dvd_trans (Nat.fib_dvd 6 j (by omega)) hd))
  · intro h
    have bad : 11 ∣ n^2+1 := dvd_trans (by decide : 11 ∣ Nat.fib 10)
      (dvd_trans (Nat.fib_dvd 10 j (by omega)) hd)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at bad
    have hh := Nat.mod_lt n (by decide : 0<11)
    interval_cases n%11 <;> contradiction

/-- A large factor has even index surviving the small divisor tests. -/
def H1 : Prop :=
  ∀ n i j k : ℕ, 0 < n → 1 < Nat.fib i → Nat.fib i < Nat.fib j →
    Nat.fib j < Nat.fib k → n^2+1=Nat.fib i*Nat.fib j*Nat.fib k →
    (∃ t : ℕ, (j=2*t ∨ k=2*t) ∧ ¬2 ∣ t ∧ ¬3 ∣ t ∧ ¬5 ∣ t) →
    n ≠ 99 → n ≠ 15075 → ∃ l, n=lucas (2*l)

/-- Both large indices are odd but one norm has distinct odd primes
selecting opposite signs of its canonical square root of minus one. -/
def H2 : Prop :=
  ∀ n i m s : ℕ, 0 < n → 1 < Nat.fib i → Nat.fib i < Nat.fib (2*m+1) →
    Nat.fib (2*m+1) < Nat.fib (2*s+1) →
    n^2+1=Nat.fib i*Nat.fib (2*m+1)*Nat.fib (2*s+1) →
    (∃ r p q : ℕ, (r=m ∨ r=s) ∧ p.Prime ∧ q.Prime ∧ p≠2 ∧ q≠2 ∧ p≠q ∧
      p ∣ Nat.fib (2*r+1) ∧ q ∣ Nat.fib (2*r+1) ∧
      (p:ℤ) ∣ n*(Nat.fib r : ℤ)+(Nat.fib (r+1) : ℤ) ∧ (q:ℤ) ∣ n*(Nat.fib r : ℤ)-(Nat.fib (r+1) : ℤ)) →
    n ≠ 99 → n ≠ 15075 → ∃ l, n=lucas (2*l)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a245688.main := by
  intro h₁ h₂ n ⟨hn,i,j,k,hi,hij,hjk,prod⟩ h99 h15075
  have bj : Nat.fib j ∣ n^2+1 := by rw [prod]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have bk : Nat.fib k ∣ n^2+1 := by rw [prod]; exact dvd_mul_left _ _
  by_cases ej : j%2=0
  · obtain ⟨t,ht,h⟩ := even_filter bj ej
    exact h₁ n i j k hn hi hij hjk prod ⟨t,.inl ht,h⟩ h99 h15075
  by_cases ek : k%2=0
  · obtain ⟨t,ht,h⟩ := even_filter bk ek
    exact h₁ n i j k hn hi hij hjk prod ⟨t,.inr ht,h⟩ h99 h15075
  have lt : j < k := lt_of_not_ge (fun h => hjk.not_ge (Nat.fib_mono h))
  obtain ⟨m,rfl⟩ : ∃ m, j=2*m+1 := ⟨j/2,by omega⟩
  obtain ⟨d,dp,rfl⟩ : ∃ d, 0<d ∧ k=2*(m+d)+1 := ⟨k/2-m,by omega,by omega⟩
  by_contra miss
  have good (r : ℕ) (hr : r=m ∨ r=m+d) (hd : Nat.fib (2*r+1) ∣ n^2+1) :
      (Nat.fib (2*r+1) : ℤ) ∣ n*(Nat.fib r : ℤ)+(Nat.fib (r+1) : ℤ) ∨ (Nat.fib (2*r+1) : ℤ) ∣ n*(Nat.fib r : ℤ)-
          (Nat.fib (r+1) : ℤ) := by
    by_contra fail
    obtain ⟨p,q,h⟩ := split_signs hd fail
    exact miss (h₂ n i m (m+d) hn hi hij hjk prod ⟨r,p,q,hr,h⟩ h99 h15075)
  exact miss ⟨m+1, aligned dp hi hij prod (good m (.inl rfl) bj) (good (m+d) (.inr rfl) bk)⟩

end OMA.R_oeis_a245688_R1
