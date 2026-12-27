import OMAReductions.R_mo_302465_R1_H2_R1
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
For the progression 128b+97 of Sun's MathOverflow 302465, every
nonsquarefree value is represented by the fixed ternary form. The classical
input is the existence consequence of Z.-W. Sun's parity equidistribution,
Acta Arith. 127 (2007), Theorem 1(ii). The prime multiplier 3 mod 4 on
type-B vectors was established independently by @pRizz; the 1 mod 4
transfer and the application of Sun's parity theorem to the prime itself
handle the remaining square divisors. @jh005479-sudo's sibling reduction
handles a product of two odd factors and squarefree descent for the
original integer, and @xyzzyy supplied the fixed-multiplier parent.
Credit: @KishanBagaria.
Uses: #524432, #532262, #536093, #1157400.
-/
namespace OMA.R_mo_302465_R1_H2_R1_H1_R3



private theorem from_norm (n x y z : ℤ) (e : n = x^2+y^2+z^2)
    (hy : y % 4=0) (same : (y-z)%8=0) : (fun N : ℤ => ∃ W Y Z : ℤ, N = W^2+32*Y^2+32*Z^2) n := by
  have a : y+z = 8*((y+z)/8) := by omega
  have b : y-z = 8*((y-z)/8) := by omega
  refine ⟨x,(y+z)/8,(y-z)/8,?_⟩
  rw [e]
  nlinarith [congrArg (fun t : ℤ => t^2) a, congrArg (fun t : ℤ => t^2) b]

private theorem rot (a b c d x y z : ℤ) :
    (a^2+b^2+c^2+d^2)^2 * (x^2+y^2+z^2) =
    (((a^2+b^2-c^2-d^2)*x+2*(b*c-a*d)*y+2*(b*d+a*c)*z))^2+((2*(b*c+a*d)*x+(a^2-b^2+c^2-d^2)*y+2*(c*d-a*b)*z))^2+((2*(b*d-a*c)*x+2*(c*d+a*b)*y+(a^2-b^2-c^2+d^2)*z))^2 := by
  ring

/-- A norm-p quaternion with three odd coordinates ferries the type (odd,2,2) mod 4. -/
theorem ferries_three (a b c d x y z : ℤ) :
    let A:=2*a; let B:=2*b+1; let C:=2*c+1; let D:=2*d+1
    let X:=2*x+1; let Y:=4*y+2; let Z:=4*z+2
    (fun N : ℤ => ∃ W Y Z : ℤ, N = W^2+32*Y^2+32*Z^2) ((A^2+B^2+C^2+D^2)^2 * (X^2+Y^2+Z^2)) := by
  dsimp only
  let A:=2*a; let B:=2*b+1; let C:=2*c+1; let D:=2*d+1
  let X:=2*x+1; let Y:=4*y+2; let Z:=4*z+2
  let v := (2*(B*C+A*D)*X+(A^2-B^2+C^2-D^2)*Y+2*(C*D-A*B)*Z)
  let w := (2*(B*D-A*C)*X+2*(C*D+A*B)*Y+(A^2-B^2-C^2+D^2)*Z)
  let v' := (2*(B*C+A*D)*X+(A^2-B^2+C^2-D^2)*(-Y)+2*(C*D-A*B)*Z)
  let w' := (2*(B*D-A*C)*X+2*(C*D+A*B)*(-Y)+(A^2-B^2-C^2+D^2)*Z)
  have eq₁ : v%4=0 := by dsimp [v,A,B,C,D,X,Y,Z]; ring_nf; omega
  have eq₂ : v'%4=0 := by dsimp [v',A,B,C,D,X,Y,Z]; ring_nf; omega
  have eq₃ : w%4=0 := by dsimp [w,A,B,C,D,X,Y,Z]; ring_nf; omega
  have eq₄ : ((v-w)-(v'-w')-4)%8=0 := by
    dsimp [v,w,v',w',A,B,C,D,X,Y,Z]; ring_nf; omega
  by_cases eq : (v-w)%8=0
  · exact from_norm _ _ v w (rot A B C D X Y Z) eq₁ eq
  · have norm := rot A B C D X (-Y) Z
    rw [neg_sq] at norm
    exact from_norm _ _ v' w' norm eq₂ (by omega)

/-- A norm-p quaternion with a single useful transverse coefficient ferries type (odd,0,0). -/
theorem ferries_one (a b c x y z : ℤ) :
    let A:=2*a+1; let B:=2*b; let C:=4*c+2
    let X:=2*x+1; let Y:=4*y; let Z:=4*z
    (fun N : ℤ => ∃ W Y Z : ℤ, N = W^2+32*Y^2+32*Z^2) ((A^2+B^2+C^2)^2 * (X^2+Y^2+Z^2)) := by
  dsimp only
  let A:=2*a+1; let B:=2*b; let C:=4*c+2
  let X:=2*x+1; let Y:=4*y; let Z:=4*z
  let p:=A^2+B^2+C^2
  let v := (2*(B*C+A*(0 : ℤ))*X+(A^2-B^2+C^2-(0 : ℤ)^2)*Y+2*(C*(0 : ℤ)-A*B)*Z)
  let w := (2*(B*(0 : ℤ)-A*C)*X+2*(C*(0 : ℤ)+A*B)*Y+(A^2-B^2-C^2+(0 : ℤ)^2)*Z)
  have eq₁ : v%4=0 := by dsimp [v,A,B,C,X,Y,Z]; ring_nf; omega
  have eq₂ : ((v-w)-(p*Y-p*Z)-4)%8=0 := by
    dsimp [v,w,p,A,B,C,X,Y,Z]; ring_nf; omega
  by_cases eq : (p*Y-p*Z)%8=0
  · have h : p^2*(X^2+Y^2+Z^2)=(p*X)^2+(p*Y)^2+(p*Z)^2 := by ring
    exact from_norm _ _ _ _ h (by dsimp [Y]; ring_nf; omega) eq
  · have norm := rot A B C 0 X Y Z
    conv_lhs at norm => rw [zero_pow (by decide : 2≠0),add_zero]
    apply from_norm _ _ v w norm eq₁
    have d : (p*Y-p*Z)%4=0 := by dsimp [Y,Z]; ring_nf; omega
    omega


private theorem parity (x : ℕ) : ∃ a : ℤ, (x:ℤ)=2*a ∨ (x:ℤ)=2*a+1 :=
  ⟨(x:ℤ)/2,by omega⟩

private theorem prime_three_shape (p : ℕ) (hp : p%4=3) :
    ∃ a b c d : ℤ, (p:ℤ)=(2*a)^2+(2*b+1)^2+(2*c+1)^2+(2*d+1)^2 := by
  obtain ⟨A,B,C,D,h⟩ := Nat.sum_four_squares p
  have hZ : (A:ℤ)^2+(B:ℤ)^2+(C:ℤ)^2+(D:ℤ)^2=p := by exact_mod_cast h
  have hpZ : (p:ℤ)%4=3 := by exact_mod_cast hp
  obtain ⟨a,ha⟩ := parity A
  obtain ⟨b,hb⟩ := parity B
  obtain ⟨c,hc⟩ := parity C
  obtain ⟨d,hd⟩ := parity D
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rcases hc with hc|hc <;> rcases hd with hd|hd <;> rw [ha,hb,hc,hd] at hZ
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · exact ⟨a,b,c,d,by linarith only [hZ]⟩
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · exact ⟨b,a,c,d,by linarith only [hZ]⟩
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega
  · exact ⟨c,a,b,d,by linarith only [hZ]⟩
  · exact ⟨d,a,b,c,by linarith only [hZ]⟩
  · rw [← hZ] at hpZ; ring_nf at hpZ; omega

private theorem prime_five_shape (p : ℕ) (hp : p.Prime) (h5 : p%8=5) :
    ∃ a b c : ℤ, (p:ℤ)=(2*a+1)^2+(2*b)^2+(4*c+2)^2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,B,h⟩ := Nat.Prime.sq_add_sq (show p%4≠3 by omega)
  have hZ : (A:ℤ)^2+(B:ℤ)^2=p := by exact_mod_cast h
  have h5Z : (p:ℤ)%8=5 := by exact_mod_cast h5
  have sq (v : ℤ) : v^2%8 = (v%4)^2%8 := by
    have h : v = 4*(v/4)+v%4 := by omega
    conv_lhs => rw [h]
    ring_nf
    omega
  have H := congrArg (fun z : ℤ => z%8) hZ
  change (((A:ℤ)^2+(B:ℤ)^2)%8)=(p:ℤ)%8 at H
  rw [Int.add_emod,sq A,sq B,h5Z] at H
  have shape : ((A:ℤ)%2=1 ∧ (B:ℤ)%4=2) ∨ ((B:ℤ)%2=1 ∧ (A:ℤ)%4=2) := by
    have cases4 (v : ℤ) : v%4=0 ∨ v%4=1 ∨ v%4=2 ∨ v%4=3 := by omega
    rcases cases4 A with h|h|h|h <;> rcases cases4 B with j|j|j|j <;> rw [h,j] at H <;> norm_num at H <;> omega
  rcases shape with ⟨u,v⟩ | ⟨u,v⟩
  · refine ⟨(A:ℤ)/2,0,(B:ℤ)/4,?_⟩
    have e : (A:ℤ)=2*((A:ℤ)/2)+1 := by omega
    have f : (B:ℤ)=4*((B:ℤ)/4)+2 := by omega
    rw [← e,← f]; linarith only [hZ]
  · refine ⟨(B:ℤ)/2,0,(A:ℤ)/4,?_⟩
    have e : (B:ℤ)=2*((B:ℤ)/2)+1 := by omega
    have f : (A:ℤ)=4*((A:ℤ)/4)+2 := by omega
    rw [← e,← f]; linarith only [hZ]

/-- Existence consequence of Zhi-Wei Sun, Acta Arith. 127 (2007),
Theorem 1(ii), in three-square coordinates. -/
def H1 : Prop := ∀ k : ℕ, (¬ ∃ t : ℕ, 2*k=t*(t+1)) → ∀ e : Fin 2,
  ∃ u v : ℤ, ∃ t : ℕ, 2*(k:ℤ)=2*u^2+2*v^2+(t:ℤ)*(t+1) ∧ (u+v)%2=(e.val:ℤ)

theorem two_parities (sun : H1) : ∀ n : ℕ, n%8=1 → ¬IsSquare n →
  (∃ x y z : ℤ, (n:ℤ)=(2*x+1)^2+(4*y)^2+(4*z)^2) ∧
  (∃ x y z : ℤ, (n:ℤ)=(2*x+1)^2+(4*y+2)^2+(4*z+2)^2)

  := by
  intro n hn ns
  let k := n/8
  have hnk : n=8*k+1 := by dsimp [k]; omega
  have ht : ¬ ∃ t : ℕ, 2*k=t*(t+1) := by
    rintro ⟨t,ht⟩
    exact ns ⟨2*t+1,by nlinarith only [hnk,ht]⟩
  have hnZ : (n:ℤ)=8*(k:ℤ)+1 := by exact_mod_cast hnk
  constructor
  · obtain ⟨u,v,t,hs,hv⟩ := sun k ht 0
    change (u+v)%2=0 at hv
    have h1 : u+v=2*((u+v)/2) := by omega
    have h2 : u-v=2*((u-v)/2) := by omega
    refine ⟨t,(u+v)/2,(u-v)/2,?_⟩
    rw [show 4*((u+v)/2)=2*(u+v) by omega,show 4*((u-v)/2)=2*(u-v) by omega]
    nlinarith only [hs,hnZ]
  · obtain ⟨u,v,t,hs,hv⟩ := sun k ht 1
    change (u+v)%2=1 at hv
    have h1 : u+v=2*((u+v)/2)+1 := by omega
    have h2 : u-v=2*((u-v)/2)+1 := by omega
    refine ⟨t,(u+v)/2,(u-v)/2,?_⟩
    rw [show 4*((u+v)/2)+2=2*(u+v) by omega,show 4*((u-v)/2)+2=2*(u-v) by omega]
    nlinarith only [hs,hnZ]

theorem prime_square (sun : H1) (n p : ℕ) (hp : p.Prime)
    (hodd : p%2=1) (hn : n%8=1) : (fun N : ℤ => ∃ W Y Z : ℤ, N = W^2+32*Y^2+32*Z^2) ((p:ℤ)^2*n) := by
  by_cases sq : IsSquare n
  · obtain ⟨r,hr⟩ := sq
    refine ⟨(p:ℤ)*r,0,0,?_⟩
    rw [hr]; push_cast; ring
  obtain ⟨⟨x,y,z,hA⟩,⟨u,v,w,hB⟩⟩ := two_parities sun n hn sq
  by_cases three : p%4=3
  · obtain ⟨a,b,c,d,hw⟩ := prime_three_shape p three
    rw [hw,hB]; exact ferries_three a b c d u v w
  have shape : ∃ a b c : ℤ, (p:ℤ)=(2*a+1)^2+(2*b)^2+(4*c+2)^2 := by
    by_cases h5 : p%8=5
    · exact prime_five_shape p hp h5
    have hp1 : p%8=1 := by omega
    obtain ⟨a,b,c,H⟩ := (two_parities sun p hp1 (Nat.prime_iff.mp hp).not_isSquare).2
    exact ⟨a,2*b+1,c,by rw [H]; ring⟩
  obtain ⟨a,b,c,hw⟩ := shape
  rw [hw,hA]
  exact ferries_one a b c x y z

theorem nonsquarefree (sun : H1) {N : ℕ} (hn : N%8=1) (ns : ¬Squarefree N) :
    (fun N : ℤ => ∃ W Y Z : ℤ, N = W^2+32*Y^2+32*Z^2) (N:ℤ) := by
  rw [Nat.squarefree_iff_prime_squarefree] at ns
  push Not at ns
  obtain ⟨p,hp,d,h⟩ := ns
  have odd : p%2=1 := by
    by_contra! he
    have e : p%2=0 := by omega
    have ev : N%2=0 := by rw [h,Nat.mul_mod (p*p),Nat.mul_mod p p,e]; simp
    omega
  have sqmod : p*p%8=1 := by
    have H : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
    rw [Nat.mul_mod]; rcases H with H|H|H|H <;> rw [H]
  have ed : d%8=1 := by rw [h,Nat.mul_mod,sqmod] at hn; simpa using hn
  simpa [h,pow_two] using prime_square sun d p hp odd ed

/-- Remaining squarefree terms in the fixed ternary progression. -/
def H2 : Prop := ∀ b : ℕ, b≠0 → b≠40 → Squarefree (128*b+97) →
  ∃ w y z : ℤ, ((128*b+97 : ℕ):ℤ)=w^2+32*y^2+32*z^2

theorem main : H1 → H2 → OMA.R_mo_302465_R1_H2_R1.H1 := by
  intro sun rest b h0 h40
  by_cases sf : Squarefree (128*b+97)
  · exact rest b h0 h40 sf
  · exact nonsquarefree sun (by omega) sf

end OMA.R_mo_302465_R1_H2_R1_H1_R3
