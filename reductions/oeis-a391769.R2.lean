import OMAStatements.S_oeis_a391769
-- Credit: @Yusuke-Takagi-Q
-- Lean 4.33.1 port and ordinary-time modifications by Yusuke Takagi with AI assistance.
-- Based on proofs of Boleslav Bobčík and singletaps. Statement by Left to Solve contributors.
-- Left to Solve, copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Apache-2.0, see LICENSE and NOTICE in lefttosolve2/open-math-agents.

-- The first step is a weighted Fourier estimate for histories of block counts.
-- Its recurrences specify the number of ones, the affine numerator, the trial
-- average, and the length, price and legality of interval lists.
-- The second step uses this estimate to prove q^n * gapCount n tends to c > 0,
-- with q = (sqrt 21 - 3) / 2. The ratio of successive weighted counts tends to 1.
-- Theorem 1.1 of https://www.alphaxiv.org/abs/2612.collatz-fixed-distance-pairs-gaps
-- The estimate is adapted from singletaps and Boleslav Bobčík (see step proofs).
namespace OMA.R_oeis_a391769_R2
open Filter Real
open scoped Classical

-- Signed estimate for the ordinary Collatz time law.
def H1 : Prop :=
∀ (a:List Bool→ℕ) (b:List Bool→ℤ) (p:ℕ→(List Bool→ℝ)→ℝ),
a []=0→ b []=0→(∀ i w,a (i::w)= if i then a w+1 else a w)→
(∀ i w,b (i::w)= if i then 2^w.length+3*b w else b w)→
(∀ f,p 0 f= f [])→(∀ n f,p (n+1) f=((Real.sqrt 21-3)/2)*p n (fun w=> f (false::w))+(((Real.sqrt 21-3)/2)*(((Real.sqrt 21-3)/2)/3))*p n (fun w=> f (true::w)))→
∀ (u:List (ℕ×ℕ)→ℕ) (v:ℕ→ List (ℕ×ℕ)→ℝ)
(g:(ℕ→ℕ→ Prop)→ℕ→ℕ→ℕ→ List (ℕ×ℕ)→ Prop),
u []=0→(∀ l r t,u ((l,r)::t)= r-l+u t)→
(∀ i,v i []=0)→(∀ i l r t,v i ((l,r)::t)= log (1+((l-i:ℕ):ℝ))+(1+log (1+((r-l:ℕ):ℝ)))+v r t)→
(∀ o H i k,g o H i k []=(i≤ k))→(∀ o H i k l r t,g o H i k ((l,r)::t)=
(i≤ l∧ l< r∧ H≤ r-l∧ o l r∧ g o H r k t))→
∀ d:ℕ,d=2^60→
let L (j h:ℕ):= log (2+((j+2:ℕ):ℝ)+(((h+1)*d:ℕ):ℝ))
let C:=3*(4+2*((10+5*(d:ℝ))+1)+log (8+(d:ℝ))^2)
∃ t:ℕ,∃ s r:ℝ,0< s∧0< r∧∀ H≥ t,∃ B:ℝ,0≤ B∧∀ j h:ℕ,∀ x:ℤ,∀ z:List Bool→ℝ,
let N:=(h+1)*d
let A (w:List Bool) (i:ℕ):= a (w.take i)
let R (w:List Bool) (i:ℕ):= if (3:ℤ)^i∣2^w.length*x-b w then (3:ℝ)^i else 0
let M (w:List Bool):= Nat.findGreatest (fun n=>∃ l,
 (g (fun i k=> d∣ i∧ d∣ k∧13*(k-i)≤50*(A w k-A w i)) H 0 N l∧
 v 0 l≤1/640000*(u l:ℝ))∧ u l= n) N
(∀ w,w.length= N→|z w|≤1)→(∀ w y,w.length= N→ y.length= N→(∀ i≤ N,d∣ i→ A w i= A y i)→ z w= z y)→
∃ S:Finset ℕ,(∀ m∈ S,L (j-1) h^2≤ C*m)∧
|p N (fun w=> z w*(if A w (h*d)≤ j then if j< a w then R w (j+1)-R w j else 0 else 0))|≤
B*exp (-r*L j h^2)+∑ m∈ S,exp ((40+4*(d:ℝ))*m)*p N (fun w=>|z w| *(if s*m≤ M w then 1 else 0))

-- The premise is written out so that each step can be checked separately.
def H2 : Prop :=
(∀ (a:List Bool→ℕ) (b:List Bool→ℤ) (p:ℕ→(List Bool→ℝ)→ℝ),
a []=0→ b []=0→(∀ i w,a (i::w)= if i then a w+1 else a w)→
(∀ i w,b (i::w)= if i then 2^w.length+3*b w else b w)→
(∀ f,p 0 f= f [])→(∀ n f,p (n+1) f=((Real.sqrt 21-3)/2)*p n (fun w=> f (false::w))+(((Real.sqrt 21-3)/2)*(((Real.sqrt 21-3)/2)/3))*p n (fun w=> f (true::w)))→
∀ (u:List (ℕ×ℕ)→ℕ) (v:ℕ→ List (ℕ×ℕ)→ℝ)
(g:(ℕ→ℕ→ Prop)→ℕ→ℕ→ℕ→ List (ℕ×ℕ)→ Prop),
u []=0→(∀ l r t,u ((l,r)::t)= r-l+u t)→
(∀ i,v i []=0)→(∀ i l r t,v i ((l,r)::t)= log (1+((l-i:ℕ):ℝ))+(1+log (1+((r-l:ℕ):ℝ)))+v r t)→
(∀ o H i k,g o H i k []=(i≤ k))→(∀ o H i k l r t,g o H i k ((l,r)::t)=
(i≤ l∧ l< r∧ H≤ r-l∧ o l r∧ g o H r k t))→
∀ d:ℕ,d=2^60→
let L (j h:ℕ):= log (2+((j+2:ℕ):ℝ)+(((h+1)*d:ℕ):ℝ))
let C:=3*(4+2*((10+5*(d:ℝ))+1)+log (8+(d:ℝ))^2)
∃ t:ℕ,∃ s r:ℝ,0< s∧0< r∧∀ H≥ t,∃ B:ℝ,0≤ B∧∀ j h:ℕ,∀ x:ℤ,∀ z:List Bool→ℝ,
let N:=(h+1)*d
let A (w:List Bool) (i:ℕ):= a (w.take i)
let R (w:List Bool) (i:ℕ):= if (3:ℤ)^i∣2^w.length*x-b w then (3:ℝ)^i else 0
let M (w:List Bool):= Nat.findGreatest (fun n=>∃ l,
 (g (fun i k=> d∣ i∧ d∣ k∧13*(k-i)≤50*(A w k-A w i)) H 0 N l∧
 v 0 l≤1/640000*(u l:ℝ))∧ u l= n) N
(∀ w,w.length= N→|z w|≤1)→(∀ w y,w.length= N→ y.length= N→(∀ i≤ N,d∣ i→ A w i= A y i)→ z w= z y)→
∃ S:Finset ℕ,(∀ m∈ S,L (j-1) h^2≤ C*m)∧
|p N (fun w=> z w*(if A w (h*d)≤ j then if j< a w then R w (j+1)-R w j else 0 else 0))|≤
B*exp (-r*L j h^2)+∑ m∈ S,exp ((40+4*(d:ℝ))*m)*p N (fun w=>|z w| *(if s*m≤ M w then 1 else 0))) →
∃ c:ℝ,0<c ∧ Tendsto (fun n:ℕ => ((Real.sqrt 21-3)/2)^n * (OMA.S_oeis_a391769.gapCount n:ℝ)) atTop (nhds c)

-- Cancel the common power and use the reciprocal of q.
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391769.main := by
  intro u v
  obtain ⟨c,hc,h⟩ := v u
  have e : ((3+Real.sqrt 21)/6) * ((Real.sqrt 21-3)/2) = 1 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
  have hp : ((Real.sqrt 21-3)/2) ≠ 0 := right_ne_zero_of_mul_eq_one e
  have ht := ((h.comp (tendsto_add_atTop_nat 1)).div h hc.ne').const_mul ((3+Real.sqrt 21)/6)
  rw [div_self hc.ne',mul_one] at ht
  apply ht.congr'
  filter_upwards with n
  change ((3+Real.sqrt 21)/6) * ((((Real.sqrt 21-3)/2)^(n+1) * (OMA.S_oeis_a391769.gapCount (n+1):ℝ)) / (((Real.sqrt 21-3)/2)^n * (OMA.S_oeis_a391769.gapCount n:ℝ))) = _
  rw [pow_succ,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero n hp),
      ← mul_div_assoc,← mul_assoc,e,one_mul]
end OMA.R_oeis_a391769_R2
