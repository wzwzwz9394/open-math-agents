import OMAStatements.S_oeis_a279141
import Mathlib
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
section
namespace R137
def words:List Nat:=[0,22229,288,21941,0,46805,18720,28085]
def slot (g:Nat):Nat:=if g<10 then g else 10+(g-10)%6
def axis (n x:Nat):Bool:=
 if x=0 then decide (n%2=0)
 else ((words[(x-1)%8]?).getD 0).testBit (slot (n-x))
abbrev CA137:=Nat->Nat->Int->Int->Bool
def Prof (cell:CA137):Prop:=
 ∀ n x:Nat,x<= n->cell 137 n x 0=axis n x
def ReflX (cell:CA137):Prop:=
 ∀ n x:Nat,x<= n->cell 137 n (-(x:Int)) 0=cell 137 n x 0
end R137
namespace AxisGF
open PowerSeries
def start141:List ℤ:=
 [1,0,101,0,10101,0,1010101,0,
  101011101,10100,10101000001,11100,1010111010101,101000000,101010000010101,111000000]
structure Den where
 c1:ℤ
 c3:ℤ
 c4:ℤ
 c8:ℤ
 c9:ℤ
 c11:ℤ
 c12:ℤ
structure Num where
 c1:ℤ
 c2:ℤ
 c3:ℤ
 c4:ℤ
 c5:ℤ
 c6:ℤ
 c7:ℤ
 c8:ℤ
 c9:ℤ
 c12:ℤ
 c13:ℤ
 c14:ℤ
 c15:ℤ
def lag (a:ℕ->ℤ) (n k:ℕ):ℤ:=if k<= n then a (n-k) else 0
def Den.action (d:Den) (a:ℕ->ℤ) (n:ℕ):ℤ:=
 lag a n 12*d.c12+lag a n 11*d.c11-lag a n 9*d.c9-lag a n 8*d.c8 -
  lag a n 4*d.c4-lag a n 3*d.c3+lag a n 1*d.c1+a n
def delta (n k:ℕ):ℤ:=if n=k then 1 else 0
def Num.atIndex (p:Num) (n:ℕ):ℤ:=
 -p.c15*delta n 15-p.c14*delta n 14+p.c13*delta n 13+p.c12*delta n 12 +
  p.c9*delta n 9+p.c8*delta n 8+p.c7*delta n 7+p.c6*delta n 6 +
  p.c5*delta n 5+p.c4*delta n 4+p.c3*delta n 3+p.c2*delta n 2 +
  p.c1*delta n 1+delta n 0
def Den.recur (d:Den) (a:ℕ->ℤ):Prop:=
 ∀ n:ℕ,16<= n->a n =
  -d.c1*a (n-1)+d.c3*a (n-3)+d.c4*a (n-4) +
  d.c8*a (n-8)+d.c9*a (n-9)-d.c11*a (n-11)-d.c12*a (n-12)
noncomputable def Den.series (d:Den):PowerSeries ℚ:=
 C (d.c12:ℚ)*X^12+C (d.c11:ℚ)*X^11 -
  C (d.c9:ℚ)*X^9-C (d.c8:ℚ)*X^8 -
  C (d.c4:ℚ)*X^4-C (d.c3:ℚ)*X^3+C (d.c1:ℚ)*X^1+1
noncomputable def Num.series (p:Num):PowerSeries ℚ:=
 C (-p.c15:ℚ)*X^15-C (p.c14:ℚ)*X^14 +
  C (p.c13:ℚ)*X^13+C (p.c12:ℚ)*X^12 +
  C (p.c9:ℚ)*X^9+C (p.c8:ℚ)*X^8+C (p.c7:ℚ)*X^7 +
  C (p.c6:ℚ)*X^6+C (p.c5:ℚ)*X^5+C (p.c4:ℚ)*X^4 +
  C (p.c3:ℚ)*X^3+C (p.c2:ℚ)*X^2+C (p.c1:ℚ)*X^1+1
lemma Den.read (d:Den) (a:ℕ->ℤ) (n:ℕ):
  coeff n (PowerSeries.mk (fun i => (a i:ℚ))*d.series)=(d.action a n:ℚ):=by
 simp only [Den.series,mul_add,mul_sub,← mul_assoc,mul_one,map_add,map_sub,
  coeff_mul_X_pow',coeff_mul_C,coeff_mk,Den.action,lag,Int.cast_add,Int.cast_sub,
  Int.cast_mul,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul]
lemma Num.read (p:Num) (n:ℕ):
  coeff n p.series=(p.atIndex n:ℚ):=by
 simp only [Num.series,map_add,map_sub,coeff_C_mul,coeff_X_pow,coeff_one,
  Num.atIndex,delta,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,
  Int.cast_ite,Int.cast_zero,Int.cast_one]
def prefixOK (d:Den) (p:Num) (s:List ℤ):Prop:=
 ∀ n:Fin 16,d.action (fun i => (s[i]?).getD 0) n.val=p.atIndex n.val
lemma translate (a:ℕ->ℤ) (s:List ℤ) (d:Den) (p:Num)
  (ha:∀ n:ℕ,n<16->a n=(s[n]?).getD 0)
  (hp:prefixOK d p s) (hr:d.recur a):
  PowerSeries.mk (fun i => (a i:ℚ))*d.series=p.series:=by
 apply PowerSeries.ext
 intro n
 rw [Den.read,Num.read]
 apply congrArg (fun z:ℤ => (z:ℚ))
 by_cases hn:n<16
 · have hm (j:ℕ):lag a n j=lag (fun i => (s[i]?).getD 0) n j:=by
    simp only [lag,ha (n-j) (by omega)]
   unfold Den.action
   simp only [hm,ha n hn]
   exact hp ⟨n,hn⟩
 · have hm (j:ℕ) (hj:j<=12):lag a n j=a (n-j):=
    if_pos (by omega)
   have hz (j:ℕ) (hj:j<=15):delta n j=0:=
    if_neg (by omega)
   simp (disch:=decide) only [Den.action,Num.atIndex,hm,hz,mul_zero,add_zero,
    sub_zero,hr n (by omega)]
   ring
lemma gf141 (a:ℕ->ℤ)
  (ha:∀ n:ℕ,n<16->a n=(start141[n]?).getD 0)
  (hr:(∀ n:ℕ,16<= n->(a n:ℚ)=-a (n-1)+a (n-3)+a (n-4)+100000000*a (n-8)+100000000*a (n-9)-100000000*a (n-11)-100000000*a (n-12))):
  (PowerSeries.mk (fun n => (a n:ℚ))*(100000000*X^12+100000000*X^11-100000000*X^9-100000000*X^8-X^4-X^3+X+1:PowerSeries ℚ)=-11100*X^15-1000*X^14+111000000*X^13+10000000*X^12+11100*X^9+1001000*X^8+1000000*X^7+1010000*X^6+10000*X^5+10100*X^4+100*X^3+101*X^2+X+1):=by
 have aux:=translate a start141
  ⟨1,1,1,100000000,100000000,100000000,100000000⟩
  ⟨1,101,100,10100,10000,1010000,1000000,1001000,11100,10000000,111000000,1000,11100⟩
  ha (by unfold prefixOK;decide +kernel) (by
   intro n hn
   simp only [neg_one_mul,one_mul]
   exact_mod_cast hr n hn)
 simpa only [Den.series,Num.series,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
  map_ofNat,map_neg,map_one,one_mul,pow_one] using aux
lemma done141 (a:ℕ->ℤ)
  (ha:∀ n:ℕ,n<16->a n=(start141[n]?).getD 0)
  (hr:(∀ n:ℕ,16<= n->(a n:ℚ)=-a (n-1)+a (n-3)+a (n-4)+100000000*a (n-8)+100000000*a (n-9)-100000000*a (n-11)-100000000*a (n-12))):
  (∀ n:ℕ,16<= n->(a n:ℚ)=-a (n-1)+a (n-3)+a (n-4)+100000000*a (n-8)+100000000*a (n-9)-100000000*a (n-11)-100000000*a (n-12)) /\
  (PowerSeries.mk (fun n => (a n:ℚ))*(100000000*X^12+100000000*X^11-100000000*X^9-100000000*X^8-X^4-X^3+X+1:PowerSeries ℚ)=-11100*X^15-1000*X^14+111000000*X^13+10000000*X^12+11100*X^9+1001000*X^8+1000000*X^7+1010000*X^6+10000*X^5+10100*X^4+100*X^3+101*X^2+X+1):=
 ⟨hr,gf141 a ha hr⟩
end AxisGF
namespace R137
abbrev Row:=Fin 4
def u (i:Row):Int:=if i.val=1 then 10 else if i.val=3 then 2 else 1
def v (i:Row):Int:=if i.val=0 then 10 else if i.val=2 then 2 else 1
def six (i:Row):List Int:=
 match i.val with
 | 0 => [11010101,101000000,-99989899,111000000,1010101,0]
 | 1 => [101010110,101,101009999,111,101010100,0]
 | 2 => [213,320,-235,448,85,0]
 | _ => [342,5,335,7,340,0]
def c (i:Row) (m:Nat):Int:=(six i)[m%6]?.getD 0
lemma balanceTable:∀ i:Row,∀ r:Fin 6,
  c i (r.val+4)+c i (r.val+3)=c i (r.val+1)+c i r.val:=by
 decide +kernel
lemma balance (i:Row) (m:Nat):
  c i (m+4)+c i (m+3)=c i (m+1)+c i m:=by
 have h:=balanceTable i ⟨m%6,Nat.mod_lt _ (by decide)⟩
 have eq (j:Nat):(m%6+j)%6=(m+j)%6:=by omega
 simp only [c,eq,Nat.mod_mod] at h ⊢
 exact h
def diff (a:Nat->Int) (i:Row) (n:Nat):Int:=
 a (n+8)-(v i)^8*a n
def ShiftCondition (a:Nat->Int) (i:Row):Prop:=
 ∀ n:Nat,4<= n->diff a i n=(u i)^n*c i (n+8)
lemma recurrence (a:Nat->Int) (i:Row) (shift:ShiftCondition a i)
  (n:Nat) (hn:4<= n):
  a (n+12) =
    -(u i)*a (n+11)+(u i)^3*a (n+9)+(u i)^4*a (n+8) +
    (v i)^8*a (n+4)+(u i)*(v i)^8*a (n+3) -
    (u i)^3*(v i)^8*a (n+1)-(u i)^4*(v i)^8*a n:=by
 have h:diff a i (n+4)+(u i)*diff a i (n+3)
   =(u i)^3*diff a i (n+1)+(u i)^4*diff a i n:=by
  rw [shift (n+4) (by omega),shift (n+3) (by omega),
     shift (n+1) (by omega),shift n hn]
  have hb:=balance i (n+8)
  rw [Int.pow_add,Int.pow_add,Int.pow_add]
  rw [show c i (n+4+8)=c i (n+8+1)+c i (n+8)-c i (n+8+3) from by rw [show n+4+8=n+8+4 by omega];omega]
  grind
 unfold diff at h
 grind
end R137
namespace R137
open Finset
lemma axis_shift (n x:ℕ):axis (n+8) (9+x)=axis n (x+1):=by
 simp only [axis,if_neg (show 9+x≠0 by omega),if_neg (show x+1≠0 by omega),
  show (9+x-1)%8=(x+1-1)%8 by omega,show n+8-(9+x)=n-(x+1) by omega]
lemma axis_period (n x:ℕ) (h:x+10<= n):axis (n+6) x=axis n x:=by
 simp only [axis,show (n+6)%2=n%2 by omega,slot,
  if_neg (show ¬ n+6-x<10 by omega),if_neg (show ¬ n-x<10 by omega),
  show (n+6-x-10)%6=(n-x-10)%6 by omega]
def weight (i:Row) (n x:ℕ):ℤ:=
 if axis n x then (u i)^(n-x)*(v i)^x else 0
def terms (i:Row) (n:ℕ):ℤ:= ∑ x ∈ range (n+1),weight i n x
def digitSum (f:ℕ->ℤ):ℕ->ℤ
 | 0 =>0
 | n+1 => digitSum f n+f n
lemma digitSum_eq (f:ℕ->ℤ) (m:ℕ):
  digitSum f m=∑ x ∈ range m,f x:=by
 induction m with
 | zero => simp [digitSum]
 | succ m ih => rw [digitSum,ih,sum_range_succ]
def low (i:Row) (n x:ℕ):ℤ:=
 if axis (n+8) x then (u i)^(8-x)*(v i)^x else 0
def correction (i:Row) (n:ℕ):ℤ:=
 digitSum (low i n) 9-(if axis n 0 then (v i)^8 else 0)
lemma correction_table:∀ i:Row,∀ r:Fin 12,
  correction i (r.val+4)=c i (r.val+4+8):=by
 decide +kernel
lemma correction_period (i:Row) (n:ℕ) (hn:10<= n):
  correction i (n+6)=correction i n:=by
 unfold correction
 rw [axis_period n 0 (by omega),digitSum_eq,digitSum_eq]
 congr 1
 refine sum_congr rfl ?_
 intro x hx
 have hx':=mem_range.mp hx
 unfold low
 rw [show n+6+8=n+8+6 by omega,axis_period (n+8) x (by omega)]
lemma correction_eq (i:Row) (n:ℕ) (hn:4<= n):
  correction i n=c i (n+8):=by
 induction n using Nat.strongRecOn with
 | ind n ih =>
  by_cases h:n<16
  · have ht:=correction_table i ⟨n-4,by omega⟩
    change correction i (n-4+4)=c i (n-4+4+8) at ht
    rwa [show n-4+4=n by omega] at ht
  · have ht:=correction_period i (n-6) (by omega)
    rw [show n-6+6=n by omega,ih (n-6) (by omega) (by omega)] at ht
    rw [ht]
    unfold c
    rw [show (n-6+8)%6=(n+8)%6 by omega]
lemma weight_tail (i:Row) (n x:ℕ):
  weight i (n+8) (9+x)=(v i)^8*weight i n (x+1):=by
 unfold weight
 rw [axis_shift,show n+8-(9+x)=n-(x+1) by omega,show 9+x=8+(x+1) by omega,
  pow_add]
 split<;>ring
lemma weight_low (i:Row) (n x:ℕ) (hx:x<9):
  weight i (n+8) x=(u i)^n*low i n x:=by
 unfold weight low
 rw [show n+8-x=n+(8-x) by omega,pow_add]
 split<;>ring
lemma terms_shift (i:Row):ShiftCondition (terms i) i:=by
 intro n hn
 have ht:(∑ x ∈ range n,weight i (n+8) (9+x)) =
   (v i)^8 * ∑ x ∈ range n,weight i n (x+1):=by
  rw [mul_sum]
  exact sum_congr rfl fun x _ => weight_tail i n x
 have hl:(∑ x ∈ range 9,weight i (n+8) x)=(u i)^n*digitSum (low i n) 9:=by
  rw [digitSum_eq,mul_sum]
  exact sum_congr rfl fun x hx => weight_low i n x (mem_range.mp hx)
 have h0:(v i)^8*weight i n 0 =
   (u i)^n*(if axis n 0 then (v i)^8 else 0):=by
  simp only [weight,Nat.sub_zero,pow_zero]
  split<;>ring
 unfold diff terms
 rw [show n+8+1=9+n by omega,sum_range_add _ 9 n,ht,hl,sum_range_succ' _ n,
  mul_add,h0,← correction_eq i n hn]
 unfold correction
 ring
lemma terms_rec (i:Row) (n:ℕ) (hn:16<= n):
  (terms i n:ℚ) =
   -(u i:ℚ)*terms i (n-1)+(u i:ℚ)^3*terms i (n-3) +
   (u i:ℚ)^4*terms i (n-4)+(v i:ℚ)^8*terms i (n-8) +
   (u i:ℚ)*(v i:ℚ)^8*terms i (n-9) -
   (u i:ℚ)^3*(v i:ℚ)^8*terms i (n-11) -
   (u i:ℚ)^4*(v i:ℚ)^8*terms i (n-12):=by
 have h:=recurrence _ i (terms_shift i) (n-12) (by omega)
 rw [show n-12+12=n by omega,show n-12+11=n-1 by omega,
  show n-12+9=n-3 by omega,show n-12+8=n-4 by omega,
  show n-12+4=n-8 by omega,show n-12+3=n-9 by omega,
  show n-12+1=n-11 by omega] at h
 have hq:=congrArg (fun z:ℤ => (z:ℚ)) h
 push_cast at hq
 exact hq
def axis141 (cell:CA137) (n:ℕ):ℤ:=
 ∑ k ∈ Finset.range (n+1),if cell 137 n ((k:ℤ)-n) 0 then (10:ℤ)^(n-k) else 0
lemma axis141_eq (cell:CA137) (hp:Prof cell) (hr:ReflX cell):
  axis141 cell=terms 0:=by
 funext n
 unfold axis141 terms
 rw [← sum_range_reflect (weight 0 n) (n+1)]
 refine sum_congr rfl ?_
 intro k hk
 have hk':=mem_range.mp hk
 rw [show (k:ℤ)-n=-((n-k:ℕ):ℤ) by omega,hr n (n-k) (by omega),
  hp n (n-k) (by omega),show n+1-1=n by omega,weight]
 simp only [show u 0=1 by decide,show v 0=10 by decide,one_pow,one_mul]
lemma first141:∀ n:Fin 16,
  digitSum (weight 0 n.val) (n.val+1)=(AxisGF.start141[n.val]?).getD 0:=by
 decide +kernel
lemma start141_proof (cell:CA137) (hp:Prof cell) (hr:ReflX cell):
  ∀ n:ℕ,n<16->axis141 cell n=(AxisGF.start141[n]?).getD 0:=by
 rw [axis141_eq cell hp hr]
 intro n hn
 have ht:=first141 ⟨n,hn⟩
 rw [digitSum_eq] at ht
 exact ht
lemma rec141_proof (cell:CA137) (hp:Prof cell) (hr:ReflX cell):
  ∀ n:ℕ,16<= n->(axis141 cell n:ℚ)=-axis141 cell (n-1)+axis141 cell (n-3)+axis141 cell (n-4)+100000000*axis141 cell (n-8)+100000000*axis141 cell (n-9)-100000000*axis141 cell (n-11)-100000000*axis141 cell (n-12):=by
 rw [axis141_eq cell hp hr]
 intro n hn
 have h:=terms_rec 0 n hn
 norm_num [show u 0=1 by decide,show v 0=10 by decide] at h ⊢
 exact h
end R137
namespace Front137
abbrev Field:=Nat->Int->Int->Bool
def O (l r u d:Bool):= !(l||r||u||d)
def E (c l r u d:Bool):=if c then (l^^r^^u^^d) else true
structure Rules (a:Field):Prop where
 odd:∀ (t:Nat) (x y:Int),(x+y)%2=1 ->
  a (t+1) x y=O (a t (x-1) y) (a t (x+1) y) (a t x (y+1)) (a t x (y-1))
 even:∀ (t:Nat) (x y:Int),(x+y)%2=0 ->
  a (t+1) x y=E (a t x y) (a t (x-1) y) (a t (x+1) y) (a t x (y+1)) (a t x (y-1))
 birth:∀ (t:Nat) (x y:Int),(x+y)%2=0->a t x y=false->a (t+1) x y=true
def cell (code:Nat):Nat->Int->Int->Bool
 | 0 => fun i j => decide (i=0/\j=0)
 | t+1 => fun i j => code.testBit ((cell code t i j).toNat+2*((cell code t (i+1) j).toNat +
          (cell code t (i-1) j).toNat+(cell code t i (j+1)).toNat+(cell code t i (j-1)).toNat))
abbrev A:=cell 137
def raw (b l r u v:Bool):=Nat.testBit 137
 (b.toNat+2*(r.toNat+l.toNat+u.toNat+v.toNat))
lemma localEq (t:Nat) (x y:Int):
  A (t+1) x y=raw (A t x y) (A t (x-1) y) (A t (x+1) y) (A t x (y+1)) (A t x (y-1)):=by
 rfl
lemma oddTable:∀ b l r u v:Bool,(b=true->l=true/\r=true/\u=true/\v=true) ->
 raw b l r u v=O l r u v:=by decide +kernel
lemma evenTable:∀ b l r u v:Bool,(b=false->l=false/\r=false/\u=false/\v=false) ->
 raw b l r u v=E b l r u v:=by decide +kernel
def Dom (t:Nat):= ∀ x y:Int,(x+y)%2=1->A t x y=true ->
 A t (x-1) y=true/\A t (x+1) y=true/\A t x (y+1)=true/\A t x (y-1)=true
lemma evenEq (t:Nat) (h:Dom t) (x y:Int) (he:(x+y)%2=0):
  A (t+1) x y=E (A t x y) (A t (x-1) y) (A t (x+1) y) (A t x (y+1)) (A t x (y-1)):=by
 rw [localEq]
 apply evenTable
 intro hc
 have h1:=h (x-1) y (by omega)
 have h2:=h (x+1) y (by omega)
 have h3:=h x (y+1) (by omega)
 have h4:=h x (y-1) (by omega)
 rw [show x-1+1=x by omega,hc] at h1
 rw [show x+1-1=x by omega,hc] at h2
 rw [show y+1-1=y by omega,hc] at h3
 rw [show y-1+1=y by omega,hc] at h4
 grind
lemma dom (t:Nat):Dom t:=by
 induction t with
 | zero =>
  intro x y he h
  simp [A,cell] at h
  omega
 | succ t ih =>
  intro x y ho h
  rw [localEq,oddTable _ _ _ _ _ (ih x y ho)] at h
  simp only [O,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  rw [evenEq t ih (x-1) y (by omega),evenEq t ih (x+1) y (by omega),
   evenEq t ih x (y+1) (by omega),evenEq t ih x (y-1) (by omega)]
  simp [E,h.1.1.1,h.1.1.2,h.1.2,h.2]
lemma orbit:Rules A where
 odd t x y ho:=by rw [localEq,oddTable _ _ _ _ _ (dom t x y ho)]
 even t:=evenEq t (dom t)
 birth t x y he h:=by rw [evenEq t (dom t) x y he,h];rfl
def B (s:Int):=decide (s%2=0)
def D (t:Nat) (u v:Int):= !A t (u+v) (u-v)
def F (t:Nat) (u v:Int):=D t u v&&D t (u+1) v&&D t u (v+1)&&D t (u+1) (v+1)
lemma B_same {s z:Int} (h:s%2=z%2):B s=B z:=by simp [B,h]
lemma B_opp {s z:Int} (h:s%2≠z%2):B s=!B z:=by
 simp only [B]
 by_cases he:s%2=0
 · simp [he,show z%2≠0 by omega]
 · simp [he,show z%2=0 by omega]
lemma outside (t:Nat) (x y:Int)
  (h:(t:Int)< x+y\/(t:Int)< x-y\/(t:Int)< y-x\/(t:Int)< -x-y):
  A t x y=!B t:=by
 induction t generalizing x y with
 | zero =>
  simp [A,cell,B]
  omega
 | succ t ih =>
  rw [localEq,ih x y (by omega),ih (x-1) y (by omega),
   ih (x+1) y (by omega),ih x (y+1) (by omega),ih x (y-1) (by omega),
   B_opp (s:=↑(t+1:Nat)) (z:=t) (by omega)]
  cases B t<;>decide
lemma exterior (t:Nat) (u v:Int)
  (h:(t:Int)<2*u\/(t:Int)<2*v\/(t:Int)< -2*u\/(t:Int)< -2*v):
  D t u v=B t:=by
 unfold D
 rw [outside _ _ _ (by omega),Bool.not_not]
lemma face_eq (t:Nat) (u v:Int):
  A (t+1) (u+v+1) (u-v)=F t u v:=by
 rw [orbit.odd t _ _ (by omega),show u+v+1-1=u+v by omega]
 simp only [F,D,O,show u+1+v=u+v+1 by omega,show u+1-v=u-v+1 by omega,
  show u+(v+1)=u+v+1 by omega,show u-(v+1)=u-v-1 by omega,
  show u+1+(v+1)=u+v+1+1 by omega,show u+1-(v+1)=u-v by omega]
 grind
lemma orbit_aux:∀ b l r u v:Bool,(b=false->l=false/\r=false/\u=false/\v=false) ->
 (!E b l r u v)=(b^^l^^r^^u^^v):=by decide +kernel
lemma evolve (t:Nat) (u v:Int):
  D (t+2) u v=((!D (t+1) u v)^^F t (u-1) (v-1)^^F t u v ^^
   F t u (v-1)^^F t (u-1) v):=by
 simp only [D,← face_eq,Bool.not_not]
 rw [orbit.even (t+1) _ _ (by omega)]
 rw [show u-1+(v-1)+1=u+v-1 by omega,show u-1-(v-1)=u-v by omega,
  show u+(v-1)+1=u+v by omega,show u-(v-1)=u-v+1 by omega,
  show u-1+v+1=u+v by omega,show u-1-v=u-v-1 by omega]
 apply orbit_aux
 intro h
 have h1:=dom (t+1) (u+v-1) (u-v) (by omega)
 have h2:=dom (t+1) (u+v+1) (u-v) (by omega)
 have h3:=dom (t+1) (u+v) (u-v+1) (by omega)
 have h4:=dom (t+1) (u+v) (u-v-1) (by omega)
 rw [show u+v-1+1=u+v by omega,h] at h1
 rw [show u+v+1-1=u+v by omega,h] at h2
 rw [show u-v+1-1=u-v by omega,h] at h3
 rw [show u-v-1+1=u-v by omega,h] at h4
 grind
def L (n:Nat) (v:Int):= !D (2*n) n v
lemma L_init (v:Int):L 0 v=decide (v=0):=by simp [L,D,A,cell]
lemma L_ext (n:Nat) (v:Int) (h:(n:Int)< v\/(n:Int)< -v):
  L n v=false:=by
 rw [L,exterior _ _ _ (by omega)]
 simp [B]
lemma L_step_raw (n:Nat) (v:Int):
  L (n+1) v=((!L n v)&&(L n (v-1)^^L n (v+1))):=by
 have bg (u w:Int) (hu:(n:Int)< u):D (2*n) u w=true:=by
  rw [exterior _ _ _ (by omega)]
  exact decide_eq_true (show (↑(2*n:Nat):Int)%2=0 by omega)
 have ho:D (2*n+1) (n+1) v=false:=by
  rw [exterior _ _ _ (by omega)]
  exact decide_eq_false (show ¬(↑(2*n+1:Nat):Int)%2=0 by omega)
 simp only [L,show 2*(n+1)=2*n+2 by omega,show (↑(n+1:Nat):Int)=n+1 by omega]
 rw [evolve,ho]
 simp only [F,show (n:Int)+1-1=n by omega,show v-1+1=v by omega,
  bg _ _ (show (n:Int)< n+1 by omega),bg _ _ (show (n:Int)< n+1+1 by omega)]
 cases D (2*n) n v<;>cases D (2*n) n (v-1)<;>cases D (2*n) n (v+1)<;>decide
lemma L_parity (n:Nat) (v:Int) (h:v%2≠(n:Int)%2):L n v=false:=by
 induction n generalizing v with
 | zero => rw [L_init,decide_eq_false (show v≠0 by omega)]
 | succ n ih =>
  rw [L_step_raw,ih (v-1) (by omega),ih (v+1) (by omega)]
  simp
lemma L_step (n:Nat) (v:Int):
  L (n+1) v=(L n (v-1)^^L n (v+1)):=by
 rw [L_step_raw]
 by_cases h:v%2=(n:Int)%2
 · rw [L_parity n (v-1) (by omega),L_parity n (v+1) (by omega)]
   simp
 · rw [L_parity n v h]
   simp
lemma L_pow (k n:Nat) (v:Int):
  L (n+2^k) v=(L n (v-↑(2^k:Nat))^^L n (v+↑(2^k:Nat))):=by
 induction k generalizing n v with
 | zero => simpa using L_step n v
 | succ k ih =>
  rw [Nat.pow_succ,show n+2^k*2=n+2^k+2^k by omega,ih,ih,ih]
  rw [show v-↑(2^k:Nat)+↑(2^k:Nat)=v by omega,show v+↑(2^k:Nat)-↑(2^k:Nat)=v by omega,
   show v-↑(2^k:Nat)-↑(2^k:Nat)=v-↑(2^k*2:Nat) by omega,
   show v+↑(2^k:Nat)+↑(2^k:Nat)=v+↑(2^k*2:Nat) by omega]
  exact (by decide +kernel:∀ a b c:Bool,((a^^b)^^(b^^c))=(a^^c)) _ _ _
lemma L_full (k:Nat) (v:Int)
  (h:v<↑(2^k:Nat)) (j:-↑(2^k:Nat)< v) (hp:v%2=(↑(2^k-1:Nat):Int)%2):
  L (2^k-1) v=true:=by
 induction k generalizing v with
 | zero =>
  have hz:v=0:=by simp at h j;omega
  rw [hz]
  decide
 | succ k ih =>
  rw [Nat.pow_succ] at h j hp ⊢
  have ht:0<2^k:=Nat.pow_pos (by decide)
  rw [show 2^k*2-1=2^k-1+2^k by omega,L_pow]
  by_cases hv:0< v
  · rw [ih _ (by omega) (by omega) (by omega),L_ext _ _ (by omega)]
    decide
  · rw [L_ext _ (v-↑(2^k:Nat)) (by omega),ih _ (by omega) (by omega) (by omega)]
    decide
lemma start_row (k K:Nat) (hk:K=2^(k+1)) (v:Int)
  (h:v<= K) (j:-(K:Int)<= v):
  D (2*(K-1)) (↑(K-1:Nat)) v=B v:=by
 have he:K%2=0:=by rw [hk,Nat.pow_succ];omega
 have ht:0< K:=by rw [hk];exact Nat.pow_pos (by decide)
 by_cases ho:v%2=0
 · have hp:=L_parity (K-1) v (by omega)
   simp only [L,Bool.not_eq_false'] at hp
   rw [hp,B,decide_eq_true ho]
 · have hp:=L_full (k+1) v (by omega) (by omega) (by omega)
   rw [← hk] at hp
   simp only [L,Bool.not_eq_true'] at hp
   rw [hp,B,decide_eq_false ho]
lemma quiet (t:Nat) (u v:Int)
  (hm:(D t u v&&D t u (v-1))=false)
  (hp:(D t u v&&D t u (v+1))=false):
  D (t+2) u v=!D (t+1) u v:=by
 rw [evolve]
 have z1:F t (u-1) (v-1)=false:=by
  simp only [F,show u-1+1=u by omega,show v-1+1=v by omega]
  grind
 have z2:F t u v=false:=by
  unfold F
  grind
 have z3:F t u (v-1)=false:=by
  simp only [F,show v-1+1=v by omega]
  grind
 have z4:F t (u-1) v=false:=by
  simp only [F,show u-1+1=u by omega]
  grind
 rw [z1,z2,z3,z4]
 simp
lemma next_row (k K:Nat) (hk:K=2^(k+1)) (v:Int)
  (h:v<= K) (j:-(K:Int)<= v):
  D (2*(K-1)+1) (↑(K-1:Nat)) v=!B v:=by
 have ht:1< K:=by
  have hp:0<2^k:=Nat.pow_pos (by decide)
  rw [hk,Nat.pow_succ]
  omega
 have off:D (2*(K-1)-1) (↑(K-1:Nat)) v=false:=by
  rw [exterior _ _ _ (by omega)]
  exact decide_eq_false (show ¬(↑(2*(K-1)-1:Nat):Int)%2=0 by omega)
 rw [show 2*(K-1)+1=(2*(K-1)-1)+2 by omega,
  quiet _ _ _ (by rw [off];rfl) (by rw [off];rfl),
  show 2*(K-1)-1+1=2*(K-1) by omega,start_row k K hk v h j]
def Ins (K t:Nat) (v:Int):=(t:Int)+2*v<4*K/\(t:Int)-2*v<4*K
lemma together (x y:Int) (h:x%2≠y%2):(B x&&B y)=false:=by
 rw [B_opp h]
 simp
end Front137
namespace Front137
lemma A_neg_x (t:Nat) (x y:Int):A t (-x) y=A t x y:=by
 induction t generalizing x y with
 | zero => simp [A,cell]
 | succ t ih =>
  rw [localEq,localEq t x y,show -x-1=-(x+1) by omega,
   show -x+1=-(x-1) by omega,ih x y,ih (x+1) y,ih (x-1) y,
   ih x (y+1),ih x (y-1)]
  exact (by decide +kernel :
   ∀ b l r u v:Bool,raw b r l u v=raw b l r u v) _ _ _ _ _
lemma A_swap (t:Nat) (x y:Int):A t y x=A t x y:=by
 induction t generalizing x y with
 | zero => simp [A,cell,and_comm]
 | succ t ih =>
  rw [localEq,localEq t x y,ih x y,ih x (y-1),ih x (y+1),
   ih (x+1) y,ih (x-1) y]
  exact (by decide +kernel :
   ∀ b l r u v:Bool,raw b v u r l=raw b l r u v) _ _ _ _ _
lemma A_neg_y (t:Nat) (x y:Int):A t x (-y)=A t x y:=by
 rw [A_swap t (-y) x,A_neg_x,A_swap t x y]
lemma D_swap (t:Nat) (u v:Int):D t v u=D t u v:=by
 unfold D
 rw [show v+u=u+v by omega,show v-u=-(u-v) by omega,A_neg_y]
lemma D_neg_v (t:Nat) (u v:Int):D t u (-v)=D t u v:=by
 unfold D
 rw [show u + -v=u-v by omega,show u - -v=u+v by omega,A_swap t (u+v) (u-v)]
lemma F_swap (t:Nat) (u v:Int):F t v u=F t u v:=by
 unfold F
 rw [D_swap t u v,D_swap t u (v+1),D_swap t (u+1) v,D_swap t (u+1) (v+1)]
 grind
lemma F_neg_v (t:Nat) (u v:Int):F t u (-v-1)=F t u v:=by
 unfold F
 rw [show -v-1+1=-v by omega,show -v-1=-(v+1) by omega,
  D_neg_v,D_neg_v,D_neg_v,D_neg_v]
 grind
lemma D_step_zero_v (t:Nat) (u:Int):
  D (t+2) u 0=!D (t+1) u 0:=by
 rw [evolve,show (0:Int)-1=-0-1 by omega,F_neg_v,F_neg_v]
 exact (by decide +kernel :
  ∀ a b c:Bool,((!a)^^b^^c^^c^^b)=!a) _ _ _
lemma D_zero_v (t:Nat) (u:Int) (h:u≠0):D t u 0=B t:=by
 induction t with
 | zero => exact exterior _ _ _ (by omega)
 | succ t ih =>
  cases t with
  | zero => exact exterior _ _ _ (by omega)
  | succ t =>
   rw [D_step_zero_v,ih]
   exact (B_opp (by omega)).symm
lemma D_origin (t:Nat):D t 0 0=!B t:=by
 induction t with
 | zero => decide
 | succ t ih =>
  cases t with
  | zero => decide
  | succ t =>
   rw [D_step_zero_v,ih,Bool.not_not]
   exact B_opp (by omega)
lemma axis_even (t:Nat) (u:Int):A t (2*u) 0=!D t u u:=by
 rw [D,Bool.not_not,show u+u=2*u by omega,show u-u=0 by omega]
lemma axis_odd (t:Nat) (u:Int):A (t+1) (2*u+1) 0=F t u u:=by
 rw [← face_eq,show u+u=2*u by omega,show u-u=0 by omega]
lemma F_diag (t:Nat) (u:Int):
  F t u u=(D t u u&&D t (u+1) u&&D t (u+1) (u+1)):=by
 rw [F,D_swap t (u+1) u]
 grind
lemma evolve_congr (t s:Nat) (u v x y:Int)
  (hm:D (t+1) u v=D (s+1) x y)
  (hf:∀ i j:Int,-1<= i->i<=0->-1<= j->j<=0 ->
   F t (u+i) (v+j)=F s (x+i) (y+j)):
  D (t+2) u v=D (s+2) x y:=by
 have h₁:=hf (-1) (-1) (by decide) (by decide) (by decide) (by decide)
 have h₂:=hf 0 0 (by decide) (by decide) (by decide) (by decide)
 have h₃:=hf 0 (-1) (by decide) (by decide) (by decide) (by decide)
 have h₄:=hf (-1) 0 (by decide) (by decide) (by decide) (by decide)
 simp only [Int.add_zero,← Int.sub_eq_add_neg] at h₁ h₂ h₃ h₄
 rw [evolve,evolve s,hm,h₁,h₂,h₃,h₄]
end Front137
namespace OMA.S_oeis_a279141
lemma same_seed:cell 137=Front137.A:=by
 funext t x y
 induction t generalizing x y with
 | zero => rfl
 | succ t ih =>
  rw [cell,Front137.localEq]
  simp only [ih,Front137.raw]
lemma xReflection:R137.ReflX cell:=by
 unfold R137.ReflX
 rw [same_seed]
 exact fun n x _ => Front137.A_neg_x n x 0
open PowerSeries in
lemma of_profile (h:R137.Prof Front137.cell):
  (∀ n:ℕ,16<= n->(a n:ℚ)=-a (n-1)+a (n-3)+a (n-4)+100000000*a (n-8)+100000000*a (n-9)-100000000*a (n-11)-100000000*a (n-12)) /\
  (PowerSeries.mk (fun n => (a n:ℚ))*(100000000*X^12+100000000*X^11-100000000*X^9-100000000*X^8-X^4-X^3+X+1:PowerSeries ℚ)=-11100*X^15-1000*X^14+111000000*X^13+10000000*X^12+11100*X^9+1001000*X^8+1000000*X^7+1010000*X^6+10000*X^5+10100*X^4+100*X^3+101*X^2+X+1):=by
 have hp:R137.Prof cell:=by
  unfold R137.Prof
  rw [same_seed]
  exact h
 exact AxisGF.done141 a (R137.start141_proof cell hp xReflection)
  (R137.rec141_proof cell hp xReflection)
end OMA.S_oeis_a279141
namespace ABr
open Front137
abbrev Gr:=Int->Int->Int->Bool
def small (a:Int):Int:=if a<8 then a else 8+a%8
def low (P:Gr) (g a h:Int):Bool:=
 if g<0 then B g else P (2*small a+g) (small a) (small a-h)
def LowProfile (P:Gr):Prop:=
 ∀ (t:Nat) (a h:Int),0<= h->h<=5->h<= a->D t a (a-h)=low P (t-2*a) a h
def face (X:Gr) (t i j:Int):Bool:=
 X t i j&&X t (i+1) j&&X t i (j+1)&&X t (i+1) (j+1)
def Step (X:Gr) (t i j:Int):Prop:=
 X (t+2) i j=((!X (t+1) i j)^^face X t (i-1) (j-1)^^face X t i j ^^
  face X t i (j-1)^^face X t (i-1) j)
def close (P Q:Gr) (s i j:Int):Bool:=
 if i=-2 then low P (s+4) 14 (i-j)
 else if i=-1 then (if j=-1 then low P (s+2) 15 0 else B (s+j))
 else Q s i j
def near (P Q:Gr) (s i j:Int):Bool:=
 if j<= i then close P Q s i j else close P Q s j i
structure Tables (P Q:Gr):Prop where
 swap (t i j:Int):P t i j=P t j i
 origin (t:Int):0<= t->P t 0 0=!B t
 zero (t i:Int):0<= t->1<= i->i<=14->P t i 0=B t
 start (t i j:Int):0<= t->t<=1->1<= j->j<= i->i<=14->P t i j=B t
 interior (t i j:Int):0<= t->1<= j->j<= i->i<=14->Step P t i j
 edge (t j:Int):0<= t->0<= j->j<=14->P t 15 j=(if t<30 then B t else B (t+j))
 diag (t:Int):0<= t->t<30->P t 15 15=B t
 first (s:Int): -2<= s->s <= -1->low P (s+2) 15 0=B (s-1)
 border (s j:Int): -2<= s->-2<= j->j <= -1->Step (near P Q) s (-1) j
 cap (g i h:Int):0<= g->0<= i->0<= h->h<=5->2*i-h<=3 ->
  Q (2*i+g) i (i-h)=low P g (16+i) h
 lift (g i h:Int):0<= g->0<= i->i<8->0<= h->h<=5->4<=2*i-h ->
  low P g i h=low P g (16+i) h
end ABr
namespace ABr
open Front137
def Scale (K:Int):Prop:=16<= K/\K%8=0 /\ ∃ k:Nat,K=↑(2^(k+1):Nat)
def rowV (P:Gr) (s j:Int):Bool:=
 if s < -2 then B s else if j=-1 then low P (s+2) 15 0 else B (s+j)
def Row (P:Gr) (t:Nat):Prop:=
 ∀ K j:Int,Scale K->-K<= j->j <= -1 ->
  D t (K-1) (K+j)=rowV P (t-2*K) j
def Small (P:Gr) (t:Nat):Prop:=
 ∀ a h:Int,0<= h->h<=5->h<= a ->
  D t a (a-h)=low P (t-2*a) a h
def Chamber (K i j:Int):Prop:=
 0<= i/\i<= K-2/\1-K<= j/\j<= i/\i+j<=3
def Copy (K i j:Int):Prop:=i<= K-1/\j<= i/\4<= i+j
def refGrid (P:Gr) (s i j:Int):Bool:=
 let v:=if j<0 then -j else j
 if i< v then low P (s-2*v) v (v-i) else low P (s-2*i) i (i-v)
structure Chambers (P Q:Gr) (W:Int->Gr):Prop where
 swap (K s i j:Int):Scale K->-2<= s->W K s i j=W K s j i
 start (K s i j:Int):Scale K->-2<= s->s <= -1->Chamber K i j->W K s i j=B s
 evolve (K s i j:Int):Scale K->-2<= s->Chamber K i j->Step (W K) s i j
 left (K s j:Int):Scale K->-2<= s->-K<= j->j <= -1 ->
  W K s (-1) j=rowV P s j
 bottom (K s i:Int):Scale K->-2<= s->0<= i->i<= K-1->W K s i (-K)=B s
 right (K s j:Int):Scale K->-2<= s->-K<= j->j<=6-K ->
  W K s (K-1) j=if s<2*K-2 then B s else B (s+j)
 top (K s i j:Int):Scale K->-2<= s->0<= i->i<= K-2->j<= i ->
  4<= i+j->i+j<=5->W K s i j=refGrid P s i j
 cap (K s i j:Int):Scale K->-2<= s->Chamber K i j->-6<= j->W K s i j=Q s i j
 seam (K s i j:Int):Scale K->-2<= s->1<= i->i<= K-2->j<= i ->
  2<= i+j->i+j<=3->face (W K) s i j=face (refGrid P) s i j
def Central (P:Gr) (t:Nat):Prop:=
 ∀ i j:Int,0<= j->j<= i->i<=15->D t i j=P t i j
def Matches (W:Int->Gr) (t:Nat):Prop:=
 ∀ K i j:Int,Scale K->Chamber K i j->-2<= (t:Int)-2*K ->
  D t (K+i) (K+j)=W K (t-2*K) i j
def Translates (t:Nat):Prop:=
 ∀ K i j:Int,Scale K-> Copy K i j->2*K<= (t:Int) ->
  D t (K+i) (K+j)=D ((t:Int)-2*K).toNat i j
structure Stage (P:Gr) (W:Int->Gr) (t:Nat):Prop where
 row:Row P t
 central:Central P t
 matchesW:Matches W t
 translates:Translates t
 small:Small P t
end ABr
namespace ABr
def Pdata:Nat:=0x4924a955555555555555555555aaaaa955555555555555555555aaaaa955555555555555555555aaaaa955555555555555555555aaaaa955555555555555555555aaaaa955555555555555555555aaaaa955555555555555555555aaaaa955555555555555555555aaaa4a5555555555549555555524925555555552492a95555555aaaaaa5555555aaaaa555555555555555555555aaaaa55555555aaaaaa5555555aaaaa955555555555555555555aaaaa95555555aaaaaa5555555aaaaa555555555555555555555aaaa4a955555524925555555552492aa95555555555555555555aaaaa555555555555555555555aaaaa555555555555555555555aaaaaa95555555555555555555aaaaaa95555555555555555555aaa95555555555555555555555924924a5555559249249555555aaaaaa5555555aaaaa955555555555555555555aaaaa95555555aaaaaa555555524924a955555524924aa55555555552a5555555554aaa555555555492555555555555555555555924924a9555555555555555555aaaaaaa9555555555555555555aaaaaaa955555555555555555524924aa9555552492495555555aaaaa55555555aaaaa55555555aaaaa955555555555555555555aaaaaa4a5555555555549555554924925555555492492a955555aaaaaaaa555555555552555555aaaaa925555555555255555555554aa55555555a9492955555555555555555555aaaaaa4a955554924925555555492492aa955555555555555555aaaaaaa555555aaaaaaa5555555524925555555aaa49255555555529555555555555555555555524924924a55552492492495555aaaaaaaa55555555555295555555555525555555524929555555aaa4925555555a92aa95555555555555555555524924924a95555555555555555aaaaaaaaa95555555555555555aaaaaaaaa95555555555555555aaaaaaaaa95555555555555555aaaaaaaa4a5555555555549555924924925555592492492a9555aaaaaaaaaa555aaaaaaaaa55555555555555555aaaaaaaa4a955924924925555592492492aa9555555555555555aaaaaaaaa555555555555555554924924924a554924924924955aaaaaaaaaa555aaaaaaaaa955555555555555554924924924a955555555555555aaaaaaaaaaa955555555555555aaaaaaaaaa4a555555555554955555555555555aaaaaaaaaa4a95555555555555aaaaaaaaaaaaa
def Qdata:Nat:=0x55555555500000000000000000000000000000000000000000000000000002a52aaaaaaaa9555550000000000000000000000000000000000000000000155555555555552aaad555555550000000000000000000000000000000000055554aaab55555555555552aaaaaaaa955500000000000000000000000000555555555555554aab555555555555552aad5555555500000000000000000155552aaaaaaaa9555249254aaa4924aa556aaa54aaaaaaaa95550000000015555555555555552ad555555552492554aa4924955555554aaaad4aa95555aaaaaa4aa9249255552492552aaaaaaaa95aaaaa92aaaaaa92556aaa4aaaaaaaa9555555555254a92492555524925552d555555555555552aaaaaaaa556a4924aaad492495550000000004924924a492492492aaaaaaa95aaaaa94ab555552556a49252aaaa9249555
def Pindex (x y:Nat):Nat:=
 let a:=max x y
 a*(a+1)/2+min x y
def Ptime (t:Int):Int:=if t<46 then t else 46+(t-46)%6
def Qtime (s:Int):Int:=if s<27 then s else 27+(s-27)%6
def P (t u v:Int):Bool:=
 Pdata.testBit (52*Pindex u.natAbs v.natAbs+(Ptime t).toNat)
def Q (s i j:Int):Bool:=
 Qdata.testBit (35*(8*i+j+6).toNat+(Qtime s+2).toNat)
lemma P_swap (t u v:Int):P t u v=P t v u:=by
 simp only [P,Pindex,Nat.max_comm u.natAbs v.natAbs,Nat.min_comm u.natAbs v.natAbs]
lemma P_per (t u v:Int) (ht:46<= t):P (t+6) u v=P t u v:=by
 have h:Ptime (t+6)=Ptime t:=by unfold Ptime;split<;>split<;>omega
 unfold P
 rw [h]
lemma Q_per (s i j:Int) (hs:27<= s):Q (s+6) i j=Q s i j:=by
 have h:Qtime (s+6)=Qtime s:=by unfold Qtime;split<;>split<;>omega
 unfold Q
 rw [h]
end ABr
namespace ABit
def rule (a b c d e f g h i cen:Bool):Bool:=
 ((!cen)^^(g&&h&&d&&e)^^(e&&f&&b&&c)
  ^^ (h&&i&&e&&f)^^(d&&e&&a&&b))
def flux (a b c d e f g h i cen:Nat):Nat:=
 cen ^^^ (g &&& h &&& d &&& e) ^^^ (e &&& f &&& b &&& c)
  ^^^ (h &&& i &&& e &&& f) ^^^ (d &&& e &&& a &&& b)
lemma flux_bit (a b c d e f g h i cen k:Nat):
  (!(flux a b c d e f g h i cen).testBit k) =
  rule (a.testBit k) (b.testBit k) (c.testBit k)
   (d.testBit k) (e.testBit k) (f.testBit k)
   (g.testBit k) (h.testBit k) (i.testBit k) (cen.testBit k):=by
 simp only [flux,rule,Nat.testBit_xor,Nat.testBit_and,← Bool.true_xor,Bool.xor_assoc]
def mix (mask inner edge:Nat):Nat:=
 edge ^^^ (mask &&& (edge ^^^ inner ^^^ mask))
lemma mix_bit (mask inner edge k:Nat):
  (mix mask inner edge).testBit k =
   if mask.testBit k then !inner.testBit k else edge.testBit k:=by
 simp only [mix,Nat.testBit_xor,Nat.testBit_and]
 cases mask.testBit k<;>cases inner.testBit k<;>cases edge.testBit k<;>rfl
def advance (mask old now edge:Nat):Nat:=
 mix mask (flux (old <<<19) (old <<<18) (old <<<17)
  (old <<<1) old (old >>>1)
  (old >>>17) (old >>>18) (old >>>19) now) edge
lemma advance_inside (mask old now edge k:Nat)
  (h:mask.testBit k=true) (hlo:19<= k):
  (advance mask old now edge).testBit k =
   rule (old.testBit (k-19)) (old.testBit (k-18)) (old.testBit (k-17))
    (old.testBit (k-1)) (old.testBit k) (old.testBit (k+1))
    (old.testBit (k+17)) (old.testBit (k+18)) (old.testBit (k+19)) (now.testBit k):=by
 unfold advance
 rw [mix_bit,if_pos h,flux_bit]
 simp only [Nat.testBit_shiftLeft,Nat.testBit_shiftRight,hlo,show k>=18 by omega,
  show k>=17 by omega,show k>=1 by omega,decide_true,Bool.true_and,
  Nat.add_comm 1 k,Nat.add_comm 17 k,Nat.add_comm 18 k,Nat.add_comm 19 k]
def check (mask a b c d e f g h i:Nat):Bool:=
 ((flux a b c d e f g h i (e >>>1) ^^^ (e >>>2)) &&& mask) == mask
lemma check_step {mask a b c d e f g h i:Nat}
  (ok:check mask a b c d e f g h i=true) (k:Nat)
  (sel:mask.testBit k=true):
  e.testBit (k+2)=rule (a.testBit k) (b.testBit k) (c.testBit k)
   (d.testBit k) (e.testBit k) (f.testBit k)
   (g.testBit k) (h.testBit k) (i.testBit k) (e.testBit (k+1)):=by
 unfold check at ok
 have hk:=congrArg (fun w:Nat => w.testBit k) (eq_of_beq ok)
 simp only [Nat.testBit_and,sel,Bool.and_true,Nat.testBit_xor,Nat.testBit_shiftRight,
  Nat.add_comm 2 k] at hk
 rw [← Nat.add_comm 1 k,← Nat.testBit_shiftRight (i:=1) (j:=k) e,← flux_bit]
 exact (show ∀ x y:Bool,(x^^y)=true->y=!x by decide) _ _ hk
def lowMask (n:Nat):Nat:=(1 <<< n)-1
lemma lowMask_bit (n k:Nat):(lowMask n).testBit k=decide (k< n):=by
 rw [lowMask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
lemma check_prefix {len a b c d e f g h i:Nat}
  (ok:check (lowMask len) a b c d e f g h i=true) (k:Nat) (hk:k< len):
  e.testBit (k+2)=rule (a.testBit k) (b.testBit k) (c.testBit k)
   (d.testBit k) (e.testBit k) (f.testBit k)
   (g.testBit k) (h.testBit k) (i.testBit k) (e.testBit (k+1)):=by
 exact check_step ok k (by rw [lowMask_bit,decide_eq_true hk])
def reps (p m:Nat):Nat:=lowMask (m*p)/lowMask p
lemma mask_succ (p m:Nat):
  lowMask ((m+1)*p)=2^p*lowMask (m*p)+lowMask p:=by
 simp only [lowMask,Nat.shiftLeft_eq,Nat.one_mul,Nat.succ_mul m p,Nat.pow_add',
  Nat.mul_sub,Nat.mul_one]
 have h1:=Nat.two_pow_pos p
 have h2:2^p<=2^p*2^(m*p):=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
 omega
lemma reps_exact (p m:Nat):reps p m*lowMask p=lowMask (m*p):=by
 apply Nat.div_mul_cancel
 induction m with
 | zero => simp [lowMask]
 | succ m ih =>
  rw [mask_succ]
  exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd ih _) (Nat.dvd_refl _)
lemma reps_succ {p:Nat} (hp:0< p) (m:Nat):
  reps p (m+1)=2^p*reps p m+1:=by
 have h:0< lowMask p:=by
  rw [lowMask,Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
 apply Nat.eq_of_mul_eq_mul_right h
 rw [reps_exact,mask_succ,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,reps_exact]
lemma cycle_bit {p w:Nat} (hp:0< p) (hw:w<2^p) (m t:Nat) (ht:t< m*p):
  (reps p m*w).testBit t=w.testBit (t%p):=by
 induction m generalizing t with
 | zero => simp at ht
 | succ m ih =>
  rw [reps_succ hp,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.testBit_two_pow_mul_add _ hw]
  by_cases h:t< p
  · rw [if_pos h,Nat.mod_eq_of_lt h]
  · rw [if_neg h,Nat.mod_eq_sub_mod (show t>= p by omega)]
    rw [Nat.succ_mul] at ht
    exact ih _ (by omega)
structure Wave where
 cut:Nat
 period:Nat
 data:Nat
def Wave.bit (v:Wave) (t:Nat):Bool:=
 v.data.testBit (if t< v.cut then t else v.cut+(t-v.cut)%v.period)
def Wave.word (v:Wave) (n:Nat):Nat:=
 let tail:=(v.data >>> v.cut)%(1 <<< v.period)
 ((reps v.period (n/v.period+1)*tail) <<< v.cut)+v.data%(1 <<< v.cut)
lemma Wave.word_bit (v:Wave) (hp:0< v.period) (n t:Nat) (ht:t< n):
  (v.word n).testBit t=v.bit t:=by
 simp only [Wave.word,Wave.bit,Nat.shiftLeft_eq,Nat.one_mul]
 rw [Nat.mul_comm _ (2^v.cut),Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
 by_cases h:t< v.cut
 · rw [if_pos h,if_pos h,Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
 · have ht':t-v.cut< (n/v.period+1)*v.period:=by
    have hdiv:=Nat.mod_add_div' n v.period
    have hm:=Nat.mod_lt n hp
    rw [Nat.succ_mul]
    omega
   rw [if_neg h,if_neg h,cycle_bit hp (Nat.mod_lt _ (Nat.two_pow_pos _)) _ _ ht',
    Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt _ hp),Bool.true_and,Nat.testBit_shiftRight]
lemma Wave.periodic (v:Wave) {t L:Nat} (ht:v.cut<= t) (hd:v.period ∣ L):
  v.bit (t+L)=v.bit t:=by
 rcases hd with ⟨k,rfl⟩
 unfold Wave.bit
 rw [if_neg (by omega),if_neg (by omega),show t+v.period*k-v.cut=t-v.cut+v.period*k by omega,
  Nat.add_mul_mod_self_left]
lemma of_period {H L:Nat} (hL:0< L) (P:Nat->Prop)
  (init:∀ t,t< H+L->P t) (step:∀ t,H<= t->P t->P (t+L)) (t:Nat):P t:=by
 induction t using Nat.strongRecOn with
 | ind t ih =>
  by_cases h:t< H+L
  · exact init t h
  · have h':=step (t-L) (by omega) (ih _ (by omega))
    rwa [Nat.sub_add_cancel (by omega:L<= t)] at h'
def Wave.compat (H L:Nat) (v:Wave):Bool:=
 decide (v.cut<= H/\0< v.period/\v.period ∣ L)
def checkWaves (H L:Nat) (a b c d e f g h i:Wave):Bool:=
 let n:=H+L+2
 decide (0< L)&&a.compat H L&&b.compat H L&&c.compat H L
  && d.compat H L&&e.compat H L&&f.compat H L&&g.compat H L
  && h.compat H L&&i.compat H L
  && check (lowMask (H+L)) (a.word n) (b.word n) (c.word n) (d.word n)
   (e.word n) (f.word n) (g.word n) (h.word n) (i.word n)
lemma checkWaves_sound {H L:Nat} {a b c d e f g h i:Wave}
  (ok:checkWaves H L a b c d e f g h i=true) (t:Nat):
  e.bit (t+2)=rule (a.bit t) (b.bit t) (c.bit t) (d.bit t) (e.bit t)
   (f.bit t) (g.bit t) (h.bit t) (i.bit t) (e.bit (t+1)):=by
 simp only [checkWaves,Bool.and_eq_true,Wave.compat,decide_eq_true_eq] at ok
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL,ha⟩,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩,hz⟩:=ok
 refine of_period (H:=H) hL (fun u => e.bit (u+2) =
   rule (a.bit u) (b.bit u) (c.bit u) (d.bit u) (e.bit u)
    (f.bit u) (g.bit u) (h.bit u) (i.bit u) (e.bit (u+1))) ?_ ?_ t
 · intro u hu
   have ht:=check_prefix hz u hu
   have h0:u< H+L+2:=by omega
   rw [e.word_bit he.2.1 (H+L+2) (u+2) (by omega),a.word_bit ha.2.1 _ _ h0,
    b.word_bit hb.2.1 _ _ h0,c.word_bit hc.2.1 _ _ h0,d.word_bit hd.2.1 _ _ h0,
    e.word_bit he.2.1 _ _ h0,f.word_bit hf.2.1 _ _ h0,g.word_bit hg.2.1 _ _ h0,
    h.word_bit hh.2.1 _ _ h0,i.word_bit hi.2.1 _ _ h0,
    e.word_bit he.2.1 (H+L+2) (u+1) (by omega)] at ht
   exact ht
 · intro u hu hstep
   rw [show u+L+2=u+2+L by omega,show u+L+1=u+1+L by omega,
    e.periodic (by omega:e.cut<= u+2) he.2.2,a.periodic (Nat.le_trans ha.1 hu) ha.2.2,
    b.periodic (Nat.le_trans hb.1 hu) hb.2.2,c.periodic (Nat.le_trans hc.1 hu) hc.2.2,
    d.periodic (Nat.le_trans hd.1 hu) hd.2.2,e.periodic (Nat.le_trans he.1 hu) he.2.2,
    f.periodic (Nat.le_trans hf.1 hu) hf.2.2,g.periodic (Nat.le_trans hg.1 hu) hg.2.2,
    h.periodic (Nat.le_trans hh.1 hu) hh.2.2,i.periodic (Nat.le_trans hi.1 hu) hi.2.2,
    e.periodic (by omega:e.cut<= u+1) he.2.2]
   exact hstep
def trajectory (mask:Nat) (correction:Nat->Nat):Nat->Nat × Nat:=
 Nat.rec (motive:=fun _ => Nat × Nat) (mask,0) fun t pair =>
  (pair.2,advance mask pair.1 pair.2 0 ^^^ correction t)
def frame (mask:Nat) (correction:Nat->Nat) (t:Nat):Nat:=
 (trajectory mask correction t).1
lemma frame_step (mask:Nat) (c:Nat->Nat) (t:Nat):
 frame mask c (t+2)=advance mask (frame mask c t) (frame mask c (t+1)) 0 ^^^ c t:=rfl
lemma frame_inside {mask:Nat} {c:Nat->Nat} (t k:Nat)
  (h:mask.testBit k=true) (hlo:19<= k) (hc:(c t).testBit k=false):
  let old:=frame mask c t
  (frame mask c (t+2)).testBit k =
   rule (old.testBit (k-19)) (old.testBit (k-18)) (old.testBit (k-17))
    (old.testBit (k-1)) (old.testBit k) (old.testBit (k+1))
    (old.testBit (k+17)) (old.testBit (k+18)) (old.testBit (k+19))
    ((frame mask c (t+1)).testBit k):=by
 rw [frame_step,Nat.testBit_xor,hc,Bool.xor_false,advance_inside _ _ _ _ k h hlo]
def repeats (mask:Nat) (c:Nat->Nat) (H L:Nat):Bool:=
 let x:=trajectory mask c (H+L)
 let y:=trajectory mask c H
 x.1 == y.1&&x.2 == y.2
lemma trajectory_periodic {mask H L:Nat} {c:Nat->Nat}
  (h:repeats mask c H L=true)
  (hc:∀ t,H<= t->c (t+L)=c t) (t:Nat) (ht:H<= t):
  trajectory mask c (t+L)=trajectory mask c t:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le ht
 clear ht
 induction j with
 | zero =>
  simp only [repeats,Bool.and_eq_true,beq_iff_eq] at h
  exact Prod.ext h.1 h.2
 | succ j ih =>
  let t:=H+j
  have ht:H<= t:=Nat.le_add_right _ _
  rw [Nat.add_succ,Nat.succ_add]
  change ((trajectory mask c (t+L)).2,
   advance mask (trajectory mask c (t+L)).1 (trajectory mask c (t+L)).2 0 ^^^ c (t+L)) =
   ((trajectory mask c t).2,advance mask (trajectory mask c t).1 (trajectory mask c t).2 0 ^^^ c t)
  rw [ih,hc t ht]
lemma frame_periodic {mask H L:Nat} {c:Nat->Nat}
  (h:repeats mask c H L=true)
  (hc:∀ t,H<= t->c (t+L)=c t) (t:Nat) (ht:H<= t):
  frame mask c (t+L)=frame mask c t:=
 congrArg Prod.fst (trajectory_periodic h hc t ht)
def stack (f:Nat->Nat):Nat->Nat->Nat
 | _,0 =>0
 | b,m+1 => (stack f (b+1) m <<<325)+f b%(1 <<<324)
def lane (f:Nat->Nat) (b n k:Nat):Nat:=
 ((stack f b n >>> k) &&& reps 325 n)%lowMask 324
lemma isolate (x y k n:Nat) (hk:k<324):
  (((2^325*x+y%2^324) >>> k) &&& reps 325 (n+1)) =
   2^325*((x >>> k) &&& reps 325 n)+(y.testBit k).toNat:=by
 have hy:y%2^324<2^325:=
  Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 324)) (by decide +kernel)
 have h1:1<2^325:=by decide +kernel
 have hd:(y.testBit k).toNat<2^325:=
  Nat.lt_of_lt_of_le (Bool.toNat_lt _) (by decide +kernel)
 rw [reps_succ (by decide:0<325)]
 apply Nat.eq_of_testBit_eq
 intro j
 rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_mul_add x hy (k+j),
  Nat.testBit_two_pow_mul_add (reps 325 n) h1 j,Nat.testBit_two_pow_mul_add ((x >>> k) &&& reps 325 n) hd j]
 by_cases h:j<325
 · rw [if_pos h,if_pos h]
   by_cases hz:j=0
   · subst j
     simp only [Nat.add_zero,if_pos (show k<325 by omega),Nat.testBit_mod_two_pow,
      decide_eq_true hk,Bool.true_and,Nat.testBit_one_zero,Bool.and_true,
      Nat.testBit_bool_toNat,decide_true]
   · have hj:Nat.testBit 1 j=false:=by
      apply Bool.eq_false_iff.mpr
      exact fun e => hz (Nat.testBit_one_eq_true_iff_self_eq_zero.mp e)
     rw [hj,Bool.and_false,Nat.testBit_bool_toNat,decide_eq_false hz,Bool.false_and]
 · rw [if_neg h,if_neg h,if_neg (show ¬ k+j<325 by omega),Nat.testBit_and,
   Nat.testBit_shiftRight,show k+j-325=k+(j-325) by omega]
lemma fold_step {A M:Nat} (ha:A%M=2) (hb:2%M=2) (x d:Nat):
  (A*x+d)%M=(2*(x%M)+d)%M:=by
 rw [Nat.add_mod,Nat.mul_mod,ha,Nat.add_mod (2*(x%M)) d,Nat.mul_mod 2,hb,Nat.mod_mod]
lemma lane_spec (f:Nat->Nat) (b n k:Nat) (hk:k<324) (hn:n<=256):
  lane f b n k<2^n /\
  ∀ t,t< n->(lane f b n k).testBit t=(f (b+t)).testBit k:=by
 induction n generalizing b with
 | zero =>
  simp [lane,stack,Nat.zero_shiftRight]
 | succ n ih =>
  obtain ⟨hbound,hbits⟩:=ih (b+1) (by omega)
  have hx:2*lane f (b+1) n k+((f b).testBit k).toNat<2^(n+1):=by
   have hlt:=Bool.toNat_lt ((f b).testBit k)
   rw [Nat.pow_succ]
   omega
  have small:2^(n+1)< lowMask 324:=
   Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide:0<2) hn) (by decide +kernel)
  have e:lane f b (n+1) k =
    2*lane f (b+1) n k+((f b).testBit k).toNat:=by
   unfold lane
   rw [stack,Nat.shiftLeft_eq,show (1:Nat) <<<324=2^324 by decide +kernel,
    Nat.mul_comm (stack f (b+1) n) (2^325),
    isolate _ _ _ _ hk,fold_step (by decide +kernel:2^325%lowMask 324=2)
     (by decide +kernel:2%lowMask 324=2)]
   exact Nat.mod_eq_of_lt (Nat.lt_trans hx small)
  rw [e]
  refine ⟨hx,?_⟩
  intro t ht
  have hb:((f b).testBit k).toNat<2^1:=Bool.toNat_lt _
  rw [show 2*lane f (b+1) n k=2^1*lane f (b+1) n k by rfl,
   Nat.testBit_two_pow_mul_add _ hb]
  cases t with
  | zero => rw [if_pos (by decide:0<1),Nat.testBit_bool_toNat,decide_eq_true (show (0:Nat)=0 by rfl),Bool.true_and,Nat.add_zero]
  | succ t =>
   rw [if_neg (by omega),Nat.succ_sub_one,hbits _ (by omega),
    show b+1+t=b+t.succ by omega]
def gather (f:Nat->Nat) (k:Nat):Nat->Nat->Nat
 | _,0 =>0
 | b,m+1 => (gather f k (b+256) m <<<256)+lane f b 256 k
lemma gather_bit (f:Nat->Nat) (k b m t:Nat) (hk:k<324) (ht:t< m*256):
  (gather f k b m).testBit t=(f (b+t)).testBit k:=by
 induction m generalizing b t with
 | zero => simp at ht
 | succ m ih =>
  obtain ⟨hbound,hbits⟩:=lane_spec f b 256 k hk (Nat.le_refl _)
  rw [gather,Nat.shiftLeft_eq,Nat.mul_comm _ (2^256),Nat.testBit_two_pow_mul_add _ hbound]
  by_cases h:t<256
  · rw [if_pos h,hbits _ h]
  · rw [if_neg h,ih _ _ (by omega),show b+256+(t-256)=b+t by omega]
end ABit
namespace ABr
open Front137
def stn (X:Gr) (s h i:Int):Prop:=
 X (s+2) h i=ABit.rule
  (X s (h-1) (i-1)) (X s (h-1) i) (X s (h-1) (i+1))
  (X s h (i-1)) (X s h i) (X s h (i+1))
  (X s (h+1) (i-1)) (X s (h+1) i) (X s (h+1) (i+1)) (X (s+1) h i)
lemma step_iff_stencil (X:Gr) (s i j:Int):
  Step X s i j↔stn (fun t h a => X t a (-h)) s (-j) i:=by
 simp only [Step,face,stn,ABit.rule,Int.neg_neg,
  show -(-j-1)=j+1 by omega,show -(-j+1)=j-1 by omega,
  show j-1+1=j by omega,show i-1+1=i by omega]
def sWord (i r:Int):Nat:=
 if r=2 then (if i%4=0 then 5 else if i%2=0 then 1 else 0)
 else if i%8=0 then 533 else if i%8=4 then 21 else if i%4=1 then 1 else 0
def seamQuad (g i r:Int):Bool:=
 low P g i r&&low P (g-2) (i+1) (r+1) &&
 low P g i (r+1)&&low P (g-2) (i+1) (r+2)
lemma ref_quad (s i j:Int) (hj:j <= -7) (hl:2<= i+j):
  face (refGrid P) s i j=seamQuad (s-2*i) i (i+j):=by
 have ref (x y:Int) (hn:y<0) (hm:2<= x+y):
   refGrid P s x y=low P (s-2*x) x (x+y):=by
  simp only [refGrid,if_pos hn,if_neg (show ¬x < -y by omega),
   show x - -y=x+y by omega]
 rw [face,ref _ _ (by omega) (by omega),ref _ _ (by omega) (by omega),
  ref _ _ (by omega) (by omega),ref _ _ (by omega) (by omega)]
 simp only [seamQuad,show s-2*(i+1)=s-2*i-2 by omega,
  show i+1+j=i+j+1 by omega,show i+(j+1)=i+j+1 by omega,
  show i+1+(j+1)=i+j+2 by omega]
lemma quad_shift (g i r:Int) (hi:8<= i):
  seamQuad g i r=seamQuad g (8+i%8) r/\sWord i r=sWord (8+i%8) r:=by
 constructor
 · have eq:small (8+i%8)=small i:=by unfold small;split<;>split<;>omega
   have eq':small (8+i%8+1)=small (i+1):=by unfold small;split<;>split<;>omega
   simp only [seamQuad,low,eq,eq']
 · simp only [sWord,show (8+i%8)%2=i%2 by omega,show (8+i%8)%4=i%4 by omega,
   show (8+i%8)%8=i%8 by omega]
lemma quad_six (g i r:Int) (hg:32<= g) (hi:8<= i):
  seamQuad (g+6) i r=seamQuad g i r:=by
 have per (s x y:Int) (hs:30<= s) (hx:8<= x):
   low P (s+6) x y=low P s x y:=by
  have hm:8<= small x:=by unfold small;split<;>omega
  simp only [low,if_neg (show ¬s+6<0 by omega),if_neg (show ¬s<0 by omega)]
  rw [show 2*small x+(s+6)=2*small x+s+6 by omega,P_per _ _ _ (by omega)]
 simp only [seamQuad,show g+6-2=g-2+6 by omega,per g i _ (by omega) hi,
  per (g-2) (i+1) _ (by omega) (by omega)]
lemma quad_table:∀ u:Fin 8,∀ e:Fin 2,∀ g:Fin 38,
  seamQuad g.val (8+(u.val:Int)) (2+(e.val:Int)) =
   (sWord (8+(u.val:Int)) (2+(e.val:Int))).testBit g.val:=by
 decide +kernel
lemma seam_done (i r:Int) (g:Nat) (hg:10<= g):
  (sWord i r).testBit g=false:=by
 have hm:sWord i r<2^10:=by unfold sWord;repeat' first | split | decide
 exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hg))
lemma quad_value (i r:Int) (hi:8<= i) (hl:2<= r) (hu:r<=3) (g:Nat):
  seamQuad g i r=(sWord i r).testBit g:=by
 induction g using Nat.strongRecOn with
 | ind g ih =>
  by_cases hg:g<38
  · obtain ⟨ha,hb⟩:=quad_shift g i r hi
    rw [ha,hb]
    have ht:=quad_table ⟨(i%8).toNat,by omega⟩ ⟨(r-2).toNat,by omega⟩ ⟨g,hg⟩
    simp only [show (↑(i%8).toNat:Int)=i%8 by omega,
     show 2+(↑(r-2).toNat:Int)=r by omega] at ht
    exact ht
  · have hp:=quad_six (↑(g-6:Nat)) i r (by omega) hi
    rw [show (↑(g-6:Nat):Int)+6=g by omega,ih (g-6) (by omega),seam_done _ _ _ (by omega)] at hp
    rw [hp,seam_done _ _ _ (by omega)]
lemma seam_ref (s i j:Int) (hj:j <= -7) (hl:2<= i+j) (hu:i+j<=3):
  face (refGrid P) s i j =
   if s<2*i then B s else (sWord i (i+j)).testBit (s-2*i).toNat:=by
 rw [ref_quad s i j hj hl]
 split
 · simp only [seamQuad,low,if_pos (show s-2*i<0 by omega),
    if_pos (show s-2*i-2<0 by omega),
    B_same (s:=s-2*i) (z:=s) (by omega),B_same (s:=s-2*i-2) (z:=s) (by omega)]
   cases B s<;>rfl
 · have hh:=quad_value i _ (by omega) hl hu (s-2*i).toNat
   rwa [show (↑(s-2*i).toNat:Int)=s-2*i by omega] at hh
end ABr
namespace ACmp
def atoms (i:Nat):Nat:=
 Nat.land 0x1ffff (Nat.shiftRight 0x4198014490182d5806ac08802410300a06300ca2819c0c0440141b0020505830b0034606019840644185004c6003281102033168000194500500561018d80c690186b14060508044424182118084801a20830280d54006a03140a180806081588088029419810024846a006d82186091112020400c088858180226c2460015000a880a080114008b401820284223088a2200490029403028805440015a85210025400560480850041b140c36801b418662406101402580440c1006080406d8111460983001540ac6004b4001e0050ff84000900318ff09801456302418360c0a0608830830c22060903050683628030918a0cc360988128cc141414050503102102b1801208c600194030a000d862322029108014244a86c35006b00886c6cc0486d8030d81140042004b0500508198a0505050111814181a0445012300664061610400318858000918003411442180d30302041145008c8140828605240080988049203210a108520524029048010802b0105180ac15100219818c60194c40810898c28aa301a10100310000d0105102880002c580c0202008c22441103082424014b00cc0ac025304b000b0c00a33082844140c014528033182801a06a031420c24348315050a00c042201b1862244408236c14901418c44400488201810481824005406c600c00828031801c1101800700030a018630c18060ac303018050c240a031a511066603606120a0b06040050814008082330063503048182203028090c0a061212306d0c090db140c36241406188a601a828804855000218c10801305061480ccc614090424514940600810040b1f400ffa06a0000089a000fd007fe81e800ff407d003fe806486c3008901300acc001418108041b08044906048848519024a010019002853112286000530185052942a2a6001a48943050e30004808518c0244146201941030c50021861414000884314a00628330c802858a02db110db0c618660c30c6186600421314a8066403161987400640600451a300c0054008404018d4086a063fe05fff87f8000849fff00ad918004a2820023051829884406a2805060018654018614006028a22c01260c812840948054090001a180a240604420180445402248110c08260410a2025000a404514124202140a0c0a0c0113028a81118601b4446280041a40818a1060250082282ac030db0b2400a9000c01804a8228890a04018140604860609600c1830146db0a180240136a00a3602180024349000a0506186630525000a80006240282c0259000c01a8091828a31a2887c001e006100806150208006a0481006a005021888400480c2414c058600a850a1206240013210300203140a0602214030602980c0818c0044a0084005223051228060c4230061810404120180a4224810054802054060a60050a02086101308025281801830501460140a181824054505600024198140c628241230a181829000a0241260014c0150c0305028020db001836600a0014c090b004880504120d40292312618600a0c282880a029890cc3090800520258001850121281808500198180308c0820c21112829200306081800a061003020c0004554000840000d8c140418c04890280c141570003030c5200180d28c00d860c30000c90100aa22986008b006280202000a08c3181804a10314116a8010186a4c00028a0033418a00a600d46130008062200401a41514480086045600c0650036d998000a04141818038306401451994201206a012082020820828e0007f003ff81fff07e003ff01ffe1140001a46102320100a180055002288504128202480514860040119b0000c06004b0022002886182146151580b6c0036c00a540c0c8ac0400601818490800660a1200354081b00a1128018810032803142090a8820614141800c0418a30351091810280014c300610019802230413200a004d08028106061b200480a304c19660c828d8486043001804041400260002b031b03612d20002584001880d943008980410020219004c440008a28618c328280411100818a0901201820051a18c006a001540143240c0c40200536006060080628810120028001c300c29940030c4090630001940814018140292580011450044018c2b0000c50180603280c050084605300c6028063200a005187ffe1fff029830060a0180186051818c30829880cc18a000a341218600104902246018a0214004a00092004300098004280003814018a2022005180460ca0141050055000c4268014046303000062c006180515054a002101800631000240608022080484400004a0c0c5145802a0660028a31000600800314001952800c0c12018005111b00300940c0050100cc0d80c28a2018301460c0a0060a0cc03030200304a000214004a02861046002b00c0186c000d4028031300200500058a8a200c48006d01403003100a201800a2888c04a0a26030c18014c14a000803049000850012800248010c002616000305060c6300111002800818140606400c0033010c0c03051802022520081998100c0040cc00c980008028660004c0c801033018c1813000a0100c083018830018185146001980a0628c003008500d0600800b00d8033042804030203603061983280618020630051b0008006003100c1818c03060460006180518203300a28000884300030120820601402081401081810550001ac19860c500c0c013651454440314509000154100580004828281801180c00480031800881200005040480006120a000c61018005500c06202401180008c00118010502000410000880800080210411b0000085002030c00600828a401b08800011821001451400200024300040005080106018a28800c600c30800a3060a00a0036051420010020263000c600c0301200030c1145aa28d00800c301000a2020460080026c068c018240090000400228a0012080880c60812000c60800801103063000030360406c00200183040013001800918300088000048030402000d80000401000a00000a05000001000500001005000a00000500014000501400280000040800001410001000520000050000046000600008000000c180000c0000300c000c0000180c00001800060000180c00003080000000a00040000 (Nat.mul 17 i))
def bag:Nat:=(0x42a5a74ad47842314345c53042500f60c8ba00246875142f44c44c4256216298ae4231b946a42563942b4240050854434f844345043143a00c02601450a43401b0204b070e4f888242b50442a01946108042501287404d42553051b87002447742944842311e02244d00008642a02763375a42b01316e000c2fd2142b4614aa8456ff4d94e60a544c01742543301947446808901d0024404985a0c1601bc2b00006203146c4480a242a020af94af46301350e7cb42a5644ad4230014c300248442b0084385e542948567d7f642a00742a0281804e707356c44601b42902702442a5bec13041c290f94235674234d001056656647f7e06dd6dd42317e6de6de6d66d656245000a42b6d86d873c73c46300e7c31560130721f700049a6d50001580001c41c300069d78b0214234230eb43d43148660501143dd237d5d1c55b01d067009022af71690001a444e00c43100546e53a4230a74684710436b10054257b67b601700079f6894250220074244a70434447ae0b64237aa79b00500244500700543800b47746b1e90001a00520000ce7a154de3644d43d45c00844c00500b01365b65b4230fe42319d65a4bd42a44242944505342a65442942305c0000f35844ab5da42942500b4231254230bc42953e48a0084230c248646845000e45542444342542a03444e01202442464e19a03c42a42944449048065261e6c947800019912e43648e0034a701310344300004000905e42369042a47154454442949944e43942310d00400243f64a4c800946842e46c0004530040100c702600b00012303d00600905446451542a44442957c0124317204510156f900548b42401242345100017301e42a4230f676d1904e80226e46c34241df76963052544e00f0046b947143100b43d54742546a4230d343f0040a476601645243902d42302642c00800301c43b00b6ecc2751000000643b00648443b42363546842444502744302d00a6345dd42305e5dcaed42443142a01e7594bc57501143644102146206b00b03461742947102144a63042342b62e68142b53d01442401742453e4264244940d6627dbd00002045343f42a01600b4ae6af42a01352445543b11b6004bd4354fb4231da42301142b47542b4bb42b446014740af86ac5374245004c709d4455841b14231b042301f42b42500e00b0380c800b1af73a43f61d02200701146842a04503207b4ca0564966a545600b01a44a02642300208972dc2542900901142500c42b4560054230200084f846205705044d01147260a60a46300c519003082424c1fafe72572501300542544544500a47442b06e0000005a143914d43d01c5fc01100c0e900c10842a01c42949200843646546b692d1f690d2001a44612a5e900c452000021185afa4340004e442a429012429028433006c2304d5eb5eb4290435e75e749c08342902402001701f00642642f00842b5d74a004044106047f1825cac244fc44804d06b42349642a43a00902649e0024f349501142944e42948f42644901d46208e00042944242945300600842548043d0024230bf46117f43b44000e42b00406045c0040090a20d95b347e00045542a1cd0001cc0000001ca1c90000001c76d47c254ac2210bd1eaf66d147276e638762752424af56ab4f3c1d51771b5116f24cc70d00070014caef6d943c00046b42b4394ae42b66d66d5e64245164d10405974500026cb6cb42a49000606500011117b00000017a08c00042a42e01445751f0404836c40174570070ee00e12801249e1670006cf55e01452b4530104aa44a0000195f26ce44f0d16666664bc42c6656654460044f342c66255b4b301d66065f65c65c49c00e42901351e42342304b42303d5a45a400008000d4350144704295004230ae4230b24254714534254bc65642400c0d842355567703700044401443665342c00342b00e59159143900742a6c86c769a4b5aee03a50b46600046d44642543701100843343106b00042900a43e42543100301048800006100600464505f43048742900648142443d0034564250140114e805c04002610c00042900c45c00c4655f344b01e42542e4230a446100b01147b00442400342b01656a0194414b400000a43e01945f42500d45000857017242504b42500a45f42a45544a0104650274c800009d62b47963152e4680010000314230ed4234564ae42301e54062c0084290100c142342b01f62800000f42442309fae4c1b00b42302062042b44f01a42b04442b00f01100c0134300096a905b43f0b902445244d44700853004b00042944b42544201542a50b4244260156a351802751f00800b43043442b02712c5260e443644f03142901d13b42342943a0f542345404b04f0005fe5fe5ea13a4d500700f4486954f843d01146b46b4b245144342443101e43101542900f4305154fb4fb01044c43a00e47244046b01202800042a02250f50fc1942942901942a01400350a4230fd42901f42900501442f4294fd4a301c43d00f43900f00003a14e44642a01d42400900d4314290224cf00042400d4ef0b745145642311300343d42a44b4924c642b44802642a42a01756a00367a6794244480000284ca01543042b0084315b95b947f46342f42445d48200401a44f01e0044ce42308643e45d44e0044cb4cb67167100014842901447747703800000013167067042901c00014749a00063c43a66b66b4240e856666442405600055e44166710e00042a00642550059259253644065165064f4ef4230a509900064444944f00d54654645600f01a4660094b545345353a5365a860242c42e00542b43f00844742502244742502044742346803758942300a4994235360af0000134400f100047547353645205061e50a52005b46053353353100f00b43061b4dd61942352e52eae0c1352d60f52c52c4230da42b00561501f4c40ec6144230244f901500347f42b60305243842551a57e0c600057d01050505342b49208742302900044c03000200344a5e844a45402142a44c0400445e457957942a43300f01743042f00900d44f00b42a0315d60e04464f44464460000600434235c50ef4594255be0694290160b400000c0070cb00c0274244300084d44d400011d00011245f49700a0125ac5ac50743655f43942a00c5260034a44a442a5075955955ab5ab42d44900055a04754900d00a00d0430050e74af4c043e00043f00e54354342309445400001552f48a00a00701742400243651b42302746e02200c4bc0050285aa01c4f042301442303143000001301f43e00001e00242443101400007255101343042800d46c00001d00b04846944942a43a00300842900e43842a48b00e42b00349849842400b00001650d42a48b00c0080064230ab4230610884ed43549749502102443600942b00b00a00d01458745f0125a642307f46cae543301703f57642a02400e43601347200b44d46500000201253501c03143e01e46c52f49603c4ed42305845500000001501544342b5a542306e00642443542b0cdae342344605652858359f49042e00243d4730134b64b602442b0004390d40004b242b43043d43046b5244a3c1549e57257f57152047e00d01343b02242301142a00500944600800844348a01542a00b42b00248044002647202d00042400801e42305000042901700242b01200200944a4d243b00045644343600c00e42a50d0834de43d49000046300006349e50a42943359f06942a05600a05105105e04850650502042a48044a00042308442307c57442b43642301f46c4230b84534d346d01e4310b049fae301743542a57042b4590c400049746c4230910000430174234290110a956e44600d4d800008a00008a4e20630000240004594df44344342b01444600b02e02c46100742307d4230a80084414230a342900404800000504200001742942c43702401043542900d00c58f43f00b42b53145f45f49b58200642f46642a01e42442306a42301644f58102742a4390b156dae04230b549f57609c0004f1c1142900b42948000007542a00a44c00400444c42950142946f55355355655600342449545606245f00544742342c435424045000423045ae006944f06201042442444402043e4b704102f52300809651e48b51c50900545300a02901244042b45147c47c4f24f200300200d42a4a550201142449401c42442c08e4ee4a249109700009e0000004c94594e500007342a01004444742400342b42c4824824cf4cf43d42502100042400e42a00d44e44e43100700542a05f00000005f42301c42d4c04bf4bf0004bf00007403742344c4ba02442300643f43f00601400000007000f45546c46c42446f00006500004c04c00000006c0000474230240024874ad4ad00842a45545545745700001200645743500045742300a45f46d4310000220164aa01a42342a00942942e42347347301644d42300602943543503100002142402042342307b42305903a4234a94a94840174ab42345903a05800003242300005a00f42a44a42400006f49d42308b4b54a604d42344c43903d4b442342405d42a00e43900b42a42c42345942305300e44346446442442e00002602200002600000343b4b04b000005400945400009842303702f49143b4c343d42c44500800d01a46c42301644003f00047004e42e46f00c44d45645600007100942a42305244a44a45300942343900500800507800806600a07701b45743000042303800006d42305744342343b02b42303442301e42b4314304c302f00045542342302143542303a00044600644a4234c248d01e00003d48b08f00042306842303c02700001a00aadf4c143643600006700001042900244544548348300900b42a00342a00802000000004a43e42300443e000ade47a47a43b42b08d00000000601f00004200002a45e4a042349343200048d46442344944903b00002e00042301742942544c00700742a42303903200044042344d44d42303e42302d00e42300000745f42343b43b43b46900000e42f42f42500342301942302844744742304601300044000042303643843800942300002f00001a42303000003f42346b42301d01900001d00000002e00d00044044042301f42301501142301c00046942d01a00042302b42542c00242a42342503500043443443842342344500001c00000a42a00242500200242f42f42300003345d45d42900300344000000400002900002c00002a42a42545845800b00042442500000d01000000000f00000c01342342301200a42342343142e42e00f42300642342300d01200000d42342642842b42543042342301300000b43043000c00000000800e00000000542300a00001b43e43e00900002500000002301500043c43c42300601100042300f00000900800000001101600000042500a00000f00042300c00700000442342300943243200300042300b00600000742301042342300800342342300742300300400042300442b42400001800000300542300500042300500c42342300e42301000001400242342d42d00200000000242300242c42c428428425425000423000424423424426426001000000001424424423423000000+((0x42b0240174600105110d30130810b616051116093e5bdb87c9d98d00e4c716442b0f500039a7746cc83f568a2502e54042c54444871f00f44803e48050a43b569e535cfa7781f0a14e860b472599a880a84231f34d849900e0104ae23e43b4a737770891f478a12460433737b6044f08044f0b24292aba0f95f05ba845c8e5501946135d42350fa5b4694c059a70f63f516487b5f87adeb48e00d42402e44b44e1dbb7ad5500d774baa4909fa565c558da5906c8c8f59a42a5fd02676c63c0056384630854630ae100008029b070174390049405507039bc8a490003d44d64b42902d423de942328d438eeb43545601fde8c7ea6b60cd49c7e44d6cbc75f5745f425d4f42964a4251555926ca6ca6ca9b953146e028860429ee6f7e70573f846c3442c67f97dc935f450877ad1d43e7580629d396d45082e83959a4e744a42542b42e59000ba6615142320988f2e29cb94846108560693d031006011b814294ba42c5019b142f565ca0975b4470a57fb6d994824d60b6d5fd490c7a42902086f6b212d000445a4942a2569aafa77dc00f47b00b6d74e849549561648a45301f4230f349b27842951698f71a43da40577446a3d0a842a51191591a4259190214c86e7d204295c490f47cb680ca43e45942995b43d5456d36d36ba499573764004f1e86d04844ab2500795e499dda7f7424a1754e8f91c5a166d54239744ed5180f600004453d000c47251d297b98d3263d437b98d32f0c822ef60602bf3842a55f4ba9fe4794e95bf49243f07c43f036c6320143ddd17889d1e42f64b502e376fb4f83969a42cc7c448b4470a93b93a490089c4356285b6f185a468006612ddd746448153854c5253b84592c46504f73bb0269f69f69f4231ae43f2d043fd304fd005d2f81342c0bcb8447271243d9190a75d849c50397c03042bc1d67e2c6000c4c4850195b5443c689dd67443add8aee6c1f37130642012b035770144bdb640854232b67125fd15400e0d60102b30000a78ec74208000b1a54301ef0084d006a79906a53a2920001e30b050c50c42a14643400c00d03c8d57a18d1f1b663262d2944401f4ce01e4330146cc95699c0204625871db8bb42517186252f423198e9847903adc28a308942a5ce08243d0bec5945f5a7686c556174bc03757392d92c44873d00b5f70044a39274809997ce11948991b68a4574ca4c74c94c70e800026d4311f90002495114a74a75d62410002400008d442311c6d26ce6548da7865641774231570485984f08866598cd00e00f0304238c60538bd43e4241557964474248ac4dd78003c8bc0ae6574b68a50818b9b18c415df4250344688a948351392f1980006a1c2e05704889ec2d42a01592590c7d20a6889e9a00e00946113e72c42b4be5a1d2644ed25f1a516878470e3976045102692f20444644b75e5bf49458493446701752b85a00658bb13dc544768681e6a785347902b01342a44e53b42344d85244285105a4237270334305ed46442868c7df00e0164a716b4a7084ae96fb1aae937ef08291244a4d04446740680728fb00f21043650849420e17900017800002e0e201389a00045b20745ab1401f4f054243d0084a07ce6b25de5d2d2c85012f6ae84f4fd73f846c34087000d25f1a45280dafbe3708480150c4de6857b36467b27b01ec0001eb88d02d64f51d4a700e1624ae0c10e200019576071149e58d1224a245c7560d900562d74b18773e4394a743b4a069d69c18447d00ab0568367f42f5df6766750310504e749b06bc1f03caece35c135d25bb72bede4c6ae9721e9371e5fa694afd48405c4607187c845847a4cb50e0030705515f55184dfc135dd6825dcaea4ecd1b59e59d5d34231294fc14b42a14a56eae605542655b03751807350b003444e336114390e35a0c1645b063adf4345d1d1b5d05cf5b84d85b742453400d0c9c1404b51a04f4460100230004c500059c0c000001002c4cc4da58008151d0a04915225214b547d006ade4daae142842d4320954b94b942449a47c48c4246f8fb6ff5f815087134549f876b6fc424945446eefa145b491f667d6d57cca942403401601db9fd83d55094e5bf20533eb567c34e4d700b4319f246d19e9cb4ce5f109451f0279b8997b6cef2a7c0144ae9b5a1e4d5b17c3adc87ab4463b46d74555447075195014d6655573a259c10042166c6f6a70760d00b70c91f62448ee5359dc8c569fb4c8c565fa96bd4231441294460524463874c847019c00f8fa8fae4398a75c42996d4966244d95d8955a640e1d6301342b1195ef7be00dc48d1e593ae9721e93a02761c9fa9386fa4e01700391e43a62e7994295f17b744bde1fb267849ef1d0100440106f64ac9a446ff65ba08a31e04439f5b5bf6a47bf66ba7c851569ea46b0615c38d3349c82b76d2a5cfc7f793027b73508f92633425ba39de42bd6886142510d6d76b88ac99443de50022468d4f2888a1423808472c9556468a49422c5b5eaa9ab9bc4e85b442502e6b943f06850043db99425b3df5125043ed5f1d431bf9000546731a0eb802b9746890dee30824231d142446a90f21902e59c456313d4859a01ed366ee0a2dce6ec7ea90c5bce47b924d7d470699650021cb9640021c846042b4469b6e44f9b000584b7e2f34324495c642b77ea9386f0809200007eb43d44e746b2b578f3bc8515654e58b781958014b59f53c842eac838d3263d43006b59f3a75f62175a42505bb892e576fb887f4b3df5151900f4b15c2ae7e34013008057494461d4b5f68927c944667ec4c44504bf522d942ab8645442af39714d2a5cf09942a97f450af8f9948b0154ef4537e8e4600044f4762bdc6c4aa71c067000d44aeee3850faf965e79e0995428be5d74d18be430d4142f4250064b4b54b5343100a00684902bf38024696dd2e9d827ea251342b51291dc4ee3700d478b6b6784524664cd54f48e42b01047f00262d48f887146c6e79465344351300a00f45329442379e49055071742b7cc60b74a44c42a55542c0164840614bd48e00485677fc6045f56b93144801276e63344d76b46187c46143701d69642f45199600b01ed365c72724ec4294d5c4a5b445d453e361ba8ee880b1edca00023fb1cc48d1e5940004447b48c55b666700c63b93923a47cb0000943901c7ad47f7e8b1a0c7dc942943762e1ea4231001bad1c66477f61f63442325f8ca42504f9554434b707c47800395043b03d5906c8c3adc847862194e4808b08b046302d494b17604e3c45260908242400f4e30040240eb64354f54f43b0348755d189c9456c68990b9542431c3942c64800257c7d1b2705d6ae257938439083b2605bb02619472dc460722b00b86d7f3b2501085ddc386261bb114e812fb2392a90843f0d583873372772a830525d26c3f5f104f44d2155c94964532127e51064ce90a8f70008f600020f0004230cf42356c7321760005e650211bd1c65e5457926be563450024144423196191d1c42d0d84c70d77d1489b08877876875b0d45300586c86b86a691847f998440006014b301d44d16c0001cf5fb43fb0c5265264d47a45478f20001c0c227bc6637a35074d165700c1a350e6296228c178f19bd2851d03d7861927765264e345676546b62d01207e75c7496b76b675852f42404561a5280345d35c974f61846e51272310904f06b44f009578068ae27ca1817f767d6f76df4474ca6ef69eaf1c26ae55c4dbc48dc1e42442317d6d274c0bd4d344301a7440404d743dc1a439af34b10f44fc46b12b60011a693af2463139c1c68c4d346147e00768f42643b68d6880f200000a0120080000c355d4630c54634aa5a36975a2ae4aeb0295bac1700d5de4464564ff6805cd56f04e45557b58d4f7534dbb4b80e64b85ff02cc144f747edbb56149b0fc0d00005cb5c10900000000550004eb00743e50600a0aa430036ae24240644ea04142b0010494a842445a45e45e45b02545ac90948c6db8e464d4d51c54e7989c72fdc8d00942445c17700700d8fc514436a8654142f44800c09442350db7ddd9a0a5b0176b30593dd9a0651942e4d94777eeb4600445d4231244574ec4804234560066beb2d4c40534a0b564c48c651d05c75163251d0a6734b7403746742c0020374244305644364434314254290348849ca60ce4143047677242a7e7a58b15dcf42bb456dc47042944601d4234900029b04315ad562c4062244e00f42900743100e5c646844880527542a70e9850384f244800657342e4e897248545744042b43f43f0002c20002bf8cbb58429c69c67b2cc51c64088b4ab49dcbb0459344c0f3b3059446c42547542a1f24885565914255f558c8857d6d35461010af724478a4d2429479099d3472651642b44c47801050846f4295075ad42b4990315c647b01049a4298d842344f00400556247742544b46800344e04445c00a63663646300494d94db19b1943000c47b0020385794ac42a4805684724234231b701043942a01249d44d680f4d490643517d1f00900243100943442b42694100b6b548182493fb2804442a4bc0024710272814234684800130030134484295044d648408043682542a5eb00043542a4879330194234295251fe47256756747f43e4a95f74ed0005c648e42901e0204eb4e448742b02102257b44800802448b0034305c642549d43845544845d6f548e4806e94614d64874866e745e4295b142942945642500c42a1130264774230c801c4551fd4230cf0517a543100543042958649b06f01447579a79a00c45447500d4231fb0074306396398fc54e01002043f085668668b1f6409436f70001c500c00326a7d300e43047101f43000f45042c48648642975e42b5526c26c24d85c37d459343d00b4bc00f4760107d45940bf00000f43d8e5b1bb1b8e5000d240134656a86a800443d05cc3c5a742558c8dc0034ac00a43b44a46042947656246c0914234231a200e51b00d0027a87a87a67a646543f00003d43000742901572600e42450150042342c46f42308c43848b0084d156580695756500c4b600c43f42954142f43d8c242f71a79201100605b6280000e120a42373478a4484254ac46849557500653f42500946100d4ba55642950d017c2b4240045508a442322f74542355000044e00543943975d43501000f07d89b43a02243d00d53f6474a35f460b4fb47b42e00f00648a89147855088f43943900a42947351b51b4230bd5ae49a44c00642315400a4b148143b0065434460074364b400a5f16b14406290134290214d742b00642b450c2c22942353702145242b43d48547000344700001092b43a4394230d24b30484a952c5f95bd5ef61043d60d47372a46802242308709b5a40870130224b04390084454d542500843e45f47b01442a4a300a016d2a59d00a4304295ec4c842b42b02842a01342943168d91e68768743001059fc137fd6ef01a4e32005d915c42300d4684316ea4297f044502000042c4e606042901a01043b4800001ff4ed02646667c91142e48042448001c4476734304295af4d94d900743b47842e00b43b5634364254530224c80001cb0001c8429437b0459400701254044442f53847846f11e4230000424b30274238db79d79d541533+((0x4e001543842e62148142b5b67e396b80c44845c0275e900402849b013b8291c0275d57fa44e0154a4dc1ea896d96c4885b96e9a340a400e79e8b520c61f0a344a7d2f5642b2ec0002eb46856d9105df492068009436b4e004dd69cf44a63a015424001563b18b3c4532314239d9117423c58f685da4725a662244050844201246b123002011014b470a7f556c6b48061898002944b47dd54314a30a3e40770604006f53695005214006016008694afd59a6a06a0767766b6e0c293d43b5adc564b70194ef07cc791521d80000a10b60001507cf4295f043745145149280bc322430002428ea5c329e000c6f5254be76d10c42b7b02b14c06b0019e9c4484b329359eb2f4605bb4232365c94c89664799bd108dc751e438430890d218035d90d7c441b5c376c1f375d47f96da0fde3e49e572b098fd15968500c1dd64600f07503c63b4b10b26355a942a43742f44d67444c8600040145ec749e954975050ba8580006117e153203843f83c83b2255327cd6997080bc4775786fd7c95f47cd01543d01f030477811006c2a42f47001c5f346e8100274547ff62c00608c7fec31014c2a81902d47543b71f80549e07a14f81202146b00971c11043544c15b44c1066895f80ce6c519464602807500319354d01707400018f54c01054b58a18b58a18a58a1706b37d06a77384dc04248a0860224881d300c0fe6751d25f00d2afc15a5b27dd06647d4cc45a47c0ba49c14144f14044f13f62a05800004956c4a86a4121730000ae80fb0000fa4c203159b44c09344c07948a07e4c40924b243f00743f06dbb00179bb0124724ed540de5541a724687f257560d003f3d92807f012f211a6d57b1dd4523e5c89ee4a735a64b42977101b45e4877a457083e22783e83df671abf9dd4644844b3b74724b7eeed464ce04f42350443ef5823e8a145f5a99491b682b0400025f49f9569424d39800425007a7e647cb27995418ba7b742e0024bc60c49c0bd0000504b243d1a74fb45595344a53901248e38c6c64308d74a4431eac46100601d5c44461f044d82c8e801153004b47cb004735364984bc0034d24d26374b70e1750a4743df1d8d9471ef0383e52b1f6c475042b022a0049e7bbe3d46e20c4310a344ab70f5601278208c68b4237f200a9886ed42b688eae29db65e511184890024266e7dbe00a44643f425ca6357a014ce0204ab44143d480d5c4b11244964e80b4425eee7a543dbac5bf710356a0100f8c045542b6ba01ca004d656842e6439c3478b4b00f00c087258014d54ee1450a7a4877b14be084f7f2804d847e5b74aa42334d5408d864a42400a59742b153423153423d53b8cd6b5699d89d84ac4bc59078a46705c9cc4230be51bca222c42332b43b96b891d4c4315c728445401e513b9b08042a46e03744d4b281f04368bb1444b44f01286e968c5342401d6f3021425d4a6b50a193700be9f982120e4b04400201f6ebdd168b80242b479c745744ae0275d57fa44e0154a4eeb2174c800e4aa4770094a99774ce11f43e4534cd4594299735c80000510120892134626774e00444484794795f026764942a1a7d5950000a8321f843b1f800c869006144430196430f544295bf1e56064994617e24254441025ea4254e1b85c632e942f4266324a6dbe67f57748043b7fb5bcc2500a7f35d244724f4a1ede00a0657bd00d1a6d23b1d8077828aa42a5044bc0034730269ad4bc0644942b800c2450120540001f65512308e6b634255f102250853e8ab8230474238a9dc66b4478002088430425c61430895778430892061c4f48580368bc4416ec37e388374968365ee0884b7f4f68b4aa46642502182b5082745db45309f45308542e56d45945991042aae14491ce0001ce42a0644307ed4895bb09b4650054dc0af15a0024db07047e5bac1704400715bc306e826fc1c43558500606265d61d4bc1a80002484f1000247b330a18ad8ad42b78742b25e8a064c89f6840155da6795b50140041140614540125c800a0657bd00d1a68ef03809d5984237f8060b0a7bb1bf0001be7ba0001bd02d78516464e1e4784e3869c7471b369b1b24b985751f12d69b1ad4b9709b0607a10747f7194310105ee0266ad46b6bdaf46bc6011385b315d5b20040294fe0080f855800a12654c00d0e54b80cc42352703360e0904c25c00f048c48c46703949c50309a4a552ac1200d07645a0064c543446742333042328a42320448e20b440466d6febc4295fd23755c4258af00f96722d856b9def4883005883dd401beb30164ac569918b95ef146b0044a74cd4a700479679042c00d43d4634245a5c86488011cb11890134794a7742edf8bd42400a42ca0444f0134240270284b200953942b5a79d3497f4e9ba448ef0380e52a180134bc97d005468012017fb300037e55d6d175f26947c45a8c9cad67342603d003706b53448f930002247bcd294b602746568245f6576ed18c64bb8247d7cbf6c555d56c390a7f55f6c264423d56c39dd500f258006d5488cb5d56b429439425c86b7223544a84dd534d2f2500a1661d8026ddfb5a6611661d8011ddfb2e8794664554aa9a648eb75623d5e953468c7a75781f0b7929930cd363207a77807a00004677bf3c287000271ee5d3fb700a6889e9ab2ac76832eed46443dd490295b74aa455dd0508c76495eed468500c75809809a3f43d5eee48716515028431061c4f7cc7cc45101242aee30003150005cb218d374237ff4884467fec314ff42c98001a42a01a251eea46b0265719147ec67703d44843a6f01454231514ce1514234ba59144c10851342b44e1f400f01401200977c44142a8de44b00a64b11743e64210b4747aab62b6265444348a13b03c9f4c3c88cb5d00602402001042bb5e4308955155154284490174481b744801e48064d9f5b5b668431eac833496b4e000dd69238bf42328d438dc1ea899b4e491a46f0025b09ce03364c43f6319810098b85a77f50a14250424235fc4531e3b7242316f42f519002ea9b714d289401c4b7f4f4f90244d14d1425b2b53d10b86875d927c43498734b3a03a732ddca41435457435425706a3646ab6a450053d1f16654242b7b96c5a8187a92444823b70a93b87a92442323b70a57f0a642a05c51d0be51b5fc43762e49d4ce01e51642c02d470e39e9e11f7e46e24ceb34f7d02101f00e45585b46366e05e0ce5c865f7bd8525509876f30135905638f551fd3c5c4dbc2398cb64b4d001343f463150af526695a09700d28f00a8998d28d16b447b08844043ddbe00220344085907cea4837731836424088f4e1c64241105d0000a1c44c0264e701902a0a80114708e78184d15685a34626c778e202aff4c4079597791c33e3a55515c00b7838a8b2077955287d0306498110af42309b4f9004940033450012b10e9958861c42ae98109701dc20164a652942360fc2e4474e74554aa48e00b80f80e6e501dc3e91c01e7eb16a6ed5c3d24c280001de6690337b54dc49bb036b0c35c4242905047481480bc328f15477757167c04641686451e166904a7b578e1e68b37846c1f376420b744a81a4390ff63700262f49b1b4822e955ca4300ba75b59d6325890376b44dd42485c53f07f62b44c4e46a6460737736186b007057047037020a57016e26e145c4cd02147f5cc52707a4e5034c216996a116daece3506901447753d4f443bd1d6134f452b42f612c204f647d4f5000025e32a56a6a490851c645aea8c7b470b8697065e546f44eead71744da8b74652561c00046a4d00178e11596103a844d00b47200500da287f2495501499dec4241a1a654b1d70c8a1f88fd385ee84376b700073f020e5103148948ec618c2455c54ea5f5063a43d471761d61dff0128ca4ef03d871427b5f993dea9eb02646246b0074bc46f954027ebaf204489a1b48eb6355454476444045481950b55a68d87ba84ad43df66ba442334c4d750d589f5743b00a6f6e50433442c40013ef6b73568015436f9200c7801b845e457768020758d32ee064353346c9c756b2234a70c74a732c88732700058e8864eb01e87f486d38a4800f70501662474a85ddc342fc9e455b6c456995f235fe4a70e25fe7223198170c5816e97711a3e43b4d24b0eea6f802f4eeb0908544854542cfa975dc5693e5bdc795dd66e00b8d28d143442f6c8604e3c547b1edcab66b666d770f47843701c4d74354b277949942908989c0895db63d48e00865743e01303c9f4c3cee103144694b920dce99b80943149046ff6573142ac7dd5042594d00356993c42946d5a546a0179ce03361d003a910bb425f3c553ee542316f48442ce4d48e01147843fa906479c29c2457986b7149889401cf4e46b0154480bc42376c48b02281548e4d6424006a6058b4a72de7227227226fc4bc6bb47176181342c030e9dea12c842a1839894d04480b744801370a6fdb6a7e37f17c9c4b44749143644746802748742be480000a7d4730ec297d97d97d96dd9057d77d77d76d69022114365b0a2496253c4fd45c8cd475c49598013163dcd1650000446134510ea52352342a05d0f6542b29c5eb2a02d8c442a05c4b442b57579843a09c65243043701c48a65546895295295101746e01a78b5f802443843143a0f58077824a76af7124390209479aeb42004439004dd49236b6464519002d3827f4240019afdc652a087c54ea5f50c534a621342a02100f71d568b37dcb7e347242b71498c46096945f7e27e17824735644510244f1450c70d3ad3b05656d24aa1f6d000a1f100254b1110be94400e5ed00e0b86a8457612b5e00f29700c7779fd15346644a789c6a52b4230f3b0ed420c27954d18bbc66b116b3001b41dd353e46882346dc628a003143b89fc5f5788955155786c425adc7580890afe219c18ae8218d376b201e45f43d27e50048e831424b39465495048af1c266da14903826e0008e944e0218d02be53c44742b45c00b49e00878507dafff1b55955a55a7a3d3000979709bd2f07964800a773d3944f0304c723469242509988a423b29c5e18dd1c4af4494294ba01942a7640a45350f75d8627000179000178b1c20d00017c000e3d442656470d2be3b18d4404267fb83057a57a57a4304c14e916a0006f4d245636d44b37c179142b6cd1f54494c00244d70220280048667577398658640e174e62f85e74d49272f44510161700b57e10072eb07829439006009c2d1270001277af0c344f05e0484a1aed03042b01e00374801f68e68ee9259e55903b00266265e49b1754631747cf73b5a24a157dc1b0ca69810a42a60913d60844e4e14391154e25c2ae7e3455800654b04c54a0d54234b803242a4510ea4a24ee57f0a642f44867b5094eb49456f1164ea50c42310542410462656b585e3362554a0064bf05554949c0ad44c0ace9210f423ef9fadb69a32c91fbd085a3c8abfb47fa46b1499aa42b017fb37d3552eef2f97d37ef2174367ac4807a7853f91772a4ca83f26f2136ed577d5cac71142bcaa4396d355f1f400564746053de5a4bb4240114d754001e48e71b4560076ac468433b3eeb10114bc765ca197b4905014fdb6f45c102f243124233114235b442a53064d00d43049909442955f01d5f70003b2462+((0x44f01d79c79b91649643674d0154232804624a70154a70c24a700747360b44e0e401d55c4230a14235fd0ae44a70f47d4232ff4b125c44a42cddb0ee0002f78f88f92460002468f91588f80002f60032f5b322f402042443f6b775669f4392e84230968a1794499445616435d52b694874844250020194300a35bd96e7e92c5b35447462c7304d4420124295c71618984310a742401c43006e4301c64a0440b066a600b76742319e7548d647900a47901f8d600b4a96a04b649627d45472c4545e493027c47480a8556b027b6989a949902e9a808344343d6164629938e300563b0624b102748e29cca7ef763d42a08079544347445394743a4630277957454dd793ea65e102e4355ca5f64644bd9600175336479c245e47ce44f9b4ae8537430a446187c10346544650000902e00c00901002482f4fb4504cd5734316b20074990b700d45200d50a4243824450154d98e04230f74234dc155b7b4630196334237fa5e54296b901e46243625500021701f4ae7ac4474d019e42a34f07d9e616c4f900778778743999200a65500a0174884310b98348a507a4231e24235755f11e200b00d0115e8011afbee443f2dc73a83b44e01902800e0074a72db15f0002daf9a0562cf43f22499f44e22302800e0e94a72ce15f0002cdf9a90b46a9217894454ba24e42324d42424c4231fc53509c4435b00cb0002222210001ae0c801922083a21f67615fc3047fafc1370001360004c61350001340001330001320001185e3c114cd6bb4994ba01902a4b243101ca1ba05a1a004c8bf6f0ce46042b5111f460843946b44e78d39984a78d44ce5d90e4d942b43a7875b96235f28b700e6b84374399e89ca7086e60005d40001dd47f16000031e6b5171c7854193194b76143e7be5758de43f8f07658e12a842310a4241e846b1f20005112a50002a40002a30002a20002a10001f100442a00400b44464d10747400e00a49b00a00558e4240214ae4432860001e001c46284e43e5120f942a28546c00015e0bb00021e21d0001ab0d321c21b81721a816e9700d5057b743d00643543d00e4291b54240a04230ea6d799d4896183b64650510003b54ce142c7860b42b5b47b895b42b6fd4f44ec7b8d3c01447753d4f452b42939b01401210d0062036839830120051174f800686197a42a01f48e44470642b47162a42c53e98845572842351e9165ce4d742a61c9c34344579fe0b774e4294dc4ba4ba44544c42c08571a46a1e845754343d42982853c4478d85aa00744e0a144061800f0070829f8b7926598e1521070000a1de099743b1526ae84f7680135d90b4b7935198e15249b0a1de08a6350b2354f54f6496f19df5a129000034b42334a42429059398a80c74e9e90115bc52b4354dc3484343474671e84d503751f0229924d572000b46201d4f90246ff6964293064520257db7db30500026c0007da7da3040005ae4500105337ad02747606247662a4974ab59791380f0114469be02000f5547811d1446150541b4cf1c00029653c003c3b6cf05f003d2daf66fb29543064082c4d00d643e4540bdb430054a306b00a01e45cb420bb90911f4ce0866e6dc044e6e59064d343f7dee9643b0054a4a1948bf9f43144fe5c01700e37fee8a2f5647db7db26c00030a0007da7da2c30003094294514c656126b0003030007d87d82c10003025a95a90174b24765074bd68143d1bc42a88bca884944e2fe60651194f51146b94f46b8a21f447544754443d442de301248e8134ac48100ee9dea154007f7e4423373f6e423102494372000252b0b1554b144c99149b42c02443f8d74a448b0d3f694d651444400d54f77b44b02e430c8158b0069e8b2d9e591b5646be14d48942b45334600068aa6146f00a54f43d5f114400b00d0135e8013c4eee499d44c00b69f4e883343642a616468021b0ec9700d45795f8ec45402b45c01d0a001d5082bc523c712b596110f0a14a7007002ea788c013054dcd89410249c04f44f1977a944f2acb310a94231668e04415f24d15ec9462a00001f04521b86f429f44f49072e46200b4627ec58c0058df88854342302a4354578b146d5f129b45929a95c4557f12996684310917abe9c436448110431291000083b0b4230b042328e42326074865d44b00a8d0c6b5386e7011433935000437c57454b406fe82a44fb3f22683d1a90c849a4a70100130a101f082007ea346349000e7a079f58c0076b65db5374731308bf8b223342b55752950b42323203403a4b878d03764992e02142b1e500025d42a5a15a182542bb3807f4b24845560b9a16caefac8f70038f6baf71744749d42466b4259c86ba02646043d00570769643a04f50510f42321643842c007c8195e8a217e4233658ed09443a145c89c88fc44290084234e00154906e30106309019426344435f24ac02743b5174233415d74d1d40b8a473277465473053af10512c998d00b5dcaea6e330d45ddc06e00289067df0040167dee9601f4c847b45945930c00030b42a0417c86df6d742302556130100026b0007d87d8300000b7f5a79f66cc6cc686425516878424e39ea0d3373dc460130028e45830150024e5ae0c1309f79442a4b309f4dd793ea614674542514200704354d54d55800026854c16154b1918ee48801447f0020040bc00201e44846a053aefc3877a897e9b000163896003b164cf48364463e12063e76b02646576a02176f42a5c504d93243e86700c6b844b1424684d0b12d32ee058942a22a632dc401242f859061b10e996a206a00012a4434ef0ae44f16fb0f85fd31dccd221dc52e4eddbf7316a54a603c52ee9458842ad221d652e4231d5dbf8355f661ae946a2c180df0000de4fe0000dd0000dc0000db59b0097810099b16109dc65b8cc8cc610f8000078101d44600546d183829922476a1244754448ede30164d25f24368ab51bb8495e8a20474ec8ed00d43a1458ecc87fc99ec42562396c00062e42a7a245246377134443663c34343546c42a0898c0468ee28664e60f60245639a50075a558ad65eb87fc55042400608248a4ba0404ad70bb2401943d02742b87d59793e42b4990895655ef42c0279914255f99905f847b46f471e4a7fc42e5045da42509948497fc94f227ee4e456b6f15684334250814e3014e47b684cd4590047e443e456004456b34f7d15987e44d4b642400711942302244c46300302842b27a5e4eae29d00023f7bcd297b84992095420024267b92a70002fcd3449c01e47103c19783146c5f0171008017c38440897e9b50e896000b166fb06164063e12063e45c0b651106a76a20642381081c06e42a06e4746910f481bb21519c2c42a0bf4f34561894655ea742edf848b244734516c043053b47244a4706bf6bc6aa5b1a2a649935649a2a4b283a1194916374b72b47506224305694be253f7f4354b27e4423375f6e43037475bb2f6fa6db90100d6db90100d6db5625cd9b305743e5bc4bc0105f6486a7d43184a8dd7f48ce43d0124728b544e0a833f42333e42328c4230f5dd056861677c99046800a4244d545300d0194780cf48872e32f46525c00022e77d32e9a16a84258400430310820120040094990754f049746200d060477446b36b7f0144256436cc6cc48643dc5ae9e5c9423b5b48b4b3143423083a0d0200269a6455508026478006a0846800795423a47cc1a00501698d581ae4aeb76c44744d46800c94963b47501d47843d4484ac43b77280450f4500034b00130995420f65420d801f0030d7d3e683c5d4fb5b5e40006011604006f3a430451c504aa4726979265826026aa0984de448019c4d4480844a6252b0b00c8d50072a965f0040651a10f800079c45f7794761529c600801045314949c038b3b0314231d706003183e151a272b98c456242a46a02093a0574974be084003298000512c3b7afd2d7d30048a70198a761000905b4f8183d2e0004d06cd19f0000b36630b30000b344c60713c60600d4f3729605af0f4d48a6234ad53346801cc99ef3fb56bb9c94ca8ed00043a0a9c89fc96f601647253760b7124bc0286381fc44d42a9d500989d00e42a46e43d01465598f54374f85fd31dcc4666601e064b0084bd47501045dcb0007881a1ba05a1a145c8bf6f6dc7c043070b43d49201aa104c753e4975db4b11c179909470b4bd5a90246e844b00c870b61b61b61eab024fa843000d9ed8c0e9f98253642a8b54aa472c77468013eb90a20382270a203883df67c98f9c4295301a749787f02066f76800607d12547f0e40009c50e400009fa7f49b08692246043d2377ba4504295f948a50742a3aa76748a3a96eb00943346d4860094974b7f4fb7852408542a46a55744f8e343a38944d454a21a21a2184d5fc7f04fb95342c9c900f0144541c245400c64d05b42305b00a043008169a7400508946000da7300d42b0070144254314ac9d65ce425b13dc557cb4d8274b749001742f612c2042b50000082842c50042b01746c0204b10895db9bb11c9ba94092380746545c08c4e301c42e4bab2242a57c751423b3a2dd50b467e4cb224a447883999e468739468b85028e4b27a00001f4404724a6dbe5ad6fa43b49906049902e97801302e9605ce4bc01951f0220319ef009b1553a80e4a118cc3e47d7cb1b56ba02d497571423492289514430012c5203392d48401d4d9a9249906d47405745901f0c500c00d05389e4fa0a200601600b72bede2d84238428428422d74232d6423511995604c50af4926582602601444c3d4abc4d4232534245e65021a20052b27b300b0721fa12800067e4c78402b000005b0008fae430d2d331bb013c464a78e460e06914f48800800c9280078284240208200c78200434ae4a71d4279f90dc10f17097f9038477e3e5e29144f05ca273000117091000b366f942f435585c3d52a16b5d85d84705b100cc49003075013163c28a1847000e8f57471545350f75d88575520278b701461084b02279043601901a01e208afa25b47d124b056414a10052595ff07147dc4570d45146b1d00001d042a05d43b7ed90050042a05045d681450af0f4d598b1a00f16877666904a483640c3609b75506b754863724753d274611010001884ae741476453b014f747e4f60100544f5002025e3242c0057044474e74b24a7bdf511a524a74940e242bd3acab45f4b1015455438772004f586784724665244734a79c047bb5742504f43587f83999ee5944d69644b0e102279051bfab161a4a56947b0085d7ca5df0b6fa5e102009094c5da5deb48bc4237f502f42b5110220120405134729f9478656c33e3a42b61d00044b76147bc6b59442946a6c35626fa9f64776db479397d450285c86424a73964d691a07274f6f142f487487c8a24ba1500e1b85b11bbd6e5ad43e4ab4244ba44c42544c63d43643863b42a3765b848b4760278c468143d88b88bb86eab264fa846c4418c0e9f5e044800701302702262d00ec6a00087c1030000c20be7994360278712e7423340b56d40dd75634508b405c9cc654b50ba14406380330444304796319814bd42328445432a51388ea5f56188442556188442556152587b6b14526b1452466429451d4a8814312df42f5f7e9f5e06fc4bc743+((0x42bb9670c4b102748abbd42390a80142b71348ec92807c955e157780600f01be6143544745500301067c1805b1021989578aa167842a02643d0169886ed91b02142b71198780443d45c42501647b51080442ad955eb80443d07c0000d142a44831700031742b7103c851480343d46345149204347b00c70f57baa0316b83511511a3daa02765ea511a3daa0316b837cc51102643dcb97cc7cce0a986490510a9f5ad57300dbbc424446ebf4294c7f5b429060687984448a9e687f2c443d770030607f6e63010bbb3c7e09cb85e1d06e4a7fc42ee2c70c50b44356800b9175bdfb0429060579984984f2ca3cd77b09599a9ce62429031452b815e1094686014685e6198344743044e0100434301805b1cb75e109b68490ee085e070850800dfaa800b93024b93a3b16b4231064230407e6445471507431008bb6707468027e089825b443b976446425a9da3a443e05974981a39e07706005433bba429d06f42429e5742957550100b468ee2481a9cebeefa425038216000e064fbfef42967f97dc93e5f7f25ce4484cd6f5d766fca3844797b5cc01a97a4ce49c1cf979c92efa4984f22164f1d94d75a3797206045743b010448c230efe60de6a31a3301f48e00247800dd19e60de6a304814d24686f642e44b9760064ca0029750144d1e5e974bb7f41b92e5f49546b017448010ded5c65adbb9d75a9b0604574e605c6f367b6df6f2490e49cb642301448e006faaf40a31cb6457424a9ad19f41214000271008e4690ed746784524231fe43d971a35424027e0501cb085adbb84295bf5bf90d05042b3c60003c543d3c40006da5bf4e16da3c30003c200030f00030fa2d4586dfebde45056f40a30b8097042397197043d027e5e96fbb7faa4292704de4dd6eb01948a6ea008bb6ebde4590b5994235b656996b7e74230084d201cd5bbb5f7b965965d72cb5de6a31a335684d5c4aa32c91fbdf822c39659656dd7d9905905cb5de6a304814d296a44207c4417e300743d4804d1a9901cd5bd73f7a964964d71f5ca314296e442b4d090842aa9807559842a05d42b04a907907907907f5a2c19649646d67d7902902f5ca304290265654c7f5bfd396647911ec730eff7bbb4d72fd39660a200011e90442ac72903903903903f823c1bb46dd7d96dda97a97a97f7abb3d715ae6dc4345ad6db59790144f9003c00003bfb916da1a90000890002c00002c0a2d6d96708ff8ff8ff8fff5a3bebb36d67d76d6a96a96a9644a64901c00846c42402844f60b439227a2b4790c8a2b43f3b142324b42324b4233b04630e44232358cb94c4e301c88a9044c844801e4f30274304530085487ab0020215d90860100041080001d700701043047f5e80b644e0b61604610a710fa1515105c5b10e90ee8fb7b259800c3af50e0c7dc95f44aa4e32424c43ae42397e17c4c41fa42397e7f2019028488a7017c4881254aa0001b645c00d5f47ac488a2c0127ac477a2c46b00d1204349c17ac4c81084771254233ad44a477a2c0124aa4e33acb313ab43410d4c82447ae4e639551d39442395d21151d1a142395d79701d0174740104742114740be4bd0001190104757ae435474a23626435475a2343100f1624528dc5400130af4750be423393435475a236264e639295a3914520d364b19ca0e4b10f745c03749645c07b4dd4230f7b7b4ab4b114645f5f751f50045301542305b58b71400674600f4e84955fc00b5f74e742523c42339c42308843003442a52d07b4244900c690e4ef22d4665139f843896f79066a42b8e08e28e28e248a0314ce02e43571001f4d30040440024e107265a4748e10d364793358c9e5425b2bd8f9464fd56402146446542b0810000d742a06a42a20542a5122054eb2aa6590d700046102b0002e043042a6f407a00036f42a03c00003c53a82e0154364b684e45d46883384d13e4239a79a79a731d42384c84c84c84c31c42322845c22845c0ed5b874506b48806b5d904fc9a43f0eb8f34792ba423a29a2939f44f103b0f4e61c142339ed5a44820b74dc8e6b00d95fb44074b0cf499a280080034d3de4e36b2e54f46300d9389d245300d9d245364303d47746c54fa20475388a204750d147504f47523d4a146a23d7709d907a4e601445200247b888535b9053c45c22e45c08c4fb27645291d85863781c08c46315700c01100f73d00f00c01600f0f24a100c04247e4fe94c4e744a23746106e4612434613a746128c4233a64238323a54aa4628cf0260855424610284fa45302649c0127ac7c27c646d09f42543aa0e43ea0e5cc04448a51201e2395b54776e046101e0c58565120574974500ae4230ff42a61600008542337142337044d793d5197ba0945666d7c47c47c400582c0da69f46545664100b00204800b09b47911942356a46549d48b0154d94245e64bd00038663d42a03a732a556576e1a464ae65c7a07a00ab02100e6e500e0ab01183c0ab7504230ca75035447f4610bb423353450238a8e8f343f0eb8f34792ba4232e1423a293a444f103b0f85f2b4d5a43b4614b3c8e091000c350cf9f2a285d2de4b674fa4fa4fa4537f57f597e3105b57f446e56a0000da49d6ff4f914d9130092c74d300a00906a6fe02d4f8250462e5676c4254be00600d00704a62b011499051a0d36b0005c006301c36a0005c036947d00011947e00968f0424a142946e49001a71d50800f478009a0955c42b47602250b44101f57e00c00a79078076142b9424c888735bc6e4bc42e7c143e49001d43801942449511c45200401701102a45a8c94561c156444b0bb42313e47c65a42423879651b59a44d6234ae43689d6b742349b00d9c44d74790ed49b01e43a6b748849b07243944400d4e60f94295fd42e4a357542c00b6384567433a342304842a5256528df69b4942e452549501a4b45084c73a252372873872844d5cc03148b4d00212366c6a204654530210d153c4d006e55c4500b242310642a0154367991a74530574532f245312445328a4232ee42364d2f14bd4ae0104ae014080430453017a8500e43401d4675f8a0401945653e46353e4619b314279c79c42335943920c42309643110d7945f8443a4b5c70f3b0ed4277c43053e4465f94361e20000270095522ab5e30245c03815e300545b03500b02c4fe7dd49201a452a808b700e48e44b01042304245216543973e00644e16042b4563644fe4fe01f3634fe002362c45c191140001f3a0b1f30001f35c30e70003618eaa0b2a60002a6a0b1a48ea00036000035f000c6fc4735e4304706ea0244318d9a2601596e03d43000568400fa1173c8fe8fe43045c0814230d788a44a7e6a5a32642318e4230d94231384233254232284230d44a94ae04b4ae3249b74611174610bd4610346e33bc4231f94231d742318c4233bb4233ba4233b945d4620ab4623b86e24530bb45308645303402643302243b463437c57012009b4001242b00982a44f02d0cf43906100986c54205e8d27bdb679785794e1038a787ad4530604530384530382670000384761a94763584762619784f2b3b060f1f9e29dc00e00a00600e5fa6c50240104560da4fe02707100037d4fe00702c000035004c1e54e70742451a76644c00f01547501d8e944eb2245662ea624e15bf8ac4f900b4ab44142b9424c88bd4d173500a5f946244389d8c247597a45443f1b949c02184347449c17744c0094554e319e4564cd6e656701a47f4560046e06e045d1d147f150a450240090044d30194d36fe82a020d2e5300cf5c85d480c53044f0215d44600200051b64de42a1a58984573b355444651243f453b120264240138500097395d5254864c3600575577d39d86345404b62b4796a91fd8ebe3f47944b01944e4ba83f48b4399a012e4a401f1d400500415e0050400172d14d706867df1f60950d5e44631226590ff00085511f0006be1e78c342b0808c34c8c5c19c81d16542ac5b44506aa1b512a1a1450bf9b400e0d6c710ab9610040a14a744cea7598013054c28a1804494c4e74bc28242333742333642333542333442333346033264228347415eef53314297fc00b46800b49d44f32327000032200408228301e00b3210100190ee0000a414300547843a425439a2e4385b000e42c0504387dc5af45400e9689673084531140003074298e762f7b81648b34b545542a58d6c157553a5fc01a5394246bf5a8c1542450a43d56102042b11460894f9c80d19da4f32e69da47700044660953290d25584ab985ec4500094fb00e45402445c05045c4636ab49d66a42a0055085076b5022a384ad7e90d7a134754245fb00200c00960c00a48598b44f0754237f85527002f8a8201a00b42553e5b053e4255076534418672696101f049c0916e47a962a497b5c5e944342a03d9bc03d47545545300f70246374080d01c4e861c4527b49df33b47503848903853c038474a6900033a03846028b42328b48803848833948842954542c2824c715e43f0384e10384762264761a947632087e4b201f4b2ea353642a00f61f430028472c779a401373c43043b0819a348500e0a3431eb0b3c1a54231ef02d09d5ed18e0031eec1a0050128eb66000a1ed54d00d074d23b1d5ec7dc08202447546102200e43d8f41144235fc56a73842449002171d49076c6cb7bf7bf7bf42558d63869e47956a6384258b449436d47d61442436c4d50a448a44535c51f0058ce8ce44c8d763588e00c04347446b11444d4887e942c0197a798081843800a7464d002243f2ed4231028df93d95c4556d009d46b18e0001ee04b8d900b04f0144600128eb66000a1ed54d00d0748ef95958056a9e744a01748901000400b031016c6c48871010d87bb759f304545963103a42c03c23c00003c1fb03c0000c60560c65194593a0a8d6a66a64ad5466c247000f0020057fd8ed002a260a90090bfc87c88fc442955042a68a96f46555c61842c00e76c42400f7894240c24230804484295450857944364885b962344544f5550b28bbc66535c65d51535c6502281581544d4259c446c9c380a02477700e4389174249434922ca5146736737e64532c4b354230a2462904484c720004510334d467267267254f03d47746300d0404776c36c37a962a4565d44921028e900f7c31bc47400e00438f47f38e00010f14300038d4761a887e4236314ed42443149c44637c00026100037b00037a000379000245000378000a147284505bf5bf4ba4614924920246244684530d142a4561a08d4a2d47746c45400d54f4520046f549057749b36743411c01b47c0003666e332d4231456e15674626b944b07d4539c50e447f4a753e01008c01a51201346302100c01600900c08c4741570000f244e1d944e0828418418412d54232d44790a54794442d34232d273605104b9a2d2756993c6ee01b5401238e648501c69b2b743003043042456043edbd5b142b53244f1e70001c28f86d51aab322af0002ae0002ad0001f613043f01244b07d4230f90000d643f00f43f9e101c43f88345d5675ad46c42a88b01f65d44b5d400087877c6fa91742409f42394843646e42531491600549943a5b646300700c44568991570bb9443a0155bd7ec79d0f454800012e795548436+((0x10f8d761509b4991eaf037487a5719f0fe8cbd7808da4956cdd96900d003ba6b2eb7746b02645044ea575edbd6ba5f48009ac5f859eb9bf4804bc832e18599a7247ba5d03100909465ae17fb99eaf84593b77451771a71854002bd6bd59b24b0af9b8df845945994d24d243d60c15311868343be16599a355694b0002510af9b8d8004380174604a447626187ef69429f66ba4faf00b4e75a372ca3c448019ecab8cd6b45444a4628cf8cf8cf8cf8cfa70a705ec4fb6497e05ec4fb74e4cd53a0114cd4ae8ce00779001448844602365a84e3f10003284343f0467176593faf0a24e771286e4abeca4d2f25773480a3556950fa5b640f74f5d4815e5021e1544e0169e742a6224bcac446fb7698c541ac345646d1ac65bac3ac38cc61000978180ff4c970569478442206e158b59e74b747346b78a4bc6bb480bd474a585c03e4a008a6a519e2c42912e9e60085bd5bd46599cfb080856542ebd3423214cdb74a5ee444c03f427ee44444642ee57977715715715715715455468f4789396abd3df88b10064bc433cd1937425f02424ac2f73774a60435b80d0ba959bdd4c68a4560429a501942aa6ff39d7c44846b973d0ba95eaa429de7d3d0067e35daaafd3d0065b0a3a763b458069e38069579e49e306a86b6b505e5a444752c8815bb4475bb8814a97670be465103ec9aa9ea99e2488a6e5004b64dd6334b64dd63360a44f9e19e244f9e15004b6488a6e75af527ee4336bbc969e042a0238c946cc02bd2bcd4294d046100e42a4760b942b18c0005322c00000b942a0b943d552a9801442b0ab0000ab000a9882d0eb000bbf9e04840728c946c4ce61cbd2bcc4818c86bbde7d08df9a5094a033ec6c80c80c8006a4231096b505e79a52c8810144654475bb8818816b50a40be46516fec9519e4d4308c79de4868c79de4868c78c29df00c43101c424843d5f424c69b8ba94b8ba94b8bac1484277b8a424c69ac0a94ac0a94ac0abf277dd7aa774a48742a0ec88042407c5d7ca58734abd9b424d6a8c5d6a8c5d6a654abe5a3423345b88ba3bd1bd1932f52569abda63481abda63481abd42a57c42a6584230014230cc8384d6424433e4caa2fd742402d423de9cdccdcabca66345b4fd9a7724d2e6646e4acd60143d69b57d69b57d6942504f4233efed9970abb599abb599abb4984236584b70cc8384bcddcab48b64298b27330d558c061e12aba058e585eed68bd0bd0584d5f424a6d6296c9d865f644853d57cb4dcd0aa202f73842a3eeccf42f425f45429c7f0264a15373426538bfcdb45601fde8cdacda630ed8424a6c629622eb7aacf014814878949a95f5498979e5742904242382ef47429c7f51167c1fe423342653df8000a9e43ba6968742333c423fcca69423e06c68f5ec67ec747b0039d89d84ac5625624404f3ed747bb51d0acd6f5ec689ddec8fbfcd94ba5919d1e42f64a93e6bfa5da3fbfcd8fa5cd7c4b4475a448405e9974489726eb874805cce84b42ed09d88034ddecd69ddec8cd448bf30e0f429954027ebadf7034e4fb4b42e504df65920ca4c8cd56ca6ca0049dc553cd56e577701177700f7779be5920041d1777150006553b4cf1ccd44230b4423f30e0df2f5f4ea2a48c9ce14d67da29dbdf59db0098b85a77f50a14259dbdf52784232df425278628ba2e13a6a929ab9929ab94868b68b642f42b8b27332cc65547b012e12ab8058ca4569950b55b55a68d876fcfd1cd2f0ebceec744744d94eb52b5248e68201f4746f562142ab99429f65ba0ab44233ed6326a4001632efd78c011ab7d664e6770ab7d664e6770ab7d664233ec42333d52bab6f46e6c8b1006599440467cd1b5196a9d7f024290d675742a3eb48a5452e442f45742a01b4256ba9d55064d942a08053342a02e9a8a9e42333c43bfcc3384233384f242306dd94bcf4233eaa68fd57ca181c2443b0525105719144bc8af58c8af58c8af42447161d75042a65292844c12d52abc27745195f54685ce42520344043b42407cea45999add86569893b4dcd09d41ac4574610064dc0ed44c3e94231b84474ce3e8ccf468f45bcf8a14bcfd5b0a424572b09ccde624294597334ba00e43d43f06243d44f00a42a4d04d04619d278942b591ca3bceb2ce6bd8548a3e7e31c02da1bcdcce456490ab5d09ab442317042303342322a4b7b74defe546bba67034dde9d0802b97d856284233e6e314ce61cda1bccf27e9ed08833496b4e000dd69cfd6499aa67034e4f9cd42e001ec67eaa47eb7468f01da094b9995bcc2559a468ee2ccdebe000781f80da000d5990134310e44317e2c1dc7b4ce287ccb431230a654ec0005047f17c9429c5aea089394a57c6380336f0a91cca43847b7719a0a6400dd635c647b00b0204e90f70006f45c1b9ec4b4a948405e8a6043430180430021430424433d205c6684470005647df4b4b42e57cd84728b9fd83f2fea14294c74c7075598691289514f27ea0726022f9e9cdccc0336f0a914298854506bb84b77ed62c7b4ce145ccb4bda654ec54243d053d1fbc6a2f9b6bb9aabebf5e1425cc66dc4864ad6289ccdf35e1014487468445080d82cca696ab39c98a2a6400d4390209479aeb262e163700801a744678861f2e45cbcb7d05884299200207eb0f76ed5c35c1b9e6dc484425024bbed9e5f64ad573ab25b448412442f4ad470d9f8086ee471f2ea5ebcb7524676a2481a6363964b07c64bd9ddf286175e43d5f981b6164684b30405f84364251b648a53e4bc01e4560100210104755524c79c84db008c42d9e6480024ad42448f42cd4e89343d9c14bc022a2e43b42c007d7e0ec48ac1262548170300200f467087460647e2e599490e49fb700a0100090ec9c607c01000800314946b9a1b48eb677ce1142464794655267e0285c31e1a5c68a2e080a44605e0000504eb3e54505f33e40003e398902072dcbae0cd801d8df1423f546d789d00f46858f525833d81fb73e201000902789a00801007c0001494514440a7eb59c045048fb46e4e717478fbed800b8df1448f3b4d6775adb5c6508efc59985447b013453013d9dd7f9b9efb59af7189343d4a3011712998a2e565442007d7e3e148ac1203fae3d7d9c1f0098345a467b399b9e6445dfdbd7d4a3827f00ab10724809997ce80042502b42349b02f42502ba6242b53020846409867348e456a619c09bf003bca774a6058be68e6a59a5f742b50d5e780248842b50d43e4793e0489764bc9b9c59a4aef91e694295305875a944142481e75da579be565636f39d7ce68bc8cc7de7bc701a56846feff77360d853f91ec5d3d46d425504639a5888d01647bd95804ab04c76ae17388c42b7103df5144244517716f851151101747c0003de45243388b3dd5ea5113dc92257b12a4500bc0003db0003dab8387b43dcb97cce0aec3329c01e109b94255045b0f72481569501e49fe2ed6429ec400f42ba4d4396ba01a42a3d90004765643d80002d198901992e3d700032847ea5c05654eec3258c01d3fd3e9b25eb4b0a5b64076c5f788854863f46e1174233d645094200c006d9c538fe2d07a59941985429885a9c88400f43100f002e2d42902647b027d745995daaafbc64259b6bb8fd4e4505682faae599aadaac42cca063d63c49001f42a0894f046c43e6814390ed43961c92a9b59b544c46d0ed44c07d74545300a00842404fc9afd4e4590bfcb1abf9d429463a5720500020542b43f0f9000512cc942ab9a429919aabcc8cc2ec2aa774aa4a8805f2443bc5613019d9b4d66c24237064bccc5eb2436a5642ce67000711604996456995f2370cf19fcbc98f9cefe47b00a448a55fae44ed7beec05600563b436425623425623768f448094e4c5c3d581d3d442ac5beb2436468002568e6754261f604996ef2d9a6dca3a63ae660874ad9a327f9a3aa343100800287bc2fafe72844d54449743e48a00748642f468aaa7258213d3423a54a54a54a543d242331f42331f4233d19b44230b187abc04543d072305e04f4f9af3efe4684489b3027fae00f003d7beec90bec1a538799a6cbf42a02101647544802800373d877a51a5200fa511d90c700e1d90c7bc1056cc7c5aea09b2a9fa42009b15dcfd3d46d93c639430763b454d642e433425cc667842b01b47787343101b43b872b95ef142908548a01d44147644501048e848b947ee9b142f478cc55e100642aaa8a4eaa9ea9a5001747700687105545748409948497fc94f22d7ad6142908044346244347b0084e14e16be7fc43f06242a5a15a104481d68ad26c3fa4f01442aaa8a4e519e4d713939cc4d7ac9fa4da4da4d63645c49b44c01a47443db21979c92713939cc3c4ba44a371de423911a4c80573575f6f55ce49000f5bc45753598004444d5d518c6e8010b436ba0089aeb42cc2e65f95430429b3d6b3001b41dd374a56b46801086e4d70085bd46293645fa4b53e4574245a501048743d61c505c58f68aa7869161a4a58c5f9bc5df05e1b3eeb1bc4f95bc373502a52b4adefd86161d7504501db423cc1bc2d9942a2235d75d7b87c9d42944c9719ad4259ac461504cbd0e9424442007586d2be3b9ab43d4ff02742b00b62046146110962009fb913cf00044f44f49902242b04053c42a3ce45243485642a4617e206ecc0a48c9c624a9a468623d5e68600f46808243d51600045102692f7eaaa6c9bc5167a00e0a3423eb0c415e142eff8ec15da4250269a6cbf6f302146b46e0284744a701c60b6ad1d900f00e1d900fbc190bf2d031fd8e8b59a48e00a59792e00a008aa553971a09f42a84b3cd9a543f6094d090d25584ab984d6538c40fca7289986f3202affd98cbe42c84346c819c99ef3fb5f2d224fd8f0d6fc44d5dad97eec0564294a35fc01a48eefc73502e48401b929033def99ba3f99a473efb70742501c83444783483499d6a0834447f71aa4514442a475da4725a601346157ccbd00743d007010c33e3a42960b42ae0ee0f82f99842a00542999c47b82e82d82c44c3cc72c0090d469a0270054a3b0c00071e4433cb0003ca693af299b4e44ad99a473e6459a42360d43342c60c0340022014260340003184ed6846ef6e30ca6e1482a46fdb42960b4b7e0ee0d429c964b602047444d8268268264a443d68a00446882542bb3872899842a07daffc00f839948248234425160024511accbc8227268218218218213c94230a15b55b548a0a44230ff993bc0724b0d4f9af36fc44d925d97eec90bf432544ae4450e95b9a342cbd960565ad81f44f00c44c43781e44d81d00d81d45cbbff835fd49008242aaa34314534512cccbc81a924d21cbbe39e9eaa281851b45c4b3439040b20923f432cb4ae0e94415b9a34254d9690bec05045f2016815d5bbb5c4ba44a9b5f6484d20dee43045242324fd4859a51946f034002201a433184ed6f3015c27a42d5d429d797e90d143d0629226912ca514cbbe39ea05ad71744a98e4560e1bbc42bdcfec057c5f20165694940b496945f00e4420d2060d7342992148e920dce800bbedee4f3f5d429e49599d5c429b37eaf5ef43d98b45e5b147b00a91f4ebd7867ea402c842a25080a446a40d788094e4cba809e0c4d6e0b98a4fb0244544fa4fb715fef808+((0x159ae6040bef00443044e409b7adfe9f7a07450a7abdef8aa1754e9f7a07e70ac8dfc429fa6ff6f6b54ef960f6bee68407a98300c47566a4eb00c42a52546ed1700f00ce1aff6f6b514becddb9d0539a998e140843eb7e1595b18a8befce7d8a429a07012976e7e429d585144d6fec54ef96165bee6eb07a43500ca8b0b642fa6b6eb525690d17e71ece8499b043df134d6fec514fa254e429a07016976f3588ff9fa76e5c23000e1595b11bbd6eff254e429553a414ad4257061b6430a1e98b00d43002043001946707f6c2a0c4709f2ddafd65e143128845f425cf4a11db07a55eebeda14ff2514ff9ebb54ecf5a1da1d4310559044984314420a78e6498709440639477003ad5511db1d8f7c046800277543042a43142c5474240107f142ea492fa4c83844230a27aba8ae7dfa2514fe654e42928845f5f6424cf4455db0446764bed2f97d3a890b9a16caefacb33baffe6514f33ba974a514a492fa4c80bb43000b002019a8ae247efeadbec1c64241105d0000ad45efee9a1cece4bb5bc4b243dcb0fd6b5c5e100a7a7c0c5efee9ad4fcefbc54e88f09b4384a4a19a19f7c6dcac546c508797425e234acd16f8aa17514fcfcafb5c45000a7a7d154d695664848fb46adbfcf7f7424a175144298af88861e45548e9d542c56a4e74bc19c7e59b495a40742309b4602f164202d47407fef52667ca2f8cafa4f7b74ec46c508014478e23478e2249842977a77a4859a377a4854704807e648060c5f543d648427002430d4dfcefbc5144d6beba6b4364315166fafdea890e90009d1788788f638077be00f42b9736424531d94232645d52134bc64844602e96064d427a1547800998642cfbaecd406f2a64854742c90f490ab26dc42e547425004e1959af4a00200843000e684a1347000856043356097c00e77e00e91802d62848407f51d0be4840be4ad0089ed68466c68400e96e4450168cae2048542509491a12442577ed9f4805d7a885d74ab5da6ed003cf2df2dacd9000eac9a85623beabea96ccf34d9cf3436ac9a85ed97e98784ab48e028003cf2d7fecd405f2a95142c55201765546842cd4ea2f01a42401153944ad8159af779c0514002e4e424885a87a874bc44b00d00c79051bfab7ea42c5f54985655d454fab106c4300034267fb830fe85ce008654a7f4730c281fe6aa50639a58d14a44a379724d2002aa1636a6f05145400d9a2c74494b9ccf17b8806f34a79b6bd14a44a9b450d20e01648cef424e215884296164ab45f5a94b158758c8d842544f02402042444b75f42a01f42358446c43d74c44455284083411c00800a0e14880515d2d2ccf1768006f76c0bad3ee789394ab456dc457ce9d13e699e0dab64359748b45901542401d42ba55cf0e0142acef5f6e216a2d88004dde9abb0ec97c0bad3de2df7004e4fe6c42c480430a3aa321c146c54fab1072c4363d46800e47884090f58c0214e853a4560208f416585653a45600e02100e029614cc0fe85c70a700843b9f343b4b20034730c26f6445bc87eaaa6c9ba92be343478946300801c00212da119ede20bad43000e43478900c00200849412d4558bc79bd90726439be9d13ec5b775ed02642b48fcac46bb8fba5f12d6c9eaceef94593b7701600284b48fd6db8fbd5ad2a0f42577e42e9d746b043466440854f05404a84e3fceef94594a826af5aa9fabe8438ad144865249d949f60f61ecbf61f0fa4158b0065e582ee074246babbaff3ad1448c65cd99d40eb53f0eb5438f3454446f4cff344d448c65cd8ff9ebb9eafc75939d4ab546f4516c0937012f05ced003a4ca83f26d12d124500034685105eb42a448a836fe87442eaaa231e00007016d11fc75945c6986acea826afa3e4bcbe863588849d949f494291a8ad187f36849a637661448584e7cd3bf33bd7fee59382f514aaa23164b11743b00400301de8e8a3166000b8f6c5a81fee594fb85934291a844d6f6ad036849a5426614485300d2e7ccabd0f46042a43955ffe44324c05c6986acb481568acfd10f4812265a46cf8543047002497c00843307f62846002d46002d4b447000eaa34854706ea00448547000a5600024ad6c2a0c65a65a9da4315ed11c00d61f4f307aa5d12400300d77e00a77e00a48500300d77e6fd03d8e843113e454433094e17fb8594429f94593599568acfc0afc645ff04e3f429f945948005bd42b44544c57e94796899143e79344c9e86439da49e11c49957c07a44a44f57700a56900a56957746a4e0403454440e16f62f60424ec45254c7d6c9eafe55938a32095420025ed0670002a7000a81b804296f8490e7bfe5594f89f6d593d0f4605104230b446042afe443b4934c0be75bc610cec1304434ab4687b1e7a003a7e5994bcf93b6563d4bc0144841a75caa4b04244a4e833d53f4565774e456246897d01b4d005bd9c594fed593be742b64d552cec4025d74ab46801649ee7a47b0104789d7e1f5994234900039bf003824cebf89f6d594f11be6fc644800af045c8e5548142cf294bc547e79f11b64baeacef62f4986186e0038c800c4780026e7ab5c70d3ad3bfed594fddb7c593599ab0f2948642f481912f3efddb7c594f5fb7c59377c44802744879265142cedca59ceb10f44c10f44c401ac662842f4ad00892654647002410f4608e88e88e843143a0d3f69a51a512354484a3e6d915457ba8bd89154bc0814841ac48e002acdacc473473e185994bc448a0756b4804aae8dc04ba6b5a666f75a4f014da5baeacb4814bc4804240a74d75900104ad028e8d0a289cba6b2e5996ee42c50d659425a71a6361f4f3caaf5fb7c5949d0659425a7185461f430003ca9a5950faf9b8d00d477a74a7442a23d00040042a3ff000205a7f260000a05cc9468be5d8e7b8442013f8774a42b4dc1af84a53290d1bc42a23c42aca8d8ef86ceac6dc8fe5a591ca3ceaadc59a9e74724aa440472efd59a9e742353b4b701642a061defe549bf64de78d6442460d46ddaf73560d50463993fc09201a4397498161e58c8af58c8af58c65244c00c44c12d52adaeadd4d1d40b8a63dfe7add42a07cd40dd7e1ea03a03a03dad70743894949043946e72502270f44d8b95b082e03d02046000a49445301f44c0510080090bd00a0090bd4354540d14f8020462e56e1e8e5a02a02be4c7ba36d76429ff8fdfe8bcd2fcadff0168ca443b5443748642b650dd8d98cbe019f19fdff0ddac66a7e6429650d44c00bad654b50ba1be342a0beca2f10cc4f10cc343d62194eb52b5242ab99d8b4506bb01148ed5da42ef873560d57c94a57cc092014ed0031ffb4af32954b60c7bdedd8c002011e774295560074257714394e10420104527816341e300018377fc605ad46c50560dc085ad4344ada78a7eaca9c4f9ea774687719bbcdf9cfd0ccc8f7449524fd48aabd89d8dec2d8de65c0fe76d8b501b37eaf773ce59b270ebe290e5e9e1dbe05054f44ecce842a70657346f7b7ce9a4f4900176864259194293fe42382e0684233fd000083443be142b456b9abe046c4bdac5ce842f45742a4319e8541dab000504478a6d629a0045100b6f600b4475425a68ae03001e0020534f34460534313fc4233fb5051a1abf7490bc423d41915430468ab9eccdaa9752545d743b00e4ca00ece45428c1a6c9ac81200b42b4804654475425a66228c10304e105372d0000534c42704233fa4233f9abf0c1dd745468b44a42582842a0505650114787f0508fd7daa6f32cb5e956900e8da786b8e8b157701e508dd279ef31aba352e5842964d0894233f8ac95051977a958747443442f02243157ece0f8178a9ebe76f32f28f880000e9e734e7003007a52bdfe75d8c43100ae74e72468590490e414299805fc49501a6feda9f884b2e734480214b24a700443bde1fb2edb0104e62569b79b74354630104630454790454790104794441604231605339b79555336c687e4355339ff9ff9ff7ad45311e43546011e4e611e43543911e92b92b4e611e4e695d3f758943f0b553f05b4f83f6d2ee72768d4e429e1c42955696bbab8a201e47544478163422d000183b9def4edae1c5ad54f56846f00ae11ffa423f5482f4e846fc08edae1ba7c99a64dc0742945c49046ffa6ffa448f3b5e1da700243056500c43b8a8a76006ce7dfe42977143a014df4fdcda8429e1bfa176942f85ea38dfd094e5bd8b54ed5dfdcc06ac8e0b55057346ffbefc554efa110f4ec8004307a2438dfd00d774baa4d6adb73516c50b42326545d2eea4558601dca7ef7fcdf6b54ea7c9bf54746846dce64d67e6573451bdd55000ce1afcdf6b514e8cba9429da744042a9d782d040a7677743000f0021dbb7ad8aa7b4e443d446425a7abdefc5514ff154e5e143148600342a46bbdd71fe71ff1514fb954ea7b809647e704d6dfc4d65465735ee00f655c9ce14d67951952951da248e9fc5a74789fc5a74789fc87253a01144e1ac44e04a42301144a53f06a45300f8de46e01a9db42484b9db45444a42b05bb89e135999255730039d6013f31ab8352ca44686f6485bdcbdc59000cda65857ae9fb9fb4bc4450158dc42495b5f85857ae4368b74440060245639135a5476d65eb8c0f4ce0204ab48a42c01242bb96b5196a590ce576cbdb599440565006612dddfb14d14364760b49765178be5d700a5f2ac16928be423d41fb14eb6ea00e0104600108712e74a04439f95d7ac1692dd7429bbd4230225f243543901000e42402e9a8e2f768013f874fda6f45c05142a05145442b117000c740b0000b9cbda84e45d4ca44b6fddfb4308927c99f742c5840005d456243548e577aa9ecce2ff86ce3517ab66ce654ce464351443f2c74419f699047b5a501042f7554533f500801c79c753d27bda84ea3646adfb5a3a5fce244d590ce14a64370a2e6f730588fa0a37c05021a5c578aa159a4474fd50d5e780200081e50d43e479119489741bc9494110000d4bb7844a429647610d0edfaa79ca60424e248db9efa04e8c05cb75e142cab25b4e19b785245ee781d0e64dbd9d0d44c25a42aca3ce351742320b5d7adc4d643d46fc7cce244d42ace1790447e6f6a34304596a2e546bba6700bdded6499aa6700be4f72842326543643d3f47a958747470f438453ce05b400261d00064ac5f429b7698c599bd442962e9f4610014e6e7ec79d09b9ee4318d903d42379dfc3e109b9425209434003684a78478476f724815b0a9a4354a6006a9d003958bd842450d8026594396ba57443d01f56547647644e3f345e42b46303cebb54e4295550be9f44234e4e6e7ec959959fc3d3fd3e678da4510565cddc04c84271c83b5a59659620893444c08644c0ca44c5956669f19f19f1f754817a7918014da59eb99a8322354e3e6da77429ab39c944e9a0cdf017eb3a506bbcde971b28d0cd894d643d062a765848d761500549904ff034f301f446769ecb5c644a82f9d34e37f051946f9c4f9e6784988b0979cdeccc762b27429f66ba76e30ab4ce0f945d63363345d4ed9ef03d43f0054cd4607a69f09f09f01069ef0ff5aba750ffa750ffa7500ba7500b07d0000ff07d9eeac746043f015ac74626b918c4624391a14390684398829cf4854253f2ac6000530+(0xaa460df2baa460df595b44829090d24ce0d24ce9c545320289b453422453bf35b4a465b889b4539c545309f453bf24295770898f144400657344bef9fad4294e443d4e46cc43d01e868565a07a7d44eead42966ca86ee742966ca86de27745b064742446d42564745742a5cea1006242449000e5b0009539424010647cb2000ad8fa4a0a80856846f5112cc00087d43d01042b49c4460174d742a47642c556007cfc42af97fa4a064298aa42a46b51101398743d68a02156550da7d499dec4290424e3a2a48e01a68b42301a84d9d54564920426030110509a256a4bc46e04445591700563c42142323ddb25994298aa6f36f80135906af4240214ca02148046850d4404bc42e003f3dac4398e30a80c6dc8f429fd7a80adccb476460d01148eef8db9954b60febed6febd07a59941be2cb40045010275e9e1d4d6dbabaed62cb49fe46fef8fd043d64854742fb5f87adeb5b46f16100049f51c261754101d42b00a552027cf04295c442b90f7f47879a4d04aba3bde58bff43155f7136734d1d35ee705764e2f245f43053e5a9f794309e49e38069579e442aa270044254cd430457957a5302d02101205c7c751105c42342042341f4e81faabe42a0d8bfd429089a73577720425010d52bff8e864809bab64d1d35de26fe6fe4258284908f042efd7684478c80c8043301442aa2700460c4cd4670146cc4ad7e702d0210160a67c745605c51d41e4e81faabc42a0d8b4ff0cf34f0cf76d0505c5e9a86ee7d0505c4b4ad3de281401e839463040936be142b8f0be5fd056577a431448b5f993dead675ee42e002dba8d8aa8992bfebfe4d505c62848a44505c62848a7209b05604295fa5609670060074304259dbba24bc507929930cd3a334685c442b4460174966eb439445486d04ab83bdca47724687634859d67634859d676377e00ada6774a8c4cd45f42401f87f6b645f5a95a9f7979eeb9fc09f344345c007ad705c4b443600c563abe76fbfd77cbdb9fb9fb9fb525a0420042364d09742309963d45272f01145902178c454626454516f4648100d56900d869ed7424b515734808b0d0ad0d556ca3fc000e6f351645c00700946705c51d0be00c563abc76fb4fdb9f28c0ee8a7085db45fe74c0ee89481bab44e43a014e2efe1da871771d4bca90fe1c06ac8e4e94da6de0428799f482e2b4510044486e3f0b214000d18b19a6ce041454ce0d299f45de2b46b4cd448004448f0b125000d9380051b9b89b87b8f444e458f4e472c49541d81b19c01100c53a16542ac5b9e9f0644a552e80c0de8a7085db452e77d0342447392942cab27eac40013ef65ae4255ae5334250575339364255ae54358c806468ee6f7ec0de89f8e873429c7dd509e903c4232ed4b647fbc4f8e006bc373584356b56b47b00400642965254742503d45549165d41c4231227ab01c4d14f8096000b3fd034240137b8d4e4814ac508016bf44290c2423cc1dae59944050857ccf74299ac460451d187ea9ac46046bd9377c505ad010f70c430720430484034ffef8f571adae7f89d91801454342343142c01743043e4f300649907f00d026002ecfa454304e1072435573586d1aaacdb8fc8d5854ecf5639423001639a1d77a77a8738738734986390178710d244000600d003ad5026002db142958445de9145ebfc4c83844300a200010ba8ae7da25d1a429020430ac7e915b1bfc4c80bb4477aba8ae244297067be797db8f8dee9a1c66b6d30914c87c66d3cb304fbb29c80067c66ba49994f00df0ac0cf8dee9ad4f4bfbc54e460438f7cdb79ca56100ffda41bd0200c65946103d45443d4a7026d16f8f57151c514fd2ada66b6d30af4c842f4396d3cb31eabb28d943901469e002a2647700244c07f477f0ad15e2a008795548797d018c04bcdb642b4332e6d0001044e01645c0e90bb07f20b01307f00e00442f0070c7cff41aa6e9fd88cb5dfd251c5144290818b978f12fd284e812f844571adadb771faa5003aa5fda419d02a1545c20b9ee4545f50139a5e227084bc00d43ea09ffef4bfbc514beb44d4d971a00dfdea89f6382f58570600b42470444744a8f208c565fba429f98fc8d5851453e5f84364385ec76849c83a4244594900115394a942a01144f00f0f7465c2183542461a69424a56ca1f4230c6cad24aa1f6d054ee2a6ea0ae548613d0142f5f742b442425db6869050d009c6002016a5e0e90bb00700e01300700e00442b00700fcff151a6e9fdee18615844bc00d6bbf98429f2bbc774042e5a77be485468efff094234184232fe8caed57725688dda88498a58ffdb31e889ba43001fdfa9e04680046f5008425a3b501005e29ffd4300cf431e88439a1246dbd99e04685a7430a10586b3ed92429f59958514510a9f42957542c00943d42e01a454539aaef09a95ed55695b08dda53498aadff4e82bfb63745c41743b42f9afdc663d42f4874254b3107487424db5f084d602045f4309b344f47112446c42f9f6f154d677543d48670b4574d64304577a7586b3e42fc9ecfe4ae4434d163d7d663d7d663d63c00543b5164ca81343843b43310043ba13e87424ad9478ad9478ad99c775d42455042999ee5942946142c7a248edb5e25425885a87a8748e7a2424885ed85637d663d7d663d7d643663c1005d5ed4bfac96707e29ff4bf75e1b3ed929ec4bc0b265347b00600a01b48846842c020a0d02042a03d7c5022cc0bfb542ad643d0bec59d99cfeadd452440008cfd46c63b430e87c9008543b453026917cfd70948b4b3ed4bfad79fb6ff5c10c1087b51749401647902847911447956a522b9045487b43d42ee7b5aea567be4cd43d4445a7ed36dcacaf70a8f7ee54150842efe06dcacaf7096296346e1574232fb42949b012e90ff04295ce0424e30ca4232fa9795ae9680064639a95e844e00e46a0ca44a4ae01100e4673a1439fc296346e0a84232fba9949b016e90a8e8f3ff763d45002248e442fd94adfc186101f5db66f002ad8bf9bb1a0a59a447f184d6424ad001b6f19607b401543095b48a4b326947b4390b484a03700f41642a78d44ce5dbf9bb1a064295f47734804bcdb38c74ba00848a55f024a624504630214e853af160444555f68d76eb01d4304635c795d1b74b1d704295f4498e8f4291fe4d242b022e309ec42cf6d593bf88710104974ce01043d44802e0034bcf93b655e15a770b50842e85c957ed3e85f70a8fbf858501f4ce01045002e6f3425e1f4290b9423149b6352b9af498a2b4575bf01343691301e63a58a0249e60f54532314239d9117431c5843dfe09ec42cf6d594e865770144bdbe6ed2935f3670f454466e284e4e79e86c8da39acee03591788f787c6e84d59e85f70962feaa8fed25fd0b6f364840bf45442313be2817e4c842f028f3e4814ac815a0844743d44b476de5006a9dff0fea962cfba24a8fe034bb6f3a894bb9754bb590f78442439e845e3450edce274b30b2653e264250044bc021618652003028f8c4f8db4552d911ba8ee4237f001e4524763a14232bb42304a73c43d41542341442323c42a2bb42f4250884680455894681ac034a431ac0374307834eda4363143d1ac42a2bb6b32bb42a1ac78dfc2ffbacc480a35a724bc01ca084474409ce448010003de5541a8e423413ff78937e343d97a4501bb5f74231bb94e4257434904370a2998ab0fd9ffba8dfe3acdacce2700e4480b2448027e26a734aca3eb0e028f8c00507cdb4014003d91b2e9188db0bf5a4546997a0cfc170842b67f4ec43e96a00e5b000953998f4bc764004f1e000ad8cfabb1a0a9636b7a086bb00b447f189fa5019d700701b4246565400b94bd8c44b2648007cfc5b142bf97a39acb9d0b7dd10cfba2496293742cacfc0aad2486a0f95ff17931e021c245405ba84e3ffe3acda8dad254ef17440013e021c2003009cedac43984474a90000b44790b4ed1e00961d11cfabb1a066fc87687644746000b460ed164b41243e642e8e8084ac4bcdb359a44a84df160448b89a05d449b00600cdb2678e8f42955f4420b4466d6febc424ac2b2d9e542a67eac27fc8e17926bef73ffc95af3f01601c4950feb589bdd4ca3347b01e5bca5c00d47756274100a42a44f0f742a29c00029c42b72942a32995c43d461265a0d2e242a02f7c52759a52569aafa7ffc43b0b6448f3f01201c026a95eaa80842a9734686af43ba10ad7aa6c9ba9277456b42501f6f57fa99191646f9a0be99ab45045681851901c45045601156542e022fd19b24d256501642a0114669b24667a7ad7c40f0e5e142c033440df6a39d62a794794e91bc4a10044c6d24bf543842c7716ba04201e45242a4531e3488011cb1893d84a4200f71d4bca9091806aa22a22a224a979a9b446106ab6e41146122fdf3eb2d82a5a3905a44474a96a0fa3683c5d44aeb4a5a3905a452c5a499dfa3f24958478003824941985429ab3e2dcf95448a48a4e8357caaf429bac1bc6ed004067a014d6796fbb58859a9536b50117a745c42c55042b575009539aaecf98a44489cde83012a53aad5e14254447064bc0207594304785ee00571851da3b521cf893b57e57e1554235a10854a472c5e94bc72f42c4ba49c42c01e0094550100274309b50800004104539ba753d274d64f34370b6fbb6a24d64ad47b006e81f089589bf002cb8f07e82f07bf7bf6f4a63d51b43d9f342986043049513e00208545c0858cf009085a8ba618b15a74bc02079342c43a01551d2de48b08b44803ecf857ff8b637ad687164d8a9dc67ef425765ca14d64864d6774e81e2542964de7842961c46800842306293e51f44501901e48820a00008965244d4e840f47b636f39f8b542ad642446dc62705df942946ddafbf6f77bf54f94acbab44e6ba00f01e43d45322d48801386d05344a6340512c963705e86a678bf4429b49eaf4d6e4e5e109446c5a9a8c643f15893cf75c64b701646843abf34d6a1e486a1344143001586542b0064354d7b0184842a847f99bca4817e77e75696eb01a6ad451bf1a662aa4354544fc49b4e938b49149d446bf04fc5e2520e6300dbbb40ee096787dc012f1442300943e46c0020095c71b76ed4e1013b9b5c65658334fb43d00efe77ea6f201677343abf2793b1bdad4290084f99e55f24d14e140d0006be0084950ca92293358f5a100c01100c01a7dcd26c3f5997e78ab6eb043475013604bf15a34232aa5400d74fc49b40c00038b43102b49d552bf043105249e601fe942340b42338a45f780da3be4fe99cb38aac6780cd79e90b644d4b68266499e260a826423f064e3e806787dc016f1443b00943e43b4991535c71b700040a4e10134a6012a5fcf622e42322c441edde759774244fd45c42550d45453943d009da9cf62fb42322c4230e9eddedba7b4e4808873e7eed0fec54e4295534ad01e4304780064f31b644143100a46c4310204ab424f13ed0fec514f12d6c54ea7ba3f01601443bf35e7f7a79517b442f6865ae75d42c499ad5511ecf9d4c07429d5854e9d4ce69d05395efbb0 <<<31992)) <<<31992)) <<<31992)) <<<31992)) <<<31992)) <<<31992)) <<<31992))
def edges (i:Nat):Nat:=
 Nat.land 0x3fff (Nat.shiftRight 0xc6ff171c4db0fcc3330a6c20705dc0eb017bfd2fd2bec2f8fbdbaf4fbcc2f13bbdaed9baf6ea1ba16e69b936e32b85edfcb78adc8b6bad94b5ead61b522d2fb45acfeb39acceb2dac9fb222c71b16ac44b0bac19b012befaf6abc5aec2b9bae1ab72ad7ab4aacdab22ac3eafcaba6ad6ab0eab0aa76a8aa9e2a66a952a42a8c2a1ea8329faa7a29d6a7169b4a68e992a606970a57e94ea4f692ca46e90ba3ee8eba36e8cba2ee8aba26e88ba1ee86ba16e84ba0ee82ca07680e9ffe7f09f867d29f0e7b49e9a7989e2a77c9dba7609d4a7449cda7289c6a70c9bfa6f09b8a6d49b1a6b89aaa69d9a4268399da669997264f990a63598a261b983a60197d25e7976a5cd97025b3969a599963257f95ca565956654d950653594a651d944650593e64ed93864d593264bd92c64a5926648d920647591a645d914644690ee430909641a903e4048fe63ee8f8e3d88f363c28ede3ac8e863968e2e3808dd636a8d7e3558d2e3418cde32d8c8e3198c3e3058bee2f18b9e2dd8b4e2c98afe2b58aae2a18a5e28d8a0e27989be265896e251891e23d88d222b888a219884220787fa1f587b21e3876a1d187221bf86da1ad869219b864a189860217785ba1658572153852a14184e212f849a11d845210b840a0f983c20e7837a0d583320c382ea0b182a209f825a08d821207b81ca0698182057813a04580f203380aa021 (Nat.mul 14 i))
def headers (i:Nat):Nat:=
 Nat.land 0xfffff (Nat.shiftRight 0x85980858c18580185441851c184f4184c0184b0184a01844018438183e0183d81839c18324182d4182c8182bc182b4182ac182941828818280182781826c182541824c182441823418214281dc181b01819018170180f0e80d0180b01809038014e800c1800417ff017fdc17fb417f9427f80e7f04e7ec817e98e7e6817e6017e2817e2017dc4e7dac17d94e7d8817d4817d4017d3817d2817d2017d0817d0017cf017ce817ce017ca4e7c5ce7c0c17bf817bf017be017bc817bb817b7817b7017b5c17b4017b3417ad017abc17aa817a9417a8017a6c17a5817a2c17a20179d4179b4179ac179a0179401790817900178cc178b8178ac17864478581784c1784017800177f0177e81778c47704176f8176cc1768817670176641764c17644476141760c1760017574174e8174d0174c8174a81747417458274301740c273ec173e4173d4173ac1738817380273601733817308172cc17278e7244e722817204e71d8e71d0171c8171c0271b417168171501714817124170f8170f01709f5707c1706c17058170481702016fb816f8816f7016f6816f5016f4416f3816ed816ecc16eb416e4c16e3c16e2416e1416de016dc016db416d8c16d1816d0816cf416cd016cc816cc016ca446c9816c9016c5416c2416c1c16c1016bd446b8416acc16ac416a7c16a3416a2c16a20169d0169b01696c1696016944168fc268f4168e8168dc168cc1689c1689016868168381682c167f8167e8167b8167b01679416764a673c266b0166882665c16630165fc165c8165b4165ac1658c165541654c16538164fc164f4164c8164a81649016484164681644c1643c16408163e8163a4163301631816300162f0162e8162e0162d8162901625016234162241620c16200161a816190161881617c161741611c161141610816100160e4160dc160c4160801607c1601c1600845fc815fac15f9415f8855f2815eb815e9815e9455e7c15e4815dfc15de015db415d9415d8015d7415d2c15d2015d1415cfc15cc815cc015cb415cac15c7415c6015c5415c4815c4015c3815c2c15be415bd815bd015b9c15b8815b7c15b7015b3015b1c15b1015b0815af415acc15ac415a6815a3815a3015a27559d41597b559701596815934159184591015908a58d8158d0158b4158a81588c158781586c158601584415820158141580c257f8157e0257cc2575815730156e0256d4156b4156984563415610155f8155f015560e55401551815510e54d8e54b81548c1547015468154581542ce53f4153d0253c4153a815384453741536c1535815340152b4152a4152981528c152801527825270152481523015224152181520c15200151d0e51741513c2512c15100150c8150bc150b4250901508415078150581501c1501014fe014fd814fd014fac14f9814f7414f6014f5754f4c14f2814ecf54ec414eb814e9014e6014e58a4e5014e2414e0c14e0414dfc14dc414da444d9814d8814d7414c8814c8014c7414c6414c5414c4814bc014bb814ba0a4b9814b7014b5c14b5414b4814b1c44adc14a8014a7814a3414a1414a0814a00149e8149d0149c8149c0149b814988149801497414954149481493c1491c14914148b8148a0148901486c14860148341482c1482014818147dc147b0147a414780147701472444710146e0146d8146cc146c0146b81469c1467814668146541462c145f8e45e8145e0145cc145b81452c145181450c14504144fc344f4144c8e44bc144b434498e44881447814470144681444ce44341442c14400143f4143ec143dc1439814384143641434c14344143341432c143241431c1431424304142fc142f0142e4142b8142a01426814238141b8e41a4141801410ce40d8340b4140a01408c1404814038240301400813ff813fe413fc813f9813eb813eac13ea413e6813e6013e4813e3c13e2c13e2413e1413e0013df413dc413db013da813da013d8033d7413d6c13d6413d5413d4c13d2033d1813ce813cdc13cc413ca413c9813c9013c5413c3813c3013c2813c0413bfc13bf413be413bdc13bbc13ba8e3b1ce3af413ad4e3a74e3a5023a40e3a3813a20139e0139a013970139601392843900138d4138cc138b4138681384c1382413808137bc137a013788137781376c1376413748137341371c1370c136e0136cc136b8136841366c136601365813614135ec135c4135744354013518134dc134c8134b01348c13478134701343013408133e8133dc1330c132c8232c01329c1327813268132501322c132241321c131fc131ec131e4131bc1319c131781316c13140330a413080330641305c1302412fec22fac22f8c12f6812f4c12f3812f2412f0012ef012edc12ed012ec4a2ea412e8412e6812e6012e4c12e3412dcce2d74e2d6412d4412ccc12ca812c9812c9012c8012c1ce2bdce2bb0e2b88e2b5412b24e2b10e2abce2ab412a8ce2a7012a44e2a0ce29dc129c4e2998e29741295012934e2918e28f8128e4128c012890128881288012858e284ce284412838128301281c428141280c12804127fc127d0127c0127b4127a812798127881277c1276c42704126ec126e0126d4126cce2680e2630e2618e26101260812600125cce25c0125a012554e2538e2528e24cc1249c1246812424e23f4123d812394123741236c1231c12310122f4122e0122b8122a412298122741226c122501223c1222c4221812204221f8121f0121e4121c02219012184121681214812120120e8120d0120c0420b4120ac1208c120841207812064420481201c1200c1200411ff811fe011fc411f8011f6411f4011f2c11f1811efc11ed811eb811e4811e2811df011dcc11dc011d8411d7c11d0c41cf841cd811c9c11c8811c7c11c6841c5c11c5011c3011c2811c2011be011bc411bbc11bb411b9011b4811b3811b2411ae411ad411aa011a9411a8c11a7811a6411a4c11a144199441984419701196011958118f0a18dc418c81188c118841187811854118401183411824118181181011808117fc117881177c1177011738117301172811720116f8116e0116b0116a81169c116741163011604115c011528114fc114981148c1148411474114581144411418113ec113d8113bc11388113801132c1131011304512fc112c8412bc5129c112481124011220111c4111a411198111941118c11178111581113c110fc1107c11038110101100410fa810f9810f4010f3010f1810ef810ee810ed010eb810e9c10e8810e5810e1410e0010d9010d7810d3810d2010d0c10d0410cc810cb010c8410c3410c1c10bf410bc010b8810b7c10b5810b3010b1410afc10ae410ab410aac10aa410a8410a7810a5410a1c10a0810a00109f4109ec109e4109d810978109701095010944109141090c108c410830107b0107a0107841077810744107304072c10714106f4106d0106c4106b4106741065c1064c10608105f4105c8105b0105a41059c10584105781056010558105481052c104fc104e4104bc104b0104941048810448104401042410418103f4103e8103d0103c8103b41039c10394103641035c102f4102e8102e0102b8102b41028c1028010250102401023410218101f8101ec101b0101a01019810154101341012c101281011810100300f4100c4300a0100941008810024100001 (Nat.mul 20 i))
def locate (i:Nat):Nat:=
 if i<2782 then (0+(i-1059)*2)*128+2 else
 if i<3089 then (3446+(i-2782)*3)*128+3 else
 if i<3355 then (4367+(i-3089)*4)*128+4 else
 if i<3515 then (5431+(i-3355)*5)*128+5 else
 if i<3634 then (6231+(i-3515)*6)*128+6 else
 if i<3730 then (6945+(i-3634)*7)*128+7 else
 if i<3806 then (7617+(i-3730)*8)*128+8 else
 let j:=i-3806
 edges j*128+(edges (j+1)-edges j)
def joinWord (a b:Nat):Nat:=
 Nat.add (Nat.add a (Nat.land b 16383))
  (Nat.shiftLeft (Nat.shiftRight b 14) (Nat.add 14 (Nat.land a 16383)))
def translate (i:Nat):Nat:=
 Nat.land 0x1ff (Nat.shiftRight 0xfd7e7f1f7fb7d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003e8000000000000000000000000000000000000000000001f3f90000000000000000000000000000000000000000000007c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f87bfddedf67afd5e9f479fcde5f278fc5e1f077fbdddee76fb5d9ec75fadd5ea74fa5d1e873f9dcde672f95c9e471f8dc5e270f85c1e06ff7dbdde6ef75b9006e36e00000036db5da00000000000367b2d88000000000000000d86bf5dadd600000000000000000000357aad4ea34fa6d2e9000000000000000000000000068f45a1d067f3c00000000000000000000000000000cee73379a000000000000000000000000000000000199cc0000000000000000000000000000000000000032e000000000000000000000000000000000000000065b2b94c9e4b2390c7e3b1b8cc5e2b1388c3e1b0b84c1e0b0380bfdfafb7cbddeaf378bbddaeb74b9dcae370b7dbadb6cb5daad368b3d9acb64b1d8ac360afd7abb5cadd6ab358abd5aab54a9d4aa350a7d3a9b4ca5d2a9348a3d1a8b44a1d0a83409fcfa7b3c9dcea73389bcda6b34004ce6531984be5d2d964ac0000004aa532893c9a4b2491c8a43208fc7a3b1c8dc6a33188bc5a2b1489c4a231087c3a1b0c85c2a130883c1a0b0481c0a03007fbf9fafc7dbe9f2f87bbd9eaf479bc9e2f077bb9daec75ba9d2e873b99cae471b89c2e06fb79badc6db69b2d86bb59aad469b49a2d067b399acc65b2992c863b198ac461b0982c05faf97abc5dae972b85bad96ab459ac962b057ab95aac55aa952a853a994aa451a8942a04fa793a9c4da6932984ba592a9449a49229047a391a8c45a29128843a190a8441a0902803f9f8fa7c3d9e8f2783b9d8ea74399c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5429948a250279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c058281208038180a04018000401 (Nat.mul 9 i))
def masks (i:Nat):Nat:=
 Nat.land 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (Nat.shiftRight 0x1fffc7fff1fffc7fff1fffc3fff07ffc0fff01ffc03ff007fc00ff001fc003f0007c000f0001800000000000007fffcffff1fffc3fff07ffc0fff01ffc03ff007fc00ff001fc003f0007c000f0001800001fff87ffe1fff87ffe1fff83ffe07ff80ffe01ff803fe007f800fe001f8003e00078000e0001800020000000007fff8fffe1fff83ffe07ff80ffe01ff803fe007f800fe001f8003e00078000e0001800027fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fffdffff0000000007fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fffdffff7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe0000000007fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe (Nat.mul 324 i))
def records (i:Nat):Nat:=
 Nat.land 0xfffffffffffffffff (Nat.shiftRight (if i<470 then 0x2d4585e415b7882a02c2c2de1bd46502a06102cc593072880c0182fee003ff7181807f6fe45c3fa5480607f2fd14cbf84900307e8fc9f995e7407e07e455df89587d87e02a0f49e995e7e02a07a4f45811587e00307a2f3d7ebd033006079e6c0d93ce3a803054cfb1033f03e00c07d8fa5f5bea6302a07d2f89f43e76c07e07c4215f0be07582a010af3099bcd5c82a0798f1de5bca76006078ecc5e33c5428060662171c030f728030542f99f7bee6900607cc4adf2be47f02a0256489f19297902a025cf249692c6402a0792f11e4234788030788c2de1bc25b003052ef7df693a7b80607be465ef11a8f006045ac0de0b046080f04c898d3137f5e6360756ea9d4bc06e80306fcdf5b437c6b00606f6d7daf37a7e8030744e85d03a37a00306f2d5dbc3777e00306a8d4da93768a00305a0ee1dbbb66e80306eadd1b9b727200306e29d9a1b707e8030598ed5653b49c00c0766ec9d8bb06c003074ee99d2ba44900c06de98db736d9200304c0db12f36b5900c06ccd952b3647080306c6d8929361ac00c06989b52034b5900305ecefd6ebbe64006075eeb9d6bac6583c0756ea9d4ba86e80306d4da5b43677900606c0d7daf35d8680306b8d6dad3598103c0694a29a4b487400605b0eeddd3b9640030744e85d039f7a00306b0d5dab3559480c06a8d4da93518a003068e9f9a33457400305a0ef5dbbbc6a00306a0d3da734d9e80606889d9a1b427a003068298da033f82806036acf85939b7401e067c3485933d7401e02e0e74b7b9e5a806073acd06639c5a8030668e68d9328628030734cf1ccb98840060678ce59db3a840060672419468f46280600b8e55cbb965a803072ac91ca3255b0060648e4191b91560030720ce1c7b8e8802a0670ad19bab58802a009c6d4269b634003036ac7590b9341006063ae358e3924f02a071ae2dc61556382a0716569c515e5b02a0668e20d9328310030710e15c3b865b006070a4c5c21325e02a03be310700df5c83c061c4b9c1b826382a060c50dc0a2b7380c0360c5d8fb896400303f686cd39fa548060436171c00517280302b8550e215b7902a02a8808e1a036d82a02721c09c3366c00c01fccd47eb2e4a00c066acd07db2a428060668ccc82b28370030666cc5993113700606621702eb0f46803018ecac6332e528031656ca45eb2a428061652c4879328370031624c4074b1137006162012c2930f6e803113aad04e330650030182c9d96b2c5b803064ec9193325528060648c3991b224e803061cc2d86b0c4e8030616c21853093300c0610815033072b00c0152ac5979587e02a036ac7590b2040003063ac698e31b468030634c198cb1860003060cc0d82b046080f0606bf9813017e00305fc8597eafc6180605ce758eaaf94f00603249b4c8a8c590060422a0c1f2856180605062604d2827e003056ec5d8fb1e79006062ec558b16e54003062a8a98a230590030454251802285203c0128bed7f93e8e00c05f67cd7d1377b00c05c6be170af78900605ecbd57a2f3640060516a2944a8874006050e91933286990060328a05421117b00c05022514010a8e00c055c17189aac72803042a408819ef5203c0204ba8f22f24d00f05d4ba4ecae88900305ceb9972ae44f0030598b6d6d2d97800305b0b5d6b2d56427c04fe9f93ea7c7427c04f69e93ca788800304de9b52026e5900304da924c726c8900304923f8c22484d00f01fc8487ea475203c03d8ba8f59ea6401e05d4bc5782ef4380c05c6b8970ae08900605beb796eadc5380605a8b4d692d13a00c05a0b3d672cd4081e04ee9d93aa745081e04e69c938a704c00c04d69a934a685180604ce9193326599006048c90d22a444600c048665d2119c6401e03aeb9972aee4f0030598b2d652c97b8030590b1d632c5780030578aed5d2b96202404c898d312614c01e04c097d2f25d7182404b095d2b2558800304a894d292518b803048263d2023f5900301c2778ee9dc6a80903a0bb5762eb570030588b0d612c14884e0580afd5f2bd6c80604b896d2d2597280304a093d2724a7c803049a93125a4a5e04e047c62d1ea3c5f80301a42cc5929c340060166a98592a72880c054c8ec592a53d00c04766f85923a3d00c020cadcd92b84b003056e5c0d7ab65a806019aa90662a85a8030548a8551aa25880605428e55029f6100604726e51c23761006025cad096ab55982a05683b477ab35600301daab9578eb5b006055c17156aac5a8030434a694f29d2d8060534a5d4ca985c009052e8d94b13a7b806046c6b11a91a7b80602b4ac5591585b02a0562aad581556382a05563546d2aa4f02a01aa3486a2a94100601a48150329c34006040a4e54d93e2c80902724d94a9376c00c0250a4d4a1475e02a0526a39492915b006051c419468f43c006025c3c096a906382a028637947a1e7380c010a89c420835b82a044e02440a266d024225c88d12a245982a0446025110aa6b02422b4299108a75b02a02568bc952346982a045e4b843a2e6382a025c87096a206382a0438488950896982a02441fc43886680a802328b519a326a80c045a50d1622b7380c02861e50fa1e7380c02c88a918a306c003045425114a287b80c01281cd0e8927b80c016218030a0e2e00600c086c2fa0c5480604361702e8516580300b886884a094680304348610ca075a00304308590b9f86a006042c854829f652003042a850819ef5203c0428400809ed65803020084c7f9a46580304268487e9a25d83c04248447d99a520030422840309986a00604201782f97e6a003017c83c5e96d45803141e1582ba0e4d00310ac82c2aa0c54806141612c290516e8061096820252096e80314107e42aa075a00313f27dc0f9f86a00313ee7c0791f65200313e07b8749ef5200f13dc328731ed6580c119468c649a46580c134666c631a25d80f13366645e99a5200313325fc2b9986a00312fe14c2a97e6a00311222390688f76006011c700e320a5c806037c815031bd2b00c040a7d50213e6a00303ea7ccfa1377b00c03e67b0f91f17b00f03d87a4f59ea7081e03d2684f41e77300c0342678d019f7300c033c65cce99c7181e032e650cb1957780f03285f4c99117b00c02fa138be10a72006008a5e82217b5c82402f4024209795500322c2808e1a036d82a04046e4dda015b0060366798829b12e00603cc408819e56380c020476cf21e34f80903b6768ec9d85f00303ae758ea9d44f006032463cc899059006031e614c718d5f003030a3f8c21834f80900705d8bc1776400302ec024ba94b6500322a07fd0015e7d87e03fe7f4ff1587407e03fa7ecd59fc4900303f6788d39fa5480603c477cf09e07181803be778ee9dc6a80903a6748e89cd6700303a073ce71cd57003031862cc5189520030310608c3986770030304304c09806a809011c494ba1735c803010a728e61cb7582a039471ce49c86c07e038e700e31c56302a03806f8269bf3e00c037c2cc591bd2880c01666d4591b634006036a5c8591b44001e02e4348591714001e02c2548909535b02a0256488e21297902a02446f0e19c27f02a03786e4dd9ba6900603726ccdc1b75880603666c0d91b13100303605c0d786e5a80602e0334b796e5a80600ec6b8e093a8f006035c6b0d691a7b80603586a0d59aa5c0090350178d39a62d8060226430d49116c00c0218138d290a2c80901f82c47d96d458030172244b609f42806013a5a84e16b6502a02d45844515b7882a02c24b8439605b02a02a84b8439605982a025c5709695d5982a02b85509515b5982a02a8548909535702a02a40248f1514b803215255cb11587e02a02a0568af95e5b02a02b455cac9585b02a02ae540ab1555b02a02a0534a794e5b02a029a024a614b4d0032250214a41475b82a010a4c4999325b82a02624a09812f5b82a0250494939265902a024a024921234b00321104b8439466402a02444b84394a6402a025c4ac969496402a02444b8439466402a025c4ac9692c6402a0256488951296982a024447c909206402a023e0248f11d5500920ec4709d8748980302384648d9688980300ec50ca29447800c02864f4a11417800c027a1d88c13c6a80c00ec4709d93a8980602384648d91a8980602321d88c1176a80c00ec4388810f6a806021c024868334b80620e059c379696d00302ce590b31656d00302c8430891636c00c0218250a010a8680c01284e49f93e8680c02724d89c1376c00c026c4589a9346e00c022c44c8a9146e00c0226430891116c00c02180bc8590a3300600b8284848a246803014241c840f837006020e4187d8f437003020c410828f12f8060208408818e84a00c0204400808e53c00c02003f87f8c83c00c01fc3f07e8c54700c01f83e87d8bc4580601f4024128ba2e00620963e4250a26e80311f23d42a8f83700611ea3cc5e8f43700311e63a8790f12f80611d439c748e84a00311ce328730e55500c119431c648c85500c118e2f8630c552803117c2ec5e8bc4580611760240e0ba36806313a3c04e0f74e80301e03b4778ee4e80301da390760eb4c80601c8384718e25b80301c2310700df3c03c0188304618c23c03c01822e4600bf4f80301722d85c0b743006016c0245a8b44b03c21303787b0966080f01bc36c6e8dc6000301b63546d0d94680301aa3486a0d34000301a42cc590d13400601661145904c2880c013a2b0570ad650030158024558aa5f02420e635c6c0715900301ae3406b06e5400301a0334678ce64003019a2c4660cb5a80301620e01f0b03300600702a44d0af7e0030152298540a77e003014c024528a46e82420b8284518a27280301422445009f4280601222384808f76006011c2144688c5c82a010a208420835c02a010402440880830b4208a2742209e3300c013a22c4e09b5b0030116220450897880301101fc438866801800fe1f03f07d6c00300f80243d87a7b81220702604d0995500301301e44b8966080f00f21d83c0776780c00ec1b43a8747680300da1a83606b6d80600d4024348685b00c20642504a8306100c01281cc498924c03c00e61c0390716c00300e019c3786e6d00300ce190330655780600c8024318626b00f207e1803083d2e00600c01782f8544b00600bc1702e8514680300b81682d8494980300b40242c8464480320401600f81e3680310b01582b83d4d00310ac14c2a8542a00610a612c290516e8031096120250496e8031090024238464480630761401d0394d80600a0138278304d803009c1142684c2b00c008a108220435a0240084024208405380320500fc1381e36803007e0e01f03d3300600700d41b83660003006a0241a0336000620340ec0c83c4e00300760c81d0393c80600640bc1883045003005e0241702d3984e20280b0158114e00340540a0148234e00300500981381e36803004c0241281b2e0032014080120233900610400740f81e36803103a0240e01b368033028088108114c803403405c0c8184e003002e0240b01543006202804c090114c8034020024078074e048201c0340600b338035014024040073d048300c008028044d0096006008008002e003700000000000000000 else 0x720c2d86c14650030716f4a0995e7e02a01a0e7467c167900600b8e560ab967280307204b9c1b8e5982a025c5a89695d5b02a05a1049dbc117d003081d035a740cb780308169d9a1c0a8d003081298e044078d00305428e5504105b00604726e51c4065b00607e90160795e6b02a080a7f6021586b02a00b900c51a09728030806fe54f3fa5480607ec571f2bf56d82a02b8551f195b7902a00b900c84a096580308070090cbfa548060804f3d0bbdc2e006079e79882bce3400303cc40881bd84700c0096ff8252096e80617fcf742abfa5480617baf6c0fbdc4d00317b6f64793ce3400317b239c74bd847003109ca9826aa72b00c07d8f31f5bfd5c8060798f1ded3ca76006078ef5de33c54280607ae385eb3d54f80301fcff07ec016380c07f8a907d8bc2e0060542fd9f7bf75b00607ec5a9f2bf56d82a0) (Nat.mul 68 (Nat.mod i 470)))
def cut (r:Nat):Nat:=(r >>>15) &&& 511
def per (r:Nat):Nat:=(r >>>3) &&& 4095
def wrap (h p t:Nat):Nat:=if t< h then t else h+(t-h)%p
def oneUnit (i:Nat):Nat:=Nat.add 17 (Nat.shiftLeft (atoms i) 14)
def canonIndex (i:Nat) (f:Nat->Nat):Nat:=
 match i*1 with
 | 0 => f 0
 | j+1 => f (j+1)
def jSeq (f:Nat->Nat) (j n:Nat):Nat:=
 let w:=Nat.land (ABit.lowMask (Nat.mul 12 n)) (Nat.shiftRight bag (Nat.mul 12 j))
 Nat.rec (motive:=fun _ => Nat) 0 (fun k x =>
  let i:=Nat.land 4095 (Nat.shiftRight w (Nat.mul 12 k))
  joinWord x (canonIndex i f)) n
def grammarFast:Nat->Nat->Nat:=
 Nat.rec (motive:=fun _ => Nat->Nat) oneUnit fun _ prev i =>
  if i<1059 then oneUnit i else
   let j:=locate i
   jSeq prev (Nat.shiftRight j 7) (Nat.land j 127)
def decode (i:Nat):Nat:=
 let j:=Nat.shiftRight (headers i) 6
 let q:=Nat.shiftRight (headers (i+1)) 6
 jSeq (grammarFast 15) (Nat.add j 12735) (Nat.sub q j)
def extendLane (r i:Nat):Nat:=
 let z:=canonIndex i decode
 let len:=Nat.land z 16383
 let stride:=Nat.mul 102 (Nat.land (headers i) 63)
 let s:=Nat.shiftRight z 14
 let first:=Nat.sub len stride
 let tail:=Nat.shiftRight s first
 if tail=0 then s else
  let total:=Nat.mul 17 (Nat.add (cut r) (per r))
  let extra:=Nat.div (Nat.sub total first) stride
  let times:=Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul stride extra)) 1)
   (Nat.sub (Nat.shiftLeft 1 stride) 1)
  Nat.add s (Nat.shiftLeft (Nat.mul tail times) len)
def part (r i k:Nat):Nat:=
 Nat.land 131071 (Nat.shiftRight (extendLane r (Nat.land 2047 (Nat.shiftRight r i))) k)
def spread18 (n:Nat):Nat:=
 (n*0x100008000400020001000080004000200010000800040002000100008000400020001) &&& 0x1000040001000040001000040001000040001000040001000040001000040001000040001
def spread19 (n:Nat):Nat:=
 (n*0x1000040001000040001000040001000040001000040001000040001000040001000040001) &&& 0x10000200004000080001000020000400008000100002000040000800010000200004000080001
def scatter (g a b c d:Nat):Nat:=
 let init:=(b <<< (if g%2=1 then 306 else 270)) |||
  (spread18 c <<< (if g%4<2 then 1 else 0))
 if g<4 then init ||| a ||| (spread18 d <<<16)
 else init ||| (spread19 (a &&& 65535) <<<1) ||| ((a &&& 65536) <<<21) |||
  spread19 (d &&& 32767) ||| (spread18 (d &&& 98304) <<<14)
def middle (m:Nat):Nat:=
 let rows:=(m <<<18) &&& m &&& (m >>>18)
 (rows <<<1) &&& rows &&& (rows >>>1)
def mask (r:Nat):Nat:=masks (r &&& 7)
def drive (r t:Nat):Nat:=
 let k:=Nat.mul 17 (wrap (cut r) (per r) t)
 (mask r ^^^ middle (mask r)) &&&
  scatter (r &&& 7) (part r 24 k) (part r 35 k) (part r 46 k) (part r 57 k)
def record (id:Nat):Nat:=records (translate id)
def periodic (r:Nat):Bool:=
 ABit.repeats (mask r) (drive r) (cut r) (per r)
def state (r t:Nat):Nat:=ABit.frame (mask r) (drive r) (t+2)
def atCell (id t row col:Nat):Bool:=
 (state (record id) t).testBit (18*row+col)
def point (id:Nat) (g row col:Int):Bool:=
 if g<0 then decide (g%2=0) else atCell id g.toNat row.toNat col.toNat
lemma drive_periodic (r t:Nat) (ht:cut r<= t):
  drive r (t+per r)=drive r t:=by
 have h:wrap (cut r) (per r) (t+per r)=wrap (cut r) (per r) t:=by
  unfold wrap
  rw [if_neg (by omega),if_neg (by omega),
   show t+per r-cut r=t-cut r+per r by omega,Nat.add_mod_right]
 simp only [drive,h]
lemma state_periodic {r:Nat} (ok:periodic r=true) (t:Nat)
  (ht:cut r<= t+2):state r (t+per r)=state r t:=by
 unfold state
 rw [show t+per r+2=t+2+per r by omega]
 exact ABit.frame_periodic ok (drive_periodic r) _ ht
end ACmp
namespace ABr
open Front137
inductive SigE where
 | point (id:Nat) (r c lag:Int)
 | low (i d lag:Int)
 | bg (phase:Int)
 | right (lag phase:Int)
 | cap (h i lag:Int)
 deriving DecidableEq
def SigE.get (s:SigE) (t:Int):Bool:=
 match s with
 | .point id r c lag => ACmp.point id (t-lag) r c
 | .low i d lag => ABr.low P (t-lag) i d
 | .bg phase => B (t+phase)
 | .right lag phase => if t< lag then B t else B (t+phase)
 | .cap h i lag => Q (t-lag) i (-h)
def EStencil (s:Int->Int->SigE) (t:Int):Prop:=
 stn (fun z r c => (s r c).get z) t 0 0
end ABr
namespace ADfa
structure Dfa137 (α:Type) where
 start:α
 next:α->Int->Int->α
def Ins (k:Nat) (h i:Int):Prop:=
 0<= h/\h<2^k/\0<= i/\i<2^k
instance (k:Nat) (h i:Int):Decidable (Ins k h i):=by
 unfold Ins
 infer_instance
def Bit (h:Int):Prop:=0<= h/\h<=1
def Off (h:Int):Prop:= -1<= h/\h<=1
lemma bit2 (a:Int):Bit (a%2):=by unfold Bit;omega
lemma halfOff {a u:Int} (ha:Bit a) (hu:Off u):Off ((a+u)/2):=by
 unfold Bit at ha
 unfold Off at *
 omega
lemma halfBit {a u:Int} (ha:Bit a) (hu:Bit u):Bit ((a+u)/2):=by
 unfold Bit at *
 omega
lemma splitInside (k:Nat) (h i:Int):
  Ins (k+1) h i↔Ins k (h/2) (i/2):=by
 unfold Ins
 rw [Int.pow_succ]
 omega
namespace Dfa137
variable {α β:Type} (m:Dfa137 α)
def read:Nat->Int->Int->α
 | 0,_,_ => m.start
 | k+1,h,i => m.next (read k (h/2) (i/2)) (h%2) (i%2)
def at? (k:Nat) (h i:Int):Option α:=
 if Ins k h i then some (m.read k h i) else none
lemma read_add (k:Nat) (h i a b:Int):
  m.read (k+1) (2*h+a) (2*i+b) =
   m.next (m.read k (h+a/2) (i+b/2)) (a%2) (b%2):=by
 rw [read,show (2*h+a)/2=h+a/2 by omega,show (2*i+b)/2=i+b/2 by omega,
  show (2*h+a)%2=a%2 by omega,show (2*i+b)%2=b%2 by omega]
lemma at_add (k:Nat) (h i a b:Int):
  m.at? (k+1) (2*h+a) (2*i+b) =
   (m.at? k (h+a/2) (i+b/2)).map (fun q => m.next q (a%2) (b%2)):=by
 unfold at?
 simp only [splitInside,show (2*h+a)/2=h+a/2 by omega,show (2*i+b)/2=i+b/2 by omega,
  read_add]
 split<;>rfl
def Shows (k:Nat) (h i:Int) (t:Int->Int->Option α):=
 ∀ u v,Off u->Off v->m.at? k (h+u) (i+v)=t u v
lemma windows (P:β->Prop) (tab:β->Int->Int->Option α)
  (base:∃ q,P q /\ ∀ u v,Off u->Off v->m.at? 0 u v=tab q u v)
  (step:∀ q,P q->∀ a b,Bit a->Bit b->∃ r,P r /\ ∀ u v,Off u->Off v ->
   (tab q ((a+u)/2) ((b+v)/2)).map
    (fun z => m.next z ((a+u)%2) ((b+v)%2))=tab r u v)
  (k:Nat) (h i:Int) (hin:Ins k h i):
  ∃ q,P q/\m.Shows k h i (tab q):=by
 induction k generalizing h i with
 | zero =>
  obtain ⟨q,hq,hb⟩:=base
  simp only [Ins,Int.pow_zero] at hin
  obtain rfl:h=0:=by omega
  obtain rfl:i=0:=by omega
  refine ⟨q,hq,?_⟩
  simpa only [Shows,Int.zero_add] using hb
 | succ k ih =>
  obtain ⟨q,hq,hb⟩:=ih (h/2) (i/2) ((splitInside _ _ _).mp hin)
  obtain ⟨r,hr,he⟩:=step q hq (h%2) (i%2) (bit2 h) (bit2 i)
  refine ⟨r,hr,?_⟩
  intro u v hu hv
  rw [show h+u=2*(h/2)+(h%2+u) by omega,show i+v=2*(i/2)+(i%2+v) by omega,
   at_add,hb _ _ (halfOff (bit2 h) hu) (halfOff (bit2 i) hv)]
  exact he _ _ hu hv
lemma square (P:β->Prop) (tab:β->Int->Int->α) (edge:β->Bool × Bool)
  (base:∃ q,P q/\edge q=(true,true) /\ ∀ u v,Bit u->Bit v->m.start=tab q u v)
  (step:∀ q,P q->∀ a b,Bit a->Bit b->∃ r,P r /\
    edge r=((edge q).1&&decide (a=1),(edge q).2&&decide (b=1)) /\
    ∀ u v,Bit u->Bit v->m.next (tab q ((a+u)/2) ((b+v)/2))
      ((a+u)%2) ((b+v)%2)=tab r u v)
  (k:Nat) (h i:Int) (hin:Ins k h i):
  ∃ q,P q/\edge q=(decide (h+1=2^k),decide (i+1=2^k)) /\
   ∀ u v,Bit u->Bit v->m.read k (h+u) (i+v)=tab q u v:=by
 induction k generalizing h i with
 | zero =>
  obtain ⟨q,hq,hed,hb⟩:=base
  simp only [Ins,Int.pow_zero] at hin
  obtain rfl:h=0:=by omega
  obtain rfl:i=0:=by omega
  exact ⟨q,hq,hed,hb⟩
 | succ k ih =>
  obtain ⟨q,hq,hed,hb⟩:=ih (h/2) (i/2) ((splitInside _ _ _).mp hin)
  obtain ⟨r,hr,hd,he⟩:=step q hq (h%2) (i%2) (bit2 h) (bit2 i)
  refine ⟨r,hr,?_,?_⟩
  · have edge_eq (s:Int):
        (decide (s/2+1=2^k)&&decide (s%2=1))=decide (s+1=2^(k+1)):=by
      rw [Int.pow_succ]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      omega
    rw [hd,hed]
    exact Prod.ext (edge_eq _) (edge_eq _)
  · intro u v hu hv
    rw [show h+u=2*(h/2)+(h%2+u) by omega,show i+v=2*(i/2)+(i%2+v) by omega,
        read_add,hb _ _ (halfBit (bit2 h) hu) (halfBit (bit2 i) hv)]
    exact he _ _ hu hv
end Dfa137
end ADfa
namespace ADfa
def trans:Nat:=0x369b26c1f3ba20f1728c178bc5e2f166b2360e94304181a1430f87278b69b86c31305285bfa14fb8496211077d0c1f2d9834160903360e8d90280c01fefe7e8d86afc7db85f430340c1f2d9160ac58bc5e2f178bc5e2f178bc5e3e17ebc5e2f178bc7bbd988bc5e2f178bc7aaf178bc5e2f178bc5e2f1e8f3393c9e2f077adddcdb733954ced763add46c74ba1ce497339458d142884d03130161c8e3713849ee06fb79ba3326371b6da6cb61ae3a6b355a82c69b4914890a0b9a2d013a90c2cf673119acc658a5625b4622d94c95e2f190c74421cb08c6331588bc5e2f178c3613050ec05faf178bc5e2f17cbd41a0578bc5e2f178bc5d90974b95c2dd6c735aad166b25329496b1582bc582b1d2b95aac55a5554a95429d4ca5158d46830178e8d031181a0622d160ac4ea41428d442150a813e9e2d968b2582b88c444e4ea70389b4d2653052289409e4e0f0752e7c4b25528934624922874823c30160a8c4ec8e4696d188b4522510871d9acd83a43215088341205007f3f0d86a7d3e1ecf4793c1dc6268189d8ea74399c8582b389c0de182b9b87033190c46230340c4ce3a360e8da6c358d86a6a1b1a46231180c460681899c582b33194c82c1598cc41213094be29309804c252f840405e2e970b65a2c960ae560d954a85329144a04f27134664c259289248238e08c2b229108642208cc80271f8f87a3c1d8e872201c0dc6c351a0586632188c05e2e158b4582b150a4502713094482311084401f050783a1c0d86832180b8582a0d0a04c2408088401e0607034180b050240c08038180a04018080200
namespace Pck
def every (f:Nat->Bool):Nat->Nat->Bool
 | 0,l => f l
 | d+1,l => every f d (l*2)&&every f d (l*2+1)
lemma all_true {f:Nat->Bool} {d:Nat} {l:Nat} (hf:every f d l=true)
  (i:Nat) (h:i/2^d=l):f i=true:=by
 induction d generalizing l with
 | zero =>
  simp only [Nat.pow_zero,Nat.div_one] at h
  subst l
  exact hf
 | succ d ih =>
  rw [every,Bool.and_eq_true] at hf
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at h
  rcases show i/2^d=l*2\/i/2^d=l*2+1 by omega with he|he
  · exact ih hf.1 he
  · exact ih hf.2 he
def allLt (d n:Nat) (f:Nat->Bool):=
 every (fun i => decide (n<= i)||f i) d 0
lemma lt_ok {d n:Nat} {f:Nat->Bool}
  (hn:n<=2^d) (hf:allLt d n f=true) {i:Nat} (hi:i< n):f i=true:=by
 have hh:=all_true hf i (Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hi hn))
 simpa only [show decide (n<= i)=false from decide_eq_false (by omega),Bool.false_or] using hh
lemma every_of_forall {g:Nat->Bool} : ∀ (d l:Nat),
    (∀ i, l*2^d <= i -> i < (l+1)*2^d -> g i=true) -> every g d l=true := by
  intro d
  induction d with
  | zero =>
      intro l h
      simp only [every, Nat.pow_zero, Nat.mul_one]
      exact h l (by omega) (by omega)
  | succ d ih =>
      intro l h
      simp only [every, Bool.and_eq_true]
      constructor
      · apply ih (l*2)
        intro i hi1 hi2
        apply h i
        · rw [Nat.pow_succ]; nlinarith
        · rw [Nat.pow_succ]; nlinarith
      · apply ih (l*2+1)
        intro i hi1 hi2
        apply h i
        · rw [Nat.pow_succ]; nlinarith
        · rw [Nat.pow_succ]; nlinarith

lemma allLt_of_forall {d n:Nat} {f:Nat->Bool}
    (hn:n<=2^d) (h:∀ i, i<n -> f i=true) : allLt d n f=true := by
  apply every_of_forall d 0
  intro i hi1 hi2
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.pow_zero] at hi2
  by_cases hin : i < n
  · simp [h i hin]
  · have : n <= i := Nat.le_of_not_lt hin
    simp [this]

def pairs (f:Nat->Nat->Bool):=
 f 0 0&&f 0 1&&f 1 0&&f 1 1
def nine (f:Nat->Nat->Bool):=
 f 0 0&&f 0 1&&f 0 2&&f 1 0&&f 1 1&&f 1 2&&f 2 0&&f 2 1&&f 2 2
lemma pair_ok {f:Nat->Nat->Bool} (hf:pairs f=true)
  {a b:Int} (ha:Bit a) (hb:Bit b):f a.toNat b.toNat=true:=by
 simp only [pairs,Bool.and_eq_true] at hf
 unfold Bit at ha hb
 rcases (show a=0\/a=1 by omega) with rfl|rfl <;>
  rcases (show b=0\/b=1 by omega) with rfl|rfl<;>simp_all
lemma nine_ok {f:Nat->Nat->Bool} (hf:nine f=true)
  {u v:Int} (hu:Off u) (hv:Off v):f (u+1).toNat (v+1).toNat=true:=by
 simp only [nine,Bool.and_eq_true] at hf
 unfold Off at hu hv
 rcases (show (u+1).toNat=0\/(u+1).toNat=1\/(u+1).toNat=2 by omega) with h|h|h <;>
  rcases (show (v+1).toNat=0\/(v+1).toNat=1\/(v+1).toNat=2 by omega) with w|w|w <;>
  simp only [h,w]<;>grind
def ten (z i:Nat):=Nat.land (Nat.shiftRight z (Nat.mul 10 i)) 1023
def actions:Nat:=0x72dca7716e5f57c5c6065ed7a8156e5e1775c6065d9758156e1344c80d9a811d4239cd7b4c978d333b426345908099463d8e2c0af748a73117e2dd725f58b5c593629897fc98735cc7f9dd72d7a7716e3dd1b5b5122c18f8018a6398d6248c630922388d755d4239cd805ee731e464dff6358c265fe24c92541a6511fd691a34bdfc6894d7ed417e9b14bdbe4a528489f949cb17e0a928826281e77c5f4745d0761f773dce7d8bf2d4b419de2151da1344c119234a5d1489df741cf7cdf27388d264987d5f4745d0761d773dce758912348c77df375dd67c899244933b426345e77c5f0745e67bdee795e47b46878c5537820345e77b1eb745e67a9e9795e47a05e78c55311e22ddda785e0765d877dde75dd6775dc245d55b9db751d32c16b749844a5d1489c9741cf721c77388d22087735cc719c572dca7116e469c3444717087a1c06f705675795d6d5b46b1bf701b14bdbe6c1af6f5a8588335582d541a6511b96f12f4bd2f6edba4bdb86894d6dd41549b656dad6d5b46b1ab6cd2f4bd2f6c9b14bdaa6c1af6a5a86b94b69d58541a6511a16952f4bd2f691a34bda06894d67d414bd2f4bd2f679374bd2e2b84c66d9a2c19d665986712a65d9660cf82ccb23dd1b36d1228826281906559463d8e64d926358c6451e45d16328682f5885f58b5c5876298961887238b5264982d0b3605802c8b1334a92c16b2a1846147e3f073244c12308e300bf2d4b460d822ccb22618124891600cd304c01f4815fc771b46c0e9741ac6a5cc5719d7e151725f57c5c5705ed7a5bd6e3dcf65b4da18c620e974184605cc5717579151725e1775c5705d9755bd6e3a0e75b4da10d6c0f48d2c16b495615a9695815f5a1675795d598f4570d85496556d5a5914b565583bd6334d57588505582d47555455143dcf644cda551535214754951519455414f511435394d509415314b5013f529494f93d4410f2651f4386a478571a4c9159333213c2ed324ed3a4c5304e52f4bd2f4e1374bd2e4d9354b52c4d0c54acb824d172388d45915231104512a43d262c0af495242b84c299234a5284892149cb1480a947d1e45d164751c455143dd1b44d124691944471460a31c0a14410f2210d4386a430571fd0b1d0fb1003f0e89c2388d264982308e25c99429094210724c922388d41841429092649824c9242107418412308e408862348c215052388d410872388d221032308e40901201001d8fd3fc7e3f0731fcfe1d0fb27cfa274dd3e4f8370b23dcf636cda3d4f4364d83ccf235cd63c4f0354d43bcee34cd23b4263441b09424340cf3b0eb274dd3a8e9370b23a0e736cda398e5364d8390e335cd6388e1354d4380df34cd2378203441b07c1e340cf338cd304c0330cb2fcbe328c92f4bc320c72ecba318c52e4b8310662dc5330cc22d88a238b5220872d0b32b0ab2c8b12a8a92c0af2a0a72b84c298452b4952408f1f4a51c871290a31c0a1288262801b1b43f0e89c0f83d26c9a2348c2609722c8a2589527c9e2743e10c940f48d244932308e248912348c2408f22c8a2709b250912689824c9225c99244932609724891258952408f0f83d0e0892388d220872308e210862348c2148422c8a20c820c8810b0772007a1d8751fc7e1d0731f47c1c8711ec7a1c06f1e4781b8111b46c0e8591ac6a160571a4681585519c6615053194641485118c620e859184601605717c5e158551745c1505316c5a148510d0500b82d13c4e120471344c1184512c3a1104312849108411003f0e8390f83d0e0370f03b0d8350d0330b82d0c8310b02b0c02f0a829060280501d09c260701b094240681908c220501d084200701b07c1e06819060170501305815048110400f008090380d020070100c0080902c0a02007008020080201805008010100300801
def target (q a b:Nat):=Nat.add (Nat.add (Nat.mul 4 q) (Nat.mul 2 a)) b
def step (m q a b:Nat):=ten actions (target (Nat.land (Nat.shiftRight m (Nat.mul 9 q)) 511) a b)
def machine (m:Nat):Dfa137 Nat where
 start:=0
 next q a b:=step m q a.toNat b.toNat
def directory:Nat:=0x412822de49640c815025bbb751fe3f47d2784ec9d4f72704dedcdb88d91ae784ef13826c4d4fd0fa1f100cfcb6f35249cd33e07bc9d4f7b6d6d6784efb696ce6d4d9b6547c6c51d85b0b2d2d8a528a4ec4db1a756c29c537510a1ed7a85b5d6b698d307b89669425749c936d65aba0ceb242afd744e861eb9fb556a6d45a785b69ad2d8a6f863ac4d882796909d3c42704ded1da24768e84d5964736851bd7eaa1682a58d73067a2cfd8625049c9359eb3b60ec1581b395b6b656bb37669ddd5da0ceb2cad94b33662b2563b2e9c067a6e13826c4d596600bfecad94b2764ac8d90b1f63ac6d8c5e8bcec5d8a31e63ac4d88412822c3d8640c81502585b0960ec15811022003fd800fb5fd00d7eafb5f2bdd7a59cb36bcd78aef5dabad74ae75caad559ae35c2a8d6fadd5b6b656bad55a6b4567acd596b2563ac5546b0d4caa153aa58d7a9a704678d83e15809d3c4abf579ddd5dab956ead55976b561d9bb2aaf55aaad4f735551cc0c0aa754aa8d50a9f52aa754da9952ea50d6a926d45a9b4a9151ea3545558aaea2543a85506a053fa7d4f68bd162ba5729e53ba754e69c537a025429b14ea4347c6c51da6b4d222c44a674ca98d30a5f4ba8e52da594ae955298d91ae94257a4f49a92d248cd19691d221ad46ce08dca3544469d218914828fd1ea3b4728dd1aa334628bd16a2b45243c86a2744a88c48a210ed8b43aa1f43a86d0ca1742a0ebf9a12fc6843efa0ed15a2b45a0ceb17f2fda0ae856039f5754115c2b76f86394950351940945289a025428014e9ff3f9322634768e84d4fd4728e11bcfc9f73ea7ccf878d2949d4f73dc7b67b4f59e93ce794f1940c7e784ef9dd3b6764eb9d53a6744e79cd396724e39c5386704df9bd376394719b936e6d4d99b135e66cc198335a5fcbd98b30e604be9843706c0d73067a24bc969ab35249cd39a5346684cf99d336664c49971ad2c2578cd196654c999131e634c59892fe61cc29833025fcbd97c360668d697a3346e0d39783098b3159772e9592b14768e9813019732e25bcb696b2d1a2cb368ad15a04b268ad15f63eb9632c257cae95b2b255caa9532a253ca678d295f13e194928e514a1940c7deda5793ee2dc53893a874d8749e3a073e4ec9c39071e4dc9a1762ea4cc9830660a4bc9692b25249c9292324247c8e91b23245c8a91322243c86600bfe42afd1bf2106d0d82784edf13e12584ae41c8225049c934819011fe3f47d8f91ee3d4798f11de3b4758e91ce394718e11be3746d8d91adeda578d51a6344678cd196324638c51863045f8bd1762e45b8b51662c4578acc658c3178aabfdd5afd87cb05d02bf707151c09908a714a28c5089f13a26c4c89712a24c4888f11a22c4459cb3621acb8851062043f87cb061eabf8790ed8b43a8730e21bc366290d5893118690cd884328630c217c2e85b0b215af18550a614427528a4d7841982b05209c265009fe12c2484708a10c2083f07a0ec1c5e906d792f1834a4d78419520a3e0c4175390594d29982b05209c12528a4cc6c112ab040a995281ea1e0728581b03205c0a8130213b407508a0e0340580900e01401800ffdff3fd7f8fedfd3f97f0fddfb3f57e8d15a2b457e6d15a2b457e4fc5f83ef7dcd15a2b457dad15f63eb68ad15f534d68ad15a23e968ad15f43e77ccf95e53c97c8f8df13e17c0f7def3dd7b8965eda577b4f65ec3d749c935eb3d51a6e4c678d8724e3dc6b8c7a8f4caf95e7a4f45e83cf79cf35c5b80798f2de53c9790f1cf91f178cf149d3c43dc7b5e1bc2782f01dfbbe77aef1ddbba772ee1dbbb676aed1d9bb2762ec1d7bae75aeb1d5afd754ea5d43a774ce95d23a3744e85d039f73ce75ce39b734e65cc0c072ee59cab941aae286e0d3712df9c9b92722e41c7b8e1b0e346b0d5718e2dc538916ee21878eb70ee19c2b84706e09c0990700dfdbf37d6f8638c698c43a871bdb7a6f2de1bbb766eadd1b9b724128219dae9674ce5b8b373f8799733700c4185b7b6e6dadb1b5b6a1d43a5b4b0d6d0d9da2b666cad91b1b626c2d81a2b5f6bcd75ae35b432861ad3596b0d5dab3556a8d4da935168ad15a2b4568ad15a834f68ad15a734d698d2da2b4a692d21a3b4668ad15a2343684d05a033f41a8319f33d412cf19dae9674ce59c33766c8b51622b66ab9d732e5668ccd99331660cbd9732d658cad95329650c9d9326364ac9191b226429752e25b640c7d2c25763c9552a25363a9245aa4815e6bd8e31b634c658c3171863098b315628c4d893113a073d881cd1a6348678ce16e6d5878eb3a874d8730d618394720e319a330698d25d0b9cbeb0b614c258430760cc158230313826d81301600bfd7f2fd5f8bed7d2f95f0bdd7b2f55e8bcd792f131e639782ef316629772ed30e619762eb306609752e95d0b9d732e514828d722e32408a88f2e25c2b816fade5bab716dada5b2b616bad61022016aad45a6b4968a6f5a0b3d3426759cb35662cb594b25642c758cb15622c3584b05602bf3829d06c0d74e69c067a6e57caf55e2bb574ae55c2b74dead936ab5568acd592b1560abd572ad558aad552a9550a9d532a5548a8d512a12ba5715029f2b25614f29d538a6d4d299530a5d4b295528a4d49291520a3d4728d518a2d45289510a1d43285508a0d412815009fd3f27d4f89ed3d2794f09dd3b2754d89813a2734e49c53826f4dc9b46b26c1869ac608c04d49a5342674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949245aa4848e91922a4448690920a4047e8f91ea3c4768e84d0994728e11ba002604bd1b2352584ad1a2334648c51822f45c8b51622b2408a914a2811c23513a2644a89111a224428810fa1e43a8710da1a4328610ba1642a85109a1242284107a0e41a83105a0a4128210398040c8150220340448c911210fa1f100a000da1b0359ff0d21a0ff1fd3f8798be9e520e7ec829fa3f27e0fb9b81bc7d86e9c03ea6f8de9bc3e87ccf91f13e07bc9d1393dc7b4f61eb3d47a48790e3067a0c09803ce798be9e53c878cf11e12307807c0f715e6bc569df3586acef1dd1be3746d0d81a8358699c13823706c0d71a6704678d81b834c6b8cf1b06ec6b1c23726e0df9be3827006c1bb37a6f0dc9b81ac354e08dc3b876ced1d93b075ceb1d53a874ce91d13a073ce71cd39872ce51c939071ce31c51762e8e21c319a358699c11aa3346e0d319e360668d61ae33c6a8cd1ac708e09c037e6f8de9bc1b06ec6b1ba3726e0db9b616e6d45a9b43666c8d89b015e6bcd71ad3586acd51a935069cd31a534868cd1051342680cf99e33a12c250491306704b0fb336668cc99832e658ca994326648c899031e638c698c316628c498830e618c2984306608c09802fe5f8be97c2f65e8bc9780ea5dc399762ea5d0b99722e25c07096f1dc5b8760eb2da5b0b596a2d25a0b39662ca590b19622c2580af95e2ba570ad95a2b2560ab9562aa550a99522a2540a794e29a530a594a292520a394617e5145e8bc28850ca11412804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c7c11622a450899122224408790e21a430358f52164288490820e418828db1e841070903204404800ff1be3f86d0ce1a2340658ca1fa3f04b0fb1f43e47c0f70da3d8358f51e83cc708de1e43c4780ef1dc3b4760eb1d43a4740e71cc394720e31c4384700df1bc3646e8dc1b63686c8d41b035c6b0d51a8330698d2192320688d019e338668cc196328648c818e318628c4186308608c017e2f85e8bc1762e85c8b816e2d85a8b41662c8588b015e2b8568ac1562a8548a814e298208a514828c510a114027c4f09d13826c4d09913025c4b09512824c490910642401808f11c2344608b1142244408708e2182284410a210418821022003f87e0fa1f03d87a0f21e03b8760ea1d0398720e21c03786e0da1b03586a0d21a0338660ca190208630c41843005f0541781405d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504903c1200e03308e118228440861082084007e0f81e83c03e07c0f81f0280ec0903a0720e01b8360180881002106a0d00e0330640c41802f05c0b41602b0540a41402704c0941202304007c1001f02c0880f82104007c0501503e07c0a81503c0740e01b0340640c01702c02c0a80902804c0901102003c0700d01802c0500901001c0300500800c01001
def child (c q a b:Nat):=Nat.land (Nat.shiftRight directory (Nat.mul 11 (target (ten c q) a b))) 2047
def decode:Nat->Option Nat
 | 0 => none
 | z+1 => some z
def advance (m z a b:Nat):=match z with
 | 0 =>0
 | q+1 => Nat.succ (step m q a b)
def anchors:Nat:=0x3157f2e1731220409e038119b80d9534cd25fd7e2e4b8134b12e1732c5905cd726418f81e0663a057b8ca79134791345bddc4d0bc770b174ca87317b2a0a75ecf85bd6e756025b913809ef75602739cd44d127bdee809ef735e51204709df628c27285e81a1e3155db288a178de2158551352a155db4a9d211d247d9f5491237d5d97e9f97e1f709df27a1d21dcfe7c9f17c9f1749e73f8fd7c5f03f4747c1ef7c5f079de67c1ef799e57bdee795e47b86979056315e32e1db37c21349e8000007b5ec085ed7a1d27b5ec749e734cd278de2349e8789e17a1d2785e0785e0765d878de276dda789e1769d92e4b81352a2e1db4a9d24a9d248dca48dca46dc476dda749d1769d9745d0741cf72089749d1729c9745d0725c8729c9711c3000007b1eb000007adea7b1eb79de679de677dde799e5779dd7adea799e57a9e9795e47a45f79056795e47756f790565bddc15855770b17756f759d55bddc755d4755d4739cd770b1751d32c56c74d85739cd71dc671dc620501751d3735cc74d85731cb6156172cf8735cc719c5731cb7156f719c5405c25254854db754db7571ae521476ddb66ddb66b9ad2a0a73e4f83e11c3711344d12330cb32c692f9892f9892ccb228c27285912bc4d6719b4c1302c59e134b166d9a2c59e6699966999651932a19c09d966719b6599566d9a6559409d9664590659956418f6559463d8e288a15fd7e285915f98c5f98c5c9885c9885ad6a624552c8b16156160cf8645906318b6418f62d8a6288d220856318b6218762d8a61c8863d8e6288d621875a9862a8a9301842a58561183505406c5b06c5b06a9a94c1302c0af5013f6c1af4fd3e6bd4c6c1af6a5a86bd4c6a1596a5a8691a36a15968d4e4c1306799d4c1306752b6799d665986752b66197661976491f4c1304acb16659864d921a17f155731c0755fd7e5fd7e5cd721d4745f97d5f97d5c9711d1805f57c5f57c5c570600785f17b1e0775ecf85f17b5c16f5ecf85bd6e5d5745b5171797a15573000005e979000005e5785e9795cd725e5785c971158554acb1155732c56c2c56c4996249962479565cd725b16b5c9715ad6a5a9695815f5b16b58961585603e0f75ad6a5856058961558f836cda1ac6a000005e177000005dd76000005d8e95e1775c5705dd765c16f5d8e95bd6e3a4e85b8db5c5705a9695c16f5a5685a56857d5e5bd6e5a1675b8db59cf536cda3d5555a1675795d59cf5574d9574d955554551535215c54d665715b5795d3d55555554525481a8ca15d34525483253d3253d2f1335254854d52551535214754d5251d46519454ed3a5215c5495154550515445715b545505495151945521474f53c4f13b4c93151d464f13b4f53c4cd32160574591515d344552b4552b44127441274811f4d0bc4acb14acb149d262c4b04992549d2647d1e499254791d47d1e45d164791d459154cd322c0af4c9312bc4d2bc4d29d244c5301352a4c1304a9291352a491234a92948d22494a7474f829d243e11c474f8455143e11c45113491234711b48d2246d1a4711b44d1246d1a44872448721a86923511214894591544510445102250e2250e2010c455144410f4511343c6b4410f4390d43c6b434584390d43050434581404f44d121ac6a5996556d5a5954c569595314b5653f3c1643515859163561573515852d4a56d5a5414f5695953d4e53d4e50d425653f5394d4fd3e5354c5394d509415354c50540509414e137505404dd364dd364b92d5314b5013f52d4a4fd3e56157528f05013f4d9354fd3e4d4c64d9354b52c4d4c64b0b94b52c2c0af4b0b92bc4d4c1304a5284c12f4a0b24a52848921484aa464a44a0b2484aa4bd2e2c8b14b92d2c4b04892146919205011dcfe405003f8fd4007f3f474200ff1d4fc1d4fc280fb280fb278de3f02d3ecfa0b4783e8f93ecfa378dd3e8f9374b31e0773e4f83e4f82ccdc1dcfe3e0f73e0f7370db3f8fd3dcf63dcf636cda3f4743d8f51d0733d4f43d8f5368d93d4f4364d83d0f3360d73ccf235cd63c8f1358d51c0753c4f01d4fc3c0ef3c4f0354d43c0ef350d33bcee34cd2000003b4ec3b4ec278de278de2749c000003b0eb000003acea3b0eb378dd378dd270cf3acea374b3000003a8e9000003a4e83a8e92ccdc3a4e8370db2ccdc338cd338cd304c0370db334cc334cc300bf000003a0e70000039ce600000398e53a0e736cda39ce6368d9398e5364d8394e4360d736cda330cb368d932cca330cb2fcbe32cca2f8bd364d8328c9360d7324c8328c92f4bc324c82f0bb2d8b5220ad300bf2d4b42d4b42b4ac2fcbe2d0b32f8bd2ccb22d0b32b0ab2ccb22acaa2f4bc2c8b12f0bb2c4b02c8b12a8a92c4b02a4a82b0ab298a52acaa294a4294a41c4a21c4a21a0672a8a9290a32a4a828c27290a3288a128c272841c390e335cd638ce2358d500000384e0388e1354d4384e0350d3380df34cd235cd6320c7358d531cc6320c72ecba31cc62e8b9354d4318c5350d331467318c52e4b8314672e0543481c2809f34cd219ca0344d0310c33400030c00310c32dc8b2ecba2c0af2e8b92bc4d2c0af2a0a72bc4d29c462a0a709c6e29c461b8402e4b81344c2e0541303b288a119ca02841c2809f0703b27c4427c440fc3e2809f2783f214891ec80224882007f1ec801d8752007f1d474220851fc7e214871f87d1fc7e1d0731f87d1cc722348c21484244902308b2400022c002308b2108322c0020c00218851f07b1f07b1c470214841ec7a210831e87920c001e4001ec7a1c06f1e8791bc121dc761b86d1b86d0ec5a1d8751b46c1b46c168591d4741b06b1b06b164581d0731ac6a1ac6a160571cc721a8691a86915c561c8711a4681a468158551c4701a0671a067154541c06f19c6619c66150531bc121986504800194001986514c5219400148000000019063190630ec5a0000018c62000001886118c621685918861164580000018460000001805f18460160571805f15c561685914450144500b849164581404f1404f12448124480a0271605713c4e15c561384d13c4e120471384d11c460000017c5e000001785d17c5e158551785d15454000001745c000001705b0000016c001745c150531705b14c5216c0014800158551344c154541303b150530ec4b1344c118451303b114440ec4b1104314c5212c4a1480012800128001080012c4a10c421204709c4111c4610440104400ec3a0703b060350ec3a0d434060350502f0d4340bc2e118451003f114440fc3e1003f0e8390fc3e0e438110430f83d0f83d0e0370f43c0dc360f0000d8000e8390d0330e4380cc320d0330b82d0cc320b42c0e0370c8310dc360c4300d8000c0000c8310b02b0c4300ac2a0c0000a8000502f040190bc2e06429064290541e0b82d0a4280a4280781d0b42c0a0270a0270741c0b02b09c2609c260701b0ac2a098250a800094000982506c1a09400068000000009023090230541e0541e044100000008c22000000882108c220781d088210741c0000008420000000801f0000007c00084200701b0801f06c1a07c00068000781d040190741c0641806418054140701b0601706c1a05c160680005800060170501305c1604c12058000480005414044100441000c0a050130400f0400f0280904c1203c0e048000380003c0e024080380002000000000140d0140d00c0a000000340c000000300b0000002c000340c028090300b0240802c000200000003000030280900c070240801c06020000180001c0600c02018000080000c0700c0300c0300000000000000500000014040000001000000050000300003000000140400c02010000080000c020000000800000000000000001000000040000001000000040000000
def forceN {α:Type} (f:Nat->α):Nat->α
 | 0 => f 0
 | n+1 => f (n+1)
def origin (t q:Nat):=Nat.land (Nat.shiftRight t (Nat.mul 12 q)) 4095
def collect (s u v:Nat):=
 let y:=Nat.sub (Nat.succ u) (Nat.land (Nat.shiftRight s 1) 1)
 let x:=Nat.sub (Nat.succ v) (Nat.land s 1)
 advance trans (ten anchors (target (Nat.shiftRight s 2) (Nat.shiftRight y 1) (Nat.shiftRight x 1)))
  (Nat.land y 1) (Nat.land x 1)
def slot (t q:Nat):=
 forceN (fun u => forceN fun v =>
  if q=0 then if u=1/\v=1 then 1 else 0
  else collect (origin t q) u v)
def view (t q:Nat) (u v:Int):=decode (slot t q (u+1).toNat (v+1).toNat)
lemma map_advance (m z a b:Nat):
  (decode z).map (fun q => step m q a b)=decode (advance m z a b):=by
 cases z with
 | zero => rfl
 | succ z => rfl
def check (m t c n q:Nat):Bool:=
 forceN (fun q =>
 pairs fun a b =>
  let r:=child c q a b
  decide (r< n)&&nine fun u v =>
   let y:=a+u+1
   let x:=b+v+1
   advance m (slot t q (y/2) (x/2)) (y%2) (x%2)
    == slot t r u v) q
lemma forceN_eq {α:Type} (f:Nat->α) (n:Nat):forceN f n=f n:=by
 cases n<;>rfl
lemma packed_windows {m t c n d:Nat} (hn:0< n) (hsize:n<=2^d)
  (ok:allLt d n (check m t c n)=true)
  (k:Nat) (h i:Int) (hin:Ins k h i):
  ∃ q,q< n/\(machine m).Shows k h i (view t q):=by
 apply Dfa137.windows (machine m) (fun q => q< n) (view t) _ _ k h i hin
 · refine ⟨0,hn,?_⟩
   intro u v hu hv
   unfold view
   unfold Off at hu hv
   rcases (show u= -1\/u=0\/u=1 by omega) with rfl|rfl|rfl <;>
    rcases (show v= -1\/v=0\/v=1 by omega) with rfl|rfl|rfl<;>rfl
 · intro q hq a b ha hb
   have hstep:=lt_ok hsize ok hq
   rw [check,forceN_eq] at hstep
   have hs:=pair_ok hstep ha hb
   rw [Bool.and_eq_true] at hs
   refine ⟨_,of_decide_eq_true hs.1,?_⟩
   intro u v hu hv
   have hz:=beq_iff_eq.mp (nine_ok hs.2 hu hv)
   unfold Off at hu hv
   unfold Bit at ha hb
   simp only [view,machine,map_advance]
   rw [show ((a+u)/2+1).toNat=(a.toNat+(u+1).toNat+1)/2 by omega,
     show ((b+v)/2+1).toNat=(b.toNat+(v+1).toNat+1)/2 by omega,
     show ((a+u)%2).toNat=(a.toNat+(u+1).toNat+1)%2 by omega,
     show ((b+v)%2).toNat=(b.toNat+(v+1).toNat+1)%2 by omega]
   exact congrArg decode hz
end Pck
open Pck
def contexts:Nat:=0x8a58908a78a189c89b89789289388e88b88488688188387e87987487386e86986086686184e85d84485a83e85584885785384f84a84784283f83883983083782e83182482f82a82582082181c81d8188157f07e48177f27e57d88088127fc81380a7fd7f880980480f7c28057b880b8068077ba7b48037fe7f17ec7ff7fa7ed7f47f37ee7d97d47ef7d57ea7eb7e67e07e77da7e17cc7e27e37ce7dd7c67db7d67cd7c87d77c97d07cf7ca7c57c77c37be7b97ac7ad7a87bb7ae7b57b07af7aa7a97a47ab7a67a179c79d7a379e79f79a79178879779278c79378a78d77878978b78677977477577078077a78176c78376e77d76477b77676d76877777276f76a76576776375a75d75475f75675b75575775374f74a7447467477417436fe71870873f71a7096f473072572073b73272171c73172c7376ae72d6a473372e71d72872f6a672969472772271971472371e71b7166f56f071771269670f70a70470b6f67056e87076ea7016ff6d56f86f76f26e96e46f36e56ec6eb6e66dd6e76e36df6db6d66d36c66cd6bc6cf6be6b46c86c76c26bd6b86bf6ba6b56b06af6aa6a56a069a6a76a269569c69b69768468567c67d67467567069168868f68668968068767e68167867f67667966c67767266d66866966666165464866365664963c65f65a65565065b61e65161065765263d63865361263960064f64a64b63e64563064763264162463f63a63162863b60262963463362a62562c62b62762261f61a61160c61b61660d60861360e6015fc60f60a5fd5f460960b6065f55f06075f16035fe5f85ff5f65f95e85fa5fb5ea5d45f75f25e95e45f35ee5e55eb5e65d55e05b05d94f85df5da5b15a85db4fa5a94e05d65d75d05d15bc5d25d35be5c95a05cc5ce5cf58d5cb5a25c55945c75965645bd5b85c35b25b95a45bf5ba5a15985bb5a65995b45b35aa5a55ac5ab5a75a359a59559c59b59756556056155455549459358e58f58258957c58b57e58557458357d57f57a57557057154857757257354a56954056f56a56b54252151456756256355a55054954455f55254553855b55655154c55749654d48c55354e53953454f48e53547854b54654154753a53d53054353e51551053f5325114fc53b53653152c53747a52d53352e4fd52852551c52351651d50c51e51f50e51950450651751250d5085134fe50950f50a5055004ff4f94f44fb4f64e14dc4f74f24dd4d44d54ec4ed4e84ef4ea4e54b04b14e34de4d84df4d64d94cc4db4ce4c44d74d24cd4c84c94b84cf4ca4c54c04cb4ba4c14ac4954904914804c74c24bc4c34ae4bd4a44be48147c4bf4a647d49c4b94b44b24b54bb4b64ad4a84b74b34af4aa4a54a04a74a249d49849749248d48449348248548f48647948848748347e47f47b44d44447747244543c47146c47346e43d43443546941941446b46046745e46145445f45a45545045144844f44644944044743e44143843f43643942c43743242d42842942442542042141c41d41041b41641140c40d4084004073fa4013f04033f23fd3ec3fb3f63f13e83e93dc3f33ea3ed3eb3de3e73e23dd3d83e33c63d93b83df3da3d53cc3db3ba3cd3a83d73ce3d13c83cf3aa3c93a03ca3843cb3a238537c3c73c23b93b43c33be3b53b03bb3b63a93a43b73b23a53983b13ac3ad33c3b33ae3993943af33e3953243ab3a63a139c3a739a39d3903a339e37d37839f39237936c39b39639138c39732638d31c39338e36d36838f31e3692f038938038737e38137438337635c35e37f37a37537037b36e37136437737235d35837336635934c36f36a36536036b2f23612e836736234d3483632ea3492e035f35a35435b34e3553443573463512d034f34a34534034b2e23473422d133d33833933033f33a32532033b33232131433633132c32d32833332e31531032f32a31130032732231d31832331631930c31f31a2f12ec31b30e2ed2d831731230d30831330230930f30a2d92d430b3013042fc2fd2f83032fe2f42ff2fa2f52f62f72f32ee2e92e42ef2da2eb2e62e12dc2db2d62d22d32ce2c02cf2ca2c12c42c226c26d2642bf2ba2b52b02bb2ae2b12a42b72b226525c2b32a625d2542af2aa2a52a02a72a225524c24d24429a29d29029b29629128c29227c29328e27d27828a28428b28228527428624523c28727623d23428327e27527027f27a27127727223522c27326e26f26626926026725e26125825f25625925025724e25124824f24624924024723e24123823f23623923023722e23122422f22a22522021e21821f21621920c21b20e1f41f621721220d2082132062091fc20f20a1f51ec20b1fe1ed1e02072021fd1f82031d21f91c81ff1fa1e11dc1fb1ca1dd1a81f71ee1f11e81ef1e21e91d81ea1eb1da1e51801e31de1d91d41df1aa1d519c1db1d618117c1d719e17d1641d31ce1c91c41cf1c21c51b41cb1c61a91a41c71b61a51a01c31be1b51b01bf1ba1b11ac1b71b21901b31ae19118c1ab1a619d1981a71a219f19a16516019b19616119218419318e18518818618317e17817f16617915c17a17017b15e17717216d16817314616913c16f16a11d11816b13e11911016716215d15816315915015f15a14515b15214113415715114c14d14815314e13513014f14a13112c14714213d13814313613912813f13a11110813b12a10910013713212912413312e12512012b1261010f81271220f90f411f11a11411b11211510c11310a10d10410b1021050fc1030fa0fd0f00fb0f60f10ec0ea0e40eb0de0e50d40e70d60e10b40b60df0da0d50d00db0ce0d10c00d70d20b50b00d30c20b10a80cf0ca0c10bc0cb0c60bd0b80c30be0a90a40bf0ba0a50a00b70b20ac0b30aa0ad09c0ae0900af09e0910880ab0a609d0980a70a209909409f09a08908009b09608107c09209308a08d08408b08208507808307e07907407206c07306a06d05c06f05e04c06b06605d05806706205905405f05a04d04805b05604904404e03805303a04f04a03904004b04604103c03b03503302e02501c02f02a01d01802701e02101401f01a01501000f00a005000000
def children:Nat:=0xb52c0af1f8bf0c0a37b5ec7ac87368d433e1731136225d073dce5dcf75d4c41f8bf184902d4b02bc3028e206bdae220636298964991619856418f5e1775d57436cda2d4b42c0af8a62889c631845f17a26895bc6298962187619858921e6d1b26983088e226fdb76d9b56d2216b9866b5aa6a10828e206f21f879b96a9b66b5a86c8906d1b26a5a66c490221a7214962217a5e5785dd755d21d765d474e13870db36a1b3521a864cf76e1885cc475a1674dd2745d073dce5dd428553b5d6144d88921dd9751d30fc8625c9684e12749e084473745ce254875655855d1b46d1b46d1b46c72604f7368d4344cf534c418c5f17a1083d413087e2fcbe83a0d7e142505404fd3e4f606815f579df0831e62407282e0a826087ca077adea7a5e77983f0c2037e206815f579de9795ef28d36225f07bde6241ee220872143f2548625c874bd2e46d1b46d1b46d1b46d514892146d2046d1b46d1b4350c42d0a4220437c8833544218374190540d02228892d4b40c2037e5f880a017d5f4801ff785e07f873779dd628872d4b42c0af7f5fc7ec287e9f97e1f77d9f57d1f37c9f17c1e9795ef7b8a37b5ec7adea7a5387a136225e7799e5214902203f219e41fc7e1f48f1c8f778de2785e077c65779dd745ce255dc76dda765d8629d760dd6755815fc877503f74dd2219d10e4800e905741cf73977638f75d5cd5c9715c1cb55d1b729557251b46d1b46d1b3dcf63696458d65575cc5a5cb368d4344cf5655855d1b46d1b5455b569595615746dca555c946d1b46d1b46d1b46d1b46d1b46d1b46d1b46d1b46d1a4651654d16680c9320c5310c3309a468ccc3a144509c84ece571d36224e1719c51cdc470ccd330c9708c73190d43109420c21f8bf2f9c1701bf511be6f5bc6edba6e5b86ddb66d5b46b5b36c9b11c9b0629af6b9866b5ac60cc36ad816017f5f9aa6a5a869da6240856948e40d0221c90388df220cd0fc862149625487691a3330e83e0f7394cb31ce3388f646d2046d1b46d1b461a246da167425120471184548c430e11b46d1b46d1b46d1b46d1b46d224851b4811d4711b46d1b46d186891b6859f54d166811b46d1b46d1b46d1b46d9f54d1b46d5254512444ef2d59e4799d4a5140c1224851b4811b46d1a4659c66d9a539994214c6612d529495214450d402207e1f48f23997658850fc8b0e59565106218380dc80094781dc481b0761d46819c6418c7264d8a62592645866159063d785dd8e3dd755d0db368d7358b92e0b52d0300bcab094481b0251b86d1206c13d8d104981a8691a06719063525464d5506305a62d8a6258861d866158460d4c609816017f5f94851d465157d3dd3a5f1334c52f5ed2d19d7a5e5785dd76399755d1735c9715c16f5b96d368db368d73596c595645ad5d5a9695a0f659cdb369665956458d6235161580d157ccf5795d5715b569595615746d565555454d1b46d525449022149519354d0854c8972415053d335394d3114c52d314b54a5254851d465154450d42505404fd3e4f53c4ed3a4e5384dd36224884d4854d1334c93123d303fcfe4bd2e4b4674b07318861180b92e0b52d12b4792a4a5144a127444272ac251206c499252d5241186b48c434892146d2047d1e4751c46d1b4691946117459154511344911440ef2d50f2c90e2c0af1805f13c4c12c301043f0f83d0f0974050d4310b42909421073007e2fca3288ef0c02f0944a1244811c9d1f4ff3f887240850fc8821c862143a0e4380dc800e906414902203f21904239034088a2249721c904044b3f43d0fc970f03b4044b21c85240880fc861fc7e1f48f400ff3f887240850fcfd0f43c0e8390e0370d8713f0fb270ec3e8f93a4e83e0f7394e43d8f536cda3d0f335cd63c8f12e4b83c0ef2d4b40c02f2ac250b82d2a8a9164573b8ed270ec11c40254873acea3a4e839ce6394e432cc738ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce240880fc86334cc214cb2388b3288a224c9320c7318c5310c3308c13007e2fcbe2f4bc094bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b02809cab0942408caa2a4a82744229ca6294a428ca22845b28051128491204710841100402549424c92244871c89f15c9e2749c1085113c4710042104400fc9821c862143a0e4380dc801fc9b2684f264412609521c900fc8625c850fc9525c96220872108321885258952509324891240880fc8621c902143f23c8e2348c22c3922889220872188521083208812007f1f87d1f07b1e8790c02f094781dc481b0761d46819c741cc6418c721c45815c701bc5414c270946e1b4481b0461ac4410c311a8691a0671986519063188611805f1785d1705b16859160571585515053148511404f1384d1304b0c02f0944a1244811c1f074461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc170c8310782a0c02f098250b82d08821048100b02b0782a060290402809c260942408c220842007c1e0741c06c1a0640a0500b0501805c0a040160540d0301402013048110400f0380d0300b0280902007018050040400c0200400
def labels:Nat:=0x190dcf72dc7708c988dbf6eca714c4efe95e569565494e529465093e4e9364c92e4a9264891e469164490e42906408fd1f8fa3d8f23b8ea398e2378da358d2338ca318c22f8ba2d8b22b8aa298a22789a258922388a218821e87619862178461083e07819508160480df97e1f77d9f57d1f37c9e6795e478de2785d3749d1741c06fdad66999661976599565193649916418f6398d6318b6298962187619855bd8460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd7246d715c16f5b96d5b16b5a9695a1675996559163589615815f5795d5715b56959561575595555153549515414f5394d5314b52949521475194551143509415013f4f93d4f13b4e9394e1364d5344cd324c5304bd2effd2a4a52849d264952448d0b489214811f4791d4711b46919461174591545113449114410f4390d4310b428584250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32ca8328c9320c7318c5310c3308c1300bf2f8bd2f0bb2e8b92e0b72d8b52d0b32c8b12c0af2b8ad2b0ab2a8a92a0a7298a5290a3288a12809f278442749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340c02c0a0240801c060140400c0200400
def tiles:=machine trans
def tile (s:Nat):=let id:=ten labels s;if id=1023 then 65535 else id
def block (k:Nat) (h i:Int):=tile (tiles.read k h i)
lemma tested:allLt 11 1469 (check trans contexts children 1469)=true:=by decide +kernel
lemma all_contexts (k:Nat) (h i:Int) (hin:Ins k h i):
  ∃ q,q<1469/\tiles.Shows k h i (view contexts q):=
 packed_windows (by decide) (by decide) tested k h i hin
end ADfa
namespace ADfa
open Pck
structure Shape where
 h0:Bool
 h1:Bool
 i0:Bool
 i1:Bool
 f:Int
 deriving DecidableEq
def metaData:Nat:=0x80a0280a0280a0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c080000000000000000000000000000000000000000000000000302b080000000000000000000000000000000000000000000000000302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080a0280a0280a0280a0280a0280a0280a1284a1284a1280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0200302c080000000c0ac2c08000000000000c0ac2c0800000000000000000c0ac2a0ac2c080000000000000000000000c0ac2a0a4280a82b0b02000000000000000000000000000302b0a8290ac2c0800000000000000000000000000000000c0ac2a0b020000000000000000000000000000000000000302b08000000000000000000000000000000000000000000c080000000000000000000000000000000000000000000020280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0284a1284a1284a0280a0280a0280a0280a0280a0280a0280a4280a0280a0280a0280a0280a42a0a4280a0280a0280a0280a42a0ac2a0a4280a0280a0280a0290a82b0b02b0a8290a0280a0290a82b0b0200302b0a8290a0280a82b0b020000000302b0a8290a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0282a0282a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a1284a1284a1284a1284a1284a1284a1284a1280a0280a0280a0280a0280a0280a0280a0282a0280a0280a0280a4280a0280a0282a0280a0280a0280a42a0a4280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0280a0282a0280a0280a0282a0280a0280a0a80a0280a0280a0280a0a80a0280a0280a0280a0280a0a80a0280a0280a0280a0280a0280a0280a0280a0280a0280a0a84a1284a1284a1284a1284a1a80a0280a0280a0280a0282a0280a0280a0280a0282a0280a0280a0280a0282a0280a0280a0282a0280a0280a0282a0280a0280a0282a0280a0280a0282a0280a0280a0a84a1284a1284a1a80a0280a0282a0280a0282a0180a0282a008060282a1184a1a8020182a0082614864008a23c
def datum (id:Nat):=ten metaData id
def delay (id:Nat):=(datum id >>>6) &&& 7
def valid (id:Nat):=(datum id).testBit 9
def shape (id:Nat):Option Shape:=
 if id=2 then none
 else if id=65535 then some ⟨false,false,false,false,2⟩
 else
  let g:=datum id
  some ⟨g.testBit 5,g.testBit 4,g.testBit 3,g.testBit 2,(g &&& 3:Nat)⟩
def geo (k:Nat) (h i:Int):Option Shape:=
 if h< i then none
 else some ⟨decide (h=0),decide (h+1=2^k),decide (i=0),decide (i+1=2^k),min 2 (h-i)⟩
def descend (s:Option Shape) (a b:Int):Option Shape:=
 match s with
 | none => none
 | some z =>
  let f:=2*z.f+a-b
  if f<0 then none
  else some ⟨z.h0&&decide (a=0),z.h1&&decide (a=1),
   z.i0&&decide (b=0),z.i1&&decide (b=1),min 2 f⟩
lemma geo_step (k:Nat) (h i:Int) (a b:Int) (ha:Bit a) (hb:Bit b):
  geo (k+1) (2*h+a) (2*i+b)=descend (geo k h i) a b:=by
 unfold Bit at ha hb
 have left (x d:Int) (hd:0<= d/\d<=1):
   decide (2*x+d=0)=(decide (x=0)&&decide (d=0)):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega
 have right (x d:Int) (hd:0<= d/\d<=1):
   decide (2*x+d+1=2^(k+1))=(decide (x+1=2^k)&&decide (d=1)):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,Int.pow_succ]
  omega
 by_cases ls:h< i
 · simp only [geo,ls,show 2*h+a<2*i+b by omega,↓reduceIte,descend]
 simp only [geo,ls,↓reduceIte,descend,left h a ha,left i b hb,right h a ha,right i b hb]
 split<;>split<;>first | rfl | omega | congr 2<;>omega
def accepted (id:Nat):=id==2||id==65535||valid id
def checkShape (s:Nat):=
 accepted (tile s)&&pairs fun a b =>
  let t:=tiles.next s a b
  decide (t<519/\shape (tile t)=descend (shape (tile s)) a b)
lemma shClosed:allLt 10 519 checkShape=true:=by decide +kernel
lemma geo_invariant (k:Nat) (h i:Int) (hin:Ins k h i):
  tiles.read k h i<519/\shape (block k h i)=geo k h i:=by
 induction k generalizing h i with
 | zero =>
  simp only [Ins,Int.pow_zero] at hin
  obtain rfl:h=0:=by omega
  obtain rfl:i=0:=by omega
  decide +kernel
 | succ k ih =>
  obtain ⟨hlt,hg⟩:=ih _ _ ((splitInside k h i).mp hin)
  have hc:=lt_ok (by decide) shClosed hlt
  rw [checkShape,Bool.and_eq_true] at hc
  have he:=of_decide_eq_true (pair_ok hc.2 (bit2 h) (bit2 i))
  simp only [Int.toNat_of_nonneg (show 0<= h%2 by omega),
   Int.toNat_of_nonneg (show 0<= i%2 by omega)] at he
  have hz:=geo_step k (h/2) (i/2) _ _ (bit2 h) (bit2 i)
  rw [show 2*(h/2)+h%2=h by omega,show 2*(i/2)+i%2=i by omega,← hg] at hz
  exact ⟨he.1,he.2.trans hz.symm⟩
lemma block_geo (k:Nat) (h i:Int) (hin:Ins k h i):
 shape (block k h i)=geo k h i:=(geo_invariant k h i hin).2
lemma block_exterior (k:Nat) (h i:Int) (hin:Ins k h i)
  (hi:i<= h) (hh:block k h i≠65535):valid (block k h i)=true:=by
 obtain ⟨hlt,hg⟩:=geo_invariant k h i hin
 have hc:=lt_ok (by decide) shClosed hlt
 rw [checkShape,Bool.and_eq_true] at hc
 have hn:block k h i≠2:=by
  intro he
  rw [he] at hg
  simp [shape,geo,show ¬h< i by omega] at hg
 have ha:accepted (block k h i)=true:=hc.1
 simpa [accepted,hh,hn] using ha
def depth (id:Nat):Int:=delay id
lemma delay_bound (id:Nat):delay id<=4:=by
 by_cases hi:id<884
 · have ok:allLt 10 884 (fun j => decide (delay j<=4))=true:=by decide +kernel
   exact of_decide_eq_true (lt_ok (by decide) ok hi)
 · have hs:metaData >>>8840=0:=by decide +kernel
   change ((metaData >>> (10*id)) &&& 1023) >>>6 &&& 7<=4
   rw [show 10*id=8840+(10*id-8840) by omega,Nat.shiftRight_add,hs]
   simp
lemma depth_bound (id:Nat):0<= depth id/\depth id<=4:=by
 have h:=delay_bound id
 unfold depth
 omega
lemma outside_iff (k:Nat) (h i:Int) (hin:Ins k h i):
  block k h i=2↔h< i:=by
 have hg:=block_geo k h i hin
 by_cases ls:h< i
 · rw [geo,if_pos ls] at hg
   have hn:block k h i=2:=by
    by_cases hne:block k h i=2
    · exact hne
    unfold shape at hg
    rw [if_neg hne] at hg
    split at hg<;>contradiction
   simp [ls,hn]
 · rw [geo,if_neg ls] at hg
   have hn:block k h i≠2:=by
    intro he
    rw [he] at hg
    contradiction
   simp [hn,ls]
lemma block_shape (k:Nat) (h i:Int) (hin:Ins k h i) (hi:i<= h):
  shape (block k h i) =
   some ⟨decide (h=0),decide (h+1=2^k),decide (i=0),decide (i+1=2^k),min 2 (h-i)⟩:=by
 rw [block_geo _ _ _ hin,geo,if_neg (by omega)]
lemma valid_bound {id:Nat} (hv:valid id=true):id<884:=by
 by_cases hi:id<884
 · exact hi
 have hs:metaData >>>8840=0:=by decide +kernel
 change ((metaData >>> (10*id)) &&& 1023).testBit 9=true at hv
 rw [show 10*id=8840+(10*id-8840) by omega,Nat.shiftRight_add,hs] at hv
 simp at hv
end ADfa
namespace AEC
open ABr Front137
inductive Tile where
 | E (id:Nat)
 | C (a b c d:Nat) (side:Int) (top:Bool) (depth:Int)
 | M
 deriving DecidableEq
def Tile.depth:Tile->Int
 | .E id => ADfa.delay id
 | .C _ _ _ _ _ _ d => d
 | .M =>0
def Tile.kind:Tile->Nat
 | .E _ =>1
 | .C .. =>2
 | .M =>4
structure Sq where
 a:Tile
 b:Tile
 c:Tile
 d:Tile
 di:Int
 deriving DecidableEq
def Sq.top (s:Sq):Bool:=
 s.a.kind == 1&&s.b.kind == 1&&s.c.kind != 1&&s.d.kind != 1
def Sq.get (s:Sq) (r c:Int):Tile:=
 if r<16 then (if c<=16 then s.a else s.b) else (if c<=16 then s.c else s.d)
def Sq.cross (s:Sq) (y x:Int):Bool:=
 ((s.get (y-1) (x-1)).kind ||| (s.get (y-1) (x+1)).kind |||
  (s.get (y+1) (x-1)).kind ||| (s.get (y+1) (x+1)).kind) == 3
def Tile.signal (z:Tile) (r c t:Int):SigE:=
 match z with
 | .E id => .point id r c t
 | .C a b d e side top _ =>
  let u:=(4-side*c)/16
  let v:=if r=0/\top=false then (1:Int) else 0
  let id:=if u=0 then (if v=0 then a else b) else (if v=0 then d else e)
  .point id ((4-side*c)%16) (r+16*v) (t+32*(2+u)-4)
 | .M => .bg 0
def Sq.sig (s:Sq) (y r c:Int):SigE:=
 let z:=s.get r c
 let C:=(c-1)%16+1
 if s.top&&y=15&&r>=16 then .bg 0
 else if s.top&&y=16&&r<16 then .bg (C%2)
 else z.signal (r%16) C (if s.top&&r>=16 then (if c<=16 then 32 else 32+32*s.di)
  else 32*(r/16+z.depth))
def tile (i:Nat):Tile:=
 let x:=(0xf99a66848127c24090290a7e2088282a0bf4150541d07fa0e8388220f8411050741fc83a0e82a0be4150510441f05e1785214f8290a424093c120486699b91ac6c1d075a8b02c8d63664571606a1af2401024291352043222438c9121c07a1f000000000ca6a3b0ee4010351b06d1d476c8ea3b0f4407c5114464193e320c808823f044111e078f8f03c104417c822088a22be451144791ff23c8f25495f92a4a914457c8a228c1307e609826699b40f43e22438c11a1e90a44d0852248020704210a3d1000000000031400000000189d07a200751db03f8f43a0ea000000002fea0e83a8d63660731d06a1ac0000000043200000000218a0d4358ae2c60691a85615fc6699a60983e304c12288af1144512a4af8952548f23fc4791e45115e2288a20882f104410f03c78781e01104400000000335e0441119064000000000ccf864190511440000000027200000000138000000000a18000000008100000000040790f83f110450000000010be44d1385615c0000000043b51384f15c5800000000107d44611c4d13aa1f8802288d9114461304d000000000f9800000000788000000003c390c0310d837000000000f954380e43e0fea188641b87190dc380f43e000000000e8542a0ac300c6a1204a1485590a42a0bc30000000000975c190642409361204814853f0a4290bc2ff85e1786a1afc350d43b0efe1d87620883f1044112449f892248a228800000000844000000004214158571344ec0aa2b0982680000000081c0000000040d41304d11446c09626088228000000007e4000000003f14110450f83fc0862207a1f000000000798000000003cb40f43e0dc38c0781e86c1b80000000074c000000003a540d8370c031c06a1b05e180000000007000000000037f40bc300a42a000000000d68000000004d40000000080000000000126f0a228892248000000002bfc2489220882000000000aef082208761d8000000002b7c1d8761a86a0000000004cf06a1a85e1780000000049741785e1485200000000124b05214848120000000004a800000000246000000000b0 >>> (45*i)) &&& 35184372088831
 if x<1024 then .E x else if x=1024 then .M
 else .C (x &&& 1023) ((x >>>10) &&& 1023) ((x >>>20) &&& 1023)
  ((x >>>30) &&& 1023) (if x.testBit 40 then 1 else -1) (x.testBit 41) (x >>>42)
def code (i:Nat):Sq:=
 let x:=0x1adb420386d6c0e511b1ad453c6b6d4f101b5b0403a5655080e9555c39465756514f959553c425557100e20e14203885840e512120d453c83854f102161040388483080e20e1439448584514f2120d3c408385100e2161020188483060420e141004858401002120c003883850c0aa0208203a82810e51a0601453e80824f10a0a04403a8180080ea020839468281514fa06013c428082100ea0a04201a81800604a0208100682810100a0600003a80820c0a1b1ac20386b6d0e511b5b1453c6c6b4f101adb440386d6c08061b1ac18106b6d04011b5b004006c6b000e1adb430286d6c0a081b1ac20186b6d06041b5b010046c6b01001adb400386d6c0e0c1b1ac30286b6d0a081b5b020386c6b0e511adb5453c6d6c4f101b1ac40386b6d0e0c95d58203a56550e519555d453e57564f1095954403a5557080695d581812565504019555c04025756000e9555c2822575608069595418125557040195d5804025655000e9555c383257560c0a9595428225557080e95d5839465655514f9555d3c425756100e95954383255570c0a1a61c201887860604218c010042d850c0a2161028208483080620e141810858404012120c04008385000e21610383084830c0a20e1428208584080e2120c39448385514f216113c408483100e20e14383085840c0a2120c2820838508062161018108483040120e1404008584000e2120c3830832c0c0a83608302a82810a08a0600201a80820604a0a04100681800100a0208003a82810e0ca0600302a80820a08a0a04203a81800e51a0209453e82814f10a0600403a80820e0ca0a04302a81800a08a0208201a82810604a0600100680820100a0a04003a81800e0ca002c302a077f06049fdf810067e7d01009f56400394b7649745292515ed49747b7c515ed11e93f3b3d784f8f5d9d53d7875794ece9e1dd767574730adc8203872710e511c5c1453c706f4f101bdb840386e6d0e0c1b5b030286c6b0a081adb420186d6c06041b1ac10046b6d01001b5b000386c6b0e0c1ada830286a690a085a4442019201e1f6847875a069681a6766468659991666465625918d89816260615f580857d755f5d5e5b575716ca95b2a5a2844564003a59580e0c9615c302a57560a0895954201a5557060495d581006565501009555c003a57560e0c95954302a55540a089514c203a53520e5194941453e504e4f109383c40394b374c3553530ccc94c35323152d0d25054a493b3a52504e9213f4547444f91d0d0947444246514451045434241404fcecf4e53e3d37364f4e4d8f13b3a39384dcd8d4d1333208060c8c41810313004010c0bc04002f2e000e0b8b438302d2c0c0a0b0ac28212b11080e444a844a12a2928264a0989c9126252422490888c812221201e480787c711e1d1c1a470686c611a191816460585c51161514134504c140d131203024443c403a0f0d0e0c8342c302a0b090a088241c201a070506048140c100503020100 >>> (34*i)
 ⟨tile (x &&& 255),tile ((x >>>8) &&& 255),
  tile ((x >>>16) &&& 255),tile ((x >>>24) &&& 255),
  (((x >>>32) &&& 3:Nat):Int)-1⟩
def Sq.Valid (s:Sq):Prop:= ∃ i:Fin 252,s=code i.val
end AEC
namespace ABr
def size (k:Nat):Int:=16*2^k
def row (k:Nat) (h:Int):=min (2^k-1) ((h+2)/16)
def col (i:Int):=max 0 ((i-1)/16)
def locR (k:Nat) (h:Int):=h-16*row k h+2
def locC (i:Int):=i-16*col i
lemma inside_block (k:Nat) (h i:Int) (hh:-2<= h) (hi:i<= size k-2):
  ADfa.Ins k (row k h) (col i):=by
 have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
 unfold ADfa.Ins row col
 unfold size at hi
 omega
end ABr
namespace ABr
open Front137
lemma origin_tab:∀ t:Fin 52,P t.val 0 0=!B t.val:=by decide +kernel
lemma zero_tab:∀ (t:Fin 52) (i:Fin 15),
 (1:Int)<= i.val->P t.val i.val 0=B t.val:=by decide +kernel
lemma start_tab:∀ (t:Fin 2) (i j:Fin 15),
  (1:Int)<= j.val->(j.val:Int)<= i.val->P t.val i.val j.val=B t.val:=by
 decide +kernel
lemma interior_tab:∀ (t:Fin 52) (i j:Fin 15),
  (1:Int)<= j.val->(j.val:Int)<= i.val->Step P t.val i.val j.val:=by
 unfold Step
 decide +kernel
lemma edge_tab:∀ (t:Fin 52) (j:Fin 15),
  P t.val 15 j.val=(if (t.val:Int)<30 then B t.val else B ((t.val:Int)+j.val)):=by
 decide +kernel
lemma diag_tab:∀ t:Fin 30,P t.val 15 15=B t.val:=by decide +kernel
lemma first_tab:∀ x:Fin 2,low P ((x.val:Int)-2+2) 15 0=B ((x.val:Int)-2-1):=by
 decide +kernel
lemma border_tab:∀ (t:Fin 54) (k:Fin 2),
  Step (near P Q) ((t.val:Int)-2) (-1) ((k.val:Int)-2):=by
 unfold Step
 decide +kernel
lemma cap_tab:∀ (g:Fin 52) (i:Fin 5) (h:Fin 6),
  2*(i.val:Int)-h.val<=3 ->
   Q (2*(i.val:Int)+g.val) i.val ((i.val:Int)-h.val)=low P g.val (16+(i.val:Int)) h.val:=by
 decide +kernel
lemma lift_tab:∀ (g:Fin 52) (i:Fin 8) (h:Fin 6),
  4<=2*(i.val:Int)-h.val->low P g.val i.val h.val=low P g.val (16+(i.val:Int)) h.val:=by
 decide +kernel
end ABr
namespace ABr
open Front137
lemma asFin (n:Nat) (x:Int) (hx:0<= x) (hn:x< n):
  ∃ i:Fin n,x=(i.val:Int):=by
 exact ⟨⟨x.toNat,by omega⟩,by simp [Int.toNat_of_nonneg hx]⟩
lemma asShift (n:Nat) (x:Int) (hx:-2<= x) (hn:x< (n:Int)-2):
  ∃ i:Fin n,x=(i.val:Int)-2:=by
 obtain ⟨i,hi⟩:=asFin n (x+2) (by omega) (by omega)
 exact ⟨i,by omega⟩
lemma extend6 (L:Int) (hL:L<=46) (p:Int->Prop)
  (hs:∀ t,L<= t->t<52->p t) (hp:∀ t,46<= t->p t->p (t+6))
  (t:Int) (ht:L<= t):p t:=by
 by_cases h:t<52
 · exact hs t ht h
 have h1:=extend6 L hL p hs hp (t-6) (by omega)
 have h2:=hp (t-6) (by omega) h1
 rwa [show t-6+6=t by omega] at h2
termination_by t.toNat
decreasing_by omega
lemma step_per (X:Gr) (h:∀ (t i j:Int),46<= t->X (t+6) i j=X t i j)
  (i j t:Int) (ht:46<= t) (a:Step X t i j):Step X (t+6) i j:=by
 unfold Step face
 rw [show t+6+2=t+2+6 by omega,show t+6+1=t+1+6 by omega]
 simp only [h (t+2) i j (by omega),h (t+1) i j (by omega),h t _ _ ht]
 exact a
lemma low_per (g a h:Int) (hg:46<= g) (ha:0<= a):
  low P (g+6) a h=low P g a h:=by
 have h0:0<= small a:=by unfold small;split<;>omega
 unfold low
 rw [if_neg (show ¬g+6<0 by omega),if_neg (show ¬g<0 by omega),
  ← Int.add_assoc,P_per _ _ _ (by omega)]
lemma near_per (s i j:Int) (hs:46<= s):
  near P Q (s+6) i j=near P Q s i j:=by
 have hl:∀ a b,close P Q (s+6) a b=close P Q s a b:=by
  intro a b
  have h1:B (s+6+b)=B (s+b):=B_same (by omega)
  simp only [close,show s+6+4=s+4+6 by omega,show s+6+2=s+2+6 by omega,
   low_per (s+4) 14 _ (by omega) (by decide),low_per (s+2) 15 _ (by omega) (by decide),
   h1,Q_per s a b (by omega)]
 simp only [near,hl]
lemma tables:Tables P Q where
 swap:=P_swap
 origin t ht:=by
  refine extend6 0 (by decide) (fun s => P s 0 0=!B s) ?_ ?_ t ht
  · intro s hs hS
    obtain ⟨k,rfl⟩:=asFin 52 s hs (by omega)
    exact origin_tab k
  · intro s hs he
    rw [P_per _ _ _ hs,B_same (s:=s+6) (z:=s) (by omega)]
    exact he
 zero t i ht hi hi':=by
  refine extend6 0 (by decide) (fun s => P s i 0=B s) ?_ ?_ t ht
  · intro s hs hS
    obtain ⟨k,rfl⟩:=asFin 52 s hs (by omega)
    obtain ⟨u,rfl⟩:=asFin 15 i (by omega) (by omega)
    exact zero_tab k u hi
  · intro s hs he
    rw [P_per _ _ _ hs,B_same (s:=s+6) (z:=s) (by omega)]
    exact he
 start t i j ht ht' hj hji hi:=by
  obtain ⟨k,rfl⟩:=asFin 2 t ht (by omega)
  obtain ⟨u,rfl⟩:=asFin 15 i (by omega) (by omega)
  obtain ⟨v,rfl⟩:=asFin 15 j (by omega) (by omega)
  exact start_tab k u v hj hji
 interior t i j ht hj hji hi:=by
  refine extend6 0 (by decide) (fun s => Step P s i j) ?_ (step_per P P_per i j) t ht
  intro s hs hS
  obtain ⟨k,rfl⟩:=asFin 52 s hs (by omega)
  obtain ⟨u,rfl⟩:=asFin 15 i (by omega) (by omega)
  obtain ⟨v,rfl⟩:=asFin 15 j (by omega) (by omega)
  exact interior_tab k u v hj hji
 edge t j ht hj hj':=by
  refine extend6 0 (by decide) (fun s => P s 15 j=if s<30 then B s else B (s+j)) ?_ ?_ t ht
  · intro s hs hS
    obtain ⟨k,rfl⟩:=asFin 52 s hs (by omega)
    obtain ⟨v,rfl⟩:=asFin 15 j hj (by omega)
    exact edge_tab k v
  · intro s hs he
    rw [if_neg (show ¬s<30 by omega)] at he
    rw [P_per _ _ _ hs,if_neg (show ¬s+6<30 by omega),
     B_same (s:=s+6+j) (z:=s+j) (by omega)]
    exact he
 diag t ht ht':=by
  obtain ⟨k,rfl⟩:=asFin 30 t ht (by omega)
  exact diag_tab k
 first s hs hs':=by
  obtain ⟨k,rfl⟩:=asShift 2 s hs (by omega)
  exact first_tab k
 border s j hs hj hj':=by
  refine extend6 (-2) (by decide) (fun r => Step (near P Q) r (-1) j) ?_
   (step_per _ near_per (-1) j) s hs
  intro r hr hR
  obtain ⟨k,rfl⟩:=asShift 54 r hr (by omega)
  obtain ⟨v,rfl⟩:=asShift 2 j hj (by omega)
  exact border_tab k v
 cap g i h hg hi hh hh' hih:=by
  refine extend6 0 (by decide) (fun r => Q (2*i+r) i (i-h)=low P r (16+i) h) ?_ ?_ g hg
  · intro r hr hR
    obtain ⟨k,rfl⟩:=asFin 52 r hr (by omega)
    obtain ⟨u,rfl⟩:=asFin 5 i hi (by omega)
    obtain ⟨v,rfl⟩:=asFin 6 h hh (by omega)
    exact cap_tab k u v hih
  · intro r hr he
    rw [← Int.add_assoc,Q_per _ _ _ (by omega),low_per _ _ _ hr (by omega)]
    exact he
 lift g i h hg hi hi' hh hh' hih:=by
  refine extend6 0 (by decide) (fun r => low P r i h=low P r (16+i) h) ?_ ?_ g hg
  · intro r hr hR
    obtain ⟨k,rfl⟩:=asFin 52 r hr (by omega)
    obtain ⟨u,rfl⟩:=asFin 8 i hi (by omega)
    obtain ⟨v,rfl⟩:=asFin 6 h hh (by omega)
    exact lift_tab k u v hih
  · intro r hr he
    rw [low_per _ _ _ hr hi,low_per _ _ _ hr (by omega)]
    exact he
end ABr
namespace ABr
open Front137
def wrap (R:Int->Gr) (K s a b:Int):Bool:=
 let i:=max a b
 let j:=min a b
 if i=-1 then rowV P s j
 else if j=-K then B s
 else if i=K-1 then (if s<2*K-2 then B s else B (s+j))
 else if 4<= i+j then refGrid P s i j
 else if -6<= j then Q s i j
 else if s<0 then B s else R K s i j
def corner (s a b:Int):Bool:=
 let i:=max a b
 let j:=min a b
 if i=-1 then rowV P s j
 else if 4<= i+j then refGrid P s i j
 else Q s i j
structure Deep (R:Int->Gr):Prop where
 evolve (K s i j:Int):Scale K->-2<= s->Chamber K i j->j <= -6 ->
  Step (wrap R K) s i j
 seam (K s i j:Int):Scale K->-2<= s->1<= i->i<= K-2->j <= -7 ->
  2<= i+j->i+j<=3->face (wrap R K) s i j=face (refGrid P) s i j
lemma wrap_swap (R:Int->Gr) (K s i j:Int):
  wrap R K s i j=wrap R K s j i:=by
 simp only [wrap,Int.max_comm i j,Int.min_comm i j]
lemma wrap_eq (R:Int->Gr) (K s i j:Int) (h:j<= i):
  wrap R K s i j =
  if i=-1 then rowV P s j
  else if j=-K then B s
  else if i=K-1 then (if s<2*K-2 then B s else B (s+j))
  else if 4<= i+j then refGrid P s i j
  else if -6<= j then Q s i j
  else if s<0 then B s else R K s i j:=by
 simp only [wrap,Int.max_eq_left h,Int.min_eq_right h]
lemma wrap_left (R:Int->Gr) (K s j:Int) (h:j <= -1):
  wrap R K s (-1) j=rowV P s j:=by
 rw [wrap_eq _ _ _ _ _ h,if_pos rfl]
lemma wrap_bottom (R:Int->Gr) (K s i:Int) (hK:Scale K) (hi:0<= i):
  wrap R K s i (-K)=B s:=by
 have h16:=hK.1
 rw [wrap_eq _ _ _ _ _ (by omega),if_neg (by omega),if_pos rfl]
lemma wrap_right (R:Int->Gr) (K s j:Int) (hK:Scale K) (hj:j<=6-K):
  wrap R K s (K-1) j=if s<2*K-2 then B s else B (s+j):=by
 have h16:=hK.1
 have h8:=hK.2.1
 rw [wrap_eq _ _ _ _ _ (by omega),if_neg (by omega)]
 by_cases h:j=-K
 · rw [if_pos h,B_same (s:=s+j) (z:=s) (by omega)]
   simp
 · rw [if_neg h,if_pos rfl]
lemma wrap_top (R:Int->Gr) (K s i j:Int) (hi:i<= K-2)
  (hj:j<= i) (hc:4<= i+j):wrap R K s i j=refGrid P s i j:=by
 rw [wrap_eq _ _ _ _ _ hj,if_neg (by omega),if_neg (by omega),
  if_neg (by omega),if_pos hc]
lemma wrap_inside (R:Int->Gr) (K s i j:Int) (hc:Chamber K i j):
  wrap R K s i j=if -6<= j then Q s i j else if s<0 then B s else R K s i j:=by
 unfold Chamber at hc
 rw [wrap_eq _ _ _ _ _ (by omega),if_neg (by omega),if_neg (by omega),
  if_neg (by omega),if_neg (by omega)]
lemma wrap_corner (R:Int->Gr) {K:Int} (hK:Scale K) (s i j:Int)
  (hi:-6<= i) (hj:-6<= j) (hu:i<=10) (hv:j<=10):
  wrap R K s i j=corner s i j:=by
 have h16:=hK.1
 simp only [wrap,corner,if_neg (show min i j ≠ -K by omega),
  if_neg (show max i j≠K-1 by omega),if_pos (show -6<= min i j by omega)]
end ABr
namespace ABr
open Front137
def bySc (R:Nat->Gr) (K s i j:Int):Bool:=
 R (K.toNat.log2-4) s (-j) i
def rView (R:Nat->Gr) (k:Nat) (s h i:Int):Bool:=
 wrap (fun _ t a b => R k t (-b) a) (size k) s i (-h)
lemma size_eq (k:Nat):size k=↑(2^(4+k):Nat):=by
 rw [size,Nat.pow_add,Int.natCast_mul,Int.natCast_pow]
 rfl
lemma size_scale (k:Nat):Scale (size k):=by
 have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
 refine ⟨by unfold size;omega,by unfold size;omega,k+3,?_⟩
 rw [size_eq,show 4+k=k+3+1 by omega]
lemma scale_size {K:Int} (hk:Scale K): ∃ k,K=size k:=by
 obtain ⟨hl,_,m,hm⟩:=hk
 have he:3<= m:=by
  by_cases h:3<= m
  · exact h
  have hp:m=0\/m=1\/m=2:=by omega
  rcases hp with rfl|rfl|rfl<;>rw [hm] at hl<;>revert hl<;>decide
 exact ⟨m-3,by rw [size_eq,show 4+(m-3)=m+1 by omega,hm]⟩
lemma wrap_size (R:Nat->Gr) (k:Nat) (s h i:Int):
  wrap (bySc R) (size k) s i (-h)=rView R k s h i:=by
 have hl:(size k).toNat.log2-4=k:=by
  rw [size_eq,Int.toNat_natCast,Nat.log2_two_pow]
  omega
 simp only [rView,wrap,bySc,hl]
lemma rInside (R:Nat->Gr) (k:Nat) (s h i:Int)
  (hh:7<= h) (hh':h<= size k-1) (hi:0<= i) (hi':i<= size k-2) (hb:i-h<=3):
  rView R k s h i=if s<0 then B s else R k s h i:=by
 rw [rView,wrap_inside _ _ _ _ _ (by unfold Chamber;omega),
  if_neg (by omega),Int.neg_neg]
lemma raw_cap (R:Nat->Gr) (k:Nat) (s h i:Int)
  (hh:0<= h) (hh':h<=6) (hi:0<= i) (hb:i-h<=3):
  rView R k s h i=Q s i (-h):=by
 have h16:=(size_scale k).1
 rw [rView,wrap_inside _ _ _ _ _ (by unfold Chamber;omega),if_pos (by omega)]
lemma raw_left (R:Nat->Gr) (k:Nat) (s h:Int) (hh:2<= h) (hs:-2<= s):
  rView R k s h (-1)=B (s+h):=by
 rw [rView,wrap_left _ _ _ _ (by omega),rowV,if_neg (by omega),if_neg (by omega)]
 exact B_same (by omega)
lemma raw_bottom (R:Nat->Gr) (k:Nat) (s i:Int) (hi:0<= i):
  rView R k s (size k) i=B s:=by
 rw [rView,wrap_bottom _ _ _ _ (size_scale k) hi]
lemma raw_right (R:Nat->Gr) (k:Nat) (s h:Int) (hh:size k-6<= h):
  rView R k s h (size k-1)=if s<2*size k-2 then B s else B (s+h):=by
 rw [rView,wrap_right _ _ _ _ (size_scale k) (by omega),
  B_same (s:=s + -h) (z:=s+h) (by omega)]
lemma raw_top (R:Nat->Gr) (k:Nat) (s h i:Int)
  (hh:0<= h) (hi:i<= size k-2) (hb:4<= i-h):
  rView R k s h i=low P (s-2*i) i (i-h):=by
 rw [rView,wrap_top _ _ _ _ _ hi (by omega) (by omega)]
 simp only [refGrid]
 split
 · rw [Int.neg_neg,if_neg (by omega)]
 · rw [if_neg (by omega),show -h=h by omega]
def rFace (X:Gr) (s h i:Int):=
 X s h i&&X s h (i+1)&&X s (h-1) i&&X s (h-1) (i+1)
lemma wrap_face (R:Nat->Gr) (k:Nat) (s i j:Int):
  face (wrap (bySc R) (size k)) s i j=rFace (rView R k) s (-j) i:=by
 simp only [face,rFace,← wrap_size,Int.neg_neg,show -(-j-1)=j+1 by omega]
lemma raw_lookup (R:Nat->Gr) (k:Nat) (s h i:Int)
  (hs:-2<= s) (hh:5<= h) (hi:-1<= i):
  rView R k s h i =
   if i=-1 then B (s+h)
   else if h=size k then B s
   else if i=size k-1 then (if s<2*size k-2 then B s else B (s+h))
   else if 4<= i-h then low P (s-2*i) i (i-h)
   else if h<=6 then Q s i (-h)
   else if s<0 then B s else R k s h i:=by
 have left:rowV P s (-h)=B (s+h):=by
  rw [rowV,if_neg (by omega),if_neg (by omega)]
  exact B_same (by omega)
 rw [rView,wrap_eq _ _ _ _ _ (by omega),left]
 simp only [
  show (-h=-size k)↔(h=size k) by omega,
  B_same (s:=s + -h) (z:=s+h) (by omega),show i + -h=i-h by omega,
  show (-6 <= -h)↔(h<=6) by omega,Int.neg_neg]
 by_cases hc:4<= i-h
 · rw [if_pos hc,if_pos hc]
   simp only [refGrid,if_pos (show -h<0 by omega),Int.neg_neg,if_neg (show ¬ i< h by omega)]
 · rw [if_neg hc,if_neg hc]
end ABr
namespace ABr
open Front137
def lId (k:Nat) (h i:Int):Nat:=ADfa.block k (row k h) (col i)
def eView (k:Nat) (s h i:Int):Bool:=
 let id:=lId k h i
 ACmp.point id (s-32*(row k h+(ADfa.delay id:Int))+4) (locR k h) (locC i)
def Here (k:Nat) (h i:Int):Prop:=
 6<= h/\h<= size k-1/\0<= i/\i<= size k-2/\i-h<=3
def Near (h i a b:Int):Prop:=h-1<= a/\a<= h+1/\i-1<= b/\b<= i+1
def AllE (k:Nat) (h i:Int):Prop:=
 ∀ a b:Int,Near h i a b->lId k a b≠65535
def CheckE:Prop:=
 ∀ (k:Nat) (s h i:Int),-2<= s->Here k h i->AllE k h i ->
  stn (rView eView k) s h i
def ChkSm:Prop:=
 ∀ (k:Nat) (s h i:Int),-2<= s->7<= h->h<= size k-1 ->
  1<= i->i<= size k-2->2<= i-h->i-h<=3 ->
  rFace (rView eView k) s h i =
   if s<2*i then B s else (sWord i (i-h)).testBit (s-2*i).toNat
end ABr
namespace AEx
open ADfa
structure Rg where
 k:Nat
 lo:Int
 x:Int
 deriving DecidableEq,Repr
namespace Rg
def p (r:Rg):Int:=2^r.k
def grow (r:Rg):Rg:=⟨r.k+1,2*r.lo,2*r.x⟩
@[simp] theorem grow_p (r:Rg):r.grow.p=2*r.p:=by
 simp only [p,grow,Int.pow_succ];omega
lemma pos (r:Rg):0< r.p:=Int.pow_pos (by decide)
def Geometry (r:Rg) (n:Nat):Prop:=
 r.k<= n/\r.lo+r.p<=2^n/\r.x>=2*r.p/\r.lo-r.x>=5*r.p
def gap (r:Rg) (i:Int):=if i< r.x then r.x-i else i-r.x
def ch (r:Rg) (i:Int):=r.p-r.gap i
def ci (r:Rg) (h:Int):=h-r.lo
def bias (r:Rg) (h i:Int):=r.ch i-r.ci h
def depth (r:Rg) (h i:Int):=max 0 (r.bias h i-2)
def core (r:Rg) (h i:Int):=5<= r.depth h i
def active (r:Rg) (n:Nat) (h i:Int):Prop:=
 r.Geometry n/\0<= r.ci h/\r.ci h< r.p /\
  (if i< r.x then 0 else 1)<= r.bias h i
lemma grow_geom {r:Rg} {n:Nat} (hr:r.Geometry n):
  r.grow.Geometry (n+1):=by
 unfold Geometry at *
 rw [grow_p,Int.pow_succ]
 simp only [grow];omega
lemma grow_ci (r:Rg) (h a:Int):
  r.grow.ci (2*h+a)=2*r.ci h+a:=by
 simp only [ci,grow];omega
lemma grow_gap (r:Rg) (i:Int) {b:Int} (hb:Bit b):
  r.grow.gap (2*i+b)=2*r.gap i+(if i< r.x then -b else b):=by
 unfold Bit at hb
 simp only [gap,grow]
 by_cases e:i< r.x
 · have f:2*i+b<2*r.x:=by omega
   simp only [if_pos e];omega
 · have f:¬ 2*i+b<2*r.x:=by omega
   simp only [if_neg e];omega
lemma grow_bias (r:Rg) (h i a:Int) {b:Int} (hb:Bit b):
  r.grow.bias (2*h+a) (2*i+b) =
   2*r.bias h i-(if i< r.x then -b else b)-a:=by
 unfold bias ch
 rw [grow_p,grow_ci,grow_gap r i hb];omega
lemma depth_bounds {r:Rg} {n:Nat} {h i:Int}
  (hr:r.active n h i) (hc:r.core h i):
  8<= r.p/\7<= r.lo/\7<= h/\h+7<=2^n/\7<= i/\i+7<= h /\
  0<= r.ci h/\r.ci h+7<= r.ch i/\r.ch i<= r.p:=by
 unfold active Geometry bias ch ci gap at hr
 unfold core depth bias ch ci gap at hc
 unfold ci ch gap
 have hp:0< r.p:=r.pos
 have hp8:r.p<=4\/8<= r.p:=by
  unfold p
  by_cases hk:r.k<3
  · have hq:r.k=0\/r.k=1\/r.k=2:=by omega
    rcases hq with hq|hq|hq<;>rw [hq]<;>decide
  · let d:=r.k-3
    have hd:r.k=3+d:=by unfold d;omega
    have ht:(0:Int)<2^d:=Int.pow_pos (by decide)
    rw [hd,Int.pow_add,show (2:Int)^3=8 by decide]
    omega
 by_cases he:i< r.x
 · simp only [if_pos he] at hr hc ⊢
   omega
 · simp only [if_neg he] at hr hc ⊢
   omega
end Rg
structure Tag where
 side:Int
 g:Int
 dist:Int
 t:Bool
 deriving DecidableEq,Repr
namespace Tag
def clip (z:Int):=max (-4) (min 4 z)
def valid (q:Tag):=(if q.side<0 then 0 else 1)<= q.g
instance (q:Tag):Decidable q.valid:=by unfold valid;infer_instance
def depth (q:Tag):=max 0 (q.g-2)
def grow (q:Tag) (a b:Int):Tag:=
 ⟨q.side,min 18 (2*q.g-(if q.side<0 then -b else b)-a),
  clip (2*q.dist+b),q.t&&decide (a=0)⟩
lemma clip_step (z:Int) {b:Int} (hb:Bit b):
  clip (2*clip z+b)=clip (2*z+b):=by
 unfold Bit at hb
 unfold clip;omega
lemma cap_step (g:Int) {a b:Int} (ha:Bit a) (hb:Off b):
  min 18 (2*min 18 g-b-a)=min 18 (2*g-b-a):=by
 unfold Bit at ha;unfold Off at hb;omega
end Tag
namespace Rg
def tag (r:Rg) (h i:Int):Tag:=
 ⟨if i< r.x then -1 else 1,min 18 (r.bias h i),Tag.clip (i-r.x),decide (r.ci h=0)⟩
lemma tag_depth (r:Rg) (h i:Int):
  (r.tag h i).depth=min 16 (r.depth h i):=by
 simp only [tag,Tag.depth,depth];omega
lemma tag_valid (r:Rg) (h i:Int):
  (r.tag h i).valid↔(if i< r.x then 0 else 1)<= r.bias h i:=by
 unfold Tag.valid;simp only [tag]
 by_cases he:i< r.x
 · simp only [if_pos he,if_pos (by decide:(-1:Int)<0)];omega
 · simp only [if_neg he,if_neg (by decide:¬ (1:Int)<0)];omega
lemma tag_grow (r:Rg) (h i:Int) {a b:Int}
  (_hh:0<= r.ci h) (ha:Bit a) (hb:Bit b):
  (r.tag h i).grow a b=r.grow.tag (2*h+a) (2*i+b):=by
 have he:(2*i+b< r.grow.x)↔i< r.x:=by
  simp only [grow];unfold Bit at hb;omega
 have hg:((if i< r.x then -1 else 1:Int)<0)↔i< r.x:=by
  by_cases ht:i< r.x
  · simp only [if_pos ht];omega
  · simp only [if_neg ht];omega
 have ho:Off (if i< r.x then -b else b):=by
  unfold Off;unfold Bit at hb;split<;>omega
 have ht:(decide (r.ci h=0)&&decide (a=0)) =
   decide (2*r.ci h+a=0):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  unfold Bit at ha;omega
 have hd:2*i+b-r.grow.x=2*(i-r.x)+b:=by simp only [grow];omega
 simp only [tag,Tag.grow,he,hg,grow_ci,grow_bias _ _ _ _ hb,
  Tag.clip_step _ hb,ht,hd,Tag.cap_step _ ha ho]
lemma grow_active {r:Rg} {n:Nat} {h i a b:Int}
  (hr:r.active n h i) (ha:Bit a) (hb:Bit b)
  (hv:((r.tag h i).grow a b).valid):
  r.grow.active (n+1) (2*h+a) (2*i+b):=by
 obtain ⟨hg,hl,hu,_⟩:=hr
 rw [tag_grow _ _ _ hl ha hb,tag_valid] at hv
 refine ⟨grow_geom hg,?_,?_,hv⟩
 · rw [grow_ci];unfold Bit at ha;omega
 · rw [grow_ci,grow_p];unfold Bit at ha;omega
end Rg
def openTag (b:Int):Tag:=
 ⟨if b=1 then -1 else 1,1-b,-b,true⟩
namespace Rg
def fresh (h i b:Int):Rg:=⟨0,2*h+1,2*(i+b)⟩
lemma fresh_active {n:Nat} {h i b:Int}
  (hin:Ins n h i) (hb:Bit b) (hx:1<= i+b) (hl:i+b+2<= h):
  (fresh h i b).active (n+1) (2*h+1) (2*i+b):=by
 unfold Ins at hin
 simp only [active,Geometry,bias,ch,ci,p,fresh,Int.pow_zero,gap]
 rw [Int.pow_succ]
 unfold Bit at hb
 omega
lemma fresh_tag (h i:Int) {b:Int} (hb:Bit b):
  (fresh h i b).tag (2*h+1) (2*i+b)=openTag b:=by
 have ht:(fresh h i b).ci (2*h+1)=0:=by simp [fresh,ci]
 have hd:(2*i+b)-2*(i+b)=-b:=by omega
 simp only [tag,bias,ch,ht,openTag,Tag.mk.injEq,decide_true]
 simp only [Tag.clip,p,gap,
  fresh,Int.pow_zero,hd]
 unfold Bit at hb
 have he:2*i+b<2*(i+b)↔b=1:=by omega
 simp only [he,true_and,and_true]
 by_cases e:b=1
 · rw [if_pos e];omega
 · rw [if_neg e];omega
lemma active_inside {n:Nat} {r:Rg} {h i:Int} (hr:r.active n h i):
  Ins n h i:=by
 unfold active Geometry bias ch ci gap at hr
 have hp:=r.pos
 unfold Ins
 by_cases he:i< r.x
 · simp only [if_pos he] at hr;omega
 · simp only [if_neg he] at hr;omega
end Rg
end AEx
namespace AEx
open ADfa
abbrev Q:=Fin 17
def transition (q:Q) (a b:Int):Q:=
 match q.val with
 | 0 => if a=0 then (if b=0 then 0 else 1) else (if b=0 then 2 else 0)
 | 1 => if a=0 then (if b=0 then 1 else 1) else (if b=0 then 1 else 1)
 | 2 => if a=0 then (if b=0 then 3 else 2) else (if b=0 then 4 else 5)
 | 3 => if a=0 then (if b=0 then 1 else 1) else (if b=0 then 1 else 6)
 | 4 => if a=0 then (if b=0 then 7 else 8) else (if b=0 then 2 else 9)
 | 5 => if a=0 then (if b=0 then 10 else 1) else (if b=0 then 11 else 12)
 | 6 => if a=0 then (if b=0 then 1 else 1) else (if b=0 then 1 else 3)
 | 7 => if a=0 then (if b=0 then 1 else 1) else (if b=0 then 1 else 7)
 | 8 => if a=0 then (if b=0 then 6 else 4) else (if b=0 then 8 else 13)
 | 9 => if a=0 then (if b=0 then 0 else 1) else (if b=0 then 2 else 9)
 | 10 => if a=0 then (if b=0 then 14 else 1) else (if b=0 then 8 else 10)
 | 11 => if a=0 then (if b=0 then 15 else 11) else (if b=0 then 11 else 12)
 | 12 => if a=0 then (if b=0 then 16 else 1) else (if b=0 then 4 else 5)
 | 13 => if a=0 then (if b=0 then 14 else 1) else (if b=0 then 8 else 13)
 | 14 => if a=0 then (if b=0 then 10 else 1) else (if b=0 then 11 else 16)
 | 15 => if a=0 then (if b=0 then 1 else 1) else (if b=0 then 1 else 15)
 | _ => if a=0 then (if b=0 then 16 else 1) else (if b=0 then 4 else 14)
def seed:Dfa137 Q:=⟨0,transition⟩
def marked (q:Q) (b:Int):Bool:=
 if b=0 then q==5||q==14 else q==4
def mark (k:Nat) (h i b:Int):=marked (seed.read k h i) b
def loI (q:Q):Int:=if q=5\/q=6\/8<= q.val then 1 else 0
def loD (q:Q):Int:=
 if q=0 then 0 else if q=2 then 1 else if q=3\/q=5 then 2 else 3
def F (a:Fin 2):Int:=Int.ofNat a.val
lemma asFin {a:Int} (ha:Bit a): ∃ b:Fin 2,a=F b:=by
 unfold Bit at ha
 refine ⟨⟨a.toNat,by omega⟩,?_⟩
 change a=(a.toNat:Int)
 omega
lemma bound_table:∀ (q:Q) (a b:Fin 2),
  let w:=seed.next q (F a) (F b)
  w≠1->q≠1/\loI w<=2*loI q+F b/\loD w<=2*loD q+F a-F b:=by
 decide +kernel
lemma bound (k:Nat) (h i:Int) (hin:Ins k h i):
  let q:=seed.read k h i
  q≠1->loI q<= i/\loD q<= h-i:=by
 induction k generalizing h i with
 | zero =>
  simp only [Ins,Int.pow_zero] at hin
  rw [show h=0 by omega,show i=0 by omega]
  decide
 | succ k ih =>
  have hp:=ih (h/2) (i/2) ((splitInside _ _ _).mp hin)
  obtain ⟨a,ha⟩:=asFin (bit2 h)
  obtain ⟨b,hb⟩:=asFin (bit2 i)
  have ht:=bound_table (seed.read k (h/2) (i/2)) a b
  rw [Dfa137.read,ha,hb]
  dsimp only
  intro he
  obtain ⟨hz,h₁,h₂⟩:=ht he
  obtain ⟨hu,hv⟩:=hp hz
  omega
lemma mark_table:∀ (q:Q) (b:Fin 2),marked q (F b)=true ->
 q≠1/\1<= loI q+F b/\F b+2<= loD q:=by decide +kernel
lemma mark_bounds {k:Nat} {h i b:Int} (hi:Ins k h i) (hb:Bit b)
  (hm:mark k h i b=true):1<= i+b/\i+b+2<= h:=by
 obtain ⟨b,rfl⟩:=asFin hb
 obtain ⟨hn,hx,hy⟩:=mark_table _ b hm
 obtain ⟨ha,hc⟩:=bound _ _ _ hi hn
 omega
def PairOK (q r:Q):Bool:=
 match q.val with
 | 0 => r==0||r==1||r==2
 | 1 => r==0||r==1||r==10||r==14||r==16
 | 2 => r==0||r==1||r==3||r==5
 | 3 => r==1
 | 4 => r==0||r==1||r==6||r==12
 | 5 => r==4
 | 6 => r==1
 | 7 => r==1
 | 8 => r==7||r==13
 | 9 => r==2
 | 10 => r==8
 | 11 => r==9||r==15
 | 12 => r==11
 | 13 => r==8
 | 14 => r==4
 | 15 => r==1
 | _ => r==11
lemma pair_table:∀ q r:Q,PairOK q r=true->marked q 0=marked r 1 /\
  ∀ a b:Fin 2,PairOK (seed.next q (F a) (F b))
   (seed.next (if F b=0 then r else q) (F a) (1-F b))=true:=by
 decide +kernel
lemma consistent (k:Nat) (h i:Int):
  PairOK (seed.read k h i) (seed.read k h (i-1))=true:=by
 induction k generalizing h i with
 | zero => simp only [Dfa137.read];decide
 | succ k ih =>
  have hp:=ih (h/2) (i/2)
  obtain ⟨a,ha⟩:=asFin (bit2 h)
  obtain ⟨b,hb⟩:=asFin (bit2 i)
  have ht:=(pair_table _ _ hp).2 a b
  rw [← ha,← hb] at ht
  rw [Dfa137.read,Dfa137.read,show (i-1)%2=1-(i%2) by omega]
  by_cases e:i%2=0
  · rw [if_pos e] at ht
    rw [show (i-1)/2=i/2-1 by omega];exact ht
  · rw [if_neg e] at ht
    rw [show (i-1)/2=i/2 by omega];exact ht
lemma mark_shift (k:Nat) (h i:Int):
 mark k h i 0=mark k h (i-1) 1:=(pair_table _ _ (consistent k h i)).1
lemma mark_bit (k:Nat) (h i:Int) {b:Int} (hb:Bit b):
  mark k h i b=mark k h (i+b) 0:=by
 unfold Bit at hb
 rcases (show b=0\/b=1 by omega) with rfl|rfl
 · simp
 · rw [mark_shift,show i+1-1=i by omega]
def guardGrow (q:Tag) (a b:Int):Option Tag:=
 let t:=q.grow a b
 if t.valid then some t else none
def walker:Dfa137 (Q × Option Tag) where
 start:=(0,none)
 next q a b:=
  (seed.next q.1 a b,
   if a=1/\marked q.1 b=true then some (openTag b)
   else q.2.bind (fun t => guardGrow t a b))
def advance (r:Rg) (h i a b:Int):Option Rg:=
 if ((r.tag h i).grow a b).valid then some r.grow else none
def actual:Nat->Int->Int->Option Rg
 | 0,_,_ => none
 | n+1,h,i =>
  if Ins (n+1) h i then
   if h%2=1/\mark n (h/2) (i/2) (i%2)=true then some (Rg.fresh (h/2) (i/2) (i%2))
   else (actual n (h/2) (i/2)).bind (fun r => advance r (h/2) (i/2) (h%2) (i%2))
  else none
def coreR (n:Nat) (h i:Int):Option Rg:=
 (actual n h i).filter (fun r => decide (5<= r.depth h i))
lemma actual_active {n:Nat} {h i:Int} {r:Rg}
  (he:actual n h i=some r):r.active n h i:=by
 induction n generalizing h i r with
 | zero => simp [actual] at he
 | succ n ih =>
  rw [actual] at he
  split at he
  · rename_i hin
    split at he
    · rename_i hm
      obtain rfl:=Option.some.inj he
      have hp:=(splitInside _ _ _).mp hin
      obtain ⟨hl,hu⟩:=mark_bounds hp (bit2 i) hm.2
      have ht:=Rg.fresh_active hp (bit2 i) hl hu
      rwa [show 2*(h/2)+1=h by omega,show 2*(i/2)+i%2=i by omega] at ht
    · cases hx:actual n (h/2) (i/2) with
      | none => simp [hx] at he
      | some z =>
       simp only [hx,Option.bind] at he
       unfold advance at he
       split at he
       · rename_i hv
         obtain rfl:=Option.some.inj he
         have ht:=Rg.grow_active (ih hx) (bit2 h) (bit2 i) hv
         rwa [show 2*(h/2)+h%2=h by omega,show 2*(i/2)+i%2=i by omega] at ht
       · contradiction
  · contradiction
lemma core_iff {k:Nat} {H I:Int} {r:Rg}:
  coreR k H I=some r↔actual k H I=some r/\r.core H I:=by
 simp [coreR,Option.filter_eq_some_iff,Rg.core]
lemma crAct {k:Nat} {H I:Int} {r:Rg}
  (he:coreR k H I=some r):r.active k H I/\r.core H I:=
 ⟨actual_active (core_iff.mp he).1,(core_iff.mp he).2⟩
lemma walker_read (k:Nat) (H I:Int) (hin:Ins k H I):
  walker.read k H I=(seed.read k H I,(actual k H I).map (fun r => r.tag H I)):=by
 induction k generalizing H I with
 | zero => rfl
 | succ k ih =>
  rw [Dfa137.read,ih _ _ ((splitInside _ _ _).mp hin),Dfa137.read,actual,if_pos hin]
  simp only [walker,mark,Prod.mk.injEq,true_and]
  split
  · rename_i h₁
    erw [if_pos h₁]
    have ht:=Rg.fresh_tag (H/2) (I/2) (bit2 I)
    rw [show 2*(H/2)+1=H by omega,show 2*(I/2)+I%2=I by omega] at ht
    exact congrArg some ht.symm
  · rename_i h₂
    erw [if_neg h₂]
    cases hx:actual k (H/2) (I/2) with
    | none => rfl
    | some z =>
     have hh:=(actual_active hx).2.1
     have ht:=z.tag_grow (H/2) (I/2) hh (bit2 H) (bit2 I)
     rw [show 2*(H/2)+H%2=H by omega,show 2*(I/2)+I%2=I by omega] at ht
     change guardGrow (z.tag _ _) _ _=(advance z _ _ _ _).map _
     simp only [guardGrow,advance]
     split<;>simp [ht]
end AEx
namespace ABr
open Front137 AEx
def crAt (k:Nat) (h i:Int):=coreR k (row k h) (col i)
def mid (r:Rg) (i:Int):Prop:= -2<= col i-r.x/\col i-r.x<=1
def IsM (k:Nat) (h i:Int):Prop:= ∃ r,crAt k h i=some r/\mid r i
def IsC (k:Nat) (h i:Int):Prop:= ∃ r,crAt k h i=some r /\ ¬ mid r i
def HasM (k:Nat) (h i:Int):Prop:= ∃ a b:Int,Near h i a b/\IsM k a b
def HasC (k:Nat) (h i:Int):Prop:= ∃ a b:Int,Near h i a b/\IsC k a b
def HasE (k:Nat) (h i:Int):Prop:= ∃ a b:Int,Near h i a b/\crAt k a b=none
def AllC (k:Nat) (h i:Int):Prop:= ∀ a b:Int,Near h i a b->IsC k a b
def DCell (k:Nat) (h i:Int):Prop:=
 7<= h/\h<= size k-1/\0<= i/\i<= size k-2/\i-h<=3
def lX (r:Rg) (i:Int):=i-16*r.x
def lY (r:Rg) (h:Int):=h-16*r.lo+2
def lT (r:Rg) (s:Int):=s-32*r.lo+4
def rotH (r:Rg) (i:Int):=
 size r.k+2-(if lX r i<0 then -lX r i else lX r i)
structure Interp (V G:Nat->Gr):Prop where
 bg (k:Nat) (s h i:Int):DCell k h i->s<0->V k s h i=B s
 ext (k:Nat) (s h i:Int):DCell k h i->1<= row k h ->
  crAt k h i=none->V k s h i=eView k s h i
 rot (k:Nat) (s h i:Int) (r:Rg):crAt k h i=some r->¬ mid r i ->
  V k s h i=V r.k (lT r s) (rotH r i) (lY r h)
 band (k:Nat) (s h i:Int) (r:Rg):crAt k h i=some r->mid r i ->
  V k s h i=G r.k (lT r s-2*size r.k) (lY r h) (lX r i)
def CheckC:Prop:=
 ∀ {V G:Nat->Gr},Interp V G->∀ (k:Nat) (s h i:Int),
  (∀ l< k,∀ t a b:Int,-2<= t->Here l a b->stn (V l) t a b) ->
  -2<= s->Here k h i->AllC k h i->stn (V k) s h i
def CheckM (G:Nat->Gr):Prop:=
 ∀ {V:Nat->Gr},Interp V G->∀ (k:Nat) (s h i:Int),
  -2<= s->Here k h i->HasM k h i->stn (V k) s h i
def CBg (G:Nat->Gr):Prop:=
 ∀ (k:Nat) (t y x:Int),t < -192->0<= y->G k t y x=B t
end ABr
namespace AEC
open ABr ADfa AEx
def fromRegion (r:Rg) (H I:Int):Tile:=
 if -2<= I-r.x/\I-r.x<=1 then .M else
  let side:Int:=if I< r.x then -1 else 1
  let ci:=r.ci H
  let ch:=r.ch I
  let prev:=if ci=0 then ci else ci-1
  let sub:=block r.k
  .C (sub ch ci) (sub ch prev) (sub (ch-side) ci) (sub (ch-side) prev)
   side (decide (ci=0)) (min 7 (r.depth H I))
def view (k:Nat) (H I:Int):Tile:=
 match coreR k H I with
 | none => .E (block k H I)
 | some r => fromRegion r H I
def relative (a b c d:Tile):Int:=
 match a,b,c,d with
 | .E _,.E _,.C _ _ _ _ side _ _,.C .. => -side
 | _,_,_,_ =>0
def window (k:Nat) (H I:Int):Sq:=
 let a:=view k H I
 let b:=view k H (I+1)
 let c:=view k (H+1) I
 let d:=view k (H+1) (I+1)
 ⟨a,b,c,d,relative a b c d⟩
end AEC
namespace ABr
open Front137
def CheckCrossIH:Prop:=
 ∀ {V G:Nat->Gr},Interp V G->∀ (k:Nat) (s h i:Int),
  (∀ l< k,∀ t a b:Int,-2<= t->Here l a b->stn (V l) t a b) ->
  (∀ l< k,∀ t a:Int,-2<= t->2<= a->V l t a (-1)=B (t+a)) ->
  -2<= s->Here k h i->HasE k h i->HasC k h i->¬ HasM k h i->stn (V k) s h i
end ABr
namespace ADfa
open AEx Pck
def stamps:Nat:=0xc0201008a41c040080782e160b840c0100804520200804520202810182901014080c0501c0210958080a04030040201040800403008040201070101007008040201084ac0c010080402010080402e1e0b8583c170b0782e160d8703a1e0b8582a14098703a1e0b8582a140e8782e160a8782e160b84100d00838080600838520201804020a0401c020102018034f018040206084ac0201008080a04064ac04050203256070088004030082810010401c02010083ac261020180c01008040201b0e05026101806560c95d3ec381d0a85026120880052ba7d8703a1e0b054281309044161c0e8782e160a850261a7e0743c1f0b8582a1408201a08068380806070100c0100804212b0100c020100804020a0401c020100838020100804020100804020100804020100804020100810192b148080a04064ac520202810180502032562901014080c958a404050203006010401c021095d3c82200100c020803804020e02032574fb0984822003004020100842574fb0e05026120804020100828100d040340201008041c0403004020100840020102810040700804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804020100804520202810192b148080a04148080a04064ac5202028100e01084ae9e411000806010080414080681c0201008041c040300402290100c0201008200e01008040206008040201008040201008040204064ac520202810192b148080601050200e05020180202018040200010140802028100002018000400010040000
def tileSeed (s:Nat):AEx.Q:=
 ⟨((stamps >>> (9*s)) &&& 31)%17,Nat.mod_lt _ (by decide)⟩
def shortTag (s:Nat):Option Tag:=
 let n:=(stamps >>> (9*s+5)) &&& 15
 if n=0 then none else
  some (if n=15 then ⟨0,7,0,false⟩ else if n<8 then ⟨-1,(n:Int)-1,0,false⟩
   else ⟨1,(n:Int)-8,0,false⟩)
def stamp (s:Nat):=(tileSeed s,shortTag s)
def contract (q:Tag):Tag:=
 if 7<= q.g then ⟨0,7,0,false⟩ else ⟨q.side,q.g,0,false⟩
def shrink (q:AEx.Q × Option Tag):=(q.1,q.2.map contract)
lemma contract_next (q:Tag) {a b:Int} (ha:Bit a) (hb:Bit b):
  (guardGrow q a b).map contract=(guardGrow (contract q) a b).map contract:=by
 unfold Bit at ha hb
 by_cases e:7<= q.g
 · have hs (s:Tag) (he:7<= s.g):
     (guardGrow s a b).map contract=some ⟨0,7,0,false⟩:=by
    have hl:7<= (s.grow a b).g:=by
     simp only [Tag.grow]
     split<;>omega
    have hv:(s.grow a b).valid:=by
     unfold Tag.valid
     split<;>omega
    simp only [guardGrow,if_pos hv,Option.map,contract,if_pos hl]
   rw [hs q e,hs (contract q) (by simp [contract,e])]
 · simp only [contract,e,↓reduceIte,guardGrow,Tag.valid,Tag.grow]
   by_cases hc:q.side<0<;>simp only [hc,↓reduceIte]<;>split<;>rfl
lemma shrink_next (q:AEx.Q × Option Tag) {a b:Int} (ha:Bit a) (hb:Bit b):
  shrink (walker.next q a b)=shrink (walker.next (shrink q) a b):=by
 rcases q with ⟨p,_|t⟩
 · rfl
 simp only [shrink,walker,Prod.mk.injEq,true_and,Option.map_some]
 split
 · rfl
 · exact contract_next t ha hb
def tagDepth (t:Option Tag):=(t.map Tag.depth).getD 0
def coreShape (s:Nat):=
 let d:=tagDepth (shortTag s)
 decide ((tile s=65535↔5<= d)/\(tile s≠65535->depth (tile s)=d)) &&
 pairs fun a b => decide (stamp (tiles.next s a b)=shrink (walker.next (stamp s) a b))
lemma core_ok:allLt 10 519 coreShape=true:=by decide +kernel
lemma stamp_eq {k:Nat} {h i:Int} (hin:Ins k h i):
  stamp (tiles.read k h i)=shrink (walker.read k h i):=by
 induction k generalizing h i with
 | zero =>
  simp only [Dfa137.read]
  decide +kernel
 | succ k ih =>
  have hp:=(splitInside _ _ _).mp hin
  have hc:=lt_ok (by decide) core_ok (geo_invariant _ _ _ hp).1
  rw [coreShape,Bool.and_eq_true] at hc
  have he:=of_decide_eq_true (pair_ok hc.2 (bit2 h) (bit2 i))
  simp only [Int.toNat_of_nonneg (show 0<= h%2 by omega),
   Int.toNat_of_nonneg (show 0<= i%2 by omega),ih hp] at he
  rw [Dfa137.read,Dfa137.read,shrink_next _ (bit2 h) (bit2 i)]
  exact he
lemma seed_eq {k:Nat} {h i:Int} (hin:Ins k h i):
  seed.read k h i=tileSeed (tiles.read k h i):=by
 have ht:=stamp_eq hin
 rw [walker_read _ _ _ hin] at ht
 exact congrArg Prod.fst ht.symm
def actualDepth (k:Nat) (h i:Int):=
 ((actual k h i).map (fun r => r.depth h i)).getD 0
lemma depth_agree {k:Nat} {h i:Int} (hin:Ins k h i):
  (block k h i=65535↔5<= actualDepth k h i) /\
  (block k h i≠65535->depth (block k h i)=actualDepth k h i):=by
 have hc:=lt_ok (by decide) core_ok (geo_invariant _ _ _ hin).1
 rw [coreShape,Bool.and_eq_true] at hc
 have hd:=of_decide_eq_true hc.1
 have ht:=stamp_eq hin
 rw [walker_read _ _ _ hin] at ht
 have hl:shortTag (tiles.read k h i) =
   ((actual k h i).map fun r => r.tag h i).map contract:=congrArg Prod.snd ht
 have hd':tagDepth (shortTag (tiles.read k h i))=min 5 (actualDepth k h i):=by
  rw [hl]
  unfold actualDepth
  cases actual k h i with
  | none => rfl
  | some r =>
   have he:=r.tag_depth h i
   unfold Tag.depth at he
   simp only [tagDepth,Option.map,Option.getD,contract,Tag.depth]
   split<;>simp only<;>omega
 unfold block
 rw [hd'] at hd
 omega
lemma notHole {k:Nat} {h i:Int} (hin:Ins k h i):
  block k h i≠65535↔coreR k h i=none:=by
 rw [ne_eq,(depth_agree hin).1]
 unfold actualDepth coreR
 cases actual k h i with
 | none => simp
 | some r =>
  by_cases he:5<= r.depth h i<;>simp [Option.filter,he]
end ADfa
namespace ABr
open Front137 AEx
lemma smaller {k:Nat} {h i:Int} {r:Rg} (hc:crAt k h i=some r):r.k< k:=by
 obtain ⟨⟨⟨hk,hp,hl,hr⟩,_⟩,_⟩:=crAct hc
 have hz:=r.pos
 by_cases he:r.k=k
 · have:r.p=2^k:=by rw [Rg.p,he]
   omega
 omega
lemma core_bounds {k:Nat} {h i:Int} {r:Rg} (hc:crAt k h i=some r):
  DCell k h i/\0<= lY r h/\7<= r.lo/\90<= h-i:=by
 obtain ⟨ha,hb⟩:=crAct hc
 obtain ⟨_,hl,hh,hh',hi,hi',hv,_⟩:=Rg.depth_bounds ha hb
 unfold Rg.ci row at hv
 simp only [row,col] at hh hh' hi hi'
 unfold DCell size lY
 omega
lemma child_bounds {k:Nat} {h i:Int} {r:Rg}
  (hc:crAt k h i=some r) (hn:¬ mid r i):
  DCell r.k (rotH r i) (lY r h):=by
 obtain ⟨ha,hb⟩:=crAct hc
 obtain ⟨hp,_,hh,hh',hi,hi',hv,hw,_⟩:=Rg.depth_bounds ha hb
 unfold mid col at hn
 unfold Rg.ci Rg.ch Rg.gap row col at hw
 unfold Rg.ci row at hv
 simp only [row,col] at hh hh' hi hi'
 unfold DCell rotH size lY lX
 unfold Rg.p at hp hw
 split<;>omega
def prediction (G:Nat->Gr) (k:Nat) (s h i:Int):Bool:=
 match hc:crAt k h i with
 | none => eView k s h i
 | some r =>
  if -2<= col i-r.x/\col i-r.x<=1 then
   G r.k (lT r s-2*size r.k) (lY r h) (lX r i)
  else if lT r s<0 then B (lT r s)
  else prediction G r.k (lT r s) (rotH r i) (lY r h)
termination_by k
decreasing_by exact smaller hc
lemma background {G:Nat->Gr} (k:Nat) (s h i:Int)
  (hd:DCell k h i) (hs:s<0):rView (prediction G) k s h i=B s:=by
 obtain ⟨a,b,c,d,e⟩:=hd
 rw [rInside _ _ _ _ _ a b c d e,if_pos hs]
lemma predictions {G:Nat->Gr} (bg:CBg G):
  Interp (rView (prediction G)) G where
 bg:=background
 ext k s h i hd hr he:=by
  obtain ⟨a,b,c,d,e⟩:=hd
  rw [rInside _ _ _ _ _ a b c d e]
  split
  · have hg:s-32*(row k h+(ADfa.delay (lId k h i):Int))+4<0:=by omega
    simp only [eView,ACmp.point,if_pos hg]
    exact B_same (by omega)
  · rw [prediction]
    split
    · rfl
    · rename_i hq
      rw [he] at hq
      contradiction
 rot k s h i r hc hn:=by
  obtain ⟨⟨a,b,c,d,e⟩,_,hl,_⟩:=core_bounds hc
  obtain ⟨f,g,l,m,n⟩:=child_bounds hc hn
  rw [rInside _ _ _ _ _ a b c d e,rInside _ _ _ _ _ f g l m n]
  by_cases hs:s<0
  · rw [if_pos hs,if_pos (show lT r s<0 by unfold lT;omega)]
    exact B_same (by unfold lT;omega)
  rw [if_neg hs,prediction]
  unfold mid at hn
  split
  · rename_i hq
    rw [hc] at hq
    contradiction
  · rename_i hq
    rw [hc] at hq
    cases hq
    rw [if_neg hn]
 band k s h i r hc hm:=by
  obtain ⟨⟨a,b,c,d,e⟩,hy,hl,_⟩:=core_bounds hc
  rw [rInside _ _ _ _ _ a b c d e]
  split
  · have hp:0< size r.k:=(show 0< size r.k from by have:=(size_scale r.k).1;omega)
    rw [bg r.k _ _ _ (by unfold lT;omega) hy]
    exact B_same (by unfold lT;omega)
  · rw [prediction]
    unfold mid at hm
    split
    · rename_i hq
      rw [hc] at hq
      contradiction
    · rename_i hq
      rw [hc] at hq
      cases hq
      rw [if_pos hm]
end ABr
namespace ABr
open Front137
lemma Q_init_tab:∀ (t:Fin 2) (i:Fin 10) (h:Fin 8),
  (h.val:Int)-6<= i.val->(i.val:Int)+((h.val:Int)-6)<=3 ->
   Q ((t.val:Int)-2) i.val ((h.val:Int)-6)=B ((t.val:Int)-2):=by
 decide +kernel
lemma corner_step_tab:∀ (t:Fin 54) (i:Fin 9) (h:Fin 7),
  (h.val:Int)-5<= i.val->(i.val:Int)+((h.val:Int)-5)<=3 ->
   Step corner ((t.val:Int)-2) i.val ((h.val:Int)-5):=by
 unfold Step
 decide +kernel
lemma corner_seam_tab:∀ (t:Fin 54) (i:Fin 10) (h:Fin 8),
  (h.val:Int)-6<= i.val->2<= (i.val:Int)+((h.val:Int)-6) ->
   (i.val:Int)+((h.val:Int)-6)<=3 ->
   face corner ((t.val:Int)-2) i.val ((h.val:Int)-6) =
   face (refGrid P) ((t.val:Int)-2) i.val ((h.val:Int)-6):=by
 decide +kernel
end ABr
namespace ABr
open Front137
lemma face_box {X Y:Gr} {s t a b:Int} (h:∀ i j:Int,
  a<= i->i<= a+1->b<= j->j<= b+1->X s i j=Y t i j):
  face X s a b=face Y t a b:=by
 unfold face
 rw [h a b (by omega) (by omega) (by omega) (by omega),
  h (a+1) b (by omega) (by omega) (by omega) (by omega),
  h a (b+1) (by omega) (by omega) (by omega) (by omega),
  h (a+1) (b+1) (by omega) (by omega) (by omega) (by omega)]
lemma step_box {X Y:Gr} {s t a b:Int}
  (h:∀ i j:Int,a-1<= i->i<= a+1->b-1<= j->j<= b+1->X s i j=Y t i j)
  (h1:X (s+1) a b=Y (t+1) a b) (h2:X (s+2) a b=Y (t+2) a b)
  (hs:Step Y t a b):Step X s a b:=by
 have hf:∀ i j,a-1<= i->i<= a->b-1<= j->j<= b->face X s i j=face Y t i j:=by
  intro i j ha hb hc hd
  apply face_box
  intro u v hu hv hw hx
  exact h u v (by omega) (by omega) (by omega) (by omega)
 unfold Step
 rw [h1,h2,hf (a-1) (b-1) (by omega) (by omega) (by omega) (by omega),
  hf a b (by omega) (by omega) (by omega) (by omega),
  hf a (b-1) (by omega) (by omega) (by omega) (by omega),
  hf (a-1) b (by omega) (by omega) (by omega) (by omega)]
 exact hs
lemma ref_per_short (s i j:Int) (hs:46<= s) (hi:i<=10)
  (hj:-6<= j) (hj':j<=10):refGrid P (s+6) i j=refGrid P s i j:=by
 have hl (a h:Int) (ha:a<=10):
   low P (s+6-2*a) a h=low P (s-2*a) a h:=by
  have hsmall:small a=a:=by unfold small;split<;>omega
  unfold low
  rw [if_neg (by omega),if_neg (by omega),hsmall,
   show 2*a+(s+6-2*a)=s+6 by omega,show 2*a+(s-2*a)=s by omega,
   P_per _ _ _ hs]
 simp only [refGrid]
 split<;>split<;>apply hl<;>omega
lemma corner_per (s a b:Int) (hs:46<= s) (ha:-6<= a) (hb:-6<= b)
  (ha':a<=10) (hb':b<=10):corner (s+6) a b=corner s a b:=by
 have hu:max a b<=10:=by omega
 have hv:min a b<=10:=by omega
 have hw:-6<= min a b:=by omega
 have hr (j:Int):rowV P (s+6) j=rowV P s j:=by
  unfold rowV
  rw [if_neg (by omega),if_neg (show ¬s < -2 by omega),
   show s+6+2=s+2+6 by omega,low_per (s+2) 15 0 (by omega) (by omega),
   B_same (s:=s+6+j) (z:=s+j) (by omega)]
 simp only [corner,hr,ref_per_short s _ _ hs hu hw hv,Q_per s _ _ (by omega)]
lemma corner_step (s i j:Int) (hs:-2<= s) (hi:0<= i) (hj:-5<= j)
  (hji:j<= i) (hz:i+j<=3):Step corner s i j:=by
 refine extend6 (-2) (by decide) (fun t => Step corner t i j) ?_ ?_ s hs
 · intro t ht ht'
   obtain ⟨a,rfl⟩:=asShift 54 t ht (by omega)
   obtain ⟨u,rfl⟩:=asFin 9 i hi (by omega)
   obtain ⟨v,hv⟩:=asFin 7 (j+5) (by omega) (by omega)
   have he:j=(v.val:Int)-5:=by omega
   subst j
   exact corner_step_tab a u v hji hz
 · intro t ht he
   refine step_box ?_ ?_ ?_ he
   · intro a b ha ha' hb hb'
     apply corner_per<;>omega
   · rw [show t+6+1=t+1+6 by omega]
     apply corner_per<;>omega
   · rw [show t+6+2=t+2+6 by omega]
     apply corner_per<;>omega
lemma corner_seam (s i j:Int) (hs:-2<= s) (hj:-6<= j) (hji:j<= i)
  (hz:2<= i+j) (hz':i+j<=3):
  face corner s i j=face (refGrid P) s i j:=by
 refine extend6 (-2) (by decide) (fun t => face corner t i j=face (refGrid P) t i j)
  ?_ ?_ s hs
 · intro t ht ht'
   obtain ⟨a,rfl⟩:=asShift 54 t ht (by omega)
   obtain ⟨u,rfl⟩:=asFin 10 i (by omega) (by omega)
   obtain ⟨v,hv⟩:=asFin 8 (j+6) (by omega) (by omega)
   have he:j=(v.val:Int)-6:=by omega
   subst j
   exact corner_seam_tab a u v hji hz hz'
 · intro t ht he
   have hf:face corner (t+6) i j=face corner t i j:=by
    apply face_box
    intro a b ha ha' hb hb'
    apply corner_per<;>omega
   rw [hf,he]
   symm
   apply face_box
   intro a b ha ha' hb hb'
   apply ref_per_short<;>omega
lemma chambers_of_deep {R:Int->Gr} (h:Deep R):Chambers P Q (wrap R) where
 swap K s i j _ _:=wrap_swap R K s i j
 start K s i j _ hs hs' hc:=by
  rw [wrap_inside _ _ _ _ _ hc]
  split
  · rename_i hj
    unfold Chamber at hc
    obtain ⟨a,rfl⟩:=asShift 2 s hs (by omega)
    obtain ⟨u,rfl⟩:=asFin 10 i (by omega) (by omega)
    obtain ⟨v,hv⟩:=asFin 8 (j+6) (by omega) (by omega)
    have he:j=(v.val:Int)-6:=by omega
    rw [he]
    exact Q_init_tab a u v (by omega) (by omega)
  · rw [if_pos (by omega)]
 evolve K s i j hK hs hc:=by
  by_cases hj:j <= -6
  · exact h.evolve K s i j hK hs hc hj
  unfold Chamber at hc
  refine step_box ?_ ?_ ?_ (corner_step s i j hs (by omega) (by omega) (by omega) (by omega))
  · intro a b ha ha' hb hb'
    apply wrap_corner _ hK<;>omega
  · apply wrap_corner _ hK<;>omega
  · apply wrap_corner _ hK<;>omega
 left K s j _ _ _ hj:=wrap_left R K s j hj
 bottom K s i hK _ hi _:=wrap_bottom R K s i hK hi
 right K s j hK _ _ hj:=wrap_right R K s j hK hj
 top K s i j _ _ _ hi hj hc _:=wrap_top R K s i j hi hj hc
 cap K s i j _ _ hc hj:=by
  rw [wrap_inside _ _ _ _ _ hc,if_pos hj]
 seam K s i j hK hs hi hi' hji hz hz':=by
  by_cases hj:j <= -7
  · exact h.seam K s i j hK hs hi hi' hj hz hz'
  rw [← corner_seam s i j hs (by omega) hji hz hz']
  apply face_box
  intro a b ha ha' hb hb'
  apply wrap_corner _ hK<;>omega
end ABr
namespace ABr
open Front137
lemma grow {K:Int} (hk:Scale K):Scale (2*K):=by
 obtain ⟨hK,h8,k,he⟩:=hk
 refine ⟨by omega,by omega,k+1,?_⟩
 rw [Nat.pow_succ,he]
 omega
lemma small_ref {P:Gr} {s:Nat} (h:Small P s) {i j:Int}
  (hi:1<= i) (hj:j<= i+1) (lo:2<= i+j) (up:i+j<=5):
  D s i j=refGrid P s i j:=by
 have aux (a b:Int) (hb:0<= b) (hl:b<= a) (hu:a<= b+5):
   D s a b=low P (s-2*a) a (a-b):=by
  have eq:=h a (a-b) (by omega) (by omega) (by omega)
  rwa [show a-(a-b)=b by omega] at eq
 simp only [refGrid]
 by_cases hn:j<0
 · rw [if_pos hn,if_neg (show ¬ i < -j by omega),← D_neg_v s i j]
   exact aux _ _ (by omega) (by omega) (by omega)
 · rw [if_neg hn]
   split
   · rw [D_swap s j i]
     exact aux _ _ (by omega) (by omega) (by omega)
   · exact aux _ _ (by omega) (by omega) (by omega)
lemma match_extended {P Q:Gr} {W:Int->Gr} {t:Nat}
  (c:Chambers P Q W) (h:Stage P W t) (ih:∀ s< t,Stage P W s)
  {K:Int} (hk:Scale K) (hs:-2<= (t:Int)-2*K)
  (i j:Int) (hi:-1<= i) (hu:i<= K-1) (hj:-K<= j) (hj':j<= i) (hz:i+j<=5):
  D t (K+i) (K+j)=W K (t-2*K) i j:=by
 have hK:=hk.1
 have h8:=hk.2.1
 by_cases hl:i=-1
 · subst i
   rw [c.left _ _ _ hk hs hj hj',show K+(-1)=K-1 by omega]
   exact h.row _ _ hk hj hj'
 by_cases hb:j=-K
 · subst j
   rw [c.bottom _ _ _ hk hs (by omega) hu,show K + -K=0 by omega,D_zero_v _ _ (by omega)]
   exact B_same (by omega)
 by_cases hr:i=K-1
 · subst i
   rw [c.right _ _ _ hk hs hj (by omega),
     show K+(K-1)=2*K-1 by omega,show K+j=2*K+(j-K) by omega,
     h.row _ _ (grow hk) (by omega) (by omega)]
   unfold rowV
   rw [if_neg (show j-K ≠ -1 by omega)]
   split<;>split<;>first | omega | exact B_same (by omega)
 by_cases hd:i+j<=3
 · exact h.matchesW K i j hk (by unfold Chamber;omega) hs
 rw [c.top _ _ _ _ hk hs (by omega) (by omega) hj' (by omega) hz]
 by_cases ht:2*K<= (t:Int)
 · have hm:=small_ref (ih ((t:Int)-2*K).toNat (by omega)).small
    (i:=i) (j:=j) (by omega) (by omega) (by omega) hz
   rw [h.translates K i j hk (by unfold Copy;omega) ht,hm]
   rw [show (↑((t:Int)-2*K).toNat:Int)=(t:Int)-2*K by omega]
 · rw [exterior _ _ _ (by omega)]
   simp only [refGrid]
   split<;>split<;>simp only [low] <;>
    rw [if_pos (by omega)]<;>exact B_same (by omega)
lemma match_box {P Q:Gr} {W:Int->Gr} {t:Nat}
  (c:Chambers P Q W) (h:Stage P W t) (ih:∀ s< t,Stage P W s)
  {K:Int} (hk:Scale K) (hs:-2<= (t:Int)-2*K)
  (i j:Int) (hi:-1<= i) (hu:i<= K-1) (hj:-K<= j) (hj':j<= K-1) (hz:i+j<=5):
  D t (K+i) (K+j)=W K (t-2*K) i j:=by
 by_cases hy:j<= i
 · exact match_extended c h ih hk hs i j hi hu hj hy hz
 rw [D_swap t (K+j) (K+i),c.swap K _ i j hk hs]
 exact match_extended c h ih hk hs j i (by omega) hj' (by omega) (by omega) (by omega)
end ABr
namespace ABr
open Front137
lemma stepAt {X:Gr} {t:Nat} {K s i j:Int} (he:Step X s i j)
  (hm:D (t+1) (K+i) (K+j)=X (s+1) i j)
  (hf:∀ a b:Int,i-1<= a->a<= i+1->j-1<= b->b<= j+1 ->
    D t (K+a) (K+b)=X s a b):
  D (t+2) (K+i) (K+j)=X (s+2) i j:=by
 have hface (a b:Int) (ha:i-1<= a) (hai:a<= i)
   (hb:j-1<= b) (hbj:b<= j):F t (K+a) (K+b)=face X s a b:=by
  rw [F,face,show K+a+1=K+(a+1) by omega,show K+b+1=K+(b+1) by omega,
   hf a b ha (by omega) hb (by omega),hf (a+1) b (by omega) (by omega) hb (by omega),
   hf a (b+1) ha (by omega) (by omega) (by omega),
   hf (a+1) (b+1) (by omega) (by omega) (by omega) (by omega)]
 unfold Step at he
 rw [evolve,he,hm,show K+i-1=K+(i-1) by omega,show K+j-1=K+(j-1) by omega,
  hface (i-1) (j-1) (by omega) (by omega) (by omega) (by omega),
  hface i j (by omega) (by omega) (by omega) (by omega),
  hface i (j-1) (by omega) (by omega) (by omega) (by omega),
  hface (i-1) j (by omega) (by omega) (by omega) (by omega)]
lemma closeAt {P Q:Gr} {W:Int->Gr} (c:Chambers P Q W)
  {t:Nat} (st:Stage P W t) {K:Int} (hk:Scale K) (hs:-2<= (t:Int)-2*K)
  {a b:Int} (ha:-2<= a) (ha':a<=0) (hb:-3<= b) (hba:b<= a):
  D t (K+a) (K+b)=close P Q (t-2*K) a b:=by
 have h16:=hk.1
 have h8:=hk.2.1
 unfold close
 split
 · rename_i e
   subst a
   have he:small (K + -2)=14:=by
    rw [small,if_neg (by omega)]
    omega
   have hp:=st.small (K + -2) (-2-b) (by omega) (by omega) (by omega)
   rw [show K + -2-(-2-b)=K+b by omega,
    show (t:Int)-2*(K + -2)=(t:Int)-2*K+4 by omega] at hp
   rw [hp]
   simp only [low,he,show small 14=14 by decide]
 split
 · rename_i e
   subst a
   rw [show K + -1=K-1 by omega,st.row K b hk (by omega) hba,
    rowV,if_neg (by omega)]
 · have hch:Chamber K a b:=by unfold Chamber;omega
   rw [st.matchesW K a b hk hch hs,c.cap K _ a b hk hs hch (by omega)]
lemma nearAt {P Q:Gr} {W:Int->Gr} (c:Chambers P Q W)
  {t:Nat} (st:Stage P W t) {K:Int} (hk:Scale K) (hs:-2<= (t:Int)-2*K)
  {a b:Int} (ha:-2<= a) (ha':a<=0) (hb:-3<= b) (hb':b<=0):
  D t (K+a) (K+b)=near P Q (t-2*K) a b:=by
 unfold near
 split
 · apply closeAt c st hk hs<;>omega
 · rw [D_swap t (K+b) (K+a)]
   apply closeAt c st hk hs<;>omega
lemma showRow {P Q:Gr} {W:Int->Gr} (h:Tables P Q) (c:Chambers P Q W)
  (t:Nat) (ih:∀ t'< t,Stage P W t'):Row P t:=by
 intro K j hk hmin hmax
 have h16:=hk.1
 have h8:=hk.2.1
 obtain ⟨k,hk2⟩:=hk.2.2
 by_cases hout:(t:Int)-2*K < -2
 · rw [rowV,if_pos hout,exterior _ _ _ (by omega)]
   exact B_same (by omega)
 by_cases hinit:(t:Int)-2*K <= -1
 · let N:=2^(k+1)
   have hn:K=(N:Int):=hk2
   have hfront:D t (K-1) (K+j)=B ((t:Int)-2*K+j):=by
    rw [show K-1=↑(N-1:Nat) by omega]
    by_cases ht:(t:Int)-2*K=-2
    · rw [show t=2*(N-1) by omega,start_row k N rfl _ (by omega) (by omega)]
      exact B_same (by omega)
    · rw [show t=2*(N-1)+1 by omega,next_row k N rfl _ (by omega) (by omega)]
      exact (B_opp (by omega)).symm
   rw [hfront,rowV,if_neg hout]
   split
   · rw [h.first _ (by omega) hinit]
     exact B_same (by omega)
   · rfl
 obtain ⟨m,rfl⟩:∃ m,t=m+2:=⟨t-2,by omega⟩
 by_cases hj:-2<= j
 · have hb:=h.border ((m:Int)-2*K) j (by omega) hj hmax
   have hm:=nearAt c (ih (m+1) (by omega)) hk (by omega)
    (a:= -1) (b:=j) (by omega) (by omega) (by omega) (by omega)
   rw [show (↑(m+1:Nat):Int)-2*K=(m:Int)-2*K+1 by omega] at hm
   have ht:=stepAt hb hm (by
    intro a b ha ha' hb hb'
    exact nearAt c (ih m (by omega)) hk (by omega) (by omega) (by omega)
     (by omega) (by omega))
   rw [show K + -1=K-1 by omega,
    show (m:Int)-2*K+2=(↑(m+2:Nat):Int)-2*K by omega] at ht
   rw [ht,near,if_pos hmax,close,if_neg (by decide),if_pos rfl,rowV,if_neg hout]
 rw [rowV,if_neg hout,if_neg (by omega)]
 by_cases hv:K+j=0
 · rw [hv,D_zero_v _ _ (by omega)]
   exact B_same (by omega)
 have he (n:Nat) (a:Int) (hn:m<= n) (hn':n< m+2) (ha:-K<= a) (ha':a <= -2):
   D n (K-1) (K+a)=B ((n:Int)-2*K+a):=by
  rw [(ih n hn').row K a hk ha (by omega),rowV,if_neg (by omega),if_neg (by omega)]
 have hz:=quiet m (K-1) (K+j)
  (by
   rw [show K+j-1=K+(j-1) by omega,
    he m j (by omega) (by omega) (by omega) (by omega),
    he m (j-1) (by omega) (by omega) (by omega) (by omega)]
   exact together _ _ (by omega))
  (by
   rw [show K+j+1=K+(j+1) by omega,
    he m j (by omega) (by omega) (by omega) (by omega),
    he m (j+1) (by omega) (by omega) (by omega) (by omega)]
   exact together _ _ (by omega))
 rw [hz,he (m+1) j (by omega) (by omega) (by omega) (by omega)]
 exact (B_opp (by omega)).symm
lemma showCentral {P Q:Gr} {W:Int->Gr} (h:Tables P Q)
  (t:Nat) (ih:∀ t'< t,Stage P W t') (r:Row P t):Central P t:=by
 intro i j hj hji hi
 by_cases hi15:i=15
 · subst i
   have hk:Scale 16:=⟨by decide,by decide,3,by decide⟩
   have hr:=r 16 (j-16) hk (by omega) (by omega)
   rw [show (16:Int)-1=15 by decide,show 16+(j-16)=j by omega] at hr
   rw [hr,rowV]
   by_cases hj15:j=15
   · subst j
     split
     · rw [h.diag t (by omega) (by omega)]
       exact B_same (by omega)
     · rw [if_pos (by decide),low,if_neg (by omega),show small 15=15 by decide,
       show 2*15+((t:Int)-2*16+2)=(t:Int) by omega,show (15:Int)-0=15 by decide]
   · rw [h.edge t j (by omega) hj (by omega)]
     split
     · rw [if_pos (by omega)]
       exact B_same (by omega)
     · rw [if_neg (by omega),if_neg (by omega)]
       exact B_same (by omega)
 by_cases hi0:i=0
 · subst i
   rw [show j=0 by omega,D_origin,h.origin _ (by omega)]
 by_cases hj0:j=0
 · subst j
   rw [D_zero_v _ _ hi0,h.zero _ _ (by omega) (by omega) (by omega)]
 by_cases ht:t<=1
 · rw [exterior _ _ _ (by omega),h.start _ _ _ (by omega) (by omega) (by omega) hji (by omega)]
 obtain ⟨m,rfl⟩:∃ m,t=m+2:=⟨t-2,by omega⟩
 have he:=h.interior m i j (by omega) (by omega) hji (by omega)
 have hm:D (m+1) (0+i) (0+j)=P ((m:Int)+1) i j:=by
  rw [Int.zero_add,Int.zero_add,← show (↑(m+1:Nat):Int)=m+1 by omega]
  exact (ih (m+1) (by omega)).central i j hj hji hi
 have hs:=stepAt he hm (by
  intro a b ha ha' hb hb'
  rw [Int.zero_add,Int.zero_add]
  by_cases ba:b<= a
  · exact (ih m (by omega)).central a b (by omega) ba (by omega)
  · rw [D_swap m b a,h.swap m a b]
    exact (ih m (by omega)).central b a (by omega) (by omega) (by omega))
 rw [Int.zero_add,Int.zero_add,← show (↑(m+2:Nat):Int)=m+2 by omega] at hs
 exact hs
end ABr
namespace ABr
open Front137
variable {P Q:Gr} {W:Int->Gr}
lemma showMatches (c:Chambers P Q W) (t:Nat)
  (ih:∀ t'< t,Stage P W t'):Matches W t:=by
 intro K i j hk hd hs
 have hK:=hk.1
 by_cases ht:(t:Int)<2*K
 · rw [c.start _ _ _ _ hk hs (by omega) hd]
   have hx:=hd.1
   rw [exterior _ _ _ (by omega)]
   exact B_same (by omega)
 obtain _|_|t:=t
 · omega
 · omega
 have h0:-2<= (t:Int)-2*K:=by omega
 have hm:=(ih (t+1) (by omega)).matchesW K i j hk hd (by omega)
 rw [show (↑(t+1:Nat):Int)-2*K=↑t-2*K+1 by omega] at hm
 rw [show (↑(t+2:Nat):Int)-2*K=↑t-2*K+2 by omega]
 apply stepAt (c.evolve K _ i j hk h0 hd) hm
 intro a b ha ha' hb hb'
 unfold Chamber at hd
 apply match_box c (ih t (by omega)) (fun s hs => ih s (by omega)) hk h0 a b<;>omega
lemma move_row {K j:Int} (hk:Scale K) (hj:4<= K-1+j) (hj':j<= K-1)
  {t s:Nat} (hs:(s:Int)=(t:Int)-2*K) (ht:Row P t) (hr:Row P s):
  D t (K+(K-1)) (K+j)=D s (K-1) j:=by
 have hk1:=hk.1
 have hk8:=hk.2.1
 let v:=if j<0 then -j else j
 have hv:0<= v/\v<= K-1/\v%2=j%2/\(v=K-1↔j=K-1):=by
  unfold v
  split<;>omega
 have he:D s (K-1) j=D s (K-1) v:=by
  unfold v
  split
  · rw [D_neg_v]
  · rfl
 have target:=ht (2*K) (j-K) (grow hk) (by omega) (by omega)
 have source:=hr K (v-K) hk (by omega) (by omega)
 rw [show 2*K+(j-K)=K+j by omega] at target
 rw [show K+(v-K)=v by omega] at source
 rw [he,source,show K+(K-1)=2*K-1 by omega,target,
  show (s:Int)-2*K=↑t-2*(2*K) by omega]
 unfold rowV
 by_cases hx:j=K-1
 · rw [if_pos (show j-K=-1 by omega),if_pos (show v-K=-1 by omega)]
 · rw [if_neg (show j-K ≠ -1 by omega),if_neg (show v-K ≠ -1 by omega)]
   split
   · rfl
   · exact B_same (by omega)
lemma translated_pair {K:Int} (hk:Scale K) {t s:Nat} (hs:(s:Int)=(t:Int)-2*K)
  (ht:Translates t) (i j:Int) (hi:i<= K-1) (hj:j<= K-1) (hz:4<= i+j):
  D t (K+i) (K+j)=D s i j:=by
 have aux (x y:Int) (hx:x<= K-1) (hy:y<= x) (hxy:4<= x+y):
   D t (K+x) (K+y)=D s x y:=by
  rw [ht K x y hk ⟨hx,hy,hxy⟩ (by omega),show ((t:Int)-2*K).toNat=s by omega]
 by_cases h:j<= i
 · exact aux i j hi h hz
 rw [D_swap t (K+j) (K+i),D_swap s j i]
 exact aux j i hj (by omega) (by omega)
lemma move_seam (c:Chambers P Q W) {K:Int} (hk:Scale K)
  {t s:Nat} (hs:(s:Int)=(t:Int)-2*K) (h:Stage P W t)
  (ih:∀ t'< t,Stage P W t') (i j:Int) (hi:i<= K-2) (hj:j<= i)
  (lo:2<= i+j) (up:i+j<=3):
  F t (K+i) (K+j)=F s i j:=by
 have hk1:=hk.1
 have a (x y:Int) (hx:i<= x) (hx':x<= i+1) (hy:j<= y) (hy':y<= j+1):
   D t (K+x) (K+y)=W K s x y:=by
  rw [hs]
  apply match_box c h ih hk<;>omega
 have b (x y:Int) (hx:i<= x) (hx':x<= i+1) (hy:j<= y) (hy':y<= j+1):
   D s x y=refGrid P s x y:=by
  apply small_ref (ih s (by omega)).small<;>omega
 have trg:F t (K+i) (K+j)=face (W K) s i j:=by
  rw [F,face,show K+i+1=K+(i+1) by omega,show K+j+1=K+(j+1) by omega]
  rw [a i j (by omega) (by omega) (by omega) (by omega),
   a (i+1) j (by omega) (by omega) (by omega) (by omega),
   a i (j+1) (by omega) (by omega) (by omega) (by omega),
   a (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)]
 have src:F s i j=face (refGrid P) s i j:=by
  rw [F,face,b i j (by omega) (by omega) (by omega) (by omega),
   b (i+1) j (by omega) (by omega) (by omega) (by omega),
   b i (j+1) (by omega) (by omega) (by omega) (by omega),
   b (i+1) (j+1) (by omega) (by omega) (by omega) (by omega)]
 rw [trg,src]
 exact c.seam K s i j hk (by omega) (by omega) hi hj lo up
lemma move_face (c:Chambers P Q W) {K:Int} (hk:Scale K)
  {t s:Nat} (hs:(s:Int)=(t:Int)-2*K) (h:Stage P W t)
  (ih:∀ t'< t,Stage P W t') (i j:Int) (hi:i<= K-2) (hj:j<= K-2)
  (hz:2<= i+j):F t (K+i) (K+j)=F s i j:=by
 by_cases hd:i+j<=3
 · by_cases hy:j<= i
   · exact move_seam c hk hs h ih i j hi hy hz hd
   rw [F_swap t (K+j) (K+i),F_swap s j i]
   exact move_seam c hk hs h ih j i hj (by omega) (by omega) (by omega)
 have m:=translated_pair hk hs h.translates
 rw [F,F,show K+i+1=K+(i+1) by omega,show K+j+1=K+(j+1) by omega,
  m i j (by omega) (by omega) (by omega),
  m (i+1) j (by omega) (by omega) (by omega),
  m i (j+1) (by omega) (by omega) (by omega),
  m (i+1) (j+1) (by omega) (by omega) (by omega)]
end ABr
namespace ABr
open Front137
lemma scale_for (a:Int) (ha:16<= a):
  ∃ K:Int,Scale K/\K<= a/\a<2*K:=by
 have aux (n:Nat) (hn:16<= n):
   ∃ K:Int,Scale K/\K<= n/\(n:Int)<2*K:=by
  induction n using Nat.strongRecOn with
  | ind n ih =>
   by_cases h:n<32
   · exact ⟨16,⟨by decide,by decide,3,by decide⟩,by omega,by omega⟩
   obtain ⟨K,⟨hK,h8,k,hk⟩,h₁,h₂⟩:=ih (n/2) (by omega) (by omega)
   refine ⟨2*K,⟨by omega,by omega,k+1,?_⟩,by omega,by omega⟩
   rw [Nat.pow_succ _ (k+1),Int.natCast_mul,hk]
   omega
 have hh:=aux a.toNat (by omega)
 rwa [show (↑a.toNat:Int)=a by omega] at hh
lemma showSmall {P Q:Gr} {W:Int->Gr} (h:Tables P Q) (c:Chambers P Q W)
  (t:Nat) (ih:∀ t'< t,Stage P W t') (cen:Central P t)
  (hw:Matches W t) (ht:Translates t):Small P t:=by
 intro a m hm0 hm5 hma
 by_cases hg:(t:Int)-2*a<0
 · rw [exterior _ _ _ (by omega),low,if_pos hg]
   exact B_same (by omega)
 by_cases ha:a<16
 · have sm:small a=a:=by unfold small;split<;>omega
   rw [low,if_neg hg,sm,show 2*a+((t:Int)-2*a)=t by omega]
   exact cen _ _ (by omega) (by omega) (by omega)
 obtain ⟨K,hK,h₁,h₂⟩:=scale_for a (by omega)
 have h16:=hK.1
 have h8:=hK.2.1
 let i:=a-K
 let g:=(t:Int)-2*a
 have he:K+i=a:=by unfold i;omega
 have hj:K+(i-m)=a-m:=by omega
 have hs:small a=small (16+i):=by unfold small;split<;>split<;>omega
 have hn:0<= g:=by unfold g;omega
 have heq:low P g a m=low P g (16+i) m:=by simp only [low,hs]
 change D t a (a-m)=low P g a m
 rw [heq]
 by_cases hc:2*i-m<=3
 · have hch:Chamber K i (i-m):=by unfold Chamber;omega
   have hh:=hw K i (i-m) hK hch (by omega)
   rw [he,hj,c.cap K _ _ _ hK (by omega) hch (by omega),
    show (t:Int)-2*K=2*i+g by unfold g;omega,
    h.cap g i m hn (by omega) hm0 hm5 hc] at hh
   exact hh
 · have hcp:Copy K i (i-m):=by unfold Copy;omega
   have hh:=ht K i (i-m) hK hcp (by omega)
   have hsmall:=(ih ((t:Int)-2*K).toNat (by omega)).small i m hm0 hm5 (by omega)
   rw [he,hj,hsmall,show (↑((t:Int)-2*K).toNat:Int)-2*i=g by unfold g;omega] at hh
   rw [hh]
   by_cases hi:i<8
   · exact h.lift g i m hn (by omega) hi hm0 hm5 (by omega)
   · have sm:small i=small (16+i):=by unfold small;split<;>split<;>omega
     simp only [low,sm]
end ABr
namespace ABr
open Front137 R137
abbrev AxialPair (u g:Nat):Prop:=
 (!low P g u 0)=axis (g+2*u) (2*u) /\
 (low P g u 0&&low P ((g:Int)-2) ((u:Int)+1) 1&&low P ((g:Int)-2) ((u:Int)+1) 0) =
  axis (g+(2*u+1)) (2*u+1)
lemma axial_six (g x:Nat) (hg:10<= g):
  axis (g+6+x) x=axis (g+x) x:=by
 simp only [axis,show (g+6+x)%2=(g+x)%2 by omega,
  show g+6+x-x=g+6 by omega,show g+x-x=g by omega,slot,
  if_neg (show ¬g+6<10 by omega),if_neg (show ¬g<10 by omega),
  show (g+6-10)%6=(g-10)%6 by omega]
lemma axial_sixteen (g x:Nat) (hx:0< x):
  axis (g+(x+16)) (x+16)=axis (g+x) x:=by
 simp only [axis,if_neg (show x+16≠0 by omega),if_neg (show x≠0 by omega),
  show (x+16-1)%8=(x-1)%8 by omega,show g+(x+16)-(x+16)=g+x-x by omega]
lemma pair_late (u g:Nat) (hg:48<= g):
  AxialPair u g->AxialPair u (g+6):=by
 have late (s a h:Int) (hs:46<= s) (ha:0<= a):
   low P (s+6) a h=low P s a h:=by
  have hm:0<= small a:=by unfold small;split<;>omega
  simp only [low,if_neg (show ¬s+6<0 by omega),if_neg (show ¬s<0 by omega)]
  rw [show 2*small a+(s+6)=2*small a+s+6 by omega,P_per _ _ _ (by omega)]
 have hs:46<= (g:Int)-2:=by omega
 have hu:0<= (u:Int)+1:=by omega
 intro h
 simp only [AxialPair,show (↑(g+6:Nat):Int)=g+6 by omega,
  show (g:Int)+6-2=(g:Int)-2+6 by omega,
  late g u 0 (by omega) (by omega),late _ _ 1 hs hu,late _ _ 0 hs hu,
  axial_six g _ (by omega)]
 exact h
lemma pair_repeat (u g:Nat) (hu:8<= u):
  AxialPair u g->AxialPair (u+8) g:=by
 have move (s a h:Int) (ha:8<= a):
   low P s (a+8) h=low P s a h:=by
  have hm:small (a+8)=small a:=by unfold small;split<;>split<;>omega
  simp only [low,hm]
 have hx:8<= (u:Int)+1:=by omega
 intro h
 simp only [AxialPair,show (↑(u+8:Nat):Int)=u+8 by omega,
  show (u:Int)+8+1=(u:Int)+1+8 by omega,
  move _ u 0 (by omega),move _ _ 0 hx,move _ _ 1 hx,
  show 2*(u+8)=2*u+16 by omega,show 2*u+16+1=2*u+1+16 by omega,
  axial_sixteen g (2*u) (by omega),axial_sixteen g (2*u+1) (by omega)]
 exact h
lemma pair_table:∀ u:Fin 16,∀ g:Fin 54,AxialPair u.val g.val:=by
 decide +kernel
lemma all_pairs (u g:Nat):AxialPair u g:=by
 induction u using Nat.strongRecOn with
 | ind u ih =>
  by_cases hu:u<16
  · clear ih
    induction g using Nat.strongRecOn with
    | ind g step =>
     by_cases hg:g<54
     · exact pair_table ⟨u,hu⟩ ⟨g,hg⟩
     · have ht:=pair_late u (g-6) (by omega) (step (g-6) (by omega))
       rwa [show g-6+6=g by omega] at ht
  · have ht:=pair_repeat (u-8) g (by omega) (ih (u-8) (by omega))
    rwa [show u-8+8=u by omega] at ht
lemma axis_of_low (hp:LowProfile P):Prof cell:=by
 intro n x hx
 let u:=x/2
 let g:=n-x
 have d0:D (g+2*u) u u=low P g u 0:=by
  have h:=hp (g+2*u) u 0 (by omega) (by omega) (by omega)
  rwa [show (u:Int)-0=u by omega,show (↑(g+2*u:Nat):Int)-2*u=g by omega] at h
 change A n x 0=axis n x
 rcases show x=2*u\/x=2*u+1 by unfold u;omega with he|ho
 · rw [show n=g+2*u by unfold g;omega,he,
    show (↑(2*u:Nat):Int)=2*u by omega,axis_even,d0]
   exact (all_pairs u g).1
 · have d1:=hp (g+2*u) ((u:Int)+1) 1 (by omega) (by omega) (by omega)
   have d2:=hp (g+2*u) ((u:Int)+1) 0 (by omega) (by omega) (by omega)
   rw [show (u:Int)+1-1=u by omega,
    show (↑(g+2*u:Nat):Int)-2*(u+1)=(g:Int)-2 by omega] at d1
   rw [show (u:Int)+1-0=u+1 by omega,
    show (↑(g+2*u:Nat):Int)-2*(u+1)=(g:Int)-2 by omega] at d2
   rw [show n=g+2*u+1 by unfold g;omega,ho,
    show (↑(2*u+1:Nat):Int)=2*u+1 by omega,axis_odd,F_diag,d0,d1,d2,
    show g+2*u+1=g+(2*u+1) by omega]
   exact (all_pairs u g).2
end ABr
namespace ABr
open Front137
lemma showTranslates {P Q:Gr} {W:Int->Gr} (c:Chambers P Q W)
  (t:Nat) (ih:∀ t'< t,Stage P W t') (hr:Row P t):Translates t:=by
 intro K i j hk hd ht
 have hK:=hk.1
 obtain ⟨hi,hj,hs⟩:=hd
 by_cases he:i=K-1
 · subst i
   exact move_row hk hs hj (by omega) hr (ih _ (by omega)).row
 by_cases hz:(t:Int)<2*K+2
 · rw [exterior _ _ _ (by omega),exterior _ _ _ (by omega)]
   exact B_same (by omega)
 obtain ⟨m,rfl⟩:∃ m,t=m+2:=⟨t-2,by omega⟩
 let s:=((m:Int)-2*K).toNat
 have hs0:(s:Int)=(m:Int)-2*K:=by unfold s;omega
 rw [show ((↑(m+2:Nat):Int)-2*K).toNat=s+2 by omega]
 apply evolve_congr
 · have h1:=(ih (m+1) (by omega)).translates K i j hk ⟨hi,hj,hs⟩ (by omega)
   rwa [show ((↑(m+1:Nat):Int)-2*K).toNat=s+1 by omega] at h1
 intro a b ha ha' hb hb'
 rw [show K+i+a=K+(i+a) by omega,show K+j+b=K+(j+b) by omega]
 apply move_face c hk hs0 (ih m (by omega)) (fun n hn => ih n (by omega))<;>omega
lemma allStages {P Q:Gr} {W:Int->Gr}
  (h:Tables P Q) (c:Chambers P Q W) (t:Nat):Stage P W t:=by
 induction t using Nat.strongRecOn with
 | ind t ih =>
  have r:=showRow h c t ih
  have b:=showCentral h t ih r
  have w:=showMatches c t ih
  have d:=showTranslates c t ih r
  exact ⟨r,b,w,d,showSmall h c t ih b w d⟩
lemma profiles {P Q:Gr} {W:Int->Gr}
  (h:Tables P Q) (c:Chambers P Q W):LowProfile P:=
 fun t => (allStages h c t).small
lemma axis_of_chambers {W:Int->Gr} (c:Chambers P Q W):R137.Prof cell:=
 axis_of_low (profiles tables c)
end ABr
namespace ABr
open Front137
structure Cert (R:Nat->Gr):Prop where
 evolve (k:Nat) (s h i:Int): -2<= s->6<= h->h<= size k-1 ->
  0<= i->i<= size k-2->i-h<=3->stn (rView R k) s h i
 seam (k:Nat) (s h i:Int): -2<= s->7<= h->h<= size k-1 ->
  1<= i->i<= size k-2->2<= i-h->i-h<=3 ->
  rFace (rView R k) s h i =
   if s<2*i then B s else (sWord i (i-h)).testBit (s-2*i).toNat
lemma deep_of_cert {R:Nat->Gr} (c:Cert R):Deep (bySc R) where
 evolve K s i j hk hs hc hj:=by
  obtain ⟨k,rfl⟩:=scale_size hk
  unfold Chamber at hc
  rw [step_iff_stencil,show (fun t h a => wrap (bySc R) (size k) t a (-h))=rView R k
   from funext fun t => funext fun h => funext fun a => wrap_size R k t h a]
  exact c.evolve k s (-j) i hs (by omega) (by omega) (by omega) (by omega) (by omega)
 seam K s i j hk hs hi hi' hj hl hu:=by
  obtain ⟨k,rfl⟩:=scale_size hk
  rw [wrap_face,seam_ref s i j hj hl hu,← show i - -j=i+j by omega]
  exact c.seam k s (-j) i hs (by omega) (by omega) hi hi' (by omega) (by omega)
end ABr
namespace ABr.Seam
open Front137 ADfa ADfa.Pck ACmp
def envelope:Nat:=0x333333cccc33333333ccc333333333330c33ccc333a33333ccccccccccccccc333333333ccccccccccccccc3332c3333333333acccc3333333ccc333333333ccccc33333332cc333cccccca33333accccccccc33cccccca33333cccccccccc33
def phase (g:Int):=if g<10 then g else 10+g%2
def fits (i m g:Int) (b:Bool):Bool:=
 if g<0 then b == B g else
  let t:=24*(8*(m-2).toNat+(i%8).toNat)+2*(phase g).toNat
  if b then envelope.testBit (t+1) else !envelope.testBit t
def relevant (z:Shape) (c m:Int):Prop:=
 let r:=c+2-m-16*z.f
 0<= r/\r<=15/\(z.h0=true->9<= r)/\(z.i1=true->c<=14)
instance (z:Shape) (c m:Int):Decidable (relevant z c m):=by
 unfold relevant
 dsimp only
 infer_instance
def sample (z:Shape) (t:Nat) (v:Nat) (c m:Int):=
 if relevant z c m then fits c m (t-2*c-4+32*z.f)
  (v.testBit (18*(c+2-m-16*z.f).toNat+c.toNat))
 else true
def slice (id:Nat) (z:Shape) (t:Nat):Bool:=
 let v:=state (record id) t
 allLt 4 16 fun j => sample z t v (j+1) 2&&sample z t v (j+1) 3
def test (id:Nat) (z:Shape):Bool:=
 let r:=record id
 decide (delay id=0/\46<= cut r/\0< per r/\per r%2=0/\cut r+per r<=512) &&
  periodic r&&allLt 9 (cut r+per r) (slice id z)
def atTile (w:Nat):=
 let id:=tile w
 match shape id with
 | none => true
 | some z => if z.f<=1 then test id z else true
lemma checked:allLt 10 519 atTile=true:=by decide +kernel
end ABr.Seam
namespace ABr.Seam
open Front137 ADfa ADfa.Pck ACmp
lemma congr_fits {i j g f:Int} (m:Int) (b:Bool)
  (hc:i%8=j%8) (ht:g=f\/10<= g/\10<= f/\g%2=f%2):
  fits i m g b=fits j m f b:=by
 rcases ht with rfl|⟨ht,hu,he⟩
 · simp only [fits,hc]
 · simp only [fits,hc,if_neg (show ¬g<0 by omega),if_neg (show ¬f<0 by omega),
   phase,if_neg (show ¬g<10 by omega),if_neg (show ¬f<10 by omega),he]
lemma fits_bg (i m g s:Int) (hg:g<0) (hs:g%2=s%2):fits i m g (B s)=true:=by
 rw [fits,if_pos hg,B_same hs]
 simp
abbrev FitsFace (i m g:Int) (a b c d:Bool):Prop:=
 fits i m g a=true->fits (i+1) (m+1) (g-2) b=true ->
 fits i (m+1) g c=true->fits (i+1) (m+2) (g-2) d=true ->
 (a&&b&&c&&d)=(sWord i m).testBit g.toNat
lemma face_table:∀ x:Fin 8,∀ y:Fin 2,∀ t:Fin 14,∀ a b c d:Bool,
 FitsFace x.val (2+(y.val:Int)) t.val a b c d:=by decide +kernel
lemma faces (i m g:Int) (a b c d:Bool) (hl:2<= m) (hu:m<=3) (hg:0<= g):
  FitsFace i m g a b c d:=by
 let j:=i%8
 let t:=if g<12 then g else 12+g%2
 have hj:i%8=j%8:=by unfold j;omega
 have hj':(i+1)%8=(j+1)%8:=by omega
 have ht:g=t\/10<= g/\10<= t/\g%2=t%2:=by unfold t;split<;>omega
 have ht':g-2=t-2\/10<= g-2/\10<= t-2/\(g-2)%2=(t-2)%2:=by
  unfold t;split<;>omega
 have hw:sWord i m=sWord j m:=by
  simp only [sWord,hj,show i%4=j%4 by omega,show i%2=j%2 by omega]
 have ht0:0<= t/\t<14:=by unfold t;split<;>omega
 have hp:(sWord j m).testBit g.toNat=(sWord j m).testBit t.toNat:=by
  rcases ht with h|h
  · rw [h]
  · rw [seam_done _ _ _ (by omega),seam_done _ _ _ (by omega)]
 rw [FitsFace,congr_fits _ a hj ht,congr_fits _ b hj' ht',congr_fits _ c hj ht,
   congr_fits _ d hj' ht',hw,hp]
 have hf:=face_table ⟨j.toNat,by unfold j;omega⟩ ⟨(m-2).toNat,by omega⟩
  ⟨t.toNat,by omega⟩ a b c d
 simp only [show (↑j.toNat:Int)=j by unfold j;omega,
  show 2+(↑(m-2).toNat:Int)=m by omega,show (↑t.toNat:Int)=t by omega] at hf
 exact hf
lemma combine (i m g:Int) (a b c d:Bool) (hl:2<= m) (hu:m<=3)
  (ha:fits i m g a=true) (hb:fits (i+1) (m+1) (g-2) b=true)
  (hc:fits i (m+1) g c=true) (hd:fits (i+1) (m+2) (g-2) d=true):
  (a&&b&&c&&d)=if g<0 then B g else (sWord i m).testBit g.toNat:=by
 split
 · simp only [fits,if_pos (show g<0 by omega),if_pos (show g-2<0 by omega),
    beq_iff_eq,B_same (s:=g-2) (z:=g) (by omega)] at ha hb hc hd
   rw [ha,hb,hc,hd]
   cases B g<;>rfl
 · exact faces i m g a b c d hl hu (by omega) ha hb hc hd
lemma right_table:∀ m:Fin 3,∀ g:Fin 12,
 fits 7 (3+(m.val:Int)) g.val (B ((g.val:Int)+7-(3+(m.val:Int))))=true:=by decide +kernel
lemma fit_right (s i m:Int) (hi:i%8=7) (hl:3<= m) (hu:m<=5):
  fits i m (s-2*i) (if s<2*i then B s else B (s+(i-m)))=true:=by
 split
 · exact fits_bg _ _ _ _ (by omega) (by omega)
 · let g:=phase (s-2*i)
   have ht:s-2*i=g\/10<= s-2*i/\10<= g/\(s-2*i)%2=g%2:=by
    unfold g phase;split<;>omega
   have hg:0<= g/\g<12:=by unfold g phase;split<;>omega
   rw [congr_fits _ _ (show i%8=7%8 by omega) ht,
    B_same (s:=s+(i-m)) (z:=g+7-m) (by omega)]
   have ht':=right_table ⟨(m-3).toNat,by omega⟩ ⟨g.toNat,by omega⟩
   simp only [show 3+(↑(m-3).toNat:Int)=m by omega,show (↑g.toNat:Int)=g by omega] at ht'
   exact ht'
lemma corner_table:∀ u:Fin 36,
 fits 9 3 ((u.val:Int)-2-18) (Q ((u.val:Int)-2) 9 (-6))=true:=by decide +kernel
lemma fit_corner (s:Int) (hs:-2<= s):fits 9 3 (s-18) (Q s 9 (-6))=true:=by
 let t:=if s<28 then s else 28+(s-28)%6
 have ht:-2<= t/\t<34:=by unfold t;split<;>omega
 have hq:Qtime s=Qtime t:=by unfold t Qtime;split<;>split<;>first | rfl | split<;>omega
 have he:Q s 9 (-6)=Q t 9 (-6):=by simp only [Q,hq]
 have hp:s-18=t-18\/10<= s-18/\10<= t-18/\(s-18)%2=(t-18)%2:=by
  unfold t;split<;>omega
 rw [he,congr_fits _ _ rfl hp]
 have hh:=corner_table ⟨(t+2).toNat,by omega⟩
 simp only [show (↑(t+2).toNat:Int)-2=t by omega] at hh
 exact hh
lemma top_table:∀ u:Fin 8,∀ e:Fin 2,∀ g:Fin 36,
 fits (8+(u.val:Int)) (4+(e.val:Int)) g.val
  (low P g.val (8+(u.val:Int)) (4+(e.val:Int)))=true:=by decide +kernel
lemma fit_top (i m g:Int) (hi:8<= i) (hl:4<= m) (hu:m<=5):
  fits i m g (low P g i m)=true:=by
 by_cases hg:g<0
 · rw [low,if_pos hg]
   exact fits_bg _ _ _ _ hg rfl
 let j:=8+i%8
 let t:=if g<30 then g else 30+(g-30)%6
 have hj:i%8=j%8:=by unfold j;omega
 have ht:0<= t/\t<36:=by unfold t;split<;>omega
 have sm:small i=small j:=by unfold j small;split<;>split<;>omega
 have hu':8<= small j:=by unfold j small;split<;>omega
 have hp:g=t\/10<= g/\10<= t/\g%2=t%2:=by unfold t;split<;>omega
 have he:low P g i m=low P t j m:=by
  have hh:Ptime (2*small j+g)=Ptime (2*small j+t):=by
   unfold t Ptime;split<;>split<;>first | rfl | split<;>omega
  simp only [low,if_neg hg,if_neg (show ¬t<0 by omega),sm,P,hh]
 rw [he,congr_fits _ _ hj hp]
 have hh:=top_table ⟨(i%8).toNat,by omega⟩ ⟨(m-4).toNat,by omega⟩ ⟨t.toNat,by omega⟩
 simp only [show 8+(↑(i%8).toNat:Int)=j by unfold j;omega,
  show 4+(↑(m-4).toNat:Int)=m by omega,show (↑t.toNat:Int)=t by omega] at hh
 exact hh
end ABr.Seam
namespace ABr
open Front137
namespace Seam
open ADfa ADfa.Pck ACmp
lemma checked_at (k:Nat) (r c:Int) (hin:Ins k r c) (hf:0<= r-c)
  (hfu:r-c<=1):
  test (block k r c) ⟨decide (r=0),decide (r+1=2^k),decide (c=0),decide (c+1=2^k),
   r-c⟩=true:=by
 have hh:=lt_ok (by decide) checked (geo_invariant k r c hin).1
 have hs:=block_shape k r c hin (by omega)
 rw [Int.min_eq_right (by omega)] at hs
 unfold block at hs
 simp only [atTile,hs,if_pos hfu] at hh
 exact hh
lemma sample_fit {id:Nat} {z:Shape} (ok:test id z=true)
  (c m:Int) (hc:1<= c) (hcu:c<=16) (hl:2<= m) (hu:m<=3)
  (hrel:relevant z c m) (hf:0<= z.f) (t:Nat):
  fits c m ((t:Int)-2*c-4+32*z.f) (atCell id t (c+2-m-16*z.f).toNat c.toNat)=true:=by
 simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain ⟨⟨⟨_,hcut,hpos,heven,hbuf⟩,hper⟩,hw⟩:=ok
 let p:=per (record id)
 have hp:0< p:=hpos
 have he:p%2=0:=heven
 induction t using Nat.strongRecOn with
 | ind t ih =>
  by_cases ht:t< cut (record id)+p
  · have hv:=lt_ok (by omega) hw ht
    simp only [slice] at hv
    have hb:=lt_ok (by decide) hv (show (c-1).toNat<16 by omega)
    simp only [show (↑(c-1).toNat:Int)+1=c by omega,Bool.and_eq_true] at hb
    have hs:sample z t (state (record id) t) c m=true:=by
     rcases (show m=2\/m=3 by omega) with rfl | rfl
     · exact hb.1
     · exact hb.2
    rw [sample,if_pos hrel] at hs
    exact hs
  · have hh:cut (record id)<= t-p:=by omega
    have hr:=state_periodic hper (t-p) (by omega)
    rw [show t-p+per (record id)=t by change t-p+p=t;omega] at hr
    have ht':((t:Int)-2*c-4+32*z.f=(↑(t-p:Nat):Int)-2*c-4+32*z.f) \/
      (10<= (t:Int)-2*c-4+32*z.f/\10<= (↑(t-p:Nat):Int)-2*c-4+32*z.f /\
       ((t:Int)-2*c-4+32*z.f)%2=((↑(t-p:Nat):Int)-2*c-4+32*z.f)%2):=by omega
    rw [atCell,hr,congr_fits _ _ (show c%8=c%8 by rfl) ht']
    exact ih (t-p) (by omega)
lemma fit_point {id:Nat} {z:Shape} (ok:test id z=true)
  (c m:Int) (hc:1<= c) (hcu:c<=16) (hl:2<= m) (hu:m<=3)
  (hrel:relevant z c m) (hf:0<= z.f) (g:Int):
  fits c m (g-2*c-4+32*z.f) (point id g (c+2-m-16*z.f) c)=true:=by
 rw [point]
 split
 · have hr:0<= c+2-m-16*z.f:=hrel.1
   exact fits_bg _ _ _ g (by omega) (by omega)
 · have hh:=sample_fit ok c m hc hcu hl hu hrel hf g.toNat
   rwa [show (↑g.toNat:Int)=g by omega] at hh
lemma point_inner (k:Nat) (s h i:Int) (hh:7<= h) (hi:i<= size k-2)
  (hl:2<= i-h) (hu:i-h<=3):fits i (i-h) (s-2*i) (eView k s h i)=true:=by
 let R:=row k h
 let C:=col i
 let c:=locC i
 have he:R=(h+2)/16:=by unfold R row;unfold size at hi;omega
 have hc:C=(i-1)/16:=by unfold C col;omega
 have hcc:c=i-16*C:=rfl
 have hb:0<= R-C/\R-C<=1:=by omega
 have hc':1<= c/\c<=16:=by omega
 have hw:=checked_at k R C (inside_block k h i (by omega) hi) hb.1 hb.2
 have hd:delay (lId k h i)=0:=by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hw
  exact hw.1.1.1
 have hv:=fit_point hw c (i-h) hc'.1 hc'.2 hl hu (by
  simp only [relevant,decide_eq_true_eq];unfold size at hi;omega)
  hb.1 (s-32*R+4)
 simp only [show s-32*R+4-2*c-4+32*(R-C)=s-2*i by omega,
  show c+2-(i-h)-16*(R-C)=locR k h by change _=h-16*R+2;omega] at hv
 simp only [eView,hd,Int.natCast_zero,Int.add_zero]
 rw [congr_fits _ _ (show i%8=c%8 by omega) (Or.inl rfl)]
 exact hv
lemma vertex (k:Nat) (s h i:Int) (hs:-2<= s) (hh:6<= h) (hi:9<= i)
  (hi':i<= size k-1) (hl:2<= i-h) (hu:i-h<=5) (hc:i-h=2->i<= size k-2):
  fits i (i-h) (s-2*i) (rView eView k s h i)=true:=by
 by_cases hr:i=size k-1
 · rw [hr,raw_right _ _ _ _ (by omega),show 2*size k-2=2*(size k-1) by omega]
   have hv:=fit_right s (size k-1) (size k-1-h) (by unfold size;omega) (by omega) (by omega)
   rwa [show size k-1-(size k-1-h)=h by omega] at hv
 by_cases ht:4<= i-h
 · rw [raw_top _ _ _ _ _ (by omega) (by omega) ht]
   exact fit_top _ _ _ (by omega) ht hu
 by_cases hb:h=6
 · have he:i=9:=by omega
   subst h;subst i
   rw [raw_cap _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
   exact fit_corner s hs
 rw [rInside _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
 split
 · exact fits_bg _ _ _ _ (by omega) (by omega)
 · exact point_inner k s h i (by omega) (by omega) hl (by omega)
end Seam
lemma seamVerified:ChkSm:=by
 intro k s h i hs hh _ _ hi hl hu
 have ha:=Seam.vertex k s h i hs (by omega) (by omega) (by omega) hl (by omega) (by omega)
 have hb:=Seam.vertex k s h (i+1) hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 have hc:=Seam.vertex k s (h-1) i hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 have hd:=Seam.vertex k s (h-1) (i+1) hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
 rw [show i+1-h=i-h+1 by omega,show s-2*(i+1)=s-2*i-2 by omega] at hb
 rw [show i-(h-1)=i-h+1 by omega] at hc
 rw [show i+1-(h-1)=i-h+2 by omega,show s-2*(i+1)=s-2*i-2 by omega] at hd
 have ht:=Seam.combine i (i-h) (s-2*i) _ _ _ _ hl hu ha hb hc hd
 simp only [show (s-2*i<0)↔(s<2*i) by omega,
  B_same (s:=s-2*i) (z:=s) (by omega)] at ht
 exact ht
end ABr
namespace ABr
open Front137 AEx
lemma predict_outside (G:Nat->Gr) (k:Nat) (s h i:Int)
  (hs:-2<= s) (hh:5<= h) (hi:-1<= i) (hc:crAt k h i=none):
  rView (prediction G) k s h i=rView eView k s h i:=by
 have he:prediction G k s h i=eView k s h i:=by
  rw [prediction]
  split
  · rfl
  · rename_i hw
    rw [hc] at hw
    contradiction
 rw [raw_lookup _ _ _ _ _ hs hh hi,raw_lookup eView _ _ _ _ hs hh hi,he]
lemma predict_wall (G:Nat->Gr) (k:Nat) (s h i:Int)
  (hs:-2<= s) (hh:7<= h) (_hi:1<= i) (hl:2<= i-h):
  rFace (rView (prediction G) k) s h i=rFace (rView eView k) s h i:=by
 have he (a b:Int) (ha:h-1<= a) (ha':a<= h) (hb:i<= b):
   rView (prediction G) k s a b=rView eView k s a b:=by
  apply predict_outside _ _ _ _ _ hs (by omega) (by omega)
  cases hn:crAt k a b with
  | none => rfl
  | some r => have hd:=(core_bounds hn).2.2.2;omega
 simp only [rFace,he h i (by omega) (by omega) (by omega),
  he h (i+1) (by omega) (by omega) (by omega),he (h-1) i (by omega) (by omega) (by omega),
  he (h-1) (i+1) (by omega) (by omega) (by omega)]
lemma predict_exterior (G:Nat->Gr) (k:Nat) (s h i:Int)
  (hs:-2<= s) (hh:Here k h i) (he:∀ a b,Near h i a b->crAt k a b=none)
  (hw:stn (rView eView k) s h i):stn (rView (prediction G) k) s h i:=by
 have hb (t a b:Int) (ht:s<= t) (ha:h-1<= a) (ha':a<= h+1)
   (hc:i-1<= b) (hc':b<= i+1):
   rView (prediction G) k t a b=rView eView k t a b:=by
  unfold Here at hh
  exact predict_outside _ _ _ _ _ (by omega) (by omega) (by omega) (he a b ⟨ha,ha',hc,hc'⟩)
 simp (disch:=omega) only [stn,hb]
 exact hw
lemma predict_rule {G:Nat->Gr} (bg:CBg G)
  (he:CheckE) (hc:CheckC) (hx:CheckCrossIH) (hm:CheckM G)
  (hb:∀ k H I,ADfa.Ins k H I ->
   (coreR k H I=none↔ADfa.block k H I≠65535))
  (k:Nat): ∀ s h i:Int,-2<= s->Here k h i->stn (rView (prediction G) k) s h i:=by
 induction k using Nat.strongRecOn with
 | ind k ih =>
  intro s h i hs hd
  have hg:=predictions bg
  by_cases hM:HasM k h i
  · exact hm hg k s h i hs hd hM
  by_cases hC:HasC k h i
  · by_cases hE:HasE k h i
    · exact hx hg k s h i ih (fun l _ t a ht ha => raw_left _ l t a ha ht) hs hd hE hC hM
    apply hc hg k s h i ih hs hd
    intro a b ha
    cases hr:crAt k a b with
    | none => exact (hE ⟨a,b,ha,hr⟩).elim
    | some r => exact ⟨r,hr,fun hn => hM ⟨a,b,ha,r,hr,hn⟩⟩
  have hn:∀ a b,Near h i a b->crAt k a b=none:=by
   intro a b ha
   cases hr:crAt k a b with
   | none => rfl
   | some r =>
    by_cases hm':mid r b
    · exact (hM ⟨a,b,ha,r,hr,hm'⟩).elim
    · exact (hC ⟨a,b,ha,r,hr,hm'⟩).elim
  apply predict_exterior _ _ _ _ _ hs hd hn
  apply he k s h i hs hd
  intro a b ha
  have hin:ADfa.Ins k (row k a) (col b):=by
   have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
   unfold Here size at hd
   unfold Near at ha
   unfold ADfa.Ins row col
   omega
  exact (hb _ _ _ hin).mp (hn a b ha)
lemma complete {G:Nat->Gr} (bg:CBg G)
  (he:CheckE) (hc:CheckC) (hx:CheckCrossIH) (hm:CheckM G) (hs:ChkSm)
  (hb:∀ k H I,ADfa.Ins k H I ->
   (coreR k H I=none↔ADfa.block k H I≠65535)):
  R137.Prof cell:=by
 apply axis_of_chambers (W:=wrap (bySc (prediction G)))
 apply chambers_of_deep
 apply deep_of_cert
 constructor
 · intro k s h i ht hh hh' hi hi' hz
   exact predict_rule bg he hc hx hm hb k s h i ht ⟨hh,hh',hi,hi',hz⟩
 · intro k s h i ht hh hh' hi hi' hl hu
   rw [predict_wall _ _ _ _ _ ht hh hi hl]
   exact hs k s h i ht hh hh' hi hi' hl hu
lemma completeChecks {G:Nat->Gr} (bg:CBg G)
  (he:CheckE) (hc:CheckC) (hx:CheckCrossIH) (hm:CheckM G):
  R137.Prof cell:=
 complete bg he hc hx hm seamVerified (fun _ _ _ hin => (ADfa.notHole hin).symm)
end ABr
namespace AEx
open ADfa
def Live (q:Q) (s:Tag):Prop:=
 q=1 \/
 (s.side=-1/\s.g=0/\(q=0\/q=9)) \/
 (s.side=1/\((s.g=1/\q=11)\/q=15))
lemma live_table:∀ q:Q,∀ b:Fin 2,marked q (F b)=true ->
  Live (seed.next q 1 (F b)) (openTag (F b)):=by
 unfold Live
 decide +kernel
lemma live_grow {q:Q} {s:Tag} {a b:Int}
  (hl:Live q s) (ha:Bit a) (hb:Bit b) (hv:(s.grow a b).valid):
  Live (seed.next q a b) (s.grow a b):=by
 unfold Bit at ha hb
 unfold Tag.valid at hv
 rcases hl with rfl|⟨hx,hy,hq⟩|⟨hx,hy⟩
 · left;change transition 1 a b=1
   have ht:∀ a b:Fin 2,transition 1 (F a) (F b)=1:=by decide
   obtain ⟨c,ec⟩:=asFin (show Bit a from ha)
   obtain ⟨d,ed⟩:=asFin (show Bit b from hb)
   rw [ec,ed];exact ht _ _
 · rcases hq with rfl|rfl <;>
   rcases (show a=0\/a=1 by omega) with rfl|rfl <;>
   rcases (show b=0\/b=1 by omega) with rfl|rfl <;>
   simp only [Live,seed,Tag.grow,hx,hy] at hv ⊢<;>first | decide | omega
 · rcases hy with ⟨hg,rfl⟩ | rfl
   · rcases (show a=0\/a=1 by omega) with rfl|rfl <;>
     rcases (show b=0\/b=1 by omega) with rfl|rfl <;>
     simp only [Live,seed,Tag.grow,hx,hg] at hv ⊢<;>first | decide | omega
   · rcases (show a=0\/a=1 by omega) with rfl|rfl <;>
     rcases (show b=0\/b=1 by omega) with rfl|rfl <;>
     simp only [Live,seed,Tag.grow,hx]<;>first | left;decide | right;right;exact ⟨True.intro,Or.inr (by decide)⟩
lemma live_closed {q:Q} {s:Tag} (hl:Live q s) (b:Int):
  marked q b=false:=by
 rcases hl with rfl|⟨_,_,rfl|rfl⟩|⟨_,⟨_,rfl⟩|rfl⟩ <;>
  unfold marked<;>split<;>decide
lemma actual_live {k:Nat} {h i:Int} {r:Rg}
  (he:actual k h i=some r):Live (seed.read k h i) (r.tag h i):=by
 induction k generalizing h i r with
 | zero => simp [actual] at he
 | succ n ih =>
  rw [Dfa137.read]
  rw [actual] at he
  split at he
  · split at he
    · rename_i hm
      obtain rfl:=Option.some.inj he
      have hx:=Rg.fresh_tag (h/2) (i/2) (bit2 i)
      rw [show 2*(h/2)+1=h by omega,show 2*(i/2)+i%2=i by omega] at hx
      rw [hx,hm.1]
      obtain ⟨b,hb⟩:=asFin (bit2 i)
      rw [hb]
      apply live_table
      rw [← hb];exact hm.2
    · cases hx:actual n (h/2) (i/2) with
      | none => simp [hx] at he
      | some z =>
       simp only [hx,Option.bind,advance] at he
       split at he
       · rename_i hv
         obtain rfl:=Option.some.inj he
         have ht:=live_grow (ih hx) (bit2 h) (bit2 i) hv
         rw [Rg.tag_grow _ _ _ (actual_active hx).2.1 (bit2 h) (bit2 i),
          show 2*(h/2)+h%2=h by omega,show 2*(i/2)+i%2=i by omega] at ht
         exact ht
       · contradiction
  · contradiction
lemma fresh_fill {k:Nat} {h i b h' i':Int} (hb:Bit b)
  (hm:mark k h i b=true)
  (hv:(Rg.fresh h i b).active (k+1) h' i'):
  actual (k+1) h' i'=some (Rg.fresh h i b):=by
 rw [actual,if_pos (Rg.active_inside hv)]
 simp only [Rg.active,Rg.fresh,Rg.ci,Rg.bias,Rg.ch,Rg.p,
  Int.pow_zero,Rg.gap] at hv
 have e:h'=2*h+1:=by omega
 have f:i'/2+i'%2=i+b:=by
  omega
 have hm':mark k (h'/2) (i'/2) (i'%2)=true:=by
  rw [show h'/2=h by omega,mark_bit k h (i'/2) (bit2 i'),f,← mark_bit k h i hb]
  exact hm
 rw [if_pos ⟨show h'%2=1 by omega,hm'⟩]
 simp only [Rg.fresh,f,show h'/2=h by omega]
lemma shrink {r:Rg} {n:Nat} {h i:Int} (hg:r.Geometry n)
  (hv:r.grow.active (n+1) h i):r.active n (h/2) (i/2):=by
 simp only [Rg.active,Rg.ci,Rg.bias,Rg.ch,Rg.gap,Rg.grow_p] at hv
 simp only [Rg.grow] at hv
 refine ⟨hg,?_,?_,?_⟩
 · unfold Rg.ci;omega
 · unfold Rg.ci;omega
 · unfold Rg.bias Rg.ch Rg.ci Rg.gap
   by_cases he:i<2*r.x
   · omega
   · omega
lemma actual_fill {k:Nat} {h i h' i':Int} {r:Rg}
  (he:actual k h i=some r) (hv:r.active k h' i'):
  actual k h' i'=some r:=by
 induction k generalizing h i h' i' r with
 | zero => simp [actual] at he
 | succ n ih =>
  rw [actual] at he
  split at he
  · split at he
    · rename_i hm
      obtain rfl:=Option.some.inj he
      exact fresh_fill (bit2 i) hm.2 hv
    · cases hx:actual n (h/2) (i/2) with
      | none => simp [hx] at he
      | some z =>
       simp only [hx,Option.bind,advance] at he
       split at he
       · obtain rfl:=Option.some.inj he
         have hp:=shrink (actual_active hx).1 hv
         have hy:=ih hx hp
         have hm:mark n (h'/2) (i'/2) (i'%2)=false:=
          live_closed (actual_live hy) _
         rw [actual,if_pos (Rg.active_inside hv),
          if_neg (show ¬(h'%2=1/\mark n (h'/2) (i'/2) (i'%2)=true) by simp [hm])]
         simp only [hy,Option.bind,advance]
         rw [Rg.tag_grow _ _ _ hp.2.1 (bit2 h') (bit2 i'),
          show 2*(h'/2)+h'%2=h' by omega,show 2*(i'/2)+i'%2=i' by omega,
          if_pos ((Rg.tag_valid _ _ _).mpr hv.2.2.2)]
       · contradiction
  · contradiction
lemma Rg.near {n:Nat} {r:Rg} {H I H' I':Int}
  (hr:r.active n H I) (hc:r.core H I)
  (hh:Off (H'-H)) (hi:Off (I'-I)) (hl:r.lo<= H'):
  r.active n H' I':=by
 have hp:=Rg.depth_bounds hr hc
 unfold Off at hh hi
 simp only [Rg.ci,Rg.ch,Rg.gap] at hp
 refine ⟨hr.1,?_,?_,?_⟩
 · unfold Rg.ci;omega
 · unfold Rg.ci;omega
 · unfold Rg.bias Rg.ci Rg.ch Rg.gap
   by_cases he:I< r.x
   · simp only [if_pos he] at hp;omega
   · simp only [if_neg he] at hp;omega
lemma actual_neighbor {n:Nat} {r r':Rg} {H I H' I':Int}
  (h:actual n H I=some r) (h':actual n H' I'=some r')
  (hc:r.core H I) (hc':r'.core H' I')
  (hh:Off (H'-H)) (hi:Off (I'-I)):r=r':=by
 have hr:=actual_active h
 have hr':=actual_active h'
 by_cases he:H<= H'
 · have ht:=hr.2.1
   unfold Rg.ci at ht
   have hd:=actual_fill h (Rg.near hr hc hh hi (by omega))
   exact Option.some.inj (hd.symm.trans h')
 · have ht:=hr'.2.1
   unfold Rg.ci at ht
   unfold Off at hh hi
   have hd:=actual_fill h' (Rg.near hr' hc'
    (show Off (H-H') by unfold Off;omega) (show Off (I-I') by unfold Off;omega) (by omega))
   exact Option.some.inj (h.symm.trans hd)
lemma core_neighbor {k:Nat} {H I H' I':Int} {r r':Rg}
  (he:coreR k H I=some r) (he':coreR k H' I'=some r')
  (hh:Off (H'-H)) (hi:Off (I'-I)):r=r':=
 actual_neighbor (core_iff.mp he).1 (core_iff.mp he').1
  (core_iff.mp he).2 (core_iff.mp he').2 hh hi
end AEx
namespace ABr
open ADfa AEx Front137
lemma coreAt_neighbor {k:Nat} {h i h' i':Int} {r r':Rg}
  (ha:crAt k h i=some r) (hb:crAt k h' i'=some r') (hn:Near h i h' i'):
  r=r':=by
 apply core_neighbor ha hb
 · unfold Off row;unfold Near at hn;omega
 · unfold Off col;unfold Near at hn;omega
lemma allC_near {k:Nat} {h i:Int} {r:Rg}
  (ha:crAt k h i=some r) (hc:AllC k h i) {a b:Int} (hn:Near h i a b):
  crAt k a b=some r /\ ¬ mid r b:=by
 obtain ⟨r',hb,hm⟩:=hc a b hn
 have e:=coreAt_neighbor ha hb hn
 subst r'
 exact ⟨hb,hm⟩
lemma core_scale {k:Nat} {h i:Int} {r:Rg} (ha:crAt k h i=some r):
  r.k< k:=by
 obtain ⟨hr,_⟩:=crAct ha
 obtain ⟨hk,hb,hx,hl⟩:=hr.1
 have hp:=r.pos
 apply Classical.byContradiction
 intro hq
 rw [← show r.k=k by omega] at hb
 unfold Rg.p at *
 omega
lemma core_Y {k:Nat} {h i:Int} {r:Rg} (ha:crAt k h i=some r):
  0<= lY r h:=by
 have hh:=(crAct ha).1.2.1
 unfold Rg.ci row at hh
 unfold lY;omega
lemma in_child {k:Nat} {h i:Int} {r:Rg} (ha:crAt k h i=some r)
  (hm:¬ mid r i):
  98<= rotH r i/\rotH r i<= size r.k-30 /\
  0<= lY r h/\lY r h<= rotH r i-83:=by
 obtain ⟨hr,hc⟩:=crAct ha
 have hh:=Rg.depth_bounds hr hc
 have hx:=hr.1.2.2.1
 have ht:row k h=(h+2)/16:=by unfold row at *;omega
 have hi:col i=(i-1)/16:=by unfold col at *;omega
 rw [ht,hi] at hh
 unfold mid at hm;rw [hi] at hm
 simp only [Rg.ch,Rg.gap,Rg.ci,Rg.p] at hh
 unfold Rg.p at hx
 unfold rotH size lY lX
 by_cases hi:(i-1)/16< r.x
 · simp only [if_pos hi] at hh;omega
 · simp only [if_neg hi] at hh;omega
lemma pre_step {V G:Nat->Gr} (hv:Interp V G) (k:Nat) (s h i:Int)
  (hs:s < -2) (_hh:98<= h) (hl:h<= size k-30)
  (hi:1<= i) (he:i<= h-83):stn (V k) s h i:=by
 have cell (t a b:Int) (ht:t<= s+2) (hn:Near h i a b):
   V k t a b=B t:=hv.bg _ _ _ _ (by unfold DCell;unfold Near at hn;omega) (by omega)
 unfold stn
 rw [cell (s+2) h i (by omega) (by unfold Near;omega),
   cell (s+1) h i (by omega) (by unfold Near;omega)]
 have close (a b:Int) (hn:Near h i a b):=cell s a b (by omega) hn
 rw [close (h-1) (i-1) (by unfold Near;omega),
   close (h-1) i (by unfold Near;omega),close (h-1) (i+1) (by unfold Near;omega),
   close h (i-1) (by unfold Near;omega),close h i (by unfold Near;omega),
   close h (i+1) (by unfold Near;omega),close (h+1) (i-1) (by unfold Near;omega),
   close (h+1) i (by unfold Near;omega),close (h+1) (i+1) (by unfold Near;omega),
   B_same (s:=s+2) (z:=s) (by omega),B_opp (s:=s+1) (z:=s) (by omega)]
 cases B s<;>rfl
lemma rule_flip (a b c d e f g h i j:Bool):
  ABit.rule a b c d e f g h i j=ABit.rule a d g b e h c f i j /\
  ABit.rule a b c d e f g h i j=ABit.rule c f i b e h a d g j:=by
 revert a b c d e f g h i j
 decide +kernel
lemma cVerified:CheckC:=by
 intro V G hv k s h i ih hs hh hc
 obtain ⟨r,hr,hm⟩:=hc h i (by unfold Near;omega)
 have hi:1<= lY r h:=by
  have hy:=core_Y (allC_near hr hc (a:=h-1) (b:=i) (by unfold Near;omega)).1
  unfold lY at *;omega
 obtain ⟨ha,hb,_,hd⟩:=in_child hr hm
 have child:stn (V r.k) (lT r s) (rotH r i) (lY r h):=by
  by_cases he:-2<= lT r s
  · exact ih _ (core_scale hr) _ _ _ he (by unfold Here;omega)
  · exact pre_step hv _ _ _ _ (by omega) ha hb hi hd
 have cell (t a b:Int) (hn:Near h i a b):
   V k t a b=V r.k (lT r t) (rotH r b) (lY r a):=
  hv.rot _ _ _ _ _ (allC_near hr hc hn).1 (allC_near hr hc hn).2
 unfold stn
 rw [cell (s+2) h i (by unfold Near;omega),cell (s+1) h i (by unfold Near;omega),
   cell s (h-1) (i-1) (by unfold Near;omega),
   cell s (h-1) i (by unfold Near;omega),cell s (h-1) (i+1) (by unfold Near;omega),
   cell s h (i-1) (by unfold Near;omega),cell s h i (by unfold Near;omega),
   cell s h (i+1) (by unfold Near;omega),cell s (h+1) (i-1) (by unfold Near;omega),
   cell s (h+1) i (by unfold Near;omega),cell s (h+1) (i+1) (by unfold Near;omega)]
 rw [show lT r (s+2)=lT r s+2 by unfold lT;omega,
   show lT r (s+1)=lT r s+1 by unfold lT;omega,
   show lY r (h-1)=lY r h-1 by unfold lY;omega,
   show lY r (h+1)=lY r h+1 by unfold lY;omega]
 have hn:lX r i≠0:=by
  have hx:=(crAct hr).1.1.2.2.1
  have hp:=r.pos
  unfold lX;unfold mid col at hm;omega
 by_cases hj:lX r i<0
 · rw [show rotH r (i-1)=rotH r i-1 by unfold rotH lX;unfold lX at hj;split<;>omega,
     show rotH r (i+1)=rotH r i+1 by unfold rotH lX;unfold lX at hj;split<;>omega,
     (rule_flip _ _ _ _ _ _ _ _ _ _).1]
   exact child
 · rw [show rotH r (i-1)=rotH r i+1 by unfold rotH lX;unfold lX at hj hn;split<;>omega,
     show rotH r (i+1)=rotH r i-1 by unfold rotH lX;unfold lX at hj hn;split<;>omega,
     (rule_flip _ _ _ _ _ _ _ _ _ _).2]
   exact child
end ABr
namespace ACtr
open ABit
def zs0 (k:Nat):Nat:=((0x12030300c200302060140c090000042002a800c6020820aa08318220c01014030009830c60ca183145430060601063061800a61819860240840300360014080a0508c001180028285803030180318008202a0a9183050000820820aa183184001800120006821000aa003180180906018180080c08030d818141b000630010020d9800051001204600116005a80180c051801833000220180200621180801440144040401a0003003001a0018811880188018800180180b00023000230002300022406002200200c080c008c0020300450004500002802400033000d0002b006025001006c002a80600c00091002448011600000cd9450000d80480008140d8600018800c400630303620480451401850880018608298206608090014608514460018183009121800205140a00a4318128284c061200830018800244041b01a4048082804044101b05145000d8008800306006181850006400a4000030280400010a00818300802060c00402808028080001830080200800008002800360002201000230600c300000c0143060000200004c0004000128001000010000200002000c200288005201400028200609514460500a0c02140100004c000c0000051450280030c303000a0c141400c0c0c0c20280531240300330c503003328303003330201201200400c11230018c110006c001145014000180000500005003300048000018660018c10001400280030c30ca0c330003028120c0300030000c5000021800018040044001b0a000245148000120002800028030c00c30000a00014000300004400180018033000c00600000d0042001b00028000600505060600909018180280006005180200004000044001b00000145146000000001 >>> (18*(k))) &&& 0x3ffff)
def zs1 (k:Nat):Nat:=((0x3198c0a955173fc58ff150cae45a3519004fe14590aa2801080f4546b1d44c48170e0c624010e44622013e8061c7100c421e0100c3a1c010e150ac1f14068145600c3618010d004b6712a0e2160100c2d0c011403c02ed138a9880161804030a848b402d8840a0027e00c1e0c015c81c030500c12061700c0a02013fc0002b107bfd622800bf802fd7e00432690a3ec7001038e01e3508004c2017d00402f97c06002985a00566017b80402f77a25002f67a80402f47a005e60100bcde03100bc9e20100bc1e0010b95076011386402ef59025dc010dbb4123a35bb0082d079c5d60107ba9d40100ba5d00958b9c207d13b9802ae728044ee4718042834710044e280db85c00100b7c025d00b79bc011686802dd6e89c02dc6d804505d600a054da35b65b028051846a2a150d402d72eb58acd500b5002d300b4802d100b417601678046a013f804027d151f402ce00b3402cc2a1cc02cb00b283e0164804120600b2002c700b186a7200b1402c438804021a05080a8c30495002c21cb0402c000afc02be00af402bc00aec029c5d0042e3800ad97201359fc02b85b804d2395b1a412b61d2993a6900a380296008e56a015a23d665659004acb1580a020af570055a010380402ac00aa838ab5501c360600aa55001009494e010a0a032a652804fe0752004fe3a51804024900a8802a12600468280d80540011d9c4029f4f05c029d4e0053607009e0029a1a869320100a64e00134870023d0b804fe0900a5002954c0052e014b0052a9400a4d248f00a451e0148004028f47004780a00860028d46004ac01009a4020a3c8c516014500402793c8040289440040287008700231430e87428428e80e84418e90401009ac506b3f8a0028100a003864009fca87e2a1f4747c2b188f67a3c9c832730e1d8a8682b01c6a781a818d677009d8ea74009ccb673009c8287207988020f009c41e01381acd2013581cde6b371b4d601361acd401348e84e07009a00267009980265009901e640098c0262009846a61008a002600097c500103978ba012e004025b2d804025a2c804025813804ae010095002562a004ac540b954a8171000454540094ca40128940024f270049a4c259283249240648e460c914881921908024120004023f008f87a01008f0023b0e004023a1d0043614188047201008e02801008dc5401008c86c01008d4022d0c80412010089c6801008cc6431008c05e2d008b85a0116004022b0081c022a148a04e260089448010088c02220088402200d84c021f008783a010e04c021b0d04c02190c04c02170b00402160a05402140084c2601008482201008401e0e00834160106004020b0500402090401c0206008140201020040601008080200 >>> (18*(k))) &&& 0x3ffff)
def zs2 (k:Nat):Nat:=((0x2010083f021f90c04bb0e008041c01008610217c08040221408ca02011360492a6c0925db0db6bb4746cd36e6d926c7c10d8811c29b020b87004170e0082e1c0136038d78b870861c2105c38020b87084170e1082e1c0105c38020d870044dd035c04308135a044deb357aad4aa751a754e9b4a35d25104e040268cde04021bc080402010086f02010088602496480402010091c59810c6041a8134405d08100685026833e04cf0ac0a04040106c08020d810041b0200836040106c2a02010340402448099d02011aea910670c05f2d810080402010c32543181080402012e260022d00804020116604cb8690a040266e24041b8600804020e1059acc81330385681158040201009120210d5204cb86008040c0100839024980804022a00992928100804023b408043781164041b1a009963431da2183383c0a0402010081a020101e043f0500804890100839388dc3804541185d95309fb2993c9647202ec7b140804300100804020116860b9a180884431be4b8e02010098d571be4804196305d8bc50b96038022bd5c04c4e2158040206008c70c01008040261c098602010789b0261708046ae0d8f82c0b1f001837824100403dfc0a04bf0f2fb7ca65ec0949bd012f378bb8128a3502010de04360100804bb0515004025d47e0402060d80915010782a020f054041e0a8083c150107808020102804020fc097402012e68683c1c0926b9010080402012b463548108a0402012e204023d974ba02012e004b2db808b25d012df6eb6acad004b6ac8096c59012d604b5012d2b6b40116ac50259ecc04b2ac96c040259166045a0100804022cc08040201008b3022d008a90218ec604410100804020100928378124a044d812c4acb081156a802582be04af1bd58040231c30046386008c70c012ba18ae31c30a90c1158e180231c3045638608ac70c0118e18020f030041abdeb604ad012b2041ad62af56aaa1aa9534354aa29ba83800a04020106a04318d40863a78f29d4da652e9549a40d46f47a30128a35425104e04758108ae9a19e64b42231b0df411b810ce04228ac0a04022096604412cc08825981104b302209f00430501ecf51c4fc082e9f0e27e04174f8713f020ba7c389f8105d3e1c0100818020d86e38020e85404021a8083863cf4086a0201054046381218045a4f0693b9d01272189c4de6d3502012687e02011580402104080493069363f0201142041cccc54041e4c80931024c25f03974b65873959d654773bca4f279024a13604938100804920124c3b024940804020ed04041d810092491c88e52144c823f1e46c74f279158ac0804024706a048d810080403010be4602118d8042301008068d4651b1845c5e2d1539450e2710244c08040201168042f8506b1202010880430c4410041b440090f0243a1b0c85c2a1277841d4ea7339c1ce2710c41808c7688620c0463b4431060231da218830118ed10c0100838020f07c1802414100435010080402100081817410084002010100417012060402286050180011fe387f3f5f8fb02011f443021800a04021b0de04361bc086c37810d86f021b1f20460be008c1303ddecf5592e5e8bf79811680461ac96c045a18008b4300116860022d0c0047918108f1781c5deee1dbb566ec1f0115a04421bd5804758d9d4e97439c08e672811c8e371011c29b22b800a04019bd9c046f8ec08046f0e40843178b9badc130adb6040998424130236808d90236066046baa4084554accc6d602010083c340ac0c046ab518ed36931da218021a4d0046833c0a04018119c040201038042186808041f8100861110f81e04428ed8ecd1c90d98cb6532590c76331408046201008040230c08040201008c20201008c1302c96e04602fd78be5eaf176ba022e4c0045c2dd6c045a8108e04318100804021b008b45981164041e2b808b1570b96038022bd5c7e5687158045581154040203c087e0a01152a822a9cd8a652a9086a304289421842280de9f389c53c734e9d538773ba34f292158acc00402010089b37810080402118086f38984fc9a4ca612e9644a55169446a4cf29215a440804158100804020ec082b3c8e4869047a391a8c45a2912883921ce2700207008430d0110c854220d0481401fcfc7d151f08838229ec567a3c9e4f0773b1d4e873399c8e270379bc080402010086c02010086e021b0da04361ac7e041f0e0080402060086934010d418021a4d043338100a0401810cc0404010080402010084002010ca640218c080404010086202010c2602f978c05f2f174b85b2d164b0572b154a85329144a04f271349837259289204240108e00020100835020108c0422810080422010084302010841a200100804020200841020100814020100804200fc083e07810083d1e01076041d0e40804020e0082e1c0100804020600837020106c35020d06604190c45c30178b85a2c158245404148a04e041309448230904c08120981024130204826040904c4412108802413020483e040f07438120d86824130204832180b85828120a85024130204822040803c080e06830160a020241004038180a04018080200 >>> (36*(k))) &&& 0xfffffffff)
def zs3 (k:Nat):Nat:=((0xf87f3398cbe5b2b94c9e4b2390c7e391a8cc661b1b8cc36371986c6e330d8dc662f1587c4e230f86c2e130782c0e02fe880f87c3f7e0f87efb7cbddea641f0fde6f177bb5d6e87cb95c6e772b8dcee571b9dcae373b95c6e16f0f87c3f6eb687c3e1f0f87c3f6cb5daad3680fd983e1fb3d9a221fb2d92c762b0992c0620f87ebf5eaed72b75a0fd643e1f0fd62af56aa8e2a8360fd4ea551a853e9d4da652ce6720fd283f494b87c3f48a3d1a8b44a1d0a82620f87e813f9f4f6793b9d4e6708c0f87e6f369acd1ea880fccc3e1f0fcce641f98cc0772f96cb25d2d964ba5b2c974b6592e96cb2572a0f87c3f299407c3e1f0f87c3f2793496492391486411f8f476391b8d466306a0f87c3f178b07e2b1489c4a221f0fc421f0e86c32166284c0e150981c2a130385426070a84c220f048341609038140600ff7f3f5f88c7dbe9f2f87bbd9ea880f87de8f3793c5e07c76bbddced77bb9daef773b5deee76bb13ceb733a9d2e873b99d4e97439dccea74ba1cee6753a5d0e773395c8e311389c21f7037dbcdd6e36db4626c87c3e1f0f87c3ed86bb59aad469b49a2580fb419ece6687d98cb6532590c70fb198ac41907d86c260b017e405f07c3e1f0f87d7abc5dae972b85bad96a40582d166b258ac168b3592c560b459ac962b05a2cd64b1582bd5cad562ad541f54aa14ea652a9146365028942a05128540a250a8144a15027d3c9d4e26d346a4c25d32984ba6530974ca612e994c25d2c954a24d24620f87d229047a391a8c0f89c4c8b4508c44214484c24880783820870f87c34194305d0a150f87c3e8441a0902803f9f8fa7c0f880f67a3c9e0ee763a9d0e672389c0de6e369b0d66a0f9a43e1f0f9a0ce6632990c6620f87cc2602f978ba5c2d968b2582b958aa5429948a2501393c9c4d2612c94400f87c9248239188a442190882400f87c7e3e1e8f0763a1c8e06e360f87c6a1f0f87c3e34198c86230178b85a2c158a852280f87c3e1f0f89c4c251208c44211007c3c1d0e06c34190c05c2c150a04c241107838200f070401e0e0803c1c10078381a0c058281208038180a04018080200 >>> (36*(k))) &&& 0xfffffffff)
def zs4 (k:Nat):Nat:=((0xd0dabaa0d0da9a8a7a6a5a7a6a5a7a6a5a7a6a5a4a3a2a10d0d0da09f9e9d9c9a999b9a999b9a999897969594737271939291900d0d8f8e0d8d8c8b0d0d0d8a89882423878685840d8382810d0d807f0d2c2b2e7e7d7c137a797b7a797b7a7978777675747372710d0d0d706f6e6d6c6b6a696b6a696b6a696b6a69686766650d0d64630d0d62615f5e605f5e605f5e605f5e605f5e5d3859585c5b5a59585c5b5a5958575655540d0d0d530d5251504f4e4d0d4c4b4a0d0d0d0d490d484746424145444342414544434241403f3e3d3b3a3c3b3a3c3b3a3c3b3a3c3b3a3938363537363537363537363537363534330d0d32310d0d302f0a09082e2d0201000d2c2b070d2a29280d0d0d27262524230d2221200d1f1e1d0d1c1b0d0d1a190d0d1817160d1514130d0d0d1211100f0e0d0d0d0d0d0d0c0b0a09080706050406050406050406050403020100 >>> (32*(k))) &&& 0xffffffff)
def zs5 (k:Nat):Nat:=((0xc1a9420c183410c18351a13e74d0c1a64b95264470c183460c1830d0c183110c1a28f0c1830a0c183440c1a1c20c183410c183400c1833f0c1833e0c183110c1880f0c1830e0c1833d78edd390c19c376cd5a330c183320c1833160bd72d58ad5290c194270c183260c183250c19223448501f3c74e1b3464c170c183160c18a9406080930c183120c183110c1880f0c1830e0c1830d0c1830c0c1830b0c1830a0c183090c184070c182840608080 >>> (7*(k))) &&& 0x7f)
def stripe (c t:Nat):Nat:=((zs0 (((zs1 (((zs2 (((zs3 (((zs4 (zs5 (c*4+t/128)) >>> (8*(t/32%4))) &&& 0xff)) >>> (9*(t/8%4))) &&& 0x1ff)) >>> (9*(t/2%4))) &&& 0x1ff)) >>> (9*(t/1%2))) &&& 0x1ff)) >>> (18*(t/1%1))) &&& 0x3ffff)
def zStart (k:Nat):Nat:=((0x31cc32fbbaedbb2ebbaae9aa2a799a659926398a618821f87a1d771db769d9761d7759d5751d3749d1741cf739cd731cb4290942107419054110340901100400 >>> (10*(k))) &&& 0x3ff)
def zBottom (k:Nat):Nat:=((0xc00000c0000200004800000c210000000300600000000600304806000c0c018000000008000000040030a282000d000000304000000c00000000c000000015000000030000000290000000040000001800000198800000184000001980000001880000000400000018000000188000000040000000200000010000000080000000000000000 >>> (34*(k))) &&& 0x3ffffffff)
def zBase (k:Nat):Nat:=((0x1e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e00000f001e007c1eedf9606f590031705815035ed03414035ed04c0e9362d03410035ed0340e0358b0292801cc50100300802008020080100000 >>> (5*(k))) &&& 0x1f)
def zPeriod (k:Nat):Nat:=((0x124800000000000000000000000120000000000000000000000000000124801b0d800000000000004920000000000000000000000000000120000000000000000000000000000002490000000012480002400000000000000000000000012000000000000000000000924000000000000000080000000000000000000120000400000000000000000000000000000000000000000024000000000000000004800000000000000000000000000000000361b00000000900000000000000000000000000000000000000000003ffff0000000000012000000001ffff8000000000009000000000000000000000000000000000009000000001200000000000000000000000000005a1b00000000000000000000002d000000000000005b4000000000000000000000002da00000000000000048000048000000d80000000000000000000000005a000000000000000000000000360000000092400000000000000000000d8000000000000000000000090000000000000000b6800000048000000000000000000000124800000000000000000000000000000000000000000001b000000000000000000000000000 >>> (105*(k))) &&& 0x1ffffffffffffffffffffffffff)
def zClass (k:Nat):Nat:=((0x38e38e00000000000000000000000f3cf40001100000000000000000a28514000014528a00000000001c71c70001145d74000000001e7800000000000000155555400007df7df00000000000082000000038e38e00000000000000000000000004100001140f3cf00000000000000000000000e38e38000000000000000000000104000000000000000000000000924924000d34d34000000000000000000000000038e38e00000000000000000000000f3cf40001100049249200000000a28514000014528a00000000000000000000014528a00000001249248000001140f3cf00000000000000000000000e38e38000000000000000000000000034d34d00024924900000000e38e38000002080000000000001f7df7c000055555500000000000000079e00000000075d44001171c71c00000000000a28514000014528a0000000000000000000114400000000000134c00000000145145155555400000000000000000000000000165965ce38e00000001860000001969a6400416c001b00000000000000000a28514000014528a00000000000000000001b6c104065a69900000061800000000e38e5d65960000000000000000000000000005555555145000140000004d300000000000044001100000000000000000a2851400001451040c30c000000000000000000104004100000000000000014014528a00000001249248000001140f3cf00000000000000000000000e38e38000000000000000000000000034d34d00024924900000000000000000000000004100000000000000000000000a2cc30000030c2ca0000000000000000000000010400000000000000000000000092492400000000000000000000000000000082082071861861401451040c30c0000080080000000001040041000000000000000000000000000000000000000000 >>> (6*(k))) &&& 0x3f)
def rangeP (c r i:Nat):Nat:=((0x9f1e0781e0c0481806 >>> (9*(((zPeriod (zClass (c*18+r)) >>> (3*(i))) &&& 0x7)))) &&& 0x1ff)
def zOn:Nat:=lowMask 28455 ^^^ lowMask 35*((1 <<<0)+(1 <<<1225)+(1 <<<6930)+(1 <<<17080)+(1 <<<19355)+(1 <<<22750)+(1 <<<23905)+(1 <<<27300))
def zA:Nat:=lowMask 28455/lowMask 35
def zB:Nat:=lowMask 28455 ^^^ (zA <<<34)
def zMoved:Nat:=zOn ^^^ (zOn &&& zA)
def zCell (c t:Nat):Nat:=((stripe c t*0x4000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001) &&& 0x80000000100000000200000000400000000800000001000000002000000004000000008000000010000000020000000040000000080000000100000000200000000400000000800000001) <<< (35*zStart (c+1)+34)
def zIndex (k:Nat):Nat:=((0x78ab894ee5720dd6ae26bad564a759ec94f157129dcae41bad5c4d75aac94eb3d929e2ae253b95c8375ab89aeb55929d67b253c55c4a772b906eb57135d6ab253acf64a78ab894ee5720dd6ae26bad564a759ec94f157129dcae41bad5c4d75aac94eb3d929e2ae253b95c8375ab89aeb55929d67b253c55c4a772b906eb57135d6ab253acf64a78ab894ee5720dd6ae26bad564a759ec94f157129dcae41bad5c4d75aac94eb3d929e2ae253b95c8375ab89aeb55929d67b253c55c4a772b906eb57135d6ab253acf64a78ab894ee5720dd6ae26bad564a759ec94f157129dcae41bad5c4d75aac94eb3d929e2ae253b95c8375ab89aeb55929d67b253c55c4a772b906eb57135d6ab253acf64a78ab894ee5720dd6ae26bad564a759ec94f157129dcae41bad5c4d75aac94eb3d929e2ae253b95c8375ab89ae855928bc7b253895c4a4a2b9065e57134bcab25178f64a3cab894945720cbcae26979564a2f1ec94c45712982c0419795c4d5daac94b83d928f2ae252515cb02f2b89a5e55aa8bca8539e54aa44a289065e4fa793a9c25179324a3ca58949449a48bc9047a391a4a2f228947943a190a8441a09024d3f9f8945e3d928f278251d8ea4a2f1c8e270379b8da6c359a8d26833998ca6431988c2602f978ba5c2d968b2582b958aa5425148a24d279389a4c259289248239188a442190882401f8f87a3c1d8e872381b8d86a34198c86230178b85a2c158a85228138984a241188842200f8783a1c0d86832180b8582a14098482210078381a0c008281208038180a04008080200 >>> (9*(k))) &&& 0x1ff)
def zCall (f:Nat->Nat):Nat->Nat | 0 => f 0 | i+1 => f (i+1)
def zEdge (t:Nat):Nat:=(((((zCell 0 t ||| (zCell 1 t ||| zCell 2 t)) ||| (zCell 3 t ||| (zCell 4 t ||| zCell 5 t))) ||| ((zCell 6 t ||| (zCell 7 t ||| zCell 8 t)) ||| (zCell 9 t ||| (zCell 10 t ||| zCell 11 t)))) ||| (((zCell 12 t ||| (zCell 13 t ||| zCell 14 t)) ||| (zCell 15 t ||| (zCell 16 t ||| zCell 17 t))) ||| ((zCell 18 t ||| (zCell 19 t ||| zCell 20 t)) ||| ((zCell 21 t ||| zCell 22 t) ||| (zCell 23 t ||| zCell 24 t))))) ||| ((((zCell 25 t ||| (zCell 26 t ||| zCell 27 t)) ||| (zCell 28 t ||| (zCell 29 t ||| zCell 30 t))) ||| ((zCell 31 t ||| (zCell 32 t ||| zCell 33 t)) ||| (zCell 34 t ||| (zCell 35 t ||| zCell 36 t)))) ||| (((zCell 37 t ||| (zCell 38 t ||| zCell 39 t)) ||| (zCell 40 t ||| (zCell 41 t ||| zCell 42 t))) ||| ((zCell 43 t ||| (zCell 44 t ||| zCell 45 t)) ||| ((zCell 46 t ||| zCell 47 t) ||| (zCell 48 t ||| zCell 49 t))))))
def zFeed (t:Nat):Nat:=zCall zEdge (zIndex t) ||| (zBottom (zBase t)*((1 <<<1190)+(1 <<<6895)))
def zLinks (v:Nat):Nat:=
 (((v >>>17115) &&& (v >>>4620) &&& 0x3ffffffff) <<<17115) |||
 (((v >>>19390) &&& (v >>>14245) &&& 0x3ffffffff) <<<19390) |||
 (((v >>>22785) &&& (v >>>17640) &&& 0x3ffffffff) <<<22785) |||
 (((v >>>23940) &&& (v >>>4060) &&& 0x3ffffffff) <<<23940) |||
 (((v >>>27335) &&& (v >>>20475) &&& 0x3ffffffff) <<<27335) |||
 (((v >>>17045) &&& (v >>>2415) &&& 0x3ffffffff) <<<17045) |||
 (((v >>>19320) &&& (v >>>8120) &&& 0x3ffffffff) <<<19320) |||
 (((v >>>22715) &&& (v >>>2975) &&& 0x3ffffffff) <<<22715) |||
 (((v >>>23870) &&& (v >>>18795) &&& 0x3ffffffff) <<<23870) |||
 (((v >>>27265) &&& (v >>>8680) &&& 0x3ffffffff) <<<27265) |||
 (((v >>>28420) &&& (v >>>21630) &&& 0x3ffffffff) <<<28420)
def zAdvance (t a b:Nat):Nat:=
 let f:=a &&& (a >>>1) &&& zB
 let w:=f &&& (f >>>35)
 let q:=w ^^^ (w <<<35) ^^^ zLinks f
 b ^^^ zOn ^^^ (zMoved &&& (q ^^^ (q <<<1))) ^^^ zFeed t
def zFrames:Nat->Nat × Nat:=Nat.rec (motive:=fun _ => Nat × Nat) (zOn,0) fun t p => (p.2,zAdvance t p.1 p.2)
def zPlane (c:Nat):Nat->Nat->Nat
 | 0,t => ((zFrames (t+1)).2 >>> (35*zStart c)) &&& lowMask 630
 | d+1,t => zPlane c d t ||| (zPlane c d (t+(1 <<< d)) <<< (1024 <<< d))
def zSwap (n j:Nat):Nat:=
 let s:=1023*j
 let m:=((lowMask 524288/((1 <<< j)+1)) <<< j) &&& (lowMask 524288/((1 <<< (1024*j))+1))
 let v:=(n ^^^ (n >>> s)) &&& m
 n ^^^ v ^^^ (v <<< s)
def line (c:Nat) (_:Nat):Nat:=(zSwap (zSwap (zSwap (zSwap (zSwap (zSwap (zSwap (zSwap (zSwap (zPlane c 9 0) 1) 2) 4) 8) 16) 32) 64) 128) 256)
def zSheet (c:Nat):Nat:=
 let p:=line c 0
 p ||| ((p &&& lowMask 120832) <<<523776)
def zSlice (c r:Nat):Nat:=(zCall zSheet c >>> (35840*r)) &&& lowMask 35840
def wave (c r i:Nat):Wave:=
 let x:=i-33+(33-i)
 let p:=rangeP c r x
 let v:=(zCall (zSlice c) r >>> (1024*x)) &&& lowMask 512
 ⟨if p=318 then 320 else 400,p,(v <<<128)+0x55555555555555555555555555555555⟩
lemma wave_init (c r i:Nat):(wave c r i).bit 0=true/\(wave c r i).bit 1=false:=by
 have h:∀ v k p:Nat,2<= k->(Wave.mk k p ((v <<<128)+0x55555555555555555555555555555555)).bit 0=true/\(Wave.mk k p ((v <<<128)+0x55555555555555555555555555555555)).bit 1=false:=by
  intro v k p hk
  simp only [Wave.bit,if_pos (show 0< k by omega),if_pos (show 1< k by omega)]
  rw [Nat.shiftLeft_eq,Nat.mul_comm,Nat.testBit_two_pow_mul_add _ (by decide:0x55555555555555555555555555555555<2^128),Nat.testBit_two_pow_mul_add _ (by decide:0x55555555555555555555555555555555<2^128)]
  simp<;>decide
 unfold wave
 apply h
 split<;>decide
end ACtr
namespace ACtr
open ADfa
namespace Word
def above (q:Nat):=Pck.ten 0x1775d8207b1eb7a9e97a062185795e1775d9753a06318861180ec3acea3a4e839ce6394e438ce2384e037cde0801f07804030230882108063188611805f1785d1705b1680403023088210801f078040300b0280400c00 q
def cell (q:Nat):=Pck.ten 0x206815e7745e6795e478d745cd725c5705bd6e5b43a1645815c9d374dc2c8db368d9360d7358d5350d3348d106cd033c02024140741c06c3a1645815c561545414c5214402024140741c06c1a064020240801c0200400 q
def dist (q:Nat):=Pck.ten 0xb02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c01008030100501807020090280b02c0b02c0b02c0100803010050180702001008030100100801 q
def originB (q:Nat):=Pck.ten 0x400000000000000000000000000000000000000040000000000000000000400000000040000401 q
def depth (q:Nat):=Pck.ten 0x401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100401004010040100300c0300c0300c0300c02008020080100400 q
def paint (q:Nat):=Pck.ten 0x320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541404c120441003c0e0340000000000000000c02c0a0240801c060140400c0000000000000000200400000000000000000 q
def stepN (q:Nat):=Pck.ten 0x104400fc3e050130483a0e44410c360d42b0a8290c02f0b82d0902308842104400fc3e0f4130483a048110c02f0b82d0b02b088210d03c0ec31050130483a0e4380dc360d42b0a8290a0270982509023088210d0330c83105013048110400f0781d0701b06819060170581505013048110c02f0b82d0b02b0a8290a0270982509023088210801f0781d0701b06819060170581505013048110400f0380d0300b0280902007018050100300801 q
def edgeL (q:Nat):=Pck.ten 0x4410c36108411003f0f83d04c3c0ec310e8390e0370d8350ac340cc320c4140c02f0b82d0b02b0a8290a0270982509023088210801f0741c06c1a0641805c160541404c120441003c0d0300b02809020070140400c01 q
def edgeR (q:Nat):=Pck.ten 0x391104308842104400fc3e0f4340f03b0483a0e4380dc360d4210d0330c831044300bc2e0b42c0ac2a0a42809c260942408c22084200781d0701b06819060170581505013048110400e0340c02c0a024080180501002 q
def insideHint (q:Nat):=Pck.ten 0x3f0f40f0dc44108310902a0a01e1043f0f43b0dc0d0a8280981c0e83803c370d4330c424088200781c0bc2d03c0d02c1905c1504c1103c0d0a82809824088200781c0681905c1504c1103c0d02c0a020060100300400 q
def acrossHint (q:Nat):=Pck.ten 0x400f83c0b00e0d8430c82508c2b0a42707c1d1003e0f00e0d80e0ac2909c25074300e42c038360d032094230841f074300b82c0380c06016050120400e0ac2909c2508c2107c1d06c1805814048100380c0240701402 q
def data (q:Nat):=Pck.ten 0xb001900000b003730000b002450000b002300000b002440000b002430000b002420000b002410000b001720000b0011b0000b001710000b001700000b0016f0000b0016e0000b0016d0000b0016c0000b0003a0000b000590000b000580000b000570000b0009d0000b000db0000b000da0000b000b10000b000d90000b000d80000b000d70000b000d60000b000d50000b000d40000b000d30000b000d20000b000d10000b000d00000b000cf0000b0001b0000b000ce0000b004cd000070003a000080005900009000580000a000570000b000560000b000550000b000540000b000530000b000520000b00451004070001a00408004190000000000 q
def edgeBits:Nat:=0x800000000000040000000000000000000000010000000100000000000000008000000000000000400000000000000020000000000000001000000000000000000400000000000004000000000000000000000000400000010000000000000000800000000000000040000000000002002000000000000000100000000000000000000080000000000400000000000000020000000000000201000000000000000000000020000000004000000000000000200000000000000010000000000000000800000000000008040000000000000002000000000000000100000000000000008000000000000000400000000000000020000000000000001000000000000000080000000000000004000000000000000200000000000000010000000000000000800000000000000040000000000000000000000000000000100000000000000008000000000000000400000000008000020000000800000001000000000000000080000000000000004000000000000000200000000000000010000000000000000000000000000000040000000000000000
def first (q:Nat):=decide (originB q=1)
def step (q b:Nat):=stepN (2*q+b)
def state:Nat->Int->Nat
 | 0,_ =>0
 | k+1,j => step (state k (j/2)) (j%2).toNat
end Word
open Word
def color (k:Nat) (j:Int):Nat:=paint (state k j)
def colors (c:Nat):Nat × Bool × Nat × Bool:=
 (data (4*c),decide (data (4*c+1)=1),data (4*c+2),decide (data (4*c+3)=1))
def pairs (a b:Nat):Bool:=edgeBits.testBit (64*a+b)
namespace Word
def nextCheck (q b:Nat):Bool:=
 let r:=step q b
 decide (r<69 /\
  above r=tiles.next (above q) 1 b /\
  cell r=tiles.next (above q) 0 b /\
  dist r=min 11 (2*dist q-b) /\
  first r=(first q&&decide (b=0)) /\
  depth r=min 4 (depth q+1))
def edgeCheck (e a b:Nat):Bool:=
 decide (e<69/\edgeL e=a/\edgeR e=b)
def vertCheck (q:Nat):Bool:=
 let c:=paint q
 nextCheck q 0&&nextCheck q 1 &&
  edgeCheck (insideHint q) (step q 0) (step q 1) &&
  decide (3<= depth q->7<= dist q ->
   1<= c/\c<=50/\colors c =
    (tile (cell q),first q,dist q,decide (depth q=3)))
def pairCheck (e:Nat):Bool:=
 let a:=edgeL e
 let b:=edgeR e
 edgeCheck (acrossHint e) (step a 1) (step b 0) &&
  decide (3<= depth a->8<= dist a->pairs (paint a) (paint b)=true)
lemma verts:Pck.allLt 7 69 vertCheck=true:=by decide +kernel
lemma edges:Pck.allLt 7 69 pairCheck=true:=by decide +kernel
lemma vert_ok {q:Nat} (hq:q<69):
  (nextCheck q 0=true/\nextCheck q 1=true) /\
  edgeCheck (insideHint q) (step q 0) (step q 1)=true:=by
 have h:=Pck.lt_ok (by decide) verts hq
 simp only [vertCheck,Bool.and_eq_true] at h
 exact h.1
lemma read_state (k:Nat) (j:Int) (hj:0<= j) (hu:j<2^k):
  let q:=state k j
  q<69 /\
  above q=tiles.read k (2^k-1) j/\cell q=tiles.read k (2^k-2) j /\
  dist q=(min 11 ((2:Int)^k-j)).toNat /\
  first q=decide (j=0)/\depth q=min 4 k:=by
 induction k generalizing j with
 | zero =>
  rw [Int.pow_zero] at hu
  have:j=0:=by omega
  subst j
  decide +kernel
 | succ k ih =>
  rw [Int.pow_succ] at hu ⊢
  obtain ⟨hq,ha,_,hd,hf,hk⟩:=ih (j/2) (by omega) (by omega)
  have hnext:nextCheck (state k (j/2)) (j%2).toNat=true:=by
   have hv:=(vert_ok hq).1
   rcases (show (j%2).toNat=0\/(j%2).toNat=1 by omega) with e|e
   · rw [e];exact hv.1
   · rw [e];exact hv.2
  simp only [nextCheck,decide_eq_true_eq] at hnext
  obtain ⟨hb,hc,he,hi,ho,hw⟩:=hnext
  rw [ha,show ((j%2).toNat:Int)=j%2 by omega] at hc he
  rw [hd] at hi
  rw [hf] at ho
  rw [hk] at hw
  simp only [state,Dfa137.read,
   show ((2:Int)^k*2-1)/2=2^k-1 by omega,
   show ((2:Int)^k*2-2)/2=2^k-1 by omega,
   show ((2:Int)^k*2-1)%2=1 by omega,
   show ((2:Int)^k*2-2)%2=0 by omega]
  refine ⟨hb,hc,he,?_,?_,?_⟩
  · rw [hi];omega
  · rw [ho]
    by_cases h0:j/2=0
    · simp only [h0,decide_true,Bool.true_and]
      exact decide_eq_decide.mpr (by omega)
    · simp [h0,show j≠0 by omega]
  · rw [hw];omega
def Adj (a b:Nat):= ∃ e,e<69/\edgeL e=a/\edgeR e=b
lemma adj_of_check {e a b:Nat} (h:edgeCheck e a b=true):Adj a b:=by
 simp only [edgeCheck,decide_eq_true_eq] at h
 exact ⟨e,h⟩
lemma adjacent (k:Nat) (j:Int) (hj:0<= j) (hu:j+1<2^k):
  Adj (state k j) (state k (j+1)):=by
 induction k generalizing j with
 | zero => rw [Int.pow_zero] at hu;omega
 | succ k ih =>
  rw [Int.pow_succ] at hu
  simp only [state]
  rcases (show j%2=0\/j%2=1 by omega) with h|h
  · have hq:=(read_state k (j/2) (by omega) (by omega)).1
    rw [h,show (j+1)/2=j/2 by omega,show (j+1)%2=1 by omega]
    exact adj_of_check (vert_ok hq).2
  · obtain ⟨e,he,hl,hr⟩:=ih (j/2) (by omega) (by omega)
    have ht:=Pck.lt_ok (by decide) edges he
    simp only [pairCheck,Bool.and_eq_true,hl,hr] at ht
    rw [h,show (j+1)/2=j/2+1 by omega,show (j+1)%2=0 by omega]
    exact adj_of_check ht.1
end Word
lemma colors_sound {k:Nat} {j:Int} (hk:3<= k) (hj:0<= j)
  (hj':j<= (2:Int)^k-7):
  let c:=color k j
  1<= c/\c<=50/\colors c =
   (ADfa.block k ((2:Int)^k-2) j,decide (j=0),
    (min 11 ((2:Int)^k-j)).toNat,decide (k=3)):=by
 obtain ⟨hq,_,hr,hd,hf,hl⟩:=read_state k j hj (by omega)
 have ht:=Pck.lt_ok (by decide) verts hq
 simp only [vertCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
 have hw:=ht.2 (by omega) (by omega)
 rw [hr,hd,hf,hl,show decide (min 4 k=3)=decide (k=3) by
  exact decide_eq_decide.mpr (by omega)] at hw
 exact hw
lemma pairs_sound {k:Nat} {j:Int} (hk:3<= k) (hj:0<= j)
  (hj':j< (2:Int)^k-7):pairs (color k j) (color k (j+1))=true:=by
 obtain ⟨e,he,hl,hr⟩:=adjacent k j hj (by omega)
 obtain ⟨_,_,_,hd,_,hk'⟩:=read_state k j hj (by omega)
 have ht:=Pck.lt_ok (by decide) edges he
 simp only [pairCheck,Bool.and_eq_true,decide_eq_true_eq,hl,hr] at ht
 exact ht.2 (by omega) (by omega)
end ACtr
namespace ACtr
open ABr Front137 ABit
def group (k:Nat) (y:Int):=min ((2:Int)^k-7) (max 0 ((y-1)/16))
def grid (k:Nat) (t y x:Int):Bool:=
 if y=-1 then if t+32*((2:Int)^k+1)<30 then B t else B (t+x)
 else if t < -194 then B t
 else let j:=group k y
  (wave (color k j) (y-16*j).toNat (x+33).toNat).bit (t+194).toNat
lemma grid_wall (k:Nat) (t x:Int):
  grid k t (-1) x=if t+32*((2:Int)^k+1)<30 then B t else B (t+x):=by
 simp only [grid,↓reduceIte]
lemma centerBG:CBg grid:=by
 intro k t y x ht hy
 rw [grid,if_neg (show y ≠ -1 by omega)]
 split
 · rfl
 · have hw:=wave_init (color k (group k y)) (y-16*group k y).toNat (x+33).toNat
   rcases show t=-194\/t=-193 by omega with rfl|rfl
   · exact hw.1
   · exact hw.2
end ACtr
namespace ACtr
open ABit ADfa.Pck
def topWave (i:Nat):Wave:=⟨0,2,if i%2=0 then 2 else 1⟩
def norm {α:Type} (f:Nat->α):Nat->α
 | 0 => f 0
 | i+1 => f (i+1)
lemma norm_eq {α:Type} (f:Nat->α):norm f=f:=by
 funext i
 cases i<;>rfl
structure Prepared where
 data:Nat
 small:Bool
 big:Bool
def prepare (v:Wave):Prepared:=
 ⟨v.word 762,v.compat 400 360,v.compat 442 318⟩
def fastWave (c:Nat):Nat->Nat->Prepared:=
 norm (fun r => norm (fun i => prepare (wave c r i)))
def task (a b d:Nat->Prepared) (i:Nat):Bool:=
 let z:=a i
 let u:=a (i+1)
 let v:=a (i+2)
 let l:=b i
 let m:=b (i+1)
 let r:=b (i+2)
 let j:=d i
 let k:=d (i+1)
 let q:=d (i+2)
 ((z.small&&u.small&&v.small&&l.small&&m.small&&r.small&&j.small&&k.small&&q.small)
 || (z.big&&u.big&&v.big&&l.big&&m.big&&r.big&&j.big&&k.big&&q.big))
 && check (lowMask 760) z.data u.data v.data l.data m.data r.data j.data k.data q.data
def testLine (a b d:Nat->Prepared):Bool:=allLt 7 66 (task a b d)
def testMain (c:Nat):Bool:=allLt 4 14 fun r =>
 testLine (fastWave c (r+1)) (fastWave c (r+2)) (fastWave c (r+3))
def Ready (a b d:Nat->Wave):Prop:=
 testLine (fun i => prepare (a i)) (fun i => prepare (b i)) (fun i => prepare (d i))=true
lemma line_update {a b d:Nat->Wave} (ht:Ready a b d)
  (i t:Nat) (hi:i<66):
  (b (i+1)).bit (t+2) =
   rule ((a i).bit t) ((a (i+1)).bit t) ((a (i+2)).bit t)
    ((b i).bit t) ((b (i+1)).bit t) ((b (i+2)).bit t)
    ((d i).bit t) ((d (i+1)).bit t) ((d (i+2)).bit t)
    ((b (i+1)).bit (t+1)):=by
 have h:=lt_ok (n:=66) (d:=7) (by decide) ht hi
 unfold task at h
 dsimp only [prepare] at h
 rw [Bool.and_eq_true,Bool.or_eq_true] at h
 rcases h with ⟨h|h,hz⟩
 · apply checkWaves_sound (H:=400) (L:=360)
   simpa only [checkWaves,show decide (0<360)=true by decide,Bool.true_and,Bool.and_eq_true]
    using And.intro h hz
 · apply checkWaves_sound (H:=442) (L:=318)
   simpa only [checkWaves,show decide (0<318)=true by decide,Bool.true_and,Bool.and_eq_true]
    using And.intro h hz
end ACtr
namespace ACtr
open ABr ADfa
def dx (x:Int):=(x-1)/16
def mag (x:Int):=if x<0 then -x else x
def Cores (k:Nat) (y x:Int):Prop:=y/16+7+mag (dx x)<=2^k
def Zone (k:Nat) (y x:Int):Prop:= -31<= x/\x<=32/\0<= y/\Cores k y x
instance (k:Nat) (y x:Int):Decidable (Cores k y x):=by unfold Cores;infer_instance
instance (k:Nat) (y x:Int):Decidable (Zone k y x):=by unfold Zone;infer_instance
def readC (k:Nat) (t y x:Int):Bool:=
 ACmp.point (block k (2^k-2) (col y)) (t+68) (36-mag x) (locC y)
def tailId (small:Bool) (e d:Int):Nat:=
 let row:=if e=6 then [319,320,321,322,323,324]
  else if e=7 then (if small then [308,309,310,65535,312,313] else [503,504,542,65535,515,516])
  else if e=8 then (if small then [297,298,65535,65535,65535,302] else [536,537,65535,65535,65535,541])
  else [529,65535,65535,65535,65535,65535]
 (row[(d+3).toNat]?).getD 65535
def readE (k:Nat) (t y x:Int):Bool:=
 let e:=2^k-y/16
 let id:=tailId (decide (k=3)) e (dx x)
 ACmp.point id (t+32*(e-depth id)) (y%16) (1+(x-1)%16)
end ACtr
namespace ACtr
open ABit ABr Front137 ADfa.Pck
def joinOK (a b:Nat):Bool:=
 testLine (fastWave a 15) (fastWave a 16) (fastWave b 1)
  && testLine (fastWave a 16) (fastWave b 1) (fastWave b 2)
def entry (a:Nat):Bool:=
 let h:=fastWave a
 testMain a &&
  (!(colors a).2.1||(testLine (fun i => prepare (topWave i)) (h 0) (h 1)
   && testLine (h 0) (h 1) (h 2))) &&
  ((colors a).2.2.1 != 7||testLine (h 15) (h 16) (h 17)) &&
  allLt 6 50 (fun j => !ACtr.pairs a (j+1)||joinOK a (j+1))
def Complete:= ∀ a,1<= a->a<=50->entry a=true
lemma within {a:Nat} (h:entry a=true):
  (∀ r,r<14->Ready (wave a (r+1)) (wave a (r+2)) (wave a (r+3))) /\
  ((colors a).2.1=true ->
   Ready topWave (wave a 0) (wave a 1)/\Ready (wave a 0) (wave a 1) (wave a 2)) /\
  ((colors a).2.2.1=7->Ready (wave a 15) (wave a 16) (wave a 17)) /\
  (∀ b,1<= b->b<=50->ACtr.pairs a b=true ->
   Ready (wave a 15) (wave a 16) (wave b 1) /\
    Ready (wave a 16) (wave b 1) (wave b 2)):=by
 simp only [entry,Bool.and_eq_true] at h
 obtain ⟨⟨⟨hm,ht⟩,hb⟩,hp⟩:=h
 refine ⟨?_,?_,?_,?_⟩
 · intro r hr
   have hh:=lt_ok (d:=4) (n:=14) (by decide) hm hr
   simpa only [fastWave,norm_eq,Ready] using hh
 · intro ho
   simpa only [ho,Bool.not_true,Bool.false_or,Bool.and_eq_true,fastWave,norm_eq,Ready] using ht
 · intro hs
   simpa only [hs,bne_self_eq_false,Bool.false_or,fastWave,norm_eq,Ready] using hb
 · intro b h1 h2 he
   have hw:=lt_ok (by decide) hp (i:=b-1) (by omega)
   simpa only [show b-1+1=b by omega,he,Bool.not_true,Bool.false_or,joinOK,
    Bool.and_eq_true,fastWave,norm_eq,Ready] using hw
def series (k:Nat) (y:Int):Nat->Wave:=
 if y=-1 then topWave else wave (color k (group k y)) (y-16*group k y).toNat
lemma trace_at {k:Nat} {y j:Int} (r:Nat) (hj:0<= j) (hj':j<= (2:Int)^k-7)
  (hy:y=16*j+r) (hlo:r=0->j=0) (hhi:16< r->j=(2:Int)^k-7):
  series k y=wave (color k j) r:=by
 have hg:group k y=j:=by unfold group;omega
 rw [series,if_neg (show y ≠ -1 by omega),hg,show (y-16*j).toNat=r by omega]
lemma eight {k:Nat} (hk:3<= k):8<= (2:Int)^k:=by
 have h1:(2:Nat)^3<= (2:Nat)^k:=Nat.pow_le_pow_right (by decide:0< (2:Nat)) hk
 change 8<= ((↑(2:Nat)):Int)^k
 rw [← Int.natCast_pow]
 omega
lemma trace_ready (ok:Complete) (k:Nat) (y:Int)
  (hk:3<= k) (hl:0<= y) (hu:y<=16*2^k-96):
  Ready (series k (y-1)) (series k y) (series k (y+1)):=by
 have h8:=eight hk
 let j:=group k y
 have hj:0<= j:=by unfold j group;rw [Int.le_min];constructor<;>omega
 have hj':j<= (2:Int)^k-7:=by unfold j group;omega
 have hy:16*j<= y/\y<=16*j+16/\(16*j=y->j=0):=by unfold j group;omega
 obtain ⟨ha,hb,hc⟩:=colors_sound hk hj hj'
 obtain ⟨hm,ht,he,hp⟩:=within (ok _ ha hb)
 by_cases h0:y=16*j
 · rw [show y-1=-1 by omega,show series k (-1)=topWave by simp [series],
    trace_at (y:=y) 0 hj hj' (by omega) (by omega) (by omega),
    trace_at (y:=y+1) 1 hj hj' (by omega) (by omega) (by omega)]
   exact (ht (by rw [hc];exact decide_eq_true (by omega))).1
 by_cases h1:y=16*j+1
 · rw [trace_at (y:=y) 1 hj hj' (by omega) (by omega) (by omega),
    trace_at (y:=y+1) 2 hj hj' (by omega) (by omega) (by omega)]
   by_cases hz:j=0
   · rw [trace_at (y:=y-1) 0 hj hj' (by omega) (by omega) (by omega)]
     exact (ht (by rw [hc];exact decide_eq_true hz)).2
   · have hs:0<= j-1:=by omega
     have hs':j-1<= (2:Int)^k-7:=by omega
     rw [trace_at (y:=y-1) 16 hs hs' (by omega) (by omega) (by omega)]
     obtain ⟨ha',hb',_⟩:=colors_sound hk hs hs'
     have hw:=pairs_sound hk hs (by omega)
     rw [show j-1+1=j by omega] at hw
     exact ((within (ok _ ha' hb')).2.2.2 _ ha hb hw).2
 by_cases h2:y=16*j+16
 · rw [trace_at (y:=y-1) 15 hj hj' (by omega) (by omega) (by omega),
    trace_at (y:=y) 16 hj hj' (by omega) (by omega) (by omega)]
   by_cases hz:j=(2:Int)^k-7
   · rw [trace_at (y:=y+1) 17 hj hj' (by omega) (by omega) (by omega)]
     apply he
     rw [hc]
     change (min 11 ((2:Int)^k-j)).toNat=7
     omega
   · have hs:0<= j+1:=by omega
     have hs':j+1<= (2:Int)^k-7:=by omega
     rw [trace_at (y:=y+1) 1 hs hs' (by omega) (by omega) (by omega)]
     obtain ⟨ha',hb',_⟩:=colors_sound hk hs hs'
     exact (hp _ ha' hb' (pairs_sound hk hj (by omega))).1
 let r:=(y-16*j-2).toNat
 have hr:(r:Int)=y-16*j-2:=by unfold r;omega
 rw [trace_at (y:=y-1) (r+1) hj hj' (by omega) (by omega) (by omega),
   trace_at (y:=y) (r+2) hj hj' (by omega) (by omega) (by omega),
   trace_at (y:=y+1) (r+3) hj hj' (by omega) (by omega) (by omega)]
 exact hm r (by omega)
lemma series_eq (k:Nat) (t y x:Int)
  (hk:3<= k) (ht:-194<= t) (hx:-33<= x):
  grid k t y x=(series k y (x+33).toNat).bit (t+194).toNat:=by
 unfold grid series
 by_cases h:y=-1
 · have hp:=eight hk
   simp only [if_pos h,if_neg (show ¬t+32*((2:Int)^k+1)<30 by omega),
    B,topWave,Wave.bit,Nat.not_lt_zero,↓reduceIte,Nat.zero_add,Nat.sub_zero]
   rcases show (t+194).toNat%2=0\/(t+194).toNat%2=1 by omega with h0 | h0 <;>
    rw [h0]<;>split
   all_goals
    first | rw [decide_eq_true (show (t+x)%2=0 by omega)] | rw [decide_eq_false (show ¬(t+x)%2=0 by omega)]
    decide
 · rw [if_neg h,if_neg h,if_neg (by omega)]
lemma early (k:Nat) (t y x:Int) (ht:t < -194) (hy:0<= y):
  stn (grid k) t y x:=by
 have hh:grid k t (y-1) (x-1)=grid k t (y-1) (x+1):=by
  by_cases h:y-1=-1
  · rw [h,grid_wall,grid_wall]
    split
    · rfl
    · exact B_same (by omega)
  · rw [centerBG _ _ _ _ (by omega) (by omega),centerBG _ _ _ _ (by omega) (by omega)]
 have one (i:Int):=centerBG k t y i (by omega) hy
 have two (i:Int):=centerBG k t (y+1) i (by omega) (by omega)
 unfold stn
 rw [hh,centerBG _ (t+2) _ _ (by omega) hy,
   centerBG _ (t+1) _ _ (by omega) hy,B_same (s:=t+2) (z:=t) (by omega),
   B_opp (s:=t+1) (z:=t) (by omega)]
 simp only [one,two]
 exact (show ∀ a b c:Bool,c=rule a b a c c c c c c (!c) from by decide) _ _ _
lemma hits_aux (ok:Complete) (k:Nat) (t y x:Int) (hk:3<= k) (hy:0<= y)
  (hit:∃ a b,Near y x a b/\Zone k a b):stn (grid k) t y x:=by
 obtain ⟨a,b,hn,hz⟩:=hit
 unfold Near at hn
 unfold Zone Cores at hz
 have hg:0<= mag (dx b):=by unfold mag;split<;>omega
 have hu:y<=16*2^k-96:=by omega
 by_cases ht:t < -194
 · exact early _ _ _ _ ht hy
 have hr:=line_update (trace_ready ok k y hk hy hu) (x+32).toNat (t+194).toNat (by omega)
 have h (z:Int) (w i:Int) (ht':-194<= z) (hi:-33<= i):=series_eq k z w i hk ht' hi
 unfold stn
 simp only [fun w => h (t+2) w x (by omega) (by omega),fun w => h (t+1) w x (by omega) (by omega),
  fun w => h t w (x-1) (by omega) (by omega),fun w => h t w x (by omega) (by omega),
  fun w => h t w (x+1) (by omega) (by omega)]
 rw [show (x-1+33).toNat=(x+32).toNat by omega,
   show (x+33).toNat=(x+32).toNat+1 by omega,
   show (x+1+33).toNat=(x+32).toNat+2 by omega,
   show (t+2+194).toNat=(t+194).toNat+2 by omega,
   show (t+1+194).toNat=(t+194).toNat+1 by omega]
 exact hr
end ACtr
namespace ABr
open ABit ACmp
def ptOK (id:Nat) (r c lag:Int):Bool:=
 periodic (record id)&&decide (0< per (record id)/\18*r.toNat+c.toNat<324/\0<= lag)
def preword (d:Nat):Nat:=
 (reps 2 (d/2+1)*(if d%2=0 then 1 else 2))%(1 <<< d)
lemma preword_bit (d t:Nat) (ht:t< d):
  (preword d).testBit t=decide (((t:Int)-d)%2=0):=by
 have hw:(if d%2=0 then 1 else 2:Nat)<2^2:=by split<;>decide
 rw [preword,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,decide_eq_true ht,
  Bool.true_and,cycle_bit (by decide:0<2) hw _ _ (by omega)]
 rcases (show d%2=0\/d%2=1 by omega) with hd|hd <;>
  rcases (show t%2=0\/t%2=1 by omega) with hx|hx <;>
  rw [hd,hx]
 · rw [decide_eq_true (by omega:((t:Int)-d)%2=0)];rfl
 · rw [decide_eq_false (by omega:¬ ((t:Int)-d)%2=0)];rfl
 · rw [decide_eq_false (by omega:¬ ((t:Int)-d)%2=0)];rfl
 · rw [decide_eq_true (by omega:((t:Int)-d)%2=0)];rfl
def esource (q k:Nat):Nat:=
 gather (state q) k 0 ((cut q+per q)/256+1)
def eWave (id:Nat) (r c lag:Int):Wave:=
 let q:=record id
 ⟨lag.toNat+cut q,per q,
  (esource q (18*r.toNat+c.toNat) <<< lag.toNat)+preword lag.toNat⟩
lemma eWave_get (id:Nat) (r c lag:Int) (ok:ptOK id r c lag=true)
  (t:Nat):(eWave id r c lag).bit t=point id ((t:Int)-lag) r c:=by
 simp only [ptOK,Bool.and_eq_true,decide_eq_true_eq] at ok
 obtain ⟨hp,hL,hk,hlag⟩:=ok
 let q:=record id
 let H:=lag.toNat+cut q
 let L:=per q
 refine of_period (H:=H) hL (fun u => (eWave id r c lag).bit u =
  point id ((u:Int)-lag) r c) ?_ ?_ t
 · intro u hu
   change u< H+L at hu
   have hidx:(if u< H then u else H+(u-H)%L)=u:=by
    split
    · rfl
    · rw [Nat.mod_eq_of_lt (show u-H< L by omega)]
      omega
   change ((esource q (18*r.toNat+c.toNat) <<< lag.toNat) +
    preword lag.toNat).testBit (if u< H then u else H+(u-H)%L)=_
   have hpre:preword lag.toNat<2^lag.toNat:=by
    unfold preword
    rw [Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
   rw [hidx,Nat.shiftLeft_eq,Nat.mul_comm _ (2^lag.toNat),
    Nat.testBit_two_pow_mul_add _ hpre,point]
   by_cases h:u< lag.toNat
   · rw [if_pos h,if_pos (by omega:(u:Int)-lag<0),preword_bit _ _ h,
     Int.toNat_of_nonneg hlag]
   · have hlen:u-lag.toNat< ((cut q+per q)/256+1)*256:=by
      unfold H L at hu
      omega
     rw [if_neg h,if_neg (by omega:¬ (u:Int)-lag<0),esource,
      gather_bit _ _ _ _ _ hk hlen,Nat.zero_add,atCell,show ((u:Int)-lag).toNat=u-lag.toNat by omega]
 · intro u hu ih
   rw [Wave.periodic _ (show (eWave id r c lag).cut<= u from hu)
    (show (eWave id r c lag).period ∣ per (record id) from Nat.dvd_refl _),ih]
   change point id ((u:Int)-lag) r c=point id (↑(u+per q:Nat)-lag) r c
   unfold H at hu
   simp only [point,if_neg (by omega:¬ (u:Int)-lag<0),
    if_neg (by omega:¬ (↑(u+per q:Nat):Int)-lag<0),atCell]
   rw [show (↑(u+per q:Nat)-lag:Int).toNat=((u:Int)-lag).toNat+per q by omega,
    state_periodic (r:=q) hp _ (by omega)]
end ABr
namespace ACtr
open ABr ABit ADfa Front137
def agree (a b:Wave):Bool:=
 let m:=max a.cut b.cut+Nat.lcm a.period b.period
 decide (0< a.period/\0< b.period) &&
  (a.word m%(1 <<< m) == b.word m%(1 <<< m))
lemma agree_get (a b:Wave) (h:agree a b=true) (n:Nat):
  a.bit n=b.bit n:=by
 simp only [agree,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 obtain ⟨⟨ha,hb⟩,hw⟩:=h
 refine of_period (H:=max a.cut b.cut) (Nat.lcm_pos ha hb)
  (fun t => a.bit t=b.bit t) ?_ ?_ n
 · intro t ht
   have h':=congrArg (fun z:Nat => z.testBit t) hw
   simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,
    decide_eq_true ht,Bool.true_and,a.word_bit ha _ _ ht,b.word_bit hb _ _ ht] at h'
   exact h'
 · intro t ht h'
   rw [a.periodic (by omega) (Nat.dvd_lcm_left _ _),b.periodic (by omega)
    (Nat.dvd_lcm_right _ _)]
   exact h'
def fixId (id:Nat) (f:Nat->Bool):=match id*1 with
 | 0 => f 0
 | k+1 => f (k+1)
lemma fixId_eq (id:Nat) (f:Nat->Bool):fixId id f=f id:=by
 unfold fixId
 rw [Nat.mul_one]
 cases id<;>rfl
def sideOK (w:Wave) (id:Nat) (r c shift:Int):Bool:=
 fixId id fun id => decide (shift%2=0)&&ptOK id r c (194-shift) &&
  agree w (eWave id r c (194-shift))
lemma sideOK_get (w:Wave) (id:Nat) (r c shift t:Int)
  (h:sideOK w id r c shift=true):
  (if t < -194 then B t else w.bit (t+194).toNat) =
   ACmp.point id (t+shift) r c:=by
 simp only [sideOK,fixId_eq,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨⟨he,hg⟩,ha⟩:=h
 split
 · have hz:=hg
   simp only [ptOK,Bool.and_eq_true,decide_eq_true_eq] at hz
   rw [ACmp.point,if_pos (show t+shift<0 by omega)]
   exact B_same (by omega)
 · rw [agree_get _ _ ha,eWave_get _ _ _ _ hg,
   show (((t+194).toNat:Int)-(194-shift))=t+shift by omega]
def sideTest (c r i:Nat):Bool:=
 let (id,first,n,small):=colors c
 let x:=(i:Int)-33
 let e:=(n:Int)-(r:Int)/16
 if (r=0/\first=false)\/(r=17/\n≠7) then true
 else if 7+mag (dx x)<= e then
  if -31<= x/\x<=32 then true
  else sideOK (wave c r i) id (36-mag x) r 68
 else
  let z:=tailId small e (dx x)
  sideOK (wave c r i) z ((r:Int)%16) (1+(x-1)%16) (32*(e-depth z))
def sideData (c:Nat):Bool:=
 Pck.allLt 5 18 fun r => Pck.allLt 7 68 (sideTest c r)
def SidesValid:= ∀ c:Nat,1<= c->c<=50->sideData c=true
variable (sides_test:SidesValid)
include sides_test
lemma side_test_get {c r i:Nat} (hc:1<= c) (hc':c<=50) (hr:r<18)
  (hi:i<68):sideTest c r i=true:=by
 have h:=sides_test c hc hc'
 unfold sideData at h
 exact Pck.lt_ok (by decide) (Pck.lt_ok (by decide) h hr) hi
lemma grid_side (k:Nat) (t y x:Int) (hk:3<= k) (hxl:-33<= x) (hxu:x<=34)
  (hyl:0<= y) (hyu:y<=16*2^k-95) (hz:¬ Zone k y x):
  grid k t y x=if Cores k y x then readC k t y x else readE k t y x:=by
 have hp:(8:Int)<=2^k:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_add_of_le hk
  rw [Int.pow_add]
  have h0:(0:Int)<2^m:=Int.pow_pos (by decide)
  change 8<=8*(2:Int)^m
  omega
 let j:=group k y
 let r:=(y-16*j).toNat
 let i:=(x+33).toNat
 have hj:0<= j:=by unfold j group;omega
 have hu:j<= (2:Int)^k-7:=by unfold j group;omega
 have hri:(r:Int)=y-16*j:=by unfold r j group;omega
 have hr:r<18:=by unfold j group at hri;omega
 have hi:i<68:=by unfold i;omega
 have hix:(i:Int)-33=x:=by unfold i;omega
 have hm:(r:Int)%16=y%16:=by omega
 have hd:(r:Int)/16=y/16-j:=by omega
 have hx:mag (dx x)<=3:=by unfold mag dx;split<;>omega
 let n:=(min 11 ((2:Int)^k-j)).toNat
 have hn:(n:Int)=min 11 ((2:Int)^k-j):=by unfold n;omega
 have hskip:¬ ((r=0/\decide (j=0)=false)\/(r=17/\n≠7)):=by
  simp only [decide_eq_false_iff_not]
  have he:j=min ((2:Int)^k-7) (max 0 ((y-1)/16)):=rfl
  omega
 obtain ⟨hc,hc',he⟩:=colors_sound hk hj hu
 have h:=side_test_get sides_test hc hc' hr hi
 simp only [sideTest,he,hix] at h
 rw [if_neg hskip] at h
 rw [grid,if_neg (show y ≠ -1 by omega)]
 by_cases hcore:Cores k y x
 · have hb:¬ (-31<= x/\x<=32):=fun a => hz ⟨a.1,a.2,hyl,hcore⟩
   rw [if_pos hcore]
   unfold Cores at hcore
   have hl:7+mag (dx x)<= (n:Int)-(r:Int)/16:=by omega
   rw [if_pos hl,if_neg hb] at h
   have hm1:1<= mag (dx x):=by unfold mag dx;split<;>omega
   have hjc:col y=j:=by unfold col j group;omega
   have hrc:locC y=(r:Int):=by rw [locC,hjc,hri]
   rw [readC,hrc,hjc]
   exact sideOK_get _ _ _ _ _ _ h
 · rw [if_neg hcore]
   unfold Cores at hcore
   have hl:¬ 7+mag (dx x)<= (n:Int)-(r:Int)/16:=by omega
   have heq:(n:Int)-(r:Int)/16=2^k-y/16:=by omega
   rw [if_neg hl] at h
   rw [heq,hm] at h
   exact sideOK_get _ _ _ _ _ _ h
lemma grid_C (k:Nat) (t y x:Int) (hk:3<= k) (hxl:-33<= x) (hxu:x<=34)
  (hyl:0<= y) (hyu:y<=16*2^k-95) (hc:Cores k y x) (hz:¬ Zone k y x):
  grid k t y x=readC k t y x:=by
 rw [grid_side sides_test k t y x hk hxl hxu hyl hyu hz,if_pos hc]
lemma grid_E (k:Nat) (t y x:Int) (hk:3<= k) (hxl:-33<= x) (hxu:x<=34)
  (hyl:0<= y) (hyu:y<=16*2^k-95) (hc:¬ Cores k y x):
  grid k t y x=readE k t y x:=by
 rw [grid_side sides_test k t y x hk hxl hxu hyl hyu (fun h => hc h.2.2.2),if_neg hc]
end ACtr
namespace ACtr
open ABr ADfa
def wallId (alt:Bool × Bool) (d:Int):Nat:=
 let left:=if alt.1 then [175,294,409] else [175,176,291]
 let right:=if alt.2 then [410,175,76] else [292,293,76]
 if d<0 then (left[(d+3).toNat]?).getD 65535 else (right[d.toNat]?).getD 65535
def wall (alt:Bool × Bool) (g r x:Int):Bool:=
 ACmp.point (wallId alt (dx x)) g r (1+(x-1)%16)
end ACtr
namespace ACtr
open ABr Front137
structure GridCert (G:Nat->Gr):Prop where
 grid_C (k:Nat) (t y x:Int):3<= k->-33<= x->x<=34->0<= y->y<=16*2^k-95 ->
  Cores k y x->¬ Zone k y x->G k t y x=readC k t y x
 grid_E (k:Nat) (t y x:Int):3<= k->-33<= x->x<=34->0<= y->y<=16*2^k-95 ->
  ¬ Cores k y x->G k t y x=readE k t y x
 grid_wall (k:Nat) (t x:Int):G k t (-1) x =
  if t+32*((2:Int)^k+1)<30 then B t else B (t+x)
 hits (k:Nat) (t y x:Int):3<= k->0<= y ->
  (∃ a b,Near y x a b/\Zone k a b)->stn (G k) t y x
 centerBG:CBg G
structure WallCert:Prop where
 spec (alt:Bool × Bool) (g x:Int): -33<= x->x<=34 ->
  wall alt g 15 x=if g<30 then B g else B (g+x)
 step (alt:Bool × Bool) (g x:Int): -32<= x->x<=33 ->
  wall alt (g+2) 15 x=ABit.rule
   (wall alt g 14 (x-1)) (wall alt g 14 x) (wall alt g 14 (x+1))
   (wall alt g 15 (x-1)) (wall alt g 15 x) (wall alt g 15 (x+1))
   (B g) (B g) (B g) (wall alt (g+1) 15 x)
end ACtr
namespace ACtr
open ADfa.Pck
def piece (a n:Nat):Bool:=
 allLt 3 n (fun d => entry (a+d)&&sideData (a+d))
lemma closure
  (h0:piece 1 2=true)
  (h1:piece 3 8=true)
  (h2:piece 11 2=true)
  (h3:piece 13 8=true)
  (h4:piece 21 8=true)
  (h5:piece 29 8=true)
  (h6:piece 37 8=true)
  (h7:piece 45 6=true):
  GridCert grid:=by
 have checked (c:Nat) (lo:1<= c) (hi:c<=50):entry c=true/\sideData c=true:=by
  rw [← Bool.and_eq_true]
  have usePart {a n:Nat} (h:piece a n=true) (hn:n<=8)
    (hc:a<= c) (he:c< a+n):(entry c&&sideData c)=true:=by
   have hw:=lt_ok (d:=3) (n:=n) hn h (i:=c-a) (by omega)
   rwa [show a+(c-a)=c by omega] at hw
  by_cases w0:c<3
  · exact usePart h0 (by decide) (by omega) (by omega)
  by_cases w1:c<11
  · exact usePart h1 (by decide) (by omega) (by omega)
  by_cases w2:c<13
  · exact usePart h2 (by decide) (by omega) (by omega)
  by_cases w3:c<21
  · exact usePart h3 (by decide) (by omega) (by omega)
  by_cases w4:c<29
  · exact usePart h4 (by decide) (by omega) (by omega)
  by_cases w5:c<37
  · exact usePart h5 (by decide) (by omega) (by omega)
  by_cases w6:c<45
  · exact usePart h6 (by decide) (by omega) (by omega)
  exact usePart h7 (by decide) (by omega) (by omega)
 have s:SidesValid:=fun c l h => (checked c l h).2
 exact ⟨grid_C s,grid_E s,grid_wall,hits_aux (fun c l h => (checked c l h).1),centerBG⟩
end ACtr
namespace ACtr
lemma piece0:piece 1 2=true:=by
 unfold piece
 apply ADfa.Pck.allLt_of_forall (d:=3) (n:=2) (f:=fun d=>entry (1+d)&&sideData (1+d)) (by decide)
 intro d hd
 have h1:(entry 1&&sideData 1)=true:=by decide +kernel
 have h2:(entry 2&&sideData 2)=true:=by decide +kernel
 have hc:d=0\/d=1:=by omega
 rcases hc with rfl|rfl
 all_goals simp [h1,h2]
lemma piece1:piece 3 8=true:=by
 unfold piece
 apply ADfa.Pck.allLt_of_forall (d:=3) (n:=8) (f:=fun d=>entry (3+d)&&sideData (3+d)) (by decide)
 intro d hd
 have h3:(entry 3&&sideData 3)=true:=by decide +kernel
 have h4:(entry 4&&sideData 4)=true:=by decide +kernel
 have h5:(entry 5&&sideData 5)=true:=by decide +kernel
 have h6:(entry 6&&sideData 6)=true:=by decide +kernel
 have h7:(entry 7&&sideData 7)=true:=by decide +kernel
 have h8:(entry 8&&sideData 8)=true:=by decide +kernel
 have h9:(entry 9&&sideData 9)=true:=by decide +kernel
 have h10:(entry 10&&sideData 10)=true:=by decide +kernel
 have hc:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6\/d=7:=by omega
 rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 all_goals simp [h3,h4,h5,h6,h7,h8,h9,h10]
lemma piece2:piece 11 2=true:=by
 unfold piece
 apply ADfa.Pck.allLt_of_forall (d:=3) (n:=2) (f:=fun d=>entry (11+d)&&sideData (11+d)) (by decide)
 intro d hd
 have h11:(entry 11&&sideData 11)=true:=by decide +kernel
 have h12:(entry 12&&sideData 12)=true:=by decide +kernel
 have hc:d=0\/d=1:=by omega
 rcases hc with rfl|rfl
 all_goals simp [h11,h12]
lemma piece3:piece 13 8=true:=by
 unfold piece
 apply ADfa.Pck.allLt_of_forall (d:=3) (n:=8) (f:=fun d=>entry (13+d)&&sideData (13+d)) (by decide)
 intro d hd
 have h13:(entry 13&&sideData 13)=true:=by decide +kernel
 have h14:(entry 14&&sideData 14)=true:=by decide +kernel
 have h15:(entry 15&&sideData 15)=true:=by decide +kernel
 have h16:(entry 16&&sideData 16)=true:=by decide +kernel
 have h17:(entry 17&&sideData 17)=true:=by decide +kernel
 have h18:(entry 18&&sideData 18)=true:=by decide +kernel
 have h19:(entry 19&&sideData 19)=true:=by decide +kernel
 have h20:(entry 20&&sideData 20)=true:=by decide +kernel
 have hc:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6\/d=7:=by omega
 rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 all_goals simp [h13,h14,h15,h16,h17,h18,h19,h20]
lemma piece4:piece 21 8=true:=by
 unfold piece
 apply ADfa.Pck.allLt_of_forall (d:=3) (n:=8) (f:=fun d=>entry (21+d)&&sideData (21+d)) (by decide)
 intro d hd
 have h21:(entry 21&&sideData 21)=true:=by decide +kernel
 have h22:(entry 22&&sideData 22)=true:=by decide +kernel
 have h23:(entry 23&&sideData 23)=true:=by decide +kernel
 have h24:(entry 24&&sideData 24)=true:=by decide +kernel
 have h25:(entry 25&&sideData 25)=true:=by decide +kernel
 have h26:(entry 26&&sideData 26)=true:=by decide +kernel
 have h27:(entry 27&&sideData 27)=true:=by decide +kernel
 have h28:(entry 28&&sideData 28)=true:=by decide +kernel
 have hc:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6\/d=7:=by omega
 rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 all_goals simp [h21,h22,h23,h24,h25,h26,h27,h28]
lemma piece5:piece 29 8=true:=by
 unfold piece
 apply ADfa.Pck.allLt_of_forall (d:=3) (n:=8) (f:=fun d=>entry (29+d)&&sideData (29+d)) (by decide)
 intro d hd
 have h29:(entry 29&&sideData 29)=true:=by decide +kernel
 have h30:(entry 30&&sideData 30)=true:=by decide +kernel
 have h31:(entry 31&&sideData 31)=true:=by decide +kernel
 have h32:(entry 32&&sideData 32)=true:=by decide +kernel
 have h33:(entry 33&&sideData 33)=true:=by decide +kernel
 have h34:(entry 34&&sideData 34)=true:=by decide +kernel
 have h35:(entry 35&&sideData 35)=true:=by decide +kernel
 have h36:(entry 36&&sideData 36)=true:=by decide +kernel
 have hc:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6\/d=7:=by omega
 rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 all_goals simp [h29,h30,h31,h32,h33,h34,h35,h36]
lemma piece6:piece 37 8=true:=by
 unfold piece
 apply ADfa.Pck.allLt_of_forall (d:=3) (n:=8) (f:=fun d=>entry (37+d)&&sideData (37+d)) (by decide)
 intro d hd
 have h37:(entry 37&&sideData 37)=true:=by decide +kernel
 have h38:(entry 38&&sideData 38)=true:=by decide +kernel
 have h39:(entry 39&&sideData 39)=true:=by decide +kernel
 have h40:(entry 40&&sideData 40)=true:=by decide +kernel
 have h41:(entry 41&&sideData 41)=true:=by decide +kernel
 have h42:(entry 42&&sideData 42)=true:=by decide +kernel
 have h43:(entry 43&&sideData 43)=true:=by decide +kernel
 have h44:(entry 44&&sideData 44)=true:=by decide +kernel
 have hc:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6\/d=7:=by omega
 rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 all_goals simp [h37,h38,h39,h40,h41,h42,h43,h44]
lemma piece7:piece 45 6=true:=by
 unfold piece
 apply ADfa.Pck.allLt_of_forall (d:=3) (n:=6) (f:=fun d=>entry (45+d)&&sideData (45+d)) (by decide)
 intro d hd
 have h45:(entry 45&&sideData 45)=true:=by decide +kernel
 have h46:(entry 46&&sideData 46)=true:=by decide +kernel
 have h47:(entry 47&&sideData 47)=true:=by decide +kernel
 have h48:(entry 48&&sideData 48)=true:=by decide +kernel
 have h49:(entry 49&&sideData 49)=true:=by decide +kernel
 have h50:(entry 50&&sideData 50)=true:=by decide +kernel
 have hc:d=0\/d=1\/d=2\/d=3\/d=4\/d=5:=by omega
 rcases hc with rfl|rfl|rfl|rfl|rfl|rfl
 all_goals simp [h45,h46,h47,h48,h49,h50]
end ACtr
namespace ACtr
open AEx ADfa ABr
def Opening (n:Nat) (r:Rg):Prop:= ∃ m:Nat,∃ h i:Int,
 n=m+1+r.k/\r.lo=(2*h+1)*r.p/\r.x=2*i*r.p /\
 Ins m h i/\mark m h i 0=true
lemma opening {n:Nat} {h i:Int} {r:Rg}
  (he:actual n h i=some r):Opening n r:=by
 induction n generalizing h i r with
 | zero => contradiction
 | succ n ih =>
  rw [actual] at he
  split at he
  · rename_i hin
    split at he
    · rename_i hm
      obtain rfl:=Option.some.inj he
      have hp:=(splitInside _ _ _).mp hin
      have hl:=mark_bounds hp (bit2 i) hm.2
      have hz:=hm.2
      rw [mark_bit _ _ _ (bit2 i)] at hz
      refine ⟨n,h/2,i/2+i%2,rfl,?_,?_,?_,hz⟩
      · simp [Rg.fresh,Rg.p]
      · simp [Rg.fresh,Rg.p]
      · unfold Ins at *
        omega
    · cases hx:actual n (h/2) (i/2) with
      | none => simp [hx] at he
      | some z =>
       simp only [hx,Option.bind,advance] at he
       split at he
       · obtain rfl:=Option.some.inj he
         obtain ⟨m,a,b,hn,hl,hx,hi,hm⟩:=ih hx
         refine ⟨m,a,b,?_,?_,?_,hi,hm⟩
         · simp [Rg.grow,hn,Nat.add_assoc]
         · rw [Rg.grow_p,Int.mul_left_comm _ 2]
           simp only [Rg.grow,hl]
         · rw [Rg.grow_p,Int.mul_left_comm (2*b) 2]
           simp only [Rg.grow,hx]
       · contradiction
  · contradiction
def Room (n:Nat) (r:Rg):Prop:=r.Geometry n/\3<= r.k
lemma room {n:Nat} {h i:Int} {r:Rg}
  (he:coreR n h i=some r):Room n r:=by
 obtain ⟨ha,hb⟩:=crAct he
 have hp:=(Rg.depth_bounds ha hb).1
 refine ⟨ha.1,?_⟩
 by_cases hn:3<= r.k
 · exact hn
 exfalso
 unfold Rg.p at hp
 rcases (show r.k=0\/r.k=1\/r.k=2 by omega) with q|q|q <;>
  rw [q] at hp<;>revert hp<;>decide
end ACtr
namespace ACtr
open AEx ADfa ADfa.Pck
def suffix (q:Nat):Dfa137 Nat:=⟨q,tiles.next⟩
def borrow (x:Int):=if x<0 then (-1:Int) else 0
lemma splice (m:Dfa137 Nat) (n k:Nat) (h i a b:Int)
  (ha:-2^k<= a/\a<2^k) (hb:-2^k<= b/\b<2^k):
  m.read (n+k) (h*2^k+a) (i*2^k+b) =
   (Dfa137.mk (m.read n (h+borrow a) (i+borrow b)) m.next).read k a b:=by
 induction k generalizing a b with
 | zero =>
  simp only [Int.pow_zero] at *
  simp only [Nat.add_zero,Int.mul_one,Dfa137.read]
  have eq (x:Int) (hx:-1<= x/\x<1):borrow x=x:=by unfold borrow;split<;>omega
  rw [eq a ha,eq b hb]
 | succ k ih =>
  rw [Int.pow_succ] at ha hb
  rw [Int.pow_succ,← Int.mul_assoc,← Int.mul_assoc,Nat.add_succ,Dfa137.read,Dfa137.read]
  rw [show (h*2^k*2+a)/2=h*2^k+a/2 by omega,show (i*2^k*2+b)/2=i*2^k+b/2 by omega,
   show (h*2^k*2+a)%2=a%2 by omega,show (i*2^k*2+b)%2=b%2 by omega]
  rw [ih _ _ (by omega) (by omega)]
  have shift (x:Int):borrow (x/2)=borrow x:=by unfold borrow;split<;>split<;>omega
  rw [shift,shift]
def outAt (q k:Nat) (a b:Int):=tile ((suffix q).read k a b)
def colD (b:Int) (j:Fin 3):=(j.val:Int)-3*b
def wallSet (b:Int):Nat:=if b=0 then
 0x80080000000000000020010000000040000000000000000500001000000000000000000000000680000000000000000000000010000000000008000000
 else 0x200000000000010008000000020000000000000000280000800000000000008010000000140000000000000000000000008000400000004000000
def endSet (b:Int):Nat:=if b=0 then
 0x4000000000000000004042000000020000000000000100000000104020800000000000000000000000000000100400000000000004100000000
 else 0x400221000000000000000000000200000000000000000000000000000000000000082010400000000000000000000000000002088200000010000002080000000
def wallOk (q k:Nat) (b:Int):= ∃ u:Bool,∀ j:Fin 3,
 outAt q k (-1) (colD b j)=wallId (u,u) (colD b j)
instance (q k:Nat) (b:Int):Decidable (wallOk q k b):=by unfold wallOk;infer_instance
def tailOk (q k:Nat) (b:Int):= ∀ j:Fin 3,∀ l:Fin 4,let e:=6+(l.val:Int)
 e<=2^k-> outAt q k (-e) (colD b j)=tailId (decide (k=3)) e (colD b j)
instance (q k:Nat) (b:Int):Decidable (tailOk q k b):=by unfold tailOk;infer_instance
def known (set:Nat) (q:Nat):=q<519/\set.testBit q=true
instance (s q:Nat):Decidable (known s q):=by unfold known;infer_instance
def labelsOK (q:Nat) (b:Int):=
 (marked (tileSeed q) b=true ->
  known (wallSet b) (tiles.next q 0 b)/\known (endSet b) (tiles.next q 1 b) /\
  tailOk (tiles.next q 1 b) 3 b) /\
 ((wallSet b).testBit q=true->known (wallSet b) (tiles.next q 1 b)/\wallOk q 3 b) /\
 ((endSet b).testBit q=true->known (endSet b) (tiles.next q 1 b)/\tailOk q 4 b)
instance (q:Nat) (b:Int):Decidable (labelsOK q b):=by unfold labelsOK;infer_instance
lemma labels_checked :
 allLt 10 519 (fun q => decide (labelsOK q 0/\labelsOK q 1))=true:=by decide +kernel
lemma label_bound {q:Nat} {b:Int} (hq:q<519) (hb:Bit b):labelsOK q b:=by
 have he:=of_decide_eq_true (lt_ok (by decide) labels_checked hq)
 unfold Bit at hb
 rcases (show b=0\/b=1 by omega) with rfl|rfl
 · exact he.1
 · exact he.2
lemma suffix_more (q k:Nat) (a d b:Int) (ha:-2^k<= a/\a<0)
  (hd:-2^k<= d/\d<2^k) (hb:Bit b) (hdb:borrow d=-b):
  outAt q (k+1) a d=outAt (tiles.next q 1 b) k a d:=by
 have h:=splice (suffix q) 1 k 0 0 a d (by omega) hd
 simp only [Int.zero_mul,Int.zero_add,hdb,show borrow a=-1 by unfold borrow;rw [if_pos ha.2]] at h
 unfold outAt
 rw [Nat.add_comm,h]
 unfold Bit at hb
 rcases (show b=0\/b=1 by omega) with rfl|rfl<;>rfl
lemma power8 {k:Nat} (hk:3<= k):(8:Int)<=2^k:=by
 induction hk with
 | refl => decide
 | @step k hk ih => rw [Int.pow_succ];omega
lemma col_info {b:Int} (hb:Bit b) (j:Fin 3):
  (-3<= colD b j/\colD b j<=2)/\borrow (colD b j)=-b:=by
 unfold Bit at hb
 unfold borrow colD
 split<;>omega
lemma walls_ok {q k:Nat} {b:Int} (hq:known (wallSet b) q)
  (hk:3<= k) (hb:Bit b):wallOk q k b:=by
 induction hk generalizing q with
 | refl => exact ((label_bound hq.1 hb).2.1 hq.2).2
 | @step k hk ih =>
  obtain ⟨u,hu⟩:=ih ((label_bound hq.1 hb).2.1 hq.2).1
  refine ⟨u,fun j => ?_⟩
  have h:=power8 hk
  have hj:=col_info hb j
  rw [suffix_more _ _ _ _ _ (by omega) (by omega) hb hj.2,hu]
lemma ends_ok {q k:Nat} {b:Int} (hq:known (endSet b) q)
  (hk:4<= k) (hb:Bit b):tailOk q k b:=by
 induction hk generalizing q with
 | refl => exact ((label_bound hq.1 hb).2.2 hq.2).2
 | @step k hk ih =>
  change 4<= k at hk
  intro j l e _
  have h:(9:Int)<=2^k:=by
   rw [show k=k-1+1 by omega,Int.pow_succ]
   have:=power8 (k:=k-1) (by omega)
   omega
  have hj:=col_info hb j
  have he:=ih ((label_bound hq.1 hb).2.2 hq.2).1 j l (by omega)
  unfold e
  rw [suffix_more _ _ _ _ _ (by omega) (by omega) hb hj.2]
  simpa only [show decide (k=3)=false by exact decide_eq_false (by omega),
   show decide (k.succ=3)=false by exact decide_eq_false (by omega)] using he
end ACtr
namespace ACtr
open AEx ADfa ABr
lemma part (m k:Nat) (h i b v e:Int) (j:Fin 3)
  (hk:3<= k) (hb:Bit b) (hv:Bit v) (he:1<= e/\e<=2^k):
  block (m+1+k) ((2*h+v+1)*2^k-e) (2*i*2^k+colD b j) =
   outAt (tiles.next (tiles.read m h (i-b)) v b) k (-e) (colD b j):=by
 have hm:=power8 hk
 have hj:=col_info hb j
 have hh:=splice tiles (m+1) k (2*h+v+1) (2*i) (-e) (colD b j) (by omega) (by omega)
 rw [hj.2,show borrow (-e)=-1 by unfold borrow;rw [if_pos (by omega)],
  show 2*h+v+1+ -1=2*h+v by omega,Dfa137.read] at hh
 unfold Bit at hb hv
 rw [show (2*h+v)/2=h by omega,show (2*h+v)%2=v by omega,
  show (2*i+ -b)/2=i-b by omega,show (2*i+ -b)%2=b by omega] at hh
 rw [block,Int.sub_eq_add_neg,hh]
 rfl
def WallLabels (n:Nat) (r:Rg) (alt:Bool × Bool):=
 ∀ d:Int,-3<= d->d<=2->block n (r.lo-1) (r.x+d)=wallId alt d
def EndLabels (n:Nat) (r:Rg):=
 ∀ e d:Int,6<= e->e<=9->e<= r.p->-3<= d->d<=2 ->
  block n (r.lo+r.p-e) (r.x+d)=tailId (decide (r.k=3)) e d
lemma side (m k:Nat) (h i b:Int) (hin:Ins m h i) (hm:mark m h i 0=true)
  (hk:3<= k) (hb:Bit b):
  (∃ u:Bool,∀ j:Fin 3,block (m+1+k) ((2*h+1)*2^k-1) (2*i*2^k+colD b j)
   =wallId (u,u) (colD b j)) /\
  (∀ e:Int,6<= e->e<=9->e<=2^k->∀ j:Fin 3,
     block (m+1+k) ((2*h+1)*2^k+2^k-e) (2*i*2^k+colD b j) =
      tailId (decide (k=3)) e (colD b j)):=by
 have hi:=mark_bounds hin (show Bit 0 by unfold Bit;decide) hm
 have hp:Ins m h (i-b):=by unfold Ins at *;unfold Bit at hb;omega
 have hh:marked (tileSeed (tiles.read m h (i-b))) b=true:=by
  rw [← seed_eq hp]
  change mark _ _ _ _=true
  rw [mark_bit _ _ _ hb,show i-b+b=i by omega,hm]
 obtain ⟨hw,ht,hu⟩:=(label_bound (geo_invariant _ _ _ hp).1 hb).1 hh
 have tq:tailOk (tiles.next (tiles.read m h (i-b)) 1 b) k b:=by
  by_cases eq:k=3
  · rwa [eq]
  exact ends_ok ht (by omega) hb
 obtain ⟨u,h₁⟩:=walls_ok hw hk hb
 constructor
 · refine ⟨u,fun j => ?_⟩
   have p:=power8 hk
   simpa only [Int.add_zero] using (part m k h i b 0 1 j hk hb (by unfold Bit;decide) (by omega)).trans (h₁ j)
 · intro e h6 h9 hep j
   rw [show (2*h+1)*2^k+2^k=(2*h+1+1)*2^k by rw [Int.add_mul (2*h+1) 1,Int.one_mul],
     part m k h i b 1 e j hk hb (by unfold Bit;decide) (by omega)]
   let l:Fin 4:=⟨(e-6).toNat,by omega⟩
   have he:e=6+(l.val:Int):=by dsimp [l];omega
   rw [he]
   exact tq j l (by omega)
lemma labels {n:Nat} {r:Rg} (ho:Opening n r) (hk:3<= r.k):
  (∃ alt,WallLabels n r alt)/\EndLabels n r:=by
 obtain ⟨m,h,i,rfl,hl,hx,hin,hm⟩:=ho
 obtain ⟨⟨l,lh⟩,le⟩:=side m r.k h i 1 hin hm hk (by unfold Bit;decide)
 obtain ⟨⟨s,sh⟩,se⟩:=side m r.k h i 0 hin hm hk (by unfold Bit;decide)
 constructor
 · refine ⟨(l,s),?_⟩
   intro d hd hd'
   rw [hl,hx,Rg.p]
   by_cases hh:d<0
   · have he:=lh ⟨(d+3).toNat,by omega⟩
     rw [show colD 1 ⟨(d+3).toNat,by omega⟩=d by unfold colD;simp only;omega] at he
     rw [he]
     simp [wallId,hh]
   · have he:=sh ⟨d.toNat,by omega⟩
     rw [show colD 0 ⟨d.toNat,by omega⟩=d by unfold colD;simp only;omega] at he
     rw [he]
     simp [wallId,hh]
 · intro e d h6 h9 hp hd hd'
   rw [hl,hx,Rg.p]
   by_cases hh:d<0
   · have he:=le e h6 h9 hp ⟨(d+3).toNat,by omega⟩
     rw [show colD 1 ⟨(d+3).toNat,by omega⟩=d by unfold colD;simp only;omega] at he
     exact he
   · have he:=se e h6 h9 hp ⟨d.toNat,by omega⟩
     rw [show colD 0 ⟨d.toNat,by omega⟩=d by unfold colD;simp only;omega] at he
     exact he
end ACtr
namespace ACtr
open AEx ADfa ABr
lemma to_zone {n:Nat} {r:Rg} {h i:Int}
  (he:crAt n h i=some r) (hm:mid r i):
  Zone r.k (lY r h) (lX r i):=by
 obtain ⟨ha,hb⟩:=crAct he
 have ht:=Rg.depth_bounds ha hb
 unfold Zone Cores lX lY dx mag
 unfold mid at hm
 simp only [Rg.ci,Rg.ch,Rg.gap,Rg.p] at ht
 unfold col at ht hm
 unfold row at ht
 split<;>omega
structure Local (n:Nat) (r:Rg) (h i:Int):Prop where
 hdeep:DCell n h i
 pos:1<= row n h
 hra:row n h=r.lo+(lY r h)/16
 hca:col i=r.x+dx (lX r i)
 rr:locR n h=(lY r h)%16
 cc:locC i=1+(lX r i-1)%16
lemma to_local {n:Nat} {r:Rg} (hr:Room n r) {h i:Int}
  (hy:-2<= lY r h) (hy':lY r h<= size r.k-95)
  (hx:-33<= lX r i) (hx':lX r i<=34):Local n r h i:=by
 have hp:=power8 hr.2
 have hg:=hr.1
 unfold Rg.Geometry Rg.p at hg
 unfold size at hy'
 unfold lY at hy hy'
 unfold lX at hx hx'
 constructor
 · unfold DCell size;omega
 · unfold row;omega
 · unfold row lY;omega
 · unfold col dx lX;omega
 · unfold locR row lY;omega
 · unfold locC col lX;omega
lemma to_core {n:Nat} {r:Rg} {H I:Int} (ha:actual n H I=some r)
  {h i:Int} (hl:Local n r h i) (hy:0<= lY r h)
  (hc:Cores r.k (lY r h) (lX r i)):
  crAt n h i=some r:=by
 have hr:=(actual_active ha).1
 have hd:=hl.hca
 have hh:=hl.hra
 have h₁:0<= r.ci (row n h):=by unfold Rg.ci;omega
 have h₂:7<= r.bias (row n h) (col i):=by
  unfold Rg.bias Rg.ci Rg.ch Rg.gap Rg.p
  unfold Cores mag at hc;omega
 rw [crAt,core_iff]
 constructor
 · apply actual_fill ha
   exact ⟨hr,h₁,by unfold Rg.bias Rg.ch Rg.gap at h₂;omega,by split<;>omega⟩
 · unfold Rg.core Rg.depth;omega
lemma to_side {n:Nat} {r:Rg} {h i:Int} (hl:Local n r h i):
  mid r i ↔ -31<= lX r i/\lX r i<=32:=by
 rw [mid,hl.hca]
 unfold dx;omega
lemma to_wall (alt:Bool × Bool) (d:Int) (h:-3<= d) (h':d<=2):
  wallId alt d≠65535/\depth (wallId alt d)=0:=by
 have ok:∀ v w:Bool,∀ b:Fin 6,let a:=(v,w)
   wallId a ((b.val:Int)-3)≠65535/\depth (wallId a ((b.val:Int)-3))=0:=by
  decide +kernel
 have ht:=ok alt.1 alt.2 ⟨(d+3).toNat,by omega⟩
 dsimp only at ht
 rw [show ((d+3).toNat:Int)-3=d by omega] at ht
 exact ht
lemma to_tail (small:Bool) (e d:Int) (h:-3<= d) (h':d<=2) (ht:6<= e)
  (ht':e<=9) (he:e<7+mag d):tailId small e d≠65535:=by
 have ok:∀ a:Bool,∀ b:Fin 6,∀ l:Fin 4,
   6+(l.val:Int)<7+mag ((b.val:Int)-3)->tailId a (6+l.val) ((b.val:Int)-3)≠65535:=by
  decide +kernel
 have hu:=ok small ⟨(d+3).toNat,by omega⟩ ⟨(e-6).toNat,by omega⟩
 dsimp only at hu
 rw [show ((d+3).toNat:Int)-3=d by omega,show 6+((e-6).toNat:Int)=e by omega] at hu
 exact hu he
end ACtr
namespace ACtr
open AEx ADfa ABr Front137
variable {V G:Nat->Gr} {n:Nat} {r:Rg}
lemma ext_local (HV:Interp V G) {h i:Int} (l:Local n r h i)
  {q:Nat} (he:block n (r.lo+lY r h/16) (r.x+dx (lX r i))=q)
  (hq:q≠65535) (s:Int):
  V n s h i=ACmp.point q (lT r s-32*(lY r h/16+depth q))
   (lY r h%16) (1+(lX r i-1)%16):=by
 have hd:=l.hdeep
 unfold DCell at hd
 have hin:=inside_block n h i (by omega) hd.2.2.2.1
 rw [← l.hra,← l.hca] at he
 have hn:crAt n h i=none:=(notHole hin).mp (by rw [he];exact hq)
 rw [HV.ext _ _ _ _ l.hdeep l.pos hn]
 simp only [eView,lId,he,l.cc,l.rr,lT,depth]
 rw [l.hra]
 congr 1
 omega
lemma wall_local (HV:Interp V G) (hr:Room n r)
  {alt:Bool × Bool} (hw:WallLabels n r alt)
  (s h i:Int) (hy:-2<= lY r h) (hy':lY r h <= -1)
  (hx:-33<= lX r i) (hx':lX r i<=34):
  V n s h i=wall alt (lT r s+32) (16+lY r h) (lX r i):=by
 have hp:=power8 hr.2
 have l:=to_local hr hy (by unfold size;omega) hx hx'
 have hd:-3<= dx (lX r i)/\dx (lX r i)<=2:=by unfold dx;omega
 have ht:=to_wall alt _ hd.1 hd.2
 have hh:=hw _ hd.1 hd.2
 rw [show r.lo-1=r.lo+lY r h/16 by omega] at hh
 rw [ext_local HV l hh ht.1,wall,ht.2]
 congr 1<;>omega
lemma end_local (HV:Interp V G) (hr:Room n r) (ht:EndLabels n r)
  (s h i:Int) (hy:0<= lY r h) (hy':lY r h<= size r.k-95)
  (hx:-33<= lX r i) (hx':lX r i<=34)
  (hc:¬ Cores r.k (lY r h) (lX r i)):
  V n s h i=readE r.k (lT r s-2*size r.k) (lY r h) (lX r i):=by
 have l:=to_local hr (by omega) hy' hx hx'
 let e:=(2:Int)^r.k-lY r h/16
 have hd:-3<= dx (lX r i)/\dx (lX r i)<=2:=by unfold dx;omega
 have he:6<= e/\e<=9/\e<= r.p/\e<7+mag (dx (lX r i)):=by
  unfold Cores mag at hc
  unfold size at hy'
  unfold e Rg.p mag
  omega
 have ht':=to_tail (decide (r.k=3)) e _ hd.1 hd.2 he.1 he.2.1 he.2.2.2
 have hh:=ht e _ he.1 he.2.1 he.2.2.1 hd.1 hd.2
 rw [show r.lo+r.p-e=r.lo+lY r h/16 by unfold e Rg.p;omega] at hh
 rw [ext_local HV l hh ht']
 simp only [readE,e,size]
 congr 1
 omega
lemma delay_zero {k:Nat} {i:Int} (hin:ADfa.Ins k (2^k-2) i):
  depth (block k (2^k-2) i)=0/\coreR k (2^k-2) i=none:=by
 have hd:actualDepth k (2^k-2) i=0:=by
  unfold actualDepth
  cases hw:actual k (2^k-2) i with
  | none => rfl
  | some r =>
   have h:=(actual_active hw).1.2.1
   change r.depth _ _=0
   unfold Rg.depth Rg.bias Rg.ch Rg.ci Rg.gap
   omega
 have ht:=depth_agree hin
 rw [hd] at ht
 have hn:block k (2^k-2) i≠65535:=fun h => by have:=ht.1.mp h;omega
 exact ⟨ht.2 hn,(notHole hin).mp hn⟩
lemma read_source (HV:Interp V G) {k:Nat} (hk:3<= k)
  (s y x:Int) (hy:0<= y) (hy':y<= size k-95) (hx:32<= mag x) (hx':mag x<=34):
  V k s (size k+2-mag x) y=readC k (s-2*size k) y x:=by
 have hp:=power8 hk
 unfold size at hy'
 have hd:DCell k (size k+2-mag x) y:=by unfold DCell size;omega
 have hm:row k (size k+2-mag x)=2^k-2:=by unfold row size;omega
 have hi:ADfa.Ins k (2^k-2) (col y):=by unfold ADfa.Ins col;omega
 have h:=delay_zero hi
 rw [HV.ext _ _ _ _ hd (by omega) (by rw [crAt,hm];exact h.2)]
 simp only [eView,lId,locR,hm,readC]
 have hz:(delay (block k (2^k-2) (col y)):Int)=0:=h.1
 rw [hz]
 unfold size
 congr 1<;>omega
end ACtr
namespace ACtr
open AEx ADfa ABr Front137
variable {V G:Nat->Gr} {n:Nat} {r:Rg} {alt:Bool × Bool}
structure Around (n:Nat) (r:Rg) (alt:Bool × Bool):Prop where
 hr:Room n r
 ha:∃ h i,actual n h i=some r
 hw:WallLabels n r alt
 he:EndLabels n r
def epoch (r:Rg) (s:Int):=lT r s-2*size r.k
lemma match_local (HV:Interp V G) (hg:GridCert G) (hw:WallCert)
  (A:Around n r alt) (s h i:Int)
  (hy:-1<= lY r h) (hy':lY r h<= size r.k-95)
  (hx:-33<= lX r i) (hx':lX r i<=34):
  V n s h i=G r.k (epoch r s) (lY r h) (lX r i):=by
 by_cases hu:lY r h=-1
 · rw [wall_local HV A.hr A.hw s h i (by omega) (by omega) hx hx',hu,hg.grid_wall,
    show (16:Int)+ -1=15 by decide,hw.spec _ _ _ hx hx']
   have eq:lT r s+32=epoch r s+32*((2:Int)^r.k+1):=by
    unfold epoch size;omega
   rw [eq]
   split<;>apply B_same<;>omega
 have hy0:0<= lY r h:=by omega
 have hk:=A.hr.2
 by_cases hc:Cores r.k (lY r h) (lX r i)
 · have l:=to_local A.hr (by omega) hy' hx hx'
   obtain ⟨a,b,ha⟩:=A.ha
   have hcore:=to_core ha l hy0 hc
   by_cases hm:mid r i
   · exact HV.band _ _ _ _ _ hcore hm
   rw [to_side l] at hm
   have hnot:¬ Zone r.k (lY r h) (lX r i):=fun z => hm ⟨z.1,z.2.1⟩
   rw [hg.grid_C _ _ _ _ hk hx hx' hy0 hy' hc hnot,
    HV.rot _ _ _ _ r hcore (by rwa [to_side l])]
   exact read_source HV hk _ _ _ hy0 hy' (by unfold mag;split<;>omega)
    (by unfold mag;split<;>omega)
 · rw [hg.grid_E _ _ _ _ hk hx hx' hy0 hy' hc]
   exact end_local HV A.hr A.he s h i hy0 hy' hx hx' hc
lemma from_hits (HV:Interp V G) (hg:GridCert G) (hw:WallCert)
  (A:Around n r alt) (s h i:Int) (hy:0<= lY r h)
  (hy':lY r h<= size r.k-96) (hx:-32<= lX r i) (hx':lX r i<=33)
  (hz:∃ a b,Near (lY r h) (lX r i) a b/\Zone r.k a b):
  stn (V n) s h i:=by
 have hm (t a b:Int) (ha:-1<= a/\a<=1) (hb:-1<= b/\b<=1):
   V n (s+t) (h+a) (i+b) =
   G r.k (epoch r s+t) (lY r h+a) (lX r i+b):=by
  have yh:lY r (h+a)=lY r h+a:=by unfold lY;omega
  have xi:lX r (i+b)=lX r i+b:=by unfold lX;omega
  rw [match_local HV hg hw A _ _ _ (by omega) (by omega) (by omega) (by omega),
    yh,xi,show epoch r (s+t)=epoch r s+t by unfold epoch lT;omega]
 have mz (a b:Int):=hm 0 a b
 have out:=hg.hits _ (epoch r s) _ _ A.hr.2 hy hz
 unfold stn at out ⊢
 simp only [Int.add_zero] at mz
 rw [show V n (s+2) h i=G r.k (epoch r s+2) (lY r h) (lX r i) by
     simpa using hm 2 0 0 (by decide) (by decide),
   show V n (s+1) h i=G r.k (epoch r s+1) (lY r h) (lX r i) by
     simpa using hm 1 0 0 (by decide) (by decide)]
 refine Eq.trans out ?_
 symm
 congr 1
 · exact mz (-1) (-1) (by decide) (by decide)
 · simpa only [Int.sub_eq_add_neg,Int.add_zero] using mz (-1) 0 (by decide) (by decide)
 · exact mz (-1) 1 (by decide) (by decide)
 · simpa only [Int.sub_eq_add_neg,Int.add_zero] using mz 0 (-1) (by decide) (by decide)
 · simpa only [Int.sub_eq_add_neg,Int.add_zero] using mz 0 0 (by decide) (by decide)
 · simpa only [Int.sub_eq_add_neg,Int.add_zero] using mz 0 1 (by decide) (by decide)
 · exact mz 1 (-1) (by decide) (by decide)
 · simpa only [Int.sub_eq_add_neg,Int.add_zero] using mz 1 0 (by decide) (by decide)
 · exact mz 1 1 (by decide) (by decide)
end ACtr
namespace ACtr.WallProof
open ADfa ACmp Front137
def expect15 (g:Nat):Nat:=
 if g<30 then (if g%2=0 then 65535 else 0)
 else (if g%2=0 then 43690 else 21845)
def expect14 (g:Nat):Nat:=
 if g=28 then 56797 else if g%2=0 then 65535 else 0
def extract (z row:Nat):Nat:=(z >>> (18*row+1)) &&& 65535
def checkAt (q t:Nat):Bool:=
 let w:=ACmp.state q t
 decide (extract w 15=expect15 t/\(t<=28->extract w 14=expect14 t))
def good (q:Nat):Bool:=
 periodic q&&decide (30<= cut q/\0< per q/\per q%2=0/\cut q+per q<=512)
  && Pck.allLt 9 (cut q+per q) (checkAt q)
lemma ok76:good (record 76)=true:=by decide +kernel
lemma ok173:good (record 173)=true:=by decide +kernel
lemma ok174:good (record 174)=true:=by decide +kernel
lemma ok175:good (record 175)=true:=by decide +kernel
lemma ok176:good (record 176)=true:=by decide +kernel
lemma ok291:good (record 291)=true:=by decide +kernel
lemma ok292:good (record 292)=true:=by decide +kernel
lemma ok293:good (record 293)=true:=by decide +kernel
lemma ok294:good (record 294)=true:=by decide +kernel
lemma ok409:good (record 409)=true:=by decide +kernel
lemma ok410:good (record 410)=true:=by decide +kernel
lemma ok (alt:Bool × Bool) (d:Int) (h:-3<= d) (h':d<=2):
  good (record (wallId alt d))=true:=by
 have hids:∀ a b:Bool,∀ j:Fin 6,
   let z:=wallId (a,b) ((j.val:Int)-3)
   z=76\/z=175\/z=176\/z=291\/z=292\/z=293\/z=294\/z=409\/z=410:=by
  decide +kernel
 rcases alt with ⟨a,b⟩
 have hx:=hids a b ⟨(d+3).toNat,by omega⟩
 simp only [show (((d+3).toNat:Int)-3)=d by omega] at hx
 rcases hx with hg|hg|hg|hg|hg|hg|hg|hg|hg<;>rw [hg]
 · exact ok76
 · exact ok175
 · exact ok176
 · exact ok291
 · exact ok292
 · exact ok293
 · exact ok294
 · exact ok409
 · exact ok410
lemma checked {q:Nat} (hq:good q=true) (g:Nat):
  extract (ACmp.state q g) 15=expect15 g /\
  (g<=28->extract (ACmp.state q g) 14=expect14 g):=by
 simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hq
 obtain ⟨⟨hp,hc,hl,he,hb⟩,ha⟩:=hq
 refine ABit.of_period (H:=cut q) hl (fun g =>
  extract (ACmp.state q g) 15=expect15 g /\
  (g<=28->extract (ACmp.state q g) 14=expect14 g)) ?_ ?_ g
 · intro t ht
   have h:=Pck.lt_ok hb ha ht
   simpa only [checkAt,decide_eq_true_eq] using h
 · intro t ht ho
   rw [state_periodic hp t (by omega),ho.1]
   simp only [expect15,if_neg (show ¬ t<30 by omega),
    if_neg (show ¬ t+per q<30 by omega),show (t+per q)%2=t%2 by omega]
   exact ⟨True.intro,by omega⟩
end ACtr.WallProof
namespace ACtr
open Front137 ABit ACmp
namespace WallProof
lemma tests:∀ j:Fin 16,
  (65535:Nat).testBit j.val=true /\
  (43690:Nat).testBit j.val=decide (j.val%2=1) /\
  (21845:Nat).testBit j.val=decide (j.val%2=0) /\
  (56797:Nat).testBit j.val=decide (j.val%4≠1):=by
 decide +kernel
lemma direct (w row:Nat) (x:Int):
  w.testBit (18*row+(1+(x-1)%16).toNat) =
   (extract w row).testBit ((x-1)%16).toNat:=by
 have h:=(tests ⟨((x-1)%16).toNat,by omega⟩).1
 simp only [extract,Nat.testBit_and,h,Bool.and_true,Nat.testBit_shiftRight,
  show 18*row+(1+(x-1)%16).toNat=18*row+1+((x-1)%16).toNat by omega]
lemma ordinary {g:Int} (x:Int) (hg:0<= g):
  ((if g.toNat%2=0 then 65535 else 0):Nat).testBit ((x-1)%16).toNat=B g:=by
 have h:=(tests ⟨((x-1)%16).toNat,by omega⟩).1
 unfold B
 by_cases he:g.toNat%2=0
 · rw [if_pos he,decide_eq_true (show g%2=0 by omega)]
   exact h
 · rw [if_neg he,decide_eq_false (show ¬g%2=0 by omega)]
   simp
lemma get14 (id:Nat) (g x:Int) (hq:good (record id)=true)
  (hg:g<=28):point id g 14 (1+(x-1)%16)=if g=28 then decide (x%4≠2) else B g:=by
 by_cases hn:g<0
 · rw [point,if_pos hn,if_neg (show g≠28 by omega)]
   rfl
 have hr:=(checked hq g.toNat).2 (by omega)
 rw [point,if_neg hn,atCell]
 change (ACmp.state (record id) g.toNat).testBit (18*14+(1+(x-1)%16).toNat)=_
 rw [direct,hr,expect14]
 by_cases he:g=28
 · rw [if_pos (show g.toNat=28 by omega),if_pos he,
    (tests ⟨((x-1)%16).toNat,by omega⟩).2.2.2]
   exact decide_eq_decide.mpr (by simp only;omega)
 · rw [if_neg (show ¬g.toNat=28 by omega),if_neg he]
   exact ordinary x (by omega)
lemma stop28 (x:Int):
  B (30+x)=rule (decide ((x-1)%4≠2)) (decide (x%4≠2)) (decide ((x+1)%4≠2))
   (B 28) (B 28) (B 28) (B 28) (B 28) (B 28) (B 29):=by
 have ht:∀ k:Fin 4,B (30+k.val) =
   rule (decide (((k.val:Int)-1)%4≠2)) (decide ((k.val:Int)%4≠2))
   (decide (((k.val:Int)+1)%4≠2)) (B 28) (B 28) (B 28) (B 28) (B 28) (B 28) (B 29):=by
  decide +kernel
 have he:=ht ⟨(x%4).toNat,by omega⟩
 simp only [show ((x%4).toNat:Int)=x%4 by omega,
  show (x%4-1)%4=(x-1)%4 by omega,show x%4%4=x%4 by omega,
  show (x%4+1)%4=(x+1)%4 by omega,show B (30+x%4)=B (30+x) from B_same (by omega)] at he
 exact he
lemma get15 (id:Nat) (g x:Int) (hq:good (record id)=true):
  point id g 15 (1+(x-1)%16)=if g<30 then B g else B (g+x):=by
 by_cases hn:g<0
 · rw [point,if_pos hn,if_pos (show g<30 by omega)]
   rfl
 have hr:=(checked hq g.toNat).1
 rw [point,if_neg hn,atCell]
 change (ACmp.state (record id) g.toNat).testBit (18*15+(1+(x-1)%16).toNat)=_
 rw [direct,hr,expect15]
 by_cases he:g<30
 · rw [if_pos (show g.toNat<30 by omega),if_pos he]
   exact ordinary x (by omega)
 · rw [if_neg (show ¬g.toNat<30 by omega),if_neg he]
   have h:=tests ⟨((x-1)%16).toNat,by omega⟩
   unfold B
   by_cases hp:g.toNat%2=0
   · rw [if_pos hp,h.2.1]
     exact decide_eq_decide.mpr (by simp only;omega)
   · rw [if_neg hp,h.2.2.1]
     exact decide_eq_decide.mpr (by simp only;omega)
lemma general (W:Int->Int->Int->Bool) (g x:Int)
  (h14:∀ u,x-1<= u->u<= x+1-> g<=28 ->
   W g 14 u=if g=28 then decide (u%4≠2) else B g)
  (h15:∀ t u,x-1<= u->u<= x+1 ->
   W t 15 u=if t<30 then B t else B (t+u)):
  W (g+2) 15 x =
   ABit.rule (W g 14 (x-1)) (W g 14 x) (W g 14 (x+1))
    (W g 15 (x-1)) (W g 15 x) (W g 15 (x+1))
    (B g) (B g) (B g) (W (g+1) 15 x):=by
 rw [h15 (g+2) x (by omega) (by omega),
   h15 g (x-1) (by omega) (by omega),
   h15 g x (by omega) (by omega),
   h15 g (x+1) (by omega) (by omega),
   h15 (g+1) x (by omega) (by omega)]
 by_cases he:g<=28
 · rw [h14 (x-1) (by omega) (by omega) he,
     h14 x (by omega) (by omega) he,
     h14 (x+1) (by omega) (by omega) he]
   simp only [if_pos (show g<30 by omega),if_pos (show g+1<30 by omega)]
   by_cases h28:g=28
   · subst g
     exact stop28 x
   · simp only [if_pos (show g+2<30 by omega),if_neg h28,
      show B (g+2)=B g from B_same (by omega),
      show B (g+1)=(!B g) from B_opp (by omega)]
     cases B g<;>rfl
 · simp only [if_neg (show ¬g+2<30 by omega),if_neg (show ¬g+1<30 by omega),
    show B (g+2+x)=(!B (g+1+x)) from B_opp (by omega)]
   by_cases h29:g=29
   · subst g
     exact (by decide +kernel :
      ∀ a b c z:Bool,(!z)=rule a b c false false false false false false z) _ _ _ _
   · simp only [if_neg (show ¬g<30 by omega),
      show B (g+(x-1))=(!B (g+x)) from B_opp (by omega),
      show B (g+(x+1))=(!B (g+x)) from B_opp (by omega)]
     exact (by decide +kernel :
      ∀ a b c d e z:Bool,(!z)=rule a b c (!d) d (!d) e e e z) _ _ _ _ _ _
end WallProof
open WallProof
lemma wall_spec (alt:Bool × Bool) (g x:Int) (hx:-33<= x) (hx':x<=34):
  wall alt g 15 x=if g<30 then B g else B (g+x):=
 get15 _ g x (ok alt (dx x) (by unfold dx;omega) (by unfold dx;omega))
lemma wall_step (alt:Bool × Bool) (g x:Int) (hx:-32<= x) (hx':x<=33):
  wall alt (g+2) 15 x =
   ABit.rule (wall alt g 14 (x-1)) (wall alt g 14 x) (wall alt g 14 (x+1))
    (wall alt g 15 (x-1)) (wall alt g 15 x) (wall alt g 15 (x+1))
    (B g) (B g) (B g) (wall alt (g+1) 15 x):=by
 apply WallProof.general (wall alt) g x
 · intro u hu hv hg
   exact get14 _ g u (ok alt (dx u) (by unfold dx;omega) (by unfold dx;omega)) hg
 · intro t u hu hv
   exact wall_spec alt t u (by omega) (by omega)
end ACtr
namespace ACtr
open AEx ADfa ABr Front137
variable {V G:Nat->Gr} {n:Nat} {r:Rg} {alt:Bool × Bool}
lemma from_wall (HV:Interp V G) (hg:GridCert G) (hw:WallCert)
  (A:Around n r alt) (s h i:Int) (hy:lY r h=-1)
  (hx:-32<= lX r i) (hx':lX r i<=33):
  stn (V n) s h i:=by
 let g:=lT r s+32
 let x:=lX r i
 have xp:-32<= x:=hx
 have xq:x<=33:=hx'
 have h':lY r (h-1)=-2:=by unfold lY at *;omega
 have xu:lX r (i-1)=x-1:=by unfold x lX;omega
 have xv:lX r (i+1)=x+1:=by unfold x lX;omega
 have h14 (b:Int) (hp:i-1<= b) (hq:b<= i+1):
   V n s (h-1) b=wall alt g 14 (lX r b):=by
  rw [wall_local HV A.hr A.hw _ _ _ (by omega) (by omega)
   (by unfold lX at *;omega) (by unfold lX at *;omega),h']
  rfl
 have h15 (t b:Int) (hp:i-1<= b) (hq:b<= i+1):
   V n t h b=wall alt (lT r t+32) 15 (lX r b):=by
  rw [wall_local HV A.hr A.hw _ _ _ (by omega) (by omega)
   (by unfold lX at *;omega) (by unfold lX at *;omega),hy]
  rfl
 have ht (a:Int):lT r (s+a)+32=g+a:=by unfold g lT;omega
 rw [stn,h14 _ (by omega) (by omega),h14 _ (by omega) (by omega),
  h14 _ (by omega) (by omega),h15 _ _ (by omega) (by omega),
  h15 _ _ (by omega) (by omega),h15 _ _ (by omega) (by omega),
  h15 _ _ (by omega) (by omega),h15 _ _ (by omega) (by omega),
  xu,xv,ht,ht,hw.step alt g x xp xq]
 by_cases he:g<30
 · have p:=power8 A.hr.2
   have be (b:Int) (hp:i-1<= b) (hq:b<= i+1):
     V n s (h+1) b=B g:=by
    have z:lY r (h+1)=0:=by unfold lY at *;omega
    rw [match_local HV hg hw A _ _ _ (by omega) (by unfold size;omega)
     (by unfold lX at *;omega) (by unfold lX at *;omega),
     hg.centerBG _ _ _ _ (by unfold epoch size;unfold g at he;omega) (by omega)]
    unfold epoch g size
    apply B_same;omega
   rw [be _ (by omega) (by omega),be _ (by omega) (by omega),be _ (by omega) (by omega)]
 · have hn (b:Int) (hp:-33<= b) (hq:b<=34):
     wall alt g 15 b=B (g+b):=by rw [hw.spec _ _ _ hp hq,if_neg he]
   have eq1:B (g+(x-1))=!B (g+x):=B_opp (by omega)
   have eq2:B (g+(x+1))=!B (g+x):=B_opp (by omega)
   change ABit.rule _ _ _ (wall alt g 15 (x-1)) (wall alt g 15 x) (wall alt g 15 (x+1))
    _ _ _ _=ABit.rule _ _ _ (wall alt g 15 (x-1)) (wall alt g 15 x)
    (wall alt g 15 (x+1)) _ _ _ _
   rw [hn _ (by omega) (by omega),hn _ (by omega) (by omega),hn _ (by omega) (by omega),eq1,eq2]
   cases B (g+x)<;>simp [ABit.rule,x]
lemma mVerified {G:Nat->Gr} (hg:GridCert G) (hw:WallCert):CheckM G:=by
 intro V HV n s h i _ _ hz
 obtain ⟨a,b,hab,r,he,hm⟩:=hz
 have ha:=(core_iff.mp he).1
 have hr:=room he
 obtain ⟨⟨alt,hw'⟩,he'⟩:=labels (opening ha) hr.2
 have A:Around n r alt:=⟨hr,⟨_,_,ha⟩,hw',he'⟩
 have zone:=to_zone he hm
 have near:Near (lY r h) (lX r i) (lY r a) (lX r b):=by
  unfold Near at *
  unfold lY lX
  omega
 have bd:-1<= lY r h/\lY r h<= size r.k-96 /\ -32<= lX r i/\lX r i<=33:=by
  unfold Near at near
  unfold Zone Cores mag at zone
  unfold size
  omega
 by_cases hy:lY r h=-1
 · exact from_wall HV hg hw A s h i hy bd.2.2.1 bd.2.2.2
 · exact from_hits HV hg hw A s h i (by omega) bd.2.1 bd.2.2.1 bd.2.2.2 ⟨_,_,near,zone⟩
lemma completeM {G:Nat->Gr} (hg:GridCert G):CheckM G:=
 mVerified hg ⟨wall_spec,wall_step⟩
end ACtr
namespace ACtr
lemma verified:GridCert grid:=closure piece0 piece1 piece2 piece3 piece4 piece5 piece6 piece7
lemma completed:ABr.CheckM grid:=completeM verified
end ACtr
namespace AEC
open ADfa ABr AEx
structure Wide (k:Nat) (H I:Int):Prop where
 h:1<= H
 h':H+2<2^k
 i:1<= I
 i':I+2<2^k
 diag:I+3<= H
lemma fit {k:Nat} {h i:Int} (hc:HasC k h i):
  ∃ H I y x:Int,Wide k H I/\1<= y/\y<=30/\2<= x/\x<=31 /\
   h=16*H-2+y/\i=16*I+x:=by
 obtain ⟨a,b,hn,r,hr,_⟩:=hc
 obtain ⟨ha,hc⟩:=crAct hr
 obtain ⟨_,_,h₁,h₂,h₃,h₄,_⟩:=Rg.depth_bounds ha hc
 unfold Near at hn
 simp only [row,col] at h₁ h₂ h₃ h₄
 refine ⟨(h+1)/16,(i-2)/16,(h+1)%16+1,(i-2)%16+2,?_,by omega,by omega,by omega,
  by omega,by omega,by omega⟩
 constructor<;>omega
structure Normal (k:Nat) (H I:Int):Prop where
 h:1<= H
 h':H+1<2^k
 i:1<= I
 i':I+1<2^k
 diag:I+2<= H
lemma Wide.normal {k:Nat} {H I:Int} (hw:Wide k H I)
  {y x:Int} (hy:0<= y/\y<=31) (hx:1<= x/\x<=32):
  Normal k (H+y/16) (I+(x-1)/16):=by
 obtain ⟨_,_,_,_,_⟩:=hw
 constructor<;>omega
lemma Normal.loc {k:Nat} {H I h i:Int} (hw:Normal k H I)
  (hy:0<= h-16*H+2/\h-16*H+2<=15) (hx:1<= i-16*I/\i-16*I<=16):
  DCell k h i/\row k h=H/\col i=I:=by
 obtain ⟨_,_,_,_,_⟩:=hw
 unfold DCell size row col
 omega
lemma Wide.loc {k:Nat} {H I:Int} (hw:Wide k H I)
  {y x:Int} (hy:0<= y/\y<=31) (hx:1<= x/\x<=32):
  DCell k (16*H-2+y) (16*I+x)/\row k (16*H-2+y)=H+y/16 /\
   col (16*I+x)=I+(x-1)/16:=by
 apply (hw.normal hy hx).loc<;>omega
def side (r:Rg) (I:Int):Int:=if I< r.x then -1 else 1
def du (s c:Int):Int:=(4-s*c)/16
def dv (b:Bool) (y:Int):Int:=if y=0/\b=false then 1 else 0
structure AtChild (r:Rg) (H I h i:Int):Prop where
 deep:DCell r.k (rotH r i) (lY r h)
 high:1<= row r.k (rotH r i)
 newH:row r.k (rotH r i)=r.ch I+du (side r I) (i-16*I)
 newI:col (lY r h)=r.ci H-dv (decide (r.ci H=0)) (h-16*H+2)
 y:locR r.k (rotH r i)=(4-side r I*(i-16*I))%16
 x:locC (lY r h)=h-16*H+2+16*dv (decide (r.ci H=0)) (h-16*H+2)
 u:du (side r I) (i-16*I)=0\/du (side r I) (i-16*I)=-side r I
lemma child_coord {k:Nat} {H I h i:Int} {r:Rg}
  (hr:coreR k H I=some r) (hm:¬(-2<= I-r.x/\I-r.x<=1))
  (hy:0<= h-16*H+2/\h-16*H+2<=15) (hx:1<= i-16*I/\i-16*I<=16):
  AtChild r H I h i:=by
 obtain ⟨ha,hc⟩:=crAct hr
 obtain ⟨_,_,_,_,_,_,hci,hch,_⟩:=Rg.depth_bounds ha hc
 have hy':lY r h=16*r.ci H+(h-16*H+2):=by unfold lY Rg.ci;omega
 have hh:size r.k=16*r.p:=by rfl
 have hv:dv (decide (r.ci H=0)) (h-16*H+2) =
   (if h-16*H+2=0/\r.ci H≠0 then 1 else 0):=by simp [dv]
 have hv':col (lY r h)=r.ci H-dv (decide (r.ci H=0)) (h-16*H+2):=by
  rw [hv,hy',col];split<;>omega
 have hv'':locC (lY r h)=h-16*H+2+16*dv (decide (r.ci H=0)) (h-16*H+2):=by
  rw [locC,hv',hy'];omega
 have hrho:rotH r i=16*r.ch I+2-side r I*(i-16*I) /\
   16*r.ch I+2-side r I*(i-16*I)<= size r.k-30:=by
  unfold rotH lX side Rg.ch Rg.gap
  rw [hh]
  by_cases he:I< r.x
  · simp only [if_pos he,if_pos (show i-16*r.x<0 by omega),Int.neg_mul,Int.one_mul]
    omega
  · simp only [if_neg he,if_neg (show ¬i-16*r.x<0 by omega),Int.one_mul]
    omega
 have hi:-16<= side r I*(i-16*I)/\side r I*(i-16*I)<=16:=by
  unfold side;split<;>simp only [Int.neg_mul,Int.one_mul]<;>omega
 have hp:row r.k (rotH r i)=r.ch I+du (side r I) (i-16*I):=by
  unfold row du
  simp only [size] at hrho
  omega
 refine ⟨?_,?_,hp,hv',?_,hv'',?_⟩
 · unfold DCell;omega
 · unfold row;unfold size at hrho;omega
 · rw [locR,hp,hrho.1];unfold du;omega
 · unfold du side;split<;>simp only [Int.neg_mul,Int.one_mul]<;>omega
lemma child_time {k:Nat} {H I:Int} {r:Rg}
  (hr:coreR k H I=some r) (s u:Int):
  lT r s-32*(r.ch I+u)+4 =
   s-(32*(H+r.depth H I)-4)-(32*(2+u)-4):=by
 have hc:=(crAct hr).2
 unfold Rg.core Rg.depth Rg.bias Rg.ci at hc
 unfold lT Rg.depth Rg.bias Rg.ci
 omega
end AEC
namespace AEC
open ABr AEx
lemma get_window {k:Nat} {H I y x:Int} (hy:0<= y/\y<=31)
  (hx:1<= x/\x<=32):
  (window k H I).get y x=view k (H+y/16) (I+(x-1)/16):=by
 simp only [Sq.get,window]
 split<;>split<;>congr 1<;>omega
lemma kind_at {k:Nat} {H I y x:Int} (hw:Wide k H I)
  (hy:0<= y/\y<=31) (hx:1<= x/\x<=32):
  let j:=((window k H I).get y x).kind
  (j=1↔crAt k (16*H-2+y) (16*I+x)=none) /\
  (j=2↔IsC k (16*H-2+y) (16*I+x)) /\
  (j=4↔IsM k (16*H-2+y) (16*I+x)):=by
 obtain ⟨_,hr,hc⟩:=hw.loc hy hx
 simp only [get_window hy hx,view,IsC,IsM,crAt,mid,hr,hc]
 cases coreR k (H+y/16) (I+(x-1)/16) with
 | none => simp [Tile.kind]
 | some r =>
  by_cases ht:-2<= I+(x-1)/16-r.x/\I+(x-1)/16-r.x<=1
  · simp only [fromRegion,if_pos ht,Tile.kind]
    simp
    omega
  · simp only [fromRegion,if_neg ht,Tile.kind]
    simp
    omega
lemma at_corner (s:Sq) {y x r c:Int} (hn:Near y x r c)
  (j:Nat) (he:(s.get r c).kind=j):
  (s.get (y-1) (x-1)).kind=j\/(s.get (y-1) (x+1)).kind=j \/
  (s.get (y+1) (x-1)).kind=j\/(s.get (y+1) (x+1)).kind=j:=by
 unfold Near at hn
 unfold Sq.get at *
 by_cases hr:r<16
 · rw [if_pos hr] at he
   rw [if_pos (show y-1<16 by omega),if_pos (show y-1<16 by omega)]
   split at he
   · left;rwa [if_pos (by omega)]
   · right;left;rwa [if_neg (by omega)]
 · rw [if_neg hr] at he
   rw [if_neg (show ¬ y+1<16 by omega),if_neg (show ¬ y+1<16 by omega)]
   split at he
   · right;right;left;rwa [if_pos (by omega)]
   · right;right;right;rwa [if_neg (by omega)]
lemma combine {a b c d:Nat} (ha:a=1\/a=2) (hb:b=1\/b=2)
  (hc:c=1\/c=2) (hd:d=1\/d=2)
  (he:a=1\/b=1\/c=1\/d=1) (hf:a=2\/b=2\/c=2\/d=2):
  a ||| b ||| c ||| d=3:=by
 rcases ha with rfl|rfl<;>rcases hb with rfl|rfl <;>
  rcases hc with rfl|rfl<;>rcases hd with rfl|rfl<;>(first | rfl | omega)
structure Patch (k:Nat) (H I y x:Int):Prop where
 wide:Wide k H I
 hy:1<= y/\y<=30
 hx:2<= x/\x<=31
 ext:∃ r c,Near y x r c/\((window k H I).get r c).kind=1
 rot:∃ r c,Near y x r c/\((window k H I).get r c).kind=2
 all:∀ r c,Near y x r c->((window k H I).get r c).kind=1\/((window k H I).get r c).kind=2
variable {k:Nat} {H I y x:Int}
lemma patch (hw:Wide k H I) (hy:1<= y/\y<=30) (hx:2<= x/\x<=31)
  (he:HasE k (16*H-2+y) (16*I+x))
  (hc:HasC k (16*H-2+y) (16*I+x))
  (hm:¬ HasM k (16*H-2+y) (16*I+x)):Patch k H I y x:=by
 refine ⟨hw,hy,hx,?_,?_,?_⟩
 · obtain ⟨a,b,hn,he⟩:=he
   unfold Near at hn
   refine ⟨a-(16*H-2),b-16*I,by unfold Near;omega,?_⟩
   apply (kind_at hw (by omega) (by omega)).1.mpr
   rwa [show 16*H-2+(a-(16*H-2))=a by omega,show 16*I+(b-16*I)=b by omega]
 · obtain ⟨a,b,hn,hc⟩:=hc
   unfold Near at hn
   refine ⟨a-(16*H-2),b-16*I,by unfold Near;omega,?_⟩
   apply (kind_at hw (by omega) (by omega)).2.1.mpr
   rwa [show 16*H-2+(a-(16*H-2))=a by omega,show 16*I+(b-16*I)=b by omega]
 · intro r c hn
   unfold Near at hn
   have hb:((window k H I).get r c).kind≠4:=by
    intro ht
    exact hm ⟨_,_,by unfold Near;omega,
     (kind_at hw (y:=r) (x:=c) (by omega) (by omega)).2.2.mp ht⟩
   cases hq:(window k H I).get r c<;>simp [hq,Tile.kind] at hb ⊢
lemma Patch.cross (hp:Patch k H I y x):(window k H I).cross y x=true:=by
 obtain ⟨a,b,hn,he⟩:=hp.ext
 obtain ⟨c,d,hm,hc⟩:=hp.rot
 rw [Sq.cross,beq_iff_eq]
 exact combine (hp.all _ _ (by unfold Near;omega)) (hp.all _ _ (by unfold Near;omega))
  (hp.all _ _ (by unfold Near;omega)) (hp.all _ _ (by unfold Near;omega))
  (at_corner _ hn _ he) (at_corner _ hm _ hc)
lemma Patch.bounds (hp:Patch k H I y x) {r c:Int} (hn:Near y x r c):
  (0<= r/\r<=31)/\(1<= c/\c<=32):=by
 have hy:=hp.hy
 have hx:=hp.hx
 unfold Near at hn
 omega
lemma Sq.top_at {s:Sq} (ht:s.top=true) (r c:Int):
  (s.get r c).kind=1↔r<16:=by
 simp only [Sq.top,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ht
 unfold Sq.get
 split<;>split<;>simp_all
lemma Patch.row_top (hp:Patch k H I y x) (ht:(window k H I).top=true):
  y=15\/y=16:=by
 obtain ⟨a,b,hn,he⟩:=hp.ext
 obtain ⟨c,d,hm,hc⟩:=hp.rot
 have hu:=(Sq.top_at ht a b).mp he
 have hv:¬ c<16:=fun h => by have:=(Sq.top_at ht c d).mpr h;omega
 unfold Near at hn hm
 omega
end AEC
namespace AEC
open ABr Front137 ACmp ADfa.Pck
def GoodId (x:Nat):=x≠65535/\ADfa.delay x=0
def Tile.Good:Tile->Prop
 | .C a b c d _ _ _ => GoodId a/\GoodId b/\GoodId c/\GoodId d
 | _ => True
def Tile.Start:Tile->Prop
 | .C _ _ _ _ _ t _ => t=true
 | .M => True
 | _ => False
def Tile.side:Tile->Int
 | .C _ _ _ _ s _ _ => s
 | _ =>0
def Tile.Wall:Tile->Prop
 | .E j => ADfa.delay j=0 /\ ∀ g c:Int,1<= c->c<=16 ->
           point j g 15 c=B (if g<30 then g else g+c)
 | _ => False
def walls:List Nat:=[291,292,293,76,173,174,175,294,176,409,410]
open ACtr.WallProof in
lemma wallGoodId {id:Nat} (hid:id ∈ walls):good (record id)=true:=by
 simp only [walls,List.mem_cons,List.not_mem_nil,or_false] at hid
 rcases hid with h|h|h|h|h|h|h|h|h|h|h<;>rw [h]
 · exact ok291
 · exact ok292
 · exact ok293
 · exact ok76
 · exact ok173
 · exact ok174
 · exact ok175
 · exact ok294
 · exact ok176
 · exact ok409
 · exact ok410
lemma wall_at {j:Nat} (hj:j ∈ walls) (g c:Int) (hc:1<= c) (hc':c<=16):
  point j g 15 c=B (if g<30 then g else g+c):=by
 have hw:=ACtr.WallProof.get15 j g c (wallGoodId hj)
 rw [show 1+(c-1)%16=c by omega] at hw
 split<;>rename_i h<;>simpa only [h,↓reduceIte] using hw
def Tile.test (z:Tile) (top upper:Bool):Bool:=
 match z with
 | .C a b c d _ t dep =>
  decide (a≠65535/\ADfa.delay a=0/\b≠65535/\ADfa.delay b=0 /\
   c≠65535/\ADfa.delay c=0/\d≠65535/\ADfa.delay d=0) &&
   (if top then !upper&&t else decide (dep<=6))
 | .E j => !top||(upper&&decide (ADfa.delay j=0/\j ∈ walls))
 | .M => !top || !upper
def Sq.test (s:Sq):Bool:=
 s.a.test s.top true&&s.b.test s.top true&&s.c.test s.top false&&s.d.test s.top false &&
 decide (s.top=true->s.c.kind=2->s.d.kind=2->s.di=-s.c.side)
lemma Sq.cert {s:Sq} (hs:s.Valid):s.test=true:=by
 obtain ⟨i,rfl⟩:=hs
 exact lt_ok (by decide:252<=2^8)
  (by decide +kernel:allLt 8 252 (fun i => (code i).test)=true) i.isLt
lemma Tile.test_ok {z:Tile} {top upper:Bool} (h:z.test top upper=true):
  z.Good/\(top=false->z.depth<=6) /\
   (top=true->if upper then z.Wall else z.Start):=by
 cases z with
 | E j =>
  have hle:=ADfa.delay_bound j
  refine ⟨trivial,fun _ => by simp only [depth];omega,?_⟩
  intro ht
  simp only [test,ht,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [if_pos h.1]
  exact ⟨h.2.1,wall_at h.2.2⟩
 | C a b c d s t n =>
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a₁,a₂,b₁,b₂,c₁,c₂,d₁,d₂⟩,h⟩:=h
  refine ⟨⟨⟨a₁,a₂⟩,⟨b₁,b₂⟩,⟨c₁,c₂⟩,d₁,d₂⟩,?_,?_⟩
  · intro ht;simpa [ht,depth] using h
  · intro ht;simp [ht] at h;simp [Start,h.1,h.2]
 | M =>
  refine ⟨trivial,fun _ => by decide,?_⟩
  intro ht
  simp [test,ht] at h
  simp [h,Start]
lemma Sq.shape {s:Sq} (hs:s.Valid) (r c:Int):
  (s.get r c).Good/\(s.top=false->(s.get r c).depth<=6) /\
   (s.top=true->if r<16 then (s.get r c).Wall else (s.get r c).Start):=by
 have h:=cert hs
 simp only [test,Bool.and_eq_true] at h
 obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,_⟩:=h
 have hv:(s.get r c).test s.top (decide (r<16))=true:=by
  unfold get
  split<;>rename_i hr<;>split<;>simp [hr,ha,hb,hc,hd]
 simpa using Tile.test_ok hv
end AEC
namespace AEC
open ABr Front137
def agree (v w:Int->Bool):Prop:= ∀ c,-1<= c->c<=1->v c=w c
def alt (v:Int->Bool):Prop:=v (-1)≠v 0/\v 1≠v 0
def flat (v:Int->Bool):Prop:=v (-1)=v 0/\v 1=v 0
def silent (u v:Int->Bool):Prop:=alt u\/alt v\/(flat u/\flat v)
def okRow (u v w:Int->Bool):Prop:=
 agree v w\/(silent u v/\silent u w)
def pair (u v:Int->Bool):=
 (u (-1)&&u 0&&v (-1)&&v 0)^^(u 0&&u 1&&v 0&&v 1)
lemma pair_zero {u v:Int->Bool} (h:silent u v):pair u v=false:=by
 have kill (a b:Bool) (ha:a≠b):(a&&b)=false:=by
  cases a<;>cases b<;>simp_all
 rcases h with h|h|⟨hu,hv⟩
 · simp only [pair,kill _ _ h.1,kill _ _ (Ne.symm h.2),Bool.false_and,Bool.xor_self]
 · simp only [pair,Bool.and_assoc,kill _ _ h.1,kill _ _ (Ne.symm h.2),
   Bool.and_false,Bool.xor_self]
 · rw [pair,hu.1,hu.2,hv.1,hv.2,Bool.xor_self]
lemma pair_eq {u v w:Int->Bool} (h:okRow u v w):
  pair u v=pair u w:=by
 rcases h with h|⟨hv,hw⟩
 · rw [pair,pair,h (-1) (by decide) (by decide),h 0 (by decide) (by decide),
   h 1 (by decide) (by decide)]
 · rw [pair_zero hv,pair_zero hw]
lemma by_rows (X:Gr) (s:Int):
  stn X s 0 0 ↔
   X (s+2) 0 0=(!(X (s+1) 0 0)^^pair (X s 0) (X s (-1))^^pair (X s 0) (X s 1)):=by
 simp only [stn,ABit.rule,pair,Int.zero_sub,Int.zero_add,
  Bool.and_comm,Bool.and_assoc,Bool.and_left_comm,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]
lemma by_shift (X:Gr) (s h i o:Int):
  stn X s h i↔stn (fun t r c => X (t+o) (h+r) (i+c)) (s-o) 0 0:=by
 simp only [stn,Int.zero_sub,Int.zero_add,Int.add_zero,Int.sub_add_cancel,
  show s-o+2+o=s+2 by omega,show s-o+1+o=s+1 by omega,
  show h+ -1=h-1 by omega,show i+ -1=i-1 by omega]
lemma transfer {X Y:Gr} {t:Int}
  (ctr:∀ z:Int,agree (X z 0) (Y z 0))
  (above:okRow (X t 0) (X t (-1)) (Y t (-1)))
  (below:okRow (X t 0) (X t 1) (Y t 1))
  (th:stn Y t 0 0):stn X t 0 0:=by
 rw [by_rows] at th ⊢
 have cv:pair (X t 0)=pair (Y t 0):=by
  funext v
  rw [pair,pair,ctr t (-1) (by decide) (by decide),ctr t 0 (by decide) (by decide),
   ctr t 1 (by decide) (by decide)]
 rw [pair_eq above,pair_eq below,cv,
  ctr (t+2) 0 (by decide) (by decide),ctr (t+1) 0 (by decide) (by decide)]
 exact th
lemma checkerboard {u:Int->Bool} (t:Int)
  (hn:∀ c:Int,-1<= c->c<=1->u c=B (t+c)):alt u:=by
 unfold alt
 simp only [hn (-1) (by decide) (by decide),hn 0 (by decide) (by decide),
  hn 1 (by decide) (by decide)]
 simp [B]<;>omega
lemma uniform {u:Int->Bool} (b:Bool)
  (hn:∀ c:Int,-1<= c->c<=1->u c=b):flat u:=by
 unfold flat
 simp only [hn (-1) (by decide) (by decide),hn 0 (by decide) (by decide),
  hn 1 (by decide) (by decide),and_self]
end AEC
namespace AEC
open ABr ADfa Front137 AEx
def full (k:Nat) (H I:Int):Int:=
 match coreR k H I with
 | none => ADfa.delay (block k H I)
 | some r => r.depth H I
def pick (r:Rg) (H I u v:Int):=
 let f:=ADfa.block r.k
 let A:=r.ch I
 let B:=r.ci H
 let C:=if B=0 then B else B-1
 if u=0 then (if v=0 then f A B else f A C)
 else (if v=0 then f (A-side r I) B else f (A-side r I) C)
lemma choose_eq (r:Rg) (H I u v z:Int)
  (hu:u=0\/u=-side r I)
  (hv:v=dv (decide (r.ci H=0)) z):
  pick r H I u v=block r.k (r.ch I+u) (r.ci H-v):=by
 have hb:v=0\/(v=1/\r.ci H≠0):=by rw [hv];simp [dv];omega
 dsimp only [pick]
 by_cases h:u=0
 · rw [if_pos h,show r.ch I+u=r.ch I by omega]
   split
   · congr 1;omega
   · rw [if_neg (by omega:¬r.ci H=0)];congr 1;omega
 · rw [if_neg h,show r.ch I+u=r.ch I-side r I by omega]
   split
   · congr 1;omega
   · rw [if_neg (by omega:¬r.ci H=0)];congr 1;omega
lemma from_good (r:Rg) (H I:Int) (hg:(fromRegion r H I).Good)
  (hm:¬(-2<= I-r.x/\I-r.x<=1)) (u v:Int):GoodId (pick r H I u v):=by
 simp only [fromRegion,if_neg hm,Tile.Good] at hg
 dsimp only [pick,side]
 by_cases hu:u=0<;>by_cases hv:v=0 <;>
  simp only [hu,hv,↓reduceIte]<;>first | exact hg.1 | exact hg.2.1 | exact hg.2.2.1 | exact hg.2.2.2
lemma from_signal (r:Rg) (H I y x t lag:Int)
  (hm:¬(-2<= I-r.x/\I-r.x<=1)):
  let u:=du (side r I) x
  let v:=dv (decide (r.ci H=0)) y
  ((fromRegion r H I).signal y x lag).get t =
   ACmp.point (pick r H I u v) (t-(lag+32*(2+u)-4)) ((4-side r I*x)%16) (y+16*v):=by
 rw [fromRegion,if_neg hm]
 rfl
variable {V G:Nat->Gr} {k:Nat} {H I h i:Int}
lemma extract (hv:Interp V G) (s o:Int) (hw:Normal k H I)
  (hy:0<= h-16*H+2/\h-16*H+2<=15) (hx:1<= i-16*I/\i-16*I<=16)
  (hg:(view k H I).Good) (hn:(view k H I).kind≠4):
  V k s h i=((view k H I).signal (h-16*H+2) (i-16*I) (32*(H+full k H I)-4-o)).get (s-o):=by
 obtain ⟨hd,ha,hb⟩:=hw.loc hy hx
 have core:crAt k h i=coreR k H I:=by rw [crAt,ha,hb]
 cases he:coreR k H I with
 | none =>
  rw [hv.ext _ _ _ _ hd (by rw [ha];exact hw.h) (core.trans he)]
  simp only [eView,lId,locR,locC,ha,hb,view,full,he,Tile.signal,SigE.get]
  congr 1;omega
 | some r =>
  simp only [view,he,full] at hg hn ⊢
  have hm:¬(-2<= I-r.x/\I-r.x<=1):=by
   intro e;rw [fromRegion,if_pos e] at hn;exact hn rfl
  rw [hv.rot _ _ _ _ _ (core.trans he) (by rw [mid,hb];exact hm)]
  have hchild:=child_coord he hm hy hx
  let u:=du (side r I) (i-16*I)
  let v:=dv (decide (r.ci H=0)) (h-16*H+2)
  have heq:lId r.k (rotH r i) (lY r h)=pick r H I u v:=by
   rw [lId,hchild.newH,hchild.newI,choose_eq r H I u v _ hchild.u rfl]
  have hg':=from_good r H I hg hm u v
  have hn':crAt r.k (rotH r i) (lY r h)=none:=
   (notHole (inside_block r.k _ _ (by have:=hchild.deep.1;omega)
    hchild.deep.2.2.2.1)).mp (show lId r.k (rotH r i) (lY r h)≠65535 from heq ▸ hg'.1)
  rw [hv.ext _ _ _ _ hchild.deep hchild.high hn',eView,heq,hg'.2,
   hchild.newH,hchild.y,hchild.x,from_signal _ _ _ _ _ _ _ hm]
  have ht:=child_time he s (du (side r I) (i-16*I))
  congr 1;omega
lemma full_trim (k:Nat) (H I:Int) (hn:(view k H I).kind≠4)
  (hd:(view k H I).depth<=6):full k H I=(view k H I).depth:=by
 cases he:coreR k H I with
 | none => simp only [view,full,he,Tile.depth]
 | some r =>
  simp only [view,he,fromRegion,full] at *
  split at hn
  · exact False.elim (hn rfl)
  · rename_i h
    simp only [if_neg h,Tile.depth] at hd ⊢
    omega
end AEC
namespace AEC
open ABr ADfa Front137 AEx
variable {k:Nat} {H I y x r c:Int}
lemma rot_view (hc:(view k H I).kind=2):
  ∃ z,coreR k H I=some z /\ ¬ (-2<= I-z.x/\I-z.x<=1) /\
   (view k H I).side=side z I/\full k H I=z.depth H I:=by
 cases he:coreR k H I with
 | none => simp [view,he,Tile.kind] at hc
 | some z =>
  have hn:¬(-2<= I-z.x/\I-z.x<=1):=by
   intro h
   simp only [view,he,fromRegion,if_pos h,Tile.kind] at hc
   contradiction
  refine ⟨z,rfl,hn,?_,?_⟩
  · simp only [view,he,fromRegion,if_neg hn,Tile.side,side]
  · simp only [full,he]
lemma Patch.foreground (hp:Patch k H I y x) (hn:Near y x r c)
  (ht:(window k H I).top=true) (hr:16<= r):
  (view k (H+1) (I+(c-1)/16)).kind=2:=by
 have hc:=hp.all r c hn
 have he:((window k H I).get r c).kind=2:=hc.resolve_left
  (fun h => by have:=(Sq.top_at ht r c).mp h;omega)
 obtain ⟨hy,hx⟩:=hp.bounds hn
 rw [get_window hy hx,show r/16=1 by omega] at he
 exact he
def orig (_:Nat) (H _ _:Int):Int:=32*H-4
lemma even_orig (k:Nat) (H I y:Int):orig k H I y%2=0:=by unfold orig;omega
def adj (s:Sq) (r c:Int):Int:=
 32*(r/16+(s.get r c).depth)
lemma align (hp:Patch k H I y x) (hs:(window k H I).Valid)
  (hn:Near y x r c) (he:(window k H I).top=true-> r<16):
  32*((H+r/16)+full k (H+r/16) (I+(c-1)/16))-4-orig k H I y =
    adj (window k H I) r c:=by
 obtain ⟨ha,hb⟩:=hp.bounds hn
 have hm:((window k H I).get r c).kind≠4:=by have:=hp.all r c hn;omega
 have hq:=Sq.shape hs r c
 have hu:((window k H I).get r c).depth<=6:=by
  cases ht:(window k H I).top with
  | false => exact hq.2.1 ht
  | true =>
   have hw:=hq.2.2 ht
   rw [if_pos (he ht)] at hw
   cases h:(window k H I).get r c<;>rw [h] at hw
   · have hz:=hw.1
     simp only [Tile.depth,hz]
     decide
   · contradiction
   · contradiction
 rw [get_window ha hb] at hm hu
 rw [orig,adj,get_window ha hb,full_trim _ _ _ hm hu]
 omega
end AEC
namespace AEC
open ABr Front137 AEx
variable {k:Nat} {H I y x r c:Int} {V G:Nat->Gr}
def target (s:Sq) (y x:Int):Gr:=fun t r c => (s.sig y (y+r) (x+c)).get t
def source (V:Nat->Gr) (k:Nat) (H I y x:Int):Gr:=
 fun t r c => V k (t+orig k H I y) (16*H-2+y+r) (16*I+x+c)
lemma normal_sig {s:Sq} (he:s.top=true-> r<16/\y<16):
  s.sig y r c=(s.get r c).signal (r%16) ((c-1)%16+1) (adj s r c):=by
 cases ht:s.top with
 | false => simp [Sq.sig,ht,adj]
 | true =>
  have:=he ht
  simp [Sq.sig,ht,adj,show ¬r>=16 by omega,show y≠16 by omega]
lemma aligned (hv:Interp V G) (hp:Patch k H I y x)
  (hs:(window k H I).Valid) (t:Int) (hr:-1<= r) (hr':r<=1)
  (he:(window k H I).top=true->y+r<16/\y<16):
  agree (source V k H I y x t r) (target (window k H I) y x t r):=by
 intro c hc hc'
 have hn:Near y x (y+r) (x+c):=by unfold Near;omega
 obtain ⟨ha,hb⟩:=hp.bounds hn
 have hh:=hp.wide.normal ha hb
 have hq:=(Sq.shape hs (y+r) (x+c)).1
 have hm:((window k H I).get (y+r) (x+c)).kind≠4:=by
  have:=hp.all _ _ hn;omega
 rw [get_window ha hb] at hq hm
 unfold source target
 rw [normal_sig he,get_window ha hb,
  extract hv _ (orig k H I y) hh (by omega) (by omega) hq hm,
  align hp hs hn (fun ht => (he ht).1),Int.add_sub_cancel]
 rw [show 16*H-2+y+r-16*(H+(y+r)/16)+2=(y+r)%16 by omega,
   show 16*I+x+c-16*(I+(x+c-1)/16)=(x+c-1)%16+1 by omega]
lemma roof (hv:Interp V G) (hp:Patch k H I y x) (hs:(window k H I).Valid)
  (ht:(window k H I).top=true) (t:Int) (hr:y+r=15)
  (hc:-1<= c) (hc':c<=1):
  source V k H I y x t r c =
   if t+orig k H I y-32*H+4<30 then B t else B (t+x+c):=by
 have hy:=hp.hx
 have hb:1<= x+c/\x+c<=32:=by omega
 have ha:0<= (15:Int)/\(15:Int)<=31:=by decide
 have hw:=(Sq.shape hs 15 (x+c)).2.2 ht
 rw [if_pos (by decide:(15:Int)<16),get_window ha hb] at hw
 obtain ⟨hd,hrow,hcol⟩:=hp.wide.loc ha hb
 have he:=(kind_at hp.wide ha hb).1.mp ((Sq.top_at ht 15 (x+c)).mpr (by decide))
 have hi:=hp.wide.h
 unfold source
 rw [Int.add_assoc _ x c,Int.add_assoc _ y r,hr,
  hv.ext _ _ _ _ hd (by omega) he]
 rw [crAt,hrow,hcol] at he
 simp only [view,he,Tile.Wall] at hw
 rw [eView,lId,locR,locC,hrow,hcol,hw.1]
 have hj:16*H-2+15-16*(H+15/16)+2=15:=by omega
 rw [hj,hw.2 _ _ (by omega) (by omega)]
 have ht':=even_orig k H I y
 split<;>split<;>first | exact B_same (by omega) | omega
lemma floor_bg (hv:Interp V G) (hp:Patch k H I y x) (hsq:(window k H I).Valid)
  (ht:(window k H I).top=true) (t:Int) (hr:y+r=16)
  (he:t+orig k H I y-32*H+4<30)
  (hc:-1<= c) (hc':c<=1):
  source V k H I y x t r c=B t:=by
 have hy:=hp.row_top ht
 have hn:Near y x (y+r) (x+c):=by unfold Near;omega
 obtain ⟨ha,hb⟩:=hp.bounds hn
 have hf:=hp.foreground hn ht (by omega)
 obtain ⟨z,hrg,hm,_,_⟩:=rot_view hf
 obtain ⟨_,hrow,hcol⟩:=hp.wide.loc ha hb
 rw [show (y+r)/16=1 by omega] at hrow
 have hx:=child_coord (h:=16*H-2+(y+r)) (i:=16*I+(x+c)) hrg hm (by omega) (by omega)
 have hcore:crAt k (16*H-2+(y+r)) (16*I+(x+c))=some z:=by
  rw [crAt,hrow,hcol,hrg]
 unfold source
 rw [Int.add_assoc _ x c,Int.add_assoc _ y r,
  hv.rot _ _ _ _ z hcore (by rw [mid,hcol];exact hm)]
 have hz:z.ci (H+1)=0:=by
  have hs:=(Sq.shape hsq 16 (x+c)).2.2 ht
  rw [if_neg (by decide:¬ (16:Int)<16)] at hs
  simp only [get_window (by decide:(0:Int)<=16/\(16:Int)<=31) hb,view,
   show (16:Int)/16=1 by decide,hrg,fromRegion,if_neg hm,Tile.Start] at hs
  exact of_decide_eq_true hs
 unfold Rg.ci at hz
 rw [hv.bg _ _ _ _ hx.deep (by unfold lT;omega)]
 have ho:=even_orig k H I y
 exact B_same (by unfold lT;omega)
end AEC
namespace AEC
open ABr Front137 AEx
variable {k:Nat} {H I y x:Int} {V G:Nat->Gr}
lemma right_side (hv:Interp V G) (hp:Patch k H I y x) (hs:(window k H I).Valid)
  (htop:(window k H I).top=true->y=15) (t:Int):okRow (source V k H I y x t 0)
   (source V k H I y x t 1) (target (window k H I) y x t 1):=by
 by_cases h:(window k H I).top=true/\y=15
 · obtain ⟨ht,rfl⟩:=h
   by_cases he:t+orig k H I 15-32*H+4<30
   · left
     intro c h h'
     rw [floor_bg hv hp hs ht t (by decide) he h h']
     simp only [target,Sq.sig,ht,decide_true,Bool.and_true,↓reduceIte,
      show (15:Int)+1 >=16 by decide,SigE.get,Int.add_zero]
   · have ha:alt (source V k H I 15 x t 0):=by
      apply checkerboard (t+x)
      intro c h h'
      rw [roof hv hp hs ht t (by decide) h h',if_neg he]
     exact Or.inr ⟨Or.inl ha,Or.inl ha⟩
 · left
   apply aligned hv hp hs t (by decide) (by decide)
   intro ht
   exact False.elim (h ⟨ht,htop ht⟩)
lemma by_valid (hv:Interp V G) (hp:Patch k H I y x)
  (hs:(window k H I).Valid) (htop:(window k H I).top=true->y=15) (s:Int)
  (ht:∀ t:Int,stn (target (window k H I) y x) t 0 0):
  stn (V k) s (16*H-2+y) (16*I+x):=by
 rw [by_shift _ _ _ _ (orig k H I y)]
 refine transfer (X:=source V k H I y x) (Y:=target (window k H I) y x) ?_
  ?_ (right_side hv hp hs htop _) (ht _)
 · intro z
   exact aligned hv hp hs z (by decide) (by decide) (by intro hw;have:=htop hw;omega)
 · left
   exact aligned hv hp hs _ (by decide) (by decide) (by intro hw;have:=htop hw;omega)
end AEC
namespace AEC
open ABr Front137 AEx ADfa
variable {k:Nat} {H I x h i:Int} {V G:Nat->Gr}
def Down (k:Nat) (h i:Int) (r:Rg):Prop:=
 ∀ a b,Near h i a b->h<= a->crAt k a b=some r /\ ¬ mid r b
def Ceiling (V:Nat->Gr) (k:Nat) (h i:Int):Prop:=
 ∀ s b,i-1<= b->b<= i+1->V k s (h-1) b =
  if s<2*h-2 then B s else B (s+b)
lemma down_at (hp:Patch k H I 16 x) (ht:(window k H I).top=true)
  {a b:Int} (hn:Near (16*H-2+16) (16*I+x) a b) (hl:16*H-2+16<= a):
  IsC k a b:=by
 have hn':Near 16 x (a-(16*H-2)) (b-16*I):=by unfold Near at hn ⊢;omega
 obtain ⟨ha,hb⟩:=hp.bounds hn'
 have hu:=hp.foreground hn' ht (by omega)
 have hh:=(kind_at hp.wide ha hb).2.1
 rw [get_window ha hb,show (a-(16*H-2))/16=1 by omega,
  show 16*H-2+(a-(16*H-2))=a by omega,show 16*I+(b-16*I)=b by omega] at hh
 exact hh.mp hu
lemma down_of_patch (hp:Patch k H I 16 x) (hs:(window k H I).Valid)
  (ht:(window k H I).top=true):
  ∃ r,Down k (16*H-2+16) (16*I+x) r/\lY r (16*H-2+16)=0:=by
 obtain ⟨r,hr,hm⟩:=down_at hp ht
  (a:=16*H-2+16) (b:=16*I+x) (by unfold Near;omega) (by omega)
 refine ⟨r,?_,?_⟩
 · intro a b hn hl
   obtain ⟨z,hz,hnot⟩:=down_at hp ht hn hl
   have:=coreAt_neighbor hr hz hn
   subst z
   exact ⟨hz,hnot⟩
 · have hm':=hp.hx
   have hx:1<= x/\x<=32:=by omega
   have hy:0<= (16:Int)/\(16:Int)<=31:=by decide
   obtain ⟨_,ha,hb⟩:=hp.wide.loc hy hx
   rw [crAt,ha,hb] at hr
   rw [mid,hb] at hm
   have hq:=(Sq.shape hs 16 x).2.2 ht
   simp only [if_neg (by decide:¬ (16:Int)<16),get_window hy hx,view,hr,fromRegion,if_neg hm,Tile.Start] at hq
   have h₀:r.ci (H+16/16)=0:=of_decide_eq_true hq
   unfold Rg.ci at h₀
   unfold lY
   omega
lemma ceiling_of_patch (hv:Interp V G) (hp:Patch k H I 16 x)
  (hs:(window k H I).Valid) (ht:(window k H I).top=true):
  Ceiling V k (16*H-2+16) (16*I+x):=by
 intro s b hl hu
 have hw:=roof hv hp hs ht (s-orig k H I 16) (r:=-1) (c:=b-(16*I+x))
  (by decide) (by omega) (by omega)
 unfold source at hw
 rw [Int.sub_add_cancel,show 16*I+x+(b-(16*I+x))=b by omega,
  show 16*H-2+16+ -1=16*H-2+16-1 by omega] at hw
 rw [hw]
 unfold orig
 split<;>split<;>first | exact B_same (by omega) | omega
lemma before_child (hv:Interp V G) (s:Int) (r:Rg)
  (hd:Down k h i r) (hw:Ceiling V k h i)
  (hp:lT r s < -2):stn (V k) s h i:=by
 have cell (z a b:Int) (hz:z<= s+2) (hn:Near h i a b) (ha:h<= a):
   V k z a b=B z:=by
  obtain ⟨hc,hm⟩:=hd a b hn ha
  have:=in_child hc hm
  rw [hv.rot _ _ _ _ r hc hm,hv.bg _ _ _ _ (by unfold DCell;omega)
   (by unfold lT at hp ⊢;omega)]
  exact B_same (by unfold lT;omega)
 let X:Gr:=fun z a b => V k (z+0) (h+a) (i+b)
 have he:∀ z,z<= s+2->0<= z-s->X z 0 0=B z:=by
  intro z hz _
  simp only [X,Int.add_zero]
  exact cell _ _ _ hz (by unfold Near;omega) (by omega)
 have hflat (a:Int) (hl:0<= a) (hu:a<=1):flat (X s a):=by
  apply uniform (B s)
  intro b hb hb'
  simp only [X,Int.add_zero]
  exact cell _ _ _ (by omega) (by unfold Near;omega) (by omega)
 have hmid:=hflat 0 (by decide) (by decide)
 have hlast:=hflat 1 (by decide) (by decide)
 have hu:silent (X s 0) (X s (-1)):=by
  by_cases hh:s<2*h-2
  · right;right;refine ⟨hmid,?_⟩
    apply uniform (B s)
    intro b hb hb'
    simp only [X,Int.add_zero,show h+ -1=h-1 by omega,hw s (i+b) (by omega) (by omega),if_pos hh]
  · right;left;apply checkerboard (s+i)
    intro b hb hb'
    simp only [X,Int.add_zero,show h+ -1=h-1 by omega,hw s (i+b) (by omega) (by omega),
     if_neg hh,Int.add_assoc]
 rw [by_shift _ _ _ _ 0,Int.sub_zero]
 change stn X s 0 0
 rw [by_rows,pair_zero hu,pair_zero (show silent (X s 0) (X s 1) from
  Or.inr (Or.inr ⟨hmid,hlast⟩)),he (s+2) (by omega) (by omega),
  he (s+1) (by omega) (by omega),B_same (s:=s+2) (z:=s) (by omega),
  B_opp (s:=s+1) (z:=s) (by omega)]
 cases B s<;>rfl
lemma at_child (hv:Interp V G) (s:Int) (r:Rg)
  (hd:Down k h i r) (hw:Ceiling V k h i) (hy:lY r h=0)
  (ih:∀ l< k,∀ t a b:Int,-2<= t->Here l a b->stn (V l) t a b)
  (left:∀ l< k,∀ t a:Int,-2<= t->2<= a->V l t a (-1)=B (t+a)):
  stn (V k) s h i:=by
 by_cases he:-2<= lT r s
 case neg => exact before_child hv s r hd hw (by omega)
 obtain ⟨hr,hm⟩:=hd h i (by unfold Near;omega) (by omega)
 have hh:=in_child hr hm
 have child:=ih r.k (core_scale hr) _ (rotH r i) (lY r h) he (by unfold Here;omega)
 have cell (t a b:Int) (hn:Near h i a b) (hz:s<= t):
   V k t a b=V r.k (lT r t) (rotH r b) (lY r a):=by
  by_cases ha:h<= a
  · exact hv.rot _ _ _ _ _ (hd a b hn ha).1 (hd a b hn ha).2
  have hh':Near h i h b:=by unfold Near at hn ⊢;omega
  have hu:=in_child (hd h b hh' (by omega)).1 (hd h b hh' (by omega)).2
  unfold Near at hn
  have ht:-2<= lT r t:=by unfold lT at he ⊢;omega
  have hx:lY r a=-1:=by unfold lY at hy ⊢;omega
  rw [hx,left r.k (core_scale hr) _ _ ht (by omega),show a=h-1 by omega,
   hw t b (by omega) (by omega),if_neg (by unfold lY at hy;unfold lT at ht;omega)]
  exact B_same (by unfold rotH lX lT size;split<;>omega)
 unfold stn
 rw [cell (s+2) h i (by unfold Near;omega) (by omega),cell (s+1) h i (by unfold Near;omega) (by omega),
   cell s (h-1) (i-1) (by unfold Near;omega) (by omega),
   cell s (h-1) i (by unfold Near;omega) (by omega),cell s (h-1) (i+1) (by unfold Near;omega) (by omega),
   cell s h (i-1) (by unfold Near;omega) (by omega),cell s h i (by unfold Near;omega) (by omega),
   cell s h (i+1) (by unfold Near;omega) (by omega),cell s (h+1) (i-1) (by unfold Near;omega) (by omega),
   cell s (h+1) i (by unfold Near;omega) (by omega),cell s (h+1) (i+1) (by unfold Near;omega) (by omega)]
 rw [show lT r (s+2)=lT r s+2 by unfold lT;omega,
   show lT r (s+1)=lT r s+1 by unfold lT;omega,
   show lY r (h-1)=lY r h-1 by unfold lY;omega,
   show lY r (h+1)=lY r h+1 by unfold lY;omega]
 have hn:lX r i≠0:=by
  have hx:=(crAct hr).1.1.2.2.1
  have hp:=r.pos
  unfold lX;unfold mid col at hm;omega
 by_cases hj:lX r i<0
 · rw [show rotH r (i-1)=rotH r i-1 by unfold rotH lX;unfold lX at hj;split<;>omega,
     show rotH r (i+1)=rotH r i+1 by unfold rotH lX;unfold lX at hj;split<;>omega,
     (rule_flip _ _ _ _ _ _ _ _ _ _).1]
   exact child
 · rw [show rotH r (i-1)=rotH r i+1 by unfold rotH lX;unfold lX at hj hn;split<;>omega,
     show rotH r (i+1)=rotH r i-1 by unfold rotH lX;unfold lX at hj hn;split<;>omega,
     (rule_flip _ _ _ _ _ _ _ _ _ _).2]
   exact child
end AEC
namespace AEC
open ABr
lemma verified
  (cover:∀ (k:Nat) (H I:Int),0<= H/\H+1<2^k->0<= I/\I+1<2^k ->
   ∀ y x:Int,1<= y/\y<=30->2<= x/\x<=31 ->
   (window k H I).cross y x=true->(window k H I).Valid)
  (upper:∀ {s:Sq},s.Valid->s.top=true->∀ x:Int,2<= x/\x<=31 ->
   s.cross 15 x=true->∀ t:Int,EStencil (fun r c => s.sig 15 (15+r) (x+c)) t)
  (verify:∀ s:Sq,s.Valid->∀ y x:Int,1<= y/\y<=30 ->
   2<= x/\x<=31->s.cross y x=true->s.top=false->∀ t:Int,
   EStencil (fun r c => s.sig y (y+r) (x+c)) t):CheckCrossIH:=by
 intro V G hv k s h i ih left _ _ he hc hm
 obtain ⟨H,I,y,x,hw,hl,hu,il,iu,rfl,rfl⟩:=fit hc
 have hp:=patch hw ⟨hl,hu⟩ ⟨il,iu⟩ he hc hm
 have hs:=cover k H I (by have:=hw.h;have:=hw.h';omega)
  (by have:=hw.i;have:=hw.i';omega) y x hp.hy hp.hx hp.cross
 cases ht:(window k H I).top with
 | false =>
  exact by_valid hv hp hs (by intro e;rw [ht] at e;contradiction) s
   (verify _ hs y x hp.hy hp.hx hp.cross ht)
 | true =>
  rcases hp.row_top ht with rfl|rfl
  · exact by_valid hv hp hs (fun _ => rfl) s (upper hs ht x hp.hx hp.cross)
  · obtain ⟨z,hz,hy⟩:=down_of_patch hp hs ht
    exact at_child hv s z hz (ceiling_of_patch hv hp hs ht) hy ih left
end AEC
namespace AEx
def DEEP:Nat:=437
def chanCode:Nat:=0xb0052faf852faf052fae852fae052fad852fad052fac852fac052fab852f2a2de3ab052faa852faa052fa9852fa9052fa8852fa8052fa7852fa7052fa6852fa6052fa5852fa5052fa4852fa4052fa3852fa3052fa2852fa2052fa1852fa1052fa0852fa0052f9f852f9f052f9e852f9e052f9d852f9d052f048172000603000e0600a6020012000005ff0006050006040c2de30005fe003a019c85a69c05449b85fd9b05b59a85b49a05ac9985bf9905b398852f98052f97852f97052f96852f96052f95852f9505bc94852f94052f93852f93052f92852f9205a591852f91052f90852f90052f8f852f8f052f8e852f8e052f8d852f8d052f8c852f8c052f8b852f8b052f8a852f0c2c560bbd330019f90005f70181da00a5f50009f40005f30005f28a052f89852f8905a48885a388052f8785fc87052f86852f86052f85852f85052f84852f84052f83852f83052f82852f82052f81852f81052f8085a28005fb7f85417f05fa7e85b17e052f7d85be7d05b07c85bd7c052f7b852f7b052f7a85bb7a052f79852f79052f78852f78052f0005f80005f600a5f10009f00015ef0011ee0031ed0009e20481da0029e700a5ec0009eb001de60015e10011e00009d9000dd80019df0005de0005d70005d60021d10019c90005c3001dd00005cf0005c80005c70005ce0005c20015ea0011e90005e50041e40031e803ade30005dd0005dc0005d50021db0005d40039d30011d20005cd0005cc0005c60005c50041cb012dca0005c40005c17785ad7705467685457605447585437505b57485b47405ac7385bf7305b372852f72052f71852f713d4770ad53702d486fbd476f3d526e85b66e055b6d85ad2a2cbd29bcbc6d05466c85456c05a66b85446b05a16a853b6a053a69853169053068853968052f67852f67052f66bd526605516585466505456485506405a66385446305b96285b56205b46185ac6105ab6085b360052f5f852f5f052f5e85bc5e052f5d852f5d052f5c852f5c052f5b85a55b052f5a852f5a052f59852f59052f58852f58052f57852f57052f56852f56052f55852f55052f03acbd033d8800299000059b00399a00219d00119900199800a59500099400218f001d8e000d9300059200058d00058c00118b000d8700198400198a000589000586000585000581004183012d820005805485425405415385405305c05285b152052f5185be5105b05085af5005bd4f85a84f05a74e852f4e052f4d852f4d05bb4c85ba4c052f4b85b84b052f4a852f4a052f4985a24905b748854148054047853f4705b24685b146052f4585aa4505b04485af4405a94385a843052f42852f42052f41852f41052f40852f40052f3f85a43f05a33e852f3e05a03d84003d052f3c852f3c052f3b852f3b052f3a852f3a053e3985ae39054b3885a738055837814a37053e3685a236054d35859f35054134854c34054033859e33053732852f32052e31853631052d00359c00059700399600059100057f00097e00157d00117c00317b012d7a001d7400056c000573000979018172001578001177000971000d7000216b001961001d6a00056900056000055f012d55003176012d7500056f00296e00216d00056800056700055e00055d00396600055c30acd7303cd62fad532f2d482ebd472e3d522d85652d055b2c855a0031542c2d532bad482b3d472aacc92a2c5629bd33293cc828853c2804bb278532273d5226855126054625854525055024854f24054423854323053b22853a22053121853021053920852f20052f1f852f00212a00392600112500192400051f00051e00051700051600411d012d1c00051500291400392300352900212800112200192100091b002113001d12000d1a00051900051100051000050f00050d00050b00390e00050c1f04d51e80d41e05641d854b1d05591c85581c014a1b853e1b013d001163000d570019620005561a854e1a054d19854219054118854c18054b17854017053f16853816053715852f15052e14853614053513852d13052c12814a00094912053e11813d1105341084c510052b0f84b80f00c40e84b70035270005200005180005050005000004fd0005040004ff0004fc00050a0005090005080005070005060005030004fe0004fb0005020005010010fa0030f9012cf800a4f70008f60014f50010f40030f30e2cf20924f10008f00014ef0010ee0030ed0014ec0010eb000cdd0030ea012ce90004dc00a4e80008e70020db001cda0004ce0004cd0004c10004c00038cc0010cb0004bf0040be0014e60010e50004d90040d80030e40e2ce30dacd70d3cd60030ca0cacc90c2cbd0bbcbc0b3cc80a84c70a04bb0984ba0004b50004b40004b30004ac0004ab0004a50028b20020b10004aa0038a90034b00020af0010a80018a70004a40004a30004a10040a20004a00924e20008e10884d50800d40014e00010df0008d3000cd20784c60704c50684b90604b80580c40504b70480530030de0004d10020d0001ccf0018c30004c20004b60034ae0004a60004ad00149f00109e00089d001c9c00049b00048900048100047700048000047600047500049400049a00049900049300049800049700049200049100049600049500049000048f00048800048700048e00048600047f00047e00047400047300047d00047c00047200047100048d00048c00048500048400048b00048a00048300048200047b00047a00047000046f00047900047800046e00a46d00086c00146b00106a003069042c6802a46700086600146500106400a463000862001c5900045000146100106000045800405700305f042c5e03ac56033c5500044f00044e00044800044700284d00204c00044600384502a45d00085c02045401805300145b00105a000852000c5100344b001044001843001c4a00044900044200044100a44000083f00203a001c3900183400043300042e00042d000c3e00043d00043800043700043c00043b00043600043500043200043100042c00042b00043000042f00042a000429001028003027012c2600a425000824001423001022000c1d003021012c2000041c00281b00a41f00081e00201a001c19001418001017000814000c1300181600041500041200041100001000080f00140e00100d00080c00000900140b00100a000808000c07000006000805000004000803000402000001000000
def chanParts:Nat:=0x84100849c4a0084900851c4a0085100864c4a0086400811c4a0081100878c4a008820087884800878008118480081100864848008640085184800851008498480088a008c2c4a008c2008cfc4a008cf00824c4a0082400829c4a008290082fc4a0082f00835c4a008350083bc4a0083b00841c4a0084100907c4a0090700909c4a0090900841c4a0084100849bca0084900851b4a008510105aaca0105a00801a4a008010105a9c80105a0085194800851008498c80084900841848008410090984800909009078480090700841848008410083b8480083b00835848008350082f8480082f00829848008290082484800824008cf848008cf008c2848098271dc2c4160e81b1b4264161b4261d87741a0b42e14034412140341643a4161202d13c5041613c501605941a1643a1b06d41a1b06d1d47641e160591ac6c41e1ac6c1d0754220084100849c360084900851c3a0085100864c3e0086400811c4211c481384f41a1384f15c5841e118471344e41e1344e1585742215c581a86b422114461304d4221dc2c2043241a204322243841e1d8772008141e2008121489422224380f43e4221d4761e8804220081100878c460087800882c4a008820088ac4a0088a0088fc4a0088f00895c4a008950088ac4a0088a008c2bca008c2008cfb4a008cf0101eaca0101e00801a4a0f43e2243801c2343d214890202243820432018204321dc2c014214892008101c200811d877018210851e8800201e8801d47601c1fc7a1d075020008010101e9c80101e008cf948008cf008c28c8008c20088a8480088a00895848008950088f8480088f0088a8480088a00882848008820087884400878008118401dc2c098270101d8771b4260141b4260e81b0101d4761b06d0181b06d1643a0141d0751ac6c01c1ac6c160590181643a140340101605913c500141cc741a86b0201a86b15c5801c1a46a1585702015c581384f018158571344e01c154561304d020008110086483c0086400851838008510084983409c281202d4120b8130d01738e0d0170e81b3120e81b18c2029618c200080221a0b42e14034392140341643a3161202d13c5039613c501605931a1643a1886329a188630080221e160591846229e18462008022220600f0b81340a03c1007414406050090600f4060600f0701d40a074140a01840a0a0180b42e40e0701d09c2840e09c280b02d412048130581740e058170681b412098270ac2c4160681b09426416094260a82b41a0441205416412054160641a4160081100815c160081500819c1a0641a0902541a090250a42a41e0081900824c1e0082400829c2204c1405c1840a05c1806c1c40e0b8130d01740e0d0170e81b41206c1c098274120982711c484160e81b10026416100261184741a0b42e0cc344120cc340e43a4160b02d0c8334160c8330e03941a0e43a0fc4041a0fc401144641e0e0390f83f41e0f83f1104542211c481384f39a1384f15c5831e118471344e39e1344e1585732215c58180612a2114461304d3a20ac2c0c43241a0c4320dc3841e0a82b0c03141e0c0310d8374220dc380f43e4220a42a0bc30422008290082fc260082f00835c2a008350083bc2e0083b00841c320084100849bb60084900851b3a008510105aabe0105a00801a420080218c2019418c200e81b1100e81b0d01708c0080218863198188631643a114008021846219c18462160591181643a14034090140340b42e00c1605913c5009413c501202d0101202d09c2800c00802180611a01806115c5811c17c601585712015c581384f0981384f11c48014158571344e09c1344e11847018154561304d0a01304d1144601c12c4c1104502011c48098270101184710026014100260e81b0100e81b0d01700c0d0170b813008114460fc400180fc400e43a014110450f83f01c0f83f0e0390180e43a0cc340100cc340b42e00c0e0390c8330140c8330b02d010008010105a9bc0105a0085193800851008498b4008490084183010c440f43e0200f43e0dc3801c0f03d0d8370200dc380c4320180c4320ac2c0140d8370c03101c0c0310a82b0180000000000203008410083b82c0083b008358280d4360bc300200bc300a42a01c008350082f8240082f008298200b8130600f0040b42e0a0180080a018074140040b02d09c2800c09c280701d0080741403c100000701d0600f0040ac2c098270100982706c1c00c0a82b09426014094260681b01006c1c05c180080681b0581700c0a42a09025018090250641a014008290082481c00824008198180641a0541601000819008158140500908c0c28608c0c0080220a03c1007414306050090600f3860600f0701d30a074140882328a088230080220e0701d0842228e084220080221203c1004c14406020090380f4060380f0481340a0140601c084060080100805c060080500807c0a01c080340e40a0340e0441240e008070080dc0e0080d00811c1204c1405c1838a05c1806c1c30e048130581738e058170681b31206c1c0802129208021008022160681b07c2029607c200080221a0441205416392054160641a3160081100815b960081500819b1a0641a0781f29a0781f0040221e008190101ea9e0101e00801a220080208c0c18408c0c0500910000802088231880882307414104008020842218c084220701d1080741403c100800701d0600f0840600f0500900000802080211900802106c1c10c0080207c2019407c200681b11006c1c05c1808805c1804c140040681b0581708c0581704813008004020781f1980781f0641a114008010101e99c0101e008199180641a05416090054160441200c0081900815894008150081181004c1403c10000048130380f0040380f02009000044120340e0080340e01c08004008110080d80c0080d0080780801c0801406000008070080580403004008022060200902c0c28602c0c0080220a0140601c083060080100805b860080500807b0a01c080280b28a0280b0040220e008070100aa8e0100a00801a1200802030041800080202c0c18402c0c02009100004020280b1880280b01c08104008010100a98c0100a0080790801c08014060800080700805884008050080180000c04004022060080101003a860100300801a0a0040200c04180008010100398401003008019000000000000a0600000000009800000000000201
def moveCode:Nat:=0x99ccad76ab4d72b75aacc66db66b2dd2e7729acca6933994d2673298cc23b1c8cc6e35198dc6a3318b8dc2df5fb711e092995c85f86cb68b6d93b9d2ee73389baed76bb5daee6732b5da976bb5daed76bb5daed76bb5daeed368b3d9acb67b3596c96377239a46cb12a2a22d322ed76bb5daed76bb5daeec360afd7abb5faf576b95b89aee22bb5daed77205daed76bb5daed775aacc65583a54562aea52d962ad554fd529b53a9546a14e169b0754fa70aa9b4c169906427a5a5a95422852686fc365228f46a28be882da1d0a12fc154fdcee671aee73389baed76bb5daeddef1783d9d341a04fd1e8e73b9a773a5db89c2e06faed773e9eba5d0e7734f2773a5dce671375daed76bb5daed76bb5daed76bb5daed76bb5dcda6b329a4ce6531984bc9b2e37cb6592b954a60b2893c92432636496490291c8a422a3226042305db017abb5daed77208faee3d155daed76bb5daed76bb5daee26bb88af578bb5daed77208faee3d1d8e46636bb5daed76bb5daed771a8caed77188bace2cbe8ac5168c489c4977115faf576bb8843d70b687435b8cb33162190b854246e3a2911211078341609038140600ff14b65fcfd7e3edf42a7caacd0f87ba4922f1783d9eaf479bc8b6f1783bd20ee473b5d8eb753a5d0e773395c8e35db89c2e06faed76de6e921b8db4032d923a6d145b2d86bb59aad469b49a2d04e33c54ce66b31962765324f67a6431d8cc55a3116414618d86ac260aed80bf5f2f578bb5dae972b85bad96ab42c2cd64b1582bd5c73392b55827320ac5230152ac5e2e168b0742d138d0c830552a442a853a994a5b5228cb0571188882a250a8036884fa793a9c18214d83a4da6932984ba592a942824d24912da411e8e46a31168a17a251064180a90e8642a11068240a004e7f3f1f4347c221ecf4410f1e4f0773b1d4e873391c4381a0b054786b191c0de302b9b87037188c0542813894c03a180c0d82d320e8da30311b0d630168c8606a348d4d06715198502f328b4c832318c0c42730894c05f08840405e2e970b65a2c960ae560c1546e272a14ca4512813c9c4d2612c524a249208e4622910864220900703f1f0f478371d8e872201c0586e36138d46833190c4602f170b4582b150a4502713094482311084401f050783a1c0d86832180b8582a0d0a0202612088401e0607034180b030281208038180a04018080200
def moveParts:Nat:=0x6d5b5bfefe6d5b5bf6fc6d5b5beeb06d5b5beaf96d5b5be2f76d5b5bdae24427243e719cd69bd56792a499517e6d5b5bd2f36d5b5bcaf16d5b5bc2ef6d5b5bbaed6d5b5bb2eb6d5b5baaec6d5b5baeea6d5b5ba6e86d5b5b9ee62b1962aed76d5b5b96e46d5b5b8ee26d5b5b86e06d5b5b7ee16d5b5b82df6d5b5b7add6d5b5b72db6d5b5b6ad96d5b5b62926559462ad564d92b457e4419643ed714c52b59fa6318b62ad53b8262a1fcb51f57d1f3655ee629f27adeab4890305f4b4deb7cad27c1ef7cdf07a87b7bc8e2187c60580b457eb425121a4e9ccd2b3ea6304c093cbe93a4db3a55929929517e3e1415f53f94e5121a4e24ace2448eb36749365887accb2ecab26c8b1ec6b16c4b0ec26d5b5b06c06d5b5afebeaf6bcaeebaae5b56d5b5ae1b56d5b5adeb6ad6b4acdb56d5b5ac9b56d5b56d5b5ac6b06d5b5abeae6d5b5abaad6d5b5ab2ae6d5b5ab6ac6d5b5aaeaa6d5b5aa6a81a4d2a9ea614c52145462e8262e6705154450ea59dea1992619a6a49825d19e72136a35166450e6898660a829f9747c24890a8aa1992619a2a099a659a6669825d9948d1f07ba7c92234916f29e6d69da729ba6a99a62976d6966d5b5a56946d5b5a4e926d5b5a3e916d5b5a428f6d5b5a46906d5b5a3e8e6d5b5a368ca2da6a2a89a2287a1a85a11dba0dd9a0a816d6809fdd39f9d19f5cf6d5ce6d5b59f27b6d5b59e9bd438c49e4c29e0dd32cca3b8262a2709de769926d9d674966589cc68958582b2722ae712a41f2a2709be6e9926d9b26b9aa699a26799a655166450e634fa624f07d9866097e5e9747c22087970731c87196e5a9665895c5a9585895654236535fa52946503058893dec93a4d9324b92a499217e91d7b5e9798d6348ce4658961916445795d90e42906408fe3e8f63c8ee3a5b56c8de395b6388de368d6348ce3234d698c63088a218be2e87a2d8b22b8aa298a22789a258922388a218821f87a1d8721b86a198621785a158521384a118420f839b56d5b5835b56d5b58320b82a09821b56d5b581db581a056d5b5812036d5b580a016d5b5801ff798f9324c53e1413953f218cb2489034c687f9fd328c979de4314c4388c22e8262e5fc288527edfa305f97e1f77d9f57d1f37c9f17c1ef655ee629ed305882fdec7adea7a4877a08341881234e11ec86380dd32cca241e72388d799e5324c5790e2384e04a12778de249123785c9781df779dd771db769d96b5ac761aa4a83b4a43975dd66d5d5751d3749d1741cf6d5ce735a6731cb68d23729c9721c7719c5711c3709c16d5b56d5b56d5b5701bf6d5b56f9bd6f1bb6d5ba6e5b86ddb66d5b56d1b36c9b16c1af461176b92d6b5ac6adaa6a5176a12d69da6695a468d2368921685a067d9e6751b6711966d52669996614d5314b2009965c981b46c0f9911ac6a63c5c19d961358d655946298964d925fd7e3e0f75f4e43d0f35d9753c8f14d53418c620f991115900dc7c17c5e63c5c13d8e1358d6318b629893058854187619856118352982521473e0f7500e44ed3a2494e4dc6a5345c605805fd7e39ce65f4e45f17b5e9795e0f55dcd835cd65d9755b5745cd725c5705bd6e5b56c5ad6a1a5695a1675996559163589615815f5795d5715b569595615755955551532454c2187c52d481ed3b51d524e951304c05414f5394d5314b529495214728852285465154450d423e1415013f4f93d4f07d4ed3a2213921138208fe4dc6a4d85c2e0b74d5344cd324c5304bd174b92d3c12c2c92b4a8604a4394a1274992549123489214811f4791d4711b46919461174591545113449114406643caa438c4434c2430bc1c8bb1003f0f89c2187c248901ec8623c924150440d021ec863f4851f07b1e90b25d0a259092187c4208741c83418812448e2187c248902448e404414150440d02404412187c22100210ff208fe1ec863f4fc27cfb274eb3e8f93a0c53e0f7394e43d8f5364d83d0f3354d43c8f12d8b53c0ef2c8b13b8262a01d0942429ca63b4ec274eb3a8e93a0c539ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc218cb22087328c9320c7200c61f87d314c430cc2304c02fcbe2f4bc1c8bb2e8262e41d2e0b72d8b52d0b32c8b12c0af2b8ad2b0662acaa2a41f2a01d0701b29ca6294a428c7728852284501b43f0f89c0e03726c932808b228891f07b2408f1e0772308b27c9e274382709b2508d0e0370d89a0c0990b89825c7325895114940dc7c234911ec8624c902448e23c92234912388d1f07b228891e0772408f2388d2308b228892187c220871ec861e48521083208812007f1f87d1f07b1e8791e0771d8751d0731c8711c06f1b8111b46c0f8611ac6a1745c1a4681645819c661344c194641244818c620f8610f0600e83917c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c3e1184511043108411003f0f83d0f03b0e8390e0370d8350d0330c8310c02f0b82d0b02b0a829060280582109c260781d094240681908c22058210801f0781d0701b06819060170581505013048110400f0080b0380d020070100c0080b0280902007008020080201805008010100300801
def chan (z:Nat):Nat:=
 let v:=(chanCode >>> (24*z)) &&& 16777215
 (v &&& 32767)+(((chanParts >>> (52*(v >>>15))) &&& 4503599627370495) <<<15)
def move (z a b:Nat):Nat:=
 let w:=(moveCode >>> (9*z)) &&& 511
 (moveParts >>> (10*(4*w+2*a+b))) &&& 1023
def ECWalker:ADfa.Dfa137 Nat where
 start:=0
 next z a b:=move z a.toNat b.toNat
end AEx
namespace AEx
open ADfa
abbrev Quad:=Nat × Nat × Nat × Nat
abbrev Chan:=Nat × Q × Option (Tag × Quad)
def decodeChan (z:Nat):Option Chan:=
 if z=DEEP then none else
 let s:=chan z
 let w:Int:=((s >>>15) &&& 3:Nat)-(1:Int)
 let q:Q:=⟨((s >>>10) &&& 31)%17,Nat.mod_lt _ (by decide)⟩
 let t:Tag:=⟨w,((s >>>17) &&& 31:Nat),
  ((s >>>22) &&& 15:Nat)-(4:Int),((s >>>26) &&& 1) == 1⟩
 let u:Quad:=((s >>>27) &&& 1023,(s >>>37) &&& 1023,
  (s >>>47) &&& 1023,(s >>>57) &&& 1023)
 some (s &&& 1023,q,if w=0 then none else some (t,u))
def chanTile:Option Chan->AEC.Tile
 | none => .M
 | some (a,_,none) => .E (tile a)
 | some (a,_,some (t,u)) =>
  if 5<= t.depth then
   if -2<= t.dist/\t.dist<=1 then .M else
   .C (tile u.1) (tile (if t.t then u.1 else u.2.1)) (tile u.2.2.1)
    (tile (if t.t then u.2.2.1 else u.2.2.2)) t.side t.t (min 7 t.depth)
  else .E (tile a)
def toTile (z:Nat):=chanTile (decodeChan z)
end AEx
namespace AEC
open AEx
open ADfa ADfa.Pck
structure Directory where
 states:Nat
 moves:Nat
 codes:Nat
 count:Nat
namespace Directory
def liftBox (u a b:Nat):Nat:=
 let digit (i j:Nat):=
  move (ten u (2*((a+i)/2)+(b+j)/2)) ((a+i)%2) ((b+j)%2)
 digit 0 0+(digit 0 1 <<<10)+(digit 1 0 <<<20)+(digit 1 1 <<<30) +
  (((u >>>40) &&& (a+2*b)) <<<40)
def parent (d:Directory):Nat->Nat->Nat
 | 0,_ =>3298534883328
 | n+1,q =>
  if q=0 then 3298534883328 else
  let r:=(d.states >>> (13*q)) &&& 8191
  liftBox (parent d n (r/4)) (r/2%2) (r%2)
def entry (d:Directory) (q:Nat):=d.parent 12 q
def follow (d:Directory) (q a b:Nat):=
 let e:=liftBox (d.entry q) a b
 (e%1707+((d.moves >>> (11*(e%601))) &&& 2047))%1499
def edges (d:Directory) (q:Nat):=((d.entry q).testBit 40,(d.entry q).testBit 41)
def tab (d:Directory) (q:Nat) (i j:Int):=
 ten (d.entry q) (2*i.toNat+j.toNat)
def label (d:Directory) (q:Nat):=(d.codes >>> (8*q)) &&& 255
def branches (d:Directory) (m:Dfa137 Nat) (q:Nat):Bool:=
 pairs fun a b =>
  let r:=d.follow q a b
  decide (r< d.count) &&
  decide (d.edges r=((d.edges q).1&&decide (a=1),(d.edges q).2&&decide (b=1))) &&
  pairs fun i j =>
   decide (m.next (d.tab q ((↑a+(i:Int))/2) ((↑b+(j:Int))/2))
    ((↑a+(i:Int))%2) ((↑b+(j:Int))%2)=d.tab r i j)
lemma coverage (d:Directory) (m:Dfa137 Nat)
  (hb:0< d.count/\d.edges 0=(true,true) /\
   pairs (fun a b => decide (m.start=d.tab 0 a b))=true)
  (ht:∀ q< d.count,d.branches m q=true)
  (k:Nat) (H I:Int) (hi:Ins k H I):
  ∃ q,q< d.count/\d.edges q=(decide (H+1=2^k),decide (I+1=2^k)) /\
   ∀ a b,Bit a->Bit b->m.read k (H+a) (I+b)=d.tab q a b:=by
 refine m.square (fun q => q< d.count) d.tab d.edges ?_ ?_ k H I hi
 · refine ⟨0,hb.1,hb.2.1,?_⟩
   intro a b ha hb'
   have e:=of_decide_eq_true (pair_ok hb.2.2 ha hb')
   unfold Bit at *
   simpa only [Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg hb'.1] using e
 intro q hq a b ha hb
 have hh:=pair_ok (ht q hq) ha hb
 simp only [Bool.and_eq_true] at hh
 refine ⟨_,of_decide_eq_true hh.1.1,?_,?_⟩
 · have h:=of_decide_eq_true hh.1.2
   unfold Bit at ha hb
   simpa only [show a.toNat=1↔a=1 by omega,show b.toNat=1↔b=1 by omega] using h
 · intro i j hi' hj'
   have h:=of_decide_eq_true (pair_ok hh.2 hi' hj')
   exact (by
    simp only [Int.toNat_of_nonneg ha.1,Int.toNat_of_nonneg hb.1,
     Int.toNat_of_nonneg hi'.1,Int.toNat_of_nonneg hj'.1] at h
    exact h)
def pairSquare (a b c d:Tile):Sq:=⟨a,b,c,d,relative a b c d⟩
def hits (s:Sq) (i:Nat):Bool:=
 s.a.kind.testBit i||s.b.kind.testBit i||s.c.kind.testBit i||s.d.kind.testBit i
lemma hits_of_cross (s:Sq) (y x:Int) (hc:s.cross y x=true)
  (i:Nat) (hi:(3:Nat).testBit i=true):hits s i=true:=by
 have hc':=congrArg (fun n:Nat => n.testBit i) (beq_iff_eq.mp hc)
 simp only [Nat.testBit_or,hi] at hc'
 have pick (r c:Int) (h:(s.get r c).kind.testBit i=true):hits s i=true:=by
  unfold Sq.get at h
  unfold hits
  split at h<;>split at h<;>simp [h]
 simp only [Bool.or_eq_true] at hc'
 rcases hc' with ((h|h)|h)|h<;>exact pick _ _ h
def output (d:Directory) (f:Nat->Tile) (q:Nat):Sq:=
 pairSquare (f (d.tab q 0 0)) (f (d.tab q 0 1)) (f (d.tab q 1 0)) (f (d.tab q 1 1))
def good (d:Directory) (f:Nat->Tile) (z q:Nat):Bool:=
 let e:=d.edges q
 let s:=d.output f q
 e.1||e.2 || !(hits s 0) ||
  (decide (d.tab q 0 0≠z/\d.tab q 0 1≠z/\d.tab q 1 0≠z/\d.tab q 1 1≠z) &&
   (!(hits s 1)||(decide (d.label q<252)&&decide (s=code (d.label q)))))
def Fits (f:Nat->Tile) (z:Nat) (a:Tile) (u:Nat):Prop:=
 a=f u\/u=z/\a.kind≠1
lemma fit_test {f:Nat->Tile} {z u:Nat} {a:Tile} (hh:Fits f z a u)
  (h:a.kind.testBit 0=true):(f u).kind.testBit 0=true:=by
 rcases hh with rfl|⟨_,hn⟩
 · exact h
 cases a<;>simp [Tile.kind] at hn h
lemma fit_exact {f:Nat->Tile} {z u:Nat} {a:Tile} (hh:Fits f z a u)
 (h:u≠z):a=f u:=hh.resolve_right (fun v => h v.1)
lemma valid_of_good (d:Directory) (f:Nat->Tile) (z q:Nat) (he:d.edges q=(false,false))
  (hg:d.good f z q=true) {a b c w:Tile}
  (ha:Fits f z a (d.tab q 0 0)) (hb:Fits f z b (d.tab q 0 1))
  (hc:Fits f z c (d.tab q 1 0)) (hw:Fits f z w (d.tab q 1 1))
  (y x:Int) (h:(pairSquare a b c w).cross y x=true):(pairSquare a b c w).Valid:=by
 have hits0:=hits_of_cross _ y x h 0 (by decide)
 have hits1:=hits_of_cross _ y x h 1 (by decide)
 have up:hits (d.output f q) 0=true:=by
  simp only [hits,output,pairSquare,Bool.or_eq_true] at hits0 ⊢
  rcases hits0 with ((h0|h0)|h0)|h0
  · exact .inl (.inl (.inl (fit_test ha h0)))
  · exact .inl (.inl (.inr (fit_test hb h0)))
  · exact .inl (.inr (fit_test hc h0))
  · exact .inr (fit_test hw h0)
 simp only [good,he,Bool.false_or,up,Bool.not_true,Bool.and_eq_true,decide_eq_true_eq] at hg
 obtain ⟨⟨ea,eb,ec,ew⟩,ok⟩:=hg
 have eq:pairSquare a b c w=d.output f q:=by
  rw [fit_exact ha ea,fit_exact hb eb,fit_exact hc ec,fit_exact hw ew]
  rfl
 rw [eq] at hits1 ⊢
 simp only [hits1,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at ok
 exact ⟨⟨d.label q,ok.1⟩,ok.2⟩
lemma sound (d:Directory) (m:Dfa137 Nat) (f:Nat->Tile) (z:Nat) (hn:0< d.count)
  (hi:d.edges 0=(true,true)) (hb:pairs (fun a b => decide (m.start=d.tab 0 a b))=true)
  (ht:∀ q< d.count,d.branches m q=true/\d.good f z q=true)
  (hf:∀ (k:Nat) (h i:Int),Ins k h i->Fits f z (AEC.view k h i) (m.read k h i))
  (k:Nat) (H I:Int) (hh:0<= H/\H+1<2^k) (hi':0<= I/\I+1<2^k)
  (y x:Int) (hc:(window k H I).cross y x=true):(window k H I).Valid:=by
 obtain ⟨q,hq,he,hv⟩:=d.coverage m ⟨hn,hi,hb⟩ (fun q hq => (ht q hq).1)
  k H I (by unfold Ins;omega)
 rw [decide_eq_false (show ¬ H+1=2^k by omega),decide_eq_false (show ¬ I+1=2^k by omega)] at he
 have eq (a b:Int) (ha:Bit a) (hb:Bit b):
   Fits f z (AEC.view k (H+a) (I+b)) (d.tab q a b):=by
  rw [← hv a b ha hb]
  apply hf
  unfold Bit at ha hb
  unfold Ins
  omega
 have b0:Bit 0:=⟨by decide,by decide⟩
 have b1:Bit 1:=⟨by decide,by decide⟩
 have a:=eq 0 0 b0 b0
 have b:=eq 0 1 b0 b1
 have c:=eq 1 0 b1 b0
 simp only [Int.add_zero] at a b c
 exact d.valid_of_good f z q he (ht q hq).2 a b c (eq 1 1 b1 b1) y x hc
end Directory
def ecDir:Directory:=
 ⟨0x11d4cf82cf025dd556e8a5b1319994a5f61a0bdc2b87714a8bab427117cdb7987c48d655138a79c304ff2e350090e36bfcf3fac0b7422f52584ad851c538cde62d3806a567204142ed14110f92de8fb06889cba598afd0c12cf1a1b65eecd0fd7e72b214eec99069a2d8639117548c5ae87ee47a4daa4de00e5ca81b97d97363c485cff9018ceb49b96bcb569b643a1fe29770204cc39164ad4a75cdac9d90b76582247146b2e776c78250b793f36fd42d44a459494f932d2f363dbac1d7101a8f74c906fd5ec6d693d35f54468ed5cc98ec54c0db883b84e1eefde4a911122a483a0749336350875a78112dc6818a4d444245f55f17b8138ee601bc019aeee3889ee9d0b3b91f69c6b1ca36e8cc3500255a5094e6fd9cd3f7dc7c1f637604e8e966d51fb9631524eba57da4741a54b77c4d2caa0f5ee52e44581c16778a092ac4603889aeb9691b43efa87c8b10c237e81c4e4d98801d78bd9a4fb65beab711e8a0e6e453d306dcbc8633d610680bcc8a9c7b7ccb9ac37ac98f3dbf83a672ea7e538f31191dab44c78b8b74a00060b66bb0c801f926830847b321a2f6ef7aab3a6e0cec0349100f870e0e3b6d01ac5c327515d4676ce51d6b499c2c456c9772991d948084154f568de2a52d34c1aa687543851e22c0b66cd338797d48e2ad66b51c8c29313f2ca88292d60ea1df2c9936f66816fc7ac89508e1bbc55db7f47f41c3f3608c3cc643a1ceb8104f1854cfc4244433834ee5834d846ded7e1c876076b4ca121b7296067b435b0ab98237871eb9710aa65529a31147d4e2ca46dbecb82961ce53421e9af60e29be208195399004126e7736290ec430da0019678e14721333ae290ec6ee6a70aa407647877e21c9f66f82171b80013358803cc1b53bd3951631e4601aa415a61f3aaf329701e9a0aa0366459287a0c748684764ce54f63f68e1560803315fb38c7a813a2deaef825a7e0b94081c8bc12b5f000734b9936d5b7c5c5306b529e04bd28aec2f498321641dc832d7264541b1815f15e35a23e0c931154abc37c64fb270aeded2f7ba3e08403d638f55256becc6e4179050d6933392a4c35323bcab67a7a0502c00d954d83463874aab758aa0f210278bb0511ddebdc71e13889ce85701622294dd3998a122d0be669a195c9e09c32907b1b6edb90ac660b3d3a942ce954d45e242486b3f34dcab983cea5a0c0cfb5754ab8c420cfadf814eb3fa56c8b558c220587c0496df39358c4a2243c85763aa2fb85fa77c7569829895bce28d3fa2370d959d08bb8ab084e1929906863636aae4368ce47065247a460821ed56b32fb37aa82c2763f14ca72a59d33b01329d96ef106a89058a68401f899a022b14b838d021f945837d0a2da5d4b30d86419b6dd155a17bd082c8f30cb94d3f3ebba2e208143ec030a2b03e0d607db1320e7b20833634585a20e43274babb429b0090f066a6c23250a5f0776a100668c6a112c812a8090a8b544e486964973117c55e86b52f48e0115c09304d40eaca2101663c626a0b14093a4b34f9b5ff34dd64a89e6ba3a44e2c03566aa8bb9120cc9aa6014f3ce6e4a38099e4e7363a7a78d85e72e91c869d689374cd214ba66d15e96634996b95429c99535b6c699709947c4fa89a8293482ed4b3a7417c42abc28d5fb1515b79dd095a15f028da5f3a843c21b218d5707b9a645caedf220f5671c7f4c95a298b863b50e250b7f8358e5852d19fd0008d53bfc3288f76ea7da32ec27132e9c238dea0ce5648fa520b9c3b90d81a4432415c94739ba38f1e864c398ebf513aa42411e3cd29b007bf2e64f3264a51b5166306a1d4cfca4aeea65e8c2ed66550d3265d66c2c99c372d9b477a02d1bb22466088f91f9acfa626fb702e9e168984709af87deb94eb2a81139a90f6b3a5b49e5bfa36d83288c4585045113a1dd41241b49b3acd306bba2cdd9b27469a0a4abf32a86ab40c591d14da20409d8d6c2f401cb0903a070447341827b1be0d601042352ca7323048a3e1bff1e9b37248486ab8884e8e2d33e96a2edbbb87512ad301841c37abde66dc7e93703f21500412426c9a20eabdc754fc81be17a90ad29301d3ecab1a1793d343dac8e7739a1b74a3f6c12bb4a6b6ec83e34013d8a33d0b78135d2271852eb98acaeb930a703fac5e18f227bb3c205b6d542adba0ce48d2874b2258805d37e53aa10df6308f98d57b4072ad5a51c2f1a9ebdd6e4ca19dcefb6aa098127449f82fb27212c27862fa1be2b82b3000620040488d2551a30aca51308bab1818949425c49382b6c3ee01e235e45acff14a2058e929761b34085d34920640b8f61b31740cd2712b074a4a1a254e14c47216731cd8684aab233a5e2a90c04d70615dccc0b8528e26d222cd1a986b488ca907ff18be446aa28cfda4070c30904c18f4556bd2075d8f807166500f4534f08f50ba5aab830f3ce71b363a73097a781041a73a9ef7e1205569b059b74c3f052c56c7e81b98b1ce883ae817d54a36c0829659d4acc65cac34a31cf16af91a718b63f4957234db2d606958233e2f36f21193d216eae7523badd9dd85cf72900be4229939f8ce8125ae7e93dd88a6787a774b5a495a95042c6b22edd12766b5911e3e2d7c2b6819a62a4a9790d77133a978b1c5d0d333436264cffd1002b8bab96fd9088310ff2960d42335170445069b155631a6b1e0edaea8002493529679884addfff4a914aaf4083874078a4814290c721bfab1c9ff58e068210982edb905113ad0dd13b781b12617ad83ac78aa82720e279f44c64ef34f1a89eb9120b828c799980b81ea7011ced7becba108a4a92484375213aecb3e35285d282eb5cfb057ab2003fe5aa903bff1ef12063914cf46549a204147c86c93e37b92b41346c956de235a0b4a0a8a18af5362960441dcca445733a4d36b0e94fc348f5304cfd4f27c525ee55969673b5d08362b738e01101666fd136bc79d98b210982889a70c64e33229d20d92472f92dca245673aef554ea214a559f8a8d1f50a473a1671decf015cd22086168ba8bbbdc44481fc04dd431334ee5508dd814df648b224f9ad2b4931c9c24c6583bc8a39bb42000ce437d4444a770849a9332728854419010c1067369ae21e8bd15f34d58b32ca02c784697aec36c4b3838201ea659a6a413aabde367b6c1e967f6efd43147e68fc29880654580631d47e4aa7d82add32cbba54dff6b14cf5b64684fb55c0b3bc7c30689c680fc38c94303c22de5988691c7374671d32143550deb3a6ef8e321f10aa8032654455c8c000abed30e366ab7749ccfa90acea66fce58d0283b0211a803fa0863494dfcbeed4a51ea05c310c3f4d986440043cd857c1600369232c79815f0686d20f9f3c04e6839170e318d62b9a950efc1207e74b1d722a26792864123217d4c8a55c2da0229edafcbde4950000,0x5abac010d53a832681805000c5c002470060540398a0000b1479dd01a189580029f8000010110c73c4198b331006496a49000ec8a780a00207911a6e0024dc039a00040081c8010c400000000a2a0ac501381ad4280b861b06b4c2f0000002bc76000a121001c8071b40000080d1240480f81f6faa1a4382100eaec85000000c693b0097d600401000194898b7a1803203cb88172223d80220708c7ac8e1b40340a5b08010002047b00012e0004383d01af519302474a56c010300f7219351de84a03400801156020000127d206c078040060000080098083cf490b018dd03192e8d6c340300316c0080298b000008c300040a058001190d0008120140020041800000c431e706c02ad6c060026e80008903600c090e582e11203cf7c1a6d6000d4c6b0b6035f1002050a9c01800006394d900c0040282e9630005540281501c900159df0160000524043222c0547b02a348678a40487dc060026ec27c000062480a91500e0040009d161002000090300020540781000000c0615516c004000061b2dc85bc0d008addaf2e10140591600c0d44940500037e7e40486e03407c1925e00000c2210d01038c2080d00005800828004010000950101086c00000000008909002011e400228c000f180d010038440000600000380001c038890001940306d005014ca00481a00c000050050a200000b8a006000008000e60744e007002034858340ea0107f00c0aa01409800000068ba80d00203079001000015998c40080015500101000d2d14531809cfc8000280540100c03e0043804202e024018005be0b8698bc6c800c000570a80000280500a6f9a0806004008001250020080308d00c01db58003620bc85915002068fd00400a000018003120012a80001000c070000041d80180314c4e8028100000700000703c0000182e0007480080700447c6d8150000040c01454e1c401000002008000010040742d00a00800400000002000088bb00c00c028110060d803000012008008240000080100003a0b86500500c00868001000005811fd00000c038001025740100004600004b0b002608000c601a00000800000cacb00022da0000700600601d07808018000010050000000c01f1b2008008010009ad018000002182d80000a0006d802,0x4500000000000000000b000000c84d1b000000000000000088000000003b0000170000180000000000000000002f4100009aef0000000000000000000000e1000000000000000000002f3e000000001a500000d500000006000000000000000000000000000000e600aa0000000000003d000000000000b70000d70000f60067a58f00000000000000141e00000000970000120000007f00000000006400f100002800000000a6000000000000000000e4000000000006004200000000005d00470000f00000000000006900000a0000000000e2213035000000f80095000000007d000000000000000000000000000033000000003c001f733000007700285b0000000000000000000081c3000000000091000900000000000000000300000000000000dc00004d000000510071001d00000000000000000000b200e80000000017003400000000f40000005ac1000000bda20000000000006300790000000000000000008e0000000000000000008000000000000000000000b10000000000000000c400ab0000000000005b270000000000d65e000031000000000000000070000000000000000000190000000000a900000000000000000000000014000000c2250000000000000000000000da00000000000400000000a40000006f0000000000000000000000000000000000000000000000df001100cc00009300a300006e0013004ead0000009e0000000000000000850000003827000000b60000009800c5008300bfeb6cbc0000590000000000003100000000000061001c00008c0000130000000000f500000000000000000000000000004400000000000000000000000000000000d2000000000000ca00000000d4000026b8000000000000000000000006e0000000580000000d0000000000000000000000000000004b7c003200000000d100000076b500000000000015550000a800006800000000000000008d00000005db000000000000000300000078003a00751a00000000000000c70000000000003e00000000000000002c00ed0020000000001b000046c6000000000000000004000000005900000000af000000eae900000000000007000000000000005400220000000000000053365c00000000000001009f000000000000000000000000000000f900a0847ecf0000000000000000000000000000008b004a00000000000000180000000000000000000049004c00000000e3160000b3060052000000000000000000000000002b00000066000000000700000000002ecb000000000000009b000000dd000000000000fb006a000000007a00002a00000000000000000000000000000000000000000000000000002d000000001700000000000010fa0026000000000000000000000000000000c9620000009000000033000000000000000000ae0048000000000000003f9d0000005a00000000000000000000000000000200b40f00000000000000000000000000000000230000000000000000000000a70000000000000000eef3000000be0000000000000000000000000000000000000000000000000096000000000000000000000000000000000000006500000000000000430000000000000000b90000000000008600000000000008000032009400000000000074bb0000000000f200000000870000000000000000000000000000000000000000e500000000d92900000019000000000000de00000000cd00000000000000000040000000009c00000000000000000000000000000000570000000000b00000000000000000006b00564c0000d30000370000000000720000000058000000000000000000000000000000f700d80000ec0000c00000e70000000000008a000000000c00000000ac000e0000820000ce00ba000000006d000000000000d00000009200000000000000009900000000000000a1000000005f0000000060000000000000000000000000000024000000008200000089000000007b00000024003900000000000000000000160000000000000000001700004f00000000000000000000000000000000,1499⟩
def test (q:Nat):Bool:=ecDir.branches ECWalker q&&ecDir.good toTile DEEP q
lemma checked:allLt 11 1499 test=true:=by decide +kernel
lemma cover_of_table (h :
  ∀ (k:Nat) (h i:Int),ADfa.Ins k h i ->
   Directory.Fits toTile DEEP (AEC.view k h i) (ECWalker.read k h i))
  (k:Nat) (H I:Int) (hh:0<= H/\H+1<2^k) (hi:0<= I/\I+1<2^k)
  (y x:Int) (hc:(window k H I).cross y x=true):(window k H I).Valid:=by
 apply ecDir.sound ECWalker toTile DEEP (by decide) (by decide +kernel)
  (by decide +kernel) _ h k H I hh hi y x hc
 intro q hq
 have hx:=lt_ok (by decide) checked hq
 simpa only [test,Bool.and_eq_true] using hx
end AEC
namespace AEx
open ADfa
def collect (f:Int->Int->Nat):Quad:=(f 0 0,f 0 1,f 1 0,f 1 1)
def moveSlot (q:Quad) (w a b u v:Int):Nat:=
 let y:= -w*(b+u)
 let x:=a-v
 let t:=if y/2=0 then (if x/2=0 then q.1 else q.2.1) else
  (if x/2=0 then q.2.2.1 else q.2.2.2)
 tiles.next t (y%2) (x%2)
def compress (p:Nat) (q:Q) (t:Tag) (u:Quad):Option Chan:=
 if t.t=false/\9<= t.g then none else some (p,q,some (t,u))
def chanStep (z:Option Chan) (a b:Int):Option Chan:=
 match z with
 | none => none
 | some (p,q,x) =>
  let p':=tiles.next p a b
  let q':=seed.next q a b
  if a=1/\marked q b=true then some (p',q',some (openTag b,(0,0,0,0)))
  else match x with
  | none => some (p',q',none)
  | some (t,u) =>
   if (t.grow a b).valid then
    compress p' q' (t.grow a b) (collect (moveSlot u t.side a b))
   else some (p',q',none)
local instance:DecidableEq Quad:=inferInstanceAs (DecidableEq (Nat × Nat × Nat × Nat))
local instance:DecidableEq Chan:=inferInstanceAs (DecidableEq (Nat × Q × Option (Tag × Quad)))
def chanCheck (z:Nat):Bool:=
 Pck.pairs fun a b =>
  let z':=move z a b
  decide (z'<768/\decodeChan z'=chanStep (decodeChan z) a b)
lemma chan_checked:Pck.allLt 10 768 chanCheck=true:=by decide +kernel
lemma chan_step {z:Nat} {a b:Int} (hz:z<768) (ha:Bit a) (hb:Bit b):
  ECWalker.next z a b<768 /\
  decodeChan (ECWalker.next z a b)=chanStep (decodeChan z) a b:=by
 have h:=Pck.pair_ok (Pck.lt_ok (by decide) chan_checked hz) ha hb
 have hh:move z a.toNat b.toNat<768/\decodeChan (move z a.toNat b.toNat) =
   chanStep (decodeChan z) a.toNat b.toNat:=of_decide_eq_true h
 unfold Bit at ha hb
 rw [show (a.toNat:Int)=a by omega,show (b.toNat:Int)=b by omega] at hh
 exact hh
end AEx
namespace AEx
open ADfa
def childSlot (r:Rg) (h i u v:Int):Nat:=
 tiles.read r.k (r.ch i-(r.tag h i).side*u) (r.ci h-v)
def slots (r:Rg) (h i:Int):=collect (childSlot r h i)
lemma slot_step (r:Rg) (h i:Int) {a b u v:Int}
  (ha:Bit a) (hb:Bit b) (hu:Bit u) (hv:Bit v):
  childSlot r.grow (2*h+a) (2*i+b) u v =
   moveSlot (slots r h i) (r.tag h i).side a b u v:=by
 let w:=(r.tag h i).side
 let y:= -w*(b+u)
 let x:=a-v
 have hw:w=-1\/w=1:=by simp only [w,Rg.tag];split<;>simp
 have hs:(r.grow.tag (2*h+a) (2*i+b)).side=w:=by
  have ht:2*i+b< r.grow.x↔i< r.x:=by
   simp only [Rg.grow];unfold Bit at hb;omega
  simp only [w,Rg.tag,ht]
 have hy:r.grow.ch (2*i+b)-(r.grow.tag (2*h+a) (2*i+b)).side*u =
   2*r.ch i+y:=by
  rw [hs]
  simp only [Rg.ch,Rg.grow_p,r.grow_gap i hb,y,w,Rg.tag]
  split<;>simp<;>omega
 have hx:r.grow.ci (2*h+a)-v=2*r.ci h+x:=by
  rw [Rg.grow_ci];unfold x;omega
 have hu':y/2=0\/y/2= -w:=by
  unfold y;unfold Bit at hb hu
  rcases hw with e|e<;>rw [e]<;>omega
 have hv':x/2=0\/x/2= -1:=by
  unfold Bit at ha hv;unfold x;omega
 unfold childSlot
 rw [hy,hx]
 change tiles.read (r.k+1) _ _=_
 rw [Dfa137.read_add]
 simp only [moveSlot,slots,collect,childSlot]
 change tiles.next _ (y%2) (x%2) =
  tiles.next (if y/2=0 then
   (if x/2=0 then _ else _) else (if x/2=0 then _ else _)) (y%2) (x%2)
 apply congrArg (fun z => tiles.next z (y%2) (x%2))
 by_cases e:y/2=0
 · rw [if_pos e,e]
   by_cases f:x/2=0
   · rw [if_pos f,f];simp
   · rw [if_neg f,hv'.resolve_left f];simp [Int.sub_eq_add_neg]
 · rw [if_neg e,hu'.resolve_left e]
   by_cases f:x/2=0
   · rw [if_pos f,f];simp [w,Int.sub_eq_add_neg]
   · rw [if_neg f,hv'.resolve_left f];simp [w,Int.sub_eq_add_neg]
lemma slots_step (r:Rg) (h i:Int) {a b:Int} (ha:Bit a) (hb:Bit b):
  slots r.grow (2*h+a) (2*i+b) =
  collect (moveSlot (slots r h i) (r.tag h i).side a b):=by
 have h0:Bit 0:=by unfold Bit;decide
 have h1:Bit 1:=by unfold Bit;decide
 unfold slots collect
 rw [slot_step r h i ha hb h0 h0,slot_step r h i ha hb h0 h1,
   slot_step r h i ha hb h1 h0,slot_step r h i ha hb h1 h1]
 rfl
def concrete (k:Nat) (h i:Int):Option Chan:=
 let p:=tiles.read k h i
 let q:=seed.read k h i
 match actual k h i with
 | none => some (p,q,none)
 | some r => compress p q (r.tag h i) (slots r h i)
lemma concrete_step (k:Nat) (h i:Int) {a b:Int} (ha:Bit a) (hb:Bit b)
  (hi:Ins (k+1) (2*h+a) (2*i+b)):
  concrete (k+1) (2*h+a) (2*i+b)=chanStep (concrete k h i) a b:=by
 have ha':(2*h+a)/2=h/\(2*h+a)%2=a:=by unfold Bit at ha;omega
 have hb':(2*i+b)/2=i/\(2*i+b)%2=b:=by unfold Bit at hb;omega
 simp only [concrete,actual,if_pos hi,Dfa137.read,ha'.1,hb'.1,ha'.2,hb'.2,mark]
 cases hx:actual k h i with
 | none =>
  simp only [chanStep,Option.bind]
  by_cases he:a=1/\marked (seed.read k h i) b=true
  · simp only [if_pos he]
    rw [he.1,Rg.fresh_tag _ _ hb]
    simp only [compress,openTag,Bool.true_eq_false,false_and,if_false]
    rfl
  · simp only [if_neg he]
 | some r =>
  have hy:=live_closed (actual_live hx) b
  have ht:=r.tag_grow h i (actual_active hx).2.1 ha hb
  have hu:=slots_step r h i ha hb
  simp only [hy,Bool.false_eq_true,and_false,if_false,Option.bind,advance]
  by_cases hd:(r.tag h i).t=false/\9<= (r.tag h i).g
  · have hd':((r.tag h i).grow a b).t=false/\9<= ((r.tag h i).grow a b).g:=by
     simp only [Tag.grow,hd.1,Bool.false_and,true_and]
     unfold Bit at ha hb;split<;>omega
    have hv:((r.tag h i).grow a b).valid:=by unfold Tag.valid;split<;>omega
    rw [if_pos hv]
    rw [ht] at hd'
    simp only [compress,if_pos hd,if_pos hd',chanStep]
  · rw [compress,if_neg hd]
    simp only [chanStep,hy,Bool.false_eq_true,and_false,if_false]
    by_cases hv:((r.tag h i).grow a b).valid
    · simp only [if_pos hv]
      rw [ht,hu]
    · simp only [if_neg hv]
lemma chan_read (k:Nat) (h i:Int) (hi:Ins k h i):
  ECWalker.read k h i<768/\decodeChan (ECWalker.read k h i)=concrete k h i:=by
 induction k generalizing h i with
 | zero =>
  simp only [Dfa137.read,concrete,actual]
  exact ⟨by decide,rfl⟩
 | succ k ih =>
  obtain ⟨hz,he⟩:=ih _ _ ((splitInside _ _ _).mp hi)
  have ht:=chan_step hz (bit2 h) (bit2 i)
  rw [he] at ht
  have hh:2*(h/2)+h%2=h:=by omega
  have hi':2*(i/2)+i%2=i:=by omega
  have hc:=concrete_step k (h/2) (i/2) (bit2 h) (bit2 i) (by rwa [hh,hi'])
  rw [hh,hi'] at hc
  rw [← hc] at ht
  rw [Dfa137.read];exact ht
lemma chanTile_eq (r:Rg) (h i:Int) (p:Nat) (q:Q):
  chanTile (some (p,q,some (r.tag h i,slots r h i))) =
   if 5<= r.depth h i then AEC.fromRegion r h i else .E (tile p):=by
 have hd:5<= min 16 (r.depth h i)↔5<= r.depth h i:=by omega
 have hm:-2<= Tag.clip (i-r.x)/\Tag.clip (i-r.x)<=1 ↔
   -2<= i-r.x/\i-r.x<=1:=by unfold Tag.clip;omega
 simp only [chanTile,Rg.tag_depth,hd,show min 7 (min 16 (r.depth h i)) =
  min 7 (r.depth h i) by omega]
 simp only [slots,collect,childSlot,Rg.tag,hm,AEC.fromRegion,block,
  Int.mul_one,Int.mul_zero,Int.sub_zero,decide_eq_true_eq]
 by_cases e:r.ci h=0
 · simp only [if_pos e]
 · simp only [if_neg e]
lemma ECWalker_view (k:Nat) (H I:Int) (hin:Ins k H I):
  let z:=ECWalker.read k H I
  AEC.view k H I=toTile z\/(z=DEEP/\(AEC.view k H I).kind≠1):=by
 dsimp only
 have hs:=(chan_read k H I hin).2
 cases he:actual k H I with
 | none =>
  left
  simp only [toTile,hs,concrete,he,AEC.view,coreR]
  rfl
 | some r =>
  simp only [concrete,he,compress] at hs
  split at hs
  · rename_i hd
    right
    have hc:r.core H I:=by
     simp only [Rg.tag] at hd
     unfold Rg.core Rg.depth;omega
    have hr:=core_iff.mpr ⟨he,hc⟩
    constructor
    · by_cases dz:ECWalker.read k H I=DEEP
      · exact dz
      · rw [decodeChan,if_neg dz] at hs;contradiction
    · rw [AEC.view,hr]
      simp only [AEC.fromRegion]
      split<;>simp [AEC.Tile.kind]
  · left
    rw [toTile,hs,chanTile_eq]
    by_cases hc:5<= r.depth H I
    · rw [AEC.view,core_iff.mpr ⟨he,hc⟩,if_pos hc]
    · simp [AEC.view,coreR,he,hc,block,Option.filter]
end AEx
namespace AEC
lemma cover (k:Nat) (H I:Int) (h:0<= H/\H+1<2^k) (i:0<= I/\I+1<2^k)
  (y x:Int) (_hy:1<= y/\y<=30) (_hx:2<= x/\x<=31)
  (hc:(window k H I).cross y x=true):(window k H I).Valid:=
 cover_of_table AEx.ECWalker_view k H I h i y x hc
end AEC
namespace ABr
open ABit ACmp
def spool (q b:Nat):Nat->(Nat × Nat) × Nat:=
 Nat.rec (motive:=fun _ => (Nat × Nat) × Nat)
  (trajectory (mask q) (drive q) b,0)
  (fun j prev =>
   let nxt:=advance (mask q) prev.1.1 prev.1.2 0 ^^^ drive q (b+j)
   ((prev.1.2,nxt),((nxt%(1 <<<324)) <<< (j*325))+prev.2))
lemma stack_append (f:Nat->Nat) (b m:Nat):
  stack f b (m+1)=((f (b+m)%(1 <<<324)) <<< (m*325))+stack f b m:=by
 induction m generalizing b with
 | zero => simp [stack]
 | succ m ih =>
  rw [stack,ih,stack,show b+1+m=b+(m+1) by omega,
   Nat.shiftLeft_eq (_+_) 325,Nat.add_mul,← Nat.shiftLeft_eq,← Nat.shiftLeft_eq,
   ← Nat.shiftLeft_add,Nat.succ_mul,Nat.add_assoc]
lemma spool_spec (q b n:Nat):
  spool q b n=(trajectory (mask q) (drive q) (b+n),stack (state q) b n):=by
 induction n with
 | zero => rfl
 | succ n ih =>
  let p:=spool q b n
  let z:=advance (mask q) p.1.1 p.1.2 0 ^^^ drive q (b+n)
  change ((p.1.2,z),((z%(1 <<<324)) <<< (n*325))+p.2)=_
  dsimp only [z,p]
  rw [ih,stack_append]
  rfl
def fastGather (q k:Nat):Nat->Nat->Nat
 | _,0 =>0
 | b,m+1 =>
  let word:=(spool q b 256).2
  let line:=((word >>> k) &&& reps 325 256)%lowMask 324
  (fastGather q k (b+256) m <<<256)+line
lemma fastGather_eq (q k b m:Nat):
  fastGather q k b m=gather (state q) k b m:=by
 induction m generalizing b with
 | zero => rfl
 | succ m ih =>
  rw [fastGather,gather,ih,spool_spec]
  rfl
def fastSrc (q k:Nat):=fastGather q k 0 ((cut q+per q)/256+1)
lemma fastSrc_eq:fastSrc=esource:=by
 funext q k
 exact fastGather_eq q k _ _
end ABr
namespace ABr
open Front137 ABit
def wallJoin (a:Wave) (n:Nat) (b:Wave):Wave:=
 ⟨n+b.cut,b.period,(b.data <<< n)+a.word n%(1 <<< n)⟩
lemma wallJoin_bit (a:Wave) (n:Nat) (b:Wave) (ha:0< a.period) (t:Nat):
  (wallJoin a n b).bit t=if t< n then a.bit t else b.bit (t-n):=by
 simp only [Wave.bit,wallJoin,Nat.shiftLeft_eq,Nat.one_mul]
 rw [Nat.mul_comm _ (2^n),Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
 by_cases h:t< n
 · rw [if_pos (show t< n+b.cut by omega),if_pos h,if_pos h,
    Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and]
   exact a.word_bit ha n t h
 · rw [if_neg h]
   have he:(if t< n+b.cut then t else n+b.cut+(t-(n+b.cut))%b.period) =
     n+(if t-n< b.cut then t-n else b.cut+(t-n-b.cut)%b.period):=by
    rw [show t-(n+b.cut)=t-n-b.cut by omega]
    split<;>split<;>omega
   rw [he,if_neg (by omega),Nat.add_sub_cancel_left]
def wallPhase (p:Int):Wave:=⟨0,2,if p%2=0 then 1 else 2⟩
lemma wallPhase_bit (p:Int) (t:Nat):(wallPhase p).bit t=B (t+p):=by
 simp only [wallPhase,Wave.bit,Nat.not_lt_zero,if_false,Nat.sub_zero,Nat.zero_add]
 have h:t%2=0\/t%2=1:=by omega
 unfold B
 rcases h with h|h<;>rw [h]<;>split
 · rw [decide_eq_true (by omega)];rfl
 · rw [decide_eq_false (by omega)];rfl
 · rw [decide_eq_false (by omega)];rfl
 · rw [decide_eq_true (by omega)];rfl
def wallConst (b:Bool):Wave:=⟨0,1,b.toNat⟩
lemma wallConst_bit (b:Bool) (t:Nat):(wallConst b).bit t=b:=by
 simp only [wallConst,Wave.bit,Nat.not_lt_zero,if_false,Nat.sub_zero,Nat.zero_add,Nat.mod_one]
 cases b<;>rfl
def wallLow (i d:Int):Wave:=
 let u:=small i
 ⟨46-(2*u).toNat,6,Pdata >>> (52*Pindex u.natAbs (u-d).natAbs+(2*u).toNat)⟩
lemma wallLow_bit (i d:Int) (hi:0<= i) (t:Nat):
  (wallLow i d).bit t=low P t i d:=by
 have hm:0<= small i/\small i<=15:=by unfold small;split<;>omega
 unfold wallLow
 simp only [Wave.bit,Nat.testBit_shiftRight,low,
  if_neg (show ¬(t:Int)<0 by omega),P,Ptime]
 congr 1
 by_cases ht:t<46-(2*small i).toNat
 · rw [if_pos ht,if_pos (by omega)]
   omega
 · rw [if_neg ht,if_neg (by omega)]
   omega
def wallCap (h i:Int) (k:Nat):Wave:=
 ⟨29-k,6,Qdata >>> (35*(8*i + -h+6).toNat+k)⟩
lemma wallCap_bit (h i:Int) (k:Nat) (hk:k<=2) (t:Nat):
  (wallCap h i k).bit t=Q ((t:Int)+k-2) i (-h):=by
 unfold wallCap
 simp only [Wave.bit,Nat.testBit_shiftRight,Q,Qtime]
 congr 1
 by_cases ht:t<29-k
 · rw [if_pos ht,if_pos (by omega)]
   omega
 · rw [if_neg ht,if_neg (by omega)]
   omega
lemma Q_before (s i j:Int) (hs:s <= -2):Q s i j=Q (-2) i j:=by
 unfold Q Qtime
 rw [if_pos (by omega),if_pos (by decide),show (s+2).toNat=(-2+2:Int).toNat by omega]
def wallGood:SigE->Bool
 | .point .. => false
 | .low i _ lag => decide (0<= i/\0<= lag)
 | .bg _ => true
 | .right lag _ => decide (0<= lag)
 | .cap _ _ lag => decide (1<= lag)
def wall:SigE->Wave
 | .point .. => wallPhase 0
 | .low i d lag => wallJoin (wallPhase (-lag)) lag.toNat (wallLow i d)
 | .bg phase => wallPhase phase
 | .right lag phase => wallJoin (wallPhase 0) lag.toNat (wallPhase (lag+phase))
 | .cap h i lag => wallJoin (wallConst (Q (-2) i (-h))) (lag-2).toNat
                   (wallCap h i (2-lag).toNat)
lemma wall_get (s:SigE) (ok:wallGood s=true) (t:Nat):
  (wall s).bit t=s.get t:=by
 cases s with
 | point => contradiction
 | bg phase => exact wallPhase_bit phase t
 | low i d lag =>
  simp only [wallGood,decide_eq_true_eq] at ok
  simp only [wall,SigE.get]
  rw [wallJoin_bit _ _ _ (by exact Nat.zero_lt_succ 1)]
  split
  · rw [wallPhase_bit,low,if_pos (by omega)]
    exact B_same (by omega)
  · rw [wallLow_bit i d ok.1,show (↑(t-lag.toNat:Nat):Int)=t-lag by omega]
 | right lag phase =>
  simp only [wallGood,decide_eq_true_eq] at ok
  simp only [wall,SigE.get]
  rw [wallJoin_bit _ _ _ (by decide)]
  split
  · rw [wallPhase_bit,if_pos (by omega),Int.add_zero]
  · rw [wallPhase_bit,if_neg (by omega)]
    exact B_same (by omega)
 | cap h i lag =>
  simp only [wallGood,decide_eq_true_eq] at ok
  simp only [wall,SigE.get]
  rw [wallJoin_bit _ _ _ (by exact Nat.zero_lt_one)]
  split
  · rw [wallConst_bit,Q_before (t-lag) _ _ (by omega)]
  · rw [wallCap_bit _ _ _ (by omega)]
    congr 1
    omega
lemma wall_before (s:SigE) (ok:wallGood s=true) (t:Int) (ht:t<0):
  s.get (t-2)=s.get t:=by
 cases s with
 | point => contradiction
 | bg phase => exact B_same (s:=t-2+phase) (z:=t+phase) (by omega)
 | low i d lag =>
  simp only [wallGood,decide_eq_true_eq] at ok
  simp only [SigE.get,low,if_pos (show t-2-lag<0 by omega),if_pos (show t-lag<0 by omega)]
  exact B_same (by omega)
 | right lag phase =>
  simp only [wallGood,decide_eq_true_eq] at ok
  simp only [SigE.get,if_pos (show t-2< lag by omega),if_pos (show t< lag by omega)]
  exact B_same (by omega)
 | cap h i lag =>
  simp only [wallGood,decide_eq_true_eq] at ok
  simp only [SigE.get,Q_before (t-2-lag) _ _ (by omega),Q_before (t-lag) _ _ (by omega)]
lemma wall_pos (s:SigE):0< (wall s).period:=by
 cases s<;>first | exact Nat.zero_lt_succ 1 | exact Nat.zero_lt_succ 5
def crop (w:Wave) (n:Nat):Wave:=
 if n=0 then w else
 ⟨w.cut-n,w.period,w.word (n+(w.cut-n)+w.period) >>> n⟩
lemma crop_bit (w:Wave) (n t:Nat) (hp:0< w.period):
  (crop w n).bit t=w.bit (t+n):=by
 by_cases hn:n=0
 · subst n
   rfl
 refine of_period (H:=w.cut-n) hp (fun u => (crop w n).bit u=w.bit (u+n)) ?_ ?_ t
 · intro u hu
   have hi:(if u< w.cut-n then u else w.cut-n+(u-(w.cut-n))%w.period)=u:=by
    split
    · rfl
    · rw [Nat.mod_eq_of_lt (show u-(w.cut-n)< w.period by omega)]
      omega
   rw [crop,if_neg hn,Wave.bit]
   simp only [Nat.testBit_shiftRight,hi]
   rw [Wave.word_bit w hp _ _ (by omega),Nat.add_comm n u]
 · intro u hu he
   have h1:(crop w n).cut<= u:=by rw [crop,if_neg hn];exact hu
   have h2:(crop w n).period ∣ w.period:=by simpa only [crop,if_neg hn] using Nat.dvd_refl w.period
   rw [Wave.periodic _ h1 h2,he,show u+w.period+n=u+n+w.period by omega,
    w.periodic (show w.cut<= u+n by omega) (Nat.dvd_refl _)]
end ABr
namespace ABr
open ABit
def keyNat {α:Type} (n:Nat) (f:Nat->α):=match n*1 with
 | 0 => f 0
 | m+1 => f (m+1)
lemma keyNat_eq {α:Type} (n:Nat) (f:Nat->α):keyNat n f=f n:=by
 unfold keyNat
 rw [Nat.mul_one]
 cases n<;>rfl
def sigOk:SigE->Bool
 | .point id r c lag => keyNat id fun j => ptOK j r c lag
 | w => wallGood w
def quickWave (id:Nat) (r c lag:Int):Wave:=
 let q:=ACmp.record id
 ⟨lag.toNat+ACmp.cut q,ACmp.per q,
  (keyNat (18*r.toNat+c.toNat) (fastSrc q) <<< lag.toNat)+preword lag.toNat⟩
def signalWave:SigE->Wave
 | .point id r c lag => keyNat id fun j => quickWave j r c lag
 | w => wall w
lemma sigB (s:SigE) (hs:sigOk s=true) (t:Int) (ht:t<0):
  s.get (t-2)=s.get t:=by
 cases s with
 | point id r c lag =>
  simp only [sigOk,keyNat_eq,ptOK,Bool.and_eq_true,decide_eq_true_eq] at hs
  simp only [SigE.get,ACmp.point,if_pos (show t-2-lag<0 by omega),
   if_pos (show t-lag<0 by omega)]
  exact Front137.B_same (s:=t-2-lag) (z:=t-lag) (by omega)
 | low i d lag => exact wall_before (.low i d lag) hs _ ht
 | bg p => exact wall_before (.bg p) hs _ ht
 | right l p => exact wall_before (.right l p) hs _ ht
 | cap h i l => exact wall_before (.cap h i l) hs _ ht
lemma signalBit (s:SigE) (hs:sigOk s=true) (t:Nat):
  (signalWave s).bit t=s.get t:=by
 cases s with
 | point id r c lag =>
  simp only [sigOk,signalWave,keyNat_eq,quickWave,fastSrc_eq] at hs ⊢
  change (eWave id r c lag).bit t=_
  exact eWave_get id r c lag hs t
 | low i d lag => exact wall_get (.low i d lag) hs t
 | bg p => exact wall_get (.bg p) hs t
 | right l p => exact wall_get (.right l p) hs t
 | cap h i l => exact wall_get (.cap h i l) hs t
lemma signalPos (s:SigE) (hs:sigOk s=true):0< (signalWave s).period:=by
 cases s with
 | point id r c lag =>
  simp only [sigOk,keyNat_eq,ptOK,Bool.and_eq_true,decide_eq_true_eq] at hs
  simp only [signalWave,keyNat_eq]
  exact hs.2.1
 | low i d lag => exact wall_pos (.low i d lag)
 | bg p => exact wall_pos (.bg p)
 | right l p => exact wall_pos (.right l p)
 | cap h i l => exact wall_pos (.cap h i l)
def eStep (s:Int->Int->SigE) (t:Int):Bool:=
 (s 0 0).get (t+2) == rule ((s (-1) (-1)).get t) ((s (-1) 0).get t) ((s (-1) 1).get t) ((s 0 (-1)).get t) ((s 0 0).get t) ((s 0 1).get t) ((s 1 (-1)).get t) ((s 1 0).get t) ((s 1 1).get t) ((s 0 0).get (t+1))
lemma eStep_true (s:Int->Int->SigE) (t:Int):
  eStep s t=true↔EStencil s t:=by
 rw [eStep,beq_iff_eq]
 rfl
def eNine (s:Int->Int->SigE):Bool:=
 sigOk (s (-1) (-1))&&sigOk (s (-1) 0)&&sigOk (s (-1) 1)&&sigOk (s 0 (-1))&&sigOk (s 0 0)&&sigOk (s 0 1)&&sigOk (s 1 (-1))&&sigOk (s 1 0)&&sigOk (s 1 1)
lemma eEarly {s:Int->Int->SigE} (good:eNine s=true)
  (early:(eStep s (-4)&&eStep s (-3)&&eStep s (-2)&&eStep s (-1))=true)
  (t:Int) (ht:t<0):EStencil s t:=by
 simp only [eNine,Bool.and_eq_true] at good
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩:=good
 simp only [Bool.and_eq_true] at early
 suffices h:∀ n:Nat,EStencil s (-(n:Int)-1) by
  simpa only [show -(↑(-t-1).toNat:Int)-1=t by omega] using h (-t-1).toNat
 intro n
 induction n using Nat.strongRecOn with
 | ind n ih =>
  by_cases h:n<4
  · rw [← eStep_true]
    rcases (show n=0\/n=1\/n=2\/n=3 by omega) with rfl|rfl|rfl|rfl
    · exact early.2
    · exact early.1.2
    · exact early.1.1.2
    · exact early.1.1.1
  · let u:Int:= -(↑(n-2:Nat):Int)-1
    have prev:EStencil s u:=ih (n-2) (by omega)
    have hu:u < -2:=by unfold u;omega
    rw [show -(n:Int)-1=u-2 by unfold u;omega,← eStep_true,eStep,
     show u-2+2=u+2-2 by omega,show u-2+1=u+1-2 by omega,
     sigB _ he (u+2) (by omega),sigB _ he (u+1) (by omega),
     sigB (s (-1) (-1)) ha u (by omega),
     sigB (s (-1) 0) hb u (by omega),
     sigB (s (-1) 1) hc u (by omega),
     sigB (s 0 (-1)) hd u (by omega),
     sigB (s 0 0) he u (by omega),
     sigB (s 0 1) hf u (by omega),
     sigB (s 1 (-1)) hg u (by omega),
     sigB (s 1 0) hh u (by omega),
     sigB (s 1 1) hi u (by omega)]
    exact (eStep_true _ _).mpr prev
def alignWave (h0:Bool) (s:SigE):Wave:=
 if h0 then crop (signalWave s) 34 else signalWave s
lemma aligned (h0:Bool) (s:SigE) (hs:sigOk s=true) (t:Nat):
  (alignWave h0 s).bit t=s.get ((t:Int)+if h0 then 34 else 0):=by
 cases h0
 · exact signalBit s hs t
 · simp only [alignWave,↓reduceIte,crop_bit _ _ _ (signalPos s hs),signalBit s hs,
    Int.natCast_add]
   rfl
def checkAligned (a b c d e f g h i:Wave):Bool:=
 let H:=(max (max (max (max (max (max (max (max a.cut b.cut) c.cut) d.cut) e.cut) f.cut) g.cut) h.cut) i.cut)
 let L:=(Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm a.period b.period) c.period) d.period) e.period) f.period) g.period) h.period) i.period)
 checkWaves H L a b c d e f g h i
def checkPoint (h0:Bool) (s:Int->Int->SigE):Bool:=
 eNine s&&(h0||(eStep s (-4)&&eStep s (-3)&&eStep s (-2)&&eStep s (-1))) &&
 checkAligned (alignWave h0 (s (-1) (-1)))
  (alignWave h0 (s (-1) 0))
  (alignWave h0 (s (-1) 1))
  (alignWave h0 (s 0 (-1)))
  (alignWave h0 (s 0 0))
  (alignWave h0 (s 0 1))
  (alignWave h0 (s 1 (-1)))
  (alignWave h0 (s 1 0))
  (alignWave h0 (s 1 1))
lemma checkPoint_ok (h0:Bool) (s:Int->Int->SigE)
  (ok:checkPoint h0 s=true) (t:Int) (ht:h0=true->34<= t):EStencil s t:=by
 rw [checkPoint,Bool.and_eq_true,Bool.and_eq_true] at ok
 by_cases h:t<0
 · have hf:h0=false:=by
    cases h0
    · rfl
    · have:=ht rfl;omega
   rw [hf,Bool.false_or] at ok
   exact eEarly ok.1.1 ok.1.2 _ h
 let n:=(t-if h0 then 34 else 0).toNat
 have hn:(n:Int)+(if h0 then 34 else 0)=t:=by
  cases h0
  · simp [n,Int.toNat_of_nonneg (show 0<= t by omega)]
  · have hl:=ht rfl
    simp [n,Int.toNat_of_nonneg (show 0<= t-34 by omega)]
 have good:=ok.1.1
 simp only [eNine,Bool.and_eq_true] at good
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,hi⟩:=good
 have eq:=checkWaves_sound ok.2 n
 rw [aligned h0 (s (-1) (-1)) ha n,
   aligned h0 (s (-1) 0) hb n,
   aligned h0 (s (-1) 1) hc n,
   aligned h0 (s 0 (-1)) hd n,
   aligned h0 (s 0 0) he (n+2),
   aligned h0 (s 0 1) hf n,
   aligned h0 (s 1 (-1)) hg n,
   aligned h0 (s 1 0) hh n,
   aligned h0 (s 1 1) hi n,
   aligned h0 (s 0 0) he n,aligned h0 (s 0 0) he (n+1),
   show (↑(n+2:Nat):Int)+(if h0 then 34 else 0)=t+2 by omega,
   show (↑(n+1:Nat):Int)+(if h0 then 34 else 0)=t+1 by omega,hn] at eq
 exact eq
end ABr
namespace AEC
open ABr ADfa.Pck
def Sq.check (s:Sq) (y x:Int):Bool:=
 !s.cross y x||checkPoint false (fun r c => s.sig y (y+r) (x+c))
def Sq.accept (s:Sq):Bool:=
 allLt 5 30 fun j =>
  s.check 15 (j+2)&&s.check 16 (j+2) &&
  s.check (j+1) 16&&s.check (j+1) 17
lemma Sq.cross_edge {s:Sq} {y x:Int} (hc:s.cross y x=true):
  y=15\/y=16\/x=16\/x=17:=by
 apply Classical.byContradiction
 intro h
 have hc':∀ z:Tile,(z.kind ||| z.kind ||| z.kind ||| z.kind == 3)=false:=by
  intro z;cases z<;>simp only [Tile.kind]<;>decide
 have eq:∀ a b:Int,(a=-1\/a=1)->(b=-1\/b=1) ->
   s.get (y+a) (x+b)=s.get y x:=by
  intro a b ha hb
  simp only [get,show y+a<16↔y<16 by omega,
   show x+b<=16↔x<=16 by omega]
 rw [cross,show y-1=y+ -1 by omega,show x-1=x+ -1 by omega,
  eq _ _ (.inl rfl) (.inl rfl),eq _ _ (.inl rfl) (.inr rfl),
  eq _ _ (.inr rfl) (.inl rfl),eq _ _ (.inr rfl) (.inr rfl),hc'] at hc
 contradiction
lemma Sq.valid_of_accept {s:Sq} (ha:s.accept=true)
  (y x:Int) (hy:1<= y/\y<=30) (hx:2<= x/\x<=31)
  (hc:s.cross y x=true) (t:Int):
  EStencil (fun r c => s.sig y (y+r) (x+c)) t:=by
 have h₁:=lt_ok (by decide:30<=2^5) ha (show (x-2).toNat<30 by omega)
 have h₂:=lt_ok (by decide:30<=2^5) ha (show (y-1).toNat<30 by omega)
 simp only [Bool.and_eq_true,show (↑(x-2).toNat:Int)+2=x by omega] at h₁
 simp only [Bool.and_eq_true,show (↑(y-1).toNat:Int)+1=y by omega] at h₂
 have h:s.check y x=true:=by
  rcases cross_edge hc with rfl|rfl|rfl|rfl
  · exact h₁.1.1.1
  · exact h₁.1.1.2
  · exact h₂.1.2
  · exact h₂.2
 rw [check,hc,Bool.not_true,Bool.false_or] at h
 exact checkPoint_ok false _ h t (by simp)
def checkAccept (i:Nat):Bool:=
 let s:=code i
 s.top||s.accept
def pass (n len:Nat):Bool:=allLt 8 len (fun j => checkAccept (n+j))
lemma pass_apply {n len i:Nat} (hp:pass n len=true)
  (hsize:len<=256) (hi:n<= i/\i< n+len):checkAccept i=true:=by
 have h:=lt_ok (show len<=2^8 from hsize) hp (show i-n< len by omega)
 simpa only [show n+(i-n)=i by omega] using h
def Checked:Prop:= ∀ i:Nat,i<252->checkAccept i=true
lemma Sq.valid_of_checked (ok:Checked) (s:Sq) (hs:s.Valid) (y x:Int)
  (hy:1<= y/\y<=30) (hx:2<= x/\x<=31) (hc:s.cross y x=true)
  (hn:s.top=false) (t:Int):EStencil (fun r c => s.sig y (y+r) (x+c)) t:=by
 obtain ⟨i,rfl⟩:=hs
 have acc:=ok i.val i.isLt
 simp only [checkAccept,hn,Bool.false_or] at acc
 exact valid_of_accept acc y x hy hx hc t
end AEC
namespace AEC
lemma stripe0:pass 0 12=true:=by decide +kernel
end AEC
namespace AEC
lemma stripe12:pass 12 10=true:=by decide +kernel
end AEC
namespace AEC
lemma stripe22:pass 22 17=true:=by decide +kernel
end AEC
namespace AEC
lemma stripe39:pass 39 8=true:=by decide +kernel
end AEC
namespace AEC
lemma stripe47:pass 47 28=true:=by decide +kernel
end AEC
namespace AEC
lemma stripe75:pass 75 177=true:=by decide +kernel
end AEC
namespace AEC
open ABr
lemma verifiedFinite:Checked:=by
 intro i hi
 by_cases h0:i<12
 · exact pass_apply stripe0 (by decide) (by omega)
 by_cases h12:i<22
 · exact pass_apply stripe12 (by decide) (by omega)
 by_cases h22:i<39
 · exact pass_apply stripe22 (by decide) (by omega)
 by_cases h39:i<47
 · exact pass_apply stripe39 (by decide) (by omega)
 by_cases h47:i<75
 · exact pass_apply stripe47 (by decide) (by omega)
 exact pass_apply stripe75 (by decide) (by omega)
lemma Sq.valid (s:Sq) (hs:s.Valid) (y x:Int)
  (hy:1<= y/\y<=30) (hx:2<= x/\x<=31) (hc:s.cross y x=true)
  (hn:s.top=false) (t:Int):EStencil (fun r c => s.sig y (y+r) (x+c)) t:=
 valid_of_checked verifiedFinite s hs y x hy hx hc hn t
end AEC
namespace AEC
open Front137 ACmp ABit ABr ACtr.WallProof
lemma testWall {z:Tile} (h:z.test true true=true):
  ∃ j,z=.E j/\ADfa.delay j=0/\good (record j)=true:=by
 cases z with
 | E j =>
  simp [Tile.test] at h
  exact ⟨j,rfl,h.1,wallGoodId h.2⟩
 | C => simp [Tile.test] at h
 | M => simp [Tile.test] at h
def Sq.roof (s:Sq) (t r c:Int):Bool:=
 (s.sig 15 r c).get t
lemma Sq.roof_eq {s:Sq} (hs:s.Valid) (ht:s.top=true)
  (t r c:Int) (hr:14<= r/\r<16):
  ∃ j,good (record j)=true/\s.roof t r c=point j t r (1+(c-1)%16):=by
 have h:=cert hs
 simp only [test,ht,Bool.and_eq_true] at h
 have hz:(s.get r c).test true true=true:=by
  rw [get,if_pos hr.2]
  split
  · exact h.1.1.1.1
  · exact h.1.1.1.2
 obtain ⟨j,hj,h0,hq⟩:=testWall hz
 refine ⟨j,hq,?_⟩
 simp only [roof,sig,ht,hj,show ¬ r>=16 by omega,Bool.true_and,
  decide_true,decide_false,Bool.false_eq_true,↓reduceIte,
  Tile.signal,Tile.depth,h0,show r/16=0 by omega,show r%16=r by omega,
  show (c-1)%16+1=1+(c-1)%16 by omega,SigE.get]
 <;> simp
lemma Sq.upper {s:Sq} (hs:s.Valid) (ht:s.top=true) (x:Int)
  (hx:2<= x/\x<=31) (hc:s.cross 15 x=true) (t:Int):
  ABr.EStencil (fun r c => s.sig 15 (15+r) (x+c)) t:=by
 clear hx hc
 have h14 (u:Int) (_:x-1<= u) (_:u<= x+1) (hg:t<=28):
   s.roof t 14 u=if t=28 then decide (u%4≠2) else B t:=by
  obtain ⟨j,hj,he⟩:=roof_eq hs ht t 14 u (by decide)
  exact he.trans (get14 j t u hj hg)
 have h15 (v u:Int) (_:x-1<= u) (_:u<= x+1):
   s.roof v 15 u=if v<30 then B v else B (v+u):=by
  obtain ⟨j,hj,he⟩:=roof_eq hs ht v 15 u (by decide)
  exact he.trans (get15 j v u hj)
 have h16 (u:Int):(s.sig 15 16 u).get t=B t:=by
  simp [sig,ht,SigE.get]
 have h:=ACtr.WallProof.general s.roof t x h14 h15
 simp only [EStencil,stn,Int.add_zero,
  show (15:Int)+(0-1)=14 by decide,show (15:Int)+(0+1)=16 by decide,
  show x+(0-1)=x-1 by omega,show x+(0+1)=x+1 by omega,h16]
 exact h
end AEC
namespace ABr
lemma crossVerified:CheckCrossIH:=
 AEC.verified AEC.cover AEC.Sq.upper AEC.Sq.valid
end ABr
namespace ADfa
open ABr
def frame (id:Nat):Shape:=(shape id).getD ⟨false,false,false,false,0⟩
def Shape.dr (g:Shape) (r:Int):Int:=
 if r<0 then -1 else if 16<= r/\g.h1=false then 1 else 0
def Shape.dc (g:Shape) (c:Int):Int:=
 if c<=0/\g.i0=false then -1 else if 16< c then 1 else 0
def snap (q:Nat) (u v:Int):Nat:=
 ((Pck.view contexts q u v).map tile).getD 2
def ctr (q:Nat):Shape:=frame (snap q 0 0)
def cellRange (g:Shape) (r c:Int):Prop:=
 0<= r/\r<=17/\0<= c/\c<=16/\(g.h0=true->8<= r)/\(g.h1=false-> r<=15) /\
 (g.i0=false->1<= c)/\(g.i1=true->c<=14)/\c+2-r-16*g.f<=3
def clear (q:Nat) (r c:Int):Prop:=
 ∀ u v:Int,Off u->Off v ->
  snap q ((ctr q).dr (r+u)) ((ctr q).dc (c+v))≠65535
structure window (k:Nat) (h i:Int) (q:Nat):Prop where
 lt:q<1469
 shows:tiles.Shows k (row k h) (col i) (Pck.view contexts q)
 hlo:6<= h
 hhi:h<= size k-1
 ilo:0<= i
 ihi:i<= size k-2
 diag:i-h<=3
lemma acquire (k:Nat) (h i:Int)
  (hh:6<= h) (hh':h<= size k-1)
  (hi:0<= i) (hi':i<= size k-2) (hd:i-h<=3):
  ∃ q,window k h i q:=by
 obtain ⟨q,hl,hs⟩:=all_contexts _ _ _ (inside_block k h i (by omega) hi')
 exact ⟨q,hl,hs,hh,hh',hi,hi',hd⟩
namespace window
variable {k q:Nat} {h i u v:Int} (w:window k h i q)
include w
lemma bound:Ins k (row k h) (col i):=
 inside_block k h i (by have:=w.hlo;omega) w.ihi
lemma order:col i<= row k h:=by
 have hi:=w.ihi
 have hh:=w.hlo
 have hd:=w.diag
 have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
 unfold size at hi
 unfold row col
 omega
lemma middle:snap q 0 0=block k (row k h) (col i):=by
 unfold snap
 rw [← w.shows _ _ (by unfold Off;omega) (by unfold Off;omega)]
 simp only [Dfa137.at?,Int.add_zero,if_pos w.bound,Option.map,Option.getD,block]
lemma label:ctr q=⟨decide (row k h=0),decide (row k h+1=2^k),
  decide (col i=0),decide (col i+1=2^k),min 2 (row k h-col i)⟩:=by
 unfold ctr frame
 rw [w.middle,block_shape _ _ _ w.bound w.order]
 rfl
lemma range:cellRange (ctr q) (locR k h) (locC i):=by
 have a:=w.hlo
 have b:=w.hhi
 have d:=w.ilo
 have e:=w.ihi
 have f:=w.diag
 have g:=w.order
 have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
 unfold size at b e
 rw [w.label]
 simp only [cellRange,decide_eq_true_eq,decide_eq_false_iff_not,locR,locC]
 unfold row col at *
 omega
lemma shift_row (hu:Off u):
  row k (h+u)=row k h+(ctr q).dr (locR k h+u):=by
 have b:=w.hhi
 unfold size at b
 rw [w.label]
 simp only [Shape.dr,decide_eq_false_iff_not,locR]
 unfold row
 unfold Off at hu
 split
 · omega
 · split<;>omega
lemma shift_col (hv:Off v):
  col (i+v)=col i+(ctr q).dc (locC i+v):=by
 have a:=w.ilo
 rw [w.label]
 simp only [Shape.dc,decide_eq_false_iff_not]
 unfold Off at hv
 by_cases e:16< locC i+v
 · rw [if_pos e];unfold locC at *;unfold col at *;split<;>omega
 · rw [if_neg e];unfold locC at *;unfold col at *;split<;>omega
lemma lookup (hu:Off u) (hv:Off v):
  snap q ((ctr q).dr (locR k h+u)) ((ctr q).dc (locC i+v)) =
   block k (row k (h+u)) (col (i+v)):=by
 have hh:Off ((ctr q).dr (locR k h+u)):=by
  unfold Off Shape.dr
  split<;>first | omega | split<;>omega
 have hi:Off ((ctr q).dc (locC i+v)):=by
  unfold Off Shape.dc
  split<;>first | omega | split<;>omega
 have hin:Ins k (row k (h+u)) (col (i+v)):=by
  have a:=w.hlo
  have e:=w.ihi
  unfold size at e
  unfold Off at hu hv
  have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
  unfold Ins row col
  omega
 unfold snap
 rw [← w.shows _ _ hh hi,← w.shift_row hu,← w.shift_col hv,Dfa137.at?,if_pos hin]
 rfl
end window
end ADfa
namespace ABr
open Front137 ADfa
def eAt (q:Nat) (r c:Int):SigE:=
 let g:=ctr q
 let d:=c+2-r-16*g.f
 if g.i0=true/\c=-1 then .bg r
 else if g.h1=true/\r=18 then .bg 0
 else if g.i1=true/\c=15 then .right 66 r
 else if 4<= d then .low (if g.i0 then c else 8+c%8) d (36+2*c-32*g.f)
 else if g.h0=true/\r<=8 then .cap (r-2) c 36
 else
  let id:=snap q (g.dr r) (g.dc c)
  .point id (r-16*g.dr r) (c-16*g.dc c) (32*(1+g.dr r+depth id))
def eMat (q:Nat) (r c:Int) (u v:Int):SigE:=eAt q (r+u) (c+v)
def localSame (g:Shape) (r c:Int):Prop:=
 (g.h0=true->10<= r)/\(g.h1=true-> r<=16) /\
 1<= c/\(g.i1=true->c<=13)/\c+2-r-16*g.f<=1 /\
 g.dr (r-1)=g.dr (r+1)/\g.dc (c-1)=g.dc (c+1)
end ABr
namespace ABr
open ADfa ADfa.Pck
def eLow (g:Shape):Int:=if g.i0 then 0 else 1
def eHigh (g:Shape):Int:=if g.i1 then 14 else 16
def eTestOne (f:Bool->(Int->Int->SigE)->Bool)
  (q:Nat) (r c:Int):Bool:=
 let g:=ctr q
 if eLow g<= c/\c<= eHigh g/\c+2-r-16*g.f<=3 then
  let good:=fun u v => snap q (g.dr (r+u)) (g.dc (c+v)) != 65535
  if good (-1) (-1)&&good (-1) 1&&good 1 (-1)&&good 1 1 then
   f g.h0 (eMat q r c)
  else true
 else true
end ABr
namespace ABr
open ADfa ADfa.Pck
def Special (g:Shape) (r c:Int):Prop:=
 (g.h0=true/\r<=9)\/(g.h1=true/\r=17)\/c=0\/(g.i1=true/\14<= c) \/
 2<= c+2-r-16*g.f
def TestedSpecial (f:Bool->(Int->Int->SigE)->Bool):Prop:=
 ∀ q:Nat,q<1469->snap q 0 0≠2->snap q 0 0≠65535 ->
 ∀ r c:Int,cellRange (ctr q) r c->clear q r c->¬ localSame (ctr q) r c ->
 Special (ctr q) r c->f (ctr q).h0 (eMat q r c)=true
def specialRow (f:Bool->(Int->Int->SigE)->Bool) (q:Nat) (r:Int):=
 let g:=ctr q
 let t:=eTestOne f q r
 if (g.h0=true->8<= r)/\(g.h1=false-> r<=15) then
  if (g.h0=true/\r<=9)\/(g.h1=true/\r=17) then allLt 5 17 (fun c => t c)
  else (if g.i0 then t 0 else true)&&(if g.i1 then t 14 else true) &&
   (if r+16*g.f<=16 then t (r+16*g.f)&&t (r+16*g.f+1) else true)
 else true
def hasSpecial (g:Shape):=g.h0||g.h1||g.i0||g.i1||decide (g.f<=1)
def specialWindow (f:Bool->(Int->Int->SigE)->Bool) (q:Nat):=
 if snap q 0 0≠2/\snap q 0 0≠65535/\hasSpecial (ctr q)=true then
  allLt 5 18 (fun r => specialRow f q r)
 else true
end ABr
namespace ABr.EGrid
open ADfa
def slot (t:Nat) (r c:Int):=325*t+(18*r.toNat+c.toNat)
def clean (q:Nat) (r c:Int):Prop:=
 ∀ u v:Int,Off u->Off v ->
  snap q ((ctr q).dr (r+u)) ((ctr q).dc (c+v))≠2 /\
  snap q ((ctr q).dr (r+u)) ((ctr q).dc (c+v))≠65535
end ABr.EGrid
namespace ABr
open Front137 ADfa ACmp
lemma origin_block (k:Nat):block k 0 0=if k=0 then 0 else 1:=by
 have he:tiles.read k 0 0=if k=0 then 0 else 1:=by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
   rw [Dfa137.read,show (0:Int)/2=0 by decide,ih,if_neg (Nat.succ_ne_zero k)]
   split<;>decide +kernel
 rw [block,he]
 split<;>decide +kernel
lemma first_points:∀ (b:Fin 2) (a:Fin 9) (c:Fin 17),
  (b.val=0->c.val<=14)->(b.val=1->a.val<=6)->c.val<=10+a.val ->
  point b.val 2 (9+(a.val:Int)) c.val=true /\
  point b.val 3 (9+(a.val:Int)) c.val=false:=by
 decide +kernel
lemma first_point {k:Nat} {h i s:Int} (hh:7<= h) (hh':h<= size k-1)
  (hi:0<= i) (hi':i<= size k-2) (hd:i-h<=3)
  (hs:-2<= s) (hs':s<0) (hz:row k h=0):eView k s h i=B s:=by
 unfold size at hh' hi'
 have hc:col i=0:=by unfold row at hz;unfold col;omega
 let b:Nat:=if k=0 then 0 else 1
 have hl:b<=1:=by unfold b;split<;>omega
 have hb:b=0->i<=14:=by
  unfold b
  split
  · subst k;simp only [Int.pow_zero] at hi';omega
  · omega
 have ha:b=1->h<=13:=by
  cases k with
  | zero => intro e;have hz0:b=0:=rfl;omega
  | succ k =>
   have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
   unfold row at hz
   rw [Int.pow_succ] at hz
   omega
 have ha2:h<=15:=by
  by_cases h0:k=0
  · subst k;simp only [Int.pow_zero] at hh';omega
  · have h1:b=1:=if_neg h0
    omega
 have hb2:i<=16:=by unfold col at hc;omega
 have hp:=first_points ⟨b,by omega⟩ ⟨(h-7).toNat,by omega⟩ ⟨i.toNat,by
  omega⟩ (by change b=0->i.toNat<=14;omega) (by change b=1->(h-7).toNat<=6;omega)
  (by change i.toNat<=10+(h-7).toNat;omega)
 have hn:delay b=0:=by
  unfold b
  split<;>decide +kernel
 simp only [Int.toNat_of_nonneg hi,show 9+(↑(h-7).toNat:Int)=h+2 by omega] at hp
 simp only [eView,lId,hz,hc,origin_block,← show b=(if k=0 then 0 else 1) by rfl,
  locR,locC,hn,Int.natCast_zero,Int.zero_add,Int.mul_zero,Int.sub_zero]
 rcases (show s=-2\/s=-1 by omega) with rfl|rfl
 · exact hp.1
 · exact hp.2
lemma raw_signal {k:Nat} {h i s:Int} (hh:7<= h) (hh':h<= size k-1)
  (hi:0<= i) (hi':i<= size k-2) (hd:i-h<=3) (hs:-2<= s):
  rView eView k s h i=eView k s h i:=by
 rw [rInside eView k s h i hh hh' hi hi' hd]
 split
 · rename_i hs'
   by_cases hz:row k h=0
   · exact (first_point hh hh' hi hi' hd hs hs' hz).symm
   · have hp:1<= row k h:=by
      have hpos:(0:Int)<2^k:=Int.pow_pos (by decide)
      unfold row at *
      omega
     simp only [eView,point,if_pos (show s-32*(row k h+(delay (lId k h i):Int))+4<0 by omega)]
     exact B_same (by omega)
 · rfl
end ABr
namespace ABr
open ADfa Front137
lemma eAt_lookup {k q:Nat} {a b r c H I s:Int}
  (hg:ctr q=⟨decide (H=0),decide (H+1=2^k),
   decide (I=0),decide (I+1=2^k),min 2 (H-I)⟩)
  (hr:a=16*H+r-2) (hc:b=16*I+c)
  (hH:0<= H) (hH':H<2^k) (hI:0<= I) (hI':I<= H)
  (hr0:-1<= r) (hr1:r<=18) (hc0:-1<= c) (hc1:c<=17)
  (ha:5<= a) (ha':a<= size k) (hb:-1<= b) (hb':b<= size k-1)
  (hrow:row k a=H+(ctr q).dr r)
  (hcol:col b=I+(ctr q).dc c)
  (hid:snap q ((ctr q).dr r) ((ctr q).dc c)=lId k a b) (hs:-2<= s):
  rView eView k s a b=(eAt q r c).get (s-32*H+36):=by
 have hk:size k=16*2^k:=rfl
 have h0:(ctr q).h0=true↔H=0:=by rw [hg];simp
 have i0:(ctr q).i0=true↔I=0:=by rw [hg];simp
 have left:(ctr q).i0=true/\c=-1↔b=-1:=by rw [i0];omega
 have down:(ctr q).h1=true/\r=18↔a=size k:=by
  rw [hg];simp only [decide_eq_true_eq];omega
 have right:(ctr q).i1=true/\c=15↔b=size k-1:=by
  rw [hg];simp only [decide_eq_true_eq];omega
 have hd:(ctr q).f=min 2 (H-I):=by rw [hg]
 have top:4<= c+2-r-16*(ctr q).f↔4<= b-a:=by omega
 have cap:(ctr q).h0=true/\r<=8↔a<=6:=by rw [h0];omega
 by_cases l:b=-1
 · rw [l,raw_left _ _ _ _ (by omega) hs]
   simp only [eAt,if_pos (left.mpr l),SigE.get]
   exact B_same (by omega)
 by_cases dn:a=size k
 · rw [dn,raw_bottom _ _ _ _ (by omega)]
   simp only [eAt,left,if_neg l,if_pos (down.mpr dn),SigE.get]
   exact B_same (by omega)
 by_cases ri:b=size k-1
 · rw [raw_lookup _ _ _ _ _ hs ha hb,if_neg l,if_neg dn,if_pos ri]
   simp only [eAt,left,if_neg l,down,if_neg dn,if_pos (right.mpr ri),SigE.get]
   have hj:H+1=2^k:=by omega
   split<;>split<;>first | omega | exact B_same (by omega)
 by_cases tp:4<= b-a
 · rw [raw_top _ _ _ _ _ (by omega) (by omega) tp]
   have hi:(ctr q).f=H-I:=by omega
   have hd':c+2-r-16*(ctr q).f=b-a:=by omega
   have hs':small (if (ctr q).i0 then c else 8+c%8)=small b:=by
    rw [show (if (ctr q).i0 then c else 8+c%8) =
     (if I=0 then c else 8+c%8) by simp only [i0]]
    by_cases hm:I=0
    · rw [if_pos hm,show b=c by omega]
    · rw [if_neg hm,small,small,if_neg (by omega),if_neg (by omega)]
      omega
   simp only [eAt,left,if_neg l,down,if_neg dn,right,if_neg ri,if_pos tp,
    SigE.get,hd',show s-32*H+36-(36+2*c-32*(ctr q).f)=s-2*b by omega,
    low,hs']
 by_cases ca:a<=6
 · rw [raw_cap _ _ _ _ _ (by omega) ca (by omega) (by omega)]
   simp only [eAt,left,if_neg l,down,if_neg dn,right,if_neg ri,top,if_neg tp,
    if_pos (cap.mpr ca),SigE.get]
   rw [show s-32*H+36-36=s by omega,show r-2=a by omega,show c=b by omega]
 rw [raw_signal (by omega) (by omega) (by omega) (by omega) (by omega) hs]
 simp only [eAt,left,if_neg l,down,if_neg dn,right,if_neg ri,top,if_neg tp,
  cap,if_neg ca,SigE.get,hid,depth,eView]
 rw [show r-16*(ctr q).dr r=locR k a by unfold locR;omega,
   show c-16*(ctr q).dc c=locC b by unfold locC;omega,
   show s-32*H+36-32*(1+(ctr q).dr r+(delay (lId k a b):Int)) =
     s-32*(row k a+(delay (lId k a b):Int))+4 by omega]
lemma lookup_e {k q:Nat} {h i u v s:Int} (w:window k h i q)
  (hu:Off u) (hv:Off v) (hs:-2<= s):
  rView eView k s (h+u) (i+v) =
   (eAt q (locR k h+u) (locC i+v)).get (s-32*row k h+36):=by
 obtain ⟨hr,hr',hc,hc',_⟩:=w.range
 have h1:=w.hlo
 have h2:=w.hhi
 have h3:=w.ilo
 have h4:=w.ihi
 unfold Off at hu hv
 exact eAt_lookup w.label (by unfold locR;omega) (by unfold locC;omega)
  w.bound.1 w.bound.2.1 w.bound.2.2.1 w.order
  (by omega) (by omega) (by omega) (by omega)
  (by omega) (by omega) (by omega) (by omega)
  (w.shift_row hu) (w.shift_col hv) (w.lookup hu hv) hs
end ABr
namespace ACmp
lemma middle_spec (m k:Nat) (hk:19<= k):
  (middle m).testBit k=true ↔
  ((m.testBit (k-19))=true) /\
  ((m.testBit (k-18))=true) /\
  ((m.testBit (k-17))=true) /\
  ((m.testBit (k-1))=true) /\
  ((m.testBit k)=true) /\
  ((m.testBit (k+1))=true) /\
  ((m.testBit (k+17))=true) /\
  ((m.testBit (k+18))=true) /\
  ((m.testBit (k+19))=true):=by
 simp only [middle,Nat.testBit_and,Nat.testBit_shiftLeft,
  Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq]
 simp only [show 1<= k by omega,show 18<= k-1 by omega,show 18<= k by omega,
  show (k-1)-18=k-19 by omega,
  show 18+(k-1)=k+17 by omega,show k+1-18=k-17 by omega,
  show 18+k=k+18 by omega,show 18+(k+1)=k+19 by omega,
  show 1+k=k+1 by omega,true_and]
 grind
def track (q:Nat) (g:Int) (k:Nat):Bool:=
 if g<0 then decide (g%2=0) else (state q g.toNat).testBit k
lemma track_frame (q k:Nat) (g:Int) (h:(mask q).testBit k=true)
  (h2:-2<= g):
  track q g k=(ABit.frame (mask q) (drive q) (g+2).toNat).testBit k:=by
 by_cases hg:g<0
 · rw [track,if_pos hg]
   rcases (show g=-2\/g=-1 by omega) with rfl | rfl
   · exact h.symm
   · change false=(0:Nat).testBit k
     simp
 · rw [track,if_neg hg,state,show (g+2).toNat=g.toNat+2 by omega]
lemma track_inside (q k:Nat) (g:Int) (hk:19<= k)
  (hmid:(middle (mask q)).testBit k=true):
  track q (g+2) k=ABit.rule
  (track q g (k-19)) (track q g (k-18)) (track q g (k-17))
   (track q g (k-1)) (track q g k) (track q g (k+1))
   (track q g (k+17)) (track q g (k+18)) (track q g (k+19))
  (track q (g+1) k):=by
 by_cases h2:-2<= g
 · obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩:=(middle_spec _ _ hk).mp hmid
   have hz:(drive q (g+2).toNat).testBit k=false:=by
     simp only [drive,Nat.testBit_and,Nat.testBit_xor,he,hmid,Bool.true_xor,
      Bool.not_true,Bool.false_and]
   rw [track_frame q k (g+2) he (by omega),
   track_frame q (k-19) g ha h2,
   track_frame q (k-18) g hb h2,
   track_frame q (k-17) g hc h2,
   track_frame q (k-1) g hd h2,
   track_frame q k g he h2,
   track_frame q (k+1) g hf h2,
   track_frame q (k+17) g hg h2,
   track_frame q (k+18) g hh h2,
   track_frame q (k+19) g hi h2,
   track_frame q k (g+1) he (by omega),
   show (g+2+2).toNat=(g+2).toNat+2 by omega,
   show (g+1+2).toNat=(g+2).toNat+1 by omega]
   exact ABit.frame_inside _ k he hk hz
 · have h₀:g<0:=by omega
   have h₁:g+1<0:=by omega
   have h₂:g+2<0:=by omega
   simp only [track,if_pos h₀,if_pos h₁,if_pos h₂]
   rcases (show g%2=0\/g%2=1 by omega) with hg | hg
   · simp only [hg,show (g+2)%2=0 by omega,show (g+1)%2=1 by omega];rfl
   · simp only [hg,show (g+2)%2=1 by omega,show (g+1)%2=0 by omega];rfl
def Ins (id:Nat) (r c:Int):Prop:=
 1<= r/\1<= c/\(middle (mask (record id))).testBit (18*r.toNat+c.toNat)=true
lemma point_inside (id:Nat) (g r c:Int) (hi:Ins id r c):
  point id (g+2) r c=ABit.rule
  (point id g (r-1) (c-1)) (point id g (r-1) c) (point id g (r-1) (c+1))
   (point id g r (c-1)) (point id g r c) (point id g r (c+1))
   (point id g (r+1) (c-1)) (point id g (r+1) c) (point id g (r+1) (c+1))
  (point id (g+1) r c):=by
 obtain ⟨hr,hc,ha⟩:=hi
 let k:=18*r.toNat+c.toNat
 change track (record id) (g+2) k=ABit.rule
  (track (record id) g (18*(r-1).toNat+(c-1).toNat)) (track (record id) g (18*(r-1).toNat+c.toNat)) (track (record id) g (18*(r-1).toNat+(c+1).toNat))
   (track (record id) g (18*r.toNat+(c-1).toNat)) (track (record id) g (18*r.toNat+c.toNat)) (track (record id) g (18*r.toNat+(c+1).toNat))
   (track (record id) g (18*(r+1).toNat+(c-1).toNat)) (track (record id) g (18*(r+1).toNat+c.toNat)) (track (record id) g (18*(r+1).toNat+(c+1).toNat))
  (track (record id) (g+1) k)
 rw [
  show 18*(r-1).toNat+(c-1).toNat=(k-19) by dsimp [k];omega,
  show 18*(r-1).toNat+c.toNat=(k-18) by dsimp [k];omega,
  show 18*(r-1).toNat+(c+1).toNat=(k-17) by dsimp [k];omega,
  show 18*r.toNat+(c-1).toNat=(k-1) by dsimp [k];omega,
  show 18*r.toNat+(c+1).toNat=(k+1) by dsimp [k];omega,
  show 18*(r+1).toNat+(c-1).toNat=(k+17) by dsimp [k];omega,
  show 18*(r+1).toNat+c.toNat=(k+18) by dsimp [k];omega,
  show 18*(r+1).toNat+(c+1).toNat=(k+19) by dsimp [k];omega]
 exact track_inside _ _ _ (by dsimp [k];omega) ha
end ACmp
namespace ABr
open Front137
def SameE (k:Nat) (h i:Int):Prop:=
 8<= h/\h<= size k-2/\1<= i/\i<= size k-3/\i-h<=1 /\
 row k (h-1)=row k (h+1)/\col (i-1)=col (i+1)
def eFlags (z:ADfa.Shape):Nat:=
 (if z.f=0 then 4 else 0)+(if z.i0 then 2 else 0)+(if z.h1 then 1 else 0)
def fOK (id:Nat):Bool:=
 match ADfa.shape id with
 | none => false
 | some z =>
  decide ((ACmp.record id &&& 7)=eFlags z /\
   (z.h0=true->id=if z.h1 then 0 else 1))
lemma eFlags_test :
 ADfa.Pck.allLt 10 884
  (fun id => !ADfa.valid id||fOK id)=true:=by decide +kernel
lemma here_block (k:Nat) (h i:Int) (hh:Here k h i)
  (he:lId k h i≠65535):
  (ACmp.record (lId k h i) &&& 7) =
   (if col i=row k h then 4 else 0)+(if col i=0 then 2 else 0) +
   (if row k h+1=(2:Int)^k then 1 else 0) /\
  (row k h=0->lId k h i=if (2:Int)^k=1 then 0 else 1):=by
 unfold Here size at hh
 have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
 have hin:=inside_block k h i (by omega) (by unfold size;omega)
 have le:col i<= row k h:=by unfold col row;omega
 have hv:ADfa.valid (lId k h i)=true:=ADfa.block_exterior _ _ _ hin le he
 have ht:=ADfa.Pck.lt_ok (by decide) eFlags_test (ADfa.valid_bound hv)
 have hshape:ADfa.shape (lId k h i)=_:=ADfa.block_shape _ _ _ hin le
 simp only [hv,Bool.not_true,Bool.false_or,fOK,hshape,decide_eq_true_eq,
  eFlags,show min 2 (row k h-col i)=0↔col i=row k h by omega] at ht
 refine ⟨ht.1,fun hz => ?_⟩
 rw [ht.2 hz]
 simp only [hz]
 split<;>split<;>omega
lemma eZero :
 ∀ x:Fin 2,∀ h:Fin 16,∀ i:Fin 17,∀ s:Fin 2,
  6<= h.val->i.val<= h.val+3->(x.val=0->i.val<=14) ->
  (x.val=1->h.val<=13) ->
  ACmp.point x.val ((s.val:Int)+2) ((h.val:Int)+2) i.val =
   B ((s.val:Int)-2):=by decide +kernel
lemma eView_bg (k:Nat) (s h i:Int) (hs:-2<= s) (hn:s<0) (hh:Here k h i)
  (he:lId k h i≠65535):eView k s h i=B s:=by
 have hfirst:=(here_block k h i hh he).2
 unfold Here size at hh
 have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
 have hr:0<= row k h:=by unfold row;omega
 simp only [eView]
 by_cases hg:row k h+(ADfa.delay (lId k h i):Int)=0
 · have h0:row k h=0:=by omega
   have hc:col i=0:=by unfold row at h0;unfold col;omega
   have fi:=hfirst h0
   unfold locR locC
   rw [hg,h0,hc,show s-32*0+4=(s+2).toNat+2 by omega,
    show h-16*0+2=(h.toNat:Int)+2 by omega,
    show i-16*0=(i.toNat:Int) by omega]
   rw [show B s=B ((↑(s+2).toNat:Int)-2) from B_same (by omega)]
   unfold row at h0
   split at fi<;>exact eZero ⟨lId k h i,by omega⟩ ⟨h.toNat,by omega⟩
    ⟨i.toNat,by omega⟩ ⟨(s+2).toNat,by omega⟩ (by simp only;omega) (by simp only;omega)
     (by simp only;omega) (by simp only;omega)
 · simp only [ACmp.point,if_pos (show s-32*(row k h+(ADfa.delay (lId k h i):Int))+4<0 by omega)]
   exact B_same (by omega)
lemma middle_test:∀ g:Fin 8,∀ r:Fin 18,∀ c:Fin 17,
  1<= r.val-> r.val<15+2*(g.val%2) ->
  1<= c.val->c.val<=15->(g.val%4<2->2<= c.val) ->
  (4<= g.val->c.val+1<= r.val) ->
  (4<= g.val-> g.val%2=1->c.val<=13) ->
  (6<= g.val->10<= r.val) ->
  (ACmp.middle (ACmp.masks g.val)).testBit (18*r.val+c.val)=true:=by
 decide +kernel
lemma same_inside (k:Nat) (h i:Int) (hh:Here k h i)
  (he:lId k h i≠65535) (same:SameE k h i):
  ACmp.Ins (lId k h i) (locR k h) (locC i):=by
 have hf:=(here_block k h i hh he).1
 unfold SameE size row col at same
 unfold row col at hf
 have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
 unfold ACmp.Ins ACmp.mask locR locC row col
 refine ⟨by omega,by omega,?_⟩
 apply middle_test ⟨ACmp.record (lId k h i) &&& 7,
  by rw [hf];split<;>split<;>split<;>decide⟩
  ⟨(locR k h).toNat,by unfold locR row;omega⟩
  ⟨(locC i).toNat,by unfold locC col;omega⟩
 all_goals simp only [hf,locR,locC,row,col]
 all_goals repeat' first | omega | split
lemma check_same (k:Nat) (s h i:Int) (hs:-2<= s)
  (hh:Here k h i) (he:AllE k h i) (same:SameE k h i):
  stn (rView eView k) s h i:=by
 have inside:=same_inside k h i hh (he h i (by unfold Near;omega)) same
 unfold SameE at same
 let g:=s-32*(row k h+(ADfa.delay (lId k h i):Int))+4
 have look (t a b:Int) (ht:-2<= t) (hn:Near h i a b):
   rView eView k t a b =
    ACmp.point (lId k h i)
     (t-32*(row k h+(ADfa.delay (lId k h i):Int))+4)
     (locR k h+(a-h)) (locC i+(b-i)):=by
  have hk:=he a b hn
  unfold Near at hn
  have hb:Here k a b:=by unfold Here;omega
  rw [rInside _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have ht':(if t<0 then B t else eView k t a b)=eView k t a b:=by
   split
   · exact (eView_bg _ _ _ _ ht (by omega) hb hk).symm
   · rfl
  rw [ht']
  have hr:row k a=row k h:=by unfold size row col at same;unfold row;omega
  have hc:col b=col i:=by unfold col at same;unfold col;omega
  have hid:lId k a b=lId k h i:=by rw [lId,hr,hc];rfl
  simp only [eView,hid,hr]
  rw [show locR k a=locR k h+(a-h) by unfold locR;rw [hr];omega,
   show locC b=locC i+(b-i) by unfold locC;rw [hc];omega]
 rw [stn,
  look (s+2) h i (by omega) (by unfold Near;omega),
  look s (h-1) (i-1) (by omega) (by unfold Near;omega),
  look s (h-1) i (by omega) (by unfold Near;omega),
  look s (h-1) (i+1) (by omega) (by unfold Near;omega),
  look s h (i-1) (by omega) (by unfold Near;omega),
  look s h i (by omega) (by unfold Near;omega),
  look s h (i+1) (by omega) (by unfold Near;omega),
  look s (h+1) (i-1) (by omega) (by unfold Near;omega),
  look s (h+1) i (by omega) (by unfold Near;omega),
  look s (h+1) (i+1) (by omega) (by unfold Near;omega),
  look (s+1) h i (by omega) (by unfold Near;omega),
  show s-32*(row k h+(ADfa.delay (lId k h i):Int))+4=g by unfold g;omega,
  show s+1-32*(row k h+(ADfa.delay (lId k h i):Int))+4=g+1 by unfold g;omega,
  show s+2-32*(row k h+(ADfa.delay (lId k h i):Int))+4=g+2 by unfold g;omega]
 simp only [show h-1-h=-1 by omega,show h+1-h=1 by omega,
  show i-1-i=-1 by omega,show i+1-i=1 by omega,Int.sub_self,Int.add_zero,
  show locR k h + -1=locR k h-1 by omega,
  show locC i + -1=locC i-1 by omega]
 exact ACmp.point_inside _ _ _ _ inside
end ABr
namespace ABr
open ADfa
lemma local_same_global {k q:Nat} {h i:Int} (w:window k h i q)
  (l:localSame (ctr q) (locR k h) (locC i)):SameE k h i:=by
 obtain ⟨a,b,c,d,e,f,g⟩:=l
 have hr:row k (h-1)=row k (h+1):=by
  rw [Int.sub_eq_add_neg,w.shift_row (u:=-1) (by unfold Off;decide),w.shift_row (u:=1) (by unfold Off;decide),
   ← Int.sub_eq_add_neg,f]
 have hc:col (i-1)=col (i+1):=by
  rw [Int.sub_eq_add_neg,w.shift_col (v:=-1) (by unfold Off;decide),w.shift_col (v:=1) (by unfold Off;decide),
   ← Int.sub_eq_add_neg,g]
 obtain ⟨hr0,hr1,hc0,hc1,_⟩:=w.range
 have hgi:=w.order
 obtain ⟨ha,hb,hd,he⟩:=w.bound
 simp only [w.label,decide_eq_true_eq,locR,locC] at a b c d e hr0 hr1 hc0 hc1
 unfold SameE size
 exact ⟨by omega,by omega,by omega,by omega,by omega,hr,hc⟩
lemma stencil_move {X Y:Gr} {s h i t:Int}
  (hxy:∀ z u v:Int,0<= z->z<=2->Off u->Off v ->
   X (s+z) (h+u) (i+v)=Y (t+z) u v)
  (hy:stn Y t 0 0):stn X s h i:=by
 have a:=hxy 0 (-1) (-1) (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have b:=hxy 0 (-1) 0 (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have c:=hxy 0 (-1) 1 (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have d:=hxy 0 0 (-1) (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have e:=hxy 0 0 0 (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have f:=hxy 0 0 1 (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have g:=hxy 0 1 (-1) (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have p:=hxy 0 1 0 (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have q:=hxy 0 1 1 (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have m:=hxy 1 0 0 (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 have n:=hxy 2 0 0 (by decide) (by decide) (by unfold Off;decide) (by unfold Off;decide)
 simp only [Int.add_zero] at a b c d e f g p q m n
 simp only [stn,Int.sub_eq_add_neg,Int.zero_add] at hy
 simp only [stn,Int.sub_eq_add_neg,a,b,c,d,e,f,g,p,q,m,n]
 exact hy
lemma stencil_e {k q:Nat} {h i s:Int} (w:window k h i q) (hs:-2<= s)
  (he:EStencil (eMat q (locR k h) (locC i)) (s-32*row k h+36)):
  stn (rView eView k) s h i:=by
 unfold EStencil at he
 refine stencil_move ?_ he
 intro z u v hz _ hu hv
 rw [lookup_e w hu hv (by omega),show s+z-32*row k h+36=s-32*row k h+36+z by omega]
 rfl
end ABr
namespace ABr
open ADfa
def TestedMain:Prop:=
 ∀ q:Nat,q<1469->snap q 0 0≠2->snap q 0 0≠65535 ->
 ∀ r c:Int,cellRange (ctr q) r c->EGrid.clean q r c ->
  ¬ localSame (ctr q) r c->¬ Special (ctr q) r c ->
  ∀ t:Int,EStencil (eMat q r c) t
lemma clean_of_clear {k q:Nat} {h i:Int} (w:window k h i q)
  (hc:clear q (locR k h) (locC i))
  (hn:¬ Special (ctr q) (locR k h) (locC i)):
  EGrid.clean q (locR k h) (locC i):=by
 have hd:i-h<=1:=by
  apply Classical.byContradiction
  intro hbad
  apply hn
  rw [w.label]
  right;right;right;right
  simp only [locC,locR]
  omega
 intro u v hu hv
 refine ⟨?_,hc u v hu hv⟩
 rw [w.lookup hu hv]
 have hh:=w.hlo
 have hi:=w.ihi
 unfold size at hi
 unfold Off at hu hv
 have hp:(0:Int)<2^k:=Int.pow_pos (by decide)
 have hb:Ins k (row k (h+u)) (col (i+v)):=by
  unfold Ins row col
  omega
 rw [ne_eq,outside_iff _ _ _ hb]
 unfold row col
 omega
lemma checkE_of_main (test:TestedMain) (extra:TestedSpecial checkPoint):CheckE:=by
 intro k s h i hs hh he
 by_cases same:SameE k h i
 · exact check_same k s h i hs hh he same
 obtain ⟨q,w⟩:=acquire k h i hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2
 have hcl:clear q (locR k h) (locC i):=by
  intro u v hu hv
  rw [w.lookup hu hv]
  exact he _ _ (by unfold Near;unfold Off at *;omega)
 have hn:snap q 0 0≠2:=by
  rw [w.middle,ne_eq,outside_iff _ _ _ w.bound]
  have hle:=w.order
  omega
 have hne:snap q 0 0≠65535:=by
  rw [w.middle]
  exact he h i (by unfold Near;omega)
 have hns:¬localSame (ctr q) (locR k h) (locC i):=
  fun l => same (local_same_global w l)
 apply stencil_e w hs
 by_cases spec:Special (ctr q) (locR k h) (locC i)
 · apply checkPoint_ok _ _ (extra q w.lt hn hne _ _ w.range hcl hns spec)
   rw [w.label]
   simp only [decide_eq_true_eq]
   omega
 · exact test q w.lt hn hne _ _ w.range (clean_of_clear w hcl spec) hns spec _
end ABr
namespace ABr.EGrid
open ADfa ABit
def rowSelector (g:Shape) (u:Int):Nat:=
 if u<0 then lowMask 18 else if u>0/\g.h1=false then lowMask 18 <<<270 else 0
def colSelector (g:Shape) (v:Int):Nat:=
 reps 18 18*(if v<0/\g.i0=false then 2 else if v>0 then 65536 else 0)
def select (mask a b:Nat):Nat:=
 b ^^^ (mask &&& (a ^^^ b))
lemma bit_select (m a b k:Nat):
  (select m a b).testBit k=if m.testBit k then a.testBit k else b.testBit k:=by
 simp only [select,Nat.testBit_xor,Nat.testBit_and]
 cases m.testBit k<;>cases a.testBit k<;>cases b.testBit k<;>rfl
lemma slot_rep {n t:Nat} {r c:Int} {x:Nat} (ht:t< n)
  (hr:r<=17) (hc:c<=17) (hx:x<2^325):
  (reps 325 n*x).testBit (slot t r c)=x.testBit (18*r.toNat+c.toNat):=by
 rw [cycle_bit (by decide) hx _ _ (by unfold slot;omega),slot,
  show (325*t+(18*r.toNat+c.toNat))%325=18*r.toNat+c.toNat by omega]
lemma rowSpec {g:Shape} {r c u:Int} {n t:Nat} (ht:t< n)
  (hr:cellRange g r c) (hs:¬ Special g r c) (hu:Off u):
  (if (reps 325 n*rowSelector g u).testBit (slot t r c) then u else 0) =
   g.dr (r+u):=by
 unfold cellRange at hr
 unfold Special at hs
 unfold Off at hu
 have hx:rowSelector g u<2^325:=by unfold rowSelector;split;decide +kernel;split<;>decide +kernel
 rw [slot_rep ht (by omega) (by omega) hx]
 cases h1:g.h1<;>simp only [Shape.dr,rowSelector,h1,Bool.true_eq_false,and_false,and_true,if_false,true_implies] at hr hs ⊢
 all_goals repeat' first | omega | rw [Nat.testBit_shiftLeft] | rw [lowMask_bit] | rw [Nat.zero_testBit] | simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,if_false] | split
lemma colSpec {g:Shape} {r c v:Int} {n t:Nat} (ht:t< n)
  (hr:cellRange g r c) (hs:¬ Special g r c) (hv:Off v):
  (if (reps 325 n*colSelector g v).testBit (slot t r c) then v else 0) =
   g.dc (c+v):=by
 unfold cellRange at hr
 unfold Special at hs
 unfold Off at hv
 have hx:colSelector g v<2^325:=by unfold colSelector;split;decide +kernel;split<;>decide +kernel
 rw [slot_rep ht (by omega) (by omega) hx,colSelector]
 have h1:(18*r.toNat+c.toNat)%18=c.toNat:=by omega
 cases h0:g.i0<;>simp only [Shape.dc,h0,Bool.true_eq_false,and_false,and_true,if_false]
 all_goals repeat' first | omega | rw [Nat.mul_zero,Nat.zero_testBit] | rw [cycle_bit (by decide) (by decide +kernel) _ _ (by omega),h1] | rw [show (2:Nat)=2^1 by rfl,Nat.testBit_two_pow] | rw [show (65536:Nat)=2^16 by rfl,Nat.testBit_two_pow] | simp only [Bool.false_eq_true,if_false,decide_eq_true_eq] | split
def move (x:Nat) (a b:Int):Nat:=
 let d:=18*a+b
 if 0<= d then x >>> d.toNat else x <<< (-d).toNat
lemma bit_move (x:Nat) (t:Nat) (r c a b:Int) (hr:0<= r) (hc:0<= c)
  (ha:0<= r+a) (hb:0<= c+b):
  (move x a b).testBit (slot t r c)=x.testBit (slot t (r+a) (c+b)):=by
 simp only [move,slot]
 split
 · rw [Nat.testBit_shiftRight]
   congr 1
   omega
 · rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and]
   congr 1
   omega
def patch (arr:Int->Int->Nat) (g:Shape) (n:Nat) (u v:Int):Nat:=
 let source:=fun a b => move (arr a b) (u-16*a) (v-16*b)
 let stripe:=fun a => select (reps 325 n*colSelector g v) (source a v) (source a 0)
 select (reps 325 n*rowSelector g u) (stripe u) (stripe 0)
lemma to_inner {g:Shape} {r c u v:Int} (hr:cellRange g r c)
  (hs:¬ Special g r c) (hu:Off u) (hv:Off v):
  Off (g.dr (r+u))/\Off (g.dc (c+v)) /\
  0<= r+u-16*g.dr (r+u)/\r+u-16*g.dr (r+u)<=17 /\
  0<= c+v-16*g.dc (c+v)/\c+v-16*g.dc (c+v)<=17:=by
 have hmax:r<=16:=by
  cases h1:g.h1 with
  | false => have hx:=hr.2.2.2.2.2.1 h1;omega
  | true => have hx:r≠17:=fun h => hs (.inr (.inl ⟨h1,h⟩));have:=hr.2.1;omega
 unfold Off cellRange Special at *
 unfold Shape.dr Shape.dc
 repeat' first | omega | split
lemma bit_patch (arr:Int->Int->Nat) {n t:Nat} {g:Shape} {r c u v:Int}
  (ht:t< n) (hr:cellRange g r c) (hs:¬ Special g r c) (hu:Off u) (hv:Off v):
  (patch arr g n u v).testBit (slot t r c) =
   (arr (g.dr (r+u)) (g.dc (c+v))).testBit
    (slot t (r+u-16*g.dr (r+u)) (c+v-16*g.dc (c+v))):=by
 have a:=rowSpec ht hr hs hu
 have b:=colSpec ht hr hs hv
 obtain ⟨_,_,h₁,_,h₂,_⟩:=to_inner hr hs hu hv
 have eq:=bit_move (arr (g.dr (r+u)) (g.dc (c+v))) t r c (u-16*g.dr (r+u))
  (v-16*g.dc (c+v)) hr.1 hr.2.2.1 (by omega) (by omega)
 rw [show r+(u-16*g.dr (r+u))=r+u-16*g.dr (r+u) by omega,
  show c+(v-16*g.dc (c+v))=c+v-16*g.dc (c+v) by omega] at eq
 rw [← eq,← a,← b]
 simp only [patch,bit_select]
 split<;>split<;>rfl
end ABr.EGrid
namespace ABr.EGrid
open ABit
def rapid (m a b:Nat):Nat:=
 let h:=Nat.land (Nat.shiftLeft a 1) a
 let q:=Nat.land (Nat.shiftLeft h 18) h
 let d:=Nat.xor (Nat.shiftRight q 1) q
 Nat.land m (Nat.xor (Nat.xor (Nat.xor d (Nat.shiftRight d 18)) b) m)
lemma rapid_eq (m a b:Nat):rapid m a b=advance m a b 0:=by
 let h:=a <<<1 &&& a
 let q:=h <<<18 &&& h
 let d:=q >>>1 ^^^ q
 change m &&& (d ^^^ (d >>>18) ^^^ b ^^^ m)=_
 have xy (x y:Nat):a <<< (x+y) >>> y=a <<< x:=by
  rw [Nat.shiftLeft_add,Nat.shiftLeft_shiftRight]
 have yx (x y:Nat):a <<< x >>> (x+y)=a >>> y:=by
  rw [Nat.shiftRight_add,Nat.shiftLeft_shiftRight]
 simp only [d,q,h,advance,mix,flux,Nat.zero_xor,Nat.shiftRight_xor_distrib,
  Nat.shiftLeft_and_distrib,Nat.shiftRight_and_distrib,← Nat.shiftLeft_add,← Nat.shiftRight_add,
  show (1:Nat)+18=19 by rfl,Nat.shiftLeft_shiftRight,
  show a <<<19 >>>1=a <<<18 from xy 18 1,
  show a <<<19 >>>18=a <<<1 from xy 1 18,
  show a <<<18 >>>1=a <<<17 from xy 17 1,
  show a <<<1 >>>18=a >>>17 from yx 1 17,
  show a <<<17 >>>18=a >>>1 from yx 17 1]
 ac_rfl
end ABr.EGrid
namespace ABr.EGrid
open ABit ACmp
lemma stack_bit (f:Nat->Nat) (b m t k:Nat) (ht:t< m) (hk:k<324):
  (stack f b m).testBit (325*t+k)=(f (b+t)).testBit k:=by
 induction m generalizing b t with
 | zero => omega
 | succ m ih =>
  have hlo:f b%2^324<2^325:=
   Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 324)) (by decide +kernel)
  rw [stack,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.mul_comm _ (2^325),
   Nat.testBit_two_pow_mul_add _ hlo]
  cases t with
  | zero =>
   rw [if_pos (by omega),Nat.testBit_mod_two_pow,Nat.mul_zero,Nat.zero_add,
    decide_eq_true hk,Bool.true_and,Nat.add_zero]
  | succ t =>
   rw [if_neg (by omega),show 325*t.succ+k-325=325*t+k by omega,
    ih _ _ (by omega),show b+1+t=b+t.succ by omega]
def straight (q:Nat):Nat->(Nat × Nat) × Nat:=
 Nat.rec (motive:=fun _ => (Nat × Nat) × Nat)
  ((mask q,0),0)
  (fun j x =>
   let z:=Nat.xor (rapid (mask q) x.1.1 x.1.2) (drive q j)
   ((x.1.2,z),Nat.add (Nat.shiftLeft (Nat.mod z (Nat.shiftLeft 1 324)) (Nat.mul j 325)) x.2))
def full (q:Nat):=straight q (cut q+per q)
def quickPeriod (q:Nat):Bool:=
 let a:=(full q).1
 let b:=(straight q (cut q)).1
 a.1 == b.1&&a.2 == b.2
lemma straight_eq (q n:Nat):
  straight q n=(trajectory (mask q) (drive q) n,stack (state q) 0 n):=by
 induction n with
 | zero => rfl
 | succ n ih =>
  let p:=straight q n
  let z:=rapid (mask q) p.1.1 p.1.2 ^^^ drive q n
  change ((p.1.2,z),((z%(1 <<<324)) <<< (n*325))+p.2)=_
  dsimp only [z,p]
  rw [rapid_eq,ih,stack_append,Nat.zero_add]
  rfl
lemma quickPeriod_eq (q:Nat):quickPeriod q=periodic q:=by
 simp only [quickPeriod,full,straight_eq,periodic,repeats]
def movie (q:Nat):Wave:=
 ⟨325*cut q,325*per q,(full q).2⟩
lemma movie_bit (q:Nat) (hp:periodic q=true) (hl:0< per q)
  (t k:Nat) (hk:k<324):
  (movie q).bit (325*t+k)=(state q t).testBit k:=by
 refine of_period (H:=cut q) hl (fun u => (movie q).bit (325*u+k)=(state q u).testBit k)
  ?_ ?_ t
 · intro u hu
   have hi:(if 325*u+k<325*cut q then 325*u+k else
     325*cut q+(325*u+k-325*cut q)%(325*per q))=325*u+k:=by
    split
    · rfl
    · rw [Nat.mod_eq_of_lt (show 325*u+k-325*cut q<325*per q by omega)]
      omega
   unfold movie
   simp only [Wave.bit,hi]
   rw [full,straight_eq]
   exact (stack_bit (state q) 0 _ _ k hu hk).trans (by rw [Nat.zero_add])
 · intro u hu he
   rw [show 325*(u+per q)+k=325*u+k+325*per q by omega,
    Wave.periodic _ (show (movie q).cut<=325*u+k by change 325*cut q<= _;omega)
     (show (movie q).period ∣ 325*per q from Nat.dvd_refl _),
    state_periodic hp _ (by omega),he]
def blank:Wave:=⟨0,650,lowMask 324⟩
lemma blank_bit (t k:Nat) (hk:k<324):
  blank.bit (325*t+k)=decide (t%2=0):=by
 simp only [blank,Wave.bit,Nat.not_lt_zero,if_false,Nat.sub_zero,Nat.zero_add,lowMask_bit]
 by_cases h:t%2=0
 · rw [decide_eq_true h,decide_eq_true (by omega)]
 · rw [decide_eq_false h,decide_eq_false (by omega)]
def canon (id:Nat) (f:Nat->Nat):=
 match id*1 with
 | 0 => f 0
 | k+1 => f (k+1)
lemma canon_eq (id:Nat) (f:Nat->Nat):canon id f=f id:=by
 cases id<;>simp [canon]
def imageRaw (id:Nat) (u:Int) (n:Nat):Nat:=
 (wallJoin blank (325*(32*(1+u+ADfa.depth id)).toNat) (movie (record id))).word (325*n)
def image (id:Nat) (u:Int) (n:Nat):Nat:=canon id (fun j => imageRaw j u n)
lemma image_bit (id:Nat) (u:Int) (n t:Nat) (r c:Int)
  (hp:periodic (record id)=true) (hper:0< per (record id))
  (hu:ADfa.Off u) (ht:t< n)
  (hr:0<= r) (hr':r<=17) (hc:0<= c) (hc':c<=17):
  (image id u n).testBit (slot t r c) =
   point id ((t:Int)-32*(1+u+ADfa.depth id)) r c:=by
 rw [image,canon_eq]
 have hd:=ADfa.depth_bound id
 unfold ADfa.Off at hu
 let lag:=32*(1+u+ADfa.depth id)
 let k:=18*r.toNat+c.toNat
 have hk:k<324:=by unfold k;omega
 have hlag:0<= lag:=by unfold lag;omega
 have hev:lag%2=0:=by unfold lag;omega
 change (wallJoin blank (325*lag.toNat) (movie (record id)) |>.word (325*n)).testBit
  (325*t+k)=point id ((t:Int)-lag) r c
 rw [Wave.word_bit _ (by change 0<325*per (record id);omega) _ _ (by omega),
  wallJoin_bit _ _ _ (by decide),point]
 by_cases h:(t:Int)< lag
 · rw [if_pos (by omega),if_pos (by omega),blank_bit _ _ hk]
   exact decide_eq_decide.mpr (by omega)
 · rw [if_neg (by omega),if_neg (by omega),
    show 325*t+k-325*lag.toNat=325*((t:Int)-lag).toNat+k by omega,
    movie_bit _ hp hper _ _ hk]
   rfl
end ABr.EGrid
namespace ABr.EGrid
open ACmp ADfa
def triple {α:Type} (op:α->α->α) (f:Int->α):α:=
 op (op (f (-1)) (f 0)) (f 1)
lemma triple_ok {f:Int->Bool} (ok:triple Bool.and f=true) (u:Int) (hu:Off u):
  f u=true:=by
 simp only [triple,Bool.and_eq_true] at ok
 unfold Off at hu
 rcases (show u=-1\/u=0\/u=1 by omega) with rfl|rfl|rfl
 · exact ok.1.1
 · exact ok.1.2
 · exact ok.2
def tick (u:Int) (id:Nat):Nat:=
 (32*(1+u+depth id)).toNat+cut (record id)
def combine (x y:Nat × Nat):Nat × Nat:=
 (max x.1 y.1,Nat.lcm x.2 y.2)
def span (q:Nat):Nat × Nat:=
 triple combine fun u => triple combine fun v =>
  let id:=snap q u v
  if id=2\/id=65535 then (0,1) else (tick u id,per (record id))
def timed (u:Int) (id H L:Nat):Bool:=
 if id=2\/id=65535 then true
 else quickPeriod (record id)&&decide
  (0< per (record id)/\per (record id) ∣ L/\tick u id<= H)
def tickCheck (u:Int) (id H L:Nat):Bool:=
 match id*1 with
 | 0 => timed u 0 H L
 | m+1 => timed u (m+1) H L
def periodOK (q H L:Nat):Bool:=
 triple Bool.and fun u => triple Bool.and fun v => tickCheck u (snap q u v) H L
lemma periodOK_spec {q H L:Nat} (ho:periodOK q H L=true)
  (u v:Int) (hu:Off u) (hv:Off v) (h2:snap q u v≠2) (h65535:snap q u v≠65535):
  let id:=snap q u v
  periodic (record id)=true/\0< per (record id)/\per (record id) ∣ L /\
   (32*(1+u+depth id)).toNat+cut (record id)<= H:=by
 have he:∀ id,tickCheck u id H L=timed u id H L:=by
  intro id
  cases id<;>simp [tickCheck]
 have hz:tickCheck u (snap q u v) H L=true:=triple_ok (triple_ok ho u hu) v hv
 rw [he,timed,if_neg (by omega),quickPeriod_eq,Bool.and_eq_true,decide_eq_true_eq] at hz
 exact hz
end ABr.EGrid
namespace ABr.EGrid
open ADfa ABit
def gmbox:Nat:=0x1fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe
def gmlow:Nat:=0x1fffe7fff9fffe7fff9fffe7fff9fffe000000000000000000000000000000000000000000000
def gmhigh:Nat:=0x7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe
def gmlast:Nat:=0x3ffe0fff83ffe0fff83ffe0fff83ffe0fff83ffe0fff83ffe0fff83ffe0fff83ffe0fff83ffe
def gmdiag:Nat:=0xfffe1fff83ffe07ff80ffe01ff803fe007f800fe001f8003e00078000e000180002000000000
def gmnear:Nat:=0x1fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff9fffe7fff8fffe
def gmnorth:Nat:=0x1fffe
def gmsouth:Nat:=0x7fff80000000000000000000000000000000000000000000000000000000000000000000
def gmwest:Nat:=0x2000080002000080002000080002000080002000080002000080002000080002000080002
def gmeast:Nat:=0x10000400010000400010000400010000400010000400010000400010000400010000400010000
abbrev Bands (r c:Nat):=
 let i:=18*r+c
 gmbox.testBit i=true /\
 gmlow.testBit i=decide (10<= r) /\
 gmhigh.testBit i=decide (r<=15) /\
 gmlast.testBit i=decide (c<=13) /\
 gmdiag.testBit i=decide (c+1<= r) /\
 gmnear.testBit i=decide (c+1<= r+16) /\
 gmnorth.testBit i=decide (r=0) /\
 gmsouth.testBit i=decide (r=15) /\
 gmwest.testBit i=decide (c=1) /\
 gmeast.testBit i=decide (c=16)
lemma bands_ok:∀ r:Fin 17,∀ c:Fin 16,Bands r.val (c.val+1):=by
 decide +kernel
def guarded (q:Nat) (a b:Int) (erase:Nat):Nat:=
 if snap q a b=2\/snap q a b=65535 then gmbox ^^^ erase else gmbox
def gateMask (q:Nat):Nat:=
 let g:=ctr q
 let l:=g.dc 0
 let d:=g.dr 16
 guarded q 0 0 gmbox &&&
 (if g.h0 then gmlow else gmbox) &&&
 (if g.h1 then gmbox else gmhigh) &&&
 (if g.i1 then gmlast else gmbox) &&&
 (if g.f<=0 then gmdiag else if g.f=1 then gmnear else gmbox) &&&
 guarded q (-1) 0 gmnorth &&& guarded q d 0 gmsouth &&&
 guarded q 0 l gmwest &&& guarded q 0 1 gmeast &&&
 guarded q (-1) l (gmnorth &&& gmwest) &&&
 guarded q (-1) 1 (gmnorth &&& gmeast) &&&
 guarded q d l (gmsouth &&& gmwest) &&&
 guarded q d 1 (gmsouth &&& gmeast)
def gate (q n:Nat):Nat:=
 reps 325 n*(gateMask q%(1 <<<325))
lemma guarded_bit {q p:Nat} (hp:gmbox.testBit p=true)
  (a b:Int) (erase:Nat)
  (h:erase.testBit p=true->snap q a b≠2/\snap q a b≠65535):
  (guarded q a b erase).testBit p=true:=by
 rw [guarded]
 split
 · rename_i hs
   have he:erase.testBit p=false:=by
    cases hc:erase.testBit p with
    | false => rfl
    | true => have hh:=h hc;omega
   rw [Nat.testBit_xor,he,hp]
   rfl
 · exact hp
lemma gateMask_bit {q:Nat} {r c:Int} (hr:cellRange (ctr q) r c)
  (hsp:¬ Special (ctr q) r c) (hcl:clean q r c):
  (gateMask q).testBit (18*r.toNat+c.toNat)=true:=by
 let g:=ctr q
 obtain ⟨r0,r1,c0,c1,_,r2,_,_,_⟩:=hr
 change ¬ Special g r c at hsp
 unfold Special at hsp
 have ge (h:g.h0=true):10<= r:=by
  apply Classical.byContradiction;intro w
  exact hsp (.inl ⟨h,by omega⟩)
 have gi (h:g.i1=true):c<=13:=by
  apply Classical.byContradiction;intro w
  exact hsp (.inr (.inr (.inr (.inl ⟨h,by omega⟩))))
 have r3:r<=16:=by
  cases hh:g.h1 with
  | false => have ht:=r2 hh;omega
  | true =>
   apply Classical.byContradiction;intro w
   exact hsp (.inr (.inl ⟨hh,by omega⟩))
 have c2:1<= c:=by omega
 have hh:=bands_ok ⟨r.toNat,by omega⟩ ⟨c.toNat-1,by omega⟩
 simp only [Bands,show c.toNat-1+1=c.toNat by omega] at hh
 obtain ⟨hb,hlo,hhi,hls,hd,hf,hn,hs,hw,he⟩:=hh
 have hrc:g.dr r=0:=by
  unfold Shape.dr
  rw [if_neg (by omega)]
  apply if_neg
  intro h
  have ht:=r2 h.2
  omega
 have hcc:g.dc c=0:=by unfold Shape.dc;split<;>first | omega | split<;>omega
 have hmid:=hcl 0 0 (by unfold Off;omega) (by unfold Off;omega)
 change snap q (g.dr _) (g.dc _)≠2/\snap q (g.dr _) (g.dc _)≠65535 at hmid
 simp only [Int.add_zero,hrc,hcc] at hmid
 have gd (a b u v:Int) (hu:Off u) (hv:Off v)
   (ha:g.dr (r+u)=a) (hb':g.dc (c+v)=b):
   snap q a b≠2/\snap q a b≠65535:=by
  rw [← ha,← hb']
  exact hcl _ _ hu hv
 let p:=18*r.toNat+c.toNat
 have h₀:(if g.h0 then gmlow else gmbox).testBit p=true:=by
  unfold p
  split
  · rename_i h
    have ht:=ge h
    exact hlo.trans (decide_eq_true (by omega))
  · exact hb
 have h₁:(if g.h1 then gmbox else gmhigh).testBit p=true:=by
  unfold p
  split
  · exact hb
  · rename_i h
    have ht:=r2 ((show ∀ b:Bool,b≠true->b=false from by decide) g.h1 h)
    exact hhi.trans (decide_eq_true (by omega))
 have h₂:(if g.i1 then gmlast else gmbox).testBit p=true:=by
  unfold p
  split
  · rename_i h
    have ht:=gi h
    exact hls.trans (decide_eq_true (by omega))
  · exact hb
 have h₃:(if g.f<=0 then gmdiag else if g.f=1 then gmnear else gmbox).testBit p=true:=by
  unfold p
  split
  · exact hd.trans (decide_eq_true (by omega))
  split
  · exact hf.trans (decide_eq_true (by omega))
  · exact hb
 have o:Off 0:=by unfold Off;omega
 have m:Off (-1):=by unfold Off;omega
 have a:Off 1:=by unfold Off;omega
 have h0:g.dr (r+0)=0:=by rw [Int.add_zero,hrc]
 have k0:g.dc (c+0)=0:=by rw [Int.add_zero,hcc]
 have hN (e:r.toNat=0):g.dr (r+(-1))=-1:=by
  rw [show r+(-1)=-1 by omega];rfl
 have hS (e:r.toNat=15):g.dr (r+1)=g.dr 16:=by rw [show r+1=16 by omega]
 have hW (e:c.toNat=1):g.dc (c+(-1))=g.dc 0:=by rw [show c+(-1)=0 by omega]
 have hE (e:c.toNat=16):g.dc (c+1)=1:=by
  rw [show c+1=17 by omega];rfl
 change (gateMask q).testBit p=true
 simp only [gateMask,Nat.testBit_and,Bool.and_eq_true]
 refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,h₀⟩,h₁⟩,h₂⟩,h₃⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
 · exact guarded_bit hb _ _ _ (fun _ => hmid)
 all_goals
  apply guarded_bit hb
  simp only [Nat.testBit_and,hn,hs,hw,he,Bool.and_eq_true,decide_eq_true_eq]
 · exact fun e => gd _ _ _ _ m o (hN e) k0
 · exact fun e => gd _ _ _ _ a o (hS e) k0
 · exact fun e => gd _ _ _ _ o m h0 (hW e)
 · exact fun e => gd _ _ _ _ o a h0 (hE e)
 · exact fun e => gd _ _ _ _ m m (hN e.1) (hW e.2)
 · exact fun e => gd _ _ _ _ m a (hN e.1) (hE e.2)
 · exact fun e => gd _ _ _ _ a m (hS e.1) (hW e.2)
 · exact fun e => gd _ _ _ _ a a (hS e.1) (hE e.2)
lemma gate_bit {q:Nat} {r c:Int} (hr:cellRange (ctr q) r c)
  (hsp:¬ Special (ctr q) r c) (hcl:clean q r c) (_hs:¬ localSame (ctr q) r c)
  (n t:Nat) (ht:t< n):(gate q n).testBit (slot t r c)=true:=by
 have hb:=gateMask_bit hr hsp hcl
 unfold cellRange at hr
 have hsmall:18*r.toNat+c.toNat<325:=by omega
 rw [gate,cycle_bit (by decide) (by
  rw [Nat.shiftLeft_eq,Nat.one_mul]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)) n _ (by unfold slot;omega)]
 rw [slot,show (325*t+(18*r.toNat+c.toNat))%325=18*r.toNat+c.toNat by omega,
  Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,decide_eq_true hsmall,Bool.true_and]
 exact hb
end ABr.EGrid
namespace ABr.EGrid
open ADfa ABit ACmp Front137
lemma ordinary {q:Nat} {r c u v:Int}
  (hr:cellRange (ctr q) r c) (hs:¬ Special (ctr q) r c)
  (hu:Off u) (hv:Off v):
  eMat q r c u v =
   let g:=ctr q
   let a:=g.dr (r+u)
   let b:=g.dc (c+v)
   let id:=snap q a b
   SigE.point id (r+u-16*a) (c+v-16*b) (32*(1+a+depth id)):=by
 unfold cellRange at hr
 unfold Special at hs
 unfold Off at hu hv
 have h1:¬((ctr q).i0=true/\c+v=-1):=by omega
 have h2:¬((ctr q).h1=true/\r+u=18):=by
  intro h
  exact hs (.inr (.inl ⟨h.1,by omega⟩))
 have h3:¬((ctr q).i1=true/\c+v=15):=by
  intro h
  exact hs (.inr (.inr (.inr (.inl ⟨h.1,by omega⟩))))
 have h4:¬((ctr q).h0=true/\r+u<=8):=by
  intro h
  exact hs (.inl ⟨h.1,by omega⟩)
 simp only [eMat,eAt,if_neg h1,if_neg h2,if_neg h3,if_neg h4]
 rw [if_neg (by omega)]
lemma grid_negative {q:Nat} {r c t:Int} (hr:cellRange (ctr q) r c)
  (hs:¬ Special (ctr q) r c) (ht:t<0):EStencil (eMat q r c) t:=by
 have read (u v s:Int) (hu:Off u) (hv:Off v) (hn:s<0\/u=0/\s<32):
   (eMat q r c u v).get s=B s:=by
  rw [ordinary hr hs hu hv]
  let a:=(ctr q).dr (r+u)
  let b:=(ctr q).dc (c+v)
  have ha:-1<= a/\(u=0->0<= a):=by
   have h0:=hr.1
   unfold a Shape.dr
   split<;>first | omega | split<;>omega
  have hd:=depth_bound (snap q a b)
  change point (snap q a b) (s-32*(1+a+depth (snap q a b))) (r+u-16*a) (c+v-16*b)=B s
  rw [point,if_pos (by omega)]
  exact B_same (s:=s-32*(1+a+depth (snap q a b))) (z:=s) (by omega)
 have hz:Off 0:=by unfold Off;decide
 have hp:Off 1:=by unfold Off;decide
 have hm:Off (-1):=by unfold Off;decide
 have get (u v:Int) (hu:Off u) (hv:Off v):=read u v t hu hv (Or.inl ht)
 simp only [EStencil,stn,Int.zero_sub,Int.zero_add]
 rw [get _ _ hm hm,get _ _ hm hz,get _ _ hm hp,get _ _ hz hm,get _ _ hz hz,
  get _ _ hz hp,get _ _ hp hm,get _ _ hp hz,get _ _ hp hp,
  read 0 0 (t+1) hz hz (by omega),read 0 0 (t+2) hz hz (by omega),
  B_same (s:=t+2) (z:=t) (by omega),B_opp (s:=t+1) (z:=t) (by omega)]
 cases B t<;>rfl
end ABr.EGrid
namespace ABr.EGrid
open ADfa ABit ACmp
def table (q n:Nat) (u v:Int):Nat:=
 let id:=snap q u v
 if id=2\/id=65535 then 0 else image id u n
def matrix (q n:Nat) (u v:Int):Nat:=
 patch (table q n) (ctr q) n u v
def gridOK (q n:Nat):Bool:=
 let a:=matrix q (n+2)
 let z:=a 0 0
 let out:=flux (a (-1) (-1)) (a (-1) 0) (a (-1) 1)
  (a 0 (-1)) z (a 0 1) (a 1 (-1)) (a 1 0) (a 1 1) (z >>>325)
 let m:=gate q n
 (((z >>>650) ^^^ out) &&& m) == m
def certified (q:Nat):Bool:=
 if snap q 0 0=2\/snap q 0 0=65535 then true else
  let z:=span q
  decide (0< z.2)&&periodOK q z.1 z.2&&gridOK q (z.1+z.2)
lemma bit_matrix {q n t H L:Nat} {r c u v:Int}
  (hr:cellRange (ctr q) r c) (hs:¬ Special (ctr q) r c) (hcl:clean q r c)
  (hp:periodOK q H L=true) (ht:t< n) (hu:Off u) (hv:Off v):
  (matrix q n u v).testBit (slot t r c)=(eMat q r c u v).get t:=by
 obtain ⟨ha,hb,h₁,h₂,h₃,h₄⟩:=to_inner hr hs hu hv
 obtain ⟨h2,h65⟩:=hcl u v hu hv
 obtain ⟨per,pos,_,_⟩:=periodOK_spec hp _ _ ha hb h2 h65
 rw [matrix,bit_patch _ ht hr hs hu hv,ordinary hr hs hu hv]
 simp only [table,if_neg (not_or.mpr ⟨h2,h65⟩),SigE.get]
 exact image_bit _ _ _ _ _ _ per pos ha ht h₁ h₂ h₃ h₄
lemma grid_prefix {q n t H L:Nat} {r c:Int}
  (hr:cellRange (ctr q) r c) (hs:¬ Special (ctr q) r c) (hcl:clean q r c)
  (hns:¬ localSame (ctr q) r c) (hp:periodOK q H L=true)
  (ok:gridOK q n=true) (ht:t< n):EStencil (eMat q r c) t:=by
 let a:=matrix q (n+2)
 let k:=slot t r c
 have ha {u v:Int} (hu:Off u) (hv:Off v):
   (a u v).testBit k=(eMat q r c u v).get t:=
  bit_matrix hr hs hcl hp (by omega) hu hv
 rw [gridOK,beq_iff_eq] at ok
 have eq:=congrArg (fun y:Nat => y.testBit k) ok
 have hg:(gate q n).testBit k=true:=gate_bit hr hs hcl hns n t ht
 have h1:325+k=slot (t+1) r c:=by unfold k slot;omega
 have h2:650+k=slot (t+2) r c:=by unfold k slot;omega
 have e0:Off 0:=by unfold Off;decide
 have ep:Off 1:=by unfold Off;decide
 have en:Off (-1):=by unfold Off;decide
 simp only [Nat.testBit_and,hg,Bool.and_true,Nat.testBit_xor,Nat.testBit_shiftRight,h2] at eq
 have aux:∀ x y:Bool,(x^^y)=true->x=!y:=by decide
 have out:=aux _ _ eq
 rw [flux_bit,Nat.testBit_shiftRight,h1,bit_matrix hr hs hcl hp (show t+2< n+2 by omega) e0 e0,
  bit_matrix hr hs hcl hp (show t+1< n+2 by omega) e0 e0,
  ha en en,ha en e0,ha en ep,ha e0 en,ha e0 e0,ha e0 ep,ha ep en,ha ep e0,ha ep ep] at out
 simpa only [EStencil,stn,Int.zero_add,Int.zero_sub,Int.natCast_add,Int.natCast_one,
  show (↑(2:Nat):Int)=2 by rfl] using out
end ABr.EGrid
namespace ABr.EGrid
open ADfa ABit ACmp
lemma grid_period {q H L t:Nat} {r c:Int}
  (hr:cellRange (ctr q) r c) (hs:¬ Special (ctr q) r c) (hcl:clean q r c)
  (hp:periodOK q H L=true) (ht:H<= t)
  (he:EStencil (eMat q r c) t):EStencil (eMat q r c) (t+L:Nat):=by
 unfold EStencil at he ⊢
 refine stencil_move ?_ he
 intro z u v hz _ hu hv
 obtain ⟨ha,hb,h₁,h₂,h₃,h₄⟩:=to_inner hr hs hu hv
 obtain ⟨h2,h65⟩:=hcl u v hu hv
 obtain ⟨per,pos,dvd,hcut⟩:=periodOK_spec hp _ _ ha hb h2 h65
 let a:=(ctr q).dr (r+u)
 let b:=(ctr q).dc (c+v)
 let id:=snap q a b
 let lag:=32*(1+a+depth id)
 have ok:ptOK id (r+u-16*a) (c+v-16*b) lag=true:=by
  rw [ptOK,Bool.and_eq_true,decide_eq_true_eq]
  have hd:=depth_bound id
  unfold lag a b
  unfold Off at ha
  exact ⟨per,pos,by omega,by omega⟩
 simp only [Int.zero_add,ordinary hr hs hu hv,SigE.get]
 rw [show (↑(t+L:Nat):Int)+z=↑(t+z.toNat+L:Nat) by omega,
  show (↑t:Int)+z=↑(t+z.toNat:Nat) by omega,← eWave_get _ _ _ _ ok,
  ← eWave_get _ _ _ _ ok]
 exact Wave.periodic _ (Nat.le_trans hcut (by omega)) dvd
lemma testedMain_of_checked (ok:∀ q,q<1469->certified q=true):TestedMain:=by
 intro q hq h2 h65 r c hr hcl hns hs t
 by_cases ht:t<0
 · exact grid_negative hr hs ht
 have hc:=ok q hq
 simp only [certified,if_neg (not_or.mpr ⟨h2,h65⟩),Bool.and_eq_true,decide_eq_true_eq] at hc
 obtain ⟨⟨hL,hp⟩,hg⟩:=hc
 rw [← Int.toNat_of_nonneg (show 0<= t by omega)]
 exact of_period (H:=(span q).1) hL (fun n => EStencil (eMat q r c) n)
  (fun _ ht => grid_prefix hr hs hcl hns hp hg ht)
  (fun _ ht => grid_period hr hs hcl hp ht) _
end ABr.EGrid
namespace ABr.EGrid
open ADfa.Pck
def perm (n:Nat):Nat:=(0x50aa1141e5bcb59692ce594ab83d0760e40880efedfd3f97eefd9fabf47e6fc5f83ef7dcfb5f63eb7d4fa5f43e76eeda1b3b666c6d85b035f6acd41a7b4e69ad31a5b4a68ed15a2343684d05a033f65c9dd3b2754260881082003e0700b0150240300580a01201801000b556a6d45a7b4d696c5d8aa7d4f69c537a6b4d298d30a5d4b69652ba554a693d26a4b49290519a3145e8b515a2944e8950493b27248c9091f23a46c8c91722a44c8890f21a3c4778ed1d62a4538a51462844f89d1362644a88f11a22c448810fe1cc3886f0da1a4338650c61842f85d0b61641b7b4f65c13105e8bcd5ca5139c734c9992b796eacfd9eb3b61ec2d8492f20e4033d676ce59b33165ecb5762eb5d48d91aa344648c517a2e45688d0e21a43085d0b2144248450820f41c83505a0a40e81902a04404614c21812604bc9712d2584a89412724c492d94e59c73666b4ce99b33263cc598930e614c19812fe5f4bd979292514a193f2123846f8dd1b62f45d8b916e25c49878f39c9b92722e3dc738d718e2dc5389710e01bf37d35069cd31a534868cd11702de5b8b29632c4534a614b29415c2a8540a614828da0b2f5beaa550a9d536a5d49a85506a053fa5f4868fd1ea3b4728dd1aa234422443b874e69ccb9863ac598ab0f5b6b6968a744e69c13726b494925241fa3ee7d8fa9dc3b6768ec9d83ae758ea9cc396728e49c2382700df9be37a6f0dd9b93706d4da1b33646c4d81061fc3c4778ee1da3b0758e01be3746e0db1b43646c0d71ac3546a0d31a433c670cd19831c630c518830c610c11802dc5b0b58d319e32c628c31822fc5a8b315a1ab1a632c5189b0c482750e99d039e720e39c43866bcd71ad3586acd518730c60ca28e91cc3945f8be1762e8579ff3fc7f4fd9f93f078cf11e13746dcdb199330654bb9762ea5d0b99722e25b4b59162264488610a2124208390520840c811012003fc7d8f91f03dc7b0f51e83cc710e11bc344680cb194324640b41662c8588b015c2b0558aa1522a04b89512824c490910e81c8388700de1b83606b0d41a4340670cd2e65c4b69632c257cae95b2b2553796f0dd9bab746e6dc9b8b656c8d89af35d6b8d6dad3596b0d5daab546a6d49a8b49690d199f33a670cdd9a333664cc11621942b6c6d858fb1d626c4544a874f29dd3aa7341681d02a0326e4d43e87b0ae1542985109e0d41982d046083a273ee55ca37c624c457caf85eebd97aaf25e2bc177aee5dab2964ac858eb0960ac057eae95c2b7566ac157aae55aab155aaa552aa153aa654aa9151aa2542a814fa9e53aa714da9852ea5149a92522a414628b5129a4e31c532063cc718d31862cc51893105a0b31602ba570ad95a2b2560ab9562aa550a8950b736e2d65abb4768ac8d64a4748a7b4f5995326534a38d119a324638b1155f33e57c4f85f03df7bcf75edbd87aef59eabd47a6f49e8bd079ef35e63cb794f25e1bc275aeadd53a9750e9dd33a5748e8dd0ba073ce75ce39b72ee59c838770ce15c2383702dfd7eafa4ae95129a4f49c9352624b3e47c4f71ed3d87acca1912d85a8b49672c8584af95e2a6548a494828e518a2143284504a013f27c4f49c13726c4d6dddb5b696cecd599b2b652c3583b05606b9d6cacd57aae5069f93ee7d4f99f13de7a4f39e53c6784ef9dd3b6764eb9d53a6744e79cd392714e19c137e6f4dd9b936e6d4d89af35269cd29a334267cc898d2a6544a794b2824b49392520a40c7f8fd1f63e47b8f51e63a4738e51c635c6a78cf15e23c1780efddf3bd758c7d85a034007a4f31e53c8600be93a2724d0999322624ac949252464889092023c4608810f21c434858fd1f83e83d0790f01dc3b06d848dedbd29652aa013fa7d4608750ddb6b5f6bad6da4b37582afd36a674ca87d0ea1b43285d09a013fe7f4cb8d909a12c238450861041f83105e0ac1482704a07c0e81b03205c0a81301a02c0480700a00c007feff9febfc7f0fc9f23e37b8f21e3b27640c794d29951ea3946a8850ea1942a84506a0940a7e4f89ed3d2794f099932a5a4b29592a9f43e67c0f79ea29e5389e13b223662c858db195fabed7caf75eabcd78aef5dabad74ae55c6b856dad75aab4d68acf596b1d62ac3576add5aab3562abd56aab54ea9551a9f532a5548a8f51aa2d2897710e21441778eeddd3b9770edddb3b5768ecdd93b1760ebdd732c656ca994b2864cc9592323644c8584307608b85702df5bcb756e2d75a6b3d672cd598b2d632c5588b0d5f2bd578aed5b2b5568ac93926f4da9b1342674c898d312614c097d2f25d4b896d2c2524a0684d019e33a5f8bd97a09e1342604b0941242103f07d686cb593b25602bfcfd9752664c4858aec718db1862ec2583305606c0980b005febf97e2fb5b2b616b2d55a8b49682b15149c53524748c915222434848fd1f23d4788ed1d23947077cef19c3362f45e0b91702b4518a013e2784e89c1362684c89812c214420831042044007f0fc1f03a873b6f672b74d593d2564a3706dedb9b6b6c6d6da9b4b3c66ac3986b0a5d2ba173ae65cab9171ae24808dd19a2d4548a51422744c895122224428810fa1e418825042013f87a0f39e03ba748e89a933e668cb9963045fcbe1792f047c8e91c2364688c91722a450790f01d43a0738e41c629c530a51482885089011e2384688c1162284488810e2183e87b0ca190318620c21802f85e0ba1702d85a0b21602b05009c1202384608a110218410800f41e03b0740e41c03706c0d41a0330640c41802f05c0b41602b0540a41402704c0941202303c0740d81a0320600b8140260440800f01c0340400700a01001801 >>> (11*n)) &&& 2047
def hits:Nat->Nat
 | 0 =>0
 | n+1 => hits n ||| (1 <<< perm n)
lemma hit_some (n k:Nat) (h:(hits n).testBit k=true):
  ∃ j,j< n/\perm j=k:=by
 induction n with
 | zero => simp [hits] at h
 | succ n ih =>
  rw [hits,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,
   Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · obtain ⟨j,hj,he⟩:=ih h
    exact ⟨j,by omega,he⟩
  · exact ⟨n,by omega,h⟩
lemma allHit:hits 1469=(1 <<<1469)-1:=by decide +kernel
variable (f:Nat->Bool)
def gSpan (l h:Nat):= ∀ j,l<= j->j< h->f (perm j)=true
def gCheck (l h:Nat):=allLt 8 (h-l) fun j => f (perm (l+j))
lemma passGroup {l h:Nat} (lim:h-l<=256) (ok:gCheck f l h=true):gSpan f l h:=by
 intro q hq hi
 have t:=lt_ok (d:=8) lim ok (show q-l< h-l by omega)
 simpa only [show l+(q-l)=q by omega] using t
lemma gJoin {l m h:Nat} (a:gSpan f l m) (b:gSpan f m h):gSpan f l h:=by
 intro q hq hi
 by_cases e:q< m
 · exact a _ hq e
 · exact b _ (by omega) hi
lemma ofGroups (ok:gSpan f 0 1469) (q:Nat) (hq:q<1469):f q=true:=by
 obtain ⟨j,hj,rfl⟩:=hit_some 1469 q (by
  rw [allHit,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hq])
 exact ok _ (Nat.zero_le _) hj
end ABr.EGrid
namespace ABr.EGrid
lemma group0:gSpan certified 0 172:=by
 have h0:gSpan certified 0 32:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 32 64:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 64 96:=passGroup _ (by decide) (by decide +kernel)
 have h3:gSpan certified 96 128:=passGroup _ (by decide) (by decide +kernel)
 have h4:gSpan certified 128 160:=passGroup _ (by decide) (by decide +kernel)
 have h5:gSpan certified 160 172:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ (gJoin _ (gJoin _ (gJoin _ h0 h1) h2) h3) h4) h5)
lemma group1:gSpan certified 172 255:=by
 have h0:gSpan certified 172 204:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 204 236:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 236 255:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ h0 h1) h2)
lemma group2:gSpan certified 255 271:=passGroup _ (by decide) (by decide +kernel)
lemma group3:gSpan certified 271 395:=by
 have h0:gSpan certified 271 303:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 303 335:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 335 367:=passGroup _ (by decide) (by decide +kernel)
 have h3:gSpan certified 367 395:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ (gJoin _ h0 h1) h2) h3)
lemma group4:gSpan certified 395 493:=by
 have h0:gSpan certified 395 427:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 427 459:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 459 491:=passGroup _ (by decide) (by decide +kernel)
 have h3:gSpan certified 491 493:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ (gJoin _ h0 h1) h2) h3)
lemma group5:gSpan certified 493 504:=passGroup _ (by decide) (by decide +kernel)
lemma group6:gSpan certified 504 634:=by
 have h0:gSpan certified 504 536:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 536 568:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 568 600:=passGroup _ (by decide) (by decide +kernel)
 have h3:gSpan certified 600 632:=passGroup _ (by decide) (by decide +kernel)
 have h4:gSpan certified 632 634:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ (gJoin _ (gJoin _ h0 h1) h2) h3) h4)
lemma group7:gSpan certified 634 752:=by
 have h0:gSpan certified 634 666:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 666 698:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 698 730:=passGroup _ (by decide) (by decide +kernel)
 have h3:gSpan certified 730 752:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ (gJoin _ h0 h1) h2) h3)
lemma group8:gSpan certified 752 871:=by
 have h0:gSpan certified 752 784:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 784 816:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 816 848:=passGroup _ (by decide) (by decide +kernel)
 have h3:gSpan certified 848 871:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ (gJoin _ h0 h1) h2) h3)
lemma group9:gSpan certified 871 919:=by
 have h0:gSpan certified 871 903:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 903 919:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ h0 h1)
lemma group10:gSpan certified 919 1005:=by
 have h0:gSpan certified 919 951:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 951 983:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 983 1005:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ h0 h1) h2)
lemma group11:gSpan certified 1005 1048:=by
 have h0:gSpan certified 1005 1037:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 1037 1048:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ h0 h1)
lemma group12:gSpan certified 1048 1161:=by
 have h0:gSpan certified 1048 1080:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 1080 1112:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 1112 1144:=passGroup _ (by decide) (by decide +kernel)
 have h3:gSpan certified 1144 1161:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ (gJoin _ h0 h1) h2) h3)
lemma group13:gSpan certified 1161 1234:=by
 have h0:gSpan certified 1161 1193:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 1193 1225:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 1225 1234:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ h0 h1) h2)
lemma group14:gSpan certified 1234 1296:=by
 have h0:gSpan certified 1234 1266:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 1266 1296:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ h0 h1)
lemma group15:gSpan certified 1296 1469:=by
 have h0:gSpan certified 1296 1328:=passGroup _ (by decide) (by decide +kernel)
 have h1:gSpan certified 1328 1360:=passGroup _ (by decide) (by decide +kernel)
 have h2:gSpan certified 1360 1392:=passGroup _ (by decide) (by decide +kernel)
 have h3:gSpan certified 1392 1424:=passGroup _ (by decide) (by decide +kernel)
 have h4:gSpan certified 1424 1456:=passGroup _ (by decide) (by decide +kernel)
 have h5:gSpan certified 1456 1469:=passGroup _ (by decide) (by decide +kernel)
 exact (gJoin _ (gJoin _ (gJoin _ (gJoin _ (gJoin _ h0 h1) h2) h3) h4) h5)
end ABr.EGrid
namespace ABr.EGrid
lemma groupsVerified:∀ q:Nat,q<1469->certified q=true:=
 ofGroups _ (gJoin _ (gJoin _ (gJoin _ (gJoin _ group0 group1) (gJoin _ group2 group3)) (gJoin _ (gJoin _ group4 group5) (gJoin _ group6 group7))) (gJoin _ (gJoin _ (gJoin _ group8 group9) (gJoin _ group10 group11)) (gJoin _ (gJoin _ group12 group13) (gJoin _ group14 group15))))
end ABr.EGrid
namespace ABr
open ADfa ADfa.Pck
lemma local_bounds {r c:Int} {g:Shape} (hr:cellRange g r c):
  eLow g<= c/\c<= eHigh g/\c+2-r-16*g.f<=3:=by
 rcases hr with ⟨_,_,hc,hc',_,_,hl,hh,hd⟩
 refine ⟨?_,?_,hd⟩
 · cases he:g.i0<;>simp only [eLow,he]<;>first | exact hc | exact hl he
 · cases he:g.i1<;>simp only [eHigh,he]<;>first | exact hc' | exact hh he
lemma one_works {q:Nat} {r c:Int} {f:Bool->(Int->Int->SigE)->Bool}
  (hr:cellRange (ctr q) r c) (hc:clear q r c)
  (ok:eTestOne f q r c=true):
  f (ctr q).h0 (eMat q r c)=true:=by
 have hm:Off (-1):=by unfold Off;omega
 have hp:Off 1:=by unfold Off;omega
 simpa only [eTestOne,if_pos (local_bounds hr),
  bne_iff_ne.mpr (hc _ _ hm hm),bne_iff_ne.mpr (hc _ _ hm hp),
  bne_iff_ne.mpr (hc _ _ hp hm),bne_iff_ne.mpr (hc _ _ hp hp),Bool.true_and,↓reduceIte] using ok
end ABr
namespace ABr
open ADfa ADfa.Pck
lemma has_special {g:Shape} {r c:Int} (hr:cellRange g r c) (hs:Special g r c):
  hasSpecial g=true:=by
 have hl:0<= r:=hr.1
 have hu:c<=16:=hr.2.2.2.1
 have h0:g.i0=false->1<= c:=hr.2.2.2.2.2.2.1
 simp only [hasSpecial,Bool.or_eq_true,decide_eq_true_eq]
 rcases hs with h|h|h|h|h
 · exact Or.inl (Or.inl (Or.inl (Or.inl h.1)))
 · exact Or.inl (Or.inl (Or.inl (Or.inr h.1)))
 · have hi:g.i0=true:=by cases he:g.i0<;>simp [he] at h0 ⊢<;>omega
   exact Or.inl (Or.inl (Or.inr hi))
 · exact Or.inl (Or.inr h.1)
 · exact Or.inr (by omega)
lemma allSpecial (f:Bool->(Int->Int->SigE)->Bool)
  (ok:∀ q:Nat,q<1469->specialWindow f q=true):TestedSpecial f:=by
 intro q hq hn hh r c hr hc _ hs
 have h:=ok q hq
 rw [specialWindow,if_pos ⟨hn,hh,has_special hr hs⟩] at h
 have he:=lt_ok (by decide) h (i:=r.toNat) (by have:=hr.2.1;omega)
 have ha:0<= r:=hr.1
 have hb:0<= c:=hr.2.2.1
 have hd:c<=16:=hr.2.2.2.1
 have hm:((ctr q).h0=true->8<= r)/\((ctr q).h1=false-> r<=15):=
  ⟨hr.2.2.2.2.1,hr.2.2.2.2.2.1⟩
 apply one_works hr hc
 simp only [Int.toNat_of_nonneg ha,specialRow,if_pos hm] at he
 split at he
 · have hz:=lt_ok (by decide) he (i:=c.toNat) (by omega)
   simpa only [Int.toNat_of_nonneg hb] using hz
 · rename_i hw
   rw [Bool.and_eq_true,Bool.and_eq_true] at he
   rcases hs with h1|h2|h3|⟨hi,h4⟩|h5
   · exact False.elim (hw (Or.inl h1))
   · exact False.elim (hw (Or.inr h2))
   · have hi:(ctr q).i0=true:=by
      have hb':=hr.2.2.2.2.2.2.1
      cases he:(ctr q).i0<;>simp [he] at hb' ⊢<;>omega
     simpa only [h3,if_pos hi] using he.1.1
   · have hu:=hr.2.2.2.2.2.2.2.1 hi
     rw [show c=14 by omega]
     simpa only [if_pos hi] using he.1.2
   · have hdia:=he.2
     have hd':=hr.2.2.2.2.2.2.2.2
     rw [if_pos (by omega),Bool.and_eq_true] at hdia
     rcases (show c=r+16*(ctr q).f\/c=r+16*(ctr q).f+1 by omega) with he|he
     · rw [he];exact hdia.1
     · rw [he];exact hdia.2
end ABr
namespace ABr
open ADfa.Pck
def checkedRange (l h:Nat):=
 ∀ q:Nat,l<= q->q< h->specialWindow checkPoint q=true
def checkedBlock (l h d:Nat):Bool:=
 allLt d (h-l) (fun j => specialWindow checkPoint (l+j))
lemma block_ok {l h d:Nat} (lim:h-l<=2^d)
  (hc:checkedBlock l h d=true):checkedRange l h:=by
 intro q hq hx
 have eq:=lt_ok lim hc (show q-l< h-l by omega)
 simpa only [show l+(q-l)=q by omega] using eq
lemma combine_ok {l m h:Nat} (a:checkedRange l m) (b:checkedRange m h):
  checkedRange l h:=by
 intro q hq hx
 by_cases e:q< m
 · exact a q hq e
 · exact b q (by omega) hx
end ABr
namespace ABr
lemma partial0:checkedRange 0 64:=by
 have h0:checkedRange 0 32:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h1:checkedRange 32 64:=block_ok (d:=5) (by decide) (by decide +kernel)
 exact (combine_ok h0 h1)
lemma partial64:checkedRange 64 256:=by
 have h0:checkedRange 64 96:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h1:checkedRange 96 128:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h2:checkedRange 128 160:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h3:checkedRange 160 192:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h4:checkedRange 192 224:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h5:checkedRange 224 256:=block_ok (d:=5) (by decide) (by decide +kernel)
 exact (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok h0 h1) h2) h3) h4) h5)
lemma partial256:checkedRange 256 512:=by
 have h0:checkedRange 256 288:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h1:checkedRange 288 320:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h2:checkedRange 320 352:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h3:checkedRange 352 384:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h4:checkedRange 384 416:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h5:checkedRange 416 448:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h6:checkedRange 448 480:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h7:checkedRange 480 512:=block_ok (d:=5) (by decide) (by decide +kernel)
 exact (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok h0 h1) h2) h3) h4) h5) h6) h7)
lemma partial512:checkedRange 512 1469:=by
 have h0:checkedRange 512 544:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h1:checkedRange 544 576:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h2:checkedRange 576 608:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h3:checkedRange 608 640:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h4:checkedRange 640 672:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h5:checkedRange 672 704:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h6:checkedRange 704 736:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h7:checkedRange 736 768:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h8:checkedRange 768 800:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h9:checkedRange 800 832:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h10:checkedRange 832 864:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h11:checkedRange 864 896:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h12:checkedRange 896 928:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h13:checkedRange 928 960:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h14:checkedRange 960 992:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h15:checkedRange 992 1024:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h16:checkedRange 1024 1056:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h17:checkedRange 1056 1088:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h18:checkedRange 1088 1120:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h19:checkedRange 1120 1152:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h20:checkedRange 1152 1184:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h21:checkedRange 1184 1216:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h22:checkedRange 1216 1248:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h23:checkedRange 1248 1280:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h24:checkedRange 1280 1312:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h25:checkedRange 1312 1344:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h26:checkedRange 1344 1376:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h27:checkedRange 1376 1408:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h28:checkedRange 1408 1440:=block_ok (d:=5) (by decide) (by decide +kernel)
 have h29:checkedRange 1440 1469:=block_ok (d:=5) (by decide) (by decide +kernel)
 exact (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok (combine_ok h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15) h16) h17) h18) h19) h20) h21) h22) h23) h24) h25) h26) h27) h28) h29)
end ABr
namespace ABr
lemma specialVerified:TestedSpecial checkPoint:=
 allSpecial _ (fun q hq => (combine_ok (combine_ok (combine_ok partial0 partial64) partial256) partial512) q (Nat.zero_le _) hq)
end ABr
namespace ABr
lemma profile:R137.Prof Front137.cell:=
 completeChecks ACtr.centerBG
  (checkE_of_main (EGrid.testedMain_of_checked EGrid.groupsVerified) specialVerified)
  cVerified crossVerified ACtr.completed
end ABr
theorem OMA.solution:type_of% @OMA.S_oeis_a279141.main:=by
 exact OMA.S_oeis_a279141.of_profile ABr.profile
end
