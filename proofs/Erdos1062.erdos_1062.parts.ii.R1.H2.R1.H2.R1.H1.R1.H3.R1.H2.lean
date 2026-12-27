import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Proof of OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 Erdos1062.erdos_1062.parts.ii.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2 of Erdős Problem 1062 (Part ii)
-- Credit: @wojcik-kacper
-- Proof architecture: Liam Kruer and Jensen Kohlmeyer, hexagon:2611.00774v1 (CC BY 4.0)
-- Lean 4 formalization source: miraleung/formal-conjectures-proofs/erdos-1062 (Apache-2.0)

namespace Erdos1062Closure
open scoped Classical
abbrev QRat:=Int×Nat
abbrev NRat:=Nat×Nat
def qLe (x y:QRat):Bool:=decide (x.1 * (y.2:Int) ≤ y.1 * (x.2:Int))
def qLt (x y:QRat):Bool:=decide (x.1 * (y.2:Int) < y.1 * (x.2:Int))
def qEq (x y:QRat):Bool:=decide (x.1 * (y.2:Int)=y.1 * (x.2:Int))
def qAdd (x y:QRat):QRat :=
  if x.1 == 0 then y
  else if y.1 == 0 then x
  else if x.2 == y.2 then (x.1 + y.1,x.2)
  else if x.2 % y.2 == 0 then (x.1 + y.1 * (x.2 / y.2:Nat),x.2)
  else if y.2 % x.2 == 0 then (x.1 * (y.2 / x.2:Nat) + y.1,y.2)
  else (x.1 * y.2 + y.1 * x.2,x.2 * y.2)
def qSub (x y:QRat):QRat :=
  if y.1 == 0 then x
  else if x.2 == y.2 then (x.1 - y.1,x.2)
  else if x.2 % y.2 == 0 then (x.1 - y.1 * (x.2 / y.2:Nat),x.2)
  else if y.2 % x.2 == 0 then (x.1 * (y.2 / x.2:Nat) - y.1,y.2)
  else (x.1 * y.2 - y.1 * x.2,x.2 * y.2)
def qMul (x y:QRat):QRat :=
  if x.1 == 0 || y.1 == 0 then (0,1)
  else if x.2 == 1 && y.2 == 1 then (x.1 * y.1,1)
  else (x.1 * y.1,x.2 * y.2)
def qNeg (x:QRat):QRat:=(-x.1,x.2)
def nLe (x y:NRat):Bool:=Nat.ble (x.1 * y.2) (y.1 * x.2)
def nLt (x y:NRat):Bool:=Nat.ble (x.1 * y.2 + 1) (y.1 * x.2)
def nMax (x y:NRat):NRat:=if nLe x y then y else x
def nMin (x y:NRat):NRat:=if nLe x y then x else y
def nMul (x y:NRat):NRat :=
  if x.1 == 0 || y.1 == 0 then (0,1)
  else if x.2 == 1 && y.2 == 1 then (x.1 * y.1,1)
  else (x.1 * y.1,x.2 * y.2)
def toNRat (q:QRat):NRat:=(q.1.toNat,q.2)
structure Info4 where
  a4:Int
  p4:Bool
  a4p:Int
  q4:Bool
structure Info3 where
  b3:Int
  d3:Bool
  b3p:Int
  q3:Bool
def nodeIdx (ij:Nat×Nat):Nat :=
  let s:=ij.1 + ij.2
  2 + s * (s + 1) / 2 + ij.1
def allNodes:List (Nat×Nat) :=
  [(0,0),(0,1),(1,0),(0,2),(1,1),(2,0),
   (0,3),(1,2),(2,1),(3,0),(0,4),(1,3),(2,2),(3,1),(4,0),
   (0,5),(1,4),(2,3),(3,2),(4,1),(5,0)]
def leavesOrder:List (Nat×Nat) :=
  [(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)]
def internalOrder:List (Nat×Nat) :=
  [(0,4),(1,3),(2,2),(3,1),(4,0),
   (0,3),(1,2),(2,1),(3,0),
   (0,2),(1,1),(2,0),
   (0,1),(1,0)]
def fullOrder:List (Nat×Nat):=leavesOrder++internalOrder
def vNode (ij:Nat×Nat):QRat:=(1,5 ^ ij.1 * 7 ^ ij.2)
def pow4Z (a:Int):QRat :=
  if 0 ≤ a then ((4:Int) ^ a.toNat,1) else (1,4 ^ (-a).toNat)
def pow3Z (b:Int):QRat :=
  if 0 ≤ b then ((3:Int) ^ b.toNat,1) else (1,3 ^ (-b).toNat)
def listGetD {α:Type} (l:List α) (n:Nat) (d:α):α :=
  match l,n with
  | [],_ => d
  | x :: _,0 => x
  | _ :: xs,k + 1 => listGetD xs k d
def checkXIntNode (xl xr:NRat) (ij:Nat×Nat) (i4:Info4):Bool :=
  let v:NRat:=(1,5 ^ ij.1 * 7 ^ ij.2)
  let p4l:=toNRat (pow4Z (i4.a4 + 1))
  let p4r:=toNRat (pow4Z i4.a4)
  let c1:=nLe (nMul v (p4l.2,p4l.1)) xl && nLe xr (nMul v (p4r.2,p4r.1))
  let halfP4:NRat:=(2 * p4r.1,p4r.2)
  let c2:=if i4.p4 then nLe xr (nMul v (halfP4.2,halfP4.1))
            else nLe (nMul v (halfP4.2,halfP4.1)) xl
  let p4pl:=toNRat (pow4Z (i4.a4p + 1))
  let p4pr:=toNRat (pow4Z i4.a4p)
  let v5:NRat:=(5 * v.1,v.2)
  let v4:NRat:=(4 * v.1,v.2)
  let c3:=nLe (nMul v5 (p4pl.2,p4pl.1)) xl && nLe xr (nMul v5 (p4pr.2,p4pr.1))
  let c4:=if i4.q4 then nLe (nMul v4 (p4pr.2,p4pr.1)) xl
            else nLe xr (nMul v4 (p4pr.2,p4pr.1))
  c1 && c2 && c3 && c4
def checkYIntNode (yl yr:NRat) (ij:Nat×Nat) (i3:Info3):Bool :=
  let v:NRat:=(1,5 ^ ij.1 * 7 ^ ij.2)
  let p3l:=toNRat (pow3Z (i3.b3 + 1))
  let p3r:=toNRat (pow3Z i3.b3)
  let c1:=nLe (nMul v (p3l.2,p3l.1)) yl && nLe yr (nMul v (p3r.2,p3r.1))
  let halfP3:NRat:=(2 * p3r.1,p3r.2)
  let c2:=if i3.d3 then nLe yr (nMul v (halfP3.2,halfP3.1))
            else nLe (nMul v (halfP3.2,halfP3.1)) yl
  let p3pl:=toNRat (pow3Z (i3.b3p + 1))
  let p3pr:=toNRat (pow3Z i3.b3p)
  let v5:NRat:=(5 * v.1,v.2)
  let c3:=nLe (nMul v5 (p3pl.2,p3pl.1)) yl && nLe yr (nMul v5 (p3pr.2,p3pr.1))
  let p3m2:=toNRat (pow3Z (i3.b3p - 2))
  let loThr:=nMul (5 * v.1,12 * v.2) (p3m2.2,p3m2.1)
  let hiThr:=nMul (5 * v.1,10 * v.2) (p3m2.2,p3m2.1)
  let c4:=if i3.q3 then nLe loThr yl && nLe yr hiThr
            else nLe yr loThr || nLe hiThr yl
  c1 && c2 && c3 && c4
def checkChainGo (hi prev:QRat):List QRat → Bool
  | [] => qEq prev hi
  | y :: ys => decide (0 < y.2) && qLt prev y && checkChainGo hi y ys
def checkChain (l:List QRat) (lo hi:QRat):Bool :=
  match l with
  | [] => false
  | x :: xs => decide (0 < x.2) && qEq x lo && checkChainGo hi x xs
def noEpsDep (info4:List Info4) (info3:List Info3):Bool :=
  [0,1,3,6,10,15].all fun k =>
    !((listGetD info4 k ⟨0,false,0,false⟩).q4 &&
      (listGetD info3 k ⟨0,false,0,false⟩).q3)
def xIntOk (xl xr:QRat) (i4s:List Info4):Bool :=
  decide (0 < xl.1) && decide (0 < xl.2) && decide (0 < xr.1) && decide (0 < xr.2) &&
  i4s.length == 21 && (List.range 21).all fun k =>
    checkXIntNode (toNRat xl) (toNRat xr) (listGetD allNodes k (0,0))
      (listGetD i4s k ⟨0,false,0,false⟩)
def yIntOk (yl yr:QRat) (i3s:List Info3):Bool :=
  decide (0 < yl.1) && decide (0 < yl.2) && decide (0 < yr.1) && decide (0 < yr.2) &&
  i3s.length == 21 && (List.range 21).all fun k =>
    checkYIntNode (toNRat yl) (toNRat yr) (listGetD allNodes k (0,0))
      (listGetD i3s k ⟨0,false,0,false⟩)
def xIntsSliceOk (xb:List QRat) (xi:List (List Info4)) (lo hi:QRat):Bool :=
  checkChain xb lo hi && xb.length == xi.length + 1 &&
  (List.range xi.length).all fun i => xIntOk (listGetD xb i (0,1)) (listGetD xb (i + 1) (0,1)) (listGetD xi i [])
def yIntsSliceOk (yb:List QRat) (yi:List (List Info3)) (lo hi:QRat):Bool :=
  checkChain yb lo hi && yb.length == yi.length + 1 &&
  (List.range yi.length).all fun i => yIntOk (listGetD yb i (0,1)) (listGetD yb (i + 1) (0,1)) (listGetD yi i [])
def qVal (x:QRat):ℚ:=(x.1:ℚ) / (x.2:ℚ)
def nVal (x:NRat):ℚ:=(x.1:ℚ) / (x.2:ℚ)
def scP (x y:ℚ) (p:Bool) (d:ℤ) (w:ℚ):Prop :=
  ∃ a b:ℤ,a + b + (if p then 1 else 0)=d ∧
    let t:=if p then w / 2 else w
    4 ^ a * x ≤ t∧t < 4 ^ (a + 1) * x∧3 ^ b * y ≤ t∧t < 3 ^ (b + 1) * y
def tgP (x y:ℚ) (e:Bool) (v:ℚ) (d:ℤ) (p4:Bool):Prop :=
  ∃ a b:ℤ,4 ^ a * x ≤ v∧v < 4 ^ (a + 1) * x∧3 ^ b * y ≤ v∧v < 3 ^ (b + 1) * y ∧
    p4=decide (2 * 4 ^ a * x ≤ v) ∧
    d=a + b + (if 2 * 4 ^ a * x ≤ v∧2 * 3 ^ b * y ≤ v then 1 else 0) -
      (if e=true∧(∃ i:ℤ,4 ^ i * x ≤ 5 * v∧4 * v < 4 ^ i * x) ∧
        (∃ j:ℤ,2 * 3 ^ j * y ≤ v∧5 * v < 12 * 3 ^ j * y) then 1 else 0)
def lbP (v:ℚ) (q:Bool) (a b:Bool×ℚ):ℚ :=
  max (3 / 4 * v) (max ((if q=a.1 then 4 else 6) * a.2) ((if q=b.1 then 4 else 6) * b.2))
def solP (e:Bool) (x y:ℚ):Prop :=
  ∃ s:ℕ×ℕ → Bool×ℚ,
    (∀ i j,1 ≤ i + j → i + j ≤ 5 →
      let v:ℚ:=1 / (5 ^ i * 7 ^ j); ∃ d p4,tgP x y (if i=0 then e else true) v d p4 ∧
      3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP x y (s (i,j)).1 d (s (i,j)).2 ∧
      (i + j < 5 → let a:=s (i + 1,j); let b:=s (i,j + 1); let r:=s (i,j)
        lbP v r.1 a b ≤ r.2∧(∀ w,lbP v r.1 a b ≤ w → scP x y r.1 d w → r.2 ≤ w) ∧
        (r.1≠p4 → ∀ w,lbP v p4 a b ≤ w → w ≤ v → ¬ scP x y p4 d w))) ∧
    ∃ d p4,tgP x y e 1 d p4∧∀ q w,lbP 1 q (s (1,0)) (s (0,1)) ≤ w → w ≤ 1 → ¬ scP x y q d w
lemma qLe_iff {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qLe x y=true↔qVal x ≤ qVal y:=by
  simp only [qLe,decide_eq_true_eq,qVal]
  rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]; exact_mod_cast Iff.rfl
lemma qLt_iff {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qLt x y=true↔qVal x < qVal y:=by
  simp only [qLt,decide_eq_true_eq,qVal]
  rw [div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]; exact_mod_cast Iff.rfl
lemma qEq_iff {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qEq x y=true↔qVal x=qVal y:=by
  simp only [qEq,decide_eq_true_eq,qVal]
  rw [div_eq_div_iff (by exact_mod_cast hx.ne') (by exact_mod_cast hy.ne')]; exact_mod_cast Iff.rfl
lemma qAdd_pos {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):0 < (qAdd x y).2:=by
  unfold qAdd; split_ifs <;> simp_all
lemma qAdd_val {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qVal (qAdd x y)=qVal x + qVal y:=by
  have hx0:(x.2:ℚ)≠0:=by exact_mod_cast hx.ne'
  have hy0:(y.2:ℚ)≠0:=by exact_mod_cast hy.ne'
  unfold qAdd qVal; split_ifs with h1 h2 h3 h4 h5
  · simp_all
  · simp_all
  · have:x.2=y.2:=by simpa using h3
    rw [this]; push_cast; field_simp
  · have hmul:(y.2:ℚ) * (((x.2:ℤ) / (y.2:ℤ):ℤ):ℚ)=(x.2:ℚ):=by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero (by simpa using h4)))
    push_cast; field_simp; rw [← hmul]; ring
  · have hmul:(x.2:ℚ) * (((y.2:ℤ) / (x.2:ℤ):ℤ):ℚ)=(y.2:ℚ):=by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero (by simpa using h5)))
    push_cast; field_simp; rw [← hmul]; ring
  · push_cast; field_simp
lemma qSub_pos {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):0 < (qSub x y).2:=by
  unfold qSub; split_ifs <;> simp_all
lemma qSub_val {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qVal (qSub x y)=qVal x - qVal y:=by
  have hx0:(x.2:ℚ)≠0:=by exact_mod_cast hx.ne'
  have hy0:(y.2:ℚ)≠0:=by exact_mod_cast hy.ne'
  unfold qSub qVal; split_ifs with h2 h3 h4 h5
  · simp_all
  · have:x.2=y.2:=by simpa using h3
    rw [this]; push_cast; field_simp
  · have hmul:(y.2:ℚ) * (((x.2:ℤ) / (y.2:ℤ):ℤ):ℚ)=(x.2:ℚ):=by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero (by simpa using h4)))
    push_cast; field_simp; rw [← hmul]; ring
  · have hmul:(x.2:ℚ) * (((y.2:ℤ) / (x.2:ℤ):ℤ):ℚ)=(y.2:ℚ):=by
      exact_mod_cast Int.mul_ediv_cancel' (Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero (by simpa using h5)))
    push_cast; field_simp; rw [← hmul]; ring
  · push_cast; field_simp
lemma qMul_pos {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):0 < (qMul x y).2:=by
  unfold qMul; split_ifs <;> simp_all
lemma qMul_val {x y:QRat} (hx:0 < x.2) (hy:0 < y.2):qVal (qMul x y)=qVal x * qVal y:=by
  unfold qMul qVal; split_ifs with h1 h2
  · simp only [Bool.or_eq_true,beq_iff_eq] at h1; rcases h1 with h1 | h1 <;> simp [h1]
  · simp only [Bool.and_eq_true,beq_iff_eq] at h2; simp [h2.1,h2.2]
  · push_cast; ring
lemma qNeg_pos {x:QRat} (hx:0 < x.2):0 < (qNeg x).2:=hx
lemma qNeg_val (x:QRat):qVal (qNeg x) = -qVal x:=by simp [qNeg,qVal,neg_div]
lemma nVal_nonneg (x:NRat):0 ≤ nVal x:=div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma nLe_iff {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nLe x y=true↔nVal x ≤ nVal y:=by
  simp only [nLe,Nat.ble_eq,nVal]
  rw [div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]; exact_mod_cast Iff.rfl
lemma nLt_iff {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nLt x y=true↔nVal x < nVal y:=by
  simp only [nLt,Nat.ble_eq,nVal]
  rw [div_lt_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  have h:x.1 * y.2 + 1 ≤ y.1 * x.2↔x.1 * y.2 < y.1 * x.2:=by omega
  rw [h]; exact_mod_cast Iff.rfl
lemma nMax_pos {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):0 < (nMax x y).2:=by
  unfold nMax; split_ifs <;> assumption
lemma nMax_val {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nVal (nMax x y)=max (nVal x) (nVal y):=by
  unfold nMax; split_ifs with h
  · exact (max_eq_right ((nLe_iff hx hy).mp h)).symm
  · have hlt:nVal y < nVal x:=lt_of_not_ge (fun hle => h ((nLe_iff hx hy).mpr hle))
    exact (max_eq_left hlt.le).symm
lemma nMin_pos {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):0 < (nMin x y).2:=by
  unfold nMin; split_ifs <;> assumption
lemma nMin_val {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nVal (nMin x y)=min (nVal x) (nVal y):=by
  unfold nMin; split_ifs with h
  · exact (min_eq_left ((nLe_iff hx hy).mp h)).symm
  · have hlt:nVal y < nVal x:=lt_of_not_ge (fun hle => h ((nLe_iff hx hy).mpr hle))
    exact (min_eq_right hlt.le).symm
lemma nMul_pos {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):0 < (nMul x y).2:=by
  unfold nMul; split_ifs <;> simp_all
lemma nMul_val {x y:NRat} (hx:0 < x.2) (hy:0 < y.2):nVal (nMul x y)=nVal x * nVal y:=by
  unfold nMul nVal; split_ifs with h1 h2
  · simp only [Bool.or_eq_true,beq_iff_eq] at h1; rcases h1 with h1 | h1 <;> simp [h1]
  · simp only [Bool.and_eq_true,beq_iff_eq] at h2; simp [h2.1,h2.2]
  · push_cast; ring
lemma toNRat_pos {q:QRat} (hq:0 < q.2):0 < (toNRat q).2:=hq
lemma toNRat_val {q:QRat} (hn:0 ≤ q.1):nVal (toNRat q)=qVal q:=by
  simp only [toNRat,nVal,qVal]
  have:((q.1.toNat:ℕ):ℚ)=(q.1:ℚ):=by exact_mod_cast Int.toNat_of_nonneg hn
  rw [this]
lemma listGetD_eq_getElem {α:Type} (l:List α) (n:Nat) (d:α) (hn:n < l.length) :
    listGetD l n d=l[n]:=by
  induction l generalizing n with
  | nil => simp at hn
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hn)
lemma pow4Z_pos (a:Int):0 < (pow4Z a).1∧0 < (pow4Z a).2:=by
  unfold pow4Z; split_ifs <;> refine ⟨by positivity,by positivity⟩
lemma pow4Z_val (a:Int):qVal (pow4Z a)=(4:ℚ) ^ a:=by
  unfold pow4Z qVal; split_ifs with h
  · rw [show a=(a.toNat:Int) from (Int.toNat_of_nonneg h).symm,zpow_natCast]; simp [Nat.cast_pow,Int.toNat_of_nonneg h]
  · have hneg:a = -((-a).toNat:Int):=by omega
    rw [hneg,zpow_neg,zpow_natCast]; simp [Int.toNat_of_nonneg (show 0 ≤ -a by omega)]
lemma pow3Z_pos (b:Int):0 < (pow3Z b).1∧0 < (pow3Z b).2:=by
  unfold pow3Z; split_ifs <;> refine ⟨by positivity,by positivity⟩
lemma pow3Z_val (b:Int):qVal (pow3Z b)=(3:ℚ) ^ b:=by
  unfold pow3Z qVal; split_ifs with h
  · rw [show b=(b.toNat:Int) from (Int.toNat_of_nonneg h).symm,zpow_natCast]; simp [Nat.cast_pow,Int.toNat_of_nonneg h]
  · have hneg:b = -((-b).toNat:Int):=by omega
    rw [hneg,zpow_neg,zpow_natCast]; simp [Int.toNat_of_nonneg (show 0 ≤ -b by omega)]
lemma vNode_pos (ij:Nat×Nat):0 < (vNode ij).1∧0 < (vNode ij).2:=⟨by simp [vNode],by unfold vNode; positivity⟩
lemma vNode_val (ij:Nat×Nat):qVal (vNode ij)=1 / ((5:ℚ) ^ ij.1 * (7:ℚ) ^ ij.2):=by
  simp [vNode,qVal]
lemma zpow_uniq {b:ℚ} (hb:1 < b) {v:ℚ} {n m:ℤ}
    (hn1:b ^ n ≤ v) (hn2:v < b ^ (n + 1)) (hm1:b ^ m ≤ v) (hm2:v < b ^ (m + 1)):n=m:=by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have:=zpow_le_zpow_right₀ hb.le (show n + 1 ≤ m by omega); linarith
  · have:=zpow_le_zpow_right₀ hb.le (show m + 1 ≤ n by omega); linarith
lemma nMul_inv_val {v p:NRat} (hv:0 < v.2) (hp1:0 < p.1) (hp2:0 < p.2) :
    nVal (nMul v (p.2,p.1))=nVal v / nVal p:=by
  rw [nMul_val hv hp1]; simp only [nVal]; field_simp
lemma checkXIntNode_sound {xl xr:QRat} {ij:Nat×Nat} {i4:Info4} {x:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr)
    (hchk:checkXIntNode (toNRat xl) (toNRat xr) ij i4=true) :
    let v:=qVal (vNode ij)
    (4:ℚ) ^ i4.a4 * x ≤ v∧v < (4:ℚ) ^ (i4.a4 + 1) * x ∧
    i4.p4=decide (2 * (4:ℚ) ^ i4.a4 * x ≤ v) ∧
    ((∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * v∧4 * v < (4:ℚ) ^ i * x)↔i4.q4=true):=by
  unfold checkXIntNode at hchk; simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hc1a,hc1b⟩,hc2⟩,⟨hc3a,hc3b⟩⟩,hc4⟩
  have hvp:=vNode_pos ij
  have hvn_p:(0:ℕ) < (1,5 ^ ij.1 * 7 ^ ij.2).2:=hvp.2
  have hvn_v:nVal (1,5 ^ ij.1 * 7 ^ ij.2)=qVal (vNode ij):=by simp [nVal,qVal,vNode]
  have hp4lp:=pow4Z_pos (i4.a4 + 1); have hp4rp:=pow4Z_pos i4.a4
  have hp4lv:=toNRat_val hp4lp.1.le |>.trans (pow4Z_val (i4.a4 + 1))
  have hp4rv:=toNRat_val hp4rp.1.le |>.trans (pow4Z_val i4.a4)
  have hp4plp:=pow4Z_pos (i4.a4p + 1); have hp4prp:=pow4Z_pos i4.a4p
  have hp4plv:=toNRat_val hp4plp.1.le |>.trans (pow4Z_val (i4.a4p + 1))
  have hp4prv:=toNRat_val hp4prp.1.le |>.trans (pow4Z_val i4.a4p)
  have hxlv:=toNRat_val hxl_p.1.le; have hxrv:=toNRat_val hxr_p.1.le
  have hp4l_n1:0 < (toNRat (pow4Z (i4.a4 + 1))).1:=by simp [toNRat]; omega
  have hp4r_n1:0 < (toNRat (pow4Z i4.a4)).1:=by simp [toNRat]; omega
  have hp4pl_n1:0 < (toNRat (pow4Z (i4.a4p + 1))).1:=by simp [toNRat]; omega
  have hp4pr_n1:0 < (toNRat (pow4Z i4.a4p)).1:=by simp [toNRat]; omega
  have h1a:qVal (vNode ij) / (4:ℚ) ^ (i4.a4 + 1) ≤ qVal xl:=by
    have:=(nLe_iff (nMul_pos hvn_p hp4l_n1) hxl_p.2).mp hc1a
    rwa [nMul_inv_val hvn_p hp4l_n1 hp4lp.2,hvn_v,hp4lv,hxlv] at this
  have h1b:qVal xr ≤ qVal (vNode ij) / (4:ℚ) ^ i4.a4:=by
    have:=(nLe_iff hxr_p.2 (nMul_pos hvn_p hp4r_n1)).mp hc1b
    rwa [nMul_inv_val hvn_p hp4r_n1 hp4rp.2,hvn_v,hp4rv,hxrv] at this
  have hlo:(4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij):=by
    have:x ≤ qVal (vNode ij) / (4:ℚ) ^ i4.a4:=le_trans hx_hi h1b
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hhi:qVal (vNode ij) < (4:ℚ) ^ (i4.a4 + 1) * x:=by
    have:qVal (vNode ij) / (4:ℚ) ^ (i4.a4 + 1) < x:=lt_of_le_of_lt h1a hx_lo
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hp4:i4.p4=decide (2 * (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)):=by
    have hhalf_v:nVal (2 * (toNRat (pow4Z i4.a4)).1,(toNRat (pow4Z i4.a4)).2)=2 * (4:ℚ) ^ i4.a4:=by
      have:nVal (2 * (toNRat (pow4Z i4.a4)).1,(toNRat (pow4Z i4.a4)).2)=2 * nVal (toNRat (pow4Z i4.a4)):=by
        simp [nVal]; ring
      rw [this,hp4rv]
    have hhalf_n1:0 < 2 * (toNRat (pow4Z i4.a4)).1:=by omega
    cases hb:i4.p4 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hc2
    · have:=(nLe_iff (nMul_pos hvn_p hhalf_n1) hxl_p.2).mp hc2
      rw [nMul_inv_val (p:=(2 * (toNRat (pow4Z i4.a4)).1,(toNRat (pow4Z i4.a4)).2)) hvn_p hhalf_n1 hp4rp.2,hvn_v,hhalf_v,hxlv] at this
      have hlt:qVal (vNode ij) / (2 * (4:ℚ) ^ i4.a4) < x:=lt_of_le_of_lt this hx_lo
      rw [div_lt_iff₀ (by positivity)] at hlt; exact (decide_eq_false (by linarith)).symm
    · have:=(nLe_iff hxr_p.2 (nMul_pos hvn_p hhalf_n1)).mp hc2
      rw [nMul_inv_val (p:=(2 * (toNRat (pow4Z i4.a4)).1,(toNRat (pow4Z i4.a4)).2)) hvn_p hhalf_n1 hp4rp.2,hvn_v,hhalf_v,hxrv] at this
      have hle:x ≤ qVal (vNode ij) / (2 * (4:ℚ) ^ i4.a4):=le_trans hx_hi this
      rw [le_div_iff₀ (by positivity)] at hle; exact (decide_eq_true (by linarith)).symm
  have h5v:nVal (5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)=5 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
  have h4v:nVal (4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)=4 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
  have h3a:5 * qVal (vNode ij) / (4:ℚ) ^ (i4.a4p + 1) ≤ qVal xl:=by
    have:=(nLe_iff (nMul_pos (x:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pl_n1) hxl_p.2).mp hc3a
    rwa [nMul_inv_val (v:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pl_n1 hp4plp.2,h5v,hp4plv,hxlv] at this
  have h3b:qVal xr ≤ 5 * qVal (vNode ij) / (4:ℚ) ^ i4.a4p:=by
    have:=(nLe_iff hxr_p.2 (nMul_pos (x:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1)).mp hc3b
    rwa [nMul_inv_val (v:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1 hp4prp.2,h5v,hp4prv,hxrv] at this
  have h5lo:(4:ℚ) ^ i4.a4p * x ≤ 5 * qVal (vNode ij):=by
    have:x ≤ 5 * qVal (vNode ij) / (4:ℚ) ^ i4.a4p:=le_trans hx_hi h3b
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h5hi:5 * qVal (vNode ij) < (4:ℚ) ^ (i4.a4p + 1) * x:=by
    have:5 * qVal (vNode ij) / (4:ℚ) ^ (i4.a4p + 1) < x:=lt_of_le_of_lt h3a hx_lo
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hq4:(∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * qVal (vNode ij)∧4 * qVal (vNode ij) < (4:ℚ) ^ i * x)↔i4.q4=true:=by
    have hx_pos:0 < x:=lt_trans (div_pos (by exact_mod_cast hxl_p.1) (by exact_mod_cast hxl_p.2)) hx_lo
    cases hb:i4.q4 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hc4
    · constructor
      · rintro ⟨i,hi1,hi2⟩
        have:=(nLe_iff hxr_p.2 (nMul_pos (x:=(4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1)).mp hc4
        rw [nMul_inv_val (v:=(4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1 hp4prp.2,h4v,hp4prv,hxrv] at this
        have h4le:(4:ℚ) ^ i4.a4p * x ≤ 4 * qVal (vNode ij):=by
          have h1:x ≤ 4 * qVal (vNode ij) / (4:ℚ) ^ i4.a4p:=le_trans hx_hi this
          rw [le_div_iff₀ (by positivity)] at h1; linarith
        have hi_eq:i=i4.a4p:=by
          have hhi_i:5 * qVal (vNode ij) < (4:ℚ) ^ (i + 1) * x:=by
            rw [zpow_add_one₀ (by norm_num:(4:ℚ)≠0)]; linarith
          exact zpow_uniq (b:=4) (by norm_num) (v:=5 * qVal (vNode ij) / x)
            (by rw [le_div_iff₀ hx_pos]; linarith) (by rw [div_lt_iff₀ hx_pos]; linarith)
            (by rw [le_div_iff₀ hx_pos]; linarith) (by rw [div_lt_iff₀ hx_pos]; linarith)
        subst hi_eq; linarith
      · intro h; simp at h
    · constructor
      · intro _; rfl
      · intro _
        have:=(nLe_iff (nMul_pos (x:=(4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1) hxl_p.2).mp hc4
        rw [nMul_inv_val (v:=(4 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp4pr_n1 hp4prp.2,h4v,hp4prv,hxlv] at this
        have h4lt:4 * qVal (vNode ij) < (4:ℚ) ^ i4.a4p * x:=by
          have h1:4 * qVal (vNode ij) / (4:ℚ) ^ i4.a4p < x:=lt_of_le_of_lt this hx_lo
          rw [div_lt_iff₀ (by positivity)] at h1; linarith
        exact ⟨i4.a4p,h5lo,h4lt⟩
  exact ⟨hlo,hhi,hp4,hq4⟩
lemma checkYIntNode_sound {yl yr:QRat} {ij:Nat×Nat} {i3:Info3} {y:ℚ}
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk:checkYIntNode (toNRat yl) (toNRat yr) ij i3=true) :
    let v:=qVal (vNode ij)
    (3:ℚ) ^ i3.b3 * y ≤ v∧v < (3:ℚ) ^ (i3.b3 + 1) * y ∧
    i3.d3=decide (2 * (3:ℚ) ^ i3.b3 * y ≤ v) ∧
    ((∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ v∧5 * v < 12 * (3:ℚ) ^ j * y)↔i3.q3=true):=by
  unfold checkYIntNode at hchk; simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨hc1a,hc1b⟩,hc2⟩,⟨hc3a,hc3b⟩⟩,hc4⟩
  have hvp:=vNode_pos ij
  have hvn_p:(0:ℕ) < (1,5 ^ ij.1 * 7 ^ ij.2).2:=hvp.2
  have hvn_v:nVal (1,5 ^ ij.1 * 7 ^ ij.2)=qVal (vNode ij):=by simp [nVal,qVal,vNode]
  have hp3lp:=pow3Z_pos (i3.b3 + 1); have hp3rp:=pow3Z_pos i3.b3
  have hp3lv:=toNRat_val hp3lp.1.le |>.trans (pow3Z_val (i3.b3 + 1))
  have hp3rv:=toNRat_val hp3rp.1.le |>.trans (pow3Z_val i3.b3)
  have hp3plp:=pow3Z_pos (i3.b3p + 1); have hp3prp:=pow3Z_pos i3.b3p
  have hp3plv:=toNRat_val hp3plp.1.le |>.trans (pow3Z_val (i3.b3p + 1))
  have hp3prv:=toNRat_val hp3prp.1.le |>.trans (pow3Z_val i3.b3p)
  have hp3m2p:=pow3Z_pos (i3.b3p - 2)
  have hp3m2v:=toNRat_val hp3m2p.1.le |>.trans (pow3Z_val (i3.b3p - 2))
  have hylv:=toNRat_val hyl_p.1.le; have hyrv:=toNRat_val hyr_p.1.le
  have hp3l_n1:0 < (toNRat (pow3Z (i3.b3 + 1))).1:=by simp [toNRat]; omega
  have hp3r_n1:0 < (toNRat (pow3Z i3.b3)).1:=by simp [toNRat]; omega
  have hp3pl_n1:0 < (toNRat (pow3Z (i3.b3p + 1))).1:=by simp [toNRat]; omega
  have hp3pr_n1:0 < (toNRat (pow3Z i3.b3p)).1:=by simp [toNRat]; omega
  have hp3m2_n1:0 < (toNRat (pow3Z (i3.b3p - 2))).1:=by simp [toNRat]; omega
  have h1a:qVal (vNode ij) / (3:ℚ) ^ (i3.b3 + 1) ≤ qVal yl:=by
    have:=(nLe_iff (nMul_pos hvn_p hp3l_n1) hyl_p.2).mp hc1a
    rwa [nMul_inv_val hvn_p hp3l_n1 hp3lp.2,hvn_v,hp3lv,hylv] at this
  have h1b:qVal yr ≤ qVal (vNode ij) / (3:ℚ) ^ i3.b3:=by
    have:=(nLe_iff hyr_p.2 (nMul_pos hvn_p hp3r_n1)).mp hc1b
    rwa [nMul_inv_val hvn_p hp3r_n1 hp3rp.2,hvn_v,hp3rv,hyrv] at this
  have hlo:(3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij):=by
    have:y ≤ qVal (vNode ij) / (3:ℚ) ^ i3.b3:=le_trans hy_hi h1b
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hhi:qVal (vNode ij) < (3:ℚ) ^ (i3.b3 + 1) * y:=by
    have:qVal (vNode ij) / (3:ℚ) ^ (i3.b3 + 1) < y:=lt_of_le_of_lt h1a hy_lo
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hd3:i3.d3=decide (2 * (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)):=by
    have hhalf_v:nVal (2 * (toNRat (pow3Z i3.b3)).1,(toNRat (pow3Z i3.b3)).2)=2 * (3:ℚ) ^ i3.b3:=by
      have:nVal (2 * (toNRat (pow3Z i3.b3)).1,(toNRat (pow3Z i3.b3)).2)=2 * nVal (toNRat (pow3Z i3.b3)):=by
        simp [nVal]; ring
      rw [this,hp3rv]
    have hhalf_n1:0 < 2 * (toNRat (pow3Z i3.b3)).1:=by omega
    cases hb:i3.d3 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hc2
    · have:=(nLe_iff (nMul_pos hvn_p hhalf_n1) hyl_p.2).mp hc2
      rw [nMul_inv_val (p:=(2 * (toNRat (pow3Z i3.b3)).1,(toNRat (pow3Z i3.b3)).2)) hvn_p hhalf_n1 hp3rp.2,hvn_v,hhalf_v,hylv] at this
      have hlt:qVal (vNode ij) / (2 * (3:ℚ) ^ i3.b3) < y:=lt_of_le_of_lt this hy_lo
      rw [div_lt_iff₀ (by positivity)] at hlt; exact (decide_eq_false (by linarith)).symm
    · have:=(nLe_iff hyr_p.2 (nMul_pos hvn_p hhalf_n1)).mp hc2
      rw [nMul_inv_val (p:=(2 * (toNRat (pow3Z i3.b3)).1,(toNRat (pow3Z i3.b3)).2)) hvn_p hhalf_n1 hp3rp.2,hvn_v,hhalf_v,hyrv] at this
      have hle:y ≤ qVal (vNode ij) / (2 * (3:ℚ) ^ i3.b3):=le_trans hy_hi this
      rw [le_div_iff₀ (by positivity)] at hle; exact (decide_eq_true (by linarith)).symm
  have h5v:nVal (5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)=5 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
  have h3a:5 * qVal (vNode ij) / (3:ℚ) ^ (i3.b3p + 1) ≤ qVal yl:=by
    have:=(nLe_iff (nMul_pos (x:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp3pl_n1) hyl_p.2).mp hc3a
    rwa [nMul_inv_val (v:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp3pl_n1 hp3plp.2,h5v,hp3plv,hylv] at this
  have h3b:qVal yr ≤ 5 * qVal (vNode ij) / (3:ℚ) ^ i3.b3p:=by
    have:=(nLe_iff hyr_p.2 (nMul_pos (x:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp3pr_n1)).mp hc3b
    rwa [nMul_inv_val (v:=(5 * 1,(1,5 ^ ij.1 * 7 ^ ij.2).2)) hvn_p hp3pr_n1 hp3prp.2,h5v,hp3prv,hyrv] at this
  have h5lo:(3:ℚ) ^ i3.b3p * y ≤ 5 * qVal (vNode ij):=by
    have:y ≤ 5 * qVal (vNode ij) / (3:ℚ) ^ i3.b3p:=le_trans hy_hi h3b
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have h5hi:5 * qVal (vNode ij) < (3:ℚ) ^ (i3.b3p + 1) * y:=by
    have:5 * qVal (vNode ij) / (3:ℚ) ^ (i3.b3p + 1) < y:=lt_of_le_of_lt h3a hy_lo
    rw [div_lt_iff₀ (by positivity)] at this; linarith
  have hloT_p:(0:ℕ) < (5 * 1,12 * (1,5 ^ ij.1 * 7 ^ ij.2).2).2:=by omega
  have hhiT_p:(0:ℕ) < (5 * 1,10 * (1,5 ^ ij.1 * 7 ^ ij.2).2).2:=by omega
  have hloT_v:nVal (nMul (5 * 1,12 * (1,5 ^ ij.1 * 7 ^ ij.2).2) ((toNRat (pow3Z (i3.b3p - 2))).2,(toNRat (pow3Z (i3.b3p - 2))).1)) =
      5 * qVal (vNode ij) / (12 * (3:ℚ) ^ (i3.b3p - 2)):=by
    rw [nMul_inv_val hloT_p hp3m2_n1 hp3m2p.2,hp3m2v]; simp [nVal,qVal,vNode]; ring
  have hhiT_v:nVal (nMul (5 * 1,10 * (1,5 ^ ij.1 * 7 ^ ij.2).2) ((toNRat (pow3Z (i3.b3p - 2))).2,(toNRat (pow3Z (i3.b3p - 2))).1)) =
      qVal (vNode ij) / (2 * (3:ℚ) ^ (i3.b3p - 2)):=by
    rw [nMul_inv_val hhiT_p hp3m2_n1 hp3m2p.2,hp3m2v]; simp [nVal,qVal,vNode]; ring
  have hq3:(∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ qVal (vNode ij)∧5 * qVal (vNode ij) < 12 * (3:ℚ) ^ j * y)↔i3.q3=true:=by
    have hy_pos:0 < y:=lt_trans (div_pos (by exact_mod_cast hyl_p.1) (by exact_mod_cast hyl_p.2)) hy_lo
    cases hb:i3.q3 <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at hc4
    · constructor
      · rintro ⟨j,hj1,hj2⟩
        have hj_eq:j=i3.b3p - 2:=by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hp:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 3) (show j ≤ i3.b3p - 3 by omega)) hy_pos.le
            have h3:(3:ℚ) ^ i3.b3p * y=27 * ((3:ℚ) ^ (i3.b3p - 3) * y):=by
              rw [show i3.b3p=(i3.b3p - 3) + 3 by omega,zpow_add₀ (by norm_num:(3:ℚ)≠0)]; norm_num; ring
            have hpos3:0 < (3:ℚ) ^ (i3.b3p - 3) * y:=by positivity
            linarith
          · have hp:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 3) (show i3.b3p - 1 ≤ j by omega)) hy_pos.le
            have h3:(3:ℚ) ^ (i3.b3p + 1) * y=9 * ((3:ℚ) ^ (i3.b3p - 1) * y):=by
              rw [show i3.b3p + 1=(i3.b3p - 1) + 2 by omega,zpow_add₀ (by norm_num:(3:ℚ)≠0)]; norm_num; ring
            have hpos3:0 < (3:ℚ) ^ (i3.b3p - 1) * y:=by positivity
            linarith
        subst hj_eq
        simp only [Bool.or_eq_true] at hc4
        rcases hc4 with hcl | hch
        · have:=(nLe_iff hyr_p.2 (nMul_pos hloT_p hp3m2_n1)).mp hcl
          rw [hloT_v,hyrv] at this
          have:y ≤ 5 * qVal (vNode ij) / (12 * (3:ℚ) ^ (i3.b3p - 2)):=le_trans hy_hi this
          rw [le_div_iff₀ (by positivity)] at this; linarith
        · have:=(nLe_iff (nMul_pos hhiT_p hp3m2_n1) hyl_p.2).mp hch
          rw [hhiT_v,hylv] at this
          have:qVal (vNode ij) / (2 * (3:ℚ) ^ (i3.b3p - 2)) < y:=lt_of_le_of_lt this hy_lo
          rw [div_lt_iff₀ (by positivity)] at this; linarith
      · intro h; simp at h
    · constructor
      · intro _; rfl
      · intro _
        simp only [Bool.and_eq_true] at hc4
        have hcl:=(nLe_iff (nMul_pos hloT_p hp3m2_n1) hyl_p.2).mp hc4.1; rw [hloT_v,hylv] at hcl
        have hch:=(nLe_iff hyr_p.2 (nMul_pos hhiT_p hp3m2_n1)).mp hc4.2; rw [hhiT_v,hyrv] at hch
        have h1:5 * qVal (vNode ij) / (12 * (3:ℚ) ^ (i3.b3p - 2)) < y:=lt_of_le_of_lt hcl hy_lo
        have h2:y ≤ qVal (vNode ij) / (2 * (3:ℚ) ^ (i3.b3p - 2)):=le_trans hy_hi hch
        rw [div_lt_iff₀ (by positivity)] at h1; rw [le_div_iff₀ (by positivity)] at h2
        exact ⟨i3.b3p - 2,by linarith,by linarith⟩
  exact ⟨hlo,hhi,hd3,hq3⟩
lemma checkChain_pos_cover {l:List QRat} {lo hi:QRat} {x:ℚ}
    (hl_p:0 < lo.1∧0 < lo.2) (hh_p:0 < hi.1∧0 < hi.2)
    (hch:checkChain l lo hi=true) (hlo:qVal lo < x) (hhi:x ≤ qVal hi) :
    ∃ i:Nat,∃ _:i + 1 < l.length,
      (0 < l[i].1∧0 < l[i].2)∧(0 < l[i + 1].1∧0 < l[i + 1].2) ∧
      qVal l[i] < x∧x ≤ qVal l[i + 1]:=by
  have hgo:∀ (prev:QRat) (ys:List QRat),0 < prev.1∧0 < prev.2 →
      checkChainGo hi prev ys=true → qVal prev < x → x ≤ qVal hi →
      ∃ i:Nat,∃ _:i + 1 < (prev :: ys).length,
        (0 < (prev :: ys)[i].1∧0 < (prev :: ys)[i].2) ∧
        (0 < (prev :: ys)[i + 1].1∧0 < (prev :: ys)[i + 1].2) ∧
        qVal (prev :: ys)[i] < x∧x ≤ qVal (prev :: ys)[i + 1]:=by
    intro prev ys; induction ys generalizing prev with
    | nil => intro hpp hcg hpl hph; have:=(qEq_iff hpp.2 hh_p.2).mp hcg; linarith
    | cons y ys ih =>
      intro hpp hcg hpl hph; simp only [checkChainGo,Bool.and_eq_true,decide_eq_true_eq] at hcg
      have hyp:0 < y.2:=hcg.1.1
      have hlt:=(qLt_iff hpp.2 hyp).mp hcg.1.2
      have hy1:0 < y.1:=by
        have:(0:ℚ) < qVal prev:=div_pos (by exact_mod_cast hpp.1) (by exact_mod_cast hpp.2)
        have:=mul_pos (by linarith:0 < qVal y) (by exact_mod_cast hyp:(0:ℚ) < y.2)
        simp only [qVal,div_mul_cancel₀ _ (by exact_mod_cast hyp.ne':(y.2:ℚ)≠0)] at this
        exact_mod_cast this
      by_cases hxy:x ≤ qVal y
      · exact ⟨0,by simp,hpp,⟨hy1,hyp⟩,hpl,hxy⟩
      · rcases ih y ⟨hy1,hyp⟩ hcg.2 (lt_of_not_ge hxy) hph with ⟨j,hj,hjp,hj1p,hjl,hjr⟩
        exact ⟨j + 1,by simp only [List.length_cons] at hj ⊢; omega,hjp,hj1p,hjl,hjr⟩
  cases l with
  | nil => simp [checkChain] at hch
  | cons a rest =>
    simp only [checkChain,Bool.and_eq_true,decide_eq_true_eq] at hch
    have ha2:0 < a.2:=hch.1.1
    have haeq:=(qEq_iff ha2 hl_p.2).mp hch.1.2
    have ha1:0 < a.1:=by
      have:(0:ℚ) < qVal lo:=div_pos (by exact_mod_cast hl_p.1) (by exact_mod_cast hl_p.2)
      have:=mul_pos (by linarith:0 < qVal a) (by exact_mod_cast ha2:(0:ℚ) < a.2)
      simp only [qVal,div_mul_cancel₀ _ (by exact_mod_cast ha2.ne':(a.2:ℚ)≠0)] at this
      exact_mod_cast this
    exact hgo a rest ⟨ha1,ha2⟩ hch.2 (by linarith) hhi
lemma tg_unique {x y:ℚ} {e:Bool} {ij:Nat×Nat} {i4:Info4} {i3:Info3} {d:ℤ} {p4:Bool}
    (hx:0 < x) (hy:0 < y)
    (h4:(4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)∧qVal (vNode ij) < (4:ℚ) ^ (i4.a4 + 1) * x ∧
      i4.p4=decide (2 * (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)) ∧
      ((∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * qVal (vNode ij)∧4 * qVal (vNode ij) < (4:ℚ) ^ i * x)↔i4.q4=true))
    (h3:(3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)∧qVal (vNode ij) < (3:ℚ) ^ (i3.b3 + 1) * y ∧
      i3.d3=decide (2 * (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)) ∧
      ((∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ qVal (vNode ij)∧5 * qVal (vNode ij) < 12 * (3:ℚ) ^ j * y)↔i3.q3=true))
    (htg:tgP x y e (qVal (vNode ij)) d p4) :
    p4=i4.p4 ∧
    d=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if e && i4.q4 && i3.q3 then 1 else 0):=by
  rcases htg with ⟨a,b,ha1,ha2,hb1,hb2,hp4_eq,hd_eq⟩
  have ha_eq:a=i4.a4:=zpow_uniq (b:=4) (by norm_num) (v:=qVal (vNode ij) / x)
    (by rw [le_div_iff₀ hx]; exact ha1) (by rw [div_lt_iff₀ hx]; exact ha2)
    (by rw [le_div_iff₀ hx]; exact h4.1) (by rw [div_lt_iff₀ hx]; exact h4.2.1)
  have hb_eq:b=i3.b3:=zpow_uniq (b:=3) (by norm_num) (v:=qVal (vNode ij) / y)
    (by rw [le_div_iff₀ hy]; exact hb1) (by rw [div_lt_iff₀ hy]; exact hb2)
    (by rw [le_div_iff₀ hy]; exact h3.1) (by rw [div_lt_iff₀ hy]; exact h3.2.1)
  subst ha_eq hb_eq
  refine ⟨hp4_eq.trans h4.2.2.1.symm,?_⟩
  rw [hd_eq]
  have h1:(2 * (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)∧2 * (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)) ↔
      (i4.p4 && i3.d3)=true:=by
    rw [Bool.and_eq_true,h4.2.2.1,h3.2.2.1,decide_eq_true_eq,decide_eq_true_eq]
  have h2:(e=true∧(∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * qVal (vNode ij)∧4 * qVal (vNode ij) < (4:ℚ) ^ i * x) ∧
      (∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ qVal (vNode ij)∧5 * qVal (vNode ij) < 12 * (3:ℚ) ^ j * y)) ↔
      (e && i4.q4 && i3.q3)=true:=by
    simp only [Bool.and_eq_true,h4.2.2.2,h3.2.2.2,and_assoc]
  by_cases ha:(i4.p4 && i3.d3)=true <;> by_cases hb:(e && i4.q4 && i3.q3)=true
  · rw [if_pos (h1.mpr ha),if_pos ha,if_pos (h2.mpr hb),if_pos hb]
  · rw [if_pos (h1.mpr ha),if_pos ha,if_neg (fun h => hb (h2.mp h)),if_neg hb]
  · rw [if_neg (fun h => ha (h1.mp h)),if_neg ha,if_pos (h2.mpr hb),if_pos hb]
  · rw [if_neg (fun h => ha (h1.mp h)),if_neg ha,if_neg (fun h => hb (h2.mp h)),if_neg hb]
lemma allNodes_len:allNodes.length=21:=rfl
lemma nodeIdx_allNodes_eq:∀ k < 21,nodeIdx (listGetD allNodes k (0,0)) - 2=k:=by decide +kernel
lemma nodeIdx_allNodes_idx {ij:Nat×Nat} (hij:ij ∈ allNodes) :
    ∃ k:Nat,k < 21∧listGetD allNodes k (0,0)=ij∧nodeIdx ij - 2=k:=by
  rcases List.mem_iff_getElem.mp hij with ⟨k,hk,heq⟩
  have hk21:k < 21:=by simpa [allNodes_len] using hk
  have hg:listGetD allNodes k (0,0)=ij:=(listGetD_eq_getElem allNodes k (0,0) hk).trans heq
  exact ⟨k,hk21,hg,by rw [← hg]; exact nodeIdx_allNodes_eq k hk21⟩
lemma allNodes_mem_iff {ij:Nat×Nat} (h1:ij.1 + ij.2 ≤ 5):ij ∈ allNodes:=by
  have h:((List.range 6).all fun a => (List.range 6).all fun b => !(decide (a + b ≤ 5)) || allNodes.contains (a,b))=true:=by decide +kernel
  have h2:=List.all_eq_true.mp (List.all_eq_true.mp h ij.1 (List.mem_range.mpr (by omega))) ij.2 (List.mem_range.mpr (by omega))
  simpa [h1] using h2
lemma nodeIdx_lt23 {ij:Nat×Nat} (h:ij.1 + ij.2 ≤ 5):nodeIdx ij < 23:=by
  have hall:((List.range 6).all fun a => (List.range 6).all fun b => !(decide (a + b ≤ 5)) || decide (nodeIdx (a,b) < 23))=true:=by decide +kernel
  have h2:=List.all_eq_true.mp (List.all_eq_true.mp hall ij.1 (List.mem_range.mpr (by omega))) ij.2 (List.mem_range.mpr (by omega))
  simpa [h] using h2
lemma nodeIdx_inj {a b:Nat×Nat} (ha:a ∈ allNodes) (hb:b ∈ allNodes) (h:nodeIdx a=nodeIdx b):a=b:=by
  have hall:(allNodes.all fun x => allNodes.all fun y => !(nodeIdx x == nodeIdx y) || x == y)=true:=by decide +kernel
  have h1:=List.all_eq_true.mp (List.all_eq_true.mp hall a ha) b hb
  simp only [h,beq_self_eq_true,Bool.not_true,Bool.false_or,beq_iff_eq] at h1
  exact h1
lemma fullOrder_mem_allNodes {ij:Nat×Nat} (h:ij ∈ fullOrder):ij ∈ allNodes:=by
  have:fullOrder.all (fun x => allNodes.contains x)=true:=by decide +kernel
  simpa using List.all_eq_true.mp this ij h
lemma fullOrder_sum_range:fullOrder.all (fun ij => decide (1 ≤ ij.1 + ij.2) && decide (ij.1 + ij.2 ≤ 5))=true:=by decide +kernel
lemma fullOrder_nodup:fullOrder.Nodup:=by decide +kernel
lemma fullOrder_sorted:fullOrder.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2):=by decide +kernel
lemma fullOrder_children:(fullOrder.all fun ij =>
    if ij.1 + ij.2 < 5 then fullOrder.contains (ij.1 + 1,ij.2) && fullOrder.contains (ij.1,ij.2 + 1) else true)=true:=by decide +kernel
lemma fullOrder_complete:∀ ij ∈ allNodes,ij≠(0,0) → ij ∈ fullOrder:=by
  have:(allNodes.all fun ij => ij == (0,0) || fullOrder.contains ij)=true:=by decide +kernel
  intro ij hm hne
  have h:=List.all_eq_true.mp this ij hm
  simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  exact h.resolve_left hne
lemma find_fullOrder_nodeIdx {ij:Nat×Nat} (hij:ij ∈ fullOrder) :
    fullOrder.find? (fun x => nodeIdx x == nodeIdx ij)=some ij:=by
  have hall:∀ x ∈ fullOrder,(nodeIdx x == nodeIdx ij)=true → x=ij:=fun x hx hb =>
    nodeIdx_inj (fullOrder_mem_allNodes hx) (fullOrder_mem_allNodes hij) (beq_iff_eq.mp hb)
  have hgen:∀ l:List (Nat×Nat),ij ∈ l → (∀ x ∈ l,(nodeIdx x == nodeIdx ij)=true → x=ij) →
      l.find? (fun x => nodeIdx x == nodeIdx ij)=some ij:=by
    intro l; induction l with
    | nil => intro hm; simp at hm
    | cons a rest ih =>
      intro hm ha_inj; simp only [List.find?]
      by_cases hb:(nodeIdx a == nodeIdx ij)=true
      · rw [hb,ha_inj a List.mem_cons_self hb]
      · have hn:=Bool.eq_false_iff.mpr hb; rw [hn]
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp at hn
        · exact ih hm' (fun x hx => ha_inj x (List.mem_cons_of_mem _ hx))
  exact hgen fullOrder hij hall
lemma fullOrder_child_not_in_tail:∀ a rest ij,
    List.Pairwise (fun x y:Nat×Nat => y.1 + y.2 ≤ x.1 + x.2) (a :: rest) →
    (a :: rest).Nodup → ij=a → ij.1 + ij.2 < 5 →
    (ij.1 + 1,ij.2) ∉ (a :: rest)∧(ij.1,ij.2 + 1) ∉ (a :: rest):=by
  intro a rest ij hp _ heq hlt; subst heq
  have hpair:=(List.pairwise_cons.mp hp).1
  constructor <;> intro hm <;> rcases List.mem_cons.mp hm with h1 | h1
  · have:=congrArg Prod.fst h1; dsimp at this; omega
  · have:=hpair _ h1; dsimp at this; omega
  · have:=congrArg Prod.snd h1; dsimp at this; omega
  · have:=hpair _ h1; dsimp at this; omega
lemma checkX_at {xl xr:QRat} {info4:List Info4} {x:ℚ} {ij:Nat×Nat}
    (hx_p:0 < xl.1∧0 < xl.2) (hr_p:0 < xr.1∧0 < xr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hij:ij ∈ allNodes) (hchk:xIntOk xl xr info4=true) :
    let i4:=listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩
    (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)∧qVal (vNode ij) < (4:ℚ) ^ (i4.a4 + 1) * x ∧
    i4.p4=decide (2 * (4:ℚ) ^ i4.a4 * x ≤ qVal (vNode ij)) ∧
    ((∃ i:ℤ,(4:ℚ) ^ i * x ≤ 5 * qVal (vNode ij)∧4 * qVal (vNode ij) < (4:ℚ) ^ i * x)↔i4.q4=true):=by
  simp only [xIntOk,Bool.and_eq_true,beq_iff_eq] at hchk
  rcases nodeIdx_allNodes_idx hij with ⟨k,hk21,hget,hk_eq⟩
  have hc:=List.all_eq_true.mp hchk.2 k (List.mem_range.mpr hk21)
  rw [hget] at hc; dsimp only; rw [hk_eq]; exact checkXIntNode_sound hx_p hr_p hx_lo hx_hi hc
lemma checkY_at {yl yr:QRat} {info3:List Info3} {y:ℚ} {ij:Nat×Nat}
    (hy_p:0 < yl.1∧0 < yl.2) (hr_p:0 < yr.1∧0 < yr.2)
    (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr) (hij:ij ∈ allNodes) (hchk:yIntOk yl yr info3=true) :
    let i3:=listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩
    (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)∧qVal (vNode ij) < (3:ℚ) ^ (i3.b3 + 1) * y ∧
    i3.d3=decide (2 * (3:ℚ) ^ i3.b3 * y ≤ qVal (vNode ij)) ∧
    ((∃ j:ℤ,2 * (3:ℚ) ^ j * y ≤ qVal (vNode ij)∧5 * qVal (vNode ij) < 12 * (3:ℚ) ^ j * y)↔i3.q3=true):=by
  simp only [yIntOk,Bool.and_eq_true,beq_iff_eq] at hchk
  rcases nodeIdx_allNodes_idx hij with ⟨k,hk21,hget,hk_eq⟩
  have hc:=List.all_eq_true.mp hchk.2 k (List.mem_range.mpr hk21)
  rw [hget] at hc; dsimp only; rw [hk_eq]; exact checkYIntNode_sound hy_p hr_p hy_lo hy_hi hc
def GoodLo (z q:ℚ):Prop:=q < z∨∃ m n:ℕ,3 ∣ m∧¬ (3 ∣ n)∧q=(m:ℚ) / (n:ℚ)
lemma goodLo_of_le {z q1 q2:ℚ} (h12:q1 ≤ q2) (h2z:q2 ≤ z) (h:GoodLo z q2):GoodLo z q1:=by
  rcases h with hlt | ⟨m,n,hm,hn,rfl⟩
  · exact Or.inl (lt_of_le_of_lt h12 hlt)
  · rcases lt_or_eq_of_le h12 with hlt | rfl
    · exact Or.inl (lt_of_lt_of_le hlt h2z)
    · exact Or.inr ⟨m,n,hm,hn,rfl⟩
lemma goodLo_max {z q1 q2:ℚ} (h1:GoodLo z q1) (h2:GoodLo z q2):GoodLo z (max q1 q2):=by
  rcases le_total q1 q2 with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1
lemma not_three_dvd_457 (a b:ℕ):¬ (3 ∣ 4 * (5 ^ a * 7 ^ b)):=by
  intro h
  rcases (Nat.Prime.dvd_mul (by decide:Nat.Prime 3)).mp h with h4 | h57
  · exact absurd h4 (by decide)
  · rcases (Nat.Prime.dvd_mul (by decide:Nat.Prime 3)).mp h57 with h5 | h7
    · exact absurd ((by decide:Nat.Prime 3).dvd_of_dvd_pow h5) (by decide)
    · exact absurd ((by decide:Nat.Prime 3).dvd_of_dvd_pow h7) (by decide)
lemma goodLo_baseVn (ij:ℕ×ℕ) (z:ℚ):GoodLo z (nVal (3,4 * (5 ^ ij.1 * 7 ^ ij.2))) :=
  Or.inr ⟨3,4 * (5 ^ ij.1 * 7 ^ ij.2),dvd_refl 3,not_three_dvd_457 ij.1 ij.2,by simp [nVal]⟩
lemma goodLo_mul_nat {g:ℕ} (hg:0 < g) {zc z q:ℚ} (hgc:GoodLo zc q) (hch:(g:ℚ) * zc ≤ z) :
    GoodLo z ((g:ℚ) * q):=by
  rcases hgc with hlt | ⟨m,n,hm,hn,rfl⟩
  · exact Or.inl (lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by exact_mod_cast hg)) hch)
  · exact Or.inr ⟨g * m,n,dvd_mul_of_dvd_right hm g,hn,by push_cast; ring⟩
lemma lt_vn_of_goodLo {ij:ℕ×ℕ} {z q:ℚ} (hqz:q ≤ z) (hzv:z ≤ nVal (1,5 ^ ij.1 * 7 ^ ij.2))
    (hg:GoodLo z q):q < nVal (1,5 ^ ij.1 * 7 ^ ij.2):=by
  rcases hg with hlt | ⟨m,n,hm,hn,rfl⟩
  · exact lt_of_lt_of_le hlt hzv
  · refine lt_of_le_of_ne (le_trans hqz hzv) ?_
    intro heq
    have hn0:n≠0:=fun h0 => hn (h0 ▸ dvd_zero 3)
    have hd0:5 ^ ij.1 * 7 ^ ij.2≠0:=by positivity
    simp only [nVal,Nat.cast_one] at heq
    rw [div_eq_div_iff (by exact_mod_cast hn0) (by exact_mod_cast hd0)] at heq
    have hnat:m * (5 ^ ij.1 * 7 ^ ij.2)=n:=by exact_mod_cast (by linarith:(m:ℚ) * (5 ^ ij.1 * 7 ^ ij.2:ℕ)=n)
    exact hn (hnat ▸ dvd_mul_of_dvd_left hm _)
lemma listGetD_flatMap2 {α β:Type} (l:List α) (f0 f1:α → List β) (d:α) (k:Nat) (b:Bool) (hk:k < l.length) :
    listGetD (l.flatMap fun a => [f0 a,f1 a]) (2 * k + if b then 1 else 0) [] =
      if b then f1 (listGetD l k d) else f0 (listGetD l k d):=by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases k with
    | zero => cases b <;> simp [listGetD]
    | succ k' =>
      have hk':k' < rest.length:=Nat.lt_of_succ_lt_succ hk
      have heq:2 * (k' + 1) + (if b then 1 else 0)=(2 * k' + (if b then 1 else 0)) + 2:=by omega
      rw [List.flatMap_cons,List.cons_append,List.cons_append,List.nil_append,heq]
      change listGetD (rest.flatMap fun a => [f0 a,f1 a]) (2 * k' + if b then 1 else 0) []=_
      simpa [listGetD] using ih k' hk'
lemma sc_window_cases {x y v w:ℚ} {p epsNu:Bool} {i4:Info4} {i3:Info3}
    (hx:0 < x) (hy:0 < y) (hwl:3 / 4 * v ≤ w) (hwh:w ≤ v)
    (h4:(4:ℚ) ^ i4.a4 * x ≤ v∧v < (4:ℚ) ^ (i4.a4 + 1) * x)
    (h3:(3:ℚ) ^ i3.b3 * y ≤ v∧v < (3:ℚ) ^ (i3.b3 + 1) * y) :
    let d1:Int:=if i4.p4 && i3.d3 then 1 else 0
    let d2:Int:=if epsNu && i4.q4 && i3.q3 then 1 else 0
    let d:Int:=i4.a4 + i3.b3 + d1 - d2
    let eff:Int:=if p then d1 - d2 - 1 else d1 - d2
    let s:ℚ:=if p then 2 else 1
    let t4:=s * (4:ℚ) ^ i4.a4 * x
    let t3:=s * (3:ℚ) ^ i3.b3 * y
    (scP x y p d w ↔
      if eff=0 then (max t4 t3 ≤ w∧w < min (4 * t4) (3 * t3))
      else if eff=1 then ((4 * t4 ≤ w∧w < 3 * t3)∨(3 * t3 ≤ w∧w < 4 * t4))
      else if eff = -1 then ((t4 ≤ w∧w < t3)∨(t3 ≤ w∧w < t4))
      else if eff = -2 then (max (t4 / 4) (t3 / 3) ≤ w∧w < min t4 t3)
      else False):=by
  intro d1 d2 d eff s t4 t3
  have hs_pos:0 < s:=by simp only [s]; split_ifs <;> norm_num
  have hts_eq:∀ q:ℚ,q ≤ (if p then w / 2 else w)↔s * q ≤ w:=by
    intro q; simp only [s]; cases p <;> simp <;> constructor <;> intro h <;> linarith
  have hts_lt:∀ q:ℚ,(if p then w / 2 else w) < q↔w < s * q:=by
    intro q; simp only [s]; cases p <;> simp <;> constructor <;> intro h <;> linarith
  have h4p:(4:ℚ) ^ (i4.a4 + 1) * x=4 * (4:ℚ) ^ i4.a4 * x:=by
    rw [zpow_add_one₀ (by norm_num:(4:ℚ)≠0)]; ring
  have h3p:(3:ℚ) ^ (i3.b3 + 1) * y=3 * (3:ℚ) ^ i3.b3 * y:=by
    rw [zpow_add_one₀ (by norm_num:(3:ℚ)≠0)]; ring
  have h4m:(4:ℚ) ^ (i4.a4 - 1) * x=(4:ℚ) ^ i4.a4 * x / 4:=by
    have:(4:ℚ) ^ i4.a4=4 * (4:ℚ) ^ (i4.a4 - 1):=by
      rw [show i4.a4=(i4.a4 - 1) + 1 by omega,zpow_add_one₀ (by norm_num:(4:ℚ)≠0)]; ring
    rw [this]; ring
  have h3m:(3:ℚ) ^ (i3.b3 - 1) * y=(3:ℚ) ^ i3.b3 * y / 3:=by
    have:(3:ℚ) ^ i3.b3=3 * (3:ℚ) ^ (i3.b3 - 1):=by
      rw [show i3.b3=(i3.b3 - 1) + 1 by omega,zpow_add_one₀ (by norm_num:(3:ℚ)≠0)]; ring
    rw [this]; ring
  have h4_pos:0 < (4:ℚ) ^ i4.a4 * x:=by positivity
  have h3_pos:0 < (3:ℚ) ^ i3.b3 * y:=by positivity
  have hv_pos:0 < v:=by linarith
  have hsum_eff:d - (if p then 1 else 0)=i4.a4 + i3.b3 + eff:=by
    simp only [d,eff]; cases p <;> simp <;> omega
  have heff_rng:eff=0∨eff=1∨eff = -1∨eff = -2:=by
    simp only [eff,d1,d2]; split_ifs <;> omega
  constructor
  · rintro ⟨a,b,hab,ha1,ha2,hb1,hb2⟩
    have ha1':=(hts_eq _).mp ha1; have ha2':=(hts_lt _).mp ha2
    have hb1':=(hts_eq _).mp hb1; have hb2':=(hts_lt _).mp hb2
    have hab_eq:(a - i4.a4) + (b - i3.b3)=eff:=by omega
    have ha_lo:i4.a4 - 1 ≤ a:=by
      by_contra hlt
      have:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 4) (show a + 1 ≤ i4.a4 - 1 by omega)) hx.le
      have:w < s * ((4:ℚ) ^ (i4.a4 - 1) * x):=lt_of_lt_of_le ha2' (by nlinarith)
      rw [h4m] at this
      have:s * ((4:ℚ) ^ i4.a4 * x / 4) ≤ 2 * (v / 4):=by simp only [s]; cases p <;> simp <;> nlinarith
      linarith
    have hb_lo:i3.b3 - 1 ≤ b:=by
      by_contra hlt
      have:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 3) (show b + 1 ≤ i3.b3 - 1 by omega)) hy.le
      have:w < s * ((3:ℚ) ^ (i3.b3 - 1) * y):=lt_of_lt_of_le hb2' (by nlinarith)
      rw [h3m] at this
      have:s * ((3:ℚ) ^ i3.b3 * y / 3) ≤ 2 * (v / 3):=by simp only [s]; cases p <;> simp <;> nlinarith
      linarith
    have ha_le0:a ≤ i4.a4:=by
      by_contra hgt
      have:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 4) (show i4.a4 + 1 ≤ a by omega)) hx.le
      have:s * ((4:ℚ) ^ (i4.a4 + 1) * x) ≤ w:=le_trans (by nlinarith) ha1'
      simp only [s] at this; cases p <;> simp at this <;> linarith
    have hb_le0:b ≤ i3.b3:=by
      by_contra hgt
      have:=mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num:(1:ℚ) ≤ 3) (show i3.b3 + 1 ≤ b by omega)) hy.le
      have:s * ((3:ℚ) ^ (i3.b3 + 1) * y) ≤ w:=le_trans (by nlinarith) hb1'
      simp only [s] at this; cases p <;> simp at this <;> linarith
    rcases heff_rng with he | he | he | he
    · rw [if_pos he]
      have hae:a=i4.a4:=by omega
      have hbe:b=i3.b3:=by omega
      subst hae hbe; rw [h4p] at ha2'; rw [h3p] at hb2'
      exact ⟨max_le (by simp only [t4]; linarith) (by simp only [t3]; linarith),
             lt_min (by simp only [t4]; linarith) (by simp only [t3]; linarith)⟩
    · omega
    · rw [if_neg (by omega),if_neg (by omega),if_pos he]
      rcases (show (a=i4.a4∧b=i3.b3 - 1)∨(a=i4.a4 - 1∧b=i3.b3) by omega) with ⟨hae,hbe⟩ | ⟨hae,hbe⟩
      · subst hae hbe; left
        have:(3:ℚ) ^ (i3.b3 - 1 + 1) * y=(3:ℚ) ^ i3.b3 * y:=by rw [show i3.b3 - 1 + 1=i3.b3 by omega]
        rw [this] at hb2'; exact ⟨by simp only [t4]; linarith,by simp only [t3]; linarith⟩
      · subst hae hbe; right
        have:(4:ℚ) ^ (i4.a4 - 1 + 1) * x=(4:ℚ) ^ i4.a4 * x:=by rw [show i4.a4 - 1 + 1=i4.a4 by omega]
        rw [this] at ha2'; exact ⟨by simp only [t3]; linarith,by simp only [t4]; linarith⟩
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he]
      have hae:a=i4.a4 - 1:=by omega
      have hbe:b=i3.b3 - 1:=by omega
      subst hae hbe
      have ha2_eq:(4:ℚ) ^ (i4.a4 - 1 + 1) * x=(4:ℚ) ^ i4.a4 * x:=by rw [show i4.a4 - 1 + 1=i4.a4 by omega]
      have hb2_eq:(3:ℚ) ^ (i3.b3 - 1 + 1) * y=(3:ℚ) ^ i3.b3 * y:=by rw [show i3.b3 - 1 + 1=i3.b3 by omega]
      rw [h4m] at ha1'; rw [h3m] at hb1'; rw [ha2_eq] at ha2'; rw [hb2_eq] at hb2'
      exact ⟨max_le (by simp only [t4]; linarith) (by simp only [t3]; linarith),
             lt_min (by simp only [t4]; linarith) (by simp only [t3]; linarith)⟩
  · intro hw
    rcases heff_rng with he | he | he | he
    · rw [if_pos he] at hw
      refine ⟨i4.a4,i3.b3,by omega,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_⟩
      · have:=le_trans (le_max_left t4 t3) hw.1; simp only [t4] at this; linarith
      · rw [h4p]; have:=lt_of_lt_of_le hw.2 (min_le_left (4 * t4) (3 * t3)); simp only [t4] at this; linarith
      · have:=le_trans (le_max_right t4 t3) hw.1; simp only [t3] at this; linarith
      · rw [h3p]; have:=lt_of_lt_of_le hw.2 (min_le_right (4 * t4) (3 * t3)); simp only [t3] at this; linarith
    · rw [if_neg (by omega),if_pos he] at hw
      rcases hw with ⟨hl,_⟩ | ⟨hl,_⟩
      · exfalso; simp only [t4,s] at hl; cases p <;> simp at hl <;> linarith
      · exfalso; simp only [t3,s] at hl; cases p <;> simp at hl <;> linarith
    · rw [if_neg (by omega),if_neg (by omega),if_pos he] at hw
      rcases hw with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · refine ⟨i4.a4,i3.b3 - 1,by omega,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_⟩
        · simp only [t4] at hl; linarith
        · rw [h4p]; have hs1:1 ≤ s:=by simp only [s]; split_ifs <;> norm_num
          have h4v:4 * (4:ℚ) ^ i4.a4 * x ≤ s * (4 * (4:ℚ) ^ i4.a4 * x):=le_mul_of_one_le_left (by positivity) hs1
          linarith
        · rw [h3m]; simp only [s]; cases p <;> simp <;> linarith
        · have:(3:ℚ) ^ (i3.b3 - 1 + 1) * y=(3:ℚ) ^ i3.b3 * y:=by rw [show i3.b3 - 1 + 1=i3.b3 by omega]
          rw [this]; simp only [t3] at hr; linarith
      · refine ⟨i4.a4 - 1,i3.b3,by omega,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_⟩
        · rw [h4m]; simp only [s]; cases p <;> simp <;> linarith
        · have:(4:ℚ) ^ (i4.a4 - 1 + 1) * x=(4:ℚ) ^ i4.a4 * x:=by rw [show i4.a4 - 1 + 1=i4.a4 by omega]
          rw [this]; simp only [t4] at hr; linarith
        · simp only [t3] at hl; linarith
        · rw [h3p]; have hs1:1 ≤ s:=by simp only [s]; split_ifs <;> norm_num
          have h3v:3 * (3:ℚ) ^ i3.b3 * y ≤ s * (3 * (3:ℚ) ^ i3.b3 * y):=le_mul_of_one_le_left (by positivity) hs1
          linarith
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he] at hw
      refine ⟨i4.a4 - 1,i3.b3 - 1,by omega,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_,(hts_eq _).mpr ?_,(hts_lt _).mpr ?_⟩
      · rw [h4m,show s * ((4:ℚ) ^ i4.a4 * x / 4)=t4 / 4 by dsimp only [t4]; ring]
        exact le_trans (le_max_left (t4 / 4) (t3 / 3)) hw.1
      · have heq:(4:ℚ) ^ (i4.a4 - 1 + 1) * x=(4:ℚ) ^ i4.a4 * x:=by rw [show i4.a4 - 1 + 1=i4.a4 by omega]
        rw [heq]; have hlt:=lt_of_lt_of_le hw.2 (min_le_left t4 t3); dsimp only [t4] at hlt; linarith
      · rw [h3m,show s * ((3:ℚ) ^ i3.b3 * y / 3)=t3 / 3 by dsimp only [t3]; ring]
        exact le_trans (le_max_right (t4 / 4) (t3 / 3)) hw.1
      · have heq:(3:ℚ) ^ (i3.b3 - 1 + 1) * y=(3:ℚ) ^ i3.b3 * y:=by rw [show i3.b3 - 1 + 1=i3.b3 by omega]
        rw [heq]; have hlt:=lt_of_lt_of_le hw.2 (min_le_right t4 t3); dsimp only [t3] at hlt; linarith
lemma solP_to_cell_hyps {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3} {x y:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (hsol:solP e x y) :
    ∃ s:ℕ×ℕ → Bool×ℚ,
      (∀ i j,1 ≤ i + j → i + j ≤ 5 →
        let v:=qVal (vNode (i,j)); let epsNu:=if i == 0 then e else true
        let i4:=listGetD info4 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
        let i3:=listGetD info3 (nodeIdx (i,j) - 2) ⟨0,false,0,false⟩
        let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
        3 / 4 * v ≤ (s (i,j)).2∧(s (i,j)).2 ≤ v∧scP x y (s (i,j)).1 d (s (i,j)).2 ∧
        (i + j < 5 → let a:=s (i + 1,j); let b:=s (i,j + 1); let r:=s (i,j)
          lbP v r.1 a b ≤ r.2∧(∀ w,lbP v r.1 a b ≤ w → scP x y r.1 d w → r.2 ≤ w) ∧
          (r.1≠i4.p4 → ∀ w,lbP v i4.p4 a b ≤ w → w ≤ v → ¬ scP x y i4.p4 d w))) ∧
      (let i4:=listGetD info4 0 ⟨0,false,0,false⟩; let i3:=listGetD info3 0 ⟨0,false,0,false⟩
       let d:ℤ:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if e && i4.q4 && i3.q3 then 1 else 0)
       ∀ q w,lbP 1 q (s (1,0)) (s (0,1)) ≤ w → w ≤ 1 → ¬ scP x y q d w):=by
  have hx_pos:0 < x:=lt_trans (div_pos (by exact_mod_cast hxl_p.1) (by exact_mod_cast hxl_p.2)) hx_lo
  have hy_pos:0 < y:=lt_trans (div_pos (by exact_mod_cast hyl_p.1) (by exact_mod_cast hyl_p.2)) hy_lo
  rcases hsol with ⟨s,hnodes,d0,p40,htg0,hroot0⟩
  refine ⟨s,fun i j h1 h5 => ?_,?_⟩
  · have hn:=hnodes i j h1 h5
    have hmem:(i,j) ∈ allNodes:=allNodes_mem_iff h5
    have hcx:=checkX_at hxl_p hxr_p hx_lo hx_hi hmem hchk4
    have hcy:=checkY_at hyl_p hyr_p hy_lo hy_hi hmem hchk3
    rcases hn with ⟨d,p4,htg,hlo,hhi,hsc,hlt⟩
    have hv_eq:qVal (vNode (i,j))=1 / ((5:ℚ) ^ i * (7:ℚ) ^ j):=vNode_val (i,j)
    rw [← hv_eq] at htg hlo hhi hlt
    have he_eq:(if i=0 then e else true)=(if i == 0 then e else true):=by cases i <;> rfl
    rw [he_eq] at htg
    rcases tg_unique hx_pos hy_pos hcx hcy htg with ⟨rfl,rfl⟩
    exact ⟨hlo,hhi,hsc,hlt⟩
  · have hmem:(0,0) ∈ allNodes:=allNodes_mem_iff (by omega)
    have hcx:=checkX_at hxl_p hxr_p hx_lo hx_hi hmem hchk4
    have hcy:=checkY_at hyl_p hyr_p hy_lo hy_hi hmem hchk3
    have hv_eq:qVal (vNode (0,0))=1:=by simp [vNode,qVal]
    rw [← hv_eq] at htg0
    rcases tg_unique hx_pos hy_pos hcx hcy htg0 with ⟨_,rfl⟩
    simpa [nodeIdx] using hroot0
def pow4NRat:Int → NRat
  | Int.ofNat n => (Nat.pow 4 n,1)
  | Int.negSucc n => (1,Nat.pow 4 (Nat.add n 1))
def pow3NRat:Int → NRat
  | Int.ofNat n => (Nat.pow 3 n,1)
  | Int.negSucc n => (1,Nat.pow 3 (Nat.add n 1))
structure FastWin where
  loMin:NRat
  loMax:NRat
  hiLo:NRat
  hiHi:NRat
  hiStrict:Bool
def fastWindowExprs (ij:Nat×Nat) (p epsRoot:Bool)
    (info4:List Info4) (info3:List Info3) (xln xrn yln yrn:NRat):List FastWin :=
  let k:=Nat.sub (nodeIdx ij) 2
  let i4:=listGetD info4 k ⟨0,false,0,false⟩
  let i3:=listGetD info3 k ⟨0,false,0,false⟩
  let epsNu:=if Nat.beq ij.1 0 then epsRoot else true
  let d1:Int:=if i4.p4 && i3.d3 then 1 else 0
  let d2:Int:=if epsNu && i4.q4 && i3.q3 then 1 else 0
  let effDelta:Int:=if p then Int.sub (Int.sub d1 d2) 1 else Int.sub d1 d2
  let scale:NRat:=if p then (2,1) else (1,1)
  let c4:=nMul scale (pow4NRat i4.a4); let c3:=nMul scale (pow3NRat i3.b3)
  let t4Lo:=nMul c4 xln; let t4Hi:=nMul c4 xrn
  let t3Lo:=nMul c3 yln; let t3Hi:=nMul c3 yrn
  let c4Up:=nMul (4,1) c4; let c3Up:=nMul (3,1) c3
  let t4UpLo:=nMul c4Up xln; let t4UpHi:=nMul c4Up xrn
  let t3UpLo:=nMul c3Up yln; let t3UpHi:=nMul c3Up yrn
  let c4Dn:=nMul (1,4) c4; let c3Dn:=nMul (1,3) c3
  let t4DnLo:=nMul c4Dn xln; let t4DnHi:=nMul c4Dn xrn
  let t3DnLo:=nMul c3Dn yln; let t3DnHi:=nMul c3Dn yrn
  if effDelta == 0 then
    let lMin:=nMax t4Lo t3Lo; let lMax:=nMax t4Hi t3Hi
    (if nLe t4UpLo t3UpHi then [⟨lMin,lMax,t4UpLo,t4UpHi,true⟩] else []) ++
    (if nLt t3UpLo t4UpHi then [⟨lMin,lMax,t3UpLo,t3UpHi,true⟩] else [])
  else if effDelta == 1 then
    (if nLt t4UpLo t3UpHi then [⟨t4UpLo,t4UpHi,t3UpLo,t3UpHi,true⟩] else []) ++
    (if nLt t3UpLo t4UpHi then [⟨t3UpLo,t3UpHi,t4UpLo,t4UpHi,true⟩] else [])
  else if effDelta == -1 then
    (if nLt t4Lo t3Hi then [⟨t4Lo,t4Hi,t3Lo,t3Hi,true⟩] else []) ++
    (if nLt t3Lo t4Hi then [⟨t3Lo,t3Hi,t4Lo,t4Hi,true⟩] else [])
  else if effDelta == -2 then
    let lMin:=nMax t4DnLo t3DnLo; let lMax:=nMax t4DnHi t3DnHi
    (if nLe t4Lo t3Hi then [⟨lMin,lMax,t4Lo,t4Hi,true⟩] else []) ++
    (if nLt t3Lo t4Hi then [⟨lMin,lMax,t3Lo,t3Hi,true⟩] else [])
  else []
def fastRefutePropFast (info4:List Info4) (winMap:List (List FastWin)) :
    List (Nat×Nat) → List (Nat×Bool×Bool×NRat×NRat) → Bool
  | [],st =>
    let getWins (ij:Nat×Nat) (p:Bool):List FastWin :=
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
    let pPref:=(listGetD info4 0 ⟨0,false,0,false⟩).p4
    let getSt (idx:Nat):Bool×Bool×NRat×NRat :=
      match st.find? (fun (k,_) => k == idx) with
      | some (_,b) => b | none => (true,true,(0,1),(1,1))
    let (f5,t5,_,z5h):=getSt (nodeIdx (1,0))
    let (f7,t7,_,z7h):=getSt (nodeIdx (0,1))
    [pPref,!pPref].any fun pr =>
      let ws:=getWins (0,0) pr
      let g5:Nat:=if pr then (if f5 then 6 else 4) else (if t5 then 6 else 4)
      let g7:Nat:=if pr then (if f7 then 6 else 4) else (if t7 then 6 else 4)
      !ws.isEmpty && ws.all fun pw =>
        let ub:=nMax (nMax (3,4) pw.loMax) (nMax (g5 * z5h.1,z5h.2) (g7 * z7h.1,z7h.2))
        nLe ub (1,1) && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
  | ij :: rest,st =>
    let getWins (ij:Nat×Nat) (p:Bool):List FastWin :=
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []
    let zIdx:=nodeIdx ij
    let vn:NRat:=(1,5 ^ ij.1 * 7 ^ ij.2)
    let baseVn:NRat:=(3,4 * (5 ^ ij.1 * 7 ^ ij.2))
    if ij.1 + ij.2 == 5 then
      let evalP (p:Bool):Bool×NRat×NRat :=
        (getWins ij p).foldl (fun (ok,zlo,zhi) pw =>
          let loMin:=nMax baseVn pw.loMin
          let hiB:=nMin vn pw.hiHi
          if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok,zlo,zhi)
          else (true,nMin zlo loMin,nMax zhi hiB)) (false,vn,(0,1))
      let (okF,loF,hiF):=evalP false; let (okT,loT,hiT):=evalP true
      if !okF && !okT then true
      else
        let zlo:=if okF && okT then nMin loF loT else if okF then loF else loT
        let zhi:=if okF && okT then nMax hiF hiT else if okF then hiF else hiT
        fastRefutePropFast info4 winMap rest ((zIdx,(okF,okT,zlo,zhi)) :: st)
    else
      let pPref:=(listGetD info4 (zIdx - 2) ⟨0,false,0,false⟩).p4
      let getSt (idx:Nat):Bool×Bool×NRat×NRat :=
        match st.find? (fun (k,_) => k == idx) with
        | some (_,b) => b | none => (true,true,(0,1),(1,1))
      let (f5,t5,z5l,z5h):=getSt (nodeIdx (ij.1 + 1,ij.2))
      let (f7,t7,z7l,z7h):=getSt (nodeIdx (ij.1,ij.2 + 1))
      let wsPref:=getWins ij pPref
      let g5n:Nat:=if pPref then (if t5 then 4 else 6) else (if f5 then 4 else 6)
      let g5x:Nat:=if pPref then (if f5 then 6 else 4) else (if t5 then 6 else 4)
      let g7n:Nat:=if pPref then (if t7 then 4 else 6) else (if f7 then 4 else 6)
      let g7x:Nat:=if pPref then (if f7 then 6 else 4) else (if t7 then 6 else 4)
      let (allOk,pLo,pHi):=wsPref.foldl (fun (aok,zlo,zhi) pw =>
        let lb:=nMax (nMax baseVn pw.loMin) (nMax (g5n * z5l.1,z5l.2) (g7n * z7l.1,z7l.2))
        let ub:=nMax (nMax baseVn pw.loMax) (nMax (g5x * z5h.1,z5h.2) (g7x * z7h.1,z7h.2))
        let ok1:=nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
        (aok && ok1,nMin zlo lb,nMax zhi (nMin vn (nMin pw.hiHi ub)))) (!wsPref.isEmpty,vn,(0,1))
      if allOk then
        let ent:=if pPref then (false,true,pLo,pHi) else (true,false,pLo,pHi)
        fastRefutePropFast info4 winMap rest ((zIdx,ent) :: st)
      else
        let evalP (p:Bool):Bool×NRat×NRat :=
          let g5n2:Nat:=if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
          let g5x2:Nat:=if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
          let g7n2:Nat:=if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
          let g7x2:Nat:=if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
          (getWins ij p).foldl (fun (ok,zlo,zhi) pw =>
            let lb:=nMax (nMax baseVn pw.loMin) (nMax (g5n2 * z5l.1,z5l.2) (g7n2 * z7l.1,z7l.2))
            let ub:=nMax (nMax baseVn pw.loMax) (nMax (g5x2 * z5h.1,z5h.2) (g7x2 * z7h.1,z7h.2))
            let hiB:=nMin vn pw.hiHi
            if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok,zlo,zhi)
            else (true,nMin zlo lb,nMax zhi (nMin hiB ub))) (false,vn,(0,1))
        let (okF,loF,hiF):=evalP false; let (okT,loT,hiT):=evalP true
        if !okF && !okT then true
        else
          let zlo:=if okF && okT then nMin loF loT else if okF then loF else loT
          let zhi:=if okF && okT then nMax hiF hiT else if okF then hiF else hiT
          fastRefutePropFast info4 winMap rest ((zIdx,(okF,okT,zlo,zhi)) :: st)
def fastRefuteFast (epsRoot:Bool) (xl xr yl yr:QRat) (info4:List Info4) (info3:List Info3):Bool :=
  let xln:=toNRat xl; let xrn:=toNRat xr; let yln:=toNRat yl; let yrn:=toNRat yr
  let winMap:=allNodes.flatMap fun ij =>
    [fastWindowExprs ij false epsRoot info4 info3 xln xrn yln yrn,
     fastWindowExprs ij true epsRoot info4 info3 xln xrn yln yrn]
  fastRefutePropFast info4 winMap fullOrder []
def fastCellOk (xl xr yl yr:QRat) (info4:List Info4) (info3:List Info3):Bool :=
  fastRefuteFast false xl xr yl yr info4 info3 &&
  (noEpsDep info4 info3 || fastRefuteFast true xl xr yl yr info4 info3)
lemma pow4NRat_pos (a:Int):0 < (pow4NRat a).1∧0 < (pow4NRat a).2:=by
  cases a <;> simp [pow4NRat] <;> positivity
lemma pow4NRat_val (a:Int):nVal (pow4NRat a)=(4:ℚ) ^ a:=by
  cases a with
  | ofNat n => simp [pow4NRat,nVal]
  | negSucc n => simp only [pow4NRat,nVal,Int.negSucc_eq,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]; rw [show -(n + 1:ℤ) = -((n + 1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]; simp
lemma pow3NRat_pos (b:Int):0 < (pow3NRat b).1∧0 < (pow3NRat b).2:=by
  cases b <;> simp [pow3NRat] <;> positivity
lemma pow3NRat_val (b:Int):nVal (pow3NRat b)=(3:ℚ) ^ b:=by
  cases b with
  | ofNat n => simp [pow3NRat,nVal]
  | negSucc n => simp only [pow3NRat,nVal,Int.negSucc_eq,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]; rw [show -(n + 1:ℤ) = -((n + 1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]; simp
lemma fastWin_noEps {ij:Nat×Nat} {p:Bool} {info4:List Info4} {info3:List Info3}
    {xln xrn yln yrn:NRat} (hij:ij ∈ allNodes) (hnd:noEpsDep info4 info3=true) :
    fastWindowExprs ij p true info4 info3 xln xrn yln yrn =
    fastWindowExprs ij p false info4 info3 xln xrn yln yrn:=by
  unfold fastWindowExprs
  by_cases h0:ij.1=0
  · have hmem:nodeIdx ij - 2 ∈ [0,1,3,6,10,15]:=by
      have h:(allNodes.filter fun a => a.1 == 0).map (fun a => nodeIdx a - 2)=[0,1,3,6,10,15]:=by decide +kernel
      rw [← h]; exact List.mem_map.mpr ⟨ij,List.mem_filter.mpr ⟨hij,by simp [h0]⟩,rfl⟩
    have hq:=List.all_eq_true.mp hnd _ hmem
    simp only [Bool.not_eq_true',Bool.and_eq_false_iff] at hq
    have hb:Nat.beq ij.1 0=true:=Nat.beq_eq.mpr h0
    simp only [hb,↓reduceIte]
    rcases hq with hq4 | hq3
    · simp [hq4]
    · simp [hq3]
  · have hb:Nat.beq ij.1 0=false:=by cases h:Nat.beq ij.1 0; rfl; exact absurd (Nat.beq_eq.mp h) h0
    simp only [hb,Bool.false_eq_true,↓reduceIte]
lemma fastRefute_noEps {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3}
    (hnd:noEpsDep info4 info3=true) :
    fastRefuteFast true xl xr yl yr info4 info3=fastRefuteFast false xl xr yl yr info4 info3:=by
  unfold fastRefuteFast
  have hfm:∀ l:List (Nat×Nat),(∀ a ∈ l,a ∈ allNodes) →
      l.flatMap (fun ij => [fastWindowExprs ij false true info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr),
        fastWindowExprs ij true true info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)]) =
      l.flatMap (fun ij => [fastWindowExprs ij false false info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr),
        fastWindowExprs ij true false info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)]):=by
    intro l hl; induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons,fastWin_noEps (hl a List.mem_cons_self) hnd,
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  dsimp only; rw [hfm allNodes (fun _ h => h)]
lemma fastWin_spec {ij:Nat×Nat} {p epsRoot:Bool} {info4:List Info4} {info3:List Info3}
    {xl xr yl yr:QRat} {x y:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (h4:(4:ℚ) ^ (listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).a4 * x ≤ qVal (vNode ij) ∧
          qVal (vNode ij) < (4:ℚ) ^ ((listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).a4 + 1) * x)
    (h3:(3:ℚ) ^ (listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩).b3 * y ≤ qVal (vNode ij) ∧
          qVal (vNode ij) < (3:ℚ) ^ ((listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩).b3 + 1) * y) :
    let i4:=listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩
    let i3:=listGetD info3 (nodeIdx ij - 2) ⟨0,false,0,false⟩
    let epsNu:=if ij.1 == 0 then epsRoot else true
    let d:Int:=i4.a4 + i3.b3 + (if i4.p4 && i3.d3 then 1 else 0) - (if epsNu && i4.q4 && i3.q3 then 1 else 0)
    let ws:=fastWindowExprs ij p epsRoot info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)
    (∀ pw ∈ ws,0 < pw.loMin.2∧0 < pw.loMax.2∧0 < pw.hiLo.2∧0 < pw.hiHi.2) ∧
    (∃ pw ∈ ws,∀ w,nVal pw.loMax ≤ w → (if pw.hiStrict then w < nVal pw.hiLo else w ≤ nVal pw.hiLo) →
      3 / 4 * qVal (vNode ij) ≤ w → w ≤ qVal (vNode ij) → scP x y p d w) ∧
    (∀ w,3 / 4 * qVal (vNode ij) ≤ w → w ≤ qVal (vNode ij) → scP x y p d w →
      ∃ pw ∈ ws,nVal pw.loMin < w∧(if pw.hiStrict then w < nVal pw.hiHi else w ≤ nVal pw.hiHi) ∧
        ∀ u,3 / 4 * qVal (vNode ij) ≤ u → nVal pw.loMax ≤ u → u ≤ w → scP x y p d u):=by
  intro i4 i3 epsNu d ws
  have hxlv:=toNRat_val hxl_p.1.le; have hxrv:=toNRat_val hxr_p.1.le
  have hylv:=toNRat_val hyl_p.1.le; have hyrv:=toNRat_val hyr_p.1.le
  have hx_pos:0 < x:=lt_trans (div_pos (by exact_mod_cast hxl_p.1) (by exact_mod_cast hxl_p.2)) hx_lo
  have hy_pos:0 < y:=lt_trans (div_pos (by exact_mod_cast hyl_p.1) (by exact_mod_cast hyl_p.2)) hy_lo
  have hs_p:0 < (if p then (2,1) else (1,1):NRat).2:=by cases p <;> decide
  set s:ℚ:=if p then 2 else 1
  have hs_v:nVal (if p then (2,1) else (1,1):NRat)=s:=by cases p <;> simp [s,nVal]
  have hc4_p:=nMul_pos hs_p (pow4NRat_pos i4.a4).2
  have hc3_p:=nMul_pos hs_p (pow3NRat_pos i3.b3).2
  have hc4_v:nVal (nMul (if p then (2,1) else (1,1)) (pow4NRat i4.a4))=s * (4:ℚ) ^ i4.a4:=by
    rw [nMul_val hs_p (pow4NRat_pos i4.a4).2,hs_v,pow4NRat_val]
  have hc3_v:nVal (nMul (if p then (2,1) else (1,1)) (pow3NRat i3.b3))=s * (3:ℚ) ^ i3.b3:=by
    rw [nMul_val hs_p (pow3NRat_pos i3.b3).2,hs_v,pow3NRat_val]
  have h4p_pos:0 < s * (4:ℚ) ^ i4.a4:=mul_pos (by simp only [s]; split_ifs <;> norm_num) (by positivity)
  have h3p_pos:0 < s * (3:ℚ) ^ i3.b3:=mul_pos (by simp only [s]; split_ifs <;> norm_num) (by positivity)
  set c4:=nMul (if p then (2,1) else (1,1)) (pow4NRat i4.a4)
  set c3:=nMul (if p then (2,1) else (1,1)) (pow3NRat i3.b3)
  set t4:=s * (4:ℚ) ^ i4.a4 * x; set t3:=s * (3:ℚ) ^ i3.b3 * y
  have hpt4L:=nMul_pos (y:=toNRat xl) hc4_p hxl_p.2; have hpt4H:=nMul_pos (y:=toNRat xr) hc4_p hxr_p.2
  have hpt3L:=nMul_pos (y:=toNRat yl) hc3_p hyl_p.2; have hpt3H:=nMul_pos (y:=toNRat yr) hc3_p hyr_p.2
  have hc4u_p:=nMul_pos (x:=(4,1)) (y:=c4) (by decide) hc4_p
  have hc3u_p:=nMul_pos (x:=(3,1)) (y:=c3) (by decide) hc3_p
  have hc4d_p:=nMul_pos (x:=(1,4)) (y:=c4) (by decide) hc4_p
  have hc3d_p:=nMul_pos (x:=(1,3)) (y:=c3) (by decide) hc3_p
  have hpt4uL:=nMul_pos (y:=toNRat xl) hc4u_p hxl_p.2; have hpt4uH:=nMul_pos (y:=toNRat xr) hc4u_p hxr_p.2
  have hpt3uL:=nMul_pos (y:=toNRat yl) hc3u_p hyl_p.2; have hpt3uH:=nMul_pos (y:=toNRat yr) hc3u_p hyr_p.2
  have hpt4dL:=nMul_pos (y:=toNRat xl) hc4d_p hxl_p.2; have hpt4dH:=nMul_pos (y:=toNRat xr) hc4d_p hxr_p.2
  have hpt3dL:=nMul_pos (y:=toNRat yl) hc3d_p hyl_p.2; have hpt3dH:=nMul_pos (y:=toNRat yr) hc3d_p hyr_p.2
  have ht4_lo:nVal (nMul c4 (toNRat xl)) < t4:=by rw [nMul_val hc4_p hxl_p.2,hc4_v,hxlv]; exact mul_lt_mul_of_pos_left hx_lo h4p_pos
  have ht4_hi:t4 ≤ nVal (nMul c4 (toNRat xr)):=by rw [nMul_val hc4_p hxr_p.2,hc4_v,hxrv]; exact mul_le_mul_of_nonneg_left hx_hi h4p_pos.le
  have ht3_lo:nVal (nMul c3 (toNRat yl)) < t3:=by rw [nMul_val hc3_p hyl_p.2,hc3_v,hylv]; exact mul_lt_mul_of_pos_left hy_lo h3p_pos
  have ht3_hi:t3 ≤ nVal (nMul c3 (toNRat yr)):=by rw [nMul_val hc3_p hyr_p.2,hc3_v,hyrv]; exact mul_le_mul_of_nonneg_left hy_hi h3p_pos.le
  have ht4_lo':s * (4:ℚ) ^ i4.a4 * qVal xl < t4:=mul_lt_mul_of_pos_left hx_lo h4p_pos
  have ht4_hi':t4 ≤ s * (4:ℚ) ^ i4.a4 * qVal xr:=mul_le_mul_of_nonneg_left hx_hi h4p_pos.le
  have ht3_lo':s * (3:ℚ) ^ i3.b3 * qVal yl < t3:=mul_lt_mul_of_pos_left hy_lo h3p_pos
  have ht3_hi':t3 ≤ s * (3:ℚ) ^ i3.b3 * qVal yr:=mul_le_mul_of_nonneg_left hy_hi h3p_pos.le
  have ht4u_lo:nVal (nMul (nMul (4,1) c4) (toNRat xl)) < 4 * t4:=by rw [nMul_val hc4u_p hxl_p.2,nMul_val (by decide) hc4_p,hxlv,hc4_v,show nVal (4,1)=4 by norm_num [nVal],mul_assoc]; linarith
  have ht4u_hi:4 * t4 ≤ nVal (nMul (nMul (4,1) c4) (toNRat xr)):=by rw [nMul_val hc4u_p hxr_p.2,nMul_val (by decide) hc4_p,hxrv,hc4_v,show nVal (4,1)=4 by norm_num [nVal],mul_assoc]; linarith
  have ht3u_lo:nVal (nMul (nMul (3,1) c3) (toNRat yl)) < 3 * t3:=by rw [nMul_val hc3u_p hyl_p.2,nMul_val (by decide) hc3_p,hylv,hc3_v,show nVal (3,1)=3 by norm_num [nVal],mul_assoc]; linarith
  have ht3u_hi:3 * t3 ≤ nVal (nMul (nMul (3,1) c3) (toNRat yr)):=by rw [nMul_val hc3u_p hyr_p.2,nMul_val (by decide) hc3_p,hyrv,hc3_v,show nVal (3,1)=3 by norm_num [nVal],mul_assoc]; linarith
  have ht4d_lo:nVal (nMul (nMul (1,4) c4) (toNRat xl)) < t4 / 4:=by rw [nMul_val hc4d_p hxl_p.2,nMul_val (by decide) hc4_p,hxlv,hc4_v,show nVal (1,4)=1 / 4 by norm_num [nVal],mul_assoc]; linarith
  have ht4d_hi:t4 / 4 ≤ nVal (nMul (nMul (1,4) c4) (toNRat xr)):=by rw [nMul_val hc4d_p hxr_p.2,nMul_val (by decide) hc4_p,hxrv,hc4_v,show nVal (1,4)=1 / 4 by norm_num [nVal],mul_assoc]; linarith
  have ht3d_lo:nVal (nMul (nMul (1,3) c3) (toNRat yl)) < t3 / 3:=by rw [nMul_val hc3d_p hyl_p.2,nMul_val (by decide) hc3_p,hylv,hc3_v,show nVal (1,3)=1 / 3 by norm_num [nVal],mul_assoc]; linarith
  have ht3d_hi:t3 / 3 ≤ nVal (nMul (nMul (1,3) c3) (toNRat yr)):=by rw [nMul_val hc3d_p hyr_p.2,nMul_val (by decide) hc3_p,hyrv,hc3_v,show nVal (1,3)=1 / 3 by norm_num [nVal],mul_assoc]; linarith
  set d1:Int:=if i4.p4 && i3.d3 then 1 else 0
  set d2:Int:=if epsNu && i4.q4 && i3.q3 then 1 else 0
  set eff:Int:=if p then d1 - d2 - 1 else d1 - d2
  have heff_rng:eff=0∨eff=1∨eff = -1∨eff = -2:=by simp only [eff,d1,d2]; split_ifs <;> omega
  have hsc_eq:∀ w,3 / 4 * qVal (vNode ij) ≤ w → w ≤ qVal (vNode ij) →
      (scP x y p d w ↔
        if eff=0 then max t4 t3 ≤ w∧w < min (4 * t4) (3 * t3)
        else if eff=1 then 4 * t4 ≤ w∧w < 3 * t3∨3 * t3 ≤ w∧w < 4 * t4
        else if eff = -1 then t4 ≤ w∧w < t3∨t3 ≤ w∧w < t4
        else if eff = -2 then max (t4 / 4) (t3 / 3) ≤ w∧w < min t4 t3
        else False):=fun w hwl hwh => sc_window_cases (p:=p) (epsNu:=epsNu) (i4:=i4) (i3:=i3) hx_pos hy_pos hwl hwh h4 h3
  set t4L:=nMul c4 (toNRat xl); set t4H:=nMul c4 (toNRat xr)
  set t3L:=nMul c3 (toNRat yl); set t3H:=nMul c3 (toNRat yr)
  set t4uL:=nMul (nMul (4,1) c4) (toNRat xl); set t4uH:=nMul (nMul (4,1) c4) (toNRat xr)
  set t3uL:=nMul (nMul (3,1) c3) (toNRat yl); set t3uH:=nMul (nMul (3,1) c3) (toNRat yr)
  set t4dL:=nMul (nMul (1,4) c4) (toNRat xl); set t4dH:=nMul (nMul (1,4) c4) (toNRat xr)
  set t3dL:=nMul (nMul (1,3) c3) (toNRat yl); set t3dH:=nMul (nMul (1,3) c3) (toNRat yr)
  have hws_eq:ws =
      if eff=0 then
        (if nLe t4uL t3uH then [⟨nMax t4L t3L,nMax t4H t3H,t4uL,t4uH,true⟩] else []) ++
        (if nLt t3uL t4uH then [⟨nMax t4L t3L,nMax t4H t3H,t3uL,t3uH,true⟩] else [])
      else if eff=1 then
        (if nLt t4uL t3uH then [⟨t4uL,t4uH,t3uL,t3uH,true⟩] else []) ++
        (if nLt t3uL t4uH then [⟨t3uL,t3uH,t4uL,t4uH,true⟩] else [])
      else if eff = -1 then
        (if nLt t4L t3H then [⟨t4L,t4H,t3L,t3H,true⟩] else []) ++
        (if nLt t3L t4H then [⟨t3L,t3H,t4L,t4H,true⟩] else [])
      else if eff = -2 then
        (if nLe t4L t3H then [⟨nMax t4dL t3dL,nMax t4dH t3dH,t4L,t4H,true⟩] else []) ++
        (if nLt t3L t4H then [⟨nMax t4dL t3dL,nMax t4dH t3dH,t3L,t3H,true⟩] else [])
      else []:=by
    simp only [ws,fastWindowExprs,i4,i3,epsNu,eff,d1,d2,c4,c3,t4L,t4H,t3L,t3H,
      t4uL,t4uH,t3uL,t3uH,t4dL,t4dH,t3dL,t3dH,Int.sub_eq_add_neg]
    have hbeq:Nat.beq ij.1 0=(ij.1 == 0):=by cases ij.1 <;> rfl
    rw [hbeq]; simp only [beq_iff_eq,show ∀ a b:Int,(a + -b)=a - b from fun _ _ => by omega]
    cases p <;> rfl
  have hmem_if:∀ {α:Type} {c:Bool} {a b:α},b ∈ (if c then [a] else []) → b=a:=by
    intro _ c a b hm; cases c <;> simp at hm; exact hm
  refine ⟨?_,?_,?_⟩
  · intro pw hpw; rw [hws_eq] at hpw
    rcases heff_rng with he | he | he | he
    · rw [if_pos he] at hpw; rcases List.mem_append.mp hpw with h | h
      · rw [hmem_if h]; exact ⟨nMax_pos hpt4L hpt3L,nMax_pos hpt4H hpt3H,hpt4uL,hpt4uH⟩
      · rw [hmem_if h]; exact ⟨nMax_pos hpt4L hpt3L,nMax_pos hpt4H hpt3H,hpt3uL,hpt3uH⟩
    · rw [if_neg (by omega),if_pos he] at hpw; rcases List.mem_append.mp hpw with h | h
      · rw [hmem_if h]; exact ⟨hpt4uL,hpt4uH,hpt3uL,hpt3uH⟩
      · rw [hmem_if h]; exact ⟨hpt3uL,hpt3uH,hpt4uL,hpt4uH⟩
    · rw [if_neg (by omega),if_neg (by omega),if_pos he] at hpw; rcases List.mem_append.mp hpw with h | h
      · rw [hmem_if h]; exact ⟨hpt4L,hpt4H,hpt3L,hpt3H⟩
      · rw [hmem_if h]; exact ⟨hpt3L,hpt3H,hpt4L,hpt4H⟩
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he] at hpw; rcases List.mem_append.mp hpw with h | h
      · rw [hmem_if h]; exact ⟨nMax_pos hpt4dL hpt3dL,nMax_pos hpt4dH hpt3dH,hpt4L,hpt4H⟩
      · rw [hmem_if h]; exact ⟨nMax_pos hpt4dL hpt3dL,nMax_pos hpt4dH hpt3dH,hpt3L,hpt3H⟩
  · rw [hws_eq]; rcases heff_rng with he | he | he | he
    · rw [if_pos he]
      by_cases hcmp:4 * t4 ≤ 3 * t3
      · have hc:nLe t4uL t3uH=true:=(nLe_iff hpt4uL hpt3uH).mpr (by linarith)
        refine ⟨⟨nMax t4L t3L,nMax t4H t3H,t4uL,t4uH,true⟩,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_singleton_self _),fun w hlo hhi hwl hwh => ?_⟩
        rw [nMax_val hpt4H hpt3H] at hlo; dsimp only at hhi; rw [if_pos rfl] at hhi
        rw [hsc_eq w hwl hwh,if_pos he]
        exact ⟨max_le (le_trans ht4_hi (le_trans (le_max_left _ _) hlo)) (le_trans ht3_hi (le_trans (le_max_right _ _) hlo)),
               lt_min (lt_trans hhi ht4u_lo) (lt_of_lt_of_le (lt_trans hhi ht4u_lo) hcmp)⟩
      · have hc:nLt t3uL t4uH=true:=(nLt_iff hpt3uL hpt4uH).mpr (by linarith)
        refine ⟨⟨nMax t4L t3L,nMax t4H t3H,t3uL,t3uH,true⟩,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_singleton_self _),fun w hlo hhi hwl hwh => ?_⟩
        rw [nMax_val hpt4H hpt3H] at hlo; dsimp only at hhi; rw [if_pos rfl] at hhi
        rw [hsc_eq w hwl hwh,if_pos he]
        exact ⟨max_le (le_trans ht4_hi (le_trans (le_max_left _ _) hlo)) (le_trans ht3_hi (le_trans (le_max_right _ _) hlo)),
               lt_min (lt_trans (lt_trans hhi ht3u_lo) (lt_of_not_ge hcmp)) (lt_trans hhi ht3u_lo)⟩
    · rw [if_neg (by omega),if_pos he]
      by_cases hcmp:4 * t4 ≤ 3 * t3
      · have hc:nLt t4uL t3uH=true:=(nLt_iff hpt4uL hpt3uH).mpr (by linarith)
        refine ⟨⟨t4uL,t4uH,t3uL,t3uH,true⟩,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_singleton_self _),fun w hlo hhi hwl hwh => ?_⟩
        dsimp only at hhi; rw [if_pos rfl] at hhi; rw [hsc_eq w hwl hwh,if_neg (by omega),if_pos he]
        exact Or.inl ⟨le_trans ht4u_hi hlo,lt_trans hhi ht3u_lo⟩
      · have hc:nLt t3uL t4uH=true:=(nLt_iff hpt3uL hpt4uH).mpr (by linarith)
        refine ⟨⟨t3uL,t3uH,t4uL,t4uH,true⟩,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_singleton_self _),fun w hlo hhi hwl hwh => ?_⟩
        dsimp only at hhi; rw [if_pos rfl] at hhi; rw [hsc_eq w hwl hwh,if_neg (by omega),if_pos he]
        exact Or.inr ⟨le_trans ht3u_hi hlo,lt_trans hhi ht4u_lo⟩
    · rw [if_neg (by omega),if_neg (by omega),if_pos he]
      by_cases hcmp:t4 ≤ t3
      · have hc:nLt t4L t3H=true:=(nLt_iff hpt4L hpt3H).mpr (by linarith)
        refine ⟨⟨t4L,t4H,t3L,t3H,true⟩,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_singleton_self _),fun w hlo hhi hwl hwh => ?_⟩
        dsimp only at hhi; rw [if_pos rfl] at hhi; rw [hsc_eq w hwl hwh,if_neg (by omega),if_neg (by omega),if_pos he]
        exact Or.inl ⟨le_trans ht4_hi hlo,lt_trans hhi ht3_lo⟩
      · have hc:nLt t3L t4H=true:=(nLt_iff hpt3L hpt4H).mpr (by linarith)
        refine ⟨⟨t3L,t3H,t4L,t4H,true⟩,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_singleton_self _),fun w hlo hhi hwl hwh => ?_⟩
        dsimp only at hhi; rw [if_pos rfl] at hhi; rw [hsc_eq w hwl hwh,if_neg (by omega),if_neg (by omega),if_pos he]
        exact Or.inr ⟨le_trans ht3_hi hlo,lt_trans hhi ht4_lo⟩
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he]
      by_cases hcmp:t4 ≤ t3
      · have hc:nLe t4L t3H=true:=(nLe_iff hpt4L hpt3H).mpr (by linarith)
        refine ⟨⟨nMax t4dL t3dL,nMax t4dH t3dH,t4L,t4H,true⟩,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_singleton_self _),fun w hlo hhi hwl hwh => ?_⟩
        rw [nMax_val hpt4dH hpt3dH] at hlo; dsimp only at hhi; rw [if_pos rfl] at hhi
        rw [hsc_eq w hwl hwh,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he]
        exact ⟨max_le (le_trans ht4d_hi (le_trans (le_max_left _ _) hlo)) (le_trans ht3d_hi (le_trans (le_max_right _ _) hlo)),
               lt_min (lt_trans hhi ht4_lo) (lt_of_lt_of_le (lt_trans hhi ht4_lo) hcmp)⟩
      · have hc:nLt t3L t4H=true:=(nLt_iff hpt3L hpt4H).mpr (by linarith)
        refine ⟨⟨nMax t4dL t3dL,nMax t4dH t3dH,t3L,t3H,true⟩,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_singleton_self _),fun w hlo hhi hwl hwh => ?_⟩
        rw [nMax_val hpt4dH hpt3dH] at hlo; dsimp only at hhi; rw [if_pos rfl] at hhi
        rw [hsc_eq w hwl hwh,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he]
        exact ⟨max_le (le_trans ht4d_hi (le_trans (le_max_left _ _) hlo)) (le_trans ht3d_hi (le_trans (le_max_right _ _) hlo)),
               lt_min (lt_trans (lt_trans hhi ht3_lo) (lt_of_not_ge hcmp)) (lt_trans hhi ht3_lo)⟩
  · intro w hwl hwh hsc; rw [hsc_eq w hwl hwh] at hsc; rw [hws_eq]
    rcases heff_rng with he | he | he | he
    · rw [if_pos he] at hsc ⊢
      have hmin:nVal (nMax t4L t3L) < w:=by rw [nMax_val hpt4L hpt3L]; exact max_lt (lt_of_lt_of_le ht4_lo (le_trans (le_max_left _ _) hsc.1)) (lt_of_lt_of_le ht3_lo (le_trans (le_max_right _ _) hsc.1))
      have hsub:∀ u,3 / 4 * qVal (vNode ij) ≤ u → nVal (nMax t4H t3H) ≤ u → u ≤ w → scP x y p d u:=fun u hwl' hlu huw => by
        rw [nMax_val hpt4H hpt3H] at hlu; rw [hsc_eq u hwl' (le_trans huw hwh),if_pos he]
        exact ⟨max_le (le_trans ht4_hi (le_trans (le_max_left _ _) hlu)) (le_trans ht3_hi (le_trans (le_max_right _ _) hlu)),lt_of_le_of_lt huw hsc.2⟩
      by_cases hcmp:4 * t4 ≤ 3 * t3
      · have hc:nLe t4uL t3uH=true:=(nLe_iff hpt4uL hpt3uH).mpr (by linarith)
        exact ⟨⟨nMax t4L t3L,nMax t4H t3H,t4uL,t4uH,true⟩,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_singleton_self _),hmin,by dsimp only; rw [if_pos rfl]; exact lt_of_lt_of_le (lt_of_lt_of_le hsc.2 (min_le_left _ _)) ht4u_hi,hsub⟩
      · have hc:nLt t3uL t4uH=true:=(nLt_iff hpt3uL hpt4uH).mpr (by linarith)
        exact ⟨⟨nMax t4L t3L,nMax t4H t3H,t3uL,t3uH,true⟩,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_singleton_self _),hmin,by dsimp only; rw [if_pos rfl]; exact lt_of_lt_of_le (lt_of_lt_of_le hsc.2 (min_le_right _ _)) ht3u_hi,hsub⟩
    · rw [if_neg (by omega),if_pos he] at hsc ⊢
      rcases hsc with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · have hc:nLt t4uL t3uH=true:=(nLt_iff hpt4uL hpt3uH).mpr (by linarith)
        exact ⟨⟨t4uL,t4uH,t3uL,t3uH,true⟩,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_singleton_self _),lt_of_lt_of_le ht4u_lo hl,by dsimp only; rw [if_pos rfl]; exact lt_of_lt_of_le hr ht3u_hi,
          fun u hwl' hlu huw => by rw [hsc_eq u hwl' (le_trans huw hwh),if_neg (by omega),if_pos he]; exact Or.inl ⟨le_trans ht4u_hi hlu,lt_of_le_of_lt huw hr⟩⟩
      · have hc:nLt t3uL t4uH=true:=(nLt_iff hpt3uL hpt4uH).mpr (by linarith)
        exact ⟨⟨t3uL,t3uH,t4uL,t4uH,true⟩,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_singleton_self _),lt_of_lt_of_le ht3u_lo hl,by dsimp only; rw [if_pos rfl]; exact lt_of_lt_of_le hr ht4u_hi,
          fun u hwl' hlu huw => by rw [hsc_eq u hwl' (le_trans huw hwh),if_neg (by omega),if_pos he]; exact Or.inr ⟨le_trans ht3u_hi hlu,lt_of_le_of_lt huw hr⟩⟩
    · rw [if_neg (by omega),if_neg (by omega),if_pos he] at hsc ⊢
      rcases hsc with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · have hc:nLt t4L t3H=true:=(nLt_iff hpt4L hpt3H).mpr (by linarith)
        exact ⟨⟨t4L,t4H,t3L,t3H,true⟩,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_singleton_self _),lt_of_lt_of_le ht4_lo hl,by dsimp only; rw [if_pos rfl]; exact lt_of_lt_of_le hr ht3_hi,
          fun u hwl' hlu huw => by rw [hsc_eq u hwl' (le_trans huw hwh),if_neg (by omega),if_neg (by omega),if_pos he]; exact Or.inl ⟨le_trans ht4_hi hlu,lt_of_le_of_lt huw hr⟩⟩
      · have hc:nLt t3L t4H=true:=(nLt_iff hpt3L hpt4H).mpr (by linarith)
        exact ⟨⟨t3L,t3H,t4L,t4H,true⟩,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_singleton_self _),lt_of_lt_of_le ht3_lo hl,by dsimp only; rw [if_pos rfl]; exact lt_of_lt_of_le hr ht4_hi,
          fun u hwl' hlu huw => by rw [hsc_eq u hwl' (le_trans huw hwh),if_neg (by omega),if_neg (by omega),if_pos he]; exact Or.inr ⟨le_trans ht3_hi hlu,lt_of_le_of_lt huw hr⟩⟩
    · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he] at hsc ⊢
      have hmin:nVal (nMax t4dL t3dL) < w:=by rw [nMax_val hpt4dL hpt3dL]; exact max_lt (lt_of_lt_of_le ht4d_lo (le_trans (le_max_left _ _) hsc.1)) (lt_of_lt_of_le ht3d_lo (le_trans (le_max_right _ _) hsc.1))
      have hsub:∀ u,3 / 4 * qVal (vNode ij) ≤ u → nVal (nMax t4dH t3dH) ≤ u → u ≤ w → scP x y p d u:=fun u hwl' hlu huw => by
        rw [nMax_val hpt4dH hpt3dH] at hlu; rw [hsc_eq u hwl' (le_trans huw hwh),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos he]
        exact ⟨max_le (le_trans ht4d_hi (le_trans (le_max_left _ _) hlu)) (le_trans ht3d_hi (le_trans (le_max_right _ _) hlu)),lt_of_le_of_lt huw hsc.2⟩
      by_cases hcmp:t4 ≤ t3
      · have hc:nLe t4L t3H=true:=(nLe_iff hpt4L hpt3H).mpr (by linarith)
        exact ⟨⟨nMax t4dL t3dL,nMax t4dH t3dH,t4L,t4H,true⟩,List.mem_append_left _ (by rw [if_pos hc]; exact List.mem_singleton_self _),hmin,by dsimp only; rw [if_pos rfl]; exact lt_of_lt_of_le (lt_of_lt_of_le hsc.2 (min_le_left _ _)) ht4_hi,hsub⟩
      · have hc:nLt t3L t4H=true:=(nLt_iff hpt3L hpt4H).mpr (by linarith)
        exact ⟨⟨nMax t4dL t3dL,nMax t4dH t3dH,t3L,t3H,true⟩,List.mem_append_right _ (by rw [if_pos hc]; exact List.mem_singleton_self _),hmin,by dsimp only; rw [if_pos rfl]; exact lt_of_lt_of_le (lt_of_lt_of_le hsc.2 (min_le_right _ _)) ht3_hi,hsub⟩
lemma evalP_foldl_fast {z v:ℚ} {vn:NRat} (hvn_p:0 < vn.2) (hvn_v:nVal vn=v)
    (hzv:z ≤ v) (ws:List FastWin) (lbF ubF:FastWin → NRat)
    (hwf:∀ pw ∈ ws,0 < pw.hiHi.2∧0 < (lbF pw).2∧0 < (ubF pw).2)
    (hvn_gl:∀ q,q ≤ z → GoodLo z q → q < v)
    (init:Bool×NRat×NRat)
    (hi:0 < init.2.1.2∧0 < init.2.2.2) :
    let res:=ws.foldl (fun (ok,zlo,zhi) pw =>
      let lb:=lbF pw; let hiB:=nMin vn pw.hiHi
      if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok,zlo,zhi)
      else (true,nMin zlo lb,nMax zhi (nMin hiB (ubF pw)))) init
    0 < res.2.1.2∧0 < res.2.2.2 ∧
    (init.1=true → res.1=true∧nVal res.2.1 ≤ nVal init.2.1∧nVal init.2.2 ≤ nVal res.2.2) ∧
    (∀ pw ∈ ws,nVal (lbF pw) ≤ z → z ≤ nVal (ubF pw) → GoodLo z (nVal (lbF pw)) →
      (if pw.hiStrict then z < nVal pw.hiHi else z ≤ nVal pw.hiHi) →
      res.1=true∧nVal res.2.1 ≤ z∧z ≤ nVal res.2.2∧GoodLo z (nVal res.2.1)):=by
  induction ws generalizing init with
  | nil =>
    refine ⟨hi.1,hi.2,fun h => ⟨h,le_rfl,le_rfl⟩,fun _ hm => by simp at hm⟩
  | cons pw rest ihw =>
    have hpw:=hwf pw List.mem_cons_self
    have hhiB_p:=nMin_pos hvn_p hpw.1
    have hhiB_v:nVal (nMin vn pw.hiHi)=min v (nVal pw.hiHi):=by rw [nMin_val hvn_p hpw.1,hvn_v]
    set nxt:=if (if pw.hiStrict then nLe (nMin vn pw.hiHi) (lbF pw) else nLt (nMin vn pw.hiHi) (lbF pw))
      then init else (true,nMin init.2.1 (lbF pw),nMax init.2.2 (nMin (nMin vn pw.hiHi) (ubF pw)))
    have hnxt_p:0 < nxt.2.1.2∧0 < nxt.2.2.2:=by
      by_cases hsk:(if pw.hiStrict then nLe (nMin vn pw.hiHi) (lbF pw) else nLt (nMin vn pw.hiHi) (lbF pw))=true
      · dsimp only [nxt]; rw [if_pos hsk]; exact hi
      · dsimp only [nxt]; rw [if_neg hsk]; exact ⟨nMin_pos hi.1 hpw.2.1,nMax_pos hi.2 (nMin_pos hhiB_p hpw.2.2)⟩
    have hnxt_mono:init.1=true → nxt.1=true∧nVal nxt.2.1 ≤ nVal init.2.1∧nVal init.2.2 ≤ nVal nxt.2.2:=by
      intro h1
      by_cases hsk:(if pw.hiStrict then nLe (nMin vn pw.hiHi) (lbF pw) else nLt (nMin vn pw.hiHi) (lbF pw))=true
      · dsimp only [nxt]; rw [if_pos hsk]; exact ⟨h1,le_rfl,le_rfl⟩
      · dsimp only [nxt]; rw [if_neg hsk]; refine ⟨rfl,?_,?_⟩
        · rw [nMin_val hi.1 hpw.2.1]; exact min_le_left _ _
        · rw [nMax_val hi.2 (nMin_pos hhiB_p hpw.2.2)]; exact le_max_left _ _
    have hfin:=ihw (fun x hx => hwf x (List.mem_cons_of_mem _ hx)) nxt hnxt_p
    refine ⟨hfin.1,hfin.2.1,fun h1 => ?_,fun q hqm hql hqu hqgl hqh => ?_⟩
    · have hm1:=hnxt_mono h1; have hm2:=hfin.2.2.1 hm1.1
      exact ⟨hm2.1,le_trans hm2.2.1 hm1.2.1,le_trans hm1.2.2 hm2.2.2⟩
    · rcases List.mem_cons.mp hqm with rfl | hqr
      · have hhit:nxt.1=true∧nVal nxt.2.1 ≤ z∧z ≤ nVal nxt.2.2∧GoodLo z (nVal nxt.2.1):=by
          by_cases hsk:(if q.hiStrict then nLe (nMin vn q.hiHi) (lbF q) else nLt (nMin vn q.hiHi) (lbF q))=true
          · exfalso
            have hltv:=hvn_gl _ hql hqgl
            cases hs:q.hiStrict
            · simp only [hs,Bool.false_eq_true,↓reduceIte] at hsk hqh
              have:=(nLt_iff hhiB_p hpw.2.1).mp hsk; rw [hhiB_v] at this
              rcases min_cases v (nVal q.hiHi) with ⟨hmin,_⟩ | ⟨hmin,_⟩ <;> linarith
            · simp only [hs,↓reduceIte] at hsk hqh
              have:=(nLe_iff hhiB_p hpw.2.1).mp hsk; rw [hhiB_v] at this
              rcases min_cases v (nVal q.hiHi) with ⟨he,_⟩ | ⟨he,_⟩ <;> linarith
          · dsimp only [nxt]; rw [if_neg hsk]
            have hz_hi:z ≤ nVal q.hiHi:=by
              cases hs:q.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hqh <;> linarith
            refine ⟨rfl,?_,?_,?_⟩
            · rw [nMin_val hi.1 hpw.2.1]; exact le_trans (min_le_right _ _) hql
            · rw [nMax_val hi.2 (nMin_pos hhiB_p hpw.2.2),nMin_val hhiB_p hpw.2.2,hhiB_v]
              exact le_trans (le_min (le_min hzv hz_hi) hqu) (le_max_right _ _)
            · rw [nMin_val hi.1 hpw.2.1]; exact goodLo_of_le (min_le_right _ _) hql hqgl
        have hm:=hfin.2.2.1 hhit.1
        exact ⟨hm.1,le_trans hm.2.1 hhit.2.1,le_trans hhit.2.2.1 hm.2.2,
          goodLo_of_le hm.2.1 hhit.2.1 hhit.2.2.2⟩
      · exact hfin.2.2.2 q hqr hql hqu hqgl hqh
lemma wsPref_foldl_fast {z v:ℚ} {vn:NRat} (hvn_p:0 < vn.2) (hvn_v:nVal vn=v)
    (hzv:z ≤ v) (ws:List FastWin) (lbF ubF:FastWin → NRat)
    (hwf:∀ pw ∈ ws,0 < pw.hiLo.2∧0 < pw.hiHi.2∧0 < (lbF pw).2∧0 < (ubF pw).2)
    (init:Bool×NRat×NRat)
    (hi:0 < init.2.1.2∧0 < init.2.2.2) :
    let res:=ws.foldl (fun (aok,zlo,zhi) pw =>
      let lb:=lbF pw; let ub:=ubF pw
      let ok1:=nLe ub vn && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
      (aok && ok1,nMin zlo lb,nMax zhi (nMin vn (nMin pw.hiHi ub)))) init
    0 < res.2.1.2∧0 < res.2.2.2 ∧
    (init.1=true → nVal res.2.1 ≤ nVal init.2.1∧nVal init.2.2 ≤ nVal res.2.2) ∧
    (∀ pw ∈ ws,res.1=true →
      nVal (ubF pw) ≤ v∧(if pw.hiStrict then nVal (ubF pw) < nVal pw.hiLo else nVal (ubF pw) ≤ nVal pw.hiLo)) ∧
    (∀ pw ∈ ws,nVal (lbF pw) ≤ z → z ≤ nVal (ubF pw) → GoodLo z (nVal (lbF pw)) →
      (if pw.hiStrict then z < nVal pw.hiHi else z ≤ nVal pw.hiHi) →
      nVal res.2.1 ≤ z∧z ≤ nVal res.2.2∧GoodLo z (nVal res.2.1)):=by
  induction ws generalizing init with
  | nil => exact ⟨hi.1,hi.2,fun _ => ⟨le_rfl,le_rfl⟩,fun _ hm => by simp at hm,fun _ hm => by simp at hm⟩
  | cons pw rest ihw =>
    have hpw:=hwf pw List.mem_cons_self
    set ok1:=nLe (ubF pw) vn && (if pw.hiStrict then nLt (ubF pw) pw.hiLo else nLe (ubF pw) pw.hiLo)
    set nxt:=(init.1 && ok1,nMin init.2.1 (lbF pw),nMax init.2.2 (nMin vn (nMin pw.hiHi (ubF pw))))
    have hnxt_p:0 < nxt.2.1.2∧0 < nxt.2.2.2 :=
      ⟨nMin_pos hi.1 hpw.2.2.1,nMax_pos hi.2 (nMin_pos hvn_p (nMin_pos hpw.2.1 hpw.2.2.2))⟩
    have hstep_b:∀ (l:List FastWin) (a:Bool×NRat×NRat),0 < a.2.1.2∧0 < a.2.2.2 →
        (∀ q ∈ l,0 < (lbF q).2∧0 < (ubF q).2∧0 < q.hiHi.2) →
        let r:=l.foldl (fun (aok,zlo,zhi) p =>
          (aok && (nLe (ubF p) vn && (if p.hiStrict then nLt (ubF p) p.hiLo else nLe (ubF p) p.hiLo)),
           nMin zlo (lbF p),nMax zhi (nMin vn (nMin p.hiHi (ubF p))))) a
        (r.1=true → a.1=true)∧nVal r.2.1 ≤ nVal a.2.1∧nVal a.2.2 ≤ nVal r.2.2:=by
      intro l; induction l with
      | nil => intro a _ _; exact ⟨id,le_rfl,le_rfl⟩
      | cons q qs ihq =>
        intro a ha hql
        have hq:=hql q List.mem_cons_self
        have ha':0 < (nMin a.2.1 (lbF q)).2∧0 < (nMax a.2.2 (nMin vn (nMin q.hiHi (ubF q)))).2 :=
          ⟨nMin_pos ha.1 hq.1,nMax_pos ha.2 (nMin_pos hvn_p (nMin_pos hq.2.2 hq.2.1))⟩
        have ht:=ihq (a.1 && (nLe (ubF q) vn && if q.hiStrict then nLt (ubF q) q.hiLo else nLe (ubF q) q.hiLo),nMin a.2.1 (lbF q),nMax a.2.2 (nMin vn (nMin q.hiHi (ubF q)))) ha' (fun x hx => hql x (List.mem_cons_of_mem _ hx))
        refine ⟨fun hr => (Bool.and_eq_true _ _ |>.mp (ht.1 hr)).1,
          le_trans ht.2.1 (by rw [nMin_val ha.1 hq.1]; exact min_le_left _ _),
          le_trans (by rw [nMax_val ha.2 (nMin_pos hvn_p (nMin_pos hq.2.2 hq.2.1))]; exact le_max_left _ _) ht.2.2⟩
    have hrest_wf:=fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have hfin:=ihw hrest_wf nxt hnxt_p
    have hrb:=hstep_b rest nxt hnxt_p (fun x hx => have h:=hrest_wf x hx; ⟨h.2.2.1,h.2.2.2,h.2.1⟩)
    refine ⟨hfin.1,hfin.2.1,
      fun _ => ⟨le_trans hrb.2.1 (by rw [nMin_val hi.1 hpw.2.2.1]; exact min_le_left _ _),
                le_trans (by rw [nMax_val hi.2 (nMin_pos hvn_p (nMin_pos hpw.2.1 hpw.2.2.2))]; exact le_max_left _ _) hrb.2.2⟩,
      fun q hqm hr => ?_,fun q hqm hql hqu hqgl hqh => ?_⟩
    · rcases List.mem_cons.mp hqm with rfl | hqr
      · have hok:=(Bool.and_eq_true _ _ |>.mp (hrb.1 hr)).2
        simp only [ok1,Bool.and_eq_true] at hok
        refine ⟨by rw [← hvn_v]; exact (nLe_iff hpw.2.2.2 hvn_p).mp hok.1,?_⟩
        cases hs:q.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hok ⊢
        · exact (nLe_iff hpw.2.2.2 hpw.1).mp hok.2
        · exact (nLt_iff hpw.2.2.2 hpw.1).mp hok.2
      · exact hfin.2.2.2.1 q hqr hr
    · rcases List.mem_cons.mp hqm with rfl | hqr
      · have hz_hi:z ≤ nVal q.hiHi:=by cases hs:q.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hqh <;> linarith
        have h1:nVal nxt.2.1 ≤ z:=by rw [nMin_val hi.1 hpw.2.2.1]; exact le_trans (min_le_right _ _) hql
        have h2:z ≤ nVal nxt.2.2:=by
          rw [nMax_val hi.2 (nMin_pos hvn_p (nMin_pos hpw.2.1 hpw.2.2.2)),
              nMin_val hvn_p (nMin_pos hpw.2.1 hpw.2.2.2),nMin_val hpw.2.1 hpw.2.2.2,hvn_v]
          exact le_trans (le_min hzv (le_min hz_hi hqu)) (le_max_right _ _)
        exact ⟨le_trans hrb.2.1 h1,le_trans h2 hrb.2.2,
          goodLo_of_le hrb.2.1 h1 (by rw [nMin_val hi.1 hpw.2.2.1]; exact goodLo_of_le (min_le_right _ _) hql hqgl)⟩
      · exact hfin.2.2.2.2 q hqr hql hqu hqgl hqh
lemma merge_resFT {z:ℚ} {p:Bool} {rF rT:Bool×NRat×NRat}
    (hF:0 < rF.2.1.2∧0 < rF.2.2.2∧(p=false → rF.1=true∧nVal rF.2.1 ≤ z∧z ≤ nVal rF.2.2∧GoodLo z (nVal rF.2.1)))
    (hT:0 < rT.2.1.2∧0 < rT.2.2.2∧(p=true → rT.1=true∧nVal rT.2.1 ≤ z∧z ≤ nVal rT.2.2∧GoodLo z (nVal rT.2.1))) :
    let zlo:=if rF.1 && rT.1 then nMin rF.2.1 rT.2.1 else if rF.1 then rF.2.1 else rT.2.1
    let zhi:=if rF.1 && rT.1 then nMax rF.2.2 rT.2.2 else if rF.1 then rF.2.2 else rT.2.2
    (!rF.1 && !rT.1)=false∧0 < zlo.2∧0 < zhi.2 ∧
    (p=false → rF.1=true)∧(p=true → rT.1=true) ∧
    nVal zlo ≤ z∧z ≤ nVal zhi∧GoodLo z (nVal zlo):=by
  dsimp only
  have hs:rF.1=true∨rT.1=true:=by cases hp:p; exact Or.inl (hF.2.2 hp).1; exact Or.inr (hT.2.2 hp).1
  refine ⟨by rcases hs with h | h <;> simp [h],
    by split_ifs <;> [exact nMin_pos hF.1 hT.1; exact hF.1; exact hT.1],
    by split_ifs <;> [exact nMax_pos hF.2.1 hT.2.1; exact hF.2.1; exact hT.2.1],
    fun hp => (hF.2.2 hp).1,fun hp => (hT.2.2 hp).1,?_,?_,?_⟩
  · cases hp:p
    · have hf:=hF.2.2 hp; split_ifs with hb h1
      · rw [nMin_val hF.1 hT.1]; exact le_trans (min_le_left _ _) hf.2.1
      · exact hf.2.1
      · simp [hf.1] at h1
    · have ht:=hT.2.2 hp; split_ifs with hb h1
      · rw [nMin_val hF.1 hT.1]; exact le_trans (min_le_right _ _) ht.2.1
      · simp [ht.1,h1] at hb
      · exact ht.2.1
  · cases hp:p
    · have hf:=hF.2.2 hp; split_ifs with hb h1
      · rw [nMax_val hF.2.1 hT.2.1]; exact le_trans hf.2.2.1 (le_max_left _ _)
      · exact hf.2.2.1
      · simp [hf.1] at h1
    · have ht:=hT.2.2 hp; split_ifs with hb h1
      · rw [nMax_val hF.2.1 hT.2.1]; exact le_trans ht.2.2.1 (le_max_right _ _)
      · simp [ht.1,h1] at hb
      · exact ht.2.2.1
  · cases hp:p
    · have hf:=hF.2.2 hp; split_ifs with hb h1
      · rw [nMin_val hF.1 hT.1]; exact goodLo_of_le (min_le_left _ _) hf.2.1 hf.2.2.2
      · exact hf.2.2.2
      · simp [hf.1] at h1
    · have ht:=hT.2.2 hp; split_ifs with hb h1
      · rw [nMin_val hF.1 hT.1]; exact goodLo_of_le (min_le_right _ _) ht.2.1 ht.2.2.2
      · simp [ht.1,h1] at hb
      · exact ht.2.2.2
lemma fastRefuteFast_sound {e:Bool} {xl xr yl yr:QRat} {info4:List Info4} {info3:List Info3} {x y:ℚ}
    (hxl_p:0 < xl.1∧0 < xl.2) (hxr_p:0 < xr.1∧0 < xr.2)
    (hyl_p:0 < yl.1∧0 < yl.2) (hyr_p:0 < yr.1∧0 < yr.2)
    (hx_lo:qVal xl < x) (hx_hi:x ≤ qVal xr) (hy_lo:qVal yl < y) (hy_hi:y ≤ qVal yr)
    (hchk4:xIntOk xl xr info4=true) (hchk3:yIntOk yl yr info3=true)
    (hfast:fastRefuteFast e xl xr yl yr info4 info3=true):¬ solP e x y:=by
  intro hsol
  rcases solP_to_cell_hyps hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi hchk4 hchk3 hsol with ⟨s,hnodes,hroot⟩
  unfold fastRefuteFast at hfast
  set winMap:=allNodes.flatMap fun ij =>
    [fastWindowExprs ij false e info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr),
     fastWindowExprs ij true e info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr)]
  have hgetW:∀ ij ∈ allNodes,∀ p:Bool,
      listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) [] =
      fastWindowExprs ij p e info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr):=by
    intro ij hij p; rcases nodeIdx_allNodes_idx hij with ⟨k,hk21,hget,hk_eq⟩
    rw [hk_eq,listGetD_flatMap2 allNodes _ _ (0,0) k p (by rw [allNodes_len]; exact hk21),hget]; cases p <;> rfl
  have hgo:∀ (order:List (Nat×Nat)) (st:List (Nat×Bool×Bool×NRat×NRat)),
      order.Pairwise (fun a b => b.1 + b.2 ≤ a.1 + a.2) → order.Nodup →
      (∀ ij ∈ order,1 ≤ ij.1 + ij.2∧ij.1 + ij.2 ≤ 5) →
      (∀ ij ∈ allNodes,ij≠(0,0) → ij ∉ order →
        match st.find? (fun (k,_) => k == nodeIdx ij) with
        | some (_,f,t,zlo,zhi) =>
          0 < zlo.2∧0 < zhi.2∧((s ij).1=false → f=true)∧((s ij).1=true → t=true) ∧
          nVal zlo ≤ (s ij).2∧(s ij).2 ≤ nVal zhi∧GoodLo (s ij).2 (nVal zlo)
        | none => False) →
      fastRefutePropFast info4 winMap order st=true → False:=by
    intro order; induction order with
    | nil =>
      intro st _ _ _ hst hfp; unfold fastRefutePropFast at hfp; dsimp only at hfp
      have hs5:=hst (1,0) (allNodes_mem_iff (by omega)) (by decide) (by simp)
      have hs7:=hst (0,1) (allNodes_mem_iff (by omega)) (by decide) (by simp)
      cases hf5:st.find? (fun (k,_) => k == nodeIdx (1,0)) with
      | none => rw [hf5] at hs5; exact hs5
      | some e5 =>
        cases hf7:st.find? (fun (k,_) => k == nodeIdx (0,1)) with
        | none => rw [hf7] at hs7; exact hs7
        | some e7 =>
          simp only [hf5,hf7] at hs5 hs7 hfp
          rcases e5 with ⟨_,f5,t5,z5l,z5h⟩; rcases e7 with ⟨_,f7,t7,z7l,z7h⟩
          dsimp only at hs5 hs7 hfp
          rcases List.any_eq_true.mp hfp with ⟨pr,_,hpr⟩
          simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at hpr
          have h00_mem:(0,0) ∈ allNodes:=allNodes_mem_iff (by omega)
          have hcx:=checkX_at hxl_p hxr_p hx_lo hx_hi h00_mem hchk4
          have hcy:=checkY_at hyl_p hyr_p hy_lo hy_hi h00_mem hchk3
          have hspec:=fastWin_spec (ij:=(0,0)) (p:=pr) (epsRoot:=e)
            hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi ⟨hcx.1,hcx.2.1⟩ ⟨hcy.1,hcy.2.1⟩
          rcases hspec.2.1 with ⟨pw,hpw,hsc_pw⟩
          have hws:=hspec.1 pw hpw
          have hok:=List.all_eq_true.mp hpr.2 pw (by rw [hgetW (0,0) h00_mem pr]; exact hpw)
          simp only [Bool.and_eq_true] at hok
          set g5:Nat:=if pr then (if f5 then 6 else 4) else (if t5 then 6 else 4)
          set g7:Nat:=if pr then (if f7 then 6 else 4) else (if t7 then 6 else 4)
          have h5_le:(if pr=(s (1,0)).1 then (4:ℚ) else 6) * (s (1,0)).2 ≤ nVal (g5 * z5h.1,z5h.2):=by
            have hg_le:(if pr=(s (1,0)).1 then (4:ℚ) else 6) ≤ (g5:ℚ):=by
              cases pr <;> cases hp5:(s (1,0)).1 <;> simp only [g5,Bool.false_eq_true,↓reduceIte]
              · split_ifs <;> norm_num
              · rw [hs5.2.2.2.1 hp5]; norm_num
              · rw [hs5.2.2.1 hp5]; norm_num
              · split_ifs <;> norm_num
            have hz5_nn:0 ≤ (s (1,0)).2:=le_trans (nVal_nonneg _) hs5.2.2.2.2.1
            have:nVal (g5 * z5h.1,z5h.2)=(g5:ℚ) * nVal z5h:=by simp only [nVal,Nat.cast_mul]; ring
            rw [this]; exact mul_le_mul hg_le hs5.2.2.2.2.2.1 hz5_nn (by positivity)
          have h7_le:(if pr=(s (0,1)).1 then (4:ℚ) else 6) * (s (0,1)).2 ≤ nVal (g7 * z7h.1,z7h.2):=by
            have hg_le:(if pr=(s (0,1)).1 then (4:ℚ) else 6) ≤ (g7:ℚ):=by
              cases pr <;> cases hp7:(s (0,1)).1 <;> simp only [g7,Bool.false_eq_true,↓reduceIte]
              · split_ifs <;> norm_num
              · rw [hs7.2.2.2.1 hp7]; norm_num
              · rw [hs7.2.2.1 hp7]; norm_num
              · split_ifs <;> norm_num
            have hz7_nn:0 ≤ (s (0,1)).2:=le_trans (nVal_nonneg _) hs7.2.2.2.2.1
            have:nVal (g7 * z7h.1,z7h.2)=(g7:ℚ) * nVal z7h:=by simp only [nVal,Nat.cast_mul]; ring
            rw [this]; exact mul_le_mul hg_le hs7.2.2.2.2.2.1 hz7_nn (by positivity)
          set ubN:=nMax (nMax (3,4) pw.loMax) (nMax (g5 * z5h.1,z5h.2) (g7 * z7h.1,z7h.2))
          have hub_p:0 < ubN.2:=nMax_pos (nMax_pos (by decide) hws.2.1) (nMax_pos hs5.2.1 hs7.2.1)
          have hub_v:nVal ubN=max (max (3 / 4:ℚ) (nVal pw.loMax))
              (max (nVal (g5 * z5h.1,z5h.2)) (nVal (g7 * z7h.1,z7h.2))):=by
            have h34p:(0:ℕ) < (3,4).2:=by decide
            have h5p:(0:ℕ) < (g5 * z5h.1,z5h.2).2:=hs5.2.1
            have h7p:(0:ℕ) < (g7 * z7h.1,z7h.2).2:=hs7.2.1
            dsimp only [ubN]
            rw [nMax_val (nMax_pos h34p hws.2.1) (nMax_pos h5p h7p),
              nMax_val h34p hws.2.1,nMax_val h5p h7p]
            norm_num [nVal]
          have hub_1:nVal ubN ≤ 1:=by simpa [nVal] using (nLe_iff hub_p (by decide:0 < (1,1).2)).mp hok.1
          have hub_hi:if pw.hiStrict then nVal ubN < nVal pw.hiLo else nVal ubN ≤ nVal pw.hiLo:=by
            cases hs:pw.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hok ⊢
            · exact (nLe_iff hub_p hws.2.2.1).mp hok.2
            · exact (nLt_iff hub_p hws.2.2.1).mp hok.2
          have hlb_le:lbP 1 pr (s (1,0)) (s (0,1)) ≤ nVal ubN:=by
            rw [hub_v]; simp only [lbP,mul_one]
            exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
              (max_le (le_trans h5_le (le_trans (le_max_left _ _) (le_max_right _ _)))
                      (le_trans h7_le (le_trans (le_max_right _ _) (le_max_right _ _))))
          have hsc:=hsc_pw (nVal ubN) (by rw [hub_v]; exact le_trans (le_max_right _ _) (le_max_left _ _))
            hub_hi (by rw [hub_v]; norm_num [vNode,qVal])
            (by simpa [vNode,qVal] using hub_1)
          exact hroot pr (nVal ubN) hlb_le hub_1 (by simpa [nodeIdx,show (0:ℕ) == 0 from rfl] using hsc)
    | cons ij rest ih =>
      intro st hpw hndup hord hst hfp; unfold fastRefutePropFast at hfp; dsimp only at hfp
      have hij_b:=hord ij List.mem_cons_self
      have hij_mem:ij ∈ allNodes:=allNodes_mem_iff hij_b.2
      have hnd:=hnodes ij.1 ij.2 hij_b.1 hij_b.2
      have hcx:=checkX_at hxl_p hxr_p hx_lo hx_hi hij_mem hchk4
      have hcy:=checkY_at hyl_p hyr_p hy_lo hy_hi hij_mem hchk3
      have hvn_p:(0:ℕ) < (1,5 ^ ij.1 * 7 ^ ij.2).2:=(vNode_pos ij).2
      have hvn_v:nVal (1,5 ^ ij.1 * 7 ^ ij.2)=qVal (vNode ij):=by simp [nVal,qVal,vNode]
      have hbase_p:(0:ℕ) < (3,4 * (5 ^ ij.1 * 7 ^ ij.2)).2:=by positivity
      have hbase_v:nVal (3,4 * (5 ^ ij.1 * 7 ^ ij.2))=3 / 4 * qVal (vNode ij):=by simp [nVal,qVal,vNode]; ring
      have hws_all:=fun p => fastWin_spec (ij:=ij) (p:=p) (epsRoot:=e)
        hxl_p hxr_p hyl_p hyr_p hx_lo hx_hi hy_lo hy_hi ⟨hcx.1,hcx.2.1⟩ ⟨hcy.1,hcy.2.1⟩
      have hrec:∀ ent:Bool×Bool×NRat×NRat,
          0 < ent.2.2.1.2 → 0 < ent.2.2.2.2 →
          ((s ij).1=false → ent.1=true) → ((s ij).1=true → ent.2.1=true) →
          nVal ent.2.2.1 ≤ (s ij).2 → (s ij).2 ≤ nVal ent.2.2.2 → GoodLo (s ij).2 (nVal ent.2.2.1) →
          fastRefutePropFast info4 winMap rest ((nodeIdx ij,ent) :: st)=true → False:=by
        intro ent hlp hhp hf ht hl hh hg hnext
        apply ih ((nodeIdx ij,ent) :: st) (List.pairwise_cons.mp hpw).2 (List.nodup_cons.mp hndup).2
          (fun a ha => hord a (List.mem_cons_of_mem _ ha))
        · intro a ha ha0 han; simp only [List.find?]
          by_cases hbeq:(nodeIdx ij == nodeIdx a)=true
          · rw [hbeq]; have heq:=nodeIdx_inj ha hij_mem (beq_iff_eq.mp hbeq).symm
            subst heq; exact ⟨hlp,hhp,hf,ht,hl,hh,hg⟩
          · rw [Bool.eq_false_iff.mpr hbeq]
            exact hst a ha ha0 (fun hm => by rcases List.mem_cons.mp hm with rfl | hm'; simp at hbeq; exact han hm')
        · exact hnext
      have hvn_gl:∀ q,q ≤ (s ij).2 → GoodLo (s ij).2 q → q < qVal (vNode ij):=fun q hq hg => by
        rw [← hvn_v]; exact lt_vn_of_goodLo hq (by rw [hvn_v]; exact hnd.2.1) hg
      by_cases hleaf:(ij.1 + ij.2 == 5)=true
      · rw [if_pos hleaf] at hfp
        have hnmin_self:∀ a:NRat,nMin a a=a:=fun a => by
          unfold nMin; simp [nLe]
        have hev:∀ p:Bool,
            let res:=(listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []).foldl
              (fun (ok,zlo,zhi) pw =>
                let loMin:=nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin
                let hiB:=nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi
                if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok,zlo,zhi)
                else (true,nMin zlo loMin,nMax zhi hiB)) (false,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1))
            0 < res.2.1.2∧0 < res.2.2.2 ∧
            ((s ij).1=p → res.1=true∧nVal res.2.1 ≤ (s ij).2∧(s ij).2 ≤ nVal res.2.2∧GoodLo (s ij).2 (nVal res.2.1)):=by
          intro p; rw [hgetW ij hij_mem p]
          have hfeq:∀ (ws:List FastWin) (init:Bool×NRat×NRat),
              ws.foldl (fun (ok,zlo,zhi) pw =>
                let loMin:=nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin
                let hiB:=nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi
                if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok,zlo,zhi)
                else (true,nMin zlo loMin,nMax zhi hiB)) init =
              ws.foldl (fun (ok,zlo,zhi) pw =>
                let lb:=nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin
                let hiB:=nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi
                if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok,zlo,zhi)
                else (true,nMin zlo lb,nMax zhi (nMin hiB (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)))) init:=by
            intro ws init; induction ws generalizing init with
            | nil => rfl
            | cons pw rest ihw => simp only [List.foldl_cons,hnmin_self]
          dsimp only; rw [hfeq]
          have hf:=evalP_foldl_fast (z:=(s ij).2) (v:=qVal (vNode ij)) (vn:=(1,5 ^ ij.1 * 7 ^ ij.2))
            hvn_p hvn_v hnd.2.1
            (fastWindowExprs ij p e info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr))
            (fun pw => nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin)
            (fun pw => nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi)
            (fun pw hpm => have hw:=(hws_all p).1 pw hpm; ⟨hw.2.2.2,nMax_pos hbase_p hw.1,nMin_pos hvn_p hw.2.2.2⟩)
            hvn_gl (false,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1)) ⟨hvn_p,Nat.one_pos⟩
          refine ⟨hf.1,hf.2.1,fun hsp => ?_⟩
          rcases (hws_all p).2.2 (s ij).2 hnd.1 hnd.2.1 (hsp ▸ hnd.2.2.1) with ⟨pw0,hpw0,hl0,hh0,hsub0⟩
          have hw0:=(hws_all p).1 pw0 hpw0
          have hlb_le:nVal (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) ≤ (s ij).2:=by
            rw [nMax_val hbase_p hw0.1,hbase_v]; exact max_le hnd.1 hl0.le
          have hub_ge:(s ij).2 ≤ nVal (nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw0.hiHi):=by
            rw [nMin_val hvn_p hw0.2.2.2,hvn_v]
            exact le_min hnd.2.1 (by cases hs:pw0.hiStrict <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at hh0 <;> linarith)
          have hgl:GoodLo (s ij).2 (nVal (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin)):=by
            rw [nMax_val hbase_p hw0.1]
            exact goodLo_max (goodLo_baseVn ij _) (Or.inl hl0)
          exact hf.2.2.2 pw0 hpw0 hlb_le hub_ge hgl hh0
        have hm:=merge_resFT (hev false) (hev true)
        set rf:=(listGetD winMap (2 * (nodeIdx ij - 2) + if false then 1 else 0) []).foldl
          (fun (ok,zlo,zhi) pw =>
            let loMin:=nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin
            let hiB:=nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi
            if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok,zlo,zhi)
            else (true,nMin zlo loMin,nMax zhi hiB)) (false,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1))
        set rt:=(listGetD winMap (2 * (nodeIdx ij - 2) + if true then 1 else 0) []).foldl
          (fun (ok,zlo,zhi) pw =>
            let loMin:=nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin
            let hiB:=nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi
            if (if pw.hiStrict then nLe hiB loMin else nLt hiB loMin) then (ok,zlo,zhi)
            else (true,nMin zlo loMin,nMax zhi hiB)) (false,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1))
        change (if (!rf.1 && !rt.1)=true then true else _)=true at hfp
        have hm0:(!rf.1 && !rt.1)=false:=hm.1
        rw [if_neg (by rw [hm0]; decide)] at hfp
        exact hrec (rf.1,rt.1,if rf.1 && rt.1 then nMin rf.2.1 rt.2.1 else if rf.1 then rf.2.1 else rt.2.1,
            if rf.1 && rt.1 then nMax rf.2.2 rt.2.2 else if rf.1 then rf.2.2 else rt.2.2)
          hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 hfp
      · rw [if_neg hleaf] at hfp
        have hlt5:ij.1 + ij.2 < 5:=by have:=hij_b.2; simp only [beq_iff_eq] at hleaf; omega
        have hno:=fullOrder_child_not_in_tail ij rest ij hpw hndup rfl hlt5
        have hs5:=hst (ij.1 + 1,ij.2) (allNodes_mem_iff (by omega)) (by intro h; have:=congrArg Prod.fst h; omega) hno.1
        have hs7:=hst (ij.1,ij.2 + 1) (allNodes_mem_iff (by omega)) (by intro h; have:=congrArg Prod.snd h; omega) hno.2
        cases hf5:st.find? (fun (k,_) => k == nodeIdx (ij.1 + 1,ij.2)) with
        | none => rw [hf5] at hs5; exact hs5
        | some e5 =>
          cases hf7:st.find? (fun (k,_) => k == nodeIdx (ij.1,ij.2 + 1)) with
          | none => rw [hf7] at hs7; exact hs7
          | some e7 =>
            simp only [hf5,hf7] at hs5 hs7 hfp
            rcases e5 with ⟨_,f5,t5,z5l,z5h⟩; rcases e7 with ⟨_,f7,t7,z7l,z7h⟩
            dsimp only at hs5 hs7 hfp
            have hgl_g:∀ p:Bool,
                let g5n:Nat:=if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                let g5x:Nat:=if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                let g7n:Nat:=if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                let g7x:Nat:=if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                ((s ij).1=p →
                  nVal (g5n * z5l.1,z5l.2) ≤ lbP (qVal (vNode ij)) p (s (ij.1 + 1,ij.2)) (s (ij.1,ij.2 + 1)) ∧
                  nVal (g7n * z7l.1,z7l.2) ≤ lbP (qVal (vNode ij)) p (s (ij.1 + 1,ij.2)) (s (ij.1,ij.2 + 1)) ∧
                  GoodLo (s ij).2 (nVal (g5n * z5l.1,z5l.2)) ∧
                  GoodLo (s ij).2 (nVal (g7n * z7l.1,z7l.2))) ∧
                (∀ q5 q7,q5=(s (ij.1 + 1,ij.2)).2 → q7=(s (ij.1,ij.2 + 1)).2 →
                  (if p=(s (ij.1 + 1,ij.2)).1 then (4:ℚ) else 6) * q5 ≤ nVal (g5x * z5h.1,z5h.2) ∧
                  (if p=(s (ij.1,ij.2 + 1)).1 then (4:ℚ) else 6) * q7 ≤ nVal (g7x * z7h.1,z7h.2)):=by
              intro p; refine ⟨fun hsp => ?_,fun _ _ hq5 hq7 => ?_⟩
              · have hl_r:=(hnd.2.2.2 hlt5).1; rw [hsp] at hl_r
                have hg5_le:((if p then (if t5 then 4 else 6) else (if f5 then 4 else 6):Nat):ℚ) ≤
                    (if p=(s (ij.1 + 1,ij.2)).1 then (4:ℚ) else 6):=by
                  cases p <;> cases hp5:(s (ij.1 + 1,ij.2)).1 <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;> (try have:=hs5.2.2.2.1 hp5) <;> (try have:=hs5.2.2.1 hp5) <;> split_ifs <;> first | norm_num | contradiction | simp_all
                have hg7_le:((if p then (if t7 then 4 else 6) else (if f7 then 4 else 6):Nat):ℚ) ≤
                    (if p=(s (ij.1,ij.2 + 1)).1 then (4:ℚ) else 6):=by
                  cases p <;> cases hp7:(s (ij.1,ij.2 + 1)).1 <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;> (try have:=hs7.2.2.2.1 hp7) <;> (try have:=hs7.2.2.1 hp7) <;> split_ifs <;> first | norm_num | contradiction | simp_all
                have h5n_v:nVal ((if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)) * z5l.1,z5l.2) =
                    ((if p then (if t5 then 4 else 6) else (if f5 then 4 else 6):Nat):ℚ) * nVal z5l:=by simp only [nVal,Nat.cast_mul]; ring
                have h7n_v:nVal ((if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)) * z7l.1,z7l.2) =
                    ((if p then (if t7 then 4 else 6) else (if f7 then 4 else 6):Nat):ℚ) * nVal z7l:=by simp only [nVal,Nat.cast_mul]; ring
                have h5_ch:((if p then (if t5 then 4 else 6) else (if f5 then 4 else 6):Nat):ℚ) * (s (ij.1 + 1,ij.2)).2 ≤ (s ij).2:=by
                  have:=le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hl_r
                  have hz5nn:0 ≤ (s (ij.1 + 1,ij.2)).2:=le_trans (nVal_nonneg _) hs5.2.2.2.2.1
                  exact le_trans (mul_le_mul_of_nonneg_right hg5_le hz5nn) this
                have h7_ch:((if p then (if t7 then 4 else 6) else (if f7 then 4 else 6):Nat):ℚ) * (s (ij.1,ij.2 + 1)).2 ≤ (s ij).2:=by
                  have:=le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hl_r
                  have hz7nn:0 ≤ (s (ij.1,ij.2 + 1)).2:=le_trans (nVal_nonneg _) hs7.2.2.2.2.1
                  exact le_trans (mul_le_mul_of_nonneg_right hg7_le hz7nn) this
                refine ⟨?_,?_,?_,?_⟩
                · rw [h5n_v]; exact le_trans (mul_le_mul hg5_le hs5.2.2.2.2.1 (nVal_nonneg _) (by positivity))
                    (le_trans (le_max_left _ _) (le_max_right _ _))
                · rw [h7n_v]; exact le_trans (mul_le_mul hg7_le hs7.2.2.2.2.1 (nVal_nonneg _) (by positivity))
                    (le_trans (le_max_right _ _) (le_max_right _ _))
                · rw [h5n_v]; exact goodLo_mul_nat (by cases p <;> split_ifs <;> decide) hs5.2.2.2.2.2.2 h5_ch
                · rw [h7n_v]; exact goodLo_mul_nat (by cases p <;> split_ifs <;> decide) hs7.2.2.2.2.2.2 h7_ch
              · subst hq5 hq7
                have hg5_le:(if p=(s (ij.1 + 1,ij.2)).1 then (4:ℚ) else 6) ≤
                    ((if p then (if f5 then 6 else 4) else (if t5 then 6 else 4):Nat):ℚ):=by
                  cases p <;> cases hp5:(s (ij.1 + 1,ij.2)).1 <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;> (try have:=hs5.2.2.2.1 hp5) <;> (try have:=hs5.2.2.1 hp5) <;> split_ifs <;> first | norm_num | contradiction | simp_all
                have hg7_le:(if p=(s (ij.1,ij.2 + 1)).1 then (4:ℚ) else 6) ≤
                    ((if p then (if f7 then 6 else 4) else (if t7 then 6 else 4):Nat):ℚ):=by
                  cases p <;> cases hp7:(s (ij.1,ij.2 + 1)).1 <;> simp only [Bool.false_eq_true,Bool.true_eq_false,↓reduceIte] <;> (try have:=hs7.2.2.2.1 hp7) <;> (try have:=hs7.2.2.1 hp7) <;> split_ifs <;> first | norm_num | contradiction | simp_all
                have h5x_v:nVal ((if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)) * z5h.1,z5h.2) =
                    ((if p then (if f5 then 6 else 4) else (if t5 then 6 else 4):Nat):ℚ) * nVal z5h:=by simp only [nVal,Nat.cast_mul]; ring
                have h7x_v:nVal ((if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)) * z7h.1,z7h.2) =
                    ((if p then (if f7 then 6 else 4) else (if t7 then 6 else 4):Nat):ℚ) * nVal z7h:=by simp only [nVal,Nat.cast_mul]; ring
                have hz5nn:0 ≤ (s (ij.1 + 1,ij.2)).2:=le_trans (nVal_nonneg _) hs5.2.2.2.2.1
                have hz7nn:0 ≤ (s (ij.1,ij.2 + 1)).2:=le_trans (nVal_nonneg _) hs7.2.2.2.2.1
                exact ⟨by rw [h5x_v]; exact mul_le_mul hg5_le hs5.2.2.2.2.2.1 hz5nn (by positivity),by rw [h7x_v]; exact mul_le_mul hg7_le hs7.2.2.2.2.2.1 hz7nn (by positivity)⟩
            set pPref:=(listGetD info4 (nodeIdx ij - 2) ⟨0,false,0,false⟩).p4
            set wsPref:=listGetD winMap (2 * (nodeIdx ij - 2) + if pPref then 1 else 0) []
            set g5n:Nat:=if pPref then (if t5 then 4 else 6) else (if f5 then 4 else 6)
            set g5x:Nat:=if pPref then (if f5 then 6 else 4) else (if t5 then 6 else 4)
            set g7n:Nat:=if pPref then (if t7 then 4 else 6) else (if f7 then 4 else 6)
            set g7x:Nat:=if pPref then (if f7 then 6 else 4) else (if t7 then 6 else 4)
            let lbPF (pw:FastWin):=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin) (nMax (g5n * z5l.1,z5l.2) (g7n * z7l.1,z7l.2))
            let ubPF (pw:FastWin):=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMax) (nMax (g5x * z5h.1,z5h.2) (g7x * z7h.1,z7h.2))
            have hwsP_eq:wsPref=fastWindowExprs ij pPref e info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr) :=
              hgetW ij hij_mem pPref
            by_cases hallOk:(wsPref.foldl (fun (aok,zlo,zhi) pw =>
              let lb:=lbPF pw; let ub:=ubPF pw
              let ok1:=nLe ub (1,5 ^ ij.1 * 7 ^ ij.2) && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
              (aok && ok1,nMin zlo lb,nMax zhi (nMin (1,5 ^ ij.1 * 7 ^ ij.2) (nMin pw.hiHi ub))))
              (!wsPref.isEmpty,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1))).1=true
            · rw [if_pos hallOk] at hfp
              have hpr_f:=wsPref_foldl_fast (z:=(s ij).2) (v:=qVal (vNode ij)) (vn:=(1,5 ^ ij.1 * 7 ^ ij.2))
                hvn_p hvn_v hnd.2.1 wsPref lbPF ubPF
                (fun pw hpm => by rw [hwsP_eq] at hpm; have hw:=(hws_all pPref).1 pw hpm; exact ⟨hw.2.2.1,hw.2.2.2,
                  nMax_pos (nMax_pos hbase_p hw.1) (nMax_pos hs5.1 hs7.1),
                  nMax_pos (nMax_pos hbase_p hw.2.1) (nMax_pos hs5.2.1 hs7.2.1)⟩)
                (!wsPref.isEmpty,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1)) ⟨hvn_p,Nat.one_pos⟩
              have hne:wsPref≠[]:=by intro he; rw [he] at hallOk; simp at hallOk
              have hsp_eq:(s ij).1=pPref:=by
                by_contra hne_p
                rcases (hws_all pPref).2.1 with ⟨pw,hpm0,hsc_pw⟩
                have hpm:pw ∈ wsPref:=by rwa [hwsP_eq]
                have hok_pw:=hpr_f.2.2.2.1 pw hpm hallOk
                have hw:=(hws_all pPref).1 pw hpm0
                have hgx:=(hgl_g pPref).2 _ _ rfl rfl
                have hub_v:nVal (ubPF pw)=max (max (3 / 4 * qVal (vNode ij)) (nVal pw.loMax))
                    (max (nVal (g5x * z5h.1,z5h.2)) (nVal (g7x * z7h.1,z7h.2))):=by
                  have h5p:0 < (g5x * z5h.1,z5h.2).2:=hs5.2.1; have h7p:0 < (g7x * z7h.1,z7h.2).2:=hs7.2.1; dsimp only [ubPF]; rw [nMax_val (nMax_pos hbase_p hw.2.1) (nMax_pos h5p h7p),nMax_val hbase_p hw.2.1,nMax_val h5p h7p,hbase_v]
                have hlb_le:lbP (qVal (vNode ij)) pPref (s (ij.1 + 1,ij.2)) (s (ij.1,ij.2 + 1)) ≤ nVal (ubPF pw):=by
                  rw [hub_v]; simp only [lbP]
                  exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                    (max_le (le_trans hgx.1 (le_trans (le_max_left _ _) (le_max_right _ _)))
                            (le_trans hgx.2 (le_trans (le_max_right _ _) (le_max_right _ _))))
                have hsc:=hsc_pw (nVal (ubPF pw))
                  (by rw [hub_v]; exact le_trans (le_max_right _ _) (le_max_left _ _)) hok_pw.2
                  (by rw [hub_v]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hok_pw.1
                exact (hnd.2.2.2 hlt5).2.2 hne_p (nVal (ubPF pw)) hlb_le hok_pw.1 hsc
              rcases (hws_all pPref).2.2 (s ij).2 hnd.1 hnd.2.1 (hsp_eq ▸ hnd.2.2.1) with ⟨pw0,hpw0,hl0,hh0,hsub0⟩
              rw [← hwsP_eq] at hpw0
              have hw0:=(hws_all pPref).1 pw0 (hwsP_eq ▸ hpw0)
              have hgn:=(hgl_g pPref).1 hsp_eq; have hgx:=(hgl_g pPref).2 _ _ rfl rfl
              have hl_r:=(hnd.2.2.2 hlt5).1; rw [hsp_eq] at hl_r
              have hlb_le:nVal (lbPF pw0) ≤ (s ij).2:=by
                have h5p:0 < (g5n * z5l.1,z5l.2).2:=hs5.1; have h7p:0 < (g7n * z7l.1,z7l.2).2:=hs7.1; dsimp only [lbPF]; rw [nMax_val (nMax_pos hbase_p hw0.1) (nMax_pos h5p h7p),nMax_val hbase_p hw0.1,nMax_val h5p h7p,hbase_v]
                exact max_le (max_le hnd.1 hl0.le) (max_le (le_trans hgn.1 hl_r) (le_trans hgn.2.1 hl_r))
              have hub_ge:(s ij).2 ≤ nVal (ubPF pw0):=by
                have hmin_r:=(hnd.2.2.2 hlt5).2.1; rw [hsp_eq] at hmin_r
                have hub_v:nVal (ubPF pw0)=max (max (3 / 4 * qVal (vNode ij)) (nVal pw0.loMax))
                    (max (nVal (g5x * z5h.1,z5h.2)) (nVal (g7x * z7h.1,z7h.2))):=by
                  have h5p:0 < (g5x * z5h.1,z5h.2).2:=hs5.2.1; have h7p:0 < (g7x * z7h.1,z7h.2).2:=hs7.2.1; dsimp only [ubPF]; rw [nMax_val (nMax_pos hbase_p hw0.2.1) (nMax_pos h5p h7p),nMax_val hbase_p hw0.2.1,nMax_val h5p h7p,hbase_v]
                have hlb_ub:lbP (qVal (vNode ij)) pPref (s (ij.1 + 1,ij.2)) (s (ij.1,ij.2 + 1)) ≤ nVal (ubPF pw0):=by
                  rw [hub_v]; simp only [lbP]
                  exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                    (max_le (le_trans hgx.1 (le_trans (le_max_left _ _) (le_max_right _ _)))
                            (le_trans hgx.2 (le_trans (le_max_right _ _) (le_max_right _ _))))
                by_contra hlt; have hlt':=lt_of_not_ge hlt
                exact absurd (hmin_r (nVal (ubPF pw0)) hlb_ub (hsub0 _
                  (by rw [hub_v]; exact le_trans (le_max_left _ _) (le_max_left _ _))
                  (by rw [hub_v]; exact le_trans (le_max_right _ _) (le_max_left _ _)) hlt'.le)) (not_le_of_gt hlt')
              have hgl:GoodLo (s ij).2 (nVal (lbPF pw0)):=by
                have h5p:0 < (g5n * z5l.1,z5l.2).2:=hs5.1; have h7p:0 < (g7n * z7l.1,z7l.2).2:=hs7.1; dsimp only [lbPF]; rw [nMax_val (nMax_pos hbase_p hw0.1) (nMax_pos h5p h7p),nMax_val hbase_p hw0.1,nMax_val h5p h7p]
                exact goodLo_max (goodLo_max (goodLo_baseVn ij _) (Or.inl hl0)) (goodLo_max hgn.2.2.1 hgn.2.2.2)
              have hbd:=hpr_f.2.2.2.2 pw0 hpw0 hlb_le hub_ge hgl hh0
              set resP:=wsPref.foldl (fun (aok,zlo,zhi) pw =>
                let lb:=lbPF pw; let ub:=ubPF pw
                let ok1:=nLe ub (1,5 ^ ij.1 * 7 ^ ij.2) && (if pw.hiStrict then nLt ub pw.hiLo else nLe ub pw.hiLo)
                (aok && ok1,nMin zlo lb,nMax zhi (nMin (1,5 ^ ij.1 * 7 ^ ij.2) (nMin pw.hiHi ub))))
                (!wsPref.isEmpty,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1))
              exact hrec (if pPref then (false,true,resP.2.1,resP.2.2) else (true,false,resP.2.1,resP.2.2))
                (by cases pPref <;> exact hpr_f.1) (by cases pPref <;> exact hpr_f.2.1)
                (fun hf => by
                  cases hp:pPref
                  · rfl
                  · rw [hp] at hsp_eq; exact absurd (hf.symm.trans hsp_eq) (by decide))
                (fun ht => by
                  cases hp:pPref
                  · rw [hp] at hsp_eq; exact absurd (ht.symm.trans hsp_eq) (by decide)
                  · rfl)
                (by cases pPref <;> exact hbd.1) (by cases pPref <;> exact hbd.2.1) (by cases pPref <;> exact hbd.2.2) hfp
            · rw [if_neg hallOk] at hfp
              have hev:∀ p:Bool,
                  let g5n2:Nat:=if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                  let g5x2:Nat:=if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                  let g7n2:Nat:=if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                  let g7x2:Nat:=if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                  let res:=(listGetD winMap (2 * (nodeIdx ij - 2) + if p then 1 else 0) []).foldl
                    (fun (ok,zlo,zhi) pw =>
                      let lb:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin) (nMax (g5n2 * z5l.1,z5l.2) (g7n2 * z7l.1,z7l.2))
                      let ub:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMax) (nMax (g5x2 * z5h.1,z5h.2) (g7x2 * z7h.1,z7h.2))
                      let hiB:=nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi
                      if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok,zlo,zhi)
                      else (true,nMin zlo lb,nMax zhi (nMin hiB ub))) (false,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1))
                  0 < res.2.1.2∧0 < res.2.2.2 ∧
                  ((s ij).1=p → res.1=true∧nVal res.2.1 ≤ (s ij).2∧(s ij).2 ≤ nVal res.2.2∧GoodLo (s ij).2 (nVal res.2.1)):=by
                intro p; rw [hgetW ij hij_mem p]
                set g5n2:Nat:=if p then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                set g5x2:Nat:=if p then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                set g7n2:Nat:=if p then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                set g7x2:Nat:=if p then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                have hf:=evalP_foldl_fast (z:=(s ij).2) (v:=qVal (vNode ij)) (vn:=(1,5 ^ ij.1 * 7 ^ ij.2))
                  hvn_p hvn_v hnd.2.1
                  (fastWindowExprs ij p e info4 info3 (toNRat xl) (toNRat xr) (toNRat yl) (toNRat yr))
                  (fun pw => nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin) (nMax (g5n2 * z5l.1,z5l.2) (g7n2 * z7l.1,z7l.2)))
                  (fun pw => nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMax) (nMax (g5x2 * z5h.1,z5h.2) (g7x2 * z7h.1,z7h.2)))
                  (fun pw hpm => have hw:=(hws_all p).1 pw hpm; ⟨hw.2.2.2,
                    nMax_pos (nMax_pos hbase_p hw.1) (nMax_pos hs5.1 hs7.1),
                    nMax_pos (nMax_pos hbase_p hw.2.1) (nMax_pos hs5.2.1 hs7.2.1)⟩)
                  hvn_gl (false,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1)) ⟨hvn_p,Nat.one_pos⟩
                refine ⟨hf.1,hf.2.1,fun hsp => ?_⟩
                rcases (hws_all p).2.2 (s ij).2 hnd.1 hnd.2.1 (hsp ▸ hnd.2.2.1) with ⟨pw0,hpw0,hl0,hh0,hsub0⟩
                have hw0:=(hws_all p).1 pw0 hpw0
                have hgn:=(hgl_g p).1 hsp; have hgx:=(hgl_g p).2 _ _ rfl rfl
                have hl_r:=(hnd.2.2.2 hlt5).1; rw [hsp] at hl_r
                have hlb_le:nVal (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (g5n2 * z5l.1,z5l.2) (g7n2 * z7l.1,z7l.2))) ≤ (s ij).2:=by
                  have h5p:0 < (g5n2 * z5l.1,z5l.2).2:=hs5.1; have h7p:0 < (g7n2 * z7l.1,z7l.2).2:=hs7.1; rw [nMax_val (nMax_pos hbase_p hw0.1) (nMax_pos h5p h7p),nMax_val hbase_p hw0.1,nMax_val h5p h7p,hbase_v]
                  exact max_le (max_le hnd.1 hl0.le) (max_le (le_trans hgn.1 hl_r) (le_trans hgn.2.1 hl_r))
                have hub_ge:(s ij).2 ≤ nVal (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMax) (nMax (g5x2 * z5h.1,z5h.2) (g7x2 * z7h.1,z7h.2))):=by
                  have h5p:0 < (g5x2 * z5h.1,z5h.2).2:=hs5.2.1; have h7p:0 < (g7x2 * z7h.1,z7h.2).2:=hs7.2.1; rw [nMax_val (nMax_pos hbase_p hw0.2.1) (nMax_pos h5p h7p),nMax_val hbase_p hw0.2.1,nMax_val h5p h7p,hbase_v]
                  have hmin_r:=(hnd.2.2.2 hlt5).2.1; rw [hsp] at hmin_r
                  set u:=max (max (3 / 4 * qVal (vNode ij)) (nVal pw0.loMax)) (max (nVal (g5x2 * z5h.1,z5h.2)) (nVal (g7x2 * z7h.1,z7h.2)))
                  by_contra hlt; have hlt':=lt_of_not_ge hlt
                  have hlb_u:lbP (qVal (vNode ij)) p (s (ij.1 + 1,ij.2)) (s (ij.1,ij.2 + 1)) ≤ u:=by
                    simp only [lbP]; exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                      (max_le (le_trans hgx.1 (le_trans (le_max_left _ _) (le_max_right _ _)))
                              (le_trans hgx.2 (le_trans (le_max_right _ _) (le_max_right _ _))))
                  have hsc_u:=hsub0 u (le_trans (le_max_left _ _) (le_max_left _ _))
                    (le_trans (le_max_right _ _) (le_max_left _ _)) hlt'.le
                  exact absurd (hmin_r u hlb_u hsc_u) (not_le_of_gt hlt')
                have hgl:GoodLo (s ij).2 (nVal (nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw0.loMin) (nMax (g5n2 * z5l.1,z5l.2) (g7n2 * z7l.1,z7l.2)))):=by
                  have h5p:0 < (g5n2 * z5l.1,z5l.2).2:=hs5.1; have h7p:0 < (g7n2 * z7l.1,z7l.2).2:=hs7.1; rw [nMax_val (nMax_pos hbase_p hw0.1) (nMax_pos h5p h7p),nMax_val hbase_p hw0.1,nMax_val h5p h7p]
                  exact goodLo_max (goodLo_max (goodLo_baseVn ij _) (Or.inl hl0)) (goodLo_max hgn.2.2.1 hgn.2.2.2)
                exact hf.2.2.2 pw0 hpw0 hlb_le hub_ge hgl hh0
              have hm:=merge_resFT (hev false) (hev true)
              set rF:=(listGetD winMap (2 * (nodeIdx ij - 2) + if false then 1 else 0) []).foldl
                (fun (ok,zlo,zhi) pw =>
                  let g5n2:Nat:=if false then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                  let g5x2:Nat:=if false then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                  let g7n2:Nat:=if false then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                  let g7x2:Nat:=if false then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                  let lb:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin) (nMax (g5n2 * z5l.1,z5l.2) (g7n2 * z7l.1,z7l.2))
                  let ub:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMax) (nMax (g5x2 * z5h.1,z5h.2) (g7x2 * z7h.1,z7h.2))
                  let hiB:=nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi
                  if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok,zlo,zhi)
                  else (true,nMin zlo lb,nMax zhi (nMin hiB ub))) (false,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1))
              set rT:=(listGetD winMap (2 * (nodeIdx ij - 2) + if true then 1 else 0) []).foldl
                (fun (ok,zlo,zhi) pw =>
                  let g5n2:Nat:=if true then (if t5 then 4 else 6) else (if f5 then 4 else 6)
                  let g5x2:Nat:=if true then (if f5 then 6 else 4) else (if t5 then 6 else 4)
                  let g7n2:Nat:=if true then (if t7 then 4 else 6) else (if f7 then 4 else 6)
                  let g7x2:Nat:=if true then (if f7 then 6 else 4) else (if t7 then 6 else 4)
                  let lb:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMin) (nMax (g5n2 * z5l.1,z5l.2) (g7n2 * z7l.1,z7l.2))
                  let ub:=nMax (nMax (3,4 * (5 ^ ij.1 * 7 ^ ij.2)) pw.loMax) (nMax (g5x2 * z5h.1,z5h.2) (g7x2 * z7h.1,z7h.2))
                  let hiB:=nMin (1,5 ^ ij.1 * 7 ^ ij.2) pw.hiHi
                  if (if pw.hiStrict then nLe hiB lb else nLt hiB lb) then (ok,zlo,zhi)
                  else (true,nMin zlo lb,nMax zhi (nMin hiB ub))) (false,(1,5 ^ ij.1 * 7 ^ ij.2),(0,1))
              change (if (!rF.1 && !rT.1)=true then true else _)=true at hfp
              have hm0:(!rF.1 && !rT.1)=false:=hm.1
              rw [if_neg (by rw [hm0]; decide)] at hfp
              exact hrec (rF.1,rT.1,if rF.1 && rT.1 then nMin rF.2.1 rT.2.1 else if rF.1 then rF.2.1 else rT.2.1,
                  if rF.1 && rT.1 then nMax rF.2.2 rT.2.2 else if rF.1 then rF.2.2 else rT.2.2)
                hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2.1 hm.2.2.2.2.2.2.2 hfp
  apply hgo fullOrder [] fullOrder_sorted fullOrder_nodup
  · intro ij hij
    have hsr:=List.all_eq_true.mp fullOrder_sum_range ij hij
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hsr; exact hsr
  · intro ij hij h0 hno; exact absurd (fullOrder_complete ij hij h0) hno
  · exact hfast
def dI4 (c:Nat):Info4 :=
  ⟨Int.ofNat (Nat.land c 15) - 10,Nat.testBit c 8,
   Int.ofNat (Nat.land (Nat.shiftRight c 4) 15) - 10,Nat.testBit c 9⟩
def dI3 (c:Nat):Info3 :=
  ⟨Int.ofNat (Nat.land c 15) - 10,Nat.testBit c 8,
   Int.ofNat (Nat.land (Nat.shiftRight c 4) 15) - 10,Nat.testBit c 9⟩
def fOk (xb yb:List QRat) (xi:List (List Info4)) (yi:List (List Info3))
    (ix iy0 len:Nat):Bool :=
  (List.range len).all fun k =>
    fastCellOk (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1))
      (listGetD yb (iy0 + k) (0,1)) (listGetD yb (iy0 + k + 1) (0,1))
      (listGetD xi ix []) (listGetD yi (iy0 + k) [])
lemma fOk_sound {xb yb:List QRat} {xi:List (List Info4)} {yi:List (List Info3)}
    {xlo xhi ylo yhi:QRat} {e:Bool} {x y:ℚ}
    (hxl:0 < xlo.1∧0 < xlo.2) (hxh:0 < xhi.1∧0 < xhi.2)
    (hyl:0 < ylo.1∧0 < ylo.2) (hyh:0 < yhi.1∧0 < yhi.2)
    (hxlo:qVal xlo < x) (hxhi:x ≤ qVal xhi) (hylo:qVal ylo < y) (hyhi:y ≤ qVal yhi)
    (hxo:xIntsSliceOk xb xi xlo xhi=true) (hyo:yIntsSliceOk yb yi ylo yhi=true)
    (hgrid:∀ ix < xi.length,∀ iy < yi.length,
      fastCellOk (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1))
        (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1))
        (listGetD xi ix []) (listGetD yi iy [])=true):¬ solP e x y:=by
  simp only [xIntsSliceOk,yIntsSliceOk,Bool.and_eq_true,beq_iff_eq] at hxo hyo
  rcases checkChain_pos_cover hxl hxh hxo.1.1 hxlo hxhi with ⟨ix,hix_lt,hixlp,hixrp,hixlo,hixhi⟩
  rcases checkChain_pos_cover hyl hyh hyo.1.1 hylo hyhi with ⟨iy,hiy_lt,hiylp,hiyrp,hiylo,hiyhi⟩
  have hix_i:ix < xi.length:=by omega
  have hiy_i:iy < yi.length:=by omega
  have hfc:=hgrid ix hix_i iy hiy_i
  have hc4:=List.all_eq_true.mp hxo.2 ix (List.mem_range.mpr hix_i)
  have hc3:=List.all_eq_true.mp hyo.2 iy (List.mem_range.mpr hiy_i)
  rw [listGetD_eq_getElem xb ix (0,1) (by omega),listGetD_eq_getElem xb (ix + 1) (0,1) hix_lt] at hfc hc4
  rw [listGetD_eq_getElem yb iy (0,1) (by omega),listGetD_eq_getElem yb (iy + 1) (0,1) hiy_lt] at hfc hc3
  simp only [fastCellOk,Bool.and_eq_true,Bool.or_eq_true] at hfc
  cases e
  · exact fastRefuteFast_sound hixlp hixrp hiylp hiyrp hixlo hixhi hiylo hiyhi hc4 hc3 hfc.1
  · rcases hfc.2 with hnd | ht
    · have hf':=fastRefute_noEps (xl:=xb[ix]) (xr:=xb[ix + 1]) (yl:=yb[iy]) (yr:=yb[iy + 1]) hnd
      exact fastRefuteFast_sound hixlp hixrp hiylp hiyrp hixlo hixhi hiylo hiyhi hc4 hc3 (hf'.trans hfc.1)
    · exact fastRefuteFast_sound hixlp hixrp hiylp hiyrp hixlo hixhi hiylo hiyhi hc4 hc3 ht
lemma fChunks_all {xb yb:List QRat} {xi:List (List Info4)} {yi:List (List Info3)}
    (chunks:List (Nat×Nat×Nat))
    (hcov:(List.range xi.length).all (fun ix => (List.range yi.length).all fun iy =>
      chunks.any fun (cx,y0,ln) => cx == ix && decide (y0 ≤ iy) && decide (iy < y0 + ln))=true)
    (hok:chunks.all (fun (cx,y0,ln) => fOk xb yb xi yi cx y0 ln)=true) :
    ∀ ix < xi.length,∀ iy < yi.length,
      fastCellOk (listGetD xb ix (0,1)) (listGetD xb (ix + 1) (0,1))
        (listGetD yb iy (0,1)) (listGetD yb (iy + 1) (0,1))
        (listGetD xi ix []) (listGetD yi iy [])=true:=by
  intro ix hix iy hiy
  have hc:=List.all_eq_true.mp (List.all_eq_true.mp hcov ix (List.mem_range.mpr hix)) iy (List.mem_range.mpr hiy)
  rcases List.any_eq_true.mp hc with ⟨⟨cx,y0,ln⟩,hcm,hcond⟩
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨rfl,hlo⟩,hhi⟩
  have hf:=List.all_eq_true.mp hok (cx,y0,ln) hcm
  have hr:=List.all_eq_true.mp hf (iy - y0) (List.mem_range.mpr (by omega))
  rwa [show y0 + (iy - y0)=iy by omega] at hr
def leafXB:List QRat:=[(1,2),(64,125),(128,245),(1280,2401),(4,7),(512,875),(1024,1715),(16,25)]
def leafYB:List QRat:=[(1,3),(243,700),(2187,6250),(243,686),(2187,6125),(9,25),(3645,9604),(6561,17150),(27,70),(243,625),(6561,16807),(135,343),(81,196),(729,1750),(5,12),(729,1715),(3,7),(2187,4900),(9,20),(2187,4802),(81,175),(243,500),(32805,67228),(243,490),(2187,4375),(1,2),(1215,2401),(729,1372),(6561,12250),(15,28),(27,50),(6561,12005),(27,49),(5,9),(81,140),(729,1250),(19683,33614),(729,1225),(3,5),(2187,3500),(2187,3430),(9,14),(81,125),(10935,16807),(6561,9604),(135,196),(243,350),(2187,3125),(243,343),(5,7),(729,980),(6561,8750),(3,4),(6561,8575),(27,35),(81,100),(19683,24010),(81,98),(729,875),(2187,2500),(1215,1372),(2187,2450),(9,10),(2187,2401),(45,49),(6561,6860),(27,28),(243,250),(243,245),(1,1)]
def leafXI:List (List Info4):=([[0xba,0xa9,0xa9,0x187,0x397,0x98,0x76,0x176,0x176,0x87,0x364,0x65,0x65,0x165,0x375,0x43,0x143,0x353,0x54,0x54,0x154],[0xba,0xa9,0xa9,0x187,0x397,0x98,0x76,0x176,0x176,0x386,0x364,0x65,0x65,0x165,0x165,0x43,0x143,0x353,0x54,0x54,0x154],[0xba,0xa9,0xa9,0x187,0x397,0x98,0x76,0x76,0x176,0x386,0x364,0x65,0x65,0x165,0x165,0x43,0x143,0x353,0x54,0x54,0x154],[0xba,0xa9,0xa9,0x187,0x397,0x98,0x76,0x76,0x176,0x386,0x154,0x65,0x65,0x165,0x165,0x43,0x143,0x353,0x54,0x54,0x154],[0xba,0x3a8,0xa9,0x187,0x187,0x98,0x76,0x76,0x176,0x386,0x154,0x65,0x65,0x165,0x165,0x43,0x143,0x353,0x54,0x54,0x154],[0xba,0x3a8,0xa9,0x187,0x187,0x98,0x76,0x76,0x176,0x386,0x154,0x65,0x65,0x65,0x165,0x43,0x143,0x353,0x54,0x54,0x154],[0xba,0x3a8,0xa9,0x187,0x187,0x98,0x76,0x76,0x176,0x386,0x154,0x364,0x65,0x65,0x165,0x43,0x143,0x143,0x54,0x54,0x154]].map (List.map dI4))
def leafYI:List (List Info3):=([[0x1ca,0xa9,0xa9,0x87,0x397,0x98,0x375,0x175,0x76,0x86,0x153,0x54,0x54,0x164,0x65,0x32,0x32,0x342,0x43,0x43,0x353],[0x1ca,0xa9,0xa9,0x87,0x397,0x98,0x375,0x175,0x76,0x86,0x153,0x54,0x54,0x364,0x65,0x32,0x32,0x342,0x43,0x43,0x353],[0x1ca,0xa9,0xa9,0x87,0x397,0x98,0x375,0x175,0x76,0x86,0x153,0x54,0x54,0x364,0x65,0x32,0x32,0x342,0x43,0x43,0x53],[0x1ca,0xa9,0xa9,0x87,0x397,0x98,0x75,0x175,0x76,0x86,0x153,0x54,0x54,0x364,0x65,0x32,0x32,0x342,0x43,0x43,0x53],[0x1ca,0xa9,0xa9,0x87,0x397,0x98,0x75,0x175,0x76,0x86,0x153,0x54,0x54,0x364,0x65,0x32,0x32,0x342,0x142,0x43,0x53],[0x1ca,0xa9,0xa9,0x87,0x397,0x197,0x75,0x175,0x76,0x76,0x153,0x54,0x54,0x364,0x65,0x32,0x32,0x342,0x142,0x43,0x53],[0x1ca,0xa9,0xa9,0x87,0x397,0x197,0x75,0x175,0x76,0x76,0x353,0x54,0x54,0x364,0x65,0x32,0x32,0x342,0x142,0x43,0x53],[0x1ca,0xa9,0xa9,0x87,0x397,0x197,0x75,0x175,0x76,0x76,0x353,0x54,0x54,0x364,0x65,0x32,0x32,0x42,0x142,0x43,0x53],[0x1ca,0xa9,0xa9,0x87,0x97,0x197,0x75,0x175,0x76,0x76,0x353,0x54,0x54,0x364,0x65,0x32,0x32,0x42,0x142,0x43,0x53],[0x1ca,0xa9,0xa9,0x87,0x97,0x197,0x75,0x175,0x76,0x76,0x353,0x54,0x54,0x364,0x164,0x32,0x32,0x42,0x142,0x43,0x43],[0x1ca,0xa9,0xa9,0x87,0x97,0x197,0x75,0x175,0x76,0x76,0x353,0x54,0x54,0x364,0x164,0x131,0x32,0x42,0x142,0x43,0x43],[0x1ca,0xa9,0xa9,0x87,0x97,0x197,0x65,0x175,0x76,0x76,0x353,0x54,0x54,0x364,0x164,0x131,0x32,0x42,0x142,0x43,0x43],[0x1ca,0xa9,0xa9,0x87,0x97,0x197,0x65,0x375,0x76,0x76,0x353,0x54,0x54,0x364,0x164,0x131,0x32,0x42,0x142,0x43,0x43],[0x1ca,0xa9,0xa9,0x87,0x97,0x197,0x65,0x375,0x76,0x76,0x353,0x54,0x54,0x64,0x164,0x131,0x32,0x42,0x142,0x43,0x43],[0x3ca,0xa9,0xa9,0x87,0x97,0x197,0x65,0x375,0x76,0x76,0x353,0x54,0x54,0x64,0x164,0x131,0x32,0x42,0x142,0x43,0x43],[0x3ca,0xa9,0xa9,0x87,0x97,0x197,0x65,0x375,0x76,0x76,0x353,0x153,0x54,0x64,0x164,0x131,0x32,0x32,0x142,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x197,0x65,0x375,0x76,0x76,0x353,0x153,0x54,0x64,0x164,0x131,0x32,0x32,0x142,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x197,0x65,0x375,0x76,0x76,0x353,0x153,0x54,0x64,0x164,0x131,0x32,0x32,0x342,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x375,0x76,0x76,0x353,0x153,0x54,0x64,0x164,0x131,0x32,0x32,0x342,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x375,0x76,0x76,0x53,0x153,0x54,0x64,0x164,0x131,0x32,0x32,0x342,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x375,0x175,0x76,0x53,0x153,0x54,0x54,0x164,0x131,0x32,0x32,0x342,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x375,0x175,0x76,0x53,0x153,0x54,0x54,0x364,0x131,0x32,0x32,0x342,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x375,0x175,0x76,0x53,0x153,0x54,0x54,0x364,0x331,0x32,0x32,0x342,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x75,0x175,0x76,0x53,0x153,0x54,0x54,0x364,0x331,0x32,0x32,0x342,0x43,0x43],[0x3ca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x75,0x175,0x76,0x53,0x153,0x54,0x54,0x364,0x331,0x32,0x32,0x342,0x142,0x43],[0xca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x75,0x175,0x76,0x53,0x153,0x54,0x54,0x364,0x331,0x32,0x32,0x342,0x142,0x43],[0xca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x75,0x175,0x76,0x43,0x153,0x54,0x54,0x364,0x331,0x32,0x32,0x342,0x142,0x43],[0xca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x75,0x175,0x76,0x43,0x353,0x54,0x54,0x364,0x331,0x32,0x32,0x342,0x142,0x43],[0xca,0x1a8,0xa9,0x87,0x87,0x397,0x65,0x75,0x175,0x76,0x43,0x353,0x54,0x54,0x364,0x331,0x32,0x32,0x42,0x142,0x43],[0xca,0x3a8,0xa9,0x87,0x87,0x397,0x65,0x75,0x175,0x76,0x43,0x353,0x54,0x54,0x364,0x331,0x32,0x32,0x42,0x142,0x43],[0xca,0x3a8,0xa9,0x87,0x87,0x97,0x65,0x75,0x175,0x76,0x43,0x353,0x54,0x54,0x364,0x331,0x32,0x32,0x42,0x142,0x43],[0xca,0x3a8,0xa9,0x87,0x87,0x97,0x65,0x75,0x175,0x76,0x43,0x353,0x54,0x54,0x364,0x331,0x131,0x32,0x42,0x142,0x43],[0xca,0x3a8,0xa9,0x186,0x87,0x97,0x65,0x65,0x175,0x76,0x43,0x353,0x54,0x54,0x364,0x331,0x131,0x32,0x42,0x142,0x43],[0xba,0x3a8,0xa9,0x186,0x87,0x97,0x65,0x65,0x175,0x76,0x43,0x353,0x54,0x54,0x364,0x331,0x131,0x32,0x42,0x142,0x43],[0xba,0x3a8,0xa9,0x186,0x87,0x97,0x65,0x65,0x375,0x76,0x43,0x353,0x54,0x54,0x364,0x331,0x131,0x32,0x42,0x142,0x43],[0xba,0x3a8,0xa9,0x186,0x87,0x97,0x65,0x65,0x375,0x76,0x43,0x353,0x54,0x54,0x64,0x331,0x131,0x32,0x42,0x142,0x43],[0xba,0x3a8,0xa9,0x186,0x87,0x97,0x65,0x65,0x375,0x76,0x43,0x353,0x54,0x54,0x64,0x31,0x131,0x32,0x42,0x142,0x43],[0xba,0x3a8,0xa9,0x186,0x87,0x97,0x65,0x65,0x375,0x76,0x43,0x353,0x153,0x54,0x64,0x31,0x131,0x32,0x32,0x142,0x43],[0xba,0x3a8,0x1a8,0x186,0x87,0x87,0x65,0x65,0x375,0x76,0x43,0x353,0x153,0x54,0x64,0x31,0x131,0x32,0x32,0x142,0x43],[0xba,0x3a8,0x1a8,0x186,0x87,0x87,0x65,0x65,0x375,0x76,0x43,0x353,0x153,0x54,0x64,0x31,0x131,0x32,0x32,0x342,0x43],[0xba,0x3a8,0x1a8,0x186,0x87,0x87,0x65,0x65,0x375,0x76,0x43,0x53,0x153,0x54,0x64,0x31,0x131,0x32,0x32,0x342,0x43],[0xba,0xa8,0x1a8,0x186,0x87,0x87,0x65,0x65,0x375,0x76,0x43,0x53,0x153,0x54,0x64,0x31,0x131,0x32,0x32,0x342,0x43],[0xba,0xa8,0x1a8,0x186,0x87,0x87,0x65,0x65,0x375,0x175,0x43,0x53,0x153,0x54,0x54,0x31,0x131,0x32,0x32,0x342,0x43],[0xba,0xa8,0x1a8,0x186,0x87,0x87,0x65,0x65,0x375,0x175,0x43,0x53,0x153,0x54,0x54,0x21,0x131,0x32,0x32,0x342,0x43],[0xba,0xa8,0x1a8,0x186,0x87,0x87,0x65,0x65,0x375,0x175,0x43,0x53,0x153,0x54,0x54,0x21,0x331,0x32,0x32,0x342,0x43],[0xba,0xa8,0x1a8,0x386,0x87,0x87,0x65,0x65,0x375,0x175,0x43,0x53,0x153,0x54,0x54,0x21,0x331,0x32,0x32,0x342,0x43],[0xba,0xa8,0x1a8,0x386,0x87,0x87,0x65,0x65,0x75,0x175,0x43,0x53,0x153,0x54,0x54,0x21,0x331,0x32,0x32,0x342,0x43],[0xba,0xa8,0x1a8,0x386,0x87,0x87,0x65,0x65,0x75,0x175,0x43,0x53,0x153,0x54,0x54,0x21,0x331,0x32,0x32,0x342,0x142],[0xba,0xa8,0x1a8,0x386,0x87,0x87,0x164,0x65,0x75,0x175,0x43,0x43,0x153,0x54,0x54,0x21,0x331,0x32,0x32,0x342,0x142],[0xba,0x98,0x1a8,0x386,0x87,0x87,0x164,0x65,0x75,0x175,0x43,0x43,0x153,0x54,0x54,0x21,0x331,0x32,0x32,0x342,0x142],[0xba,0x98,0x1a8,0x386,0x87,0x87,0x164,0x65,0x75,0x175,0x43,0x43,0x353,0x54,0x54,0x21,0x331,0x32,0x32,0x342,0x142],[0xba,0x98,0x1a8,0x386,0x87,0x87,0x164,0x65,0x75,0x175,0x43,0x43,0x353,0x54,0x54,0x21,0x331,0x32,0x32,0x42,0x142],[0xba,0x98,0x3a8,0x386,0x87,0x87,0x164,0x65,0x75,0x175,0x43,0x43,0x353,0x54,0x54,0x21,0x331,0x32,0x32,0x42,0x142],[0xba,0x98,0x3a8,0x386,0x87,0x87,0x164,0x65,0x75,0x175,0x43,0x43,0x353,0x54,0x54,0x21,0x331,0x131,0x32,0x42,0x142],[0xba,0x98,0x3a8,0x386,0x186,0x87,0x164,0x65,0x65,0x175,0x43,0x43,0x353,0x54,0x54,0x21,0x331,0x131,0x32,0x42,0x142],[0xba,0x98,0x3a8,0x386,0x186,0x87,0x164,0x65,0x65,0x375,0x43,0x43,0x353,0x54,0x54,0x21,0x331,0x131,0x32,0x42,0x142],[0xba,0x98,0x3a8,0x386,0x186,0x87,0x164,0x65,0x65,0x375,0x43,0x43,0x353,0x54,0x54,0x21,0x31,0x131,0x32,0x42,0x142],[0xba,0x98,0x3a8,0x86,0x186,0x87,0x164,0x65,0x65,0x375,0x43,0x43,0x353,0x54,0x54,0x21,0x31,0x131,0x32,0x42,0x142],[0xba,0x98,0x3a8,0x86,0x186,0x87,0x164,0x65,0x65,0x375,0x43,0x43,0x353,0x153,0x54,0x21,0x31,0x131,0x32,0x32,0x142],[0xba,0x98,0x3a8,0x86,0x186,0x87,0x164,0x65,0x65,0x375,0x43,0x43,0x353,0x153,0x54,0x21,0x31,0x131,0x32,0x32,0x342],[0xba,0x98,0x3a8,0x86,0x186,0x87,0x364,0x65,0x65,0x375,0x43,0x43,0x353,0x153,0x54,0x21,0x31,0x131,0x32,0x32,0x342],[0xba,0x98,0x3a8,0x86,0x186,0x87,0x364,0x65,0x65,0x375,0x43,0x43,0x53,0x153,0x54,0x21,0x31,0x131,0x32,0x32,0x342],[0xba,0x98,0xa8,0x86,0x186,0x87,0x364,0x65,0x65,0x375,0x43,0x43,0x53,0x153,0x54,0x21,0x31,0x131,0x32,0x32,0x342],[0xba,0x98,0xa8,0x86,0x186,0x87,0x364,0x65,0x65,0x375,0x142,0x43,0x53,0x153,0x54,0x21,0x21,0x131,0x32,0x32,0x342],[0xba,0x98,0xa8,0x76,0x186,0x87,0x364,0x65,0x65,0x375,0x142,0x43,0x53,0x153,0x54,0x21,0x21,0x131,0x32,0x32,0x342],[0xba,0x98,0xa8,0x76,0x186,0x87,0x364,0x65,0x65,0x375,0x142,0x43,0x53,0x153,0x54,0x21,0x21,0x331,0x32,0x32,0x342],[0xba,0x98,0xa8,0x76,0x386,0x87,0x364,0x65,0x65,0x375,0x142,0x43,0x53,0x153,0x54,0x21,0x21,0x331,0x32,0x32,0x342],[0xba,0x98,0xa8,0x76,0x386,0x87,0x364,0x65,0x65,0x75,0x142,0x43,0x53,0x153,0x54,0x21,0x21,0x331,0x32,0x32,0x342],[0xba,0x98,0xa8,0x76,0x386,0x87,0x364,0x164,0x65,0x75,0x142,0x43,0x43,0x153,0x54,0x21,0x21,0x331,0x32,0x32,0x342]].map (List.map dI3))
lemma hx_ok:xIntsSliceOk leafXB leafXI (1,2) (16,25)=true:=by decide +kernel
lemma hy_ok:yIntsSliceOk leafYB leafYI (1,3) (1,1)=true:=by decide +kernel
abbrev fL:=fOk leafXB leafYB leafXI leafYI
lemma f0:fL 0 0 23=true:=by decide +kernel
lemma f1:fL 0 23 23=true:=by decide +kernel
lemma f2:fL 0 46 23=true:=by decide +kernel
lemma f3:fL 1 0 23=true:=by decide +kernel
lemma f4:fL 1 23 23=true:=by decide +kernel
lemma f5:fL 1 46 23=true:=by decide +kernel
lemma f6:fL 2 0 23=true:=by decide +kernel
lemma f7:fL 2 23 23=true:=by decide +kernel
lemma f8:fL 2 46 23=true:=by decide +kernel
lemma f9:fL 3 0 23=true:=by decide +kernel
lemma f10:fL 3 23 23=true:=by decide +kernel
lemma f11:fL 3 46 23=true:=by decide +kernel
lemma f12:fL 4 0 23=true:=by decide +kernel
lemma f13:fL 4 23 23=true:=by decide +kernel
lemma f14:fL 4 46 23=true:=by decide +kernel
lemma f15:fL 5 0 23=true:=by decide +kernel
lemma f16:fL 5 23 23=true:=by decide +kernel
lemma f17:fL 5 46 23=true:=by decide +kernel
lemma f18:fL 6 0 23=true:=by decide +kernel
lemma f19:fL 6 23 23=true:=by decide +kernel
lemma f20:fL 6 46 23=true:=by decide +kernel
def fcs:List (Nat×Nat×Nat):=[(0,0,23),(0,23,23),(0,46,23),(1,0,23),(1,23,23),(1,46,23),(2,0,23),(2,23,23),(2,46,23),(3,0,23),(3,23,23),(3,46,23),(4,0,23),(4,23,23),(4,46,23),(5,0,23),(5,23,23),(5,46,23),(6,0,23),(6,23,23),(6,46,23)]
lemma fc_cov:(List.range 7).all (fun ix => (List.range 69).all fun iy => fcs.any fun (cx,y0,ln) => cx == ix && decide (y0 ≤ iy) && decide (iy < y0 + ln))=true:=by decide +kernel
lemma fc_ok:fcs.all (fun (cx,y0,ln) => fOk leafXB leafYB leafXI leafYI cx y0 ln)=true:=by simp only [fcs,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]; exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20⟩
end Erdos1062Closure
theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro e x y hxlo hxhi hylo hyhi hsol
  exact Erdos1062Closure.fOk_sound (e := e) (x := x) (y := y) (by decide) (by decide) (by decide) (by decide)
    (by rwa [(by norm_num [Erdos1062Closure.qVal] : Erdos1062Closure.qVal (1, 2) = 1 / 2)]) (by rwa [(by norm_num [Erdos1062Closure.qVal] : Erdos1062Closure.qVal (16, 25) = 16 / 25)]) (by rwa [(by norm_num [Erdos1062Closure.qVal] : Erdos1062Closure.qVal (1, 3) = 1 / 3)]) (by rwa [(by norm_num [Erdos1062Closure.qVal] : Erdos1062Closure.qVal (1, 1) = 1)])
    Erdos1062Closure.hx_ok Erdos1062Closure.hy_ok (Erdos1062Closure.fChunks_all Erdos1062Closure.fcs Erdos1062Closure.fc_cov Erdos1062Closure.fc_ok) hsol
