import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
import Mathlib.Analysis.Real.Sqrt
/-!
# An unrestricted-site 1/1000 edge-deletion neighbourhood of the pentagon

If deleting at most n²/1000 actual edges of a finite triangle-free graph makes it
homomorphic to C5, then a set of floor(n/2) vertices spans at most n²/50 actual
edges. Arbitrarily unequal or empty fibres, missing legal edges, and concentrated
anomalies are permitted. This closes the whole 1/2000-to-1/1000 residual on the
parent. No other hypothesis of that residual is needed. It is not a solution of
the unrestricted sparse half conjecture.

Starting from the parent's ten fractional halves, retain rather than discard the
product of the two residual forbidden degrees along each missing edge. In the
independent neighbourhood of a maximum-forbidden-degree vertex, the total
forbidden degree is at most half the global ordered anomalous edge count. Apply
the sharp five-site covering inequality to the residual weights of this independent
neighbourhood to lower-bound the discarded product. An explicit two-moment
inequality now pays the mean cost; the inherited finite rounding is lossless.

Credit: the pentagon and seed ancestors @Need17Bread and @damred; @ashnewmanjones
for induced-edge counts and @bigdegenenergy (#260573) for finite rounding.
Related vertex-deletion profile work: @JinhyeokYun #309054; qualitative
stability: Norin and Yepremyan (arXiv:1311.5818). No priority claim.
-/
open Finset SimpleGraph
open scoped Classical
namespace ErdosGlobalPentagon1000
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem witnessUpper :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) :=by
  intro pentCycle defect missing witness
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessPoint
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow
  have witnessUpper {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(d:ℕ)
   (degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d):
   (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
        2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w):=by
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have row0(u:V):0≤ row u:=sum_nonneg (fun _ _=> by dsimp[missing];split <;>norm_num)
   have drow(u:V):(∑v:V,defect G C u v)≤(d:ℚ):=by rw[defectRow];exact_mod_cast degree u
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have a: (∑u:V,∑v:V,defect G C u v*row u)≤(d:ℚ)*(∑u:V,row u):=by
     rw[mul_sum];apply sum_le_sum;intro u _;rw[←sum_mul]
     exact mul_le_mul_of_nonneg_right (drow u) (row0 u)
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>witnessPoint G tri C u v w)))
   simp_rw[rows]at top
   simp only[←mul_sum,sum_add_distrib]at top
   rw[sym]at top
   change _≤2*(d:ℚ)*(∑u:V,row u)
   linarith only[top,a]
  exact @witnessUpper

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic0 :
  ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9 :=by
  have slackQuartic0(t:ℝ)(lo:7/10≤ t):
   0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9:=by
   let s:ℝ:=119/100
   have a:0≤(10/9)*(t^2+2*s*t+3*s^2)-(79/21+10/9):=by dsimp only[s];nlinarith only[sq_nonneg t,lo]
   have h:=mul_nonneg (sq_nonneg (t-s)) a;dsimp only[s]at h
   nlinarith only[h,lo]
  exact @slackQuartic0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic1 :
  ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9 :=by
  have slackQuartic1(t:ℝ)(lo:7/10≤ t):
   0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9:=by
   let s:ℝ:=7/5
   have a:0≤(10/9)*(t^2+2*s*t+3*s^2)-((79/21)*(3/2)+10/9):=by dsimp only[s];nlinarith only[sq_nonneg t,lo]
   have h:=mul_nonneg (sq_nonneg (t-s)) a;dsimp only[s]at h
   nlinarith only[h,lo]
  exact @slackQuartic1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackQuartic :
  ∀ (t r:ℝ) (_lo:(7/10:ℝ)≤ t) (_r0:0≤ r) (_r1:r≤1), 0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9 :=by
  have slackQuartic0 : ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)+10/9)*t^2+(83/20)*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic0
  have slackQuartic1 : ∀ (t:ℝ) (_lo:7/10≤ t), 0≤(10/9)*t^4-((79/21)*(3/2)+10/9)*t^2+(83/20)*2*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic1
  have slackQuartic(t r:ℝ)(lo:(7/10:ℝ)≤ t)(r0:0≤ r)(r1:r≤1):
   0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9:=by
   have a:=mul_nonneg (sub_nonneg.mpr r1) (slackQuartic0 t lo)
   have b:=mul_nonneg r0 (slackQuartic1 t lo)
   nlinarith only[a,b]
  exact @slackQuartic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackUnit :
  ∀ (t r X M U:ℝ) (_t0:0≤ t) (_r0:0≤ r) (_r1:r≤1) (_u0:0≤ U) (_high:M≤(79/21)*(1+r/2)) (_cheap:X≤2*t*M) (_full:t*X+U≤ t^2*M+1/2) (_slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U), X≤(83/20)*(1+r) :=by
  have slackQuartic : ∀ (t r:ℝ) (_lo:(7/10:ℝ)≤ t) (_r0:0≤ r) (_r1:r≤1), 0≤(10/9)*t^4-((79/21)*(1+r/2)+10/9)*t^2+(83/20)*(1+r)*t-2/9 := @ErdosGlobalPentagon1000.slackQuartic
  have slackUnit(t r X M U:ℝ)(t0:0≤ t)(r0:0≤ r)(r1:r≤1)(u0:0≤ U)
   (high:M≤(79/21)*(1+r/2))(cheap:X≤2*t*M)(full:t*X+U≤ t^2*M+1/2)
   (slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U):
   X≤(83/20)*(1+r):=by
   let H:ℝ:=(79/21)*(1+r/2)
   have h0:0≤ H:=by dsimp[H];linarith only[r0]
   have m1:=mul_le_mul_of_nonneg_left high t0
   have m2:=mul_le_mul_of_nonneg_left high (sq_nonneg t)
   by_cases small:t≤1/2
   · have b:=mul_le_mul_of_nonneg_right small h0
     dsimp only[H]at b
     nlinarith only[cheap,m1,b,r0]
   have tp:0<t:=by linarith only[lt_of_not_ge small]
   apply le_of_mul_le_mul_left (a:=t) _ tp
   by_cases low:t^2≤1/2
   · have t75:t≤3/4:=by
       by_contra! h
       nlinarith only[low,mul_pos (sub_pos.mpr h) (show 0<t+3/4 by linarith only[tp])]
     have a:=mul_le_mul_of_nonneg_right t75 h0
     have b:=mul_le_mul_of_nonneg_left a t0
     have c: (3/4)*H+1≤(83/20)*(1+r):=by dsimp only[H];linarith only[r0]
     have d:=mul_le_mul_of_nonneg_left c t0
     dsimp only[H]at b d
     nlinarith only[full,u0,m2,b,d,lt_of_not_ge small]
   have t7:(7/10:ℝ)≤ t:=by
     by_contra! h
     nlinarith only[lt_of_not_ge low,mul_pos (sub_pos.mpr h) (show 0<7/10+t by linarith only[tp])]
   have q:=slackQuartic t r t7 r0 r1
   have y:=slack (le_of_lt (lt_of_not_ge low))
   nlinarith only[full,m2,q,y]
  exact @slackUnit

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem neighbourBudget :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (v:V) (b:V→ℚ) (_cost:∀u,b u=∑w:V,defect G C u w), (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2 :=by
  intro pentCycle defect optDef
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have neighbourBudget {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→Fin 5)(v:V)(b:V→ℚ)(cost:∀u,b u=∑w:V,defect G C u w):
   (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2:=by
   let markN(u:V):ℚ:=if G.Adj v u then 1 else 0
   have entry(u w:V):markN u*defect G C u w+markN w*defect G C u w≤ defect G C u w:=by
     by_cases e:G.Adj u w
     · have nt:¬(G.Adj v u ∧ G.Adj v w):=fun h=>tri {v,u,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h.1,h.2,e⟩)
       have d0:0≤ defect G C u w:=by dsimp[defect];split <;>norm_num
       by_cases x:G.Adj v u <;>by_cases y:G.Adj v w <;>first|exact False.elim (nt ⟨x,y⟩)|simp[markN,x,y,d0]
     · simp[defect,e]
   have sy:(∑u:V,∑w:V,markN w*defect G C u w)=∑u:V,∑w:V,markN u*defect G C u w:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[defectSym G C w u]
   have fee:(∑u:V,∑w:V,markN u*defect G C u w)=∑u:V,if G.Adj v u then b u else 0:=by
     apply sum_congr rfl;intro u _;rw[←mul_sum,←cost];by_cases e:G.Adj v u <;>simp[markN,e]
   have s:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>entry u w))
   simp only[sum_add_distrib]at s;rw[sy,fee]at s;dsimp only[optDef];linarith only[s]
  exact @neighbourBudget

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackOutside :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let siteWeight {V:Type}[Fintype V](C:V→Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (_opt:∀K:V→Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (a:V→ℚ) (_ac:∀u,a u=if G.Adj v u then d-b u else 0) (i:Fin 5), d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i :=by
  intro pentCycle defect pm optDef siteWeight
  have betterRow : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V) (j:Fin 5), (∑w:V,defect G C u w)≤∑w:V,if G.Adj u w ∧ pentCycle j (C w)=false then (1:ℚ) else 0 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.betterRow
  have cyclicRowCost : ∀ (q:Fin 5→ℚ) (i:Fin 5), (∑j:Fin 5,q j*(if pentCycle (i+1) j=false then 1 else 0))=(∑j:Fin 5,q j)-pm q i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclicRowCost
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.siteWeightFub
  have neighbourBudget : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (v:V) (b:V→ℚ) (_cost:∀u,b u=∑w:V,defect G C u w), (∑u:V,if G.Adj v u then b u else 0)≤ optDef G C/2 := @ErdosGlobalPentagon1000.neighbourBudget
  have slackOutside {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→Fin 5)(opt:∀K:V→Fin 5,optDef G C≤ optDef G K)(v:V)(d:ℚ)(d0:0≤ d)
   (b:V→ℚ)(b0:∀u,0≤ b u)(cost:∀u,b u=∑w:V,defect G C u w)(peak:b v=d)
   (a:V→ℚ)(ac:∀u,a u=if G.Adj v u then d-b u else 0)(i:Fin 5):
   d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i:=by
   let f(j:Fin 5):ℚ:=if pentCycle (i+1) j=false then 1 else 0
   have optrow:=betterRow G C opt v (i+1)
   rw[←cost,peak]at optrow
   have bd:=neighbourBudget G tri C v b cost
   have point(u:V): d*(if G.Adj v u ∧ pentCycle (i+1) (C u)=false then (1:ℚ) else 0)-
            (if G.Adj v u then b u else 0)≤ a u*f (C u):=by
     rw[ac];dsimp only[f];by_cases e:G.Adj v u <;>by_cases c:pentCycle (i+1) (C u)=false <;>simp[e,c,b0 u]
   have z:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>point u)
   simp only[sum_sub_distrib,←mul_sum]at z
   rw[siteWeightFub C a f]at z
   change _≤∑j:Fin 5,siteWeight C a j*(if pentCycle (i+1) j=false then 1 else 0)at z
   rw[cyclicRowCost]at z
   nlinarith only[z,bd,mul_le_mul_of_nonneg_left optrow d0]
  exact @slackOutside

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem weightedSiteCost :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let siteWeight {V:Type}[Fintype V](C:V→Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] (C:V→Fin 5) (a:V→ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
      ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0 :=by
  intro pentCycle siteWeight
  have siteWeightFub : ∀ {V:Type} [Fintype V] (C:V→Fin 5) (b:V→ℚ) (f:Fin 5→ℚ), (∑u:V,b u*f (C u))=∑j:Fin 5,siteWeight C b j*f j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.siteWeightFub
  have weightedSiteCost {V:Type}[Fintype V](C:V→Fin 5)(a:V→ℚ):
   (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
      ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0:=by
   let g(i j:Fin 5):ℚ:=if pentCycle i j then 1 else 0
   let q:=siteWeight C a
   have ed(i j:Fin 5):(if pentCycle i j then q i*q j else 0)=q i*(q j*g i j):=by cases e:pentCycle i j <;>simp[g,e]
   have ed'(u v:V):(if pentCycle (C u) (C v) then a u*a v else 0)=a u*(a v*g (C u) (C v)):=by cases e:pentCycle (C u) (C v) <;>simp[g,e]
   change (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j else 0)=_
   simp_rw[ed,ed',←mul_sum]
   have inside(u:V):(∑v:V,a v*g (C u) (C v))=∑j:Fin 5,q j*g (C u) j:=siteWeightFub C a _
   simp_rw[inside];exact (siteWeightFub C a (fun i=>∑j:Fin 5,q j*g i j)).symm
  exact @weightedSiteCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackLower :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let siteWeight {V:Type}[Fintype V](C:V→Fin 5)(b:V→ℚ)(j:Fin 5):ℚ:=
   ∑u:V,if C u=j then b u else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (_opt:∀K:V→Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cap:∀u,b u≤ d) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (_th:optDef G C/2≤ d^2), 10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))) :=by
  intro pentCycle defect missing pm optDef siteWeight
  have sharpFiveCover : ∀ (q:Fin 5→ℚ) (_pos:∀j,0≤ q j) (i:Fin 5) (_maxi:∀j,pm q j≤ pm q i), 10*((∑j:Fin 5,q j)-pm q i)^2≤9*(∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.sharpFiveCover
  have slackOutside : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (_opt:∀K:V→Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (a:V→ℚ) (_ac:∀u,a u=if G.Adj v u then d-b u else 0) (i:Fin 5), d^2-optDef G C/2≤(∑j:Fin 5,siteWeight C a j)-pm (siteWeight C a) i := @ErdosGlobalPentagon1000.slackOutside
  have weightedSiteCost : ∀ {V:Type} [Fintype V] (C:V→Fin 5) (a:V→ℚ), (∑i:Fin 5,∑j:Fin 5,if pentCycle i j then siteWeight C a i*siteWeight C a j else 0)=
        ∑u:V,∑v:V,if pentCycle (C u) (C v) then a u*a v else 0 := @ErdosGlobalPentagon1000.weightedSiteCost
  have slackLower {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→Fin 5)(opt:∀K:V→Fin 5,optDef G C≤ optDef G K)(v:V)(d:ℚ)(d0:0≤ d)
   (b:V→ℚ)(b0:∀u,0≤ b u)(cap:∀u,b u≤ d)(cost:∀u,b u=∑w:V,defect G C u w)(peak:b v=d)
   (th:optDef G C/2≤ d^2):
   10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))):=by
   let a(u:V):ℚ:=if G.Adj v u then d-b u else 0
   let q:=siteWeight C a
   have a0(u:V):0≤ a u:=by
     dsimp only[a]
     split
     · exact sub_nonneg.mpr (cap u)
     · exact le_rfl
   have q0(j:Fin 5):0≤ q j:=by
     change 0≤∑u:V,if C u=j then a u else 0
     apply sum_nonneg;intro u _;split
     · exact a0 u
     · exact le_rfl
   obtain ⟨i,_,best⟩:=Finset.exists_max_image (univ:Finset (Fin 5)) (pm q) univ_nonempty
   have cv:=sharpFiveCover q q0 i (fun j=>best j (mem_univ _))
   have lb:=slackOutside G tri C opt v d d0 b b0 cost peak a (fun _=>rfl) i
   change d^2-optDef G C/2≤(∑j:Fin 5,q j)-pm q i at lb
   have sq:=sq_le_sq' (by linarith only[lb,th]) lb
   have pt(u w:V):(if pentCycle (C u) (C w) then a u*a w else 0)≤ missing G C u w*((d-b u)*(d-b w)):=by
     have fee:0≤ missing G C u w*((d-b u)*(d-b w)):=by
       apply mul_nonneg _ (mul_nonneg (sub_nonneg.mpr (cap u)) (sub_nonneg.mpr (cap w)))
       dsimp only[missing];split <;>norm_num
     by_cases e:G.Adj v u
     · by_cases f:G.Adj v w
       · have no:¬G.Adj u w:=fun z=>tri {v,u,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨e,f,z⟩)
         by_cases cy:pentCycle (C u) (C w)=true <;>simp[a,e,f,no,cy,missing]
       · simpa[a,f]using fee
     · simpa[a,e]using fee
   have sumPt:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>pt u w))
   rw[←weightedSiteCost C a]at sumPt
   change (∑j:Fin 5,∑k:Fin 5,if pentCycle j k then q j*q k else 0)≤_ at sumPt
   linarith only[cv,sq,sumPt]
  exact @slackLower

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackAccount :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (m d:ℚ) (_d0:0≤ d) (_m0:0≤ m) (_each:∀j,m≤ wsum C j), d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
     (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
   d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2 :=by
  intro pentCycle defect diagonalDefect missing witness wsum
  have defectSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), defect G C u v=defect G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectSym
  have witnessPoint : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (u v w:V), witness G C u v w≤
     defect G C u v*(missing G C u w+missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessPoint
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessLower
  have missingSym : ∀ {V:Type} (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u v:V), missing G C u v=missing G C v u := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingSym
  have missingMoment : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:V→ℚ) (_nn:∀u,0≤ b u), (∑u:V,∑v:V,missing G C u v*(b u*b v))≤(∑u:V,b u)^2/2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.missingMoment
  have slackAccount {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(m d:ℚ)(d0:0≤ d)(m0:0≤ m)(each:∀j,m≤ wsum C j):
   d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
     (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
   d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2:=by
   let b(u:V):ℚ:=∑v:V,defect G C u v
   let row(u:V):ℚ:=∑w:V,missing G C u w
   have b0(u:V):0≤ b u:=sum_nonneg fun v _=>by dsimp[defect];split <;>norm_num
   have mi(u w:V):0≤ missing G C u w:=by dsimp[missing];split <;>norm_num
   have rows(u v:V):(∑w:V,defect G C u v*(missing G C u w+missing G C v w))=
        defect G C u v*row u+defect G C u v*row v:=by simp only[row,mul_add,sum_add_distrib,←mul_sum]
   have sym:(∑u:V,∑v:V,defect G C u v*row v)=∑u:V,∑v:V,defect G C u v*row u:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _;rw[defectSym G C v u]
   have lhs(u v:V):m*(defect G C u v+diagonalDefect G C u v)≤
         defect G C u v*row u+defect G C u v*row v:=by
     rw[←rows];apply le_trans (witnessLower G C m m0 each u v);apply sum_le_sum;intro w _;exact witnessPoint G tri C u v w
   have tally:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>lhs u v))
   simp only[←mul_sum,sum_add_distrib]at tally;rw[sym]at tally
   let B:ℚ:=∑u:V,∑w:V,b u*missing G C u w
   have beq:(∑u:V,∑v:V,defect G C u v*row u)=B:=by
     apply sum_congr rfl;intro u _;rw[←sum_mul,←mul_sum]
   rw[beq]at tally
   have switch:(∑u:V,∑w:V,b w*missing G C u w)=B:=by
     rw[sum_comm];apply sum_congr rfl;intro u _;apply sum_congr rfl;intro w _;rw[missingSym G C w u]
   have endpoint(u w:V):d*(b u*missing G C u w)+d*(b w*missing G C u w)+missing G C u w*((d-b u)*(d-b w))≤
       d^2*missing G C u w+missing G C u w*(b u*b w):=by apply le_of_eq;ring
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun w _=>endpoint u w))
   simp only[sum_add_distrib,←mul_sum]at top;rw[switch]at top
   have bnd:=missingMoment G C b b0
   have sc:=mul_le_mul_of_nonneg_left tally d0
   have group:(∑u:V,b u*(∑w:V,missing G C u w))=B:=by dsimp only[B];simp only[mul_sum]
   rw[group]at top
   change d*B+d*B+(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w)))≤_ at top
   change _≤(∑u:V,∑v:V,defect G C u v)^2/2 at bnd
   change d*m*_+(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w)))≤_
   linarith only[top,sc,bnd]
  exact @slackAccount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackSplitReal :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (n D Z M d U:ℝ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M :=by
  intro ptr pm ratio
  have slackUnit : ∀ (t r X M U:ℝ) (_t0:0≤ t) (_r0:0≤ r) (_r1:r≤1) (_u0:0≤ U) (_high:M≤(79/21)*(1+r/2)) (_cheap:X≤2*t*M) (_full:t*X+U≤ t^2*M+1/2) (_slack:(1/2:ℝ)≤ t^2 → (10/9)*(t^2-1/2)^2≤ U), X≤(83/20)*(1+r) := @ErdosGlobalPentagon1000.slackUnit
  have slackSplitReal(n D Z M d U:ℝ)(nn:0<n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)(m0:0≤ M)(u0:0≤ U)
   (small:500*D≤ n^2)(cheap:(93*n/500)*(D+Z)≤2*d*M)
   (price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2)
   (sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U):
   79*(D+Z/2)≤21*M:=by
   by_cases zero:D=0
   · subst D;linarith only[dz,zd,m0]
   have dp:0<D:=lt_of_le_of_ne (dz.trans zd) (Ne.symm zero)
   let p:=Real.sqrt D
   have pp:0<p:=Real.sqrt_pos.mpr dp
   have ps:p^2=D:=Real.sq_sqrt dp.le
   by_contra! h
   rw[←ps]at small cheap price sl h zd
   let m:ℝ:=93*n/500
   change m*(p^2+Z)≤2*d*M at cheap
   change d*m*(p^2+Z)+U≤ d^2*M+(p^2)^2/2 at price
   have r0:0≤ Z/p^2:=by positivity
   have r1:Z/p^2≤1:=(div_le_one (sq_pos_of_pos pp)).mpr zd
   have high:M/p^2≤(79/21)*(1+(Z/p^2)/2):=by field_simp[pp.ne'];nlinarith only[h]
   have cb:(m/p)*(1+Z/p^2)≤2*(d/p)*(M/p^2):=by field_simp[pp.ne'];nlinarith only[cheap]
   have pb:(d/p)*((m/p)*(1+Z/p^2))+U/p^4≤(d/p)^2*(M/p^2)+1/2:=by field_simp[pp.ne'];nlinarith only[price]
   have sb:(1/2:ℝ)≤(d/p)^2→(10/9)*((d/p)^2-1/2)^2≤ U/p^4:=by
     intro hu
     have base:p^2/2≤ d^2:=by
       rw[div_pow]at hu
       have ux:=(le_div_iff₀ (sq_pos_of_pos pp)).mp hu;linarith only[ux]
     have sh:=sl base
     field_simp[pp.ne'];nlinarith only[sh]
   have b:=slackUnit (d/p) (Z/p^2) ((m/p)*(1+Z/p^2)) (M/p^2) (U/p^4)
            (div_nonneg dd pp.le) r0 r1 (div_nonneg u0 (by positivity)) high cb pb sb
   have ratio:m/p≤83/20:=le_of_mul_le_mul_right b (show 0<1+Z/p^2 by linarith only[r0])
   have bound:=(div_le_iff₀ pp).mp ratio
   have mpos:0≤ m:=by dsimp[m];positivity
   have qb:=sq_le_sq' (show -((83/20)*p)≤ m by linarith only[pp,mpos]) bound
   dsimp only[m]at qb;nlinarith only[qb,small,sq_pos_of_pos pp]
  exact @slackSplitReal

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackSplitRat :
  ∀ (n D Z M d U:ℚ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M :=by
  have slackSplitReal : ∀ (n D Z M d U:ℝ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M := @ErdosGlobalPentagon1000.slackSplitReal
  have slackSplitRat(n D Z M d U:ℚ)(nn:0<n)(dz:0≤ Z)(zd:Z≤ D)(dd:0≤ d)(m0:0≤ M)(u0:0≤ U)
   (small:500*D≤ n^2)(cheap:(93*n/500)*(D+Z)≤2*d*M)
   (price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2)
   (sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U):
   79*(D+Z/2)≤21*M:=by
   apply (Rat.cast_le (K:=ℝ)).mp
   push_cast
   refine slackSplitReal (n:ℝ) D Z M d U (by exact_mod_cast nn) (by exact_mod_cast dz) (by exact_mod_cast zd) (by exact_mod_cast dd) (by exact_mod_cast m0) (by exact_mod_cast u0) (by exact_mod_cast small) (by exact_mod_cast cheap) (by exact_mod_cast price) ?_
   intro h
   have h' : D/2≤ d^2 := by exact_mod_cast h
   exact_mod_cast sl h'
  exact @slackSplitRat

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem size1000 :
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n :=by
  intro pm
  have pairGap : ∀ (q:Fin 5→ℚ) (j:Fin 5), (∑i:Fin 5,q i)-q j=pm q (j+1)+pm q (j+2) ∧
     (∑i:Fin 5,q i)+q j=pm q j+pm q (j+3)+pm q (j+4) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairGap
  have size1000(q:Fin 5→ℚ)(n:ℚ)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4066*n)(j:Fin 5):
   1868*n≤10000*q j ∧ 10000*q j≤2198*n:=by
   have h:=pairGap q j;rw[total]at h
   constructor
   · linarith only[h.1,maxPair (j+1),maxPair (j+2)]
   · linarith only[h.2,maxPair j,maxPair (j+3),maxPair (j+4)]
  exact @size1000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ratio1000 :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let opp(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+4 else t.1+1;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (t:Fin 5×Bool), (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1 :=by
  intro ptr pm opp ratio
  have partGap : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool), pm q t.1+q (ptr t)+pm q (opp t)=∑j:Fin 5,q j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.partGap
  have size1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n := @ErdosGlobalPentagon1000.size1000
  have ratio1000(q:Fin 5→ℚ)(n:ℚ)(pos:0<n)(total:∑i:Fin 5,q i=n)
   (maxPair:∀i:Fin 5,10000*pm q i≤4066*n)(t:Fin 5×Bool):
   (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
   ratio q n t*q (ptr t)=n/2-pm q t.1:=by
   have both:=size1000 q n total maxPair (ptr t);have hq:0<q (ptr t):=by linarith only[both.1,pos]
   have gap:=partGap q t;rw[total]at gap
   dsimp only[ratio];constructor
   · apply (le_div_iff₀ hq).mpr;linarith only[both.2,maxPair t.1,pos]
   constructor
   · apply (div_le_iff₀ hq).mpr;linarith only[both.2,gap,maxPair (opp t),pos]
   exact div_mul_cancel₀ _ (ne_of_gt hq)
  exact @ratio1000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackHigh :
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
   trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25) :=by
  intro ptr pick aw trialGram
  have slackHigh:∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
   trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25):=by decide +kernel
  exact @slackHigh

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackLow :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j :=by
  intro pentCycle ptr pick aw trialGram
  have slackLow:∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j:=by decide +kernel
  exact @slackLow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem slackPrices :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
   (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) :=by
  intro pentCycle ptr pick aw trialGram
  have adaptMono : ∀ (t:Fin 5×Bool) (r s:ℚ) (_h:r≤ s) (j:Fin 5), aw t r j≤ aw t s j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMono
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have gram48 : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,0≤ r t) (_hi:∀t,r t≤(23:ℚ)/31) (_fill:∀t,4*n/55≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (4*n/55)*(1/q i+1/q j)≤(∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)) ∧
     (∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j)≤(if i=j then (216:ℚ)/31 else (108:ℚ)/31) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.gram48
  have slackHigh : ∀i j:Fin 5,trialGram (fun _=>29/50) i j≤(237:ℚ)/50 ∧
     trialGram (fun _=>29/50) i j≤(if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackHigh
  have slackLow : ∀i j:Fin 5,pentCycle i j=true → (21:ℚ)/25≤ trialGram (fun _=>21/50) i j := @ErdosGlobalPentagon1000.slackLow
  have slackPrices(q:Fin 5→ℚ)(n:ℚ)(r:(Fin 5×Bool)→ℚ)(pos:∀j,0<q j)
   (lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)(fill:∀t,934*n/10000≤ r t*q (ptr t))(i j:Fin 5):
   (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
   (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
   (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25):=by
   have rp(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have low:trialGram (fun _=>21/50) i j≤ trialGram r i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (lo t) i) (adaptMono t _ _ (lo t) j) (adaptNonneg t _ (by norm_num) j) (adaptNonneg t _ (rp t) i)
   have high:trialGram r i j≤ trialGram (fun _=>29/50) i j:=by
     apply sum_le_sum;intro t _
     exact mul_le_mul (adaptMono t _ _ (hi t) i) (adaptMono t _ _ (hi t) j) (adaptNonneg t _ (rp t) j) (adaptNonneg t _ (by norm_num) i)
   refine ⟨fun cy=>(slackLow i j cy).trans low,high.trans (slackHigh i j).1,?_,high.trans (slackHigh i j).2⟩
   let N:ℚ:=(55/4)*(934*n/10000)
   have eq:4*N/55=934*n/10000:=by dsimp[N];ring
   have h:=gram48 q N r pos rp (fun t=>(hi t).trans (by norm_num)) (fun t=>by rw[eq];exact fill t) i j
   rw[eq]at h;exact h.1
  exact @slackPrices

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem roundSlackTrials :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle ptr pick aw pm wsum trialGram
  have classFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ ℚ), (∑v:V,f (C v))=∑i:Fin 5,wsum C i*f i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.classFub
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have adaptNonneg : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:0≤ r) (j:Fin 5), 0≤ aw t r j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptNonneg
  have adaptCap : ∀ (t:Fin 5×Bool) (r:ℚ) (_h:r≤1) (j:Fin 5), aw t r j≤1 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptCap
  have adaptMass : ∀ (q:Fin 5→ℚ) (t:Fin 5×Bool) (r:ℚ), (∑i:Fin 5,q i*aw t r i)=pm q t.1+r*q (ptr t) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.adaptMass
  have tenCost : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (r:(Fin 5×Bool)→ℚ) (_reach:∀t,r t*q (ptr t)=n/2-pm q t.1), (∑t:Fin 5×Bool,∑i:Fin 5,∑j:Fin 5,if pentCycle i j then q i*q j*(aw t (r t) i*aw t (r t) j) else 0)
     ≤2*n^2/5 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tenCost
  have pairClassFub : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (f:Fin 5→ Fin 5→ ℚ), (∑u:V,∑v:V,f (C u) (C v))=∑i:Fin 5,∑j:Fin 5,wsum C i*wsum C j*f i j := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairClassFub
  have tripleSwap : ∀ {T V:Type} [Fintype T] [Fintype V] (f:T→ V→ V→ ℚ), (∑t:T,∑u:V,∑v:V,f t u v)=∑u:V,∑v:V,∑t:T,f t u v := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.tripleSwap
  have roundSlackTrials {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→ Fin 5)(r:(Fin 5×Bool)→ ℚ)(lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (credit fee:V→V→ℚ)
   (price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
       50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v)
   (budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let q:Fin 5→ℚ:=wsum C;let n:ℚ:=Fintype.card V
   let a(t:Fin 5×Bool)(i:Fin 5):ℚ:=aw t (r t) i
   let F(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,a t i*a t j
   let J (i j:Fin 5):ℚ:=if pentCycle i j then F i j else 0
   have pos(t:Fin 5×Bool):0≤ r t:=le_trans (by norm_num) (lo t)
   have W(t:Fin 5×Bool):(∑v:V,a t (C v))=n/2:=by
     rw[classFub C (a t)]
     change (∑j:Fin 5,q j*aw t (r t) j)=n/2
     rw[adaptMass,reach];ring
   have tc:=tenCost q n (totalWeights C) r reach
   have full:(∑u:V,∑v:V,J (C u) (C v))≤2*n^2/5:=by
     rw[pairClassFub C J]
     apply le_trans _ tc
     rw[tripleSwap]
     apply le_of_eq;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
     by_cases e:pentCycle i j=true
     · simp only[e,if_true,J,F,←mul_sum,a,q]
     · simp[e,J]
   have pt(u v:V):50*(if G.Adj u v then F (C u) (C v) else 0)+credit u v≤50*J (C u) (C v)+fee u v:=price u v
   let A(t:Fin 5×Bool):ℚ:=∑u:V,∑v:V,if G.Adj u v then a t (C u)*a t (C v) else 0
   have ec:(∑t:Fin 5×Bool,A t)=∑u:V,∑v:V,if G.Adj u v then F (C u) (C v) else 0:=by
     dsimp only[A];rw[tripleSwap]
     apply sum_congr rfl;intro u _;apply sum_congr rfl;intro v _
     by_cases ed:G.Adj u v <;>simp[F,ed]
   have top:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V)) (fun v _=>pt u v))
   simp only[sum_add_distrib,←mul_sum]at top
   rw[←ec]at top
   have avg:(∑t:Fin 5×Bool,A t)≤2*n^2/5:=by linarith only[top,full,budget]
   have choice:∃t:Fin 5×Bool,A t≤ n^2/25:=by
     by_contra! h
     have b:=sum_lt_sum_of_nonempty (s:=(univ:Finset (Fin 5×Bool))) univ_nonempty (fun t _=>h t)
     simp only[sum_const,card_univ,nsmul_eq_mul]at b
     rw[show Fintype.card (Fin 5×Bool)=10 by decide]at b
     linarith only[avg,b]
   obtain ⟨t,ct⟩:=choice
   obtain ⟨T,sz,fee⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G
        (fun v=>a t (C v)) (n^2/50) (by positivity)
        (fun v=>⟨adaptNonneg t _ (pos t) _,adaptCap t _ (le_trans (hi t) (by norm_num)) _⟩)
        (le_of_eq (W t).symm) (by change A t≤2*(n^2/50);linarith only[ct])
   refine ⟨T,sz,?_⟩
   have num:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤ n^2:=by linarith only[fee]
   dsimp only[n]at num;exact_mod_cast num
  exact @roundSlackTrials

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierSlackNumbers :
  ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:1000*e≤ n^2) (_heavy:4066*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 :=by
  have heavierSlackNumbers(n m e:ℚ)(nn:0≤ n)(fee:1000*e≤ n^2)(heavy:4066*n≤10000*m):
   e+m*(n/2-m)/2≤ n^2/50:=by
   have z1:0≤ m-4066*n/10000:=by linarith only[heavy]
   have z2:0≤ m+4066*n/10000-n/2:=by linarith only[heavy,nn]
   nlinarith only[fee,mul_nonneg z1 z2,sq_nonneg n]
  exact @heavierSlackNumbers

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem heavierSlack :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let pairSites {V:Type}[Fintype V](C:V→ Fin 5)(i:Fin 5):Finset V:=
   (univ.filter fun v=>C v=i)∪(univ.filter fun v=>C v=i+2);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:500*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect pm wsum pairSites optDef
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed
  have pairSitesMass : ∀ {V:Type} [Fintype V] (C:V→ Fin 5) (i:Fin 5), ((pairSites C i).card:ℚ)=pm (wsum C) i := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairSitesMass
  have pairOptEdges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (i:Fin 5) (S:Finset V) (_sub:S⊆pairSites C i), 2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤ optDef G C := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pairOptEdges
  have heavierSlackNumbers : ∀ (n m e:ℚ) (_nn:0≤ n) (_fee:1000*e≤ n^2) (_heavy:4066*n≤10000*m), e+m*(n/2-m)/2≤ n^2/50 := @ErdosGlobalPentagon1000.heavierSlackNumbers
  have heavierSlack {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (C:V→ Fin 5)(cap:500*optDef G C≤(Fintype.card V:ℚ)^2)
   (i:Fin 5)(heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let S:=pairSites C i
   have h:4066*(Fintype.card V:ℚ)≤10000*S.card:=by rw[pairSitesMass];exact heavy
   by_cases big:Fintype.card V/2≤ S.card
   · obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq big
     have e:=pairOptEdges G C i T ts
     have rr:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by linarith only[cap,e,sq_nonneg (Fintype.card V:ℚ)]
     exact ⟨T,sz,by exact_mod_cast rr⟩
   have light:=le_of_lt (lt_of_not_ge big)
   have h':2*(Fintype.card V:ℚ)≤5*S.card:=by linarith only[h,Nat.cast_nonneg (Fintype.card V) (α:=ℚ)]
   apply robustSparseSeed G tri S (by exact_mod_cast h') light
   apply heavierSlackNumbers _ _ _ (by positivity) _ h
   linarith only[cap,pairOptEdges G C i S (Subset.rfl)]
  exact @heavierSlack

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem paySlack :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_each:∀j,0<wsum C j) (_fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing ptr pick aw pm wsum trialGram
  have slackPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
     (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackPrices
  have roundSlackTrials : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (r:(Fin 5×Bool)→ ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (credit fee:V→V→ℚ) (_price:∀u v,50*(if G.Adj u v then trialGram r (C u) (C v) else 0)+credit u v≤
         50*(if pentCycle (C u) (C v) then trialGram r (C u) (C v) else 0)+fee u v) (_budget:(∑u:V,∑v:V,fee u v)≤∑u:V,∑v:V,credit u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.roundSlackTrials
  have paySlack {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (C:V→Fin 5)(r:(Fin 5×Bool)→ℚ)(lo:∀t,(21:ℚ)/50≤ r t)(hi:∀t,r t≤(29:ℚ)/50)
   (each:∀j,0<wsum C j)(fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t))
   (reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1)
   (P:Fin 5→Fin 5→ℚ)(legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j)
   (budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
      ∑u:V,∑v:V,P (C u) (C v)*missing G C u v):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   apply roundSlackTrials G C r lo hi reach (fun u v=>P (C u) (C v)*missing G C u v)
      (fun u v=>158*defect G C u v+79*diagonalDefect G C u v)
   · intro u v
     have gr:=slackPrices (wsum C) (Fintype.card V) r each lo hi fill (C u) (C v)
     by_cases e:G.Adj u v
     · have mi:missing G C u v=0:=by simp[missing,e]
       rw[if_pos e,mi,mul_zero,add_zero]
       by_cases c:pentCycle (C u) (C v)=true
       · have d:defect G C u v=0:=by simp[defect,c]
         rw[d,if_pos c];have h:0≤ diagonalDefect G C u v:=by dsimp[diagonalDefect];split <;>norm_num
         linarith only[h]
       · have cc:pentCycle (C u) (C v)=false:=by simpa using c
         have d:defect G C u v=1:=if_pos ⟨e,cc⟩
         rw[d,if_neg c];have h:=gr.2.2.2
         by_cases sm:C u=C v
         · have di:diagonalDefect G C u v=1:=if_pos ⟨e,sm⟩;rw[di];rw[if_pos sm]at h;linarith only[h]
         · have di:diagonalDefect G C u v=0:=by simp[diagonalDefect,sm]
           rw[di];rw[if_neg sm]at h;linarith only[h]
     · by_cases c:pentCycle (C u) (C v)=true
       · simpa[e,c,missing,defect,diagonalDefect]using legal (C u) (C v) c
       · simp[e,c,missing,defect,diagonalDefect]
   · simpa only[sum_add_distrib,←mul_sum]using budget
  exact @paySlack

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem fullPentagon1000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  let defect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ pentCycle (C u) (C v)=false then 1 else 0;
  let diagonalDefect {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if G.Adj u v ∧ C u=C v then 1 else 0;
  let missing {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v:V):ℚ:=
   if pentCycle (C u) (C v)=true ∧ ¬G.Adj u v then 1 else 0;
  let witness {V:Type}(G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5)(u v w:V):ℚ:=
   defect G C u v*(if pentCycle (C u) (C w)=true ∧ pentCycle (C v) (C w)=true then 1 else 0);
  let ptr(t:Fin 5×Bool):Fin 5:=if t.2 then t.1+3 else t.1+4;
  let pick(t:Fin 5×Bool)(j:Fin 5):Bool:=decide (j=t.1 ∨ j=t.1+2);
  let aw(t:Fin 5×Bool)(r:ℚ)(j:Fin 5):ℚ:=if j=ptr t then r else if pick t j then 1 else 0;
  let pm(q:Fin 5→ℚ)(i:Fin 5):ℚ:=q i+q (i+2);
  let wsum {V:Type}[Fintype V](C:V→ Fin 5)(j:Fin 5):ℚ:=((univ:Finset V).filter fun v=>C v=j).card;
  let ratio(q:Fin 5→ℚ)(n:ℚ)(t:Fin 5×Bool):ℚ:=(n/2-pm q t.1)/q (ptr t);
  let optDef {V:Type}[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](C:V→ Fin 5):ℚ:=
   ∑x:V,∑y:V,defect G C x y;
  let trialGram(r:(Fin 5×Bool)→ℚ)(i j:Fin 5):ℚ:=∑t:Fin 5×Bool,aw t (r t) i*aw t (r t) j;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:500*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle defect diagonalDefect missing witness ptr pick aw pm wsum ratio optDef trialGram
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor
  have cyclLoop : ∀i:Fin 5,pentCycle i i=false := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.cyclLoop
  have defectRow : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (u:V), (∑v:V,defect G C u v)=(((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card:ℚ) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.defectRow
  have totalWeights : ∀ {V:Type} [Fintype V] (C:V→ Fin 5), ∑i:Fin 5,wsum C i=Fintype.card V := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.totalWeights
  have witnessUpper : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (d:ℕ) (_degree:∀u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card≤ d), (∑u:V,∑v:V,∑w:V,witness G C u v w)≤
          2*(d:ℚ)*(∑u:V,∑w:V,missing G C u w) := @ErdosGlobalPentagon1000.witnessUpper
  have witnessLower : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (b:ℚ) (_nn:0≤ b) (_each:∀j,b≤ wsum C j) (u v:V), b*(defect G C u v+diagonalDefect G C u v)≤∑w:V,witness G C u v w := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.witnessLower
  have pickLabel : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5), ∃C':V→ Fin 5,optDef G C'≤ optDef G C ∧ ∀K:V→ Fin 5,optDef G C'≤ optDef G K := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.pickLabel
  have nearRowSharp : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (_optimal:∀C':V→ Fin 5,optDef G C≤ optDef G C') (u:V), 10*(∑v:V,defect G C u v)^2≤9*(∑v:V,∑w:V,missing G C v w) := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.nearRowSharp
  have slackLower : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→Fin 5) (_opt:∀K:V→Fin 5,optDef G C≤ optDef G K) (v:V) (d:ℚ) (_d0:0≤ d) (b:V→ℚ) (_b0:∀u,0≤ b u) (_cap:∀u,b u≤ d) (_cost:∀u,b u=∑w:V,defect G C u w) (_peak:b v=d) (_th:optDef G C/2≤ d^2), 10*(d^2-optDef G C/2)^2≤9*(∑u:V,∑w:V,missing G C u w*((d-b u)*(d-b w))) := @ErdosGlobalPentagon1000.slackLower
  have slackAccount : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (m d:ℚ) (_d0:0≤ d) (_m0:0≤ m) (_each:∀j,m≤ wsum C j), d*m*((∑u:V,∑v:V,defect G C u v)+(∑u:V,∑v:V,diagonalDefect G C u v))+
       (∑u:V,∑w:V,missing G C u w*((d-∑v:V,defect G C u v)*(d-∑v:V,defect G C w v)))≤
     d^2*(∑u:V,∑w:V,missing G C u w)+(∑u:V,∑v:V,defect G C u v)^2/2 := @ErdosGlobalPentagon1000.slackAccount
  have slackSplitRat : ∀ (n D Z M d U:ℚ) (_nn:0<n) (_dz:0≤ Z) (_zd:Z≤ D) (_dd:0≤ d) (_m0:0≤ M) (_u0:0≤ U) (_small:500*D≤ n^2) (_cheap:(93*n/500)*(D+Z)≤2*d*M) (_price:d*(93*n/500)*(D+Z)+U≤ d^2*M+D^2/2) (_sl:D/2≤ d^2 → 10*(d^2-D/2)^2≤9*U), 79*(D+Z/2)≤21*M := @ErdosGlobalPentagon1000.slackSplitRat
  have size1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (j:Fin 5), 1868*n≤10000*q j ∧ 10000*q j≤2198*n := @ErdosGlobalPentagon1000.size1000
  have ratio1000 : ∀ (q:Fin 5→ℚ) (n:ℚ) (_pos:0<n) (_total:∑i:Fin 5,q i=n) (_maxPair:∀i:Fin 5,10000*pm q i≤4066*n) (t:Fin 5×Bool), (21:ℚ)/50≤ ratio q n t ∧ ratio q n t≤(29:ℚ)/50 ∧
     ratio q n t*q (ptr t)=n/2-pm q t.1 := @ErdosGlobalPentagon1000.ratio1000
  have slackPrices : ∀ (q:Fin 5→ℚ) (n:ℚ) (r:(Fin 5×Bool)→ℚ) (_pos:∀j,0<q j) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_fill:∀t,934*n/10000≤ r t*q (ptr t)) (i j:Fin 5), (pentCycle i j=true → (21:ℚ)/25≤ trialGram r i j) ∧ (trialGram r i j≤(237:ℚ)/50) ∧
     (pentCycle i j=true → (934*n/10000)*(1/q i+1/q j)≤ trialGram r i j) ∧
     (trialGram r i j≤ if i=j then (237:ℚ)/50 else (79:ℚ)/25) := @ErdosGlobalPentagon1000.slackPrices
  have heavierSlack : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (C:V→ Fin 5) (_cap:500*optDef G C≤(Fintype.card V:ℚ)^2) (i:Fin 5) (_heavy:4066*(Fintype.card V:ℚ)≤10000*pm (wsum C) i), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.heavierSlack
  have paySlack : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→Fin 5) (r:(Fin 5×Bool)→ℚ) (_lo:∀t,(21:ℚ)/50≤ r t) (_hi:∀t,r t≤(29:ℚ)/50) (_each:∀j,0<wsum C j) (_fill:∀t,934*(Fintype.card V:ℚ)/10000≤ r t*wsum C (ptr t)) (_reach:∀t,r t*wsum C (ptr t)=(Fintype.card V:ℚ)/2-pm (wsum C) t.1) (P:Fin 5→Fin 5→ℚ) (_legal:∀i j,pentCycle i j=true → P i j≤50*trialGram r i j) (_budget:158*(∑u:V,∑v:V,defect G C u v)+79*(∑u:V,∑v:V,diagonalDefect G C u v)≤
        ∑u:V,∑v:V,P (C u) (C v)*missing G C u v), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.paySlack
  have fullPentagon1000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(K:V→ Fin 5)
   (edits:500*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   by_cases zero:Fintype.card V=0
   · exact independentFloor G ∅ (by simp) (by simp[zero])
   let n:ℚ:=Fintype.card V
   have pos:0<n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero zero
   have cap0:500*optDef G K≤ n^2:=by dsimp only[optDef,n];simp_rw[defectRow];exact_mod_cast edits
   obtain ⟨C,c0,opt⟩:=pickLabel G K
   have cap:500*optDef G C≤ n^2:=by linarith only[c0,cap0]
   let q:Fin 5→ℚ:=wsum C
   by_cases big:∃i:Fin 5,4066*n≤10000*pm q i
   · obtain ⟨i,h⟩:=big;exact heavierSlack G tri C cap i h
   have small(i:Fin 5):10000*pm q i≤4066*n:=le_of_lt (lt_of_not_ge (fun e=>big ⟨i,e⟩))
   have all:∑i:Fin 5,q i=n:=totalWeights C
   let r:=ratio q n
   have z:=ratio1000 q n pos all small
   have each(j:Fin 5):0<q j:=by linarith only[(size1000 q n all small j).1,pos]
   have fill(t:Fin 5×Bool):934*n/10000≤ r t*q (ptr t):=by dsimp only[r];rw[(z t).2.2];linarith only[small t.1]
   have prices:=slackPrices q n r each (fun t=>(z t).1) (fun t=>(z t).2.1) fill
   let D:ℚ:=optDef G C
   let Z:ℚ:=∑u:V,∑v:V,diagonalDefect G C u v
   let M:ℚ:=∑u:V,∑v:V,missing G C u v
   let b(u:V):ℕ:=((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card
   have : Nonempty V:=Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero zero)
   obtain ⟨v,_,degree⟩:=Finset.exists_max_image (univ:Finset V) b univ_nonempty
   let d:=b v
   have hsq:=nearRowSharp G tri C opt v
   rw[defectRow]at hsq;change 10*(d:ℚ)^2≤9*M at hsq
   have z0:0≤ Z:=sum_nonneg fun u _=>sum_nonneg fun w _=>by dsimp[diagonalDefect];split <;>norm_num
   have zd:Z≤ D:=by
     apply sum_le_sum;intro u _;apply sum_le_sum;intro w _
     by_cases e:G.Adj u w
     · by_cases sm:C u=C w
       · have cc:pentCycle (C u) (C w)=false:=by rw[sm,cyclLoop]
         simp[diagonalDefect,defect,e,sm,cyclLoop]
       · simp[diagonalDefect,sm];dsimp[defect];split <;>norm_num
     · simp[diagonalDefect,defect,e]
   have kg(j:Fin 5):93*n/500≤ wsum C j:=by linarith only[(size1000 q n all small j).1,pos]
   let br(u:V):ℚ:=∑w:V,defect G C u w
   let U:ℚ:=∑u:V,∑w:V,missing G C u w*(((d:ℚ)-br u)*((d:ℚ)-br w))
   have b0(u:V):0≤ br u:=sum_nonneg fun w _=>by dsimp only[defect];split <;>norm_num
   have bc(u:V):br u≤(d:ℚ):=by dsimp only[br];rw[defectRow];exact_mod_cast degree u (mem_univ _)
   have bv:br v=(d:ℚ):=by dsimp only[br];rw[defectRow]
   have miss(u w:V):0≤ missing G C u w:=by dsimp only[missing];split <;>norm_num
   have m0:0≤ M:=sum_nonneg fun u _=>sum_nonneg fun w _=>miss u w
   have un:0≤ U:=sum_nonneg fun u _=>sum_nonneg fun w _=>mul_nonneg (miss u w) (mul_nonneg (sub_nonneg.mpr (bc u)) (sub_nonneg.mpr (bc w)))
   have lower:=sum_le_sum (s:=(univ:Finset V)) (fun u _=>sum_le_sum (s:=(univ:Finset V))
      (fun w _=>witnessLower G C (93*n/500) (by positivity) kg u w))
   have cheap:=le_trans lower (witnessUpper G tri C d (fun u=>degree u (mem_univ _)))
   simp only[←mul_sum,sum_add_distrib]at cheap
   change (93*n/500)*(D+Z)≤2*(d:ℚ)*M at cheap
   have fee:=slackAccount G tri C (93*n/500) d (Nat.cast_nonneg _) (by positivity) kg
   change (d:ℚ)*(93*n/500)*(D+Z)+U≤(d:ℚ)^2*M+D^2/2 at fee
   have tail:D/2≤(d:ℚ)^2→10*((d:ℚ)^2-D/2)^2≤9*U:=fun z=>slackLower G tri C opt v d (Nat.cast_nonneg _) br b0 bc (fun _=>rfl) bv z
   have direct:=slackSplitRat n D Z M d U pos z0 zd (Nat.cast_nonneg _) m0 un cap cheap fee tail
   apply paySlack G C r (fun t=>(z t).1) (fun t=>(z t).2.1) each fill (fun t=>(z t).2.2) (fun _ _=>42)
   · intro i j c;linarith only[(prices i j).1 c]
   · simp only[←mul_sum];change 158*D+79*Z≤42*M;linarith only[direct]
  exact @fullPentagon1000

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem globalEditSet1000 :
  let pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) (_small:1000*F.card≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
  intro pentCycle
  have countGlobalEdits : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:V→ Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u), (∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (C u) (C v)=false).card)≤2*F.card := @OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.countGlobalEdits
  have fullPentagon1000 : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (K:V→ Fin 5) (_edits:500*(∑u:V,((univ:Finset V).filter fun v=>G.Adj u v ∧ pentCycle (K u) (K v)=false).card)≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.fullPentagon1000
  have globalEditSet1000 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
   (C:V→Fin 5)(F:Finset (Sym2 V))
   (cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u)
   (small:1000*F.card≤(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   apply fullPentagon1000 G tri C
   have h:=countGlobalEdits G C F cover;omega
  exact @globalEditSet1000

end ErdosGlobalPentagon1000
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H1 :=by
  classical
  have result : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_tri:G.CliqueFree 3) (C:V→Fin 5) (F:Finset (Sym2 V)) (_cover:∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) (_small:1000*F.card≤(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @ErdosGlobalPentagon1000.globalEditSet1000
  intro V _ G tri _ near _ _ _ _ _ _ _ _ _ _
  obtain ⟨C,F,co,sm⟩:=near
  obtain ⟨T,sz,fee⟩:=result G tri C F co sm
  exact ⟨(T:Set V),by rw[Set.ncard_coe_finset,sz];omega,fee⟩
