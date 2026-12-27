import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1
import Mathlib
/-
# Sharp one-sided edit radii for four balanced odd-cycle models

An arbitrary n-vertex graph G has an actual floor-half spanning at most n²/50 edges
whenever at most the following numbers of G-edges are outside a graph H mapping to
the indicated odd cycle with equal-size fibres (empty graph allowed):
C7: 48n²/2275; C9: 112n²/3825; C11: 64n²/1925; C13: 288n²/8125.
G can have triangles and can omit any number of H-edges. No minimum degree, spectrum,
regularity or graph-order parity is assumed for G, and H need not be a complete blow-up.
The four guarantees are proved below, not deferred to hypotheses. The first residual
keeps all original triangle-free/spectral assumptions, in the unbalanced-fibre case;
the second is the actual
spectral exterior with all four proposed neighborhoods excluded.

The proof rotates complementary split-fibre bisections. A uniform pair costs at most
n²/(2g²)+(1/2−1/(4g))D, D counting the one-sided off-model edges. The coefficient uses
the per-vertex average squared fractional weight and an exact zero-loss rounding, not
an asymptotic graphon approximation. There is also a matching conventional upper
construction: in an equal complete cycle blow-up sprinkle edges at density p inside
each fibre. Adjacent fractional sites cannot coexist at a minimizer of the expected
bisection polynomial when p<1. Fractional sites therefore all have equally many
full neighbors and equal masses, reducing the endpoint computation to 9, 18, 30 and
47 rational affine forms for C7, C9, C11 and C13. The upper construction is not
formalized by this file, does not exclude triangles in G and does not disprove #128.

Credit: merged spectral exterior and odd-cycle sparse-half statements by @damred;
@bigdegenenergy #260573 on exact pipage rounding, and @ashnewmanjones and @iskamag
on induced-edge counts in the merged ancestors. Related: Bedenknecht–Mota–Reiher–
Schacht, arXiv:1609.05712, for pure generalized-Andrásfai-homomorphic models.
This is a restricted sharp edit-stability result, not a proof of unrestricted #128.
-/
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1
open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse (round_to)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem sum_guard :
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := by
  intro V _ _ S f
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.sum_guard
  intro V _ _ G _ S T
  have one (x:V):(∑y:V,if G.Adj x y then mark T y else 0)=(#(T.filter (G.Adj x)):ℚ):=by
    calc _ = ∑y:V,if y∈T then (if G.Adj x y then (1:ℚ) else 0) else 0 := by
          apply sum_congr rfl;intro y _;by_cases e:G.Adj x y <;> by_cases k:y∈T <;> simp[e,k,mark]
         _ = _ := by rw[sum_guard,←sum_filter];simp
  unfold energy
  calc _ = ∑x:V,if x∈S then (#(T.filter (G.Adj x)):ℚ) else 0 :=by
          apply sum_congr rfl;intro x _
          by_cases h:x∈S
          · simp only[h,mark,↓reduceIte,one_mul];simpa [mark] using one x
          · simp [mark,h]
       _ = _ :=by rw[sum_guard,Nat.cast_sum]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  intro V _ G _ n l m h hm
  obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem totalEnergy :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.count
  intro V _ _ G _
  have wu : (fun (_:V)=>(1:ℚ))=mark (univ:Finset V) := by funext x;simp [mark]
  rw[wu,count]
  have z : (∑ x : V, #(univ.filter (G.Adj x))) = 2 * G.edgeSet.ncard := by
    simp_rw [←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
    rw[←G.coe_edgeFinset,Set.ncard_coe_finset];exact G.sum_degrees_eq_twice_card_edges
  exact_mod_cast z

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem fiberSum :
  let fiberWeight {V I:Type}[Fintype V][DecidableEq I](t:V→I)(i:I):ℚ:=
   (univ.filter (fun x=>t x=i)).card;
  ∀ {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (t:V→I) (f:I→ℚ), (∑x:V,f (t x))=∑i:I,fiberWeight t i*f i := by
  intro fiberWeight
  intro V I _ _ _ t f
  classical
  calc _=∑x:V,∑i:I,if t x=i then f i else 0:=by simp
       _=_:=by
         rw[sum_comm];apply sum_congr rfl;intro i _
         rw[←sum_filter];simp[fiberWeight]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem fiberDouble :
  let fiberWeight {V I:Type}[Fintype V][DecidableEq I](t:V→I)(i:I):ℚ:=
   (univ.filter (fun x=>t x=i)).card;
  ∀ {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (t:V→I) (f:I→I→ℚ), (∑x:V,∑y:V,f (t x) (t y))=∑i:I,∑j:I,fiberWeight t i*fiberWeight t j*f i j := by
  intro fiberWeight
  have fiberSum : ∀ {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (t:V→I) (f:I→ℚ), (∑x:V,f (t x))=∑i:I,fiberWeight t i*f i := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.fiberSum
  intro V I _ _ _ t f
  calc _=∑x:V,∑j:I,fiberWeight t j*f (t x) j:=by apply sum_congr rfl;intro x _;exact fiberSum t _ 
       _=∑i:I,fiberWeight t i*∑j:I,fiberWeight t j*f i j:=fiberSum t (fun i=>∑j:I, fiberWeight t j*f i j)
       _=_:=by simp_rw[mul_sum,mul_assoc]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem weightedCycle :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let fiberWeight {V I:Type}[Fintype V][DecidableEq I](t:V→I)(i:I):ℚ:=
   (univ.filter (fun x=>t x=i)).card;
  ∀ {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (H:SimpleGraph V) [DecidableRel H.Adj] (t:V→I) (next:I→I) (_hom:∀x y,H.Adj x y→t y=next (t x) ∨ t x=next (t y)) (f:I→ℚ) (_nf:∀i,0≤ f i), energy H (fun x=>f (t x)) (fun x=>f (t x))/2≤
 ∑i:I,(fiberWeight t i*f i)*(fiberWeight t (next i)*f (next i)) := by
  intro energy fiberWeight
  have fiberDouble : ∀ {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (t:V→I) (f:I→I→ℚ), (∑x:V,∑y:V,f (t x) (t y))=∑i:I,∑j:I,fiberWeight t i*fiberWeight t j*f i j := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.fiberDouble
  intro V I _ _ _ H _ t next hom f nf
  classical
  let F(i j:I):ℚ:=if j=next i then f i*f j else 0
  have g(i j:I):0≤ F i j:=by dsimp[F];split_ifs;exact mul_nonneg (nf _) (nf _);exact le_rfl
  have work (x y:V):(if H.Adj x y then f (t x)*f (t y) else 0)≤ F (t x) (t y)+F (t y) (t x):=by
    by_cases e:H.Adj x y
    · rw[if_pos e];rcases hom x y e with h|h
      · have p:F (t x) (t y)=f (t x)*f (t y):=if_pos h
        linarith only[p,g (t y) (t x)]
      · have p:F (t y) (t x)=f (t y)*f (t x):=if_pos h
        rw[mul_comm] at p;linarith only[p,g (t x) (t y)]
    · rw[if_neg e];exact add_nonneg (g _ _) (g _ _)
  have bd:energy H (fun x=>f (t x)) (fun x=>f (t x)) ≤
    (∑x:V,∑y:V,F (t x) (t y))+(∑x:V,∑y:V,F (t y) (t x)):=by
    unfold energy;rw[←sum_add_distrib];apply sum_le_sum;intro x _;rw[←sum_add_distrib];apply sum_le_sum;intro y _;exact work x y
  have sw:(∑x:V,∑y:V,F (t y) (t x))=(∑x:V,∑y:V,F (t x) (t y)):=sum_comm
  rw[sw,fiberDouble t F] at bd
  have fsum(i:I):(∑j:I, fiberWeight t i*fiberWeight t j*F i j)=(fiberWeight t i*f i)*(fiberWeight t (next i)*f (next i)):=by
    simp only[F,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true];ring
  simp_rw[fsum] at bd
  linarith only[bd]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem weightAvSum :
  let weightAv {I:Type}[Fintype I](m f:I→ℚ):ℚ:=∑i,m i*f i;
  ∀ {I V:Type} [Fintype I] [Fintype V] (m:I→ℚ) (f:I→V→ℚ), weightAv m (fun i=>∑x:V,f i x)=∑x:V,weightAv m (fun i=>f i x) := by
  intro weightAv
  intro I V _ _ m f
  unfold weightAv;simp_rw[mul_sum];rw[sum_comm]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem weightAvDeg :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let weightAv {I:Type}[Fintype I](m f:I→ℚ):ℚ:=∑i,m i*f i;
  ∀ {I V:Type} [Fintype I] [Fintype V] (m:I→ℚ) (G:SimpleGraph V) [DecidableRel G.Adj] (p:I→V→ℚ), weightAv m (fun i=>energy G (p i) (p i))=
 ∑x:V,∑y:V,if G.Adj x y then weightAv m (fun i=>p i x*p i y) else 0 := by
  intro energy weightAv
  have weightAvSum : ∀ {I V:Type} [Fintype I] [Fintype V] (m:I→ℚ) (f:I→V→ℚ), weightAv m (fun i=>∑x:V,f i x)=∑x:V,weightAv m (fun i=>f i x) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.weightAvSum
  intro I V _ _ m G _ p
  unfold energy;rw[weightAvSum];apply sum_congr rfl;intro x _;rw[weightAvSum]
  apply sum_congr rfl;intro y _;by_cases g:G.Adj x y <;>simp [g,weightAv]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem weightAvHalf :
  let weightAv {I:Type}[Fintype I](m f:I→ℚ):ℚ:=∑i,m i*f i;
  ∀ {I:Type} [Fintype I] (m f:I→ℚ), weightAv m (fun i=>f i/2)=weightAv m f/2 := by
  intro weightAv
  intro I _ m f
  unfold weightAv;simp only[div_eq_mul_inv,Finset.sum_mul,mul_assoc]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem ensemble :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let weightAv {I:Type}[Fintype I](m f:I→ℚ):ℚ:=∑i,m i*f i;
  ∀ {I V:Type} [Fintype I] [Nonempty I] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (m:I→ℚ) (p:I→V→ℚ) {B θ n:ℚ} (_wm:∀i,0≤ m i) (_ws:(∑i,m i)=1) (_box:∀i x,0≤ p i x ∧ p i x≤1) (_mass:∀i,(∑x:V,p i x)=n/2) (_expose:∀x y,weightAv m (fun i=>p i x*p i y)≤θ) (_base:weightAv m (fun i=>energy H (p i) (p i)/2)≤ B), halfPlan G n (B+θ*((G.edgeSet\H.edgeSet).ncard:ℚ)) := by
  intro energy halfPlan weightAv
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.totalEnergy
  have weightAvDeg : ∀ {I V:Type} [Fintype I] [Fintype V] (m:I→ℚ) (G:SimpleGraph V) [DecidableRel G.Adj] (p:I→V→ℚ), weightAv m (fun i=>energy G (p i) (p i))=
     ∑x:V,∑y:V,if G.Adj x y then weightAv m (fun i=>p i x*p i y) else 0 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.weightAvDeg
  have weightAvHalf : ∀ {I:Type} [Fintype I] (m f:I→ℚ), weightAv m (fun i=>f i/2)=weightAv m f/2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.weightAvHalf
  intro I V _ _ _ _ G H _ _ m p B θ n wm ws box mass expose base
  classical
  let F:=G\H
  let hxy(x y:V):=weightAv m (fun i=>p i x*p i y)
  have d(x y:V):(if G.Adj x y then hxy x y else 0)≤(if H.Adj x y then hxy x y else 0)+
       (if F.Adj x y then θ else 0):=by
    have z:0≤ hxy x y:=sum_nonneg (fun i _=>mul_nonneg (wm i) (mul_nonneg (box i x).1 (box i y).1))
    have ge:=expose x y
    by_cases g:G.Adj x y <;> by_cases h:H.Adj x y <;> simp [F,SimpleGraph.sdiff_adj,g,h,hxy] at * <;> linarith
  have cnt:(∑x:V,∑y:V,if F.Adj x y then θ else 0) = θ*(2*F.edgeSet.ncard:ℚ):=by
    rw[← totalEnergy F];unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases f:F.Adj x y <;> simp[f]
  have sm:weightAv m (fun i=>energy G (p i) (p i))≤
    weightAv m (fun i=>energy H (p i) (p i))+θ*(2*F.edgeSet.ncard:ℚ):=by
    rw[weightAvDeg,weightAvDeg,←cnt,←sum_add_distrib];apply sum_le_sum;intro x _
    rw[←sum_add_distrib];apply sum_le_sum;intro y _;exact d x y
  have ed:F.edgeSet=G.edgeSet\H.edgeSet:=SimpleGraph.edgeSet_sdiff G H
  rw[ed] at sm;rw[weightAvHalf] at base
  let q(i:I):=energy G (p i) (p i)/2
  obtain ⟨i,_,hi⟩:=Finset.exists_min_image (Finset.univ:Finset I) q (Finset.univ_nonempty)
  have eq: q i=∑j,m j*q i:=by rw[←sum_mul,ws,one_mul]
  have mq:q i≤ weightAv m q:=by
    calc _=∑j,m j*q i:=eq
         _≤ _:=sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (wm j))
  have move:weightAv m q=weightAv m (fun i=>energy G (p i) (p i))/2:=weightAvHalf _ _
  refine ⟨p i,box i,mass i,?_⟩
  change q i≤ _
  rw[move]at mq;linarith

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem avgPair :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let weightAv {I:Type}[Fintype I](m f:I→ℚ):ℚ:=∑i,m i*f i;
  ∀ {K V:Type} [Fintype K] [Nonempty K] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (n r g:ℚ) (_hg:0<g) (_cg:(Fintype.card K:ℚ)=g) (_tot:(Fintype.card V:ℚ)=n) (P:K→V→ℚ) (T:K→ℚ) (_box:∀i x,0≤ P i x ∧ P i x≤1) (_ma:∀i,(∑x:V,P i x)=n/2) (_squares:∀x, (∑i:K,((P i x)^2+(1-P i x)^2))≤ g-2*r) (_hc:∀i,energy H (P i) (P i)/2+energy H (fun x=>1-P i x) (fun x=>1-P i x)/2≤ T i), halfPlan G n (((∑i:K,T i)/(2*g))+(1/2-r/g)*((G.edgeSet\H.edgeSet).ncard:ℚ)) := by
  intro energy halfPlan weightAv
  have ensemble : ∀ {I V:Type} [Fintype I] [Nonempty I] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (m:I→ℚ) (p:I→V→ℚ) {B θ n:ℚ} (_wm:∀i,0≤ m i) (_ws:(∑i,m i)=1) (_box:∀i x,0≤ p i x ∧ p i x≤1) (_mass:∀i,(∑x:V,p i x)=n/2) (_expose:∀x y,weightAv m (fun i=>p i x*p i y)≤θ) (_base:weightAv m (fun i=>energy H (p i) (p i)/2)≤ B), halfPlan G n (B+θ*((G.edgeSet\H.edgeSet).ncard:ℚ)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.ensemble
  intro K V _ _ _ _ G H _ _ n r g hg cg tot P T box ma squares hc
  let q:K⊕K→V→ℚ:=Sum.elim P (fun i x=>1-P i x)
  let m:K⊕K→ℚ:=fun _=>1/(2*g)
  have non:0≤1/(2*g):=by positivity
  have pair(f:K⊕K→ℚ):weightAv m f=(1/(2*g))*(∑i:K,(f (.inl i)+f (.inr i))):=by
    unfold weightAv;rw[Fintype.sum_sum_type];dsimp[m];rw[←mul_sum,←mul_sum,←mul_add,sum_add_distrib]
  have qs:∀i x,0≤ q i x ∧ q i x≤1:=by
    intro i x;rcases i with i|i
    · exact box i x
    · change 0≤1-P i x ∧ 1-P i x≤1;constructor<;>linarith only[(box i x).1,(box i x).2]
  have qm:∀i,(∑x:V,q i x)=n/2:=by
    intro i;rcases i with i|i
    · exact ma i
    · change (∑x:V,(1-P i x))=n/2;rw[sum_sub_distrib,ma];simp[tot];ring
  have wm:(∑i:K⊕K,m i)=1:=by
    dsimp[m];rw[Fintype.sum_sum_type];simp[cg];field_simp;ring
  apply ensemble G H m q (fun _=>non) wm qs qm
  · intro x y;rw[pair]
    have pw(i:K):2*(q (.inl i) x*q (.inl i) y+q (.inr i) x*q (.inr i) y)≤
       ((P i x)^2+(1-P i x)^2)+((P i y)^2+(1-P i y)^2):=by
      dsimp[q];nlinarith only[sq_nonneg (P i x-P i y)]
    have hs:=sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset K))=>pw i)
    have er:(∑i:K,(((P i x)^2+(1-P i x)^2)+((P i y)^2+(1-P i y)^2)))=(∑i:K,((P i x)^2+(1-P i x)^2))+(∑i:K,((P i y)^2+(1-P i y)^2)):=sum_add_distrib
    rw[←mul_sum,er]at hs
    have bound:(∑i:K,(q (.inl i) x*q (.inl i) y+q (.inr i) x*q (.inr i) y))≤ g-2*r:=by linarith only[hs,squares x,squares y]
    have div:=mul_le_mul_of_nonneg_left bound non
    apply div.trans_eq;field_simp <;> ring
  · rw[pair];have upper:=sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset K))=>hc i)
    apply (mul_le_mul_of_nonneg_left upper non).trans_eq;ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem integralCyclePlan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_p:halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50)), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro energy halfPlan
  intro V _ _ G _ p
  obtain ⟨f,box,mass,cost⟩:=p
  obtain ⟨S,sz,le⟩:=round_to G f ((Fintype.card V:ℚ)^2/50) (by positivity) box mass.ge
     (show energy G f f≤2*((Fintype.card V:ℚ)^2/50) by linarith)
  exact ⟨S,sz,by exact_mod_cast (show (50:ℚ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℚ)^2 by linarith)⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem balancedModelPlan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let av (k a b c:ℚ) := 2*k*a+(1-2*k)*((b+c)/2);
  let fiberWeight {V I:Type}[Fintype V][DecidableEq I](t:V→I)(i:I):ℚ:=
   (univ.filter (fun x=>t x=i)).card;
  ∀ {I V:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t:V→I) (N:I→I) (pol:I→I→ℚ) (g v:ℚ) (_pg:0<g) (_gi:(Fintype.card I:ℚ)=g) (_size:∀i,fiberWeight t i=v) (_nm:g*v=(Fintype.card V:ℚ)) (_hom:∀x y,H.Adj x y→t y=N (t x) ∨ t x=N (t y)) (_box:∀i j,0≤ pol i j ∧ pol i j≤1) (_mass:∀i,(∑j:I,pol i j)=g/2) (_squares:∀j,(∑i:I,((pol i j)^2+(1-pol i j)^2))=g-1/2) (_score:∀i,(∑j:I,(pol i j*pol i (N j)+(1-pol i j)*(1-pol i (N j))))=1), halfPlan G (Fintype.card V) (v^2/2+(1/2-1/(4*g))*((G.edgeSet\H.edgeSet).ncard:ℚ)) := by
  intro energy halfPlan av fiberWeight
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.mono_plan
  have fiberSum : ∀ {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (t:V→I) (f:I→ℚ), (∑x:V,f (t x))=∑i:I,fiberWeight t i*f i := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.fiberSum
  have weightedCycle : ∀ {V I:Type} [Fintype V] [Fintype I] [DecidableEq I] (H:SimpleGraph V) [DecidableRel H.Adj] (t:V→I) (next:I→I) (_hom:∀x y,H.Adj x y→t y=next (t x) ∨ t x=next (t y)) (f:I→ℚ) (_nf:∀i,0≤ f i), energy H (fun x=>f (t x)) (fun x=>f (t x))/2≤
     ∑i:I,(fiberWeight t i*f i)*(fiberWeight t (next i)*f (next i)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.weightedCycle
  have avgPair : ∀ {K V:Type} [Fintype K] [Nonempty K] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (n r g:ℚ) (_hg:0<g) (_cg:(Fintype.card K:ℚ)=g) (_tot:(Fintype.card V:ℚ)=n) (P:K→V→ℚ) (T:K→ℚ) (_box:∀i x,0≤ P i x ∧ P i x≤1) (_ma:∀i,(∑x:V,P i x)=n/2) (_squares:∀x, (∑i:K,((P i x)^2+(1-P i x)^2))≤ g-2*r) (_hc:∀i,energy H (P i) (P i)/2+energy H (fun x=>1-P i x) (fun x=>1-P i x)/2≤ T i), halfPlan G n (((∑i:K,T i)/(2*g))+(1/2-r/g)*((G.edgeSet\H.edgeSet).ncard:ℚ)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.avgPair
  intro I V _ _ _ _ _ G H _ _ t N pol g v pg gi size nm hom box mass squares score
  let P(i:I)(x:V):=pol i (t x)
  have ma(i:I):(∑x:V,P i x)=(Fintype.card V:ℚ)/2:=by
    change (∑x:V,pol i (t x))=_
    rw[fiberSum t (pol i)];simp_rw[size];rw[←mul_sum,mass,←nm];ring
  have sq(x:V):(∑i:I,((P i x)^2+(1-P i x)^2))≤ g-2*(1/4:ℚ):=by
    have h:=squares (t x);dsimp[P];linarith only[h]
  have hc(i:I):energy H (P i) (P i)/2+energy H (fun x=>1-P i x) (fun x=>1-P i x)/2≤ v^2:=by
    have a:=weightedCycle H t N hom (pol i) (fun j=>(box i j).1)
    have b:=weightedCycle H t N hom (fun j=>1-pol i j) (fun j=>sub_nonneg.mpr (box i j).2)
    apply (add_le_add a b).trans_eq;simp_rw[size];rw[←sum_add_distrib]
    calc _=∑j:I,v^2*(pol i j*pol i (N j)+(1-pol i j)*(1-pol i (N j))):=by
              apply sum_congr rfl;intro j _;ring
         _=v^2:=by rw[←mul_sum,score,mul_one]
  have av:=avgPair G H (Fintype.card V) (1/4) g pg gi rfl P (fun _=>v^2) (fun i x=>box i (t x)) ma sq hc
  apply mono_plan av;apply le_of_eq
  simp only[sum_const,card_univ,nsmul_eq_mul,gi];field_simp <;> ring

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem balancedCycle7 :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let fiberWeight {V I:Type}[Fintype V][DecidableEq I](t:V→I)(i:I):ℚ:=
   (univ.filter (fun x=>t x=i)).card;
  let plan7(i j:Fin 7):ℚ:=if j=i then 1/2 else if (j.val+7-i.val)%7%2=1 then 1 else 0;
  ∀ {V:Type} [Fintype V] (G H:SimpleGraph V) (t:H→g SimpleGraph.cycleGraph 7) (_balance:∀i:Fin 7,7*(univ.filter (fun x:V=>t x=i)).card=Fintype.card V) (_price:2275*(G.edgeSet\H.edgeSet).ncard≤48*(Fintype.card V)^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro energy halfPlan fiberWeight plan7
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.mono_plan
  have integralCyclePlan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_p:halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50)), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.integralCyclePlan
  have balancedModelPlan : ∀ {I V:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t:V→I) (N:I→I) (pol:I→I→ℚ) (g v:ℚ) (_pg:0<g) (_gi:(Fintype.card I:ℚ)=g) (_size:∀i,fiberWeight t i=v) (_nm:g*v=(Fintype.card V:ℚ)) (_hom:∀x y,H.Adj x y→t y=N (t x) ∨ t x=N (t y)) (_box:∀i j,0≤ pol i j ∧ pol i j≤1) (_mass:∀i,(∑j:I,pol i j)=g/2) (_squares:∀j,(∑i:I,((pol i j)^2+(1-pol i j)^2))=g-1/2) (_score:∀i,(∑j:I,(pol i j*pol i (N j)+(1-pol i j)*(1-pol i (N j))))=1), halfPlan G (Fintype.card V) (v^2/2+(1/2-1/(4*g))*((G.edgeSet\H.edgeSet).ncard:ℚ)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.balancedModelPlan
  intro V _ G H t balance price
  classical
  let n:ℚ:=Fintype.card V
  let v:=n/7
  have wv(i:Fin 7):fiberWeight (fun x=>t x) i=v:=by
    have h:7*fiberWeight (fun x=>t x) i=n:=by dsimp only[fiberWeight,n];exact_mod_cast balance i
    dsimp[v];linarith only[h]
  have h:∀x y:Fin 7,(SimpleGraph.cycleGraph 7).Adj x y→y=x+1 ∨ x=y+1:=by decide
  have bp:=balancedModelPlan G H (fun x=>t x) (fun x=>x+1) plan7 7 v (by norm_num) (by norm_num) wv (by dsimp[v,n];ring) (fun x y e=>h _ _ (t.map_rel e)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply integralCyclePlan G;apply mono_plan bp
  have bud:2275*((G.edgeSet\H.edgeSet).ncard:ℚ)≤48*n^2:=by dsimp only[n];exact_mod_cast price
  change _≤ n^2/50;dsimp[v];linarith only[bud]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem balancedCycle9 :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let fiberWeight {V I:Type}[Fintype V][DecidableEq I](t:V→I)(i:I):ℚ:=
   (univ.filter (fun x=>t x=i)).card;
  let plan9(i j:Fin 9):ℚ:=if j=i then 1/2 else if (j.val+9-i.val)%9%2=1 then 1 else 0;
  ∀ {V:Type} [Fintype V] (G H:SimpleGraph V) (t:H→g SimpleGraph.cycleGraph 9) (_balance:∀i:Fin 9,9*(univ.filter (fun x:V=>t x=i)).card=Fintype.card V) (_price:3825*(G.edgeSet\H.edgeSet).ncard≤112*(Fintype.card V)^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro energy halfPlan fiberWeight plan9
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.mono_plan
  have integralCyclePlan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_p:halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50)), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.integralCyclePlan
  have balancedModelPlan : ∀ {I V:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t:V→I) (N:I→I) (pol:I→I→ℚ) (g v:ℚ) (_pg:0<g) (_gi:(Fintype.card I:ℚ)=g) (_size:∀i,fiberWeight t i=v) (_nm:g*v=(Fintype.card V:ℚ)) (_hom:∀x y,H.Adj x y→t y=N (t x) ∨ t x=N (t y)) (_box:∀i j,0≤ pol i j ∧ pol i j≤1) (_mass:∀i,(∑j:I,pol i j)=g/2) (_squares:∀j,(∑i:I,((pol i j)^2+(1-pol i j)^2))=g-1/2) (_score:∀i,(∑j:I,(pol i j*pol i (N j)+(1-pol i j)*(1-pol i (N j))))=1), halfPlan G (Fintype.card V) (v^2/2+(1/2-1/(4*g))*((G.edgeSet\H.edgeSet).ncard:ℚ)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.balancedModelPlan
  intro V _ G H t balance price
  classical
  let n:ℚ:=Fintype.card V
  let v:=n/9
  have wv(i:Fin 9):fiberWeight (fun x=>t x) i=v:=by
    have h:9*fiberWeight (fun x=>t x) i=n:=by dsimp only[fiberWeight,n];exact_mod_cast balance i
    dsimp[v];linarith only[h]
  have h:∀x y:Fin 9,(SimpleGraph.cycleGraph 9).Adj x y→y=x+1 ∨ x=y+1:=by decide
  have bp:=balancedModelPlan G H (fun x=>t x) (fun x=>x+1) plan9 9 v (by norm_num) (by norm_num) wv (by dsimp[v,n];ring) (fun x y e=>h _ _ (t.map_rel e)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply integralCyclePlan G;apply mono_plan bp
  have bud:3825*((G.edgeSet\H.edgeSet).ncard:ℚ)≤112*n^2:=by dsimp only[n];exact_mod_cast price
  change _≤ n^2/50;dsimp[v];linarith only[bud]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem balancedCycle11 :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let fiberWeight {V I:Type}[Fintype V][DecidableEq I](t:V→I)(i:I):ℚ:=
   (univ.filter (fun x=>t x=i)).card;
  let plan11(i j:Fin 11):ℚ:=if j=i then 1/2 else if (j.val+11-i.val)%11%2=1 then 1 else 0;
  ∀ {V:Type} [Fintype V] (G H:SimpleGraph V) (t:H→g SimpleGraph.cycleGraph 11) (_balance:∀i:Fin 11,11*(univ.filter (fun x:V=>t x=i)).card=Fintype.card V) (_price:1925*(G.edgeSet\H.edgeSet).ncard≤64*(Fintype.card V)^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro energy halfPlan fiberWeight plan11
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.mono_plan
  have integralCyclePlan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_p:halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50)), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.integralCyclePlan
  have balancedModelPlan : ∀ {I V:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t:V→I) (N:I→I) (pol:I→I→ℚ) (g v:ℚ) (_pg:0<g) (_gi:(Fintype.card I:ℚ)=g) (_size:∀i,fiberWeight t i=v) (_nm:g*v=(Fintype.card V:ℚ)) (_hom:∀x y,H.Adj x y→t y=N (t x) ∨ t x=N (t y)) (_box:∀i j,0≤ pol i j ∧ pol i j≤1) (_mass:∀i,(∑j:I,pol i j)=g/2) (_squares:∀j,(∑i:I,((pol i j)^2+(1-pol i j)^2))=g-1/2) (_score:∀i,(∑j:I,(pol i j*pol i (N j)+(1-pol i j)*(1-pol i (N j))))=1), halfPlan G (Fintype.card V) (v^2/2+(1/2-1/(4*g))*((G.edgeSet\H.edgeSet).ncard:ℚ)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.balancedModelPlan
  intro V _ G H t balance price
  classical
  let n:ℚ:=Fintype.card V
  let v:=n/11
  have wv(i:Fin 11):fiberWeight (fun x=>t x) i=v:=by
    have h:11*fiberWeight (fun x=>t x) i=n:=by dsimp only[fiberWeight,n];exact_mod_cast balance i
    dsimp[v];linarith only[h]
  have h:∀x y:Fin 11,(SimpleGraph.cycleGraph 11).Adj x y→y=x+1 ∨ x=y+1:=by decide
  have bp:=balancedModelPlan G H (fun x=>t x) (fun x=>x+1) plan11 11 v (by norm_num) (by norm_num) wv (by dsimp[v,n];ring) (fun x y e=>h _ _ (t.map_rel e)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply integralCyclePlan G;apply mono_plan bp
  have bud:1925*((G.edgeSet\H.edgeSet).ncard:ℚ)≤64*n^2:=by dsimp only[n];exact_mod_cast price
  change _≤ n^2/50;dsimp[v];linarith only[bud]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem balancedCycle13 :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let fiberWeight {V I:Type}[Fintype V][DecidableEq I](t:V→I)(i:I):ℚ:=
   (univ.filter (fun x=>t x=i)).card;
  let plan13(i j:Fin 13):ℚ:=if j=i then 1/2 else if (j.val+13-i.val)%13%2=1 then 1 else 0;
  ∀ {V:Type} [Fintype V] (G H:SimpleGraph V) (t:H→g SimpleGraph.cycleGraph 13) (_balance:∀i:Fin 13,13*(univ.filter (fun x:V=>t x=i)).card=Fintype.card V) (_price:8125*(G.edgeSet\H.edgeSet).ncard≤288*(Fintype.card V)^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro energy halfPlan fiberWeight plan13
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.mono_plan
  have integralCyclePlan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_p:halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50)), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.integralCyclePlan
  have balancedModelPlan : ∀ {I V:Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (t:V→I) (N:I→I) (pol:I→I→ℚ) (g v:ℚ) (_pg:0<g) (_gi:(Fintype.card I:ℚ)=g) (_size:∀i,fiberWeight t i=v) (_nm:g*v=(Fintype.card V:ℚ)) (_hom:∀x y,H.Adj x y→t y=N (t x) ∨ t x=N (t y)) (_box:∀i j,0≤ pol i j ∧ pol i j≤1) (_mass:∀i,(∑j:I,pol i j)=g/2) (_squares:∀j,(∑i:I,((pol i j)^2+(1-pol i j)^2))=g-1/2) (_score:∀i,(∑j:I,(pol i j*pol i (N j)+(1-pol i j)*(1-pol i (N j))))=1), halfPlan G (Fintype.card V) (v^2/2+(1/2-1/(4*g))*((G.edgeSet\H.edgeSet).ncard:ℚ)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1.balancedModelPlan
  intro V _ G H t balance price
  classical
  let n:ℚ:=Fintype.card V
  let v:=n/13
  have wv(i:Fin 13):fiberWeight (fun x=>t x) i=v:=by
    have h:13*fiberWeight (fun x=>t x) i=n:=by dsimp only[fiberWeight,n];exact_mod_cast balance i
    dsimp[v];linarith only[h]
  have h:∀x y:Fin 13,(SimpleGraph.cycleGraph 13).Adj x y→y=x+1 ∨ x=y+1:=by decide
  have bp:=balancedModelPlan G H (fun x=>t x) (fun x=>x+1) plan13 13 v (by norm_num) (by norm_num) wv (by dsimp[v,n];ring) (fun x y e=>h _ _ (t.map_rel e)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  apply integralCyclePlan G;apply mono_plan bp
  have bud:8125*((G.edgeSet\H.edgeSet).ncard:ℚ)≤288*n^2:=by dsimp only[n];exact_mod_cast price
  change _≤ n^2/50;dsimp[v];linarith only[bud]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    (¬∃(m:ℕ)(H:SimpleGraph V)(d:DecidableRel H.Adj),2≤ m ∧ H.CliqueFree 3 ∧ Nonempty (SimpleGraph.cycleGraph (2*m+1) ↪g H) ∧
 (∀v:V,∀w:H.Walk v v,Odd w.length → 2*m+1≤ w.length) ∧
 {i|(@SimpleGraph.isHermitian_adjMatrix V ℝ H d _ _).eigenvalues i<0}.ncard ≤ {i|((SimpleGraph.cycleGraph (2*m+1)).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ∧
 50*(2*(2*m+1)^2)*(G.edgeSet\H.edgeSet).ncard+50*(Fintype.card V)^2 ≤ (2*(2*m+1)^2)*(Fintype.card V)^2) →
    (∃(g:ℕ)(H:SimpleGraph V),(g=7 ∨ g=9 ∨ g=11 ∨ g=13) ∧ ∃t:H→g SimpleGraph.cycleGraph g,¬ (∀i:Fin g,g*(univ.filter (fun x:V=>t x=i)).card=Fintype.card V) ∧ 25*g*(2*g-1)*(G.edgeSet\H.edgeSet).ncard≤2*(g^2-25)*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    (¬∃(m:ℕ)(H:SimpleGraph V)(d:DecidableRel H.Adj),2≤ m ∧ H.CliqueFree 3 ∧ Nonempty (SimpleGraph.cycleGraph (2*m+1) ↪g H) ∧
 (∀v:V,∀w:H.Walk v v,Odd w.length → 2*m+1≤ w.length) ∧
 {i|(@SimpleGraph.isHermitian_adjMatrix V ℝ H d _ _).eigenvalues i<0}.ncard ≤ {i|((SimpleGraph.cycleGraph (2*m+1)).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ∧
 50*(2*(2*m+1)^2)*(G.edgeSet\H.edgeSet).ncard+50*(Fintype.card V)^2 ≤ (2*(2*m+1)^2)*(Fintype.card V)^2) →
    ¬ (∃(g:ℕ)(H:SimpleGraph V),(g=7 ∨ g=9 ∨ g=11 ∨ g=13) ∧ Nonempty (H→g SimpleGraph.cycleGraph g) ∧ 25*g*(2*g-1)*(G.edgeSet\H.edgeSet).ncard≤2*(g^2-25)*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1.H2 :=by
 intro unbalanced outside V _ _ G tri lo hi localCost pentFar density oldFar satFar
 classical
 by_cases near:(∃(g:ℕ)(H:SimpleGraph V),(g=7 ∨ g=9 ∨ g=11 ∨ g=13) ∧ Nonempty (H→g SimpleGraph.cycleGraph g) ∧ 25*g*(2*g-1)*(G.edgeSet\H.edgeSet).ncard≤2*(g^2-25)*(Fintype.card V)^2)
 · obtain ⟨g,H,cut,⟨t⟩,price⟩:=near
   by_cases eq:(∀i:Fin g,g*(univ.filter (fun x:V=>t x=i)).card=Fintype.card V)
   · have actual:∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
       rcases cut with rfl|rfl|rfl|rfl
       · apply balancedCycle7 G H t eq
         norm_num at price ⊢
         omega
       · apply balancedCycle9 G H t eq
         norm_num at price ⊢
         omega
       · apply balancedCycle11 G H t eq
         norm_num at price ⊢
         omega
       · apply balancedCycle13 G H t eq
         norm_num at price ⊢
         omega
     obtain ⟨S,sz,bd⟩:=actual
     exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,sz];omega,bd⟩
   · exact unbalanced V G tri lo hi localCost pentFar density oldFar satFar ⟨g,H,cut,t,eq,price⟩
 · exact outside V G tri lo hi localCost pentFar density oldFar satFar near
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R1_H2_R1
