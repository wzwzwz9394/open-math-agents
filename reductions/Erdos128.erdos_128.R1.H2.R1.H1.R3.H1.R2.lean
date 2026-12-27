import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
/-!
# Degree variance, partial vertex coverage and sparse halves

For a finite triangle-free graph with normalized average degree d, one can delete
fractional mass k, 0 ≤ k ≤ min(d,1/2), covering edge mass at least
kd − (dk/(1−k))²/16. One class of witnesses thins an independent neighborhood;
the other keeps it and fills the remaining deletion budget from its complement.
Degree variance proves at least one succeeds. The exact finite weighted plan
rounds without loss to the target integral half.

In particular, every triangle-free G with bipartite-deletion cost at most
299n²/10000 satisfies the sparse-halves conjecture, with no constraint on
degrees, independent sets, or the coloring within either shore. The two sets
suffice even if they overlap, provided their sizes add to n. A second application
only requires a sufficiently sparse induced triangle-free reservoir, even for
an arbitrary ambient graph; see reservoirAny and reservoir1663 below. There
are two residual cases, neither claimed solved.

The sparse-seed ingredient extends the independent-set argument of Razborov
(arXiv:2104.09406, Theorem 3.6). Credits: @ashnewmanjones's merged R1
induced-edge count and @bigdegenenergy's lossless finite rounding (#260573)
in @damred's merged ancestor. The variance and two-shore estimates are
independently derived here; no priority or full prize claim.
-/
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2
open Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
    (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
  simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_mark :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := by
  intro mark
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.sum_guard
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  exact @sum_mark

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem symmetric :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := by
  intro energy
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  exact @symmetric

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem linR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := by
  intro energy
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  exact @linR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem quadratic :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.linR
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  exact @quadratic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem count :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := by
  intro mark energy
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.sum_guard
  have count {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
      energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) :=by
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
  exact @count

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem no_edges :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.count
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  exact @no_edges

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sum_extend :
  let extend {V:Type} [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ)(x:V):ℚ:=if h:x∈C then f ⟨x,h⟩ else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (C:Finset V) (f:(↥C)→ℚ), (∑x:V,extend C f x)=∑x:↥C,f x := by
  intro extend
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.sum_guard
  have sum_extend {V:Type} [Fintype V] [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ): (∑x:V,extend C f x)=∑x:↥C,f x:=by
    calc _ = ∑x:V,if x∈C then extend C f x else 0:=by
            apply sum_congr rfl;intro x _;by_cases hx:x∈C <;> simp[extend,hx]
         _ = ∑x∈C,extend C f x:=sum_guard C _
         _ = ∑x:↥C,f x:=by rw[←sum_coe_sort C (extend C f)];simp[extend]
  exact @sum_extend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem energy_extend :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let extend {V:Type} [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ)(x:V):ℚ:=if h:x∈C then f ⟨x,h⟩ else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:Finset V) (f g:(↥C)→ℚ), energy G (extend C f) (extend C g)=energy (G.induce (C:Set V)) f g := by
  intro energy extend
  have sum_extend : ∀ {V:Type} [Fintype V] [DecidableEq V] (C:Finset V) (f:(↥C)→ℚ), (∑x:V,extend C f x)=∑x:↥C,f x := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.sum_extend
  have energy_extend {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](C:Finset V)(f g:(↥C)→ℚ):
      energy G (extend C f) (extend C g)=energy (G.induce (C:Set V)) f g:=by
    have inner (x:↥C):
      (∑y:V,if G.Adj x.val y then f x*extend C g y else 0)=
      ∑y:↥C,if (G.induce (C:Set V)).Adj x y then f x*g y else 0:=by
      let h:(↥C)→ℚ:=fun y=>if (G.induce (C:Set V)).Adj x y then f x*g y else 0
      rw[←sum_extend C h]
      apply sum_congr rfl;intro y _
      by_cases yc:y∈C <;> by_cases adj:G.Adj x.val y <;> simp[extend,h,yc,adj]
    unfold energy
    let row:(↥C)→ℚ:=fun x=>∑y:↥C,if (G.induce (C:Set V)).Adj x y then f x*g y else 0
    change _ = ∑x:↥C, row x
    rw[←sum_extend C row]
    apply sum_congr rfl;intro x _
    by_cases xc:x∈C
    · rw[show extend C f x=f ⟨x,xc⟩ by simp[extend,xc],show extend C row x=row ⟨x,xc⟩ by simp[extend,xc]]
      exact inner ⟨x,xc⟩
    · simp[extend,xc]
  exact @energy_extend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem scaleR :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := by
  intro energy
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  exact @scaleR

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mixCost :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := by
  intro energy
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.symmetric
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.linR
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.scaleR
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  exact @mixCost

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mono_plan :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := by
  intro energy halfPlan
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  exact @mono_plan

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem totalEnergy :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.count
  have totalEnergy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
      energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
    have wu : (fun (_:V)=>(1:ℚ))=mark (univ:Finset V) := by funext x;simp [mark]
    rw[wu,count]
    have z : (∑ x : V, #(univ.filter (G.Adj x))) = 2 * G.edgeSet.ncard := by
      simp_rw [←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
      rw[←G.coe_edgeFinset,Set.ncard_coe_finset];exact G.sum_degrees_eq_twice_card_edges
    exact_mod_cast z
  exact @totalEnergy

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem partCount :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.count
  have partCount {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←OMA.R_Erdos128_erdos_128_R1.two_mul_induce];push_cast;rfl
  exact @partCount

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highIndependent {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (B:Finset V){u v:V}(hu:B.card<2*(B.filter (G.Adj u)).card)(hv:B.card<2*(B.filter (G.Adj v)).card):¬G.Adj u v:=by
 intro uv
 have dis:Disjoint (B.filter (G.Adj u)) (B.filter (G.Adj v)):=by
   apply Finset.disjoint_left.mpr
   intro w hwu hwv
   exact tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,(mem_filter.mp hwu).2,(mem_filter.mp hwv).2⟩)
 have size:=card_le_card (union_subset (filter_subset (G.Adj u) B) (filter_subset (G.Adj v) B))
 rw[card_union_of_disjoint dis]at size;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem twoShoreExact :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.sum_mark
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.mixCost
  have twoShoreExact {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost];apply le_of_eq;ring
  exact @twoShoreExact

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowTraffic :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.count
  have lowTraffic {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](L B:Finset V)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card):
   2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card:=by
   rw[count];exact_mod_cast (show 2*(∑x∈L,(B.filter (G.Adj x)).card)≤ L.card*B.card by
     rw[mul_sum]
     calc _ ≤ ∑_x∈L,B.card:=Finset.sum_le_sum low
          _ = _:=by simp)
  exact @lowTraffic

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markPairCap :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.count
  have markPairCap {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V):
   energy G (mark S) (mark T)≤(S.card:ℚ)*T.card:=by
   rw[count]
   have h:(∑x∈S,(T.filter (G.Adj x)).card)≤ S.card*T.card:=by
     calc _ ≤ ∑_x∈S,T.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
          _ = _:=by simp
   exact_mod_cast h
  exact @markPairCap

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem markJoin :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := by
  intro mark
  have markJoin {V:Type}[DecidableEq V](E B:Finset V)(d:Disjoint E B):
   mark (E∪B) = fun v=>mark E v+1*mark B v:=by
   funext v
   by_cases e:v∈E
   · have b:v∉B:=fun b=>Finset.disjoint_left.mp d e b
     simp[mark,e,b]
   · by_cases b:v∈B <;> simp[mark,e,b]
  exact @markJoin

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem sharpNeighborFill :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := by
  intro mark energy halfPlan
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.linR
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.quadratic
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.no_edges
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.mono_plan
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.partCount
  have twoShoreExact : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B:Finset V) (_disj:Disjoint A B) (u v:ℚ) (_u0:0≤ u) (_u1:u≤1) (_v0:0≤ v) (_v1:v≤1) (_mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (u^2*(energy G (mark A) (mark A)/2)+u*v*energy G (mark A) (mark B)+v^2*(energy G (mark B) (mark B)/2)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.twoShoreExact
  have lowTraffic : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card), 2*energy G (mark L) (mark B)≤(L.card:ℚ)*B.card := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.lowTraffic
  have markPairCap : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T)≤(S.card:ℚ)*T.card := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.markPairCap
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.markJoin
  have sharpNeighborFill {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B E:Finset V)(dj:Disjoint L B)(sub:E⊆L)(ind:∀u∈E,∀v∈E,¬G.Adj u v)
   (low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card)(g:ℚ)(g0:0≤ g)(lg:g<L.card)
   (save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B))(mass:g+B.card=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)):=by
   let e:ℚ:=E.card;let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have z:=no_edges G E E ind
   have EB:Disjoint E B:=Disjoint.mono_left sub dj
   have cl:2*energy G (mark E) (mark B)≤ e*b:=lowTraffic G E B (fun w h=>low w (sub h))
   by_cases enough:g≤ e
   · by_cases ez:e=0
     · have gz:g=0:=by linarith only[enough,ez,g0]
       have p:=twoShoreExact G E B EB 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only[gz,mass])
       rw[partCount G B]at p
       apply mono_plan p;rw[gz];ring_nf;rfl
     have ep:0<e:=lt_of_le_of_ne (by dsimp[e];positivity) (Ne.symm ez)
     let u:=g/e
     have u0:0≤ u:=div_nonneg g0 ep.le
     have ue:u*e=g:=div_mul_cancel₀ _ ez
     have p:=twoShoreExact G E B EB u 1 u0 ((div_le_one ep).2 enough) (by norm_num) (by norm_num) (by change u*e+1*b=_;linarith only[ue,mass])
     rw[z,partCount G B]at p
     apply mono_plan p
     change _ ≤ y+g*(b/2)
     change _ ≤ e*b at cl
     have bound:=mul_le_mul_of_nonneg_left cl u0
     rw[←ue];dsimp[y];nlinarith only[bound]
   · let F:=L\E;let f:ℚ:=F.card
     have length:F.card+E.card=L.card:=by dsimp[F];exact card_sdiff_add_card_eq_card sub
     have len:f+e=(L.card:ℚ):=by dsimp[f,e];exact_mod_cast length
     have ep:e<g:=lt_of_not_ge enough
     have fp:0<f:=by linarith only[len,ep,lg]
     let u:=(g-e)/f
     have u0:0≤ u:=div_nonneg (sub_nonneg.mpr ep.le) fp.le
     have u1:u≤1:=(div_le_one fp).2 (by linarith only[lg,len])
     have uf:u*f=g-e:=div_mul_cancel₀ _ fp.ne'
     have Fs:F⊆L:=sdiff_subset
     have fE:Disjoint F E:=Finset.disjoint_left.mpr (fun _ hx he=>(mem_sdiff.mp hx).2 he)
     have fB:Disjoint F B:=Disjoint.mono_left Fs dj
     have fU:Disjoint F (E∪B):=Finset.disjoint_union_right.mpr ⟨fE,fB⟩
     have qu:(↑((E∪B).card):ℚ)=e+b:=by rw[card_union_of_disjoint EB];dsimp[e,b];push_cast;rfl
     have p:=twoShoreExact G F (E∪B) fU u 1 u0 u1 (by norm_num) (by norm_num) (by change u*f+1*_=_;rw[qu];linarith only[mass,uf])
     rw[markJoin E B EB,quadratic,linR,z,partCount G B]at p
     have FF:energy G (mark F) (mark F)≤ f*f:=markPairCap G F F
     have FE:energy G (mark F) (mark E)≤ f*e:=markPairCap G F E
     have FB:2*energy G (mark F) (mark B)≤ f*b:=lowTraffic G F B (fun w h=>low w (Fs h))
     have ff:=mul_le_mul_of_nonneg_left FF (sq_nonneg u);have fe:=mul_le_mul_of_nonneg_left FE u0;have fb:=mul_le_mul_of_nonneg_left FB u0
     have ge:g=u*f+e:=by linarith only[uf]
     change g*(g-e)≤ e*(b/2)-energy G (mark E) (mark B) at save
     apply mono_plan p
     change _≤ y+g*(b/2)
     rw[ge]at save ⊢
     dsimp[y];nlinarith only[ff,fe,fb,save,sq_nonneg (u*f)]
  exact @sharpNeighborFill

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem insertInduced :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (B:Finset V) (v:V) (_out:v∉B), ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card := by
  intro mark energy
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.quadratic
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.count
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.partCount
  have markJoin : ∀ {V:Type} [DecidableEq V] (E B:Finset V) (_d:Disjoint E B), mark (E∪B) = fun v=>mark E v+1*mark B v := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.markJoin
  have insertInduced {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (B:Finset V)(v:V)(out:v∉B):
   ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=(G.induce (B:Set V)).edgeSet.ncard+(B.filter (G.Adj v)).card:=by
   have form:insert v B=({v}:Finset V)∪B:=by simp
   have dj:Disjoint ({v}:Finset V) B:=by simpa using out
   have z:energy G (mark {v}) (mark {v})=0:=no_edges G _ _ (by intro x hx y hy;simp_all)
   have c:energy G (mark {v}) (mark B)=((B.filter (G.Adj v)).card:ℚ):=by simp[count]
   have h:=partCount G (insert v B)
   have u:mark (insert v B)=fun x=>mark {v} x+1*mark B x:=by rw[form,markJoin _ _ dj]
   rw[u,quadratic,z,c,partCount G B]at h
   change ((G.induce ((insert v B:Finset V):Set V)).edgeSet.ncard:ℚ)=_
   linarith only[h]
  exact @insertInduced

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem growSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (S:Finset V)(k:ℕ)(start:S.card≤ k)(g:ℚ):
 ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
 ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
 (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)):=by
 classical
 let P(T:Finset V):Prop:=S⊆T ∧ T.card≤ k ∧
   ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((T.card:ℚ)-S.card)
 let F:Finset (Finset V):=univ.filter P
 have non:F.Nonempty:=by refine ⟨S,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simpa [P] using start
 obtain ⟨B,hB,best⟩:=exists_max_image F (fun T=>T.card) non
 obtain ⟨ss,sz,cost⟩:= (show P B from (mem_filter.mp hB).2)
 refine ⟨B,ss,sz,cost,?_⟩
 by_cases full:B.card=k
 · exact Or.inl full
 · right;intro w out;by_contra! h
   have newSize:(insert w B).card=B.card+1:=card_insert_of_notMem out
   have nq:((insert w B).card:ℚ)=(B.card:ℚ)+1:=by exact_mod_cast newSize
   have inc:=insertInduced G B w out
   have ins:P (insert w B):=by
     refine ⟨ss.trans (subset_insert _ _),by omega,?_⟩
     rw[nq];linarith only[cost,h,inc]
   have large:=best (insert w B) (mem_filter.mpr ⟨mem_univ _,ins⟩)
   change (insert w B).card≤ B.card at large;omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem swapNeighborWeights {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (L B:Finset V)(f:V→ℚ):
 (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w:=by
 simp_rw[sum_filter];rw[sum_comm];apply sum_congr rfl;intro w _
 calc (∑ v∈B, if G.Adj v w then f w else 0)=∑v∈B, if G.Adj w v then f w else 0:=by
        apply sum_congr rfl;intro v _;by_cases e:G.Adj v w
        · simp[e,e.symm]
        · have e2:¬ G.Adj w v:=fun h=>e h.symm
          simp[e,e2]
      _= _:=by rw[←sum_filter];simp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem gainWitness :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.count
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.swapNeighborWeights
  have gainWitness {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (L B:Finset V)(g:ℚ)(g0:0≤ g)(many:2*g≤ L.card)(bp:B.Nonempty)
   (upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card)(lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)):
   ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B):=by
   let d(w:V):ℚ:=(B.filter (G.Adj w)).card
   let E(v:V):=L.filter (G.Adj v)
   let b:ℚ:=B.card;let l:ℚ:=L.card
   have b0:0≤ b:=by dsimp[b];positivity
   have recover(v:V):∑w∈E v,(b/2-d w)=(E v).card*(b/2)-energy G (mark (E v)) (mark B):=by
     rw[sum_sub_distrib,count,Nat.cast_sum];simp[d]
   have sumE:(∑v∈B,((E v).card:ℚ))=∑w∈L,d w:=by
     simpa [E,d] using swapNeighborWeights G L B (fun _=>1)
   have total:(∑v∈B,∑w∈E v,(b/2-d w))=∑w∈L,d w*(b/2-d w):=swapNeighborWeights G L B _
   have lo:g*(l*(b/2)-∑w∈L,d w)≤∑w∈L,d w*(b/2-d w):=by
     have h:=sum_le_sum (s:=L) (fun w hw=>mul_le_mul_of_nonneg_right (lower w hw) (show 0≤ b/2-d w by
       have hh:2*d w≤ b:=by dsimp[b,d];exact_mod_cast upper w hw
       linarith only[hh]))
     rw[←mul_sum,sum_sub_distrib]at h;simpa [l]using h
   have left:(∑v∈B,g*(g-(E v).card))=b*g^2-g*(∑w∈L,d w):=by
     rw[←mul_sum,sum_sub_distrib,sumE];simp only[sum_const,nsmul_eq_mul];dsimp[b];ring
   by_contra! h
   have ht:=sum_lt_sum_of_nonempty bp (fun v hv=>show (∑w∈E v,(b/2-d w))<g*(g-(E v).card) by
     rw[recover];exact lt_of_not_ge (h v hv))
   rw[total,left]at ht
   have mn:=mul_le_mul_of_nonneg_right many (mul_nonneg g0 b0)
   change 2*g*(g*b)≤ l*(g*b) at mn
   linarith only[lo,ht,mn]
  exact @gainWitness

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem seedExtend :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
    (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := by
  intro mark energy halfPlan
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.mono_plan
  have highIndependent : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (B:Finset V) {u v:V} (_hu:B.card<2*(B.filter (G.Adj u)).card) (_hv:B.card<2*(B.filter (G.Adj v)).card), ¬G.Adj u v := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.highIndependent
  have sharpNeighborFill : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B E:Finset V) (_dj:Disjoint L B) (_sub:E⊆L) (_ind:∀u∈E,∀v∈E,¬G.Adj u v) (_low:∀x∈L,2*(B.filter (G.Adj x)).card≤ B.card) (g:ℚ) (_g0:0≤ g) (_lg:g<L.card) (_save:g*(g-E.card)≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B)) (_mass:g+B.card=(Fintype.card V:ℚ)/2), halfPlan G (Fintype.card V) (((G.induce (B:Set V)).edgeSet.ncard:ℚ)+g*(B.card/2)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.sharpNeighborFill
  have growSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (k:ℕ) (_start:S.card≤ k) (g:ℚ), ∃B:Finset V,S⊆B ∧ B.card≤ k ∧
     ((G.induce (B:Set V)).edgeSet.ncard:ℚ)≤(G.induce (S:Set V)).edgeSet.ncard+g*((B.card:ℚ)-S.card) ∧
     (B.card=k ∨ ∀w∉B,g<((B.filter (G.Adj w)).card:ℚ)) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.growSeed
  have gainWitness : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (g:ℚ) (_g0:0≤ g) (_many:2*g≤ L.card) (_bp:B.Nonempty) (_upper:∀w∈L,2*(B.filter (G.Adj w)).card≤ B.card) (_lower:∀w∈L,g≤((B.filter (G.Adj w)).card:ℚ)), ∃v∈B,let E:=L.filter (G.Adj v);g*(g-(E.card:ℚ))≤(E.card:ℚ)*(B.card/2)-energy G (mark E) (mark B) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.gainWitness
  have seedExtend {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(low:3*Fintype.card V≤8*S.card)(small:S.card≤ Fintype.card V/2)
   (maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
      (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2:=by
   classical
   let n:ℚ:=Fintype.card V;let s:ℚ:=S.card;let r:=n/2-s
   let y0:ℚ:=(G.induce (S:Set V)).edgeSet.ncard
   have sn0:0≤ s:=by dsimp[s];positivity
   have smallN:2*S.card≤ Fintype.card V:=by omega
   have sn:2*s≤ n:=by dsimp only[s,n];exact_mod_cast smallN
   have lower:3*n≤8*s:=by dsimp only[s,n];exact_mod_cast low
   have r0:0≤ r:=by dsimp[r];linarith only[sn]
   obtain ⟨B,sub,sz,cost,stop⟩:=growSeed G S (Fintype.card V/2) small r
   let b:ℚ:=B.card;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard;let g:=n/2-b
   have bs:s≤ b:=by dsimp[s,b];exact_mod_cast card_le_card sub
   have szN:2*B.card≤ Fintype.card V:=by omega
   have bn:2*b≤ n:=by dsimp[b,n];exact_mod_cast szN
   have g0:0≤ g:=by dsimp[g];linarith only[bn]
   have gr:g≤ r:=by dsimp[g,r];linarith only[bs]
   change y≤ y0+r*(b-s) at cost
   by_cases full:B.card=Fintype.card V/2
   · refine ⟨B,full,?_⟩
     have m:=mul_nonneg r0 (show 0≤ s/2-(b-s) by linarith only[bn,lower,sn0])
     change y≤ y0+s*r/2;linarith only[cost,m]
   have stable:=stop.resolve_left full
   have gpN:2*B.card<Fintype.card V:=by omega
   have gp:0<g:=by
     have h:2*b<n:=by dsimp only[b,n];exact_mod_cast gpN
     dsimp[g];linarith only[h]
   let A:=Bᶜ
   let L:=A.filter (fun w=>2*(B.filter (G.Adj w)).card≤ B.card)
   let J:=A\L
   have cardA:A.card+B.card=Fintype.card V:=card_compl_add_card B
   have cardJ:J.card+L.card=A.card:=card_sdiff_add_card_eq_card (filter_subset _ A)
   have indJ:∀u∈J,∀v∈J,¬G.Adj u v:=by
     intro u hu v hv
     have huA: u∈A :=(mem_sdiff.mp hu).1;have hvA:v∈A:=(mem_sdiff.mp hv).1
     have huL:u∉L:=(mem_sdiff.mp hu).2;have hvL:v∉L:=(mem_sdiff.mp hv).2
     apply highIndependent G tri B
     · exact lt_of_not_ge (fun h=>huL (mem_filter.mpr ⟨huA,h⟩))
     · exact lt_of_not_ge (fun h=>hvL (mem_filter.mpr ⟨hvA,h⟩))
   have cap:=maximum J indJ
   have manyN:Fintype.card V≤2*B.card+L.card:=by have h:=card_le_card sub;omega
   have many:2*g≤ L.card:=by
     have h:n≤2*b+L.card:=by dsimp only[n,b];exact_mod_cast manyN
     dsimp[g];linarith only[h]
   have lowL(w:V)(hw:w∈L):2*(B.filter (G.Adj w)).card≤ B.card:=(mem_filter.mp hw).2
   have lowerL(w:V)(hw:w∈L):g≤((B.filter (G.Adj w)).card:ℚ):=by
     have ha:w∈A:=(mem_filter.mp hw).1
     have hn:w∉B:=mem_compl.mp ha
     exact gr.trans (stable w hn).le
   have nonB:B.Nonempty:=card_pos.mp (by have h:=card_le_card sub;omega)
   obtain ⟨v,hv,save⟩:=gainWitness G L B g g0 many nonB lowL lowerL
   let E:=L.filter (G.Adj v)
   have ed:Disjoint L B:=Finset.disjoint_left.mpr (fun x hx hb=>mem_compl.mp (show x∈A from (mem_filter.mp hx).1) hb)
   have indE:∀x∈E,∀w∈E,¬G.Adj x w:=by
     intro x hx w hw he
     exact tri {v,x,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hw).2,he⟩)
   have pl:=sharpNeighborFill G L B E ed (filter_subset _ _) indE lowL g g0 (by linarith only[gp,many]) save
        (by change g+b=n/2;dsimp[g];ring)
   have m:=mul_nonneg (sub_nonneg.mpr bs) (show 0≤ b-3*r by dsimp[r];linarith only[bs,lower])
   have endp:y+g*(b/2)≤ y0+s*r/2:=by dsimp[r,g]at *;linarith only[cost,m]
   have ans:=mono_plan pl endp
   obtain ⟨w,box,mass,bound⟩:=ans
   have elem:0≤ y0+s*r/2:=by dsimp[y0];positivity
   obtain ⟨T,eq,le⟩:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse.round_to G w (y0+s*r/2)
      elem box mass.ge (show energy G w w≤2*(y0+s*r/2) by linarith)
   exact ⟨T,eq,le⟩
  exact @seedExtend

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem independentFloor :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.partCount
  have independentFloor {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (J:Finset V)(ind:∀u∈J,∀v∈J,¬G.Adj u v)(big:Fintype.card V/2≤ J.card):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨T,sub,sz⟩:=Finset.exists_subset_card_eq big
   have h:=no_edges G T T (fun x hx y hy=>ind x (sub hx) y (sub hy))
   rw[partCount G T]at h
   have hz:(G.induce (T:Set V)).edgeSet.ncard=0:=by exact_mod_cast (show ((G.induce (T:Set V)).edgeSet.ncard:ℚ)=0 by linarith)
   exact ⟨T,sz,by rw[hz,Nat.mul_zero];exact Nat.zero_le _⟩
  exact @independentFloor

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem robustSparseSeed :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro mark energy
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.no_edges
  have partCount : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.partCount
  have seedExtend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_low:3*Fintype.card V≤8*S.card) (_small:S.card≤ Fintype.card V/2) (_maximum:∀J:Finset V,(∀u∈J,∀v∈J,¬G.Adj u v)→J.card≤ S.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ ((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤
        (G.induce (S:Set V)).edgeSet.ncard+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.seedExtend
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.independentFloor
  have robustSparseSeed {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
   (S:Finset V)(lo:2*Fintype.card V≤5*S.card)(small:S.card≤ Fintype.card V/2)
   (seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   let P(T:Finset V):Prop:=∀u∈T,∀v∈T,¬G.Adj u v
   let F:Finset (Finset V):=univ.filter P
   have non:F.Nonempty:=by refine ⟨∅,mem_filter.mpr ⟨mem_univ _,?_⟩⟩;simp[P]
   obtain ⟨J,hJ,best⟩:=exists_max_image F (fun T=>T.card) non
   have independent:P J:=(mem_filter.mp hJ).2
   have universal:∀T:Finset V,P T→T.card≤ J.card:=fun T h=>best T (mem_filter.mpr ⟨mem_univ _,h⟩)
   have out (T:Finset V)(size:T.card=Fintype.card V/2)(cost:((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2/50):
       ∃A:Finset V,A.card=Fintype.card V/2 ∧ 50*(G.induce (A:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     exact ⟨T,size,by exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)⟩
   by_cases bigger:J.card≤ S.card
   · obtain ⟨T,sz,le⟩:=seedExtend G tri S (by omega) small (fun A h=>(universal A h).trans bigger)
     exact out T sz (le.trans seed)
   by_cases big:Fintype.card V/2≤ J.card
   · exact independentFloor G J independent big
   have smallJ:J.card≤ Fintype.card V/2:=le_of_not_ge big
   obtain ⟨T,sz,le⟩:=seedExtend G tri J (by omega) smallJ universal
   have hz:=no_edges G J J independent
   rw[partCount G J]at hz
   have l:2*(Fintype.card V:ℚ)≤5*(J.card:ℚ):=by exact_mod_cast (show 2*Fintype.card V≤5*J.card by omega)
   have n0:0≤(Fintype.card V:ℚ):=by positivity
   have z:=mul_nonneg (show 0≤(J.card:ℚ)-(2/5)*(Fintype.card V:ℚ) by linarith only[l])
          (show 0≤(J.card:ℚ)-(1/10)*(Fintype.card V:ℚ) by linarith only[l,n0])
   exact out T sz (by linarith only[hz,z,le])
  exact @robustSparseSeed

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pressure {d k t r c:ℚ}(kp:0<k)(kd:k≤ d)(ks:k≤1/2)(tl:t≤1)
 (c0:0≤ c)(cc:c*(1-k)=d*k)
 (high:k≤ t→ k*r<(k*d-c^2/16)*t)
 (low:t<k→ (d/2-k*d+c^2/16)*(1-t)^2<(1-k)^2*(d/2-r)):
 r<d*t+(t-d)^2+(c/2)*(d-t):=by
 by_cases hk:k≤ t
 · have s:=high hk
   have fee:=mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hk)
   have cut:r<d*t-c^2/16:=by
     apply lt_of_mul_lt_mul_left (a:=k)
     nlinarith only[s,fee]
     exact kp.le
   nlinarith only[cut,sq_nonneg (d-t+c/4)]
 · have tk:t<k:=lt_of_not_ge hk
   have q0:0<1-k:=by linarith only[ks]
   have d0:0≤ d:=le_trans kp.le kd
   have bound:=low tk
   have zz:0≤(d/2)*(k-t)^2*(1-2*k):=mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith only[ks])
   have fee:0≤(c^2/16)*((1-t)^2-(1-k)^2):=by
     apply mul_nonneg (by positivity)
     nlinarith only[mul_nonneg (sub_nonneg.mpr tk.le) (show 0≤2-k-t by linarith only[tk,ks])]
   have id:(1-k)^2*(d*t+c*(k-t))-
       ((1-k)^2*(d/2)-(d/2-k*d)*(1-t)^2)=(d/2)*(k-t)^2*(1-2*k):=by
     linear_combination (1-k)*(k-t)*cc
   have cut:r<d*t+c*(k-t)-c^2/16:=by
     apply lt_of_mul_lt_mul_left (a:=(1-k)^2)
     nlinarith only[bound,fee,id,zz]
     exact sq_nonneg _
   have sep:=mul_nonneg c0 (sub_nonneg.mpr kd)
   nlinarith only[cut,sep,sq_nonneg (d-t-c/4)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem varianceWitness {W:Type}[Fintype W][Nonempty W](t r:W→ℚ)(d k c:ℚ)(kp:0<k)(kd:k≤ d)(ks:k≤1/2)
 (tl:∀v,t v≤1)(c0:0≤ c)(cc:c*(1-k)=d*k)(mu:(∑v:W,t v)=(Fintype.card W:ℚ)*d)
 (r2:(∑v:W,r v)=∑v:W,(t v)^2):
 ∃v:W,(k≤ t v ∧ (k*d-c^2/16)*t v≤ k*r v) ∨
        (t v<k ∧ (1-k)^2*(d/2-r v)≤(d/2-k*d+c^2/16)*(1-t v)^2):=by
 classical
 by_contra no
 have per(v:W):r v<(t v)^2+(d+c/2)*(d-t v):=by
   have p:=pressure (r:=r v) kp kd ks (tl v) c0 cc
      (fun hv=>lt_of_not_ge (fun z=>no ⟨v,.inl ⟨hv,z⟩⟩))
      (fun hv=>lt_of_not_ge (fun z=>no ⟨v,.inr ⟨hv,z⟩⟩))
   linarith only[p]
 have all:=sum_lt_sum_of_nonempty (s:=(univ:Finset W)) univ_nonempty (fun v _=>per v)
 rw[sum_add_distrib,←mul_sum,sum_sub_distrib,mu]at all
 simp only[sum_const,card_univ,nsmul_eq_mul,sub_self,mul_zero,add_zero,r2,lt_self_iff_false]at all

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem normalMoments :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (n d:ℚ) (_nn:n=(Fintype.card V:ℚ)) (_np:0<n) (_dn:d*n^2=2*(G.edgeSet.ncard:ℚ)), let t(v:V):ℚ:=(univ.filter (G.Adj v)).card/n
 let r(v:V):ℚ:=energy G (mark (univ.filter (G.Adj v))) (fun _=>1)/n^2
 (∀v,t v≤1) ∧ (∑v:V,t v)=(Fintype.card V:ℚ)*d ∧ (∑v:V,r v)=∑v:V,(t v)^2 := by
  intro mark energy
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.count
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.totalEnergy
  have swapNeighborWeights : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (L B:Finset V) (f:V→ℚ), (∑v∈B,∑w∈L.filter (G.Adj v),f w)=∑w∈L,((B.filter (G.Adj w)).card:ℚ)*f w := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.swapNeighborWeights
  have normalMoments {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (n d:ℚ)(nn:n=(Fintype.card V:ℚ))(np:0<n)(dn:d*n^2=2*(G.edgeSet.ncard:ℚ)):
   let t(v:V):ℚ:=(univ.filter (G.Adj v)).card/n
   let r(v:V):ℚ:=energy G (mark (univ.filter (G.Adj v))) (fun _=>1)/n^2
   (∀v,t v≤1) ∧ (∑v:V,t v)=(Fintype.card V:ℚ)*d ∧ (∑v:V,r v)=∑v:V,(t v)^2:=by
   intro t r
   let D(v:V):ℚ:=(univ.filter (G.Adj v)).card
   have ones:(fun _:V=>(1:ℚ))=mark (univ:Finset V):=by funext x;simp[mark]
   have row(A:Finset V):energy G (mark A) (fun _=>1)=∑u∈A,D u:=by
     rw[ones,count];dsimp[D];push_cast;rfl
   have all:(∑w:V,D w)=2*(G.edgeSet.ncard:ℚ):=by
     have eq:=row (univ:Finset V);rw[←ones,totalEnergy]at eq;exact eq.symm
   have sw:=swapNeighborWeights G (univ:Finset V) (univ:Finset V) D
   refine ⟨?_,?_,?_⟩
   · intro v;apply (div_le_one np).2;rw[nn]
     exact_mod_cast (show (univ.filter (G.Adj v)).card≤ Fintype.card V by simpa using card_le_card (filter_subset (G.Adj v) (univ:Finset V)))
   · change (∑v:V,D v/n)=_;rw[←sum_div,all,←dn,←nn];field_simp <;> ring
   · change (∑v:V,energy G (mark (univ.filter (G.Adj v))) (fun _=>1)/n^2)=∑v:V,(D v/n)^2
     simp_rw[row,div_pow];rw[←sum_div,←sum_div,sw]
     congr 1;apply sum_congr rfl;intro v _;change D v*D v=(D v)^2;ring
  exact @normalMoments

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem profile :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (n d t r k f h B:ℚ) (_nn:(Fintype.card V:ℚ)=n) (_cardJ:(J.card:ℚ)=t*n) (_dens:energy G (fun _=>1) (fun _=>1)=d*n^2) (_inc:energy G (mark J) (fun _=>1)=r*n^2) (_ind:energy G (mark J) (mark J)=0) (_outside:0≤ f ∧ f≤1) (_inside:0≤ f+h ∧ f+h≤1) (_mass:f+h*t=1-k) (_cost:f^2*(d/2)+f*h*r≤ B), halfPlan G (2*((1-k)*n)) (B*n^2) := by
  intro mark energy halfPlan
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.sum_mark
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.symmetric
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.mixCost
  have profile {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](J:Finset V)
   (n d t r k f h B:ℚ)(nn:(Fintype.card V:ℚ)=n)(cardJ:(J.card:ℚ)=t*n)
   (dens:energy G (fun _=>1) (fun _=>1)=d*n^2)(inc:energy G (mark J) (fun _=>1)=r*n^2)
   (ind:energy G (mark J) (mark J)=0)
   (outside:0≤ f ∧ f≤1)(inside:0≤ f+h ∧ f+h≤1)
   (mass:f+h*t=1-k)(cost:f^2*(d/2)+f*h*r≤ B):
   halfPlan G (2*((1-k)*n)) (B*n^2):=by
   let w:=fun x:V=>f*(fun _:V=>(1:ℚ)) x+h*mark J x
   refine ⟨w,?_,?_,?_⟩
   · intro x;by_cases hx:x∈J
     · simpa only[w,mark,if_pos hx,mul_one]using inside
     · simpa only[w,mark,if_neg hx,mul_one,mul_zero,add_zero]using outside
   · dsimp[w];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,cardJ];simp only[mul_one,sum_const,card_univ,nsmul_eq_mul,nn]
     rw[←mass];ring
   · dsimp only[w];rw[mixCost,dens,symmetric G (fun _=>1) (mark J),inc,ind]
     have b:=mul_le_mul_of_nonneg_right cost (sq_nonneg n)
     linarith only[b]
  exact @profile

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem neighborhoodCover :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [Nonempty V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (n d k:ℚ) (_nn:n=(Fintype.card V:ℚ)) (_np:0<n) (_dn:d*n^2=2*(G.edgeSet.ncard:ℚ)) (_kp:0<k) (_kd:k≤ d) (_ks:k≤1/2), halfPlan G (2*((1-k)*n)) ((d/2-k*d+(d*k/(1-k))^2/16)*n^2) := by
  intro mark energy halfPlan
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.no_edges
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.totalEnergy
  have varianceWitness : ∀ {W:Type} [Fintype W] [Nonempty W] (t r:W→ℚ) (d k c:ℚ) (_kp:0<k) (_kd:k≤ d) (_ks:k≤1/2) (_tl:∀v,t v≤1) (_c0:0≤ c) (_cc:c*(1-k)=d*k) (_mu:(∑v:W,t v)=(Fintype.card W:ℚ)*d) (_r2:(∑v:W,r v)=∑v:W,(t v)^2), ∃v:W,(k≤ t v ∧ (k*d-c^2/16)*t v≤ k*r v) ∨
            (t v<k ∧ (1-k)^2*(d/2-r v)≤(d/2-k*d+c^2/16)*(1-t v)^2) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.varianceWitness
  have normalMoments : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (n d:ℚ) (_nn:n=(Fintype.card V:ℚ)) (_np:0<n) (_dn:d*n^2=2*(G.edgeSet.ncard:ℚ)), let t(v:V):ℚ:=(univ.filter (G.Adj v)).card/n
     let r(v:V):ℚ:=energy G (mark (univ.filter (G.Adj v))) (fun _=>1)/n^2
     (∀v,t v≤1) ∧ (∑v:V,t v)=(Fintype.card V:ℚ)*d ∧ (∑v:V,r v)=∑v:V,(t v)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.normalMoments
  have profile : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (n d t r k f h B:ℚ) (_nn:(Fintype.card V:ℚ)=n) (_cardJ:(J.card:ℚ)=t*n) (_dens:energy G (fun _=>1) (fun _=>1)=d*n^2) (_inc:energy G (mark J) (fun _=>1)=r*n^2) (_ind:energy G (mark J) (mark J)=0) (_outside:0≤ f ∧ f≤1) (_inside:0≤ f+h ∧ f+h≤1) (_mass:f+h*t=1-k) (_cost:f^2*(d/2)+f*h*r≤ B), halfPlan G (2*((1-k)*n)) (B*n^2) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.profile
  have neighborhoodCover {V:Type}[Fintype V][Nonempty V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(n d k:ℚ)(nn:n=(Fintype.card V:ℚ))(np:0<n)(dn:d*n^2=2*(G.edgeSet.ncard:ℚ))
   (kp:0<k)(kd:k≤ d)(ks:k≤1/2):
   halfPlan G (2*((1-k)*n)) ((d/2-k*d+(d*k/(1-k))^2/16)*n^2):=by
   let J (v:V):Finset V:=univ.filter (G.Adj v)
   let t(v:V):ℚ:=(J v).card/n
   let r(v:V):ℚ:=energy G (mark (J v)) (fun _=>1)/n^2
   let c:=d*k/(1-k)
   let B:=d/2-k*d+c^2/16
   have kom:0<1-k:=by linarith only[ks]
   have d0:0≤ d:=le_trans kp.le kd
   have c0:0≤ c:=div_nonneg (mul_nonneg d0 kp.le) kom.le
   have cc:c*(1-k)=d*k:=div_mul_cancel₀ _ kom.ne'
   have stats:=normalMoments G n d nn np dn
   obtain ⟨v,choice⟩:=varianceWitness t r d k c kp kd ks stats.1 c0 cc stats.2.1 stats.2.2
   have whole:energy G (fun _=>1) (fun _=>1)=d*n^2:=(totalEnergy G).trans dn.symm
   have jj:((J v).card:ℚ)=t v*n:=by dsimp only[t];rw[div_mul_cancel₀ _ np.ne']
   have rr:energy G (mark (J v)) (fun _=>1)=r v*n^2:=by dsimp only[r];rw[div_mul_cancel₀ _ (pow_ne_zero 2 np.ne')]
   have ind:energy G (mark (J v)) (mark (J v))=0:=by
     apply no_edges;intro a ha b hb ab
     exact tri {v,a,b} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2,ab⟩)
   change halfPlan G (2*((1-k)*n)) (B*n^2)
   rcases choice with ⟨h,gain⟩|⟨h,gain⟩
   · have tp:0<t v:=lt_of_lt_of_le kp h
     let u:=k/t v
     have u0:0≤ u:=div_nonneg kp.le tp.le
     have u1:u≤1:=(div_le_one tp).2 h
     have ut:u*t v=k:=div_mul_cancel₀ _ tp.ne'
     have value:k*d-c^2/16≤ u*r v:=by
       calc _≤ k*r v/t v:=(le_div_iff₀ tp).2 gain
            _=u*r v:=by dsimp[u];ring
     exact profile G (J v) n d (t v) (r v) k 1 (-u) B nn.symm jj whole rr ind (by norm_num) ⟨by linarith only[u1],by linarith only[u0]⟩ (by linarith only[ut]) (by dsimp only[B];linarith only[value])
   · have tp:0<1-t v:=by linarith only[h,ks]
     let u:=(1-k)/(1-t v)
     have u0:0≤ u:=div_nonneg kom.le tp.le
     have u1:u≤1:=(div_le_one tp).2 (by linarith only[h])
     have ut:u*(1-t v)=1-k:=div_mul_cancel₀ _ tp.ne'
     have value:u^2*(d/2-r v)≤ B:=by
       calc _=(1-k)^2*(d/2-r v)/(1-t v)^2:=by dsimp[u];rw[div_pow];ring
            _≤ B:=(div_le_iff₀ (sq_pos_of_pos tp)).2 gain
     exact profile G (J v) n d (t v) (r v) k u (-u) B nn.symm jj whole rr ind ⟨u0,u1⟩ (by constructor <;> linarith) (by linarith only[ut]) (by linarith only[value])
  exact @neighborhoodCover

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem nonnegativeCover :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [Nonempty V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (n d k:ℚ) (_nn:n=(Fintype.card V:ℚ)) (_np:0<n) (_dn:d*n^2=2*(G.edgeSet.ncard:ℚ)) (_k0:0≤ k) (_kd:k≤ d) (_ks:k≤1/2), halfPlan G (2*((1-k)*n)) ((d/2-k*d+(d*k/(1-k))^2/16)*n^2) := by
  intro energy halfPlan
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.totalEnergy
  have neighborhoodCover : ∀ {V:Type} [Fintype V] [Nonempty V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (n d k:ℚ) (_nn:n=(Fintype.card V:ℚ)) (_np:0<n) (_dn:d*n^2=2*(G.edgeSet.ncard:ℚ)) (_kp:0<k) (_kd:k≤ d) (_ks:k≤1/2), halfPlan G (2*((1-k)*n)) ((d/2-k*d+(d*k/(1-k))^2/16)*n^2) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.neighborhoodCover
  have nonnegativeCover {V:Type}[Fintype V][Nonempty V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(n d k:ℚ)(nn:n=(Fintype.card V:ℚ))(np:0<n)(dn:d*n^2=2*(G.edgeSet.ncard:ℚ))
   (k0:0≤ k)(kd:k≤ d)(ks:k≤1/2):
   halfPlan G (2*((1-k)*n)) ((d/2-k*d+(d*k/(1-k))^2/16)*n^2):=by
   rcases eq_or_lt_of_le k0 with eq|kp
   · subst k
     refine ⟨fun _=>1,fun _=>by norm_num,?_,?_⟩
     · simp[nn]
     · rw[totalEnergy,←dn];ring_nf;rfl
   · exact neighborhoodCover G tri n d k nn np dn kp kd ks
  exact @nonnegativeCover

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem graphFromShore :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let extend {V:Type} [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ)(x:V):ℚ:=if h:x∈C then f ⟨x,h⟩ else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V) (N w r B z:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_plan:halfPlan (G.induce (A:Set V)) (2*((1-r)*w)) (B*w^2)) (_z0:0≤ z) (_z1:z≤1) (_mass:z*((1-r)*w)=N/2) (_good:z^2*(B*w^2)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro energy extend halfPlan
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.symmetric
  have sum_extend : ∀ {V:Type} [Fintype V] [DecidableEq V] (C:Finset V) (f:(↥C)→ℚ), (∑x:V,extend C f x)=∑x:↥C,f x := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.sum_extend
  have energy_extend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:Finset V) (f g:(↥C)→ℚ), energy G (extend C f) (extend C g)=energy (G.induce (C:Set V)) f g := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.energy_extend
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.scaleR
  have graphFromShore {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A:Finset V)(N w r B z:ℚ)(nn:N=(Fintype.card V:ℚ))
   (plan:halfPlan (G.induce (A:Set V)) (2*((1-r)*w)) (B*w^2))
   (z0:0≤ z)(z1:z≤1)(mass:z*((1-r)*w)=N/2)(good:z^2*(B*w^2)≤ N^2/50):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   obtain ⟨f,box,ms,co⟩:=plan
   let F:=fun v:V=>z*extend A f v
   have edge:energy G F F=z^2*energy (G.induce (A:Set V)) f f:=by
     dsimp only[F];rw[scaleR,symmetric G _ _,scaleR,energy_extend];ring
   have bx(v:V):0≤ F v ∧ F v≤1:=by
     by_cases hv:v∈A
     · have h:=box ⟨v,hv⟩
       dsimp only[F,extend];rw[dif_pos hv]
       exact ⟨mul_nonneg z0 h.1,(mul_le_mul z1 h.2 h.1 (by norm_num:0≤(1:ℚ))).trans_eq (one_mul _)⟩
     · simp[F,extend,hv]
   have mv:(∑v:V,F v)=(Fintype.card V:ℚ)/2:=by
     have msA : (∑v:↥A, f v)=2*((1-r)*w)/2 :=by
       exact ms
     dsimp only[F];rw[←mul_sum,sum_extend,msA,←nn,←mass];ring
   have eco:energy G F F≤2*(N^2/50):=by
     rw[edge];nlinarith only[mul_le_mul_of_nonneg_left co (sq_nonneg z),good]
   obtain ⟨T,eq,le⟩:=OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse.round_to G F (N^2/50)
          (by positivity) bx mv.ge eco
   have flat:50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by rw[←nn];linarith only[le]
   exact ⟨T,eq,by exact_mod_cast flat⟩
  exact @graphFromShore

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem idealBand {a b x y:ℚ}(ab:a+b=1)(b0:0≤ b)(y0:0≤ y)(price:x+y≤3/100):
 x*b≤ a/50 ∨ (2/5≤ b ∧ y+b*(1/2-b)/2≤1/50):=by
 by_cases sm:b≤2/5
 · left
   have q:=mul_le_mul_of_nonneg_right (show x≤3/100 by linarith only[price,y0]) b0
   linarith only[q,sm,ab]
 by_cases hb:x*b≤ a/50
 · exact Or.inl hb
 right
 have b4:2/5≤ b:=(lt_of_not_ge sm).le
 refine ⟨b4,?_⟩
 have pos:0≤ b^2/2-b/20-1/20:=by nlinarith only[mul_nonneg b0 (sub_nonneg.mpr b4),b4]
 have key:=mul_nonneg (sub_nonneg.mpr b4) pos
 have pay:=mul_le_mul_of_nonneg_right price b0
 by_contra! h
 have hm:=mul_lt_mul_of_pos_right h (by linarith only[b4]:0<b)
 nlinarith only[key,pay,lt_of_not_ge hb,hm,ab]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem highBudget {a b d k x y:ℚ}(ap:0<a)(b0:0≤ b)(d0:0≤ d)(k0:0≤ k)(x0:0≤ x)(y0:0≤ y)
 (ab:a+b=1)(asize:a≤5/8)(mas:(1-k)*a=1/2)(den:d*a^2=2*x)(price:x+y≤299/10000):
 (d/2-k*d+(d*k/(1-k))^2/16)*a^2≤1/50 ∨ (2/5≤ b ∧ y+b*(1/2-b)/2≤1/50):=by
 have kw:k≤1/5:=by
   apply le_of_mul_le_mul_right (a:=a)
   · linarith only[mas,asize]
   · exact ap
 have kp:0<1-k:=by linarith only[kw]
 let c:=d*k/(1-k);have cc:c*(1-k)=d*k:=div_mul_cancel₀ _ kp.ne'
 have c0:0≤ c:=div_nonneg (mul_nonneg d0 k0) kp.le
 have ca:c*a=4*x*k:=by
   calc c*a=2*(c*(1-k))*a^2:=by linear_combination (-2*c*a)*mas
        _=4*x*k:=by rw[cc];linear_combination 2*k*den
 have xsmall:x≤3/100:=by linarith only[price,y0]
 have small:c*a≤3/125:=by
   rw[ca];nlinarith only[mul_le_mul xsmall kw k0 (by norm_num:0≤(3/100:ℚ))]
 have error:(c*a)^2/16≤9/250000:=by
   nlinarith only[mul_nonneg (sub_nonneg.mpr small) (show 0≤3/125+c*a by positivity)]
 have charge:a*((c*a)^2/16)≤(3/50000)*b:=by
   have s:=mul_le_mul_of_nonneg_left error ap.le
   linarith only[s,asize,ab]
 have id:a*((d/2-k*d)*a^2)=x*b:=by
   have bb:a*(1-2*k)=b:=by linarith only[mas,ab]
   calc _=(d*a^2)/2*(a*(1-2*k)):=by ring
        _=_:=by rw[den,bb];ring
 rcases idealBand (x:=x+3/50000) ab b0 y0 (by linarith only[price]) with h|h
 · left;change (d/2-k*d+c^2/16)*a^2≤1/50
   apply le_of_mul_le_mul_left (a:=a)
   · nlinarith only[charge,id,h]
   · exact ap
 · exact Or.inr h

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem densityBudget {d:ℚ}(d0:0≤ d)(dh:d≤1663/10000):
 d/2-d*d+(d*d/(1-d))^2/16≤(2/25)*(1-d)^2:=by
 let m:ℚ:=1663/10000
 have dm:d≤ m:=dh
 have dp:0<1-d:=by linarith only[dh]
 have mp:0<1-m:=by norm_num[m]
 have f1:d*(1/2-d)/(1-d)^2≤ m*(1/2-m)/(1-m)^2:=by
   apply (div_le_div_iff₀ (sq_pos_of_pos dp) (sq_pos_of_pos mp)).2
   have cm:0≤1-2*d-2*m+3*d*m:=by dsimp[m];linarith only[dh,d0]
   apply sub_nonneg.mp
   rw[show m*(1/2-m)*(1-d)^2-d*(1/2-d)*(1-m)^2=(m-d)*(1-2*d-2*m+3*d*m)/2 by ring]
   exact div_nonneg (mul_nonneg (sub_nonneg.mpr dm) cm) (by norm_num)
 have atom:d/(1-d)≤ m/(1-m):=by
   apply (div_le_div_iff₀ dp mp).2;linarith only[dm]
 have f2: (d/(1-d))^4≤(m/(1-m))^4:=pow_le_pow_left₀ (div_nonneg d0 dp.le) atom 4
 have last:m*(1/2-m)/(1-m)^2+(m/(1-m))^4/16≤2/25:=by norm_num[m]
 apply (div_le_iff₀ (sq_pos_of_pos dp)).mp
 calc (d/2-d*d+(d*d/(1-d))^2/16)/(1-d)^2 =
          d*(1/2-d)/(1-d)^2 + (d/(1-d))^4/16:=by field_simp <;> ring
      _≤2/25:=by linarith only[f1,f2,last]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem lowBudget {a d k x:ℚ}(ap:0<a)(d0:0≤ d)(dk:d≤ k)(ks:k≤1/2)
 (mas:(1-k)*a=1/2)(den:d*a^2=2*x)(price:x≤299/10000):
 d/2-d*d+(d*d/(1-d))^2/16≤(2/25)*(1-d)^2:=by
 have kd:(1/2:ℚ)≤(1-d)*a:=by nlinarith only[mas,mul_nonneg (sub_nonneg.mpr dk) ap.le]
 have ds:d≤1/2:=dk.trans ks
 have dp:0<1-d:=by linarith only[ds]
 have ss:1/4≤(1-d)^2*a^2:=by
   nlinarith only[mul_nonneg (sub_nonneg.mpr kd) (show 0≤(1-d)*a+1/2 by positivity)]
 have mult:=mul_le_mul_of_nonneg_left ss d0
 have xcap:=mul_le_mul_of_nonneg_right price (sq_nonneg (1-d))
 have m:d≤8*(299/10000)*(1-d)^2:=by nlinarith only[mult,xcap,congrArg (fun z:ℚ=>z*(1-d)^2) den]
 apply densityBudget d0
 by_contra! h
 have bd: (1-d)^2≤(1-(1663/10000:ℚ))^2:=by
   nlinarith only[mul_nonneg (sub_nonneg.mpr h.le) (show 0≤2-d-1663/10000 by linarith only[ds])]
 linarith only[h,m,bd]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ordered299 :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (A B:Finset V) (_sz:A.card+B.card=Fintype.card V) (_big:B.card≤ A.card) (_price:10000*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤299*(Fintype.card V)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro energy halfPlan
  have independentFloor : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (J:Finset V) (_ind:∀u∈J,∀v∈J,¬G.Adj u v) (_big:Fintype.card V/2≤ J.card), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.independentFloor
  have robustSparseSeed : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (S:Finset V) (_lo:2*Fintype.card V≤5*S.card) (_small:S.card≤ Fintype.card V/2) (_seed:((G.induce (S:Set V)).edgeSet.ncard:ℚ)+(S.card:ℚ)*((Fintype.card V:ℚ)/2-S.card)/2≤(Fintype.card V:ℚ)^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.robustSparseSeed
  have nonnegativeCover : ∀ {V:Type} [Fintype V] [Nonempty V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (n d k:ℚ) (_nn:n=(Fintype.card V:ℚ)) (_np:0<n) (_dn:d*n^2=2*(G.edgeSet.ncard:ℚ)) (_k0:0≤ k) (_kd:k≤ d) (_ks:k≤1/2), halfPlan G (2*((1-k)*n)) ((d/2-k*d+(d*k/(1-k))^2/16)*n^2) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.nonnegativeCover
  have graphFromShore : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V) (N w r B z:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_plan:halfPlan (G.induce (A:Set V)) (2*((1-r)*w)) (B*w^2)) (_z0:0≤ z) (_z1:z≤1) (_mass:z*((1-r)*w)=N/2) (_good:z^2*(B*w^2)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.graphFromShore
  have highBudget : ∀ {a b d k x y:ℚ} (_ap:0<a) (_b0:0≤ b) (_d0:0≤ d) (_k0:0≤ k) (_x0:0≤ x) (_y0:0≤ y) (_ab:a+b=1) (_asize:a≤5/8) (_mas:(1-k)*a=1/2) (_den:d*a^2=2*x) (_price:x+y≤299/10000), (d/2-k*d+(d*k/(1-k))^2/16)*a^2≤1/50 ∨ (2/5≤ b ∧ y+b*(1/2-b)/2≤1/50) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.highBudget
  have lowBudget : ∀ {a d k x:ℚ} (_ap:0<a) (_d0:0≤ d) (_dk:d≤ k) (_ks:k≤1/2) (_mas:(1-k)*a=1/2) (_den:d*a^2=2*x) (_price:x≤299/10000), d/2-d*d+(d*d/(1-d))^2/16≤(2/25)*(1-d)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.lowBudget
  have ordered299 {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (tri:G.CliqueFree 3)(A B:Finset V)(sz:A.card+B.card=Fintype.card V)(big:B.card≤ A.card)
   (price:10000*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤299*(Fintype.card V)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   let N:ℚ:=Fintype.card V;let w:ℚ:=A.card;let l:ℚ:=B.card;let X:ℚ:=(G.induce (A:Set V)).edgeSet.ncard;let Y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have sum:w+l=N:=by dsimp only[w,l,N];exact_mod_cast sz
   have bw:l≤ w:=by dsimp only[w,l];exact_mod_cast big
   have N0:0≤ N:=by dsimp[N];positivity
   by_cases zero:N=0
   · have card:Fintype.card V=0:=by dsimp only[N]at zero;exact_mod_cast zero
     exact independentFloor G ∅ (by simp) (by simp[card])
   have np:0<N:=lt_of_le_of_ne N0 (Ne.symm zero)
   have wp:0<w:=by linarith only[np,sum,bw]
   have wea:A.Nonempty:=card_pos.mp (by dsimp only[w]at wp;exact_mod_cast wp)
   letI : Nonempty (↥A):=by rcases wea with ⟨x,hx⟩;exact ⟨⟨x,hx⟩⟩
   let a:=w/N;let b:=l/N;let x:=X/N^2;let y:=Y/N^2;let d:=2*X/w^2;let k:=1-N/(2*w)
   have asN:a*N=w:=div_mul_cancel₀ _ zero
   have bsN:b*N=l:=div_mul_cancel₀ _ zero
   have xsN:x*N^2=X:=div_mul_cancel₀ _ (pow_ne_zero 2 zero)
   have ysN:y*N^2=Y:=div_mul_cancel₀ _ (pow_ne_zero 2 zero)
   have dn:d*w^2=2*X:=div_mul_cancel₀ _ (pow_ne_zero 2 wp.ne')
   have ap:0<a:=div_pos wp np
   have b0:0≤ b:=by dsimp[b,l];positivity
   have x0:0≤ x:=by dsimp[x,X];positivity
   have y0:0≤ y:=by dsimp[y,Y];positivity
   have d0:0≤ d:=by dsimp[d,X];positivity
   have cap:x+y≤299/10000:=by
     have p:10000*(X+Y)≤299*N^2:=by dsimp only[X,Y,N];exact_mod_cast price
     apply le_of_mul_le_mul_right (a:=N^2)
     · nlinarith only[p,xsN,ysN]
     · exact sq_pos_of_pos np
   have ab:a+b=1:=by dsimp only[a,b];rw[←add_div,sum,div_self zero]
   have mass:(1-k)*w=N/2:=by dsimp only[k];field_simp <;> ring
   have mas:(1-k)*a=1/2:=by dsimp only[a];field_simp;linarith only[mass]
   have den:d*a^2=2*x:=by dsimp only[a,x];field_simp;linarith only[dn]
   have k0:0≤ k:=by
     dsimp only[k];apply sub_nonneg.mpr;apply (div_le_one (by positivity:0<2*w)).2;linarith only[sum,bw]
   have ks:k≤1/2:=by
     have lw:0≤ l:=by dsimp[l];positivity
     apply le_of_mul_le_mul_right (a:=w)
     · linarith only[mass,sum,lw]
     · exact wp
   have htri:(G.induce (A:Set V)).CliqueFree 3:=(G.cliqueFree_induce_iff (A:Set V) 3).mpr tri.cliqueFreeOn
   have W:w=(Fintype.card (↥A):ℚ):=by dsimp only[w];rw[Fintype.card_coe]
   have shore(r:ℚ)(r0:0≤ r)(rd:r≤ d)(rs:r≤1/2):halfPlan (G.induce (A:Set V)) (2*((1-r)*w)) ((d/2-r*d+(d*r/(1-r))^2/16)*w^2):=
     nonnegativeCover (G.induce (A:Set V)) htri w d r W wp dn r0 rd rs
   have scale(r:ℚ)(rk:r≤ k)(rs:r≤1/2)(B0:ℚ)
         (p:halfPlan (G.induce (A:Set V)) (2*((1-r)*w)) (B0*w^2))
         (lim:B0≤(2/25)*(1-r)^2):
         ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
     have rp:0<1-r:=by linarith only[rs]
     let z:=(N/2)/((1-r)*w)
     have zp:0≤ z:=div_nonneg (by positivity) (mul_pos rp wp).le
     have zz:z≤1:=(div_le_one (mul_pos rp wp)).2 (by nlinarith only[mass,mul_nonneg (sub_nonneg.mpr rk) wp.le])
     have zm:z*((1-r)*w)=N/2:=div_mul_cancel₀ _ (mul_pos rp wp).ne'
     apply graphFromShore G A N w r B0 z rfl p zp zz zm
     have h:=mul_le_mul_of_nonneg_right lim (mul_nonneg (sq_nonneg z) (sq_nonneg w))
     have sqz:=congrArg (fun v:ℚ=>v^2) zm
     nlinarith only[h,sqz]
   by_cases cheap:d≤4/25
   · have p:=shore 0 le_rfl d0 (by norm_num)
     apply scale 0 k0 (by norm_num) _ p
     norm_num
     linarith only[cheap]
   have thin:a≤5/8:=by
     by_contra! h
     have sq:(5/8:ℚ)^2<a^2:=by nlinarith only[mul_pos (sub_pos.mpr h) (show 0<a+5/8 by positivity)]
     have c:=mul_lt_mul_of_pos_right (lt_of_not_ge cheap) (sq_pos_of_pos ap)
     nlinarith only[c,sq,den,cap,y0]
   by_cases kd:k≤ d
   · rcases highBudget ap b0 d0 k0 x0 y0 ab thin mas den cap with cheap|⟨size,small⟩
     · apply graphFromShore G A N w k _ 1 rfl (shore k k0 kd ks) (by norm_num) (by norm_num) (by simpa only[one_mul] using mass)
       have h:=mul_le_mul_of_nonneg_right cheap (sq_nonneg N)
       rw[←asN];ring_nf at h ⊢;exact h
     · have szB:2*N≤5*l:=by nlinarith only[mul_le_mul_of_nonneg_right size N0,bsN]
       apply robustSparseSeed G tri B (by dsimp only[N,l]at szB;exact_mod_cast szB) (by omega)
       change Y+l*(N/2-l)/2≤ N^2/50
       have h:=mul_le_mul_of_nonneg_right small (sq_nonneg N)
       rw[←ysN,←bsN];nlinarith only[h]
   · have dk:d≤ k:=(lt_of_not_ge kd).le
     apply scale d dk (dk.trans ks) _ (shore d d0 le_rfl (dk.trans ks))
     exact lowBudget ap d0 dk ks mas den (by linarith only[cap,y0])
  exact @ordered299

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem triangleCut299 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(A B:Finset V)
 (sz:A.card+B.card=Fintype.card V)
 (price:10000*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤299*(Fintype.card V)^2):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 rcases le_total B.card A.card with ba|ab
 · exact ordered299 G tri A B sz ba price
 · exact ordered299 G tri B A ((Nat.add_comm B.card A.card).trans sz) ab
      (by rwa[Nat.add_comm (G.induce (B:Set V)).edgeSet.ncard (G.induce (A:Set V)).edgeSet.ncard])

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reservoirAny :
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (A:Finset V) (_tri:(G.induce (A:Set V)).CliqueFree 3) (a d k:ℚ) (_aa:a=(A.card:ℚ)) (_ap:0<a) (_den:d*a^2=2*((G.induce (A:Set V)).edgeSet.ncard:ℚ)) (_k0:0≤ k) (_kd:k≤ d) (_ks:k≤1/2) (_large:(Fintype.card V:ℚ)/2≤(1-k)*a) (_small:d/2-k*d+(d*k/(1-k))^2/16≤(2/25)*(1-k)^2), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro energy halfPlan
  have nonnegativeCover : ∀ {V:Type} [Fintype V] [Nonempty V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (_tri:G.CliqueFree 3) (n d k:ℚ) (_nn:n=(Fintype.card V:ℚ)) (_np:0<n) (_dn:d*n^2=2*(G.edgeSet.ncard:ℚ)) (_k0:0≤ k) (_kd:k≤ d) (_ks:k≤1/2), halfPlan G (2*((1-k)*n)) ((d/2-k*d+(d*k/(1-k))^2/16)*n^2) := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.nonnegativeCover
  have graphFromShore : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A:Finset V) (N w r B z:ℚ) (_nn:N=(Fintype.card V:ℚ)) (_plan:halfPlan (G.induce (A:Set V)) (2*((1-r)*w)) (B*w^2)) (_z0:0≤ z) (_z1:z≤1) (_mass:z*((1-r)*w)=N/2) (_good:z^2*(B*w^2)≤ N^2/50), ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := @OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.graphFromShore
  have reservoirAny {V:Type}[Fintype V](G:SimpleGraph V)(A:Finset V)(tri:(G.induce (A:Set V)).CliqueFree 3)
   (a d k:ℚ)(aa:a=(A.card:ℚ))(ap:0<a)(den:d*a^2=2*((G.induce (A:Set V)).edgeSet.ncard:ℚ))
   (k0:0≤ k)(kd:k≤ d)(ks:k≤1/2)(large:(Fintype.card V:ℚ)/2≤(1-k)*a)
   (small:d/2-k*d+(d*k/(1-k))^2/16≤(2/25)*(1-k)^2):
   ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   have nea:A.Nonempty:=card_pos.mp (by rw[aa]at ap;exact_mod_cast ap)
   letI : Nonempty (↥A):=by rcases nea with ⟨x,hx⟩;exact ⟨⟨x,hx⟩⟩
   have W:a=(Fintype.card (↥A):ℚ):=by rw[Fintype.card_coe,aa]
   have p:=nonnegativeCover (G.induce (A:Set V)) tri a d k W ap den k0 kd ks
   let n:ℚ:=Fintype.card V
   let z:=(n/2)/((1-k)*a)
   have kp:0<1-k:=by linarith only[ks]
   have prod:0<(1-k)*a:=mul_pos kp ap
   have z0:0≤ z:=div_nonneg (by dsimp[n];positivity) prod.le
   have z1:z≤1:=(div_le_one prod).2 large
   have zm:z*((1-k)*a)=n/2:=div_mul_cancel₀ _ prod.ne'
   apply graphFromShore G A n a k _ z rfl p z0 z1 zm
   have h:=mul_le_mul_of_nonneg_right small (mul_nonneg (sq_nonneg z) (sq_nonneg a))
   have sqz:=congrArg (fun u:ℚ=>u^2) zm
   nlinarith only[h,sqz]
  exact @reservoirAny

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reservoir1663 {V:Type}[Fintype V](G:SimpleGraph V)(A:Finset V)(tri:(G.induce (A:Set V)).CliqueFree 3)
 (non:A.Nonempty)
 (mass:Fintype.card V*A.card+4*(G.induce (A:Set V)).edgeSet.ncard≤2*A.card^2)
 (sparse:20000*(G.induce (A:Set V)).edgeSet.ncard≤1663*A.card^2):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let a:ℚ:=A.card;let e:ℚ:=(G.induce (A:Set V)).edgeSet.ncard;let d:=2*e/a^2
 have ap:0<a:=by dsimp[a];exact_mod_cast non.card_pos
 have d0:0≤ d:=by dsimp[d,e];positivity
 have den:d*a^2=2*e:=div_mul_cancel₀ _ (pow_ne_zero 2 ap.ne')
 have bd:d≤1663/10000:=by
   apply le_of_mul_le_mul_right (a:=a^2)
   · have h:20000*e≤1663*a^2:=by dsimp only[e,a];exact_mod_cast sparse
     linarith only[h,den]
   · exact sq_pos_of_pos ap
 have big:(Fintype.card V:ℚ)/2≤(1-d)*a:=by
   apply le_of_mul_le_mul_right (a:=a)
   · have h:(Fintype.card V:ℚ)*a+4*e≤2*a^2:=by dsimp only[e,a];exact_mod_cast mass
     nlinarith only[h,den]
   · exact ap
 exact reservoirAny G A tri a d d rfl ap den d0 le_rfl (by linarith only[bd]) big (densityBudget d0 bd)

/-- The remaining lower middle-density case with independence below 3n/8. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (∀ A B : Finset V, A.card + B.card = Fintype.card V → 299 * (Fintype.card V)^2 < 10000 * ((G.induce (A : Set V)).edgeSet.ncard + (G.induce (B : Set V)).edgeSet.ncard)) →
    (∀ A : Finset V, A.Nonempty → Fintype.card V * A.card + 4 * (G.induce (A : Set V)).edgeSet.ncard ≤ 2 * A.card^2 → 1663 * A.card^2 < 20000 * (G.induce (A : Set V)).edgeSet.ncard) →
    ¬ (∃ J : Finset V, (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) ∧ 3 * Fintype.card V ≤ 8 * J.card) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

/-- The remaining lower middle-density case with independence at least 3n/8. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (∀ A B : Finset V, A.card + B.card = Fintype.card V → 299 * (Fintype.card V)^2 < 10000 * ((G.induce (A : Set V)).edgeSet.ncard + (G.induce (B : Set V)).edgeSet.ncard)) →
    (∀ A : Finset V, A.Nonempty → Fintype.card V * A.card + 4 * (G.induce (A : Set V)).edgeSet.ncard ≤ 2 * A.card^2 → 1663 * A.card^2 < 20000 * (G.induce (A : Set V)).edgeSet.ncard) →
    (∃ J : Finset V, (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) ∧ 3 * Fintype.card V ≤ 8 * J.card) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.H1 :=by
 intro little big V _ G tri lo hi rad ann med
 classical
 by_contra nope
 have stop : (∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2) → False := by
   rintro ⟨T,eq,le⟩
   exact nope ⟨(T:Set V),by rw[Set.ncard_coe_finset,eq];omega,le⟩
 have cuts : (∀ A B : Finset V, A.card + B.card = Fintype.card V → 299 * (Fintype.card V)^2 < 10000 * ((G.induce (A : Set V)).edgeSet.ncard + (G.induce (B : Set V)).edgeSet.ncard)) :=by
   intro A B sz
   by_contra! h
   exact stop (triangleCut299 G tri A B sz h)
 have res : (∀ A : Finset V, A.Nonempty → Fintype.card V * A.card + 4 * (G.induce (A : Set V)).edgeSet.ncard ≤ 2 * A.card^2 → 1663 * A.card^2 < 20000 * (G.induce (A : Set V)).edgeSet.ncard) :=by
   intro A non sz
   by_contra! h
   exact stop (reservoir1663 G A ((G.cliqueFree_induce_iff (A:Set V) 3).mpr tri.cliqueFreeOn) non sz h)
 by_cases h:(∃ J : Finset V, (∀ u ∈ J, ∀ v ∈ J, ¬ G.Adj u v) ∧ 3 * Fintype.card V ≤ 8 * J.card)
 · exact nope (big V G tri lo hi rad ann med cuts res h)
 · exact nope (little V G tri lo hi rad ann med cuts res h)
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2
