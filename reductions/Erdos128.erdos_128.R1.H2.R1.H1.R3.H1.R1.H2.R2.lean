import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1
import Mathlib
/-
# Sparse halves and edit stability for every odd-girth-nine graph

Every finite graph of odd girth at least nine has an actual floor-half spanning at most
n²/122 edges, without any minimum-degree, regularity or host hypothesis.
Any graph obtained by adding at most n²/71 off-model edges and deleting arbitrarily many
model edges has a floor-half spanning at most n²/50. The edited graph may have triangles.
Proved below, not left as children. Also proved: for odd-girth-at-least-59 models H the full n²/50 edit budget works.
Any bipartition with at most (25/1058)n² within-part edges suffices for arbitrary G;
BFS peeling gives such a cut after deletions ≤(48/13225)n² from a girth-59 model.
The two remaining problems concern the genuinely wider
edit annulus up to the entire n²/50 edge budget, and graphs outside that budget altogether.

Three successive independent BFS shores at a maximum-degree vertex give two possible
pairs for a strong induced-subgraph induction. An exact cubic sum of squares selects
one pair. Four further quintic sums of squares control the worst additional-edge
exposure of three competing fractional plans. Exact pipage rounding gives a vertex set.
This is not unrestricted Erdős #128 or the conjectural n²/162 for odd girth nine.
Related: Bedenknecht–Mota–Reiher–Schacht, https://arxiv.org/abs/1609.05712 ,
proved the sharper inequality for generalized-Andrásfai-homomorphic models.
Credits: @damred's merged one/two-shore recursion, @ashnewmanjones's induced-edge count,
and @bigdegenenergy's finite rounding in #260573. No priority claim.
-/
namespace OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2
open Finset SimpleGraph
open scoped Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.OddSeven (policies)
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse (round_to)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part1 :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  (∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ)) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
    energy G f f+2*s*energy G f g+s^2*energy G g g) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ)) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B C:Finset V) (_hd:∀x∈C,G.degree x≤ A.card) (_hBC:Disjoint B C), energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ)) := by
  intro mark energy
  have sum_guard {V:Type} [Fintype V] [DecidableEq V] (S:Finset V)(f:V→ℚ):
      (∑x:V,if x∈S then f x else 0)=∑x∈S,f x :=by
    simpa only [filter_mem_eq_inter,univ_inter] using (sum_filter (s:=(univ:Finset V)) (fun x=>x∈S) f).symm
  have sum_mark {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) : (∑x:V,mark S x)=(S.card:ℚ) :=by
    rw[show (∑x:V,mark S x)=(∑x:V,if x∈S then (1:ℚ) else 0) by rfl,sum_guard];simp
  have symmetric {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ):
      energy G f g=energy G g f:=by
    unfold energy;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e,e.symm,mul_comm]
    · have ne:¬G.Adj y x:=fun h=>e h.symm
      simp[e,ne]
  have linR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(s:ℚ):
      energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h :=by
    unfold energy;rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro x _
    rw[mul_sum,←sum_add_distrib];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y
    · simp[e];ring
    · simp[e]
  have quadratic {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
    energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
      energy G f f+2*s*energy G f g+s^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>f x+s*g x) h=energy G f h+s*energy G g h:=by
      calc _=energy G h (fun x=>f x+s*g x):=symmetric G _ _
           _=_:=by rw[linR,symmetric G h f,symmetric G h g]
    rw[linR,left f,left g,symmetric G g f];ring
  have monoR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g h:V→ℚ)(hf:∀x,0≤ f x)(hg:∀x,g x≤ h x):
    energy G f g≤ energy G f h:=by
    unfold energy;apply sum_le_sum;intro x _;apply sum_le_sum;intro y _
    split_ifs;exact mul_le_mul_of_nonneg_left (hg y) (hf x);rfl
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
  have internal {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
      energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
    rw[count,←OMA.R_Erdos128_erdos_128_R1.two_mul_induce];push_cast;rfl
  have no_edges {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S T:Finset V)
      (h:∀x∈S,∀y∈T,¬G.Adj x y): energy G (mark S) (mark T)=0:=by
    rw[count];have hh:(∑x∈S,#(T.filter (G.Adj x)))=0:=by
      apply sum_eq_zero;intro x hx
      apply card_eq_zero.mpr;exact filter_eq_empty_iff.mpr (h x hx)
    rw[hh];simp
  have maxbound {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A B C:Finset V)
      (hd:∀x∈C,G.degree x≤ A.card) (hBC:Disjoint B C):
      energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ):=by
    have eq:(fun (_:V)=>(1:ℚ))=mark (univ:Finset V):=by funext x;simp[mark]
    have z:=monoR G (mark C) (fun x=>mark B x+1*mark C x) (fun _=>1)
      (fun x=>by simp[mark];split_ifs <;> norm_num) (fun x=>by
        by_cases xb:x∈B
        · have xc:x∉C:=fun h=>Finset.disjoint_left.mp hBC xb h;simp[mark,xb,xc]
        · simp[mark,xb];split_ifs <;> norm_num)
    rw[linR,one_mul,eq,count G C univ]at z
    have bd:(∑x∈C,#((univ:Finset V).filter (G.Adj x)))≤ C.card*A.card:=by
      calc _ ≤ ∑_x∈C,A.card:=by
            apply sum_le_sum;intro x hx;rw[←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree];exact hd x hx
           _ = _ :=by simp
    rw[symmetric G (mark B)];exact z.trans (by exact_mod_cast (mul_comm C.card A.card ▸ bd))
  exact ⟨@sum_guard, @sum_mark, @symmetric, @linR, @quadratic, @count, @no_edges, @maxbound⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part2 :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let rootedPentagon {V:Type} (G:SimpleGraph V)(a:V):Prop:=
    ∃b c d e:V,[a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a;
  let extend {V:Type} [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ)(x:V):ℚ:=if h:x∈C then f ⟨x,h⟩ else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  (∀ {V:Type} [Fintype V] [DecidableEq V] (C:Finset V) (f:(↥C)→ℚ), (∑x:V,extend C f x)=∑x:↥C,f x) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:Finset V) (f g:(↥C)→ℚ), energy G (extend C f) (extend C g)=energy (G.induce (C:Set V)) f g) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ℚ) (a:ℚ) (_nf:∀v,0≤ f v) (_deg:∀v,(G.degree v:ℚ)≤ a), energy G f (fun _=>1)≤ a*∑x:V,f x) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (f:V→ℚ) (_support:∀x,x∉C→ f x=0) (_ac:∀x∈A,∀y∈C,¬G.Adj x y), energy G (mark A) f=0) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
    s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g) ∧
  (∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m) ∧
  (∀ {V:Type} [DecidableEq V] (S C:Finset V) (_disj:Disjoint S C) (f:V→ℚ) (_floor:∀x,0≤ f x) (_cap:∀x,f x≤ mark C x), ∀x,0≤ mark S x+f x ∧ mark S x+f x≤1) ∧
  (∀ {V:Type} [DecidableEq V] (S:Finset V) (x:V), 0≤ mark S x) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (_disj:Disjoint A C) (f:V→ℚ) (_lo:∀x,0≤ f x) (_hi:∀x,f x≤ mark C x) (n:ℚ) (_mass:(A.card:ℚ)+(∑x:V,f x)=n/2), halfPlan G n (energy G (mark A) (mark A)/2+energy G (mark A) f+energy G f f/2)) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] {n l₁ l₂ l₃ u k:ℚ} (_p₁:halfPlan G n l₁) (_p₂:halfPlan G n l₂) (_p₃:halfPlan G n l₃) (_k₀:0≤ k) (_k₁:0≤1-k) (_bd:k*l₁+(1-k)*((l₂+l₃)/2)≤ u), halfPlan G n u) := by
  intro mark energy rootedPentagon extend halfPlan
  have sum_guard : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V) (f:V→ℚ), (∑x:V,if x∈S then f x else 0)=∑x∈S,f x := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).1
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.1
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.1
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.1
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.1
  have genuine {V:Type} (G:SimpleGraph V)(tri:G.CliqueFree 3){a b c d e:V}
      (ab:G.Adj a b)(bc:G.Adj b c)(cd:G.Adj c d)(de:G.Adj d e)(ea:G.Adj e a):rootedPentagon G a:=by
    classical
    have tr {u v w:V} (uv:G.Adj u v)(uw:G.Adj u w)(vw:G.Adj v w):False:=
      tri {u,v,w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨uv,uw,vw⟩)
    have ac:a≠c:=by rintro rfl;exact tr cd ea.symm de
    have ad:a≠d:=by rintro rfl;exact tr ab cd.symm bc
    have bd:b≠d:=by rintro rfl;exact tr ab ea.symm de
    have be:b≠e:=by rintro rfl;exact tr bc de.symm cd
    have ce:c≠e:=by rintro rfl;exact tr ab ea.symm bc
    refine ⟨b,c,d,e,?_,ab,bc,cd,de,ea⟩
    simp [ab.ne,bc.ne,cd.ne,de.ne,ea.symm.ne,ac,ad,bd,be,ce]
  have sum_extend {V:Type} [Fintype V] [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ): (∑x:V,extend C f x)=∑x:↥C,f x:=by
    calc _ = ∑x:V,if x∈C then extend C f x else 0:=by
            apply sum_congr rfl;intro x _;by_cases hx:x∈C <;> simp[extend,hx]
         _ = ∑x∈C,extend C f x:=sum_guard C _
         _ = ∑x:↥C,f x:=by rw[←sum_coe_sort C (extend C f)];simp[extend]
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
  have all_budget {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f:V→ℚ)(a:ℚ)(nf:∀v,0≤ f v)(deg:∀v,(G.degree v:ℚ)≤ a):
      energy G f (fun _=>1)≤ a*∑x:V,f x:=by
    have row (x:V):(∑y:V,if G.Adj x y then f x*(1:ℚ) else 0)=f x*(G.degree x:ℚ):=by
      simp only[mul_one];rw[←sum_filter,sum_const,nsmul_eq_mul,←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree,mul_comm]
    unfold energy;rw[mul_sum]
    apply sum_le_sum;intro x _;rw[row,mul_comm (f x)];exact mul_le_mul_of_nonneg_right (deg x) (nf x)
  have away {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(f:V→ℚ)
      (support:∀x,x∉C→ f x=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y):energy G (mark A) f=0:=by
    unfold energy;apply sum_eq_zero;intro x _;apply sum_eq_zero;intro y _
    by_cases a:x∈A
    · by_cases c:y∈C
      · simp[ac x a y c]
      · simp[support y c]
    · simp[mark,a]
  have scaleR {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s:ℚ):
      energy G f (fun x=>s*g x)=s*energy G f g:=by
    unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
    by_cases adj:G.Adj x y
    · simp[adj];ring
    · simp[adj]
  have mixCost {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](f g:V→ℚ)(s t:ℚ):
    energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
      s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g:=by
    have left (h:V→ℚ):energy G (fun x=>s*f x+t*g x) h=s*energy G f h+t*energy G g h:=by
      calc _ = energy G h (fun x=>s*f x+t*g x):=symmetric G _ _
           _ = _ :=by rw[linR,scaleR,symmetric G h f,symmetric G h g]
    rw[linR,scaleR,left f,left g,symmetric G g f];ring
  have mono_plan {V:Type} [Fintype V] {G:SimpleGraph V}[DecidableRel G.Adj]{n l m:ℚ}(h:halfPlan G n l)(hm:l≤ m):halfPlan G n m:=by
    obtain ⟨p,hb,hs,hq⟩:=h;exact ⟨p,hb,hs,hq.trans hm⟩
  have add_shore {V:Type} [DecidableEq V] (S C:Finset V)(disj:Disjoint S C)(f:V→ℚ)
      (floor:∀x,0≤ f x)(cap:∀x,f x≤ mark C x):
      ∀x,0≤ mark S x+f x ∧ mark S x+f x≤1:=by
    intro x;have flo:=floor x;have top:=cap x
    by_cases xs:x∈S
    · have xc:x∉C:=fun h=>Finset.disjoint_left.mp disj xs h
      simp[mark,xc] at top;have hx:f x=0:=le_antisymm top flo;simp[mark,xs,hx]
    · by_cases xc:x∈C <;> simp[mark,xc] at top <;> simp[mark,xs,flo] <;> linarith
  have nzmark {V:Type} [DecidableEq V] (S:Finset V)(x:V):0≤ mark S x:=by by_cases h:x∈S <;> simp[mark,h]
  have shore_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(disj:Disjoint A C)(f:V→ℚ)
      (lo:∀x,0≤ f x)(hi:∀x,f x≤ mark C x)(n:ℚ)(mass:(A.card:ℚ)+(∑x:V,f x)=n/2):
      halfPlan G n (energy G (mark A) (mark A)/2+energy G (mark A) f+energy G f f/2):=by
    refine ⟨fun x=>mark A x+f x,add_shore A C disj f lo hi,?_,?_⟩
    · rwa[sum_add_distrib,sum_mark]
    · have q:=quadratic G (mark A) f 1
      simp only[one_mul,one_pow,mul_one]at q;linarith
  have least_plan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj]{n l₁ l₂ l₃ u k:ℚ}
      (p₁:halfPlan G n l₁)(p₂:halfPlan G n l₂)(p₃:halfPlan G n l₃)
      (k₀:0≤ k)(k₁:0≤1-k)(bd:k*l₁+(1-k)*((l₂+l₃)/2)≤ u):halfPlan G n u:=by
    by_cases h:l₁≤ u
    · exact mono_plan p₁ h
    by_cases h₂:l₂≤ u
    · exact mono_plan p₂ h₂
    by_cases h₃:l₃≤ u
    · exact mono_plan p₃ h₃
    have t:min l₁ ((l₂+l₃)/2)>u:=lt_min (by linarith) (by linarith)
    have x:=mul_le_mul_of_nonneg_left (min_le_left l₁ ((l₂+l₃)/2)) k₀
    have y:=mul_le_mul_of_nonneg_left (min_le_right l₁ ((l₂+l₃)/2)) k₁
    exfalso;linarith only[t,x,y,bd]
  exact ⟨@sum_extend, @energy_extend, @all_budget, @away, @scaleR, @mixCost, @mono_plan, @add_shore, @nzmark, @shore_plan, @least_plan⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part3 :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let extend {V:Type} [DecidableEq V] (C:Finset V)(f:(↥C)→ℚ)(x:V):ℚ:=if h:x∈C then f ⟨x,h⟩ else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let av (k a b c:ℚ) := 2*k*a+(1-2*k)*((b+c)/2);
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (_d:Disjoint A C) (_Ia:energy G (mark A) (mark A)=0) (_ac:∀x∈A,∀y∈C,¬G.Adj x y) (z:V→ℚ) (_nz:∀x,0≤ z x) (_cap:∀x,z x≤ mark C x) (_mass:(∑x:V,z x)=(C.card:ℚ)/2) (n k:ℚ) (_k0:0≤ k) (_k1:k≤1) (_ma:(A.card:ℚ)+k*(C.card:ℚ)/2=n/2), halfPlan G n (k^2*(energy G z z/2))) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (_Is:energy G (mark S) (mark S)=0) (n:ℚ) (_npos:0<n) (_big:n/2≤ S.card), halfPlan G n 0) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:Finset V) (f:(↥C)→ℚ) (_box:∀x,0≤ f x ∧ f x≤1) (_mass:(∑x:↥C,f x)=(C.card:ℚ)/2), ∃ z w:V→ℚ,(∀x,0≤ z x) ∧ (∀x,0≤ w x) ∧ (∀x,z x+w x=mark C x) ∧
       (∑x:V,z x)=(C.card:ℚ)/2 ∧ (∑x:V,w x)=(C.card:ℚ)/2 ∧
       energy G z z≤ energy G w w ∧ energy G z z≤ energy (G.induce (C:Set V)) f f) ∧
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ)) := by
  intro mark energy extend halfPlan av
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.1
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.1
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.2.1
  have sum_extend : ∀ {V:Type} [Fintype V] [DecidableEq V] (C:Finset V) (f:(↥C)→ℚ), (∑x:V,extend C f x)=∑x:↥C,f x := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).1
  have energy_extend : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:Finset V) (f g:(↥C)→ℚ), energy G (extend C f) (extend C g)=energy (G.induce (C:Set V)) f g := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.1
  have away : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (f:V→ℚ) (_support:∀x,x∉C→ f x=0) (_ac:∀x∈A,∀y∈C,¬G.Adj x y), energy G (mark A) f=0 := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.1
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.1
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.2.1
  have shore_plan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (_disj:Disjoint A C) (f:V→ℚ) (_lo:∀x,0≤ f x) (_hi:∀x,f x≤ mark C x) (n:ℚ) (_mass:(A.card:ℚ)+(∑x:V,f x)=n/2), halfPlan G n (energy G (mark A) (mark A)/2+energy G (mark A) f+energy G f f/2) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.2.2.2.2.1
  have small_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](A C:Finset V)(d:Disjoint A C)
      (Ia:energy G (mark A) (mark A)=0)(ac:∀x∈A,∀y∈C,¬G.Adj x y)
      (z:V→ℚ)(nz:∀x,0≤ z x)(cap:∀x,z x≤ mark C x)(mass:(∑x:V,z x)=(C.card:ℚ)/2)
      (n k:ℚ)(k0:0≤ k)(k1:k≤1)(ma:(A.card:ℚ)+k*(C.card:ℚ)/2=n/2):
      halfPlan G n (k^2*(energy G z z/2)):=by
    let v:V→ℚ:=fun x=>k*z x
    have v0 (x:V):0≤ v x:=mul_nonneg k0 (nz x)
    have v1 (x:V):v x≤ mark C x:=(show k*z x≤ z x by simpa only[one_mul] using mul_le_mul_of_nonneg_right k1 (nz x)).trans (cap x)
    have av:=away G A C v (by
      intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
    have pp:=shore_plan G A C d v v0 v1 n (by dsimp[v];rw[←mul_sum,mass];linarith)
    have vv:energy G v v=k^2*energy G z z:=by
      dsimp[v];rw[scaleR,symmetric G (fun x=>k*z x) z,scaleR];ring
    rw[Ia,av,vv]at pp;apply mono_plan pp;ring_nf;rfl
  have large_plan {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V)
      (Is:energy G (mark S) (mark S)=0)(n:ℚ)(npos:0<n)(big:n/2≤ S.card):halfPlan G n 0:=by
    let k:ℚ:=(n/2)/(S.card:ℚ)
    have sc:0<(S.card:ℚ):=by linarith
    have k0:0≤ k:=div_nonneg (by linarith) sc.le
    have k1:k≤1:=(div_le_one sc).2 big
    refine ⟨fun x=>k*mark S x,fun x=>by by_cases hx:x∈S <;> simp[mark,hx,k0,k1],?_,?_⟩
    · rw[←mul_sum,sum_mark];exact div_mul_cancel₀ _ sc.ne'
    · rw[scaleR,symmetric G (fun x=>k*mark S x) (mark S),scaleR,Is];ring_nf;rfl
  have complementary {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V)[DecidableRel G.Adj](C:Finset V)(f:(↥C)→ℚ)
      (box:∀x,0≤ f x ∧ f x≤1)(mass:(∑x:↥C,f x)=(C.card:ℚ)/2):
      ∃ z w:V→ℚ,(∀x,0≤ z x) ∧ (∀x,0≤ w x) ∧ (∀x,z x+w x=mark C x) ∧
         (∑x:V,z x)=(C.card:ℚ)/2 ∧ (∑x:V,w x)=(C.card:ℚ)/2 ∧
         energy G z z≤ energy G w w ∧ energy G z z≤ energy (G.induce (C:Set V)) f f:=by
    let z:=extend C f
    let w:=extend C (fun x=>1-f x)
    have nz(x:V):0≤ z x:=by dsimp[z,extend];split <;> rename_i h;exact (box _).1;rfl
    have nw(x:V):0≤ w x:=by dsimp[w,extend];split <;> rename_i h;linarith [(box ⟨x,h⟩).2];rfl
    have total(x:V): z x+w x=mark C x:=by by_cases h:x∈C <;> simp[z,w,extend,mark,h]
    have mz:(∑x:V,z x)=(C.card:ℚ)/2:=by dsimp[z];rwa[sum_extend]
    have mw:(∑x:V,w x)=(C.card:ℚ)/2:=by
      dsimp[w];rw[sum_extend C (fun y=>1-f y),sum_sub_distrib,mass];simp;ring
    have eg:energy G z z=energy (G.induce (C:Set V)) f f:=energy_extend G C f f
    by_cases ch:energy G z z≤ energy G w w
    · exact ⟨z,w,nz,nw,total,mz,mw,ch,eg.le⟩
    · have c₂:energy G w w≤ energy G z z:=by linarith
      exact ⟨w,z,nw,nz,fun x=>by rw[add_comm];exact total x,mw,mz,c₂,c₂.trans eg.le⟩
  have totalEnergy {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
      energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := by
    have wu : (fun (_:V)=>(1:ℚ))=mark (univ:Finset V) := by funext x;simp [mark]
    rw[wu,count]
    have z : (∑ x : V, #(univ.filter (G.Adj x))) = 2 * G.edgeSet.ncard := by
      simp_rw [←G.neighborFinset_eq_filter,G.card_neighborFinset_eq_degree]
      rw[←G.coe_edgeFinset,Set.ncard_coe_finset];exact G.sum_degrees_eq_twice_card_edges
    exact_mod_cast z
  have qpos {V : Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (p:V→ℚ)(h:∀x,0≤ p x):
      0 ≤ energy G p p := by
    unfold energy;apply sum_nonneg;intro x _; apply sum_nonneg;intro y _;split_ifs
    · exact mul_nonneg (h x) (h y)
    · rfl
  exact ⟨@small_plan, @large_plan, @complementary, @totalEnergy⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part4 :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let fee (k:ℚ):ℚ := max (1-2*k) (2*k+2*k^2*(1-2*k));
  let av (k a b c:ℚ) := 2*k*a+(1-2*k)*((b+c)/2);
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] {n L:ℚ} (_p:halfPlan H n L), halfPlan G n (L+(G.edgeSet\H.edgeSet).ncard)) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (a:ℚ) (_deg:∀x,(H.degree x:ℚ)≤ a), halfPlan G (Fintype.card V) (a*Fintype.card V/8+((G.edgeSet\H.edgeSet).ncard:ℚ)/4)) ∧
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (A B C:Finset V) (_dAB:Disjoint A B) (_dA:Disjoint A C) (_dB:Disjoint B C) (_Ia:energy H (mark A) (mark A)=0) (_Ib:energy H (mark B) (mark B)=0) (_ac:∀x∈A,∀y∈C,¬H.Adj x y) (z w:V→ℚ) (_nz:∀x,0≤ z x) (_nw:∀x,0≤ w x) (_tot:∀x,z x+w x=mark C x) (_mz:(∑x:V,z x)=(C.card:ℚ)/2) (_mw:(∑x:V,w x)=(C.card:ℚ)/2) (n k bound:ℚ) (_k0:0≤ k) (_s0:0≤1-2*k) (_ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2) (_mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2) (_degree:energy H (mark B) (mark C)+energy H (mark C) (mark C)≤ bound*(C.card:ℚ)) (_cheap:energy H z z≤ energy H w w), halfPlan G n (4*k^2*(energy H z z/2)+(1-2*k)*k*bound*(C.card:ℚ)
       +fee k*((G.edgeSet\H.edgeSet).ncard:ℚ))) := by
  intro mark energy halfPlan fee av
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.1
  have symmetric : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ), energy G f g=energy G g f := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.1
  have linR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g h:V→ℚ) (s:ℚ), energy G f (fun x=>g x+s*h x)=energy G f g+s*energy G f h := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.1
  have quadratic : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G (fun x=>f x+s*g x) (fun x=>f x+s*g x)=
        energy G f f+2*s*energy G f g+s^2*energy G g g := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.1
  have all_budget : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ℚ) (a:ℚ) (_nf:∀v,0≤ f v) (_deg:∀v,(G.degree v:ℚ)≤ a), energy G f (fun _=>1)≤ a*∑x:V,f x := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.1
  have away : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (f:V→ℚ) (_support:∀x,x∉C→ f x=0) (_ac:∀x∈A,∀y∈C,¬G.Adj x y), energy G (mark A) f=0 := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.1
  have scaleR : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s:ℚ), energy G f (fun x=>s*g x)=s*energy G f g := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.1
  have add_shore : ∀ {V:Type} [DecidableEq V] (S C:Finset V) (_disj:Disjoint S C) (f:V→ℚ) (_floor:∀x,0≤ f x) (_cap:∀x,f x≤ mark C x), ∀x,0≤ mark S x+f x ∧ mark S x+f x≤1 := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.2.2.1
  have least_plan : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] {n l₁ l₂ l₃ u k:ℚ} (_p₁:halfPlan G n l₁) (_p₂:halfPlan G n l₂) (_p₃:halfPlan G n l₃) (_k₀:0≤ k) (_k₁:0≤1-k) (_bd:k*l₁+(1-k)*((l₂+l₃)/2)≤ u), halfPlan G n u := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.2.2.2.2.2
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part3).2.2.2
  have avNonneg {k a b c:ℚ}(hk:0≤ k)(hs:0≤1-2*k)(ha:0≤ a)(hb:0≤ b)(hc:0≤ c) : 0≤ av k a b c :=
    add_nonneg (mul_nonneg (by linarith) ha) (mul_nonneg hs (by linarith))
  have avSum {V:Type} [Fintype V] (k:ℚ)(a b c:V→ℚ):
      av k (∑x,a x) (∑x,b x) (∑x,c x) =∑x,av k (a x) (b x) (c x) := by
    have e (x y z:ℚ):av k x y z=(2*k)*x+((1-2*k)/2)*y+((1-2*k)/2)*z:=by unfold av;ring
    simp only[e,Finset.mul_sum,Finset.sum_add_distrib]
  have avDegree {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (k:ℚ)(a b c:V→ℚ):
      av k (energy G a a) (energy G b b) (energy G c c) =
        ∑x:V, ∑y:V, if G.Adj x y then av k (a x*a y) (b x*b y) (c x*c y) else 0 := by
    unfold energy;rw[avSum];apply sum_congr rfl;intro x _;rw[avSum];apply sum_congr rfl;intro y _
    by_cases e:G.Adj x y <;> simp [e,av]
  have editAv {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
   (k θ:ℚ)(a b c:V→ℚ)(hk:0≤ k)(hs:0≤1-2*k)(nA:∀x,0≤ a x)(nB:∀x,0≤ b x)(nC:∀x,0≤ c x)
   (exposure:∀x y,av k (a x*a y) (b x*b y) (c x*c y)≤θ) :
   av k (energy G a a/2) (energy G b b/2) (energy G c c/2) ≤
     av k (energy H a a/2) (energy H b b/2) (energy H c c/2)+θ*((G.edgeSet\H.edgeSet).ncard:ℚ) := by
   classical
   let F:=G\H
   let hxy(x y:V):=av k (a x*a y) (b x*b y) (c x*c y)
   have d(x y:V):(if G.Adj x y then hxy x y else 0)≤(if H.Adj x y then hxy x y else 0)+
        (if F.Adj x y then θ else 0):=by
     have z:0≤ hxy x y:=avNonneg hk hs (mul_nonneg (nA x) (nA y)) (mul_nonneg (nB x) (nB y)) (mul_nonneg (nC x) (nC y))
     have ge:=exposure x y
     by_cases g:G.Adj x y <;> by_cases h:H.Adj x y <;> simp [F,SimpleGraph.sdiff_adj,g,h,hxy] at * <;> linarith
   have cnt:(∑x:V,∑y:V,if F.Adj x y then θ else 0) = θ*(2*F.edgeSet.ncard:ℚ):=by
     rw[← totalEnergy F];unfold energy;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl;intro y _
     by_cases f:F.Adj x y <;> simp[f]
   have sm:av k (energy G a a) (energy G b b) (energy G c c)≤
      av k (energy H a a) (energy H b b) (energy H c c)+θ*(2*F.edgeSet.ncard:ℚ):=by
     rw[avDegree,avDegree,←cnt,←sum_add_distrib];apply sum_le_sum;intro x _
     rw[←sum_add_distrib];apply sum_le_sum;intro y _;exact d x y
   have ed:F.edgeSet=G.edgeSet\H.edgeSet:=SimpleGraph.edgeSet_sdiff G H
   rw[ed] at sm;dsimp[av] at *;linarith
  have transfer {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {n L:ℚ} (p:halfPlan H n L):halfPlan G n (L+(G.edgeSet\H.edgeSet).ncard):=by
    obtain ⟨f,box,mass,cost⟩:=p
    have moved:=editAv G H 0 1 f f f (by norm_num) (by norm_num) (fun x=>(box x).1) (fun x=>(box x).1) (fun x=>(box x).1)
      (by intro x y;have h:=mul_le_mul (box x).2 (box y).2 (box y).1 (by norm_num:0≤(1:ℚ));dsimp[av];linarith)
    refine ⟨f,box,mass,?_⟩;dsimp[av] at moved;linarith
  have uniform {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
      (a:ℚ)(deg:∀x,(H.degree x:ℚ)≤ a):
      halfPlan G (Fintype.card V) (a*Fintype.card V/8+((G.edgeSet\H.edgeSet).ncard:ℚ)/4) :=by
    let f:V→ℚ:=fun _=>1/2
    have hb (x:V):0≤ f x:=by norm_num[f]
    have z:=editAv G H 0 (1/4) f f f (by norm_num) (by norm_num) hb hb hb (by intro x y;norm_num[av,f])
    let g:V→ℚ:=fun _=>1
    have h:=all_budget H g a (fun x=>by norm_num[g]) deg
    have ee:energy H f f = (1/4) * energy H g g:=by
      have eq:f=(fun x=>(1/2:ℚ)*g x):=by funext x;norm_num[f,g]
      rw[eq,scaleR,symmetric H (fun x=>(1/2:ℚ)*g x) g,scaleR];ring
    have sum:(∑x:V,g x)=(Fintype.card V:ℚ):=by simp[g]
    rw[sum]at h; change energy H g g≤_ at h
    refine ⟨f,fun x=>by norm_num[f],by simp [f];ring,?_⟩
    rw[ee]at z;dsimp[av] at z;linarith
  have robustThree {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
   (A B C:Finset V)(dAB:Disjoint A B)(dA:Disjoint A C)(dB:Disjoint B C)
   (Ia:energy H (mark A) (mark A)=0)(Ib:energy H (mark B) (mark B)=0)(ac:∀x∈A,∀y∈C,¬H.Adj x y)
   (z w:V→ℚ)(nz:∀x,0≤ z x)(nw:∀x,0≤ w x)(tot:∀x,z x+w x=mark C x)
   (mz:(∑x:V,z x)=(C.card:ℚ)/2)(mw:(∑x:V,w x)=(C.card:ℚ)/2)
   (n k bound:ℚ)(k0:0≤ k)(s0:0≤1-2*k)
   (ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2)
   (mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2)
   (degree:energy H (mark B) (mark C)+energy H (mark C) (mark C)≤ bound*(C.card:ℚ))
   (cheap:energy H z z≤ energy H w w):
   halfPlan G n (4*k^2*(energy H z z/2)+(1-2*k)*k*bound*(C.card:ℚ)
         +fee k*((G.edgeSet\H.edgeSet).ncard:ℚ)) := by
   let s:=1-2*k
   have s1:s≤1:=by dsimp[s];linarith
   let v:V→ℚ:=fun x=>z x+s*w x
   let P:V→ℚ:=fun x=>mark A x+v x
   let Q(f:V→ℚ)(x:V):ℚ:=mark B x+2*k*f x
   have v0 (x:V):0≤ v x:=add_nonneg (nz x) (mul_nonneg s0 (nw x))
   have v1 (x:V):v x≤ mark C x:=by dsimp[v];nlinarith only[tot x,mul_le_mul_of_nonneg_right s1 (nw x)]
   have Pb:∀x,0≤ P x ∧ P x≤1:=add_shore A C dA v v0 v1
   have Pm:(∑x:V,P x)=n/2:=by dsimp[P,v];rw[sum_add_distrib,sum_mark,sum_add_distrib,←mul_sum,mz,mw];dsimp[s];nlinarith only[ma]
   have Qb (f g:V→ℚ)(nf:∀x,0≤ f x)(ng:∀x,0≤ g x)(eq:∀x,f x+g x=mark C x):∀x,0≤ Q f x ∧ Q f x≤1:=by
     apply add_shore B C dB (fun x=>2*k*f x) (fun x=>mul_nonneg (by linarith) (nf x))
     intro x;have bd:=mul_le_mul_of_nonneg_right (show 2*k≤1 by linarith) (nf x)
     linarith only[eq x,ng x,bd]
   have Qm (f:V→ℚ)(mf:(∑x:V,f x)=(C.card:ℚ)/2):(∑x:V,Q f x)=n/2:=by
     dsimp[Q];rw[sum_add_distrib,sum_mark,←mul_sum,mf];linarith only[mb]
   have Qz:=Qb z w nz nw tot
   have Qw:=Qb w z nw nz (fun x=>by rw[add_comm];exact tot x)
   have av0:=away H A C v (by
     intro x h;have h₁:=v0 x;have h₂:=v1 x;simp[mark,h]at h₂;linarith) ac
   have cp:energy H P P/2=energy H v v/2:=by
     have h:=quadratic H (mark A) v 1
     simp only[one_mul,one_pow,mul_one,Ia,av0,zero_add,mul_zero] at h
     change energy H (fun x=>mark A x+v x) (fun x=>mark A x+v x)/2=_
     rw[h]
   have cq (f:V→ℚ):
       energy H (Q f) (Q f)/2=2*k*energy H (mark B) f+(2*k)^2*(energy H f f/2):=by
     have h:=quadratic H (mark B) f (2*k)
     change energy H (fun x=>mark B x+2*k*f x) (fun x=>mark B x+2*k*f x)/2=_
     rw[h,Ib];ring
   have total:(fun x=>z x+1*w x)=mark C:=by funext x;simpa only[one_mul] using tot x
   have q:=linR H (mark B) z w 1
   have r:=quadratic H z w 1
   rw[total] at q r
   have vg:=quadratic H z w s
   change energy H v v=_ at vg
   have cost:av k (energy H P P/2) (energy H (Q z) (Q z)/2) (energy H (Q w) (Q w)/2)≤
        4*k^2*(energy H z z/2)+(1-2*k)*k*bound*(C.card:ℚ):=by
     have h:=policies (e:=energy H z z/2) (f:=energy H w w/2)
        (r:=energy H (mark C) (mark C)/2) (q:=energy H (mark B) (mark C))
        (a:=bound) (c:=C.card) k0 s0 (by linarith) (by linarith)
     simp only[one_mul,one_pow,mul_one] at q r
     rw[q,r] at h;rw[cp,cq,cq,vg];dsimp[av,s]
     ring_nf at h ⊢;exact h
   have vuniv(x:V):mark C x≤1:=by by_cases h:x∈C <;> simp [mark,h]
   have pbound(x y:V):P x*P y≤1:=(mul_le_mul (Pb x).2 (Pb y).2 (Pb y).1 (by norm_num:0≤(1:ℚ))).trans_eq (one_mul _)
   have exposed(x y:V):av k (P x*P y) (Q z x*Q z y) (Q w x*Q w y)≤ fee k:=by
     have R₀:1-2*k≤ fee k:=le_max_left _ _
     have R₁:2*k+2*k^2*(1-2*k)≤ fee k:=le_max_right _ _
     have ze (x:V)(xb:x∈B):P x=0:=by
       have xa:x∉A:=fun h=>Finset.disjoint_left.mp dAB h xb
       have xc:x∉C:=fun h=>Finset.disjoint_left.mp dB xb h
       have t:=v1 x;simp[mark,xc] at t
       have vv:v x=0:=le_antisymm t (v0 x);simp[P,mark,xa,vv]
     have b1:=mul_le_mul (Qz x).2 (Qz y).2 (Qz y).1 (by norm_num:0≤(1:ℚ))
     have b2:=mul_le_mul (Qw x).2 (Qw y).2 (Qw y).1 (by norm_num:0≤(1:ℚ))
     by_cases bb:x∈B ∨ y∈B
     · have zz:P x*P y=0:=by rcases bb with h|h;rw[ze x h,zero_mul];rw[ze y h,mul_zero]
       rw[zz];dsimp[av]
       exact le_trans (by nlinarith only[mul_le_mul_of_nonneg_left (show (Q z x*Q z y+Q w x*Q w y)/2≤1 by linarith only[b1,b2]) s0]: _≤1-2*k) R₀
     · push Not at bb
       have zy:z y≤1:=by linarith only[tot y,nw y,vuniv y]
       have wy:w y≤1:=by linarith only[tot y,nz y,vuniv y]
       have zw:z x*z y+w x*w y≤1:=by
         linarith only[mul_le_mul_of_nonneg_left zy (nz x),mul_le_mul_of_nonneg_left wy (nw x),tot x,vuniv x]
       have hq:Q z x*Q z y+Q w x*Q w y=(2*k)^2*(z x*z y+w x*w y):=by
         simp [Q,mark,bb.1,bb.2];ring
       dsimp[av];rw[hq];apply le_trans _ R₁
       have hzw:=mul_le_mul_of_nonneg_left zw (sq_nonneg (2*k))
       nlinarith only[mul_le_mul_of_nonneg_left (pbound x y) (show 0≤2*k by linarith),mul_le_mul_of_nonneg_left hzw s0]
   have move:=editAv G H k (fee k) P (Q z) (Q w) k0 s0 (fun x=>(Pb x).1) (fun x=>(Qz x).1) (fun x=>(Qw x).1) exposed
   apply least_plan G (k:=2*k) (l₁:=energy G P P/2) (l₂:=energy G (Q z) (Q z)/2) (l₃:=energy G (Q w) (Q w)/2)
     ⟨P,Pb,Pm,le_rfl⟩ ⟨Q z,Qz,Qm z mz,le_rfl⟩ ⟨Q w,Qw,Qm w mw,le_rfl⟩ (by linarith) s0
   exact move.trans (add_le_add cost le_rfl)
  exact ⟨@transfer, @uniform, @robustThree⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part5 :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let two {V:Type} (G:SimpleGraph V)(v:V):Set V:={y|∃x,G.Adj v x ∧ G.Adj x y};
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let noShort  {V:Type}(G:SimpleGraph V):Prop:=
   (∀v x y,G.Adj v x→ G.Adj v y→¬G.Adj x y) ∧
   (∀a b c d e,G.Adj a b→ G.Adj b c→ G.Adj c d→ G.Adj d e→¬G.Adj e a);
  let fee (k:ℚ):ℚ := max (1-2*k) (2*k+2*k^2*(1-2*k));
  let gap (n a x y:ℚ):ℚ:=4*y*(n-y)*(n-x-y)-122*a*(n/2-y)*(y-x);
  let admissible (n a x y:ℚ):Prop:=n/2≤ x ∨ n/2≤ y ∨ y≤ x ∨ 0≤ gap n a x y;
  let noSeven {V:Type}(G:SimpleGraph V):Prop:= noShort G ∧
    ∀v x y z d e f,G.Adj v x→G.Adj x y→G.Adj y z→G.Adj z d→G.Adj d e→G.Adj e f→¬G.Adj f v;
  let three {V:Type}(G:SimpleGraph V)(v:V):Set V:={y|∃j∈two G v,G.Adj j y};
  let unlinked {V:Type}(G:SimpleGraph V)(S:Finset V):Prop:=∀x∈S,∀y∈S,¬G.Adj x y;
  (∀ (N:ℕ), ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
    Fintype.card V=N→noSeven G→halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/122)) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_sh:noSeven G), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 122*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2) ∧
  (∀ {V:Type} (H:SimpleGraph V) (_girth:∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length), noSeven H) := by
  intro mark energy two halfPlan noShort fee gap admissible noSeven three unlinked
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.2.2.1
  have maxbound : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B C:Finset V) (_hd:∀x∈C,G.degree x≤ A.card) (_hBC:Disjoint B C), energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.2.2.2
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.2.1
  have small_plan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (_d:Disjoint A C) (_Ia:energy G (mark A) (mark A)=0) (_ac:∀x∈A,∀y∈C,¬G.Adj x y) (z:V→ℚ) (_nz:∀x,0≤ z x) (_cap:∀x,z x≤ mark C x) (_mass:(∑x:V,z x)=(C.card:ℚ)/2) (n k:ℚ) (_k0:0≤ k) (_k1:k≤1) (_ma:(A.card:ℚ)+k*(C.card:ℚ)/2=n/2), halfPlan G n (k^2*(energy G z z/2)) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part3).1
  have large_plan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (_Is:energy G (mark S) (mark S)=0) (n:ℚ) (_npos:0<n) (_big:n/2≤ S.card), halfPlan G n 0 := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part3).2.1
  have complementary : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:Finset V) (f:(↥C)→ℚ) (_box:∀x,0≤ f x ∧ f x≤1) (_mass:(∑x:↥C,f x)=(C.card:ℚ)/2), ∃ z w:V→ℚ,(∀x,0≤ z x) ∧ (∀x,0≤ w x) ∧ (∀x,z x+w x=mark C x) ∧
           (∑x:V,z x)=(C.card:ℚ)/2 ∧ (∑x:V,w x)=(C.card:ℚ)/2 ∧
           energy G z z≤ energy G w w ∧ energy G z z≤ energy (G.induce (C:Set V)) f f := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part3).2.2.1
  have robustThree : ∀ {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (A B C:Finset V) (_dAB:Disjoint A B) (_dA:Disjoint A C) (_dB:Disjoint B C) (_Ia:energy H (mark A) (mark A)=0) (_Ib:energy H (mark B) (mark B)=0) (_ac:∀x∈A,∀y∈C,¬H.Adj x y) (z w:V→ℚ) (_nz:∀x,0≤ z x) (_nw:∀x,0≤ w x) (_tot:∀x,z x+w x=mark C x) (_mz:(∑x:V,z x)=(C.card:ℚ)/2) (_mw:(∑x:V,w x)=(C.card:ℚ)/2) (n k bound:ℚ) (_k0:0≤ k) (_s0:0≤1-2*k) (_ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2) (_mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2) (_degree:energy H (mark B) (mark C)+energy H (mark C) (mark C)≤ bound*(C.card:ℚ)) (_cheap:energy H z z≤ energy H w w), halfPlan G n (4*k^2*(energy H z z/2)+(1-2*k)*k*bound*(C.card:ℚ)
           +fee k*((G.edgeSet\H.edgeSet).ncard:ℚ)) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part4).2.2
  have nineCone (a b c t:ℚ)(ha:0≤ a)(hb:0≤ b)(hc:0≤ c)(ht:0≤ t):
      0≤2*gap (2*(a+b+c+t)) a a (a+b)+5*gap (2*(a+b+c+t)) a (a+b) (a+b+c) := by
    have cert: 0≤
      163102970*a*((2)*c + (-3)*t)^2 +
      3573923355*b*((2)*c + (-3)*t)^2 +
      18633492*a*((1)*b + (-3)*c + (2)*t)^2 +
      8533627620*a*((1)*b + (-3)*c + (3)*t)^2 +
      854355858*a*((1)*b + (2)*c + (-3)*t)^2 +
      153080811*b*((2)*b + (-3)*t)^2 +
      106319170*a*((3)*b + (-2)*c)^2 +
      293588334*b*((3)*b + (-2)*t)^2 +
      443427870*b*((1)*a + (-3)*c)^2 +
      5380692380*b*((1)*a + (-3)*t)^2 +
      3076274500*c*((1)*a + (-3)*t)^2 +
      321187750*b*((1)*a + (3)*b + (-3)*c + (-3)*t)^2 +
      1328808000*c*((2)*a + (-3)*b + (-3)*c)^2 +
      1644786000*t*((2)*a + (-3)*b + (-3)*c)^2 +
      4908660264*t*((2)*a + (-3)*b + (-2)*c)^2 +
      2900846000*c*((2)*a + (-3)*b + (-3)*t)^2 +
      850999500*c*((3)*a + (-3)*b + (-2)*c + (-3)*t)^2 +
      1867041216*t*((3)*a + (-2)*b + (-3)*c)^2 :=by positivity
    dsimp[gap]
    linear_combination (1/768163500:ℚ)*cert
  have nineChoice {n a b d:ℚ}(ha:0≤ a)(ab:a≤ b)(bd:b≤ d)(dn:d≤ n/2):
      0≤ gap n a a b ∨ 0≤ gap n a b d :=by
    have h:=nineCone a (b-a) (d-b) (n/2-d) ha (sub_nonneg.mpr ab) (sub_nonneg.mpr bd) (sub_nonneg.mpr dn)
    have e0:2*(a+(b-a)+(d-b)+(n/2-d))=n:=by ring
    have e1:a+(b-a)=b:=by ring
    have e2:b+(d-b)=d:=by ring
    rw[e0,e1,e2] at h
    by_cases q:0≤ gap n a a b
    · exact Or.inl q
    · exact Or.inr (by linarith)
  have nineGlue {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj]
   (U A B C:Finset V)(dAB:Disjoint A B)(dA:Disjoint A C)(dB:Disjoint B C)
   (Ia:energy G (mark A) (mark A)=0)(Ib:energy G (mark B) (mark B)=0)
   (ac:∀x∈A,∀y∈C,¬G.Adj x y)(sz:A.card+B.card+C.card=Fintype.card V)
   (dg:∀x,G.degree x≤ U.card)(nn:0<Fintype.card V)
   (rec:halfPlan (G.induce (C:Set V)) C.card ((C.card:ℚ)^2/122))
   (good:admissible (Fintype.card V) U.card A.card B.card):
   halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/122) := by
   let n:ℚ:=Fintype.card V
   have n0:0<n:=by dsimp[n];exact_mod_cast nn
   by_cases ba:n/2≤ A.card
   · exact mono_plan (large_plan G A Ia n n0 ba) (by positivity)
   by_cases bb:n/2≤ B.card
   · exact mono_plan (large_plan G B Ib n n0 bb) (by positivity)
   obtain ⟨f,box,mf,cf⟩:=rec
   obtain ⟨z,w,nz,nw,total,mz,mw,cheap,cmp⟩:=complementary G C f box mf
   let e:=energy G z z/2
   have eb:e≤(C.card:ℚ)^2/122:=(div_le_div_of_nonneg_right cmp (by norm_num)).trans cf
   let u:=n/2-(A.card:ℚ)
   let t:=n/2-(B.card:ℚ)
   have hu:0<u:=sub_pos.mpr (lt_of_not_ge ba)
   have ht:0<t:=sub_pos.mpr (lt_of_not_ge bb)
   have eq:(A.card:ℚ)+B.card+C.card=n:=by dsimp[n];exact_mod_cast sz
   have cs:(C.card:ℚ)=u+t:=by dsimp[u,t];linarith
   have cp:(0:ℚ)<C.card:=by linarith
   by_cases h:u≤ t
   · let k:=2*u/(C.card:ℚ)
     have k0:0≤ k:=div_nonneg (by positivity) cp.le
     have k1:k≤1:=(div_le_one cp).2 (by linarith)
     have kc:k*(C.card:ℚ)=2*u:=div_mul_cancel₀ _ cp.ne'
     have p:=small_plan G A C dA Ia ac z nz (fun x=>by linarith only[total x,nw x]) mz n k k0 k1
        (by dsimp[u] at kc;linarith)
     apply mono_plan p
     have shr:2*u≤ n:=by
       have ha:(0:ℚ)≤ A.card:=by positivity
       dsimp[u];linarith only[ha]
     change k^2*e≤ n^2/122
     calc _ ≤ k^2*((C.card:ℚ)^2/122):=mul_le_mul_of_nonneg_left eb (sq_nonneg _)
          _ = (k*(C.card:ℚ))^2/122:=by ring
          _ = (2*u)^2/122:=by rw[kc]
          _ ≤ _:=div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) shr 2) (by norm_num)
   · have ab:¬(B.card:ℚ)≤ A.card:=by dsimp[u,t] at h;linarith
     have gc:0≤ gap n U.card A.card B.card:=by
       rcases good with g|g|g|g
       · exact (ba g).elim
       · exact (bb g).elim
       · exact (ab g).elim
       · exact g
     let k:=t/(C.card:ℚ)
     have kp:k*(C.card:ℚ)=t:=div_mul_cancel₀ _ cp.ne'
     have k0:0≤ k:=div_nonneg ht.le cp.le
     have kh:k≤1/2:=(div_le_iff₀ cp).2 (by linarith)
     have s0:0≤1-2*k:=by linarith
     have ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2:=by dsimp[u,t] at cs kp;nlinarith only[cs,kp]
     have mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2:=by dsimp[t] at kp;linarith
     have fixed:=robustThree G G A B C dAB dA dB Ia Ib ac z w nz nw total mz mw n k (U.card:ℚ) k0 s0 ma mb (maxbound G U B C (fun x _=>dg x) dB) cheap
     simp only[sdiff_self,Set.bot_eq_empty,Set.ncard_empty,Nat.cast_zero,mul_zero,add_zero] at fixed
     apply mono_plan fixed
     have face:4*k^2*e≤4*t^2/122:=calc
       _≤4*k^2*((C.card:ℚ)^2/122):=mul_le_mul_of_nonneg_left eb (mul_nonneg (by norm_num : (0:ℚ)≤4) (sq_nonneg k))
       _=4*(k*(C.card:ℚ))^2/122:=by ring
       _=_:=by rw[kp]
     have ce:(C.card:ℚ)=n-A.card-B.card:=by linarith only[eq]
     have hq:122*(U.card:ℚ)*t*((B.card:ℚ)-A.card)≤(n^2-4*t^2)*(C.card:ℚ):=by
       dsimp[gap] at gc;rw[ce];dsimp[t];nlinarith only[gc]
     have ds:(1-2*k)*(C.card:ℚ)=(B.card:ℚ)-A.card:=by dsimp[t] at kp; nlinarith only[eq,kp]
     have endgame:4*t^2/122+(U.card:ℚ)*t*(1-2*k)≤ n^2/122:=by
       apply le_of_mul_le_mul_right (a:=(C.card:ℚ)) _ cp
       calc (4*t^2/122+(U.card:ℚ)*t*(1-2*k))*(C.card:ℚ)
             =4*t^2/122*C.card+(U.card:ℚ)*t*((1-2*k)*C.card):=by ring
            _ =4*t^2/122*C.card+(U.card:ℚ)*t*((B.card:ℚ)-A.card):=by rw[ds]
            _ ≤ (n^2/122)*C.card:=by nlinarith only[hq]
     change 4*k^2*e+(1-2*k)*k*(U.card:ℚ)*(C.card:ℚ)≤ n^2/122
     have id1:(1-2*k)*k*(U.card:ℚ)*(C.card:ℚ)=(U.card:ℚ)*t*(1-2*k):=by rw[←kp];ring
     rw[id1];linarith only[face,endgame]
  have fractionNine (N:ℕ) : ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
      Fintype.card V=N→noSeven G→halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/122) := by
   induction N using Nat.strong_induction_on with
   | h N ih =>
     intro V _ _ G _ n short
     classical
     by_cases edge:∃x y,G.Adj x y
     swap
     · have zero (x y:V):¬G.Adj x y:=fun h=>edge ⟨x,y,h⟩
       refine ⟨fun _=>1/2,fun _=>by norm_num,?_,?_⟩
       · simp;ring
       · simp[energy,zero];positivity
     obtain ⟨x,y,xy⟩:=edge
     obtain ⟨v,_,hd⟩:=Finset.exists_max_image (univ:Finset V) (fun u=>G.degree u) ⟨x,mem_univ x⟩
     have maxd(w:V):G.degree w≤ G.degree v:=hd w (mem_univ w)
     let A:=G.neighborFinset v
     let B:Finset V:=(two G v).toFinset
     let D:Finset V:=(three G v).toFinset
     have Ba:A.card=G.degree v:=G.card_neighborFinset_eq_degree _
     have Ia:unlinked G A:=fun x hx y hy => short.1.1 v x y ((G.mem_neighborFinset v x).mp hx) ((G.mem_neighborFinset v y).mp hy)
     have Ib:unlinked G B:=by
       intro i hi j hj ij
       obtain ⟨a,va,ai⟩:i∈two G v:=by simpa only[B,Set.mem_toFinset] using hi
       obtain ⟨b,vb,bj⟩:j∈two G v:=by simpa only[B,Set.mem_toFinset] using hj
       exact short.1.2 v a i j b va ai ij bj.symm vb.symm
     have Id:unlinked G D:=by
       intro i hi j hj ij
       obtain ⟨p,⟨a,va,ap⟩,pi⟩:i∈three G v:=by simpa only[D,Set.mem_toFinset] using hi
       obtain ⟨q,⟨b,vb,bq⟩,qj⟩:j∈three G v:=by simpa only[D,Set.mem_toFinset] using hj
       exact short.2 v a p i j q b va ap pi ij qj.symm bq.symm vb.symm
     have Dab:Disjoint A B:=by
       apply Finset.disjoint_left.mpr
       intro i hi hB
       obtain ⟨j,vj,ji⟩:i∈two G v:=by simpa only[B,Set.mem_toFinset] using hB
       exact short.1.1 v j i vj ((G.mem_neighborFinset v i).mp hi) ji
     have Dbd:Disjoint B D:=by
       apply Finset.disjoint_left.mpr
       intro i hi hj
       obtain ⟨a,va,ai⟩:i∈two G v:=by simpa only[B,Set.mem_toFinset] using hi
       obtain ⟨p,⟨b,vb,bp⟩,pi⟩:i∈three G v:=by simpa only[D,Set.mem_toFinset] using hj
       exact short.1.2 v a i p b va ai pi.symm bp.symm vb.symm
     have abNext:∀i∈A,∀j,G.Adj i j→j∈B:=by
       intro i hi j h; change j∈(two G v).toFinset
       exact Set.mem_toFinset.mpr ⟨i,(G.mem_neighborFinset v i).mp hi,h⟩
     have bdNext:∀i∈B,∀j,G.Adj i j→j∈D:=by
       intro i hi j h;change j∈(three G v).toFinset
       exact Set.mem_toFinset.mpr ⟨i,(Set.mem_toFinset.mp hi),h⟩
     have degx:0<G.degree x:=(G.degree_pos_iff_exists_adj x).mpr ⟨y,xy⟩
     have Apos:0<A.card:=by rw[Ba];exact lt_of_lt_of_le degx (maxd x)
     obtain ⟨w,hw⟩:=Finset.card_pos.mp Apos
     have Bpos:0<B.card:=Finset.card_pos.mpr ⟨v,abNext w hw v ((G.mem_neighborFinset v w).mp hw).symm⟩
     let n':ℚ:=Fintype.card V
     have either:admissible n' A.card A.card B.card ∨ admissible n' A.card B.card D.card:=by
       by_cases h₁:(B.card:ℚ)≤ A.card
       · exact Or.inl (Or.inr (Or.inr (Or.inl h₁)))
       by_cases h₂:(D.card:ℚ)≤ B.card
       · exact Or.inr (Or.inr (Or.inr (Or.inl h₂)))
       by_cases h₃:n'/2≤ D.card
       · exact Or.inr (Or.inr (Or.inl h₃))
       rcases nineChoice (show (0:ℚ)≤ A.card by positivity) (le_of_not_ge h₁)
         (le_of_not_ge h₂) (le_of_not_ge h₃) with q|q
       · exact Or.inl (Or.inr (Or.inr (Or.inr q)))
       · exact Or.inr (Or.inr (Or.inr (Or.inr q)))
     have finish (X Y:Finset V)(disj:Disjoint X Y)(np:0<X.card)(iX:unlinked G X)(iY:unlinked G Y)
        (reach:∀i∈X,∀j,G.Adj i j→j∈Y)(good:admissible n' A.card X.card Y.card):
        halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/122) :=by
       let C:Finset V:=(X∪Y)ᶜ
       have dX:Disjoint X C:=by
         apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_left _ hi)
       have dY:Disjoint Y C:=by
         apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_right _ hi)
       have size:X.card+Y.card+C.card=Fintype.card V:=by
         rw[←card_union_of_disjoint disj];exact Finset.card_add_card_compl _
       have ac:∀i∈X,∀j∈C,¬G.Adj i j:=by
         intro i hi j hj e;exact Finset.disjoint_left.mp dY (reach i hi j e) hj
       have child:noSeven (G.induce (C:Set V)):=⟨⟨fun a b c=>short.1.1 a.val b.val c.val,
         fun a b c d e=>short.1.2 a.val b.val c.val d.val e.val⟩,fun a b c d e f g=>short.2 a.val b.val c.val d.val e.val f.val g.val⟩
       have cv:Fintype.card ((C:Set V))=C.card:=Fintype.card_coe C
       have sm:Fintype.card ((C:Set V))<N:=by omega
       have hsmall:=ih _ sm _ (G.induce (C:Set V)) rfl child
       rw[cv] at hsmall
       exact nineGlue G A X Y C disj dX dY (no_edges G X X iX) (no_edges G Y Y iY) ac size
         (fun w=>Ba.symm ▸ maxd w) (Fintype.card_pos_iff.mpr ⟨v⟩) hsmall good
     rcases either with h|h
     · exact finish A B Dab Apos Ia Ib abNext h
     · exact finish B D Dbd Bpos Ib Id bdNext h
  have oddNine {V:Type}[Fintype V](G:SimpleGraph V)(sh:noSeven G):
   ∃S:Finset V,S.card=Fintype.card V/2 ∧ 122*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 :=by
   classical
   obtain ⟨p,box,mass,cost⟩:=fractionNine (Fintype.card V) V G rfl sh
   obtain ⟨S,sz,le⟩:=round_to G p ((Fintype.card V:ℚ)^2/122) (by positivity) box mass.ge
      (show energy G p p≤2*((Fintype.card V:ℚ)^2/122) by linarith)
   exact ⟨S,sz,by exact_mod_cast (show (122:ℚ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℚ)^2 by linarith)⟩
  have noSevenOfOddGirth {V:Type}(H:SimpleGraph V)
   (girth:∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length):noSeven H:=by
   constructor
   · constructor
     · intro v x y vx vy xy
       let w:H.Walk v v:=.cons vx (.cons xy (.cons vy.symm .nil))
       have h:=girth v w (show Odd 3 from ⟨1,rfl⟩)
       change 9≤3 at h;omega
     · intro a b c d e ab bc cd de ea
       let w:H.Walk a a:=.cons ab (.cons bc (.cons cd (.cons de (.cons ea .nil))))
       have h:=girth a w (show Odd 5 from ⟨2,rfl⟩)
       change 9≤5 at h;omega
   · intro a b c d e f g ab bc cd de ef fg ga
     let w:H.Walk a a:=.cons ab (.cons bc (.cons cd (.cons de (.cons ef (.cons fg (.cons ga .nil))))))
     have h:=girth a w (show Odd 7 from ⟨3,rfl⟩)
     change 9≤7 at h;omega
  exact ⟨@fractionNine, @oddNine, @noSevenOfOddGirth⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part6 :
  let exposedPoly (n a x y:ℚ)(j:Bool):ℚ:=
    let c:=n-x-y
    let t:=n/2-y
    let d:=y-x
    122*71*n^2*c^3-50*71*4*t^2*c^3-50*122*71*a*t*d*c^2
     -50*122*n^2*(if j then 2*t*c^2+2*t^2*d else d*c^2);
  let firstPoly(h b c t:ℚ)(j:Bool):ℚ:=
    let a:=h+b+c+t
    exposedPoly (2*(a+3*b+3*c+3*t)) a a (a+3*b) j;
  let secondPoly(h b c t:ℚ)(j:Bool):ℚ:=
    let a:=h+b+c+t
    exposedPoly (2*(a+3*b+3*c+3*t)) a (a+3*b) (a+3*b+3*c) j;
  (∀ (h b c t:ℚ) (_h0:0≤ h) (_b0:0≤ b) (_c0:0≤ c) (_t0:0≤ t), (0≤ firstPoly h b c t false ∧ 0≤ firstPoly h b c t true) ∨
 (0≤ secondPoly h b c t false ∧ 0≤ secondPoly h b c t true)) := by
  intro exposedPoly firstPoly secondPoly
  have firstPure (h b c t:ℚ)(hh:0≤ h)(hb:0≤ b)(hc:0≤ c)(ht:0≤ t):
   0≤ firstPoly h b c t false := by
    have cert: 0≤
      89640877836621667974*b*c*t*((2)*c + (3)*t)^2 +
      55626418264354899056*b*t*t*((2)*c + (3)*t)^2 +
      496226518085970049600*b*c*c*((3)*c + (2)*t)^2 +
      1242956754057986120406*b*c*t*((3)*c + (2)*t)^2 +
      780744695544282839724*b*t*t*((3)*c + (2)*t)^2 +
      1557929091991988929800*h*c*c*((1)*b + (-3)*c + (-3)*t)^2 +
      3079011201203092485900*h*c*t*((1)*b + (-3)*c + (-3)*t)^2 +
      1533579250290054817800*h*t*t*((1)*b + (-3)*c + (-3)*t)^2 +
      98002849712466500250*h*h*c*((2)*b + (-3)*c + (-3)*t)^2 +
      93944542762144148250*h*h*t*((2)*b + (-3)*c + (-3)*t)^2 +
      1704155601675172050*h*h*c*((2)*b + (-3)*c + (-2)*t)^2 +
      1704155601675172050*h*h*t*((2)*b + (-2)*c + (-3)*t)^2 +
      2486353098168603386700*c*c*c*((2)*b + (3)*c + (3)*t)^2 +
      7403788820334482099550*c*c*t*((2)*b + (3)*c + (3)*t)^2 +
      7367264057781580931550*c*t*t*((2)*b + (3)*c + (3)*t)^2 +
      2449828335615702218700*t*t*t*((2)*b + (3)*c + (3)*t)^2 +
      17740693892825631000*h*h*b*((3)*b + (-3)*c + (-2)*t)^2 +
      121948394600872302600*h*b*c*((3)*b + (-3)*c + (-2)*t)^2 +
      99782232603828390900*h*b*t*((3)*b + (-3)*c + (-2)*t)^2 +
      98136314446574292900*h*b*c*((3)*b + (-2)*c + (-3)*t)^2 +
      120302476443618204600*h*b*t*((3)*b + (-2)*c + (-3)*t)^2 +
      119005642375405149000*h*b*b*((3)*b + (-1)*c)^2 +
      22919908767199899000*h*b*b*((3)*b + (-1)*t)^2 +
      3347150785267627650*b*b*t*((3)*b + (1)*t)^2 +
      3347150785267627650*b*b*c*((3)*b + (1)*c)^2 +
      283851102285210096000*b*b*b*((3)*b + (3)*c + (2)*t)^2 +
      523280644732808800200*b*b*c*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      805663047504883678200*b*b*t*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      459963773189199825500*b*c*c*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      570943232784090243250*b*c*t*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      16919747330559892500*b*t*t*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      24857031073808475900*b*c*c*((1)*h + (-2)*b + (-3)*c + (-3)*t)^2 +
      388830081238616974950*b*c*t*((1)*h + (-2)*b + (-3)*c + (-3)*t)^2 +
      546903282453102207900*b*t*t*((1)*h + (-2)*b + (-3)*c + (-3)*t)^2 +
      3421228722654849981300*c*c*c*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      10318956642135878004450*c*c*t*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      10355481404688779172450*c*t*t*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      3457753485207751149300*t*t*t*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      278884186710934960650*b*b*c*((2)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      185735852129000146650*b*b*t*((2)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      1377313441273777208800*b*c*c*((2)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      2768121764958302810150*b*c*t*((2)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      1367563831408678741800*b*t*t*((2)*h + (-3)*b + (-3)*c + (-3)*t)^2 :=by positivity
    dsimp[firstPoly,secondPoly,exposedPoly]
    linear_combination (1/577045729014625:ℚ)*cert
  have secondPure (h b c t:ℚ)(hh:0≤ h)(hb:0≤ b)(hc:0≤ c)(ht:0≤ t):
   0≤ secondPoly h b c t false := by
    have cert: 0≤
      94860089280*h*h*c*((1)*c + (-3)*t)^2 +
      7673305286268*h*t*t*((1)*c + (-3)*t)^2 +
      136643037696*h*h*c*((2)*c + (-3)*t)^2 +
      1607398649208*h*c*t*((2)*c + (-3)*t)^2 +
      1282864480128*h*b*c*((2)*c + (3)*t)^2 +
      3746651469372*h*b*t*((2)*c + (3)*t)^2 +
      7110333964800*b*b*t*((2)*c + (3)*t)^2 +
      11363403636072*b*t*t*((2)*c + (3)*t)^2 +
      570161991168*h*c*c*((3)*c + (-1)*t)^2 +
      8834971088016*h*b*t*((3)*c + (2)*t)^2 +
      8275833425376*b*c*t*((3)*c + (2)*t)^2 +
      6428844660438*b*t*t*((3)*c + (2)*t)^2 +
      5435764030259*c*t*t*((3)*b + (1)*c)^2 +
      19239671652310*c*t*t*((3)*b + (1)*c + (3)*t)^2 +
      714180236319*c*t*t*((3)*b + (2)*c)^2 +
      14973829283223*t*t*t*((3)*b + (2)*c + (3)*t)^2 +
      1140323982336*c*c*c*((3)*b + (3)*c + (2)*t)^2 +
      3996224670240*c*c*t*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      534283389144*c*t*t*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      5115684996576*c*c*t*((1)*h + (-3)*b + (-3)*t)^2 +
      3531686064600*t*t*t*((1)*h + (3)*b + (2)*c + (3)*t)^2 +
      2363756200116*t*t*t*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      608469986854*c*t*t*((2)*h + (-3)*c + (-3)*t)^2 +
      1200836845817*c*t*t*((2)*h + (-3)*c)^2 +
      2863443152349*t*t*t*((2)*h + (3)*b + (3)*t)^2 +
      1117767219084*c*t*t*((3)*h + (-3)*c + (-2)*t)^2 :=by positivity
    dsimp[firstPoly,secondPoly,exposedPoly]
    linear_combination (1/2318184:ℚ)*cert
  have chamberLarge (h b c t:ℚ)(hh:0≤ h)(hb:0≤ b)(hc:0≤ c)(ht:0≤ t):
   0≤ firstPoly h b (c+2*b) t true+2*secondPoly h b (c+2*b) t true := by
    have cert: 0≤
      191014212178546612190320*c*t*t*((3)*c + (-1)*t)^2 +
      53994983066222717227140*c*c*c*((3)*c + (1)*t)^2 +
      15119625049726613521536*h*c*t*((1)*b + (3)*c + (-1)*t)^2 +
      12983616569999553373152*h*h*b*((2)*b + (-1)*t)^2 +
      375437030129379229626000*h*t*t*((2)*b + (-1)*t)^2 +
      1728436634151146528836464*h*t*t*((2)*b + (1)*c + (-1)*t)^2 +
      928143329060524683256128*t*t*t*((2)*b + (1)*c + (-1)*t)^2 +
      602363932738905104470908*h*b*t*((2)*b + (2)*c + (-1)*t)^2 +
      4139843596003721761560*h*h*b*((2)*b + (3)*c + (-1)*t)^2 +
      69046780884919644449880*h*c*c*((2)*b + (3)*c)^2 +
      1293833505918895218534636*b*c*t*((2)*b + (3)*c)^2 +
      356739505364787240277053*b*b*c*((2)*b + (3)*c + (3)*t)^2 +
      46614510000675572199300*h*b*c*((3)*b + (-2)*c)^2 +
      1808362197943096813058865*b*b*t*((3)*b + (-1)*t)^2 +
      130714248372877056624840*h*b*b*((3)*b + (1)*c + (-1)*t)^2 +
      1682909243977270146545928*h*b*t*((3)*b + (1)*c + (-1)*t)^2 +
      1219418704062154628386560*b*t*t*((3)*b + (1)*c + (-1)*t)^2 +
      2392957283903655812180028*b*b*b*((3)*b + (1)*c)^2 +
      476034474151340592450972*h*b*t*((3)*b + (2)*c + (-1)*t)^2 +
      2588690408566229003109384*b*t*t*((3)*b + (2)*c + (-1)*t)^2 +
      3002769564499333283846940*b*b*t*((3)*b + (2)*c)^2 +
      222308675123752279751751*c*c*t*((3)*b + (2)*c)^2 +
      1590618117528008576161965*b*b*c*((3)*b + (2)*c + (3)*t)^2 +
      1372347829487676518829774*b*c*c*((3)*b + (2)*c + (3)*t)^2 +
      20899015212932507595528*h*h*b*((3)*b + (3)*c + (-2)*t)^2 +
      76544636096579193118412*c*t*t*((3)*b + (3)*c + (-2)*t)^2 +
      1929677674059533172818607*b*b*t*((3)*b + (3)*c + (-1)*t)^2 +
      3207226604600026089698652*b*b*b*((3)*b + (3)*c + (1)*t)^2 +
      1439499142475430413763411*b*b*c*((3)*b + (3)*c + (2)*t)^2 +
      2149407449502308684343072*b*b*b*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      3636848679344099712594000*b*b*t*((1)*h + (-3)*b + (-3)*c + (-1)*t)^2 +
      307549360919155452552535*b*t*t*((1)*h + (-3)*b + (-3)*c + (-1)*t)^2 +
      228354561204234692915232*c*t*t*((1)*h + (-3)*b + (-3)*c)^2 +
      438012376323036691611915*b*t*t*((1)*h + (-3)*b + (-1)*c + (-1)*t)^2 +
      262984208035065719807808*t*t*t*((1)*h + (-3)*b + (-1)*c)^2 +
      598044709678689455929862*b*t*t*((1)*h + (-3)*b + (-1)*t)^2 +
      49651451426010172269780*c*c*c*((1)*h + (3)*b + (3)*t)^2 +
      372405634218830570817852*c*c*t*((1)*h + (3)*b + (3)*c)^2 +
      1024582450224927583976148*b*b*c*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      928858739317917928276032*b*c*c*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      112104708278097710945340*c*c*c*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      100493166894556103322696*c*t*t*((2)*h + (-3)*b + (-3)*c)^2 +
      125164816450789895663688*b*c*t*((3)*h + (-1)*b + (-3)*t)^2 +
      214362518525612488745640*b*c*t*((3)*h + (-1)*c + (-3)*t)^2 +
      25643144806491482452740*c*c*t*((3)*h + (-2)*t)^2 +
      155046886161713120676204*b*b*c*((3)*h + (3)*b + (1)*t)^2 :=by positivity
    dsimp[firstPoly,secondPoly,exposedPoly]
    linear_combination (1/39601856675898477:ℚ)*cert
  have chamberSmall (h b c t:ℚ)(hh:0≤ h)(hb:0≤ b)(hc:0≤ c)(ht:0≤ t):
   0≤ firstPoly h (b+c/2) c t true+7*secondPoly h (b+c/2) c t true := by
    have cert: 0≤
      560116902342126483744347880*b*t*t*((1)*c + (3)*t)^2 +
      5521229763914495503258209180*h*c*t*((2)*c + (-1)*t)^2 +
      431237844931439058501061440*h*t*t*((2)*c + (-1)*t)^2 +
      2476288793166310362475023210*c*t*t*((2)*c + (-1)*t)^2 +
      1901809824849729955221066720*h*t*t*((3)*c + (-2)*t)^2 +
      438126427441452358467629820*t*t*t*((3)*c + (-2)*t)^2 +
      466856423999399927916902160*h*c*c*((3)*c + (-1)*t)^2 +
      1482831943300286175272813352*c*c*t*((3)*c + (-1)*t)^2 +
      1053615171111201063846155160*c*t*t*((3)*c + (-1)*t)^2 +
      175765015736892075531759750*b*b*b*((3)*c + (1)*t)^2 +
      390456874205029036476442572*b*c*t*((3)*c + (2)*t)^2 +
      88829505639882735427629077*c*c*c*((1)*b + (-3)*c)^2 +
      103209182882427819849984000*h*c*c*((1)*b + (-3)*c + (1)*t)^2 +
      515518245177376463572219692*b*t*t*((1)*b + (3)*t)^2 +
      416659895920140701618174688*c*c*t*((1)*b + (3)*c + (-1)*t)^2 +
      490029790846245424426200163*c*c*c*((1)*b + (3)*c)^2 +
      817832491266918241692296688*b*t*t*((1)*b + (3)*c + (3)*t)^2 +
      158837564259378514320441120*h*b*t*((2)*b + (-3)*c + (-3)*t)^2 +
      649088644946078950313220*h*h*b*((2)*b + (-3)*t)^2 +
      514581466674028009251960*h*b*t*((2)*b + (-3)*t)^2 +
      10969326985048300802320398*b*b*b*((2)*b + (3)*c + (3)*t)^2 +
      116769337872942407296361004*b*c*c*((2)*b + (3)*c + (3)*t)^2 +
      42258006939673977246314892*b*c*t*((2)*b + (3)*c + (3)*t)^2 +
      82796125334123726157231360*h*b*c*((3)*b + (-2)*c + (-3)*t)^2 +
      66273688304974602166282560*h*b*t*((3)*b + (-2)*c + (-3)*t)^2 +
      11317014168017445688422240*h*b*b*((3)*b + (1)*c)^2 +
      1845589144295834818413732*b*c*c*((3)*b + (2)*c + (3)*t)^2 +
      31272487043882727373442712*b*b*b*((3)*b + (3)*c + (2)*t)^2 +
      358225850562364327140736632*b*b*c*((3)*b + (3)*c + (2)*t)^2 +
      4360144264488526511654640*b*c*c*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      565875902508137560043218080*c*c*c*((1)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      1956072976110534290225892480*c*c*t*((1)*h + (-3)*b + (-3)*c + (-1)*t)^2 +
      766066504269307195807142670*c*t*t*((1)*h + (-3)*b + (-3)*c + (-1)*t)^2 +
      182520057829982695876504080*b*b*t*((1)*h + (-3)*b + (-3)*c)^2 +
      710847745360733453667716370*c*t*t*((1)*h + (-3)*b + (-3)*c)^2 +
      433287159561299561262897120*c*t*t*((1)*h + (-3)*c)^2 +
      314614661970963248384172480*t*t*t*((1)*h + (-3)*c)^2 +
      208022991010800732888558300*b*t*t*((1)*h + (3)*t)^2 +
      190618239259832098543251480*b*c*t*((1)*h + (3)*c + (3)*t)^2 +
      40541145436941242392888560*b*b*b*((1)*h + (3)*b + (3)*c + (3)*t)^2 +
      5834240933161337428609800*b*b*t*((2)*h + (-3)*b + (-3)*c + (-3)*t)^2 +
      125489996558242111188907920*t*t*t*((2)*h + (-3)*b + (-2)*c + (-3)*t)^2 +
      48880636376294020418057040*b*c*c*((3)*h + (-3)*b + (-2)*c)^2 +
      9021112212743319004396560*b*b*c*((3)*h + (-1)*b + (-3)*c + (-3)*t)^2 +
      20176021992630396048758640*b*b*c*((3)*h + (-2)*c + (-3)*t)^2 +
      48353255132674876280743080*b*c*t*((3)*h + (3)*c + (1)*t)^2 :=by positivity
    dsimp[firstPoly,secondPoly,exposedPoly]
    linear_combination (1/46111902153216644640:ℚ)*cert
  have exposedCones (h b c t:ℚ)(h0:0≤ h)(b0:0≤ b)(c0:0≤ c)(t0:0≤ t):
   (0≤ firstPoly h b c t false ∧ 0≤ firstPoly h b c t true) ∨
   (0≤ secondPoly h b c t false ∧ 0≤ secondPoly h b c t true):=by
   have x:=firstPure h b c t h0 b0 c0 t0
   have y:=secondPure h b c t h0 b0 c0 t0
   by_cases good:0≤ firstPoly h b c t true
   · exact Or.inl ⟨x,good⟩
   apply Or.inr;refine ⟨y,?_⟩
   by_cases sep:2*b≤ c
   · have q:=chamberLarge h b (c-2*b) t h0 b0 (sub_nonneg.mpr sep) t0
     rw[show c-2*b+2*b=c by ring] at q;linarith only[q,good]
   · have q:=chamberSmall h (b-c/2) c t h0 (by linarith) c0 t0
     rw[show b-c/2+c/2=b by ring] at q;linarith only[q,good]
  exact @exposedCones

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part7 :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let two {V:Type} (G:SimpleGraph V)(v:V):Set V:={y|∃x,G.Adj v x ∧ G.Adj x y};
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let noShort  {V:Type}(G:SimpleGraph V):Prop:=
   (∀v x y,G.Adj v x→ G.Adj v y→¬G.Adj x y) ∧
   (∀a b c d e,G.Adj a b→ G.Adj b c→ G.Adj c d→ G.Adj d e→¬G.Adj e a);
  let fee (k:ℚ):ℚ := max (1-2*k) (2*k+2*k^2*(1-2*k));
  let noSeven {V:Type}(G:SimpleGraph V):Prop:= noShort G ∧
    ∀v x y z d e f,G.Adj v x→G.Adj x y→G.Adj y z→G.Adj z d→G.Adj d e→G.Adj e f→¬G.Adj f v;
  let three {V:Type}(G:SimpleGraph V)(v:V):Set V:={y|∃j∈two G v,G.Adj j y};
  let unlinked {V:Type}(G:SimpleGraph V)(S:Finset V):Prop:=∀x∈S,∀y∈S,¬G.Adj x y;
  let exposedPoly (n a x y:ℚ)(j:Bool):ℚ:=
    let c:=n-x-y
    let t:=n/2-y
    let d:=y-x
    122*71*n^2*c^3-50*71*4*t^2*c^3-50*122*71*a*t*d*c^2
     -50*122*n^2*(if j then 2*t*c^2+2*t^2*d else d*c^2);
  let firstPoly(h b c t:ℚ)(j:Bool):ℚ:=
    let a:=h+b+c+t
    exposedPoly (2*(a+3*b+3*c+3*t)) a a (a+3*b) j;
  let secondPoly(h b c t:ℚ)(j:Bool):ℚ:=
    let a:=h+b+c+t
    exposedPoly (2*(a+3*b+3*c+3*t)) a (a+3*b) (a+3*b+3*c) j;
  let editGood71 (n a x y:ℚ):Prop:=n/2≤ x ∨ n/2≤ y ∨ y≤ x ∨
   (0≤ exposedPoly n a x y false ∧ 0≤ exposedPoly n a x y true);
  (∀ {V:Type} [Fintype V] (G H:SimpleGraph V) (_girth:∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) (_price:71*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2) := by
  intro mark energy two halfPlan noShort fee noSeven three unlinked exposedPoly firstPoly secondPoly editGood71
  have no_edges : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V) (_h:∀x∈S,∀y∈T,¬G.Adj x y), energy G (mark S) (mark T)=0 := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.2.2.1
  have maxbound : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A B C:Finset V) (_hd:∀x∈C,G.degree x≤ A.card) (_hBC:Disjoint B C), energy G (mark B) (mark C)+energy G (mark C) (mark C)≤(A.card:ℚ)*(C.card:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.2.2.2
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.2.1
  have small_plan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (A C:Finset V) (_d:Disjoint A C) (_Ia:energy G (mark A) (mark A)=0) (_ac:∀x∈A,∀y∈C,¬G.Adj x y) (z:V→ℚ) (_nz:∀x,0≤ z x) (_cap:∀x,z x≤ mark C x) (_mass:(∑x:V,z x)=(C.card:ℚ)/2) (n k:ℚ) (_k0:0≤ k) (_k1:k≤1) (_ma:(A.card:ℚ)+k*(C.card:ℚ)/2=n/2), halfPlan G n (k^2*(energy G z z/2)) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part3).1
  have large_plan : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V) (_Is:energy G (mark S) (mark S)=0) (n:ℚ) (_npos:0<n) (_big:n/2≤ S.card), halfPlan G n 0 := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part3).2.1
  have complementary : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (C:Finset V) (f:(↥C)→ℚ) (_box:∀x,0≤ f x ∧ f x≤1) (_mass:(∑x:↥C,f x)=(C.card:ℚ)/2), ∃ z w:V→ℚ,(∀x,0≤ z x) ∧ (∀x,0≤ w x) ∧ (∀x,z x+w x=mark C x) ∧
           (∑x:V,z x)=(C.card:ℚ)/2 ∧ (∑x:V,w x)=(C.card:ℚ)/2 ∧
           energy G z z≤ energy G w w ∧ energy G z z≤ energy (G.induce (C:Set V)) f f := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part3).2.2.1
  have transfer : ∀ {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] {n L:ℚ} (_p:halfPlan H n L), halfPlan G n (L+(G.edgeSet\H.edgeSet).ncard) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part4).1
  have uniform : ∀ {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (a:ℚ) (_deg:∀x,(H.degree x:ℚ)≤ a), halfPlan G (Fintype.card V) (a*Fintype.card V/8+((G.edgeSet\H.edgeSet).ncard:ℚ)/4) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part4).2.1
  have robustThree : ∀ {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (A B C:Finset V) (_dAB:Disjoint A B) (_dA:Disjoint A C) (_dB:Disjoint B C) (_Ia:energy H (mark A) (mark A)=0) (_Ib:energy H (mark B) (mark B)=0) (_ac:∀x∈A,∀y∈C,¬H.Adj x y) (z w:V→ℚ) (_nz:∀x,0≤ z x) (_nw:∀x,0≤ w x) (_tot:∀x,z x+w x=mark C x) (_mz:(∑x:V,z x)=(C.card:ℚ)/2) (_mw:(∑x:V,w x)=(C.card:ℚ)/2) (n k bound:ℚ) (_k0:0≤ k) (_s0:0≤1-2*k) (_ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2) (_mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2) (_degree:energy H (mark B) (mark C)+energy H (mark C) (mark C)≤ bound*(C.card:ℚ)) (_cheap:energy H z z≤ energy H w w), halfPlan G n (4*k^2*(energy H z z/2)+(1-2*k)*k*bound*(C.card:ℚ)
           +fee k*((G.edgeSet\H.edgeSet).ncard:ℚ)) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part4).2.2
  have fractionNine : ∀ (N:ℕ), ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj],
        Fintype.card V=N→noSeven G→halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/122) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part5).1
  have noSevenOfOddGirth : ∀ {V:Type} (H:SimpleGraph V) (_girth:∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length), noSeven H := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part5).2.2
  have exposedCones : ∀ (h b c t:ℚ) (_h0:0≤ h) (_b0:0≤ b) (_c0:0≤ c) (_t0:0≤ t), (0≤ firstPoly h b c t false ∧ 0≤ firstPoly h b c t true) ∨
     (0≤ secondPoly h b c t false ∧ 0≤ secondPoly h b c t true) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part6)
  have editedChoice {n a b d:ℚ}(ha:n/8≤ a)(ab:a≤ b)(bd:b≤ d)(dn:d≤ n/2):
   (0≤ exposedPoly n a a b false ∧ 0≤ exposedPoly n a a b true) ∨
   (0≤ exposedPoly n a b d false ∧ 0≤ exposedPoly n a b d true) :=by
   let B:ℚ:=(b-a)/3
   let C:ℚ:=(d-b)/3
   let T:ℚ:=(n/2-d)/3
   let H:=a-B-C-T
   have h0:0≤ H:=by dsimp[H,B,C,T];linarith
   have b0:0≤ B:=by dsimp[B];linarith
   have c0:0≤ C:=by dsimp[C];linarith
   have t0:0≤ T:=by dsimp[T];linarith
   have q:=exposedCones H B C T h0 b0 c0 t0
   have e0:H+B+C+T=a:=by dsimp[H];ring
   have e1:a+3*B=b:=by dsimp[B];ring
   have e2:a+3*B+3*C=d:=by dsimp[B,C];ring
   have e3:2*(a+3*B+3*C+3*T)=n:=by dsimp[B,C,T];ring
   dsimp[firstPoly,secondPoly] at q
   rw[e0,e3,e2,e1] at q
   exact q
  have budget71 {n a x y c t k:ℚ}(cp:0<c)(hc:c=n-x-y)(ht:t=n/2-y)
   (kp:k*c=t)(hs:(1-2*k)*c=y-x)
   (z0:0≤ exposedPoly n a x y false)(z1:0≤ exposedPoly n a x y true):
   4*t^2/122+a*t*(1-2*k)+fee k*n^2/71≤ n^2/50:=by
   dsimp[exposedPoly] at z0 z1
   rw[←hc,←ht,←hs,←kp] at z0 z1
   rw[←kp]
   have cc:0<(50*122*71:ℚ)*c^3:=by positivity
   rcases le_total (1-2*k) (2*k+2*k^2*(1-2*k)) with s|s
   · dsimp only[fee];rw[max_eq_right s]
     apply le_of_mul_le_mul_right (a:=(50*122*71:ℚ)*c^3) _ cc
     nlinarith only[z1]
   · dsimp only[fee];rw[max_eq_left s]
     apply le_of_mul_le_mul_right (a:=(50*122*71:ℚ)*c^3) _ cc
     nlinarith only[z0]
  have editGlue71 {V:Type} [Fintype V] [DecidableEq V] (G H:SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
   (U A B C:Finset V)(dAB:Disjoint A B)(dA:Disjoint A C)(dB:Disjoint B C)
   (Ia:energy H (mark A) (mark A)=0)(Ib:energy H (mark B) (mark B)=0)
   (ac:∀x∈A,∀y∈C,¬H.Adj x y)(sz:A.card+B.card+C.card=Fintype.card V)
   (dg:∀x,H.degree x≤ U.card)(nn:0<Fintype.card V)
   (rec:halfPlan (H.induce (C:Set V)) C.card ((C.card:ℚ )^2/122))
   (ax:(Fintype.card V:ℚ)/8≤ A.card)(good:editGood71 (Fintype.card V) U.card A.card B.card)
   (err:71*((G.edgeSet\H.edgeSet).ncard:ℚ)≤(Fintype.card V:ℚ)^2):
   halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50) := by
   let n:ℚ:=Fintype.card V
   have n0:0<n:=by dsimp[n];exact_mod_cast nn
   have e0:0≤((G.edgeSet\H.edgeSet).ncard:ℚ):=by positivity
   have rate:((G.edgeSet\H.edgeSet).ncard:ℚ)≤ n^2/71:=by dsimp[n];linarith
   by_cases ba:n/2≤ A.card
   · apply mono_plan (transfer G H (large_plan H A Ia n n0 ba))
     change 0+_≤ n^2/50;nlinarith only[rate,sq_nonneg n]
   by_cases bb:n/2≤ B.card
   · apply mono_plan (transfer G H (large_plan H B Ib n n0 bb))
     change 0+_≤ n^2/50;nlinarith only[rate,sq_nonneg n]
   obtain ⟨f,box,mf,cf⟩:=rec
   obtain ⟨z,w,nz,nw,total,mz,mw,cheap,cmp⟩:=complementary H C f box mf
   let e:=energy H z z/2
   have eb:e≤(C.card:ℚ )^2/122:=(div_le_div_of_nonneg_right cmp (by norm_num)).trans cf
   let u:=n/2-(A.card:ℚ)
   let t:=n/2-(B.card:ℚ)
   have hu:0<u:=sub_pos.mpr (lt_of_not_ge ba)
   have ht:0<t:=sub_pos.mpr (lt_of_not_ge bb)
   have eq:(A.card:ℚ)+B.card+C.card=n:=by dsimp[n];exact_mod_cast sz
   have cs:(C.card:ℚ)=u+t:=by dsimp[u,t];linarith
   have cp:(0:ℚ)<C.card:=by linarith
   by_cases a:u≤ t
   · let k:=2*u/(C.card:ℚ)
     have k0:0≤ k:=div_nonneg (by positivity) cp.le
     have k1:k≤1:=(div_le_one cp).2 (by linarith)
     have kc:k*(C.card:ℚ)=2*u:=div_mul_cancel₀ _ cp.ne'
     have p:=small_plan H A C dA Ia ac z nz (fun x=>by linarith only[total x,nw x]) mz n k k0 k1
        (by dsimp[u] at kc;linarith)
     apply mono_plan (transfer G H p)
     have face:k^2*e≤(2*u )^2/122:=calc
        _≤ k^2*((C.card:ℚ )^2/122):=mul_le_mul_of_nonneg_left eb (sq_nonneg _)
        _=(k*(C.card:ℚ) )^2/122:=by ring
        _=_:=by rw[kc]
     have shr:2*u≤3*n/4:=by
       change n/8≤(A.card:ℚ) at ax
       dsimp[u];linarith only[ax]
     have hs:=pow_le_pow_left₀ (show 0≤2*u by positivity) shr 2
     change k^2*e+_≤ n^2/50
     nlinarith only[face,hs,rate,sq_nonneg n]
   · let k:=t/(C.card:ℚ)
     have kp:k*(C.card:ℚ)=t:=div_mul_cancel₀ _ cp.ne'
     have k0:0≤ k:=div_nonneg ht.le cp.le
     have kh:k≤1/2:=(div_le_iff₀ cp).2 (by linarith)
     have s0:0≤1-2*k:=by linarith
     have ma:(A.card:ℚ)+(C.card:ℚ)/2+(1-2*k)*(C.card:ℚ)/2=n/2:=by dsimp[u,t] at cs kp;nlinarith only[cs,kp]
     have mb:(B.card:ℚ)+k*(C.card:ℚ)=n/2:=by dsimp[t] at kp;linarith
     have fixed:=robustThree G H A B C dAB dA dB Ia Ib ac z w nz nw total mz mw n k (U.card:ℚ) k0 s0 ma mb (maxbound H U B C (fun x _=>dg x) dB) cheap
     apply mono_plan fixed
     have face:4*k^2*e≤4*t^2/122:=calc
       _≤4*k^2*((C.card:ℚ )^2/122):=mul_le_mul_of_nonneg_left eb (mul_nonneg (by norm_num : (0:ℚ)≤4) (sq_nonneg k))
       _=4*(k*(C.card:ℚ) )^2/122:=by ring
       _=_:=by rw[kp]
     have ab:¬(B.card:ℚ)≤ A.card:=by dsimp[u,t] at a;linarith
     have gg:0≤ exposedPoly n U.card A.card B.card false ∧ 0≤ exposedPoly n U.card A.card B.card true:=by
       rcases good with g|g|g|g
       · exact (ba g).elim
       · exact (bb g).elim
       · exact (ab g).elim
       · exact g
     have ce:(C.card:ℚ)=n-A.card-B.card:=by linarith only[eq]
     have ds:(1-2*k)*(C.card:ℚ)=(B.card:ℚ)-A.card:=by dsimp[t] at kp;nlinarith only[eq,kp]
     have scalar:=budget71 cp ce (show t=n/2-B.card by rfl) kp ds gg.1 gg.2
     have f0:0≤ fee k:=s0.trans (le_max_left _ _)
     have er:=mul_le_mul_of_nonneg_left rate f0
     change 4*k^2*e+(1-2*k)*k*(U.card:ℚ)*C.card+fee k*_≤ n^2/50
     have ident:(1-2*k)*k*(U.card:ℚ)*C.card=(U.card:ℚ)*t*(1-2*k):=by rw[←kp];ring
     rw[ident];nlinarith only[face,er,scalar]
  have editedNinePlan {V:Type}[Fintype V][DecidableEq V](G H:SimpleGraph V)[DecidableRel G.Adj][DecidableRel H.Adj]
     (sh:noSeven H)(er:71*((G.edgeSet\H.edgeSet).ncard:ℚ)≤(Fintype.card V:ℚ)^2):
     halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50):=by
     classical
     by_cases edge:∃x y,H.Adj x y
     swap
     · have ed (x:V): (H.degree x:ℚ)=0:=by
         have zero(y:V):¬H.Adj x y:=fun h=>edge ⟨x,y,h⟩
         have b:H.neighborFinset x=∅:=by ext y;simp [zero]
         rw[←H.card_neighborFinset_eq_degree,b];simp
       apply mono_plan (uniform G H 0 (fun x=>(ed x).le))
       nlinarith only[er,sq_nonneg (Fintype.card V:ℚ)]
     obtain ⟨x,y,xy⟩:=edge
     obtain ⟨v,_,hd⟩:=Finset.exists_max_image (univ:Finset V) (fun u=>H.degree u) ⟨x,mem_univ x⟩
     have maxd(w:V):H.degree w≤ H.degree v:=hd w (mem_univ w)
     let A:=H.neighborFinset v
     let B:Finset V:=(two H v).toFinset
     let D:Finset V:=(three H v).toFinset
     have Ba:A.card=H.degree v:=H.card_neighborFinset_eq_degree _
     have Ia:unlinked H A:=fun x hx y hy => sh.1.1 v x y ((H.mem_neighborFinset v x).mp hx) ((H.mem_neighborFinset v y).mp hy)
     have Ib:unlinked H B:=by
       intro i hi j hj ij
       obtain ⟨a,va,ai⟩:i∈two H v:=by simpa only[B,Set.mem_toFinset] using hi
       obtain ⟨b,vb,bj⟩:j∈two H v:=by simpa only[B,Set.mem_toFinset] using hj
       exact sh.1.2 v a i j b va ai ij bj.symm vb.symm
     have Id:unlinked H D:=by
       intro i hi j hj ij
       obtain ⟨p,⟨a,va,ap⟩,pi⟩:i∈three H v:=by simpa only[D,Set.mem_toFinset] using hi
       obtain ⟨q,⟨b,vb,bq⟩,qj⟩:j∈three H v:=by simpa only[D,Set.mem_toFinset] using hj
       exact sh.2 v a p i j q b va ap pi ij qj.symm bq.symm vb.symm
     have Dab:Disjoint A B:=by
       apply Finset.disjoint_left.mpr
       intro i hi hB
       obtain ⟨j,vj,ji⟩:i∈two H v:=by simpa only[B,Set.mem_toFinset] using hB
       exact sh.1.1 v j i vj ((H.mem_neighborFinset v i).mp hi) ji
     have Dbd:Disjoint B D:=by
       apply Finset.disjoint_left.mpr
       intro i hi hj
       obtain ⟨a,va,ai⟩:i∈two H v:=by simpa only[B,Set.mem_toFinset] using hi
       obtain ⟨p,⟨b,vb,bp⟩,pi⟩:i∈three H v:=by simpa only[D,Set.mem_toFinset] using hj
       exact sh.1.2 v a i p b va ai pi.symm bp.symm vb.symm
     have abNext:∀i∈A,∀j,H.Adj i j→j∈B:=by
       intro i hi j h; change j∈(two H v).toFinset
       exact Set.mem_toFinset.mpr ⟨i,(H.mem_neighborFinset v i).mp hi,h⟩
     have bdNext:∀i∈B,∀j,H.Adj i j→j∈D:=by
       intro i hi j h;change j∈(three H v).toFinset
       exact Set.mem_toFinset.mpr ⟨i,(Set.mem_toFinset.mp hi),h⟩
     have degx:0<H.degree x:=(H.degree_pos_iff_exists_adj x).mpr ⟨y,xy⟩
     have Apos:0<A.card:=by rw[Ba];exact lt_of_lt_of_le degx (maxd x)
     obtain ⟨w,hw⟩:=Finset.card_pos.mp Apos
     have Bpos:0<B.card:=Finset.card_pos.mpr ⟨v,abNext w hw v ((H.mem_neighborFinset v w).mp hw).symm⟩
     let n':ℚ:=Fintype.card V
     by_cases low:(A.card:ℚ)≤ n'/8
     · apply mono_plan (uniform G H A.card (fun x=>by exact_mod_cast (Ba.symm ▸ maxd x : H.degree x≤ A.card)))
       change (A.card:ℚ)*n'/8+_/4≤ n'^2/50
       have rate:((G.edgeSet\H.edgeSet).ncard:ℚ)≤ n'^2/71:=by dsimp[n'];linarith only[er]
       have np:0≤ n':=by dsimp[n'];positivity
       nlinarith only[mul_le_mul_of_nonneg_right low np,rate,sq_nonneg n']
     have al:n'/8≤ A.card:=le_of_not_ge low
     have either:(n'/8≤(A.card:ℚ) ∧ editGood71 n' A.card A.card B.card) ∨ (n'/8≤(B.card:ℚ) ∧ editGood71 n' A.card B.card D.card):=by
       by_cases h₁:(B.card:ℚ)≤ A.card
       · exact Or.inl ⟨al,Or.inr (Or.inr (Or.inl h₁))⟩
       have bl:n'/8≤(B.card:ℚ):=al.trans (le_of_not_ge h₁)
       by_cases h₂:(D.card:ℚ)≤ B.card
       · exact Or.inr ⟨bl,Or.inr (Or.inr (Or.inl h₂))⟩
       by_cases h₃:n'/2≤ D.card
       · exact Or.inr ⟨bl,Or.inr (Or.inl h₃)⟩
       rcases editedChoice al (le_of_not_ge h₁) (le_of_not_ge h₂) (le_of_not_ge h₃) with q|q
       · exact Or.inl ⟨al,Or.inr (Or.inr (Or.inr q))⟩
       · exact Or.inr ⟨bl,Or.inr (Or.inr (Or.inr q))⟩
     have finish (X Y:Finset V)(disj:Disjoint X Y)(iX:unlinked H X)(iY:unlinked H Y)
        (reach:∀i∈X,∀j,H.Adj i j→j∈Y)(ax:n'/8≤(X.card:ℚ))(good:editGood71 n' A.card X.card Y.card):
        halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50) :=by
       let C:Finset V:=(X∪Y)ᶜ
       have dX:Disjoint X C:=by
         apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_left _ hi)
       have dY:Disjoint Y C:=by
         apply Finset.disjoint_left.mpr;intro i hi hc;exact (Finset.mem_compl.mp hc) (mem_union_right _ hi)
       have size:X.card+Y.card+C.card=Fintype.card V:=by
         rw[←card_union_of_disjoint disj];exact Finset.card_add_card_compl _
       have ac:∀i∈X,∀j∈C,¬H.Adj i j:=by
         intro i hi j hj e;exact Finset.disjoint_left.mp dY (reach i hi j e) hj
       have child:noSeven (H.induce (C:Set V)):=⟨⟨fun a b c=>sh.1.1 a.val b.val c.val,
         fun a b c d e=>sh.1.2 a.val b.val c.val d.val e.val⟩,fun a b c d e f g=>sh.2 a.val b.val c.val d.val e.val f.val g.val⟩
       have cv:Fintype.card ((C:Set V))=C.card:=Fintype.card_coe C
       have hsmall:=fractionNine _ _ (H.induce (C:Set V)) rfl child
       rw[cv] at hsmall
       exact editGlue71 G H A X Y C disj dX dY (no_edges H X X iX) (no_edges H Y Y iY) ac size
         (fun w=>Ba.symm ▸ maxd w) (Fintype.card_pos_iff.mpr ⟨v⟩) hsmall ax good er
     rcases either with ⟨ax,h⟩|⟨ax,h⟩
     · exact finish A B Dab Ia Ib abNext ax h
     · exact finish B D Dbd Ib Id bdNext ax h
  have nineEdit71 {V:Type}[Fintype V](G H:SimpleGraph V)
   (girth:∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length)
   (price:71*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2):
   ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   obtain ⟨p,box,mass,cost⟩:=editedNinePlan G H (noSevenOfOddGirth H girth) (by exact_mod_cast price)
   obtain ⟨S,sz,le⟩:=round_to G p ((Fintype.card V:ℚ)^2/50) (by positivity) box mass.ge
      (show energy G p p≤2*((Fintype.card V:ℚ)^2/50) by linarith)
   exact ⟨S,sz,by exact_mod_cast (show (50:ℚ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℚ)^2 by linarith)⟩
  exact @nineEdit71

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part8 :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let halfPlan {V:Type} [Fintype V] (G:SimpleGraph V)[DecidableRel G.Adj](n L:ℚ):Prop:=
    ∃p:V→ℚ,(∀x,0≤ p x ∧ p x≤1) ∧ (∑x:V,p x)=n/2 ∧ energy G p p/2≤ L;
  let av (k a b c:ℚ) := 2*k*a+(1-2*k)*((b+c)/2);
  (∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ)) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) (A B:Finset V) (_disj:Disjoint A B) (_sz:A.card+B.card=Fintype.card V) (_price:1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2) := by
  intro mark energy halfPlan av
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.1
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.2.1
  have mixCost : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ) (s t:ℚ), energy G (fun x=>s*f x+t*g x) (fun x=>s*f x+t*g x)=
        s^2*energy G f f+2*s*t*energy G f g+t^2*energy G g g := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.1
  have mono_plan : ∀ {V:Type} [Fintype V] {G:SimpleGraph V} [DecidableRel G.Adj] {n l m:ℚ} (_h:halfPlan G n l) (_hm:l≤ m), halfPlan G n m := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.2.1
  have cutPolicy {n a b x y s:ℚ} (n0:0<n)(a0:0≤ a)(b0:0≤ b)(sz:a+b=n)
   (big:b≤ a)(x0:0≤ x)(y0:0≤ y)(sq:2*a*s=n)(cap:1058*(x+y)≤25*n^2):
   s^2*x≤ n^2/50 ∨ (1-s)^2*x+y+(1-s)*a*b≤ n^2/50:=by
   have ap:0<a:=by linarith
   have s0:0<s:=by by_contra! h;nlinarith only[mul_nonpos_of_nonneg_of_nonpos a0 h,sq,n0]
   have s1:s≤1:=by by_contra! h;nlinarith only[mul_pos ap (sub_pos.mpr h),sq,sz,big]
   by_cases large:25*n≤46*a
   · left
     have bnd:25*n^2≤1058*(2/25)*a^2:=by
       nlinarith only[mul_nonneg (sub_nonneg.mpr large) (show 0≤46*a+25*n by positivity)]
     have rx:x≤(2/25)*a^2:=by linarith
     have h:=mul_le_mul_of_nonneg_left rx (sq_nonneg s)
     have id:s^2*((2/25)*a^2)=n^2/50:=by rw[←sq];ring
     exact h.trans_eq id
   · have dims:a≤25*n/46:=by linarith
     have room:(25*n/46-a)*(504*n/575-a)≥0:=by
       apply mul_nonneg <;> linarith
     have w:(1-s)*a*b=(a-n/2)*(n-a):=by rw[show (1-s)*a=a-n/2 by linarith only[sq],show n-a=b by linarith only[sz]]
     have pay:x+y+(1-s)*a*b≤(2/25)*a*n:=by
       rw[w];nlinarith only[cap,room]
     have wh:=mul_le_mul_of_nonneg_left pay (show 0≤ s/2 by positivity)
     have id:s/2*((2/25)*a*n)=n^2/50:=by rw[←sq];ring
     have total:=wh.trans_eq id
     have av:(1+(1-s))/2*(s^2*x)+s/2*((1-s)^2*x+y+(1-s)*a*b)=s/2*(x+y+(1-s)*a*b):=by ring
     rw[←av] at total
     by_contra! both
     have v:=mul_pos (show 0<(1+(1-s))/2 by linarith) (sub_pos.mpr both.1)
     have u:=mul_pos (show 0<s/2 by positivity) (sub_pos.mpr both.2)
     nlinarith only[v,u,total]
  have cutInternal {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](S:Finset V):
   energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   rw[count,←OMA.R_Erdos128_erdos_128_R1.two_mul_induce];push_cast;rfl
  have twoShorePlan {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(u v:ℚ)(u0:0≤ u)(u1:u≤1)(v0:0≤ v)(v1:v≤1)
   (mass:u*(A.card:ℚ)+v*(B.card:ℚ)=(Fintype.card V:ℚ)/2):
   halfPlan G (Fintype.card V) (u^2*((G.induce (A:Set V)).edgeSet.ncard:ℚ)+u*v*((A.card:ℚ)*B.card)+v^2*((G.induce (B:Set V)).edgeSet.ncard:ℚ)):=by
   let f:=fun x:V=>u*mark A x+v*mark B x
   have box (x:V):0≤ f x ∧ f x≤1:=by
     by_cases xa:x∈A
     · have xb:x∉B:=fun h=>Finset.disjoint_left.mp disj xa h
       simpa[f,mark,xa,xb] using And.intro u0 u1
     · by_cases xb:x∈B
       · simpa[f,mark,xa,xb] using And.intro v0 v1
       · simp[f,mark,xa,xb]
   have ct:energy G (mark A) (mark B)≤(A.card:ℚ)*B.card:=by
     rw[count]
     have bd:(∑x∈A,#(B.filter (G.Adj x)))≤ A.card*B.card:=by
       calc _≤∑_x∈A,B.card:=by apply sum_le_sum;intro x _;exact card_le_card (filter_subset _ _)
            _=_:=by simp
     exact_mod_cast bd
   refine ⟨f,box,?_,?_⟩
   · dsimp[f];rw[sum_add_distrib,←mul_sum,←mul_sum,sum_mark,sum_mark];exact mass
   · dsimp[f];rw[mixCost,cutInternal,cutInternal]
     have h:=mul_le_mul_of_nonneg_left ct (mul_nonneg u0 v0)
     calc _ = u^2*(↑(G.induce (A:Set V)).edgeSet.ncard:ℚ)+u*v*energy G (mark A) (mark B)+v^2*(↑(G.induce (B:Set V)).edgeSet.ncard:ℚ):=by ring
          _ ≤ _:=add_le_add (add_le_add le_rfl h) le_rfl
  have cut1225Plan {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
   (A B:Finset V)(disj:Disjoint A B)(sz:A.card+B.card=Fintype.card V)(big:B.card≤ A.card)
   (price:1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2):
   halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50):=by
   let n:ℚ:=Fintype.card V;let a:ℚ:=A.card;let b:ℚ:=B.card
   let x:ℚ:=(G.induce (A:Set V)).edgeSet.ncard;let y:ℚ:=(G.induce (B:Set V)).edgeSet.ncard
   have sn:a+b=n:=by dsimp[a,b,n];exact_mod_cast sz
   have ba:b≤ a:=by dsimp[b,a];exact_mod_cast big
   have a0:0≤ a:=by dsimp[a];positivity
   have b0:0≤ b:=by dsimp[b];positivity
   have x0:0≤ x:=by dsimp[x];positivity
   have y0:0≤ y:=by dsimp[y];positivity
   have n0:0≤ n:=by dsimp[n];positivity
   by_cases nn:n=0
   · obtain ⟨f,hb,hm,co⟩:=twoShorePlan G A B disj 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by change 0*a+0*b=n/2;rw[nn];ring)
     exact ⟨f,hb,hm,by change energy G f f/2≤ n^2/50;rw[nn];norm_num at co ⊢;linarith⟩
   have np:0<n:=lt_of_le_of_ne n0 (Ne.symm nn)
   have ap:0<a:=by linarith
   let s:ℚ:=n/(2*a)
   have sp:s*(2*a)=n:=div_mul_cancel₀ _ (by positivity)
   have s0:0≤ s:=by dsimp[s];positivity
   have s1:s≤1:=(div_le_one (by positivity)).2 (by linarith)
   have cap:1058*(x+y)≤25*n^2:=by dsimp[x,y,n];exact_mod_cast price
   have cases:=cutPolicy (s:=s) np a0 b0 sn ba x0 y0 (by linarith only[sp]) cap
   rcases cases with h|h
   · have q:=twoShorePlan G A B disj s 0 s0 s1 (by norm_num) (by norm_num) (by change s*a+0*b=n/2;linarith only[sp])
     apply mono_plan q;change s^2*x+s*0*(a*b)+0^2*y≤ n^2/50;linarith only[h]
   · have q:=twoShorePlan G A B disj (1-s) 1 (by linarith only[s1]) (by linarith only[s0]) (by norm_num) (by norm_num) (by change (1-s)*a+1*b=n/2;linarith only[sp,sn])
     apply mono_plan q;change (1-s)^2*x+(1-s)*1*(a*b)+1^2*y≤ n^2/50;linarith only[h]
  have bipartiteEditThreshold {V:Type}[Fintype V] (G:SimpleGraph V)(A B:Finset V)
   (disj:Disjoint A B)(sz:A.card+B.card=Fintype.card V)
   (price:1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2):
   ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   have plan:halfPlan G (Fintype.card V) ((Fintype.card V:ℚ)^2/50):=by
     rcases le_total B.card A.card with big|big
     · exact cut1225Plan G A B disj sz big price
     · exact cut1225Plan G B A disj.symm ((Nat.add_comm B.card A.card).trans sz) big (by rw[Nat.add_comm (G.induce (B:Set V)).edgeSet.ncard (G.induce (A:Set V)).edgeSet.ncard];exact price)
   obtain ⟨f,hb,hm,co⟩:=plan
   obtain ⟨S,hs,hh⟩:=round_to G f ((Fintype.card V:ℚ)^2/50) (by positivity) hb hm.ge (show energy G f f≤2*((Fintype.card V:ℚ)^2/50) by linarith only[co])
   exact ⟨S,hs,by exact_mod_cast (show (50:ℚ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℚ)^2 by linarith only[hh])⟩
  exact ⟨@cutInternal, @bipartiteEditThreshold⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part9 :
  let localBall {V:Type}[Fintype V](G:SimpleGraph V)(v:V)(i:ℕ):Finset V:=
   {x:V|∃w:G.Walk v x,w.length≤ i}.toFinset;
  let ballParity {V:Type}(G:SimpleGraph V)(v:V)(i:ℕ)(x:V):Prop:=∃w:G.Walk v x,w.length≤ i ∧ Even w.length;
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) (v:V) (i:ℕ), v∈localBall G v i) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) (v:V) {i:ℕ} (_bd:i≤28) (_girth:∀u:V,∀w:G.Walk u u,Odd w.length→59≤ w.length) {x y:V} (_hx:x∈localBall G v i) (_hy:y∈localBall G v i) (_xy:G.Adj x y), ¬ (ballParity G v i x ↔ ballParity G v i y)) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) (v:V) (i:ℕ) {x y:V} (_hx:x∈localBall G v (i+1)) (_hy:y∉localBall G v (i+1)) (_xy:G.Adj x y), (x∈localBall G v (i+1) \ localBall G v i) ∧
 (y∈localBall G v (i+2) \ localBall G v (i+1))) ∧
  (∀ {V:Type} [Fintype V] (G:SimpleGraph V) (v:V) (_hd:
 2*(48/13225)*(Fintype.card V:ℚ)≤(G.degree v:ℚ)), ∃j:ℕ,j<14 ∧
 (↑((localBall G v (2*j+2)) \ (localBall G v (2*j+1))).card:ℚ)*
 (↑((localBall G v (2*j+3)) \ (localBall G v (2*j+2))).card:ℚ)≤
 (48/13225)*(2*(Fintype.card V:ℚ)*(localBall G v (2*j+2)).card-((localBall G v (2*j+2)).card:ℚ)^2)) := by
  intro localBall ballParity
  have inBall {V:Type}[Fintype V](G:SimpleGraph V)(v x:V)(i:ℕ):
   x∈localBall G v i ↔ ∃w:G.Walk v x,w.length≤ i:=by simp[localBall]
  have ballMono {V:Type}[Fintype V](G:SimpleGraph V)(v:V){i j:ℕ}(le:i≤ j):
   localBall G v i⊆localBall G v j:=by
   intro x hx;obtain ⟨p,hp⟩:=(inBall G v x i).1 hx
   exact (inBall G v x j).2 ⟨p,hp.trans le⟩
  have ballSingleton {V:Type}[Fintype V](G:SimpleGraph V)(v:V)(i:ℕ):v∈localBall G v i:=
   (inBall G v v i).2 ⟨.nil,by simp⟩
  have ballGrow {V:Type}[Fintype V](G:SimpleGraph V){v x y:V}{i:ℕ}
   (hx:x∈localBall G v i)(adj:G.Adj x y):y∈localBall G v (i+1):=by
   obtain ⟨w,sz⟩:=(inBall G v x i).1 hx
   exact (inBall G v y (i+1)).2 ⟨w.concat adj,by simpa only[Walk.length_concat] using Nat.add_le_add_right sz 1⟩
  have ballProper {V:Type}[Fintype V](G:SimpleGraph V)(v:V){i:ℕ}(bd:i≤28)
   (girth:∀u:V,∀w:G.Walk u u,Odd w.length→59≤ w.length)
   {x y:V}(hx:x∈localBall G v i)(hy:y∈localBall G v i)(xy:G.Adj x y):
   ¬ (ballParity G v i x ↔ ballParity G v i y):=by
   intro eq
   have bad(p:G.Walk v x)(q:G.Walk v y)(xp:p.length≤ i)(yp:q.length≤ i)
       (odd:Odd (p.length+q.length+1)):False:=by
     let w: G.Walk v v:=(p.concat xy).append q.reverse
     have e:w.length=p.length+q.length+1:=by simp[w,Walk.length_append,Walk.length_concat];omega
     have lb:=girth v w (e.symm ▸ odd);omega
   by_cases xe:ballParity G v i x
   · obtain ⟨p,hp,⟨k,pk⟩⟩:=xe
     obtain ⟨q,hq,⟨l,ql⟩⟩:=eq.mp ⟨p,hp,k,pk⟩
     exact bad p q hp hq ⟨k+l,by omega⟩
   · obtain ⟨p,hp⟩:=(inBall G v x i).1 hx
     obtain ⟨q,hq⟩:=(inBall G v y i).1 hy
     have px:¬Even p.length:=fun hp'=>xe ⟨p,hp,hp'⟩
     have qy:¬Even q.length:=fun hq'=>xe (eq.mpr ⟨q,hq,hq'⟩)
     obtain ⟨k,pk⟩:=((Nat.even_or_odd _).resolve_left px)
     obtain ⟨l,ql⟩:=((Nat.even_or_odd _).resolve_left qy)
     exact bad p q hp hq ⟨k+l+1,by omega⟩
  have collarEdge {V:Type}[Fintype V](G:SimpleGraph V)(v:V)(i:ℕ){x y:V}
   (hx:x∈localBall G v (i+1))(hy:y∉localBall G v (i+1))(xy:G.Adj x y):
   (x∈localBall G v (i+1) \ localBall G v i) ∧
   (y∈localBall G v (i+2) \ localBall G v (i+1)):=by
   classical
   exact ⟨mem_sdiff.mpr ⟨hx,fun k=>hy (ballGrow G k xy)⟩,mem_sdiff.mpr ⟨ballGrow G hx xy,hy⟩⟩
  have growth59 {u v w h j:ℚ}(uv:u≤ v)(vw:v≤ w)(w1:w≤1)(h0:0≤ h)(hu:h≤ u)(j0:0<j)
   (certBound:j^2≤4*(48/13225)*h*(2-h))(bad:(48/13225)*v*(2-v)<(v-u)*(w-v)):
   h+j≤ w:=by
   have mon:h*(2-h)≤ v*(2-v):=by
     nlinarith only[mul_nonneg (show 0≤ v-h by linarith) (show 0≤2-v-h by linarith)]
   by_contra! q
   have le:w-u<j:=by linarith
   have pos:=mul_pos (sub_pos.mpr le) (show 0<j+(w-u) by linarith)
   nlinarith only[pos,sq_nonneg ((v-u)-(w-v)),certBound,mon,bad]
  have cutRadii59 (S:ℕ→ℚ)(mon:Monotone S)(cap:∀i,S i≤1)(base:2*(48/13225)≤ S 1):
   ∃j:ℕ, j<14 ∧ (S (2*j+2)-S (2*j+1))*(S (2*j+3)-S (2*j+2))
     ≤(48/13225)*S (2*j+2)*(2-S (2*j+2)):=by
   by_contra! misses
   have h0:(7258:ℚ)/1000000≤ S 1:=by linarith only[base]
   have h1:(21748:ℚ)/1000000≤ S 3:=by
     have q:=growth59 (u:=S 1) (v:=S 2) (w:=S 3) (h:=(7258:ℚ)/1000000) (j:=(14490:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h0 (by norm_num) (by norm_num) (misses 0 (by decide))
     linarith only[q]
   have h2:(46740:ℚ)/1000000≤ S 5:=by
     have q:=growth59 (u:=S 3) (v:=S 4) (w:=S 5) (h:=(21748:ℚ)/1000000) (j:=(24992:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h1 (by norm_num) (by norm_num) (misses 1 (by decide))
     linarith only[q]
   have h3:(83146:ℚ)/1000000≤ S 7:=by
     have q:=growth59 (u:=S 5) (v:=S 6) (w:=S 7) (h:=(46740:ℚ)/1000000) (j:=(36406:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h2 (by norm_num) (by norm_num) (misses 2 (by decide))
     linarith only[q]
   have h4:(131248:ℚ)/1000000≤ S 9:=by
     have q:=growth59 (u:=S 7) (v:=S 8) (w:=S 9) (h:=(83146:ℚ)/1000000) (j:=(48102:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h3 (by norm_num) (by norm_num) (misses 3 (by decide))
     linarith only[q]
   have h5:(190920:ℚ)/1000000≤ S 11:=by
     have q:=growth59 (u:=S 9) (v:=S 10) (w:=S 11) (h:=(131248:ℚ)/1000000) (j:=(59672:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h4 (by norm_num) (by norm_num) (misses 4 (by decide))
     linarith only[q]
   have h6:(261732:ℚ)/1000000≤ S 13:=by
     have q:=growth59 (u:=S 11) (v:=S 12) (w:=S 13) (h:=(190920:ℚ)/1000000) (j:=(70812:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h5 (by norm_num) (by norm_num) (misses 5 (by decide))
     linarith only[q]
   have h7:(343003:ℚ)/1000000≤ S 15:=by
     have q:=growth59 (u:=S 13) (v:=S 14) (w:=S 15) (h:=(261732:ℚ)/1000000) (j:=(81271:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h6 (by norm_num) (by norm_num) (misses 6 (by decide))
     linarith only[q]
   have h8:(433839:ℚ)/1000000≤ S 17:=by
     have q:=growth59 (u:=S 15) (v:=S 16) (w:=S 17) (h:=(343003:ℚ)/1000000) (j:=(90836:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h7 (by norm_num) (by norm_num) (misses 7 (by decide))
     linarith only[q]
   have h9:(533158:ℚ)/1000000≤ S 19:=by
     have q:=growth59 (u:=S 17) (v:=S 18) (w:=S 19) (h:=(433839:ℚ)/1000000) (j:=(99319:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h8 (by norm_num) (by norm_num) (misses 8 (by decide))
     linarith only[q]
   have h10:(639712:ℚ)/1000000≤ S 21:=by
     have q:=growth59 (u:=S 19) (v:=S 20) (w:=S 21) (h:=(533158:ℚ)/1000000) (j:=(106554:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h9 (by norm_num) (by norm_num) (misses 9 (by decide))
     linarith only[q]
   have h11:(752110:ℚ)/1000000≤ S 23:=by
     have q:=growth59 (u:=S 21) (v:=S 22) (w:=S 23) (h:=(639712:ℚ)/1000000) (j:=(112398:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h10 (by norm_num) (by norm_num) (misses 10 (by decide))
     linarith only[q]
   have h12:(868839:ℚ)/1000000≤ S 25:=by
     have q:=growth59 (u:=S 23) (v:=S 24) (w:=S 25) (h:=(752110:ℚ)/1000000) (j:=(116729:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h11 (by norm_num) (by norm_num) (misses 11 (by decide))
     linarith only[q]
   have h13:(988288:ℚ)/1000000≤ S 27:=by
     have q:=growth59 (u:=S 25) (v:=S 26) (w:=S 27) (h:=(868839:ℚ)/1000000) (j:=(119449:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h12 (by norm_num) (by norm_num) (misses 12 (by decide))
     linarith only[q]
   have h14:(1108770:ℚ)/1000000≤ S 29:=by
     have q:=growth59 (u:=S 27) (v:=S 28) (w:=S 29) (h:=(988288:ℚ)/1000000) (j:=(120482:ℚ)/1000000)
       (mon (by decide)) (mon (by decide)) (cap _) (by norm_num) h13 (by norm_num) (by norm_num) (misses 13 (by decide))
     linarith only[q]
   linarith only[h14,cap 29]
  have layerCard {V:Type}[Fintype V][DecidableEq V]{A B:Finset V}(h:A⊆B):
   (↑(B\A).card:ℚ)=(B.card:ℚ)-A.card:=by
   rw[card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  have graphRadius59 {V:Type}[Fintype V](G:SimpleGraph V)(v:V)(hd:
   2*(48/13225)*(Fintype.card V:ℚ)≤(G.degree v:ℚ)):
   ∃j:ℕ,j<14 ∧
   (↑((localBall G v (2*j+2)) \ (localBall G v (2*j+1))).card:ℚ)*
   (↑((localBall G v (2*j+3)) \ (localBall G v (2*j+2))).card:ℚ)≤
   (48/13225)*(2*(Fintype.card V:ℚ)*(localBall G v (2*j+2)).card-((localBall G v (2*j+2)).card:ℚ)^2):=by
   classical
   let n:ℚ:=Fintype.card V
   have pos:0<n:=by
     haveI:Nonempty V:=⟨v⟩
     dsimp[n];exact_mod_cast Fintype.card_pos
   let s:ℕ→ℚ:=fun i=>(↑(localBall G v i).card:ℚ)/n
   have mon:Monotone s:=by
     intro i j ij;apply div_le_div_of_nonneg_right _ pos.le
     exact_mod_cast card_le_card (ballMono G v ij)
   have cap(i:ℕ):s i≤1:=by
     apply (div_le_one pos).2
     dsimp[n];exact_mod_cast (Finset.card_le_univ (localBall G v i))
   have bc:G.degree v≤(localBall G v 1).card:=by
     rw[←G.card_neighborFinset_eq_degree];apply card_le_card
     intro x hx;apply (inBall G v x 1).2
     exact ⟨.cons ((G.mem_neighborFinset v x).mp hx) .nil,by simp⟩
   have base:2*(48/13225)≤ s 1:=by
     apply (le_div_iff₀ pos).2
     exact hd.trans (by exact_mod_cast bc)
   obtain ⟨j,hj,h⟩:=cutRadii59 s mon cap base
   refine ⟨j,hj,?_⟩
   rw[layerCard (ballMono G v (by omega:2*j+1≤2*j+2)),layerCard (ballMono G v (by omega:2*j+2≤2*j+3))]
   have eq (i:ℕ):s i*n=(↑(localBall G v i).card:ℚ):=div_mul_cancel₀ _ pos.ne'
   change _ ≤ (48/13225)*(2*n*(localBall G v (2*j+2)).card-((localBall G v (2*j+2)).card:ℚ)^2)
   rw[←eq,←eq,←eq]
   calc _ = ((s (2*j+2)-s (2*j+1))*(s (2*j+3)-s (2*j+2)))*n^2:=by ring
        _ ≤ ((48/13225)*s (2*j+2)*(2-s (2*j+2)))*n^2:=mul_le_mul_of_nonneg_right h (sq_nonneg n)
        _ = _:=by ring
  exact ⟨@ballSingleton, @ballProper, @collarEdge, @graphRadius59⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem part10 :
  let mark {V:Type} [DecidableEq V] (S:Finset V)(x:V):ℚ := if x∈S then 1 else 0;
  let energy {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f g:V→ℚ):ℚ :=
    ∑x:V,∑y:V,if G.Adj x y then f x*g y else 0;
  let localBall {V:Type}[Fintype V](G:SimpleGraph V)(v:V)(i:ℕ):Finset V:=
   {x:V|∃w:G.Walk v x,w.length≤ i}.toFinset;
  let ballParity {V:Type}(G:SimpleGraph V)(v:V)(i:ℕ)(x:V):Prop:=∃w:G.Walk v x,w.length≤ i ∧ Even w.length;
  let badBlock {V:Type}[Fintype V](G:SimpleGraph V)(f:V→Bool)(A B:Finset V):ℚ:=
   ∑x∈A,∑y∈B,if G.Adj x y ∧ f x=f y then (1:ℚ) else 0;
  (∀ {V:Type} [Fintype V] (G H:SimpleGraph V) (_girth:∀u:V,∀w:H.Walk u u,Odd w.length→59≤ w.length) (_price:50*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2) := by
  intro mark energy localBall ballParity badBlock
  have sum_mark : ∀ {V:Type} [Fintype V] [DecidableEq V] (S:Finset V), (∑x:V,mark S x)=(S.card:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.1
  have count : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S T:Finset V), energy G (mark S) (mark T) = (∑x∈S,#(T.filter (G.Adj x)):ℕ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part1).2.2.2.2.2.1
  have all_budget : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (f:V→ℚ) (a:ℚ) (_nf:∀v,0≤ f v) (_deg:∀v,(G.degree v:ℚ)≤ a), energy G f (fun _=>1)≤ a*∑x:V,f x := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.1
  have nzmark : ∀ {V:Type} [DecidableEq V] (S:Finset V) (x:V), 0≤ mark S x := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part2).2.2.2.2.2.2.2.2.1
  have totalEnergy : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], energy G (fun _=>1) (fun _=>1) = 2*(G.edgeSet.ncard:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part3).2.2.2
  have cutInternal : ∀ {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V) [DecidableRel G.Adj] (S:Finset V), energy G (mark S) (mark S)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part8).1
  have bipartiteEditThreshold : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (A B:Finset V) (_disj:Disjoint A B) (_sz:A.card+B.card=Fintype.card V) (_price:1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part8).2
  have ballSingleton : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (v:V) (i:ℕ), v∈localBall G v i := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part9).1
  have ballProper : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (v:V) {i:ℕ} (_bd:i≤28) (_girth:∀u:V,∀w:G.Walk u u,Odd w.length→59≤ w.length) {x y:V} (_hx:x∈localBall G v i) (_hy:y∈localBall G v i) (_xy:G.Adj x y), ¬ (ballParity G v i x ↔ ballParity G v i y) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part9).2.1
  have collarEdge : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (v:V) (i:ℕ) {x y:V} (_hx:x∈localBall G v (i+1)) (_hy:y∉localBall G v (i+1)) (_xy:G.Adj x y), (x∈localBall G v (i+1) \ localBall G v i) ∧
     (y∈localBall G v (i+2) \ localBall G v (i+1)) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part9).2.2.1
  have graphRadius59 : ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (v:V) (_hd:
     2*(48/13225)*(Fintype.card V:ℚ)≤(G.degree v:ℚ)), ∃j:ℕ,j<14 ∧
     (↑((localBall G v (2*j+2)) \ (localBall G v (2*j+1))).card:ℚ)*
     (↑((localBall G v (2*j+3)) \ (localBall G v (2*j+2))).card:ℚ)≤
     (48/13225)*(2*(Fintype.card V:ℚ)*(localBall G v (2*j+2)).card-((localBall G v (2*j+2)).card:ℚ)^2) := (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part9).2.2.2
  have badTurn {V:Type}[Fintype V](G:SimpleGraph V)(f:V→Bool)(A B:Finset V):
   badBlock G f A B=badBlock G f B A:=by
   classical
   unfold badBlock;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _
   by_cases h:G.Adj x y ∧ f x=f y
   · simp[h,h.1.symm,h.2]
   · have h':¬(G.Adj y x ∧ f y=f x):=fun k=>h ⟨k.1.symm,k.2.symm⟩
     simp[h,h']
  have badSplit {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(f:V→Bool)(A B:Finset V)
   (disj:Disjoint A B)(cover:A∪B=univ):
   badBlock G f univ univ=badBlock G f A A+2*badBlock G f A B+badBlock G f B B:=by
   rw[←cover];unfold badBlock
   simp_rw[sum_union disj,sum_add_distrib]
   have sym:=badTurn G f A B;unfold badBlock at sym
   linarith only[sym]
  have blockSupport {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)(f:V→Bool)
   (S T X Y:Finset V)
   (bound:∀x∈S,∀y∈T,G.Adj x y → x∈X ∧ y∈Y):
   badBlock G f S T≤(X.card:ℚ)*Y.card:=by
   classical
   have mk (F U:Finset V):(∑x∈F,mark U x)≤(U.card:ℚ):=by
     rw[←sum_mark U]
     apply sum_le_sum_of_subset_of_nonneg (subset_univ F)
     intro x _ _;exact nzmark _ _
   have r(x:V)(xs:x∈S):
      (∑y∈T,if G.Adj x y ∧ f x=f y then (1:ℚ) else 0)≤ mark X x*(Y.card:ℚ):=by
     by_cases xx:x∈X
     · simp only[mark,if_pos xx,one_mul]
       apply le_trans _ (mk T Y);apply sum_le_sum;intro y yt
       by_cases eq:G.Adj x y ∧ f x=f y
       · simp[eq,mark,(bound x xs y yt eq.1).2]
       · simpa only[if_neg eq] using nzmark Y y
     · simp only[mark,if_neg xx,zero_mul];apply le_of_eq;apply sum_eq_zero
       intro y yt
       exact if_neg (fun eq=>xx (bound x xs y yt eq.1).1)
   calc badBlock G f S T ≤ ∑x∈S,mark X x*(Y.card:ℚ):=sum_le_sum r
        _ = (∑x∈S,mark X x)*(Y.card:ℚ):=(sum_mul _ _ _).symm
        _ ≤ _:=mul_le_mul_of_nonneg_right (mk S X) (by positivity)
  have blockNull {V:Type}[Fintype V](G:SimpleGraph V)(f:V→Bool)(S:Finset V)
   (proper:∀x∈S,∀y∈S,G.Adj x y→f x≠f y):badBlock G f S S=0:=by
   classical
   unfold badBlock;apply sum_eq_zero;intro x hx;apply sum_eq_zero;intro y hy
   exact if_neg (fun h=>proper x hx y hy h.1 h.2)
  have blockRestrict {V:Type}[Fintype V](G:SimpleGraph V)(f:V→Bool)(C:Finset V)
   (h: (↥C)→Bool)(agree:∀x:↥C,f x.1=h x):
   badBlock G f C C=badBlock (G.induce (C:Set V)) h univ univ:=by
   classical
   unfold badBlock
   rw[←Finset.sum_coe_sort C]
   apply sum_congr rfl;intro x _;rw[←Finset.sum_coe_sort C]
   apply sum_congr rfl;intro y _
   change (if G.Adj x.1 y.1 ∧ f x.1=f y.1 then (1:ℚ) else 0)=
      (if G.Adj x.1 y.1 ∧ h x=h y then (1:ℚ) else 0)
   rw[agree,agree]
  have oddGirthInduced59 {V:Type}(G:SimpleGraph V)(R:Finset V)
   (girth:∀u:V,∀w:G.Walk u u,Odd w.length→59≤ w.length):
   ∀u:↥R,∀w:(G.induce (R:Set V)).Walk u u,Odd w.length→59≤ w.length:=by
   intro u w hw
   let emb:(G.induce (R:Set V)) →g G :=(SimpleGraph.Embedding.induce (G:=G) (R:Set V)).toHom
   have el:(w.map emb).length=w.length:=by simp
   exact el ▸ girth (emb u) (w.map emb) (el.symm ▸ hw)
  have color59 (N:ℕ):∀(V:Type)[Fintype V](G:SimpleGraph V),Fintype.card V=N →
   (∀u:V,∀w:G.Walk u u,Odd w.length→59≤ w.length) →
   ∃f:V→Bool,badBlock G f univ univ ≤ 2*(48/13225)*(Fintype.card V:ℚ)^2:=by
   induction N using Nat.strong_induction_on with
   | h N ih =>
     intro V _ G order girth
     classical
     let n:ℚ:=Fintype.card V
     by_cases small:∀v:V,(G.degree v:ℚ)≤2*(48/13225)*n
     · refine ⟨fun _=>false,?_⟩
       have eq:badBlock G (fun _=>false) univ univ=energy G (fun _=>1) (fun _=>1):=by simp[badBlock,energy]
       rw[eq];have q:=all_budget G (fun _=>1) (2*(48/13225)*n) (fun _=>by norm_num) small
       simpa [n,pow_two,mul_assoc] using q
     · push Not at small
       obtain ⟨v,hv⟩:=small
       obtain ⟨j,hj,bdr⟩:=graphRadius59 G v hv.le
       let B:=localBall G v (2*j+2)
       let R:Finset V:=univ\B
       let L:=localBall G v (2*j+2)\localBall G v (2*j+1)
       let U:=localBall G v (2*j+3)\localBall G v (2*j+2)
       have cov:B∪R=univ:=by ext x;by_cases h:x∈B <;> simp[R,h]
       have ds:Disjoint B R:=Finset.disjoint_left.mpr (fun x hx hr=>(mem_sdiff.mp hr).2 hx)
       have sizes:B.card+R.card=Fintype.card V:=by
         rw[←card_union_of_disjoint ds,cov,card_univ]
       have strict:R.card<N:=by
         have bpos:0<B.card:=card_pos.mpr ⟨v,ballSingleton G v _⟩
         omega
       obtain ⟨g,pay⟩:=ih R.card strict (↥R) (G.induce (R:Set V)) (by simp) (oddGirthInduced59 G R girth)
       simp only[Fintype.card_coe] at pay
       let f:V→Bool:=fun x=>if hr:x∈R then g ⟨x,hr⟩ else decide (ballParity G v (2*j+2) x)
       refine ⟨f,?_⟩
       have rin:=blockRestrict G f R g (fun x=>by simp[f,x.2])
       have bin:badBlock G f B B=0:=by
         apply blockNull;intro x hx y hy adj same
         have xr:x∉R:=fun q=>Finset.disjoint_left.mp ds hx q
         have yr:y∉R:=fun q=>Finset.disjoint_left.mp ds hy q
         have ne:=ballProper G v (i:=2*j+2) (by omega) girth hx hy adj
         apply ne
         have e:decide (ballParity G v (2*j+2) x)=decide (ballParity G v (2*j+2) y):=by simpa[f,xr,yr] using same
         by_cases xp:ballParity G v (2*j+2) x <;> by_cases yp:ballParity G v (2*j+2) y <;> simp_all
       have cb:badBlock G f B R≤(L.card:ℚ)*U.card:=by
         apply blockSupport G f B R L U
         intro x hx y hy adj
         exact collarEdge G v (2*j+1) hx (mem_sdiff.mp hy).2 adj
       have pr:(L.card:ℚ)*U.card≤(48/13225)*(2*n*B.card-(B.card:ℚ)^2):=bdr
       rw[badSplit G f B R ds cov,bin,zero_add,rin]
       have sz:(B.card:ℚ)+R.card=n:=by dsimp[n];exact_mod_cast sizes
       change _≤2*(48/13225)*n^2
       calc _ ≤ 2*((48/13225)*(2*n*B.card-(B.card:ℚ)^2))+2*(48/13225)*(R.card:ℚ)^2:=add_le_add (mul_le_mul_of_nonneg_left (cb.trans pr) (by norm_num : (0:ℚ)≤2)) pay
            _ = _:=by rw[←sz];ring
  have blockEdit {V:Type}[Fintype V](G H:SimpleGraph V)(f:V→Bool):
   badBlock G f univ univ≤ badBlock H f univ univ+2*((G.edgeSet\H.edgeSet).ncard:ℚ):=by
   classical
   let F:=G\H
   have rt:F.edgeSet=G.edgeSet\H.edgeSet:=SimpleGraph.edgeSet_sdiff G H
   rw[←rt,←totalEnergy F]
   unfold badBlock energy
   rw[←sum_add_distrib];apply sum_le_sum;intro x _
   rw[←sum_add_distrib];apply sum_le_sum;intro y _
   by_cases g:G.Adj x y <;> by_cases h:H.Adj x y <;> by_cases e:f x=f y <;>
     simp[F,SimpleGraph.sdiff_adj,g,h,e]
  have colorCost {V:Type}[Fintype V](G:SimpleGraph V)(f:V→Bool)(A:Finset V)(c:Bool)
   (bc:∀x∈A,f x=c):
   badBlock G f A A=2*((G.induce (A:Set V)).edgeSet.ncard:ℚ):=by
   classical
   rw[←cutInternal G A,count];unfold badBlock
   push_cast;apply sum_congr rfl;intro x hx
   have row:(∑y∈A,if G.Adj x y ∧ f x=f y then (1:ℚ) else 0)=∑y∈A,if G.Adj x y then 1 else 0:=by
     apply sum_congr rfl;intro y hy;rw[bc x hx,bc y hy];simp
   rw[row,←sum_filter];simp
  have edit59 {V:Type}[Fintype V](G H:SimpleGraph V)
   (girth:∀u:V,∀w:H.Walk u u,Odd w.length→59≤ w.length)
   (price:50*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2):
   ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
   classical
   obtain ⟨f,co⟩:=color59 (Fintype.card V) V H rfl girth
   have move:=blockEdit G H f
   let A:Finset V:=univ.filter (fun x=>f x=true)
   let B:Finset V:=univ.filter (fun x=>f x=false)
   have a (x:V):x∈A↔f x=true:=by simp[A]
   have b (x:V):x∈B↔f x=false:=by simp[B]
   have disj:Disjoint A B:=Finset.disjoint_left.mpr (fun x xa xb=>Bool.noConfusion (((a x).mp xa).symm.trans ((b x).mp xb)))
   have cover:A∪B=univ:=by ext x;cases t:f x <;> simp [A,B,t]
   have cross:badBlock G f A B=0:=by
     unfold badBlock;apply sum_eq_zero;intro x hx;apply sum_eq_zero;intro y hy
     rw[(a x).mp hx,(b y).mp hy];simp
   have split:=badSplit G f A B disj cover
   rw[cross,colorCost G f A true (fun x=> (a x).mp),colorCost G f B false (fun x=> (b x).mp)] at split
   have sz:A.card+B.card=Fintype.card V:=by rw[←card_union_of_disjoint disj,cover,card_univ]
   apply bipartiteEditThreshold G A B disj sz
   have rp:(50:ℚ)*(G.edgeSet\H.edgeSet).ncard≤(Fintype.card V:ℚ)^2:=by exact_mod_cast price
   exact_mod_cast (show (1058:ℚ)*((↑(G.induce (A:Set V)).edgeSet.ncard:ℚ)+(↑(G.induce (B:Set V)).edgeSet.ncard:ℚ))≤25*(Fintype.card V:ℚ)^2 by
     linarith only[co,rp,move,split])
  exact @edit59

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem oddNine :
  let noShort  {V:Type}(G:SimpleGraph V):Prop:=
   (∀v x y,G.Adj v x→ G.Adj v y→¬G.Adj x y) ∧
   (∀a b c d e,G.Adj a b→ G.Adj b c→ G.Adj c d→ G.Adj d e→¬G.Adj e a);
  let noSeven {V:Type}(G:SimpleGraph V):Prop:= noShort G ∧
    ∀v x y z d e f,G.Adj v x→G.Adj x y→G.Adj y z→G.Adj z d→G.Adj d e→G.Adj e f→¬G.Adj f v;
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (_sh:noSeven G), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 122*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  intro noShort noSeven
  exact (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part5).2.1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem noSevenOfOddGirth :
  let noShort  {V:Type}(G:SimpleGraph V):Prop:=
   (∀v x y,G.Adj v x→ G.Adj v y→¬G.Adj x y) ∧
   (∀a b c d e,G.Adj a b→ G.Adj b c→ G.Adj c d→ G.Adj d e→¬G.Adj e a);
  let noSeven {V:Type}(G:SimpleGraph V):Prop:= noShort G ∧
    ∀v x y z d e f,G.Adj v x→G.Adj x y→G.Adj y z→G.Adj z d→G.Adj d e→G.Adj e f→¬G.Adj f v;
  ∀ {V:Type} (H:SimpleGraph V) (_girth:∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length), noSeven H := by
  intro noShort noSeven
  exact (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part5).2.2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem nineEdit71 :
  ∀ {V:Type} [Fintype V] (G H:SimpleGraph V) (_girth:∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) (_price:71*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  exact (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part7)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem bipartiteEditThreshold :
  ∀ {V:Type} [Fintype V] (G:SimpleGraph V) (A B:Finset V) (_disj:Disjoint A B) (_sz:A.card+B.card=Fintype.card V) (_price:1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  exact (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part8).2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem edit59 :
  ∀ {V:Type} [Fintype V] (G H:SimpleGraph V) (_girth:∀u:V,∀w:H.Walk u u,Odd w.length→59≤ w.length) (_price:50*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2), ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2 := by
  exact (@OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2.part10)

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem oddNineFacts {V0:Type}[Fintype V0](G0 H0:SimpleGraph V0)
 (girth0:∀v:V0,∀w:H0.Walk v v,Odd w.length→9≤ w.length):
 (∃S:Finset V0,S.card=Fintype.card V0/2 ∧ 122*(H0.induce (S:Set V0)).edgeSet.ncard≤(Fintype.card V0)^2) ∧
 (71*(G0.edgeSet\H0.edgeSet).ncard≤ Fintype.card V0^2 →
  ∃S:Finset V0,S.card=Fintype.card V0/2 ∧ 50*(G0.induce (S:Set V0)).edgeSet.ncard≤(Fintype.card V0)^2) :=by
  classical
  exact ⟨oddNine H0 (noSevenOfOddGirth H0 girth0),fun price0=>nineEdit71 G0 H0 girth0 price0⟩

def H1 : Prop :=
  ∀(V:Type)[Fintype V](G H:SimpleGraph V),(∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) →
    ¬ (∀v:V,∀w:H.Walk v v,Odd w.length→59≤ w.length) →
    Fintype.card V^2 < 71*(G.edgeSet\H.edgeSet).ncard →
    50*(G.edgeSet\H.edgeSet).ncard ≤ Fintype.card V^2 →
    ¬ (∃A B:Finset V,Disjoint A B ∧ A.card+B.card=Fintype.card V ∧ 1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2) →
    ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    Fintype.card V ^ 2 < 12 * G.edgeSet.ncard →
    20 * G.edgeSet.ncard ≤ 3 * Fintype.card V ^ 2 →
    (∀ v : V, (∀ x : V, (G.neighborSet x).ncard ≤ (G.neighborSet v).ncard) → 7 * (Fintype.card V)^2 < 512 * (G.induce ({y : V | ∃ x : V, G.Adj v x ∧ G.Adj x y} : Set V)).edgeSet.ncard) →
    (¬ (∃ (H : SimpleGraph V) (v : V), H.CliqueFree 3 ∧ (∀ x : V, (H.neighborSet x).ncard ≤ (H.neighborSet v).ncard) ∧ ¬ (∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1600 * (G.edgeSet \ H.edgeSet).ncard ≤ 7 * (Fintype.card V)^2)) →
    8 * G.edgeSet.ncard ≤ Fintype.card V^2 →
    (¬ (∃H:SimpleGraph V,H.CliqueFree 3 ∧ (∀v:V,¬ ∃ b c d e : V, [v,b,c,d,e].Nodup ∧ H.Adj v b ∧ H.Adj b c ∧ H.Adj c d ∧ H.Adj d e ∧ H.Adj e v) ∧ 1225*(G.edgeSet\H.edgeSet).ncard≤12*(Fintype.card V)^2)) →
    (¬∃H:SimpleGraph V,(∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) ∧ 50*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2) →
    ¬ (∃A B:Finset V,Disjoint A B ∧ A.card+B.card=Fintype.card V ∧ 1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2) →
    ∃ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce V').edgeSet.ncard ≤ Fintype.card V ^ 2


theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1.H2 :=by
 intro band far V _ G tri lo hi localCost pentFar density oldFar
 classical
 have liftHalf:(∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2) →
    ∃T:Set V,2*T.ncard+1≥Fintype.card V ∧ 50*(G.induce T).edgeSet.ncard≤(Fintype.card V)^2:=by
   rintro ⟨S,sz,bd⟩
   exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,sz];omega,bd⟩
 by_cases cut:(∃A B:Finset V,Disjoint A B ∧ A.card+B.card=Fintype.card V ∧ 1058*((G.induce (A:Set V)).edgeSet.ncard+(G.induce (B:Set V)).edgeSet.ncard)≤25*(Fintype.card V)^2)
 · obtain ⟨A,B,ds,sz,price⟩:=cut
   exact liftHalf (bipartiteEditThreshold G A B ds sz price)
 by_cases near:∃H:SimpleGraph V,(∀v:V,∀w:H.Walk v v,Odd w.length→9≤ w.length) ∧ 50*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2
 · obtain ⟨H,girth,price⟩:=near
   apply liftHalf
   by_cases large:(∀v:V,∀w:H.Walk v v,Odd w.length→59≤ w.length)
   · exact edit59 G H large price
   by_cases cheap:71*(G.edgeSet\H.edgeSet).ncard≤ Fintype.card V^2
   · exact (oddNineFacts G H girth).2 cheap
   exact band V G H girth large (lt_of_not_ge cheap) price cut
 · exact far V G tri lo hi localCost pentFar density oldFar near cut
end OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R1_H2_R2
