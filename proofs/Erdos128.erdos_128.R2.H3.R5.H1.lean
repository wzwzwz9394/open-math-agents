import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
/-
# Sparse halves at negative adjacency inertia at most three

Every finite triangle-free graph with at most three negative adjacency
eigenvalues, counted with multiplicity, has an honest floor(n/2)-vertex set
spanning at most n²/50 unordered edges. This version works directly with the actual graph fibres and rounds to
a genuine half on the original vertex set.

Every graph in the class maps globally to one of two explicit targets: the
eight-vertex Andrásfai graph A3 or the nine-vertex two-pair graph B2. With no
pentagon it is bipartite, by explicit negative Gram witnesses for the possible
shortest odd cycles. With a pentagon a connected graph maps to C5 or contains
a pendant-on-pentagon seed. All 27 possible pair obstructions have four
strictly negative directions, certified over the integers. An exact finite
contact atlas for the remaining nineteen types gives the two homomorphisms.
A component containing the pentagon-plus-leaf seed contains every edge,
since the union of the seed with a disjoint edge has negative index four.

For B2 the proof checks a 26-terminal two-coordinate quota and quadratic
moment certificate entirely in the kernel. The multipliers are purely products of linear quota inequalities. All
large-independent-set cases, chamber overlaps, zero weights, disconnected
graphs, and the final rounding to actual vertices are included.

The numerical class theorem was previously obtained by J. Núñez
Gallego-Albertos, 'Spectral inertia, linear balance, and structural
restrictions on minimal counterexamples' (Jotanune/erdos-128-formalization).
This provides an independent complete formalization via different explicit
targets. Credit @iskamag's merged R2 for the BMRS generalized Andrásfai
bound (Bedenknecht–Mota–Reiher–Schacht, arXiv:1609.05712), the large
independent set case and finite induced-edge accounting. The rounding
specializes @bigdegenenergy #260573 and @damred #344721. This is not a
solution of unrestricted Erdős #128 or of the four-negative-eigenvalue case.
-/

namespace Erdos128InertiaThree
-- ErdosCycleEdges
section
namespace ErdosCycleFrame
open Finset SimpleGraph
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

end ErdosCycleFrame
end

-- ErdosFiniteAndrasfai
section
namespace ErdosFiniteAndrasfai
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R2
def Rel(d:ℕ)(i j:Fin (3*d-1)):Prop:=d≤(j.val+(3*d-1)-i.val)%(3*d-1) ∧ (j.val+(3*d-1)-i.val)%(3*d-1)<2*d
instance(d:ℕ)(i j:Fin (3*d-1)):Decidable (Rel d i j):=by unfold Rel;infer_instance
theorem exactHalf{V:Type}[Fintype V](G:SimpleGraph V)(d:ℕ)(hd:1≤ d)(f:V→ Fin (3*d-1))
 (map:∀i j,G.Adj i j → Rel d (f i) (f j)):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 have ex:∃U:Set V,2*U.ncard+1≥ Fintype.card V ∧ 50*(G.induce U).edgeSet.ncard≤ Fintype.card V^2:=by
  by_contra! h
  exact not_hom_andrasfai G (fun U hu=>h U hu) (fun H=>five_mul_edges_lt_sq H) d hd f map
 obtain ⟨U,hu,ec⟩:=ex
 let S:=U.toFinset
 have su:(S:Set V)=U:=by simp[S]
 have sc:S.card=U.ncard:=by rw[←su,Set.ncard_coe_finset]
 obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq (show Fintype.card V/2≤ S.card by omega)
 have b:∑u∈T,(T.filter (G.Adj u)).card≤∑u∈S,(S.filter (G.Adj u)).card:=
  (Finset.sum_le_sum (fun u _=>Finset.card_le_card (Finset.filter_subset_filter _ ts))).trans (Finset.sum_le_sum_of_subset ts)
 rw[←ErdosCycleFrame.two_mul_induce_edgeSet_ncard,←ErdosCycleFrame.two_mul_induce_edgeSet_ncard,su]at b
 exact ⟨T,sz,by omega⟩
end ErdosFiniteAndrasfai
end

-- H14MomentSound
section
namespace H14Moment
open Finset
variable {n:ℕ}
abbrev Vec (n:ℕ):=Fin n→ℤ
abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
def lval (a:Vec n)(w:Fin n→ℝ):ℝ:=∑i,(a i:ℝ)*w i
def qval (A:Mat n)(w:Fin n→ℝ):ℝ:=∑i,∑j,(A i j:ℝ)*w i*w j
def out (a b:Vec n):Mat n:=fun i j=>a i*b j
def sym (a b:Vec n):Mat n:=fun i j=>a i*b j+a j*b i
theorem valAdd (A B:Mat n)(w:Fin n→ℝ):
 qval (fun i j=>A i j+B i j) w=qval A w+qval B w:=by
 simp [qval,add_mul,sum_add_distrib]
theorem valScale (a:ℤ)(A:Mat n)(w:Fin n→ℝ):
 qval (fun i j=>a*A i j) w=(a:ℝ)*qval A w:=by
 simp only [qval,Int.cast_mul,Finset.mul_sum]
 apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
theorem valOut (a b:Vec n)(w:Fin n→ℝ):qval (out a b) w=lval a w*lval b w:=by
 unfold qval out lval
 rw[Finset.sum_mul]
 apply sum_congr rfl;intro i _;rw[Finset.mul_sum];apply sum_congr rfl;intro j _;push_cast;ring
theorem valSym (a b:Vec n)(w:Fin n→ℝ):
 qval (sym a b) w=2*lval a w*lval b w:=by
 have h:sym a b=fun i j=>out a b i j+out b a i j:=by funext i j;simp [out,sym,mul_comm]
 rw[h,valAdd,valOut,valOut];ring
theorem valMono (A B:Mat n)(w:Fin n→ℝ)(h:∀i j,A i j≤ B i j)(hw:∀i,0≤ w i):
 qval A w≤ qval B w:=by
 apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h i j) (hw i)) (hw j)
def lsum {K:Type} (t:List K)(g:K→ Vec n):Vec n:=fun i=>(t.map (fun k=>g k i)).sum
def qsum {K:Type} (t:List K)(g:K→ Mat n):Mat n:=fun i j=>(t.map (fun k=>g k i j)).sum
theorem qsumEval {K:Type}(t:List K)(g:K→ Mat n)(w:Fin n→ℝ):
 qval (qsum t g) w=(t.map fun k=>qval (g k) w).sum:=by
 induction t with
 | nil =>simp [qsum,qval]
 | cons x t ih =>
   have h:qsum (x::t) g=fun i j=>g x i j+qsum t g i j:=by rfl
   rw[h,valAdd,ih];rfl
theorem lsumEval {K:Type}(t:List K)(g:K→ Vec n)(w:Fin n→ℝ):
 lval (lsum t g) w=(t.map fun k=>lval (g k) w).sum:=by
 induction t with
 | nil =>simp [lsum,lval]
 | cons x t ih =>
   have h:lval (lsum (x::t) g) w=lval (g x) w+lval (lsum t g) w:=by
    simp [lsum,lval,add_mul,sum_add_distrib]
   rw[h,ih];rfl
theorem capProof (D:ℕ)(d0:0<D)(S U:Vec n)(w:Fin n→ℝ)(hw:∀i,0≤ w i)
 (U0:0≤ lval U w)(h:∀i,2*((D:ℤ)*S i+U i)≤ D):
 2*lval S w ≤ ∑i,w i:=by
 have pt(i):2*((D:ℝ)*(S i:ℝ)+U i)*w i≤(D:ℝ)*w i:=by
  apply mul_le_mul_of_nonneg_right _ (hw i);exact_mod_cast h i
 have su:=sum_le_sum (s:=univ) (fun i _=>pt i)
 have eq: (∑i,2*((D:ℝ)*(S i:ℝ)+U i)*w i)=2*D*lval S w+2*lval U w:=by
  simp only [lval,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 rw[eq,←mul_sum] at su
 have pos:0<(D:ℝ):=by exact_mod_cast d0
 by_contra! bad;nlinarith [mul_pos pos (sub_pos.mpr bad)]
end H14Moment
end

-- H14FillSound
section
namespace H14Moment
open Finset
variable {n:ℕ}
abbrev Wt (n:ℕ):=Fin n→ℝ
def form (A:Mat n)(x y:Wt n):ℝ:=∑i,∑j,(A i j:ℝ)*x i*y j
def dotA (A:Mat n)(k:Fin n)(x:Wt n):ℝ:=∑j,(A k j:ℝ)*x j
def spike (k:Fin n)(t:ℝ):Wt n:=fun i=>if i=k then t else 0
theorem formSwap (A:Mat n)(s:∀i j,A i j=A j i)(x y:Wt n):form A x y=form A y x:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[s j i];ring
theorem formAddL (A:Mat n)(x y z:Wt n):form A (fun i=>x i+y i) z=form A x z+form A y z:=by
 simp [form,mul_add,add_mul,sum_add_distrib]
theorem formAddR (A:Mat n)(x y z:Wt n):form A x (fun i=>y i+z i)=form A x y+form A x z:=by
 simp [form,mul_add,sum_add_distrib]
theorem formSpike (A:Mat n)(k:Fin n)(t:ℝ)(y:Wt n):form A (spike k t) y=t*dotA A k y:=by
 unfold form spike dotA
 rw[Finset.sum_eq_single k]
 · simp only[ite_true,mul_sum];apply sum_congr rfl;intro j _;ring
 · intro i _ ne;simp [ne]
 · simp
theorem dotSpike (A:Mat n)(k:Fin n)(t:ℝ):dotA A k (spike k t)=(A k k:ℝ)*t:=by
 simp [dotA,spike,mul_ite]
theorem quadraticFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(kk:A k k=0)(t:ℝ)(x:Wt n):
 qval A (fun i=>x i+spike k t i)=qval A x+2*t*dotA A k x:=by
 change form A (fun i=>x i+spike k t i) (fun i=>x i+spike k t i)=form A x x+_
 rw[formAddL,formAddR,formAddR,formSwap A sy x (spike k t),formSpike,formSpike,dotSpike,kk]
 simp;ring
def indicator (S:Finset (Fin n)):Vec n:=fun i=>if i∈S then 1 else 0
def restrict (S:Finset (Fin n))(w:Wt n):Wt n:=fun i=>if i∈S then w i else 0
lemma indicatorL (S:Finset (Fin n))(w:Wt n):
 lval (indicator S) w=∑i,restrict S w i:=by simp [lval,indicator,restrict,ite_mul]
def masked (A:Mat n)(S:Finset (Fin n)):Mat n:=fun i j=>if i∈S ∧ j∈S then A i j else 0
lemma maskQ (A:Mat n)(S:Finset (Fin n))(w:Wt n):qval (masked A S) w=qval A (restrict S w):=by
 unfold qval;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
 by_cases a:i∈S <;> by_cases b:j∈S <;> simp [masked,restrict,a,b]
def nbrMask (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Vec n:=fun j=>if j∈S then A k j else 0
lemma nbrL (A:Mat n)(k:Fin n)(S:Finset (Fin n))(w:Wt n):
 lval (nbrMask A k S) w=dotA A k (restrict S w):=by
 unfold lval dotA;apply sum_congr rfl;intro j _;by_cases b:j∈S <;> simp [nbrMask,restrict,b]
def cand (A:Mat n)(k:Fin n)(S:Finset (Fin n)):Mat n:=
 fun i j=> 2*masked A S i j+sym (fun _=>1) (nbrMask A k S) i j+(-2)*sym (indicator S) (nbrMask A k S) i j
noncomputable def fillWeight (k:Fin n)(S:Finset (Fin n))(w:Wt n):Wt n:=
 fun i=>restrict S w i+spike k ((∑j,w j)/2-lval (indicator S) w) i
theorem costFill (A:Mat n)(sy:∀i j,A i j=A j i)(k:Fin n)(hkk:A k k=0)(S:Finset (Fin n))(w:Wt n):
 qval (cand A k S) w=2*qval A (fillWeight k S w):=by
 unfold cand fillWeight
 rw[valAdd,valAdd,valScale,valScale,valSym,valSym,maskQ,nbrL,quadraticFill A sy k hkk]
 simp only[lval,Int.cast_one,one_mul,Int.cast_ofNat,Int.cast_neg];ring
theorem capsFill (k:Fin n)(S:Finset (Fin n))(notin:k∉S)(w:Wt n)(w0:∀i,0≤ w i)
 (lo:2*lval (indicator S) w≤∑i,w i)(hi:(∑i,w i)≤2*(lval (indicator S) w+w k)):
 (∀i,0≤ fillWeight k S w i ∧ fillWeight k S w i≤ w i) ∧ (∑i,fillWeight k S w i)=(∑i,w i)/2:=by
 constructor
 · intro i;by_cases e:i=k
   · subst i;simp [fillWeight,restrict,spike,notin];constructor <;> linarith
   · by_cases s:i∈S <;> simp [fillWeight,restrict,spike,e,s,w0]
 · simp only[fillWeight,sum_add_distrib,spike,Finset.sum_ite_eq',Finset.mem_univ,if_true]
   rw[←indicatorL];ring
end H14Moment
end

-- H14LeafSound
section
namespace H14Moment
open Finset
variable {n:ℕ}
abbrev totalW (w:Wt n):ℝ:=∑i,w i
def normMat (n:ℕ):Mat n:=fun _ _=>1
theorem valNorm (w:Wt n):qval (normMat n) w=(totalW w)^2:=by
 have eq:normMat n=out (fun _=>1) (fun _=>1):=by funext i j;rfl
 rw[eq,valOut];simp [lval,pow_two]
theorem cubeContradiction {g:Vec n}(w:Wt n)(hw:∀i,0≤ w i)(pos:0<lval g w)(neg:∀i,g i≤0):False:=by
 have h:lval g w≤0:=by apply sum_nonpos;intro i _;exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg i) (hw i)
 exact (not_lt_of_ge h) pos
structure Pivot (n:ℕ) where
 s:Finset (Fin n)
 k:Fin n
 m:ℕ
def feasible (w:Wt n)(p:Pivot n):Prop:=p.k∉p.s ∧ 2*lval (indicator p.s) w≤ totalW w ∧ totalW w≤2*(lval (indicator p.s) w + w p.k)
def folded (A:Mat n)(l:List (Pivot n))(P:Mat n):Mat n:=fun i j=>qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v) i j+P i j
theorem pivSum (A:Mat n)(w:Wt n)(l:List (Pivot n)):
 qval (qsum l (fun p u v=>(p.m:ℤ)*cand A p.k p.s u v)) w=
 (l.map fun p=>(p.m:ℝ)*qval (cand A p.k p.s) w).sum:=by
 rw[qsumEval];congr 1;apply List.map_congr_left;intro p _;rw[valScale];norm_cast
lemma sumBelow (F:Pivot n→ℝ)(l:List (Pivot n))(t:ℝ)
 (ne:l≠[])(mp:∀p∈l,0<p.m)(hs:∀p∈l,t<F p):
 ((l.map Pivot.m).sum:ℝ)*t < (l.map (fun p=>(p.m:ℝ)*F p)).sum:=by
 induction l with
 | nil =>exact False.elim (ne rfl)
 | cons p l ih =>
  have hp:(p.m:ℝ)*t<p.m*F p:=mul_lt_mul_of_pos_left (hs p (by simp)) (by exact_mod_cast mp p (by simp))
  cases l with
  | nil =>simpa using hp
  | cons q l =>
    have tail:=ih (by simp) (fun x mem=>mp x (List.mem_cons_of_mem _ mem)) (fun x mem=>hs x (List.mem_cons_of_mem _ mem))
    simp only[List.map_cons,List.sum_cons,Nat.cast_add]at *;nlinarith
theorem leafSound (A:Mat n)(symm:∀i j,A i j=A j i)(loop:∀i,A i i=0)(w:Wt n)(hw:∀i,0≤ w i)
 (l:List (Pivot n))(P:Mat n)(ok:∀p∈l,feasible w p)(Ppos:0≤ qval P w)(ne:l≠[])(mp:∀p∈l,0<p.m)
 (lim:∀i j,25*folded A l P i j ≤ (2*((l.map Pivot.m).sum:ℤ))*normMat n i j):
 ∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2:=by
 have cert:=valMono (fun i j=>25*folded A l P i j) (fun i j=>(2*((l.map Pivot.m).sum:ℤ))*normMat n i j) w lim hw
 rw[valScale,valScale,valNorm]at cert;unfold folded at cert;rw[valAdd,pivSum]at cert
 by_contra! h
 have bad (p)(mem:p∈l): (totalW w)^2/25*2<qval (cand A p.k p.s) w:=by
   obtain ⟨ni,lo,hi⟩:=ok p mem
   obtain ⟨caps,sz⟩:=capsFill p.k p.s ni w hw lo hi
   have u:=h _ caps sz
   rw[costFill A symm _ (loop _)];linarith
 have u:=sumBelow (fun p=>qval (cand A p.k p.s) w) l ((totalW w)^2/25*2) ne mp bad
 simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at cert
 nlinarith only [cert,u,Ppos]
end H14Moment
end

-- ErdosB2Kernel
section
namespace B2Cert
open Finset H14Moment
abbrev Desc:=ℤ×ℕ×ℤ×ℕ
abbrev Rows:=Array Desc
def bits(m:ℕ)(i:Fin 9):ℤ:=if m.testBit i.val then 1 else 0
def sites(m:ℕ):Finset (Fin 9):=univ.filter fun i=>m.testBit i.val
def vec(d:Desc):Vec 9:=fun i=>d.1*bits d.2.1 i+d.2.2.1*bits d.2.2.2 i
def flip(d:Desc):Desc:=(-d.1,d.2.1,-d.2.2.1,d.2.2.2)
def row(L:Rows)(k:ℕ):Vec 9:=vec (L[k]?.getD (0,0,0,0))
def Zone(L:Rows)(w:Wt 9):Prop:=∀d∈L,0≤ lval (vec d) w
theorem rowPos {L:Rows}{w:Wt 9}(h:Zone L w)(k:ℕ):0≤ lval (row L k) w:=by
 cases a:L[k]? with
 | none=>simp [row,a,lval,vec]
 | some d=>simpa [row,a] using h d (Array.mem_of_getElem? a)
theorem flipVal(d:Desc)(w:Wt 9):lval (vec (flip d)) w= -lval (vec d) w:=by
 unfold lval;rw[←sum_neg_distrib];apply sum_congr rfl;intro i _
 simp only[vec,flip,Int.cast_add,Int.cast_mul,Int.cast_neg];ring
theorem zonePush {L:Rows}{w:Wt 9}(h:Zone L w)(d:Desc)(ok:0≤ lval (vec d) w):Zone (L.push d) w:=by
 intro e he;rcases Array.mem_push.mp he with h'|rfl
 · exact h e h'
 · exact ok
def graph :Mat 9:=fun i j=>if i.val=j.val then 0 else
 let v:=max i.val j.val; if Nat.testBit 5677428228 (v*(v-1)/2+min i.val j.val) then 1 else 0
theorem symmetric:∀i j,graph i j=graph j i:=by decide +kernel
theorem noLoops:∀i,graph i i=0:=by decide +kernel
def Conclusion(w:Wt 9):Prop:= ∃x:Wt 9,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval graph x≤(totalW w)^2
abbrev Term:=ℕ×ℕ
structure Cap where
 D:ℕ
 v:List Term
structure Choice where
 s:ℕ
 k:Fin 9
 m:ℕ
 lo:Cap
 hi:Cap
def pivot(e:Choice):Pivot 9:=⟨sites e.s,e.k,e.m⟩
def dualVec(R:ℕ→ Vec 9)(v:List Term):Vec 9:=lsum v fun t i=>(t.2:ℤ)*R t.1 i
theorem lscale (a:ℤ)(v:Vec 9)(w:Wt 9):lval (fun i=>a*v i) w=(a:ℝ)*lval v w:=by
 simp[lval,mul_sum,mul_assoc]
theorem dualNonneg(R:ℕ→ Vec 9)(v:List Term)(w:Wt 9)(h:∀j,0≤ lval (R j) w):0≤ lval (dualVec R v) w:=by
 unfold dualVec;rw[lsumEval];apply List.sum_nonneg;intro a ha
 obtain ⟨t,_,rfl⟩:=List.mem_map.mp ha;rw[lscale];exact mul_nonneg (by positivity) (h t.1)
def capOK(R:ℕ→ Vec 9)(S:Finset (Fin 9))(e:Cap):Prop:=0<e.D ∧ ∀i,2*((e.D:ℤ)*indicator S i+dualVec R e.v i)≤ e.D
instance(R:ℕ→ Vec 9)(S:Finset (Fin 9))(e:Cap):Decidable (capOK R S e):=by unfold capOK;infer_instance
def feasibleOK(R:ℕ→ Vec 9)(e:Choice):Prop:=e.k∉(pivot e).s ∧ 0<e.m ∧ capOK R (pivot e).s e.lo ∧ capOK R (insert e.k (pivot e).s)ᶜ e.hi
instance(R:ℕ→ Vec 9)(e:Choice):Decidable (feasibleOK R e):=by unfold feasibleOK;infer_instance
theorem ofCap(R:ℕ→ Vec 9)(S:Finset (Fin 9))(c:Cap)(w:Wt 9)(hw:∀i,0≤ w i)(h:∀j,0≤ lval (R j) w)(hc:capOK R S c):
 2*lval (indicator S) w≤ totalW w:=capProof c.D hc.1 _ _ w hw (dualNonneg R c.v w h) hc.2
theorem ofFeasible(R:ℕ→ Vec 9)(e:Choice)(w:Wt 9)(hw:∀i,0≤ w i)(h:∀j,0≤ lval (R j) w)(hc:feasibleOK R e):feasible w (pivot e):=by
 obtain ⟨out,_,lo,hi⟩:=hc
 have a:=ofCap R _ e.lo w hw h lo
 have b:=ofCap R _ e.hi w hw h hi
 have poles(i:Fin 9):((indicator (pivot e).s i:ℤ):ℝ)*w i+((indicator (insert e.k (pivot e).s)ᶜ i:ℤ):ℝ)*w i+(if i=e.k then w i else 0)=w i:=by
   by_cases eq:i=e.k
   · subst i;simp[indicator,out]
   · by_cases inside:i∈(pivot e).s <;> simp[indicator,eq,inside]
 have sumPoles:=sum_congr (s₁:=univ) rfl (fun i _=>poles i)
 simp only[sum_add_distrib,sum_ite_eq',mem_univ,if_true]at sumPoles
 change lval (indicator (pivot e).s) w+lval (indicator (insert e.k (pivot e).s)ᶜ) w+w e.k=totalW w at sumPoles
 exact ⟨out,a,by change totalW w≤2*(lval (indicator (pivot e).s) w+w e.k);linarith only[b,sumPoles]⟩
def role(s:ℕ)(i:Fin 9):ℕ:=(s/5^i.val)%5
def defect(s:ℕ):Mat 9:=fun i j=>if (role s i+1)%5=role s j ∨ (role s j+1)%5=role s i then 0 else graph i j
def pen(s:ℕ):Mat 9:=fun i j=>40000*defect s i j+(-2)*normMat 9 i j
def sepVec(s:Array ℤ):Vec 9:=fun i=>s[i.val]?.getD 0
inductive Atom where
 | product (i j:ℕ)
 | uniform
 | five (roles:ℕ)
def source(R:ℕ→ Vec 9):Atom→ Mat 9
 | .product i j=>sym (R i) (R j)
 | .uniform=>fun i j=>25*graph i j+(-4)*normMat 9 i j
 | .five s=>pen s
def Far(w:Wt 9):Prop:=(∀s:ℕ,0≤ qval (pen s) w) ∧ 0≤ qval (fun i j=>25*graph i j+(-4)*normMat 9 i j) w
theorem sourceNonneg(R:ℕ→ Vec 9)(w:Wt 9)(h:∀i,0≤ lval (R i) w)(f:Far w)(a:Atom):0≤ qval (source R a) w:=by
 cases a with
 | product i j=>rw[source,valSym];exact mul_nonneg (mul_nonneg (by norm_num) (h i)) (h j)
 | uniform=>exact f.2
 | five s=>exact f.1 s
structure Data where
 h:List Choice
 r:List (Atom×ℕ)
def combo(R:ℕ→ Vec 9)(v:List (Atom×ℕ)):Mat 9:=qsum v fun t i j=>(t.2:ℤ)*source R t.1 i j
def Valid(R:ℕ→ Vec 9)(d:Data):Prop:=
 d.h.all (fun e=>decide (feasibleOK R e))=true ∧ 0<d.h.length ∧
 ∀i j,25*folded graph (d.h.map pivot) (combo R d.r) i j≤(2*(((d.h.map pivot).map Pivot.m).sum:ℤ))*normMat 9 i j
instance(R:ℕ→ Vec 9)(d:Data):Decidable (Valid R d):=by unfold Valid;infer_instance
theorem normalSound(R:ℕ→ Vec 9)(d:Data)(v:Valid R d)(w:Wt 9)(hw:∀i,0≤ w i)(pos:∀j,0≤ lval (R j) w)(f:Far w):Conclusion w:=by
 obtain ⟨caps,nz,mat⟩:=v
 have allcap(e:Choice)(mem:e∈d.h):feasibleOK R e:=of_decide_eq_true ((List.all_eq_true.mp caps) e mem)
 have ok(p:Pivot 9)(mem:p∈d.h.map pivot):feasible w p:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact ofFeasible R e w hw pos (allcap e he)
 have mp(p:Pivot 9)(mem:p∈d.h.map pivot):0<p.m:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact (allcap e he).2.1
 have zp:0≤ qval (combo R d.r) w:=by
   unfold combo;rw[qsumEval];apply List.sum_nonneg;intro x hx
   obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
   rw[valScale];exact mul_nonneg (by positivity) (sourceNonneg R w pos f t.1)
 have ne:d.h.map pivot≠[]:=by intro he;have:=congrArg List.length he;simp_all
 exact leafSound graph symmetric noLoops w hw _ _ ok zp ne mp mat
inductive Tree where
 | leaf(d:Data)
 | cut(s:Desc)(left right:Tree)
def Check(L:Rows):Tree→ Bool
 | .leaf d=>decide (Valid (row L) d)
 | .cut s l r=>Check (L.push s) l && Check (L.push (flip s)) r
theorem treeSound(t:Tree)(L:Rows)(test:Check L t=true)(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone L w)(f:Far w):Conclusion w:=by
 induction t generalizing L with
 | leaf d=>exact normalSound (row L) d (of_decide_eq_true test) w hw (rowPos hz) f
 | cut s l r il ir=>
   obtain ⟨pl,pr⟩:=Bool.and_eq_true_iff.mp test
   by_cases h:0≤ lval (vec s) w
   · exact il _ pl (zonePush hz s h)
   · exact ir _ pr (zonePush hz (flip s) (by rw[flipVal];linarith))
end B2Cert
end

-- ErdosB2Root
section
namespace B2Proof
open B2Cert H14Moment
def base:Rows:=#[(1,1,0,0),(1,2,0,0),(1,4,0,0),(1,8,0,0),(1,16,0,0),(1,32,0,0),(1,64,0,0),(1,128,0,0),(1,256,0,0),(2,511,-5,11),(2,511,-5,13),(2,511,-5,19),(2,511,-5,21),(2,511,-5,52),(2,511,-5,82),(2,511,-5,112),(2,511,-5,140),(2,511,-5,164),(2,511,-5,266),(2,511,-5,322),(2,511,-5,392),(2,511,-5,480),(1,2,-1,4),(1,8,-1,16),(1,4,-1,16)]
end B2Proof
end

-- ErdosB2Leaf00
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux0:Rows:=((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (1,511,-2,173))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert0:Data:=⟨[⟨328,1,820350,⟨10,[(10,3),(14,2),(18,2),(21,3),(22,5),(24,5)]⟩,⟨2,[(23,2),(27,1)]⟩⟩,⟨336,1,1148490,⟨20,[(14,1),(19,3),(20,1),(22,10),(23,5),(24,10)]⟩,⟨2,[(27,1)]⟩⟩,⟨480,1,1312560,⟨6,[(21,1)]⟩,⟨2,[(22,2),(24,2),(25,1)]⟩⟩,⟨322,3,1476630,⟨6,[(19,1)]⟩,⟨2,[(23,2),(27,1)]⟩⟩,⟨322,4,2078220,⟨6,[(19,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨266,6,1640700,⟨6,[(18,1)]⟩,⟨2,[(23,2),(27,1)]⟩⟩,⟨82,8,710970,⟨6,[(14,1)]⟩,⟨2,[(27,1)]⟩⟩],[(.product 27 20,240636),(.product 27 13,328140),(.product 27 16,87504),(.product 27 14,672687),(.product 22 9,685448),(.product 22 12,470334),(.product 24 12,514086),(.product 25 24,218760),(.product 27 6,1558665),(.product 24 8,5086170),(.product 22 7,1513090),(.product 24 3,875040),(.product 23 14,984420),(.product 26 24,191415),(.product 24 18,1017234),(.product 26 22,1576895),(.product 22 18,495856),(.product 22 14,667218),(.product 22 19,587006),(.product 22 16,131256),(.product 22 20,171360),(.product 25 25,656280),(.product 27 9,65628),(.product 18 18,131256),(.product 18 14,262512),(.product 14 14,131256)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0:Valid (row aux0) cert0:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw0(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux0 w)(f:Far w):Conclusion w:=normalSound _ _ c0 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf01
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux1:Rows:=((((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (-1,511,2,173)).push (1,511,-2,181)).push (1,511,-2,141))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert1:Data:=⟨[⟨328,1,5045151867854405305383725700,⟨10,[(10,3),(14,2),(18,2),(21,3),(22,5),(24,5)]⟩,⟨2,[(28,1)]⟩⟩,⟨322,3,15229722267760794490616493350,⟨6,[(19,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨15,4,7465919804448223097653047000,⟨2,[(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨480,4,11538239697783617514554709000,⟨6,[(21,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨141,5,1900415950223184061220775600,⟨2,[(29,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨338,5,23076479395567235029109418000,⟨2,[(27,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨266,6,2183215942815919784616724350,⟨6,[(18,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨15,8,8129557120399176261888873400,⟨2,[(25,1)]⟩,⟨30,[(14,2),(15,2),(16,2),(21,4),(24,10),(28,5)]⟩⟩],[(.product 16 10,182801915211944371603141272),(.product 16 12,316132685052999507326884576),(.product 18 10,26243839312605875131144044),(.product 28 15,2864198324979227406554168940),(.product 28 20,1660601556504544167781011060),(.product 25 18,2576119399191427282988162480),(.product 28 14,23378132720999486467398430),(.product 28 26,1559170625827949621656330775),(.product 22 10,2369486871270335047760189260),(.product 25 22,25621679328901856539672956750),(.product 24 9,4238229222323132707960618600),(.product 25 24,12548778337981659832822899200),(.product 28 4,1730735954667542627183206350),(.product 22 8,6251765169583411058539773700),(.product 24 24,67871998222256573615027700),(.product 24 18,173450662123544577016181900),(.product 24 16,3891327898076043553928254800),(.product 24 13,4491618015686223916123388680),(.product 22 16,440413855131087099901957520),(.product 22 17,1729981821353961998587483820),(.product 22 15,3001450588050901810975669400),(.product 22 21,3530852174184503085172885460),(.product 28 28,1289567966222874898685526300),(.product 25 25,5014986535311180161554824500),(.product 27 13,190041595022318406122077560),(.product 27 21,2159837810094920298149325920),(.product 28 10,1104805304395620892733506450),(.product 18 18,50376118637635187544198400),(.product 14 14,861220244109077856315129260),(.product 18 16,506174230660406711507535600),(.product 14 13,13272746319019063284716528),(.product 18 15,911595999110985105033124800),(.product 21 18,228351571368528736008096000),(.product 16 13,392149323061926869775715600),(.product 20 16,392149323061926869775715600),(.product 21 16,176768840388365554719014400),(.product 21 20,853075604322407067481325936)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1:Valid (row aux1) cert1:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw1(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux1 w)(f:Far w):Conclusion w:=normalSound _ _ c1 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf02
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux2:Rows:=((((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (-1,511,2,173)).push (1,511,-2,181)).push (-1,511,2,141))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert2:Data:=⟨[⟨140,0,900,⟨6,[(16,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨370,0,1550,⟨2,[(29,1)]⟩,⟨6,[(16,1)]⟩⟩,⟨27,2,1200,⟨2,[(24,2),(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨480,3,1500,⟨6,[(21,1)]⟩,⟨2,[(25,1),(27,1),(28,1)]⟩⟩,⟨15,4,2400,⟨2,[(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨392,6,600,⟨6,[(20,1)]⟩,⟨2,[(25,1),(28,1),(29,1)]⟩⟩,⟨13,7,1800,⟨6,[(10,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨370,7,550,⟨2,[(29,1)]⟩,⟨6,[(10,1)]⟩⟩],[(.product 21 10,66),(.product 25 20,300),(.product 28 21,405),(.product 28 16,555),(.product 22 10,240),(.product 25 22,1950),(.product 28 22,1950),(.product 25 24,1650),(.product 28 24,1950),(.product 28 7,1125),(.product 23 5,600),(.product 16 5,180),(.product 23 14,240),(.product 29 24,1500),(.product 24 19,360),(.product 24 16,360),(.product 24 21,390),(.product 22 22,1200),(.product 29 22,1450),(.product 22 21,990),(.product 29 27,325),(.product 27 16,30),(.product 29 13,100),(.product 29 21,570),(.product 28 11,375),(.product 25 10,150),(.product 16 14,96),(.product 16 16,24),(.product 20 16,96),(.product 21 16,96),(.product 21 21,126)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2:Valid (row aux2) cert2:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw2(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux2 w)(f:Far w):Conclusion w:=normalSound _ _ c2 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf03
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux3:Rows:=(((((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (-1,511,2,173)).push (-1,511,2,181)).push (1,511,-2,114)).push (1,511,-2,115))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert3:Data:=⟨[⟨180,0,358359600,⟨2,[(26,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨29,1,268769700,⟨2,[(22,2),(24,2),(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨392,1,425552025,⟨6,[(20,1)]⟩,⟨2,[(22,2),(30,1)]⟩⟩,⟨386,3,111987375,⟨10,[(11,2),(16,2),(18,2),(21,4),(23,10),(25,5)]⟩,⟨2,[(22,2),(30,1)]⟩⟩,⟨388,3,797350110,⟨10,[(17,1),(19,1),(20,2),(21,1),(22,5),(23,10),(25,5)]⟩,⟨2,[(30,1)]⟩⟩,⟨480,3,985488900,⟨6,[(21,1)]⟩,⟨2,[(23,2),(25,1)]⟩⟩,⟨330,7,716719200,⟨2,[(28,1)]⟩,⟨2,[(22,2),(30,1)]⟩⟩,⟨140,8,277728690,⟨6,[(16,1)]⟩,⟨2,[(30,1)]⟩⟩],[(.product 30 21,117361200),(.product 25 16,53753940),(.product 30 17,187242891),(.product 30 19,115570400),(.product 30 18,50170344),(.product 27 25,44794950),(.product 28 25,358359600),(.product 22 9,125425860),(.product 22 12,188138790),(.product 25 22,67192425),(.product 25 24,895899000),(.product 23 9,143343840),(.product 23 10,143343840),(.product 25 5,268769700),(.product 30 7,353880105),(.product 24 23,358359600),(.product 28 23,179179800),(.product 23 14,215015760),(.product 24 24,179179800),(.product 22 14,116466870),(.product 22 17,259810710),(.product 22 21,44794950),(.product 30 30,35835960),(.product 25 25,447949500),(.product 28 19,71671920),(.product 26 18,71671920),(.product 28 21,71671920),(.product 30 10,35835960),(.product 18 18,14334384),(.product 18 16,14334384),(.product 19 16,28668768),(.product 17 16,57337536),(.product 21 16,14334384),(.product 21 21,14334384)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3:Valid (row aux3) cert3:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw3(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux3 w)(f:Far w):Conclusion w:=normalSound _ _ c3 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf04
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux4:Rows:=(((((((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (-1,511,2,173)).push (-1,511,2,181)).push (1,511,-2,114)).push (-1,511,2,115)).push (1,511,-2,141)).push (1,511,-2,244))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert4:Data:=⟨[⟨266,0,59696526753919858124158200,⟨6,[(18,1)]⟩,⟨2,[(32,1)]⟩⟩,⟨265,1,29848263376959929062079100,⟨10,[(9,1),(10,2),(12,2),(18,2),(21,3),(24,5)]⟩,⟨2,[(32,1)]⟩⟩,⟨27,2,159190738010452954997755200,⟨2,[(24,2),(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨11,8,69645947879573167811517900,⟨6,[(9,1)]⟩,⟨2,[(32,1)]⟩⟩],[(.product 21 10,2332465025794182490809600),(.product 22 9,17908958026175957437247460),(.product 22 10,16914015913610626468511490),(.product 25 24,79595369005226477498877600),(.product 23 6,14924131688479964531039550),(.product 24 23,133322243083754349810619980),(.product 29 23,6964594787957316781151790),(.product 27 23,26365965982981270671503205),(.product 32 23,30345734433242594546447085),(.product 23 18,13531212730888501174809192),(.product 23 13,7561560055496515362393372),(.product 23 20,10347397970679442074854088),(.product 24 19,15919073801045295499775520),(.product 24 17,15919073801045295499775520),(.product 24 21,20177455370521671525139200),(.product 30 22,52234460909679875858638425),(.product 26 22,72133303160986495233357825),(.product 22 19,40792626615178569718174770),(.product 22 13,11939305350783971624831640),(.product 22 15,8954479013087978718623730),(.product 22 21,32554343151421872187680000),(.product 27 21,557097945793361172345600),(.product 32 21,5691029362836451221369600),(.product 18 18,4775722140313588649932656),(.product 21 18,4441444966517777011684800),(.product 21 13,222800193156687130857600),(.product 21 20,5627408821579574207942400),(.product 21 15,5404623821342538595602800)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4:Valid (row aux4) cert4:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw4(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux4 w)(f:Far w):Conclusion w:=normalSound _ _ c4 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf05
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux5:Rows:=((((((((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (-1,511,2,173)).push (-1,511,2,181)).push (1,511,-2,114)).push (-1,511,2,115)).push (1,511,-2,141)).push (-1,511,2,244)).push (1,511,-2,83))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert5:Data:=⟨[⟨330,0,4391534351799651018730850288439178796743323200,⟨2,[(28,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨396,0,209785998680846283242919359620533853991646300,⟨2,[(30,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨29,1,6014076986737959580708726047612756704442055200,⟨2,[(22,2),(24,2),(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨27,2,6554665798003300117872445111049912444427859000,⟨2,[(24,2),(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨480,3,2381102838710553979733962620597139041067646400,⟨6,[(21,1)]⟩,⟨2,[(23,2),(25,1)]⟩⟩,⟨15,4,5358963225636350817653384045200620094650379500,⟨2,[(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨338,5,11313625543389655662597963930938255593067149200,⟨2,[(27,1)]⟩,⟨2,[(31,1)]⟩⟩,⟨396,5,10910353769941611091883774849124817659813782700,⟨2,[(30,1)]⟩,⟨2,[(33,1)]⟩⟩,⟨180,6,10999899155856846185538421558629848759953506600,⟨2,[(26,1)]⟩,⟨2,[(32,1)]⟩⟩,⟨116,7,1777571171466262603825220850387106732560902100,⟨2,[(22,2),(29,1)]⟩,⟨2,[(32,1)]⟩⟩,⟨267,7,3089421659685439614174737774270505615695344200,⟨2,[(32,1)]⟩,⟨2,[(22,2),(29,1)]⟩⟩],[(.product 21 10,38564495122454124022172986350425214222507412),(.product 32 21,803071810893701776095195643447484589811008480),(.product 33 21,513026614466607742243296640492811749768202240),(.product 22 10,885899528771960036362476707120946329095804800),(.product 22 12,527873225338605743586825141422566315149918480),(.product 31 22,2726865164151572071859864020577164565641836400),(.product 25 24,17478285551043464556964315768990290267225304500),(.product 25 23,3587813354499707121253358506527428121831569500),(.product 33 23,4028977856266491837982161680542758648288270700),(.product 23 23,1773337347073107280248168996509800297566116100),(.product 24 23,19069003939290389085936837965075003147730830400),(.product 29 23,11062453911265716091389362699667051337001469750),(.product 30 24,80866045909266680321690409056552908400412600),(.product 24 18,1660421250507654800448196053602037676255173480),(.product 24 13,405769729840006211624649675601048729900290240),(.product 24 17,179768183733375039081621715630431229878613560),(.product 24 21,6621150953723815882444082723103214495295981820),(.product 26 22,8086498745316839149079614609308358179166390350),(.product 22 17,560290207442343126826663072783269998087532000),(.product 22 15,1235500521662609341843348492295972838728467900),(.product 22 21,1476532144364941913084910533531028182981634880),(.product 28 28,1554483907816920012344396916502035161960636450),(.product 29 27,130243022894440641539057654900639206527104325),(.product 32 32,815752114951201970208465945810017362620392550),(.product 26 26,94043824332962624955264304249669187321684025),(.product 29 18,310459286376015115902709316633032768273756800),(.product 29 13,52097209157776256615623061960255682610841730),(.product 29 21,372026149426558282715546400198916442991845820),(.product 18 18,10446256052711901705779274133274077277135324),(.product 18 16,136910590676261416952318149448417290571393144),(.product 16 16,83502307231404728469001363404155715257166016),(.product 16 13,175116622000095056911634078837230559964342008),(.product 13 13,87558311000047528455817039418615279982171004),(.product 21 21,599870820419009739455784267224121344381252672)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5:Valid (row aux5) cert5:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw5(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux5 w)(f:Far w):Conclusion w:=normalSound _ _ c5 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf06
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux6:Rows:=((((((((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (-1,511,2,173)).push (-1,511,2,181)).push (1,511,-2,114)).push (-1,511,2,115)).push (1,511,-2,141)).push (-1,511,2,244)).push (-1,511,2,83))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert6:Data:=⟨[⟨82,0,507614093762179036410,⟨6,[(14,1)]⟩,⟨2,[(33,1)]⟩⟩,⟨81,1,159102924910533727830,⟨10,[(10,3),(11,1),(12,1),(14,2),(21,3),(24,5)]⟩,⟨2,[(33,1)]⟩⟩,⟨27,2,2272898927293338969000,⟨2,[(24,2),(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨15,4,181831914183467117520,⟨2,[(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨480,4,151526595152889264600,⟨6,[(21,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨338,5,1575876589590048351840,⟨2,[(27,1)]⟩,⟨2,[(31,1)]⟩⟩,⟨428,6,75763297576444632300,⟨2,[(33,1)]⟩,⟨6,[(11,1)]⟩⟩,⟨114,8,151526595152889264600,⟨2,[(29,1)]⟩,⟨2,[(31,1)]⟩⟩],[(.product 21 10,60001665929335583500),(.product 33 11,182594997756179509500),(.product 33 10,208349068335222738825),(.product 31 21,60610638061155705840),(.product 31 14,9091595709173355876),(.product 33 25,267031462149442879875),(.product 28 25,303053190305778529200),(.product 22 10,296992126499662958616),(.product 25 22,106068616607022485220),(.product 31 22,242442552244622823360),(.product 25 24,1106144144616091631580),(.product 14 5,12122127612231141168),(.product 23 23,227289892729333896900),(.product 24 23,212137233214044970440),(.product 27 23,75763297576444632300),(.product 24 17,539434678744285781976),(.product 24 21,578831593484036990772),(.product 22 22,166679254668178191060),(.product 22 17,503068295907592358472),(.product 22 15,127282339928426982264),(.product 22 21,542465210647343567268),(.product 33 28,399652430299364577600),(.product 31 25,113644946364666948450),(.product 33 30,37881648788222316150),(.product 28 14,24244255224462282336),(.product 33 19,39396914739751208796),(.product 28 21,121221276122311411680),(.product 33 17,184108738670220375900),(.product 33 21,281839466984374032156),(.product 25 12,3030531903057785292),(.product 25 10,69702233770329061716),(.product 14 14,34549650360776583630),(.product 21 21,49701118840944422625)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6:Valid (row aux6) cert6:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw6(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux6 w)(f:Far w):Conclusion w:=normalSound _ _ c6 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf07
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux7:Rows:=((((((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (-1,511,2,173)).push (-1,511,2,181)).push (1,511,-2,114)).push (-1,511,2,115)).push (-1,511,2,141))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert7:Data:=⟨[⟨140,0,65627240700,⟨6,[(16,1)]⟩,⟨2,[(31,1)]⟩⟩,⟨27,2,150005121600,⟨2,[(24,2),(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨137,2,20313193550,⟨10,[(9,3),(12,2),(16,2),(21,3),(24,5)]⟩,⟨2,[(31,1)]⟩⟩,⟨13,7,45314047150,⟨6,[(10,1)]⟩,⟨2,[(31,1)]⟩⟩],[(.product 16 11,3000102432),(.product 21 10,1718808685),(.product 22 12,22500768240),(.product 25 22,75002560800),(.product 25 24,112503841200),(.product 23 12,16250554840),(.product 24 23,143754908200),(.product 24 3,37501280400),(.product 23 22,6250213400),(.product 31 23,54689367250),(.product 30 23,6250213400),(.product 23 16,25000853600),(.product 23 15,2500085360),(.product 31 24,6250213400),(.product 31 2,4687660050),(.product 30 24,18750640200),(.product 24 14,7500256080),(.product 24 17,7500256080),(.product 24 21,37970046405),(.product 22 22,18750640200),(.product 31 1,20313193550),(.product 22 21,67346049385),(.product 26 21,3906383375),(.product 21 14,1562553350),(.product 16 16,5250179256),(.product 21 16,3062718000),(.product 21 20,5187627000),(.product 21 15,3625029000),(.product 21 21,156255335)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7:Valid (row aux7) cert7:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw7(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux7 w)(f:Far w):Conclusion w:=normalSound _ _ c7 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf08
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux8:Rows:=((((((base).push (1,511,-2,15)).push (1,511,-2,180)).push (-1,511,2,173)).push (-1,511,2,181)).push (-1,511,2,114))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert8:Data:=⟨[⟨180,0,1867514290793233007539467154684136767729279200,⟨2,[(26,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨330,0,810430729966874701385051784108210295429687200,⟨2,[(28,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨397,1,810430729966874701385051784108210295429687200,⟨2,[(29,1)]⟩,⟨6,[(15,1)]⟩⟩,⟨27,2,2431292189900624104155155352324630886289061600,⟨2,[(24,2),(25,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨480,2,1215646094950312052077577676162315443144530800,⟨6,[(21,1)]⟩,⟨2,[(24,2),(25,1)]⟩⟩,⟨480,4,4052153649834373506925258920541051477148436000,⟨6,[(21,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨338,5,4545459311553340716463986093476483830888245600,⟨2,[(27,1)]⟩,⟨2,[(29,1)]⟩⟩],[(.product 13 10,165609757862796134630858408056895147326936080),(.product 14 9,101502754819133114773751927518742187071347920),(.product 14 11,97250235558166686201499958027915763025089525),(.product 18 11,32416745186055562067166652675971921008363175),(.product 25 13,1146932871411123785002933824419384776257861600),(.product 29 21,615752673165416144359204120710690692415238800),(.product 29 16,162083725930277810335833263379859605041815875),(.product 29 14,170893979600441360922542281226395535598739200),(.product 27 25,123326415429741802384681793233858088434952400),(.product 28 25,1215646094950312052077577676162315443144530800),(.product 29 26,731149462904897828423470631315015810007217800),(.product 25 22,246652830859483604769363586467716176869904800),(.product 29 1,528541780413179153077207685287963236149796000),(.product 24 9,1132843245749253513099909905343104766421293750),(.product 24 10,521489166141135202113998301759983444540454000),(.product 25 24,2840907234907625240333413580580822079968928200),(.product 23 11,162083725930277810335833263379859605041815875),(.product 29 4,3726219551912913029194314181280140814856061800),(.product 13 8,341787959200882721845084562452791071197478400),(.product 24 7,836857818987533659038912168372608457237177000),(.product 23 23,246652830859483604769363586467716176869904800),(.product 23 18,584922929343812849196692470782456168585603600),(.product 24 14,107465348339929185723576152769160102432096500),(.product 24 13,997157344878103486685802386539755992707960200),(.product 24 17,914376224509087106425021108594540912293418800),(.product 26 26,669486255190026927231129734698086765789741600),(.product 25 25,2695563080107213680693759194968612504363959600),(.product 29 10,317125068247907491846324611172777941689877600),(.product 29 9,591085186936358705936676892065577004648097200),(.product 18 18,107117800830404308356980757551693882526358656),(.product 18 14,97250235558166686201499958027915763025089525),(.product 14 14,58486717460838783605693489834219475821780400),(.product 21 18,259333961488444496537333221407775368066905400),(.product 21 14,36645016297280200597666650851098693313801850),(.product 17 13,48618439422019878831679693341795546959391000),(.product 21 13,186740973257752317981383368135371382742539200)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8:Valid (row aux8) cert8:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw8(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux8 w)(f:Far w):Conclusion w:=normalSound _ _ c8 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf09
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux9:Rows:=(((base).push (1,511,-2,15)).push (-1,511,2,180))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert9:Data:=⟨[⟨176,2,307468587567185,⟨20,[(13,1),(16,1),(17,3),(24,15)]⟩,⟨2,[(26,1)]⟩⟩,⟨480,2,104670157469680,⟨6,[(21,1)]⟩,⟨2,[(24,2),(25,1)]⟩⟩,⟨164,3,150463351362665,⟨6,[(17,1)]⟩,⟨2,[(23,2),(26,1)]⟩⟩,⟨164,4,6541884841855,⟨6,[(17,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨140,5,163547121046375,⟨6,[(16,1)]⟩,⟨2,[(23,2),(26,1)]⟩⟩],[(.product 26 13,19102606954200),(.product 26 16,47885762795640),(.product 26 19,12298477301880),(.product 26 14,10728850796160),(.product 26 18,10728850796160),(.product 26 22,168780628919859),(.product 24 12,10467015746968),(.product 25 24,189714660413795),(.product 23 12,13083769683710),(.product 26 23,129529319868729),(.product 23 7,65418848418550),(.product 23 19,13083769683710),(.product 23 13,52335078734840),(.product 24 22,39251309051130),(.product 24 1,314010472409040),(.product 24 18,36634555114388),(.product 24 14,36634555114388),(.product 24 19,7850261810226),(.product 26 25,5233507873484),(.product 25 25,52335078734840),(.product 16 16,10467015746968),(.product 16 13,20934031493936),(.product 13 13,10467015746968)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9:Valid (row aux9) cert9:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw9(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux9 w)(f:Far w):Conclusion w:=normalSound _ _ c9 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf10
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux10:Rows:=(((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (1,511,-2,181)).push (1,511,-2,141)).push (1,511,-2,228)).push (1,511,-2,173))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert10:Data:=⟨[⟨14,0,149700,⟨10,[(14,4),(18,4),(19,2),(22,10),(27,5),(30,10)]⟩,⟨2,[(25,1)]⟩⟩,⟨336,1,613770,⟨2,[(25,1)]⟩,⟨2,[(30,1)]⟩⟩,⟨11,2,269460,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨322,3,404190,⟨6,[(19,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨322,4,164670,⟨6,[(19,1)]⟩,⟨2,[(30,1)]⟩⟩,⟨266,6,853290,⟨6,[(18,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨82,8,479040,⟨6,[(14,1)]⟩,⟨2,[(30,1)]⟩⟩],[(.product 30 13,53892),(.product 30 16,53892),(.product 27 14,131736),(.product 30 18,218562),(.product 30 25,119760),(.product 29 27,97305),(.product 22 11,44910),(.product 22 10,44910),(.product 28 22,304390),(.product 23 9,53892),(.product 23 12,131736),(.product 24 3,269460),(.product 25 3,269460),(.product 22 2,294410),(.product 24 1,389220),(.product 24 18,131736),(.product 24 14,131736),(.product 24 16,107784),(.product 24 13,107784),(.product 26 22,494010),(.product 22 18,56886),(.product 22 14,56886),(.product 22 19,298410),(.product 22 13,121756),(.product 30 27,134730),(.product 30 11,140718),(.product 18 18,41916),(.product 18 14,83832),(.product 14 14,41916)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10:Valid (row aux10) cert10:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw10(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux10 w)(f:Far w):Conclusion w:=normalSound _ _ c10 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf11
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux11:Rows:=(((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (1,511,-2,181)).push (1,511,-2,141)).push (1,511,-2,228)).push (-1,511,2,173))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert11:Data:=⟨[⟨172,0,43864791659005080339348016513500,⟨2,[(26,1)]⟩,⟨2,[(30,1)]⟩⟩,⟨13,1,45953591261814846069793160157000,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨141,1,52219990070244143261128591087500,⟨2,[(28,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨328,1,169889034361860946076205016338000,⟨10,[(10,4),(14,2),(18,2),(21,2),(25,5)]⟩,⟨2,[(27,1)]⟩⟩,⟨11,2,353007132874850408445229275751500,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨496,2,102351180537678520791812038531500,⟨2,[(25,1)]⟩,⟨6,[(9,1)]⟩⟩,⟨322,3,137860773785444538209379480471000,⟨6,[(19,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨338,5,639172678459788313516213954911000,⟨2,[(30,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨266,6,151786104470842976412347104761000,⟨6,[(18,1)]⟩,⟨2,[(27,1)]⟩⟩],[(.product 18 9,25233131553735565835571476511000),(.product 18 10,1002426286927618069220719053500),(.product 25 9,39687192453385548878457729226500),(.product 26 10,6266398808429297191335430930500),(.product 26 12,10443998014048828652225718217500),(.product 27 15,47763884250916643036178951314700),(.product 27 20,1810144372979220675689921706000),(.product 27 25,45605903747902849213252995402000),(.product 29 27,62663988084292971913354309305000),(.product 22 9,20470236107535704158362407706300),(.product 22 10,20470236107535704158362407706300),(.product 28 22,125327976168585943826708618610000),(.product 27 22,111750778750322466578815184927250),(.product 24 9,5848638887867344045246402201800),(.product 22 7,213057559486596104505404651637000),(.product 26 24,267366349159650013496978386368000),(.product 26 22,201569161671142392987956361597750),(.product 22 21,136607196261876596124536422062000),(.product 28 27,105484379941893169387479753996750),(.product 29 25,20887996028097657304451436435000),(.product 26 18,27154394836526954495786867365500),(.product 29 18,35091833327204064271478413210800),(.product 26 16,2507177054665971578893505748000),(.product 29 16,9609661628790536958195221748000),(.product 26 13,2088799602809765730445143643500),(.product 26 20,10862522362644746945883070878000),(.product 25 15,3760765581998957368340258622000),(.product 27 9,40104952373947502024546757955200),(.product 14 14,12195929062527692256651460164000),(.product 21 18,5682094731931423025532518052000),(.product 21 19,2841047365965711512766259026000),(.product 16 16,848052638740764886560728319261),(.product 13 13,1503639430391427103831078580250),(.product 15 15,1838596506755045824521904215200),(.product 21 21,16876669427676913165387628244000)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11:Valid (row aux11) cert11:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw11(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux11 w)(f:Far w):Conclusion w:=normalSound _ _ c11 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Pure
section
namespace B2Pure
open B2Cert B2Proof H14Moment Finset
def prod?:Atom→ Bool
 | .product _ _=>true
 | _=>false
theorem positive(R:ℕ→ Vec 9)(w:Wt 9)(hz:∀i,0≤ lval (R i) w)(a:Atom)(h:prod? a=true):0≤ qval (source R a) w:=by
 cases a with
 | product i j=>rw[source,valSym];exact mul_nonneg (mul_nonneg (by norm_num) (hz i)) (hz j)
 | uniform=>exact False.elim (Bool.noConfusion h)
 | five _=>exact False.elim (Bool.noConfusion h)
theorem sound(R:ℕ→ Vec 9)(d:Data)(v:Valid R d)(w:Wt 9)(hw:∀i,0≤ w i)(pos:∀j,0≤ lval (R j) w)(op:d.r.all (fun v=>prod? v.1)=true):Conclusion w:=by
 obtain ⟨caps,nz,mat⟩:=v
 have allcap(e:Choice)(mem:e∈d.h):feasibleOK R e:=of_decide_eq_true ((List.all_eq_true.mp caps) e mem)
 have ok(p:Pivot 9)(mem:p∈d.h.map pivot):feasible w p:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact ofFeasible R e w hw pos (allcap e he)
 have mp(p:Pivot 9)(mem:p∈d.h.map pivot):0<p.m:=by obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem;exact (allcap e he).2.1
 have zp:0≤ qval (combo R d.r) w:=by
   unfold combo;rw[qsumEval];apply List.sum_nonneg;intro x hx
   obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hx
   rw[valScale];exact mul_nonneg (by positivity) (positive R w pos t.1 ((List.all_eq_true.mp op) _ ht))
 have ne:d.h.map pivot≠[]:=by intro he;have:=congrArg List.length he;simp_all
 exact leafSound graph symmetric noLoops w hw _ _ ok zp ne mp mat
end B2Pure
end

-- ErdosB2HybridLeaf12
section
namespace B2Hybrid
open B2Cert B2Proof H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux12:Rows:=((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (1,511,-2,181)).push (1,511,-2,141)).push (-1,511,2,228))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert12:Data:=⟨[⟨172,0,85276900,⟨2,[(26,1)]⟩,⟨50,[(14,4),(19,6),(22,10),(23,10),(25,5),(29,10)]⟩⟩,⟨13,1,68076300,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨29,1,27936900,⟨30,[(10,4),(14,2),(15,2),(16,2),(22,10),(27,5),(29,10)]⟩,⟨6,[(21,1)]⟩⟩,⟨53,1,10320500,⟨2,[(27,1)]⟩,⟨10,[(10,2),(14,2),(16,2),(21,4),(29,5)]⟩⟩,⟨368,1,8733600,⟨2,[(25,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨496,1,16116825,⟨2,[(25,1)]⟩,⟨6,[(10,1)]⟩⟩,⟨11,2,50336100,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨224,2,13681550,⟨6,[(21,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨496,2,84403825,⟨2,[(25,1)]⟩,⟨6,[(9,1)]⟩⟩,⟨322,3,37812850,⟨6,[(19,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨194,5,12415000,⟨10,[(9,2),(14,2),(16,2),(19,2),(21,2),(27,5)]⟩,⟨2,[(22,2),(29,1)]⟩⟩,⟨338,5,101331350,⟨50,[(14,4),(19,6),(22,10),(23,10),(25,5),(29,10)]⟩,⟨2,[(28,1)]⟩⟩,⟨164,6,33774850,⟨6,[(17,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨266,6,56611850,⟨6,[(18,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨267,6,77130650,⟨2,[(29,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨275,6,10426550,⟨2,[(29,1)]⟩,⟨2,[(26,1)]⟩⟩],[(.product 16 9,698688),(.product 15 12,1223176),(.product 13 12,557960),(.product 14 11,3960568),(.product 19 10,298000),(.product 27 15,4106890),(.product 27 17,12172590),(.product 29 14,3663750),(.product 29 26,10640400),(.product 22 12,12309760),(.product 10 5,15892560),(.product 27 7,12304550),(.product 23 8,63595600),(.product 20 7,1589160),(.product 20 4,3873580),(.product 22 3,32626200),(.product 23 14,2692620),(.product 27 27,10746450),(.product 15 0,4559560),(.product 26 16,9109100),(.product 25 21,13129505),(.product 27 10,6640750),(.product 27 9,11068370),(.product 29 10,5794250),(.product 29 9,16554790),(.product 14 14,2560024),(.product 18 17,723128),(.product 14 13,317832),(.product 13 13,1842160)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12:Valid (row aux12) cert12:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw12(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux12 w):Conclusion w:=B2Pure.sound _ _ c12 w hw (rowPos hz) (by decide +kernel)
end B2Hybrid
end

-- ErdosB2Leaf13
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux13:Rows:=(((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (1,511,-2,181)).push (-1,511,2,141))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert13:Data:=⟨[⟨140,0,368474538964851491291934441706878268472792981100,⟨6,[(16,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨172,0,145624668093893403744117803309305183947331357800,⟨2,[(26,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨13,1,469970519757565075719652910680030366375478472900,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨328,1,324345851663671671975535107370725182428147115100,⟨10,[(10,4),(14,2),(18,2),(21,2),(25,5)]⟩,⟨2,[(27,1)]⟩⟩,⟨11,2,403777488805795346745053909175800737308509673900,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨266,6,403777488805795346745053909175800737308509673900,⟨6,[(18,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨13,7,505273469598508931172772378148952835211195165700,⟨6,[(10,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨370,7,728123340469467018720589016546525919736656789000,⟨2,[(28,1)]⟩,⟨6,[(10,1)]⟩⟩],[(.product 20 9,12882182177536724177364267215823150887648543190),(.product 16 9,37598136944728325007835840704741095200620631200),(.product 16 11,14298259834192308585334939065588129053526664800),(.product 21 10,10414699521640386461799469764036129448969593375),(.product 21 12,59840662488812756515576738981108051596529731000),(.product 19 10,29477380560260050922901733563159685199459812800),(.product 27 14,64868315677718817678141565063538138749941018000),(.product 22 10,174749601712672084492941363971166220736797629360),(.product 27 1,487621994678037003446212644414491600793336819300),(.product 9 2,105908849522831566359358402406767406507150078400),(.product 27 4,61780162221651747042959068070614320462504212400),(.product 9 5,112085128395102993826673348610114816778359371850),(.product 10 5,85612415723431333343568473828683850969557871800),(.product 27 5,258152820711901943000936105866495553361178316100),(.product 27 8,403777488805795346745053909175800737308509673900),(.product 25 8,405983923170854337710873875892608391610741967200),(.product 14 5,64443524007120422720181751945484926972135497072),(.product 21 5,80313427074873715564029445697227814592622356300),(.product 28 24,668549612612874262643449915192719253576384869900),(.product 26 24,37509384206002846418939434185730123137948986100),(.product 21 2,40598392317085433771087387589260839161074196720),(.product 28 16,42803416819930329535012261675578520521260335200),(.product 25 16,138118241903486527262462246437691514671695720800),(.product 27 10,54718813376639223934806087743909170580381602200),(.product 18 14,12882182177536724177364267215823150887648543190),(.product 14 14,12882182177536724177364267215823150887648543190),(.product 19 14,32478713853668347016869910071408671328859357376),(.product 19 16,7766648965007648199686282843162943143857672416),(.product 21 18,32478713853668347016869910071408671328859357376),(.product 16 16,33712806906487652603067030459124501568078724000),(.product 20 16,12882182177536724177364267215823150887648543190),(.product 21 16,15886327428424734953903760361015110976072511760),(.product 21 21,64781282042814054671324752021023895211280180600),(.product 12 9,1764682490073523859912913317236048066801170300),(.product 10 9,32302518299308482566507143832323271665230825600)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c13:Valid (row aux13) cert13:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw13(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux13 w)(f:Far w):Conclusion w:=normalSound _ _ c13 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf14
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux14:Rows:=(((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (-1,511,2,181)).push (1,511,-2,244))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert14:Data:=⟨[⟨11,8,750,⟨6,[(9,1)]⟩,⟨2,[(28,1)]⟩⟩],[(.product 21 9,15),(.product 21 10,21),(.product 21 12,44),(.product 23 8,300),(.product 23 6,300),(.product 23 5,300),(.product 27 23,150),(.product 23 13,60),(.product 21 2,100),(.product 22 18,75),(.product 22 14,75),(.product 22 16,75),(.product 22 13,75),(.product 26 21,50),(.product 21 19,20),(.product 12 10,30),(.product 12 11,12),(.product 10 9,48),(.product 11 9,30)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c14:Valid (row aux14) cert14:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw14(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux14 w)(f:Far w):Conclusion w:=normalSound _ _ c14 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2HybridLeaf15
section
namespace B2Hybrid
open B2Cert B2Proof H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux15:Rows:=((((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (1,511,-2,141)).push (1,511,-2,23)).push (1,511,-2,27))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert15:Data:=⟨[⟨172,0,474000,⟨2,[(26,1)]⟩,⟨2,[(25,1),(27,1),(30,1)]⟩⟩,⟨180,0,352450,⟨2,[(25,1),(26,1),(30,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨330,0,118900,⟨2,[(27,1)]⟩,⟨2,[(25,1),(26,1),(30,1)]⟩⟩,⟨141,1,18850,⟨2,[(29,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨368,1,18850,⟨2,[(25,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨480,1,155750,⟨6,[(21,1)]⟩,⟨2,[(22,2),(31,1)]⟩⟩,⟨11,2,900200,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨27,2,1103600,⟨2,[(31,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨141,5,300850,⟨2,[(29,1)]⟩,⟨2,[(25,1),(27,1),(30,1)]⟩⟩,⟨338,5,902800,⟨2,[(25,1),(27,1),(30,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨180,6,460100,⟨2,[(25,1),(26,1),(30,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨267,6,802750,⟨2,[(28,1)]⟩,⟨2,[(25,1),(26,1),(30,1)]⟩⟩],[(.product 21 10,32486),(.product 25 10,78850),(.product 30 15,58630),(.product 30 14,184725),(.product 30 18,59025),(.product 22 12,223220),(.product 25 4,102225),(.product 26 23,210300),(.product 23 13,166290),(.product 24 21,302050),(.product 22 16,83510),(.product 22 13,72200),(.product 22 21,375850),(.product 27 27,210300),(.product 25 14,116275),(.product 25 19,190085),(.product 26 16,16965),(.product 26 17,97410),(.product 25 17,240335),(.product 26 21,36900),(.product 25 15,68055),(.product 31 9,52800),(.product 30 9,63720),(.product 19 16,2262),(.product 13 13,3016),(.product 21 20,11146),(.product 21 15,11146),(.product 10 10,18000)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c15:Valid (row aux15) cert15:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw15(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux15 w):Conclusion w:=B2Pure.sound _ _ c15 w hw (rowPos hz) (by decide +kernel)
end B2Hybrid
end

-- ErdosB2Leaf16
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux16:Rows:=((((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (1,511,-2,141)).push (1,511,-2,23)).push (-1,511,2,27))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert16:Data:=⟨[⟨14,0,7265240427263320977521375920477621492274896730539720703129262705684360,⟨2,[(26,1),(27,1),(30,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨26,0,2416198706432360661100083400815581641760761761092056789776856745571240,⟨10,[(9,1),(13,1),(14,1),(16,1),(18,1),(24,5)]⟩,⟨2,[(31,1)]⟩⟩,⟨172,0,7722958896334893318602333166326727084571711530287354882593305602376960,⟨2,[(26,1)]⟩,⟨2,[(25,1),(27,1),(30,1)]⟩⟩,⟨13,1,11387480700235178546286845419458051250778331836145686707272097520746200,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨141,1,1997316955948679306535086163705188039113373671626040055843096276476800,⟨2,[(29,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨19,3,15684486206852545554374134957762684962704187138018931216301203259999760,⟨6,[(11,1)]⟩,⟨2,[(31,1)]⟩⟩,⟨141,5,6402510464346599777059692869210519436491203380712361734563703064039520,⟨2,[(29,1)]⟩,⟨2,[(25,1),(27,1),(30,1)]⟩⟩,⟨338,5,16838491559178449153705518074570126940858580814958421026343881108630800,⟨2,[(25,1),(27,1),(30,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨180,6,16122786316630172402197112199242434560176288582625756673000104942893280,⟨2,[(25,1),(26,1),(30,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨267,6,16838491559178449153705518074570126940858580814958421026343881108630800,⟨2,[(28,1)]⟩,⟨2,[(25,1),(26,1),(30,1)]⟩⟩],[(.product 30 16,238013598325443203779015824152752843108731399631339689852634074492400),(.product 30 14,3367698311835689830741103614914025388171716162991684205268776221726160),(.product 30 26,4086177605711673081286363776580197196686110303201606947579001132292120),(.product 30 27,178926310637069187877101468831923095170573058083166088335944041434380),(.product 22 9,5295479039428016853691180078470055911849408611986042360401543392382380),(.product 22 10,143141064294629332926576115627085867051604867895392989357664795277610),(.product 22 12,4692585210325136660433524935218621823422538524767565627760100184720255),(.product 24 9,3852232620930902730658035068465246749053692774132034359816640219040920),(.product 25 8,13065781753497610463583688654238105089199986101887012031973588141952400),(.product 24 3,9413280754923936012405344983665778142882699047084029461189043316323640),(.product 31 3,5263300067730536941353416310690347435635976387275324832953498450853016),(.product 23 13,5327288181588309954926349455873174943293710002038639720982774893583720),(.product 24 19,2709693343833119813932859273850221551528479842372773942403126170958460),(.product 24 13,193073993699732588598637551310953029976583310184483567040571119211660),(.product 26 22,5686805221798323025551286993882827055808911148379697381219926898302000),(.product 22 21,665402452998230006259240145230856481490418571920793162400290132739600),(.product 31 0,13902620581063156943296356657062987675827142968492198011850194741532020),(.product 25 0,11186824414079438429647031363826963839094609814095979060376910819234240),(.product 26 26,1968189417007761066648116157151154046876303638914826971695384455778180),(.product 31 31,4008504168535891108254443759102773217387256882638372056518436277095800),(.product 25 14,754541961136167738024365884066404370331718942614281798874058593335680),(.product 26 16,399463391189735861307017232741037607822674734325208011168619255295360),(.product 31 16,302926390500020190600060315078293361674719577491162550380248957830360),(.product 25 13,64912720566878849792369435416320155081253048513466578914519167685160),(.product 25 21,154052455802551611179426406970951331357221179686368718402351676421680),(.product 18 18,223033746504395683352907546293514806756102232459185592184502917614060),(.product 18 14,446067493008791366705815092587029613512204464918371184369005835228120),(.product 14 14,223033746504395683352907546293514806756102232459185592184502917614060),(.product 16 16,79892695505976352490264115019093970994512737265762919773597900414250),(.product 13 13,79892695505976352490264115019093970994512737265762919773597900414250)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16:Valid (row aux16) cert16:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw16(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux16 w)(f:Far w):Conclusion w:=normalSound _ _ c16 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf17
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux17:Rows:=((((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (1,511,-2,141)).push (-1,511,2,23)).push (1,511,-2,27))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert17:Data:=⟨[⟨172,0,570,⟨2,[(26,1)]⟩,⟨2,[(23,2),(27,1)]⟩⟩,⟨330,0,30,⟨2,[(27,1)]⟩,⟨2,[(23,2),(26,1)]⟩⟩,⟨13,1,150,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨29,1,1250,⟨2,[(22,2),(31,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨27,2,470,⟨2,[(31,1)]⟩,⟨6,[(21,1)]⟩⟩,⟨141,5,50,⟨2,[(29,1)]⟩,⟨2,[(23,2),(27,1)]⟩⟩,⟨338,5,620,⟨2,[(23,2),(27,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨180,6,620,⟨2,[(23,2),(26,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨267,6,590,⟨2,[(28,1)]⟩,⟨2,[(23,2),(26,1)]⟩⟩],[(.product 30 9,175),(.product 30 10,55),(.product 31 21,118),(.product 31 19,148),(.product 23 14,8),(.product 23 13,8),(.product 23 15,240),(.product 24 17,80),(.product 24 21,52),(.product 22 22,740),(.product 27 22,300),(.product 22 17,20),(.product 30 19,59),(.product 25 19,198),(.product 30 17,59),(.product 25 17,158),(.product 30 21,235),(.product 31 9,78),(.product 19 18,24),(.product 19 14,24),(.product 17 16,24),(.product 17 13,24)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c17:Valid (row aux17) cert17:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw17(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux17 w)(f:Far w):Conclusion w:=normalSound _ _ c17 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf18
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux18:Rows:=((((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (1,511,-2,141)).push (-1,511,2,23)).push (-1,511,2,27))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert18:Data:=⟨[⟨26,0,3097725,⟨10,[(9,1),(13,1),(14,1),(16,1),(18,1),(24,5)]⟩,⟨2,[(31,1)]⟩⟩,⟨172,0,3410400,⟨2,[(26,1)]⟩,⟨2,[(23,2),(27,1)]⟩⟩,⟨141,1,6438000,⟨2,[(29,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨19,3,59659725,⟨6,[(11,1)]⟩,⟨2,[(31,1)]⟩⟩,⟨267,4,11101200,⟨2,[(28,1)]⟩,⟨2,[(31,1)]⟩⟩,⟨141,5,24294750,⟨2,[(29,1)]⟩,⟨2,[(23,2),(27,1)]⟩⟩,⟨338,5,33764700,⟨2,[(23,2),(27,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨180,6,34143150,⟨2,[(23,2),(26,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨267,6,24051150,⟨2,[(28,1)]⟩,⟨2,[(23,2),(26,1)]⟩⟩],[(.product 30 12,2075965),(.product 30 28,4209775),(.product 22 9,21708655),(.product 22 12,15146700),(.product 24 12,1100070),(.product 28 24,38122600),(.product 24 8,46882850),(.product 30 8,12925425),(.product 24 7,17765275),(.product 22 6,5550600),(.product 31 6,16068825),(.product 24 3,31384375),(.product 30 3,14768850),(.product 23 14,14753170),(.product 23 16,5338030),(.product 23 13,13844890),(.product 24 1,5306975),(.product 24 16,977855),(.product 26 22,21897900),(.product 22 21,14646905),(.product 31 0,25932775),(.product 31 31,8040650),(.product 30 30,8772075),(.product 26 14,832590),(.product 31 19,2380305),(.product 25 14,1480000),(.product 26 16,1287600),(.product 25 17,1555690),(.product 18 18,903408),(.product 18 14,363660),(.product 14 14,348348),(.product 16 16,257520),(.product 13 13,257520)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18:Valid (row aux18) cert18:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw18(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux18 w)(f:Far w):Conclusion w:=normalSound _ _ c18 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf19
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux19:Rows:=(((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (-1,511,2,141)).push (1,511,-2,83))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert19:Data:=⟨[⟨330,0,250,⟨2,[(27,1)]⟩,⟨2,[(23,2),(26,1)]⟩⟩,⟨11,2,1800,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨180,6,450,⟨2,[(23,2),(26,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨267,6,975,⟨2,[(28,1)]⟩,⟨2,[(23,2),(26,1)]⟩⟩,⟨13,7,550,⟨6,[(10,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨370,7,1225,⟨2,[(29,1)]⟩,⟨6,[(10,1)]⟩⟩,⟨172,8,1675,⟨2,[(26,1)]⟩,⟨2,[(30,1)]⟩⟩],[(.product 21 9,66),(.product 21 10,106),(.product 21 12,98),(.product 24 23,550),(.product 23 13,180),(.product 23 17,210),(.product 23 15,490),(.product 24 19,30),(.product 24 21,160),(.product 26 22,1425),(.product 25 22,475),(.product 29 19,75),(.product 26 19,65),(.product 25 19,140),(.product 26 21,15),(.product 30 9,35),(.product 28 9,35),(.product 19 16,30),(.product 17 17,46),(.product 21 21,98),(.product 12 10,102),(.product 10 10,10),(.product 12 9,2),(.product 10 9,40),(.product 11 9,60)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c19:Valid (row aux19) cert19:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw19(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux19 w)(f:Far w):Conclusion w:=normalSound _ _ c19 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf20
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux20:Rows:=(((((((base).push (-1,511,2,15)).push (1,511,-2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (-1,511,2,141)).push (-1,511,2,83))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert20:Data:=⟨[⟨172,0,200,⟨2,[(26,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨13,1,600,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨11,2,500,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨19,6,325,⟨6,[(11,1)]⟩,⟨2,[(30,1)]⟩⟩,⟨428,6,950,⟨2,[(30,1)]⟩,⟨6,[(11,1)]⟩⟩,⟨13,7,125,⟨6,[(10,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨370,7,1050,⟨2,[(29,1)]⟩,⟨6,[(10,1)]⟩⟩],[(.product 21 11,100),(.product 21 10,36),(.product 21 12,62),(.product 17 10,34),(.product 19 9,58),(.product 30 10,10),(.product 28 21,10),(.product 23 9,10),(.product 23 8,1700),(.product 29 23,1050),(.product 29 3,100),(.product 23 14,40),(.product 24 19,40),(.product 24 17,60),(.product 22 17,130),(.product 27 19,10),(.product 29 19,40),(.product 30 19,10),(.product 30 17,10),(.product 26 17,30),(.product 25 21,20),(.product 28 9,10),(.product 19 16,16),(.product 21 21,64),(.product 12 10,74),(.product 12 11,34),(.product 12 9,16),(.product 11 10,8),(.product 11 11,68)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20:Valid (row aux20) cert20:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw20(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux20 w)(f:Far w):Conclusion w:=normalSound _ _ c20 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2HybridLeaf21
section
namespace B2Hybrid
open B2Cert B2Proof H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux21:Rows:=((((base).push (-1,511,2,15)).push (-1,511,2,172)).push (1,511,-2,181))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert21:Data:=⟨[⟨13,1,1890050,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨141,1,78925,⟨20,[(9,2),(10,2),(16,4),(21,2),(26,5),(27,5)]⟩,⟨2,[(25,1)]⟩⟩,⟨11,2,1281275,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨267,2,24275,⟨20,[(9,2),(10,2),(18,4),(21,2),(26,5),(27,5)]⟩,⟨2,[(25,1)]⟩⟩,⟨496,2,741875,⟨2,[(25,1)]⟩,⟨6,[(9,1)]⟩⟩,⟨83,3,603025,⟨2,[(26,1)]⟩,⟨20,[(17,4),(18,4),(21,2),(22,10),(26,5),(27,5)]⟩⟩,⟨164,3,900350,⟨6,[(17,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨165,3,455925,⟨2,[(27,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨180,3,27450,⟨2,[(27,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨322,3,402550,⟨6,[(19,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨323,3,408975,⟨2,[(26,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨141,5,823275,⟨20,[(9,2),(10,2),(16,4),(21,2),(26,5),(27,5)]⟩,⟨2,[(26,1)]⟩⟩,⟨338,5,1603975,⟨2,[(26,1)]⟩,⟨20,[(9,2),(10,2),(16,4),(21,2),(26,5),(27,5)]⟩⟩,⟨180,6,1188975,⟨2,[(27,1)]⟩,⟨20,[(9,2),(10,2),(18,4),(21,2),(26,5),(27,5)]⟩⟩,⟨267,6,924875,⟨20,[(9,2),(10,2),(18,4),(21,2),(26,5),(27,5)]⟩,⟨2,[(27,1)]⟩⟩],[(.product 17 11,10678),(.product 18 9,52126),(.product 25 10,60520),(.product 26 15,212110),(.product 26 17,66340),(.product 27 15,59515),(.product 27 17,33710),(.product 26 19,212110),(.product 22 10,359100),(.product 13 5,151640),(.product 18 4,204940),(.product 22 16,107390),(.product 25 19,170615),(.product 25 13,53695),(.product 25 17,47740),(.product 25 15,144880),(.product 27 10,180440),(.product 27 9,145265),(.product 14 14,50184),(.product 19 16,34146),(.product 19 17,29390),(.product 13 13,36642),(.product 17 13,124962),(.product 21 17,113298),(.product 21 20,57952),(.product 21 21,30476),(.product 11 9,23240)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c21:Valid (row aux21) cert21:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw21(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux21 w):Conclusion w:=B2Pure.sound _ _ c21 w hw (rowPos hz) (by decide +kernel)
end B2Hybrid
end

-- ErdosB2Leaf22
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux22:Rows:=(((((base).push (-1,511,2,15)).push (-1,511,2,172)).push (-1,511,2,181)).push (1,511,-2,244))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert22:Data:=⟨[⟨13,1,228983131497823650,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨11,2,38592662611992750,⟨6,[(9,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨168,2,126926979257220600,⟨10,[(9,3),(13,2),(16,2),(21,3),(24,5)]⟩,⟨2,[(26,1)]⟩⟩,⟨164,3,51456883482657000,⟨6,[(17,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨11,8,356767725479755200,⟨6,[(9,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨180,8,89191931369938800,⟨2,[(28,1)]⟩,⟨20,[(9,6),(10,2),(21,2),(26,5),(27,5),(28,10)]⟩⟩,⟨244,8,89191931369938800,⟨2,[(28,1)]⟩,⟨6,[(9,1)]⟩⟩],[(.product 21 9,8644151938936800),(.product 21 10,12486870391791432),(.product 26 20,10291376696531400),(.product 27 26,12864220870664250),(.product 26 1,140648814852595800),(.product 26 24,15437065044797100),(.product 9 6,71353545095951040),(.product 22 6,12006606145953300),(.product 21 6,50770791702888240),(.product 23 18,15094019154912720),(.product 23 13,71353545095951040),(.product 23 21,52142975262425760),(.product 21 2,28815854750287920),(.product 22 22,12006606145953300),(.product 28 22,6003303072976650),(.product 22 18,35676772547975520),(.product 22 19,2401741114000800),(.product 22 16,66550902637569720),(.product 22 13,66550902637569720),(.product 27 25,22297982842484700),(.product 26 26,12864220870664250),(.product 28 25,133787897054908200),(.product 28 18,17838386273987760),(.product 25 18,45968149244506920),(.product 26 9,29845751371024875),(.product 18 18,7135354509595104),(.product 18 17,4116550678612560),(.product 21 19,2194879742884400),(.product 21 21,11252504722258800),(.product 10 9,7135354509595104)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22:Valid (row aux22) cert22:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw22(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux22 w)(f:Far w):Conclusion w:=normalSound _ _ c22 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf23
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux23:Rows:=(((((((base).push (-1,511,2,15)).push (-1,511,2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (1,511,-2,116)).push (1,511,-2,180))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert23:Data:=⟨[⟨13,1,8826750936401517781616256706925921898554400662818500,⟨6,[(10,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨267,2,6304822097429655558297326219232801356110286187727500,⟨2,[(28,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨496,2,5127921972576119854081825324976011769636366099351700,⟨2,[(25,1)]⟩,⟨6,[(9,1)]⟩⟩,⟨164,3,3782893258457793334978395731539680813666171712636500,⟨6,[(17,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨140,5,18830401997656571267448014308108633383582721414012800,⟨6,[(16,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨339,5,4287279026252165779642181829078304922154994607654700,⟨2,[(26,1)]⟩,⟨6,[(16,1)]⟩⟩,⟨180,6,35559196629503257348796919876472999648462014098783100,⟨2,[(30,1)]⟩,⟨2,[(28,1)]⟩⟩,⟨267,6,3278507490663420890314609634001056705177348817618300,⟨2,[(28,1)]⟩,⟨2,[(30,1)]⟩⟩,⟨267,7,1092835830221140296771536544667018901725782939206100,⟨2,[(28,1)]⟩,⟨2,[(29,1)]⟩⟩],[(.product 21 9,1955311008403507741591044568249447747430578399255425),(.product 21 11,134502871411832651910342959343633095597019438671520),(.product 16 9,796907535521740516057031978071917654632013863762960),(.product 16 10,1341650376758685712374268266594143252631354313741200),(.product 25 10,781782847748309175152128062612230066418941530878000),(.product 26 21,3455031009487944762307065552770274216926173063822800),(.product 26 15,1967139017722336885485457346868638035707948566607600),(.product 27 26,1260964419485931111659465243846560271222057237545500),(.product 24 9,3118785330861869616171077369780492404155888234195870),(.product 24 10,4236840449472728535175803219324442511306112318152880),(.product 26 2,966778270925013603462872149953773499342128620238400),(.product 26 8,9709426030041669559777882377618514088409840729100350),(.product 21 8,504385767794372444663786097538624108488822895018200),(.product 29 23,1218902858490715774834808483904862552821134871096000),(.product 27 24,12021194132432543264486901991337207918983612331267100),(.product 29 24,8658622347136726966728328007746380529058126364479100),(.product 29 22,756578651691558666995679146307936162733234342527300),(.product 22 18,437153085974598315118529612702187319906096362999600),(.product 22 14,1580386946660094607345766592935883359153572536043200),(.product 22 13,2286548814001155082475830308841762625149330457415840),(.product 27 25,2669065209372717749174314173354217473070252368416400),(.product 28 26,9373191583879484467429673428245258761717115857989200),(.product 29 29,630520247885333155561607718914044737730824155944320),(.product 30 29,399294693404205185434296278948049854606026886835600),(.product 29 25,378325843784368558262150591550835922671894381146000),(.product 25 18,907869344265274005634593392740159353378243642261600),(.product 27 16,2059575218493687482377126564949381776329360154657650),(.product 29 16,504385767794372444663786097538624108488822895018200),(.product 25 21,2261340719259190440989304647686481189456546854229400),(.product 26 11,2059575218493687482377126564949381776329360154657650),(.product 18 18,403508614235497955731028878030899286791058316014560),(.product 13 13,100857682963707749984883689837871950664817702999200),(.product 21 16,1375348388392262305384798294154393943642981499100400),(.product 21 21,995321248447561624136537899142884907417943846169248),(.product 9 9,1017187315919018066935977969785901566952431489063400)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c23:Valid (row aux23) cert23:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw23(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux23 w)(f:Far w):Conclusion w:=normalSound _ _ c23 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf24
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux24:Rows:=(((((((base).push (-1,511,2,15)).push (-1,511,2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (1,511,-2,116)).push (-1,511,2,180))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert24:Data:=⟨[⟨168,2,870791850,⟨10,[(9,4),(13,2),(16,2),(21,2),(25,5)]⟩,⟨2,[(26,1)]⟩⟩,⟨176,2,11064178800,⟨2,[(25,1)]⟩,⟨2,[(30,1)]⟩⟩,⟨164,3,15930368550,⟨6,[(17,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨140,5,13317993000,⟨6,[(16,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨52,7,11678855400,⟨6,[(13,1)]⟩,⟨2,[(30,1)]⟩⟩,⟨116,7,7376119200,⟨2,[(29,1)]⟩,⟨2,[(30,1)]⟩⟩],[(.product 21 11,57369816),(.product 17 9,1864519020),(.product 25 9,1075684050),(.product 26 17,2028432780),(.product 30 16,2417727960),(.product 30 27,7350507675),(.product 24 12,6249212100),(.product 26 23,5788204650),(.product 30 5,3841728750),(.product 24 8,14752238400),(.product 24 3,2253814200),(.product 23 13,5675474000),(.product 27 24,15623030250),(.product 24 20,1085918400),(.product 24 15,1085918400),(.product 25 17,1721094480),(.product 30 12,2940203070),(.product 30 11,2940203070),(.product 16 16,602383068),(.product 16 13,1204766136),(.product 13 13,602383068),(.product 21 21,430273620),(.product 11 9,57369816)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c24:Valid (row aux24) cert24:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw24(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux24 w)(f:Far w):Conclusion w:=normalSound _ _ c24 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2Leaf25
section
namespace B2Proof
open B2Cert H14Moment
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def aux25:Rows:=((((((base).push (-1,511,2,15)).push (-1,511,2,172)).push (-1,511,2,181)).push (-1,511,2,244)).push (-1,511,2,116))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cert25:Data:=⟨[⟨141,1,79900,⟨2,[(22,2),(29,1)]⟩,⟨2,[(25,1)]⟩⟩,⟨240,2,8800,⟨2,[(25,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨496,2,85800,⟨2,[(25,1)]⟩,⟨6,[(9,1)]⟩⟩,⟨164,3,66700,⟨6,[(17,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨339,3,39950,⟨2,[(26,1)]⟩,⟨6,[(17,1)]⟩⟩,⟨141,5,3400,⟨2,[(22,2),(29,1)]⟩,⟨2,[(26,1)]⟩⟩,⟨149,5,21350,⟨2,[(22,2),(23,2),(29,1)]⟩,⟨2,[(27,1)]⟩⟩,⟨338,5,7400,⟨2,[(26,1)]⟩,⟨2,[(22,2),(29,1)]⟩⟩,⟨52,6,24100,⟨6,[(13,1)]⟩,⟨2,[(29,1)]⟩⟩,⟨395,6,8800,⟨2,[(29,1)]⟩,⟨6,[(13,1)]⟩⟩],[(.product 13 9,12264),(.product 26 15,17470),(.product 26 20,2100),(.product 29 17,8540),(.product 26 18,1890),(.product 29 27,15075),(.product 22 12,1160),(.product 24 9,11320),(.product 26 23,19650),(.product 29 4,112300),(.product 13 7,16440),(.product 23 22,53700),(.product 22 22,18500),(.product 22 17,4480),(.product 27 27,5600),(.product 27 25,28950),(.product 26 26,5225),(.product 28 26,24400),(.product 27 13,360),(.product 27 21,3460),(.product 29 10,2510),(.product 26 9,2010),(.product 29 9,4270),(.product 14 14,704),(.product 19 13,920),(.product 21 18,300),(.product 21 19,112),(.product 13 13,3104),(.product 17 13,4056),(.product 21 13,9852),(.product 21 21,5420)]⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c25:Valid (row aux25) cert25:=by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bw25(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone aux25 w)(f:Far w):Conclusion w:=normalSound _ _ c25 w hw (rowPos hz) f
end B2Proof
end

-- ErdosB2HybridJoined
section
namespace B2Hybrid
open B2Cert B2Proof H14Moment
theorem clean0(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux0 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c0 w hw (rowPos hz) (by decide +kernel)
theorem clean1(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux1 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c1 w hw (rowPos hz) (by decide +kernel)
theorem clean2(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux2 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c2 w hw (rowPos hz) (by decide +kernel)
theorem clean3(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux3 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c3 w hw (rowPos hz) (by decide +kernel)
theorem clean4(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux4 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c4 w hw (rowPos hz) (by decide +kernel)
theorem clean5(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux5 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c5 w hw (rowPos hz) (by decide +kernel)
theorem clean6(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux6 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c6 w hw (rowPos hz) (by decide +kernel)
theorem clean7(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux7 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c7 w hw (rowPos hz) (by decide +kernel)
theorem clean8(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux8 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c8 w hw (rowPos hz) (by decide +kernel)
theorem clean9(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux9 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c9 w hw (rowPos hz) (by decide +kernel)
theorem clean10(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux10 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c10 w hw (rowPos hz) (by decide +kernel)
theorem clean11(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux11 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c11 w hw (rowPos hz) (by decide +kernel)
theorem clean13(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux13 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c13 w hw (rowPos hz) (by decide +kernel)
theorem clean14(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux14 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c14 w hw (rowPos hz) (by decide +kernel)
theorem clean16(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux16 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c16 w hw (rowPos hz) (by decide +kernel)
theorem clean17(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux17 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c17 w hw (rowPos hz) (by decide +kernel)
theorem clean18(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux18 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c18 w hw (rowPos hz) (by decide +kernel)
theorem clean19(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux19 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c19 w hw (rowPos hz) (by decide +kernel)
theorem clean20(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux20 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c20 w hw (rowPos hz) (by decide +kernel)
theorem clean22(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux22 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c22 w hw (rowPos hz) (by decide +kernel)
theorem clean23(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux23 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c23 w hw (rowPos hz) (by decide +kernel)
theorem clean24(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux24 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c24 w hw (rowPos hz) (by decide +kernel)
theorem clean25(w:Wt 9)(hw:∀i,0≤ w i)(hz:Zone B2Proof.aux25 w):Conclusion w:=B2Pure.sound _ _ B2Proof.c25 w hw (rowPos hz) (by decide +kernel)
set_option maxRecDepth 4000 in
theorem oriented(w:Wt 9)(hw:∀i,0≤ w i)(hx:Zone base w):Conclusion w:=by
 by_cases hh:0≤ lval (vec (1,511,-2,15)) w
 · have hx:=zonePush hx _ hh
   by_cases hh:0≤ lval (vec (1,511,-2,180)) w
   · have hx:=zonePush hx _ hh
     by_cases hh:0≤ lval (vec (1,511,-2,173)) w
     · have hx:=zonePush hx _ hh
       exact clean0 w hw hx
     · have hx:=zonePush hx (flip (1,511,-2,173)) (by rw[flipVal];linarith only[hh])
       by_cases hh:0≤ lval (vec (1,511,-2,181)) w
       · have hx:=zonePush hx _ hh
         by_cases hh:0≤ lval (vec (1,511,-2,141)) w
         · have hx:=zonePush hx _ hh
           exact clean1 w hw hx
         · have hx:=zonePush hx (flip (1,511,-2,141)) (by rw[flipVal];linarith only[hh])
           exact clean2 w hw hx
       · have hx:=zonePush hx (flip (1,511,-2,181)) (by rw[flipVal];linarith only[hh])
         by_cases hh:0≤ lval (vec (1,511,-2,114)) w
         · have hx:=zonePush hx _ hh
           by_cases hh:0≤ lval (vec (1,511,-2,115)) w
           · have hx:=zonePush hx _ hh
             exact clean3 w hw hx
           · have hx:=zonePush hx (flip (1,511,-2,115)) (by rw[flipVal];linarith only[hh])
             by_cases hh:0≤ lval (vec (1,511,-2,141)) w
             · have hx:=zonePush hx _ hh
               by_cases hh:0≤ lval (vec (1,511,-2,244)) w
               · have hx:=zonePush hx _ hh
                 exact clean4 w hw hx
               · have hx:=zonePush hx (flip (1,511,-2,244)) (by rw[flipVal];linarith only[hh])
                 by_cases hh:0≤ lval (vec (1,511,-2,83)) w
                 · have hx:=zonePush hx _ hh
                   exact clean5 w hw hx
                 · have hx:=zonePush hx (flip (1,511,-2,83)) (by rw[flipVal];linarith only[hh])
                   exact clean6 w hw hx
             · have hx:=zonePush hx (flip (1,511,-2,141)) (by rw[flipVal];linarith only[hh])
               exact clean7 w hw hx
         · have hx:=zonePush hx (flip (1,511,-2,114)) (by rw[flipVal];linarith only[hh])
           exact clean8 w hw hx
   · have hx:=zonePush hx (flip (1,511,-2,180)) (by rw[flipVal];linarith only[hh])
     exact clean9 w hw hx
 · have hx:=zonePush hx (flip (1,511,-2,15)) (by rw[flipVal];linarith only[hh])
   by_cases hh:0≤ lval (vec (1,511,-2,172)) w
   · have hx:=zonePush hx _ hh
     by_cases hh:0≤ lval (vec (1,511,-2,181)) w
     · have hx:=zonePush hx _ hh
       by_cases hh:0≤ lval (vec (1,511,-2,141)) w
       · have hx:=zonePush hx _ hh
         by_cases hh:0≤ lval (vec (1,511,-2,228)) w
         · have hx:=zonePush hx _ hh
           by_cases hh:0≤ lval (vec (1,511,-2,173)) w
           · have hx:=zonePush hx _ hh
             exact clean10 w hw hx
           · have hx:=zonePush hx (flip (1,511,-2,173)) (by rw[flipVal];linarith only[hh])
             exact clean11 w hw hx
         · have hx:=zonePush hx (flip (1,511,-2,228)) (by rw[flipVal];linarith only[hh])
           exact B2Hybrid.bw12 w hw hx
       · have hx:=zonePush hx (flip (1,511,-2,141)) (by rw[flipVal];linarith only[hh])
         exact clean13 w hw hx
     · have hx:=zonePush hx (flip (1,511,-2,181)) (by rw[flipVal];linarith only[hh])
       by_cases hh:0≤ lval (vec (1,511,-2,244)) w
       · have hx:=zonePush hx _ hh
         exact clean14 w hw hx
       · have hx:=zonePush hx (flip (1,511,-2,244)) (by rw[flipVal];linarith only[hh])
         by_cases hh:0≤ lval (vec (1,511,-2,141)) w
         · have hx:=zonePush hx _ hh
           by_cases hh:0≤ lval (vec (1,511,-2,23)) w
           · have hx:=zonePush hx _ hh
             by_cases hh:0≤ lval (vec (1,511,-2,27)) w
             · have hx:=zonePush hx _ hh
               exact B2Hybrid.bw15 w hw hx
             · have hx:=zonePush hx (flip (1,511,-2,27)) (by rw[flipVal];linarith only[hh])
               exact clean16 w hw hx
           · have hx:=zonePush hx (flip (1,511,-2,23)) (by rw[flipVal];linarith only[hh])
             by_cases hh:0≤ lval (vec (1,511,-2,27)) w
             · have hx:=zonePush hx _ hh
               exact clean17 w hw hx
             · have hx:=zonePush hx (flip (1,511,-2,27)) (by rw[flipVal];linarith only[hh])
               exact clean18 w hw hx
         · have hx:=zonePush hx (flip (1,511,-2,141)) (by rw[flipVal];linarith only[hh])
           by_cases hh:0≤ lval (vec (1,511,-2,83)) w
           · have hx:=zonePush hx _ hh
             exact clean19 w hw hx
           · have hx:=zonePush hx (flip (1,511,-2,83)) (by rw[flipVal];linarith only[hh])
             exact clean20 w hw hx
   · have hx:=zonePush hx (flip (1,511,-2,172)) (by rw[flipVal];linarith only[hh])
     by_cases hh:0≤ lval (vec (1,511,-2,181)) w
     · have hx:=zonePush hx _ hh
       exact B2Hybrid.bw21 w hw hx
     · have hx:=zonePush hx (flip (1,511,-2,181)) (by rw[flipVal];linarith only[hh])
       by_cases hh:0≤ lval (vec (1,511,-2,244)) w
       · have hx:=zonePush hx _ hh
         exact clean22 w hw hx
       · have hx:=zonePush hx (flip (1,511,-2,244)) (by rw[flipVal];linarith only[hh])
         by_cases hh:0≤ lval (vec (1,511,-2,116)) w
         · have hx:=zonePush hx _ hh
           by_cases hh:0≤ lval (vec (1,511,-2,180)) w
           · have hx:=zonePush hx _ hh
             exact clean23 w hw hx
           · have hx:=zonePush hx (flip (1,511,-2,180)) (by rw[flipVal];linarith only[hh])
             exact clean24 w hw hx
         · have hx:=zonePush hx (flip (1,511,-2,116)) (by rw[flipVal];linarith only[hh])
           exact clean25 w hw hx
end B2Hybrid
end

-- ErdosB2Normal
section
namespace B2Normal
open B2Cert B2Proof H14Moment Finset
abbrev Sym:=Fin 8
def get{α}[Inhabited α](a:Array α)(j:ℕ):α:=a[j]?.getD default
def p(t:Sym)(i:Fin 9):Fin 9:=get (get (#[#[0,1,2,3,4,5,6,7,8],#[0,1,2,4,3,7,8,5,6],#[0,2,1,3,4,6,5,8,7],#[0,2,1,4,3,8,7,6,5],#[0,3,4,1,2,5,7,6,8],#[0,3,4,2,1,6,8,5,7],#[0,4,3,1,2,7,5,8,6],#[0,4,3,2,1,8,6,7,5]]:Array (Array (Fin 9))) t.val) i.val
def backward(t:Sym):Sym:=get (#[0,1,2,3,4,6,5,7]:Array (Fin 8)) t.val
theorem inv:∀t i,p t (p (backward t) i)=i:=by decide +kernel
theorem rev:∀t i,p (backward t) (p t i)=i:=by decide +kernel
theorem adj:∀t i j,graph (p t i) (p t j)=graph i j:=by decide +kernel
def equiv(t:Sym):Fin 9≃Fin 9:=⟨p t,p (backward t),rev t,inv t⟩
def move(t:Sym)(w:Wt 9):Wt 9:=fun i=>w (p t i)
theorem total(t:Sym)(w:Wt 9):totalW (move t w)=totalW w:=(equiv t).sum_comp w
theorem cost(t:Sym)(w:Wt 9):qval graph (move t w)=qval graph w:=by
 calc
  _=∑i,∑j,(graph (p t i) (p t j):ℝ)*w (p t i)*w (p t j):=by
    unfold qval move;apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[adj]
  _=∑i,∑j,(graph (p t i) j:ℝ)*w (p t i)*w j:=by
    apply sum_congr rfl;intro i _;exact (equiv t).sum_comp (fun j=>(graph (p t i) j:ℝ)*w (p t i)*w j)
  _=_:=(equiv t).sum_comp (fun i=>∑j,(graph i j:ℝ)*w i*w j)
theorem transport(t:Sym)(w:Wt 9)(h:Conclusion (move t w)):Conclusion w:=by
 obtain ⟨x,box,m,c⟩:=h
 refine ⟨move (backward t) x,?_,?_,?_⟩
 · intro i;simpa only[move,inv] using box (p (backward t) i)
 · rw[total];simpa only[total] using m
 · rw[cost];simpa only[total] using c
def Oriented(w:Wt 9):Prop:=w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 4≤ w 2
theorem pick(w:Wt 9):∃t:Sym,Oriented (move t w):=by
 by_cases h0:w 2≤ w 1
 · by_cases h1:w 4≤ w 3
   · by_cases h2:w 4≤ w 2
     · refine ⟨0,?_⟩
       change w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 4≤ w 2
       exact ⟨by linarith, by linarith, by linarith⟩
     · refine ⟨4,?_⟩
       change w 4≤ w 3 ∧ w 2≤ w 1 ∧ w 2≤ w 4
       exact ⟨by linarith, by linarith, by linarith⟩
   · by_cases h2:w 3≤ w 2
     · refine ⟨1,?_⟩
       change w 2≤ w 1 ∧ w 3≤ w 4 ∧ w 3≤ w 2
       exact ⟨by linarith, by linarith, by linarith⟩
     · refine ⟨6,?_⟩
       change w 3≤ w 4 ∧ w 2≤ w 1 ∧ w 2≤ w 3
       exact ⟨by linarith, by linarith, by linarith⟩
 · by_cases h1:w 4≤ w 3
   · by_cases h2:w 4≤ w 1
     · refine ⟨2,?_⟩
       change w 1≤ w 2 ∧ w 4≤ w 3 ∧ w 4≤ w 1
       exact ⟨by linarith, by linarith, by linarith⟩
     · refine ⟨5,?_⟩
       change w 4≤ w 3 ∧ w 1≤ w 2 ∧ w 1≤ w 4
       exact ⟨by linarith, by linarith, by linarith⟩
   · by_cases h2:w 3≤ w 1
     · refine ⟨3,?_⟩
       change w 1≤ w 2 ∧ w 3≤ w 4 ∧ w 3≤ w 1
       exact ⟨by linarith, by linarith, by linarith⟩
     · refine ⟨7,?_⟩
       change w 3≤ w 4 ∧ w 1≤ w 2 ∧ w 1≤ w 3
       exact ⟨by linarith, by linarith, by linarith⟩
def mi(i:Fin 13):ℕ:=get (#[11,13,19,21,52,82,112,140,164,266,322,392,480]:Array ℕ) i.val
def vectors:Rows:=((List.ofFn (fun j:Fin 9=>((1,2^j.val,0,0):Desc)))++
 (List.ofFn (fun j:Fin 13=>((2,511,-5,mi j):Desc)))++[(1,2,-1,4),(1,8,-1,16),(1,4,-1,16)]).toArray
theorem baseEq:base=vectors:=by decide +kernel
theorem full:bits 511=fun _=>1:=by funext i;decide +revert
theorem desc(a b:ℤ)(s t:ℕ)(w:Wt 9):
 lval (vec (a,s,b,t)) w=(a:ℝ)*lval (bits s) w+(b:ℝ)*lval (bits t) w:=by
 simp only [lval,vec,Int.cast_add,Int.cast_mul,add_mul,mul_sum,←sum_add_distrib]
 apply sum_congr rfl;intro i _;ring
theorem fullMass(w:Wt 9):lval (bits 511) w=totalW w:=by rw[full];simp[lval,totalW]
theorem siteMass(m:ℕ)(w:Wt 9):lval (bits m) w=∑i∈sites m,w i:=by
 unfold lval sites;rw[sum_filter];apply sum_congr rfl;intro i _
 by_cases h:m.testBit i.val <;> simp [bits,h]
theorem oneMask:∀i:Fin 9,sites (2^i.val)={i}:=by decide +kernel
theorem unit(i:Fin 9)(w:Wt 9):lval (bits (2^i.val)) w=w i:=by rw[siteMass,oneMask,sum_singleton]
theorem zone(w:Wt 9)(hw:∀i,0≤ w i)(h:Oriented w)(upper:∀j:Fin 13,5*(∑i∈sites (mi j),w i)≤2*totalW w):Zone base w:=by
 rw[baseEq];intro d hd
 simp only[vectors,List.mem_toArray,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false]at hd
 rcases hd with ((⟨j,rfl⟩|⟨j,rfl⟩)|(rfl|rfl|rfl))
 · rw[desc,unit];simp[hw]
 · rw[desc,fullMass,siteMass];norm_num;linarith only[upper j]
 · rw[desc,show lval (bits 2) w=w 1 from unit (1:Fin 9) w,show lval (bits 4) w=w 2 from unit (2:Fin 9) w];norm_num;linarith only[h.1]
 · rw[desc,show lval (bits 8) w=w 3 from unit (3:Fin 9) w,show lval (bits 16) w=w 4 from unit (4:Fin 9) w];norm_num;linarith only[h.2.1]
 · rw[desc,show lval (bits 4) w=w 2 from unit (2:Fin 9) w,show lval (bits 16) w=w 4 from unit (4:Fin 9) w];norm_num;linarith only[h.2.2]
end B2Normal
end

-- ErdosWeightedHom
section
namespace ErdosWeightedHom
open Finset H14Moment
abbrev Sol {n:ℕ}(A:Mat n)(w:Wt n):Prop:=∃x:Wt n,(∀i,0≤ x i ∧ x i≤ w i) ∧ totalW x=totalW w/2 ∧ 25*qval A x≤(totalW w)^2
def All {n:ℕ}(A:Mat n):Prop:=∀w:Wt n,(∀i,0≤ w i)→ Sol A w
variable {n m:ℕ}
def push(f:Fin n→ Fin m)(w:Wt n)(t:Fin m):ℝ:=∑i,if f i=t then w i else 0
theorem total(f:Fin n→ Fin m)(w:Wt n):totalW (push f w)=totalW w:=by
 unfold totalW push;rw[sum_comm];simp
theorem positive(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)(t:Fin m):0≤ push f w t:=by
 apply sum_nonneg;intro i _;split <;> simp_all
theorem gather(f:Fin n→ Fin m)(u:Wt n)(v:Wt m):
 (∑i,u i*v (f i))=∑j,push f u j*v j:=by
 unfold push;simp_rw[sum_mul];rw[sum_comm]
 apply sum_congr rfl;intro i _
 simp only[ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
theorem times(f:Fin n→ Fin m)(w:Wt n)(v:Wt m)(j:Fin m):
 push f (fun i=>w i*v (f i)) j=push f w j*v j:=by
 unfold push;rw[sum_mul];apply sum_congr rfl;intro i _
 by_cases e:f i=j <;> simp[e]
theorem qpull(f:Fin n→ Fin m)(B:Mat m)(x:Wt n):
 qval (fun i j=>B (f i) (f j)) x=qval B (push f x):=by
 calc
  _=∑i,x i*∑j,x j*(B (f i) (f j):ℝ):=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
  _=∑i,x i*∑s,push f x s*(B (f i) s:ℝ):=by
    apply sum_congr rfl;intro i _;rw[gather f x (fun s=>(B (f i) s:ℝ))]
  _=∑t,push f x t*∑s,push f x s*(B t s:ℝ):=gather f x (fun t=>∑s,push f x s*(B t s:ℝ))
  _=_:=by
    unfold qval;apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;ring
theorem transfer(A:Mat n)(B:Mat m)(f:Fin n→ Fin m)(w:Wt n)(hw:∀i,0≤ w i)
 (morph:∀i j,w i≠0→ w j≠0→ A i j≤ B (f i) (f j))(good:Sol B (push f w)):Sol A w:=by
 classical
 obtain ⟨y,cap,sz,cost⟩:=good
 let u:=push f w
 let r:Wt m:=fun j=>if u j=0 then 0 else y j/u j
 have b(j):0≤ r j ∧ r j≤1:=by
  unfold r;split
  · norm_num
  · rename_i h;have pos:=lt_of_le_of_ne (positive f w hw j) (Ne.symm h)
    exact ⟨div_nonneg (cap j).1 pos.le,(div_le_one₀ pos).mpr (cap j).2⟩
 let x:Wt n:=fun i=>w i*r (f i)
 have xc(i):0≤ x i ∧ x i≤ w i:=⟨mul_nonneg (hw i) (b _).1,by simpa [x] using mul_le_mul_of_nonneg_left (b (f i)).2 (hw i)⟩
 have grouped:push f x=y:=by
   funext j;change push f (fun i=>w i*r (f i)) j=y j;rw[times]
   change u j*r j=y j
   by_cases z:u j=0
   · have yz:y j=0:=le_antisymm ((cap j).2.trans_eq z) (cap j).1
     simp[z,yz]
   · simp only[r,if_neg z];field_simp
 have sq:qval A x≤ qval (fun i j=>B (f i) (f j)) x:=by
  unfold qval;apply sum_le_sum;intro i _;apply sum_le_sum;intro j _
  by_cases h:w i=0
  · simp[x,h]
  by_cases k:w j=0
  · simp[x,k]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast morph i j h k) (xc i).1) (xc j).1
 rw[qpull f B x,grouped]at sq;rw[total]at sz cost
 refine ⟨x,xc,?_,by linarith⟩
 rw[←total f x,grouped,sz]
end ErdosWeightedHom
end

-- ErdosRealTransfer
section
namespace ErdosRealRounding
open Finset SimpleGraph
theorem quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

end ErdosRealRounding
end

-- ErdosRealPipage
section
namespace ErdosRealRounding
open Finset SimpleGraph
theorem fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

end ErdosRealRounding
end

-- ErdosRealHalf
section
namespace ErdosRealRounding
open Finset SimpleGraph
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=ErdosCycleFrame.two_mul_induce_edgeSet_ncard G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast ErdosCycleFrame.two_mul_induce_edgeSet_ncard G S
    linarith [hSQ,hy_edge,hedge]
end ErdosRealRounding
end

-- ErdosWeightedGraphTransfer
section
namespace ErdosWeightedGraphTransfer
open Finset SimpleGraph H14Moment ErdosWeightedHom
variable {V:Type}[Fintype V]
def loads{m:ℕ}(f:V→ Fin m)(u:V→ℝ)(j:Fin m):ℝ:=∑v,if f v=j then u v else 0
theorem nonneg{m:ℕ}(f:V→ Fin m)(u:V→ℝ)(h:∀v,0≤ u v)(j):0≤ loads f u j:=by
 apply sum_nonneg;intro i _;split <;> simp_all
def Good(G:SimpleGraph V)[DecidableRel G.Adj](w:V→ℝ):Prop:=
 ∃x:V→ℝ,(∀u,0≤ x u ∧ x u≤ w u) ∧ (∑u,x u)=(∑v,w v)/2 ∧
 25*(∑u,∑v,if G.Adj u v then x u*x v else 0)≤(∑v,w v)^2
def AllGood(G:SimpleGraph V)[DecidableRel G.Adj]:Prop:=∀w:V→ℝ,(∀i,0≤ w i)→ Good G w
theorem atMass {m:ℕ}(B:Mat m)(b0:∀i j,0 ≤ B i j)
 (G:SimpleGraph V)[DecidableRel G.Adj](f:V→ Fin m)
 (edge:∀u v,G.Adj u v → 1 ≤ B (f u) (f v))
 (u:V→ℝ)(u0:∀i,0≤ u i)(cert:Sol B (loads f u)):Good G u:=by
 classical
 let e:=Fintype.equivFin V
 let A:Mat (Fintype.card V):=fun i j=>if G.Adj (e.symm i) (e.symm j) then 1 else 0
 let q:Fin (Fintype.card V)→ Fin m:=fun i=>f (e.symm i)
 let w:Wt (Fintype.card V):=fun i=>u (e.symm i)
 have pos:∀i,0≤ w i:=fun i=>u0 (e.symm i)
 have cmp:∀i j,w i≠0→ w j≠0→ A i j≤ B (q i) (q j):=by
  intro i j _ _;dsimp only [A,q];split
  · exact edge _ _ ‹_›
  · exact b0 _ _
 have eq:push q w=loads f u:=by funext j;exact e.symm.sum_comp (fun v=>if f v=j then u v else 0)
 obtain ⟨x,bd,sz,cost⟩:=transfer A B q w pos cmp (eq ▸ cert)
 have tw:totalW w=(∑v,u v):=e.symm.sum_comp u
 rw[tw]at sz cost
 let y:V→ℝ:=fun v=>x (e v)
 refine ⟨y,fun v=>?_,(e.sum_comp x).trans sz,?_⟩
 · simpa only[w,Equiv.symm_apply_apply] using bd (e v)
 have join:(∑a,∑b,if G.Adj a b then y a*y b else 0)=qval A x:=by
  let L(i j:Fin (Fintype.card V)):ℝ:=(A i j:ℝ)*x i*x j
  calc
   _=∑a:V,∑b:V,L (e a) (e b):=by
    apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _
    by_cases h:G.Adj a b <;> simp [h,L,A,y]
   _=∑a:V,∑j,L (e a) j:=by apply sum_congr rfl;intro a _;exact e.sum_comp (L (e a))
   _=qval A x:=e.sum_comp (fun i=>∑j,L i j)
 rw[join];exact cost
theorem all {m:ℕ}(B:Mat m)(b0:∀i j,0 ≤ B i j)(cert:All B)
 (G:SimpleGraph V)[DecidableRel G.Adj](f:V→ Fin m)
 (edge:∀u v,G.Adj u v → 1 ≤ B (f u) (f v)):AllGood G:=
 fun w h=>atMass B b0 G f edge w h (cert _ (nonneg f w h))
theorem integer [DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](c:Good G (fun _=>1)):
 ∃S:Finset V,S.card=Fintype.card V/2 ∧ 50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 obtain ⟨x,box,mass,cost⟩:=c
 simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at mass cost
 obtain ⟨S,sz,le⟩:=ErdosRealRounding.round_to G x ((Fintype.card V:ℝ)^2/50) (by positivity) box mass.ge (by linarith)
 refine ⟨S,sz,?_⟩
 have h:50*((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤(Fintype.card V:ℝ)^2:=by linarith
 exact_mod_cast h
end ErdosWeightedGraphTransfer
end

-- ErdosB2GraphFast
section
namespace ErdosB2GraphFast
open Finset SimpleGraph H14Moment B2Cert B2Proof ErdosWeightedGraphTransfer ErdosWeightedHom
variable {V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
def Exact:Prop:=∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
def Bad:Prop:=∀U:Set V,2*U.ncard+1≥ Fintype.card V → 50*(G.induce U).edgeSet.ncard>(Fintype.card V)^2
theorem orBad:Exact G ∨ Bad G:=by
 classical
 apply or_iff_not_imp_left.mpr
 intro nope U hu;by_contra! edge
 let S:=U.toFinset
 have su:(S:Set V)=U:=by simp[S]
 have sc:S.card=U.ncard:=by rw[←su,Set.ncard_coe_finset]
 obtain ⟨T,ts,sz⟩:=Finset.exists_subset_card_eq (show Fintype.card V/2≤ S.card by omega)
 have le:∑u∈T,(T.filter (G.Adj u)).card≤∑u∈S,(S.filter (G.Adj u)).card:=
  (Finset.sum_le_sum (fun u _=>Finset.card_le_card (Finset.filter_subset_filter _ ts))).trans (Finset.sum_le_sum_of_subset ts)
 rw[←ErdosCycleFrame.two_mul_induce_edgeSet_ncard,←ErdosCycleFrame.two_mul_induce_edgeSet_ncard,su]at le
 exact nope ⟨T,sz,by omega⟩
theorem independent:∀j:Fin 13,∀u∈sites (B2Normal.mi j),∀v∈sites (B2Normal.mi j),graph u v=0:=by decide +kernel
omit [DecidableEq V] in
theorem total(f:V→ Fin 9):totalW (loads f (fun _=>1))=(Fintype.card V:ℝ):=by
 unfold totalW loads;rw[sum_comm];simp
def fibre(f:V→ Fin 9)(t:B2Normal.Sym)(K:Finset (Fin 9)):Finset V:=univ.filter fun v=>(B2Normal.equiv t).symm (f v)∈K
theorem mass(f:V→ Fin 9)(t:B2Normal.Sym)(K:Finset (Fin 9)):
 ∑i∈K,B2Normal.move t (loads f (fun _=>1)) i=((fibre f t K).card:ℝ):=by
 classical
 have e(v:V)(i:Fin 9):(f v=B2Normal.p t i) ↔ ((B2Normal.equiv t).symm (f v)=i):=by rw[Equiv.symm_apply_eq];rfl
 unfold B2Normal.move loads
 rw[sum_comm];simp_rw[e,Finset.sum_ite_eq]
 exact Finset.sum_boole _ _
theorem solve(tr:G.CliqueFree 3)(f:V→ Fin 9)(go:∀u v,G.Adj u v → graph (f u) (f v)=1):Exact G:=by
 classical
 rcases orBad G with yes|bad
 · exact yes
 · let w:=loads f (fun _=>1)
   have nn(i:Fin 9):0≤ w i:=nonneg f _ (fun _=>by norm_num) _
   obtain ⟨t,sorted⟩:=B2Normal.pick w
   let e:=B2Normal.equiv t
   have back(i:Fin 9):B2Normal.p t (e.symm i)=i:=e.apply_symm_apply i
   have upp(j:Fin 13):5*(∑i∈sites (B2Normal.mi j),B2Normal.move t w i)≤2*totalW (B2Normal.move t w):=by
    let K:=sites (B2Normal.mi j)
    let I:=fibre f t K
    have ind:G.IsIndepSet (I:Set V):=by
     intro u hu v hv _ ed
     have a:=independent j (e.symm (f u)) (mem_filter.mp hu).2 (e.symm (f v)) (mem_filter.mp hv).2
     have b:=B2Normal.adj t (e.symm (f u)) (e.symm (f v))
     rw[back,back,a,go u v ed]at b
     contradiction
    have strict:=OMA.R_Erdos128_erdos_128_R2.five_mul_indep_lt_two_mul_card G tr bad _ ind
    rw[Set.ncard_coe_finset]at strict;rw[B2Normal.total,total]
    rw[mass];change 5*(I.card:ℝ)≤2*(Fintype.card V:ℝ)
    exact_mod_cast strict.le
   have c:=B2Hybrid.oriented _ (fun i=>nn _) (B2Normal.zone _ (fun i=>nn _) sorted upp)
   have real:=B2Normal.transport t w c
   exact integer G (atMass graph (by decide +kernel) G f (fun i j ed=>(go i j ed).ge) (fun _=>1) (fun _=>by norm_num) real)
end ErdosB2GraphFast
end

-- ErdosShortestOdd
section
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
def OddLength(n:ℕ):Prop:=Odd n ∧ ∃v:V,∃p:G.Walk v v,p.length=n
theorem existsMinimal (h:¬G.Colorable 2):∃v:V,∃p:G.Walk v v,Odd p.length ∧ ∀n,OddLength G n→ p.length≤ n:=by
 classical
 rw[SimpleGraph.two_colorable_iff_forall_loop_even]at h
 push Not at h
 obtain ⟨v,p,he⟩:=h
 have ex:∃n,OddLength G n:=⟨p.length,Nat.not_even_iff_odd.mp he,v,p,rfl⟩
 obtain ⟨odd,u,w,hw⟩:=Nat.find_spec ex
 refine ⟨u,w,hw ▸ odd,?_⟩
 intro n hn;rw[hw];exact Nat.find_min' ex hn
theorem noChord {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n){i j:ℕ}(gap:i+1<j)(inrange:j≤ p.length)(inside:j-i+1<p.length):
 ¬G.Adj (p.getVert i) (p.getVert j):=by
 intro e
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i) = p.getVert j := by
   rw[drop_getVert,off]
 let a:=(((p.drop i).take (j-i)).copy rfl last).concat e.symm
 let b:=((p.take i).concat e).append (p.drop j)
 have la:a.length=j-i+1:=by simp[a,inf_eq_left.mpr (show j-i≤ p.length-i by omega)]
 have lb:b.length=i+1+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤ p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases ev:Even (j-i)
 · obtain ⟨d,hd⟩:=ev
   have oa:Odd a.length:=⟨d,by omega⟩
   have le:=hm _ ⟨oa,_,a,rfl⟩
   omega
 · have od:=Nat.not_even_iff_odd.mp ev
   obtain ⟨d,hd⟩:=od
   have ob:Odd b.length:=⟨q-d,by omega⟩
   have le:=hm _ ⟨ob,_,b,rfl⟩
   omega
theorem subpath {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n)(hh:11≤ p.length)(i j:Fin 10):
 G.Adj (p.getVert i.val) (p.getVert j.val) ↔ i.val+1=j.val ∨ j.val+1=i.val:=by
 constructor
 · intro h
   by_contra! no
   have ne:i.val≠j.val:=fun e=>G.irrefl (e ▸ h)
   rcases lt_or_gt_of_ne ne with a|a
   · exact noChord G p ho hm (by omega:i.val+1<j.val) (by omega) (by omega) h
   · exact noChord G p ho hm (by omega:j.val+1 < i.val) (by omega) (by omega) h.symm
 · rintro (eq|eq)
   · exact eq ▸ p.adj_getVert_succ (by omega:i.val<p.length)
   · exact eq ▸ (p.adj_getVert_succ (by omega:j.val<p.length)).symm
end ErdosShortestOdd
end

-- ErdosOddCycle
section
namespace ErdosShortestOdd
open SimpleGraph SimpleGraph.Walk
variable {V:Type*}(G:SimpleGraph V)
def Step(n i j:ℕ):Prop:=i+1=j ∨ (i+1=n ∧ j=0)
def CycleAdj(n i j:ℕ):Prop:=Step n i j ∨ Step n j i
theorem distinct {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n){i j:ℕ}(gap:i<j)(inside:j<p.length):
 p.getVert i≠p.getVert j:=by
 intro same
 have off:i+(j-i)=j:=by omega
 have last:(p.drop i).getVert (j-i)=p.getVert i:=by rw[drop_getVert,off,same]
 let a:=((p.drop i).take (j-i)).copy rfl last
 let b:=(p.take i).append ((p.drop j).copy same.symm rfl)
 have la:a.length=j-i:=by simp[a,inf_eq_left.mpr (show j-i≤ p.length-i by omega)]
 have lb:b.length=i+(p.length-j):=by simp[b,inf_eq_left.mpr (show i≤ p.length by omega)]
 rcases ho with ⟨q,hq⟩
 by_cases od:Odd (j-i)
 · have le:=hm _ ⟨la ▸ od,_,a,rfl⟩;omega
 · obtain ⟨k,hk⟩:=Nat.not_odd_iff_even.mp od
   have bOdd:Odd b.length:=⟨q-k,by omega⟩
   have le:=hm _ ⟨bOdd,_,b,rfl⟩;omega
theorem closedEmbedding {v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n):
 ∃e:Fin p.length ↪ V,∀i j,G.Adj (e i) (e j) ↔ CycleAdj p.length i.val j.val:=by
 let e:Fin p.length ↪ V:=⟨fun i=>p.getVert i.val,by
   intro i j h;apply Fin.ext
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact (distinct G p ho hm a j.isLt h).elim
   · exact a
   · exact (distinct G p ho hm a i.isLt h.symm).elim⟩
 refine ⟨e,fun i j=>?_⟩
 change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ _
 have forward(i j:Fin p.length)(a:Step p.length i.val j.val):G.Adj (p.getVert i.val) (p.getVert j.val):=by
   rcases a with a|⟨a,b⟩
   · exact a ▸ p.adj_getVert_succ i.isLt
   · have ed:=p.adj_getVert_succ i.isLt
     rw[a,p.getVert_length]at ed;simpa only[b,p.getVert_zero] using ed
 constructor
 · intro h
   by_contra no
   have short(i j:Fin p.length)(lt:i.val<j.val)(ea:G.Adj (p.getVert i.val) (p.getVert j.val))
    (notf:¬Step p.length i.val j.val)(notb:¬Step p.length j.val i.val):False:=by
     unfold Step at notf notb;push Not at notf notb
     exact noChord G p ho hm (by omega:i.val+1<j.val) j.isLt.le (by omega) ea
   rcases lt_trichotomy i.val j.val with a|a|a
   · exact short i j a h (fun f=>no (Or.inl f)) (fun b=>no (Or.inr b))
   · exact G.irrefl (a ▸ h)
   · exact short j i a h.symm (fun b=>no (Or.inr b)) (fun f=>no (Or.inl f))
 · rintro (f|b)
   · exact forward i j f
   · exact (forward j i b).symm
end ErdosShortestOdd
end

-- ErdosOddContacts
section
namespace ErdosOddContacts
open SimpleGraph ErdosShortestOdd
def encode:{n:ℕ}→(Fin n→ Bool)→ℕ
|0,_=>0
|n+1,f=>Nat.bit (f 0) (encode (n:=n) fun i=>f i.succ)
theorem bound{n:ℕ}(f:Fin n→ Bool):encode f<2^n:=by
 induction n with
 | zero=>simp[encode]
 | succ n ih=>rw[encode,Nat.bit_lt_two_pow_succ_iff];exact ih _
theorem recover{n:ℕ}(f:Fin n→ Bool)(i:Fin n):(encode f).testBit i.val=f i:=by
 induction n with
 | zero=>exact i.elim0
 | succ n ih=>
    refine Fin.cases (by rw[encode];exact Nat.testBit_bit_zero _ _) (fun j=>?_) i
    rw[encode,Fin.val_succ,Nat.testBit_bit_succ];exact ih _ j
def Guard(n j c d:ℕ):Prop:=∀a k:Fin n,k.val+j<n→ Odd (k.val+j)→ c.testBit a.val=true→ d.testBit ((a.val+k.val)%n)=true→ False
instance(n j c d:ℕ):Decidable (Guard n j c d):=by unfold Guard;infer_instance
instance(n i j:ℕ):Decidable (CycleAdj n i j):=by unfold CycleAdj Step;infer_instance
variable {V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj]
def number{n:ℕ}(e:Fin n→ V)(u:V):ℕ:=encode (fun t=>decide (G.Adj (e t) u))
theorem bit{n:ℕ}(e:Fin n→ V)(u:V)(t:Fin n):
 (number G e u).testBit t.val=true ↔ G.Adj (e t) u:=by rw[number,recover,decide_eq_true_eq]
def site{n:ℕ}(hn:0<n)(e:Fin n→ V)(i:ℕ):V:=e ⟨i%n,Nat.mod_lt _ hn⟩
theorem fwd{n:ℕ}(hn:0<n)(i:ℕ):Step n (i%n) ((i+1)%n):=by
 have l:=Nat.mod_lt i hn
 by_cases a:i%n+1<n
 · left;rw[←Nat.mod_add_mod i n 1,Nat.mod_eq_of_lt a]
 · right;have eq:i%n+1=n:=by omega
   exact ⟨eq,by rw[←Nat.mod_add_mod i n 1,eq,Nat.mod_self]⟩ 
omit [DecidableRel G.Adj] in
theorem siteAdj{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(i:ℕ):
 G.Adj (site hn e i) (site hn e (i+1)):=by
 apply (ed _ _).mpr;exact Or.inl (fwd hn i)
omit [DecidableRel G.Adj] in
def line(f:ℕ→ V)(ed:∀i,G.Adj (f i) (f (i+1)))(s:ℕ) : (k : ℕ) → G.Walk (f s) (f (s+k))
 | 0 => Walk.nil
 | k+1 =>(line f ed s k).concat (ed _)
omit [DecidableRel G.Adj] in
theorem len(f:ℕ→ V)(ed:∀i,G.Adj (f i) (f (i+1)))(s k:ℕ):(line G f ed s k).length=k:=by
 induction k with
 |zero=>rfl
 |succ k ih=>rw[line,SimpleGraph.Walk.length_concat,ih]
theorem siteBit{n:ℕ}(hn:0<n)(e:Fin n→ V)(u:V)(i:ℕ):
 (number G e u).testBit (i%n)=true ↔ G.Adj (site hn e i) u:=bit G e u ⟨_,Nat.mod_lt _ hn⟩
theorem guardOne{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→ n≤ k)(u:V):Guard n 2 (number G e u) (number G e u):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e u (a.val+k.val)).mp bc
 let w:=((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat qa.symm
 have ln:w.length=k.val+2:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
theorem guardTwo{n:ℕ}(hn:0<n)(e:Fin n→ V)(ed:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)
 (minimal:∀k,OddLength G k→ n≤ k)(u v:V)(uv:G.Adj u v):Guard n 3 (number G e u) (number G e v):=by
 intro a k lt ho ac bc
 have qa:=((siteBit G hn e u a.val).mp (by rwa[Nat.mod_eq_of_lt a.isLt]))
 have qb:=(siteBit G hn e v (a.val+k.val)).mp bc
 let w:=(((line G (site hn e) (siteAdj G hn e ed) a.val k.val).concat qb).concat uv.symm).concat qa.symm
 have ln:w.length=k.val+3:=by simp[w,len]
 exact (Nat.not_le_of_lt lt) (minimal _ ⟨ho,_,w,ln⟩)
end ErdosOddContacts
end

-- ErdosPentagonSeed
section
namespace ErdosPentagonSeed
open SimpleGraph ErdosOddContacts ErdosShortestOdd
abbrev F:=Fin 5
def Indep(c:ℕ):Prop:=∀i j:F,c.testBit i.val=true→ c.testBit j.val=true→¬CycleAdj 5 i.val j.val
def Single(c:ℕ):Prop:=∃t:F,∀j:F,c.testBit j.val=true ↔ j=t
def Double(c:ℕ)(t:F):Prop:=∀j:F,c.testBit j.val=true ↔ CycleAdj 5 t.val j.val
def ctype(c:ℕ):F:=if c=18 then 0 else if c=5 then 1 else if c=10 then 2 else if c=20 then 3 else 4
instance(c:ℕ):Decidable (Indep c):=by unfold Indep;infer_instance
instance(c:ℕ):Decidable (Single c):=by unfold Single;infer_instance
instance(c:ℕ)(t:F):Decidable (Double c t):=by unfold Double;infer_instance
theorem types:∀c:Fin 32,Indep c.val→ c.val=0 ∨ Single c.val ∨ Double c.val (ctype c.val):=by decide +kernel
theorem cross:∀b d:F,(∀j:F,CycleAdj 5 b.val j.val→¬CycleAdj 5 d.val j.val)→ CycleAdj 5 b.val d.val:=by decide +kernel
def Seed{V:Type*}(G:SimpleGraph V):Prop:=∃(e:F→ V)(u:V)(t:F),
 (∀i j,G.Adj (e i) (e j) ↔ CycleAdj 5 i.val j.val) ∧ (∀i,G.Adj (e i) u ↔ i=t)
variable {V:Type*}
theorem baseInduced {G:SimpleGraph V}(e:F→ V)(ec:∀i j,G.Adj (e i) (e j) ↔ CycleAdj 5 i.val j.val):Function.Injective e:=by
 intro i j ij
 have eq:∀k:F,CycleAdj 5 i.val k.val ↔ CycleAdj 5 j.val k.val:=by
  intro k;rw[←ec,←ec,ij]
 exact (show ∀i j:F,(∀k:F,CycleAdj 5 i.val k.val ↔ CycleAdj 5 j.val k.val)→ i=j by decide +kernel) i j eq
theorem seedOrCycle (G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(conn:G.Preconnected)
 (e:F→ V)(ec:∀i j,G.Adj (e i) (e j) ↔ CycleAdj 5 i.val j.val):
 Seed G ∨ ∃f:V→ F,∀u v,G.Adj u v→ CycleAdj 5 (f u).val (f v).val:=by
 classical
 by_cases yes:Seed G
 · exact Or.inl yes
 let m:=number G e
 have comp(u:V):Indep (m u):=by
  intro i j a b edge
  exact tri {e i,e j,u} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(ec i j).mpr edge,(bit G e u i).mp a,(bit G e u j).mp b⟩)
 have double(u:V)(nz:m u≠0):Double (m u) (ctype (m u)):=by
  rcases types ⟨m u,bound _⟩ (comp u) with zero|single|double
  · exact (nz zero).elim
  · obtain ⟨t,st⟩:=single
    exact (yes ⟨e,u,t,ec,fun i=>(bit G e u i).symm.trans (st i)⟩).elim
  · exact double
 have nohit(v:V)(z:m v=0)(i:F):¬G.Adj (e i) v:=by
  intro a;have ca:=(bit G e v i).mpr a
  change (m v).testBit i.val=true at ca;rw[z]at ca;simp at ca
 have step(u v:V)(uv:G.Adj u v)(nz:m u≠0):m v≠0:=by
  intro zv
  let t:=ctype (m u)
  have old(i:F):G.Adj (e i) u ↔ CycleAdj 5 t.val i.val:=(bit G e u i).symm.trans (double u nz i)
  let a:=fun i:F=>if i=t then u else e i
  apply yes;refine ⟨a,v,t,?_,?_⟩
  · intro i j;by_cases it:i=t <;> by_cases jt:j=t
    · subst i;subst j;have empty:∀j:F,¬CycleAdj 5 j.val j.val:=by decide +kernel
      simp [a,empty t]
    · subst i;simp only[a,if_pos rfl,if_neg jt];exact (G.adj_comm _ _).trans (old j)
    · subst j;simp only[a,if_pos rfl,if_neg it];exact (old i).trans (by unfold CycleAdj;exact or_comm)
    · simpa only[a,if_neg it,if_neg jt] using ec i j
  · intro i;by_cases x:i=t
    · subst i;simp only[a,if_pos rfl,iff_true];exact uv
    · simp [a,x,nohit v zv i]
 have walk{u v:V}(p:G.Walk u v):m u≠0→ m v≠0:=by
  induction p with
  | nil=>exact id
  | cons ed p ih=>exact fun h=>ih (step _ _ ed h)
 have base:m (e 0)≠0:=fun z=>nohit _ z 1 ((ec 1 0).mpr (by decide +kernel))
 have all(v):m v≠0:=by obtain ⟨p⟩:=conn (e 0) v;exact walk p base
 refine Or.inr ⟨fun u=>ctype (m u),fun u v uv=>cross _ _ (fun j a b=>?_)⟩
 have pu:=(bit G e u j).mp ((double u (all u) j).mpr a)
 have pv:=(bit G e v j).mp ((double v (all v) j).mpr b)
 exact tri {e j,u,v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨pu,pv,uv⟩)
end ErdosPentagonSeed
end

-- ErdosFiniteObstruction
section
namespace ErdosFiniteObstruction
open Matrix
def cell (a:Array ℕ)(i j:ℕ):Bool:=(a[i]?.getD 0).testBit j
def mat(n:ℕ)(a:Array ℕ):Matrix (Fin n) (Fin n) ℤ:=fun i j=>if cell a i.val j.val then 1 else 0
def ar(n m:ℕ)(a:Array (Array ℤ)):Matrix (Fin n) (Fin m) ℤ:=fun i j=>((a[i.val]?.getD #[])[j.val]?.getD 0)
def vals(n:ℕ)(a:Array ℤ)(i:Fin n):ℤ:=a[i.val]?.getD 0
def Gram (n:ℕ)(a:Array ℕ):Prop:=∃W:Matrix (Fin n) (Fin 5) ℤ, ∃d:Fin 5→ℤ,
 (∀j,0<d j) ∧ Wᵀ*mat n a*W=diagonal (fun j=> -d j)
def InvertibleMask(a:Array ℕ):Prop:=∃D:Matrix (Fin 5) (Fin 5) ℤ,∃d:ℤ,0<d ∧ mat 5 a*D=d • (1:Matrix (Fin 5) (Fin 5) ℤ)
def Border(n:ℕ)(a:Array ℕ):Prop:=∃(e f:Fin 5→ Fin n)(b:Array ℕ), InvertibleMask b ∧
 (∀i j,cell a (e i).val (e j).val=false) ∧ (∀i j,cell a (f i).val (e j).val=cell b i.val j.val)
def Bad(n:ℕ)(a:Array ℕ):Prop:=Border n a ∨ Gram n a
end ErdosFiniteObstruction
end

-- ErdosCanonicalSeed
section
namespace ErdosPentagonSeed
open ErdosShortestOdd ErdosFiniteObstruction SimpleGraph
def pattern:Array ℕ:=#[50,5,10,20,9,1]
private def j(i:Fin 6):Fin 5:=⟨i.val%5,Nat.mod_lt _ (by decide)⟩
private theorem aa:∀t:F,∀i l:Fin 6,i.val<5→ l.val<5→
 (CycleAdj 5 (t+j i).val (t+j l).val ↔ cell pattern i.val l.val=true):=by decide +kernel
private theorem au:∀t:F,∀i l:Fin 6,i.val<5→¬l.val<5→
 (t+j i=t ↔ cell pattern i.val l.val=true):=by decide +kernel
private theorem ua:∀t:F,∀i l:Fin 6,¬i.val<5→ l.val<5→
 (t+j l=t ↔ cell pattern i.val l.val=true):=by decide +kernel
private theorem uu:∀i l:Fin 6,¬i.val<5→¬l.val<5→ cell pattern i.val l.val=false:=by decide +kernel
private theorem distinctRows:∀i l:Fin 6,(∀b:Fin 6,cell pattern i.val b.val=cell pattern l.val b.val)→ i=l:=by decide +kernel
theorem canonical{V:Type*}(G:SimpleGraph V)(seed:Seed G):
 ∃v:Fin 6↪V,∀i l,G.Adj (v i) (v l) ↔ cell pattern i.val l.val=true:=by
 obtain ⟨e,u,t,ed,pend⟩:=seed
 let v(i:Fin 6):V:=if i.val<5 then e (t+j i) else u
 have actual(i l:Fin 6):G.Adj (v i) (v l) ↔ cell pattern i.val l.val=true:=by
  by_cases hi:i.val<5 <;> by_cases hl:l.val<5
  · simpa only[v,if_pos hi,if_pos hl] using (ed _ _).trans (aa t i l hi hl)
  · simpa only[v,if_pos hi,if_neg hl] using (pend _).trans (au t i l hi hl)
  · simpa only[v,if_neg hi,if_pos hl] using (G.adj_comm u _).trans ((pend _).trans (ua t i l hi hl))
  · simp [v,hi,hl,uu i l hi hl]
 have inj:Function.Injective v:=by
  intro i l eq
  apply distinctRows;intro b
  have he:(cell pattern i.val b.val=true ↔ cell pattern l.val b.val=true):=(actual i b).symm.trans (eq ▸ (actual l b))
  exact Bool.eq_iff_iff.mpr he
 exact ⟨⟨v,inj⟩,actual⟩
end ErdosPentagonSeed
end

-- ErdosSeedContact
section
namespace ErdosSeedContact
open ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
abbrev P:=Fin 6
def fits{V:Type*}(G:SimpleGraph V){n:ℕ}(e:Fin n→ V)(A:Fin n→ Fin n→ Bool):Prop:=
 ∀i j,G.Adj (e i) (e j) ↔ A i j=true
def Occurs{V:Type*}(G:SimpleGraph V){n:ℕ}(A:Fin n→ Fin n→ Bool):Prop:=∃e:Fin n→ V,fits G e A
def raw(n:ℕ)(a:Array ℕ)(i j:Fin n):Bool:=cell a i.val j.val
def contactInd(m:ℕ):Prop:=∀i j:P,m.testBit i.val=true→ m.testBit j.val=true→ raw 6 pattern i j=false
instance(m:ℕ):Decidable (contactInd m):=by unfold contactInd;infer_instance
def source{t:ℕ}(cs:Fin t→ℕ)(es:Fin t→ Fin t→ Bool)(i j:Fin (6+t)):Bool:=
 if hi:i.val<6 then
   if hj:j.val<6 then raw 6 pattern ⟨i.val,hi⟩ ⟨j.val,hj⟩
   else (cs ⟨j.val-6,by omega⟩).testBit i.val
 else if hj:j.val<6 then (cs ⟨i.val-6,by omega⟩).testBit j.val else es ⟨i.val-6,by omega⟩ ⟨j.val-6,by omega⟩
def pick{V:Type*}{t:ℕ}(e:P→ V)(r:Fin t→ V)(i:Fin (6+t)):V:=
 if h:i.val<6 then e ⟨i.val,h⟩ else r ⟨i.val-6,by omega⟩
theorem extend{V:Type*}(G:SimpleGraph V){t:ℕ}(e:P→ V)(be:fits G e (raw 6 pattern))(r:Fin t→ V)
 (cs:Fin t→ℕ)(es:Fin t→ Fin t→ Bool)
 (ce:∀i l,G.Adj (e i) (r l) ↔ (cs l).testBit i.val=true)
 (ee:fits G r es):fits G (pick e r) (source cs es):=by
 intro i j
 by_cases hi:i.val<6 <;> by_cases hj:j.val<6
 · simpa only[pick,source,dif_pos hi,dif_pos hj] using be ⟨i.val,hi⟩ ⟨j.val,hj⟩
 · simpa only[pick,source,dif_pos hi,dif_neg hj] using ce ⟨i.val,hi⟩ ⟨j.val-6,by omega⟩
 · simpa only[pick,source,dif_neg hi,dif_pos hj] using (G.adj_comm _ _).trans (ce ⟨j.val,hj⟩ ⟨i.val-6,by omega⟩)
 · simpa only[pick,source,dif_neg hi,dif_neg hj] using ee ⟨i.val-6,by omega⟩ ⟨j.val-6,by omega⟩
theorem pull{V:Type*}(G:SimpleGraph V){n m:ℕ}{H:Fin n→ Fin n→ Bool}{B:Fin m→ Fin m→ Bool}
 {e:Fin n→ V}(be:fits G e H)(p:Fin m→ Fin n)(eq:∀i j,H (p i) (p j)=B i j):Occurs G B:=
 ⟨fun i=>e (p i),fun i j=>(be _ _).trans (by rw[eq])⟩
theorem independent{V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)
 (e:P→ V)(be:fits G e (raw 6 pattern))(v:V):contactInd (number G e v):=by
 classical
 intro i j ai aj
 cases h:raw 6 pattern i j with
 | false=>rfl
 | true=>exact False.elim (tri {e i,e j,v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(be i j).mpr h,(bit G e v i).mp ai,(bit G e v j).mp aj⟩))
def pairCS(a b:ℕ)(i:Fin 2):ℕ:=if i=0 then a else b
def pairEd(k:Bool)(i j:Fin 2):Bool:=if i=j then false else k
theorem actualPair{V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj](e:P→ V)(be:fits G e (raw 6 pattern))(u v:V):
 Occurs G (source (pairCS (number G e u) (number G e v)) (pairEd (decide (G.Adj u v)))):=by
 let r(i:Fin 2):V:=if i=0 then u else v
 refine ⟨pick e r,extend G e be r _ _ ?_ ?_⟩
 · intro i l;by_cases z:l=0
   · simpa only[r,pairCS,if_pos z] using (bit G e u i).symm
   · simpa only[r,pairCS,if_neg z] using (bit G e v i).symm
 · intro i j;fin_cases i <;> fin_cases j <;> simp [r,pairEd,G.adj_comm v u]
end ErdosSeedContact
end

-- ErdosSeedTable
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
abbrev I:=Fin 19
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def mask(i:I):ℕ:=(#[0,1,2,4,5,8,9,10,16,18,20,32,34,36,40,42,48,50,52]:Array ℕ)[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def tag(m:ℕ):I:=(#[0,1,2,0,3,4,0,0,5,6,7,0,0,0,0,0,8,0,9,0,10,0,0,0,0,0,0,0,0,0,0,0,11,0,12,0,13,0,0,0,14,0,15,0,0,0,0,0,16,0,17,0,18,0,0,0,0,0,0,0,0,0,0,0]:Array I)[m]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def code(i:I):Fin 11:=(#[0,1,7,8,2,9,3,4,7,7,5,10,9,8,9,9,8,6,8]:Array (Fin 11))[i.val]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def allow(i j:I)(b:Bool):Bool:=((#[91625968981,183250539861,159460120213,18272064869,109896635749,90197087573,181821658453,160413603477,19487877445,87658097285,92968167765,86979268905,17197781577,18590896393,86237532457,87046902345,21475910937,91625973337,87247070505]:Array ℕ)[i.val]?.getD 0).testBit (2*j.val+b.toNat)
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def roots(i:Fin 28):Array ℕ:=(#[#[128,192,160,80,40,84,42,7],#[192,160,96,144,72,6,21,11],#[192,160,96,144,104,22,21,11],#[160,80,224,208,42,21,14,13],#[128,32,192,144,72,66,52,13],#[64,192,160,144,40,20,3,14],#[192,160,144,224,100,26,25,15],#[128,192,160,144,72,68,50,15],#[192,160,72,36,224,26,21,19],#[192,160,72,20,168,82,37,19],#[128,64,160,48,200,76,50,21],#[128,192,160,80,168,84,42,23],#[128,4,2,192,160,80,40,25],#[128,80,40,196,162,84,42,25],#[192,160,80,224,164,26,13,27],#[128,192,96,80,40,148,14,35],#[128,192,80,48,12,200,38,35],#[192,144,136,68,34,208,41,39],#[128,64,32,144,72,196,50,41],#[128,64,40,20,200,196,50,49],#[128,192,96,48,200,140,22,51],#[128,192,40,20,200,196,50,51],#[128,32,144,80,12,66,168,69],#[128,160,144,96,68,10,152,71],#[128,64,160,144,40,20,130,77],#[128,64,160,144,40,84,162,77],#[128,80,72,36,34,152,134,97],#[6,253,251,6,6,6,6,6]]:Array (Array ℕ))[i.val]?.getD #[]
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def record(i j:I)(b:Bool):ℕ:=((#[#[0,20479660,0,61279928,0,16164534,0,24579748,0,61279929,0,32794276,0,62154425,0,62039722,0,41209526,0,60348083,0,61394602,0,61279685,0,471246288,0,472321487,0,473195983,0,473081300,0,474271184,0,471389653,0,472436180],#[0,52891576,0,15899,0,12498103,0,20947367,0,15899,0,28282023,0,15899,0,32683179,0,36630967,0,60348085,0,24703403,44503000,0,12496087,0,20931015,0,28265671,0,32681163,0,36628951,0,60347861,0,24701387,0],#[0,15116214,0,12369079,0,76709435,135853554,0,10960569,0,0,27120815,0,27235508,0,76709435,101101522,34978746,71744985,76709435,0,24671149,72816598,0,70990551,76709435,84507610,471131817,93053647,0,93283028,76709435,0,478729673,0,76709435,108276685,0],#[0,23531428,0,20832679,135855570,0,0,153402971,0,153402971,0,20947360,0,20947371,20178602,0,0,21993903,138665418,0,0,153402971,140038084,142143009,0,472049320,139188679,153402971,138371535,24589602,0,472278702,139418048,142143010,0,487087566,139418059,153402971],#[0,52891577,0,15899,10958777,0,0,153402971,0,15899,0,28167339,0,15899,27522219,0,0,21879220,21225140,0,0,153402971,0,24044849,18802129,0,0,153402971,0,24618278,61236902,0,0,24747310,24665550,0,0,153402971],#[0,31745956,0,28167335,0,27235503,0,20832672,0,28282027,0,230096507,0,230096507,0,230096507,29654706,0,203019722,0,27905706,0,206743492,208842369,210494144,208842370,204426447,32798082,203150535,230096507,203379915,230096507,0,473468584,0,495130062,0,473239214],#[0,53766073,0,15899,0,27120820,0,20832683,0,15899,0,230096507,0,15899,0,230096507,36992953,0,26859188,0,20574635,0,0,32411025,0,32740750,0,32869766,0,230096507,0,230096507,30313937,0,32708046,0,62197414,0],#[0,53651370,0,31636651,0,76709435,20162474,0,27507883,0,0,230096507,0,230096507,0,76709435,0,31668909,0,76709435,27475629,0,0,203287177,0,76709435,202763913,0,0,230096507,0,76709435,0,261174595,0,76709435,495101603,0],#[0,40161206,0,36501943,101101298,34993082,0,21879215,0,21993908,29652914,0,36994745,0,0,32715437,0,306790043,269811161,306790043,0,306790043,273965014,0,0,503487945,285985743,0,293829338,474386089,284568269,0,271219671,306790043,0,306790043,286215124,306790043],#[0,51959731,0,51959733,71742969,76709435,138649066,0,21209012,0,203003370,0,26843060,0,0,76709435,269809145,306790043,0,76709435,0,306790043,0,0,101373905,76709435,286359145,0,96566857,0,0,76709435,277520337,306790043,0,76709435,0,306790043],#[0,53006250,0,23656875,0,23624621,0,153402971,0,153402971,27889578,0,20560299,0,20479661,0,0,306790043,0,306790043,0,153402971,0,139324201,0,197162339,0,153402971,138931753,0,487116451,0,0,306790043,0,306790043,0,153402971],#[0,52891109,44502776,0,72816374,0,140037860,141094689,0,24962353,206743268,207794049,0,33328529,0,203401865,273964790,0,0,0,0,139438889,0,383483579,344397776,383483579,352899023,383483579,360884175,383483579,0,383483579,369385424,383483579,0,383483579,0,383483579],#[0,404137456,12365047,0,70988535,76709435,0,404940712,18671089,0,210477792,207794050,0,31708558,0,76709435,0,436379113,101373681,76709435,0,188775779,344397552,383483579,0,76709435,353443561,383483579,215037762,383483579,97642062,76709435,348182472,383483579,0,76709435,312622691,383483579],#[0,405212655,20799975,0,84505594,404023209,139172327,153402971,0,153402971,204295407,31751554,0,31837574,202747785,0,285969391,0,286357353,0,0,153402971,352898799,383483579,353443785,383483579,0,153402971,0,383483579,0,383483579,173047394,383483579,0,383483579,173133414,153402971],#[0,406087151,28134631,0,93037295,0,138240495,23543074,0,23586086,203134183,230096507,0,230096507,0,230096507,293827322,407277481,96565065,0,138915625,0,360883951,383483579,215039554,383483579,0,383483579,0,230096507,215082566,230096507,364926921,383483579,0,383483579,0,383483579],#[0,405972468,31632619,0,93151988,76709435,0,405170094,52848550,0,203248875,230096507,0,230096507,0,76709435,283519725,0,0,76709435,420007843,0,0,383483579,97625934,76709435,0,383483579,215066438,230096507,0,76709435,112736067,383483579,0,76709435,0,383483579],#[0,407162352,36497911,0,0,411620841,139287008,141094690,0,23715118,0,406359976,30182897,0,0,252788035,271217655,306790043,277520113,306790043,0,306790043,369385200,383483579,370188232,383483579,173045602,383483579,364926697,383483579,112737859,383483579,0,306790043,0,306790043,290573934,306790043],#[0,404280821,51959285,0,0,76709435,0,419978734,23617006,0,0,428021230,31659502,0,0,76709435,0,306790043,0,76709435,0,306790043,0,383483579,0,76709435,0,383483579,0,383483579,0,76709435,0,306790043,0,76709435,0,306790043],#[0,405327348,23652843,0,107228141,0,139287019,153402971,0,153402971,0,406130606,53809062,0,427992995,0,286084084,306790043,0,306790043,0,153402971,0,383483579,312620899,383483579,173117286,153402971,0,383483579,0,383483579,290557806,306790043,0,306790043,0,153402971]]:Array (Array ℕ))[i.val]?.getD #[])[2*j.val+b.toNat]?.getD 0
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def which(k:ℕ):Fin 28:=⟨(k%32)%28,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def pm(k:ℕ)(v:Fin 8):Fin 8:=⟨(k >>> (5+3*v.val))%8,Nat.mod_lt _ (by decide)⟩
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def Valid(i j:I)(b:Bool):Prop:=allow i j b=false → ∀r s:Fin 8,
 source (pairCS (mask i) (mask j)) (pairEd b) (pm (record i j b) r) (pm (record i j b) s)=
 raw 8 (roots (which (record i j b))) r s
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
instance(i j:I)(b:Bool):Decidable (Valid i j b):=by unfold Valid;infer_instance
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem cover:∀v:Fin 64,contactInd v.val → mask (tag v.val)=v.val:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem codes:∀i j:I,∀b:Bool,allow i j b=true → code i=code j → i=j:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem noLoops:∀i:I,allow i i true=false:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem nonzero:∀i j:I,allow i j true=true → 0<(code i).val ∧ 0<(code j).val:=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem only:∀i j:I,allow i j true=true → allow i j false=true → (mask i=18 ∧ mask j=32) ∨ (mask i=32 ∧ mask j=18):=by decide +kernel
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
def PairRoot{V:Type*}(G:SimpleGraph V):Prop:=∃i:Fin 27,Occurs G (raw 8 (roots ⟨i.val,by omega⟩))
end ErdosSeedFrontier
end

-- ErdosSpectralForm
section
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem qeval (A:Matrix V V ℝ)(x:V→ℝ):A.toQuadraticForm' x=x ⬝ᵥ A *ᵥ x:=by
 rw[Matrix.toQuadraticForm',LinearMap.BilinMap.toQuadraticMap_apply,Matrix.toLinearMap₂'_apply']
theorem negative_eigenvalue_count (A:Matrix V V ℝ)(h:A.IsHermitian):
 sigNeg A.toQuadraticForm'={i|h.eigenvalues i<0}.ncard:=by
 let U:Matrix V V ℝ:=h.eigenvectorUnitary
 have starU:star U=U.transpose:=Matrix.conjTranspose_eq_transpose_of_trivial U
 have inv1:Uᵀ*U=1:=by rw[←starU];exact Unitary.coe_star_mul_self h.eigenvectorUnitary
 have inv2:U*Uᵀ=1:=by rw[←starU];exact Unitary.coe_mul_star_self h.eigenvectorUnitary
 let isom:(V→ℝ)≃ₗ[ℝ](V→ℝ):=LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
   (by rw[←Matrix.mulVecLin_mul,inv2];simp) (by rw[←Matrix.mulVecLin_mul,inv1];simp)
 have diag:Uᵀ*A*U=diagonal h.eigenvalues:=by
   have e:=h.conjStarAlgAut_star_eigenvectorUnitary
   rw[Unitary.conjStarAlgAut_star_apply]at e
   simpa only[←starU,RCLike.ofReal_real_eq_id,Function.id_comp] using e
 let w:=weightedSumSquares ℝ h.eigenvalues
 have ident:w.IsometryEquiv A.toQuadraticForm':=
  {toLinearEquiv:=isom
   map_app':=by
    intro x
    change A.toQuadraticForm' (U*ᵥ x)=w x
    rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec U x (A*ᵥ (U*ᵥ x)),mulVec_mulVec,mulVec_mulVec,diag]
    unfold w;rw[weightedSumSquares_apply];unfold dotProduct
    apply sum_congr rfl;intro i _
    simp only[Matrix.mulVec_diagonal,smul_eq_mul];ring}
 exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨ident.symm⟩
end ErdosSparseInertia
end

-- ErdosSpectralWitness
section
namespace ErdosSparseInertia
open Finset Matrix QuadraticMap
variable {V:Type*} [Fintype V] [DecidableEq V]
theorem countWitness {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)
 (L:(Fin k→ℝ)→ₗ[ℝ](V→ℝ))(hn:∀x:Fin k→ℝ,x≠0→ A.toQuadraticForm' (L x)<0):
 k≤{i|h.eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have inj:Function.Injective L:=by
   intro x y he
   by_contra ne
   have n:=hn (x-y) (sub_ne_zero.mpr ne)
   rw[map_sub,he,sub_self,map_zero]at n
   exact lt_irrefl _ n
 let B:=LinearEquiv.ofInjective L inj
 have dim:Module.finrank ℝ (LinearMap.range L)=k:=by
   rw[←B.finrank_eq,Module.finrank_pi,Fintype.card_fin]
 have ok:((-A.toQuadraticForm').restrict (LinearMap.range L)).PosDef:=by
  intro x hx;obtain ⟨z,hz⟩:=x.2
  have nz:z≠0:=by
   intro e;rw[e,map_zero]at hz;exact hx (Subtype.ext hz.symm)
  change 0< -A.toQuadraticForm' x.val
  rw[←hz];exact neg_pos.mpr (hn z nz)
 rw[←dim];exact le_sigNeg_of_negDef A.toQuadraticForm' ok
theorem formCongr {k:Type*}[Fintype k][DecidableEq k](A:Matrix V V ℝ)(B:Matrix V k ℝ)(x:k→ℝ):
 A.toQuadraticForm' (B *ᵥ x)=x ⬝ᵥ (Bᵀ*A*B) *ᵥ x:=by
 rw[qeval,dotProduct_comm,←dotProduct_transpose_mulVec B x (A*ᵥ (B*ᵥ x)),mulVec_mulVec,mulVec_mulVec]
theorem countMatrix {k:ℕ}(A:Matrix V V ℝ)(h:A.IsHermitian)(B:Matrix V (Fin k) ℝ)
 (hn:∀x:Fin k→ℝ,x≠0→ x ⬝ᵥ (Bᵀ*A*B) *ᵥ x<0):k≤{i|h.eigenvalues i<0}.ncard:=by
 apply countWitness A h B.mulVecLin
 intro x hx;simpa only[Matrix.mulVecLin_apply,formCongr] using hn x hx
end ErdosSparseInertia
end

-- ErdosP10
section
namespace ErdosSparseInertia
open Finset Matrix
def pathZ(i j:Fin 10):ℤ:=if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0
def witnessZ(i:Fin 10)(k:Fin 5):ℤ:=if i.val%2=0 then (if i.val/2=k.val then 1 else 0)
 else if k.val ≤ i.val/2 then (if (i.val/2-k.val)%2=0 then -1 else 1) else 0
def P:Matrix (Fin 10) (Fin 10) ℤ:=pathZ
def W:Matrix (Fin 10) (Fin 5) ℤ:=witnessZ
theorem finiteCertificate:W.transpose*P*W=diagonal (fun _:Fin 5=>(-2:ℤ)):=by decide +kernel
def realMat {n m:Type*}(A:Matrix n m ℤ):Matrix n m ℝ:=fun i j=>(A i j:ℝ)
theorem realMul {m n o:Type*}[Fintype n](X:Matrix m n ℤ)(Y:Matrix n o ℤ):realMat (X*Y)=realMat X*realMat Y:=by
 ext i j;simp [realMat,Matrix.mul_apply,Int.cast_sum,Int.cast_mul]
theorem realCert:(realMat W).transpose*realMat P*realMat W=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
 have h:=congrArg realMat finiteCertificate
 rw[realMul,realMul]at h
 change (realMat W).transpose*realMat P*realMat W=realMat (diagonal (fun _:Fin 5=>(-2:ℤ))) at h
 refine h.trans ?_
 ext i j;by_cases eq:i=j <;> simp [realMat,Matrix.diagonal,eq]
variable {V:Type*} [Fintype V] [DecidableEq V]
def columns{n:ℕ}(e:Fin n→ V):Matrix V (Fin n) ℝ:=fun v i=>if v=e i then 1 else 0
theorem principal{n:ℕ}(e:Fin n→ V)(A:Matrix V V ℝ):
 (columns e).transpose*A*columns e=A.submatrix e e:=by
 ext i j;simp [Matrix.mul_apply,columns,Matrix.transpose_apply,mul_ite,ite_mul]
theorem neg2(x:Fin 5→ℝ)(hx:x≠0):x ⬝ᵥ (diagonal (fun _:Fin 5=>(-2:ℝ))) *ᵥ x<0:=by
 have ne:∃i,x i≠0:=by by_contra! h;exact hx (funext h)
 obtain ⟨i,hi⟩:=ne
 have gt:0<∑j,x j^2:=sum_pos' (fun j _=>sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
 have eq:x ⬝ᵥ diagonal (fun _:Fin 5=>(-2:ℝ)) *ᵥ x=(-2)*∑j,x j^2:=by
  unfold dotProduct;rw[mul_sum];apply sum_congr rfl;intro j _
  rw[mulVec_diagonal];ring
 rw[eq];linarith
theorem path10_count(A:Matrix V V ℝ)(h:A.IsHermitian)(e:Fin 10→ V)(ind:A.submatrix e e=realMat P):
 5≤{i|h.eigenvalues i<0}.ncard:=by
 let J:=columns e
 let B:=realMat W
 apply countMatrix A h (J*B)
 intro x hx
 have pc:Jᵀ*A*J=realMat P:=(principal e A).trans ind
 have cert:(J*B)ᵀ*A*(J*B)=diagonal (fun _:Fin 5=>(-2:ℝ)):=by
  have e:=congrArg (fun M=>Bᵀ*M*B) pc
  have t:(J*B)ᵀ*A*(J*B)=Bᵀ*realMat P*B:=by simpa only[Matrix.transpose_mul,Matrix.mul_assoc] using e
  exact t.trans realCert
 rw[cert];exact neg2 x hx
end ErdosSparseInertia
end

-- ErdosContactClasses
section
namespace ErdosSparseInertia
open Matrix SimpleGraph
variable {a:Type*} [Fintype a][DecidableEq a]
variable {n k:ℕ} (G:SimpleGraph a)[DecidableRel G.Adj](e:Fin n→ a)
def baseMatrix:Matrix (Fin n) (Fin n) ℝ:=(columns e)ᵀ*(G.adjMatrix ℝ)*columns e
end ErdosSparseInertia
end

-- ErdosSaturatedGram
section
namespace ErdosSaturatedGram
open Finset Matrix SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosFiniteObstruction
structure Cert(n:ℕ)(a:Array ℕ) where
 D : Matrix (Fin n) (Fin n) ℤ
 den : ℤ
 pd : 0<den
 symm : Dᵀ=D
 inv : mat n a*D=den • (1:Matrix (Fin n) (Fin n) ℤ)
 W : Matrix (Fin n) (Fin 4) ℤ
 d : Fin 4→ℤ
 positive : ∀j,0<d j
 gram : Wᵀ*mat n a*W=diagonal (fun j=> -d j)
variable {n:ℕ}{a:Array ℕ}
theorem negative(t:Cert n a)(x:Fin 4→ℝ)(nz:x≠0):
 x ⬝ᵥ ((realMat t.W)ᵀ*realMat (mat n a)*realMat t.W) *ᵥ x<0:=by
 have cmp:=congrArg realMat t.gram
 rw[realMul,realMul]at cmp
 have hr:(realMat t.W)ᵀ*realMat (mat n a)*realMat t.W=diagonal (fun i=> -(t.d i:ℝ)):=by
  refine cmp.trans ?_
  ext i j;by_cases eq:i=j <;> simp[realMat,diagonal,eq]
 rw[hr]
 obtain ⟨i,hi⟩:(∃i,x i≠0):=by by_contra! h;exact nz (funext h)
 have p(j):0<(t.d j:ℝ):=by exact_mod_cast t.positive j
 have gt:0<∑j,(t.d j:ℝ)*x j^2:=sum_pos' (fun j _=>mul_nonneg (p j).le (sq_nonneg _)) ⟨i,mem_univ _,mul_pos (p i) (sq_pos_of_ne_zero hi)⟩
 have id:x ⬝ᵥ (diagonal (fun i=> -(t.d i:ℝ))) *ᵥ x= -(∑j,(t.d j:ℝ)*x j^2):=by
  unfold dotProduct;rw[←sum_neg_distrib];apply sum_congr rfl;intro j _;rw[mulVec_diagonal];ring
 rw[id];exact neg_neg_of_pos gt
variable {V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
theorem principalEq(e:Fin n→ V)(be:fits G e (raw n a)):
 baseMatrix G e=realMat (mat n a):=by
 unfold baseMatrix;rw[principal];ext i j;simp only[submatrix_apply,adjMatrix_apply,be i j,raw,realMat,mat]
 by_cases z:cell a i.val j.val=true <;> simp[z]
end ErdosSaturatedGram
end

-- ErdosThreeBases
section
namespace ErdosThreeBases
open Matrix Finset ErdosSparseInertia ErdosSeedContact ErdosSeedFrontier ErdosFiniteObstruction ErdosSaturatedGram
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def root(t:Fin 27):Array ℕ:=roots ⟨t.val,by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def ws(k:Fin 27):Matrix (Fin 8) (Fin 4) ℤ:=ar 8 4 ((#[#[#[1,0,-1,-1],#[0,0,0,2],#[0,0,1,-1],#[0,1,1,0],#[0,-1,0,1],#[0,0,-1,-1],#[0,0,0,-2],#[-1,0,0,0]],#[#[1,0,1,-4],#[0,1,0,-6],#[0,0,0,5],#[0,0,1,0],#[0,0,-1,-2],#[0,-1,0,-2],#[-1,0,0,-2],#[0,0,0,1]],#[#[1,0,1,-5],#[0,1,1,-5],#[0,0,0,6],#[0,0,1,1],#[0,0,-1,-2],#[0,-1,0,-2],#[-1,0,0,-2],#[0,0,0,1]],#[#[1,0,4,-3],#[0,1,1,-5],#[0,0,-3,2],#[0,0,1,2],#[0,0,-1,0],#[-1,0,0,1],#[0,-1,0,-1],#[0,0,0,-2]],#[#[1,0,-1,-2],#[0,1,0,1],#[0,0,0,1],#[0,0,1,1],#[0,0,-1,0],#[0,-1,0,0],#[0,0,0,-1],#[-1,0,0,0]],#[#[1,0,0,6],#[0,0,0,-5],#[0,1,1,2],#[0,0,1,3],#[0,0,-1,-1],#[0,-1,0,-1],#[-1,0,0,1],#[0,0,0,2]],#[#[1,0,1,-11],#[0,1,1,-11],#[0,0,1,3],#[0,0,0,13],#[0,0,-1,-3],#[0,-1,0,-3],#[-1,0,0,-3],#[0,0,0,2]],#[#[1,0,-2,-3],#[0,0,1,2],#[0,0,1,0],#[0,0,0,1],#[0,1,0,-1],#[0,0,-1,0],#[0,-1,0,0],#[-1,0,0,0]],#[#[1,0,-1,-3],#[0,1,1,-3],#[0,0,1,2],#[0,0,-1,2],#[0,0,0,0],#[0,-1,0,-3],#[-1,0,0,-3],#[0,0,0,2]],#[#[1,0,0,10],#[0,0,1,-20],#[0,0,-1,-12],#[0,1,0,-1],#[0,-1,0,13],#[0,0,0,2],#[-1,0,0,0],#[0,0,-1,0]],#[#[1,0,0,3],#[0,1,1,1],#[0,0,0,-2],#[0,0,1,1],#[0,0,0,-1],#[0,0,-1,0],#[0,-1,0,0],#[-1,0,0,0]],#[#[1,0,-2,2],#[0,0,1,-2],#[0,0,1,1],#[0,1,0,1],#[0,0,0,-1],#[0,0,-1,0],#[0,-1,0,0],#[-1,0,0,0]],#[#[1,0,0,-3],#[0,1,0,0],#[0,-1,0,0],#[0,0,0,2],#[0,0,0,1],#[0,0,1,-1],#[0,0,-1,0],#[-1,0,0,0]],#[#[1,0,0,6],#[0,1,1,-1],#[0,0,1,-1],#[0,0,0,-4],#[0,0,0,-2],#[0,0,-1,3],#[0,-1,0,0],#[-1,0,0,0]],#[#[1,0,-1,-5],#[0,1,1,-7],#[0,0,1,-1],#[0,0,0,5],#[0,0,-1,1],#[0,-1,0,-3],#[-1,0,0,-3],#[0,0,0,2]],#[#[1,0,1,4],#[0,0,-1,-3],#[0,1,0,1],#[0,0,1,1],#[0,0,-1,0],#[0,0,0,-1],#[0,-1,0,0],#[-1,0,0,0]],#[#[1,0,1,1],#[0,0,0,-4],#[0,1,-1,2],#[0,0,1,-1],#[0,-1,0,-1],#[0,0,-1,3],#[0,0,0,2],#[-1,0,0,0]],#[#[1,0,1,-6],#[0,1,0,-7],#[0,0,1,2],#[0,0,-1,-2],#[0,-1,0,-2],#[0,0,0,7],#[-1,0,0,-3],#[0,0,0,2]],#[#[1,0,1,-1],#[0,1,1,1],#[0,0,1,0],#[0,0,0,1],#[0,0,0,-1],#[0,0,-1,0],#[0,-1,0,0],#[-1,0,0,0]],#[#[1,0,0,-2],#[0,1,0,-2],#[0,0,1,-1],#[0,0,-1,-1],#[0,0,0,1],#[0,0,0,1],#[0,-1,0,0],#[-1,0,0,0]],#[#[1,0,0,6],#[0,0,1,-5],#[0,1,0,2],#[0,0,1,-1],#[0,0,-1,1],#[0,0,0,-2],#[0,-1,0,0],#[-1,0,0,0]],#[#[1,0,-1,0],#[0,0,1,-2],#[0,1,0,-1],#[0,-1,0,-1],#[0,0,0,1],#[0,0,0,1],#[0,0,-1,0],#[-1,0,0,0]],#[#[1,0,0,3],#[0,1,0,1],#[0,0,0,-2],#[0,0,1,1],#[0,0,-1,0],#[0,-1,0,0],#[0,0,0,-1],#[-1,0,0,0]],#[#[1,0,-1,2],#[0,0,0,-2],#[0,0,1,1],#[0,1,0,1],#[0,0,-1,0],#[0,-1,0,0],#[0,0,0,-1],#[-1,0,0,0]],#[#[1,0,1,-3],#[0,0,1,0],#[0,0,0,2],#[0,0,0,1],#[0,1,0,-1],#[0,-1,0,0],#[0,0,-1,0],#[-1,0,0,0]],#[#[1,0,0,-3],#[0,0,1,0],#[0,0,1,2],#[0,0,0,1],#[0,1,0,-1],#[0,-1,0,0],#[0,0,-1,0],#[-1,0,0,0]],#[#[1,0,0,-2],#[0,1,0,-1],#[0,0,1,-1],#[0,0,-1,-1],#[0,-1,0,-1],#[0,0,0,1],#[0,0,0,1],#[-1,0,0,0]]]:Array (Array (Array ℤ)))[k.val]?.getD #[])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
def ds(k:Fin 27):Fin 4→ℤ:=vals 4 ((#[#[2,2,2,4],#[2,2,2,12],#[2,2,2,14],#[2,2,4,4],#[2,2,2,2],#[2,2,2,6],#[2,2,2,30],#[2,2,2,2],#[2,2,2,4],#[2,2,2,30],#[2,2,2,2],#[2,2,2,2],#[2,2,2,2],#[2,2,2,6],#[2,2,2,14],#[2,2,2,2],#[2,2,2,4],#[2,2,2,18],#[2,2,2,2],#[2,2,2,2],#[2,2,2,6],#[2,2,2,2],#[2,2,2,2],#[2,2,2,2],#[2,2,2,2],#[2,2,2,2],#[2,2,2,4]]:Array (Array ℤ))[k.val]?.getD #[])
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem pos:∀t i,0<ds t i:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem gram:∀t,(ws t)ᵀ*mat 8 (root t)*ws t=diagonal (fun j=> -ds t j):=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem negative(t:Fin 27)(x:Fin 4→ℝ)(nz:x≠0):
 x ⬝ᵥ ((realMat (ws t))ᵀ*realMat (mat 8 (root t))*realMat (ws t)) *ᵥ x<0:=by
 have cmp:=congrArg realMat (gram t)
 rw[realMul,realMul]at cmp
 have hr:(realMat (ws t))ᵀ*realMat (mat 8 (root t))*realMat (ws t)=diagonal (fun i=> -(ds t i:ℝ)):=by
  refine cmp.trans ?_
  ext i j;by_cases eq:i=j <;> simp[realMat,diagonal,eq]
 rw[hr]
 obtain ⟨i,hi⟩:(∃i,x i≠0):=by by_contra! h;exact nz (funext h)
 have p(j):0<(ds t j:ℝ):=by exact_mod_cast pos t j
 have gt:0<∑j,(ds t j:ℝ)*x j^2:=sum_pos' (fun j _=>mul_nonneg (p j).le (sq_nonneg _)) ⟨i,mem_univ _,mul_pos (p i) (sq_pos_of_ne_zero hi)⟩
 have id:x ⬝ᵥ (diagonal (fun i=> -(ds t i:ℝ))) *ᵥ x= -(∑j,(ds t j:ℝ)*x j^2):=by
  unfold dotProduct;rw[←sum_neg_distrib];apply sum_congr rfl;intro j _;rw[mulVec_diagonal];ring
 rw[id];exact neg_neg_of_pos gt
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem exclude{V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3):¬PairRoot G:=by
 rintro ⟨t,e,ed⟩
 let Q:=G.adjMatrix ℝ
 let P:=columns e
 let W:=realMat (ws t)
 have hl:=countMatrix Q (G.isHermitian_adjMatrix ℝ) (P*W) (k:=4) (by
   intro x nz
   have eq:(P*W)ᵀ*Q*(P*W)=Wᵀ*baseMatrix G e*W:=by unfold baseMatrix;dsimp [P,Q];simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   rw[eq];rw[principalEq G e (show fits G e (raw 8 (root t)) from ed)]
   exact negative t x nz)
 omega
end ErdosThreeBases
end

-- ErdosSeedTableR0
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row0:∀j:I,∀b:Bool,Valid 0 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR1
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row1:∀j:I,∀b:Bool,Valid 1 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR2
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row2:∀j:I,∀b:Bool,Valid 2 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR3
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row3:∀j:I,∀b:Bool,Valid 3 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR4
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row4:∀j:I,∀b:Bool,Valid 4 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR5
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row5:∀j:I,∀b:Bool,Valid 5 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR6
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row6:∀j:I,∀b:Bool,Valid 6 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR7
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row7:∀j:I,∀b:Bool,Valid 7 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR8
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row8:∀j:I,∀b:Bool,Valid 8 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR9
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row9:∀j:I,∀b:Bool,Valid 9 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR10
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row10:∀j:I,∀b:Bool,Valid 10 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR11
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row11:∀j:I,∀b:Bool,Valid 11 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR12
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row12:∀j:I,∀b:Bool,Valid 12 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR13
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row13:∀j:I,∀b:Bool,Valid 13 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR14
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row14:∀j:I,∀b:Bool,Valid 14 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR15
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row15:∀j:I,∀b:Bool,Valid 15 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR16
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row16:∀j:I,∀b:Bool,Valid 16 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR17
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row17:∀j:I,∀b:Bool,Valid 17 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedTableR18
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem row18:∀j:I,∀b:Bool,Valid 18 j b:=by decide +kernel
end ErdosSeedFrontier
end

-- ErdosSeedAllRows
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 60000000 in
set_option maxRecDepth 30000 in
theorem every(i j:I)(b:Bool):Valid i j b:=by
 fin_cases i
 · exact row0 j b
 · exact row1 j b
 · exact row2 j b
 · exact row3 j b
 · exact row4 j b
 · exact row5 j b
 · exact row6 j b
 · exact row7 j b
 · exact row8 j b
 · exact row9 j b
 · exact row10 j b
 · exact row11 j b
 · exact row12 j b
 · exact row13 j b
 · exact row14 j b
 · exact row15 j b
 · exact row16 j b
 · exact row17 j b
 · exact row18 j b
end ErdosSeedFrontier
end

-- ErdosSeedUpgrade
section
namespace ErdosSeedFrontier
open ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction ErdosShortestOdd SimpleGraph
variable {V:Type*}
theorem notPadded (G:SimpleGraph V)(tri:G.CliqueFree 3){t:Fin 28}(np:¬PairRoot G):¬Occurs G (raw 8 (roots t)):=by
 classical
 rintro ⟨e,ed⟩
 by_cases h:t.val<27
 · exact np ⟨⟨t.val,h⟩,e,ed⟩
 · obtain rfl:t=27:=Fin.ext (by omega)
   exact tri {e 0,e 1,e 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(ed 0 1).mpr (by decide +kernel),(ed 0 2).mpr (by decide +kernel),(ed 1 2).mpr (by decide +kernel)⟩)
def label(G:SimpleGraph V)[DecidableRel G.Adj](e:P→ V)(u:V):I:=tag (number G e u)
theorem realizeLabel(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(e:P→ V)(be:fits G e (raw 6 pattern))(u:V):
 mask (label G e u)=number G e u:=by
 have hb:number G e u<64:=by
  change encode (n:=6) (fun t=>decide (G.Adj (e t) u))<2^6
  exact bound _
 exact cover ⟨number G e u,hb⟩ (independent G tri e be u)
theorem possible(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(e:P→ V)(be:fits G e (raw 6 pattern))(np:¬PairRoot G)(u v:V):
 allow (label G e u) (label G e v) (decide (G.Adj u v))=true:=by
 cases h:allow (label G e u) (label G e v) (decide (G.Adj u v)) with
 | true=>rfl
 | false=>
   obtain ⟨p,ph⟩:=actualPair G e be u v
   have r:=every (label G e u) (label G e v) (decide (G.Adj u v)) h
   simp only[realizeLabel G tri e be]at r
   exact False.elim (notPadded G tri np (pull G ph _ r))
end ErdosSeedFrontier
end

-- ErdosFiniteTemplateExtension
section
namespace ErdosFiniteTemplateExtension
open ErdosOddContacts
abbrev Rel(n:ℕ):=Fin n→ Fin n→ Bool
def Simple{n:ℕ}(a:Rel n):Prop:=(∀i,a i i=false) ∧ (∀i j,a i j=a j i)
end ErdosFiniteTemplateExtension
end

-- ErdosAndTemplate
section
namespace ErdosAndTemplate
open ErdosFiniteTemplateExtension
def Arc(d:ℕ)(i j:Fin (3*d-1)):Prop:=d≤(j.val+(3*d-1)-i.val)%(3*d-1) ∧ (j.val+(3*d-1)-i.val)%(3*d-1)<2*d
instance(d:ℕ)(i j:Fin (3*d-1)):Decidable (Arc d i j):=by unfold Arc;infer_instance
def Maps{n:ℕ}(d:ℕ)(a:Rel n):Prop:=∃f:Fin n→ Fin (3*d-1),∀i j,a i j=true → Arc d (f i) (f j)
end ErdosAndTemplate
end

-- ErdosThreeAtlas
section
namespace ErdosThreeAtlas
open ErdosSeedFrontier ErdosSeedContact ErdosPentagonSeed ErdosOddContacts ErdosFiniteObstruction SimpleGraph
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
abbrev K:=Fin 24
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def bs(k:Fin 8):I:=(#[9,15,7,17,18,1,6,4]:Array I)[k.val]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def panel(k:K):ℕ:=(#[132351,132603,132859,136667,157395,165339,165595,167379,167635,173523,173779,197879,298707,394487,394995,396503,397011,410839,411347,429267,429651,429715,429763,429777]:Array ℕ)[k.val]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def tagA(k:K):Bool:=(#[false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false]:Array Bool)[k.val]?.getD false
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def paint(k:K)(i:I):ℕ:=((#[#[0,0,5,0,0,2,2,5,0,0,1,0,0,0,0,0,0,6,0],#[0,0,0,2,2,0,0,1,5,0,5,0,0,0,0,0,0,6,0],#[0,5,0,5,5,6,6,1,0,0,2,0,0,0,0,0,0,0,0],#[0,0,0,0,0,0,1,6,2,0,2,0,5,0,0,0,0,5,0],#[0,1,0,0,6,0,8,3,0,0,4,0,0,5,7,0,0,2,0],#[0,5,0,5,5,0,2,0,6,0,6,0,0,0,0,0,0,1,0],#[0,0,0,0,0,0,1,6,0,5,2,0,0,0,0,6,0,5,0],#[0,5,0,0,5,0,2,0,6,0,6,0,0,0,0,0,0,1,0],#[0,1,0,0,0,0,3,7,0,6,4,2,0,0,0,7,0,5,0],#[0,5,0,0,6,0,4,2,7,0,8,0,0,1,0,0,0,3,0],#[0,1,0,0,0,0,3,8,0,6,4,0,0,2,0,7,0,5,0],#[0,0,5,0,0,1,1,6,0,0,2,0,0,0,0,0,5,5,0],#[0,1,0,0,6,0,4,0,0,3,8,5,0,0,0,2,0,0,7],#[0,6,5,0,1,5,6,5,0,0,0,0,0,0,0,0,0,2,0],#[0,0,0,0,1,0,0,2,0,5,6,0,0,0,0,0,0,5,6],#[0,5,6,0,2,0,5,6,0,0,0,0,0,0,0,0,0,1,0],#[0,1,0,0,3,0,0,4,0,6,7,2,0,0,0,0,0,5,7],#[0,5,6,0,2,0,7,8,0,0,4,0,0,0,3,0,0,1,0],#[0,1,0,0,3,0,0,4,0,6,8,0,0,0,2,0,0,5,7],#[0,0,0,0,7,0,1,2,0,0,6,3,0,0,0,3,0,4,5],#[0,1,0,0,0,0,4,0,0,8,3,2,0,0,0,5,0,7,7],#[0,0,0,0,1,0,0,2,0,2,1,6,0,0,0,5,0,5,6],#[0,0,0,0,0,0,1,1,0,2,2,6,0,0,0,6,0,5,5],#[0,0,0,0,0,0,1,6,0,5,2,0,0,0,0,6,0,5,2]]:Array (Array ℕ))[k.val]?.getD #[])[i.val]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def ca(k:K)(i:I):Fin (3*3-1):=⟨paint k i%8,by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def cb(k:K)(i:I):Fin 9:=⟨paint k i%9,by omega⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def compat(i j:I):Bool:=allow i j false || allow i j true
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem rigid:∀i j:Fin 8,∀b:Bool,allow (bs i) (bs j) b=true → (b=true ↔ raw 8 (roots 6) i j=true):=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def together(a:I→ Prop):Prop:=∀i j:I,a i→ a j→ compat i j=true
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def supports(a:I→ Prop)(s:ℕ):Prop:=∀i:I,a i→ s.testBit i.val=true
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def covered(a:I→ Prop):Prop:=∃k:K,supports a (panel k)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def Goal(s:ℕ):Prop:=∀a:I→ Prop,together a→ supports a s→ covered a
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem finish{s:ℕ}(k:K)(sub:∀i:I,s.testBit i.val=true → (panel k).testBit i.val=true):Goal s:=
 fun _ _ sup=>⟨k,fun i hi=>sub i (sup i hi)⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem fork{s l r:ℕ}(i:I)(miss:∀j:I,s.testBit j.val=true → j≠i → l.testBit j.val=true)
 (hit:∀j:I,s.testBit j.val=true → compat i j=true → r.testBit j.val=true)
 (gl:Goal l)(gr:Goal r):Goal s:=by
 intro a tog sup;by_cases h:a i
 · exact gr a tog (fun j hj=>hit j (sup j hj) (tog i j h hj))
 · exact gl a tog (fun j hj=>miss j (sup j hj) (fun eq=>h (eq ▸ hj)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429267:Goal 429267:=finish 19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g167379:Goal 167379:=finish 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429523:Goal 429523:=fork 8 (by decide +kernel) (by decide +kernel) g429267 g167379
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394483:Goal 394483:=finish 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132595:Goal 132595:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394739:Goal 394739:=fork 8 (by decide +kernel) (by decide +kernel) g394483 g132595
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429555:Goal 429555:=fork 5 (by decide +kernel) (by decide +kernel) g429523 g394739
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165339:Goal 165339:=finish 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132603:Goal 132603:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165371:Goal 165371:=fork 5 (by decide +kernel) (by decide +kernel) g165339 g132603
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429563:Goal 429563:=fork 3 (by decide +kernel) (by decide +kernel) g429555 g165371
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396503:Goal 396503:=finish 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394487:Goal 394487:=finish 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396535:Goal 396535:=fork 5 (by decide +kernel) (by decide +kernel) g396503 g394487
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132351:Goal 132351:=finish 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396543:Goal 396543:=fork 3 (by decide +kernel) (by decide +kernel) g396535 g132351
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429567:Goal 429567:=fork 2 (by decide +kernel) (by decide +kernel) g429563 g396543
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g410839:Goal 410839:=finish 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g445951:Goal 445951:=fork 14 (by decide +kernel) (by decide +kernel) g429567 g410839
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173523:Goal 173523:=finish 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g156883:Goal 156883:=finish 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g189907:Goal 189907:=fork 14 (by decide +kernel) (by decide +kernel) g173523 g156883
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g454143:Goal 454143:=fork 13 (by decide +kernel) (by decide +kernel) g445951 g189907
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g197879:Goal 197879:=finish 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g519679:Goal 519679:=fork 16 (by decide +kernel) (by decide +kernel) g454143 g197879
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g136667:Goal 136667:=finish 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g523775:Goal 523775:=fork 12 (by decide +kernel) (by decide +kernel) g519679 g136667
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411347:Goal 411347:=finish 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g397011:Goal 397011:=finish 16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g413395:Goal 413395:=fork 11 (by decide +kernel) (by decide +kernel) g411347 g397011
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g412887:Goal 412887:=fork 11 (by decide +kernel) (by decide +kernel) g410839 g396503
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g413399:Goal 413399:=fork 2 (by decide +kernel) (by decide +kernel) g413395 g412887
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394995:Goal 394995:=finish 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394999:Goal 394999:=fork 2 (by decide +kernel) (by decide +kernel) g394995 g394487
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g413431:Goal 413431:=fork 5 (by decide +kernel) (by decide +kernel) g413399 g394999
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132859:Goal 132859:=finish 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132863:Goal 132863:=fork 2 (by decide +kernel) (by decide +kernel) g132859 g132351
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g413439:Goal 413439:=fork 3 (by decide +kernel) (by decide +kernel) g413431 g132863
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g134611:Goal 134611:=finish 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g134651:Goal 134651:=fork 11 (by decide +kernel) (by decide +kernel) g132603 g134611
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g413695:Goal 413695:=fork 8 (by decide +kernel) (by decide +kernel) g413439 g134651
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g157395:Goal 157395:=finish 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g140755:Goal 140755:=finish 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g157651:Goal 157651:=fork 8 (by decide +kernel) (by decide +kernel) g157395 g140755
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g421887:Goal 421887:=fork 13 (by decide +kernel) (by decide +kernel) g413695 g157651
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g487423:Goal 487423:=fork 16 (by decide +kernel) (by decide +kernel) g421887 g197879
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g491519:Goal 491519:=fork 12 (by decide +kernel) (by decide +kernel) g487423 g136667
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429651:Goal 429651:=finish 20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g167251:Goal 167251:=finish 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429907:Goal 429907:=fork 8 (by decide +kernel) (by decide +kernel) g429651 g167251
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394867:Goal 394867:=finish 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132467:Goal 132467:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g395123:Goal 395123:=fork 8 (by decide +kernel) (by decide +kernel) g394867 g132467
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429939:Goal 429939:=fork 5 (by decide +kernel) (by decide +kernel) g429907 g395123
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165467:Goal 165467:=finish 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165211:Goal 165211:=finish 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165723:Goal 165723:=fork 8 (by decide +kernel) (by decide +kernel) g165467 g165211
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132731:Goal 132731:=finish 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132475:Goal 132475:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132987:Goal 132987:=fork 8 (by decide +kernel) (by decide +kernel) g132731 g132475
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165755:Goal 165755:=fork 5 (by decide +kernel) (by decide +kernel) g165723 g132987
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429947:Goal 429947:=fork 3 (by decide +kernel) (by decide +kernel) g429939 g165755
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396375:Goal 396375:=finish 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394359:Goal 394359:=finish 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396407:Goal 396407:=fork 5 (by decide +kernel) (by decide +kernel) g396375 g394359
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132223:Goal 132223:=finish 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396415:Goal 396415:=fork 3 (by decide +kernel) (by decide +kernel) g396407 g132223
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429951:Goal 429951:=fork 2 (by decide +kernel) (by decide +kernel) g429947 g396415
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411219:Goal 411219:=finish 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g410711:Goal 410711:=finish 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411223:Goal 411223:=fork 2 (by decide +kernel) (by decide +kernel) g411219 g410711
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g446335:Goal 446335:=fork 14 (by decide +kernel) (by decide +kernel) g429951 g411223
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173651:Goal 173651:=finish 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g157267:Goal 157267:=finish 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g190035:Goal 190035:=fork 14 (by decide +kernel) (by decide +kernel) g173651 g157267
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173395:Goal 173395:=finish 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g190291:Goal 190291:=fork 8 (by decide +kernel) (by decide +kernel) g190035 g173395
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g454527:Goal 454527:=fork 13 (by decide +kernel) (by decide +kernel) g446335 g190291
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g197751:Goal 197751:=finish 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g520063:Goal 520063:=fork 16 (by decide +kernel) (by decide +kernel) g454527 g197751
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g136539:Goal 136539:=finish 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g524159:Goal 524159:=fork 12 (by decide +kernel) (by decide +kernel) g520063 g136539
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g298707:Goal 298707:=finish 12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g36307:Goal 36307:=finish 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g298963:Goal 298963:=fork 8 (by decide +kernel) (by decide +kernel) g298707 g36307
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g263923:Goal 263923:=finish 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g1523:Goal 1523:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g264179:Goal 264179:=fork 8 (by decide +kernel) (by decide +kernel) g263923 g1523
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g298995:Goal 298995:=fork 5 (by decide +kernel) (by decide +kernel) g298963 g264179
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g34523:Goal 34523:=finish 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g34267:Goal 34267:=finish 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g34779:Goal 34779:=fork 8 (by decide +kernel) (by decide +kernel) g34523 g34267
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g1787:Goal 1787:=finish 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g1531:Goal 1531:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g2043:Goal 2043:=fork 8 (by decide +kernel) (by decide +kernel) g1787 g1531
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g34811:Goal 34811:=fork 5 (by decide +kernel) (by decide +kernel) g34779 g2043
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g299003:Goal 299003:=fork 3 (by decide +kernel) (by decide +kernel) g298995 g34811
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g265431:Goal 265431:=finish 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g263415:Goal 263415:=finish 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g265463:Goal 265463:=fork 5 (by decide +kernel) (by decide +kernel) g265431 g263415
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g1279:Goal 1279:=finish 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g265471:Goal 265471:=fork 3 (by decide +kernel) (by decide +kernel) g265463 g1279
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g299007:Goal 299007:=fork 2 (by decide +kernel) (by decide +kernel) g299003 g265471
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g280275:Goal 280275:=finish 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g279767:Goal 279767:=finish 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g280279:Goal 280279:=fork 2 (by decide +kernel) (by decide +kernel) g280275 g279767
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g315391:Goal 315391:=fork 14 (by decide +kernel) (by decide +kernel) g299007 g280279
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g42707:Goal 42707:=finish 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g26323:Goal 26323:=finish 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g59091:Goal 59091:=fork 14 (by decide +kernel) (by decide +kernel) g42707 g26323
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g42451:Goal 42451:=finish 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g59347:Goal 59347:=fork 8 (by decide +kernel) (by decide +kernel) g59091 g42451
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g323583:Goal 323583:=fork 13 (by decide +kernel) (by decide +kernel) g315391 g59347
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g66807:Goal 66807:=finish 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g389119:Goal 389119:=fork 16 (by decide +kernel) (by decide +kernel) g323583 g66807
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g5595:Goal 5595:=finish 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g393215:Goal 393215:=fork 12 (by decide +kernel) (by decide +kernel) g389119 g5595
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173779:Goal 173779:=finish 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g167635:Goal 167635:=finish 8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g175827:Goal 175827:=fork 11 (by decide +kernel) (by decide +kernel) g173779 g167635
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g175571:Goal 175571:=fork 11 (by decide +kernel) (by decide +kernel) g173523 g167379
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g176083:Goal 176083:=fork 8 (by decide +kernel) (by decide +kernel) g175827 g175571
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165595:Goal 165595:=finish 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165851:Goal 165851:=fork 8 (by decide +kernel) (by decide +kernel) g165595 g165339
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g176091:Goal 176091:=fork 3 (by decide +kernel) (by decide +kernel) g176083 g165851
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g133115:Goal 133115:=fork 8 (by decide +kernel) (by decide +kernel) g132859 g132603
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g176123:Goal 176123:=fork 5 (by decide +kernel) (by decide +kernel) g176091 g133115
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g134359:Goal 134359:=finish 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g134399:Goal 134399:=fork 11 (by decide +kernel) (by decide +kernel) g132351 g134359
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g176127:Goal 176127:=fork 2 (by decide +kernel) (by decide +kernel) g176123 g134399
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g148695:Goal 148695:=finish 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g157399:Goal 157399:=fork 2 (by decide +kernel) (by decide +kernel) g157395 g148695
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g192511:Goal 192511:=fork 14 (by decide +kernel) (by decide +kernel) g176127 g157399
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g258047:Goal 258047:=fork 16 (by decide +kernel) (by decide +kernel) g192511 g197879
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g262143:Goal 262143:=fork 12 (by decide +kernel) (by decide +kernel) g258047 g136667
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429777:Goal 429777:=finish 23 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g167377:Goal 167377:=finish 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430033:Goal 430033:=fork 8 (by decide +kernel) (by decide +kernel) g429777 g167377
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394993:Goal 394993:=finish 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132593:Goal 132593:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g395249:Goal 395249:=fork 8 (by decide +kernel) (by decide +kernel) g394993 g132593
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430065:Goal 430065:=fork 5 (by decide +kernel) (by decide +kernel) g430033 g395249
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165593:Goal 165593:=finish 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165337:Goal 165337:=finish 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165849:Goal 165849:=fork 8 (by decide +kernel) (by decide +kernel) g165593 g165337
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132857:Goal 132857:=finish 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132601:Goal 132601:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g133113:Goal 133113:=fork 8 (by decide +kernel) (by decide +kernel) g132857 g132601
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165881:Goal 165881:=fork 5 (by decide +kernel) (by decide +kernel) g165849 g133113
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430073:Goal 430073:=fork 3 (by decide +kernel) (by decide +kernel) g430065 g165881
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396501:Goal 396501:=finish 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394485:Goal 394485:=finish 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396533:Goal 396533:=fork 5 (by decide +kernel) (by decide +kernel) g396501 g394485
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132349:Goal 132349:=finish 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396541:Goal 396541:=fork 3 (by decide +kernel) (by decide +kernel) g396533 g132349
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430077:Goal 430077:=fork 2 (by decide +kernel) (by decide +kernel) g430073 g396541
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411345:Goal 411345:=finish 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g410837:Goal 410837:=finish 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411349:Goal 411349:=fork 2 (by decide +kernel) (by decide +kernel) g411345 g410837
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g446461:Goal 446461:=fork 14 (by decide +kernel) (by decide +kernel) g430077 g411349
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173777:Goal 173777:=finish 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g157393:Goal 157393:=finish 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g190161:Goal 190161:=fork 14 (by decide +kernel) (by decide +kernel) g173777 g157393
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173521:Goal 173521:=finish 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g190417:Goal 190417:=fork 8 (by decide +kernel) (by decide +kernel) g190161 g173521
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g454653:Goal 454653:=fork 13 (by decide +kernel) (by decide +kernel) g446461 g190417
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g197877:Goal 197877:=finish 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g520189:Goal 520189:=fork 16 (by decide +kernel) (by decide +kernel) g454653 g197877
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g136665:Goal 136665:=finish 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g524285:Goal 524285:=fork 12 (by decide +kernel) (by decide +kernel) g520189 g136665
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429715:Goal 429715:=finish 21 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g167315:Goal 167315:=finish 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429971:Goal 429971:=fork 8 (by decide +kernel) (by decide +kernel) g429715 g167315
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394931:Goal 394931:=finish 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132531:Goal 132531:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g395187:Goal 395187:=fork 8 (by decide +kernel) (by decide +kernel) g394931 g132531
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430003:Goal 430003:=fork 5 (by decide +kernel) (by decide +kernel) g429971 g395187
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165531:Goal 165531:=finish 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165275:Goal 165275:=finish 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165787:Goal 165787:=fork 8 (by decide +kernel) (by decide +kernel) g165531 g165275
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132795:Goal 132795:=finish 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132539:Goal 132539:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g133051:Goal 133051:=fork 8 (by decide +kernel) (by decide +kernel) g132795 g132539
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165819:Goal 165819:=fork 5 (by decide +kernel) (by decide +kernel) g165787 g133051
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430011:Goal 430011:=fork 3 (by decide +kernel) (by decide +kernel) g430003 g165819
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396439:Goal 396439:=finish 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394423:Goal 394423:=finish 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396471:Goal 396471:=fork 5 (by decide +kernel) (by decide +kernel) g396439 g394423
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132287:Goal 132287:=finish 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396479:Goal 396479:=fork 3 (by decide +kernel) (by decide +kernel) g396471 g132287
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430015:Goal 430015:=fork 2 (by decide +kernel) (by decide +kernel) g430011 g396479
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411283:Goal 411283:=finish 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g410775:Goal 410775:=finish 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411287:Goal 411287:=fork 2 (by decide +kernel) (by decide +kernel) g411283 g410775
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g446399:Goal 446399:=fork 14 (by decide +kernel) (by decide +kernel) g430015 g411287
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173715:Goal 173715:=finish 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g157331:Goal 157331:=finish 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g190099:Goal 190099:=fork 14 (by decide +kernel) (by decide +kernel) g173715 g157331
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173459:Goal 173459:=finish 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g190355:Goal 190355:=fork 8 (by decide +kernel) (by decide +kernel) g190099 g173459
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g454591:Goal 454591:=fork 13 (by decide +kernel) (by decide +kernel) g446399 g190355
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g197815:Goal 197815:=finish 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g520127:Goal 520127:=fork 16 (by decide +kernel) (by decide +kernel) g454591 g197815
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g136603:Goal 136603:=finish 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g524223:Goal 524223:=fork 12 (by decide +kernel) (by decide +kernel) g520127 g136603
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g429763:Goal 429763:=finish 22 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g167363:Goal 167363:=finish 7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430019:Goal 430019:=fork 8 (by decide +kernel) (by decide +kernel) g429763 g167363
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394979:Goal 394979:=finish 14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132579:Goal 132579:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g395235:Goal 395235:=fork 8 (by decide +kernel) (by decide +kernel) g394979 g132579
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430051:Goal 430051:=fork 5 (by decide +kernel) (by decide +kernel) g430019 g395235
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165579:Goal 165579:=finish 6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165323:Goal 165323:=finish 5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165835:Goal 165835:=fork 8 (by decide +kernel) (by decide +kernel) g165579 g165323
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132843:Goal 132843:=finish 2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132587:Goal 132587:=finish 1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g133099:Goal 133099:=fork 8 (by decide +kernel) (by decide +kernel) g132843 g132587
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g165867:Goal 165867:=fork 5 (by decide +kernel) (by decide +kernel) g165835 g133099
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430059:Goal 430059:=fork 3 (by decide +kernel) (by decide +kernel) g430051 g165867
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396487:Goal 396487:=finish 15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g394471:Goal 394471:=finish 13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396519:Goal 396519:=fork 5 (by decide +kernel) (by decide +kernel) g396487 g394471
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g132335:Goal 132335:=finish 0 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g396527:Goal 396527:=fork 3 (by decide +kernel) (by decide +kernel) g396519 g132335
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g430063:Goal 430063:=fork 2 (by decide +kernel) (by decide +kernel) g430059 g396527
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411331:Goal 411331:=finish 18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g410823:Goal 410823:=finish 17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g411335:Goal 411335:=fork 2 (by decide +kernel) (by decide +kernel) g411331 g410823
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g446447:Goal 446447:=fork 14 (by decide +kernel) (by decide +kernel) g430063 g411335
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173763:Goal 173763:=finish 10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g157379:Goal 157379:=finish 4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g190147:Goal 190147:=fork 14 (by decide +kernel) (by decide +kernel) g173763 g157379
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g173507:Goal 173507:=finish 9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g190403:Goal 190403:=fork 8 (by decide +kernel) (by decide +kernel) g190147 g173507
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g454639:Goal 454639:=fork 13 (by decide +kernel) (by decide +kernel) g446447 g190403
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g197863:Goal 197863:=finish 11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g520175:Goal 520175:=fork 16 (by decide +kernel) (by decide +kernel) g454639 g197863
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g136651:Goal 136651:=finish 3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem g524271:Goal 524271:=fork 12 (by decide +kernel) (by decide +kernel) g520175 g136651
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def initial(k:Fin 8):ℕ:=(#[523775,491519,524159,393215,262143,524285,524223,524271]:Array ℕ)[k.val]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem starts:∀k,Goal (initial k):=by
 intro k;fin_cases k
 · exact g523775
 · exact g491519
 · exact g524159
 · exact g393215
 · exact g262143
 · exact g524285
 · exact g524223
 · exact g524271
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem away:∀k:Fin 8,∀j:I,j≠bs k→(initial k).testBit j.val=true:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def Color(k:K):Prop:=∀i j:I,(panel k).testBit i.val=true → (panel k).testBit j.val=true →
 allow i j true=true → if tagA k then ErdosAndTemplate.Arc 3 (ca k i) (ca k j) else B2Cert.graph (cb k i) (cb k j)=1
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
instance(k:K):Decidable (Color k):=by unfold Color;infer_instance
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem colors:∀k,Color k:=by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def BMaps{V:Type*}(G:SimpleGraph V):Prop:=∃f:V→ Fin 9,∀u v,G.Adj u v → B2Cert.graph (f u) (f v)=1
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
def AMaps{V:Type*}(G:SimpleGraph V):Prop:=∃f:V→ Fin 8,∀u v,G.Adj u v → ErdosAndTemplate.Arc 3 (f u) (f v)
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem classify{V:Type*}(G:SimpleGraph V)[DecidableRel G.Adj](tri:G.CliqueFree 3)(e:P→ V)
 (be:fits G e (raw 6 pattern))(np:¬PairRoot G):BMaps G ∨ AMaps G:=by
 classical
 let f:=label G e
 let a(i:I):Prop:=∃u:V,f u=i
 have pol(u v:V):allow (f u) (f v) (decide (G.Adj u v))=true:=possible G tri e be np u v
 have compatible:together a:=by
  rintro i j ⟨u,rfl⟩ ⟨v,rfl⟩
  have t:=pol u v
  cases b:decide (G.Adj u v) <;> simp_all [compat]
 have absent:∃i:Fin 8,¬a (bs i):=by
  by_contra! h
  choose r ok using h
  have actual:fits G r (raw 8 (roots 6)):=by
   intro i j
   have y:=pol (r i) (r j);rw[ok i,ok j]at y
   simpa only[decide_eq_true_eq] using rigid i j _ y
  exact np ⟨6,r,actual⟩
 obtain ⟨v,hv⟩:=absent
 obtain ⟨k,sup⟩:=starts v a compatible (fun j hj=>away v j (fun eq=>hv (eq ▸ hj)))
 have st(u:V): (panel k).testBit (f u).val=true:=sup (f u) ⟨u,rfl⟩
 have edge(u v:V)(ed:G.Adj u v):allow (f u) (f v) true=true:=by simpa only[decide_eq_true ed]using pol u v
 cases t:tagA k with
 | false=>exact Or.inl ⟨fun u=>cb k (f u),fun u v ed=>by simpa only[t,Bool.false_eq_true,if_false]using colors k _ _ (st u) (st v) (edge u v ed)⟩
 | true=>exact Or.inr ⟨fun u=>ca k (f u),fun u v ed=>by simpa only[t,if_true]using colors k _ _ (st u) (st v) (edge u v ed)⟩
end ErdosThreeAtlas
end

-- ErdosOddGirthSplit
section
namespace ErdosSparseInertia
open SimpleGraph Matrix ErdosShortestOdd
variable {V:Type*}[Fintype V][DecidableEq V]
theorem boundMinimal(G:SimpleGraph V)[DecidableRel G.Adj]
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤4){v:V}(p:G.Walk v v)(ho:Odd p.length)
 (hm:∀n,OddLength G n→ p.length≤ n):p.length≤9:=by
 by_contra! h
 obtain ⟨k,hk⟩:=ho
 have large:11≤ p.length:=by omega
 let f:Fin 10→ V:=fun i=>p.getVert i.val
 have exactM:(G.adjMatrix ℝ).submatrix f f=realMat P:=by
   ext i j;rw[Matrix.submatrix_apply,SimpleGraph.adjMatrix_apply]
   change (if G.Adj (p.getVert i.val) (p.getVert j.val) then (1:ℝ) else 0)=((pathZ i j:ℤ):ℝ)
   have ee:=subpath G p ⟨k,hk⟩ hm large i j
   unfold pathZ
   by_cases a:i.val+1=j.val ∨ j.val+1=i.val
   · simp only[if_pos a,if_pos (ee.mpr a),Int.cast_one]
   · simp only[if_neg a,if_neg (mt ee.mp a),Int.cast_zero]
 have fifth:=path10_count _ (G.isHermitian_adjMatrix ℝ) f exactM
 omega

def NoFive(G:SimpleGraph V):Prop:=∀a:V,¬∃ b c d e:V,[a,b,c,d,e].Nodup ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
omit [Fintype V] in
theorem seven_or_nine(G:SimpleGraph V)(tri:G.CliqueFree 3)(no5:NoFive G){n:ℕ}(ho:Odd n)(hu:n≤9)
 (e:Fin n ↪ V)(edge:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val):n=7 ∨ n=9:=by
 have odd:=ho;obtain ⟨k,hk⟩:=odd
 have ways:n=1 ∨ n=3 ∨ n=5 ∨ n=7 ∨ n=9:=by omega
 rcases ways with rfl|rfl|rfl|b|b
 · exact (G.irrefl ((edge 0 0).mpr (by unfold CycleAdj Step;decide +kernel))).elim
 · exact (tri {e 0,e 1,e 2} (SimpleGraph.is3Clique_triple_iff.mpr ⟨(edge 0 1).mpr (by unfold CycleAdj Step;decide +kernel),(edge 0 2).mpr (by unfold CycleAdj Step;decide +kernel),(edge 1 2).mpr (by unfold CycleAdj Step;decide +kernel)⟩)).elim
 · apply False.elim;apply no5 (e 0)
   refine ⟨e 1,e 2,e 3,e 4,?_,(edge 0 1).mpr (by unfold CycleAdj Step;decide +kernel),(edge 1 2).mpr (by unfold CycleAdj Step;decide +kernel),(edge 2 3).mpr (by unfold CycleAdj Step;decide +kernel),(edge 3 4).mpr (by unfold CycleAdj Step;decide +kernel),(edge 4 0).mpr (by unfold CycleAdj Step;decide +kernel)⟩
   exact List.Nodup.map e.injective (by decide +kernel : ([0,1,2,3,4]:List (Fin 5)).Nodup)
 · exact Or.inl b
 · exact Or.inr b
omit [Fintype V] [DecidableEq V] in
theorem fromBipartite{n:ℕ}(hn:2≤ n)(G:SimpleGraph V)(bip:G.Colorable 2):
 ∃f:V→ Fin n,∀u v,G.Adj u v→ CycleAdj n (f u).val (f v).val:=by
 obtain ⟨q⟩:=bip
 let f:=fun v:V=>(⟨(q v).val,by have b:=(q v).isLt;omega⟩:Fin n)
 refine ⟨f,fun u v ed=>?_⟩
 have h:(q u).val≠(q v).val:=fun he=>q.valid ed (Fin.ext he)
 have a:=(q u).isLt;have b:=(q v).isLt
 change CycleAdj n (q u).val (q v).val
 unfold CycleAdj Step;omega
end ErdosSparseInertia
end

-- ErdosPentagonOrSeven
section
namespace ErdosPentagonOrSeven
open SimpleGraph ErdosShortestOdd ErdosSparseInertia
theorem common:∀i j:Fin 5,i≠j → ¬CycleAdj 5 i.val j.val → ∃k:Fin 5,CycleAdj 5 i.val k.val ∧ CycleAdj 5 j.val k.val:=by
 unfold CycleAdj Step;decide +kernel
theorem shifts:∀i j:Fin 5,CycleAdj 5 i.val j.val → j=i+1 ∨ i=j+1:=by unfold CycleAdj Step;decide +kernel
theorem fiveOrNone{V:Type*}(G:SimpleGraph V)(tri:G.CliqueFree 3):
 NoFive G ∨ ∃e:Fin 5→ V,∀i j,G.Adj (e i) (e j) ↔ CycleAdj 5 i.val j.val:=by
 classical
 by_cases h:NoFive G
 · exact Or.inl h
 obtain ⟨a,h⟩:=Classical.not_forall.mp h
 obtain ⟨b,c,d,z,_,ab,bc,cd,dz,za⟩:=Classical.not_not.mp h
 let e:Fin 5→ V:=![a,b,c,d,z]
 have es:∀i:Fin 5,G.Adj (e i) (e (i+1)):=by
  intro i;fin_cases i <;> first | exact ab | exact bc | exact cd | exact dz | exact za
 have fw(i j:Fin 5)(t:CycleAdj 5 i.val j.val):G.Adj (e i) (e j):=by
  rcases shifts i j t with rfl|rfl
  · exact es _
  · exact (es _).symm
 refine Or.inr ⟨e,fun i j=>⟨?_,fw i j⟩⟩
 intro g;by_contra no
 have ne:i≠j:=fun eq=>g.ne (congrArg e eq)
 obtain ⟨k,ik,jk⟩:=common i j ne no
 exact tri {e i,e j,e k} (is3Clique_triple_iff.mpr ⟨g,fw i k ik,fw j k jk⟩)
end ErdosPentagonOrSeven
end

-- ErdosThreeOdd
section
namespace ErdosThreeOdd
open Matrix Finset SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosFiniteObstruction ErdosSaturatedGram ErdosShortestOdd
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def a7:Array ℕ:=#[66,5,10,20,40,80,33]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def cert7:Cert 7 a7 where
 D:=ar 7 7 #[#[-1,1,1,-1,-1,1,1],#[1,-1,1,1,-1,-1,1],#[1,1,-1,1,1,-1,-1],#[-1,1,1,-1,1,1,-1],#[-1,-1,1,1,-1,1,1],#[1,-1,-1,1,1,-1,1],#[1,1,-1,-1,1,1,-1]]
 den:=2
 pd:=by decide +kernel
 symm:=by decide +kernel
 inv:=by decide +kernel
 W:=ar 7 4 #[#[1,0,2,-1],#[-1,0,0,-1],#[0,0,-2,1],#[0,1,0,1],#[0,-1,1,-1],#[0,0,-1,-1],#[0,0,0,1]]
 d:=vals 4 #[2,2,2,2]
 positive:=by decide +kernel
 gram:=by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
theorem map7:∀i j:Fin 7, CycleAdj 7 i.val j.val ↔ raw 7 a7 i j=true:=by unfold CycleAdj Step;decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def a9:Array ℕ:=#[258,5,10,20,40,80,160,320,129]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def cert9:Cert 9 a9 where
 D:=ar 9 9 #[#[1,1,-1,-1,1,1,-1,-1,1],#[1,1,1,-1,-1,1,1,-1,-1],#[-1,1,1,1,-1,-1,1,1,-1],#[-1,-1,1,1,1,-1,-1,1,1],#[1,-1,-1,1,1,1,-1,-1,1],#[1,1,-1,-1,1,1,1,-1,-1],#[-1,1,1,-1,-1,1,1,1,-1],#[-1,-1,1,1,-1,-1,1,1,1],#[1,-1,-1,1,1,-1,-1,1,1]]
 den:=2
 pd:=by decide +kernel
 symm:=by decide +kernel
 inv:=by decide +kernel
 W:=ar 9 4 #[#[1,0,0,1],#[-1,0,0,1],#[0,0,0,-1],#[0,1,0,0],#[0,-1,0,0],#[0,0,0,-1],#[0,0,1,0],#[0,0,-1,0],#[0,0,0,-1]]
 d:=vals 4 #[2,2,2,2]
 positive:=by decide +kernel
 gram:=by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
theorem map9:∀i j:Fin 9, CycleAdj 9 i.val j.val ↔ raw 9 a9 i j=true:=by unfold CycleAdj Step;decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
theorem obstruction{n:ℕ}{a:Array ℕ}{V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3)(e:Fin n→ V)(t:Cert n a)(ed:fits G e (raw n a)):False:=by
 let Q:=G.adjMatrix ℝ
 let P:=columns e
 let W:=realMat t.W
 have hl:=countMatrix Q (G.isHermitian_adjMatrix ℝ) (P*W) (k:=4) (by
   intro x nz
   have eq:(P*W)ᵀ*Q*(P*W)=Wᵀ*baseMatrix G e*W:=by unfold baseMatrix;dsimp [P,Q];simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   rw[eq];rw[principalEq G e ed]
   exact negative t x nz)
 omega
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
theorem bip{V:Type*}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tr:G.CliqueFree 3)(no5:NoFive G)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3):G.Colorable 2:=by
 by_contra bi
 obtain ⟨v,p,ho,hm⟩:=existsMinimal G bi
 have hu:=boundMinimal G (cap.trans (by decide)) p ho hm
 obtain ⟨e,ec⟩:=closedEmbedding G p ho hm
 have go{n:ℕ}(e:Fin n ↪ V)(edge:∀i j,G.Adj (e i) (e j) ↔ CycleAdj n i.val j.val)(ways:n=7 ∨ n=9):False:=by
  rcases ways with rfl|rfl
  · exact obstruction G cap e cert7 (fun i j=>(edge i j).trans (map7 i j))
  · exact obstruction G cap e cert9 (fun i j=>(edge i j).trans (map9 i j))
 exact go e ec (seven_or_nine G tr no5 ho hu e ec)
end ErdosThreeOdd
end

-- ErdosThreeExactClass
section
namespace ErdosThreeExactClass
open SimpleGraph ErdosSparseInertia ErdosPentagonSeed ErdosShortestOdd ErdosThreeAtlas
def saw{g:ℕ}(a:Array (Fin 9))(i:Fin g):Fin 9:=a[i.val]?.getD 0
def pent(i:Fin 5):Fin 9:=saw #[1,2,6,0,5] i
theorem pentOK:∀i j:Fin 5,CycleAdj 5 i.val j.val → B2Cert.graph (pent i) (pent j)=1:=by decide +kernel
theorem send{V:Type*}(G:SimpleGraph V){n:ℕ}(p:Fin n→ Fin 9)
 (h:∀i j:Fin n,CycleAdj n i.val j.val → B2Cert.graph (p i) (p j)=1)
 (f:∃f:V→ Fin n,∀u v,G.Adj u v → CycleAdj n (f u).val (f v).val):BMaps G:=by
 obtain ⟨f,hm⟩:=f;exact ⟨p∘f,fun u v ed=>h _ _ (hm u v ed)⟩
theorem classify{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tr:G.CliqueFree 3)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3)(conn:G.Preconnected):
 BMaps G ∨ AMaps G:=by
 rcases ErdosPentagonOrSeven.fiveOrNone G tr with no|⟨e,ed⟩
 · exact Or.inl (send G pent pentOK (fromBipartite (by decide) G (ErdosThreeOdd.bip G tr no cap)))
 · rcases seedOrCycle G tr conn e ed with seed|five
   · obtain ⟨q,hq⟩:=canonical G seed
     exact ErdosThreeAtlas.classify G tr q hq (ErdosThreeBases.exclude G cap)
   · exact Or.inl (send G pent pentOK five)
end ErdosThreeExactClass
end

-- ErdosPrincipalInertia
section
namespace ErdosPrincipalInertia
open Finset Matrix QuadraticMap ErdosSparseInertia SimpleGraph
variable {V U:Type*}[Fintype V][DecidableEq V][Fintype U][DecidableEq U]
theorem basisFor(A:Matrix U U ℝ):
 ∃W:Matrix U (Fin (sigNeg A.toQuadraticForm')) ℝ,∀x:Fin (sigNeg A.toQuadraticForm')→ℝ,x≠0 →
 x ⬝ᵥ (Wᵀ*A*W) *ᵥ x<0:=by
 classical
 obtain ⟨S,dim,neg⟩:=exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
 let T:=(Fin (sigNeg A.toQuadraticForm')→ℝ)
 let E:T≃ₗ[ℝ]S:=LinearEquiv.ofFinrankEq _ _ (by dsimp only[T];rw[Module.finrank_pi,Fintype.card_fin];exact dim.symm)
 let L:T→ₗ[ℝ](U→ℝ):=S.subtype.comp E.toLinearMap
 refine ⟨LinearMap.toMatrix' L,fun x nz=>?_⟩
 rw[←formCongr,LinearMap.toMatrix'_mulVec]
 have pos:=neg (E x) (by exact fun eq=>nz (E.injective (eq.trans E.map_zero.symm)))
 change 0< -A.toQuadraticForm' (E x).val at pos
 exact neg_pos.mp pos
theorem compression(A:Matrix V V ℝ)(h:A.IsHermitian)(e:U→ V):
 sigNeg (A.submatrix e e).toQuadraticForm'≤{i|h.eigenvalues i<0}.ncard:=by
 classical
 let T:Matrix V U ℝ:=fun v j=>if v=e j then 1 else 0
 have cp:Tᵀ*A*T=A.submatrix e e:=by
  ext i j
  change (∑k:V,(∑l:V,(if l=e i then (1:ℝ) else 0)*A l k)*(if k=e j then 1 else 0))=A (e i) (e j)
  simp [mul_ite,ite_mul]
 obtain ⟨W,ng⟩:=basisFor (A.submatrix e e)
 apply countMatrix A h (T*W)
 intro x nz
 have eq:(T*W)ᵀ*A*(T*W)=Wᵀ*(A.submatrix e e)*W:=by
  calc
   _=Wᵀ*(Tᵀ*A*T)*W:=by simp only[Matrix.transpose_mul,Matrix.mul_assoc]
   _=Wᵀ*(A.submatrix e e)*W:=congrArg (fun M:Matrix U U ℝ=>Wᵀ*M*W) cp
 rw[eq];exact ng x nz
theorem induced(G:SimpleGraph V)[DecidableRel G.Adj](s:Set V)[Fintype s][DecidableEq s][DecidableRel (G.induce s).Adj]:
 {i|((G.induce s).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ≤ {i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard:=by
 rw[←negative_eigenvalue_count]
 have eq:(G.induce s).adjMatrix ℝ=(G.adjMatrix ℝ).submatrix (fun v:s=>v.val) (fun v:s=>v.val):=by
  ext i j;rw[Matrix.submatrix_apply];simp only[SimpleGraph.adjMatrix_apply]
  by_cases a:G.Adj i.val j.val
  · rw[if_pos a,if_pos (show (G.induce s).Adj i j from a)]
  · rw[if_neg a,if_neg (show ¬(G.induce s).Adj i j from a)]
 rw[eq];exact compression _ (G.isHermitian_adjMatrix ℝ) _
end ErdosPrincipalInertia
end

-- ErdosThreeWorld
section
namespace ErdosThreeWorld
open Matrix Finset SimpleGraph ErdosSparseInertia ErdosSeedContact ErdosFiniteObstruction ErdosSaturatedGram ErdosShortestOdd ErdosPentagonSeed ErdosThreeAtlas
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def exterior:Array ℕ:=#[50,5,10,20,9,1,128,64]
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def witness:Cert 8 exterior where
 D:=ar 8 8 #[#[0,0,0,0,0,1,0,0],#[0,0,1,0,-1,1,0,0],#[0,1,0,0,0,-1,0,0],#[0,0,0,0,1,-1,0,0],#[0,-1,0,1,0,1,0,0],#[1,1,-1,-1,1,-2,0,0],#[0,0,0,0,0,0,0,1],#[0,0,0,0,0,0,1,0]]
 den:=1
 pd:=by decide +kernel
 symm:=by decide +kernel
 inv:=by decide +kernel
 W:=ar 8 4 #[#[1,-1,-1,0],#[-1,0,-1,0],#[0,1,1,0],#[0,-1,1,0],#[0,0,-1,0],#[0,0,2,0],#[0,0,0,1],#[0,0,0,-1]]
 d:=vals 4 #[2,2,2,2]
 positive:=by decide +kernel
 gram:=by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def sh(i:Fin 8):Fin 6 ⊕ Bool:=if h:i.val<6 then .inl ⟨i.val,h⟩ else .inr (decide (i.val=7))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def rel:Fin 6 ⊕ Bool→ Fin 6 ⊕ Bool→ Prop
 | .inl i,.inl j=>cell pattern i.val j.val=true
 | .inr a,.inr b=>a≠b
 | _,_=>False
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
instance(x y:Fin 6 ⊕ Bool):Decidable (rel x y):=by cases x <;> cases y <;> unfold rel <;> infer_instance
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
theorem shapeSpec:∀i j,rel (sh i) (sh j) ↔ raw 8 exterior i j=true:=by decide +kernel
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
def Maps5{V:Type*}(G:SimpleGraph V):Prop:=∃f:V→ Fin 5,∀u v,G.Adj u v → CycleAdj 5 (f u).val (f v).val
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
theorem noExterior{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3)(k:G.ConnectedComponent)(ss:Seed (G.induce k.supp))
 {u v:V}(ed:G.Adj u v):G.connectedComponentMk u=k:=by
 classical
 by_contra off
 have ofv:G.connectedComponentMk v≠k:=fun eq=>off ((ConnectedComponent.connectedComponentMk_eq_of_adj ed).trans eq)
 obtain ⟨p,hp⟩:=canonical (G.induce k.supp) ss
 let ep(t:Bool):V:=if t then v else u
 let f:Fin 6 ⊕ Bool→ V:=Sum.elim (fun i=>(p i).val) ep
 have ca(i:Fin 6):G.connectedComponentMk (p i).val=k:=(p i).property
 have nb(i:Fin 6)(j:Bool):¬G.Adj (p i).val (ep j):=by
  intro adj;have eq: G.connectedComponentMk (ep j)=k:=(ConnectedComponent.connectedComponentMk_eq_of_adj adj).symm.trans (ca i)
  cases j
  · exact off eq
  · exact ofv eq
 have pair(i j:Bool):G.Adj (ep i) (ep j) ↔ i≠j:=by
  cases i <;> cases j <;> simp [ep,ed,ed.symm]
 have all(i j:Fin 6 ⊕ Bool):G.Adj (f i) (f j) ↔ rel i j:=by
  cases i with
  | inl a=>cases j with
    | inl b=>exact hp a b
    | inr b=>exact iff_false_intro (nb a b)
  | inr a=>cases j with
    | inl b=>exact iff_false_intro (fun h=>nb b a h.symm)
    | inr b=>exact pair a b
 exact ErdosThreeOdd.obstruction G cap (f∘sh) witness (fun i j=>(all (sh i) (sh j)).trans (shapeSpec i j))
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
theorem edgeSupport{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3):
 Maps5 G ∨ ∃k:G.ConnectedComponent,Seed (G.induce k.supp) ∧ Nonempty (G →g G.induce k.supp):=by
 classical
 by_cases seeds:∃k:G.ConnectedComponent,Seed (G.induce k.supp)
 · obtain ⟨k,ss⟩:=seeds
   obtain ⟨p,_⟩:=canonical (G.induce k.supp) ss
   let f(v:V):k.supp:=if h:G.connectedComponentMk v=k then ⟨v,h⟩ else p 0
   refine Or.inr ⟨k,ss,⟨⟨f,?_⟩⟩⟩
   intro i j ed
   have a:=noExterior G cap k ss ed
   have b:=noExterior G cap k ss ed.symm
   change (G.induce k.supp).Adj (f i) (f j)
   simpa only[f,dif_pos a,dif_pos b,SimpleGraph.induce_adj] using ed
 · have inter(k:G.ConnectedComponent):Maps5 (G.induce k.supp):=by
    let J:=G.induce k.supp
    have tr:J.CliqueFree 3:=tri.comap ((Embedding.induce k.supp).isContained)
    have sm:{i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3:=(ErdosPrincipalInertia.induced G k.supp).trans cap
    rcases ErdosPentagonOrSeven.fiveOrNone J tr with no|⟨e,ed⟩
    · exact fromBipartite (by decide) J (ErdosThreeOdd.bip J tr no sm)
    · rcases seedOrCycle J tr k.connected_toSimpleGraph.preconnected e ed with ss|five
      · exact False.elim (seeds ⟨k,ss⟩)
      · exact five
   choose q hq using inter
   let f(v:V):Fin 5:=q (G.connectedComponentMk v) ⟨v,rfl⟩
   have eq(k:G.ConnectedComponent)(v:k.supp):f v.val=q k v:=by
    obtain ⟨v,hv⟩:=v;change G.connectedComponentMk v=k at hv;subst k;rfl
   refine Or.inl ⟨f,fun u v ed=>?_⟩
   let k:=G.connectedComponentMk u
   let x:k.supp:=⟨u,rfl⟩
   let y:k.supp:=⟨v,(ConnectedComponent.connectedComponentMk_eq_of_adj ed).symm⟩
   change CycleAdj 5 (f x.val).val (f y.val).val
   rw[eq k x,eq k y];exact hq k x y ed
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 10000 in
theorem classify{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tri:G.CliqueFree 3)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3):BMaps G ∨ AMaps G:=by
 classical
 rcases edgeSupport G tri cap with f|⟨k,_,⟨f⟩⟩
 · exact Or.inl (ErdosThreeExactClass.send G _ ErdosThreeExactClass.pentOK f)
 · have tr:(G.induce k.supp).CliqueFree 3:=tri.comap ((Embedding.induce k.supp).isContained)
   have n:{i|((G.induce k.supp).isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3:=(ErdosPrincipalInertia.induced G k.supp).trans cap
   rcases ErdosThreeExactClass.classify _ tr n k.connected_toSimpleGraph.preconnected with ⟨b,hb⟩|⟨a,ha⟩
   · exact Or.inl ⟨b∘f,fun u v ed=>hb _ _ (f.map_rel' ed)⟩
   · exact Or.inr ⟨a∘f,fun u v ed=>ha _ _ (f.map_rel' ed)⟩
end ErdosThreeWorld
end

-- ErdosThreeGraphFast
section
namespace ErdosThreeGraphFast
open SimpleGraph Finset
theorem complete{V:Type}[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
 (tr:G.CliqueFree 3)(cap:{i|(G.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard≤3):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 rcases ErdosThreeWorld.classify G tr cap with ⟨f,hm⟩|⟨f,hm⟩
 · exact ErdosB2GraphFast.solve G tr f hm
 · exact ErdosFiniteAndrasfai.exactHalf G 3 (by decide) f hm
end ErdosThreeGraphFast
end
end Erdos128InertiaThree

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5.H1 :=by
 intro V _ _ G _ tri cap
 exact Erdos128InertiaThree.ErdosThreeGraphFast.complete G tri cap
