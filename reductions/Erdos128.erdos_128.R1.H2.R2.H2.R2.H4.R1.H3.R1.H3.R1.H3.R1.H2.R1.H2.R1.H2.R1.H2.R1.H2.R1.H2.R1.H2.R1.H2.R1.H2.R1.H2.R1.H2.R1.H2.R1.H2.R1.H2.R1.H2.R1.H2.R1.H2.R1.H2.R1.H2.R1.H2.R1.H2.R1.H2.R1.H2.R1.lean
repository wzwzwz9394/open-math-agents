import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! A matched endpoint has degree strictly below the root degree plus the common-neighbor count. -/

open Set
open Fintype (card)
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (a t y : V),
    let N := G.neighborSet
    let d x := (N x).ncard
    let z := (N a ∩ N t).ncard
    G.Adj y a → G.Adj y t →
    2*(N a ∪ N t).ncard < card V →
    card V ≤ 2*(d y+d a) → card V ≤ 2*(d y+d t) →
    0 < z ∧ max (d a) (d t) < d y+z

def H2 : Prop :=
 ∀ (V:Type)[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(A B:Set V),
 let J:=G.IsIndepSet;let g:=G.Adj;let n:=card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let k:=@ncard V;let d:=k∘N
 let E S:=(G.induce S).edgeSet.ncard;let P:=A∪B;let T:=Pᶜ;let R:=univ\(N u∪N v);let w(b:Bool)x:=if b then 1+(∑ y,d y)+d x else 1;let m b(S:Set V):=∑ x∈S.toFinite.toFinset,w b x;let q:=∑ x,d x^2;let c x S:=k (N x∩S)
 let L P Q:=∀ x∈T,∀ y∈P,N x∩P⊆{y}→d x=d y→c y Q≤c x Q∧(g x y→2*c y Q≤k Q∧1+c x T≤c y T)
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*q→11240*q+931*n^3<14163*n*e→(∀ I,J I→5*k I<2*n)→(¬∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x)→
 10*n*e<6*q+n^3→3*n*q+8*e^2<2*n^2*e+6*(∑ x,d x^3)→(∀ x,4*E (univ\N x)<(n-1-d x)*(n-2*d x))→(∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→(∀ x y,g x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n)→ g u v→(∀ x y,g x y→d x+d y≤d u+d v)→1000*E R<43*n^2→(∃ a b c,¬g a b∧¬g a c∧¬g b c∧n≤2*k (N a∪N b∪N c))→(16≤n→∃ a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→(∀ x∈R,d x+c x R<k R)→(∀ x y,¬g x y→let S:=N x∪N y;2*k S<n∧2*(n-k S)^2<25*E (univ\S))→
 ¬G.Colorable 4→(∃ a:R,∃ q:(G.induce R).Walk a a,let l:=q.length;q.IsCycle∧Odd l∧5≤l∧l≤E R)→
 J A→J B→Disjoint A B→¬(G.induce T).Colorable 2→L A B∧L B A→(∀ I K,J I→J K→Disjoint I K→k I+k K≤k P∧(m true I+m true K=m true A+m true B→E P≤E (I∪K)))→(∀ b S Q D (f:V→V),S⊆T→Q⊆T→J S→J Q→Disjoint S Q→D⊆P→let W:=(A\D)∪(B\D)
 (∀ x∈W,∀ y∈W,g x y→f x=f y)→let c S P i:=m b {x∈P|f x=i∧∃ y∈S,g y x}
 m b S+m b Q≤ m b D+∑ i,min (c S (A\D) i+c Q (B\D) i) (c S (B\D) i+c Q (A\D) i))→(∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→
 ↑(n/2)≤∑ x,w x→(n:ℚ)^2<25*∑ x,∑ y,if g x y then w x*w y else 0)→(∀ b,(∀ C,C=A∨C=B→∀ X:Set V,X≠∅→(m b {a∈T|∀ x∈X,g x a}⊔m b {a∈C|∃ y,g y a∧∀ x∈X,g y x})+m b {a∈C|∃ x∈X,g x a}≤ m b C)∧
 ∀ S,S⊆T→J S→let W(C:Set V):=Σ x:C,Fin (w b x)
 ∃ (f:W S↪W A)(h:W S↪W B),∀ x,let a:=(f x).1.1;let t:=(h x).1.1;let y:=x.1.1
 let z:=c a (N t);g y a∧g y t∧0<z∧d a⊔d t<d y+z∧c a T+c t T+c y T≤k T+z∧d y+(d a⊔d t)≤k P∧c a P+c t P+c y P≤k P)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro degreeGap finish V _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp hmin hlow hheavy
    huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip hsides hopt hex hcut hFamily
  refine finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip
    hsides hopt hex hcut ?_
  intro b
  refine ⟨(hFamily b).1, ?_⟩
  intro S hS hI
  obtain ⟨f, h, hf⟩ := (hFamily b).2 S hS hI
  refine ⟨f, h, ?_⟩
  intro x
  obtain ⟨ha, ht, _, hT, hP, hside⟩ := hf x
  have hnot := G.isIndepSet_neighborSet_of_triangleFree hTF x.1.1
    (show (f x).1.1 ∈ G.neighborSet x.1.1 from ha)
    (show (h x).1.1 ∈ G.neighborSet x.1.1 from ht)
  have hnonadj : ¬ G.Adj (f x).1.1 (h x).1.1 :=
    fun hadj => hnot (SimpleGraph.Adj.ne hadj) hadj
  obtain ⟨hz, hd⟩ := degreeGap V G (f x).1.1 (h x).1.1 x.1.1 ha ht
    (hgap _ _ hnonadj).1 (hheavy _ _ ha).1 (hheavy _ _ ht).1
  exact ⟨ha, ht, hz, hd, hT, hP, hside⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
