import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Charge the matched endpoint neighborhoods to a vertex cover and an independent set. -/

open Set
open Fintype (card)
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (U S : Set V) (p : ℕ),
    Disjoint U S → G.IsIndepSet S →
    (∀ I, G.IsIndepSet I → 5 * I.ncard < 2 * card V) →
    (∀ I K, G.IsIndepSet I → G.IsIndepSet K → Disjoint I K → I.ncard + K.ncard ≤ p) →
    U.ncard + S.ncard ≤ p + (G.induce U).edgeSet.ncard ∧
      5 * U.ncard < 2 * card V + 5 * (G.induce U).edgeSet.ncard

def H2 : Prop :=
 ∀(V:Type)[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj] u v (A B:Set V),
 let J:=G.IsIndepSet;let g:=G.Adj;let n:=card V;let e:=ncard G.edgeSet;let N:=G.neighborSet;let k:=@ncard V;let d:=k∘N
 let U x y:=N x∪N y;let E S:=(G.induce S).edgeSet.ncard;let P:=A∪B;let T:=Pᶜ;let R:=univ\U u v;let w(b:Bool)x:=if b then 1+(∑y,d y)+d x else 1;let m b(S:Set V):=∑ x∈S.toFinite.toFinset,w b x;let q:=∑x,d x^2;let c x S:=k (N x∩S)
 let L P Q:=∀ x∈T,∀ y∈P,N x∩P⊆{y}→d x=d y→c y Q≤c x Q∧(g x y→2*c y Q≤k Q∧1+c x T≤c y T)
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*q→11240*q+931*n^3<14163*n*e→(∀ I,J I→5*k I<2*n)→(¬∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x)→10*n*e<6*q+n^3→3*n*q+8*e^2<2*n^2*e+6*(∑x,d x^3)→(∀ x,4*E (univ\N x)<(n-1-d x)*(n-2*d x))→(∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→(∀ x y,g x y→let s:=d x+d y;n≤2*s∧500*s<361*n)→ g u v→(∀ x y,g x y→d x+d y≤d u+d v)→1000*E R<43*n^2→(∃ a b c,¬g a b∧¬g a c∧¬g b c∧n≤2*k (U a b∪N c))→(16≤n→∃ a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→(∀ x∈R,d x+c x R<k R)→(∀ x y,¬g x y→let S:=U x y;2*k S<n∧2*(n-k S)^2<25*E (univ\S))→¬G.Colorable 4→(∃ a:R,∃ q:(G.induce R).Walk a a,let l:=q.length;q.IsCycle∧Odd l∧5≤l∧l≤E R)→J A→J B→Disjoint A B→¬(G.induce T).Colorable 2→L A B∧L B A→(∀ I K,J I→J K→Disjoint I K→k I+k K≤k P∧(m true I+m true K=m true A+m true B→E P≤E (I∪K)))→(∀ b S Q D (f:V→V),S⊆T→Q⊆T→J S→J Q→Disjoint S Q→D⊆P→let W:=P\D; (∀ x∈W,∀ y∈W,g x y→f x=f y)→let c S P i:=m b {x∈P|f x=i∧∃ y∈S,g y x}
 m b S+m b Q≤ m b D+∑i,min (c S (A\D) i+c Q (B\D) i) (c S (B\D) i+c Q (A\D) i))→
 (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→↑(n/2)≤∑x,w x→(n:ℚ)^2<25*∑x,∑y,if g x y then w x*w y else 0)→
 (∀ b,(∀ C,C=A∨C=B→∀ X:Set V,X≠∅→(m b {a∈T|∀ x∈X,g x a}⊔m b {a∈C|∃ y,g y a∧∀ x∈X,g y x})+m b {a∈C|∃ x∈X,g x a}≤ m b C)∧∀ S,S⊆T→J S→let W(C:Set V):=Σ x:C,Fin (w b x)
 ∃ (f:W S↪W A)(h:W S↪W B),∀ x,let a:=(f x).1.1;let t:=(h x).1.1;let y:=x.1.1;let Z:=U a t
 g y a∧g y t∧d a⊔d t<d y+c a (N t)∧d y+(d a⊔d t)≤k P∧d y+k Z≤k P+E Z∧5*k Z<2*n+5*E Z∧∀ j∈N a∩N t,Disjoint Z (N j))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro coverBudget finish V _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp hmin hlow hheavy
    huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip hsides hopt hex hcut hFamily
  refine finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip
    hsides hopt ?_ hcut ?_
  · simpa only [Set.union_sdiff_distrib] using hex
  · intro b
    refine ⟨(hFamily b).1, ?_⟩
    intro S hS hI
    obtain ⟨f, h, hf⟩ := (hFamily b).2 S hS hI
    refine ⟨f, h, ?_⟩
    intro x
    obtain ⟨ha, ht, _, hd, hp, _⟩ := hf x
    let a := (f x).1.1
    let t := (h x).1.1
    let y := x.1.1
    let N := G.neighborSet
    have hdis (j : V) (hja : G.Adj a j) (hjt : G.Adj t j) :
        Disjoint (N a ∪ N t) (N j) := by
      refine Set.disjoint_left.mpr ?_
      intro z hz hzy
      rcases hz with hz | hz
      · exact G.isIndepSet_neighborSet_of_triangleFree hTF a
          hja hz (SimpleGraph.Adj.ne hzy) hzy
      · exact G.isIndepSet_neighborSet_of_triangleFree hTF t
          hjt hz (SimpleGraph.Adj.ne hzy) hzy
    have ⟨hedges, halpha⟩ := coverBudget V G (N a ∪ N t) (N y) (A ∪ B).ncard
      (hdis y (SimpleGraph.Adj.symm ha) (SimpleGraph.Adj.symm ht))
      (G.isIndepSet_neighborSet_of_triangleFree hTF y) hAlpha
      (fun I K hI hK hIK => (hopt I K hI hK hIK).1)
    refine ⟨ha, ht, hd, hp, Nat.add_comm _ _ ▸ hedges, halpha, ?_⟩
    rintro j ⟨hja, hjt⟩
    exact hdis j hja hjt

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
