import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Common reserve neighbors use capacity on both independent sides.
Combine the two side budgets with the joint reserve budget. -/

open Set
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (A B : Set V),
    let N := G.neighborSet
    let T := (A ∪ B)ᶜ
    let c := fun x S => (N x ∩ S).ncard
    G.IsIndepSet A → G.IsIndepSet B → Disjoint A B →
    (∀ C, C = A ∨ C = B → ∀ X : Set V, X ≠ ∅ →
      {r ∈ T | ∀ x ∈ X, G.Adj x r}.ncard +
      {r ∈ C | ∃ x ∈ X, G.Adj x r}.ncard ≤ C.ncard) →
    ∀ (x : V) (a : A) (b : B),
      c a T + c b T + c x T ≤ T.ncard + c a (N b) →
      (N a).ncard + (N b).ncard + c x T + c a (N b) ≤ Fintype.card V

def H2 : Prop :=
 ∀ (V:Type)[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(A B:Set V),
 let J:=G.IsIndepSet;let g:=G.Adj;let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let k:=@ncard V;let d:=k∘N
 let E:=fun S=>(G.induce S).edgeSet.ncard;let P:=A∪B;let T:=Pᶜ;let R:=univ\(N u∪N v);let w:=fun (b:Bool) x=>if b then 1+(∑ y,d y)+d x else 1;let m:=fun b (S:Set V)=>∑ x∈S.toFinite.toFinset,w b x;let q:=∑ x,d x^2;let c:=fun x S=>k (N x∩S)
 let L:=fun P Q=>∀ x∈T,∀ y∈P,N x∩P⊆{y}→d x=d y→c y Q≤c x Q∧(g x y→2*c y Q≤k Q∧1+c x T≤c y T)
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*q→11240*q+931*n^3<14163*n*e→(∀ I,J I→5*k I<2*n)→(¬∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x)→
 10*n*e<6*q+n^3→3*n*q+8*e^2<2*n^2*e+6*(∑ x,d x^3)→(∀ x,4*E (univ\N x)<(n-1-d x)*(n-2*d x))→(∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→(∀ x y,g x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n)→ g u v→(∀ x y,g x y→d x+d y≤d u+d v)→1000*E R<43*n^2→(∃ a b c,¬g a b∧¬g a c∧¬g b c∧n≤2*k (N a∪N b∪N c))→(16≤n→∃ a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→(∀ x∈R,d x+c x R<k R)→(∀ x y,¬g x y→let S:=N x∪N y;2*k S<n∧2*(n-k S)^2<25*E (univ\S))→
 ¬G.Colorable 4→(∃ a:R,∃ q:(G.induce R).Walk a a,let l:=q.length;q.IsCycle∧Odd l∧5≤l∧l≤E R)→
 J A→J B→Disjoint A B→¬(G.induce T).Colorable 2→L A B∧L B A→(∀ I K,J I→J K→Disjoint I K→k I+k K≤k P∧(m true I+m true K=m true A+m true B→E P≤E (I∪K)))→(∀ b S Q D (f:V→V),S⊆T→Q⊆T→J S→J Q→Disjoint S Q→D⊆P→let W:=(A\D)∪(B\D)
 (∀ x∈W,∀ y∈W,g x y→f x=f y)→let c:=fun S P i=>m b {x∈P|f x=i∧∃ y∈S,g y x}
 m b S+m b Q≤ m b D+∑ i,min (c S (A\D) i+c Q (B\D) i) (c S (B\D) i+c Q (A\D) i))→(∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→
 ↑(n/2)≤∑ x,w x→(n:ℚ)^2<25*∑ x,∑ y,if g x y then w x*w y else 0)→(∀ b,(∀ C,C=A∨C=B→∀ X:Set V,X≠∅→m b {a∈T|∀ x∈X,g x a}+m b {a∈C|∃ x∈X,g x a}≤ m b C)∧
 ∀ S,S⊆T→J S→let W:=fun C:Set V=>Σ x:C,Fin (w b x)
 ∃ f:W S↪W A,∃ h:W S↪W B,∀ x,let a:=(f x).1.1;let t:=(h x).1.1
 let z:=c a (N t);g x.1 a∧g x.1 t∧n<4*d x.1+2*z∧c a T+c t T+c x.1 T≤k T+z∧d x.1+(d a⊔d t)≤k P∧d a+d t+c x.1 T+z≤n)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro crossBudget finish V _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp hmin hlow hheavy
    huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip hsides hopt hex hcut hFamily
  have unweighted := (hFamily false).1
  simp only [Bool.false_eq_true, if_false, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card] at unweighted
  refine finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip
    hsides hopt hex hcut ?_
  intro b
  obtain ⟨budget, matching⟩ := hFamily b
  refine ⟨budget, ?_⟩
  intro S hST hS
  obtain ⟨f, h, hm⟩ := matching S hST hS
  refine ⟨f, h, ?_⟩
  intro x
  obtain ⟨hxa, hxt, hcode, hreserve, hdegree⟩ := hm x
  exact ⟨hxa, hxt, hcode, hreserve, hdegree,
    crossBudget V G A B hA hB hAB unweighted x.1 (f x).1 (h x).1 hreserve⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
