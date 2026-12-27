import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Combine the common-neighbor bounds on both sides. Taking the reserve
to be the neighbors of one vertex in the remainder gives a degree budget. -/

open Set
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (w : V → ℕ) (A B S U : Set V),
    let m := fun P : Set V => ∑ x ∈ P.toFinite.toFinset, w x
    Disjoint A B → m S + m (A ∩ U) ≤ m A → m S + m (B ∩ U) ≤ m B →
    2 * m S + m U ≤ m (A ∪ B) + m (U ∩ (A ∪ B)ᶜ)

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj]
    (u v:V) (A B:Set V),
    let J:=G.IsIndepSet;let g:=G.Adj
    let n:=Fintype.card V;let e:=G.edgeSet.ncard
    let N:=G.neighborSet;let d:=fun x=>(N x).ncard
    let E:=fun S=>(G.induce S).edgeSet.ncard
    let P:=A∪B;let T:=Pᶜ;let R:=univ\(N u∪N v)
    let m:=fun (b:Bool) (S:Set V)=>∑ x∈S.toFinite.toFinset,if b then 1+(∑ y,d y)+d x else 1
    let q:=∑ x,d x^2
    let k:=ncard (α:=V);let c:=fun x S=>k (N x∩S)
    let U:=fun S=>{x|∃ z,S⊆N z∧g z x}
    let L:=fun P Q=>(∀ b S,S⊆T→J S→m b S≤ m b {x∈P|∃ y∈S,g y x}∧m b S+m b (P∩U S)≤ m b P)∧∀ x∈T,∀ y∈P,N x∩P⊆{y}→d x=d y→
      c y Q≤c x Q∧(g x y→2*c y Q≤k Q∧1+c x T≤c y T)
    G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→
    n*e≤2*q→11240*q+931*n^3<14163*n*e→
    (∀ I,J I→5*k I<2*n)→
    (¬∃ f:V→Fin 5,∀ x y,g x y→f x+1=f y∨f y+1=f x)→
    10*n*e<6*q+n^3→3*n*q+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
    (∀ x,4*E (univ\N x)<(n-1-d x)*(n-2*d x))→
    (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
    (∀ x y,g x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n)→
    g u v→(∀ x y,g x y→d x+d y≤d u+d v)→1000*E R<43*n^2→
    (∃ a b c,¬ g a b∧¬ g a c∧¬ g b c∧n≤2*k (N a∪N b∪N c))→
    (16≤n→∃ a b c d,a≠c∧b≠d∧g a b∧g b c∧g c d∧g d a)→
    (∀ x∈R,d x+c x R<k R)→
    (∀ x y,¬ g x y→let S:=N x∪N y;2*k S<n∧2*(n-k S)^2<25*E (univ\S))→
    ¬G.Colorable 4→(∃ a:R,∃ q:(G.induce R).Walk a a,let l:=q.length; q.IsCycle∧Odd l∧5≤l∧l≤E R)→
    J A→J B→Disjoint A B→¬(G.induce T).Colorable 2→L A B∧L B A→
    (∀ I K,J I→J K→Disjoint I K→k I+k K≤k A+k B∧(m true I+m true K=m true A+m true B→E P≤E (I∪K)))→
    (∀ b S Q D (f:V→V),S⊆T→Q⊆T→J S→J Q→Disjoint S Q→D⊆P→let W:=(A\D)∪(B\D)
      (∀ x∈W,∀ y∈W,g x y→f x=f y)→
      let c:=fun S P i=>m b {x∈P|f x=i∧∃ y∈S,g y x}
      m b S+m b Q≤ m b D+∑ i,min (c S (A\D) i+c Q (B\D) i) (c S (B\D) i+c Q (A\D) i))→
    (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→
      (↑(n/2):ℚ)≤∑ x,w x→(n:ℚ)^2<25*∑ x,∑ y,if g x y then w x*w y else 0)→
    (∀ b x,m b (N x)+m b (N x∩T)≤ m b P)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro combine finish V _ G _ u v A B
  dsimp only
  intro hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp hmin hlow hheavy
    huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip hsides hopt hex hcut
  let N := G.neighborSet
  let T := (A ∪ B)ᶜ
  let U := fun S : Set V => {x | ∃ z, S ⊆ N z ∧ G.Adj z x}
  let w := fun (b : Bool) x => if b then (1 + ∑ y, (N y).ncard) + (N x).ncard else 1
  let m := fun b (S : Set V) => ∑ x ∈ S.toFinite.toFinset, w b x
  have hDegree (b : Bool) (x : V) : m b (N x) + m b (N x ∩ T) ≤ m b (A ∪ B) := by
    let S := N x ∩ T
    have hS : S ⊆ N x := inter_subset_left
    have hI : G.IsIndepSet S := by
      intro y hy z hz hyz
      exact G.isIndepSet_neighborSet_of_triangleFree hTF x (hS hy) (hS hz) hyz
    have hle (P : Set V) : m b (P ∩ N x) ≤ m b (P ∩ U S) := by
      apply Finset.sum_le_sum_of_subset
      intro y hy
      obtain ⟨hyp, hyx⟩ := (P ∩ N x).toFinite.mem_toFinset.mp hy
      exact (P ∩ U S).toFinite.mem_toFinset.mpr ⟨hyp, x, hS, hyx⟩
    have h := combine V (w b) A B S (N x) hAB
      (le_trans (Nat.add_le_add_left (hle A) _) (hsides.1.1 b S inter_subset_right hI).2)
      (le_trans (Nat.add_le_add_left (hle B) _) (hsides.2.1 b S inter_subset_right hI).2)
    change 2 * m b S + m b (N x) ≤ m b (A ∪ B) + m b S at h
    change m b (N x) + m b S ≤ m b (A ∪ B)
    omega
  exact finish V G u v A B hTF hn hlo hhi hD hmom hAlpha hnot5 hquad hcub hcomp
    hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hnot4 hodd hA hB hAB hbip
    hsides hopt hex hcut hDegree

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
