import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1

-- Credit: @ArneDeutsch
/-!
# The boundary of an eight-cycle

A trace selects three terminals and pairs the remaining six. Each shore
has four spokes and five links. C distinguishes the case in which two
links end at the same vertex. Otherwise Z records which triples can
occur when two links and one spoke are selected. Its restrictions come
from exchanging colors on the two sides of a six-edge cut.

For context see Conjecture 1.1 at https://arxiv.org/abs/2504.12095.
-/
namespace OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1
open SimpleGraph OMA.S_arxiv_2504_12095 Classical Finset

/-- Extract a grid or a system of matching traces. -/
def H1 : Prop :=
  ∀ n:ℕ,∀ G:SimpleGraph (Fin n),30≤n→n%4=2→G.IsBipartite→
  (∀ x,(G.neighborSet x).ncard=3)→TwoFactorHamiltonian G→
  (∀ a b,a≠b→(G.neighborSet a∩G.neighborSet b).ncard≤1)→
  (∀ S:Finset (Fin n),∀ k:ℕ,3≤k→k≤4→k≤#S→#S+k≤n→
  k+2≤∑ x∈S,(G.neighborSet x\ ↑S).ncard)→
  (¬∃ f:Fin 6↪Fin n,∀ i,G.Adj (f i) (f (i+1)))→
  (∃ f:Fin 8↪Fin n,∀ i,G.Adj (f i) (f (i+1)))→
  (∃ c:G.Coloring (Fin 2),∃ i j:Fin 2,∃ r:(Fin 3⊕Fin 3)↪Fin n,
  ∃ p:(Fin 3×Fin 3)↪Fin n,i≠j∧(∀ a,c (r a)=i)∧(∀ a,c (p a)=j)∧
  ∀ a b,G.Adj (r (.inl a)) (p (a,b))∧G.Adj (r (.inr b)) (p (a,b)))∨
  (let I:=Fin 4
  let K:=Fin 5
  let N:=I⊕K
  let P:=N→Prop
  let E:=P→(N→P)→Prop
  let a:I→N:=Sum.inl
  let b:K→N:=Sum.inr
  let x:=b 3
  let y:=b 4
  let f:=Equiv.swap x y
  let D (u:P) (p:N→P) (v:P):=(∀ i,u i→¬v i)∧∀ i j,p i j→(v i↔¬v j)
  let V (i:I)(x y:K)(z:N):=z=a i∨z=b x∨z=b y
  let Z (s:E):=
   let A i x y:=∃ p,s (V i x y) p
   let F x y:=univ.filter (fun i=>A i x y)
   (∀ x y,x≠y→2≤#(F x y))∧
   (∀ x y z,x≠y→x≠z→y≠z→∃ i,A i x y∧A i x z)∧
   ∀ x y z w:K, x≠y→z≠w→x≠z→x≠w→y≠z→y≠w→#(F x y)=2→
   (∃ i j p,¬A j x y∧s (V i x y) p∧D (V i x y) p (V j z w))∧
   ∀ i j p t,A i x y→A j x y→s (V i z w) p→D (V i z w) p (V j x t)→t≠x→t=y
  let L (C:Prop)(s:E):=(¬C→Z s)∧(∀ u p,s u p→#(univ.filter u)=3∧(∀ i,¬u i→∃! j,p i j)∧
   (∀ i j,p i j→i≠j∧¬u i∧¬u j∧p j i)∧(C→¬(u x∧u y)∧(¬u x→¬u y→p x y)∧
   s (u∘f) (fun i j=>p (f i) (f j)))∧∀ v,D u p v→∃ q,s v q∧D v q u)∧
   ∀ i j:I,i≠j→∃ k,(k=i∨k=j)∧∃ p,s (fun z=>∃ r,r≠k∧z=a r) p
  let R (i j:I):=i+j=0∨i+j=3
  let W (u v:P)(g h:I→I):=∀ i,¬u (a i)→R i (g i)∧¬v (a (g i))∧h (g i)=i
  let F (p:N→P)(m:P):=∀ i j,p i j→(m i↔m j)
  ∃ C:Prop,∃ s t:E,L C s∧L C t∧∀ u p v q,s u p→t v q→(∀ i,u (b i)↔v (b i))→
   ∀ g h,W u v g h→W v u h g→∀ (r l:I→Prop)(m:K→Prop),
   F p (Sum.elim r m)→F q (Sum.elim l m)→
   (∀ i j,R i j→(¬u (a i)→ g i≠j)→(r i↔l j))→
   (∀ i j,r i↔l j)∧∀ i,¬u (b i)→(¬C∨i≠3∧i≠4∨u x∨u y)→(r 0↔m i))

/-- Eliminate the common endpoint. -/
def H2 : Prop :=
  ¬ (let I := Fin 4
      let K := Fin 5
      let N := I⊕K
      let P := N → Prop
      let E := P → (N → P) → Prop
      let a:I → N := Sum.inl
      let b:K → N := Sum.inr
      let x := b 3
      let y := b 4
      let f := Equiv.swap x y
      let D (u:P) (p:N → P) (v:P) := (∀ i,u i → ¬v i) ∧ ∀ i j,p i j → (v i ↔ ¬v j)
      let L (s:E) := (∀ u p,s u p → #(univ.filter u)=3 ∧ (∀ i,¬u i → ∃! j,p i j) ∧
       (∀ i j,p i j → i≠j ∧ ¬u i ∧ ¬u j ∧ p j i) ∧ ¬(u x ∧ u y) ∧ (¬u x → ¬u y → p x y) ∧
       s (u∘f) (fun i j=>p (f i) (f j)) ∧ ∀ v,D u p v → ∃ q,s v q ∧ D v q u) ∧
       ∀ i j:I,i≠j → ∃ k,(k=i ∨ k=j) ∧ ∃ p,s (fun z=>∃ r,r≠k ∧ z=a r) p
      let R (i j:I) := i+j=0 ∨ i+j=3
      let W (u v:P)(g h:I → I) := ∀ i,¬u (a i) → R i (g i) ∧ ¬v (a (g i)) ∧ h (g i)=i
      let F (p:N → P)(m:P) := ∀ i j,p i j → (m i ↔ m j)
      ∃ s t:E,L s ∧ L t ∧ ∀ u p v q,s u p → t v q → (∀ i,u (b i) ↔ v (b i)) →
       ∀ g h,W u v g h → W v u h g → ∀ (r l:I → Prop)(m:K → Prop),
       F p (Sum.elim r m) → F q (Sum.elim l m) →
       (∀ i j,R i j → (¬u (a i) → g i≠j) → (r i ↔ l j)) →
       (∀ i j,r i ↔ l j) ∧ ∀ i,¬u (b i) → (i≠3 ∧ i≠4 ∨ u x ∨ u y) → (r 0 ↔ m i))

/-- Eliminate distinct endpoints. -/
def H3 : Prop :=
  ¬ (let I:=Fin 4
  let K:=Fin 5
  let N:=I⊕K
  let P:=N→Prop
  let E:=P→(N→P)→Prop
  let a:I→N:=Sum.inl
  let b:K→N:=Sum.inr
  let x:=b 3
  let y:=b 4
  let f:=Equiv.swap x y
  let D (u:P) (p:N→P) (v:P):=(∀ i,u i→¬v i)∧∀ i j,p i j→(v i↔¬v j)
  let V (i:I)(x y:K)(z:N):=z=a i∨z=b x∨z=b y
  let Z (s:E):=
   let A i x y:=∃ p,s (V i x y) p
   let F x y:=univ.filter (fun i=>A i x y)
   (∀ x y,x≠y→2≤#(F x y))∧
   (∀ x y z,x≠y→x≠z→y≠z→∃ i,A i x y∧A i x z)∧
   ∀ x y z w:K, x≠y→z≠w→x≠z→x≠w→y≠z→y≠w→#(F x y)=2→
   (∃ i j p,¬A j x y∧s (V i x y) p∧D (V i x y) p (V j z w))∧
   ∀ i j p t,A i x y→A j x y→s (V i z w) p→D (V i z w) p (V j x t)→t≠x→t=y
  let L (s:E):=Z s∧(∀ u p,s u p→#(univ.filter u)=3∧(∀ i,¬u i→∃! j,p i j)∧
   (∀ i j,p i j→i≠j∧¬u i∧¬u j∧p j i)∧∀ v,D u p v→∃ q,s v q∧D v q u)∧
   ∀ i j:I,i≠j→∃ k,(k=i∨k=j)∧∃ p,s (fun z=>∃ r,r≠k∧z=a r) p
  let R (i j:I):=i+j=0∨i+j=3
  let W (u v:P)(g h:I→I):=∀ i,¬u (a i)→R i (g i)∧¬v (a (g i))∧h (g i)=i
  let F (p:N→P)(m:P):=∀ i j,p i j→(m i↔m j)
  ∃ s t:E,L s∧L t∧∀ u p v q,s u p→t v q→(∀ i,u (b i)↔v (b i))→
   ∀ g h,W u v g h→W v u h g→∀ (r l:I→Prop)(m:K→Prop),
   F p (Sum.elim r m)→F q (Sum.elim l m)→
   (∀ i j,R i j→(¬u (a i)→ g i≠j)→(r i↔l j))→
   (∀ i j,r i↔l j)∧∀ i,¬u (b i)→(r 0↔m i))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro extract double single n G size md bip reg tf sq big cut no cycle
  have cuts : ∀ S : Finset (Fin n), ∀ k : ℕ, 3 ≤ k → k ≤ 4 → k ≤ S.card → S.card+k ≤ n →
      k+2 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
    intro S k l r a b
    rcases (by omega : k=3 ∨ k=4) with rfl|rfl
    · exact big S a b
    exact cut S a b
  rcases extract n G size md bip reg tf sq cuts no cycle with grid|⟨C,s,t,h,g,j⟩
  · obtain ⟨col,i,k,r,p,z,a,b,c⟩ := grid
    exact ⟨col,i,k,r,p,z,r.injective,p.injective,a,b,c⟩
  exfalso
  by_cases e : C
  · apply double
    refine ⟨s,t,⟨?_,h.2.2⟩,⟨?_,g.2.2⟩,?_⟩
    · intro u p w
      obtain ⟨a,b,c,r,d⟩ := h.2.1 u p w
      obtain ⟨f,l,k⟩ := r e
      exact ⟨a,b,c,f,l,k,d⟩
    · intro u p w
      obtain ⟨a,b,c,r,d⟩ := g.2.1 u p w
      obtain ⟨f,l,k⟩ := r e
      exact ⟨a,b,c,f,l,k,d⟩
    intro u p v q a b c d f l r k z w y a1 a2
    obtain ⟨i,o⟩ := j u p v q a b c d f l r k z w y a1 a2
    exact ⟨i,fun i v t => o i v (.inr t)⟩
  apply single
  refine ⟨s,t,⟨h.1 e,?_,h.2.2⟩,⟨g.1 e,?_,g.2.2⟩,?_⟩
  · intro u p w
    obtain ⟨a,b,c,_,d⟩ := h.2.1 u p w
    exact ⟨a,b,c,d⟩
  · intro u p w
    obtain ⟨a,b,c,_,d⟩ := g.2.1 u p w
    exact ⟨a,b,c,d⟩
  intro u p v q a b c d f l r k z w y a1 a2
  obtain ⟨i,o⟩ := j u p v q a b c d f l r k z w y a1 a2
  exact ⟨i,fun i v => o i v (.inl e)⟩

end OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H2_R1_H1_R1
