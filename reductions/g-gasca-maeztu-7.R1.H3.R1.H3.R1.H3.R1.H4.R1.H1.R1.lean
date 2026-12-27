import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-!
# Incidences and concurrency in four full families

With four families, the twenty carrier lines account for at least
120 incidences. Apply a weighted real line arrangement inequality
to the carriers and additional five- and six-node lines in
the dual plane. Six additional six-node lines would exceed the budget.
Five additional six-node lines force each family to partition the thirty nodes that it covers.

The second step excludes three seven-node lines in a family or through a core node.
The third step retains the remaining geometric exclusion.

The degree-seven statement is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- Simultaneous primal and dual incidence bounds. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line X l → l.card ≤ 7) →
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 4 →
      (∀ R ∈ G, (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q) →
      (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 123 →
    let S := fun k => (X.powerset.filter (line X)).filter fun l => l.card = k
    let n := fun k => (S k).card
    let E := fun k => S k \ G.biUnion id
    let e := (E 6).card
    let m := e + (E 5).card
    let h := (∑ R ∈ G, ∑ l ∈ R, l.card) - 120 + e
    2*n 3 + 7*n 4 + 13*n 5 + 20*n 6 + 28*n 7 ≤ 623 ∧
    e ≤ 5 ∧ h ≤ 6 ∧ (6 ≤ h → m ≤ 4) ∧ (5 ≤ h → m ≤ 6) ∧ (4 ≤ h → m ≤ 7) ∧
    (h = 5 → m = 6 → ∀ p ∈ X,
      let d := ((G.biUnion id ∪ E 6 ∪ E 5).filter fun l => p ∈ l).card
      d = 4 ∨ d = 5)


/-- At most two seven-node lines per family and at most two through each core node. -/
def H2 : Prop :=
  let P:=Finset (ℝ × ℝ)
  ∀ X : P, IsGC 7 X →
    let line:=fun Y l : P => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
    (∀ l, line X l→l.card≤7) →
    (∀ a b c, line X a→line X b→line X c→a.card=7→b.card=7→c.card=7 →
      Disjoint a b→Disjoint a c→¬ Disjoint b c) →
    (∀ D : Finset P, (∀ l∈D, line X l)→D.card≤4→(D.biUnion id).card≤25) →
    let M:=fun R : Finset P => X \ R.biUnion id
    ∀ G : Finset (Finset P), G.card=4 →
    (∀ R, R∈G ↔ (∀ l∈R, line X l)∧R.card=5∧(R.biUnion id).card=30) →
    (∀ R∈G, ∀ l∈R, 5≤(l \ (R.erase l).biUnion id).card) →
    (∀ R∈G, ∀ Q∈G, R ≠ Q→Disjoint R Q∧Disjoint (M R) (M Q)) →
    (∀ R∈G, IsGC 2 (M R)∧(∀ l, line X l→(l∩M R).card≤3) ∧
        (let T:=(M R).powerset.filter fun l => line (M R) l∧l.card=3
         3≤T.card∧T.card≤4) ∧
        ∀ x∈M R, ∀ S : Finset P, S.card=7 →
          (∀ l∈S, line X l)→S.biUnion id=X.erase x→R ⊆ S) →
    let Z:=X \ G.biUnion M
    Z.card=12 →
    (∀ l, line X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card) →
    (∀ R∈G, ∀ Q∈G, R ≠ Q →
        (∑ x∈Q.biUnion id, ((R.filter fun l => x∈l).card-1)) +
        (∑ x∈R.biUnion id, ((Q.filter fun l => x∈l).card-1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1) →
      (∑ R∈G, ∑ l∈R, l.card)≤123 →
    (∀ R∈G, (∑ l∈R, l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
    (∀ l, line X l→l.card=7→l∈L) →
    (∀ y∈Z, (L.filter fun t => y∈t).card ≤ 2) ∧
    (∀ R∈G,(L∩R).card≤2)

/-- The remaining configurations. -/
def H3 : Prop :=
  let P:=Finset (ℝ × ℝ)
  ∀ X : P, IsGC 7 X →
    let line:=fun Y l : P => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0)∧l=Y.filter fun p => u.1*p.1+u.2.1*p.2+u.2.2=0
    (∀ l, line X l→l.card≤7) →
    (∀ a b c, line X a→line X b→line X c→a.card=7→b.card=7→c.card=7 →
      Disjoint a b→Disjoint a c→¬ Disjoint b c) →
    (∀ D : Finset P, (∀ l∈D, line X l)→D.card≤4→(D.biUnion id).card≤25) →
    let M:=fun R : Finset P => X \ R.biUnion id
    ∀ G : Finset (Finset P), G.card=4 →
    (∀ R, R∈G ↔ (∀ l∈R, line X l)∧R.card=5∧(R.biUnion id).card=30) →
    (∀ R∈G, ∀ l∈R, 5≤(l \ (R.erase l).biUnion id).card) →
    (∀ R∈G, ∀ Q∈G, R ≠ Q→Disjoint R Q∧Disjoint (M R) (M Q)) →
    (∀ R∈G, IsGC 2 (M R)∧(∀ l, line X l→(l∩M R).card≤3) ∧
        (let T:=(M R).powerset.filter fun l => line (M R) l∧l.card=3
         3≤T.card∧T.card≤4) ∧
        ∀ x∈M R, ∀ S : Finset P, S.card=7 →
          (∀ l∈S, line X l)→S.biUnion id=X.erase x→R ⊆ S) →
    let Z:=X \ G.biUnion M
    Z.card=12 →
    (∀ l, line X l→(l∩Z).card+(G.filter fun R => l∉R).card * (l.card-5)≤l.card) →
    (∀ R∈G, ∀ Q∈G, R ≠ Q →
        (∑ x∈Q.biUnion id, ((R.filter fun l => x∈l).card-1)) +
        (∑ x∈R.biUnion id, ((Q.filter fun l => x∈l).card-1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card=1) →
      (∑ R∈G, ∑ l∈R, l.card)≤123 →
    (∀ R∈G, (∑ l∈R, l.card)≤31)→let L:=(G.biUnion id).filter fun l => l.card=7
    (∀ l, line X l→l.card=7→l∈L) →
    L.card≤5 →
    let S:=fun k => (X.powerset.filter (line X)).filter fun l => l.card=k
    let n:=fun k => (S k).card
    let E:=fun k => S k \ G.biUnion id
    let e:=(E 6).card
    let m:=e+(E 5).card
    let h:=(∑ R∈G, ∑ l∈R, l.card)-120+e
    2*n 3+7*n 4+13*n 5+20*n 6+28*n 7≤623 ∧
    e≤5∧h≤6∧(6≤h→m≤4)∧(5≤h→m≤6)∧(4≤h→m≤7) ∧
    (h=5→m=6→∀ p∈X,
      let d:=((G.biUnion id ∪ E 6 ∪ E 5).filter fun l => p∈l).card
      d=4 ∨ d=5) →
    ((∀ y∈Z, (L.filter fun t => y∈t).card≤2)∧(∀ R∈G,(L∩R).card≤2))→False

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro h1 h2 h3 X gc line cap flat low M G g fam priv sep small Z zs lim pair total per L all few
  exact h3 X gc cap flat low G g fam priv sep small zs lim pair total per all few
    (h1 X gc cap G g (fun R hR => (fam R).mp hR) priv
      (fun R hR Q hQ ne => (sep R hR Q hQ ne).1) total)
    (h2 X gc cap flat low G g fam priv sep small zs lim pair total per all)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
