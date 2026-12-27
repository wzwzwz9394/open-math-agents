import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# The two-family case and the missing intersection

Two families of five lines produce 24 common nodes. The remaining
intersection is either absent from the node set or counted twice at
one node. The first step controls how fundamental products meet this
defect. At a missing cell every common target avoids the entire pencil
through the missing intersection, including the parallel case. When
two rows and one column meet at a common node, the other 23 common
targets each hit this node exactly once and never via that column.

The remaining steps exclude the two resulting configurations.
The original statement is by @thatoneguy006.
-/

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
    let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
    ∀ u : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ, (∀ l, line l →
      ((u l).1 ≠ 0 ∨ (u l).2.1 ≠ 0) ∧ l = X.filter (hit (u l))) →
    ∀ D E : Finset (Finset (ℝ × ℝ)), D.card = 5 → E.card = 5 →
    (∀ l ∈ D, line l) → (∀ l ∈ E, line l) → Disjoint D E →
    (∀ x ∈ X \ D.biUnion id, ∀ S, cov x S → D ⊆ S) →
    (∀ x ∈ X \ E.biUnion id, ∀ S, cov x S → E ⊆ S) →
    let Z := D.biUnion id ∩ E.biUnion id
    let plain := fun (F : Finset (Finset (ℝ × ℝ))) p => ∀ r ∈ F, p ∈ r → ∀ t ∈ F, p ∈ t → t = r
    Z.card = 24 → ∀ a ∈ D, ∀ b ∈ E,
    (Disjoint a b → (∀ p ∈ Z, plain D p) → (∀ p ∈ Z, plain E p) →
      ∀ x ∈ Z, ∀ S, cov x S →
      (∀ p, hit (u a) p → hit (u b) p → ∀ t ∈ S, ¬ hit (u t) p) ∧
      (∀ v w : ℝ, (v ≠ 0 ∨ w ≠ 0) → (u a).1*v + (u a).2.1*w = 0 →
        (u b).1*v + (u b).2.1*w = 0 → ∀ t ∈ S, (u t).1*v + (u t).2.1*w ≠ 0)) ∧
    (∀ c ∈ D, c ≠ a → ∀ z ∈ a, z ∈ c → z ∈ b →
      (∀ p ∈ Z.erase z, plain D p) → (∀ p ∈ Z.erase z, plain E p) →
      ∀ x ∈ Z.erase z, ∀ S, cov x S → b ∉ S ∧ (S.filter fun t => z ∈ t).card = 1)

def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
    let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
    ∀ u : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ, (∀ l, line l →
      ((u l).1 ≠ 0 ∨ (u l).2.1 ≠ 0) ∧ l = X.filter (hit (u l))) →
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ F : Finset (Finset (ℝ × ℝ)), (∀ l ∈ F, line l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25) →
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 2 →
    (∀ F, F ∈ G ↔ (∀ l ∈ F, line l) ∧ F.card = 5 ∧ (F.biUnion id).card = 30) →
    (∀ F ∈ G, IsGC 2 (X \ F.biUnion id)) →
    ∀ D ∈ G, ∀ E ∈ G, D ≠ E → Disjoint D E → Disjoint (X \ D.biUnion id) (X \ E.biUnion id) →
    let Z := D.biUnion id ∩ E.biUnion id
    Z.card = 24 → ∀ a ∈ D, ∀ b ∈ E,
    Disjoint a b → (∀ x ∈ Z, ∀ S, cov x S →
      (∀ p, hit (u a) p → hit (u b) p → ∀ t ∈ S, ¬ hit (u t) p) ∧
      (∀ v w : ℝ, (v ≠ 0 ∨ w ≠ 0) → (u a).1*v + (u a).2.1*w = 0 →
        (u b).1*v + (u b).2.1*w = 0 → ∀ t ∈ S, (u t).1*v + (u t).2.1*w ≠ 0)) → False

def H3 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let hit := fun (u : ℝ × ℝ × ℝ) (p : ℝ × ℝ) => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let line := fun l => ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = X.filter (hit u)
    let cov := fun x (S : Finset (Finset (ℝ × ℝ))) => S.card = 7 ∧ (∀ l ∈ S, line l) ∧ S.biUnion id = X.erase x
    ∀ u : Finset (ℝ × ℝ) → ℝ × ℝ × ℝ, (∀ l, line l →
      ((u l).1 ≠ 0 ∨ (u l).2.1 ≠ 0) ∧ l = X.filter (hit (u l))) →
    (∀ l, line l → l.card ≤ 7) →
    (∀ a b c, line a → line b → line c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ F : Finset (Finset (ℝ × ℝ)), (∀ l ∈ F, line l) → F.card ≤ 4 → (F.biUnion id).card ≤ 25) →
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 2 →
    (∀ F, F ∈ G ↔ (∀ l ∈ F, line l) ∧ F.card = 5 ∧ (F.biUnion id).card = 30) →
    (∀ F ∈ G, IsGC 2 (X \ F.biUnion id)) →
    ∀ D ∈ G, ∀ E ∈ G, D ≠ E → Disjoint D E → Disjoint (X \ D.biUnion id) (X \ E.biUnion id) →
    let Z := D.biUnion id ∩ E.biUnion id
    Z.card = 24 → ∀ a ∈ D, ∀ b ∈ E,
    ∀ c ∈ D, c ≠ a → ∀ z ∈ a, z ∈ c → z ∈ b →
    (∀ x ∈ Z.erase z, ∀ S, cov x S → b ∉ S ∧ (S.filter fun t => z ∈ t).card = 1) → False

theorem at_pair {α : Type} [DecidableEq α] {D : Finset (Finset α)}
    {a c : Finset α} {p : α} (ha : a ∈ D) (hc : c ∈ D) (ca : c ≠ a)
    (pa : p ∈ a) (pc : p ∈ c) : 1 ≤ (D.filter fun l => p ∈ l).card - 1 := by
  have h := one_lt_card.mpr
    (show ∃ r ∈ D.filter (fun l => p ∈ l), ∃ t ∈ D.filter (fun l => p ∈ l), r ≠ t from
      ⟨c,mem_filter.mpr ⟨hc,pc⟩,a,mem_filter.mpr ⟨ha,pa⟩,ca⟩)
  omega

theorem few {α : Type} [DecidableEq α] {D : Finset (Finset α)}
    {Y : Finset α} {p : α} (hp : p ∈ Y)
    (small : (∑ x ∈ Y, ((D.filter fun l => x ∈ l).card - 1)) = 0) :
    ∀ a ∈ D, p ∈ a → ∀ c ∈ D, p ∈ c → c = a := by
  intro a ha pa c hc pc
  by_contra ca
  have bad := at_pair ha hc ca pa pc
  have lim := single_le_sum (f := fun x => (D.filter fun l => x ∈ l).card - 1)
    (fun _ _ => Nat.zero_le _) hp
  omega

theorem some_pair {α : Type} [DecidableEq α] {D E : Finset (Finset α)}
    (pos : 0 < ∑ x ∈ E.biUnion id, ((D.filter fun l => x ∈ l).card - 1)) :
    ∃ a ∈ D, ∃ b ∈ E, ∃ c ∈ D, c ≠ a ∧ ∃ z ∈ a, z ∈ c ∧ z ∈ b := by
  obtain ⟨z,hz,n⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt pos)
  obtain ⟨b,hb,zb⟩ := mem_biUnion.mp hz
  obtain ⟨c,hc,a,ha,dif⟩ := one_lt_card.mp
    (show 1 < (D.filter fun l => z ∈ l).card by omega)
  exact ⟨a,(mem_filter.mp ha).1,b,hb,c,(mem_filter.mp hc).1,dif,z,
    (mem_filter.mp ha).2,(mem_filter.mp hc).2,zb⟩

theorem main : H1 → H2 → H3 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro first empty double X gc line cap flat four M G size full _priv sep off _reuse _Z _nz _limit pair
  have eq (l) (hl : line X l) : ∃ u : ℝ × ℝ × ℝ, (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧
      l = X.filter (fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) := hl
  choose! u hu using eq
  have gc2 := fun F hf => (off F hf).1
  have cover (D) (hd : D ∈ G) (x) (hx : x ∈ M D) (S : Finset (Finset (ℝ × ℝ)))
      (hs : S.card = 7 ∧ (∀ l ∈ S, line X l) ∧ S.biUnion id = X.erase x) : D ⊆ S :=
    (off D hd).2.2.2 x hx S hs.1 hs.2.1 hs.2.2
  have union (D) (hd : D ∈ G) : D.biUnion id ⊆ X := by
    intro x hx
    obtain ⟨l,hl,xl⟩ := mem_biUnion.mp hx
    change x ∈ l at xl
    rw [(hu l (((full D).mp hd).1 l hl)).2] at xl
    exact (mem_filter.mp xl).1
  have common (D) (hd : D ∈ G) (E) (he : E ∈ G) (ne : D ≠ E) :
      (D.biUnion id ∩ E.biUnion id).card = 24 := by
    have join : D.biUnion id ∪ E.biUnion id = X := by
      refine Subset.antisymm (union_subset (union D hd) (union E he)) ?_
      intro x hx
      by_contra out
      simp only [mem_union,not_or] at out
      exact disjoint_left.mp (sep D hd E he ne).2 (mem_sdiff.mpr ⟨hx,out.1⟩)
        (mem_sdiff.mpr ⟨hx,out.2⟩)
    have n := card_union_add_card_inter (D.biUnion id) (E.biUnion id)
    rw [join,gc.1,((full D).mp hd).2.2,((full E).mp he).2.2] at n
    omega
  have order (D) (hd : D ∈ G) (E) (he : E ∈ G) (ne : D ≠ E) :
      (∑ x ∈ E.biUnion id, ((D.filter fun l => x ∈ l).card - 1)) = 0 := by
    by_contra n
    have rel := pair D hd E he ne
    obtain ⟨a,ha,b,hb,c,hc,ca,z,za,zc,zb⟩ := some_pair (Nat.pos_of_ne_zero n)
    have ze : z ∈ E.biUnion id := mem_biUnion.mpr ⟨b,hb,zb⟩
    have pos := at_pair ha hc ca za zc
    have cut := sum_erase_add (E.biUnion id) (fun x => (D.filter fun l => x ∈ l).card - 1) ze
    obtain ⟨dis,apart⟩ := sep D hd E he ne
    obtain ⟨dl,ds,_⟩ := (full D).mp hd
    obtain ⟨el,es,_⟩ := (full E).mp he
    have hit := first X gc u hu D E ds es dl el dis (cover D hd) (cover E he)
      (common D hd E he ne) a ha b hb
    apply double X gc u hu cap flat four G size full gc2 D hd E he ne dis apart
      (common D hd E he ne) a ha b hb c hc ca z za zc zb
    refine hit.2 c hc ca z za zc zb ?_ ?_
    · intro p hp
      exact few (D := D) (Y := (E.biUnion id).erase z)
        (mem_erase.mpr ⟨(mem_erase.mp hp).1,(mem_inter.mp (mem_erase.mp hp).2).2⟩) (by omega)
    · intro p hp
      exact few (D := E) (mem_inter.mp (mem_erase.mp hp).2).1 (by omega)
  obtain ⟨D,hd,E,he,ne⟩ := one_lt_card.mp (show 1 < G.card by omega)
  have rel := pair D hd E he ne
  have z1 := order D hd E he ne
  have z2 := order E he D hd ne.symm
  rw [z1,z2,zero_add,zero_add] at rel
  obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp (show 0 < ((D ×ˢ E).filter
      fun p => Disjoint p.1 p.2).card by omega)
  obtain ⟨ab,gap⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp ab
  obtain ⟨dis,apart⟩ := sep D hd E he ne
  obtain ⟨dl,ds,_⟩ := (full D).mp hd
  obtain ⟨el,es,_⟩ := (full E).mp he
  have hit := first X gc u hu D E ds es dl el dis (cover D hd) (cover E he)
    (common D hd E he ne) a ha b hb
  apply empty X gc u hu cap flat four G size full gc2 D hd E he ne dis apart
    (common D hd E he ne) a ha b hb gap
  exact hit.1 gap (fun _ hp => few (mem_inter.mp hp).2 z1) (fun _ hp => few (mem_inter.mp hp).1 z2)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H2_R1
