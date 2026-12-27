import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-!
# Excluding six seven-node lines for four full families

Each family consists of five lines covering 30 of the 36 nodes. Call
the remaining six nodes its missed set. The four missed sets are
disjoint. The other twelve nodes form the common core.

The ordered intersection count and a separator argument force the
six seven-node lines to be distributed 2, 2, 1, 1 among the families.
One pair in the first family is disjoint on the node set. Every other
pair meets in exactly one missed set.

For each missed set form a graph. Its vertices are the seven-node
lines outside that family, with an edge for a shared node in the
missed set. The proof uses two finite checks by kernel reduction.

* `bit_check` and `local_transfer` derive the possible local degrees
  and the lines forced to occur in covers of missed nodes.
* `graph_kernel` and `graph_contradiction` exclude a simultaneous
  assignment of intersections to the four graphs, using the geometric
  restrictions on those covers.

`closedSix` applies these results to the configuration. The final
theorem targets the six-line case of #380734 directly.
-/

section
/-!
## Finding a disjoint pair

If one family contains none of the six lines, counting intersections
at its six missed nodes gives at least eighteen ordered pairs. Summing
over all four families forces every pair to meet. In the absence of
a disjoint pair in one family, two families have two seven-node lines
each. The one-unit pair excess forces a third family to contain both
intersection points. The geometric obstruction is proved in `no_two_doubles`.

The incidence estimates extend the parent reduction. The original
degree-seven statement was adapted by @thatoneguy006.
-/

open Finset
open scoped Classical
namespace FourFam
variable {α : Type} [DecidableEq α]
/-- Six outside sevens pay for at least nine unordered pairs. -/
theorem pay_six {R T : Finset (Finset α)} {M : Finset α}
    (six : M.card = 6) (many : R.card = 6)
    (mr : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (mt : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (both : ∀ a ∈ R, (a ∩ M).card = 2 → ∀ b ∈ T, (a ∩ b).card ≤ 1)
    (hr : ∀ a ∈ R, 2 ≤ (a ∩ M).card)
    (ht : ∀ a ∈ T, (a ∩ M).card = 3)
    (sides : 3 ≤ T.card)
    (maximal : ∀ a ∈ R, (a ∩ M).card = 3 → a ∩ M ∈ T) :
    18 ≤ ∑ x ∈ M, (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) := by
  let d (x : α) := (R.filter fun l => x ∈ l).card
  let s (x : α) := (T.filter fun l => x ∈ l).card
  let f (x : α) := d x * (d x - 1)
  change 18 ≤ ∑ x ∈ M, f x
  have base (x : α) : 4 * d x ≤ f x + 6 := by
    unfold f
    generalize d x = k
    by_cases hi : 5 ≤ k
    · have := Nat.mul_le_mul_left k (show 4 ≤ k - 1 by omega)
      omega
    have low : k ≤ 4 := by omega
    interval_cases k <;> omega
  have st : (∑ x ∈ M, s x) = T.card * 3 := by
    unfold s
    rw [occ,sum_congr rfl ht,sum_const,smul_eq_mul]
  have dt : (∑ x ∈ M, d x) = ∑ a ∈ R, (a ∩ M).card := occ R M
  have p (x : α) (h : d x + 2*s x ≤ 5) : 4*d x + 2*s x ≤ f x + 8 := by
    unfold f
    generalize d x = k at h ⊢
    have lo : k ≤ 5 := by omega
    interval_cases k <;> omega
  by_cases high : 14 ≤ ∑ x ∈ M, d x
  · have lim := sum_le_sum (s := M) (fun x _ => base x)
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at lim
    omega
  by_cases all : ∀ a ∈ R, (a ∩ M).card = 2
  · have eq : (∑ x ∈ M, d x) = 12 := by
      rw [dt,sum_congr rfl all,sum_const,smul_eq_mul,many]
    have lim := sum_le_sum (s := M) (fun x hx => p x
      (pencil six hx mr mt (fun a ha => both a ha (all a ha)) all ht))
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at lim
    omega
  push Not at all
  obtain ⟨a,ha,na⟩ := all
  have cut := sum_erase_add R (fun l => (l ∩ M).card) ha
  have low (l) (hl : l ∈ R.erase a) : 2 ≤ (l ∩ M).card := hr l (mem_erase.mp hl).2
  have lo := sum_le_sum low
  rw [sum_const,smul_eq_mul,card_erase_of_mem ha,many] at lo
  have := hr a ha
  have triple : (a ∩ M).card = 3 := by omega
  have hits : ∀ l ∈ R.erase a, (l ∩ M).card = 2 := by
    intro l hl
    by_contra wrong
    have lim := sum_lt_sum low ⟨l,hl,lt_of_le_of_ne (low l hl) (Ne.symm wrong)⟩
    rw [sum_const,smul_eq_mul,card_erase_of_mem ha,many] at lim
    omega
  let B := a ∩ M
  have bsize : B.card = 3 := triple
  have incl : B ⊆ M := inter_subset_right
  have bs : (∑ x ∈ B, s x) ≤ T.card + 2 := by
    have bt : B ∈ T := maximal a ha triple
    have bound (t) (ht' : t ∈ T.erase B) : (t ∩ B).card ≤ 1 :=
      mt _ (mem_erase.mp ht').2 _ bt (mem_erase.mp ht').1
    have lim := sum_le_sum bound
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem bt] at lim
    have split := sum_erase_add T (fun t => (t ∩ B).card) bt
    rw [inter_self,bsize] at split
    unfold s
    rw [occ]
    omega
  have off (x) (hx : x ∈ M \ B) : 4*d x + 2*s x ≤ f x + 8 := by
    have xm := (mem_sdiff.mp hx).1
    have xa : x ∉ a := fun xa => (mem_sdiff.mp hx).2 (mem_inter.mpr ⟨xa,xm⟩)
    have pair := pencil (R := R.erase a) six xm
      (fun i hi j hj => mr i (mem_erase.mp hi).2 j (mem_erase.mp hj).2)
      mt (fun i hi => both i (mem_erase.mp hi).2 (hits i hi)) hits ht
    rw [filter_erase,erase_eq_of_notMem (show a ∉ R.filter (fun l => x ∈ l) from fun h => xa (mem_filter.mp h).2)] at pair
    exact p x pair
  have o := sum_le_sum off
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
    card_sdiff_of_subset incl,bsize,six] at o
  have t := sum_le_sum (s := B) (fun x _ => base x)
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,bsize] at t
  have dd := sum_sdiff incl (f := d)
  have ss := sum_sdiff incl (f := s)
  have ff := sum_sdiff incl (f := f)
  omega
end FourFam
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical
namespace FourFam
variable {α : Type} [DecidableEq α]
theorem no_gaps {X : Finset α} {G : Finset (Finset (Finset α))} {L : Finset (Finset α)}
    (sub : ∀ a ∈ L, a ⊆ X)
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (g : G.card = 4) (M : Finset (Finset α) → Finset α)
    (ms : ∀ R ∈ G, M R ⊆ X)
    (dis : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (M R) (M Q))
    (incl : L ⊆ G.biUnion id)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (pay : ∀ R ∈ G, 4 ≤ (L \ R).card →
      6 * (L \ R).card ≤ (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) + 20)
    (six : L.card = 6)
    (K : Finset (Finset α)) (kg : K ∈ G)
    (high : 18 ≤ ∑ x ∈ M K, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) :
    ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty := by
  have dj : (G : Set (Finset (Finset α))).PairwiseDisjoint (fun R => L ∩ R) := by
    intro R hR Q hQ ne
    exact (sep R hR Q hQ ne).mono inter_subset_right inter_subset_right
  have cover : G.biUnion (fun R => L ∩ R) = L := by
    apply Subset.antisymm (biUnion_subset.mpr fun _ _ => inter_subset_left)
    intro a ha
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (incl ha)
    exact mem_biUnion.mpr ⟨R,hr,mem_inter.mpr ⟨ha,ar⟩⟩
  have num : L.card = ∑ R ∈ G, (L ∩ R).card := by
    simpa only [cover] using (card_biUnion dj)
  have pw (R) (hr : R ∈ G) : 6 * L.card ≤
      (∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) + 20 + 6 * (L ∩ R).card := by
    have k := card_sdiff_add_card_inter L R
    have costle : (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) ≤ ∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1) := by
      refine sum_le_sum fun x _ => ?_
      have less : ((L \ R).filter fun l => x ∈ l).card ≤ (L.filter fun l => x ∈ l).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      exact Nat.mul_le_mul less (Nat.sub_le_sub_right less _)
    by_cases many : 4 ≤ (L \ R).card
    · have p := pay R hr many
      omega
    · omega
  have cost (R) (hr : R ∈ G) : 6 * L.card + (if R = K then 2 else 0) ≤
      (∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) + 20 + 6 * (L ∩ R).card := by
    split
    · subst R;omega
    simpa only [Nat.add_zero] using pw R hr
  have t := sum_le_sum cost
  rw [sum_add_distrib,sum_const,smul_eq_mul,g,sum_ite_eq',if_pos kg,
    sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,g,← mul_sum,← num] at t
  have msub : G.biUnion M ⊆ X := biUnion_subset.mpr ms
  have low := sum_le_sum_of_subset (f := fun x => (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) msub
  rw [sum_biUnion (show (G : Set _).PairwiseDisjoint M from dis)] at low
  have upper := ordered sub mr
  rw [six] at upper t
  intro a ha b hb ne
  by_contra no
  have gap : Disjoint a b := disjoint_left.mpr fun x hx hy => no ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
  have p : 0 < ((L.erase a).filter (Disjoint a)).card :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,hb⟩,gap⟩⟩
  have q := single_le_sum (f := fun t => ((L.erase t).filter (Disjoint t)).card)
    (fun _ _ => Nat.zero_le _) ha
  omega

theorem cost_six {X : Finset (ℝ × ℝ)} {R L : Finset (Finset (ℝ × ℝ))}
    (meet : ∀ Y l t, (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) Y l →
      (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) Y t → l ≠ t → (l ∩ t).card ≤ 1)
    (n : X.card = 36)
    (lines : ∀ a ∈ L, (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) X a ∧ a.card = 7)
    (rl : ∀ l ∈ R, (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) X l)
    (width : R.card = 5) (full : (R.biUnion id).card = 30)
    (sides : 3 ≤ (((X \ R.biUnion id).powerset).filter fun l =>
      (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) (X \ R.biUnion id) l ∧ l.card = 3).card)
    (many : (L \ R).card = 6) :
    18 ≤ ∑ x ∈ X \ R.biUnion id, ((L \ R).filter fun l => x ∈ l).card *
      (((L \ R).filter fun l => x ∈ l).card - 1) := by
  let line := (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0)
  have subset (Y a) (ha : line Y a) : a ⊆ Y := by
    obtain ⟨_,_,rfl⟩ := ha
    exact filter_subset _ _
  let M := X \ R.biUnion id
  let T := M.powerset.filter fun l => (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) M l ∧ l.card = 3
  have sub : R.biUnion id ⊆ X := biUnion_subset.mpr fun l hl => subset _ _ (rl l hl)
  have size : M.card = 6 := by
    unfold M
    rw [card_sdiff_of_subset sub,n,full]
  have ts (b) (hb : b ∈ T) : (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) M b ∧ b.card = 3 := (mem_filter.mp hb).2
  have small (a) (ha : a ∈ L \ R) : (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) X a ∧ a.card = 7 :=
    lines a (mem_sdiff.mp ha).1
  have hit (a) (ha : a ∈ L \ R) : 2 ≤ (a ∩ M).card := by
    have eq : a ∩ M = a \ R.biUnion id := by
      ext p
      simp only [M,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,subset _ _ (small a ha).1 h.1,h.2⟩⟩
    have count : (a ∩ R.biUnion id).card ≤ 5 := by
      have cover : a ∩ R.biUnion id ⊆ R.biUnion (fun l => a ∩ l) := by
        intro p hp
        obtain ⟨pa,pu⟩ := mem_inter.mp hp
        obtain ⟨l,hl,pl⟩ := mem_biUnion.mp pu
        exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pa,pl⟩⟩
      calc
        _ ≤ (R.biUnion (fun l => a ∩ l)).card := card_le_card cover
        _ ≤ ∑ l ∈ R, (a ∩ l).card := card_biUnion_le
        _ ≤ ∑ _l ∈ R, 1 := sum_le_sum fun l hl =>
          meet X a _ (small a ha).1 (rl l hl) (fun h => (mem_sdiff.mp ha).2 (h.symm ▸ hl))
        _ = 5 := by simp [width]
    have e := card_sdiff_add_card_inter a (R.biUnion id)
    rw [(small a ha).2] at e
    rw [eq]
    omega
  refine pay_six size many (fun a ha b hb ne =>
    meet X a _ (small a ha).1 (small b hb).1 ne)
    (fun a ha b hb ne => meet M a b (ts a ha).1 (ts b hb).1 ne) ?_ hit ?_ sides ?_
  · intro a ha two b hb
    have am : (fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0) M (a ∩ M) := by
      obtain ⟨u,hu,rfl⟩ := (small a ha).1
      refine ⟨u,hu,?_⟩
      ext x
      simp only [mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sdiff_subset h.1,h.2⟩,h.1⟩⟩
    have neq : a ∩ M ≠ b := by
      intro eq
      rw [eq,(ts b hb).2] at two
      contradiction
    have m := meet M _ _ am (ts b hb).1 neq
    rwa [inter_assoc,inter_eq_right.mpr (subset _ _ (ts b hb).1)] at m
  · intro a ha
    rw [inter_eq_left.mpr (subset _ _ (ts a ha).1),(ts a ha).2]

  · intro a ha three
    refine mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,?_,three⟩
    obtain ⟨u,hu,rfl⟩ := (small a ha).1
    refine ⟨u,hu,?_⟩
    ext x
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sdiff_subset h.1,h.2⟩,h.1⟩⟩

end FourFam

open Finset
open scoped Classical
namespace FourFam
variable {α : Type} [DecidableEq α]

theorem paid {D : Finset (Finset α)} {a b : Finset α} (ha : a ∈ D)
    (hb : b ∈ D) (ne : a ≠ b) (meet : (a ∩ b).Nonempty) :
    (D.biUnion id).card + 1 ≤ ((D.erase b).biUnion id).card + b.card := by
  have eq : D.biUnion id = b ∪ (D.erase b).biUnion id := by
    conv_lhs => rw [← insert_erase hb]
    rw [biUnion_insert]
    rfl
  obtain ⟨p,hp⟩ := meet
  have touch : 0 < (b ∩ (D.erase b).biUnion id).card := card_pos.mpr
    ⟨p,mem_inter.mpr ⟨(mem_inter.mp hp).2,mem_biUnion.mpr
      ⟨a,mem_erase.mpr ⟨ne,ha⟩,(mem_inter.mp hp).1⟩⟩⟩
  have val := card_union_add_card_inter b ((D.erase b).biUnion id)
  rw [eq]
  omega

theorem at_most {D L : Finset (Finset α)}
    (dense : (D.biUnion id).card = 30) (per : (∑ a ∈ D, a.card) ≤ 31)
    (all : ∀ a ∈ L ∩ D, ∀ b ∈ L ∩ D, a ≠ b → (a ∩ b).Nonempty) :
    (L ∩ D).card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (L ∩ D).card by omega)
  have step : 1 < ((L ∩ D).erase a).card := by rw [card_erase_of_mem ha];omega
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp step
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  obtain ⟨_,ad⟩ := mem_inter.mp ha
  obtain ⟨_,bd⟩ := mem_inter.mp hb
  obtain ⟨_,cd⟩ := mem_inter.mp hc
  have cc : c ∈ D.erase b := mem_erase.mpr ⟨bc.symm,cd⟩
  have p := paid ad bd ba.symm (all a ha b hb ba.symm)
  have q := paid (mem_erase.mpr ⟨ba.symm,ad⟩) cc ca.symm (all a ha c hc ca.symm)
  have er := sum_erase_add D card bd
  have ec := sum_erase_add (D.erase b) card cc
  have lim : (((D.erase b).erase c).biUnion id).card ≤
      ∑ t ∈ (D.erase b).erase c, t.card := card_biUnion_le
  omega


theorem charge {D E : Finset (Finset α)} {a b : Finset α} {p : α}
    (ad : a ∈ D) (bd : b ∈ D) (ab : a ≠ b) (pa : p ∈ a) (pb : p ∈ b)
    (pe : p ∈ E.biUnion id) :
    1 ≤ ∑ x ∈ E.biUnion id, ((D.filter fun l => x ∈ l).card - 1) := by
  have h : 1 < (D.filter fun l => p ∈ l).card := one_lt_card.mpr
    ⟨a,mem_filter.mpr ⟨ad,pa⟩,b,mem_filter.mpr ⟨bd,pb⟩,ab⟩
  exact le_trans (show 1 ≤ (D.filter fun l => p ∈ l).card - 1 by omega)
    (single_le_sum (f := fun x => (D.filter fun l => x ∈ l).card - 1)
      (fun _ _ => Nat.zero_le _) pe)

theorem exclusive {D E : Finset (Finset α)} {a b c d : Finset α} {p q : α}
    (pair : (∑ x ∈ E.biUnion id, ((D.filter fun l => x ∈ l).card - 1)) +
      (∑ x ∈ D.biUnion id, ((E.filter fun l => x ∈ l).card - 1)) +
      ((D ×ˢ E).filter fun p => Disjoint p.1 p.2).card = 1)
    (ad : a ∈ D) (bd : b ∈ D) (ab : a ≠ b) (pa : p ∈ a) (pb : p ∈ b)
    (pe : p ∈ E.biUnion id)
    (ce : c ∈ E) (de : d ∈ E) (cd : c ≠ d) (qc : q ∈ c) (qd : q ∈ d) :
    q ∉ D.biUnion id := by
  intro hq
  have := charge ad bd ab pa pb pe
  have hc := charge ce de cd qc qd hq
  omega

theorem lives {X : Finset α} {D E : Finset (Finset α)} {x : α}
    (sep : Disjoint (X \ D.biUnion id) (X \ E.biUnion id))
    (xd : x ∈ X \ D.biUnion id) : x ∈ E.biUnion id :=
  by_contra fun bad => disjoint_left.mp sep xd (mem_sdiff.mpr ⟨(mem_sdiff.mp xd).1,bad⟩)


theorem two_families {G : Finset (Finset (Finset α))} {L : Finset (Finset α)}
    (g : G.card = 4) (six : L.card = 6) (incl : L ⊆ G.biUnion id)
    (le : ∀ R ∈ G, (L ∩ R).card ≤ 2) :
    ∃ D ∈ G, ∃ E ∈ G, D ≠ E ∧ (L ∩ D).card = 2 ∧ (L ∩ E).card = 2 := by
  let F := G.filter fun R => (L ∩ R).card = 2
  have cover : L ⊆ G.biUnion (fun R => L ∩ R) := by
    intro a ha
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (incl ha)
    exact mem_biUnion.mpr ⟨R,hr,mem_inter.mpr ⟨ha,ar⟩⟩
  have low : L.card ≤ ∑ R ∈ G, (L ∩ R).card :=
    (card_le_card cover).trans card_biUnion_le
  have up (R) (hr : R ∈ G) : (L ∩ R).card ≤ 1 + if (L ∩ R).card = 2 then 1 else 0 := by
    have := le R hr
    split <;> omega
  have ub := sum_le_sum up
  rw [sum_add_distrib,sum_const,smul_eq_mul,g,← sum_filter,sum_const,smul_eq_mul] at ub
  obtain ⟨D,hd,E,he,ne⟩ := one_lt_card.mp (show 1 < F.card by unfold F;omega)
  exact ⟨D,(mem_filter.mp hd).1,E,(mem_filter.mp he).1,ne,
    (mem_filter.mp hd).2,(mem_filter.mp he).2⟩

theorem host {X : Finset α} {G : Finset (Finset (Finset α))}
    {D E : Finset (Finset α)} {a b c d : Finset α} {p q : α}
    (g : G.card = 4) (dg : D ∈ G) (eg : E ∈ G) (de : D ≠ E)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (pair : (∑ x ∈ E.biUnion id, ((D.filter fun l => x ∈ l).card - 1)) +
      (∑ x ∈ D.biUnion id, ((E.filter fun l => x ∈ l).card - 1)) +
      ((D ×ˢ E).filter fun p => Disjoint p.1 p.2).card = 1)
    (ad : a ∈ D) (bd : b ∈ D) (ab : a ≠ b) (pa : p ∈ a) (pb : p ∈ b) (px : p ∈ X)
    (ce : c ∈ E) (ee : d ∈ E) (cd : c ≠ d) (qc : q ∈ c) (qd : q ∈ d) (qx : q ∈ X) :
    ∃ K ∈ G, D ≠ K ∧ E ≠ K ∧ p ∈ K.biUnion id ∧ q ∈ K.biUnion id := by
  obtain ⟨K,hk,J,hj,kj⟩ := one_lt_card.mp (show 1 < ((G.erase D).erase E).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨de.symm,eg⟩),card_erase_of_mem dg,g]
    decide)
  simp only [mem_erase] at hk hj
  obtain ⟨ke,kd,kg⟩ := hk
  obtain ⟨je,jd,jg⟩ := hj
  by_cases pe : p ∈ E.biUnion id
  · have miss := mem_sdiff.mpr ⟨qx,exclusive pair ad bd ab pa pb pe ce ee cd qc qd⟩
    by_cases pk : p ∈ K.biUnion id
    · exact ⟨K,kg,kd.symm,ke.symm,pk,lives (sep D dg K kg kd.symm) miss⟩
    exact ⟨J,jg,jd.symm,je.symm,lives (sep K kg J jg kj) (mem_sdiff.mpr ⟨px,pk⟩),
      lives (sep D dg J jg jd.symm) miss⟩
  have miss := mem_sdiff.mpr ⟨px,pe⟩
  by_cases qk : q ∈ K.biUnion id
  · exact ⟨K,kg,kd.symm,ke.symm,lives (sep E eg K kg ke.symm) miss,qk⟩
  exact ⟨J,jg,jd.symm,je.symm,lives (sep E eg J jg je.symm) miss,
    lives (sep K kg J jg kj) (mem_sdiff.mpr ⟨qx,qk⟩)⟩

end FourFam

namespace FourFam
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem choose_pair {D L : Finset (Finset (ℝ × ℝ))}
    (two : (L ∩ D).card = 2)
    (all : ∀ a ∈ L ∩ D, ∀ b ∈ L ∩ D, a ≠ b → (a ∩ b).Nonempty) :
    ∃ a ∈ L ∩ D, ∃ b ∈ L ∩ D, a ≠ b ∧ L ∩ D = {a,b} ∧ ∃ p ∈ a, p ∈ b := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < (L ∩ D).card by rw [two];decide)
  obtain ⟨p,hp⟩ := all a ha b hb ab
  refine ⟨a,ha,b,hb,ab,?_,p,(mem_inter.mp hp).1,(mem_inter.mp hp).2⟩
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset ha (singleton_subset_iff.mpr hb)
  · simp [two,ab]

end FourFam

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
open Finset OMA.S_g_gasca_maeztu_7 FourFam
open scoped Classical

/-- It remains to exclude a disjoint pair of seven-node lines in the same family. -/
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line X l → l.card ≤ 7) →
    (∀ a b c, line X a → line X b → line X c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line X l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 4 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, IsGC 2 (M R) ∧ (∀ l, line X l → (l ∩ M R).card ≤ 3) ∧
        (let T := (M R).powerset.filter fun l => line (M R) l ∧ l.card = 3
         3 ≤ T.card ∧ T.card ≤ 4) ∧
        ∀ x ∈ M R, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
          (∀ l ∈ S, line X l) → S.biUnion id = X.erase x → R ⊆ S) →
      let Z := X \ G.biUnion M
      Z.card = 12 →
      (∀ l, line X l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
        (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
        (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1) →
      (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 123 →
      (∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 31) → let L := (G.biUnion id).filter fun l => l.card = 7
      (∀ l, line X l → l.card = 7 → l ∈ L) →
      L.card = 6 →
      (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2 →
      (∀ K ∈ G, ¬ Disjoint L K) →
      (∃ D ∈ G, ∃ a ∈ L ∩ D, ∃ b ∈ L ∩ D, a ≠ b ∧ Disjoint a b) → False

/-- Two doubled pairs of seven-node lines cannot both meet on a third family.
A four-by-five rectangle rules out using any of them at a missed node, but
one of the four lines must be used there. -/
def H2 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 4 →
      (∀ R ∈ G, (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      ∀ D ∈ G, ∀ E ∈ G, ∀ K ∈ G, D ≠ E → D ≠ K → E ≠ K →
      3 ≤ ((M K).powerset.filter fun l => line (M K) l ∧ l.card = 3).card →
      ∀ a ∈ D, ∀ b ∈ D, a ≠ b → a.card = 7 → b.card = 7 →
      ∀ c ∈ E, ∀ d ∈ E, c ≠ d → c.card = 7 → d.card = 7 →
      ∀ p ∈ a, p ∈ b → p ∈ K.biUnion id →
      ∀ q ∈ c, q ∈ d → q ∈ K.biUnion id → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro rest geo X gc line cap flat low M G g fam priv sep small Z zs lim pair total per L all six gaps
  have meet : ∀ Y l t, line Y l → line Y t → l ≠ t → (l ∩ t).card ≤ 1 := by
    rintro Y l t ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ne
    apply card_le_one.mpr
    intro x hx y hy
    by_contra dif
    simp only [mem_inter, mem_filter] at hx hy
    apply ne
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ =>
      ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := u) (v := v) (z := z)
        hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
       OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := v) (v := u) (z := z)
        hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
  have subset (a) (ha : line X a) : a ⊆ X := by
    obtain ⟨_,_,rfl⟩ := ha
    exact filter_subset _ _
  have lines (a) (ha : a ∈ L) : line X a ∧ a.card = 7 := by
    obtain ⟨mem,sz⟩ := mem_filter.mp ha
    obtain ⟨R,hR,ar⟩ := mem_biUnion.mp mem
    exact ⟨((fam R).mp hR).1 a ar,sz⟩

  by_cases bad : ∃ D ∈ G, ∃ a ∈ L ∩ D, ∃ b ∈ L ∩ D, a ≠ b ∧ Disjoint a b
  · refine rest X gc cap flat low G g fam priv sep small zs lim pair total per all six gaps ?_ bad
    intro K kg empty
    have high : 18 ≤ ∑ x ∈ M K, (L.filter fun l => x ∈ l).card *
        ((L.filter fun l => x ∈ l).card - 1) := by
      obtain ⟨rl,w,rc⟩ := (fam K).mp kg
      have strong := cost_six meet gc.1 lines rl w rc (small K kg).2.2.1.1
        (by rw [sdiff_eq_self_of_disjoint empty,six])
      rw [sdiff_eq_self_of_disjoint empty] at strong
      exact strong
    have sub (a) (ha : a ∈ L) := subset _ (lines a ha).1
    have complete : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty := by
      refine no_gaps sub (fun a ha b hb ne => meet X a b (lines a ha).1 (lines b hb).1 ne)
        g M (fun _ _ => sdiff_subset) (fun R hr Q hq ne => (sep R hr Q hq ne).2)
        (filter_subset _ _) (fun R hr Q hq ne => (sep R hr Q hq ne).1) ?_ six K kg high
      intro R hR many
      obtain ⟨rl,w,rc⟩ := (fam R).mp hR
      exact pay meet gc.1 lines rl w rc (small R hR).2.2.1.1 many
    obtain ⟨R,_,i,hi,j,hj,ij,no⟩ := bad
    obtain ⟨x,hx⟩ := complete i (mem_inter.mp hi).1 j (mem_inter.mp hj).1 ij
    exact disjoint_left.mp no (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hit (D) (dg : D ∈ G) (a) (ha : a ∈ L ∩ D) (b) (hb : b ∈ L ∩ D)
      (ne : a ≠ b) : (a ∩ b).Nonempty := by
    by_contra no
    exact bad ⟨D,dg,a,ha,b,hb,ne,disjoint_left.mpr fun _ hx hy => no ⟨_,mem_inter.mpr ⟨hx,hy⟩⟩⟩
  have le (R) (hr : R ∈ G) := at_most ((fam R).mp hr).2.2 (per R hr) (hit R hr)
  obtain ⟨D,dg,E,eg,de,ds,es⟩ := two_families g six (filter_subset _ _) le
  obtain ⟨a,ha,b,hb,ab,_,p,pa,pb⟩ := choose_pair ds (hit D dg)
  obtain ⟨c,hc,d,hd,cd,_,q,qc,qd⟩ := choose_pair es (hit E eg)
  have ad := (mem_inter.mp ha).2
  have bd := (mem_inter.mp hb).2
  have ce := (mem_inter.mp hc).2
  have ee := (mem_inter.mp hd).2
  obtain ⟨K,kg,dk,ek,pk,qk⟩ := host g dg eg de
    (fun R hr Q hq ne => (sep R hr Q hq ne).2) (pair D dg E eg de)
    ad bd ab pa pb (subset _ (((fam D).mp dg).1 a ad) pa)
    ce ee cd qc qd (subset _ (((fam E).mp eg).1 c ce) qc)

  exact geo X gc G g (fun R hr => (fam R).mp hr) sep D dg E eg K kg de dk ek
    (small K kg).2.2.1.1 a ad b bd ab (lines _ (mem_inter.mp ha).1).2
    (lines _ (mem_inter.mp hb).1).2 c ce d ee cd (lines _ (mem_inter.mp hc).1).2
    (lines _ (mem_inter.mp hd).1).2 p pa pb pk q qc qd qk

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
end

section
/-!
## A separator obstruction in the four-family case

Interpolation and the rectangular transfer argument adapted from the
degree-seven contribution by @drdedge (#354602, Apache-2.0). The new
argument works on the intersection of two unions even if carriers
intersect within a family. The original statement is by @thatoneguy006.
-/
section
namespace OMA.S_g_gasca_maeztu_7
open scoped Classical
open Finset
abbrev Point := ℝ × ℝ
abbrev Equation := ℝ × ℝ × ℝ
def through (u : Equation) (p : Point) := u.1 * p.1 + u.2.1 * p.2 + u.2.2 = 0
noncomputable def lineSet (X : Finset Point) (u : Equation) := X.filter (through u)
theorem cover_eq {X : Finset Point} {x : Point} {L : Fin 7 → Equation}
    (cover : ∀ p ∈ X, (∃ i, through (L i) p) ↔ p ≠ x) :
    (univ.biUnion fun i => lineSet X (L i)) = X.erase x := by
  ext p
  simp only [mem_biUnion, mem_univ, true_and, lineSet, mem_filter, mem_erase]
  constructor
  · rintro ⟨i, hp, hi⟩
    exact ⟨(cover p hp).mp ⟨i, hi⟩, hp⟩
  · rintro ⟨hne, hp⟩
    obtain ⟨i, hi⟩ := (cover p hp).mpr hne
    exact ⟨i, hp, hi⟩
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
abbrev Curve := MvPolynomial (Fin 2) ℝ
abbrev DSpace (d : ℕ) := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
def valAt (p : Point) : Curve →ₐ[ℝ] ℝ := MvPolynomial.aeval ![p.1, p.2]
def form (u : Equation) : Curve :=
  C u.1 * X 0 + C u.2.1 * X 1 + C u.2.2
theorem form_through (u : Equation) (p : Point) :
    valAt p (form u) = 0 ↔ through u p := by
  simp [valAt, form, through]
theorem form_degree (u : Equation) : (form u).totalDegree ≤ 1 := by
  unfold form
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)
  · simp
private def exps (d : ℕ) : Set (Fin 2 →₀ ℕ) :=
  {m | m.sum (fun _ e => e) ≤ d}
private theorem exps_iff (d : ℕ) (m : Fin 2 →₀ ℕ) :
    m ∈ exps d ↔ m 0 + m 1 ≤ d := by
  simp only [exps, Set.mem_ofPred_eq]
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
private def expEquiv (d : ℕ) : ↥(exps d) ≃ (Σ i : Fin (d+1), Fin (i.val+1)) where
  toFun m := ⟨⟨m.1 0 + m.1 1, Nat.lt_succ_of_le ((exps_iff _ _).mp m.2)⟩,
    ⟨m.1 0, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  invFun ij := ⟨Finsupp.equivFunOnFinite.symm ![ij.2.val, ij.1.val - ij.2.val], by
    rw [exps_iff]
    change ij.2.val + (ij.1.val - ij.2.val) ≤ d
    have := ij.2.isLt
    have := ij.1.isLt
    omega⟩
  left_inv m := by
    ext i
    fin_cases i <;> simp
  right_inv ij := by
    rcases ij with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have e : j + (i - j) = i := by simp only at hj; omega
    simp [e]
    exact (Fin.heq_ext_iff (by simp [e])).mpr rfl
theorem dim_space (d : ℕ) : Module.finrank ℝ (DSpace d) = (d+2)*(d+1)/2 := by
  let E := expEquiv d
  let : Fintype ↥(exps d) := Fintype.ofEquiv _ E.symm
  change Module.finrank ℝ (restrictSupport ℝ (exps d)) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ (exps d)),
    Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), sum_range_id]
  simp only [Nat.add_sub_cancel]
  rw [show (d+2)*(d+1) = (d+1)*d + 2*(d+1) by ring]
  omega
def samples (A : Finset Point) (d : ℕ) : DSpace d →ₗ[ℝ] (↥A → ℝ) where
  toFun f p := valAt p.val f.val
  map_add' f g := by
    ext p
    change valAt p.val (f.val + g.val) = _
    exact map_add _ _ _
  map_smul' a f := by
    ext p
    change valAt p.val (a • f.val) = a • valAt p.val f.val
    exact map_smul _ _ _
theorem interpolation_sep {n : ℕ} {A : Finset Point} (h : IsGC n A) (x : ↥A) :
    ∃ q : DSpace n, ∀ y : ↥A, samples A n q y = if y = x then 1 else 0 := by
  obtain ⟨L, _, cov⟩ := h.2 x.val x.property
  let F := ∏ i : Fin n, form (L i)
  have degree : F.totalDegree ≤ n := by
    refine (totalDegree_finsetProd univ (fun i => form (L i))).trans ?_
    simpa using (sum_le_sum (s := (univ : Finset (Fin n)))
      (fun i _ => form_degree (L i)))
  have hx : valAt x.val F ≠ 0 := by
    unfold F
    rw [map_prod]
    apply prod_ne_zero_iff.mpr
    intro i _
    exact fun e => (cov x.val x.property).mp ⟨i, (form_through _ _).mp e⟩ rfl
  refine ⟨⟨(valAt x.val F)⁻¹ • F, (mem_restrictTotalDegree _ _ _).mpr
    ((totalDegree_smul_le _ _).trans degree)⟩, ?_⟩
  intro y
  change valAt y.val ((valAt x.val F)⁻¹ • F) = _
  rw [map_smul, smul_eq_mul]
  split_ifs with e
  · subst y
    exact inv_mul_cancel₀ hx
  · obtain ⟨i, hi⟩ := (cov y.val y.property).mpr (fun he => e (Subtype.ext he))
    have z : valAt y.val F = 0 := by
      unfold F
      rw [map_prod]
      exact prod_eq_zero (mem_univ i) ((form_through _ _).mpr hi)
    rw [z, mul_zero]
theorem interpolation_onto {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Surjective (samples A n) := by
  choose q hq using interpolation_sep h
  intro g
  refine ⟨∑ x : ↥A, g x • q x, ?_⟩
  rw [map_sum]
  ext y
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
  simp
theorem interpolation_inj {n : ℕ} {A : Finset Point} (h : IsGC n A) :
    Function.Injective (samples A n) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr
    (interpolation_onto h)
  rw [dim_space, Module.finrank_pi, Fintype.card_coe, h.1]
theorem vanishing_zero {n : ℕ} {A : Finset Point} (h : IsGC n A) (f : Curve)
    (hd : f.totalDegree ≤ n) (hv : ∀ p ∈ A, valAt p f = 0) : f = 0 := by
  let g : DSpace n := ⟨f, (mem_restrictTotalDegree _ _ _).mpr hd⟩
  have z : g = 0 := by
    apply interpolation_inj h
    rw [map_zero]
    exact funext fun p => hv p.val p.property
  exact congrArg Subtype.val z
theorem small_vanishing (d : ℕ) (A : Finset Point) (h : A.card < (d+2)*(d+1)/2) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ d ∧ ∀ p ∈ A, valAt p f = 0 := by
  by_contra hh
  have hinj : Function.Injective (samples A d) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra hn
    apply hh
    refine ⟨f.val, fun e => hn (Subtype.ext e), (mem_restrictTotalDegree _ _ _).mp
      f.property, ?_⟩
    exact fun p hp => congrFun hf ⟨p,hp⟩
  have m := LinearMap.finrank_le_finrank_of_injective hinj
  rw [dim_space, Module.finrank_pi, Fintype.card_coe] at m
  exact h.not_ge m
theorem off_curve {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (n-d+2)*(n-d+1)/2 ≤ (A.filter fun p => valAt p f ≠ 0).card := by
  by_contra! small
  obtain ⟨g, ng, dg, zeros⟩ := small_vanishing _ _ small
  apply mul_ne_zero hf ng
  apply vanishing_zero h
  · exact (totalDegree_mul _ _).trans ((Nat.add_le_add deg dg).trans (by omega))
  intro p hp
  rw [map_mul]
  by_cases z : valAt p f = 0
  · rw [z, zero_mul]
  · rw [zeros p (mem_filter.mpr ⟨hp,z⟩), mul_zero]
theorem curve_capacity {n d : ℕ} {A : Finset Point} (h : IsGC n A)
    (hd : d ≤ n) {f : Curve} (hf : f ≠ 0) (deg : f.totalDegree ≤ d) :
    (A.filter fun p => valAt p f = 0).card + (n-d+2)*(n-d+1)/2 ≤ (n+2)*(n+1)/2 := by
  rw [← h.1, ← card_filter_add_card_filter_not (s := A) (fun p => valAt p f = 0)]
  exact Nat.add_le_add_left (off_curve h hd hf deg) _
theorem form_ne_zero {u : Equation} (hu : u.1 ≠ 0 ∨ u.2.1 ≠ 0) : form u ≠ 0 := by
  intro z
  have hv (p : Point) : through u p := (form_through u p).mp (by rw [z, map_zero])
  have c := hv (0,0)
  have a := hv (1,0)
  have b := hv (0,1)
  simp [through] at a b c
  rcases hu with ha | hb
  · apply ha
    linarith
  · apply hb
    linarith
theorem union_capacity {n : ℕ} {A : Finset Point} (h : IsGC n A)
    {ι : Type} (s : Finset ι) (L : ι → Equation)
    (good : ∀ i ∈ s, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0) (e : s.card ≤ n) :
    (s.biUnion fun i => lineSet A (L i)).card +
      (n-s.card+2)*(n-s.card+1)/2 ≤ (n+2)*(n+1)/2 := by
  let f := ∏ i ∈ s, form (L i)
  have nn : f ≠ 0 := prod_ne_zero_iff.mpr fun i hi => form_ne_zero (good i hi)
  have degree : f.totalDegree ≤ s.card := by
    refine (totalDegree_finsetProd _ _).trans ?_
    simpa using sum_le_sum (s := s) (fun i _ => form_degree (L i))
  refine le_trans (Nat.add_le_add_right (card_le_card ?_) _) (curve_capacity h e nn degree)
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
  obtain ⟨ha, z⟩ := mem_filter.mp hpi
  refine mem_filter.mpr ⟨ha, ?_⟩
  unfold f
  rw [map_prod]
  exact prod_eq_zero hi ((form_through _ _).mpr z)
theorem exclusive_nodes {A : Finset Point} (h : IsGC 7 A)
    {x : Point} (hx : x ∈ A) {L : Fin 7 → Equation}
    (good : ∀ i, (L i).1 ≠ 0 ∨ (L i).2.1 ≠ 0)
    (cov : ∀ y ∈ A, (∃ i, through (L i) y) ↔ y ≠ x)
    (i : Fin 7) :
    2 ≤ ((lineSet A (L i)) \ ((univ.erase i).biUnion fun j => lineSet A (L j))).card := by
  let B := (univ.erase i).biUnion fun j => lineSet A (L j)
  have en : (univ.erase i).card = 6 := by simp
  have p := union_capacity h (univ.erase i) L (fun j _ => good j) (by omega)
  rw [en] at p
  have b : B.card ≤ 33 := by unfold B; omega
  have ss : B ⊆ A.erase x := by
    rw [← cover_eq cov]
    exact biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _)
  have q : (A.erase x) \ B ⊆ lineSet A (L i) \ B := by
    intro y hy
    obtain ⟨he, no⟩ := mem_sdiff.mp hy
    obtain ⟨ne, ha⟩ := mem_erase.mp he
    obtain ⟨j,z⟩ := (cov y ha).mpr ne
    have ji : j = i := by
      by_contra a
      exact no (mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨a, mem_univ _⟩, mem_filter.mpr ⟨ha,z⟩⟩)
    rw [ji] at z
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,z⟩, no⟩
  refine le_trans ?_ (card_le_card q)
  rw [card_sdiff_of_subset ss, card_erase_of_mem hx, h.1]
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset
open scoped Classical
def proper (u : Equation) : Prop := u.1 ≠ 0 ∨ u.2.1 ≠ 0
def IsLine (A S : Finset Point) : Prop := ∃ u : Equation, proper u ∧ S = lineSet A u
def Capped (A : Finset Point) (k : ℕ) : Prop :=
  ∀ u : Equation, proper u → (lineSet A u).card ≤ k
lemma IsLine.sub {A S : Finset Point} (h : IsLine A S) : S ⊆ A := by
  obtain ⟨u, _, rfl⟩ := h
  exact filter_subset _ _
lemma IsLine.le {A S : Finset Point} (h : IsLine A S) {k : ℕ} (cap : Capped A k) :
    S.card ≤ k := by
  obtain ⟨u, g, rfl⟩ := h
  exact cap u g
private theorem same_direction {u v : Equation} {x y : Point} (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y) :
    u.1 * v.2.1 - u.2.1 * v.1 = 0 := by
  unfold through at *
  by_contra nd
  apply ne
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.1-y.1) = 0 by
      linear_combination v.2.1 * hx - v.2.1 * hy - u.2.1 * gx + u.2.1 * gy)).resolve_left nd
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (u.1*v.2.1-u.2.1*v.1)*(x.2-y.2) = 0 by
      linear_combination -v.1 * hx + v.1 * hy + u.1 * gx - u.1 * gy)).resolve_left nd
theorem through_of_shared {u v : Equation} {x y z : Point} (g : proper u) (ne : x ≠ y)
    (hx : through u x) (hy : through u y) (gx : through v x) (gy : through v y)
    (hz : through u z) : through v z := by
  have d := same_direction ne hx hy gx gy
  unfold through at *
  rcases g with a | b
  · apply (mul_eq_zero.mp (show u.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.1 * gx + v.1 * hz - v.1 * hx + (z.2-x.2) * d)).resolve_left a
  · apply (mul_eq_zero.mp (show u.2.1*(v.1*z.1+v.2.1*z.2+v.2.2) = 0 by
      linear_combination u.2.1 * gx + v.2.1 * hz - v.2.1 * hx - (z.1-x.1) * d)).resolve_left b
theorem IsLine.overlap {A S T : Finset Point} (h : IsLine A S) (g : IsLine A T)
    (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  apply card_le_one.mpr
  intro x hx y hy
  by_contra dif
  simp only [lineSet, mem_inter, mem_filter] at hx hy
  apply ne
  ext z
  simp only [lineSet, mem_filter]
  exact and_congr_right fun _ => ⟨through_of_shared hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
    through_of_shared hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
def IsCover (A : Finset Point) (x : Point) (S : Finset (Finset Point)) : Prop :=
  S.card = 7 ∧ (∀ l ∈ S, IsLine A l) ∧ S.biUnion id = A.erase x
theorem cover_as_sets {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A)
    {L : Fin 7 → Equation} (good : ∀ i, proper (L i))
    (cov : ∀ p ∈ A, (∃ i, through (L i) p) ↔ p ≠ x) :
    IsCover A x (univ.image (fun i => lineSet A (L i))) := by
  have inj : Function.Injective (fun i => lineSet A (L i)) := by
    intro i j eq
    change lineSet A (L i) = lineSet A (L j) at eq
    by_contra diff
    have cap := exclusive_nodes h hx good cov i
    have sub : lineSet A (L i) ⊆ ((univ.erase i).biUnion fun k => lineSet A (L k)) := by
      exact fun a ha => mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨Ne.symm diff,mem_univ j⟩, eq ▸ ha⟩
    rw [sdiff_eq_empty_iff_subset.mpr sub, card_empty] at cap
    omega
  refine ⟨by rw [card_image_of_injective _ inj]; simp, ?_, ?_⟩
  · intro l hl
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    exact ⟨L i,good i,rfl⟩
  · rw [image_biUnion]
    exact cover_eq cov
theorem obtain_cover {A : Finset Point} (h : IsGC 7 A) {x : Point} (hx : x ∈ A) :
    ∃ S, IsCover A x S := by
  obtain ⟨L,good,cov⟩ := h.2 x hx
  exact ⟨_,cover_as_sets (L := L) h hx good cov⟩
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial Module
open scoped Classical
def I (R : Finset Point) (d : ℕ) : Submodule ℝ (DSpace d) :=
  LinearMap.ker (samples R d)
theorem mem_I {R : Finset Point} {d : ℕ} {f : DSpace d} :
    f ∈ I R d ↔ ∀ p ∈ R, valAt p f.val = 0 := by
  rw [I,LinearMap.mem_ker]
  exact ⟨fun h p hp => congrFun h ⟨p,hp⟩, fun h => funext fun p => h p.val p.property⟩
def DenseFamily (A : Finset Point) (D : Finset (Finset Point)) : Prop :=
  D.card = 5 ∧ (∀ l ∈ D, IsLine A l) ∧ (D.biUnion id).card = 30

theorem DenseFamily.sub {A : Finset Point} {D : Finset (Finset Point)}
    (d : DenseFamily A D) : D.biUnion id ⊆ A :=
  biUnion_subset.mpr fun l hl => (d.2.1 l hl).sub

theorem rect_product {A : Finset Point} {F : Finset (Finset Point)}
    (lines : ∀ l ∈ F, IsLine A l) :
    ∃ f : Curve, f ≠ 0 ∧ f.totalDegree ≤ F.card ∧
        ∀ p ∈ A, valAt p f = 0 ↔ p ∈ F.biUnion id := by
  have ea : ∀ t, IsLine A t → ∃ u, proper u ∧ t = lineSet A u := fun _ ht => ht
  choose! u hu using ea
  refine ⟨∏ t ∈ F, form (u t),
    prod_ne_zero_iff.mpr (fun t ht => form_ne_zero (hu t (lines t ht)).1),?_,?_⟩
  · refine (totalDegree_finsetProd _ _).trans ?_
    simpa using (sum_le_sum (s := F) (fun t _ => form_degree (u t)))
  intro p hp
  rw [map_prod,prod_eq_zero_iff,mem_biUnion]
  constructor
  · rintro ⟨t,ht,z⟩
    refine ⟨t,ht,?_⟩
    change p ∈ t
    rw [(hu t (lines t ht)).2]
    exact mem_filter.mpr ⟨hp,(form_through _ _).mp z⟩
  · rintro ⟨t,ht,z⟩
    change p ∈ t at z
    rw [(hu t (lines t ht)).2] at z
    exact ⟨t,ht,(form_through _ _).mpr (mem_filter.mp z).2⟩
private def rect_lin {Z : Finset Point} (F G : Curve)
    (f : F.totalDegree ≤ 4) (g : G.totalDegree ≤ 5)
    (fz : ∀ p ∈ Z, valAt p F = 0) (gz : ∀ p ∈ Z, valAt p G = 0) :
    (DSpace 2 × DSpace 1) →ₗ[ℝ] ↥(I Z 6) where
  toFun q := ⟨⟨F*q.1.val+G*q.2.val,by
    rw [mem_restrictTotalDegree]
    have d1 := (mem_restrictTotalDegree _ _ _).mp q.1.property
    have d2 := (mem_restrictTotalDegree _ _ _).mp q.2.property
    exact (totalDegree_add ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add f d1))
      ((totalDegree_mul ..).trans (Nat.add_le_add g d2)))⟩,by
    apply mem_I.mpr
    intro x hx
    change valAt x (F*q.1.val+G*q.2.val) = 0
    rw [map_add,map_mul,map_mul,fz x hx,gz x hx,zero_mul,zero_mul,zero_add]⟩
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(p.1.val+q.1.val)+G*(p.2.val+q.2.val) =
      (F*p.1.val+G*p.2.val)+(F*q.1.val+G*q.2.val)
    ring
  map_smul' a p := by
    apply Subtype.ext
    apply Subtype.ext
    change F*(a • p.1.val)+G*(a • p.2.val) = a • (F*p.1.val+G*p.2.val)
    rw [mul_smul_comm,mul_smul_comm,smul_add]
def RectSep (Z : Finset Point) (x : Point) : Prop :=
  ∃ q : DSpace 6, valAt x q.val = 1 ∧ ∀ y ∈ Z, y ≠ x → valAt y q.val = 0
theorem rect_rank {A Z : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : DenseFamily A D) (e : DenseFamily A E)
    (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l : Finset Point} (ld : l ∈ D)
    (zd : Z ⊆ (D.erase l).biUnion id) (ze : Z ⊆ E.biUnion id)
    (all : ∀ x ∈ Z, RectSep Z x) : Z.card ≤ 19 := by
  obtain ⟨F,nf,df,ef⟩ := rect_product (A := A) (F := D.erase l)
    (fun t ht => (d.2.1 t (mem_erase.mp ht).2))
  obtain ⟨G,ng,dg,eg⟩ := rect_product (A := A) (F := E) (fun t ht => (e.2.1 t ht))
  rw [card_erase_of_mem ld,d.1] at df
  rw [e.1] at dg
  have fz (p) (hp : p ∈ Z) := (ef p (e.sub (ze hp))).mpr (zd hp)
  have gz (p) (hp : p ∈ Z) := (eg p (e.sub (ze hp))).mpr (ze hp)
  let M := rect_lin F G df dg fz gz
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro q eq
    have z : F*q.1.val + G*q.2.val = 0 :=
      congrArg (fun z : ↥(I Z 6) => z.val.val) eq
    obtain ⟨T,nt,dt,et⟩ := rect_product (A := A) (F := D) (fun t ht => (d.2.1 t ht))
    rw [d.1] at dt
    have zq : T*q.1.val = 0 := by
      apply vanishing_zero h
      · exact (totalDegree_mul ..).trans (Nat.add_le_add dt
          ((mem_restrictTotalDegree _ _ _).mp q.1.property))
      intro p hp
      rw [map_mul]
      by_cases pd : p ∈ D.biUnion id
      · rw [(et p hp).mpr pd,zero_mul]
      have pe : p ∈ E.biUnion id := by
        by_contra pn
        exact disjoint_left.mp apart (mem_sdiff.mpr ⟨hp,pd⟩) (mem_sdiff.mpr ⟨hp,pn⟩)
      have nz : valAt p F ≠ 0 := by
        intro pf
        obtain ⟨t,ht,pt⟩ := mem_biUnion.mp ((ef p hp).mp pf)
        exact pd (mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,pt⟩)
      have zz := congrArg (valAt p) z
      rw [map_add,map_mul,map_mul,(eg p hp).mpr pe,zero_mul,add_zero,map_zero] at zz
      rw [(mul_eq_zero.mp zz).resolve_left nz,mul_zero]
    have a := (mul_eq_zero.mp zq).resolve_left nt
    rw [a,mul_zero,zero_add] at z
    exact Prod.ext (Subtype.ext a) (Subtype.ext ((mul_eq_zero.mp z).resolve_left ng))
  have big := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_prod,dim_space,dim_space] at big
  have sur : Function.Surjective (samples Z 6) := by
    have sep : ∀ x : ↥Z, ∃ q : DSpace 6, ∀ y : ↥Z,
        samples Z 6 q y = if y = x then 1 else 0 := by
      intro x
      obtain ⟨q,val,zero⟩ := all x.val x.property
      refine ⟨q,?_⟩
      intro y
      split_ifs with eq
      · subst y;exact val
      · exact zero y.val y.property (fun e => eq (Subtype.ext e))
    choose q hq using sep
    intro f
    refine ⟨∑ x : ↥Z, f x • q x, ?_⟩
    rw [map_sum]
    ext y
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, hq, smul_eq_mul]
    simp
  have r := LinearMap.finrank_range_add_finrank_ker (samples Z 6)
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,Module.finrank_pi,Fintype.card_coe,dim_space] at r
  unfold I at big
  omega
end
end OMA.S_g_gasca_maeztu_7
end
section
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem rect_nonempty {A : Finset Point} {D E R : Finset (Finset Point)}
    (d : DenseFamily A D) (e : DenseFamily A E) (se : Disjoint D E)
    (rd : R ⊆ D) (n : R.card = 4)
    (size : 20 ≤ (R.biUnion id ∩ E.biUnion id).card)
    {r t : Finset Point} (hr : r ∈ R) (ht : t ∈ E) : (r ∩ t).Nonempty := by
  by_contra empty
  let V := (R ×ˢ E).erase (r,t)
  let funs := fun z : Finset Point × Finset Point => z.1 ∩ z.2
  have sub : R.biUnion id ∩ E.biUnion id ⊆ V.biUnion funs := by
    intro p hp
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (mem_inter.mp hp).1
    obtain ⟨b,hb,pb⟩ := mem_biUnion.mp (mem_inter.mp hp).2
    have ne : (a,b) ≠ (r,t) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact empty ⟨p,mem_inter.mpr ⟨pa,pb⟩⟩
    exact mem_biUnion.mpr ⟨(a,b),mem_erase.mpr ⟨ne,mem_product.mpr ⟨ha,hb⟩⟩,
      mem_inter.mpr ⟨pa,pb⟩⟩
  have upper (p) (hp : p ∈ V) : (funs p).card ≤ 1 := by
    obtain ⟨a,b⟩ := mem_product.mp (mem_erase.mp hp).2
    exact (d.2.1 _ (rd a)).overlap (e.2.1 _ b)
      (fun eq => disjoint_left.mp se (rd a) (eq.symm ▸ b))
  have b := ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s := V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at b
  unfold V at b
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,ht⟩),card_product,n,e.1] at b
  omega
end
end OMA.S_g_gasca_maeztu_7
end

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical
theorem row_unique {A Z : Finset Point} {R C : Finset (Finset Point)}
    (rl : ∀ a ∈ R, IsLine A a) (cl : ∀ b ∈ C, IsLine A b)
    (se : Disjoint R C) (zr : Z ⊆ R.biUnion id) (zc : Z ⊆ C.biUnion id)
    (size : R.card * C.card ≤ Z.card) {y : Point} (hy : y ∈ Z)
    {r t : Finset Point} (hr : r ∈ R) (ht : t ∈ R) (yr : y ∈ r) (yt : y ∈ t) :
    r = t := by
  by_contra ne
  obtain ⟨b,hb,yb⟩ := mem_biUnion.mp (zc hy)
  let V := (R ×ˢ C).erase (r,b)
  let f := fun z : Finset Point × Finset Point => z.1 ∩ z.2
  have uniq (a) (ha : a ∈ R) (c) (hc : c ∈ C) : (a ∩ c).card ≤ 1 :=
    (rl a ha).overlap (cl c hc) (fun eq => disjoint_left.mp se ha (eq.symm ▸ hc))
  have sub : Z ⊆ V.biUnion f := by
    intro p hp
    by_cases eq : p = y
    · subst p
      exact mem_biUnion.mpr ⟨(t,b),mem_erase.mpr
        ⟨fun e => ne (Prod.mk.inj e).1.symm,mem_product.mpr ⟨ht,hb⟩⟩,mem_inter.mpr ⟨yt,yb⟩⟩
    obtain ⟨a,ha,pa⟩ := mem_biUnion.mp (zr hp)
    obtain ⟨c,hc,pc⟩ := mem_biUnion.mp (zc hp)
    have diff : (a,c) ≠ (r,b) := by
      intro same
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact eq (card_le_one.mp (uniq a ha c hc) p (mem_inter.mpr ⟨pa,pc⟩)
        y (mem_inter.mpr ⟨yr,yb⟩))
    exact mem_biUnion.mpr ⟨(a,c),mem_erase.mpr ⟨diff,mem_product.mpr ⟨ha,hc⟩⟩,
      mem_inter.mpr ⟨pa,pc⟩⟩
  have upper (p) (hp : p ∈ V) : (f p).card ≤ 1 := by
    obtain ⟨a,c⟩ := mem_product.mp (mem_erase.mp hp).2
    exact uniq _ a _ c
  have step := ((size.trans (card_le_card sub)).trans card_biUnion_le).trans
    (sum_le_sum (s := V) upper)
  rw [sum_const,smul_eq_mul,mul_one] at step
  have pos := card_pos.mpr (show (R ×ˢ C).Nonempty from ⟨(r,b),mem_product.mpr ⟨hr,hb⟩⟩)
  unfold V at step
  rw [card_erase_of_mem (mem_product.mpr ⟨hr,hb⟩),card_product] at step
  rw [card_product] at pos
  omega

theorem rect_transfer {A Z : Finset Point} {D E R C : Finset (Finset Point)}
    (d : DenseFamily A D) (e : DenseFamily A E)
    (se : Disjoint D E) (rd : R ⊆ D) (ce : C ⊆ E)
    (size : R.card * C.card ≤ Z.card) (count : R.card+C.card = 9) (zr : Z ⊆ R.biUnion id) (zc : Z ⊆ C.biUnion id)
    {x y : Point} (hx : x ∈ Z) (hy : y ∈ Z) (sx : RectSep Z x)
    {r : Finset Point} (hr : r ∈ R) (xr : x ∈ r) (yr : y ∈ r) : RectSep Z y := by
  by_cases xy : x = y
  · exact xy ▸ sx
  obtain ⟨b,hb,xb⟩ := mem_biUnion.mp (zc hx)
  obtain ⟨c,hc,yc⟩ := mem_biUnion.mp (zc hy)
  change x ∈ b at xb
  change y ∈ c at yc
  have uniq (t) (ht : t ∈ C) : (r ∩ t).card ≤ 1 :=
    (d.2.1 r (rd hr)).overlap (e.2.1 t (ce ht))
      (fun eq => disjoint_left.mp se (rd hr) (eq.symm ▸ ce ht))
  have bc : c ≠ b := by
    intro eq
    subst c
    exact xy (card_le_one.mp (uniq b hb) x (mem_inter.mpr ⟨xr,xb⟩)
      y (mem_inter.mpr ⟨yr,yc⟩))
  let T := R.erase r ∪ (C.erase b).erase c
  have bound : T.card ≤ 6 := by
    refine (card_union_le _ _).trans ?_
    rw [card_erase_of_mem hr,card_erase_of_mem (mem_erase.mpr ⟨bc,hc⟩),
      card_erase_of_mem hb]
    have h1 := card_pos.mpr (show R.Nonempty from ⟨r,hr⟩)
    have h2 := card_pos.mpr (show (C.erase b).Nonempty from ⟨c,mem_erase.mpr ⟨bc,hc⟩⟩)
    rw [card_erase_of_mem hb] at h2
    omega
  have lines (t) (ht : t ∈ T) : IsLine A t := by
    rcases mem_union.mp ht with a | a
    · exact (d.2.1 t (rd (mem_erase.mp a).2))
    · exact (e.2.1 t (ce (mem_erase.mp (mem_erase.mp a).2).2))
  obtain ⟨q,_,dq,eq⟩ := rect_product lines
  have az : Z ⊆ A := by
    intro p hp
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
    exact (d.2.1 t (rd ht)).sub pt
  have nz : valAt y q ≠ 0 := by
    intro yy
    obtain ⟨t,ht,yt⟩ := mem_biUnion.mp ((eq y (az hy)).mp yy)
    rcases mem_union.mp ht with a | a
    · exact (mem_erase.mp a).1 (row_unique (fun i hi => d.2.1 i (rd hi))
        (fun j hj => e.2.1 j (ce hj)) (se.mono rd ce) zr zc size hy
        (mem_erase.mp a).2 hr yt yr)
    · rw [mul_comm] at size
      exact (mem_erase.mp a).1 (row_unique (fun i hi => e.2.1 i (ce hi))
        (fun j hj => d.2.1 j (rd hj)) (se.symm.mono ce rd) zc zr size hy
        (mem_erase.mp (mem_erase.mp a).2).2 hc yt yc)
  have zeros (p) (hp : p ∈ Z) (px : p ≠ x) (py : p ≠ y) : valAt p q = 0 := by
    apply (eq p (az hp)).mpr
    obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (zr hp)
    by_cases ne : t ≠ r
    · exact mem_biUnion.mpr ⟨t,mem_union_left _ (mem_erase.mpr ⟨ne,ht⟩),pt⟩
    have eqtr : t = r := not_not.mp ne
    subst t
    obtain ⟨v,hv,pv⟩ := mem_biUnion.mp (zc hp)
    have nb : v ≠ b := by
      intro right
      subst v
      exact px (card_le_one.mp (uniq b hb) p (mem_inter.mpr ⟨pt,pv⟩)
        x (mem_inter.mpr ⟨xr,xb⟩))
    have nc : v ≠ c := by
      intro right
      subst v
      exact py (card_le_one.mp (uniq c hc) p (mem_inter.mpr ⟨pt,pv⟩)
        y (mem_inter.mpr ⟨yr,yc⟩))
    exact mem_biUnion.mpr ⟨v,mem_union_right _ (mem_erase.mpr ⟨nc,mem_erase.mpr ⟨nb,hv⟩⟩),pv⟩
  obtain ⟨p,px,others⟩ := sx
  let z : DSpace 6 := ⟨q,(mem_restrictTotalDegree _ _ _).mpr (dq.trans bound)⟩
  refine ⟨(valAt y q)⁻¹ • (z - valAt x q • p),?_,?_⟩
  · change valAt y ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 1
    rw [map_smul,map_sub,map_smul,others y hy (Ne.symm xy),smul_zero,sub_zero,
      smul_eq_mul,inv_mul_cancel₀ nz]
  · intro t ht ne
    change valAt t ((valAt y q)⁻¹ • (q - valAt x q • p.val)) = 0
    rw [map_smul,map_sub,map_smul]
    by_cases tx : t = x
    · subst t; simp [px]
    rw [zeros _ ht tx ne,others _ ht tx,smul_zero,sub_zero,smul_zero]
end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem grid_forbid {A : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : DenseFamily A D) (e : DenseFamily A E)
    (se : Disjoint D E) (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {l : Finset Point} (ld : l ∈ D)
    {x : Point} (xd : x ∈ D.biUnion id) (xe : x ∈ E.biUnion id)
    {S : Finset (Finset Point)} (cov : IsCover A x S)
    (size : 20 ≤ ((D.erase l).biUnion id ∩ E.biUnion id).card)
    (extra : ∀ p ∈ (D.erase l).biUnion id ∩ E.biUnion id, p ∈ l →
      p ∈ (S.erase l).biUnion id) : l ∉ S := by
  intro use
  let R := D.erase l
  let Z := R.biUnion id ∩ E.biUnion id
  have n : R.card = 4 := by unfold R;rw [card_erase_of_mem ld,d.1]
  have rd : R ⊆ D := erase_subset ..
  have cnt : R.card + E.card = 9 := by rw [n,e.1]
  have union : D.biUnion id = l ∪ R.biUnion id := by
    conv_lhs => rw [← insert_erase ld]
    rw [biUnion_insert]
    rfl
  have xa := d.sub xd
  have xl : x ∉ l := by
    intro px
    have b : x ∈ S.biUnion id := mem_biUnion.mpr ⟨l,use,px⟩
    rw [cov.2.2] at b
    exact notMem_erase _ _ b
  have prod : R.card * E.card ≤ Z.card := by rw [n,e.1]; exact size
  rw [union] at xd
  have xr : x ∈ R.biUnion id := (mem_union.mp xd).resolve_left xl
  have xz : x ∈ Z := mem_inter.mpr ⟨xr,xe⟩
  have sx : RectSep Z x := by
    obtain ⟨q,_,dq,eq⟩ := rect_product (A := A) (F := S.erase l)
      (fun t ht => cov.2.1 _ (mem_erase.mp ht).2)
    rw [card_erase_of_mem use,cov.1] at dq
    have nz : valAt x q ≠ 0 := by
      intro z
      obtain ⟨t,ht,tx⟩ := mem_biUnion.mp ((eq _ xa).mp z)
      have xx : x ∈ S.biUnion id := mem_biUnion.mpr ⟨t,(mem_erase.mp ht).2,tx⟩
      rw [cov.2.2] at xx
      exact notMem_erase _ _ xx
    refine ⟨⟨(valAt x q)⁻¹ • q,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_smul_le _ _).trans dq)⟩,?_,?_⟩
    · change valAt x ((valAt x q)⁻¹ • q) = 1
      rw [map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    · intro t ht neq
      have ta := e.sub (mem_inter.mp ht).2
      have z : valAt t q = 0 := by
        apply (eq _ ta).mpr
        by_cases onA : t ∈ l
        · exact extra t ht onA
        have tt : t ∈ S.biUnion id := by rw [cov.2.2]; exact mem_erase.mpr ⟨neq,ta⟩
        obtain ⟨v,hv,tv⟩ := mem_biUnion.mp tt
        exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨by rintro rfl; exact onA tv,hv⟩,tv⟩
      change valAt t ((valAt x q)⁻¹ • q) = 0
      rw [map_smul,z,smul_zero]
  have zr : Z ⊆ R.biUnion id := inter_subset_left
  have ze : Z ⊆ E.biUnion id := inter_subset_right
  have all : ∀ y ∈ Z, RectSep Z y := by
    intro y hy
    obtain ⟨r,hr,rx⟩ := mem_biUnion.mp xr
    obtain ⟨t,ht,ty⟩ := mem_biUnion.mp (ze hy)
    obtain ⟨p,hp⟩ := rect_nonempty d e se rd n size hr ht
    obtain ⟨pr,pt⟩ := mem_inter.mp hp
    have pz : p ∈ Z := mem_inter.mpr
      ⟨mem_biUnion.mpr ⟨r,hr,pr⟩,mem_biUnion.mpr ⟨t,ht,pt⟩⟩
    have sp := rect_transfer d e se rd Subset.rfl prod cnt zr ze xz pz sx hr rx pr
    exact rect_transfer e d se.symm Subset.rfl rd (by rw [mul_comm]; exact prod) (by rw [add_comm];exact cnt)
      ze zr pz hy sp ht pt ty
  have bound := rect_rank h d e apart ld zr ze all
  exact (not_le_of_gt (show 19 < Z.card from size)) bound

end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem carrier_size {A : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : DenseFamily A D) (e : DenseFamily A E)
    (se : Disjoint D E) {a : Finset Point} (ad : a ∈ D) :
    let B := a ∩ E.biUnion id
    let Z := (D.erase a).biUnion id ∩ E.biUnion id
    B.card ≤ 5 ∧ Z.card ≤ 20 ∧ 24 + (B ∩ Z).card ≤ B.card + Z.card := by
  intro B Z
  have hit (l) (hl : l ∈ D) : (l ∩ E.biUnion id).card ≤ 5 := by
    have cover : l ∩ E.biUnion id ⊆ E.biUnion (fun t => l ∩ t) := by
      intro p hp
      obtain ⟨pl,pe⟩ := mem_inter.mp hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pe
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ ∑ t ∈ E, (l ∩ t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ E, 1 := sum_le_sum fun t ht =>
        (d.2.1 l hl).overlap (e.2.1 t ht) (fun eq => disjoint_left.mp se hl (eq.symm ▸ ht))
      _ = 5 := by simp [e.1]
  refine ⟨hit a ad,?_,?_⟩
  · have cov : Z ⊆ (D.erase a).biUnion (fun l => l ∩ E.biUnion id) := by
      intro p hp
      obtain ⟨pd,pe⟩ := mem_inter.mp hp
      obtain ⟨l,hl,pl⟩ := mem_biUnion.mp pd
      exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pl,pe⟩⟩
    calc
      _ ≤ _ := card_le_card cov
      _ ≤ ∑ l ∈ D.erase a, (l ∩ E.biUnion id).card := card_biUnion_le
      _ ≤ ∑ _l ∈ D.erase a, 5 := sum_le_sum fun l hl => hit _ (mem_erase.mp hl).2
      _ = 20 := by rw [sum_const,smul_eq_mul,card_erase_of_mem ad,d.1]
  · have dd : D.biUnion id = a ∪ (D.erase a).biUnion id := by
      conv_lhs => rw [← insert_erase ad]
      rw [biUnion_insert]
      rfl
    have eq : B ∪ Z = D.biUnion id ∩ E.biUnion id := by
      rw [dd,union_inter_distrib_right]
    have q := card_union_add_card_inter (D.biUnion id) (E.biUnion id)
    have n := card_le_card (union_subset d.sub e.sub)
    rw [← eq,d.2.2,e.2.2] at q
    rw [h.1] at n
    have := card_union_add_card_inter B Z
    omega

theorem triple_unused {A : Finset Point} (h : IsGC 7 A)
    {D E : Finset (Finset Point)} (d : DenseFamily A D) (e : DenseFamily A E)
    (se : Disjoint D E) (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    {a : Finset Point} (ad : a ∈ D) (seven : a.card = 7)
    (rich : 3 ≤ (a ∩ (A \ E.biUnion id)).card)
    {x : Point} (xd : x ∈ D.biUnion id) (xe : x ∈ E.biUnion id)
    {S : Finset (Finset Point)} (cov : IsCover A x S) : a ∉ S := by
  let B := a ∩ E.biUnion id
  let Z := (D.erase a).biUnion id ∩ E.biUnion id
  have eq : a ∩ (A \ E.biUnion id) = a \ E.biUnion id := by
    ext p
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun q => ⟨q.1,q.2.2⟩,fun q => ⟨q.1,(d.2.1 a ad).sub q.1,q.2⟩⟩
  rw [eq] at rich
  have u := card_sdiff_add_card_inter a (E.biUnion id)
  obtain ⟨_,z,all⟩ := carrier_size h d e se ad
  refine grid_forbid h d e se apart ad xd xe cov (by omega) ?_
  intro p hp pa
  have pos : 0 < (B ∩ Z).card := card_pos.mpr
    ⟨p,mem_inter.mpr ⟨mem_inter.mpr ⟨pa,(mem_inter.mp hp).2⟩,hp⟩⟩
  unfold B Z at pos
  omega

theorem double_unused {A : Finset Point} (h : IsGC 7 A)
    {D E K : Finset (Finset Point)} (d : DenseFamily A D) (e : DenseFamily A E)
    (_k : DenseFamily A K)
    (se : Disjoint D E) (apart : Disjoint (A \ D.biUnion id) (A \ E.biUnion id))
    (dk : Disjoint D K) {a b : Finset Point} (ad : a ∈ D) (bd : b ∈ D) (ab : a ≠ b)
    {p x : Point} (pa : p ∈ a) (pb : p ∈ b) (pe : p ∈ E.biUnion id) (pk : p ∈ K.biUnion id)
    (xd : x ∈ D.biUnion id) (xe : x ∈ E.biUnion id)
    {S : Finset (Finset Point)} (cov : IsCover A x S) (ks : K ⊆ S) : a ∉ S := by
  let B := a ∩ E.biUnion id
  let Z := (D.erase a).biUnion id ∩ E.biUnion id
  have mem : p ∈ B ∩ Z := mem_inter.mpr ⟨mem_inter.mpr ⟨pa,pe⟩,
    mem_inter.mpr ⟨mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ab.symm,bd⟩,pb⟩,pe⟩⟩
  have pos := card_pos.mpr (show (B ∩ Z).Nonempty from ⟨p,mem⟩)
  obtain ⟨small,z,all⟩ := carrier_size h d e se ad
  unfold B Z at pos
  refine grid_forbid h d e se apart ad xd xe cov (by omega) ?_
  intro q hq qa
  have uq : (B ∩ Z).card ≤ 1 := by unfold B Z; omega
  have eq : q = p := card_le_one.mp uq q
    (mem_inter.mpr ⟨mem_inter.mpr ⟨qa,(mem_inter.mp hq).2⟩,hq⟩) p mem
  subst q
  obtain ⟨t,ht,tp⟩ := mem_biUnion.mp pk
  exact mem_biUnion.mpr ⟨t,mem_erase.mpr
    ⟨fun same => disjoint_left.mp dk ad (same ▸ ht),ks ht⟩,tp⟩


end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical

theorem five_more {A : Finset Point} (h : IsGC 7 A)
    {K : Finset (Finset Point)} (k : DenseFamily A K)
    {a b : Finset Point} (la : IsLine A a) (lb : IsLine A b)
    (big : 5 ≤ ((a ∪ b) ∩ (A \ K.biUnion id)).card) :
    ∃ x ∈ A \ K.biUnion id, ∃ S, IsCover A x S ∧ K ⊆ S ∧ a ∈ S := by
  let S := insert a (insert b K)
  have lines (l) (hl : l ∈ S) : IsLine A l := by
    rcases mem_insert.mp hl with rfl | hl
    · exact la
    rcases mem_insert.mp hl with rfl | hl
    · exact lb
    exact k.2.1 l hl
  have cap : S.card ≤ 7 := by
    have u := card_insert_le a (insert b K)
    have v := card_insert_le b K
    unfold S
    rw [k.1] at v
    omega
  have extra : K.biUnion id ∪ ((a ∪ b) ∩ (A \ K.biUnion id)) ⊆ S.biUnion id := by
    simp only [S,biUnion_insert,id_eq]
    intro x hx
    rcases mem_union.mp hx with q | q
    · exact mem_union_right _ (mem_union_right _ q)
    rcases mem_union.mp (mem_inter.mp q).1 with q | q
    · exact mem_union_left _ q
    · exact mem_union_right _ (mem_union_left _ q)
  have lower := card_le_card extra
  rw [card_union_of_disjoint (sdiff_disjoint.symm.mono_right inter_subset_right),k.2.2] at lower
  have reps : ∀ l ∈ S, ∃ u, proper u ∧ l = lineSet A u := lines
  choose! L hL using reps
  have top := union_capacity h S L (fun l hl => (hL l hl).1) cap
  have eq : (S.biUnion fun l => lineSet A (L l)) = S.biUnion id :=
    biUnion_congr rfl fun l hl => (hL l hl).2.symm
  rw [eq] at top
  have both : S.card = 7 ∧ (S.biUnion id).card = 35 := by
    generalize S.card = n at top cap ⊢
    interval_cases n <;> omega
  have sub : S.biUnion id ⊆ A := biUnion_subset.mpr fun t ht => (lines t ht).sub
  have sz : (A \ S.biUnion id).card = 1 := by rw [card_sdiff_of_subset sub,h.1,both.2]
  obtain ⟨x,hx⟩ := card_eq_one.mp sz
  have xm : x ∈ A \ S.biUnion id := hx.symm ▸ mem_singleton_self _
  obtain ⟨xa,nx⟩ := mem_sdiff.mp xm
  have ke : K ⊆ S := fun t ht => mem_insert_of_mem (mem_insert_of_mem ht)
  refine ⟨x,mem_sdiff.mpr ⟨xa,fun q => nx (extra (mem_union_left _ q))⟩,
      S,⟨both.1,lines,?_⟩,ke,mem_insert_self ..⟩
  exact eq_of_subset_of_card_le (fun y hy => mem_erase.mpr ⟨by rintro rfl;exact nx hy,sub hy⟩)
    (by rw [card_erase_of_mem xa,h.1,both.2])

theorem line_pair {A : Finset Point} {C : Finset Point} (sub : C ⊆ A) (sz : C.card = 2) :
    ∃ b, IsLine A b ∧ C ⊆ b := by
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp sz
  subst C
  let u : Equation := (p.2-q.2,q.1-p.1,p.1*q.2-p.2*q.1)
  refine ⟨lineSet A u,⟨u,?_,rfl⟩,?_⟩
  · unfold proper
    by_contra! e
    unfold u at e
    exact ne (Prod.ext (sub_eq_zero.mp e.2).symm (sub_eq_zero.mp e.1))
  intro x hx
  refine mem_filter.mpr ⟨sub hx,?_⟩
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> unfold through u <;> dsimp <;> ring

theorem triple_active {A : Finset Point} (h : IsGC 7 A)
    {K : Finset (Finset Point)} (k : DenseFamily A K)
    {a : Finset Point} (la : IsLine A a) (rich : 3 ≤ (a ∩ (A \ K.biUnion id)).card) :
    ∃ x ∈ A \ K.biUnion id, ∃ S, IsCover A x S ∧ K ⊆ S ∧ a ∈ S := by
  let M := A \ K.biUnion id
  have size : M.card = 6 := by unfold M; rw [card_sdiff_of_subset k.sub,h.1,k.2.2]
  let V := M \ a
  have cnt := card_sdiff_add_card_inter M a
  rw [inter_comm] at cnt
  by_cases enough : 2 ≤ V.card
  · obtain ⟨C,cs,sz⟩ := exists_subset_card_eq enough
    obtain ⟨b,lb,cb⟩ := line_pair (cs.trans (sdiff_subset.trans sdiff_subset)) sz
    refine five_more h k la lb ?_
    have sub : (a ∩ M) ∪ C ⊆ (a ∪ b) ∩ M := by
      refine union_subset (inter_subset_inter (subset_union_left) (Subset.refl M)) ?_
      exact fun y hy => mem_inter.mpr ⟨mem_union_right _ (cb hy),(mem_sdiff.mp (cs hy)).1⟩
    have dis : Disjoint (a ∩ M) C := sdiff_disjoint.symm.mono inter_subset_left cs
    have u := card_le_card sub
    rw [card_union_of_disjoint dis,sz] at u
    change 3 ≤ (a ∩ M).card at rich
    exact le_trans (by omega) u
  · refine five_more h k la la ?_
    rw [union_idempotent]
    unfold V at enough
    change 5 ≤ (a ∩ M).card
    omega

end
end OMA.S_g_gasca_maeztu_7

namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical


theorem active_four {A M : Finset Point} (h : IsGC 7 A)
    (K L : Finset (Finset Point)) (k : DenseFamily A K) (m : M = A \ K.biUnion id)
    (six : 4 ≤ L.card) (sub : ∀ a ∈ L, IsLine A a ∧ a.card = 7)
    (out : Disjoint L K)
    (sides : 3 ≤ (M.powerset.filter fun l => IsLine M l ∧ l.card = 3).card) :
    ∃ x ∈ M, ∃ S, IsCover A x S ∧ K ⊆ S ∧ ∃ a ∈ L, a ∈ S := by
  by_contra bad
  have no (a) (ha : a ∈ L) :
      ¬ ∃ x ∈ A \ K.biUnion id, ∃ S, IsCover A x S ∧ K ⊆ S ∧ a ∈ S := by
    rintro ⟨x,hx,S,hS,e,f⟩
    exact bad ⟨x,m.symm ▸ hx,S,hS,e,a,ha,f⟩
  have ms : M ⊆ A := by rw [m]; exact sdiff_subset
  have size : M.card = 6 := by rw [m,card_sdiff_of_subset k.sub,h.1,k.2.2]
  have hr (a) (ha : a ∈ L) : (a ∩ M).card = 2 := by
    have lt : (a ∩ M).card < 3 := by
      rw [m]
      exact lt_of_not_ge fun rich => no a ha (triple_active h k (sub _ ha).1 rich)
    have cover : a ∩ K.biUnion id ⊆ K.biUnion (fun t => a ∩ t) := by
      intro p hp
      obtain ⟨pl,pe⟩ := mem_inter.mp hp
      obtain ⟨t,ht,pt⟩ := mem_biUnion.mp pe
      exact mem_biUnion.mpr ⟨t,ht,mem_inter.mpr ⟨pl,pt⟩⟩
    have lim : (a ∩ K.biUnion id).card ≤ 5 := calc
      _ ≤ _ := card_le_card cover
      _ ≤ ∑ t ∈ K, (a ∩ t).card := card_biUnion_le
      _ ≤ ∑ _t ∈ K, 1 := sum_le_sum fun t ht =>
        (sub a ha).1.overlap (k.2.1 t ht) (fun eq => disjoint_left.mp out ha (eq.symm ▸ ht))
      _ = 5 := by simp [k.1]
    have eq : a \ K.biUnion id = a ∩ M := by
      rw [m]
      ext x
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun u => ⟨u.1,(sub _ ha).1.sub u.1,u.2⟩,fun u => ⟨u.1,u.2.2⟩⟩
    have e := card_sdiff_add_card_inter a (K.biUnion id)
    rw [eq,(sub a ha).2] at e
    omega
  obtain ⟨T,Tsub,Tsize⟩ := exists_subset_card_eq sides
  have ts (t) (ht : t ∈ T) : IsLine M t ∧ t.card = 3 := (mem_filter.mp (Tsub ht)).2
  have ht (t) (u : t ∈ T) : (t ∩ M).card = 3 := by
    rw [inter_eq_left.mpr (ts t u).1.sub,(ts t u).2]
  have crosshit (a) (ha : a ∈ L) (t) (u : t ∈ T) : (a ∩ t).card = 1 := by
    have am : IsLine M (a ∩ M) := by
      obtain ⟨v,hv,rfl⟩ := (sub a ha).1
      refine ⟨v,hv,?_⟩
      ext x
      simp only [lineSet,mem_inter,mem_filter]
      exact ⟨fun j => ⟨j.2,j.1.2⟩,fun j => ⟨⟨ms j.1,j.2⟩,j.1⟩⟩
    have neq : a ∩ M ≠ t := by
      intro eq
      have two := hr _ ha
      rw [eq,(ts t u).2] at two
      contradiction
    have ov := am.overlap (ts t u).1 neq
    rw [inter_assoc,inter_eq_right.mpr (ts t u).1.sub] at ov
    by_contra neq1
    have dis : Disjoint a t := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨v,hv,eq⟩ := (ts t u).1
    have inc : t ⊆ lineSet A v := by
      rw [eq]
      exact fun p hp => mem_filter.mpr ⟨ms (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    apply no _ ha
    refine five_more h k (sub a ha).1 ⟨v,hv,rfl⟩ ?_
    rw [← m]
    have cov : (a ∩ M) ∪ t ⊆ (a ∪ lineSet A v) ∩ M := by
      refine union_subset (inter_subset_inter subset_union_left (Subset.refl M)) ?_
      exact fun y hy => mem_inter.mpr ⟨mem_union_right _ (inc hy),(ts t u).1.sub hy⟩
    have lo := card_le_card cov
    rw [card_union_of_disjoint (dis.mono_left inter_subset_left),hr a ha,(ts t u).2] at lo
    exact lo
  let d (x : Point) := (L.filter fun l => x ∈ l).card
  let s (x : Point) := (T.filter fun l => x ∈ l).card
  have pw : ∀ x ∈ M, 2 * (d x * s x) ≤ 2 * d x + s x * (s x - 1) := by
    intro x hx
    have e : d x + 2 * s x ≤ 5 := FourFam.pencil size hx
      (fun a ha b hb => (sub a ha).1.overlap (sub b hb).1)
      (fun a ha b hb => (ts a ha).1.overlap (ts b hb).1)
      (fun a ha b hb => (crosshit a ha b hb).le) hr ht
    generalize s x = i at *
    have lim : i ≤ 2 := by omega
    interval_cases i <;> norm_num
    omega
  have pairs : ∑ x ∈ M, s x * (s x - 1) ≤ 6 := by
    unfold s
    have b := FourFam.ordered (fun a ha => (ts a ha).1.sub)
      (fun a ha b hb => (ts a ha).1.overlap (ts b hb).1)
    rw [Tsize] at b
    exact le_trans (Nat.le_add_right ..) b
  have dt : ∑ x ∈ M, d x = L.card * 2 := by
    unfold d
    rw [FourFam.occ,sum_congr rfl hr,sum_const,smul_eq_mul]
  have tot : ∑ x ∈ M, d x * s x = T.card * L.card := by
    unfold s
    simp only [card_filter,mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm,← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun t u => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (ts t u).1.sub]
    unfold d
    rw [FourFam.occ,sum_congr rfl (fun a ha => crosshit a ha t u),sum_const,smul_eq_mul,mul_one]
  have z := sum_le_sum pw
  rw [← mul_sum,sum_add_distrib,← mul_sum,dt,tot,Tsize] at z
  omega


end
end OMA.S_g_gasca_maeztu_7

namespace FourFam
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem blocked {X : Finset Point} (gc : IsGC 7 X)
    {G : Finset (Finset (Finset Point))} {D K : Finset (Finset Point)}
    (g : G.card = 4) (dg : D ∈ G) (kg : K ∈ G) (dk : D ≠ K)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (full : ∀ R ∈ G, DenseFamily X R)
    {a b : Finset Point} {x p : Point} {S : Finset (Finset Point)}
    (ad : a ∈ D) (bd : b ∈ D) (ab : a ≠ b) (pa : p ∈ a) (pb : p ∈ b)
    (pk : p ∈ K.biUnion id) (xm : x ∈ X \ K.biUnion id)
    (cov : IsCover X x S) (ks : K ⊆ S) : a ∉ S := by
  obtain ⟨E,he,F,hf,ef⟩ := one_lt_card.mp (show 1 < ((G.erase K).erase D).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨dk,dg⟩),card_erase_of_mem kg,g]
    decide)
  simp only [mem_erase] at he hf
  obtain ⟨ed,ek,eg⟩ := he
  obtain ⟨fd,fk,fg⟩ := hf
  have px := (full K kg).sub pk
  obtain ⟨Q,qg,dq,kq,pq⟩ : ∃ Q ∈ G, D ≠ Q ∧ K ≠ Q ∧ p ∈ Q.biUnion id := by
    by_cases pe : p ∈ E.biUnion id
    · exact ⟨E,eg,ed.symm,ek.symm,pe⟩
    exact ⟨F,fg,fd.symm,fk.symm,lives (sep E eg F fg ef).2 (mem_sdiff.mpr ⟨px,pe⟩)⟩
  exact double_unused gc (full D dg) (full Q qg) (full K kg)
    (sep D dg Q qg dq).1 (sep D dg Q qg dq).2 (sep D dg K kg dk).1
    ad bd ab pa pb pq pk (lives (sep K kg D dg dk.symm).2 xm)
    (lives (sep K kg Q qg kq).2 xm) cov ks

end FourFam

open Finset OMA.S_g_gasca_maeztu_7 FourFam
open scoped Classical

theorem FourFam.no_two_doubles : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro X gc line M G g fam sep D dg E eg K kg de dk ek sides
    a ad b bd ab sa sb c ce d ee cd sc sd p pa pb pk q qc qd qk
  have full (R) (hR : R ∈ G) : DenseFamily X R := by
    obtain ⟨rl,w,rc⟩ := fam R hR
    exact ⟨w,rl,rc⟩
  have l1 : ({a,b} : Finset _) ⊆ D := insert_subset ad (singleton_subset_iff.mpr bd)
  have l2 : ({c,d} : Finset _) ⊆ E := insert_subset ce (singleton_subset_iff.mpr ee)
  let U : Finset (Finset Point) := {a,b} ∪ {c,d}
  have sz : 4 ≤ U.card := by
    unfold U
    rw [card_union_of_disjoint ((sep D dg E eg de).1.mono l1 l2)]
    simp [ab,cd]
  have uk : Disjoint U K := disjoint_union_left.mpr
    ⟨(sep D dg K kg dk).1.mono_left l1, (sep E eg K kg ek).1.mono_left l2⟩
  have lines (l) (hl : l ∈ U) : IsLine X l ∧ l.card = 7 := by
    simp only [U,mem_union,mem_insert,mem_singleton] at hl
    rcases hl with (rfl|rfl)|(rfl|rfl)
    · exact ⟨(full D dg).2.1 _ ad,sa⟩
    · exact ⟨(full D dg).2.1 _ bd,sb⟩
    · exact ⟨(full E eg).2.1 _ ce,sc⟩
    · exact ⟨(full E eg).2.1 _ ee,sd⟩
  obtain ⟨x,xm,S,cov,ks,l,lu,ls⟩ := active_four (M := M K) gc K U (full K kg) rfl
    sz lines uk sides
  simp only [U,mem_union,mem_insert,mem_singleton] at lu
  rcases lu with (rfl|rfl)|(rfl|rfl)
  · exact blocked gc g dg kg dk sep full ad bd ab pa pb pk xm cov ks ls
  · exact blocked gc g dg kg dk sep full bd ad ab.symm pb pa pk xm cov ks ls
  · exact blocked gc g eg kg ek sep full ce ee cd qc qd qk xm cov ks ls
  · exact blocked gc g eg kg ek sep full ee ce cd.symm qd qc qk xm cov ks ls
end

section
open Finset
open scoped Classical
namespace FourFam
variable {α : Type} [DecidableEq α]

/-- A disjoint pair uses both directed entries in the gap count. -/
theorem no_extra {L : Finset (Finset α)}
    (gaps : (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2)
    {a b c d : Finset α} (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b)
    (gap : Disjoint a b) (hc : c ∈ L) (hd : d ∈ L) (cd : c ≠ d)
    (ca : c ≠ a) (cb : c ≠ b) : (c ∩ d).Nonempty := by
  by_contra no
  have blocked : Disjoint c d := disjoint_left.mpr fun _ pc pd =>
    no ⟨_,mem_inter.mpr ⟨pc,pd⟩⟩
  let f (i : Finset α) := ((L.erase i).filter (Disjoint i)).card
  have p : 1 ≤ f a := card_pos.mpr
    ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨ab.symm,hb⟩,gap⟩⟩
  have q : 1 ≤ f b := card_pos.mpr
    ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨ab,ha⟩,gap.symm⟩⟩
  have r : 1 ≤ f c := card_pos.mpr
    ⟨d,mem_filter.mpr ⟨mem_erase.mpr ⟨cd.symm,hd⟩,blocked⟩⟩
  have ble : b ∈ L.erase a := mem_erase.mpr ⟨ab.symm,hb⟩
  have cle : c ∈ (L.erase a).erase b :=
    mem_erase.mpr ⟨cb,mem_erase.mpr ⟨ca,hc⟩⟩
  have u := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) cle
  change (∑ a ∈ L, f a) ≤ 2 at gaps
  rw [← sum_erase_add L f ha,← sum_erase_add (L.erase a) f ble] at gaps
  omega

/-- Every other pair determines a unique missed family containing neither line. -/
theorem edge_assignment {X : Finset α} {G : Finset (Finset (Finset α))}
    {L : Finset (Finset α)}
    (sub : ∀ a ∈ L, a ⊆ X)
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (core : ∀ x ∈ X \ G.biUnion (fun R => X \ R.biUnion id), (L.filter fun l => x ∈ l).card ≤ 1)
    (gaps : (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2)
    {a b c d : Finset α} (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b)
    (gap : Disjoint a b) (hc : c ∈ L) (hd : d ∈ L) (cd : c ≠ d)
    (ca : c ≠ a) (cb : c ≠ b) :
    ∃! R, R ∈ G ∧ c ∉ R ∧ d ∉ R ∧ (c ∩ d ∩ (X \ R.biUnion id)).Nonempty := by
  obtain ⟨p,hp⟩ := no_extra gaps ha hb ab gap hc hd cd ca cb
  obtain ⟨pc,pd⟩ := mem_inter.mp hp
  have out : p ∈ G.biUnion (fun R => X \ R.biUnion id) := by
    by_contra h
    have le := core p (mem_sdiff.mpr ⟨sub c hc pc,h⟩)
    exact cd (card_le_one.mp le c (mem_filter.mpr ⟨hc,pc⟩) d (mem_filter.mpr ⟨hd,pd⟩))
  obtain ⟨R,hr,pr⟩ := mem_biUnion.mp out
  have pn := (mem_sdiff.mp pr).2
  refine ⟨R,⟨hr,fun cr => pn (mem_biUnion.mpr ⟨c,cr,pc⟩),
    fun dr => pn (mem_biUnion.mpr ⟨d,dr,pd⟩),p,mem_inter.mpr ⟨hp,pr⟩⟩,?_⟩
  rintro Q ⟨hq,_,_,q,hq'⟩
  obtain ⟨h,pq⟩ := mem_inter.mp hq'
  have eq := card_le_one.mp (mr c hc d hd cd) q h p hp
  subst q
  by_contra ne
  exact disjoint_left.mp (sep Q hq R hr ne) pq pr


/-- Degree of one vertex in a missed-family intersection graph, without double-counting
a pair when several lines pass through the same node. -/
theorem local_degree {L : Finset (Finset α)} {a M : Finset α} (ha : a ∈ L)
    (mr : ∀ b ∈ L, b ≠ a → (b ∩ a).card ≤ 1) :
    ((L.erase a).filter fun b => (b ∩ (a ∩ M)).Nonempty).card =
      ∑ x ∈ a ∩ M, ((L.filter fun l => x ∈ l).card - 1) := by
  have eq : (∑ x ∈ a ∩ M, ((L.filter fun l => x ∈ l).card - 1)) =
      ∑ b ∈ L.erase a, (b ∩ (a ∩ M)).card := by
    rw [← occ]
    refine sum_congr rfl fun x hx => ?_
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨ha,(mem_inter.mp hx).1⟩)]
  rw [eq,card_filter]
  refine sum_congr rfl fun b hb => ?_
  have lim : (b ∩ (a ∩ M)).card ≤ 1 :=
    (card_le_card (show b ∩ (a ∩ M) ⊆ b ∩ a by rw [← inter_assoc];exact inter_subset_left)).trans
      (mr b (mem_erase.mp hb).2 (mem_erase.mp hb).1)
  split
  · rename_i pos
    have := card_pos.mpr pos
    omega
  · rename_i empty
    exact Nat.eq_zero_of_not_pos (fun pos => empty (card_pos.mp pos)) |>.symm

theorem sum_degrees {L : Finset (Finset α)} {M : Finset α}
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    (∑ a ∈ L, ((L.erase a).filter fun b => (b ∩ (a ∩ M)).Nonempty).card) =
      ∑ x ∈ M, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1) := by
  symm
  conv_lhs =>
    arg 2
    ext x
    lhs
    rw [card_filter]
  simp only [sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  exact (local_degree ha (fun b hb ne => mr b hb a ha ne)).symm

end FourFam
end

section
/-!
## Equality in the six-line intersection count

A single disjoint pair uses both units of slack in the ordered count.
Consequently each family attains its local bound and no two seven-node
lines meet in the twelve-node core. This also determines the incidence
counts when there are four outside lines, or five including a triple.
The counting argument builds on the preceding family reductions.
-/

open Finset
open scoped Classical
namespace FourFam
variable {α : Type} [DecidableEq α]

theorem two_max {D L : Finset (Finset α)}
    (dense : (D.biUnion id).card = 30) (per : (∑ a ∈ D, a.card) ≤ 31)
    (gaps : (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2) :
    (L ∩ D).card ≤ 2 := by
  have no (a b c : Finset α) (ad : a ∈ D) (bd : b ∈ D) (cd : c ∈ D)
      (ba : b ≠ a) (ca : c ≠ a) (bc : b ≠ c)
      (one : ¬ Disjoint a b) (two : ¬ Disjoint a c) : False := by
    have cc : c ∈ D.erase b := mem_erase.mpr ⟨bc.symm,cd⟩
    have p := paid ad bd ba.symm (not_disjoint_iff_nonempty_inter.mp one)
    have q := paid (mem_erase.mpr ⟨ba.symm,ad⟩) cc ca.symm (not_disjoint_iff_nonempty_inter.mp two)
    have er := sum_erase_add D card bd
    have ec := sum_erase_add (D.erase b) card cc
    have lim : (((D.erase b).erase c).biUnion id).card ≤
        ∑ t ∈ (D.erase b).erase c, t.card := card_biUnion_le
    omega
  by_contra! bad
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (L ∩ D).card by omega)
  have step : 1 < ((L ∩ D).erase a).card := by rw [card_erase_of_mem ha];omega
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp step
  obtain ⟨ba,hb⟩ := mem_erase.mp hb
  obtain ⟨ca,hc⟩ := mem_erase.mp hc
  obtain ⟨al,ad⟩ := mem_inter.mp ha
  obtain ⟨bl,bd⟩ := mem_inter.mp hb
  obtain ⟨cl,cd⟩ := mem_inter.mp hc
  have flat (i j k : Finset α) (hi : i ∈ L) (hj : j ∈ L) (hk : k ∈ L)
      (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (dis : Disjoint i j) : ¬ Disjoint i k := by
    intro dis'
    have big : 1 < ((L.erase i).filter (Disjoint i)).card := one_lt_card.mpr
      ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨ij.symm,hj⟩,dis⟩,
       k,mem_filter.mpr ⟨mem_erase.mpr ⟨ik.symm,hk⟩,dis'⟩,jk⟩
    have pos : 0 < ((L.erase j).filter (Disjoint j)).card := card_pos.mpr
      ⟨i,mem_filter.mpr ⟨mem_erase.mpr ⟨ij,hi⟩,dis.symm⟩⟩
    have h := single_le_sum (f := fun l => ((L.erase l).filter (Disjoint l)).card)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ij.symm,hj⟩ : j ∈ L.erase i)
    rw [← sum_erase_add L _ hi] at gaps
    omega
  by_cases ab : Disjoint a b
  · exact no c a b cd ad bd ca.symm bc ba.symm
      (fun h => flat a b c al bl cl ba.symm ca.symm bc ab h.symm)
      (fun h => flat b a c bl al cl ba bc ca.symm ab.symm h.symm)
  by_cases ac : Disjoint a c
  · exact no b a c bd ad cd ba.symm bc.symm ca.symm (fun h => ab h.symm)
      (fun h => flat c a b cl al bl ca bc.symm ba.symm ac.symm h.symm)
  exact no a b c ad bd cd ba ca bc ab ac

theorem sharp_bound {X : Finset α} {G : Finset (Finset (Finset α))} {L : Finset (Finset α)}
    (sub : ∀ a ∈ L, a ⊆ X)
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (g : G.card = 4) (M : Finset (Finset α) → Finset α)
    (ms : ∀ R ∈ G, M R ⊆ X)
    (dis : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (M R) (M Q))
    (incl : L ⊆ G.biUnion id)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (two : ∀ R ∈ G, (L ∩ R).card ≤ 2)
    (pay : ∀ R ∈ G, 4 ≤ (L \ R).card →
      6 * (L \ R).card ≤ (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) + 20)
    (six : L.card = 6) {a b : Finset α} (ha : a ∈ L) (hb : b ∈ L)
    (ab : a ≠ b) (gap : Disjoint a b) :
    (∀ x ∈ X \ G.biUnion M, (L.filter fun l => x ∈ l).card ≤ 1) ∧
    ∀ R ∈ G, (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card *
      (((L \ R).filter fun l => x ∈ l).card - 1)) + 20 = 6 * (L \ R).card := by
  have dj : (G : Set (Finset (Finset α))).PairwiseDisjoint (fun R => L ∩ R) := by
    intro R hR Q hQ ne
    exact (sep R hR Q hQ ne).mono inter_subset_right inter_subset_right
  have cover : G.biUnion (fun R => L ∩ R) = L := by
    apply Subset.antisymm (biUnion_subset.mpr fun _ _ => inter_subset_left)
    intro a ha
    obtain ⟨R,hr,ar⟩ := mem_biUnion.mp (incl ha)
    exact mem_biUnion.mpr ⟨R,hr,mem_inter.mpr ⟨ha,ar⟩⟩
  have num : L.card = ∑ R ∈ G, (L ∩ R).card := by
    simpa only [cover] using (card_biUnion dj)
  have pw (R) (hr : R ∈ G) : 6 * L.card ≤
      (∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) + 20 + 6 * (L ∩ R).card := by
    have k := card_sdiff_add_card_inter L R
    have costle : (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) ≤ ∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1) := by
      refine sum_le_sum fun x _ => ?_
      have less : ((L \ R).filter fun l => x ∈ l).card ≤ (L.filter fun l => x ∈ l).card :=
        card_le_card (filter_subset_filter _ sdiff_subset)
      exact Nat.mul_le_mul less (Nat.sub_le_sub_right less _)
    by_cases many : 4 ≤ (L \ R).card
    · have p := pay R hr many
      omega
    · omega
  have t := sum_le_sum pw
  rw [sum_const,smul_eq_mul,g,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,g,← mul_sum,← num] at t
  have msub : G.biUnion M ⊆ X := biUnion_subset.mpr ms
  have low := sum_le_sum_of_subset (f := fun x => (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) msub
  rw [sum_biUnion (show (G : Set _).PairwiseDisjoint M from dis)] at low
  have upper := ordered sub mr

  have owed : 2 ≤ (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) := by
    let f (a : Finset α) := ((L.erase a).filter (Disjoint a)).card
    have p : 1 ≤ f a := card_pos.mpr
      ⟨b,mem_filter.mpr ⟨mem_erase.mpr ⟨ab.symm,hb⟩,gap⟩⟩
    have q : 1 ≤ f b := card_pos.mpr
      ⟨a,mem_filter.mpr ⟨mem_erase.mpr ⟨ab,ha⟩,gap.symm⟩⟩
    have u := single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨ab.symm,hb⟩ : b ∈ L.erase a)
    change 2 ≤ ∑ a ∈ L, f a
    rw [← sum_erase_add L f ha]
    omega
  rw [six] at upper t
  have whole : (∑ x ∈ X, (L.filter fun l => x ∈ l).card *
      ((L.filter fun l => x ∈ l).card - 1)) = 28 := by omega
  constructor
  · intro x hx
    have bound := single_le_sum (f := fun x => (L.filter fun l => x ∈ l).card *
        ((L.filter fun l => x ∈ l).card - 1)) (fun _ _ => Nat.zero_le _) hx
    have eq := sum_sdiff msub (f := fun x => (L.filter fun l => x ∈ l).card *
        ((L.filter fun l => x ∈ l).card - 1))
    rw [sum_biUnion (show (G : Set _).PairwiseDisjoint M from dis)] at eq
    by_contra! big
    have z := Nat.mul_le_mul big (show 1 ≤ (L.filter fun l => x ∈ l).card - 1 by omega)
    omega
  intro R hr
  have one := pw R hr
  have exactR : 6 * L.card =
      (∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) +
      20 + 6 * (L ∩ R).card := by
    by_contra bad
    have v := sum_lt_sum pw ⟨R,hr,lt_of_le_of_ne one bad⟩
    rw [sum_const,smul_eq_mul,g,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,g,← mul_sum,← num,six] at v
    omega
  have eq := card_sdiff_add_card_inter L R
  have weak : (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card *
      (((L \ R).filter fun l => x ∈ l).card - 1)) ≤
      ∑ x ∈ M R, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1) := by
    refine sum_le_sum fun x _ => ?_
    have less : ((L \ R).filter fun l => x ∈ l).card ≤ (L.filter fun l => x ∈ l).card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    exact Nat.mul_le_mul less (Nat.sub_le_sub_right less _)
  have due := pay R hr (by have := two R hr; omega)
  omega

end FourFam
namespace FourFam
open Finset
variable {α : Type} [DecidableEq α]

theorem sharp_total {R : Finset (Finset α)} {M : Finset α}
    (six : M.card = 6)
    (budget : (∑ x ∈ M, (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1))
      + 20 ≤ 6 * R.card) :
    (∑ a ∈ R, (a ∩ M).card) + 4 ≤ 3 * R.card ∧
    ((∑ a ∈ R, (a ∩ M).card) + 4 = 3 * R.card →
      ∀ x ∈ M, 1 ≤ (R.filter fun l => x ∈ l).card ∧ (R.filter fun l => x ∈ l).card ≤ 2) := by
  let d (x : α) := (R.filter fun l => x ∈ l).card
  have pw : ∀ x ∈ M, 2*d x ≤ d x * (d x - 1) + 2 := by
    intro x _
    generalize d x = n
    by_cases small : n ≤ 2
    · interval_cases n <;> omega
    have g := Nat.mul_le_mul_left n (show 2 ≤ n-1 by omega)
    omega
  change (∑ x ∈ M, d x * (d x - 1)) + 20 ≤ 6 * R.card at budget
  rw [← occ]
  change (∑ x ∈ M, d x) + 4 ≤ 3 * R.card ∧ ((∑ x ∈ M, d x) + 4 = 3 * R.card →
    ∀ x ∈ M, 1 ≤ d x ∧ d x ≤ 2)
  constructor
  · have s := sum_le_sum pw
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at s
    omega
  intro tight x hx
  by_contra bad
  have strict : 2*d x < d x * (d x - 1) + 2 := by
    by_cases small : d x ≤ 2
    · have z : d x = 0 := by omega
      simp [z]
    have g := Nat.mul_le_mul_left (d x) (show 2 ≤ d x-1 by omega)
    omega
  have s := sum_lt_sum pw ⟨x,hx,strict⟩
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at s
  omega

theorem sharp_four {R : Finset (Finset α)} {M : Finset α}
    (six : M.card = 6) (four : R.card = 4)
    (hr : ∀ a ∈ R, 2 ≤ (a ∩ M).card)
    (budget : (∑ x ∈ M, (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1))
      ≤ 4) :
    (∀ a ∈ R, (a ∩ M).card = 2) ∧
    (∀ x ∈ M, 1 ≤ (R.filter fun l => x ∈ l).card ∧ (R.filter fun l => x ∈ l).card ≤ 2) := by
  obtain ⟨upper,eq⟩ := sharp_total (R := R) six (by omega)
  have lower : (∑ _a ∈ R, 2) ≤ ∑ a ∈ R, (a ∩ M).card := sum_le_sum hr
  rw [sum_const,smul_eq_mul] at lower
  refine ⟨?_,eq (by omega)⟩
  intro a ha
  by_contra ne
  have := hr a ha
  have s : (∑ _a ∈ R, 2) < ∑ a ∈ R, (a ∩ M).card := sum_lt_sum hr ⟨a,ha,by omega⟩
  rw [sum_const,smul_eq_mul] at s
  omega

theorem sharp_five_rich {R : Finset (Finset α)} {M : Finset α}
    (six : M.card = 6) (five : R.card = 5)
    (hr : ∀ a ∈ R, 2 ≤ (a ∩ M).card)
    (budget : (∑ x ∈ M, (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1))
      ≤ 10) {a : Finset α} (ha : a ∈ R) (rich : 3 ≤ (a ∩ M).card) :
    (a ∩ M).card = 3 ∧ (∀ b ∈ R, b ≠ a → (b ∩ M).card = 2) ∧
    (∀ x ∈ M, 1 ≤ (R.filter fun l => x ∈ l).card ∧ (R.filter fun l => x ∈ l).card ≤ 2) := by
  obtain ⟨upper,eq⟩ := sharp_total (R := R) six (by omega)
  have lower : (∑ _b ∈ R.erase a, 2) ≤ ∑ b ∈ R.erase a, (b ∩ M).card :=
    sum_le_sum fun b hb => hr b (mem_erase.mp hb).2
  rw [sum_const,smul_eq_mul,card_erase_of_mem ha,five] at lower
  have total := add_sum_erase R (fun b => (b ∩ M).card) ha
  refine ⟨by omega,?_,eq (by omega)⟩
  intro b hb ne
  by_contra diff
  have := hr b hb
  have s : (∑ _b ∈ R.erase a, 2) < ∑ b ∈ R.erase a, (b ∩ M).card :=
    sum_lt_sum (fun b hb => hr b (mem_erase.mp hb).2) ⟨b,mem_erase.mpr ⟨ne,hb⟩,by omega⟩
  rw [sum_const,smul_eq_mul,card_erase_of_mem ha,five] at s
  omega


end FourFam
namespace FourFam
open Finset
variable {α : Type} [DecidableEq α]

theorem sharp_five_pairs {R T : Finset (Finset α)} {M : Finset α}
    (six : M.card = 6) (five : R.card = 5)
    (mr : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (mt : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (both : ∀ a ∈ R, ∀ b ∈ T, (a ∩ b).card ≤ 1)
    (hr : ∀ a ∈ R, (a ∩ M).card = 2)
    (ht : ∀ a ∈ T, (a ∩ M).card = 3)
    (sides : 3 ≤ T.card)
    (budget : (∑ x ∈ M, (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1))
      ≤ 10) :
    T.card = 3 ∧
    (M.filter fun x => (R.filter fun l => x ∈ l).card = 3).card = 1 ∧
    ∀ x ∈ M, let d := (R.filter fun l => x ∈ l).card
             let s := (T.filter fun l => x ∈ l).card
             (d = 1 ∧ s = 2) ∨ (d = 2 ∧ s = 1) ∨ (d = 3 ∧ s = 1) := by
  let d (x : α) := (R.filter fun l => x ∈ l).card
  let s (x : α) := (T.filter fun l => x ∈ l).card
  have pencil' : ∀ x ∈ M, d x + 2 * s x ≤ 5 := fun _ hx =>
    pencil six hx mr mt both hr ht
  have pw : ∀ x ∈ M, 4 * d x + 2 * s x ≤ d x * (d x - 1) + 8 := by
    intro x hx
    have u := pencil' x hx
    generalize d x = i at *
    have lim : i ≤ 5 := by omega
    interval_cases i <;> omega
  have dt : ∑ x ∈ M, d x = 10 := by
    unfold d
    rw [occ,sum_congr rfl hr,sum_const,smul_eq_mul,five]
  have st : ∑ x ∈ M, s x = T.card * 3 := by
    unfold s
    rw [occ,sum_congr rfl ht,sum_const,smul_eq_mul]
  change (∑ x ∈ M, d x * (d x - 1)) ≤ 10 at budget
  have tot := sum_le_sum pw
  rw [sum_add_distrib,← mul_sum,← mul_sum,st,dt,sum_add_distrib,sum_const,smul_eq_mul,six] at tot
  have three : T.card = 3 := by omega
  have pt : ∀ x ∈ M, (d x = 1 ∧ s x = 2) ∨ (d x = 2 ∧ s x = 1) ∨
      (d x = 3 ∧ s x = 1) := by
    intro x hx
    by_contra bad
    have sharp : 4 * d x + 2 * s x < d x * (d x - 1) + 8 := by
      have u := pencil' x hx
      generalize d x = i at *
      have lim : i ≤ 5 := by omega
      interval_cases i <;> omega
    have less := sum_lt_sum pw ⟨x,hx,sharp⟩
    rw [sum_add_distrib,← mul_sum,← mul_sum,st,dt,sum_add_distrib,sum_const,smul_eq_mul,six] at less
    omega
  refine ⟨three,?_,pt⟩
  change (M.filter fun x => d x = 3).card = 1
  have eq : ∀ x ∈ M, d x + s x = 3 + if d x = 3 then 1 else 0 := by
    intro x hx
    have u := pt x hx
    split <;> omega
  have cnt := sum_congr rfl eq
  rw [sum_add_distrib,dt,st,three,sum_add_distrib,sum_const,smul_eq_mul,six,← card_filter] at cnt
  omega


end FourFam

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
open Finset OMA.S_g_gasca_maeztu_7 FourFam
open scoped Classical
def H1 : Prop :=
  ∀ X : Finset (ℝ × ℝ), IsGC 7 X →
    let line := fun Y l : Finset (ℝ × ℝ) => ∃ u : ℝ × ℝ × ℝ,
      (u.1 ≠ 0 ∨ u.2.1 ≠ 0) ∧ l = Y.filter fun p => u.1*p.1 + u.2.1*p.2 + u.2.2 = 0
    (∀ l, line X l → l.card ≤ 7) →
    (∀ a b c, line X a → line X b → line X c → a.card = 7 → b.card = 7 → c.card = 7 →
      Disjoint a b → Disjoint a c → ¬ Disjoint b c) →
    (∀ D : Finset (Finset (ℝ × ℝ)), (∀ l ∈ D, line X l) → D.card ≤ 4 → (D.biUnion id).card ≤ 25) →
    let M := fun R : Finset (Finset (ℝ × ℝ)) => X \ R.biUnion id
    ∀ G : Finset (Finset (Finset (ℝ × ℝ))), G.card = 4 →
      (∀ R, R ∈ G ↔ (∀ l ∈ R, line X l) ∧ R.card = 5 ∧ (R.biUnion id).card = 30) →
      (∀ R ∈ G, ∀ l ∈ R, 5 ≤ (l \ (R.erase l).biUnion id).card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q ∧ Disjoint (M R) (M Q)) →
      (∀ R ∈ G, IsGC 2 (M R) ∧ (∀ l, line X l → (l ∩ M R).card ≤ 3) ∧
        (let T := (M R).powerset.filter fun l => line (M R) l ∧ l.card = 3
         3 ≤ T.card ∧ T.card ≤ 4) ∧
        ∀ x ∈ M R, ∀ S : Finset (Finset (ℝ × ℝ)), S.card = 7 →
          (∀ l ∈ S, line X l) → S.biUnion id = X.erase x → R ⊆ S) →
      let Z := X \ G.biUnion M
      Z.card = 12 →
      (∀ l, line X l → (l ∩ Z).card + (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card) →
      (∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
        (∑ x ∈ Q.biUnion id, ((R.filter fun l => x ∈ l).card - 1)) +
        (∑ x ∈ R.biUnion id, ((Q.filter fun l => x ∈ l).card - 1)) +
        ((R ×ˢ Q).filter fun p => Disjoint p.1 p.2).card = 1) →
      (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 123 →
      (∀ R ∈ G, (∑ l ∈ R, l.card) ≤ 31) → let L := (G.biUnion id).filter fun l => l.card = 7
      (∀ l, line X l → l.card = 7 → l ∈ L) →
      L.card = 6 →
      (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2 →
      (∀ K ∈ G, ¬ Disjoint L K) →
      (∃ D ∈ G, ∃ a ∈ L ∩ D, ∃ b ∈ L ∩ D, a ≠ b ∧ Disjoint a b) →
      (∀ x ∈ Z, (L.filter fun l => x ∈ l).card ≤ 1) →
      (∀ R ∈ G, 1 ≤ (L ∩ R).card ∧ (L ∩ R).card ≤ 2 ∧
        let U := L \ R
        let W := M R
        (∑ x ∈ W, (U.filter fun l => x ∈ l).card * ((U.filter fun l => x ∈ l).card - 1)) + 20 = 6 * U.card ∧
        (∀ a ∈ U, 2 ≤ (a ∩ W).card) ∧
        (U.card = 4 → (∀ a ∈ U, (a ∩ W).card = 2) ∧
          (∀ x ∈ W, 1 ≤ (U.filter fun l => x ∈ l).card ∧ (U.filter fun l => x ∈ l).card ≤ 2)) ∧
        (U.card = 5 → ∀ a ∈ U, 3 ≤ (a ∩ W).card →
          (a ∩ W).card = 3 ∧ (∀ b ∈ U, b ≠ a → (b ∩ W).card = 2) ∧
          (∀ x ∈ W, 1 ≤ (U.filter fun l => x ∈ l).card ∧ (U.filter fun l => x ∈ l).card ≤ 2)) ∧
        (U.card = 5 → (∀ a ∈ U, (a ∩ W).card = 2) →
         let T := W.powerset.filter fun l => line W l ∧ l.card = 3
         T.card = 3 ∧
         (W.filter fun x => (U.filter fun l => x ∈ l).card = 3).card = 1 ∧
         ∀ x ∈ W, let d := (U.filter fun l => x ∈ l).card
                  let s := (T.filter fun l => x ∈ l).card
                  (d = 1 ∧ s = 2) ∨ (d = 2 ∧ s = 1) ∨ (d = 3 ∧ s = 1))) → False

theorem main : H1 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro rest X gc line cap flat low M G g fam priv sep small Z zs lim pair total per L all six gaps repr bad
  have meet : ∀ Y l t, line Y l → line Y t → l ≠ t → (l ∩ t).card ≤ 1 := by
    rintro Y l t ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ne
    apply card_le_one.mpr
    intro x hx y hy
    by_contra dif
    simp only [mem_inter, mem_filter] at hx hy
    apply ne
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ =>
      ⟨OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := u) (v := v) (z := z)
        hu dif hx.1.2 hy.1.2 hx.2.2 hy.2.2,
       OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1.transfer (u := v) (v := u) (z := z)
        hv dif hx.2.2 hy.2.2 hx.1.2 hy.1.2⟩
  have subset (a) (ha : line X a) : a ⊆ X := by
    obtain ⟨_,_,rfl⟩ := ha
    exact filter_subset _ _
  have lines (a) (ha : a ∈ L) : line X a ∧ a.card = 7 := by
    obtain ⟨mem,sz⟩ := mem_filter.mp ha
    obtain ⟨R,hR,ar⟩ := mem_biUnion.mp mem
    exact ⟨((fam R).mp hR).1 a ar,sz⟩


  have sub (a) (ha : a ∈ L) := subset _ (lines a ha).1
  have two (R) (hr : R ∈ G) := two_max (D := R) ((fam R).mp hr).2.2 (per R hr) gaps
  apply rest X gc cap flat low G g fam priv sep small zs lim pair total per all six gaps repr bad
  all_goals
    obtain ⟨D,_,a,ha,b,hb,ab,no⟩ := bad
    have billed (R) (hR : R ∈ G) (many : 4 ≤ (L \ R).card) :=
      pay meet gc.1 lines ((fam R).mp hR).1 ((fam R).mp hR).2.1 ((fam R).mp hR).2.2
        (small R hR).2.2.1.1 many
    obtain ⟨core,exactCost⟩ := sharp_bound sub
      (fun a ha b hb ne => meet X a b (lines a ha).1 (lines b hb).1 ne)
      g M (fun _ _ => sdiff_subset) (fun R hr Q hq ne => (sep R hr Q hq ne).2)
      (filter_subset _ _) (fun R hr Q hq ne => (sep R hr Q hq ne).1)
      two billed six (mem_inter.mp ha).1 (mem_inter.mp hb).1 ab no
  · exact core
  intro R hR
  have pos : 1 ≤ (L ∩ R).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (repr R hR))
  obtain ⟨rl,width,full⟩ := (fam R).mp hR
  let W := M R
  have size : W.card = 6 := by
    have incl : R.biUnion id ⊆ X := biUnion_subset.mpr fun l hl => subset _ (rl l hl)
    unfold W M
    rw [card_sdiff_of_subset incl,gc.1,full]
  have belongs (a) (ha : a ∈ L \ R) := lines a (mem_sdiff.mp ha).1
  have hit (a) (ha : a ∈ L \ R) : 2 ≤ (a ∩ W).card := by
    have eq : a ∩ W = a \ R.biUnion id := by
      ext p
      simp only [W,M,mem_inter,mem_sdiff]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,subset _ (belongs a ha).1 h.1,h.2⟩⟩
    have count : (a ∩ R.biUnion id).card ≤ 5 := by
      have cover : a ∩ R.biUnion id ⊆ R.biUnion (fun l => a ∩ l) := by
        intro p hp
        obtain ⟨pa,pu⟩ := mem_inter.mp hp
        obtain ⟨l,hl,pl⟩ := mem_biUnion.mp pu
        exact mem_biUnion.mpr ⟨l,hl,mem_inter.mpr ⟨pa,pl⟩⟩
      calc
        _ ≤ (R.biUnion (fun l => a ∩ l)).card := card_le_card cover
        _ ≤ ∑ l ∈ R, (a ∩ l).card := card_biUnion_le
        _ ≤ ∑ _l ∈ R, 1 := sum_le_sum fun l hl =>
          meet X a _ (belongs a ha).1 (rl l hl) (fun h => (mem_sdiff.mp ha).2 (h.symm ▸ hl))
        _ = 5 := by simp [width]
    have e := card_sdiff_add_card_inter a (R.biUnion id)
    rw [(belongs a ha).2] at e
    rw [eq]
    omega

  have c := exactCost R hR
  have eq4 {n k : ℕ} (h : n+20 = 6*k) (sz : k = 4) : n ≤ 4 := by omega
  have eq5 {n k : ℕ} (h : n+20 = 6*k) (sz : k = 5) : n ≤ 10 := by omega
  refine ⟨pos,two R hR,c,hit,
    (fun four => sharp_four size four hit (eq4 c four)),
    (fun five _ ha rich => sharp_five_rich size five hit (eq5 c five) ha rich),?_⟩
  intro five hr T
  have ts (b) (hb : b ∈ T) : line W b ∧ b.card = 3 := (mem_filter.mp hb).2
  have tw (b) (hb : b ∈ T) : b ⊆ W := mem_powerset.mp (mem_filter.mp hb).1
  refine sharp_five_pairs size five (fun i hi j hj ne =>
      meet X _ _ (belongs i hi).1 (belongs j hj).1 ne)
    (fun i hi j hj ne => meet W _ _ (ts i hi).1 (ts j hj).1 ne)
    ?_ hr ?_ (small R hR).2.2.1.1 (eq5 c five)
  · intro i hi j hj
    have iw : line W (i ∩ W) := by
      obtain ⟨u,hu,e⟩ := (belongs i hi).1
      refine ⟨u,hu,?_⟩
      rw [e]
      ext z
      simp only [mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sdiff_subset h.1,h.2⟩,h.1⟩⟩
    have ne : i ∩ W ≠ j := by
      intro eq
      have h := hr i hi
      rw [eq,(ts j hj).2] at h
      contradiction
    have m := meet W _ _ iw (ts j hj).1 ne
    rwa [inter_assoc,inter_eq_right.mpr (tw j hj)] at m
  · intro i hi
    rw [inter_eq_left.mpr (tw i hi),(ts i hi).2]

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
end

section
namespace FourFam
open Finset
variable {α : Type} [DecidableEq α]

theorem triangle {M a b c : Finset α} (size : M.card = 6)
    (am : a ⊆ M) (bm : b ⊆ M) (cm : c ⊆ M)
    (sa : a.card = 3) (sb : b.card = 3) (sc : c.card = 3)
    (ab : (a ∩ b).card ≤ 1) (ac : (a ∩ c).card ≤ 1) (bc : (b ∩ c).card ≤ 1) :
    (a ∩ b).card = 1 ∧ (a ∩ c).card = 1 ∧ (b ∩ c).card = 1 ∧
    (a ∩ b ∩ c).card = 0 ∧ a ∪ b ∪ c = M := by
  have t := card_union_add_card_inter a b
  have u := card_union_add_card_inter (a ∪ b) c
  rw [union_inter_distrib_right] at u
  have v := card_union_add_card_inter (a ∩ c) (b ∩ c)
  have eq : (a ∩ c) ∩ (b ∩ c) = a ∩ b ∩ c := by
    ext x
    simp only [mem_inter]
    tauto
  rw [eq] at v
  have sub := union_subset (union_subset am bm) cm
  have bound := card_le_card sub
  exact ⟨by omega, by omega, by omega, by omega, eq_of_subset_of_card_le sub (by omega)⟩

end FourFam
end

section
namespace FourFam
open Finset

/- The node labels restart at each missed set. The three chosen
sides have node sets 013, 024 and 125. A two-point trace cannot
use a pair on one of those sides. If there is a three-point trace,
choose it as the first side. -/

/-- The six possible ordinary traces and the designated three-point trace. -/
def pattern : Fin 7 → Finset (Fin 6) :=
  ![{0,5},{1,4},{2,3},{3,4},{3,5},{4,5},{0,1,3}]

end FourFam
end

section
open Finset
open scoped Classical
namespace FourFam
variable {α : Type} [DecidableEq α]


/-- Number the families and their seven-node carriers so the disjoint pair
is 01, the other pair is 23, and the two remaining carriers are 4 and 5. -/
theorem label {G : Finset (Finset (Finset α))} {L : Finset (Finset α)}
    (g : G.card = 4) (six : L.card = 6) (incl : L ⊆ G.biUnion id)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (size : ∀ R ∈ G, 1 ≤ (L ∩ R).card ∧ (L ∩ R).card ≤ 2)
    (bad : ∃ D ∈ G, ∃ a ∈ L ∩ D, ∃ b ∈ L ∩ D, a ≠ b ∧ Disjoint a b)
    {home : Fin 6 → Fin 4} (hm : home = ![0,0,1,1,2,3]) :
    ∃ (A : Fin 4 → Finset (Finset α)) (l : Fin 6 → Finset α),
      Function.Injective A ∧ Function.Injective l ∧
      univ.image A = G ∧ univ.image l = L ∧
      (∀ i k, l i ∈ A k ↔ home i = k) ∧ Disjoint (l 0) (l 1) := by
  obtain ⟨B,bg,a,ha,b,hb,ab,gap⟩ := bad
  obtain ⟨U,ug,V,vg,uv,us,vs⟩ := two_families g six incl (fun R hr => (size R hr).2)
  obtain ⟨C,cg,bc,cs⟩ : ∃ C ∈ G, B ≠ C ∧ (L ∩ C).card = 2 := by
    by_cases h : B = U
    · exact ⟨V,vg,h.symm ▸ uv,vs⟩
    · exact ⟨U,ug,h,us⟩
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp (show 1 < (L ∩ C).card by omega)
  obtain ⟨D,hD,E,hE,de⟩ := one_lt_card.mp (show 1 < ((G.erase B).erase C).card by
    rw [card_erase_of_mem (mem_erase.mpr ⟨bc.symm,cg⟩),card_erase_of_mem bg,g]
    decide)
  simp only [mem_erase] at hD hE
  obtain ⟨dc,db,dg⟩ := hD
  obtain ⟨ec,eb,eg⟩ := hE
  obtain ⟨e,he⟩ := card_pos.mp (size D dg).1
  obtain ⟨f,hf⟩ := card_pos.mp (size E eg).1
  let A : Fin 4 → Finset (Finset α) := ![B,C,D,E]
  let l : Fin 6 → Finset α := ![a,b,c,d,e,f]
  have ag (k) : A k ∈ G := by
    fin_cases k
    · exact bg
    · exact cg
    · exact dg
    · exact eg
  have ai : Function.Injective A := by
    intro i j eq
    fin_cases i <;> fin_cases j
    · rfl
    · exact (bc eq).elim
    · exact (db eq.symm).elim
    · exact (eb eq.symm).elim
    · exact (bc eq.symm).elim
    · rfl
    · exact (dc eq.symm).elim
    · exact (ec eq.symm).elim
    · exact (db eq).elim
    · exact (dc eq).elim
    · rfl
    · exact (de eq).elim
    · exact (eb eq).elim
    · exact (ec eq).elim
    · exact (de eq.symm).elim
    · rfl
  have mem (i) : l i ∈ L ∩ A (home i) := by
    rw [hm]
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
  have loc (i k) : l i ∈ A k ↔ home i = k := by
    constructor
    · intro h
      by_contra ne
      exact disjoint_left.mp (sep _ (ag _) _ (ag k) (ai.ne ne))
        (mem_inter.mp (mem i)).2 h
    · rintro rfl
      exact (mem_inter.mp (mem i)).2
  have li : Function.Injective l := by
    intro i j eq
    have same := (loc i (home j)).mp (eq.symm ▸ (mem_inter.mp (mem j)).2)
    have cases : ∀ i j, home i = home j →
        i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
          (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := by rw [hm];decide
    rcases cases i j same with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    · exact (ab eq).elim
    · exact (ab eq.symm).elim
    · exact (cd eq).elim
    · exact (cd eq.symm).elim
  refine ⟨A,l,ai,li,?_,?_,loc,gap⟩
  · refine eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => ag i) ?_
    simp [card_image_of_injective _ ai,g]
  · refine eq_of_subset_of_card_le
      (image_subset_iff.mpr fun i _ => (mem_inter.mp (mem i)).1) ?_
    simp [card_image_of_injective _ li,six]

end FourFam
end

section
open Finset
open scoped Classical
namespace FourFam
variable {α : Type} [DecidableEq α]
    {X : Finset α} {G : Finset (Finset (Finset α))}
    {L : Finset (Finset α)} {home : Fin 6 → Fin 4}
    {A : Fin 4 → Finset (Finset α)} {l : Fin 6 → Finset α}

theorem assign
    (sub : ∀ a ∈ L, a ⊆ X)
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (core : ∀ x ∈ X \ G.biUnion (fun R => X \ R.biUnion id), (L.filter fun a => x ∈ a).card ≤ 1)
    (gaps : (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2)
    (ai : Function.Injective A) (li : Function.Injective l)
    (ag : univ.image A = G) (ll : univ.image l = L)
    (loc : ∀ i k, l i ∈ A k ↔ home i = k)
    (gap : Disjoint (l 0) (l 1)) :
    let edge := fun k i j => i ≠ j ∧ (l i ∩ l j ∩ (X \ (A k).biUnion id)).Nonempty
    (∀ k i j, edge k i j → home i ≠ k ∧ home j ≠ k ∧ i ≠ j) ∧
    (∀ k i j, edge k i j → edge k j i) ∧
    (∀ k, ¬ edge k 0 1) ∧
    (∀ i j, i < j → (i ≠ 0 ∨ j ≠ 1) → ∃! k, edge k i j) ∧
    (∀ k, let U := univ.filter (fun i => home i ≠ k)
          U.image l = L \ A k ∧
          (∑ i ∈ U, (univ.filter (edge k i)).card) =
            ∑ x ∈ X \ (A k).biUnion id, ((L \ A k).filter fun a => x ∈ a).card *
              (((L \ A k).filter fun a => x ∈ a).card - 1)) := by
  intro edge
  have ag' (k) : A k ∈ G := ag ▸ mem_image_of_mem A (mem_univ k)
  have ll' (i) : l i ∈ L := ll ▸ mem_image_of_mem l (mem_univ i)
  have loc' (k i j) (h : edge k i j) : home i ≠ k ∧ home j ≠ k ∧ i ≠ j := by
    obtain ⟨ne,p,hp⟩ := h
    obtain ⟨hij,hm⟩ := mem_inter.mp hp
    obtain ⟨pi,pj⟩ := mem_inter.mp hij
    have pn := (mem_sdiff.mp hm).2
    exact ⟨fun e => pn (mem_biUnion.mpr ⟨_,(loc i k).mpr e,pi⟩),
           fun e => pn (mem_biUnion.mpr ⟨_,(loc j k).mpr e,pj⟩),ne⟩
  have sym (k i j) (h : edge k i j) : edge k j i := by
    refine ⟨h.1.symm,?_⟩
    rw [inter_comm (l j) (l i)]
    exact h.2
  refine ⟨loc',sym,?_,?_,?_⟩
  · rintro k ⟨_,p,hp⟩
    obtain ⟨x,y⟩ := mem_inter.mp (mem_inter.mp hp).1
    exact disjoint_left.mp gap x y
  · intro i j ij away
    have j0 : j ≠ 0 := by omega
    have j1 : j ≠ 1 := by omega
    obtain ⟨R,⟨rg,_,_,pt⟩,uniq⟩ := edge_assignment sub mr sep core gaps
      (ll' 0) (ll' 1) (li.ne (by decide)) gap (ll' j) (ll' i)
      (li.ne ij.ne.symm) (li.ne j0) (li.ne j1)
    obtain ⟨k,_,rfl⟩ := mem_image.mp (show R ∈ univ.image A by rwa [ag])
    refine ⟨k,sym k j i ⟨ij.ne.symm,pt⟩,?_⟩
    intro q e
    obtain ⟨qi,qj,_⟩ := loc' q i j e
    exact ai (uniq _ ⟨ag' q,fun h => qj ((loc j q).mp h),
      fun h => qi ((loc i q).mp h),(sym q i j e).2⟩)
  intro k U
  have out : U.image l = L \ A k := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_sdiff.mpr ⟨ll' i,fun h => (mem_filter.mp hi).2 ((loc i k).mp h)⟩
    · intro ha
      obtain ⟨al,ak⟩ := mem_sdiff.mp ha
      obtain ⟨i,_,rfl⟩ := mem_image.mp (show a ∈ univ.image l by rwa [ll])
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun e => ak ((loc i k).mpr e)⟩,rfl⟩
  refine ⟨out,?_⟩
  let W := X \ (A k).biUnion id
  let V := L \ A k
  have law (a) (ha : a ∈ V) (b) (hb : b ∈ V) := mr a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  let f (a : Finset α) := ((V.erase a).filter fun b => (b ∩ (a ∩ W)).Nonempty).card
  have count (i) : (univ.filter (edge k i)).card = f (l i) := by
    refine card_bij (fun j _ => l j) ?_ ?_ ?_
    · intro j hj
      have e := (mem_filter.mp hj).2
      have mem : l j ∈ V :=
        mem_sdiff.mpr ⟨ll' j,fun h => (loc' k i j e).2.1 ((loc j k).mp h)⟩
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨li.ne e.1.symm,mem⟩,?_⟩
      rw [← inter_assoc]
      exact (sym k i j e).2
    · exact fun _ _ _ _ eq => li eq
    · intro b hb
      obtain ⟨mem,hit⟩ := mem_filter.mp hb
      obtain ⟨bi,bl⟩ := mem_erase.mp mem
      obtain ⟨j,_,rfl⟩ := mem_image.mp (show b ∈ univ.image l by rw [ll];exact (mem_sdiff.mp bl).1)
      rw [← inter_assoc] at hit
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,sym k j i ⟨fun h => bi (congrArg l h),hit⟩⟩,rfl⟩
  calc
    _ = ∑ i ∈ U, f (l i) := sum_congr rfl fun i _ => count i
    _ = ∑ a ∈ U.image l, f a := (sum_image li.injOn).symm
    _ = ∑ a ∈ V, f a := by rw [out]
    _ = _ := sum_degrees (M := W) law

end FourFam
end

section
namespace FourFam
open Finset
variable {α : Type} [DecidableEq α]

private theorem third_node {a : Finset α} (sa : a.card = 3)
    {x y : α} (hx : x ∈ a) (hy : y ∈ a) (ne : x ≠ y) :
    ∃ z, a = {x,y,z} := by
  have h : y ∈ a.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
  obtain ⟨z,e⟩ := card_eq_one.mp (show ((a.erase x).erase y).card = 1 by
    rw [card_erase_of_mem h,card_erase_of_mem hx,sa])
  refine ⟨z,?_⟩
  rw [← e,insert_erase h,insert_erase hx]

/-- Label the chosen sides by the three pairwise intersections, followed by
the sole remaining point of each side. -/
theorem label_triangle {M a b c : Finset α} (size : M.card = 6)
    (am : a ⊆ M) (bm : b ⊆ M) (cm : c ⊆ M)
    (sa : a.card = 3) (sb : b.card = 3) (sc : c.card = 3)
    (ab : (a ∩ b).card ≤ 1) (ac : (a ∩ c).card ≤ 1) (bc : (b ∩ c).card ≤ 1) :
    ∃ p : Fin 6 → α, Function.Injective p ∧ univ.image p = M ∧
      a = ({0,1,3} : Finset (Fin 6)).image p ∧
      b = ({0,2,4} : Finset (Fin 6)).image p ∧
      c = ({1,2,5} : Finset (Fin 6)).image p := by
  obtain ⟨cab,cac,cbc,empty,cover⟩ := triangle size am bm cm sa sb sc ab ac bc
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (a ∩ b).card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (a ∩ c).card by omega)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (b ∩ c).card by omega)
  obtain ⟨ia,ib⟩ := mem_inter.mp hi
  obtain ⟨ja,jc⟩ := mem_inter.mp hj
  obtain ⟨kb,kc⟩ := mem_inter.mp hk
  have off (x : α) (xa : x ∈ a) (xb : x ∈ b) (xc : x ∈ c) : False := by
    have h := card_pos.mpr (show (a ∩ b ∩ c).Nonempty from
      ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xb⟩,xc⟩⟩)
    omega
  obtain ⟨u,ea⟩ := third_node sa ia ja (fun e => off i ia ib (e.symm ▸ jc))
  obtain ⟨v,eb⟩ := third_node sb ib kb (fun e => off i ia ib (e.symm ▸ kc))
  obtain ⟨w,ec⟩ := third_node sc jc kc (fun e => off j ja (e.symm ▸ kb) jc)
  let p : Fin 6 → α := ![i,j,k,u,v,w]
  have e : univ.image p = M := by
    rw [← cover, ea, eb, ec, show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} by decide]
    ext x
    simp only [image_insert,image_singleton,mem_insert,mem_singleton,mem_union]
    change (x = i ∨ x = j ∨ x = k ∨ x = u ∨ x = v ∨ x = w) ↔ _
    tauto
  have inj : Function.Injective p := by
    have eq : (univ.image p).card = (univ : Finset (Fin 6)).card := by rw [e,size]; decide
    exact fun _ _ h => card_image_iff.mp eq (mem_univ _) (mem_univ _) h
  refine ⟨p,inj,e,?_,?_,?_⟩
  · rw [ea,image_insert,image_insert,image_singleton]; rfl
  · rw [eb,image_insert,image_insert,image_singleton]; rfl
  · rw [ec,image_insert,image_insert,image_singleton]; rfl

theorem pair_pattern : ∀ i j : Fin 6, i ≠ j →
    ¬ ({i,j} : Finset (Fin 6)) ⊆ {0,1,3} →
    ¬ ({i,j} : Finset (Fin 6)) ⊆ {0,2,4} →
    ¬ ({i,j} : Finset (Fin 6)) ⊆ {1,2,5} →
    ∃ k : Fin 7, {i,j} = pattern k ∧ (3 ≤ k →
      Disjoint (pattern k) {0,1,3} ∨ Disjoint (pattern k) {0,2,4} ∨
      Disjoint (pattern k) {1,2,5}) := by
  decide +kernel

private theorem preserve_node_disjoint {p : Fin 6 → α} (inj : Function.Injective p)
    {u v : Finset (Fin 6)} (d : Disjoint u v) :
    Disjoint (u.image p) (v.image p) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,ei⟩ := mem_image.mp hx
  obtain ⟨j,hj,ej⟩ := mem_image.mp hy
  exact disjoint_left.mp d hi ((inj (ei.trans ej.symm)).symm ▸ hj)

/-- Any two-point trace avoiding all three chosen sides is one of the six
ordinary pairs. Every pair with index at least three misses a chosen side. -/
theorem ordinary_node {p : Fin 6 → α} (inj : Function.Injective p)
    {M t : Finset α} (all : univ.image p = M) (sz : (t ∩ M).card = 2)
    (noA : ¬ (t ∩ M) ⊆ ({0,1,3} : Finset (Fin 6)).image p)
    (noB : ¬ (t ∩ M) ⊆ ({0,2,4} : Finset (Fin 6)).image p)
    (noC : ¬ (t ∩ M) ⊆ ({1,2,5} : Finset (Fin 6)).image p) :
    ∃ k : Fin 7, t ∩ M = (pattern k).image p ∧
      (3 ≤ k → Disjoint (t ∩ M) (({0,1,3} : Finset (Fin 6)).image p) ∨
        Disjoint (t ∩ M) (({0,2,4} : Finset (Fin 6)).image p) ∨
        Disjoint (t ∩ M) (({1,2,5} : Finset (Fin 6)).image p)) := by
  obtain ⟨x,y,ne,e⟩ := card_eq_two.mp sz
  have lift (z) (hz : z ∈ t ∩ M) : ∃ i, p i = z := by
    have h := (mem_inter.mp hz).2
    rw [← all] at h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact ⟨i,eq⟩
  obtain ⟨i,ei⟩ := lift x (by rw [e]; simp)
  obtain ⟨j,ej⟩ := lift y (by rw [e]; simp)
  have ij : i ≠ j := fun eq => ne (ei.symm.trans ((congrArg p eq).trans ej))
  have shape : t ∩ M = ({i,j} : Finset (Fin 6)).image p := by
    rw [image_insert,image_singleton,ei,ej,e]
  rw [shape] at noA noB noC
  obtain ⟨k,hk,dis⟩ := pair_pattern i j ij (fun h => noA (image_subset_image h))
    (fun h => noB (image_subset_image h)) (fun h => noC (image_subset_image h))
  rw [hk] at shape
  refine ⟨k,shape,?_⟩
  intro big
  rw [shape]
  rcases dis big with d | d | d
  · exact .inl (preserve_node_disjoint inj d)
  · exact .inr (.inl (preserve_node_disjoint inj d))
  · exact .inr (.inr (preserve_node_disjoint inj d))

theorem normalize_nodes {M : Finset α} {L S : Finset (Finset α)} {active : Finset α → Prop}
    (size : M.card = 6) (many : 3 ≤ S.card)
    (sides : ∀ s ∈ S, s ⊆ M ∧ s.card = 3)
    (different : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (s ∩ t).card ≤ 1)
    (distinct : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → (s ∩ t).card ≤ 1)
    (sizes : ∀ t ∈ L, (t ∩ M).card = 2 ∨ (t ∩ M).card = 3)
    (rich : ∀ t ∈ L, (t ∩ M).card = 3 → t ∩ M ∈ S ∧
      ∀ u ∈ L, u ≠ t → (u ∩ M).card = 2)
    (avoid : ∀ t ∈ L, (t ∩ M).card = 2 → ∀ s ∈ S, ¬ (t ∩ M) ⊆ s)
    (active_pair : ∀ t ∈ L, (t ∩ M).card = 2 → ∀ s ∈ S, Disjoint (t ∩ M) s → active t)
    (active_triple : ∀ t ∈ L, (t ∩ M).card = 3 → active t) :
    ∃ p : Fin 6 → α, Function.Injective p ∧ univ.image p = M ∧
      ∃ k : Finset α → Fin 7, Set.InjOn k ↑L ∧
        ∀ t ∈ L, t ∩ M = (pattern (k t)).image p ∧ (3 ≤ k t → active t) := by
  have choose_first : ∃ a ∈ S, ∀ t ∈ L, (t ∩ M).card = 3 → t ∩ M = a := by
    by_cases some : ∃ t ∈ L, (t ∩ M).card = 3
    · obtain ⟨t,ht,e⟩ := some
      obtain ⟨inS,other⟩ := rich t ht e
      refine ⟨t ∩ M,inS,?_⟩
      intro u hu sz
      by_cases ut : u = t
      · rw [ut]
      have := other u hu ut
      omega
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨a,ha,fun t ht e => (some ⟨t,ht,e⟩).elim⟩
  obtain ⟨a,ha,first⟩ := choose_first
  obtain ⟨b,hb'⟩ := card_pos.mp (show 0 < (S.erase a).card by
    rw [card_erase_of_mem ha]; omega)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb'
  obtain ⟨c,hc'⟩ := card_pos.mp (show 0 < ((S.erase a).erase b).card by
    rw [card_erase_of_mem hb',card_erase_of_mem ha]; omega)
  obtain ⟨cb,hc''⟩ := mem_erase.mp hc'
  obtain ⟨ca,hc⟩ := mem_erase.mp hc''
  obtain ⟨am,sa⟩ := sides a ha
  obtain ⟨bm,sb⟩ := sides b hb
  obtain ⟨cm,sc⟩ := sides c hc
  obtain ⟨p,inj,all,eA,eB,eC⟩ := label_triangle size am bm cm sa sb sc
    (different a ha b hb ba.symm) (different a ha c hc ca.symm) (different b hb c hc cb.symm)
  have code (t) (ht : t ∈ L) :
      ∃ k : Fin 7, t ∩ M = (pattern k).image p ∧ (3 ≤ k → active t) := by
    rcases sizes t ht with pair | triple
    · have notA := avoid t ht pair a ha
      have notB := avoid t ht pair b hb
      have notC := avoid t ht pair c hc
      rw [eA] at notA
      rw [eB] at notB
      rw [eC] at notC
      obtain ⟨k,hk,dis⟩ := ordinary_node inj all pair notA notB notC
      refine ⟨k,hk,?_⟩
      intro big
      rcases dis big with d | d | d
      · exact active_pair t ht pair a ha (by rw [eA]; exact d)
      · exact active_pair t ht pair b hb (by rw [eB]; exact d)
      · exact active_pair t ht pair c hc (by rw [eC]; exact d)
    · refine ⟨6,?_,fun _ => active_triple t ht triple⟩
      rw [first t ht triple,eA]
      rfl
  choose! k hk using code
  refine ⟨p,inj,all,k,?_,hk⟩
  intro u hu v hv eq
  by_contra ne
  have same : u ∩ M = v ∩ M := by rw [(hk u hu).1,eq,(hk v hv).1]
  have sub : u ∩ M ⊆ u ∩ v := by
    intro x hx
    have h := (mem_inter.mp hx).1
    rw [same] at hx
    exact mem_inter.mpr ⟨h,(mem_inter.mp hx).1⟩
  have bad := (card_le_card sub).trans (distinct u hu v hv ne)
  rcases sizes u hu with h | h <;> omega


end FourFam
end

section
namespace FourFam
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical

/-- A line participates in a cover for a node missed by the family. -/
def Active (X : Finset Point) (K : Finset (Finset Point)) (a : Finset Point) : Prop :=
  ∃ x ∈ X \ K.biUnion id, ∃ S, IsCover X x S ∧ K ⊆ S ∧ a ∈ S

variable {X : Finset Point} {D E K L S : Finset (Finset Point)} {a b t M : Finset Point}

theorem active_pair (gc : IsGC 7 X) (k : DenseFamily X K)
    (m : M = X \ K.biUnion id) (lines : ∀ a ∈ L, IsLine X a)
    (sides : ∀ t ∈ S, IsLine M t ∧ t.card = 3) :
    ∀ a ∈ L, (a ∩ M).card = 2 → ∀ t ∈ S, Disjoint (a ∩ M) t → Active X K a := by
  intro a ha hr t ht dis
  have ms : M ⊆ X := by rw [m]; exact sdiff_subset
  obtain ⟨lt,st⟩ := sides _ ht
  have ts := lt.sub
  obtain ⟨v,hv,eq⟩ := lt
  have inc : t ⊆ lineSet X v := by
    rw [eq]
    exact fun p hp => mem_filter.mpr ⟨ms (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  refine five_more gc k (lines _ ha) ⟨v,hv,rfl⟩ ?_
  rw [← m]
  have cov : (a ∩ M) ∪ t ⊆ (a ∪ lineSet X v) ∩ M := by
    refine union_subset (inter_subset_inter subset_union_left (Subset.refl M)) ?_
    exact fun y hy => mem_inter.mpr ⟨mem_union_right _ (inc hy),ts hy⟩
  have lo := card_le_card cov
  rw [card_union_of_disjoint dis,hr,st] at lo
  exact lo

theorem active_triple (gc : IsGC 7 X) (k : DenseFamily X K)
    (m : M = X \ K.biUnion id) (lines : ∀ a ∈ L, IsLine X a) :
    ∀ a ∈ L, (a ∩ M).card = 3 → Active X K a := by
  intro a ha hr
  rw [m] at hr
  exact triple_active gc k (lines _ ha) hr.ge

end FourFam
namespace OMA.S_g_gasca_maeztu_7
noncomputable section
open Finset MvPolynomial
open scoped Classical


theorem third_rich {A : Finset Point}
    {D : Finset (Finset Point)} (d : DenseFamily A D)
    {a b c : Finset Point} (ad : a ∈ D) (bd : b ∈ D) (ab : a ≠ b)
    (cd : c ∉ D) (lc : IsLine A c) (seven : c.card = 7)
    {p : Point} (pa : p ∈ a) (pb : p ∈ b) (pc : p ∈ c) :
    3 ≤ (c ∩ (A \ D.biUnion id)).card := by
  have meet (t) (ht : t ∈ D) : (c ∩ t).card ≤ 1 :=
    lc.overlap (d.2.1 t ht) (fun eq => cd (eq.symm ▸ ht))
  have cover : c ∩ D.biUnion id ⊆ (D.erase a).biUnion fun t => c ∩ t := by
    intro x hx
    obtain ⟨xc,xd⟩ := mem_inter.mp hx
    obtain ⟨t,ht,xt⟩ := mem_biUnion.mp xd
    by_cases eq : t = a
    · subst t
      have xp := card_le_one.mp (meet a ad) x (mem_inter.mpr ⟨xc,xt⟩) p (mem_inter.mpr ⟨pc,pa⟩)
      subst x
      exact mem_biUnion.mpr ⟨b,mem_erase.mpr ⟨ab.symm,bd⟩,mem_inter.mpr ⟨pc,pb⟩⟩
    exact mem_biUnion.mpr ⟨t,mem_erase.mpr ⟨eq,ht⟩,mem_inter.mpr ⟨xc,xt⟩⟩
  have lim : (c ∩ D.biUnion id).card ≤ 4 := calc
    _ ≤ _ := card_le_card cover
    _ ≤ ∑ t ∈ D.erase a, (c ∩ t).card := card_biUnion_le
    _ ≤ ∑ _t ∈ D.erase a, 1 := sum_le_sum fun t ht => meet t (mem_erase.mp ht).2
    _ = 4 := by simp [card_erase_of_mem ad,d.1]
  have eq : c ∩ (A \ D.biUnion id) = c \ D.biUnion id := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun u => ⟨u.1,u.2.2⟩,fun u => ⟨u.1,lc.sub u.1,u.2⟩⟩
  rw [eq]
  have := card_sdiff_add_card_inter c (D.biUnion id)
  omega


end
end OMA.S_g_gasca_maeztu_7

namespace FourFam
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical
variable {X : Finset Point} {D E K L : Finset (Finset Point)} {a b t : Finset Point}

theorem no_third (d : DenseFamily X D)
    (ad : a ∈ D) (bd : b ∈ D) (ab : a ≠ b)
    (td : t ∉ D) (lt : IsLine X t) (seven : t.card = 7)
    (two : (t ∩ (X \ D.biUnion id)).card = 2)
    {p : Point} (pa : p ∈ a) (pb : p ∈ b) (pt : p ∈ t) : False := by
  have := third_rich d ad bd ab td lt seven pa pb pt
  omega

variable {G : Finset (Finset (Finset Point))}
    (gc : IsGC 7 X)
    (g : G.card = 4)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (full : ∀ R ∈ G, DenseFamily X R)

include gc g sep full in
theorem active_double (dg : D ∈ G) (kg : K ∈ G) (dk : D ≠ K)
    (ad : a ∈ D) (bd : b ∈ D) (ab : a ≠ b)
    (act : Active X K a) :
    a ∩ b ⊆ X \ K.biUnion id := by
  obtain ⟨x,xm,S,cov,ks,as'⟩ := act
  intro p hp
  obtain ⟨pa,pb⟩ := mem_inter.mp hp
  refine mem_sdiff.mpr ⟨((full D dg).2.1 _ ad).sub pa,?_⟩
  intro pk
  exact blocked gc g dg kg dk sep full ad bd ab pa pb pk xm cov ks as'

include gc sep full in
theorem active_not_rich (dg : D ∈ G) (eg : E ∈ G) (kg : K ∈ G) (de : D ≠ E)
    (dk : D ≠ K) (ek : E ≠ K)
    (ad : a ∈ D) (seven : a.card = 7)
    (act : Active X K a) :
    (a ∩ (X \ E.biUnion id)).card < 3 := by
  obtain ⟨x,xm,S,cov,_,as'⟩ := act
  refine lt_of_not_ge fun rich => ?_
  exact triple_unused gc (full D dg) (full E eg) (sep D dg E eg de).1
    (sep D dg E eg de).2 ad seven rich (lives (sep K kg D dg dk.symm).2 xm)
    (lives (sep K kg E eg ek.symm).2 xm) cov as'


end FourFam
end

section
namespace FourFam
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical

theorem active_bridge {X : Finset Point} {G : Finset (Finset (Finset Point))}
    {L : Finset (Finset Point)} {A : Fin 4 → Finset (Finset Point)}
    {l : Fin 6 → Finset Point} {home : Fin 6 → Fin 4}
    (gc : IsGC 7 X) (g : G.card = 4)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q →
      Disjoint R Q ∧ Disjoint (X \ R.biUnion id) (X \ Q.biUnion id))
    (full : ∀ R ∈ G, DenseFamily X R)
    (seven : ∀ a ∈ L, a.card = 7)
    (hm : home = ![0,0,1,1,2,3])
    (ai : Function.Injective A) (li : Function.Injective l)
    (ae : univ.image A = G) (le : univ.image l = L)
    (loc : ∀ i k, l i ∈ A k ↔ home i = k)
    (two : ∀ a ∈ L \ A 1, (a ∩ (X \ (A 1).biUnion id)).card = 2)
    (unique : ∀ i j, i < j → (i ≠ 0 ∨ j ≠ 1) →
      ∃! k, i ≠ j ∧ (l i ∩ l j ∩ (X \ (A k).biUnion id)).Nonempty) :
    let edge := fun k i j => i ≠ j ∧ (l i ∩ l j ∩ (X \ (A k).biUnion id)).Nonempty
    (∀ k t i, home i ≠ k → home i ≠ t → k ≠ t → Active X (A k) (l i) →
      ¬ (l i ∩ (X \ (A t).biUnion id)).card = 3) ∧
    (∀ k i, home i ≠ k → i = 2 ∨ i = 3 → Active X (A k) (l i) → edge k 2 3) ∧
    (∀ k : Fin 4, ∀ x ∈ X \ (A k).biUnion id, x ∈ l 2 → x ∈ l 3 →
      ∀ i : Fin 6, i ≠ 2 → i ≠ 3 → x ∉ l i) := by
  intro edge
  have ag (k) : A k ∈ G := ae ▸ mem_image_of_mem A (mem_univ k)
  have ll (i) : l i ∈ L := le ▸ mem_image_of_mem l (mem_univ i)
  have own (i) : l i ∈ A (home i) := (loc i _).mpr rfl
  have h2 : home 2 = 1 := by rw [hm]; rfl
  have h3 : home 3 = 1 := by rw [hm]; rfl
  have a2 : l 2 ∈ A 1 := (loc 2 _).mpr h2
  have a3 : l 3 ∈ A 1 := (loc 3 _).mpr h3
  have ab : l 2 ≠ l 3 := li.ne (by decide)
  refine ⟨?_,?_,?_⟩
  · intro k t i hk ht kt act
    exact ne_of_lt (active_not_rich gc sep full (ag _) (ag _) (ag _)
      (ai.ne ht) (ai.ne hk) (ai.ne kt.symm) (own i) (seven _ (ll i)) act)
  · intro k i hk hi act
    have ne : home i = 1 := hi.elim (fun e => e.symm ▸ h2) (fun e => e.symm ▸ h3)
    rw [ne] at hk
    obtain ⟨_,⟨_,p,hp⟩,_⟩ := unique 2 3 (by decide) (by decide)
    have u := (mem_inter.mp hp).1
    refine ⟨by decide,p,mem_inter.mpr ⟨u,?_⟩⟩
    rcases hi with rfl|rfl
    · exact active_double gc g sep full (ag _) (ag _) (ai.ne hk) a2 a3 ab act u
    · exact active_double gc g sep full (ag _) (ag _) (ai.ne hk) a3 a2 ab.symm act
        (mem_inter.mpr ⟨(mem_inter.mp u).2,(mem_inter.mp u).1⟩)
  · intro k x _ px py i h2i h3i pi
    have out : l i ∉ A 1 := by
      intro inA
      have hi := (loc i 1).mp inA
      rw [hm] at hi
      have only : ∀ j : Fin 6, (![0,0,1,1,2,3] : Fin 6 → Fin 4) j = 1 →
          j = 2 ∨ j = 3 := by decide
      exact (only i hi).elim h2i h3i
    exact no_third (full _ (ag _)) a2 a3 ab out ((full _ (ag _)).2.1 _ (own i))
      (seven _ (ll i)) (two _ (mem_sdiff.mpr ⟨ll i,out⟩)) px py pi

end FourFam
end

section
namespace FourFam
open OMA.S_g_gasca_maeztu_7 Finset
open scoped Classical

theorem geometry_labels {X M : Finset Point} {K L : Finset (Finset Point)}
    (gc : IsGC 7 X) (k : DenseFamily X K) (m : M = X \ K.biUnion id)
    (many : 3 ≤ (M.powerset.filter fun s => IsLine M s ∧ s.card = 3).card)
    (lines : ∀ t ∈ L, IsLine X t)
    (sz : L.card = 4 ∨ L.card = 5)
    (lo : ∀ t ∈ L, 2 ≤ (t ∩ M).card)
    (four : L.card = 4 → ∀ t ∈ L, (t ∩ M).card = 2)
    (five : L.card = 5 → ∀ t ∈ L, 3 ≤ (t ∩ M).card →
      (t ∩ M).card = 3 ∧ ∀ u ∈ L, u ≠ t → (u ∩ M).card = 2) :
    ∃ p : Fin 6 → Point, Function.Injective p ∧ univ.image p = M ∧
      ∃ j : Finset Point → Fin 7, Set.InjOn j ↑L ∧
        ∀ t ∈ L, t ∩ M = (pattern (j t)).image p ∧ (3 ≤ j t → Active X K t) := by
  let S := M.powerset.filter fun s => IsLine M s ∧ s.card = 3
  have card : M.card = 6 := by rw [m,card_sdiff_of_subset k.sub,gc.1,k.2.2]
  have sub : M ⊆ X := by rw [m]; exact sdiff_subset
  have sides : ∀ s ∈ S, IsLine M s ∧ s.card = 3 :=
    fun _ hs => (mem_filter.mp hs).2
  have restrict (t : Finset Point) (ht : t ∈ L) : IsLine M (t ∩ M) := by
    obtain ⟨u,hu,rfl⟩ := lines t ht
    refine ⟨u,hu,?_⟩
    ext x
    rw [mem_inter, lineSet, lineSet, mem_filter, mem_filter]
    exact ⟨fun a => ⟨a.2,a.1.2⟩,fun a => ⟨⟨sub a.1,a.2⟩,a.1⟩⟩
  have sizes : ∀ t ∈ L, (t ∩ M).card = 2 ∨ (t ∩ M).card = 3 := by
    intro t ht
    rcases sz with sz | sz
    · exact Or.inl (four sz t ht)
    by_cases h : 3 ≤ (t ∩ M).card
    · exact Or.inr (five sz t ht h).1
    have := lo t ht
    left
    omega
  have rich : ∀ t ∈ L, (t ∩ M).card = 3 → t ∩ M ∈ S ∧
      ∀ u ∈ L, u ≠ t → (u ∩ M).card = 2 := by
    intro t ht h
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,restrict t ht,h⟩,?_⟩
    rcases sz with sz | sz
    · exact fun u hu _ => four sz u hu
    exact (five sz t ht h.ge).2
  have avoid : ∀ t ∈ L, (t ∩ M).card = 2 → ∀ s ∈ S, ¬ (t ∩ M) ⊆ s := by
    intro t ht h s hs incl
    have vs := sides s hs
    have ne : t ∩ M ≠ s := by
      intro eq
      rw [eq,vs.2] at h
      contradiction
    have count := (restrict t ht).overlap vs.1 ne
    rw [inter_eq_left.mpr incl,h] at count
    contradiction
  exact normalize_nodes (S := S) card many
    (fun s hs => ⟨(sides s hs).1.sub,(sides s hs).2⟩)
    (fun s hs t ht => (sides s hs).1.overlap (sides t ht).1)
    (fun s hs t ht => (lines s hs).overlap (lines t ht))
    sizes rich avoid (active_pair gc k m lines sides) (active_triple gc k m lines)

end FourFam
end

section
namespace FourFam
open Finset
namespace LocalGraph

def traceEdge (i j : Fin 7) : Prop := i ≠ j ∧ (pattern i ∩ pattern j).Nonempty

instance (i j : Fin 7) : Decidable (traceEdge i j) := by
  unfold traceEdge
  infer_instance

def traceDegree (T : Finset (Fin 7)) (i : Fin 7) : ℕ :=
  (T.filter (traceEdge i)).card

def box (T : Finset (Fin 7)) (n : ℕ) : ℕ :=
  (T.filter fun i => traceDegree T i = n).card

def selected (b0 b1 b2 b3 b4 b5 b6 : Bool) : Finset (Fin 7) :=
  univ.filter fun i => ![b0,b1,b2,b3,b4,b5,b6] i = true

def goodPattern (T : Finset (Fin 7)) : Prop :=
    (T.card = 4 → (∑ i ∈ T, traceDegree T i) = 4 →
      box T 0 = 1 ∧ box T 1 = 2 ∧ box T 2 = 1 ∧
      ∀ i ∈ T, traceDegree T i = 2 → 3 ≤ i) ∧
    (T.card = 5 → (∑ i ∈ T, traceDegree T i) = 10 →
      (box T 1 = 2 ∧ box T 2 = 1 ∧ box T 3 = 2 ∧
        (∀ i ∈ T, traceDegree T i = 3 → 3 ≤ i) ∧
        ∃ x : Fin 6, ∀ i ∈ T, 2 ≤ traceDegree T i → x ∈ pattern i) ∨
      (box T 1 = 1 ∧ box T 2 = 3 ∧ box T 3 = 1 ∧
        (∀ i ∈ T, traceDegree T i = 3 → (pattern i).card = 3 ∧ 3 ≤ i) ∧
        (∀ i ∈ T, ∀ j ∈ T, i ≠ j → traceDegree T j = 3 → ¬traceEdge i j →
          3 ≤ i ∧ traceDegree T i ≠ 1)))

set_option synthInstance.maxSize 2048 in
instance (T : Finset (Fin 7)) : Decidable (goodPattern T) := by
  unfold goodPattern
  infer_instance

set_option maxHeartbeats 3000000 in
theorem bit_check : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    goodPattern (selected b0 b1 b2 b3 b4 b5 b6) := by
  decide +kernel
theorem classify (T : Finset (Fin 7)) :
    (T.card = 4 → (∑ i ∈ T, traceDegree T i) = 4 →
      box T 0 = 1 ∧ box T 1 = 2 ∧ box T 2 = 1 ∧
      ∀ i ∈ T, traceDegree T i = 2 → 3 ≤ i) ∧
    (T.card = 5 → (∑ i ∈ T, traceDegree T i) = 10 →
      (box T 1 = 2 ∧ box T 2 = 1 ∧ box T 3 = 2 ∧
        (∀ i ∈ T, traceDegree T i = 3 → 3 ≤ i) ∧
        ∃ x : Fin 6, ∀ i ∈ T, 2 ≤ traceDegree T i → x ∈ pattern i) ∨
      (box T 1 = 1 ∧ box T 2 = 3 ∧ box T 3 = 1 ∧
        (∀ i ∈ T, traceDegree T i = 3 → (pattern i).card = 3 ∧ 3 ≤ i) ∧
        (∀ i ∈ T, ∀ j ∈ T, i ≠ j → traceDegree T j = 3 → ¬traceEdge i j →
          3 ≤ i ∧ traceDegree T i ≠ 1))) := by
  let y : Fin 7 → Bool := fun i => decide (i ∈ T)
  have eq : selected (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) = T := by
    ext i
    fin_cases i <;> simp [selected, y]
  have h := bit_check (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6)
  rw [← eq]
  exact h

theorem counted {U V : Finset (Fin 6)} {k : Fin 6 → Fin 7}
    (inj : Set.InjOn k U) (Q : Fin 7 → Prop) [DecidablePred Q]
    (h : ∀ i, i ∈ V ↔ i ∈ U ∧ Q (k i)) :
    V.card = ((U.image k).filter Q).card := by
  have sub : V ⊆ U := fun i hi => ((h i).mp hi).1
  have eq : V.image k = (U.image k).filter Q := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_filter.mpr ⟨mem_image_of_mem k (sub hi),((h i).mp hi).2⟩
    · intro hj
      obtain ⟨hj,q⟩ := mem_filter.mp hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact mem_image_of_mem k ((h i).mpr ⟨hi,q⟩)
  exact (card_image_of_injOn (inj.mono sub)).symm.trans (congrArg card eq)

theorem overlap {α : Type} [DecidableEq α] {M a b : Finset α} {p : Fin 6 → α}
    (inj : Function.Injective p) {i j : Fin 7}
    (ei : a ∩ M = (pattern i).image p) (ej : b ∩ M = (pattern j).image p) :
    (a ∩ b ∩ M).Nonempty ↔ (pattern i ∩ pattern j).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨h,hm⟩ := mem_inter.mp hx
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    have la : x ∈ (pattern i).image p := ei ▸ mem_inter.mpr ⟨ha,hm⟩
    have lb : x ∈ (pattern j).image p := ej ▸ mem_inter.mpr ⟨hb,hm⟩
    obtain ⟨u,hu,pu⟩ := mem_image.mp la
    obtain ⟨v,hv,pv⟩ := mem_image.mp lb
    have uv : u = v := inj (pu.trans pv.symm)
    exact ⟨u,mem_inter.mpr ⟨hu,uv.symm ▸ hv⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    have h1 : p x ∈ a ∩ M := by rw [ei]; exact mem_image_of_mem p ha
    have h2 : p x ∈ b ∩ M := by rw [ej]; exact mem_image_of_mem p hb
    exact ⟨p x,mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h1).1,
      (mem_inter.mp h2).1⟩,(mem_inter.mp h1).2⟩⟩

end LocalGraph
open LocalGraph
open scoped Classical
theorem local_transfer {α : Type} [DecidableEq α]
    {U : Finset (Fin 6)} {carrier : Fin 6 → Finset α} {M : Finset α}
    {active rich : Fin 6 → Prop} {edge : Fin 6 → Fin 6 → Prop} {used : Finset α → Prop}
    (inj : Set.InjOn carrier U)
    (labels : ∃ p : Fin 6 → α, Function.Injective p ∧ univ.image p = M ∧
      ∃ k : Finset α → Fin 7, Set.InjOn k ↑(U.image carrier) ∧
        ∀ t ∈ U.image carrier, t ∩ M = (pattern (k t)).image p ∧ (3 ≤ k t → used t))
    (isActive : ∀ i ∈ U, used (carrier i) → active i)
    (isRich : ∀ i ∈ U, (carrier i ∩ M).card = 3 → rich i)
    (edges : ∀ i ∈ U, ∀ j, edge i j ↔ j ∈ U ∧ i ≠ j ∧
      (carrier i ∩ carrier j ∩ M).Nonempty) :
    let deg := fun i => (univ.filter (edge i)).card
    let count := fun n => (U.filter fun i => deg i = n).card
    (U.card = 4 → (∑ i ∈ U, deg i) = 4 →
      count 0 = 1 ∧ count 1 = 2 ∧ count 2 = 1 ∧
      ∀ i ∈ U, deg i = 2 → active i) ∧
    (U.card = 5 → (∑ i ∈ U, deg i) = 10 →
      (count 1 = 2 ∧ count 2 = 1 ∧ count 3 = 2 ∧
        (∀ i ∈ U, deg i = 3 → active i) ∧
        ∃ x ∈ M, ∀ i ∈ U, 2 ≤ deg i → x ∈ carrier i) ∨
      (count 1 = 1 ∧ count 2 = 3 ∧ count 3 = 1 ∧
        (∀ i ∈ U, deg i = 3 → rich i ∧ active i) ∧
        (∀ i ∈ U, ∀ j ∈ U, i ≠ j → deg j = 3 → ¬edge i j → active i ∧ deg i ≠ 1))) := by

  intro deg count
  obtain ⟨p,hp,ep,k,hk,labels⟩ := labels
  let f := fun i => k (carrier i)
  let T := U.image f
  have lab (i) (hi : i ∈ U) : carrier i ∩ M = (pattern (f i)).image p :=
    (labels _ (mem_image_of_mem carrier hi)).1
  have fi : Set.InjOn f U := by
    intro i hi j hj eq
    exact inj hi hj (hk (mem_image_of_mem carrier hi) (mem_image_of_mem carrier hj) eq)
  have fi_ne {i j} (hi : i ∈ U) (hj : j ∈ U) : i ≠ j ↔ f i ≠ f j :=
    ⟨fun ne e => ne (fi hi hj e),fun ne e => ne (congrArg f e)⟩
  have mem (i) (hi : i ∈ U) : f i ∈ T := mem_image_of_mem f hi
  have act (i) (hi : i ∈ U) (h : 3 ≤ f i) : active i :=
    isActive i hi ((labels _ (mem_image_of_mem carrier hi)).2 h)
  have graph (i) (hi : i ∈ U) (j) : edge i j ↔ j ∈ U ∧ traceEdge (f i) (f j) := by
    rw [edges i hi j]
    exact and_congr_right fun hj =>
      and_congr (fi_ne hi hj) (overlap hp (lab i hi) (lab j hj))
  have dd (i) (hi : i ∈ U) : deg i = traceDegree T (f i) := by
    apply counted fi (traceEdge (f i))
    intro j
    simp only [mem_filter,mem_univ,true_and]
    exact graph i hi j
  have cc (n : ℕ) : count n = box T n := by
    apply counted fi (fun j => traceDegree T j = n)
    intro i
    rw [mem_filter]
    exact and_congr_right fun hi => by rw [dd i hi]
  have nn : T.card = U.card := card_image_of_injOn fi
  have pay : ∑ i ∈ T, traceDegree T i = ∑ i ∈ U, deg i := by
    unfold T
    rw [sum_image fi]
    exact sum_congr rfl fun i hi => (dd i hi).symm
  obtain ⟨small,large⟩ := classify T
  constructor
  · intro size total
    obtain ⟨a,b,c,d⟩ := small (nn.trans size) (pay.trans total)
    exact ⟨(cc 0).trans a,(cc 1).trans b,(cc 2).trans c,fun i hi eq =>
      act i hi (d _ (mem i hi) ((dd i hi).symm.trans eq))⟩
  · intro size total
    rcases large (nn.trans size) (pay.trans total) with ⟨a,b,c,d,x,hx⟩ | ⟨a,b,c,d,e⟩
    · left
      refine ⟨(cc 1).trans a,(cc 2).trans b,(cc 3).trans c,
        fun i hi eq => act i hi (d _ (mem i hi) ((dd i hi).symm.trans eq)),
        p x,?_,?_⟩
      · rw [← ep]
        exact mem_image_of_mem p (mem_univ x)
      · intro i hi low
        rw [dd i hi] at low
        have touch : p x ∈ carrier i ∩ M := by
          rw [lab i hi]
          exact mem_image_of_mem p (hx _ (mem i hi) low)
        exact (mem_inter.mp touch).1
    · right
      refine ⟨(cc 1).trans a,(cc 2).trans b,(cc 3).trans c,?_,?_⟩
      · intro i hi eq
        obtain ⟨size,high⟩ := d _ (mem i hi) ((dd i hi).symm.trans eq)
        refine ⟨isRich i hi ?_,act i hi high⟩
        rw [lab i hi,card_image_of_injective _ hp,size]
      · intro i hi j hj ne eq gap
        have miss : ¬traceEdge (f i) (f j) := fun h => gap ((graph i hi j).mpr ⟨hj,h⟩)
        obtain ⟨high,nd⟩ := e _ (mem i hi) _ (mem j hj) ((fi_ne hi hj).mp ne)
          ((dd j hj).symm.trans eq) miss
        exact ⟨act i hi high,fun h => nd ((dd i hi).symm.trans h)⟩

end FourFam
end

section
namespace FourFam
open Finset
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem graph_bits
    (home : Fin 6 → Fin 4) (home_eq : home = ![0,0,1,1,2,3])
    (edge : Fin 4 → Fin 6 → Fin 6 → Prop)
    (locality : ∀ k i j, edge k i j → home i ≠ k ∧ home j ≠ k ∧ i ≠ j)
    (symm : ∀ k i j, edge k i j → edge k j i)
    (gap : ∀ k, ¬ edge k 0 1)
    (unique : ∀ i j, i < j → (i ≠ 0 ∨ j ≠ 1) → ∃! k, edge k i j)
    : ∃ x23 x24 x25 x34 x35 x45 x04 x05 x14 x15 x02 x03 x12 x13 y23 : Bool,
    (![![false, false, false, false, false, false],
          ![false, false, false, false, false, false],
          ![false, false, false, x23, x24, x25],
          ![false, false, x23, false, x34, x35],
          ![false, false, x24, x34, false, x45],
          ![false, false, x25, x35, x45, false]] : Fin 6 → Fin 6 → Bool) = (fun i j => decide (edge 0 i j)) ∧
    (![![false, false, false, false, x04, x05],
          ![false, false, false, false, x14, x15],
          ![false, false, false, false, false, false],
          ![false, false, false, false, false, false],
          ![x04, x14, false, false, false, !x45],
          ![x05, x15, false, false, !x45, false]] : Fin 6 → Fin 6 → Bool) = (fun i j => decide (edge 1 i j)) ∧
    (![![false, false, x02, x03, false, !x05],
          ![false, false, x12, x13, false, !x15],
          ![x02, x12, false, (!x23 && y23), false, !x25],
          ![x03, x13, (!x23 && y23), false, false, !x35],
          ![false, false, false, false, false, false],
          ![!x05, !x15, !x25, !x35, false, false]] : Fin 6 → Fin 6 → Bool) = (fun i j => decide (edge 2 i j)) ∧
    (![![false, false, !x02, !x03, !x04, false],
          ![false, false, !x12, !x13, !x14, false],
          ![!x02, !x12, false, (!x23 && !y23), !x24, false],
          ![!x03, !x13, (!x23 && !y23), false, !x34, false],
          ![!x04, !x14, !x24, !x34, false, false],
          ![false, false, false, false, false, false]] : Fin 6 → Fin 6 → Bool) = (fun i j => decide (edge 3 i j)) := by
  subst home
  have turn (k : Fin 4) (i j : Fin 6) : decide (edge k i j) = decide (edge k j i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨symm k i j, symm k j i⟩
  have zero (k : Fin 4) (i j : Fin 6)
      (bad : (![0,0,1,1,2,3] : Fin 6 → Fin 4) i = k ∨
             (![0,0,1,1,2,3] : Fin 6 → Fin 4) j = k ∨ i = j ∨ (i = 0 ∧ j = 1)) :
      false = decide (edge k i j) := by
    symm
    apply decide_eq_false
    intro h
    obtain ⟨u,v,w⟩ := locality k i j h
    rcases bad with a|b|c|⟨rfl,rfl⟩
    · exact u a
    · exact v b
    · exact w c
    exact gap k h
  have flip (p q : Fin 4) (i j : Fin 6) (ij : i < j)
      (ok : i ≠ 0 ∨ j ≠ 1) (pq : p ≠ q)
      (lim : ∀ k : Fin 4, (![0,0,1,1,2,3] : Fin 6 → Fin 4) i ≠ k →
        (![0,0,1,1,2,3] : Fin 6 → Fin 4) j ≠ k → k = p ∨ k = q) :
      (!decide (edge p i j)) = decide (edge q i j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    have u := unique i j ij ok
    refine ⟨fun nope => ?_,fun h g => pq (u.unique g h)⟩
    obtain ⟨k,hk,_⟩ := u
    obtain ⟨a,b,_⟩ := locality k i j hk
    rcases lim k a b with rfl|rfl
    · exact (nope hk).elim
    · exact hk
  have u23 := unique 2 3 (by decide) (by decide)
  have second : (!decide (edge 0 2 3) && decide (edge 2 2 3)) = decide (edge 2 2 3) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨fun g => (by decide : (0 : Fin 4) ≠ 2) (u23.unique g h),h⟩⟩
  have third : (!decide (edge 0 2 3) && !decide (edge 2 2 3)) = decide (edge 3 2 3) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    refine ⟨?_,fun h => ⟨fun g => (by decide : (0 : Fin 4) ≠ 3) (u23.unique g h),
      fun g => (by decide : (2 : Fin 4) ≠ 3) (u23.unique g h)⟩⟩
    rintro ⟨no0,no2⟩
    obtain ⟨k,hk,_⟩ := u23
    have a := (locality k 2 3 hk).1
    fin_cases k
    · exact (no0 hk).elim
    · exact (a rfl).elim
    · exact (no2 hk).elim
    · exact hk
  refine ⟨decide (edge 0 2 3),
    decide (edge 0 2 4),
    decide (edge 0 2 5),
    decide (edge 0 3 4),
    decide (edge 0 3 5),
    decide (edge 0 4 5),
    decide (edge 1 0 4),
    decide (edge 1 0 5),
    decide (edge 1 1 4),
    decide (edge 1 1 5),
    decide (edge 2 0 2),
    decide (edge 2 0 3),
    decide (edge 2 1 2),
    decide (edge 2 1 3),
    decide (edge 2 2 3), ?_, ?_, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j
    · exact zero 0 0 0 (by decide)
    · exact zero 0 0 1 (by decide)
    · exact zero 0 0 2 (by decide)
    · exact zero 0 0 3 (by decide)
    · exact zero 0 0 4 (by decide)
    · exact zero 0 0 5 (by decide)
    · exact (zero 0 0 1 (by decide)).trans (turn 0 0 1)
    · exact zero 0 1 1 (by decide)
    · exact zero 0 1 2 (by decide)
    · exact zero 0 1 3 (by decide)
    · exact zero 0 1 4 (by decide)
    · exact zero 0 1 5 (by decide)
    · exact (zero 0 0 2 (by decide)).trans (turn 0 0 2)
    · exact (zero 0 1 2 (by decide)).trans (turn 0 1 2)
    · exact zero 0 2 2 (by decide)
    · exact rfl
    · exact rfl
    · exact rfl
    · exact (zero 0 0 3 (by decide)).trans (turn 0 0 3)
    · exact (zero 0 1 3 (by decide)).trans (turn 0 1 3)
    · exact (turn 0 2 3)
    · exact zero 0 3 3 (by decide)
    · exact rfl
    · exact rfl
    · exact (zero 0 0 4 (by decide)).trans (turn 0 0 4)
    · exact (zero 0 1 4 (by decide)).trans (turn 0 1 4)
    · exact (turn 0 2 4)
    · exact (turn 0 3 4)
    · exact zero 0 4 4 (by decide)
    · exact rfl
    · exact (zero 0 0 5 (by decide)).trans (turn 0 0 5)
    · exact (zero 0 1 5 (by decide)).trans (turn 0 1 5)
    · exact (turn 0 2 5)
    · exact (turn 0 3 5)
    · exact (turn 0 4 5)
    · exact zero 0 5 5 (by decide)
  · funext i j
    fin_cases i <;> fin_cases j
    · exact zero 1 0 0 (by decide)
    · exact zero 1 0 1 (by decide)
    · exact zero 1 0 2 (by decide)
    · exact zero 1 0 3 (by decide)
    · exact rfl
    · exact rfl
    · exact (zero 1 0 1 (by decide)).trans (turn 1 0 1)
    · exact zero 1 1 1 (by decide)
    · exact zero 1 1 2 (by decide)
    · exact zero 1 1 3 (by decide)
    · exact rfl
    · exact rfl
    · exact (zero 1 0 2 (by decide)).trans (turn 1 0 2)
    · exact (zero 1 1 2 (by decide)).trans (turn 1 1 2)
    · exact zero 1 2 2 (by decide)
    · exact zero 1 2 3 (by decide)
    · exact zero 1 2 4 (by decide)
    · exact zero 1 2 5 (by decide)
    · exact (zero 1 0 3 (by decide)).trans (turn 1 0 3)
    · exact (zero 1 1 3 (by decide)).trans (turn 1 1 3)
    · exact (zero 1 2 3 (by decide)).trans (turn 1 2 3)
    · exact zero 1 3 3 (by decide)
    · exact zero 1 3 4 (by decide)
    · exact zero 1 3 5 (by decide)
    · exact (turn 1 0 4)
    · exact (turn 1 1 4)
    · exact (zero 1 2 4 (by decide)).trans (turn 1 2 4)
    · exact (zero 1 3 4 (by decide)).trans (turn 1 3 4)
    · exact zero 1 4 4 (by decide)
    · exact flip 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
    · exact (turn 1 0 5)
    · exact (turn 1 1 5)
    · exact (zero 1 2 5 (by decide)).trans (turn 1 2 5)
    · exact (zero 1 3 5 (by decide)).trans (turn 1 3 5)
    · exact (flip 0 1 4 5 (by decide) (by decide) (by decide) (by decide)).trans (turn 1 4 5)
    · exact zero 1 5 5 (by decide)
  · funext i j
    fin_cases i <;> fin_cases j
    · exact zero 2 0 0 (by decide)
    · exact zero 2 0 1 (by decide)
    · exact rfl
    · exact rfl
    · exact zero 2 0 4 (by decide)
    · exact flip 1 2 0 5 (by decide) (by decide) (by decide) (by decide)
    · exact (zero 2 0 1 (by decide)).trans (turn 2 0 1)
    · exact zero 2 1 1 (by decide)
    · exact rfl
    · exact rfl
    · exact zero 2 1 4 (by decide)
    · exact flip 1 2 1 5 (by decide) (by decide) (by decide) (by decide)
    · exact (turn 2 0 2)
    · exact (turn 2 1 2)
    · exact zero 2 2 2 (by decide)
    · exact second
    · exact zero 2 2 4 (by decide)
    · exact flip 0 2 2 5 (by decide) (by decide) (by decide) (by decide)
    · exact (turn 2 0 3)
    · exact (turn 2 1 3)
    · exact (second).trans (turn 2 2 3)
    · exact zero 2 3 3 (by decide)
    · exact zero 2 3 4 (by decide)
    · exact flip 0 2 3 5 (by decide) (by decide) (by decide) (by decide)
    · exact (zero 2 0 4 (by decide)).trans (turn 2 0 4)
    · exact (zero 2 1 4 (by decide)).trans (turn 2 1 4)
    · exact (zero 2 2 4 (by decide)).trans (turn 2 2 4)
    · exact (zero 2 3 4 (by decide)).trans (turn 2 3 4)
    · exact zero 2 4 4 (by decide)
    · exact zero 2 4 5 (by decide)
    · exact (flip 1 2 0 5 (by decide) (by decide) (by decide) (by decide)).trans (turn 2 0 5)
    · exact (flip 1 2 1 5 (by decide) (by decide) (by decide) (by decide)).trans (turn 2 1 5)
    · exact (flip 0 2 2 5 (by decide) (by decide) (by decide) (by decide)).trans (turn 2 2 5)
    · exact (flip 0 2 3 5 (by decide) (by decide) (by decide) (by decide)).trans (turn 2 3 5)
    · exact (zero 2 4 5 (by decide)).trans (turn 2 4 5)
    · exact zero 2 5 5 (by decide)
  · funext i j
    fin_cases i <;> fin_cases j
    · exact zero 3 0 0 (by decide)
    · exact zero 3 0 1 (by decide)
    · exact flip 2 3 0 2 (by decide) (by decide) (by decide) (by decide)
    · exact flip 2 3 0 3 (by decide) (by decide) (by decide) (by decide)
    · exact flip 1 3 0 4 (by decide) (by decide) (by decide) (by decide)
    · exact zero 3 0 5 (by decide)
    · exact (zero 3 0 1 (by decide)).trans (turn 3 0 1)
    · exact zero 3 1 1 (by decide)
    · exact flip 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
    · exact flip 2 3 1 3 (by decide) (by decide) (by decide) (by decide)
    · exact flip 1 3 1 4 (by decide) (by decide) (by decide) (by decide)
    · exact zero 3 1 5 (by decide)
    · exact (flip 2 3 0 2 (by decide) (by decide) (by decide) (by decide)).trans (turn 3 0 2)
    · exact (flip 2 3 1 2 (by decide) (by decide) (by decide) (by decide)).trans (turn 3 1 2)
    · exact zero 3 2 2 (by decide)
    · exact third
    · exact flip 0 3 2 4 (by decide) (by decide) (by decide) (by decide)
    · exact zero 3 2 5 (by decide)
    · exact (flip 2 3 0 3 (by decide) (by decide) (by decide) (by decide)).trans (turn 3 0 3)
    · exact (flip 2 3 1 3 (by decide) (by decide) (by decide) (by decide)).trans (turn 3 1 3)
    · exact (third).trans (turn 3 2 3)
    · exact zero 3 3 3 (by decide)
    · exact flip 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
    · exact zero 3 3 5 (by decide)
    · exact (flip 1 3 0 4 (by decide) (by decide) (by decide) (by decide)).trans (turn 3 0 4)
    · exact (flip 1 3 1 4 (by decide) (by decide) (by decide) (by decide)).trans (turn 3 1 4)
    · exact (flip 0 3 2 4 (by decide) (by decide) (by decide) (by decide)).trans (turn 3 2 4)
    · exact (flip 0 3 3 4 (by decide) (by decide) (by decide) (by decide)).trans (turn 3 3 4)
    · exact zero 3 4 4 (by decide)
    · exact zero 3 4 5 (by decide)
    · exact (zero 3 0 5 (by decide)).trans (turn 3 0 5)
    · exact (zero 3 1 5 (by decide)).trans (turn 3 1 5)
    · exact (zero 3 2 5 (by decide)).trans (turn 3 2 5)
    · exact (zero 3 3 5 (by decide)).trans (turn 3 3 5)
    · exact (zero 3 4 5 (by decide)).trans (turn 3 4 5)
    · exact zero 3 5 5 (by decide)

end FourFam
end

section
namespace FourFam
open Finset

set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 4096 in
/- Global labels refer to lines, independently of the local node labels.
Lines 0 and 1 are the disjoint pair. Lines 2 and 3 belong to the other
family with two sevens. The remaining families have lines 4 and 5.
Each bit xij chooses the missed set containing the intersection of
i and j. The pair 23 needs a second bit because three sets are possible.
The degree tests discard partial assignments before the later bits
are introduced. -/
set_option maxHeartbeats 8000000 in
theorem graph_kernel :
    ∀ x23 x24 x25 x34 x35 x45 : Bool,
    let e0 : Fin 6 → Fin 6 → Bool :=
        ![![false, false, false, false, false, false],
          ![false, false, false, false, false, false],
          ![false, false, false, x23, x24, x25],
          ![false, false, x23, false, x34, x35],
          ![false, false, x24, x34, false, x45],
          ![false, false, x25, x35, x45, false]]
    let u0 := univ.filter (fun i => (![0,0,1,1,2,3] : Fin 6 → Fin 4) i ≠ 0)
    let d0 (i : Fin 6) := (univ.filter (fun j => e0 i j = true)).card
    let c0 (n : ℕ) := (u0.filter (fun i => d0 i = n)).card
    (c0 0 = 1 ∧ c0 1 = 2 ∧ c0 2 = 1) →
    ∀ x04 x05 x14 x15 : Bool,
    let e1 : Fin 6 → Fin 6 → Bool :=
        ![![false, false, false, false, x04, x05],
          ![false, false, false, false, x14, x15],
          ![false, false, false, false, false, false],
          ![false, false, false, false, false, false],
          ![x04, x14, false, false, false, !x45],
          ![x05, x15, false, false, !x45, false]]
    let u1 := univ.filter (fun i => (![0,0,1,1,2,3] : Fin 6 → Fin 4) i ≠ 1)
    let d1 (i : Fin 6) := (univ.filter (fun j => e1 i j = true)).card
    let c1 (n : ℕ) := (u1.filter (fun i => d1 i = n)).card
    (c1 0 = 1 ∧ c1 1 = 2 ∧ c1 2 = 1) →
    ∀ x02 x03 x12 x13 y23 r2 : Bool,
    let e2 : Fin 6 → Fin 6 → Bool :=
        ![![false, false, x02, x03, false, !x05],
          ![false, false, x12, x13, false, !x15],
          ![x02, x12, false, (!x23 && y23), false, !x25],
          ![x03, x13, (!x23 && y23), false, false, !x35],
          ![false, false, false, false, false, false],
          ![!x05, !x15, !x25, !x35, false, false]]
    let u2 := univ.filter (fun i => (![0,0,1,1,2,3] : Fin 6 → Fin 4) i ≠ 2)
    let d2 (i : Fin 6) := (univ.filter (fun j => e2 i j = true)).card
    let c2 (n : ℕ) := (u2.filter (fun i => d2 i = n)).card
    ((r2 = true ∧ c2 1 = 1 ∧ c2 2 = 3 ∧ c2 3 = 1 ∧
      ∀ i ∈ u2, ∀ j ∈ u2, i ≠ j → d2 j = 3 → e2 i j ≠ true → d2 i ≠ 1) ∨
      (r2 = false ∧ c2 1 = 2 ∧ c2 2 = 1 ∧ c2 3 = 2 ∧ (d2 2 ≤ 1 ∨ d2 3 ≤ 1))) →
    ∀ r3 : Bool,
    let e3 : Fin 6 → Fin 6 → Bool :=
        ![![false, false, !x02, !x03, !x04, false],
          ![false, false, !x12, !x13, !x14, false],
          ![!x02, !x12, false, (!x23 && !y23), !x24, false],
          ![!x03, !x13, (!x23 && !y23), false, !x34, false],
          ![!x04, !x14, !x24, !x34, false, false],
          ![false, false, false, false, false, false]]
    let u3 := univ.filter (fun i => (![0,0,1,1,2,3] : Fin 6 → Fin 4) i ≠ 3)
    let d3 (i : Fin 6) := (univ.filter (fun j => e3 i j = true)).card
    let c3 (n : ℕ) := (u3.filter (fun i => d3 i = n)).card
    ((r3 = true ∧ c3 1 = 1 ∧ c3 2 = 3 ∧ c3 3 = 1 ∧
      ∀ i ∈ u3, ∀ j ∈ u3, i ≠ j → d3 j = 3 → e3 i j ≠ true → d3 i ≠ 1) ∨
      (r3 = false ∧ c3 1 = 2 ∧ c3 2 = 1 ∧ c3 3 = 2 ∧ (d3 2 ≤ 1 ∨ d3 3 ≤ 1))) →
    let a0 (i : Fin 6) := d0 i = 2
    let a1 (i : Fin 6) := d1 i = 2
    let t2 (i : Fin 6) := r2 = true ∧ d2 i = 3
    let a2 (i : Fin 6) := d2 i = 3 ∨ ∃ j ∈ u2, i ≠ j ∧ t2 j ∧ e2 i j ≠ true
    let t3 (i : Fin 6) := r3 = true ∧ d3 i = 3
    let a3 (i : Fin 6) := d3 i = 3 ∨ ∃ j ∈ u3, i ≠ j ∧ t3 j ∧ e3 i j ≠ true
    (∀ i ∈ u0, i = 2 ∨ i = 3 → a0 i → e0 2 3 = true) →
    (∀ i ∈ u2, i = 2 ∨ i = 3 → a2 i → e2 2 3 = true) →
    (∀ i ∈ u3, i = 2 ∨ i = 3 → a3 i → e3 2 3 = true) →
    (∀ i ∈ u0, i ∈ u2 → a0 i → ¬ t2 i) →
    (∀ i ∈ u1, i ∈ u2 → a1 i → ¬ t2 i) →
    (∀ i ∈ u3, i ∈ u2 → a3 i → ¬ t2 i) →
    (∀ i ∈ u0, i ∈ u3 → a0 i → ¬ t3 i) →
    (∀ i ∈ u1, i ∈ u3 → a1 i → ¬ t3 i) →
    (∀ i ∈ u2, i ∈ u3 → a2 i → ¬ t3 i) →
    False := by
  decide +kernel

end FourFam
end

section
namespace FourFam
open Finset
open scoped Classical

theorem graph_witness
    (U : Finset (Fin 6)) (edge : Fin 6 → Fin 6 → Prop) (active rich : Fin 6 → Prop)
    (shapes :
      let deg (i : Fin 6) := (univ.filter (edge i)).card
      let count (n : ℕ) := (U.filter (fun i => deg i = n)).card
      (count 1 = 2 ∧ count 2 = 1 ∧ count 3 = 2 ∧ (∀ i ∈ U, deg i = 3 → active i) ∧
        (deg 2 ≤ 1 ∨ deg 3 ≤ 1)) ∨
      (count 1 = 1 ∧ count 2 = 3 ∧ count 3 = 1 ∧
        (∀ i ∈ U, deg i = 3 → rich i ∧ active i) ∧
        (∀ i ∈ U, ∀ j ∈ U, i ≠ j → deg j = 3 → ¬ edge i j → active i ∧ deg i ≠ 1))) :
    ∃ r : Bool,
      let d (i : Fin 6) := (univ.filter (edge i)).card
      let c (n : ℕ) := (U.filter (fun i => d i = n)).card
      let t (i : Fin 6) := r = true ∧ d i = 3
      let a (i : Fin 6) := d i = 3 ∨ ∃ j ∈ U, i ≠ j ∧ t j ∧ ¬ edge i j
      ((r = true ∧ c 1 = 1 ∧ c 2 = 3 ∧ c 3 = 1 ∧
        ∀ i ∈ U, ∀ j ∈ U, i ≠ j → d j = 3 → ¬ edge i j → d i ≠ 1) ∨
       (r = false ∧ c 1 = 2 ∧ c 2 = 1 ∧ c 3 = 2 ∧ (d 2 ≤ 1 ∨ d 3 ≤ 1))) ∧
      (∀ i ∈ U, a i → active i) ∧ (∀ i ∈ U, t i → rich i) := by
  rcases shapes with ⟨u,v,w,act,gap⟩ | ⟨u,v,w,act,opp⟩
  · refine ⟨false,Or.inr ⟨rfl,u,v,w,gap⟩,?_,?_⟩
    · rintro i hi (h | ⟨j,_,_,⟨h,_⟩,_⟩)
      · exact act i hi h
      · contradiction
    · rintro i _ ⟨h,_⟩
      contradiction
  · refine ⟨true,Or.inl ⟨rfl,u,v,w,fun i hi j hj ne d e => (opp i hi j hj ne d e).2⟩,?_,?_⟩
    · rintro i hi (h | ⟨j,hj,ne,⟨_,d⟩,e⟩)
      · exact (act i hi h).2
      · exact (opp i hi j hj ne d e).1
    · rintro i hi ⟨_,h⟩
      exact (act i hi h).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem graph_contradiction
    (home : Fin 6 → Fin 4) (home_eq : home = ![0,0,1,1,2,3])
    (edge : Fin 4 → Fin 6 → Fin 6 → Prop)
    (locality : ∀ k i j, edge k i j → home i ≠ k ∧ home j ≠ k ∧ i ≠ j)
    (symm : ∀ k i j, edge k i j → edge k j i)
    (gap : ∀ k, ¬ edge k 0 1)
    (unique : ∀ i j, i < j → (i ≠ 0 ∨ j ≠ 1) → ∃! k, edge k i j)
    (active rich : Fin 4 → Fin 6 → Prop)
    (inactive : ∀ k t i, home i ≠ k → home i ≠ t → k ≠ t → active k i → ¬ rich t i)
    (doubled : ∀ k i, home i ≠ k → i = 2 ∨ i = 3 → active k i → edge k 2 3)
    (small : ∀ k : Fin 4, k < 2 →
      let U := univ.filter (fun i => home i ≠ k)
      let deg (i : Fin 6) := (univ.filter (edge k i)).card
      let count (n : ℕ) := (U.filter (fun i => deg i = n)).card
      count 0 = 1 ∧ count 1 = 2 ∧ count 2 = 1 ∧ ∀ i ∈ U, deg i = 2 → active k i)
    (large : ∀ k : Fin 4, 2 ≤ k →
      let U := univ.filter (fun i => home i ≠ k)
      let deg (i : Fin 6) := (univ.filter (edge k i)).card
      let count (n : ℕ) := (U.filter (fun i => deg i = n)).card
      (count 1 = 2 ∧ count 2 = 1 ∧ count 3 = 2 ∧ (∀ i ∈ U, deg i = 3 → active k i) ∧
        (deg 2 ≤ 1 ∨ deg 3 ≤ 1)) ∨
      (count 1 = 1 ∧ count 2 = 3 ∧ count 3 = 1 ∧
        (∀ i ∈ U, deg i = 3 → rich k i ∧ active k i) ∧
        (∀ i ∈ U, ∀ j ∈ U, i ≠ j → deg j = 3 → ¬ edge k i j → active k i ∧ deg i ≠ 1))) :
    False := by
  obtain ⟨x23,x24,x25,x34,x35,x45,x04,x05,x14,x15,x02,x03,x12,x13,y23,m0,m1,m2,m3⟩ :=
    graph_bits home home_eq edge locality symm gap unique
  obtain ⟨u0,v0,w0,a0⟩ := small 0 (by decide)
  obtain ⟨u1,v1,w1,a1⟩ := small 1 (by decide)
  obtain ⟨r2,q2,a2,t2⟩ := graph_witness (univ.filter (fun i => home i ≠ 2))
    (edge 2) (active 2) (rich 2) (large 2 (by decide))
  obtain ⟨r3,q3,a3,t3⟩ := graph_witness (univ.filter (fun i => home i ≠ 3))
    (edge 3) (active 3) (rich 3) (large 3 (by decide))
  subst home
  have h0 := graph_kernel x23 x24 x25 x34 x35 x45
  simp only [m0,ne_eq,decide_eq_true_eq] at h0
  have h1 := h0 ⟨u0,v0,w0⟩ x04 x05 x14 x15
  simp only [m1,decide_eq_true_eq] at h1
  have h2 := h1 ⟨u1,v1,w1⟩ x02 x03 x12 x13 y23 r2
  simp only [m2,decide_eq_true_eq] at h2
  have h3 := h2 q2 r3
  simp only [m3,decide_eq_true_eq] at h3
  refine h3 q3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun i hi s h => doubled 0 i (mem_filter.mp hi).2 s (a0 i hi h)
  · exact fun i hi s h => doubled 2 i (mem_filter.mp hi).2 s (a2 i hi h)
  · exact fun i hi s h => doubled 3 i (mem_filter.mp hi).2 s (a3 i hi h)
  · exact fun i hi hj ai tj => inactive 0 2 i (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (by decide) (a0 i hi ai) (t2 i hj tj)
  · exact fun i hi hj ai tj => inactive 1 2 i (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (by decide) (a1 i hi ai) (t2 i hj tj)
  · exact fun i hi hj ai tj => inactive 3 2 i (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (by decide) (a3 i hi ai) (t2 i hj tj)
  · exact fun i hi hj ai tj => inactive 0 3 i (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (by decide) (a0 i hi ai) (t3 i hj tj)
  · exact fun i hi hj ai tj => inactive 1 3 i (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (by decide) (a1 i hi ai) (t3 i hj tj)
  · exact fun i hi hj ai tj => inactive 2 3 i (mem_filter.mp hi).2 (mem_filter.mp hj).2
      (by decide) (a2 i hi ai) (t3 i hj tj)

end FourFam
end

section
namespace FourFam
open Finset
open scoped Classical

private theorem low_degree {α : Type} [DecidableEq α] {U : Finset (Fin 6)}
    {carrier : Fin 6 → Finset α} {deg : Fin 6 → ℕ} {M : Finset α}
    (h2 : 2 ∈ U) (h3 : 3 ∈ U)
    (third : ∀ x ∈ M, x ∈ carrier 2 → x ∈ carrier 3 →
      ∀ i : Fin 6, i ≠ 2 → i ≠ 3 → x ∉ carrier i)
    (n2 : (U.filter fun i => deg i = 2).card = 1)
    (n3 : (U.filter fun i => deg i = 3).card = 2)
    (conc : ∃ x ∈ M, ∀ i ∈ U, 2 ≤ deg i → x ∈ carrier i) :
    deg 2 ≤ 1 ∨ deg 3 ≤ 1 := by
  by_contra! high
  obtain ⟨x,xm,hx⟩ := conc
  have small : (U.filter fun i => deg i = 2) ∪ (U.filter fun i => deg i = 3) ⊆
      ({2,3} : Finset (Fin 6)) := by
    intro i hi
    have hit : x ∈ carrier i := by
      rcases mem_union.mp hi with h | h
      · exact hx i (mem_filter.mp h).1 (mem_filter.mp h).2.ge
      · exact hx i (mem_filter.mp h).1 (by rw [(mem_filter.mp h).2]; decide)
    simp only [mem_insert, mem_singleton]
    by_contra! n
    exact third x xm (hx 2 h2 high.1) (hx 3 h3 high.2) i n.1 n.2 hit
  have dis : Disjoint (U.filter fun i => deg i = 2) (U.filter fun i => deg i = 3) := by
    simp only [disjoint_left,mem_filter]
    grind
  have lim := card_le_card small
  rw [card_union_of_disjoint dis,n2,n3] at lim
  exact (by decide : ¬ 1 + 2 ≤ ({2,3} : Finset (Fin 6)).card) lim

theorem joint
    (home : Fin 6 → Fin 4) (home_eq : home = ![0,0,1,1,2,3])
    (edge : Fin 4 → Fin 6 → Fin 6 → Prop)
    (locality : ∀ k i j, edge k i j → home i ≠ k ∧ home j ≠ k ∧ i ≠ j)
    (symm : ∀ k i j, edge k i j → edge k j i)
    (gap : ∀ k, ¬ edge k 0 1)
    (unique : ∀ i j, i < j → (i ≠ 0 ∨ j ≠ 1) → ∃! k, edge k i j)
    (active rich : Fin 4 → Fin 6 → Prop)
    (inactive : ∀ k t i, home i ≠ k → home i ≠ t → k ≠ t → active k i → ¬ rich t i)
    (doubled : ∀ k i, home i ≠ k → i = 2 ∨ i = 3 → active k i → edge k 2 3)
    {α : Type} [DecidableEq α] (l : Fin 6 → Finset α) (li : Function.Injective l)
    (M : Fin 4 → Finset α) (useL : Fin 4 → Finset α → Prop)
    (act : ∀ k i, useL k (l i) → active k i)
    (ri : ∀ k i, (l i ∩ M k).card = 3 → rich k i)
    (third : ∀ k, ∀ x ∈ M k, x ∈ l 2 → x ∈ l 3 →
      ∀ i : Fin 6, i ≠ 2 → i ≠ 3 → x ∉ l i)
    (edge_def : ∀ k i j, edge k i j ↔ i ≠ j ∧ (l i ∩ l j ∩ M k).Nonempty)
    (lab : ∀ k, let U := univ.filter (fun i => home i ≠ k)
      ∃ p : Fin 6 → α, Function.Injective p ∧ univ.image p = M k ∧
        ∃ t : Finset α → Fin 7, Set.InjOn t ↑(U.image l) ∧
          ∀ a ∈ U.image l, a ∩ M k = (pattern (t a)).image p ∧ (3 ≤ t a → useL k a))
    (pay : ∀ k, let U := univ.filter (fun i => home i ≠ k)
      (∑ i ∈ U, (univ.filter (edge k i)).card) + 20 = 6 * U.card) : False := by
  have localData (k : Fin 4) :=
    local_transfer (U := univ.filter (fun i => home i ≠ k)) (carrier := l)
      (M := M k) (active := active k) (rich := rich k) (edge := edge k) (used := useL k)
      li.injOn (lab k) (fun i _ => act k i) (fun i _ => ri k i) (by
        intro i _ j
        exact ⟨fun e => ⟨mem_filter.mpr ⟨mem_univ _,(locality k i j e).2.1⟩,
          (edge_def k i j).mp e⟩, fun e => (edge_def k i j).mpr e.2⟩)
  apply graph_contradiction home home_eq edge locality symm gap unique active rich inactive doubled
  · intro k hk
    have sz : (univ.filter fun i => home i ≠ k).card = 4 := by
      rw [home_eq]
      fin_cases k <;> first | decide | exact absurd hk (by decide)
    apply (localData k).1 sz
    have h := pay k
    dsimp only at h
    rw [sz] at h
    exact Nat.add_right_cancel h
  · intro k hk
    have sz : (univ.filter fun i => home i ≠ k).card = 5 := by
      rw [home_eq]
      fin_cases k <;> first | decide | exact absurd hk (by decide)
    have h := pay k
    dsimp only at h
    rw [sz] at h
    rcases (localData k).2 sz (by exact Nat.add_right_cancel h) with ⟨a,b,c,d,e⟩ | r
    · exact Or.inl ⟨a,b,c,d,low_degree (by rw [home_eq]; fin_cases k <;> first | decide | exact absurd hk (by decide))
        (by rw [home_eq]; fin_cases k <;> first | decide | exact absurd hk (by decide)) (third k) b c e⟩
    · exact Or.inr r
end FourFam
end

section
namespace FourFam
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem closedSix :
    OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H1 := by
  apply OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.main
  intro X gc line cap flat low M G g fam priv sep small Z zs lim pair total per L all six gaps repr bad core bounds
  let home : Fin 6 → Fin 4 := ![0,0,1,1,2,3]
  have full (D) (hd : D ∈ G) : DenseFamily X D := by
    obtain ⟨u,v,w⟩ := (fam D).mp hd
    exact ⟨v,u,w⟩
  have incl : L ⊆ G.biUnion id := filter_subset _ _
  have lines (a) (ha : a ∈ L) : IsLine X a := by
    obtain ⟨D,hD,ad⟩ := mem_biUnion.mp (incl ha)
    exact (full D hD).2.1 a ad
  have seven (a) (ha : a ∈ L) : a.card = 7 := (mem_filter.mp ha).2
  have mr (a) (ha : a ∈ L) (b) (hb : b ∈ L) (n : a ≠ b) : (a ∩ b).card ≤ 1 :=
    (lines a ha).overlap (lines b hb) n
  obtain ⟨A,l,ai,li,ag,ll,loc,gap⟩ := label g six incl
    (fun R r Q q ne => (sep R r Q q ne).1)
    (fun R r => ⟨(bounds R r).1,(bounds R r).2.1⟩) bad (home := home) rfl
  have ag' (k) : A k ∈ G := ag ▸ mem_image_of_mem A (mem_univ k)
  let edge (k : Fin 4) (i j : Fin 6) := i ≠ j ∧ (l i ∩ l j ∩ M (A k)).Nonempty
  obtain ⟨locality,sym,gap',unique,energy⟩ := assign (X := X) (fun a ha => (lines a ha).sub)
    mr (fun R r Q q ne => (sep R r Q q ne).2) core gaps ai li ag ll loc gap
  let U (k : Fin 4) := univ.filter fun i => home i ≠ k
  have count (k) : (L \ A k).card = (U k).card := by
    have e : (U k).image l = L \ A k := (energy k).1
    rw [← e,card_image_of_injective _ li]
  have two : ∀ a ∈ L \ A 1, (a ∩ M (A 1)).card = 2 :=
    ((bounds (A 1) (ag' 1)).2.2.2.2.1 ((count _).trans (by decide))).1
  obtain ⟨inactive,doubled,third⟩ := active_bridge gc g sep full seven
    (home := home) rfl ai li ag ll loc two unique
  refine joint home rfl edge locality sym gap' unique
    (fun k i => Active X (A k) (l i)) (fun k i => (l i ∩ M (A k)).card = 3)
    inactive doubled l li (fun k => M (A k)) (fun k => Active X (A k))
    (fun _ _ h => h) (fun _ _ h => h) third (fun _ _ _ => Iff.rfl) ?_ ?_
  · intro k
    have e : (U k).image l = L \ A k := (energy k).1
    have h := (bounds (A k) (ag' k)).2.2
    have sz : (L \ A k).card = 4 ∨ (L \ A k).card = 5 := by
      rw [count]
      fin_cases k <;> decide
    have side : 3 ≤ ((M (A k)).powerset.filter fun s => IsLine (M (A k)) s ∧ s.card = 3).card :=
      (small (A k) (ag' k)).2.2.1.1
    have result := geometry_labels gc (full (A k) (ag' k)) (M := M (A k)) rfl side
      (L := L \ A k) (fun t ht => lines t (mem_sdiff.mp ht).1) sz h.2.1
      (fun q => (h.2.2.1 q).1)
      (fun q t ht rich => ⟨(h.2.2.2.1 q t ht rich).1,(h.2.2.2.1 q t ht rich).2.1⟩)
    rw [← e] at result
    exact result
  · intro k
    have e : (∑ i ∈ U k, (univ.filter (edge k i)).card) + 20 = 6 * (U k).card := by
      rw [(energy k).2, ← count]
      exact (bounds (A k) (ag' k)).2.2.1
    refine Eq.trans ?_ e
    apply congrArg (· + 20)
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ext j
    simp only [mem_filter]
end FourFam
end

/-- The six-line branch of the four-family reduction. -/
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  exact OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.main FourFam.closedSix FourFam.no_two_doubles
