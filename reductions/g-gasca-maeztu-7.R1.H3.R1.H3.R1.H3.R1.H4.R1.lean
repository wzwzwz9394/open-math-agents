import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Four full families force at most six seven-node lines

Count ordered pairs of seven-node traces meeting at a missed node.
If k such traces are outside the family, they hit its six missed
nodes at least twice each. They produce at least 6k - 20 ordered pairs. When all hits are pairs, use the
three or more sides on the six nodes to improve the degree estimate.

The incidence argument and family assumptions build on #376753.
The degree-seven statement was adapted by @thatoneguy006.
-/

open Finset
open scoped Classical
namespace FourFam
variable {α : Type} [DecidableEq α]



theorem occ (R : Finset (Finset α)) (M : Finset α) :
    ∑ x ∈ M, (R.filter fun l => x ∈ l).card = ∑ a ∈ R, (a ∩ M).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_filter]
  simp [filter_mem_eq_inter,inter_comm]



theorem counts {R : Finset (Finset α)} {M : Finset α} {x : α} (hx : x ∈ M)
    (meet : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (k : ℕ) (hits : ∀ a ∈ R, (a ∩ M).card = k+1) :
    ((R.filter fun a => x ∈ a).biUnion fun a => (a ∩ M).erase x).card = (R.filter fun l => x ∈ l).card * k := by
  rw [card_biUnion]
  · rw [sum_congr rfl (g := fun _ => k) ?_,sum_const,smul_eq_mul]
    intro a ha
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    rw [card_erase_of_mem (mem_inter.mpr ⟨xa,hx⟩),hits a ha]
    omega
  · intro a ha b hb ne
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    obtain ⟨hb,xb⟩ := mem_filter.mp hb
    refine disjoint_left.mpr fun y hy hz => ?_
    exact (mem_erase.mp hy).1 (card_le_one.mp (meet a ha b hb ne)
      y (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hy).2).1,
        (mem_inter.mp (mem_erase.mp hz).2).1⟩) x (mem_inter.mpr ⟨xa,xb⟩))

theorem pencil {R T : Finset (Finset α)} {M : Finset α} {x : α}
    (six : M.card = 6) (hx : x ∈ M)
    (mr : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (mt : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (both : ∀ a ∈ R, ∀ b ∈ T, (a ∩ b).card ≤ 1)
    (hr : ∀ a ∈ R, (a ∩ M).card = 2)
    (ht : ∀ a ∈ T, (a ∩ M).card = 3) :
    (R.filter fun l => x ∈ l).card + 2 * (T.filter fun l => x ∈ l).card ≤ 5 := by
  let Y (S : Finset (Finset α)) :=
    (S.filter fun a => x ∈ a).biUnion fun a => (a ∩ M).erase x
  have sub (S) : Y S ⊆ M.erase x := by
    intro y hy
    obtain ⟨a,_,hy⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hy).1,(mem_inter.mp (mem_erase.mp hy).2).2⟩
  have dj : Disjoint (Y R) (Y T) := by
    refine disjoint_left.mpr fun y hy hz => ?_
    obtain ⟨a,ha,hy⟩ := mem_biUnion.mp hy
    obtain ⟨b,hb,hz⟩ := mem_biUnion.mp hz
    obtain ⟨ha,xa⟩ := mem_filter.mp ha
    obtain ⟨hb,xb⟩ := mem_filter.mp hb
    exact (mem_erase.mp hy).1 (card_le_one.mp (both a ha b hb)
      y (mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hy).2).1,
        (mem_inter.mp (mem_erase.mp hz).2).1⟩) x (mem_inter.mpr ⟨xa,xb⟩))
  have sz := card_le_card (union_subset (sub R) (sub T))
  rw [card_union_of_disjoint dj,card_erase_of_mem hx,six] at sz
  have h1 : (Y R).card = (R.filter fun l => x ∈ l).card * 1 := counts hx mr 1 hr
  have h2 : (Y T).card = (T.filter fun l => x ∈ l).card * 2 := counts hx mt 2 ht
  omega

theorem local_bound {R T : Finset (Finset α)} {M : Finset α}
    (six : M.card = 6) (many : 4 ≤ R.card)
    (mr : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    (mt : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1)
    (both : ∀ a ∈ R, (a ∩ M).card = 2 → ∀ b ∈ T, (a ∩ b).card ≤ 1)
    (hr : ∀ a ∈ R, 2 ≤ (a ∩ M).card)
    (ht : ∀ a ∈ T, (a ∩ M).card = 3)
    (sides : 3 ≤ T.card) :
    6 * R.card ≤ (∑ x ∈ M, (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1)) + 20 := by
  have lower : 2 * R.card ≤ ∑ x ∈ M, (R.filter fun l => x ∈ l).card := by
    rw [occ,mul_comm]
    simpa using (sum_le_sum hr : (∑ _a ∈ R, 2) ≤ _)
  by_cases four : R.card = 4
  · have pw : ∀ x ∈ M, 2 * (R.filter fun l => x ∈ l).card ≤ (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) + 2 := by
      intro x _
      by_cases l : (R.filter fun l => x ∈ l).card ≤ 2
      · generalize (R.filter fun l => x ∈ l).card = n at *
        interval_cases n <;> omega
      have g := Nat.mul_le_mul_left ((R.filter fun l => x ∈ l).card) (show 2 ≤ (R.filter fun l => x ∈ l).card - 1 by omega)
      omega
    have s := sum_le_sum pw
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at s
    omega
  by_cases all : ∀ a ∈ R, (a ∩ M).card = 2
  · have st : (∑ x ∈ M, (T.filter fun l => x ∈ l).card) = T.card * 3 := by
      rw [occ,sum_congr rfl ht,sum_const,smul_eq_mul]
    have pw : ∀ x ∈ M, 4 * (R.filter fun l => x ∈ l).card + 2 * (T.filter fun l => x ∈ l).card ≤ (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) + 8 := by
      intro x hx
      have e := pencil six hx mr mt (fun a ha => both a ha (all a ha)) all ht
      generalize (R.filter fun l => x ∈ l).card = n at *
      have lim : n ≤ 5 := by omega
      interval_cases n <;> omega
    have s := sum_le_sum pw
    rw [sum_add_distrib,← mul_sum,← mul_sum,st,sum_add_distrib,sum_const,smul_eq_mul,six] at s
    omega
  · push Not at all
    obtain ⟨a,ha,ne⟩ := all
    have more : 2 * R.card < ∑ x ∈ M, (R.filter fun l => x ∈ l).card := by
      rw [occ,mul_comm]
      have h := hr a ha
      have step : (∑ _l ∈ R, 2) < (∑ l ∈ R, (l ∩ M).card) :=
        sum_lt_sum hr ⟨a,ha,by omega⟩
      simpa using step
    have pw : ∀ x ∈ M, 2 * (R.filter fun l => x ∈ l).card ≤ (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) + 2 := by
      intro x _
      by_cases l : (R.filter fun l => x ∈ l).card ≤ 2
      · generalize (R.filter fun l => x ∈ l).card = n at *
        interval_cases n <;> omega
      have g := Nat.mul_le_mul_left ((R.filter fun l => x ∈ l).card) (show 2 ≤ (R.filter fun l => x ∈ l).card - 1 by omega)
      omega
    have s := sum_le_sum pw
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at s
    by_cases wide : 6 ≤ R.card
    · have second : ∀ x ∈ M, 4 * (R.filter fun l => x ∈ l).card ≤ (R.filter fun l => x ∈ l).card * ((R.filter fun l => x ∈ l).card - 1) + 6 := by
        intro x _
        by_cases l : (R.filter fun l => x ∈ l).card ≤ 4
        · generalize (R.filter fun l => x ∈ l).card = n at *
          interval_cases n <;> omega
        have g := Nat.mul_le_mul_left ((R.filter fun l => x ∈ l).card) (show 4 ≤ (R.filter fun l => x ∈ l).card - 1 by omega)
        omega
      have h := sum_le_sum second
      rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,six] at h
      omega
    · omega

theorem ordered {L : Finset (Finset α)} {X : Finset α}
    (sub : ∀ a ∈ L, a ⊆ X)
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) :
    (∑ x ∈ X, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) + (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card)
      ≤ L.card * (L.card - 1) := by
  let W (a : Finset α) := ∑ b ∈ L.erase a, (b ∩ a).card
  have count (a) (ha : a ∈ L) :
      (∑ x ∈ a, ((L.filter fun l => x ∈ l).card - 1)) = W a := by
    unfold W
    rw [← occ]
    apply sum_congr rfl
    intro x hx
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨ha,hx⟩)]
  have eq : (∑ x ∈ X, (L.filter fun l => x ∈ l).card * ((L.filter fun l => x ∈ l).card - 1)) = ∑ a ∈ L, W a := by
    conv_lhs =>
      arg 2
      ext x
      lhs
      rw [card_filter]
    simp only [sum_mul,ite_mul,one_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub a ha),count a ha]
  have bound (a) (ha : a ∈ L) :
      W a + ((L.erase a).filter (Disjoint a)).card ≤ L.card - 1 := by
    unfold W
    rw [card_filter,← sum_add_distrib]
    have p (b) (hb : b ∈ L.erase a) :
        (b ∩ a).card + (if Disjoint a b then 1 else 0) ≤ 1 := by
      have q := mr b (mem_erase.mp hb).2 a ha (mem_erase.mp hb).1
      split_ifs with d
      · rw [disjoint_iff_inter_eq_empty.mp d.symm]
        simp
      · omega
    have add := sum_le_sum p
    simpa [card_erase_of_mem ha] using add
  rw [eq,← sum_add_distrib]
  have p := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at p
  exact p

theorem sum_bound {X : Finset α} {G : Finset (Finset (Finset α))} {L : Finset (Finset α)}
    (sub : ∀ a ∈ L, a ⊆ X)
    (mr : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (g : G.card = 4) (M : Finset (Finset α) → Finset α)
    (ms : ∀ R ∈ G, M R ⊆ X)
    (dis : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint (M R) (M Q))
    (incl : L ⊆ G.biUnion id)
    (sep : ∀ R ∈ G, ∀ Q ∈ G, R ≠ Q → Disjoint R Q)
    (three : ∀ R ∈ G, (L ∩ R).card ≤ 3)
    (pay : ∀ R ∈ G, 4 ≤ (L \ R).card →
      6 * (L \ R).card ≤ (∑ x ∈ M R, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) + 20) :
    L.card ≤ 6 ∧ (L.card = 6 → (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2) := by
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
  have cap : L.card ≤ 12 := by
    have u := sum_le_sum three
    rw [← num,sum_const,smul_eq_mul,g] at u
    exact u
  constructor
  · by_contra! big
    generalize L.card = n at upper t cap big
    interval_cases n <;> omega
  · intro count
    rw [count] at upper t
    omega

end FourFam
namespace FourFam
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

theorem pay {X : Finset (ℝ × ℝ)} {R L : Finset (Finset (ℝ × ℝ))}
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
    (many : 4 ≤ (L \ R).card) :
    6 * (L \ R).card ≤ (∑ x ∈ X \ R.biUnion id, ((L \ R).filter fun l => x ∈ l).card * (((L \ R).filter fun l => x ∈ l).card - 1)) + 20 := by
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
  refine local_bound size many (fun a ha b hb ne =>
    meet X a _ (small a ha).1 (small b hb).1 ne)
    (fun a ha b hb ne => meet M a b (ts a ha).1 (ts b hb).1 ne) ?_ hit ?_ sides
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

end FourFam
open Finset
open scoped Classical
namespace SixFamily

theorem four {α : Type} [DecidableEq α] {G : Finset (Finset (Finset α))}
    {X : Finset α} {line : Finset α → Prop} (g : G.card = 4)
    (c : ∀ R ∈ G, (R.biUnion id).card = 30)
    (lim : ∀ l, line l → (l ∩ (X \ G.biUnion (fun R => X \ R.biUnion id))).card +
      (G.filter fun R => l ∉ R).card * (l.card - 5) ≤ l.card)
    (total : (∑ R ∈ G, ∑ l ∈ R, l.card) ≤ 123) :
    (∀ l, line l → l.card = 7 → l ∈ G.biUnion id) ∧
    ∃ R ∈ G, (R : Set (Finset α)).PairwiseDisjoint id := by
  constructor
  · intro l hl seven
    by_contra bad
    have eq : (G.filter fun R => l ∉ R) = G := by
      apply filter_true_of_mem
      exact fun R hr h => bad (mem_biUnion.mpr ⟨R,hr,h⟩)
    have e := lim l hl
    rw [eq,g,seven] at e
    omega
  · have ex : ∃ R ∈ G, (∑ l ∈ R, l.card) ≤ 30 := by
      by_contra! bad
      have e : (∑ _R ∈ G, 31) ≤ ∑ R ∈ G, ∑ l ∈ R, l.card :=
        sum_le_sum fun R hr => bad R hr
      rw [sum_const,g,smul_eq_mul] at e
      omega
    obtain ⟨R,hr,b⟩ := ex
    refine ⟨R,hr,?_⟩
    intro l hl t ht ne
    apply disjoint_iff_inter_eq_empty.mpr
    apply card_eq_zero.mp
    have sub : R.biUnion id ⊆ (l ∪ t) ∪ ((R.erase l).erase t).biUnion id := by
      intro x hx
      obtain ⟨m,hm,h⟩ := mem_biUnion.mp hx
      by_cases a : m = l
      · subst m
        exact mem_union_left _ (mem_union_left _ h)
      by_cases z : m = t
      · subst m
        exact mem_union_left _ (mem_union_right _ h)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨m,mem_erase.mpr ⟨z,mem_erase.mpr ⟨a,hm⟩⟩,h⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [c R hr] at h
    have p := card_union_add_card_inter l t
    have sum : (((R.erase l).erase t).biUnion id).card ≤ ∑ m ∈ (R.erase l).erase t, m.card :=
      card_biUnion_le
    have u := add_sum_erase R (fun m => m.card) hl
    have v := add_sum_erase (R.erase l) (fun m => m.card) (mem_erase.mpr ⟨ne.symm,ht⟩)
    change (l ∩ t).card = 0
    omega

end SixFamily

namespace OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1
open Finset OMA.S_g_gasca_maeztu_7
open scoped Classical

/-- At most five seven-node traces. -/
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
      L.card ≤ 5 → False

/-- Six seven-node traces, with at most one disjoint pair. -/
def H2 : Prop :=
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
      (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2 → False

theorem main : H1 → H2 → OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 X gc line cap flat low M G g fam priv sep small reuse Z zs lim pair total per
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
  let L := (G.biUnion id).filter fun l => l.card = 7
  have lines (a) (ha : a ∈ L) : line X a ∧ a.card = 7 := by
    obtain ⟨mem,sz⟩ := mem_filter.mp ha
    obtain ⟨R,hR,ar⟩ := mem_biUnion.mp mem
    exact ⟨((fam R).mp hR).1 a ar,sz⟩
  have full (R) (hR : R ∈ G) : (R.biUnion id).card = 30 := ((fam R).mp hR).2.2
  have three (R) (hR : R ∈ G) : (L ∩ R).card ≤ 3 := by
    have base (l) (hl : l ∈ R) : 5 + (if l ∈ L then 2 else 0) ≤ l.card := by
      split_ifs with h
      · exact (mem_filter.mp h).2.ge
      · exact (priv R hR l hl).trans (card_le_card sdiff_subset)
    have q := sum_le_sum base
    rw [sum_add_distrib,sum_const,smul_eq_mul,((fam R).mp hR).2.1,← sum_filter,
      filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul] at q
    have top := per R hR
    omega
  obtain ⟨seven,_⟩ := SixFamily.four (X := X) (line := line X) g full lim total
  have bound : L.card ≤ 6 ∧ (L.card = 6 →
      (∑ a ∈ L, ((L.erase a).filter (Disjoint a)).card) ≤ 2) := by
    refine FourFam.sum_bound (fun a ha => subset _ (lines a ha).1)
      (fun a ha b hb ne => meet X a b (lines a ha).1 (lines b hb).1 ne)
      g M (fun _ _ => sdiff_subset) (fun R hr Q hq ne => (sep R hr Q hq ne).2)
      (filter_subset _ _) (fun R hr Q hq ne => (sep R hr Q hq ne).1)
      three ?_
    intro R hR many
    obtain ⟨rl,w,rc⟩ := (fam R).mp hR
    exact FourFam.pay meet gc.1 lines rl w rc (small R hR).2.2.1.1 many
  have all (l) (hl : line X l) (sz : l.card = 7) : l ∈ L :=
    mem_filter.mpr ⟨seven l hl sz,sz⟩
  by_cases few : L.card ≤ 5
  · exact h1 X gc cap flat low G g fam priv sep small zs lim pair total per all few
  · have six : L.card = 6 := by
      have := bound.1
      omega
    exact h2 X gc cap flat low G g fam priv sep small zs lim pair total per all six (bound.2 six)

end OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H3_R1_H4_R1
