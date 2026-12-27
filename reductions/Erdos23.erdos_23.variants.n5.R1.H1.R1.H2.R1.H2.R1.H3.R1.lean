import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1.H3.R1 of step Erdos23.erdos_23.variants.n5.R1.H1.R1.H2.R1.H2.R1.H3
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381822

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1

/- First suppose there is an independent nine-set A. A deficit
   estimate forces 88 edges and an exterior vertex of degree eight
   seeing at least six members of A. All exterior degree deficit
   is on its one or two exterior neighbors (H1).

   Otherwise look at the graph on the vertices of degree eight.
   If bipartite, it has sides of sizes eight and seven or eight.
   A supermodularity argument gives a vertex on the second side
   seeing the entire first side (H2).

   In the remaining case a shortest odd cycle has length five.
   Maximize the number z of vertices missing the cycle and then
   minimize the sum of squares of the single-hit counts. Only
   6-z vertices see fewer than two cycle vertices. Their incidences
   determine adjacency on the double-hit classes (H3, H4).

   The two-cut estimate left_over is also used in my sibling
   reduction https://github.com/lefttosolve2/open-math-agents/pull/382176. -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (A : Finset (Fin 23))
      (L : ℕ) (u : Fin 23),
    let s (x : Fin 23) := (F.neighborFinset x ∩ A).card
    let T := F.neighborFinset u ∩ Aᶜ
    F.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
    (∀ x, F.degree x ≤ 8) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 9) →
    F.edgeFinset.card = 88 → A.card = 9 → (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) →
    L = (∑ x ∈ Aᶜ, (8 - F.degree x)) →
    (∀ x ∈ Aᶜ, 1 ≤ (F.neighborFinset x ∩ Aᶜ).card ∧ 2 ≤ s x ∧
      (s x = 2 → F.degree x + L = 8)) →
    u ∈ Aᶜ → F.degree u = 8 → 6 ≤ s u →
    (∑ y ∈ T, (8 - F.degree y)) = L → (∀ y ∈ T, s y + s u = 9) → False

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U V : Finset (Fin 23)),
    let L := (U ∪ V)ᶜ
    let ind (T : Finset (Fin 23)) := ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y
    F.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
    (∀ x, F.degree x ≤ 8) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 8) →
    F.edgeFinset.card = 88 → Disjoint U V → U.card = 8 → (7 ≤ V.card ∧ V.card ≤ 8) →
    ind U → ind V → (∀ x, x ∈ U ∪ V ↔ F.degree x = 8) →
    (∃ v ∈ V, F.neighborFinset v = U) →
    (∀ u ∈ U, ∀ v ∈ V, F.Adj u v ↔ ∀ x ∈ F.neighborFinset u ∩ L, ¬ F.Adj v x) →
    (∀ x ∈ L, L.card ≤ F.degree x + 1 ∧ F.degree x ≤ 7) →
    (∀ T ⊆ L, ind T →
      (L.card = 7 → 3 * T.card ≤ (∑ x ∈ T, (F.neighborFinset x ∩ U).card) + 1) ∧
      (L.card = 8 → 7 * T.card ≤ 2*(∑ x ∈ T, (F.neighborFinset x ∩ U).card) + 4)) →
    (∀ v ∈ V, (F.neighborFinset v ∩ L).card = 0 ∨ 3 ≤ (F.neighborFinset v ∩ L).card) →
    False

def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)),
    let cyc (U : Finset (Fin 23)) := U.card = 5 ∧
      (∀ x ∈ U, F.degree x = 8 ∧ (F.neighborFinset x ∩ U).card = 2) ∧
      ∀ x, (F.neighborFinset x ∩ U).card ≤ 2
    let Z (U : Finset (Fin 23)) := univ.filter fun x => (F.neighborFinset x ∩ U).card = 0
    let W (U : Finset (Fin 23)) := univ.filter fun x => (F.neighborFinset x ∩ U).card = 1
    let sq (U : Finset (Fin 23)) := ∑ x ∈ U, (F.neighborFinset x ∩ W U).card^2
    F.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
    (∀ x, F.degree x ≤ 8) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 8) →
    88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 92 →
    (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y) →
    cyc U →
    (∀ V, cyc V →
      (Z V).card ≤ (Z U).card ∧ ((Z V).card = (Z U).card → sq U ≤ sq V)) →
    2 * (Z U).card + (W U).card = 6 →
    (∀ x y, (F.neighborFinset x ∩ U).card = 2 → (F.neighborFinset y ∩ U).card = 2 →
      (F.Adj x y ↔
        Disjoint (F.neighborFinset x ∩ U) (F.neighborFinset y ∩ U) ∧
        ∀ z, (F.neighborFinset z ∩ U).card ≤ 1 → F.Adj x z → ¬ F.Adj y z)) →
    1 ≤ (Z U).card → False

def H4 : Prop :=
  ∀ (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (U : Finset (Fin 23)),
    let cyc (U : Finset (Fin 23)) := U.card = 5 ∧
      (∀ x ∈ U, F.degree x = 8 ∧ (F.neighborFinset x ∩ U).card = 2) ∧
      ∀ x, (F.neighborFinset x ∩ U).card ≤ 2
    let Z (U : Finset (Fin 23)) := univ.filter fun x => (F.neighborFinset x ∩ U).card = 0
    let W (U : Finset (Fin 23)) := univ.filter fun x => (F.neighborFinset x ∩ U).card = 1
    let sq (U : Finset (Fin 23)) := ∑ x ∈ U, (F.neighborFinset x ∩ W U).card^2
    F.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z) →
    (∀ x, F.degree x ≤ 8) →
    (∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) →
    (∀ I : Finset (Fin 23), (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 8) →
    88 ≤ F.edgeFinset.card → F.edgeFinset.card ≤ 92 →
    (∀ x, 3 ≤ F.degree x ∧ 22 ≤ ∑ y ∈ F.neighborFinset x, F.degree y) →
    cyc U →
    (∀ V, cyc V →
      (Z V).card ≤ (Z U).card ∧ ((Z V).card = (Z U).card → sq U ≤ sq V)) →
    2 * (Z U).card + (W U).card = 6 →
    (∀ x y, (F.neighborFinset x ∩ U).card = 2 → (F.neighborFinset y ∩ U).card = 2 →
      (F.Adj x y ↔
        Disjoint (F.neighborFinset x ∩ U) (F.neighborFinset y ∩ U) ∧
        ∀ z, (F.neighborFinset z ∩ U).card ≤ 1 → F.Adj x z → ¬ F.Adj y z)) →
    (Z U).card = 0 → False

/- A coloring of the graph induced by H either splits H in two,
   or there is a closed odd walk made entirely of vertices of H. -/
lemma split_or_odd (F : SimpleGraph (Fin 23)) (H : Finset (Fin 23)) :
    (∃ U ⊆ H, (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) ∧
       (∀ x ∈ H \ U, ∀ y ∈ H \ U, ¬ F.Adj x y)) ∨
    (∃ n : ℕ, n % 2 = 1 ∧ ∃ c : ℕ → Fin 23,
      c n = c 0 ∧ ∀ i < n, c i ∈ H ∧ F.Adj (c i) (c (i+1))) := by
  classical
  let G := F.induce (↑H : Set (Fin 23))
  by_cases col : G.Colorable 2
  · left
    obtain ⟨f⟩ := col
    let U := H.filter fun v => ∃ hv : v ∈ H, f ⟨v,hv⟩ = 0
    refine ⟨U,filter_subset _ _,?_,?_⟩
    · intro x hx y hy xy
      obtain ⟨a,u⟩ := (mem_filter.mp hx).2
      obtain ⟨b,v⟩ := (mem_filter.mp hy).2
      have ne : f ⟨x,a⟩ ≠ f ⟨y,b⟩ := f.valid (show G.Adj ⟨x,a⟩ ⟨y,b⟩ from xy)
      exact ne (u.trans v.symm)
    intro x hx y hy xy
    obtain ⟨a,na⟩ := mem_sdiff.mp hx
    obtain ⟨b,nb⟩ := mem_sdiff.mp hy
    have u : f ⟨x,a⟩ ≠ 0 := fun e => na (mem_filter.mpr ⟨a,a,e⟩)
    have v : f ⟨y,b⟩ ≠ 0 := fun e => nb (mem_filter.mpr ⟨b,b,e⟩)
    have ne : f ⟨x,a⟩ ≠ f ⟨y,b⟩ := f.valid (show G.Adj ⟨x,a⟩ ⟨y,b⟩ from xy)
    omega
  right
  rw [two_colorable_iff_forall_loop_even] at col
  push Not at col
  obtain ⟨x,w,odd⟩ := col
  have parity : w.length % 2 = 1 := by
    by_contra fail
    apply odd
    exact ⟨w.length / 2,by omega⟩
  refine ⟨w.length,parity,fun i => (w.getVert i).1,?_,?_⟩
  · simp only [w.getVert_length,w.getVert_zero]
  · exact fun i hi => ⟨(w.getVert i).2,w.adj_getVert_succ hi⟩

/- Walk around the shorter odd segment or replace an even segment
   by the two edges through a common neighbor. Minimality leaves
   only the two possible cyclic gaps of length two. -/
lemma two_gaps (F : SimpleGraph (Fin 23)) (H : Finset (Fin 23))
    (n : ℕ) (odd : n % 2 = 1) (c : ℕ → Fin 23) (close : c n = c 0)
    (step : ∀ i < n, c i ∈ H ∧ F.Adj (c i) (c (i+1)))
    (best : ∀ r : ℕ, r % 2 = 1 → ∀ w : ℕ → Fin 23, w r = w 0 →
      (∀ i < r, w i ∈ H ∧ F.Adj (w i) (w (i+1))) → n ≤ r)
    {x : Fin 23} (xh : x ∈ H)
    {i j : ℕ} (ij : i < j) (jn : j < n) (xi : F.Adj x (c i)) (xj : F.Adj x (c j)) :
    j = i+2 ∨ j+2 = i+n := by
  by_cases a : (j-i) % 2 = 1
  · let w := fun k : ℕ => if k = 0 ∨ k = j-i+2 then x else c (i+k-1)
    have bound : n ≤ j-i+2 := by
      refine best _ (by omega) w (by simp [w]) ?_
      intro k hk
      by_cases z : k = 0
      · subst k
        simpa [w,show 1 ≠ j-i+2 by omega] using And.intro xh xi
      by_cases e : k+1 = j-i+2
      · have val : w k = c j := by
          simp only [w,if_neg (show ¬(k = 0 ∨ k = j-i+2) by omega)]
          rw [show i+k-1 = j by omega]
        have last : w (k+1) = x := if_pos (Or.inr e)
        rw [val,last]
        exact ⟨(step _ jn).1,xj.symm⟩
      have nz : ¬(k = 0 ∨ k = j-i+2) := by omega
      have ne : ¬(k+1 = 0 ∨ k+1 = j-i+2) := by omega
      simp only [w,if_neg nz,if_neg ne]
      rw [show i+(k+1)-1 = (i+k-1)+1 by omega]
      exact step _ (by omega)
    omega
  let w := fun k : ℕ => if k ≤ i then c k else if k = i+1 then x else c (k+j-i-2)
  have bound : n ≤ n-(j-i)+2 := by
    refine best _ (by omega) w ?_ ?_
    · have a1 : ¬ n-(j-i)+2 ≤ i := by omega
      have a2 : n-(j-i)+2 ≠ i+1 := by omega
      simp only [w,if_neg a1,if_neg a2,if_pos (Nat.zero_le i)]
      rw [show n-(j-i)+2+j-i-2 = n by omega,close]
    intro k hk
    by_cases small : k < i
    · simp only [w,if_pos small.le,if_pos (show k+1 ≤ i from small)]
      exact step k (by omega)
    by_cases eq : k = i
    · subst k
      simp only [w,if_pos le_rfl, if_neg (show ¬ i+1 ≤ i by omega)]
      exact ⟨(step _ (by omega : i < n)).1,xi.symm⟩
    by_cases mid : k = i+1
    · subst k
      simp only [w,if_neg (show ¬ i+1 ≤ i by omega),if_neg (show ¬ i+1+1 ≤ i by omega),
        if_neg (show i+1+1 ≠ i+1 by omega)]
      rw [show i+1+1+j-i-2 = j by omega]
      exact ⟨xh,xj⟩
    simp only [w,if_neg (show ¬ k ≤ i by omega),if_neg (show ¬ k+1 ≤ i by omega),
      if_neg mid,if_neg (show k+1 ≠ i+1 by omega)]
    rw [show k+1+j-i-2 = (k+j-i-2)+1 by omega]
    exact step _ (by omega)
  omega

lemma thin_walk (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (n : ℕ) (odd : n % 2 = 1) (c : ℕ → Fin 23) (close : c n = c 0)
    (edges : ∀ i < n, F.Adj (c i) (c (i+1))) (x : Fin 23) :
    2 * ((range n).filter fun i => F.Adj x (c i)).card + 1 ≤ n := by
  let v (i : ℕ) : ℕ := if F.Adj x (c i) then 1 else 0
  have one (i) (hi : i ∈ range n) : v i + v (i+1) ≤ 1 := by
    have d := disj_edge F tf (edges i (mem_range.mp hi))
    have no : ¬(F.Adj x (c i) ∧ F.Adj x (c (i+1))) :=
      fun h => disjoint_left.mp d ((F.mem_neighborFinset _ _).mpr h.1.symm)
        ((F.mem_neighborFinset _ _).mpr h.2.symm)
    dsimp only [v]
    split_ifs <;> first | omega | tauto
  have same : (∑ i ∈ range n, v (i+1)) = ∑ i ∈ range n, v i := by
    have a := sum_range_succ v n
    have b := sum_range_succ' v n
    have eq : v n = v 0 := by simp only [v,close]
    omega
  have bound := sum_le_sum one
  rw [sum_add_distrib,same,sum_const,card_range,smul_eq_mul,mul_one] at bound
  rw [card_filter]
  change 2 * (∑ i ∈ range n, v i) + 1 ≤ n
  omega

lemma deficit_sum (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (top : ∀ x, F.degree x ≤ 8) :
    (∑ x, (8 - F.degree x)) + 2*F.edgeFinset.card = 184 := by
  rw [← F.sum_degrees_eq_twice_card_edges,← sum_add_distrib]
  calc
    _ = ∑ _x : Fin 23, 8 := sum_congr rfl fun x _ => Nat.sub_add_cancel (top x)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

lemma short_odd (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3) (lo : 88 ≤ F.edgeFinset.card) (top : ∀ x, F.degree x ≤ 8)
    (H : Finset (Fin 23)) (high : ∀ v, v ∈ H ↔ F.degree v = 8)
    (n : ℕ) (odd : n % 2 = 1) (c : ℕ → Fin 23) (close : c n = c 0)
    (step : ∀ i < n, c i ∈ H ∧ F.Adj (c i) (c (i+1)))
    (best : ∀ r : ℕ, r % 2 = 1 → ∀ w : ℕ → Fin 23, w r = w 0 →
      (∀ i < r, w i ∈ H ∧ F.Adj (w i) (w (i+1))) → n ≤ r) :
    n = 5 := by
  have large : 5 ≤ n := by
    have e := (step 0 (by omega)).2
    by_contra! no
    rcases show n = 1 ∨ n = 3 by omega with rfl|rfl
    · exact e.ne close.symm
    have a := (step 1 (by decide)).2
    have b := (step 2 (by decide)).2
    change F.Adj (c 2) (c 3) at b
    rw [close] at b
    exact disjoint_left.mp (disj_edge F tf e)
      ((F.mem_neighborFinset _ _).mpr b.symm) ((F.mem_neighborFinset _ _).mpr a)
  by_contra fail
  have size : 7 ≤ n := by omega
  let I (x) := (range n).filter fun i => F.Adj x (c i)
  have high_limit (x) (hx : x ∈ H) : (I x).card ≤ 2 := by
    by_contra! no
    obtain ⟨i,j,k,hi,hj,hk,ij,ik,jk⟩ := two_lt_card_iff.mp no
    have pair {a b} (ha : a ∈ I x) (hb : b ∈ I x) (ne : a ≠ b) :
        a+2 = b ∨ b+2 = a ∨ a+2 = b+n ∨ b+2 = a+n := by
      obtain ⟨a1,xa⟩ := mem_filter.mp ha
      obtain ⟨b1,xb⟩ := mem_filter.mp hb
      rcases lt_or_gt_of_ne ne with ab|ba
      · have := two_gaps F H n odd c close step best hx ab (mem_range.mp b1) xa xb
        omega
      have := two_gaps F H n odd c close step best hx ba (mem_range.mp a1) xb xa
      omega
    have m1 := pair hi hj ij
    have m2 := pair hi hk ik
    have m3 := pair hj hk jk
    omega
  have cap (x : Fin 23) (_ : x ∈ (univ : Finset (Fin 23))) :
      2 * (I x).card ≤ 4 + (8 - F.degree x)*(n-5) := by
    by_cases h : x ∈ H
    · have := high_limit x h
      omega
    have d := top x
    have ne := mt (high x).mpr h
    have le : n-5 ≤ (8 - F.degree x)*(n-5) := Nat.le_mul_of_pos_left _ (by omega)
    have a : 2 * (I x).card + 1 ≤ n := thin_walk F tf n odd c close (fun i hi => (step i hi).2) x
    omega
  have count : (∑ x, (I x).card) = n*8 := by
    dsimp only [I]
    simp_rw [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ range n, 8 := by
        refine sum_congr rfl fun i hi => ?_
        have h : univ.filter (fun x => F.Adj x (c i)) = F.neighborFinset (c i) := by
          ext x; simp [mem_neighborFinset,adj_comm]
        rw [← card_filter,h,card_neighborFinset_eq_degree]
        exact (high _).mp (step i (mem_range.mp hi)).1
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  have pay := sum_le_sum cap
  rw [← mul_sum,count,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← sum_mul] at pay
  have capD : (∑ x, (8 - F.degree x)) ≤ 8 := by
    have := deficit_sum F top
    omega
  have restrict := Nat.mul_le_mul_right (n-5) capD
  omega

lemma five_points (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (c : ℕ → Fin 23) (close : c 5 = c 0)
    (step : ∀ i < 5, F.degree (c i) = 8 ∧ F.Adj (c i) (c (i+1))) :
    ∃ U : Finset (Fin 23), U.card = 5 ∧
      (∀ x ∈ U, F.degree x = 8 ∧ (F.neighborFinset x ∩ U).card = 2) ∧
      ∀ x, (F.neighborFinset x ∩ U).card ≤ 2 := by
  obtain ⟨d0,e0⟩ := step 0 (by decide)
  obtain ⟨d1,e1⟩ := step 1 (by decide)
  obtain ⟨d2,e2⟩ := step 2 (by decide)
  obtain ⟨d3,e3⟩ := step 3 (by decide)
  obtain ⟨d4,e4⟩ := step 4 (by decide)
  change F.Adj (c 4) (c 5) at e4
  rw [close] at e4
  have ne {x y z w : Fin 23} (a : F.Adj x y) (b : F.Adj y z) (d : F.Adj z w) :
      x ≠ w := by
    rintro rfl
    exact disjoint_left.mp (disj_edge F tf b)
      ((F.mem_neighborFinset _ _).mpr a.symm) ((F.mem_neighborFinset _ _).mpr d)
  have n02 := (ne e2 e3 e4).symm
  have n03 := ne e0 e1 e2
  have n13 := (ne e3 e4 e0).symm
  have n14 := ne e1 e2 e3
  have n24 := (ne e4 e0 e1).symm
  let U : Finset (Fin 23) := {c 0,c 1,c 2,c 3,c 4}
  have eqU : U = (range 5).image c := by
    ext x
    rw [show range 5 = {0,1,2,3,4} by decide]
    simp [U]
  have small (x) : (F.neighborFinset x ∩ U).card ≤ 2 := by
    have cap := thin_walk F tf 5 (by decide) c close (fun i hi => (step i hi).2) x
    have sub : F.neighborFinset x ∩ U ⊆ ((range 5).filter (fun i => F.Adj x (c i))).image c := by
      intro y hy
      rw [eqU] at hy
      obtain ⟨xy,mem⟩ := mem_inter.mp hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(F.mem_neighborFinset _ _).mp xy⟩,rfl⟩
    exact ((card_le_card sub).trans card_image_le).trans (by omega)
  have lower {x y z} (xy : F.Adj x y) (xz : F.Adj x z) (yz : y ≠ z)
      (hy : y ∈ U) (hz : z ∈ U) : (F.neighborFinset x ∩ U).card = 2 := by
    have sub : ({y,z} : Finset (Fin 23)) ⊆ F.neighborFinset x ∩ U := by
      simp [insert_subset_iff,mem_neighborFinset,xy,xz,hy,hz]
    have l := card_le_card sub
    rw [card_pair yz] at l
    exact le_antisymm (small x) l
  refine ⟨U,?_,?_,small⟩
  · simp [U,e0.ne,e1.ne,e2.ne,e3.ne,e4.ne.symm,n02,n03,n13,n14,n24]
  intro x hx
  simp only [U,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl
  · exact ⟨d0,lower e0 e4.symm n14 (by simp [U]) (by simp [U])⟩
  · exact ⟨d1,lower e0.symm e1 n02 (by simp [U]) (by simp [U])⟩
  · exact ⟨d2,lower e1.symm e2 n13 (by simp [U]) (by simp [U])⟩
  · exact ⟨d3,lower e2.symm e3 n24 (by simp [U]) (by simp [U])⟩
  · exact ⟨d4,lower e4 e3.symm n03 (by simp [U]) (by simp [U])⟩

lemma high_dichotomy (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3) (lo : 88 ≤ F.edgeFinset.card) (top : ∀ x, F.degree x ≤ 8)
    (H : Finset (Fin 23)) (high : ∀ v, v ∈ H ↔ F.degree v = 8) :
    (∃ U ⊆ H, (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) ∧
       (∀ x ∈ H \ U, ∀ y ∈ H \ U, ¬ F.Adj x y)) ∨
    (∃ U : Finset (Fin 23), U.card = 5 ∧
      (∀ x ∈ U, F.degree x = 8 ∧ (F.neighborFinset x ∩ U).card = 2) ∧
      ∀ x, (F.neighborFinset x ∩ U).card ≤ 2) := by
  classical
  rcases split_or_odd F H with a|a
  · exact Or.inl a
  right
  let P (n : ℕ) := n%2 = 1 ∧ ∃ c : ℕ → Fin 23, c n = c 0 ∧
    ∀ i < n, c i ∈ H ∧ F.Adj (c i) (c (i+1))
  change ∃ n, P n at a
  let n := Nat.find a
  obtain ⟨odd,c,close,step⟩ := (show P n from Nat.find_spec a)
  have short : n = 5 := by
    refine short_odd F tf lo top H high n odd c close step ?_
    intro r ho w hw h
    exact Nat.find_min' a ⟨ho,w,hw,h⟩
  rw [short] at close step
  exact five_points F tf c close fun i hi => ⟨(high _).mp (step i hi).1,(step i hi).2⟩

lemma high_size (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (top : ∀ x, F.degree x ≤ 8)
    (H : Finset (Fin 23)) (high : ∀ v, v ∈ H ↔ F.degree v = 8) :
    2 * F.edgeFinset.card ≤ H.card + 161 := by
  have bound : (∑ x ∈ Hᶜ, F.degree x) ≤ ∑ _x ∈ Hᶜ, 7 := by
    refine sum_le_sum fun x hx => ?_
    have ne := mt (high x).mpr (mem_compl.mp hx)
    have := top x
    omega
  have same : (∑ x ∈ H, F.degree x) = H.card*8 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => (high x).mp hx
  have all := sum_add_sum_compl H (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges,same] at all
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at bound
  have h : H.card ≤ 23 := card_le_univ H
  omega

lemma high_sides (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (top : ∀ x, F.degree x ≤ 8) (lo : 88 ≤ F.edgeFinset.card)
    (width : ∀ U : Finset (Fin 23), (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ 8)
    (H : Finset (Fin 23)) (high : ∀ v, v ∈ H ↔ F.degree v = 8)
    (U : Finset (Fin 23)) (sub : U ⊆ H)
    (left : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (right : ∀ x ∈ H \ U, ∀ y ∈ H \ U, ¬ F.Adj x y) :
    F.edgeFinset.card = 88 ∧
    ∃ S ⊆ H, S.card = 8 ∧ (7 ≤ (H \ S).card ∧ (H \ S).card ≤ 8) ∧
       (∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y) ∧ (∀ x ∈ H \ S, ∀ y ∈ H \ S, ¬ F.Adj x y) := by
  have b := high_size F top H high
  have l := width U left
  have r := width _ right
  have eq := card_sdiff_of_subset sub
  have le := card_le_card sub
  refine ⟨by omega,?_⟩
  by_cases a : U.card = 8
  · exact ⟨U,sub,a,⟨by omega,r⟩,left,right⟩
  refine ⟨H \ U,sdiff_subset,by omega,?_⟩
  have e : H \ (H \ U) = U := by
    ext x; simp only [mem_sdiff]
    exact ⟨fun h => by by_contra no; exact h.2 ⟨h.1,no⟩,fun h => ⟨sub h,fun no => no.2 h⟩⟩
  rw [e]
  exact ⟨⟨by omega,l⟩,right,left⟩

/- Among the high five-cycles maximize the number of vertices
   missing the cycle, then balance those seeing just one anchor. -/
lemma balance_cycle (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (ex : ∃ U : Finset (Fin 23), U.card = 5 ∧
      (∀ x ∈ U, F.degree x = 8 ∧ (F.neighborFinset x ∩ U).card = 2) ∧
      ∀ x, (F.neighborFinset x ∩ U).card ≤ 2) :
    let cyc (U : Finset (Fin 23)) := U.card = 5 ∧
      (∀ x ∈ U, F.degree x = 8 ∧ (F.neighborFinset x ∩ U).card = 2) ∧
      ∀ x, (F.neighborFinset x ∩ U).card ≤ 2
    let Z (U : Finset (Fin 23)) := univ.filter fun x => (F.neighborFinset x ∩ U).card = 0
    let W (U : Finset (Fin 23)) := univ.filter fun x => (F.neighborFinset x ∩ U).card = 1
    let sq (U : Finset (Fin 23)) := ∑ x ∈ U, (F.neighborFinset x ∩ W U).card^2
    ∃ U, cyc U ∧ ∀ V, cyc V →
      (Z V).card ≤ (Z U).card ∧ ((Z V).card = (Z U).card → sq U ≤ sq V) := by
  classical
  intro cyc Z W sq
  let R := univ.filter cyc
  have ne : R.Nonempty := by
    obtain ⟨U,hu⟩ := ex
    exact ⟨U,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  obtain ⟨X,hx,mx⟩ := exists_max_image R (fun U => (Z U).card) ne
  let T := R.filter fun U => (Z U).card = (Z X).card
  have tn : T.Nonempty := ⟨X,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨U,hu,mu⟩ := exists_min_image T sq tn
  obtain ⟨ur,e⟩ := mem_filter.mp hu
  refine ⟨U,(mem_filter.mp ur).2,?_⟩
  intro V hv
  have vr : V ∈ R := mem_filter.mpr ⟨mem_univ _,hv⟩
  exact ⟨(mx V vr).trans_eq e.symm,fun eq => mu V (mem_filter.mpr ⟨vr,eq.trans e⟩)⟩

lemma six_exceptions (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (U : Finset (Fin 23)) (size : U.card = 5)
    (hi : ∀ x ∈ U, F.degree x = 8 ∧ (F.neighborFinset x ∩ U).card = 2)
    (cap : ∀ x, (F.neighborFinset x ∩ U).card ≤ 2) :
    2 * (univ.filter fun x => (F.neighborFinset x ∩ U).card = 0).card +
      (univ.filter fun x => (F.neighborFinset x ∩ U).card = 1).card = 6 := by
  let t (x : Fin 23) := (F.neighborFinset x ∩ U).card
  have total : (∑ x, t x) = 40 := by
    dsimp only [t]
    rw [sum_flip F univ U]
    calc
      _ = ∑ _x ∈ U, 8 := by
        refine sum_congr rfl fun x hx => ?_
        rw [inter_univ,card_neighborFinset_eq_degree,(hi x hx).1]
      _ = _ := by rw [sum_const,smul_eq_mul,size]
  have pay : (∑ x, (2*(if t x = 0 then 1 else 0) +
      (if t x = 1 then 1 else 0) + t x)) = ∑ _x : Fin 23, 2 := by
    refine sum_congr rfl fun x _ => ?_
    have w : t x ≤ 2 := cap x
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,total,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul] at pay
  rw [card_filter,card_filter]
  dsimp only [t] at pay
  omega

lemma residual_adjacency (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (U : Finset (Fin 23)) (size : U.card = 5)
    (x y : Fin 23) (hx : (F.neighborFinset x ∩ U).card = 2)
    (hy : (F.neighborFinset y ∩ U).card = 2) :
    F.Adj x y ↔
      Disjoint (F.neighborFinset x ∩ U) (F.neighborFinset y ∩ U) ∧
      ∀ z, (F.neighborFinset z ∩ U).card ≤ 1 → F.Adj x z → ¬ F.Adj y z := by
  constructor
  · intro xy
    have d := disj_edge F tf xy
    exact ⟨d.mono inter_subset_left inter_subset_left,fun z _ xz yz =>
      disjoint_left.mp d ((F.mem_neighborFinset _ _).mpr xz) ((F.mem_neighborFinset _ _).mpr yz)⟩
  rintro ⟨d,exception⟩
  have ne : x ≠ y := by
    rintro rfl
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (F.neighborFinset x ∩ U).card by omega)
    exact disjoint_left.mp d hz hz
  by_contra no
  obtain ⟨z,xz,yz⟩ := sat x y ne no
  refine exception z ?_ xz yz
  let X := F.neighborFinset x ∩ U
  let Y := F.neighborFinset y ∩ U
  let Z := F.neighborFinset z ∩ U
  have sub : X ∪ Y ∪ Z ⊆ U :=
    union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have dx : Disjoint X Z := (disj_edge F tf xz).mono inter_subset_left inter_subset_left
  have dy : Disjoint Y Z := (disj_edge F tf yz).mono inter_subset_left inter_subset_left
  have e := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dx,dy⟩),
    card_union_of_disjoint d,hx,hy,size] at e
  change Z.card ≤ 1
  omega

/- Suppose A is an independent nine-set. L is the total degree
   deficit outside A. Every row hits at least two of the nine points. -/
lemma nine_budget (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (top : ∀ x, F.degree x ≤ 8)
    (A : Finset (Fin 23)) (size : A.card = 9)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (L : ℕ) (defL : L = ∑ x ∈ Aᶜ, (8 - F.degree x)) :
    (∑ x ∈ A, F.degree x) + 112 = 2 * F.edgeFinset.card + L ∧
    (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ A).card) = ∑ x ∈ A, F.degree x ∧
    F.edgeFinset.card + L ≤ 92 := by
  have bal : L + (∑ x ∈ Aᶜ, F.degree x) = 112 := by
    rw [defL,← sum_add_distrib]
    calc
      _ = ∑ _x ∈ Aᶜ, 8 := sum_congr rfl fun x _ => Nat.sub_add_cancel (top x)
      _ = _ := by rw [sum_const,card_compl,Fintype.card_fin,size,smul_eq_mul]
  have add := sum_add_sum_compl A (fun x => F.degree x)
  rw [F.sum_degrees_eq_twice_card_edges] at add
  have ub := independent_cap F bad A ai
  refine ⟨by omega,?_,by omega⟩
  rw [sum_flip F Aᶜ A]
  refine sum_congr rfl fun x hx => ?_
  rw [inter_eq_left.mpr (all_outside F A ai x hx),card_neighborFinset_eq_degree]

lemma nine_row (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 8)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (A : Finset (Fin 23)) (size : A.card = 9)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (L : ℕ) (defL : L = ∑ x ∈ Aᶜ, (8 - F.degree x))
    (x) (hx : x ∈ Aᶜ) :
    1 ≤ (F.neighborFinset x ∩ Aᶜ).card ∧
    2 ≤ (F.neighborFinset x ∩ A).card ∧
    ((F.neighborFinset x ∩ A).card = 2 →
      F.edgeFinset.card = 88 ∧ F.degree x + L = 8) := by
  have plus := card_inter_add_card_sdiff (F.neighborFinset x) A
  rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree] at plus
  have high := top x
  have deficit : 8 - F.degree x ≤ L := by
    rw [defL]
    exact single_le_sum (f := fun y => 8 - F.degree y) (fun _ _ => Nat.zero_le _) hx
  have row := inside_one F bad A ai x hx
  have bal := (nine_budget F top A size ai bad L defL).1
  refine ⟨?_,by omega,by omega⟩
  obtain ⟨y,hy,miss⟩ : ∃ y ∈ A, ¬ F.Adj x y := by
    by_contra! no
    have sub : A ⊆ F.neighborFinset x := fun z hz => (F.mem_neighborFinset x z).mpr (no z hz)
    have le := card_le_card sub
    rw [card_neighborFinset_eq_degree] at le
    omega
  have ne : x ≠ y := by rintro rfl; exact mem_compl.mp hx hy
  obtain ⟨z,xz,yz⟩ := sat x y ne miss
  exact card_pos.mpr ⟨z,mem_inter.mpr ⟨(F.mem_neighborFinset x z).mpr xz,
    mem_compl.mpr (fun hz => ai y hy z hz yz)⟩⟩

/- Summing the gains of all external neighbors of a row uses no
   internal penalty: the rows are independent. If the row has degree
   eight and six or seven hits then every inequality must be sharp. -/
lemma neighbor_gains (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (top : ∀ x, F.degree x ≤ 8) (A : Finset (Fin 23)) (size : A.card = 9)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (L : ℕ) (defL : L = ∑ x ∈ Aᶜ, (8 - F.degree x))
    (x : Fin 23) :
    let T := F.neighborFinset x ∩ Aᶜ
    let s (y : Fin 23) := (F.neighborFinset y ∩ A).card
    let R := ∑ y ∈ T, (8 - F.degree y)
    R ≤ L ∧ (∀ y ∈ T, s y ≤ 9-s x) ∧
    F.edgeFinset.card + L + 8*T.card ≤ 92 + R + 2 * ∑ y ∈ T, s y := by
  intro T s R
  have ip : ∀ y ∈ T, ∀ z ∈ T, ¬ F.Adj y z :=
    fun y hy z hz => independent_neighbors F tf x y (mem_inter.mp hy).1 z (mem_inter.mp hz).1
  have cap : R ≤ L := by
    rw [defL]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => Nat.zero_le _
  refine ⟨cap,?_,?_⟩
  · intro y hy
    have d := disj_edge F tf ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
    have sub : (F.neighborFinset x ∩ A) ∪ (F.neighborFinset y ∩ A) ⊆ A :=
      union_subset inter_subset_right inter_subset_right
    have bound := card_le_card sub
    rw [card_union_of_disjoint (d.mono inter_subset_left inter_subset_left),size] at bound
    unfold s
    omega
  have dis : Disjoint A T :=
    disjoint_left.mpr fun _ h h' => mem_compl.mp (mem_inter.mp h').2 h
  have pay := move_bound F A ai bad ∅ T (empty_subset _) dis
  simp only [inter_empty,card_empty,mul_zero,add_zero,sum_empty] at pay
  rw [sum_add_distrib,inside_zero F T ip,← mul_sum] at pay
  have bal : R + (∑ y ∈ T, F.degree y) = T.card*8 := by
    dsimp only [R]
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun y _ => Nat.sub_add_cancel (top y)
  have := (nine_budget F top A size ai bad L defL).1
  dsimp only [s]
  omega

lemma many_hits (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 8) (A : Finset (Fin 23)) (size : A.card = 9)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (L : ℕ) (defL : L = ∑ x ∈ Aᶜ, (8 - F.degree x))
    (x) (pos : 1 ≤ (F.neighborFinset x ∩ Aᶜ).card)
    (eight : F.degree x = 8) (big : 6 ≤ (F.neighborFinset x ∩ A).card) :
    let T := F.neighborFinset x ∩ Aᶜ
    let s (y : Fin 23) := (F.neighborFinset y ∩ A).card
    F.edgeFinset.card = 88 ∧
    (∑ y ∈ T, (8 - F.degree y)) = L ∧
    ∀ y ∈ T, s y + s x = 9 := by
  intro T s
  obtain ⟨cap,ub,pay⟩ := neighbor_gains F tf top A size ai bad L defL x
  have count : s x + T.card = 8 := by
    have cc := card_inter_add_card_sdiff (F.neighborFinset x) A
    rwa [sdiff_eq_inter_compl,card_neighborFinset_eq_degree,eight] at cc
  have eq : T.card * (9-s x) + 2 = 4*T.card := by
    change 1 ≤ T.card at pos
    change 6 ≤ s x at big
    rcases show s x = 6 ∨ s x = 7 by omega with e|e <;> rw [e] <;> omega
  have up : (∑ y ∈ T, s y) ≤ ∑ _y ∈ T, (9 - s x) := sum_le_sum ub
  rw [sum_const,smul_eq_mul] at up
  change (∑ y ∈ T, (8 - F.degree y)) ≤ L at cap
  change F.edgeFinset.card + L + 8*T.card ≤ 92 + (∑ y ∈ T, (8 - F.degree y)) +
    2 * ∑ y ∈ T, s y at pay
  refine ⟨by omega,by omega,?_⟩
  intro y hy
  by_contra fail
  have lt : (∑ y ∈ T, s y) < ∑ _y ∈ T, (9-s x) :=
    sum_lt_sum ub ⟨y,hy,show s y < 9-s x by
      have l : s y ≤ 9-s x := ub y hy
      omega⟩
  rw [sum_const,smul_eq_mul] at lt
  omega

lemma separate_supports (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) {x y} (e : F.Adj x y) :
    (F.neighborFinset x ∩ A).card + (F.neighborFinset y ∩ A).card ≤ A.card := by
  have d := disj_edge F tf e
  rw [← card_union_of_disjoint (d.mono
    (show F.neighborFinset x ∩ A ⊆ _ from inter_subset_left)
    (show F.neighborFinset y ∩ A ⊆ _ from inter_subset_left))]
  exact card_le_card (union_subset inter_subset_right inter_subset_right)

lemma dense_ind (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (size : A.card = 9) :
    let M := Aᶜ.filter fun x => 5 ≤ (F.neighborFinset x ∩ A).card
    ∀ x ∈ M, ∀ y ∈ M, ¬ F.Adj x y := by
  intro M x hx y hy xy
  have a : 5 ≤ (F.neighborFinset x ∩ A).card := (mem_filter.mp hx).2
  have b : 5 ≤ (F.neighborFinset y ∩ A).card := (mem_filter.mp hy).2
  have := separate_supports F tf A xy
  omega

/- If no full row sees six or seven columns, all rows must see at
   least four. A row below four would force nine high rows, using
   up the entire degree deficit and leaving that low row full. -/
lemma no_small (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 8)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (A : Finset (Fin 23)) (size : A.card = 9)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (wide : ∀ U : Finset (Fin 23), (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ 9)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (L : ℕ) (defL : L = ∑ x ∈ Aᶜ, (8 - F.degree x))
    (weak : ∀ x ∈ Aᶜ, F.degree x = 8 → (F.neighborFinset x ∩ A).card ≤ 5) :
    ∀ x ∈ Aᶜ, 4 ≤ (F.neighborFinset x ∩ A).card := by
  intro x hx
  by_contra! no
  let s (y : Fin 23) := (F.neighborFinset y ∩ A).card
  let M := Aᶜ.filter fun y => 5 ≤ s y
  let D (y : Fin 23) := 8 - F.degree y
  have ub (y) (hy : y ∈ Aᶜ) : s y ≤ 4 + (if 5 ≤ s y then 1 else 0) + D y := by
    have split := card_inter_add_card_sdiff (F.neighborFinset y) A
    rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree] at split
    have pos := (nine_row F lo top sat A size ai bad L defL y hy).1
    have d := top y
    have w := weak y hy
    dsimp only [s,D]
    split <;> omega
  change s x < 4 at no
  have strict : (∑ y ∈ Aᶜ, s y) <
      ∑ y ∈ Aᶜ, (4 + (if 5 ≤ s y then 1 else 0) + D y) :=
    sum_lt_sum ub ⟨x,hx,by omega⟩
  have n : (Aᶜ).card = 14 := by rw [card_compl,Fintype.card_fin,size]
  have tot : (∑ y ∈ Aᶜ, D y) = L := defL.symm
  have hits : (∑ y ∈ Aᶜ, (if 5 ≤ s y then 1 else 0)) = M.card :=
    (card_filter _ _).symm
  rw [sum_add_distrib,sum_add_distrib,sum_const,n,smul_eq_mul,tot,hits] at strict
  obtain ⟨bal,pay,cap⟩ := nine_budget F top A size ai bad L defL
  change (∑ y ∈ Aᶜ, s y) = _ at pay
  have mi : ∀ y ∈ M, ∀ z ∈ M, ¬ F.Adj y z := dense_ind F tf A size
  have lim := wide M mi
  have me : M.card = 9 := by omega
  have weight := independent_cap F bad M mi
  have ds : (∑ y ∈ M, D y) + (∑ y ∈ M, F.degree y) = 72 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ M, 8 := sum_congr rfl fun y _ => Nat.sub_add_cancel (top y)
      _ = _ := by rw [sum_const,me,smul_eq_mul]
  have out : x ∉ M := fun e => (Nat.not_le_of_lt (by omega : s x < 5)) (mem_filter.mp e).2
  have rest : D x + (∑ y ∈ M, D y) ≤ L := by
    rw [← sum_insert out,← tot]
    exact sum_le_sum_of_subset_of_nonneg
      (insert_subset_iff.mpr ⟨hx,filter_subset _ _⟩) fun _ _ _ => Nat.zero_le _
  have split := card_inter_add_card_sdiff (F.neighborFinset x) A
  rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree] at split
  have one := inside_one F bad A ai x hx
  have full : F.degree x = 8 := by
    have nz : D x = 0 := by omega
    dsimp only [D] at nz
    have := top x
    omega
  dsimp only [s] at no
  omega

lemma four_five (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 8)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (A : Finset (Fin 23)) (size : A.card = 9)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (wide : ∀ U : Finset (Fin 23), (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ 9)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (L : ℕ) (defL : L = ∑ x ∈ Aᶜ, (8 - F.degree x))
    (lower : ∀ x ∈ Aᶜ, 4 ≤ (F.neighborFinset x ∩ A).card) :
    let M := Aᶜ.filter fun x => 5 ≤ (F.neighborFinset x ∩ A).card
    M.card = 8 ∧
    ∀ x ∈ Aᶜ, F.degree x = 8 ∧ (F.neighborFinset x ∩ A).card ≤ 5 := by
  intro M
  have up (x) (hx : x ∈ Aᶜ) : (F.neighborFinset x ∩ A).card ≤ 5 := by
    obtain ⟨y,hy⟩ := card_pos.mp (nine_row F lo top sat A size ai bad L defL x hx).1
    have d := lower y (mem_inter.mp hy).2
    have bound := separate_supports F tf A ((F.mem_neighborFinset x y).mp (mem_inter.mp hy).1)
    omega
  have total : (∑ x ∈ Aᶜ, (F.neighborFinset x ∩ A).card) = 56 + M.card := by
    calc
      _ = ∑ x ∈ Aᶜ, (4 + if 5 ≤ (F.neighborFinset x ∩ A).card then 1 else 0) := by
        refine sum_congr rfl fun x hx => ?_
        have ub := up x hx
        have lb := lower x hx
        split <;> omega
      _ = _ := by
        dsimp only [M]
        rw [sum_add_distrib,sum_const,card_compl,Fintype.card_fin,size,smul_eq_mul,card_filter]
  obtain ⟨bal,pay,cap⟩ := nine_budget F top A size ai bad L defL
  have mi : ∀ y ∈ M, ∀ z ∈ M, ¬ F.Adj y z := dense_ind F tf A size
  have lim := wide M mi
  have weight := independent_cap F bad M mi
  have ds : (∑ y ∈ M, (8-F.degree y)) + (∑ y ∈ M, F.degree y) = M.card*8 := by
    rw [← sum_add_distrib,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun y _ => Nat.sub_add_cancel (top y)
  have rest : (∑ y ∈ M, (8-F.degree y)) ≤ L := by
    rw [defL]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  refine ⟨by omega,?_⟩
  intro x hx
  have deficit : 8 - F.degree x ≤ L := by
    rw [defL]
    exact single_le_sum (f := fun y => 8 - F.degree y) (fun _ _ => Nat.zero_le _) hx
  have := top x
  exact ⟨by omega,up x hx⟩

lemma high_low_edge (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (A : Finset (Fin 23)) (size : A.card = 9)
    {x y : Fin 23}
    (hi : (F.neighborFinset x ∩ A).card = 5)
    (lo : (F.neighborFinset y ∩ A).card = 4)
    (empty : Disjoint (F.neighborFinset x ∩ A) (F.neighborFinset y ∩ A))
    (live : ∀ z ∈ Aᶜ, 1 ≤ (F.neighborFinset z ∩ A).card) : F.Adj x y := by
  have full : (F.neighborFinset x ∩ A) ∪ (F.neighborFinset y ∩ A) = A := by
    apply eq_of_subset_of_card_le (union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint empty,hi,lo,size]
  have ne : x ≠ y := by rintro rfl; omega
  by_contra no
  obtain ⟨z,xz,yz⟩ := sat x y ne no
  have outside : z ∈ Aᶜ := mem_compl.mpr fun h =>
    disjoint_left.mp empty (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr xz,h⟩)
       (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr yz,h⟩)
  obtain ⟨p,hp⟩ := card_pos.mp (live z outside)
  obtain ⟨zp,pa⟩ := mem_inter.mp hp
  rw [← full] at pa
  rcases mem_union.mp pa with px|py
  · exact disjoint_left.mp (disj_edge F tf xz) (mem_inter.mp px).1 zp
  · exact disjoint_left.mp (disj_edge F tf yz) (mem_inter.mp py).1 zp

/- The two cuts X ∪ S and Y ∪ S count every crossing of the
   residual cut twice, besides the degrees of X and Y. -/
lemma left_over (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 20 ≤ G.edgeFinset.card)
    (X Y : Finset (Fin 23)) (dis : Disjoint X Y)
    (xi : ∀ x ∈ X, ∀ y ∈ X, ¬ G.Adj x y)
    (yi : ∀ x ∈ Y, ∀ y ∈ Y, ¬ G.Adj x y)
    (S : Finset (Fin 23)) (h : S ⊆ (X ∪ Y)ᶜ) :
    40 + 2 * (∑ x ∈ S, (G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S)).card) ≤
      ∑ x ∈ (X ∪ Y)ᶜ, G.degree x := by
  have xs : Disjoint X S := disjoint_left.mpr fun _ hx hs =>
    mem_compl.mp (h hs) (mem_union_left Y hx)
  have ys : Disjoint Y S := disjoint_left.mpr fun _ hy hs =>
    mem_compl.mp (h hs) (mem_union_right X hy)
  have a := move_bound G X xi bad ∅ S (empty_subset _) xs
  have b := move_bound G Y yi bad ∅ S (empty_subset _) ys
  simp only [inter_empty,card_empty,sum_empty,mul_zero,Nat.add_zero,
    sum_add_distrib,← mul_sum] at a b
  have total := sum_add_sum_compl (X ∪ Y) (fun x => G.degree x)
  rw [sum_union dis,sum_degrees_eq_twice_card_edges] at total
  have eq : (∑ x ∈ S, (G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S)).card) +
      (∑ x ∈ S, (G.neighborFinset x ∩ S).card) +
      ((∑ x ∈ S, (G.neighborFinset x ∩ X).card) +
       (∑ x ∈ S, (G.neighborFinset x ∩ Y).card)) = ∑ x ∈ S, G.degree x := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have split : G.neighborFinset x ∩ ((X ∪ Y)ᶜ \ S) =
        (G.neighborFinset x ∩ (X ∪ Y)ᶜ) \ S := by ext; simp [and_assoc]
    have same : G.neighborFinset x ∩ S = (G.neighborFinset x ∩ (X ∪ Y)ᶜ) ∩ S := by
      rw [inter_assoc, inter_eq_right.mpr h]
    rw [split,same,card_sdiff_add_card_inter,← card_union_of_disjoint
      (dis.mono inter_subset_right inter_subset_right),← inter_union_distrib_left,
      ← Finset.sdiff_eq_inter_compl,card_sdiff_add_card_inter,card_neighborFinset_eq_degree]
  omega

/- In the balanced case any two outside neighbors of a high row have
   the same support. Their four columns are the complement of its five. -/
lemma matching_low (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (A : Finset (Fin 23)) (size : A.card = 9)
    (lower : ∀ x ∈ Aᶜ, 4 ≤ (F.neighborFinset x ∩ A).card)
    {x y : Fin 23} (big : (F.neighborFinset x ∩ A).card = 5)
    (hy : y ∈ Aᶜ) (xy : F.Adj x y) :
    (F.neighborFinset y ∩ A).card = 4 ∧
    F.neighborFinset y ∩ A = A \ (F.neighborFinset x ∩ A) := by
  have b := separate_supports F tf A xy
  have l := lower y hy
  refine ⟨by omega,?_⟩
  have d := disj_edge F tf xy
  have incl : F.neighborFinset y ∩ A ⊆ A \ (F.neighborFinset x ∩ A) := by
    refine fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun e => ?_⟩
    exact disjoint_left.mp d (mem_inter.mp e).1 (mem_inter.mp hz).1
  apply eq_of_subset_of_card_le incl
  rw [card_sdiff_of_subset (show F.neighborFinset x ∩ A ⊆ A from inter_subset_right)]
  omega

lemma residual_rows (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (A : Finset (Fin 23)) (size : A.card = 9)
    (lower : ∀ x ∈ Aᶜ, 4 ≤ (F.neighborFinset x ∩ A).card)
    (M : Finset (Fin 23)) (high : ∀ x ∈ M, (F.neighborFinset x ∩ A).card = 5)
    (mi : ∀ x ∈ M, ∀ y ∈ M, ¬ F.Adj x y)
    (li : ∀ u ∈ Aᶜ \ M, ∀ v ∈ Aᶜ \ M, ¬ F.Adj u v)
    {x y : Fin 23} (hx : x ∈ M) (hy : y ∈ Aᶜ) (xy : F.Adj x y) :
    let S := M \ F.neighborFinset y
    let Z := (F.neighborFinset x ∪ F.neighborFinset y)ᶜ
    S ⊆ Z ∧ ∀ z ∈ S, F.neighborFinset z ∩ Aᶜ ⊆ F.neighborFinset z ∩ (Z \ S) := by
  intro S Z
  obtain ⟨ylow,ye⟩ := matching_low F tf A size lower (high x hx) hy xy
  constructor
  · intro z hz
    obtain ⟨m,n⟩ := mem_sdiff.mp hz
    refine mem_compl.mpr fun e => ?_
    rcases mem_union.mp e with xz|yz
    · exact mi x hx z m ((F.mem_neighborFinset _ _).mp xz)
    exact n yz
  intro z hz w hw
  obtain ⟨m,n⟩ := mem_sdiff.mp hz
  obtain ⟨zw,wa⟩ := mem_inter.mp hw
  have edge := (F.mem_neighborFinset _ _).mp zw
  refine mem_inter.mpr ⟨zw,mem_sdiff.mpr ⟨mem_compl.mpr ?_,
    fun ws => mi z m w (mem_sdiff.mp ws).1 edge⟩⟩
  intro cover
  rcases mem_union.mp cover with xw|yw
  · have eq := (matching_low F tf A size lower (high x hx) wa
      ((F.mem_neighborFinset _ _).mp xw)).2
    have d : Disjoint (F.neighborFinset z ∩ A) (F.neighborFinset y ∩ A) := by
      rw [ye,← eq]
      exact (disj_edge F tf edge).mono inter_subset_left inter_subset_left
    have zy := high_low_edge F tf sat A size (high z m) ylow d
      (fun a ha => (by decide : 1 ≤ 4).trans (lower a ha))
    exact n ((F.mem_neighborFinset _ _).mpr zy.symm)
  have yn : y ∉ M := fun e => mi x hx y e xy
  have wn : w ∉ M := fun e => mi z m w e edge
  exact li y (mem_sdiff.mpr ⟨hy,yn⟩) w (mem_sdiff.mpr ⟨wa,wn⟩)
    ((F.mem_neighborFinset _ _).mp yw)

lemma four_five_false (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 8)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (A : Finset (Fin 23)) (size : A.card = 9)
    (ai : ∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y)
    (wide : ∀ U : Finset (Fin 23), (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ 9)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (L : ℕ) (defL : L = ∑ x ∈ Aᶜ, (8 - F.degree x))
    (lower : ∀ x ∈ Aᶜ, 4 ≤ (F.neighborFinset x ∩ A).card) : False := by
  let M := Aᶜ.filter fun x => 5 ≤ (F.neighborFinset x ∩ A).card
  obtain ⟨me,reg⟩ := four_five F tf lo top sat A size ai wide bad L defL lower
  change M.card = 8 at me
  have sub : M ⊆ Aᶜ := filter_subset _ _
  have mi : ∀ x ∈ M, ∀ y ∈ M, ¬ F.Adj x y := dense_ind F tf A size
  have hi (x) (hx : x ∈ M) : (F.neighborFinset x ∩ A).card = 5 :=
    le_antisymm (reg x (sub hx)).2 (mem_filter.mp hx).2
  have low (x) (hx : x ∈ Aᶜ \ M) : (F.neighborFinset x ∩ A).card = 4 := by
    obtain ⟨c,n⟩ := mem_sdiff.mp hx
    have le := lower x c
    by_contra fail
    exact n (mem_filter.mpr ⟨c,by omega⟩)
  have th (x) (hx : x ∈ M) : (F.neighborFinset x ∩ Aᶜ).card = 3 := by
    have a := card_inter_add_card_sdiff (F.neighborFinset x) A
    rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree,(reg x (sub hx)).1,hi x hx] at a
    omega
  have tl (x) (hx : x ∈ Aᶜ \ M) : (F.neighborFinset x ∩ Aᶜ).card = 4 := by
    have a := card_inter_add_card_sdiff (F.neighborFinset x) A
    rw [sdiff_eq_inter_compl,card_neighborFinset_eq_degree,(reg x (mem_sdiff.mp hx).1).1,low x hx] at a
    omega
  have ineq (x) (hx : x ∈ Aᶜ \ M) : (F.neighborFinset x ∩ M).card ≤ 4 :=
    (card_le_card (inter_subset_inter (Subset.refl _) sub)).trans_eq (tl x hx)
  have pay : (∑ x ∈ Aᶜ \ M, (F.neighborFinset x ∩ M).card) = 24 := by
    rw [sum_flip F]
    calc
      _ = ∑ _x ∈ M, 3 := by
        refine sum_congr rfl fun x hx => ?_
        have eq : F.neighborFinset x ∩ (Aᶜ \ M) = F.neighborFinset x ∩ Aᶜ := by
          ext y
          simp only [mem_inter,mem_sdiff,mem_neighborFinset]
          exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun e => mi x hx y e h.1⟩⟩
        rw [eq,th x hx]
      _ = _ := by rw [sum_const,me,smul_eq_mul]
  have li : ∀ u ∈ Aᶜ \ M, ∀ v ∈ Aᶜ \ M, ¬ F.Adj u v := by
    intro u hu v hv e
    have proper : F.neighborFinset u ∩ M ⊂ F.neighborFinset u ∩ Aᶜ := by
      refine ⟨inter_subset_inter (Subset.refl _) sub,fun back => ?_⟩
      exact (mem_sdiff.mp hv).2 (mem_inter.mp (back (mem_inter.mpr
        ⟨(F.mem_neighborFinset _ _).mpr e,(mem_sdiff.mp hv).1⟩))).2
    have lt : (∑ x ∈ Aᶜ \ M, (F.neighborFinset x ∩ M).card) < ∑ _x ∈ Aᶜ \ M, 4 :=
      sum_lt_sum ineq ⟨u,hu,(card_lt_card proper).trans_eq (tl u hu)⟩
    rw [pay,sum_const,card_sdiff_of_subset sub,me,card_compl,Fintype.card_fin,size,smul_eq_mul] at lt
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < M.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (F.neighborFinset x ∩ Aᶜ).card by rw [th x hx]; decide)
  obtain ⟨xy,ya⟩ := mem_inter.mp hy
  rw [mem_neighborFinset] at xy
  have yl : y ∈ Aᶜ \ M := mem_sdiff.mpr ⟨ya,fun m => mi x hx y m xy⟩
  let S := M \ F.neighborFinset y
  let Z := (F.neighborFinset x ∪ F.neighborFinset y)ᶜ
  obtain ⟨sz,far⟩ := residual_rows F tf sat A size lower M hi mi li hx ya xy
  have ss : 4 ≤ S.card := by
    have a := card_inter_add_card_sdiff M (F.neighborFinset y)
    rw [inter_comm,me] at a
    have := ineq y yl
    dsimp only [S]
    omega
  have bill := left_over F bad _ _ (disj_edge F tf xy)
    (independent_neighbors F tf x) (independent_neighbors F tf y) S sz
  have cross : (∑ _z ∈ S, 3) ≤ ∑ z ∈ S, (F.neighborFinset z ∩ (Z \ S)).card :=
    sum_le_sum fun z hz => (th z (mem_sdiff.mp hz).1).symm.le.trans (card_le_card (far z hz))
  have small : (∑ z ∈ Z, F.degree z) ≤ ∑ _z ∈ Z, 8 :=
    sum_le_sum fun z _ => top z
  have remain : Z.card = 7 := by
    dsimp only [Z]
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint (disj_edge F tf xy),
      card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,(reg x (sub hx)).1,(reg y ya).1]
  rw [sum_const,smul_eq_mul,remain] at small
  rw [sum_const,smul_eq_mul] at cross
  change 40 + 2 * (∑ z ∈ S, (F.neighborFinset z ∩ (Z \ S)).card) ≤ ∑ z ∈ Z, F.degree z at bill
  omega

/- A finite supermodularity argument used when the high vertices
   split into two independent sides. The score will be the number of
   low labels plus the number of vertices on the second side which
   miss all of those labels. -/
lemma common_label
    (L U : Finset (Fin 23)) (small : L.card ≤ 8)
    (J : Fin 23 → Finset (Fin 23)) (score : Finset (Fin 23) → ℕ)
    (sub : ∀ u ∈ U, J u ⊆ L)
    (cover : ∀ x ∈ L, ∃ u ∈ U, x ∈ J u)
    (tight : ∀ u ∈ U, score (J u) = 8)
    (limit : ∀ u ∈ U, ∀ T ⊆ J u, score T ≤ 8)
    (join : ∀ S T, score S + score T ≤ score (S ∪ T) + score (S ∩ T))
    (start : score ∅ + L.card = 15)
    (full : score L = L.card)
    (ne : U.Nonempty) :
    ∃ x ∈ L, ∀ u ∈ U, x ∈ J u := by
  classical
  have cap (S) (hs : S ⊆ L) : score S ≤ score L := by
    let P := L.powerset.filter fun T => score S ≤ score T
    have sn : P.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hs,le_rfl⟩⟩
    obtain ⟨T,ht,large⟩ := exists_max_image P card sn
    obtain ⟨inL,comp⟩ := mem_filter.mp ht
    have tl := mem_powerset.mp inL
    have lt : L ⊆ T := by
      intro x hx
      obtain ⟨u,hu,xu⟩ := cover x hx
      have j := join T (J u)
      rw [tight u hu] at j
      have ub := limit u hu _ (show T ∩ J u ⊆ J u from inter_subset_right)
      have good : T ∪ J u ∈ P :=
        mem_filter.mpr ⟨mem_powerset.mpr (union_subset tl (sub u hu)),by omega⟩
      have same := eq_of_subset_of_card_le (show T ⊆ T ∪ J u from subset_union_left)
        (large _ good)
      rw [same]
      exact mem_union_right T xu
    rwa [Subset.antisymm tl lt] at comp
  obtain ⟨u,hu⟩ := ne
  let Q := L.powerset.filter fun T => 8 ≤ score T
  have qn : Q.Nonempty :=
    ⟨J u,mem_filter.mpr ⟨mem_powerset.mpr (sub u hu),(tight u hu).ge⟩⟩
  obtain ⟨T,ht,least⟩ := exists_min_image Q card qn
  obtain ⟨tl,ok⟩ := mem_filter.mp ht
  have subT := mem_powerset.mp tl
  have many := cap T subT
  have pos : T.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no] at many ok
    omega
  obtain ⟨x,hx⟩ := pos
  refine ⟨x,subT hx,?_⟩
  intro v hv
  have ub := cap (T ∪ J v) (union_subset subT (sub v hv))
  have j := join T (J v)
  rw [tight v hv] at j
  have good : T ∩ J v ∈ Q :=
    mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans subT),by omega⟩
  have same := eq_of_subset_of_card_le (show T ∩ J v ⊆ T from inter_subset_left) (least _ good)
  exact (mem_inter.mp (show x ∈ T ∩ J v by rw [same]; exact hx)).2

lemma missing_score (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (V : Finset (Fin 23)) :
    let avoid (S : Finset (Fin 23)) := V.filter fun v => ∀ x ∈ S, ¬ F.Adj v x
    let score (S : Finset (Fin 23)) := S.card + (avoid S).card
    ∀ S T, score S + score T ≤ score (S ∪ T) + score (S ∩ T) := by
  intro avoid score S T
  have a : avoid S ∩ avoid T ⊆ avoid (S ∪ T) := by
    intro x hx
    obtain ⟨hs,ht⟩ := mem_inter.mp hx
    refine mem_filter.mpr ⟨(mem_filter.mp hs).1,fun v hv => ?_⟩
    exact (mem_union.mp hv).elim ((mem_filter.mp hs).2 v) ((mem_filter.mp ht).2 v)
  have b : avoid S ∪ avoid T ⊆ avoid (S ∩ T) := by
    intro x hx
    rcases mem_union.mp hx with hs|ht
    · exact mem_filter.mpr ⟨(mem_filter.mp hs).1,fun v hv => (mem_filter.mp hs).2 v (mem_inter.mp hv).1⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp ht).1,fun v hv => (mem_filter.mp ht).2 v (mem_inter.mp hv).2⟩
  have e := card_union_add_card_inter S T
  have f := card_union_add_card_inter (avoid S) (avoid T)
  have l := card_le_card a
  have r := card_le_card b
  dsimp only [score]
  omega

lemma maximal_neighbor (F : SimpleGraph (Fin 23))
    (width : ∀ S : Finset (Fin 23), (∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y) → S.card ≤ 8)
    (U : Finset (Fin 23)) (us : U.card = 8)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (x : Fin 23) (hx : x ∉ U) :
    ∃ u ∈ U, F.Adj u x := by
  by_contra! no
  have ind : ∀ a ∈ insert x U, ∀ b ∈ insert x U, ¬ F.Adj a b := by
    intro a ha b hb ab
    rcases mem_insert.mp ha with rfl|a'
    · rcases mem_insert.mp hb with rfl|b'
      · exact ab.ne rfl
      · exact no b b' ab.symm
    rcases mem_insert.mp hb with rfl|b'
    · exact no a a' ab
    exact ui a a' b b' ab
  have := width _ ind
  rw [card_insert_of_notMem hx,us] at this
  omega

lemma rule (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (U V : Finset (Fin 23)) (dis : Disjoint U V)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (u) (hu : u ∈ U) (v) (hv : v ∈ V) :
    F.Adj u v ↔ ∀ x ∈ F.neighborFinset u ∩ (U ∪ V)ᶜ, ¬ F.Adj v x := by
  constructor
  · intro uv x hx vx
    exact disjoint_left.mp (disj_edge F tf uv) (mem_inter.mp hx).1
      ((F.mem_neighborFinset _ _).mpr vx)
  intro h
  by_contra no
  have ne : u ≠ v := by rintro rfl; exact disjoint_left.mp dis hu hv
  obtain ⟨x,ux,vx⟩ := sat u v ne no
  have out : x ∈ (U ∪ V)ᶜ := by
    refine mem_compl.mpr fun e => ?_
    exact (mem_union.mp e).elim (fun p => ui u hu x p ux) (fun p => vi v hv x p vx)
  exact h x (mem_inter.mpr ⟨(F.mem_neighborFinset _ _).mpr ux,out⟩) vx

/- A complete high neighborhood exists on the larger side, even
   if its opposite side has only seven members. -/
lemma bip_anchor (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (top : ∀ x, F.degree x ≤ 8)
    (width : ∀ S : Finset (Fin 23), (∀ x ∈ S, ∀ y ∈ S, ¬ F.Adj x y) → S.card ≤ 8)
    (U V : Finset (Fin 23)) (dis : Disjoint U V) (us : U.card = 8) (vs : 7 ≤ V.card)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (high : ∀ x, x ∈ U ∪ V ↔ F.degree x = 8) :
    ∃ v ∈ V, F.neighborFinset v = U := by
  classical
  let L := (U ∪ V)ᶜ
  let J := fun u => F.neighborFinset u ∩ L
  let avoid (S : Finset (Fin 23)) := V.filter fun v => ∀ x ∈ S, ¬ F.Adj v x
  let score (S : Finset (Fin 23)) := S.card + (avoid S).card
  have num : V.card + L.card = 15 := by
    have := width V vi
    dsimp only [L]
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dis,us]
    omega
  have cap : L.card ≤ 8 := by omega
  have cover (x) (hx : x ∈ L) : ∃ u ∈ U, x ∈ J u := by
    have n : x ∉ U := fun e => mem_compl.mp hx (mem_union_left V e)
    obtain ⟨u,hu,ux⟩ := maximal_neighbor F width U us ui x n
    exact ⟨u,hu,mem_inter.mpr ⟨(F.mem_neighborFinset u x).mpr ux,hx⟩⟩
  have tight (u) (hu : u ∈ U) : score (J u) = 8 := by
    have d : Disjoint (J u) (avoid (J u)) := by
      exact disjoint_left.mpr fun _ hj hv =>
        mem_compl.mp (mem_inter.mp hj).2 (mem_union_right U (mem_filter.mp hv).1)
    have all : J u ∪ avoid (J u) = F.neighborFinset u := by
      ext v
      constructor
      · intro p
        rcases mem_union.mp p with a|a
        · exact (mem_inter.mp a).1
        obtain ⟨hv,ok⟩ := mem_filter.mp a
        exact (F.mem_neighborFinset _ _).mpr ((rule F tf sat U V dis ui vi u hu v hv).mpr ok)
      intro uv
      have edge := (F.mem_neighborFinset _ _).mp uv
      by_cases vv : v ∈ V
      · exact mem_union_right _ (mem_filter.mpr
          ⟨vv,(rule F tf sat U V dis ui vi u hu v vv).mp edge⟩)
      have out : v ∈ L := mem_compl.mpr fun m =>
        (mem_union.mp m).elim (fun p => ui u hu v p edge) vv
      exact mem_union_left _ (mem_inter.mpr ⟨uv,out⟩)
    dsimp only [score]
    rw [← card_union_of_disjoint d,all,card_neighborFinset_eq_degree]
    exact (high u).mp (mem_union_left V hu)
  have limit (u) (_ : u ∈ U) (T) (sub : T ⊆ J u) : score T ≤ 8 := by
    have disj : Disjoint T (avoid T) :=
      disjoint_left.mpr fun _ a b => mem_compl.mp (mem_inter.mp (sub a)).2
        (mem_union_right U (mem_filter.mp b).1)
    dsimp only [score]
    rw [← card_union_of_disjoint disj]
    apply width
    intro x hx y hy xy
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact independent_neighbors F tf u x (mem_inter.mp (sub a)).1 y (mem_inter.mp (sub b)).1 xy
    · exact (mem_filter.mp b).2 x a xy.symm
    · exact (mem_filter.mp a).2 y b xy
    exact vi x (mem_filter.mp a).1 y (mem_filter.mp b).1 xy
  have start : score ∅ + L.card = 15 := by simp [score,avoid,num]
  by_contra! no
  have none : avoid L = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun v hv => ?_
    obtain ⟨vv,nv⟩ := mem_filter.mp hv
    have sub : F.neighborFinset v ⊆ U := by
      intro x hx
      have edge := (F.mem_neighborFinset _ _).mp hx
      by_contra xu
      exact nv x (mem_compl.mpr (fun p => (mem_union.mp p).elim xu
        (fun a => vi v vv x a edge))) edge
    apply no v vv
    apply eq_of_subset_of_card_le sub
    rw [us,card_neighborFinset_eq_degree,(high v).mp (mem_union_right U vv)]
  have full : score L = L.card := by simp [score,none]
  obtain ⟨x,hx,all⟩ := common_label L U cap J score (fun _ _ => inter_subset_right)
    cover tight limit (missing_score F V) start full (card_pos.mp (by omega))
  have sub : U ⊆ F.neighborFinset x := by
    intro u hu
    exact (F.mem_neighborFinset _ _).mpr ((F.mem_neighborFinset _ _).mp (mem_inter.mp (all u hu)).1).symm
  have hit := card_le_card sub
  rw [us,card_neighborFinset_eq_degree] at hit
  exact mem_compl.mp hx ((high x).mpr (le_antisymm (top x) hit))

lemma low_degrees (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (top : ∀ x, F.degree x ≤ 8) (m : F.edgeFinset.card = 88)
    (H : Finset (Fin 23)) (high : ∀ x, x ∈ H ↔ F.degree x = 8)
    (x) (hx : x ∈ Hᶜ) : Hᶜ.card ≤ F.degree x + 1 ∧ F.degree x ≤ 7 := by
  have cap (y) (hy : y ∈ Hᶜ) : F.degree y ≤ 7 := by
    have ne := mt (high y).mpr (mem_compl.mp hy)
    have := top y
    omega
  have bound : (∑ y ∈ Hᶜ.erase x, F.degree y) ≤ ∑ _y ∈ Hᶜ.erase x, 7 :=
    sum_le_sum fun y hy => cap y (mem_of_mem_erase hy)
  have same : (∑ y ∈ H, F.degree y) = H.card*8 := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun y hy => (high y).mp hy
  have all := sum_add_sum_compl H (fun y => F.degree y)
  rw [F.sum_degrees_eq_twice_card_edges,m,same,← add_sum_erase _ _ hx] at all
  rw [sum_const,smul_eq_mul,card_erase_of_mem hx,card_compl,Fintype.card_fin] at bound
  have c := card_pos.mpr ⟨x,hx⟩
  rw [card_compl,Fintype.card_fin] at c
  rw [card_compl,Fintype.card_fin]
  exact ⟨by omega,cap x hx⟩

lemma low_gains (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (m : F.edgeFinset.card = 88)
    (U V : Finset (Fin 23)) (dis : Disjoint U V) (us : U.card = 8)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (hu : ∀ x ∈ U, F.degree x = 8)
    (low : ∀ x ∈ (U ∪ V)ᶜ, (U ∪ V)ᶜ.card ≤ F.degree x + 1 ∧ F.degree x ≤ 7)
    (T : Finset (Fin 23)) (sub : T ⊆ (U ∪ V)ᶜ)
    (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y) :
    let p := ∑ x ∈ T, (F.neighborFinset x ∩ U).card
    ((U ∪ V)ᶜ.card = 7 → 3 * T.card ≤ p + 1) ∧
    ((U ∪ V)ᶜ.card = 8 → 7 * T.card ≤ 2*p + 4) := by
  have tu : Disjoint T U :=
    disjoint_left.mpr fun _ ht hx => mem_compl.mp (sub ht) (mem_union_left V hx)
  constructor
  · intro k
    have tv : Disjoint T V :=
      disjoint_left.mpr fun _ ht hx => mem_compl.mp (sub ht) (mem_union_right U hx)
    have left := pinned F bad (T ∪ U) V (disjoint_union_left.mpr ⟨tv,dis⟩)
    rw [inside_join F T U tu,inside_zero F T ti,inside_zero F U ui,inside_zero F V vi,
      union_assoc] at left
    have s : (T ∪ (U ∪ V))ᶜ = (U ∪ V)ᶜ \ T := by
      ext x
      simp only [mem_compl,mem_sdiff,mem_union,not_or]
      exact and_comm
    rw [s] at left
    have cost : (∑ x ∈ (U ∪ V)ᶜ \ T, F.degree x / 2) ≤ ∑ _x ∈ (U ∪ V)ᶜ \ T, 3 := by
      refine sum_le_sum fun x hx => ?_
      have := (low x (mem_sdiff.mp hx).1).2
      omega
    rw [sum_const,smul_eq_mul,card_sdiff_of_subset sub,k] at cost
    have st := card_le_card sub
    rw [k] at st
    omega
  intro k
  have same : (∑ y ∈ U, F.degree y) = 64 := by
    calc
      _ = ∑ _y ∈ U, 8 := sum_congr rfl hu
      _ = _ := by rw [sum_const,smul_eq_mul,us]
  have wt : (∑ _x ∈ T, 7) ≤ ∑ x ∈ T, F.degree x := by
    refine sum_le_sum fun x hx => ?_
    have := (low x (sub hx)).1
    omega
  rw [sum_const,smul_eq_mul] at wt
  have gain := move_bound F U ui bad ∅ T (empty_subset _) tu.symm
  simp only [same,m,inter_empty,card_empty,mul_zero,add_zero,sum_empty,
    sum_add_distrib,inside_zero F T ti,← mul_sum] at gain
  omega

/- In particular, a nonempty support on the small side has size at
   least three. At sizes one and two the cost of each low label is
   at most the size of the support. -/
lemma support_gap (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj] (tf : F.CliqueFree 3)
    (top : ∀ x, F.degree x ≤ 8) (m : F.edgeFinset.card = 88)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (U V : Finset (Fin 23)) (dis : Disjoint U V) (us : U.card = 8)
    (vs : 7 ≤ V.card ∧ V.card ≤ 8)
    (ui : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (vi : ∀ x ∈ V, ∀ y ∈ V, ¬ F.Adj x y)
    (high : ∀ x, x ∈ U ∪ V ↔ F.degree x = 8)
    (v) (hv : v ∈ V) :
    let T := F.neighborFinset v ∩ (U ∪ V)ᶜ
    T.card = 0 ∨ 3 ≤ T.card := by
  let T := F.neighborFinset v ∩ (U ∪ V)ᶜ
  have lu := low_degrees F top m _ high
  have highU : ∀ x ∈ U, F.degree x = 8 := fun x hx => (high x).mp (mem_union_left V hx)
  have st : T ⊆ (U ∪ V)ᶜ := inter_subset_right
  have ti : ∀ x ∈ T, ∀ y ∈ T, ¬ F.Adj x y := fun x hx y hy =>
    independent_neighbors F tf v x (mem_inter.mp hx).1 y (mem_inter.mp hy).1
  obtain ⟨a,b⟩ := low_gains F bad m U V dis us ui vi highU lu T st ti
  have sv : (F.neighborFinset v ∩ U).card + T.card = 8 := by
    have split := card_inter_add_card_sdiff (F.neighborFinset v) U
    have eq : F.neighborFinset v \ U = T := by
      ext x
      simp only [T,mem_sdiff,mem_inter,mem_compl,mem_union,not_or]
      exact ⟨fun ⟨h,n⟩ => ⟨h,n,fun e => vi v hv x e ((F.mem_neighborFinset _ _).mp h)⟩,
        fun ⟨h,n,_⟩ => ⟨h,n⟩⟩
    rwa [eq,card_neighborFinset_eq_degree,(high v).mp (mem_union_right U hv)] at split
  have upper : (∑ x ∈ T, (F.neighborFinset x ∩ U).card) ≤ ∑ _x ∈ T, T.card := by
    refine sum_le_sum fun x hx => ?_
    have e := (F.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    have := separate_supports F tf U e
    omega
  rw [sum_const,smul_eq_mul] at upper
  have k : (U ∪ V)ᶜ.card = 7 ∨ (U ∪ V)ᶜ.card = 8 := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dis,us]
    omega
  change T.card = 0 ∨ 3 ≤ T.card
  by_contra! h
  have small : T.card = 1 ∨ T.card = 2 := by omega
  rcases small with s|s <;> rw [s] at upper <;> rcases k with k|k <;> omega

lemma need_eight (h : H1) (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 8)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (wide : ∀ U : Finset (Fin 23), (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ 9)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card) :
    ∀ A : Finset (Fin 23), (∀ x ∈ A, ∀ y ∈ A, ¬ F.Adj x y) → A.card ≤ 8 := by
  intro A ai
  by_contra! hh
  have size : A.card = 9 := by have := wide A ai; omega
  let L := ∑ x ∈ Aᶜ, (8 - F.degree x)
  have row := nine_row F lo top sat A size ai bad L rfl
  have witness : ∃ u ∈ Aᶜ, F.degree u = 8 ∧ 6 ≤ (F.neighborFinset u ∩ A).card := by
    by_contra! weak
    apply four_five_false F tf lo top sat A size ai wide bad L rfl
    apply no_small F tf lo top sat A size ai wide bad L rfl
    intro x hx d
    have := weak x hx d
    omega
  obtain ⟨u,hu,d,big⟩ := witness
  obtain ⟨eq,cost,all⟩ := many_hits F tf lo top A size ai bad L rfl u (row u hu).1 d big
  refine h F A L u tf sat top bad wide eq size ai rfl ?_ hu d big cost all
  intro x hx
  obtain ⟨t,s,sharp⟩ := row x hx
  exact ⟨t,s,fun e => (sharp e).2⟩

lemma use_sides (h : H2) (F : SimpleGraph (Fin 23)) [DecidableRel F.Adj]
    (tf : F.CliqueFree 3)
    (lo : 88 ≤ F.edgeFinset.card)
    (top : ∀ x, F.degree x ≤ 8)
    (sat : ∀ x y, x ≠ y → ¬ F.Adj x y → ∃ z, F.Adj x z ∧ F.Adj y z)
    (width : ∀ U : Finset (Fin 23), (∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y) → U.card ≤ 8)
    (bad : ∀ S : Finset (Fin 23),
      (∑ x ∈ S, (F.neighborFinset x ∩ Sᶜ).card) + 20 ≤ F.edgeFinset.card)
    (H : Finset (Fin 23)) (high : ∀ v, v ∈ H ↔ F.degree v = 8)
    (U : Finset (Fin 23)) (sub : U ⊆ H)
    (left : ∀ x ∈ U, ∀ y ∈ U, ¬ F.Adj x y)
    (right : ∀ x ∈ H \ U, ∀ y ∈ H \ U, ¬ F.Adj x y) : False := by
  obtain ⟨m,X,sx,xs,ys,xi,yi⟩ := high_sides F top lo width H high U sub left right
  let Y := H \ X
  have dis : Disjoint X Y := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have hs : ∀ x, x ∈ X ∪ Y ↔ F.degree x = 8 := by
    have eq : X ∪ Y = H := union_sdiff_of_subset sx
    rw [eq]
    exact high
  have low := low_degrees F top m _ hs
  exact h F X Y tf sat top bad width m dis xs ys xi yi hs
    (bip_anchor F tf sat top width X Y dis xs ys.1 xi yi hs)
    (rule F tf sat X Y dis xi yi) low
    (low_gains F bad m X Y dis xs xi yi (fun x hx => (hs x).mp (mem_union_left Y hx)) low)
    (support_gap F tf top m bad X Y dis xs ys xi yi hs)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 F _ tf lo hi base top _ alpha bad _ _ _
  obtain ⟨sat,minimal⟩ := base
  have width := need_eight h1 F tf lo top sat (fun I i => (alpha I i).1) bad
  let H := univ.filter fun x => F.degree x = 8
  have high : ∀ v, v ∈ H ↔ F.degree v = 8 := by simp [H]
  rcases high_dichotomy F tf lo top H high with ⟨X,sx,xi,yi⟩|ex
  · exact use_sides h2 F tf lo top sat width bad H high X sx xi yi
  obtain ⟨U,good,opt⟩ := balance_cycle F ex
  have cost := six_exceptions F U good.1 good.2.1 good.2.2
  have adj := residual_adjacency F tf sat U good.1
  by_cases z : (univ.filter fun x => (F.neighborFinset x ∩ U).card = 0).card = 0
  · exact h4 F U tf sat top bad width lo hi minimal good opt cost adj z
  exact h3 F U tf sat top bad width lo hi minimal good opt cost adj (Nat.pos_of_ne_zero z)

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H1_R1_H2_R1_H2_R1_H3_R1
