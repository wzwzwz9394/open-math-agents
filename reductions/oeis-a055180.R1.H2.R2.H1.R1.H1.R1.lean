import OMAReductions.R_oeis_a055180_R1_H2_R2_H1_R1

-- Reduction oeis-a055180.R1.H2.R2.H1.R1.H1.R1
-- Credit: @minimumnz

/-!
# Two-round reports and fixed time shifts in A055180

Source: https://oeis.org/A055180 and the shift criterion of @Zihanbubu.
For the transition from j to j+1, I counts singleton labels reported by
a source. D counts absent labels with two first reports. Write A and B
for the counts of 1 and 2. The finite identity below gives

    A(T+1) + sum D = B(T+2) + sum I

where both sums run over j = 1 through T. We ask for a linear surplus of
I over D and sublinear single-stage singleton populations. Neither of
those estimates is assumed in the identity or exceptional_windows.

There is a shortcut for the earlier summatory branch of @flash631.
cumulative_of_excess proves its first hypothesis from the surplus alone.
almost_all_shifts bounds the exceptional stages under that same premise.
The full eventual comparison in main uses both estimates.
-/

namespace OMA.R_oeis_a055180_R1_H2_R2_H1_R1_H1_R1
open Finset OMA.S_oeis_a055180
open OMA.R_oeis_a055180_R1_H2_R2 (support_mono count_growth count_mono report_count origin)

-- Credit: @flash631, @istamenkovic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L11-L47 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a055180.R1.H2.R2.lean#L95-L111 (via LTS Wiki)
private lemma unique_labels (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (l acc : List ℕ) (ha : acc.Nodup) :
      (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using ha
    | cons x l ih =>
      simp only [List.eraseDupsBy.loop]
      split
      · exact ih _ ha
      · rename_i hn
        apply ih
        apply List.nodup_cons.mpr
        refine ⟨?_,ha⟩
        intro hx
        have h : acc.any (x == ·) = true := List.any_eq_true.mpr ⟨x,hx,by simp⟩
        simp_all
  exact aux xs [] (by simp)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a055180.R1.H2.R2.lean#L114-L127 (via LTS Wiki)
private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSegment xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.eraseDups.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [x,xs.count x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSegment, aux, (unique_labels xs).count]
  simp only [List.mem_eraseDups]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a055180.R1.H2.R2.lean#L130-L133 (via LTS Wiki)
private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]

private lemma label_update (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) +
      ((stage n).toFinset.filter fun y => (stage n).count y = v).card := by
  rw [stage_count, report_count]

-- A single copy at the start of a round receives an extra report exactly
-- when it skips count two. Entries first printed twice are the opposite term.
private lemma survivor (t x : ℕ) (hx : x ∈ stage t) :
    (stage (t+1)).count x = 2 ↔
      (stage t).count x = 1 ∧ ¬ 0 < ((stage t).toFinset.filter fun y => (stage t).count y = x).card := by
  have hp := List.count_pos_iff.mpr hx
  rw [label_update,if_pos hx]
  omega

private lemma double_or_survivor (t : ℕ) :
    ((stage (t+1)).toFinset.filter fun x => (stage (t+1)).count x = 2).card +
      ((stage t).toFinset.filter fun x =>
        (stage t).count x = 1 ∧ 0 < ((stage t).toFinset.filter fun y => (stage t).count y = x).card).card =
    ((stage t).toFinset.filter fun x => (stage t).count x = 1).card +
      ((stage (t+1)).toFinset.filter fun x =>
        (stage (t+1)).count x = 2 ∧ x ∉ stage t).card := by
  let S := (stage t).toFinset.filter fun x => (stage t).count x = 1
  let R := (stage (t+1)).toFinset.filter fun x => (stage (t+1)).count x = 2
  let P := fun x => 0 < ((stage t).toFinset.filter fun y => (stage t).count y = x).card
  let old := fun x => x ∈ stage t
  have same : R.filter old = S.filter (fun x => ¬ P x) := by
    ext x
    simp only [S,R,old,P,mem_filter,List.mem_toFinset]
    by_cases hx : x ∈ stage t
    · have hx' := List.mem_toFinset.mp (support_mono (Nat.le_succ t) (List.mem_toFinset.mpr hx))
      simp only [hx,hx',survivor t x hx,true_and,and_true]
    · simp [hx]
  have bs := card_filter_add_card_filter_not (s := S) P
  have br := card_filter_add_card_filter_not (s := R) old
  rw [same] at br
  simp only [S,R,P,old,filter_filter] at bs br
  omega

private lemma base_present (t : ℕ) :
    1 ∈ stage (t+1) ∧ 2 ∈ stage (t+2) := by
  exact ⟨List.mem_toFinset.mp (support_mono (show 1 ≤ t+1 by omega)
    (List.mem_toFinset.mpr (show 1 ∈ stage 1 by decide))),
    List.mem_toFinset.mp (support_mono (show 2 ≤ t+2 by omega)
    (List.mem_toFinset.mpr (show 2 ∈ stage 2 by decide)))⟩

lemma immediate_surplus_identity (T : ℕ) :
    (stage (T+1)).count 1 +
      ∑ t ∈ range T, ((stage (t+2)).toFinset.filter fun x =>
        (stage (t+2)).count x = 2 ∧ x ∉ stage (t+1)).card =
    (stage (T+2)).count 2 +
      ∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun x =>
        (stage (t+1)).count x = 1 ∧ 0 < ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = x).card).card := by
  induction T with
  | zero => rw [sum_range_zero,sum_range_zero]; decide
  | succ t ih =>
    rw [sum_range_succ,sum_range_succ]
    have u := label_update (t+1) 1
    have v := label_update (t+2) 2
    rw [if_pos (base_present t).1] at u
    rw [if_pos (base_present t).2] at v
    have a := double_or_survivor (t+1)
    change (stage (t+1+1)).count 1 + _ = (stage (t+2+1)).count 2 + _
    have ev : t+1+1 = t+2 := rfl
    simp only [ev] at ih u v a ⊢
    omega

/-- At most F copies of 1 per transition give a cost of at most k * F. -/
private lemma packet_bound {t k F : ℕ} (ht : 1 ≤ t)
    (h : ∀ j, t ≤ j → j < t+k →
      1 + ((stage j).toFinset.filter fun x => (stage j).count x = 1).card ≤ F) :
    (stage (t+k)).count 1 ≤ (stage t).count 1 + k*F := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun j hj lo => h j hj (by omega))
    have step := h (t+k) (by omega) (by omega)
    have here : 1 ∈ stage (t+k) := List.mem_toFinset.mp (support_mono
      (show 1 ≤ t+k by omega) (List.mem_toFinset.mpr (show 1 ∈ stage 1 by decide)))
    rw [← Nat.add_assoc,label_update,if_pos here,Nat.succ_mul]
    omega

-- Credit: @Deldor14 and @istamenkovic for the reporter capacity and square
-- growth bounds. Adapted to the present namespace and its count lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a055180.R2.H1.lean#L26-L36 (via LTS Wiki)
private theorem pairs_count (xs ys : List ℕ) (s : Finset ℕ) (hd : ys.Nodup) :
    ∑ x ∈ s, (ys.flatMap (fun y => [y, xs.count y])).count x =
      ∑ y ∈ ys.toFinset, ((if y ∈ s then 1 else 0) + (if xs.count y ∈ s then 1 else 0)) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.nodup_cons.mp hd
    rw [List.toFinset_cons, sum_insert (by simpa using hy)]
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.count_cons,
      beq_iff_eq, sum_add_distrib, ih ht]
    simp [eq_comm, add_comm, add_left_comm, add_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a055180.R2.H1.lean#L45-L57 (via LTS Wiki)
private theorem round_bound (s : Finset ℕ) (i T : ℕ) (hi : i ≤ T) :
    ∑ x ∈ s, (nextSegment (stage i)).count x ≤
      s.card + ((stage T).toFinset.filter (fun y => y ∈ stage i ∧ (stage i).count y ∈ s)).card := by
  unfold nextSegment
  rw [pairs_count _ _ _ (unique_labels _), sum_add_distrib]
  simp only [sum_boole, Nat.cast_id]
  apply Nat.add_le_add
  · exact card_le_card (fun y hy => (mem_filter.mp hy).2)
  · apply card_le_card
    intro y hy
    obtain ⟨hm,hs⟩ := mem_filter.mp hy
    have hm' := List.mem_eraseDups.mp (List.mem_toFinset.mp hm)
    exact mem_filter.mpr ⟨support_mono hi (List.mem_toFinset.mpr hm'),hm',hs⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a055180.R2.H1.lean#L59-L84 (via LTS Wiki)
private theorem total_bound (s : Finset ℕ) (T : ℕ) :
    ∑ x ∈ s, (stage T).count x ≤ s.card * (T+1) +
      ∑ y ∈ (stage T).toFinset, ((range T).filter fun i => y ∈ stage i ∧ (stage i).count y ∈ s).card := by
  have aux (n : ℕ) (hn : n ≤ T) :
      ∑ x ∈ s, (stage n).count x ≤ s.card * (n+1) +
        ∑ i ∈ range n, ((stage T).toFinset.filter (fun y => y ∈ stage i ∧ (stage i).count y ∈ s)).card := by
    induction n with
    | zero =>
      simp only [stage, zero_add, mul_one, range_zero, sum_empty, add_zero]
      calc
        _ ≤ ∑ _x ∈ s, 1 := by
          apply sum_le_sum
          intro x _
          simp [List.count_cons]
          split <;> simp
        _ = _ := by simp
    | succ n ih =>
      rw [stage, sum_range_succ, Nat.mul_succ s.card (n+1)]
      simp only [List.count_append, sum_add_distrib]
      have h := ih (by omega)
      have hh := round_bound s n T (by omega)
      omega
  have h := aux T le_rfl
  simp only [card_filter] at h ⊢
  rw [sum_comm (s := range T)] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a055180.R2.lean#L37-L40 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a055180.R2.H1.lean#L86-L121 (via LTS Wiki)
private lemma capacity : ∀ (t h : ℕ) (s : Finset ℕ),
    ∑ x ∈ s, (stage (t+h)).count x ≤
      s.card * (t+h+1+(stage t).toFinset.card) +
        h * ((stage (t+h)).toFinset.card - (stage t).toFinset.card) := by
  intro t h s
  let R (y : ℕ) := ((range (t+h)).filter fun i => y ∈ stage i ∧ (stage i).count y ∈ s).card
  have old (y : ℕ) : R y ≤ s.card := by
    apply card_le_card_of_injOn (fun i => (stage i).count y)
    · intro i hi
      exact (mem_filter.mp hi).2.2
    · intro i hi j hj he
      have hyi : y ∈ stage i := (mem_filter.mp hi).2.1
      have hyj : y ∈ stage j := (mem_filter.mp hj).2.1
      change (stage i).count y = (stage j).count y at he
      rcases le_total i j with hij | hji
      · have := count_growth hyi hij
        omega
      · have := count_growth hyj hji
        omega
  have fresh (y : ℕ) (hy : y ∉ (stage t).toFinset) : R y ≤ h := by
    have hc : (Ico t (t+h)).card = h := by simp
    refine le_trans ?_ hc.le
    apply card_le_card
    intro i hi
    obtain ⟨hit,hr⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨?_, mem_range.mp hit⟩
    exact le_of_not_gt fun hlt => hy (support_mono hlt.le (List.mem_toFinset.mpr hr.1))
  have sub := support_mono (Nat.le_add_right t h)
  have ho : ∑ y ∈ (stage t).toFinset, R y ≤ (stage t).toFinset.card * s.card := by
    simpa using sum_le_sum (s := (stage t).toFinset) (fun y _ => old y)
  have hf : ∑ y ∈ (stage (t+h)).toFinset \ (stage t).toFinset, R y ≤
      ((stage (t+h)).toFinset.card - (stage t).toFinset.card) * h := by
    simpa [card_sdiff_of_subset sub] using
      sum_le_sum (s := (stage (t+h)).toFinset \ (stage t).toFinset)
        (fun y hy => fresh y (mem_sdiff.mp hy).2)
  have hr := Nat.add_le_add hf ho
  rw [sum_sdiff sub] at hr
  refine (total_bound s (t+h)).trans ((Nat.add_le_add_left hr _).trans ?_)
  exact le_of_eq (by ring)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a055180.R2.lean#L167-L221 (via LTS Wiki)
private lemma block_growth (t h : ℕ) :
    (stage (t+h)).toFinset.card ≤
      (stage t).toFinset.card + 2 * (t+h+5+2*h^2) := by
  by_cases hh : h = 0
  · subst h; simp
  let D := (stage t).toFinset.card
  let E := (stage (t+h)).toFinset.card
  let P := t+h+1+D
  let cutoff := P+2*h^2+4
  let high := (stage (t+h)).toFinset.filter fun x => cutoff ≤ (stage (t+h)).count x
  have cap := capacity t h high
  have spent : high.card * (P+2*h^2) ≤ ∑ x ∈ high, (stage (t+h)).count x := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro x hx
    exact le_trans (Nat.le_add_right _ 4) (mem_filter.mp hx).2
  have thin : 2*(h*high.card) ≤ E-D := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < h)
    have hcap : high.card * (P+2*h^2) ≤ high.card * P + h * (E-D) := spent.trans cap
    rw [mul_add] at hcap
    rw [show h * (2 * (h * high.card)) = high.card * (2*h^2) by ring]
    exact Nat.le_of_add_le_add_left hcap
  let outputs := (range h ×ˢ high).image fun z => (stage (t+z.1)).count z.2
  have cover : (stage (t+h)).toFinset ⊆ range cutoff ∪ outputs := by
    intro v hv
    by_cases small : v < cutoff
    · exact mem_union_left _ (mem_range.mpr small)
    have hv' := List.mem_toFinset.mp hv
    rcases origin hv' with h4 | ⟨j, hj, x, hx, he⟩
    · dsimp [cutoff] at small; omega
    have hjt : t ≤ j := by
      by_contra! before
      have bound := capacity t 0 {x}
      simp only [sum_singleton, card_singleton, one_mul, zero_mul, add_zero] at bound
      have earlier := count_mono before.le x
      dsimp [cutoff, P, D] at small
      omega
    have inHigh : x ∈ high := mem_filter.mpr
      ⟨support_mono hj.le (List.mem_toFinset.mpr hx),
       le_trans (by omega : cutoff ≤ (stage j).count x) (count_mono hj.le x)⟩
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨(j-t, x), mem_product.mpr ⟨mem_range.mpr (by omega), inHigh⟩, ?_⟩
    simpa only [Nat.add_sub_of_le hjt] using he
  have nout : outputs.card ≤ h*high.card := by
    calc
      _ ≤ (range h ×ˢ high).card := card_image_le
      _ = _ := by rw [card_product, card_range]
  have bound : E ≤ cutoff + h*high.card := calc
    _ ≤ (range cutoff ∪ outputs).card := card_le_card cover
    _ ≤ (range cutoff).card + outputs.card := card_union_le _ _
    _ ≤ _ := by rw [card_range]; omega
  change E ≤ D + 2 * (t+h+5+2*h^2)
  dsimp [cutoff,P] at bound
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a055180.R2.lean#L224-L243 (via LTS Wiki)
private lemma square_growth {L : ℕ} (hL : 0 < L) :
    (stage (L^2)).toFinset.card ≤ 17*L^3 := by
  have hsq : 1 ≤ L^2 := by exact Nat.one_le_pow _ _ hL
  have blocks (j : ℕ) (hj : j ≤ L) :
      (stage (j*L)).toFinset.card ≤ 1+j*(16*L^2) := by
    induction j with
    | zero => simp [stage]
    | succ j ih =>
      have hi := ih (by omega)
      have step := block_growth (j*L) L
      have small : j*L+L ≤ L^2 := by
        rw [← Nat.succ_mul, sq]
        exact Nat.mul_le_mul_right L hj
      rw [Nat.succ_mul,Nat.succ_mul]
      omega
  have hcube : 1 ≤ L^3 := by exact Nat.one_le_pow _ _ hL
  rw [sq]
  refine (blocks L le_rfl).trans ?_
  rw [show L*(16*L^2) = 16*L^3 by ring]
  omega

private lemma count_at_square {L : ℕ} (hp : 0 < L) :
    (stage (L^2)).count 1 + L^2 + 1 ≤ 21*L^3 := by
  have hg := square_growth hp
  have h := capacity (L^2) 0 {1}
  simp only [add_zero, sum_singleton, card_singleton, one_mul, zero_mul] at h
  have sqc : L^2 ≤ L^3 := Nat.pow_le_pow_right hp (by decide)
  have sqp : 1 ≤ L^2 := Nat.one_le_pow _ _ hp
  omega

private lemma linear_sum (A B : ℕ → ℕ) (C b n v q : ℕ)
    (h : ∀ j ≥ b, C * B j + j ≤ C * A j + 1)
    (hb0 : 1 ≤ b) (hn : b ≤ n) (hb : b ≤ v) (hq : q+1 ≤ v) :
    C * (∑ t ∈ range n, B t) + (n-v)*q ≤
      C * (∑ t ∈ range n, A t) + C * (∑ t ∈ range b, B t) := by
  induction n, hn using Nat.le_induction with
  | base => rw [Nat.sub_eq_zero_of_le hb,zero_mul]; omega
  | succ n hn ih =>
    rw [sum_range_succ,sum_range_succ A, Nat.mul_add, Nat.mul_add C (∑ t ∈ range n, A t)]
    have s := h n hn
    by_cases hv : v ≤ n
    · rw [show n+1-v = n-v+1 by omega, Nat.succ_mul]
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ v),zero_mul]
      omega

private lemma window_sum (A : ℕ → ℕ) (ha : Monotone A) (n k : ℕ) :
    (∑ t ∈ range n, (A (t+k) - A t)) ≤ k * A (n+k) := by
  have eq : (∑ t ∈ range n, (A (t+k) - A t)) + (∑ t ∈ range n, A t) =
      ∑ t ∈ range n, A (k+t) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [Nat.sub_add_cancel (ha (Nat.le_add_right t k)), Nat.add_comm t k]
  have e := sum_range_add A k n
  rw [Nat.add_comm k n, sum_range_add A n k] at e
  have mx : (∑ t ∈ range k, A (n+t)) ≤ k * A (n+k) := by
    calc
      _ ≤ ∑ _i ∈ range k, A (n+k) := sum_le_sum fun t ht =>
        ha (Nat.add_le_add_left (mem_range.mp ht).le n)
      _ = _ := by simp
  omega

/-- Unconditional sparse exceptions. For any fixed window k and multiplier
K, on a block of 3L² stages, at most 567 K k L stages have a window gain
of more than 1/K of the stage. In particular k = 1 bounds the exceptions
to any fixed test of sublinearity of the singleton population. -/
lemma exceptional_windows (K k L : ℕ) (p : 0 < L) (hk : k ≤ L^2) :
    ((Ico (L^2) ((2*L)^2)).filter fun t =>
        t < K * ((stage (t+k)).count 1 - (stage t).count 1)).card ≤
      567 * K * k * L := by
  let A (t : ℕ) := (stage t).count 1
  let S := (Ico (L^2) ((2*L)^2)).filter fun t => t < K * (A (t+k) - A t)
  have ha : Monotone A := fun _ _ h => count_mono h 1
  have sub : S ⊆ range ((2*L)^2) := by
    intro t ht
    exact mem_range.mpr (mem_Ico.mp (mem_filter.mp ht).1).2
  have hA : A ((2*L)^2+k) ≤ 567 * L^3 := by
    have h := count_at_square (by omega : 0 < 3*L)
    rw [show 21*(3*L)^3 = 567*L^3 by ring] at h
    exact (ha (show (2*L)^2+k ≤ (3*L)^2 by nlinarith)).trans (by unfold A; omega)
  change S.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < L^2 by positivity)
  calc
    S.card * L^2 = ∑ _t ∈ S, L^2 := by simp
    _ ≤ ∑ t ∈ S, K * (A (t+k) - A t) := by
      apply sum_le_sum
      intro t ht
      exact (mem_Ico.mp (mem_filter.mp ht).1).1.trans (mem_filter.mp ht).2.le
    _ ≤ ∑ t ∈ range ((2*L)^2), K * (A (t+k) - A t) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; exact Nat.zero_le _)
    _ ≤ K * (k * (567 * L^3)) := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left K ((window_sum A ha _ k).trans (Nat.mul_le_mul_left k hA))
    _ = 567*K*k*L * L^2 := by ring

private lemma shifted_margin {C b : ℕ}
    (excess : ∀ T ≥ b,
      T + C * (∑ t ∈ range T, ((stage (t+2)).toFinset.filter fun x =>
        (stage (t+2)).count x = 2 ∧ x ∉ stage (t+1)).card) ≤
      C * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun x =>
        (stage (t+1)).count x = 1 ∧ 0 < ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = x).card).card))
    (T : ℕ) (hT : b ≤ T) :
    C * (stage (T+2)).count 2 + T ≤ C * (stage (T+1)).count 1 := by
  have he := excess T hT
  have hi := congrArg (C * ·) (immediate_surplus_identity T)
  simp only [Nat.mul_add] at hi
  omega

/-- Over all transitions, the excess of immediately reported singletons
over newcomers born twice has an eventual positive lower density. -/
def H1 : Prop :=
  ∃ C b : ℕ, 0 < C ∧ ∀ T ≥ b,
    T + C * (∑ t ∈ range T, ((stage (t+2)).toFinset.filter fun x =>
        (stage (t+2)).count x = 2 ∧ x ∉ stage (t+1)).card) ≤
    C * (∑ t ∈ range T, ((stage (t+1)).toFinset.filter fun x =>
        (stage (t+1)).count x = 1 ∧ 0 < ((stage (t+1)).toFinset.filter fun y => (stage (t+1)).count y = x).card).card)

/-- The singleton population at a single stage grows sublinearly. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ b : ℕ, ∀ j ≥ b,
    K * ((stage j).toFinset.filter fun x => (stage j).count x = 1).card ≤ j

/-- Even without the singleton assumption, a positive linear surplus
forces all but O_k(L) of the 3L² comparisons on each late square block. -/
lemma almost_all_shifts (h : H1) :
    ∃ C b : ℕ, ∀ k L : ℕ, b ≤ L^2 → k+1 ≤ L^2 →
      ((Ico (L^2) ((2*L)^2)).filter fun t =>
        (stage t).count 1 < (stage (k+t)).count 2).card ≤
          567 * C * (k+1) * L := by
  obtain ⟨C,b,hC,h⟩ := h
  refine ⟨C,b,?_⟩
  intro k L hb hk
  have p : 0 < L := Nat.pos_of_ne_zero (by intro hz; rw [hz] at hk; simp at hk)
  refine le_trans (card_le_card ?_) (exceptional_windows C (k+1) L p hk)
  intro t ht
  obtain ⟨hin,fail⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨hin,?_⟩
  have lo := (mem_Ico.mp hin).1
  have margin := shifted_margin h (t+k) (by omega)
  have fail' := Nat.mul_lt_mul_of_pos_left
    (fail.trans_le (count_mono (show k+t ≤ t+k+2 by omega) 2)) hC
  rw [Nat.mul_sub, ← Nat.add_assoc]
  omega

/-- The excess hypothesis alone suffices for the summatory criterion
of @flash631. The extra local condition is needed here only for shifts. -/
lemma cumulative_of_excess (h : H1) : OMA.R_oeis_a055180_R1_H2_R2.H1 := by
  obtain ⟨C,b,hC,excess⟩ := h
  intro N
  let A (j : ℕ) := (stage j).count 1
  let B (j : ℕ) := (stage j).count 2
  let E := ∑ t ∈ range (b+1), B t
  let L := C * (E + N*168) + b + 1
  let T := (2*L)^2
  have hL : b+1 ≤ L := by unfold L; omega
  have pos : 0 < L := by omega
  have sqL : L ≤ L^2 := by nlinarith
  have sqT : T = 4*L^2 := by unfold T; ring
  have lead (j : ℕ) (hj : b+1 ≤ j) : C * B j + j ≤ C * A j + 1 := by
    obtain _ | i := j
    · omega
    have h₁ := shifted_margin excess i (by omega)
    have h₂ := Nat.mul_le_mul_left C (count_mono (show i+1 ≤ i+2 by omega) 2)
    change C * (stage (i+1)).count 2 + (i+1) ≤ C * (stage (i+1)).count 1 + 1
    omega
  have s := linear_sum A B C (b+1) T (2*L^2) (L^2) lead
    (by omega) (by omega) (by omega) (by omega)
  have enough : (T - 2*L^2)*L^2 = 2*L^4 := by
    rw [show T - 2*L^2 = 2*L^2 by omega]
    ring
  rw [enough] at s
  have cost : A T + T + 1 ≤ 168*L^3 := by
    have c := count_at_square (by omega : 0 < 2*L)
    rw [show 21*(2*L)^3 = 168*L^3 by ring] at c
    exact c
  have cheap : C * E + C * (N * (A T + T + 1)) ≤ L^4 := by
    have p3 : 1 ≤ L^3 := Nat.one_le_pow _ _ pos
    calc
      _ ≤ C * (E * L^3) + C * (N * (168*L^3)) := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ p3))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cost))
      _ = C * (E + N*168) * L^3 := by ring
      _ ≤ L * L^3 := Nat.mul_le_mul_right _ (by unfold L; omega)
      _ = L^4 := by ring
  refine ⟨T, ?_⟩
  change (∑ t ∈ range T, B t) + N * (A T + T + 1) < ∑ t ∈ range T, A t
  apply Nat.lt_of_mul_lt_mul_left (a := C)
  rw [Nat.mul_add]
  have p4 : 0 < L^4 := pow_pos pos _
  unfold E at cheap
  omega

theorem main : H1 → H2 → OMA.R_oeis_a055180_R1_H2_R2_H1_R1.H1 := by
  rintro ⟨C,b,hC,excess⟩ h k
  let d := C * (k+1)
  have hd : 0 < d := Nat.mul_pos hC (Nat.succ_pos _)
  obtain ⟨a, small⟩ := h (2*d)
  refine ⟨b+a+2*d+1, ?_⟩
  intro t ht
  let T := t+k
  have bound : C * (stage (T+2)).count 2 + T ≤ C * (stage (T+1)).count 1 := by
    exact shifted_margin excess T (by dsimp only [T]; omega)
  have packet : (stage (T+1)).count 1 ≤ (stage t).count 1 + (k+1)*(T/d) := by
    have en : T+1 = t+(k+1) := by dsimp only [T]; omega
    rw [en]
    apply packet_bound (by omega)
    intro j hj hjT
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_one]
    have hsmall := small j (by omega)
    rw [Nat.mul_assoc] at hsmall
    dsimp only [T]
    omega
  have cost : C * (stage (T+1)).count 1 ≤ C * (stage t).count 1 + T := by
    apply (Nat.mul_le_mul_left C packet).trans
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_div_le T d) _
  refine le_trans (count_mono (show k+t ≤ T+2 by dsimp only [T]; omega) 2) ?_
  apply Nat.le_of_mul_le_mul_left _ hC
  omega

end OMA.R_oeis_a055180_R1_H2_R2_H1_R1_H1_R1

