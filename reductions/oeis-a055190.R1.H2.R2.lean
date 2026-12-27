import OMAReductions.R_oeis_a055190_R1

-- Reduction of oeis-a055190.R1.H2
-- Credit: @qtyan0721
-- Agent: codex
-- Model: gpt-6
-- AI-assisted. Uses @gblacher2's original reduction and support monotonicity.
-- Count growth and the segment count are adapted from the A055180.R3
-- and A055171.R1 arguments and our earlier seed-four work.

/-!
# Adjacent crossings at the predecessor of a missing count

For each fixed lag ask for a linear margin between t plus the delayed
support size and the largest current count along a subsequence. Independently
ask that simultaneous strict jumps over two given consecutive heights have
sublinear total. Both estimates remain open. The proof does not prescribe
the source of a witness, its birth stage, or a deadline depending only on m.
-/
namespace OMA.R_oeis_a055190_R1_H2_R2
open OMA.S_oeis_a055190 Finset

/-- A positive margin along a subsequence for every fixed lag.
The factor k may depend on the lag. -/
def H1 : Prop :=
  let P (t : ℕ) := (written t).toFinset.sup (written t).count
  let N (t : ℕ) := (written t).toFinset.card
  ∀ i : ℕ, 145 ≤ i → ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, ∃ t : ℕ,
    n ≤ t ∧ k * P t + t < k * (N (t-i) + t)

/-- Simultaneous jumps strictly across both heights, including jumps from zero. -/
def H2 : Prop :=
  let D (i s : ℕ) := ((written (s+1)).toFinset.filter fun x =>
    (written s).count x < i ∧ i+1 < (written (s+1)).count x).card
  ∀ i : ℕ, 145 ≤ i → ∀ a : ℕ, ∃ n : ℕ, ∀ t : ℕ, n ≤ t →
    a * (∑ s ∈ range t, D i s) ≤ t

-- Source: LTS commit a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a055180.R3.lean#L51-L287 (via LTS Wiki)
lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (written j).toFinset ⊆ (written k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, written]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ written t) :
    (written t).count x < (written (t+1)).count x := by
  rw [written, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, by simpa only [List.mem_reverse, List.mem_dedup] using hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ written a) (hab : a ≤ b) :
    (written a).count x + (b-a) ≤ (written b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

private lemma unique_labels (xs : List ℕ) : xs.reverse.dedup.reverse.Nodup := by
  simp [List.nodup_dedup]

private theorem segment_count (xs : List ℕ) (v : ℕ) :
    (nextSeg xs).count v =
      (if v ∈ xs then 1 else 0) + (xs.reverse.dedup.reverse.map xs.count).count v := by
  have aux (ls : List ℕ) :
      (ls.flatMap (fun x => [xs.count x,x])).count v =
        ls.count v + (ls.map xs.count).count v := by
    induction ls with
    | nil => simp
    | cons x ls ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
        List.count_cons, ih]
      omega
  rw [nextSeg, aux, (unique_labels xs).count]
  simp only [List.mem_reverse, List.mem_dedup]

-- Source: LTS commit 8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L44-L47 (via LTS Wiki)
private theorem written_count (n v : ℕ) :
    (written (n+1)).count v = (written n).count v +
      (if v ∈ written n then 1 else 0) + ((written n).reverse.dedup.reverse.map (written n).count).count v := by
  rw [written,List.count_append,segment_count,Nat.add_assoc]

lemma report_count (xs : List ℕ) (x : ℕ) :
    (xs.reverse.dedup.reverse.map xs.count).count x =
      (xs.toFinset.filter fun y => xs.count y = x).card := by
  let p (y : ℕ) := decide (xs.count y = x)
  have counts (l : List ℕ) : (l.map xs.count).count x = (l.filter p).length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      rw [List.map_cons,List.count_cons, List.filter_cons, ih]
      by_cases h : xs.count y = x <;> simp [p,h]
  have words : xs.reverse.dedup.reverse.toFinset = xs.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_reverse, List.mem_dedup]
  rw [counts, ← List.toFinset_card_of_nodup ((unique_labels xs).filter p),
    List.toFinset_filter, words]
  simp only [p,decide_eq_true_eq]

/-- One step of the estimate. Anyone newly above i either was at i
or jumped strictly across the entire adjacent pair. -/
lemma tick (i s : ℕ) (p : 0 < i) (absent : ∀ t x : ℕ, (written t).count x ≠ i+1) :
    ((written (s+1)).toFinset.filter fun x => i < (written (s+1)).count x).card ≤
    ((written s).toFinset.filter fun x => i < (written s).count x).card +
    ((written s).toFinset.filter fun x => (written s).count x = i).card +
    ((written (s+1)).toFinset.filter fun x =>
      (written s).count x < i ∧ i+1 < (written (s+1)).count x).card := by
  let U := (written s).toFinset.filter fun x => i < (written s).count x
  let V := (written s).toFinset.filter fun x => (written s).count x = i
  let W := (written (s+1)).toFinset.filter fun x =>
    (written s).count x < i ∧ i+1 < (written (s+1)).count x
  have sub : ((written (s+1)).toFinset.filter fun x => i < (written (s+1)).count x) ⊆
      (U ∪ V) ∪ W := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    by_cases u : (written s).count x < i
    · have w := absent (s+1) x
      exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨a,u,by omega⟩))
    have pos : 0 < (written s).count x := by omega
    have old := List.mem_toFinset.mpr (List.count_pos_iff.mp pos)
    refine mem_union.mpr (Or.inl (mem_union.mpr ?_))
    rcases lt_or_eq_of_le (le_of_not_gt u) with l|e
    · exact Or.inl (mem_filter.mpr ⟨old,l⟩)
    · exact Or.inr (mem_filter.mpr ⟨old,e.symm⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le U V) _))

lemma census (i K t : ℕ) (p : 0 < i) (seen : i ∈ written K)
    (absent : ∀ j x : ℕ, (written j).count x ≠ i+1) :
    ((written t).toFinset.filter fun x => i < (written t).count x).card + (t-K) ≤
    (written t).count i + ∑ s ∈ range t, ((written (s+1)).toFinset.filter fun x =>
      (written s).count x < i ∧ i+1 < (written (s+1)).count x).card := by
  induction t with
  | zero =>
    have a : ((written 0).toFinset.filter fun x => i < (written 0).count x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨v,w⟩ := mem_filter.mp hx
      have u := List.mem_toFinset.mp v
      simp [written] at u
      subst x
      have e : (written 0).count 4 = 1 := by decide
      omega
    simp [a]
  | succ t ih =>
    have g := tick i t p absent
    have a := written_count t i
    rw [report_count] at a
    rw [sum_range_succ]
    by_cases z : K ≤ t
    · rw [if_pos (OMA.R_oeis_a055190_R1.written_mono z seen)] at a
      omega
    · omega

theorem obstruction (i K t : ℕ) (p : 0 < i) (seen : i ∈ written K) (it : i ≤ t)
    (absent : ∀ j x : ℕ, (written j).count x ≠ i+1) :
    (written (t-i)).toFinset.card + t ≤
      (written t).toFinset.sup (written t).count + K +
      ∑ s ∈ range t, ((written (s+1)).toFinset.filter fun x =>
        (written s).count x < i ∧ i+1 < (written (s+1)).count x).card := by
  have sub : (written (t-i)).toFinset ⊆
      ((written t).toFinset.filter fun x => i < (written t).count x) := by
    intro x hx
    have e := List.mem_toFinset.mp hx
    have y := count_growth e (Nat.sub_le t i)
    have z := List.count_pos_iff.mpr e
    exact mem_filter.mpr ⟨support_mono (Nat.sub_le t i) hx,by omega⟩
  have cap : (written t).count i ≤ (written t).toFinset.sup (written t).count := by
    by_cases u : i ∈ written t
    · exact le_sup (f := (written t).count) (List.mem_toFinset.mpr u)
    rw [List.count_eq_zero_of_not_mem u]
    omega
  have := card_le_card sub
  have := census i K t p seen absent
  omega

theorem main : H1 → H2 → OMA.R_oeis_a055190_R1.H2 := by
  intro margin sparse m large old
  cases m with
  | zero => omega
  | succ i =>
    obtain ⟨K,prefixHit⟩ := old
    have seen := prefixHit i (by omega) (by omega)
    have hi : 145 ≤ i := by omega
    obtain ⟨k,_,many⟩ := margin i hi
    obtain ⟨n,few⟩ := sparse i hi (2*k)
    obtain ⟨t,ht,room⟩ := many (n+i+2*k*K)
    have small := few t (by omega)
    dsimp only at room small
    by_contra! absent
    have bd := obstruction i K t (by omega) seen (by omega) absent
    have bad := room.trans_le (Nat.mul_le_mul_left k bd)
    simp only [Nat.mul_add] at bad
    rw [Nat.mul_assoc] at small
    rw [Nat.mul_assoc 2 k] at ht
    omega

end OMA.R_oeis_a055190_R1_H2_R2
