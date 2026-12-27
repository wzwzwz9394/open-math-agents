import OMAReductions.R_oeis_a055180_R1

/-!
# Second reports in the cumulative counting sequence A055180

Credit: @billylubanski with Codex (GPT-6).
Source: https://oeis.org/A055180, Clark Kimberling.
Statement by @jsnider3 and parent reduction by @gblacher2.
The support and segment formulas below credit @istamenkovic and @kaleidoKurt.
The observation that individual reports skip counts is also recorded in
the LTS wiki failure log for oeis-a055180.R1.H2.

Consider every label newly printed at the transition t to t+1.
At t+W it has W-1 ordinary copies plus all the reports it has received.
Call it light if at most two reports have arrived. If d+1 is missing
with 1 ≤ d ≤ W, every light label must receive its second report exactly
at delay d. This holds for labels born far below the record, with no
requirement about leadership, ties or later third reports.

The finite theorems count_certificate and one_hole use that injection
and disjointness across delays. The first hypothesis alone then leaves
at most one possible omission greater than one. The other bounds the
share of births returning at a single fixed delay. The choice of 256
specifies a sufficient fraction, with no claim of optimality.
-/

namespace OMA.R_oeis_a055180_R1_H2_R3

open OMA.S_oeis_a055180
open Finset

-- Support growth adapted from @istamenkovic, A055180 R3.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/37121b073d6b2192f5bff0ab4d65d3bf9e8345ee/reductions/oeis-a055180.R3.lean
lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (stage j).toFinset ⊆ (stage k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, stage]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ stage t) :
    (stage t).count x < (stage (t+1)).count x := by
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ stage a) (hab : a ≤ b) :
    (stage a).count x + (b-a) ≤ (stage b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

-- Segment counts from @kaleidoKurt, A055171 R1 via @istamenkovic, A055180 R3.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L11-L27 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L29-L42 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8df6f28cd623aca72b421b19bb423a7ec48b3e2e/reductions/oeis-a055171.R1.lean#L44-L47 (via LTS Wiki)
private theorem stage_count (n v : ℕ) :
    (stage (n+1)).count v = (stage n).count v +
      (if v ∈ stage n then 1 else 0) + ((stage n).eraseDups.map (stage n).count).count v := by
  rw [stage,List.count_append,segment_count,Nat.add_assoc]


lemma born_mem {v t : ℕ} (hv : v ∈ ((stage (t+1)).toFinset \ (stage t).toFinset)) : v ∈ stage (t+1) :=
  List.mem_toFinset.mp (mem_sdiff.mp hv).1

lemma born_lower {v t d : ℕ} (h : v ∈ ((stage (t+1)).toFinset \ (stage t).toFinset)) (hd : 0 < d) :
    d ≤ (stage (t+d)).count v := by
  have a := born_mem h
  have b := count_growth a (show t+1 ≤ t+d by omega)
  have c := List.count_pos_iff.mpr a
  omega

lemma alive {v t d : ℕ} (h : v ∈ ((stage (t+1)).toFinset \ (stage t).toFinset)) (hd : 0 < d) : v ∈ stage (t+d) :=
  List.count_pos_iff.mp (hd.trans_le (born_lower h hd))

/-- If d+1 never occurs as a count, all light labels must place
their second report at exactly the same delay d. -/
theorem forced_second {W d : ℕ} (hd : 0 < d) (hw : d ≤ W)
    (miss : ∀ k v : ℕ, (stage k).count v ≠ d+1) (t : ℕ) :
    (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+W)).count v ≤ W+1) ⊆ (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+d)).count v = d ∧ v ∈ ((stage (t+d)).eraseDups.map (stage (t+d)).count)) := by
  intro v hv
  obtain ⟨hb, cap⟩ := mem_filter.mp hv
  have hm := alive hb hd
  have ll := born_lower hb hd
  have g := count_growth hm (show t+d ≤ t+W by omega)
  have no := miss (t+d) v
  have he : (stage (t+d)).count v = d := by omega
  refine mem_filter.mpr ⟨hb, he, ?_⟩
  by_contra hn
  apply miss (t+d+1) v
  rw [stage_count, if_pos hm, List.count_eq_zero.mpr hn, he, add_zero]

/-- Distinct positive delays charge disjoint sets of labels, even if
more than one source reports the label at the second time. -/
theorem unique_delay {d e t v : ℕ} (hd : 0 < d) (he : 0 < e)
    (u : v ∈ (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+d)).count v = d ∧ v ∈ ((stage (t+d)).eraseDups.map (stage (t+d)).count)))
    (w : v ∈ (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+e)).count v = e ∧ v ∈ ((stage (t+e)).eraseDups.map (stage (t+e)).count))) : d = e := by
  have f : ∀ i j : ℕ, 0 < i →
      v ∈ (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+i)).count v = i ∧ v ∈ ((stage (t+i)).eraseDups.map (stage (t+i)).count)) →
      v ∈ (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+j)).count v = j ∧ v ∈ ((stage (t+j)).eraseDups.map (stage (t+j)).count)) → i < j → False := by
    intro i j hi a b hij
    obtain ⟨hb, hl, hr⟩ := mem_filter.mp a
    have hu := (mem_filter.mp b).2.1
    have up := count_growth (alive hb (show 0 < i+1 by omega)) (show t+(i+1) ≤ t+j by omega)
    rw [← Nat.add_assoc t i 1, stage_count, if_pos (alive hb hi)] at up
    have := List.count_pos_iff.mpr hr
    omega
  exact le_antisymm (le_of_not_gt (f e d he w u)) (le_of_not_gt (f d e hd u w))

theorem second_bound {W d : ℕ} (hd : 0 < d) (hw : d ≤ W)
    (miss : ∀ k v : ℕ, (stage k).count v ≠ d+1) (T : ℕ) :
    (∑ t ∈ range T, (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+W)).count v ≤ W+1).card) ≤
    (∑ t ∈ range T, (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+d)).count v = d ∧ v ∈ ((stage (t+d)).eraseDups.map (stage (t+d)).count)).card) :=
  sum_le_sum fun t _ => card_le_card (forced_second hd hw miss t)

/-- A fixed positive fraction of births can stay light for an arbitrarily
chosen finite window. The prefix may depend on the window. -/
def H1 : Prop := ∀ W N : ℕ, 180 ≤ W → ∃ T ≥ N,
  (∑ t ∈ range T, ((stage (t+1)).toFinset \ (stage t).toFinset).card) <
    256 * (∑ t ∈ range T, (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+W)).count v ≤ W+1).card)

/-- No fixed large delay eventually accounts for more than one birth
in 256, up to a starting prefix depending on that delay. -/
def H2 : Prop := ∀ d : ℕ, 179 ≤ d → ∃ N : ℕ, ∀ T ≥ N,
  256 * (∑ t ∈ range T, (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+d)).count v = d ∧ v ∈ ((stage (t+d)).eraseDups.map (stage (t+d)).count)).card) ≤
    (∑ t ∈ range T, ((stage (t+1)).toFinset \ (stage t).toFinset).card)

/-- A finite certificate for an exact count. Both statistics are computed
from arbitrary birth rounds below T, with no assumption on which labels lead. -/
theorem count_certificate {T W d : ℕ} (hd : 0 < d) (hw : d ≤ W)
    (h : (∑ t ∈ range T, (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+d)).count v = d ∧ v ∈ ((stage (t+d)).eraseDups.map (stage (t+d)).count)).card) <
    (∑ t ∈ range T, (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+W)).count v ≤ W+1).card)) :
    ∃ k v : ℕ, (stage k).count v = d+1 := by
  by_contra miss
  exact (second_bound hd hw (fun k v hv => miss ⟨k,v,hv⟩) T).not_gt h

/-- A single light label up to W leaves room for at most one omission
among the counts 2 through W+1. -/
theorem one_hole {T W d e : ℕ} (pos : 0 < (∑ t ∈ range T, (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+W)).count v ≤ W+1).card))
    (hd : 0 < d) (he : 0 < e) (hdw : d ≤ W) (hew : e ≤ W)
    (a : ∀ k v : ℕ, (stage k).count v ≠ d+1)
    (b : ∀ k v : ℕ, (stage k).count v ≠ e+1) : d = e := by
  by_contra hn
  have z (t) : (((stage (t+1)).toFinset \ (stage t).toFinset).filter fun v =>
      (stage (t+W)).count v ≤ W+1).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hn (unique_delay hd he (forced_second hd hdw a t hv)
      (forced_second he hew b t hv))
  simp only [z, Finset.sum_const_zero, lt_self_iff_false] at pos

/-- The first hypothesis alone permits at most one missing count greater than one. -/
theorem single_gap (mass : H1) {d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (a : ∀ k v : ℕ, (stage k).count v ≠ d+1)
    (b : ∀ k v : ℕ, (stage k).count v ≠ e+1) : d = e := by
  obtain ⟨T, _, hh⟩ := mass (d+e+180) 0 (by omega)
  exact one_hole (T:=T) (W:=d+e+180) (by omega) hd he (by omega) (by omega) a b

theorem main : H1 → H2 → OMA.R_oeis_a055180_R1.H2 := by
  intro mass thin m hm _
  obtain ⟨N, hN⟩ := thin (m-1) (by omega)
  obtain ⟨T, ht, hp⟩ := mass m N hm
  have h := hN T ht
  obtain ⟨k,v,hv⟩ := count_certificate (T:=T) (W:=m) (d:=m-1)
    (by omega) (by omega) (by omega)
  exact ⟨k,v,by omega⟩

end OMA.R_oeis_a055180_R1_H2_R3
