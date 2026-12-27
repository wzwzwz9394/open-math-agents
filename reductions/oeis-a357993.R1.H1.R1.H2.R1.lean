import OMAReductions.R_oeis_a357993_R1_H1_R1

-- Reduction oeis-a357993.R1.H1.R1.H2.R1 of step oeis-a357993.R1.H1.R1.H2
-- Credit: @billylubanski
-- Source: https://oeis.org/A357993 and https://oeis.org/A357961

/-!
# A357993. Counting to the right of a retained label

Written with Codex (GPT-6). The rank and cutoff lemmas are due to @thehalvo
in reductions/oeis-a357993.R1.lean. The charge argument adapts the tally
and transfer of @minimumnz in reductions/oeis-a357993.R1.H1.R1.lean.
The sharper final cap below also adapts that file.

Write U(t,z) for the number of unused positive labels at most z. If at
least r such labels remain at F, an arrival of weight at most r forces
the next selection to be at most z. We count only arrivals strictly
above z. This separates the costs. Every still unused right-hand label
occupies one of U(F,F) - U(F,z) positions, and each charged arrival uses
one of U(c,z) - U(F,z) positions. The final arrival is handled separately.

The initial 11 exponents follow from counting the available offsets.
Both remaining estimates involve the sequence only through time c.
If a light label in the first b offsets persists, the charge threshold
increases from three to four.
-/

namespace OMA.R_oeis_a357993_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a357993 OMA.R_oeis_a357993_R1
open scoped Classical

/-- If there is no light label among the first b offsets at c, then
there are enough labels of weight at most three still available above x. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 1=1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1))+1=(Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 16 ≤ e →
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let c := x-e+2*(e-b)
    let F := x+2*e-2
    let m := unusedBelow a c (x+1)
    Unused a c x → 3 ≤ m → 2 < (Nat.digits 2 (a c)).sum →
    (Nat.digits 2 (a c)).sum ≠ m →
    (¬ ∃ y ∈ Ioc x (x+b), Unused a c y ∧ (Nat.digits 2 y).sum ≤ 2) →
    m + b <
      ((Ioc x F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 3)).card + 8

/-- If one of the first b offsets is light and unused at c, use the
weight-four count beyond the short initial interval. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, a 1=1 →
    (∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1))+1=(Nat.digits 2 (a n)).sum) →
    ∀ e : ℕ, 16 ≤ e →
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let c := x-e+2*(e-b)
    let F := x+2*e-2
    let m := unusedBelow a c (x+1)
    Unused a c x → 3 ≤ m → 2 < (Nat.digits 2 (a c)).sum →
    (Nat.digits 2 (a c)).sum ≠ m →
    (∃ y ∈ Ioc x (x+b), Unused a c y ∧ (Nat.digits 2 y).sum ≤ 2) →
    unusedBelow a c (x+b+1) + b <
      ((Ioc (x+b) F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 4)).card + 9

/-- A low-weight arrival on the right spends an unused position on the left
on the following move. Only the last arrival can escape the charge. -/
lemma exterior_charge {a : ℕ → ℕ}
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {c F z r : ℕ} (pc : 0 < c) (cf : c ≤ F) (zf : z ≤ F)
    (last : r ≤ unusedBelow a F (z+1)) :
    ((Ioc z F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ r)).card +
      2 * unusedBelow a F (z+1) ≤
    unusedBelow a c (z+1) + unusedBelow a F (F+1) +
      if z < a F ∧ a F ≤ F ∧ (Nat.digits 2 (a F)).sum ≤ r then 1 else 0 := by
  let S := fun t => (Ioc z F).filter (fun v => Unused a t v ∧ (Nat.digits 2 v).sum ≤ r)
  let sm := fun t => if z < a t ∧ a t ≤ F ∧ (Nat.digits 2 (a t)).sum ≤ r then (1:ℕ) else 0
  have tally (n : ℕ) (pn : 0 < n) : (S n).card = (S (n+1)).card + sm (n+1) := by
    have eq : S (n+1) = (S n).erase (a (n+1)) := by
      ext i
      simp only [S,mem_erase,mem_filter,unused_succ]
      grind
    rw [eq]
    unfold sm
    split
    · rename_i h
      exact (card_erase_add_one (mem_filter.mpr
        ⟨mem_Ioc.mpr ⟨h.1,h.2.1⟩,(rule n pn).1,h.2.2⟩ : a (n+1) ∈ S n)).symm
    · rename_i h
      have no : a (n+1) ∉ S n := by
        intro mem
        obtain ⟨m,_,l⟩ := mem_filter.mp mem
        exact h ⟨(mem_Ioc.mp m).1,(mem_Ioc.mp m).2,l⟩
      rw [erase_eq_of_notMem no,add_zero]
  have charge (n : ℕ) (cn : c ≤ n) (nf : n ≤ F) :
      (S c).card + unusedBelow a n (z+1) ≤ unusedBelow a c (z+1) + (S n).card + sm n := by
    induction n, cn using Nat.le_induction with
    | base => omega
    | succ n cn ih =>
      have st := ih (by omega)
      have u := tally n (by omega)
      have v := hole_step a n z (rule n (by omega)).1
      have pick : (Nat.digits 2 (a n)).sum ≤ r → a (n+1) ≤ z := fun w =>
        pick_low rule (by omega) (w.trans (last.trans (holes_mono_time a _ (by omega : n ≤ F))))
      have single : sm n ≤ if a (n+1) ≤ z then 1 else 0 := by
        unfold sm
        split
        · rename_i h
          rw [if_pos (pick h.2.2)]
        · exact Nat.zero_le _
      omega
  let A := (range (z+1)).filter (Unused a F)
  have dis : Disjoint A (S F) := by
    refine disjoint_left.mpr ?_
    intro v ha hb
    have lt := mem_range.mp (mem_filter.mp ha).1
    have gt := (mem_Ioc.mp (mem_filter.mp hb).1).1
    omega
  have cap : unusedBelow a F (z+1) + (S F).card ≤ unusedBelow a F (F+1) := by
    change A.card + (S F).card ≤ _
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro v hv
    rcases mem_union.mp hv with ha | hs
    · obtain ⟨m,f⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp m; omega),f⟩
    · obtain ⟨m,f,_⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Ioc.mp m).2),f⟩
  have fin := charge F cf le_rfl
  change (S c).card + 2 * unusedBelow a F (z+1) ≤
    unusedBelow a c (z+1) + unusedBelow a F (F+1) + sm F
  omega

/-- The only k-bit number attaining weight k is the all-ones number. -/
lemma below_all_ones {m k : ℕ} (h : m+1 < 2^k) : (Nat.digits 2 m).sum < k := by
  induction k generalizing m with
  | zero => norm_num at h
  | succ k ih =>
    rw [pow_succ] at h
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rw [Nat.digits_eq_cons_digits_div (by decide) hm.ne', List.sum_cons]
    by_cases heven : m%2 = 0
    · have := binary_weight_bound (m/2) k (by omega)
      omega
    · have := ih (m := m/2) (by omega)
      omega

-- Refines @minimumnz's final_cap from the parent reduction.
lemma strict_final_cap {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {e : ℕ} (he : 5 ≤ e) :
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let F := x+2*e-2
    3 ≤ unusedBelow a F (x+1) → unusedBelow a F (F+1) + 1 < b := by
  intro x b F lo
  let c := x-e+2*(e-b)
  have room : 3*e+1 ≤ x := exponent_room (by omega)
  have bp : 1 ≤ b := by unfold b;omega
  have cf : c ≤ F := by unfold c F; omega
  have pc : 0 < c := by unfold c;omega
  have start : unusedBelow a c (x+1) ≤ b := window_bound a first rule e he
  have init : unusedBelow a c (F+1) + c = F := by
    apply confined_count first rule
    intro i pi ic
    by_cases hi : i=1
    · rw [hi,first]; unfold F;omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pi.ne'
    have lim : j ≤ 2^e+2*e := by change j ≤ x+2*e;unfold F at cf;omega
    have bound := binary_weight_bound _ _ (in_window first rule he (by omega : 0<j) lim).1
    have step := index_bound rule (by omega : 0<j)
    change a (j+1) ≤ F
    unfold c F at *
    omega
  by_contra! bad
  have upper (n : ℕ) (hn : c ≤ n) (lt : n < F) (hx : x < a n) : a (n+1) ≤ F := by
    have hu : a n < x + 3*e := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      change a (i + 1) < x + 3*e
      rcases Nat.eq_zero_or_pos i with rfl|pos
      · rw [Nat.zero_add, first]
        omega
      have lim : i ≤ 2^e+2*e := by change i ≤ x+2*e; unfold F at lt; omega
      have bound := binary_weight_bound _ _ (in_window first rule he pos lim).1
      have step := index_bound rule pos
      unfold F at lt
      omega
    let j := a n - x
    have hj : j < 3*e := by dsimp [j]; omega
    have hd := (Nat.digits_length_le_iff (by decide : 1 < 2) (3*e)).1
      (le_refl (Nat.digits 2 (3*e)).length)
    have hweight := below_all_ones (m := j) (k := (Nat.digits 2 (3*e)).length) (by omega)
    have hsum := weight_offset (e := e) (j := j) (by change j<x;omega)
    change (Nat.digits 2 (x+j)).sum = _ at hsum
    rw [show x+j=a n by unfold j;omega] at hsum
    apply pick_low rule (by omega)
    have := holes_mono_time a (F+1) lt.le
    change unusedBelow a F (F+1) ≤ unusedBelow a n (F+1) at this
    unfold b at bad
    omega
  let low := fun n => if a n ≤ x then (1:ℕ) else 0
  have aux (n : ℕ) (cn : c ≤ n) (nf : n ≤ F) :
      unusedBelow a n (F+1)+n+unusedBelow a n (x+1)+low n ≤ F+b+1 := by
    induction n,cn using Nat.le_induction with
    | base => unfold low;split <;> omega
    | succ n cn ih =>
      have h := ih (by omega)
      have l := hole_step a n x (rule n (by omega)).1
      have u := hole_step a n F (rule n (by omega)).1
      have v := upper n cn nf
      unfold low at *
      split_ifs at * <;> omega
  have := aux F cf le_rfl
  omega

/-- Under the three-hole hypothesis, a failure to remove a light label
prohibits any surplus in the exterior count. At equality of the final rank
and 3, the old non-matching condition rules out a terminal weight of 3. -/
lemma three_bound {a : ℕ → ℕ}
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {x b c F : ℕ} (pc : 0 < c) (cf : c ≤ F) (xf : x ≤ F)
    (lo : 3 ≤ unusedBelow a F (x+1)) (cap : unusedBelow a F (F+1)+1 < b)
    (no : (Nat.digits 2 (a F)).sum ≠ unusedBelow a F (x+1))
    (hi : 2 < (Nat.digits 2 (a F)).sum) :
    ((Ioc x F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 3)).card + 8 ≤
      unusedBelow a c (x+1) + b := by
  have h := exterior_charge rule pc cf xf lo
  split at h
  · rename_i last
    have := last.2.2
    omega
  · omega

/-- A retained label between x and z raises the relevant rank to four. -/
lemma four_bound {a : ℕ → ℕ}
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {x b c F z : ℕ} (pc : 0 < c) (cf : c ≤ F) (zf : z ≤ F)
    (lo : 3 ≤ unusedBelow a F (x+1)) (cap : unusedBelow a F (F+1)+1 < b)
    (more : ∃ y ∈ Ioc x z, Unused a F y) :
    ((Ioc z F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 4)).card + 9 ≤
      unusedBelow a c (z+1) + b := by
  obtain ⟨y,h,hfree⟩ := more
  obtain ⟨xy,yz⟩ := mem_Ioc.mp h
  have bump : unusedBelow a F (y+1) = unusedBelow a F y + 1 := by
    unfold unusedBelow
    rw [range_add_one,filter_insert]
    simp [hfree]
  have four : 4 ≤ unusedBelow a F (z+1) := by
    have l := holes_mono_value a F (show x+1 ≤ y by omega)
    have u := holes_mono_value a F (show y+1 ≤ z+1 by omega)
    change unusedBelow a F (x+1) ≤ unusedBelow a F y at l
    change unusedBelow a F (y+1) ≤ unusedBelow a F (z+1) at u
    omega
  have charge := exterior_charge rule pc cf zf four
  split at charge <;> omega

/-- Before the cut we can remove at most c distinct members of the union
of the x initial labels and the light exterior labels. -/
lemma initial_count (a : ℕ → ℕ) (c x F : ℕ) :
    x + ((Ioc x F).filter (fun v => (Nat.digits 2 v).sum ≤ 3)).card ≤
    c + unusedBelow a c (x+1) +
      ((Ioc x F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 3)).card := by
  let A := Icc 1 x
  let B := (Ioc x F).filter (fun v => (Nat.digits 2 v).sum ≤ 3)
  let D := (Icc 1 c).image a
  let U := (range (x+1)).filter (Unused a c)
  let V := (Ioc x F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 3)
  have dis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro v ha hb
    exact ((mem_Ioc.mp (mem_filter.mp hb).1).1).not_ge (mem_Icc.mp ha).2
  have ub : (A ∪ B) ⊆ D ∪ U ∪ V := by
    intro v hv
    by_cases hd : v ∈ D
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl hd)))
    have free (pos : 0 < v) : Unused a c v := by
      refine ⟨pos,?_⟩
      intro i hi eq
      exact hd (mem_image.mpr ⟨i,hi,eq⟩)
    rcases mem_union.mp hv with hl|hr
    · have l := mem_Icc.mp hl
      exact mem_union.mpr (.inl (mem_union.mpr (.inr
        (mem_filter.mpr ⟨mem_range.mpr (by omega),free l.1⟩))))
    · obtain ⟨m,w⟩ := mem_filter.mp hr
      exact mem_union.mpr (.inr
        (mem_filter.mpr ⟨m,free (by have := (mem_Ioc.mp m).1; omega),w⟩))
  have hx : A.card = x := by simp [A]
  have hc : D.card ≤ c := by
    unfold D
    exact card_image_le.trans (by simp)
  have h := card_le_card ub
  rw [card_union_of_disjoint dis, hx] at h
  have u := card_union_le (D ∪ U) V
  have v := card_union_le D U
  change x + B.card ≤ c + U.card + V.card
  omega

/-- This table concerns only binary weights of offsets up to 28. -/
lemma short_counts {e : ℕ} (he : 5 ≤ e) (hs : e < 16) :
    let b := (Nat.digits 2 (3*e)).length+1
    2*(e-b) + 3*b < e +
      ((Ioc 0 (2*e-2)).filter (fun j => (Nat.digits 2 j).sum ≤ 2)).card + 8 := by
  have tab : ∀ d ∈ Icc 5 15,
      let b := (Nat.digits 2 (3*d)).length+1
      2*(d-b) + 3*b < d +
        ((Ioc 0 (2*d-2)).filter (fun j => (Nat.digits 2 j).sum ≤ 2)).card + 8 := by
    decide +kernel
  exact tab e (mem_Icc.mpr ⟨he,by omega⟩)

lemma small_surplus {a : ℕ → ℕ} (first : a 1 = 1)
    (rule : ∀ n : ℕ, 0 < n → Unused a n (a (n+1)) ∧
      unusedBelow a n (a (n+1)) + 1 = (Nat.digits 2 (a n)).sum)
    {e : ℕ} (he : 5 ≤ e) (hs : e < 16) :
    let x := 2^e
    let b := (Nat.digits 2 (3*e)).length+1
    let c := x-e+2*(e-b)
    let F := x+2*e-2
    unusedBelow a c (x+1) + b <
      ((Ioc x F).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 3)).card + 8 := by
  intro x b c F
  have room : 3*e+1 ≤ x := exponent_room (by omega)
  let I := (Ioc 0 (2*e-2)).filter (fun j => (Nat.digits 2 j).sum ≤ 2)
  let J := (Ioc x F).filter (fun v => (Nat.digits 2 v).sum ≤ 3)
  have sub : I.image (fun j => x+j) ⊆ J := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    obtain ⟨m,w⟩ := mem_filter.mp hj
    obtain ⟨hj0,hje⟩ := mem_Ioc.mp m
    have off := weight_offset (e:=e) (j:=j) (by change j < x; omega)
    change (Nat.digits 2 (x+j)).sum = _ at off
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by unfold F; omega),by omega⟩
  have card : I.card ≤ J.card := by
    have h := card_le_card sub
    rwa [card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)] at h
  have a0 := initial_count a c x F
  have a1 : unusedBelow a c (x+1) ≤ b := window_bound a first rule e he
  have a2 : 2*(e-b) + 3*b < e + I.card + 8 := short_counts he hs
  unfold J at card
  have eq : c = x-e+2*(e-b) := rfl
  omega

lemma keep_light {a : ℕ → ℕ} {c F T : ℕ} (cf : c ≤ F)
    (bad : ((Ioc 0 T).filter (fun v => Unused a c v ∧ (Nat.digits 2 v).sum ≤ 2)).card ≤
      ((Ioc 0 T).filter (fun v => Unused a F v ∧ (Nat.digits 2 v).sum ≤ 2)).card)
    {y : ℕ} (yt : y ≤ T) (hy : Unused a c y) (wy : (Nat.digits 2 y).sum ≤ 2) :
    Unused a F y := by
  let S := fun t => (Ioc 0 T).filter (fun v => Unused a t v ∧ (Nat.digits 2 v).sum ≤ 2)
  have subset : S F ⊆ S c := by
    intro v hv
    obtain ⟨m,h,w⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨m,⟨h.1,fun i hi => h.2 i ?_⟩,w⟩
    exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans cf⟩
  have eq : S F = S c := eq_of_subset_of_card_le subset bad
  have mem : y ∈ S F := by
    rw [eq]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hy.1,yt⟩,hy,wy⟩
  exact (mem_filter.mp mem).2.1

theorem main : H1 → H2 → OMA.R_oeis_a357993_R1_H1_R1.H2 := by
  intro sparse dense a first rule e he x b c F k count hx no hi lo _ _ _
  have room : 3*e+1 ≤ x := exponent_room (by omega)
  have bl : b ≤ e+1 := by
    unfold b
    have hm : 3*e < 2^e := room
    exact Nat.succ_le_succ ((Nat.digits_length_le_iff (by decide) _).2 hm)
  have cf : c < F := by unfold c F b; omega
  have pc : 0 < c := by unfold c; omega
  have xf : x+b ≤ F := by unfold F; omega
  have ft : F ≤ x+3*e := by unfold F; omega
  have cut : 3 ≤ unusedBelow a c (x+1) := lo.trans (holes_mono_time a _ cf.le)
  have cut_ne := no c le_rfl cf.le cut
  have cap : unusedBelow a F (F+1) + 1 < b := strict_final_cap first rule he lo
  by_contra! bad
  have last : 2 < (Nat.digits 2 (a F)).sum := by
    by_contra! light
    have bound : a F ≤ x + 3*e :=
      (in_window first rule he (by omega) (by change F ≤ x+2*e; unfold F; omega)).2
    have free : Unused a c (a F) := by
      refine ⟨entry_pos first rule (by omega),fun i hi' => ?_⟩
      obtain ⟨ip,ic⟩ := mem_Icc.mp hi'
      exact distinct_entries rule ip (by omega)
    have hold := keep_light cf.le bad bound free light
    exact hold.2 F (mem_Icc.mpr ⟨by omega,le_rfl⟩) rfl
  have low := three_bound rule pc cf.le (show x ≤ F by omega) lo cap (no F cf.le le_rfl lo) last
  by_cases small : e < 16
  · exact low.not_gt (small_surplus first rule he small)
  by_cases near : ∃ y ∈ Ioc x (x+b), Unused a c y ∧ (Nat.digits 2 y).sum ≤ 2
  · have more : ∃ y ∈ Ioc x (x+b), Unused a F y := by
      obtain ⟨y,hm,hu,hw⟩ := near
      exact ⟨y,hm,keep_light cf.le bad ((mem_Ioc.mp hm).2.trans (xf.trans ft)) hu hw⟩
    have up := four_bound rule pc cf.le xf lo cap more
    exact up.not_gt (dense a first rule e (by omega) hx cut hi cut_ne near)
  · exact low.not_gt (sparse a first rule e (by omega) hx cut hi cut_ne near)

end OMA.R_oeis_a357993_R1_H1_R1_H2_R1
