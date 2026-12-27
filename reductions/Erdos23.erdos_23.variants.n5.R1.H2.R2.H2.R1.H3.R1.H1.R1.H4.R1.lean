import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

-- Reduction Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4.R1 of step Erdos23.erdos_23.variants.n5.R1.H2.R2.H2.R1.H3.R1.H1.R1.H4
-- Credit: @AvPrince26
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/378724

namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1

/- Count vertices of degree nine. First obtain uniform weight bounds
   on neighborhoods of degrees nine and eight. The case of eight high
   vertices is eliminated here by summing a potential over edges.
   For up to six high vertices we mark one of maximum neighborhood
   weight and record the exact deficit in its exterior. For seven,
   keep the whole independent set of high vertices available. -/
open scoped Classical in
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    ∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)

open scoped Classical in
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    1 ≤ H.card → H.card ≤ 3 →
    ∀ v, v ∈ H →
    (∀ z ∈ H, (∑ y ∈ G.neighborFinset z, G.degree y) ≤ ∑ y ∈ G.neighborFinset v, G.degree y) →
    let A := G.neighborFinset v
    let C := (Aᶜ).erase v
    (∑ y ∈ C, (8-G.degree y)) + 2*G.edgeFinset.card + 1 =
      129 + (∑ a ∈ A, G.degree a) + H.card →
    False

open scoped Classical in
def H3 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    4 ≤ H.card → H.card ≤ 6 →
    ∀ v, v ∈ H →
    (∀ z ∈ H, (∑ y ∈ G.neighborFinset z, G.degree y) ≤ ∑ y ∈ G.neighborFinset v, G.degree y) →
    let A := G.neighborFinset v
    let C := (Aᶜ).erase v
    (∑ y ∈ C, (8-G.degree y)) + 2*G.edgeFinset.card + 1 =
      129 + (∑ a ∈ A, G.degree a) + H.card →
    False

open scoped Classical in
def H4 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj],
    G.CliqueFree 3 →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    97 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 99 →
    (∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 9) →
    (∀ I : Finset (Fin 25), (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 10 ∧ (∑ x ∈ I, G.degree x) + 26 ≤ G.edgeFinset.card) →
    (∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card) →
    (∀ x y, G.Adj x y → G.degree x = 9 → G.degree y ≤ 8) →
    (∀ x, (G.degree x = 9 → (∑ y ∈ G.neighborFinset x, G.degree y) + 31 ≤ G.edgeFinset.card) ∧
      (G.degree x = 8 → (∑ y ∈ G.neighborFinset x, G.degree y) + 33 ≤ G.edgeFinset.card)) →
    let H := univ.filter fun z => G.degree z = 9
    H.card = 7 →
    False

/- When all eight high vertices occur, use a potential on the support
   size in their independent set. The sum of the two potentials is
   nonnegative on every remaining edge. -/
lemma support_potential :
    ∃ u : ℕ → ℤ, (∀ s t : ℕ, s+t ≤ 8 → 0 ≤ u s + u t) ∧
      ∀ s t : ℕ, 1 ≤ t → 3 ≤ s+t → s+t ≤ 8 → t ≤ s+1 →
        (t:ℤ)*u s + 15*s + 10*t ≤ 84 +
          2*((s*(t+2-s):ℕ):ℤ) + 12*((if s < t then 1 else 0 : ℕ):ℤ) := by
  let u : ℕ → ℤ := fun s => if s ≤ 1 then 31 else if s = 2 then 16 else
    if s = 3 then 7 else if s = 4 then 0 else if s = 5 then -7 else if s = 6 then -16 else -31
  refine ⟨u,?_,?_⟩
  · have check : ∀ s t : Fin 9, s.val+t.val ≤ 8 → 0 ≤ u s.val + u t.val := by
      unfold u
      decide +kernel
    exact fun s t h => check ⟨s,by omega⟩ ⟨t,by omega⟩ h
  · have check : ∀ s t : Fin 9, 1 ≤ t.val → 3 ≤ s.val+t.val → s.val+t.val ≤ 8 → t.val ≤ s.val+1 →
        (t.val:ℤ)*u s.val + 15*s.val + 10*t.val ≤ 84 +
          2*((s.val*(t.val+2-s.val):ℕ):ℤ) + 12*((if s.val < t.val then 1 else 0 : ℕ):ℤ) := by
      unfold u
      decide +kernel
    exact fun s t a b c d => check ⟨s,by omega⟩ ⟨t,by omega⟩ a b c d

lemma support_sum (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (C : Finset (Fin 25)) (w : Fin 25 → ℤ)
    (ok : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y → 0 ≤ w x + w y) :
    0 ≤ ∑ x ∈ C, ((G.neighborFinset x ∩ C).card:ℤ)*w x := by
  let F (x y) : ℤ := if G.Adj x y then w x else 0
  have rev : (∑ x ∈ C, ∑ y ∈ C, F x y) = ∑ x ∈ C, ∑ y ∈ C, F y x := sum_comm
  have pos : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, (F x y + F y x) := by
    refine sum_nonneg fun x hx => sum_nonneg fun y hy => ?_
    by_cases h : G.Adj x y
    · simpa only [F,if_pos h,if_pos h.symm] using ok x hx y hy h
    · simp [F,h,show ¬ G.Adj y x from fun e => h e.symm]
  have eq (x) : (∑ y ∈ C, F x y) = ((G.neighborFinset x ∩ C).card:ℤ)*w x := by
    have same : C.filter (fun y => G.Adj x y) = G.neighborFinset x ∩ C := by
      ext
      simp only [mem_filter,mem_inter,mem_neighborFinset,and_comm]
    unfold F
    rw [← sum_filter,same,sum_const,nsmul_eq_mul]
  simp only [sum_add_distrib] at pos
  rw [← rev] at pos
  simp_rw [eq] at pos
  omega

lemma shift_independent (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (U T : Finset (Fin 25)) (uh : U ⊆ H) (dis : Disjoint H T)
    (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    (∑ a ∈ H, G.degree a) + 26 +
      (∑ x ∈ T, (G.degree x + 2*(G.neighborFinset x ∩ U).card -
        2*(G.neighborFinset x ∩ H).card)) ≤ G.edgeFinset.card + ∑ a ∈ U, G.degree a := by
  let cost (x) := 2*(G.neighborFinset x ∩ H).card
  let claim (x) := G.degree x + 2*(G.neighborFinset x ∩ U).card
  let W := T.filter fun x => cost x ≤ claim x
  have wt : W ⊆ T := filter_subset _ _
  have wi : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := fun x hx y hy => ti x (wt hx) y (wt hy)
  have pay := move_bound G H hi bad U W uh (dis.mono_right wt)
  rw [sum_add_distrib (f := fun x => 2*(G.neighborFinset x ∩ H).card),
    inside_zero G W wi,add_zero] at pay
  have eq : (∑ x ∈ T, (claim x - cost x)) + (∑ x ∈ W, cost x) = ∑ x ∈ W, claim x := by
    unfold W
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> omega
  change (∑ a ∈ H, G.degree a) + 26 + (∑ x ∈ T, (claim x - cost x)) ≤ _
  change (∑ a ∈ H, G.degree a) + 26 + (∑ x ∈ W, claim x) ≤
    G.edgeFinset.card + (∑ a ∈ U, G.degree a) + ∑ x ∈ W, cost x at pay
  omega

lemma shift_totals (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (tf : G.CliqueFree 3) (size : H.card = 8) (nine : ∀ a ∈ H, G.degree a = 9)
    (wt : (∑ a ∈ H, G.degree a) = 72)
    (s t : Fin 25 → ℕ) (sc : ∀ x, s x = (G.neighborFinset x ∩ H).card)
    (st : ∀ x, G.degree x = s x+t x) :
    (∑ x ∈ Hᶜ, s x*(t x+2-s x)) + 8*98 ≤ 8*(G.edgeFinset.card+9) := by
  let f (x) := t x+2-s x
  have h (a) (ha : a ∈ H) : (∑ x ∈ G.neighborFinset a, f x) + 98 ≤ G.edgeFinset.card+9 := by
    have d : Disjoint H (G.neighborFinset a) :=
      disjoint_left.mpr fun x hx hy => hi a ha x hx ((G.mem_neighborFinset a x).mp hy)
    have z := shift_independent G H hi bad {a} (G.neighborFinset a) (singleton_subset_iff.mpr ha)
      d (independent_neighbors G tf a)
    rw [wt,sum_singleton,nine a ha] at z
    have eq (x) (hx : x ∈ G.neighborFinset a) :
        G.degree x + 2*(G.neighborFinset x ∩ {a}).card - 2*(G.neighborFinset x ∩ H).card = f x := by
      have ax := (G.mem_neighborFinset x a).mpr ((G.mem_neighborFinset a x).mp hx).symm
      rw [inter_eq_right.mpr (singleton_subset_iff.mpr ax),card_singleton,st,← sc]
      unfold f
      omega
    rw [sum_congr rfl eq] at z
    rw [add_comm _ 98]
    exact z
  have z := sum_le_sum h
  have eq : (∑ a ∈ H, ∑ x ∈ G.neighborFinset a, f x) = ∑ x ∈ Hᶜ, s x*f x := by
    have left (a) (ha : a ∈ H) : (∑ x ∈ G.neighborFinset a, f x) =
        ∑ x ∈ Hᶜ, if a ∈ G.neighborFinset x then f x else 0 := by
      have same : Hᶜ.filter (fun x => a ∈ G.neighborFinset x) = G.neighborFinset a := by
        ext x
        rw [mem_filter,mem_neighborFinset,mem_neighborFinset]
        exact ⟨fun h => h.2.symm,fun h => ⟨mem_compl.mpr (fun k => hi a ha x k h),h.symm⟩⟩
      rw [← sum_filter,same]
    rw [sum_congr rfl left,sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,smul_eq_mul,sc]
  rw [sum_add_distrib,eq,sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at z
  exact z

lemma light_rows (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (tf : G.CliqueFree 3) (top : G.edgeFinset.card ≤ 99)
    (wt : (∑ a ∈ H, G.degree a) = 72)
    (s t : Fin 25 → ℕ) (sc : ∀ x, s x = (G.neighborFinset x ∩ H).card)
    (st : ∀ x, G.degree x = s x+t x) :
    (∀ x ∈ Hᶜ, t x ≤ s x+1) ∧ (∑ x ∈ Hᶜ, if s x < t x then 1 else 0 : ℕ) ≤ 2 := by
  have move (T : Finset (Fin 25)) (tc : T ⊆ Hᶜ)
      (ti : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
      (∑ x ∈ T, (t x-s x)) ≤ 1 := by
    have d : Disjoint H T := disjoint_left.mpr fun x hx ht => mem_compl.mp (tc ht) hx
    have z := shift_independent G H hi bad ∅ T (empty_subset _) d ti
    have eq (x) (_ : x ∈ T) :
        G.degree x + 2*(G.neighborFinset x ∩ (∅ : Finset (Fin 25))).card -
          2*(G.neighborFinset x ∩ H).card = t x-s x := by
      rw [st,← sc,inter_empty,card_empty]
      omega
    rw [wt,sum_congr rfl eq,sum_empty] at z
    omega
  constructor
  · intro x hx
    have a := move {x} (singleton_subset_iff.mpr hx) (by simp)
    rw [sum_singleton] at a
    omega
  let T := Hᶜ.filter fun x => s x < t x
  have clique (x) (hx : x ∈ T) (y) (hy : y ∈ T) (ne : x ≠ y) : G.Adj x y := by
    by_contra miss
    obtain ⟨xc,px⟩ := mem_filter.mp hx
    obtain ⟨yc,py⟩ := mem_filter.mp hy
    have a := move {x,y} (insert_subset_iff.mpr ⟨xc,singleton_subset_iff.mpr yc⟩) (by
      simp only [mem_insert,mem_singleton]
      rintro u (rfl | rfl) v (rfl | rfl)
      · simp
      · exact miss
      · exact fun h => miss h.symm
      · simp)
    rw [sum_pair ne] at a
    omega
  rw [← card_filter]
  change T.card ≤ 2
  rcases eq_empty_or_nonempty T with e | ⟨x,hx⟩
  · rw [e]; decide
  have small : (T.erase x).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y hy z hz
    obtain ⟨yx,yt⟩ := mem_erase.mp hy
    obtain ⟨zx,zt⟩ := mem_erase.mp hz
    by_contra ne
    exact tf {x,y,z} (is3Clique_triple_iff.mpr
      ⟨clique x hx y yt yx.symm,clique x hx z zt zx.symm,clique y yt z zt ne⟩)
  rw [card_erase_of_mem hx] at small
  omega

lemma support_totals (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (wt : (∑ a ∈ H, G.degree a) = 72)
    (s t : Fin 25 → ℕ) (sc : ∀ x, s x = (G.neighborFinset x ∩ H).card)
    (st : ∀ x, G.degree x = s x+t x) :
    (∑ x ∈ Hᶜ, s x) = 72 ∧ (∑ x ∈ Hᶜ, t x) + 144 = 2*G.edgeFinset.card := by
  have eq : (∑ x ∈ Hᶜ, s x) = 72 := by
    simp_rw [sc]
    rw [sum_flip,← wt]
    refine sum_congr rfl fun a ha => ?_
    rw [inter_eq_left.mpr (all_outside G H hi a ha),card_neighborFinset_eq_degree]
  have total := sum_add_sum_compl H (fun x => G.degree x)
  rw [sum_degrees_eq_twice_card_edges,wt,sum_congr rfl (fun x _ => st x),sum_add_distrib,eq] at total
  exact ⟨eq,by omega⟩

lemma positive_degree (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (size : H.card = 8) (wt : (∑ a ∈ H, G.degree a) = 72)
    (lim : ∀ x, G.degree x = 8 → (∑ a ∈ G.neighborFinset x, G.degree a) < 72)
    (x) (hx : x ∈ Hᶜ) : 1 ≤ (G.neighborFinset x ∩ Hᶜ).card := by
  by_contra! h
  have sub : G.neighborFinset x ⊆ H := by
    intro z hz
    by_contra miss
    have := card_pos.mpr (show (G.neighborFinset x ∩ Hᶜ).Nonempty from
      ⟨z,mem_inter.mpr ⟨hz,mem_compl.mpr miss⟩⟩)
    omega
  have eq : G.neighborFinset x = H := by
    refine Subset.antisymm sub ?_
    intro y hy
    rw [mem_neighborFinset]
    by_contra miss
    obtain ⟨z,hz,zy⟩ := sat x y (fun e => mem_compl.mp hx (e ▸ hy)) miss
    exact hi y hy z (sub ((G.mem_neighborFinset x z).mpr hz)) zy
  have z := lim x (by rw [← card_neighborFinset_eq_degree,eq,size])
  rw [eq,wt] at z
  omega

lemma sum_potential (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (tf : G.CliqueFree 3) (size : H.card = 8)
    (s t : Fin 25 → ℕ) (sc : ∀ x, s x = (G.neighborFinset x ∩ H).card)
    (tc : ∀ x, t x = (G.neighborFinset x ∩ Hᶜ).card)
    (row : ∀ x ∈ Hᶜ, 1 ≤ t x ∧ 3 ≤ s x+t x ∧ s x+t x ≤ 8 ∧ t x ≤ s x+1) :
    15*(∑ x ∈ Hᶜ, s x) + 10*(∑ x ∈ Hᶜ, t x) ≤ 17*84 +
      2*(∑ x ∈ Hᶜ, s x*(t x+2-s x)) + 12*(∑ x ∈ Hᶜ, if s x < t x then 1 else 0) := by
  obtain ⟨u,edge,single⟩ := support_potential
  have nonneg : 0 ≤ ∑ x ∈ Hᶜ, (t x:ℤ)*u (s x) := by
    simp_rw [tc]
    refine support_sum G Hᶜ (fun x => u (s x)) ?_
    intro x _ y _ adj
    apply edge
    have dj : Disjoint (G.neighborFinset x ∩ H) (G.neighborFinset y ∩ H) := by
      refine disjoint_left.mpr fun z zx zy => ?_
      exact independent_neighbors G tf x y ((G.mem_neighborFinset x y).mpr adj)
        z (mem_inter.mp zx).1 ((G.mem_neighborFinset y z).mp (mem_inter.mp zy).1)
    have h := card_le_card (union_subset (show G.neighborFinset x ∩ H ⊆ H from inter_subset_right)
      (show G.neighborFinset y ∩ H ⊆ H from inter_subset_right))
    rw [card_union_of_disjoint dj,size] at h
    rw [sc,sc]
    exact h
  have one (x) (hx : x ∈ Hᶜ) := single (s x) (t x) (row x hx).1
    (row x hx).2.1 (row x hx).2.2.1 (row x hx).2.2.2
  have z := sum_le_sum one
  have sz : Hᶜ.card = 17 := by rw [Finset.card_compl,Fintype.card_fin,size]
  simp only [sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul,sz] at z
  omega

lemma forbid_eight (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (H : Finset (Fin 25)) (hi : ∀ x ∈ H, ∀ y ∈ H, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25),
      (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ G.edgeFinset.card)
    (tf : G.CliqueFree 3)
    (sat : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (top : G.edgeFinset.card ≤ 99)
    (deg : ∀ x ∈ Hᶜ, 3 ≤ G.degree x ∧ G.degree x ≤ 8)
    (lim : ∀ x, G.degree x = 8 → (∑ a ∈ G.neighborFinset x, G.degree a) < 72)
    (nine : ∀ a ∈ H, G.degree a = 9)
    (size : H.card = 8) : False := by
  let s (x) := (G.neighborFinset x ∩ H).card
  let t (x) := (G.neighborFinset x ∩ Hᶜ).card
  have st (x) : G.degree x = s x+t x := by
    have eq := card_sdiff_add_card_inter (G.neighborFinset x) H
    rw [card_neighborFinset_eq_degree,sdiff_eq_inter_compl,add_comm] at eq
    exact eq.symm
  have wt : (∑ a ∈ H, G.degree a) = 72 := by
    rw [sum_congr rfl nine,sum_const,smul_eq_mul,size]
  have pay := shift_totals G H hi bad tf size nine wt s t (fun _ => rfl) st
  obtain ⟨step,clique⟩ := light_rows G H hi bad tf top wt s t (fun _ => rfl) st
  obtain ⟨hs,ht⟩ := support_totals G H hi wt s t (fun _ => rfl) st
  have check := sum_potential G H tf size s t (fun _ => rfl) (fun _ => rfl)
    (fun x hx => ⟨positive_degree G H hi sat size wt lim x hx,by rw [← st]; exact (deg x hx).1,
      by rw [← st]; exact (deg x hx).2,step x hx⟩)
  have enough := independent_cap G bad H hi
  rw [wt] at enough
  omega

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1.H4 := by
  intro weights small middle seven G _ tf sat lo top deg alpha bad _pinned sep count
    u _v _adj du _dv deficit
  have limits := weights G tf sat lo top deg bad sep
  let H := univ.filter fun z => G.degree z = 9
  have nine (a) (ha : a ∈ H) : G.degree a = 9 := (mem_filter.mp ha).2
  have nonempty : H.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,du⟩⟩
  have positive := card_pos.mpr nonempty
  have independent (x) (hx : x ∈ H) (y) (hy : y ∈ H) (e : G.Adj x y) : False := by
    have := sep x y e (nine x hx)
    have := nine y hy
    omega
  have other (x) (hx : x ∈ Hᶜ) : 3 ≤ G.degree x ∧ G.degree x ≤ 8 := by
    have ne : G.degree x ≠ 9 := fun h => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := deg x
    omega
  have bound : H.card ≤ 7 := by
    change 9*H.card+26 ≤ G.edgeFinset.card at count
    by_contra! h
    apply forbid_eight G H independent bad tf sat top other _ nine (by omega)
    intro x dx
    have := (limits x).2 dx
    omega
  by_cases full : H.card = 7
  · exact seven G tf sat lo top deg alpha bad sep limits full
  obtain ⟨v,hv,best⟩ := exists_max_image H (fun x => ∑ y ∈ G.neighborFinset x, G.degree y) nonempty
  have exact_loss := deficit v (nine v hv)
  by_cases few : H.card ≤ 3
  · exact small G tf sat lo top deg alpha bad sep limits positive few v hv best exact_loss
  · exact middle G tf sat lo top deg alpha bad sep limits (show 4 ≤ H.card by omega)
      (show H.card ≤ 6 by omega) v hv best exact_loss

end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H1_R1_H4_R1
