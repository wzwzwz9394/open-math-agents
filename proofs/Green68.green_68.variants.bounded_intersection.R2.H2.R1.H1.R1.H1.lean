import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H1_R1

/-! Proof of `Green68.green_68.variants.bounded_intersection.R2.H2.R1.H1.R1.H1`:
finite simultaneous sampling via Bernoulli(q) weights on `A.powerset`, exponential Markov
(Chernoff) bounds for lower tail on `B i`, 3-coloring of injective functional digraphs to
decompose coincidences into 3 independent matchings, and union bound.
Credit: @Matrikzin -/

namespace Green68R2H1

open Real Finset
open scoped Classical

private lemma exists_three_coloring {α : Type*} (S : Finset α) (f : α → α)
    (hf : Function.Injective f) :
    ∃ col : α → Fin 3, ∀ x ∈ S, f x ∈ S → f x ≠ x → col x ≠ col (f x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert v S hv ih =>
    obtain ⟨col, hcol⟩ := ih
    let bad : Finset (Fin 3) :=
      {col (f v)} ∪ (S.filter (fun u => f u = v)).image col
    have hfilt_card : (S.filter (fun u => f u = v)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      exact hf ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hbad_card : bad.card ≤ 2 := by
      calc bad.card
          ≤ ({col (f v)} : Finset (Fin 3)).card +
              ((S.filter (fun u => f u = v)).image col).card := Finset.card_union_le _ _
        _ ≤ 1 + (S.filter (fun u => f u = v)).card := by
            simpa using Nat.add_le_add_left Finset.card_image_le 1
        _ ≤ 2 := by omega
    have hlt : bad.card < (Finset.univ : Finset (Fin 3)).card := by
      have : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
      omega
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update col v c, fun x hx hfx hne => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · rcases Finset.mem_insert.mp hfx with hfv | hfvS
      · exact absurd hfv hne
      · have hne_v : f x ≠ x := hne
        rw [Function.update_self, Function.update_of_ne hne_v]
        intro heq
        exact hc (Finset.mem_union_left _ (Finset.mem_singleton.mpr heq))
    · have hxv : x ≠ v := fun h => hv (h ▸ hxS)
      rcases Finset.mem_insert.mp hfx with hfv | hfvS
      · rw [Function.update_of_ne hxv, hfv, Function.update_self]
        intro heq
        exact hc (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨hxS, hfv⟩, heq⟩))
      · have hfxv : f x ≠ v := fun h => hv (h ▸ hfvS)
        rw [Function.update_of_ne hxv, Function.update_of_ne hfxv]
        exact hcol x hxS hfvS hne

private noncomputable def weight {α : Type*} [DecidableEq α] (A : Finset α) (q : ℝ)
    (U : Finset α) : ℝ :=
  q ^ U.card * (1 - q) ^ (A \ U).card

private lemma sum_union_le_of_nonneg {β : Type*} [DecidableEq β] {s t : Finset β}
    {g : β → ℝ} (hnn : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s ∪ t, g x ≤ (∑ x ∈ s, g x) + ∑ x ∈ t, g x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
  have h0 : 0 ≤ ∑ x ∈ s ∩ t, g x := Finset.sum_nonneg fun x _ => hnn x
  linarith

private lemma sum_biUnion_le_of_nonneg {ι β : Type*} [DecidableEq β] {s : Finset ι}
    {t : ι → Finset β} {g : β → ℝ} (hnn : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion t, g x ≤ ∑ i ∈ s, ∑ x ∈ t i, g x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (sum_union_le_of_nonneg hnn).trans (add_le_add le_rfl ih)

private lemma weight_nonneg {α : Type*} [DecidableEq α] (A : Finset α) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (U : Finset α) : 0 ≤ weight A q U := by
  unfold weight
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

private lemma sum_powerset_insert_split {α : Type*} [DecidableEq α] {a : α} {A : Finset α}
    (ha : a ∉ A) (g : Finset α → ℝ) :
    ∑ U ∈ (insert a A).powerset, g U =
      (∑ U ∈ A.powerset, g U) + ∑ U ∈ A.powerset, g (insert a U) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    intro U hU V hV hUV
    have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
    have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
    have := congrArg (fun S => S.erase a) hUV
    simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
  · rw [Finset.disjoint_left]
    intro U hU hUimg
    rcases Finset.mem_image.mp hUimg with ⟨V, _, rfl⟩
    exact ha (Finset.mem_powerset.mp hU (Finset.mem_insert_self a V))

private lemma weight_insert_notMem {α : Type*} [DecidableEq α] {a : α} {A U : Finset α}
    (ha : a ∉ A) (hUA : U ⊆ A) (q : ℝ) :
    weight (insert a A) q U = (1 - q) * weight A q U := by
  have haU : a ∉ U := fun h => ha (hUA h)
  have hsdiff : insert a A \ U = insert a (A \ U) := by
    ext x; simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | hxA, hxU⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxA, hxU⟩
    · rintro (rfl | ⟨hxA, hxU⟩)
      · exact ⟨Or.inl rfl, haU⟩
      · exact ⟨Or.inr hxA, hxU⟩
  have haS : a ∉ A \ U := fun h => ha (mem_sdiff.mp h).1
  unfold weight
  rw [hsdiff, Finset.card_insert_of_notMem haS, pow_succ]
  ring

private lemma weight_insert_mem {α : Type*} [DecidableEq α] {a : α} {A U : Finset α}
    (ha : a ∉ A) (hUA : U ⊆ A) (q : ℝ) :
    weight (insert a A) q (insert a U) = q * weight A q U := by
  have haU : a ∉ U := fun h => ha (hUA h)
  have hsdiff : insert a A \ insert a U = A \ U := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨rfl | hxA, hnot⟩
      · exact absurd (Or.inl rfl) hnot
      · exact ⟨hxA, fun h => hnot (Or.inr h)⟩
    · rintro ⟨hxA, hxU⟩
      exact ⟨Or.inr hxA, fun h => h.elim (fun heq => ha (heq ▸ hxA)) hxU⟩
  unfold weight
  rw [hsdiff, Finset.card_insert_of_notMem haU, pow_succ]
  ring

private lemma sum_powerset_weight {α : Type*} [DecidableEq α] (A : Finset α) (q : ℝ) :
    ∑ U ∈ A.powerset, weight A q U = 1 := by
  induction A using Finset.induction_on with
  | empty => simp [weight]
  | insert a A ha ih =>
    rw [sum_powerset_insert_split ha]
    have h1 : ∑ U ∈ A.powerset, weight (insert a A) q U = (1 - q) * ∑ U ∈ A.powerset, weight A q U := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun U hU => weight_insert_notMem ha (Finset.mem_powerset.mp hU) q
    have h2 : ∑ U ∈ A.powerset, weight (insert a A) q (insert a U) = q * ∑ U ∈ A.powerset, weight A q U := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun U hU => weight_insert_mem ha (Finset.mem_powerset.mp hU) q
    rw [h1, h2, ih]
    ring

private lemma sum_powerset_exp_card {α : Type*} [DecidableEq α] (A B : Finset α) (q t : ℝ) :
    ∑ U ∈ A.powerset, weight A q U * exp (t * ((U ∩ B).card : ℝ)) =
      (1 - q + q * exp t) ^ (A ∩ B).card := by
  induction A using Finset.induction_on with
  | empty => simp [weight]
  | insert a A ha ih =>
    rw [sum_powerset_insert_split ha]
    have h1 : ∑ U ∈ A.powerset, weight (insert a A) q U * exp (t * ((U ∩ B).card : ℝ)) =
        (1 - q) * ∑ U ∈ A.powerset, weight A q U * exp (t * ((U ∩ B).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [weight_insert_notMem ha (Finset.mem_powerset.mp hU) q]; ring
    by_cases haB : a ∈ B
    · have h2 : ∑ U ∈ A.powerset, weight (insert a A) q (insert a U) *
            exp (t * (((insert a U) ∩ B).card : ℝ)) =
          q * exp t * ∑ U ∈ A.powerset, weight A q U * exp (t * ((U ∩ B).card : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        have hinter : insert a U ∩ B = insert a (U ∩ B) := by
          ext x; simp only [mem_inter, mem_insert]; constructor
          · rintro ⟨rfl | hxU, hxB⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxU, hxB⟩
          · rintro (rfl | ⟨hxU, hxB⟩)
            · exact ⟨Or.inl rfl, haB⟩
            · exact ⟨Or.inr hxU, hxB⟩
        have haUB : a ∉ U ∩ B := fun h => haU (mem_inter.mp h).1
        rw [weight_insert_mem ha (Finset.mem_powerset.mp hU) q, hinter,
          Finset.card_insert_of_notMem haUB, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
          Real.exp_add]
        ring
      have hAB : insert a A ∩ B = insert a (A ∩ B) := by
        ext x; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | hxA, hxB⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxA, hxB⟩
        · rintro (rfl | ⟨hxA, hxB⟩)
          · exact ⟨Or.inl rfl, haB⟩
          · exact ⟨Or.inr hxA, hxB⟩
      have haAB : a ∉ A ∩ B := fun h => ha (mem_inter.mp h).1
      rw [h1, h2, ih, hAB, Finset.card_insert_of_notMem haAB, pow_succ]
      ring
    · have h2 : ∑ U ∈ A.powerset, weight (insert a A) q (insert a U) *
            exp (t * (((insert a U) ∩ B).card : ℝ)) =
          q * ∑ U ∈ A.powerset, weight A q U * exp (t * ((U ∩ B).card : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have hinter : insert a U ∩ B = U ∩ B := by
          ext x; simp only [mem_inter, mem_insert]; constructor
          · rintro ⟨rfl | hxU, hxB⟩
            · exact absurd hxB haB
            · exact ⟨hxU, hxB⟩
          · rintro ⟨hxU, hxB⟩
            exact ⟨Or.inr hxU, hxB⟩
        rw [weight_insert_mem ha (Finset.mem_powerset.mp hU) q, hinter]; ring
      have hAB : insert a A ∩ B = A ∩ B := by
        ext x; simp only [mem_inter, mem_insert]; constructor
        · rintro ⟨rfl | hxA, hxB⟩
          · exact absurd hxB haB
          · exact ⟨hxA, hxB⟩
        · rintro ⟨hxA, hxB⟩
          exact ⟨Or.inr hxA, hxB⟩
      rw [h1, h2, ih, hAB]
      ring

private lemma sum_powerset_exp_matching {α : Type*} [DecidableEq α] (A M : Finset α) (f : α → α)
    (hMA : ∀ x ∈ M, x ∈ A ∧ f x ∈ A ∧ f x ≠ x)
    (hdisj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → f x ≠ f y ∧ f x ≠ y)
    (q t : ℝ) :
    ∑ U ∈ A.powerset, weight A q U *
        exp (t * ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)) =
      (1 - q ^ 2 + q ^ 2 * exp t) ^ M.card := by
  induction M using Finset.induction_on generalizing A with
  | empty =>
    simp [sum_powerset_weight]
  | insert x M hx ih =>
    have hxA : x ∈ A := (hMA x (Finset.mem_insert_self x M)).1
    have hfxA : f x ∈ A := (hMA x (Finset.mem_insert_self x M)).2.1
    have hfxne : f x ≠ x := (hMA x (Finset.mem_insert_self x M)).2.2
    let A' := (A.erase x).erase (f x)
    have hfx_notA' : f x ∉ A' := Finset.notMem_erase _ _
    have hx_notA1 : x ∉ A.erase x := Finset.notMem_erase _ _
    have hx_notA' : x ∉ A' := fun h => hx_notA1 (Finset.mem_of_mem_erase h)
    have hA_eq : A = insert x (insert (f x) A') := by
      ext z
      simp only [A', mem_insert, mem_erase]
      constructor
      · intro hz
        by_cases hzx : z = x
        · exact Or.inl hzx
        · by_cases hzfx : z = f x
          · exact Or.inr (Or.inl hzfx)
          · exact Or.inr (Or.inr ⟨hzfx, hzx, hz⟩)
      · rintro (rfl | rfl | ⟨_, _, hz⟩)
        · exact hxA
        · exact hfxA
        · exact hz
    have hMA' : ∀ y ∈ M, y ∈ A' ∧ f y ∈ A' ∧ f y ≠ y := by
      intro y hy
      have hyM : y ∈ insert x M := Finset.mem_insert_of_mem hy
      have hxy : x ≠ y := fun h => hx (h ▸ hy)
      have h1 := hMA y hyM
      have h2 := hdisj x (Finset.mem_insert_self x M) y hyM hxy
      have h3 := hdisj y hyM x (Finset.mem_insert_self x M) hxy.symm
      refine ⟨?_, ?_, h1.2.2⟩
      · exact Finset.mem_erase.mpr ⟨h2.2.symm, Finset.mem_erase.mpr ⟨hxy.symm, h1.1⟩⟩
      · exact Finset.mem_erase.mpr ⟨h2.1.symm, Finset.mem_erase.mpr ⟨h3.2, h1.2.1⟩⟩
    have hdisj' : ∀ y ∈ M, ∀ z ∈ M, y ≠ z → f y ≠ f z ∧ f y ≠ z :=
      fun y hy z hz => hdisj y (Finset.mem_insert_of_mem hy) z (Finset.mem_insert_of_mem hz)
    have hstep : ∀ U ∈ A'.powerset,
        (M.filter (fun y => y ∈ insert x U ∧ f y ∈ insert x U)) = M.filter (fun y => y ∈ U ∧ f y ∈ U) ∧
        (M.filter (fun y => y ∈ insert (f x) U ∧ f y ∈ insert (f x) U)) = M.filter (fun y => y ∈ U ∧ f y ∈ U) ∧
        (M.filter (fun y => y ∈ insert x (insert (f x) U) ∧ f y ∈ insert x (insert (f x) U))) =
          M.filter (fun y => y ∈ U ∧ f y ∈ U) := by
      intro U _
      refine ⟨?_, ?_, ?_⟩
      · ext y; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hy, hyx | hyU, hfy⟩
          · exact absurd (hyx ▸ (hMA' y hy).1) hx_notA'
          · rcases hfy with hfyx | hfyU
            · exact absurd (hfyx ▸ (hMA' y hy).2.1) hx_notA'
            · exact ⟨hy, hyU, hfyU⟩
        · rintro ⟨hy, hyU, hfyU⟩; exact ⟨hy, Or.inr hyU, Or.inr hfyU⟩
      · ext y; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hy, hyfx | hyU, hfy⟩
          · exact absurd (hyfx ▸ (hMA' y hy).1) hfx_notA'
          · rcases hfy with hfyfx | hfyU
            · exact absurd (hfyfx ▸ (hMA' y hy).2.1) hfx_notA'
            · exact ⟨hy, hyU, hfyU⟩
        · rintro ⟨hy, hyU, hfyU⟩; exact ⟨hy, Or.inr hyU, Or.inr hfyU⟩
      · ext y; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨hy, hyx | hyfx | hyU, hfy⟩
          · exact absurd (hyx ▸ (hMA' y hy).1) hx_notA'
          · exact absurd (hyfx ▸ (hMA' y hy).1) hfx_notA'
          · rcases hfy with hfyx | hfyfx | hfyU
            · exact absurd (hfyx ▸ (hMA' y hy).2.1) hx_notA'
            · exact absurd (hfyfx ▸ (hMA' y hy).2.1) hfx_notA'
            · exact ⟨hy, hyU, hfyU⟩
        · rintro ⟨hy, hyU, hfyU⟩; exact ⟨hy, Or.inr (Or.inr hyU), Or.inr (Or.inr hfyU)⟩
    have hx_not_ins : x ∉ insert (f x) A' := by
      simp [hfxne.symm, hx_notA']
    rw [hA_eq, sum_powerset_insert_split hx_not_ins, sum_powerset_insert_split hfx_notA',
      sum_powerset_insert_split hfx_notA']
    have h00 : ∑ U ∈ A'.powerset, weight (insert x (insert (f x) A')) q U *
        exp (t * (((insert x M).filter (fun y => y ∈ U ∧ f y ∈ U)).card : ℝ)) =
        (1 - q) * (1 - q) * ∑ U ∈ A'.powerset, weight A' q U *
          exp (t * ((M.filter (fun y => y ∈ U ∧ f y ∈ U)).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hUA' : U ⊆ A' := Finset.mem_powerset.mp hU
      have hUins : U ⊆ insert (f x) A' := hUA'.trans (Finset.subset_insert _ _)
      have hxU : x ∉ U := fun h => hx_notA' (hUA' h)
      have hfilt : (insert x M).filter (fun y => y ∈ U ∧ f y ∈ U) = M.filter (fun y => y ∈ U ∧ f y ∈ U) := by
        rw [Finset.filter_insert, if_neg (fun h => hxU h.1)]
      rw [weight_insert_notMem hx_not_ins hUins q, weight_insert_notMem hfx_notA' hUA' q, hfilt]; ring
    have h01 : ∑ U ∈ A'.powerset, weight (insert x (insert (f x) A')) q (insert (f x) U) *
        exp (t * (((insert x M).filter (fun y => y ∈ insert (f x) U ∧ f y ∈ insert (f x) U)).card : ℝ)) =
        (1 - q) * q * ∑ U ∈ A'.powerset, weight A' q U *
          exp (t * ((M.filter (fun y => y ∈ U ∧ f y ∈ U)).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hUA' : U ⊆ A' := Finset.mem_powerset.mp hU
      have hUins : insert (f x) U ⊆ insert (f x) A' := Finset.insert_subset_insert _ hUA'
      have hxU : x ∉ insert (f x) U := fun h => hx_not_ins (hUins h)
      have hfilt : (insert x M).filter (fun y => y ∈ insert (f x) U ∧ f y ∈ insert (f x) U) =
          M.filter (fun y => y ∈ U ∧ f y ∈ U) := by
        rw [Finset.filter_insert, if_neg (fun h => hxU h.1), (hstep U hU).2.1]
      rw [weight_insert_notMem hx_not_ins hUins q, weight_insert_mem hfx_notA' hUA' q, hfilt]; ring
    have h10 : ∑ U ∈ A'.powerset, weight (insert x (insert (f x) A')) q (insert x U) *
        exp (t * (((insert x M).filter (fun y => y ∈ insert x U ∧ f y ∈ insert x U)).card : ℝ)) =
        q * (1 - q) * ∑ U ∈ A'.powerset, weight A' q U *
          exp (t * ((M.filter (fun y => y ∈ U ∧ f y ∈ U)).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hUA' : U ⊆ A' := Finset.mem_powerset.mp hU
      have hUins : U ⊆ insert (f x) A' := hUA'.trans (Finset.subset_insert _ _)
      have hfxU : f x ∉ insert x U := by
        intro h
        rcases Finset.mem_insert.mp h with heq | hU'
        · exact hfxne heq
        · exact hfx_notA' (hUA' hU')
      have hfilt : (insert x M).filter (fun y => y ∈ insert x U ∧ f y ∈ insert x U) =
          M.filter (fun y => y ∈ U ∧ f y ∈ U) := by
        rw [Finset.filter_insert, if_neg (fun h => hfxU h.2), (hstep U hU).1]
      rw [weight_insert_mem hx_not_ins hUins q, weight_insert_notMem hfx_notA' hUA' q, hfilt]; ring
    have h11 : ∑ U ∈ A'.powerset, weight (insert x (insert (f x) A')) q (insert x (insert (f x) U)) *
        exp (t * (((insert x M).filter (fun y => y ∈ insert x (insert (f x) U) ∧
          f y ∈ insert x (insert (f x) U))).card : ℝ)) =
        q * q * exp t * ∑ U ∈ A'.powerset, weight A' q U *
          exp (t * ((M.filter (fun y => y ∈ U ∧ f y ∈ U)).card : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have hUA' : U ⊆ A' := Finset.mem_powerset.mp hU
      have hUins : insert (f x) U ⊆ insert (f x) A' := Finset.insert_subset_insert _ hUA'
      have hcond : x ∈ insert x (insert (f x) U) ∧ f x ∈ insert x (insert (f x) U) :=
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have hfilt : (insert x M).filter (fun y => y ∈ insert x (insert (f x) U) ∧
            f y ∈ insert x (insert (f x) U)) =
          insert x (M.filter (fun y => y ∈ U ∧ f y ∈ U)) := by
        rw [Finset.filter_insert, if_pos hcond, (hstep U hU).2.2]
      have hxnot : x ∉ M.filter (fun y => y ∈ U ∧ f y ∈ U) := fun h => hx (Finset.mem_filter.mp h).1
      rw [weight_insert_mem hx_not_ins hUins q, weight_insert_mem hfx_notA' hUA' q, hfilt,
        Finset.card_insert_of_notMem hxnot, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
        Real.exp_add]
      ring
    rw [h00, h01, h10, h11, ih A' hMA' hdisj', Finset.card_insert_of_notMem hx, pow_succ]
    ring

private lemma prob_bad_B_le {α : Type*} [DecidableEq α] (A B : Finset α)
    (hBA : B ⊆ A) {m q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hmB : m ≤ B.card) :
    ∑ U ∈ A.powerset.filter (fun U => ((U ∩ B).card : ℝ) ≤ (B.card : ℝ) * (q / 4)),
        weight A q U ≤ exp (-(m * (q ^ 2 / 4))) := by
  have hAB : A ∩ B = B := Finset.inter_eq_right.mpr hBA
  have hmarkov : ∑ U ∈ A.powerset.filter (fun U => ((U ∩ B).card : ℝ) ≤ (B.card : ℝ) * (q / 4)),
        weight A q U ≤
      exp ((B.card : ℝ) * (q / 4)) *
        ∑ U ∈ A.powerset, weight A q U * exp ((-1 : ℝ) * ((U ∩ B).card : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ U ∈ A.powerset.filter (fun U => ((U ∩ B).card : ℝ) ≤ (B.card : ℝ) * (q / 4)),
            weight A q U
        ≤ ∑ U ∈ A.powerset.filter (fun U => ((U ∩ B).card : ℝ) ≤ (B.card : ℝ) * (q / 4)),
            exp ((B.card : ℝ) * (q / 4)) * (weight A q U * exp ((-1 : ℝ) * ((U ∩ B).card : ℝ))) := by
          refine Finset.sum_le_sum fun U hU => ?_
          have hle : ((U ∩ B).card : ℝ) ≤ (B.card : ℝ) * (q / 4) := (Finset.mem_filter.mp hU).2
          have hexp : 1 ≤ exp ((B.card : ℝ) * (q / 4) + (-1 : ℝ) * ((U ∩ B).card : ℝ)) :=
            Real.one_le_exp (by linarith)
          rw [Real.exp_add] at hexp
          have hw := weight_nonneg A hq0 hq1 U
          nlinarith
      _ ≤ ∑ U ∈ A.powerset,
            exp ((B.card : ℝ) * (q / 4)) * (weight A q U * exp ((-1 : ℝ) * ((U ∩ B).card : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro U _ _
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (weight_nonneg A hq0 hq1 U) (Real.exp_pos _).le)
  rw [sum_powerset_exp_card A B q (-1), hAB] at hmarkov
  have he2 : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have heinv : exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by linarith)
  have hbase_le : 1 - q + q * exp (-1 : ℝ) ≤ exp (-(q / 2)) := by
    have h1 : 1 - q + q * exp (-1 : ℝ) ≤ 1 - q / 2 := by nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (-(q / 2))])
  have hbase_nn : 0 ≤ 1 - q + q * exp (-1 : ℝ) := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  calc ∑ U ∈ A.powerset.filter (fun U => ((U ∩ B).card : ℝ) ≤ (B.card : ℝ) * (q / 4)),
          weight A q U
      ≤ exp ((B.card : ℝ) * (q / 4)) * (1 - q + q * exp (-1 : ℝ)) ^ B.card := hmarkov
    _ ≤ exp ((B.card : ℝ) * (q / 4)) * (exp (-(q / 2))) ^ B.card := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase_le B.card) (Real.exp_pos _).le
    _ = exp ((B.card : ℝ) * (q / 4) + (B.card : ℝ) * (-(q / 2))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ exp (-(m * (q ^ 2 / 4))) := by
        apply Real.exp_le_exp.mpr
        have hq2 : q ^ 2 ≤ q := by nlinarith
        have hBnn : (0 : ℝ) ≤ (B.card : ℝ) := Nat.cast_nonneg _
        nlinarith

private lemma prob_bad_matching_le {α : Type*} [DecidableEq α] (A M : Finset α) (f : α → α)
    (hMA : ∀ x ∈ M, x ∈ A ∧ f x ∈ A ∧ f x ≠ x)
    (hdisj : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → f x ≠ f y ∧ f x ≠ y)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (3 * q ^ 2) ≤
        ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)),
      weight A q U ≤ exp (-((A.card : ℝ) * (2 * q ^ 2))) := by
  have hM_half : 2 * M.card ≤ A.card := by
    have hdisj_img : Disjoint M (M.image f) := by
      rw [Finset.disjoint_left]
      intro y hy hyimg
      rcases Finset.mem_image.mp hyimg with ⟨x, hx, rfl⟩
      by_cases hxy : x = f x
      · exact (hMA x hx).2.2 hxy.symm
      · have hne : x ≠ f x := hxy
        exact (hdisj x hx (f x) hy hne).2 rfl
    have hsub : M ∪ M.image f ⊆ A := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzM | hzimg
      · exact (hMA z hzM).1
      · rcases Finset.mem_image.mp hzimg with ⟨x, hx, rfl⟩
        exact (hMA x hx).2.1
    have hcard_img : (M.image f).card = M.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      by_contra hne
      exact (hdisj x hx y hy hne).1 hxy
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_img, hcard_img] at hle
    omega
  have hmarkov : ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (3 * q ^ 2) ≤
          ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)),
        weight A q U ≤
      exp (-((A.card : ℝ) * (3 * q ^ 2))) *
        ∑ U ∈ A.powerset, weight A q U *
          exp ((1 : ℝ) * ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)) := by
    rw [Finset.mul_sum]
    calc ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (3 * q ^ 2) ≤
            ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)), weight A q U
        ≤ ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (3 * q ^ 2) ≤
            ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)),
            exp (-((A.card : ℝ) * (3 * q ^ 2))) *
              (weight A q U * exp ((1 : ℝ) * ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ))) := by
          refine Finset.sum_le_sum fun U hU => ?_
          have hge : (A.card : ℝ) * (3 * q ^ 2) ≤
              ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ) := (Finset.mem_filter.mp hU).2
          have hexp : 1 ≤ exp (-((A.card : ℝ) * (3 * q ^ 2)) +
              (1 : ℝ) * ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)) :=
            Real.one_le_exp (by linarith)
          rw [Real.exp_add] at hexp
          have hw := weight_nonneg A hq0 hq1 U
          nlinarith
      _ ≤ ∑ U ∈ A.powerset, exp (-((A.card : ℝ) * (3 * q ^ 2))) *
            (weight A q U * exp ((1 : ℝ) * ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro U _ _
          exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (weight_nonneg A hq0 hq1 U) (Real.exp_pos _).le)
  rw [sum_powerset_exp_matching A M f hMA hdisj q 1] at hmarkov
  have he3 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hbase_le : 1 - q ^ 2 + q ^ 2 * exp 1 ≤ exp (2 * q ^ 2) := by
    have h1 : 1 - q ^ 2 + q ^ 2 * exp 1 ≤ 1 + 2 * q ^ 2 := by nlinarith
    exact h1.trans (by linarith [Real.add_one_le_exp (2 * q ^ 2)])
  have hbase_nn : 0 ≤ 1 - q ^ 2 + q ^ 2 * exp 1 := by
    have : q ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ 1 - q ^ 2 := by linarith
    positivity
  calc ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (3 * q ^ 2) ≤
          ((M.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)), weight A q U
      ≤ exp (-((A.card : ℝ) * (3 * q ^ 2))) * (1 - q ^ 2 + q ^ 2 * exp 1) ^ M.card := hmarkov
    _ ≤ exp (-((A.card : ℝ) * (3 * q ^ 2))) * (exp (2 * q ^ 2)) ^ M.card := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hbase_nn hbase_le M.card) (Real.exp_pos _).le
    _ = exp (-((A.card : ℝ) * (3 * q ^ 2)) + (M.card : ℝ) * (2 * q ^ 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ exp (-((A.card : ℝ) * (2 * q ^ 2))) := by
        apply Real.exp_le_exp.mpr
        have hM_real : 2 * (M.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hM_half
        nlinarith [sq_nonneg q]

private lemma prob_bad_f_le {α : Type*} [DecidableEq α] (A : Finset α) (f : α → α)
    (hf : Function.Injective f) {m q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hmA : m ≤ A.card)
    (hhalf : exp (-(m * (q ^ 2 / 4))) < 1 / 2) :
    ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (9 * q ^ 2) ≤
        ((U.filter (fun x => f x ∈ U ∧ f x ≠ x)).card : ℝ)),
      weight A q U ≤ exp (-(m * (q ^ 2 / 4))) := by
  obtain ⟨col, hcol⟩ := exists_three_coloring A f hf
  let E := A.filter (fun x => f x ∈ A ∧ f x ≠ x)
  let M (r : Fin 3) := E.filter (fun x => col x = r)
  have hMA : ∀ r : Fin 3, ∀ x ∈ M r, x ∈ A ∧ f x ∈ A ∧ f x ≠ x := by
    intro r x hx
    have hxE := (Finset.mem_filter.mp hx).1
    exact ⟨(Finset.mem_filter.mp hxE).1, (Finset.mem_filter.mp hxE).2.1, (Finset.mem_filter.mp hxE).2.2⟩
  have hdisj : ∀ r : Fin 3, ∀ x ∈ M r, ∀ y ∈ M r, x ≠ y → f x ≠ f y ∧ f x ≠ y := by
    intro r x hx y hy hne
    refine ⟨fun h => hne (hf h), fun h => ?_⟩
    have hxcol : col x = r := (Finset.mem_filter.mp hx).2
    have hycol : col y = r := (Finset.mem_filter.mp hy).2
    have h1 := hMA r x hx
    exact hcol x h1.1 h1.2.1 h1.2.2 (by rw [hxcol, h, hycol])
  have hsub : A.powerset.filter (fun U => (A.card : ℝ) * (9 * q ^ 2) ≤
        ((U.filter (fun x => f x ∈ U ∧ f x ≠ x)).card : ℝ)) ⊆
      (Finset.univ : Finset (Fin 3)).biUnion (fun r =>
        A.powerset.filter (fun U => (A.card : ℝ) * (3 * q ^ 2) ≤
          ((M r |>.filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ))) := by
    intro U hU
    have hUA : U ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    have hge : (A.card : ℝ) * (9 * q ^ 2) ≤
        ((U.filter (fun x => f x ∈ U ∧ f x ≠ x)).card : ℝ) := (Finset.mem_filter.mp hU).2
    have hcov : U.filter (fun x => f x ∈ U ∧ f x ≠ x) ⊆
        (Finset.univ : Finset (Fin 3)).biUnion (fun r => (M r).filter (fun x => x ∈ U ∧ f x ∈ U)) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxU, hfxU, hne⟩
      refine Finset.mem_biUnion.mpr ⟨col x, Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, hxU, hfxU⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hUA hxU, hUA hfxU, hne⟩, rfl⟩
    have hsum_ge : (A.card : ℝ) * (9 * q ^ 2) ≤
        ∑ r : Fin 3, (((M r).filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ) := by
      have hcard_le : (U.filter (fun x => f x ∈ U ∧ f x ≠ x)).card ≤
          ∑ r : Fin 3, ((M r).filter (fun x => x ∈ U ∧ f x ∈ U)).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      exact hge.trans (by exact_mod_cast hcard_le)
    by_contra hnot
    have hlt_all : ∀ r : Fin 3, (((M r).filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ) <
        (A.card : ℝ) * (3 * q ^ 2) := by
      intro r
      by_contra hge_r
      push Not at hge_r
      exact hnot (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hU).1, hge_r⟩⟩)
    have hsum_lt : ∑ r : Fin 3, (((M r).filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ) <
        ∑ _r : Fin 3, (A.card : ℝ) * (3 * q ^ 2) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hlt_all r
    have h3 : (∑ _r : Fin 3, (A.card : ℝ) * (3 * q ^ 2)) = (A.card : ℝ) * (9 * q ^ 2) := by
      simp; ring
    linarith
  have hsum_le : ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (9 * q ^ 2) ≤
          ((U.filter (fun x => f x ∈ U ∧ f x ≠ x)).card : ℝ)), weight A q U ≤
      ∑ r : Fin 3, ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (3 * q ^ 2) ≤
          (((M r).filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ)), weight A q U := by
    calc _ ≤ ∑ U ∈ (Finset.univ : Finset (Fin 3)).biUnion (fun r =>
              A.powerset.filter (fun U => (A.card : ℝ) * (3 * q ^ 2) ≤
                (((M r).filter (fun x => x ∈ U ∧ f x ∈ U)).card : ℝ))), weight A q U :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun U _ _ => weight_nonneg A hq0 hq1 U
      _ ≤ _ := sum_biUnion_le_of_nonneg (weight_nonneg A hq0 hq1)
  have h3bound : ∑ U ∈ A.powerset.filter (fun U => (A.card : ℝ) * (9 * q ^ 2) ≤
        ((U.filter (fun x => f x ∈ U ∧ f x ≠ x)).card : ℝ)), weight A q U ≤
      3 * exp (-((A.card : ℝ) * (2 * q ^ 2))) := by
    calc _ ≤ ∑ _r : Fin 3, exp (-((A.card : ℝ) * (2 * q ^ 2))) :=
            hsum_le.trans (Finset.sum_le_sum fun r _ =>
              prob_bad_matching_le A (M r) f (hMA r) (hdisj r) hq0 hq1)
      _ = 3 * exp (-((A.card : ℝ) * (2 * q ^ 2))) := by simp
  have hexp_split : exp (-((A.card : ℝ) * (2 * q ^ 2))) ≤
      (exp (-(m * (q ^ 2 / 4)))) ^ 7 * exp (-(m * (q ^ 2 / 4))) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg q]
  have hpow7 : (exp (-(m * (q ^ 2 / 4)))) ^ 7 ≤ (1 / 2 : ℝ) ^ 7 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hhalf.le 7
  calc _ ≤ 3 * ((exp (-(m * (q ^ 2 / 4)))) ^ 7 * exp (-(m * (q ^ 2 / 4)))) :=
          h3bound.trans (mul_le_mul_of_nonneg_left hexp_split (by norm_num))
    _ ≤ 3 * ((1 / 2 : ℝ) ^ 7 * exp (-(m * (q ^ 2 / 4)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hpow7 (Real.exp_pos _).le
    _ ≤ exp (-(m * (q ^ 2 / 4))) := by
          have : (0 : ℝ) < exp (-(m * (q ^ 2 / 4))) := Real.exp_pos _
          linarith

end Green68R2H1

theorem OMA.solution :
    OMA.R_Green68_green_68_variants_bounded_intersection_R2_H2_R1_H1_R1.H1 := by
  intro α _ ι κ A I J B f m q hq0 hq1 hmA hB hf hsmall
  by_cases hIempty : I = ∅
  · subst hIempty
    refine ⟨∅, Finset.empty_subset A, by simp, fun j hj => ?_⟩
    have hJpos : (1 : ℝ) ≤ (J.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
    have hexp_lt1 : Real.exp (-(m * (q ^ 2 / 4))) < 1 := by
      simp only [Finset.card_empty, Nat.cast_zero, zero_add] at hsmall
      have hpos : 0 < Real.exp (-(m * (q ^ 2 / 4))) := Real.exp_pos _
      nlinarith
    have hm_pos : 0 < m := by
      by_contra hle
      push Not at hle
      have : 1 ≤ Real.exp (-(m * (q ^ 2 / 4))) :=
        Real.one_le_exp (by nlinarith [sq_nonneg q])
      linarith
    have hApos : (0 : ℝ) < (A.card : ℝ) := lt_of_lt_of_le hm_pos hmA
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · have hIpos : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIempty)
    let badB (i : ι) := A.powerset.filter (fun U => ((U ∩ B i).card : ℝ) ≤ (B i).card * (q / 4))
    let badJ (j : κ) := A.powerset.filter (fun U => (A.card : ℝ) * (9 * q ^ 2) ≤
      ((U.filter (fun x => f j x ∈ U ∧ f j x ≠ x)).card : ℝ))
    let badAll := I.biUnion badB ∪ J.biUnion badJ
    have hbad_lt : ∑ U ∈ badAll, Green68R2H1.weight A q U < 1 := by
      have h1 : ∑ U ∈ badAll, Green68R2H1.weight A q U ≤
          (∑ i ∈ I, ∑ U ∈ badB i, Green68R2H1.weight A q U) +
          (∑ j ∈ J, ∑ U ∈ badJ j, Green68R2H1.weight A q U) := by
        calc ∑ U ∈ badAll, Green68R2H1.weight A q U
            ≤ (∑ U ∈ I.biUnion badB, Green68R2H1.weight A q U) +
              (∑ U ∈ J.biUnion badJ, Green68R2H1.weight A q U) :=
              Green68R2H1.sum_union_le_of_nonneg (Green68R2H1.weight_nonneg A hq0 hq1)
          _ ≤ _ := add_le_add
              (Green68R2H1.sum_biUnion_le_of_nonneg (Green68R2H1.weight_nonneg A hq0 hq1))
              (Green68R2H1.sum_biUnion_le_of_nonneg (Green68R2H1.weight_nonneg A hq0 hq1))
      have hIbound : ∑ i ∈ I, ∑ U ∈ badB i, Green68R2H1.weight A q U ≤
          (I.card : ℝ) * Real.exp (-(m * (q ^ 2 / 4))) := by
        calc _ ≤ ∑ _i ∈ I, Real.exp (-(m * (q ^ 2 / 4))) :=
                Finset.sum_le_sum fun i hi =>
                  Green68R2H1.prob_bad_B_le A (B i) (hB i hi).1 hq0 hq1 (hB i hi).2
          _ = (I.card : ℝ) * Real.exp (-(m * (q ^ 2 / 4))) := by simp
      have hJbound : ∑ j ∈ J, ∑ U ∈ badJ j, Green68R2H1.weight A q U ≤
          (J.card : ℝ) * Real.exp (-(m * (q ^ 2 / 4))) := by
        by_cases hJempty : J = ∅
        · subst hJempty; simp
        · have hJpos : 1 ≤ J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJempty)
          have h2 : (2 : ℝ) ≤ (I.card : ℝ) + (J.card : ℝ) := by
            have hI' : (1 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hIpos
            have hJ' : (1 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJpos
            linarith
          have hhalf : Real.exp (-(m * (q ^ 2 / 4))) < 1 / 2 := by
            have hpos := Real.exp_pos (-(m * (q ^ 2 / 4)))
            nlinarith
          calc _ ≤ ∑ _j ∈ J, Real.exp (-(m * (q ^ 2 / 4))) :=
                  Finset.sum_le_sum fun j hj =>
                    Green68R2H1.prob_bad_f_le A (f j) (hf j hj) hq0 hq1 hmA hhalf
            _ = (J.card : ℝ) * Real.exp (-(m * (q ^ 2 / 4))) := by simp
      calc ∑ U ∈ badAll, Green68R2H1.weight A q U
          ≤ (I.card : ℝ) * Real.exp (-(m * (q ^ 2 / 4))) +
            (J.card : ℝ) * Real.exp (-(m * (q ^ 2 / 4))) := h1.trans (add_le_add hIbound hJbound)
        _ = ((I.card : ℝ) + (J.card : ℝ)) * Real.exp (-(m * (q ^ 2 / 4))) := by ring
        _ < 1 := hsmall
    have hsub_all : badAll ⊆ A.powerset := by
      intro U hU
      rcases Finset.mem_union.mp hU with hU1 | hU2
      · rcases Finset.mem_biUnion.mp hU1 with ⟨i, _, hi⟩
        exact (Finset.mem_filter.mp hi).1
      · rcases Finset.mem_biUnion.mp hU2 with ⟨j, _, hj⟩
        exact (Finset.mem_filter.mp hj).1
    have hnot_eq : badAll ≠ A.powerset := by
      intro heq
      rw [heq, Green68R2H1.sum_powerset_weight] at hbad_lt
      exact lt_irrefl 1 hbad_lt
    have hssub : badAll ⊂ A.powerset := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_all, hnot_eq⟩
    obtain ⟨U, hUmem, hUnot⟩ := Finset.exists_of_ssubset hssub
    refine ⟨U, Finset.mem_powerset.mp hUmem, ?_, ?_⟩
    · intro i hi
      by_contra hle
      push Not at hle
      exact hUnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨i, hi, Finset.mem_filter.mpr ⟨hUmem, hle⟩⟩))
    · intro j hj
      by_contra hge
      push Not at hge
      exact hUnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨j, hj, Finset.mem_filter.mpr ⟨hUmem, hge⟩⟩))
