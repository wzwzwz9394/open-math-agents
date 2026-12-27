import OMAReductions.R_oeis_a371823_R2_H3_R1

-- Project a hit at the second position to the tail after its first letter.
-- qtyan0721 with OpenAI Codex. Based on our merged reductions and the
-- pattern model in R2, building on the earlier R1 by @bdharris26.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373851 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380846 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/335af97500198486a923 (via LTS Wiki)
-- Source: https://lefttoask.com/contribute/244c8b45e432fc621e3f (via LTS Wiki)

namespace OMA.R_oeis_a371823_R2_H3_R1_H1_R1
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2 OMA.R_oeis_a371823_R2_H3_R1 Finset

/-- Among the tails w in r for which the type of m::w occurs in r,
bound the number of different types of z::w. The budget is twice the
number of leading-maximum types in z::r. This is an average bound. -/
def H1 : Prop :=
  ∀ F : List ℕ → List ℕ, (∀ x y, F x = F y ↔ SamePattern x y) →
    ∀ m : ℕ, 32 ≤ m → ∀ (z : ℕ) (r : List ℕ),
    ((row m).IsRotated (z::(r ++ [m])) ∨ (row m).IsRotated (z::(r ++ [m])).reverse) →
    let S := r.sublists.toFinset
    let T := S.filter (fun w => F (m::w) ∈ S.image F)
    (T.image (fun w => F (z::w))).card ≤
      2 * ((z::r).sublists.toFinset.image F ∩ S.image (fun w => F (m::w))).card

/-- A comparison of four ordinary scores with no shared-type counts. -/
def H2 : Prop :=
  ∀ m : ℕ, 32 ≤ m → ∀ (z : ℕ) (r : List ℕ),
    ((row m).IsRotated (z::(r ++ [m])) ∨ (row m).IsRotated (z::(r ++ [m])).reverse) →
    2 * patternDensity (z::m::r) + 4 * patternDensity (z::r) ≤
      patternDensity (row m) + 3 * patternDensity (m::z::r)

theorem same_card {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (d : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ d, ∀ b ∈ d, f a = f b ↔ g a = g b) :
    (d.image f).card = (d.image g).card := by
  have hrep : ∀ y ∈ d.image f, ∃ x ∈ d, f x = y := fun _ hy => mem_image.mp hy
  choose rep hr hf using hrep
  refine card_bij (fun y hy => g (rep y hy)) (fun y hy => mem_image_of_mem _ (hr y hy)) ?_ ?_
  · intro u hu v hv he
    have := (h _ (hr u hu) _ (hr v hv)).mpr he
    rwa [hf,hf] at this
  · rintro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hy := mem_image_of_mem f hx
    exact ⟨_,hy,(h _ (hr _ hy) _ hx).mp (hf _ hy)⟩

variable {F : List ℕ → List ℕ} {z m : ℕ} {r : List ℕ}

theorem count_types (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (p : List ℕ) (hn : p.Nodup) :
    patternDensity p = (p.sublists.toFinset.image F).card := by
  obtain ⟨G,hw,hv,_,hd⟩ := pattern_model
  rw [hd _ hn]
  exact same_card _ _ _ (fun x _ y _ => (show G x = G y ↔ SamePattern x y from
    ⟨hv,hw⟩).trans (hf x y).symm)

/-- The tail of any nonempty old type is already present without z. -/
theorem tail_present (hf : ∀ x y, F x = F y ↔ SamePattern x y) {x : ℕ} {u : List ℕ}
    (h : F (x::u) ∈ (z::r).sublists.toFinset.image F) :
    F u ∈ r.sublists.toFinset.image F := by
  obtain ⟨v,hv,he⟩ := mem_image.mp h
  have sub := List.mem_sublists.mp (List.mem_toFinset.mp hv)
  obtain ⟨hl,hc⟩ := (hf _ _).mp he
  cases v with
  | nil => simp at hl
  | cons y w =>
    refine mem_image.mpr ⟨w,List.mem_toFinset.mpr (List.mem_sublists.mpr sub.tail),?_⟩
    apply (hf _ _).mpr
    refine ⟨by simpa using hl,?_⟩
    intro i j hi hj
    simpa only [List.get_eq_getElem,List.getElem_cons_succ] using
      hc (i+1) (j+1) (by simpa) (by simpa)

theorem front_cost (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (hm : ∀ x ∈ z::r, x < m) (hn : (z::r).Nodup) :
    patternDensity (m::z::r) +
      ((z::r).sublists.toFinset.image F ∩ r.sublists.toFinset.image (fun w => F (m::w))).card =
      2 * patternDensity (z::r) := by
  let D := (z::r).sublists.toFinset
  let S := r.sublists.toFinset
  let G := fun w : List ℕ => F (m::w)
  have low (u : List ℕ) (hu : u ∈ D) : ∀ x ∈ [] ++ u, x < m :=
    fun x hx => hm x ((List.mem_sublists.mp (List.mem_toFinset.mp hu)).subset hx)
  have inc : S ⊆ D := by
    intro u hu
    exact List.mem_toFinset.mpr (List.mem_sublists.mpr
      ((List.mem_sublists.mp (List.mem_toFinset.mp hu)).cons z))
  have equiv (u : List ℕ) (hu : u ∈ D) (v : List ℕ) (hv : v ∈ D) :
      G u = G v ↔ F u = F v := by
    unfold G
    rw [hf,hf]
    exact (peak_iff (low u hu) (low v hv)).trans (and_iff_left rfl)
  have e : D.image F ∩ D.image G = D.image F ∩ S.image G := by
    apply Subset.antisymm
    · intro t ht
      obtain ⟨ho,ha⟩ := mem_inter.mp ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,hv'⟩ := mem_image.mp (tail_present hf ho)
      exact mem_inter.mpr ⟨ho,mem_image.mpr ⟨v,hv,(equiv v (inc hv) w hw).mpr hv'⟩⟩
    · exact inter_subset_inter (Subset.refl _) (image_mono G inc)
  have hd := card_union_add_card_inter (D.image F) (D.image G)
  rw [e,same_card D G F equiv] at hd
  have nd := List.nodup_cons.mpr ⟨show m ∉ z::r from fun h => (Nat.lt_irrefl _) (hm _ h),hn⟩
  rw [count_types hf _ nd,count_types hf _ hn,cons_deck F m, two_mul]
  exact hd

/-- Each old hit with the new peak in second position has a
representative in the selected tail family. Removing the peak
preserves and reflects equality on this family. -/
theorem project_second (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (hm : ∀ x ∈ z::r, x < m) :
    let S := r.sublists.toFinset
    let T := S.filter (fun w => F (m::w) ∈ S.image F)
    ((z::r).sublists.toFinset.image F ∩ S.image (fun w => F (z::m::w))).card ≤
      (T.image (fun w => F (z::w))).card := by
  intro S T
  have low (u : List ℕ) (hu : u ∈ S) : ∀ x ∈ [z] ++ u, x < m :=
    fun x hx => hm x (((List.mem_sublists.mp (List.mem_toFinset.mp hu)).cons_cons z).subset hx)
  have inc : (z::r).sublists.toFinset.image F ∩ S.image (fun w => F (z::m::w)) ⊆
      T.image (fun w => F (z::m::w)) := by
    intro t ht
    obtain ⟨ho,ha⟩ := mem_inter.mp ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hw,tail_present hf ho⟩)
  apply le_trans (card_le_card inc)
  apply le_of_eq
  refine same_card _ _ _ (fun u hu v hv => ?_)
  rw [hf,hf]
  exact (peak_iff (low u (mem_filter.mp hu).1) (low v (mem_filter.mp hv).1)).trans
    (and_iff_left rfl)

theorem share_bound (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (hm : ∀ x ∈ z::r, x < m) (hn : (z::r).Nodup) :
    let S := r.sublists.toFinset
    let T := S.filter (fun w => F (m::w) ∈ S.image F)
    (S.image F ∩ S.image (fun w => F (z::w))).card + patternDensity (m::z::r) ≤
      patternDensity (z::m::r) + (T.image (fun w => F (z::w))).card := by
  intro S T
  let U := S.image (fun w => F (m::w))
  let V := S.image (fun w => F (z::m::w))
  let D := (z::r).sublists.toFinset.image F
  have first := front_cost hf hm hn
  have second := project_second hf hm
  have both := marked hf (count_types hf) z m r hn hm
  have bound : (D ∩ (U ∪ V)).card ≤ (D ∩ U).card + (D ∩ V).card := by
    rw [inter_union_distrib_left]
    exact card_union_le _ _
  change patternDensity (z::m::r) + (D ∩ (U ∪ V)).card =
    2 * patternDensity (z::r) + (S.image F ∩ S.image (fun w => F (z::w))).card at both
  change patternDensity (m::z::r) + (D ∩ U).card = 2 * patternDensity (z::r) at first
  change (D ∩ V).card ≤ (T.image (fun w => F (z::w))).card at second
  omega

theorem main : H1 → H2 → OMA.R_oeis_a371823_R2_H3_R1.H1 := by
  intro h1 h2 F hf m ht z r h
  have hp : IsPermOf m ((z::r) ++ [m]) := old_perm h
  have hn := List.nodup_append.mp hp.2.1
  have hm : ∀ x ∈ z::r, x < m := by
    intro x hx
    have hi := (hp.2.2 x (List.mem_append_left _ hx)).2
    exact lt_of_le_of_ne hi (hn.2.2 x hx m (by simp))
  have a := share_bound hf hm hn.1
  have b := h1 F hf m ht z r h
  have c := front_cost hf hm hn.1
  have d := h2 m ht z r h
  dsimp only at a b
  omega

end OMA.R_oeis_a371823_R2_H3_R1_H1_R1
