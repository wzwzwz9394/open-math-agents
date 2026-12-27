import OMAReductions.R_mo_492388_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Set OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1

namespace OMA.P_mo_492388_R1_H2_R1_H1_R1_H2_R1_H1

private def Move (T : Set ℝ) := {A : Set ℝ // A.Countable ∧ A ⊆ T}

private def AlmostLe {T : Set ℝ} (A B : Move T) : Prop := (A.val \ B.val).Finite

private def Win (T : Set ℝ) : Prop :=
  ∃ F : ℕ → Set ℝ → Set ℝ → Finset ℝ,
    ∀ A : ℕ → Set ℝ, (∀ n, (A n).Countable) → (∀ n, A n ⊆ T) →
      ∀ x, (∀ n, x ∈ A n) → ∃ n, x ∈ F n (A n) (A (n + 1))

private noncomputable def initial {T : Set ℝ} (n : ℕ) (A : Move T) : Finset ℝ :=
  let hf : Function.Injective (Set.countable_iff_exists_injective.mp A.property.1).choose := (Set.countable_iff_exists_injective.mp A.property.1).choose_spec
  (((finite_Iic n).preimage hf.injOn).image Subtype.val).toFinset

private def ReducedWin {T U : Set ℝ} (code : (A : Move T) → A.val ↪ U) : Prop :=
  ∃ F : ℕ → Move T → Move T → Finset ℝ,
    ∀ A : ℕ → Move T,
      (∀ i j, i ≠ j → ¬ (AlmostLe (A i) (A j) ∧ AlmostLe (A j) (A i))) →
      (∀ n, AlmostLe (A n) (A (n + 1)) ∨ AlmostLe (A (n + 1)) (A n)) →
      (∀ n, ((A n).val ∩ (A (n + 1)).val).Infinite) →
      ∀ x (hx : ∀ n, x ∈ (A n).val),
        (∀ n, n < (Set.countable_iff_exists_injective.mp (A n).property.1).choose ⟨x, hx n⟩) →
        (¬ ∃ k y, ∀ n ≥ k, code (A n) ⟨x, hx n⟩ = y) →
        ∃ n, x ∈ F n (A n) (A (n + 1))

private def join {T : Set ℝ} (A B : Move T) : Move T :=
  ⟨A.val ∪ B.val, A.property.1.union B.property.1, union_subset A.property.2 B.property.2⟩

theorem almostLe_of_subset {T : Set ℝ} {A B : Move T} (h : A.val ⊆ B.val) :
    AlmostLe A B :=
  finite_empty.subset fun _ hx => False.elim (hx.2 (h hx.1))

theorem almostLe_trans {T : Set ℝ} {A B C : Move T}
    (h : AlmostLe A B) (k : AlmostLe B C) : AlmostLe A C := by
  classical
  apply (h.union k).subset
  intro x hx
  by_cases hb : x ∈ B.val
  · exact Or.inr ⟨hb, hx.2⟩
  · exact Or.inl ⟨hx.1, hb⟩

def finiteChange (T : Set ℝ) : Setoid (Move T) where
  r A B := AlmostLe A B ∧ AlmostLe B A
  iseqv := {
    refl := fun _ => ⟨almostLe_of_subset Subset.rfl, almostLe_of_subset Subset.rfl⟩
    symm := fun h => ⟨h.2, h.1⟩
    trans := fun h k => ⟨almostLe_trans h.1 k.1, almostLe_trans k.2 h.2⟩ }

noncomputable def rep {T : Set ℝ} (A : Move T) : Move T :=
  (Quotient.mk (finiteChange T) A).out

theorem rep_eq {T : Set ℝ} {A B : Move T} (h : AlmostLe A B ∧ AlmostLe B A) :
    rep A = rep B :=
  congrArg Quotient.out (Quotient.sound (s := finiteChange T) h)

theorem rep_rel {T : Set ℝ} (A : Move T) :
    AlmostLe (rep A) A ∧ AlmostLe A (rep A) :=
  (Quotient.eq (r := finiteChange T)).mp (Quotient.out_eq (Quotient.mk (finiteChange T) A))

theorem initial_mono {T : Set ℝ} (A : Move T) {m n : ℕ} (h : m ≤ n) :
    initial m A ⊆ initial n A := by
  intro x hx
  simp only [initial, Finite.mem_toFinset] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, le_trans hy h, rfl⟩

theorem eventually_mem_initial {T : Set ℝ} (A : Move T) {x : ℝ} (hx : x ∈ A.val) :
    ∃ k, ∀ n ≥ k, x ∈ initial n A := by
  let f := (Set.countable_iff_exists_injective.mp A.property.1).choose
  refine ⟨f ⟨x, hx⟩, fun n hn => ?_⟩
  rw [initial, Finite.mem_toFinset]
  exact ⟨⟨x, hx⟩, hn, rfl⟩

/-- Move from the last occurrence of each vertex along its next edge. -/
theorem eraseLoops {α : Type} (P : ℕ → α)
    (hb : ∀ a, ∃ k, ∀ n, P n = a → n ≤ k) :
    ∃ i : ℕ → ℕ, (∀ n, n ≤ i n) ∧ Function.Injective (P ∘ i) ∧
      (∀ n, P (i (n + 1)) = P (i n + 1)) := by
  classical
  choose bound hbound using hb
  let last (n : ℕ) := Nat.findGreatest (fun m => P m = P n) (bound (P n))
  have ge (n : ℕ) : n ≤ last n := Nat.le_findGreatest (hbound (P n) n rfl) rfl
  have he (n : ℕ) : P (last n) = P n := Nat.findGreatest_spec (P := fun m => P m = P n) (hbound (P n) n rfl) rfl
  have hl (n m : ℕ) (h : P m = P (last n)) : m ≤ last n := by
    have hh := h.trans (he n)
    exact Nat.le_findGreatest (hbound (P n) m hh) hh
  let i : ℕ → ℕ := Nat.rec (last 0) (fun _ j => last (j + 1))
  have step (n : ℕ) : i (n + 1) = last (i n + 1) := rfl
  have mono : StrictMono i :=
    strictMono_nat_of_lt_succ fun n => (Nat.lt_succ_self _).trans_le (ge (i n + 1))
  have big (n : ℕ) : n ≤ i n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact (Nat.succ_le_succ ih).trans (ge (i n + 1))
  have maxidx (n m : ℕ) (h : P m = P (i n)) : m ≤ i n := by
    cases n with
    | zero => exact hl 0 m h
    | succ n => exact hl (i n + 1) m h
  refine ⟨i, big, ?_, fun n => he (i n + 1)⟩
  intro n m h
  exact mono.injective (le_antisymm (maxidx m (i n) h) (maxidx n (i m) h.symm))

noncomputable def pull {T U : Set ℝ} {A : Move T}
    (e : A.val ↪ U) (s : Finset ℝ) : Finset ℝ :=
  (((s.finite_toSet.preimage (Subtype.val_injective.comp e.injective).injOn)
    ).image Subtype.val).toFinset

/-- Finite edits, repeat visits, and stabilized codes are handled before applying the reduced game. -/
theorem comparable_of_reduced {T U : Set ℝ} {code : (A : Move T) → A.val ↪ U}
    (hu : Win U) (h : ReducedWin code) :
    ∃ F : ℕ → Move T → Move T → Finset ℝ,
      ∀ A : ℕ → Move T,
        (∀ n, AlmostLe (A n) (A (n + 1)) ∨ AlmostLe (A (n + 1)) (A n)) →
        ∀ x, (∀ n, x ∈ (A n).val) → ∃ n, x ∈ F n (A n) (A (n + 1)) := by
  classical
  obtain ⟨F, hw⟩ := h
  obtain ⟨J, hj⟩ := hu
  let S (A : Move T) : Set ℝ := range (Subtype.val ∘ code A)
  let hit (n : ℕ) (A B : Move T) : Finset ℝ :=
    initial n A ∪
      ((Finset.range (n + 1)).biUnion fun k => F k A B ∪ pull (code A) (J k (S A) (S B))) ∪
      (if hf : (A.val ∩ B.val).Finite then hf.toFinset else ∅)
  let G (n : ℕ) (A B : Move T) :=
    (rep_rel A).2.toFinset ∪ hit n (rep A) (rep B)
  refine ⟨G, ?_⟩
  intro A hcmp x hx
  by_contra hn
  let P (n : ℕ) := rep (A n)
  have havoid (n : ℕ) : x ∉ G n (A n) (A (n + 1)) := fun hh => hn ⟨n, hh⟩
  have hp (n : ℕ) : x ∈ (P n).val := by
    by_contra hmiss
    have hd : x ∈ (A n).val \ (rep (A n)).val := ⟨hx n, hmiss⟩
    exact havoid n (Finset.mem_union_left _ ((rep_rel (A n)).2.mem_toFinset.mpr hd))
  have hhit (n : ℕ) : x ∉ hit n (P n) (P (n + 1)) :=
    fun hh => havoid n (Finset.mem_union_right _ hh)
  have hpcmp (n : ℕ) :
      AlmostLe (P n) (P (n + 1)) ∨ AlmostLe (P (n + 1)) (P n) := by
    rcases hcmp n with ha | ha
    · exact Or.inl (almostLe_trans (rep_rel (A n)).1
        (almostLe_trans ha (rep_rel (A (n + 1))).2))
    · exact Or.inr (almostLe_trans (rep_rel (A (n + 1))).1
        (almostLe_trans ha (rep_rel (A n)).2))
  have hinf (n : ℕ) : ((P n).val ∩ (P (n + 1)).val).Infinite := by
    intro hf
    apply hhit n
    apply Finset.mem_union_right
    rw [dif_pos hf]
    rw [Finite.mem_toFinset]
    exact ⟨hp n, hp (n + 1)⟩
  by_cases hb : ∀ a, ∃ k, ∀ n, P n = a → n ≤ k
  · obtain ⟨i, hi, hinj, he⟩ := eraseLoops P hb
    have hsep (n m : ℕ) (hne : n ≠ m) :
        ¬ (AlmostLe (P (i n)) (P (i m)) ∧ AlmostLe (P (i m)) (P (i n))) := by
      intro hrel
      have h' := (finiteChange T).iseqv.trans (rep_rel (A (i n))).symm
        ((finiteChange T).iseqv.trans hrel (rep_rel (A (i m))))
      exact hne (hinj (rep_eq h'))
    have hclock (n : ℕ) :
        n < (Set.countable_iff_exists_injective.mp (P (i n)).property.1).choose ⟨x, hp _⟩ := by
      by_contra! hle
      have hmem : x ∈ initial n (P (i n)) := by
        rw [initial, Finite.mem_toFinset]
        exact ⟨⟨x, hp _⟩, hle, rfl⟩
      exact hhit (i n) (Finset.mem_union_left _ (Finset.mem_union_left _
        (initial_mono _ (hi n) hmem)))
    have hstable : ¬ ∃ k y, ∀ n ≥ k, code (P (i n)) ⟨x, hp (i n)⟩ = y := by
      rintro ⟨k, y, hy⟩
      obtain ⟨m, hm⟩ := hj (fun n => S (P (i (n + k))))
        (fun n => by
          let _ := (P (i (n + k))).property.1.to_subtype
          exact countable_range _) (fun _ _ hmem => by
          obtain ⟨z, rfl⟩ := hmem
          exact (code _ z).property)
        y.val (fun n => ⟨⟨x, hp _⟩, congrArg Subtype.val (hy (n + k) (by omega))⟩)
      have he' : P (i (m + k + 1)) = P (i (m + k) + 1) := he (m + k)
      have hm' : y.val ∈ J m (S (P (i (m + k)))) (S (P (i (m + k) + 1))) := by
        have ha : m + 1 + k = m + k + 1 := by omega
        simpa only [ha, he'] using hm
      apply hhit (i (m + k))
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr (by
        have := hi (m + k)
        omega), Finset.mem_union_right _ ?_⟩
      simp only [pull, Finite.mem_toFinset]
      refine ⟨⟨x, hp _⟩, ?_, rfl⟩
      rw [mem_preimage, Function.comp_apply, hy (m + k) (by omega)]
      exact hm'
    obtain ⟨k, hk⟩ := hw (P ∘ i) hsep
      (fun n => by simpa only [Function.comp_apply, he] using hpcmp (i n))
      (fun n => by simpa only [Function.comp_apply, he] using hinf (i n))
      x (fun n => hp (i n)) hclock hstable
    apply hhit (i k)
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by have := hi k; omega),
      Finset.mem_union_left _ (by simpa only [Function.comp_apply, he] using hk)⟩
  · push Not at hb
    obtain ⟨a, ha⟩ := hb
    obtain ⟨j, hj, _⟩ := ha 0
    obtain ⟨k, hk⟩ := eventually_mem_initial a (hj ▸ hp j)
    obtain ⟨n, he, hn⟩ := ha k
    exact hhit n (Finset.mem_union_left _ (Finset.mem_union_left _
      (he.symm ▸ hk n (le_of_lt hn))))

/-- Insert the union between adjacent moves to obtain a comparable play. -/
theorem liftReduced : H1 := by
  classical
  intro T U code hu h
  obtain ⟨F, hF⟩ := comparable_of_reduced hu h
  refine ⟨fun n A B => if ha : A.Countable ∧ A ⊆ T then
    if hb : B.Countable ∧ B ⊆ T then
      F (2 * n) ⟨A, ha⟩ (join ⟨A, ha⟩ ⟨B, hb⟩) ∪
        F (2 * n + 1) (join ⟨A, ha⟩ ⟨B, hb⟩) ⟨B, hb⟩
    else ∅ else ∅, ?_⟩
  intro A hcount hsub x hx
  let P (n : ℕ) : Move T := ⟨A n, hcount n, hsub n⟩
  let B (k : ℕ) := if k % 2 = 0 then P (k / 2)
    else join (P (k / 2)) (P (k / 2 + 1))
  have even (n : ℕ) : B (2 * n) = P n := by
    have hm : 2 * n % 2 = 0 := by omega
    have hd : 2 * n / 2 = n := by omega
    simp only [B, hm, hd, if_pos]
  have odd (n : ℕ) : B (2 * n + 1) = join (P n) (P (n + 1)) := by
    have hm : ¬ (2 * n + 1) % 2 = 0 := by omega
    have hd : (2 * n + 1) / 2 = n := by omega
    simp only [B, hm, hd, ite_false]
  have split (k : ℕ) : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
  have cmp (k : ℕ) : AlmostLe (B k) (B (k + 1)) ∨ AlmostLe (B (k + 1)) (B k) := by
    obtain hk | hk := split k
    · have hk' : k + 1 = 2 * (k / 2) + 1 := by omega
      have ha := (congrArg B hk).trans (even _)
      have hb := (congrArg B hk').trans (odd _)
      rw [ha, hb]
      exact Or.inl (almostLe_of_subset subset_union_left)
    · have hk' : k + 1 = 2 * (k / 2 + 1) := by omega
      rw [hk', show B k = join (P (k / 2)) (P (k / 2 + 1)) by
        calc B k = B (2 * (k / 2) + 1) := congrArg B hk
             _ = _ := odd _,
        even]
      exact Or.inr (almostLe_of_subset subset_union_right)
  have mem (k : ℕ) : x ∈ (B k).val := by
    obtain hk | hk := split k
    · simpa only [congrArg B hk, even] using hx (k / 2)
    · simpa only [congrArg B hk, odd] using
        (show x ∈ ((join (P (k / 2)) (P (k / 2 + 1))).val) from Or.inl (hx (k / 2)))
  obtain ⟨k, hk⟩ := hF B cmp x mem
  refine ⟨k / 2, ?_⟩
  simp only [dif_pos (And.intro (hcount _) (hsub _))]
  obtain he | ho := split k
  · have hs : k + 1 = 2 * (k / 2) + 1 := by omega
    have ha := (congrArg B he).trans (even _)
    have hb := (congrArg B hs).trans (odd _)
    exact Finset.mem_union_left _ (by simpa only [ha, hb, ← he, P] using hk)
  · have hs : k + 1 = 2 * (k / 2 + 1) := by omega
    have ha := (congrArg B ho).trans (odd _)
    have hb := (congrArg B hs).trans (even _)
    exact Finset.mem_union_right _ (by simpa only [ha, hb, ← ho, P] using hk)

end OMA.P_mo_492388_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_492388_R1_H2_R1_H1_R1_H2_R1.H1 := OMA.P_mo_492388_R1_H2_R1_H1_R1_H2_R1_H1.liftReduced
