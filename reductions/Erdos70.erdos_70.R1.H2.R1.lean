import OMAReductions.R_Erdos70_erdos_70_R1

namespace OMA.R_Erdos70_erdos_70_R1_H2_R1

open scoped Cardinal

/-- Base case. A single blue triple suffices, and in its absence any
embedding of the countable order into the reals works. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}), β.card ≤ ℵ₀ → Erdos70.RealCardinalRamsey3 β (3 : ℕ)

/-- Growth of unavoidable blue cliques. In a coloring omitting the red
ordinal, assume every copy of the real line contains a blue k-clique.
We only need a larger clique somewhere, with no prescribed overlap. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}) (k : ℕ), β.card ≤ ℵ₀ → 3 ≤ k →
    ∀ (r : ℝ → ℝ → ℝ → Prop),
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y)) →
      (¬ ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise r) →
      (∀ f : ℝ ↪o ℝ, ∃ s : Set ℝ, s ⊆ Set.range f ∧ Cardinal.mk s = k ∧
        s.Triplewise (fun x y z => ¬ r x y z)) →
      ∃ s : Set ℝ, Cardinal.mk s = ↑(k + 1) ∧ s.Triplewise (fun x y z => ¬ r x y z)

theorem main : H1 → H2 → OMA.R_Erdos70_erdos_70_R1.H2 := by
  intro base grow β n hβ hn
  have lower : 3 ≤ n := by omega
  clear hn
  induction n, lower using Nat.le_induction with
  | base => exact base β hβ
  | succ k hk ih =>
    intro r symm
    by_cases red : ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise r
    · exact Or.inl red
    right
    apply grow β k hβ hk r symm red
    intro f
    rcases ih (fun x y z => r (f x) (f y) (f z))
        (fun x y z a b c => symm _ _ _ (f.injective.ne a)
          (f.injective.ne b) (f.injective.ne c)) with ⟨e, he⟩ | ⟨s, hs, blue⟩
    · exfalso
      apply red
      refine ⟨e.trans f, ?_⟩
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ hab hbc hac
      exact he ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ (mt (congrArg f) hab)
        (mt (congrArg f) hbc) (mt (congrArg f) hac)
    · refine ⟨f '' s, Set.image_subset_range _ _, (Cardinal.mk_image_eq f.injective).trans hs, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ hab hbc hac
      exact blue ha hb hc (mt (congrArg f) hab) (mt (congrArg f) hbc) (mt (congrArg f) hac)

end OMA.R_Erdos70_erdos_70_R1_H2_R1
