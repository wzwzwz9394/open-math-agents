import OMAReductions.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R1

-- Credit: @remuonageru
-- Related result: P. R. Meyer, On the cardinality of sequential spaces, p. 205
-- https://dml.cz/bitstream/handle/10338.dmlcz/700561/Toposym_99-1968-1_26.pdf
-- Here countably branching well-founded trees encode iterated sequential limits.

open TopologicalSpace Topology Filter Cardinal

namespace WeakBaseTrees

/-- Label zero is an internal node. Label n+1 is a leaf for the nth dense point. -/
private def branches : ℕ → Type
  | 0 => ℕ
  | _ + 1 => Empty

private lemma tree_bound : #(WType branches) ≤ 𝔠 := by
  apply WType.cardinalMk_le_of_le
  refine (Cardinal.sum_le_sum _ (fun _ => 𝔠) ?_).trans ?_
  · intro i
    cases i with
    | zero => exact (show 𝔠 ^ #ℕ = 𝔠 by rw [mk_nat, continuum_power_aleph0]).le
    | succ i =>
      change 𝔠 ^ #Empty ≤ 𝔠
      rw [mk_eq_zero, power_zero]
      simpa using (nat_lt_continuum 1).le
  · rw [Cardinal.sum_const, lift_id, lift_id, mk_nat, aleph0_mul_continuum]

variable {X : Type} [TopologicalSpace X] [Nonempty X]

private noncomputable def readNode (f : ℕ → X) : (i : ℕ) → (branches i → X) → X
  | 0, g => limUnder (atTop : Filter ℕ) g
  | i + 1, _ => f i

private noncomputable def readTree (f : ℕ → X) : WType branches → X :=
  WType.rec (motive := fun _ => X) (fun i _ => readNode f i)

/-- If every weak basic set of x meets the range, assemble a tree converging to x. -/
private lemma closed_range [T2Space X] [WeaklyFirstCountable.WeaklyFirstCountableTopology X]
    (f : ℕ → X) : IsClosed (Set.range (readTree f)) := by
  obtain ⟨V, hV, hO⟩ :=
    WeaklyFirstCountable.WeaklyFirstCountableTopology.nhds_countable_weak_basis (X := X)
  apply isOpen_compl_iff.mp
  apply (hO _).mpr
  intro x hx
  by_contra h
  have hs : ∀ n : ℕ, ∃ t : WType branches, readTree f t ∈ V x n := by
    intro n
    by_contra hn
    apply h
    refine ⟨n, ?_⟩
    intro y hy
    rintro ⟨t, rfl⟩
    exact hn ⟨t, hy⟩
  choose g hg using hs
  have ht : Tendsto (fun n => readTree f (g n)) atTop (𝓝 x) := by
    refine tendsto_nhds.mpr fun U hU hxU => ?_
    obtain ⟨k, hk⟩ := (hO U).mp hU x hxU
    exact mem_of_superset (eventually_ge_atTop k) fun n hn => hk ((hV x).1 hn (hg n))
  apply hx
  refine ⟨WType.mk 0 g, ?_⟩
  exact ht.limUnder_eq

private lemma tree_surj [T2Space X] [WeaklyFirstCountable.WeaklyFirstCountableTopology X]
    [SeparableSpace X] : Function.Surjective (readTree (denseSeq X)) := by
  intro x
  refine (denseRange_denseSeq X).induction_on
    (p := fun y => y ∈ Set.range (readTree (denseSeq X))) x (closed_range _) ?_
  intro i
  refine ⟨WType.mk (i + 1) (fun e => Empty.elim e), ?_⟩
  rfl

end WeakBaseTrees

open WeakBaseTrees

theorem OMA.solution : OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R1.H1 := by
  intro X t ht hw _ _ _ hn hs
  have : Nonempty X := by
    by_contra h
    have : IsEmpty X := not_nonempty_iff.mp h
    exact hn inferInstance
  exact (Cardinal.mk_le_of_surjective (tree_surj (X := X))).trans tree_bound
