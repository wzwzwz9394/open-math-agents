import OMAReductions.R_Green31_green_31_variants_abelian_R1_H2_R2

/-!
# Proof of Green31.green_31.variants.abelian.R1.H2.R2.H2

For each sum `s : G`, let `P s` be the set of 2-subsets of `V` summing to `s`, of size `r s`.
If `Nat.choose (r s) 2 ≤ 4 * (r s - 1)`, forbid `u ∪ v` for every unordered pair `{u, v}`
of distinct elements of `P s`; cancellation in `G` forces `u` and `v` to be disjoint, so
`(u ∪ v).card = 4` and each contributes weight `16 * (1/2)^4 = 1`. Otherwise pick one
representative `u₀ ∈ P s` and forbid every `u ∈ (P s).erase u₀`, each of cardinality `2`
and weight `16 * (1/2)^2 = 4`. Taking the union over `s : G` covers all collisions with
total scaled weight bounded by `∑ s, min (choose (r s) 2) (4 * (r s - 1))`.
-/

namespace OMA.P_Green31_green_31_variants_abelian_R1_H2_R2_H2

private lemma disjoint_of_pair_sum_eq {G : Type} [AddCommGroup G] [DecidableEq G]
    {u v : Finset G} (hu : u.card = 2) (hv : v.card = 2)
    (hne : u ≠ v) (hsum : u.sum id = v.sum id) :
    Disjoint u v := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hu
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp hv
  have hs : a + b = c + d := by
    simpa [Finset.sum_pair hab, Finset.sum_pair hcd] using hsum
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
  rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
  · have : b = d := add_left_cancel hs
    exact hne (by simp [this])
  · have : b = c := by
      have h' : x + b = x + c := by simpa [add_comm] using hs
      exact add_left_cancel h'
    exact hne (by ext y; simp [this, or_comm])
  · have : a = d := by
      have h' : x + a = x + d := by simpa [add_comm] using hs
      exact add_left_cancel h'
    exact hne (by ext y; simp [this, or_comm])
  · have : a = c := add_right_cancel hs
    exact hne (by simp [this])

private lemma cover_one_sum {G : Type} [AddCommGroup G] [DecidableEq G]
    (V : Finset G) (s : G) :
    let P := (V.powersetCard 2).filter (fun u => u.sum id = s)
    ∃ Es : Finset (Finset G),
      (∀ e ∈ Es, e.Nonempty ∧ e ⊆ V) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∃ e ∈ Es, e ⊆ u ∪ v) ∧
      16 * (∑ e ∈ Es, (1 / 2 : ℝ) ^ e.card) ≤ ((min (Nat.choose P.card 2) (4 * (P.card - 1)) : ℕ) : ℝ) := by
  intro P
  by_cases hle : Nat.choose P.card 2 ≤ 4 * (P.card - 1)
  · let Es : Finset (Finset G) := (P.powersetCard 2).image (fun p => p.biUnion id)
    refine ⟨Es, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hpP, hpc⟩ := Finset.mem_powersetCard.mp hp
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hpc
      have huP : u ∈ P := hpP (by simp)
      have hvP : v ∈ P := hpP (by simp)
      have hu := Finset.mem_powersetCard.mp (Finset.mem_filter.mp huP).1
      have hv := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hvP).1
      have hdis := disjoint_of_pair_sum_eq hu.2 hv.2 huv
        ((Finset.mem_filter.mp huP).2.trans (Finset.mem_filter.mp hvP).2.symm)
      have heq : ({u, v} : Finset (Finset G)).biUnion id = u ∪ v := by simp
      rw [heq]
      refine ⟨?_, Finset.union_subset hu.1 hv.1⟩
      rw [Finset.nonempty_iff_ne_empty]
      intro hem
      have hcard := congrArg Finset.card hem
      rw [Finset.card_union_of_disjoint hdis, hu.2, hv.2] at hcard
      simp at hcard
    · intro u hu v hv huv
      have hp : ({u, v} : Finset (Finset G)) ∈ P.powersetCard 2 := by
        refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair huv⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      refine ⟨({u, v} : Finset (Finset G)).biUnion id,
        Finset.mem_image.mpr ⟨{u, v}, hp, rfl⟩, ?_⟩
      simp
    · have hterm : ∀ e ∈ Es, 16 * (1 / 2 : ℝ) ^ e.card = 1 := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hpP, hpc⟩ := Finset.mem_powersetCard.mp hp
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hpc
        have huP : u ∈ P := hpP (by simp)
        have hvP : v ∈ P := hpP (by simp)
        have hu := Finset.mem_powersetCard.mp (Finset.mem_filter.mp huP).1
        have hv := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hvP).1
        have hdis := disjoint_of_pair_sum_eq hu.2 hv.2 huv
          ((Finset.mem_filter.mp huP).2.trans (Finset.mem_filter.mp hvP).2.symm)
        have hcard : (({u, v} : Finset (Finset G)).biUnion id).card = 4 := by
          simp [Finset.card_union_of_disjoint hdis, hu.2, hv.2]
        rw [hcard]
        norm_num
      have hsum : 16 * (∑ e ∈ Es, (1 / 2 : ℝ) ^ e.card) = (Es.card : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
        simp
      rw [hsum, min_eq_left hle]
      have hcard_le : Es.card ≤ Nat.choose P.card 2 := by
        calc
          Es.card ≤ (P.powersetCard 2).card := Finset.card_image_le
          _ = Nat.choose P.card 2 := Finset.card_powersetCard 2 P
      exact_mod_cast hcard_le
  · have hlt : 4 * (P.card - 1) < Nat.choose P.card 2 := lt_of_not_ge hle
    have hPne : P.Nonempty := by
      refine Finset.card_pos.mp ?_
      by_contra h0
      have hc : P.card = 0 := by omega
      simp [hc] at hlt
    obtain ⟨u0, hu0⟩ := hPne
    let Es : Finset (Finset G) := P.erase u0
    refine ⟨Es, ?_, ?_, ?_⟩
    · intro e he
      have heP : e ∈ P := Finset.mem_of_mem_erase he
      have he' := Finset.mem_powersetCard.mp (Finset.mem_filter.mp heP).1
      refine ⟨Finset.card_pos.mp (by rw [he'.2]; norm_num), he'.1⟩
    · intro u hu v hv huv
      by_cases hu' : u = u0
      · have hv' : v ≠ u0 := fun h => huv (hu'.trans h.symm)
        exact ⟨v, Finset.mem_erase.mpr ⟨hv', hv⟩, Finset.subset_union_right⟩
      · exact ⟨u, Finset.mem_erase.mpr ⟨hu', hu⟩, Finset.subset_union_left⟩
    · have hterm : ∀ e ∈ Es, 16 * (1 / 2 : ℝ) ^ e.card = 4 := by
        intro e he
        have heP : e ∈ P := Finset.mem_of_mem_erase he
        have hc : e.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp heP).1).2
        rw [hc]
        norm_num
      have hsum : 16 * (∑ e ∈ Es, (1 / 2 : ℝ) ^ e.card) = (4 * Es.card : ℝ) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl hterm]
        simp [mul_comm]
      have hcard : Es.card = P.card - 1 := Finset.card_erase_of_mem hu0
      rw [hsum, hcard, min_eq_right hlt.le, Nat.cast_mul, Nat.cast_ofNat]

private lemma sum_biUnion_le_of_nonneg {ι α : Type} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnonneg : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith
    linarith

end OMA.P_Green31_green_31_variants_abelian_R1_H2_R2_H2

theorem OMA.solution : OMA.R_Green31_green_31_variants_abelian_R1_H2_R2.H2 := by
  classical
  intro G _ _ _ V
  choose Es hEs_sub hEs_hit hEs_wt using
    fun s : G => OMA.P_Green31_green_31_variants_abelian_R1_H2_R2_H2.cover_one_sum V s
  let E : Finset (Finset G) := Finset.univ.biUnion Es
  refine ⟨E, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨s, _, hs⟩ := Finset.mem_biUnion.mp he
    exact hEs_sub s e hs
  · intro u hu v hv huv hsum
    let s := u.sum id
    have huP : u ∈ (V.powersetCard 2).filter (fun w => w.sum id = s) :=
      Finset.mem_filter.mpr ⟨hu, rfl⟩
    have hvP : v ∈ (V.powersetCard 2).filter (fun w => w.sum id = s) :=
      Finset.mem_filter.mpr ⟨hv, hsum.symm⟩
    obtain ⟨e, he, hsub⟩ := hEs_hit s u huP v hvP huv
    exact ⟨e, Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, he⟩, hsub⟩
  · have hle : ∑ e ∈ E, (1 / 2 : ℝ) ^ e.card ≤
        ∑ s : G, ∑ e ∈ Es s, (1 / 2 : ℝ) ^ e.card :=
      OMA.P_Green31_green_31_variants_abelian_R1_H2_R2_H2.sum_biUnion_le_of_nonneg
        Finset.univ Es (fun e => (1 / 2 : ℝ) ^ e.card) (fun e => by positivity)
    dsimp only
    rw [Nat.cast_sum]
    calc
      16 * (∑ e ∈ E, (1 / 2 : ℝ) ^ e.card)
          ≤ 16 * ∑ s : G, ∑ e ∈ Es s, (1 / 2 : ℝ) ^ e.card := by linarith
      _ = ∑ s : G, 16 * (∑ e ∈ Es s, (1 / 2 : ℝ) ^ e.card) := by rw [Finset.mul_sum]
      _ ≤ ∑ s : G, (↑(min (Nat.choose ((V.powersetCard 2).filter (fun u => u.sum id = s)).card 2)
            (4 * (((V.powersetCard 2).filter (fun u => u.sum id = s)).card - 1))) : ℝ) :=
          Finset.sum_le_sum fun s _ => hEs_wt s
