import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2

open Green68

/-- For two distinct irreducible curves of bounded degree, sets of more than
a constant times p^(5/6) points on each force a collinear triple in their union.
The sixth powers avoid fractional exponents. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ K : ℝ, ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ F G : MvPolynomial (Fin 2) (ZMod p), Irreducible F → Irreducible G →
      F.totalDegree ≤ d → G.totalDegree ≤ d → ¬ Associated F G →
      ∀ B C : Finset (Fin 2 → ZMod p),
        (∀ x ∈ B, MvPolynomial.eval x F = 0) → (∀ x ∈ C, MvPolynomial.eval x G = 0) →
        K * p ^ 5 < (B.card : ℝ) ^ 6 → K * p ^ 5 < (C.card : ℝ) ^ 6 →
        ∃ s ⊆ B ∪ C, s.card = 3 ∧ Collinear (ZMod p) (s : Set (Fin 2 → ZMod p))

/-- For each larger line cap and each exact degree, some fixed number of distinct
irreducibles forces a collinear (k+1)-set among disjoint samples of equal size.
The sample density may be arbitrarily small and fixed after the family size. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, ∃ M : ℕ, ∀ η : ℝ, 0 < η →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ T : Finset (MvPolynomial (Fin 2) (ZMod p)), T.card = M + 1 →
        (T : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) →
        (∀ F ∈ T, Irreducible F ∧ F.totalDegree = n) →
        ∀ B : MvPolynomial (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p),
          (T : Set (MvPolynomial (Fin 2) (ZMod p))).PairwiseDisjoint B →
          (∀ F ∈ T, (B F).card = ⌊η * p⌋₊ ∧ ∀ x ∈ B F, MvPolynomial.eval x F = 0) →
          ∃ s ⊆ T.biUnion B, s.card = k + 1 ∧ Collinear (ZMod p) (s : Set (Fin 2 → ZMod p))

/-- Greedy disjoint sampling works even when the original sets coincide. -/
lemma thin {α β : Type} (T : Finset α) (L : α → Finset β) (m : ℕ)
    (h : ∀ i ∈ T, T.card * m ≤ (L i).card) :
    ∃ B : α → Finset β, (T : Set α).PairwiseDisjoint B ∧
      ∀ i ∈ T, B i ⊆ L i ∧ (B i).card = m := by
  classical
  induction T using Finset.induction_on generalizing L with
  | empty => exact ⟨fun _ ↦ ∅, by simp, by simp⟩
  | @insert a T ha ih =>
    rw [Finset.card_insert_of_notMem ha, Nat.succ_mul] at h
    have hsize := h a (Finset.mem_insert_self _ _)
    obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq (show m ≤ (L a).card by omega)
    have hrem : ∀ i ∈ T, T.card * m ≤ (L i \ C).card := by
      intro i hi
      have := h i (Finset.mem_insert_of_mem hi)
      have hle : (L i).card ≤ (L i \ C).card + C.card := Finset.card_le_card_sdiff_add_card
      omega
    obtain ⟨B, hd, hb⟩ := ih (fun i ↦ L i \ C) hrem
    let U := Function.update B a C
    have hu : ∀ i ∈ T, U i = B i := fun i hi ↦
      Function.update_of_ne (show i ≠ a from fun e ↦ ha (e ▸ hi)) _ _
    refine ⟨U, ?_, ?_⟩
    · have hd' : (T : Set α).PairwiseDisjoint U := by
        intro i hi j hj hij
        change Disjoint (U i) (U j)
        rw [hu i hi, hu j hj]
        exact hd hi hj hij
      rw [Finset.coe_insert]
      apply hd'.insert_of_notMem ha
      intro i hi
      rw [hu i hi, show U a = C from Function.update_self _ _ _]
      exact Finset.disjoint_of_subset_right (hb i hi).1 Finset.disjoint_sdiff
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [show U i = C from Function.update_self _ _ _]
        exact ⟨hC, hc⟩
      rw [hu i hi]
      exact ⟨(hb i hi).1.trans Finset.sdiff_subset, (hb i hi).2⟩

lemma threshold (δ K : ℝ) (hδ : 0 < δ) :
    ∃ q : ℕ, ∀ p : ℕ, 0 < p → q ≤ p → ∀ b : ℕ, δ * p ≤ (b : ℝ) →
      K * p ^ 5 < (b : ℝ) ^ 6 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (K / δ ^ 6)
  refine ⟨q, ?_⟩
  intro p hp hqp b hb
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hK : K < p * δ ^ 6 :=
    (div_lt_iff₀ (by positivity : 0 < δ ^ 6)).mp (hq.trans_le (by exact_mod_cast hqp))
  calc
    K * p ^ 5 < (p * δ ^ 6) * p ^ 5 := mul_lt_mul_of_pos_right hK (by positivity)
    _ = (δ * p) ^ 6 := by ring
    _ ≤ (b : ℝ) ^ 6 := pow_le_pow_left₀ (by positivity) hb _

/-- The cap-two bound is one, independent even of the degree bound. -/
lemma packing_two (triple : H1) (k d : ℕ) (hk : k ≤ 2) :
    ∀ δ : ℝ, 0 < δ →
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ A : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k A →
          ∀ S : Finset (MvPolynomial (Fin 2) (ZMod p)),
            (S : Set (MvPolynomial (Fin 2) (ZMod p))).Pairwise (fun F G ↦ ¬ Associated F G) →
            (∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d ∧
              ∃ B ⊆ A, δ * p ≤ (B.card : ℝ) ∧ ∀ a ∈ B, MvPolynomial.eval a F = 0) →
            S.card ≤ 1 := by
  obtain ⟨K, p₀, hK⟩ := triple d
  intro δ hδ
  obtain ⟨q, hq⟩ := threshold δ K hδ
  refine ⟨max p₀ q, ?_⟩
  intro p _ hp A hA S hpair hrich
  have hlarge := hq p (Fact.out : p.Prime).pos ((le_max_right _ _).trans hp)
  apply Finset.card_le_one.mpr
  intro F hF G hG
  by_contra hne
  obtain ⟨hf, hdf, B, hB, hb, hvanB⟩ := hrich F hF
  obtain ⟨hg, hdg, C, hC, hc, hvanC⟩ := hrich G hG
  obtain ⟨s, hs, hsize, hcol⟩ := hK p ((le_max_left _ _).trans hp)
    F G hf hg hdf hdg (hpair hF hG hne) B C hvanB hvanC (hlarge _ hb) (hlarge _ hc)
  obtain ⟨t, ht, htcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ s.card by omega)
  exact hA t (ht.trans (hs.trans (Finset.union_subset hB hC))) htcard
    (hcol.subset (Finset.coe_subset.mpr ht))

theorem main : H1 → H2 →
    OMA.R_Green68_green_68_variants_bounded_intersection_R1.H2 := by
  classical
  intro triple many k d
  by_cases hk : k ≤ 2
  · exact ⟨1, packing_two triple k d hk⟩
  choose M hM using many k (by omega)
  let D := Finset.range (d + 1)
  refine ⟨∑ n ∈ D, M n, ?_⟩
  intro δ hδ
  let η (n : ℕ) := δ / ((M n : ℝ) + 1)
  have pos (n : ℕ) : 0 < η n := by unfold η; positivity
  choose q hq using fun n ↦ hM n (η n) (pos n)
  refine ⟨D.sup q, ?_⟩
  intro p _ hp A hA S hpair hrich
  have hmap : (S : Set (MvPolynomial (Fin 2) (ZMod p))).MapsTo MvPolynomial.totalDegree D :=
    fun F hF ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (hrich F hF).2.1)
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  apply Finset.sum_le_sum
  intro n hn
  by_contra! hbig
  obtain ⟨T, hT, ht⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hbig)
  have sub : T ⊆ S := hT.trans (Finset.filter_subset _ _)
  let L (F : MvPolynomial (Fin 2) (ZMod p)) := A.filter fun x ↦ MvPolynomial.eval x F = 0
  let m := ⌊η n * p⌋₊
  have hbudget : (T.card : ℝ) * m ≤ δ * p := by
    rw [ht, Nat.cast_succ]
    have hfloor : (m : ℝ) ≤ η n * p := Nat.floor_le (mul_nonneg (pos n).le (by positivity))
    calc
      _ ≤ ((M n : ℝ) + 1) * (η n * p) := mul_le_mul_of_nonneg_left hfloor (by positivity)
      _ = δ * p := by
        rw [← mul_assoc, show η n = δ / ((M n : ℝ) + 1) from rfl,
          mul_div_cancel₀ _ (by positivity)]
  have henough : ∀ F ∈ T, T.card * m ≤ (L F).card := by
    intro F hF
    obtain ⟨_, _, B, hB, hb, hvan⟩ := hrich F (sub hF)
    have hBL : B ⊆ L F := fun x hx ↦ Finset.mem_filter.mpr ⟨hB hx, hvan x hx⟩
    exact le_trans (by exact_mod_cast hbudget.trans hb) (Finset.card_le_card hBL)
  obtain ⟨B, hd, hb⟩ := thin T L m henough
  obtain ⟨s, hs, hsize, hcol⟩ := hq n p ((Finset.le_sup hn).trans hp) T ht
    (hpair.mono (Finset.coe_subset.mpr sub))
    (fun F hF ↦ ⟨(hrich F (sub hF)).1, (Finset.mem_filter.mp (hT hF)).2⟩)
    B hd (fun F hF ↦ ⟨(hb F hF).2, fun x hx ↦ (Finset.mem_filter.mp ((hb F hF).1 hx)).2⟩)
  apply hA s _ hsize hcol
  intro x hx
  obtain ⟨F, hF, hxF⟩ := Finset.mem_biUnion.mp (hs hx)
  exact (Finset.mem_filter.mp ((hb F hF).1 hxF)).1

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H2_R2
