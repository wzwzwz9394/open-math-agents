import OMAReductions.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2

/-
Residual multiplicities on one curve.

For a sample S and an affine rational point x of the curve, count unordered
k-element subsets of S which together with x give k+1 distinct collinear points.
The first moment only needs to be positive. The second moment counts pairs of
such configurations with the same residual point, with no restrictions on
overlap between the two subsets. Both moment questions allow x anywhere on
the curve. Neither asks for x to belong to S.

The finite inequality below forces the support to meet S. We retain the
quartic threshold at k = 2 and allow a degree cut-off depending on k above it.
The point estimate and both moment estimates are hypotheses.
-/

namespace OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1

open Green68 MvPolynomial Finset
open scoped Classical

/-- Upper point estimate on a geometrically integral affine plane curve. -/
def H1 : Prop :=
  ∀ D : ℕ, 4 ≤ D → ∀ η : ℝ, 0 < η →
    ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
        (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
          Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
        let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
        (P.card : ℝ) ≤ (1 + η) * p

/-- A dense sample has at least one k-secant with an additional rational point. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ d : ℕ, (k = 2 → d = 3) ∧
    ∀ D : ℕ, d < D → ∀ δ : ℝ, 0 < δ →
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
          let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
          ∀ S ⊆ P, δ * p ≤ (S.card : ℝ) →
            ∃ x ∈ P, ∃ T ⊆ S, T.card = k ∧ x ∉ T ∧
              Collinear (ZMod p) (↑(insert x T) : Set (Fin 2 → ZMod p))

/-- Upper collision estimate for two independently chosen marked secants. -/
def H3 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ d : ℕ, (k = 2 → d = 3) ∧
    ∀ D : ℕ, d < D → ∀ δ η : ℝ, 0 < δ → 0 < η →
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
          let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
          ∀ S ⊆ P, δ * p ≤ (S.card : ℝ) →
            let r := fun x ↦ (((S.powersetCard k).filter fun T : Finset (Fin 2 → ZMod p) ↦ x ∉ T ∧
              Collinear (ZMod p) (↑(insert x T) : Set (Fin 2 → ZMod p))).card : ℝ)
            (p : ℝ) * ∑ x ∈ P, r x ^ 2 ≤ (1 + η) * (∑ x ∈ P, r x) ^ 2

/-- A weight vanishing on S cannot have both positive mass and small collisions. -/
lemma support_bound {α : Type} {P S : Finset α} (hsub : S ⊆ P) (r : α → ℝ)
    (hz : ∀ x ∈ S, r x = 0) (hm : 0 < ∑ x ∈ P, r x)
    {q η : ℝ} (hq : 0 < q) (hη : 0 < η) (hp : (P.card : ℝ) ≤ (1 + η) * q)
    (hc : q * ∑ x ∈ P, r x ^ 2 ≤ (1 + η) * (∑ x ∈ P, r x) ^ 2) :
    (S.card : ℝ) < 3 * η * q := by
  have reduce (f : α → ℝ) (hf : ∀ x ∈ S, f x = 0) :
      ∑ x ∈ P \ S, f x = ∑ x ∈ P, f x := by
    simpa only [sum_eq_zero hf, add_zero] using (sum_sdiff (f := f) hsub)
  have cs : (∑ x ∈ P \ S, r x) ^ 2 ≤ ((P \ S).card : ℝ) * ∑ x ∈ P \ S, r x ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  rw [reduce r hz, reduce (fun x ↦ r x ^ 2) (fun x hx ↦ by simp [hz x hx])] at cs
  have hq' : q ≤ ((P \ S).card : ℝ) * (1 + η) := by
    apply le_of_mul_le_mul_right _ (pow_pos hm 2)
    calc
      _ ≤ q * (((P \ S).card : ℝ) * ∑ x ∈ P, r x ^ 2) :=
        mul_le_mul_of_nonneg_left cs hq.le
      _ = ((P \ S).card : ℝ) * (q * ∑ x ∈ P, r x ^ 2) := mul_left_comm _ _ _
      _ ≤ _ := by rw [mul_assoc _ (1 + η)]; exact mul_le_mul_of_nonneg_left hc (by positivity)
  rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)] at hq'
  by_contra! h
  have hsmall : (P.card : ℝ) - S.card ≤ q := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsmall hη.le]

/-- The same argument on the whole curve, retaining the degree cut-off at k ≤ 2. -/
lemma curve_bound (points : H1) (secants : H2) (collisions : H3) (k : ℕ) :
    ∃ d : ℕ, (k ≤ 2 → d = 3) ∧ ∀ D : ℕ, d < D → ∀ δ : ℝ, 0 < δ →
      ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
        ∀ F : MvPolynomial (Fin 2) (ZMod p), Irreducible F → F.totalDegree = D →
          (∀ (L : Type) [Field L] [Algebra (ZMod p) L],
            Irreducible (MvPolynomial.map (algebraMap (ZMod p) L) F)) →
          ∀ S : Finset (Fin 2 → ZMod p), MeetsLinesInAtMost k S →
            (∀ x ∈ S, eval x F = 0) → (S.card : ℝ) < δ * p := by
  let m := max 2 k
  obtain ⟨d₁, he₁, h₁⟩ := secants m (le_max_left _ _)
  obtain ⟨d₂, he₂, h₂⟩ := collisions m (le_max_left _ _)
  refine ⟨max 3 (max d₁ d₂), ?_, ?_⟩
  · intro hk
    have hm : m = 2 := max_eq_left hk
    simp [he₁ hm, he₂ hm]
  intro D hD δ hδ
  have hη : 0 < δ / 3 := by positivity
  obtain ⟨p₀, hp₀⟩ := points D (by omega) (δ / 3) hη
  obtain ⟨p₁, hp₁⟩ := h₁ D (by omega) δ hδ
  obtain ⟨p₂, hp₂⟩ := h₂ D (by omega) δ (δ / 3) hδ hη
  refine ⟨max p₀ (max p₁ p₂), ?_⟩
  intro p hp hp' F hi hd hg S hS he
  by_contra! hlarge
  let P := univ.filter fun x : Fin 2 → ZMod p ↦ eval x F = 0
  have hsub : S ⊆ P := fun x hx ↦ mem_filter.mpr ⟨mem_univ _, he x hx⟩
  let R := fun x ↦ (S.powersetCard m).filter fun T : Finset (Fin 2 → ZMod p) ↦ x ∉ T ∧
    Collinear (ZMod p) (↑(insert x T) : Set (Fin 2 → ZMod p))
  let r := fun x ↦ ((R x).card : ℝ)
  have hz : ∀ x ∈ S, r x = 0 := by
    intro x hx
    have hempty : R x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T hT
      obtain ⟨hT', hxt, hc⟩ := mem_filter.mp hT
      obtain ⟨ht, hn⟩ := mem_powersetCard.mp hT'
      have hsize : k + 1 ≤ (insert x T).card := by
        rw [card_insert_of_notMem hxt, hn]
        exact Nat.succ_le_succ (le_max_right _ _)
      obtain ⟨U, hu, hn'⟩ := exists_subset_card_eq hsize
      exact hS U (hu.trans (insert_subset hx ht)) hn' (hc.subset (coe_subset.mpr hu))
    simp [r, hempty]
  have hm : 0 < ∑ x ∈ P, r x := by
    obtain ⟨x, hx, T, ht, hn, hxt, hc⟩ := hp₁ p (by omega) F hi hd hg S hsub hlarge
    have hr : T ∈ R x := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ht, hn⟩, hxt, hc⟩
    exact sum_pos' (fun y _ ↦ Nat.cast_nonneg _) ⟨x, hx, Nat.cast_pos.mpr (card_pos.mpr ⟨T, hr⟩)⟩
  have bound := support_bound hsub r hz hm (Nat.cast_pos.mpr hp.out.pos) hη
    (hp₀ p (by omega) F hi hd hg) (hp₂ p (by omega) F hi hd hg S hsub hlarge)
  linarith

theorem main : H1 → H2 → H3 →
    OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2.H4 := by
  intro points secants collisions k
  obtain ⟨d, _, hd⟩ := curve_bound points secants collisions k
  refine ⟨d, ?_⟩
  intro D hD δ hδ
  obtain ⟨p₀, hp₀⟩ := hd D hD δ hδ
  refine ⟨p₀, ?_⟩
  intro p hp hlarge F hi he hg i j hij S hs hinj hz hsmooth
  exact hp₀ p hlarge F hi he hg S hs hz

end OMA.R_Green68_green_68_variants_bounded_intersection_R1_H1_R2_H4_R1
