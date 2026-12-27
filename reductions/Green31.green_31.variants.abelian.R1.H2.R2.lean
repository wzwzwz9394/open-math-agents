import OMAReductions.R_Green31_green_31_variants_abelian_R1

/-
# Truncating the pair-sum collision cost

For a sum with r unordered representations, use the cheaper
of two deletion schemes. Either forbid the union of each two
distinct pairs (four points by cancellation), or keep one
representative and forbid each other pair (two points).
At sampling probability one half these cost respectively
choose(r,2)/16 and (r-1)/4. Duplicated supports need only
be charged once, including in groups with two-torsion.

H1 asks for a carrier with small truncated cost. H2 is the
finite covering lemma suggested above. Both are explicit
obligations. We use finite_alteration and restricted_pairs
of @loris-olsem in the parent to pass from the cover to a
large subset with all unordered pair sums distinct.

Credit: @TheBeems
-/

namespace OMA.R_Green31_green_31_variants_abelian_R1_H2_R2
open OMA.R_Green31_green_31_variants_abelian_R1

/-- A large subset with linearly bounded truncated representation cost. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
    80 ^ 6 < Fintype.card G →
    (∀ (r : ℕ) (d : Fin r → ℕ), (∀ i, 2 ≤ d i) →
      Nonempty (G ≃+ ((i : Fin r) → ZMod (d i))) →
      2500 * (∏ i, ((d i + 1) / 2)) < Fintype.card G) →
    (∀ (K : Type) [Field K] [Fintype K] (f : K × K →+ G),
      Function.Injective f → 10000 * (Fintype.card K) ^ 2 < Fintype.card G) →
    ∃ V : Finset G,
    let r (s : G) := ((V.powersetCard 2).filter (fun u => u.sum id = s)).card
    let cost := ∑ s : G, min (Nat.choose (r s) 2) (4 * (r s - 1))
    Real.sqrt (Fintype.card G) ≤ 9 * (V.card : ℝ) ∧ cost ≤ 4 * V.card

/-- Cover every collision with a forbidden subset of its support. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (V : Finset G),
    let r (s : G) := ((V.powersetCard 2).filter (fun u => u.sum id = s)).card
    let cost := ∑ s : G, min (Nat.choose (r s) 2) (4 * (r s - 1))
    ∃ E : Finset (Finset G), (∀ e ∈ E, e.Nonempty ∧ e ⊆ V) ∧
      (∀ u ∈ V.powersetCard 2, ∀ v ∈ V.powersetCard 2, u ≠ v →
        u.sum id = v.sum id → ∃ e ∈ E, e ⊆ u ∪ v) ∧
      16 * (∑ e ∈ E, (1/2 : ℝ)^e.card) ≤ (cost : ℝ)

theorem main : H1 → H2 → OMA.R_Green31_green_31_variants_abelian_R1.H2 := by
  intro carrier cover G _ _ _ hn hd hf
  obtain ⟨V,hV,small⟩ := carrier G hn hd hf
  obtain ⟨E,hE,hit,weight⟩ := cover G V
  obtain ⟨S,sub,avoid,raw⟩ :=
    finite_alteration V E hE (1/2 : ℝ) (by norm_num) (by norm_num)
  have large : (V.card : ℝ) / 4 ≤ (S.card : ℝ) := by
    have small' := (Nat.cast_le (α := ℝ)).mpr small
    rw [Nat.cast_mul,Nat.cast_ofNat] at small'
    linarith only [small',weight,raw]
  have inj : Set.InjOn (fun u : Finset G => u.sum id)
      (S.powersetCard 2 : Set (Finset G)) := by
    intro u hu v hv eq
    obtain ⟨huS,huc⟩ := Finset.mem_powersetCard.mp hu
    obtain ⟨hvS,hvc⟩ := Finset.mem_powersetCard.mp hv
    by_contra ne
    obtain ⟨e,he,inside⟩ := hit u (Finset.mem_powersetCard.mpr ⟨huS.trans sub,huc⟩)
      v (Finset.mem_powersetCard.mpr ⟨hvS.trans sub,hvc⟩) ne eq
    exact avoid e he (inside.trans (Finset.union_subset huS hvS))
  have off : (S.offDiag.image (fun z => z.1 + z.2)).card = Nat.choose S.card 2 := by
    rw [← restricted_pairs, Finset.card_image_of_injOn inj, Finset.card_powersetCard]
  refine ⟨S,?_⟩
  rw [off]
  linarith only [large,hV,Nat.cast_nonneg (α := ℝ) V.card]

end OMA.R_Green31_green_31_variants_abelian_R1_H2_R2
