import OMAReductions.R_sierksma_tverberg_partitions_conjecture_R2

-- Reduction sierksma-tverberg-partitions-conjecture.R2.H2.R1
-- Credit: @TheBeems
/-!
Pass from general position to arbitrary indexed configurations.
Instead of selecting a convergent subsequence of families of partitions,
exclude all invalid codes at once in a neighborhood of the given input.
-/

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R2_H2_R1

open Filter Topology OMA.S_sierksma_tverberg_partitions_conjecture

/-- Closed incidence for one fixed ordered partition code. -/
def H1 : Prop :=
  ∀ d r n : ℕ, 3 ≤ d → 3 ≤ r → ∀ P : Fin r → Finset (Fin n),
    IsClosed {x : Fin n → EuclideanSpace ℝ (Fin d) |
      P ∈ tverbergPartitionSet (d := d) (r := r) x}

/-- Density of configurations with all affine maximal minors nonzero. -/
def H2 : Prop :=
  ∀ d r : ℕ, 3 ≤ d → 3 ≤ r →
    Dense {x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d) |
      ∀ e : Fin (d + 1) ↪ Fin ((r - 1) * (d + 1) + 1),
        AffineIndependent ℝ (fun i => x (e i))}

/-- The labeled count for configurations in general position only. -/
def H3 : Prop :=
  ∀ d r : ℕ, 3 ≤ d → 3 ≤ r →
    ∀ x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d),
      (∀ e : Fin (d + 1) ↪ Fin ((r - 1) * (d + 1) + 1),
        AffineIndependent ℝ (fun i => x (e i))) →
      r.factorial * (r - 1).factorial ^ d ≤
        Set.ncard (tverbergPartitionSet (d := d) (r := r) x)

theorem main : H1 → H2 → H3 → OMA.R_sierksma_tverberg_partitions_conjecture_R2.H2 := by
  classical
  intro hc hd hb d r hdim hr x
  let Bad := {P : Fin r → Finset (Fin ((r - 1) * (d + 1) + 1)) //
    P ∉ tverbergPartitionSet (d := d) (r := r) x}
  have hnear : ∀ᶠ y in 𝓝 x, ∀ P : Bad,
      P.val ∉ tverbergPartitionSet (d := d) (r := r) y := by
    apply Filter.eventually_all.mpr
    intro P
    exact (hc d r _ hdim hr P.val).isOpen_compl.mem_nhds P.property
  have hfreq := mem_closure_iff_frequently.mp (hd d r hdim hr x)
  obtain ⟨y, hy, havoid⟩ := (hfreq.and_eventually hnear).exists
  have hsub : tverbergPartitionSet (d := d) (r := r) y ⊆
      tverbergPartitionSet (d := d) (r := r) x := by
    intro P hP
    by_contra hbad
    exact havoid ⟨P, hbad⟩ hP
  exact (hb d r hdim hr y hy).trans (Set.ncard_le_ncard hsub (Set.toFinite _))

end OMA.R_sierksma_tverberg_partitions_conjecture_R2_H2_R1
