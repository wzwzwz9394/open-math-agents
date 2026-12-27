import OMAReductions.R_Erdos100_erdos_100_variants_strong_R2

namespace OMA.R_Erdos100_erdos_100_variants_strong_R2_H1_R1

open scoped EuclideanGeometry

-- Planar packing, independent of distance separation. Tile a bounding
-- square by cells of side 5k and pair off points within each cell.
def H1 : Prop :=
  ∀ (n : ℕ), 10000 ≤ n → ∀ B : Finset ℝ², n ≤ 2 * B.card →
    Metric.diam (B : Set ℝ²) ≤ (n : ℝ) →
    ∃ P : Finset (ℝ² × ℝ²), n ≤ 8 * P.card ∧
      (∀ e ∈ P, e.1 ∈ B ∧ e.2 ∈ B ∧ e.1 ≠ e.2 ∧
        dist e.1 e.2 < ((8 * Nat.sqrt n : ℕ) : ℝ)) ∧
      ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint ({e.1, e.2} : Set ℝ²) {f.1, f.2}

-- A sparse subset criterion. In a small-diameter configuration one can
-- retain half the points while breaking every large monochromatic matching
-- of short edges. The forbidden length may vary with the matching.
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card = n →
    Erdos100.DistancesSeparated A → ¬ Collinear ℝ (A : Set ℝ²) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    Metric.diam (A : Set ℝ²) < (n : ℝ) - 1 →
    ∃ B : Finset ℝ², B ⊆ A ∧ n ≤ 2 * B.card ∧
      ∀ r : ℝ, 0 < r → r < ((8 * Nat.sqrt n : ℕ) : ℝ) →
      ∀ M : Finset (ℝ² × ℝ²),
        (∀ e ∈ M, e.1 ∈ B ∧ e.2 ∈ B ∧ dist e.1 e.2 = r) →
        (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1, e.2} : Set ℝ²) {f.1, f.2}) →
        M.card ≤ Nat.sqrt n / 128

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R2.H1 := by
  intro pack sparse
  unfold OMA.R_Erdos100_erdos_100_variants_strong_R2.H1
  filter_upwards [sparse, Filter.eventually_ge_atTop 10000] with n hs hn
  intro A ha sep nc few
  by_contra! hd
  obtain ⟨B, sub, size, bound⟩ := hs A ha sep nc few hd
  have db : Metric.diam (B : Set ℝ²) ≤ (n : ℝ) := by
    apply le_trans (Metric.diam_mono (Finset.coe_subset.mpr sub) A.finite_toSet.isBounded)
    linarith
  obtain ⟨P, big, edges, matching⟩ := pack n hn B size db
  let c := fun e : ℝ² × ℝ² => ⌊dist e.1 e.2⌋₊
  have maps : ∀ e ∈ P, c e ∈ Finset.range (8 * Nat.sqrt n) := by
    intro e he
    exact Finset.mem_range.mpr ((Nat.floor_lt dist_nonneg).mpr (edges e he).2.2.2)
  have count : (Finset.range (8 * Nat.sqrt n)).card * (Nat.sqrt n / 128) < P.card := by
    rw [Finset.card_range]
    have h := Nat.mul_le_mul_left (Nat.sqrt n) (Nat.div_mul_le_self (Nat.sqrt n) 128)
    nlinarith [Nat.sqrt_le n]
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps count
  obtain ⟨a, ha'⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hi)
  obtain ⟨pa, ca⟩ := Finset.mem_filter.mp ha'
  obtain ⟨ax, ay, an, al⟩ := edges a pa
  apply hi.not_ge
  apply bound (dist a.1 a.2) (dist_pos.mpr an) al
  · intro e he
    obtain ⟨pe, ce⟩ := Finset.mem_filter.mp he
    obtain ⟨ex, ey, _, _⟩ := edges e pe
    refine ⟨ex, ey, ?_⟩
    by_contra ne
    have gap := sep e.1 e.2 a.1 a.2 (sub ex) (sub ey) (sub ax) (sub ay) ne
    have interval : ∀ b : ℝ² × ℝ², c b = i →
        (i : ℝ) ≤ dist b.1 b.2 ∧ dist b.1 b.2 < (i : ℝ) + 1 := by
      intro b hb
      rw [← hb]
      exact ⟨Nat.floor_le dist_nonneg, Nat.lt_floor_add_one _⟩
    apply (not_lt_of_ge gap)
    rw [abs_lt]
    constructor <;> linarith [interval e ce, interval a ca]
  · intro e he f hf
    exact matching e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1

end OMA.R_Erdos100_erdos_100_variants_strong_R2_H1_R1
