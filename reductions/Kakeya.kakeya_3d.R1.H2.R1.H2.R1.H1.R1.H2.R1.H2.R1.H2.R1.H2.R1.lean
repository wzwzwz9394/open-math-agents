import OMAReductions.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Kakeya.kakeya_3d.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Fine-scale direction-sparse versus direction-rich split of the broad plany non-sticky core

Put `s = δ ^ (1 - τ)`. The split is by the number of tubes of the family whose direction is within
`s` of a given direction.

- `H1`: sparse case. If every subfamily has a tube with at most `δ ^ (-ξ)` directions of the subfamily
  within `s`, and the multiplicity is constant up to a factor `2`, then the estimate at all exponents
  above `ε` gives every exponent above `(1 - τ) * ε + ξ`. Proof: pass to `s`-separated directions and
  fatten the shadings to scale `s`. The multiplicity does not drop, so the estimate at scale `s` bounds it.
- `H2`: rich case, the remaining open core of Wang-Zahl, arXiv:2502.17655. It is the parent
  statement with one more hypothesis: every tube has more than `δ ^ (-ξ)` tubes of the family with
  direction within `s`. The prover selects `τ ∈ (0, 1)` and `ξ < τ * ε`.
- `main`: takes a maximal subfamily that is rich at scale `s` (`peel`). The rest of the family is
  sparse. The part with half of the shaded mass is cut to points where it has a quarter of the
  multiplicity (`slice`). This keeps broadness up to a factor `4` and makes the multiplicity constant again.
-/

namespace OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open MeasureTheory Metric Module
open OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1 (pat_ex mem_pat mass_pat cut
  small_pow mass_real fin_facts tube_vol)

/-- Sparse case: few tubes with direction within `δ ^ (1 - τ)`, in every subfamily. -/
def H1 : Prop :=
  let Q (ε : ℝ) (b : ℝ → Finset (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) → Prop) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ u (V : Finset (EuclideanSpace ℝ (Fin 3))) (a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) Y,
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      b δ V Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → (∀ ε' : ℝ, ε < ε' → Q ε' fun _ _ _ => True) →
  ∀ τ : ℝ, 0 < τ → τ < 1 → ∀ ξ : ℝ, 0 < ξ → ∀ ε₂ : ℝ, (1 - τ) * ε + ξ < ε₂ →
    Q ε₂ fun δ V Y =>
      (∀ U ⊆ V, U.Nonempty → ∃ v ∈ U,
        ({w | w ∈ U ∧ ‖w - v‖ ≤ δ ^ (1 - τ)}.ncard : ℝ) ≤ δ ^ (-ξ)) ∧
      (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v,
        μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)

/-- Rich case (open core): the parent statement, and each tube has more than `δ ^ (-ξ)` tubes of the
family with direction within `δ ^ (1 - τ)`. -/
def H2 : Prop :=
  let Q (ε : ℝ) (b : ℝ → Finset (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) → Prop) : Prop :=
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ < δ₀ →
    ∀ u (V : Finset (EuclideanSpace ℝ (Fin 3))) a Y,
      ‖u‖ = 1 →
      (∀ v ∈ V, ‖v‖ = 1 ∧ v ∈ closedBall u (1 / 10 : ℝ)) →
      (∀ v ∈ V, ∀ w ∈ V, v ≠ w → δ ≤ ‖v - w‖) →
      (∀ v ∈ V, a v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) →
      (∀ v ∈ V, MeasurableSet (Y v) ∧ Y v ⊆ thickening δ (affineSegment ℝ (a v) (a v + v))) →
      ENNReal.ofReal (δ ^ η * (V.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ V, volume (Y v) →
      b δ V a Y → ENNReal.ofReal (δ ^ ε * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v)
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ ε' : ℝ, ε < ε' → Q ε' fun _ _ _ _ => True) →
  ∀ ζ : ℝ, 0 < ζ →
  ∃ σ τ ξ ε₁ : ℝ, (0 < σ ∧ σ ≤ 1) ∧ (0 < τ ∧ τ < 1) ∧ (0 < ξ ∧ ξ < τ * ε) ∧ (0 < ε₁ ∧ ε₁ < ε) ∧
  ∀ κ : ℝ, 0 < κ → ∀ θ : ℝ, 0 < θ →
    Q ε₁ fun δ V a Y =>
      (∃ j : ℕ, δ ≤ (1 / 2 : ℝ) ^ j ∧ ∀ v ∈ V,
        ({w | w ∈ V ∧ ‖w - v‖ ≤ (1 / 2) ^ j ∧ ‖a w - a v‖ ≤ (1 / 2) ^ j}.ncard : ℝ) ≤
          δ ^ ζ * ((1 / 2) ^ j / δ) ^ 2) ∧
      (∃ n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), Measurable n ∧ (∀ x, ‖n x‖ = 1) ∧ ∀ v ∈ V, ∀ x ∈ Y v, |inner ℝ v (n x)| ≤ δ ^ κ) ∧
      (∀ x w (ρ : ℝ), δ ≤ ρ → ρ ≤ 1 →
        ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
          δ ^ (-(σ * θ)) * ρ ^ θ * ({v | v ∈ V ∧ x ∈ Y v}.ncard : ℝ)) ∧
      (∃ μ : ℝ, 0 < μ ∧ ∀ v ∈ V, ∀ x ∈ Y v,
        μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ) ∧
      (∀ v ∈ V, δ ^ (-ξ) < ({w | w ∈ V ∧ ‖w - v‖ ≤ δ ^ (1 - τ)}.ncard : ℝ))

theorem fin_sep (V : Finset (EuclideanSpace ℝ (Fin 3))) (p : EuclideanSpace ℝ (Fin 3) → Prop) : {w | w ∈ V ∧ p w}.Finite :=
  V.finite_toSet.subset fun _ h => h.1

open Classical in
/-- Largest subfamily in which every tube has more than `K` close directions; the rest is sparse. -/
theorem peel (V : Finset (EuclideanSpace ℝ (Fin 3))) (K s : ℝ) : ∃ R ⊆ V,
    (∀ v ∈ R, K < ({w | w ∈ R ∧ ‖w - v‖ ≤ s}.ncard : ℝ)) ∧
    ∀ U ⊆ V, (∀ v ∈ U, v ∉ R) → U.Nonempty → ∃ v ∈ U, ({w | w ∈ U ∧ ‖w - v‖ ≤ s}.ncard : ℝ) ≤ K := by
  obtain ⟨R, hR, hmax⟩ := Finset.exists_max_image
    (V.powerset.filter fun R => ∀ v ∈ R, K < ({w | w ∈ R ∧ ‖w - v‖ ≤ s}.ncard : ℝ))
    Finset.card ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hR
  refine ⟨R, hR.1, hR.2, fun U hU hd hne => ?_⟩
  by_contra hcon
  push Not at hcon
  have hmem : R ∪ U ∈ V.powerset.filter fun R => ∀ v ∈ R, K < ({w | w ∈ R ∧ ‖w - v‖ ≤ s}.ncard : ℝ) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset hR.1 hU, fun v hv => ?_⟩
    rcases Finset.mem_union.mp hv with h | h
    · refine (hR.2 v h).trans_le (Nat.cast_le.mpr (Set.ncard_le_ncard (fun w hw => ?_) (fin_sep _ _)))
      exact ⟨Finset.mem_union_left _ hw.1, hw.2⟩
    · refine (hcon v h).trans_le (Nat.cast_le.mpr (Set.ncard_le_ncard (fun w hw => ?_) (fin_sep _ _)))
      exact ⟨Finset.mem_union_right _ hw.1, hw.2⟩
  have h1 := hmax _ hmem
  have h2 : Disjoint R U := Finset.disjoint_right.mpr hd
  rw [Finset.card_union_of_disjoint h2] at h1
  have := hne.card_pos
  omega

open Classical in
/-- Cut a subfamily with half of the mass to points where it has a quarter of the multiplicity. -/
theorem slice (V U : Finset (EuclideanSpace ℝ (Fin 3))) (Y : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3))) (hUV : U ⊆ V)
    (hm : ∀ v ∈ V, MeasurableSet (Y v)) (hf : ∀ v ∈ V, volume (Y v) ≠ ⊤) {μ : ℝ} (hμ : 0 < μ)
    (hc : ∀ v ∈ V, ∀ x ∈ Y v,
      μ ≤ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ∧ ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 2 * μ)
    (hU : ∑ v ∈ V, volume.real (Y v) ≤ 2 * ∑ v ∈ U, volume.real (Y v)) :
    ∃ Z : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) ∧ (∀ v ∈ V, MeasurableSet (Z v)) ∧
      ∑ v ∈ V, volume.real (Y v) ≤ 12 * ∑ v ∈ U, volume.real (Z v) ∧
      (∃ ν : ℝ, 0 < ν ∧ ∀ v ∈ U, ∀ x ∈ Z v,
        ν ≤ ({w | w ∈ U ∧ x ∈ Z w}.ncard : ℝ) ∧ ({w | w ∈ U ∧ x ∈ Z w}.ncard : ℝ) ≤ 2 * ν) ∧
      ∀ v ∈ U, ∀ x ∈ Z v,
        ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) ≤ 4 * ({w | w ∈ U ∧ x ∈ Z w}.ncard : ℝ) := by
  set S0 : Finset (Finset (EuclideanSpace ℝ (Fin 3))) := V.powerset.filter fun P => P.Nonempty with hS0
  let m : Finset (EuclideanSpace ℝ (Fin 3)) → ℝ := fun P => volume.real {x | Classical.choose pat_ex V Y x = P}
  let k : Finset (EuclideanSpace ℝ (Fin 3)) → ℝ := fun P => ((P.filter fun v => v ∈ U).card : ℝ)
  have hm0 : ∀ P, 0 ≤ m P := fun P => measureReal_nonneg
  have hcard : ∀ x, ({w | w ∈ V ∧ x ∈ Y w}.ncard : ℝ) = ((Classical.choose pat_ex V Y x).card : ℝ) := by
    intro x
    have : {w | w ∈ V ∧ x ∈ Y w} = ↑(Classical.choose pat_ex V Y x) := by
      ext z; simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_pat]
    rw [this, Set.ncard_coe_finset]
  have hmz : ∀ P ∈ S0, m P ≠ 0 → μ ≤ (P.card : ℝ) ∧ (P.card : ℝ) ≤ 2 * μ := by
    intro P hP h0
    obtain ⟨x, hx⟩ : {x | Classical.choose pat_ex V Y x = P}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      exact h0 (by simp only [m, hne, measureReal_empty])
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hP).2
    have hx' : Classical.choose pat_ex V Y x = P := hx
    rw [← hx', mem_pat] at hv
    have := hc v hv.1 x hv.2
    rwa [hcard, hx'] at this
  have e1 := mass_pat V Y hm hf
  obtain ⟨Z0, _, _, hZ0i, hZ0s⟩ := cut V Y hm hf fun v _ => v ∈ U
  have e2 : ∑ v ∈ U, volume.real (Y v) ≤ ∑ P ∈ S0, m P * k P := by
    have hZ0s' : ∑ v ∈ V, volume.real (Z0 v) = ∑ P ∈ S0, m P * k P := by convert hZ0s
    refine le_trans ?_ (le_of_eq hZ0s')
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun v hv => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg hUV fun _ _ _ => measureReal_nonneg)
    congr 1
    ext x
    rw [hZ0i v (hUV hv) x]
    exact ⟨fun h => ⟨h, hv⟩, fun h => h.1⟩
  let G : ℕ → EuclideanSpace ℝ (Fin 3) → Finset (EuclideanSpace ℝ (Fin 3)) → Prop := fun i v P => v ∈ U ∧ ((P.card : ℝ) ≤ 4 * k P ∧
    2 ^ i * (μ / 4) ≤ k P ∧ k P ≤ 2 * (2 ^ i * (μ / 4)))
  choose Z hZY hZm hZi hZs using fun i => cut V Y hm hf (G i)
  have e3 : ∀ P ∈ S0, m P * k P ≤ 1 / 4 * (m P * P.card) +
      ∑ i ∈ Finset.range 3, m P * ((P.filter fun v => G i v P).card : ℝ) := by
    intro P hP
    have hnn : ∀ i ∈ Finset.range 3, 0 ≤ m P * ((P.filter fun v => G i v P).card : ℝ) :=
      fun i _ => mul_nonneg (hm0 P) (Nat.cast_nonneg _)
    by_cases h0 : m P = 0
    · simp [h0]
    obtain ⟨c1, c2⟩ := hmz P hP h0
    by_cases h4 : (P.card : ℝ) ≤ 4 * k P
    · have hk2 : k P ≤ 2 * μ :=
        le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _)) c2
      have hone : ∃ i ∈ Finset.range 3, 2 ^ i * (μ / 4) ≤ k P ∧ k P ≤ 2 * (2 ^ i * (μ / 4)) := by
        rcases le_total (k P) (μ / 2) with h | h
        · exact ⟨0, by simp, by norm_num; linarith, by norm_num; linarith⟩
        rcases le_total (k P) μ with h' | h'
        · exact ⟨1, by simp, by norm_num; linarith, by norm_num; linarith⟩
        · exact ⟨2, by simp, by norm_num; linarith, by norm_num; linarith⟩
      obtain ⟨i, hi, hi2⟩ := hone
      have e : (P.filter fun v => G i v P) = P.filter fun v => v ∈ U :=
        Finset.filter_congr fun v _ => ⟨fun h => h.1, fun h => ⟨h, h4, hi2⟩⟩
      have h5 := Finset.single_le_sum hnn hi
      rw [e] at h5
      have h6 : 0 ≤ 1 / 4 * (m P * P.card) :=
        mul_nonneg (by norm_num) (mul_nonneg (hm0 P) (Nat.cast_nonneg _))
      exact h5.trans (le_add_of_nonneg_left h6)
    · have h7 := mul_le_mul_of_nonneg_left (not_le.mp h4).le (hm0 P)
      have h8 := Finset.sum_nonneg hnn
      linarith
  have e4 := Finset.sum_le_sum e3
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at e4
  have hZU : ∀ i, ∑ P ∈ S0, m P * ((P.filter fun v => G i v P).card : ℝ) =
      ∑ v ∈ U, volume.real (Z i v) := by
    intro i
    have h1 : ∑ v ∈ V, volume.real (Z i v) = ∑ P ∈ S0, m P * ((P.filter fun v => G i v P).card : ℝ) := by
      convert hZs i
    rw [← h1]
    symm
    refine Finset.sum_subset hUV fun v hv hvU => ?_
    have : Z i v = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hvU ((hZi i v hv x).mp hx).2.1
    rw [this, measureReal_empty]
  simp only [hZU] at e4
  have e5 : ∑ v ∈ V, volume.real (Y v) = ∑ P ∈ S0, m P * (P.card : ℝ) := e1
  have hex : ∃ i ∈ Finset.range 3, ∑ v ∈ V, volume.real (Y v) ≤ 12 * ∑ v ∈ U, volume.real (Z i v) := by
    by_contra hcon
    push Not at hcon
    have h0 := hcon 0 (by simp)
    have h1 := hcon 1 (by simp)
    have h2 := hcon 2 (by simp)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at e4
    rw [← e5] at e4
    linarith
  obtain ⟨i, _, hi⟩ := hex
  have hZc : ∀ v ∈ U, ∀ x ∈ Z i v, G i v (Classical.choose pat_ex V Y x) ∧
      ({w | w ∈ U ∧ x ∈ Z i w}.ncard : ℝ) = k (Classical.choose pat_ex V Y x) := by
    intro v hv x hx
    have hg := ((hZi i v (hUV hv) x).mp hx).2
    refine ⟨hg, ?_⟩
    have : {w | w ∈ U ∧ x ∈ Z i w} = ↑((Classical.choose pat_ex V Y x).filter fun v => v ∈ U) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_pat]
      exact ⟨fun h => ⟨⟨hUV h.1, hZY i z h.2⟩, h.1⟩,
        fun h => ⟨h.2, (hZi i z h.1.1 x).mpr ⟨h.1.2, h.2, hg.2⟩⟩⟩
    rw [this, Set.ncard_coe_finset]
  refine ⟨Z i, hZY i, hZm i, hi, ⟨2 ^ i * (μ / 4), by positivity, fun v hv x hx => ?_⟩,
    fun v hv x hx => ?_⟩
  · obtain ⟨hg, h⟩ := hZc v hv x hx
    rw [h]; exact hg.2.2
  · obtain ⟨hg, h⟩ := hZc v hv x hx
    rw [h, hcard]; exact hg.2.1

open Classical in
theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 ε hε hε2 hall ζ hζ
  obtain ⟨σ, τ, ξ, e1, ⟨hσ, hσ1⟩, ⟨hτ, hτ1⟩, ⟨hξ, hξ1⟩, ⟨he1, he1'⟩, hrich⟩ := h2 ε hε hε2 hall ζ hζ
  obtain ⟨e2, he2, he2'⟩ : ∃ e2, (1 - τ) * ε + ξ < e2 ∧ e2 < ε := exists_between (by linarith)
  have hsp := h1 ε hε (fun ε' hε' => by
    obtain ⟨η, hη, d, hd, G⟩ := hall ε' hε'
    exact ⟨η, hη, d, hd, fun δ hδ hlt u V a Y g1 g2 g3 g4 g5 g6 _ =>
      G δ hδ hlt u V a Y g1 g2 g3 g4 g5 g6 trivial⟩) τ hτ hτ1 ξ hξ e2 he2
  obtain ⟨e0, he0⟩ : ∃ e0, e0 = max e1 e2 := ⟨_, rfl⟩
  have h01 : e1 ≤ e0 := he0 ▸ le_max_left _ _
  have h02 : e2 ≤ e0 := he0 ▸ le_max_right _ _
  have h0ε : e0 < ε := he0 ▸ max_lt he1' he2'
  refine ⟨σ / 2, by linarith, by linarith, (e0 + ε) / 2, by linarith, by linarith, ?_⟩
  intro κ hκ θ hθ
  obtain ⟨η1, hη1, d1, hd1, G1⟩ := hsp
  obtain ⟨η2, hη2, d2, hd2, G2⟩ := hrich κ hκ θ hθ
  obtain ⟨η, hη, hηa, hηb, hηc⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η1 / 2 ∧ η ≤ η2 / 2 ∧ η ≤ (ε - e0) / 4 :=
    ⟨min (η1 / 2) (min (η2 / 2) ((ε - e0) / 4)), by
      refine lt_min (by linarith) (lt_min (by linarith) (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨d3, hd3, G3⟩ := small_pow (c := η) (K := 160) hη (by norm_num)
  obtain ⟨d4, hd4, G4⟩ := small_pow (c := σ / 2 * θ) (K := 4) (by positivity) (by norm_num)
  refine ⟨η, hη, min 1 (min (min d1 d2) (min d3 d4)), by positivity, ?_⟩
  intro δ hδ hlt u V a Y hu hV hsep ha hY hM ⟨hns, ⟨n, hn, hn1, hpl⟩, hbr, ⟨μ, hμ, hc⟩⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨hδ1, ⟨hl1, hl2⟩, hl3, hl4⟩ := hlt
  have g3 := G3 δ hδ hl3
  have g4 := G4 δ hδ hl4
  obtain ⟨hf, _⟩ := fin_facts hδ hδ1.le (fun v hv => (hV v hv).1) hY
  have hm : ∀ v ∈ V, MeasurableSet (Y v) := fun v hv => (hY v hv).1
  rw [mass_real hf] at hM
  have hηp : 0 < δ ^ η := Real.rpow_pos_of_pos hδ _
  -- common final step for a subfamily with half of the mass
  have fin : ∀ U ⊆ V, ∑ v ∈ V, volume.real (Y v) ≤ 2 * ∑ v ∈ U, volume.real (Y v) → ∀ e' ≤ e0,
      ∀ Z : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) →
      ENNReal.ofReal (δ ^ e' * (U.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ U, Z v) →
      ENNReal.ofReal (δ ^ ((e0 + ε) / 2) * (V.card : ℝ) * δ ^ 2) ≤ volume (⋃ v ∈ V, Y v) := by
    intro U hUV hU e' he' Z hZY hfin
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hfin.trans (measure_mono
      (Set.iUnion₂_subset fun v hv => (hZY v).trans (Set.subset_biUnion_of_mem (u := Y) (hUV hv)))))
    have k1 : ∑ v ∈ U, volume.real (Y v) ≤ U.card * (80 * δ ^ 2) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun v hv => ?_
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (hY v (hUV hv)).2).trans (tube_vol _ _ (hV v (hUV hv)).1 hδ hδ1.le))
    have hd2 : 0 < δ ^ 2 := by positivity
    have k2 : δ ^ η * (V.card : ℝ) ≤ 160 * U.card := by
      refine le_of_mul_le_mul_right ?_ hd2
      linarith
    have k3 : δ ^ ((e0 + ε) / 2) ≤ δ ^ e' * (δ ^ η * δ ^ η) := by
      rw [← Real.rpow_add hδ, ← Real.rpow_add hδ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    have hep : 0 < δ ^ e' := Real.rpow_pos_of_pos hδ _
    refine mul_le_mul_of_nonneg_right ?_ hd2.le
    calc δ ^ ((e0 + ε) / 2) * (V.card : ℝ) ≤ δ ^ e' * (δ ^ η * δ ^ η) * V.card :=
          mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _)
      _ = δ ^ e' * (δ ^ η * (δ ^ η * V.card)) := by ring
      _ ≤ δ ^ e' * (δ ^ η * (160 * U.card)) := by gcongr
      _ = δ ^ e' * (U.card * (δ ^ η * 160)) := by ring
      _ ≤ δ ^ e' * (U.card * 1) := by gcongr
      _ = _ := by ring
  -- mass of the cut shadings
  have mass : ∀ U ⊆ V, ∀ η' : ℝ, η ≤ η' / 2 → ∀ Z : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)), (∀ v, Z v ⊆ Y v) →
      ∑ v ∈ V, volume.real (Y v) ≤ 12 * ∑ v ∈ U, volume.real (Z v) →
      ENNReal.ofReal (δ ^ η' * (U.card : ℝ) * δ ^ 2) ≤ ∑ v ∈ U, volume (Z v) := by
    intro U hUV η' hη' Z hZY hs
    rw [mass_real fun v hv => measure_ne_top_of_subset (hZY v) (hf v (hUV hv))]
    have k1 : δ ^ η' ≤ δ ^ η * δ ^ η := by
      rw [← Real.rpow_add hδ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    have k2 : (U.card : ℝ) ≤ V.card := Nat.cast_le.mpr (Finset.card_le_card hUV)
    have k3 : δ ^ η' * 12 ≤ δ ^ η := by nlinarith
    have k4 : δ ^ η' * 12 * (U.card : ℝ) * δ ^ 2 ≤ δ ^ η * V.card * δ ^ 2 := by gcongr
    linarith
  obtain ⟨R, hRV, hR, hP⟩ := peel V (δ ^ (-ξ)) (δ ^ (1 - τ))
  have hsplit : ∑ v ∈ V, volume.real (Y v) = ∑ v ∈ R, volume.real (Y v) +
      ∑ v ∈ V.filter (fun v => v ∉ R), volume.real (Y v) := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v => v ∈ R)]
    congr 2
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hRV h, h⟩⟩
  rcases le_total (∑ v ∈ V.filter (fun v => v ∉ R), volume.real (Y v)) (∑ v ∈ R, volume.real (Y v)) with h | h
  · have hU : ∑ v ∈ V, volume.real (Y v) ≤ 2 * ∑ v ∈ R, volume.real (Y v) := by linarith
    obtain ⟨Z, hZY, hZm, hZs, hZc, hZ4⟩ := slice V R Y hRV hm hf hμ hc hU
    refine fin R hRV hU e1 h01 Z hZY ?_
    refine G2 δ hδ hl2 u R a Z hu (fun v hv => hV v (hRV hv))
      (fun v hv w hw => hsep v (hRV hv) w (hRV hw)) (fun v hv => ha v (hRV hv))
      (fun v hv => ⟨hZm v (hRV hv), (hZY v).trans (hY v (hRV hv)).2⟩) (mass R hRV η2 hηb Z hZY hZs)
      ⟨?_, ⟨n, hn, hn1, fun v hv x hx => hpl v (hRV hv) x (hZY v hx)⟩, ?_, hZc, hR⟩
    · obtain ⟨j, hj, hj2⟩ := hns
      refine ⟨j, hj, fun v hv => le_trans (Nat.cast_le.mpr ?_) (hj2 v (hRV hv))⟩
      exact Set.ncard_le_ncard (fun w hw => ⟨hRV hw.1, hw.2⟩) (fin_sep _ _)
    · intro x w ρ hρ hρ1
      by_cases hx : ∃ v ∈ R, x ∈ Z v
      · obtain ⟨v, hv, hxv⟩ := hx
        have q1 : ({v | v ∈ R ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) ≤
            ({v | v ∈ V ∧ x ∈ Y v ∧ ‖v - w‖ ≤ ρ}.ncard : ℝ) :=
          Nat.cast_le.mpr (Set.ncard_le_ncard (fun w hw => ⟨hRV hw.1, hZY w hw.2.1, hw.2.2⟩) (fin_sep _ _))
        have q2 := hbr x w ρ hρ hρ1
        have q3 := hZ4 v hv x hxv
        have hρp : 0 ≤ ρ ^ θ := Real.rpow_nonneg (hδ.le.trans hρ) _
        have hp : 0 < δ ^ (-(σ / 2 * θ)) := Real.rpow_pos_of_pos hδ _
        have q4 : δ ^ (-(σ / 2 * θ)) * 4 ≤ δ ^ (-(σ * θ)) := by
          have e : δ ^ (-(σ / 2 * θ)) = δ ^ (-(σ * θ)) * δ ^ (σ / 2 * θ) := by
            rw [← Real.rpow_add hδ]; congr 1; ring
          have hp' : 0 < δ ^ (-(σ * θ)) := Real.rpow_pos_of_pos hδ _
          rw [e, mul_assoc]
          exact mul_le_of_le_one_right hp'.le g4
        refine q1.trans (q2.trans ?_)
        calc _ ≤ δ ^ (-(σ / 2 * θ)) * ρ ^ θ * (4 * ({w | w ∈ R ∧ x ∈ Z w}.ncard : ℝ)) :=
              mul_le_mul_of_nonneg_left q3 (mul_nonneg hp.le hρp)
          _ = δ ^ (-(σ / 2 * θ)) * 4 * (ρ ^ θ * ({w | w ∈ R ∧ x ∈ Z w}.ncard : ℝ)) := by ring
          _ ≤ δ ^ (-(σ * θ)) * (ρ ^ θ * ({w | w ∈ R ∧ x ∈ Z w}.ncard : ℝ)) :=
              mul_le_mul_of_nonneg_right q4 (mul_nonneg hρp (Nat.cast_nonneg _))
          _ = _ := by ring
      · have e : {v | v ∈ R ∧ x ∈ Z v ∧ ‖v - w‖ ≤ ρ} = ∅ :=
          Set.eq_empty_of_forall_notMem fun z hz => hx ⟨z, hz.1, hz.2.1⟩
        rw [e, Set.ncard_empty, Nat.cast_zero]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hδ.le _)
          (Real.rpow_nonneg (hδ.le.trans hρ) _)) (Nat.cast_nonneg _)
  · have hPV : V.filter (fun v => v ∉ R) ⊆ V := Finset.filter_subset _ _
    have hU : ∑ v ∈ V, volume.real (Y v) ≤ 2 * ∑ v ∈ V.filter (fun v => v ∉ R), volume.real (Y v) := by
      linarith
    obtain ⟨Z, hZY, hZm, hZs, hZc, _⟩ := slice V _ Y hPV hm hf hμ hc hU
    refine fin _ hPV hU e2 h02 Z hZY ?_
    exact G1 δ hδ hl1 u _ a Z hu (fun v hv => hV v (hPV hv))
      (fun v hv w hw => hsep v (hPV hv) w (hPV hw)) (fun v hv => ha v (hPV hv))
      (fun v hv => ⟨hZm v (hPV hv), (hZY v).trans (hY v (hPV hv)).2⟩) (mass _ hPV η1 hηa Z hZY hZs)
      ⟨fun U hU2 hne => hP U (hU2.trans hPV) (fun v hv => (Finset.mem_filter.mp (hU2 hv)).2) hne, hZc⟩

end OMA.R_Kakeya_kakeya_3d_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
