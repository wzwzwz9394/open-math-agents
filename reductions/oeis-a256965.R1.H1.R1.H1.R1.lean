import OMAReductions.R_oeis_a256965_R1_H1_R1
import Mathlib

/-!
# Splitting the projection approximation problem by rectifiability
Credit: @Zihanbubu. Source: https://oeis.org/A256965
Uses the projection bound of @MonMothma1ABY in the parent reduction.
Motivation: Kiderlen, https://hexagonmath.org/pdf/2612.01083v2, section 2,
and the Besicovitch projection theorem (https://arxiv.org/abs/0706.2646).
The two geometric inputs below are hypotheses. The maximal-measure
decomposition, compact exhaustion step and error accounting are proved.
-/

namespace OMA.R_oeis_a256965_R1_H1_R1_H1_R1
open Filter Finset OMA.S_oeis_a256965 MeasureTheory OMA.R_oeis_a256965_R1_H1_R1
open scoped Topology ENNReal NNReal

/-- Uniform approximation, only for compact sets lying on countably
many Lipschitz arcs. -/
def H1 : Prop :=
  ∀ K : Set P, IsCompact K → μH[1] K ≠ ∞ →
    (∃ A : Set (Set P), A.Countable ∧
      (∀ S ∈ A, ∃ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f ∧ S = f '' Set.Icc 0 1) ∧
      K ⊆ ⋃₀ A) →
    ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (a b : Fin n → P),
      (∑ i, dist (a i) (b i)) ≤ (μH[1] K).toReal + ε ∧
      ∀ w : P, ‖w‖ = 1 →
        volume (((fun x : P => inner ℝ w x) '' K) \
          ⋃ i, Set.uIcc (inner ℝ w (a i)) (inner ℝ w (b i))) ≤ ENNReal.ofReal ε

/-- Dense-direction consequence of the planar Besicovitch projection theorem. -/
def H2 : Prop :=
  ∀ E : Set P, MeasurableSet E → μH[1] E ≠ ∞ →
    (∀ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f →
      μH[1] (E ∩ f '' Set.Icc 0 1) = 0) →
    ∀ v : P, ‖v‖ = 1 → ∀ r : ℝ, 0 < r →
      ∃ w : P, ‖w‖ = 1 ∧ dist w v < r ∧ volume ((fun x : P => inner ℝ w x) '' E) = 0

/-- Countable maximization works for an arbitrary family of measurable sets.
No sigma-finiteness of the ambient measure is used. -/
lemma maximize (K : Set P) (μ : Measure P) (hk : MeasurableSet K) (hfin : μ K ≠ ∞)
    (F : Set P → Prop) (meas : ∀ S, F S → MeasurableSet S) :
    ∃ A : Set (Set P), A.Countable ∧ (∀ S ∈ A, F S) ∧
      ∀ S, F S → μ ((K \ ⋃₀ A) ∩ S) = 0 := by
  let V : Set ℝ≥0∞ := {x | ∃ B : Set (Set P), B.Countable ∧
    (∀ S ∈ B, F S) ∧ μ (K ∩ ⋃₀ B) = x}
  have vn : V.Nonempty :=
    ⟨_, ∅, Set.countable_empty, by simp, rfl⟩
  obtain ⟨u,_,hu,hmem⟩ := exists_seq_tendsto_sSup vn (OrderTop.bddAbove _)
  change ∀ n, ∃ B : Set (Set P), B.Countable ∧ (∀ S ∈ B, F S) ∧
    μ (K ∩ ⋃₀ B) = u n at hmem
  choose B ct good val using hmem
  let A := ⋃ n, B n
  have ca : A.Countable := Set.countable_iUnion ct
  have fa : ∀ S ∈ A, F S := by
    intro S hs
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hs
    exact good n S hn
  have ma : MeasurableSet (⋃₀ A) := MeasurableSet.sUnion ca fun s hs => meas s (fa s hs)
  have max : sSup V ≤ μ (K ∩ ⋃₀ A) := by
    apply le_of_tendsto hu
    filter_upwards with n
    rw [← val n]
    exact measure_mono (fun x hx => ⟨hx.1, Set.sUnion_mono (Set.subset_iUnion B n) hx.2⟩)
  refine ⟨A, ca, fa, ?_⟩
  intro S hs
  have extra : μ (K ∩ ⋃₀ insert S A) ≤ sSup V := by
    apply le_sSup
    refine ⟨insert S A, ca.insert S, ?_, rfl⟩
    intro T ht
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · exact hs
    · exact fa T ht
  have dis : Disjoint (K ∩ ⋃₀ A) ((K \ ⋃₀ A) ∩ S) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.1.2 h₁.2
  have me := (hk.diff ma).inter (meas S hs)
  have mfin : μ (K ∩ ⋃₀ A) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  apply nonpos_iff_eq_zero.mp
  apply ENNReal.le_of_add_le_add_left mfin
  rw [add_zero, ← measure_union dis me]
  refine le_trans (measure_mono ?_) (extra.trans max)
  rw [Set.sUnion_insert]
  exact fun x hx => hx.elim (fun h => ⟨h.1,.inr h.2⟩) (fun h => ⟨h.1.1,.inl h.2⟩)

theorem main : H1 → H2 → OMA.R_oeis_a256965_R1_H1_R1.H1 := by
  intro rect pure K hk he ε hp
  let F := fun S : Set P => ∃ (f : ℝ → P) (M : ℝ≥0), LipschitzWith M f ∧
    S = f '' Set.Icc 0 1
  have meas (S : Set P) (h : F S) : MeasurableSet S := by
    obtain ⟨f,M,hf,rfl⟩ := h
    exact (isCompact_Icc.image hf.continuous).measurableSet
  obtain ⟨A,ct,good,res⟩ := maximize K μH[1] hk.measurableSet he F meas
  have ha : MeasurableSet (⋃₀ A) := MeasurableSet.sUnion ct fun s hs => meas s (good s hs)
  let R := K ∩ ⋃₀ A
  let U := K \ ⋃₀ A
  have hr : μH[1] R ≠ ∞ := ne_top_of_le_ne_top he (measure_mono Set.inter_subset_left)
  have hu : μH[1] U ≠ ∞ := ne_top_of_le_ne_top he (measure_mono Set.sdiff_subset)
  have pos : 0 < ε / 2 := by positivity
  obtain ⟨L,sub,hl,hsmall⟩ := (hk.measurableSet.inter ha).exists_isCompact_sdiff_lt hr
    (ENNReal.ofReal_pos.mpr pos).ne'
  have hle : μH[1] L ≤ μH[1] K := measure_mono (sub.trans Set.inter_subset_left)
  obtain ⟨n,a,b,cost,approx⟩ := rect L hl (ne_top_of_le_ne_top he hle)
    ⟨A,ct,good,sub.trans Set.inter_subset_right⟩ (ε/2) pos
  refine ⟨n,a,b,cost.trans (add_le_add (ENNReal.toReal_mono he hle) (by linarith)),?_⟩
  intro v hv r rp
  obtain ⟨w,hw,hwv,hzero⟩ := pure U (hk.measurableSet.diff ha) hu
    (fun f M hf => res _ ⟨f,M,hf,rfl⟩) v hv r rp
  refine ⟨w,hw,hwv,?_⟩
  let p := fun x : P => inner ℝ w x
  let J := ⋃ i, Set.uIcc (p (a i)) (p (b i))
  have cover : p '' K \ J ⊆ (p '' L \ J) ∪ (p '' (R \ L)) ∪ p '' U := by
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    by_cases h : x ∈ ⋃₀ A
    · by_cases h' : x ∈ L
      · exact .inl (.inl ⟨⟨x,h',rfl⟩,hn⟩)
      · exact .inl (.inr ⟨x,⟨⟨hx,h⟩,h'⟩,rfl⟩)
    · exact .inr ⟨x,⟨hx,h⟩,rfl⟩
  change volume (p '' U) = 0 at hzero
  refine (measure_mono cover).trans ((measure_union_le _ _).trans ?_)
  rw [hzero, add_zero]
  refine (measure_union_le _ _).trans ?_
  have err : volume (p '' (R \ L)) ≤ ENNReal.ofReal (ε/2) :=
    (projBound (R \ L) w hw).trans hsmall.le
  apply (add_le_add (approx w hw) err).trans
  rw [← ENNReal.ofReal_add pos.le pos.le, add_halves]

end OMA.R_oeis_a256965_R1_H1_R1_H1_R1
