import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial Filter Finset Set

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private def Interior (p : Polynomial ℤ) (z : ℂ) : Prop :=
  p.eval₂ (Int.castRingHom ℂ) z = 0 ∧ ‖z‖ < 1

-- This predicate contains only finite real algebraic tests.
private def Gate (a : List ℤ) : Prop :=
  let p := polynomialOfCoefficients a
  Eligible a ∧
  (∃ z : ℂ, ‖z‖ = 1 ∧ p.eval₂ (Int.castRingHom ℂ) z = 0 ∧
    z ^ (2 * p.natDegree + 1).factorial ≠ 1) ∧
  (∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → 1 / 2 < ‖z‖ ∧ ‖z‖ < 2) ∧
  (∀ r : ℝ, 0 < r → p.eval₂ (Int.castRingHom ℝ) r = 0 →
    r ≤ 1 ∧ ∀ z : ℂ, p.eval₂ (Int.castRingHom ℂ) z = 0 → r ≤ ‖z‖)

private def PrefixTest (S : Set ℂ) : Prop :=
  ∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
    ∀ z ∈ S, ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1)

private noncomputable def PrefixValue (d : ℕ → Bool) (z : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), if d i then z ^ i else 0

private def CommonSeries (S : Set ℂ) : Prop :=
  ∃ d : ℕ → Bool, d 0 = false ∧
    ∀ z ∈ S, Tendsto (PrefixValue d z) atTop (nhds 1)

private def RealPowerFiber (p : Polynomial ℤ) (m : ℕ) (r : ℝ) : Prop :=
  0 < m ∧ m ≤ p.natDegree + 1 ∧ |r| < 1 ∧
    ∀ z : ℂ, Interior p z ↔ z ^ m = (r : ℂ)

private def Elementary (p : Polynomial ℤ) : Prop :=
  (∀ z : ℂ, ¬ Interior p z) ∨ ∃ (m : ℕ) (r : ℝ), RealPowerFiber p m r

private def MultipleInterior (p : Polynomial ℤ) : Prop :=
  ∃ z w : ℂ, Interior p z ∧ Interior p w ∧ z ≠ w


private def PrefixAt (p : Polynomial ℤ) (k : ℕ) : Prop :=
  ∃ t : Finset ℕ, t ⊆ Finset.range (k + 1) ∧ 0 ∉ t ∧
    ∀ z : ℂ, Interior p z →
      ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1)

private def InScope (a : List ℤ) : Prop :=
  let p := polynomialOfCoefficients a
  Gate a ∧ MultipleInterior p ∧ ¬ Elementary p

private def Check (ak : List ℤ × ℕ) : Prop :=
  InScope ak.1 ∧ PrefixAt (polynomialOfCoefficients ak.1) ak.2

private theorem tail (d : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) {k n : ℕ} (hkn : k ≤ n) :
    ‖PrefixValue d z n - PrefixValue d z k‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1) - ‖z‖ ^ (n + 1) := by
  have hsum : PrefixValue d z n - PrefixValue d z k =
      ∑ i ∈ Ico (k + 1) (n + 1), if d i then z ^ i else 0 := by
    unfold PrefixValue
    rw [← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hkn)]
  have hnorm : ‖PrefixValue d z n - PrefixValue d z k‖ ≤ ∑ i ∈ Ico (k + 1) (n + 1), ‖z‖ ^ i := by
    rw [hsum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    cases d i <;> simp [norm_pow, pow_nonneg (norm_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_right hnorm (sub_nonneg.mpr hz.le)
  rwa [geom_sum_Ico_mul_neg _ (Nat.succ_le_succ hkn)] at hmul

private theorem earlier (d : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) {k n : ℕ} (hkn : k ≤ n)
    (hn : ‖1 - PrefixValue d z n‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (n + 1)) :
    ‖1 - PrefixValue d z k‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1) := by
  have h := norm_add_le (1 - PrefixValue d z n) (PrefixValue d z n - PrefixValue d z k)
  rw [sub_add_sub_cancel] at h
  have hmul := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz.le)
  rw [add_mul] at hmul
  have ht := tail d hz hkn
  linarith

private theorem prefixValue_continuous (z : ℂ) (n : ℕ) : Continuous (fun d : ℕ → Bool => PrefixValue d z n) := by
  unfold PrefixValue
  apply continuous_finsetSum
  intro i _
  exact (continuous_of_discreteTopology (f := fun b : Bool => if b then z ^ i else 0)).comp
    (continuous_apply i)

private theorem test_iff_common {S : Set ℂ} (hS : ∀ z ∈ S, ‖z‖ < 1) :
    PrefixTest S ↔ CommonSeries S := by
  classical
  constructor
  · intro ht
    let good (n : ℕ) : Set (ℕ → Bool) :=
      {d | d 0 = false ∧ ∀ z ∈ S, ‖1 - PrefixValue d z n‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (n + 1)}
    have closed (n : ℕ) : IsClosed (good n) := by
      rw [show good n = {d : ℕ → Bool | d 0 = false} ∩
          ⋂ z : S, {d | ‖1 - PrefixValue d z.1 n‖ * (1 - ‖z.1‖) ≤ ‖z.1‖ ^ (n + 1)} by
        ext d
        simp only [good, mem_ofPred_eq, mem_inter_iff, mem_iInter]
        exact and_congr_right fun _ => ⟨fun h z => h z.1 z.2, fun h z hz => h ⟨z, hz⟩⟩]
      refine (isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_iInter fun z => ?_)
      exact isClosed_le (((continuous_const.sub (prefixValue_continuous z.1 n)).norm).mul_const _)
        continuous_const
    have decreasing (n : ℕ) : good (n + 1) ⊆ good n := by
      intro d hd
      exact ⟨hd.1, fun z hz => earlier d (hS z hz) (Nat.le_succ n) (hd.2 z hz)⟩
    have inhabited (n : ℕ) : (good n).Nonempty := by
      obtain ⟨t, ht, h0, hb⟩ := ht n
      let d := fun i => decide (i ∈ t)
      have he : ∀ z, PrefixValue d z n = ∑ i ∈ t, z ^ i := by
        intro z
        unfold PrefixValue
        simp only [d, decide_eq_true_eq, ← sum_filter]
        congr 1
        ext i
        simp only [mem_filter]
        exact ⟨And.right, fun hi => ⟨ht hi, hi⟩⟩
      exact ⟨d, by simp [d, h0], fun z hz => by rw [he]; exact hb z hz⟩
    obtain ⟨d, hd⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      good decreasing inhabited (closed 0).isCompact closed
    have hall (n : ℕ) : d ∈ good n := mem_iInter.mp hd n
    refine ⟨d, (hall 0).1, fun z hz => ?_⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hr := hS z hz
    have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hr
    have hlim : Tendsto (fun n : ℕ => ‖z‖ ^ (n + 1)) atTop (nhds 0) := by
      simpa [pow_succ] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg z) hr).mul_const ‖z‖
    filter_upwards [hlim.eventually (gt_mem_nhds (mul_pos hε hpos))] with n hn
    rw [dist_eq_norm, norm_sub_rev]
    apply (mul_lt_mul_iff_of_pos_right hpos).mp
    exact ((hall n).2 z hz).trans_lt hn
  · rintro ⟨d, hd, hc⟩ n
    let t := (range (n + 1)).filter (fun i => d i = true)
    refine ⟨t, filter_subset _ _, by simp [t, hd], fun z hz => ?_⟩
    have ht : ∑ i ∈ t, z ^ i = PrefixValue d z n := by simp [t, PrefixValue, sum_filter]
    rw [ht]
    have hlim := (((hc z hz).sub_const (PrefixValue d z n)).norm).mul_const (1 - ‖z‖)
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (tail d (hS z hz) hk).trans (sub_le_self _ (pow_nonneg (norm_nonneg _) _))


-- The finite tests can be computed uniformly in the coefficient list and depth.
def H1 : Prop := ComputablePred Check

-- The finite prefix tests have a computable cutoff on the inputs in scope.
def H2 : Prop :=
  ∃ bound : List ℤ → ℕ, Computable bound ∧
    ∀ a : List ℤ, InScope a →
      PrefixAt (polynomialOfCoefficients a) (bound a) →
      ∀ k, PrefixAt (polynomialOfCoefficients a) k

theorem main : H1 → H2 → OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro hcheck
  rintro ⟨bound, hbound, hcut⟩
  obtain ⟨hd, hc⟩ := hcheck
  have hdec : ComputablePred (fun a : List ℤ => Check (a, bound a)) :=
    ⟨fun a => hd (a, bound a), hc.comp (Computable.id.pair hbound)⟩
  refine hdec.to_re.of_eq fun a => ?_
  change Check (a, bound a) ↔
    (let p := polynomialOfCoefficients a
     Gate a ∧ MultipleInterior p ∧ ¬ Elementary p ∧ CommonSeries {z | Interior p z})
  let p := polynomialOfCoefficients a
  have he := test_iff_common (S := {z | Interior p z}) (fun _ hz => hz.2)
  change (∀ k, PrefixAt p k) ↔ CommonSeries {z | Interior p z} at he
  constructor
  · rintro ⟨hs, hb⟩
    exact ⟨hs.1, hs.2.1, hs.2.2, he.mp (hcut a hs hb)⟩
  · rintro ⟨hg, hm, hn, hseries⟩
    exact ⟨⟨hg, hm, hn⟩, he.mpr hseries (bound a)⟩

end OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
