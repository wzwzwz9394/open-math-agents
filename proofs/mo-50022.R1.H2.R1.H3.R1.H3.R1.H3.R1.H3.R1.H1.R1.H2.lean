import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Finset Set

namespace OMA.CoherentDigitPrefixes

noncomputable def value (d : ℕ → Bool) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ range (n + 1), if d i then z ^ i else 0

def Test (S : Set ℂ) : Prop :=
  ∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ range (k + 1) ∧ 0 ∉ t ∧
    ∀ z ∈ S, ‖1 - ∑ i ∈ t, z ^ i‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1)

def Common (S : Set ℂ) : Prop :=
  ∃ d : ℕ → Bool, d 0 = false ∧
    ∀ z ∈ S, Tendsto (value d z) atTop (nhds 1)

theorem tail (d : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) {k n : ℕ} (hkn : k ≤ n) :
    ‖value d z n - value d z k‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1) - ‖z‖ ^ (n + 1) := by
  have hsum : value d z n - value d z k =
      ∑ i ∈ Ico (k + 1) (n + 1), if d i then z ^ i else 0 := by
    unfold value
    rw [← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hkn)]
  have hnorm : ‖value d z n - value d z k‖ ≤ ∑ i ∈ Ico (k + 1) (n + 1), ‖z‖ ^ i := by
    rw [hsum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    cases d i <;> simp [norm_pow, pow_nonneg (norm_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_right hnorm (sub_nonneg.mpr hz.le)
  rwa [geom_sum_Ico_mul_neg _ (Nat.succ_le_succ hkn)] at hmul

theorem earlier (d : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) {k n : ℕ} (hkn : k ≤ n)
    (hn : ‖1 - value d z n‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (n + 1)) :
    ‖1 - value d z k‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (k + 1) := by
  have h := norm_add_le (1 - value d z n) (value d z n - value d z k)
  rw [sub_add_sub_cancel] at h
  have hmul := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hz.le)
  rw [add_mul] at hmul
  have ht := tail d hz hkn
  linarith

theorem value_continuous (z : ℂ) (n : ℕ) : Continuous (fun d : ℕ → Bool => value d z n) := by
  unfold value
  apply continuous_finsetSum
  intro i _
  exact (continuous_of_discreteTopology (f := fun b : Bool => if b then z ^ i else 0)).comp
    (continuous_apply i)

theorem test_iff_common {S : Set ℂ} (hS : ∀ z ∈ S, ‖z‖ < 1) :
    Test S ↔ Common S := by
  classical
  constructor
  · intro ht
    let good (n : ℕ) : Set (ℕ → Bool) :=
      {d | d 0 = false ∧ ∀ z ∈ S, ‖1 - value d z n‖ * (1 - ‖z‖) ≤ ‖z‖ ^ (n + 1)}
    have closed (n : ℕ) : IsClosed (good n) := by
      rw [show good n = {d : ℕ → Bool | d 0 = false} ∩
          ⋂ z : S, {d | ‖1 - value d z.1 n‖ * (1 - ‖z.1‖) ≤ ‖z.1‖ ^ (n + 1)} by
        ext d
        simp only [good, mem_ofPred_eq, mem_inter_iff, mem_iInter]
        exact and_congr_right fun _ => ⟨fun h z => h z.1 z.2, fun h z hz => h ⟨z, hz⟩⟩]
      refine (isClosed_eq (continuous_apply 0) continuous_const).inter (isClosed_iInter fun z => ?_)
      exact isClosed_le (((continuous_const.sub (value_continuous z.1 n)).norm).mul_const _)
        continuous_const
    have decreasing (n : ℕ) : good (n + 1) ⊆ good n := by
      intro d hd
      exact ⟨hd.1, fun z hz => earlier d (hS z hz) (Nat.le_succ n) (hd.2 z hz)⟩
    have inhabited (n : ℕ) : (good n).Nonempty := by
      obtain ⟨t, ht, h0, hb⟩ := ht n
      let d := fun i => decide (i ∈ t)
      have he : ∀ z, value d z n = ∑ i ∈ t, z ^ i := by
        intro z
        unfold value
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
    have ht : ∑ i ∈ t, z ^ i = value d z n := by simp [t, value, sum_filter]
    rw [ht]
    have hlim := (((hc z hz).sub_const (value d z n)).norm).mul_const (1 - ‖z‖)
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (tail d (hS z hz) hk).trans (sub_le_self _ (pow_nonneg (norm_nonneg _) _))

end OMA.CoherentDigitPrefixes

namespace OMA.CoherentDigitPrefixes

noncomputable def term (d : ℕ → Bool) (z : ℂ) (i : ℕ) : ℂ :=
  if d i then z ^ i else 0

theorem summable_term (d : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) : Summable (term d z) := by
  apply (summable_geometric_of_lt_one (norm_nonneg z) hz).of_norm_bounded
  intro i
  unfold term
  cases d i <;> simp [norm_pow, pow_nonneg (norm_nonneg _)]

theorem hasSum_iff_tendsto (d : ℕ → Bool) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (term d z) 1 ↔ Tendsto (value d z) atTop (nhds 1) := by
  refine ⟨fun h => h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1), fun h => ?_⟩
  have hs := (summable_term d hz).hasSum
  have ht : Tendsto (value d z) atTop (nhds (∑' i, term d z i)) :=
    hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  rwa [tendsto_nhds_unique ht h] at hs

theorem norm_of_pow_eq {m : ℕ} (_hm : 0 < m) {z a : ℂ} (ha : ‖a‖ < 1) (h : z ^ m = a) :
    ‖z‖ < 1 := by
  by_contra! hz
  have hp := one_le_pow₀ hz (n := m)
  rw [← norm_pow, h] at hp
  exact (not_le_of_gt ha) hp

theorem common_pow_fiber {m : ℕ} (hm : 0 < m) {a : ℂ} (ha : ‖a‖ < 1) :
    Common {z : ℂ | z ^ m = a} ↔ Common {a} := by
  classical
  let inject : ℕ → ℕ := fun i => m * i
  have hi : Function.Injective inject := mul_right_injective₀ hm.ne'
  constructor
  · rintro ⟨d, hd, hh⟩
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a hm
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ m :=
      ⟨_, Complex.isPrimitiveRoot_exp _ hm.ne'⟩
    have hzj (j : ℕ) : (z * ζ ^ j) ^ m = a := by
      rw [mul_pow, hz, pow_right_comm ζ j m, hζ.pow_eq_one, one_pow, mul_one]
    have hsumj (j : ℕ) : HasSum (term d (z * ζ ^ j)) 1 :=
      (hasSum_iff_tendsto d (norm_of_pow_eq hm ha (hzj j))).mpr (hh _ (hzj j))
    let f : ℕ → ℂ := fun n => (∑ j ∈ range m, term d (z * ζ ^ j) n) / m
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hfs : HasSum f 1 := by
      simpa [f, hmC] using (hasSum_sum (s := range m) (fun j _ => hsumj j)).div_const (m : ℂ)
    have hgeom (n : ℕ) (hn : ¬ m ∣ n) : (∑ j ∈ range m, (ζ ^ n) ^ j) = 0 := by
      apply eq_zero_of_ne_zero_of_mul_left_eq_zero
        (sub_ne_zero.mpr (Ne.symm (mt (hζ.pow_eq_one_iff_dvd n).mp hn)))
      rw [mul_neg_geom_sum, pow_right_comm ζ n m, hζ.pow_eq_one, one_pow, sub_self]
    have hf (n : ℕ) : f n = if m ∣ n then term d z n else 0 := by
      cases hd' : d n
      · simp [f, term, hd']
      · simp only [f, term, hd', if_true]
        simp_rw [mul_pow, pow_right_comm ζ _ n, ← mul_sum]
        split_ifs with hn
        · have hp : ζ ^ n = 1 := (hζ.pow_eq_one_iff_dvd n).mpr hn
          simp [hp, hmC]
        · simp [hgeom n hn]
    have hout (n : ℕ) (hn : n ∉ Set.range inject) : f n = 0 := by
      rw [hf, if_neg]
      exact fun ⟨i, hi'⟩ => hn ⟨i, hi'.symm⟩
    have hre := (hi.hasSum_iff hout).2 hfs
    have hs : HasSum (term (fun i => d (m * i)) a) 1 := by
      apply hre.congr_fun
      intro i
      change term (fun i => d (m * i)) a i = f (m * i)
      rw [hf, if_pos (dvd_mul_right m i)]
      simp only [term, ← hz, ← pow_mul]
    refine ⟨fun i => d (m * i), by simpa using hd, ?_⟩
    intro w hw
    obtain rfl : w = a := Set.mem_singleton_iff.mp hw
    exact (hasSum_iff_tendsto _ ha).mp hs
  · rintro ⟨d, hd, hh⟩
    let e : ℕ → Bool := fun n => if m ∣ n then d (n / m) else false
    have hs := (hasSum_iff_tendsto d ha).mpr (hh _ (Set.mem_singleton _))
    refine ⟨e, by simp [e, hd], ?_⟩
    intro z hz
    change z ^ m = a at hz
    have hnorm := norm_of_pow_eq hm ha hz
    apply (hasSum_iff_tendsto e hnorm).mp
    have hout (n : ℕ) (hn : n ∉ Set.range inject) : term e z n = 0 := by
      have hnd : ¬ m ∣ n := fun ⟨i, hi'⟩ => hn ⟨i, hi'.symm⟩
      simp [term, e, hnd]
    apply (hi.hasSum_iff hout).1
    apply hs.congr_fun
    intro i
    change term e z (m * i) = term d a i
    have hindex : m * i / m = i := by rw [Nat.mul_comm, Nat.mul_div_cancel _ hm]
    simp only [term, e, if_pos (dvd_mul_right m i), hindex, pow_mul, hz]

end OMA.CoherentDigitPrefixes

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  exact ⟨fun _ hS => OMA.CoherentDigitPrefixes.test_iff_common hS,
    fun _ _ hm ha => OMA.CoherentDigitPrefixes.common_pow_fiber hm ha⟩
