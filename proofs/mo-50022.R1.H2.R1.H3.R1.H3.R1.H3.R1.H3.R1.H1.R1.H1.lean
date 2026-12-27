import OMAReductions.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Finset Set

namespace OMA.ScalarDigitApproximation

def digit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def digitSum (r : ℝ) (k : ℕ) (d : ℕ → Bool) : ℝ :=
  ∑ i ∈ range k, r ^ (i + 1) * digit (d i)

theorem digitSum_succ (r : ℝ) (k : ℕ) (d : ℕ → Bool) :
    digitSum r (k + 1) d = r * (digitSum r k (fun i => d (i + 1)) + digit (d 0)) := by
  unfold digitSum
  rw [sum_range_succ', mul_add, mul_sum, pow_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [pow_succ', mul_assoc]

theorem digitSum_of_subset (r : ℝ) (k : ℕ) (t : Finset ℕ)
    (ht : t ⊆ range (k + 1)) (hz : 0 ∉ t) :
    digitSum r k (fun i => decide (i + 1 ∈ t)) = ∑ i ∈ t, r ^ i := by
  have he : (range (k + 1)).filter (fun i => i ∈ t) = t := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun hi => ⟨ht hi, hi⟩⟩
  have hs : (∑ i ∈ t, r ^ i) =
      ∑ i ∈ range (k + 1), if i ∈ t then r ^ i else 0 := by
    rw [← sum_filter, he]
  rw [hs, sum_range_succ', if_neg hz, add_zero]
  unfold digitSum
  apply sum_congr rfl
  intro i hi
  by_cases h : i + 1 ∈ t <;> simp [digit, h]

theorem subset_of_digitSum (r : ℝ) (k : ℕ) (d : ℕ → Bool) :
    ∃ t : Finset ℕ, t ⊆ range (k + 1) ∧ 0 ∉ t ∧
      digitSum r k d = ∑ i ∈ t, r ^ i := by
  let t := (range (k + 1)).filter (fun i => 0 < i ∧ d (i - 1) = true)
  have ht : t ⊆ range (k + 1) := filter_subset _ _
  have hz : 0 ∉ t := by simp [t]
  refine ⟨t, ht, hz, ?_⟩
  rw [← digitSum_of_subset r k t ht hz]
  unfold digitSum
  apply sum_congr rfl
  intro i hi
  have hir : i + 1 ∈ range (k + 1) := mem_range.mpr (Nat.succ_lt_succ (mem_range.mp hi))
  cases h : d i <;> simp [t, hir, h]

theorem digitSum_stays {r l u : ℝ} (hzero : (0 : ℝ) ∈ Icc l u)
    (hstep : ∀ x ∈ Icc l u, ∀ b : Bool, r * (x + digit b) ∈ Icc l u)
    (k : ℕ) (d : ℕ → Bool) : digitSum r k d ∈ Icc l u := by
  induction k generalizing d with
  | zero => simpa [digitSum] using hzero
  | succ k ih =>
    rw [digitSum_succ]
    exact hstep _ (ih _) _

theorem digitSum_approx {r l u : ℝ}
    (hstep : ∀ x ∈ Icc l u, ∃ b : Bool, ∃ y ∈ Icc l u, x = r * (y + digit b))
    (k : ℕ) (x : ℝ) (hx : x ∈ Icc l u) :
    ∃ d : ℕ → Bool, ∃ y ∈ Icc l u, x = digitSum r k d + r ^ k * y := by
  induction k generalizing x with
  | zero => exact ⟨fun _ => false, x, hx, by simp [digitSum]⟩
  | succ k ih =>
    obtain ⟨b, x', hx', he⟩ := hstep x hx
    obtain ⟨d, y, hy, he'⟩ := ih x' hx'
    let d' : ℕ → Bool := fun n => Nat.casesOn n b d
    refine ⟨d', y, hy, ?_⟩
    rw [digitSum_succ, he, he', pow_succ']
    change r * (digitSum r k d + r ^ k * y + digit b) =
      r * (digitSum r k d + digit b) + (r * r ^ k) * y
    ring

def Prefix (r : ℝ) : Prop :=
  ∀ k : ℕ, ∃ t : Finset ℕ, t ⊆ range (k + 1) ∧ 0 ∉ t ∧
    |1 - ∑ i ∈ t, r ^ i| * (1 - |r|) ≤ |r| ^ (k + 1)

theorem prefix_of_interval {r l u : ℝ} (hone : (1 : ℝ) ∈ Icc l u)
    (hbound : ∀ y ∈ Icc l u, |y| * (1 - |r|) ≤ |r|)
    (hstep : ∀ x ∈ Icc l u, ∃ b : Bool, ∃ y ∈ Icc l u, x = r * (y + digit b)) :
    Prefix r := by
  intro k
  obtain ⟨d, y, hy, he⟩ := digitSum_approx hstep k 1 hone
  obtain ⟨t, ht, hz, hsum⟩ := subset_of_digitSum r k d
  refine ⟨t, ht, hz, ?_⟩
  rw [← hsum, show 1 - digitSum r k d = r ^ k * y by linarith,
    abs_mul, abs_pow, mul_assoc, pow_succ]
  exact mul_le_mul_of_nonneg_left (hbound y hy) (pow_nonneg (abs_nonneg r) k)

theorem positive_prefix {r : ℝ} (hhalf : 1 / 2 ≤ r) (hr : r < 1) :
    Prefix r := by
  have hrp : 0 < r := by linarith
  have hden : 0 < 1 - r := by linarith
  let u := r / (1 - r)
  have hu : r * (u + 1) = u := by
    dsimp [u]
    field_simp
    ring
  have hu1 : 1 ≤ u := by
    apply (le_div_iff₀ hden).2
    linarith
  apply prefix_of_interval (l := 0) (u := u)
  · exact ⟨zero_le_one, hu1⟩
  · intro y hy
    rw [abs_of_nonneg hy.1, abs_of_pos hrp]
    exact (le_div_iff₀ hden).1 hy.2
  · intro x hx
    by_cases h : x < r
    · refine ⟨false, x / r, ⟨div_nonneg hx.1 hrp.le, ?_⟩, ?_⟩
      · exact ((div_le_iff₀ hrp).2 (by linarith)).trans hu1
      · simp [digit, ← mul_div_assoc, hrp.ne']
    · refine ⟨true, x / r - 1, ⟨?_, ?_⟩, ?_⟩
      · exact sub_nonneg.mpr ((le_div_iff₀ hrp).2 (by linarith))
      · have hxu : x / r ≤ u + 1 := (div_le_iff₀ hrp).2 (by rw [mul_comm, hu]; exact hx.2)
        linarith
      · simp [digit, ← mul_div_assoc, hrp.ne']

theorem negative_prefix_iff {m : ℝ} (hhalf : 1 / 2 ≤ m) (hm : m < 1) :
    Prefix (-m) ↔ 1 ≤ 2 * m ^ 2 := by
  have hpos : 0 < m := by linarith
  have hdiff : 0 ≤ m - m ^ 2 := by
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hm.le)]
  have hden : 0 < 1 - m ^ 2 := by linarith
  let l := -m / (1 - m ^ 2)
  let u := m ^ 2 / (1 - m ^ 2)
  have hl : l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hu : 0 ≤ u := div_nonneg (sq_nonneg _) hden.le
  have hul : -m * l = u := by
    dsimp [l, u]
    ring
  have hlu : -m * (u + 1) = l := by
    dsimp [l, u]
    field_simp
    ring
  have huone : (1 : ℝ) ≤ u ↔ 1 ≤ 2 * m ^ 2 := by
    change (1 : ℝ) ≤ m ^ 2 / (1 - m ^ 2) ↔ _
    rw [le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    apply huone.mp
    by_contra! hlt
    have hzero : (0 : ℝ) ∈ Icc l u := ⟨hl, hu⟩
    have hstep (x : ℝ) (hx : x ∈ Icc l u) (b : Bool) :
        -m * (x + digit b) ∈ Icc l u := by
      have hleft := mul_le_mul_of_nonpos_left hx.2 (neg_nonpos.mpr hpos.le)
      have hright := mul_le_mul_of_nonpos_left hx.1 (neg_nonpos.mpr hpos.le)
      cases b <;> simp only [digit, Bool.false_eq_true, if_false, if_true, add_zero] <;>
        constructor <;> linarith
    have hle (k : ℕ) : (1 - u) * (1 - m) ≤ m ^ (k + 1) := by
      obtain ⟨t, ht, hz, htk⟩ := h k
      rw [abs_neg, abs_of_pos hpos] at htk
      have hsum := (digitSum_stays hzero hstep k (fun i => decide (i + 1 ∈ t))).2
      rw [digitSum_of_subset (-m) k t ht hz] at hsum
      have habs := le_abs_self (1 - ∑ i ∈ t, (-m) ^ i)
      exact (mul_le_mul_of_nonneg_right (by linarith : 1 - u ≤ |1 - ∑ i ∈ t, (-m) ^ i|)
        (by linarith : 0 ≤ 1 - m)).trans htk
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hm
    have hev : ∀ᶠ k : ℕ in atTop, m ^ k < (1 - u) * (1 - m) :=
      hlim.eventually (gt_mem_nhds (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hm)))
    obtain ⟨n, hn⟩ := eventually_atTop.1 hev
    exact (not_lt_of_ge (hle n)) (hn (n + 1) (by omega))
  · intro h
    have hwidth : 1 ≤ u - l := by
      dsimp [l, u]
      rw [← sub_div, le_div_iff₀ hden]
      nlinarith [mul_nonneg hpos.le (show 0 ≤ m - 1 / 2 by linarith)]
    apply prefix_of_interval (l := l) (u := u)
    · exact ⟨hl.trans zero_le_one, huone.mpr h⟩
    · intro y hy
      rw [abs_neg, abs_of_pos hpos]
      have hmul : 0 ≤ 1 - m := by linarith
      have hlb : -l * (1 - m) ≤ m := by
        have he : (-l) * (1 - m ^ 2) = m := by
          dsimp [l]
          field_simp
        nlinarith [mul_nonneg (neg_nonneg.mpr hl) hdiff]
      have hub : u * (1 - m) ≤ m := by
        have he : u * (1 - m ^ 2) = m ^ 2 := div_mul_cancel₀ _ hden.ne'
        nlinarith [mul_nonneg hu hdiff]
      rw [abs_eq_max_neg, max_mul_of_nonneg _ _ hmul]
      exact max_le (le_trans (mul_le_mul_of_nonneg_right hy.2 hmul) hub)
        (le_trans (mul_le_mul_of_nonneg_right (neg_le_neg hy.1) hmul) hlb)
    · intro x hx
      rcases hx with ⟨hxl, hxu⟩
      have hn : -m < 0 := neg_lt_zero.mpr hpos
      by_cases hx : -m * u ≤ x
      · refine ⟨false, x / (-m), ⟨?_, ?_⟩, ?_⟩
        · apply (le_div_iff_of_neg hn).2
          rwa [mul_comm, hul]
        · apply (div_le_iff_of_neg hn).2
          rwa [mul_comm]
        · simp [digit, ← mul_div_assoc, hpos.ne']
      · refine ⟨true, x / (-m) - 1, ⟨?_, ?_⟩, ?_⟩
        · have hxl' : l + 1 ≤ x / (-m) := (le_div_iff_of_neg hn).2 (by
            nlinarith [mul_nonneg hpos.le (show 0 ≤ u - l - 1 by linarith)])
          linarith
        · have hxu' : x / (-m) ≤ u + 1 := (div_le_iff_of_neg hn).2 (by
            rwa [mul_comm, hlu])
          linarith
        · simp [digit, ← mul_div_assoc, hpos.ne']

theorem half_le_of_prefix {r : ℝ} (hp : Prefix r) : 1 / 2 ≤ |r| := by
  obtain ⟨t, ht, hz, hb⟩ := hp 0
  have he : t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have h0 : i = 0 := by simpa using ht hi
    exact hz (h0 ▸ hi)
  rw [he] at hb
  norm_num at hb
  linarith

theorem prefix_iff {r : ℝ} (hu : |r| < 1) :
    Prefix r ↔ 1 / 2 ≤ r ∨ (r < 0 ∧ 1 ≤ 2 * r ^ 2) := by
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr] at hu
    constructor
    · intro hh
      exact Or.inl (by simpa [abs_of_nonneg hr] using half_le_of_prefix hh)
    · rintro (hp | ⟨hn, _⟩)
      · exact positive_prefix hp hu
      · exact (not_lt_of_ge hr hn).elim
  · have hn : r < 0 := lt_of_not_ge hr
    rw [abs_of_neg hn] at hu
    constructor
    · intro hh
      have hl : 1 / 2 ≤ -r := by simpa [abs_of_neg hn] using half_le_of_prefix hh
      have he := (negative_prefix_iff hl hu).1 (by simpa using hh)
      exact Or.inr ⟨hn, by simpa using he⟩
    · rintro (hp | ⟨_, hp⟩)
      · linarith
      · have hl : 1 / 2 ≤ -r := by
          by_contra! hf
          nlinarith [mul_nonneg (show 0 ≤ -r by linarith) (show 0 ≤ r + 1 / 2 by linarith)]
        have he : 1 ≤ 2 * (-r) ^ 2 := by simpa using hp
        simpa using (negative_prefix_iff hl hu).2 he

end OMA.ScalarDigitApproximation

theorem OMA.solution : OMA.R_mo_50022_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
  exact fun _ hu => OMA.ScalarDigitApproximation.prefix_iff hu
