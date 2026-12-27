import OMAReductions.R_oeis_a055180_R1

-- Reduction oeis-a055180.R1.H2.R1 of step oeis-a055180.R1.H2
-- Credit: @thematthewdunlop-cpu

/-!
## A weighted average for Kimberling's sequence

Let C be the current count function and D the number of distinct labels.
Each label x reports y = C(x). Give this report weight 2^(-C(y)).
The weight is one for a previously unseen label, and smaller for one
already in the sequence.

H1 is a finite bound on the cost of jumping over a prescribed frequency m.
Each new label consumes one unit of weight. Jumping over m consumes at
least 2^(1-m) more, even when several reports coincide at birth.

H2 is a single asymptotic question. Is the liminf of cumulative report
weight per new label one? This uses just the counts before each append,
without keeping track of birth times or the leading frequencies.

If m were missed, all D(T-m) labels present m rounds earlier would have
jumped over m. Since D at most doubles, this forces a positive excess
uniformly in T. The argument applies whether or not all smaller terms
have already appeared.
-/
namespace OMA.R_oeis_a055180_R1_H2_R1
open OMA.S_oeis_a055180 Finset

/-- Each new label uses one full report. A strict jump past m uses extra weight. -/
def H1 : Prop :=
  ∀ t m : ℕ, 1 < m →
    let S := (stage t).toFinset
    let V := (stage (t+1)).toFinset
    let c := (stage t).count
    let d := (stage (t+1)).count
    (V.card : ℝ) + (1/2 : ℝ)^(m-1) *
      ((V.filter (fun y => c y < m ∧ m < d y)).card : ℝ) ≤
      S.card + ∑ x ∈ S, (1/2 : ℝ)^(c (c x))

/-- Asymptotically sharp lower bound for the mean weight per new label. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ T ≥ M,
    (∑ t ∈ range T, ∑ x ∈ (stage t).toFinset,
      (1/2 : ℝ)^((stage t).count ((stage t).count x))) <
        (1+ε) * (((stage T).toFinset.card : ℝ) - 1)

-- Credit: @istamenkovic
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/44d8a2b9aea7b78f8bc35a7f6a6483af73168c89/reductions/oeis-a055180.R3.lean (via LTS Wiki)
lemma support_mono {j k : ℕ} (h : j ≤ k) :
    (stage j).toFinset ⊆ (stage k).toFinset := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih =>
    intro x hx
    rw [List.mem_toFinset, stage]
    exact List.mem_append_left _ (List.mem_toFinset.mp (ih hx))

lemma count_rise {t x : ℕ} (hx : x ∈ stage t) :
    (stage t).count x < (stage (t+1)).count x := by
  rw [stage, List.count_append]
  exact Nat.lt_add_of_pos_right (List.count_pos_iff.mpr
    (List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr hx, by simp⟩))

lemma count_growth {a b x : ℕ} (ha : x ∈ stage a) (hab : a ≤ b) :
    (stage a).count x + (b-a) ≤ (stage b).count x := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hh := count_rise (List.mem_toFinset.mp (support_mono hb (List.mem_toFinset.mpr ha)))
    omega

lemma support_step (t : ℕ) :
    (stage (t+1)).toFinset ⊆
      (stage t).toFinset ∪ (stage t).toFinset.image (stage t).count := by
  intro y hy
  rw [List.mem_toFinset,stage,List.mem_append] at hy
  rcases hy with h|h
  · exact mem_union_left _ (List.mem_toFinset.mpr h)
  obtain ⟨x,hx,e⟩ := List.mem_flatMap.mp h
  rw [List.mem_eraseDups] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|e
  · exact mem_union_left _ (List.mem_toFinset.mpr hx)
  · exact mem_union_right _ (mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,e.symm⟩)

private lemma growth (s m : ℕ) :
    ((stage (s+m)).toFinset.card : ℝ) ≤ 2^m * ((stage s).toFinset.card : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : (stage (s+m+1)).toFinset.card ≤ 2*(stage (s+m)).toFinset.card := by
      refine (card_le_card (support_step _)).trans ((card_union_le _ _).trans ?_)
      rw [two_mul]
      exact Nat.add_le_add_left card_image_le _
    rw [← Nat.add_assoc,pow_succ',mul_assoc]
    exact le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- All labels already present at s have counts larger than m by s+m. -/
private lemma large (s m : ℕ) :
    (stage s).toFinset ⊆ ((stage (s+m)).toFinset.filter
      fun y => m < (stage (s+m)).count y) := by
  intro y hy
  have h0 := List.mem_toFinset.mp hy
  have h := count_growth h0 (show s ≤ s+m by omega)
  have hp := List.count_pos_iff.mpr h0
  exact mem_filter.mpr ⟨support_mono (show s ≤ s+m by omega) hy,by omega⟩

/-- Crossing costs telescope because a count cannot decrease. -/
private theorem accumulate (h : H1) (m : ℕ) (hm : 1 < m)
    (absent : ∀ n v : ℕ, (stage n).count v ≠ m) (T : ℕ) :
    ((stage T).toFinset.card : ℝ) + (1/2 : ℝ)^(m-1) *
      (((stage T).toFinset.filter fun y => m < (stage T).count y).card : ℝ) ≤
      1 + ∑ t ∈ range T, ∑ x ∈ (stage t).toFinset,
        (1/2 : ℝ)^((stage t).count ((stage t).count x)) := by
  induction T with
  | zero =>
    have h' : ¬m < 1 := by omega
    simp [stage, Finset.filter_singleton, List.count_cons, h']
  | succ t ih =>
    have sub : ((stage (t+1)).toFinset.filter fun y => m < (stage (t+1)).count y) ⊆
        ((stage t).toFinset.filter fun y => m < (stage t).count y) ∪
        ((stage (t+1)).toFinset.filter fun y =>
          (stage t).count y < m ∧ m < (stage (t+1)).count y) := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      rcases lt_or_gt_of_ne (absent t y) with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,h,he⟩)
      · exact mem_union_left _ (mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega)),h⟩)
    have h₁ := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card sub).trans (card_union_le _ _))
    rw [Nat.cast_add] at h₁
    have h₂ := h t m hm
    dsimp only at h₂
    rw [sum_range_succ]
    linarith only [ih,h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ (1/2 : ℝ)^(m-1))]

theorem main : H1 → H2 → OMA.R_oeis_a055180_R1.H2 := by
  intro hj ha m hm _
  by_contra! absent
  let w := (1/2 : ℝ)^(m-1)
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨T,hT,h⟩ := ha (w / 2^m) (by positivity) m
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hT
  have tall := Nat.cast_le (α := ℝ) |>.mpr (card_le_card (large s m))
  have h₁ := le_trans (growth s m) (mul_le_mul_of_nonneg_left tall (by positivity))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ w / 2^m)
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)] at h₂
  have h₃ := accumulate hj m (by omega) absent (s+m)
  unfold w at *
  linarith only [h,h₂,h₃,show (0:ℝ) < (1/2:ℝ)^(m-1)/2^m by positivity]

end OMA.R_oeis_a055180_R1_H2_R1
