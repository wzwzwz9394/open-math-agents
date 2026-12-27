import OMAStatements.S_arxiv_1906_01533

/-!
# Successive minimum spanning trees, Conjecture 1.8 of Janson and Sorkin

Credit: @MattGaiser. Source of the question and successive forest process:
Svante Janson and Gregory B. Sorkin, arXiv:1906.01533.

We derive the limit equations directly for the independent uniform edge weights.
For j forests, P j t counts twice the number of edges passed by all j forests
up to scaled time t, divided by the vertex count, in the limit. In particular
P 0 t is the positive part of t. The difference between consecutive profiles
determines the fraction of edges still needed to finish one tree.

The deterministic argument uses discrete controls on a time grid. Compare
two controls optimally via a weighted prefix inequality (compare_scores).
A translated softplus gives a supersolution (bar_score). This makes the
translated profiles increase with a summable envelope above the positive
part. The excesses of their grid sums converge, so successive differences
vanish (Wave.grid_close). Uniqueness makes the cutoff uniform.

Flow.next constructs the controls from two-variable observables tracking
component sizes. Cascade.flow recovers the squared characteristic speed
from pair counts, allowing jumps in time. The finite versions use a vertex
mark of probability 1-exp(-x r) on components of size r. See gain_hi,
gain_lo and Rstep for the treatment of contacts within previous components.

The online process is run. W_eq identifies its completed layers with the
specified minimum trees by comparing ranks on every prefix. Expose one
edge at a time in uniform permutation order (expose, err_bound). Small
errors pass to simultaneous limits along an ultrafilter (Accurate.wave).
The product measure supplies these estimates and controls the conversion
between scaled times and ranks (Typical.accurate, Typical.load).

To control the last edges, stop the shortfall estimate at excessive degree
and sum its drift with increasing time weights (sum_burden). Typical.cleaned
excludes stopping in the limit, giving completion and a truncation bound
(spill_bound). Finally fixed_tree applies the estimates to a putative
positive-probability sequence of exceptions.
-/

open Filter Topology Finset
noncomputable section
namespace JSM
open Classical
/- A comparison principle for the successive forest recursion.
Time steps are indexed forwards. A control is represented by its remaining
integral q, so q i - q (i+1) is in [0,d] and q m = 0. -/

def pot (x : ℝ) : ℝ := x + Real.exp (-x) - 1
def surv (x : ℝ) : ℝ := 1 - Real.exp (-x)
def cost (x : ℝ) : ℝ := x * surv x - pot x

lemma surv_nn {x : ℝ} (h : 0 ≤ x) : 0 ≤ surv x := by
  unfold surv
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
lemma surv_le (x : ℝ) : surv x ≤ 1 := by
  unfold surv
  linarith [Real.exp_pos (-x)]
lemma surv_mono : Monotone surv := by
  intro x y h
  unfold surv
  exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _
lemma pot_nn (x : ℝ) : 0 ≤ pot x := by
  unfold pot
  linarith [Real.add_one_le_exp (-x)]
lemma cost_line (x y : ℝ) : y * surv x - cost x ≤ pot y := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x + (x-y) = -y by ring] at e
  unfold cost pot surv
  linarith
@[simp] lemma pot_zero : pot 0 = 0 := by simp [pot]
@[simp] lemma surv_zero : surv 0 = 0 := by simp [surv]
@[simp] lemma cost_zero : cost 0 = 0 := by simp [cost]

def Control (m : ℕ) (d : ℝ) (q : ℕ → ℝ) : Prop :=
  q m = 0 ∧ ∀ i < m, 0 ≤ q i - q (i+1) ∧ q i - q (i+1) ≤ d

lemma Control.anti {m d q} (h : Control m d q) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    q j ≤ q i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (sub_nonneg.mp (h.2 j hj).1).trans (ih (by omega))

lemma Control.nn {m d q} (h : Control m d q) {i : ℕ} (hi : i ≤ m) : 0 ≤ q i := by
  simpa only [h.1] using h.anti hi le_rfl

def score (m : ℕ) (d : ℝ) (F q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range m, (2 * F i * (pot (q i) - pot (q (i+1))) - (q i - q (i+1))^2 / d)

def caps (m : ℕ) (F p : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range m, (p i - p (i+1)) * min x (F i)

lemma capstep {m : ℕ} {F : ℕ → ℝ} (_hm : Monotone F) (p : ℕ → ℝ)
    (j : ℕ) (hj : j ≤ m) {x y : ℝ}
    (hl : ∀ i < j, F i ≤ x) (hr : ∀ i, j ≤ i → i < m → y ≤ F i) (h : x ≤ y) :
    caps m F p y - caps m F p x = (p j - p m) * (y-x) := by
  unfold caps
  rw [← sum_sub_distrib, ← sum_range_add_sum_Ico _ hj]
  have h0 : ∑ i ∈ range j, ((p i - p (i+1)) * min y (F i) -
      (p i - p (i+1)) * min x (F i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have H := hl i (mem_range.mp hi)
    rw [min_eq_right (H.trans h), min_eq_right H, sub_self]
  rw [h0, zero_add]
  have he : p j - p m = ∑ i ∈ Ico j m, (p i - p (i+1)) := by
    rw [sum_Ico_eq_sub _ hj, sum_range_sub', sum_range_sub']
    ring
  rw [he, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have H := hr i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  rw [min_eq_left H, min_eq_left (h.trans H)]
  ring

lemma cap_le {m : ℕ} {F p : ℕ → ℝ} (hm : Monotone F) (h0 : p m = 0)
    {C x y : ℝ} (hc : 0 ≤ C) (hp : ∀ i, p i ≤ C) (h : x ≤ y) :
    caps m F p y - caps m F p x ≤ C * (y-x) := by
  let z (i : ℕ) := min y (F i) - min x (F i)
  have hz : Monotone z := by
    intro i j hij
    have t := hm hij
    dsimp [z]
    rcases le_total (F i) x with e|e
    · rw [min_eq_right (e.trans h), min_eq_right e, sub_self]
      exact sub_nonneg.mpr (min_le_min_right _ h)
    · rw [min_eq_left e, min_eq_left (e.trans t)]
      exact sub_le_sub_right (min_le_min_left _ t) _
  have hn : ∀ i, 0 ≤ z i := fun i => sub_nonneg.mpr (min_le_min_right _ h)
  have hu : ∀ i, z i ≤ y-x := by
    intro i
    dsimp [z]
    rcases le_total (F i) x with e|e
    · rw [min_eq_right (e.trans h), min_eq_right e, sub_self]
      exact sub_nonneg.mpr h
    · rw [min_eq_left e]
      exact sub_le_sub_right (min_le_left _ _) _
  have aux : ∀ j : ℕ, (∑ i ∈ range j, (p i - p (i+1)) * z i) ≤ (C-p j) * z j := by
    intro j
    induction j with
    | zero => simp only [range_zero, sum_empty]; exact mul_nonneg (sub_nonneg.mpr (hp _)) (hn _)
    | succ j ih =>
      rw [sum_range_succ]
      calc
        _ ≤ (C-p j)*z j + (p j-p (j+1))*z j := by gcongr
        _ = (C-p (j+1))*z j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hz (Nat.le_succ _)) (sub_nonneg.mpr (hp _))
  unfold caps
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  have a := aux m
  rw [h0, sub_zero] at a
  exact a.trans (mul_le_mul_of_nonneg_left (hu m) hc)

def gap (m : ℕ) (F q : ℕ → ℝ) (z x : ℝ) :=
  pot z * x - z * caps m F (surv ∘ q) x + caps m F (cost ∘ q) x

lemma gap_mono {m : ℕ} {F q : ℕ → ℝ} (hm : Monotone F) (h0 : q m = 0) (z : ℝ) :
    Monotone (gap m F q z) := by
  intro x y h
  have k := cap_le (m:=m) (p:=fun i => z * surv (q i) - cost (q i)) hm
    (by simp [h0]) (pot_nn z) (fun i => cost_line _ _) h
  have e (a : ℝ) : caps m F (fun i => z * surv (q i) - cost (q i)) a =
      z * caps m F (surv ∘ q) a - caps m F (cost ∘ q) a := by
    unfold caps
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    simp only [Function.comp_apply]
    ring
  rw [e,e] at k
  unfold gap
  linarith

def prior (F : ℕ → ℝ) (i : ℕ) := if i=0 then 0 else F (i-1)

lemma gap_eq {m : ℕ} {F q : ℕ → ℝ} (hm : Monotone F) (h0 : q m = 0)
    (hn : ∀ i, 0 ≤ F i) (i : ℕ) (hi : i < m) :
    gap m F q (q i) (F i) = gap m F q (q i) (prior F i) := by
  have h : prior F i ≤ F i := by
    unfold prior
    split
    · apply hn
    · apply hm; omega
  have hl : ∀ j < i, F j ≤ prior F i := by
    intro j hj
    unfold prior
    rw [if_neg (by omega)]
    apply hm; omega
  have hr : ∀ j, i ≤ j → j < m → F i ≤ F j := fun _ h _ => hm h
  have a := capstep hm (surv ∘ q) i hi.le hl hr h
  have b := capstep hm (cost ∘ q) i hi.le hl hr h
  simp only [Function.comp_apply, h0, surv_zero, cost_zero, sub_zero] at a b
  rw [show cost (q i) = q i * surv (q i) - pot (q i) from rfl] at b
  unfold gap
  linear_combination b - q i * a

lemma gap_sum {m : ℕ} {F q : ℕ → ℝ} (_h0 : q m = 0)
    (hf : ∀ i, 0 ≤ F i) (G w : ℕ → ℝ) (hw : w m = 0) :
    (∑ i ∈ range m, (G i * (pot (w i) - pot (w (i+1))) -
      (w i-w (i+1)) * caps m F (surv ∘ q) (G i))) =
    (∑ i ∈ range m, (gap m F q (w i) (G i) - gap m F q (w i) (prior G i))) -
      gap m F q 0 (prior G m) := by
  have hz (p : ℕ → ℝ) : caps m F p 0 = 0 := by
    exact sum_eq_zero fun i hi => by rw [min_eq_left (hf _), mul_zero]
  have h := sum_range_sub' (fun i => gap m F q (w i) (prior G i)) m
  rw [hw, show gap m F q (w 0) (prior G 0) = 0 by simp [prior, gap, hz], zero_sub] at h
  rw [sub_eq_add_neg, ← h, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [show prior G (i+1) = G i by simp [prior]]
  unfold gap
  ring

lemma score_upper {m : ℕ} {F q : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (hm : Monotone F) (h0 : q m = 0) (hf : ∀ i, 0 ≤ F i) (hu : ∀ i, F i ≤ 1) :
    score m d F q ≤ d * ∑ i ∈ range m, (caps m F (surv ∘ q) (F i))^2 -
      2 * caps m F (cost ∘ q) 1 := by
  have h := gap_sum h0 hf F q h0
  rw [sum_eq_zero (fun i hi => sub_eq_zero.mpr (gap_eq hm h0 hf i (mem_range.mp hi)))] at h
  have he : caps m F (cost ∘ q) (prior F m) = caps m F (cost ∘ q) 1 := by
    refine sum_congr rfl fun i hi => ?_
    have a : F i ≤ prior F m := by
      have e := mem_range.mp hi
      unfold prior
      rw [if_neg (by omega)]
      exact hm (by omega)
    rw [min_eq_right a, min_eq_right (hu i)]
  rw [show gap m F q 0 (prior F m) = caps m F (cost ∘ q) 1 by simp [gap,he]] at h
  unfold score
  rw [show 2 * caps m F (cost ∘ q) 1 = -2 * (∑ i ∈ range m, (F i *
      (pot (q i) - pot (q (i+1))) - (q i-q (i+1)) * caps m F (surv ∘ q) (F i))) by linarith,
    mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have H := div_nonneg (sq_nonneg (d * caps m F (surv ∘ q) (F i) - (q i - q (i+1)))) hd.le
  field_simp at H ⊢
  nlinarith

lemma caps_bounds {m : ℕ} {F q : ℕ → ℝ} {d : ℝ} (hq : Control m d q)
    (hf : ∀ i, 0 ≤ F i) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ caps m F (surv ∘ q) x ∧ caps m F (surv ∘ q) x ≤ x := by
  have hn : ∀ i ∈ range m, 0 ≤ (surv ∘ q) i - (surv ∘ q) (i+1) := by
    intro i hi
    exact sub_nonneg.mpr (surv_mono (hq.anti (Nat.le_succ _) (mem_range.mp hi)))
  constructor
  · exact sum_nonneg fun i hi => mul_nonneg (hn _ hi) (le_min hx (hf _))
  · calc
      _ ≤ ∑ i ∈ range m, ((surv ∘ q) i - (surv ∘ q) (i+1)) * x :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (min_le_left _ _) (hn _ hi)
      _ ≤ x := by
          rw [← sum_mul, sum_range_sub']
          simp only [Function.comp_apply, hq.1, surv_zero, sub_zero]
          exact mul_le_of_le_one_left hx (surv_le _)

def sumsBack (m : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  (∑ j ∈ range m, f j) - ∑ j ∈ range i, f j
lemma sumsBack_step (m : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    sumsBack m f i - sumsBack m f (i+1) = f i := by
  unfold sumsBack; rw [sum_range_succ]; ring

lemma score_lower {m : ℕ} {F G q : ℕ → ℝ} {d : ℝ} (hd : 0 < d)
    (hm : Monotone F) (hq : Control m d q) (hf : ∀ i, 0 ≤ F i)
    (hg : Monotone G) (hn : ∀ i, 0 ≤ G i) (hu : ∀ i, G i ≤ 1) :
    ∃ w, Control m d w ∧
      d * (∑ i ∈ range m, (caps m F (surv ∘ q) (G i))^2) -
      2 * caps m F (cost ∘ q) 1 ≤ score m d G w := by
  let w := sumsBack m (fun i => d * caps m F (surv ∘ q) (G i))
  have hw : Control m d w := by
    constructor
    · exact sub_self _
    · intro i hi
      unfold w
      rw [sumsBack_step]
      have e := caps_bounds hq hf (hn i)
      exact ⟨mul_nonneg hd.le e.1, mul_le_of_le_one_right hd.le (e.2.trans (hu _))⟩
  refine ⟨w, hw, ?_⟩
  have a : 0 ≤ ∑ i ∈ range m, (gap m F q (w i) (G i) - gap m F q (w i) (prior G i)) := by
    refine sum_nonneg fun i hi => sub_nonneg.mpr (gap_mono hm hq.1 _ ?_)
    unfold prior; split
    · exact hn _
    · exact hg (by omega)
  have b : gap m F q 0 (prior G m) ≤ caps m F (cost ∘ q) 1 := by
    have h : prior G m ≤ 1 := by unfold prior; split <;> first | exact hu _ | norm_num
    simpa [gap] using gap_mono hm hq.1 0 h
  have h := gap_sum hq.1 hf G w hw.1
  have e : -(∑ i ∈ range m, (G i * (pot (w i) - pot (w (i+1))) -
      (w i-w (i+1)) * caps m F (surv ∘ q) (G i))) ≤ caps m F (cost ∘ q) 1 := by linarith
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)) _) ?_
  unfold score
  rw [mul_sum, ← sum_neg_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [show w i - w (i+1) = d * caps m F (surv ∘ q) (G i) from sumsBack_step _ _ _]
  field_simp
  exact le_of_eq (by ring)

def tailSlope (m : ℕ) (F p : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range m, if x ≤ F i then p i-p (i+1) else 0
def ratio (a : ℝ → ℝ) (x : ℝ) := if x ≤ 0 then (1:ℝ) else a x / x

lemma tangent {m : ℕ} {F q : ℕ → ℝ} {d : ℝ} (hq : Control m d q) (hf : ∀ i, 0 ≤ F i) :
    ∃ b : ℝ → ℝ, (∀ x, 0 ≤ x → 0 ≤ b x ∧ b x ≤ 1) ∧
      (∀ x y, 0 ≤ x → x ≤ y → b y ≤ b x) ∧
      ∀ x y, 0 ≤ x → 0 ≤ y →
      caps m F (surv ∘ q) x ^ 2 - caps m F (surv ∘ q) y ^ 2 ≤ b y * (x^2-y^2) := by
  let p := surv ∘ q
  let A := caps m F p
  let B := tailSlope m F p
  let R := ratio A
  have hn (i) (hi : i ∈ range m) : 0 ≤ p i-p (i+1) :=
    sub_nonneg.mpr (surv_mono (hq.anti (Nat.le_succ _) (mem_range.mp hi)))
  have nb (x : ℝ) : 0 ≤ B x := by
    refine sum_nonneg fun i hi => ?_
    split <;> [exact hn i hi; exact le_rfl]
  have ab : Antitone B := by
    intro x y e
    refine sum_le_sum fun i hi => ?_
    split <;> split <;> first | exact le_rfl | exact hn _ hi | linarith
  have ub (x : ℝ) : B x ≤ 1 := by
    calc
      B x ≤ ∑ i ∈ range m, (p i-p (i+1)) := by
        refine sum_le_sum fun i hi => ?_
        split <;> [exact le_rfl; exact hn _ hi]
      _ ≤ 1 := by
        rw [sum_range_sub']
        simp only [p,Function.comp_apply,hq.1,surv_zero,sub_zero]
        exact surv_le _
  have br (x : ℝ) (hx : 0 ≤ x) : B x ≤ R x := by
    unfold R ratio
    split
    · exact ub x
    · rename_i e
      apply (le_div_iff₀ (lt_of_not_ge e)).mpr
      unfold B tailSlope
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      split
      · rename_i e; rw [min_eq_left e]
      · rw [zero_mul]; exact mul_nonneg (hn _ hi) (le_min hx (hf _))
  have ur (x : ℝ) (hx : 0 ≤ x) : R x ≤ 1 := by
    unfold R ratio
    split
    · exact le_rfl
    · rename_i e
      exact (div_le_iff₀ (lt_of_not_ge e)).mpr (by rw [one_mul]; exact (caps_bounds hq hf hx).2)
  have ar (x y : ℝ) (hx : 0 ≤ x) (e : x ≤ y) : R y ≤ R x := by
    rcases hx.eq_or_lt with h|h
    · subst x; exact (ur y e).trans (by simp [R,ratio])
    have hy := h.trans_le e
    simp only [R,ratio,if_neg (not_le.mpr h), if_neg (not_le.mpr hy)]
    apply (div_le_div_iff₀ hy h).mpr
    unfold A caps
    rw [sum_mul,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [mul_assoc, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hn i hi)
    rcases le_total x (F i) with u|u
    · rw [min_eq_left u, mul_comm x]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hx
    · rw [min_eq_right (u.trans e), min_eq_right u]
      exact mul_le_mul_of_nonneg_left e (hf i)
  refine ⟨fun y => B y * R y, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨mul_nonneg (nb x) ((nb x).trans (br x hx)), mul_le_one₀ (ub x) ((nb x).trans (br x hx)) (ur x hx)⟩
  · intro x y hx e
    exact mul_le_mul (ab e) (ar x y hx e) ((nb y).trans (br y (hx.trans e))) (nb x)
  · intro x y hx hy
    rcases hy.eq_or_lt with e|e
    · subst y
      have h : B 0 = surv (q 0) := by
        unfold B tailSlope
        rw [sum_congr rfl (g:=fun i => p i - p (i+1)) (fun i _ => if_pos (hf i)),sum_range_sub']
        simp [p,hq.1]
      have a : A x ≤ B 0 * x := by
        unfold B tailSlope
        rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        rw [if_pos (hf _)]
        exact mul_le_mul_of_nonneg_left (min_le_left _ _) (hn i hi)
      have b := mul_le_mul a (caps_bounds hq hf hx).2 (caps_bounds hq hf hx).1 (mul_nonneg (nb _) hx)
      change A x ^ 2 - A 0 ^ 2 ≤ B 0 * R 0 * (x^2-(0:ℝ)^2)
      rw [show R 0 = 1 by simp [R, ratio]]
      nlinarith [sq_nonneg (A 0)]
    have ha : A x - A y ≤ B y * (x-y) := by
      unfold A caps B tailSlope
      rw [← sum_sub_distrib,sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [← mul_sub]
      split
      · rename_i h
        rw [min_eq_left h]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_left _ _) _) (hn i hi)
      · rename_i h
        rw [zero_mul,min_eq_right (lt_of_not_ge h).le]
        exact mul_nonpos_of_nonneg_of_nonpos (hn i hi) (sub_nonpos.mpr (min_le_right _ _))
    have hr : A y = R y * y := by
      simp [R,ratio,not_le.mpr e,e.ne']
    have d1 : A x ^ 2 ≤ (A y+B y*(x-y))^2 := by
      have z : 0 ≤ A x := (caps_bounds hq hf hx).1
      nlinarith
    change A x ^ 2 - A y ^ 2 ≤ B y * R y * (x^2-y^2)
    rw [hr] at d1 ⊢
    have bpos := nb y
    linear_combination d1 + (B y * (x-y)^2) * br y hy

lemma prefix_weight {u b : ℕ → ℝ} {m : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (ha : Antitone b)
    (h : ∀ i ≤ m, (∑ j ∈ range i, u j) ≤ C) :
    ∑ i ∈ range m, b i * u i ≤ C := by
  have aux (n : ℕ) (hn : n ≤ m) : ∑ i ∈ range n, b i * u i ≤
      C + b n * ((∑ i ∈ range n, u i) - C) := by
    induction n with
    | zero =>
      simp only [range_zero, sum_empty]
      nlinarith [(hb 0).2]
    | succ n ih =>
      specialize ih (by omega)
      rw [sum_range_succ]
      have e := mul_le_mul_of_nonpos_right (ha (Nat.le_succ n)) (sub_nonpos.mpr (h _ hn))
      rw [sum_range_succ] at e ⊢
      linarith
  exact (aux m le_rfl).trans (by
    linarith [mul_nonpos_of_nonneg_of_nonpos (hb m).1 (sub_nonpos.mpr (h _ le_rfl))])

def sqPrefix (d : ℝ) (F : ℕ → ℝ) (m : ℕ) := d * ∑ i ∈ range m, (F i)^2

theorem compare_scores {m : ℕ} {d C : ℝ} (hd : 0 < d) (hc : 0 ≤ C)
    {F G : ℕ → ℝ} (fm : Monotone F) (gm : Monotone G)
    (fn : ∀ i, 0 ≤ F i) (fu : ∀ i, F i ≤ 1) (gn : ∀ i, 0 ≤ G i) (gu : ∀ i, G i ≤ 1)
    (he : ∀ i ≤ m, sqPrefix d F i ≤ sqPrefix d G i + C)
    {q} (hq : Control m d q) :
    ∃ w, Control m d w ∧ score m d F q ≤ score m d G w + C := by
  obtain ⟨b,hn,ha,hb⟩ := tangent hq fn
  obtain ⟨w,hw,hlo⟩ := score_lower hd fm hq fn gm gn gu
  refine ⟨w,hw,?_⟩
  have he' (i : ℕ) (hi : i ≤ m) : ∑ j ∈ range i, d * ((F j)^2 - (G j)^2) ≤ C := by
    rw [← mul_sum, sum_sub_distrib, mul_sub]
    exact sub_le_iff_le_add'.mpr (he i hi)
  have hw' := prefix_weight (b:=b ∘ G) hc (fun i => hn _ (gn i))
    (fun i j e => ha _ _ (gn i) (gm e)) he'
  let A := caps m F (surv ∘ q)
  have hdiff : d*(∑ i ∈ range m, A (F i) ^ 2) - d*(∑ i ∈ range m, A (G i) ^ 2) ≤ C := by
    rw [← mul_sub, ← sum_sub_distrib, mul_sum]
    refine le_trans (sum_le_sum fun i _ => ?_) hw'
    dsimp only [Function.comp_apply,A]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb _ _ (fn _) (gn _)) hd.le
  unfold A at hdiff
  linarith [score_upper hd fm hq.1 fn fu]

/- Explicit logistic upper envelope. -/
def soft (x : ℝ) := 4 * Real.log (1 + Real.exp (x/4))
def sigmoid (x : ℝ) := Real.exp (x/4) / (1 + Real.exp (x/4))

lemma sig_pos (x : ℝ) : 0 < sigmoid x := by unfold sigmoid; positivity
lemma sig_le (x : ℝ) : sigmoid x ≤ 1 := by
  unfold sigmoid
  rw [div_le_iff₀ (by positivity)]
  linarith
lemma sig_mono : Monotone sigmoid := by
  intro x y h
  unfold sigmoid
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.exp_le_exp.mpr (show x/4 ≤ y/4 by linarith)]

lemma soft_sec (x y : ℝ) : soft y - soft x ≤ (y-x) * sigmoid y := by
  let u := Real.exp (y/4)
  let v := Real.exp (x/4)
  have hu : 0 < u := Real.exp_pos _
  have hv : 0 < v := Real.exp_pos _
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+u)/(1+v) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  -- Concavity of log via two supporting estimates at the common ratio.
  have k := Real.log_le_sub_one_of_pos (show 0 < (1+u)/(1+v)*(v/u) by positivity)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_div hv.ne' hu.ne',show Real.log u = y/4 by simp [u],show Real.log v = x/4 by simp [v]] at k
  change 4 * Real.log (1+u) - 4 * Real.log (1+v) ≤ (y-x) * (u/(1+u))
  have hc := add_le_add h (mul_le_mul_of_nonneg_left k hu.le)
  field_simp at hc ⊢
  nlinarith

lemma sig_step (x d : ℝ) (hd : 0 < d) (hu : d ≤ 2) :
    2 * (sigmoid (x+d) - sigmoid x) ≤ d * sigmoid (x+d) * (1 - sigmoid (x+d)) := by
  have e : Real.exp (d/4) ≤ 1+d/2 := by
    apply (Real.exp_bound_div_one_sub_of_interval (by linarith : 0 ≤ d/4) (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  let v := Real.exp (x/4)
  let r := Real.exp (d/4)
  have hv : 0 < v := Real.exp_pos _
  have hr : 1 ≤ r := Real.one_le_exp_iff.mpr (by linarith)
  have h : 2*(r-1)*(1+v*r) ≤ d*r*(1+v) := by
    calc
      _ ≤ d*(1+v*r) := mul_le_mul_of_nonneg_right (by change r ≤ 1+d/2 at e; linarith) (by nlinarith)
      _ ≤ _ := by nlinarith
  unfold sigmoid
  rw [add_div,Real.exp_add]
  change 2 * (v*r/(1+v*r) - v/(1+v)) ≤ d * (v*r/(1+v*r)) * (1-v*r/(1+v*r))
  have h1 : 0 < 1+v*r := by nlinarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hv.le]


lemma step_loss {x y a b d : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) (hu : y ≤ 1) (hd : 0 < d)
    (hs : 2 * (y^2-x) ≤ d*y^2*(1-y^2)) :
    2*y*(pot a-pot b) - (a-b)^2 / d ≤
      d*y^2 - 2*(y^2*Real.exp (-b) - x*Real.exp (-a)) := by
  have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [← Real.exp_add,show -a+(a-b) = -b by ring] at e
  have h1 : 0 ≤ (d*y-(a-b))^2/d := div_nonneg (sq_nonneg _) hd.le
  have h2 := Real.exp_le_one_iff.mpr (show -a ≤ 0 by linarith)
  have h3 : d*y^2*(1-y^2) ≤ (d*y-(a-b))^2/d + 2*y*(1-y)*(a-b) := by
    field_simp
    nlinarith [sq_nonneg (d*y^2-(a-b))]
  have h4 := mul_le_mul_of_nonneg_right (hs.trans h3) (Real.exp_pos (-a)).le
  have h5 := mul_le_mul_of_nonneg_right h2 h1
  have h6 := mul_le_mul_of_nonneg_left e (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hy)
    (sub_nonneg.mpr hu))
  unfold pot
  field_simp at h4 h5 h6 ⊢
  linear_combination (Real.exp (-a)) * h4 + h5 + (2*d) * h6

def Bar (d x : ℝ) (i : ℕ) := Real.sqrt (sigmoid (x+(i+1:ℕ)*d))
lemma bar_sq (d x : ℝ) (i : ℕ) : Bar d x i ^ 2 = sigmoid (x+(i+1:ℕ)*d) :=
  Real.sq_sqrt (sig_pos _).le
lemma bar_nn (d x : ℝ) (i : ℕ) : 0 ≤ Bar d x i := Real.sqrt_nonneg _
lemma bar_le (d x : ℝ) (i : ℕ) : Bar d x i ≤ 1 := by
  nlinarith [bar_sq d x i, sig_le (x+(i+1:ℕ)*d)]
lemma bar_mono {d : ℝ} (hd : 0 ≤ d) (x : ℝ) : Monotone (Bar d x) := by
  intro i j hij
  apply Real.sqrt_le_sqrt
  apply sig_mono
  gcongr
lemma bar_prefix (d x : ℝ) (m : ℕ) : soft (x+m*d) - soft x ≤ sqPrefix d (Bar d x) m ∧
    sqPrefix d (Bar d x) m ≤ soft (x+m*d) - soft x + d * (sigmoid (x+m*d) - sigmoid x) := by
  unfold sqPrefix
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,bar_sq, mul_add]
    push_cast
    rw [show x+(m+1:ℝ)*d = x+m*d+d by ring]
    constructor <;> linarith [ih.1,ih.2,soft_sec (x+m*d) (x+m*d+d),soft_sec (x+m*d+d) (x+m*d)]
lemma bar_score {d : ℝ} (hd : 0 < d) (hu : d ≤ 2) (x : ℝ) {m q} (h : Control m d q) :
    score m d (Bar d x) q ≤ soft (x + m*d - 2) - soft x + d + 2*sigmoid x := by
  let b (i : ℕ) := sigmoid (x+i*d) * Real.exp (-q i)
  have he : score m d (Bar d x) q ≤ sqPrefix d (Bar d x) m - 2*(b m-b 0) := by
    unfold score sqPrefix
    rw [← sum_range_sub b, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have e := mem_range.mp hi
    have a := step_loss (x:=sigmoid (x+i*d)) (b:=q (i+1)) (h.nn e.le)
      (bar_nn d x i) (bar_le d x i) hd
    simp only [bar_sq] at a ⊢
    unfold b
    apply a
    rw [show x+((i+1:ℕ):ℝ)*d=x+i*d+d by push_cast; ring]
    exact sig_step _ _ hd hu
  have hb : b 0 ≤ sigmoid x := by
    simp only [b,Nat.cast_zero,zero_mul,add_zero]
    exact mul_le_of_le_one_right (sig_pos _).le (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (h.nn (Nat.zero_le _))))
  rw [show b m = sigmoid (x + m*d) by simp [b,h.1]] at he
  nlinarith [(bar_prefix d x m).2,soft_sec (x+m*d-2) (x+m*d),
    sig_le (x+m*d),sig_pos x]


/-- The finite-grid error allowance is arbitrary. Every sufficiently fine equally
spaced partition of the indicated interval admits its own approximant. -/
def Approx (P : ℝ → ℝ) (Q : ℝ) (s d ε : ℝ) (m : ℕ) : Prop :=
  ∃ F : ℕ → ℝ, Monotone F ∧ (∀ i, 0 ≤ F i) ∧ (∀ i, F i ≤ 1) ∧
    (∀ i ≤ m, |sqPrefix d F i - P (s+i*d)| ≤ ε) ∧
    (∀ q, Control m d q → score m d F q ≤ Q + ε) ∧
    (∃ q, Control m d q ∧ Q ≤ score m d F q + ε)

def Next (P Q : ℝ → ℝ) : Prop :=
  ∀ s t : ℝ, s ≤ 0 → s < t → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (d : ℝ), 0 < d → d < δ → s + m*d = t →
      Approx P (Q t) s d ε m

lemma mesh {s t δ : ℝ} (h : s < t) (hd : 0 < δ) :
    ∃ (m : ℕ) (d : ℝ), 0 < d ∧ d < δ ∧ s + m*d = t := by
  obtain ⟨m,hm⟩ := exists_nat_gt ((t-s)/δ)
  have hm' : (0:ℝ) < m := lt_trans (by exact div_pos (by linarith) hd) hm
  refine ⟨m,(t-s)/m,div_pos (by linarith) hm',?_,?_⟩
  · rw [div_lt_iff₀ hm',mul_comm]
    exact (div_lt_iff₀ hd).mp hm
  · field_simp
    ring

lemma Next.compare {P Q R S : ℝ → ℝ} (h : Next P Q) (g : Next R S)
    (a : ℝ) (hle : ∀ x, P x ≤ R (x+a)) (t : ℝ) : Q t ≤ S (t+a) := by
  by_contra! he
  let e := (Q t - S (t+a))/6
  have hp : 0 < e := by unfold e; linarith
  let s := min (min 0 (-a)) (t-1)
  have hs : s ≤ 0 := (min_le_left _ _).trans (min_le_left _ _)
  have hs' : s+a ≤ 0 := by
    have h1 : s ≤ -a := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have ht : s < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨b,hb,hf⟩ := h s t hs ht e hp
  obtain ⟨c,hc,hg⟩ := g (s+a) (t+a) hs' (by linarith) e hp
  obtain ⟨m,d,hd,hl,hm⟩ := mesh ht (lt_min hb hc)
  obtain ⟨F,ff,fn,fu,fa,_,q,hq,fq⟩ := hf m d hd (lt_min_iff.mp hl).1 hm
  obtain ⟨G,gg,gn,gu,ga,gw,_⟩ := hg m d hd (lt_min_iff.mp hl).2 (by linarith)
  have hx (i) (hi : i ≤ m) : sqPrefix d F i ≤ sqPrefix d G i + 2*e := by
    have H := hle (s+i*d)
    rw [show s+i*d+a=s+a+i*d by ring] at H
    linarith [(abs_le.mp (fa i hi)).2,(abs_le.mp (ga i hi)).1]
  obtain ⟨w,hw,hcw⟩ := compare_scores hd (by linarith : 0 ≤ 2*e) ff gg fn fu gn gu hx hq
  have := gw w hw
  unfold e at *
  linarith

lemma soft_pos (x : ℝ) : 0 < soft x := by
  exact mul_pos (by norm_num) (Real.log_pos (by linarith [Real.exp_pos (x/4)]))
lemma soft_major (x : ℝ) : max x 0 ≤ soft x := by
  refine max_le ?_ (soft_pos _).le
  have h := Real.log_le_log (Real.exp_pos (x/4)) (show Real.exp (x/4) ≤ 1+Real.exp (x/4) by linarith)
  rw [Real.log_exp] at h
  unfold soft; linarith
lemma sig_small (x : ℝ) : sigmoid x ≤ Real.exp (x/4) :=
  div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (x/4)])
lemma Next.bound {P Q : ℝ → ℝ} {a : ℝ} (h : Next P Q)
    (hp : ∀ x, P x ≤ soft (x-a)) (t : ℝ) : Q t ≤ soft (t-a-2) := by
  by_contra! he
  let e := (Q t-soft (t-a-2))/8
  have hu : 0 < e := by unfold e; linarith
  let s := min (min 0 (a+4*Real.log e)) (t-1)
  have hs : s ≤ 0 := (min_le_left _ _).trans (min_le_left _ _)
  have ht : s < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hl : sigmoid (s-a) ≤ e := by
    refine (sig_small _).trans ?_
    rw [← Real.le_log_iff_exp_le hu]
    have m : s ≤ a+4*Real.log e := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨b,hb,hf⟩ := h s t hs ht e hu
  obtain ⟨m,d,hd,hmin,hm⟩ := mesh ht (lt_min hb (lt_min hu (by norm_num : (0:ℝ)<2)))
  obtain ⟨hb',he',htwo⟩ := show d < b ∧ d < e ∧ d < 2 by simpa only [lt_min_iff] using hmin
  obtain ⟨F,ff,fn,fu,fa,_,q,hq,fq⟩ := hf m d hd hb' hm
  have hx (i) (hi : i ≤ m) : sqPrefix d F i ≤ sqPrefix d (Bar d (s-a)) i + (soft (s-a)+e) := by
    have H := hp (s+i*d)
    rw [show s+i*d-a=s-a+i*d by ring] at H
    linarith [(abs_le.mp (fa i hi)).2,(bar_prefix d (s-a) i).1]
  obtain ⟨w,hw,hcw⟩ := compare_scores hd (add_pos (soft_pos _) hu).le ff
    (bar_mono hd.le (s-a)) fn fu (bar_nn _ _) (bar_le _ _) hx hq
  have h1 := bar_score hd htwo.le (s-a) hw
  rw [show s-a+(m:ℝ)*d-2=t-a-2 by linarith] at h1
  unfold e at *
  linarith

structure Wave (P : ℕ → ℝ → ℝ) : Prop where
  start : ∀ t, P 0 t = max t 0
  low : ∀ (j : ℕ) (t : ℝ), max (t - 2*(j:ℝ)) 0 ≤ P j t
  step : ∀ j, Next (P j) (P (j+1))

variable {P : ℕ → ℝ → ℝ}

lemma Wave.uniq (h : Wave P) {Q} (g : Wave Q) : P = Q := by
  funext j
  induction j with
  | zero => funext t; rw [h.start,g.start]
  | succ j ih =>
    funext t
    have a := (h.step j).compare (g.step j) 0 (fun x => by simp [ih]) t
    have b := (g.step j).compare (h.step j) 0 (fun x => by simp [ih]) t
    simpa using le_antisymm (by simpa using a : P (j+1) t ≤ Q (j+1) t) (by simpa using b)

lemma Wave.shift (h : Wave P) (j : ℕ) : ∀ t, P j t ≤ P (j+1) (t+2) := by
  induction j with
  | zero =>
    intro t
    simpa [h.start] using h.low 1 (t+2)
  | succ j ih => exact (h.step j).compare (h.step (j+1)) 2 ih

lemma Wave.high (h : Wave P) (j : ℕ) : ∀ t, P j t ≤ soft (t-2*(j:ℝ)) := by
  induction j with
  | zero => intro t; simpa [h.start] using soft_major t
  | succ j ih =>
    intro t
    rw [show t-2*((j+1:ℕ):ℝ) = t-2*(j:ℝ)-2 by push_cast;ring]
    exact (h.step j).bound ih _

def extra (P : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) := P j t - max (t-2*(j:ℝ)) 0
lemma Wave.extra_nn (h : Wave P) (j : ℕ) (t : ℝ) : 0 ≤ extra P j t :=
  sub_nonneg.mpr (h.low _ _)
lemma Wave.extra_shift (h : Wave P) (j : ℕ) (t : ℝ) :
    extra P j t ≤ extra P (j+1) (t+2) := by
  unfold extra
  rw [show t+2-2*((j+1:ℕ):ℝ)=t-2*(j:ℝ) by push_cast; ring]
  exact sub_le_sub (h.shift j t) le_rfl

lemma soft_decay (x : ℝ) : soft x - max x 0 ≤ 4 * Real.exp (-|x|/4) := by
  rcases le_total x 0 with e|e
  · rw [max_eq_right e, abs_of_nonpos e, neg_neg]
    unfold soft
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (x/4) by positivity)]
  · rw [max_eq_left e, abs_of_nonneg e]
    have a := Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-x/4) by positivity)
    have b := Real.log_mul (by positivity : 1+Real.exp (-x/4) ≠ 0) (Real.exp_pos (x/4)).ne'
    rw [add_mul, ← Real.exp_add,show -x/4+x/4=0 by ring,Real.exp_zero,Real.log_exp,one_mul, add_comm] at b
    unfold soft
    linarith

def mass (P : ℕ → ℝ → ℝ) (d : ℝ) (j n : ℕ) := d * ∑ i ∈ range n, extra P j (i*d)
def limitMass (P : ℕ → ℝ → ℝ) (d : ℝ) (j : ℕ) := ⨆ n, mass P d j n

lemma geo_est {r : ℝ} (hn : 0 ≤ r) (hu : r < 1) (N : ℕ) :
    ∑ i ∈ range N, r^i ≤ 1/(1-r) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-r),geom_sum_mul_neg]
  linarith [pow_nonneg hn N]

lemma Wave.mass_mono (h : Wave P) {d : ℝ} (hd : 0 < d) (j : ℕ) : Monotone (mass P d j) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hab)
    fun i _ _ => h.extra_nn _ _) hd.le

lemma Wave.mass_bound (h : Wave P) {d : ℝ} {l : ℕ} (hd : 0 < d) (hl : l*d = (2:ℝ)) (j n : ℕ) :
    mass P d j n ≤ d * (8 * (1/(1 - Real.exp (-d/4)))) := by
  let r := Real.exp (-d/4)
  have hr := Real.exp_pos (-d/4)
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let m := j*l
  have hm : m*d = (2:ℝ)*j := by
    unfold m
    rw [Nat.cast_mul, mul_assoc, hl, mul_comm]
  have hb (i : ℕ) : extra P j (i*d) ≤ 4 * Real.exp (-|i*d-2*(j:ℝ)|/4) :=
    le_trans (sub_le_sub (h.high _ _) le_rfl) (soft_decay _)
  refine (h.mass_mono hd j (Nat.le_add_left n m)).trans ?_
  unfold mass
  apply mul_le_mul_of_nonneg_left _ hd.le
  rw [sum_range_add]
  have h1 : ∑ i ∈ range m, extra P j (i*d) ≤ 4*(1/(1-r)) := by
    rw [← sum_range_reflect]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geo_est hr.le hr' m) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    refine sum_le_sum fun i hi => (hb _).trans ?_
    rw [← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have k := mem_range.mp hi
    have e : ((m-1-i:ℕ):ℝ) = (m:ℝ)-1-i := by
      rw [Nat.cast_sub (by omega : i ≤ m-1),Nat.cast_sub (by omega : 1 ≤ m)]
      norm_num
    rw [e]
    nlinarith [neg_le_abs (((m:ℝ)-1-i)*d-2*(j:ℝ))]
  have h2 : ∑ i ∈ range n, extra P j ((m+i:ℕ)*d) ≤ 4*(1/(1-r)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (geo_est hr.le hr' n) (by norm_num : (0:ℝ) ≤ 4))
    rw [mul_sum]
    refine sum_le_sum fun i hi => (hb _).trans ?_
    rw [← Real.exp_nat_mul, Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    linarith [le_abs_self (((m:ℝ)+i)*d-2*(j:ℝ))]
  change _ ≤ 8 * (1/(1-r))
  linarith

lemma sumOver {n : ℕ} {f : ℕ → ℝ} {d : ℝ} : (∑ i ∈ range n, f i)/d = ∑ i ∈ range n, f i/d := by simp only [div_eq_mul_inv, sum_mul]
lemma Wave.mass_limit (h : Wave P) {d : ℝ} {l : ℕ} (hd : 0 < d) (hl : l*d = (2:ℝ)) (j : ℕ) :
    Tendsto (mass P d j) atTop (𝓝 (limitMass P d j)) :=
  tendsto_atTop_ciSup (h.mass_mono hd j)
    ⟨_, Set.forall_mem_range.mpr (h.mass_bound hd hl j)⟩

lemma Wave.mass_diff (h : Wave P) {d : ℝ} {l : ℕ} (hd : 0 < d) (hl : l*d = (2:ℝ)) :
    Tendsto (fun j => limitMass P d (j+1) - limitMass P d j) atTop (𝓝 0) := by
  have hm : Monotone (limitMass P d) := by
    apply monotone_nat_of_le_succ
    intro j
    refine le_of_tendsto_of_tendsto (h.mass_limit hd hl j)
      ((h.mass_limit hd hl (j+1)).comp (tendsto_add_atTop_nat l)) (Eventually.of_forall ?_)
    intro n
    change mass P d j n ≤ mass P d (j+1) (n+l)
    unfold mass
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [Nat.add_comm n l,sum_range_add]
    refine le_add_of_nonneg_of_le (sum_nonneg (fun i _ => h.extra_nn _ _)) ?_
    apply sum_le_sum
    intro i _
    rw [Nat.cast_add,add_mul,hl,add_comm (2:ℝ)]
    exact h.extra_shift _ _
  have hu : BddAbove (Set.range (limitMass P d)) := by
    refine ⟨_,Set.forall_mem_range.mpr (fun j => le_of_tendsto (h.mass_limit hd hl j)
      (Eventually.of_forall (h.mass_bound hd hl j)))⟩
  have ht := tendsto_atTop_ciSup hm hu
  simpa [Function.comp_def] using (ht.comp (tendsto_add_atTop_nat 1)).sub ht

def deficit (P : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) := 1 + (P (j+1) t - P j t)/2
def grid (P : ℕ → ℝ → ℝ) (d : ℝ) (j n : ℕ) :=
  d * ∑ i ∈ range n, deficit P j (i*d)
def ramp (j : ℕ) (t : ℝ) := 1 + (max (t-2*((j+1:ℕ):ℝ)) 0 - max (t-2*(j:ℝ)) 0)/2

lemma ramp_sum {d : ℝ} {l : ℕ} (hd : 0 < d) (hl : l*d = (2:ℝ))
    (j n : ℕ) (h : j*l+l ≤ n) :
    d * ∑ i ∈ range n, ramp j (i*d) = 2*(j:ℝ)+1+d/2 := by
  have e : ((j*l:ℕ):ℝ)*d = 2*(j:ℝ) := by rw [Nat.cast_mul,mul_assoc,hl,mul_comm]
  have a : ∑ i ∈ range (j*l), ramp j (i*d) = ((j*l:ℕ):ℝ) := by
    rw [sum_congr rfl (g:=fun _=> (1:ℝ))]
    · simp
    intro i hi
    have u := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hi).le) hd.le
    unfold ramp; push_cast at *
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  have b : ∑ i ∈ range l, ramp j ((j*l+i:ℕ)*d) = (l:ℝ) - (∑ i ∈ range l, (i:ℝ))*d/2 := by
    rw [sum_mul, sumOver]
    conv_rhs => lhs; rw [← mul_one (l:ℝ),← nsmul_eq_mul,← card_range l,← sum_const]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have u := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (mem_range.mp hi).le) hd.le
    have v : 0 ≤ (i:ℝ)*d := by positivity
    unfold ramp
    rw [Nat.cast_add,add_mul,e,Nat.cast_succ,max_eq_right (by linarith),max_eq_left (by linarith)]
    ring
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add _ (j*l+l),sum_range_add _ (j*l),a,b]
  have c : ∑ i ∈ range r, ramp j ((j*l+l+i:ℕ)*d) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have v : 0 ≤ (i:ℝ)*d := by positivity
    unfold ramp
    rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul,e,hl,Nat.cast_succ,
      max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  have s : (∑ i ∈ range l, (i:ℝ))*2=(l:ℝ)*((l:ℝ)-1) := by
    have z := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (sum_range_id_mul_two l)
    have h1 : 1 ≤ l := by
      by_contra! hh
      have : l = 0 := by omega
      simp [this] at hl
    push_cast [Nat.cast_sub h1] at z
    exact z
  rw [c]
  linear_combination e + (1 - ((l:ℝ)*d+2-d)/4) * hl - (d^2/4) * s

lemma Wave.grid_limit (h : Wave P) {d : ℝ} {l : ℕ} (hd : 0 < d) (hl : l*d = (2:ℝ)) (j : ℕ) :
    Tendsto (grid P d j) atTop (𝓝 (2*(j:ℝ)+1+d/2+
      (limitMass P d (j+1) - limitMass P d j)/2)) := by
  refine Tendsto.congr' ?_ (tendsto_const_nhds.add
    (((h.mass_limit hd hl (j+1)).sub (h.mass_limit hd hl j)).div_const 2))
  filter_upwards [eventually_ge_atTop (j*l+l)] with n hn
  dsimp [grid,mass]
  rw [← ramp_sum hd hl _ _ hn,← mul_sub,← sum_sub_distrib, mul_div_assoc,
    sumOver, ← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  unfold deficit extra ramp
  ring

lemma Wave.grid_close (h : Wave P) {d ε : ℝ} {l : ℕ} (hd : 0 < d) (hl : l*d = (2:ℝ))
    (he : d < ε) : ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      |grid P d j n - (2*(j:ℝ)+1)| < ε := by
  have ep : 0 < ε := hd.trans he
  filter_upwards [(tendsto_order.mp (h.mass_diff hd hl)).1 (-ε) (by linarith),
      (tendsto_order.mp (h.mass_diff hd hl)).2 ε ep] with j hj hk
  have a := tendsto_order.mp (h.grid_limit hd hl j)
  filter_upwards [a.1 (2*(j:ℝ)+1-ε) (by linarith),a.2 (2*(j:ℝ)+1+ε) (by linarith)]
    with n hn hnn
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The characteristic speed in a forest with previous giant mass f
and marked mass v, with Laplace parameter z. -/
def speed (f v z : ℝ) := v - (1-f)*surv z

lemma speed_range {f v z : ℝ} (hf : 0 ≤ f) (hu : f ≤ 1) (hn : 0 ≤ z)
    (hl : surv z ≤ v) (hv : v ≤ 1) : 0 ≤ speed f v z ∧ speed f v z ≤ 1 := by
  unfold speed; constructor <;> nlinarith [surv_nn hn]

lemma surv_lip {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : surv y - surv x ≤ y-x := by
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x+(x-y) = -y by ring] at a
  unfold surv
  nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]

lemma pot_slope {x y : ℝ} (_h : x ≤ y) :
    (y-x)*surv x ≤ pot y-pot x ∧ pot y-pot x ≤ (y-x)*surv y := by
  have a := cost_line x y
  have b := cost_line y x
  unfold cost at a b
  constructor <;> linarith

structure Flow (P Q F : ℝ → ℝ) (B H : ℝ → ℝ → ℝ) : Prop where
  fmono : Monotone F
  fn : ∀ t, 0 ≤ F t
  fu : ∀ t, F t ≤ 1
  initial : ∀ t, t ≤ 0 → P t = 0
  beginB : ∀ t, t ≤ 0 → ∀ x, 0 < x → B t x = 2*pot x
  base : ∀ t x, 0 < x → Q t ≤ B t x ∧ B t x ≤ Q t + 2*x
  slope : ∀ t u, t ≤ u →
    (u-t)*(F t)^2 ≤ P u-P t ∧ P u-P t ≤ (u-t)*(F u)^2
  ht : ∀ t x, 0 < x → surv x ≤ H t x ∧ H t x ≤ 1
  lip : ∀ t x y, 0 < x → x ≤ y → x * (H t y-H t x) ≤ y-x
  time : ∀ t u x, t ≤ u → 0 < x →
    (u-t)*speed (F t) (H t x) x ^ 2 ≤ B u x - B t x ∧
      B u x - B t x ≤ (u-t)*speed (F u) (H u x) x ^ 2
  space : ∀ t x y, 0 < x → x ≤ y →
    2*(y-x)*H t x ≤ B t y - B t x ∧ B t y - B t x ≤ 2*(y-x)*H t y

section
variable {P Q F : ℝ → ℝ} {B H : ℝ → ℝ → ℝ}
variable (f : Flow P Q F B H)
include f

lemma Flow.speed_ok (t : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ speed (F t) (H t x) x ∧ speed (F t) (H t x) x ≤ 1 :=
  speed_range (f.fn _) (f.fu _) hx.le (f.ht t x hx).1 (f.ht t x hx).2

lemma Flow.lip' (t : ℝ) {x y η d : ℝ} (he : 0 < η) (hx : η ≤ x)
    (hy : x ≤ y) (hd : y-x ≤ d) : H t y - H t x ≤ d / η := by
  have e := (f.lip t x y (he.trans_le hx) hy).trans hd
  exact le_div_iff₀ he |>.mpr (by nlinarith)

def flux (d g x y : ℝ) := 2*g*(pot y-pot x) - (y-x)^2/d - 2*(pot y-pot x)

lemma Flow.step_lo {t u d η x y : ℝ} (hd : 0 < d) (hu : u-t = d) (he : 0 < η)
    (hx : 0 ≤ x) (hy : x ≤ y) (hr : y-x ≤ d) :
    flux d (F t) x y - 2*d*(d/η+η) ≤ B u (x+η) - B t (y+η) := by
  have hp : 0 < x+η := by linarith
  have h := (f.time t u _ (by linarith) hp).1
  rw [hu] at h
  have e := (f.space t (x+η) (y+η) hp (by linarith)).2
  rw [show y+η-(x+η) = y-x by ring] at e
  let v := speed (F t) (H t (x+η)) (x+η)
  have a : 0 ≤ d*v^2 - 2*(y-x)*v + (y-x)^2/d := by
    field_simp
    nlinarith [sq_nonneg (d*v-(y-x))]
  have l := f.lip' (x:=x+η) (y:=y+η) (d:=d) t he (by linarith) (by linarith) (by linarith)
  have z : (y-x)*(H t (y+η)-H t (x+η)) ≤ d*(d/η) :=
    (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr hy)).trans
      (mul_le_mul_of_nonneg_right hr (by positivity))
  have r : (y-x)*surv (x+η) - (pot y-pot x) ≤ d*η := by
    nlinarith [(pot_slope hy).1, mul_le_mul_of_nonneg_left
      (surv_lip hx (show x ≤ x+η by linarith)) (sub_nonneg.mpr hy)]
  have w : (1-F t)*((y-x)*surv (x+η) - (pot y-pot x)) ≤ d*η :=
    (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (f.fu t))).trans
      (mul_le_of_le_one_left (by positivity) (by linarith [f.fn t]))
  dsimp [v,speed] at a h
  unfold flux
  linarith


lemma Flow.step_hi {t u d η x y : ℝ} (hd : 0 < d) (hu : u-t = d) (he : 0 < η)
    (hx : 0 ≤ x) (hy : x ≤ y) (hr : y-x ≤ d)
    (hyx : y-x = d * speed (F u) (H u (x+η)) (x+η)) :
    B u (x+η) - B t (y+η) ≤ flux d (F t) x y + 2*d*(d/η+d) + 2*d*(F u - F t) := by
  have hp : 0 < x+η := by linarith
  have h := (f.time t u (y+η) (by linarith) (by linarith)).2
  rw [hu] at h
  have e := (f.space u (x+η) (y+η) hp (by linarith)).1
  rw [show y+η-(x+η) = y-x by ring] at e
  let v (s : ℝ) := speed (F u) (H u (s+η)) (s+η)
  have hv (s : ℝ) (hs : 0 ≤ s) : 0 ≤ v s ∧ v s ≤ 1 := f.speed_ok u (by linarith)
  have l : v y - v x ≤ d/η := by
    have a := f.lip' (x:=x+η) (y:=y+η) (d:=d) u he (by linarith) (by linarith) (by linarith)
    have b := surv_mono (show x+η ≤ y+η by linarith)
    unfold v speed
    nlinarith [f.fu u]
  have z : v y ^ 2 - v x ^ 2 ≤ 2*(d/η) := by
    have a := hv x hx
    have b := hv y (hx.trans hy)
    nlinarith [mul_le_mul_of_nonneg_left l (show 0 ≤ v y + v x by linarith),
      mul_le_mul_of_nonneg_right (show v y + v x ≤ 2 by linarith) (show 0 ≤ d/η by positivity)]
  have r : pot y - pot x - (y-x)*surv (x+η) ≤ d*d := by
    have k : surv y - surv (x+η) ≤ d := by
      linarith [surv_lip hx hy,surv_mono (show x ≤ x+η by linarith)]
    nlinarith [(pot_slope hy).2,mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hy)]
  have w : (1-F t)*(pot y - pot x - (y-x)*surv (x+η)) ≤ d*d :=
    (mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (f.fu t))).trans
      (mul_le_of_le_one_left (by positivity) (by linarith [f.fn t]))
  have a : (y-x)^2/d = (y-x)*v x := by
    rw [show y-x=d*v x from hyx]
    field_simp
  have b : (F u-F t)*((y-x)*surv (x+η)) ≤ (F u-F t)*d :=
    mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (sub_nonneg.mpr hy) (surv_le _)).trans hr)
      (sub_nonneg.mpr (f.fmono (by linarith)))
  have hh : B u (y+η)-B t (y+η) ≤ 2*d*(d/η)+(y-x)*v x := by
    change B u _ - B t _ ≤ d*(v y)^2 at h
    rw [show y-x=d*v x from hyx]
    nlinarith [mul_le_mul_of_nonneg_left z hd.le]
  unfold flux
  rw [a]
  unfold v speed at hh ⊢
  linarith

omit f
def tick (s d : ℝ) (i : ℕ) := s+i*d
lemma tick_step (s d : ℝ) (i : ℕ) : tick s d (i+1) - tick s d i = d := by
  unfold tick; push_cast; ring
lemma tick_mono (s : ℝ) {d : ℝ} (hd : 0 < d) : Monotone (tick s d) := by
  intro i j h; unfold tick; gcongr

include f
lemma Flow.trace {d : ℝ} (hd : 0 < d) (s : ℝ) (hs : s ≤ 0) (n : ℕ) :
    0 ≤ P (tick s d n) - sqPrefix d (F ∘ tick s d) n ∧
    P (tick s d n) - sqPrefix d (F ∘ tick s d) n ≤ d * F (tick s d n)^2 := by
  induction n with
  | zero =>
    simp only [tick,sqPrefix,Nat.cast_zero,zero_mul,add_zero,f.initial _ hs,range_zero,
      sum_empty,mul_zero,sub_self]
    exact ⟨le_rfl,by positivity⟩
  | succ n ih =>
    have ht := (tick_mono s hd) (Nat.le_succ n)
    have a := f.slope _ _ ht
    rw [tick_step] at a
    unfold sqPrefix at ih ⊢
    rw [sum_range_succ,Function.comp_apply]
    constructor <;> linarith [a.1,a.2,ih.1,ih.2]

lemma Flow.back {d η : ℝ} (hd : 0 < d) (he : 0 < η) (s : ℝ) (m : ℕ) :
    ∃ q, Control m d q ∧ ∀ i < m, q i-q (i+1) =
      d * speed (F (tick s d (i+1))) (H (tick s d (i+1)) (q (i+1)+η)) (q (i+1)+η) := by
  let r := Nat.rec (motive:=fun _ => ℝ) 0 (fun j x =>
    x + d * speed (F (tick s d (m-j))) (H (tick s d (m-j)) (x+η)) (x+η))
  have hn (j) : 0 ≤ r j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have h : 0 < r j + η := by linarith
      exact add_nonneg ih (mul_nonneg hd.le (f.speed_ok (tick s d (m-j)) h).1)
  let q (i : ℕ) := r (m-i)
  have eq (i : ℕ) (hi : i < m) : q i-q (i+1) =
      d * speed (F (tick s d (i+1))) (H (tick s d (i+1)) (q (i+1)+η)) (q (i+1)+η) := by
    unfold q
    rw [show m-i = (m-(i+1))+1 by omega]
    simp only [r,show m-(m-(i+1))=i+1 by omega]
    ring
  refine ⟨q,⟨by simp [q,r],fun i hi => ?_⟩,eq⟩
  rw [eq i hi]
  have a := f.speed_ok (tick s d (i+1)) (show 0 < q (i+1)+η by exact add_pos_of_nonneg_of_pos (hn _) he)
  exact ⟨mul_nonneg hd.le a.1,mul_le_of_le_one_right hd.le a.2⟩

omit f
lemma flux_sum {d : ℝ} {m q} (h : Control m d q) (G : ℕ → ℝ) :
    (∑ i ∈ range m, flux d (G i) (q (i+1)) (q i)) = score m d G q - 2*pot (q 0) := by
  have e := sum_range_sub' (fun i => pot (q i)) m
  rw [h.1,pot_zero,sub_zero] at e
  unfold flux score
  rw [sum_sub_distrib, ← mul_sum,e]

include f

lemma Flow.scores {d η : ℝ} (hd : 0 < d) (he : 0 < η) {s : ℝ} (hs : s ≤ 0) (m : ℕ) :
    let G := F ∘ tick s d
    (∀ q, Control m d q → score m d G q ≤ Q (tick s d m) + 2*η + m*(2*d*(d/η+η))) ∧
    ∃ q, Control m d q ∧ Q (tick s d m) ≤ score m d G q + 2*η + m*(2*d*(d/η+d)) + 2*d := by
  intro G
  have bd (q : ℕ → ℝ) (h : Control m d q) :
      let W (i : ℕ) := B (tick s d i) (q i + η)
      Q (tick s d m) ≤ W m ∧ W m ≤ Q (tick s d m) + 2*η ∧
        2*pot (q 0) ≤ W 0 ∧ W 0 ≤ 2*pot (q 0) + 2*η := by
    intro W
    have hq := h.nn (Nat.zero_le m)
    have hl := pot_slope (show q 0 ≤ q 0+η by linarith)
    have ha : 0 ≤ (q 0+η-q 0)*surv (q 0) :=
      mul_nonneg (by linarith) (surv_nn hq)
    have hb := mul_le_of_le_one_right (show 0 ≤ q 0+η-q 0 by linarith) (surv_le (q 0+η))
    dsimp only [W]
    rw [h.1,zero_add, show tick s d 0=s by simp [tick],f.beginB _ hs _ (by linarith)]
    exact ⟨(f.base _ _ he).1,(f.base _ _ he).2,by linarith [hl.1],by linarith [hl.2]⟩
  constructor
  · intro q h
    let W (i : ℕ) := B (tick s d i) (q i + η)
    have hh : (∑ i ∈ range m, (flux d (G i) (q (i+1)) (q i) - 2*d*(d/η+η))) ≤
        ∑ i ∈ range m, (W (i+1) - W i) := by
      apply sum_le_sum
      intro i hi
      have a := mem_range.mp hi
      exact f.step_lo hd (tick_step _ _ _) he (h.nn a) (sub_nonneg.mp (h.2 _ a).1) (h.2 _ a).2
    rw [sum_sub_distrib,flux_sum h,sum_const,card_range,nsmul_eq_mul,sum_range_sub] at hh
    have h1 : W m ≤ Q (tick s d m)+2*η := (bd q h).2.1
    have h2 : 2*pot (q 0) ≤ W 0 := (bd q h).2.2.1
    linarith
  · obtain ⟨q,h,e⟩ := f.back hd he s m
    refine ⟨q,h,?_⟩
    let W (i : ℕ) := B (tick s d i) (q i + η)
    have hh : (∑ i ∈ range m, (W (i+1) - W i)) ≤
        ∑ i ∈ range m, (flux d (G i) (q (i+1)) (q i) + 2*d*(d/η+d) + 2*d*(G (i+1)-G i)) := by
      apply sum_le_sum
      intro i hi
      have a := mem_range.mp hi
      exact f.step_hi hd (tick_step _ _ _) he (h.nn a) (sub_nonneg.mp (h.2 _ a).1) (h.2 _ a).2 (e i a)
    rw [sum_range_sub,sum_add_distrib,sum_add_distrib,flux_sum h,sum_const,card_range,nsmul_eq_mul,
      ← mul_sum,sum_range_sub] at hh
    have h1 : Q (tick s d m) ≤ W m := (bd q h).1
    have h2 : W 0 ≤ 2*pot (q 0)+2*η := (bd q h).2.2.2
    have hg : G m-G 0 ≤ 1 := sub_le_self _ (f.fn _ ) |>.trans (f.fu _)
    nlinarith


lemma Flow.next : Next P Q := by
  intro s t hs hst ε he
  let η := ε / (8 * (1 + (t-s)))
  have hp : 0 < 1 + (t-s) := by linarith
  have hη : 0 < η := by unfold η; positivity
  have ha : η * (8 * (1 + (t-s))) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨min η (η*η), by positivity, ?_⟩
  intro m d hd hdd ht
  obtain ⟨hd1,hd2⟩ := lt_min_iff.mp hdd
  have hl : d/η ≤ η := (div_le_iff₀ hη).mpr hd2.le
  have hd3 : d ≤ ε := by nlinarith
  let G := F ∘ tick s d
  have tiny (x : ℝ) (hx : x ≤ η) :
      2*η + m*(2*d*(d/η+x)) + 2*d ≤ ε := by
    rw [show (m:ℝ)*(2*d*(d/η+x)) = 2*(t-s)*(d/η+x) by rw [← ht];ring]
    nlinarith [mul_le_mul_of_nonneg_left (show d/η+x ≤ 2*η by linarith) (sub_nonneg.mpr hst.le)]
  have a := f.scores hd hη hs m
  rw [show tick s d m = t from ht] at a
  refine ⟨G,f.fmono.comp (tick_mono s hd),fun _ => f.fn _,fun _ => f.fu _,?_,?_,?_⟩
  · intro i _
    have h := f.trace hd s hs i
    have hk := mul_le_of_le_one_right hd.le
      (show (F (tick s d i))^2 ≤ 1 by nlinarith [f.fn (tick s d i),f.fu (tick s d i)])
    change |sqPrefix d (F ∘ tick s d) i - P (tick s d i)| ≤ ε
    exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩
  · exact fun q h => (a.1 q h).trans (by linarith [tiny η le_rfl])
  · obtain ⟨q,h,hq⟩ := a.2
    exact ⟨q,h,hq.trans (by linarith [tiny d hd1.le])⟩
end


/-- Inequalities on the simultaneous limits of the forest observables.
F is the square root of the internal pair fraction. At nonpositive times
we switch off F and K. Forest zero has F = H = 1 at positive times. -/
structure Cascade (P F : ℕ → ℝ → ℝ) (B H K : ℕ → ℝ → ℝ → ℝ) : Prop where
  start : ∀ t, P 0 t = max t 0
  low : ∀ (j : ℕ) (t : ℝ), max (t - 2*(j:ℝ)) 0 ≤ P j t
  init : ∀ j t, t ≤ 0 → P j t = 0
  fn : ∀ j t, 0 ≤ F j t
  fu : ∀ j t, F j t ≤ 1
  fm : ∀ j, Monotone (F j)
  slope : ∀ j t u, t ≤ u →
    (u-t)*(F j t)^2 ≤ P j u-P j t ∧ P j u-P j t ≤ (u-t)*(F j u)^2
  head : ∀ t, 0 < t → ∀ x, 0 < x → (H 0 t x)^2 ≤ (F 0 t)^2
  beginB : ∀ j t, t ≤ 0 → ∀ x, 0 < x → B (j+1) t x = 2*pot x
  base : ∀ j t x, 0 < x → P (j+1) t ≤ B (j+1) t x ∧ B (j+1) t x ≤ P (j+1) t + 2*x
  ht : ∀ j t x, 0 < x → surv x ≤ H (j+1) t x ∧ H (j+1) t x ≤ 1
  hm : ∀ j x, 0 < x → Monotone (fun t => H (j+1) t x)
  lip : ∀ j t x y, 0 < x → x ≤ y → x * (H (j+1) t y-H (j+1) t x) ≤ y-x
  space : ∀ j t x y, 0 < x → x ≤ y →
    2*(y-x)*H (j+1) t x ≤ B (j+1) t y - B (j+1) t x ∧
      B (j+1) t y - B (j+1) t x ≤ 2*(y-x)*H (j+1) t y
  drift : ∀ j t u x, t ≤ u → 0 < x →
    (u-t)*K j t x ≤ B (j+1) u x - B (j+1) t x ∧
      B (j+1) u x - B (j+1) t x ≤ (u-t)*K j u x
  off : ∀ j t x, t ≤ 0 → 0 < x → speed (F j t) (H (j+1) t x) x = 0 ∧ K j t x = 0
  upper : ∀ j t x, 0 < t → 0 < x → K j t x ≤ speed (F j t) (H (j+1) t x) x ^ 2
  lower : ∀ j t x q, 0 < t → 0 < x → 0 < q →
    speed (F j t) (H (j+1) t x) x ^ 2 ≤ K j t x + 4*((H j t q)^2-(F j t)^2)

section
variable {P' F : ℕ → ℝ → ℝ} {B H K : ℕ → ℝ → ℝ → ℝ} (c : Cascade P' F B H K)
include c

lemma Cascade.kmono (j : ℕ) {t u x : ℝ} (h : t ≤ u) (hx : 0 < x) :
    K j t x ≤ K j u x := by
  rcases h.eq_or_lt with rfl|hu
  · exact le_rfl
  have a := c.drift j _ _ _ hu.le hx
  exact le_of_mul_le_mul_left (a.1.trans a.2) (sub_pos.mpr hu)

lemma Cascade.approx (j : ℕ)
    (prev : ∀ i, j = i+1 → Flow (P' i) (P' j) (F i) (B j) (H j))
    {t u : ℝ} (ht : 0 < t) (hu : t < u) {ε : ℝ} (he : 0 < ε) :
    ∃ q : ℝ, 0 < q ∧ (H j t q)^2 ≤ (F j u)^2 + ε := by
  cases j with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    have h := c.head _ ht _ one_pos
    nlinarith [c.fm 0 hu.le,c.fn 0 t]
  | succ j =>
    have g := prev j rfl
    have hd := sub_pos.mpr hu
    let q := (u-t)*ε/(2*(u-t)+2)
    have hq : 0 < q := by unfold q; positivity
    have eq : q*(2*(u-t)+2) = (u-t)*ε := div_mul_cancel₀ _ (by positivity)
    refine ⟨q,hq,?_⟩
    have h := (g.time t u q hu.le hq).1
    have l := (g.base t _ hq).1
    have r := (g.base u _ hq).2
    have a := (c.slope (j+1) t u hu.le).2
    let v := speed (F j t) (H (j+1) t q) q
    have b : H (j+1) t q ^ 2 ≤ v^2 + 2*q := by
      have hs := surv_lip le_rfl hq.le
      rw [surv_zero] at hs
      have y : H (j+1) t q - v ≤ q := by
        unfold v speed
        nlinarith [c.fn j t,surv_nn hq.le]
      have z := g.speed_ok t hq
      have hz : 0 ≤ v ∧ v ≤ 1 := z
      have h1 := g.ht t q hq
      nlinarith [surv_nn hq.le,mul_le_mul_of_nonneg_left y
        (show 0 ≤ H (j+1) t q + v by linarith [surv_nn hq.le])]
    apply le_of_mul_le_mul_left _ hd
    change (u-t)*v^2 ≤ _ at h
    linarith [mul_le_mul_of_nonneg_left b hd.le]


lemma Cascade.tight (j : ℕ)
    (prev : ∀ i, j = i+1 → Flow (P' i) (P' j) (F i) (B j) (H j))
    {t u x : ℝ} (hu : t < u) (hx : 0 < x) :
    speed (F j t) (H (j+1) t x) x ^ 2 ≤ K j u x := by
  rcases le_or_gt t 0 with ht|ht
  · have a := c.off j t x ht hx
    rw [a.1,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact a.2 ▸ c.kmono j hu.le hx
  let z := speed (F j t) (H (j+1) t x) x
  by_contra! h
  let ε := (z^2-K j u x)/10
  have he : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
  let S := (fun r => F j r ^ 2) '' Set.Ioo t u
  have hs : S.Nonempty := (Set.nonempty_Ioo.mpr hu).image _
  have hb : BddBelow S := ⟨0, by rintro _ ⟨r,_,rfl⟩;exact sq_nonneg _⟩
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right (sInf S) he)
  obtain ⟨v,hv,hvw⟩ := exists_between hw.1
  have hl : sInf S ≤ F j v ^ 2 := csInf_le hb ⟨v,⟨hv,hvw.trans hw.2⟩,rfl⟩
  obtain ⟨q,hq,ha⟩ := c.approx j prev (ht.trans hv) hvw he
  have hh := c.lower j _ _ _ (ht.trans hv) hx hq
  have hk := c.kmono j (hvw.trans hw.2).le hx
  have hz : 0 ≤ z := (speed_range (c.fn j t) (c.fu j t) hx.le
    (c.ht j _ _ hx).1 (c.ht j _ _ hx).2).1
  have hy : z ≤ speed (F j v) (H (j+1) v x) x := by
    unfold z speed
    have hm : H (j+1) t x ≤ H (j+1) v x := c.hm j _ hx hv.le
    nlinarith [c.fm j hv.le,surv_nn hx.le]
  have hsq := pow_le_pow_left₀ hz hy 2
  change F j w ^ 2 < _ at hw'
  change K j u x < z^2 at h
  unfold ε at *
  linarith

lemma Cascade.flow (j : ℕ) : Flow (P' j) (P' (j+1)) (F j) (B (j+1)) (H (j+1)) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    refine ⟨c.fm j,c.fn j,c.fu j,c.init j,c.beginB j,c.base j,c.slope j,c.ht j,c.lip j,?_,c.space j⟩
    intro t u x hu hx
    constructor
    · rcases hu.eq_or_lt with rfl|hu
      · simp
      have prev : ∀ i, j = i+1 → Flow (P' i) (P' j) (F i) (B j) (H j) := by
        rintro i rfl
        exact ih i (Nat.lt_succ_self i)
      let z := speed (F j t) (H (j+1) t x) x
      have a : Tendsto (fun v : ℝ => (u-v)*z^2) (𝓝[>] t) (𝓝 ((u-t)*z^2)) :=
        (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).mul_const _
      apply le_of_tendsto a
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with v hv hvu
      have lt : t < v := hv
      have le : v ≤ u := le_of_lt hvu
      have h₁ := c.tight j prev lt hx
      have h₂ := (c.drift j v u _ le hx).1
      have h₃ := (c.drift j t v _ lt.le hx).1
      have h₄ : 0 ≤ K j t x := by
        rcases le_or_gt t 0 with ht|ht
        · exact (c.off j _ _ ht hx).2.ge
        · exact (sq_nonneg _).trans (c.tight j prev (half_lt_self ht) hx)
      have h₅ := mul_nonneg (sub_nonneg.mpr lt.le) h₄
      exact (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr le)).trans (by linarith)
    · apply (c.drift j _ _ _ hu hx).2.trans
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu)
      rcases le_or_gt u 0 with h|h
      · rw [(c.off j _ _ h hx).2]; exact sq_nonneg _
      · exact c.upper j u x h hx
end


lemma Cascade.wave {F : ℕ → ℝ → ℝ} {B H K : ℕ → ℝ → ℝ → ℝ} (c : Cascade P F B H K) :
    Wave P := ⟨c.start,c.low,fun j => (c.flow j).next⟩


/- Vertex and pair averages on K_n. -/
section
variable {n : ℕ}

def av (f : Fin n → ℝ) := (∑ i, f i) / n
def pairs (f : Fin n → Fin n → ℝ) := av (fun i => av (f i))

lemma av_le {f g : Fin n → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
lemma av_nn {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)
lemma av_const [NeZero n] (r : ℝ) : av (n:=n) (fun _ => r) = r := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp [av]; field_simp [hn]
lemma av_add (f g : Fin n → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp only [av,sum_add_distrib,add_div]
lemma av_sub (f g : Fin n → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp only [av,sum_sub_distrib,sub_div]
lemma av_mul (f : Fin n → ℝ) (a : ℝ) : av (fun i => f i * a) = av f * a := by
  unfold av; rw [← sum_mul]; ring
lemma mul_av (a : ℝ) (f : Fin n → ℝ) : av (fun i => a * f i) = a * av f := by
  unfold av; rw [← mul_sum]; ring
lemma pairs_le {f g : Fin n → Fin n → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    pairs f ≤ pairs g := av_le fun i => av_le (h i)
lemma pairs_nn {f : Fin n → Fin n → ℝ} (h : ∀ i j, 0 ≤ f i j) :
    0 ≤ pairs f := av_nn fun i => av_nn (h i)
lemma pairs_swap (f : Fin n → Fin n → ℝ) :
    pairs (fun i j => f j i) = pairs f := by
  unfold pairs av; simp only [div_eq_mul_inv,← sum_mul]; rw [sum_comm]
lemma pairs_prod (f g : Fin n → ℝ) : pairs (fun i j => f i * g j) = av f * av g := by
  simp only [pairs,mul_av,av_mul]
lemma pairs_add (f g : Fin n → Fin n → ℝ) :
    pairs (fun i j => f i j + g i j) = pairs f + pairs g := by
  simp only [pairs,av_add]
lemma pairs_sub (f g : Fin n → Fin n → ℝ) :
    pairs (fun i j => f i j - g i j) = pairs f - pairs g := by
  simp only [pairs,av_sub]
lemma mul_pairs (a : ℝ) (f : Fin n → Fin n → ℝ) :
    pairs (fun i j => a * f i j) = a * pairs f := by simp only [pairs,mul_av]
lemma pairs_fst [NeZero n] (f : Fin n → ℝ) : pairs (fun i _ => f i) = av f := by
  simp only [pairs,av_const]
lemma pairs_snd [NeZero n] (f : Fin n → ℝ) : pairs (fun _ j => f j) = av f := by
  simp only [pairs,av_const]

abbrev Partn (n : ℕ) := Setoid (Fin n)
open scoped Classical
def hit (A : Partn n) (i j : Fin n) : ℝ := if A.r i j then 1 else 0
def sz (A : Partn n) (i : Fin n) := ∑ j, hit A i j
def row (A : Partn n) (i : Fin n) := av (hit A i)
def coll (A : Partn n) := pairs (hit A)
def mark (A : Partn n) (x : ℝ) (i : Fin n) := surv (x * sz A i)
def massH (A : Partn n) (x : ℝ) := av (mark A x)
def expo (A : Partn n) (x : ℝ) (i j : Fin n) := hit A i j * (1-mark A x i)

variable (A : Partn n)
lemma hit_yes {i j} (h : A.r i j) : hit A i j = 1 := if_pos h
lemma hit_no {i j} (h : ¬ A.r i j) : hit A i j = 0 := if_neg h
lemma hit_symm (i j) : hit A i j = hit A j i := by
  unfold hit; rw [show A.r i j ↔ A.r j i from ⟨A.symm,A.symm⟩]
lemma hit_nn (i j) : 0 ≤ hit A i j := by unfold hit; split <;> norm_num
lemma hit_le (i j) : hit A i j ≤ 1 := by unfold hit; split <;> norm_num
lemma hit_mono {A C : Partn n} (h : A ≤ C) (i j) : hit A i j ≤ hit C i j := by
  by_cases e : A.r i j
  · rw [hit_yes A e,hit_yes C (h e)]
  · rw [hit_no A e]; exact hit_nn _ _ _
lemma sz_mono {A C : Partn n} (h : A ≤ C) (i) : sz A i ≤ sz C i :=
  sum_le_sum fun _ _ => hit_mono h _ _
lemma sz_one (i) : 1 ≤ sz A i := by
  have h := single_le_sum (f:=hit A i) (fun j _ => hit_nn A i j) (mem_univ i)
  rwa [hit_yes A (A.refl i)] at h
lemma sz_pos (i) : 0 < sz A i := zero_lt_one.trans_le (sz_one _ _)
lemma sz_le (i) : sz A i ≤ n := by
  simpa [sz] using sum_le_sum (s:=univ) (fun j _ => hit_le A i j)
lemma sz_eq {i j} (h : A.r i j) : sz A i = sz A j := by
  apply sum_congr rfl
  intro k _
  unfold hit
  rw [show A.r i k ↔ A.r j k from ⟨A.trans (A.symm h),A.trans h⟩]
lemma row_eq {i j} (h : A.r i j) : row A i = row A j :=
  congrArg (· / (n:ℝ)) (sz_eq A h)
lemma row_nn (i) : 0 ≤ row A i := av_nn (hit_nn A i)
lemma coll_nn : 0 ≤ coll A := pairs_nn (hit_nn _)
lemma coll_le [NeZero n] : coll A ≤ 1 := by
  simpa only [coll,pairs,av_const] using pairs_le (fun i j => hit_le A i j)
lemma row_sq (i) : row A i ^ 2 ≤ coll A := by
  have h : av (fun j => hit A i j * row A i) ≤ av (row A) := by
    apply av_le;intro j
    by_cases hj : A.r i j
    · rw [hit_yes A hj,one_mul,row_eq A hj]
    · rw [hit_no A hj,zero_mul];exact row_nn _ _
  rw [av_mul] at h
  rw [sq]; exact h
lemma row_bound (i) : row A i ≤ Real.sqrt (coll A) :=
  Real.le_sqrt_of_sq_le (row_sq A i)
end


section
variable {n : ℕ} (A : Partn n)
lemma mark_low {x : ℝ} (hx : 0 ≤ x) (i) : surv x ≤ mark A x i :=
  surv_mono (le_mul_of_one_le_right hx (sz_one A i))
lemma mark_nn {x : ℝ} (hx : 0 ≤ x) (i) : 0 ≤ mark A x i :=
  (surv_nn hx).trans (mark_low A hx i)
lemma mark_le (x : ℝ) (i) : mark A x i ≤ 1 := surv_le _
lemma mark_eq {i j} (h : A.r i j) (x) : mark A x i = mark A x j := by
  rw [mark,mark,sz_eq A h]
lemma mark_mono {A C : Partn n} (h : A ≤ C) {x : ℝ} (hx : 0 ≤ x) (i) :
    mark A x i ≤ mark C x i := surv_mono (mul_le_mul_of_nonneg_left (sz_mono h _) hx)
lemma exp_mul_bound (a : ℝ) : a * Real.exp (-a) ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp a) (Real.exp_pos (-a)).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  linarith [Real.exp_pos (-a)]
lemma sz_mark {x : ℝ} (_hx : 0 < x) (i) : x*sz A i*(1-mark A x i) ≤ 1 := by
  rw [mark,surv,sub_sub_cancel]; exact exp_mul_bound _
lemma mark_lip {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (i) :
    x*(mark A y i-mark A x i) ≤ y-x := by
  have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x*sz A i-y*sz A i))
    (Real.exp_pos (-(x*sz A i))).le
  rw [← Real.exp_add,show -(x*sz A i)+(x*sz A i-y*sz A i) = -(y*sz A i) by ring] at a
  have b : mark A y i-mark A x i ≤ (y-x)*sz A i*(1-mark A x i) := by
    unfold mark surv; linarith
  linarith [mul_le_mul_of_nonneg_left b hx.le,mul_le_mul_of_nonneg_left
    (sz_mark A hx i) (sub_nonneg.mpr h)]
lemma expo_symm (x : ℝ) (i j) : expo A x i j = expo A x j i := by
  unfold expo
  rw [← hit_symm A i j]
  by_cases h : A.r i j
  · rw [mark_eq A h]
  · rw [hit_no A h,zero_mul,zero_mul]
lemma expo_bounds {x : ℝ} (hx : 0 ≤ x) (i j) :
    0 ≤ expo A x i j ∧ expo A x i j ≤ 1 :=
  ⟨mul_nonneg (hit_nn _ _ _) (sub_nonneg.mpr (mark_le A _ _)),
    (mul_le_of_le_one_right (hit_nn A i j) (sub_le_self _ (mark_nn A hx i))).trans (hit_le _ _ _)⟩
variable [NeZero n]
lemma npos (n : ℕ) [NeZero n] : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
lemma expo_bound {x : ℝ} (hx : 0 < x) :
    pairs (expo A x) ≤ 1 / n / x := by
  rw [← av_const (n:=n) (1 / n / x)]
  apply av_le
  intro i
  change av (fun j => hit A i j * (1-mark A x i)) ≤ _
  rw [av_mul]
  change sz A i / n * _ ≤ _
  have hn := npos n
  field_simp
  nlinarith [sz_mark A hx i]

lemma massH_bounds {x : ℝ} (hx : 0 ≤ x) : surv x ≤ massH A x ∧ massH A x ≤ 1 := by
  unfold massH
  exact ⟨by simpa only [av_const] using av_le (mark_low A hx),
    by simpa only [av_const] using av_le (mark_le A x)⟩
lemma massH_lip {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    x*(massH A y-massH A x) ≤ y-x := by
  simpa only [massH,av_const,mul_av,av_sub] using av_le (mark_lip A hx h)
end


section
variable {n : ℕ} (A D : Partn n)
def gain (A D : Partn n) (x : ℝ) (i j : Fin n) : ℝ :=
  hit A i j * (mark D x i * mark D x j) + hit D i j * (1-mark D x i * mark D x j)
def quad (A : Partn n) (f : Fin n → ℝ) := pairs (fun i j => hit A i j * (f i * f j))
def loss (A : Partn n) (f : Fin n → ℝ) := pairs (fun i j => (1-hit A i j) * (f i * f j))
lemma gain_symm (x : ℝ) (i j) : gain A D x i j = gain A D x j i := by
  unfold gain
  rw [hit_symm A i j,hit_symm D i j,mul_comm (mark D x i)]
lemma gain_bounds {x : ℝ} (hx : 0 ≤ x) (i j) :
    0 ≤ gain A D x i j ∧ gain A D x i j ≤ 1 := by
  have a := mul_nonneg (mark_nn D hx i) (mark_nn D hx j)
  have b := (mul_le_of_le_one_right (mark_nn D hx i) (mark_le D x j)).trans (mark_le D x i)
  unfold gain
  exact ⟨add_nonneg (mul_nonneg (hit_nn _ _ _) a) (mul_nonneg (hit_nn _ _ _) (sub_nonneg.mpr b)),
    by linarith [mul_le_of_le_one_left a (hit_le A i j),
      mul_le_of_le_one_left (sub_nonneg.mpr b) (hit_le D i j)]⟩
lemma gain_mono {A D A' D' : Partn n} (ha : A ≤ A') (hd : D ≤ D') (h : D ≤ A)
    {x : ℝ} (hx : 0 ≤ x) (i j) : gain A D x i j ≤ gain A' D' x i j := by
  have h1 := mul_le_mul (mark_mono hd hx i) (mark_mono hd hx j) (mark_nn D hx j) (mark_nn D' hx i)
  have h2 := (mul_le_of_le_one_right (mark_nn D' hx i) (mark_le D' x j)).trans (mark_le D' x i)
  unfold gain
  linarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hit_mono h i j)),
    mul_le_mul_of_nonneg_right (hit_mono ha i j) (mul_nonneg (mark_nn D' hx i) (mark_nn D' hx j)),
    mul_le_mul_of_nonneg_right (hit_mono hd i j) (sub_nonneg.mpr h2)]
lemma quad_loss (f : Fin n → ℝ) : quad A f + loss A f = (av f)^2 := by
  unfold quad loss
  rw [← pairs_add,sq,← pairs_prod]
  congr 1;funext i j;ring
lemma loss_nn {f : Fin n → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ loss A f :=
  pairs_nn fun _ _ => mul_nonneg (sub_nonneg.mpr (hit_le A _ _)) (mul_nonneg (h _) (h _))
lemma quad_le_gain {x : ℝ} (hx : 0 ≤ x) : quad A (mark D x) ≤ pairs (gain A D x) := by
  apply pairs_le
  intro i j
  exact le_add_of_nonneg_right (mul_nonneg (hit_nn D i j) (sub_nonneg.mpr
    ((mul_le_of_le_one_right (mark_nn D hx i) (mark_le D x j)).trans (mark_le D x i))))
lemma gain_split (x : ℝ) : pairs (gain A D x) = quad A (mark D x) + coll D - quad D (mark D x) := by
  unfold quad coll
  rw [← pairs_add,← pairs_sub]
  congr 1;funext i j;unfold gain;ring
lemma coll_quad [NeZero n] {x : ℝ} (hx : 0 < x) :
    coll A - quad A (mark A x) ≤ 2*(1 / n / x) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (expo_bound A hx) (by norm_num : (0:ℝ) ≤ 2))
  unfold coll quad
  rw [← pairs_sub,← mul_pairs]
  apply pairs_le;intro i j
  by_cases h : A.r i j
  · simp only [expo,hit_yes A h,mark_eq A h]; nlinarith [sq_nonneg (1-mark A x j)]
  · simp [expo,hit_no A h]

lemma quad_hi (f : Fin n → ℝ) (z : ℝ) (hz : 0 ≤ z) (h : ∀ i, z ≤ f i) [NeZero n] :
    quad A f ≤ (av f-(1-Real.sqrt (coll A))*z)^2 := by
  let y (i) := f i-z
  let b (i j) := hit A i j * y i
  have hb : pairs b ≤ av y * Real.sqrt (coll A) := by
    rw [← av_mul]
    apply av_le
    intro i
    unfold b
    rw [av_mul,mul_comm (y i)]
    exact mul_le_mul_of_nonneg_right (row_bound A i) (sub_nonneg.mpr (h i))
  have a : quad A f ≤ pairs (fun i j => y i*y j) + z*(pairs b + pairs (fun i j => b j i)) +
      z^2*coll A := by
    unfold coll
    rw [← pairs_add,← mul_pairs,← mul_pairs,← pairs_add,← pairs_add]
    apply pairs_le
    intro i j
    have k := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr (h i)) (sub_nonneg.mpr (h j)))
      (hit_le A i j)
    unfold b y
    rw [← hit_symm A i j]
    linarith
  rw [pairs_swap b,pairs_prod] at a
  have hy : av y = av f-z := by unfold y;rw [av_sub,av_const]
  apply a.trans
  rw [hy] at hb ⊢
  have hc := Real.sq_sqrt (coll_nn A)
  nlinarith [mul_le_mul_of_nonneg_left hb hz,congrArg (fun v => v*z^2) hc]
end


section
variable {n : ℕ} (A D : Partn n)
open scoped Classical
def touch (D : Partn n) (i : Fin n) : ℝ := if sz D i = 1 then 0 else 1
def remV (A D : Partn n) (q : ℝ) (i : Fin n) := touch D i * (1-mark A q i)
def remMass (A D : Partn n) (q : ℝ) := av (remV A D q)
lemma touch_nn (i) : 0 ≤ touch D i := by unfold touch;split <;> norm_num
lemma touch_le (i) : touch D i ≤ 1 := by unfold touch;split <;> norm_num
lemma rem_nn (q : ℝ) (i) : 0 ≤ remV A D q i :=
  mul_nonneg (touch_nn _ _) (sub_nonneg.mpr (mark_le _ _ _))
variable [NeZero n]
lemma gain_hi {x : ℝ} (hx : 0 < x) : pairs (gain A D x) ≤
    speed (Real.sqrt (coll A)) (massH D x) x ^ 2 + 2*(1 / n / x) := by
  rw [gain_split]
  unfold speed massH
  linarith [quad_hi A (mark D x) _ (surv_nn hx.le) (mark_low D hx.le),coll_quad D hx]
lemma massH_sq {q : ℝ} (hq : 0 < q) :
    coll A ≤ massH A q ^ 2 + 2*(1 / n / q) := by
  unfold massH
  linarith [coll_quad A hq,quad_loss A (mark A q),loss_nn A (mark_nn A hq.le)]

lemma gain_lo {x q : ℝ} (hx : 0 < x) (hq : 0 < q) :
    speed (massH A q) (massH D x) x ^ 2 ≤ pairs (gain A D x) +
      4*(massH A q ^ 2 - coll A + 2*(1 / n / q)) + 3*remMass A D q := by
  let g (i) := mark D x i-surv x+surv x * mark A q i
  have hz := surv_nn hx.le
  have gn (i) : 0 ≤ g i :=
    add_nonneg (sub_nonneg.mpr (mark_low D hx.le i)) (mul_nonneg hz (mark_nn A hq.le i))
  have gl (i) : g i ≤ mark D x i := by unfold g; nlinarith [mark_le A q i]
  have gt (i) : g i ≤ 2*mark A q i + remV A D q i := by
    unfold remV touch g
    split
    · rename_i h
      rw [mark, h,mul_one]
      nlinarith [surv_le x,mark_nn A hq.le i]
    · nlinarith [mark_le D x i,mark_nn A hq.le i,mark_le A q i]
  have a : quad A g ≤ quad A (mark D x) :=
    pairs_le fun i j => mul_le_mul_of_nonneg_left
      (mul_le_mul (gl i) (gl j) (gn _) (mark_nn D hx.le _)) (hit_nn _ _ _)
  have b : loss A g ≤ 4*loss A (mark A q) + pairs (fun i _ => remV A D q i) +
      2*pairs (fun _ j => remV A D q j) := by
    unfold loss
    rw [← mul_pairs,← mul_pairs,← pairs_add,← pairs_add]
    apply pairs_le
    intro i j
    have e : g i*g j ≤ 4*(mark A q i*mark A q j) + remV A D q i + 2*remV A D q j := by
      linarith [mul_le_mul_of_nonneg_right (gt i) (gn j),
        mul_le_mul_of_nonneg_left (gt j) (mark_nn A hq.le i),
        mul_le_of_le_one_right (rem_nn A D q i) ((gl j).trans (mark_le D x j)),
        mul_le_of_le_one_right (rem_nn A D q j) (mark_le A q i)]
    linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (hit_le A i j)),
      mul_nonneg (hit_nn A i j) (rem_nn A D q i),mul_nonneg (hit_nn A i j) (rem_nn A D q j)]
  rw [pairs_fst,pairs_snd] at b
  have eq : speed (massH A q) (massH D x) x = av g := by
    unfold g speed massH
    rw [av_add,av_sub,av_const,mul_av]
    ring
  rw [eq]
  unfold massH remMass
  linarith [quad_loss A g,quad_loss A (mark A q),coll_quad A hq,quad_le_gain A D hx.le]
end


section
variable {n : ℕ}
def Joined (A : Partn n) (a b i j : Fin n) :=
  A.r i j ∨ A.r i a ∧ A.r b j ∨ A.r i b ∧ A.r a j
lemma Joined.trans {A : Partn n} {a b i j k : Fin n}
    (h : Joined A a b i j) (g : Joined A a b j k) : Joined A a b i k := by
  rcases h with h|⟨h,h'⟩|⟨h,h'⟩ <;> rcases g with g|⟨g,g'⟩|⟨g,g'⟩
  · exact .inl (A.trans h g)
  · exact .inr (.inl ⟨A.trans h g,g'⟩)
  · exact .inr (.inr ⟨A.trans h g,g'⟩)
  · exact .inr (.inl ⟨h,A.trans h' g⟩)
  · exact .inr (.inl ⟨h,g'⟩)
  · exact .inl (A.trans h g')
  · exact .inr (.inr ⟨h,A.trans h' g⟩)
  · exact .inl (A.trans h g')
  · exact .inr (.inr ⟨h,g'⟩)
structure Merge (A C : Partn n) (a b : Fin n) : Prop where
  diff : ¬ A.r a b
  eq : ∀ i j, C.r i j ↔ Joined A a b i j

def blocks (A : Partn n) (f : ℝ → ℝ) := ∑ i, f (sz A i) / sz A i
def countB (A : Partn n) := blocks A (fun _ => 1)
def penalty (A : Partn n) (x : ℝ) := blocks A (fun r => surv (x*r))
variable {A C : Partn n} {a b : Fin n} (h : Merge A C a b)
include h
lemma Merge.sub : A ≤ C := fun {i j} e => (h.eq i j).mpr (.inl e)
lemma Merge.rel : C.r a b := (h.eq a b).mpr (.inr (.inl ⟨A.refl _,A.refl _⟩))
lemma Merge.rev : Merge A C b a := by
  refine ⟨fun e => h.diff (A.symm e), fun i j => ?_⟩
  rw [h.eq]; unfold Joined; tauto
lemma Merge.elsewhere {i} (ha : ¬ A.r i a) (hb : ¬ A.r i b) : sz C i = sz A i := by
  apply sum_congr rfl
  intro j _
  have e : C.r i j ↔ A.r i j := by rw [h.eq];simp [Joined,ha,hb]
  classical
  exact if_congr e rfl rfl
lemma Merge.size : sz C a = sz A a + sz A b := by
  unfold sz;rw [← sum_add_distrib]
  apply sum_congr rfl; intro i _
  by_cases ha : A.r a i
  · have hb : ¬ A.r b i := fun e => h.diff (A.trans ha (A.symm e))
    rw [hit_yes A ha,hit_no A hb, hit_yes C (h.sub ha),add_zero]
  · by_cases hb : A.r b i
    · rw [hit_no A ha,hit_yes A hb,hit_yes C (C.trans h.rel (h.sub hb)),zero_add]
    · have hc : ¬ C.r a i := by simp [h.eq,Joined,ha,hb]
      rw [hit_no C hc,hit_no A ha,hit_no A hb,add_zero]

lemma Merge.blocks (f : ℝ → ℝ) : JSM.blocks C f - JSM.blocks A f =
    f (sz A a+sz A b)-f (sz A a)-f (sz A b) := by
  let d (r : ℝ) := f r/r
  let g (i : Fin n) := d (sz C a) - d (sz A i)
  have he (i) : d (sz C i) - d (sz A i) = hit A a i*g a + hit A b i*g b := by
    by_cases ha : A.r a i
    · have hb : ¬ A.r b i := fun e => h.diff (A.trans ha (A.symm e))
      rw [hit_yes A ha,hit_no A hb,one_mul,zero_mul,add_zero,← sz_eq A ha,← sz_eq C (h.sub ha)]
    · by_cases hb : A.r b i
      · rw [hit_no A ha,hit_yes A hb,zero_mul,one_mul,zero_add,← sz_eq A hb,
          ← sz_eq C (C.trans h.rel (h.sub hb))]
      · rw [hit_no A ha,hit_no A hb,zero_mul,zero_mul,zero_add,
          h.elsewhere (fun e => ha (A.symm e)) (fun e => hb (A.symm e)),sub_self]
  change (∑ i, d (sz C i)) - ∑ i, d (sz A i) = _
  rw [← sum_sub_distrib, sum_congr rfl (fun i _ => he i),sum_add_distrib,← sum_mul,← sum_mul]
  change sz A a*g a + sz A b*g b = _
  unfold g d
  rw [h.size]
  have ha := sz_pos A a
  have hb := sz_pos A b
  field_simp
  ring

lemma Merge.count : countB C = countB A-1 := by
  unfold countB
  linarith [h.blocks (fun _ => 1)]
lemma Merge.penalty (x : ℝ) : JSM.penalty C x - JSM.penalty A x = -(mark A x a * mark A x b) := by
  unfold JSM.penalty
  rw [h.blocks]
  unfold mark surv
  rw [mul_add,neg_add,Real.exp_add]
  ring
end


section
variable {n : ℕ} {A D C : Partn n} {a b : Fin n}
lemma sz_two (h : A.r a b) (hne : a ≠ b) : 2 ≤ sz A a := by
  have u : ({a,b} : Finset (Fin n)) ⊆ univ := subset_univ _
  have g := sum_le_sum_of_subset_of_nonneg u (f:=hit A a) (fun j _ _ => hit_nn _ _ _)
  rw [sum_pair hne,hit_yes A (A.refl _), hit_yes A h, one_add_one_eq_two] at g
  exact g
lemma Merge.touch_le' (h : Merge D C a b) (i) :
    touch C i ≤ touch D i + (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  have hl := touch_le C i
  have hn := touch_nn D i
  by_cases e : i = a
  · rw [if_pos e]; split <;> linarith
  rw [if_neg e,add_zero]
  by_cases g : i = b
  · rw [if_pos g]; linarith
  rw [if_neg g,add_zero]
  by_cases k : sz D i = 1
  · have ha : ¬ D.r i a := fun u => by linarith [sz_two u e]
    have hb : ¬ D.r i b := fun u => by linarith [sz_two u g]
    unfold touch;rw [h.elsewhere ha hb]
  · rwa [show touch D i = 1 by unfold touch;rw [if_neg k]]

lemma Merge.rem_le (h : Merge D C a b) (ha : A.r a b) (q : ℝ) :
    remMass A C q ≤ remMass A D q + 2*expo A q a b / n := by
  let w (i : Fin n) := 1-mark A q i
  have e (i) : remV A C q i ≤ remV A D q i +
      (if i = a then w a else 0) + (if i = b then w b else 0) := by
    have u := mul_le_mul_of_nonneg_right (h.touch_le' i) (sub_nonneg.mpr (mark_le A q i))
    rw [add_mul,add_mul,ite_mul,ite_mul,one_mul,zero_mul] at u
    unfold remV w
    convert u using 1 <;> try rfl
    split <;> split <;> subst_vars <;> rfl
  have z := av_le e
  rw [av_add,av_add] at z
  apply z.trans
  change remMass A D q + _ + _ ≤ _
  simp only [av, sum_ite_eq',mem_univ,if_true,expo,hit_yes A ha,one_mul,w,← mark_eq A ha q]
  exact le_of_eq (by ring)

lemma rem_anti {A' : Partn n} (h : A ≤ A') (D : Partn n) {q : ℝ} (hq : 0 ≤ q) :
    remMass A' D q ≤ remMass A D q :=
  av_le fun i => mul_le_mul_of_nonneg_left (sub_le_sub_left (mark_mono h hq i) _) (touch_nn D i)

lemma penalty_nn (A : Partn n) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ penalty A x :=
  by unfold penalty blocks; exact sum_nonneg fun i _ => div_nonneg (mark_nn A hx i) (sz_pos A i).le
lemma penalty_le (A : Partn n) (x : ℝ) : penalty A x ≤ n * x := by
  have h (i : Fin n) : surv (x*sz A i)/sz A i ≤ x := by
    rw [div_le_iff₀ (sz_pos _ _)]
    unfold surv; linarith [Real.add_one_le_exp (-(x*sz A i))]
  simpa [penalty,blocks] using sum_le_sum (s:=univ) (fun i _ => h i)
def bias (A : Partn n) (x : ℝ) := 2*x - 2*penalty A x/n
lemma bias_bounds [NeZero n] (A : Partn n) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ bias A x ∧ bias A x ≤ 2*x := by
  have h := (div_le_iff₀ (npos n)).mpr (show 2*penalty A x ≤ 2*x*n by linarith [penalty_le A x])
  unfold bias
  exact ⟨sub_nonneg.mpr h,sub_le_self _ (by have := penalty_nn A hx;positivity)⟩

lemma bias_support [NeZero n] (A : Partn n) (x y : ℝ) :
    2*(y-x)*massH A x ≤ bias A y - bias A x := by
  have h (i : Fin n) : (y-x)*mark A x i ≤
      (y-x) - (surv (y*sz A i)/sz A i-surv (x*sz A i)/sz A i) := by
    have a := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x*sz A i-y*sz A i))
      (Real.exp_pos (-(x*sz A i))).le
    rw [← Real.exp_add,show -(x*sz A i)+(x*sz A i-y*sz A i) = -(y*sz A i) by ring] at a
    unfold mark surv
    have hsz := sz_pos A i
    field_simp
    linarith
  have a := av_le h
  rw [mul_av,av_sub,av_const,av_sub] at a
  unfold massH bias penalty blocks av
  unfold av at a
  rw [mul_div_assoc,mul_div_assoc]
  linarith
end


section
variable {n : ℕ}
lemma sz_bot (i : Fin n) : sz ⊥ i = 1 := by
  classical
  unfold sz
  rw [sum_eq_single i]
  · exact hit_yes (⊥ : Partn n) (show (⊥ : Partn n).r i i from rfl)
  · exact fun j _ h => hit_no _ (fun e => h (Eq.symm (show i=j from e)))
  · simp
lemma sz_top (i : Fin n) : sz ⊤ i = n := by
  unfold sz
  have e (i j : Fin n) : hit ⊤ i j = 1 := hit_yes _ trivial
  simp [e]
lemma count_bot (n : ℕ) : countB (⊥ : Partn n) = n := by simp [countB,blocks,sz_bot]
lemma bias_bot [NeZero n] (x : ℝ) : bias (⊥ : Partn n) x = 2*pot x := by
  have hn := npos n
  simp [bias,penalty,blocks,sz_bot,surv,pot]
  field_simp;ring
lemma massH_bot [NeZero n] (x : ℝ) : massH (⊥ : Partn n) x = surv x := by
  change av (fun i : Fin n => mark ⊥ x i) = _
  simp [mark,sz_bot,av_const]
lemma rem_bot (A : Partn n) (q : ℝ) : remMass A ⊥ q = 0 := by
  simp [remMass,av,remV,touch,sz_bot]
lemma count_top [NeZero n] : countB (⊤ : Partn n) = 1 := by
  have hn := npos n
  simp [countB,blocks,sz_top]
lemma coll_top [NeZero n] : coll (⊤ : Partn n) = 1 := by
  have e (i j : Fin n) : hit ⊤ i j = 1 := hit_yes _ trivial
  change av (fun i : Fin n => av (fun j => hit ⊤ i j)) = _
  simp only [e,av_const]
lemma count_anti {A C : Partn n} (h : A ≤ C) : countB C ≤ countB A :=
  sum_le_sum (s:=univ) fun i _ => one_div_le_one_div_of_le (sz_pos A i) (sz_mono h i)
lemma count_eq_top [NeZero n] {A : Partn n} (h : countB A ≤ 1) : A = ⊤ := by
  have he : countB A = countB (⊤ : Partn n) :=
    le_antisymm (h.trans (count_top (n:=n)).ge) (count_anti le_top)
  apply top_unique
  intro i j _
  by_contra e
  have lt : sz A i < sz ⊤ i := by
    apply sum_lt_sum (fun j _ => hit_mono (show A ≤ ⊤ from le_top) i j)
    exact ⟨j,mem_univ _, by rw [hit_no A e,hit_yes _ (show (⊤ : Partn n).r i j from trivial)];norm_num⟩
  exact he.not_gt (sum_lt_sum (fun k _ => one_div_le_one_div_of_le (sz_pos A k) (sz_mono le_top k))
    ⟨i,mem_univ _,one_div_lt_one_div_of_lt (sz_pos A i) lt⟩)
lemma count_coll [NeZero n] (A : Partn n) :
    countB A - 1 ≤ n * (1-coll A) := by
  have h (i : Fin n) : 1 / sz A i ≤ 1 + 1/(n:ℝ) - row A i := by
    change 1 / sz A i ≤ 1 + 1/(n:ℝ) - sz A i / n
    have hp := sz_pos A i
    have hn := npos n
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr (sz_one A i)) (sub_nonneg.mpr (sz_le A i))]
  have a := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
  change (∑ i, 1/sz A i) - 1 ≤ n*(1 - (∑ i, row A i)/n)
  have hn := npos n
  rw [mul_sub,mul_div_cancel₀ _ hn.ne']
  have e : (n:ℝ)*(1+1/n) = n+1 := by field_simp
  linarith
end


open OMA.S_arxiv_1906_01533
section
variable {n : ℕ}
abbrev ESet (n : ℕ) := Finset (Edge n)
abbrev leftV (e : Edge n) := e.1.1
abbrev rightV (e : Edge n) := e.1.2
def withinP (A : Partn n) (e : Edge n) := A.r (leftV e) (rightV e)
def part (s : ESet n) : Partn n where
  r := (toGraph n s).Reachable
  iseqv := ⟨SimpleGraph.Reachable.refl,SimpleGraph.Reachable.symm,SimpleGraph.Reachable.trans⟩

lemma part_mem {s : ESet n} {e} (h : e ∈ s) : withinP (part s) e :=
  SimpleGraph.Adj.reachable (G:=toGraph n s) ⟨e,h,.inl ⟨rfl,rfl⟩⟩

lemma part_le {s : ESet n} {A : Partn n} (h : ∀ e ∈ s, withinP A e) : part s ≤ A := by
  intro i j hij
  have h' : Relation.ReflTransGen (toGraph n s).Adj i j :=
    (SimpleGraph.reachable_iff_reflTransGen _ _).mp hij
  clear hij
  induction h' with
  | refl => exact A.refl _
  | tail _ ha ih =>
    apply A.trans ih
    obtain ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := ha
    · exact h _ he
    · exact A.symm (h _ he)

lemma part_mono {s t : ESet n} (h : s ⊆ t) : part s ≤ part t :=
  part_le fun _ he => part_mem (h he)
lemma part_empty : part (∅ : ESet n) = ⊥ := bot_unique (part_le (by simp))

lemma part_insert {s : ESet n} {e : Edge n} (h : withinP (part s) e) :
    part (insert e s) = part s := by
  apply le_antisymm _ (part_mono (subset_insert _ _))
  apply part_le;intro b hb
  rcases mem_insert.mp hb with rfl|hb
  · exact h
  · exact part_mem hb

lemma part_merge {s : ESet n} {e : Edge n} (h : ¬withinP (part s) e) :
    Merge (part s) (part (insert e s)) (leftV e) (rightV e) := by
  let A := part s
  let a := leftV e
  let b := rightV e
  let C : Partn n := ⟨Joined A a b,fun i => .inl (A.refl _), by
    rintro i j (g|⟨g,g'⟩|⟨g,g'⟩)
    · exact .inl (A.symm g)
    · exact .inr (.inr ⟨A.symm g',A.symm g⟩)
    · exact .inr (.inl ⟨A.symm g',A.symm g⟩),Joined.trans⟩
  have hc : part (insert e s) ≤ C := by
    apply part_le;intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact Or.inr (Or.inl ⟨A.refl _,A.refl _⟩)
    · exact Or.inl (part_mem hd)
  have ht := part_mono (subset_insert e s)
  let D := part (insert e s)
  have hd : D.r a b := part_mem (mem_insert_self e s)
  refine ⟨h,fun i j => ⟨fun u => hc u,?_⟩⟩
  rintro (g|⟨g,g'⟩|⟨g,g'⟩)
  · exact ht g
  · exact D.trans (ht g) (D.trans hd (ht g'))
  · exact D.trans (ht g) (D.trans (D.symm hd) (ht g'))
end


section
variable {n : ℕ}
def symEdge (e : Edge n) := Sym2.mk (leftV e) (rightV e)
lemma sym_inj : Function.Injective (symEdge (n:=n)) := by
  intro e d h
  rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact Subtype.ext (Prod.ext a b)
  · have he : leftV e < rightV e := e.2
    have hd : leftV d < rightV d := d.2
    change leftV e = rightV d at a
    change rightV e = leftV d at b
    rw [a,b] at he
    exact (not_lt.mpr he.le hd).elim

lemma edge_num (s : ESet n) : Nat.card (toGraph n s).edgeSet = s.card := by
  classical
  have e : (toGraph n s).edgeFinset = s.image symEdge := by
    ext z
    induction z using Sym2.inductionOn with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,mem_image]
      change (∃ e ∈ s, (leftV e = i ∧ rightV e = j) ∨ (leftV e = j ∧ rightV e = i)) ↔ _
      simp only [symEdge,Sym2.eq_iff]
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,e,card_image_of_injective _ sym_inj]

lemma tree_iff [NeZero n] (s : ESet n) : (toGraph n s).IsTree ↔
    part s = ⊤ ∧ s.card + 1 = n := by
  rw [SimpleGraph.isTree_iff_connected_and_card,edge_num,Nat.card_eq_fintype_card,Fintype.card_fin]
  apply and_congr_left'
  constructor
  · intro h;exact top_unique (fun i j _ => h.preconnected i j)
  · intro h
    refine SimpleGraph.Connected.mk ?_
    intro i j
    change (part s).r i j
    rw [h]
    trivial

lemma count_insert (e : Edge n) (s : ESet n) :
    countB (part s) - 1 ≤ countB (part (insert e s)) := by
  by_cases h : withinP (part s) e
  · rw [part_insert h]; linarith
  · exact (part_merge h).count.ge

lemma count_card_mono {s t : ESet n} (h : s ⊆ t) :
    countB (part s) + s.card ≤ countB (part t) + t.card := by
  suffices ∀ u : ESet n, countB (part s) + s.card ≤ countB (part (u ∪ s)) + (u ∪ s).card by
    simpa only [union_eq_left.mpr h] using this t
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert e u hu ih =>
    rw [insert_union]
    by_cases he : e ∈ u ∪ s
    · rwa [insert_eq_of_mem he]
    · rw [card_insert_of_notMem he]
      push_cast
      linarith [count_insert e (u ∪ s)]

lemma tree_sub [NeZero n] {s t : ESet n} (h : (toGraph n t).IsTree) (hs : s ⊆ t) :
    countB (part s) + s.card = n := by
  obtain ⟨hp,hc⟩ := (tree_iff t).mp h
  have a := count_card_mono hs
  have b := count_card_mono (empty_subset s)
  rw [hp,count_top] at a
  rw [part_empty,count_bot,card_empty,Nat.cast_zero] at b
  have hh : (t.card:ℝ)+1 = n := by exact_mod_cast hc
  linarith
end


/- Online Kruskal in all layers at once. The zero partition is indiscrete.
Entry j of the array stores the chosen edges for partition j+1. -/
abbrev Stack (n : ℕ) := ℕ → ESet n
section
variable {n : ℕ}
def lvl (S : Stack n) : ℕ → Partn n
  | 0 => ⊤
  | j+1 => part (S j)
def blank (n : ℕ) : Stack n := fun _ => ∅
def spent (S : Stack n) : ℕ → ESet n
  | 0 => ∅
  | j+1 => spent S j ∪ S j
def paid (S : Stack n) : ℕ → ℝ
  | 0 => 0
  | j+1 => paid S j + (S j).card
def takeE (S : Stack n) (e : Edge n) (j : ℕ) :=
  withinP (lvl S j) e ∧ ¬withinP (lvl S (j+1)) e
open scoped Classical in
def push (S : Stack n) (e : Edge n) : Stack n :=
  fun j => if takeE S e j then insert e (S j) else S j
structure Good (S : Stack n) : Prop where
  nest : ∀ j, lvl S (j+1) ≤ lvl S j
  rank : ∀ j, countB (lvl S (j+1)) + (S j).card = n

lemma blank_lvl (n j : ℕ) : lvl (blank n) (j+1) = ⊥ := part_empty
lemma blank_good (n) : Good (blank n) := by
  constructor
  · intro j;rw [blank_lvl];exact bot_le
  · intro j;rw [blank_lvl,count_bot];simp [blank]

variable {S : Stack n} {e : Edge n} {j : ℕ}
lemma push_yes (h : takeE S e j) : push S e j = insert e (S j) := if_pos h
lemma push_no (h : ¬takeE S e j) : push S e j = S j := if_neg h
lemma push_diff (h : takeE S e j) : e ∉ S j := fun a => h.2 (part_mem a)
lemma push_merge (h : takeE S e j) :
    Merge (lvl S (j+1)) (lvl (push S e) (j+1)) (leftV e) (rightV e) := by
  rw [lvl,lvl,push_yes h];exact part_merge h.2
lemma push_same (h : ¬takeE S e j) : lvl (push S e) (j+1) = lvl S (j+1) := by
  rw [lvl,lvl,push_no h]
lemma push_ext (S : Stack n) (e : Edge n) (j) : S j ⊆ push S e j := by
  unfold push;split
  · exact subset_insert _ _
  · exact Subset.rfl
lemma lvl_push (S : Stack n) (e : Edge n) (j) : lvl S j ≤ lvl (push S e) j := by
  cases j with
  | zero => exact le_rfl
  | succ j => exact part_mono (push_ext S e j)

variable (h : Good S)
include h
lemma Good.after (e : Edge n) : Good (push S e) := by
  constructor
  · intro j
    apply le_trans _ (lvl_push S e j)
    rw [lvl]
    apply part_le
    intro d hd
    by_cases a : takeE S e j
    · rw [push_yes a] at hd
      rcases mem_insert.mp hd with rfl|hd
      · exact a.1
      · exact h.nest j (part_mem hd)
    · rw [push_no a] at hd;exact h.nest j (part_mem hd)
  · intro j
    by_cases a : takeE S e j
    · rw [(push_merge a).count,push_yes a,card_insert_of_notMem (push_diff a)]
      push_cast
      linarith [h.rank j]
    · rw [push_same a,push_no a];exact h.rank _

lemma Good.paid_push (e : Edge n) (j) : paid (push S e) j - paid S j =
    1 - hit (lvl S j) (leftV e) (rightV e) := by
  induction j with
  | zero =>
    rw [paid,paid,hit_yes _ (show withinP (lvl S 0) e from trivial)];ring
  | succ j ih =>
    rw [paid,paid]
    by_cases k : withinP (lvl S (j+1)) e
    · have a : ¬takeE S e j := fun g => g.2 k
      rw [push_no a,hit_yes _ k]
      rw [hit_yes _ (show withinP (lvl S j) e from h.nest j k)] at ih
      linarith
    rw [hit_no _ k]
    by_cases u : withinP (lvl S j) e
    · have a : takeE S e j := ⟨u,k⟩
      rw [push_yes a,card_insert_of_notMem (push_diff a)]
      push_cast
      rw [hit_yes _ u] at ih;linarith
    · rw [push_no (show ¬takeE S e j from fun g => u g.1)]
      rw [hit_no _ u] at ih;linarith
end


section
variable {n : ℕ}
def obsP (S : Stack n) (m j : ℕ) := 2*((m:ℝ)-paid S j)/n
def obsB (S : Stack n) (m j : ℕ) (x : ℝ) := obsP S m (j+1) + bias (lvl S (j+1)) x
def obsH (S : Stack n) (j : ℕ) (x : ℝ) := massH (lvl S j) x
def obsK (S : Stack n) (j : ℕ) (x : ℝ) := gain (lvl S j) (lvl S (j+1)) x
def obsR (S : Stack n) (j : ℕ) (q : ℝ) := remMass (lvl S j) (lvl S (j+1)) q
def obsG (S : Stack n) (j : ℕ) := hit (lvl S j)
def shortfall (S : Stack n) (k : ℕ) := (k:ℝ)*((n:ℝ)-1)-paid S k

variable {S : Stack n} (h : Good S)
include h
lemma Good.Pstep (e : Edge n) (m j) :
    obsP (push S e) (m+1) j - obsP S m j = 2*obsG S j (leftV e) (rightV e)/n := by
  unfold obsP obsG
  rw [← sub_div]
  push_cast
  congr 1
  linarith [h.paid_push e j]

lemma Good.Bstep (e : Edge n) (m j) (x : ℝ) :
    obsB (push S e) (m+1) j x - obsB S m j x = 2*obsK S j x (leftV e) (rightV e)/n := by
  unfold obsB obsK gain bias
  rw [show ∀ a b c d r : ℝ, (a+(r-b))-(c+(r-d)) = a-c-(b-d) by intros;ring, h.Pstep,
    ← sub_div,← sub_div]
  congr 1
  unfold obsG
  by_cases a : takeE S e j
  · rw [hit_yes _ a.1,hit_no _ a.2]
    linarith [(push_merge a).penalty x]
  · rw [push_same a]
    by_cases k : withinP (lvl S (j+1)) e
    · rw [hit_yes _ k,hit_yes _ (show withinP (lvl S j) e from h.nest j k)]
      ring
    · have g : ¬withinP (lvl S j) e := fun u => a ⟨u,k⟩
      rw [hit_no _ g,hit_no _ k];ring

omit h in
lemma Rstep (S : Stack n) (e : Edge n) (j) {q : ℝ} (hq : 0 < q) :
    obsR (push S e) j q ≤ obsR S j q + 2*expo (lvl S j) q (leftV e) (rightV e)/n := by
  unfold obsR
  apply (rem_anti (lvl_push S e j) _ hq.le).trans
  by_cases a : takeE S e j
  · exact (push_merge a).rem_le a.1 _
  · rw [push_same a]; apply le_add_of_nonneg_right
    have := (expo_bounds (lvl S j) hq.le (leftV e) (rightV e)).1
    positivity

lemma Good.card_le [NeZero n] (j : ℕ) : ((S j).card:ℝ) ≤ (n:ℝ)-1 := by
  have a := count_anti (show lvl S (j+1) ≤ ⊤ from le_top)
  rw [count_top] at a
  linarith [h.rank j]
lemma Good.miss [NeZero n] (j : ℕ) : countB (lvl S (j+1)) - 1 =
    (n:ℝ)-1-(S j).card := by linarith [h.rank j]
lemma Good.short_nn [NeZero n] (k) : 0 ≤ shortfall S k := by
  unfold shortfall
  induction k with
  | zero => simp [paid]
  | succ k ih => rw [paid];push_cast;linarith [h.card_le k]
lemma Good.short_hi [NeZero n] (k) : shortfall S k ≤ (k:ℝ)*(countB (lvl S k)-1) := by
  unfold shortfall
  induction k with
  | zero => simp [paid]
  | succ k ih =>
    rw [paid];push_cast
    linarith [h.miss k,mul_le_mul_of_nonneg_left (count_anti (h.nest k)) (Nat.cast_nonneg (α:=ℝ) k)]
lemma Good.short_coll [NeZero n] (k) : shortfall S k ≤ (k:ℝ)*(n*(1-coll (lvl S k))) :=
  (h.short_hi k).trans (mul_le_mul_of_nonneg_left (count_coll _) (by positivity))
lemma Good.short_mono [NeZero n] : Monotone (shortfall S) := by
  apply monotone_nat_of_le_succ;intro j
  unfold shortfall
  rw [paid];push_cast;linarith [h.card_le j]
lemma Good.finish [NeZero n] {k} (g : shortfall S k < 1) {i} (hi : i < k) :
    (toGraph n (S i)).IsTree := by
  have a := (h.short_mono hi).trans_lt g
  have b := h.short_nn i
  unfold shortfall at a b;rw [paid] at a;push_cast at a
  have d : (n:ℝ) < (S i).card+1+1 := by linarith
  have d' : n < (S i).card+1+1 := by exact_mod_cast d
  have c : (S i).card+1 ≤ n := by exact_mod_cast (show ((S i).card:ℝ)+1 ≤ n by linarith [h.card_le i])
  have e : (S i).card+1 = n := by omega
  refine (tree_iff _).mpr ⟨count_eq_top ?_,e⟩
  change countB (lvl S (i+1)) ≤ _
  linarith [h.rank i, show ((S i).card:ℝ)+1 = n by exact_mod_cast e]
end


section
variable {n : ℕ}
def run (σ : ℕ → Edge n) : ℕ → Stack n
  | 0 => blank n
  | m+1 => push (run σ m) (σ m)
def seen (σ : ℕ → Edge n) (m : ℕ) : ESet n := (range m).image σ
def Fresh (σ : ℕ → Edge n) (m : ℕ) := Set.InjOn σ (Set.Iio m)
lemma Fresh.less {σ : ℕ → Edge n} {m l : ℕ} (h : Fresh σ l) (a : m ≤ l) : Fresh σ m :=
  Set.InjOn.mono (Set.Iio_subset_Iio a) h
lemma Fresh.new {σ : ℕ → Edge n} {m l : ℕ} (h : Fresh σ l) (a : m < l) : σ m ∉ seen σ m := by
  intro u
  obtain ⟨i,hi,e⟩ := mem_image.mp u
  have lt := mem_range.mp hi
  exact lt.ne (h (lt.trans a) a e)
lemma Fresh.card {σ : ℕ → Edge n} {m : ℕ} (h : Fresh σ m) : (seen σ m).card = m := by
  rw [seen,card_image_of_injOn,card_range]
  simpa [Fresh] using h
lemma seen_succ (σ : ℕ → Edge n) (m) : seen σ (m+1) = insert (σ m) (seen σ m) := by
  rw [seen,range_add_one,image_insert,seen]
lemma spent_mem {S : Stack n} {e : Edge n} {k : ℕ} : e ∈ spent S k ↔ ∃ j < k, e ∈ S j := by
  induction k with
  | zero => simp [spent]
  | succ k ih => rw [spent,mem_union,ih];exact Nat.exists_lt_succ_right.symm

variable (σ : ℕ → Edge n)
lemma run_good (m) : Good (run σ m) := by
  induction m with
  | zero => exact blank_good n
  | succ m ih => exact ih.after _
lemma run_congr {τ : ℕ → Edge n} {m} (h : ∀ i < m, σ i = τ i) : run σ m = run τ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [run,run,ih (fun i hi => h i (by omega)),h m (by omega)]
lemma run_mono (j) : Monotone (fun m => run σ m j) :=
  monotone_nat_of_le_succ fun _ => push_ext _ _ _
lemma lvl_mono (j) : Monotone (fun m => lvl (run σ m) j) :=
  monotone_nat_of_le_succ fun _ => lvl_push _ _ _
lemma spent_mono (j) : Monotone (fun m => spent (run σ m) j) := by
  intro m l h e he
  obtain ⟨i,hi,u⟩ := spent_mem.mp he
  exact spent_mem.mpr ⟨i,hi,run_mono σ i h u⟩
lemma run_sub (m j) : run σ m j ⊆ seen σ m := by
  induction m with
  | zero => exact empty_subset _
  | succ m ih =>
    rw [run,seen_succ]
    unfold push;split
    · exact insert_subset_insert _ ih
    · exact ih.trans (subset_insert _ _)
lemma run_old {m l} (a : m ≤ l) (h : Fresh σ l) (j) :
    run σ l j ∩ seen σ m = run σ m j := by
  induction l, a using Nat.le_induction with
  | base => exact inter_eq_left.mpr (run_sub _ _ _)
  | succ l a ih =>
    have hu : σ l ∉ seen σ m := fun g => h.new (Nat.lt_succ_self _) (image_mono σ (range_mono a) g)
    rw [run];unfold push
    split
    · rw [insert_inter_of_notMem hu]; exact ih (h.less (Nat.le_succ _))
    · exact ih (h.less (Nat.le_succ _))

lemma run_sat (m j) {e} (he : e ∈ seen σ m) (hs : e ∉ spent (run σ m) j) :
    withinP (lvl (run σ m) j) e := by
  induction m with
  | zero => simp [seen] at he
  | succ m ih =>
    rw [seen_succ] at he
    rcases mem_insert.mp he with rfl|he
    · clear ih
      induction j with
      | zero => trivial
      | succ j ih =>
        rw [spent,mem_union,not_or] at hs
        have old : ∀ k ≤ j, withinP (lvl (run σ m) k) (σ m) := by
          intro k hk
          induction k with
          | zero => trivial
          | succ k ih =>
            by_contra g
            have a : takeE (run σ m) (σ m) k := ⟨ih (by omega),g⟩
            exact hs.1 (spent_mem.mpr ⟨k,hk, by rw [run,push_yes a];exact mem_insert_self _ _⟩)
        by_cases a : withinP (lvl (run σ m) (j+1)) (σ m)
        · exact lvl_push _ _ _ a
        · exact (push_merge (show takeE (run σ m) (σ m) j from ⟨old _ le_rfl,a⟩)).rel
    · exact lvl_push _ _ _ (ih he (fun g => hs (spent_mono σ j (Nat.le_succ m) g)))
end


section
variable {n : ℕ} (σ : ℕ → Edge n)
lemma run_time {m j e} (u : e ∈ run σ m j) :
    ∃ i < m, σ i = e ∧ takeE (run σ i) e j := by
  induction m with
  | zero => exact False.elim ((notMem_empty e) u)
  | succ m ih =>
    rw [run] at u
    by_cases h : takeE (run σ m) (σ m) j
    · rw [push_yes h] at u
      rcases mem_insert.mp u with rfl|u
      · exact ⟨m,by omega,rfl,h⟩
      obtain ⟨i,hi,hg⟩ := ih u
      exact ⟨i,by omega,hg⟩
    · rw [push_no h] at u
      obtain ⟨i,hi,hg⟩ := ih u
      exact ⟨i,by omega,hg⟩

lemma run_disj {m} (h : Fresh σ m) (j) : Disjoint (run σ m j) (spent (run σ m) j) := by
  apply disjoint_left.mpr
  intro e he hh
  obtain ⟨k,hk,hu⟩ := spent_mem.mp hh
  obtain ⟨i,hi,ei,ai⟩ := run_time σ he
  obtain ⟨l,hl,el,al⟩ := run_time σ hu
  have g := h hi hl (ei.trans el.symm)
  subst l
  have ha : Antitone (lvl (run σ i)) := antitone_nat_of_succ_le (run_good σ i).nest
  exact al.2 (ha hk ai.1)

lemma run_rank [NeZero n] {l} (h : Fresh σ l) {m} (a : m ≤ l)
    {t : ESet n} (ht : (toGraph n t).IsTree) (j) (hd : Disjoint t (spent (run σ l) j)) :
    (t ∩ seen σ m).card ≤ (run σ l j ∩ seen σ m).card := by
  rw [run_old σ a h]
  have e : part (t ∩ seen σ m) ≤ lvl (run σ m) (j+1) := by
    apply part_le
    intro b hb
    obtain ⟨bt,bm⟩ := mem_inter.mp hb
    by_cases hy : b ∈ spent (run σ m) (j+1)
    · rw [spent,mem_union] at hy
      rcases hy with u|u
      · exact (disjoint_left.mp hd bt (spent_mono σ j a u)).elim
      · exact part_mem u
    · exact run_sat σ m _ bm hy
  have u := count_anti e
  have g := tree_sub ht (inter_subset_left (s₂:=seen σ m))
  have d := (run_good σ m).rank j
  exact_mod_cast (show ((t ∩ seen σ m).card:ℝ) ≤ (run σ m j).card by linarith)

lemma run_paid {m} (h : Fresh σ m) (j) : paid (run σ m) j = (spent (run σ m) j).card := by
  induction j with
  | zero => simp [paid,spent]
  | succ j ih =>
    rw [spent,card_union_of_disjoint (run_disj σ h j).symm,paid,ih,Nat.cast_add]

lemma run_spent_sub (m j) : spent (run σ m) j ⊆ seen σ m := by
  intro e he
  obtain ⟨k,_,u⟩ := spent_mem.mp he
  exact run_sub _ _ _ u
end


section
variable {n : ℕ} {σ : ℕ → Edge n} {ω : Edge n → ℝ}
def offset (ω : Edge n → ℝ) (s : ESet n) (x : ℝ) := weightOf n ω s - s.card*x

lemma offset_succ {m} (h : σ m ∉ seen σ m) (s : ESet n) (ω : Edge n → ℝ) (x : ℝ) :
    offset ω (s ∩ seen σ (m+1)) x = offset ω (s ∩ seen σ m) (ω (σ m)) -
      (s ∩ seen σ (m+1)).card*(x-ω (σ m)) := by
  rw [seen_succ]
  by_cases he : σ m ∈ s
  · rw [inter_insert_of_mem he]
    have hz : σ m ∉ s ∩ seen σ m := fun a => h (mem_inter.mp a).2
    unfold offset weightOf
    rw [card_insert_of_notMem hz,sum_insert hz];push_cast;ring
  · rw [inter_insert_of_notMem he]
    unfold offset;ring

lemma inter_step {s t r : ESet n} {e : Edge n} (h : e ∉ r) (g : s ∩ r = t ∩ r)
    (a : (s ∩ insert e r).card = (t ∩ insert e r).card) :
    s ∩ insert e r = t ∩ insert e r := by
  have hn : e ∉ t ∩ r := fun u => h (mem_inter.mp u).2
  by_cases hs : e ∈ s <;> by_cases ht : e ∈ t
  · rw [inter_insert_of_mem hs,inter_insert_of_mem ht,g]
  · rw [inter_insert_of_mem hs,inter_insert_of_notMem ht,g,card_insert_of_notMem hn] at a;omega
  · rw [inter_insert_of_notMem hs,inter_insert_of_mem ht,g,card_insert_of_notMem hn] at a;omega
  · rw [inter_insert_of_notMem hs,inter_insert_of_notMem ht,g]

lemma rank_opt {l} (h : Fresh σ l) (ho : StrictMonoOn (ω ∘ σ) (Set.Iio l)) {s t : ESet n}
    (hc : ∀ m ≤ l, (t ∩ seen σ m).card ≤ (s ∩ seen σ m).card)
    (m) (hm : m ≤ l) (x : ℝ) (hx : ∀ i < m, ω (σ i) < x) :
    offset ω (s ∩ seen σ m) x ≤ offset ω (t ∩ seen σ m) x ∧
    (offset ω (t ∩ seen σ m) x ≤ offset ω (s ∩ seen σ m) x → s ∩ seen σ m = t ∩ seen σ m) := by
  induction m generalizing x with
  | zero => simp [seen]
  | succ m ih =>
    have hl : m < l := hm
    have u := ih hl.le (ω (σ m)) (fun i hi => ho (hi.trans hl) hl hi)
    have a := h.new hl
    rw [offset_succ a,offset_succ a]
    have d := sub_pos.mpr (hx m (Nat.lt_succ_self _))
    have e : ((t ∩ seen σ (m+1)).card:ℝ) ≤ (s ∩ seen σ (m+1)).card := by
      exact_mod_cast hc _ hm
    have k := mul_le_mul_of_nonneg_right e d.le
    refine ⟨by linarith [u.1],fun g => ?_⟩
    have b := u.2 (by linarith)
    have c : (s ∩ seen σ (m+1)).card = (t ∩ seen σ (m+1)).card := by
      have ce : ((s ∩ seen σ (m+1)).card:ℝ) ≤ (t ∩ seen σ (m+1)).card :=
        le_of_mul_le_mul_right (by linarith [u.1]) d
      exact_mod_cast le_antisymm ce e
    rw [seen_succ] at c ⊢
    exact inter_step a b c

lemma weight_unique {l} (h : Fresh σ l) (ho : StrictMonoOn (ω ∘ σ) (Set.Iio l))
    (ha : seen σ l = univ) {s t : ESet n} (hc : ∀ m ≤ l, (t ∩ seen σ m).card ≤ (s ∩ seen σ m).card)
    (hs : s.card = t.card) (hw : weightOf n ω t ≤ weightOf n ω s) : s = t := by
  obtain ⟨x,hx⟩ := (Set.finite_range ω).bddAbove
  have u := rank_opt h ho hc l le_rfl (x+1) (fun i _ => (hx (Set.mem_range_self _)).trans_lt
    (lt_add_one _))
  rw [ha,inter_univ,inter_univ] at u
  apply u.2
  rw [offset,offset,hs]
  exact sub_le_sub_right hw _
end


section
variable {n : ℕ} {σ : ℕ → Edge n} {ω : Edge n → ℝ}
lemma first_of_finset {α : Type} {s : Finset α} (h : s.Nonempty) (a) :
    s.toList.headD a ∈ s := by
  rw [← mem_toList]
  cases hs : s.toList with
  | nil =>
    obtain ⟨i,hi⟩ := h
    have : i ∈ s.toList := mem_toList.mpr hi
    rw [hs] at this
    contradiction
  | cons => simp

lemma pick_opt {u s : ESet n} (ht : (toGraph n s).IsTree) (hd : Disjoint s u)
    (ω : Edge n → ℝ) :
    let t := pickTree n ω u
    (toGraph n t).IsTree ∧ Disjoint t u ∧ weightOf n ω t ≤ weightOf n ω s := by
  classical
  let C := (spanningTrees n).filter (fun t => Disjoint t u)
  have hs : s ∈ C := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hd⟩
  have hc : C.Nonempty := ⟨s,hs⟩
  let m := (C.image (keyOf n ω)).min' (hc.image _)
  have hm : m ∈ C.image (keyOf n ω) := min'_mem _ _
  obtain ⟨b,hb,hg⟩ := mem_image.mp hm
  let U := C.filter fun t => keyOf n ω t = m
  have hu : U.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hg⟩⟩
  have he : pickTree n ω u = U.toList.headD ∅ := by
    unfold pickTree
    dsimp only
    rw [dif_neg hc.ne_empty]
  intro t
  have hmem : t ∈ U := by unfold t;rw [he];exact first_of_finset hu ∅
  obtain ⟨a,g⟩ := mem_filter.mp hmem
  obtain ⟨atree,ad⟩ := mem_filter.mp a
  refine ⟨(mem_filter.mp atree).2,ad,?_⟩
  have hle : keyOf n ω t ≤ keyOf n ω s := g.le.trans (min'_le _ _ (mem_image_of_mem _ hs))
  exact (Prod.Lex.le_iff.mp hle).elim (fun e => le_of_lt e) (fun e => le_of_eq e.1)

variable [NeZero n] {l : ℕ}
lemma run_pick (h : Fresh σ l) (ho : StrictMonoOn (ω ∘ σ) (Set.Iio l))
    (ha : seen σ l = univ) (j) (ht : (toGraph n (run σ l j)).IsTree) :
    pickTree n ω (spent (run σ l) j) = run σ l j := by
  obtain ⟨u,d,v⟩ := pick_opt ht (run_disj σ h j) ω
  exact (weight_unique h ho ha (fun m hm => run_rank σ h hm u j d)
    (Nat.add_right_cancel (((tree_iff _).mp ht).2.trans ((tree_iff _).mp u).2.symm)) v).symm

lemma W_eq (h : Fresh σ l) (ho : StrictMonoOn (ω ∘ σ) (Set.Iio l))
    (ha : seen σ l = univ) {j} (hf : shortfall (run σ l) (j+1) < 1) :
    W n ω (j+1) = weightOf n ω (run σ l j) := by
  have ht {i} (hi : i < j+1) := (run_good σ l).finish hf hi
  have hu (i) (hi : i ≤ j) : usedEdges n ω i = spent (run σ l) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [usedEdges,ih (by omega),run_pick h ho ha _ (ht (by omega)),spent]
  rw [W,Nat.add_sub_cancel,hu j le_rfl,run_pick h ho ha _ (ht (by omega))]
end


def total (n : ℕ) := Fintype.card (Edge n)
section
variable {n : ℕ}
def onE (f : Fin n → Fin n → ℝ) (e : Edge n) := f (leftV e) (rightV e)
def TestFn (f : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, f i j = f j i) ∧ ∀ i j, 0 ≤ f i j ∧ f i j ≤ 1

lemma sum_onE (f : Fin n → Fin n → ℝ) :
    (∑ e, onE f e) = ∑ i, ∑ j, if i < j then f i j else 0 := by
  let p (a : Fin n × Fin n) := a.1 < a.2
  let : DecidablePred p := fun a => inferInstanceAs (Decidable (a.1 < a.2))
  let : Fintype (Subtype p) := Edge.fintype n
  let F (a : Fin n × Fin n) := f a.1 a.2
  have h := sum_subtype (p:=p) (F:=Edge.fintype n) (univ.filter p) (fun i => by simp) F
  change (∑ e : {a // p a}, F e.1) = _
  rw [← h,sum_filter,Fintype.sum_prod_type];try rfl

lemma sum_all (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) = 2 * (∑ e, onE f e) + ∑ i, f i i := by
  rw [sum_onE,two_mul]
  conv_rhs => lhs;rhs;rw [sum_comm]
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_ite_eq' univ i (fun j => f i j) |>.trans (if_pos (mem_univ i)),
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with e|e|e
  · simp [e,e.not_gt,Ne.symm e.ne]
  · subst j; simp
  · simp [e,e.not_gt,e.ne,hf j i]

lemma total_eq (n : ℕ) : 2*(total n:ℝ) + n = (n:ℝ)^2 := by
  have a := sum_all (n:=n) (fun _ _ => 1) (fun _ _ => rfl)
  simpa [total,onE,sq] using a.symm

lemma TestFn.mean [NeZero n] {f : Fin n → Fin n → ℝ} (hf : TestFn f) :
    0 ≤ pairs f ∧ pairs f ≤ 1 :=
  ⟨pairs_nn fun i j => (hf.2 i j).1,by
    simpa only [pairs,av_const] using pairs_le (fun i j => (hf.2 i j).2)⟩
lemma sum_pairs [NeZero n] (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    (n:ℝ)^2 * pairs f = 2*(∑ e, onE f e) + ∑ i, f i i := by
  rw [← sum_all f hf]
  have hn := npos n
  unfold pairs av
  simp only [div_eq_mul_inv,← sum_mul]
  field_simp

def degree (s : ESet n) (i : Fin n) : ℝ :=
  ∑ e ∈ s, ((if leftV e = i then (1:ℝ) else 0) + (if rightV e = i then 1 else 0))
lemma deg_sum (s : ESet n) (v : Fin n → ℝ) :
    ∑ i, degree s i * v i = ∑ e ∈ s, (v (leftV e) + v (rightV e)) := by
  unfold degree
  simp only [sum_mul, add_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp [sum_add_distrib]
lemma deg_mono {s t : ESet n} (h : s ⊆ t) (i) : degree s i ≤ degree t i := by
  exact sum_le_sum_of_subset_of_nonneg h (fun e _ _ => by split <;> split <;> norm_num)
lemma deg_le (s : ESet n) (i) : degree s i ≤ s.card := by
  have h (e : Edge n) : (if leftV e = i then (1:ℝ) else 0) + (if rightV e = i then 1 else 0) ≤ 1 := by
    have a : leftV e < rightV e := e.2
    split <;> split <;> first | norm_num;done | exact (a.ne (by subst_vars;first | rfl | symm;assumption)).elim
  simpa [degree] using sum_le_sum (s:=s) (fun e _ => h e)
end


section
variable {n : ℕ} (A : Partn n)
def cross (A : Partn n) (e : Edge n) := 1 - onE (hit A) e
def Clean (s : ESet n) := ∀ i, degree s i ≤ (n:ℝ)/8

lemma cross_nn (e : Edge n) : 0 ≤ cross A e := sub_nonneg.mpr (hit_le A _ _)
lemma cross_sum [NeZero n] : (∑ e, cross A e) = (n:ℝ)^2*(1-coll A)/2 := by
  have a := sum_pairs (hit A) (hit_symm A)
  have g (i) := hit_yes A (A.refl i)
  simp only [g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at a
  unfold cross coll
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  change (total n:ℝ) - _ = _
  linarith [total_eq n]
lemma cross_bound [NeZero n] (e : Edge n) :
    cross A e ≤ (1-row A (leftV e))+(1-row A (rightV e)) := by
  let a := leftV e
  let b := rightV e
  have h (i) : 1-hit A a b ≤ (1-hit A a i)+(1-hit A b i) := by
    by_cases ha : A.r a i
    · by_cases hb : A.r b i
      · rw [hit_yes A ha,hit_yes A hb,hit_yes A (A.trans ha (A.symm hb))];norm_num
      · rw [hit_yes A ha,hit_no A hb];linarith [hit_nn A a b]
    · rw [hit_no A ha];linarith [hit_nn A a b,hit_le A b i]
  simpa only [cross,onE,a,b,av_add,av_sub,av_const,row] using av_le h

lemma row_one [NeZero n] (i) : row A i ≤ 1 := by
  simpa only [row,av_const] using av_le (hit_le A i)
lemma cross_clean [NeZero n] {s : ESet n} (h : Clean s) :
    (∑ e ∈ s, cross A e) ≤ (n:ℝ)^2*(1-coll A)/8 := by
  apply (sum_le_sum (s:=s) (fun e _ => cross_bound A e)).trans
  rw [← deg_sum s (fun i => 1-row A i)]
  apply (sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (h i) (sub_nonneg.mpr (row_one A i)))).trans
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  change _ ≤ (n:ℝ)^2*(1-(∑ i, row A i)/n)/8
  have hn := npos n
  field_simp; exact le_of_eq (by ring)
lemma seen_cross (σ : ℕ → Edge n) (m k) :
    (∑ e ∈ seen σ m, cross (lvl (run σ m) k) e) =
    ∑ e ∈ spent (run σ m) k, cross (lvl (run σ m) k) e := by
  symm
  apply sum_subset (run_spent_sub σ m k)
  intro e he hu
  rw [cross,onE,hit_yes _ (run_sat σ m k he hu),sub_self]

lemma unseen_cross [NeZero n] (σ : ℕ → Edge n) (m k)
    (h : Clean (spent (run σ m) k)) :
    (n:ℝ)^2*(1-coll (lvl (run σ m) k))/4 ≤
      ∑ e ∈ univ \ seen σ m, cross (lvl (run σ m) k) e := by
  let A := lvl (run σ m) k
  have he := sum_sdiff (subset_univ (seen σ m)) (f:=cross A)
  unfold A at he
  rw [cross_sum,seen_cross] at he
  linarith [cross_clean (lvl (run σ m) k) h,
    mul_nonneg (sq_nonneg (n:ℝ)) (sub_nonneg.mpr (coll_le (lvl (run σ m) k)))]
end


/- Exposing the next position of a uniformly random permutation. -/
abbrev Draw (n : ℕ) := Fin (total n) ≃ Edge n
section
variable {n : ℕ}
def canonical (n : ℕ) : Draw n := (Fintype.equivFin (Edge n)).symm
variable [Nonempty (Edge n)]
def deal (s : Draw n) (i : ℕ) : Edge n :=
  if h : i < total n then s ⟨i,h⟩ else Classical.arbitrary _
lemma deal_lt (s : Draw n) {i} (hi : i < total n) : deal s i = s ⟨i,hi⟩ := dif_pos hi
lemma deal_fresh (s : Draw n) : Fresh (deal s) (total n) := by
  intro i hi j hj e
  rw [deal_lt s hi,deal_lt s hj] at e
  exact congrArg Fin.val (s.injective e)
lemma deal_all (s : Draw n) : seen (deal s) (total n) = univ := by
  apply eq_univ_of_forall
  intro e
  refine mem_image.mpr ⟨(s.symm e).val,mem_range.mpr (s.symm e).isLt,?_⟩
  rw [deal_lt _ (s.symm e).isLt];simp
lemma deal_sum (s : Draw n) {m} (hm : m ≤ total n) (f : Edge n → ℝ) :
    (∑ i ∈ range m, f (deal s i)) = ∑ e ∈ seen (deal s) m, f e := by
  symm
  apply sum_image
  exact fun i hi j hj => deal_fresh s ((mem_range.mp hi).trans_le hm) ((mem_range.mp hj).trans_le hm)
lemma deal_rest (s : Draw n) {m} (hm : m ≤ total n) (f : Edge n → ℝ) :
    (∑ i ∈ Ico m (total n), f (deal s i)) = ∑ e ∈ univ \ seen (deal s) m, f e := by
  have a := sum_range_add_sum_Ico (fun i => f (deal s i)) hm
  rw [deal_sum _ hm,deal_sum _ le_rfl,deal_all] at a
  linarith [sum_sdiff (subset_univ (seen (deal s) m)) (f:=f)]

def turn (p : Equiv.Perm (Fin (total n))) : Equiv.Perm (Draw n) where
  toFun s := p.trans s
  invFun s := p.symm.trans s
  left_inv s := by ext; simp
  right_inv s := by ext; simp

def Past (m : ℕ) (f : Draw n → Edge n → ℝ) :=
  ∀ s t, (∀ i < m, deal s i = deal t i) → f s = f t
lemma expose {m : ℕ} (hm : m < total n) (f : Draw n → Edge n → ℝ) (hf : Past m f) :
    ((total n:ℝ)-m) * ∑ s, f s (deal s m) =
      ∑ s, ∑ e ∈ univ \ seen (deal s) m, f s e := by
  have h (i) (hi : i ∈ Ico m (total n)) :
      (∑ s, f s (deal s i)) = ∑ s, f s (deal s m) := by
    obtain ⟨a,b⟩ := mem_Ico.mp hi
    let p := Equiv.swap (⟨m,hm⟩ : Fin (total n)) ⟨i,b⟩
    symm
    apply Eq.trans ((Equiv.sum_comp (turn p) (fun s => f s (deal s m))).symm)
    apply sum_congr rfl; intro s _
    have e (k) (hk : k < m) : deal (turn p s) k = deal s k := by
      rw [deal_lt _ (hk.trans hm),deal_lt _ (hk.trans hm)]
      change s (p _) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by exact fun g => hk.ne (congrArg Fin.val g))
        (by exact fun g => (hk.trans_le a).ne (congrArg Fin.val g))]
    rw [hf _ _ e,deal_lt _ hm,deal_lt _ b]
    simp [turn,p]
  simp_rw [← deal_rest _ hm.le]
  rw [sum_comm,sum_congr rfl h,sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hm.le]
end


section
variable {n : ℕ} [NeZero n]
open scoped Classical in
def safeZ (k : ℕ) (S : Stack n) : ℝ := if Clean (spent S k) then shortfall S k else 0
lemma safe_on {k S} (h : Clean (spent (n:=n) S k)) : safeZ k S = shortfall S k := if_pos h
lemma safe_off {k S} (h : ¬Clean (spent (n:=n) S k)) : safeZ k S = 0 := if_neg h
lemma safe_nn {S : Stack n} (h : Good S) (k : ℕ) : 0 ≤ safeZ k S := by
  unfold safeZ;split
  · exact h.short_nn _
  · exact le_rfl
lemma safe_le {S : Stack n} (h : Good S) (k : ℕ) : safeZ k S ≤ shortfall S k := by
  unfold safeZ;split
  · exact le_rfl
  · exact h.short_nn _
lemma safe_change {S : Stack n} {k} (h : Good S) (c : Clean (spent S k)) (e : Edge n) :
    cross (lvl S k) e ≤ safeZ k S - safeZ k (push S e) := by
  rw [safe_on c]
  apply le_trans _ (sub_le_sub_left (safe_le (h.after e) k) _)
  unfold cross onE shortfall
  linarith [h.paid_push e k]
lemma safe_change_off {S : Stack n} {k} (c : ¬Clean (spent S k)) (e : Edge n) :
    safeZ k (push S e) = 0 := by
  apply safe_off
  intro g
  apply c
  intro i
  suffices spent S k ⊆ spent (push S e) k from (deg_mono this _).trans (g _)
  intro d hd
  obtain ⟨j,hj,h⟩ := spent_mem.mp hd
  exact spent_mem.mpr ⟨j,hj,push_ext S e j h⟩

lemma safe_drift (σ : ℕ → Edge n) (k m : ℕ) :
    ((total n:ℝ)-m)*safeZ k (run σ m) ≤ 2*k*n *
      ∑ e ∈ univ \ seen σ m, (safeZ k (run σ m) - safeZ k (push (run σ m) e)) := by
  by_cases c : Clean (spent (run σ m) k)
  · have e : (total n:ℝ)-m ≤ (n:ℝ)^2/2 := by linarith [total_eq n,Nat.cast_nonneg (α:=ℝ) m]
    have a := run_good σ m
    have h := (unseen_cross σ m k c).trans (sum_le_sum (fun e _ => safe_change a c e))
    calc
      _ ≤ (n:ℝ)^2/2*safeZ k (run σ m) := mul_le_mul_of_nonneg_right e (safe_nn a _)
      _ ≤ (n:ℝ)^2/2*(k*(n*(1-coll (lvl (run σ m) k)))) :=
        mul_le_mul_of_nonneg_left ((safe_le a k).trans (a.short_coll _)) (by positivity)
      _ = 2*k*n*((n:ℝ)^2*(1-coll (lvl (run σ m) k))/4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  · simp [safe_off c,safe_change_off c]

variable [Nonempty (Edge n)]
def Zsum (n : ℕ) [Nonempty (Edge n)] (k m : ℕ) := ∑ s : Draw n, safeZ k (run (deal s) m)
lemma Zsum_nn (k m) : 0 ≤ Zsum n k m := sum_nonneg fun _ _ => safe_nn (run_good _ _) _
lemma Zsum_step (k : ℕ) {m} (hm : m < total n) :
    Zsum n k m ≤ 2*k*n*(Zsum n k m - Zsum n k (m+1)) := by
  let f (s : Draw n) (e : Edge n) := safeZ k (run (deal s) m) - safeZ k (push (run (deal s) m) e)
  have h : Past m f := by
    intro s t he
    unfold f;rw [run_congr _ he]
  have a := sum_le_sum (s:=univ) (fun s : Draw n => fun _ => safe_drift (deal s) k m)
  change (∑ s : Draw n, ((total n:ℝ)-m)*safeZ k (run (deal s) m)) ≤
    ∑ s, 2*k*n*∑ e ∈ univ \ seen (deal s) m, f s e at a
  rw [← mul_sum,← mul_sum,← expose hm f h] at a
  apply le_of_mul_le_mul_left _ (show 0 < (total n:ℝ)-m from sub_pos.mpr (by exact_mod_cast hm))
  unfold Zsum
  rw [← sum_sub_distrib,mul_left_comm ((total n:ℝ)-m)]
  exact a
end


lemma sum_weight_step (f : ℕ → ℝ) (l : ℕ) :
    ∑ i ∈ range l, (i+1:ℝ)*(f i-f (i+1)) = (∑ i ∈ range l, f i) - l*f l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih,sum_range_succ];push_cast;ring

lemma sum_weighted_drift {f : ℕ → ℝ} {l : ℕ} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, 0 ≤ f i)
    (h : ∀ i < l, f i ≤ c*(f i-f (i+1))) :
    ∑ i ∈ range l, (i+1:ℝ)*f i ≤ c^2*f 0 := by
  have a := sum_le_sum (s:=range l) (fun i hi => h i (mem_range.mp hi))
  rw [← mul_sum,sum_range_sub'] at a
  have b := sum_le_sum (s:=range l) (fun i hi =>
    mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)) (show 0 ≤ (i+1:ℝ) by positivity))
  simp_rw [mul_left_comm (_+1:ℝ) c] at b
  rw [← mul_sum,sum_weight_step] at b
  have u := hn l
  apply b.trans
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  nlinarith [Nat.cast_nonneg (α:=ℝ) l]

section
variable {n : ℕ} [Nonempty (Edge n)]
def burden (k : ℕ) (s : Draw n) :=
  ∑ i ∈ range (total n), (i+1:ℝ)*safeZ k (run (deal s) i)
def pop (n : ℕ) : ℝ := Fintype.card (Draw n)
lemma pop_pos (n : ℕ) : 0 < pop n := by
  let : Nonempty (Draw n) := ⟨canonical n⟩
  unfold pop;exact_mod_cast Fintype.card_pos
variable [NeZero n]
lemma burden_nn (k) (s : Draw n) : 0 ≤ burden k s :=
  sum_nonneg fun i _ => mul_nonneg (by positivity) (safe_nn (run_good _ _) _)
lemma sum_burden (k) : (∑ s : Draw n, burden k s) ≤ pop n * (4*(k:ℝ)^3*n^3) := by
  have h := sum_weighted_drift (l:=total n) (f:=Zsum n k) (c:=2*k*n)
    (by positivity) (Zsum_nn k) (fun _ => Zsum_step k)
  have a : Zsum n k 0 ≤ pop n * ((k:ℝ)*n) := by
    have b : paid (blank n) k = 0 := by
      clear h
      induction k with
      | zero => rfl
      | succ k ih => rw [paid,ih];simp [blank]
    have u (s : Draw n) : safeZ k (run (deal s) 0) ≤ (k:ℝ)*n := by
      apply (safe_le (blank_good n) k).trans
      unfold shortfall
      rw [b]; nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    simpa only [Zsum,sum_const,card_univ,nsmul_eq_mul,pop] using sum_le_sum (s:=univ) (fun i _ => u i)
  unfold burden
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact h.trans ((mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans (by exact le_of_eq (by ring)))
end


abbrev Probe (n : ℕ) := Stack n → Fin n → Fin n → ℝ
section
variable {n : ℕ} [Nonempty (Edge n)]
def rest (s : Draw n) (m) := univ \ seen (deal s) m
def predE (s : Draw n) (m : ℕ) (f : Fin n → Fin n → ℝ) :=
  (∑ e ∈ rest s m, onE f e) / ((total n:ℝ)-m)
def noise (f : Probe n) (m : ℕ) (s : Draw n) (e : Edge n) :=
  onE (f (run (deal s) m)) e - predE s m (f (run (deal s) m))
def err (f : Probe n) (m : ℕ) (s : Draw n) :=
  ∑ i ∈ range m, noise f i s (deal s i)
lemma rest_card (s : Draw n) {m} (h : m ≤ total n) :
    ((rest s m).card:ℝ) = (total n:ℝ)-m := by
  rw [rest,card_sdiff_of_subset (subset_univ _),((deal_fresh s).less h).card,card_univ]
  exact Nat.cast_sub h
lemma rem_pos {m} (h : m < total n) : 0 < (total n:ℝ)-m :=
  sub_pos.mpr (by exact_mod_cast h)
lemma test_sum {f : Fin n → Fin n → ℝ} (h : TestFn f) (s : ESet n) :
    0 ≤ ∑ e ∈ s, onE f e ∧ ∑ e ∈ s, onE f e ≤ s.card := by
  refine ⟨sum_nonneg (fun _ _ => (h.2 _ _).1),?_⟩
  simpa using sum_le_sum (s:=s) (f:=onE f) (g:=fun _ => 1) fun _ _ => (h.2 _ _).2
lemma noise_bound {f : Probe n} (hf : ∀ S, TestFn (f S)) {m} (hm : m < total n)
    (s : Draw n) (e : Edge n) : noise f m s e ^ 2 ≤ 1 := by
  have h := test_sum (hf (run (deal s) m)) (rest s m)
  rw [rest_card s hm.le] at h
  have h1 : 0 ≤ predE s m (f (run (deal s) m)) := div_nonneg h.1 (rem_pos hm).le
  have h2 : predE s m (f (run (deal s) m)) ≤ 1 := (div_le_one (rem_pos hm)).mpr h.2
  have a := (hf (run (deal s) m)).2 (leftV e) (rightV e)
  unfold noise onE
  nlinarith [a.1,a.2]
lemma noise_congr (f : Probe n) {m} {s t : Draw n} (h : ∀ i < m, deal s i = deal t i) :
    noise f m s = noise f m t := by
  have a : seen (deal s) m = seen (deal t) m := image_congr fun i hi => h i (mem_range.mp hi)
  funext e
  unfold noise predE rest
  rw [run_congr _ h,a]

lemma ortho (f : Probe n) {m} (hm : m < total n) :
    ∑ s : Draw n, err f m s * noise f m s (deal s m) = 0 := by
  let g (s : Draw n) (e : Edge n) := err f m s * noise f m s e
  have hg : Past m g := by
    intro s t h
    have a : err f m s = err f m t := by
      apply sum_congr rfl; intro i hi
      have u := mem_range.mp hi
      rw [h i u,noise_congr (m:=i) (s:=s) (t:=t) f (fun j hj => h _ (hj.trans u))]
    unfold g;rw [noise_congr f h,a]
  have a (s : Draw n) : ∑ e ∈ rest s m, g s e = 0 := by
    unfold g noise
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,rest_card s hm.le,predE,
      mul_div_cancel₀ _ (rem_pos hm).ne',sub_self,mul_zero]
  apply (mul_eq_zero.mp (show ((total n:ℝ)-m) * (∑ s, g s (deal s m)) = 0 from ?_)).resolve_left
    (rem_pos hm).ne'
  rw [expose hm g hg]
  exact sum_eq_zero (fun s _ => a s)

lemma err_bound {f : Probe n} (hf : ∀ S, TestFn (f S)) {m} (hm : m ≤ total n) :
    (∑ s : Draw n, err f m s ^ 2) ≤ pop n * m := by
  induction m with
  | zero => simp [err]
  | succ m ih =>
    have u : m < total n := hm
    have he (s : Draw n) : err f (m+1) s ^ 2 =
        err f m s ^ 2 + 2*(err f m s * noise f m s (deal s m)) + noise f m s (deal s m) ^ 2 := by
      unfold err;rw [sum_range_succ];ring
    simp_rw [he]
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,ortho f u,Nat.cast_succ]
    have a := sum_le_sum (s:=univ) (fun s _ => noise_bound hf u s (deal s m))
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at a
    change _ ≤ pop n at a
    linarith [ih u.le]
end


section
variable {n : ℕ} [Nonempty (Edge n)] [NeZero n]
lemma pred_close {f : Fin n → Fin n → ℝ} (hf : TestFn f) (s : Draw n)
    {m l} (hm : m ≤ l) (hl : l < total n) :
    |predE s m f-pairs f| ≤ ((n:ℝ)+l)/((total n:ℝ)-l) := by
  have h := test_sum hf (seen (deal s) m)
  rw [((deal_fresh s).less (hm.trans hl.le)).card] at h
  have a := sum_sdiff (subset_univ (seen (deal s) m)) (f:=onE f)
  have b := sum_pairs f hf.1
  have c : (∑ i, f i i) ≤ n := by simpa using sum_le_sum (s:=univ) fun i _ => (hf.2 i i).2
  have d : 0 ≤ ∑ i, f i i := sum_nonneg fun i _ => (hf.2 i i).1
  have w := mul_le_of_le_one_right (show 0 ≤ (n:ℝ)+2*m by positivity) hf.mean.2
  have z := mul_nonneg (show 0 ≤ (n:ℝ)+2*m by positivity) hf.mean.1
  have e : (total n:ℝ)*2*pairs f + n*pairs f = (n:ℝ)^2*pairs f := by
    rw [← add_mul,mul_comm (total n:ℝ),total_eq]
  have r := rem_pos (hm.trans_lt hl)
  apply le_trans _ (show ((n:ℝ)+m)/((total n:ℝ)-m) ≤ ((n:ℝ)+l)/((total n:ℝ)-l)
    from div_le_div₀ (by positivity) (by gcongr) (rem_pos hl) (by gcongr))
  rw [predE,rest,div_sub' r.ne',abs_div,abs_of_pos r]
  apply div_le_div_of_nonneg_right _ r.le
  exact abs_le.mpr ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩

def observed (s : Draw n) (m : ℕ) (f : Probe n) :=
  (2/(n:ℝ)) * ∑ i ∈ range m, onE (f (run (deal s) i)) (deal s i)
def integrated (s : Draw n) (m : ℕ) (f : Probe n) :=
  (2/(n:ℝ)) * ∑ i ∈ range m, pairs (f (run (deal s) i))

lemma obs_error {f : Probe n} (hf : ∀ S, TestFn (f S)) (s : Draw n)
    {m} (hm : m < total n) :
    |observed s m f - integrated s m f| ≤
      2*|err f m s / n| + (2*m/n)*(((n:ℝ)+m)/((total n:ℝ)-m)) := by
  let u i := onE (f (run (deal s) i)) (deal s i)
  let v i := predE s i (f (run (deal s) i))
  let w i := pairs (f (run (deal s) i))
  have h : |∑ i ∈ range m, (v i-w i)| ≤ m*(((n:ℝ)+m)/((total n:ℝ)-m)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range m)
      (fun i hi => pred_close (hf (run (deal s) i)) s (mem_range.mp hi).le hm)
  have e : observed s m f - integrated s m f =
      2*(err f m s / n) + 2/(n:ℝ)*(∑ i ∈ range m, (v i-w i)) := by
    change 2/(n:ℝ)*(∑ i ∈ range m, u i) - 2/n*(∑ i ∈ range m, w i) =
      2*((∑ i ∈ range m, (u i-v i))/n) + _
    rw [sum_sub_distrib,sum_sub_distrib];ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos (show 0 < 2/(n:ℝ) by have := npos n;positivity)]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/(n:ℝ))).trans (le_of_eq (by ring))
end


section
variable {n : ℕ}
def proG (j : ℕ) : Probe n := fun S => obsG S j
def proK (j : ℕ) (x : ℝ) : Probe n := fun S => obsK S j x
def proR (j : ℕ) (q : ℝ) : Probe n := fun S => expo (lvl S j) q
lemma testG (j) (S : Stack n) : TestFn (proG j S) :=
  ⟨hit_symm _,fun i j => ⟨hit_nn _ i j,hit_le _ i j⟩⟩
lemma testK (j) {x} (hx : 0 < x) (S : Stack n) : TestFn (proK j x S) :=
  ⟨gain_symm _ _ _,gain_bounds _ _ hx.le⟩
lemma testR (j) {q} (hq : 0 < q) (S : Stack n) : TestFn (proR j q S) :=
  ⟨expo_symm _ _,expo_bounds _ hq.le⟩
lemma pairG_mono (σ : ℕ → Edge n) (j) :
    Monotone (fun i => pairs (proG j (run σ i))) := by
  intro i k h;exact pairs_le (hit_mono (lvl_mono σ j h))
lemma pairK_mono (σ : ℕ → Edge n) (j) {x} (hx : 0 < x) :
    Monotone (fun i => pairs (proK j x (run σ i))) := by
  intro i k h
  exact pairs_le (gain_mono (lvl_mono σ j h) (lvl_mono σ (j+1) h) ((run_good σ i).nest j) hx.le)
lemma h_mono (σ : ℕ → Edge n) (j) {x} (hx : 0 < x) :
    Monotone (fun i => obsH (run σ i) j x) := by
  intro i k h;exact av_le (mark_mono (lvl_mono σ j h) hx.le)

variable [Nonempty (Edge n)] [NeZero n]
def clockR (n m : ℕ) := 2*(m:ℝ)/n
lemma drift_sand (s : Draw n) (f : Probe n)
    (h : Monotone (fun i => pairs (f (run (deal s) i)))) {m l} (u : m ≤ l) :
    (clockR n l-clockR n m)*pairs (f (run (deal s) m)) ≤ integrated s l f-integrated s m f ∧
    integrated s l f-integrated s m f ≤ (clockR n l-clockR n m)*pairs (f (run (deal s) l)) := by
  let g i := pairs (f (run (deal s) i))
  have he : integrated s l f-integrated s m f = 2/(n:ℝ)*∑ i ∈ Ico m l, g i := by
    unfold integrated
    rw [← mul_sub,← sum_range_add_sum_Ico _ u,add_sub_cancel_left]
  have ec (r : ℝ) : (clockR n l-clockR n m)*r = 2/(n:ℝ)*∑ _ ∈ Ico m l, r := by
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub u]
    unfold clockR;ring
  rw [he,ec,ec]
  exact ⟨mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => h (mem_Ico.mp hi).1)) (by positivity),
    mul_le_mul_of_nonneg_left (sum_le_sum (fun i hi => h (mem_Ico.mp hi).2.le)) (by positivity)⟩

lemma obs_G (s : Draw n) (m j) : observed s m (proG j) = obsP (run (deal s) m) m j := by
  have a := sum_range_sub (fun i => obsP (run (deal s) i) i j) m
  have b : paid (blank n) j = 0 := by
    clear a;induction j with
    | zero => rfl
    | succ j ih => rw [paid,ih];simp [blank]
  have e : obsP (run (deal s) 0) 0 j = 0 := by simp [obsP,run,b]
  rw [e,sub_zero] at a
  rw [← a,observed,mul_sum]
  apply sum_congr rfl;intro i _
  rw [run,(run_good _ _).Pstep]
  unfold proG onE;ring

lemma obs_K (s : Draw n) (m j x) :
    observed s m (proK j x) = obsB (run (deal s) m) m j x - 2*pot x := by
  have a := sum_range_sub (fun i => obsB (run (deal s) i) i j x) m
  have b := (obs_G s 0 (j+1)).symm
  have e : obsB (run (deal s) 0) 0 j x = 2*pot x := by
    rw [obsB,b,run,blank_lvl,bias_bot];simp [observed]
  rw [e] at a
  rw [← a,observed,mul_sum]
  apply sum_congr rfl;intro i _
  rw [run,(run_good _ _).Bstep]
  unfold proK onE;ring
lemma obs_R (s : Draw n) (m j) {q} (hq : 0 < q) :
    obsR (run (deal s) m) j q ≤ observed s m (proR j q) := by
  induction m with
  | zero => simp [obsR,run,blank_lvl,rem_bot,observed]
  | succ m ih =>
    rw [run]
    apply (Rstep _ _ _ hq).trans
    unfold observed proR onE at ih ⊢
    rw [sum_range_succ,mul_add]
    exact add_le_add ih (le_of_eq (by ring))
lemma drift_R (s : Draw n) (m j) {q} (hq : 0 < q) :
    integrated s m (proR j q) ≤ clockR n m*(1/n/q) := by
  have a := sum_le_sum (s:=range m) fun i _ => expo_bound (lvl (run (deal s) i) j) hq
  rw [sum_const,card_range,nsmul_eq_mul] at a
  exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2/(n:ℝ))).trans
    (le_of_eq (by unfold clockR;ring))
end


/- Simultaneous deterministic limits along an ultrafilter of samples. -/
structure World where
  n : ℕ
  h : 2 ≤ n
  s : Draw n
  ω : Edge n → ℝ

lemma edges_exist {n} (h : 2 ≤ n) : Nonempty (Edge n) :=
  ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩), show (0:ℕ) < 1 by decide⟩⟩
instance (w : World) : NeZero w.n := ⟨by have := w.h;omega⟩
instance (w : World) : Nonempty (Edge w.n) := edges_exist w.h
abbrev WF := Ultrafilter World
def sizeR (w : World) : ℝ := w.n
def idx (n : ℕ) (t : ℝ) := ⌊n * max t 0 / 2⌋₊
def atT (w : World) (t : ℝ) := run (deal w.s) (idx w.n t)
def clockT (w : World) (t : ℝ) := clockR w.n (idx w.n t)
def valP (j : ℕ) (t : ℝ) (w : World) := obsP (atT w t) (idx w.n t) j
def valB (j : ℕ) (t x : ℝ) (w : World) := obsB (atT w t) (idx w.n t) j x
def valH (j : ℕ) (t x : ℝ) (w : World) := obsH (atT w t) j x
def valG (j : ℕ) (t : ℝ) (w : World) := coll (lvl (atT w t) j)
def valK (j : ℕ) (t x : ℝ) (w : World) := pairs (obsK (atT w t) j x)
def valR (j : ℕ) (t q : ℝ) (w : World) := obsR (atT w t) j q

def ul (L : WF) (f : World → ℝ) := limUnder (L : Filter World) f
def LP (L : WF) (j t) := ul L (valP j t)
def LB (L : WF) (j t x) := ul L (valB j t x)
def LH (L : WF) (j t x) := ul L (valH j t x)
def LG (L : WF) (j t) := ul L (valG j t)
def LK (L : WF) (j t x) := ul L (valK j t x)
def rootF (L : WF) (j : ℕ) (t : ℝ) := if 0 < t then Real.sqrt (LG L j t) else 0
def rootK (L : WF) (j : ℕ) (t x : ℝ) := if 0 < t then LK L j t x else 0
def Large (L : WF) := Tendsto World.n (L : Filter World) atTop
structure Accurate (L : WF) : Prop where
  big : Large L
  noise : ∀ (f : ∀ n, Probe n), (∀ n S, TestFn (f n S)) → ∀ t,
    Tendsto (fun w => err (f w.n) (idx w.n t) w.s / sizeR w) (L : Filter World) (𝓝 0)

lemma ul_conv {a b : ℝ} {f : World → ℝ} (L : WF) (h : ∀ w, a ≤ f w ∧ f w ≤ b) :
    Tendsto f (L : Filter World) (𝓝 (ul L f)) := by
  apply tendsto_nhds_limUnder
  have e : Set.Icc a b ∈ L.map f := show ∀ᶠ w in (L : Filter World), f w ∈ Set.Icc a b from
    Eventually.of_forall h
  obtain ⟨z,_,g⟩ := isCompact_iff_ultrafilter_le_nhds'.mp isCompact_Icc _ e
  rw [Ultrafilter.coe_map] at g
  exact ⟨z,g⟩

lemma idx_zero (n) {t} (ht : t ≤ 0) : idx n t = 0 := by simp [idx,max_eq_right ht]
lemma idx_mono (n) : Monotone (idx n) := by
  intro s t h; unfold idx;apply Nat.floor_mono;gcongr
lemma idx_le (n t) : (idx n t:ℝ) ≤ n * max t 0 / 2 := Nat.floor_le (by positivity)
lemma idx_lt {n : ℕ} {t : ℝ} (h : max t 0 + 1 < n) : idx n t < total n := by
  have hn : 0 < (n:ℝ) := by linarith [le_max_right t 0]
  have g : (idx n t:ℝ) < total n := by
    nlinarith [idx_le n t,total_eq n,mul_lt_mul_of_pos_left h hn]
  exact_mod_cast g
lemma size_pos (w) : 0 < sizeR w := npos _
lemma clock_bounds (w : World) (t) :
    max t 0 - 2/sizeR w ≤ clockT w t ∧ clockT w t ≤ max t 0 := by
  have h := npos w.n
  have l := idx_le w.n t
  have u : (w.n:ℝ)*max t 0 / 2 < (idx w.n t:ℝ)+1 := Nat.lt_floor_add_one _
  unfold clockT clockR sizeR
  constructor <;> field_simp <;> linarith
section
variable {L : WF} (h : Large L)
include h
lemma Large.grow : Tendsto sizeR (L : Filter World) atTop :=
  tendsto_natCast_atTop_atTop.comp h
lemma Large.inv : Tendsto (fun w => 1/sizeR w) (L : Filter World) (𝓝 0) := by
  simp only [one_div]
  exact h.grow.inv_tendsto_atTop
lemma Large.room (t : ℝ) : ∀ᶠ w in (L : Filter World), idx w.n t < total w.n :=
  (h.grow.eventually (eventually_gt_atTop (max t 0+1))).mono fun _ a => idx_lt a
lemma Large.clock (t : ℝ) :
    Tendsto (fun w => clockT w t) (L : Filter World) (𝓝 (max t 0)) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
    (fun w => (clock_bounds w t).1) (fun w => (clock_bounds w t).2)
  simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=max t 0)).sub (h.inv.const_mul 2)
end


lemma paid_nn {n} (S : Stack n) (j) : 0 ≤ paid S j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [paid];positivity
lemma pay_limit {n} (σ : ℕ → Edge n) (m j : ℕ) : paid (run σ m) j ≤ m := by
  induction m with
  | zero =>
    rw [run,Nat.cast_zero];induction j with
    | zero => exact le_rfl
    | succ j ih => rw [paid]; simpa [blank] using (show paid (blank n) j ≤ 0 from ih)
  | succ m ih =>
    rw [run,Nat.cast_succ]
    linarith [(run_good σ m).paid_push (σ m) j,hit_nn (lvl (run σ m) j) (leftV (σ m)) (rightV (σ m))]

lemma valP_le (j t w) : 0 ≤ valP j t w ∧ valP j t w ≤ max t 0 := by
  unfold valP obsP
  exact ⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (pay_limit _ _ _))) (by positivity),
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_self _ (paid_nn (atT w t) j)) (by norm_num : (0:ℝ) ≤ 2)) (Nat.cast_nonneg _)).trans
      (clock_bounds w t).2⟩
lemma valP_lo (j : ℕ) (t w) : clockT w t - 2*(j:ℝ) ≤ valP j t w := by
  have a := (run_good (deal w.s) (idx w.n t)).short_nn j
  unfold shortfall at a
  unfold valP obsP atT clockT clockR
  have h := npos w.n
  field_simp; linarith [Nat.cast_nonneg (α:=ℝ) j]

lemma valB_le (j t w) {x} (hx : 0 < x) : valP (j+1) t w ≤ valB j t x w ∧
    valB j t x w ≤ valP (j+1) t w + 2*x := by
  unfold valB obsB valP
  have a := bias_bounds (lvl (atT w t) (j+1)) hx.le
  exact ⟨le_add_of_nonneg_right a.1,add_le_add le_rfl a.2⟩

section
variable (L : WF)
lemma convP (j t) : Tendsto (valP j t) (L : Filter World) (𝓝 (LP L j t)) :=
  ul_conv L (valP_le j t)
lemma convG (j t) : Tendsto (valG j t) (L : Filter World) (𝓝 (LG L j t)) :=
  ul_conv (a:=0) (b:=1) L fun _ => ⟨coll_nn _,coll_le _⟩
lemma convB (j t) {x} (hx : 0 < x) :
    Tendsto (valB j t x) (L : Filter World) (𝓝 (LB L j t x)) :=
  ul_conv (a:=0) (b:=max t 0+2*x) L fun w =>
    ⟨(valP_le (j+1) t w).1.trans (valB_le j t w hx).1,
      (valB_le j t w hx).2.trans (add_le_add (valP_le (j+1) t w).2 le_rfl)⟩
lemma convH (j t) {x} (hx : 0 < x) :
    Tendsto (valH j t x) (L : Filter World) (𝓝 (LH L j t x)) :=
  ul_conv (a:=surv x) (b:=1) L fun _ => massH_bounds _ hx.le
lemma convK (j t) {x} (hx : 0 < x) :
    Tendsto (valK j t x) (L : Filter World) (𝓝 (LK L j t x)) :=
  ul_conv (a:=0) (b:=1) L fun _ => (testK j hx _).mean
lemma limG (j t) : 0 ≤ LG L j t ∧ LG L j t ≤ 1 :=
  ⟨ge_of_tendsto (convG L j t) (Eventually.of_forall fun _ => coll_nn _),
   le_of_tendsto (convG L j t) (Eventually.of_forall fun _ => coll_le _)⟩
lemma limH (j t) {x} (hx : 0 < x) : surv x ≤ LH L j t x ∧ LH L j t x ≤ 1 :=
  ⟨ge_of_tendsto (convH L j t hx) (Eventually.of_forall fun _ => (massH_bounds _ hx.le).1),
   le_of_tendsto (convH L j t hx) (Eventually.of_forall fun _ => (massH_bounds _ hx.le).2)⟩

lemma limF (j t) : 0 ≤ rootF L j t ∧ rootF L j t ≤ 1 := by
  unfold rootF;split
  · exact ⟨Real.sqrt_nonneg _,by simpa using Real.sqrt_le_sqrt (limG L j t).2⟩
  · norm_num
lemma limFm (j) : Monotone (rootF L j) := by
  intro t u h
  by_cases e : 0 < t
  · rw [rootF,rootF,if_pos e,if_pos (e.trans_le h)]
    apply Real.sqrt_le_sqrt
    exact le_of_tendsto_of_tendsto (convG L _ _) (convG L _ _) (Eventually.of_forall fun w =>
      pairG_mono (deal w.s) j (idx_mono w.n h))
  · rw [rootF,if_neg e];exact (limF _ _ _).1
end


abbrev Family := ∀ n, Probe n
def actual (f : Family) (t : ℝ) (w : World) := observed w.s (idx w.n t) (f w.n)
def accum (f : Family) (t : ℝ) (w : World) := integrated w.s (idx w.n t) (f w.n)
def rate (f : Family) (t : ℝ) (w : World) := pairs (f w.n (atT w t))

section
variable {L : WF}
lemma Large.ratio (h : Large L) (t : ℝ) :
    Tendsto (fun w => (sizeR w + idx w.n t)/((total w.n:ℝ)-idx w.n t)) (L : Filter World) (𝓝 0) := by
  have a := ((h.clock t).const_add 2).mul h.inv
  have b := (((h.clock t).const_add 1).mul h.inv).const_sub 1
  have z := a.div b (by ring_nf; norm_num)
  simp only [mul_zero,sub_zero,zero_div] at z
  apply z.congr'
  filter_upwards [h.room t] with w hw
  have hn := npos w.n
  have hp := rem_pos hw
  simp only [Pi.div_apply,sizeR,clockT,clockR]
  have e : (1-(1+2*(idx w.n t:ℝ)/w.n)*(1/(w.n:ℝ))) =
      2*((total w.n:ℝ)-idx w.n t)/(w.n:ℝ)^2 := by
    field_simp
    linarith [total_eq w.n]
  rw [e];field_simp

variable (h : Accurate L)
include h
lemma Accurate.dif (f : Family) (hf : ∀ n S, TestFn (f n S)) (t : ℝ) :
    Tendsto (fun w => actual f t w - accum f t w) (L : Filter World) (𝓝 0) := by
  have z := ((h.noise f hf t).abs.const_mul 2).add ((h.big.clock t).mul (h.big.ratio t))
  simp only [abs_zero,mul_zero,zero_add] at z
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [h.big.room t] with w hw
    rw [sub_zero,Real.norm_eq_abs];exact obs_error (hf _) w.s hw

lemma Accurate.transfer (f : Family) (hf : ∀ n S, TestFn (f n S)) (t : ℝ) {z}
    (hu : Tendsto (actual f t) (L : Filter World) (𝓝 z)) :
    Tendsto (accum f t) (L : Filter World) (𝓝 z) := by
  simpa only [sub_zero,sub_sub_cancel] using hu.sub (h.dif f hf t)

lemma Accurate.slope (f : Family) (hf : ∀ n S, TestFn (f n S))
    (mon : ∀ (w : World), Monotone (fun i => pairs (f w.n (run (deal w.s) i))))
    {t u : ℝ} (htu : t ≤ u) {a b c d : ℝ}
    (ha : Tendsto (actual f t) (L : Filter World) (𝓝 a))
    (hb : Tendsto (actual f u) (L : Filter World) (𝓝 b))
    (hc : Tendsto (rate f t) (L : Filter World) (𝓝 c))
    (hd : Tendsto (rate f u) (L : Filter World) (𝓝 d)) :
    (max u 0-max t 0)*c ≤ b-a ∧ b-a ≤ (max u 0-max t 0)*d := by
  have e := (h.transfer f hf u hb).sub (h.transfer f hf t ha)
  have r := (h.big.clock u).sub (h.big.clock t)
  have g (w : World) := drift_sand w.s (f w.n) (mon w) (idx_mono w.n htu)
  exact ⟨le_of_tendsto_of_tendsto (r.mul hc) e (Eventually.of_forall fun w => (g w).1),
    le_of_tendsto_of_tendsto e (r.mul hd) (Eventually.of_forall fun w => (g w).2)⟩

lemma Accurate.rem (j t) {q} (hq : 0 < q) : Tendsto (valR j t q) (L : Filter World) (𝓝 0) := by
  let f : Family := fun _ => proR j q
  have a := (h.dif f (fun _ => testR j hq) t).add ((h.big.clock t).mul (h.big.inv.div_const q))
  simp only [zero_div,mul_zero,zero_add] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
  · exact fun w => av_nn (rem_nn _ _ _)
  · intro w
    apply (obs_R w.s _ j hq).trans
    change actual f t w ≤ actual f t w - accum f t w + _
    have e : accum f t w ≤ clockT w t * (1/sizeR w/q) := drift_R _ _ _ hq
    linarith
end


lemma slope_switch {t u a b c d : ℝ} (h : t ≤ u) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (e : (max u 0-max t 0)*c ≤ b-a ∧ b-a ≤ (max u 0-max t 0)*d) :
    (u-t)*(if 0 < t then c else 0) ≤ b-a ∧ b-a ≤ (u-t)*(if 0 < u then d else 0) := by
  rcases lt_or_ge 0 t with ht|ht
  · simpa only [if_pos ht,if_pos (ht.trans_le h),max_eq_left ht.le,max_eq_left (ht.trans_le h).le]
      using e
  rw [if_neg ht.not_gt,mul_zero]
  rw [max_eq_right ht] at e
  rcases lt_or_ge 0 u with hu|hu
  · rw [if_pos hu];rw [max_eq_left hu.le] at e
    constructor <;> nlinarith [e.1,e.2]
  · rw [if_neg hu.not_gt,mul_zero]
    simpa [max_eq_right hu] using e

section
variable {L : WF} (h : Accurate L)
include h
lemma Accurate.Pslope (j) {t u} (a : t ≤ u) :
    (u-t)*rootF L j t ^ 2 ≤ LP L j u - LP L j t ∧
    LP L j u - LP L j t ≤ (u-t)*rootF L j u ^ 2 := by
  let f : Family := fun _ => proG j
  have e (r) : Tendsto (actual f r) (L : Filter World) (𝓝 (LP L j r)) :=
    (convP L j r).congr (fun w => (obs_G w.s _ j).symm)
  have a' := h.slope f (fun _ => testG j) (fun w => pairG_mono (deal w.s) j)
    a (e t) (e u) (convG L j t) (convG L j u)
  have g (r) : rootF L j r ^ 2 = if 0 < r then LG L j r else 0 := by
    unfold rootF; split
    · exact Real.sq_sqrt (limG L j _).1
    · norm_num
  rw [g,g]; exact slope_switch a (limG L j _).1 (limG L j _).1 a'

lemma Accurate.Bslope (j) {t u x} (a : t ≤ u) (hx : 0 < x) :
    (u-t)*rootK L j t x ≤ LB L j u x - LB L j t x ∧
    LB L j u x - LB L j t x ≤ (u-t)*rootK L j u x := by
  let f : Family := fun _ => proK j x
  have e (r) : Tendsto (actual f r) (L : Filter World) (𝓝 (LB L j r x-2*pot x)) :=
    ((convB L j r hx).sub_const _).congr (fun w => (obs_K w.s _ j x).symm)
  have a' := h.slope f (fun _ => testK j hx) (fun w => pairK_mono (deal w.s) j hx)
    a (e t) (e u) (convK L j t hx) (convK L j u hx)
  rw [sub_sub_sub_cancel_right] at a'
  have g (r) : 0 ≤ LK L j r x := ge_of_tendsto (convK L j r hx)
    (Eventually.of_forall fun w => (testK j hx (atT w r)).mean.1)
  exact slope_switch a (g _) (g _) a'

lemma Accurate.Hroot (j t) {q} (hq : 0 < q) : Real.sqrt (LG L j t) ≤ LH L j t q := by
  have z := ((h.big.inv.div_const q).const_mul 2)
  simp only [zero_div,mul_zero] at z
  have a := le_of_tendsto_of_tendsto (convG L j t) (((convH L j t hq).pow 2).add z)
    (Eventually.of_forall (fun w => massH_sq (lvl (atT w t) j) hq))
  rw [add_zero] at a
  exact Real.sqrt_le_iff.mpr ⟨(surv_nn hq.le).trans (limH L j t hq).1,a⟩

omit h in
lemma speed_lim {f g : World → ℝ} {a b} (hf : Tendsto f (L : Filter World) (𝓝 a))
    (hg : Tendsto g (L : Filter World) (𝓝 b)) (x) :
    Tendsto (fun w => speed (f w) (g w) x) (L : Filter World) (𝓝 (speed a b x)) :=
  hg.sub ((hf.const_sub 1).mul_const _)

lemma Accurate.upper (j t) {x} (hx : 0 < x) :
    LK L j t x ≤ speed (Real.sqrt (LG L j t)) (LH L (j+1) t x) x ^ 2 := by
  have z := ((h.big.inv.div_const x).const_mul 2)
  simp only [zero_div,mul_zero] at z
  have a := (speed_lim (convG L j t).sqrt (convH L (j+1) t hx) x).pow 2
  simpa only [add_zero] using le_of_tendsto_of_tendsto (convK L j t hx) (a.add z)
    (Eventually.of_forall fun w => gain_hi (lvl (atT w t) j) (lvl (atT w t) (j+1)) hx)

lemma Accurate.lower (j t) {x q} (hx : 0 < x) (hq : 0 < q) :
    speed (Real.sqrt (LG L j t)) (LH L (j+1) t x) x ^ 2 ≤ LK L j t x +
       4*(LH L j t q ^ 2-LG L j t) := by
  have z := ((h.big.inv.div_const q).const_mul 2)
  simp only [zero_div,mul_zero] at z
  have b := ((((convH L j t hq).pow 2).sub (convG L j t)).add z).const_mul 4
  have c := ((convK L j t hx).add b).add ((h.rem j t hq).const_mul 3)
  have a := (speed_lim (convH L j t hq) (convH L (j+1) t hx) x).pow 2
  have u := le_of_tendsto_of_tendsto a c (Eventually.of_forall fun w =>
    gain_lo (lvl (atT w t) j) (lvl (atT w t) (j+1)) hx hq)
  simp only [mul_zero,add_zero] at u
  apply le_trans _ u
  have d := limH L (j+1) t hx
  apply pow_le_pow_left₀ (speed_range (Real.sqrt_nonneg _) (by
    simpa using Real.sqrt_le_sqrt (limG L j t).2) hx.le d.1 d.2).1 _ 2
  unfold speed
  nlinarith [surv_nn hx.le,h.Hroot j t hq]
end


lemma lim_zero (L : WF) (j) {t} (ht : t ≤ 0) : LP L j t = 0 := by
  have e (w) : valP j t w = 0 := le_antisymm ((valP_le _ _ _).2.trans (max_eq_right ht).le)
    (valP_le _ _ _).1
  exact tendsto_nhds_unique (convP L j t) (tendsto_const_nhds.congr fun w => (e w).symm)

lemma Accurate.cascade {L : WF} (h : Accurate L) :
    Cascade (LP L) (rootF L) (fun i => LB L (i-1)) (LH L) (rootK L) := by
  refine ⟨?_,?_,fun j _ a => lim_zero L j a,fun j t => (limF L j t).1,
    fun j t => (limF L j t).2,limFm L,fun j _ _ a => h.Pslope j a,?_,?_,?_,
    fun j t _ hx => limH L (j+1) t hx,?_,?_,?_,fun j _ _ _ a hx => h.Bslope j a hx,?_,?_,?_⟩
  · intro t
    apply tendsto_nhds_unique (convP L 0 t)
    apply (h.big.clock t).congr
    intro w
    simp only [valP,obsP,paid,sub_zero,clockT,clockR]
  · intro j t
    apply max_le
    · apply le_trans (sub_le_sub_right (le_max_left t 0) _)
      exact le_of_tendsto_of_tendsto ((h.big.clock t).sub_const _) (convP L j t)
        (Eventually.of_forall (valP_lo j t))
    · exact ge_of_tendsto (convP L j t) (Eventually.of_forall fun w => (valP_le _ _ _).1)
  · intro t ht x hx
    have e : LG L 0 t = 1 := tendsto_nhds_unique (convG L _ _)
      (tendsto_const_nhds.congr fun _ => coll_top.symm)
    rw [rootF,if_pos ht,e,Real.sqrt_one]
    exact pow_le_pow_left₀ ((surv_nn hx.le).trans (limH L 0 t hx).1) (limH L 0 t hx).2 2
  · intro j t ht x hx
    apply tendsto_nhds_unique (convB L j t hx)
    have u := (convP L (j+1) t).add_const (2*pot x)
    rw [lim_zero _ _ ht,zero_add] at u
    apply u.congr
    intro w
    simp only [valB,obsB,valP,atT,idx_zero _ ht,run,blank_lvl,bias_bot]
  · intro j t x hx
    exact ⟨le_of_tendsto_of_tendsto (convP L (j+1) t) (convB L j t hx)
      (Eventually.of_forall fun w => (valB_le j t w hx).1),
      le_of_tendsto_of_tendsto (convB L j t hx) ((convP L (j+1) t).add_const _)
        (Eventually.of_forall fun w => (valB_le j t w hx).2)⟩
  · intro j x hx t u a
    exact le_of_tendsto_of_tendsto (convH L (j+1) t hx) (convH L (j+1) u hx)
      (Eventually.of_forall fun w => h_mono (deal w.s) _ hx (idx_mono _ a))
  · intro j t x y hx hy
    exact le_of_tendsto (((convH L (j+1) t (hx.trans_le hy)).sub
      (convH L (j+1) t hx)).const_mul x) (Eventually.of_forall fun w =>
      massH_lip (lvl (atT w t) (j+1)) hx hy)
  · intro j t x y hx hy
    have h1 := hx.trans_le hy
    have e := (convB L j t h1).sub (convB L j t hx)
    constructor
    · apply le_of_tendsto_of_tendsto ((convH L (j+1) t hx).const_mul _) e
      apply Eventually.of_forall;intro w
      unfold valB obsB
      dsimp only
      rw [add_sub_add_left_eq_sub]
      exact bias_support _ _ _
    · apply le_of_tendsto_of_tendsto e ((convH L (j+1) t h1).const_mul _)
      apply Eventually.of_forall;intro w
      unfold valB obsB valH obsH
      linarith [bias_support (lvl (atT w t) (j+1)) y x]
  · intro j t x ht hx
    have e : LH L (j+1) t x = surv x := by
      apply tendsto_nhds_unique (convH L _ _ hx)
      apply tendsto_const_nhds.congr;intro w
      simp only [valH,obsH,atT,idx_zero _ ht,run,blank_lvl,massH_bot]
    simp [rootF,rootK,ht.not_gt,speed,e]
  · intro j t x ht hx
    rw [rootF,rootK,if_pos ht,if_pos ht]
    exact h.upper _ _ hx
  · intro j t x q ht hx hq
    rw [rootF,rootK,if_pos ht,if_pos ht,Real.sq_sqrt (limG L j t).1]
    exact h.lower _ _ hx hq

lemma Accurate.wave {L : WF} (h : Accurate L) : Wave (LP L) := h.cascade.wave


/- The probability space in the question. -/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
abbrev Weights (n : ℕ) := Edge n → ℝ
def law : Measure ℝ := volume.restrict (Set.Icc 0 1)
instance : IsProbabilityMeasure law where
  measure_univ := by simp [law,Real.volume_Icc]
instance (n : ℕ) : IsProbabilityMeasure (prob n) := by
  change IsProbabilityMeasure (Measure.pi fun _ : Edge n => law)
  infer_instance
section
variable {n : ℕ}

lemma eval_law (i : Edge n) : MeasurePreserving (fun ω : Weights n => ω i) (prob n) law :=
  measurePreserving_eval (fun _ : Edge n => law) i
lemma independent_coord (n : ℕ) : iIndepFun (fun i (ω : Weights n) => ω i) (prob n) :=
  iIndepFun_pi (μ:=fun _ : Edge n => law) (X:=fun _ => id) fun _ => measurable_id.aemeasurable
lemma weights_range (n : ℕ) : ∀ᵐ ω ∂prob n, ∀ i, ω i ∈ Set.Icc (0:ℝ) 1 := by
  apply ae_all_iff.mpr;intro i
  apply (ae_map_iff (eval_law i).measurable.aemeasurable measurableSet_Icc).mp
  rw [(eval_law i).map_eq]
  exact ae_restrict_mem measurableSet_Icc

lemma weights_ne {i j : Edge n} (h : i ≠ j) : ∀ᵐ ω ∂prob n, ω i ≠ ω j := by
  have e := ((independent_coord n).indepFun h).map_prod_eq_prod_map_map
    (eval_law i).measurable.aemeasurable (eval_law j).measurable.aemeasurable
  rw [(eval_law i).map_eq,(eval_law j).map_eq] at e
  have d : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  apply (ae_map_iff ((eval_law i).measurable.prodMk (eval_law j).measurable).aemeasurable d).mp
  rw [e, Measure.ae_prod_iff_ae_ae d]
  apply Eventually.of_forall;intro x
  rw [ae_iff]
  simp only [ne_eq,not_not]
  have he : {y : ℝ | x = y} = {x} := Set.ext fun y => eq_comm
  rw [he]
  unfold law; exact measure_singleton _
lemma weights_inj (n) : ∀ᵐ ω ∂prob n, Function.Injective ω := by
  suffices ∀ᵐ ω ∂prob n, ∀ i j, i ≠ j → ω i ≠ ω j by
    filter_upwards [this] with ω h i j e
    exact by_contra (fun hn => h i j hn e)
  apply ae_all_iff.mpr;intro i;apply ae_all_iff.mpr;intro j
  by_cases h : i = j
  · simp [h]
  · exact (weights_ne h).mono fun _ g _ => g

def countE (s : ESet n) (p : ℝ) (ω : Weights n) : ℝ := (s.filter (fun e => ω e ≤ p)).card
def flagE (p : ℝ) (e : Edge n) (ω : Weights n) : ℝ := if ω e ≤ p then 1 else 0

lemma flag_ae (p : ℝ) (i : Edge n) : MeasurableSet {ω : Weights n | ω i ≤ p} :=
  (measurable_pi_apply i) measurableSet_Iic
lemma flag_mem (p : ℝ) (i : Edge n) : MemLp (flagE p i) 2 (prob n) :=
  (memLp_const (1:ℝ)).indicator (flag_ae p i)
lemma flag_mean {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (i : Edge n) :
    ∫ ω, flagE p i ω ∂prob n = p := by
  have e : Set.Iic p ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 p := by
    ext x;simp;constructor
    · tauto
    · exact fun u => ⟨u.2,u.1,u.2.trans hp.2⟩
  have a := integral_indicator_one (μ:=prob n) (flag_ae p i)
  change (∫ ω, ({ω : Weights n | ω i ≤ p}.indicator 1 ω : ℝ) ∂prob n) = _
  rw [a]
  change ((prob n) ((fun ω : Weights n => ω i) ⁻¹' Set.Iic p)).toReal = _
  rw [(eval_law i).measure_preimage measurableSet_Iic.nullMeasurableSet,law,
    Measure.restrict_apply measurableSet_Iic,e,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hp.1]

lemma count_sum (s : ESet n) (p : ℝ) : countE s p = ∑ e ∈ s, flagE p e := by
  funext ω
  simp [countE,flagE,sum_boole]
end


section
variable {n : ℕ}
lemma count_dev (s : ESet n) {p c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : 0 < c) :
    (prob n).real {ω | c ≤ |countE s p ω - s.card*p|} ≤ s.card*p/c^2 := by
  have h (i : Edge n) := flag_mem p i
  have hv (i : Edge n) : variance (flagE p i) (prob n) ≤ p := by
    apply (variance_le_expectation_sq (h i).1).trans
    have e : flagE p i ^ 2 = flagE p i := by
      ext ω;rw [Pi.pow_apply];unfold flagE;split <;> norm_num
    rw [e];exact (flag_mean hp i).le
  have hi : ∀ i ∈ s, Integrable (flagE p i) (prob n) := fun i _ => (h i).integrable (by norm_num)
  have a : MemLp (countE s p) 2 (prob n) := by
    rw [count_sum]
    simpa only [← Finset.sum_apply] using memLp_finsetSum s (fun i _ => h i)
  have b : ∫ ω, countE s p ω ∂prob n = s.card*p := by
    simp only [count_sum,Finset.sum_apply]
    rw [integral_finsetSum s hi]
    simp only [flag_mean hp,sum_const,nsmul_eq_mul]
  have ih : iIndepFun (flagE p (n:=n)) (prob n) := by
    let F (x : ℝ) : ℝ := if x ≤ p then 1 else 0
    exact iIndepFun_pi (μ:=fun _ : Edge n => law) (X:=fun _ => F) (fun i =>
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).aemeasurable)
  have v : variance (countE s p) (prob n) ≤ s.card*p := by
    rw [count_sum,IndepFun.variance_sum (fun i _ => h i) (fun i _ j _ u => ih.indepFun u)]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=s) fun i _ => hv i
  have e := meas_ge_le_variance_div_sq a hc
  rw [b] at e
  have g := e.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right v (sq_nonneg _)))
  rw [Measure.real,← ENNReal.toReal_ofReal (show 0 ≤ s.card*p/c^2 from div_nonneg
    (mul_nonneg (by positivity) hp.1) (sq_nonneg _))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top g

def InOrder (s : Draw n) (ω : Weights n) := StrictMono (ω ∘ s)
lemma order_inj {s : Draw n} {ω} (h : InOrder s ω) : Function.Injective ω := by
  intro i j a
  exact s.symm.injective (StrictMono.injective h (by simp [Function.comp,a]))
lemma order_perm {s t : Draw n} {ω} (h : InOrder s ω) (g : InOrder t ω) (i) :
    i ≤ t.symm (s i) := by
  have a : StrictMono (fun i => t.symm (s i)) := by
    intro i j hij
    apply (StrictMono.lt_iff_lt g).mp
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
      (show ω (t (t.symm (s i))) < ω (t (t.symm (s j))) by
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply];exact h hij)
  exact a.id_le i
lemma order_unique {s t : Draw n} {ω} (h : InOrder s ω) (g : InOrder t ω) : s = t := by
  apply Equiv.ext
  intro i
  have a := order_perm h g i
  have b := order_perm g h i
  have e := (StrictMono.monotone g a)
  have d := (StrictMono.monotone h b)
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at e d
  exact order_inj h (le_antisymm d e)
lemma order_exists {ω : Weights n} (h : Function.Injective ω) : ∃ s : Draw n, InOrder s ω := by
  let S := univ.image ω
  have a : S.card = total n := by rw [show S=univ.image ω from rfl,card_image_of_injective _ h,card_univ];rfl
  let p : Edge n ≃ S := Equiv.ofBijective (fun e => ⟨ω e,mem_image_of_mem _ (mem_univ e)⟩)
    ⟨fun e d u => h (congrArg Subtype.val u), by
      rintro ⟨x,hx⟩;obtain ⟨e,_,rfl⟩ := mem_image.mp hx;exact ⟨e,rfl⟩⟩
  let f := S.orderIsoOfFin a
  refine ⟨f.toEquiv.trans p.symm,?_⟩
  have b (i) : ω (p.symm (f i)) = (f i).1 := congrArg Subtype.val (p.apply_symm_apply (f i))
  intro i j hij
  change ω (p.symm (f i)) < ω (p.symm (f j))
  rw [b,b];exact f.strictMono hij
end


section
variable {n : ℕ}
open scoped Classical in
def ranked (ω : Weights n) : Draw n :=
  if h : Function.Injective ω then (order_exists h).choose else canonical n
lemma ranked_ok {ω : Weights n} (h : Function.Injective ω) : InOrder (ranked ω) ω := by
  rw [ranked,dif_pos h];exact (order_exists h).choose_spec
lemma ranked_strict [Nonempty (Edge n)] {s : Draw n} {ω} (h : InOrder s ω) :
    StrictMonoOn (ω ∘ deal s) (Set.Iio (total n)) := by
  intro i hi j hj d
  simp only [Function.comp_apply,deal_lt s hi,deal_lt s hj]
  exact h (show (⟨i,hi⟩ : Fin (total n)) < ⟨j,hj⟩ from d)

def chamber (s : Draw n) := {ω | InOrder s ω}
lemma chamber_meas (s : Draw n) : MeasurableSet (chamber s) := by
  have e : chamber s = ⋂ i, ⋂ j, ⋂ (_ : i < j), {ω : Weights n | ω (s i) < ω (s j)} := by
    ext ω; simp only [chamber,InOrder,StrictMono,Set.mem_ofPred_eq,Set.mem_iInter,Function.comp_apply]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
lemma chamber_disj : Pairwise (Function.onFun Disjoint (chamber (n:=n))) :=
  fun _ _ h => Set.disjoint_left.mpr fun _ a b => h (order_unique a b)
lemma chamber_equ (s t : Draw n) : (prob n) (chamber s) = (prob n) (chamber t) := by
  let e := s.symm.trans t
  let f := MeasurableEquiv.piCongrLeft (fun _ : Edge n => ℝ) e
  have hp : MeasurePreserving f (prob n) (prob n) :=
    measurePreserving_piCongrLeft (fun _ => law) e
  have a : chamber s = f ⁻¹' chamber t := by
    ext ω
    have h : (f ω) ∘ t = ω ∘ s := by
      funext i
      have g := Equiv.piCongrLeft_apply_apply (fun _ : Edge n => ℝ) e ω (s i)
      have u : e (s i) = t i := by simp [e]
      rw [u] at g
      exact g
    change StrictMono (ω ∘ s) ↔ StrictMono ((f ω) ∘ t)
    rw [h]
  rw [a,hp.measure_preimage (chamber_meas _).nullMeasurableSet]
lemma chamber_le (s : Draw n) : (prob n).real (chamber s) * pop n ≤ 1 := by
  have h := measureReal_mono (μ:=prob n) (Set.subset_univ (⋃ t : Draw n, chamber t))
  rw [measureReal_iUnion_fintype chamber_disj chamber_meas,probReal_univ] at h
  have eq (t : Draw n) : (prob n).real (chamber t) = (prob n).real (chamber s) :=
    congrArg ENNReal.toReal (chamber_equ t s)
  simp_rw [eq] at h
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
  exact h
lemma order_markov (f : Draw n → ℝ) (hn : ∀ s, 0 ≤ f s) {A c : ℝ}
    (hs : ∑ s, f s ≤ pop n * A) (hc : 0 < c) :
    (prob n).real {ω | c ≤ f (ranked ω)} ≤ A/c := by
  classical
  let S := univ.filter (fun s => c ≤ f s)
  have a : S.card*c ≤ pop n*A := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (fun i hi => (mem_filter.mp hi).2)).trans
      ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => hn i)).trans hs)
  have b : (prob n).real {ω | c ≤ f (ranked ω)} ≤ (prob n).real (⋃ s ∈ S, chamber s) := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [weights_inj n] with ω hw he
    exact Set.mem_iUnion₂.mpr ⟨ranked ω,mem_filter.mpr ⟨mem_univ _,he⟩,ranked_ok hw⟩
  apply (b.trans (measureReal_biUnion_finset_le S chamber)).trans
  have u := sum_le_sum (s:=S) (fun i _ => chamber_le i)
  rw [← sum_mul,sum_const,nsmul_eq_mul,mul_one] at u
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_left _ (pop_pos n)
  linarith [mul_le_mul_of_nonneg_right u hc.le]
end


def sample {n : ℕ} (h : 2 ≤ n) (ω : Weights n) : World := ⟨n,h,ranked ω,ω⟩
def Likely (P : World → Prop) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h : 2 ≤ n,
    (prob n).real {ω | ¬P (sample h ω)} < ε

def typical : Filter World where
  sets := {S | Likely (fun w => w ∈ S)}
  univ_sets := by
    intro ε he
    exact Eventually.of_forall fun n h => by simpa
  sets_of_superset := by
    intro S T hs h ε he
    filter_upwards [hs ε he] with n hn a
    exact lt_of_le_of_lt (measureReal_mono (fun ω u v => u (h v))) (hn a)
  inter_sets := by
    intro S T hs ht ε he
    filter_upwards [hs (ε/2) (half_pos he),ht (ε/2) (half_pos he)] with n h k a
    change (prob n).real {ω | ¬(sample a ω ∈ S ∧ sample a ω ∈ T)} < _
    apply lt_of_le_of_lt (measureReal_mono (show _ ⊆
        {ω | sample a ω ∉ S} ∪ {ω | sample a ω ∉ T} from ?_))
    · apply lt_of_le_of_lt (measureReal_union_le _ _)
      linarith [h a,k a]
    · exact fun _ e => not_and_or.mp e

def Typical (L : WF) := (L : Filter World) ≤ typical
lemma Typical.holds {L : WF} (h : Typical L) {P} (a : Likely P) :
    ∀ᶠ w in (L : Filter World), P w := h (show {w|P w} ∈ typical from a)
lemma Typical.freq {P : World → Prop} (h : ∃ᶠ w in typical, P w) :
    ∃ L : WF, Typical L ∧ ∀ᶠ w in (L : Filter World), P w := by
  let U := typical ⊓ 𝓟 {w|P w}
  have : U.NeBot := frequently_iff_neBot.mp h
  have a := Ultrafilter.of_le U
  exact ⟨Ultrafilter.of U,a.trans inf_le_left,a (show {w|P w} ∈ U from
    (inf_le_right : U ≤ 𝓟 {w|P w}) (mem_principal_self _))⟩

lemma Typical.large {L : WF} (h : Typical L) : Tendsto World.n (L : Filter World) atTop := by
  apply tendsto_atTop.2
  intro k
  apply h.holds
  intro ε he
  filter_upwards [eventually_ge_atTop k] with n hn a
  simp [sample,hn,he]

def Proper (w : World) := InOrder w.s w.ω ∧ ∀ e, w.ω e ∈ Set.Icc (0:ℝ) 1
lemma Typical.proper {L : WF} (h : Typical L) : ∀ᶠ w in (L : Filter World), Proper w := by
  apply h.holds
  intro ε he
  apply Eventually.of_forall;intro n hn
  have a : ∀ᵐ ω ∂prob n, Proper (sample hn ω) := by
    filter_upwards [weights_inj n,weights_range n] with ω hω r
    exact ⟨ranked_ok hω,r⟩
  rw [Measure.real,ae_iff.mp a,ENNReal.toReal_zero]
  exact he

lemma likely_O {P : World → Prop} {C : ℝ}
    (a : ∀ᶠ n in atTop, ∀ h : 2 ≤ n, (prob n).real {ω | ¬P (sample h ω)} ≤ C/n) :
    Likely P := by
  intro ε he
  have u : Tendsto (fun n : ℕ => C / (n:ℝ)) atTop (𝓝 0) := by
    simp only [div_eq_mul_inv]
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_mul C
  filter_upwards [a,(tendsto_order.mp u).2 ε he] with n hn h hn'
  exact (hn hn').trans_lt h


def under (ω : Weights n) (p : ℝ) := univ.filter (fun e => ω e ≤ p)
def loadT (w : World) (t : ℝ) := (under w.ω (t/sizeR w)).card
lemma under_dev {n : ℕ} [NeZero n] {t c} (ht : 0 ≤ t) (hu : t ≤ (n:ℝ)) (hc : 0 < c) :
    (prob n).real {ω | c ≤ |((under ω (t/n)).card : ℝ) - (n-1:ℝ)*t/2|} ≤
      (n-1:ℝ)*t/2/c^2 := by
  have hn := npos n
  have a := count_dev (univ : ESet n) (p:=t/n)
    ⟨by positivity,(div_le_one hn).mpr hu⟩ hc
  have e : ((univ : ESet n).card:ℝ)*(t/n) = (n-1:ℝ)*t/2 := by
    change (total n:ℝ)*(t/n) = _
    field_simp
    linarith [congrArg (fun x => x*t) (total_eq n)]
  rw [e] at a
  exact a

lemma nat_gt (z : ℝ) : ∀ᶠ n : ℕ in atTop, z < (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
lemma Typical.load {L : WF} (h : Typical L) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun w => (loadT w t:ℝ)/sizeR w) (L : Filter World) (𝓝 (t/2)) := by
  apply Metric.tendsto_nhds.mpr;intro ε he
  apply h.holds
  apply likely_O (C:=8*t/ε^2)
  filter_upwards [nat_gt t,nat_gt (t/ε)] with n hn hu h2
  have : NeZero n := ⟨by omega⟩
  have np := npos n
  have b := (div_lt_iff₀ he).mp hu
  apply le_trans _ (show ((n:ℝ)-1)*t/2/(ε*n/4)^2 ≤ 8*t/ε^2/n by
    field_simp; nlinarith)
  apply le_trans _ (under_dev ht hn.le (by positivity : 0 < ε*(n:ℝ)/4))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω a
  change ¬ dist (((under ω (t/n)).card:ℝ)/n) (t/2) < ε at a
  rw [Real.dist_eq,not_lt] at a
  change _ ≤ |(_ : ℝ) - _|
  rw [div_sub' np.ne',abs_div,abs_of_pos np,le_div_iff₀ np] at a
  rcases le_abs.mp a with ha|ha
  · exact le_abs.mpr (Or.inl (by linarith [mul_pos he np]))
  · exact le_abs.mpr (Or.inr (by linarith [mul_pos he np]))

def Bulk (w : World) := ∀ i : ℕ, (2:ℝ)^i ≤ sizeR w →
    2^i*sizeR w/8 ≤ (loadT w (2^i):ℝ)

lemma bulk_dev {n : ℕ} [NeZero n] (hn : 2 ≤ (n:ℝ)) (i : ℕ) :
    (prob n).real {ω | (2:ℝ)^i ≤ n ∧
      ((under ω (2^i/n)).card:ℝ) < (2:ℝ)^i*n/8} ≤ 32*(1/2:ℝ)^i/n := by
  by_cases a : (2:ℝ)^i ≤ n
  · have np := npos n
    have u := under_dev (n:=n) (by positivity) a (show 0 < (2:ℝ)^i*n/8 by positivity)
    apply le_trans _ (u.trans ?_)
    · refine measureReal_mono ?_ (measure_ne_top _ _);intro ω b
      obtain ⟨_,b⟩ := b
      change _ ≤ |(_ : ℝ) - _|
      have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ (2:ℝ)^i by positivity)
      exact le_abs.mpr (Or.inr (by linarith))
    · rw [div_pow (1:ℝ) 2,one_pow]
      have hp : 0 < (2:ℝ)^i := by positivity
      field_simp
      nlinarith
  · simp only [a,false_and,Set.ofPred_false,measureReal_empty];positivity

lemma Typical.bulk {L : WF} (h : Typical L) : ∀ᶠ w in (L : Filter World), Bulk w := by
  apply h.holds
  apply likely_O (C:=64)
  apply Eventually.of_forall;intro n hn
  have : NeZero n := ⟨by omega⟩
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (n:ℝ) (by norm_num : (1:ℝ)<2)
  let bad (i : ℕ) := {ω : Weights n | (2:ℝ)^i ≤ n ∧
      ((under ω (2^i/n)).card:ℝ) < (2:ℝ)^i*n/8}
  apply le_trans _ ((measureReal_biUnion_finset_le (μ:=prob n) (range l) bad).trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _);intro ω hu
    change ¬Bulk (sample hn ω) at hu
    unfold Bulk at hu
    push Not at hu
    obtain ⟨i,hi,hb⟩ := hu
    have u : i < l := lt_of_not_ge (fun a => hl.not_ge
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a).trans hi))
    exact Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr u,hi,hb⟩
  · apply (sum_le_sum (s:=range l) (fun i _ => bulk_dev (n:=n) (by exact_mod_cast hn) i)).trans
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum]
    have g := geom_sum_mul ((1:ℝ)*2⁻¹) l
    have p : 0 ≤ ((1:ℝ)*2⁻¹)^l := by positivity
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    linarith


section
variable {n : ℕ}
def starE (i : Fin n) := (univ : ESet n).filter (fun e => leftV e = i ∨ rightV e = i)
lemma star_sum (s : ESet n) (i : Fin n) : degree s i =
    ((s.filter (fun e => leftV e = i ∨ rightV e = i)).card:ℝ) := by
  rw [degree,← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  have a : leftV e < rightV e := e.2
  by_cases h : leftV e = i
  · have g : rightV e ≠ i := fun g => a.ne (h.trans g.symm)
    simp [h,g]
  · simp [h]
lemma star_count (ω : Weights n) (p) (i : Fin n) :
    degree (under ω p) i = countE (starE i) p ω := by
  rw [star_sum,under,countE,starE,filter_filter,filter_filter]
  simp_rw [and_comm]
lemma star_card (i : Fin n) : ((starE i).card:ℝ) = n-1 := by
  let v (a : Fin n) : ℝ := if a = i then 1 else 0
  have h := sum_all (fun a b => v a + v b) (fun _ _ => add_comm _ _)
  have a : ∑ j, v j = 1 := by simp [v]
  have b : ∑ e, onE (fun a b => v a + v b) e = ((starE i).card:ℝ) := star_sum univ i
  simp only [sum_add_distrib, a,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,b] at h
  rw [← mul_sum,a] at h
  linarith

lemma star_dev [NeZero n] (i : Fin n) {t : ℝ} (ht : 0 ≤ t) (hn : 32*t ≤ n) :
    (prob n).real {ω | (n:ℝ)/16 < degree (under ω (t/n)) i} ≤ (1024*t/n)/n := by
  have np := npos n
  have p : t/n ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one np).mpr (by linarith)⟩
  have a := count_dev (starE i) p (by positivity : 0 < (n:ℝ)/32)
  have b : ((starE i).card:ℝ)*(t/n) ≤ t := by
    rw [star_card];field_simp;linarith
  apply le_trans _ (a.trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hu
    change (n:ℝ)/16 < degree (under ω (t/n)) i at hu
    rw [star_count] at hu
    change _ ≤ |(_ : ℝ) - _|
    exact le_abs.mpr (Or.inl (by linarith))
  · exact (div_le_div_of_nonneg_right b (sq_nonneg _)).trans (le_of_eq (by ring))

lemma Typical.small_deg {L : WF} (h : Typical L) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᶠ w in (L : Filter World), ∀ i, degree (under w.ω (t/sizeR w)) i ≤ sizeR w/16 := by
  apply h.holds
  apply likely_O (C:=1024*t)
  filter_upwards [nat_gt (32*t)] with n hn a
  have : NeZero n := ⟨by omega⟩
  let bad (i : Fin n) := {ω : Weights n | (n:ℝ)/16 < degree (under ω (t/n)) i}
  apply le_trans _ ((measureReal_biUnion_finset_le (μ:=prob n) univ bad).trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hu
    obtain ⟨i,hi⟩ := not_forall.mp hu
    exact Set.mem_iUnion₂.mpr ⟨i,mem_univ _,lt_of_not_ge hi⟩
  · apply (sum_le_sum (s:=univ) (fun i _ => star_dev i ht hn.le)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ (npos n).ne']
end


lemma Typical.big {L : WF} (h : Typical L) : Large L := h.large
lemma Typical.accurate {L : WF} (h : Typical L) : Accurate L := by
  refine ⟨h.big,?_⟩
  intro f hf t
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply h.holds
  apply likely_O (C:=max t 0 / ε^2)
  filter_upwards [nat_gt (max t 0+1)] with n hn a
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Edge n) := edges_exist a
  have np := npos n
  have u := order_markov (fun s => err (f n) (idx n t) s ^ 2) (fun _ => sq_nonneg _)
    (err_bound (hf n) (idx_lt hn).le) (by positivity : 0 < (ε*n:ℝ)^2)
  apply le_trans _ (u.trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω e
    change ¬dist (err (f n) (idx n t) (ranked ω)/(n:ℝ)) 0 < ε at e
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos np,not_lt,le_div_iff₀ np] at e
    exact (pow_le_pow_left₀ (by positivity) e 2).trans (sq_abs _).le
  · field_simp
    nlinarith [idx_le n t,mul_nonneg np.le (le_max_right t 0)]

def SmallTail (w : World) (k : ℕ) (C : ℝ) := burden k w.s ≤ C*sizeR w^3
lemma tail_prob {n : ℕ} (a : 2 ≤ n) (k : ℕ) {C} (hc : 0 < C) :
    (prob n).real {ω | ¬SmallTail (sample a ω) k C} ≤ 4*(k:ℝ)^3/C := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Edge n) := edges_exist a
  have np := npos n
  have g := order_markov (burden k (n:=n)) (burden_nn k) (sum_burden k)
    (by positivity : 0 < C*(n:ℝ)^3)
  apply le_trans _ (g.trans ?_)
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    exact fun ω h => le_of_not_ge h
  · field_simp;exact le_rfl

lemma witnesses {Q : World → Prop} {k : ℕ} {ε : ℝ} (he : 0 < ε)
    (h : ∀ N, ∃ n ≥ N, ∃ a : 2 ≤ n, ε < (prob n).real {ω | Q (sample a ω)}) :
    ∃ L : WF, Typical L ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ w in (L : Filter World), Q w ∧ SmallTail w k C := by
  let C := (8*(k:ℝ)^3+1)/ε
  have hc : 0 < C := by unfold C;positivity
  have hk : 4*(k:ℝ)^3/C < ε/2 := by
    rw [div_lt_iff₀ hc]
    unfold C;field_simp;linarith
  suffices ∃ᶠ w in typical, Q w ∧ SmallTail w k C by
    obtain ⟨L,hl,g⟩ := Typical.freq this
    exact ⟨L,hl,C,hc,g⟩
  intro g
  change Likely (fun w => ¬ (Q w ∧ SmallTail w k C)) at g
  obtain ⟨N,hN⟩ := eventually_atTop.mp (g (ε/2) (half_pos he))
  obtain ⟨n,hn,a,b⟩ := h N
  have r := hN n hn a
  let S := {ω | ¬¬ (Q (sample a ω) ∧ SmallTail (sample a ω) k C)}
  let T := {ω | ¬SmallTail (sample a ω) k C}
  have u : {ω | Q (sample a ω)} ⊆ S ∪ T := by
    intro ω hω
    by_cases p : SmallTail (sample a ω) k C
    · exact Or.inl (not_not.mpr ⟨hω,p⟩)
    · exact Or.inr p
  have y : (prob n).real S < ε/2 := r
  have z : (prob n).real T < ε/2 := (tail_prob a k hc).trans_lt hk
  have v := b.trans_le ((measureReal_mono u).trans (measureReal_union_le S T))
  linarith


lemma load_le (w : World) (t : ℝ) : loadT w t ≤ total w.n := card_le_univ _
lemma under_deal {w : World} (h : Proper w) {t : ℝ} {i} (hi : i < loadT w t) :
    w.ω (deal w.s i) ≤ t/sizeR w := by
  by_contra! hg
  have hl := hi.trans_le (load_le w t)
  have a : under w.ω (t/sizeR w) ⊆ seen (deal w.s) i := by
    intro e he
    have g := (mem_filter.mp he).2
    obtain ⟨j,hj,ej⟩ := mem_image.mp (show e ∈ seen (deal w.s) (total w.n) by rw [deal_all];simp)
    refine mem_image.mpr ⟨j,mem_range.mpr ?_,ej⟩
    have h' := ranked_strict h.1
    by_contra! b
    exact hg.not_ge ((h'.monotoneOn hl (mem_range.mp hj) b).trans (by
      simp only [Function.comp_apply,ej];exact g))
  exact hi.not_ge ((card_le_card a).trans ((deal_fresh w.s).less hl.le).card.le)

lemma under_eq {w : World} (h : Proper w) (t : ℝ) :
    seen (deal w.s) (loadT w t) = under w.ω (t/sizeR w) := by
  apply eq_of_subset_of_card_le _ (((deal_fresh w.s).less (load_le w t)).card.ge)
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact mem_filter.mpr ⟨mem_univ _,under_deal h (mem_range.mp hi)⟩

lemma rank_bound {w : World} (h : Proper w) (b : Bulk w) {i : ℕ} (hi : w.n ≤ i) :
    w.ω (deal w.s i) ≤ 16*((i:ℝ)+1)/(sizeR w)^2 := by
  have hp := size_pos w
  have h1 : sizeR w ≤ (i:ℝ) := by unfold sizeR;exact_mod_cast hi
  let x := 8*((i:ℝ)+1)/sizeR w
  have hx : 1 ≤ x := (le_div_iff₀ hp).mpr (by linarith)
  have e := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ)<2)
  let j := Nat.find e
  have hj : x < 2^j := Nat.find_spec e
  have hj' : (2:ℝ)^j ≤ 2*x := by
    cases a : j with
    | zero => norm_num;linarith
    | succ k =>
      have l : k < Nat.find e := by change k < j;omega
      have u : 2^k ≤ x := le_of_not_gt (Nat.find_min e l)
      rw [pow_succ];linarith
  have r : w.ω (deal w.s i) ≤ 2^j/sizeR w := by
    rcases le_or_gt ((2:ℝ)^j) (sizeR w) with u|u
    · have g := (div_lt_iff₀ hp).mp hj
      have z : (i:ℝ) < loadT w (2^j) := by linarith [b j u]
      exact under_deal h (by exact_mod_cast z)
    · exact (h.2 _).2.trans ((one_le_div hp).mpr u.le)
  apply r.trans
  apply (div_le_div_of_nonneg_right hj' hp.le).trans
  unfold x;exact le_of_eq (by ring)

lemma Typical.early_deg {L : WF} (h : Typical L) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ w in (L : Filter World), ∀ i, degree (seen (deal w.s) (idx w.n t)) i ≤ sizeR w/16 := by
  have hu : 0 ≤ t+1 := by linarith
  filter_upwards [h.proper,h.small_deg hu,
    (tendsto_order.mp (h.load hu)).1 (t/2) (by linarith)] with w hw hd g i
  have a := (lt_div_iff₀ (size_pos w)).mp g
  have e := idx_le w.n t
  rw [max_eq_left ht.le] at e
  have l : (idx w.n t:ℝ) ≤ loadT w (t+1) := by unfold sizeR at a; linarith
  apply le_trans _ (hd i)
  rw [← under_eq hw]
  exact deg_mono (image_mono _ (range_mono (by exact_mod_cast l))) _


lemma deg_incr {n} {s t : ESet n} (a : s ⊆ t) (i) :
    degree t i ≤ degree s i + ((t.card:ℝ)-s.card) := by
  have h : degree (t \ s) i + degree s i = degree t i := sum_sdiff a
  have g := deg_le (t \ s) i
  rw [card_sdiff_of_subset a,Nat.cast_sub (card_le_card a)] at g
  linarith
lemma clean_forever {n} [NeZero n] {σ : ℕ → Edge n} {k m l : ℕ} (h : Fresh σ l) (a : m ≤ l)
    (hd : ∀ i, degree (seen σ m) i ≤ (n:ℝ)/16)
    (hz : shortfall (run σ m) k ≤ (n:ℝ)/16) : Clean (spent (run σ l) k) := by
  intro i
  have hm := deg_incr (spent_mono σ k a) i
  have he := (deg_mono (run_spent_sub σ m k) i).trans (hd i)
  have g := (run_good σ l).short_nn k
  unfold shortfall at g hz
  rw [run_paid σ h] at g
  rw [run_paid σ (h.less a)] at hz
  linarith

lemma Typical.cleaned {L : WF} (h : Typical L) (k : ℕ) :
    ∀ᶠ w in (L : Filter World), Clean (spent (run (deal w.s) (total w.n)) k) := by
  let t : ℝ := 64*((k:ℝ)^2+1)
  have ht : 0 < t := by unfold t;positivity
  have e : t-2*(k:ℝ) ≤ LP L k t := by
    have a := le_of_tendsto_of_tendsto ((h.big.clock t).sub_const (2*(k:ℝ)))
      (convP L k t) (Eventually.of_forall (valP_lo k t))
    rwa [max_eq_left ht.le] at a
  have g := (h.accurate.Pslope k (le_of_lt ht)).2
  rw [lim_zero _ _ le_rfl,sub_zero,sub_zero,rootF,if_pos ht,Real.sq_sqrt (limG L k t).1] at g
  have low : (k:ℝ)*(1-LG L k t) < 1/16 := by
    apply lt_of_mul_lt_mul_left _ ht.le
    have b : 32*(k:ℝ)^2 < t := by unfold t;nlinarith
    linarith [mul_le_mul_of_nonneg_left (e.trans g) (Nat.cast_nonneg (α:=ℝ) k)]
  have a := ((convG L k t).const_sub 1).const_mul (k:ℝ)
  filter_upwards [h.early_deg ht,h.big.room t,(tendsto_order.mp a).2 _ low] with w hd hu hb
  apply clean_forever (deal_fresh w.s) hu.le hd
  apply ((run_good _ _).short_coll k).trans
  change (k:ℝ)*(sizeR w*(1-valG k t w)) ≤ sizeR w/16
  change (k:ℝ)*(1-valG k t w) < 1/16 at hb
  linarith [mul_lt_mul_of_pos_left hb (size_pos w)]

def debt (w : World) (k i : ℕ) := shortfall (run (deal w.s) i) k
def loadCost (w : World) (k : ℕ) := ∑ i ∈ range (total w.n), (i+1:ℝ)*debt w k i
lemma Typical.cost {L : WF} (h : Typical L) {k C}
    (b : ∀ᶠ w in (L : Filter World), SmallTail w k C) :
    ∀ᶠ w in (L : Filter World), loadCost w k ≤ C*sizeR w^3 := by
  filter_upwards [h.cleaned k,b] with w g u
  apply le_trans _ u
  unfold loadCost burden
  refine sum_le_sum fun i hi => le_of_eq ?_
  have hn : Clean (spent (run (deal w.s) i) k) :=
    fun v => (deg_mono (spent_mono _ k (mem_range.mp hi).le) v).trans (g v)
  rw [safe_on hn];rfl

lemma debt_anti (w : World) (k) : Antitone (debt w k) := by
  apply antitone_nat_of_succ_le;intro i
  unfold debt shortfall
  rw [run]
  exact sub_le_sub_left (sub_nonneg.mp (((cross_nn (lvl (run (deal w.s) i) k)
    (deal w.s i))).trans_eq ((run_good (deal w.s) i).paid_push (deal w.s i) k).symm)) _

lemma sum_tri (l : ℕ) : ∑ i ∈ range l, (i+1:ℝ) = l*(l+1:ℝ)/2 := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_range_succ,ih];push_cast;ring
lemma debt_last (w : World) (k) :
    (total w.n:ℝ)*((total w.n:ℝ)+1)/2*debt w k (total w.n) ≤ loadCost w k := by
  rw [← sum_tri,sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (debt_anti w k (mem_range.mp hi).le) (by positivity)
lemma total_lo (w : World) : sizeR w^2/4 ≤ (total w.n:ℝ) := by
  have a : 2 ≤ (w.n:ℝ) := by exact_mod_cast w.h
  unfold sizeR; nlinarith [total_eq w.n]
lemma finish_last {w : World} {k C}
    (h : loadCost w k ≤ C*sizeR w^3) (a : 32*C < sizeR w) :
    debt w k (total w.n) < 1 := by
  by_contra! he
  have p := size_pos w
  have u := (debt_last w k).trans h
  have e := mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (total w.n:ℝ)*((total w.n:ℝ)+1)/2)
  have g := pow_le_pow_left₀ (by positivity) (total_lo w) 2
  linarith [Nat.cast_nonneg (α:=ℝ) (total w.n),mul_lt_mul_of_pos_right a (show 0 < sizeR w^3 by positivity)]


/- From the weighted shortfall to a bound on truncation of the cost. -/
lemma debt_nn (w : World) (k i) : 0 ≤ debt w k i := (run_good _ _).short_nn _
lemma rank_moment (w : World) (k l) :
    (∑ i ∈ range l, (i+1:ℝ)^2*(debt w k i - debt w k (i+1))) + l^2*debt w k l ≤
    2 * ∑ i ∈ range l, (i+1:ℝ)*debt w k i := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,sum_range_succ (fun i => (i+1:ℝ)*debt w k i)]
    push_cast
    linarith [debt_nn w k l]

lemma late_bound {w : World} (a : Proper w) (b : Bulk w) (hn : 4 < sizeR w)
    {T : ℝ} (ht : 32 ≤ T) {i : ℕ} (hi : i < total w.n) :
    T*sizeR w^3 * max (w.ω (deal w.s i)-T/sizeR w) 0 ≤ 256*(i+1:ℝ)^2 := by
  have hp := size_pos w
  have ht' : 0 < T := by linarith
  by_cases h : w.ω (deal w.s i) ≤ T/sizeR w
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero];positivity
  have h₁ : w.n ≤ i := by
    by_contra! e
    have g : w.n < total w.n := by
      have u := total_lo w
      have d : sizeR w < total w.n := by nlinarith
      unfold sizeR at d;exact_mod_cast d
    have u : w.ω (deal w.s i) ≤ w.ω (deal w.s w.n) :=
      (ranked_strict a.1 hi g e).le
    apply h
    apply (u.trans (rank_bound a b le_rfl)).trans
    change 16*(sizeR w+1)/sizeR w^2 ≤ _
    field_simp; nlinarith
  have l := rank_bound a b h₁
  rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  have r := (div_lt_iff₀ hp).mp (lt_of_not_ge h)
  have y : 0 < w.ω (deal w.s i) := (div_pos ht' hp).trans (lt_of_not_ge h)
  have z := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp l) 2
  have u : T*sizeR w^3*w.ω (deal w.s i) ≤ 256*(i+1:ℝ)^2 := by
    linarith [mul_le_mul_of_nonneg_right r.le
      (show 0 ≤ sizeR w^3*w.ω (deal w.s i) by positivity)]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (div_pos ht' hp).le) (by positivity)).trans u

def slice (w : World) (j m : ℕ) := run (deal w.s) m j
def treeS (w : World) (j : ℕ) := slice w j (total w.n)
def spill (w : World) (j : ℕ) (T : ℝ) (m : ℕ) :=
  ∑ e ∈ slice w j m, max (w.ω e - T/sizeR w) 0

lemma spill_step {w : World} (a : Proper w) (b : Bulk w) (hn : 4 < sizeR w)
    {T : ℝ} (ht : 32 ≤ T) (j) {i : ℕ} (hi : i < total w.n) :
    T*sizeR w^3 * (spill w j T (i+1) - spill w j T i) ≤
      256*((i+1:ℝ)^2 * (debt w (j+1) i - debt w (j+1) (i+1))) := by
  let S := run (deal w.s) i
  let e := deal w.s i
  by_cases g : takeE S e j
  · have u : debt w (j+1) i-debt w (j+1) (i+1) = 1 := by
      unfold debt shortfall
      rw [run,sub_sub_sub_cancel_left,(run_good _ _).paid_push,hit_no _ g.2,sub_zero]
    have r : slice w j (i+1) = insert e (slice w j i) := push_yes g
    have l : e ∉ slice w j i := push_diff (S:=S) (j:=j) g
    unfold spill
    rw [r,sum_insert l,add_sub_cancel_right,u,mul_one]
    exact late_bound a b hn ht hi
  · have r : slice w j (i+1) = slice w j i := push_no g
    unfold spill
    rw [r,sub_self,mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (debt_anti _ _ (Nat.le_succ i))))

lemma spill_bound {w : World} (a : Proper w) (b : Bulk w) (hn : 4 < sizeR w)
    {T : ℝ} (ht : 32 ≤ T) (j) {C} (hc : loadCost w (j+1) ≤ C*sizeR w^3) :
    spill w j T (total w.n) ≤ 512*C/T := by
  have r := sum_le_sum (s:=range (total w.n)) (fun i hi => spill_step a b hn ht j (mem_range.mp hi))
  rw [← mul_sum,← mul_sum,sum_range_sub,show spill w j T 0 = 0 by simp [spill,slice,run,blank],
    sub_zero] at r
  have p := size_pos w
  apply (le_div_iff₀ (by linarith : 0 < T)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < sizeR w^3 by positivity)
  have q := rank_moment w (j+1) (total w.n)
  have z := mul_nonneg (sq_nonneg (total w.n:ℝ)) (debt_nn w (j+1) (total w.n))
  unfold loadCost at hc
  linarith


def rect (x d : ℝ) (l : ℕ) := d * ∑ i ∈ range l, if i*d < x then (1:ℝ) else 0
lemma rect_bounds {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d) (l : ℕ) :
    x ≤ rect x d l + max (x-l*d) 0 ∧ rect x d l ≤ x+d := by
  induction l with
  | zero => simp [rect,hx,add_nonneg hx hd.le]
  | succ l ih =>
    rw [rect,sum_range_succ,mul_add,← rect]
    push_cast
    rcases lt_or_ge ((l:ℝ)*d) x with e|e
    · rw [if_pos e,mul_one]
      have a : rect x d l = l*d := by
        unfold rect
        have h (i) (hi : i ∈ range l) : (if (i:ℝ)*d < x then (1:ℝ) else 0) = 1 :=
          if_pos ((mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (mem_range.mp hi)) hd).trans e)
        rw [sum_congr rfl h,sum_const,card_range,nsmul_eq_mul,mul_one,mul_comm]
      rw [a]
      exact ⟨by linarith [le_max_left (x-((l:ℝ)+1)*d) 0],by linarith⟩
    · rw [if_neg e.not_gt,mul_zero,add_zero]
      rw [max_eq_right (sub_nonpos.mpr e),add_zero] at ih
      exact ⟨ih.1.trans (le_add_of_nonneg_right (le_max_right _ 0)),ih.2⟩

def boxes (w : World) (j : ℕ) (d : ℝ) (l : ℕ) :=
  ∑ e ∈ treeS w j, rect (w.ω e) (d/sizeR w) l

lemma boxes_bounds {w : World} (a : Proper w) (j : ℕ) {d : ℝ} (hd : 0 < d) (l : ℕ) :
    weightOf w.n w.ω (treeS w j) ≤ boxes w j d l + spill w j (l*d) (total w.n) ∧
    boxes w j d l ≤ weightOf w.n w.ω (treeS w j)+d := by
  have p := size_pos w
  have h (e) := rect_bounds (a.2 e).1 (div_pos hd p) l
  constructor
  · change (∑ e ∈ treeS w j, w.ω e) ≤ (∑ e ∈ treeS w j, _) +
        ∑ e ∈ treeS w j, max (w.ω e-l*d/sizeR w) 0
    rw [← sum_add_distrib,mul_div_assoc]
    exact sum_le_sum fun e _ => (h e).1
  · apply (sum_le_sum (s:=treeS w j) (fun e _ => (h e).2)).trans
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    apply add_le_add le_rfl
    have u : ((treeS w j).card:ℝ) ≤ sizeR w :=
      ((run_good (deal w.s) (total w.n)).card_le j).trans (sub_le_self _ zero_le_one)
    rw [← mul_div_assoc,div_le_iff₀ p,mul_comm d]
    exact mul_le_mul_of_nonneg_right u hd.le

def sampleDef (w : World) (j : ℕ) (t : ℝ) :=
  (1/sizeR w) * ∑ e ∈ treeS w j, if t/sizeR w < w.ω e then (1:ℝ) else 0
lemma boxes_sum (w : World) (j d l) :
    boxes w j d l = d * ∑ i ∈ range l, sampleDef w j (i*d) := by
  unfold boxes rect sampleDef
  rw [← mul_sum,sum_comm,← mul_sum,← mul_assoc,mul_one_div]
  simp only [mul_div_assoc]

lemma sampleDef_eq {w : World} (h : Proper w) (j t) :
    sampleDef w j t = (((treeS w j).card:ℝ)-(slice w j (loadT w t)).card)/sizeR w := by
  have a : slice w j (loadT w t) = treeS w j ∩ under w.ω (t/sizeR w) := by
    rw [← under_eq h]
    exact (run_old _ (load_le w t) (deal_fresh w.s) j).symm
  have b : (treeS w j).filter (fun e => t/sizeR w < w.ω e) =
      treeS w j \ slice w j (loadT w t) := by
    rw [a];ext e;simp [under]
  have sub : slice w j (loadT w t) ⊆ treeS w j := a ▸ inter_subset_left
  rw [sampleDef,sum_boole,b,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),one_div,
    inv_mul_eq_div]


lemma run_card_lip (w : World) (j : ℕ) (a b : ℕ) :
    |((slice w j a).card:ℝ) - (slice w j b).card| ≤ |(a:ℝ)-b| := by
  have h (m l : ℕ) (u : m ≤ l) : ((slice w j l).card:ℝ) - (slice w j m).card ≤ (l:ℝ)-m := by
    induction l, u using Nat.le_induction with
    | base => simp
    | succ l u ih =>
      have g : slice w j (l+1) ⊆ insert (deal w.s l) (slice w j l) := by
        unfold slice
        rw [run];unfold push;split
        · exact Subset.rfl
        · exact subset_insert _ _
      have z : ((slice w j (l+1)).card:ℝ) ≤ (slice w j l).card+1 := by
        exact_mod_cast (card_le_card g).trans (card_insert_le _ _)
      push_cast;linarith
  have g (m l : ℕ) (u : m ≤ l) : ((slice w j m).card:ℝ) ≤ (slice w j l).card :=
    Nat.cast_le.mpr (card_le_card (run_mono (deal w.s) j u))
  rcases le_total a b with u|u
  · rw [abs_of_nonpos (sub_nonpos.mpr (g _ _ u)),abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr u))]
    linarith [h _ _ u]
  · rw [abs_of_nonneg (sub_nonneg.mpr (g _ _ u)),abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr u))]
    exact h _ _ u

lemma deficit_eq (w : World) (j t) :
    1+(valP (j+1) t w - valP j t w)/2 = 1-((slice w j (idx w.n t)).card:ℝ)/sizeR w := by
  unfold valP obsP atT slice sizeR
  rw [paid];ring

lemma sample_close {w : World} (h : Proper w) (j t) (hf : debt w (j+1) (total w.n) < 1) :
    |sampleDef w j t - (1+(valP (j+1) t w - valP j t w)/2)| ≤
      1/sizeR w + |(loadT w t:ℝ)/sizeR w - clockT w t/2| := by
  have hp := size_pos w
  have z : (toGraph w.n (treeS w j)).IsTree :=
    (run_good (deal w.s) (total w.n)).finish hf (Nat.lt_succ_self _)
  have e : ((treeS w j).card:ℝ)+1 = sizeR w := by
    unfold sizeR; exact_mod_cast ((tree_iff _).mp z).2
  rw [sampleDef_eq h,deficit_eq]
  have e' : clockT w t/2 = (idx w.n t:ℝ)/sizeR w := by unfold sizeR clockT clockR;ring
  rw [e',← sub_div,abs_div,abs_of_pos hp,← add_div]
  have a := run_card_lip w j (loadT w t) (idx w.n t)
  apply abs_le.mpr
  constructor
  · field_simp; linarith [(abs_le.mp a).2]
  · field_simp; linarith [(abs_le.mp a).1]


section
variable {L : WF} (h : Typical L)
include h
lemma Typical.finished {j C} (hc : ∀ᶠ w in (L : Filter World), loadCost w (j+1) ≤ C*sizeR w^3) :
    ∀ᶠ w in (L : Filter World), debt w (j+1) (total w.n) < 1 := by
  filter_upwards [hc,h.big.grow.eventually (eventually_gt_atTop (32*C))] with w hw hu
  exact finish_last hw hu

lemma Typical.missing {j C} (hc : ∀ᶠ w in (L : Filter World), loadCost w (j+1) ≤ C*sizeR w^3)
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun w => sampleDef w j t) (L : Filter World) (𝓝 (deficit (LP L) j t)) := by
  have a := (((convP L (j+1) t).sub (convP L j t)).div_const 2).const_add 1
  have e := h.big.clock t
  rw [max_eq_left ht] at e
  have g := h.big.inv.add (((h.load ht).sub (e.div_const 2)).abs)
  simp only [sub_self,abs_zero,add_zero] at g
  have b : Tendsto (fun w => sampleDef w j t - (1+(valP (j+1) t w - valP j t w)/2))
      (L : Filter World) (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds g
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [h.proper,h.finished hc] with w hw hu
      rw [sub_zero,Real.norm_eq_abs];exact sample_close hw j t hu
  simpa only [zero_add,sub_add_cancel,deficit] using b.add a

lemma Typical.boxes_lim {j C} (hc : ∀ᶠ w in (L : Filter World), loadCost w (j+1) ≤ C*sizeR w^3)
    {d : ℝ} (hd : 0 < d) (l : ℕ) :
    Tendsto (fun w => boxes w j d l) (L : Filter World) (𝓝 (grid (LP L) d j l)) := by
  simp only [boxes_sum,grid]
  exact (tendsto_finsetSum (range l) (fun (i : ℕ) _ => h.missing hc (show 0 ≤ (i:ℝ)*d by positivity))).const_mul d

lemma Typical.grid_est {j C} (hc : ∀ᶠ w in (L : Filter World), loadCost w (j+1) ≤ C*sizeR w^3)
    {d : ℝ} (hd : 0 < d) {l : ℕ} (hl : 32 ≤ l*d) :
    ∀ᶠ w in (L : Filter World),
      boxes w j d l - d ≤ W w.n w.ω (j+1) ∧ W w.n w.ω (j+1) ≤ boxes w j d l + 512*C/(l*d) := by
  filter_upwards [h.proper,h.bulk,h.finished hc,hc,h.big.grow.eventually (eventually_gt_atTop 4)]
    with w hw hb hf hu hn
  rw [W_eq (deal_fresh w.s) (ranked_strict hw.1) (deal_all w.s) hf]
  have e := boxes_bounds hw j hd l
  exact ⟨sub_le_iff_le_add.mpr e.2,
    e.1.trans (add_le_add le_rfl (spill_bound hw hb hn hl j hu))⟩
end


/- Uniqueness makes the cutoff on the number of forests independent of
the choice of bad samples. The order of quantifiers matters here. -/
lemma uniform_grid {d ε : ℝ} {l : ℕ} (hd : 0 < d) (hl : l*d = (2:ℝ)) (he : d < ε) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ P, Wave P → ∀ᶠ r in atTop,
      |grid P d j r - (2*(j:ℝ)+1)| < ε := by
  by_cases h : ∃ P, Wave P
  · obtain ⟨P,hp⟩ := h
    obtain ⟨J,hJ⟩ := eventually_atTop.mp (hp.grid_close hd hl he)
    refine ⟨J,fun j hj Q hq => ?_⟩
    rw [hq.uniq hp];exact hJ j hj
  · exact ⟨0,fun _ _ P hp => False.elim (h ⟨P,hp⟩)⟩

lemma fixed_tree {j : ℕ} {d ε : ℝ} (hd : 0 < d) (he : d < ε/4)
    (h : ∀ P, Wave P → ∀ᶠ r in atTop, |grid P d j r - (2*(j:ℝ)+1)| < ε/4) :
    ∃ N : ℕ, ∀ n ≥ N,
      (prob n).real {ω | ε < |W n ω (j+1) - (2*(j:ℝ)+1)|} ≤ ε := by
  by_contra! g
  let Q (w : World) := ε < |W w.n w.ω (j+1) - (2*(j:ℝ)+1)|
  have a : ∀ N, ∃ n ≥ N, ∃ b : 2 ≤ n, ε < (prob n).real {ω | Q (sample b ω)} := by
    intro N
    obtain ⟨n,hn,u⟩ := g (max N 2)
    exact ⟨n,(le_max_left _ _).trans hn,(le_max_right _ _).trans hn,u⟩
  have ep : 0 < ε := by linarith
  obtain ⟨L,hl,C,hc,hb⟩ := witnesses (k:=j+1) ep a
  have c := hl.cost (hb.mono (fun w e => e.2))
  have e := h _ hl.accurate.wave
  have v : Tendsto (fun r : ℕ => (r:ℝ)*d) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hd
  obtain ⟨r,hr,hr₁,hr₂⟩ := (e.and ((v.eventually (eventually_ge_atTop 32)).and
    (v.eventually (eventually_ge_atTop (512*C/(ε/4)))))).exists
  have rp : 0 < (r:ℝ)*d := by linarith
  have et : 512*C/((r:ℝ)*d) ≤ ε/4 := (div_le_iff₀ rp).mpr
    (by linarith [(div_le_iff₀ (by positivity : 0 < ε/4)).mp hr₂])
  have l := hl.boxes_lim c hd r
  have m := hl.grid_est c hd hr₁
  have f := Metric.tendsto_nhds.mp l (ε/4) (by positivity)
  obtain ⟨w,⟨hw,_⟩,⟨u,x⟩,y⟩ := (hb.and (m.and f)).exists
  unfold Q at hw
  rw [Real.dist_eq] at y
  have b := abs_lt.mp hr
  have z := abs_lt.mp y
  exact hw.not_ge (abs_le.mpr ⟨by linarith [b.1,z.1],by linarith [b.2,z.2]⟩)

end JSM
end

open JSM OMA.S_arxiv_1906_01533

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_01533.main := by
  intro ε hε
  obtain ⟨l,d,hd,he,e⟩ := mesh (s:=0) (t:=2) (by norm_num) (by positivity : 0 < ε/4)
  rw [zero_add] at e
  obtain ⟨J,hJ⟩ := uniform_grid hd e he
  refine ⟨J+1,by omega,?_⟩
  rintro (_|j) hj
  · omega
  · rw [show 2*((j+1:ℕ):ℝ)-1 = 2*(j:ℝ)+1 by push_cast;ring]
    exact fixed_tree hd he (hJ j (by omega))
