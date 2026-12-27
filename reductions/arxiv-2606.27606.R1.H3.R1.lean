import OMAReductions.R_arxiv_2606_27606_R1

-- Reduction arxiv-2606.27606.R1.H3.R1 of step arxiv-2606.27606.R1.H3
-- Credit: @flash631

/-!
Write y i = i * x i and use the weight i^(5/3) in a square along the shift b ↦ a+b.
This leaves the cubic sum of K a b * y a * y b^2 - y a * y b * y (a+b).
See EugeneDraitsev's note 3156834 on https://lefttosolve.com/p/arxiv-2606.27606
for the choice of weight.

H1 is a finite family of row inequalities on subsets of [1,400]. For the
integer certificate see notes 3188099, 3188110 and 3188112 on the H3 board.
H2 asks for a direction on each remaining support in which the derivative
of the cubic is nonnegative throughout the positive orthant. This is a
quadratic inequality. The direction may depend on the support but must
work for all inputs on it. It can have zero entries.

To reduce the support, subtract a multiple of the direction until some
entry vanishes. An exact three-point identity compares the two endpoints.
-/

namespace OMA.R_arxiv_2606_27606_R1_H3_R1

open Finset OMA.S_arxiv_2606_27606

def H1 : Prop :=
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (5 / 3 : ℝ)
  let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
  ∀ J : Finset ℕ, 0 ∉ J → J.Nonempty → J ⊆ Icc 1 400 →
    ∃ h : ℕ → ℝ, (∀ i ∈ J, 0 < h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      let M : ℕ → ℕ → ℝ := fun i j => K i j * h j + K j i * h i - h (i+j) - h ((i-j) + (j-i))
      ∀ i ∈ J, 0 ≤ ∑ j ∈ J,
        (K j i * h j * h i + (if i = j then M i j else min 0 (M i j)) * h j)

def H2 : Prop :=
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (5 / 3 : ℝ)
  let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
  ∀ J : Finset ℕ, 0 ∉ J → J.Nonempty → ¬ (J ⊆ Icc 1 400) →
      ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ ∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b)))

lemma rows_shift (J : Finset ℕ) (h z : ℕ → ℝ) (b : ℕ)
    (h0 : ∀ i : ℕ, i ∉ J → h i = 0)
    (z0 : ∀ i : ℕ, i ∉ J → z i = 0) (hp : 0 ∉ J) :
    (∑ a ∈ J, h a * z b * z (a+b)) = ∑ j ∈ J, h (j-b) * z b * z j := by
  let shift : ℕ ↪ ℕ := ⟨fun a => a+b, fun _ _ heq => Nat.add_right_cancel heq⟩
  let A := J.map shift
  let term (j : ℕ) := h (j-b) * z b * z j
  have ha : ∀ j ∉ A, term j = 0 := by
    intro j hj
    by_cases hle : j ≤ b
    · simp [term, Nat.sub_eq_zero_of_le hle, h0 0 hp]
    · have hm : j-b ∉ J := by
        intro hb
        apply hj
        exact mem_map.mpr ⟨j-b, hb, show (j-b)+b = j by omega⟩
      simp [term, h0 _ hm]
  have hz : ∀ j ∉ J, term j = 0 := by
    intro j hj
    simp [term, z0 j hj]
  calc
    _ = ∑ j ∈ A, term j := by
      dsimp [A]
      rw [sum_map]
      refine sum_congr rfl fun a _ => ?_
      change h a * z b * z (a+b) = h ((a+b)-b) * z b * z (a+b)
      rw [Nat.add_sub_cancel]
    _ = ∑ j ∈ A ∪ J, term j :=
      sum_subset subset_union_left fun j _ hj => ha j hj
    _ = ∑ j ∈ J, term j :=
      (sum_subset subset_union_right fun j _ hj => hz j hj).symm
    _ = _ := rfl

lemma rows_difference (J : Finset ℕ) (h z : ℕ → ℝ)
    (h0 : ∀ i : ℕ, i ∉ J → h i = 0)
    (z0 : ∀ i : ℕ, i ∉ J → z i = 0) (hp : 0 ∉ J) :
    (∑ a ∈ J, ∑ b ∈ J, (h a * z b * z (a+b) + z a * h b * z (a+b))) =
      ∑ i ∈ J, ∑ j ∈ J, h ((i-j)+(j-i)) * z i * z j := by
  have first :
      (∑ a ∈ J, ∑ b ∈ J, h a * z b * z (a+b)) =
        ∑ i ∈ J, ∑ j ∈ J, h (j-i) * z i * z j := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => rows_shift J h z b h0 z0 hp
  have second :
      (∑ a ∈ J, ∑ b ∈ J, z a * h b * z (a+b)) =
        ∑ i ∈ J, ∑ j ∈ J, h (i-j) * z i * z j := by
    calc
      _ = ∑ a ∈ J, ∑ b ∈ J, h a * z b * z (a+b) := by
        rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [Nat.add_comm b a]
        ring
      _ = ∑ i ∈ J, ∑ j ∈ J, h (j-i) * z i * z j := first
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [sum_add_distrib]
  rw [first, second, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases le_total i j with hij | hji
  · simp only [Nat.sub_eq_zero_of_le hij, h0 0 hp, zero_mul, add_zero, zero_add]
  · simp only [Nat.sub_eq_zero_of_le hji, h0 0 hp, zero_mul, add_zero, zero_add]

lemma rows_sum_pair_mono (J : Finset ℕ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ i ∈ J, ∀ j ∈ J, f i j + f j i ≤ g i j + g j i) :
    (∑ i ∈ J, ∑ j ∈ J, f i j) ≤ ∑ i ∈ J, ∑ j ∈ J, g i j := by
  have pairSum := sum_le_sum (s := J) fun i hi => sum_le_sum (s := J) fun j hj => h i hi j hj
  simp only [sum_add_distrib] at pairSum
  have sf : (∑ i ∈ J, ∑ j ∈ J, f j i) = ∑ i ∈ J, ∑ j ∈ J, f i j := sum_comm
  have sg : (∑ i ∈ J, ∑ j ∈ J, g j i) = ∑ i ∈ J, ∑ j ∈ J, g i j := sum_comm
  rw [sf, sg] at pairSum
  linarith only [pairSum]

lemma rows_pair_bound (u v x y : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2 * (x*y) ≤ v * (x^2/u) + u * (y^2/v) := by
  refine le_of_mul_le_mul_right ?_ (mul_pos hu hv)
  have cancel : (v * (x^2/u) + u * (y^2/v)) * (u*v) = (v*x)^2 + (u*y)^2 := by
    field_simp
  rw [cancel]
  nlinarith only [sq_nonneg (v*x-u*y)]

theorem of_rows (K : ℕ → ℕ → ℝ)
    (J : Finset ℕ) (h : ℕ → ℝ) (hh : ∀ i ∈ J, 0 < h i)
    (h0 : ∀ i : ℕ, i ∉ J → h i = 0)
    (hp : 0 ∉ J)
    (rows : let M : ℕ → ℕ → ℝ := fun i j => K i j * h j + K j i * h i - h (i+j) - h ((i-j) + (j-i))
      ∀ i ∈ J, 0 ≤ ∑ j ∈ J,
        (K j i * h j * h i + (if i = j then M i j else min 0 (M i j)) * h j))
    (z : ℕ → ℝ) (hz : ∀ i : ℕ, 0 ≤ z i) (z0 : ∀ i : ℕ, i ∉ J → z i = 0) :
    0 ≤ ∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b))) := by
  let M (i j : ℕ) := K i j * h j + K j i * h i - h (i+j) - h ((i-j)+(j-i))
  let L (i j : ℕ) := if i = j then M i j else min 0 (M i j)
  have symm (i j : ℕ) : M i j = M j i := by
    dsimp [M]
    rw [Nat.add_comm j i, Nat.add_comm (j-i) (i-j)]
    ring
  have clipped :
      (∑ i ∈ J, ∑ j ∈ J, L i j * h j * (z i ^ 2 / h i)) ≤
        ∑ i ∈ J, ∑ j ∈ J, M i j * z i * z j := by
    apply rows_sum_pair_mono
    intro i hi j hj
    have hi' := hh i hi
    have hj' := hh j hj
    by_cases hij : i = j
    · subst j
      simp only [L, if_pos rfl]
      apply le_of_eq
      field_simp
    · simp only [L, if_neg hij, if_neg (Ne.symm hij), ← symm i j]
      have pair := rows_pair_bound (h i) (h j) (z i) (z j) hi' hj'
      calc
        _ = min 0 (M i j) * (h j * (z i ^ 2 / h i) + h i * (z j ^ 2 / h j)) := by
          ring
        _ ≤ min 0 (M i j) * (2 * (z i * z j)) :=
          mul_le_mul_of_nonpos_left pair (min_le_left _ _)
        _ ≤ M i j * (2 * (z i * z j)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _)
            (mul_nonneg (by norm_num) (mul_nonneg (hz i) (hz j)))
        _ = _ := by ring
  have rowSum :
      0 ≤ ∑ i ∈ J, ∑ j ∈ J, (K j i * h j * z i ^ 2 + L i j * h j * (z i ^ 2 / h i)) := by
    apply sum_nonneg
    intro i hi
    have hi' := hh i hi
    have row : 0 ≤ ∑ j ∈ J, (K j i * h j * h i + L i j * h j) := rows i hi
    calc
      0 ≤ (∑ j ∈ J, (K j i * h j * h i + L i j * h j)) * (z i ^ 2 / h i) :=
        mul_nonneg row (by positivity)
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun j _ => ?_
        field_simp
  have nonneg :
      0 ≤ ∑ i ∈ J, ∑ j ∈ J, (K j i * h j * z i ^ 2 + M i j * z i * z j) := by
    refine rowSum.trans ?_
    simpa only [sum_add_distrib] using
      add_le_add (le_refl (∑ i ∈ J, ∑ j ∈ J, K j i * h j * z i ^ 2)) clipped
  have diag :
      (∑ a ∈ J, ∑ b ∈ J, K a b * h a * z b ^ 2) =
        ∑ i ∈ J, ∑ j ∈ J, K j i * h j * z i ^ 2 := sum_comm
  have cross :
      (∑ a ∈ J, ∑ b ∈ J, K a b * (2 * z a * z b * h b)) =
        ∑ a ∈ J, ∑ b ∈ J, (K a b * h b + K b a * h a) * z a * z b := by
    calc
      _ = (∑ a ∈ J, ∑ b ∈ J, K a b * h b * z a * z b) +
          (∑ a ∈ J, ∑ b ∈ J, K a b * h b * z a * z b) := by
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _ = _ := by
        conv_lhs =>
          arg 2
          rw [sum_comm]
        simp only [← sum_add_distrib]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  refine le_of_le_of_eq nonneg ?_
  symm
  calc
    _ = (∑ a ∈ J, ∑ b ∈ J, K a b * h a * z b ^ 2) +
        (∑ a ∈ J, ∑ b ∈ J, K a b * (2 * z a * z b * h b)) -
        (∑ a ∈ J, ∑ b ∈ J, (h a * z b * z (a+b) + z a * h b * z (a+b))) -
        (∑ a ∈ J, ∑ b ∈ J, z a * z b * h (a+b)) := by
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = _ := by
      rw [diag, cross, rows_difference J h z h0 z0 hp]
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      dsimp [M]
      ring

private theorem supp_sum_subset (K : ℕ → ℕ → ℝ) (z : ℕ → ℝ)
    {J L : Finset ℕ} (hsub : J ⊆ L) (hcut : ∀ i, i ∉ J → z i = 0) :
    (∑ a ∈ J, ∑ b ∈ J, (K a b * z a * z b ^ 2 - z a * z b * z (a + b))) =
      ∑ a ∈ L, ∑ b ∈ L, (K a b * z a * z b ^ 2 - z a * z b * z (a + b)) := by
  calc
    _ = ∑ a ∈ J, ∑ b ∈ L, (K a b * z a * z b ^ 2 - z a * z b * z (a + b)) := by
      apply sum_congr rfl
      intro a _
      apply sum_subset hsub
      intro b _ hb
      simp [hcut b hb]
    _ = _ := by
      apply sum_subset hsub
      intro a _ ha
      simp [hcut a ha]

private theorem supp_directional_identity (J : Finset ℕ) (K : ℕ → ℕ → ℝ)
    (h r : ℕ → ℝ) (t : ℝ) :
    let F := fun z : ℕ → ℝ =>
      ∑ a ∈ J, ∑ b ∈ J, (K a b * z a * z b ^ 2 - z a * z b * z (a + b))
    let B := fun z : ℕ → ℝ =>
      ∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a + b) + z a * h b * z (a + b) + z a * z b * h (a + b)))
    let z := fun i => r i + t * h i
    6 * (F z - F r) = t * (B z + B r + B (fun i => z i + r i)) := by
  dsimp only
  simp_rw [← sum_sub_distrib, ← sum_add_distrib]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring


theorem support_induction (K : ℕ → ℕ → ℝ)
    (cert : ∀ J : Finset ℕ, 0 ∉ J → J.Nonempty →
      ∃ h : ℕ → ℝ, (∀ i : ℕ, 0 ≤ h i) ∧ (∀ i : ℕ, i ∉ J → h i = 0) ∧
      (∃ i ∈ J, 0 < h i) ∧
      ∀ z : ℕ → ℝ, (∀ i : ℕ, 0 ≤ z i) → (∀ i : ℕ, i ∉ J → z i = 0) →
      0 ≤ ∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * z b ^ 2 + 2 * z a * z b * h b) -
        (h a * z b * z (a+b) + z a * h b * z (a+b) + z a * z b * h (a+b))))
    (N : ℕ) (y : ℕ → ℝ) (hy : ∀ n, 0 ≤ y n)
    (cut : ∀ n, n ∉ Icc 1 N → y n = 0) :
    0 ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (K a b * y a * y b ^ 2 - y a * y b * y (a+b)) := by
  classical
  let F := fun (J : Finset ℕ) (z : ℕ → ℝ) =>
    ∑ a ∈ J, ∑ b ∈ J, (K a b * z a * z b ^ 2 - z a * z b * z (a + b))
  have hF : ∀ (J : Finset ℕ), 0 ∉ J → ∀ (z : ℕ → ℝ),
      (∀ i ∈ J, 0 < z i) → (∀ i, i ∉ J → z i = 0) → 0 ≤ F J z := by
    intro J
    induction J using Finset.strongInduction with
    | H J ih =>
      intro hJ z hz hzero
      by_cases hne : J.Nonempty
      · obtain ⟨h, hh, hzeroH, hexH, hcert⟩ := cert J hJ hne
        let P := J.filter fun i => 0 < h i
        have hP : P.Nonempty := by
          obtain ⟨i, hi, hhi⟩ := hexH
          exact ⟨i, mem_filter.mpr ⟨hi, hhi⟩⟩
        obtain ⟨p, hp, hmin⟩ := exists_min_image P (fun i => z i / h i) hP
        have hpJ : p ∈ J := (mem_filter.mp hp).1
        have hhp : 0 < h p := (mem_filter.mp hp).2
        let t := z p / h p
        have ht : 0 ≤ t := (div_pos (hz p hpJ) hhp).le
        let r := fun i => z i - t * h i
        have hrCut (i : ℕ) (hi : i ∉ J) : r i = 0 := by
          simp [r, hzero i hi, hzeroH i hi]
        have hr (i : ℕ) : 0 ≤ r i := by
          by_cases hi : i ∈ J
          · change 0 ≤ z i - t * h i
            by_cases hiH : 0 < h i
            · have hle : t ≤ z i / h i := hmin i (mem_filter.mpr ⟨hi, hiH⟩)
              exact sub_nonneg.mpr ((le_div_iff₀ hiH).mp hle)
            · have hiZero : h i = 0 := le_antisymm (le_of_not_gt hiH) (hh i)
              simpa only [hiZero, mul_zero, sub_zero] using (hz i hi).le
          · rw [hrCut i hi]
        have hrp : r p = 0 := by
          change z p - (z p / h p) * h p = 0
          rw [div_mul_cancel₀ _ (ne_of_gt hhp), sub_self]
        let L := J.filter fun i => 0 < r i
        have hsub : L ⊆ J := filter_subset _ _
        have hpL : p ∉ L := by simp [L, hrp]
        have hLt : L ⊂ J :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hpL (heq.symm ▸ hpJ)⟩
        have hrZero : ∀ i, i ∉ L → r i = 0 := by
          intro i hi
          by_cases hiJ : i ∈ J
          · exact le_antisymm (le_of_not_gt fun hri => hi (mem_filter.mpr ⟨hiJ, hri⟩)) (hr i)
          · exact hrCut i hiJ
        have hFL := ih L hLt (fun hzL => hJ (hsub hzL)) r
          (fun i hi => (mem_filter.mp hi).2) hrZero
        have hFr : 0 ≤ F J r := by
          simpa only [F, supp_sum_subset K r hsub hrZero] using hFL
        let B := fun w : ℕ → ℝ =>
          ∑ a ∈ J, ∑ b ∈ J, (K a b * (h a * w b ^ 2 + 2 * w a * w b * h b) -
            (h a * w b * w (a + b) + w a * h b * w (a + b) + w a * w b * h (a + b)))
        have hzNonneg (i : ℕ) : 0 ≤ z i := by
          by_cases hi : i ∈ J
          · exact (hz i hi).le
          · rw [hzero i hi]
        have hBz : 0 ≤ B z := hcert z hzNonneg hzero
        have hBr : 0 ≤ B r := hcert r hr hrCut
        have hBsum : 0 ≤ B (fun i => z i + r i) :=
          hcert _ (fun i => add_nonneg (hzNonneg i) (hr i)) (by
            intro i hi
            simp [hzero i hi, hrCut i hi])
        have hstep : 6 * (F J z - F J r) = t * (B z + B r + B (fun i => z i + r i)) := by
          have hEq : z = (fun i => r i + t * h i) := by
            funext i
            change z i = z i - t * h i + t * h i
            ring
          rw [hEq]
          exact supp_directional_identity J K h r t
        have hdiff : 0 ≤ 6 * (F J z - F J r) :=
          hstep.symm ▸ mul_nonneg ht (add_nonneg (add_nonneg hBz hBr) hBsum)
        linarith only [hFr, hdiff]
      · simp [F, not_nonempty_iff_eq_empty.mp hne]
  let J := (Icc 1 N).filter fun i => 0 < y i
  have hsub : J ⊆ Icc 1 N := filter_subset _ _
  have hzero : ∀ i, i ∉ J → y i = 0 := by
    intro i hi
    by_cases hiN : i ∈ Icc 1 N
    · exact le_antisymm (le_of_not_gt fun hyi => hi (mem_filter.mpr ⟨hiN, hyi⟩)) (hy i)
    · exact cut i hiN
  have hJ : 0 ∉ J := by simp [J]
  have h := hF J hJ y (fun i hi => (mem_filter.mp hi).2) hzero
  simpa only [F, supp_sum_subset K y hsub hzero] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8af0723de6b7e5c30a0b5fc267be80f16e81c75c/proofs/arxiv-2606.27606.R1.H2.lean (via LTS Wiki)
private theorem charge_shiftSum (N a : ℕ) (g x : ℕ → ℝ)
    (cut : ∀ n, N < n → x n = 0) :
    (∑ b ∈ Icc 1 N, g b * x (a+b)^2) =
      ∑ b ∈ Icc 1 N, (if a < b then g (b-a) else 0) * x b^2 := by
  simp only [ite_mul, zero_mul, ← sum_filter]
  rw [← sum_filter_of_ne (p := fun b => a+b ≤ N) (s := Icc 1 N)
    (f := fun b => g b * x (a+b)^2) (by
      intro b _ h
      by_contra! h'
      simp [cut _ h'] at h)]
  refine sum_bij' (fun b _ => a+b) (fun b _ => b-a) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at *
    omega
  · intro b _
    simp

theorem charge (w : ℕ → ℝ) (pw : ∀ i : ℕ, 0 < i → 0 < w i)
    (K : ℕ → ℕ → ℝ)
    (keq : K = fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2))
    (core : ∀ (N : ℕ) (y : ℕ → ℝ), (∀ n, 0 ≤ y n) → (∀ n, n ∉ Icc 1 N → y n = 0) →
      0 ≤ ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, (K a b * y a * y b ^ 2 - y a * y b * y (a+b)))
    (N : ℕ) (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (cut : ∀ n, N < n → x n = 0) :
    C N x ≤ 2 * A N x * E3 N x := by

  let s := Icc 1 N
  let y (i : ℕ) : ℝ := (i : ℝ) * x i
  let F (a b : ℕ) := (b : ℝ)^3 * w b / w (a+b)
  let G (a b : ℕ) := (b : ℝ)^3 * w (a+b) / w b
  let H (a b : ℕ) := if a < b then G a (b-a) else 0
  let square (a b : ℕ) :=
    x a * (b : ℝ)^3 * (w b * x b - w (a+b) * x (a+b))^2 / (w b * w (a+b))
  let cross (a b : ℕ) := (b : ℝ)^3 * x a * x b * x (a+b)
  let tri (a b : ℕ) := y a * y b * y (a+b)
  let u := ∑ a ∈ s, ∑ b ∈ s, tri a b
  let v := ∑ a ∈ s, ∑ b ∈ s, cross a b
  let d := ∑ a ∈ s, ∑ b ∈ s, K a b * y a * y b^2
  let r := ∑ a ∈ s, ∑ b ∈ s, square a b
  let diag := ∑ a ∈ s, ∑ b ∈ s, (x a * (F a b * x b^2) + x a * (H a b * x b^2))
  have hy : ∀ i, 0 ≤ y i := fun i => mul_nonneg (Nat.cast_nonneg i) (hx i)
  have hycut : ∀ i, i ∉ Icc 1 N → y i = 0 := by
    intro i hi
    by_cases hz : i = 0
    · simp [y, hz]
    have hi' : N < i := by
      simp only [mem_Icc] at hi
      omega
    simp [y, cut i hi']
  have hcore : 0 ≤ d - u := by
    simpa only [d, u, s, tri, sum_sub_distrib] using core N y hy hycut
  have hrnonneg : 0 ≤ r := by
    refine sum_nonneg fun a _ => sum_nonneg fun b hb => ?_
    have hb0 : 0 < b := (mem_Icc.mp hb).1
    exact div_nonneg (mul_nonneg (mul_nonneg (hx a) (by positivity)) (sq_nonneg _))
      (mul_pos (pw b hb0) (pw (a+b) (by omega))).le
  -- Expand each square and reindex its second diagonal term.
  have hsquare : r + 2 * v = diag := by
    unfold r v diag
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    calc
      _ = ∑ b ∈ s, (x a * (F a b * x b^2) + x a * (G a b * x (a+b)^2)) := by
        refine sum_congr rfl fun b hb => ?_
        have hb0 : 0 < b := (mem_Icc.mp hb).1
        have hw := (pw b hb0).ne'
        have hw' := (pw (a+b) (by omega)).ne'
        dsimp only [square, cross, F, G]
        field_simp [hw, hw']
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, s, H]
        rw [charge_shiftSum N a (G a) x cut]
  have hdiag : 2 * A N x * E3 N x = 2 * d + diag := by
    calc
      _ = ∑ a ∈ s, ∑ b ∈ s, 2 * x a * ((b : ℝ)^3 * x b^2) := by
        rw [A, E3, mul_sum (a := (2 : ℝ)), sum_mul]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
      _ = _ := by
        unfold d diag
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
        have ha0 : 0 < a := (mem_Icc.mp ha).1
        have hb0 : 0 < b := (mem_Icc.mp hb).1
        have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0.ne'
        have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0.ne'
        have hH : H a b =
            (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0) := by
          dsimp only [H, G]
          by_cases h : a < b
          · rw [if_pos h, if_pos h, show a + (b-a) = b by omega]
          · rw [if_neg h, if_neg h]
        have hK : K a b = (2 * (b : ℝ)^3 - F a b - H a b) /
            (2 * (a : ℝ) * (b : ℝ)^2) := by
          rw [hH, keq]
        rw [hK]
        dsimp only [y]
        field_simp [ha', hb']
        ring
  -- The convolution kernel contains two copies of the symmetric cubic cross term.
  have hc : C N x = 2 * u + 2 * v := by
    calc
      _ = ∑ a ∈ s, ∑ b ∈ s, (2 * tri a b + cross a b + cross b a) := by
        unfold C
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        dsimp only [tri, cross, y]
        rw [Nat.add_comm b a, Nat.cast_add]
        ring
      _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, u, v]
        rw [show (∑ a ∈ s, ∑ b ∈ s, cross b a) = v from sum_comm]
        dsimp only [v]
        ring
  linarith only [hcore, hrnonneg, hdiag, hsquare, hc]

theorem peng_bound (small : H1) (large : H2) (N : ℕ) (x : ℕ → ℝ)
    (hx : ∀ n, 0 ≤ x n) (cut : ∀ n, N < n → x n = 0) :
    C N x ≤ 2 * A N x * E3 N x := by
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (5 / 3 : ℝ)
  let K : ℕ → ℕ → ℝ := fun (a b : ℕ) =>
      (2 * (b : ℝ)^3 - (b : ℝ)^3 * w b / w (a+b) -
        (if a < b then ((b-a : ℕ) : ℝ)^3 * w b / w (b-a) else 0)) /
      (2 * (a : ℝ) * (b : ℝ)^2)
  have hw : ∀ i : ℕ, 0 < i → 0 < w i := by
    intro i hi
    exact Real.rpow_pos_of_pos (by exact_mod_cast hi) _
  refine charge w hw K rfl (support_induction K ?_) N x hx cut
  intro J hzero hne
  by_cases sub : J ⊆ Icc 1 400
  · obtain ⟨h, hh, h0, hr⟩ := small J hzero hne sub
    have hnonneg : ∀ i, 0 ≤ h i := by
      intro i
      by_cases hi : i ∈ J
      · exact (hh i hi).le
      · exact (h0 i hi).ge
    obtain ⟨i, hi⟩ := hne
    exact ⟨h, hnonneg, h0, ⟨i, hi, hh i hi⟩, of_rows K J h hh h0 hzero hr⟩
  · exact large J hzero hne sub

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8af0723de6b7e5c30a0b5fc267be80f16e81c75c/proofs/arxiv-2606.27606.R1.H2.lean#L29-L57 (via LTS Wiki)
theorem accounting : OMA.R_arxiv_2606_27606_R1.H2 := by
  intro N x F G cut hf hg ident s
  let T (a b : ℕ) := Real.sqrt (F a b * G a b) * x a * x b * x (a+b)
  have pair : (∑ a ∈ s, ∑ b ∈ s, (Real.sqrt (F a b * G a b) + Real.sqrt (F b a * G b a)) *
        x a * x b * x (a+b)) = 2 * ∑ a ∈ s, ∑ b ∈ s, T a b := by
    have swap : (∑ a ∈ s, ∑ b ∈ s, T b a) = ∑ a ∈ s, ∑ b ∈ s, T a b := sum_comm
    rw [two_mul, ← swap]
    conv_rhs => lhs; rw [swap]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    unfold T
    rw [Nat.add_comm b a]
    ring
  rw [pair,mul_sum,← sum_add_distrib,mul_sum (a := (2:ℝ)) (f := x),sum_mul]
  refine sum_congr rfl fun a _ => ?_
  calc
    _ = x a * ((∑ b ∈ s, F a b * x b^2) + ∑ b ∈ s, G a b * x (a+b)^2) := by
      rw [mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      unfold T
      rw [Real.sqrt_mul (hf _ _)]
      ring_nf
      simp only [Real.sq_sqrt (hf _ _),Real.sq_sqrt (hg _ _)]
      ring
    _ = _ := by
      rw [charge_shiftSum N a (G a) x cut,← sum_add_distrib,mul_sum,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [← add_mul,ident]
      ring

-- The square identity is applied with the parent weights as in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8af0723de6b7e5c30a0b5fc267be80f16e81c75c/reductions/arxiv-2606.27606.R1.lean#L49-L66 (via LTS Wiki)
theorem main : H1 → H2 → OMA.R_arxiv_2606_27606_R1.H3 := by
  intro small large N x hx cut s F G D K W T S _
  have hf : ∀ a b, 0 ≤ F a b := by
    intro a b
    unfold F
    split
    · have h : (a:ℝ) ≤ b := by exact_mod_cast (show a ≤ b by omega)
      have hh := pow_le_pow_left₀ (Nat.cast_nonneg a) h 2
      nlinarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg b), pow_nonneg (Nat.cast_nonneg (α := ℝ) b) 3]
    · positivity
  have hg : ∀ a b, 0 ≤ G a b := by intros; unfold G; positivity
  have hi : ∀ a b, F a b + (if a < b then G a (b-a) else 0) = 2*(b:ℝ)^3 := by
    intro a b
    unfold F G
    split
    · rename_i h
      rw [Nat.cast_sub h.le]
      ring
    · ring
  have sumEq : (∑ a ∈ s, ∑ b ∈ s, D a b * x a * x b * x (a+b)) + S =
      2 * A N x * E3 N x := accounting N x F G cut hf hg hi
  let R := ∑ a ∈ s, ∑ b ∈ s, max 0 (D a b + W a b - K a b) * x a * x b * x (a+b)
  change T - S ≤ R
  have cmp : (∑ a ∈ s, ∑ b ∈ s, D a b * x a * x b * x (a+b)) + T ≤ R + C N x := by
    unfold R T C
    simp only [s, ← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
       (le_max_right (0:ℝ) (D a b + W a b - K a b)) (hx a)) (hx b)) (hx (a+b))
    unfold K at h
    linarith only [h]
  have hC := peng_bound small large N x hx cut
  linarith only [sumEq, cmp, hC]

end OMA.R_arxiv_2606_27606_R1_H3_R1
