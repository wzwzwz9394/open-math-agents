import OMAStatements.S_mo_295146
import Mathlib

namespace Mo295146Proof

open OMA.S_mo_295146

/-! ## Section 1. Smooth bump functions and the disjointly supported family `psi` -/

lemma nat_le_smoothTop (l : ℕ) : (l : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

lemma smoothTop_succ_le : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  rw [← WithTop.coe_one, ← WithTop.coe_add]
  exact WithTop.coe_le_coe.mpr le_top

lemma differentiable_iteratedDeriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (l : ℕ) :
    Differentiable ℝ (iteratedDeriv l f) :=
  (hf.of_le (nat_le_smoothTop (l + 1))).differentiable_iteratedDeriv l
    (by exact_mod_cast Nat.lt_succ_self l)

noncomputable def beta0Bump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def beta0 (x : ℝ) : ℝ := beta0Bump x

lemma beta0_contDiff : ContDiff ℝ (⊤ : ℕ∞) beta0 :=
  beta0Bump.contDiff

lemma beta0_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Ioo (1 / 4 : ℝ) (3 / 4)) : beta0 x = 0 := by
  apply beta0Bump.zero_of_le_dist
  change (1 / 4 : ℝ) ≤ |x - 1 / 2|
  by_contra hlt
  apply hx
  rw [not_le, abs_lt] at hlt
  constructor <;> linarith

lemma beta0_half : beta0 (1 / 2) = 1 := by
  apply beta0Bump.one_of_mem_closedBall
  simp [beta0Bump]

lemma beta0_iteratedDeriv_bound (l : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv l beta0 x| ≤ M := by
  have hcont : Continuous (fun x => |iteratedDeriv l beta0 x|) :=
    continuous_abs.comp (beta0_contDiff.continuous_iteratedDeriv l (nat_le_smoothTop l))
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
  refine ⟨|iteratedDeriv l beta0 x₀|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · exact hx₀ hx
  · have hzero : beta0 =ᶠ[nhds x] (0 : ℝ → ℝ) := by
      have hxmem : x ∈ (Set.Icc (1 / 4 : ℝ) (3 / 4))ᶜ := fun h =>
        hx ⟨by linarith [h.1], by linarith [h.2]⟩
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hxmem] with y hy
      exact beta0_zero_of_notMem (fun hyo => hy ⟨le_of_lt hyo.1, le_of_lt hyo.2⟩)
    rw [hzero.iteratedDeriv_eq]
    have h0 : iteratedDeriv l (0 : ℝ → ℝ) x = 0 := by
      simp
    rw [h0, abs_zero]
    exact abs_nonneg _

noncomputable def unitBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def unitCutoff (x : ℝ) : ℝ := unitBump x

lemma unitCutoff_contDiff : ContDiff ℝ (⊤ : ℕ∞) unitCutoff :=
  unitBump.contDiff

lemma unitCutoff_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 2) : unitCutoff x = 1 := by
  apply unitBump.one_of_mem_closedBall
  simpa [unitBump, Real.dist_eq] using hx

lemma unitCutoff_zero_of_le_abs {x : ℝ} (hx : 1 ≤ |x|) : unitCutoff x = 0 := by
  apply unitBump.zero_of_le_dist
  simpa [unitBump, Real.dist_eq] using hx

lemma unitCutoff_iteratedDeriv_bound (l : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv l unitCutoff x| ≤ M := by
  have hcont : Continuous (fun x => |iteratedDeriv l unitCutoff x|) :=
    continuous_abs.comp (unitCutoff_contDiff.continuous_iteratedDeriv l (nat_le_smoothTop l))
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-2 : ℝ) ≤ 2)) hcont.continuousOn
  refine ⟨|iteratedDeriv l unitCutoff x₀|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · exact hx₀ hx
  · have hzero : unitCutoff =ᶠ[nhds x] (0 : ℝ → ℝ) := by
      have hxmem : x ∈ (Set.Icc (-1 : ℝ) 1)ᶜ := fun h =>
        hx ⟨by linarith [h.1], by linarith [h.2]⟩
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hxmem] with y hy
      apply unitCutoff_zero_of_le_abs
      by_contra hlt
      rw [not_le, abs_lt] at hlt
      exact hy ⟨le_of_lt hlt.1, le_of_lt hlt.2⟩
    rw [hzero.iteratedDeriv_eq]
    have h0 : iteratedDeriv l (0 : ℝ → ℝ) x = 0 := by
      simp
    rw [h0, abs_zero]
    exact abs_nonneg _

lemma unitCutoff_iteratedDeriv_bound_upto (p : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ l ≤ p, ∀ x : ℝ, |iteratedDeriv l unitCutoff x| ≤ M := by
  choose M _ hM using unitCutoff_iteratedDeriv_bound
  refine ⟨1 + ∑ l ∈ Finset.range (p + 1), M l, ?_, fun l hl x => ?_⟩
  · have hnn : 0 ≤ ∑ l ∈ Finset.range (p + 1), M l :=
      Finset.sum_nonneg fun l _ => le_trans (abs_nonneg _) (hM l 0)
    linarith
  · have hle : M l ≤ ∑ i ∈ Finset.range (p + 1), M i :=
      Finset.single_le_sum (fun i _ => le_trans (abs_nonneg _) (hM i 0))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    linarith [hM l x]

/-- Smooth bump `psi m` supported in `[1 / (m + 3/4), 1 / (m + 1/4)] ⊂ (1 / (m + 1), 1 / m)`. -/
noncomputable def psi (m : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then beta0 (x⁻¹ - (m : ℝ)) else 0

lemma psi_support_Ioo {m : ℕ} {x : ℝ} (h : psi m x ≠ 0) :
    x ∈ Set.Ioo (1 / ((m : ℝ) + 3 / 4)) (1 / ((m : ℝ) + 1 / 4)) := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  by_cases hx : 0 < x
  · simp only [psi, if_pos hx] at h
    have hmem : x⁻¹ - (m : ℝ) ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
      by_contra hnot
      exact h (beta0_zero_of_notMem hnot)
    have h1 : (m : ℝ) + 1 / 4 < x⁻¹ := by linarith [hmem.1]
    have h2 : x⁻¹ < (m : ℝ) + 3 / 4 := by linarith [hmem.2]
    have hp1 : 0 < (m : ℝ) + 1 / 4 := by linarith
    have hp2 : 0 < (m : ℝ) + 3 / 4 := by linarith
    constructor
    · rw [div_lt_iff₀ hp2]
      have hmul := mul_lt_mul_of_pos_left h2 hx
      rwa [mul_inv_cancel₀ (ne_of_gt hx)] at hmul
    · rw [lt_div_iff₀ hp1]
      have hmul := mul_lt_mul_of_pos_left h1 hx
      rwa [mul_inv_cancel₀ (ne_of_gt hx)] at hmul
  · simp [psi, if_neg hx] at h

lemma psi_support_outer {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (h : psi m x ≠ 0) :
    x ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)) := by
  have hmem := psi_support_Ioo h
  have hmp : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨lt_trans (one_div_lt_one_div_of_lt (by linarith) (by linarith)) hmem.1,
    lt_trans hmem.2 (one_div_lt_one_div_of_lt hmp (by linarith))⟩

lemma psi_disjoint {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (hne : m₁ ≠ m₂) {x : ℝ}
    (hx : psi m₁ x ≠ 0) : psi m₂ x = 0 := by
  by_contra hx₂
  have s₁ := psi_support_outer h₁ hx
  have s₂ := psi_support_outer h₂ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
    have : 1 / (m₂ : ℝ) ≤ 1 / ((m₁ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
    linarith [s₁.1, s₂.2]
  · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
    have : 1 / (m₁ : ℝ) ≤ 1 / ((m₂ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
    linarith [s₂.1, s₁.2]

lemma psi_zero_outside_Icc {m₁ m₂ : ℕ} (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (hne : m₁ ≠ m₂) {x : ℝ}
    (hx : x ∈ Set.Icc (1 / ((m₁ : ℝ) + 1)) (1 / (m₁ : ℝ))) : psi m₂ x = 0 := by
  by_contra hx₂
  have s₂ := psi_support_outer h₂ hx₂
  have _ := h₁
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
    have : 1 / (m₂ : ℝ) ≤ 1 / ((m₁ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
    linarith [hx.1, s₂.2]
  · have hle : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
    have : 1 / (m₁ : ℝ) ≤ 1 / ((m₂ : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hle
    linarith [s₂.1, hx.2]

lemma psi_contDiff (m : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (psi m) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have hpos : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => beta0 (y⁻¹ - (m : ℝ))) x :=
      beta0_contDiff.contDiffAt.comp x ((contDiffAt_inv ℝ (ne_of_gt hx)).sub contDiffAt_const)
    refine hpos.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact if_pos hy
  · have hm : (0 : ℝ) < 1 / ((m : ℝ) + 3 / 4) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      positivity
    have hlt : x < 1 / ((m : ℝ) + 3 / 4) := lt_of_le_of_lt (le_of_not_gt hx) hm
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy
    by_contra hne
    have hmem := psi_support_Ioo hne
    have hylt : y < 1 / ((m : ℝ) + 3 / 4) := hy
    linarith [hmem.1, hylt]

lemma psi_peak (m : ℕ) : psi m (1 / ((m : ℝ) + 1 / 2)) = 1 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1 / 2) := by positivity
  rw [psi, if_pos hpos, one_div, inv_inv]
  have hsub : (m : ℝ) + 1 / 2 - (m : ℝ) = 1 / 2 := by ring
  rw [hsub, beta0_half]

lemma psi_eventually_zero_of_notMem {m : ℕ} {x : ℝ}
    (hx : x ∉ Set.Icc (1 / ((m : ℝ) + 3 / 4)) (1 / ((m : ℝ) + 1 / 4))) :
    psi m =ᶠ[nhds x] (0 : ℝ → ℝ) := by
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with y hy
  by_contra hne
  have hs := psi_support_Ioo hne
  exact hy ⟨le_of_lt hs.1, le_of_lt hs.2⟩

lemma psi_iteratedDeriv_zero_of_notMem {m : ℕ} (j : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc (1 / ((m : ℝ) + 3 / 4)) (1 / ((m : ℝ) + 1 / 4))) :
    iteratedDeriv j (psi m) x = 0 := by
  rw [(psi_eventually_zero_of_notMem hx).iteratedDeriv_eq]
  simp

lemma psi_iteratedDeriv_left (m : ℕ) (j : ℕ) :
    iteratedDeriv j (psi m) (1 / ((m : ℝ) + 1)) = 0 := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hlt : 1 / ((m : ℝ) + 1) < 1 / ((m : ℝ) + 3 / 4) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  exact psi_iteratedDeriv_zero_of_notMem j (fun h => not_le_of_gt hlt h.1)

lemma psi_le_one (m : ℕ) (x : ℝ) : |psi m x| ≤ 1 := by
  by_cases hx : 0 < x
  · simp only [psi, if_pos hx, beta0]
    rw [abs_of_nonneg beta0Bump.nonneg]
    exact beta0Bump.le_one
  · simp [psi, if_neg hx]

noncomputable def evalInvList (L : List (ℝ × ℕ × ℕ)) (m : ℕ) (x : ℝ) : ℝ :=
  match L with
  | [] => 0
  | (a, l, s) :: rest =>
    a * iteratedDeriv l beta0 (x⁻¹ - (m : ℝ)) * (x⁻¹) ^ s + evalInvList rest m x

noncomputable def derivInvList (L : List (ℝ × ℕ × ℕ)) : List (ℝ × ℕ × ℕ) :=
  match L with
  | [] => []
  | (a, l, s) :: rest =>
    (-a, l + 1, s + 2) :: (-(s : ℝ) * a, l, s + 1) :: derivInvList rest

lemma hasDerivAt_evalInvList (L : List (ℝ × ℕ × ℕ)) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (evalInvList L m) (evalInvList (derivInvList L) m x) x := by
  induction L with
  | nil =>
    simpa [evalInvList, derivInvList] using hasDerivAt_const x (0 : ℝ)
  | cons hd tl ih =>
    rcases hd with ⟨a, l, s⟩
    have hxne : x ≠ 0 := ne_of_gt hx
    have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxne
    have hsub : HasDerivAt (fun y : ℝ => y⁻¹ - (m : ℝ)) (-(x ^ 2)⁻¹) x := hinv.sub_const _
    have hbdiff : DifferentiableAt ℝ (iteratedDeriv l beta0) (x⁻¹ - (m : ℝ)) :=
      differentiable_iteratedDeriv_smooth beta0_contDiff l _
    have hb : HasDerivAt (fun y : ℝ => iteratedDeriv l beta0 (y⁻¹ - (m : ℝ)))
        (iteratedDeriv (l + 1) beta0 (x⁻¹ - (m : ℝ)) * (-(x ^ 2)⁻¹)) x := by
      rw [iteratedDeriv_succ]
      exact hbdiff.hasDerivAt.comp x hsub
    have hpow : HasDerivAt (fun y : ℝ => (y⁻¹) ^ s)
        ((s : ℝ) * (x⁻¹) ^ (s - 1) * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_pow s (x⁻¹)).comp x hinv
    have hhead : HasDerivAt
        (fun y : ℝ => a * iteratedDeriv l beta0 (y⁻¹ - (m : ℝ)) * (y⁻¹) ^ s)
        ((-a) * iteratedDeriv (l + 1) beta0 (x⁻¹ - (m : ℝ)) * (x⁻¹) ^ (s + 2) +
          (-(s : ℝ) * a) * iteratedDeriv l beta0 (x⁻¹ - (m : ℝ)) * (x⁻¹) ^ (s + 1)) x := by
      refine ((hb.const_mul a).mul hpow).congr_deriv ?_
      cases s with
      | zero =>
        simp [inv_pow]
        ring
      | succ k =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [inv_pow]
        ring
    have hadd := hhead.add ih
    dsimp only [evalInvList, derivInvList]
    rw [← add_assoc]
    exact hadd

noncomputable def psiInvList : ℕ → List (ℝ × ℕ × ℕ)
  | 0 => [(1, 0, 0)]
  | j + 1 => derivInvList (psiInvList j)

lemma psiInvList_deg (j : ℕ) :
    ∀ t ∈ psiInvList j, t.2.2 ≤ 2 * j := by
  induction j with
  | zero =>
    intro t ht
    simp only [psiInvList, List.mem_singleton] at ht
    subst ht
    dsimp; omega
  | succ j ih =>
    have hstep : ∀ L : List (ℝ × ℕ × ℕ), (∀ t ∈ L, t.2.2 ≤ 2 * j) →
        ∀ t ∈ derivInvList L, t.2.2 ≤ 2 * (j + 1) := by
      intro L hL
      induction L with
      | nil => simp [derivInvList]
      | cons hd tl ihtl =>
        rcases hd with ⟨a, l, s⟩
        have hs : s ≤ 2 * j := hL (a, l, s) List.mem_cons_self
        intro t ht
        simp only [derivInvList, List.mem_cons] at ht
        rcases ht with rfl | rfl | hrest
        · dsimp; omega
        · dsimp; omega
        · exact ihtl (fun u hu => hL u (List.mem_cons_of_mem _ hu)) t hrest
    exact hstep (psiInvList j) ih

lemma psi_iteratedDeriv_eq_evalInvList (j m : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (psi m) x = evalInvList (psiInvList j) m x := by
  induction j generalizing x with
  | zero =>
    simp [iteratedDeriv_zero, psiInvList, evalInvList, psi, if_pos hx]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j (psi m) =ᶠ[nhds x] evalInvList (psiInvList j) m := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih hy
    rw [hev.deriv_eq, psiInvList, (hasDerivAt_evalInvList (psiInvList j) m hx).deriv]

noncomputable def boundInvList (L : List (ℝ × ℕ × ℕ)) : ℝ :=
  match L with
  | [] => 0
  | (a, l, s) :: rest =>
    |a| * (Classical.choose (beta0_iteratedDeriv_bound l)) * (2 : ℝ) ^ s + boundInvList rest

lemma boundInvList_nonneg (L : List (ℝ × ℕ × ℕ)) : 0 ≤ boundInvList L := by
  induction L with
  | nil => simp [boundInvList]
  | cons hd tl ih =>
    rcases hd with ⟨a, l, s⟩
    have hM := (Classical.choose_spec (beta0_iteratedDeriv_bound l)).1
    have hterm : 0 ≤ |a| * Classical.choose (beta0_iteratedDeriv_bound l) * (2 : ℝ) ^ s := by
      positivity
    simpa [boundInvList] using add_nonneg hterm ih

lemma abs_evalInvList_le (L : List (ℝ × ℕ × ℕ)) (d : ℕ) (hd : ∀ t ∈ L, t.2.2 ≤ d)
    {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hxpos : 0 < x) (hxinv : x⁻¹ ≤ 2 * (m : ℝ)) :
    |evalInvList L m x| ≤ boundInvList L * (m : ℝ) ^ d := by
  induction L with
  | nil =>
    simp [evalInvList, boundInvList]
  | cons h tl ih =>
    rcases h with ⟨a, l, s⟩
    have hs : s ≤ d := hd (a, l, s) List.mem_cons_self
    have htl : |evalInvList tl m x| ≤ boundInvList tl * (m : ℝ) ^ d :=
      ih (fun u hu => hd u (List.mem_cons_of_mem _ hu))
    have hM := Classical.choose_spec (beta0_iteratedDeriv_bound l)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow1 : (x⁻¹) ^ s ≤ (2 : ℝ) ^ s * (m : ℝ) ^ s := by
      calc (x⁻¹) ^ s ≤ (2 * (m : ℝ)) ^ s := pow_le_pow_left₀ (by positivity) hxinv s
        _ = (2 : ℝ) ^ s * (m : ℝ) ^ s := mul_pow 2 (m : ℝ) s
    have hpow2 : (m : ℝ) ^ s ≤ (m : ℝ) ^ d := pow_le_pow_right₀ hm1 hs
    have hterm : |a * iteratedDeriv l beta0 (x⁻¹ - (m : ℝ)) * (x⁻¹) ^ s| ≤
        (|a| * Classical.choose (beta0_iteratedDeriv_bound l) * (2 : ℝ) ^ s) * (m : ℝ) ^ d := by
      rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (le_of_lt hxpos)) s)]
      have h1 : |a| * |iteratedDeriv l beta0 (x⁻¹ - (m : ℝ))| ≤
          |a| * Classical.choose (beta0_iteratedDeriv_bound l) :=
        mul_le_mul_of_nonneg_left (hM.2 _) (abs_nonneg a)
      have h2 : (x⁻¹) ^ s ≤ (2 : ℝ) ^ s * (m : ℝ) ^ d :=
        le_trans hpow1 (mul_le_mul_of_nonneg_left hpow2 (by positivity))
      calc |a| * |iteratedDeriv l beta0 (x⁻¹ - (m : ℝ))| * (x⁻¹) ^ s
          ≤ (|a| * Classical.choose (beta0_iteratedDeriv_bound l)) *
              ((2 : ℝ) ^ s * (m : ℝ) ^ d) :=
            mul_le_mul h1 h2 (by positivity) (mul_nonneg (abs_nonneg a) hM.1)
        _ = (|a| * Classical.choose (beta0_iteratedDeriv_bound l) * (2 : ℝ) ^ s) *
              (m : ℝ) ^ d := by ring
    simp only [evalInvList, boundInvList, add_mul]
    exact le_trans (abs_add_le _ _) (add_le_add hterm htl)

lemma psi_iteratedFDeriv_bound (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (m : ℕ), 1 ≤ m → ∀ x : ℝ,
      ‖iteratedFDeriv ℝ j (psi m) x‖ ≤ B * (m : ℝ) ^ (2 * j) := by
  refine ⟨boundInvList (psiInvList j), boundInvList_nonneg _, fun m hm x => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  by_cases hx : x ∈ Set.Icc (1 / ((m : ℝ) + 3 / 4)) (1 / ((m : ℝ) + 1 / 4))
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpos : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hxinv : x⁻¹ ≤ 2 * (m : ℝ) := by
      have h1 : x⁻¹ ≤ (m : ℝ) + 3 / 4 := by
        rw [inv_le_comm₀ hpos (by linarith)]
        simpa [one_div] using hx.1
      linarith
    rw [psi_iteratedDeriv_eq_evalInvList j m hpos]
    exact abs_evalInvList_le (psiInvList j) (2 * j) (psiInvList_deg j) hm hpos hxinv
  · rw [psi_iteratedDeriv_zero_of_notMem j hx, abs_zero]
    exact mul_nonneg (boundInvList_nonneg _) (by positivity)

/-- Lower bound on the `r`-th derivative of `psi m` inside `(1 / (m + 1), 1 / m)` via MVT. -/
lemma psi_iteratedDeriv_lower (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ u ∈ Set.Ioo (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)),
      (m : ℝ) ^ (2 * r) ≤ |iteratedDeriv r (psi m) u| := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmp : (0 : ℝ) < (m : ℝ) := by linarith
  induction r with
  | zero =>
    refine ⟨1 / ((m : ℝ) + 1 / 2), ?_, ?_⟩
    · exact ⟨one_div_lt_one_div_of_lt (by linarith) (by linarith),
        one_div_lt_one_div_of_lt hmp (by linarith)⟩
    · rw [iteratedDeriv_zero, psi_peak m]; norm_num
  | succ r ih =>
    obtain ⟨u, hu, hbound⟩ := ih
    let a : ℝ := 1 / ((m : ℝ) + 1)
    let g : ℝ → ℝ := iteratedDeriv r (psi m)
    have hdiff : Differentiable ℝ g :=
      differentiable_iteratedDeriv_smooth (psi_contDiff m) r
    obtain ⟨w, hw, hslope⟩ := exists_deriv_eq_slope g hu.1 hdiff.continuous.continuousOn
      hdiff.differentiableOn
    refine ⟨w, ⟨hw.1, lt_trans hw.2 hu.2⟩, ?_⟩
    have hga : g a = 0 := psi_iteratedDeriv_left m r
    have hlen_pos : 0 < u - a := sub_pos.mpr hu.1
    have hlen_lt : u - a ≤ 1 / (m : ℝ) ^ 2 := by
      have h1 : u - a < 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by linarith [hu.2]
      have h2 : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
        field_simp
        ring
      have h3 : (m : ℝ) ^ 2 ≤ (m : ℝ) * ((m : ℝ) + 1) := by nlinarith
      have h4 : 1 / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 / (m : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by positivity) h3
      linarith
    rw [iteratedDeriv_succ]
    change (m : ℝ) ^ (2 * (r + 1)) ≤ |deriv g w|
    rw [hslope, hga, sub_zero, abs_div, abs_of_pos hlen_pos, le_div_iff₀ hlen_pos]
    calc (m : ℝ) ^ (2 * (r + 1)) * (u - a)
        ≤ (m : ℝ) ^ (2 * (r + 1)) * (1 / (m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hlen_lt (by positivity)
      _ = (m : ℝ) ^ (2 * r) := by
          rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
          field_simp
      _ ≤ |g u| := hbound

/-! ## Section 2. Termwise `C^∞` differentiation and joint smoothness of the additive 1-cocycle -/

/-- Termwise `C^p` smoothness of a series on an open ball with summable derivative bounds. -/
lemma contDiffOn_ball_tsum_of_bound {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (p : ℕ) {u₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (Φ : ℕ → E → G)
    (hsmooth : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (Φ m) (Metric.ball u₀ ρ))
    (hbound : ∀ q ≤ p, ∃ M : ℕ → ℝ, Summable M ∧
      ∀ (m : ℕ), ∀ u ∈ Metric.ball u₀ ρ, ‖iteratedFDeriv ℝ q (Φ m) u‖ ≤ M m) :
    ContDiffOn ℝ (p : ℕ∞) (fun u => ∑' m : ℕ, Φ m u) (Metric.ball u₀ ρ) := by
  induction p generalizing G with
  | zero =>
    obtain ⟨M, hM, hMb⟩ := hbound 0 (le_refl 0)
    refine contDiffOn_zero.mpr (continuousOn_tsum (fun m => (hsmooth m).continuousOn) hM ?_)
    intro m u hu
    simpa [norm_iteratedFDeriv_zero] using hMb m u hu
  | succ p ih =>
    change ContDiffOn ℝ ((p : WithTop ℕ∞) + 1) (fun u => ∑' m : ℕ, Φ m u) (Metric.ball u₀ ρ)
    rw [contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    obtain ⟨M₀, hM₀, hM₀b⟩ := hbound 0 (Nat.zero_le _)
    obtain ⟨M₁, hM₁, hM₁b⟩ := hbound 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hsum₀ : Summable (fun m => Φ m u₀) :=
      Summable.of_norm_bounded hM₀ fun m => by
        simpa [norm_iteratedFDeriv_zero] using hM₀b m u₀ (Metric.mem_ball_self hρ)
    have hhas : ∀ u ∈ Metric.ball u₀ ρ,
        HasFDerivAt (fun x => ∑' m : ℕ, Φ m x) (∑' m : ℕ, fderiv ℝ (Φ m) u) u := by
      intro u hu
      exact hasFDerivAt_tsum_of_isPreconnected hM₁ Metric.isOpen_ball
        (convex_ball u₀ ρ).isPreconnected
        (fun m x hx => ((hsmooth m).differentiableOn (by norm_num)).differentiableAt
          (Metric.isOpen_ball.mem_nhds hx) |>.hasFDerivAt)
        (fun m x hx => by simpa [norm_iteratedFDeriv_one] using hM₁b m x hx)
        (Metric.mem_ball_self hρ) hsum₀ hu
    refine ⟨fun u hu => (hhas u hu).differentiableAt.differentiableWithinAt, ?_⟩
    have hfderiv_smooth : ∀ m : ℕ,
        ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (Φ m)) (Metric.ball u₀ ρ) := by
      intro m
      refine ((hsmooth m).fderivWithin Metric.isOpen_ball.uniqueDiffOn
        (m := (⊤ : ℕ∞)) smoothTop_succ_le).congr (fun x hx => ?_)
      exact (fderivWithin_of_isOpen Metric.isOpen_ball hx).symm
    have hfderiv_bound : ∀ q ≤ p, ∃ M : ℕ → ℝ, Summable M ∧
        ∀ (m : ℕ), ∀ u ∈ Metric.ball u₀ ρ,
          ‖iteratedFDeriv ℝ q (fderiv ℝ (Φ m)) u‖ ≤ M m := by
      intro q hq
      obtain ⟨M, hM, hMb⟩ := hbound (q + 1) (Nat.succ_le_succ hq)
      refine ⟨M, hM, fun m u hu => ?_⟩
      rw [norm_iteratedFDeriv_fderiv]
      exact hMb m u hu
    refine ⟨by simp, ?_⟩
    exact (ih (fun m => fderiv ℝ (Φ m)) hfderiv_smooth hfderiv_bound).congr fun u hu =>
      (hhas u hu).fderiv

/-- Partial derivative in the second (`ℝ`) variable. -/
noncomputable def partialT {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : E × ℝ → G) (z : E × ℝ) : G :=
  deriv (fun s : ℝ => h (z.1, s)) z.2

lemma partialT_eq_fderiv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E × ℝ → G} {z : E × ℝ} (hd : DifferentiableAt ℝ h z) :
    partialT h z = fderiv ℝ h z (0, 1) := by
  have hcomp : HasDerivAt (fun s : ℝ => h (z.1, s)) (fderiv ℝ h z (0, 1)) z.2 := by
    simpa [Function.comp_def] using (hd.hasFDerivAt.comp z.2
      ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).hasDerivAt
  exact hcomp.deriv

lemma contDiff_partialT {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E × ℝ → G} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (partialT h) := by
  have heq : partialT h = fun z => fderiv ℝ h z (0, 1) :=
    funext fun z => partialT_eq_fderiv (hh.differentiable (by norm_num) z)
  rw [heq]
  exact (hh.fderiv_right (m := (⊤ : ℕ∞)) smoothTop_succ_le).clm_apply contDiff_const

/-- Partial Fréchet derivative in the first (`E`) variable. -/
noncomputable def partialU {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : E × ℝ → G) (z : E × ℝ) : E →L[ℝ] G :=
  fderiv ℝ (fun v : E => h (v, z.2)) z.1

lemma partialU_eq_fderiv {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E × ℝ → G} {z : E × ℝ} (hd : DifferentiableAt ℝ h z) :
    partialU h z = (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
  have hcomp : HasFDerivAt (fun v : E => h (v, z.2))
      ((fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ E ℝ)) z.1 :=
    hd.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  exact hcomp.fderiv

lemma contDiff_partialU {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E × ℝ → G} (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    ContDiff ℝ (⊤ : ℕ∞) (partialU h) := by
  have heq : partialU h = fun z => (fderiv ℝ h z).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    funext fun z => partialU_eq_fderiv (hh.differentiable (by norm_num) z)
  rw [heq]
  exact (ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip
    (ContinuousLinearMap.inl ℝ E ℝ) |>.contDiff.comp
    (hh.fderiv_right (m := (⊤ : ℕ∞)) smoothTop_succ_le)

/-- Schwarz symmetry: `partialT (partialU h) = partialU (partialT h)` for `C^∞` maps. -/
lemma partialT_partialU_comm {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E × ℝ → G} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (z : E × ℝ) :
    partialT (partialU h) z = partialU (partialT h) z := by
  have hf : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ h) := hh.fderiv_right (m := (⊤ : ℕ∞)) smoothTop_succ_le
  have hpu : partialU h = fun w => (fderiv ℝ h w).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
    funext fun w => partialU_eq_fderiv (hh.differentiable (by norm_num) w)
  have hpt : partialT h = fun w => fderiv ℝ h w (0, 1) :=
    funext fun w => partialT_eq_fderiv (hh.differentiable (by norm_num) w)
  have hsymm : IsSymmSndFDerivAt ℝ h z :=
    hh.contDiffAt.isSymmSndFDerivAt (by simpa using nat_le_smoothTop 2)
  ext w
  have hL : (partialT (partialU h) z) w = ((fderiv ℝ (fderiv ℝ h) z) (0, 1)) (w, 0) := by
    let L1 : (E × ℝ →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) G).flip (ContinuousLinearMap.inl ℝ E ℝ)
    have hd1 : HasFDerivAt (partialU h) (L1.comp (fderiv ℝ (fderiv ℝ h) z)) z := by
      rw [hpu]
      exact L1.hasFDerivAt.comp z (hf.differentiable (by norm_num) z).hasFDerivAt
    rw [partialT_eq_fderiv hd1.differentiableAt, hd1.fderiv]
    rfl
  have hR : (partialU (partialT h) z) w = ((fderiv ℝ (fderiv ℝ h) z) (w, 0)) (0, 1) := by
    let L2 : (E × ℝ →L[ℝ] G) →L[ℝ] G := ContinuousLinearMap.apply ℝ G (0, 1)
    have hd2 : HasFDerivAt (partialT h) (L2.comp (fderiv ℝ (fderiv ℝ h) z)) z := by
      rw [hpt]
      exact L2.hasFDerivAt.comp z (hf.differentiable (by norm_num) z).hasFDerivAt
    rw [partialU_eq_fderiv hd2.differentiableAt, hd2.fderiv]
    rfl
  rw [hL, hR]
  exact hsymm.eq (0, 1) (w, 0)

/-- Iterated `t`-derivative vanishing bound for all `u`-derivatives of a `t = 0`-flat smooth map. -/
lemma flat_partialU_bound {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b R : ℕ) {u₀ : E} {ρ : ℝ}
    {g : E × ℝ → G} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hflat : ∀ r : ℕ, ∀ u : E, (partialT^[r] g) (u, 0) = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Metric.closedBall u₀ ρ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ b (fun v => g (v, t)) u‖ ≤ M * t ^ R := by
  have hiter_smooth : ∀ {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
      {f : E × ℝ → H}, ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (partialT^[r] f) := by
    intro H _ _ f hf r
    induction r with
    | zero => exact hf
    | succ r ihr =>
      rw [Function.iterate_succ_apply']
      exact contDiff_partialT ihr
  induction b generalizing G with
  | zero =>
    let K : Set (E × ℝ) := Metric.closedBall u₀ ρ ×ˢ Set.Icc (0 : ℝ) 1
    have hKc : IsCompact K := (ProperSpace.isCompact_closedBall u₀ ρ).prod isCompact_Icc
    by_cases hKne : K.Nonempty
    · obtain ⟨z₀, _, hz₀⟩ := hKc.exists_isMaxOn hKne
        (hiter_smooth hg R).continuous.norm.continuousOn
      let M : ℝ := ‖(partialT^[R] g) z₀‖
      have hMnn : 0 ≤ M := norm_nonneg _
      have hstep : ∀ j ≤ R, ∀ u ∈ Metric.closedBall u₀ ρ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖(partialT^[R - j] g) (u, t)‖ ≤ M * t ^ j := by
        intro j
        induction j with
        | zero =>
          intro _ u hu t ht
          simpa using hz₀ ⟨hu, ht⟩
        | succ j ihj =>
          intro hj u hu t ht
          have hsub : R - j = (R - (j + 1)) + 1 := by omega
          let f : ℝ → G := fun s => (partialT^[R - (j + 1)] g) (u, s)
          have hf0 : f 0 = 0 := hflat (R - (j + 1)) u
          have hfdiff : ∀ s : ℝ, DifferentiableAt ℝ f s := fun s =>
            ((hiter_smooth hg (R - (j + 1))).differentiable (by norm_num) (u, s)).comp s
              ((differentiableAt_const u).prodMk differentiableAt_id)
          have hfbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖deriv f s‖ ≤ M * t ^ j := by
            intro s hs
            have hs1 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 ht.2⟩
            have hdeq : deriv f s = (partialT^[R - j] g) (u, s) := by
              rw [hsub, Function.iterate_succ_apply']
              rfl
            rw [hdeq]
            exact le_trans (ihj (by omega) u hu s hs1)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 j) hMnn)
          have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
            (fun s _ => hfdiff s) hfbound (convex_Icc 0 t)
            (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
          rw [hf0, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmvt
          calc ‖f t‖ ≤ M * t ^ j * t := hmvt
            _ = M * t ^ (j + 1) := by rw [pow_succ, mul_assoc]
      refine ⟨M, hMnn, fun u hu t ht => ?_⟩
      rw [norm_iteratedFDeriv_zero]
      simpa using hstep R (le_refl R) u hu t ht
    · exact ⟨0, le_refl 0, fun u hu t ht => (hKne ⟨(u, t), ⟨hu, ht⟩⟩).elim⟩
  | succ b ih =>
    have hcomm : ∀ r : ℕ, partialT^[r] (partialU g) = partialU (partialT^[r] g) := by
      intro r
      induction r with
      | zero => rfl
      | succ r ihr =>
        funext z
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihr,
          partialT_partialU_comm (hiter_smooth hg r) z]
    have hpu_flat : ∀ r : ℕ, ∀ u : E, (partialT^[r] (partialU g)) (u, 0) = 0 := by
      intro r u
      rw [hcomm r]
      change fderiv ℝ (fun v => (partialT^[r] g) (v, 0)) u = 0
      have hzero : (fun v => (partialT^[r] g) (v, 0)) = fun _ => (0 : G) :=
        funext (hflat r)
      rw [hzero]
      exact fderiv_const_apply (0 : G)
    obtain ⟨M, hMnn, hMb⟩ := ih (contDiff_partialU hg) hpu_flat
    refine ⟨M, hMnn, fun u hu t ht => ?_⟩
    have hfn : (fun v => partialU g (v, t)) = fderiv ℝ (fun v => g (v, t)) := rfl
    rw [← norm_iteratedFDeriv_fderiv, ← hfn]
    exact hMb u hu t ht

lemma partialT_iter_zero_of_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ}
    (hg : ∀ u : E, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, g (u, t) = 0) :
    ∀ r : ℕ, ∀ u : E, (partialT^[r] g) (u, 0) = 0 := by
  have hstrong : ∀ r : ℕ, ∀ u : E,
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, (partialT^[r] g) (u, t) = 0 := by
    intro r
    induction r with
    | zero => exact hg
    | succ r ihr =>
      intro u
      obtain ⟨ε, hε, h0⟩ := ihr u
      refine ⟨ε, hε, fun t ht => ?_⟩
      rw [Function.iterate_succ_apply']
      change deriv (fun s => (partialT^[r] g) (u, s)) t = 0
      have hev : (fun s => (partialT^[r] g) (u, s)) =ᶠ[nhds t] (0 : ℝ → ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact h0 s hs
      rw [hev.deriv_eq]
      simp
  intro r u
  obtain ⟨ε, hε, h0⟩ := hstrong r u
  exact h0 0 ⟨by linarith, hε⟩

/-- Smooth cutoff on `Fin k → ℝ` equal to `1` on `closedBall u₀ ρ` and supported in
`ball u₀ (2 * ρ)`. -/
lemma exists_euclidean_cutoff {k : ℕ} (u₀ : Fin k → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ χ : (Fin k → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ u ∈ Metric.ball u₀ ρ, χ u = 1) ∧
      HasCompactSupport χ ∧
      (∀ u, χ u ≠ 0 → u ∈ Metric.ball u₀ (2 * ρ)) := by
  let e := (EuclideanSpace.equiv (Fin k) ℝ).symm
  let bump : ContDiffBump (e u₀) :=
    { rIn := ρ
      rOut := 2 * ρ
      rIn_pos := hρ
      rIn_lt_rOut := by linarith }
  let L : (Fin k → ℝ) → ℝ := fun u =>
    ∏ i : Fin k, unitCutoff ((u i - u₀ i) / (2 * ρ))
  have _ := bump
  have _ := e
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · have hprod : ∀ s : Finset (Fin k),
        ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin k → ℝ =>
          ∏ i ∈ s, unitCutoff ((u i - u₀ i) / (2 * ρ))) := by
      intro s
      refine Finset.induction_on s (by simpa using contDiff_const) ?_
      intro i s hi ihs
      have hfac : ContDiff ℝ (⊤ : ℕ∞)
          (fun u : Fin k → ℝ => unitCutoff ((u i - u₀ i) / (2 * ρ))) :=
        unitCutoff_contDiff.comp (((contDiff_apply ℝ ℝ i).sub contDiff_const).div_const (2 * ρ))
      simpa [Finset.prod_insert hi] using hfac.mul ihs
    exact hprod Finset.univ
  · intro u hu
    refine Finset.prod_eq_one fun i _ => unitCutoff_one_of_abs_le ?_
    have hu' : ‖u - u₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hi : |u i - u₀ i| < ρ :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - u₀) i) hu'
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * ρ), div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · refine HasCompactSupport.of_support_subset_isCompact
      (ProperSpace.isCompact_closedBall u₀ (2 * ρ)) ?_
    intro u hu
    rw [Function.mem_support] at hu
    have h2ρnn : 0 ≤ 2 * ρ := by linarith
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg h2ρnn]
    intro i
    have hfac : unitCutoff ((u i - u₀ i) / (2 * ρ)) ≠ 0 := fun h0 =>
      hu (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hlt : |(u i - u₀ i) / (2 * ρ)| < 1 := by
      by_contra hge
      exact hfac (unitCutoff_zero_of_le_abs (le_of_not_gt hge))
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * ρ), div_lt_one (by linarith)] at hlt
    simpa [Real.norm_eq_abs] using le_of_lt hlt
  · intro u hu
    rw [Metric.mem_ball, dist_eq_norm]
    have h2ρp : 0 < 2 * ρ := by linarith
    refine (pi_norm_lt_iff h2ρp).mpr fun i => ?_
    have hfac : unitCutoff ((u i - u₀ i) / (2 * ρ)) ≠ 0 := fun h0 =>
      hu (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hlt : |(u i - u₀ i) / (2 * ρ)| < 1 := by
      by_contra hge
      exact hfac (unitCutoff_zero_of_le_abs (le_of_not_gt hge))
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * ρ), div_lt_one (by linarith)] at hlt
    simpa [Real.norm_eq_abs] using hlt

/-- Uniform bound on `‖iteratedFDeriv ℝ a (psi m ∘ f) u‖ ≤ A * m ^ (2 * a)` on a compact ball. -/
lemma psi_comp_iteratedFDeriv_bound {k : ℕ} {f : (Fin k → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (u₀ : Fin k → ℝ) (ρ : ℝ) (a : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (m : ℕ), 1 ≤ m → ∀ u ∈ Metric.closedBall u₀ ρ,
      ‖iteratedFDeriv ℝ a (psi m ∘ f) u‖ ≤ A * (m : ℝ) ^ (2 * a) := by
  have hK : IsCompact (Metric.closedBall u₀ ρ) := ProperSpace.isCompact_closedBall u₀ ρ
  by_cases hne : (Metric.closedBall u₀ ρ).Nonempty
  · have hfbound : ∃ D : ℝ, 1 ≤ D ∧ ∀ i ≤ a, ∀ u ∈ Metric.closedBall u₀ ρ,
        ‖iteratedFDeriv ℝ i f u‖ ≤ D := by
      have hex : ∀ i : ℕ, ∃ d : ℝ, 0 ≤ d ∧ ∀ u ∈ Metric.closedBall u₀ ρ,
          ‖iteratedFDeriv ℝ i f u‖ ≤ d := fun i => by
        have hci : Continuous (fun y : Fin k → ℝ => ‖iteratedFDeriv ℝ i f y‖) :=
          continuous_norm.comp (hf.continuous_iteratedFDeriv (hm := nat_le_smoothTop i))
        obtain ⟨x, _, hx⟩ := hK.exists_isMaxOn hne hci.continuousOn
        exact ⟨‖iteratedFDeriv ℝ i f x‖, norm_nonneg _, fun u hu => hx hu⟩
      choose d hd hdle using hex
      refine ⟨1 + ∑ i ∈ Finset.range (a + 1), d i, ?_, fun i hi u hu => ?_⟩
      · linarith [Finset.sum_nonneg (s := Finset.range (a + 1)) (fun i _ => hd i)]
      · have h1 : d i ≤ ∑ j ∈ Finset.range (a + 1), d j :=
          Finset.single_le_sum (fun j _ => hd j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
        linarith [hdle i u hu]
    obtain ⟨D, hD1, hDb⟩ := hfbound
    choose B hBnn hBb using psi_iteratedFDeriv_bound
    have hBsum : ∃ Bmax : ℝ, 0 ≤ Bmax ∧ ∀ i ≤ a, B i ≤ Bmax := by
      refine ⟨∑ i ∈ Finset.range (a + 1), B i,
        Finset.sum_nonneg (fun i _ => hBnn i), fun i hi =>
          Finset.single_le_sum (fun j _ => hBnn j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩
    obtain ⟨Bmax, hBmax, hBle⟩ := hBsum
    refine ⟨(a.factorial : ℝ) * Bmax * D ^ a,
      by positivity, fun m hm u hu => ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hcomp := norm_iteratedFDeriv_comp_le (psi_contDiff m) hf (nat_le_smoothTop a) u
      (C := Bmax * (m : ℝ) ^ (2 * a)) (D := D)
      (fun i hi => le_trans (hBb i m hm (f u))
        (mul_le_mul (hBle i hi) (pow_le_pow_right₀ hm1 (show 2 * i ≤ 2 * a by omega))
          (by positivity) hBmax))
      (fun i hi1 hi => le_trans (hDb i hi u hu) (le_self_pow₀ hD1 (by omega)))
    calc ‖iteratedFDeriv ℝ a (psi m ∘ f) u‖
        ≤ (a.factorial : ℝ) * (Bmax * (m : ℝ) ^ (2 * a)) * D ^ a := hcomp
      _ = ((a.factorial : ℝ) * Bmax * D ^ a) * (m : ℝ) ^ (2 * a) := by ring
  · exact ⟨0, le_refl 0, fun _ _ u hu => (hne ⟨u, hu⟩).elim⟩

/-! ## Section 2b. Operations on `SmoothPath n` and the smooth additive 1-cocycle -/

def InZeroGerm {n : ℕ} (h : ℝ → Fin n → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, h t = 0

def pathZero (n : ℕ) : SmoothPath n :=
  ⟨0, contDiff_const⟩

def pathAdd {n : ℕ} (c₁ c₂ : SmoothPath n) : SmoothPath n :=
  ⟨c₁.1 + c₂.1, c₁.2.add c₂.2⟩

def pathSub {n : ℕ} (c₁ c₂ : SmoothPath n) : SmoothPath n :=
  ⟨c₁.1 - c₂.1, c₁.2.sub c₂.2⟩

def pathNeg {n : ℕ} (c : SmoothPath n) : SmoothPath n :=
  ⟨-c.1, c.2.neg⟩

lemma inZeroGerm_eval_zero {n : ℕ} {h : ℝ → Fin n → ℝ} (hh : InZeroGerm h) : h 0 = 0 := by
  obtain ⟨ε, hε, h0⟩ := hh
  exact h0 0 ⟨by linarith, hε⟩

lemma inZeroGerm_zero (n : ℕ) : InZeroGerm (pathZero n).1 :=
  ⟨1, zero_lt_one, fun _ _ => rfl⟩

lemma inZeroGerm_neg {n : ℕ} {h : SmoothPath n} (hh : InZeroGerm h.1) :
    InZeroGerm (pathNeg h).1 := by
  obtain ⟨ε, hε, h0⟩ := hh
  exact ⟨ε, hε, fun t ht => by simp [pathNeg, h0 t ht]⟩

lemma inZeroGerm_add {n : ℕ} {h₁ h₂ : SmoothPath n}
    (hh₁ : InZeroGerm h₁.1) (hh₂ : InZeroGerm h₂.1) :
    InZeroGerm (pathAdd h₁ h₂).1 := by
  obtain ⟨ε₁, hε₁, h0₁⟩ := hh₁
  obtain ⟨ε₂, hε₂, h0₂⟩ := hh₂
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ?_⟩
  have ht₁ : t ∈ Set.Ioo (-ε₁) ε₁ :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  have ht₂ : t ∈ Set.Ioo (-ε₂) ε₂ :=
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1, lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  simp [pathAdd, h0₁ t ht₁, h0₂ t ht₂]

lemma inZeroGerm_sub {n : ℕ} {h₁ h₂ : SmoothPath n}
    (hh₁ : InZeroGerm h₁.1) (hh₂ : InZeroGerm h₂.1) :
    InZeroGerm (pathSub h₁ h₂).1 := by
  have heq : pathSub h₁ h₂ = pathAdd h₁ (pathNeg h₂) :=
    Subtype.ext (sub_eq_add_neg h₁.1 h₂.1)
  rw [heq]
  exact inZeroGerm_add hh₁ (inZeroGerm_neg hh₂)

lemma pathGermSetoid_iff {n : ℕ} (c₁ c₂ : SmoothPath n) :
    (pathGermSetoid n).r c₁ c₂ ↔ InZeroGerm (pathSub c₂ c₁).1 := by
  constructor <;> rintro ⟨ε, hε, h⟩ <;> refine ⟨ε, hε, fun t ht => ?_⟩
  · exact sub_eq_zero.mpr (h t ht).symm
  · exact (sub_eq_zero.mp (h t ht)).symm

lemma isPlot_pathSub {k n : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {F G : U → SmoothPath n}
    (hF : DiffeologicalSpace.IsPlot U hU F) (hG : DiffeologicalSpace.IsPlot U hU G) :
    DiffeologicalSpace.IsPlot U hU (fun u => pathSub (F u) (G u)) := by
  refine (hF.sub hG).congr fun z hz => ?_
  simp [uncurryPath, dif_pos hz.1, pathSub]

lemma isPlot_pathAdd {k n : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {F G : U → SmoothPath n}
    (hF : DiffeologicalSpace.IsPlot U hU F) (hG : DiffeologicalSpace.IsPlot U hU G) :
    DiffeologicalSpace.IsPlot U hU (fun u => pathAdd (F u) (G u)) := by
  refine (hF.add hG).congr fun z hz => ?_
  simp [uncurryPath, dif_pos hz.1, pathAdd]

/-- Individual summand of the additive 1-cocycle `cocycle`. -/
noncomputable def cocycleTerm {n : ℕ} (hn : 0 < n) (m : ℕ) (c h : SmoothPath n) : ℝ :=
  if m = 0 then 0 else psi m (c.1 0 ⟨0, hn⟩) * (m : ℝ) ^ 3 * h.1 (1 / (m : ℝ)) ⟨0, hn⟩

/-- The additive 1-cocycle `ω(c, h) = ∑_{m ≥ 1} psi_m(c_0(0)) * m^3 * h_0(1 / m)`. -/
noncomputable def cocycle {n : ℕ} (hn : 0 < n) (c h : SmoothPath n) : ℝ :=
  ∑' m : ℕ, cocycleTerm hn m c h

lemma cocycleTerm_summable {n : ℕ} (hn : 0 < n) (c h : SmoothPath n) :
    Summable (fun m => cocycleTerm hn m c h) := by
  by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ psi m (c.1 0 ⟨0, hn⟩) ≠ 0
  · obtain ⟨m₀, hm₀, hne⟩ := hex
    refine summable_of_ne_finset_zero (s := {m₀}) fun m hm => ?_
    have hmm₀ : m ≠ m₀ := Finset.notMem_singleton.mp hm
    by_cases hm0 : m = 0
    · simp [cocycleTerm, hm0]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      simp [cocycleTerm, hm0, psi_disjoint hm₀ hm1 hmm₀.symm hne]
  · refine summable_of_ne_finset_zero (s := ∅) fun m _ => ?_
    by_cases hm0 : m = 0
    · simp [cocycleTerm, hm0]
    · have h0 : psi m (c.1 0 ⟨0, hn⟩) = 0 := by
        by_contra hne
        exact hex ⟨m, Nat.one_le_iff_ne_zero.mpr hm0, hne⟩
      simp [cocycleTerm, hm0, h0]

lemma cocycle_zero {n : ℕ} (hn : 0 < n) (c : SmoothPath n) :
    cocycle hn c (pathZero n) = 0 := by
  simp [cocycle, cocycleTerm, pathZero]

lemma cocycle_shift_base {n : ℕ} (hn : 0 < n) (c h₁ h₂ : SmoothPath n)
    (hh₁ : InZeroGerm h₁.1) :
    cocycle hn (pathAdd c h₁) h₂ = cocycle hn c h₂ := by
  have h0 : h₁.1 0 = 0 := inZeroGerm_eval_zero hh₁
  have hadd : (pathAdd c h₁).1 0 ⟨0, hn⟩ = c.1 0 ⟨0, hn⟩ := by
    simp [pathAdd, h0]
  simp only [cocycle, cocycleTerm, hadd]

lemma cocycle_add_right {n : ℕ} (hn : 0 < n) (c h₁ h₂ : SmoothPath n) :
    cocycle hn c (pathAdd h₁ h₂) = cocycle hn c h₁ + cocycle hn c h₂ := by
  have hterm : ∀ m : ℕ,
      cocycleTerm hn m c (pathAdd h₁ h₂) = cocycleTerm hn m c h₁ + cocycleTerm hn m c h₂ := by
    intro m
    by_cases hm : m = 0
    · simp [cocycleTerm, hm]
    · simp [cocycleTerm, hm, pathAdd, mul_add]
  simp_rw [cocycle, hterm]
  exact (cocycleTerm_summable hn c h₁).tsum_add (cocycleTerm_summable hn c h₂)

/-- Exact additive 1-cocycle identity: `ω(c, h₁ + h₂) = ω(c + h₁, h₂) + ω(c, h₁)` for `h₁ ∈ N`. -/
lemma cocycle_cocycle {n : ℕ} (hn : 0 < n) (c h₁ h₂ : SmoothPath n) (hh₁ : InZeroGerm h₁.1) :
    cocycle hn c (pathAdd h₁ h₂) = cocycle hn (pathAdd c h₁) h₂ + cocycle hn c h₁ := by
  rw [cocycle_add_right, cocycle_shift_base hn c h₁ h₂ hh₁, add_comm]

lemma cocycle_neg_right {n : ℕ} (hn : 0 < n) (c h : SmoothPath n) :
    cocycle hn c (pathNeg h) = - cocycle hn c h := by
  have hsum : cocycle hn c (pathAdd h (pathNeg h)) = 0 := by
    have heq : pathAdd h (pathNeg h) = pathZero n := Subtype.ext (add_neg_cancel h.1)
    rw [heq, cocycle_zero]
  rw [cocycle_add_right] at hsum
  linarith

lemma cocycle_symm {n : ℕ} (hn : 0 < n) (c₁ c₂ : SmoothPath n)
    (h : InZeroGerm (pathSub c₂ c₁).1) :
    cocycle hn c₂ (pathSub c₁ c₂) = - cocycle hn c₁ (pathSub c₂ c₁) := by
  have hc₂ : c₂ = pathAdd c₁ (pathSub c₂ c₁) := Subtype.ext (by simp [pathAdd, pathSub])
  have hneg : pathSub c₁ c₂ = pathNeg (pathSub c₂ c₁) := Subtype.ext (by simp [pathSub, pathNeg])
  rw [hneg]; conv_lhs => arg 2; rw [hc₂]
  rw [cocycle_shift_base hn c₁ (pathSub c₂ c₁) _ h, cocycle_neg_right]

lemma cocycle_trans {n : ℕ} (hn : 0 < n) (c₁ c₂ c₃ : SmoothPath n)
    (h₁₂ : InZeroGerm (pathSub c₂ c₁).1) :
    cocycle hn c₁ (pathSub c₃ c₁) =
      cocycle hn c₂ (pathSub c₃ c₂) + cocycle hn c₁ (pathSub c₂ c₁) := by
  have hsplit : pathSub c₃ c₁ = pathAdd (pathSub c₂ c₁) (pathSub c₃ c₂) :=
    Subtype.ext (by ext t i; simp [pathSub, pathAdd])
  have hc₂ : pathAdd c₁ (pathSub c₂ c₁) = c₂ := Subtype.ext (by simp [pathAdd, pathSub])
  rw [hsplit, cocycle_cocycle hn c₁ _ _ h₁₂, hc₂]

lemma cocycle_on_Icc {n : ℕ} (hn : 0 < n) {m : ℕ} (hm : 1 ≤ m) (c h : SmoothPath n)
    (hc : c.1 0 ⟨0, hn⟩ ∈ Set.Icc (1 / ((m : ℝ) + 1)) (1 / (m : ℝ))) :
    cocycle hn c h = psi m (c.1 0 ⟨0, hn⟩) * (m : ℝ) ^ 3 * h.1 (1 / (m : ℝ)) ⟨0, hn⟩ := by
  rw [cocycle, tsum_eq_single m]
  · have hm0 : m ≠ 0 := by omega
    simp [cocycleTerm, hm0]
  · intro m' hm'
    by_cases hm'0 : m' = 0
    · simp [cocycleTerm, hm'0]
    · have hm'1 : 1 ≤ m' := Nat.one_le_iff_ne_zero.mpr hm'0
      simp [cocycleTerm, hm'0, psi_zero_outside_Icc hm hm'1 hm'.symm hc]

/-- Joint diffeological smoothness of `u ↦ cocycle hn (F u) (G u)` for plots `F` into `C^∞(ℝ, ℝ^n)`
and `G` into the zero-germ subspace `N`. -/
lemma isPlot_cocycle {k n : ℕ} (hn : 0 < n) {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {F G : U → SmoothPath n}
    (hF : DiffeologicalSpace.IsPlot U hU F)
    (hG : DiffeologicalSpace.IsPlot U hU G)
    (hGgerm : ∀ u : U, InZeroGerm (G u).1) :
    DiffeologicalSpace.IsPlot U hU (fun u : U => cocycle hn (F u) (G u)) := by
  change ContDiffOn ℝ (⊤ : ℕ∞) (extendZero U (fun u : U => cocycle hn (F u) (G u))) U
  refine contDiffOn_of_locally_contDiffOn fun u₀ hu₀ => ?_
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let ρ : ℝ := δ / 4
  have hρ : 0 < ρ := by positivity
  have h2ρlt : 2 * ρ < δ := by dsimp [ρ]; linarith
  have hρlt : ρ < δ := by dsimp [ρ]; linarith
  have h2ρU : Metric.ball u₀ (2 * ρ) ⊆ U :=
    Set.Subset.trans (Metric.ball_subset_ball (by linarith [h2ρlt, hρlt])) hδU
  have hρU : Metric.ball u₀ ρ ⊆ U :=
    Set.Subset.trans (Metric.ball_subset_ball (by linarith [h2ρlt, hρlt])) hδU
  obtain ⟨χ, hχ, hχ1, hχcs, hχsupp⟩ := exists_euclidean_cutoff u₀ hρ
  -- Globally smooth cut-off versions of `u ↦ (F u).1 0 0` and `(u, t) ↦ (G u).1 t 0`
  let f : (Fin k → ℝ) → ℝ := fun u => χ u * uncurryPath U F (u, 0) ⟨0, hn⟩
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u ∈ U
    · have hF0 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun v : Fin k → ℝ => uncurryPath U F (v, 0) ⟨0, hn⟩) U :=
by
        simpa [Function.comp_def] using
          (contDiff_apply ℝ ℝ (⟨0, hn⟩ : Fin n)).comp_contDiffOn
            (hF.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contDiffOn
              fun v hv => ⟨hv, trivial⟩)
      exact hχ.contDiffAt.mul (hF0.contDiffAt (hU.mem_nhds hu))
    · have hnot : u ∉ tsupport χ := by
        intro hmem
        have hsub : tsupport χ ⊆ Metric.closedBall u₀ (2 * ρ) :=
          closure_minimal (fun v hv => Metric.ball_subset_closedBall (hχsupp v hv))
            Metric.isClosed_closedBall
        exact hu (hδU (lt_of_le_of_lt (hsub hmem) h2ρlt))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with v hv
      have hχv : χ v = 0 := image_eq_zero_of_notMem_tsupport hv
      simp [f, hχv]
  let g : (Fin k → ℝ) × ℝ → ℝ := fun z => χ z.1 * uncurryPath U G z ⟨0, hn⟩
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z.1 ∈ U
    · have hG0 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w : (Fin k → ℝ) × ℝ => uncurryPath U G w ⟨0, hn⟩) (U ×ˢ Set.univ) :=
by
        simpa [Function.comp_def] using
          (contDiff_apply ℝ ℝ (⟨0, hn⟩ : Fin n)).comp_contDiffOn hG
      exact (hχ.comp contDiff_fst).contDiffAt.mul
        (hG0.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hz, trivial⟩))
    · have hnot : z.1 ∉ tsupport χ := by
        intro hmem
        have hsub : tsupport χ ⊆ Metric.closedBall u₀ (2 * ρ) :=
          closure_minimal (fun v hv => Metric.ball_subset_closedBall (hχsupp v hv))
            Metric.isClosed_closedBall
        exact hz (hδU (lt_of_le_of_lt (hsub hmem) h2ρlt))
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hopen : IsOpen ((tsupport χ)ᶜ ×ˢ (Set.univ : Set ℝ)) :=
        (isClosed_tsupport χ).isOpen_compl.prod isOpen_univ
      filter_upwards [hopen.mem_nhds ⟨hnot, trivial⟩] with w hw
      have hχw : χ w.1 = 0 := image_eq_zero_of_notMem_tsupport hw.1
      simp [g, hχw]
  have _ := hχcs
  have _ := h2ρU
  have hggerm : ∀ u : Fin k → ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, g (u, t) = 0 := by
    intro u
    by_cases hu : u ∈ U
    · obtain ⟨ε, hε, h0⟩ := hGgerm ⟨u, hu⟩
      refine ⟨ε, hε, fun t ht => ?_⟩
      have hval : uncurryPath U G (u, t) = (G ⟨u, hu⟩).1 t := dif_pos hu
      simp [g, hval, h0 t ht]
    · exact ⟨1, zero_lt_one, fun t _ => by simp [g, uncurryPath, dif_neg hu]⟩
  let Φ : ℕ → (Fin k → ℝ) → ℝ := fun m u =>
    if m = 0 then 0 else (psi m (f u)) * ((m : ℝ) ^ 3 * g (u, 1 / (m : ℝ)))
  have hΦ_smooth : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (Φ m) := by
    intro m
    by_cases hm : m = 0
    · simpa [Φ, hm] using contDiff_const
    · have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u => psi m (f u)) := (psi_contDiff m).comp hf
      have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun u => (m : ℝ) ^ 3 * g (u, 1 / (m : ℝ))) :=
        contDiff_const.mul (hg.comp (contDiff_id.prodMk contDiff_const))
      simpa [Φ, hm] using h1.mul h2
  have htsum_cp : ∀ p : ℕ,
      ContDiffOn ℝ (p : ℕ∞) (fun u => ∑' m : ℕ, Φ m u) (Metric.ball u₀ ρ) := by
    intro p
    refine contDiffOn_ball_tsum_of_bound p hρ Φ (fun m => (hΦ_smooth m).contDiffOn) ?_
    intro q hq
    let R : ℕ := 2 * p + 5
    choose A hAnn hAb using fun a => psi_comp_iteratedFDeriv_bound hf u₀ ρ a
    choose Mg hMgnn hMgb using fun b =>
      flat_partialU_bound b R (u₀ := u₀) (ρ := ρ) hg (partialT_iter_zero_of_germ hggerm)
    let Cq : ℝ := ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * A i * Mg (q - i)
    have hCqnn : 0 ≤ Cq := Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hAnn i)) (hMgnn (q - i))
    let Mseq : ℕ → ℝ := fun m => Cq * (1 / (m : ℝ) ^ 2)
    have hMsum : Summable Mseq :=
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))).mul_left Cq
    refine ⟨Mseq, hMsum, fun m u hu => ?_⟩
    by_cases hm0 : m = 0
    · have hzero : Φ m = fun _ => (0 : ℝ) := by ext v; simp [Φ, hm0]
      rw [hzero]
      by_cases hq0 : q = 0
      · subst hq0; simp [Mseq, hm0]
      · rw [iteratedFDeriv_const_of_ne hq0, Pi.zero_apply, norm_zero]; simp [Mseq, hm0]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
      have hucl : u ∈ Metric.closedBall u₀ ρ := Metric.ball_subset_closedBall hu
      have htmem : (1 / (m : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ hm1r (le_of_lt hmpos)⟩
      have hΦeq : Φ m = fun v => (psi m ∘ f) v * ((m : ℝ) ^ 3 * g (v, 1 / (m : ℝ))) := by
        ext v; simp [Φ, hm0]
      rw [hΦeq]
      have hfac2 : ContDiff ℝ (⊤ : ℕ∞) (fun v => (m : ℝ) ^ 3 * g (v, 1 / (m : ℝ))) :=
        contDiff_const.mul (hg.comp (contDiff_id.prodMk contDiff_const))
      have hleib := norm_iteratedFDeriv_mul_le ((psi_contDiff m).comp hf) hfac2 u
        (nat_le_smoothTop q)
      refine le_trans hleib ?_
      calc ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (psi m ∘ f) u‖ *
            ‖iteratedFDeriv ℝ (q - i) (fun v => (m : ℝ) ^ 3 * g (v, 1 / (m : ℝ))) u‖
          ≤ ∑ i ∈ Finset.range (q + 1),
              ((q.choose i : ℝ) * A i * Mg (q - i)) * (1 / (m : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have h1 := hAb i m hm1 u hucl
            have hgsub : ContDiff ℝ (⊤ : ℕ∞) (fun v => g (v, 1 / (m : ℝ))) :=
              hg.comp (contDiff_id.prodMk contDiff_const)
            have hsmul : ‖iteratedFDeriv ℝ (q - i)
                ((m : ℝ) ^ 3 • fun v => g (v, 1 / (m : ℝ))) u‖ =
                (m : ℝ) ^ 3 * ‖iteratedFDeriv ℝ (q - i) (fun v => g (v, 1 / (m : ℝ))) u‖ := by
              rw [iteratedFDeriv_const_smul_apply
                (hgsub.contDiffAt.of_le (nat_le_smoothTop (q - i))),
                norm_smul, Real.norm_of_nonneg (by positivity)]
            have h2 : ‖iteratedFDeriv ℝ (q - i)
                (fun v => (m : ℝ) ^ 3 * g (v, 1 / (m : ℝ))) u‖ ≤
                (m : ℝ) ^ 3 * (Mg (q - i) * (1 / (m : ℝ)) ^ R) := by
              change ‖iteratedFDeriv ℝ (q - i)
                ((m : ℝ) ^ 3 • fun v => g (v, 1 / (m : ℝ))) u‖ ≤ _
              rw [hsmul]
              exact mul_le_mul_of_nonneg_left (hMgb (q - i) u hucl _ htmem) (by positivity)
            have hpow : (m : ℝ) ^ (2 * i) * (m : ℝ) ^ 3 * (1 / (m : ℝ)) ^ R ≤
                1 / (m : ℝ) ^ 2 := by
              have hle_exp : 2 * i + 3 + 2 ≤ R := by omega
              have hpow_le : (m : ℝ) ^ (2 * i + 3 + 2) ≤ (m : ℝ) ^ R :=
                pow_le_pow_right₀ hm1r hle_exp
              rw [one_div_pow, mul_one_div,
                div_le_div_iff₀ (pow_pos hmpos R) (pow_pos hmpos 2)]
              simpa [pow_add, mul_assoc] using hpow_le
            have hprod : ‖iteratedFDeriv ℝ i (psi m ∘ f) u‖ *
                ‖iteratedFDeriv ℝ (q - i) (fun v => (m : ℝ) ^ 3 * g (v, 1 / (m : ℝ))) u‖ ≤
                (A i * Mg (q - i)) * (1 / (m : ℝ) ^ 2) := by
              calc ‖iteratedFDeriv ℝ i (psi m ∘ f) u‖ *
                    ‖iteratedFDeriv ℝ (q - i)
                      (fun v => (m : ℝ) ^ 3 * g (v, 1 / (m : ℝ))) u‖
                  ≤ (A i * (m : ℝ) ^ (2 * i)) *
                      ((m : ℝ) ^ 3 * (Mg (q - i) * (1 / (m : ℝ)) ^ R)) :=
                    mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (hAnn i) (by positivity))
                _ = (A i * Mg (q - i)) *
                      ((m : ℝ) ^ (2 * i) * (m : ℝ) ^ 3 * (1 / (m : ℝ)) ^ R) := by ring
                _ ≤ (A i * Mg (q - i)) * (1 / (m : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left hpow (mul_nonneg (hAnn i) (hMgnn (q - i)))
            have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (q.choose i))
            simpa [mul_assoc] using hmul
        _ = Mseq m := by
            simp only [Mseq, Cq, Finset.sum_mul]
  have htsum_inf : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ∑' m : ℕ, Φ m u) (Metric.ball u₀ ρ) :=
    contDiffOn_infty.mpr htsum_cp
  refine ⟨Metric.ball u₀ ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ, ?_⟩
  refine (htsum_inf.mono Set.inter_subset_right).congr fun u hu => ?_
  have huU : u ∈ U := hu.1
  have huB : u ∈ Metric.ball u₀ ρ := hu.2
  have hext : extendZero U (fun v : U => cocycle hn (F v) (G v)) u =
      cocycle hn (F ⟨u, huU⟩) (G ⟨u, huU⟩) := dif_pos huU
  rw [hext, cocycle]
  congr 1
  ext m
  by_cases hm : m = 0
  · simp [cocycleTerm, Φ, hm]
  · have hfu : f u = (F ⟨u, huU⟩).1 0 ⟨0, hn⟩ := by
      simp [f, hχ1 u huB, uncurryPath, dif_pos huU]
    have hgu : g (u, 1 / (m : ℝ)) = (G ⟨u, huU⟩).1 (1 / (m : ℝ)) ⟨0, hn⟩ := by
      simp [g, hχ1 u huB, uncurryPath, dif_pos huU]
    simp only [cocycleTerm, Φ, if_neg hm, hfu, hgu, mul_assoc]

/-! ## Section 3. The non-trivial rank-1 diffeological vector bundle on `PathGermSpace n` -/

def bundleSetoid {n : ℕ} (hn : 0 < n) : Setoid (SmoothPath n × ℝ) where
  r p₁ p₂ :=
    InZeroGerm (pathSub p₂.1 p₁.1).1 ∧
      p₂.2 = Real.exp (cocycle hn p₁.1 (pathSub p₂.1 p₁.1)) * p₁.2
  iseqv :=
    { refl := fun p => by
        have hsub : pathSub p.1 p.1 = pathZero n := Subtype.ext (sub_self p.1.1)
        refine ⟨hsub ▸ inZeroGerm_zero n, ?_⟩
        rw [hsub, cocycle_zero, Real.exp_zero, one_mul]
      symm := fun {p₁ p₂} ⟨hg, ha⟩ => by
        have hg' : InZeroGerm (pathSub p₁.1 p₂.1).1 := by
          have heq : pathSub p₁.1 p₂.1 = pathNeg (pathSub p₂.1 p₁.1) :=
            Subtype.ext (neg_sub p₂.1.1 p₁.1.1).symm
          exact heq ▸ inZeroGerm_neg hg
        refine ⟨hg', ?_⟩
        rw [cocycle_symm hn p₁.1 p₂.1 hg, ha, ← mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_mul]
      trans := fun {p₁ p₂ p₃} ⟨hg₁₂, ha₁₂⟩ ⟨hg₂₃, ha₂₃⟩ => by
        have hsplit : pathSub p₃.1 p₁.1 = pathAdd (pathSub p₂.1 p₁.1) (pathSub p₃.1 p₂.1) :=
          Subtype.ext (by ext t i; simp [pathSub, pathAdd])
        refine ⟨hsplit ▸ inZeroGerm_add hg₁₂ hg₂₃, ?_⟩
        rw [cocycle_trans hn p₁.1 p₂.1 p₃.1 hg₁₂, Real.exp_add, mul_assoc, ← ha₁₂, ha₂₃] }

abbrev BundleE {n : ℕ} (hn : 0 < n) : Type :=
  Quotient (bundleSetoid hn)

def bundleMk {n : ℕ} (hn : 0 < n) (p : SmoothPath n × ℝ) : BundleE hn :=
  Quotient.mk (bundleSetoid hn) p

def germMk {n : ℕ} (c : SmoothPath n) : PathGermSpace n :=
  Quotient.mk (pathGermSetoid n) c

lemma dsmooth_quotientMk {X : Type} [OMA.S_mo_295146.DiffeologicalSpace X] (s : Setoid X) :
    DSmooth (Quotient.mk s) :=
  fun U hU p hp u => ⟨U, hU, Set.Subset.rfl, u.2, p, hp, fun _ => rfl⟩

lemma bundleMk_eq_same_base {n : ℕ} (hn : 0 < n) (c : SmoothPath n) {a₁ a₂ : ℝ}
    (h : bundleMk hn (c, a₁) = bundleMk hn (c, a₂)) : a₁ = a₂ := by
  have hr : (bundleSetoid hn).r (c, a₁) (c, a₂) := Quotient.exact h
  have hsub : pathSub c c = pathZero n := Subtype.ext (sub_self c.1)
  have ha := hr.2
  dsimp at ha
  rw [hsub, cocycle_zero, Real.exp_zero, one_mul] at ha
  exact ha.symm

def bundleProj {n : ℕ} (hn : 0 < n) : BundleE hn → PathGermSpace n :=
  Quotient.lift (fun p : SmoothPath n × ℝ => germMk p.1) fun p₁ p₂ h =>
    Quotient.sound ((pathGermSetoid_iff p₁.1 p₂.1).mpr h.1)

lemma bundleProj_smooth {n : ℕ} (hn : 0 < n) : DSmooth (bundleProj hn) := by
  intro k U hU p hp u
  obtain ⟨V, hV, hVU, huV, q, hq, hqeq⟩ := hp u
  refine ⟨V, hV, hVU, huV, Prod.fst ∘ q, hq.1, fun v => ?_⟩
  change bundleProj hn (bundleMk hn (q v)) = bundleProj hn (p ⟨v.1, hVU v.2⟩)
  exact congrArg (bundleProj hn) (hqeq v)

noncomputable def bundleAddRaw {n : ℕ} (hn : 0 < n) (p₁ p₂ : SmoothPath n × ℝ) : BundleE hn :=
  open scoped Classical in
  if InZeroGerm (pathSub p₂.1 p₁.1).1 then
    bundleMk hn (p₁.1, p₁.2 + Real.exp (- cocycle hn p₁.1 (pathSub p₂.1 p₁.1)) * p₂.2)
  else
    bundleMk hn (p₁.1, 0)

lemma bundleAddRaw_wd {n : ℕ} (hn : 0 < n) {p₁ p₂ q₁ q₂ : SmoothPath n × ℝ}
    (h₁ : (bundleSetoid hn).r p₁ q₁) (h₂ : (bundleSetoid hn).r p₂ q₂) :
    bundleAddRaw hn p₁ p₂ = bundleAddRaw hn q₁ q₂ := by
  have hiff : InZeroGerm (pathSub p₂.1 p₁.1).1 ↔ InZeroGerm (pathSub q₂.1 q₁.1).1 := by
    rw [← pathGermSetoid_iff, ← pathGermSetoid_iff]
    have e₁ : (pathGermSetoid n).r p₁.1 q₁.1 := (pathGermSetoid_iff _ _).mpr h₁.1
    have e₂ : (pathGermSetoid n).r p₂.1 q₂.1 := (pathGermSetoid_iff _ _).mpr h₂.1
    exact ⟨fun h => (pathGermSetoid n).iseqv.trans ((pathGermSetoid n).iseqv.symm e₁)
        ((pathGermSetoid n).iseqv.trans h e₂),
      fun h => (pathGermSetoid n).iseqv.trans e₁
        ((pathGermSetoid n).iseqv.trans h ((pathGermSetoid n).iseqv.symm e₂))⟩
  by_cases hg : InZeroGerm (pathSub p₂.1 p₁.1).1
  · have hg' : InZeroGerm (pathSub q₂.1 q₁.1).1 := hiff.mp hg
    simp only [bundleAddRaw, if_pos hg, if_pos hg']
    apply Quotient.sound
    refine ⟨h₁.1, ?_⟩
    dsimp
    -- `ω(p₁, q₂ - p₁) = ω(q₁, q₂ - q₁) + ω(p₁, q₁ - p₁) = ω(p₂, q₂ - p₂) + ω(p₁, p₂ - p₁)`
    have ht1 := cocycle_trans hn p₁.1 q₁.1 q₂.1 h₁.1
    have ht2 := cocycle_trans hn p₁.1 p₂.1 q₂.1 hg
    have hexp_id : - cocycle hn q₁.1 (pathSub q₂.1 q₁.1) + cocycle hn p₂.1 (pathSub q₂.1 p₂.1) =
        cocycle hn p₁.1 (pathSub q₁.1 p₁.1) + (- cocycle hn p₁.1 (pathSub p₂.1 p₁.1)) := by
      linarith
    rw [h₁.2, h₂.2, ← mul_assoc, ← Real.exp_add, hexp_id, Real.exp_add]
    ring
  · have hg' : ¬ InZeroGerm (pathSub q₂.1 q₁.1).1 := fun h => hg (hiff.mpr h)
    simp only [bundleAddRaw, if_neg hg, if_neg hg']
    apply Quotient.sound
    exact ⟨h₁.1, by dsimp; ring⟩

noncomputable def bundleAdd {n : ℕ} (hn : 0 < n)
    (q : { q : BundleE hn × BundleE hn // bundleProj hn q.1 = bundleProj hn q.2 }) :
    BundleE hn :=
  Quotient.lift₂ (bundleAddRaw hn) (fun _ _ _ _ h₁ h₂ => bundleAddRaw_wd hn h₁ h₂) q.1.1 q.1.2

lemma isPlot_exp_neg_mul {k : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {w a : U → ℝ} (hw : DiffeologicalSpace.IsPlot U hU w)
    (ha : DiffeologicalSpace.IsPlot U hU a) :
    DiffeologicalSpace.IsPlot U hU (fun u => Real.exp (- w u) * a u) := by
  change ContDiffOn ℝ (⊤ : ℕ∞) _ U
  refine ((Real.contDiff_exp.comp_contDiffOn hw.neg).mul ha).congr fun x hx => ?_
  simp [extendZero, dif_pos hx]

lemma isPlot_add_real {k : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {a b : U → ℝ} (ha : DiffeologicalSpace.IsPlot U hU a)
    (hb : DiffeologicalSpace.IsPlot U hU b) :
    DiffeologicalSpace.IsPlot U hU (fun u => a u + b u) := by
  change ContDiffOn ℝ (⊤ : ℕ∞) _ U
  refine (ha.add hb).congr fun x hx => ?_
  simp [extendZero, dif_pos hx]

lemma isPlot_mul_real {k : ℕ} {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {a b : U → ℝ} (ha : DiffeologicalSpace.IsPlot U hU a)
    (hb : DiffeologicalSpace.IsPlot U hU b) :
    DiffeologicalSpace.IsPlot U hU (fun u => a u * b u) := by
  change ContDiffOn ℝ (⊤ : ℕ∞) _ U
  refine (ha.mul hb).congr fun x hx => ?_
  simp [extendZero, dif_pos hx]

lemma isPlot_restrict {X : Type} [OMA.S_mo_295146.DiffeologicalSpace X] {k : ℕ}
    {U V : Set (Fin k → ℝ)} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {p : U → X} (hp : DiffeologicalSpace.IsPlot U hU p) :
    DiffeologicalSpace.IsPlot V hV (fun v : V => p ⟨v.1, hVU v.2⟩) :=
  DiffeologicalSpace.isPlot_reparam hU hV p (fun v => ⟨v.1, hVU v.2⟩) hp
    (contDiff_id.contDiffOn.congr fun _ hv => dif_pos hv)

lemma bundleAdd_smooth {n : ℕ} (hn : 0 < n) : DSmooth (bundleAdd hn) := by
  intro k U hU p hp u
  obtain ⟨V₁, hV₁, hV₁U, hu₁, q₁, hq₁, hq₁eq⟩ := hp.1 u
  obtain ⟨V₂, hV₂, hV₂U, hu₂, q₂, hq₂, hq₂eq⟩ := hp.2 u
  let V : Set (Fin k → ℝ) := V₁ ∩ V₂
  have hV : IsOpen V := hV₁.inter hV₂
  have hVU : V ⊆ U := fun _ hv => hV₁U hv.1
  let r₁ : V → SmoothPath n × ℝ := fun v => q₁ ⟨v.1, v.2.1⟩
  let r₂ : V → SmoothPath n × ℝ := fun v => q₂ ⟨v.1, v.2.2⟩
  have hr₁ : DiffeologicalSpace.IsPlot V hV r₁ :=
    isPlot_restrict hV₁ hV Set.inter_subset_left hq₁
  have hr₂ : DiffeologicalSpace.IsPlot V hV r₂ :=
    isPlot_restrict hV₂ hV Set.inter_subset_right hq₂
  have hgerm : ∀ v : V, InZeroGerm (pathSub (r₂ v).1 (r₁ v).1).1 := by
    intro v
    rw [← pathGermSetoid_iff]
    apply Quotient.exact
    have e₁ : bundleProj hn (bundleMk hn (r₁ v)) = bundleProj hn (p ⟨v.1, hVU v.2⟩).1.1 :=
      congrArg (bundleProj hn) (hq₁eq ⟨v.1, v.2.1⟩)
    have e₂ : bundleProj hn (bundleMk hn (r₂ v)) = bundleProj hn (p ⟨v.1, hVU v.2⟩).1.2 :=
      congrArg (bundleProj hn) (hq₂eq ⟨v.1, v.2.2⟩)
    exact e₁.trans ((p ⟨v.1, hVU v.2⟩).2.trans e₂.symm)
  have hcoc : DiffeologicalSpace.IsPlot V hV
      (fun v : V => cocycle hn (r₁ v).1 (pathSub (r₂ v).1 (r₁ v).1)) :=
    isPlot_cocycle hn hV hr₁.1 (isPlot_pathSub hV hr₂.1 hr₁.1) hgerm
  let lift : V → SmoothPath n × ℝ := fun v =>
    ((r₁ v).1,
      (r₁ v).2 + Real.exp (- cocycle hn (r₁ v).1 (pathSub (r₂ v).1 (r₁ v).1)) * (r₂ v).2)
  have hlift : DiffeologicalSpace.IsPlot V hV lift :=
    ⟨hr₁.1, isPlot_add_real hV hr₁.2 (isPlot_exp_neg_mul hV hcoc hr₂.2)⟩
  refine ⟨V, hV, hVU, ⟨hu₁, hu₂⟩, lift, hlift, fun v => ?_⟩
  have heq₁ : (p ⟨v.1, hVU v.2⟩).1.1 = bundleMk hn (r₁ v) := (hq₁eq ⟨v.1, v.2.1⟩).symm
  have heq₂ : (p ⟨v.1, hVU v.2⟩).1.2 = bundleMk hn (r₂ v) := (hq₂eq ⟨v.1, v.2.2⟩).symm
  change bundleMk hn (lift v) = bundleAdd hn (p ⟨v.1, hVU v.2⟩)
  unfold bundleAdd
  rw [heq₁, heq₂]
  change bundleMk hn (lift v) = bundleAddRaw hn (r₁ v) (r₂ v)
  simp [bundleAddRaw, if_pos (hgerm v), lift]

def bundleSmul {n : ℕ} (hn : 0 < n) (a : ℝ) : BundleE hn → BundleE hn :=
  Quotient.lift (fun p : SmoothPath n × ℝ => bundleMk hn (p.1, a * p.2)) fun p₁ p₂ h =>
    Quotient.sound ⟨h.1, by dsimp; rw [h.2]; ring⟩

lemma bundleSmul_smooth {n : ℕ} (hn : 0 < n) :
    DSmooth (fun q : ℝ × BundleE hn => bundleSmul hn q.1 q.2) := by
  intro k U hU p hp u
  obtain ⟨V, hV, hVU, huV, q, hq, hqeq⟩ := hp.2 u
  have ha : DiffeologicalSpace.IsPlot V hV (fun v : V => (p ⟨v.1, hVU v.2⟩).1) :=
    isPlot_restrict hU hV hVU hp.1
  refine ⟨V, hV, hVU, huV, fun v => ((q v).1, (p ⟨v.1, hVU v.2⟩).1 * (q v).2),
    ⟨hq.1, isPlot_mul_real hV ha hq.2⟩, fun v => ?_⟩
  have heq : (p ⟨v.1, hVU v.2⟩).2 = bundleMk hn (q v) := (hqeq v).symm
  change bundleMk hn ((q v).1, (p ⟨v.1, hVU v.2⟩).1 * (q v).2) =
    bundleSmul hn (p ⟨v.1, hVU v.2⟩).1 (p ⟨v.1, hVU v.2⟩).2
  rw [heq]
  rfl

def bundleZero {n : ℕ} (hn : 0 < n) : PathGermSpace n → BundleE hn :=
  Quotient.lift (fun c : SmoothPath n => bundleMk hn (c, 0)) fun c₁ c₂ h =>
    Quotient.sound ⟨(pathGermSetoid_iff c₁ c₂).mp h, by dsimp; ring⟩

lemma bundleZero_smooth {n : ℕ} (hn : 0 < n) : DSmooth (bundleZero hn) := by
  intro k U hU p hp u
  obtain ⟨V, hV, hVU, huV, q, hq, hqeq⟩ := hp u
  refine ⟨V, hV, hVU, huV, fun v => (q v, 0),
    ⟨hq, DiffeologicalSpace.isPlot_const V hV 0⟩, fun v => ?_⟩
  have heq : p ⟨v.1, hVU v.2⟩ = germMk (q v) := (hqeq v).symm
  change bundleMk hn (q v, 0) = bundleZero hn (p ⟨v.1, hVU v.2⟩)
  rw [heq]
  rfl

lemma bundleAdd_same_base {n : ℕ} (hn : 0 < n) (c : SmoothPath n) (a₁ a₂ : ℝ)
    (h : bundleProj hn (bundleMk hn (c, a₁)) = bundleProj hn (bundleMk hn (c, a₂))) :
    bundleAdd hn ⟨(bundleMk hn (c, a₁), bundleMk hn (c, a₂)), h⟩ =
      bundleMk hn (c, a₁ + a₂) := by
  have hsub : pathSub c c = pathZero n := Subtype.ext (sub_self c.1)
  have hg : InZeroGerm (pathSub c c).1 := hsub ▸ inZeroGerm_zero n
  change bundleAddRaw hn (c, a₁) (c, a₂) = bundleMk hn (c, a₁ + a₂)
  simp [bundleAddRaw, if_pos hg, hsub, cocycle_zero]

lemma bundle_align_rep {n : ℕ} (hn : 0 < n) (c : SmoothPath n) (e : BundleE hn)
    (h : germMk c = bundleProj hn e) :
    ∃ a : ℝ, e = bundleMk hn (c, a) := by
  refine Quotient.inductionOn e (fun p hp => ?_) h
  have hg : InZeroGerm (pathSub p.1 c).1 := (pathGermSetoid_iff c p.1).mp (Quotient.exact hp)
  refine ⟨Real.exp (- cocycle hn c (pathSub p.1 c)) * p.2, ?_⟩
  symm
  apply Quotient.sound
  refine ⟨hg, ?_⟩
  dsimp
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The diffeological vector space `ξ_ω : BundleE hn → PathGermSpace n`. -/
noncomputable def xiBundle {n : ℕ} (hn : 0 < n) :
    DiffeologicalVectorSpaceOver (PathGermSpace n) (BundleE hn) where
  proj := bundleProj hn
  add := bundleAdd hn
  smul := bundleSmul hn
  zero := bundleZero hn
  smooth_proj := bundleProj_smooth hn
  smooth_add := bundleAdd_smooth hn
  smooth_smul := bundleSmul_smooth hn
  smooth_zero := bundleZero_smooth hn
  proj_add := by
    rintro ⟨⟨e₁, e₂⟩, h⟩
    refine Quotient.inductionOn₂ e₁ e₂ (fun p₁ p₂ hp => ?_) h
    have hg : InZeroGerm (pathSub p₂.1 p₁.1).1 :=
      (pathGermSetoid_iff p₁.1 p₂.1).mp (Quotient.exact hp)
    change bundleProj hn (bundleAddRaw hn p₁ p₂) = germMk p₁.1
    rw [bundleAddRaw, if_pos hg]
    rfl
  proj_smul := fun a e => Quotient.inductionOn e (fun _ => rfl)
  proj_zero := fun b => Quotient.inductionOn b (fun _ => rfl)
  add_assoc := by
    intro e₁ e₂ e₃ h₁₂ h₂₃
    refine Quotient.inductionOn e₁ (fun p₁ h₁₂ h₂₃ => ?_) h₁₂ h₂₃
    obtain ⟨a₂, rfl⟩ := bundle_align_rep hn p₁.1 e₂ h₁₂
    obtain ⟨a₃, rfl⟩ := bundle_align_rep hn p₁.1 e₃ (h₁₂.trans h₂₃)
    have e1 := bundleAdd_same_base hn p₁.1 p₁.2 a₂ rfl
    have e2 := bundleAdd_same_base hn p₁.1 a₂ a₃ rfl
    change bundleAdd hn ⟨(bundleAdd hn ⟨(bundleMk hn (p₁.1, p₁.2), bundleMk hn (p₁.1, a₂)), rfl⟩,
        bundleMk hn (p₁.1, a₃)), _⟩ =
      bundleAdd hn ⟨(bundleMk hn (p₁.1, p₁.2),
        bundleAdd hn ⟨(bundleMk hn (p₁.1, a₂), bundleMk hn (p₁.1, a₃)), rfl⟩), _⟩
    simp only [e1, e2, bundleAdd_same_base, add_assoc]
  add_comm := by
    intro e₁ e₂ h₁₂
    refine Quotient.inductionOn e₁ (fun p₁ h₁₂ => ?_) h₁₂
    obtain ⟨a₂, rfl⟩ := bundle_align_rep hn p₁.1 e₂ h₁₂
    change bundleAdd hn ⟨(bundleMk hn (p₁.1, p₁.2), bundleMk hn (p₁.1, a₂)), rfl⟩ =
      bundleAdd hn ⟨(bundleMk hn (p₁.1, a₂), bundleMk hn (p₁.1, p₁.2)), rfl⟩
    rw [bundleAdd_same_base hn p₁.1 p₁.2 a₂ rfl, bundleAdd_same_base hn p₁.1 a₂ p₁.2 rfl, add_comm]
  zero_add := by
    intro e
    refine Quotient.inductionOn e fun p => ?_
    rw [show (⟦p⟧ : BundleE hn) = bundleMk hn (p.1, p.2) from rfl]
    exact (bundleAdd_same_base hn p.1 0 p.2 rfl).trans (by rw [zero_add])
  exists_neg := by
    intro e
    refine Quotient.inductionOn e fun p => ?_
    refine ⟨bundleMk hn (p.1, -p.2), rfl, ?_⟩
    exact (bundleAdd_same_base hn p.1 p.2 (-p.2) rfl).trans (by rw [add_neg_cancel]; rfl)
  one_smul := by
    intro e
    refine Quotient.inductionOn e fun p => ?_
    change bundleMk hn (p.1, 1 * p.2) = bundleMk hn p
    simp
  mul_smul := by
    intro a b e
    refine Quotient.inductionOn e fun p => ?_
    change bundleMk hn (p.1, a * b * p.2) = bundleMk hn (p.1, a * (b * p.2))
    rw [mul_assoc]
  smul_add := by
    rintro a ⟨⟨e₁, e₂⟩, h⟩
    dsimp
    refine Quotient.inductionOn e₁ (fun p₁ h => ?_) h
    obtain ⟨a₂, rfl⟩ := bundle_align_rep hn p₁.1 e₂ h
    have e1 := bundleAdd_same_base hn p₁.1 p₁.2 a₂ rfl
    have e2 := bundleAdd_same_base hn p₁.1 (a * p₁.2) (a * a₂) rfl
    change bundleSmul hn a (bundleAdd hn ⟨(bundleMk hn (p₁.1, p₁.2), bundleMk hn (p₁.1, a₂)), rfl⟩)
      = bundleAdd hn ⟨(bundleMk hn (p₁.1, a * p₁.2), bundleMk hn (p₁.1, a * a₂)), rfl⟩
    rw [e1, e2]
    change bundleMk hn (p₁.1, a * (p₁.2 + a₂)) = bundleMk hn (p₁.1, a * p₁.2 + a * a₂)
    rw [mul_add]
  add_smul := by
    intro a b e
    refine Quotient.inductionOn e fun p => ?_
    exact (congrArg (fun x => bundleMk hn (p.1, x)) (add_mul a b p.2)).trans
      (bundleAdd_same_base hn p.1 (a * p.2) (b * p.2) rfl).symm

/-- Extracting the fiber coordinate of `e : BundleE hn` relative to a base representative `c`. -/
noncomputable def fiberCoordRaw {n : ℕ} (hn : 0 < n) (c : SmoothPath n)
    (p : SmoothPath n × ℝ) : ℝ :=
  open scoped Classical in
  if InZeroGerm (pathSub p.1 c).1 then
    Real.exp (- cocycle hn c (pathSub p.1 c)) * p.2
  else 0

noncomputable def fiberCoord {n : ℕ} (hn : 0 < n) (c : SmoothPath n) (e : BundleE hn) : ℝ :=
  Quotient.lift (fiberCoordRaw hn c)
    (fun p₁ p₂ h => by
      have hiff : InZeroGerm (pathSub p₁.1 c).1 ↔ InZeroGerm (pathSub p₂.1 c).1 := by
        rw [← pathGermSetoid_iff, ← pathGermSetoid_iff]
        have e₁₂ : (pathGermSetoid n).r p₁.1 p₂.1 := (pathGermSetoid_iff _ _).mpr h.1
        exact ⟨fun hc => (pathGermSetoid n).iseqv.trans hc e₁₂,
          fun hc => (pathGermSetoid n).iseqv.trans hc ((pathGermSetoid n).iseqv.symm e₁₂)⟩
      by_cases hg : InZeroGerm (pathSub p₁.1 c).1
      · have hg' : InZeroGerm (pathSub p₂.1 c).1 := hiff.mp hg
        simp only [fiberCoordRaw, if_pos hg, if_pos hg']
        rw [h.2, cocycle_trans hn c p₁.1 p₂.1 hg, ← mul_assoc, ← Real.exp_add]
        have hexp : - (cocycle hn p₁.1 (pathSub p₂.1 p₁.1) + cocycle hn c (pathSub p₁.1 c)) +
            cocycle hn p₁.1 (pathSub p₂.1 p₁.1) = - cocycle hn c (pathSub p₁.1 c) := by ring
        rw [hexp]
      · have hg' : ¬ InZeroGerm (pathSub p₂.1 c).1 := fun hc => hg (hiff.mpr hc)
        simp only [fiberCoordRaw, if_neg hg, if_neg hg']) e

lemma fiberCoord_same {n : ℕ} (hn : 0 < n) (c : SmoothPath n) (a : ℝ) :
    fiberCoord hn c (bundleMk hn (c, a)) = a := by
  have hsub : pathSub c c = pathZero n := Subtype.ext (sub_self c.1)
  have hg : InZeroGerm (pathSub c c).1 := hsub ▸ inZeroGerm_zero n
  change fiberCoordRaw hn c (c, a) = a
  simp [fiberCoordRaw, if_pos hg, hsub, cocycle_zero]

lemma bundleMk_fiberCoord {n : ℕ} (hn : 0 < n) (c : SmoothPath n) (e : BundleE hn)
    (h : germMk c = bundleProj hn e) :
    bundleMk hn (c, fiberCoord hn c e) = e := by
  obtain ⟨a, rfl⟩ := bundle_align_rep hn c e h
  rw [fiberCoord_same]

lemma isPlot_fiberCoord {k n : ℕ} (hn : 0 < n) {U : Set (Fin k → ℝ)} (hU : IsOpen U)
    {F : U → SmoothPath n} {Emap : U → BundleE hn}
    (hF : DiffeologicalSpace.IsPlot U hU F)
    (hE : DiffeologicalSpace.IsPlot U hU Emap)
    (hmatch : ∀ u : U, germMk (F u) = bundleProj hn (Emap u)) :
    DiffeologicalSpace.IsPlot U hU (fun u : U => fiberCoord hn (F u) (Emap u)) := by
  refine DiffeologicalSpace.isPlot_local U hU _ fun u => ?_
  obtain ⟨V, hV, hVU, huV, q, hq, hqeq⟩ := hE u
  have hFV : DiffeologicalSpace.IsPlot V hV (fun v : V => F ⟨v.1, hVU v.2⟩) :=
    isPlot_restrict hU hV hVU hF
  have hgerm : ∀ v : V, InZeroGerm (pathSub (q v).1 (F ⟨v.1, hVU v.2⟩)).1 := by
    intro v
    rw [← pathGermSetoid_iff]
    apply Quotient.exact
    exact (hmatch ⟨v.1, hVU v.2⟩).trans (congrArg (bundleProj hn) (hqeq v).symm)
  have hcoc : DiffeologicalSpace.IsPlot V hV
      (fun v : V => cocycle hn (F ⟨v.1, hVU v.2⟩) (pathSub (q v).1 (F ⟨v.1, hVU v.2⟩))) :=
    isPlot_cocycle hn hV hFV (isPlot_pathSub hV hq.1 hFV) hgerm
  refine ⟨V, hV, hVU, huV, ?_⟩
  have hplot := isPlot_exp_neg_mul hV hcoc hq.2
  have hfun : (fun v : V =>
      Real.exp (- cocycle hn (F ⟨v.1, hVU v.2⟩) (pathSub (q v).1 (F ⟨v.1, hVU v.2⟩))) * (q v).2) =
      (fun v : V => fiberCoord hn (F ⟨v.1, hVU v.2⟩) (Emap ⟨v.1, hVU v.2⟩)) := by
    ext v
    rw [← hqeq v]
    change _ = fiberCoordRaw hn (F ⟨v.1, hVU v.2⟩) (q v)
    simp [fiberCoordRaw, if_pos (hgerm v)]
  exact hfun ▸ hplot

/-- `xiBundle hn` is a genuine rank-1 diffeological vector bundle over `PathGermSpace n`. -/
lemma xiBundle_isVectorBundle {n : ℕ} (hn : 0 < n) :
    (xiBundle hn).IsVectorBundle 1 := by
  intro k U hU p hp u
  obtain ⟨W, hW, hWU, huW, F, hF, hFeq⟩ := hp u
  refine ⟨W, hW, hWU, huW, ?_⟩
  let f : W → PathGermSpace n := fun w => p ⟨w.1, hWU w.2⟩
  have hfF : ∀ w : W, germMk (F w) = f w := hFeq
  let toFun : { q : W × BundleE hn // f q.1 = (xiBundle hn).proj q.2 } →
      W × (Fin 1 → ℝ) := fun q =>
    (q.1.1, fun _ => fiberCoord hn (F q.1.1) q.1.2)
  let invFun : W × (Fin 1 → ℝ) →
      { q : W × BundleE hn // f q.1 = (xiBundle hn).proj q.2 } := fun r =>
    ⟨(r.1, bundleMk hn (F r.1, r.2 0)), (hfF r.1).symm⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro q
    apply Subtype.ext
    exact Prod.ext rfl (bundleMk_fiberCoord hn (F q.1.1) q.1.2 ((hfF q.1.1).trans q.2))
  have hright : Function.RightInverse invFun toFun := by
    intro r
    refine Prod.ext rfl ?_
    ext i
    rw [Subsingleton.elim i 0]
    exact fiberCoord_same hn (F r.1) (r.2 0)
  have hsmooth_to : DSmooth toFun := by
    intro l V hV r hr
    refine ⟨hr.1, ?_⟩
    have hFr : DiffeologicalSpace.IsPlot V hV (F ∘ (fun v : V => (r v).1.1)) :=
      DiffeologicalSpace.isPlot_reparam hW hV F (fun v : V => (r v).1.1) hF hr.1
    have hcoord : DiffeologicalSpace.IsPlot V hV
        (fun v : V => fiberCoord hn (F (r v).1.1) (r v).1.2) :=
      isPlot_fiberCoord hn hV hFr hr.2 fun v => (hfF (r v).1.1).trans (r v).2
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (extendZero V (fun v : V => fun _ : Fin 1 => fiberCoord hn (F (r v).1.1) (r v).1.2)) V
    refine (contDiffOn_pi.mpr fun _ => hcoord).congr fun x hx => ?_
    ext _
    simp [extendZero, dif_pos hx]
  have hsmooth_inv : DSmooth invFun := by
    intro l V hV r hr
    refine ⟨hr.1, fun v => ?_⟩
    have hFr : DiffeologicalSpace.IsPlot V hV (F ∘ (fun y : V => (r y).1)) :=
      DiffeologicalSpace.isPlot_reparam hW hV F (fun y : V => (r y).1) hF hr.1
    have hr2 : DiffeologicalSpace.IsPlot V hV (fun y : V => (r y).2 0) := by
      change ContDiffOn ℝ (⊤ : ℕ∞) _ V
      have h0 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x => extendZero V (Prod.snd ∘ r) x 0) V :=
        (contDiff_apply ℝ ℝ (0 : Fin 1)).comp_contDiffOn hr.2
      exact h0.congr fun x hx => by simp [extendZero, dif_pos hx]
    exact ⟨V, hV, Set.Subset.rfl, v.2, fun y => (F (r y).1, (r y).2 0), ⟨hFr, hr2⟩, fun _ => rfl⟩
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
            smooth_toFun := hsmooth_to, smooth_invFun := hsmooth_inv },
    fun _ => rfl, ?_, ?_⟩
  · intro w e₁ e₂ h₁ h₂
    obtain ⟨a₁, rfl⟩ := bundle_align_rep hn (F w) e₁ ((hfF w).trans h₁)
    obtain ⟨a₂, rfl⟩ := bundle_align_rep hn (F w) e₂ ((hfF w).trans h₂)
    ext _
    change fiberCoord hn (F w)
        (bundleAdd hn ⟨(bundleMk hn (F w, a₁), bundleMk hn (F w, a₂)), rfl⟩) =
      fiberCoord hn (F w) (bundleMk hn (F w, a₁)) +
        fiberCoord hn (F w) (bundleMk hn (F w, a₂))
    rw [bundleAdd_same_base hn (F w) a₁ a₂ rfl, fiberCoord_same, fiberCoord_same,
      fiberCoord_same]
  · intro a w e he
    obtain ⟨a₀, rfl⟩ := bundle_align_rep hn (F w) e ((hfF w).trans he)
    ext _
    change fiberCoord hn (F w) (bundleMk hn (F w, a * a₀)) =
      a * fiberCoord hn (F w) (bundleMk hn (F w, a₀))
    simp only [fiberCoord_same]

/-- If `xiBundle hn` were trivial of rank 1, the additive 1-cocycle `cocycle hn` would split as
a smooth coboundary `L(c + g) - L(c) = cocycle hn c g`. -/
lemma exists_smooth_coboundary_of_isTrivial {n : ℕ} (hn : 0 < n)
    (htriv : (xiBundle hn).IsTrivial 1) :
    ∃ L : SmoothPath n → ℝ, DSmooth L ∧
      ∀ (c g : SmoothPath n), InZeroGerm g.1 →
        L (pathAdd c g) - L c = cocycle hn c g := by
  obtain ⟨h, hproj, _, hsmul⟩ := htriv
  let sec : SmoothPath n → BundleE hn := fun c => h.invFun (germMk c, fun _ => 1)
  have hsec_smooth : DSmooth sec := by
    intro k U hU p hp
    have hpair : DiffeologicalSpace.IsPlot U hU
        (fun u : U => (germMk (p u), (fun _ : Fin 1 => (1 : ℝ)))) :=
      ⟨dsmooth_quotientMk (pathGermSetoid n) U hU p hp,
        DiffeologicalSpace.isPlot_const U hU (fun _ : Fin 1 => (1 : ℝ))⟩
    exact h.smooth_invFun U hU _ hpair
  have hsec_proj : ∀ c : SmoothPath n, germMk c = bundleProj hn (sec c) := by
    intro c
    have hp := hproj (sec c)
    rw [h.right_inv (germMk c, fun _ => 1)] at hp
    exact hp
  have hsec_inv : ∀ (c g : SmoothPath n), InZeroGerm g.1 → sec (pathAdd c g) = sec c := by
    intro c g hg
    have hq : germMk (pathAdd c g) = germMk c := by
      apply Quotient.sound
      exact (pathGermSetoid_iff (pathAdd c g) c).mpr <| by
        have hsub : pathSub c (pathAdd c g) = pathNeg g :=
          Subtype.ext (by ext t i; simp [pathSub, pathAdd, pathNeg])
        exact hsub ▸ inZeroGerm_neg hg
    simp only [sec, hq]
  let α : SmoothPath n → ℝ := fun c => fiberCoord hn c (sec c)
  have hα_smooth : DSmooth α := fun U hU p hp =>
    isPlot_fiberCoord hn hU hp (hsec_smooth U hU p hp) fun u => hsec_proj (p u)
  have hα_ne : ∀ c : SmoothPath n, α c ≠ 0 := by
    intro c h0
    have hmk : bundleMk hn (c, 0) = sec c := by
      rw [← h0]
      exact bundleMk_fiberCoord hn c (sec c) (hsec_proj c)
    have hzero_smul : (xiBundle hn).smul 0 (bundleMk hn (c, 0)) = bundleMk hn (c, 0) := by
      change bundleMk hn (c, 0 * 0) = bundleMk hn (c, 0)
      simp
    have hval := hsmul 0 (bundleMk hn (c, 0))
    rw [hzero_smul, zero_smul, hmk] at hval
    have hval0 : (h.toFun (sec c)).2 0 = 0 := congrFun hval 0
    rw [h.right_inv (germMk c, fun _ => 1)] at hval0
    exact one_ne_zero hval0
  have hα_trans : ∀ (c g : SmoothPath n), InZeroGerm g.1 →
      α (pathAdd c g) = Real.exp (cocycle hn c g) * α c := by
    intro c g hg
    apply bundleMk_eq_same_base hn (pathAdd c g)
    rw [bundleMk_fiberCoord hn (pathAdd c g) (sec (pathAdd c g)) (hsec_proj (pathAdd c g)),
      hsec_inv c g hg, ← bundleMk_fiberCoord hn c (sec c) (hsec_proj c)]
    have hsub : pathSub (pathAdd c g) c = g := Subtype.ext (by ext t i; simp [pathSub, pathAdd])
    have hr : (bundleSetoid hn).r (c, α c) (pathAdd c g, Real.exp (cocycle hn c g) * α c) :=
      ⟨by dsimp; rw [hsub]; exact hg, by dsimp; rw [hsub]⟩
    exact Quotient.sound hr
  refine ⟨fun c => Real.log |α c|, ?_, ?_⟩
  · intro k U hU p hp
    have hαp : ContDiffOn ℝ (⊤ : ℕ∞) (extendZero U (α ∘ p)) U := hα_smooth U hU p hp
    change ContDiffOn ℝ (⊤ : ℕ∞) (extendZero U (fun u : U => Real.log |α (p u)|)) U
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    have hxne : extendZero U (α ∘ p) x ≠ 0 := by
      rw [show extendZero U (α ∘ p) x = α (p ⟨x, hx⟩) from dif_pos hx]
      exact hα_ne (p ⟨x, hx⟩)
    have hcont : ContinuousAt (extendZero U (α ∘ p)) x :=
      (hαp.continuousOn.continuousAt (hU.mem_nhds hx))
    rcases lt_or_gt_of_ne hxne with hneg | hpos
    · let V : Set (Fin k → ℝ) := U ∩ { y | extendZero U (α ∘ p) y < 0 }
      have hV : IsOpen V := by
        exact isOpen_iff_mem_nhds.mpr fun y hy =>
          Filter.inter_mem (hU.mem_nhds hy.1)
            ((hαp.continuousOn.continuousAt (hU.mem_nhds hy.1)).eventually (gt_mem_nhds hy.2))
      refine ⟨V, hV, ⟨hx, hneg⟩, ?_⟩
      have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Real.log (- extendZero U (α ∘ p) y)) V :=
        (hαp.mono Set.inter_subset_left).neg.log fun y hy => ne_of_gt (neg_pos.mpr hy.2)
      refine (hlog.mono Set.inter_subset_right).congr fun y hy => ?_
      have he1 : extendZero U (fun u : U => Real.log |α (p u)|) y =
          Real.log |α (p ⟨y, hy.1⟩)| := dif_pos hy.1
      have he2 : extendZero U (α ∘ p) y = α (p ⟨y, hy.1⟩) := dif_pos hy.1
      have hlt : α (p ⟨y, hy.1⟩) < 0 := he2 ▸ hy.2.2
      rw [he1, he2, abs_of_neg hlt]
    · let V : Set (Fin k → ℝ) := U ∩ { y | 0 < extendZero U (α ∘ p) y }
      have hV : IsOpen V :=
        isOpen_iff_mem_nhds.mpr fun y hy =>
          Filter.inter_mem (hU.mem_nhds hy.1)
            ((hαp.continuousOn.continuousAt (hU.mem_nhds hy.1)).eventually (lt_mem_nhds hy.2))
      refine ⟨V, hV, ⟨hx, hpos⟩, ?_⟩
      have hlog : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Real.log (extendZero U (α ∘ p) y)) V :=
        (hαp.mono Set.inter_subset_left).log fun y hy => ne_of_gt hy.2
      refine (hlog.mono Set.inter_subset_right).congr fun y hy => ?_
      have he1 : extendZero U (fun u : U => Real.log |α (p u)|) y =
          Real.log |α (p ⟨y, hy.1⟩)| := dif_pos hy.1
      have he2 : extendZero U (α ∘ p) y = α (p ⟨y, hy.1⟩) := dif_pos hy.1
      have hgt : 0 < α (p ⟨y, hy.1⟩) := he2 ▸ hy.2.2
      rw [he1, he2, abs_of_pos hgt]
  · intro c g hg
    dsimp only
    rw [hα_trans c g hg, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.log_mul (ne_of_gt (Real.exp_pos _)) (abs_ne_zero.mpr (hα_ne c)),
      Real.log_exp]
    ring

/-! ## Section 4. Impossibility of a smooth coboundary splitting via directional derivatives -/

abbrev SmoothPath1 : Type := { v : ℝ → ℝ // ContDiff ℝ (⊤ : ℕ∞) v }

def sp1Add (v₁ v₂ : SmoothPath1) : SmoothPath1 := ⟨v₁.1 + v₂.1, v₁.2.add v₂.2⟩
def sp1Sub (v₁ v₂ : SmoothPath1) : SmoothPath1 := ⟨v₁.1 - v₂.1, v₁.2.sub v₂.2⟩
def sp1Smul (a : ℝ) (v : SmoothPath1) : SmoothPath1 :=
  ⟨fun t => a * v.1 t, contDiff_const.mul v.2⟩
def sp1Zero : SmoothPath1 := ⟨0, contDiff_const⟩

def sp1Sum {ι : Type*} (s : Finset ι) (f : ι → SmoothPath1) : SmoothPath1 :=
  ⟨fun t => ∑ i ∈ s, (f i).1 t, ContDiff.sum fun i _ => (f i).2⟩

def embed1 {n : ℕ} (hn : 0 < n) (v : SmoothPath1) : SmoothPath n :=
  ⟨fun t i => if i = ⟨0, hn⟩ then v.1 t else 0,
    contDiff_pi.mpr fun i => by
      by_cases hi : i = ⟨0, hn⟩
      · simpa [hi] using v.2
      · simpa [hi] using contDiff_const⟩

def const1 {n : ℕ} (hn : 0 < n) (u : ℝ) : SmoothPath n :=
  embed1 hn ⟨fun _ => u, contDiff_const⟩

/-- Any `C^∞` map `H : (Fin k → ℝ) × ℝ → ℝ` induces a smooth function `L ∘ H_path : (Fin k → ℝ) → ℝ`
whenever `L : SmoothPath n → ℝ` is diffeologically smooth. -/
lemma dsmooth_comp_family {n k : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ} (hL : DSmooth L)
    {H : (Fin k → ℝ) × ℝ → ℝ} (hH : ContDiff ℝ (⊤ : ℕ∞) H) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Fin k → ℝ => L (embed1 hn ⟨fun t => H (x, t),
        hH.comp (contDiff_const.prodMk contDiff_id)⟩)) := by
  let U : Set (Fin k → ℝ) := Set.univ
  let p : U → SmoothPath n := fun u =>
    embed1 hn ⟨fun t => H (u.1, t), hH.comp (contDiff_const.prodMk contDiff_id)⟩
  have hp : DiffeologicalSpace.IsPlot U isOpen_univ p := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (uncurryPath U p) (U ×ˢ Set.univ)
    have hglob : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : (Fin k → ℝ) × ℝ => fun i : Fin n => if i = ⟨0, hn⟩ then H z else 0) :=
      contDiff_pi.mpr fun i => by
        by_cases hi : i = ⟨0, hn⟩
        · simpa [hi] using hH
        · simpa [hi] using contDiff_const
    exact hglob.contDiffOn.congr fun z _ => by simp [uncurryPath, U, p, embed1]
  have hLp : ContDiffOn ℝ (⊤ : ℕ∞) (extendZero U (L ∘ p)) U := hL U isOpen_univ p hp
  rw [← contDiffOn_univ]
  exact hLp.congr fun x _ => by simp [extendZero, U, p]

/-- Directional derivative `Θ_v(u) = (d/ds)|_{s=0} L(const1 u + s • embed1 v)`. -/
noncomputable def thetaOp {n : ℕ} (hn : 0 < n) (L : SmoothPath n → ℝ)
    (v : SmoothPath1) (u : ℝ) : ℝ :=
  deriv (fun s : ℝ => L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s v)))) 0

lemma pathAdd_const1_embed1 {n : ℕ} (hn : 0 < n) (u : ℝ) (v : SmoothPath1) :
    pathAdd (const1 hn u) (embed1 hn v) =
      embed1 hn ⟨fun t => u + v.1 t, contDiff_const.add v.2⟩ := by
  apply Subtype.ext
  ext t i
  by_cases hi : i = ⟨0, hn⟩ <;> simp [pathAdd, const1, embed1, hi]

lemma thetaOp_contDiff {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ} (hL : DSmooth L)
    (v : SmoothPath1) : ContDiff ℝ (⊤ : ℕ∞) (thetaOp hn L v) := by
  let H : (Fin 2 → ℝ) × ℝ → ℝ := fun z => z.1 0 + z.1 1 * v.1 z.2
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    ((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst).add
      (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).mul (v.2.comp contDiff_snd))
  have hΦ := dsmooth_comp_family hn hL hH
  let G : ℝ × ℝ → ℝ := fun q =>
    L (embed1 hn ⟨fun t => q.1 + q.2 * v.1 t,
      contDiff_const.add (contDiff_const.mul v.2)⟩)
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (![q.1, q.2] : Fin 2 → ℝ)) :=
    contDiff_pi.mpr fun i => by fin_cases i <;> simp [contDiff_fst, contDiff_snd]
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := hΦ.comp hpair
  have hpt : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => partialT G (u, 0)) :=
    (contDiff_partialT hG).comp (contDiff_id.prodMk contDiff_const)
  have heq : thetaOp hn L v = fun u : ℝ => partialT G (u, 0) := by
    ext u
    simp only [thetaOp, partialT, G, sp1Smul, pathAdd_const1_embed1]
  exact heq ▸ hpt

lemma thetaOp_add {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ} (hL : DSmooth L)
    (v₁ v₂ : SmoothPath1) (u : ℝ) :
    thetaOp hn L (sp1Add v₁ v₂) u = thetaOp hn L v₁ u + thetaOp hn L v₂ u := by
  let H : (Fin 2 → ℝ) × ℝ → ℝ := fun z => u + (z.1 0 * v₁.1 z.2 + z.1 1 * v₂.1 z.2)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    contDiff_const.add
      ((((contDiff_apply ℝ ℝ (0 : Fin 2)).comp contDiff_fst).mul (v₁.2.comp contDiff_snd)).add
        (((contDiff_apply ℝ ℝ (1 : Fin 2)).comp contDiff_fst).mul (v₂.2.comp contDiff_snd)))
  have hΦ := dsmooth_comp_family hn hL hH
  let Φfn : (Fin 2 → ℝ) → ℝ := fun x =>
    L (embed1 hn ⟨fun t => H (x, t), hH.comp (contDiff_const.prodMk contDiff_id)⟩)
  let D := fderiv ℝ Φfn (![0, 0] : Fin 2 → ℝ)
  have hd : HasFDerivAt Φfn D (![0, 0] : Fin 2 → ℝ) :=
    (hΦ.differentiable (by norm_num) (![0, 0] : Fin 2 → ℝ)).hasFDerivAt
  have he1 : HasDerivAt (fun s : ℝ => (![s, 0] : Fin 2 → ℝ)) (![1, 0] : Fin 2 → ℝ) 0 :=
    hasDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact hasDerivAt_id' (0 : ℝ)
      · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have he2 : HasDerivAt (fun s : ℝ => (![0, s] : Fin 2 → ℝ)) (![0, 1] : Fin 2 → ℝ) 0 :=
    hasDerivAt_pi.mpr fun i => by
      fin_cases i
      · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · exact hasDerivAt_id' (0 : ℝ)
  have he12 : HasDerivAt (fun s : ℝ => (![s, s] : Fin 2 → ℝ)) (![1, 1] : Fin 2 → ℝ) 0 :=
    hasDerivAt_pi.mpr fun i => by fin_cases i <;> exact hasDerivAt_id' (0 : ℝ)
  have hd1 : thetaOp hn L v₁ u = D ![1, 0] := by
    have hc : HasDerivAt (fun s : ℝ =>
        L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s v₁)))) (D ![1, 0]) 0 := by
      have hraw := hd.comp_hasDerivAt (0 : ℝ) he1
      refine hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      dsimp [H, sp1Smul]
      rw [pathAdd_const1_embed1]
      dsimp only [Φfn, H]; congr 1; apply Subtype.ext; ext t; simp
    exact hc.deriv
  have hd2 : thetaOp hn L v₂ u = D ![0, 1] := by
    have hc : HasDerivAt (fun s : ℝ =>
        L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s v₂)))) (D ![0, 1]) 0 := by
      have hraw := hd.comp_hasDerivAt (0 : ℝ) he2
      refine hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      dsimp [H, sp1Smul]
      rw [pathAdd_const1_embed1]
      dsimp only [Φfn, H]; congr 1; apply Subtype.ext; ext t; simp
    exact hc.deriv
  have hd12 : thetaOp hn L (sp1Add v₁ v₂) u = D ![1, 1] := by
    have hc : HasDerivAt (fun s : ℝ =>
        L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s (sp1Add v₁ v₂))))) (D ![1, 1]) 0 := by
      have hraw := hd.comp_hasDerivAt (0 : ℝ) he12
      refine hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
      dsimp [H, sp1Smul, sp1Add]
      rw [pathAdd_const1_embed1]
      dsimp only [Φfn, H]; congr 1; apply Subtype.ext; ext t; simp [mul_add]
    exact hc.deriv
  have hvec : (![ (1 : ℝ), 1 ] : Fin 2 → ℝ) = ![1, 0] + ![0, 1] := by
    ext i; fin_cases i <;> norm_num
  rw [hd12, hd1, hd2, hvec, map_add]

lemma thetaOp_smul {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ} (hL : DSmooth L)
    (a : ℝ) (v : SmoothPath1) (u : ℝ) :
    thetaOp hn L (sp1Smul a v) u = a * thetaOp hn L v u := by
  let φ : ℝ → ℝ := fun s => L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s v)))
  have hH : ContDiff ℝ (⊤ : ℕ∞) (fun z : (Fin 1 → ℝ) × ℝ => u + z.1 0 * v.1 z.2) :=
    contDiff_const.add (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).mul
      (v.2.comp contDiff_snd))
  have hΦ := dsmooth_comp_family hn hL hH
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := by
    have hcomp := hΦ.comp (contDiff_pi.mpr fun _ => contDiff_id)
    have heq : φ = fun s : ℝ =>
        L (embed1 hn ⟨fun t => u + s * v.1 t,
          contDiff_const.add (contDiff_const.mul v.2)⟩) := by
      ext s; simp [φ, sp1Smul, pathAdd_const1_embed1]
    exact heq ▸ hcomp
  have hd : HasDerivAt φ (thetaOp hn L v u) 0 :=
    (hφ_cd.differentiable (by norm_num) 0).hasDerivAt
  have hmul : HasDerivAt (fun s : ℝ => a * s) a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
  have hd' : HasDerivAt φ (thetaOp hn L v u) (a * 0) := by simpa using hd
  have hcomp : HasDerivAt (fun s : ℝ => φ (a * s)) (thetaOp hn L v u * a) 0 :=
    hd'.comp (0 : ℝ) hmul
  have hfn : (fun s : ℝ => L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s (sp1Smul a v))))) =
      fun s : ℝ => φ (a * s) := by
    ext s
    simp only [φ, sp1Smul]
    congr 3; apply Subtype.ext; ext t; ring
  change deriv (fun s : ℝ => L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s (sp1Smul a v))))) 0 = _
  rw [hfn, hcomp.deriv, mul_comm]

lemma thetaOp_zero {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ} (hL : DSmooth L) (u : ℝ) :
    thetaOp hn L sp1Zero u = 0 := by
  have heq : sp1Smul 0 sp1Zero = sp1Zero := Subtype.ext (by ext t; simp [sp1Smul, sp1Zero])
  have h := thetaOp_smul hn hL 0 sp1Zero u
  rw [heq, zero_mul] at h
  exact h

lemma thetaOp_sub {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ} (hL : DSmooth L)
    (v₁ v₂ : SmoothPath1) (u : ℝ) :
    thetaOp hn L (sp1Sub v₁ v₂) u = thetaOp hn L v₁ u - thetaOp hn L v₂ u := by
  have heq : sp1Sub v₁ v₂ = sp1Add v₁ (sp1Smul (-1) v₂) :=
    Subtype.ext (by ext t; simp [sp1Sub, sp1Add, sp1Smul, sub_eq_add_neg])
  rw [heq, thetaOp_add hn hL, thetaOp_smul hn hL]
  ring

lemma thetaOp_sum {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ} (hL : DSmooth L)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → SmoothPath1) (u : ℝ) :
    thetaOp hn L (sp1Sum s f) u = ∑ i ∈ s, thetaOp hn L (f i) u := by
  refine Finset.induction_on s ?_ ?_
  · have heq : sp1Sum (∅ : Finset ι) f = sp1Zero := Subtype.ext (by ext t; simp [sp1Sum, sp1Zero])
    simp [heq, thetaOp_zero hn hL]
  · intro i s hi ih
    have heq : sp1Sum (insert i s) f = sp1Add (f i) (sp1Sum s f) :=
      Subtype.ext (by ext t; simp [sp1Sum, sp1Add, Finset.sum_insert hi])
    rw [heq, thetaOp_add hn hL, ih, Finset.sum_insert hi]

lemma thetaOp_on_germ {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ}
    (hcob : ∀ (c g : SmoothPath n), InZeroGerm g.1 → L (pathAdd c g) - L c = cocycle hn c g)
    {m : ℕ} (hm : 1 ≤ m) {u : ℝ} (hu : u ∈ Set.Icc (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)))
    (g : SmoothPath1) (hg : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo (-ε) ε, g.1 t = 0) :
    thetaOp hn L g u = psi m u * (m : ℝ) ^ 3 * g.1 (1 / (m : ℝ)) := by
  obtain ⟨ε, hε, hg0⟩ := hg
  have hfn : (fun s : ℝ => L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s g)))) =
      fun s : ℝ => L (const1 hn u) + s * (psi m u * (m : ℝ) ^ 3 * g.1 (1 / (m : ℝ))) := by
    ext s
    have hsg : InZeroGerm (embed1 hn (sp1Smul s g)).1 := by
      refine ⟨ε, hε, fun t ht => ?_⟩
      ext i
      by_cases hi : i = ⟨0, hn⟩ <;> simp [embed1, sp1Smul, hi, hg0 t ht]
    have hdiff := hcob (const1 hn u) (embed1 hn (sp1Smul s g)) hsg
    have hcu : (const1 hn u).1 0 ⟨0, hn⟩ = u := by simp [const1, embed1]
    have hcoc := cocycle_on_Icc hn hm (const1 hn u) (embed1 hn (sp1Smul s g)) (hcu ▸ hu)
    rw [hcu] at hcoc
    have heval : (embed1 hn (sp1Smul s g)).1 (1 / (m : ℝ)) ⟨0, hn⟩ = s * g.1 (1 / (m : ℝ)) := by
      simp [embed1, sp1Smul]
    rw [heval] at hcoc
    linarith
  change deriv (fun s : ℝ => L (pathAdd (const1 hn u) (embed1 hn (sp1Smul s g)))) 0 = _
  rw [hfn]
  have hd : HasDerivAt
      (fun s : ℝ => L (const1 hn u) + s * (psi m u * (m : ℝ) ^ 3 * g.1 (1 / (m : ℝ))))
      (0 + 1 * (psi m u * (m : ℝ) ^ 3 * g.1 (1 / (m : ℝ)))) 0 :=
    (hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const _)
  exact hd.deriv.trans (by ring)

/-- Special Curve Lemma: rapidly decaying sequences in `C^∞(ℝ, ℝ)` fit into a single smooth
two-variable family `V : ℝ × ℝ → ℝ` with `V(2^{-(l+1)}, t) = w_l(t)`. -/
lemma special_curve_lemma (w : ℕ → SmoothPath1)
    (hw : ∀ l : ℕ, ∀ j ≤ l, ∀ t ∈ Set.Icc (-(l : ℝ)) (l : ℝ),
      |iteratedDeriv j (w l).1 t| ≤ (1 / 4 : ℝ) ^ ((l + 1) ^ 2)) :
    ∃ V : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) V ∧
      ∀ (l : ℕ) (t : ℝ), V ((1 / 2 : ℝ) ^ (l + 1), t) = (w l).1 t := by
  let α : ℕ → ℝ → ℝ := fun l y =>
    unitCutoff ((8 : ℝ) ^ (l + 1) * (y - (1 / 2 : ℝ) ^ (l + 1)))
  let Φ : ℕ → ℝ × ℝ → ℝ := fun l z => α l z.1 * (w l).1 z.2
  have hα_cd : ∀ l : ℕ, ContDiff ℝ (⊤ : ℕ∞) (α l) := fun l =>
    unitCutoff_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hΦ_cd : ∀ l : ℕ, ContDiff ℝ (⊤ : ℕ∞) (Φ l) := fun l =>
    ((hα_cd l).comp contDiff_fst).mul ((w l).2.comp contDiff_snd)
  have hα_deriv : ∀ (l a : ℕ) (y : ℝ),
      iteratedDeriv a (α l) y =
        ((8 : ℝ) ^ (l + 1)) ^ a *
          iteratedDeriv a unitCutoff ((8 : ℝ) ^ (l + 1) * (y - (1 / 2 : ℝ) ^ (l + 1))) := by
    intro l a y
    induction a generalizing y with
    | zero => simp [α]
    | succ a iha =>
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv a (α l) = fun x =>
          ((8 : ℝ) ^ (l + 1)) ^ a *
            iteratedDeriv a unitCutoff ((8 : ℝ) ^ (l + 1) * (x - (1 / 2 : ℝ) ^ (l + 1))) :=
        funext iha
      rw [hev]
      have hlin : HasDerivAt (fun x : ℝ => (8 : ℝ) ^ (l + 1) * (x - (1 / 2 : ℝ) ^ (l + 1)))
          ((8 : ℝ) ^ (l + 1)) y := by
        simpa using ((hasDerivAt_id y).sub_const ((1 / 2 : ℝ) ^ (l + 1))).const_mul
          ((8 : ℝ) ^ (l + 1))
      have huc : HasDerivAt (iteratedDeriv a unitCutoff)
          (iteratedDeriv (a + 1) unitCutoff
            ((8 : ℝ) ^ (l + 1) * (y - (1 / 2 : ℝ) ^ (l + 1))))
          ((8 : ℝ) ^ (l + 1) * (y - (1 / 2 : ℝ) ^ (l + 1))) := by
        rw [iteratedDeriv_succ]
        exact (differentiable_iteratedDeriv_smooth unitCutoff_contDiff a _).hasDerivAt
      have htot : HasDerivAt (fun x : ℝ => ((8 : ℝ) ^ (l + 1)) ^ a *
          iteratedDeriv a unitCutoff ((8 : ℝ) ^ (l + 1) * (x - (1 / 2 : ℝ) ^ (l + 1))))
          (((8 : ℝ) ^ (l + 1)) ^ a * (iteratedDeriv (a + 1) unitCutoff
            ((8 : ℝ) ^ (l + 1) * (y - (1 / 2 : ℝ) ^ (l + 1))) * (8 : ℝ) ^ (l + 1))) y :=
        (huc.comp y hlin).const_mul (((8 : ℝ) ^ (l + 1)) ^ a)
      rw [htot.deriv, pow_succ]
      ring
  refine ⟨fun z => ∑' l : ℕ, Φ l z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z₀
    obtain ⟨R, hR⟩ := exists_nat_gt ‖z₀‖
    have hRpos : (0 : ℝ) < (R : ℝ) := lt_of_le_of_lt (norm_nonneg z₀) hR
    have hcp : ∀ p : ℕ,
        ContDiffOn ℝ (p : ℕ∞) (fun z => ∑' l : ℕ, Φ l z) (Metric.ball 0 (R : ℝ)) := by
      intro p
      refine contDiffOn_ball_tsum_of_bound p hRpos Φ (fun l => (hΦ_cd l).contDiffOn) ?_
      intro q hq
      obtain ⟨Mu, hMu1, hMub⟩ := unitCutoff_iteratedDeriv_bound_upto q
      let L₀ : ℕ := max (3 * p) R
      have hfin : ∀ l : ℕ, ∃ Cl : ℝ, 0 ≤ Cl ∧ ∀ z ∈ Metric.closedBall (0 : ℝ × ℝ) (R : ℝ),
          ‖iteratedFDeriv ℝ q (Φ l) z‖ ≤ Cl := by
        intro l
        obtain ⟨z₁, _, hz₁⟩ := (ProperSpace.isCompact_closedBall (0 : ℝ × ℝ) (R : ℝ)).exists_isMaxOn
          ⟨0, Metric.mem_closedBall_self (le_of_lt hRpos)⟩
          (continuous_norm.comp
            ((hΦ_cd l).continuous_iteratedFDeriv (hm := nat_le_smoothTop q))).continuousOn
        exact ⟨‖iteratedFDeriv ℝ q (Φ l) z₁‖, norm_nonneg _, fun z hz => hz₁ hz⟩
      choose Cl hClnn hClb using hfin
      let Ctail : ℝ := (2 : ℝ) ^ q * Mu
      let Mseq : ℕ → ℝ := fun l => if l < L₀ then Cl l else Ctail * (1 / 2 : ℝ) ^ l
      have hMsum : Summable Mseq := by
        have hgeom : Summable (fun l : ℕ => Ctail * (1 / 2 : ℝ) ^ l) :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left Ctail
        refine (summable_nat_add_iff L₀).mp ?_
        refine (hgeom.comp_injective (add_left_injective L₀)).congr fun k => ?_
        have hnot : ¬ (k + L₀ < L₀) := by omega
        simp [Mseq, hnot]
      refine ⟨Mseq, hMsum, fun l z hz => ?_⟩
      by_cases hlt : l < L₀
      · simp only [Mseq, if_pos hlt]
        exact hClb l z (Metric.ball_subset_closedBall hz)
      · simp only [Mseq, if_neg hlt]
        have hl3p : 3 * p ≤ l := le_trans (le_max_left _ _) (Nat.le_of_not_lt hlt)
        have hlR : R ≤ l := le_trans (le_max_right _ _) (Nat.le_of_not_lt hlt)
        have hz2 : z.2 ∈ Set.Icc (-(l : ℝ)) (l : ℝ) := by
          have hn2 : |z.2| < (R : ℝ) := by
            have h1 : ‖z.2‖ ≤ ‖z‖ := norm_snd_le z
            have h2 : ‖z‖ < (R : ℝ) := by simpa [dist_eq_norm] using hz
            simpa [Real.norm_eq_abs] using lt_of_le_of_lt h1 h2
          have hRl : (R : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlR
          rw [abs_lt] at hn2
          exact ⟨by linarith, by linarith⟩
        have hleib := norm_iteratedFDeriv_mul_le
          ((hα_cd l).comp contDiff_fst) ((w l).2.comp contDiff_snd) z (nat_le_smoothTop q)
        refine le_trans hleib ?_
        calc ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i ((α l) ∘ Prod.fst : ℝ × ℝ → ℝ) z‖ *
              ‖iteratedFDeriv ℝ (q - i) ((w l).1 ∘ Prod.snd : ℝ × ℝ → ℝ) z‖
            ≤ ∑ i ∈ Finset.range (q + 1),
                (q.choose i : ℝ) * (Mu * (1 / 2 : ℝ) ^ l) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hiq : i ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have h1 : ‖iteratedFDeriv ℝ i ((α l) ∘ Prod.fst : ℝ × ℝ → ℝ) z‖ ≤
                  ((8 : ℝ) ^ (l + 1)) ^ i * Mu := by
                change ‖iteratedFDeriv ℝ i ((α l) ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) z‖ ≤ _
                rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).iteratedFDeriv_comp_right
                  (hα_cd l) (i := i) (x := z) (nat_le_smoothTop i)]
                refine le_trans
                  (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
                have hfn : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
                  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
                    simpa using norm_fst_le x
                have hfp : ∏ _ : Fin i, ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
                  Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hfn
                have hbase : ‖iteratedFDeriv ℝ i (α l) z.1‖ ≤ ((8 : ℝ) ^ (l + 1)) ^ i * Mu := by
                  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs,
                    hα_deriv l i z.1, abs_mul, abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left (hMub i hiq _) (by positivity)
                exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hfp) hbase
              have h2 : ‖iteratedFDeriv ℝ (q - i) ((w l).1 ∘ Prod.snd : ℝ × ℝ → ℝ) z‖ ≤
                  (1 / 4 : ℝ) ^ ((l + 1) ^ 2) := by
                change ‖iteratedFDeriv ℝ (q - i) ((w l).1 ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) z‖ ≤ _
                rw [(ContinuousLinearMap.snd ℝ ℝ ℝ).iteratedFDeriv_comp_right
                  (w l).2 (i := q - i) (x := z) (nat_le_smoothTop (q - i))]
                refine le_trans
                  (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
                have hsn : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
                  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
                    simpa using norm_snd_le x
                have hsp : ∏ _ : Fin (q - i), ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
                  Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hsn
                have hql : q - i ≤ l := by omega
                have hbase : ‖iteratedFDeriv ℝ (q - i) (w l).1 z.2‖ ≤
                    (1 / 4 : ℝ) ^ ((l + 1) ^ 2) := by
                  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
                  exact hw l (q - i) hql z.2 hz2
                exact le_trans (mul_le_of_le_one_right (norm_nonneg _) hsp) hbase
              have hexp : ((8 : ℝ) ^ (l + 1)) ^ i * (1 / 4 : ℝ) ^ ((l + 1) ^ 2) ≤
                  (1 / 2 : ℝ) ^ l := by
                have h8 : ((8 : ℝ) ^ (l + 1)) ^ i = (2 : ℝ) ^ (3 * i * (l + 1)) := by
                  rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, ← pow_mul]
                  congr 1; ring
                have h4 : (1 / 4 : ℝ) ^ ((l + 1) ^ 2) = (1 / 2 : ℝ) ^ (2 * (l + 1) ^ 2) := by
                  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul]
                have hle_e : 3 * i * (l + 1) + l ≤ 2 * (l + 1) ^ 2 := by
                  have hip : 3 * i ≤ l := by omega
                  nlinarith
                rw [h8, h4]
                have hsplit : 2 * (l + 1) ^ 2 =
                    3 * i * (l + 1) + (2 * (l + 1) ^ 2 - 3 * i * (l + 1)) := by omega
                rw [hsplit, pow_add, ← mul_assoc]
                have hcancel : (2 : ℝ) ^ (3 * i * (l + 1)) * (1 / 2 : ℝ) ^ (3 * i * (l + 1)) =
                    1 := by
                  rw [← mul_pow]; norm_num
                rw [hcancel, one_mul]
                exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
              have hprod : ‖iteratedFDeriv ℝ i ((α l) ∘ Prod.fst : ℝ × ℝ → ℝ) z‖ *
                  ‖iteratedFDeriv ℝ (q - i) ((w l).1 ∘ Prod.snd : ℝ × ℝ → ℝ) z‖ ≤
                  Mu * (1 / 2 : ℝ) ^ l := by
                calc ‖iteratedFDeriv ℝ i ((α l) ∘ Prod.fst : ℝ × ℝ → ℝ) z‖ *
                      ‖iteratedFDeriv ℝ (q - i) ((w l).1 ∘ Prod.snd : ℝ × ℝ → ℝ) z‖
                    ≤ (((8 : ℝ) ^ (l + 1)) ^ i * Mu) * (1 / 4 : ℝ) ^ ((l + 1) ^ 2) :=
                      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                  _ = Mu * (((8 : ℝ) ^ (l + 1)) ^ i * (1 / 4 : ℝ) ^ ((l + 1) ^ 2)) := by ring
                  _ ≤ Mu * (1 / 2 : ℝ) ^ l :=
                      mul_le_mul_of_nonneg_left hexp (by linarith)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
          _ = Ctail * (1 / 2 : ℝ) ^ l := by
              rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
              simp only [Ctail, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    exact (contDiffOn_infty.mpr hcp).contDiffAt
      (Metric.isOpen_ball.mem_nhds (by simpa [dist_eq_norm] using hR))
  · intro l t
    dsimp only
    rw [tsum_eq_single l]
    · have h1 : α l ((1 / 2 : ℝ) ^ (l + 1)) = 1 :=
        unitCutoff_one_of_abs_le (by simp)
      dsimp only [Φ]
      rw [h1, one_mul]
    · intro l' hl'
      have h0 : α l' ((1 / 2 : ℝ) ^ (l + 1)) = 0 := by
        apply unitCutoff_zero_of_le_abs
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (8 : ℝ) ^ (l' + 1))]
        rcases lt_or_gt_of_ne hl' with hlt | hgt
        · -- `l' + 1 ≤ l`, so `2^{-(l'+1)} - 2^{-(l+1)} ≥ 2^{-(l'+2)}`
          have hle : (1 / 2 : ℝ) ^ (l + 1) ≤ (1 / 2 : ℝ) ^ (l' + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hdiff : (1 / 2 : ℝ) ^ (l' + 2) ≤
              |(1 / 2 : ℝ) ^ (l + 1) - (1 / 2 : ℝ) ^ (l' + 1)| := by
            have hhalf : (1 / 2 : ℝ) ^ (l' + 1) - (1 / 2 : ℝ) ^ (l' + 2) =
                (1 / 2 : ℝ) ^ (l' + 2) := by
              rw [show l' + 2 = (l' + 1) + 1 by omega, pow_succ]; ring
            have h2nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (l' + 2) := by positivity
            have hsub_nn : 0 ≤ (1 / 2 : ℝ) ^ (l' + 1) - (1 / 2 : ℝ) ^ (l + 1) := by linarith
            rw [abs_sub_comm, abs_of_nonneg hsub_nn]
            linarith
          have hge1 : (1 : ℝ) ≤ (8 : ℝ) ^ (l' + 1) * (1 / 2 : ℝ) ^ (l' + 2) := by
            have hid : (8 : ℝ) ^ (l' + 1) * (1 / 2 : ℝ) ^ (l' + 2) =
                (4 : ℝ) ^ (l' + 1) * (1 / 2 : ℝ) := by
              have h2 : (1 / 2 : ℝ) ^ (l' + 2) = (1 / 2 : ℝ) ^ (l' + 1) * (1 / 2 : ℝ) := by
                rw [show l' + 2 = (l' + 1) + 1 by omega, pow_succ]
              rw [h2, ← mul_assoc, ← mul_pow]
              norm_num
            have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ (l' + 1) := by
              calc (4 : ℝ) = (4 : ℝ) ^ 1 := (pow_one 4).symm
                _ ≤ (4 : ℝ) ^ (l' + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          exact le_trans hge1 (mul_le_mul_of_nonneg_left hdiff (by positivity))
        · -- `l + 1 ≤ l'`, so `2^{-(l+1)} - 2^{-(l'+1)} ≥ 2^{-(l+2)} ≥ 2^{-(l'+1)}`
          have hle : (1 / 2 : ℝ) ^ (l' + 1) ≤ (1 / 2 : ℝ) ^ (l + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hdiff : (1 / 2 : ℝ) ^ (l' + 1) ≤
              |(1 / 2 : ℝ) ^ (l + 1) - (1 / 2 : ℝ) ^ (l' + 1)| := by
            have hhalf : (1 / 2 : ℝ) ^ (l + 1) - (1 / 2 : ℝ) ^ (l + 2) =
                (1 / 2 : ℝ) ^ (l + 2) := by
              rw [show l + 2 = (l + 1) + 1 by omega, pow_succ]; ring
            have h2nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (l + 2) := by positivity
            have hsub_nn : 0 ≤ (1 / 2 : ℝ) ^ (l + 1) - (1 / 2 : ℝ) ^ (l' + 1) := by linarith
            rw [abs_of_nonneg hsub_nn]
            linarith
          have hge1 : (1 : ℝ) ≤ (8 : ℝ) ^ (l' + 1) * (1 / 2 : ℝ) ^ (l' + 1) := by
            rw [← mul_pow]
            exact one_le_pow₀ (by norm_num)
          exact le_trans hge1 (mul_le_mul_of_nonneg_left hdiff (by positivity))
      dsimp only [Φ]; rw [h0, zero_mul]

/-- Uniform `C^d`-seminorm bound for `thetaOp hn L` over `[0, 1]`. -/
lemma thetaOp_seminorm_bound {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ} (hL : DSmooth L) :
    ∃ (d : ℕ) (K : ℝ), 0 < K ∧
      ∀ (v : SmoothPath1) {η : ℝ}, 0 < η →
        (∀ j ≤ d, ∀ t ∈ Set.Icc (-(d : ℝ)) (d : ℝ), |iteratedDeriv j v.1 t| ≤ η) →
        ∀ u ∈ Set.Icc (0 : ℝ) 1, |thetaOp hn L v u| ≤ K * η := by
  have hunit : ∃ (d : ℕ) (K : ℝ), 0 < K ∧
      ∀ v : SmoothPath1,
        (∀ j ≤ d, ∀ t ∈ Set.Icc (-(d : ℝ)) (d : ℝ), |iteratedDeriv j v.1 t| ≤ 1) →
        ∀ u ∈ Set.Icc (0 : ℝ) 1, |thetaOp hn L v u| ≤ K := by
    by_contra hnot
    have hall : ∀ l : ℕ, ∃ (v : SmoothPath1) (u : ℝ),
        (∀ j ≤ l, ∀ t ∈ Set.Icc (-(l : ℝ)) (l : ℝ), |iteratedDeriv j v.1 t| ≤ 1) ∧
        u ∈ Set.Icc (0 : ℝ) 1 ∧
        ((l : ℝ) + 1) * (4 : ℝ) ^ ((l + 1) ^ 2) < |thetaOp hn L v u| := by
      intro l
      by_contra hl
      apply hnot
      refine ⟨l, ((l : ℝ) + 1) * (4 : ℝ) ^ ((l + 1) ^ 2), by positivity, fun v hv u hu => ?_⟩
      by_contra hgt
      exact hl ⟨v, u, hv, hu, lt_of_not_ge hgt⟩
    choose v u hv hu hgt using hall
    let w : ℕ → SmoothPath1 := fun l => sp1Smul ((1 / 4 : ℝ) ^ ((l + 1) ^ 2)) (v l)
    have hw : ∀ l : ℕ, ∀ j ≤ l, ∀ t ∈ Set.Icc (-(l : ℝ)) (l : ℝ),
        |iteratedDeriv j (w l).1 t| ≤ (1 / 4 : ℝ) ^ ((l + 1) ^ 2) := by
      intro l j hj t ht
      change |iteratedDeriv j (fun x => (1 / 4 : ℝ) ^ ((l + 1) ^ 2) * (v l).1 x) t| ≤ _
      rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (hv l j hj t ht)
    obtain ⟨V, hV, hVeval⟩ := special_curve_lemma w hw
    let H : (Fin 3 → ℝ) × ℝ → ℝ := fun z => z.1 0 + z.1 2 * V (z.1 1, z.2)
    have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
      ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_fst).add
        (((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_fst).mul
          (hV.comp (((contDiff_apply ℝ ℝ (1 : Fin 3)).comp contDiff_fst).prodMk contDiff_snd)))
    have hΦ := dsmooth_comp_family hn hL hH
    let G : (ℝ × ℝ) × ℝ → ℝ := fun z =>
      L (embed1 hn ⟨fun t => z.1.1 + z.2 * V (z.1.2, t),
        contDiff_const.add (contDiff_const.mul (hV.comp (contDiff_const.prodMk contDiff_id)))⟩)
    have htriple : ContDiff ℝ (⊤ : ℕ∞)
        (fun z : (ℝ × ℝ) × ℝ => (![z.1.1, z.1.2, z.2] : Fin 3 → ℝ)) :=
      contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_fst.comp contDiff_fst
        · exact contDiff_snd.comp contDiff_fst
        · exact contDiff_snd
    have hG : ContDiff ℝ (⊤ : ℕ∞) G := hΦ.comp htriple
    let Ψ : ℝ × ℝ → ℝ := fun q => partialT G (q, 0)
    have hΨ_cont : Continuous Ψ :=
      ((contDiff_partialT hG).comp (contDiff_id.prodMk contDiff_const)).continuous
    have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨q₀, _, hq₀⟩ := hK.exists_isMaxOn
      ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩ (continuous_abs.comp hΨ_cont).continuousOn
    obtain ⟨l, hl⟩ := exists_nat_gt |Ψ q₀|
    have hyl : (1 / 2 : ℝ) ^ (l + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    have hle : |Ψ (u l, (1 / 2 : ℝ) ^ (l + 1))| ≤ |Ψ q₀| := hq₀ ⟨hu l, hyl⟩
    have hΨeq : Ψ (u l, (1 / 2 : ℝ) ^ (l + 1)) = thetaOp hn L (w l) (u l) := by
      simp only [Ψ, partialT, G, thetaOp, sp1Smul, pathAdd_const1_embed1, hVeval l]
    have htheta_w : (l : ℝ) + 1 < |thetaOp hn L (w l) (u l)| := by
      dsimp [w]
      rw [thetaOp_smul hn hL, abs_mul, abs_of_pos (by positivity)]
      have hpos : (0 : ℝ) < (4 : ℝ) ^ ((l + 1) ^ 2) := by positivity
      have hinv : (1 / 4 : ℝ) ^ ((l + 1) ^ 2) = ((4 : ℝ) ^ ((l + 1) ^ 2))⁻¹ := by
        rw [one_div, inv_pow]
      rw [hinv, ← div_eq_inv_mul, lt_div_iff₀ hpos]
      exact hgt l
    rw [hΨeq] at hle
    linarith
  obtain ⟨d, K, hK, hunit'⟩ := hunit
  refine ⟨d, K, hK, fun v η hη hvb u hu => ?_⟩
  have hscaled : ∀ j ≤ d, ∀ t ∈ Set.Icc (-(d : ℝ)) (d : ℝ),
      |iteratedDeriv j (sp1Smul η⁻¹ v).1 t| ≤ 1 := by
    intro j hj t ht
    change |iteratedDeriv j (fun x => η⁻¹ * v.1 x) t| ≤ 1
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hη),
      ← div_eq_inv_mul, div_le_one hη]
    exact hvb j hj t ht
  have hb := hunit' (sp1Smul η⁻¹ v) hscaled u hu
  rw [thetaOp_smul hn hL, abs_mul, abs_of_pos (inv_pos.mpr hη),
    ← div_eq_inv_mul, div_le_iff₀ hη] at hb
  exact hb

/-- Remainder functional `T_{m, u}(v) = Θ_v(u) - psi_m(u) * m^3 * v(1 / m)`. -/
noncomputable def remOp {n : ℕ} (hn : 0 < n) (L : SmoothPath n → ℝ)
    (m : ℕ) (u : ℝ) (v : SmoothPath1) : ℝ :=
  thetaOp hn L v u - psi m u * (m : ℝ) ^ 3 * v.1 (1 / (m : ℝ))

/-- Iterated MVT bound for a `C^∞` function vanishing to order `N` at `0`. -/
lemma abs_iteratedDeriv_le_of_vanish_zero {v : ℝ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (N : ℕ) (hzero : ∀ j < N, iteratedDeriv j v 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k ≤ N, ∀ {t : ℝ}, |t| ≤ 1 →
      |iteratedDeriv k v t| ≤ M * |t| ^ (N - k) := by
  have hcont : Continuous (fun x => |iteratedDeriv N v x|) :=
    continuous_abs.comp (hv.continuous_iteratedDeriv N (nat_le_smoothTop N))
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hcont.continuousOn
  let M : ℝ := |iteratedDeriv N v x₀|
  have hMnn : 0 ≤ M := abs_nonneg _
  have hstep : ∀ r ≤ N, ∀ {t : ℝ}, |t| ≤ 1 →
      |iteratedDeriv (N - r) v t| ≤ M * |t| ^ r := by
    intro r
    induction r with
    | zero =>
      intro _ t ht
      rw [Nat.sub_zero, pow_zero, mul_one]
      rw [abs_le] at ht
      exact hx₀ ht
    | succ r ihr =>
      intro hr t ht
      let g : ℝ → ℝ := iteratedDeriv (N - (r + 1)) v
      have hg0 : g 0 = 0 := hzero (N - (r + 1)) (by omega)
      have hsub : N - r = (N - (r + 1)) + 1 := by omega
      have hgd : Differentiable ℝ g :=
        differentiable_iteratedDeriv_smooth hv (N - (r + 1))
      have hseg : ∀ s : ℝ, |s| ≤ |t| → ‖deriv g s‖ ≤ M * |t| ^ r := by
        intro s hs
        have hdeq : deriv g s = iteratedDeriv (N - r) v s := by
          rw [hsub, iteratedDeriv_succ]
        rw [hdeq, Real.norm_eq_abs]
        exact le_trans (ihr (by omega) (le_trans hs ht))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg s) hs r) hMnn)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s _ => hgd s)
        (s := Metric.closedBall (0 : ℝ) |t|)
        (fun s hs => hseg s (by simpa [Real.dist_eq] using hs))
        (convex_closedBall 0 |t|)
        (Metric.mem_closedBall_self (abs_nonneg t))
        (show t ∈ Metric.closedBall (0 : ℝ) |t| by simp [Metric.mem_closedBall])
      rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
      calc |g t| ≤ M * |t| ^ r * |t| := hmvt
        _ = M * |t| ^ (r + 1) := by rw [pow_succ, mul_assoc]
  refine ⟨M, hMnn, fun k hk t ht => ?_⟩
  have h := hstep (N - k) (Nat.sub_le N k) ht
  rwa [Nat.sub_sub_self hk] at h

lemma iteratedDeriv_unitCutoff_scale (a : ℕ) (c t : ℝ) :
    iteratedDeriv a (fun x : ℝ => unitCutoff (c * x)) t =
      c ^ a * iteratedDeriv a unitCutoff (c * t) := by
  induction a generalizing t with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv a (fun x : ℝ => unitCutoff (c * x)) =
        fun x : ℝ => c ^ a * iteratedDeriv a unitCutoff (c * x) := funext ih
    rw [heq]
    have huc : HasDerivAt (iteratedDeriv a unitCutoff)
        (iteratedDeriv (a + 1) unitCutoff (c * t)) (c * t) := by
      rw [iteratedDeriv_succ]
      exact (differentiable_iteratedDeriv_smooth unitCutoff_contDiff a _).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ => c * x) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have htot : HasDerivAt (fun x : ℝ => c ^ a * iteratedDeriv a unitCutoff (c * x))
        (c ^ a * (iteratedDeriv (a + 1) unitCutoff (c * t) * c)) t :=
      (huc.comp t hlin).const_mul (c ^ a)
    rw [htot.deriv, pow_succ]
    ring

/-- If `v^{(j)}(0) = 0` for all `j ≤ d₀ + 1`, then `remOp hn L m u v = 0` on `I_m`. -/
lemma remOp_eq_zero_of_flat_order {n : ℕ} (hn : 0 < n) {L : SmoothPath n → ℝ}
    (hL : DSmooth L)
    (hcob : ∀ (c g : SmoothPath n), InZeroGerm g.1 → L (pathAdd c g) - L c = cocycle hn c g) :
    ∃ D₀ : ℕ, ∀ {m : ℕ}, 1 ≤ m →
      ∀ u ∈ Set.Icc (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)),
      ∀ v : SmoothPath1, (∀ j ≤ D₀, iteratedDeriv j v.1 0 = 0) →
        remOp hn L m u v = 0 := by
  obtain ⟨d, K, hK, hKb⟩ := thetaOp_seminorm_bound hn hL
  let d' : ℕ := max d 1
  refine ⟨d' + 1, fun {m} hm u hu v hv0 => ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (by positivity) hu.1, le_trans hu.2 (div_le_one_of_le₀ hm1 (by positivity))⟩
  obtain ⟨Mv, hMv, hMvb⟩ := abs_iteratedDeriv_le_of_vanish_zero v.2 (d' + 1)
    (fun j hj => hv0 j (by omega))
  obtain ⟨Mu, hMu1, hMub⟩ := unitCutoff_iteratedDeriv_bound_upto d'
  let C : ℝ := (2 : ℝ) ^ d' * Mu * (Mv + 1)
  have hCpos : 0 < C := by positivity
  let K' : ℝ := K + (m : ℝ) ^ 3
  have hK'pos : 0 < K' := by positivity
  have heps : ∀ ε : ℝ, 0 < ε → ε < 1 → |remOp hn L m u v| ≤ K' * (C * ε) := by
    intro ε hε hε1
    let vε : SmoothPath1 :=
      ⟨fun t => unitCutoff (ε⁻¹ * t) * v.1 t,
        (unitCutoff_contDiff.comp (contDiff_const.mul contDiff_id)).mul v.2⟩
    let gε : SmoothPath1 := sp1Sub v vε
    have hgε_germ : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (-δ) δ, gε.1 t = 0 := by
      refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
      have habs : |ε⁻¹ * t| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul,
          div_le_div_iff₀ hε (by norm_num)]
        have htabs : |t| < ε / 2 := abs_lt.mpr ht
        linarith
      simp [gε, sp1Sub, vε, unitCutoff_one_of_abs_le habs]
    have hrem_gε : remOp hn L m u gε = 0 := by
      simp [remOp, thetaOp_on_germ hn hcob hm hu gε hgε_germ]
    have hrem_eq : remOp hn L m u v = remOp hn L m u vε := by
      have hv_eq : v = sp1Add vε gε :=
        Subtype.ext (by ext t; simp [sp1Add, gε, sp1Sub])
      have hlin : remOp hn L m u (sp1Add vε gε) =
          remOp hn L m u vε + remOp hn L m u gε := by
        dsimp only [remOp]
        rw [thetaOp_add hn hL]
        change thetaOp hn L vε u + thetaOp hn L gε u -
          psi m u * (m : ℝ) ^ 3 * (vε.1 (1 / (m : ℝ)) + gε.1 (1 / (m : ℝ))) = _
        ring
      conv_lhs => rw [hv_eq]
      rw [hlin, hrem_gε, add_zero]
    rw [hrem_eq]
    have hvε_bound : ∀ j ≤ d', ∀ t : ℝ, |iteratedDeriv j vε.1 t| ≤ C * ε := by
      intro j hj t
      by_cases ht : |t| ≤ ε
      · have ht1 : |t| ≤ 1 := le_trans ht (le_of_lt hε1)
        have hleib := iteratedDeriv_mul (n := j) (x := t) (𝕜 := ℝ)
          (f := fun x => unitCutoff (ε⁻¹ * x)) (g := v.1)
          ((unitCutoff_contDiff.comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le
            (nat_le_smoothTop j))
          (v.2.contDiffAt.of_le (nat_le_smoothTop j))
        change |iteratedDeriv j ((fun x => unitCutoff (ε⁻¹ * x)) * v.1) t| ≤ C * ε
        rw [hleib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ i ∈ Finset.range (j + 1),
              |(j.choose i : ℝ) * iteratedDeriv i (fun x => unitCutoff (ε⁻¹ * x)) t *
                iteratedDeriv (j - i) v.1 t|
            ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (Mu * (Mv + 1) * ε) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [abs_mul, abs_mul, Nat.abs_cast, iteratedDeriv_unitCutoff_scale,
                abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hε) i), mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              have h1 : |iteratedDeriv i unitCutoff (ε⁻¹ * t)| ≤ Mu := hMub i (by omega) _
              have h2 : |iteratedDeriv (j - i) v.1 t| ≤ (Mv + 1) * ε ^ (d' + 1 - (j - i)) := by
                calc |iteratedDeriv (j - i) v.1 t|
                    ≤ Mv * |t| ^ (d' + 1 - (j - i)) := hMvb (j - i) (by omega) ht1
                  _ ≤ (Mv + 1) * ε ^ (d' + 1 - (j - i)) :=
                      mul_le_mul (by linarith)
                        (pow_le_pow_left₀ (abs_nonneg t) ht _) (by positivity) (by linarith)
              have hexp : (ε⁻¹) ^ i * ε ^ (d' + 1 - (j - i)) ≤ ε := by
                have hsplit : d' + 1 - (j - i) = i + (d' + 1 - j) := by omega
                rw [hsplit, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hε),
                  one_pow, one_mul]
                calc ε ^ (d' + 1 - j) ≤ ε ^ 1 :=
                      pow_le_pow_of_le_one (le_of_lt hε) (le_of_lt hε1) (by omega)
                  _ = ε := pow_one ε
              calc (ε⁻¹) ^ i * |iteratedDeriv i unitCutoff (ε⁻¹ * t)| *
                    |iteratedDeriv (j - i) v.1 t|
                  ≤ ((ε⁻¹) ^ i * Mu) * ((Mv + 1) * ε ^ (d' + 1 - (j - i))) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
                      (abs_nonneg _) (by positivity)
                _ = Mu * (Mv + 1) * ((ε⁻¹) ^ i * ε ^ (d' + 1 - (j - i))) := by ring
                _ ≤ Mu * (Mv + 1) * ε :=
                    mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (2 : ℝ) ^ j * (Mu * (Mv + 1) * ε) := by
              rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
                Nat.cast_pow, Nat.cast_ofNat]
          _ ≤ C * ε := by
              have h2 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ d' := pow_le_pow_right₀ (by norm_num) hj
              have hmul := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ Mu * (Mv + 1) * ε)
              simpa [C, mul_assoc] using hmul
      · have hgt : ε < |t| := lt_of_not_ge ht
        have hev : vε.1 =ᶠ[nhds t] (0 : ℝ → ℝ) := by
          have hopen : IsOpen { x : ℝ | ε < |x| } := isOpen_lt continuous_const continuous_abs
          filter_upwards [hopen.mem_nhds hgt] with x hx
          have hge1 : 1 ≤ |ε⁻¹ * x| := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hε), ← div_eq_inv_mul, one_le_div hε]
            exact le_of_lt hx
          simp [vε, unitCutoff_zero_of_le_abs hge1]
        rw [hev.iteratedDeriv_eq]
        have h0 : iteratedDeriv j (0 : ℝ → ℝ) t = 0 := by
          simp
        rw [h0, abs_zero]
        positivity
    have hth : |thetaOp hn L vε u| ≤ K * (C * ε) :=
      hKb vε (mul_pos hCpos hε)
        (fun j hj t _ => hvε_bound j (le_trans hj (le_max_left d 1)) t) u hu01
    have hev1 : |psi m u * (m : ℝ) ^ 3 * vε.1 (1 / (m : ℝ))| ≤ (m : ℝ) ^ 3 * (C * ε) := by
      have hv0_le : |vε.1 (1 / (m : ℝ))| ≤ C * ε := by
        simpa [iteratedDeriv_zero] using hvε_bound 0 (Nat.zero_le d') (1 / (m : ℝ))
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)]
      calc |psi m u| * (m : ℝ) ^ 3 * |vε.1 (1 / (m : ℝ))|
          ≤ (1 * (m : ℝ) ^ 3) * (C * ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (psi_le_one m u) (by positivity))
              hv0_le (abs_nonneg _) (by positivity)
        _ = (m : ℝ) ^ 3 * (C * ε) := by ring
    dsimp [remOp, K']
    calc |thetaOp hn L vε u - psi m u * (m : ℝ) ^ 3 * vε.1 (1 / (m : ℝ))|
        ≤ |thetaOp hn L vε u| + |psi m u * (m : ℝ) ^ 3 * vε.1 (1 / (m : ℝ))| :=
          abs_sub _ _
      _ ≤ K * (C * ε) + (m : ℝ) ^ 3 * (C * ε) := add_le_add hth hev1
      _ = (K + (m : ℝ) ^ 3) * (C * ε) := by ring
  by_contra hne
  have hpos : 0 < |remOp hn L m u v| := abs_pos.mpr hne
  let ε₀ : ℝ := min (1 / 2) (|remOp hn L m u v| / (2 * (K' * C)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_lt : ε₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h1 := heps ε₀ hε₀_pos hε₀_lt
  have h2 : K' * (C * ε₀) ≤ |remOp hn L m u v| / 2 := by
    have hle : ε₀ ≤ |remOp hn L m u v| / (2 * (K' * C)) := min_le_right _ _
    calc K' * (C * ε₀) = (K' * C) * ε₀ := by ring
      _ ≤ (K' * C) * (|remOp hn L m u v| / (2 * (K' * C))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = |remOp hn L m u v| / 2 := by
          have hne' : K' * C ≠ 0 := ne_of_gt (mul_pos hK'pos hCpos)
          field_simp
  linarith

/-! ## Section 4b. Jet expansion, contradiction with fixed order `D₀`, and `OMA.disproof` -/

noncomputable def monoPath (r : ℕ) : SmoothPath1 :=
  ⟨fun t => t ^ r / (r.factorial : ℝ), (contDiff_id.pow r).div_const _⟩

lemma iteratedDeriv_monoPath_zero (r j : ℕ) :
    iteratedDeriv j (monoPath r).1 0 = if j = r then 1 else 0 := by
  have hfn : (monoPath r).1 = fun t : ℝ => ((r.factorial : ℝ))⁻¹ * t ^ r := by
    ext t; simp [monoPath, div_eq_inv_mul]
  rw [hfn]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
  by_cases hjr : j = r
  · subst hjr
    simp [Nat.descFactorial_self, Nat.factorial_ne_zero]
  · rw [if_neg hjr]
    rcases lt_or_gt_of_ne hjr with hlt | hgt
    · have hpos : r - j ≠ 0 := by omega
      simp [zero_pow hpos]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]

/-- Even better: the uniform order `D₀` on `[0, 1]` forces `remOp hn L m u (monoPath (D₀ + 1)) = 0`
for EVERY `m ≥ 1` and `u ∈ I_m`, immediately contradicting boundedness of
`iteratedDeriv (D₀ + 1) (thetaOp hn L (monoPath (D₀ + 1)))` on `[0, 1]`! -/
lemma not_exists_smooth_coboundary {n : ℕ} (hn : 0 < n) :
    ¬ ∃ L : SmoothPath n → ℝ, DSmooth L ∧
      ∀ (c g : SmoothPath n), InZeroGerm g.1 →
        L (pathAdd c g) - L c = cocycle hn c g := by
  rintro ⟨L, hL, hcob⟩
  obtain ⟨D₀, hD₀⟩ := remOp_eq_zero_of_flat_order hn hL hcob
  let r : ℕ := D₀ + 1
  have hvan : ∀ j ≤ D₀, iteratedDeriv j (monoPath r).1 0 = 0 := by
    intro j hj
    rw [iteratedDeriv_monoPath_zero, if_neg (by omega)]
  have htheta_eq : ∀ {m : ℕ}, 1 ≤ m → ∀ u ∈ Set.Icc (1 / ((m : ℝ) + 1)) (1 / (m : ℝ)),
      thetaOp hn L (monoPath r) u =
        ((m : ℝ) ^ 3 * (monoPath r).1 (1 / (m : ℝ))) * psi m u := by
    intro m hm u hu
    have h0 : remOp hn L m u (monoPath r) = 0 := hD₀ hm u hu (monoPath r) hvan
    dsimp [remOp] at h0
    linarith
  have hcont : Continuous (fun x => |iteratedDeriv r (thetaOp hn L (monoPath r)) x|) :=
    continuous_abs.comp
      ((thetaOp_contDiff hn hL (monoPath r)).continuous_iteratedDeriv r (nat_le_smoothTop r))
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hcont.continuousOn
  let B : ℝ := |iteratedDeriv r (thetaOp hn L (monoPath r)) x₀|
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max 1 (B * (r.factorial : ℝ)))
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    exact_mod_cast le_of_lt this
  have hmB : B * (r.factorial : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm_gt
  have hm1r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  obtain ⟨u, hu, hpsi_low⟩ := psi_iteratedDeriv_lower r hm1
  have hu01 : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_of_lt (lt_trans (by positivity) hu.1),
      le_trans (le_of_lt hu.2) (div_le_one_of_le₀ hm1r (le_of_lt hmpos))⟩
  have hupper : |iteratedDeriv r (thetaOp hn L (monoPath r)) u| ≤ B := hx₀ hu01
  have hev : thetaOp hn L (monoPath r) =ᶠ[nhds u]
      fun x => ((m : ℝ) ^ 3 * (monoPath r).1 (1 / (m : ℝ))) * psi m x := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    exact htheta_eq hm1 x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  have hval : iteratedDeriv r (thetaOp hn L (monoPath r)) u =
      ((m : ℝ) ^ 3 * (monoPath r).1 (1 / (m : ℝ))) * iteratedDeriv r (psi m) u := by
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]
  have hfac_pos : 0 < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hlower : (m : ℝ) / (r.factorial : ℝ) ≤
      |iteratedDeriv r (thetaOp hn L (monoPath r)) u| := by
    have hcoeff_nn : 0 ≤ (m : ℝ) ^ 3 * (monoPath r).1 (1 / (m : ℝ)) := by
      dsimp [monoPath]; positivity
    rw [hval, abs_mul, abs_of_nonneg hcoeff_nn]
    have hprod : (m : ℝ) / (r.factorial : ℝ) ≤
        ((m : ℝ) ^ 3 * (monoPath r).1 (1 / (m : ℝ))) * (m : ℝ) ^ (2 * r) := by
      dsimp [monoPath]
      rw [one_div_pow, one_div]
      have hsimp : (m : ℝ) ^ 3 * (((m : ℝ) ^ r)⁻¹ / (r.factorial : ℝ)) * (m : ℝ) ^ (2 * r) =
          (m : ℝ) ^ (r + 3) / (r.factorial : ℝ) := by
        have h2r : 2 * r = r + r := by omega
        have hmr_ne : (m : ℝ) ^ r ≠ 0 := ne_of_gt (pow_pos hmpos r)
        rw [h2r, pow_add]
        field_simp
        ring
      rw [hsimp]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hfac_pos)
      calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (m : ℝ) ^ (r + 3) := pow_le_pow_right₀ hm1r (by omega)
    exact le_trans hprod (mul_le_mul_of_nonneg_left hpsi_low hcoeff_nn)
  have hlt : B < (m : ℝ) / (r.factorial : ℝ) := (lt_div_iff₀ hfac_pos).mpr hmB
  linarith

end Mo295146Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295146.main) := by
  intro hmain
  have htriv := hmain 1 zero_lt_one 1 (Mo295146Proof.BundleE zero_lt_one)
    (Mo295146Proof.xiBundle zero_lt_one) (Mo295146Proof.xiBundle_isVectorBundle zero_lt_one)
  exact Mo295146Proof.not_exists_smooth_coboundary zero_lt_one
    (Mo295146Proof.exists_smooth_coboundary_of_isTrivial zero_lt_one htriv)
