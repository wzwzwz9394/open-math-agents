import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R3
import Mathlib

/-
# Existence of the Irving-Leather Growth Rate Limit

Proves `OMA.R_IrvingLeather_irving_leather_growth_rate_R3.H1`:
  `CauchySeq (fun n : ℕ ↦ Real.rpow (maxStableMatchings (n + 1) : ℝ) (1 / ((n : ℝ) + 1)))`

Structure:
1. Lower bound `1 ≤ maxStableMatchings n` and supermultiplicativity
   `maxStableMatchings a * maxStableMatchings b ≤ maxStableMatchings (a + b)` via block-sum profiles.
2. Elementary `Finset.sum` permutation counting lemma (Palmer-Palvolgyi) via `Real.log x ≤ x - 1`.
3. Direct zero-rotation-poset proof of `numStableMatchings p ≤ exp (4 * n)` using:
   - the 8-line Stable Pair Order Dichotomy,
   - uniform-first-element probability `1 / (d + 1)`, and
   - harmonic telescoping `log (1 + L) ≤ ∑_{d=1}^L 1/d` giving `E_π[log (1 + L)] ≤ ∑ 1/(d*(d+1)) ≤ 1`.
4. Fekete's superadditive lemma giving `Tendsto` and hence `CauchySeq`.
-/

namespace IrvingLeatherGrowthRate

open StableMarriage IrvingLeather Finset Filter Topology
open scoped Classical

/- ### Section 1: Lower bound and supermultiplicativity of `maxStableMatchings` -/

lemma one_le_maxStableMatchings (n : ℕ) : 1 ≤ maxStableMatchings n := by
  let p₀ : Profile n := ⟨fun _ => Equiv.refl (Fin n), fun _ => Equiv.refl (Fin n)⟩
  have hst : IsStable p₀ (Equiv.refl (Fin n)) := by
    intro m w ⟨hne, h1, h2⟩
    exact lt_asymm h1 h2
  have hpos : 1 ≤ numStableMatchings p₀ := by
    unfold numStableMatchings
    exact Fintype.card_pos_iff.mpr ⟨⟨Equiv.refl (Fin n), hst⟩⟩
  exact hpos.trans (Finset.le_sup (f := fun p : Profile n => numStableMatchings p) (Finset.mem_univ p₀))

private def rankLeft {a b : ℕ} (r : Equiv.Perm (Fin a)) : Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr r (Equiv.refl (Fin b))).trans finSumFinEquiv)

private def rankRight {a b : ℕ} (r : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a + b)) :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumComm (Fin a) (Fin b)).trans
      ((Equiv.sumCongr r (Equiv.refl (Fin a))).trans
        (finSumFinEquiv.trans (finCongr (Nat.add_comm b a)))))

private lemma rankLeft_inl_val {a b : ℕ} (r : Equiv.Perm (Fin a)) (x : Fin a) :
    (rankLeft (b := b) r (finSumFinEquiv (Sum.inl x))).val = (r x).val := by
  simp [rankLeft]

private lemma rankLeft_inr_val {a b : ℕ} (r : Equiv.Perm (Fin a)) (y : Fin b) :
    (rankLeft (b := b) r (finSumFinEquiv (Sum.inr y))).val = a + y.val := by
  simp [rankLeft]

private lemma rankRight_inr_val {a b : ℕ} (r : Equiv.Perm (Fin b)) (y : Fin b) :
    (rankRight (a := a) r (finSumFinEquiv (Sum.inr y))).val = (r y).val := by
  simp [rankRight]

private lemma rankRight_inl_val {a b : ℕ} (r : Equiv.Perm (Fin b)) (x : Fin a) :
    (rankRight (a := a) r (finSumFinEquiv (Sum.inl x))).val = b + x.val := by
  simp [rankRight, Nat.add_comm]

private def profileSum {a b : ℕ} (p₁ : Profile a) (p₂ : Profile b) : Profile (a + b) where
  manRank m := match finSumFinEquiv.symm m with
    | Sum.inl m₁ => rankLeft (p₁.manRank m₁)
    | Sum.inr m₂ => rankRight (p₂.manRank m₂)
  womanRank w := match finSumFinEquiv.symm w with
    | Sum.inl w₁ => rankLeft (p₁.womanRank w₁)
    | Sum.inr w₂ => rankRight (p₂.womanRank w₂)

private def matchingSum {a b : ℕ} (μ₁ : Matching a) (μ₂ : Matching b) : Matching (a + b) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr μ₁ μ₂).trans finSumFinEquiv)

private lemma isStable_matchingSum {a b : ℕ} {p₁ : Profile a} {p₂ : Profile b}
    {μ₁ : Matching a} {μ₂ : Matching b}
    (h₁ : IsStable p₁ μ₁) (h₂ : IsStable p₂ μ₂) :
    IsStable (profileSum p₁ p₂) (matchingSum μ₁ μ₂) := by
  intro m w ⟨hne, hm, hw⟩
  obtain ⟨sm, rfl⟩ := finSumFinEquiv.surjective m
  obtain ⟨sw, rfl⟩ := finSumFinEquiv.surjective w
  cases sm with
  | inl m₁ =>
    cases sw with
    | inl w₁ =>
      have hne' : μ₁ m₁ ≠ w₁ := by
        intro heq; apply hne
        simp [matchingSum, heq]
      have hm' : p₁.manRank m₁ w₁ < p₁.manRank m₁ (μ₁ m₁) := by
        change (p₁.manRank m₁ w₁).val < (p₁.manRank m₁ (μ₁ m₁)).val
        have hlt : ((profileSum p₁ p₂).manRank (finSumFinEquiv (Sum.inl m₁)) (finSumFinEquiv (Sum.inl w₁))).val <
            ((profileSum p₁ p₂).manRank (finSumFinEquiv (Sum.inl m₁))
              (matchingSum μ₁ μ₂ (finSumFinEquiv (Sum.inl m₁)))).val := hm
        have hμ : matchingSum μ₁ μ₂ (finSumFinEquiv (Sum.inl m₁)) = finSumFinEquiv (Sum.inl (μ₁ m₁)) := by
          simp [matchingSum]
        rw [hμ] at hlt
        dsimp only [profileSum] at hlt
        simp only [Equiv.symm_apply_apply] at hlt
        rwa [rankLeft_inl_val, rankLeft_inl_val] at hlt
      have hw' : p₁.womanRank w₁ m₁ < p₁.womanRank w₁ (μ₁.symm w₁) := by
        change (p₁.womanRank w₁ m₁).val < (p₁.womanRank w₁ (μ₁.symm w₁)).val
        have hlt : ((profileSum p₁ p₂).womanRank (finSumFinEquiv (Sum.inl w₁)) (finSumFinEquiv (Sum.inl m₁))).val <
            ((profileSum p₁ p₂).womanRank (finSumFinEquiv (Sum.inl w₁))
              ((matchingSum μ₁ μ₂).symm (finSumFinEquiv (Sum.inl w₁)))).val := hw
        have hμ : (matchingSum μ₁ μ₂).symm (finSumFinEquiv (Sum.inl w₁)) =
            finSumFinEquiv (Sum.inl (μ₁.symm w₁)) := by
          simp [matchingSum]
        rw [hμ] at hlt
        dsimp only [profileSum] at hlt
        simp only [Equiv.symm_apply_apply] at hlt
        rwa [rankLeft_inl_val, rankLeft_inl_val] at hlt
      exact h₁ m₁ w₁ ⟨hne', hm', hw'⟩
    | inr w₂ =>
      have hlt : ((profileSum p₁ p₂).manRank (finSumFinEquiv (Sum.inl m₁)) (finSumFinEquiv (Sum.inr w₂))).val <
          ((profileSum p₁ p₂).manRank (finSumFinEquiv (Sum.inl m₁))
            (matchingSum μ₁ μ₂ (finSumFinEquiv (Sum.inl m₁)))).val := hm
      have hμ : matchingSum μ₁ μ₂ (finSumFinEquiv (Sum.inl m₁)) = finSumFinEquiv (Sum.inl (μ₁ m₁)) := by
        simp [matchingSum]
      rw [hμ] at hlt
      simp only [profileSum, Equiv.symm_apply_apply, rankLeft_inr_val, rankLeft_inl_val] at hlt
      omega
  | inr m₂ =>
    cases sw with
    | inl w₁ =>
      have hlt : ((profileSum p₁ p₂).manRank (finSumFinEquiv (Sum.inr m₂)) (finSumFinEquiv (Sum.inl w₁))).val <
          ((profileSum p₁ p₂).manRank (finSumFinEquiv (Sum.inr m₂))
            (matchingSum μ₁ μ₂ (finSumFinEquiv (Sum.inr m₂)))).val := hm
      have hμ : matchingSum μ₁ μ₂ (finSumFinEquiv (Sum.inr m₂)) = finSumFinEquiv (Sum.inr (μ₂ m₂)) := by
        simp [matchingSum]
      rw [hμ] at hlt
      simp only [profileSum, Equiv.symm_apply_apply, rankRight_inl_val, rankRight_inr_val] at hlt
      omega
    | inr w₂ =>
      have hne' : μ₂ m₂ ≠ w₂ := by
        intro heq; apply hne
        simp [matchingSum, heq]
      have hm' : p₂.manRank m₂ w₂ < p₂.manRank m₂ (μ₂ m₂) := by
        change (p₂.manRank m₂ w₂).val < (p₂.manRank m₂ (μ₂ m₂)).val
        have hlt : ((profileSum p₁ p₂).manRank (finSumFinEquiv (Sum.inr m₂)) (finSumFinEquiv (Sum.inr w₂))).val <
            ((profileSum p₁ p₂).manRank (finSumFinEquiv (Sum.inr m₂))
              (matchingSum μ₁ μ₂ (finSumFinEquiv (Sum.inr m₂)))).val := hm
        have hμ : matchingSum μ₁ μ₂ (finSumFinEquiv (Sum.inr m₂)) = finSumFinEquiv (Sum.inr (μ₂ m₂)) := by
          simp [matchingSum]
        rw [hμ] at hlt
        dsimp only [profileSum] at hlt
        simp only [Equiv.symm_apply_apply] at hlt
        rwa [rankRight_inr_val, rankRight_inr_val] at hlt
      have hw' : p₂.womanRank w₂ m₂ < p₂.womanRank w₂ (μ₂.symm w₂) := by
        change (p₂.womanRank w₂ m₂).val < (p₂.womanRank w₂ (μ₂.symm w₂)).val
        have hlt : ((profileSum p₁ p₂).womanRank (finSumFinEquiv (Sum.inr w₂)) (finSumFinEquiv (Sum.inr m₂))).val <
            ((profileSum p₁ p₂).womanRank (finSumFinEquiv (Sum.inr w₂))
              ((matchingSum μ₁ μ₂).symm (finSumFinEquiv (Sum.inr w₂)))).val := hw
        have hμ : (matchingSum μ₁ μ₂).symm (finSumFinEquiv (Sum.inr w₂)) =
            finSumFinEquiv (Sum.inr (μ₂.symm w₂)) := by
          simp [matchingSum]
        rw [hμ] at hlt
        dsimp only [profileSum] at hlt
        simp only [Equiv.symm_apply_apply] at hlt
        rwa [rankRight_inr_val, rankRight_inr_val] at hlt
      exact h₂ m₂ w₂ ⟨hne', hm', hw'⟩

lemma maxStableMatchings_supermul (a b : ℕ) :
    maxStableMatchings a * maxStableMatchings b ≤ maxStableMatchings (a + b) := by
  have hpair : ∀ p₁ : Profile a, ∀ p₂ : Profile b,
      numStableMatchings p₁ * numStableMatchings p₂ ≤ maxStableMatchings (a + b) := by
    intro p₁ p₂
    have hcard : numStableMatchings p₁ * numStableMatchings p₂ ≤
        numStableMatchings (profileSum p₁ p₂) := by
      unfold numStableMatchings
      rw [← Fintype.card_prod]
      refine Fintype.card_le_of_injective
        (fun q : {μ₁ : Matching a // IsStable p₁ μ₁} × {μ₂ : Matching b // IsStable p₂ μ₂} =>
          ⟨matchingSum q.1.1 q.2.1, isStable_matchingSum q.1.2 q.2.2⟩) ?_
      intro ⟨⟨μ₁, _⟩, ⟨μ₂, _⟩⟩ ⟨⟨ν₁, _⟩, ⟨ν₂, _⟩⟩ heq
      have hfun := congrArg Subtype.val heq
      have h1 : μ₁ = ν₁ := by
        ext m₁
        have := Equiv.congr_fun hfun (finSumFinEquiv (Sum.inl m₁))
        simp [matchingSum] at this
        exact congrArg Fin.val this
      have h2 : μ₂ = ν₂ := by
        ext m₂
        have := Equiv.congr_fun hfun (finSumFinEquiv (Sum.inr m₂))
        simp [matchingSum] at this
        exact congrArg Fin.val this
      subst h1; subst h2; rfl
    exact hcard.trans (Finset.le_sup (f := fun p : Profile (a + b) => numStableMatchings p)
      (Finset.mem_univ (profileSum p₁ p₂)))
  unfold maxStableMatchings
  have hne_a : (Finset.univ : Finset (Profile a)).Nonempty := Finset.univ_nonempty
  have hne_b : (Finset.univ : Finset (Profile b)).Nonempty := Finset.univ_nonempty
  obtain ⟨p₁, _, hp₁⟩ := Finset.exists_mem_eq_sup Finset.univ hne_a (fun p : Profile a => numStableMatchings p)
  obtain ⟨p₂, _, hp₂⟩ := Finset.exists_mem_eq_sup Finset.univ hne_b (fun p : Profile b => numStableMatchings p)
  rw [hp₁, hp₂]
  exact hpair p₁ p₂

/- ### Section 2: Palmer-Palvolgyi permutation counting lemma -/

private lemma fiber_entropy_step {α β : Type*} (S : Finset α) (f : α → β) :
    (S.card : ℝ) * Real.log (S.card : ℝ) ≤
      (∑ b ∈ S.image f,
        ((S.filter fun x => f x = b).card : ℝ) * Real.log ((S.filter fun x => f x = b).card : ℝ)) +
      (S.card : ℝ) * Real.log ((S.image f).card : ℝ) := by
  by_cases hS : S = ∅
  · simp [hS]
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS).card_pos
  have hApos : (0 : ℝ) < ((S.image f).card : ℝ) :=
    Nat.cast_pos.mpr ((Finset.nonempty_iff_ne_empty.mpr hS).image f).card_pos
  have hsum_card : ∑ b ∈ S.image f, ((S.filter fun x => f x = b).card : ℝ) = (S.card : ℝ) := by
    norm_cast
    rw [← Finset.card_biUnion]
    · congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩⟩
    · intro b₁ _ b₂ _ hne
      exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
  have hle0 : ∑ b ∈ S.image f, ((S.filter fun x => f x = b).card : ℝ) *
      Real.log ((S.card : ℝ) / (((S.image f).card : ℝ) * ((S.filter fun x => f x = b).card : ℝ))) ≤ 0 := by
    have hterm : ∀ b ∈ S.image f,
        ((S.filter fun x => f x = b).card : ℝ) *
          Real.log ((S.card : ℝ) / (((S.image f).card : ℝ) * ((S.filter fun x => f x = b).card : ℝ))) ≤
        (S.card : ℝ) / ((S.image f).card : ℝ) - ((S.filter fun x => f x = b).card : ℝ) := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have hcb_pos : (0 : ℝ) < ((S.filter fun y => f y = f x).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
      have harg_pos : 0 < (S.card : ℝ) / (((S.image f).card : ℝ) * ((S.filter fun y => f y = f x).card : ℝ)) :=
        by positivity
      have hlog := Real.log_le_sub_one_of_pos harg_pos
      have hmul := mul_le_mul_of_nonneg_left hlog hcb_pos.le
      have heq : ((S.filter fun y => f y = f x).card : ℝ) *
          ((S.card : ℝ) / (((S.image f).card : ℝ) * ((S.filter fun y => f y = f x).card : ℝ)) - 1) =
          (S.card : ℝ) / ((S.image f).card : ℝ) - ((S.filter fun y => f y = f x).card : ℝ) := by
        field_simp [hcb_pos.ne', hApos.ne']
      linarith
    calc ∑ b ∈ S.image f, ((S.filter fun x => f x = b).card : ℝ) *
            Real.log ((S.card : ℝ) / (((S.image f).card : ℝ) * ((S.filter fun x => f x = b).card : ℝ)))
        ≤ ∑ b ∈ S.image f, ((S.card : ℝ) / ((S.image f).card : ℝ) - ((S.filter fun x => f x = b).card : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((S.image f).card : ℝ) * ((S.card : ℝ) / ((S.image f).card : ℝ)) -
            ∑ b ∈ S.image f, ((S.filter fun x => f x = b).card : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = 0 := by rw [hsum_card, mul_div_cancel₀ _ hApos.ne', sub_self]
  have hexpand : ∑ b ∈ S.image f, ((S.filter fun x => f x = b).card : ℝ) *
      Real.log ((S.card : ℝ) / (((S.image f).card : ℝ) * ((S.filter fun x => f x = b).card : ℝ))) =
      (S.card : ℝ) * Real.log (S.card : ℝ) - (S.card : ℝ) * Real.log ((S.image f).card : ℝ) -
      ∑ b ∈ S.image f, ((S.filter fun x => f x = b).card : ℝ) *
        Real.log ((S.filter fun x => f x = b).card : ℝ) := by
    have hpt : ∀ b ∈ S.image f,
        ((S.filter fun x => f x = b).card : ℝ) *
          Real.log ((S.card : ℝ) / (((S.image f).card : ℝ) * ((S.filter fun x => f x = b).card : ℝ))) =
        ((S.filter fun x => f x = b).card : ℝ) * Real.log (S.card : ℝ) -
        ((S.filter fun x => f x = b).card : ℝ) * Real.log ((S.image f).card : ℝ) -
        ((S.filter fun x => f x = b).card : ℝ) * Real.log ((S.filter fun x => f x = b).card : ℝ) := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      have hcb_pos : (0 : ℝ) < ((S.filter fun y => f y = f x).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩)
      rw [Real.log_div hSpos.ne' (mul_ne_zero hApos.ne' hcb_pos.ne'),
        Real.log_mul hApos.ne' hcb_pos.ne']
      ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hsum_card]
  linarith

noncomputable def choices {k : ℕ} {α : Type*} (S : Finset (Fin k → α))
    (π : Equiv.Perm (Fin k)) (s : Fin k → α) (i : Fin k) : ℕ :=
  ((S.filter fun t => ∀ j : Fin k, π.symm j < π.symm i → t j = s j).image (fun t => t i)).card

lemma counting_lemma_perm {k : ℕ} {α : Type*} (S : Finset (Fin k → α)) (π : Equiv.Perm (Fin k)) :
    (S.card : ℝ) * Real.log (S.card : ℝ) ≤
      ∑ s ∈ S, ∑ i : Fin k, Real.log (choices S π s i : ℝ) := by
  let fiber (r : ℕ) (s₀ : Fin k → α) : Finset (Fin k → α) :=
    S.filter fun t => ∀ j : Fin k, (π.symm j).val < r → t j = s₀ j
  have hstep : ∀ d : ℕ, d ≤ k → ∀ s₀ ∈ S,
      let r := k - d
      ((fiber r s₀).card : ℝ) * Real.log ((fiber r s₀).card : ℝ) ≤
        ∑ s ∈ fiber r s₀, ∑ i ∈ Finset.univ.filter (fun i : Fin k => r ≤ (π.symm i).val),
          Real.log (choices S π s i : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro _ s₀ hs₀
      simp only [Nat.sub_zero]
      have hsub : fiber k s₀ = {s₀} := by
        ext t
        simp only [fiber, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro ⟨_, h⟩; funext j; exact h j (π.symm j).isLt
        · rintro rfl; exact ⟨hs₀, fun _ _ => rfl⟩
      rw [hsub, Finset.card_singleton, Nat.cast_one, Real.log_one, mul_zero]
      have hempty : Finset.univ.filter (fun i : Fin k => k ≤ (π.symm i).val) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact not_le.mpr (π.symm i).isLt
      simp [hempty]
    | succ d ih =>
      intro hdk s₀ hs₀
      set r := k - (d + 1)
      have hrk : r < k := by dsimp [r]; omega
      have hr1 : k - d = r + 1 := by dsimp [r]; omega
      let i₀ : Fin k := π ⟨r, hrk⟩
      have hi₀ : (π.symm i₀).val = r := by simp [i₀]
      have hsplit_idx : Finset.univ.filter (fun i : Fin k => r ≤ (π.symm i).val) =
          insert i₀ (Finset.univ.filter (fun i : Fin k => r + 1 ≤ (π.symm i).val)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hle
          by_cases heq : (π.symm i).val = r
          · left; apply π.symm.injective; exact Fin.ext (heq.trans hi₀.symm)
          · right; omega
        · rintro (rfl | hge)
          · exact hi₀.ge
          · omega
      have hi₀_not : i₀ ∉ Finset.univ.filter (fun i : Fin k => r + 1 ≤ (π.symm i).val) := by
        simp [hi₀]
      have hch_eq : ∀ s ∈ fiber r s₀, choices S π s i₀ = ((fiber r s₀).image (fun t => t i₀)).card := by
        intro s hs
        unfold choices
        congr 2
        ext t
        simp only [fiber, Finset.mem_filter] at hs ⊢
        constructor
        · intro ⟨htS, h⟩
          refine ⟨htS, fun j hj => ?_⟩
          have hj' : π.symm j < π.symm i₀ := by change (π.symm j).val < (π.symm i₀).val; omega
          exact (h j hj').trans (hs.2 j hj)
        · intro ⟨htS, h⟩
          refine ⟨htS, fun j hj => ?_⟩
          have hj' : (π.symm j).val < r := by
            have : (π.symm j).val < (π.symm i₀).val := hj
            omega
          exact (h j hj').trans (hs.2 j hj').symm
      have hfib_eq : ∀ a ∈ (fiber r s₀).image (fun t => t i₀),
          ∀ s ∈ (fiber r s₀).filter (fun t => t i₀ = a),
            (fiber r s₀).filter (fun t => t i₀ = a) = fiber (r + 1) s := by
        intro a _ s hs
        simp only [Finset.mem_filter] at hs
        ext t
        simp only [fiber, Finset.mem_filter] at hs ⊢
        constructor
        · rintro ⟨⟨htS, hlt⟩, heq⟩
          refine ⟨htS, fun j hj => ?_⟩
          by_cases hje : (π.symm j).val = r
          · have hji : j = i₀ := π.symm.injective (Fin.ext (hje.trans hi₀.symm))
            subst hji; exact heq.trans hs.2.symm
          · exact (hlt j (by omega)).trans (hs.1.2 j (by omega)).symm
        · rintro ⟨htS, hlt⟩
          refine ⟨⟨htS, fun j hj => (hlt j (by omega)).trans (hs.1.2 j hj)⟩, ?_⟩
          have := hlt i₀ (by omega)
          exact this.trans hs.2
      have hfstep := fiber_entropy_step (fiber r s₀) (fun t => t i₀)
      have hsum_fib : ∑ a ∈ (fiber r s₀).image (fun t => t i₀),
          (((fiber r s₀).filter fun t => t i₀ = a).card : ℝ) *
            Real.log (((fiber r s₀).filter fun t => t i₀ = a).card : ℝ) ≤
          ∑ s ∈ fiber r s₀, ∑ i ∈ Finset.univ.filter (fun i : Fin k => r + 1 ≤ (π.symm i).val),
            Real.log (choices S π s i : ℝ) := by
        have hpart : ∑ s ∈ fiber r s₀, ∑ i ∈ Finset.univ.filter (fun i : Fin k => r + 1 ≤ (π.symm i).val),
            Real.log (choices S π s i : ℝ) =
            ∑ a ∈ (fiber r s₀).image (fun t => t i₀),
              ∑ s ∈ (fiber r s₀).filter (fun t => t i₀ = a),
                ∑ i ∈ Finset.univ.filter (fun i : Fin k => r + 1 ≤ (π.symm i).val),
                  Real.log (choices S π s i : ℝ) := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext s
            simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
            exact ⟨fun hs => ⟨s i₀, ⟨s, hs, rfl⟩, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
          · intro a₁ _ a₂ _ hne
            exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
        rw [hpart]
        refine Finset.sum_le_sum fun a ha => ?_
        obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp ha
        have hs₁_fib : s₁ ∈ (fiber r s₀).filter (fun t => t i₀ = s₁ i₀) :=
          Finset.mem_filter.mpr ⟨hs₁, rfl⟩
        have heq_f := hfib_eq (s₁ i₀) ha s₁ hs₁_fib
        rw [heq_f]
        have hs₁S : s₁ ∈ S := (Finset.mem_filter.mp hs₁).1
        have hih := ih (by omega) s₁ hs₁S
        simpa only [hr1] using hih
      have hsum_i0 : ∑ s ∈ fiber r s₀, Real.log (choices S π s i₀ : ℝ) =
          ((fiber r s₀).card : ℝ) * Real.log (((fiber r s₀).image (fun t => t i₀)).card : ℝ) := by
        calc ∑ s ∈ fiber r s₀, Real.log (choices S π s i₀ : ℝ)
            = ∑ _s ∈ fiber r s₀, Real.log (((fiber r s₀).image (fun t => t i₀)).card : ℝ) :=
              Finset.sum_congr rfl fun s hs => by rw [hch_eq s hs]
          _ = ((fiber r s₀).card : ℝ) * Real.log (((fiber r s₀).image (fun t => t i₀)).card : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hrhs : ∑ s ∈ fiber r s₀, ∑ i ∈ Finset.univ.filter (fun i : Fin k => r ≤ (π.symm i).val),
          Real.log (choices S π s i : ℝ) =
          ((fiber r s₀).card : ℝ) * Real.log (((fiber r s₀).image (fun t => t i₀)).card : ℝ) +
          ∑ s ∈ fiber r s₀, ∑ i ∈ Finset.univ.filter (fun i : Fin k => r + 1 ≤ (π.symm i).val),
            Real.log (choices S π s i : ℝ) := by
        rw [← hsum_i0, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hsplit_idx, Finset.sum_insert hi₀_not]
      linarith
  by_cases hS : S.Nonempty
  · obtain ⟨s₀, hs₀⟩ := hS
    have h0 := hstep k le_rfl s₀ hs₀
    simp only [Nat.sub_self] at h0
    have hfib0 : fiber 0 s₀ = S := by ext t; simp [fiber]
    have hidx0 : Finset.univ.filter (fun i : Fin k => 0 ≤ (π.symm i).val) = Finset.univ := by
      ext i; simp
    simpa only [hfib0, hidx0] using h0
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp [hS]

/- ### Section 3: Stable Pair Order Dichotomy and `numStableMatchings p ≤ exp (4 * n)` -/

lemma stable_pair_dichotomy {n : ℕ} {p : Profile n} {μ σ : Matching n}
    (hμ : IsStable p μ) (hσ : IsStable p σ) (m : Fin n) :
    p.manRank m (μ m) ≤ p.manRank m (σ m) ↔
      p.womanRank (σ m) m ≤ p.womanRank (σ m) (μ.symm (σ m)) := by
  constructor
  · intro hle
    by_contra hgt; push Not at hgt
    by_cases heq : μ m = σ m
    · have : μ.symm (σ m) = m := by rw [← heq, Equiv.symm_apply_apply]
      rw [this] at hgt
      exact lt_irrefl _ hgt
    · have hmlt : p.manRank m (μ m) < p.manRank m (σ m) :=
        lt_of_le_of_ne hle fun h => heq ((p.manRank m).injective h)
      let A : Finset (Fin n) := Finset.univ.filter fun u => p.manRank u (μ u) < p.manRank u (σ u)
      let B : Finset (Fin n) := Finset.univ.filter fun v => p.womanRank v (σ.symm v) < p.womanRank v (μ.symm v)
      have hAB : A.image μ ⊆ B := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        have hu' : p.manRank u (μ u) < p.manRank u (σ u) := (Finset.mem_filter.mp hu).2
        have hune : σ u ≠ μ u := fun h => (ne_of_lt hu') (by rw [h])
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        have hlt : p.womanRank (μ u) u < p.womanRank (μ u) (σ.symm (μ u)) := by
          have hne' : u ≠ σ.symm (μ u) := fun h => hune (by
            have h1 : σ u = σ (σ.symm (μ u)) := congrArg σ h
            simpa using h1)
          have hμsym : μ.symm (μ u) = u := Equiv.symm_apply_apply μ u
          rw [hμsym] at hge
          exact lt_of_le_of_ne hge fun h => hne' ((p.womanRank (μ u)).injective h)
        exact hσ u (μ u) ⟨hune, hu', hlt⟩
      have hBA : B.image σ.symm ⊆ A := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        have hv' : p.womanRank v (σ.symm v) < p.womanRank v (μ.symm v) := (Finset.mem_filter.mp hv).2
        have hvne : μ (σ.symm v) ≠ v := fun h => by
          have h1 : μ.symm v = σ.symm v := by
            have := congrArg μ.symm h
            simpa using this.symm
          rw [h1] at hv'
          exact lt_irrefl _ hv'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_contra hge; push Not at hge
        have hlt : p.manRank (σ.symm v) v < p.manRank (σ.symm v) (μ (σ.symm v)) := by
          rw [Equiv.apply_symm_apply] at hge
          exact lt_of_le_of_ne hge fun h => hvne ((p.manRank (σ.symm v)).injective h).symm
        exact hμ (σ.symm v) v ⟨hvne, hlt, hv'⟩
      have hcardA : A.card ≤ B.card := by
        rw [← Finset.card_image_of_injective A μ.injective]
        exact Finset.card_le_card hAB
      have hcardB : B.card ≤ A.card := by
        rw [← Finset.card_image_of_injective B σ.symm.injective]
        exact Finset.card_le_card hBA
      have hBimg : B.image σ.symm = A :=
        Finset.eq_of_subset_of_card_le hBA (by rw [Finset.card_image_of_injective B σ.symm.injective]; omega)
      have hmA : m ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩
      rw [← hBimg] at hmA
      obtain ⟨v, hvB, hv_eq⟩ := Finset.mem_image.mp hmA
      have hveq : v = σ m := by rw [← hv_eq, Equiv.apply_symm_apply]
      subst hveq
      have hspec := (Finset.mem_filter.mp hvB).2
      rw [Equiv.symm_apply_apply] at hspec
      exact lt_asymm hspec hgt
  · intro hle
    by_contra hgt; push Not at hgt
    have hne : μ m ≠ σ m := fun h => (ne_of_lt hgt) (by rw [h])
    have hne_w : m ≠ μ.symm (σ m) := fun h => hne (by
      have h1 : μ m = μ (μ.symm (σ m)) := congrArg μ h
      simpa using h1)
    have hwlt : p.womanRank (σ m) m < p.womanRank (σ m) (μ.symm (σ m)) :=
      lt_of_le_of_ne hle fun h => hne_w ((p.womanRank (σ m)).injective h)
    exact hμ m (σ m) ⟨hne, hgt, hwlt⟩

private lemma card_perm_first_eq {k : ℕ} (T : Finset (Fin k)) {x : Fin k} (hx : x ∈ T) :
    T.card * (Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ y ∈ T, π.symm x ≤ π.symm y).card =
      Fintype.card (Equiv.Perm (Fin k)) := by
  let F (z : Fin k) : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ y ∈ T, π.symm z ≤ π.symm y
  have hcard_eq : ∀ z ∈ T, (F z).card = (F x).card := by
    intro z hz
    refine Finset.card_bij (fun π _ => Equiv.swap x z * π) ?_ ?_ ?_
    · intro π hπ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
      have hπ' := (Finset.mem_filter.mp hπ).2
      change π.symm (Equiv.swap x z x) ≤ π.symm (Equiv.swap x z y)
      rw [Equiv.swap_apply_left]
      have hsw : Equiv.swap x z y ∈ T := by
        by_cases h1 : y = x
        · subst h1; rwa [Equiv.swap_apply_left]
        · by_cases h2 : y = z
          · subst h2; rwa [Equiv.swap_apply_right]
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hπ' _ hsw
    · intro π₁ _ π₂ _ heq
      exact mul_left_cancel heq
    · intro τ hτ
      refine ⟨Equiv.swap x z * τ, ?_, by simp [← mul_assoc]⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩
      have hτ' := (Finset.mem_filter.mp hτ).2
      change τ.symm (Equiv.swap x z z) ≤ τ.symm (Equiv.swap x z y)
      rw [Equiv.swap_apply_right]
      have hsw : Equiv.swap x z y ∈ T := by
        by_cases h1 : y = x
        · subst h1; rwa [Equiv.swap_apply_left]
        · by_cases h2 : y = z
          · subst h2; rwa [Equiv.swap_apply_right]
          · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hτ' _ hsw
  have hdisj : Set.PairwiseDisjoint (T : Set (Fin k)) F := by
    intro z₁ _ z₂ _ hne
    refine Finset.disjoint_filter.mpr fun π _ h1 h2 => hne ?_
    have hz₁ : z₁ ∈ T := by assumption
    have hz₂ : z₂ ∈ T := by assumption
    exact π.symm.injective (le_antisymm (h1 z₂ hz₂) (h2 z₁ hz₁))
  have hcov : T.biUnion F = Finset.univ := by
    ext π
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨z, hzT, hzmin⟩ := Finset.exists_min_image T (fun y => π.symm y) ⟨x, hx⟩
    exact ⟨z, hzT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzmin⟩⟩
  calc T.card * (F x).card
      = ∑ _z ∈ T, (F x).card := by rw [Finset.sum_const, smul_eq_mul]
    _ = ∑ z ∈ T, (F z).card := Finset.sum_congr rfl fun z hz => (hcard_eq z hz).symm
    _ = (T.biUnion F).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Equiv.Perm (Fin k)) := by rw [hcov, Finset.card_univ]

private lemma log_one_add_le_harmonic (L : ℕ) :
    Real.log (1 + (L : ℝ)) ≤ ∑ d ∈ Finset.Icc 1 L, (1 : ℝ) / (d : ℝ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : L + 1 ∉ Finset.Icc 1 L := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have h1 : (0 : ℝ) < 1 + (L : ℝ) := by positivity
    have h2 : (0 : ℝ) < (1 + ((L + 1 : ℕ) : ℝ)) / (1 + (L : ℝ)) := by positivity
    have hstep := Real.log_le_sub_one_of_pos h2
    rw [Real.log_div (by positivity) h1.ne'] at hstep
    have heq : (1 + ((L + 1 : ℕ) : ℝ)) / (1 + (L : ℝ)) - 1 = 1 / ((L + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith

private lemma sum_telescoping (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) ≤ 1 := by
  have hval : ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) = 1 - 1 / ((M : ℝ) + 1) := by
    induction M with
    | zero => simp
    | succ M ih =>
      have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      push_cast
      have h1 : (M : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (M : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
  rw [hval]
  have : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  linarith

private lemma expected_log_gap_le_one {k M : ℕ} (idx : Fin k) (v : Fin M → Fin k)
    (hv_inj : Function.Injective v) (hv_ne : ∀ i : Fin M, v i ≠ idx) :
    let L (π : Equiv.Perm (Fin k)) : ℕ :=
      ((Finset.Icc 1 M).filter fun d =>
        ∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)).card
    ∑ π : Equiv.Perm (Fin k), Real.log (1 + (L π : ℝ)) ≤
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
  intro L
  have hmono : ∀ π : Equiv.Perm (Fin k), ∀ d ∈ Finset.Icc 1 M,
      (∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)) ↔ d ≤ L π := by
    intro π d hd
    have hdc : ∀ d₁ d₂, 1 ≤ d₁ → d₁ ≤ d₂ → d₂ ≤ M →
        (∀ i : Fin M, i.val < d₂ → π.symm idx < π.symm (v i)) →
        (∀ i : Fin M, i.val < d₁ → π.symm idx < π.symm (v i)) :=
      fun _ _ _ hle _ h i hi => h i (lt_of_lt_of_le hi hle)
    let Q (d : ℕ) : Prop := ∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)
    have hfilt : (Finset.Icc 1 M).filter Q = Finset.Icc 1 (L π) := by
      have hcard_le : L π ≤ M := by
        calc L π ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
          _ = M := by simp
      have hsub : ∀ x ∈ (Finset.Icc 1 M).filter Q, Finset.Icc 1 x ⊆ (Finset.Icc 1 M).filter Q := by
        intro x hx y hy
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
        exact ⟨⟨hy.1, hy.2.trans hx.1.2⟩, hdc y x hy.1 hy.2 hx.1.2 hx.2⟩
      by_cases hne : ((Finset.Icc 1 M).filter Q).Nonempty
      · obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image _ id hne
        have heq : (Finset.Icc 1 M).filter Q = Finset.Icc 1 m := by
          refine Finset.Subset.antisymm ?_ (hsub m hm)
          intro x hx
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1, hm_max x hx⟩
        have hLm : L π = m := by dsimp [L]; rw [heq]; simp
        rw [hLm, heq]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hL0 : L π = 0 := by dsimp [L]; rw [hne]; simp
        rw [hL0, hne]; simp
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hmem : d ∈ (Finset.Icc 1 M).filter Q ↔ d ∈ Finset.Icc 1 (L π) := by rw [hfilt]
    simpa only [Finset.mem_filter, Finset.mem_Icc, hd, true_and, hd1] using hmem
  have hL_le : ∀ π, L π ≤ M := fun π =>
    (Finset.card_filter_le _ _).trans (by simp)
  have hsum_pt : ∀ π : Equiv.Perm (Fin k),
      Real.log (1 + (L π : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 M,
          if (∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)) then (1 : ℝ) / (d : ℝ) else 0 := by
    intro π
    refine (log_one_add_le_harmonic (L π)).trans_eq ?_
    rw [← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro ⟨h1, h2⟩
      have hdM : d ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨h1, h2.trans (hL_le π)⟩
      exact ⟨Finset.mem_Icc.mp hdM, (hmono π d hdM).mpr h2⟩
    · intro ⟨hdM, hQ⟩
      exact ⟨hdM.1, (hmono π d (Finset.mem_Icc.mpr hdM)).mp hQ⟩
  calc ∑ π : Equiv.Perm (Fin k), Real.log (1 + (L π : ℝ))
      ≤ ∑ π : Equiv.Perm (Fin k), ∑ d ∈ Finset.Icc 1 M,
          if (∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)) then (1 : ℝ) / (d : ℝ) else 0 :=
        Finset.sum_le_sum fun π _ => hsum_pt π
    _ = ∑ d ∈ Finset.Icc 1 M, ∑ π : Equiv.Perm (Fin k),
          if (∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)) then (1 : ℝ) / (d : ℝ) else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 M,
          ((Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
            ∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)).card : ℝ) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ d ∈ Finset.Icc 1 M,
          ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) / ((d : ℝ) + 1)) * ((1 : ℝ) / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        congr 1
        let T : Finset (Fin k) :=
          insert idx ((Finset.univ.filter fun i : Fin M => i.val < d).image v)
        have hTcard : T.card = d + 1 := by
          have hnot : idx ∉ (Finset.univ.filter fun i : Fin M => i.val < d).image v := by
            intro hm
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
            exact hv_ne i hi
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hv_inj]
          have hsub : (Finset.univ.filter fun i : Fin M => i.val < d).card = d := by
            have hdM : d ≤ M := (Finset.mem_Icc.mp hd).2
            refine (Finset.card_bij (t := (Finset.univ : Finset (Fin d)))
              (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin d))
              (fun _ _ => Finset.mem_univ _) ?_ ?_).trans (by simp)
            · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := d)) h)
            · intro j _; exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hdM⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
          rw [hsub]
        have hfeq : (Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
              ∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)) =
            (Finset.univ.filter fun π : Equiv.Perm (Fin k) => ∀ y ∈ T, π.symm idx ≤ π.symm y) := by
          ext π
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, Finset.mem_insert,
            Finset.mem_image]
          constructor
          · intro h y hy
            rcases hy with rfl | ⟨i, hi, rfl⟩
            · exact le_rfl
            · exact (h i hi).le
          · intro h i hi
            have hle := h (v i) (Or.inr ⟨i, hi, rfl⟩)
            exact lt_of_le_of_ne hle fun heq => hv_ne i (π.symm.injective heq.symm)
        have hmul := card_perm_first_eq T (Finset.mem_insert_self idx _)
        rw [hTcard, ← hfeq] at hmul
        have hmulR : ((d : ℝ) + 1) * ((Finset.univ.filter fun π : Equiv.Perm (Fin k) =>
            ∀ i : Fin M, i.val < d → π.symm idx < π.symm (v i)).card : ℝ) =
            (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
          exact_mod_cast hmul
        rw [eq_div_iff (by positivity : (d : ℝ) + 1 ≠ 0), mul_comm]
        exact hmulR
    _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) *
          ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        field_simp
    _ ≤ (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (sum_telescoping M) (Nat.cast_nonneg _)
    _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := mul_one _

private def embMatching {n : ℕ} (μ : Matching n) : Fin (2 * n) → Fin n := fun idx =>
  match finSumFinEquiv.symm (finCongr (two_mul n) idx) with
  | Sum.inl m => μ m
  | Sum.inr w => μ.symm w

private lemma embMatching_injective {n : ℕ} : Function.Injective (embMatching (n := n)) := by
  intro μ ν heq
  ext m
  have h := congrFun heq ((finCongr (two_mul n)).symm (finSumFinEquiv (Sum.inl m)))
  simp [embMatching] at h
  exact congrArg Fin.val h

private lemma expected_log_choices_man {n : ℕ} (p : Profile n)
    (S_fin : Finset (Matching n)) (hS_stab : ∀ μ ∈ S_fin, IsStable p μ)
    {μ : Matching n} (hμ : μ ∈ S_fin) (m : Fin n) :
    let idx : Fin (2 * n) := (finCongr (two_mul n)).symm (finSumFinEquiv (Sum.inl m))
    ∑ π : Equiv.Perm (Fin (2 * n)),
        Real.log (choices (S_fin.image embMatching) π (embMatching μ) idx : ℝ) ≤
      2 * (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by
  intro idx
  let R_m : Finset (Fin n) := (S_fin.image fun σ => σ m).image (p.manRank m)
  let r : ℕ := R_m.card
  let ord : Fin r ↪o Fin n := R_m.orderEmbOfFin rfl
  let w : Fin r → Fin n := fun j => (p.manRank m).symm (ord j)
  have hw_rank : ∀ j : Fin r, p.manRank m (w j) = ord j := fun j => Equiv.apply_symm_apply _ _
  have hw_mem : ∀ j : Fin r, ∃ σ ∈ S_fin, σ m = w j := by
    intro j
    have hmem : ord j ∈ R_m := Finset.orderEmbOfFin_mem R_m rfl j
    obtain ⟨w', hw', hreq⟩ := Finset.mem_image.mp hmem
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hw'
    refine ⟨σ, hσ, ?_⟩
    dsimp [w]; rw [← hreq, Equiv.symm_apply_apply]
  have hw_inj : Function.Injective w := fun j₁ j₂ h =>
    ord.injective ((p.manRank m).symm.injective h)
  have hμm_mem : p.manRank m (μ m) ∈ R_m :=
    Finset.mem_image.mpr ⟨μ m, Finset.mem_image.mpr ⟨μ, hμ, rfl⟩, rfl⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin r, ord t₀ = p.manRank m (μ m) := by
    have hrange : Set.range ord = (R_m : Set (Fin n)) := Finset.range_orderEmbOfFin R_m rfl
    have : p.manRank m (μ m) ∈ Set.range ord := by rw [hrange]; exact hμm_mem
    exact this
  have hwt₀ : w t₀ = μ m := by dsimp [w]; rw [ht₀, Equiv.symm_apply_apply]
  let idxW (j : Fin r) : Fin (2 * n) := (finCongr (two_mul n)).symm (finSumFinEquiv (Sum.inr (w j)))
  have hidxW_ne : ∀ j : Fin r, idxW j ≠ idx := by
    intro j h
    have h1 := congrArg (fun x => finSumFinEquiv.symm (finCongr (two_mul n) x)) h
    dsimp only [idxW, idx] at h1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at h1
    cases h1
  have hidxW_inj : Function.Injective idxW := by
    intro j₁ j₂ h
    have h1 := congrArg (fun x => finSumFinEquiv.symm (finCongr (two_mul n) x)) h
    dsimp only [idxW] at h1
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at h1
    exact hw_inj (Sum.inr.inj h1)
  let ML : ℕ := t₀.val
  let MR : ℕ := r - 1 - t₀.val
  let vL : Fin ML → Fin (2 * n) := fun i => idxW ⟨t₀.val - (i.val + 1), by omega⟩
  let vR : Fin MR → Fin (2 * n) := fun i => idxW ⟨t₀.val + i.val, by omega⟩
  have hvL_inj : Function.Injective vL := fun i₁ i₂ h => by
    have h1 := congrArg Fin.val (hidxW_inj h)
    dsimp only at h1
    have hi1 : i₁.val < t₀.val := i₁.isLt
    have hi2 : i₂.val < t₀.val := i₂.isLt
    exact Fin.ext (by omega)
  have hvR_inj : Function.Injective vR := fun i₁ i₂ h => by
    have h1 := congrArg Fin.val (hidxW_inj h)
    dsimp only at h1
    exact Fin.ext (by omega)
  let LL (π : Equiv.Perm (Fin (2 * n))) : ℕ :=
    ((Finset.Icc 1 ML).filter fun d => ∀ i : Fin ML, i.val < d → π.symm idx < π.symm (vL i)).card
  let LR (π : Equiv.Perm (Fin (2 * n))) : ℕ :=
    ((Finset.Icc 1 MR).filter fun d => ∀ i : Fin MR, i.val < d → π.symm idx < π.symm (vR i)).card
  have hch_bound : ∀ π : Equiv.Perm (Fin (2 * n)),
      choices (S_fin.image embMatching) π (embMatching μ) idx ≤ (1 + LL π) * (1 + LR π) := by
    intro π
    have hLL_le : LL π ≤ ML := (Finset.card_filter_le _ _).trans (by simp)
    have hLR_le : LR π ≤ MR := (Finset.card_filter_le _ _).trans (by simp)
    have hsub : ((S_fin.image embMatching).filter fun t =>
          ∀ j : Fin (2 * n), π.symm j < π.symm idx → t j = embMatching μ j).image (fun t => t idx) ⊆
        (Finset.Icc (t₀.val - LL π) (t₀.val + LR π)).image
          (fun k => if hk : k < r then w ⟨k, hk⟩ else μ m) := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ht_img, hagree⟩ := Finset.mem_filter.mp ht
      obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp ht_img
      have hνm_mem : p.manRank m (ν m) ∈ R_m :=
        Finset.mem_image.mpr ⟨ν m, Finset.mem_image.mpr ⟨ν, hν, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : Fin r, ord k = p.manRank m (ν m) := by
        have hrange : Set.range ord = (R_m : Set (Fin n)) := Finset.range_orderEmbOfFin R_m rfl
        have : p.manRank m (ν m) ∈ Set.range ord := by rw [hrange]; exact hνm_mem
        exact this
      have hwk : w k = ν m := by dsimp [w]; rw [hk, Equiv.symm_apply_apply]
      have hdich : ∀ j : Fin r, π.symm (idxW j) < π.symm idx → (t₀ ≤ j ↔ k ≤ j) := by
        intro j hjlt
        obtain ⟨σ, hσ, hσm⟩ := hw_mem j
        have hw_eq : ν.symm (w j) = μ.symm (w j) := by
          have h1 := hagree (idxW j) hjlt
          dsimp only [embMatching, idxW] at h1
          rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1
          exact h1
        have h1 := stable_pair_dichotomy (hS_stab μ hμ) (hS_stab σ hσ) m
        have h2 := stable_pair_dichotomy (hS_stab ν hν) (hS_stab σ hσ) m
        rw [hσm, hw_eq] at h2
        rw [hσm] at h1
        have h3 : p.manRank m (μ m) ≤ p.manRank m (w j) ↔ p.manRank m (ν m) ≤ p.manRank m (w j) :=
          h1.trans h2.symm
        rw [← hwt₀, ← hwk, hw_rank, hw_rank, hw_rank] at h3
        simpa only [ord.le_iff_le] using h3
      have hk_lo : t₀.val - LL π ≤ k.val := by
        by_contra hlt; push Not at hlt
        have hLL_lt : LL π < ML := by dsimp [ML]; omega
        let d := LL π + 1
        have hd_mem : d ∈ Finset.Icc 1 ML := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hnotQ : ¬ (∀ i : Fin ML, i.val < d → π.symm idx < π.symm (vL i)) := by
          intro hQ
          have hsubQ : Finset.Icc 1 d ⊆
              (Finset.Icc 1 ML).filter (fun d' => ∀ i : Fin ML, i.val < d' → π.symm idx < π.symm (vL i)) := by
            intro d' hd'
            simp only [Finset.mem_Icc] at hd'
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd'.1, hd'.2.trans (by omega)⟩,
              fun i hi => hQ i (lt_of_lt_of_le hi hd'.2)⟩
          have hc := Finset.card_le_card hsubQ
          simp only [Nat.card_Icc] at hc
          change d ≤ LL π at hc
          omega
        push Not at hnotQ
        obtain ⟨i, hi_lt, hi_le⟩ := hnotQ
        let j : Fin r := ⟨t₀.val - (i.val + 1), by omega⟩
        have hjlt : π.symm (idxW j) < π.symm idx :=
          lt_of_le_of_ne hi_le fun heq => hidxW_ne j (π.symm.injective heq)
        have hiff := hdich j hjlt
        have hkj : k ≤ j := by change k.val ≤ t₀.val - (i.val + 1); omega
        have ht0j : t₀ ≤ j := hiff.mpr hkj
        change t₀.val ≤ t₀.val - (i.val + 1) at ht0j
        omega
      have hk_hi : k.val ≤ t₀.val + LR π := by
        by_contra hgt; push Not at hgt
        have hLR_lt : LR π < MR := by dsimp [MR]; omega
        let d := LR π + 1
        have hnotQ : ¬ (∀ i : Fin MR, i.val < d → π.symm idx < π.symm (vR i)) := by
          intro hQ
          have hsubQ : Finset.Icc 1 d ⊆
              (Finset.Icc 1 MR).filter (fun d' => ∀ i : Fin MR, i.val < d' → π.symm idx < π.symm (vR i)) := by
            intro d' hd'
            simp only [Finset.mem_Icc] at hd'
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd'.1, hd'.2.trans (by omega)⟩,
              fun i hi => hQ i (lt_of_lt_of_le hi hd'.2)⟩
          have hc := Finset.card_le_card hsubQ
          simp only [Nat.card_Icc] at hc
          change d ≤ LR π at hc
          omega
        push Not at hnotQ
        obtain ⟨i, hi_lt, hi_le⟩ := hnotQ
        let j : Fin r := ⟨t₀.val + i.val, by omega⟩
        have hjlt : π.symm (idxW j) < π.symm idx :=
          lt_of_le_of_ne hi_le fun heq => hidxW_ne j (π.symm.injective heq)
        have hiff := hdich j hjlt
        have ht0j : t₀ ≤ j := by change t₀.val ≤ t₀.val + i.val; omega
        have hkj : k ≤ j := hiff.mp ht0j
        change k.val ≤ t₀.val + i.val at hkj
        omega
      refine Finset.mem_image.mpr ⟨k.val, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ?_⟩
      simp only [k.isLt, dite_true, hwk, embMatching, idx, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]
    calc choices (S_fin.image embMatching) π (embMatching μ) idx
        ≤ ((Finset.Icc (t₀.val - LL π) (t₀.val + LR π)).image
            (fun k => if hk : k < r then w ⟨k, hk⟩ else μ m)).card := by
          unfold choices; convert Finset.card_le_card hsub
      _ ≤ (Finset.Icc (t₀.val - LL π) (t₀.val + LR π)).card := Finset.card_image_le
      _ = t₀.val + LR π + 1 - (t₀.val - LL π) := Nat.card_Icc _ _
      _ ≤ 1 + LL π + LR π := by omega
      _ ≤ (1 + LL π) * (1 + LR π) := by nlinarith
  have hlog_pt : ∀ π : Equiv.Perm (Fin (2 * n)),
      Real.log (choices (S_fin.image embMatching) π (embMatching μ) idx : ℝ) ≤
        Real.log (1 + (LL π : ℝ)) + Real.log (1 + (LR π : ℝ)) := by
    intro π
    have hch_pos : (0 : ℝ) < (choices (S_fin.image embMatching) π (embMatching μ) idx : ℝ) := by
      unfold choices
      refine Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨embMatching μ idx, ?_⟩)
      simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨embMatching μ, ⟨⟨μ, hμ, rfl⟩, fun _ _ => rfl⟩, rfl⟩
    have hleR : (choices (S_fin.image embMatching) π (embMatching μ) idx : ℝ) ≤
        (1 + (LL π : ℝ)) * (1 + (LR π : ℝ)) := by exact_mod_cast hch_bound π
    calc Real.log (choices (S_fin.image embMatching) π (embMatching μ) idx : ℝ)
        ≤ Real.log ((1 + (LL π : ℝ)) * (1 + (LR π : ℝ))) := Real.log_le_log hch_pos hleR
      _ = Real.log (1 + (LL π : ℝ)) + Real.log (1 + (LR π : ℝ)) :=
          Real.log_mul (by positivity) (by positivity)
  have hL_bd := expected_log_gap_le_one idx vL hvL_inj (fun i => hidxW_ne _)
  have hR_bd := expected_log_gap_le_one idx vR hvR_inj (fun i => hidxW_ne _)
  calc ∑ π : Equiv.Perm (Fin (2 * n)),
          Real.log (choices (S_fin.image embMatching) π (embMatching μ) idx : ℝ)
      ≤ ∑ π : Equiv.Perm (Fin (2 * n)), (Real.log (1 + (LL π : ℝ)) + Real.log (1 + (LR π : ℝ))) :=
        Finset.sum_le_sum fun π _ => hlog_pt π
    _ = (∑ π, Real.log (1 + (LL π : ℝ))) + (∑ π, Real.log (1 + (LR π : ℝ))) :=
        Finset.sum_add_distrib
    _ ≤ (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) + (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) :=
        add_le_add hL_bd hR_bd
    _ = 2 * (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by ring

private def profileSwap {n : ℕ} (p : Profile n) : Profile n := ⟨p.womanRank, p.manRank⟩

private lemma isStable_swap_iff {n : ℕ} (p : Profile n) (μ : Matching n) :
    IsStable (profileSwap p) μ.symm ↔ IsStable p μ := by
  constructor
  · intro h m w ⟨hne, hm, hw⟩
    have hne' : μ.symm w ≠ m := fun heq => hne (by rw [← heq, Equiv.apply_symm_apply])
    exact h w m ⟨hne', hw, by dsimp [profileSwap]; simpa using hm⟩
  · intro h w m ⟨hne, hw, hm⟩
    have hne' : μ m ≠ w := fun heq => hne (by rw [← heq, Equiv.symm_apply_apply])
    exact h m w ⟨hne', by dsimp [profileSwap] at hm; simpa using hm, hw⟩

private def swapIdx {n : ℕ} : Equiv.Perm (Fin (2 * n)) :=
  (finCongr (two_mul n)).trans
    (finSumFinEquiv.symm.trans
      ((Equiv.sumComm (Fin n) (Fin n)).trans
        (finSumFinEquiv.trans (finCongr (two_mul n)).symm)))

private lemma swapIdx_symm {n : ℕ} (j : Fin (2 * n)) : swapIdx.symm j = swapIdx j := by
  dsimp [swapIdx]

private lemma embMatching_symm {n : ℕ} (μ : Matching n) (j : Fin (2 * n)) :
    embMatching μ.symm j = embMatching μ (swapIdx j) := by
  have h : finSumFinEquiv.symm (finCongr (two_mul n) (swapIdx j)) =
      Equiv.sumComm (Fin n) (Fin n) (finSumFinEquiv.symm (finCongr (two_mul n) j)) := by
    dsimp only [swapIdx]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  dsimp only [embMatching]
  rw [h]
  cases finSumFinEquiv.symm (finCongr (two_mul n) j) <;> rfl

private lemma expected_log_choices_woman {n : ℕ} (p : Profile n)
    (S_fin : Finset (Matching n)) (hS_stab : ∀ μ ∈ S_fin, IsStable p μ)
    {μ : Matching n} (hμ : μ ∈ S_fin) (w : Fin n) :
    let idx : Fin (2 * n) := (finCongr (two_mul n)).symm (finSumFinEquiv (Sum.inr w))
    ∑ π : Equiv.Perm (Fin (2 * n)),
        Real.log (choices (S_fin.image embMatching) π (embMatching μ) idx : ℝ) ≤
      2 * (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by
  intro idx
  let S_sw : Finset (Matching n) := S_fin.image Equiv.symm
  have hS_sw : ∀ ν ∈ S_sw, IsStable (profileSwap p) ν := by
    intro ν hν
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hν
    exact (isStable_swap_iff p σ).mpr (hS_stab σ hσ)
  have hμ_sw : μ.symm ∈ S_sw := Finset.mem_image.mpr ⟨μ, hμ, rfl⟩
  let idx' : Fin (2 * n) := (finCongr (two_mul n)).symm (finSumFinEquiv (Sum.inl w))
  have hsw_idx : swapIdx idx' = idx := by
    dsimp [swapIdx, idx', idx]; simp
  have hman := expected_log_choices_man (profileSwap p) S_sw hS_sw hμ_sw w
  have hsum_eq : ∑ π : Equiv.Perm (Fin (2 * n)),
        Real.log (choices (S_fin.image embMatching) π (embMatching μ) idx : ℝ) =
      ∑ π : Equiv.Perm (Fin (2 * n)),
        Real.log (choices (S_sw.image embMatching) π (embMatching μ.symm) idx' : ℝ) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (swapIdx (n := n))) _ _ fun π => ?_
    congr 2
    unfold choices
    have hch : ((S_fin.image embMatching).filter fun t =>
          ∀ j : Fin (2 * n), π.symm j < π.symm idx → t j = embMatching μ j).image
          (fun t => t idx) =
        ((S_sw.image embMatching).filter fun t =>
          ∀ j : Fin (2 * n),
            (Equiv.mulLeft (swapIdx (n := n)) π).symm j <
              (Equiv.mulLeft (swapIdx (n := n)) π).symm idx' →
            t j = embMatching μ.symm j).image
          (fun t => t idx') := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, S_sw]
      constructor
      · rintro ⟨_, ⟨⟨ν, hν, rfl⟩, hagree⟩, rfl⟩
        refine ⟨embMatching ν.symm, ⟨⟨ν.symm, ⟨ν, hν, rfl⟩, rfl⟩, ?_⟩, ?_⟩
        · intro j hj
          rw [embMatching_symm, embMatching_symm]
          apply hagree (swapIdx j)
          have h1 : π.symm (swapIdx.symm j) < π.symm (swapIdx.symm idx') := hj
          rw [swapIdx_symm, swapIdx_symm, hsw_idx] at h1
          exact h1
        · rw [embMatching_symm, hsw_idx]
      · rintro ⟨_, ⟨⟨_, ⟨ν, hν, rfl⟩, rfl⟩, hagree⟩, rfl⟩
        refine ⟨embMatching ν, ⟨⟨ν, hν, rfl⟩, ?_⟩, ?_⟩
        · intro j hj
          have hj' : (Equiv.mulLeft (swapIdx (n := n)) π).symm (swapIdx j) <
              (Equiv.mulLeft (swapIdx (n := n)) π).symm idx' := by
            change π.symm (swapIdx.symm (swapIdx j)) < π.symm (swapIdx.symm idx')
            rw [Equiv.symm_apply_apply, swapIdx_symm, hsw_idx]
            exact hj
          have h2 := hagree (swapIdx j) hj'
          rw [embMatching_symm, embMatching_symm] at h2
          have hsw2 : swapIdx (swapIdx j) = j := by rw [← swapIdx_symm, Equiv.symm_apply_apply]
          rwa [hsw2] at h2
        · rw [embMatching_symm, hsw_idx]
    convert congrArg Finset.card hch
  rw [hsum_eq]
  exact hman

lemma log_numStableMatchings_le (n : ℕ) (p : Profile n) :
    Real.log (numStableMatchings p : ℝ) ≤ 4 * (n : ℝ) := by
  let S_fin : Finset (Matching n) := Finset.univ.filter (IsStable p)
  have hS_card : S_fin.card = numStableMatchings p := by
    unfold numStableMatchings
    rw [Fintype.card_subtype]
  rw [← hS_card]
  by_cases hS : S_fin.card = 0
  · rw [hS, Nat.cast_zero, Real.log_zero]; positivity
  have hSpos : (0 : ℝ) < (S_fin.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
  let S_emb : Finset (Fin (2 * n) → Fin n) := S_fin.image embMatching
  have hS_emb_card : S_emb.card = S_fin.card :=
    Finset.card_image_of_injective S_fin embMatching_injective
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have havg : (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) *
      ((S_fin.card : ℝ) * Real.log (S_fin.card : ℝ)) ≤
      (S_fin.card : ℝ) * (4 * (n : ℝ) * (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)) := by
    calc (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) *
            ((S_fin.card : ℝ) * Real.log (S_fin.card : ℝ))
        = ∑ _π : Equiv.Perm (Fin (2 * n)), (S_emb.card : ℝ) * Real.log (S_emb.card : ℝ) := by
          rw [hS_emb_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ π : Equiv.Perm (Fin (2 * n)),
            ∑ s ∈ S_emb, ∑ i : Fin (2 * n), Real.log (choices S_emb π s i : ℝ) :=
          Finset.sum_le_sum fun π _ => counting_lemma_perm S_emb π
      _ = ∑ s ∈ S_emb, ∑ i : Fin (2 * n),
            ∑ π : Equiv.Perm (Fin (2 * n)), Real.log (choices S_emb π s i : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ ≤ ∑ _s ∈ S_emb, ∑ _i : Fin (2 * n), 2 * (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by
          refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun i _ => ?_
          obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hs
          have hS_stab : ∀ σ ∈ S_fin, IsStable p σ := fun σ hσ => (Finset.mem_filter.mp hσ).2
          rcases hcase : finSumFinEquiv.symm (finCongr (two_mul n) i) with m | w
          · have hi : i = (finCongr (two_mul n)).symm (finSumFinEquiv (Sum.inl m)) := by
              rw [← hcase, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
            rw [hi]
            exact expected_log_choices_man p S_fin hS_stab hμ m
          · have hi : i = (finCongr (two_mul n)).symm (finSumFinEquiv (Sum.inr w)) := by
              rw [← hcase, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
            rw [hi]
            exact expected_log_choices_woman p S_fin hS_stab hμ w
      _ = (S_fin.card : ℝ) * (4 * (n : ℝ) * (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hS_emb_card]
          push_cast; ring
  have hmul_pos : 0 < (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) * (S_fin.card : ℝ) :=
    mul_pos hperm_pos hSpos
  nlinarith

lemma log_maxStableMatchings_le (n : ℕ) :
    Real.log (maxStableMatchings n : ℝ) ≤ 4 * (n : ℝ) := by
  unfold maxStableMatchings
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Profile n))
    Finset.univ_nonempty (fun p : Profile n => numStableMatchings p)
  rw [hp]
  exact log_numStableMatchings_le n p

/- ### Section 4: Fekete's superadditive lemma -/

lemma tendsto_superadditive {f : ℕ → ℝ} (hnn : ∀ n, 1 ≤ n → 0 ≤ f n)
    (hadd : ∀ a b, 1 ≤ a → 1 ≤ b → f a + f b ≤ f (a + b))
    {C : ℝ} (hbd : ∀ n, 1 ≤ n → f n ≤ C * (n : ℝ)) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => f (n + 1) / ((n : ℝ) + 1)) atTop (𝓝 L) := by
  let S : Set ℝ := {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = f m / (m : ℝ)}
  have hSne : S.Nonempty := ⟨f 1 / (1 : ℕ), 1, le_rfl, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨C, ?_⟩
    rintro x ⟨m, hm, rfl⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    exact (div_le_iff₀ hm_pos).mpr (hbd m hm)
  set L : ℝ := sSup S
  have hle_L : ∀ m : ℕ, 1 ≤ m → f m / (m : ℝ) ≤ L := fun m hm =>
    le_csSup hSbdd ⟨m, hm, rfl⟩
  have hmul : ∀ m q : ℕ, 1 ≤ m → 1 ≤ q → (q : ℝ) * f m ≤ f (q * m) := by
    intro m q hm hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih =>
      have h1 := hadd (q * m) m (Nat.mul_pos hq hm) hm
      have heq : q * m + m = (q + 1) * m := by ring
      rw [heq] at h1
      push_cast; linarith
  refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  have hlt : L - ε / 2 < L := by linarith
  obtain ⟨x, ⟨m, hm, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hSne hlt
  have hfm_nonneg : 0 ≤ f m := hnn m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hC_ge : f m / (m : ℝ) ≤ C := (div_le_iff₀ hm_pos).mpr (hbd m hm)
  have hC_nn : 0 ≤ C := (div_nonneg hfm_nonneg hm_pos.le).trans hC_ge
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (m : ℝ) * (C + 1) / ε)
  refine ⟨max (2 * m) N, fun n hn => ?_⟩
  have hn2m : 2 * m ≤ n := (le_max_left _ _).trans hn
  have hnN : N ≤ n := (le_max_right _ _).trans hn
  have hup : f (n + 1) / ((n : ℝ) + 1) ≤ L := by
    have := hle_L (n + 1) (Nat.succ_pos n)
    simpa [Nat.cast_add, Nat.cast_one] using this
  let q : ℕ := (n + 1) / m - 1
  let r : ℕ := (n + 1) % m + m
  have hdiv_ge2 : 2 ≤ (n + 1) / m := by
    rw [Nat.le_div_iff_mul_le hm]; omega
  have hq1 : 1 ≤ q := by dsimp [q]; omega
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hr_lt : r < 2 * m := by
    have := Nat.mod_lt (n + 1) hm
    dsimp [r]; omega
  have hdecomp : q * m + r = n + 1 := by
    have hdm : m * ((n + 1) / m) + (n + 1) % m = n + 1 := Nat.div_add_mod (n + 1) m
    have hqm : q * m + m = m * ((n + 1) / m) := by
      dsimp [q]
      have : ((n + 1) / m - 1 + 1) * m = ((n + 1) / m) * m := by
        rw [Nat.sub_add_cancel (by omega)]
      linarith
    dsimp [r]; omega
  have hf_ge : (q : ℝ) * f m ≤ f (n + 1) := by
    have h1 := hadd (q * m) r (Nat.mul_pos hq1 hm) hr1
    rw [hdecomp] at h1
    have h2 := hmul m q hm hq1
    have h3 := hnn r hr1
    linarith
  have hq_real : ((n : ℝ) + 1) - 2 * (m : ℝ) ≤ (q : ℝ) * (m : ℝ) := by
    have hdecompR : (q : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hdecomp
    have hrR : (r : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hr_lt
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlow1 : (1 - 2 * (m : ℝ) / ((n : ℝ) + 1)) * (f m / (m : ℝ)) ≤ f (n + 1) / ((n : ℝ) + 1) := by
    have hstep1 : (((n : ℝ) + 1 - 2 * (m : ℝ)) / ((n : ℝ) + 1)) * (f m / (m : ℝ)) ≤
        ((q : ℝ) * f m) / ((n : ℝ) + 1) := by
      have h1 : (((n : ℝ) + 1 - 2 * (m : ℝ)) / ((n : ℝ) + 1)) * (f m / (m : ℝ)) =
          (((n : ℝ) + 1 - 2 * (m : ℝ)) / (m : ℝ)) * (f m / ((n : ℝ) + 1)) := by ring
      have h2 : ((q : ℝ) * f m) / ((n : ℝ) + 1) = (q : ℝ) * (f m / ((n : ℝ) + 1)) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hfm_nonneg hn1_pos.le)
      exact (div_le_iff₀ hm_pos).mpr hq_real
    have hstep2 : ((q : ℝ) * f m) / ((n : ℝ) + 1) ≤ f (n + 1) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right hf_ge hn1_pos.le
    have heq : 1 - 2 * (m : ℝ) / ((n : ℝ) + 1) = ((n : ℝ) + 1 - 2 * (m : ℝ)) / ((n : ℝ) + 1) := by
      field_simp [hn1_pos.ne']
    rw [heq]
    exact hstep1.trans hstep2
  have herr : (2 * (m : ℝ) / ((n : ℝ) + 1)) * (f m / (m : ℝ)) < ε / 2 := by
    have hN_lt : 4 * (m : ℝ) * (C + 1) / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
      linarith
    have hmul1 : 4 * (m : ℝ) * (C + 1) < ((n : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).mp hN_lt
    have h1 : 2 * (m : ℝ) * (f m / (m : ℝ)) ≤ 2 * (m : ℝ) * (C + 1) := by
      refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 * (m : ℝ) / ((n : ℝ) + 1)) * (f m / (m : ℝ)) =
        (2 * (m : ℝ) * (f m / (m : ℝ))) / ((n : ℝ) + 1) := by ring
    rw [h2, div_lt_iff₀ hn1_pos]
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end IrvingLeatherGrowthRate

open IrvingLeatherGrowthRate IrvingLeather Filter Topology

theorem OMA.solution : OMA.R_IrvingLeather_irving_leather_growth_rate_R3.H1 := by
  let f : ℕ → ℝ := fun n => Real.log (maxStableMatchings n : ℝ)
  have hnn : ∀ n, 1 ≤ n → 0 ≤ f n := fun n _ =>
    Real.log_nonneg (by exact_mod_cast one_le_maxStableMatchings n)
  have hadd : ∀ a b, 1 ≤ a → 1 ≤ b → f a + f b ≤ f (a + b) := by
    intro a b _ _
    have ha : (0 : ℝ) < (maxStableMatchings a : ℝ) := Nat.cast_pos.mpr (one_le_maxStableMatchings a)
    have hb : (0 : ℝ) < (maxStableMatchings b : ℝ) := Nat.cast_pos.mpr (one_le_maxStableMatchings b)
    dsimp [f]
    rw [← Real.log_mul ha.ne' hb.ne']
    refine Real.log_le_log (mul_pos ha hb) ?_
    exact_mod_cast maxStableMatchings_supermul a b
  have hbd : ∀ n, 1 ≤ n → f n ≤ 4 * (n : ℝ) := fun n _ => log_maxStableMatchings_le n
  obtain ⟨L, hL⟩ := tendsto_superadditive hnn hadd hbd
  have hexp : Tendsto (fun n : ℕ => Real.exp (f (n + 1) / ((n : ℝ) + 1))) atTop (𝓝 (Real.exp L)) :=
    (Real.continuous_exp.continuousAt.tendsto).comp hL
  have heq : (fun n : ℕ => Real.rpow (maxStableMatchings (n + 1) : ℝ) (1 / ((n : ℝ) + 1))) =
      fun n : ℕ => Real.exp (f (n + 1) / ((n : ℝ) + 1)) := by
    funext n
    have hpos : (0 : ℝ) < (maxStableMatchings (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_maxStableMatchings (n + 1))
    change (maxStableMatchings (n + 1) : ℝ) ^ (1 / ((n : ℝ) + 1)) = Real.exp (f (n + 1) / ((n : ℝ) + 1))
    rw [Real.rpow_def_of_pos hpos]
    dsimp [f]
    ring_nf
  unfold OMA.R_IrvingLeather_irving_leather_growth_rate_R3.H1
  rw [heq]
  exact hexp.cauchySeq
