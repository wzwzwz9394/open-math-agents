import OMAReductions.R_Green29_green_29_R1
import Mathlib.GroupTheory.Finiteness

-- Reduction Green29.green_29.R1.H1.R1 of step Green29.green_29.R1.H1
-- Credit: @ywb10150011

/-
# Finitely generated subgroup descent, small-set / exact-subgroup resolution, covering bounds,
  and finite vs. infinite abelian split for `Green29.green_29.R1.H1`

We prove unconditionally:
1. **Zero-loss finitely generated abelian descent** (`descent_to_closure` &
   `pushforward_from_closure`):
   Given any commutative group `G₀ : Type` and `K`-approximate subgroup `A : Finset G₀`,
   the generated subgroup `H = Subgroup.closure (A : Set G₀)` is a finitely generated
   `CommGroup`, the lifted set `A_H : Finset H` is a `K`-approximate subgroup with the
   exact same parameter `K` (trimming the covering witness `F` to `F ∩ H` without loss),
   and any `S_H : Finset H` with `S_H ^ 8 ⊆ A_H ^ 4` pushes forward injectively to `G₀`.
2. **Unconditional iterated covering & popular-shift bounds** (`card_pow_le_of_approx`,
   `exists_popular_shift`):
   Every `2 ^ m`-approximate subgroup `A` satisfies `|(A ^ (k + 1))| ≤ (2 ^ m) ^ k * |A|`
   for all `k : ℕ`, and admits `x ∈ A ^ 2` with `|A| ≤ 2 ^ m * |(A.filter fun a => x * a⁻¹ ∈ A)|`.
3. **Unconditional resolution of small sets and exact subgroups** (`solve_small_card`,
   `solve_exact_subgroup`):
   - Whenever `A.card ≤ 2 ^ m`, `S = {1}` satisfies `S ^ 8 ⊆ A ^ 4` and `|S| ≥ (2 ^ m)^(-1) * |A|`.
   - Whenever `A ^ 2 ⊆ A`, `S = A` satisfies `S ^ 8 ⊆ A ^ 4` and `|S| = |A|`.
4. **Non-strengthening dichotomy (`H1` / `H2`)**:
   Splits the remaining finitely generated commutative case (`2 ^ m < A.card`, `¬ (A ^ 2 ⊆ A)`)
   into `H1` (finite abelian groups, the Gowers–Green–Manners–Tao PFR regime) and `H2`
   (infinite finitely generated abelian groups).
-/

open scoped Pointwise BigOperators

namespace OMA.R_Green29_green_29_R1_H1_R1

-- ============================================================================
-- Section 1: Zero-loss finitely generated abelian descent
-- ============================================================================

private lemma fg_closure_finset {G : Type} [Group G] (A : Finset G) :
    Group.FG (Subgroup.closure (A : Set G)) := by
  classical
  let H := Subgroup.closure (A : Set G)
  let A_H : Finset H :=
    A.attach.map ⟨fun a => ⟨a.1, Subgroup.subset_closure a.2⟩,
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  refine ⟨⟨A_H, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  induction hx using Subgroup.closure_induction with
  | mem a ha =>
    apply Subgroup.subset_closure
    simp only [A_H, Finset.coe_map, Finset.coe_attach, Set.mem_image, Set.mem_univ,
      true_and, Subtype.exists]
    exact ⟨a, ha, Subtype.ext rfl⟩
  | one => exact Subgroup.one_mem _
  | mul a b _ _ iha ihb => exact Subgroup.mul_mem _ (iha trivial) (ihb trivial)
  | inv a _ iha => exact Subgroup.inv_mem _ (iha trivial)

private lemma descent_to_closure {G : Type} [Group G] [DecidableEq G]
    {K : ℝ} (A : Finset G) (hA : IsApproximateSubgroup K (A : Set G)) :
    let H := Subgroup.closure (A : Set G)
    let A_H : Finset H :=
      A.attach.map ⟨fun a => ⟨a.1, Subgroup.subset_closure a.2⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
    A_H.card = A.card ∧
    IsApproximateSubgroup K (A_H : Set H) ∧
    (A_H.image H.subtype = A) ∧
    (¬ (A ^ 2 ⊆ A) → ¬ (A_H ^ 2 ⊆ A_H)) := by
  classical
  intro H A_H
  have hcard : A_H.card = A.card := by
    simp [A_H]
  have himg : A_H.image H.subtype = A := by
    ext x
    simp only [A_H, Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and,
      Subgroup.coe_subtype]
    constructor
    · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, Subgroup.subset_closure hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  have hmem_iff : ∀ x : H, x ∈ A_H ↔ x.1 ∈ A := by
    intro x
    simp only [A_H, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hax⟩
      rw [← congrArg Subtype.val hax]
      exact ha
    · intro hx
      exact ⟨x.1, hx, Subtype.ext rfl⟩
  have happrox : IsApproximateSubgroup K (A_H : Set H) := by
    refine ⟨?_, ?_, ?_⟩
    · change (1 : H) ∈ A_H
      exact (hmem_iff 1).mpr hA.one_mem
    · ext x
      simp only [Set.mem_inv, Finset.mem_coe, hmem_iff, Subgroup.coe_inv]
      have hinv : x.1⁻¹ ∈ (A : Set G) ↔ x.1 ∈ (A : Set G) := by
        have := congrArg (fun S : Set G => x.1 ∈ S) hA.inv_eq_self
        simpa [Set.mem_inv] using this
      exact hinv
    · obtain ⟨F, hFcard, hFcov⟩ := hA.sq_covBySMul
      let F_H : Finset H :=
        (F.filter (fun x => x ∈ H)).attach.map
          ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
            fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      refine ⟨F_H, ?_, ?_⟩
      · have hle : F_H.card ≤ F.card := by
          simpa [F_H] using Finset.card_filter_le F (fun x => x ∈ H)
        exact (Nat.cast_le.mpr hle).trans hFcard
      · intro z hz
        rw [sq] at hz
        rcases Set.mem_mul.mp hz with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
        have hprod : (a₁.1 * a₂.1) ∈ (A : Set G) ^ 2 := by
          rw [sq]
          exact Set.mul_mem_mul ((hmem_iff a₁).mp ha₁) ((hmem_iff a₂).mp ha₂)
        have hcov := hFcov hprod
        rcases Set.mem_mul.mp hcov with ⟨x, hxF, b, hbA, hxb⟩
        have hxH : x ∈ H := by
          have hbH : b ∈ H := Subgroup.subset_closure hbA
          have h1 : x = a₁.1 * a₂.1 * b⁻¹ := by
            rw [← hxb, mul_inv_cancel_right]
          rw [h1]
          exact H.mul_mem (H.mul_mem a₁.2 a₂.2) (H.inv_mem hbH)
        have hxFH : (⟨x, hxH⟩ : H) ∈ (F_H : Set H) := by
          simp only [F_H, Finset.mem_coe, Finset.mem_map, Finset.mem_attach,
            true_and, Subtype.exists]
          exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hxH⟩, rfl⟩
        have hbAH : (⟨b, Subgroup.subset_closure hbA⟩ : H) ∈ (A_H : Set H) :=
          (hmem_iff _).mpr hbA
        refine Set.mem_mul.mpr ⟨⟨x, hxH⟩, hxFH, ⟨b, Subgroup.subset_closure hbA⟩, hbAH, ?_⟩
        exact Subtype.ext hxb
  refine ⟨hcard, happrox, himg, ?_⟩
  intro hnot hsub
  apply hnot
  rw [← himg, ← Finset.image_pow]
  exact Finset.image_subset_image hsub

private lemma pushforward_from_closure {G : Type} [Group G] [DecidableEq G]
    (A : Finset G) (S_H : Finset (Subgroup.closure (A : Set G)))
    (hsub : S_H ^ 8 ⊆
      (A.attach.map ⟨fun a => ⟨a.1, Subgroup.subset_closure a.2⟩,
        fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩) ^ 4) :
    let H := Subgroup.closure (A : Set G)
    let S := S_H.image H.subtype
    S.card = S_H.card ∧ S ^ 8 ⊆ A ^ 4 := by
  classical
  intro H S
  let A_H : Finset H :=
    A.attach.map ⟨fun a => ⟨a.1, Subgroup.subset_closure a.2⟩,
      fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
  have himgA : A_H.image H.subtype = A := by
    ext x
    simp only [A_H, Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and,
      Subgroup.coe_subtype]
    constructor
    · rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, Subgroup.subset_closure hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
  refine ⟨Finset.card_image_of_injective S_H Subtype.val_injective, ?_⟩
  calc S ^ 8
      = (S_H ^ 8).image H.subtype := (Finset.image_pow H.subtype S_H 8).symm
    _ ⊆ (A_H ^ 4).image H.subtype := Finset.image_subset_image hsub
    _ = (A_H.image H.subtype) ^ 4 := Finset.image_pow H.subtype A_H 4
    _ = A ^ 4 := by rw [himgA]

-- ============================================================================
-- Section 2: Unconditional iterated covering and popular-shift bounds
-- ============================================================================

private lemma card_pow_succ_le_of_approx {G : Type} [Group G] [DecidableEq G]
    {K : ℝ} (A : Finset G) (hA : IsApproximateSubgroup K (A : Set G)) :
    ∀ k : ℕ, ((A ^ (k + 1)).card : ℝ) ≤ K ^ k * (A.card : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := card_pow_succ_le_of_approx A hA k
    obtain ⟨F, hFcard, hFcov⟩ := hA.sq_covBySMul
    have hK0 : 0 ≤ K := le_trans (Nat.cast_nonneg _) hFcard
    have hsub : A ^ (k + 2) ⊆ F * A ^ (k + 1) := by
      intro z hz
      have hz' : z ∈ (A : Set G) ^ (k + 2) := by
        rwa [← Finset.coe_pow]
      have hpow : (A : Set G) ^ (k + 2) = (A : Set G) ^ 2 * (A : Set G) ^ k := by
        rw [← pow_add, add_comm 2 k]
      rw [hpow] at hz'
      rcases Set.mem_mul.mp hz' with ⟨u, hu, v, hv, rfl⟩
      rcases Set.mem_mul.mp (hFcov hu) with ⟨f, hf, a, ha, rfl⟩
      have hprod : a * v ∈ (A : Set G) ^ (k + 1) := by
        rw [pow_succ']
        exact Set.mul_mem_mul ha hv
      rw [← Finset.coe_pow] at hprod
      rw [mul_assoc]
      exact Finset.mul_mem_mul hf hprod
    have hcard : (A ^ (k + 2)).card ≤ F.card * (A ^ (k + 1)).card :=
      (Finset.card_le_card hsub).trans Finset.card_mul_le
    calc ((A ^ (k + 2)).card : ℝ)
        ≤ (F.card : ℝ) * ((A ^ (k + 1)).card : ℝ) := by exact_mod_cast hcard
      _ ≤ K * (K ^ k * (A.card : ℝ)) :=
          mul_le_mul hFcard ih (Nat.cast_nonneg _) hK0
      _ = K ^ (k + 1) * (A.card : ℝ) := by rw [pow_succ']; ring

private lemma exists_popular_shift {G : Type} [Group G] [DecidableEq G]
    {K : ℝ} (A : Finset G) (hA : IsApproximateSubgroup K (A : Set G)) :
    ∃ x ∈ A ^ 2, (A.card : ℝ) ≤ K * ((A.filter fun a => x * a⁻¹ ∈ A).card : ℝ) := by
  have h1 : (1 : G) ∈ A := hA.one_mem
  have hAne : A.Nonempty := ⟨1, h1⟩
  have hA2ne : (A ^ 2).Nonempty := by
    refine ⟨1 * 1, ?_⟩
    rw [sq]
    exact Finset.mul_mem_mul h1 h1
  have hsum : ∑ x ∈ A ^ 2, (A.filter fun a => x * a⁻¹ ∈ A).card = A.card * A.card := by
    have hcard_prod : (A ×ˢ A).card = A.card * A.card := Finset.card_product A A
    rw [← hcard_prod]
    have hmaps : ∀ p ∈ A ×ˢ A, p.1 * p.2 ∈ A ^ 2 := by
      intro p hp
      rw [Finset.mem_product] at hp
      rw [sq]
      exact Finset.mul_mem_mul hp.1 hp.2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.card_bij (fun a _ => (x * a⁻¹, a)) ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter] at ha
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨ha.2, ha.1⟩, by simp⟩
    · intro a₁ _ a₂ _ h
      exact congrArg Prod.snd h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      refine ⟨p.2, Finset.mem_filter.mpr ⟨hp.1.2, ?_⟩, ?_⟩
      · rw [← hp.2, mul_inv_cancel_right]
        exact hp.1.1
      · ext
        · simp [← hp.2]
        · rfl
  obtain ⟨x, hxA2, hxmax⟩ :=
    Finset.exists_max_image (A ^ 2) (fun x => (A.filter fun a => x * a⁻¹ ∈ A).card) hA2ne
  refine ⟨x, hxA2, ?_⟩
  have hle_sum : A.card * A.card ≤ (A ^ 2).card * (A.filter fun a => x * a⁻¹ ∈ A).card := by
    rw [← hsum]
    calc ∑ y ∈ A ^ 2, (A.filter fun a => y * a⁻¹ ∈ A).card
        ≤ ∑ _y ∈ A ^ 2, (A.filter fun a => x * a⁻¹ ∈ A).card :=
          Finset.sum_le_sum fun y hy => hxmax y hy
      _ = (A ^ 2).card * (A.filter fun a => x * a⁻¹ ∈ A).card := by simp
  have hA2 : ((A ^ 2).card : ℝ) ≤ K * (A.card : ℝ) := by
    simpa using card_pow_succ_le_of_approx A hA 1
  have hreal : (A.card : ℝ) * (A.card : ℝ) ≤
      ((A ^ 2).card : ℝ) * ((A.filter fun a => x * a⁻¹ ∈ A).card : ℝ) := by
    exact_mod_cast hle_sum
  have hchain : (A.card : ℝ) * (A.card : ℝ) ≤
      (K * (A.card : ℝ)) * ((A.filter fun a => x * a⁻¹ ∈ A).card : ℝ) :=
    hreal.trans (mul_le_mul_of_nonneg_right hA2 (Nat.cast_nonneg _))
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  nlinarith

-- ============================================================================
-- Section 3: Unconditional resolution of small sets and exact subgroups
-- ============================================================================

private lemma solve_small_card {G : Type} [Group G] [DecidableEq G]
    {C c : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1) (hc1 : 1 ≤ c)
    {m : ℕ} (A : Finset G)
    (h1 : (1 : G) ∈ A) (hsmall : A.card ≤ 2 ^ m) :
    ∃ S : Finset G, C * ((2 : ℝ) ^ m) ^ (-c) * (A.card : ℝ) ≤ (S.card : ℝ) ∧ S ^ 8 ⊆ A ^ 4 := by
  refine ⟨{1}, ?_, ?_⟩
  · have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hrpow : ((2 : ℝ) ^ m) ^ (-c) ≤ ((2 : ℝ) ^ m) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by linarith)
    have hA_le : (A.card : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hsmall
    have hinv : ((2 : ℝ) ^ m) ^ (-1 : ℝ) * (2 : ℝ) ^ m = 1 := by
      rw [Real.rpow_neg_one, inv_mul_cancel₀ h2m_pos.ne']
    have hstep : C * ((2 : ℝ) ^ m) ^ (-c) * (A.card : ℝ) ≤
        1 * ((2 : ℝ) ^ m) ^ (-1 : ℝ) * (2 : ℝ) ^ m := by
      have hnonneg : 0 ≤ C * ((2 : ℝ) ^ m) ^ (-c) := by positivity
      have h1' : C * ((2 : ℝ) ^ m) ^ (-c) ≤ 1 * ((2 : ℝ) ^ m) ^ (-1 : ℝ) :=
        mul_le_mul hC1 hrpow (by positivity) (by norm_num)
      exact mul_le_mul h1' hA_le (Nat.cast_nonneg _) (by positivity)
    simpa [hinv] using hstep
  · have h1_pow : ({1} : Finset G) ^ 8 = {1} := by simp
    rw [h1_pow, Finset.singleton_subset_iff]
    have h1_4 : (1 : G) ^ 4 ∈ A ^ 4 := Finset.pow_mem_pow h1
    simpa using h1_4

private lemma pow_subset_of_sq_subset {G : Type} [Group G] [DecidableEq G]
    (A : Finset G) (hsq : A ^ 2 ⊆ A) : ∀ k : ℕ, 1 ≤ k → A ^ k ⊆ A
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_subset_of_sq_subset A hsq (k + 1) (by omega)
    calc A ^ (k + 2) = A ^ (k + 1) * A := pow_succ A (k + 1)
      _ ⊆ A * A := Finset.mul_subset_mul_right ih
      _ = A ^ 2 := (sq A).symm
      _ ⊆ A := hsq

private lemma solve_exact_subgroup {G : Type} [Group G] [DecidableEq G]
    {C c : ℝ} (hC1 : C ≤ 1) (hc0 : 0 < c)
    {m : ℕ} (A : Finset G) (h1 : (1 : G) ∈ A) (hsq : A ^ 2 ⊆ A) :
    ∃ S : Finset G, C * ((2 : ℝ) ^ m) ^ (-c) * (A.card : ℝ) ≤ (S.card : ℝ) ∧ S ^ 8 ⊆ A ^ 4 := by
  refine ⟨A, ?_, ?_⟩
  · have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hrpow : ((2 : ℝ) ^ m) ^ (-c) ≤ 1 := by
      calc ((2 : ℝ) ^ m) ^ (-c) ≤ ((2 : ℝ) ^ m) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by linarith)
        _ = 1 := Real.rpow_zero _
    have hprod : C * ((2 : ℝ) ^ m) ^ (-c) ≤ 1 := by
      have := mul_le_mul hC1 hrpow (by positivity) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg A.card)
    linarith
  · have h8 : A ^ 8 ⊆ A := pow_subset_of_sq_subset A hsq 8 (by omega)
    have hA4 : A ⊆ A ^ 4 := by
      intro a ha
      have : a * (1 * (1 * 1)) ∈ A * (A * (A * A)) :=
        Finset.mul_mem_mul ha (Finset.mul_mem_mul h1 (Finset.mul_mem_mul h1 h1))
      have hpow4 : A ^ 4 = A * (A * (A * A)) := by
        simp [pow_succ']
      rw [hpow4]
      simpa using this
    exact h8.trans hA4

-- ============================================================================
-- Section 4: Non-strengthening split (finite vs. infinite finitely generated abelian)
-- ============================================================================

/-- Finite abelian case (Gowers–Green–Manners–Tao PFR regime) with nontrivial growth
`2 ^ m < A.card` and `¬ (A ^ 2 ⊆ A)`. -/
def H1 : Prop :=
  ∃ C₁ c₁ : ℝ, 0 < C₁ ∧ 0 < c₁ ∧
    ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G] (m : ℕ), 1 ≤ m →
      ∀ (A : Finset G),
        IsApproximateSubgroup ((2 : ℝ) ^ m) (A : Set G) →
        2 ^ m < A.card → ¬ (A ^ 2 ⊆ A) →
        ∃ S : Finset G,
          C₁ * ((2 : ℝ) ^ m) ^ (-c₁) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
          S ^ 8 ⊆ A ^ 4

/-- Infinite finitely generated abelian case (torsion-free / `ℤ^d` regime) with nontrivial
growth `2 ^ m < A.card` and `¬ (A ^ 2 ⊆ A)`. -/
def H2 : Prop :=
  ∃ C₂ c₂ : ℝ, 0 < C₂ ∧ 0 < c₂ ∧
    ∀ (G : Type) [CommGroup G] [Group.FG G] [Infinite G] [DecidableEq G] (m : ℕ), 1 ≤ m →
      ∀ (A : Finset G),
        IsApproximateSubgroup ((2 : ℝ) ^ m) (A : Set G) →
        2 ^ m < A.card → ¬ (A ^ 2 ⊆ A) →
        ∃ S : Finset G,
          C₂ * ((2 : ℝ) ^ m) ^ (-c₂) * (A.card : ℝ) ≤ (S.card : ℝ) ∧
          S ^ 8 ⊆ A ^ 4

-- ============================================================================
-- Section 5: Main reduction assembly
-- ============================================================================

theorem main : H1 → H2 → OMA.R_Green29_green_29_R1.H1 := by
  rintro ⟨C₁, c₁, hC₁, hc₁, h1⟩ ⟨C₂, c₂, hC₂, hc₂, h2⟩
  let C : ℝ := min 1 (min C₁ C₂)
  let c : ℝ := max 1 (max c₁ c₂)
  have hC_pos : 0 < C := lt_min zero_lt_one (lt_min hC₁ hC₂)
  have hC_le1 : C ≤ 1 := min_le_left _ _
  have hC_leC1 : C ≤ C₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hC_leC2 : C ≤ C₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc_ge1 : 1 ≤ c := le_max_left _ _
  have hc_gec1 : c₁ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hc_gec2 : c₂ ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, c, hC_pos, hc_pos, ?_⟩
  intro G₀ _ _ hcomm m hm A hA
  have h1A : (1 : G₀) ∈ A := hA.one_mem
  by_cases hsmall : A.card ≤ 2 ^ m
  · exact solve_small_card hC_pos hC_le1 hc_ge1 A h1A hsmall
  · by_cases hsq : A ^ 2 ⊆ A
    · exact solve_exact_subgroup hC_le1 hc_pos A h1A hsq
    · have hbig : 2 ^ m < A.card := Nat.lt_of_not_ge hsmall
      let H := Subgroup.closure (A : Set G₀)
      let cH : CommGroup H :=
        { (Subgroup.closure (A : Set G₀)).toGroup with
          mul_comm := fun a b => Subtype.ext (hcomm a.1 b.1) }
      have hFG : Group.FG H := fg_closure_finset A
      let A_H : Finset H :=
        A.attach.map ⟨fun a => ⟨a.1, Subgroup.subset_closure a.2⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩
      obtain ⟨hcard_eq, hA_H, _, hsq_H⟩ := descent_to_closure A hA
      have hbig_H : 2 ^ m < A_H.card := hcard_eq.symm ▸ hbig
      have hnsq_H : ¬ (A_H ^ 2 ⊆ A_H) := hsq_H hsq
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      rcases finite_or_infinite H with hfin | hinf
      · obtain ⟨S_H, hS_card, hS_pow⟩ :=
          @h1 H cH (Fintype.ofFinite H) _ m hm A_H hA_H hbig_H hnsq_H
        obtain ⟨hpush_card, hpush_pow⟩ := pushforward_from_closure A S_H hS_pow
        refine ⟨S_H.image H.subtype, ?_, hpush_pow⟩
        rw [hpush_card]
        have hrpow : ((2 : ℝ) ^ m) ^ (-c) ≤ ((2 : ℝ) ^ m) ^ (-c₁) :=
          Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by linarith)
        have hcoeff : C * ((2 : ℝ) ^ m) ^ (-c) ≤ C₁ * ((2 : ℝ) ^ m) ^ (-c₁) :=
          mul_le_mul hC_leC1 hrpow (by positivity) hC₁.le
        have hstep : C * ((2 : ℝ) ^ m) ^ (-c) * (A.card : ℝ) ≤
            C₁ * ((2 : ℝ) ^ m) ^ (-c₁) * (A_H.card : ℝ) := by
          rw [hcard_eq]
          exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
        exact hstep.trans hS_card
      · obtain ⟨S_H, hS_card, hS_pow⟩ :=
          @h2 H cH hFG hinf _ m hm A_H hA_H hbig_H hnsq_H
        obtain ⟨hpush_card, hpush_pow⟩ := pushforward_from_closure A S_H hS_pow
        refine ⟨S_H.image H.subtype, ?_, hpush_pow⟩
        rw [hpush_card]
        have hrpow : ((2 : ℝ) ^ m) ^ (-c) ≤ ((2 : ℝ) ^ m) ^ (-c₂) :=
          Real.rpow_le_rpow_of_exponent_le h2m_ge1 (by linarith)
        have hcoeff : C * ((2 : ℝ) ^ m) ^ (-c) ≤ C₂ * ((2 : ℝ) ^ m) ^ (-c₂) :=
          mul_le_mul hC_leC2 hrpow (by positivity) hC₂.le
        have hstep : C * ((2 : ℝ) ^ m) ^ (-c) * (A.card : ℝ) ≤
            C₂ * ((2 : ℝ) ^ m) ^ (-c₂) * (A_H.card : ℝ) := by
          rw [hcard_eq]
          exact mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
        exact hstep.trans hS_card

end OMA.R_Green29_green_29_R1_H1_R1
