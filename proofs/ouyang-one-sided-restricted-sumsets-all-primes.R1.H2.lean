import OMAReductions.R_ouyang_one_sided_restricted_sumsets_all_primes_R1

-- Step ouyang-one-sided-restricted-sumsets-all-primes.R1.H2: hypothesis H2 of reduction ouyang-one-sided-restricted-sumsets-all-primes.R1
-- Credit: @ksepehr
-- H2 := ∀ p : ℕ, p.Prime → ∀ A B : Finset (ZMod p), A.Nonempty → B.Nonempty →     B.card ≤ A.card → A.card + 2 * B.card ≤ p →     ∀ f : B → A, 4 ≤ (Finset.univ.image fun b : B => ((f b : A) : ZMod p)).card →       (A.card : ℤ) + B.card - 3 ≤ ((restrictedSumset A B f).card : ℤ)

-- SPDX-License-Identifier: Apache-2.0
-- Sepehr Karimi directed the research. OpenAI Codex (GPT-6.3 Astra) developed
-- the new arguments and their Lean formalization.
--
-- M. Ouyang, Conjecture 1.13, https://arxiv.org/abs/2503.09121v3.
-- The crossing formulation appears in Left to Solve note 3053318 and
-- https://github.com/Govindest/ouyang-restricted-sumsets/blob/v0.1.0/manuscript.tex#L67-L82
-- A failure report on the root problem suggested the Dyson transform.
-- The endpoint argument draws on the window method in MathLab v0.1.0,
-- https://github.com/Govindest/ouyang-restricted-sumsets/blob/v0.1.0/BOUNDED_HOLE_PROOF.md
-- The integer step adapts finite Kneser and the Ruzsa diameter argument in
-- the Bedert formalization. Other adapted Lean proofs include Pollard
-- (PR 367784), three-variable AM-GM (PR 176474), and the elementary Taylor
-- estimates (Valentinhse, PR 49838). The sources are marked in place.

/- Proof guide.

A counterexample gives three sets whose cardinalities add up to p+4.
Each column meets the third set at most once. Dyson minimization and an
energy comparison reduce the problem to SmallTriple. The proof then uses
the restriction on each column in two different ways.

* N_weighted bounds the number of representations at a displacement by
  counting boundary points, followed by Pollard's inequality.
* no_jointLift uses the integer inverse theorem and a count at the ends of
  intervals. A violation of a joint Fourier bound would yield just such
  a lift of the columns and the rows with at most one crossing.

The two estimates constrain an autocorrelation and a symmetrized triple
count. Signals.by_variance, Signals.by_line and Signals.by_growth give
incompatible inequalities for their moments and level sets. The final
parameter selection uses a finite cover of four real cubes, valid
simultaneously for every prime. See no_signal_of_coverage for the logical
connection, and Cells.coverage for the kernel-checked subdivisions. -/

open Finset
open scoped Pointwise

namespace Ouyang

variable {p : ℕ}

/-- Points with no predecessor at distance d within the set. -/
def deficit (A : Finset (ZMod p)) (d : ZMod p) : ℕ :=
  (A.filter fun x => x - d ∉ A).card

def D (A B C : Finset (ZMod p)) (d : ZMod p) : ℕ :=
  deficit A d + deficit B d + deficit C d

def N (A B C : Finset (ZMod p)) (d : ZMod p) : ℕ :=
  ∑ t ∈ B, (A.filter fun x => x + t - d ∈ C).card

def Capped (A B C : Finset (ZMod p)) : Prop :=
  ∀ t ∈ B, (A.filter fun x => x + t ∈ C).card ≤ 1

namespace ShiftPollard

open scoped Classical

-- Pollard's inequality and its auxiliary lemmas by ywb10150011, from PR #367784.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L13-L14 (via LTS Wiki)
def repr {p : ℕ} (U V : Finset (ZMod p)) (t : ZMod p) : ℕ :=
  (U.filter fun u => t - u ∈ V).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L16-L27 (via LTS Wiki)
lemma repr_comm {p : ℕ} (U V : Finset (ZMod p)) (t : ZMod p) :
    repr U V t = repr V U t := by
  unfold repr
  refine Finset.card_bij (fun u _ => t - u) ?_ ?_ ?_
  · intro u hu
    rw [mem_filter] at hu ⊢
    exact ⟨hu.2, by simpa using hu.1⟩
  · intro u₁ _ u₂ _ h
    exact sub_right_injective h
  · intro v hv
    rw [mem_filter] at hv
    exact ⟨t - v, mem_filter.mpr ⟨hv.2, by simpa using hv.1⟩, by abel⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L29-L31 (via LTS Wiki)
lemma repr_le_left {p : ℕ} (U V : Finset (ZMod p)) (t : ZMod p) :
    repr U V t ≤ U.card :=
  Finset.card_filter_le _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L33-L35 (via LTS Wiki)
lemma repr_le_right {p : ℕ} (U V : Finset (ZMod p)) (t : ZMod p) :
    repr U V t ≤ V.card := by
  rw [repr_comm]; exact repr_le_left V U t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L37-L49 (via LTS Wiki)
lemma sum_repr {p : ℕ} [NeZero p] (U V : Finset (ZMod p)) :
    ∑ t : ZMod p, repr U V t = U.card * V.card := by
  unfold repr
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ u ∈ U, (∑ t : ZMod p, if t - u ∈ V then (1 : ℕ) else 0) = V.card := by
    intro u _
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun t _ => t - u) ?_ ?_ ?_
    · intro t ht; exact (mem_filter.mp ht).2
    · intro t₁ _ t₂ _ h; exact sub_left_injective h
    · intro v hv; exact ⟨v + u, mem_filter.mpr ⟨mem_univ _, by simpa using hv⟩, by abel⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L51-L108 (via LTS Wiki)
lemma repr_dyson_partition {p : ℕ} (U V : Finset (ZMod p)) (e t : ZMod p) :
    let U₁ := U.filter fun u => u + e ∈ V
    let U₂ := U.filter fun u => u + e ∉ V
    let V₁ := V ∪ U.image (· + e)
    let V₂ := V.filter fun v => v - e ∉ U
    repr U V t = repr U₁ V₁ t + repr U₂ V₂ t := by
  intro U₁ U₂ V₁ V₂
  unfold repr
  have hU_split : U.filter (fun u => t - u ∈ V) =
      U₁.filter (fun u => t - u ∈ V) ∪ U₂.filter (fun u => t - u ∈ V) := by
    ext u; simp only [mem_union, mem_filter, U₁, U₂]; tauto
  have hU_disj : Disjoint (U₁.filter fun u => t - u ∈ V) (U₂.filter fun u => t - u ∈ V) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter, U₁, U₂] at h1 h2; exact h2.1.2 h1.1.2
  have hV1_split : U₁.filter (fun u => t - u ∈ V₁) =
      U₁.filter (fun u => t - u ∈ V) ∪ U₁.filter (fun u => t - u ∉ V ∧ t - u ∈ U.image (· + e)) := by
    ext u; simp only [mem_union, mem_filter, V₁]; tauto
  have hV1_disj : Disjoint (U₁.filter fun u => t - u ∈ V)
      (U₁.filter fun u => t - u ∉ V ∧ t - u ∈ U.image (· + e)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter] at h1 h2; exact h2.2.1 h1.2
  have hU2_split : U₂.filter (fun u => t - u ∈ V) =
      U₂.filter (fun u => t - u ∈ V₂) ∪ U₂.filter (fun u => t - u ∈ V ∧ t - u - e ∈ U) := by
    ext u; simp only [mem_union, mem_filter, V₂]; tauto
  have hU2_disj : Disjoint (U₂.filter fun u => t - u ∈ V₂)
      (U₂.filter fun u => t - u ∈ V ∧ t - u - e ∈ U) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [mem_filter, V₂] at h1 h2; exact h1.2.2 h2.2.2
  have hbij : (U₁.filter fun u => t - u ∉ V ∧ t - u ∈ U.image (· + e)).card =
      (U₂.filter fun u => t - u ∈ V ∧ t - u - e ∈ U).card := by
    refine Finset.card_bij (fun u _ => t - u - e) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_image, U₁, U₂] at hu ⊢
      rcases hu with ⟨⟨huU, hueV⟩, hnotV, ⟨w, hwU, hwe⟩⟩
      have hwu : t - u - e = w := by rw [← hwe]; abel
      refine ⟨⟨hwu ▸ hwU, ?_⟩, ?_, ?_⟩
      · simpa [sub_add_cancel] using hnotV
      · have hte : t - (t - u - e) = u + e := by abel
        rwa [hte]
      · have hte : t - (t - u - e) - e = u := by abel
        rwa [hte]
    · intro u₁ _ u₂ _ h
      have h1 : t - u₁ = t - u₂ := by
        have := congrArg (· + e) h; simpa [sub_add_cancel] using this
      exact sub_right_injective h1
    · intro w hw
      simp only [mem_filter, mem_image, U₁, U₂] at hw ⊢
      rcases hw with ⟨⟨hwU, hweV⟩, htwV, htwU⟩
      refine ⟨t - w - e, ⟨⟨htwU, ?_⟩, ?_, ⟨w, hwU, ?_⟩⟩, ?_⟩
      · simpa [sub_add_cancel] using htwV
      · have hte : t - (t - w - e) = w + e := by abel
        rwa [hte]
      · abel
      · abel
  rw [hU_split, Finset.card_union_of_disjoint hU_disj,
    hV1_split, Finset.card_union_of_disjoint hV1_disj,
    hU2_split, Finset.card_union_of_disjoint hU2_disj, hbij]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L110-L157 (via LTS Wiki)
lemma dyson_cards {p : ℕ} (U V : Finset (ZMod p)) (e : ZMod p) :
    let U₁ := U.filter fun u => u + e ∈ V
    let U₂ := U.filter fun u => u + e ∉ V
    let V₁ := V ∪ U.image (· + e)
    let V₂ := V.filter fun v => v - e ∉ U
    U₁.card + U₂.card = U.card ∧
    V₁.card = V.card + U₂.card ∧
    V₂.card + U₁.card = V.card := by
  intro U₁ U₂ V₁ V₂
  have hU : U₁.card + U₂.card = U.card := by
    have hd : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hd]
    congr 1; ext u; simp only [mem_union, mem_filter, U₁, U₂]; tauto
  have hV1 : V₁.card = V.card + U₂.card := by
    have hEq : V₁ = V ∪ U₂.image (· + e) := by
      ext x; simp only [mem_union, mem_image, mem_filter, V₁, U₂]
      constructor
      · rintro (hx | ⟨u, hu, rfl⟩)
        · exact Or.inl hx
        · by_cases h : u + e ∈ V
          · exact Or.inl h
          · exact Or.inr ⟨u, ⟨hu, h⟩, rfl⟩
      · rintro (hx | ⟨u, ⟨hu, _⟩, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨u, hu, rfl⟩
    have hd : Disjoint V (U₂.image (· + e)) := by
      rw [Finset.disjoint_left]; intro x hxV hxI
      rcases mem_image.mp hxI with ⟨u, hu, rfl⟩
      exact (mem_filter.mp hu).2 hxV
    rw [hEq, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (add_left_injective e)]
  have hV2 : V₂.card + U₁.card = V.card := by
    have hV2_other : (V.filter fun v => v - e ∈ U).card = U₁.card := by
      refine Finset.card_bij (fun v _ => v - e) ?_ ?_ ?_
      · intro v hv
        rcases mem_filter.mp hv with ⟨hvV, hvU⟩
        exact mem_filter.mpr ⟨hvU, by simpa [sub_add_cancel] using hvV⟩
      · intro v₁ _ v₂ _ h; exact sub_left_injective h
      · intro u hu
        rcases mem_filter.mp hu with ⟨huU, hueV⟩
        exact ⟨u + e, mem_filter.mpr ⟨hueV, by simpa using huU⟩, by abel⟩
    have hd : Disjoint V₂ (V.filter fun v => v - e ∈ U) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
    rw [← hV2_other, ← Finset.card_union_of_disjoint hd]
    congr 1; ext v; simp only [mem_union, mem_filter, V₂]; tauto
  exact ⟨hU, hV1, hV2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L159-L205 (via LTS Wiki)
lemma exists_dyson_shift {p : ℕ} [NeZero p] (hp : p.Prime)
    {U V : Finset (ZMod p)} (hU : 1 < U.card) (hVne : V.Nonempty) (hVtop : V ≠ Finset.univ) :
    ∃ e : ZMod p, 1 ≤ (U.filter fun u => u + e ∈ V).card ∧
      (U.filter fun u => u + e ∈ V).card < U.card := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u₀, hu₀, u₁, hu₁, hune⟩ := Finset.one_lt_card.mp hU
  obtain ⟨v₀, hv₀⟩ := hVne
  have hnotall : ∃ w : ZMod p, w ∉ V := by
    by_contra! hall
    exact hVtop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨w₀, hw₀⟩ := hnotall
  let d : ZMod p := u₁ - u₀
  have hd : d ≠ 0 := sub_ne_zero.mpr hune.symm
  -- Since ZMod p is a field, (w₀ - v₀) / d = (k : ZMod p) for some k < p
  let m : ZMod p := (w₀ - v₀) * d⁻¹
  have hm_eq : v₀ + (m.val : ZMod p) * d = w₀ := by
    rw [ZMod.natCast_zmod_val]
    simp [m, mul_assoc, inv_mul_cancel₀ hd]
  -- Find smallest j < m.val such that v₀ + j * d ∈ V and v₀ + (j + 1) * d ∉ V
  have hex : ∃ j : ℕ, v₀ + (j : ZMod p) * d ∉ V := ⟨m.val, hm_eq.symm ▸ hw₀⟩
  let j₀ := Nat.find hex
  have hj₀_not : v₀ + (j₀ : ZMod p) * d ∉ V := Nat.find_spec hex
  have hj₀_pos : 0 < j₀ := by
    by_contra! h0
    have : j₀ = 0 := by omega
    rw [this] at hj₀_not
    simp [hv₀] at hj₀_not
  have hj₀_prev : v₀ + ((j₀ - 1 : ℕ) : ZMod p) * d ∈ V := by
    by_contra hnot
    exact Nat.find_min hex (by omega : j₀ - 1 < j₀) hnot
  let e : ZMod p := v₀ + ((j₀ - 1 : ℕ) : ZMod p) * d - u₀
  refine ⟨e, ?_, ?_⟩
  · refine Finset.card_pos.mpr ⟨u₀, mem_filter.mpr ⟨hu₀, ?_⟩⟩
    simpa [e] using hj₀_prev
  · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
    intro heq
    have hmem : u₁ ∈ U.filter (fun u => u + e ∈ V) := heq.symm ▸ hu₁
    have h1 : u₁ + e ∈ V := (mem_filter.mp hmem).2
    have hstep : u₁ + e = v₀ + (j₀ : ZMod p) * d := by
      have hjcast : ((j₀ : ℕ) : ZMod p) = ((j₀ - 1 : ℕ) : ZMod p) + 1 := by
        have h := congrArg (Nat.cast (R := ZMod p)) (Nat.sub_add_cancel hj₀_pos).symm
        simpa [Nat.cast_add] using h
      rw [hjcast]
      dsimp only [e, d]
      ring
    rw [hstep] at h1
    exact hj₀_not h1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L207-L303 (via LTS Wiki)
lemma pollard_aux {p : ℕ} [NeZero p] (hp : p.Prime) :
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, ∀ U V : Finset (ZMod p),
      U.card = m → k ≤ U.card → k ≤ V.card →
      k * min p (U.card + V.card - k) ≤ ∑ t : ZMod p, min (repr U V t) k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ihk =>
    intro hk m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro U V hUm hUk hVk
      by_cases hswap : V.card < U.card
      · have hcomm : (∑ t : ZMod p, min (repr U V t) k) = ∑ t : ZMod p, min (repr V U t) k :=
          Finset.sum_congr rfl fun t _ => by rw [repr_comm]
        rw [hcomm, add_comm U.card V.card]
        exact ihm V.card (by omega) V U rfl hVk hUk
      · push Not at hswap
        by_cases hbase : U.card = k
        · have hmin : ∀ t : ZMod p, min (repr U V t) k = repr U V t := fun t =>
            Nat.min_eq_left (hbase ▸ repr_le_left U V t)
          simp_rw [hmin]
          rw [sum_repr, hbase]
          have hle : min p (k + V.card - k) ≤ V.card := by
            have := Nat.min_le_right p (k + V.card - k); omega
          exact Nat.mul_le_mul_left k hle
        · by_cases hVtop : V = Finset.univ
          · have hrep : ∀ t : ZMod p, repr U V t = U.card := by
              intro t; unfold repr; simp [hVtop]
            have hmin : ∀ t : ZMod p, min (repr U V t) k = k := fun t => by
              rw [hrep t]; exact Nat.min_eq_right hUk
            simp_rw [hmin]
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
            exact Nat.mul_le_mul_right k (Nat.min_le_left _ _)
          · have hU1 : 1 < U.card := by omega
            have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨e, hU1_pos, hU1_lt⟩ := exists_dyson_shift hp hU1 hVne hVtop
            let U₁ := U.filter fun u => u + e ∈ V
            let U₂ := U.filter fun u => u + e ∉ V
            let V₁ := V ∪ U.image (· + e)
            let V₂ := V.filter fun v => v - e ∉ U
            obtain ⟨hcU, hcV1, hcV2⟩ := dyson_cards U V e
            change U₁.card + U₂.card = U.card at hcU
            change V₁.card = V.card + U₂.card at hcV1
            change V₂.card + U₁.card = V.card at hcV2
            have hU1_pos' : 1 ≤ U₁.card := hU1_pos
            have hU1_lt' : U₁.card < U.card := hU1_lt
            have hpart : ∀ t : ZMod p, repr U V t = repr U₁ V₁ t + repr U₂ V₂ t :=
              repr_dyson_partition U V e
            by_cases hge : k ≤ U₁.card
            · have hsum_le : ∑ t : ZMod p, min (repr U₁ V₁ t) k ≤
                  ∑ t : ZMod p, min (repr U V t) k := by
                refine Finset.sum_le_sum fun t _ => ?_
                have : repr U₁ V₁ t ≤ repr U V t := by rw [hpart t]; omega
                omega
              have hih := ihm U₁.card (by omega) U₁ V₁ rfl hge (by omega)
              have hcards : U₁.card + V₁.card = U.card + V.card := by omega
              rw [hcards] at hih
              exact hih.trans hsum_le
            · push Not at hge
              set r := U₁.card
              have hpoint : ∀ t : ZMod p,
                  min (repr U₁ V₁ t) r + min (repr U₂ V₂ t) (k - r) ≤ min (repr U V t) k := by
                intro t; rw [hpart t]; omega
              have hsum1 : ∑ t : ZMod p, min (repr U₁ V₁ t) r = r * V₁.card := by
                have hmin1 : ∀ t : ZMod p, min (repr U₁ V₁ t) r = repr U₁ V₁ t := fun t =>
                  Nat.min_eq_left (repr_le_left U₁ V₁ t)
                simp_rw [hmin1]
                exact sum_repr U₁ V₁
              have hih2 := ihk (k - r) (by omega) (by omega) U₂.card U₂ V₂ rfl (by omega) (by omega)
              have hV1_le_p : V₁.card ≤ p := by
                have := Finset.card_le_univ V₁; rwa [ZMod.card] at this
              have hmin2 : min p (U₂.card + V₂.card - (k - r)) = U.card + V.card - k - r := by
                have h1 : U₂.card + V₂.card - (k - r) = U.card + V.card - k - r := by omega
                rw [h1]
                exact Nat.min_eq_right (by omega)
              rw [hmin2] at hih2
              have htot : k * min p (U.card + V.card - k) ≤
                  r * V₁.card + (k - r) * (U.card + V.card - k - r) := by
                have hle : min p (U.card + V.card - k) ≤ U.card + V.card - k := Nat.min_le_right _ _
                have hmul := Nat.mul_le_mul_left k hle
                have hV1_eq : V₁.card = U.card + V.card - r := by omega
                rw [hV1_eq]
                have hkey : k * (U.card + V.card - k) ≤
                    r * (U.card + V.card - r) + (k - r) * (U.card + V.card - k - r) := by
                  zify [show k ≤ U.card + V.card by omega, show r ≤ U.card + V.card by omega,
                    show r ≤ k by omega, show r ≤ U.card + V.card - k by omega]
                  nlinarith
                exact hmul.trans hkey
              calc
                k * min p (U.card + V.card - k)
                  ≤ r * V₁.card + (k - r) * (U.card + V.card - k - r) := htot
                _ ≤ (∑ t : ZMod p, min (repr U₁ V₁ t) r) +
                    (∑ t : ZMod p, min (repr U₂ V₂ t) (k - r)) := by
                  rw [hsum1]; exact Nat.add_le_add_left hih2 _
                _ = ∑ t : ZMod p, (min (repr U₁ V₁ t) r + min (repr U₂ V₂ t) (k - r)) :=
                  (Finset.sum_add_distrib).symm
                _ ≤ ∑ t : ZMod p, min (repr U V t) k := Finset.sum_le_sum fun t _ => hpoint t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f874f76f2cdb5cbafe074ed0b2e14965ee0b8c45/proofs/Green58.green_58.R2.H1.lean#L305-L308 (via LTS Wiki)
lemma pollard {p : ℕ} [NeZero p] (hp : p.Prime) (U V : Finset (ZMod p)) (k : ℕ)
    (hk : 1 ≤ k) (hU : k ≤ U.card) (hV : k ≤ V.card) :
    k * min p (U.card + V.card - k) ≤ ∑ t : ZMod p, min (repr U V t) k :=
  pollard_aux hp k hk U.card U V rfl hU hV

end ShiftPollard

lemma deficit_split (A : Finset (ZMod p)) (d : ZMod p) :
    (A.filter fun x => x - d ∈ A).card + deficit A d = A.card :=
  A.card_filter_add_card_filter_not (fun x => x - d ∈ A)

@[simp] lemma deficit_zero (A : Finset (ZMod p)) : deficit A 0 = 0 := by
  have h := deficit_split A 0
  simp at h
  exact h

lemma deficit_neg (A : Finset (ZMod p)) (d : ZMod p) : deficit A (-d) = deficit A d := by
  have h₁ := (ShiftPollard.dyson_cards A A d).1
  have h₂ := (ShiftPollard.dyson_cards A A d).2.2
  simp only [deficit, sub_neg_eq_add]
  omega

lemma deficit_add_le (A : Finset (ZMod p)) (d e : ZMod p) :
    deficit A (d + e) ≤ deficit A d + deficit A e := by
  let L := A.filter fun x => x - (d + e) ∉ A
  have h₁ : (L.filter fun x => x - d ∈ A).card ≤ deficit A e := by
    refine card_le_card_of_injOn (fun x => x - d) ?_ ?_
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxL, hxd⟩
      refine mem_filter.mpr ⟨hxd, ?_⟩
      change x - d - e ∉ A
      rw [show x - d - e = x - (d + e) by abel]
      exact (mem_filter.mp hxL).2
    · intro x _ y _ h
      exact sub_left_injective h
  have h₂ : (L.filter fun x => x - d ∉ A).card ≤ deficit A d := by
    apply card_le_card
    intro x hx
    rcases mem_filter.mp hx with ⟨hxL, hxd⟩
    exact mem_filter.mpr ⟨(mem_filter.mp hxL).1, hxd⟩
  have h := L.card_filter_add_card_filter_not (fun x => x - d ∈ A)
  change L.card ≤ _
  omega

lemma deficit_le_min [NeZero p] (A : Finset (ZMod p)) (d : ZMod p) :
    deficit A d ≤ min A.card (p - A.card) := by
  refine le_min (card_filter_le _ _) ?_
  have h : deficit A d ≤ Aᶜ.card := by
    refine card_le_card_of_injOn (fun x => x - d) ?_ ?_
    · intro x hx
      exact mem_compl.mpr (mem_filter.mp hx).2
    · intro x _ y _ h
      exact sub_left_injective h
  rwa [card_compl, ZMod.card] at h

lemma deficit_closed (A : Finset (ZMod p)) (d : ZMod p) (h : deficit A d = 0) :
    ∀ x ∈ A, x - d ∈ A := by
  intro x hx
  by_contra hn
  have hpos : 0 < deficit A d := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩
  omega

lemma one_le_deficit [Fact p.Prime] (A : Finset (ZMod p)) (d : ZMod p)
    (hd : d ≠ 0) (hA : 0 < A.card) (hproper : A.card < p) : 1 ≤ deficit A d := by
  by_contra! h
  have hclosed := deficit_closed A d (by omega)
  have hsub : A + ({-d, 0} : Finset (ZMod p)) ⊆ A := by
    intro y hy
    rcases mem_add.mp hy with ⟨x, hx, t, ht, rfl⟩
    rcases mem_insert.mp ht with rfl | ht
    · simpa only [sub_eq_add_neg] using hclosed x hx
    · rw [mem_singleton.mp ht, add_zero]
      exact hx
  have hne : ({-d, 0} : Finset (ZMod p)).Nonempty := ⟨-d, mem_insert_self _ _⟩
  have hcd := (ZMod.cauchy_davenport (Fact.out : p.Prime)
    (card_pos.mp hA) hne).trans (card_le_card hsub)
  have htwo : ({-d, 0} : Finset (ZMod p)).card = 2 := by simp [hd]
  omega

@[simp] lemma D_zero (A B C : Finset (ZMod p)) : D A B C 0 = 0 := by
  simp [D]

lemma D_neg (A B C : Finset (ZMod p)) (d : ZMod p) : D A B C (-d) = D A B C d := by
  simp only [D, deficit_neg]

lemma D_add_le (A B C : Finset (ZMod p)) (d e : ZMod p) :
    D A B C (d + e) ≤ D A B C d + D A B C e := by
  unfold D
  have := deficit_add_le A d e
  have := deficit_add_le B d e
  have := deficit_add_le C d e
  omega

lemma D_le [NeZero p] (A B C : Finset (ZMod p)) (d : ZMod p) :
    D A B C d ≤ min A.card (p - A.card) + min B.card (p - B.card) +
      min C.card (p - C.card) :=
  Nat.add_le_add (Nat.add_le_add (deficit_le_min A d) (deficit_le_min B d))
    (deficit_le_min C d)

lemma four_le_D [Fact p.Prime] (A B C : Finset (ZMod p)) (d : ZMod p) (hd : d ≠ 0)
    (hcap : Capped A B C) (hcard : A.card + B.card + C.card = p + 4)
    (hA : 4 ≤ A.card) (hB : 4 ≤ B.card) (hC : 4 ≤ C.card) : 4 ≤ D A B C d := by
  let L := A.filter fun x => x - d ∈ A
  let R := C.filter fun x => x - d ∈ C
  have hL : L.card + deficit A d = A.card := deficit_split A d
  have hR : R.card + deficit C d = C.card := deficit_split C d
  have hdisj : Disjoint (L + B) R := by
    rw [disjoint_left]
    intro z hz hzR
    rcases mem_add.mp hz with ⟨x, hx, t, ht, rfl⟩
    rcases mem_filter.mp hx with ⟨hxA, hxd⟩
    rcases mem_filter.mp hzR with ⟨hzC, hzd⟩
    have hsub : x - d + t ∈ C := by
      rw [show x - d + t = x + t - d by abel]
      exact hzd
    have heq : x - d = x := card_le_one_iff.mp (hcap t ht)
      (mem_filter.mpr ⟨hxd, hsub⟩) (mem_filter.mpr ⟨hxA, hzC⟩)
    exact hd (by simpa using heq)
  have hbound := card_le_univ ((L + B) ∪ R)
  rw [card_union_of_disjoint hdisj, ZMod.card] at hbound
  have hdef := one_le_deficit B d hd (by omega) (by omega)
  unfold D
  by_cases hLp : 0 < L.card
  · have hcd := ZMod.cauchy_davenport (Fact.out : p.Prime)
      (card_pos.mp hLp) (show B.Nonempty from card_pos.mp (by omega))
    omega
  · omega

/-- Additive triples counted first by their second summand. -/
def triples (U V W : Finset (ZMod p)) : ℕ :=
  ∑ t ∈ V, (U.filter fun x => x + t ∈ W).card

lemma triples_eq_sum_repr (U V W : Finset (ZMod p)) :
    triples U V W = ∑ z ∈ W, ShiftPollard.repr U V z := by
  unfold triples ShiftPollard.repr
  simp_rw [card_filter]
  rw [sum_comm, sum_comm (s := W)]
  refine sum_congr rfl ?_
  intro x _
  rw [← card_filter, ← card_filter]
  refine card_bij (fun t _ => x + t) ?_ ?_ ?_
  · intro t ht
    rcases mem_filter.mp ht with ⟨htV, hxt⟩
    refine mem_filter.mpr ⟨hxt, ?_⟩
    rw [show x + t - x = t by abel]
    exact htV
  · intro t _ s _ h
    exact add_left_cancel h
  · intro z hz
    rcases mem_filter.mp hz with ⟨hzW, hzx⟩
    have heq : x + (z - x) = z := by abel
    exact ⟨z - x, mem_filter.mpr ⟨hzx, heq.symm ▸ hzW⟩, heq⟩

lemma triples_le_min [NeZero p] (U V W : Finset (ZMod p)) :
    triples U V W ≤ min (U.card * V.card) (min (U.card * W.card) (V.card * W.card)) := by
  rw [triples_eq_sum_repr]
  refine le_min ?_ (le_min ?_ ?_)
  · rw [← ShiftPollard.sum_repr]
    exact sum_le_univ_sum_of_nonneg fun z => Nat.zero_le _
  · simpa only [smul_eq_mul, Nat.mul_comm W.card] using
      sum_le_card_nsmul W (ShiftPollard.repr U V) U.card
        (fun z _ => ShiftPollard.repr_le_left U V z)
  · simpa only [smul_eq_mul, Nat.mul_comm W.card] using
      sum_le_card_nsmul W (ShiftPollard.repr U V) V.card
        (fun z _ => ShiftPollard.repr_le_right U V z)

/-- Truncating the representation function bounds its mass away from the target. -/
lemma triples_truncate [Fact p.Prime] (U V W : Finset (ZMod p)) (s : ℕ)
    (hsU : s ≤ U.card) (hsV : s ≤ V.card) (hUV : U.card + V.card ≤ p) :
    triples U V W + s * (U.card + V.card - s) ≤ U.card * V.card + s * W.card := by
  by_cases hs : s = 0
  · simpa only [hs, zero_mul, add_zero] using
      (le_min_iff.mp (triples_le_min U V W)).1
  let r := ShiftPollard.repr U V
  let f := fun z => min (r z) s
  have hpoll : s * (U.card + V.card - s) ≤ ∑ z : ZMod p, f z := by
    have h := ShiftPollard.pollard (Fact.out : p.Prime) U V s (by omega) hsU hsV
    rw [Nat.min_eq_right (show U.card + V.card - s ≤ p by omega)] at h
    exact h
  have htarget : ∑ z ∈ W, f z ≤ s * W.card := by
    simpa only [smul_eq_mul, Nat.mul_comm W.card] using
      sum_le_card_nsmul W f s (fun z _ => Nat.min_le_right (r z) s)
  have hout : ∑ z ∈ Wᶜ, f z ≤ ∑ z ∈ Wᶜ, r z :=
    sum_le_sum (fun z _ => Nat.min_le_left (r z) s)
  have hr : triples U V W + ∑ z ∈ Wᶜ, r z = U.card * V.card := by
    rw [triples_eq_sum_repr, sum_add_sum_compl, ShiftPollard.sum_repr]
  rw [← sum_add_sum_compl W f] at hpoll
  omega

/-- The pair products and the Pollard bound can be used without sorting the three sizes. -/
lemma triples_triangle [Fact p.Prime] (U V W : Finset (ZMod p))
    (hUV : U.card + V.card ≤ p)
    (hU : U.card ≤ V.card + W.card) (hV : V.card ≤ U.card + W.card)
    (hW : W.card ≤ U.card + V.card) :
    (triples U V W : ℝ) ≤
      (((U.card : ℝ) + V.card + W.card)^2 -
        2 * ((U.card : ℝ)^2 + (V.card : ℝ)^2 + (W.card : ℝ)^2) + 1) / 4 := by
  let s := (U.card + V.card - W.card) / 2
  have hsU : s ≤ U.card := by unfold s; omega
  have hsV : s ≤ V.card := by unfold s; omega
  have ht := triples_truncate U V W s hsU hsV hUV
  have hpar : ((U.card : ℝ) + V.card - W.card - 2 * s)^2 ≤ 1 := by
    have h₀ : W.card + 2 * s ≤ U.card + V.card := by unfold s; omega
    have h₁ : U.card + V.card ≤ W.card + 2 * s + 1 := by unfold s; omega
    have h₀' : (W.card : ℝ) + 2 * s ≤ U.card + V.card := by exact_mod_cast h₀
    have h₁' : (U.card : ℝ) + V.card ≤ W.card + 2 * s + 1 := by exact_mod_cast h₁
    exact pow_le_one₀ (by linarith only [h₀']) (by linarith only [h₁'])
  have ht' : (triples U V W : ℝ) + s * ((U.card : ℝ) + V.card - s) ≤
      (U.card : ℝ) * V.card + s * (W.card : ℝ) := by
    have hcast := Nat.cast_le (α := ℝ) |>.mpr ht
    push_cast [Nat.cast_sub (show s ≤ U.card + V.card by omega)] at hcast
    exact hcast
  linarith only [hpar, ht']

def edge (A : Finset (ZMod p)) (d : ZMod p) : Finset (ZMod p) :=
  A.filter fun x => x - d ∉ A

lemma card_edge (A : Finset (ZMod p)) (d : ZMod p) : (edge A d).card = deficit A d := rfl

def shiftedEdge (C : Finset (ZMod p)) (d : ZMod p) : Finset (ZMod p) :=
  (edge C (-d)).image (· + d)

lemma card_shiftedEdge (C : Finset (ZMod p)) (d : ZMod p) :
    (shiftedEdge C d).card = deficit C d := by
  rw [shiftedEdge, card_image_of_injective _ (add_left_injective d), card_edge, deficit_neg]

lemma mem_shiftedEdge (C : Finset (ZMod p)) (d z : ZMod p) :
    z ∈ shiftedEdge C d ↔ z - d ∈ C ∧ z ∉ C := by
  rw [shiftedEdge, mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases mem_filter.mp hu with ⟨huC, hun⟩
    rw [add_sub_cancel_right]
    exact ⟨huC, by simpa only [sub_neg_eq_add] using hun⟩
  · rintro ⟨h, hn⟩
    refine ⟨z - d, mem_filter.mpr ⟨h, ?_⟩, sub_add_cancel _ _⟩
    simpa only [sub_neg_eq_add, sub_add_cancel] using hn

lemma N_le_of_deficit_zero (A B C : Finset (ZMod p)) (d : ZMod p) (hcap : Capped A B C)
    (h : deficit A d = 0 ∨ deficit C d = 0) : N A B C d ≤ B.card := by
  have h₁ : ∀ t ∈ B, (A.filter fun x => x + t - d ∈ C).card ≤ 1 := by
    intro t ht
    refine le_trans ?_ (hcap t ht)
    rcases h with hA | hC
    · refine card_le_card_of_injOn (fun x => x - d) ?_ ?_
      · intro x hx
        rcases mem_filter.mp hx with ⟨hxA, hxt⟩
        refine mem_filter.mpr ⟨deficit_closed A d hA x hxA, ?_⟩
        rw [show x - d + t = x + t - d by abel]
        exact hxt
      · intro x _ y _ heq
        exact sub_left_injective heq
    · apply card_le_card
      intro x hx
      rcases mem_filter.mp hx with ⟨hxA, hxt⟩
      have hC' := deficit_closed C (-d) ((deficit_neg C d).trans hC) (x + t - d) hxt
      rw [sub_neg_eq_add, sub_add_cancel] at hC'
      exact mem_filter.mpr ⟨hxA, hC'⟩
  simpa only [N, smul_eq_mul, mul_one] using sum_le_card_nsmul B _ 1 h₁

lemma shifted_column_le (A B C : Finset (ZMod p)) (d t : ZMod p) (hcap : Capped A B C)
    (ht : t ∈ B) :
    (A.filter fun x => x + t - d ∈ C).card ≤
      2 + ((edge A d).filter fun x => x + t ∈ shiftedEdge C d).card := by
  let L := A.filter fun x => x + t - d ∈ C
  let R := (edge A d).filter fun x => x + t ∈ shiftedEdge C d
  let P := A.filter fun x => x + t ∈ C
  have hcap' : P.card ≤ 1 := hcap t ht
  have h₁ : (L.filter fun x => x - d ∈ A).card ≤ P.card := by
    refine card_le_card_of_injOn (fun x => x - d) ?_ ?_
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxL, hxd⟩
      refine mem_filter.mpr ⟨hxd, ?_⟩
      rw [show x - d + t = x + t - d by abel]
      exact (mem_filter.mp hxL).2
    · intro x _ y _ heq
      exact sub_left_injective heq
  have hsub : (L.filter fun x => x - d ∉ A) ⊆ P ∪ R := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxL, hxd⟩
    rcases mem_filter.mp hxL with ⟨hxA, hxt⟩
    by_cases h : x + t ∈ C
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hxA, h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr
        ⟨mem_filter.mpr ⟨hxA, hxd⟩, (mem_shiftedEdge C d (x + t)).mpr ⟨hxt, h⟩⟩))
  have h₂ := (card_le_card hsub).trans (card_union_le P R)
  have h := L.card_filter_add_card_filter_not (fun x => x - d ∈ A)
  change L.card ≤ 2 + R.card
  omega

/-- Count the good columns directly and discard at most two points in each remaining column. -/
lemma N_decompose (A B C : Finset (ZMod p)) (d : ZMod p) (hcap : Capped A B C) :
    N A B C d ≤ B.card + deficit B d + triples (edge A d) (edge B d) (shiftedEdge C d) := by
  let R := fun t => ((edge A d).filter fun x => x + t ∈ shiftedEdge C d).card
  have h : N A B C d ≤ ∑ t ∈ B, (1 + if t - d ∉ B then 1 + R t else 0) := by
    apply sum_le_sum
    intro t ht
    by_cases htd : t - d ∈ B
    · rw [if_neg (not_not.mpr htd), add_zero]
      simpa only [add_sub_assoc] using hcap (t - d) htd
    · rw [if_pos htd, ← add_assoc]
      exact shifted_column_le A B C d t hcap ht
  rw [sum_add_distrib, ← sum_filter, sum_add_distrib, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← add_assoc] at h
  exact h

lemma N_add_le_min [NeZero p] (A B C : Finset (ZMod p)) (d : ZMod p) (hcap : Capped A B C) :
    N A B C d ≤ B.card + deficit B d + min (deficit A d * deficit B d)
      (min (deficit A d * deficit C d) (deficit B d * deficit C d)) := by
  have h := triples_le_min (edge A d) (edge B d) (shiftedEdge C d)
  rw [card_edge, card_edge, card_shiftedEdge] at h
  exact (N_decompose A B C d hcap).trans (Nat.add_le_add_left h _)

lemma N_tri_le [Fact p.Prime] (A B C : Finset (ZMod p)) (d : ZMod p) (hcap : Capped A B C)
    (hx : deficit A d ≤ deficit B d + deficit C d)
    (hy : deficit B d ≤ deficit A d + deficit C d)
    (hz : deficit C d ≤ deficit A d + deficit B d) :
    (N A B C d : ℝ) ≤ B.card + (deficit B d : ℝ) +
      (((deficit A d : ℝ) + deficit B d + deficit C d)^2 -
        2 * ((deficit A d : ℝ)^2 + (deficit B d : ℝ)^2 + (deficit C d : ℝ)^2) + 1) / 4 := by
  have hu : (edge A d).card + (edge B d).card ≤ p := by
    rw [card_edge, card_edge]
    have ha := deficit_le_min A d
    have hb := deficit_le_min B d
    omega
  have ht := triples_triangle (edge A d) (edge B d) (shiftedEdge C d) hu
    (by rwa [card_edge, card_edge, card_shiftedEdge]) (by rwa [card_edge, card_edge, card_shiftedEdge])
    (by rwa [card_edge, card_edge, card_shiftedEdge])
  rw [card_edge, card_edge, card_shiftedEdge] at ht
  have h := Nat.cast_le (α := ℝ) |>.mpr (N_decompose A B C d hcap)
  push_cast at h
  exact h.trans (add_le_add_right ht _)

set_option maxHeartbeats 800000 in
/-- The weighted upper tangent bound for the ternary quadratic form. -/
lemma weighted_form (u v w X Y Z : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (u*v + u*w + v*w) * ((X+Y+Z)^2 - 2*(X^2+Y^2+Z^2)) ≤ (u*X + v*Y + w*Z)^2 := by
  let W := u*v + u*w + v*w
  let F := (u+v)*(u+w)
  have hF : 0 < F := by unfold F; positivity
  have hW : 0 < W := by unfold W; positivity
  have hid :
      F * ((u*X + v*Y + w*Z)^2 - W * ((X+Y+Z)^2 - 2*(X^2+Y^2+Z^2))) =
        (F*X - w*(u+v)*Y - v*(u+w)*Z)^2 + W*((u+v)*Y - (u+w)*Z)^2 := by
    unfold F W
    ring
  apply sub_nonneg.mp
  refine nonneg_of_mul_nonneg_right ?_ hF
  rw [hid]
  exact add_nonneg (sq_nonneg _) (mul_nonneg hW.le (sq_nonneg _))

lemma weighted_shift (u v w x y z : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    (u*v + u*w + v*w) * (4*y + (x+y+z)^2 - 2*(x^2+y^2+z^2)) ≤
      (u*(x+1) + v*y + w*(z+1))^2 := by
  rw [show 4*y + (x+y+z)^2 - 2*(x^2+y^2+z^2) =
    (x+1+y+(z+1))^2 - 2*((x+1)^2+y^2+(z+1)^2) by ring]
  exact weighted_form u v w (x+1) y (z+1) hu hv hw

/-- Beyond the triangle boundary the weighted square grows by at least the extra column cost. -/
lemma weighted_jump (u v w x y z : ℝ) (hu : 0 < u) (hw : 0 < w)
    (huv : u ≤ v) (hwv : w ≤ v) (hx : 1 ≤ x) (hz : 1 ≤ z) (hy : x + z ≤ y) :
    (u*v + u*w + v*w) * (4 * (y - (x+z))) ≤
      (u*(x+1)+v*y+w*(z+1))^2 - (u*(x+1)+v*(x+z)+w*(z+1))^2 := by
  have hv := hu.trans_le huv
  have hprod : u*w ≤ v*v := mul_le_mul huv hwv hw.le hv.le
  have hs : 2 * (u*v + u*w + v*w) ≤ v * (u*(x+1)+v*(x+z)+w*(z+1)) := by
    calc
      _ ≤ v * (u*2 + v*2 + w*2) := by linarith only [hprod]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hv.le
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hx]) hu.le)
          (mul_le_mul_of_nonneg_left (by linarith only [hx, hz]) hv.le))
            (mul_le_mul_of_nonneg_left (by linarith only [hz]) hw.le)
  have hdiff := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hy)
  linarith only [hdiff, sq_nonneg (v * (y - (x+z)))]

set_option maxHeartbeats 800000 in
/-- Clip the largest deficit when the three deficits do not form a triangle. -/
lemma weighted_scalar (u v w x y z m b : ℝ)
    (hu : 0 < u) (hw : 0 < w) (huv : u ≤ v) (hwv : w ≤ v)
    (hx : 1 ≤ x) (hy : 0 ≤ y) (hz : 1 ≤ z)
    (hm : m ≤ b + y + min (x*y) (min (x*z) (y*z)))
    (ht : x ≤ y+z → y ≤ x+z → z ≤ x+y →
      m ≤ b + y + ((x+y+z)^2 - 2*(x^2+y^2+z^2) + 1) / 4) :
    m ≤ b + 1/4 + (u*(x+1)+v*y+w*(z+1))^2 / (4*(u*v+u*w+v*w)) := by
  let W := u*v + u*w + v*w
  let L := u*(x+1) + v*y + w*(z+1)
  have hv := hu.trans_le huv
  have hW : 0 < W := by unfold W; positivity
  have hx₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hz₀ : 0 < z := lt_of_lt_of_le zero_lt_one hz
  suffices hh : W * (4*(m-b) - 1) ≤ L^2 by
    have hdiv : m - (b + 1/4) ≤ L^2 / (4*W) := by
      apply (le_div_iff₀ (by positivity : 0 < 4*W)).mpr
      linarith only [hh]
    change m ≤ b + 1/4 + L^2 / (4*W)
    linarith only [hdiv]
  by_cases hX : x ≤ y+z
  · by_cases hY : y ≤ x+z
    · by_cases hZ : z ≤ x+y
      · refine le_trans (mul_le_mul_of_nonneg_left ?_ hW.le) (weighted_shift u v w x y z hu hv hw)
        linarith only [ht hX hY hZ]
      · have hmxy : m ≤ b + y + x*y := hm.trans (add_le_add_right (min_le_left _ _) _)
        refine le_trans (b := (u*(x+1)+v*y+w*(x+y+1))^2) ?_ ?_
        · refine le_trans (mul_le_mul_of_nonneg_left ?_ hW.le)
            (weighted_shift u v w x y (x+y) hu hv hw)
          linarith only [hmxy]
        · refine pow_le_pow_left₀ (by positivity) ?_ 2
          unfold L
          exact add_le_add_right (mul_le_mul_of_nonneg_left
            (add_le_add_left (le_of_not_ge hZ) 1) hw.le) _
    · have hmxz : m ≤ b + y + x*z := hm.trans
        (add_le_add_right ((min_le_right _ _).trans (min_le_left _ _)) _)
      have hj := weighted_jump u v w x y z hu hw huv hwv hx hz (le_of_not_ge hY)
      have hclip := weighted_shift u v w x (x+z) z hu hv hw
      have htang : 4*(m-b) - 1 ≤
          4*(x+z) + (x+(x+z)+z)^2 - 2*(x^2+(x+z)^2+z^2) + 4*(y-(x+z)) := by
        linarith only [hmxz]
      refine le_trans (mul_le_mul_of_nonneg_left htang hW.le) ?_
      rw [mul_add]
      unfold W L
      linarith only [hj, hclip]
  · have hmyz : m ≤ b + y + y*z := hm.trans
      (add_le_add_right ((min_le_right _ _).trans (min_le_right _ _)) _)
    refine le_trans (b := (u*(y+z+1)+v*y+w*(z+1))^2) ?_ ?_
    · refine le_trans (mul_le_mul_of_nonneg_left ?_ hW.le)
        (weighted_shift u v w (y+z) y z hu hv hw)
      linarith only [hmyz]
    · refine pow_le_pow_left₀ (by positivity) ?_ 2
      unfold L
      exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
        (add_le_add_left (le_of_not_ge hX) 1) hu.le) _) _

/-- A weighted bound on shifted triples, with largest weight on the column deficit. -/
lemma N_weighted [Fact p.Prime] (A B C : Finset (ZMod p)) (d : ZMod p)
    (hcap : Capped A B C) (u v w : ℝ) (hu : 0 < u) (hw : 0 < w)
    (huv : u ≤ v) (hwv : w ≤ v) :
    (N A B C d : ℝ) ≤ (B.card : ℝ) + 1 / 4 +
      (u * ((deficit A d : ℝ) + 1) + v * deficit B d + w * ((deficit C d : ℝ) + 1))^2 /
        (4 * (u*v + u*w + v*w)) := by
  by_cases h₀ : deficit A d = 0 ∨ deficit C d = 0
  · have hv := hu.trans_le huv
    have hn : (N A B C d : ℝ) ≤ B.card := by exact_mod_cast N_le_of_deficit_zero A B C d hcap h₀
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hn (by positivity)) (by positivity)
  have hx : 1 ≤ deficit A d := by omega
  have hz : 1 ≤ deficit C d := by omega
  refine weighted_scalar u v w (deficit A d) (deficit B d) (deficit C d)
    (N A B C d) B.card hu hw huv hwv (by exact_mod_cast hx) (by positivity)
      (by exact_mod_cast hz) ?_ ?_
  · exact_mod_cast N_add_le_min A B C d hcap
  · intro hx' hy' hz'
    exact N_tri_le A B C d hcap (by exact_mod_cast hx') (by exact_mod_cast hy')
      (by exact_mod_cast hz')

/-- Eq. (4), including the displacement zero. -/
theorem N_bound [Fact p.Prime] (A B C : Finset (ZMod p)) (d : ZMod p) (hcap : Capped A B C) :
    12 * N A B C d ≤ 12 * B.card + (D A B C d + 2)^2 + 3 := by
  have hw := N_weighted A B C d hcap 1 1 1 zero_lt_one zero_lt_one le_rfl le_rfl
  norm_num at hw
  have h : 12 * (N A B C d : ℝ) ≤ 12 * (B.card : ℝ) + ((D A B C d : ℝ) + 2)^2 + 3 := by
    unfold D
    push_cast
    linarith only [hw]
  exact_mod_cast h

end Ouyang

open Finset
open scoped Pointwise

namespace Ouyang

variable {p : ℕ}

-- Begin Dyson component.
lemma Capped.reflect {A B C : Finset (ZMod p)} (hcap : Capped A B C) : Capped (-C) B (-A) := by
  intro t ht
  apply card_le_one_iff.mpr
  intro x y hx hy
  simp only [mem_filter, mem_neg'] at hx hy
  have h (u : ZMod p) (hu : -u ∈ C ∧ -(u + t) ∈ A) :
      -(u + t) ∈ A.filter (fun a => a + t ∈ C) := by
    refine mem_filter.mpr ⟨hu.2, ?_⟩
    rw [show -(u + t) + t = -u by abel]
    exact hu.1
  have he := card_le_one_iff.mp (hcap t ht) (h x hx) (h y hy)
  exact add_right_cancel (neg_injective he)

namespace Dyson

/-- Rows whose reflected partners already lie in the other outer set. -/
def innerSet (A C : Finset (ZMod p)) (e : ZMod p) : Finset (ZMod p) :=
  A.filter fun x => e - x ∈ C

def outerSet (A C : Finset (ZMod p)) (e : ZMod p) : Finset (ZMod p) :=
  C ∪ A.image (e - ·)

lemma card_transform (A C : Finset (ZMod p)) (e : ZMod p) :
    (innerSet A C e).card + (outerSet A C e).card = A.card + C.card := by
  have hbij : (innerSet A C e).card = (C ∩ A.image (e - ·)).card := by
    refine card_bij (fun x _ => e - x) ?_ ?_ ?_
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxA, he⟩
      exact mem_inter.mpr ⟨he, mem_image.mpr ⟨x, hxA, rfl⟩⟩
    · intro x _ y _ h
      exact sub_right_injective h
    · intro z hz
      rcases mem_inter.mp hz with ⟨hzC, hzA⟩
      rcases mem_image.mp hzA with ⟨x, hx, rfl⟩
      exact ⟨x, mem_filter.mpr ⟨hx, hzC⟩, rfl⟩
  have h := card_union_add_card_inter C (A.image (e - ·))
  rw [card_image_of_injective _ (fun _ _ he => sub_right_injective he)] at h
  unfold outerSet
  omega

/-- Reflect a new crossing about e, and keep every old crossing in place. -/
lemma cap_transform (A B C : Finset (ZMod p)) (e : ZMod p) (hcap : Capped A B C) :
    Capped (innerSet A C e) B (outerSet A C e) := by
  intro t ht
  let f := fun x => if x + t ∈ C then x else e - (x + t)
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (hcap t ht)
  · intro x hx
    rcases mem_filter.mp hx with ⟨hxi, hxo⟩
    rcases mem_filter.mp hxi with ⟨hxA, he⟩
    by_cases h : x + t ∈ C
    · rw [show f x = x by simp only [f, if_pos h]]
      exact mem_filter.mpr ⟨hxA, h⟩
    · have him := (mem_union.mp hxo).resolve_left h
      rcases mem_image.mp him with ⟨a, ha, heq⟩
      have hfa : f x = a := by
        unfold f
        rw [if_neg h, ← heq, sub_sub_cancel]
      rw [hfa]
      refine mem_filter.mpr ⟨ha, ?_⟩
      have hat : a + t = e - x := by
        calc
          _ = e - (e - a) + t := by abel
          _ = e - x := by rw [heq]; abel
      rwa [hat]
  · intro x hx y hy heq
    have hxC := (mem_filter.mp (mem_filter.mp hx).1).2
    have hyC := (mem_filter.mp (mem_filter.mp hy).1).2
    unfold f at heq
    by_cases hxt : x + t ∈ C <;> by_cases hyt : y + t ∈ C
    · rwa [if_pos hxt, if_pos hyt] at heq
    · rw [if_pos hxt, if_neg hyt] at heq
      rw [heq, sub_sub_cancel] at hxC
      exact (hyt hxC).elim
    · rw [if_neg hxt, if_pos hyt] at heq
      rw [← heq, sub_sub_cancel] at hyC
      exact (hxt hyC).elim
    · rw [if_neg hxt, if_neg hyt] at heq
      exact add_right_cancel (sub_right_injective heq)

/-- In a minimum triple every large reflected intersection contains all rows. -/
def Threshold (A B C : Finset (ZMod p)) : Prop :=
  ∀ e, B.card ≤ (innerSet A C e).card → (innerSet A C e).card = A.card

lemma reduce_to_threshold (A B C : Finset (ZMod p)) (hcap : Capped A B C)
    (hba : B.card ≤ A.card) (hc : B.card + 4 ≤ C.card)
    (hsum : A.card + B.card + C.card = p + 4) :
    ∃ X Z : Finset (ZMod p), Capped X B Z ∧ B.card ≤ X.card ∧ X.card ≤ Z.card ∧
      B.card + 4 ≤ Z.card ∧ X.card + B.card + Z.card = p + 4 ∧ Threshold X B Z := by
  classical
  let P := fun n : ℕ => ∃ X Z : Finset (ZMod p), Capped X B Z ∧ B.card ≤ X.card ∧
    X.card ≤ Z.card ∧ B.card + 4 ≤ Z.card ∧ X.card + B.card + Z.card = p + 4 ∧ X.card = n
  have hex : ∃ n, P n := by
    by_cases hac : A.card ≤ C.card
    · exact ⟨A.card, A, C, hcap, hba, hac, hc, hsum, rfl⟩
    · refine ⟨(-C).card, -C, -A, hcap.reflect, ?_, ?_, ?_, ?_, rfl⟩ <;>
        simp only [card_neg] <;> omega
  obtain ⟨X, Z, hcap', hbx, hxz, hz, hsum', hn⟩ := Nat.find_spec hex
  refine ⟨X, Z, hcap', hbx, hxz, hz, hsum', ?_⟩
  intro e hi
  have hle : (innerSet X Z e).card ≤ X.card := card_filter_le _ _
  have hcards := card_transform X Z e
  have hnew : P (innerSet X Z e).card :=
    ⟨innerSet X Z e, outerSet X Z e, cap_transform X B Z e hcap', hi, by omega,
      by omega, by omega, rfl⟩
  have hmin := Nat.find_min' hex hnew
  omega

/-- Two distinct columns have large common support outside the third set. -/
lemma large_overlap [NeZero p] (A B C : Finset (ZMod p)) (hcap : Capped A B C)
    (hb : 4 ≤ B.card) (hsum : A.card + B.card + C.card = p + 4) :
    ∃ q : ZMod p, q ≠ 0 ∧ A.card + 2 ≤ B.card + (A.filter fun x => x + q ∈ A).card := by
  obtain ⟨t, ht, s, hs, hne⟩ := one_lt_card.mp (show 1 < B.card by omega)
  refine ⟨t - s, sub_ne_zero.mpr hne, ?_⟩
  let good := fun r => (A.filter (fun x => x + r ∉ C)).image (· + r)
  have hgood : ∀ r ∈ B, A.card ≤ (good r).card + 1 := by
    intro r hr
    have h := A.card_filter_add_card_filter_not (fun a => a + r ∈ C)
    have hr' := hcap r hr
    unfold good
    rw [card_image_of_injective _ (add_left_injective r)]
    omega
  have hsub (r : ZMod p) : good r ⊆ Cᶜ := by
    intro y hy
    rcases mem_image.mp hy with ⟨a, ha, rfl⟩
    exact mem_compl.mpr (mem_filter.mp ha).2
  have hmem (r y : ZMod p) (hy : y ∈ good r) : y - r ∈ A := by
    rcases mem_image.mp hy with ⟨a, ha, rfl⟩
    rw [add_sub_cancel_right]
    exact (mem_filter.mp ha).1
  have hinter : (good t ∩ good s).card ≤ (A.filter fun a => a + (t - s) ∈ A).card := by
    refine card_le_card_of_injOn (fun y => y - t) ?_ ?_
    · intro y hy
      rcases mem_inter.mp hy with ⟨hyt, hys⟩
      refine mem_filter.mpr ⟨hmem t y hyt, ?_⟩
      rw [show y - t + (t - s) = y - s by abel]
      exact hmem s y hys
    · intro x _ y _ heq
      exact sub_left_injective heq
  have hunion := card_le_card (union_subset (hsub t) (hsub s))
  rw [card_compl, ZMod.card] at hunion
  have hc := card_le_univ C
  rw [ZMod.card] at hc
  have ht' := hgood t ht
  have hs' := hgood s hs
  have h := card_union_add_card_inter (good t) (good s)
  omega

/-- A large self-overlap propagates any full reflected intersection by its displacement. -/
lemma propagate (A B C : Finset (ZMod p)) (hmin : Threshold A B C) (e q : ZMod p)
    (he : (innerSet A C e).card = A.card)
    (hq : B.card ≤ (A.filter fun x => x + q ∈ A).card) :
    (innerSet A C (e + q)).card = A.card := by
  apply hmin
  refine hq.trans (card_le_card_of_injOn (fun x => x + q) ?_ ?_)
  · intro x hx
    rcases mem_filter.mp hx with ⟨hxA, hxq⟩
    refine mem_filter.mpr ⟨hxq, ?_⟩
    rw [show e + q - (x + q) = e - x by abel]
    exact card_filter_eq_iff.mp he x hxA
  · intro x _ y _ h
    exact add_right_cancel h

lemma small_overlaps_of_full [Fact p.Prime] (A B C : Finset (ZMod p))
    (hmin : Threshold A B C) (hA : A.Nonempty) (hC : C.card < p)
    (hfull : ∃ e, (innerSet A C e).card = A.card) :
    ∀ q : ZMod p, q ≠ 0 → (A.filter fun x => x + q ∈ A).card ≤ B.card - 1 := by
  intro q hq
  by_contra! hbad
  have hlarge : B.card ≤ (A.filter fun x => x + q ∈ A).card := by omega
  let T := univ.filter fun e => (innerSet A C e).card = A.card
  obtain ⟨e, he⟩ := hfull
  have ht : T.Nonempty := ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  obtain ⟨a, ha⟩ := hA
  have htC : T.card ≤ C.card := by
    refine card_le_card_of_injOn (fun t => t - a) ?_ ?_
    · intro t h
      exact card_filter_eq_iff.mp (mem_filter.mp h).2 a ha
    · intro t _ s _ h
      exact sub_left_injective h
  have hsub : T + ({q, 0} : Finset (ZMod p)) ⊆ T := by
    intro u hu
    rcases mem_add.mp hu with ⟨t, ht', x, hx, rfl⟩
    rcases mem_insert.mp hx with heq | hx
    · rw [heq]
      exact mem_filter.mpr ⟨mem_univ _, propagate A B C hmin t q (mem_filter.mp ht').2 hlarge⟩
    · rw [mem_singleton.mp hx, add_zero]
      exact ht'
  have hne : ({q, 0} : Finset (ZMod p)).Nonempty := ⟨q, mem_insert_self _ _⟩
  have hcd := (ZMod.cauchy_davenport (Fact.out : p.Prime) ht hne).trans (card_le_card hsub)
  have htwo : ({q, 0} : Finset (ZMod p)).card = 2 := by simp [hq]
  omega

lemma sum_fiber (A C : Finset (ZMod p)) (e : ZMod p) :
    ((A ×ˢ C).filter fun u => u.1 + u.2 = e).card = (innerSet A C e).card := by
  refine card_bij (fun u _ => u.1) ?_ ?_ ?_
  · rintro ⟨x, z⟩ h
    simp only [mem_filter, mem_product] at h
    rcases h with ⟨⟨hx, hz⟩, heq⟩
    refine mem_filter.mpr ⟨hx, ?_⟩
    rw [← heq, add_sub_cancel_left]
    exact hz
  · rintro ⟨x, z⟩ h ⟨x', z'⟩ h' heq
    change x = x' at heq
    subst x'
    have hh : x + z = x + z' := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
    rw [add_left_cancel hh]
  · intro x hx
    rcases mem_filter.mp hx with ⟨hxA, he⟩
    exact ⟨(x, e-x), mem_filter.mpr ⟨mem_product.mpr ⟨hxA, he⟩,
      show x + (e-x) = e by abel⟩, rfl⟩

lemma sum_inner [NeZero p] (A C : Finset (ZMod p)) :
    (∑ e : ZMod p, (innerSet A C e).card) = A.card * C.card := by
  simp_rw [← sum_fiber]
  rw [sum_card_fiberwise_eq_card_filter (A ×ˢ C) univ (fun u => u.1 + u.2)]
  simp

lemma sum_cross (A B C : Finset (ZMod p)) :
    (∑ t ∈ B, (A.filter fun x => x+t ∈ C).card) =
      (((-A) ×ˢ C).filter fun u => u.1 + u.2 ∈ B).card := by
  rw [← sum_card_fiberwise_eq_card_filter ((-A) ×ˢ C) B (fun u => u.1 + u.2)]
  refine sum_congr rfl ?_
  intro t _
  rw [sum_fiber]
  have heq : innerSet (-A) C t = -(A.filter fun x => x + t ∈ C) := by
    ext x
    simp only [innerSet, mem_filter, mem_neg']
    rw [sub_eq_add_neg, add_comm t]
  rw [heq, card_neg]

lemma size_of_small_overlaps [NeZero p] (A B : Finset (ZMod p))
    (hsmall : ∀ q : ZMod p, q ≠ 0 → (A.filter fun x => x + q ∈ A).card ≤ B.card - 1) :
    A.card^2 ≤ (B.card - 1) * (p - 1) + A.card := by
  let f := fun q => (A.filter fun x => x + q ∈ A).card
  have hz : f 0 = A.card := by simp [f]
  have htotal : (∑ q : ZMod p, f q) = A.card * A.card := by
    unfold f
    rw [sum_cross]
    simp
  have hbound := sum_le_card_nsmul ({0} : Finset (ZMod p))ᶜ f (B.card - 1)
    (fun q hq => hsmall q (by simpa only [mem_compl, mem_singleton] using hq))
  rw [card_compl, ZMod.card, card_singleton, smul_eq_mul, Nat.mul_comm] at hbound
  have hsum := sum_add_sum_compl ({0} : Finset (ZMod p)) f
  rw [sum_singleton, hz, htotal] at hsum
  rw [sq, ← hsum, add_comm]
  exact Nat.add_le_add_right hbound _

/-- Swap the two row coordinates and negate them. This preserves the collision count. -/
lemma energy_neg_left (A C : Finset (ZMod p)) : addEnergy (-A) C = addEnergy A C := by
  unfold addEnergy
  refine card_bij (fun u _ => ((-u.1.2, -u.1.1), u.2)) ?_ ?_ ?_
  · rintro ⟨⟨x, y⟩, z, w⟩ h
    simp only [mem_filter, mem_product, mem_neg'] at h ⊢
    rcases h with ⟨⟨⟨hx, hy⟩, hzw⟩, he⟩
    refine ⟨⟨⟨hy, hx⟩, hzw⟩, ?_⟩
    calc
      -y + z = -(x+y) + (x+z) := by abel
      _ = -x + w := by rw [he]; abel
  · rintro ⟨⟨x, y⟩, z, w⟩ _ ⟨⟨x', y'⟩, z', w'⟩ _ h
    simp only [Prod.mk.injEq, neg_inj] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2⟩
  · rintro ⟨⟨x, y⟩, z, w⟩ h
    simp only [mem_filter, mem_product] at h
    rcases h with ⟨⟨⟨hx, hy⟩, hzw⟩, he⟩
    refine ⟨((-y, -x), z, w), ?_, by simp⟩
    simp only [mem_filter, mem_product, mem_neg', neg_neg]
    refine ⟨⟨⟨hy, hx⟩, hzw⟩, ?_⟩
    calc
      -y + z = -(x+y) + (x+z) := by abel
      _ = -x + w := by rw [he]; abel

lemma energy_upper [NeZero p] (A B C : Finset (ZMod p))
    (hsmall : ∀ e, (innerSet A C e).card ≤ B.card - 1) :
    addEnergy A C ≤ (B.card - 1) * (A.card * C.card) := by
  rw [addEnergy_eq_sum_sq, ← sum_inner A C, Finset.mul_sum]
  refine sum_le_sum ?_
  intro e _
  rw [sum_fiber, sq]
  exact Nat.mul_le_mul_right _ (hsmall e)

lemma energy_lower [NeZero p] (A B C : Finset (ZMod p)) (hcap : Capped A B C) :
    (A.card * C.card - B.card)^2 ≤ (p - B.card) * addEnergy A C := by
  have hsmall : (((-A) ×ˢ C).filter fun u => u.1 + u.2 ∈ B).card ≤ B.card := by
    rw [← sum_cross]
    simpa only [smul_eq_mul, mul_one] using sum_le_card_nsmul B _ 1 hcap
  have hsplit := ((-A) ×ˢ C).card_filter_add_card_filter_not (fun u => u.1 + u.2 ∈ B)
  rw [card_product, card_neg] at hsplit
  have hm : A.card * C.card - B.card ≤
      (((-A) ×ˢ C).filter fun u => u.1 + u.2 ∈ Bᶜ).card := by
    simp only [mem_compl]
    omega
  have h := card_sq_le_card_mul_addEnergy (-A) C Bᶜ
  rw [card_compl, ZMod.card, energy_neg_left] at h
  exact (Nat.pow_le_pow_left hm 2).trans h

lemma strict_polynomial (a b c : ℕ) (hb : 4 ≤ b) (hac : a ≤ c) (hlarge : 2*b - 2 ≤ a) :
    (a+c-4) * (b-1) * a * c < (a*c-b)^2 := by
  have hba : b ≤ a := by omega
  have hprod : b ≤ a*c := hba.trans (Nat.le_mul_of_pos_right a (by omega))
  have hsum : 4 ≤ a+c := by omega
  have hb1 : 1 ≤ b := by omega
  zify [hprod, hsum, hb1]
  have h₁ : (b : ℤ) - 1 ≤ (a : ℤ) - b + 1 := by omega
  have h₂ : (b : ℤ) - 1 ≤ (c : ℤ) - b + 1 := by omega
  have hmul := mul_le_mul h₁ h₂ (by omega) (by omega)
  have hbracket : 0 ≤ ((a : ℤ) - b + 1) * ((c : ℤ) - b + 1) -
      ((b : ℤ)-1)^2 + 2*b - 4 := by
    linarith only [hmul, show 4 ≤ (b : ℤ) by omega]
  have hnonneg := mul_nonneg (show 0 ≤ (a : ℤ)*c by positivity) hbracket
  linarith only [hnonneg, sq_pos_of_pos (show 0 < (b : ℤ) by omega)]

lemma small_side [Fact p.Prime] (A B C : Finset (ZMod p))
    (hcap : Capped A B C) (hb : 4 ≤ B.card) (hba : B.card ≤ A.card)
    (hac : A.card ≤ C.card) (hsum : A.card + B.card + C.card = p + 4)
    (hmin : Threshold A B C) :
    A.card ≤ 2 * B.card - 3 ∧
      ((A.card*C.card-B.card)^2 ≤ (A.card+C.card-4)*(B.card-1)*A.card*C.card ∨
        A.card^2 ≤ (B.card-1)*(p-1) + A.card) := by
  by_cases hfull : ∃ e, (innerSet A C e).card = A.card
  · have hsmall := small_overlaps_of_full A B C hmin (card_pos.mp (by omega)) (by omega) hfull
    obtain ⟨q, hq, hlarge⟩ := large_overlap A B C hcap hb hsum
    have hq' := hsmall q hq
    exact ⟨by omega, Or.inr (size_of_small_overlaps A B hsmall)⟩
  · have hsmall : ∀ e, (innerSet A C e).card ≤ B.card - 1 := by
      intro e
      have hlt : ¬ B.card ≤ (innerSet A C e).card := fun h => hfull ⟨e, hmin e h⟩
      omega
    have hbound : (A.card*C.card-B.card)^2 ≤ (A.card+C.card-4)*(B.card-1)*A.card*C.card := by
      have hlo := energy_lower A B C hcap
      have hhi := energy_upper A B C hsmall
      rw [show p - B.card = A.card + C.card - 4 by omega] at hlo
      exact hlo.trans (by simpa only [Nat.mul_assoc] using
        Nat.mul_le_mul_left (A.card + C.card - 4) hhi)
    refine ⟨?_, Or.inl hbound⟩
    by_contra! hlarge
    exact (strict_polynomial A.card B.card C.card hb hac (by omega)).not_ge hbound

end Dyson

/-- An oriented, size-reduced witness to failure of the one-sided bound. -/
structure SmallTriple (A B C : Finset (ZMod p)) : Prop where
  hcap : Capped A B C
  hb : 4 ≤ B.card
  hba : B.card ≤ A.card
  hac : A.card ≤ C.card
  hc : B.card + 4 ≤ C.card
  hsum : A.card + B.card + C.card = p + 4
  ha : A.card ≤ 2 * B.card - 3
  henergy : (A.card*C.card-B.card)^2 ≤ (A.card+C.card-4)*(B.card-1)*A.card*C.card ∨
    A.card^2 ≤ (B.card-1)*(p-1) + A.card
  hmin : Dyson.Threshold A B C

theorem small_of_capped [Fact p.Prime] (A B C : Finset (ZMod p)) (hcap : Capped A B C)
    (hb : 4 ≤ B.card) (hba : B.card ≤ A.card) (hc : B.card + 4 ≤ C.card)
    (hsum : A.card + B.card + C.card = p + 4) :
    ∃ X Z : Finset (ZMod p), SmallTriple X B Z := by
  obtain ⟨X, Z, hcap', hbx, hxz, hz, hsum', hmin⟩ :=
    Dyson.reduce_to_threshold A B C hcap hba hc hsum
  obtain ⟨hx, henergy⟩ := Dyson.small_side X B Z hcap' hb hbx hxz hsum' hmin
  exact ⟨X, Z, hcap', hb, hbx, hxz, hz, hsum', hx, henergy, hmin⟩

lemma SmallTriple.alternative {A B C : Finset (ZMod p)} (h : SmallTriple A B C) :
    (A.card*C.card-B.card)^2 ≤ (A.card+C.card-4)*(B.card-1)*A.card*C.card ∨
      A.card^2 ≤ (B.card-1)*p + A.card := by
  rcases h.henergy with h₁ | h₂
  · exact Or.inl h₁
  · exact Or.inr (h₂.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.sub_le p 1)) _))

-- Begin H2 wrapper.
open OMA.S_ouyang_one_sided_restricted_sumsets_all_primes
open OMA.R_ouyang_one_sided_restricted_sumsets_all_primes_R1

lemma capped_of_failure [NeZero p] (A B : Finset (ZMod p)) (f : B → A)
    (hp2 : A.card + 2 * B.card ≤ p)
    (hfail : ((restrictedSumset A B f).card : ℤ) < (A.card : ℤ) + B.card - 3) :
    ∃ C : Finset (ZMod p), Capped A B C ∧ B.card + 4 ≤ C.card ∧
      A.card + B.card + C.card = p + 4 := by
  have hn : p + 4 - (A.card + B.card) ≤ (restrictedSumset A B f)ᶜ.card := by
    rw [card_compl, ZMod.card]
    omega
  obtain ⟨C, hC, hcard⟩ := exists_subset_card_eq hn
  refine ⟨C, ?_, by omega, by omega⟩
  intro t ht
  have hcross : ∀ x ∈ A.filter (fun a => a + t ∈ C), x = ((f ⟨t, ht⟩ : A) : ZMod p) := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxA, hxt⟩
    by_contra hne
    exact (mem_compl.mp (hC hxt)) (sub_mem A B f x t hxA ht hne)
  exact card_le_one_iff.mpr (fun hx hy => (hcross _ hx).trans (hcross _ hy).symm)

theorem small_of_failure [Fact p.Prime] (A B : Finset (ZMod p)) (f : B → A)
    (hb : 4 ≤ B.card) (hba : B.card ≤ A.card) (hp2 : A.card + 2 * B.card ≤ p)
    (hfail : ((restrictedSumset A B f).card : ℤ) < (A.card : ℤ) + B.card - 3) :
    ∃ X Z : Finset (ZMod p), SmallTriple X B Z := by
  obtain ⟨C, hcap, hc, hsum⟩ := capped_of_failure A B f hp2 hfail
  exact small_of_capped A B C hcap hb hba hc hsum

theorem H2_of_no_small
    (h : ∀ p : ℕ, p.Prime → ∀ A B C : Finset (ZMod p), ¬ SmallTriple A B C) : H2 := by
  intro p hp A B _ _ hba hp2 f him
  let : Fact p.Prime := ⟨hp⟩
  have hb : 4 ≤ B.card := by
    have hle := him.trans card_image_le
    rwa [univ_eq_attach, card_attach] at hle
  by_contra! hfail
  obtain ⟨X, Z, hsmall⟩ := small_of_failure A B f hb hba hp2 hfail
  exact h p hp X B Z hsmall

theorem H2_failure_small (hfail : ¬ H2) :
    ∃ p : ℕ, p.Prime ∧ ∃ A B C : Finset (ZMod p), SmallTriple A B C := by
  by_contra hn
  exact hfail (H2_of_no_small (fun p hp A B C h => hn ⟨p, hp, A, B, C, h⟩))

end Ouyang

section IntegerProgressionSupport


namespace Ouyang
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R1.H1.R2.H1.lean#L3-L401 (via LTS Wiki)
/-!
The intersection–union proof of Kneser's theorem follows Matt DeVos,
https://arxiv.org/abs/1303.3539. We induct on the sumset size and then
the first summand size. Enlarging the second summand by the stabilizer
costs nothing in this induction, so we can avoid a quotient argument.
-/

open Finset
open scoped Pointwise

namespace CyclicSum

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def pts (H : AddSubgroup G) : Finset G := by
  classical
  exact univ.filter (· ∈ H)

omit [DecidableEq G] in
@[simp] lemma mem_pts {H : AddSubgroup G} {x : G} : x ∈ pts H ↔ x ∈ H := by
  classical
  simp [pts]

omit [DecidableEq G] in
lemma size_pts (H : AddSubgroup G) : (pts H).card = Nat.card H := by
  have e : (pts H : Set G) = (H : Set G) := by ext; simp
  rw [← Set.ncard_coe_finset, e, ← Nat.card_coe_set_eq]
  rfl

omit [DecidableEq G] in
lemma mono_pts {J H : AddSubgroup G} (h : J ≤ H) : pts J ⊆ pts H :=
  fun _ hx => mem_pts.mpr (h (mem_pts.mp hx))

lemma expand (A : Finset G) (H : AddSubgroup G) : A ⊆ A + pts H := by
  intro x hx
  simpa using add_mem_add hx (mem_pts.mpr H.zero_mem)

abbrev stab (S : Finset G) := AddAction.stabilizer G S

omit [Fintype G] in
lemma period {S : Finset G} {t : G} :
    t ∈ stab S ↔ ∀ x ∈ S, x + t ∈ S := by
  change t +ᵥ S = S ↔ _
  constructor
  · intro h x hx
    rw [add_comm]
    exact h ▸ (add_mem_vadd_finset_iff t).mpr hx
  · intro h
    refine eq_of_subset_of_card_le ?_ (card_vadd_finset t S).ge
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_vadd_finset.mp hy
    change t + x ∈ S
    rw [add_comm]
    exact h x hx

lemma saturated (S : Finset G) : S + pts (stab S) = S :=
  Subset.antisymm (add_subset_iff.mpr fun x hx _ ht =>
    period.mp (mem_pts.mp ht) x hx) (expand _ _)

noncomputable def cos (H : AddSubgroup G) (a : G) := a +ᵥ pts H

lemma in_cos {H : AddSubgroup G} {a x : G} : x ∈ cos H a ↔ x - a ∈ H := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := mem_vadd_finset.mp h
    change a + y - a ∈ H
    simpa using mem_pts.mp hy
  · intro h
    exact mem_vadd_finset.mpr ⟨x - a, mem_pts.mpr h, show a + (x - a) = x by abel⟩

lemma center (H : AddSubgroup G) (a : G) : a ∈ cos H a := by
  simp [in_cos]

lemma cos_card (H : AddSubgroup G) (a : G) : (cos H a).card = (pts H).card :=
  card_vadd_finset _ _

lemma cos_sub {a : G} {A : Finset G} (ha : a ∈ A) (H : AddSubgroup G) :
    cos H a ⊆ A + pts H := vadd_finset_subset_add ha

lemma same_cos {H : AddSubgroup G} {a b x : G} (ha : x ∈ cos H a) (hb : x ∈ cos H b) :
    cos H a = cos H b := by
  ext y
  rw [in_cos, in_cos]
  rw [in_cos] at ha hb
  constructor
  · intro h
    convert H.add_mem (H.sub_mem h ha) hb using 1
    abel
  · intro h
    convert H.add_mem (H.sub_mem h hb) ha using 1
    abel

lemma dvd_expand (A : Finset G) (H : AddSubgroup G) :
    (pts H).card ∣ (A + pts H).card := by
  apply card_dvd_card_add_right
  rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hne
  exact disjoint_left.mpr fun _ ha hb => hne (same_cos ha hb)

lemma dvd_pts {J H : AddSubgroup G} (h : J ≤ H) : (pts J).card ∣ (pts H).card := by
  have he : pts H + pts J = pts H := Subset.antisymm
    (add_subset_iff.mpr fun _ hx _ hy =>
      mem_pts.mpr (H.add_mem (mem_pts.mp hx) (h (mem_pts.mp hy)))) (expand _ _)
  exact he ▸ dvd_expand (pts H) J

/-- The weak inequality at every pair with smaller sumset. -/
def Smaller (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G] (n : ℕ) : Prop :=
  ∀ P Q : Finset G, P.Nonempty → Q.Nonempty → (P + Q).card < n →
    P.card + Q.card ≤ (P + Q).card + (pts (stab (P + Q))).card

lemma enlarge {n : ℕ} (ih : Smaller G n) {P Q : Finset G}
    (hp : P.Nonempty) (hq : Q.Nonempty) (lt : (P + Q).card < n) :
    let J := stab (P + Q)
    (P + pts J).card + (Q + pts J).card ≤ (P + Q).card + (pts J).card := by
  let J := stab (P + Q)
  have e : (P + pts J) + (Q + pts J) = P + Q := by
    rw [add_add_add_comm, ← add_assoc, show P + Q + pts J = P + Q from saturated _,
      show P + Q + pts J = P + Q from saturated _]
  have h := ih _ _ (hp.mono (expand P J)) (hq.mono (expand Q J)) (by rw [e]; exact lt :
    ((P + pts J) + (Q + pts J)).card < n)
  rw [e] at h
  exact h

/-- A partial coset sum is disjoint from any periodic subset. Its own
stabilizer is a proper subgroup of the period group. -/
lemma partial_sum {H : AddSubgroup G} {C S T : Finset G} {c : G}
    (cs : C ⊆ S) (hc : H ≤ stab C) (miss : ¬ cos H c ⊆ S)
    (ts : T ⊆ S) (nt : T.Nonempty) (tc : T ⊆ cos H c) :
    Disjoint C T ∧ stab T ≤ H ∧ (pts (stab T)).card < (pts H).card := by
  have absent (x : G) (hx : x ∈ cos H c) {D : Finset G} (ds : D ⊆ S)
      (hd : H ≤ stab D) (xd : x ∈ D) : False := by
    apply miss
    rw [← same_cos (center H x) hx]
    intro y hy
    have h := period.mp (hd (in_cos.mp hy)) x xd
    exact ds (by simpa using h)
  obtain ⟨x, hx⟩ := nt
  have sub : stab T ≤ H := by
    intro j hj
    have m := H.sub_mem (in_cos.mp (tc (period.mp hj x hx))) (in_cos.mp (tc hx))
    simpa using m
  refine ⟨disjoint_left.mpr fun y hy hyt => absent y (tc hyt) cs hc hy, sub, ?_⟩
  exact card_lt_card ⟨mono_pts sub, fun h =>
      absent x (tc hx) ts (fun _ hz => mem_pts.mp (h (mem_pts.mpr hz))) hx⟩

/-- Count how much of a single coset can be covered by the expanded union. -/
lemma slice_bound {A B : Finset G} {H J : AddSubgroup G} (jh : J ≤ H)
    {a : G} (ha : a ∈ A ∪ B) :
    (pts H).card + ((A ∪ B) + pts J).card ≤
      ((A ∪ B) + pts H).card + ((A ∩ cos H a) + pts J).card +
      ((B ∩ cos H a) + pts J).card := by
  let U := A ∪ B
  have sub : (U + pts J) ∩ cos H a ⊆
      ((A ∩ cos H a) + pts J) ∪ ((B ∩ cos H a) + pts J) := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_inter.mp hx
    obtain ⟨y, hy, j, hj, rfl⟩ := mem_add.mp h1
    have hyc : y ∈ cos H a := by
      rw [in_cos]
      have he := H.sub_mem (in_cos.mp h2) (jh (mem_pts.mp hj))
      convert he using 1
      abel
    rcases mem_union.mp hy with h | h
    · exact mem_union_left _ (add_mem_add (mem_inter.mpr ⟨h, hyc⟩) hj)
    · exact mem_union_right _ (add_mem_add (mem_inter.mpr ⟨h, hyc⟩) hj)
  have i := (card_le_card sub).trans (card_union_le _ _)
  have u := card_le_card (union_subset (add_subset_add_left (s := U) (mono_pts jh))
    (cos_sub ha H))
  have e := card_union_add_card_inter (U + pts J) (cos H a)
  rw [cos_card] at e
  dsimp only [U] at i u e
  omega

/-- A convergent records a periodic part of the sumset with enough points
to compensate for expanding the union by its period group. -/
structure Good (S U : Finset G) (i : ℕ) (C : Finset G) (H : AddSubgroup G) : Prop where
  ne : C.Nonempty
  sub : C ⊆ S
  per : H ≤ stab C
  bound : i + (U + pts H).card ≤ C.card + (pts H).card

def Minimal (S U : Finset G) (i : ℕ) (H : AddSubgroup G) : Prop :=
  ∀ D J, Good S U i D J → (pts H).card ≤ (pts J).card

/-- Adding the sum of two slices to a minimal convergent cannot give
another convergent with a smaller group. This bounds the slice sizes. -/
lemma local_bound {S U C P Q : Finset G} {i : ℕ} {H : AddSubgroup G} {c : G}
    (ih : Smaller G S.card) (bad : S.card < i + U.card)
    (g : Good S U i C H) (m : Minimal S U i H)
    (miss : ¬ cos H c ⊆ S) (hp : P.Nonempty) (hq : Q.Nonempty)
    (ts : P + Q ⊆ S) (tc : P + Q ⊆ cos H c) :
    2 * (P.card + Q.card) + (U + pts H).card < 2 * (pts H).card + U.card ∧
    ∃ J : AddSubgroup G, J ≤ H ∧
      (U + pts H).card + (P + pts J).card + (Q + pts J).card <
        (pts H).card + (U + pts J).card := by
  obtain ⟨dis, jh, small⟩ := partial_sum g.sub g.per miss ts (hp.add hq) tc
  have ds := union_subset g.sub ts
  have count := card_le_card ds
  rw [card_union_of_disjoint dis] at count
  have pos := card_pos.mpr g.ne
  have e := enlarge ih hp hq (by omega)
  dsimp only at e
  have pr : stab (P + Q) ≤ stab (C ∪ (P + Q)) := by
    intro j hj
    apply period.mpr
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ (period.mp (g.per (jh hj)) x h)
    · exact mem_union_right _ (period.mp hj x h)
  have fail : (C ∪ (P + Q)).card + (pts (stab (P + Q))).card <
      i + (U + pts (stab (P + Q))).card := by
    by_contra! h
    exact small.not_ge (m _ _ ⟨g.ne.mono subset_union_left, ds, pr, h⟩)
  rw [card_union_of_disjoint dis] at fail
  have gb := g.bound
  have key : (U + pts H).card + (P + pts (stab (P + Q))).card +
      (Q + pts (stab (P + Q))).card <
      (pts H).card + (U + pts (stab (P + Q))).card := by omega
  refine ⟨?_, _, jh, key⟩
  have u := card_le_card (add_subset_add_left (s := U) (mono_pts jh))
  have dv := Nat.dvd_sub (dvd_pts jh)
    (dvd_add (dvd_expand P (stab (P + Q))) (dvd_expand Q (stab (P + Q))))
  have gap := Nat.le_of_dvd (by omega) dv
  have p := card_le_card (expand P (stab (P + Q)))
  have q := card_le_card (expand Q (stab (P + Q)))
  omega

lemma sum_cos {A B : Finset G} {H : AddSubgroup G} {a b : G} :
    (A ∩ cos H a) + (B ∩ cos H b) ⊆ cos H (a + b) := by
  apply add_subset_iff.mpr
  intro x hx y hy
  rw [in_cos, add_sub_add_comm]
  exact H.add_mem (in_cos.mp (mem_inter.mp hx).2) (in_cos.mp (mem_inter.mp hy).2)

/-- The two distinct cosets together account for at least this much
of the expansion of the union. -/
lemma two_cosets {A B : Finset G} {H : AddSubgroup G} {a b : G}
    (ha : a ∈ A ∪ B) (hb : b ∈ A ∪ B) (ne : cos H a ≠ cos H b) :
    2 * (pts H).card + (A ∪ B).card ≤ ((A ∪ B) + pts H).card +
      (A ∩ cos H a).card + (B ∩ cos H a).card +
      (A ∩ cos H b).card + (B ∩ cos H b).card := by
  have dis : Disjoint (cos H a) (cos H b) :=
    disjoint_left.mpr fun _ x y => ne (same_cos x y)
  have cover := card_le_card (union_subset (expand (A ∪ B) H)
    (union_subset (cos_sub ha H) (cos_sub hb H)))
  have e := card_union_add_card_inter (A ∪ B) (cos H a ∪ cos H b)
  rw [card_union_of_disjoint dis, cos_card, cos_card, inter_union_distrib_left,
    union_inter_distrib_right, union_inter_distrib_right] at e
  have i := card_union_le ((A ∩ cos H a) ∪ (B ∩ cos H a))
    ((A ∩ cos H b) ∪ (B ∩ cos H b))
  have j := card_union_le (A ∩ cos H a) (B ∩ cos H a)
  have k := card_union_le (A ∩ cos H b) (B ∩ cos H b)
  omega

lemma minimal_exists {S U : Finset G} {i : ℕ} {C : Finset G} {H : AddSubgroup G}
    (g : Good S U i C H) :
    ∃ D J, Good S U i D J ∧ Minimal S U i J := by
  classical
  have ex : ∃ n : ℕ, ∃ D J, Good S U i D J ∧ (pts J).card = n :=
    ⟨_, C, H, g, rfl⟩
  obtain ⟨D, J, h, e⟩ := Nat.find_spec ex
  refine ⟨D, J, h, ?_⟩
  intro E K k
  rw [e]
  exact Nat.find_min' ex ⟨E, K, k, rfl⟩

lemma from_good {A B C : Finset G} {H : AddSubgroup G}
    (ih : Smaller G (A + B).card)
    (initial : Good (A + B) (A ∪ B) (A ∩ B).card C H) :
    A.card + B.card ≤ (A + B).card + (pts (stab (A + B))).card := by
  obtain ⟨D, K, g, m⟩ := minimal_exists initial
  have ui := card_union_add_card_inter A B
  by_contra! fail
  have bad : (A + B).card < (A ∩ B).card + (A ∪ B).card := by omega
  have missing : ∃ a ∈ A, ∃ b ∈ B, ¬ cos K (a + b) ⊆ A + B := by
    by_contra! full
    have sub : K ≤ stab (A + B) := by
      intro k hk
      apply period.mpr
      intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
      apply full a ha b hb
      simpa [in_cos] using hk
    have h1 := card_le_card (mono_pts sub)
    have h2 := card_le_card (expand (A ∪ B) K)
    have h3 := card_le_card g.sub
    have h4 := g.bound
    omega
  obtain ⟨a, ha, b, hb, miss⟩ := missing
  have au : a ∈ A ∪ B := mem_union_left _ ha
  have bu : b ∈ A ∪ B := mem_union_right _ hb
  have pa : (A ∩ cos K a).Nonempty := ⟨a, mem_inter.mpr ⟨ha, center _ _⟩⟩
  have qb : (B ∩ cos K b).Nonempty := ⟨b, mem_inter.mpr ⟨hb, center _ _⟩⟩
  obtain ⟨first, J, jk, strict⟩ := local_bound ih bad g m miss pa qb
    (add_subset_add inter_subset_left inter_subset_left) sum_cos
  have la := slice_bound jk au
  have lb := slice_bound jk bu
  have ne : cos K a ≠ cos K b := by
    intro e
    rw [e] at la strict
    omega
  have pb : (A ∩ cos K b).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, empty_add, card_empty] at lb
    omega
  have qa : (B ∩ cos K a).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, empty_add, card_empty] at la
    omega
  rw [add_comm a b] at miss
  have second := (local_bound ih bad g m miss pb qa
    (add_subset_add inter_subset_left inter_subset_left) sum_cos).1
  have cover := two_cosets au bu ne
  omega

/-- The intersection–union step when the sets already overlap properly. -/
lemma overlap {A B : Finset G}
    (ih : Smaller G (A + B).card)
    (inner : ∀ P Q : Finset G, P.Nonempty → Q.Nonempty →
      (P + Q).card ≤ (A + B).card → P.card < A.card →
      P.card + Q.card ≤ (P + Q).card + (pts (stab (P + Q))).card)
    (hi : (A ∩ B).Nonempty) (lt : (A ∩ B).card < A.card) :
    A.card + B.card ≤ (A + B).card + (pts (stab (A + B))).card := by
  let I := A ∩ B
  let U := A ∪ B
  have hu : U.Nonempty := hi.mono inter_subset_union
  have sub : I + U ⊆ A + B := by
    apply add_subset_iff.mpr
    intro x hx y hy
    rcases mem_union.mp hy with ha | hb
    · rw [add_comm x y]
      exact add_mem_add ha (mem_inter.mp hx).2
    · exact add_mem_add (mem_inter.mp hx).1 hb
  refine from_good ih (C := I + U) (H := stab (I + U)) ⟨hi.add hu, sub, le_rfl, ?_⟩
  have e : I + (U + pts (stab (I + U))) = I + U := by rw [← add_assoc, saturated]
  have h := inner _ _ hi (hu.mono (expand U (stab (I + U))))
    (by rw [e]; exact card_le_card sub) lt
  rw [e] at h
  exact h

/-- Unless the first summand fits inside one stabilizer coset, we can
translate the second to have a nonempty proper intersection with it. -/
lemma translate_pair {A B : Finset G} (ha : A.Nonempty)
    (fail : (A + B).card + (pts (stab (A + B))).card < A.card + B.card) :
    ∃ e : G, (A ∩ (e +ᵥ B)).Nonempty ∧ (A ∩ (e +ᵥ B)).card < A.card := by
  obtain ⟨a, h⟩ := ha
  have ex : ∃ x ∈ A, ∃ b ∈ B, b + (x - a) ∉ B := by
    by_contra! all
    have sub : A ⊆ cos (stab (A + B)) a := by
      intro x hx
      apply in_cos.mpr
      apply period.mpr
      intro y hy
      obtain ⟨u, hu, b, hb, rfl⟩ := mem_add.mp hy
      rw [add_assoc]
      exact add_mem_add hu (all x hx b hb)
    have h1 := card_le_card sub
    rw [cos_card] at h1
    have h2 : B.card ≤ (A + B).card := card_le_card_add_left (t := B) ⟨a, h⟩
    omega
  obtain ⟨x, hx, b, hb, miss⟩ := ex
  refine ⟨a - b, ⟨a, mem_inter.mpr ⟨h, mem_vadd_finset.mpr
    ⟨b, hb, sub_add_cancel a b⟩⟩⟩, card_lt_card ⟨inter_subset_left, ?_⟩⟩
  intro sub
  obtain ⟨y, hy, ey⟩ := mem_vadd_finset.mp (mem_inter.mp (sub hx)).2
  change a - b + y = x at ey
  apply miss
  rw [← ey, show b + (a - b + y - a) = y by abel]
  exact hy

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R1.H1.R2.H1.lean#L372-L399 (via LTS Wiki)
lemma kneser (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) :
    A.card + B.card ≤ (A + B).card + (pts (stab (A + B))).card := by
  generalize hn : (A + B).card = n
  induction n using Nat.strong_induction_on generalizing A B with
  | h n outer =>
    have ih : Smaller G n := by
      intro P Q hp hq lt
      exact outer _ lt P Q hp hq rfl
    generalize hm : A.card = m
    induction m using Nat.strong_induction_on generalizing A B with
    | h m inner =>
      subst m n
      by_contra! fail
      obtain ⟨e, hi, lt⟩ := translate_pair ha fail
      have eq : A + (e +ᵥ B) = e +ᵥ (A + B) := add_vadd_comm _ _ _
      have ec : (A + (e +ᵥ B)).card = (A + B).card := by rw [eq, card_vadd_finset]
      have bound := overlap (A := A) (B := e +ᵥ B) (by rw [ec]; exact ih)
        (by
          intro P Q hp hq le sm
          rw [ec] at le
          rcases le.eq_or_lt with h | h
          · rw [h]
            exact inner _ sm P Q hp hq h rfl
          · exact ih P Q hp hq h) hi lt
      rw [ec, eq, card_vadd_finset] at bound
      have es : stab (e +ᵥ (A + B)) = stab (A + B) := AddAction.stabilizer_vadd_eq_right _ _
      rw [es] at bound
      exact fail.not_ge bound

end CyclicSum

end Ouyang


open Finset Nat
open scoped Pointwise

namespace Ouyang.IntegerLift
open CyclicSum

lemma kneser_filled {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A B : Finset G) (ha : A.Nonempty) (hb : B.Nonempty) :
    (A + pts (stab (A+B))).card + (B + pts (stab (A+B))).card ≤
      (A+B).card + (pts (stab (A+B))).card := by
  let H := pts (stab (A+B))
  have h : A + H + (B + H) = A + B := by
    calc
      _ = A + B + H + H := by ac_rfl
      _ = A + B := by dsimp only [H]; rw [saturated, saturated]
  have hk := kneser (A+H) (B+H)
    (ha.mono (expand _ _)) (hb.mono (expand _ _))
  rw [h] at hk
  exact hk

-- Adapted from the formalization in plby/lean-proofs, with the stabilizer
-- implementation replaced by the finite-group argument above.
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R3.H2.R1.H1.lean#L1728-L1933 (via LTS Wiki)
/-! ## Residue representatives for Ruzsa's diameter estimate -/

def modImage (S : Finset ℕ) (v : ℕ) : Finset (ZMod v) :=
  S.image fun x : ℕ ↦ (x : ZMod v)

def modFiber (S : Finset ℕ) (v : ℕ) (c : ZMod v) : Finset ℕ :=
  S.filter fun x ↦ (x : ZMod v) = c

@[simp] lemma mem_modImage {S : Finset ℕ} {v : ℕ} {c : ZMod v} :
    c ∈ modImage S v ↔ ∃ x ∈ S, (x : ZMod v) = c := by
  simp [modImage]

@[simp] lemma mem_modFiber {S : Finset ℕ} {v x : ℕ} {c : ZMod v} :
    x ∈ modFiber S v c ↔ x ∈ S ∧ (x : ZMod v) = c := by
  simp [modFiber]

lemma modFiber_nonempty {S : Finset ℕ} {v : ℕ} {c : ZMod v}
    (hc : c ∈ modImage S v) : (modFiber S v c).Nonempty := by
  obtain ⟨x, hx, hxc⟩ := mem_modImage.mp hc
  exact ⟨x, mem_modFiber.mpr ⟨hx, hxc⟩⟩

/-- The least integer of `S` in a residue represented by `S`. -/
noncomputable def residueRep (S : Finset ℕ) (v : ℕ)
    (c : ↑(modImage S v)) : ℕ :=
  (modFiber S v c.1).min' (modFiber_nonempty c.2)

lemma residueRep_mem (S : Finset ℕ) (v : ℕ) (c : ↑(modImage S v)) :
    residueRep S v c ∈ S := by
  exact (mem_modFiber.mp ((modFiber S v c.1).min'_mem (modFiber_nonempty c.2))).1

lemma residueRep_cast (S : Finset ℕ) (v : ℕ) (c : ↑(modImage S v)) :
    ((residueRep S v c : ℕ) : ZMod v) = c.1 := by
  exact (mem_modFiber.mp ((modFiber S v c.1).min'_mem (modFiber_nonempty c.2))).2

lemma residueRep_le {S : Finset ℕ} {v z : ℕ} (c : ↑(modImage S v))
    (hz : z ∈ S) (hzc : (z : ZMod v) = c.1) : residueRep S v c ≤ z := by
  apply (modFiber S v c.1).min'_le z
  exact mem_modFiber.mpr ⟨hz, hzc⟩

lemma residueRep_injective (S : Finset ℕ) (v : ℕ) :
    Function.Injective (residueRep S v) := by
  intro c d hcd
  apply Subtype.ext
  rw [← residueRep_cast S v c, ← residueRep_cast S v d, hcd]

noncomputable def residueReps (S : Finset ℕ) (v : ℕ) : Finset ℕ :=
  (modImage S v).attach.image (residueRep S v)

lemma card_residueReps (S : Finset ℕ) (v : ℕ) :
    (residueReps S v).card = (modImage S v).card := by
  rw [residueReps, card_image_of_injective _ (residueRep_injective S v)]
  simp

lemma residueReps_subset (S : Finset ℕ) (v : ℕ) : residueReps S v ⊆ S := by
  intro z hz
  simp only [residueReps, mem_image] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  exact residueRep_mem S v c

lemma cast_mem_modImage_of_mem_residueReps {S : Finset ℕ} {v z : ℕ}
    (hz : z ∈ residueReps S v) : (z : ZMod v) ∈ modImage S v := by
  simp only [residueReps, mem_image] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  rw [residueRep_cast]
  exact c.2

lemma residueRep_of_cast {S : Finset ℕ} {v z : ℕ} (hz : z ∈ S) :
    residueRep S v ⟨(z : ZMod v), mem_modImage.mpr ⟨z, hz, rfl⟩⟩ ≤ z := by
  exact residueRep_le _ hz rfl

/-- Reduction modulo `v` commutes with a natural-number sumset. -/
lemma modImage_add (A B : Finset ℕ) (v : ℕ) :
    modImage (A + B) v = modImage A v + modImage B v := by
  ext c
  constructor
  · intro hc
    obtain ⟨z, hz, hzc⟩ := mem_modImage.mp hc
    simp only [Finset.mem_add] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    apply Finset.mem_add.mpr
    refine ⟨(a : ZMod v), mem_modImage.mpr ⟨a, ha, rfl⟩,
      (b : ZMod v), mem_modImage.mpr ⟨b, hb, rfl⟩, ?_⟩
    simpa using hzc
  · intro hc
    simp only [Finset.mem_add] at hc
    obtain ⟨a, ha, b, hb, rfl⟩ := hc
    obtain ⟨x, hx, hxa⟩ := mem_modImage.mp ha
    obtain ⟨y, hy, hyb⟩ := mem_modImage.mp hb
    apply mem_modImage.mpr
    refine ⟨x + y, Finset.add_mem_add hx hy, ?_⟩
    push_cast
    rw [hxa, hyb]

/-- The `v`-shifted copy of `A` used for the extra lift in every residue
represented by `A`. -/
def shiftedBy (A : Finset ℕ) (v : ℕ) : Finset ℕ := A.image fun a ↦ a + v

lemma card_shiftedBy (A : Finset ℕ) (v : ℕ) : (shiftedBy A v).card = A.card := by
  rw [shiftedBy, Finset.card_image_of_injective]
  intro x y h
  change x + v = y + v at h
  omega

lemma shiftedBy_subset_add {A B : Finset ℕ} {v : ℕ} (hvB : v ∈ B) :
    shiftedBy A v ⊆ A + B := by
  intro z hz
  simp only [shiftedBy, mem_image] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  exact Finset.add_mem_add ha hvB

lemma residueReps_disjoint_shiftedBy {A B : Finset ℕ} {u v : ℕ}
    (hA : A ⊆ Icc 0 u) (_huv : u ≤ v) (hv : 0 < v)
    (_hA0 : 0 ∈ A) (hB0 : 0 ∈ B) :
    Disjoint (residueReps (A + B) v) (shiftedBy A v) := by
  rw [Finset.disjoint_left]
  intro z hzR hzE
  simp only [shiftedBy, mem_image] at hzE
  obtain ⟨a, ha, rfl⟩ := hzE
  simp only [residueReps, mem_image] at hzR
  obtain ⟨c, hc, hrep⟩ := hzR
  have hcast : c.1 = (a : ZMod v) := by
    rw [← residueRep_cast (A + B) v c, hrep]
    simp
  let ca : ↑(modImage (A + B) v) :=
    ⟨(a : ZMod v), mem_modImage.mpr ⟨a, Finset.add_mem_add ha hB0, rfl⟩⟩
  have hca : c = ca := by
    apply Subtype.ext
    exact hcast
  subst c
  have hle : residueRep (A + B) v ca ≤ a :=
    residueRep_le ca (Finset.add_mem_add ha hB0) rfl
  have haU := mem_Icc.mp (hA ha)
  dsimp [ca] at hrep hle
  omega

/-- Ruzsa's basic lift count, equation (4.3): there is one sum for each
sum residue and one further sum for each member of the smaller-diameter
summand. -/
lemma card_modImage_add_add_card_le {A B : Finset ℕ} {u v : ℕ}
    (hA : A ⊆ Icc 0 u) (huv : u ≤ v) (hv : 0 < v) (hA0 : 0 ∈ A)
    (hB0 : 0 ∈ B) (hvB : v ∈ B) :
    (modImage (A + B) v).card + A.card ≤ (A + B).card := by
  have hR := residueReps_subset (A + B) v
  have hE := shiftedBy_subset_add (A := A) hvB
  have hdisj := residueReps_disjoint_shiftedBy hA huv hv hA0 hB0
  rw [← card_residueReps (A + B) v, ← card_shiftedBy A v,
    ← card_union_of_disjoint hdisj]
  exact card_le_card (union_subset hR hE)

lemma natCast_injOn_Ico {v : ℕ} :
    Set.InjOn (fun x : ℕ ↦ (x : ZMod v)) (Ico 0 v) := by
  intro x hx y hy hxy
  have hx' := mem_Ico.mp hx
  have hy' := mem_Ico.mp hy
  have hv : 0 < v := by omega
  have hvx := congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt hx'.2, ZMod.val_natCast_of_lt hy'.2] at hvx
  exact hvx

lemma card_modImage_eq_card_of_lt {S : Finset ℕ} {u v : ℕ}
    (hS : S ⊆ Icc 0 u) (huv : u < v) : (modImage S v).card = S.card := by
  apply card_image_iff.mpr
  apply (natCast_injOn_Ico (v := v)).mono
  intro x hx
  have hx' := mem_Icc.mp (hS hx)
  exact mem_Ico.mpr ⟨hx'.1, hx'.2.trans_lt huv⟩

lemma erase_top_subset_Ico {S : Finset ℕ} {v : ℕ} (hS : S ⊆ Icc 0 v) :
    S.erase v ⊆ Ico 0 v := by
  intro x hx
  have hxS := mem_of_mem_erase hx
  have hxI := mem_Icc.mp (hS hxS)
  have hxne := ne_of_mem_erase hx
  exact mem_Ico.mpr ⟨hxI.1, lt_of_le_of_ne hxI.2 hxne⟩

lemma modImage_erase_top {S : Finset ℕ} {v : ℕ} (hv : 0 < v)
    (h0 : 0 ∈ S) (_hvS : v ∈ S) : modImage (S.erase v) v = modImage S v := by
  ext c
  constructor
  · intro hc
    obtain ⟨x, hx, hxc⟩ := mem_modImage.mp hc
    exact mem_modImage.mpr ⟨x, mem_of_mem_erase hx, hxc⟩
  · intro hc
    obtain ⟨x, hx, hxc⟩ := mem_modImage.mp hc
    by_cases hxv : x = v
    · subst x
      apply mem_modImage.mpr
      refine ⟨0, mem_erase.mpr ⟨by omega, h0⟩, ?_⟩
      simpa using hxc
    · exact mem_modImage.mpr ⟨x, mem_erase.mpr ⟨hxv, hx⟩, hxc⟩

lemma card_modImage_add_one_eq {S : Finset ℕ} {v : ℕ} (hv : 0 < v)
    (hS : S ⊆ Icc 0 v) (h0 : 0 ∈ S) (hvS : v ∈ S) :
    (modImage S v).card + 1 = S.card := by
  have hinj : Set.InjOn (fun x : ℕ ↦ (x : ZMod v)) (S.erase v) :=
    (natCast_injOn_Ico (v := v)).mono (erase_top_subset_Ico hS)
  rw [← modImage_erase_top hv h0 hvS, modImage, card_image_iff.mpr hinj,
    card_erase_of_mem hvS]
  have : 0 < S.card := card_pos.mpr ⟨v, hvS⟩
  omega

lemma zero_mem_modImage {S : Finset ℕ} {v : ℕ} (h0 : 0 ∈ S) :
    (0 : ZMod v) ∈ modImage S v := mem_modImage.mpr ⟨0, h0, by simp⟩

lemma modImage_nonempty {S : Finset ℕ} {v : ℕ} (hS : S.Nonempty) :
    (modImage S v).Nonempty := hS.image _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R3.H2.R1.H1.lean#L1957-L2211 (via LTS Wiki)
/-- If all residues of a set of integers lie in a subgroup and their
integer gcd is one, that subgroup is all of `ZMod v`. -/
lemma stabilizer_eq_top_of_gcd_one {S : Finset ℕ} {v : ℕ}
    (hgcd : S.gcd (fun n ↦ (n : ℤ)) = 1)
    (K : AddSubgroup (ZMod v)) (hS : ∀ n ∈ S, (n : ZMod v) ∈ K) : K = ⊤ := by
  obtain ⟨g, hg⟩ := Finset.gcd_eq_sum_mul S (fun n ↦ (n : ℤ))
  have hterms : ∀ n ∈ S, (n : ZMod v) * (g n : ZMod v) ∈ K := by
    intro n hn
    have hnK := hS n hn
    have hz := K.zsmul_mem hnK (g n)
    simpa [smul_eq_mul, mul_comm] using hz
  have hsum : ((∑ n ∈ S, (n : ℤ) * g n : ℤ) : ZMod v) ∈ K := by
    push_cast
    exact K.sum_mem fun n hn ↦ hterms n hn
  have hone : (1 : ZMod v) ∈ K := by
    rw [hgcd] at hg
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod v)) hg
    norm_num at hcast
    rw [hcast]
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hsum
  apply (AddSubgroup.eq_top_iff' K).mpr
  intro x
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective x
  rw [← hz]
  simpa [smul_eq_mul] using K.zsmul_mem hone z

/-! ## The refined lift across a missing stabilizer coset -/

/-- The least integer representative of a residue of `S` which is outside
the prescribed residue set `D`. -/
noncomputable def residueRepOutside (S : Finset ℕ) (v : ℕ)
    (D : Finset (ZMod v)) (c : ↑(modImage S v \ D)) : ℕ :=
  residueRep S v ⟨c.1, (mem_sdiff.mp c.2).1⟩

/-- One least representative for every residue of `S` outside `D`. -/
noncomputable def residueRepsOutside (S : Finset ℕ) (v : ℕ)
    (D : Finset (ZMod v)) : Finset ℕ :=
  (modImage S v \ D).attach.image (residueRepOutside S v D)

lemma residueRepOutside_mem (S : Finset ℕ) (v : ℕ) (D : Finset (ZMod v))
    (c : ↑(modImage S v \ D)) : residueRepOutside S v D c ∈ S := by
  exact residueRep_mem S v ⟨c.1, (mem_sdiff.mp c.2).1⟩

lemma residueRepOutside_cast (S : Finset ℕ) (v : ℕ) (D : Finset (ZMod v))
    (c : ↑(modImage S v \ D)) :
    ((residueRepOutside S v D c : ℕ) : ZMod v) = c.1 := by
  exact residueRep_cast S v ⟨c.1, (mem_sdiff.mp c.2).1⟩

lemma residueRepOutside_injective (S : Finset ℕ) (v : ℕ) (D : Finset (ZMod v)) :
    Function.Injective (residueRepOutside S v D) := by
  intro c e hce
  apply Subtype.ext
  rw [← residueRepOutside_cast S v D c,
    ← residueRepOutside_cast S v D e, hce]

lemma card_residueRepsOutside (S : Finset ℕ) (v : ℕ) (D : Finset (ZMod v)) :
    (residueRepsOutside S v D).card = (modImage S v \ D).card := by
  rw [residueRepsOutside,
    card_image_of_injective _ (residueRepOutside_injective S v D)]
  simp

lemma residueRepsOutside_subset (S : Finset ℕ) (v : ℕ) (D : Finset (ZMod v)) :
    residueRepsOutside S v D ⊆ S := by
  intro z hz
  simp only [residueRepsOutside, mem_image] at hz
  obtain ⟨c, -, rfl⟩ := hz
  exact residueRepOutside_mem S v D c

lemma cast_not_mem_of_mem_residueRepsOutside {S : Finset ℕ} {v : ℕ}
    {D : Finset (ZMod v)} {z : ℕ} (hz : z ∈ residueRepsOutside S v D) :
    (z : ZMod v) ∉ D := by
  simp only [residueRepsOutside, mem_image] at hz
  obtain ⟨c, -, rfl⟩ := hz
  rw [residueRepOutside_cast]
  exact (mem_sdiff.mp c.2).2

/-- Sums in a chosen residue set. -/
def sumsOverResidues (A B : Finset ℕ) (v : ℕ)
    (D : Finset (ZMod v)) : Finset ℕ :=
  (A + B).filter fun z ↦ (z : ZMod v) ∈ D

@[simp] lemma mem_sumsOverResidues {A B : Finset ℕ} {v : ℕ}
    {D : Finset (ZMod v)} {z : ℕ} :
    z ∈ sumsOverResidues A B v D ↔ z ∈ A + B ∧ (z : ZMod v) ∈ D := by
  simp [sumsOverResidues]

/-- Ruzsa's refined lift: besides one representative outside `D`, retain
the shifted copy of `A` and every actual sum whose residue lies in `D`.
When `D` misses all residues of `A`, these three collections are disjoint. -/
lemma card_modImage_add_add_card_add_fiber_le {A B : Finset ℕ} {u v : ℕ}
    (D : Finset (ZMod v))
    (hA : A ⊆ Icc 0 u) (huv : u ≤ v) (hv : 0 < v) (hA0 : 0 ∈ A)
    (hB0 : 0 ∈ B) (hvB : v ∈ B)
    (hD : D ⊆ modImage (A + B) v)
    (hDA : Disjoint D (modImage A v)) :
    (modImage (A + B) v).card + A.card +
        (sumsOverResidues A B v D).card ≤ (A + B).card + D.card := by
  let R := residueRepsOutside (A + B) v D
  let E := shiftedBy A v
  let F := sumsOverResidues A B v D
  have hRS : R ⊆ A + B := residueRepsOutside_subset (A + B) v D
  have hES : E ⊆ A + B := shiftedBy_subset_add hvB
  have hFS : F ⊆ A + B := filter_subset _ _
  have hRE : Disjoint R E := by
    apply Disjoint.mono_left _ (residueReps_disjoint_shiftedBy hA huv hv hA0 hB0)
    intro z hz
    change z ∈ residueRepsOutside (A + B) v D at hz
    simp only [residueRepsOutside, residueReps, mem_image] at hz ⊢
    obtain ⟨c, -, rfl⟩ := hz
    exact ⟨⟨c.1, (mem_sdiff.mp c.2).1⟩, by simp,
      rfl⟩
  have hRF : Disjoint R F := by
    rw [Finset.disjoint_left]
    intro z hzR hzF
    exact (cast_not_mem_of_mem_residueRepsOutside hzR)
      (mem_sumsOverResidues.mp hzF).2
  have hEF : Disjoint E F := by
    rw [Finset.disjoint_left]
    intro z hzE hzF
    simp only [E, shiftedBy, mem_image] at hzE
    obtain ⟨a, ha, rfl⟩ := hzE
    have haD : (a : ZMod v) ∈ D := by
      simpa using (mem_sumsOverResidues.mp hzF).2
    exact (Finset.disjoint_left.mp hDA) haD
      (mem_modImage.mpr ⟨a, ha, rfl⟩)
  have hREF : Disjoint (R ∪ E) F := by
    rw [Finset.disjoint_left]
    intro z hz hzF
    rcases mem_union.mp hz with hzR | hzE
    · exact (Finset.disjoint_left.mp hRF) hzR hzF
    · exact (Finset.disjoint_left.mp hEF) hzE hzF
  have hU : (R ∪ E) ∪ F ⊆ A + B := union_subset (union_subset hRS hES) hFS
  have hcardU := card_le_card hU
  rw [card_union_of_disjoint hREF, card_union_of_disjoint hRE,
    card_residueRepsOutside, card_shiftedBy] at hcardU
  have hsplit := card_sdiff_add_card_eq_card hD
  change (modImage (A + B) v \ D).card + D.card =
    (modImage (A + B) v).card at hsplit
  change (modImage (A + B) v).card + A.card + F.card ≤
    (A + B).card + D.card
  omega

/-- The integers of `S` whose residues belong to `D`. -/
def residueFiberSet (S : Finset ℕ) (v : ℕ)
    (D : Finset (ZMod v)) : Finset ℕ :=
  S.filter fun z ↦ (z : ZMod v) ∈ D

@[simp] lemma mem_residueFiberSet {S : Finset ℕ} {v : ℕ}
    {D : Finset (ZMod v)} {z : ℕ} :
    z ∈ residueFiberSet S v D ↔ z ∈ S ∧ (z : ZMod v) ∈ D := by
  simp [residueFiberSet]

lemma modImage_residueFiberSet (S : Finset ℕ) (v : ℕ)
    (D : Finset (ZMod v)) :
    modImage (residueFiberSet S v D) v = modImage S v ∩ D := by
  ext c
  constructor
  · intro hc
    obtain ⟨z, hz, hzc⟩ := mem_modImage.mp hc
    have hz' := mem_residueFiberSet.mp hz
    exact mem_inter.mpr ⟨mem_modImage.mpr ⟨z, hz'.1, hzc⟩, by simpa [hzc] using hz'.2⟩
  · intro hc
    have hc' := mem_inter.mp hc
    obtain ⟨z, hz, hzc⟩ := mem_modImage.mp hc'.1
    apply mem_modImage.mpr
    exact ⟨z, mem_residueFiberSet.mpr ⟨hz, by simpa [hzc] using hc'.2⟩, hzc⟩

lemma card_modImage_le (S : Finset ℕ) (v : ℕ) :
    (modImage S v).card ≤ S.card := by
  exact card_image_le

/-- Saturating a residue set by `H` fills the coset through any occupied
residue.  The only overcount in adjoining that coset is paid for by the
corresponding integer fiber. -/
lemma card_modImage_add_card_le_saturation_add_fiber
    {S : Finset ℕ} {v : ℕ} {H : Finset (ZMod v)} {a : ZMod v}
    (h0 : (0 : ZMod v) ∈ H) (ha : a ∈ modImage S v) :
    (modImage S v).card + H.card ≤
      (modImage S v + H).card +
        (residueFiberSet S v (a +ᵥ H)).card := by
  let X := modImage S v
  let D := a +ᵥ H
  have hX : X ⊆ X + H := by
    intro x hx
    have : x + 0 ∈ X + H := Finset.add_mem_add hx h0
    simpa using this
  have hD : D ⊆ X + H := vadd_finset_subset_add ha
  have hU : X ∪ D ⊆ X + H := union_subset hX hD
  have hinter : (X ∩ D).card ≤ (residueFiberSet S v D).card := by
    rw [← modImage_residueFiberSet]
    exact card_modImage_le _ _
  have hcardU := card_le_card hU
  have hcardD : D.card = H.card := card_vadd_finset a H
  have hIE := card_union_add_card_inter X D
  change X.card + H.card ≤ (X + H).card + (residueFiberSet S v D).card
  omega

lemma disjoint_vadd_add_of_not_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {X H : Finset G} {c : G}
    (hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (hneg : ∀ x ∈ H, -x ∈ H) (hc : c ∉ X + H) :
    Disjoint (c +ᵥ H) (X + H) := by
  rw [Finset.disjoint_left]
  intro z hzD hzX
  obtain ⟨h₂, hh₂, hh₂z⟩ := mem_vadd_finset.mp hzD
  obtain ⟨x, hx, h₁, hh₁, hh₁z⟩ := mem_add.mp hzX
  change c + h₂ = z at hh₂z
  apply hc
  apply mem_add.mpr
  refine ⟨x, hx, h₁ + -h₂, hadd h₁ hh₁ (-h₂) (hneg h₂ hh₂), ?_⟩
  calc
    x + (h₁ + -h₂) = (x + h₁) + -h₂ := by abel
    _ = z + -h₂ := by rw [hh₁z]
    _ = (c + h₂) + -h₂ := by rw [hh₂z]
    _ = c := by abel

lemma disjoint_self_vadd_of_not_mem {G : Type*} [AddCommGroup G] [DecidableEq G]
    {H : Finset G} {b : G}
    (hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (hneg : ∀ x ∈ H, -x ∈ H) (hb : b ∉ H) :
    Disjoint H (b +ᵥ H) := by
  rw [Finset.disjoint_left]
  intro z hzH hzD
  obtain ⟨h, hh, hhz⟩ := mem_vadd_finset.mp hzD
  change b + h = z at hhz
  apply hb
  have : z + -h ∈ H := hadd z hzH (-h) (hneg h hh)
  convert this using 1
  rw [← hhz]
  abel

lemma residueFiberSet_add_subset_sumsOverResidues
    {A B : Finset ℕ} {v : ℕ} {H : Finset (ZMod v)} {a b c : ZMod v}
    (hc : a + b = c)
    (hadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) :
    residueFiberSet A v (a +ᵥ H) + residueFiberSet B v (b +ᵥ H) ⊆
      sumsOverResidues A B v (c +ᵥ H) := by
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
  have hx' := mem_residueFiberSet.mp hx
  have hy' := mem_residueFiberSet.mp hy
  obtain ⟨h₁, hh₁, ha⟩ := mem_vadd_finset.mp hx'.2
  obtain ⟨h₂, hh₂, hb⟩ := mem_vadd_finset.mp hy'.2
  change a + h₁ = (x : ZMod v) at ha
  change b + h₂ = (y : ZMod v) at hb
  apply mem_sumsOverResidues.mpr
  constructor
  · exact Finset.add_mem_add hx'.1 hy'.1
  · apply mem_vadd_finset.mpr
    refine ⟨h₁ + h₂, hadd h₁ hh₁ h₂ hh₂, ?_⟩
    change c + (h₁ + h₂) = ((x + y : ℕ) : ZMod v)
    push_cast
    rw [← ha, ← hb, ← hc]
    abel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R3.H2.R1.H1.lean#L2216-L2427 (via LTS Wiki)
/-! ## Ruzsa's diameter estimate -/

/-- Ruzsa's modular diameter estimate in the normalized situation.  The
set of all elements of the two summands has integer gcd one. -/
theorem ruzsa_normalized_diameter_bound
    {A B : Finset ℕ} {u v : ℕ}
    (hA : A ⊆ Icc 0 u) (hB : B ⊆ Icc 0 v) (huv : u ≤ v)
    (hv : 0 < v) (hA0 : 0 ∈ A) (huA : u ∈ A)
    (hB0 : 0 ∈ B) (hvB : v ∈ B)
    (hgcd : (A ∪ B).gcd (fun n ↦ (n : ℤ)) = 1) :
    min (A.card + v)
      (A.card + B.card + min A.card B.card - 3) ≤ (A + B).card := by
  let _ : NeZero v := ⟨Nat.ne_of_gt hv⟩
  let A₀ := modImage A v
  let B₀ := modImage B v
  let C₀ := A₀ + B₀
  let H := pts (stab C₀)
  have hA₀zero : (0 : ZMod v) ∈ A₀ := zero_mem_modImage hA0
  have hB₀zero : (0 : ZMod v) ∈ B₀ := zero_mem_modImage hB0
  have hA₀ne : A₀.Nonempty := ⟨0, hA₀zero⟩
  have hB₀ne : B₀.Nonempty := ⟨0, hB₀zero⟩
  have hC₀ne : C₀.Nonempty := by
    rw [Finset.add_nonempty]
    exact ⟨hA₀ne, hB₀ne⟩
  have hHzero : (0 : ZMod v) ∈ H := mem_pts.mpr (stab C₀).zero_mem
  have hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H := by
    intro x hx y hy
    exact mem_pts.mpr ((stab C₀).add_mem (mem_pts.mp hx) (mem_pts.mp hy))
  have hHneg : ∀ x ∈ H, -x ∈ H := by
    intro x hx
    exact mem_pts.mpr ((stab C₀).neg_mem (mem_pts.mp hx))
  have hA₀C₀ : A₀ ⊆ C₀ := by
    intro a ha
    exact mem_add.mpr ⟨a, ha, 0, hB₀zero, by simp⟩
  have hB₀C₀ : B₀ ⊆ C₀ := by
    intro b hb
    exact mem_add.mpr ⟨0, hA₀zero, b, hb, by simp⟩
  have hA₀sat : A₀ ⊆ A₀ + H := by
    intro a ha
    exact mem_add.mpr ⟨a, ha, 0, hHzero, by simp⟩
  have hB₀sat : B₀ ⊆ B₀ + H := by
    intro b hb
    exact mem_add.mpr ⟨b, hb, 0, hHzero, by simp⟩
  have hA₀H_C₀ : A₀ + H ⊆ C₀ := by
    have hs := add_subset_add hA₀C₀ (subset_rfl : H ⊆ H)
    change A₀ + H ⊆ C₀ + H at hs
    simpa only [H, saturated] using hs
  have hB₀H_C₀ : B₀ + H ⊆ C₀ := by
    have hs := add_subset_add hB₀C₀ (subset_rfl : H ⊆ H)
    change B₀ + H ⊆ C₀ + H at hs
    simpa only [H, saturated] using hs
  have hB₀card : B₀.card + 1 = B.card := by
    exact card_modImage_add_one_eq hv hB hB0 hvB
  have hA₀card : A.card ≤ A₀.card + 1 := by
    by_cases hlt : u < v
    · have h := card_modImage_eq_card_of_lt hA hlt
      change A₀.card = A.card at h
      omega
    · have huv' : u = v := by omega
      subst u
      have h := card_modImage_add_one_eq hv hA hA0 huA
      change A₀.card + 1 = A.card at h
      omega
  have hC₀image : C₀ = modImage (A + B) v := by
    change modImage A v + modImage B v = modImage (A + B) v
    exact (modImage_add A B v).symm
  have hlift : C₀.card + A.card ≤ (A + B).card := by
    rw [hC₀image]
    exact card_modImage_add_add_card_le hA huv hv hA0 hB0 hvB
  have hkneser : (A₀ + H).card + (B₀ + H).card ≤ C₀.card + H.card := by
    exact kneser_filled A₀ B₀ hA₀ne hB₀ne
  have hHcard : H.card ≤ v := by
    calc
      H.card ≤ (Finset.univ : Finset (ZMod v)).card := card_le_card (subset_univ H)
      _ = v := by simp [ZMod.card]
  by_cases hwhole : H.card = v
  · have hHC₀ : H ⊆ C₀ := by
      intro h hh
      exact hA₀H_C₀ (mem_add.mpr ⟨0, hA₀zero, h, hh, by simp⟩)
    have hC₀cardle : C₀.card ≤ v := by
      calc
        C₀.card ≤ (Finset.univ : Finset (ZMod v)).card :=
          card_le_card (subset_univ C₀)
        _ = v := by simp [ZMod.card]
    have hC₀card : C₀.card = v := by
      have := card_le_card hHC₀
      omega
    apply (min_le_left _ _).trans
    omega
  · have hHlt : H.card < v := by omega
    have hnotBoth : ¬ (A₀ ⊆ H ∧ B₀ ⊆ H) := by
      rintro ⟨hAH, hBH⟩
      let K : AddSubgroup (ZMod v) := stab C₀
      have hHK : (H : Set (ZMod v)) = (K : Set (ZMod v)) := by
        ext x
        exact mem_pts
      have hUK : ∀ n ∈ A ∪ B, (n : ZMod v) ∈ K := by
        intro n hn
        have hnH : (n : ZMod v) ∈ H := by
          rcases mem_union.mp hn with hnA | hnB
          · exact hAH (mem_modImage.mpr ⟨n, hnA, rfl⟩)
          · exact hBH (mem_modImage.mpr ⟨n, hnB, rfl⟩)
        have hnHs : (n : ZMod v) ∈ (H : Set (ZMod v)) := hnH
        rw [hHK] at hnHs
        exact hnHs
      have hKtop := stabilizer_eq_top_of_gcd_one hgcd K hUK
      have hHuniv : H = (Finset.univ : Finset (ZMod v)) := by
        ext x
        simp only [mem_univ, iff_true]
        have hxK : x ∈ K := by rw [hKtop]; trivial
        have hxKs : x ∈ (K : Set (ZMod v)) := hxK
        rw [← hHK] at hxKs
        exact hxKs
      have : H.card = v := by simp [hHuniv, ZMod.card]
      omega
    by_cases hBH : B₀ ⊆ H
    · have hAnH : ¬ A₀ ⊆ H := fun hAH ↦ hnotBoth ⟨hAH, hBH⟩
      obtain ⟨a, haA, haH⟩ := Finset.not_subset.mp hAnH
      have hdisj : Disjoint H (a +ᵥ H) :=
        disjoint_self_vadd_of_not_mem hHadd hHneg haH
      have hHsub : H ⊆ A₀ + H := by
        intro h hh
        exact mem_add.mpr ⟨0, hA₀zero, h, hh, by simp⟩
      have hacoset : a +ᵥ H ⊆ A₀ + H := vadd_finset_subset_add haA
      have hAsat : 2 * H.card ≤ (A₀ + H).card := by
        have hc := card_le_card (union_subset hHsub hacoset)
        rw [card_union_of_disjoint hdisj, card_vadd_finset] at hc
        omega
      have hBsatEq : B₀ + H = H := by
        apply Subset.antisymm
        · intro z hz
          obtain ⟨b, hb, h, hh, rfl⟩ := mem_add.mp hz
          exact hHadd b (hBH hb) h hh
        · intro h hh
          exact mem_add.mpr ⟨0, hB₀zero, h, hh, by simp⟩
      have hC₀lower : 2 * H.card ≤ C₀.card := by
        rw [hBsatEq] at hkneser
        omega
      have hBsmall : B.card ≤ H.card + 1 := by
        have hc := card_le_card hBH
        omega
      apply (min_le_right _ _).trans
      have hm := min_le_left A.card B.card
      omega
    · obtain ⟨b', hb'B, hb'H⟩ := Finset.not_subset.mp hBH
      have hdisjBH : Disjoint H (b' +ᵥ H) :=
        disjoint_self_vadd_of_not_mem hHadd hHneg hb'H
      have hHsubB : H ⊆ B₀ + H := by
        intro h hh
        exact mem_add.mpr ⟨0, hB₀zero, h, hh, by simp⟩
      have hbcoset : b' +ᵥ H ⊆ B₀ + H := vadd_finset_subset_add hb'B
      have hBsat : 2 * H.card ≤ (B₀ + H).card := by
        have hc := card_le_card (union_subset hHsubB hbcoset)
        rw [card_union_of_disjoint hdisjBH, card_vadd_finset] at hc
        omega
      have hAproperCard : (A₀ + H).card + H.card ≤ C₀.card := by omega
      have hHpos : 0 < H.card := card_pos.mpr ⟨0, hHzero⟩
      have hnotSubset : ¬ C₀ ⊆ A₀ + H := by
        intro hs
        have hc := card_le_card hs
        omega
      obtain ⟨c, hcC, hcA⟩ := Finset.not_subset.mp hnotSubset
      have hDsubC : c +ᵥ H ⊆ C₀ := by
        have hs : c +ᵥ H ⊆ C₀ + H := vadd_finset_subset_add hcC
        change c +ᵥ H ⊆ C₀ + pts (stab C₀) at hs
        simpa only [saturated] using hs
      have hDdisjSat : Disjoint (c +ᵥ H) (A₀ + H) :=
        disjoint_vadd_add_of_not_mem hHadd hHneg hcA
      have hDdisjA : Disjoint (c +ᵥ H) A₀ :=
        hDdisjSat.mono_right hA₀sat
      obtain ⟨a, haA, b, hbB, hab⟩ := mem_add.mp hcC
      let X := a +ᵥ H
      let Y := b +ᵥ H
      let D := c +ᵥ H
      let R := residueFiberSet A v X
      let S := residueFiberSet B v Y
      let F := sumsOverResidues A B v D
      have hRne : R.Nonempty := by
        obtain ⟨x, hxA, hxa⟩ := mem_modImage.mp haA
        refine ⟨x, mem_residueFiberSet.mpr ⟨hxA, ?_⟩⟩
        apply mem_vadd_finset.mpr
        exact ⟨0, hHzero, by simpa using hxa.symm⟩
      have hSne : S.Nonempty := by
        obtain ⟨y, hyB, hyb⟩ := mem_modImage.mp hbB
        refine ⟨y, mem_residueFiberSet.mpr ⟨hyB, ?_⟩⟩
        apply mem_vadd_finset.mpr
        exact ⟨0, hHzero, by simpa using hyb.symm⟩
      have hRF : R + S ⊆ F := by
        exact residueFiberSet_add_subset_sumsOverResidues hab hHadd
      have hcauchy := cauchy_davenport_add_of_linearOrder_isCancelAdd hRne hSne
      have hFcard : R.card + S.card ≤ F.card + 1 := by
        have hs := card_le_card hRF
        change R.card + S.card - 1 ≤ (R + S).card at hcauchy
        have hRp : 0 < R.card := card_pos.mpr hRne
        have hSp : 0 < S.card := card_pos.mpr hSne
        omega
      have hAsatFiber : A₀.card + H.card ≤ (A₀ + H).card + R.card := by
        exact card_modImage_add_card_le_saturation_add_fiber hHzero haA
      have hBsatFiber : B₀.card + H.card ≤ (B₀ + H).card + S.card := by
        exact card_modImage_add_card_le_saturation_add_fiber hHzero hbB
      have hDcard : D.card = H.card := card_vadd_finset c H
      have hDimage : D ⊆ modImage (A + B) v := by
        rw [← hC₀image]
        exact hDsubC
      have hrefined : C₀.card + A.card + F.card ≤
          (A + B).card + H.card := by
        have hr := card_modImage_add_add_card_add_fiber_le D hA huv hv hA0 hB0 hvB
          hDimage hDdisjA
        rw [← hC₀image, hDcard] at hr
        exact hr
      apply (min_le_right _ _).trans
      have hm := min_le_left A.card B.card
      omega

end Ouyang.IntegerLift


open Finset
open scoped Pointwise

namespace Ouyang.IntegerLift

/-- Two omitted sums differing by the short span would miss one row
for each column other than the right endpoint. -/
lemma no_double_hole {A B : Finset ℕ} {l L s : ℕ}
    (hA : A ⊆ Icc 0 l) (hB : B ⊆ Icc 0 L) (hL : L ∈ B) (hl : L ≤ l)
    (hs : s ≤ l) (hh : l + 3 ≤ A.card + B.card)
    (hm : s ∉ A+B) : s+L ∈ A+B := by
  by_contra hn
  let f := fun t : ℕ => if t ≤ s then s-t else s+L-t
  have htL : ∀ t ∈ B.erase L, t < L := by
    intro t ht
    exact lt_of_le_of_ne (mem_Icc.mp (hB (mem_erase.mp ht).2)).2 (mem_erase.mp ht).1
  have hi : Set.InjOn f ↑(B.erase L) := by
    intro x hx y hy heq
    have hxL := htL x hx
    have hyL := htL y hy
    dsimp only [f] at heq
    split_ifs at heq <;> omega
  have hf : (B.erase L).image f ⊆ Icc 0 l \ A := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    have ht' := htL t ht
    have htB := (mem_erase.mp ht).2
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · dsimp only [f]
      split <;> omega
    · intro hu
      by_cases h : t ≤ s
      · apply hm
        exact mem_add.mpr ⟨f t, hu, t, htB, by simp only [f, if_pos h]; omega⟩
      · apply hn
        exact mem_add.mpr ⟨f t, hu, t, htB, by simp only [f, if_neg h]; omega⟩
  have bound := card_le_card hf
  rw [card_image_iff.mpr hi, card_erase_of_mem hL, card_sdiff_of_subset hA,
      Nat.card_Icc] at bound
  have ha := card_le_card hA
  rw [Nat.card_Icc] at ha
  omega

/-- Project each missing sum to a missing row through one of the two
endpoint columns. The preceding lemma gives injectivity. -/
lemma shorter_span {A B : Finset ℕ} {l L : ℕ}
    (hA : A ⊆ Icc 0 l) (hB : B ⊆ Icc 0 L) (h0 : 0 ∈ B) (hL : L ∈ B)
    (hl : L ≤ l) (hh : l + 3 ≤ A.card + B.card) :
    L + A.card ≤ (A+B).card := by
  let T := Icc 0 (l+L) \ (A+B)
  let f := fun s : ℕ => if s ≤ l then s else s-L
  have ht : ∀ s ∈ T, s ≤ l+L ∧ s ∉ A+B := by
    intro s hs
    exact ⟨(mem_Icc.mp (mem_sdiff.mp hs).1).2, (mem_sdiff.mp hs).2⟩
  have hf : T.image f ⊆ Icc 0 l \ A := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
    obtain ⟨hb, hm⟩ := ht s hs
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, ?_⟩
    · dsimp only [f]
      split <;> omega
    · intro hu
      apply hm
      by_cases h : s ≤ l
      · exact mem_add.mpr ⟨f s, hu, 0, h0, by simp [f, h]⟩
      · exact mem_add.mpr ⟨f s, hu, L, hL, by simp only [f, if_neg h]; omega⟩
  have hi : Set.InjOn f ↑T := by
    intro x hx y hy heq
    obtain ⟨_, hxm⟩ := ht x hx
    obtain ⟨_, hym⟩ := ht y hy
    dsimp only [f] at heq
    split_ifs at heq with hxl hyl hyl
    · exact heq
    · exact False.elim (hym ((show x+L = y by omega) ▸ no_double_hole hA hB hL hl hxl hh hxm))
    · exact False.elim (hxm ((show y+L = x by omega) ▸ no_double_hole hA hB hL hl hyl hh hym))
    · omega
  have hab : A+B ⊆ Icc 0 (l+L) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.add_le_add
      (mem_Icc.mp (hA ha)).2 (mem_Icc.mp (hB hb)).2⟩
  have hb := card_le_card hf
  rw [card_image_iff.mpr hi, card_sdiff_of_subset hA, Nat.card_Icc] at hb
  dsimp only [T] at hb
  rw [card_sdiff_of_subset hab, Nat.card_Icc] at hb
  have ha := card_le_card hA
  rw [Nat.card_Icc] at ha
  omega

lemma ordered_spans {A B : Finset ℕ} {u v : ℕ}
    (hA : A ⊆ Icc 0 u) (hB : B ⊆ Icc 0 v) (huv : u ≤ v) (hv : 0 < v)
    (hA0 : 0 ∈ A) (huA : u ∈ A) (hB0 : 0 ∈ B) (hvB : v ∈ B)
    (hgcd : (A ∪ B).gcd (fun n ↦ (n : ℤ)) = 1)
    (hs : (A+B).card + 4 ≤ A.card + B.card + min A.card B.card) :
    u + B.card ≤ (A+B).card ∧ v + A.card ≤ (A+B).card := by
  have h := ruzsa_normalized_diameter_bound hA hB huv hv hA0 huA hB0 hvB hgcd
  have hl : v + 3 ≤ B.card + A.card := by omega
  have hu := shorter_span hB hA hA0 huA huv hl
  rw [add_comm B A] at hu
  exact ⟨hu, by omega⟩

end Ouyang.IntegerLift


open Finset Nat
open scoped Pointwise

namespace Ouyang.IntegerLift

-- Translation and normalization adapted from plby/lean-proofs.
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R3.H2.R1.H1.lean#L2470-L2537 (via LTS Wiki)
/-! ## Translation and division by the common gcd -/

lemma nat_int_finset_gcd (S : Finset ℕ) :
    S.gcd (fun n ↦ (n : ℤ)) =
      (((S.gcd (fun n : ℕ ↦ n) : ℕ) : ℤ)) := by
  induction S using Finset.cons_induction_on with
  | empty => simp
  | cons a S ha ih =>
    rw [Finset.gcd_cons ha, Finset.gcd_cons ha, ih]
    rw [← Int.coe_gcd]
    rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R3.H2.R1.H1.lean#L2483-L2484 (via LTS Wiki)
/-- Translate a natural finset down by `m` and divide by `d`. -/
def normalizeNat (S : Finset ℕ) (m d : ℕ) : Finset ℕ :=
  S.image fun x ↦ (x - m) / d

lemma mem_normalizeNat {S : Finset ℕ} {m d q : ℕ} :
    q ∈ normalizeNat S m d ↔ ∃ x ∈ S, (x - m) / d = q := by
  simp [normalizeNat]

lemma normalizeNat_spec {S : Finset ℕ} {m d : ℕ}
    (hd : 0 < d) (hmin : ∀ x ∈ S, m ≤ x) (hdiv : ∀ x ∈ S, d ∣ x - m)
    {q : ℕ} : q ∈ normalizeNat S m d ↔ ∃ x ∈ S, x = m + d * q := by
  constructor
  · intro hq
    obtain ⟨x, hx, rfl⟩ := mem_normalizeNat.mp hq
    refine ⟨x, hx, ?_⟩
    have hcancel := Nat.mul_div_cancel' (hdiv x hx)
    have hmx := hmin x hx
    omega
  · rintro ⟨x, hx, rfl⟩
    apply mem_normalizeNat.mpr
    refine ⟨m + d * q, hx, ?_⟩
    have : m + d * q - m = d * q := by omega
    rw [this]
    exact Nat.mul_div_cancel_left q hd

lemma card_normalizeNat {S : Finset ℕ} {m d : ℕ}
    (_hd : 0 < d) (hmin : ∀ x ∈ S, m ≤ x) (hdiv : ∀ x ∈ S, d ∣ x - m) :
    (normalizeNat S m d).card = S.card := by
  apply card_image_iff.mpr
  intro x hx y hy hxy
  have hdx := Nat.mul_div_cancel' (hdiv x hx)
  have hdy := Nat.mul_div_cancel' (hdiv y hy)
  have hmx := hmin x hx
  have hmy := hmin y hy
  change (x - m) / d = (y - m) / d at hxy
  have := congrArg (fun z ↦ d * z) hxy
  rw [hdx, hdy] at this
  omega

lemma normalizeNat_subset_Icc {S : Finset ℕ} {m d M : ℕ}
    (hS : S ⊆ Icc m M) : normalizeNat S m d ⊆ Icc 0 ((M - m) / d) := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := mem_normalizeNat.mp hq
  have hxI := mem_Icc.mp (hS hx)
  exact mem_Icc.mpr ⟨Nat.zero_le _, Nat.div_le_div_right (Nat.sub_le_sub_right hxI.2 m)⟩

lemma zero_mem_normalizeNat {S : Finset ℕ} {m d : ℕ} (hm : m ∈ S) :
    0 ∈ normalizeNat S m d := by
  apply mem_normalizeNat.mpr
  exact ⟨m, hm, by simp⟩

lemma top_mem_normalizeNat {S : Finset ℕ} {m d M : ℕ} (hM : M ∈ S) :
    (M - m) / d ∈ normalizeNat S m d := by
  apply mem_normalizeNat.mpr
  exact ⟨M, hM, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R3.H2.R1.H1.lean#L2540-L2572 (via LTS Wiki)
/-- Reconstructing the original sumset from the translated, divided
summands. -/
lemma sumset_eq_image_normalized {S T : Finset ℕ} {s t d : ℕ}
    (hd : 0 < d) (hSmin : ∀ x ∈ S, s ≤ x) (hTmin : ∀ x ∈ T, t ≤ x)
    (hSdiv : ∀ x ∈ S, d ∣ x - s) (hTdiv : ∀ x ∈ T, d ∣ x - t) :
    S + T = (normalizeNat S s d + normalizeNat T t d).image
      (fun q ↦ s + t + d * q) := by
  ext z
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    let a := (x - s) / d
    let b := (y - t) / d
    have ha : a ∈ normalizeNat S s d := mem_normalizeNat.mpr ⟨x, hx, rfl⟩
    have hb : b ∈ normalizeNat T t d := mem_normalizeNat.mpr ⟨y, hy, rfl⟩
    apply mem_image.mpr
    refine ⟨a + b, Finset.add_mem_add ha hb, ?_⟩
    have hdx := Nat.mul_div_cancel' (hSdiv x hx)
    have hdy := Nat.mul_div_cancel' (hTdiv y hy)
    have hsx := hSmin x hx
    have hty := hTmin y hy
    have hxa : x = s + d * a := by dsimp [a]; omega
    have hyb : y = t + d * b := by dsimp [b]; omega
    change s + t + d * (a + b) = x + y
    rw [hxa, hyb]
    ring
  · intro hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hq
    obtain ⟨x, hx, hxa⟩ := (normalizeNat_spec hd hSmin hSdiv).mp ha
    obtain ⟨y, hy, hyb⟩ := (normalizeNat_spec hd hTmin hTdiv).mp hb
    apply mem_add.mpr
    refine ⟨x, hx, y, hy, ?_⟩
    rw [hxa, hyb]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R3.H2.R1.H1.lean#L2574-L2584 (via LTS Wiki)
lemma card_sumset_eq_card_normalized {S T : Finset ℕ} {s t d : ℕ}
    (hd : 0 < d)
    (hSmin : ∀ x ∈ S, s ≤ x) (hTmin : ∀ x ∈ T, t ≤ x)
    (hSdiv : ∀ x ∈ S, d ∣ x - s) (hTdiv : ∀ x ∈ T, d ∣ x - t) :
    (S + T).card = (normalizeNat S s d + normalizeNat T t d).card := by
  rw [sumset_eq_image_normalized hd hSmin hTmin hSdiv hTdiv,
    card_image_iff.mpr]
  intro x hx y hy hxy
  change s + t + d * x = s + t + d * y at hxy
  have hmul : d * x = d * y := Nat.add_left_cancel hxy
  exact Nat.eq_of_mul_eq_mul_left hd hmul

end Ouyang.IntegerLift

namespace Ouyang
open IntegerLift

-- The common-gcd normalization is adapted from the following proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos13.erdos_13.variants.general.R3.H2.R1.H1.lean#L2600-L2764 (via LTS Wiki)
theorem integer_progressions (X Y : Finset ℕ) (l L : ℕ)
    (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
    (hl : ∀ x ∈ X, x ≤ l) (hL : ∀ y ∈ Y, y ≤ L)
    (hs : (X+Y).card + 4 ≤ X.card + Y.card + min X.card Y.card) :
    ∃ d u v l' L' : ℕ, 0 < d ∧ d ≤ l ∧ l' ≤ l ∧ L' ≤ L ∧
    l' + Y.card ≤ (X+Y).card ∧ L' + X.card ≤ (X+Y).card ∧
    u ∈ X ∧ u + d*l' ∈ X ∧ v ∈ Y ∧ v + d*L' ∈ Y ∧
    (∀ x ∈ X, ∃ i ≤ l', x = u + d*i) ∧ ∀ y ∈ Y, ∃ j ≤ L', y = v + d*j := by
  have hS : X.Nonempty := card_pos.mp (by omega)
  have hT : Y.Nonempty := card_pos.mp (by omega)
  let s := X.min' hS
  let t := Y.min' hT
  let sM := X.max' hS
  let tM := Y.max' hT
  let u := sM - s
  let v := tM - t
  have hsS : s ∈ X := X.min'_mem hS
  have htT : t ∈ Y := Y.min'_mem hT
  have hsMS : sM ∈ X := X.max'_mem hS
  have htMT : tM ∈ Y := Y.max'_mem hT
  have hSmin : ∀ x ∈ X, s ≤ x := fun x hx ↦ X.min'_le x hx
  have hTmin : ∀ x ∈ Y, t ≤ x := fun x hx ↦ Y.min'_le x hx
  have hSmax : ∀ x ∈ X, x ≤ sM := fun x hx ↦ X.le_max' x hx
  have hTmax : ∀ x ∈ Y, x ≤ tM := fun x hx ↦ Y.le_max' x hx
  have hupos : 0 < u := Nat.sub_pos_of_lt (X.min'_lt_max'_of_card hX)
  have hvpos : 0 < v := Nat.sub_pos_of_lt (Y.min'_lt_max'_of_card hY)
  have hv0 := hvpos.ne'
  let X₁ := normalizeNat X s 1
  let Y₁ := normalizeNat Y t 1
  let W := X₁ ∪ Y₁
  let d := W.gcd (fun n : ℕ ↦ n)
  have huS₁ : u ∈ X₁ := by
    have := top_mem_normalizeNat (m := s) (d := 1) hsMS
    simpa [X₁, u, sM, s] using this
  have hvT₁ : v ∈ Y₁ := by
    have := top_mem_normalizeNat (m := t) (d := 1) htMT
    simpa [Y₁, v, tM, t] using this
  have hvW : v ∈ W := mem_union_right X₁ hvT₁
  have hdne : d ≠ 0 := by
    intro hd0
    have hz := (Finset.gcd_eq_zero_iff.mp hd0) v hvW
    exact hv0 hz
  have hdpos : 0 < d := Nat.pos_of_ne_zero hdne
  have hSdiv : ∀ x ∈ X, d ∣ x - s := by
    intro x hx
    apply Finset.gcd_dvd
    apply mem_union_left Y₁
    apply mem_normalizeNat.mpr
    exact ⟨x, hx, by simp⟩
  have hTdiv : ∀ x ∈ Y, d ∣ x - t := by
    intro x hx
    apply Finset.gcd_dvd
    apply mem_union_right X₁
    apply mem_normalizeNat.mpr
    exact ⟨x, hx, by simp⟩
  have hdv : d ∣ v := by
    exact Finset.gcd_dvd hvW
  have hdvle : d ≤ v := Nat.le_of_dvd hvpos hdv
  have hvqpos : 0 < v / d := Nat.div_pos hdvle hdpos
  let A := normalizeNat X s d
  let B := normalizeNat Y t d
  have hAint : A ⊆ Icc 0 (u / d) := by
    apply normalizeNat_subset_Icc
    intro x hx
    exact mem_Icc.mpr ⟨hSmin x hx, hSmax x hx⟩
  have hBint : B ⊆ Icc 0 (v / d) := by
    apply normalizeNat_subset_Icc
    intro x hx
    exact mem_Icc.mpr ⟨hTmin x hx, hTmax x hx⟩
  have hAzero : 0 ∈ A := zero_mem_normalizeNat hsS
  have hBzero : 0 ∈ B := zero_mem_normalizeNat htT
  have hAtop : u / d ∈ A := by
    have := top_mem_normalizeNat (m := s) (d := d) hsMS
    simpa [A, u, sM, s] using this
  have hBtop : v / d ∈ B := by
    have := top_mem_normalizeNat (m := t) (d := d) htMT
    simpa [B, v, tM, t] using this
  have hABW : A ∪ B = W.image (fun z ↦ z / d) := by
    ext q
    simp only [A, B, W, X₁, Y₁, normalizeNat, mem_union, mem_image]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact ⟨x - s, Or.inl ⟨x, hx, by simp⟩, rfl⟩
      · exact ⟨y - t, Or.inr ⟨y, hy, by simp⟩, rfl⟩
    · rintro ⟨z, (⟨x, hx, hxz⟩ | ⟨y, hy, hyz⟩), rfl⟩
      · left
        refine ⟨x, hx, ?_⟩
        simpa using congrArg (fun n ↦ n / d) hxz
      · right
        refine ⟨y, hy, ?_⟩
        simpa using congrArg (fun n ↦ n / d) hyz
  have hWgcd : W.gcd (fun z ↦ z / d) = 1 := by
    exact Finset.gcd_div_id_eq_one hvW hv0
  have hABgcdNat : (A ∪ B).gcd (fun n : ℕ ↦ n) = 1 := by
    rw [hABW, Finset.gcd_image]
    change W.gcd (fun z ↦ z / d) = 1
    exact hWgcd
  have hABgcdInt : (A ∪ B).gcd (fun n ↦ (n : ℤ)) = 1 := by
    rw [nat_int_finset_gcd, hABgcdNat]
    norm_num
  have hAcard : A.card = X.card := card_normalizeNat hdpos hSmin hSdiv
  have hBcard : B.card = Y.card := card_normalizeNat hdpos hTmin hTdiv
  have hsumcard : (X + Y).card = (A + B).card :=
    card_sumset_eq_card_normalized hdpos hSmin hTmin hSdiv hTdiv
  have hdu : d ≤ u := Nat.le_of_dvd hupos (hSdiv sM hsMS)
  have huqpos : 0 < u / d := Nat.div_pos hdu hdpos
  have hnorm : (A+B).card + 4 ≤ A.card+B.card+min A.card B.card := by
    rw [hAcard, hBcard, ← hsumcard]
    exact hs
  have both : u / d + B.card ≤ (A+B).card ∧ v / d + A.card ≤ (A+B).card := by
    rcases le_total (u / d) (v / d) with huv | hvu
    · exact ordered_spans hAint hBint huv hvqpos hAzero hAtop hBzero hBtop hABgcdInt hnorm
    · have hBA : (B ∪ A).gcd (fun n ↦ (n : ℤ)) = 1 := by
        rw [union_comm]
        exact hABgcdInt
      have hnorm' : (B+A).card + 4 ≤ B.card+A.card+min B.card A.card := by
        rw [add_comm B A, add_comm B.card A.card, min_comm B.card A.card]
        exact hnorm
      have h := ordered_spans hBint hAint hvu huqpos hBzero hBtop hAzero hAtop hBA hnorm'
      rw [add_comm B A] at h
      exact h.symm
  rw [hBcard, hAcard, ← hsumcard] at both
  have huL : u ≤ l := (Nat.sub_le sM s).trans (hl sM hsMS)
  have hvL : v ≤ L := (Nat.sub_le tM t).trans (hL tM htMT)
  refine ⟨d, s, t, u / d, v / d, hdpos, hdu.trans huL,
    (Nat.div_le_self u d).trans huL, (Nat.div_le_self v d).trans hvL,
    both.1, both.2, hsS, ?_, htT, ?_, ?_, ?_⟩
  · dsimp only [u]
    rw [Nat.mul_div_cancel' (hSdiv sM hsMS), Nat.add_sub_of_le (hSmin sM hsMS)]
    exact hsMS
  · dsimp only [v]
    rw [Nat.mul_div_cancel' (hTdiv tM htMT), Nat.add_sub_of_le (hTmin tM htMT)]
    exact htMT
  · intro x hx
    refine ⟨(x-s) / d, Nat.div_le_div_right (Nat.sub_le_sub_right (hSmax x hx) s), ?_⟩
    rw [Nat.mul_div_cancel' (hSdiv x hx), Nat.add_sub_of_le (hSmin x hx)]
  · intro y hy
    refine ⟨(y-t) / d, Nat.div_le_div_right (Nat.sub_le_sub_right (hTmax y hy) t), ?_⟩
    rw [Nat.mul_div_cancel' (hTdiv y hy), Nat.add_sub_of_le (hTmin y hy)]

end Ouyang

end IntegerProgressionSupport

section ShortColumnSupport

open Finset
open scoped Pointwise

namespace Ouyang.ShortColumns

variable {p : ℕ} {A B C : Finset (ZMod p)}

/-- Transpose the count of crossings and use the column cap. -/
lemma crossing_le (hcap : Capped A B C) :
    (∑ x ∈ A, (B.filter fun y => x+y ∈ C).card) ≤ B.card := by
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, if x+y ∈ C then 1 else (0 : ℕ) := by
      simp only [sum_boole, Nat.cast_id]
    _ = ∑ y ∈ B, ∑ x ∈ A, if x+y ∈ C then 1 else (0 : ℕ) := sum_comm
    _ ≤ ∑ _ ∈ B, (1 : ℕ) := by
      apply sum_le_sum
      intro y hy
      rw [sum_boole, Nat.cast_id]
      exact hcap y hy
    _ = _ := by simp

/-- A row without crossings may be chosen anywhere. Otherwise a row of
minimum height has at most one crossing. -/
lemma sparse_row (hcap : Capped A B C) (ha : A.Nonempty) (hba : B.card ≤ A.card)
    (ξ : ZMod p → ℕ) :
    ∃ a ∈ A, (B.filter fun t => a+t ∈ C).card = 0 ∨
      ((B.filter fun t => a+t ∈ C).card ≤ 1 ∧ ∀ x ∈ A, ξ a ≤ ξ x) := by
  by_cases he : ∃ a ∈ A, (B.filter fun t => a+t ∈ C).card = 0
  · obtain ⟨a, ha', hzero⟩ := he
    exact ⟨a, ha', Or.inl hzero⟩
  obtain ⟨a, ha', hmin⟩ := A.exists_min_image ξ ha
  refine ⟨a, ha', Or.inr ⟨?_, hmin⟩⟩
  by_contra! h
  have hn : ∀ x ∈ A, 1 ≤ (B.filter fun y => x+y ∈ C).card := by
    intro x hx
    exact Nat.pos_of_ne_zero (fun hx0 => he ⟨x,hx,hx0⟩)
  have big := sum_lt_sum (f := fun _ => (1 : ℕ)) hn ⟨a, ha', h⟩
  have hle := (crossing_le hcap).trans hba
  have heq : (∑ _ ∈ A, (1 : ℕ)) = A.card := by simp
  rw [heq] at big
  exact big.not_ge hle

variable [Fact p.Prime]

lemma missing_card (hcap : Capped A B C) :
    C.card ≤ (A+B)ᶜ.card + B.card := by
  let T := fun y : ZMod p => (A.filter fun x => x+y ∈ C).image fun x => x+y
  have hsize : ∀ y ∈ B, (T y).card ≤ 1 := by
    intro y hy
    exact card_image_le.trans (hcap y hy)
  have hi := card_biUnion_le_card_mul B T 1 hsize
  rw [Nat.mul_one] at hi
  have hs : C ⊆ (A+B)ᶜ ∪ B.biUnion T := by
    intro z hz
    by_cases h : z ∈ A+B
    · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp h
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨y, hy, mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hz⟩, rfl⟩⟩)
    · exact mem_union_left _ (mem_compl.mpr h)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl hi))

end Ouyang.ShortColumns

open Finset
open scoped Pointwise

namespace Ouyang.ShortColumns

variable {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}

/-- A monotone path in a lifted addition table gives too many allowed sums. -/
lemma no_path (hcap : Capped A B C) (ha : A.Nonempty) (hba : B.card ≤ A.card)
    (hsum : A.card+B.card+C.card = p+4) {L : ℕ} (hL : L < p)
    (h0 : 0 ∈ B) (hend : (L : ZMod p) ∈ B) (hspan : ∀ y ∈ B, y.val ≤ L)
    (ξ : ZMod p → ℕ) (hinj : Function.Injective ξ)
    (hlin : ∀ x ∈ A, ∀ y ∈ B, ξ (x+y) = ξ x + y.val) : False := by
  obtain ⟨a, ha', haRow⟩ := sparse_row hcap ha hba ξ
  let f := fun x : ZMod p => if ξ x < ξ a then x else x + (L : ZMod p)
  let R := (A.erase a).filter fun x => f x ∈ C
  let X := (A.erase a).filter fun x => f x ∉ C
  let Y := B.filter fun y => a+y ∉ C
  have hwaste : R.card + (B.filter fun y => a+y ∈ C).card ≤ 2 := by
    have hz : (A.filter fun x => x ∈ C).card ≤ 1 := by
      simpa using hcap 0 h0
    have he := hcap _ hend
    rcases haRow with hempty | ⟨hone, hmin⟩
    · have hs : R ⊆ (A.filter fun x => x ∈ C) ∪ (A.filter fun x => x+L ∈ C) := by
        intro x hx
        obtain ⟨her, hf⟩ := mem_filter.mp hx
        have hxA := (mem_erase.mp her).2
        dsimp only [f] at hf
        split at hf
        · exact mem_union_left _ (mem_filter.mpr ⟨hxA, hf⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hxA, hf⟩)
      have hu := (card_le_card hs).trans (card_union_le _ _)
      omega
    · have hs : R ⊆ A.filter fun x => x+L ∈ C := by
        intro x hx
        obtain ⟨her, hf⟩ := mem_filter.mp hx
        have hxA := (mem_erase.mp her).2
        change (if ξ x < ξ a then x else x + (L : ZMod p)) ∈ C at hf
        rw [if_neg (not_lt.mpr (hmin _ hxA))] at hf
        exact mem_filter.mpr ⟨hxA, hf⟩
      have hu := (card_le_card hs).trans he
      omega
  have eval : ∀ x ∈ A, ξ (f x) = if ξ x < ξ a then ξ x else ξ x+L := by
    intro x hx
    dsimp only [f]
    split
    · rfl
    · rw [hlin x hx _ hend, ZMod.val_natCast_of_lt hL]
  have hxA : ∀ x ∈ X, x ∈ A :=
    fun x hx => (mem_erase.mp (mem_filter.mp hx).1).2
  have hi : Set.InjOn f ↑X := by
    intro x hx y hy heq
    have h := congrArg ξ heq
    rw [eval x (hxA x hx), eval y (hxA y hy)] at h
    apply hinj
    split_ifs at h <;> omega
  have hj : Set.InjOn (fun y => a+y) ↑Y := by
    intro x _ y _ heq
    exact add_left_cancel heq
  have hdis : Disjoint (X.image f) (Y.image (fun y => a+y)) := by
    refine disjoint_left.mpr ?_
    intro z hzx hzy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hzx
    obtain ⟨y, hy, heq⟩ := mem_image.mp hzy
    have hne : ξ x ≠ ξ a := fun h => (mem_erase.mp (mem_filter.mp hx).1).1 (hinj h)
    have hyB := (mem_filter.mp hy).1
    have hval := hspan y hyB
    have h := congrArg ξ heq
    rw [hlin a ha' y hyB, eval x (hxA x hx)] at h
    split_ifs at h <;> omega
  have hs : X.image f ∪ Y.image (fun y => a+y) ⊆ Cᶜ := by
    intro z hz
    apply mem_compl.mpr
    rcases mem_union.mp hz with hx | hy
    · obtain ⟨x, hx', rfl⟩ := mem_image.mp hx
      have ht := mem_filter.mp hx'
      exact ht.2
    · obtain ⟨y, hy', rfl⟩ := mem_image.mp hy
      have ht := mem_filter.mp hy'
      exact ht.2
  have hu := card_le_card hs
  rw [card_union_of_disjoint hdis, card_image_iff.mpr hi, card_image_iff.mpr hj] at hu
  have hx : R.card + X.card = (A.erase a).card :=
    card_filter_add_card_filter_not (fun x => f x ∈ C)
  rw [card_erase_of_mem ha'] at hx
  have hy : (B.filter fun y => a+y ∈ C).card + Y.card = B.card :=
    card_filter_add_card_filter_not (fun y => a+y ∈ C)
  have hc := card_add_card_compl C
  rw [ZMod.card] at hc
  omega

/-- Each cyclic window of the column span meets the row set. -/
lemma no_gap (hcap : Capped A B C) (ha : A.Nonempty) (hba : B.card ≤ A.card)
    (hsum : A.card+B.card+C.card = p+4) {L : ℕ} (hL : L < p)
    (h0 : 0 ∈ B) (hend : (L : ZMod p) ∈ B) (hspan : ∀ y ∈ B, y.val ≤ L)
    (z : ZMod p) : ∃ i : ℕ, i ≤ L ∧ z - (i : ZMod p) ∈ A := by
  by_contra! hgap
  let ξ := fun x : ZMod p => (x-z).val
  have hi : Function.Injective ξ := by
    intro x y heq
    have h : x-z = y-z := ZMod.val_injective p heq
    exact sub_left_inj.mp h
  apply no_path hcap ha hba hsum hL h0 hend hspan ξ hi
  intro x hx y hy
  have small : (x-z).val + y.val < p := by
    by_contra! h
    let i := p-(x-z).val
    have hiL : i ≤ L := by
      have := hspan y hy
      dsimp only [i]
      omega
    have hcast : (i : ZMod p) = z-x := by
      dsimp only [i]
      rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val]
      abel
    have hne := hgap i hiL
    rw [hcast, sub_sub_cancel] at hne
    exact hne hx
  dsimp only [ξ]
  rw [show x+y-z = x-z+y by abel, ZMod.val_add_of_lt small]

end Ouyang.ShortColumns

open Finset
open scoped Pointwise

namespace Ouyang.ShortColumns

variable {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} {L k : ℕ}

/-- Under a span of at most the column count, all missing sums require the
same missing column. The endpoints make it an interior column. -/
lemma one_hole (hcap : Capped A B C) (ha : A.Nonempty) (hba : B.card ≤ A.card)
    (hc : B.card + 4 ≤ C.card) (hsum : A.card+B.card+C.card = p+4)
    (hL : L < p) (h0 : 0 ∈ B) (hend : (L : ZMod p) ∈ B)
    (hspan : ∀ y ∈ B, y.val ≤ L) (hshort : L ≤ B.card) :
    L = B.card ∧ ∃ k : ℕ, 0 < k ∧ k < L ∧
      (∀ i : ℕ, i ≤ L → i ≠ k → (i : ZMod p) ∈ B) ∧
      ∀ z ∈ (A+B)ᶜ, z-(k : ZMod p) ∈ A := by
  let V := B.image fun y => y.val
  let T := Icc 0 L \ V
  have hV : V ⊆ Icc 0 L := by
    intro t ht
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact mem_Icc.mpr ⟨Nat.zero_le _, hspan _ hy⟩
  have hv : V.card = B.card := card_image_iff.mpr (ZMod.val_injective p).injOn
  have ht : T.card = L+1-B.card := by
    dsimp only [T]
    rw [card_sdiff_of_subset hV, hv, Nat.card_Icc, Nat.sub_zero]
  have hle : T.card ≤ 1 := by omega
  have hmiss : ∀ t : ℕ, t ≤ L → (t : ZMod p) ∉ B → t ∈ T := by
    intro t htL hn
    refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, htL⟩, ?_⟩
    intro hm
    obtain ⟨y, hy, hyt⟩ := mem_image.mp hm
    change y.val = t at hyt
    rw [← hyt, ZMod.natCast_zmod_val] at hn
    exact hn hy
  have hforbid : ∀ z ∈ (A+B)ᶜ, ∀ t : ℕ, z-(t : ZMod p) ∈ A → (t : ZMod p) ∉ B := by
    intro z hz t hzt htB
    exact (mem_compl.mp hz) (mem_add.mpr ⟨z-t,hzt,t,htB,sub_add_cancel _ _⟩)
  have hu := missing_card hcap
  have hn : (A+B)ᶜ.Nonempty := card_pos.mp (by omega)
  obtain ⟨z, hz⟩ := hn
  obtain ⟨i, hi, hzi⟩ := no_gap hcap ha hba hsum hL h0 hend hspan z
  have hin := hforbid z hz i hzi
  have hit := hmiss i hi hin
  have hpos : 0 < T.card := card_pos.mpr ⟨i, hit⟩
  have hipt : 0 < i := by
    by_contra! h
    rw [show i = 0 by omega, Nat.cast_zero] at hin
    exact hin h0
  have hilt : i < L := by
    by_contra! h
    rw [show i = L by omega] at hin
    exact hin hend
  refine ⟨by omega, i, hipt, hilt, ?_, ?_⟩
  · intro j hj hne
    by_contra hjn
    exact hne (card_le_one_iff.mp hle (hmiss j hj hjn) hit)
  · intro w hw
    obtain ⟨j,hj,hwj⟩ := no_gap hcap ha hba hsum hL h0 hend hspan w
    have heq := card_le_one_iff.mp hle (hmiss j hj (hforbid w hw j hwj)) hit
    rw [← heq]
    exact hwj

/-- A small nonzero difference of two missing sums would represent
one of the sums using the other sum's forced row. -/
lemma gap_distance
    (hB : ∀ i : ℕ, i ≤ L → i ≠ k → (i : ZMod p) ∈ B)
    (hrow : ∀ z ∈ (A+B)ᶜ, z-(k : ZMod p) ∈ A)
    {z w : ZMod p} (hz : z ∈ (A+B)ᶜ) (hw : w ∈ (A+B)ᶜ)
    {d : ℕ} (hd : 0 < d) (hkl : k ≤ L) (hs : d ≤ k ∨ d ≤ L-k) :
    z ≠ w+(d : ZMod p) := by
  intro heq
  rcases hs with hs | hs
  · apply (mem_compl.mp hw)
    refine mem_add.mpr ⟨z-k, hrow z hz, ↑(k-d), hB _ (by omega) (by omega), ?_⟩
    rw [heq, Nat.cast_sub hs]
    abel
  · apply (mem_compl.mp hz)
    refine mem_add.mpr ⟨w-k, hrow w hw, ↑(k+d), hB _ (by omega) (by omega), ?_⟩
    rw [heq, Nat.cast_add]
    abel

/-- The two sides of the missing column each pack into the complement of A. -/
lemma block_pack
    (hB : ∀ i : ℕ, i ≤ L → i ≠ k → (i : ZMod p) ∈ B)
    (hrow : ∀ z ∈ (A+B)ᶜ, z-(k : ZMod p) ∈ A)
    (hkl : k ≤ L) (J : Finset ℕ) (hJ : ∀ i ∈ J, i ≤ L ∧ i ≠ k)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i < j → j-i ≤ k ∨ j-i ≤ L-k) :
    let R := ((A+B)ᶜ ×ˢ J).image fun t => t.1-(t.2 : ZMod p)
    R ⊆ Aᶜ ∧ R.card = (A+B)ᶜ.card * J.card := by
  have hneq : ∀ z ∈ (A+B)ᶜ, ∀ w ∈ (A+B)ᶜ, ∀ i ∈ J, ∀ j ∈ J, i < j →
      z-(i : ZMod p) ≠ w-(j : ZMod p) := by
    intro z hz w hw i hi j hj hij heq
    apply gap_distance hB hrow hw hz (Nat.sub_pos_of_lt hij) hkl (hsep i hi j hj hij)
    rw [Nat.cast_sub hij.le]
    calc
      w = w-j+j := (sub_add_cancel _ _).symm
      _ = z + ((j : ZMod p)-i) := by rw [← heq]; abel
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨⟨z,i⟩, hzi, rfl⟩ := mem_image.mp hx
    obtain ⟨hz,hi⟩ := mem_product.mp hzi
    apply mem_compl.mpr
    intro hxA
    exact (mem_compl.mp hz) (mem_add.mpr
      ⟨z-i,hxA,i,hB i (hJ i hi).1 (hJ i hi).2,sub_add_cancel _ _⟩)
  · rw [← card_product]
    apply card_image_iff.mpr
    rintro ⟨z,i⟩ hzi ⟨w,j⟩ hwj heq
    obtain ⟨hz,hi⟩ := mem_product.mp hzi
    obtain ⟨hw,hj⟩ := mem_product.mp hwj
    change z - (i : ZMod p) = w - (j : ZMod p) at heq
    have he : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim (hneq z hz w hw i hi j hj h heq)
      · exact h
      · exact False.elim (hneq w hw z hz j hj i hi h heq.symm)
    subst j
    have : z = w := sub_left_inj.mp heq
    subst w
    rfl

end Ouyang.ShortColumns

open Finset
open scoped Pointwise

namespace Ouyang.ShortColumns

/-- The two injective packings exactly exhaust the complement. -/
lemma packing_rigid {b c q k u : ℕ} (hb : 4 ≤ b) (hc : b+4 ≤ c)
    (hs : b+c = q+4) (hm : c ≤ u+b) (hk : k ≤ b)
    (hl : u*k ≤ q) (hr : u*(b-k) ≤ q) :
    u*k = q ∧ 2*k = b := by
  have he : b*b + 2*(b+c) ≤ b*c + 8 := by
    zify
    have hf : (0 : ℤ) ≤ ((b : ℤ)-2)*((c : ℤ)-b-4) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have hw := Nat.mul_le_mul_left b hm
  rw [Nat.mul_add, Nat.mul_comm b u] at hw
  have ht : u*k + u*(b-k) = u*b := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hk]
  have hu : 0 < u := by omega
  have hk' := Nat.eq_of_mul_eq_mul_left hu (show u*k = u*(b-k) by omega)
  omega

lemma no_proper_shift {p : ℕ} [Fact p.Prime] (R : Finset (ZMod p))
    (hne : R.Nonempty) (hsmall : R.card < p) (d : ZMod p) (hd : d ≠ 0)
    (hclosed : ∀ x ∈ R, x+d ∈ R) : False := by
  let V : Finset (ZMod p) := {d, 0}
  have hv : V.card = 2 := by simp [V, hd]
  have hV : V.Nonempty := card_pos.mp (by omega)
  have hsub : R + V ⊆ R := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    rcases mem_insert.mp hy with he | he
    · rw [he]
      exact hclosed x hx
    · rw [mem_singleton.mp he, add_zero]
      exact hx
  have h := (ZMod.cauchy_davenport (Fact.out : p.Prime) hne hV).trans (card_le_card hsub)
  omega

end Ouyang.ShortColumns

namespace Ouyang
open ShortColumns

theorem columns_two_holes {p : ℕ} [Fact p.Prime] (A B C : Finset (ZMod p))
    (hcap : Capped A B C) (hb : 4 ≤ B.card) (hba : B.card ≤ A.card)
    (hc : B.card + 4 ≤ C.card) (hsum : A.card + B.card + C.card = p + 4)
    (L : ℕ) (hL : L < p) (h0 : 0 ∈ B) (hend : (L : ZMod p) ∈ B)
    (hspan : ∀ y ∈ B, y.val ≤ L) : B.card + 1 ≤ L := by
  by_contra! hshort
  have ha : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨hLb,k,hk,hkL,hB,hrow⟩ := one_hole hcap ha hba hc hsum hL h0 hend hspan (Nat.le_of_lt_succ hshort)
  let J := Ico 0 k
  let K := Ico (k+1) (L+1)
  have left : ∀ i ∈ J, i < k := fun _ hi => (mem_Ico.mp hi).2
  have right : ∀ i ∈ K, k < i ∧ i ≤ L := by
    intro i hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    omega
  obtain ⟨hleft,hl⟩ := block_pack hB hrow hkL.le J
    (by intro i hi; have := left _ hi; omega)
    (by intro i _ j hj _; have := left _ hj; omega)
  obtain ⟨hright,hr⟩ := block_pack hB hrow hkL.le K
    (by intro i hi; have := right _ hi; omega)
    (by intro i hi j hj _; have := right _ hi; have := right _ hj; omega)
  have hJ : J.card = k := by simp [J]
  have hK : K.card = L-k := by simp [K]
  rw [hJ] at hl
  rw [hK] at hr
  have hleftN := hl.symm.trans_le (card_le_card hleft)
  have hrightN := hr.symm.trans_le (card_le_card hright)
  have hca := card_add_card_compl A
  rw [ZMod.card] at hca
  have hmiss := missing_card hcap
  obtain ⟨hfull,hmid⟩ := packing_rigid (b := L) (c := C.card)
    (by omega) (by omega) (by omega) (by omega) hkL.le hleftN hrightN
  have hcover := eq_of_subset_of_card_le hleft (hl.trans hfull).ge
  let d := ((k+1 : ℕ) : ZMod p)
  have hd : d ≠ 0 := by
    have hv : d.val = k+1 := ZMod.val_natCast_of_lt (by omega)
    intro h
    rw [h, ZMod.val_zero] at hv
    omega
  apply no_proper_shift Aᶜ (card_pos.mp (by omega)) (by omega) (-d) (neg_ne_zero.mpr hd)
  intro x hx
  rw [← hcover] at hx
  obtain ⟨⟨z,i⟩, hzi, rfl⟩ := mem_image.mp hx
  obtain ⟨hz, hi⟩ := mem_product.mp hzi
  have hi' : i < k := left _ hi
  apply hright
  apply mem_image.mpr
  refine ⟨(z,i+(k+1)), mem_product.mpr ⟨hz, mem_Ico.mpr ⟨by omega, by omega⟩⟩, ?_⟩
  change z - ((i+(k+1) : ℕ) : ZMod p) = z - (i : ZMod p) + -d
  dsimp only [d]
  rw [Nat.cast_add]
  abel

end Ouyang

end ShortColumnSupport

namespace Ouyang

variable {p : ℕ}

open scoped ComplexConjugate

noncomputable def weightedD (A B C : Finset (ZMod p)) (u v w : ℝ) (d : ZMod p) : ℝ :=
  u * deficit A d + v * deficit B d + w * deficit C d

noncomputable def weightedH (A B C : Finset (ZMod p)) (u v w : ℝ) : ℝ :=
  u * A.card * ((p : ℝ) - A.card) + v * B.card * ((p : ℝ) - B.card) +
    w * C.card * ((p : ℝ) - C.card)

noncomputable def weightedR (A B C : Finset (ZMod p)) (u v w : ℝ) (d : ZMod p) : ℝ :=
  1 - (p : ℝ) * weightedD A B C u v w d / weightedH A B C u v w

noncomputable def shiftT (A B C : Finset (ZMod p)) (d : ZMod p) : ℝ :=
  1 - (p : ℝ) * ((N A B C d : ℝ) + N A B C (-d)) / (2 * A.card * B.card * C.card)

noncomputable def weightedP (A B C : Finset (ZMod p)) (u v w κ : ℝ) (d : ZMod p) : ℝ :=
  κ * weightedR A B C u v w d - shiftT A B C d

variable [NeZero p]

noncomputable def fieldMean (f : ZMod p → ℝ) : ℝ := (∑ d, f d) / (p : ℝ)

noncomputable def hat (A : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  ∑ x ∈ A, ZMod.stdAddChar (r * x)

noncomputable def weightedPower (A B C : Finset (ZMod p)) (u v w : ℝ) (r : ZMod p) : ℝ :=
  u * ‖hat A r‖ ^ 2 + v * ‖hat B r‖ ^ 2 + w * ‖hat C r‖ ^ 2

def PowerBound (A B C : Finset (ZMod p)) (u v w κ : ℝ) : Prop :=
  ∀ r : ZMod p, r ≠ 0 →
    weightedH A B C u v w * ‖hat A r‖ * ‖hat B r‖ * ‖hat C r‖ ≤
      κ * A.card * B.card * C.card * weightedPower A B C u v w r

namespace Spectrum

noncomputable def wave (r t : ZMod p) : ℂ := ZMod.stdAddChar (r * t)

lemma wave_zero (r : ZMod p) : wave r 0 = 1 := by
  rw [wave, mul_zero, AddChar.map_zero_eq_one]

lemma zero_wave (t : ZMod p) : wave 0 t = 1 := by
  rw [wave, zero_mul, AddChar.map_zero_eq_one]

lemma wave_norm (r t : ZMod p) : ‖wave r t‖ = 1 := by
  rw [wave, ZMod.stdAddChar_apply, Circle.norm_coe]

lemma conj_wave (r t : ZMod p) : conj (wave r t) = wave r (-t) := by
  rw [← Complex.inv_eq_conj (wave_norm r t), wave, wave, mul_neg, AddChar.map_neg_eq_inv]

lemma wave_mul (r x y : ZMod p) : wave r x * wave r y = wave r (x+y) := by
  unfold wave
  rw [mul_add, AddChar.map_add_eq_mul]

lemma wave_cancel (q r d : ZMod p) : wave r (-d) * wave q d = wave (q-r) d := by
  unfold wave
  rw [← AddChar.map_add_eq_mul, mul_neg, sub_mul, sub_eq_add_neg, add_comm]

lemma orth (t : ZMod p) :
    ∑ r : ZMod p, wave r t = if t = 0 then (p : ℂ) else 0 := by
  unfold wave
  rw [AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split <;> simp

lemma orth' (r : ZMod p) :
    ∑ t : ZMod p, wave r t = if r = 0 then (p : ℂ) else 0 := by
  simpa only [wave, mul_comm r] using orth r

lemma hat_eq (A : Finset (ZMod p)) (r : ZMod p) : hat A r = ∑ x ∈ A, wave r x := rfl

lemma hat_zero (A : Finset (ZMod p)) : hat A 0 = (A.card : ℂ) := by
  simp [hat_eq, zero_wave]

lemma detect (C : Finset (ZMod p)) (x t d : ZMod p) :
    ∑ r : ZMod p, wave r x * conj (hat C r) * wave r t * wave r (-d) =
      if x+t-d ∈ C then (p : ℂ) else 0 := by
  simp only [hat_eq, map_sum, mul_sum, sum_mul, conj_wave, wave_mul]
  rw [sum_comm]
  have he (z : ZMod p) : x + -z + t + -d = x+t-d-z := by abel
  simp only [he, orth, sub_eq_zero, sum_ite_eq]

lemma pair_expansion (A C : Finset (ZMod p)) (t d : ZMod p) :
    ∑ r : ZMod p, hat A r * conj (hat C r) * wave r t * wave r (-d) =
      (p : ℂ) * (A.filter fun x => x + t - d ∈ C).card := by
  simp only [hat_eq A, sum_mul]
  rw [sum_comm]
  simp only [detect, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [mul_comm]

lemma auto_expansion (A : Finset (ZMod p)) (d : ZMod p) :
    ∑ r ∈ univ.erase (0 : ZMod p), ((‖hat A r‖ ^ 2 : ℝ) : ℂ) * wave r (-d) =
      (A.card : ℂ) * ((p : ℂ) - A.card) - (p : ℂ) * deficit A d := by
  have h := pair_expansion A A 0 d
  simp only [wave_zero, mul_one, add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have hm : ((A.filter fun x => x - d ∈ A).card : ℂ) + (deficit A d : ℂ) = A.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := A) (fun x => x - d ∈ A))
  rw [sum_erase_eq_sub (mem_univ _), h, zero_wave, mul_one, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, hat_zero, map_natCast]
  rw [show ((A.filter fun x => x-d ∈ A).card : ℂ) = A.card - deficit A d from
    eq_sub_of_add_eq hm]
  ring

noncomputable def triple (A B C : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  hat A r * hat B r * conj (hat C r)

lemma triple_expansion (A B C : Finset (ZMod p)) (d : ZMod p) :
    ∑ r ∈ univ.erase (0 : ZMod p), triple A B C r * wave r (-d) =
      (p : ℂ) * N A B C d - (A.card : ℂ) * B.card * C.card := by
  rw [sum_erase_eq_sub (mem_univ _), zero_wave, mul_one]
  have h0 : triple A B C 0 = (A.card : ℂ) * B.card * C.card := by
    rw [triple, hat_zero, hat_zero, hat_zero, map_natCast]
  rw [h0]
  congr 1
  have he (r : ZMod p) : triple A B C r = hat A r * conj (hat C r) * hat B r := by
    rw [triple, mul_right_comm]
  simp only [he, hat_eq B, mul_sum, sum_mul]
  rw [sum_comm]
  simp only [pair_expansion, N, Nat.cast_sum, mul_sum]

end Spectrum
end Ouyang

namespace Ouyang.Spectrum

open scoped ComplexConjugate

variable {p : ℕ} [NeZero p]

/-- Real synthesis on all nonzero frequencies, with the negative sign on inversion. -/
def Expansion (f a : ZMod p → ℝ) : Prop :=
  ∀ d, (f d : ℂ) = ∑ r ∈ univ.erase (0 : ZMod p), (a r : ℂ) * wave r (-d)

variable {f g a b : ZMod p → ℝ}

lemma Expansion.at_zero (hf : Expansion f a) :
    ∑ r ∈ univ.erase (0 : ZMod p), a r = f 0 := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, neg_zero, wave_zero, mul_one] using (hf 0).symm

lemma Expansion.freq (hf : Expansion f a) (q : ZMod p) :
    ∑ d, (f d : ℂ) * wave q d = if q = 0 then 0 else (p : ℂ) * a q := by
  have h (d : ZMod p) : (f d : ℂ) * wave q d =
      ∑ r ∈ univ.erase (0 : ZMod p), (a r : ℂ) * wave (q-r) d := by
    rw [hf d, sum_mul]
    exact sum_congr rfl fun r _ => by rw [mul_assoc, wave_cancel]
  simp only [h]
  rw [sum_comm]
  simp only [← mul_sum, orth', sub_eq_zero, mul_ite, mul_zero, sum_ite_eq]
  by_cases hq : q = 0 <;> simp [hq, mul_comm]

lemma Expansion.mean (hf : Expansion f a) : fieldMean f = 0 := by
  have h : ∑ d, f d = 0 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, zero_wave, mul_one, if_true, Complex.ofReal_zero] using hf.freq 0
  rw [fieldMean, h, zero_div]

lemma Expansion.square (hf : Expansion f a) :
    fieldMean (fun d => f d ^ 2) = ∑ r ∈ univ.erase (0 : ZMod p), a r ^ 2 := by
  have hc (d : ZMod p) : (f d : ℂ) =
      ∑ r ∈ univ.erase (0 : ZMod p), (a r : ℂ) * wave r d := by
    simpa only [map_sum, map_mul, Complex.conj_ofReal, conj_wave, neg_neg] using
      congrArg (starRingEnd ℂ) (hf d)
  have h (d : ZMod p) : (f d : ℂ)^2 =
      ∑ r ∈ univ.erase (0 : ZMod p), (a r : ℂ) * ((f d : ℂ) * wave r d) := by
    calc
      _ = (f d : ℂ) * (∑ r ∈ univ.erase (0 : ZMod p), (a r : ℂ) * wave r d) := by
        rw [← hc, sq]
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
  rw [fieldMean, div_eq_iff (by exact_mod_cast NeZero.ne p : (p : ℝ) ≠ 0)]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast, h]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun r hr => ?_
  rw [← mul_sum, hf.freq, if_neg (mem_erase.mp hr).1]
  ring

lemma Expansion.bound (hf : Expansion f a) (ha : ∀ r, r ≠ 0 → 0 ≤ a r) (d : ZMod p) :
    |f d| ≤ f 0 := by
  calc
    |f d| = ‖(f d : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ r ∈ univ.erase (0 : ZMod p), ‖(a r : ℂ) * wave r (-d)‖ := by
      rw [hf d]
      exact norm_sum_le _ _
    _ = f 0 := by
      rw [← hf.at_zero]
      refine sum_congr rfl fun r hr => ?_
      rw [norm_mul, wave_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (ha r (mem_erase.mp hr).1)]

lemma Expansion.positive_frequency (hf : Expansion f a) (hg : Expansion g b)
    (ha : ∀ r, r ≠ 0 → 0 ≤ a r) (hb : ∀ r, r ≠ 0 → 0 ≤ b r) (k : ℕ) (q : ZMod p) :
    ∃ y : ℝ, 0 ≤ y ∧ (∑ d, ((f d * g d ^ k : ℝ) : ℂ) * wave q d) = (y : ℂ) := by
  induction k generalizing q with
  | zero =>
    by_cases hq : q = 0
    · refine ⟨0, le_rfl, ?_⟩
      simp only [pow_zero, mul_one, hf.freq, if_pos hq, Complex.ofReal_zero]
    · refine ⟨(p : ℝ) * a q, mul_nonneg (Nat.cast_nonneg p) (ha q hq), ?_⟩
      simp only [pow_zero, mul_one, hf.freq, if_neg hq, Complex.ofReal_mul, Complex.ofReal_natCast]
  | succ k ih =>
    choose y hy ey using ih
    refine ⟨∑ r ∈ univ.erase (0 : ZMod p), b r * y (q-r),
      sum_nonneg fun r hr => mul_nonneg (hb r (mem_erase.mp hr).1) (hy (q-r)), ?_⟩
    have h (d : ZMod p) : ((f d * g d ^ (k+1) : ℝ) : ℂ) * wave q d =
        ∑ r ∈ univ.erase (0 : ZMod p), (b r : ℂ) *
          (((f d * g d ^ k : ℝ) : ℂ) * wave (q-r) d) := by
      calc
        _ = ((f d * g d ^ k : ℝ) : ℂ) * ((g d : ℂ) * wave q d) := by
          rw [pow_succ, ← mul_assoc (f d), Complex.ofReal_mul, mul_assoc]
        _ = _ := by
          rw [hg d, sum_mul, mul_sum]
          refine sum_congr rfl fun r _ => ?_
          rw [mul_assoc (b r : ℂ), wave_cancel, mul_left_comm]
    simp only [h]
    rw [sum_comm, Complex.ofReal_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_sum, ey, Complex.ofReal_mul]

lemma Expansion.moment (hf : Expansion f a) (hg : Expansion g b)
    (ha : ∀ r, r ≠ 0 → 0 ≤ a r) (hb : ∀ r, r ≠ 0 → 0 ≤ b r) (k : ℕ) :
    0 ≤ fieldMean (fun d => f d * g d ^ k) := by
  obtain ⟨y, hy, ey⟩ := hf.positive_frequency hg ha hb k 0
  have e : ∑ d, f d * g d ^ k = y := by
    apply Complex.ofReal_injective
    simpa only [zero_wave, mul_one, Complex.ofReal_sum] using ey
  rw [fieldMean, e]
  exact div_nonneg hy (Nat.cast_nonneg _)

end Ouyang.Spectrum

namespace Ouyang

open scoped ComplexConjugate

variable {p : ℕ}

lemma weightedD_zero (A B C : Finset (ZMod p)) (u v w : ℝ) : weightedD A B C u v w 0 = 0 := by
  have hz (E : Finset (ZMod p)) : deficit E 0 = 0 := by
    rw [deficit, card_eq_zero]
    ext x
    simp
  simp [weightedD, hz]

lemma weightedR_zero (A B C : Finset (ZMod p)) (u v w : ℝ) : weightedR A B C u v w 0 = 1 := by
  simp [weightedR, weightedD_zero]

namespace Spectrum

variable {A B C : Finset (ZMod p)} {u v w κ : ℝ}

lemma capped_zero (hc : Capped A B C) : N A B C 0 ≤ B.card := by
  simp only [N, sub_zero]
  calc
    _ ≤ ∑ _t ∈ B, (1 : ℕ) := sum_le_sum hc
    _ = B.card := by simp

variable [NeZero p]

noncomputable def realTriple (A B C : Finset (ZMod p)) (r : ZMod p) : ℝ :=
  -(triple A B C r).re

lemma realTriple_expansion (A B C : Finset (ZMod p)) :
    Expansion (fun d => (A.card : ℝ) * B.card * C.card -
      (p : ℝ) * ((N A B C d : ℝ) + N A B C (-d)) / 2) (realTriple A B C) := by
  intro d
  have hm := congrArg (starRingEnd ℂ) (triple_expansion A B C (-d))
  simp only [neg_neg, map_sum, map_mul, map_sub, map_natCast, conj_wave] at hm
  have he (r : ZMod p) :
      (realTriple A B C r : ℂ) * wave r (-d) =
      -(triple A B C r * wave r (-d) + conj (triple A B C r) * wave r (-d)) / 2 := by
    rw [← add_mul, Complex.add_conj, realTriple]
    push_cast
    ring
  simp only [he, ← sum_div, sum_neg_distrib, sum_add_distrib, triple_expansion, hm]
  push_cast
  ring

lemma power_expansion (A B C : Finset (ZMod p)) (u v w : ℝ) :
    Expansion (fun d => weightedH A B C u v w - (p : ℝ) * weightedD A B C u v w d)
      (weightedPower A B C u v w) := by
  intro d
  have he (r : ZMod p) : (weightedPower A B C u v w r : ℂ) * wave r (-d) =
      (u : ℂ) * (((‖hat A r‖ ^ 2 : ℝ) : ℂ) * wave r (-d)) +
      (v : ℂ) * (((‖hat B r‖ ^ 2 : ℝ) : ℂ) * wave r (-d)) +
      (w : ℂ) * (((‖hat C r‖ ^ 2 : ℝ) : ℂ) * wave r (-d)) := by
    simp only [weightedPower, Complex.ofReal_add, Complex.ofReal_mul, add_mul, mul_assoc]
  simp only [he, sum_add_distrib, ← mul_sum, auto_expansion]
  unfold weightedH weightedD
  push_cast
  ring

lemma power_sum (A B C : Finset (ZMod p)) (u v w : ℝ) :
    ∑ r ∈ univ.erase (0 : ZMod p), weightedPower A B C u v w r = weightedH A B C u v w := by
  simpa only [weightedD_zero, mul_zero, sub_zero] using (power_expansion A B C u v w).at_zero

lemma power_nonneg (A B C : Finset (ZMod p)) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (r : ZMod p) : 0 ≤ weightedPower A B C u v w r := by
  unfold weightedPower
  positivity

lemma triple_sum (hc : Capped A B C) :
    (B.card : ℝ) * ((A.card : ℝ) * C.card - p) ≤
      ∑ r ∈ univ.erase (0 : ZMod p), realTriple A B C r := by
  rw [(realTriple_expansion A B C).at_zero, neg_zero]
  have hn : (N A B C 0 : ℝ) ≤ B.card := by exact_mod_cast capped_zero hc
  linarith only [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) p)]

lemma Expansion.div {f a : ZMod p → ℝ} (hf : Expansion f a) (c : ℝ) :
    Expansion (fun d => f d / c) (fun r => a r / c) := by
  intro d
  rw [Complex.ofReal_div, hf d, sum_div]
  refine sum_congr rfl fun r _ => ?_
  rw [Complex.ofReal_div, div_mul_eq_mul_div]

noncomputable def rCoeff (A B C : Finset (ZMod p)) (u v w : ℝ) (r : ZMod p) : ℝ :=
  weightedPower A B C u v w r / weightedH A B C u v w

noncomputable def tCoeff (A B C : Finset (ZMod p)) (r : ZMod p) : ℝ :=
  realTriple A B C r / ((A.card : ℝ) * B.card * C.card)

noncomputable def pCoeff (A B C : Finset (ZMod p)) (u v w κ : ℝ) (r : ZMod p) : ℝ :=
  κ * rCoeff A B C u v w r - tCoeff A B C r

lemma r_expansion (hH : 0 < weightedH A B C u v w) :
    Expansion (weightedR A B C u v w) (rCoeff A B C u v w) := by
  intro d
  have he : weightedR A B C u v w d =
      (weightedH A B C u v w - (p : ℝ) * weightedD A B C u v w d) / weightedH A B C u v w := by
    rw [sub_div, div_self hH.ne', weightedR]
  rw [he]
  exact (power_expansion A B C u v w).div (weightedH A B C u v w) d

lemma t_expansion (ha : 0 < A.card) (hb : 0 < B.card) (hc : 0 < C.card) :
    Expansion (shiftT A B C) (tCoeff A B C) := by
  intro d
  have he : shiftT A B C d =
      ((A.card : ℝ) * B.card * C.card -
        (p : ℝ) * ((N A B C d : ℝ) + N A B C (-d)) / 2) / ((A.card : ℝ) * B.card * C.card) := by
    unfold shiftT
    field_simp
  rw [he]
  exact (realTriple_expansion A B C).div ((A.card : ℝ) * B.card * C.card) d

lemma p_expansion (ha : 0 < A.card) (hb : 0 < B.card) (hc : 0 < C.card)
    (hH : 0 < weightedH A B C u v w) (κ : ℝ) :
    Expansion (weightedP A B C u v w κ) (pCoeff A B C u v w κ) := by
  intro d
  rw [weightedP, Complex.ofReal_sub, Complex.ofReal_mul, r_expansion hH d,
      t_expansion ha hb hc d, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [pCoeff, Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc]

lemma realTriple_bound (A B C : Finset (ZMod p)) (r : ZMod p) :
    |realTriple A B C r| ≤ ‖hat A r‖ * ‖hat B r‖ * ‖hat C r‖ := by
  have h := Complex.abs_re_le_norm (triple A B C r)
  rw [realTriple, abs_neg]
  simpa only [triple, norm_mul, Complex.norm_conj] using h

lemma pCoeff_nonneg (ha : 0 < A.card) (hb : 0 < B.card) (hc : 0 < C.card)
    (hH : 0 < weightedH A B C u v w) (hpow : PowerBound A B C u v w κ)
    (r : ZMod p) (hr : r ≠ 0) : 0 ≤ pCoeff A B C u v w κ r := by
  rw [pCoeff, rCoeff, tCoeff, sub_nonneg, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hH).2
  calc
    _ ≤ (‖hat A r‖ * ‖hat B r‖ * ‖hat C r‖) * weightedH A B C u v w :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (realTriple_bound A B C r)) hH.le
    _ = weightedH A B C u v w * ‖hat A r‖ * ‖hat B r‖ * ‖hat C r‖ := by ring
    _ ≤ _ := (hpow r hr).trans_eq (by ring)

end Spectrum
end Ouyang

namespace Ouyang

open scoped ComplexConjugate

variable {p : ℕ} [NeZero p] {A B C : Finset (ZMod p)} {u v w κ : ℝ}

namespace Spectrum

-- Three-variable AM–GM, by Aranduil, PR #176474.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R3.H3.R1.H2.R1.H4.R1.H2.lean#L10-L20 (via LTS Wiki)
private lemma product_budget_aux (b c d : ℝ) (hb : 0≤b) (bc : b≤c) (bd : b≤d) :
    27*b*c*d ≤ (b+c+d)^3 := by
  let x := c-b
  let y := d-b
  have xn : 0≤x := sub_nonneg.mpr bc
  have yn : 0≤y := sub_nonneg.mpr bd
  have sq : 0≤x^2-x*y+y^2 := by nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]
  have first := mul_nonneg hb sq
  have last : 0≤(x+y)^3 := by positivity
  dsimp [x,y] at first last
  nlinarith only [first,last]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R3.H3.R1.H2.R1.H4.R1.H2.lean#L22-L30 (via LTS Wiki)
theorem product_budget (b c d : ℝ) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    27*b*c*d ≤ (b+c+d)^3 := by
  rcases le_total b c with bc|cb
  · rcases le_total b d with bd|db
    · exact product_budget_aux b c d hb bc bd
    · linarith only [product_budget_aux d b c hd db (db.trans bc)]
  · rcases le_total c d with cd|dc
    · linarith only [product_budget_aux c b d hc cb cd]
    · linarith only [product_budget_aux d b c hd (dc.trans cb) dc]

lemma coefficient_cube (A B C : Finset (ZMod p)) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (r : ZMod p) : 27 * u * v * w * realTriple A B C r ^ 2 ≤ weightedPower A B C u v w r ^ 3 := by
  have h := sq_le_sq.mpr ((realTriple_bound A B C r).trans (le_abs_self _))
  calc
    _ ≤ 27 * u * v * w * (‖hat A r‖ * ‖hat B r‖ * ‖hat C r‖)^2 :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 27 * (u * ‖hat A r‖^2) * (v * ‖hat B r‖^2) * (w * ‖hat C r‖^2) := by ring
    _ ≤ _ := product_budget _ _ _ (by positivity) (by positivity) (by positivity)

lemma quadratic_step {x y L : ℝ} (hL : 0 < L) (hx : 0 ≤ x) (hy : L*y^2 ≤ x^3) (K H : ℝ) :
    2*L*K*H*y ≤ L*K^2*x + H^2*x^2 := by
  rcases hx.eq_or_lt with h | h
  · have hz : y = 0 := by
      by_contra hn
      have hp : 0 < L*y^2 := mul_pos hL (sq_pos_of_ne_zero hn)
      rw [← h] at hy
      linarith
    rw [← h, hz]
    simp
  · apply le_of_mul_le_mul_right _ h
    linarith only [mul_nonneg hL.le (sq_nonneg (K*x-H*y)),
      mul_le_mul_of_nonneg_left hy (sq_nonneg H)]

lemma moment_lower {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {L K H : ℝ}
    (hL : 0 < L) (hK : 0 ≤ K) (hH : 0 < H)
    (hx : ∀ i ∈ s, 0 ≤ x i) (he : ∑ i ∈ s, x i = H) (hy : K ≤ ∑ i ∈ s, y i)
    (hh : ∀ i ∈ s, L * y i ^ 2 ≤ x i ^ 3) :
    L * K ^ 2 / H ^ 3 ≤ ∑ i ∈ s, (x i / H) ^ 2 := by
  have h := sum_le_sum (s := s) fun i hi => quadratic_step hL (hx i hi) (hh i hi) K H
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, he] at h
  have hd := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*L*K*H by positivity)
  have ha : L*K^2*H ≤ H^2 * ∑ i ∈ s, x i ^ 2 := by linarith only [h, hd]
  simp_rw [div_pow]
  rw [← sum_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha hH.le]

lemma rCoeff_nonneg (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hH : 0 < weightedH A B C u v w) (r : ZMod p) (_hr : r ≠ 0) :
    0 ≤ rCoeff A B C u v w r :=
  div_nonneg (power_nonneg A B C hu hv hw r) hH.le

end Spectrum

open Spectrum

theorem weightedR_mean (hH : 0 < weightedH A B C u v w) :
    fieldMean (weightedR A B C u v w) = 0 :=
  (r_expansion hH).mean

theorem weightedR_variance (hcap : Capped A B C) (hac : p ≤ A.card * C.card)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hH : 0 < weightedH A B C u v w) :
    27 * u * v * w * (B.card : ℝ)^2 * ((A.card : ℝ)*C.card-p)^2 /
      weightedH A B C u v w ^ 3 ≤ fieldMean (fun d => weightedR A B C u v w d ^ 2) := by
  have hK : 0 ≤ (B.card : ℝ) * ((A.card : ℝ) * C.card - p) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hac))
  have hL : 0 < 27 * u * v * w := by positivity
  rw [(r_expansion hH).square]
  simpa only [rCoeff, mul_pow, mul_assoc] using
    moment_lower (univ.erase (0 : ZMod p)) (weightedPower A B C u v w) (realTriple A B C)
      hL hK hH (fun r _ => power_nonneg A B C hu hv hw r) (power_sum A B C u v w)
      (triple_sum hcap) (fun r _ => coefficient_cube A B C hu hv hw r)

theorem weightedR_moment (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hH : 0 < weightedH A B C u v w) (k : ℕ) :
    0 ≤ fieldMean (fun d => weightedR A B C u v w d ^ k) := by
  cases k with
  | zero =>
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun _ _ => by simp
  | succ k =>
    simpa only [pow_succ'] using (r_expansion hH).moment (r_expansion hH)
      (rCoeff_nonneg hu hv hw hH) (rCoeff_nonneg hu hv hw hH) k

theorem weightedP_abs (ha : 0 < A.card) (hb : 0 < B.card) (hc : 0 < C.card)
    (hcap : Capped A B C) (hH : 0 < weightedH A B C u v w)
    (hpow : PowerBound A B C u v w κ) (d : ZMod p) :
    |weightedP A B C u v w κ d| ≤ κ - 1 + (p : ℝ) / ((A.card : ℝ) * C.card) := by
  have hn : (N A B C 0 : ℝ) ≤ B.card := by exact_mod_cast capped_zero hcap
  calc
    _ ≤ weightedP A B C u v w κ 0 :=
      (p_expansion ha hb hc hH κ).bound (pCoeff_nonneg ha hb hc hH hpow) d
    _ = κ - 1 + (p : ℝ) * N A B C 0 / ((A.card : ℝ) * B.card * C.card) := by
      rw [weightedP, weightedR_zero, shiftT, neg_zero]
      field_simp
      ring
    _ ≤ κ - 1 + (p : ℝ) * B.card / ((A.card : ℝ) * B.card * C.card) := by gcongr
    _ = _ := by field_simp

theorem weightedP_moment (ha : 0 < A.card) (hb : 0 < B.card) (hc : 0 < C.card)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hH : 0 < weightedH A B C u v w)
    (hpow : PowerBound A B C u v w κ) (k : ℕ) :
    0 ≤ fieldMean (fun d => weightedP A B C u v w κ d * weightedR A B C u v w d ^ k) :=
  (p_expansion ha hb hc hH κ).moment (r_expansion hH) (pCoeff_nonneg ha hb hc hH hpow)
    (rCoeff_nonneg hu hv hw hH) k

end Ouyang

section OuyangAngles

open Finset Real
open scoped Pointwise ComplexConjugate

namespace Ouyang

variable {p : ℕ}

/-- A single dilation and two translations place the columns and regular rows
in intervals whose integer spans sum to less than the modulus. -/
def JointLift (A B C : Finset (ZMod p)) : Prop :=
  ∃ r : ZMod p, r ≠ 0 ∧ ∃ u v : ZMod p, ∃ l L : ℕ, l + L < p ∧
    (∀ t ∈ B, (r*t+u).val ≤ L) ∧
    (∀ x ∈ A, (B.filter fun t => x+t ∈ C).card ≤ 1 → (r*x+v).val ≤ l)

noncomputable def dirichletBound (p k : ℕ) : ℝ :=
  sin ((k : ℝ) * π / p) / sin (π / p)

noncomputable def arcL (p n : ℕ) : ℝ := 1 + dirichletBound p (n-3)

namespace Arc

noncomputable def direction (z : ℂ) : ℂ := Complex.exp (z.arg * Complex.I)

lemma direction_norm (z : ℂ) : ‖direction z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma mul_direction (z : ℂ) : (‖z‖ : ℂ) * direction z = z :=
  Complex.norm_mul_exp_arg_mul_I z

lemma project_self (z : ℂ) : (conj (direction z) * z).re = ‖z‖ := by
  have h : conj (direction z) * z = (‖z‖ : ℂ) := by
    calc
      _ = conj (direction z) * ((‖z‖ : ℂ) * direction z) := by rw [mul_direction]
      _ = (‖z‖ : ℂ) := by
        rw [mul_left_comm, ← Complex.inv_eq_conj (direction_norm z), inv_mul_cancel₀, mul_one]
        exact norm_pos_iff.mp (by rw [direction_norm]; exact zero_lt_one)
  rw [h, Complex.ofReal_re]

lemma project_le (z t : ℂ) : (conj (direction z) * t).re ≤ ‖t‖ := by
  refine (Complex.re_le_norm _).trans_eq ?_
  rw [norm_mul, Complex.norm_conj, direction_norm, one_mul]

lemma project_scale (z t : ℂ) :
    (conj z * t).re = ‖z‖ * (conj (direction z) * t).re := by
  have h : conj z * t = (‖z‖ : ℂ) * (conj (direction z) * t) := by
    rw [← mul_assoc, ← Complex.conj_ofReal ‖z‖, ← map_mul, mul_direction]
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

variable [NeZero p]

noncomputable def score (z : ℂ) (x : ZMod p) : ℝ :=
  (conj (direction z) * ZMod.stdAddChar x).re

lemma char_norm (x : ZMod p) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

lemma score_le_one (z : ℂ) (x : ZMod p) : score z x ≤ 1 :=
  (project_le z (ZMod.stdAddChar x)).trans_eq (char_norm x)

lemma score_sum (z : ℂ) (E : Finset (ZMod p)) :
    ∑ x ∈ E, score z x = (conj (direction z) * (∑ x ∈ E, ZMod.stdAddChar x)).re := by
  rw [mul_sum, Complex.re_sum]
  rfl

lemma char_integer (j : ℤ) : ZMod.stdAddChar (j : ZMod p) =
    Complex.exp (((2 * π * (j : ℝ) / p : ℝ) : ℂ) * Complex.I) := by
  rw [ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

lemma score_integer (z : ℂ) (j : ℤ) :
    score z (j : ZMod p) = cos (2 * π * (j : ℝ) / p - z.arg) := by
  rw [score, direction, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      char_integer, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

lemma real_modulus_pos (p : ℕ) [NeZero p] : 0 < (p : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)

lemma angle_le_pi {k : ℕ} (hk : k ≤ p) : (k : ℝ) * π / p ≤ π := by
  apply (div_le_iff₀ (real_modulus_pos p)).mpr
  rw [mul_comm π]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) pi_pos.le

lemma chord {k : ℕ} (hk : k ≤ p) :
    ‖ZMod.stdAddChar (k : ZMod p) - 1‖ = 2 * sin ((k : ℝ) * π / p) := by
  have hn : 0 ≤ sin ((k : ℝ) * π / p) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (angle_le_pi hk)
  have hr : (ZMod.stdAddChar (k : ZMod p)).re = cos (2 * ((k : ℝ) * π / p)) := by
    rw [show (k : ZMod p) = ((k : ℤ) : ZMod p) by simp, char_integer, Complex.exp_ofReal_mul_I_re]
    push_cast
    congr 1
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (char_norm _), hr, cos_two_mul_eq_one_sub]
  ring

lemma geom (hp : 1 < p) {k : ℕ} (hk : k ≤ p) :
    ‖∑ i ∈ range k, ZMod.stdAddChar (i : ZMod p)‖ = dirichletBound p k := by
  have hpos : 0 < sin (π / (p : ℝ)) := by
    apply sin_pos_of_pos_of_lt_pi (div_pos pi_pos (real_modulus_pos p))
    apply (div_lt_iff₀ (real_modulus_pos p)).mpr
    exact lt_mul_of_one_lt_right pi_pos (by exact_mod_cast hp)
  have hpw (n : ℕ) : ZMod.stdAddChar (1 : ZMod p) ^ n = ZMod.stdAddChar (n : ZMod p) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  have h := congrArg (fun z : ℂ => ‖z‖) (geom_sum_mul (ZMod.stdAddChar (1 : ZMod p)) k)
  have h1 := chord (p := p) (k := 1) hp.le
  norm_num at h1
  simp only [norm_mul, hpw, h1, chord hk] at h
  rw [dirichletBound, eq_div_iff hpos.ne']
  linarith only [h]

lemma translate_geom (hp : 1 < p) {k : ℕ} (hk : k ≤ p) (u : ZMod p) :
    ‖∑ i ∈ range k, ZMod.stdAddChar ((i : ZMod p)-u)‖ = dirichletBound p k := by
  simp only [sub_eq_add_neg, AddChar.map_add_eq_mul, ← sum_mul]
  rw [norm_mul, char_norm, mul_one, geom hp hk]

end Arc
end Ouyang

namespace Ouyang.Arc

lemma cos_inside {h y : ℝ} (hπ : h ≤ π) (hl : -h ≤ y) (hr : y ≤ h) :
    cos h ≤ cos y := by
  rw [← cos_abs y]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hπ (abs_le.mpr ⟨hl,hr⟩)

lemma cos_outside {h y : ℝ} (hh : 0 ≤ h) (hl : h ≤ y) (hr : y ≤ 2*π-h) :
    cos y ≤ cos h := by
  rcases le_total y π with hy | hy
  · exact cos_le_cos_of_nonneg_of_le_pi hh hy hl
  · rw [← cos_two_pi_sub y]
    exact cos_le_cos_of_nonneg_of_le_pi hh (by linarith only [hy]) (by linarith only [hr])

lemma choose_start (δ θ h : ℝ) (hd : 0 < δ) :
    ∃ a : ℤ, -h ≤ δ * a - θ ∧ δ * a - θ < -h + δ := by
  let α := (θ-h)/δ
  have he : δ * α = θ-h := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hd.ne'
  refine ⟨⌈α⌉, ?_, ?_⟩
  · linarith only [he, mul_le_mul_of_nonneg_left (Int.le_ceil α) hd.le]
  · linarith only [he, mul_lt_mul_of_pos_left (Int.ceil_lt_add_one α) hd]

variable {p : ℕ} [NeZero p]

lemma score_lift (z : ℂ) (a : ℤ) (x : ZMod p) :
    score z x = cos ((2 * π / p) * a - z.arg +
      (2 * π / p) * ((x + -(a : ZMod p)).val : ℝ)) := by
  let i := (x + -(a : ZMod p)).val
  have h : ((a + i : ℤ) : ZMod p) = x := by
    dsimp [i]
    rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    abel
  calc
    _ = score z ((a + i : ℤ) : ZMod p) := congrArg (score z) h.symm
    _ = _ := by
      rw [score_integer]
      congr 1
      dsimp [i]
      push_cast
      ring

/-- The same cyclic block maximizes a projection and covers its strict superlevel set. -/
lemma separator (z : ℂ) {k : ℕ} (hk : k ≤ p) :
    ∃ u : ZMod p,
      (∀ x : ZMod p, (x+u).val < k → cos ((k : ℝ) * π / p) ≤ score z x) ∧
      (∀ x : ZMod p, k ≤ (x+u).val → score z x ≤ cos ((k : ℝ) * π / p)) := by
  let δ := 2 * π / (p : ℝ)
  let h := (k : ℝ) * π / p
  have hd : 0 < δ := div_pos (by positivity) (real_modulus_pos p)
  have hK : δ * (k : ℝ) = 2*h := by dsimp [δ,h]; ring
  have hP : δ * (p : ℝ) = 2*π := div_mul_cancel₀ _ (real_modulus_pos p).ne'
  obtain ⟨a,ha,hb⟩ := choose_start δ z.arg h hd
  refine ⟨-(a : ZMod p), ?_, ?_⟩
  · intro x hx
    rw [score_lift z a x]
    let n := (x + -(a : ZMod p)).val
    have hn0 : n + 1 ≤ k := Nat.succ_le_of_lt hx
    have hn : (n : ℝ) + 1 ≤ k := by exact_mod_cast hn0
    change cos h ≤ cos (δ * a - z.arg + δ * (n : ℝ))
    apply cos_inside (angle_le_pi hk)
    · exact ha.trans (le_add_of_nonneg_right (mul_nonneg hd.le (Nat.cast_nonneg _)))
    · linarith only [hb,hK,mul_le_mul_of_nonneg_left hn hd.le]
  · intro x hx
    rw [score_lift z a x]
    let n := (x + -(a : ZMod p)).val
    have hn0 : k ≤ n := hx
    have hn : (k : ℝ) ≤ n := by exact_mod_cast hn0
    have hn' : (n : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt (ZMod.val_lt _)
    change cos (δ * a - z.arg + δ * (n : ℝ)) ≤ cos h
    apply cos_outside (by unfold h; positivity)
    · linarith only [ha,hK,mul_le_mul_of_nonneg_left hn hd.le]
    · linarith only [hb,hP,mul_le_mul_of_nonneg_left hn' hd.le]

/-- The first failing cosine places the two strict thresholds in complementary blocks. -/
lemma cutoff {u : ℝ} (hl : -1 < u) (hr : u ≤ 1) (p : ℕ) [NeZero p] :
    ∃ k : ℕ, k < p ∧ cos (((k+1 : ℕ) : ℝ)*π/p) < u ∧
      u ≤ cos ((k : ℝ)*π/p) := by
  classical
  let P := fun i : ℕ => cos ((i : ℝ)*π/p) < u
  have h0 : ¬P 0 := by simpa [P] using hr
  have hp : P p := by
    dsimp [P]
    rw [mul_comm, mul_div_cancel_right₀ _ (real_modulus_pos p).ne', cos_pi]
    exact hl
  have hex : ∃ i, P i := ⟨p,hp⟩
  have h := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := fun e => h0 (e ▸ h)
  have he : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  refine ⟨Nat.find hex - 1, by have := Nat.find_min' hex hp; omega, ?_, ?_⟩
  · rw [he]
    exact h
  · exact le_of_not_gt (Nat.find_min hex (by omega))

lemma complementary_cos {k : ℕ} (hk : k ≤ p) :
    cos (((p-k : ℕ) : ℝ)*π/p) = -cos ((k : ℝ)*π/p) := by
  rw [Nat.cast_sub hk, sub_mul, sub_div, mul_comm (p : ℝ),
      mul_div_cancel_right₀ _ (real_modulus_pos p).ne', cos_pi_sub]

end Ouyang.Arc

namespace Ouyang

variable {p : ℕ}

namespace Arc

lemma sum_compare {α : Type*} (E F : Finset α) (f : α → ℝ) (c : ℝ) (hc : F.card = E.card)
    (hf : ∀ x ∈ F, c ≤ f x) (he : ∀ x ∈ E, x ∉ F → f x ≤ c) :
    ∑ x ∈ E, f x ≤ ∑ x ∈ F, f x := by
  classical
  have h1 : ∑ x ∈ E, (f x - c) ≤ ∑ x ∈ E ∪ F, (f x - c) := by
    refine sum_le_sum_of_subset_of_nonneg subset_union_left ?_
    intro x hx hx'
    exact sub_nonneg.mpr (hf x ((mem_union.mp hx).resolve_left hx'))
  have h2 : ∑ x ∈ F, (c - f x) ≤ ∑ x ∈ E ∪ F, (c - f x) := by
    refine sum_le_sum_of_subset_of_nonneg subset_union_right ?_
    intro x hx hx'
    exact sub_nonneg.mpr (he x ((mem_union.mp hx).resolve_right hx') hx')
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hc] at h1 h2
  linarith only [h1,h2]

def block (u : ZMod p) (k : ℕ) : Finset (ZMod p) :=
  (range k).image fun i : ℕ => (i : ZMod p) - u

lemma block_inj {k : ℕ} (hk : k ≤ p) (u : ZMod p) :
    Set.InjOn (fun i : ℕ => (i : ZMod p)-u) (range k : Finset ℕ) := by
  intro i hi j hj h
  have he : (i : ZMod p) = j := by simpa using congrArg (fun z => z+u) h
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hk),
    ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hk)] at hv

lemma block_card {k : ℕ} (hk : k ≤ p) (u : ZMod p) : (block u k).card = k := by
  rw [block, card_image_of_injOn (block_inj hk u), card_range]

variable [NeZero p]

lemma block_mem {k : ℕ} (hk : k ≤ p) (u x : ZMod p) :
    x ∈ block u k ↔ (x+u).val < k := by
  rw [block, mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [sub_add_cancel, ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hk)]
    exact mem_range.mp hi
  · exact fun hx => ⟨(x+u).val, mem_range.mpr hx, by rw [ZMod.natCast_zmod_val, add_sub_cancel_right]⟩

lemma extremal (hp : 1 < p) (E : Finset (ZMod p)) :
    ‖∑ x ∈ E, ZMod.stdAddChar x‖ ≤ dirichletBound p E.card := by
  have hk : E.card ≤ p := by simpa only [ZMod.card] using card_le_univ E
  let z := ∑ x ∈ E, ZMod.stdAddChar x
  obtain ⟨u,hi,ho⟩ := separator z hk
  have h := sum_compare E (block u E.card) (score z) (cos ((E.card : ℝ) * π / p)) (block_card hk u)
      (fun x hx => hi x ((block_mem hk u x).mp hx))
      (fun x _ hx => ho x (le_of_not_gt ((block_mem hk u x).not.mp hx)))
  rw [score_sum, score_sum] at h
  calc
    ‖z‖ = (conj (direction z) * z).re := (project_self z).symm
    _ ≤ _ := h
    _ ≤ ‖∑ x ∈ block u E.card, ZMod.stdAddChar x‖ := project_le _ _
    _ = dirichletBound p E.card := by
      rw [block, sum_image (block_inj hk u), translate_geom hp hk]

lemma regular_of_no_lift {A B C : Finset (ZMod p)} (hn : ¬ JointLift A B C)
    {r : ZMod p} (hr : r ≠ 0) :
    ∃ x ∈ A, (B.filter fun t => x+t ∈ C).card ≤ 1 := by
  by_contra he
  apply hn
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  refine ⟨r,hr,0,0,0,p-1,by omega,?_,?_⟩
  · intro t _
    have := ZMod.val_lt (r*t+0)
    omega
  · exact fun x hx hreg => (he ⟨x,hx,hreg⟩).elim

/-- In any two directions, some regular row and column have projections summing
to at most zero. Otherwise complementary strict cosine thresholds give a lift. -/
lemma projection_pair {A B C : Finset (ZMod p)} (hn : ¬ JointLift A B C) (hb : B.Nonempty)
    {r : ZMod p} (hr : r ≠ 0) (z y : ℂ) :
    ∃ t ∈ B, ∃ x ∈ A, (B.filter fun s => x+s ∈ C).card ≤ 1 ∧
      score z (r*t) + score y (r*x) ≤ 0 := by
  by_contra he
  obtain ⟨t,ht,hmin⟩ := exists_min_image B (fun t => score z (r*t)) hb
  have hpos (x : ZMod p) (hx : x ∈ A) (hx' : (B.filter fun s => x+s ∈ C).card ≤ 1) :
      0 < score z (r*t) + score y (r*x) :=
    lt_of_not_ge fun h => he ⟨t,ht,x,hx,hx',h⟩
  obtain ⟨x,hx,hx'⟩ := regular_of_no_lift hn hr
  have hlo : -1 < score z (r*t) :=
    by linarith only [hpos x hx hx', score_le_one y (r*x)]
  obtain ⟨k,hk,hkB,hkA⟩ := cutoff hlo (score_le_one _ _) p
  obtain ⟨u,_,hu⟩ := separator z (Nat.succ_le_of_lt hk)
  obtain ⟨v,_,hv⟩ := separator y (Nat.sub_le p k)
  refine hn ⟨r,hr,u,v,p-k-1,k,by omega,?_,?_⟩
  · intro b hb'
    by_contra hh
    have h := hu (r*b) (by omega)
    exact (not_lt_of_ge ((hmin b hb').trans h)) hkB
  · intro a ha ha'
    by_contra hh
    have h := hv (r*a) (by omega)
    rw [complementary_cos hk.le] at h
    linarith only [hpos a ha ha',hkA,h]

end Arc

theorem hat_bound [Fact p.Prime] (A : Finset (ZMod p)) {r : ZMod p} (hr : r ≠ 0) :
    ‖hat A r‖ ≤ dirichletBound p A.card := by
  have hinj : Function.Injective (fun x : ZMod p => r*x) := fun _ _ h => mul_left_cancel₀ hr h
  have h := Arc.extremal (Fact.out : p.Prime).one_lt (A.image (fun x => r*x))
  rw [card_image_of_injective _ hinj, sum_image hinj.injOn] at h
  exact h

end Ouyang

namespace Ouyang

variable {p : ℕ}

namespace Arc

lemma fill_difference [NeZero p] {S E : Finset (ZMod p)} {n : ℕ}
    (hn : 4 ≤ n) (hnp : n ≤ p) (hs : S.card + 4 = E.card+n) (hd : (E \ S).card ≤ 1) :
    ∃ Q : Finset (ZMod p), S \ E ⊆ Q ∧ Q.card = n-3 ∧
      (Q \ (S \ E)).card + (E \ S).card = 1 := by
  have h1 := card_sdiff_add_card S E
  have h2 := card_sdiff_add_card E S
  rw [union_comm E S] at h2
  have h3 : n-3 ≤ (univ : Finset (ZMod p)).card := by
    rw [card_univ, ZMod.card]
    omega
  obtain ⟨Q,hq,_,he⟩ := exists_subsuperset_card_eq (subset_univ (S \ E)) (by omega) h3
  exact ⟨Q,hq,he,by have := card_sdiff_add_card_eq_card hq; omega⟩

lemma hat_card [NeZero p] (S : Finset (ZMod p)) (r : ZMod p) : ‖hat S r‖ ≤ (S.card : ℝ) := by
  rw [hat]
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [char_norm, sum_const, nsmul_eq_mul, mul_one]

lemma discrepancy [Fact p.Prime] {S E : Finset (ZMod p)} {n : ℕ}
    (hn : 4 ≤ n) (hnp : n ≤ p) (hs : S.card + 4 = E.card+n) (hd : (E \ S).card ≤ 1)
    {r : ZMod p} (hr : r ≠ 0) : ‖hat S r - hat E r‖ ≤ arcL p n := by
  obtain ⟨Q,hq,he,hc⟩ := fill_difference hn hnp hs hd
  have hsum : hat (Q \ (S \ E)) r + hat (S \ E) r = hat Q r := sum_sdiff hq
  have hsub : hat S r - hat E r = hat (S \ E) r - hat (E \ S) r := by
    unfold hat
    rw [sum_sdiff_sub_sum_sdiff]
  have heq : hat S r - hat E r = hat Q r - (hat (Q \ (S \ E)) r + hat (E \ S) r) := by
    rw [hsub, ← hsum]
    abel
  have hlast : ((Q \ (S \ E)).card : ℝ) + (E \ S).card = 1 := by exact_mod_cast hc
  rw [heq]
  calc
    _ ≤ ‖hat Q r‖ + ‖hat (Q \ (S \ E)) r + hat (E \ S) r‖ := norm_sub_le _ _
    _ ≤ dirichletBound p Q.card + (((Q \ (S \ E)).card : ℝ) + (E \ S).card) :=
      add_le_add (hat_bound Q hr) ((norm_add_le _ _).trans (add_le_add (hat_card _ r) (hat_card _ r)))
    _ = _ := by rw [hlast, he, add_comm, arcL]

lemma hat_complement [NeZero p] (C : Finset (ZMod p)) {r : ZMod p} (hr : r ≠ 0) :
    hat (univ \ C) r = -hat C r := by
  rw [Spectrum.hat_eq, sum_sdiff_eq_sub (subset_univ _), Spectrum.orth', if_neg hr, zero_sub]
  rfl

lemma hat_translate [NeZero p] (A : Finset (ZMod p)) (r t : ZMod p) :
    hat (A.image (fun x => x+t)) r = ZMod.stdAddChar (r*t) * hat A r := by
  have hi : Function.Injective (fun x : ZMod p => x+t) := fun _ _ h => add_right_cancel h
  rw [hat, sum_image hi.injOn, hat, mul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_add, AddChar.map_add_eq_mul, mul_comm]

lemma translate_out [NeZero p] (A C : Finset (ZMod p)) (t : ZMod p) :
    (A.image (fun x => x+t) \ (univ \ C)).card = (A.filter fun x => x+t ∈ C).card := by
  have hi : Function.Injective (fun x : ZMod p => x+t) := fun _ _ h => add_right_cancel h
  have he : A.image (fun x => x+t) \ (univ \ C) =
      (A.filter fun x => x+t ∈ C).image (fun x => x+t) := by
    ext z
    simp only [mem_sdiff, mem_univ, true_and, not_not, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,hz⟩
      exact ⟨x,⟨hx,hz⟩,rfl⟩
    · rintro ⟨x,⟨hx,hz⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,hz⟩
  rw [he, card_image_of_injective _ hi]

lemma translate_discrepancy [Fact p.Prime] {A C : Finset (ZMod p)} {t r : ZMod p} {n : ℕ}
    (hn : 4 ≤ n) (hnp : n ≤ p) (hsize : A.card + n + C.card = p+4)
    (hcross : (A.filter fun x => x+t ∈ C).card ≤ 1) (hr : r ≠ 0) :
    ‖-hat C r - ZMod.stdAddChar (r*t) * hat A r‖ ≤ arcL p n := by
  rw [← hat_complement C hr, ← hat_translate]
  apply discrepancy hn hnp _ _ hr
  · have hi : Function.Injective (fun x : ZMod p => x+t) := fun _ _ h => add_right_cancel h
    rw [card_image_of_injective _ hi]
    have h := card_sdiff_add_card_eq_card (subset_univ C)
    rw [card_univ, ZMod.card] at h
    omega
  · rwa [translate_out]

end Arc
end Ouyang

namespace Ouyang

variable {p : ℕ} {A B C : Finset (ZMod p)}

namespace Arc

lemma lower_projection [NeZero p] {S X : ℂ} {x : ZMod p} {L : ℝ}
    (h : ‖S - ZMod.stdAddChar x * X‖ ≤ L) :
    ‖S‖^2 + ‖X‖^2 - L^2 ≤ 2*‖S‖*‖X‖ * score (S * conj X) x := by
  have he : conj (S * conj X) * ZMod.stdAddChar x = conj (S * conj (ZMod.stdAddChar x * X)) := by
    simp only [map_mul, starRingEnd_self_apply]
    ring
  have hp := project_scale (S * conj X) (ZMod.stdAddChar x)
  rw [he, Complex.conj_re, norm_mul, Complex.norm_conj] at hp
  have hs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, norm_mul, char_norm, one_mul, hp] at hs
  unfold score
  linarith only [hs]

lemma combine {X Y Z a b l u : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hu : Z^2 + X^2 - b^2 ≤ 2*Z*X*u) (hl : Z^2 + Y^2 - a^2 ≤ 2*Z*Y*l) (h : u+l ≤ 0) :
    (Z^2 + X*Y)*(X+Y) ≤ a^2*X+b^2*Y := by
  linarith only [mul_le_mul_of_nonneg_right hu hY, mul_le_mul_of_nonneg_right hl hX,
    mul_le_mul_of_nonneg_left h (show 0 ≤ 2*Z*X*Y by positivity)]

end Arc

/-- A sharp Fourier constraint from the obstruction to a joint lift.
The proof also works when a Fourier amplitude vanishes. -/
theorem fourier_arc [Fact p.Prime] (ha : 4 ≤ A.card) (hb : 4 ≤ B.card)
    (hsize : A.card + B.card + C.card = p + 4) (hcap : Capped A B C) (hn : ¬ JointLift A B C)
    {r : ZMod p} (hr : r ≠ 0) :
    (‖hat C r‖^2 + ‖hat A r‖ * ‖hat B r‖) * (‖hat A r‖ + ‖hat B r‖) ≤
      arcL p A.card ^ 2 * ‖hat A r‖ + arcL p B.card ^ 2 * ‖hat B r‖ := by
  have hap : A.card ≤ p := by simpa only [ZMod.card] using card_le_univ A
  have hbp : B.card ≤ p := by simpa only [ZMod.card] using card_le_univ B
  obtain ⟨t,ht,x,_hx,hreg,hpair⟩ := Arc.projection_pair hn (card_pos.mp (by omega)) hr
    (-hat C r * conj (hat A r)) (-hat C r * conj (hat B r))
  have hcol := Arc.lower_projection
    (Arc.translate_discrepancy hb hbp hsize (hcap t ht) hr)
  have hrow := Arc.lower_projection
    (Arc.translate_discrepancy (A := B) (C := C) (t := x) ha hap
      (by omega) (by simpa only [add_comm x] using hreg) hr)
  rw [norm_neg] at hcol hrow
  exact Arc.combine (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hcol hrow hpair

end Ouyang

end OuyangAngles

section OuyangTaylor

open Real

namespace Ouyang

/-- Squared rational upper bound for the normalized amplitude. -/
noncomputable def ampTaylor (p b n : ℝ) : ℝ :=
  ((1 + (n-3)*(1 - 1.644*((n-3)/p)^2 + 0.813*((n-3)/p)^4)/(1 - 1.645/p^2))/b)^2

namespace Amp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Green93.green_93.variants.bskk_large.R2.H1.lean#L285-L305 (via LTS Wiki)
private lemma cos_le_one_sub_sq_add_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := by
    intro t
    have hp2 := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have hp4 := (hasDerivAt_pow 4 t).div_const (24 : ℝ)
    exact ((((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4).sub (Real.hasDerivAt_cos t)).congr_deriv
      (by simp; ring)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (fun t => (hderiv t).differentiableAt)
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [Real.sin_ge_sub_cube ht0]
  have h0x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at h0x
  norm_num at h0x
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Green93.green_93.variants.bskk_large.R2.H1.lean#L307-L328 (via LTS Wiki)
private lemma sin_le_sub_cube_add_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t
    have hp3 := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
    have hp5 := (hasDerivAt_pow 5 t).div_const (120 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120) (1 - t ^ 2 / 2 + t ^ 4 / 24) t :=
      (((hasDerivAt_id t).sub hp3).add hp5).congr_deriv (by simp; ring)
    exact h1.sub (Real.hasDerivAt_sin t)
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Differentiable.differentiableOn (fun t => (hderiv t).differentiableAt)
    · intro t ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      linarith [cos_le_one_sub_sq_add_quartic ht0]
  have h0x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at h0x
  norm_num at h0x
  linarith

noncomputable def poly (x : ℝ) : ℝ := 1 - 1.644*x^2 + 0.813*x^4

lemma poly_pos (x : ℝ) : 0 < poly x := by
  unfold poly
  nlinarith only [sq_nonneg (x^2-1.0275), sq_nonneg (x^2)]

lemma den_pos {p : ℝ} (hp : 2 ≤ p) : 0 < 1 - 1.645/p^2 := by
  have hp' : 0 < p := by linarith
  apply sub_pos.mpr
  apply (div_lt_iff₀ (by positivity : 0 < p^2)).mpr
  nlinarith

lemma pi_numerics : 1.644 ≤ π^2/6 ∧ π^2/6 ≤ 1.645 ∧ π^4/120 ≤ 0.813 := by
  refine ⟨?_, ?_, ?_⟩
  · linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.1415) pi_gt_d4.le 2]
  · linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2]
  · linarith only [pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 4]

lemma sin_upper {x : ℝ} (hx : 0 ≤ x) : sin (π*x) ≤ π*x*poly x := by
  refine (sin_le_sub_cube_add_quintic (by positivity)).trans ?_
  unfold poly
  linarith only [mul_le_mul_of_nonneg_right pi_numerics.1 (by positivity : 0 ≤ π*x^3),
    mul_le_mul_of_nonneg_right pi_numerics.2.2 (by positivity : 0 ≤ π*x^5)]

lemma sin_lower {p : ℝ} (hp : 0 < p) : π/p*(1-1.645/p^2) ≤ sin (π/p) := by
  refine le_trans ?_ (sin_ge_sub_cube (by positivity))
  field_simp
  linarith only [pi_numerics.2.1]

lemma sin_quot {p k : ℝ} (hp : 2 ≤ p) (hk : 0 ≤ k) :
    sin (k*π/p)/sin (π/p) ≤ k*poly (k/p)/(1-1.645/p^2) := by
  have hp' : 0 < p := by linarith
  have hD := den_pos hp
  have hs := sin_lower hp'
  have hsp : 0 < sin (π/p) := lt_of_lt_of_le (by positivity) hs
  apply (div_le_div_iff₀ hsp hD).mpr
  rw [show k*π/p = π*(k/p) by ring]
  calc
    _ ≤ π*(k/p)*poly (k/p)*(1-1.645/p^2) :=
      mul_le_mul_of_nonneg_right (sin_upper (by positivity)) hD.le
    _ = k*poly (k/p)*(π/p*(1-1.645/p^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg hk (poly_pos _).le)

lemma poly_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2/5) :
    x*poly x ≤ y*poly y := by
  have h0 := hx.trans hxy
  have hx2 := pow_le_pow_left₀ hx (hxy.trans hy) 2
  have hy2 := pow_le_pow_left₀ h0 hy 2
  have hxy2 := mul_le_mul_of_nonneg_right hxy h0
  have hq : 0 ≤ 1 - 1.644*(y^2 + x*y + x^2) := by linarith only [hx2, hy2, hxy2]
  unfold poly
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) hq, pow_le_pow_left₀ hx hxy 5]

end Amp

lemma ampTaylor_pos {p b n : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (hn : 3 ≤ n) :
    0 < ampTaylor p b n := by
  change 0 < ((1+(n-3)*Amp.poly ((n-3)/p)/(1-1.645/p^2))/b)^2
  have hD := Amp.den_pos hp
  have hP := Amp.poly_pos ((n-3)/p)
  have hk := sub_nonneg.mpr hn
  positivity

lemma ampTaylor_mono {p b a : ℝ} (hp : 2 ≤ p) (hb : 4 ≤ b) (hba : b ≤ a)
    (ha : 5*(a-3) ≤ 2*p) : ampTaylor p b b ≤ ampTaylor p b a := by
  have hp' : 0 < p := by linarith
  have hb' : 0 < b := by linarith
  have hkb : 0 ≤ b-3 := by linarith
  have hD := Amp.den_pos hp
  have hP := Amp.poly_pos ((b-3)/p)
  have h₁ : (b-3)/p ≤ (a-3)/p := div_le_div_of_nonneg_right (by linarith) hp'.le
  have h₂ : (a-3)/p ≤ 2/5 := (div_le_iff₀ hp').mpr (by linarith)
  have hm := Amp.poly_mono (by positivity) h₁ h₂
  change ((1+(b-3)*Amp.poly ((b-3)/p)/(1-1.645/p^2))/b)^2 ≤
    ((1+(a-3)*Amp.poly ((a-3)/p)/(1-1.645/p^2))/b)^2
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ hb'.le
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ hD.le
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hm
  exact (div_le_div_iff_of_pos_right hp').mp hm

lemma arcL_sq_le_ampTaylor {p n : ℕ} [Fact p.Prime] {b : ℝ} (hb : 0 < b)
    (hn : 4 ≤ n) (hnp : n ≤ p) : arcL p n ^ 2 ≤ b^2 * ampTaylor p b n := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp' : 0 < (p : ℝ) := by linarith
  have hD := Amp.den_pos hp
  have hs : 0 < sin (π / p) := lt_of_lt_of_le (by positivity) (Amp.sin_lower hp')
  have hk : n-3 ≤ p := by omega
  have hn' : 0 ≤ sin (((n-3:ℕ):ℝ)*π/p) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (Arc.angle_le_pi hk)
  have h0 : 0 ≤ arcL p n := by
    unfold arcL dirichletBound
    positivity
  have hu := Amp.sin_quot hp (Nat.cast_nonneg (α := ℝ) (n-3))
  change dirichletBound p (n-3) ≤ ((n-3:ℕ):ℝ)*Amp.poly (((n-3:ℕ):ℝ)/p)/(1-1.645/(p:ℝ)^2) at hu
  rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at hu
  unfold ampTaylor
  rw [← mul_pow, mul_div_cancel₀ _ hb.ne']
  exact pow_le_pow_left₀ h0 (add_le_add_right hu 1) 2

end Ouyang

end OuyangTaylor

namespace Ouyang

noncomputable def ampD0 (U A B : ℝ) : ℝ := (A + U*B)/(1+U)

noncomputable def ampD1 (U A B : ℝ) : ℝ := 2*U*(A-B)/(1+U)^2

noncomputable def ampQ0 (U w t J0 : ℝ) : ℝ :=
  (2*U)^2 + 2*(2*U)*w - w^2*t^2 + 2*(2*U)*J0

noncomputable def ampQ2 (U w J2 : ℝ) : ℝ := 4*(2*U)*(2*U + w + 2*J2)

noncomputable def ampFactor (U w A B t J0 J2 : ℝ) : ℝ :=
  ampD0 U A B / ampQ0 U w t J0 + (ampD1 U A B)^2/(4*ampD0 U A B*ampQ2 U w J2)

/-- Arithmetic conditions for the one-orientation Fourier estimate.
The bounds A and B apply after dividing each amplitude by b and squaring. -/
structure AmpCert (p a b c H U w κ A B t J0 J2 : ℝ) : Prop where
  hU : 0 < U
  hU1 : U ≤ 1
  hw : 0 < w
  hw1 : w ≤ 1
  hκ : 0 < κ
  hB : 0 < B
  hBA : B ≤ A
  hA0 : ampTaylor p b a ≤ A
  hB0 : ampTaylor p b b ≤ B
  ht : 0 < t
  hJ0 : 0 < J0
  hJ2 : 0 < J2
  hJ0sq : J0^2 ≤ 2*w*(2*U) + w^2*(1+2*t)
  hJ2sq : J2^2 ≤ 2*U*w
  hQ0 : 0 < ampQ0 U w t J0
  hF : (H/(a*c))^2 * ampFactor U w A B t J0 J2 ≤ κ^2

end Ouyang

namespace Ouyang.Amp

/-- A tangent to the square at s, followed by a completed square in t. -/
lemma base {h w t s J : ℝ} (ht : 0 < t) (hJ : J^2 ≤ 2*w*h + w^2*(1+2*s)) :
    h^2 + 2*h*w - w^2*s^2 + 2*h*J ≤ (h+w*t)^2*(1+1/t) := by
  have hR := sub_nonneg.mpr hJ
  apply sub_nonneg.mp
  rw [show (h+w*t)^2*(1+1/t) - (h^2 + 2*h*w - w^2*s^2 + 2*h*J) =
    ((h-J*t)^2 + w^2*t*(t-s)^2 + (2*w*h + w^2*(1+2*s) - J^2)*t^2)/t by
    field_simp
    ring]
  positivity

lemma cross {h w t J : ℝ} (hw : 0 < w) (ht : 0 < t) (hJ : J^2 ≤ h*w) :
    h+w+2*J ≤ (h+w*t)*(1+1/t) := by
  have hR := sub_nonneg.mpr hJ
  apply sub_nonneg.mp
  rw [show (h+w*t)*(1+1/t) - (h+w+2*J) = ((w*t-J)^2 + (h*w-J^2))/(w*t) by
    field_simp
    ring]
  positivity

/-- Quantified AM-GM after centering the ratio U r at one. -/
lemma hgap {U r : ℝ} (hU : 0 < U) (hr : 0 < r) :
    2*U*(1+2*((U*r-1)/(U*r+1))^2) ≤ U^2*r + 1/r := by
  apply sub_nonneg.mp
  rw [show U^2*r + 1/r - 2*U*(1+2*((U*r-1)/(U*r+1))^2) =
    (U*r-1)^4/(r*(U*r+1)^2) by
    field_simp
    ring]
  positivity

lemma tangent {U r A B : ℝ} (hU : 0 < U) (hU1 : U ≤ 1) (hr : 0 < r) (hBA : B ≤ A) :
    (r*A+B)/(r+1) ≤ ampD0 U A B + ampD1 U A B * ((U*r-1)/(U*r+1)) := by
  have hu := sub_nonneg.mpr hU1
  have hab := sub_nonneg.mpr hBA
  apply sub_nonneg.mp
  rw [show ampD0 U A B + ampD1 U A B * ((U*r-1)/(U*r+1)) - (r*A+B)/(r+1) =
    (A-B)*(1-U)*(U*r-1)^2/((1+U)^2*(U*r+1)*(r+1)) by
    unfold ampD0 ampD1
    field_simp
    ring]
  positivity

lemma quadratic {D E Q R x : ℝ} (hD : 0 < D) (hQ : 0 < Q) (hR : 0 < R) :
    D + E*x ≤ (D/Q + E^2/(4*D*R))*(Q + R*x^2) := by
  apply sub_nonneg.mp
  rw [show (D/Q + E^2/(4*D*R))*(Q + R*x^2) - (D+E*x) =
    (2*D*R*x-E*Q)^2/(4*D*R*Q) + E^2*x^2/(4*D) by
    field_simp
    ring]
  positivity

lemma denominator {h a w t e Q J : ℝ} (hh : 0 < h) (hw : 0 < w) (ht : 0 < t)
    (ha : h*(1+2*e^2) ≤ a) (hQ : Q ≤ (h+w*t)^2*(1+1/t)) (hJ : J ≤ (h+w*t)*(1+1/t)) :
    Q + 4*h*J*e^2 ≤ (a+w*t)^2*(1+1/t) := by
  have h1 := pow_le_pow_left₀ (by positivity) (add_le_add_left ha (w*t)) 2
  have h2 : (h+w*t)^2 + 4*h*(h+w*t)*e^2 ≤ (a+w*t)^2 := by
    linarith only [h1, sq_nonneg (2*h*e^2)]
  linarith only [hQ, mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 1+1/t),
    mul_le_mul_of_nonneg_left hJ (by positivity : 0 ≤ 4*h*e^2)]

/-- The rational certificate bounds the ratio at every positive pair r, s. -/
lemma majorant {U w A B t J0 J2 r s : ℝ} (hU : 0 < U) (hU1 : U ≤ 1)
    (hw : 0 < w) (hB : 0 < B) (hBA : B ≤ A) (hJ2 : 0 < J2)
    (hJ0sq : J0^2 ≤ 2*w*(2*U) + w^2*(1+2*t)) (hJ2sq : J2^2 ≤ 2*U*w)
    (hQ0 : 0 < ampQ0 U w t J0) (hr : 0 < r) (hs : 0 < s) :
    (r*A+B)/(r+1) ≤ ampFactor U w A B t J0 J2 * ((U^2*r+1/r+w*s)^2*(1+1/s)) := by
  have hA := hB.trans_le hBA
  have hD : 0 < ampD0 U A B := by unfold ampD0; positivity
  have hQ : 0 < ampQ2 U w J2 := by unfold ampQ2; positivity
  have hF : 0 ≤ ampFactor U w A B t J0 J2 := by unfold ampFactor; positivity
  refine (tangent hU hU1 hr hBA).trans ((quadratic hD hQ0 hQ).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (denominator (by positivity) hw hs (hgap hU hr) (base hs hJ0sq) (cross hw hs hJ2sq)) hF

end Ouyang.Amp

namespace Ouyang.Amp

lemma normalize {X Y Z A B b : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (h : (Z^2+X*Y)*(X+Y) ≤ b^2*A*X + b^2*B*Y) :
    Z^2+X*Y ≤ b^2*((X/Y*A+B)/(X/Y+1)) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < X+Y)
  refine h.trans (le_of_eq ?_)
  rw [show (X/Y*A+B)/(X/Y+1) = (X*A+Y*B)/(X+Y) by field_simp]
  field_simp

lemma ratio_identity {U w X Y Z : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZ : 0 < Z) :
    (U^2*(X/Y)+1/(X/Y)+w*(Z^2/(X*Y)))^2*(1+1/(Z^2/(X*Y)))*(X*Y*Z)^2 =
    (U^2*X^2+Y^2+w*Z^2)^2*(Z^2+X*Y) := by
  field_simp

lemma cancel {b X Y Z F W Q : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (h : Z^2+X*Y ≤ b^2*(F*Q)) (hQ : Q*(X*Y*Z)^2 = W^2*(Z^2+X*Y)) :
    (X*Y*Z)^2 ≤ b^2*F*W^2 := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Z^2+X*Y)
  calc
    _ = (Z^2+X*Y)*(X*Y*Z)^2 := mul_comm _ _
    _ ≤ b^2*(F*Q)*(X*Y*Z)^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = b^2*F*(Q*(X*Y*Z)^2) := by ring
    _ = _ := by rw [hQ]; ring

lemma rescale {H X Y Z a b c W F κ : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hW : 0 ≤ W) (hκ : 0 < κ) (hF : (H/(a*c))^2 * F ≤ κ^2)
    (h : (X*Y*Z)^2 ≤ b^2*F*W^2) : H*X*Y*Z ≤ κ*a*b*c*W := by
  rw [div_pow, div_mul_eq_mul_div] at hF
  have h1 := (div_le_iff₀ (by positivity : 0 < (a*c)^2)).mp hF
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg H),
    mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ b^2*W^2)]

/-- The normalized arc inequality and rational constraints imply the
weighted power inequality, including zero values of any amplitude. -/
theorem scalar {p a b c H U w κ A B t J0 J2 X Y Z : ℝ}
    (hcert : AmpCert p a b c H U w κ A B t J0 J2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (harc : (Z^2+X*Y)*(X+Y) ≤ b^2*A*X + b^2*B*Y) :
    H*X*Y*Z ≤ κ*a*b*c*(U^2*X^2 + Y^2 + w*Z^2) := by
  have hw := hcert.hw
  have hκ := hcert.hκ
  have hR : 0 ≤ κ*a*b*c*(U^2*X^2 + Y^2 + w*Z^2) := by positivity
  obtain hX|hX := hX.eq_or_lt
  · exact le_trans (by rw [← hX]; simp) hR
  obtain hY|hY := hY.eq_or_lt
  · exact le_trans (by rw [← hY]; simp) hR
  obtain hZ|hZ := hZ.eq_or_lt
  · exact le_trans (by rw [← hZ]; simp) hR
  have hm := majorant hcert.hU hcert.hU1 hw hcert.hB hcert.hBA hcert.hJ2
    hcert.hJ0sq hcert.hJ2sq hcert.hQ0 (div_pos hX hY) (by positivity : 0 < Z^2/(X*Y))
  have h1 := (normalize hX hY harc).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg b))
  exact rescale ha hb hc (by positivity) hκ hcert.hF
    (cancel hX hY h1 (ratio_identity hX hY hZ))

end Ouyang.Amp

section OuyangAmplitude

open Finset

namespace Ouyang

variable {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} {U w κ A0 B0 t J0 J2 : ℝ}

/-- The one-orientation Fourier bound using ordered majorants A0 and B0
for the squared arc bounds normalized by the cardinality of B. -/
theorem powerBound_of_arc (h : SmallTriple A B C) (hn : ¬ JointLift A B C)
    (hcert : AmpCert p A.card B.card C.card (weightedH A B C (U^2) 1 w)
      U w κ A0 B0 t J0 J2) : PowerBound A B C (U^2) 1 w κ := by
  have hb := h.hb
  have ha := hb.trans h.hba
  have hc := ha.trans h.hac
  have ha' : 0 < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hb' : 0 < (B.card : ℝ) := by exact_mod_cast (show 0 < B.card by omega)
  have hc' : 0 < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
  have hap : A.card ≤ p := by simpa only [ZMod.card] using card_le_univ A
  have hbp : B.card ≤ p := h.hba.trans hap
  have hA := (arcL_sq_le_ampTaylor hb' ha hap).trans
    (mul_le_mul_of_nonneg_left hcert.hA0 (sq_nonneg _))
  have hB := (arcL_sq_le_ampTaylor hb' hb hbp).trans
    (mul_le_mul_of_nonneg_left hcert.hB0 (sq_nonneg _))
  intro r hr
  have hineq := fourier_arc ha hb h.hsum h.hcap hn hr
  rw [weightedPower, one_mul]
  exact Amp.scalar hcert ha' hb' hc' (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (hineq.trans (add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))))

/-- Direct specialization to the Taylor bounds. The cardinal restrictions in
SmallTriple guarantee positivity and the correct order of the majorants. -/
theorem powerBound_of_taylor (h : SmallTriple A B C) (hn : ¬ JointLift A B C)
    (hU : 0 < U) (hU1 : U ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1) (hκ : 0 < κ)
    (ht : 0 < t) (hJ0 : 0 < J0) (hJ2 : 0 < J2)
    (hJ0sq : J0^2 ≤ 2*w*(2*U) + w^2*(1+2*t)) (hJ2sq : J2^2 ≤ 2*U*w)
    (hQ0 : 0 < ampQ0 U w t J0)
    (hF : (weightedH A B C (U^2) 1 w / ((A.card:ℝ)*C.card))^2 *
      ampFactor U w (ampTaylor p B.card A.card) (ampTaylor p B.card B.card) t J0 J2 ≤ κ^2) :
    PowerBound A B C (U^2) 1 w κ := by
  have hp : 2 ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hb : 4 ≤ (B.card : ℝ) := by exact_mod_cast h.hb
  have hba : (B.card : ℝ) ≤ A.card := by exact_mod_cast h.hba
  have hlim : 5*A.card ≤ 2*p+15 := by
    have hs := h.hsum
    have ha := h.ha
    have hc := h.hac
    have hb' := h.hb
    omega
  have ha : 5*((A.card : ℝ)-3) ≤ 2*p := by
    linarith only [show 5*(A.card : ℝ) ≤ 2*p+15 by exact_mod_cast hlim]
  exact powerBound_of_arc h hn
    ⟨hU, hU1, hw, hw1, hκ, ampTaylor_pos hp (by linarith) (by linarith),
      ampTaylor_mono hp hb hba ha, le_rfl, le_rfl, ht, hJ0, hJ2, hJ0sq, hJ2sq, hQ0, hF⟩

end Ouyang

end OuyangAmplitude

section ObstructionSupport

open Finset
open scoped Pointwise

namespace Ouyang.Obstruction

/-- The numerical constraints on an assumed lift, after reducing modulo its longer span. -/
structure Geometry (a b c h r J H : ℕ) : Prop where
  hb : 4 ≤ b
  hba : b ≤ a
  hac : a ≤ c
  hc : b+4 ≤ c
  hh : 2*h ≤ b
  hr : r < h
  hH : 2 ≤ H
  hJ : J+h+r+3 ≤ b
  hB : H+h+r+3 ≤ b
  halt : (b+H+h ≤ a+J ∧ J+r ≤ h ∧ H+r+1 ≤ h+J) ∨ (H+r ≤ h ∧ J+r+1 ≤ h+H)

variable {a b c h r J H e vA vC WA WC : ℕ}

lemma Geometry.large_A (g : Geometry a b c h r J H)
    (hWA : min (b-1-r) (c+h-3-J-2*H-r) ≤ WA) : b < (H+1)*WA := by
  rcases g with ⟨hb, hba, hac, hc, hh, hr, hH, hJ, hB, halt⟩
  rcases min_le_iff.mp hWA with h₁ | h₂
  · exact lt_of_lt_of_le (show b < 3*WA by omega) (Nat.mul_le_mul_right WA (by omega))
  rw [add_mul, one_mul]
  rcases halt with ⟨hl, hj, hk⟩ | ⟨hl, hj⟩
  · have hw : 3 ≤ WA := by omega
    have hwH := Nat.mul_le_mul_left H hw
    rw [Nat.mul_comm H 3] at hwH
    omega
  · have hw : 4 ≤ WA := by omega
    have hwH := Nat.mul_le_mul_left H hw
    rw [Nat.mul_comm H 4] at hwH
    omega

lemma Geometry.large_C (g : Geometry a b c h r J H) (he : e ≤ h)
    (hWC : min (b-1-J) (a-e-H) ≤ WC) (hsmall : 3*e+6 < 2*b) : b < (H+1)*WC := by
  rcases g with ⟨hb, hba, hac, hc, hh, hr, hH, hJ, hB, halt⟩
  rcases min_le_iff.mp hWC with h₁ | h₂
  · exact lt_of_lt_of_le (show b < 3*WC by omega) (Nat.mul_le_mul_right WC (by omega))
  have hw : 3 ≤ WC := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hH
  have hk := Nat.mul_le_mul_left k hw
  rw [Nat.mul_comm k 3] at hk
  rw [add_mul, add_mul, one_mul]
  omega

lemma Geometry.many_A (g : Geometry a b c h r J H) (he : e ≤ h)
    (hWA : min (b-1-r) (c+h-3-J-2*H-r) ≤ WA)
    (hlarge : 2*b ≤ 3*e+6) (heA : e ≤ vA+r+2) : b < vA*WA := by
  rcases g with ⟨hb, hba, hac, hc, hh, hr, hH, hJ, hB, halt⟩
  have h6 : 6 ≤ WA := by omega
  have hv : b < vA * 6 := by omega
  exact hv.trans_le (Nat.mul_le_mul_left _ h6)

theorem Geometry.absurd (g : Geometry a b c h r J H) (he : e ≤ h)
    (hWA : min (b-1-r) (c+h-3-J-2*H-r) ≤ WA)
    (hWC : min (b-1-J) (a-e-H) ≤ WC)
    (hv : H+1 ≤ vA+vC) (heA : e ≤ vA+r+2) (hcross : vA*WA+vC*WC ≤ b) : False := by
  by_cases hs : 3*e+6 < 2*b
  · have hA := g.large_A hWA
    have hC := g.large_C he hWC hs
    have hmin : b < (H+1)*min WA WC := by
      rcases le_total WA WC with h | h
      · rwa [min_eq_left h]
      · rwa [min_eq_right h]
    apply hmin.not_ge
    calc
      _ ≤ (vA+vC)*min WA WC := Nat.mul_le_mul_right _ hv
      _ ≤ vA*WA+vC*WC := by
        rw [add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left _ _))
          (Nat.mul_le_mul_left _ (min_le_right _ _))
      _ ≤ b := hcross
  · have h := g.many_A he hWA (by omega) heA
    omega

end Ouyang.Obstruction

open Finset
open scoped Pointwise

namespace Ouyang.Obstruction

structure Span (X : Finset ℕ) (l : ℕ) : Prop where
  left : 0 ∈ X
  right : l ∈ X
  bound : ∀ x ∈ X, x ≤ l

def Thin (X Y S : Finset ℕ) : Prop :=
  ∀ y ∈ Y, (X.filter fun x => x+y ∉ S).card ≤ 1

def badPairs (X Y S : Finset ℕ) := (X ×ˢ Y).filter fun u => u.1 + u.2 ∉ S

variable {X Y S : Finset ℕ} {l L : ℕ}

lemma below_card {T : Finset ℕ} {n : ℕ} (ht : ∀ x ∈ T, x < n) : T.card ≤ n := by
  have h : T ⊆ range n := fun x hx => mem_range.mpr (ht x hx)
  simpa only [card_range] using card_le_card h

lemma Span.card (h : Span X l) : X.card ≤ l+1 :=
  below_card (fun x hx => Nat.lt_succ_of_le (h.bound x hx))

lemma Span.pos (h : Span X l) (hx : 2 ≤ X.card) : 0 < l := by
  have := h.card
  omega

lemma badPairs_swap (X Y S : Finset ℕ) :
    (badPairs Y X S).card = (badPairs X Y S).card := by
  refine card_equiv (Equiv.prodComm ℕ ℕ) ?_
  rintro ⟨y, x⟩
  simp only [badPairs, mem_filter, mem_product, Equiv.prodComm_apply, Prod.swap_prod_mk,
    add_comm y x, and_comm (a := y ∈ Y) (b := x ∈ X)]

lemma add_card_le (X Y S : Finset ℕ) : (X+Y).card ≤ S.card + (badPairs X Y S).card := by
  let P := (badPairs X Y S).image fun u => u.1 + u.2
  have hsub : X + Y ⊆ S ∪ P := by
    intro z hz
    rcases mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    by_cases h : x+y ∈ S
    · exact mem_union.mpr (Or.inl h)
    · exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, h⟩, rfl⟩))
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

lemma Thin.clean {y : ℕ} (h : Thin X Y S) (hy : y ∈ Y) :
    X.card ≤ (X.filter fun x => x+y ∈ S).card + 1 := by
  have h₁ := X.card_filter_add_card_filter_not (fun x => x+y ∈ S)
  have h₂ := h y hy
  omega

def cleanSums (X S : Finset ℕ) (y : ℕ) := (X.filter (fun x => x+y ∈ S)).image (· + y)

lemma cleanSums_sub (X S : Finset ℕ) (y : ℕ) : cleanSums X S y ⊆ S := by
  intro z hz
  rcases mem_image.mp hz with ⟨x, hx, rfl⟩
  exact (mem_filter.mp hx).2

lemma Thin.cleanSums_card {y : ℕ} (h : Thin X Y S) (hy : y ∈ Y) :
    X.card ≤ (cleanSums X S y).card + 1 := by
  rw [cleanSums, card_image_of_injective _ (add_left_injective y)]
  exact h.clean hy

lemma bookends {U V : Finset ℕ} {m n : ℕ} (hu : Span U m) (hmn : n ≤ m) :
    (cleanSums U S 0).card + (cleanSums V S n).card + n ≤ S.card + m + 1 := by
  let R := cleanSums U S 0
  let T := cleanSums V S n
  have hi : R ∩ T ⊆ Icc n m := by
    intro z hz
    rcases mem_inter.mp hz with ⟨hzR, hzT⟩
    rcases mem_image.mp hzR with ⟨x, hx, rfl⟩
    rcases mem_image.mp hzT with ⟨v, _, hv⟩
    have hx' := hu.bound x (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hcard := card_le_card hi
  rw [Nat.card_Icc] at hcard
  have hunion := card_le_card (union_subset (cleanSums_sub U S 0) (cleanSums_sub V S n))
  change (R ∪ T).card ≤ S.card at hunion
  have he := card_union_add_card_inter R T
  change R.card + T.card + n ≤ _
  omega

lemma corner (hx : Span X l) (hy : Span Y L) (hc : Thin X Y S) (hr : Thin Y X S) :
    X.card + Y.card ≤ S.card + 3 := by
  have h := bookends (V := X) (S := S) hy (le_refl L)
  have hu := hr.cleanSums_card hx.left
  have hv := hc.cleanSums_card hy.right
  omega

lemma two_columns (hx : Span X l) (hy : Span Y L) (hc : Thin X Y S) (hle : L ≤ l) :
    X.card + X.card + L ≤ S.card + l + 3 := by
  have h := bookends (V := X) (S := S) hx hle
  have hu := hc.cleanSums_card hy.left
  have hv := hc.cleanSums_card hy.right
  omega

/-- Every allowed pair y and y+l saves a representative modulo l, even when
    the larger element is itself the start of another pair. -/
lemma residue_savings (D S : Finset ℕ) (l : ℕ) (hl : 0 < l)
    (hd : ∀ y ∈ D, y ∈ S ∧ y+l ∈ S) :
    (S.image (· % l)).card + D.card ≤ S.card := by
  let E := D.image (· + l)
  have hes : E ⊆ S := by
    intro z hz
    rcases mem_image.mp hz with ⟨y, hy, rfl⟩
    exact (hd y hy).2
  have hsub : S.image (· % l) ⊆ (S \ E).image (· % l) := by
    intro z hz
    rcases mem_image.mp hz with ⟨x, hx, hxz⟩
    let R := S.filter (fun y => y % l = z)
    have hr : R.Nonempty := ⟨x, mem_filter.mpr ⟨hx, hxz⟩⟩
    obtain ⟨y, hy, hmin⟩ := R.exists_min_image id hr
    rcases mem_filter.mp hy with ⟨hyS, he⟩
    refine mem_image.mpr ⟨y, mem_sdiff.mpr ⟨hyS, ?_⟩, he⟩
    intro h
    rcases mem_image.mp h with ⟨a, ha, rfl⟩
    rw [Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod] at he
    have hle : a+l ≤ a := hmin a (mem_filter.mpr ⟨(hd a ha).1, he⟩)
    omega
  have hle := (card_le_card hsub).trans card_image_le
  have hcard : E.card = D.card := card_image_of_injective _ (add_left_injective l)
  have := card_sdiff_add_card_eq_card hes
  omega

lemma reduced_support (hx : Span X l) (hr : Thin Y X S) (hl : 0 < l) :
    (S.image (· % l)).card + Y.card ≤ S.card + 2 := by
  let U := Y.filter fun y => y+0 ∈ S
  let V := Y.filter fun y => y+l ∈ S
  have hsave : (S.image (· % l)).card + (U ∩ V).card ≤ S.card := by
    apply residue_savings _ _ _ hl
    intro y hy
    rcases mem_inter.mp hy with ⟨hu, hv⟩
    exact ⟨by simpa only [add_zero] using (mem_filter.mp hu).2, (mem_filter.mp hv).2⟩
  have hu : Y.card ≤ U.card + 1 := hr.clean hx.left
  have hv : Y.card ≤ V.card + 1 := hr.clean hx.right
  have hsub : U ∪ V ⊆ Y := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard := card_le_card hsub
  have := card_union_add_card_inter U V
  omega

def partner (l t y : ℕ) : ℕ := if y ≤ t then t-y else t+l-y

lemma partner_lt {t y : ℕ} (ht : t < l) (hy : y < l) : partner l t y < l := by
  unfold partner
  split <;> omega

lemma partner_inj {t y z : ℕ} (hy : y < l) (hz : z < l)
    (he : partner l t y = partner l t z) : y = z := by
  unfold partner at he
  split_ifs at he <;> omega

lemma partner_eq {t y : ℕ} (ht : t < l) (hy : y < l) :
    (partner l t y + y) % l = t := by
  unfold partner
  split
  · rw [show t-y+y = t by omega, Nat.mod_eq_of_lt ht]
  · rw [show t+l-y+y = t+l by omega, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt ht]

/-- Each missing residue requires many different excluded cells. -/
lemma missing_fiber (hx : Span X l) (hy : Span Y L) (hle : L ≤ l)
    (t : ℕ) (ht : t < l) (hm : t ∉ S.image (· % l)) :
    X.card + Y.card ≤ l + 1 + (if L = l then 1 else 0) +
      ((badPairs X Y S).filter fun u => (u.1 + u.2) % l = t).card := by
  let U := X.erase l
  let V := Y.erase l
  let W := V.image (partner l t)
  let P := (badPairs X Y S).filter fun u => (u.1 + u.2) % l = t
  have hu : U.card + 1 = X.card := card_erase_add_one hx.right
  have hv : V.card + (if L = l then 1 else 0) = Y.card := by
    unfold V
    by_cases he : L = l
    · rw [if_pos he]
      exact card_erase_add_one (he ▸ hy.right)
    · have hn : l ∉ Y := fun h => he (le_antisymm hle (hy.bound _ h))
      rw [if_neg he, erase_eq_of_notMem hn, add_zero]
  have hV : ∀ y ∈ V, y < l := by
    intro y h
    rcases mem_erase.mp h with ⟨hne, hy'⟩
    exact lt_of_le_of_ne ((hy.bound _ hy').trans hle) hne
  have hw : W.card = V.card := by
    apply card_image_of_injOn
    intro y hy' z hz' h
    exact partner_inj (hV y hy') (hV z hz') h
  have hlt : (U ∪ W).card ≤ l := by
    apply below_card
    intro x h
    rcases mem_union.mp h with hu' | hw'
    · rcases mem_erase.mp hu' with ⟨hne, hx'⟩
      exact lt_of_le_of_ne (hx.bound x hx') hne
    · rcases mem_image.mp hw' with ⟨y, hy', rfl⟩
      exact partner_lt ht (hV _ hy')
  have hsub : U ∩ W ⊆ P.image Prod.fst := by
    intro x h
    rcases mem_inter.mp h with ⟨hu', hw'⟩
    rcases mem_image.mp hw' with ⟨y, hy', rfl⟩
    have he := partner_eq ht (hV y hy')
    have hb : partner l t y + y ∉ S := fun hs => hm (mem_image.mpr ⟨_, hs, he⟩)
    exact mem_image.mpr ⟨(partner l t y, y), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_erase.mp hu').2, (mem_erase.mp hy').2⟩, hb⟩, he⟩, rfl⟩
  have hi : (U ∩ W).card ≤ P.card := (card_le_card hsub).trans card_image_le
  have hs := card_union_add_card_inter U W
  change X.card + Y.card ≤ l + 1 + (if L = l then 1 else 0) + P.card
  omega

lemma small_product (x y k : ℕ) (hx : 2 ≤ x) (hy : 3 ≤ y) (hk : k+1 ≤ x+y) : k < x*y := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hy
  nlinarith

lemma span_main (hx : Span X l) (hy : Span Y L) (hr : Thin Y X S)
    (hl : 0 < l) (hle : L ≤ l) (k : ℕ)
    (hsize : l + Y.card ≤ (X+Y).card) (hbad : (badPairs X Y S).card ≤ k)
    (hk : S.card + k + 4 + (if L = l then 1 else 0) ≤ X.card + 2*Y.card) :
    l + Y.card ≤ S.card + 3 := by
  let R := S.image (· % l)
  let T := range l \ R
  let d := X.card + Y.card - (l + 1 + (if L = l then 1 else 0))
  let P := badPairs X Y S
  have hrange : R ⊆ range l := by
    intro x hx'
    rcases mem_image.mp hx' with ⟨z, _, rfl⟩
    exact mem_range.mpr (Nat.mod_lt _ hl)
  have ht : T.card + R.card = l := by
    rw [show T = range l \ R from rfl, card_sdiff_add_card_eq_card hrange, card_range]
  have hsave : R.card + Y.card ≤ S.card + 2 := reduced_support hx hr hl
  have hp : T.card * d ≤ P.card := by
    let f := fun u : ℕ × ℕ => (u.1 + u.2) % l
    calc
      _ = ∑ _ ∈ T, d := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ T, (P.filter fun u => f u = t).card := by
        apply sum_le_sum
        intro t h
        rcases mem_sdiff.mp h with ⟨ht', hm⟩
        have hf := missing_fiber hx hy hle t (mem_range.mp ht') (S := S) hm
        unfold d P f
        omega
      _ ≤ P.card := by
        rw [sum_card_fiberwise_eq_card_filter P T f]
        exact card_filter_le _ _
  have htotal := add_card_le X Y S
  by_contra! h
  have hx2 : 2 ≤ T.card := by omega
  have hd3 : 3 ≤ d := by unfold d; omega
  have hk1 : k+1 ≤ T.card+d := by unfold d; omega
  exact (small_product T.card d k hx2 hd3 hk1).not_ge (hp.trans hbad)

lemma span_geometry {a b c h r J H : ℕ} (hx : Span X l) (hy : Span Y L)
    (hc : Thin X Y S) (hr : Thin Y X S)
    (hb : 4 ≤ b) (hba : b ≤ a) (hac : a ≤ c) (hcb : b+4 ≤ c)
    (hX : X.card+h = a) (hY : Y.card = b) (hs : S.card+r+4 = a+b)
    (hJ : l+1 = X.card+J) (hH : L+1 = Y.card+H) (hholes : Y.card+1 ≤ L)
    (hk : (badPairs X Y S).card + 2*h ≤ b)
    (hlb : l + Y.card ≤ (X+Y).card) (hLu : L + X.card ≤ (X+Y).card) :
    Geometry a b c h r J H := by
  have hpath := corner hx hy hc hr
  have hsum := add_card_le X Y S
  have hl := hx.pos (by omega)
  have hL := hy.pos (by omega)
  refine ⟨hb, hba, hac, hcb, by omega, by omega, by omega, by omega, by omega, ?_⟩
  by_cases hle : L ≤ l
  · have hmain := span_main hx hy hr hl hle (b - 2*h) hlb (by omega)
      (by split <;> omega)
    have hedge := two_columns hx hy hc hle
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · have hmain := span_main hy hx hc hL (le_of_not_ge hle) (b - 2*h)
      (by rw [add_comm Y X]; exact hLu)
      (by rw [badPairs_swap]; omega) (by rw [if_neg (by omega : l ≠ L)]; omega)
    have hedge := two_columns hy hx hr (le_of_not_ge hle)
    exact Or.inr ⟨by omega, by omega⟩

end Ouyang.Obstruction

open Finset
open scoped Pointwise

namespace Ouyang.Obstruction

variable {E V T : Finset ℕ} {n L : ℕ}

/-- A row i outside the model interval meets target s via column y precisely at i+y=L+s. -/
def rowHits (V T : Finset ℕ) (L i : ℕ) : Finset ℕ :=
  V.filter fun y => ∃ s ∈ T, i+y = L+s

def colHits (E T : Finset ℕ) (L y : ℕ) : Finset ℕ :=
  E.filter fun i => ∃ s ∈ T, i+y = L+s

def quota (V T : Finset ℕ) (L n : ℕ) : ℕ :=
  min n L - (L+1-V.card) - (n-T.card)

lemma window_sum (E V T : Finset ℕ) (L : ℕ) :
    (∑ i ∈ E, (rowHits V T L i).card) = ∑ y ∈ V, (colHits E T L y).card := by
  unfold rowHits colHits
  simp_rw [card_filter]
  exact sum_comm

lemma image_defect (T : Finset ℕ) (n m : ℕ) (f : ℕ → ℕ) (ht : ∀ x ∈ T, x < n)
    (hf : ∀ x < m, f x < n) (hi : Set.InjOn f (range m)) :
    m ≤ ((range m).filter fun x => f x ∈ T).card + (n-T.card) := by
  have hsub : T ⊆ range n := fun x hx => mem_range.mpr (ht x hx)
  have hle : ((range m).filter fun x => f x ∉ T).card ≤ (range n \ T).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro x hx
      rcases mem_filter.mp hx with ⟨hxm, hnot⟩
      exact mem_sdiff.mpr ⟨mem_range.mpr (hf x (mem_range.mp hxm)), hnot⟩
    · intro x hx y hy heq
      exact hi (mem_filter.mp hx).1 (mem_filter.mp hy).1 heq
  have h := (range m).card_filter_add_card_filter_not (fun x => f x ∈ T)
  rw [card_range] at h
  rw [card_sdiff_of_subset hsub, card_range] at hle
  omega

lemma quota_le (V T D : Finset ℕ) (L n : ℕ) (f g : ℕ → ℕ)
    (hv : ∀ y ∈ V, y ≤ L) (ht : ∀ s ∈ T, s < n)
    (hf : ∀ x < min n L, f x ≤ L) (hg : ∀ x < min n L, g x < n)
    (hi : Set.InjOn f (range (min n L))) (hj : Set.InjOn g (range (min n L)))
    (hD : ∀ x < min n L, f x ∈ V → g x ∈ T → f x ∈ D) :
    quota V T L n ≤ D.card := by
  let m := min n L
  let I := (range m).filter (fun x => f x ∈ V)
  let K := (range m).filter (fun x => g x ∈ T)
  have hi' : m ≤ I.card + (L+1-V.card) := image_defect V (L+1) m f
    (fun y hy => Nat.lt_succ_of_le (hv y hy)) (fun x hx => Nat.lt_succ_of_le (hf x hx)) hi
  have hk' : m ≤ K.card + (n-T.card) := image_defect T n m g ht hg hj
  have hc : (I ∩ K).card ≤ D.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro x hx
      rcases mem_inter.mp hx with ⟨hi₁, hk₁⟩
      rcases mem_filter.mp hi₁ with ⟨hxm, hvx⟩
      exact hD x (mem_range.mp hxm) hvx (mem_filter.mp hk₁).2
    · intro x hx y hy heq
      exact hi (mem_filter.mp (mem_inter.mp hx).1).1 (mem_filter.mp (mem_inter.mp hy).1).1 heq
  have hsub : I ∪ K ⊆ range m := union_subset (filter_subset _ _) (filter_subset _ _)
  have hunion := card_le_card hsub
  rw [card_range] at hunion
  have htotal := card_union_add_card_inter I K
  change m - (L+1-V.card) - (n-T.card) ≤ D.card
  omega

lemma middle_hits (hv : ∀ y ∈ V, y ≤ L) (ht : ∀ s ∈ T, s < n)
    (i : ℕ) (hm : ¬(i < n ∧ i < L) ∧ ¬(n ≤ i ∧ L ≤ i)) :
    quota V T L n ≤ (rowHits V T L i).card := by
  by_cases hi : i < L
  · refine quota_le _ _ _ _ _ (fun j => L-i+j) (fun j => j) hv ht ?_ ?_ ?_ ?_ ?_
    · intro j hj
      omega
    · intro j hj
      omega
    · intro j _ k _ h
      exact add_left_cancel h
    · exact fun _ _ _ _ h => h
    · intro j _ hy hs
      exact mem_filter.mpr ⟨hy, j, hs, by omega⟩
  · refine quota_le _ _ _ _ _ (fun j => j) (fun j => i-L+j) hv ht ?_ ?_ ?_ ?_ ?_
    · intro j hj
      omega
    · intro j hj
      omega
    · exact fun _ _ _ _ h => h
    · intro j _ k _ h
      exact add_left_cancel h
    · intro j _ hy hs
      exact mem_filter.mpr ⟨hy, i-L+j, hs, by omega⟩

/-- For paired rows use min(n,L) consecutive targets. Each is assigned a different
    column by reducing the target index minus the shared endpoint modulo L. -/
lemma paired_hits (hv : ∀ y ∈ V, y ≤ L) (ht : ∀ s ∈ T, s < n)
    (i : ℕ) (hi : i<n ∧ i<L) :
    quota V T L n ≤ (rowHits V T L i).card + (rowHits V T L (i+L)).card := by
  let f := fun j => if j < i then L-i+j else j-i
  refine le_trans (quota_le _ _ _ _ _ f (fun j => j) hv ht ?_ ?_ ?_ ?_ ?_) (card_union_le _ _)
  · intro j hj
    unfold f
    split <;> omega
  · intro j hj
    omega
  · intro j hj k hk h
    have hj' : j < min n L := mem_range.mp hj
    have hk' : k < min n L := mem_range.mp hk
    unfold f at h
    split_ifs at h <;> omega
  · exact fun _ _ _ _ h => h
  · intro j hj hy hs
    by_cases hj' : j < i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hy, j, hs, by unfold f; rw [if_pos hj']; omega⟩))
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hy, j, hs, by unfold f; rw [if_neg hj']; omega⟩))

def leftRows (E : Finset ℕ) (L n : ℕ) := E.filter fun i => i < n ∧ i < L
def rightRows (E : Finset ℕ) (L n : ℕ) := E.filter fun i => n ≤ i ∧ L ≤ i
def midRows (E : Finset ℕ) (L n : ℕ) := E \ (leftRows E L n ∪ rightRows E L n)
def twins (E : Finset ℕ) (L n : ℕ) :=
  leftRows E L n ∩ (rightRows E L n).image (· - L)

def witnesses (E : Finset ℕ) (L n : ℕ) := (midRows E L n).card + (twins E L n).card

lemma witness_count (hE : ∀ i ∈ E, i < n + L) (ht : ∀ s ∈ T, s < n) :
    E.card ≤ witnesses E L n + (n-T.card) + (colHits E T L 0).card +
      (colHits E T L L).card := by
  let P := leftRows E L n
  let R := rightRows E L n
  let Q := R.image (· - L)
  let M := midRows E L n
  let Z := range n \ T
  let D := (colHits E T L 0).image (· - L)
  let F := colHits E T L L
  have hQ : Q.card = R.card := by
    apply card_image_of_injOn
    intro i hi j hj he
    have hi' := (mem_filter.mp hi).2.2
    have hj' := (mem_filter.mp hj).2.2
    change i - L = j - L at he
    omega
  have hT : T ⊆ range n := fun s hs => mem_range.mpr (ht _ hs)
  have hz : Z.card = n - T.card := by
    rw [show Z = range n \ T from rfl, card_sdiff_of_subset hT, card_range]
  have hsub : P ∪ Q ⊆ (Z ∪ D) ∪ F := by
    intro k hk
    rcases mem_union.mp hk with hp | hq
    · rcases mem_filter.mp hp with ⟨hke, hkn, hkL⟩
      by_cases hkT : k ∈ T
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hke, k, hkT, Nat.add_comm _ _⟩))
      · exact mem_union.mpr (.inl (mem_union.mpr (.inl
          (mem_sdiff.mpr ⟨mem_range.mpr hkn, hkT⟩))))
    · rcases mem_image.mp hq with ⟨i, hi, rfl⟩
      rcases mem_filter.mp hi with ⟨hie, hin, hiL⟩
      by_cases hiT : i-L ∈ T
      · exact mem_union.mpr (.inl (mem_union.mpr (.inr
          (mem_image.mpr ⟨i, mem_filter.mpr ⟨hie, i-L, hiT, by omega⟩, rfl⟩))))
      · have hi' := hE _ hie
        exact mem_union.mpr (.inl (mem_union.mpr (.inl
          (mem_sdiff.mpr ⟨mem_range.mpr (by omega), hiT⟩))))
  have hPQR : P ∪ R ⊆ E := union_subset (filter_subset _ _) (filter_subset _ _)
  have hm : M.card + (P ∪ R).card = E.card := card_sdiff_add_card_eq_card hPQR
  have hpr := card_union_le P R
  have hpq := card_union_add_card_inter P Q
  have hb := (card_le_card hsub).trans (card_union_le _ _)
  have hd : D.card ≤ (colHits E T L 0).card := card_image_le
  have hzd := card_union_le Z D
  change E.card ≤ (M.card + (P ∩ Q).card) + _ + _ + F.card
  omega

lemma twins_right {k : ℕ} (hk : k ∈ twins E L n) : k + L ∈ rightRows E L n := by
  rcases mem_image.mp (mem_inter.mp hk).2 with ⟨i, hi, rfl⟩
  rwa [Nat.sub_add_cancel (mem_filter.mp hi).2.2]

lemma witness_sum (E : Finset ℕ) (hv : ∀ y ∈ V, y ≤ L) (ht : ∀ s ∈ T, s < n) :
    witnesses E L n * quota V T L n ≤ ∑ y ∈ V, (colHits E T L y).card := by
  let M := midRows E L n
  let P := twins E L n
  let R := P.image (· + L)
  let f := fun i => (rowHits V T L i).card
  let w := quota V T L n
  have hm : ∀ i ∈ M, w ≤ f i := by
    intro i hi
    rcases mem_sdiff.mp hi with ⟨hie, hin⟩
    exact middle_hits hv ht i ⟨fun h => hin (mem_union.mpr (.inl (mem_filter.mpr ⟨hie, h⟩))),
      fun h => hin (mem_union.mpr (.inr (mem_filter.mpr ⟨hie, h⟩)))⟩
  have hp : ∀ i ∈ P, w ≤ f i + f (i+L) :=
    fun i hi => paired_hits hv ht i (mem_filter.mp (mem_inter.mp hi).1).2
  have hleft : P ⊆ leftRows E L n := inter_subset_left
  have hright : R ⊆ rightRows E L n := by
    intro i hi
    rcases mem_image.mp hi with ⟨j, hj, rfl⟩
    exact twins_right hj
  have hpr : P ∪ R ⊆ leftRows E L n ∪ rightRows E L n := union_subset_union hleft hright
  have hdisj : Disjoint P R := by
    rw [disjoint_left]
    intro i hi hj
    exact ((mem_filter.mp (hleft hi)).2.2).not_ge (mem_filter.mp (hright hj)).2.2
  have hd : Disjoint M (P ∪ R) := by
    rw [disjoint_left]
    intro i hi hj
    exact (mem_sdiff.mp hi).2 (hpr hj)
  have hsub : M ∪ (P ∪ R) ⊆ E :=
    union_subset sdiff_subset (hpr.trans (union_subset (filter_subset _ _) (filter_subset _ _)))
  rw [← window_sum]
  change (M.card + P.card)*w ≤ ∑ i ∈ E, f i
  calc
    _ = (∑ _ ∈ M, w) + (∑ _ ∈ P, w) := by rw [add_mul, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    _ ≤ (∑ i ∈ M, f i) + ∑ i ∈ P, (f i + f (i+L)) :=
      Nat.add_le_add (sum_le_sum hm) (sum_le_sum hp)
    _ = ∑ i ∈ M ∪ (P ∪ R), f i := by
      rw [sum_union hd, sum_union hdisj, sum_add_distrib]
      unfold R
      rw [sum_image (add_left_injective L).injOn]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

end Ouyang.Obstruction

open Finset
open scoped Pointwise

namespace Ouyang.Obstruction

/-- Use natural coordinates for the unwrapped part of the table. -/
def NatCap (A B C : Finset ℕ) : Prop :=
  ∀ y ∈ B, (A.filter fun x => x+y ∈ C).card ≤ 1

def rear (A : Finset ℕ) (q : ℕ) := (A.filter (fun x => q ≤ x)).image (· - q)
def front (A : Finset ℕ) (q : ℕ) := (A.filter (fun x => x < q)).image (q-1-·)

variable {A B C X S : Finset ℕ} {p q L n y : ℕ}

lemma mem_rear {i : ℕ} : i ∈ rear A q ↔ q+i ∈ A := by
  constructor
  · intro h
    rcases mem_image.mp h with ⟨x, hx, rfl⟩
    rcases mem_filter.mp hx with ⟨hxA, hqx⟩
    rwa [Nat.add_sub_of_le hqx]
  · intro h
    exact mem_image.mpr ⟨q+i, mem_filter.mpr ⟨h, by omega⟩, Nat.add_sub_cancel_left _ _⟩

lemma mem_front {i : ℕ} : i ∈ front A q ↔ i < q ∧ q-1-i ∈ A := by
  constructor
  · intro h
    rcases mem_image.mp h with ⟨x, hx, rfl⟩
    rcases mem_filter.mp hx with ⟨hxA, hxq⟩
    exact ⟨by omega, by rwa [show q-1-(q-1-x) = x by omega]⟩
  · rintro ⟨hi, h⟩
    exact mem_image.mpr ⟨q-1-i, mem_filter.mpr ⟨h, by omega⟩, by omega⟩

lemma card_rear (A : Finset ℕ) (q : ℕ) : (rear A q).card = (A.filter fun x => q ≤ x).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  change x - q = y - q at he
  omega

lemma card_front (A : Finset ℕ) (q : ℕ) : (front A q).card = (A.filter fun x => x < q).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have hx' := (mem_filter.mp hx).2
  have hy' := (mem_filter.mp hy).2
  change q-1-x = q-1-y at he
  omega

lemma cut_card (A : Finset ℕ) (q : ℕ) : (front A q).card + (rear A q).card = A.card := by
  rw [card_front, card_rear]
  simpa only [not_lt] using A.card_filter_add_card_filter_not (fun x => x < q)

lemma front_lt (A : Finset ℕ) (q : ℕ) : ∀ i ∈ front A q, i < q :=
  fun _ h => (mem_front.mp h).1

lemma rear_lt (ha : ∀ x ∈ A, x < p) (he : q+n=p) : ∀ i ∈ rear A q, i < n := by
  intro i hi
  have := ha _ (mem_rear.mp hi)
  omega

lemma forward_incidence (A C : Finset ℕ) (q L y : ℕ) :
    (colHits (rear A q) (rear C (q+L)) L y).card ≤
      ((A.filter fun x => x+y ∈ C).filter fun x => q ≤ x).card := by
  refine card_le_card_of_injOn (fun i => q+i) ?_ ?_
  · intro i hi
    rcases mem_filter.mp hi with ⟨hie, s, hs, he⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_rear.mp hie, ?_⟩, show q ≤ q+i by omega⟩
    rw [show q+i+y = q+L+s by omega]
    exact mem_rear.mp hs
  · intro i _ j _ he
    exact add_left_cancel he

lemma reverse_incidence (A C : Finset ℕ) (q L y : ℕ) :
    (colHits (front C (q+L)) (front A q) L y).card ≤
      ((A.filter fun x => x+y ∈ C).filter fun x => ¬ q ≤ x).card := by
  refine card_le_card_of_injOn (fun i => q+L-1-i-y) ?_ ?_
  · intro i hi
    rcases mem_filter.mp hi with ⟨hie, s, hs, he⟩
    rcases mem_front.mp hie with ⟨hil, hic⟩
    rcases mem_front.mp hs with ⟨hsq, hsa⟩
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, show ¬ q ≤ q+L-1-i-y by omega⟩
    · change q+L-1-i-y ∈ A
      rwa [show q+L-1-i-y = q-1-s by omega]
    · rwa [show q+L-1-i-y+y = q+L-1-i by omega]
  · intro i hi j hj he
    rcases (mem_filter.mp hi).2 with ⟨s, hs, he₁⟩
    rcases (mem_filter.mp hj).2 with ⟨t, ht, he₂⟩
    have hs' := (mem_front.mp hs).1
    have ht' := (mem_front.mp ht).1
    change q+L-1-i-y = q+L-1-j-y at he
    omega

lemma NatCap.cut (hc : NatCap A B C) (q L : ℕ) (hy : y ∈ B) :
    (colHits (rear A q) (rear C (q+L)) L y).card +
      (colHits (front C (q+L)) (front A q) L y).card ≤ 1 := by
  refine (Nat.add_le_add (forward_incidence A C q L y) (reverse_incidence A C q L y)).trans ?_
  rw [card_filter_add_card_filter_not]
  exact hc _ hy

lemma NatCap.cut_sum (hc : NatCap A B C) (q L : ℕ) :
    (∑ y ∈ B, (colHits (rear A q) (rear C (q+L)) L y).card) +
      (∑ y ∈ B, (colHits (front C (q+L)) (front A q) L y).card) ≤ B.card := by
  rw [← sum_add_distrib]
  simpa only [smul_eq_mul, mul_one] using sum_le_card_nsmul B _ 1 (fun y hy => hc.cut q L hy)

set_option maxHeartbeats 800000 in
lemma no_model {h r J H : ℕ} (g : Geometry A.card B.card C.card h r J H)
    (hcap : NatCap A B C) (hy : Span B L)
    (ha : ∀ x ∈ A, x < p) (hc : ∀ z ∈ C, z < p)
    (hp : q+L+n = p) (hsum : A.card+B.card+C.card = p+4)
    (hq : q+h = A.card+J) (hL : L+1 = B.card+H)
    (he : (rear A q).card ≤ h) (hvac : n ≤ (rear C (q+L)).card + r) : False := by
  let EA := rear A q
  let TA := front A q
  let EC := front C (q+L)
  let TC := rear C (q+L)
  have hEA : ∀ i ∈ EA, i < n+L := rear_lt ha (by omega)
  have hTA : ∀ i ∈ TA, i < q := front_lt _ _
  have hEC : ∀ i ∈ EC, i < q+L := front_lt _ _
  have hTC : ∀ i ∈ TC, i < n := rear_lt hc hp
  have hTAq := below_card hTA
  have hTCn := below_card hTC
  have hpartA : TA.card + EA.card = A.card := cut_card _ _
  have hpartC : EC.card + TC.card = C.card := cut_card _ _
  change EA.card ≤ h at he
  change n ≤ TC.card + r at hvac
  have h0 : (colHits EA TC L 0).card + (colHits EC TA L 0).card ≤ 1 :=
    hcap.cut q L hy.left
  have htop : (colHits EA TC L L).card + (colHits EC TA L L).card ≤ 1 :=
    hcap.cut q L hy.right
  have hcntA := witness_count hEA hTC
  have hcntC := witness_count hEC hTA
  apply g.absurd (vA := witnesses EA L n) (vC := witnesses EC L q)
    (WA := quota B TC L n) (WC := quota B TA L q) he
  · unfold quota
    omega
  · unfold quota
    omega
  · omega
  · omega
  · exact (Nat.add_le_add (witness_sum EA hy.bound hTC) (witness_sum EC hy.bound hTA)).trans
      (hcap.cut_sum q L)

lemma vacancy (hs : ∀ z ∈ S, z < q+L) (hd : Disjoint S C) {r : ℕ}
    (hr : S.card + C.card + r = q+L+n) : n ≤ (rear C (q+L)).card + r := by
  let F := C.filter fun z => z < q+L
  have hlow : (S ∪ F).card ≤ q+L := by
    apply below_card
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · exact hs z hz
    · exact (mem_filter.mp hz).2
  have hdisj : Disjoint S F := hd.mono_right (filter_subset _ _)
  rw [card_union_of_disjoint hdisj] at hlow
  have hf := cut_card C (q+L)
  rw [card_front] at hf
  change F.card + _ = _ at hf
  omega

lemma NatCap.to_thin (h : NatCap A B C) (hX : X ⊆ A) : Thin X B ((X+B) \ C) := by
  intro y hy
  refine le_trans (card_le_card ?_) (h y hy)
  intro x hx
  rcases mem_filter.mp hx with ⟨hxX, hnot⟩
  refine mem_filter.mpr ⟨hX hxX, ?_⟩
  by_contra hn
  exact hnot (mem_sdiff.mpr ⟨mem_add.mpr ⟨x, hxX, y, hy, rfl⟩, hn⟩)

def crossings (X B C : Finset ℕ) := (X ×ˢ B).filter fun u => u.1+u.2 ∈ C

lemma badPairs_eq (X B C : Finset ℕ) : badPairs X B ((X+B) \ C) = crossings X B C := by
  ext u
  simp only [badPairs, crossings, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨hu, hn⟩
    rcases mem_product.mp hu with ⟨hx, hy⟩
    refine ⟨hu, ?_⟩
    by_contra h
    exact hn ⟨mem_add.mpr ⟨_, hx, _, hy, rfl⟩, h⟩
  · exact fun h => ⟨h.1, fun he => he.2 h.2⟩

set_option maxHeartbeats 800000 in
/-- The integer core and the unwrapped part of the normalized table cannot coexist. -/
theorem no_nat {l : ℕ} (ha : ∀ x ∈ A, x < p) (hc : ∀ z ∈ C, z < p)
    (hX : X ⊆ A) (hx : Span X l) (hy : Span B L) (hl : l+L < p)
    (hcap : NatCap A B C) (hrow : NatCap B X C)
    (hbad : (crossings X B C).card + 2*(A.card-X.card) ≤ B.card)
    (hb : 4 ≤ B.card) (hba : B.card ≤ A.card) (hac : A.card ≤ C.card)
    (hcb : B.card+4 ≤ C.card) (hsum : A.card+B.card+C.card = p+4)
    (hholes : B.card+1 ≤ L) (hlb : l+B.card ≤ (X+B).card) (hLu : L+X.card ≤ (X+B).card) :
    False := by
  let S := (X+B) \ C
  let q := l+1
  let n := p-(q+L)
  let r := p-(S.card+C.card)
  have hp : q+L+n = p := by unfold n q; omega
  have hs : ∀ z ∈ S, z < q+L := by
    intro z hz
    rcases mem_add.mp (mem_sdiff.mp hz).1 with ⟨x, hx', y, hy', rfl⟩
    have h₁ := hx.bound x hx'
    have h₂ := hy.bound y hy'
    unfold q
    omega
  have hd : Disjoint S C := sdiff_disjoint
  have hsize : S.card+C.card ≤ p := by
    rw [← card_union_of_disjoint hd]
    apply below_card
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · have := hs z hz
      omega
    · exact hc _ hz
  have hr : S.card+C.card+r = p := by unfold r; omega
  have he : (rear A q).card ≤ A.card-X.card := by
    have hfront : X.card ≤ (front A q).card := by
      rw [card_front]
      apply card_le_card
      intro x hx'
      exact mem_filter.mpr ⟨hX hx', Nat.lt_succ_of_le (hx.bound x hx')⟩
    have := cut_card A q
    omega
  have hvac : n ≤ (rear C (q+L)).card+r := vacancy hs hd (hr.trans hp.symm)
  have hthin : Thin B X S := by
    simpa only [add_comm B X] using hrow.to_thin (Subset.refl B)
  have hmarks : (badPairs X B S).card + 2*(A.card-X.card) ≤ B.card := by
    unfold S
    rwa [badPairs_eq]
  have hXcard := card_le_card hX
  have hj := hx.card
  have hH := hy.card
  have hg : Geometry A.card B.card C.card (A.card-X.card) r (q-X.card) (L+1-B.card) :=
    span_geometry (S := S) hx hy (hcap.to_thin hX) hthin hb hba hac hcb (by omega) rfl
      (by omega) (by unfold q; omega) (by omega) hholes hmarks hlb hLu
  exact no_model hg hcap hy ha hc hp hsum (by unfold q; omega) (by omega) he hvac

end Ouyang.Obstruction

open Finset
open scoped Pointwise

namespace Ouyang.Obstruction

variable {p : ℕ}
variable {A B C X : Finset (ZMod p)} {r u v : ZMod p} {l L : ℕ}

def regular (A B C : Finset (ZMod p)) :=
  A.filter fun x => (B.filter fun y => x+y ∈ C).card ≤ 1

def marks (A B C : Finset (ZMod p)) :=
  (A ×ˢ B).filter fun w => w.1+w.2 ∈ C

lemma marks_card (A B C : Finset (ZMod p)) :
    (marks A B C).card = ∑ x ∈ A, (B.filter fun y => x+y ∈ C).card := by
  unfold marks
  simp_rw [card_filter]
  rw [sum_product]

lemma regular_sub (A B C : Finset (ZMod p)) : regular A B C ⊆ A := filter_subset _ _

lemma regular_rows (A B C : Finset (ZMod p)) : Capped B (regular A B C) C := by
  intro x hx
  simpa only [add_comm x] using (mem_filter.mp hx).2

lemma regular_marks (hcap : Capped A B C) :
    (marks (regular A B C) B C).card + 2*(A.card-(regular A B C).card) ≤ B.card := by
  let U := regular A B C
  have hu : U ⊆ A := regular_sub _ _ _
  have he : 2*(A.card-U.card) ≤ ∑ x ∈ A \ U, (B.filter fun y => x+y ∈ C).card := by
    calc
      _ = ∑ _ ∈ A \ U, (2 : ℕ) := by
        rw [sum_const, smul_eq_mul, card_sdiff_of_subset hu, Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        rcases mem_sdiff.mp hx with ⟨hxA, hn⟩
        have h : ¬ (B.filter fun y => x+y ∈ C).card ≤ 1 :=
          fun h => hn (mem_filter.mpr ⟨hxA, h⟩)
        omega
  rw [marks_card, Nat.add_comm]
  refine (Nat.add_le_add_right he _).trans ?_
  rw [sum_sdiff hu]
  exact ShortColumns.crossing_le hcap

lemma core_bound [NeZero p] (A B C : Finset (ZMod p)) :
    (A+B).card ≤ p-C.card + (marks A B C).card := by
  have hsub : A+B ⊆ Cᶜ ∪ (marks A B C).image (fun w => w.1+w.2) := by
    intro z hz
    by_cases h : z ∈ C
    · rcases mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
      exact mem_union.mpr (.inr (mem_image.mpr
        ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, h⟩, rfl⟩))
    · exact mem_union.mpr (.inl (mem_compl.mpr h))
  have h := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_compl, ZMod.card] at h
  exact h.trans (Nat.add_le_add_left card_image_le _)

lemma core_size [NeZero p] (hcap : Capped A B C)
    (hb : 4 ≤ B.card) (hba : B.card ≤ A.card) (hsum : A.card+B.card+C.card = p+4) :
    2 ≤ (regular A B C).card ∧
      (regular A B C+B).card + 4 ≤ (regular A B C).card + B.card +
        min (regular A B C).card B.card := by
  have h := regular_marks hcap
  have hsub := card_le_card (regular_sub A B C)
  have hl := core_bound (regular A B C) B C
  omega

/-- Any two coordinate maps that reflect the sum relation preserve the cap. -/
lemma push_cap {α : Type*} [Add α] [DecidableEq α]
    (f g j : ZMod p → α) (hcap : Capped A B C)
    (href : ∀ x y z, f x + g y = j z → x+y = z) :
    ∀ t ∈ B.image g, ((A.image f).filter fun a => a+t ∈ C.image j).card ≤ 1 := by
  intro t ht
  rcases mem_image.mp ht with ⟨y, hy, rfl⟩
  have hsub : ((A.image f).filter fun a => a+g y ∈ C.image j) ⊆
      (A.filter fun x => x+y ∈ C).image f := by
    intro a ha
    rcases mem_filter.mp ha with ⟨h₁,h₂⟩
    rcases mem_image.mp h₁ with ⟨x,hx,rfl⟩
    rcases mem_image.mp h₂ with ⟨z,hz,hj⟩
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, by rwa [href x y z hj.symm]⟩, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (hcap y hy))

lemma push_marks (A B C : Finset (ZMod p)) (f g j : ZMod p → ℕ)
    (href : ∀ x y z, f x + g y = j z → x+y = z) :
    (crossings (A.image f) (B.image g) (C.image j)).card ≤ (marks A B C).card := by
  have hsub : crossings (A.image f) (B.image g) (C.image j) ⊆
      (marks A B C).image (fun w => (f w.1, g w.2)) := by
    rintro ⟨a,b⟩ h
    rcases mem_filter.mp h with ⟨hab,hs⟩
    rcases mem_product.mp hab with ⟨ha,hb⟩
    change a ∈ A.image f at ha
    change b ∈ B.image g at hb
    rcases mem_image.mp ha with ⟨x,hx,rfl⟩
    rcases mem_image.mp hb with ⟨y,hy,rfl⟩
    rcases mem_image.mp hs with ⟨z,hz,hj⟩
    have he : x+y ∈ C := by rwa [href x y z hj.symm]
    exact mem_image.mpr ⟨(x,y), mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩, he⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

def aff (r u x : ZMod p) := r*x+u
def coord (r u x : ZMod p) := (aff r u x).val
def coords (A : Finset (ZMod p)) (r u : ZMod p) := A.image (coord r u)

variable [Fact p.Prime]

lemma aff_injective (hr : r ≠ 0) (u : ZMod p) : Function.Injective (aff r u) := by
  intro x y h
  exact mul_left_cancel₀ hr (add_right_cancel h)

lemma coord_injective (hr : r ≠ 0) (u : ZMod p) : Function.Injective (coord r u) :=
  fun _ _ h => aff_injective hr u (ZMod.val_injective p h)

lemma coords_card (A : Finset (ZMod p)) (hr : r ≠ 0) (u : ZMod p) :
    (coords A r u).card = A.card := card_image_of_injective _ (coord_injective hr u)

lemma coords_lt (A : Finset (ZMod p)) (r u : ZMod p) :
    ∀ i ∈ coords A r u, i < p := by
  intro i hi
  rcases mem_image.mp hi with ⟨x, _, rfl⟩
  exact ZMod.val_lt _

lemma aff_add (r u v x y : ZMod p) :
    aff r (u+v) (x+y) = aff r u x + aff r v y := by
  unfold aff
  ring

lemma aff_reflect (hr : r ≠ 0) (u v : ZMod p) :
    ∀ x y z, aff r u x + aff r v y = aff r (u+v) z → x+y = z := by
  intro x y z he
  apply aff_injective hr (u+v)
  rwa [aff_add]

lemma coord_reflect (hr : r ≠ 0) (u v : ZMod p) :
    ∀ x y z, coord r u x + coord r v y = coord r (u+v) z → x+y = z := by
  intro x y z he
  apply aff_reflect hr u v
  simpa only [coord, Nat.cast_add, ZMod.natCast_zmod_val] using
    congrArg (fun n : ℕ => (n : ZMod p)) he

lemma coord_add {x y : ZMod p} (h : coord r u x + coord r v y < p) :
    coord r (u+v) (x+y) = coord r u x + coord r v y := by
  unfold coord at *
  rw [aff_add]
  exact ZMod.val_add_of_lt h

lemma coords_add_card (hr : r ≠ 0)
    (ha : ∀ x ∈ A, coord r u x ≤ l) (hb : ∀ y ∈ B, coord r v y ≤ L)
    (hl : l+L < p) :
    (coords A r u + coords B r v).card = (A+B).card := by
  have heq : coords A r u + coords B r v = coords (A+B) r (u+v) := by
    ext z
    constructor
    · intro h
      rcases mem_add.mp h with ⟨a, ha', b, hb', rfl⟩
      rcases mem_image.mp ha' with ⟨x, hx, rfl⟩
      rcases mem_image.mp hb' with ⟨y, hy, rfl⟩
      exact mem_image.mpr ⟨x+y, mem_add.mpr ⟨x,hx,y,hy,rfl⟩,
        coord_add ((Nat.add_le_add (ha x hx) (hb y hy)).trans_lt hl)⟩
    · intro h
      rcases mem_image.mp h with ⟨w, hw, rfl⟩
      rcases mem_add.mp hw with ⟨x,hx,y,hy,rfl⟩
      exact mem_add.mpr ⟨coord r u x, mem_image_of_mem _ hx, coord r v y, mem_image_of_mem _ hy,
        (coord_add ((Nat.add_le_add (ha x hx) (hb y hy)).trans_lt hl)).symm⟩
  rw [heq, coords_card _ hr]

lemma lifted_holes (hcap : Capped A B C)
    (hb : 4 ≤ B.card) (hba : B.card ≤ A.card) (hc : B.card+4 ≤ C.card)
    (hsum : A.card+B.card+C.card = p+4) (hr : r ≠ 0) (u : ZMod p)
    (hL : L < p) (hy : Span (coords B r v) L) : B.card+1 ≤ L := by
  let X := A.image (aff r u)
  let Y := B.image (aff r v)
  let Z := C.image (aff r (u+v))
  have hx : X.card = A.card := card_image_of_injective _ (aff_injective hr _)
  have hy' : Y.card = B.card := card_image_of_injective _ (aff_injective hr _)
  have hz : Z.card = C.card := card_image_of_injective _ (aff_injective hr _)
  have hcap' : Capped X Y Z := push_cap _ _ _ hcap (aff_reflect hr u v)
  have hcast : ∀ i ∈ coords B r v, (i : ZMod p) ∈ Y := by
    intro i hi
    rcases mem_image.mp hi with ⟨y, hy₀, rfl⟩
    rw [coord, ZMod.natCast_zmod_val]
    exact mem_image_of_mem _ hy₀
  have h0 : (0 : ZMod p) ∈ Y := by simpa only [Nat.cast_zero] using hcast 0 hy.left
  have hspan : ∀ y ∈ Y, y.val ≤ L := by
    intro y hy₀
    rcases mem_image.mp hy₀ with ⟨t,ht,rfl⟩
    exact hy.bound _ (mem_image_of_mem _ ht)
  rw [← hy']
  exact columns_two_holes X Y Z hcap' (by omega) (by omega) (by omega) (by omega)
    L hL h0 (hcast L hy.right) hspan

end Ouyang.Obstruction

open Finset
open scoped Pointwise

namespace Ouyang.Obstruction

variable {p : ℕ} [Fact p.Prime]
variable {A B C X : Finset (ZMod p)} {r u v : ZMod p} {l L : ℕ}

lemma rescale_coord {x : ZMod p} {d a i : ℕ} (hd : (d : ZMod p) ≠ 0) (hi : i < p)
    (hx : coord r u x = a + d*i) :
    coord ((d : ZMod p)⁻¹*r) ((d : ZMod p)⁻¹*(u-a)) x = i := by
  have he : r*x+u = (a : ZMod p) + d*(i : ZMod p) := by
    simpa only [coord, aff, ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_mul] using
      congrArg (fun j : ℕ => (j : ZMod p)) hx
  have hs : aff ((d : ZMod p)⁻¹*r) ((d : ZMod p)⁻¹*(u-a)) x = (i : ZMod p) := by
    calc
      _ = (d : ZMod p)⁻¹ * (r*x + u - a) := by unfold aff; ring
      _ = (i : ZMod p) := by rw [he, add_sub_cancel_left, inv_mul_cancel_left₀ hd]
  rw [coord, hs, ZMod.val_natCast_of_lt hi]

lemma rescale_span {d a m : ℕ} (hd : (d : ZMod p) ≠ 0) (hm : m < p)
    (h0 : a ∈ coords A r u) (hend : a+d*m ∈ coords A r u)
    (hp : ∀ x ∈ coords A r u, ∃ i ≤ m, x = a + d*i) :
    Span (coords A ((d : ZMod p)⁻¹*r) ((d : ZMod p)⁻¹*(u-a))) m := by
  refine ⟨?_, ?_, ?_⟩
  · rcases mem_image.mp h0 with ⟨x,hx,he⟩
    have hzero : coord r u x = a+d*0 := by simpa only [mul_zero, add_zero] using he
    exact mem_image.mpr ⟨x, hx, rescale_coord hd (by omega) hzero⟩
  · rcases mem_image.mp hend with ⟨x,hx,he⟩
    exact mem_image.mpr ⟨x, hx, rescale_coord hd hm he⟩
  · intro j hj
    rcases mem_image.mp hj with ⟨x,hx,rfl⟩
    obtain ⟨i,hi,he⟩ := hp (coord r u x) (mem_image_of_mem _ hx)
    rwa [rescale_coord hd (hi.trans_lt hm) he]

/-- Divide out the common positive step obtained from the integer inverse theorem. -/
lemma normalize (hr : r ≠ 0) (hl : l+L < p)
    (hx : ∀ x ∈ X, coord r u x ≤ l) (hy : ∀ y ∈ B, coord r v y ≤ L)
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ B.card) (hsmall : (X+B).card + 4 ≤ X.card+B.card+min X.card B.card) :
    ∃ (s a b : ZMod p) (m n : ℕ), s ≠ 0 ∧ m+n < p ∧
      Span (coords X s a) m ∧ Span (coords B s b) n ∧
      m+B.card ≤ (X+B).card ∧ n+X.card ≤ (X+B).card := by
  let U := coords X r u
  let V := coords B r v
  have hu : U.card = X.card := coords_card X hr u
  have hv : V.card = B.card := coords_card B hr v
  have hadd : (U+V).card = (X+B).card := coords_add_card hr hx hy hl
  have hU : ∀ i ∈ U, i ≤ l := by
    intro i hi
    rcases mem_image.mp hi with ⟨x,hx',rfl⟩
    exact hx x hx'
  have hV : ∀ j ∈ V, j ≤ L := by
    intro j hj
    rcases mem_image.mp hj with ⟨y,hy',rfl⟩
    exact hy y hy'
  obtain ⟨d, a, b, m, n, hd, hdl, hml, hnL, hm, hn, ha, ham, hb, hbn, hpa, hpb⟩ :=
    integer_progressions U V l L (by omega) (by omega) hU hV (by rwa [hu, hv, hadd])
  have hd' : (d : ZMod p) ≠ 0 := by
    intro h
    have h' := ZMod.val_natCast_of_lt (show d < p by omega)
    rw [h, ZMod.val_zero] at h'
    omega
  refine ⟨(d : ZMod p)⁻¹*r, (d : ZMod p)⁻¹*(u-a), (d : ZMod p)⁻¹*(v-b), m, n,
    mul_ne_zero (inv_ne_zero hd') hr, by omega, ?_, ?_, by omega, by omega⟩
  · exact rescale_span hd' (by omega) ha ham hpa
  · exact rescale_span hd' (by omega) hb hbn hpb

set_option maxHeartbeats 800000 in
lemma no_normalized (hcap : Capped A B C) (hb : 4 ≤ B.card) (hba : B.card ≤ A.card)
    (hac : A.card ≤ C.card) (hc : B.card+4 ≤ C.card) (hsum : A.card+B.card+C.card = p+4)
    (hr : r ≠ 0) (hl : l+L < p)
    (hx : Span (coords (regular A B C) r u) l) (hy : Span (coords B r v) L)
    (hm : l+B.card ≤ (regular A B C+B).card)
    (hn : L+(regular A B C).card ≤ (regular A B C+B).card) : False := by
  let U := coords A r u
  let V := coords B r v
  let W := coords C r (u+v)
  let R := coords (regular A B C) r u
  have hu : U.card = A.card := coords_card A hr u
  have hv : V.card = B.card := coords_card B hr v
  have hw : W.card = C.card := coords_card C hr (u+v)
  have hr' : R.card = (regular A B C).card := coords_card _ hr u
  have hsub : R ⊆ U := image_mono (coord r u) (regular_sub A B C)
  have hcap' : NatCap U V W := push_cap _ _ _ hcap (coord_reflect hr u v)
  have hrow : NatCap V R W := by
    have h := push_cap _ _ _ (regular_rows A B C) (coord_reflect hr v u)
    rw [add_comm v u] at h
    exact h
  have hbad : (crossings R V W).card + 2*(U.card-R.card) ≤ V.card := by
    have hle := push_marks (regular A B C) B C _ _ _ (coord_reflect hr u v)
    rw [hu, hr', hv]
    exact (Nat.add_le_add_right hle _).trans (regular_marks hcap)
  have hadd : (R+V).card = (regular A B C+B).card :=
    coords_add_card hr (fun x h => hx.bound _ (mem_image_of_mem _ h))
      (fun y h => hy.bound _ (mem_image_of_mem _ h)) hl
  have hholes := lifted_holes hcap hb hba hc hsum hr u (by omega) hy
  exact no_nat (A := U) (B := V) (C := W) (X := R)
    (coords_lt A r u) (coords_lt C r (u+v)) hsub hx hy hl hcap' hrow hbad
    (by rwa [hv]) (by rwa [hv, hu]) (by rwa [hu, hw]) (by rwa [hv, hw])
    (by rwa [hu, hv, hw]) (by rwa [hv]) (by rwa [hv, hadd]) (by rwa [hr', hadd])

end Ouyang.Obstruction

namespace Ouyang

open Obstruction

/-- No simultaneous short lift of the columns and rows with at most one actual crossing. -/
theorem no_jointLift {p : ℕ} [Fact p.Prime] (A B C : Finset (ZMod p))
    (hcap : Capped A B C) (hb : 4 ≤ B.card) (hba : B.card ≤ A.card)
    (hac : A.card ≤ C.card) (hc : B.card+4 ≤ C.card) (hsum : A.card+B.card+C.card = p+4) :
    ¬ JointLift A B C := by
  rintro ⟨r, hr, u, v, l, L, hl, hcols, hrows⟩
  have hx : ∀ x ∈ regular A B C, coord r v x ≤ l := by
    intro x h
    rcases mem_filter.mp h with ⟨hxA, hreg⟩
    exact hrows x hxA hreg
  have hy : ∀ y ∈ B, coord r u y ≤ L := hcols
  obtain ⟨hreg, hsmall⟩ := core_size hcap hb hba hsum
  obtain ⟨s, a, b, m, n, hs, hmn, ha, hb', hm, hn⟩ :=
    normalize hr hl hx hy hreg (by omega) hsmall
  exact no_normalized hcap hb hba hac hc hsum hs hmn ha hb' hm hn

end Ouyang

end ObstructionSupport

open Finset
open scoped Pointwise

namespace Ouyang

variable {p : ℕ} [Fact p.Prime]

/-- Pair large values of R with small ones on any strict superlevel set off the origin.
The sumset inequality implies Hall's condition. -/
theorem ball_average (R : ZMod p → ℝ) (h0 : R 0 = 1) (hneg : ∃ x, R x < 0)
    (hadd : ∀ x y, R x + R y ≤ 1 + R (x + y)) (t : ℝ) (ht : 0 ≤ t) :
    let U := (univ.erase (0 : ZMod p)).filter (fun d => t < R d)
    2 * ∑ d ∈ U, R d ≤ (1 + t) * U.card := by
  classical
  intro U
  have hU (x : ZMod p) : x ∈ U ↔ x ≠ 0 ∧ t < R x := by simp [U]
  have hzero : 0 ∉ U := by simp [hU]
  have hsmall : (insert 0 U).card < p := by
    obtain ⟨d, hd⟩ := hneg
    have hne : d ≠ 0 := fun e => by rw [e, h0] at hd; linarith
    have hd' : d ∉ insert 0 U :=
      fun h => (mem_insert.mp h).elim hne (fun hu => (ht.trans ((hU d).mp hu).2.le).not_gt hd)
    have hs : insert 0 U ⊂ univ := ⟨subset_univ _, fun h => hd' (h (mem_univ _))⟩
    simpa only [card_univ, ZMod.card] using card_lt_card hs
  let pairs (x : U) := U.filter (fun y => R x + R y ≤ 1 + t)
  have hall (S : Finset U) : S.card ≤ (S.biUnion pairs).card := by
    let X := S.image (fun x : U => (x : ZMod p))
    let Y := U \ S.biUnion pairs
    have hx : X ⊆ U := image_subset_iff.mpr (fun i _ => i.property)
    have hy : Y ⊆ U := sdiff_subset
    have hsum : (insert 0 X) + (insert 0 Y) ⊆ insert 0 U := by
      intro z hz
      obtain ⟨x, h1, y, h2, rfl⟩ := mem_add.mp hz
      rcases mem_insert.mp h1 with rfl | h1
      · rw [zero_add]
        exact insert_subset_insert 0 hy h2
      rcases mem_insert.mp h2 with rfl | h2
      · rw [add_zero]
        exact mem_insert_of_mem (hx h1)
      by_cases hxy : x + y = 0
      · rw [hxy]
        exact mem_insert_self _ _
      refine mem_insert_of_mem ((hU _).mpr ⟨hxy, ?_⟩)
      have hbig : ¬ R x + R y ≤ 1 + t := by
        intro h
        obtain ⟨i, hi, rfl⟩ := mem_image.mp h1
        exact (mem_sdiff.mp h2).2 (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hy h2, h⟩⟩)
      linarith only [hadd x y, hbig]
    have hcd := (ZMod.cauchy_davenport (Fact.out : p.Prime)
      (insert_nonempty 0 X) (insert_nonempty 0 Y)).trans (card_le_card hsum)
    have hs : S.biUnion pairs ⊆ U := by
      intro y h
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hi).1
    have hx' : X.card = S.card := card_image_of_injective _ Subtype.val_injective
    have hy' : Y.card = U.card - (S.biUnion pairs).card := card_sdiff_of_subset hs
    rw [card_insert_of_notMem (fun h => hzero (hx h)),
      card_insert_of_notMem (fun h => hzero (hy h)), hx', hy'] at hcd
    rw [card_insert_of_notMem hzero] at hsmall hcd
    omega
  obtain ⟨f, hf, hpairs⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' pairs).mp hall
  have himg : U.attach.image f = U := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr fun i _ => (mem_filter.mp (hpairs i)).1
    · rw [card_image_of_injective _ hf, card_attach]
  have hsum : ∑ i ∈ U.attach, R (f i) = ∑ d ∈ U, R d := by
    calc
      _ = ∑ d ∈ U.attach.image f, R d := (sum_image hf.injOn).symm
      _ = _ := by rw [himg]
  have h := sum_le_card_nsmul U.attach (fun i => R i + R (f i)) (1 + t)
    (fun i _ => (mem_filter.mp (hpairs i)).2)
  rw [sum_add_distrib, sum_attach, hsum, card_attach, nsmul_eq_mul] at h
  linarith only [h]

private lemma power_step (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (j : ℕ) :
    (j + 1 : ℝ) * a * (b ^ j - a ^ j) ≤ j * (b ^ (j + 1) - a ^ (j + 1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hb := ha.trans hab
    have h : 0 ≤ ((j : ℝ) + 1) * b ^ j * (b - a)^2 := by positivity
    push_cast
    simp only [pow_succ] at ih ⊢
    linear_combination a * ih + h

private def weightDiff (j : ℕ) (t x : ℝ) : ℝ :=
  (j + 2 : ℝ) * x ^ (j + 1) - (j + 1 : ℝ) * x ^ j -
    (j + 1 : ℝ) * t ^ j * (2 * x - 1) + j * t ^ (j + 1)

private lemma tail_moment {ι : Type*} (f : ι → ℝ) (j : ℕ) (s : Finset ι)
    (t : ℝ) (ht : 0 ≤ t) (hs : ∀ i ∈ s, t < f i)
    (hmean : ∀ u ≥ t, 2 * ∑ i ∈ s.filter (fun i => u < f i), f i ≤
      (1 + u) * (s.filter (fun i => u < f i)).card) :
    ∑ i ∈ s, weightDiff j t (f i) ≤ 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨x, hx, hmin⟩ := exists_min_image s f hne
    have hxt := (hs x hx).le
    have hxp := ht.trans hxt
    let S := s.filter (fun i => f x < f i)
    have hS : S ⊂ s := filter_ssubset.mpr ⟨x, hx, lt_irrefl _⟩
    have hsmall : ∑ i ∈ s, weightDiff j (f x) (f i) ≤ 0 := by
      have heq : ∑ i ∈ S, weightDiff j (f x) (f i) = ∑ i ∈ s, weightDiff j (f x) (f i) := by
        apply sum_subset hS.1
        intro i hi hn
        have hie : f x = f i := (hmin i hi).antisymm
          (le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi, h⟩)))
        rw [← hie, weightDiff]
        ring
      rw [← heq]
      apply ih S hS (f x) hxp (fun i hi => (mem_filter.mp hi).2)
      intro u hu
      have hfilters : S.filter (fun i => u < f i) = s.filter (fun i => u < f i) := by
        ext i
        simp only [S, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hu.trans_lt h.2⟩, h.2⟩⟩
      rw [hfilters]
      exact hmean u (hxt.trans hu)
    have hbase := hmean t le_rfl
    rw [filter_true_of_mem hs] at hbase
    have hcoef : 0 ≤ ((j : ℝ) + 1) * (f x ^ j - t ^ j) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ ht hxt _))
    have hp := mul_le_mul_of_nonneg_right (power_step t (f x) ht hxt j)
      (Nat.cast_nonneg (α := ℝ) s.card)
    have hm := mul_le_mul_of_nonneg_left hbase hcoef
    refine le_trans ?_ hsmall
    simp only [weightDiff, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    linarith only [hp, hm]

/-- A discrete moment estimate. On the positive part off zero, the normalized moments
(j+1) times the sum of the jth powers decrease. -/
theorem ball_moment (R : ZMod p → ℝ) (h0 : R 0 = 1) (hneg : ∃ x, R x < 0)
    (hadd : ∀ x y, R x + R y ≤ 1 + R (x + y)) (j : ℕ) :
    let U := (univ.erase (0 : ZMod p)).filter (fun d => 0 < R d)
    (j + 2 : ℝ) * ∑ d ∈ U, (R d)^(j+1) ≤ (j + 1 : ℝ) * ∑ d ∈ U, (R d)^j := by
  intro U
  rcases j with _ | j
  · simpa [U] using ball_average R h0 hneg hadd 0 le_rfl
  have htail : ∀ t ≥ (0 : ℝ), 2 * ∑ i ∈ U.filter (fun i => t < R i), R i ≤
      (1 + t) * (U.filter (fun i => t < R i)).card := by
    intro t ht
    have hflt : U.filter (fun i => t < R i) = (univ.erase (0 : ZMod p)).filter (fun i => t < R i) := by
      ext i
      simp only [U, mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ht.trans_lt h.2⟩, h.2⟩⟩
    rw [hflt]
    exact ball_average R h0 hneg hadd t ht
  have h := tail_moment R (j+1) U 0 le_rfl (fun i hi => (mem_filter.mp hi).2) htail
  simpa only [weightDiff, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_zero, add_zero,
    sum_sub_distrib, ← mul_sum, sub_nonpos] using h

end Ouyang

namespace Ouyang

def quad (e β ρ r : ℝ) : ℝ := e - β*r + ρ*r^2

/-- Analytic information needed after the Fourier estimate. -/
structure Signals {p : ℕ} [Fact p.Prime] (R P : ZMod p → ℝ)
    (E z s e β ρ : ℝ) : Prop where
  r0 : R 0 = 1
  rsum : ∑ d, R d = 0
  low : ∀ d, -E ≤ R d
  add : ∀ d t, R d + R t ≤ 1 + R (d + t)
  variance : (p : ℝ)*s ≤ ∑ d, (R d)^2
  moment : ∀ j : ℕ, 0 ≤ ∑ d, P d * (R d)^j
  cap : ∀ d, |P d| ≤ z
  triple : ∀ d t, -3*z ≤ 2*(P d + P t + P (d+t))
  curve : ∀ d, P d ≤ quad e β ρ (R d)
  convex : 0 ≤ ρ

structure Gap (z e β ρ l h : ℝ) : Prop where
  pos : 0 < l
  lt : l < h
  one : h < 1
  left : quad e β ρ l + z < 0
  right : quad e β ρ h + z < 0
  endpts : 1 + l < 2*h ∨
    (2*(quad e β ρ h + quad e β ρ (1+l-h) + quad e β ρ l) + 3*z < 0 ∧
     2*(2*quad e β ρ h + quad e β ρ (2*h-1)) + 3*z < 0)

def lineCost (E z s I θ x v : ℝ) : ℝ :=
  θ*(E*x-s)+E*v + I*((1+E)*z+θ*(1-s+E-x)-v)

structure LineCut (E z s e β ρ I l H θ : ℝ) : Prop where
  ine : I < E
  lo : H ≤ l
  th : 0 ≤ θ
  first : lineCost E z s I θ l (quad e β ρ l) < 0
  second : lineCost E z s I θ H z < 0
  third : lineCost E z s I θ H (quad e β ρ H) < 0

def poly4 (x0 x1 x2 x3 x4 r : ℝ) : ℝ :=
  x0 + x1*r + x2*r^2 + x3*r^3 + x4*r^4

def prefixes (x0 x1 x2 x3 x4 : ℝ) : Prop :=
  x0 < 0 ∧ x0+x1/2 < 0 ∧ x0+x1/2+x2/3 < 0 ∧ x0+x1/2+x2/3+x3/4 < 0 ∧
  x0+x1/2+x2/3+x3/4+x4/5 < 0

def GrowthCut (E z s e β ρ I q a θ L : ℝ) : Prop :=
  let j := I*(z*(1+q+a)+θ*(1-s)+L)-θ*s
  let c0 := j+q*e
  let c1 := L+a*e-q*β
  let c2 := θ+e-a*β+q*ρ
  let c3 := a*ρ-β
  0 ≤ q ∧ 0 ≤ a ∧ 0 ≤ θ ∧ prefixes c0 c1 c2 c3 ρ ∧
    (∀ r : ℝ, -E ≤ r → r ≤ 0 → poly4 c0 c1 c2 c3 ρ r < 0) ∧
    (∀ r : ℝ, -E ≤ r → r ≤ 0 → poly4 (j-q*z) (L-a*z) (θ-z) 0 0 r < 0)

end Ouyang

section OuyangScalarTests

open Finset
open scoped Pointwise
namespace Ouyang

variable {p : ℕ} [Fact p.Prime] {R P : ZMod p → ℝ}
    {E z s e β ρ l h : ℝ}

lemma Signals.negative_value (m : Signals R P E z s e β ρ) : ∃ d, R d < 0 := by
  by_contra! h
  have ht := (sum_eq_zero_iff_of_nonneg (fun d _ => h d)).mp m.rsum 0 (mem_univ _)
  rw [m.r0] at ht
  exact one_ne_zero ht

namespace Scalar

/-- A convex quadratic on an interval is bounded by the larger endpoint value. -/
lemma quad_endpoints {a x b : ℝ} (hρ : 0 ≤ ρ) (ha : a ≤ x) (hb : x ≤ b) :
    quad e β ρ x ≤ max (quad e β ρ a) (quad e β ρ b) := by
  rcases le_total (ρ * (a+x)) β with ht | ht
  · refine le_trans ?_ (le_max_left _ _)
    have hw := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht)
    unfold quad
    linear_combination hw
  · refine le_trans ?_ (le_max_right _ _)
    have hu := ht.trans (mul_le_mul_of_nonneg_left (show a+x ≤ x+b by linarith) hρ)
    have hw := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)
    unfold quad
    linear_combination hw

set_option maxHeartbeats 600000 in
/-- Deviations from the two high and one low endpoints form a simplex.
Multiplication by its width allows an explicit bound by the vertex tests. -/
lemma simplex {a b c : ℝ} (hg : Gap z e β ρ l h) (hz : 0 ≤ z) (hρ : 0 ≤ ρ)
    (ha : h < a) (hb : h < b) (hc : c < l) (hs : a+b ≤ 1+c) :
    2*(quad e β ρ a + quad e β ρ b + quad e β ρ c) + 3*z < 0 := by
  rcases hg.endpts with ht | ⟨ht, hu⟩
  · linarith only [ha, hb, hc, hs, ht]
  let D := 1+l-2*h
  have hD : 0 < D := by dsimp only [D]; linarith only [ha, hb, hc, hs]
  have hsum : (a-h)+(b-h)+(l-c) ≤ D := by dsimp only [D]; linarith only [hs]
  have hbase : 2*(2*quad e β ρ h + quad e β ρ l) + 3*z ≤ 0 := by
    linarith only [hg.left, hg.right, hz]
  have h0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hsum) hbase
  have h1 := mul_neg_of_pos_of_neg (add_pos (sub_pos.mpr ha) (sub_pos.mpr hb)) ht
  have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.le) hu.le
  have hv : 0 ≤ D * ρ * ((a-h)*(D-(a-h)) + (b-h)*(D-(b-h)) + (l-c)*(D-(l-c))) := by
    refine mul_nonneg (mul_nonneg hD.le hρ) (add_nonneg (add_nonneg ?_ ?_) ?_)
    · exact mul_nonneg (sub_nonneg.mpr ha.le) (by linarith only [hsum, hb, hc])
    · exact mul_nonneg (sub_nonneg.mpr hb.le) (by linarith only [hsum, ha, hc])
    · exact mul_nonneg (sub_nonneg.mpr hc.le) (by linarith only [hsum, ha, hb])
  refine lt_of_mul_lt_mul_left ?_ hD.le
  dsimp only [D] at h0 hv ⊢
  unfold quad at h0 h1 h2 ⊢
  linear_combination h0 + h1 + h2 + 2*hv

end Scalar

lemma Signals.gap_alternative (m : Signals R P E z s e β ρ) (hg : Gap z e β ρ l h)
    (d : ZMod p) : R d < l ∨ h < R d := by
  by_contra! hbad
  have ht := (m.curve d).trans (Scalar.quad_endpoints m.convex hbad.1 hbad.2)
  have hu := (abs_le.mp (m.cap d)).1
  have hv : max (quad e β ρ l) (quad e β ρ h) < -z :=
    max_lt (by linarith only [hg.left]) (by linarith only [hg.right])
  exact (hu.trans ht).not_gt hv

/-- The high values are closed under addition. A proper such set in prime order
cannot contain a nonzero element, by Cauchy–Davenport. -/
lemma Signals.below_gap (m : Signals R P E z s e β ρ) (hg : Gap z e β ρ l h)
    (d : ZMod p) (hd : d ≠ 0) : R d < l := by
  refine (m.gap_alternative hg d).resolve_right ?_
  intro hhigh
  let U := univ.filter fun x => h < R x
  have hU (x : ZMod p) : x ∈ U ↔ h < R x := by simp [U]
  have h0 : 0 ∈ U := (hU 0).mpr (m.r0.symm ▸ hg.one)
  have hbig : 1 < U.card := one_lt_card.mpr ⟨d, (hU d).mpr hhigh, 0, h0, hd⟩
  have hsmall : U.card < p := by
    obtain ⟨x, hx⟩ := m.negative_value
    have hx' : x ∉ U := fun hxU =>
      hx.not_ge (hg.pos.le.trans (hg.lt.le.trans ((hU x).mp hxU).le))
    have hs : U ⊂ univ := ⟨subset_univ _, fun ht => hx' (ht (mem_univ _))⟩
    simpa only [card_univ, ZMod.card] using card_lt_card hs
  have hz : 0 ≤ z := (abs_nonneg (P 0)).trans (m.cap 0)
  have hsub : U + U ⊆ U := by
    intro w hw
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hw
    refine (hU _).mpr ((m.gap_alternative hg _).resolve_left ?_)
    intro hxy
    have ht := Scalar.simplex hg hz m.convex ((hU x).mp hx) ((hU y).mp hy) hxy (m.add x y)
    linarith only [ht, m.triple x y, m.curve x, m.curve y, m.curve (x+y)]
  have hne : U.Nonempty := ⟨0, h0⟩
  have hn := (ZMod.cauchy_davenport (Fact.out : p.Prime) hne hne).trans (card_le_card hsub)
  omega

end Ouyang

open Finset
namespace Ouyang

variable {p : ℕ} [Fact p.Prime] {R P : ZMod p → ℝ}
    {E z s e β ρ : ℝ}

namespace Scalar

def score (b a q θ L j r y : ℝ) : ℝ :=
  b*y + a*(y*r) + q*(y*r^2) + θ*r^2 + L*r + j

end Scalar

open Scalar

/-- Remove the origin and spread its upper bound over the other frequencies.
The first three mixed moments and the variance keep the remaining sum nonnegative. -/
lemma Signals.off_sum (m : Signals R P E z s e β ρ)
    {b a q θ L j : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hq : 0 ≤ q) (ht : 0 ≤ θ)
    (hj : j = (1 / ((p:ℝ)-1))*(z*(b+a+q)+θ*(1-s)+L)-θ*s) :
    0 ≤ ∑ d ∈ univ.erase (0 : ZMod p), score b a q θ L j (R d) (P d) := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hj' : ((p:ℝ)-1) * (j+θ*s) = z*(b+a+q)+θ*(1-s)+L := by
    rw [hj, sub_add_cancel, ← mul_assoc, mul_one_div_cancel (sub_pos.mpr hp).ne', one_mul]
  let f (d : ZMod p) := score b a q θ L j (R d) (P d)
  have ho : f 0 = b*P 0 + a*P 0 + q*P 0 + θ + L + j := by simp [f, score, m.r0]
  have hs : (∑ d ∈ univ.erase (0 : ZMod p), f d) +
      (b*P 0 + a*P 0 + q*P 0 + θ + L + j) =
      b*(∑ d, P d) + a*(∑ d, P d * R d) + q*(∑ d, P d * (R d)^2) +
      θ*(∑ d, (R d)^2) + (p : ℝ)*j := by
    rw [← ho, sum_erase_add _ _ (mem_univ _)]
    simp only [f, score, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,
      ZMod.card, m.rsum, mul_zero, add_zero]
  have h0 : 0 ≤ ∑ d, P d := by simpa only [pow_zero, mul_one] using m.moment 0
  have h1 : 0 ≤ ∑ d, P d * R d := by simpa only [pow_one] using m.moment 1
  have hc := mul_le_mul_of_nonneg_right (abs_le.mp (m.cap 0)).2
    (show 0 ≤ b+a+q by positivity)
  have hv := mul_le_mul_of_nonneg_left m.variance ht
  change 0 ≤ ∑ d ∈ univ.erase (0 : ZMod p), f d
  linear_combination mul_nonneg hb h0 + mul_nonneg ha h1 + mul_nonneg hq (m.moment 2) +
    hv + hc - hs - hj'

end Ouyang

open Finset
namespace Ouyang

variable {p : ℕ} [Fact p.Prime] {R P : ZMod p → ℝ}
    {E z s e β ρ l h H θ q a L : ℝ}

/-- Off zero the signal is between minus E and l, so its square has an affine
majorant. The contribution at zero is accounted for separately. -/
theorem Signals.by_variance (m : Signals R P E z s e β ρ)
    (hg : Gap z e β ρ l h) (hv : l*E+(1+E)*(1-l)/(p:ℝ)<s) : False := by
  let j := 1/((p:ℝ)-1)*(1-s+(E-l))-s
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hj : l*E+j < 0 := by
    have hp' : 0 < (p : ℝ) := by linarith only [hp]
    have hu := (div_lt_iff₀ hp').mp
      (show (1+E)*(1-l)/(p:ℝ) < s-l*E by linarith only [hv])
    have he : ((p:ℝ)-1)*(j+s) = 1-s+(E-l) := by
      dsimp only [j]
      rw [sub_add_cancel, ← mul_assoc, mul_one_div_cancel (sub_pos.mpr hp).ne', one_mul]
    refine lt_of_mul_lt_mul_left ?_ (sub_pos.mpr hp).le
    linear_combination hu + he
  have ht := m.off_sum (b := 0) (a := 0) (q := 0) (θ := 1) (L := E-l) (j := j)
    le_rfl le_rfl le_rfl zero_le_one (by simp [j])
  refine ht.not_gt (sum_neg ?_ ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩)
  intro d hd
  have hu := m.below_gap hg d (mem_erase.mp hd).1
  have hw := mul_nonneg (show 0 ≤ R d+E by linarith only [m.low d]) (sub_nonneg.mpr hu.le)
  unfold Scalar.score
  linear_combination hj + hw

namespace Scalar

/-- The least of three allowable intercepts realizes one of the strict tests. -/
lemma line_choice {I : ℝ} (hc : LineCut E z s e β ρ I l H θ) :
    ∃ L : ℝ, L ≤ θ*(E-l)-quad e β ρ l ∧ L ≤ θ*(E-H)-z ∧ L ≤ θ*(E-H)-quad e β ρ H ∧
      θ*E^2-L*E + (I*(z*(E+1+0)+θ*(1-s)+L)-θ*s) < 0 := by
  let T (x v : ℝ) := θ*(E-x)-v
  let t0 := T l (quad e β ρ l)
  let t1 := T H z
  let t2 := T H (quad e β ρ H)
  have he (x v : ℝ) : θ*E^2-T x v*E + (I*(z*(E+1+0)+θ*(1-s)+T x v)-θ*s) =
      lineCost E z s I θ x v := by
    unfold T lineCost
    ring
  refine ⟨min t0 (min t1 t2), min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  rcases min_choice t0 (min t1 t2) with ht | ht
  · rw [ht, show t0 = T l (quad e β ρ l) from rfl, he]
    exact hc.first
  rw [ht]
  rcases min_choice t1 t2 with hu | hu
  · rw [hu, show t1 = T H z from rfl, he]
    exact hc.second
  · rw [hu, show t2 = T H (quad e β ρ H) from rfl, he]
    exact hc.third

lemma line_majorant {r y : ℝ} (hρ : 0 ≤ ρ) (ht : 0 ≤ θ)
    (hp : y ≤ z) (hc : y ≤ quad e β ρ r) (hl : r ≤ l)
    (h1 : L ≤ θ*(E-l)-quad e β ρ l) (h2 : L ≤ θ*(E-H)-z)
    (h3 : L ≤ θ*(E-H)-quad e β ρ H) : y ≤ θ*(E-r)-L := by
  rcases le_total r H with hr | hr
  · linear_combination hp + h2 + mul_le_mul_of_nonneg_left hr ht
  have hu := quad_endpoints (e := e) (β := β-θ) hρ hr hl
  have hv : max (quad e (β-θ) ρ H) (quad e (β-θ) ρ l) ≤ θ*E-L := by
    unfold quad at h1 h3 ⊢
    exact max_le (by linear_combination h3) (by linear_combination h1)
  have hw := hu.trans hv
  unfold quad at hw hc
  linear_combination hw + hc

end Scalar

/-- The affine majorant is multiplied by E plus the signal, a nonnegative
factor. The quadratic and linear terms in the score then cancel. -/
theorem Signals.by_line (m : Signals R P E z s e β ρ)
    (hg : Gap z e β ρ l h)
    (hc : LineCut E z s e β ρ (1/((p:ℝ)-1)) l H θ) : False := by
  obtain ⟨L,h1,h2,h3,hcost⟩ := Scalar.line_choice hc
  obtain ⟨x,hx⟩ := m.negative_value
  have he : 0 ≤ E := by linarith only [hx, m.low x]
  let j := 1/((p:ℝ)-1)*(z*(E+1+0)+θ*(1-s)+L)-θ*s
  change θ*E^2-L*E+j < 0 at hcost
  have ht := m.off_sum (a := 1) (q := 0) (L := L) (j := j) he zero_le_one le_rfl hc.th rfl
  refine ht.not_gt (sum_neg ?_ ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩)
  intro d hd
  have hu := m.below_gap hg d (mem_erase.mp hd).1
  have hb := Scalar.line_majorant m.convex hc.th (abs_le.mp (m.cap d)).2
    (m.curve d) hu.le h1 h2 h3
  have hw := mul_le_mul_of_nonneg_right hb (show 0 ≤ E+R d by linarith only [m.low d])
  unfold Scalar.score
  linear_combination hcost + hw

end Ouyang

open Finset
namespace Ouyang
namespace Scalar

/-- Summation by parts for the five coefficients. Each prefix multiplies a
nonnegative difference of consecutive normalized moments, or the last moment. -/
lemma prefix_sum {ι : Type*} (R : ι → ℝ) (U : Finset ι) {c0 c1 c2 c3 c4 : ℝ}
    (hc : prefixes c0 c1 c2 c3 c4)
    (hm : ∀ j : ℕ, (j+2:ℝ) * ∑ d ∈ U, (R d)^(j+1) ≤
      (j+1:ℝ) * ∑ d ∈ U, (R d)^j) :
    ∑ d ∈ U, poly4 c0 c1 c2 c3 c4 (R d) ≤ 0 := by
  obtain ⟨hp0,hp1,hp2,hp3,hp4⟩ := hc
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  have h3 := hm 3
  norm_num at h0 h1 h2 h3
  have h4 : 0 ≤ ∑ d ∈ U, (R d)^4 := sum_nonneg fun _ _ => by positivity
  have w0 := mul_nonpos_of_nonpos_of_nonneg hp0.le (sub_nonneg.mpr h0)
  have w1 := mul_nonpos_of_nonpos_of_nonneg hp1.le (sub_nonneg.mpr h1)
  have w2 := mul_nonpos_of_nonpos_of_nonneg hp2.le (sub_nonneg.mpr h2)
  have w3 := mul_nonpos_of_nonpos_of_nonneg hp3.le (sub_nonneg.mpr h3)
  have w4 := mul_nonpos_of_nonpos_of_nonneg hp4.le h4
  simp only [poly4, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  linear_combination w0 + w1 + w2 + w3 + 5*w4

lemma score_poly {e β ρ r y q a : ℝ} (θ L j : ℝ)
    (hy : y ≤ quad e β ρ r) (hf : 0 ≤ q + a*r + r^2) :
    score q a 1 θ L j r y ≤ poly4 (j+q*e) (L+a*e-q*β) (θ+e-a*β+q*ρ) (a*ρ-β) ρ r := by
  unfold score poly4
  unfold quad at hy
  linear_combination mul_le_mul_of_nonneg_right hy hf

end Scalar

variable {p : ℕ} [Fact p.Prime] {R P : ZMod p → ℝ}
    {E z s e β ρ l h H θ q a L : ℝ}

open Scalar

set_option maxHeartbeats 600000 in
/-- On the positive signal use the moment inequalities. The complementary
part is nonempty and has a strictly negative contribution pointwise. -/
theorem Signals.by_growth (m : Signals R P E z s e β ρ)
    (hc : GrowthCut E z s e β ρ (1/((p:ℝ)-1)) q a θ L) : False := by
  let j := 1/((p:ℝ)-1)*(z*(1+q+a)+θ*(1-s)+L)-θ*s
  let S := univ.erase (0 : ZMod p)
  let U := S.filter (fun d => 0 < R d)
  let V := S.filter (fun d => ¬ 0 < R d)
  let f (d : ZMod p) := score q a 1 θ L j (R d) (P d)
  obtain ⟨hq,ha,ht,hc0,hc1,hc2⟩ := hc
  have hu : ∑ d ∈ U, f d ≤ 0 := by
    have hm := prefix_sum R U hc0 (ball_moment R m.r0 m.negative_value m.add)
    refine le_trans (sum_le_sum ?_) hm
    intro d hd
    have hr : 0 < R d := (mem_filter.mp hd).2
    exact score_poly θ L j (m.curve d) (by positivity)
  have hv : ∑ d ∈ V, f d < 0 := by
    obtain ⟨x, hx⟩ := m.negative_value
    have hx' : x ≠ 0 := by
      intro he
      rw [he, m.r0] at hx
      linarith only [hx]
    refine sum_neg ?_ ⟨x, mem_filter.mpr ⟨mem_erase.mpr ⟨hx', mem_univ _⟩, hx.not_gt⟩⟩
    intro d hd
    have hr : R d ≤ 0 := le_of_not_gt (mem_filter.mp hd).2
    rcases le_total 0 (q+a*R d+(R d)^2) with hf | hf
    · exact lt_of_le_of_lt (score_poly θ L j (m.curve d) hf) (hc1 _ (m.low d) hr)
    · refine lt_of_le_of_lt ?_ (hc2 _ (m.low d) hr)
      change score q a 1 θ L j (R d) (P d) ≤
        poly4 (j-q*z) (L-a*z) (θ-z) 0 0 (R d)
      unfold score poly4
      linear_combination mul_le_mul_of_nonpos_right (abs_le.mp (m.cap d)).1 hf
  have hn := m.off_sum hq ha zero_le_one ht (L := L) (j := j) (by dsimp only [j]; ring)
  change 0 ≤ ∑ d ∈ S, f d at hn
  rw [← sum_filter_add_sum_filter_not (p := fun d => 0 < R d)] at hn
  exact hn.not_gt (add_neg_of_nonpos_of_neg hu hv)

end Ouyang

end OuyangScalarTests

section OuyangTriple

open Finset

namespace Ouyang.Spectrum

/-- Expand the square of the norm of 1 + x + conj y. For characters this
is the three-point square after multiplication by a unit and conjugation. -/
lemma unit_three {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    -3 ≤ 2*(x.re+y.re+(x*y).re) := by
  have h1 : x.re*x.re + x.im*x.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hx, one_pow]
  have h2 : y.re*y.re + y.im*y.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hy, one_pow]
  rw [Complex.mul_re]
  linarith only [h1, h2, sq_nonneg (1+x.re+y.re), sq_nonneg (x.im-y.im)]

variable {p : ℕ} [NeZero p] {f a : ZMod p → ℝ}

lemma Expansion.real_sum (hf : Expansion f a) (d : ZMod p) :
    f d = ∑ r ∈ univ.erase (0 : ZMod p), a r * (wave r (-d)).re := by
  simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using congrArg Complex.re (hf d)

lemma Expansion.three (hf : Expansion f a) (ha : ∀ r, r ≠ 0 → 0 ≤ a r) (d t : ZMod p) :
    -3*f 0 ≤ 2*(f d + f t + f (d+t)) := by
  rw [← hf.at_zero, hf.real_sum d, hf.real_sum t, hf.real_sum (d+t),
    ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_le_sum fun r hr => ?_
  have h := unit_three (wave_norm r (-d)) (wave_norm r (-t))
  rw [wave_mul, show -d + -t = -(d+t) by abel] at h
  linarith only [mul_le_mul_of_nonneg_left h (ha r (mem_erase.mp hr).1)]

end Ouyang.Spectrum

end OuyangTriple

section OuyangSignalLower

open Finset

namespace Ouyang.Signal

variable {p : ℕ} {A B C : Finset (ZMod p)} {u w : ℝ}

lemma product (h : SmallTriple A B C) : p ≤ A.card*C.card := by
  have hb := h.hb
  have hba := h.hba
  have hac := h.hac
  have hs := h.hsum
  have h3 := Nat.mul_le_mul_right C.card (show 3 ≤ A.card by omega)
  omega

lemma positive (h : SmallTriple A B C) (hu : 0 < u) (hw : 0 < w) :
    0 < weightedH A B C u 1 w := by
  have hb := h.hb
  have hba := h.hba
  have hac := h.hac
  have hs := h.hsum
  have ha₀ : 0 < A.card := by omega
  have hb₀ : 0 < B.card := by omega
  have hc₀ : 0 < C.card := by omega
  have ha' : 0 < (p : ℝ)-A.card := sub_pos.mpr (by exact_mod_cast (show A.card < p by omega))
  have hb' : 0 < (p : ℝ)-B.card := sub_pos.mpr (by exact_mod_cast (show B.card < p by omega))
  have hc' : 0 < (p : ℝ)-C.card := sub_pos.mpr (by exact_mod_cast (show C.card < p by omega))
  unfold weightedH
  positivity

/-- The loss for a set or its complement can use the smaller cardinality. -/
lemma term [NeZero p] (S : Finset (ZMod p)) (d : ZMod p) {n : ℝ}
    (hn : min (S.card : ℝ) ((p : ℝ)-S.card) ≤ n) :
    (p : ℝ)*deficit S d ≤ (S.card : ℝ)*((p : ℝ)-S.card)+n^2 := by
  have hsp : S.card ≤ p := by simpa only [ZMod.card] using card_le_univ S
  have hd : (deficit S d : ℝ) ≤ (min S.card (p-S.card) : ℕ) :=
    by exact_mod_cast deficit_le_min S d
  rw [Nat.cast_min, Nat.cast_sub hsp] at hd
  have h₀ := (Nat.cast_nonneg (α := ℝ) (deficit S d)).trans hd
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p)).trans ?_
  refine le_trans ?_ (add_le_add_right (pow_le_pow_left₀ h₀ hn 2) _)
  rcases le_total (S.card : ℝ) ((p : ℝ)-S.card) with h|h
  · rw [min_eq_left h]
    exact le_of_eq (by ring)
  · rw [min_eq_right h]
    exact le_of_eq (by ring)

lemma lower [NeZero p] (hu : 0 < u) (hw : 0 < w) (hH : 0 < weightedH A B C u 1 w)
    {n : ℝ} (hn : min (C.card : ℝ) ((p : ℝ) - C.card) ≤ n) (d : ZMod p) :
    -((u*(A.card:ℝ)^2+(B.card:ℝ)^2+w*n^2)/weightedH A B C u 1 w) ≤
      weightedR A B C u 1 w d := by
  have hA := term A d (min_le_left _ _)
  have hB := term B d (min_le_left _ _)
  have hC := term C d hn
  apply le_of_mul_le_mul_right _ hH
  rw [weightedR, neg_mul, div_mul_cancel₀ _ hH.ne', sub_mul, one_mul,
    div_mul_cancel₀ _ hH.ne']
  unfold weightedH weightedD
  linarith only [mul_le_mul_of_nonneg_left hA hu.le, hB, mul_le_mul_of_nonneg_left hC hw.le]

lemma add_bound (hu : 0 < u) (hw : 0 < w) (hH : 0 < weightedH A B C u 1 w)
    (d t : ZMod p) : weightedR A B C u 1 w d + weightedR A B C u 1 w t ≤
      1 + weightedR A B C u 1 w (d+t) := by
  have h (S : Finset (ZMod p)) :
      (deficit S (d+t) : ℝ) ≤ (deficit S d : ℝ) + deficit S t :=
    by exact_mod_cast deficit_add_le S d t
  have hD : weightedD A B C u 1 w (d+t) ≤
      weightedD A B C u 1 w d + weightedD A B C u 1 w t := by
    unfold weightedD
    linarith only [mul_le_mul_of_nonneg_left (h A) hu.le, h B,
      mul_le_mul_of_nonneg_left (h C) hw.le]
  have h1 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p)) hH.le
  rw [mul_add, add_div] at h1
  unfold weightedR
  linarith only [h1]

end Ouyang.Signal

end OuyangSignalLower

namespace Ouyang.Signal

lemma pair {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (hcap : Capped A B C)
    {u w : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1) (d : ZMod p) :
    (N A B C d : ℝ)+N A B C (-d) ≤
      2*((B.card:ℝ) + 1/4 + (weightedD A B C u 1 w d + (u+w))^2/(4*(u+u*w+w))) := by
  have h₁ := N_weighted A B C d hcap u 1 w hu hw hu1 hw1
  have h₂ := N_weighted A B C (-d) hcap u 1 w hu hw hu1 hw1
  simp only [mul_one, one_mul, deficit_neg] at h₁ h₂
  rw [show weightedD A B C u 1 w d + (u+w) =
      u*((deficit A d:ℝ)+1) + deficit B d + w*((deficit C d:ℝ)+1) by unfold weightedD; ring,
    two_mul]
  exact add_le_add h₁ h₂

lemma quad_identity (κ t g F L W r : ℝ) :
    quad (t*g*(1+t/4) - 1 + L^2/(4*W*g)) (2*F*L/(4*W*g) - κ) (F^2/(4*W*g)) r =
      κ*r - 1 + (t*g*(1+t/4) + (L-F*r)^2/(4*W*g)) := by
  unfold quad
  ring

lemma affine {p a b c H D z : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) :
    H/(a*c) + 1/b*(p*b/(a*c))*z - H/(a*c)*(1-p*D/H) =
      1/b*(p*b/(a*c))*(D+z) := by
  field_simp
  ring

lemma scale {p a b c W X : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hW : 0 < W) :
    1/b*(p*b/(a*c))*(1+1/b/4) + (1/b*(p*b/(a*c))*X)^2/(4*W*(p*b/(a*c))) =
      p/(a*b*c)*(b+1/4+X^2/(4*W)) := by
  field_simp

/-- Convert the weighted shifted-count bound into a quadratic in the
normalized autocorrelation. The variable z is the shift of the deficit. -/
lemma curve {p a b c W H κ D z m n : ℝ}
    (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hW : 0 < W) (hH : 0 < H)
    (h : m+n ≤ 2*(b+1/4+(D+z)^2/(4*W))) :
    let F := H/(a*c)
    let g := p*b/(a*c)
    let t := 1/b
    let L := F + t*g*z
    κ*(1-p*D/H) - (1-p*(m+n)/(2*a*b*c)) ≤
      quad (t*g*(1+t/4)-1+L^2/(4*W*g)) (2*F*L/(4*W*g)-κ) (F^2/(4*W*g)) (1-p*D/H) := by
  dsimp only
  rw [quad_identity, affine ha hb hc hH, scale hp ha hb hc hW]
  have h1 : p*(m+n)/(2*a*b*c) ≤ p/(a*b*c)*(b+1/4+(D+z)^2/(4*W)) := by
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ p*a*b*c)]
  linarith only [h1]

end Ouyang.Signal

namespace Ouyang

/-- The Fourier and shifted-count estimates supply all ten analytic signal
conditions. The parameter n may bound either side of the complement estimate. -/
theorem signals_of_powerBound {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    {u w κ n : ℝ} (h : SmallTriple A B C) (hpow : PowerBound A B C u 1 w κ)
    (hu : 0 < u) (hu1 : u ≤ 1) (hw : 0 < w) (hw1 : w ≤ 1)
    (hn : min (C.card : ℝ) ((p : ℝ) - C.card) ≤ n) :
    let a : ℝ := A.card
    let b : ℝ := B.card
    let c : ℝ := C.card
    let H := weightedH A B C u 1 w
    let W := u + u*w + w
    let F := H/(a*c)
    let g := (p : ℝ)*b/(a*c)
    let t := 1/b
    let L := F + t*g*(u+w)
    Signals (weightedR A B C u 1 w) (weightedP A B C u 1 w κ)
      ((u*a^2 + b^2 + w*n^2)/H) (κ - 1 + (p : ℝ)/(a*c))
      (27*u*w*b^2*(a*c-p)^2/H^3) (t*g*(1+t/4) - 1 + L^2/(4*W*g))
      (2*F*L/(4*W*g) - κ) (F^2/(4*W*g)) := by
  dsimp only
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hb : 0 < B.card := lt_of_lt_of_le (by decide : 0 < 4) h.hb
  have ha := hb.trans_le h.hba
  have hc := ha.trans_le h.hac
  have hH := Signal.positive h hu hw
  have hcap := weightedP_abs ha hb hc h.hcap hH hpow
  refine ⟨weightedR_zero A B C u 1 w, ?_, Signal.lower hu hw hH hn,
    Signal.add_bound hu hw hH, ?_, ?_, hcap, ?_, ?_, ?_⟩
  · have hmean := weightedR_mean hH
    rw [fieldMean, div_eq_iff hp.ne', zero_mul] at hmean
    exact hmean
  · have hv := weightedR_variance h.hcap (Signal.product h) hu zero_lt_one hw hH
    rw [fieldMean, le_div_iff₀ hp, mul_one] at hv
    rw [mul_comm]
    exact hv
  · intro j
    have hm := weightedP_moment ha hb hc hu zero_lt_one hw hH hpow j
    rw [fieldMean, le_div_iff₀ hp, zero_mul] at hm
    exact hm
  · intro d t
    have h0 := (le_abs_self _).trans (hcap 0)
    have h3 := (Spectrum.p_expansion ha hb hc hH κ).three
      (Spectrum.pCoeff_nonneg ha hb hc hH hpow) d t
    linarith only [h0, h3]
  · intro d
    exact Signal.curve (κ := κ) hp (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)
      (Nat.cast_pos.mpr hc) (by positivity) hH (Signal.pair h.hcap hu hu1 hw hw1 d)
  · positivity

end Ouyang

namespace Ouyang.Cells

structure Data (K : Type) where
  z : K
  sr : K
  s : K
  Er : K
  E1 : K
  E2 : K
  e : K
  β : K
  ρ : K
  ip : K
  I : K

section
variable {K : Type} [Add K] [Sub K] [Mul K] [Div K]
    [OfNat K 1] [OfNat K 2] [OfNat K 3] [OfNat K 4] [OfNat K 5] [OfNat K 7]
    [OfNat K 27] [OfNat K 1644] [OfNat K 1000] [OfNat K 813] [OfNat K 1645]

def chart (j : ℕ) (t x : K) : K × K :=
  match j with
  | 0 => (1+t*x, 1+t*(5-x))
  | 1 => (1+t*(1+3*x), 1+4*t)
  | 2 => (1+4*t+(1-7*t)*x, 1+4*t+(1-7*t)*x)
  | _ => (1+(1-3*t)*x, 1+4*t)

def square (x : K) := x*x

def taylor (t r ip n : K) : K :=
  let x := n - 3*t
  let d := square (x*r)
  square (t+x*(1-1644/1000*d+813/1000*square d)/(1-1645/1000*square ip))

def data (t A m y U w T J0 J2 d : K) : Data K :=
  let u := square U
  let W := u+u*w+w
  let h := 2*U
  let Q0 := square h+2*h*w-square w*square T+2*h*J0
  let Q2 := 4*h*(h+w+2*J2)
  let k := A+1-4*t
  let r := y/(m+k*y)
  let g := (m+k*y)/(A*m)
  let a := taylor t r (t*r) A
  let b := taylor t r (t*r) 1
  let H := m*(u*A+1+w*k)+y*(u*A*(1-4*t)+A-4*t)
  let F := H/(A*m)
  let D0 := (a+U*b)/(1+U)
  let D1 := 2*U*(a-b)/square (1+U)
  let J := D0/Q0+square D1/(4*Q2*D0)
  let κ := F*((J+square d)/(2*d))
  let sr := 27*u*w*square (1-t*g)/(A*m*square F*F)
  let Er := (u*square A+1+w*square k)/H
  let L := F+t*g*(u+w)
  ⟨κ-1+t*g, sr, sr*y, Er, Er*y, (square y*(u*square A+1)+w*square m)/(H*y),
    t*g*(1+t/4)-1+square L/(4*W*g), 2*F*L/(4*W*g)-κ, square F/(4*W*g),
    t/(m+k*y), t*y/(m+(k-t)*y)⟩

end

structure Weight (U w T J0 J2 d : ℝ) : Prop where
  hU : 0 < U
  hU1 : U ≤ 1
  hw : 0 < w
  hw1 : w ≤ 1
  hT : 0 < T
  hJ0 : 0 < J0
  hJ2 : 0 < J2
  hd : 0 < d
  hJ0sq : J0^2 ≤ 2*w*(2*U)+w^2*(1+2*T)
  hJ2sq : J2^2 ≤ 2*U*w
  hQ0 : 0 < (2*U)^2+2*(2*U)*w-w^2*T^2+2*(2*U)*J0

def Success (v : Data ℝ) : Prop :=
  v.z < 0 ∨
  (∃ l h, Gap v.z v.e v.β v.ρ l h ∧ l*v.Er+(1+v.E1)*(1-l)*v.ip < v.sr) ∨
  (∃ E l h H θ, (E = v.E1 ∨ E = v.E2) ∧ Gap v.z v.e v.β v.ρ l h ∧
    LineCut E v.z v.s v.e v.β v.ρ v.I l H θ) ∨
  ∃ E q a θ L, (v.E1 ≤ E ∨ v.E2 ≤ E) ∧ GrowthCut E v.z v.s v.e v.β v.ρ v.I q a θ L

def Resolved (j : ℕ) (t x y : ℝ) : Prop :=
  let (A,m) := chart j t x
  ∃ U w T J0 J2 d, Weight U w T J0 J2 d ∧ Success (data t A m y U w T J0 J2 d)

def Coverage : Prop :=
  ∀ j : ℕ, j < 4 → ∀ t x y : ℝ, (if j = 3 then 1/7 else 0) ≤ t →
    t ≤ (if j = 3 then 1/4 else 1/7) → 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      Resolved j t x y

end Ouyang.Cells

namespace Ouyang.Normalize

open Cells

/-- The chart at the lower boundary needs one extra point, since a prime
of size at least twelve cannot equal three times the column size. -/
lemma room {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} (h : SmallTriple A B C) :
    2*B.card+5 ≤ A.card+C.card := by
  have hb := h.hb
  have hba := h.hba
  have hc := h.hc
  have hs := h.hsum
  have hne : p ≠ 3*B.card := by
    intro he
    have h3 := (Nat.dvd_prime_two_le (Fact.out : p.Prime) (by decide : 2 ≤ 3)).mp
      (show 3 ∣ p from ⟨B.card,he⟩)
    omega
  omega

lemma select_chart {a b c : ℝ} (hb : 4 ≤ b) (hba : b ≤ a) (hac : a ≤ c)
    (ha : a ≤ 2*b-3) (hc : b+4 ≤ c) (h5 : 2*b+5 ≤ a+c) :
    ∃ j : ℕ, j < 4 ∧ (if j = 3 then 1/7 else 0) ≤ 1/b ∧
      1/b ≤ (if j = 3 then 1/4 else 1/7) ∧
      ∃ x m : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 < m ∧ m ≤ c ∧ chart j (1/b) x = (a/b,m/b) := by
  have hb' : 0 < b := by linarith
  have h0 : 0 ≤ 1/b := by positivity
  rcases le_total 7 b with h7|h7
  · have ht := one_div_le_one_div_of_le (by norm_num) h7
    rcases le_total a (b+1) with h1|h1
    · refine ⟨0, by decide, h0, ht, a-b, 2*b+5-a, sub_nonneg.mpr hba,
        by linarith, by linarith, by linarith, ?_⟩
      change (1+1/b*(a-b),1+1/b*(5-(a-b))) = (a/b,(2*b+5-a)/b)
      rw [Prod.mk.injEq]
      constructor <;> field_simp <;> ring
    rcases le_or_gt a (b+4) with h4|h4
    · refine ⟨1, by decide, h0, ht, (a-b-1)/3, b+4, by linarith,
        by linarith, by positivity, hc, ?_⟩
      change (1+1/b*(1+3*((a-b-1)/3)),1+4*(1/b)) = (a/b,(b+4)/b)
      rw [Prod.mk.injEq]
      constructor <;> field_simp; ring
    have h7' : 0 < b-7 := by linarith
    refine ⟨2, by decide, h0, ht, (a-b-4)/(b-7), a, div_nonneg (by linarith) h7'.le,
      (div_le_iff₀ h7').mpr (by linarith), by linarith, hac, ?_⟩
    change (1+4*(1/b)+(1-7*(1/b))*((a-b-4)/(b-7)),
      1+4*(1/b)+(1-7*(1/b))*((a-b-4)/(b-7))) = (a/b,a/b)
    rw [Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  · have h3 : 0 < b-3 := by linarith
    refine ⟨3, by decide, one_div_le_one_div_of_le hb' h7,
      one_div_le_one_div_of_le (by norm_num) hb, (a-b)/(b-3), b+4,
      div_nonneg (sub_nonneg.mpr hba) h3.le, (div_le_iff₀ h3).mpr (by linarith),
      by positivity, hc, ?_⟩
    change (1+(1-3*(1/b))*((a-b)/(b-3)),1+4*(1/b)) = (a/b,(b+4)/b)
    rw [Prod.mk.injEq]
    constructor <;> field_simp; ring

lemma locate {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (h : SmallTriple A B C) (hc : Coverage) :
    ∃ y : ℝ, 0 < y ∧ ∃ U w T J0 J2 d, Weight U w T J0 J2 d ∧
      Success (data (1/B.card) ((A.card:ℝ)/B.card) ((C.card:ℝ)/B.card*y) y U w T J0 J2 d) := by
  have hb : 4 ≤ (B.card:ℝ) := by exact_mod_cast h.hb
  have hbc : (B.card:ℝ)+4 ≤ C.card := by exact_mod_cast h.hc
  have hcp : 0 < (C.card:ℝ) := by linarith
  have ha : (A.card:ℝ) ≤ 2*B.card-3 := by
    have h₁ := h.ha
    have h₂ := h.hb
    linarith only [show (A.card:ℝ)+3 ≤ 2*B.card by
      exact_mod_cast (show A.card+3 ≤ 2*B.card by omega)]
  obtain ⟨j,hj,ht₀,ht₁,x,m,hx₀,hx₁,hm,hmc,hchart⟩ :=
    select_chart hb (by exact_mod_cast h.hba) (by exact_mod_cast h.hac)
      ha hbc (by exact_mod_cast room h)
  have hy := div_pos hm hcp
  have hres := hc j hj _ x (m/C.card) ht₀ ht₁ hx₀ hx₁ hy.le
    ((div_le_one hcp).mpr hmc)
  unfold Resolved at hres
  rw [hchart] at hres
  refine ⟨m/C.card,hy,?_⟩
  rw [show (C.card:ℝ)/B.card*(m/C.card) = m/B.card by field_simp]
  exact hres

lemma square_pow (x : ℝ) : square x = x^2 := (pow_two x).symm

lemma taylor_scale {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (n : ℝ) :
    taylor (1/b) (b/p) (1/b*(b/p)) (n/b) = ampTaylor p b n := by
  have hx : (n/b-3*(1/b))*(b/p) = (n-3)/p := by field_simp
  have hi : 1/b*(b/p) = 1/p := by field_simp
  simp only [taylor, square_pow, hx, hi, ampTaylor]
  congr 1
  ring

lemma factor (U w A B T J0 J2 : ℝ) :
    ((A+U*B)/(1+U))/((2*U)^2+2*(2*U)*w-w^2*T^2+2*(2*U)*J0) +
      (2*U*(A-B)/(1+U)^2)^2/(4*(4*(2*U)*(2*U+w+2*J2))*((A+U*B)/(1+U))) =
      ampFactor U w A B T J0 J2 := by
  change ampD0 U A B / ampQ0 U w T J0 + (ampD1 U A B)^2/(4*ampQ2 U w J2*ampD0 U A B) = _
  rw [ampFactor, mul_right_comm 4 (ampD0 U A B) (ampQ2 U w J2)]

noncomputable def bound (p a b c H U w T J0 J2 d : ℝ) : ℝ :=
  H/(a*c)*((ampFactor U w (ampTaylor p b a) (ampTaylor p b b) T J0 J2 + d^2)/(2*d))

lemma amgm {F J d : ℝ} (hd : 0 < d) : F^2*J ≤ (F*((J+d^2)/(2*d)))^2 := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [div_pow, le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (J-d^2)]

lemma power {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)} {U w T J0 J2 d : ℝ}
    (h : SmallTriple A B C) (hn : ¬ JointLift A B C) (hw : Weight U w T J0 J2 d) :
    PowerBound A B C (U^2) 1 w
      (bound p A.card B.card C.card (weightedH A B C (U^2) 1 w) U w T J0 J2 d) := by
  have hp : 2 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hb : 4 ≤ (B.card:ℝ) := by exact_mod_cast h.hb
  have ha : 4 ≤ (A.card:ℝ) := by exact_mod_cast h.hb.trans h.hba
  have hc : 4 ≤ (C.card:ℝ) := by exact_mod_cast (h.hb.trans h.hba).trans h.hac
  have hb' : 0 < (B.card:ℝ) := by linarith
  have ha' : 0 < (A.card:ℝ) := by linarith
  have hc' : 0 < (C.card:ℝ) := by linarith
  have hA := ampTaylor_pos hp hb' (show 3 ≤ (A.card:ℝ) by linarith)
  have hB := ampTaylor_pos hp hb' (show 3 ≤ (B.card:ℝ) by linarith)
  have hU := hw.hU
  have hw' := hw.hw
  have hd := hw.hd
  have hJ := hw.hJ2
  have hD : 0 < ampD0 U (ampTaylor p B.card A.card) (ampTaylor p B.card B.card) := by
    unfold ampD0
    positivity
  have h0 : 0 < ampQ0 U w T J0 := hw.hQ0
  have h2 : 0 < ampQ2 U w J2 := by unfold ampQ2; positivity
  have hH := Signal.positive h (by positivity : 0 < U^2) hw'
  refine powerBound_of_taylor h hn hU hw.hU1 hw' hw.hw1 ?_
    hw.hT hw.hJ0 hJ hw.hJ0sq hw.hJ2sq h0 (amgm hd)
  unfold bound ampFactor
  positivity

noncomputable def actual (p a b c H u w κ y : ℝ) : Data ℝ :=
  let W := u+u*w+w
  let F := H/(a*c)
  let g := p*b/(a*c)
  let t := 1/b
  let L := F + t*g*(u+w)
  let s := 27*u*w*b^2*(a*c-p)^2/H^3
  let E := (u*a^2+b^2+w*(p-c)^2)/H
  ⟨κ-1+p/(a*c), s/y, s, E/y, E, (u*a^2+b^2+w*c^2)/H,
    t*g*(1+t/4)-1+L^2/(4*W*g), 2*F*L/(4*W*g)-κ, F^2/(4*W*g),
    1/(p*y), 1/(p-1)⟩

/-- The compact coordinates retain the exact signal parameters. In particular
the energy computed in a cell is y times the true energy divided by b squared. -/
lemma pack {p a b c H U w y : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hy : 0 < y) (hH : 0 < H) (hs : a+b+c = p+4)
    (hdef : H = U^2*a*(p-a)+b*(p-b)+w*c*(p-c)) (T J0 J2 d : ℝ) :
    data (1/b) (a/b) (c/b*y) y U w T J0 J2 d =
      actual p a b c H (U^2) w (bound p a b c H U w T J0 J2 d) y := by
  have hp' : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have hk : a/b+1-4*(1/b) = (p-c)/b := by field_simp; linarith only [hs]
  have hm : c/b*y + (p-c)/b*y = p/b*y := by ring
  have hr : y/(p/b*y) = b/p := by field_simp
  have hg : (p/b*y)/(a/b*(c/b*y)) = p*b/(a*c) := by field_simp
  have hh : c/b*y*(U^2*(a/b)+1+w*((p-c)/b)) +
      y*(U^2*(a/b)*(1-4*(1/b))+a/b-4*(1/b)) = H/b^2*y := by
    rw [hdef, show p = a+b+c-4 by linarith only [hs]]
    field_simp
    ring
  have hF : (H/b^2*y)/(a/b*(c/b*y)) = H/(a*c) := by field_simp
  have ht : 1/b*(p*b/(a*c)) = p/(a*c) := by field_simp
  have hA := taylor_scale hp' hb a
  have hB : taylor (1/b) (b/p) (1/b*(b/p)) 1 = ampTaylor p b b := by
    simpa only [div_self hb.ne'] using taylor_scale hp' hb b
  have hi : 1/b/(p/b*y) = 1/(p*y) := by field_simp
  have hI : 1/b*y/(c/b*y+((p-c)/b-1/b)*y) = 1/(p-1) := by
    rw [show c/b*y+((p-c)/b-1/b)*y = (p-1)/b*y by ring]
    field_simp
  have hS : 27*U^2*w*(1-p/(a*c))^2/(a/b*(c/b*y)*(H/(a*c))^2*(H/(a*c))) =
      (27*U^2*w*b^2*(a*c-p)^2/H^3)/y := by field_simp
  have hE : (U^2*(a/b)^2+1+w*((p-c)/b)^2)/(H/b^2*y) =
      ((U^2*a^2+b^2+w*(p-c)^2)/H)/y := by field_simp
  have hC : (y^2*(U^2*(a/b)^2+1)+w*(c/b*y)^2)/(H/b^2*y*y) =
      (U^2*a^2+b^2+w*c^2)/H := by field_simp
  have hcancel (r : ℝ) : r/y*y = r := div_mul_cancel₀ r hy.ne'
  simp only [data, actual, bound, square_pow, hk, hm, hr, hg, hh, hF, ht, hA, hB, factor,
    hi, hI, hS, hE, hC, hcancel]

variable {p : ℕ} [Fact p.Prime] {R P : ZMod p → ℝ} {E E' E1 E2 z s e β ρ y : ℝ}

lemma weaken (m : Signals R P E z s e β ρ) (hE : E ≤ E') : Signals R P E' z s e β ρ :=
  ⟨m.r0, m.rsum, fun d => (neg_le_neg hE).trans (m.low d), m.add, m.variance,
    m.moment, m.cap, m.triple, m.curve, m.convex⟩

/-- The cell tests use the same two upper bounds on the loss, with the
variance test divided by y to remain well scaled as y tends to zero. -/
lemma incompatible (hy : 0 < y) (m₁ : Signals R P E1 z s e β ρ)
    (m₂ : Signals R P E2 z s e β ρ)
    (h : Success ⟨z,s/y,s,E1/y,E1,E2,e,β,ρ,1/((p:ℝ)*y),1/((p:ℝ)-1)⟩) : False := by
  rcases h with hz | ⟨l,k,hg,hv⟩ | ⟨E,l,k,H,θ,hE,hg,hc⟩ | ⟨E,q,a,θ,L,hE,hc⟩
  · exact (not_lt_of_ge ((abs_nonneg _).trans (m₁.cap 0))) hz
  · apply m₁.by_variance hg
    change l*(E1/y)+(1+E1)*(1-l)*(1/((p:ℝ)*y)) < s/y at hv
    rw [show l*(E1/y)+(1+E1)*(1-l)*(1/((p:ℝ)*y)) =
        (l*E1+(1+E1)*(1-l)/(p:ℝ))/y by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring] at hv
    exact (div_lt_div_iff_of_pos_right hy).mp hv
  · rcases hE with rfl|rfl
    · exact m₁.by_line hg hc
    · exact m₂.by_line hg hc
  · rcases hE with hE|hE
    · exact (weaken m₁ hE).by_growth hc
    · exact (weaken m₂ hE).by_growth hc

end Ouyang.Normalize

namespace Ouyang

open Normalize

theorem no_signal_of_coverage {p : ℕ} [Fact p.Prime] {A B C : Finset (ZMod p)}
    (h : SmallTriple A B C) (hn : ¬ JointLift A B C) (hc : Cells.Coverage) : False := by
  obtain ⟨y,hy,U,w,T,J0,J2,d,hw,hs⟩ := locate h hc
  have hpow := power h hn hw
  have hu : 0 < U^2 := pow_pos hw.hU _
  have hu1 : U^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hw.hU.le hw.hU1 2
  have h₁ := signals_of_powerBound h hpow hu hu1 hw.hw hw.hw1 (min_le_right _ _)
  have h₂ := signals_of_powerBound h hpow hu hu1 hw.hw hw.hw1 (min_le_left _ _)
  have hH := Signal.positive h hu hw.hw
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hb : 0 < B.card := lt_of_lt_of_le (by decide : 0 < 4) h.hb
  have ha := hb.trans_le h.hba
  have hc' := ha.trans_le h.hac
  have he : weightedH A B C (U^2) 1 w =
      U^2*A.card*((p:ℝ)-A.card) + B.card*((p:ℝ)-B.card) + w*C.card*((p:ℝ)-C.card) := by
    rw [weightedH, one_mul]
  rw [pack hp (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hc')
    hy hH (by exact_mod_cast h.hsum) he T J0 J2 d] at hs
  exact incompatible hy h₁ h₂ hs

end Ouyang

/- The following arithmetic proof covers four compact three-dimensional charts.
All bounds are proved for real parameters. The integers describe affine
enclosures of the intermediate quantities on closed boxes. The last step
is a collection of witnesses, checked in the kernel using the proved tests.
Changing a witness can change whether a test passes, never what it proves. -/

namespace Ouyang.Cells

/-- Scale chosen to include all endpoints of the rational subdivisions exactly. -/
def D : ℤ := 70000000000000000

/-- A linear polynomial in three independent variables in [-1,1] with bounded error.
The radius and all four coefficients are given in units of 1/D. -/
structure Box where
  a : ℤ
  x : ℤ
  y : ℤ
  z : ℤ
  r : ℤ
  ok : Bool

namespace Box

def line (b : Box) : ℤ := |b.x| + |b.y| + |b.z|

def dev (b : Box) : ℤ := b.line + b.r

def lo (b : Box) : ℤ := b.a - b.dev

def hi (b : Box) : ℤ := b.a + b.dev

def point (a : ℤ) : Box := ⟨a, 0, 0, 0, 0, true⟩

def add (b c : Box) : Box :=
  ⟨b.a+c.a, b.x+c.x, b.y+c.y, b.z+c.z, b.r+c.r, b.ok && c.ok⟩

def sub (b c : Box) : Box :=
  ⟨b.a-c.a, b.x-c.x, b.y-c.y, b.z-c.z, b.r+c.r, b.ok && c.ok⟩

def mul (b c : Box) : Box :=
  ⟨b.a*c.a/D, (b.a*c.x+b.x*c.a)/D, (b.a*c.y+b.y*c.a)/D, (b.a*c.z+b.z*c.a)/D,
    (|b.a| * c.r+|c.a| * b.r+b.dev*c.dev)/D+5, b.ok && c.ok⟩

def div (b c : Box) : Box :=
  let a := b.a*D/c.a
  let x := (b.x*D-a*c.x)/c.a
  let y := (b.y*D-a*c.y)/c.a
  let z := (b.z*D-a*c.z)/c.a
  ⟨a,x,y,z,(b.r*D+|a| * c.r+4*c.a+(|x|+|y|+|z|)*c.dev)/c.lo+1,
    b.ok && c.ok && decide (0 < c.lo)⟩

def negtest (b : Box) : Bool := b.ok && decide (b.hi < 0)

end Box
end Ouyang.Cells

namespace Ouyang.Cells

structure Site where
  i : ℝ
  j : ℝ
  k : ℝ
  hi : |i| ≤ 1
  hj : |j| ≤ 1
  hk : |k| ≤ 1

noncomputable def Box.lin (b : Box) (p : Site) : ℝ :=
  b.x * p.i + b.y * p.j + b.z * p.k

def Fits (p : Site) (b : Box) (u : ℝ) : Prop :=
  b.ok = true → |D * u - b.a - b.lin p| ≤ (b.r : ℝ)

theorem D_pos : 0 < D := by decide
theorem D_pos_real : (0 : ℝ) < D := Int.cast_pos.mpr D_pos

private theorem round_bound (a d : ℤ) (hd : 0 < d) :
    |(a : ℝ) - ↑(a / d) * (d : ℝ)| ≤ d := by
  have l : (↑(a / d) : ℝ) * d ≤ a := by exact_mod_cast Int.ediv_mul_le a hd.ne'
  have u : (a : ℝ) < (↑(a / d) + 1 : ℝ) * d := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hd
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  linarith

private theorem err_pay (a d : ℤ) (hd : 0 < d) :
    (a : ℝ) ≤ ((↑(a / d) : ℝ) + 1) * d := by
  exact_mod_cast (Int.lt_ediv_add_one_mul_self a hd).le

private theorem err3 (p : Site) (a b c T : ℝ) (ha : |a| ≤ T) (hb : |b| ≤ T)
    (hc : |c| ≤ T) : |a*p.i + b*p.j + c*p.k| ≤ 3 * T := by
  have h (x y : ℝ) (hx : |x| ≤ T) (hy : |y| ≤ 1) : |x*y| ≤ T := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg x) hy).trans hx
  linarith only [h a p.i ha p.hi, h b p.j hb p.hj, h c p.k hc p.hk,
    abs_add_le (a*p.i) (b*p.j), abs_add_le (a*p.i+b*p.j) (c*p.k)]

variable {p : Site} {b c : Box} {u v : ℝ}

theorem Box.lin_abs (b : Box) (p : Site) : |b.lin p| ≤ (b.line : ℝ) := by
  have h (x y : ℝ) (hy : |y| ≤ 1) : |x*y| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  unfold Box.lin Box.line
  push_cast
  linarith only [h b.x p.i p.hi, h b.y p.j p.hj, h b.z p.k p.hk,
    abs_add_le (b.x*p.i) (b.y*p.j), abs_add_le (b.x*p.i+b.y*p.j) (b.z*p.k)]

theorem Fits.dev (h : Fits p b u) (hb : b.ok) : |D*u - b.a| ≤ (b.dev : ℝ) := by
  have h₁ := h hb
  unfold Box.dev
  rw [Int.cast_add]
  have h₂ := abs_sub_le (D*u-b.a) (b.lin p) 0
  rw [sub_zero, sub_zero] at h₂
  linarith only [h₁, b.lin_abs p, h₂]

theorem Fits.bounds (h : Fits p b u) (hb : b.ok) :
    b.lo ≤ (D:ℝ)*u ∧ (D:ℝ)*u ≤ b.hi := by
  obtain ⟨hl,hr⟩ := abs_le.mp (h.dev hb)
  unfold Box.lo Box.hi
  push_cast
  constructor <;> linarith

theorem Fits.neg (h : Fits p b u) (hb : b.negtest) : u < 0 := by
  obtain ⟨ho, hhi⟩ := Bool.and_eq_true_iff.mp hb
  have hneg : (b.hi:ℝ) < 0 := by exact_mod_cast (of_decide_eq_true hhi : b.hi < 0)
  exact neg_of_mul_neg_right ((h.bounds ho).2.trans_lt hneg) D_pos_real.le

theorem Fits.point (p : Site) {a : ℤ} {v : ℝ} (h : (D:ℝ)*v = a) :
    Fits p (Box.point a) v := by
  intro _
  simp [Box.lin, Box.point, h]

theorem Fits.add (h : Fits p b u) (g : Fits p c v) : Fits p (b.add c) (u+v) := by
  intro ho
  obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp ho
  have e : D * (u+v) - (↑(b.add c).a:ℝ) - (b.add c).lin p =
      (D*u-b.a-b.lin p) + (D*v-c.a-c.lin p) := by
    simp only [Box.add, Box.lin, Int.cast_add]; ring
  rw [e]
  exact (abs_add_le _ _).trans (by simp only [Box.add, Int.cast_add]; exact add_le_add (h hb) (g hc))

theorem Fits.sub (h : Fits p b u) (g : Fits p c v) : Fits p (b.sub c) (u-v) := by
  intro ho
  obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp ho
  have e : D * (u-v) - (↑(b.sub c).a:ℝ) - (b.sub c).lin p =
      (D*u-b.a-b.lin p) - (D*v-c.a-c.lin p) := by
    simp only [Box.sub, Box.lin, Int.cast_sub]; ring
  rw [e, sub_eq_add_neg (D*u-b.a-b.lin p)]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; simp only [Box.sub, Int.cast_add]; exact add_le_add (h hb) (g hc))

private theorem term_est {x a y d : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ d) : |x*y| ≤ a*d := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem total5 {x y z w t X Y Z W T : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y)
    (hz : |z| ≤ Z) (hw : |w| ≤ W) (ht : |t| ≤ T) :
    |x+y+z+w+t| ≤ X+Y+Z+W+T := by
  linarith only [hx,hy,hz,hw,ht, abs_add_le x y, abs_add_le (x+y) z,
    abs_add_le (x+y+z) w, abs_add_le (x+y+z+w) t]

private theorem mul_lin (b c : Box) (p : Site) :
    |b.a*c.lin p + c.a*b.lin p - D*(b.mul c).lin p| ≤ 3 * (D:ℝ) := by
  have h := err3 p _ _ _ _
    (round_bound (b.a*c.x+b.x*c.a) D D_pos)
    (round_bound (b.a*c.y+b.y*c.a) D D_pos)
    (round_bound (b.a*c.z+b.z*c.a) D D_pos)
  simp only [Int.cast_add, Int.cast_mul] at h
  unfold Box.lin
  simp only [Box.mul]
  convert h using 2
  ring

set_option maxHeartbeats 900000 in
theorem Fits.mul (h : Fits p b u) (g : Fits p c v) : Fits p (b.mul c) (u*v) := by
  intro ho
  obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp ho
  have ha : |(b.a:ℝ)*c.a - ↑(b.mul c).a * D| ≤ D := by
    simpa only [Box.mul, Int.cast_mul] using round_bound (b.a*c.a) D D_pos
  have hx := term_est (le_refl |(b.a:ℝ)|) (g hc)
  have hy := term_est (le_refl |(c.a:ℝ)|) (h hb)
  have hz := term_est (h.dev hb) (g.dev hc)
  have ht := total5 ha (mul_lin b c p) hx hy hz
  have he : (D:ℝ)*(D*(u*v) - (b.mul c).a - (b.mul c).lin p) =
      b.a*(c.a:ℝ) - (b.mul c).a * (D:ℝ) +
      (b.a*c.lin p + c.a*b.lin p - D*(b.mul c).lin p) +
      b.a*(D*v-c.a-c.lin p) + c.a*(D*u-b.a-b.lin p) +
      (D*u-b.a)*(D*v-c.a) := by ring
  apply le_of_mul_le_mul_left _ D_pos_real
  rw [← abs_of_pos D_pos_real, ← abs_mul, abs_of_pos D_pos_real, he]
  refine ht.trans ?_
  have hh := err_pay (|b.a| * c.r+|c.a| * b.r+b.dev*c.dev) D D_pos
  simp only [Int.cast_add, Int.cast_mul, Int.cast_abs] at hh
  simp only [Box.mul, Int.cast_add, Int.cast_ofNat]
  linarith only [hh]

private theorem div_lin (b c : Box) (p : Site) (h : 0 < c.a) :
    |D*b.lin p - (b.div c).a*c.lin p - c.a*(b.div c).lin p| ≤ 3 * (c.a:ℝ) := by
  let a := b.a*D/c.a
  have h' := err3 p _ _ _ _
    (round_bound (b.x*D-a*c.x) c.a h)
    (round_bound (b.y*D-a*c.y) c.a h)
    (round_bound (b.z*D-a*c.z) c.a h)
  simp only [Int.cast_sub, Int.cast_mul] at h'
  simp only [Box.lin, Box.div]
  convert h' using 2
  dsimp [a]
  ring

set_option maxHeartbeats 1600000 in
theorem Fits.div (h : Fits p b u) (g : Fits p c v) : Fits p (b.div c) (u/v) := by
  intro ho
  obtain ⟨hbc, hlo⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp hbc
  have hl : 0 < c.lo := of_decide_eq_true hlo
  have hl' : 0 < (c.lo:ℝ) := by exact_mod_cast hl
  have hlb := (g.bounds hc).1
  have hV := hl'.trans_le hlb
  have hv : 0 < v := pos_of_mul_pos_right hV D_pos_real.le
  have hcdev : 0 ≤ c.dev := by
    have hd := (abs_nonneg _).trans (g.dev hc)
    exact_mod_cast hd
  have hca : 0 < c.a := by unfold Box.lo at hl; omega
  let z := b.div c
  have ha : |(b.a:ℝ)*D - (z.a:ℝ) * c.a| ≤ c.a := by
    simpa only [z, Box.div, Int.cast_mul] using round_bound (b.a*D) c.a hca
  have hx := term_est (abs_of_pos D_pos_real).le (h hb)
  have hy : abs (-((z.a:ℝ)*(D*v-c.a-c.lin p))) ≤ |(z.a:ℝ)| * c.r := by
    rw [abs_neg]; exact term_est le_rfl (g hc)
  have hz : abs (-(z.lin p * (D*v-c.a))) ≤ (z.line:ℝ)*c.dev := by
    rw [abs_neg]; exact term_est (Box.lin_abs z p) (g.dev hc)
  have ht := total5 ha (div_lin b c p hca) hx hy hz
  have he : (D:ℝ)*v*(D*(u/v) - z.a - z.lin p) =
      (b.a:ℝ)*D - z.a * (c.a:ℝ) +
      (D*b.lin p - z.a*c.lin p - c.a*z.lin p) +
      (D:ℝ)*(D*u-b.a-b.lin p) + -((z.a:ℝ)*(D*v-c.a-c.lin p)) +
      -(z.lin p * (D*v-c.a)) := by
    field_simp
    ring
  change |D*(u/v) - z.a - z.lin p| ≤ (z.r:ℝ)
  apply le_of_mul_le_mul_left _ hl'
  apply le_trans (mul_le_mul_of_nonneg_right hlb (abs_nonneg _))
  rw [← abs_of_pos hV, ← abs_mul, he]
  refine ht.trans ?_
  let r := b.r*D + |z.a| * c.r + 4*c.a + z.line*c.dev
  change _ ≤ (c.lo:ℝ) * (↑(r / c.lo + 1):ℝ)
  rw [Int.cast_add, Int.cast_one, mul_comm (c.lo:ℝ)]
  refine le_trans ?_ (err_pay r c.lo hl)
  simp only [r, Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_ofNat]
  exact le_of_eq (by ring)

end Ouyang.Cells

namespace Ouyang.Cells

instance : Add Box := ⟨Box.add⟩
instance : Sub Box := ⟨Box.sub⟩
instance : Mul Box := ⟨Box.mul⟩
instance : Div Box := ⟨Box.div⟩
instance (n : ℕ) : OfNat Box n := ⟨Box.point (D*n)⟩

theorem Fits.numeral (p : Site) (n : ℕ) :
    Fits p (OfNat.ofNat n) (n : ℝ) :=
  Fits.point p (a := D*n) (by push_cast; rfl)

theorem Fits.square {p : Site} {x : Box} {a : ℝ} (h : Fits p x a) :
    Fits p (Cells.square x) (Cells.square a) := h.mul h

def rat (p : ℤ) (q : ℕ) : Box := Box.point (p * (D / q))

noncomputable def ratio (p : ℤ) (q : ℕ) : ℝ := (p:ℝ) / q

theorem Fits.rat (p : Site) (a : ℤ) {q : ℕ} (hq : 0 < q)
    (he : (D / (q:ℤ)) * q = D) : Fits p (Cells.rat a q) (ratio a q) := by
  apply Fits.point
  have hq' : 0 < (q:ℝ) := by positivity
  have h : (↑(D / (q:ℤ)) : ℝ) * q = D := by exact_mod_cast he
  rw [ratio, ← mul_div_assoc, div_eq_iff hq'.ne', Int.cast_mul, mul_assoc, h, mul_comm]

structure Agrees (p : Site) (b : Data Box) (d : Data ℝ) : Prop where
  z : Fits p b.z d.z
  sr : Fits p b.sr d.sr
  s : Fits p b.s d.s
  Er : Fits p b.Er d.Er
  E1 : Fits p b.E1 d.E1
  E2 : Fits p b.E2 d.E2
  e : Fits p b.e d.e
  β : Fits p b.β d.β
  ρ : Fits p b.ρ d.ρ
  ip : Fits p b.ip d.ip
  I : Fits p b.I d.I

end Ouyang.Cells

namespace Ouyang.Cells

theorem Fits.chart {p : Site} (j : ℕ) {t x : Box} {T X : ℝ}
    (ht : Fits p t T) (hx : Fits p x X) :
    Fits p (Cells.chart j t x).1 (Cells.chart j T X).1 ∧
      Fits p (Cells.chart j t x).2 (Cells.chart j T X).2 := by
  have c1 := (show Fits p 1 1 by simpa using Fits.numeral p 1)
  have c3 := (show Fits p 3 3 by simpa using Fits.numeral p 3)
  have c4 := (show Fits p 4 4 by simpa using Fits.numeral p 4)
  have c5 := (show Fits p 5 5 by simpa using Fits.numeral p 5)
  have c7 := (show Fits p 7 7 by simpa using Fits.numeral p 7)
  rcases j with _|_|_|j
  · exact ⟨c1.add (ht.mul hx), c1.add (ht.mul (c5.sub hx))⟩
  · exact ⟨c1.add (ht.mul (c1.add (c3.mul hx))), c1.add (c4.mul ht)⟩
  · have k := (c1.add (c4.mul ht)).add ((c1.sub (c7.mul ht)).mul hx)
    exact ⟨k,k⟩
  · exact ⟨c1.add ((c1.sub (c3.mul ht)).mul hx), c1.add (c4.mul ht)⟩

theorem Fits.taylor {p : Site} {t r i n : Box} {T R I N : ℝ}
    (ht : Fits p t T) (hr : Fits p r R) (hi : Fits p i I) (hn : Fits p n N) :
    Fits p (Cells.taylor t r i n) (Cells.taylor T R I N) := by
  have c := (show Fits p 1 1 by simpa using Fits.numeral p 1)
  have m := (show Fits p 1000 1000 by simpa using Fits.numeral p 1000)
  have x := hn.sub (((show Fits p 3 3 by simpa using Fits.numeral p 3)).mul ht)
  have d := (x.mul hr).square
  have a := (c.sub ((((show Fits p 1644 1644 by simpa using Fits.numeral p 1644)).div m).mul d)).add
    ((((show Fits p 813 813 by simpa using Fits.numeral p 813)).div m).mul d.square)
  have b := c.sub ((((show Fits p 1645 1645 by simpa using Fits.numeral p 1645)).div m).mul hi.square)
  exact (ht.add ((x.mul a).div b)).square

set_option maxHeartbeats 1600000 in
theorem agrees_data {p : Site} {t A m y U w T J0 J2 d : Box}
    {t' A' m' y' U' w' T' J0' J2' d' : ℝ}
    (ht : Fits p t t') (hA : Fits p A A') (hm : Fits p m m') (hy : Fits p y y')
    (hU : Fits p U U') (hw : Fits p w w') (hT : Fits p T T')
    (hJ0 : Fits p J0 J0') (hJ2 : Fits p J2 J2') (hd : Fits p d d') :
    Agrees p (data t A m y U w T J0 J2 d) (data t' A' m' y' U' w' T' J0' J2' d') := by
  have c := (show Fits p 1 1 by simpa using Fits.numeral p 1)
  have c2 := (show Fits p 2 2 by simpa using Fits.numeral p 2)
  have c4 := (show Fits p 4 4 by simpa using Fits.numeral p 4)
  have u := hU.square
  have W := (u.add (u.mul hw)).add hw
  have h := c2.mul hU
  have Q0 := ((h.square.add ((c2.mul h).mul hw)).sub (hw.square.mul hT.square)).add
    ((c2.mul h).mul hJ0)
  have Q2 := (c4.mul h).mul ((h.add hw).add (c2.mul hJ2))
  have k := (hA.add c).sub (c4.mul ht)
  have M := hm.add (k.mul hy)
  have r := hy.div M
  have g := M.div (hA.mul hm)
  have a := Fits.taylor ht r (ht.mul r) hA
  have b := Fits.taylor ht r (ht.mul r) c
  have H := (hm.mul (((u.mul hA).add c).add (hw.mul k))).add
    (hy.mul ((((u.mul hA).mul (c.sub (c4.mul ht))).add hA).sub (c4.mul ht)))
  have F := H.div (hA.mul hm)
  have D0 := (a.add (hU.mul b)).div (c.add hU)
  have D1 := ((c2.mul hU).mul (a.sub b)).div (c.add hU).square
  have J := (D0.div Q0).add (D1.square.div ((c4.mul Q2).mul D0))
  have κ := F.mul ((J.add hd.square).div (c2.mul hd))
  have tg := ht.mul g
  have sr := (((((show Fits p 27 27 by simpa using Fits.numeral p 27)).mul u).mul hw).mul (c.sub tg).square).div
    (((hA.mul hm).mul F.square).mul F)
  have Er := (((u.mul hA.square).add c).add (hw.mul k.square)).div H
  have L := F.add (tg.mul (u.add hw))
  have denom := (c4.mul W).mul g
  exact ⟨(κ.sub c).add tg, sr, sr.mul hy, Er, Er.mul hy,
    ((hy.square.mul ((u.mul hA.square).add c)).add (hw.mul hm.square)).div (H.mul hy),
    ((tg.mul (c.add (ht.div c4))).sub c).add (L.square.div denom),
    (((c2.mul F).mul L).div denom).sub κ, F.square.div denom, ht.div M,
    (ht.mul hy).div (hm.add ((k.sub ht).mul hy))⟩

end Ouyang.Cells

namespace Ouyang.Cells

noncomputable def val (n : ℤ) : ℝ := (n:ℝ)/D

theorem valid (p : Site) (n : ℤ) : Fits p (Box.point n) (val n) := by
  apply Fits.point
  rw [val,mul_div_cancel₀ _ D_pos_real.ne']

theorem val_pos {n : ℤ} (hn : 0 < n) : 0 < val n :=
  div_pos (Int.cast_pos.mpr hn) D_pos_real

theorem val_le {a b : ℤ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) D_pos_real.le

theorem val_lt {a b : ℤ} (h : a < b) : val a < val b :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) D_pos_real

theorem val_unit : val D = 1 := div_self D_pos_real.ne'

structure Weights where
  U : ℤ
  w : ℤ
  T : ℤ
  J : ℤ
  N : ℤ

def weightTest (x : Weights) : Bool :=
  decide (0<x.U ∧ x.U≤D ∧ 0<x.w ∧ x.w≤D ∧ 0<x.T ∧ 0<x.J ∧ 0<x.N ∧
    x.J^2*D ≤ 4*x.w*x.U*D + x.w^2*(D+2*x.T) ∧ x.N^2 ≤ 2*x.U*x.w ∧
    x.w^2*x.T^2 < (4*x.U^2+4*x.U*x.w+4*x.U*x.J)*D^2)

set_option maxHeartbeats 700000 in
theorem weightTest_sound (x : Weights) (d : ℤ) (ht : weightTest x) (hd : 0 < d) :
    Weight (val x.U) (val x.w) (val x.T) (val x.J) (val x.N) (val d) := by
  unfold weightTest at ht
  obtain ⟨hu,hu',hw,hw',hT,hJ,hN,hj,hn,hq⟩ := of_decide_eq_true ht
  refine ⟨val_pos hu,(val_le hu').trans_eq val_unit,val_pos hw,(val_le hw').trans_eq val_unit,
    val_pos hT,val_pos hJ,val_pos hN,val_pos hd,?_,?_,?_⟩
  · have h : (x.J:ℝ)^2*D ≤ 4*x.w*x.U*D+x.w^2*((D:ℝ)+2*x.T) := by exact_mod_cast hj
    have hD := D_pos_real
    unfold val
    field_simp
    linarith only [h]
  · have h : (x.N:ℝ)^2 ≤ 2*(x.U:ℝ)*x.w := by exact_mod_cast hn
    have hD := D_pos_real
    unfold val
    field_simp
    linarith only [h]
  · have h : (x.w:ℝ)^2*(x.T:ℝ)^2 <
        (4*(x.U:ℝ)^2+4*x.U*x.w+4*x.U*x.J)*(D:ℝ)^2 := by exact_mod_cast hq
    have hD := D_pos_real
    unfold val
    field_simp
    linarith only [h]

def quadBox (b : Data Box) (x : Box) := b.e - b.β*x + b.ρ*square x

def lineBox (b : Data Box) (E θ x y : Box) :=
  θ*(E*x-b.s)+E*y+b.I*((1+E)*b.z+θ*(1-b.s+E-x)-y)

variable {p : Site} {b : Data Box} {d : Data ℝ}

theorem Agrees.quadFit (m : Agrees p b d) {x : Box} {x' : ℝ} (hx : Fits p x x') :
    Fits p (quadBox b x) (quad d.e d.β d.ρ x') := by
  rw [quad,pow_two]
  exact (m.e.sub (m.β.mul hx)).add (m.ρ.mul (hx.mul hx))

theorem Agrees.lineFit (m : Agrees p b d) {E θ x y : Box} {E' θ' x' y' : ℝ}
    (hE : Fits p E E') (hθ : Fits p θ θ') (hx : Fits p x x') (hy : Fits p y y') :
    Fits p (lineBox b E θ x y) (lineCost E' d.z d.s d.I θ' x' y') := by
  have c : Fits p 1 1 := by simpa using Fits.numeral p 1
  exact ((hθ.mul ((hE.mul hx).sub m.s)).add (hE.mul hy)).add
    (m.I.mul ((((c.add hE).mul m.z).add (hθ.mul (((c.sub m.s).add hE).sub hx))).sub hy))

def gapOK (b : Data Box) (l h : ℤ) : Bool :=
  let L := Box.point l
  let H := Box.point h
  let a := quadBox b L
  let c := quadBox b H
  decide (0<l ∧ l<h ∧ h<D) && ((a+b.z).negtest && ((c+b.z).negtest &&
    (decide (D+l<2*h) ||
      ((2*(c+quadBox b (1+L-H)+a)+3*b.z).negtest &&
       (2*(2*c+quadBox b (2*H-1))+3*b.z).negtest))))

theorem gapOK_sound (m : Agrees p b d) {l h : ℤ} (hg : gapOK b l h) :
    Gap d.z d.e d.β d.ρ (val l) (val h) := by
  simp only [gapOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨hl,hlh,hh⟩, ha,hc,he⟩ := hg
  have L := valid p l
  have H := valid p h
  have a := m.quadFit L
  have c := m.quadFit H
  refine ⟨val_pos hl,val_lt hlh,(val_lt hh).trans_eq val_unit,(a.add m.z).neg ha,
    (c.add m.z).neg hc, ?_⟩
  rcases he with he | ⟨h₁,h₂⟩
  · left
    have hD := D_pos_real
    have hlt : (D:ℝ) + l < 2*h := by exact_mod_cast he
    unfold val
    field_simp
    linarith only [hlt]
  right
  have x : Fits p 1 1 := by simpa using Fits.numeral p 1
  have y : Fits p 2 2 := by simpa using Fits.numeral p 2
  have z : Fits p 3 3 := by simpa using Fits.numeral p 3
  exact ⟨((y.mul ((c.add (m.quadFit ((x.add L).sub H))).add a)).add (z.mul m.z)).neg h₁,
    ((y.mul ((y.mul c).add (m.quadFit ((y.mul H).sub x)))).add (z.mul m.z)).neg h₂⟩

def varianceOK (b : Data Box) (l h : ℤ) : Bool :=
  gapOK b l h &&
    (Box.point l*b.Er+(1+b.E1)*(1-Box.point l)*b.ip-b.sr).negtest

theorem varianceOK_sound (m : Agrees p b d) {l h : ℤ} (hv : varianceOK b l h) : Success d := by
  obtain ⟨hg,hv⟩ := Bool.and_eq_true_iff.mp hv
  have c : Fits p 1 1 := by simpa using Fits.numeral p 1
  have L := valid p l
  have h' := (((L.mul m.Er).add (((c.add m.E1).mul (c.sub L)).mul m.ip)).sub m.sr).neg hv
  exact .inr (.inl ⟨_,_,gapOK_sound m hg,sub_neg.mp h'⟩)

def lineOK (b : Data Box) (E : Box) (l h x θ : ℤ) : Bool :=
  let L := Box.point l
  let X := Box.point x
  let T := Box.point θ
  gapOK b l h && (decide (x ≤ l ∧ 0 ≤ θ) && ((b.I-E).negtest &&
    ((lineBox b E T L (quadBox b L)).negtest &&
    ((lineBox b E T X b.z).negtest && (lineBox b E T X (quadBox b X)).negtest))))

theorem lineOK_sound (m : Agrees p b d) {l h x θ : ℤ} {E : Box} {E' : ℝ}
    (hE : Fits p E E') (hcase : E' = d.E1 ∨ E' = d.E2)
    (hl : lineOK b E l h x θ) : Success d := by
  simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨hg,⟨hx,hθ⟩,hI,h₁,h₂,h₃⟩ := hl
  have hθ' : 0 ≤ val θ := div_nonneg (by exact_mod_cast hθ) D_pos_real.le
  have T := valid p θ
  have L := valid p l
  have X := valid p x
  refine .inr (.inr (.inl ⟨E',_,_,val x,val θ,hcase,gapOK_sound m hg,?_⟩))
  exact ⟨sub_neg.mp ((m.I.sub hE).neg hI), val_le hx, hθ',
    (m.lineFit hE T L (m.quadFit L)).neg h₁,
    (m.lineFit hE T X m.z).neg h₂, (m.lineFit hE T X (m.quadFit X)).neg h₃⟩

end Ouyang.Cells

namespace Ouyang.Cells

structure Span where
  c : ℤ
  w : ℤ

def Span.has (s : Span) (x : ℝ) := |D*x - s.c| ≤ (s.w:ℝ)

def Span.half (s : Span) (upper : Bool) : Span :=
  let r := (s.w+1)/2
  ⟨if upper then s.c+r else s.c-r,r⟩

lemma Span.split {s : Span} {x : ℝ} (h : s.has x) :
    (s.half false).has x ∨ (s.half true).has x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  have hw : s.w ≤ 2*((s.w+1)/2) := by omega
  have h' : (s.w:ℝ) ≤ 2*↑((s.w+1)/2) := by exact_mod_cast hw
  simp only [Span.half, Span.has, Bool.false_eq_true, if_false, if_true, Int.cast_add, Int.cast_sub,
    abs_le]
  rcases le_total ((D:ℝ)*x) (s.c:ℝ) with hcd|hcd
  · left; constructor <;> linarith
  · right; constructor <;> linarith

lemma Span.parameter {s : Span} {x : ℝ} (h : s.has x) :
    ∃ t : ℝ, |t| ≤ 1 ∧ D*x - s.c = s.w*t := by
  have hw := (abs_nonneg _).trans h
  rcases hw.eq_or_lt with hz|hp
  · refine ⟨0,by simp,?_⟩
    rw [mul_zero, ← abs_eq_zero]
    exact (h.trans hz.ge).antisymm (abs_nonneg _)
  · exact ⟨(D*x-s.c)/s.w,by rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]; exact h,
      (mul_div_cancel₀ _ hp.ne').symm⟩

structure Region where
  a : Span
  b : Span
  c : Span

def Region.has (v : Region) (t x y : ℝ) := v.a.has t ∧ v.b.has x ∧ v.c.has y

def Region.child (v : Region) (i : ℕ) (u : Bool) : Region :=
  match i with
  | 0 => ⟨v.a.half u,v.b,v.c⟩
  | 1 => ⟨v.a,v.b.half u,v.c⟩
  | _ => ⟨v.a,v.b,v.c.half u⟩

def Holds (j : ℕ) (v : Region) : Prop :=
  ∀ t x y, v.has t x y → Resolved j t x y

theorem join {j : ℕ} {v : Region} (i : ℕ)
    (h₁ : Holds j (v.child i false)) (h₂ : Holds j (v.child i true)) : Holds j v := by
  rintro t x y ⟨ht,hx,hy⟩
  rcases i with _|_|i
  · exact (Span.split ht).elim (fun h => h₁ _ _ _ ⟨h,hx,hy⟩) (fun h => h₂ _ _ _ ⟨h,hx,hy⟩)
  · exact (Span.split hx).elim (fun h => h₁ _ _ _ ⟨ht,h,hy⟩) (fun h => h₂ _ _ _ ⟨ht,h,hy⟩)
  · exact (Span.split hy).elim (fun h => h₁ _ _ _ ⟨ht,hx,h⟩) (fun h => h₂ _ _ _ ⟨ht,hx,h⟩)

def Region.T (v : Region) : Box := ⟨v.a.c,v.a.w,0,0,0,true⟩
def Region.X (v : Region) : Box := ⟨v.b.c,0,v.b.w,0,0,true⟩
def Region.Y (v : Region) : Box := ⟨v.c.c,0,0,v.c.w,0,true⟩

lemma Region.parameter {v : Region} {t x y : ℝ} (h : v.has t x y) :
    ∃ p : Site, Fits p v.T t ∧ Fits p v.X x ∧ Fits p v.Y y := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨i,hi,ei⟩ := Span.parameter a
  obtain ⟨j,hj,ej⟩ := Span.parameter b
  obtain ⟨k,hk,ek⟩ := Span.parameter c
  exact ⟨⟨i,j,k,hi,hj,hk⟩, fun _ => by simp [Box.lin,Region.T,ei],
    fun _ => by simp [Box.lin,Region.X,ej], fun _ => by simp [Box.lin,Region.Y,ek]⟩

def root (j : ℕ) : Region :=
  ⟨if j=3 then ⟨13750000000000000,3750000000000000⟩ else ⟨5000000000000000,5000000000000000⟩,
   ⟨35000000000000000,35000000000000000⟩,⟨35000000000000000,35000000000000000⟩⟩

theorem complete (h₀ : Holds 0 (root 0)) (h₁ : Holds 1 (root 1)) (h₂ : Holds 2 (root 2))
    (h₃ : Holds 3 (root 3)) : Coverage := by
  intro j hj t x y ht ht' hx hx' hy hy'
  have h : Holds j (root j) := by interval_cases j <;> assumption
  apply h t x y
  simp only [Region.has, root, Span.has, abs_le]
  by_cases e : j=3
  · norm_num [e,D] at ht ht' ⊢
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  · norm_num [e,D] at ht ht' ⊢
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

end Ouyang.Cells

section GrowthCheck

namespace Ouyang.Cells.Bernstein

/-- Integer scaling preserves the common affine coordinates without rounding. -/
def scale (n : ℕ) (b : Box) : Box :=
  ⟨n*b.a, n*b.x, n*b.y, n*b.z, n*b.r, b.ok⟩

lemma scale_fit {p : Site} {b : Box} {v : ℝ} (h : Fits p b v) (n : ℕ) :
    Fits p (scale n b) ((n:ℝ)*v) := by
  intro ok
  have he : D*((n:ℝ)*v) - (scale n b).a - (scale n b).lin p =
      (n:ℝ) * (D*v-b.a-b.lin p) := by
    simp only [scale, Box.lin, Int.cast_mul, Int.cast_natCast]
    ring
  rw [he, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  simp only [scale, Int.cast_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (h ok) (Nat.cast_nonneg _)

def row (a b c d e : Box) (i j k l m : ℕ) : Bool :=
  (scale i a + scale j b + scale k c + scale l d + scale m e).negtest

variable {p : Site} {a b c d e : Box} {A B C F G : ℝ}

lemma row_neg (ha : Fits p a A) (hb : Fits p b B) (hc : Fits p c C)
    (hd : Fits p d F) (he : Fits p e G) {i j k l m : ℕ} (ok : row a b c d e i j k l m) :
    (i:ℝ)*A+j*B+k*C+l*F+m*G < 0 :=
  (((((scale_fit ha i).add (scale_fit hb j)).add (scale_fit hc k)).add
    (scale_fit hd l)).add (scale_fit he m)).neg ok

lemma blend {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v)
    (h0 : A < 0) (h1 : B < 0) (h2 : C < 0) (h3 : F < 0) (h4 : G < 0) :
    A*u^4+B*u^3*v+C*u^2*v^2+F*u*v^3+G*v^4 < 0 := by
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [zero_add] at hs
    simpa using mul_neg_of_neg_of_pos h4 (pow_pos hs 4)
  · have ht := mul_neg_of_neg_of_pos h0 (pow_pos h 4)
    linear_combination ht + u^3*v*h1 + u^2*v^2*h2 + u*v^3*h3 + v^4*h4

lemma rescale {E r : ℝ} (h : -E ≤ r) (k : r ≤ 0) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 6 ∧ r = ((0-E)/6)*x := by
  rcases (show 0 ≤ E by linarith).eq_or_lt with he | he
  · exact ⟨0, le_rfl, by norm_num, by linarith⟩
  refine ⟨(-r*6)/E, div_nonneg (by linarith) he.le,
    (div_le_iff₀ he).mpr (by linarith), ?_⟩
  field_simp
  ring

end Ouyang.Cells.Bernstein

namespace Ouyang.Cells.Bernstein

/-- The unnormalized quartic Bernstein rows on [0,1], [1,2], [2,4], [4,6].
Each shared endpoint uses one row. -/
def controls (a b c d e : Box) : Bool :=
  let r := row a b c d e
  r 1 0 0 0 0 && r 4 1 0 0 0 && r 6 3 1 0 0 && r 4 3 2 1 0 &&
  r 1 1 1 1 1 && r 4 5 6 7 8 && r 6 9 13 18 24 && r 4 7 12 20 32 &&
  r 1 2 4 8 16 && r 4 10 24 56 128 && r 6 18 52 144 384 && r 4 14 48 160 512 &&
  r 1 4 16 64 256 && r 4 18 80 352 1536 && r 6 30 148 720 3456 &&
  r 4 22 120 648 3456 && r 1 6 36 216 1296

variable {p : Site} {a b c d e : Box} {A B C F G : ℝ}

set_option maxHeartbeats 1600000 in
lemma controls_sound (ha : Fits p a A) (hb : Fits p b B) (hc : Fits p c C)
    (hd : Fits p d F) (he : Fits p e G) (ok : controls a b c d e)
    {x : ℝ} (hx : 0 ≤ x) (hx6 : x ≤ 6) : poly4 A B C F G x < 0 := by
  simp only [controls, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16⟩ := ok
  have r {i j k l m : ℕ} (h : row a b c d e i j k l m) := row_neg ha hb hc hd he h
  unfold poly4
  rcases le_total x 1 with hx1 | hx1
  · have H := blend (sub_nonneg.mpr hx1) hx (by linarith only)
      (r h0) (r h1) (r h2) (r h3) (r h4)
    norm_num at H
    linear_combination H
  rcases le_total x 2 with hx2 | hx2
  · have H := blend (sub_nonneg.mpr hx2) (sub_nonneg.mpr hx1) (by linarith only)
      (r h4) (r h5) (r h6) (r h7) (r h8)
    norm_num at H
    linear_combination H
  rcases le_total x 4 with hx4 | hx4
  · have H := blend (sub_nonneg.mpr hx4) (sub_nonneg.mpr hx2) (by linarith only)
      (r h8) (r h9) (r h10) (r h11) (r h12)
    norm_num at H
    linear_combination H / 16
  · have H := blend (sub_nonneg.mpr hx6) (sub_nonneg.mpr hx4) (by linarith only)
      (r h12) (r h13) (r h14) (r h15) (r h16)
    norm_num at H
    linear_combination H / 16

/-- Substitute r = x times minus E over six. -/
def interval (E a b c d e : Box) : Bool :=
  let t := (0-E)/6
  let s := square t
  controls a (b*t) (c*s) (d*(s*t)) (e*square s)

lemma interval_sound {E : Box} {E' : ℝ} (hE : Fits p E E')
    (ha : Fits p a A) (hb : Fits p b B) (hc : Fits p c C)
    (hd : Fits p d F) (he : Fits p e G) (ok : interval E a b c d e) :
    ∀ r : ℝ, -E' ≤ r → r ≤ 0 → poly4 A B C F G r < 0 := by
  intro r hr hr'
  obtain ⟨x,hx,hx6,rfl⟩ := rescale hr hr'
  have t := ((show Fits p 0 0 by simpa using Fits.numeral p 0).sub hE).div
    (show Fits p 6 6 by simpa using Fits.numeral p 6)
  have s := t.square
  have H := controls_sound ha (hb.mul t) (hc.mul s) (hd.mul (s.mul t)) (he.mul s.square) ok hx hx6
  unfold poly4 square at H
  unfold poly4
  linear_combination H

end Ouyang.Cells.Bernstein

namespace Ouyang.Cells.Bernstein

variable {p : Site} {a b c : Box} {A B C : ℝ}

lemma blend2 {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v)
    (h0 : A < 0) (h1 : B < 0) (h2 : C < 0) :
    A*u^2+B*u*v+C*v^2 < 0 := by
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [zero_add] at hs
    simpa using mul_neg_of_neg_of_pos h2 (pow_pos hs 2)
  · have ht := mul_neg_of_neg_of_pos h0 (pow_pos h 2)
    linear_combination ht + u*v*h1 + v^2*h2

/-- The same four subintervals for a quadratic. -/
def controls2 (a b c : Box) : Bool :=
  let r (i j k : ℕ) := (scale i a + scale j b + scale k c).negtest
  r 1 0 0 && r 2 1 0 && r 1 1 1 && r 2 3 4 && r 1 2 4 &&
  r 2 6 16 && r 1 4 16 && r 2 10 48 && r 1 6 36

set_option maxHeartbeats 700000 in
lemma controls2_sound (ha : Fits p a A) (hb : Fits p b B) (hc : Fits p c C)
    (ok : controls2 a b c) {x : ℝ} (hx : 0 ≤ x) (hx6 : x ≤ 6) : A+B*x+C*x^2 < 0 := by
  simp only [controls2, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := ok
  have r {i j k : ℕ} (h : (scale i a + scale j b + scale k c).negtest) :=
    (((scale_fit ha i).add (scale_fit hb j)).add (scale_fit hc k)).neg h
  rcases le_total x 1 with hx1 | hx1
  · have H := blend2 (sub_nonneg.mpr hx1) hx (by linarith only) (r h0) (r h1) (r h2)
    norm_num at H
    linear_combination H
  rcases le_total x 2 with hx2 | hx2
  · have H := blend2 (sub_nonneg.mpr hx2) (sub_nonneg.mpr hx1) (by linarith only)
      (r h2) (r h3) (r h4)
    norm_num at H
    linear_combination H
  rcases le_total x 4 with hx4 | hx4
  · have H := blend2 (sub_nonneg.mpr hx4) (sub_nonneg.mpr hx2) (by linarith only)
      (r h4) (r h5) (r h6)
    norm_num at H
    linear_combination H / 4
  · have H := blend2 (sub_nonneg.mpr hx6) (sub_nonneg.mpr hx4) (by linarith only)
      (r h6) (r h7) (r h8)
    norm_num at H
    linear_combination H / 4

def interval2 (E a b c : Box) : Bool :=
  let t := (0-E)/6
  controls2 a (b*t) (c*square t)

lemma interval2_sound {E : Box} {E' : ℝ} (hE : Fits p E E')
    (ha : Fits p a A) (hb : Fits p b B) (hc : Fits p c C) (ok : interval2 E a b c) :
    ∀ r : ℝ, -E' ≤ r → r ≤ 0 → poly4 A B C 0 0 r < 0 := by
  intro r hr hr'
  obtain ⟨x,hx,hx6,rfl⟩ := rescale hr hr'
  have t := ((show Fits p 0 0 by simpa using Fits.numeral p 0).sub hE).div
    (show Fits p 6 6 by simpa using Fits.numeral p 6)
  have H := controls2_sound ha (hb.mul t) (hc.mul t.square) ok hx hx6
  unfold square at H
  unfold poly4
  linear_combination H

end Ouyang.Cells.Bernstein

namespace Ouyang.Cells
namespace Bernstein

def atMost (a b : Box) : Bool := a.ok && b.ok && decide (a.hi ≤ b.lo)

lemma atMost_sound {p : Site} {a b : Box} {x y : ℝ} (ha : Fits p a x) (hb : Fits p b y)
    (ok : atMost a b) : x ≤ y := by
  obtain ⟨h,hu⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have hw : (a.hi:ℝ) ≤ b.lo := by exact_mod_cast (of_decide_eq_true hu : a.hi ≤ b.lo)
  exact le_of_mul_le_mul_left ((ha.bounds h1).2.trans (hw.trans (hb.bounds h2).1)) D_pos_real

/-- Clear denominators in the five prefix sums before testing. -/
def pre (a b c d e : Box) : Bool :=
  let r := row a b c d e
  r 1 0 0 0 0 && r 2 1 0 0 0 && r 6 3 2 0 0 && r 12 6 4 3 0 && r 60 30 20 15 12

lemma pre_sound {p : Site} {a b c d e : Box} {A B C F G : ℝ}
    (ha : Fits p a A) (hb : Fits p b B) (hc : Fits p c C) (hd : Fits p d F) (he : Fits p e G)
    (ok : pre a b c d e) : prefixes A B C F G := by
  simp only [pre, Bool.and_eq_true, and_assoc] at ok
  obtain ⟨h0,h1,h2,h3,h4⟩ := ok
  have t0 := row_neg ha hb hc hd he h0
  have t1 := row_neg ha hb hc hd he h1
  have t2 := row_neg ha hb hc hd he h2
  have t3 := row_neg ha hb hc hd he h3
  have t4 := row_neg ha hb hc hd he h4
  norm_num at t0 t1 t2 t3 t4
  exact ⟨t0, by linear_combination t1/2, by linear_combination t2/6,
    by linear_combination t3/12, by linear_combination t4/60⟩

end Bernstein

open Bernstein

def growthOK (b : Data Box) (E q a θ L : Box) : Bool :=
  let j := b.I*(b.z*(1+q+a)+θ*(1-b.s)+L)-θ*b.s
  let c0 := j+q*b.e
  let c1 := L+a*b.e-q*b.β
  let c2 := θ+b.e-a*b.β+q*b.ρ
  let c3 := a*b.ρ-b.β
  (atMost b.E1 E || atMost b.E2 E) &&
    atMost 0 E && atMost 0 q && atMost 0 a && atMost 0 θ &&
    pre c0 c1 c2 c3 b.ρ && interval E c0 c1 c2 c3 b.ρ &&
    interval2 E (j-q*b.z) (L-a*b.z) (θ-b.z)

set_option maxHeartbeats 900000 in
theorem growthOK_sound {p : Site} {b : Data Box} {d : Data ℝ}
    {E q a θ L : Box} {E' q' a' θ' L' : ℝ}
    (h : Agrees p b d) (hE : Fits p E E') (hq : Fits p q q')
    (ha : Fits p a a') (ht : Fits p θ θ') (hl : Fits p L L')
    (ok : growthOK b E q a θ L) : Success d := by
  simp only [growthOK, Bool.and_eq_true, Bool.or_eq_true, and_assoc] at ok
  obtain ⟨hbound,_,hq0,ha0,ht0,hs,hp,hb⟩ := ok
  have h0 : Fits p 0 0 := by simpa using Fits.numeral p 0
  have h1 : Fits p 1 1 := by simpa using Fits.numeral p 1
  have hj := (h.I.mul (((h.z.mul ((h1.add hq).add ha)).add
    (ht.mul (h1.sub h.s))).add hl)).sub (ht.mul h.s)
  have hc0 := hj.add (hq.mul h.e)
  have hc1 := (hl.add (ha.mul h.e)).sub (hq.mul h.β)
  have hc2 := ((ht.add h.e).sub (ha.mul h.β)).add (hq.mul h.ρ)
  have hc3 := (ha.mul h.ρ).sub h.β
  refine Or.inr (Or.inr (Or.inr ⟨E', q', a', θ', L',
    hbound.imp (atMost_sound h.E1 hE) (atMost_sound h.E2 hE), ?_⟩))
  exact ⟨atMost_sound h0 hq hq0, atMost_sound h0 ha ha0, atMost_sound h0 ht ht0,
    pre_sound hc0 hc1 hc2 hc3 h.ρ hs, interval_sound hE hc0 hc1 hc2 hc3 h.ρ hp,
    interval2_sound hE (hj.sub (hq.mul h.z)) (hl.sub (ha.mul h.z)) (ht.sub h.z) hb⟩

end Ouyang.Cells

end GrowthCheck

namespace Ouyang.Cells

structure Coefficients where
  q : ℤ
  a : ℤ
  θ : ℤ
  L : ℤ

/-- Candidate weights only. Each use is subject to the integer weight test. -/
def weightTable : ℕ → Weights
  | 0 => ⟨63000000000000000,44800000000000000,67334400000000000,130988025000000000,75131882000000000⟩
  | 1 => ⟨66500000000000000,49000000000000000,65904300000000000,141265824000000000,80727934000000000⟩
  | 2 => ⟨70000000000000000,52500000000000000,65201500000000000,150302586000000000,85732136000000000⟩
  | 3 => ⟨63000000000000000,34300000000000000,78969100000000000,111689557000000000,65740395000000000⟩
  | 4 => ⟨56000000000000000,25200000000000000,88307100000000000,88781098000000000,53126262000000000⟩
  | 5 => ⟨59500000000000000,15400000000000000,121201500000000000,68728604000000000,42808871000000000⟩
  | 6 => ⟨59500000000000000,31500000000000000,80284400000000000,103756023000000000,61224989000000000⟩
  | 7 => ⟨66500000000000000,44800000000000000,69561100000000000,133838523000000000,77190673000000000⟩
  | 8 => ⟨63000000000000000,38500000000000000,73738000000000000,119612094000000000,69649118000000000⟩
  | 9 => ⟨70000000000000000,45500000000000000,71070300000000000,137891467000000000,79812278000000000⟩
  | 10 => ⟨59500000000000000,21000000000000000,101619700000000000,81971995000000000,49989996000000000⟩
  | _ => ⟨56000000000000000,18900000000000000,104257300000000000,75198802000000000,46008690000000000⟩

def growthTable : ℕ → Coefficients
  | 6 => ⟨5443200000000000,47302500000000000,3377500000000000,1904700000000000⟩
  | 18 => ⟨5393500000000000,47670000000000000,3278100000000000,1789200000000000⟩
  | _ => ⟨5092500000000000,47401900000000000,3410400000000000,1844500000000000⟩

end Ouyang.Cells

namespace Ouyang.Cells

def basis (n : ℕ) : ℤ := (n:ℤ)*(D/10000)

def chooseTest (b : Data Box) (r : ℕ) : ℕ → Bool
  | 0 => b.z.negtest
  | 1 => varianceOK b (basis (r%10000)) (basis (r/10000))
  | 2 => lineOK b b.E1 (basis (r%10000)) (basis (r/10000%10000))
      ((↑(r/100000000%4000)-2000:ℤ)*(D/10000)) ((↑(r/400000000000):ℤ)*(D/1000))
  | 3 => lineOK b b.E2 (basis (r%10000)) (basis (r/10000%10000))
      ((↑(r/100000000%4000)-2000:ℤ)*(D/10000)) ((↑(r/400000000000):ℤ)*(D/1000))
  | _ =>
    let u := growthTable (r%40)
    growthOK b (Box.point (basis (r/40))) (Box.point u.q) (Box.point u.a)
      (Box.point u.θ) (Box.point u.L)

theorem chooseTest_sound {p : Site} {b : Data Box} {d : Data ℝ} (m : Agrees p b d)
    {r k : ℕ} (ok : chooseTest b r k) : Success d := by
  rcases k with _|_|_|_|k
  · exact .inl (m.z.neg ok)
  · exact varianceOK_sound m (l := basis (r%10000)) (h := basis (r/10000)) ok
  · rw [chooseTest] at ok
    exact lineOK_sound m m.E1 (.inl rfl) ok
  · rw [chooseTest] at ok
    exact lineOK_sound m m.E2 (.inr rfl) ok
  · let u := growthTable (r%40)
    exact growthOK_sound m (valid p (basis (r/40))) (valid p u.q) (valid p u.a)
      (valid p u.θ) (valid p u.L) ok

/-- Weight, scale, and cut are determined by a mixed-radix index.
Every possible index is safe, since all the required inequalities are tested. -/
def ticket (j : ℕ) (v : Region) (n : ℕ) : Bool :=
  let w := weightTable (n/5%16)
  let d := basis (n/80%10000)
  let a := chart j v.T v.X
  let b := data v.T a.1 a.2 v.Y (Box.point w.U) (Box.point w.w) (Box.point w.T)
    (Box.point w.J) (Box.point w.N) (Box.point d)
  weightTest w && (decide (0 < d) && chooseTest b (n/800000) (n%5))

theorem ticket_sound {j : ℕ} {v : Region} {n : ℕ} (ok : ticket j v n) : Holds j v := by
  intro t x y h
  obtain ⟨p,ht,hx,hy⟩ := Region.parameter h
  obtain ⟨hA,hm⟩ := Fits.chart j ht hx
  let w := weightTable (n/5%16)
  let d := basis (n/80%10000)
  have hv := agrees_data ht hA hm hy (valid p w.U) (valid p w.w) (valid p w.T)
    (valid p w.J) (valid p w.N) (valid p d)
  obtain ⟨hw,hd⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hd,hb⟩ := Bool.and_eq_true_iff.mp hd
  exact ⟨_,_,_,_,_,_, weightTest_sound w d hw (of_decide_eq_true hd),
    chooseTest_sound hv hb⟩

end Ouyang.Cells

namespace Ouyang.Cells

/-- A prefix traversal. Codes below three bisect one coordinate.
Larger codes certify the next pending box. The traversal must consume the whole stack. -/
def run (j : ℕ) : List ℕ → List Region → Bool
  | [], [] => true
  | a::s, v::q =>
    if a < 3 then run j s (v.child a false :: v.child a true :: q)
    else ticket j v (a-3) && run j s q
  | _, _ => false

theorem run_sound {j : ℕ} {s : List ℕ} {q : List Region} (ok : run j s q) :
    ∀ v ∈ q, Holds j v := by
  induction s generalizing q with
  | nil => cases q <;> simp [run] at *
  | cons a s ih =>
    cases q with
    | nil => simp
    | cons v q =>
      by_cases h : a < 3
      · rw [run,if_pos h] at ok
        have hs := ih ok
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact join a (hs _ List.mem_cons_self) (hs _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      · rw [run,if_neg h] at ok
        obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ticket_sound ha
        · exact ih hb w hw

theorem stamp {j : ℕ} {v : Region} (s : List ℕ) (ok : run j s [v]) : Holds j v :=
  run_sound ok v List.mem_cons_self

end Ouyang.Cells

namespace Ouyang.Cells

/- The four closed charts are subdivided into 243, 785, 2016 and 24 boxes.
Each stamp checks a complete subtree. The joins account for both halves
of every remaining split. No external computation is trusted. -/

set_option maxRecDepth 6000 in
set_option maxHeartbeats 180000000 in
private theorem coverChart0 : Holds 0 (root 0) :=
  (join 2
   (join 0
    (join 2
     (stamp [0,2,238978,0,237138,216243,222738] (by decide +kernel))
     (join 0
      (join 2
       (stamp [0,2,50593586617444,52889159428899,225458] (by decide +kernel))
       (stamp [0,0,56121194610884,58425152209124,0,60705104207284,62945052205204] (by decide +kernel)))
      (stamp [0,0,57929169819059,202723,212338] (by decide +kernel))))
    (stamp [0,2,195043,2,191763,189283,180003] (by decide +kernel)))
   (join 0
    (join 2
     (join 0
      (join 2
       (stamp [0,0,252931808665673805446,251034131177613004086,0,249136533673545802566,247238936153474600885] (by decide +kernel))
       (stamp [0,0,221225559226412184851,213253720522546613141,0,192788122354448998406,175857408338119410261] (by decide +kernel)))
      (join 2
       (stamp [0,0,245661578609400199045,63417133810419,1,205458,208578] (by decide +kernel))
       (join 0
        (stamp [2,0,238920457937511396246,213675500513425794486,0,224507493201865794566,209496378009634605941] (by decide +kernel))
        (stamp [0,1,238644386897237790566,235436305425310593126,0,69273133803299,68929185789364] (by decide +kernel)))))
     (join 0
      (join 2
       (join 0
        (stamp [0,0,210636038346732181331,206162118410769784491,0,207773720442668184011,201706280386786595526] (by decide +kernel))
        (stamp [0,0,204277722610658594966,206209164610552194406,1,205268525954484192886,198224203738669794086] (by decide +kernel)))
       (join 0
        (join 0
         (join 1
          (join 0
           (stamp [0,0,161134571777,161422571697,0,161710571537,161998571457] (by decide +kernel))
           (stamp [0,0,162286581212,162574581132,0,162862581052,163150580892] (by decide +kernel)))
          (join 0
           (stamp [0,0,161134571777,161454571697,0,161742571617,162062571617] (by decide +kernel))
           (stamp [0,0,162350571537,162670571457,0,162990571377,163278571297] (by decide +kernel))))
         (join 2
          (stamp [0,0,196875478810996993526,199121160194908193286,1,202650762138764992726,196248600290932193286] (by decide +kernel))
          (join 0
           (join 0
            (stamp [1,2,193668438499085792166,163214569937,0,162980980332,163268980252] (by decide +kernel))
            (stamp [1,2,197834200482941791926,163854569697,0,163588980172,163908980172] (by decide +kernel)))
           (join 1
            (stamp [2,190801478819054579851,0,164366579212,185999398667168978971] (by decide +kernel))
            (stamp [0,0,164228980092,164516980012,1,187920279331119379691,165188980012] (by decide +kernel))))))
        (join 0
         (join 0
          (join 0
           (stamp [2,202978203674708992646,1,187287879723104979131,1,191766041194988979531,185364839467150579851] (by decide +kernel))
           (stamp [1,183459239339159369776,1,187297080587069780011,181535959035213770576] (by decide +kernel)))
          (stamp [1,0,186665160987051379291,180591880043209790646,2,202990845370630592406,0,181536919675192979291,185382681571056979131] (by decide +kernel)))
         (join 2
          (stamp [0,184763720515029779691,177095561523027390886] (by decide +kernel))
          (stamp [1,0,180595160611139377851,181887642499067388806,0,0,178988840499223390646,183474442531072190406,168446840595253782521] (by decide +kernel))))))
      (join 2
       (join 0
        (stamp [0,1,210092290634230591366,203686768482396992886,1,206276374842023389686,187709412666178591606] (by decide +kernel))
        (join 0
         (stamp [0,191572536937956177771,2,227428224745452189286,214297020321788987926] (by decide +kernel))
         (stamp [1,2,229691028649280986406,213684065849496177881,2,226161186833374589366,194789982577692188086] (by decide +kernel))))
       (join 0
        (join 0
         (stamp [1,0,185744844866876977291,180636686674804188086,2,167830924274821778971,0,180934603643012977931,175185565242953789046] (by decide +kernel))
         (stamp [1,0,184808849578620987366,196022212938400175131,2,176817250362455381961,0,186077008202759388486,189608450794600987926] (by decide +kernel)))
        (join 1
         (join 0
          (stamp [0,191554775242280174331,2,215890783425720985446,201480698490116184246] (by decide +kernel))
          (stamp [1,0,208540543329848983286,215593345425755382246,0,205655742049931384566,207904064137833783686] (by decide +kernel)))
         (join 0
          (stamp [2,2,207558697457999388566,181002135866152980441,0,185460053178463387286,194753816082292975211] (by decide +kernel))
          (stamp [0,1,202450860650024985926,193801899114132187286,0,197965181042032986086,198294062521962574251] (by decide +kernel))))))))
    (join 2
     (join 0
      (stamp [0,2,189283,0,200498,185683,171928] (by decide +kernel))
      (stamp [1,172003,178803] (by decide +kernel)))
     (join 0
      (join 2
       (join 0
        (join 1
         (stamp [0,0,225224151313276984246,2,183683,225871434329160982566,193698] (by decide +kernel))
         (stamp [0,0,221053029185387387526,220744790809323386646,2,185923,1,196258,219793913553218585766] (by decide +kernel)))
        (stamp [1,177843,2,183043,194338] (by decide +kernel)))
       (join 0
        (join 1
         (join 2
          (stamp [0,0,215928388937492182566,216585911713372174361,0,1,220757196033194579526,218830714905245781366,172278] (by decide +kernel))
          (join 0
           (stamp [1,0,210801268513616980726,205373270865522568651,0,208235587241689782246,209844229233603381366] (by decide +kernel))
           (join 0
            (stamp [1,1,215309995065332171081,213701833569404179046,1,212738552937436179926,211455272281469780886] (by decide +kernel))
            (join 0
             (stamp [1,1,215318557161265766411,215311676241294578246,2,215952876377242579926,212424154593372979446] (by decide +kernel))
             (stamp [2,164208,1,162928,1,214032396793277778406,230992796129309779446] (by decide +kernel))))))
         (join 2
          (join 0
           (stamp [1,206331188345533777161,203765587025614578681] (by decide +kernel))
           (stamp [1,0,216584233689306583206,216276475481236182326,0,214337672369376185046,214029434129304184246] (by decide +kernel)))
          (join 0
           (stamp [1,0,205349905857773783846,206958067841684983046,0,202144144353869785366,197355586761766573211] (by decide +kernel))
           (join 1
            (stamp [0,1,210171991593507381766,208888630881547382646,0,209859592905458581526,1,211787595225352980646,210823994505390581606] (by decide +kernel))
            (stamp [0,1,207605350137589783526,206001989361636184406,2,209221992625428983526,0,212414151665532183206,207296152593491382806] (by decide +kernel))))))
        (join 1
         (join 0
          (join 2
           (stamp [177683] (by decide +kernel))
           (join 1
            (stamp [161808] (by decide +kernel))
            (stamp [0,1,163648,0,0,213715997193266579286,171878,158493,177363] (by decide +kernel))))
          (stamp [174963] (by decide +kernel)))
         (join 0
          (join 2
           (stamp [1,169688,1,194898,168688] (by decide +kernel))
           (join 1
            (join 0
             (join 0
              (stamp [2,213398396889234580886,1,211791516385305779926,210507755657342580966] (by decide +kernel))
              (stamp [1,165248,0,213706796713298580886,2,180883,211155517337272980406] (by decide +kernel)))
             (stamp [165088] (by decide +kernel)))
            (join 2
             (stamp [0,1,230675836153272182246,216592075409310583206,167168] (by decide +kernel))
             (join 0
              (join 1
               (stamp [0,209224074905382581926,1,210191116481312181286,209549196089332181766] (by decide +kernel))
               (stamp [2,209224474609374582886,0,213063114209420982806,207945035137381782406] (by decide +kernel)))
              (join 1
               (stamp [0,1,166208,0,210193757193285781526,166608,173398] (by decide +kernel))
               (join 0
                (stamp [2,253717436985273782326,0,208589596305331382166,1,209233597313284981686,208591596905306582246] (by decide +kernel))
                (stamp [1,166768,0,1,167248,0,208914477441284182326,167408,174598] (by decide +kernel))))))))
          (stamp [1,167448,0,166608,180483] (by decide +kernel))))))
      (stamp [0,2,175603,1,171283,169718,170003] (by decide +kernel))))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 180000000 in
private theorem coverChart1 : Holds 1 (root 1) :=
  (join 2
   (join 0
    (join 2
     (join 0
      (stamp [2,301388,0,295868,237538] (by decide +kernel))
      (stamp [2,238578,0,220803,219123] (by decide +kernel)))
     (join 0
      (join 0
       (stamp [0,0,55681081829299,54089188229219,2,51289521817604,253625408337550626100] (by decide +kernel))
       (join 2
        (stamp [0,54441150631859,231378] (by decide +kernel))
        (stamp [2,0,53953413813044,57017110627219,0,53665307424659,52625406624579] (by decide +kernel))))
      (join 2
       (stamp [0,1,212163,219843,267733] (by decide +kernel))
       (join 0
        (stamp [0,1,62809080208164,61257139414564,0,225458,225298] (by decide +kernel))
        (stamp [1,219378,2,217043,229378] (by decide +kernel))))))
    (join 2
     (stamp [0,1,209283,227363,1,201843,228483] (by decide +kernel))
     (join 0
      (stamp [1,0,204803,202003,2,236578,0,216963,218083] (by decide +kernel))
      (stamp [1,197603,2,223523,234658] (by decide +kernel)))))
   (join 0
    (join 2
     (join 0
      (join 2
       (join 0
        (stamp [0,0,54569337806164,262535414137401006406,2,220957885761895407766,229908442770117019301] (by decide +kernel))
        (stamp [0,1,247851493289562605126,244327091697648208406,1,243391654417558604485,220665092681649809206] (by decide +kernel)))
       (join 0
        (stamp [0,0,237216684762071401446,229546523746197801686,0,221876362594333001926,213886121258482602166] (by decide +kernel))
        (stamp [0,1,187027001034553000806,188941800850533795801,1,167846525106292992441,2,235043492761727405926,215830286658213803926] (by decide +kernel))))
      (join 2
       (join 0
        (join 1
         (stamp [0,195091815657539403845,2,65625032204004,61993257802084] (by decide +kernel))
         (stamp [0,191242773761637009925,1,66001061008724,64905107412564] (by decide +kernel)))
        (join 1
         (stamp [0,2,203123,63585213001284,214898] (by decide +kernel))
         (stamp [0,1,68041000209044,66769053813604,2,213043,62905263411044] (by decide +kernel))))
       (join 0
        (join 1
         (stamp [0,2,235390536121595400886,219377410826001799046,1,233167260401506597606,231561259369551401206] (by decide +kernel))
         (stamp [2,0,231541414233694606806,228678935745652207606,0,213608288386157804886,191883491769985797241] (by decide +kernel)))
        (join 1
         (stamp [0,1,231908383009412196566,230300861865457000966,1,2,72184945796244,68649177794724,229360384369359400566] (by decide +kernel))
         (stamp [0,1,228373420529519405286,225805979001600209606,1,227111262873425805686,224542141161514610726] (by decide +kernel))))))
     (join 0
      (join 2
       (join 0
        (join 0
         (stamp [0,0,215429319978637797206,209994199154740997366,0,214157640802580185451,209362840050676985531] (by decide +kernel))
         (stamp [0,1,207131400306688185051,202009878802813776256,1,203942120858707385051,198823079458852991321] (by decide +kernel)))
        (join 0
         (stamp [1,0,201712761570708184971,193723320610873797046,0,195632759890874591881,193722360554872192361] (by decide +kernel))
         (stamp [1,0,194053561858813796886,187663883130750596806,0,192451881386851392841,168138280930922588891] (by decide +kernel))))
       (join 0
        (join 2
         (join 0
          (join 0
           (stamp [1,1,204533157706882582411,207732038386797772656,0,160110594487,208055239378780182891] (by decide +kernel))
           (stamp [0,1,208061080242745782571,205180199394820183211,1,206786440634749782571,202625239490851383531] (by decide +kernel)))
          (join 0
           (stamp [1,0,205511721090748982571,193998438755040194566,0,200710199666874583851,198795079930888984091] (by decide +kernel))
           (stamp [1,0,194323559602996194566,194968680442952194566,0,197520040258895384411,196245000658894584651] (by decide +kernel))))
         (join 0
          (join 0
           (join 0
            (stamp [0,0,160462580892,160622580972,0,160814571137,161006571217] (by decide +kernel))
            (join 0
             (stamp [1,161294571137,2,160548993527,161102580892] (by decide +kernel))
             (stamp [2,1,160836993207,160836993687,1,161390580572,161518571217] (by decide +kernel))))
           (join 0
            (join 1
             (stamp [2,0,161124993207,161444993207,0,161774570817,162094570817] (by decide +kernel))
             (stamp [0,1,161796981452,161838581772,1,162116981532,162158581932] (by decide +kernel)))
            (join 1
             (stamp [0,1,162372980812,162404981292,1,162692980812,162734581292] (by decide +kernel))
             (stamp [0,1,162446581692,162478582092,1,162766581772,162798582332] (by decide +kernel)))))
          (join 0
           (join 1
            (join 0
             (stamp [1,0,163012980812,163332980732,0,163054581372,163342581372] (by decide +kernel))
             (stamp [1,0,163620980732,163950580732,0,163662581452,163982581532] (by decide +kernel)))
            (join 0
             (stamp [1,0,163086581932,163406582012,0,163310572577,163662572737] (by decide +kernel))
             (stamp [1,0,163726582172,164270572337,2,163556983292,0,163598582492,163918582652] (by decide +kernel))))
           (join 1
            (join 0
             (stamp [1,0,164270580652,164590580652,0,164302581532,164622581612] (by decide +kernel))
             (stamp [1,0,164910580652,165230580572,0,164942581612,165262581692] (by decide +kernel)))
            (join 2
             (stamp [0,0,190150838723098583131,189833319043088183291,1,195277721002929783051,190476279587057784011] (by decide +kernel))
             (join 0
              (stamp [1,0,164174582012,164494582092,0,164238582892,164558583052] (by decide +kernel))
              (stamp [1,0,164846582252,165166582332,0,165230573137,165582573297] (by decide +kernel))))))))
        (join 2
         (join 0
          (join 1
           (stamp [0,1,197857322218830593846,193375400882944195206,1,199787884314713793686,195945403034816195366] (by decide +kernel))
           (stamp [0,1,197213161770829784411,192091480202966585691,1,190822921450949796966,192740921834888186331] (by decide +kernel)))
          (join 1
           (stamp [2,0,198199644274693794886,198849885858611394806,0,184121880707076978531,182525241195032182011] (by decide +kernel))
           (stamp [0,1,193392363530824997446,187309401602987399366,1,195321805466712997766,189878283642861000086] (by decide +kernel))))
         (join 0
          (join 1
           (join 0
            (join 2
             (stamp [1,186648999227101770976,0,190805080635036994006,192410121882957794086] (by decide +kernel))
             (join 1
              (stamp [0,0,183759478923204980251,185682199803142580171,1,189526761403016979771,186645800579089780491] (by decide +kernel))
              (stamp [0,0,165412981372,165749781372,1,183444919579180981131,180884598971238571776] (by decide +kernel))))
            (join 1
             (stamp [2,189539641554964980731,0,179932279267236170256,182177240619145780011] (by decide +kernel))
             (stamp [0,1,182172759883184181451,179939799731272978611,1,185058041523069781531,181536840419168982251] (by decide +kernel))))
           (join 2
            (join 0
             (stamp [1,0,195602681874888983211,186968040251100995526,0,190801080443016184411,191125881306973784731] (by decide +kernel))
             (stamp [1,0,189212761499018595686,190817482658946595926,0,181850439347212197286,184414920699116997606] (by decide +kernel)))
            (join 0
             (join 1
              (join 0
               (stamp [0,165806572497,2,165141794727,165749782412] (by decide +kernel))
               (stamp [2,183123879147191382891,0,166421772497,1,186003080707102582251,182482119611203382891] (by decide +kernel)))
              (join 0
               (stamp [0,2,186316039371146583771,165486583372,1,165796983452,165828984012] (by decide +kernel))
               (stamp [1,0,166133783612,166453783772,0,166197784252,166517784412] (by decide +kernel))))
             (join 1
              (stamp [0,1,179929079347242572576,0,182165799907192183211,183448280643140983291,1,182173160595156982731,178013319563260973456] (by decide +kernel))
              (join 0
               (join 1
                (stamp [0,178653559435318580211,178967239323264184011] (by decide +kernel))
                (stamp [2,187606281267043384891,0,1,180242839355247384251,178643559043286574416,1,181845160115194584411,179284599395261784811] (by decide +kernel)))
               (stamp [2,178971479315244184811,1,2,185690201499067384171,177057959699325780371,0,178008759475280174576,178969559939240984971] (by decide +kernel)))))))
          (join 1
           (join 0
            (stamp [1,0,179625240435188980251,182830762099072180091,2,187627882290962582331,0,177380119851248181611,181225321571122581611] (by decide +kernel))
            (stamp [1,0,177076041115217791846,180921402923083391766,0,178033081291171382011,180918362827064182091] (by decide +kernel)))
           (join 0
            (join 1
             (stamp [0,1,180580760811165783211,175780999571291373936,1,183465722315062583371,179304361051174584331] (by decide +kernel))
             (join 2
              (stamp [0,186019401891038598006,187623802994968198326] (by decide +kernel))
              (stamp [0,1,175777239595295374416,0,178653160179234585291,179935480907183385531,1,179300361027181784891,174823479947322590041] (by decide +kernel))))
            (join 0
             (stamp [2,176439800531254581651,1,174827480339263383691,1,181545162443084985131,177063560995214586091] (by decide +kernel))
             (stamp [1,173239080571301788441,1,180272442595095385771,175150761027236186811] (by decide +kernel)))))))))
      (join 2
       (join 0
        (join 1
         (join 0
          (stamp [1,180002926722503383051,173922764938636985691] (by decide +kernel))
          (stamp [2,1,225148698977684995126,223222777865737798646,1,208817253546116993606,205931252138200197126] (by decide +kernel)))
         (join 0
          (stamp [0,167827801970878589371,2,221280534705891403286,200469008026452201526] (by decide +kernel))
          (stamp [2,1,220976776585806602166,218090935137891405686,1,202405330442310600566,197599488450450604006] (by decide +kernel))))
        (join 1
         (join 0
          (stamp [2,1,224210061825572994246,222602540601625798486,1,209478696849960992806,207231175378039396966] (by decide +kernel))
          (stamp [1,0,217180463009647392806,217191264489583392326,2,221662303337512998246,188691018521884996806] (by decide +kernel)))
         (join 2
          (stamp [0,1,220355099193697802726,217467657593788206886,1,219413101769587403206,216844140001684208086] (by decide +kernel))
          (stamp [0,1,203703733634144201126,199216371594279405206,1,198281896681988201606,181312934538122606406] (by decide +kernel)))))
       (join 0
        (join 1
         (join 0
          (join 1
           (stamp [0,0,178692442691092980491,181257964146993780331,2,204630371898321792726,170381083523068979451] (by decide +kernel))
           (stamp [0,2,200775408810500195606,0,176442602099173794086,179647643723055394166,0,171655163147100182811,177428444555003382811] (by decide +kernel)))
          (join 1
           (stamp [0,2,205281013682232992406,175192206402875379211,1,184484130658606590486,182560929762665792246] (by decide +kernel))
           (stamp [0,1,184473487362800182091,176466926234888983531,1,187364129778653781931,179997168730730583611] (by decide +kernel))))
         (join 2
          (join 0
           (stamp [1,0,196611247306609798166,198220529082512198486,0,191807005514749000726,193415727290647401366] (by decide +kernel))
           (stamp [1,0,199189890802419398886,200159092466330599126,0,194704368978551402006,195672930602461002646] (by decide +kernel)))
          (join 0
           (join 1
            (stamp [0,0,175159881547203384331,177724843059096184491,1,177411483699076196326,167485082011221797766] (by decide +kernel))
            (stamp [0,2,179961082451059387131,0,172277960899306590601,173558361755217786571,0,164601481003304987211,172930042611184187531] (by decide +kernel)))
           (join 1
            (stamp [0,1,182540926578875396566,178698205250982598166,1,186070449034716196886,182867327826807398566] (by decide +kernel))
            (stamp [0,1,169091483635116999766,169091723667114588651,1,179344206442916200326,178384606250937789291] (by decide +kernel))))))
        (join 1
         (join 0
          (join 1
           (stamp [0,1,187055092986470590006,185131572122524192006,1,189628695874301777851,188345015050349779771] (by decide +kernel))
           (stamp [0,1,183534692018524981851,182567411010594583611,2,204665337410059395526,2,197617655506244194486,181615812738501781771] (by decide +kernel)))
          (join 2
           (stamp [1,0,207244140569901790886,207255022233823390406,0,204995339033978595446,205325340633900195366] (by decide +kernel))
           (join 1
            (stamp [0,1,198596139066128188486,197631738250168990726,1,199567341058028188006,198602380218067390406] (by decide +kernel))
            (stamp [0,1,196027337354217793046,194422936386274595286,1,197317579298114592886,195712778306169795286] (by decide +kernel)))))
         (join 2
          (join 0
           (stamp [1,0,200808374098244999446,201457495690162599766,0,196641412178375403286,197289813698293003926] (by decide +kernel))
           (stamp [1,0,201786617242081800006,202435738770004200326,0,197938135178213804566,198266376618137805126] (by decide +kernel)))
          (join 0
           (join 1
            (stamp [0,1,188639891266578597126,185756370106661798966,1,190569253346454597286,188325412202532999366] (by decide +kernel))
            (stamp [0,1,182552928810758600886,173905487346873002726,1,185441570946623401446,176793809546727403446] (by decide +kernel)))
           (join 1
            (stamp [0,1,192498615330340197526,189934374178415399766,1,193787977226233797686,191543256058306600086] (by decide +kernel))
            (stamp [0,1,187370132922501801926,179041971546601004166,1,188978614794390602486,180970053418485804886] (by decide +kernel))))))))))
    (join 2
     (join 0
      (join 1
       (join 0
        (join 0
         (stamp [2,200323,1,207458,2,200963,69921124999444] (by decide +kernel))
         (stamp [1,194403,184448] (by decide +kernel)))
        (stamp [1,192243,183568] (by decide +kernel)))
       (join 2
        (stamp [0,1,209683,230898,1,210083,218403] (by decide +kernel))
        (join 0
         (join 1
          (stamp [0,0,70593084205924,71657045806084,2,207203,70593102605524] (by decide +kernel))
          (stamp [0,226160544385351420046,2,213923,226487508585197012086] (by decide +kernel)))
         (stamp [1,189248,2,215603,1,198168,197088] (by decide +kernel)))))
      (join 1
       (stamp [2,207218,0,192963,190723] (by decide +kernel))
       (stamp [2,0,215603,217043,0,1,207443,216963,194848] (by decide +kernel))))
     (join 0
      (join 1
       (join 2
        (join 0
         (join 1
          (join 0
           (stamp [0,210482065969520191846,2,73457086591924,219447429737351390726] (by decide +kernel))
           (stamp [2,204018,1,218187192153264188246,217860551329287391446] (by decide +kernel)))
          (join 0
           (stamp [0,215271424449581797286,214961265833519397126] (by decide +kernel))
           (stamp [2,1,74137055395924,73233085799204,1,217213910425317794646,216567349457355397846] (by decide +kernel))))
         (join 1
          (stamp [2,189283,0,173248,187523] (by decide +kernel))
          (stamp [0,0,2,197283,216905432273232996006,179968,187878] (by decide +kernel))))
        (join 0
         (join 1
          (join 2
           (join 0
            (stamp [0,207585903889745789926,2,214959508713454589766,209194306569616989206] (by decide +kernel))
            (stamp [1,0,213051111065420187446,212742472761348986806,0,212724710225445790486,212415431873374590086] (by decide +kernel)))
           (join 0
            (stamp [0,1,195094543001931387446,199253102137969790086,1,2,208232227873624987206,201827345585803386646,195099904017875389766] (by decide +kernel))
            (join 1
             (join 0
              (stamp [1,198958708665661785606,203759508225676187126] (by decide +kernel))
              (stamp [2,208254951409468186006,1,2,207613032217468184886,204730631193545784566,204408310537568986326] (by decide +kernel)))
             (stamp [0,2,207597108769575389606,201512226537749789046,1,205043269601606588166,203443749097624989766] (by decide +kernel)))))
          (join 2
           (stamp [0,0,205655262217822595286,205665263769746595206,0,199275185305672995046,1,211768550913408993286,210801749881450596486] (by decide +kernel))
           (join 0
            (stamp [0,1,198287821186015392726,196682540162069795286,1,198938063033920192566,197652301977974595286] (by decide +kernel))
            (join 1
             (stamp [2,0,206950787817612992646,206961029489535392406,0,200545905529792992086,200876227289706591846] (by decide +kernel))
             (stamp [0,198302063745882595286,2,205994228417580995606,199589426153758594966] (by decide +kernel))))))
         (join 1
          (join 2
           (join 0
            (stamp [1,2,178598,0,213071355057251385926,173688,0,212426233513304189606,212117115129233789206] (by decide +kernel))
            (stamp [171168] (by decide +kernel)))
           (join 0
            (join 1
             (join 2
              (stamp [0,1,209868314793328184566,209864474329339386246,1,168928,209555836073264985686] (by decide +kernel))
              (join 0
               (stamp [1,0,212740553521441784246,1,207943355001382583526,213065434761387384326,0,206336793049454585926,206022473953414585606] (by decide +kernel))
               (join 1
                (join 2
                 (stamp [0,208593436425287383686,168448] (by decide +kernel))
                 (join 0
                  (stamp [1,0,207310556177332183126,208589516633312182966,207945995777344183926] (by decide +kernel))
                  (join 1
                   (stamp [0,1,0,208912237337285782566,167648,208591997169289782966,167728] (by decide +kernel))
                   (stamp [0,208270396841298583686,1,168288,208592797377275383766] (by decide +kernel)))))
                (stamp [2,0,208589355937298585446,208595116817260985206,0,212427034993368985206,1,207949756433311384486,213071676169317785366] (by decide +kernel)))))
             (join 0
              (stamp [2,207618792185420988806,0,204411271297521788406,204416712169481788166] (by decide +kernel))
              (stamp [1,2,209551755569278587526,0,206024154329390587126,206985755209351386886,0,224582553457421789126,206663994329382588886] (by decide +kernel))))
            (join 1
             (join 2
              (stamp [176278] (by decide +kernel))
              (join 0
               (stamp [1,167808,0,1,169168,0,208273117145275385286,169968,163293] (by decide +kernel))
               (stamp [171528] (by decide +kernel))))
             (join 2
              (stamp [0,172368,187443] (by decide +kernel))
              (join 0
               (join 0
                (stamp [1,1,207632396689290586166,207630236409297787046,224910955513329788486] (by decide +kernel))
                (stamp [2,171968,1,170848,206671276513284988166] (by decide +kernel)))
               (stamp [171488] (by decide +kernel)))))))
          (join 2
           (join 0
            (stamp [1,0,211778792497338593046,211469034065269792806,0,210811431409380996406,210821112913312996406] (by decide +kernel))
            (stamp [0,1,211159275609200992486,210510794401246596326,177888] (by decide +kernel)))
           (join 0
            (join 1
             (stamp [0,1,204406790345561791046,209207029769584192726,2,206661672769384991926,1,210178872529459390486,203454871937481792246] (by decide +kernel))
             (stamp [0,2,206003990009505795526,199919107841674594966,1,203769270873528194326,208249350233555396086] (by decide +kernel)))
            (join 1
             (join 0
              (stamp [1,2,208914156137239390726,0,205386714913349790326,224591995761311390166,0,223944873977385792406,206025994801347392326] (by decide +kernel))
              (stamp [2,183398,0,1,206353276593273790006,211152715945296191926,0,174928,174848] (by decide +kernel)))
             (join 2
              (stamp [0,205703433129360195446,212113114657288995366] (by decide +kernel))
              (stamp [0,1,209220792977428993926,202496552313456195766,1,2,205391835753272193926,204105514801343393686,203782153905380195766] (by decide +kernel)))))))))
       (join 2
        (join 0
         (join 1
          (stamp [0,0,213020862681669002726,212709823961610602966,1,193526306249502601686,192239905097559404886] (by decide +kernel))
          (stamp [0,0,209490620657783408086,209498621825728208726,1,203113583873623408006,188387342577696211126] (by decide +kernel)))
         (join 1
          (join 0
           (stamp [2,1,202563,73745065806164,1,214979031241276201206,213691590025331404726] (by decide +kernel))
           (stamp [1,193478,2,206723,213068472649214605286] (by decide +kernel)))
          (join 2
           (stamp [0,193855426785389011526,1,210723,220102393457091414646] (by decide +kernel))
           (stamp [0,1,212404228745393008166,210477107409462611606,1,211780071241281009126,210171829777355412966] (by decide +kernel)))))
        (join 0
         (join 1
          (join 2
           (stamp [0,0,202764780265928200566,202773821729853800806,0,203102783169781801046,203111664577711401286] (by decide +kernel))
           (join 0
            (stamp [0,1,194757339058132997926,192832137866205000486,1,195726620834036998086,193801019602109000806] (by decide +kernel))
            (stamp [1,0,196695902553944998246,192221104241856998406,0,194769741290017001126,190294542921929001526] (by decide +kernel))))
          (join 2
           (stamp [0,0,198594618026064205766,198922699385993006326,0,199250700721923406966,199258622025857007526] (by decide +kernel))
           (join 0
            (stamp [0,1,190267096570287403046,182578055178381005526,1,191555498282190603526,183866056858282606246] (by decide +kernel))
            (join 1
             (stamp [0,187399739930098604006,188048061522010604566] (by decide +kernel))
             (stamp [2,0,199240302025914607286,199248063425843407926,0,191235499266142606566,191883260794057807206] (by decide +kernel))))))
         (join 1
          (join 2
           (join 0
            (stamp [1,2,210491270185380200166,205046228097536999526,2,209203828937437803686,203438786793601802966] (by decide +kernel))
            (stamp [1,0,209542313121300200006,209231434521235400166,0,208254071769361803766,207942553097299404086] (by decide +kernel)))
           (join 0
            (join 1
             (stamp [0,2,204716708809560998886,198631906569736198246,1,207605429577585797766,200561588897617799526] (by decide +kernel))
             (stamp [2,0,203429587537623402166,203438228985553002486,0,197024785225806601526,197353426761726601846] (by decide +kernel)))
            (join 1
             (stamp [0,1,202810711177507397846,201846550465540199686,2,204744153265348199206,1,208261673193410597686,201217192457443399606] (by decide +kernel))
             (stamp [0,1,206326469745574601526,205362388993612203366,1,201211111249499401766,200566790473537803686] (by decide +kernel)))))
          (join 2
           (join 0
            (stamp [0,193186543289791408086,1,206638069057493006966,205030627633568210406] (by decide +kernel))
            (stamp [1,0,206646070345431407446,206333911609371407926,0,204718148857509011126,204405510049452211766] (by decide +kernel)))
           (join 0
            (join 1
             (stamp [2,0,201502626193694605366,201510707585625805926,0,194777823793886604726,196381985273808205206] (by decide +kernel))
             (stamp [0,2,199575744777773808646,192531022273977007926,1,195742785217813008086,196055184425859409766] (by decide +kernel)))
            (join 1
             (stamp [0,1,204718388225652205126,203434387441694606966,1,199602549673578605606,198638308857621007446] (by decide +kernel))
             (stamp [0,1,197346466633738608726,196062625809785810486,2,199598388665578610646,1,196715748497643408966,195751667649689810886] (by decide +kernel)))))))))
      (join 1
       (join 0
        (join 0
         (join 2
          (stamp [175168] (by decide +kernel))
          (join 1
           (stamp [1,182643,165293] (by decide +kernel))
           (join 2
            (stamp [171213] (by decide +kernel))
            (join 1
             (stamp [0,174848,190563] (by decide +kernel))
             (stamp [0,1,177568,0,205071675833288996006,179408,186598] (by decide +kernel))))))
         (stamp [1,184483,1,191603,179648] (by decide +kernel)))
        (stamp [2,176648,1,181603,184038] (by decide +kernel)))
       (join 2
        (join 0
         (join 1
          (stamp [0,195638,204723] (by decide +kernel))
          (stamp [0,1,192608,2,216003,209226312041253014326,2,215043,194768] (by decide +kernel)))
         (stamp [1,205283,2,216803,196208] (by decide +kernel)))
        (join 0
         (join 1
          (join 2
           (stamp [0,1,183248,1,186048,206988793737269005526,194038] (by decide +kernel))
           (join 0
            (join 1
             (join 0
              (stamp [2,223633194705280199366,1,2,204432075873257797846,203145754937328197606,202502153961370599766] (by decide +kernel))
              (stamp [1,181248,0,203791195793282600166,206027596513248200246] (by decide +kernel)))
             (join 2
              (stamp [0,203143833177349803366,204108234521285803686] (by decide +kernel))
              (stamp [0,1,201537513177406601766,206016872369445003766,1,2,202831275761257002166,201864954825327401846,200901193777375404086] (by decide +kernel))))
            (stamp [1,182208,0,1,185168,0,208589675505291404646,187168,186288] (by decide +kernel))))
          (join 2
           (join 0
            (stamp [1,0,206021832849313008406,205709594065256208886,0,204412791225396212486,204100072361341813126] (by decide +kernel))
            (stamp [1,191408,0,222667193481289013846,204430234577237014486] (by decide +kernel)))
           (join 0
            (join 1
             (join 2
              (stamp [0,201534631569429007366,207622472849366607846] (by decide +kernel))
              (stamp [0,1,205052311545485805686,204407750697529007686,1,199936312921417006166,198971512041461008246] (by decide +kernel)))
             (join 2
              (stamp [0,199605749897517011366,205693031097457012006] (by decide +kernel))
              (stamp [0,1,203123349833574609606,197034948953622611606,0,197362630225557811126,197366230833525811446] (by decide +kernel))))
            (join 1
             (join 0
              (stamp [1,0,201224554617333806806,203780555273301807046,0,200259513705378608966,202815354345346609286] (by decide +kernel))
              (stamp [2,190688,1,1,188528,189568,0,200264875313301009206,200268715937269809446] (by decide +kernel)))
             (join 2
              (stamp [0,200256232273398612726,1,201549995513242612246,200584714553290614486] (by decide +kernel))
              (join 0
               (stamp [1,2,199619273593360211126,198013032625433810726,0,203771432185459412886,216255032785429013206] (by decide +kernel))
               (stamp [1,0,199299674353349011366,199303354961318611686,0,198334553377399413606,198337993961369813926] (by decide +kernel))))))))
         (join 1
          (stamp [0,1,200083,180493,202963] (by decide +kernel))
          (join 2
           (stamp [0,1,210643,206038,200168] (by decide +kernel))
           (join 0
            (join 2
             (stamp [0,0,1,209283,201548635609239413926,193248,193648] (by decide +kernel))
             (join 1
              (stamp [0,190448,195448] (by decide +kernel))
              (join 0
               (join 1
                (stamp [0,198986955553289012006,193648] (by decide +kernel))
                (stamp [2,199304314985293814726,0,198020394697333814166,1,198985276057266613926,198342475537293015126] (by decide +kernel)))
               (stamp [1,203478,0,0,200899515961271414966,196128,196368] (by decide +kernel)))))
            (stamp [1,210323,0,196048,201528] (by decide +kernel))))))))))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 180000000 in
private theorem coverChart2 : Holds 2 (root 2) :=
  (join 0
   (join 2
    (join 1
     (join 0
      (join 2
       (join 1
        (join 2
         (stamp [1,0,254658,238723,335308] (by decide +kernel))
         (join 0
          (stamp [1,0,307628,248978,0,328828,264818] (by decide +kernel))
          (stamp [1,249618,264098] (by decide +kernel))))
        (join 2
         (stamp [1,355868,377068] (by decide +kernel))
         (stamp [1,1,342988,353148,1,50265075563469,47145581957304] (by decide +kernel))))
       (join 1
        (join 0
         (join 2
          (join 1
           (stamp [0,1,52369157837379,52009424229924,1,53585380223284,57049209830404] (by decide +kernel))
           (stamp [1,45697420295974,49169358661699] (by decide +kernel)))
          (join 1
           (stamp [1,0,197310124553702630660,51281365831939,1,49449387437059,52465210640899] (by decide +kernel))
           (stamp [0,1,264164770417484230885,52833379438404,1,54649314631124,56449246638244] (by decide +kernel))))
         (join 2
          (stamp [1,0,2,244498,281413,243618,1,54385149053699,57689011460819] (by decide +kernel))
          (join 1
           (stamp [1,1,52649356232099,55457191435379,0,56401269024884,60457118625524] (by decide +kernel))
           (stamp [1,0,58473175431364,61985055431604,51657371453939] (by decide +kernel)))))
        (join 2
         (join 0
          (stamp [1,1,52785206669859,55065143478179,1,56297145086579,56777193095059] (by decide +kernel))
          (stamp [1,0,49017533872179,54809252270899,0,51625502687379,56521265085059] (by decide +kernel)))
         (join 1
          (stamp [0,1,255849966857562662260,49857427470179,1,54537237860819,56473168267779] (by decide +kernel))
          (stamp [1,1,50521440274579,51793396278339,1,52729373882099,53401369085939] (by decide +kernel))))))
      (join 2
       (join 1
        (stamp [0,1,253378,266018,2,245043,257058] (by decide +kernel))
        (stamp [2,354988,1,274418,355788] (by decide +kernel)))
       (join 1
        (join 0
         (join 2
          (stamp [1,244738,256818] (by decide +kernel))
          (join 1
           (stamp [0,2,239938,53529361837139,2,225603,238098] (by decide +kernel))
           (stamp [1,56657192247619,59257072253459] (by decide +kernel))))
         (stamp [0,2,251218,1,240418,58057370634644,1,244018,253378] (by decide +kernel)))
        (join 0
         (join 2
          (stamp [1,334028,51721305929414] (by decide +kernel))
          (stamp [1,0,54569336262739,59249134661779,0,56273311475219,60393133073139] (by decide +kernel)))
         (join 2
          (stamp [1,249763,276898] (by decide +kernel))
          (stamp [1,0,59857322644244,243283,2,271698,59097225068339] (by decide +kernel)))))))
     (join 0
      (join 2
       (join 1
        (join 2
         (stamp [1,0,403948,316818,1,49113822797544,53449230826669] (by decide +kernel))
         (stamp [1,1,49337517167544,48713624377864,1,51721253205869,0,55297387605064,59497522729859] (by decide +kernel)))
        (join 2
         (join 1
          (stamp [1,48217623637949,0,51665948438744,59897424422104] (by decide +kernel))
          (stamp [0,1,56401370070269,52313702082669,2,458028,54657498054589] (by decide +kernel)))
         (join 0
          (stamp [1,1,51793666016344,54673333246669,1,50985632458509,0,248167648762138855385,53769785246104] (by decide +kernel))
          (stamp [1,0,49065857210984,54433519603544,1,52625735622184,54961461250989] (by decide +kernel)))))
       (join 1
        (join 2
         (join 1
          (stamp [1,47681488351574,0,55409429112259,61353152304899] (by decide +kernel))
          (stamp [0,1,52609675520979,250421728930000329700,0,49889605178744,54561343573384] (by decide +kernel)))
         (join 1
          (stamp [1,1,53833377889699,54057400293539,1,53769452297379,256488772145579501220] (by decide +kernel))
          (stamp [0,1,250073248649844310900,237589884970178719140,1,55289483503139,250735892825689110420] (by decide +kernel))))
        (join 0
         (join 2
          (stamp [1,1,250392367809818802905,235026763106221213785,1,239827084810061243390,0,236929245186248439865,249742290409869231305] (by decide +kernel))
          (join 1
           (stamp [1,232123802346181189625,225089000850388417710] (by decide +kernel))
           (stamp [0,1,218693161226763547460,220261800210563624345,2,234693324914143633390,219644120522510001415] (by decide +kernel))))
         (join 2
          (stamp [1,1,253643573321805127780,52257599599464,0,173939401962246843825,225779249497790827550] (by decide +kernel))
          (stamp [1,0,208151882578220379415,231513805178026779145,1,226699563570213995625,223507163090327598055] (by decide +kernel))))))
      (join 2
       (join 1
        (stamp [0,2,392268,1,302338,52217510775784,2,306098,373228] (by decide +kernel))
        (join 2
         (stamp [1,410588,0,50993655636829,335138] (by decide +kernel))
         (stamp [0,1,51825465209789,0,54649610813704,59521319604744,1,56529349177544,50985755591304] (by decide +kernel))))
       (join 1
        (join 1
         (stamp [0,2,50993469949624,0,56489384287779,60425202684659,1,57041236333944,56497281140184] (by decide +kernel))
         (join 2
          (stamp [1,54009363556264,53729377157814] (by decide +kernel))
          (stamp [0,0,247557893817630700500,58081404296339,0,61961213892099,61593450669684] (by decide +kernel))))
        (join 0
         (join 2
          (stamp [1,0,55257396384584,58281539517299,1,56793375593144,54017579601144] (by decide +kernel))
          (stamp [1,0,185802769634001113380,244044694681686708100,0,228317725914065188665,239212051465696381065] (by decide +kernel)))
         (join 2
          (stamp [1,52137552367384,0,58913597922899,63465335515939] (by decide +kernel))
          (stamp [1,0,59073439502819,63081232297459,0,240852135545724313540,60129454707059] (by decide +kernel))))))))
    (join 1
     (join 0
      (join 2
       (join 1
        (join 0
         (join 1
          (join 2
           (join 0
            (stamp [1,2,247498365425821011846,237889242706018623381,1,53673349815924,55105264219524] (by decide +kernel))
            (stamp [1,2,253915651257542613126,238540206273901010646,187351883530045818566] (by decide +kernel)))
           (join 0
            (stamp [1,1,224743320362332195801,227622041538270607446,0,228901720682251403881,223467160858340212966] (by decide +kernel))
            (stamp [1,0,219320281074385790131,213243560906496207526,2,236286286105941014886,216441960642456226981] (by decide +kernel))))
          (join 0
           (stamp [1,2,241091643193968224966,2,245870286217815420966,224737319858333018486,1,184123001234232242981,235322603338069046821] (by decide +kernel))
           (stamp [1,1,2,58841144223684,247159651465655418646,181575882762197833086,2,252306610625588232166,222519241426297026806] (by decide +kernel))))
         (join 2
          (join 1
           (stamp [0,1,190889327401849027621,221924049225749019446,1,242425493177553828981,244979973929534620245] (by decide +kernel))
           (stamp [0,1,249123012265552225765,253601654169453032085,1,250738456049404226165,57473333832004] (by decide +kernel)))
          (join 1
           (join 0
            (stamp [1,0,219652124522269008246,223820607514101008966,2,239822690753729015846,221249644842199413606] (by decide +kernel))
            (stamp [1,2,233119811641781811046,212946685242300208966,163036202962412215606] (by decide +kernel)))
           (stamp [0,1,215815402122357020806,227974446058050626886,1,223191007418060221286,230869570001866626966] (by decide +kernel)))))
        (join 0
         (join 2
          (stamp [1,1,0,254530848833650639526,255825412209520239045,217419802018012262980,1,243017804785861870660,245575566217817078340] (by decide +kernel))
          (join 1
           (stamp [0,1,226023720098316233766,232423162498164240806,1,231158444442086633366,235637406145989040006] (by decide +kernel))
           (stamp [0,1,234662203570125847846,234021003802156254966,1,237236126953964246646,236914527145989053286] (by decide +kernel))))
         (join 2
          (stamp [1,1,192810286977788254340,244327889841626660980,1,184174926849983450645,235040527713973856965] (by decide +kernel))
          (join 1
           (stamp [0,1,233733248169913833046,237251729449845039206,1,235347971561769832646,237906132537719438326] (by decide +kernel))
           (stamp [1,170706442058324261221,216140124154189867621] (by decide +kernel))))))
       (join 1
        (join 0
         (join 2
          (join 1
           (join 0
            (join 1
             (stamp [1,2,219926920154457784771,0,218624600762518586171,210955160378670599286,0,211912118298682579936,211921239826623390971] (by decide +kernel))
             (stamp [0,1,214473799130629806326,224394602114369809766,1,215762361130536206966,224082923626317810326] (by decide +kernel)))
            (join 1
             (stamp [0,1,204575879722769784931,205850359898732204326,1,203938680882707389451,209058922378589805046] (by decide +kernel))
             (stamp [2,0,222816843594292210166,225065165922177010726,1,207450120042654594011,213209721850515410086] (by decide +kernel))))
           (join 0
            (stamp [1,1,2,243605008009857014486,221833721346409012406,215761078978558603291,1,219599960234461020246,226320202298293023606] (by decide +kernel))
            (stamp [1,1,207777239586649800811,212895561162521017366,0,209697479346640212921,209062440410608208171] (by decide +kernel))))
          (join 1
           (join 0
            (join 2
             (join 1
              (join 0
               (stamp [1,2,209335638642752974816,0,206447638122844973856,202293157730923384331,0,208372758426795387531,208377399146768987851] (by decide +kernel))
               (stamp [1,1,202622358674867374496,207423320066744186091,0,208062039898740188251,208066680682711388571] (by decide +kernel)))
              (stamp [0,1,2,222460042498435403926,211253959306710590411,213498039722649794011,1,204233638890850587651,204866598730822607366] (by decide +kernel)))
             (join 1
              (join 0
               (join 1
                (join 1
                 (stamp [0,1,160974581532,160878582332,1,161678572017,161486582732] (by decide +kernel))
                 (stamp [2,2,206767238794832984331,161038573857,0,160782573137,161454573537] (by decide +kernel)))
                (stamp [1,2,161102575537,0,160516984732,161166585132,0,160622586652,161582576817] (by decide +kernel)))
               (join 1
                (join 1
                 (stamp [1,2,162286582972,0,161988982012,162638582492,0,162126583132,162958573537] (by decide +kernel))
                 (stamp [0,0,161934574177,162286574337,0,162606574497,162958574737] (by decide +kernel)))
                (join 2
                 (stamp [1,2,201338518786928998886,198774837874978586251,202936838978868987931] (by decide +kernel))
                 (stamp [0,1,161806585452,161700986972,1,162446585852,162340987372] (by decide +kernel)))))
              (join 0
               (join 1
                (stamp [0,1,160516988252,160014602327,1,161166588572,160622602727] (by decide +kernel))
                (stamp [2,0,206768598378853805366,206452759010830605606,1,160942591132,160302605447] (by decide +kernel)))
               (join 1
                (stamp [0,1,161838588892,161230603047,1,162478589212,161870603287] (by decide +kernel))
                (stamp [2,0,206456919674805805926,206141080370781806166,1,162286591692,200694278450928993131] (by decide +kernel))))))
            (join 2
             (join 1
              (join 0
               (stamp [1,0,196557638763004982291,194634758626996986331,2,212556522754569002006,197830918506933788651] (by decide +kernel))
               (stamp [1,0,196559399930919386731,198164041130851387131,2,212885084474494602726,200079960714816989371] (by decide +kernel)))
              (stamp [0,1,202314599458819392011,205834840554735407926,1,194962839050959405366,206803082322653008406] (by decide +kernel)))
             (join 1
              (join 0
               (join 1
                (join 1
                 (join 2
                  (stamp [1,163566583852,193024278187062584571] (by decide +kernel))
                  (stamp [0,0,162958583132,163278583372,0,163598583612,163918583772] (by decide +kernel)))
                 (stamp [0,1,163342584732,163278585452,1,163982585132,163918585852] (by decide +kernel)))
                (join 2
                 (stamp [1,196226038746977776896,201665960242836188571] (by decide +kernel))
                 (stamp [0,1,163086586172,163012987692,1,163758586572,163652988012] (by decide +kernel))))
               (join 1
                (join 1
                 (join 2
                  (stamp [1,189513398771095384651,164334597607] (by decide +kernel))
                  (stamp [0,0,164526573937,164878574097,0,165230574257,165550574497] (by decide +kernel)))
                 (stamp [0,1,164622585532,164590586252,1,165294585932,165262586572] (by decide +kernel)))
                (join 2
                 (stamp [0,192073638883042578016,192396999635009788731] (by decide +kernel))
                 (stamp [0,1,164398586892,164324988332,1,165070587292,164996988652] (by decide +kernel)))))
              (join 0
               (join 1
                (stamp [0,1,163150589532,162478603607,1,163822589852,163118603927] (by decide +kernel))
                (stamp [2,198467718706917793691,1,163630592172,199422919506900993611] (by decide +kernel)))
               (join 1
                (stamp [1,0,164494590092,165166590412,1,189513238435099391291,193353399490996992011] (by decide +kernel))
                (stamp [2,199436440490836194171,1,192711239123020192651,198471560754865794091] (by decide +kernel)))))))
           (join 0
            (join 1
             (join 2
              (stamp [0,1,215739000386600210246,223099642522413813606,1,215107161666553010646,221827563586385813926] (by decide +kernel))
              (join 0
               (stamp [1,1,161198594652,206449318722828996171,0,203888037442911398411,203252277946898598571] (by decide +kernel))
               (stamp [1,1,199097317858962595051,204857799458820196571,0,202936438506881798731,202620599114861798811] (by decide +kernel))))
             (join 1
              (stamp [0,1,204855957874865001691,209336519042757803211,1,203584198762842601851,207744599858745803371] (by decide +kernel))
              (stamp [2,213184359290625020406,0,205172197754865004651,204540198818826604731] (by decide +kernel))))
            (join 2
             (stamp [1,1,0,214475243010510611046,214163324402463411446,203605239450777005561,1,204879559650733817446,212879561946530620566] (by decide +kernel))
             (join 1
              (join 0
               (stamp [1,1,198145879010929795451,203586280426797796891,0,202304839754840198971,201989000410819399131] (by decide +kernel))
               (stamp [1,0,193036998931044201001,192716759291007396651,2,209995883378573813126,194952759106965798891] (by decide +kernel)))
              (stamp [0,1,2,216708203786461015926,204545160274777801451,204228200002785004811,1,195915799130942602091,197833559554895418646] (by decide +kernel)))))))
         (join 2
          (join 1
           (join 0
            (join 1
             (stamp [0,1,201387321706735402726,211307484594472205766,1,205235964402570603526,212915966650368206406] (by decide +kernel))
             (stamp [1,2,230517570321939410006,206826123010561808086,202353880906683398651] (by decide +kernel)))
            (stamp [1,1,2,220614610330073005606,191803001514845803766,171973880706869798921,1,195328201698755410166,204927804482508212886] (by decide +kernel)))
           (join 0
            (stamp [1,1,208111482570537814966,215151244698355417926,2,224436446306124223366,203311960266683412041] (by decide +kernel))
            (stamp [1,0,203643243210570616806,207491085778418617126,2,226051649889966623526,203960683050546621446] (by decide +kernel))))
          (join 1
           (join 0
            (join 2
             (join 1
              (stamp [0,1,2,205213323794640200486,190172679723037791641,193691720162927390411,1,186348520115092184611,190179480634973803766] (by decide +kernel))
              (stamp [0,1,198811161522807406006,207771324034573808886,1,201059483682685806566,208419405706497809366] (by decide +kernel)))
             (join 1
              (join 0
               (join 2
                (stamp [1,1,0,195280521826898585611,186965000267103398326,189523239907040987211,0,193681560786942589051,185365399187148201926] (by decide +kernel))
                (join 1
                 (join 0
                  (stamp [1,2,166020974897,1,166197774257,165732985052,0,165454586172,165781786332] (by decide +kernel))
                  (join 1
                   (stamp [2,183121319243189785451,1,2,181519318955235384891,166453784652,166421785452] (by decide +kernel))
                   (stamp [1,166453786332,181840518867228986971] (by decide +kernel))))
                 (stamp [1,2,185688919443174584211,0,165685787452,166357787772,0,185356678827168188971,186961160011095389291] (by decide +kernel))))
               (join 1
                (join 2
                 (stamp [0,182811559491167376736,185694520867066587451] (by decide +kernel))
                 (join 0
                  (join 1
                   (join 2
                    (stamp [185685880643096985851] (by decide +kernel))
                    (stamp [0,2,183762840171156985531,1,178650679419327381331,182801719947184185611,1,178324439083288985291,183124600403160185931] (by decide +kernel)))
                   (stamp [1,180246519307241776336,184085080211140187291] (by decide +kernel)))
                  (stamp [1,1,0,178008039355279385691,179610360187218585851,178011079451272176096,2,185370041163090600006,178332999467288991481] (by decide +kernel))))
                (stamp [1,2,190811721658963401766,0,180887159243228977856,183129800427140188651,0,182168119307188990011,184732600659099390251] (by decide +kernel))))
              (join 0
               (join 1
                (stamp [2,190488919723033796361,1,0,192717080826973790331,193041481690932990651,186639638939120991851] (by decide +kernel))
                (stamp [1,187286919203120998041,192722680418960194891] (by decide +kernel)))
               (stamp [1,2,192093321410915392491,1,183452679811164995481,189208361074997792331,0,184088999139147394571,186333320499056994731] (by decide +kernel)))))
            (join 2
             (join 1
              (stamp [0,1,189549242074917789131,194667883386793004406,1,188916363226889802486,197876205722653005126] (by decide +kernel))
              (stamp [1,0,202987725658580207126,204275887530483407686,188274280650939396891] (by decide +kernel)))
             (join 1
              (join 0
               (join 1
                (join 0
                 (stamp [2,178658039579237800246,1,0,176417319747313790681,177375000107253786571,177374039611261787691] (by decide +kernel))
                 (stamp [1,0,174504199811332991401,175782040211269787291,175785479939297792761] (by decide +kernel)))
                (stamp [2,183461720499085790491,1,0,185054281691058588971,178337240363224201926,178976759715212190331] (by decide +kernel)))
               (join 2
                (stamp [1,177394520539205793081,182188441419074603846] (by decide +kernel))
                (join 1
                 (stamp [0,1,176102920747236187211,173541479795321800966,1,179627402363119387611,178025721691174601366] (by decide +kernel))
                 (stamp [0,175463239979260190251,179307721763128190491] (by decide +kernel)))))
              (join 0
               (stamp [1,1,180583720211184996441,185699561363031393211,2,197859964338714608566,180901559739187399241] (by decide +kernel))
               (stamp [1,0,181545961347100192971,176747800475213806166,2,199467966170617809046,183785801755032995131] (by decide +kernel))))))
           (join 0
            (join 2
             (stamp [1,1,195941400194860203321,198495240602790614966,0,198814199930815405291,198498761130767419286] (by decide +kernel))
             (join 1
              (join 0
               (stamp [1,0,193361000266956196811,194325161194908196971,2,209683804698527413446,195921080802885799131] (by decide +kernel))
               (stamp [1,2,203931724498621810886,187289079907049796811,189531800218996199771] (by decide +kernel)))
              (stamp [0,1,196883880810863402251,198801241170817018726,1,192409080826924216006,199448842730742618806] (by decide +kernel))))
            (join 1
             (join 2
              (stamp [0,189550200234941000411,191155001970843414246] (by decide +kernel))
              (stamp [0,1,184744040483088202121,186017080451037013526,1,179945240091149011206,189544842746891413766] (by decide +kernel)))
             (stamp [0,1,186348840307047408041,186661239859031419766,1,181869319947098617206,190188842170883419846] (by decide +kernel)))))))
        (join 0
         (join 2
          (join 1
           (join 0
            (stamp [1,0,217682598938551419241,214167319298585014171,2,234645564130093836726,218005159746541850101] (by decide +kernel))
            (stamp [2,1,230820685498073029686,234979967081976236086,1,212896520450541817801,215769161226463433606] (by decide +kernel)))
           (stamp [1,1,0,237519806266021840566,235293808305970639606,216095159978535459781,1,219294441082454663301,221533641826405866821] (by decide +kernel)))
          (join 1
           (join 0
            (join 1
             (join 2
              (stamp [1,219904521290460223686,224384682674346626966] (by decide +kernel))
              (stamp [0,1,205491077738852221686,212211399562686624966,1,205178598906808221686,211258760546658624886] (by decide +kernel)))
             (stamp [0,1,207423398074819419721,207419957930816217771,1,203906918186849814491,203263477898861832326] (by decide +kernel)))
            (join 1
             (stamp [1,2,217999563530395423606,0,204866040154765821686,204553561434718621606,0,201678039154861016281,199441799634857011291] (by decide +kernel))
             (stamp [2,0,214475481586519431526,215442683186447431206,1,200397398930876218121,201673639098837016011] (by decide +kernel))))
           (join 2
            (join 1
             (stamp [0,0,216061159554584238726,217348041218501038246,0,218315002762427437766,218961964242361837206] (by decide +kernel))
             (stamp [1,210321799250700259141,213521160234622662581] (by decide +kernel)))
            (join 0
             (stamp [1,1,210623239242729824681,206779558138818622571,1,206135077842818641046,206454918026811444246] (by decide +kernel))
             (stamp [1,1,202629319202805033766,205829000042730636726,1,207108680498695439766,208068280722680242806] (by decide +kernel))))))
         (join 2
          (join 1
           (stamp [0,1,2,231475488649945829366,210664602354482627126,203957640098697049941,1,180293481298713043301,204923322370548233366] (by decide +kernel))
           (stamp [0,1,212915962658474656261,206506120522636245926,1,209721723882434638886,212279964626389044406] (by decide +kernel)))
          (join 1
           (join 0
            (join 1
             (stamp [0,1,194329399570933808411,195925559770894625446,1,191133319818961822566,197533001530798625286] (by decide +kernel))
             (stamp [2,0,215769884722381030886,216097166210318630566,1,194004199314921027206,199763800850779430006] (by decide +kernel)))
            (join 2
             (stamp [1,0,210665486082395424806,211632927722320224726,194348040330818630086] (by decide +kernel))
             (stamp [1,1,188264040498971407371,191459321170881024086,0,192743481130902618521,189222200970921827846] (by decide +kernel))))
           (join 0
            (stamp [1,2,202022920594769052421,0,195928439378932224521,193372039738940218971,1,198176120354857029321,196256999938926658821] (by decide +kernel))
            (stamp [1,1,189862279922945032966,193701640906849035606,1,195940921522793838246,197540201914759440886] (by decide +kernel))))))))
      (join 2
       (join 1
        (join 0
         (join 2
          (join 1
           (stamp [0,1,240837415641518615685,247235577961363421045,1,243733100033326616885,61625223421844] (by decide +kernel))
           (stamp [0,1,59529277026484,60593226631924,1,62777163426804,63561128231844] (by decide +kernel)))
          (join 1
           (stamp [0,1,2,236336136225571412326,220323170945977810326,199208128882061816486,1,165637570754033812646,223223733601819417366] (by decide +kernel))
           (stamp [0,1,227046451785846621766,232484693561713826966,1,229301735577673022166,233459656873580226966] (by decide +kernel))))
         (join 2
          (join 1
           (stamp [0,1,63849168218164,65001102622644,2,222563,62081201835139] (by decide +kernel))
           (stamp [0,1,65849060227204,66409036231684,2,65185085030804,62049270628324] (by decide +kernel)))
          (join 1
           (stamp [0,1,175561255745769813926,226119097705627418246,1,217176540017564215206,227734221297465819126] (by decide +kernel))
           (stamp [0,1,230596859033523422566,233474539993459426966,0,225166858097597824886,226774300297499425046] (by decide +kernel)))))
        (join 0
         (join 2
          (stamp [1,1,242758934521448253140,213325732785677042405,0,216184770041743468260,240518774649512266420] (by decide +kernel))
          (join 1
           (stamp [0,1,236002694737642632246,238240615481605037526,2,180666451777810635446,177136050273910648741] (by decide +kernel))
           (stamp [1,180330369721909058501,228327730969841063941] (by decide +kernel))))
         (join 2
          (stamp [1,0,240218937433371454660,61609194653859,0,243412858753326664580,237345339433448246085] (by decide +kernel))
          (join 1
           (stamp [0,2,230597016209597834726,169477012161892232326,2,232851580145425034006,215879736489680231686] (by decide +kernel))
           (stamp [1,183238776057621055621,230275976889578660101] (by decide +kernel))))))
       (join 1
        (join 0
         (join 2
          (join 1
           (join 0
            (stamp [1,2,178408845418467399801,0,200135406402530606246,203983649122365806886,0,199180044874575412246,203348047650405012726] (by decide +kernel))
            (stamp [1,0,177117407122530608486,200805489994351409206,2,215845572657985814406,169446365442601012486] (by decide +kernel)))
           (join 0
            (stamp [2,1,220628451137985018486,227026853217829023606,1,197577243994594616566,208775887434303421526] (by decide +kernel))
            (stamp [1,2,222243814801820219046,204312768914304217046,181596446642423422646] (by decide +kernel))))
          (join 1
           (join 0
            (join 2
             (join 1
              (stamp [0,1,193404765938712203286,200124447842533005766,2,195975567042585005606,171977322387022591931] (by decide +kernel))
              (stamp [0,176127081171014596331,186051883434864210006] (by decide +kernel)))
             (join 1
              (join 0
               (stamp [1,2,176117081147181802086,1,171318440675325792521,177074202051148989291,0,175474601155204191211,171316360427301004326] (by decide +kernel))
               (stamp [1,0,170683401275277789611,175167803251126589931,2,190845006738720205206,166203001539216191611] (by decide +kernel)))
              (stamp [0,1,2,194996446378676207046,177714281531135393291,181236762123050595931,1,176765322307112994091,180921563187003409526] (by decide +kernel))))
            (join 1
             (join 0
              (stamp [1,2,198541330442445004806,0,166849083083163403046,176773244811033803366,0,171333083523083393131,172621405074973793371] (by decide +kernel))
              (stamp [2,166873246746740993531,1,2,190861889610601804326,170060525498994590731,172622685890928993131] (by decide +kernel)))
             (join 2
              (stamp [0,191499806458661010486,195027729002503410966] (by decide +kernel))
              (stamp [0,1,177730123715031407766,185089485706836210006,1,182538046434843408246,187977407898700210406] (by decide +kernel)))))
           (join 0
            (join 1
             (stamp [0,2,195962844722665014566,1,185073162890954611526,191792684754773814006,1,180289962499033799291,183485323106945015126] (by decide +kernel))
             (stamp [2,0,205561727514410619526,206849329330320219606,1,175164041507046607481,182835401331001018966] (by decide +kernel)))
            (join 1
             (stamp [0,1,180933803786956213126,187013085442794615366,1,185101566258792213446,189580847506670615606] (by decide +kernel))
             (stamp [2,167500763474789019766,0,172607162211028217926,184134845050832218006] (by decide +kernel))))))
         (join 2
          (join 1
           (join 0
            (stamp [1,0,204013412530203409846,206261334842075410486,2,218421176633793815286,181290050762274613446] (by decide +kernel))
            (stamp [0,1,208189096977961011126,212667098217849015046,1,209796858977858611846,213634699993765015446] (by decide +kernel)))
           (join 0
            (stamp [1,2,223219098185674619526,207848133002088217606,186411490994181822726] (by decide +kernel))
            (stamp [1,2,223554221321544219926,209783416657909018086,201786534753989022726] (by decide +kernel))))
          (join 1
           (join 0
            (join 1
             (join 2
              (stamp [0,182557248794603407286,192805171418437808006] (by decide +kernel))
              (join 0
               (stamp [1,2,193109971730474605126,171985007090890604326,174226767346833806726] (by decide +kernel))
               (stamp [1,2,195037973706361005846,182553089658717005046,184154689762676207366] (by decide +kernel))))
             (stamp [1,2,196639971370369010726,0,185746048754695408806,188313890842568209366,0,176790207210777811686,179997969450637012086] (by decide +kernel)))
            (join 1
             (join 2
              (stamp [0,195373093762297808646,197620855906174609286] (by decide +kernel))
              (stamp [0,2,179369491458526607446,0,177438610914641006566,185442612122563406886,1,179371333130502606886,188970453930421808646] (by decide +kernel)))
             (stamp [1,2,199535575090167411686,0,190241732794453809846,191529494626349810406,0,182245731498514612486,190253413402404212886] (by decide +kernel))))
           (join 0
            (join 1
             (stamp [0,1,187669328426658613766,191508529410561815846,1,189917090410542614086,192796211210462616006] (by decide +kernel))
             (stamp [2,187355968370482619846,0,187342447410683418006,189910049522557818086] (by decide +kernel)))
            (join 2
             (stamp [1,0,205929256514035416166,206256938153957016406,191211092378260219926] (by decide +kernel))
             (stamp [0,1,177763489898601814486,191517651466448218166,1,181607172042473014726,192805253298348218246] (by decide +kernel)))))))
        (join 0
         (join 2
          (join 1
           (stamp [0,1,203659644698469027606,209737886490315432646,1,208154528802240227286,212632530058134631926] (by decide +kernel))
           (stamp [0,1,213256047538239437766,215174048090206642806,1,215190450826079436566,216788291242053841206] (by decide +kernel)))
          (join 1
           (join 0
            (stamp [1,2,190524121842807424486,0,185075721466985008411,186678202930882622486,1,185718201346939427206,190517402658816229606] (by decide +kernel))
            (stamp [1,2,196939086466523424246,0,189885725226738622406,192133167266619422246,0,177728842514916227846,187976204970756227526] (by decide +kernel)))
           (join 0
            (stamp [1,0,189562041850909823481,187319882034888232966,2,208439246906361839206,179320120659001026761] (by decide +kernel))
            (stamp [1,0,190847084322741832406,193414366330622631926,2,209733489906217837686,187644283114810635526] (by decide +kernel)))))
         (join 2
          (join 1
           (stamp [0,1,210729412410057826886,213927253329981831126,1,212024295729900226566,214582056409845030326] (by decide +kernel))
           (stamp [0,1,216165013897939435286,217762694209918639526,0,201134851818110636326,209462214001994635606] (by decide +kernel)))
          (join 1
           (join 0
            (stamp [1,2,200154050274317023926,0,193740689146515422166,195028210922421022006,0,190543567106627427206,192471009058516226806] (by decide +kernel))
            (stamp [0,1,183520449834521822726,194078450882417026486,1,185127971762413022566,195365892626325826086] (by decide +kernel)))
           (join 0
            (stamp [2,1,208150052306127432086,210387972746089036166,1,181260685874696230086,192138766970585034086] (by decide +kernel))
            (stamp [2,0,201440051146240233126,203367413170133032406,1,184475489570486628966,194393490306406632566] (by decide +kernel)))))))))
     (join 0
      (join 2
       (join 1
        (join 0
         (join 2
          (stamp [1,1,245573086785836286020,241410445873958693780,1,230847642762245901620,226678921522301162295] (by decide +kernel))
          (join 1
           (stamp [0,1,231139563330246662086,224097881618437869206,1,234992766802057059926,230510845586192266646] (by decide +kernel))
           (stamp [0,1,235940285282119494981,226977882666367502661,1,221548763026437873366,233390366570118698981] (by decide +kernel))))
         (join 2
          (stamp [1,1,234397967906014663285,229915246746150669605,1,241753730225797894580,234390607754011501380] (by decide +kernel))
          (stamp [1,1,225097645266138674021,223495084874198680421,1,196292362354421886901,0,219959404554415476646,226692528618154673126] (by decide +kernel))))
        (join 0
         (join 2
          (join 1
           (stamp [0,1,238195486146152319620,223152441962545927860,1,208767561618729895205,235004847058174722820] (by decide +kernel))
           (stamp [0,1,225699882346401993655,2,218991482442720347220,224716922370394006665,1,220921643018548330500,214173799842597202745] (by decide +kernel)))
          (join 1
           (stamp [1,1,225702123226369906421,217380760818590710181,0,2,234017325994238720421,222168282426516315861,209704919794750713461] (by decide +kernel))
           (join 0
            (stamp [2,1,218974441770637128341,218324441186602793896,1,210962039210780378936,0,211898759106722795786,216405962322677929861] (by decide +kernel))
            (stamp [2,1,230826686858257923061,217063722882628330500,1,219617803458518718501,204873878170812387546] (by decide +kernel)))))
         (join 2
          (join 1
           (stamp [1,223187404194321108260,212602599866504374905] (by decide +kernel))
           (stamp [0,1,233094368234165924900,220611084530503532100,2,196951403778541125060,214197641594434781145] (by decide +kernel)))
          (join 1
           (stamp [0,1,231160367882106702021,222837485266341108741,1,219009886154377078966,229570449322075504021] (by decide +kernel))
           (stamp [0,1,203954601634676315541,2,229236208058241124660,218667404882479520101,1,222207486898288310341,205564523730573916661] (by decide +kernel))))))
       (join 1
        (join 0
         (join 2
          (join 1
           (stamp [1,1,222492842298381070261,223132042538375473781,1,222171082354404277301,217690201114516280821] (by decide +kernel))
           (join 1
            (stamp [1,212249239530661884341,0,218634921346559471126,223127484642359468246] (by decide +kernel))
            (stamp [0,2,230484604514266696741,209676518578787493141,2,216091002282561074726,218968843090469889701] (by decide +kernel))))
          (join 1
           (join 2
            (stamp [1,1,215440440858578665941,216079801202559469381,1,215759001122576272741,211918200074672276181] (by decide +kernel))
            (join 0
             (stamp [1,1,205814677914831447446,204214357506881050726,1,210625319914761871061,207424679090839474501] (by decide +kernel))
             (stamp [1,1,208067880754684245766,207427400602705048806,1,205826920154752251846,201986359106853054886] (by decide +kernel))))
           (join 1
            (join 2
             (stamp [1,207117398682802679541,0,214781160626643466486,218313723730460263686] (by decide +kernel))
             (stamp [0,1,203263957914951477941,0,215420281290675482021,205815719194837862886,1,208716361442723475221,205835480602801078501] (by decide +kernel)))
            (join 0
             (join 2
              (stamp [1,207740518786822669766,220228602570531491461] (by decide +kernel))
              (stamp [0,1,211259480234775485541,206138758802912289061,1,213825481866673084021,209984680810772287381] (by decide +kernel)))
             (stamp [1,2,214472922578569066806,201994599482905081701,1,200717399290932285621,197516918395017087301] (by decide +kernel))))))
         (join 2
          (join 1
           (stamp [0,1,206824520754641851926,202662759610767457846,1,212918124834390649926,210676204170463455446] (by decide +kernel))
           (stamp [0,1,213227722882508281621,205865400658713888021,1,204594122234641060966,213878365098412284501] (by decide +kernel)))
          (join 1
           (join 0
            (stamp [1,1,198496200554869861861,200095320930836264901,1,200414440970832267941,198493480354885070981] (by decide +kernel))
            (stamp [1,1,198499402138741043526,198818602210737846166,1,198497802018756248806,196257001266822651446] (by decide +kernel)))
           (join 0
            (join 2
             (stamp [1,208095802130645076981,201693720234821083141] (by decide +kernel))
             (stamp [1,0,198165319874923474821,202651642090770673381,1,194957159106963460966,204886042242744281621] (by decide +kernel)))
            (stamp [1,1,193056120298909854086,188895238995031456726,1,197863401978822676901,194982281050904279701] (by decide +kernel))))))
        (join 0
         (join 2
          (join 1
           (join 0
            (join 1
             (stamp [1,220558922250522700421,213837800362699504021] (by decide +kernel))
             (stamp [2,0,225357083626449112661,229203005658310710501,1,223752923650461905781,217351881898625109381] (by decide +kernel)))
            (stamp [1,2,227294605610273900181,209046600282735496501,1,216408762842561903461,209687560970735506901] (by decide +kernel)))
           (join 0
            (join 2
             (stamp [1,0,209034679258869120261,217680602410617117861,1,209355719906855524661,0,215431561786735529781,222157404394533126981] (by decide +kernel))
             (join 1
              (stamp [1,208710759562847512981,0,215746681674701917861,220872523946533915381] (by decide +kernel))
              (stamp [0,1,205505558978961121541,2,213506121370777926341,201342678091072324181,1,214151322074709918981,204550119506955522581] (by decide +kernel))))
            (join 2
             (stamp [1,0,223126524834438715381,227292606922294712901,0,209043960962805922501,217050043954570719781] (by decide +kernel))
             (stamp [1,0,204878999674886711221,212565002658652308901,1,205520200314865115141,0,213196042618702719941,218641964986525917221] (by decide +kernel)))))
          (join 1
           (join 0
            (join 2
             (join 1
              (stamp [1,215107721186661894981,208386759314838698501] (by decide +kernel))
              (stamp [0,1,216382841722661903061,209341879802845106581,1,219908763570536300981,214787722122671504501] (by decide +kernel)))
             (join 1
              (stamp [1,1,204861078794925090741,200380677627037092501,1,166469094182,1,169902676807,202299718362990696341] (by decide +kernel))
              (join 0
               (stamp [2,1,169742681367,200696917651060303861,1,166213098662,168046693967] (by decide +kernel))
               (stamp [2,1,170549879527,208382680554827501781,1,198460437827077896661,167557100022] (by decide +kernel)))))
            (join 2
             (stamp [1,0,206156199914828293941,211282282314653892101,1,211277721938685897941,204876600138854701301] (by decide +kernel))
             (join 1
              (stamp [0,1,208709801450761088981,203908840098889092261,1,195586198419025069126,208074922162743490421] (by decide +kernel))
              (stamp [0,1,196547958147075495541,2,212868602682673899701,198145398627048298021,1,203593880882862693621,197192919139026696741] (by decide +kernel)))))
           (join 0
            (join 2
             (join 1
              (join 1
               (stamp [1,204224038706955508181,164933132277] (by decide +kernel))
               (stamp [0,1,208060119794886712901,202299558283032314661,2,217347323106617112421,206783960106885110501] (by decide +kernel)))
              (join 0
               (stamp [1,2,168101118422,168037116422,1,168485120102,168805121862] (by decide +kernel))
               (stamp [1,1,206464760162896314021,201024278715034715781,0,166117142117,166437140757] (by decide +kernel))))
             (join 1
              (join 0
               (stamp [1,1,167173105622,167461107382,1,167749109142,2,171566692087,167813109942] (by decide +kernel))
               (stamp [1,0,167877104822,168261103782,1,168485106822,168773108582] (by decide +kernel)))
              (join 0
               (join 2
                (stamp [1,0,167813115062,168165113862,0,168430718582,168750717302] (by decide +kernel))
                (stamp [1,1,168101111702,168430713382,1,168718715142,0,168613117542,168933116262] (by decide +kernel)))
               (join 2
                (stamp [1,0,168485112662,168837111462,0,169061116102,169413114822] (by decide +kernel))
                (stamp [1,0,168814710742,169157109542,1,169381112742,169678714422] (by decide +kernel))))))
            (join 2
             (join 1
              (stamp [0,1,213192522634669905701,206791480850838709061,2,210639642362697906021,196556278523049104181] (by decide +kernel))
              (stamp [0,1,196870358195093912421,0,197187798323107516501,202950680298939515221,1,206476281570814710021,197835079243037113221] (by decide +kernel)))
             (join 1
              (join 0
               (stamp [1,0,165637124357,195587398315106701541,1,169253104582,166437128277] (by decide +kernel))
               (stamp [1,2,211913483290662700821,198470279539006699061,1,199431079978979502341,195270598803092303941] (by decide +kernel)))
              (join 0
               (join 2
                (stamp [1,0,198784038851059510181,203586920538920308981,1,195584678195131512101,170053113782] (by decide +kernel))
                (stamp [1,0,169509108422,169861107222,0,170062711702,170414710422] (by decide +kernel)))
               (join 1
                (stamp [1,167429127477,167685129237] (by decide +kernel))
                (stamp [2,0,199428839851007511061,203591721426880309781,0,170766709222,171118707942] (by decide +kernel)))))))))
         (join 2
          (join 1
           (join 0
            (stamp [2,1,213861563626546677526,198499319306958683606,1,217379084690427492661,208736682066668298981] (by decide +kernel))
            (stamp [1,207475803034595490421,190833239874885096341] (by decide +kernel)))
           (join 0
            (stamp [1,1,213538603826559505621,207777322082718708821,2,202019240082886715701,0,206808681898772312981,213214844594566710341] (by decide +kernel))
            (stamp [2,1,200749801634836285046,216111885898435510341,1,209386844026579500501,197864280650892306421] (by decide +kernel))))
          (join 1
           (join 0
            (join 1
             (stamp [2,0,214808444314521090181,202326601498784270086,1,201365081210837884581,196564039810966687621] (by decide +kernel))
             (stamp [0,2,207446282106724296501,1,207439962930717891621,203278921738827494661,1,198809481050898691221,193368439499043494181] (by decide +kernel)))
            (join 2
             (stamp [1,203944282746686685461,194981880050933891221] (by decide +kernel))
             (stamp [1,0,197533961458874683381,201700363698717081541,1,201375482986761086661,197534441826865889461] (by decide +kernel))))
           (join 0
            (join 2
             (stamp [1,1,209047643098666700101,203606521474817103141,1,195605319235028306261,0,206481082402780310661,211607164754605108021] (by decide +kernel))
             (join 1
              (stamp [0,1,198157880194971497781,2,211278443986642701701,198795240538956299941,1,203603962658785895541,198802841290912298501] (by decide +kernel))
              (join 0
               (stamp [1,0,193354198939113904501,198157240674970703301,2,200396200866933907861,0,191751558587162706661,197194600499001905461] (by decide +kernel))
               (stamp [1,192401799427088301461,2,206482283490730705301,193039079723076303541] (by decide +kernel)))))
            (join 1
             (stamp [0,1,195293480882957094981,188892359059128297861,1,200419803354773092741,196898682202877095461] (by decide +kernel))
             (join 2
              (stamp [0,199773961650861903941,205860284378654701381] (by decide +kernel))
              (stamp [0,1,199767962410850699061,194646760858994701861,2,202015243530750698821,186971959307142697141] (by decide +kernel))))))))))
      (join 2
       (join 1
        (join 0
         (join 2
          (stamp [1,0,236978690937751480180,241472535225530677380,0,223212368393991492260,236346213097716288420] (by decide +kernel))
          (stamp [1,1,230244931713809869381,229602211457845074821,1,225759329865967480341,201756447986119485781] (by decide +kernel)))
         (join 2
          (stamp [1,0,233805095321699457205,237339499385496254485,0,240840377217498684500,233173657289664262885] (by decide +kernel))
          (stamp [1,0,178744612457842668181,207879016481638665461,0,174248769849972297556,180033335033743474021] (by decide +kernel))))
        (join 0
         (join 2
          (stamp [1,0,218384923578227562105,208179729777999499540,1,223505086402072369865,213260682874358777065] (by decide +kernel))
          (join 1
           (stamp [0,2,225430048514096298340,192780604402424294501,2,231843812929826693700,220954289514083490021] (by decide +kernel))
           (stamp [0,1,228940850962023505061,222537808746212310901,2,222237809426125904420,208768124034381957466] (by decide +kernel))))
         (join 2
          (stamp [1,0,234434054513713094660,238928698689485089700,0,206267651002001904820,232842535865700298820] (by decide +kernel))
          (join 1
           (stamp [0,2,216495332522009870805,226408373713835485541,172328210513957136026] (by decide +kernel))
           (stamp [0,2,229292054049833098740,219362690906064295061,2,201784533841997074645,224817335201804289541] (by decide +kernel))))))
       (join 1
        (join 0
         (join 2
          (join 1
           (stamp [0,1,215811968258205847926,214849807770255452966,1,217746051370051445846,217103810986087450486] (by decide +kernel))
           (stamp [0,1,211327646410372258086,206205324658527463206,1,214861489906173055206,211659088610280259926] (by decide +kernel)))
          (join 1
           (join 0
            (stamp [2,1,209717407218343444166,209395566914373049046,1,190838601962889058181,193076522442840263301] (by decide +kernel))
            (stamp [2,1,211011490162199442246,211009489938218646726,1,191162443946735440006,191800603962731444406] (by decide +kernel)))
           (join 0
            (stamp [2,1,206513565842465054006,202671564410592258966,1,191474441714897068421,181232280451005073621] (by decide +kernel))
            (stamp [2,1,209407409106283451206,206845248066368255766,1,189558603018809848806,185716601626931453206] (by decide +kernel)))))
         (join 2
          (join 1
           (stamp [0,2,212324290130120247206,182253248250289861141,2,215858854153902644806,181932849738250642406] (by decide +kernel))
           (stamp [0,2,188639408306279455766,180328207162373870101,2,213293972682018652566,189930531498115466821] (by decide +kernel)))
          (join 1
           (join 0
            (stamp [2,1,211665892946072240246,211983732762083444326,1,194696767546525838086,195654767578517842086] (by decide +kernel))
            (stamp [1,2,211680455641954638246,196631410738357836166,171669727402589040806] (by decide +kernel)))
           (join 0
            (stamp [2,1,211021492090130648486,209419331274191452566,1,194692766938563446086,192770686082629850086] (by decide +kernel))
            (stamp [2,0,203351250778261048246,205278612762149846726,1,197267250266377043366,196305089634419446966] (by decide +kernel))))))
        (join 0
         (join 2
          (join 1
           (stamp [0,1,198523002170753868326,209086365282484291941,1,207176686962420264566,201094284818606669286] (by decide +kernel))
           (stamp [0,1,201403722786705097461,2,203640444122697085606,210357246138475501061,1,210377247562369092501,204294525482545897541] (by decide +kernel)))
          (join 1
           (join 0
            (stamp [1,0,188590360443015481141,194676923218809079221,1,194031882370863484101,189870681114974686741] (by decide +kernel))
            (stamp [2,1,203323086722482660326,198520844930637864806,1,193403403986769874981,182521082386905079701] (by decide +kernel)))
           (join 0
            (join 2
             (stamp [1,198832442922756292261,0,189859720579026680006,198186283906761077606] (by decide +kernel))
             (stamp [1,0,195302282530864290181,182500359539141069766,0,186019959771119495461,194346443090853892981] (by decide +kernel)))
            (stamp [1,0,184118842578901087141,195645565162713884821,2,201723325586598692341,0,181544920107133872166,190191723578854669766] (by decide +kernel)))))
         (join 2
          (join 1
           (stamp [0,1,211990770778185860806,208148369250310665046,2,188969010418202660326,185114848594258694596] (by decide +kernel))
           (stamp [0,1,203345887434461869366,211668529890248292101,0,203040690506219485861,212328132810078683221] (by decide +kernel)))
          (join 1
           (join 0
            (stamp [2,1,207177090258270656646,204294848986373060806,1,190208524930724254086,179006443282865058166] (by decide +kernel))
            (stamp [2,0,200466769266381855846,203034131450248253926,1,194703008834477850566,192460847770560254166] (by decide +kernel)))
           (join 0
            (stamp [1,2,200132607474500264886,186692445570699479861,0,195970046082669886901,188289724610805066406] (by decide +kernel))
            (stamp [2,0,188622206994573863446,199189649570399461126,1,183178686482663457766,189584288442525878981] (by decide +kernel)))))))))))
   (join 2
    (join 0
     (join 2
      (join 1
       (stamp [0,1,243363,276898,2,251123,264018] (by decide +kernel))
       (stamp [0,1,365948,2,314658,384188,2,293538,359068] (by decide +kernel)))
      (join 1
       (join 0
        (stamp [1,1,245458,253218,2,268098,0,262738,244643] (by decide +kernel))
        (stamp [1,250258,2,247843,242483] (by decide +kernel)))
       (join 0
        (join 2
         (stamp [1,333173,1,296978,56929327563784] (by decide +kernel))
         (join 1
          (stamp [1,273618,59569344281459] (by decide +kernel))
          (stamp [2,0,55121417155144,292258,1,61881283487539,58681267551624] (by decide +kernel))))
        (stamp [2,1,258883,288258,1,270018,0,284338,260803] (by decide +kernel)))))
     (join 2
      (stamp [0,1,247843,279698,265378] (by decide +kernel))
      (join 0
       (stamp [1,2,241123,252178,1,248483,272258] (by decide +kernel))
       (stamp [0,257458,238563] (by decide +kernel)))))
    (join 0
     (join 2
      (join 1
       (join 0
        (join 2
         (join 1
          (stamp [0,1,237458,245138,1,223443,229763] (by decide +kernel))
          (stamp [0,1,62817274636964,63249280244324,0,2,240963,254498,255138] (by decide +kernel)))
         (join 1
          (join 0
           (stamp [1,0,179433102377427426366,175605903369402618486,0,227741662369409825126,228709024329328225206] (by decide +kernel))
           (stamp [1,2,235138,1,69625137016804,70129096219844,1,230641188225167423846,68577144226884] (by decide +kernel)))
          (join 0
           (stamp [1,2,234146223745277033285,224214460345507431046,181009898641502673396] (by decide +kernel))
           (stamp [1,1,68809129829924,68929122632964,208224062289338671636] (by decide +kernel)))))
        (join 2
         (stamp [1,0,242498,227763,0,254098,236723] (by decide +kernel))
         (join 1
          (join 0
           (stamp [1,1,70193117819044,70649088221604,2,226563,226483827145169856596] (by decide +kernel))
           (stamp [1,206968,240898] (by decide +kernel)))
          (stamp [0,1,0,69809105030884,71393046630484,228398385705193069796,1,245458,69881065850019] (by decide +kernel)))))
       (join 0
        (join 2
         (join 1
          (stamp [1,1,65953177048644,65497217852164,0,236708541289457059205,65017278655524] (by decide +kernel))
          (stamp [0,1,231902938881636266725,237657980161458692740,1,235438542969419462085,211753180585588268645] (by decide +kernel)))
         (join 1
          (stamp [0,1,229013660161467462821,208208218865551470421,1,229988623601317860101,222623422425385866661] (by decide +kernel))
          (stamp [0,1,202742854769717130586,200825334041795506355,1,218437978601520324986,215871576881613133065] (by decide +kernel))))
        (join 2
         (join 1
          (stamp [1,261378,2,251283,265298] (by decide +kernel))
          (stamp [0,1,66785231457284,234489744793361062885,2,256323,270498] (by decide +kernel)))
         (join 1
          (stamp [0,1,230323906865183457381,229679105809237862980,1,70001060254659,69049104259219] (by decide +kernel))
          (stamp [0,1,209194384441313868580,224847820697421126265,1,227429665569200313785,226144704297254719385] (by decide +kernel))))))
      (join 1
       (join 0
        (join 2
         (join 1
          (join 0
           (join 1
            (stamp [2,0,215568940633658615126,217176382841553015606,1,179734777521957011926,207560698913841815206] (by decide +kernel))
            (stamp [1,2,223569264241423420406,211078460017752218566,210121498153822622806] (by decide +kernel)))
           (join 1
            (stamp [2,0,218143824809457016166,219111186657370616726,0,181985020329809814406,187740462497697814966] (by decide +kernel))
            (stamp [1,2,223264067033311420886,211733423113610618966,210776461345675422806] (by decide +kernel))))
          (join 0
           (stamp [1,0,188674295385945827926,190281817489841027686,0,211069656049891434886,212357177993797034166] (by decide +kernel))
           (stamp [1,0,204049259481745827366,211416781377658627046,0,213004699857710633446,213652221641629832646] (by decide +kernel))))
         (join 1
          (join 0
           (join 1
            (join 1
             (join 2
              (stamp [0,199228617914064210006,200836219793963410646] (by decide +kernel))
              (stamp [0,0,180656694434424208246,181940615514359408566,0,182904456546297808966,183868297538239409286] (by decide +kernel)))
             (stamp [1,2,201150858481993012726,0,192817256370253810886,193784938050162611366,0,185461095210303413366,186428696930209013766] (by decide +kernel)))
            (join 2
             (stamp [1,0,206904539737882616646,207232061281811416886,193466215946075420006] (by decide +kernel))
             (stamp [0,1,183534774026359414966,194092855042256218246,1,185142375890255415206,194740376714169818326] (by decide +kernel))))
           (join 1
            (join 1
             (join 2
              (stamp [0,201803821585869011286,202771263289781811926] (by decide +kernel))
              (stamp [0,0,184832058506184209606,185475899442130609926,0,186119660354079410246,186763421234029810566] (by decide +kernel)))
             (stamp [1,2,202445981641835413766,0,194432539666077011926,195080061225995412406,0,188672298586120214166,189319820186036214566] (by decide +kernel)))
            (join 2
             (stamp [1,0,207239582777742617126,207247104241676217366,194761259241913020086] (by decide +kernel))
             (stamp [0,1,186109977666160215526,195387978330088218326,1,187077579362069815766,196035579898009818406] (by decide +kernel)))))
          (join 0
           (join 1
            (stamp [0,1,186415493586314622406,196013414290241025766,1,187703015330223422246,196660935898161025366] (by decide +kernel))
            (stamp [2,0,204334935074037031686,205302376889949031046,1,185134452890312227846,195368373394253031046] (by decide +kernel)))
           (join 1
            (stamp [0,1,177146617010137822086,197308457442085024966,2,203081819897857024166,1,198273500321960221046,200191500625920223766] (by decide +kernel))
            (stamp [0,1,199226377706044227926,200824297866013030806,1,199233979161977027286,200831899289949030006] (by decide +kernel))))))
        (join 2
         (join 1
          (join 0
           (join 1
            (stamp [2,0,219758468401290617286,220085670073217017846,0,201827824497597815526,209195106313505816086] (by decide +kernel))
            (stamp [1,2,222638789721205821286,211748306017481019446,192231264377539422806] (by decide +kernel)))
           (join 2
            (stamp [1,0,220412791665148218406,220419833185084218966,0,222648631865117822726,73305063422804] (by decide +kernel))
            (stamp [1,0,209842308041421816646,210489429681344217206,0,212718308417369020886,212725669953302620966] (by decide +kernel))))
          (join 0
           (stamp [1,0,212064303193577026726,212391824945501026406,0,213979903369554631926,214307585049482631126] (by decide +kernel))
           (stamp [1,0,212719346633428226086,212726948281359425766,0,214315346689413830406,214323188281348229606] (by decide +kernel))))
         (join 1
          (join 0
           (join 1
            (join 2
             (stamp [0,1,203418704913699412646,205336625329652215126,1,203746066481621813286,205664066801583415526] (by decide +kernel))
             (join 0
              (stamp [1,0,193487182097982610886,194130862945936211206,0,196045182545926613446,196368943329885813606] (by decide +kernel))
              (stamp [1,0,188054623769892211606,188378304577848211926,0,196692624105846613846,196696384865807414086] (by decide +kernel))))
            (join 0
             (stamp [1,0,196367901569949816726,196691662369909816886,2,209172545865579420086,196363101425935418406] (by decide +kernel))
             (stamp [1,0,191571423161869816966,191895103937831417126,2,208860067177522620166,196690622905863418486] (by decide +kernel))))
           (join 1
            (join 2
             (stamp [0,1,204073267985548213926,205671348201517016006,0,204077748753505815366,204401349537466615686] (by decide +kernel))
             (join 0
              (stamp [1,0,188701905361806612246,189025586137765812566,0,197020065609769814326,197023746345732214566] (by decide +kernel))
              (stamp [0,1,190625186897725812886,197347427073696214806,2,199274308193597014486,1,196390548049666612806,197668788185641014646] (by decide +kernel))))
            (join 0
             (stamp [2,2,208230867425474619526,196066145433633018726,1,2,201822386897622616886,189337744681797816086,190298224361793818486] (by decide +kernel))
             (stamp [1,2,206956869673430618326,2,201829828233559417126,189665266113727416326,0,198948466265696219366,200228226969662619366] (by decide +kernel)))))
          (join 0
           (join 1
            (stamp [1,2,204054222737722622566,0,198281101761893820886,198288703161828220726,0,191243740433941824246,191571341897873023846] (by decide +kernel))
            (stamp [0,1,199241660601911426726,200839660697887429206,1,199249422025847426086,200527422097826628406] (by decide +kernel)))
           (join 1
            (join 2
             (stamp [0,204384624889621023286,204392306457550623046] (by decide +kernel))
             (stamp [0,1,198296384537764220566,199574544649740222566,0,191261185057741021366,191265025825704221206] (by decide +kernel)))
            (stamp [0,1,192857183433785025526,200215343481767427606,2,206308706545521826726,0,199577665121704225126,199581665865671424806] (by decide +kernel)))))))
       (join 0
        (join 2
         (join 1
          (join 0
           (stamp [2,1,218113737769724242486,216508936521812249286,1,187063733818025840086,185459092682105846806] (by decide +kernel))
           (stamp [2,1,219088941137569040086,218124300049637846006,1,188998937465841837766,188354456497901043606] (by decide +kernel)))
          (join 0
           (stamp [2,1,206904054729945856166,218743655881827480741,1,191220293930001070581,186723970986130697796] (by decide +kernel))
           (stamp [2,1,216199658569737852006,193795016705869858006,1,193475657593808266261,209779415025897892116] (by decide +kernel))))
         (join 1
          (join 0
           (join 2
            (stamp [1,0,206890535362007438486,207538057089923437366,0,206566054634050645206,207533656409960243686] (by decide +kernel))
            (stamp [1,0,172321490362421836326,174249012394308235286,0,185437329842446642966,187684851906327441446] (by decide +kernel)))
           (join 2
            (stamp [1,0,207865658761845836246,208193340385772235046,0,208181338129876242086,208829099785797840566] (by decide +kernel))
            (stamp [1,0,175536694290207434166,188028376090115433046,0,188972533842221039926,189940295666125838406] (by decide +kernel))))
          (join 0
           (join 2
            (stamp [1,0,204961653466132251926,206569255378028250006,0,202077171866254658726,204324853978128256326] (by decide +kernel))
            (stamp [1,0,171353088746524249526,186720610978386647606,1,194393650498408253366,185751569450487456566] (by decide +kernel)))
           (join 2
            (stamp [1,0,207537017185933048006,208184858937845846006,0,205932695962017053926,207220697841915451526] (by decide +kernel))
            (stamp [1,0,188648373026268245686,196336294946162643766,0,187044211842349051526,188972213922226649126] (by decide +kernel))))))
        (join 2
         (join 1
          (join 0
           (stamp [2,1,219424464321430637606,218780143369484242726,1,189974540849681835446,189650300009727440406] (by decide +kernel))
           (stamp [1,0,215591346577412234726,215599428161346633526,2,218796466553345039366,194140783905471471316] (by decide +kernel)))
          (join 0
           (stamp [2,1,217495822129559447766,196371500601657052886,1,193175581001642661861,211715498689707486436] (by decide +kernel))
           (stamp [2,1,218152545505402643526,197668704241475447686,1,206936543121498676036,193492302113542680676] (by decide +kernel))))
         (join 1
          (join 0
           (join 2
            (stamp [1,0,208201181961702633926,208209023505636232806,0,208837021401724238966,208845102977654637446] (by decide +kernel))
            (stamp [1,1,190917099353954630246,198275179329943432566,0,190908217418037836886,191236299105956235366] (by decide +kernel)))
           (join 1
            (stamp [0,1,201173423489754629686,201811583393749831766,1,200861504857697028646,201499744761693030486] (by decide +kernel))
            (stamp [0,1,202129743145754633766,202447902873762635846,0,200535023193761033686,200539184025724232886] (by decide +kernel))))
          (join 0
           (join 2
            (stamp [1,0,208832940625764244086,208841182273688242086,0,207868859649822649126,208517261401736246646] (by decide +kernel))
            (stamp [1,0,197304296770067441846,191552458521979439926,0,190260375874118646806,191228697738021044406] (by decide +kernel)))
           (join 1
            (stamp [0,2,208849503881615440006,191880860217897837926,0,201171502745773037526,201175823601734636486] (by decide +kernel))
            (stamp [2,0,208525823105655444246,208534544769579441766,0,191557259521930642086,190609981257847439686] (by decide +kernel)))))))))
     (join 2
      (join 0
       (join 1
        (stamp [0,2,247458,1,239378,246498,1,226883,216408] (by decide +kernel))
        (join 2
         (stamp [0,1,242403,249523,241683] (by decide +kernel))
         (join 0
          (stamp [1,0,254498,236883,1,259058,69977083462659] (by decide +kernel))
          (stamp [1,234563,255458] (by decide +kernel)))))
       (stamp [0,1,244498,2,237283,248498,0,230323,229203] (by decide +kernel)))
      (join 0
       (join 2
        (join 1
         (join 0
          (join 1
           (join 2
            (stamp [0,236098,221523] (by decide +kernel))
            (stamp [0,1,210496551257271417766,212733031441239421126,1,210823512761203418326,212420392881179421286] (by decide +kernel)))
           (stamp [0,1,212734549873293825446,214011029849284228886,1,212742151433229825126,213698951385223428086] (by decide +kernel)))
          (join 2
           (stamp [1,207448,242018] (by decide +kernel))
           (stamp [1,0,200688,205928,1,203888,2,211448,205488] (by decide +kernel))))
         (join 0
          (join 1
           (stamp [0,1,215287589721283432326,215604069137305835766,1,214655831257222631046,214972710721241834086] (by decide +kernel))
           (stamp [0,1,215280708449337039206,215277267657375442646,1,214969590097268237046,214966469393300240086] (by decide +kernel)))
          (join 0
           (stamp [1,1,214344232777162629846,214661432289179432406,1,214658631729201834886,214655911097228237446] (by decide +kernel))
           (stamp [0,1,245538,213064391849200234406,0,210768,246578] (by decide +kernel)))))
        (join 1
         (join 0
          (join 1
           (join 0
            (join 1
             (join 2
              (stamp [0,204724950305429015926,204728551057392216246] (by decide +kernel))
              (stamp [1,2,199280549305541814086,0,196394148761629813206,196397749457594613526,0,197354788489625815206,197358389169591415446] (by decide +kernel)))
             (stamp [1,2,206644230969373018566,0,198633108553605016886,198316789217573017046,0,193511987665629819366,193515748353597019366] (by decide +kernel)))
            (join 2
             (stamp [1,0,204732071793357016486,205055592513321816806,0,206648871817330619526,206332632521300219526] (by decide +kernel))
             (join 1
              (join 0
               (stamp [2,199925030449481015366,1,196721270137559413846,197679750193541815286] (by decide +kernel))
               (stamp [1,0,198006231201505014486,198007991529488214646,192241670505524215926] (by decide +kernel)))
              (stamp [0,1,198320469881541017126,199278949897527418566,1,198324150529509817286,198962710537497818646] (by decide +kernel)))))
           (join 0
            (join 2
             (stamp [1,197999987977483422726,205996628025461026006] (by decide +kernel))
             (stamp [1,1,191271667233640220166,198630067289623421846,0,199585586609638624406,199269587337607424086] (by decide +kernel)))
            (join 1
             (stamp [0,1,200877909057552220886,206640389049541022406,1,196713749729521820806,201520309713512222166] (by decide +kernel))
             (stamp [2,205684629481401025286,0,199273668065575423766,198957668793545023366] (by decide +kernel)))))
          (join 2
           (join 1
            (join 0
             (stamp [1,0,205059113225288217046,205062633929255417366,0,206336313209269819606,206339993897240219686] (by decide +kernel))
             (stamp [2,199808,0,1,205063835025207417286,206021354969194619366,2,192253,199008] (by decide +kernel)))
            (join 0
             (stamp [1,2,208897753193205022566,204093111473332221686,205052710913342624566] (by decide +kernel))
             (stamp [1,0,206981274489200221846,206665115153173821766,2,209223194449146624246,204738632809264223366] (by decide +kernel))))
           (join 1
            (join 0
             (join 1
              (join 1
               (stamp [0,0,198009751849471414806,204411512177454614966,0,204413272497438615126,198971032817422615286] (by decide +kernel))
               (stamp [2,200253272049393016646,0,197367031481477815766,197370632113446616006] (by decide +kernel)))
              (stamp [0,1,198327831177479417366,198966471177468218646,1,192887511825449017526,198650231817439418646] (by decide +kernel)))
             (join 1
              (join 0
               (stamp [1,0,198972713137406615446,198974473449390615686,0,204735513121397816566,204737273433382616646] (by decide +kernel))
               (stamp [1,2,201543275193255416326,0,197697993985365815446,197699754281350615606,0,199615113745367416806,199616874049352216886] (by decide +kernel)))
              (join 2
               (stamp [0,201216873225325018566,201220553889295418646] (by decide +kernel))
               (stamp [0,1,198013032737407417286,198331832713399418246,1,197696713353377817366,198335593329371418326] (by decide +kernel)))))
            (join 0
             (join 1
              (stamp [0,1,199605111169458619926,200243751137450621126,1,199288951793431419766,199927751769423420966] (by decide +kernel))
              (stamp [0,192241749505513823046,2,203767992417329023046,198643670641465022246] (by decide +kernel)))
             (join 1
              (stamp [0,1,198972872425403419686,199611672393397020726,0,198975192761385820086,199933193105370620006] (by decide +kernel))
              (stamp [0,2,203452073081302622726,191927751313437021926,0,199932952673375422006,199615033009361821846] (by decide +kernel)))))))
         (join 0
          (join 1
           (join 0
            (stamp [1,1,200229586217640227606,200867986129637029206,0,194143424841688232086,195103665657653031286] (by decide +kernel))
            (stamp [1,2,206641589417393028166,0,200550627985558626646,200234788705529026086,1,195430867289584229446,195749427073588230806] (by decide +kernel)))
           (join 0
            (stamp [1,0,201180144441697835526,200864545273661034486,0,201496863953714638886,201181424817676237686] (by decide +kernel))
            (stamp [1,0,195745026105625833526,195429506921591432486,0,201185985673638636486,196066626521601835206] (by decide +kernel))))
          (join 2
           (join 1
            (stamp [0,1,206010070849336227046,206647350497343429446,1,205378552265280225846,205696311953286627846] (by decide +kernel))
            (stamp [0,1,206964710081356231926,206962069593373834406,1,206013991585297029846,206331751169310631846] (by decide +kernel)))
           (join 1
            (join 0
             (stamp [1,0,199919029425500225526,199603270129471424966,0,200876389185497028006,200240789913469027206] (by decide +kernel))
             (stamp [1,0,192887590841443424406,2,203774073617269824246,198969751905399423366,0,199925270633440226486,199609751353412225686] (by decide +kernel)))
            (join 0
             (stamp [1,0,201513748905500230566,200878309649470629526,0,201831108569507433046,201515829345477031846] (by decide +kernel))
             (stamp [1,0,200562950385442628566,199927671129413827526,0,201200630105447430646,200565510873417829366] (by decide +kernel))))))))
       (join 2
        (join 0
         (stamp [1,1,211958,204608,0,1,213048,246978,243218] (by decide +kernel))
         (stamp [0,1,223123,225923,208648] (by decide +kernel)))
        (join 0
         (join 1
          (join 2
           (join 0
            (stamp [1,0,199648,204728,0,202688,195213] (by decide +kernel))
            (stamp [1,192893,211878] (by decide +kernel)))
           (join 0
            (join 1
             (join 0
              (join 1
               (stamp [1,2,201546715793226616646,0,197701434585335415766,198979194889320215926,0,199298634361337816966,199300394665322617126] (by decide +kernel))
               (stamp [2,200904234537265818726,1,2,199941434961277817686,197379274073345017286,198019353945343418326] (by decide +kernel)))
              (join 1
               (join 2
                (stamp [198128] (by decide +kernel))
                (stamp [0,1,198660875185305816086,198023995161301016886,2,198987275825246616806,1,197385515561287416086,197704715529283416806] (by decide +kernel)))
               (stamp [0,1,199621274945303418006,218184394905299418726,1,199623115249289818006,199942315209285818726] (by decide +kernel))))
             (join 0
              (stamp [1,2,201862314481257020326,0,198656953737344219606,198338954057329819526,0,199617113353347421686,199299193697333821526] (by decide +kernel))
              (stamp [1,2,201546235129229820166,0,198340874377315419446,198342874705301819366,0,205381274033319421286,193859354369305821126] (by decide +kernel))))
            (join 1
             (join 0
              (join 2
               (stamp [198848] (by decide +kernel))
               (join 1
                (join 2
                 (stamp [197808] (by decide +kernel))
                 (stamp [1,2,197328,0,197386715881272216166,197168,0,197706475825269816886,197708236113255417046] (by decide +kernel)))
                (stamp [0,1,204426795721269017686,198345995681265818326,1,198984636017255417766,198347915985253018326] (by decide +kernel))))
              (stamp [0,1,198128,199088,198688] (by decide +kernel)))
             (join 2
              (stamp [0,201008,193613] (by decide +kernel))
              (join 0
               (join 1
                (stamp [0,2,200265915985219419526,198023755129284219126,1,198667195945249818966,198666475905247419526] (by decide +kernel))
                (stamp [0,198663274945282620566,198345355273269020406] (by decide +kernel)))
               (stamp [2,200208,0,1,199488,198026395681253020006,199808] (by decide +kernel)))))))
          (join 0
           (join 1
            (join 0
             (stamp [1,2,207625035577141824966,0,200255113249341023366,199937273593327423046,1,198007112713357825286,204406152601358626166] (by decide +kernel))
             (stamp [2,205008,1,0,199619513937314622806,199621674281301022486,0,200257753785311424246,199940074137298623846] (by decide +kernel)))
            (join 2
             (stamp [1,198663513089239427766,205381672729249829366] (by decide +kernel))
             (join 0
              (stamp [1,194488391865385826486,199930471633389028166] (by decide +kernel))
              (stamp [2,1,203459354585221825926,204097594377225027366,1,198975032937342625046,199613352745344226486] (by decide +kernel)))))
           (join 2
            (stamp [1,203968,206048] (by decide +kernel))
            (join 1
             (join 0
              (stamp [1,0,200579914625287422246,200262074969273821926,0,199622394489285823446,218824714841272223046] (by decide +kernel))
              (stamp [2,202528,1,0,198666155513253021206,201248,0,198984875409250622246,198667275753237821846] (by decide +kernel)))
             (join 0
              (stamp [1,0,200260794345285024726,199943274713271424246,0,200579274193285026006,200261834569272225366] (by decide +kernel))
              (stamp [1,0,218825755073258623686,200584235433245823206,0,206344474937258624806,218827035313245824166] (by decide +kernel)))))))
         (join 0
          (join 2
           (stamp [1,200848,203328] (by decide +kernel))
           (join 1
            (stamp [0,1,198768,0,200208,200128,1,208598,199888] (by decide +kernel))
            (join 0
             (stamp [1,0,201728,201408,0,1,202768,203568,202688] (by decide +kernel))
             (stamp [1,200928,201888] (by decide +kernel)))))
          (stamp [0,1,200048,201248,0,193213,205128] (by decide +kernel))))))))))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 180000000 in
private theorem coverChart3 : Holds 3 (root 3) :=
  (join 2
   (join 0
    (stamp [1,2,168723,167203,2,203523,0,209203,190483] (by decide +kernel))
    (stamp [1,138723,161523] (by decide +kernel)))
   (join 0
    (join 1
     (stamp [0,2,171683,1,161843,176883,158003] (by decide +kernel))
     (join 0
      (join 2
       (stamp [1,195923,212083] (by decide +kernel))
       (join 1
        (stamp [2,192883,174448] (by decide +kernel))
        (stamp [2,189488,0,1,205363,193648,201843] (by decide +kernel))))
      (stamp [1,178803,179928] (by decide +kernel))))
    (stamp [1,137923,2,159843,158643] (by decide +kernel))))

theorem coverage : Coverage :=
  complete coverChart0 coverChart1 coverChart2 coverChart3

end Ouyang.Cells

theorem OMA.solution : OMA.R_ouyang_one_sided_restricted_sumsets_all_primes_R1.H2 := by
  apply Ouyang.H2_of_no_small
  intro p hp A B C h
  let : Fact p.Prime := ⟨hp⟩
  exact Ouyang.no_signal_of_coverage h
    (Ouyang.no_jointLift A B C h.hcap h.hb h.hba h.hac h.hc h.hsum) Ouyang.Cells.coverage
