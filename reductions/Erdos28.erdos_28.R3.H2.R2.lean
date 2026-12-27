import OMAReductions.R_Erdos28_erdos_28_R3

-- Reduction Erdos28.erdos_28.R3.H2.R2 of step Erdos28.erdos_28.R3.H2
-- Credit: @ywb10150011

/-
# Abel Generating-Function Cauchy Product and Additive-Energy Reduction for Erdős 28

This reduction (`Erdos28.erdos_28.R3.H2.R2`, orthogonal to `R3.H2.R1`'s dyadic-band Ramsey
differences) transforms the integer core of Erdős–Turán Conjecture (`Erdos28.erdos_28.R3.H2`)
into an exact analytic generating-function problem on `r ∈ (0, 1)`:

1. **Finite-edit basis normalization**: any asymptotic basis `A ⊆ ℕ` with `(A + A)ᶜ` finite and
   tail-bounded `sumRep A` extends by the finite set `F = insert 0 (A + A)ᶜ` to an exact bounded
   additive basis `B = F ∪ A` satisfying `0 ∈ B` and `1 ≤ sumRep B n ≤ C` for all `n : ℕ`.
2. **Finite counting, Cauchy–Schwarz, and additive-energy bounds**: for every `N : ℕ`, with
   `B_N := (Finset.Iic N).filter (· ∈ B)`, proves unconditionally:
   - `∑ n ∈ Finset.range (2 * N + 1), sumRep B_N n = B_N.card ^ 2`
   - `N + 1 ≤ B_N.card ^ 2` and `B_N.card ^ 2 ≤ C * (2 * N + 1)`
   - `B_N.card ^ 4 ≤ (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep B_N n ^ 2`
   - `∑ n ∈ Finset.range (2 * N + 1), sumRep B_N n ^ 2 ≤ C * B_N.card ^ 2`
3. **Exact parity law on doubled elements**: for every `a ∈ B`, `Odd (sumRep B (2 * a))`.
4. **Exact Abel generating-function Cauchy product identity and sharp sandwich**: for every
   `r ∈ (0, 1)`, defining `f_B(r) := ∑' a : ℕ, if a ∈ B then r ^ a else 0`:
   - `f_B(r) ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * r ^ n`
   - `1 ≤ (1 - r) * f_B(r) ^ 2` and `(1 - r) * f_B(r) ^ 2 ≤ C`
   - `(1 - r) * f_B(r) ^ 2 ≤ (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ≤ C * (1 - r) * f_B(r) ^ 2`
5. **Exact zero-strengthening dichotomy** at the critical constant `2`:
   - `H1`: no such exact bounded basis satisfies `∀ r₀ < 1, ∃ r ∈ (max 0 r₀, 1), (1 - r) * f_B(r)^2 ≤ 2`.
   - `H2`: no such exact bounded basis satisfies `∃ r₀ < 1, ∀ r ∈ (max 0 r₀, 1), 2 < (1 - r) * f_B(r)^2`.
-/

open Filter Set AdditiveCombinatorics Finset
open scoped BigOperators Classical Pointwise

namespace OMA.R_Erdos28_erdos_28_R3_H2_R2

-- ============================================================================
-- Section 1: Basic properties and finite-edit normalization of sumRep
-- ============================================================================

private lemma sumRep_mono {A B : Set ℕ} (h : A ⊆ B) (n : ℕ) :
    sumRep A n ≤ sumRep B n := by
  simp only [sumRep_def]
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, h hp.2.1, h hp.2.2⟩

private lemma sumRep_insert_le (A : Set ℕ) (a n : ℕ) :
    sumRep (insert a A) n ≤ sumRep A n + 2 := by
  simp only [sumRep_def]
  let S := (Finset.HasAntidiagonal.antidiagonal n).filter fun p => p.1 ∈ A ∧ p.2 ∈ A
  let T := (Finset.HasAntidiagonal.antidiagonal n).filter fun p =>
    p.1 ∈ insert a A ∧ p.2 ∈ insert a A
  have hsub : T ⊆ S ∪ {(a, n - a), (n - a, a)} := by
    intro p hp
    simp only [T, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
      Set.mem_insert_iff] at hp
    rcases hp with ⟨hsum, h1 | h1, h2 | h2⟩
    · apply Finset.mem_union_right
      have : p = (a, n - a) := Prod.ext h1 (by omega)
      simp [this]
    · apply Finset.mem_union_right
      have : p = (a, n - a) := Prod.ext h1 (by omega)
      simp [this]
    · apply Finset.mem_union_right
      have : p = (n - a, a) := Prod.ext (by omega) h2
      simp [this]
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum, h1, h2⟩
  have hle : T.card ≤ S.card + 2 := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_le_two _))
  convert hle

private lemma sumRep_union_finset_le (A : Set ℕ) (F : Finset ℕ) (n : ℕ) :
    sumRep ((F : Set ℕ) ∪ A) n ≤ sumRep A n + 2 * F.card := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    rw [Finset.coe_insert, Set.insert_union, Finset.card_insert_of_notMem ha]
    have h1 := sumRep_insert_le ((F : Set ℕ) ∪ A) a n
    omega

private lemma sumRep_pos_iff (A : Set ℕ) (n : ℕ) :
    1 ≤ sumRep A n ↔ n ∈ A + A := by
  rw [sumRep_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at h
    exact ⟨a, h.2.1, b, h.2.2, h.1⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨(a, b), Finset.mem_filter.mpr
      ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hab, ha, hb⟩⟩

private lemma sumRep_filter_eq {A : Set ℕ} {N n : ℕ} (hn : n ≤ N) :
    sumRep (((Finset.Iic N).filter (· ∈ A) : Finset ℕ) : Set ℕ) n = sumRep A n := by
  simp only [sumRep_def]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
    Finset.mem_coe, Finset.mem_Iic]
  constructor
  · rintro ⟨hab, ⟨_, ha⟩, ⟨_, hb⟩⟩; exact ⟨hab, ha, hb⟩
  · rintro ⟨hab, ha, hb⟩; exact ⟨hab, ⟨by omega, ha⟩, ⟨by omega, hb⟩⟩

private lemma sumRep_parity_double (A : Set ℕ) {a : ℕ} (ha : a ∈ A) :
    Odd (sumRep A (2 * a)) := by
  rw [sumRep_def]
  let S := (Finset.HasAntidiagonal.antidiagonal (2 * a)).filter fun p => p.1 ∈ A ∧ p.2 ∈ A
  have hdiag : (a, a) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), ha, ha⟩
  let S' := S.erase (a, a)
  have hcard : S.card = S'.card + 1 := (Finset.card_erase_add_one hdiag).symm
  have heven : Even S'.card := by
    let T := S'.filter fun p => p.1 < p.2
    let U := S'.filter fun p => p.2 < p.1
    have hdisj : Disjoint T U := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have hunion : T ∪ U = S' := by
      ext p
      simp only [T, U, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hp
        have hne : p ≠ (a, a) := (Finset.mem_erase.mp hp).1
        have hsum : p.1 + p.2 = 2 * a :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp
            (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1
        have hpne : p.1 ≠ p.2 := fun heq => hne (Prod.ext (by omega) (by omega))
        rcases lt_or_gt_of_ne hpne with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
    have hcard_eq : T.card = U.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_erase.mp h1.1
        have h3 := Finset.mem_filter.mp h2.2
        have hsum : p.1 + p.2 = 2 * a := Finset.HasAntidiagonal.mem_antidiagonal.mp h3.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,
          Finset.mem_filter.mpr
            ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), h3.2.2, h3.2.1⟩⟩, h1.2⟩
        intro hEq
        have := Prod.mk.inj hEq
        omega
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_erase.mp h1.1
        have h3 := Finset.mem_filter.mp h2.2
        have hsum : p.1 + p.2 = 2 * a := Finset.HasAntidiagonal.mem_antidiagonal.mp h3.1
        refine ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_,
          Finset.mem_filter.mpr
            ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega), h3.2.2, h3.2.1⟩⟩, h1.2⟩, rfl⟩
        intro hEq
        have := Prod.mk.inj hEq
        omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hcard_eq]
    exact ⟨T.card, rfl⟩
  rw [hcard]
  exact Even.add_one heven

-- ============================================================================
-- Section 2: Finite counting, Cauchy-Schwarz, and additive-energy bounds
-- ============================================================================

private lemma sum_sumRep_finset (S : Finset ℕ) (N : ℕ) (hSN : S ⊆ Finset.Iic N) :
    ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n = S.card ^ 2 := by
  have hfib : ∀ n : ℕ, sumRep (S : Set ℕ) n =
      ((S ×ˢ S).filter (fun p => p.1 + p.2 = n)).card := by
    intro n
    rw [sumRep_def]
    congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_product, Finset.mem_coe]
    tauto
  simp_rw [hfib]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := S ×ˢ S) (t := Finset.range (2 * N + 1)) (f := fun p : ℕ × ℕ => p.1 + p.2) (by
      intro ⟨a, b⟩ hab
      have ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hab)
      have haN : a ≤ N := Finset.mem_Iic.mp (hSN ha)
      have hbN : b ≤ N := Finset.mem_Iic.mp (hSN hb)
      simp only [Finset.mem_coe, Finset.mem_range]
      omega)
  rw [← hpart, Finset.card_product, sq]

private lemma counting_and_energy_bounds {B : Set ℕ} {C : ℕ}
    (hcov : ∀ n : ℕ, 1 ≤ sumRep B n) (hcap : ∀ n : ℕ, sumRep B n ≤ C) (N : ℕ) :
    let S := (Finset.Iic N).filter (· ∈ B)
    N + 1 ≤ S.card ^ 2 ∧
    S.card ^ 2 ≤ C * (2 * N + 1) ∧
    S.card ^ 4 ≤ (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ∧
    ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ≤ C * S.card ^ 2 := by
  intro S
  have hSN : S ⊆ Finset.Iic N := Finset.filter_subset _ _
  have hSB : (S : Set ℕ) ⊆ B := fun x hx => (Finset.mem_filter.mp hx).2
  have hsum : ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n = S.card ^ 2 :=
    sum_sumRep_finset S N hSN
  have hlo : N + 1 ≤ S.card ^ 2 := by
    calc N + 1
        = ∑ _n ∈ Finset.range (N + 1), 1 := by simp
      _ ≤ ∑ n ∈ Finset.range (N + 1), sumRep (S : Set ℕ) n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          rw [sumRep_filter_eq hnN]
          exact hcov n
      _ ≤ ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = S.card ^ 2 := hsum
  have hhi : S.card ^ 2 ≤ C * (2 * N + 1) := by
    calc S.card ^ 2
        = ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n := hsum.symm
      _ ≤ ∑ _n ∈ Finset.range (2 * N + 1), C :=
          Finset.sum_le_sum fun n _ => (sumRep_mono hSB n).trans (hcap n)
      _ = C * (2 * N + 1) := by simp [mul_comm]
  have hcs : S.card ^ 4 ≤ (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 := by
    have hsq : (∑ n ∈ Finset.range (2 * N + 1), (sumRep (S : Set ℕ) n : ℝ)) ^ 2 ≤
        (∑ _n ∈ Finset.range (2 * N + 1), (1 : ℝ) ^ 2) *
        (∑ n ∈ Finset.range (2 * N + 1), (sumRep (S : Set ℕ) n : ℝ) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (2 * N + 1))
        (fun _ => (1 : ℝ)) (fun n => (sumRep (S : Set ℕ) n : ℝ))
      simpa using h
    have hsqN : (∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n) ^ 2 ≤
        (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 := by
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsq
      exact_mod_cast hsq
    calc S.card ^ 4
        = (S.card ^ 2) ^ 2 := by ring
      _ = (∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n) ^ 2 := by rw [hsum]
      _ ≤ (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 := hsqN
  have henergy : ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ≤ C * S.card ^ 2 := by
    calc ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2
        = ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n * sumRep (S : Set ℕ) n := by
          refine Finset.sum_congr rfl fun n _ => sq _
      _ ≤ ∑ n ∈ Finset.range (2 * N + 1), C * sumRep (S : Set ℕ) n :=
          Finset.sum_le_sum fun n _ =>
            Nat.mul_le_mul_right _ ((sumRep_mono hSB n).trans (hcap n))
      _ = C * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n := by
          rw [← Finset.mul_sum]
      _ = C * S.card ^ 2 := by rw [hsum]
  exact ⟨hlo, hhi, hcs, henergy⟩

-- ============================================================================
-- Section 3: Exact Abel generating-function Cauchy product & sandwich
-- ============================================================================

private lemma generating_function_cauchy_and_sandwich {B : Set ℕ} {C : ℕ}
    (hcov : ∀ n : ℕ, 1 ≤ sumRep B n) (hcap : ∀ n : ℕ, sumRep B n ≤ C)
    {r : ℝ} (h0r : 0 < r) (hr1 : r < 1) :
    let f : ℝ := ∑' a : ℕ, if a ∈ B then r ^ a else 0
    f ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * r ^ n ∧
    1 ≤ (1 - r) * f ^ 2 ∧
    (1 - r) * f ^ 2 ≤ (C : ℝ) ∧
    (1 - r) * f ^ 2 ≤ (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ∧
    (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ≤ (C : ℝ) * ((1 - r) * f ^ 2) := by
  intro f
  let g : ℕ → ℝ := fun a => if a ∈ B then r ^ a else 0
  have hg_nonneg : ∀ a, 0 ≤ g a := fun a => by
    dsimp [g]; split_ifs <;> positivity
  have hg_le : ∀ a, g a ≤ r ^ a := fun a => by
    dsimp [g]; split_ifs <;> [exact le_rfl; exact (pow_pos h0r a).le]
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one h0r.le hr1
  have hgeom_val : (∑' n : ℕ, r ^ n) = (1 - r)⁻¹ := tsum_geometric_of_lt_one h0r.le hr1
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hgeom
  have hg_norm : Summable (fun a : ℕ => ‖g a‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _)] using hg_sum
  have hanti : ∀ n : ℕ,
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g p.1 * g p.2) = (sumRep B n : ℝ) * r ^ n := by
    intro n
    have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        g p.1 * g p.2 = if p.1 ∈ B ∧ p.2 ∈ B then r ^ n else 0 := by
      intro p hp
      have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      dsimp [g]
      by_cases h1 : p.1 ∈ B <;> by_cases h2 : p.2 ∈ B <;> simp [h1, h2, ← pow_add, hsum]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [sumRep_def]
  have hcauchy : f ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * r ^ n := by
    change (∑' a : ℕ, g a) ^ 2 = _
    rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hg_norm hg_norm]
    exact tsum_congr hanti
  have h1mr_pos : 0 < 1 - r := by linarith
  have hr1_sum : Summable (fun n : ℕ => (sumRep B n : ℝ) * r ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => by positivity)
      (fun n => by
        have hle : (sumRep B n : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (hcap n)
        exact mul_le_mul_of_nonneg_right hle (pow_pos h0r n).le)
      (hgeom.mul_left (C : ℝ))
  have hr2_sum : Summable (fun n : ℕ => (sumRep B n : ℝ) ^ 2 * r ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => by positivity)
      (fun n => by
        have hle : (sumRep B n : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (hcap n)
        have hsq : (sumRep B n : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
        exact mul_le_mul_of_nonneg_right hsq (pow_pos h0r n).le)
      (hgeom.mul_left ((C : ℝ) ^ 2))
  have hlo : 1 ≤ (1 - r) * f ^ 2 := by
    rw [hcauchy]
    have htsum_ge : (∑' n : ℕ, r ^ n) ≤ ∑' n : ℕ, (sumRep B n : ℝ) * r ^ n :=
      Summable.tsum_le_tsum (fun n => by
        have h1 : (1 : ℝ) ≤ (sumRep B n : ℝ) := by exact_mod_cast hcov n
        have hp : 0 ≤ r ^ n := (pow_pos h0r n).le
        nlinarith) hgeom hr1_sum
    have hmul := mul_le_mul_of_nonneg_left htsum_ge h1mr_pos.le
    rw [hgeom_val, mul_inv_cancel₀ h1mr_pos.ne'] at hmul
    exact hmul
  have hhi : (1 - r) * f ^ 2 ≤ (C : ℝ) := by
    rw [hcauchy]
    have htsum_le : (∑' n : ℕ, (sumRep B n : ℝ) * r ^ n) ≤ ∑' n : ℕ, (C : ℝ) * r ^ n :=
      Summable.tsum_le_tsum (fun n =>
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcap n)) (pow_pos h0r n).le)
        hr1_sum (hgeom.mul_left (C : ℝ))
    rw [tsum_mul_left, hgeom_val] at htsum_le
    have hmul := mul_le_mul_of_nonneg_left htsum_le h1mr_pos.le
    have hsimp : (1 - r) * ((C : ℝ) * (1 - r)⁻¹) = (C : ℝ) := by
      field_simp [h1mr_pos.ne']
    linarith
  have hm2_lo : (1 - r) * f ^ 2 ≤ (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n := by
    rw [hcauchy]
    refine mul_le_mul_of_nonneg_left ?_ h1mr_pos.le
    refine Summable.tsum_le_tsum (fun n => ?_) hr1_sum hr2_sum
    have h1 : (1 : ℝ) ≤ (sumRep B n : ℝ) := by exact_mod_cast hcov n
    have hp : 0 ≤ r ^ n := (pow_pos h0r n).le
    have hsq : (sumRep B n : ℝ) ≤ (sumRep B n : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq hp
  have hm2_hi : (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ≤
      (C : ℝ) * ((1 - r) * f ^ 2) := by
    rw [hcauchy]
    have htsum_le : (∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n) ≤
        ∑' n : ℕ, (C : ℝ) * ((sumRep B n : ℝ) * r ^ n) :=
      Summable.tsum_le_tsum (fun n => by
        have hle : (sumRep B n : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (hcap n)
        have h0 : 0 ≤ (sumRep B n : ℝ) := Nat.cast_nonneg _
        have hp : 0 ≤ r ^ n := (pow_pos h0r n).le
        have hsq : (sumRep B n : ℝ) ^ 2 ≤ (C : ℝ) * (sumRep B n : ℝ) := by nlinarith
        calc (sumRep B n : ℝ) ^ 2 * r ^ n
            ≤ ((C : ℝ) * (sumRep B n : ℝ)) * r ^ n := mul_le_mul_of_nonneg_right hsq hp
          _ = (C : ℝ) * ((sumRep B n : ℝ) * r ^ n) := mul_assoc _ _ _)
        hr2_sum (hr1_sum.mul_left (C : ℝ))
    rw [tsum_mul_left] at htsum_le
    have hmul := mul_le_mul_of_nonneg_left htsum_le h1mr_pos.le
    linarith
  exact ⟨hcauchy, hlo, hhi, hm2_lo, hm2_hi⟩

-- ============================================================================
-- Section 4: Zero-strengthening generating-function dichotomy (H1, H2)
-- ============================================================================

/-- Thin/critical Abel generating-function regime (`liminf_{r→1⁻} (1 - r) f_B(r)² ≤ 2`):
no exact bounded additive basis `B` with the proved counting, parity, energy, and generating-function
sandwich laws stays below `2` along a sequence `r → 1⁻`. -/
def H1 : Prop :=
  ∀ (B : Set ℕ) (C : ℕ), (0 : ℕ) ∈ B →
    (∀ n : ℕ, 1 ≤ sumRep B n ∧ sumRep B n ≤ C) →
    (∀ a ∈ B, Odd (sumRep B (2 * a))) →
    (∀ N : ℕ, let S := (Finset.Iic N).filter (· ∈ B)
      N + 1 ≤ S.card ^ 2 ∧
      S.card ^ 2 ≤ C * (2 * N + 1) ∧
      S.card ^ 4 ≤ (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ∧
      ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ≤ C * S.card ^ 2) →
    (∀ r : ℝ, 0 < r → r < 1 →
      let f : ℝ := ∑' a : ℕ, if a ∈ B then r ^ a else 0
      f ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * r ^ n ∧
      1 ≤ (1 - r) * f ^ 2 ∧
      (1 - r) * f ^ 2 ≤ (C : ℝ) ∧
      (1 - r) * f ^ 2 ≤ (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ∧
      (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ≤ (C : ℝ) * ((1 - r) * f ^ 2)) →
    (∀ r₀ : ℝ, r₀ < 1 →
      ∃ r : ℝ, max 0 r₀ < r ∧ r < 1 ∧
        (1 - r) * (∑' a : ℕ, if a ∈ B then r ^ a else 0) ^ 2 ≤ 2) →
    False

/-- Super-critical Abel generating-function regime (`liminf_{r→1⁻} (1 - r) f_B(r)² ≥ 2`):
no exact bounded additive basis `B` with the proved counting, parity, energy, and generating-function
sandwich laws stays strictly above `2` for all `r` sufficiently close to `1⁻`. -/
def H2 : Prop :=
  ∀ (B : Set ℕ) (C : ℕ), (0 : ℕ) ∈ B →
    (∀ n : ℕ, 1 ≤ sumRep B n ∧ sumRep B n ≤ C) →
    (∀ a ∈ B, Odd (sumRep B (2 * a))) →
    (∀ N : ℕ, let S := (Finset.Iic N).filter (· ∈ B)
      N + 1 ≤ S.card ^ 2 ∧
      S.card ^ 2 ≤ C * (2 * N + 1) ∧
      S.card ^ 4 ≤ (2 * N + 1) * ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ∧
      ∑ n ∈ Finset.range (2 * N + 1), sumRep (S : Set ℕ) n ^ 2 ≤ C * S.card ^ 2) →
    (∀ r : ℝ, 0 < r → r < 1 →
      let f : ℝ := ∑' a : ℕ, if a ∈ B then r ^ a else 0
      f ^ 2 = ∑' n : ℕ, (sumRep B n : ℝ) * r ^ n ∧
      1 ≤ (1 - r) * f ^ 2 ∧
      (1 - r) * f ^ 2 ≤ (C : ℝ) ∧
      (1 - r) * f ^ 2 ≤ (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ∧
      (1 - r) * ∑' n : ℕ, (sumRep B n : ℝ) ^ 2 * r ^ n ≤ (C : ℝ) * ((1 - r) * f ^ 2)) →
    (∃ r₀ : ℝ, r₀ < 1 ∧
      ∀ r : ℝ, max 0 r₀ < r → r < 1 →
        2 < (1 - r) * (∑' a : ℕ, if a ∈ B then r ^ a else 0) ^ 2) →
    False

-- ============================================================================
-- Section 5: Main assembly
-- ============================================================================

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R3.H2 := by
  intro h1 h2 A hA
  by_contra hbdd
  push Not at hbdd
  obtain ⟨M, N₀, hN₀⟩ := hbdd
  let M₁ : ℕ := max M ((Finset.range N₀).sup (sumRep A))
  have hcapA : ∀ n : ℕ, sumRep A n ≤ M₁ := by
    intro n
    by_cases hn : n < N₀
    · exact (Finset.le_sup (f := sumRep A) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
    · exact (hN₀ n (Nat.le_of_not_lt hn)).le.trans (le_max_left _ _)
  let F : Finset ℕ := insert 0 hA.toFinset
  let B : Set ℕ := (F : Set ℕ) ∪ A
  let C : ℕ := M₁ + 2 * F.card
  have h0B : (0 : ℕ) ∈ B := Or.inl (by simp [F])
  have hcovB : ∀ n : ℕ, 1 ≤ sumRep B n := by
    intro n
    rw [sumRep_pos_iff]
    by_cases hn : n ∈ A + A
    · obtain ⟨a, ha, b, hb, hab⟩ := hn
      exact ⟨a, Or.inr ha, b, Or.inr hb, hab⟩
    · have hnF : n ∈ F := Finset.mem_insert_of_mem (hA.mem_toFinset.mpr hn)
      exact ⟨0, h0B, n, Or.inl hnF, Nat.zero_add n⟩
  have hcapB : ∀ n : ℕ, sumRep B n ≤ C := fun n =>
    (sumRep_union_finset_le A F n).trans (Nat.add_le_add_right (hcapA n) _)
  have hparB : ∀ a ∈ B, Odd (sumRep B (2 * a)) := fun _ ha => sumRep_parity_double B ha
  have hce := fun N => counting_and_energy_bounds hcovB hcapB N
  have hgf := fun r h0r hr1 => generating_function_cauchy_and_sandwich hcovB hcapB (r := r) h0r hr1
  by_cases hthin : ∀ r₀ : ℝ, r₀ < 1 →
      ∃ r : ℝ, max 0 r₀ < r ∧ r < 1 ∧
        (1 - r) * (∑' a : ℕ, @ite ℝ (a ∈ B) (Classical.propDecidable (a ∈ B)) (r ^ a) 0) ^ 2 ≤ 2
  · exact h1 B C h0B (fun n => ⟨hcovB n, hcapB n⟩) hparB hce hgf hthin
  · push Not at hthin
    exact h2 B C h0B (fun n => ⟨hcovB n, hcapB n⟩) hparB hce hgf hthin

end OMA.R_Erdos28_erdos_28_R3_H2_R2
