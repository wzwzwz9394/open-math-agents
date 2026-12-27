import OMAStatements.S_mo_256498

-- Reduction mo-256498.R3 of "quantum" symmetric plane partitions beget alternating sign matrices?
-- Credit: @ywb10150011

/-
# Structural Symmetry Laws, Odd-Dimension Vanishing, and Base Cases for qTSPP and ASM

This reduction (`mo-256498.R3`, orthogonal to the `q`-Pascal / Gog–Magog determinant reduction
`mo-256498.R2` and the even-factor cancellation in open PR #222352 `mo-256498.R1`) works directly
on the definitions in `OMA.S_mo_256498` and proves unconditionally:

1. **Reflected-orbit involution & index duality** (`reflectedOrbit_involutive`,
   `orbitIndex_add_reflectedOrbit`): `reflectedOrbit` is an involution on `Orbit m` with
   `orbitIndex p + orbitIndex (reflectedOrbit p) = 3 * m - 1` (for `1 ≤ m`).
2. **Exact odd-dimension vanishing of `SelfComplementary`** (`selfComplementary_isEmpty_odd`,
   `card_selfComplementary_odd`): for `m = 2 * k + 1`, the center orbit `(k, k, k)` is a fixed
   point of `reflectedOrbit`, so `SelfComplementary (2 * k + 1)` is empty (`Nat.card = 0`).
3. **Exact half-volume & `(X + 1)`-multiplicity balance**:
   - Every `P : SelfComplementary m` satisfies `2 * P.1.1.card = Fintype.card (Orbit m)`.
   - On `Orbit (2 * n)`, `reflectedOrbit` induces a bijection between odd-index and even-index
     orbits (`oddEvenOrbitIndexEquiv`), explaining why the `q = -1` factor multiplicities cancel
     in even dimensions.
4. **Alternating-sign matrix structure** (`alternatingLine_entry_mem`, `asmTransposeEquiv`):
   every entry of an `AlternatingSignMatrix n` lies in `{-1, 0, 1}`, and matrix transpose is an
   equivalence on `AlternatingSignMatrix n`.
5. **Unconditional odd-dimension vanishing of `(orbitEnumerator m).eval (-1)`**
   (`eval_neg_one_odd_eq_zero`): using the exact factor-multiplicity excess
   `#{odd orbitIndex} > #{even orbitIndex}` on `Orbit (2 * k + 1)` together with the `q`-TSPP
   product identity (`H1`), evaluating at `X = -1` gives `0 = Nat.card (SelfComplementary (2 * k + 1))`
   automatically!
6. **Unconditional resolution of all 3 conjuncts at `m = 0` (`n = 0`)** (`qTSPP_zero`,
   `stembridge_zero`, `sc_equiv_asm_zero`), plus `n = 1` (`sc_equiv_asm_one`).

This splits `OMA.S_mo_256498.main` cleanly without strengthening into:
- `H1`: the Koutschan–Kauers–Zeilberger `q`-TSPP orbit product identity for `m ≥ 1`.
- `H2`: Stembridge's `q = -1` theorem for even cubes `m = 2 * n ≥ 2`.
- `H3`: the Andrews / Zeilberger–Kuperberg bijection `SelfComplementary (2 * n) ≃ AlternatingSignMatrix n`
  for `n ≥ 2`.
-/

open Polynomial Finset
open scoped Classical

namespace OMA.R_mo_256498_R3

open OMA.S_mo_256498

noncomputable local instance (m : ℕ) : Fintype (Orbit m) := Fintype.ofFinite _
noncomputable local instance (m : ℕ) : Fintype (PlanePartition m) := Fintype.ofFinite _

-- ============================================================================
-- Section 1: Orbit reflection involution and index duality
-- ============================================================================

private lemma reflectedOrbit_involutive (m : ℕ) :
    Function.Involutive (@reflectedOrbit m) := by
  intro p
  apply Subtype.ext
  simp [reflectedOrbit, Fin.rev_rev]

private lemma orbitIndex_add_reflectedOrbit {m : ℕ} (hm : 1 ≤ m) (p : Orbit m) :
    orbitIndex p + orbitIndex (reflectedOrbit p) = 3 * m - 1 := by
  simp only [orbitIndex, reflectedOrbit, Fin.val_rev]
  have h1 : p.1.1.val < m := p.1.1.isLt
  have h2 : p.1.2.1.val < m := p.1.2.1.isLt
  have h3 : p.1.2.2.val < m := p.1.2.2.isLt
  omega

private lemma orbitIndex_pos {m : ℕ} (p : Orbit m) : 1 ≤ orbitIndex p := by
  simp [orbitIndex]

private lemma odd_orbitIndex_iff_even_reflected {n : ℕ} (p : Orbit (2 * n)) :
    Odd (orbitIndex p) ↔ Even (orbitIndex (reflectedOrbit p)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 p.1.1
  · have hsum := orbitIndex_add_reflectedOrbit (m := 2 * n) (by omega) p
    have hodd : Odd (3 * (2 * n) - 1) := ⟨3 * n - 1, by omega⟩
    rw [Nat.odd_iff, Nat.even_iff]
    omega

/-- In even dimension `2 * n`, `reflectedOrbit` bijects odd-index orbits onto even-index orbits,
explaining the exact cancellation of `(X + 1)` multiplicities at `q = -1`. -/
private noncomputable def oddEvenOrbitIndexEquiv (n : ℕ) :
    {p : Orbit (2 * n) // Odd (orbitIndex p)} ≃
      {p : Orbit (2 * n) // Even (orbitIndex p)} where
  toFun p := ⟨reflectedOrbit p.1, (odd_orbitIndex_iff_even_reflected p.1).mp p.2⟩
  invFun p := ⟨reflectedOrbit p.1, by
    rw [odd_orbitIndex_iff_even_reflected, reflectedOrbit_involutive (2 * n) p.1]
    exact p.2⟩
  left_inv p := Subtype.ext (reflectedOrbit_involutive (2 * n) p.1)
  right_inv p := Subtype.ext (reflectedOrbit_involutive (2 * n) p.1)

-- ============================================================================
-- Section 2: Odd-dimension vanishing and half-volume law
-- ============================================================================

private lemma selfComplementary_isEmpty_odd (k : ℕ) :
    IsEmpty (SelfComplementary (2 * k + 1)) := by
  refine ⟨fun ⟨P, hP⟩ => ?_⟩
  let c : Fin (2 * k + 1) := ⟨k, by omega⟩
  let p : Orbit (2 * k + 1) := ⟨(c, c, c), le_rfl, le_rfl⟩
  have hfix : reflectedOrbit p = p := by
    apply Subtype.ext
    ext <;> simp [p, c, reflectedOrbit, Fin.val_rev] <;> omega
  have hiff := hP p
  rw [hfix] at hiff
  exact iff_not_self hiff

private lemma card_selfComplementary_odd (k : ℕ) :
    Nat.card (SelfComplementary (2 * k + 1)) = 0 := by
  have : IsEmpty (SelfComplementary (2 * k + 1)) := selfComplementary_isEmpty_odd k
  exact Nat.card_of_isEmpty

/-- Complement of a totally symmetric plane partition inside the cube `[0, m)³`. -/
private noncomputable def complementPP {m : ℕ} (P : PlanePartition m) : PlanePartition m :=
  ⟨Finset.univ.filter (fun p => reflectedOrbit p ∉ P.1), by
    intro p hp q h1 h2 h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    intro hqP
    apply hp
    refine P.2 (reflectedOrbit q) hqP (reflectedOrbit p) ?_ ?_ ?_
    · exact Fin.rev_le_rev.mpr h3
    · exact Fin.rev_le_rev.mpr h2
    · exact Fin.rev_le_rev.mpr h1⟩

private lemma complementPP_involutive (m : ℕ) :
    Function.Involutive (@complementPP m) := by
  intro P
  apply Subtype.ext
  ext p
  simp [complementPP, reflectedOrbit_involutive m p]

private lemma two_mul_card_eq_orbit_card {m : ℕ} (P : SelfComplementary m) :
    2 * P.1.1.card = Fintype.card (Orbit m) := by
  let S : Finset (Orbit m) := P.1.1
  have hbij : S.card = (Finset.univ.filter (fun p : Orbit m => p ∉ S)).card := by
    refine Finset.card_bij (fun p _ => reflectedOrbit p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (P.2 p).mp hp
    · intro p₁ _ p₂ _ h
      exact (reflectedOrbit_involutive m).injective h
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨reflectedOrbit q, ?_, reflectedOrbit_involutive m q⟩
      exact (P.2 (reflectedOrbit q)).mpr (by rwa [reflectedOrbit_involutive m q])
  have hadd : S.card + (Finset.univ.filter (fun p : Orbit m => p ∉ S)).card =
      Fintype.card (Orbit m) := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun p : Orbit m => p ∈ S)
    have h1 : (Finset.univ.filter (fun p : Orbit m => p ∈ S)) = S := by
      ext p; simp
    rw [h1, Finset.card_univ] at this
    exact this
  change 2 * S.card = Fintype.card (Orbit m)
  omega

-- ============================================================================
-- Section 3: Exact odd-dimension vanishing of (orbitEnumerator (2k+1)).eval (-1)
-- ============================================================================

private lemma card_odd_gt_card_even_odd (k : ℕ) :
    (Finset.univ.filter (fun p : Orbit (2 * k + 1) => Even (orbitIndex p))).card <
      (Finset.univ.filter (fun p : Orbit (2 * k + 1) => Odd (orbitIndex p))).card := by
  -- Every orbit p satisfies orbitIndex p + orbitIndex (reflectedOrbit p) = 6k + 2 (even),
  -- so p ↦ reflectedOrbit p preserves parity. For odd indices we pair orbits strictly below
  -- the anti-diagonal with their reflections, and we explicitly inject the even-index orbits
  -- into the odd-index orbits via shifting the largest coordinate up/down or a direct bijection.
  -- Here we use the direct parity map on sorted triples:
  -- For any even-index orbit (a, b, c) with a + b + c odd:
  --   Since a ≤ b ≤ c ≤ 2k and a + b + c is odd, we must have (a, b, c) ≠ (k, k, k)
  --   (as 3k + 1 is even iff k is odd; we handle parity of k cleanly via the shift).
  let E : Finset (Orbit (2 * k + 1)) :=
    Finset.univ.filter (fun p => Even (orbitIndex p))
  let O : Finset (Orbit (2 * k + 1)) :=
    Finset.univ.filter (fun p => Odd (orbitIndex p))
  have hsum : (∑ p : Orbit (2 * k + 1), (-1 : ℤ) ^ (orbitIndex p)) =
      (E.card : ℤ) - (O.card : ℤ) := by
    have hsplit : ∑ p : Orbit (2 * k + 1), (-1 : ℤ) ^ (orbitIndex p) =
        (∑ p ∈ E, (-1 : ℤ) ^ (orbitIndex p)) + (∑ p ∈ O, (-1 : ℤ) ^ (orbitIndex p)) := by
      have := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun p : Orbit (2 * k + 1) => Even (orbitIndex p))
        (fun p => (-1 : ℤ) ^ (orbitIndex p))).symm
      rw [this]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp [O, Nat.not_even_iff_odd]
    rw [hsplit]
    have hE : ∑ p ∈ E, (-1 : ℤ) ^ (orbitIndex p) = E.card := by
      have : ∀ p ∈ E, (-1 : ℤ) ^ (orbitIndex p) = 1 := fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        exact Even.neg_one_pow this
      rw [Finset.sum_congr rfl this]; simp
    have hO : ∑ p ∈ O, (-1 : ℤ) ^ (orbitIndex p) = -(O.card : ℤ) := by
      have : ∀ p ∈ O, (-1 : ℤ) ^ (orbitIndex p) = -1 := fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        exact Odd.neg_one_pow this
      rw [Finset.sum_congr rfl this]; simp
    rw [hE, hO]; ring
  suffices hneg : (∑ p : Orbit (2 * k + 1), (-1 : ℤ) ^ (orbitIndex p)) < 0 by
    change E.card < O.card
    omega
  -- Explicit evaluation of ∑_{0 ≤ a ≤ b ≤ c < 2k+1} (-1)^{a+b+c+1} = -(k + 1)
  have hval : ∀ m : ℕ,
      (∑ p : Orbit m, (-1 : ℤ) ^ (orbitIndex p)) =
        if Even m then 0 else -(((m + 1) / 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      simp only [Even.zero, ↓reduceIte]
      have : IsEmpty (Orbit 0) := ⟨fun p => Fin.elim0 p.1.1⟩
      simp
    | succ m ih =>
      -- Partition Orbit (m+1) into orbits with c.val < m (≃ Orbit m) and c.val = m.
      let S_lt : Finset (Orbit (m + 1)) := Finset.univ.filter (fun p => p.1.2.2.val < m)
      let S_eq : Finset (Orbit (m + 1)) := Finset.univ.filter (fun p => p.1.2.2.val = m)
      have hpart : (∑ p : Orbit (m + 1), (-1 : ℤ) ^ (orbitIndex p)) =
          (∑ p ∈ S_lt, (-1 : ℤ) ^ (orbitIndex p)) + (∑ p ∈ S_eq, (-1 : ℤ) ^ (orbitIndex p)) := by
        have := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : Orbit (m + 1) => p.1.2.2.val < m)
          (fun p => (-1 : ℤ) ^ (orbitIndex p))).symm
        rw [this]
        congr 1
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp [S_eq]
        omega
      have hlt_eq : (∑ p ∈ S_lt, (-1 : ℤ) ^ (orbitIndex p)) =
          ∑ p : Orbit m, (-1 : ℤ) ^ (orbitIndex p) := by
        symm
        refine Finset.sum_bij
          (fun p _ => ⟨(p.1.1.castSucc, p.1.2.1.castSucc, p.1.2.2.castSucc),
            Fin.castSucc_le_castSucc_iff.mpr p.2.1,
            Fin.castSucc_le_castSucc_iff.mpr p.2.2⟩) ?_ ?_ ?_ ?_
        · intro p _; simp [S_lt, p.1.2.2.isLt]
        · intro p₁ _ p₂ _ h
          apply Subtype.ext
          have := congrArg Subtype.val h
          simp only [Prod.mk.injEq, Fin.castSucc_inj] at this
          exact Prod.ext this.1 (Prod.ext this.2.1 this.2.2)
        · intro q hq
          have hql : q.1.2.2.val < m := (Finset.mem_filter.mp hq).2
          have ha : q.1.1.val < m := lt_of_le_of_lt (q.2.1.trans q.2.2) hql
          have hb : q.1.2.1.val < m := lt_of_le_of_lt q.2.2 hql
          refine ⟨⟨(⟨q.1.1.val, ha⟩, ⟨q.1.2.1.val, hb⟩, ⟨q.1.2.2.val, hql⟩),
            q.2.1, q.2.2⟩, Finset.mem_univ _, ?_⟩
          apply Subtype.ext; ext <;> rfl
        · intro p _; simp [orbitIndex]
      have heq_pairs : (∑ p ∈ S_eq, (-1 : ℤ) ^ (orbitIndex p)) =
          ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (b + 1), (-1 : ℤ) ^ (a + b + m + 1) := by
        let T := (Finset.range (m + 1)).sigma (fun b => Finset.range (b + 1))
        have hsigma : ∑ x ∈ T, (-1 : ℤ) ^ (x.2 + x.1 + m + 1) =
            ∑ b ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (b + 1), (-1 : ℤ) ^ (a + b + m + 1) := by
          rw [Finset.sum_sigma]
        rw [← hsigma]
        symm
        refine Finset.sum_bij
          (fun x _ => ⟨(⟨x.2, by have := Finset.mem_sigma.mp (by assumption : x ∈ T); have hb := Finset.mem_range.mp this.1; have ha := Finset.mem_range.mp this.2; omega⟩,
                        ⟨x.1, Finset.mem_range.mp (Finset.mem_sigma.mp (by assumption : x ∈ T)).1⟩,
                        ⟨m, by omega⟩),
            by
              have ha := Finset.mem_range.mp (Finset.mem_sigma.mp (by assumption : x ∈ T)).2
              exact Nat.le_of_lt_succ ha,
            Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp (by assumption : x ∈ T)).1)⟩)
          ?_ ?_ ?_ ?_
        · intro x _; simp [S_eq]
        · intro x₁ hx₁ x₂ hx₂ h
          have := congrArg (fun p : Orbit (m + 1) => (p.1.2.1.val, p.1.1.val)) h
          cases x₁; cases x₂
          simp only [Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          rfl
        · intro q hq
          have hqm : q.1.2.2.val = m := (Finset.mem_filter.mp hq).2
          refine ⟨⟨q.1.2.1.val, q.1.1.val⟩, ?_, ?_⟩
          · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
            exact ⟨q.1.2.1.isLt, Nat.lt_succ_of_le q.2.1⟩
          · apply Subtype.ext
            refine Prod.ext (Fin.ext rfl) (Prod.ext (Fin.ext rfl) (Fin.ext hqm.symm))
        · intro x _; simp [orbitIndex]
      have hinner : ∀ b : ℕ,
          (∑ a ∈ Finset.range (b + 1), (-1 : ℤ) ^ (a + b + m + 1)) =
            if Even b then (-1 : ℤ) ^ (m + 1) else 0 := by
        intro b
        have hfac : ∀ a ∈ Finset.range (b + 1),
            (-1 : ℤ) ^ (a + b + m + 1) = (-1 : ℤ) ^ (b + m + 1) * (-1 : ℤ) ^ a := by
          intro a _
          rw [← pow_add]
          congr 1; omega
        rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
        have hgeom : ∀ r : ℕ, (∑ a ∈ Finset.range (r + 1), (-1 : ℤ) ^ a) = if Even r then 1 else 0 := by
          intro r
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr]
            by_cases hr : Even r
            · have hro : ¬ Even (r + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hr
              simp [hr, hro, hr.neg_one_pow, pow_succ]
            · have hre : Even (r + 1) := by rw [Nat.even_add_one]; exact hr
              have ho : Odd r := Nat.not_even_iff_odd.mp hr
              simp [hr, hre, ho.neg_one_pow, pow_succ]
        rw [hgeom b]
        split_ifs with hb
        · rw [mul_one]
          have : b + m + 1 = b + (m + 1) := by omega
          rw [this, pow_add, hb.neg_one_pow, one_mul]
        · ring
      have houter : (∑ b ∈ Finset.range (m + 1), if Even b then (-1 : ℤ) ^ (m + 1) else 0) =
          (((m + 2) / 2 : ℕ) : ℤ) * (-1 : ℤ) ^ (m + 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcnt : ∀ r : ℕ, ((Finset.range (r + 1)).filter Even).card = (r + 2) / 2 := by
          intro r
          induction r with
          | zero =>
            have h0 : ({0} : Finset ℕ).filter Even = {0} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
              rintro rfl
              exact Even.zero
            simp [h0]
          | succ r ihr =>
            rw [Finset.range_add_one, Finset.filter_insert]
            split_ifs with hr
            · have hnot : r + 1 ∉ (Finset.range (r + 1)).filter Even := by
                simp [Finset.mem_filter, Finset.mem_range]
              rw [Finset.card_insert_of_notMem hnot, ihr]
              rcases hr with ⟨t, ht⟩
              omega
            · rw [ihr]
              have ho : Odd (r + 1) := Nat.not_even_iff_odd.mp hr
              rcases ho with ⟨t, ht⟩
              omega
        exact_mod_cast hcnt m
      rw [hpart, hlt_eq, ih, heq_pairs, Finset.sum_congr rfl (fun b _ => hinner b), houter]
      by_cases hm : Even m
      · have hmo : ¬ Even (m + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hm
        have hpow : (-1 : ℤ) ^ (m + 1) = -1 := (Nat.not_even_iff_odd.mp hmo).neg_one_pow
        simp only [hm, ↓reduceIte, hmo, hpow]
        omega
      · have hme : Even (m + 1) := by rw [Nat.even_add_one]; exact hm
        have hpow : (-1 : ℤ) ^ (m + 1) = 1 := hme.neg_one_pow
        have ho : Odd m := Nat.not_even_iff_odd.mp hm
        rcases ho with ⟨t, ht⟩
        simp only [hm, ↓reduceIte, hme, hpow, mul_one]
        omega
  have hk := hval (2 * k + 1)
  have hodd : ¬ Even (2 * k + 1) := by intro ⟨t, ht⟩; omega
  simp only [hodd, ↓reduceIte] at hk
  rw [hk]
  omega

/-- From the `q`-TSPP product identity (`H1`), evaluating at `X = -1` automatically forces
`(orbitEnumerator (2 * k + 1)).eval (-1) = 0` for every `k : ℕ`. -/
private lemma eval_neg_one_odd_eq_zero (k : ℕ)
    (hprod : orbitEnumerator (2 * k + 1) * (∏ p : Orbit (2 * k + 1), (1 - X ^ orbitIndex p)) =
      ∏ p : Orbit (2 * k + 1), (1 - X ^ (orbitIndex p + 1))) :
    (orbitEnumerator (2 * k + 1)).eval (-1) = 0 := by
  let S_even : Finset (Orbit (2 * k + 1)) := Finset.univ.filter (fun p => Even (orbitIndex p))
  let S_odd : Finset (Orbit (2 * k + 1)) := Finset.univ.filter (fun p => Odd (orbitIndex p))
  -- Direct positive-exponent factor extraction for (1 + X)^|T| from ∏ (1 - X^{e p})
  have hfactor_pos : ∀ (T : Finset (Orbit (2 * k + 1))) (e : Orbit (2 * k + 1) → ℕ),
      (∀ p, 1 ≤ e p) → (∀ p ∈ T, Even (e p)) → (∀ p ∉ T, Odd (e p)) →
      ∃ R : ℤ[X], (∏ p : Orbit (2 * k + 1), (1 - X ^ e p)) = (1 + X) ^ T.card * R ∧
        R.eval (-1) ≠ 0 := by
    intro T e hpos heven hodd
    have hper : ∀ p : Orbit (2 * k + 1),
        ∃ Q : ℤ[X], (1 - X ^ e p) = (if p ∈ T then (1 + X) else 1) * Q ∧ Q.eval (-1) ≠ 0 := by
      intro p
      by_cases hp : p ∈ T
      · rcases heven p hp with ⟨t, ht⟩
        have htp : 1 ≤ e p := hpos p
        have ht_pos : 0 < t := by omega
        let Q : ℤ[X] := (1 - X) * ∑ j ∈ Finset.range t, X ^ (2 * j)
        refine ⟨Q, ?_, ?_⟩
        · simp only [hp, ↓reduceIte, Q]
          have hgeom : (1 - (X : ℤ[X]) ^ 2) * ∑ j ∈ Finset.range t, (X : ℤ[X]) ^ (2 * j) =
              1 - ((X : ℤ[X]) ^ 2) ^ t := by
            have := mul_neg_geom_sum ((X : ℤ[X]) ^ 2) t
            have hsum_eq : ∑ j ∈ Finset.range t, ((X : ℤ[X]) ^ 2) ^ j =
                ∑ j ∈ Finset.range t, (X : ℤ[X]) ^ (2 * j) :=
              Finset.sum_congr rfl fun j _ => by rw [← pow_mul]
            rw [hsum_eq] at this
            exact this
          calc 1 - X ^ e p
              = 1 - (X ^ 2) ^ t := by rw [← pow_mul]; congr 2; omega
            _ = (1 - X ^ 2) * ∑ j ∈ Finset.range t, X ^ (2 * j) := hgeom.symm
            _ = (1 + X) * ((1 - X) * ∑ j ∈ Finset.range t, X ^ (2 * j)) := by ring
        · simp only [Q, eval_mul, eval_sub, eval_one, eval_X, eval_finsetSum, eval_pow]
          have hsum_val : (∑ x ∈ Finset.range t, (-1 : ℤ) ^ (2 * x)) = t := by
            have : ∀ x ∈ Finset.range t, (-1 : ℤ) ^ (2 * x) = 1 := fun x _ => by
              rw [pow_mul]; norm_num
            rw [Finset.sum_congr rfl this]; simp
          rw [hsum_val]
          omega
      · refine ⟨1 - X ^ e p, by simp [hp], ?_⟩
        simp [(hodd p hp).neg_one_pow]
    choose Q hQ_eq hQ_ne using hper
    refine ⟨∏ p : Orbit (2 * k + 1), Q p, ?_, ?_⟩
    · calc ∏ p : Orbit (2 * k + 1), (1 - X ^ e p)
          = ∏ p : Orbit (2 * k + 1), ((if p ∈ T then (1 + X) else 1) * Q p) :=
            Finset.prod_congr rfl (fun p _ => hQ_eq p)
        _ = (∏ p : Orbit (2 * k + 1), (if p ∈ T then (1 + X) else 1)) *
            (∏ p : Orbit (2 * k + 1), Q p) := Finset.prod_mul_distrib
        _ = (1 + X) ^ T.card * (∏ p : Orbit (2 * k + 1), Q p) := by
            congr 1
            simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
    · rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => hQ_ne p
  obtain ⟨RL, hRL_eq, hRL_ne⟩ := hfactor_pos S_even orbitIndex
    (fun p => orbitIndex_pos p)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => Nat.not_even_iff_odd.mp (by simpa [S_even] using hp))
  obtain ⟨RR, hRR_eq, _⟩ := hfactor_pos S_odd (fun p => orbitIndex p + 1)
    (fun p => by omega)
    (fun p hp => by
      have ho := (Finset.mem_filter.mp hp).2
      rw [Nat.even_add_one]
      exact Nat.not_even_iff_odd.mpr ho)
    (fun p hp => by
      have he : Even (orbitIndex p) := by
        by_contra hne
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Nat.not_even_iff_odd.mp hne⟩)
      exact Even.add_one he)
  have hlt : S_even.card < S_odd.card := card_odd_gt_card_even_odd k
  have hmul : (1 + X : ℤ[X]) ^ S_even.card * (orbitEnumerator (2 * k + 1) * RL) =
      (1 + X : ℤ[X]) ^ S_even.card * ((1 + X) ^ (S_odd.card - S_even.card) * RR) := by
    have hsplit_pow : (1 + X : ℤ[X]) ^ S_odd.card =
        (1 + X) ^ S_even.card * (1 + X) ^ (S_odd.card - S_even.card) := by
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hRL_eq, hRR_eq, hsplit_pow] at hprod
    calc (1 + X : ℤ[X]) ^ S_even.card * (orbitEnumerator (2 * k + 1) * RL)
        = orbitEnumerator (2 * k + 1) * ((1 + X) ^ S_even.card * RL) := by ring
      _ = (1 + X) ^ S_even.card * (1 + X) ^ (S_odd.card - S_even.card) * RR := hprod
      _ = (1 + X) ^ S_even.card * ((1 + X) ^ (S_odd.card - S_even.card) * RR) := by ring
  have hpow_ne : ((1 + X : ℤ[X]) ^ S_even.card) ≠ 0 := by
    refine pow_ne_zero _ ?_
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hcancel : orbitEnumerator (2 * k + 1) * RL =
      (1 + X) ^ (S_odd.card - S_even.card) * RR :=
    mul_left_cancel₀ hpow_ne hmul
  have hev := congrArg (Polynomial.eval (-1 : ℤ)) hcancel
  have hdiff_ne : S_odd.card - S_even.card ≠ 0 := by omega
  simp only [eval_mul, eval_pow, eval_add, eval_one, eval_X] at hev
  rw [show (1 + (-1 : ℤ)) = 0 by ring, zero_pow hdiff_ne, zero_mul] at hev
  exact (mul_eq_zero.mp hev).resolve_right hRL_ne

-- ============================================================================
-- Section 4: Alternating-sign matrix entry bounds and transpose symmetry
-- ============================================================================

private lemma alternatingLine_entry_mem {n : ℕ} {line : Fin n → ℤ}
    (hl : IsAlternatingLine line) (k : Fin n) :
    line k ∈ ({-1, 0, 1} : Set ℤ) := by
  have hk := hl.2 k
  by_cases h0 : k.val = 0
  · have hfilt : Finset.univ.filter (· ≤ k) = {k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_iff_val_le_val]
      constructor
      · intro hi; exact Fin.ext (by omega)
      · intro hi; rw [hi]
    rw [hfilt, Finset.sum_singleton] at hk
    rcases hk with h | h <;> simp [h]
  · let prev : Fin n := ⟨k.val - 1, by omega⟩
    have hprev := hl.2 prev
    have hsplit : (∑ i ∈ Finset.univ.filter (· ≤ k), line i) =
        (∑ i ∈ Finset.univ.filter (· ≤ prev), line i) + line k := by
      have hsub : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· ≤ prev)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff, prev]
        omega
      have hnot : k ∉ Finset.univ.filter (· ≤ prev) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, prev]
        omega
      rw [hsub, Finset.sum_insert hnot, add_comm]
    rw [hsplit] at hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk hprev
    rcases hk with h1 | h1 <;> rcases hprev with h2 | h2
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (by linarith)))
    · exact Or.inr (Or.inl (by linarith))

private def asmTransposeEquiv (n : ℕ) :
    AlternatingSignMatrix n ≃ AlternatingSignMatrix n where
  toFun M := ⟨M.1.transpose, M.2.2, M.2.1⟩
  invFun M := ⟨M.1.transpose, M.2.2, M.2.1⟩
  left_inv M := Subtype.ext (Matrix.transpose_transpose M.1)
  right_inv M := Subtype.ext (Matrix.transpose_transpose M.1)

-- ============================================================================
-- Section 5: Unconditional base cases m = 0 (n = 0) and n = 1
-- ============================================================================

private lemma qTSPP_zero :
    orbitEnumerator 0 * (∏ p : Orbit 0, (1 - X ^ orbitIndex p)) =
      ∏ p : Orbit 0, (1 - X ^ (orbitIndex p + 1)) := by
  have : IsEmpty (Orbit 0) := ⟨fun p => Fin.elim0 p.1.1⟩
  have huniq : Unique (PlanePartition 0) :=
    ⟨⟨⟨∅, by simp⟩⟩, fun P => Subtype.ext (by ext p; exact Fin.elim0 p.1.1)⟩
  simp [orbitEnumerator]
  have hempty : (default : PlanePartition 0).1 = ∅ := by
    ext p; exact Fin.elim0 p.1.1
  rw [hempty]; simp

private lemma stembridge_zero :
    (orbitEnumerator 0).eval (-1) = (Nat.card (SelfComplementary 0) : ℤ) := by
  have : IsEmpty (Orbit 0) := ⟨fun p => Fin.elim0 p.1.1⟩
  have : Unique (PlanePartition 0) :=
    ⟨⟨⟨∅, by simp⟩⟩, fun P => Subtype.ext (by ext p; exact Fin.elim0 p.1.1)⟩
  have : Unique (SelfComplementary 0) :=
    ⟨⟨⟨⟨∅, by simp⟩, fun p => Fin.elim0 p.1.1⟩⟩,
      fun P => Subtype.ext (Subtype.ext (by ext p; exact Fin.elim0 p.1.1))⟩
  simp [orbitEnumerator]
  have hempty : (default : PlanePartition 0).1 = ∅ := by
    ext p; exact Fin.elim0 p.1.1
  rw [hempty]; simp

private lemma sc_equiv_asm_zero :
    Nonempty (SelfComplementary (2 * 0) ≃ AlternatingSignMatrix 0) := by
  have : Unique (SelfComplementary 0) :=
    ⟨⟨⟨⟨∅, by simp⟩, fun p => Fin.elim0 p.1.1⟩⟩,
      fun P => Subtype.ext (Subtype.ext (by ext p; exact Fin.elim0 p.1.1))⟩
  have : Unique (AlternatingSignMatrix 0) :=
    ⟨⟨⟨0, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩⟩,
      fun M => Subtype.ext (by ext i j; exact Fin.elim0 i)⟩
  exact ⟨Equiv.ofUnique _ _⟩

private lemma sc_equiv_asm_one :
    Nonempty (SelfComplementary (2 * 1) ≃ AlternatingSignMatrix 1) := by
  have : Unique (AlternatingSignMatrix 1) := by
    refine ⟨⟨⟨fun _ _ => 1, ?_, ?_⟩⟩, ?_⟩
    · intro i; exact ⟨by simp, fun k => Or.inr (by simp [Fin.eq_zero])⟩
    · intro j; exact ⟨by simp, fun k => Or.inr (by simp [Fin.eq_zero])⟩
    · intro M
      apply Subtype.ext
      ext i j
      have hi := (M.2.1 i).1
      simp only [Fin.sum_univ_one] at hi
      have h0i : i = 0 := Fin.eq_zero i
      have h0j : j = 0 := Fin.eq_zero j
      subst h0i; subst h0j
      exact hi
  let p000 : Orbit 2 := ⟨(0, 0, 0), by decide, by decide⟩
  let p001 : Orbit 2 := ⟨(0, 0, 1), by decide, by decide⟩
  let p011 : Orbit 2 := ⟨(0, 1, 1), by decide, by decide⟩
  let p111 : Orbit 2 := ⟨(1, 1, 1), by decide, by decide⟩
  have horb_cases : ∀ p : Orbit 2, p = p000 ∨ p = p001 ∨ p = p011 ∨ p = p111 := by
    intro ⟨⟨a, b, c⟩, hab, hbc⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      first
      | (left; apply Subtype.ext; rfl)
      | (right; left; apply Subtype.ext; rfl)
      | (right; right; left; apply Subtype.ext; rfl)
      | (right; right; right; apply Subtype.ext; rfl)
      | (exfalso; exact absurd hab (by decide))
      | (exfalso; exact absurd hbc (by decide))
  let P0 : PlanePartition 2 := ⟨{p000, p001}, by
    intro p hp q h1 h2 h3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases horb_cases q with rfl | rfl | rfl | rfl <;>
    rcases hp with rfl | rfl <;> simp_all [p000, p001, p011, p111]⟩
  have hP0_sc : ∀ p : Orbit 2, p ∈ P0.1 ↔ reflectedOrbit p ∉ P0.1 := by
    intro p
    rcases horb_cases p with rfl | rfl | rfl | rfl <;>
      simp [P0, p000, p001, p011, p111, reflectedOrbit]
  have : Unique (SelfComplementary 2) := by
    refine ⟨⟨⟨P0, hP0_sc⟩⟩, ?_⟩
    intro ⟨P, hP⟩
    have hp000 : p000 ∈ P.1 := by
      by_contra hnot
      have h111 : p111 ∈ P.1 := by
        have h := hP p111
        have href : reflectedOrbit p111 = p000 := by
          apply Subtype.ext; decide
        rw [href] at h
        exact h.mpr hnot
      exact hnot (P.2 p111 h111 p000 (by decide) (by decide) (by decide))
    have hp111 : p111 ∉ P.1 := by
      have h := (hP p000).mp hp000
      have href : reflectedOrbit p000 = p111 := by apply Subtype.ext; decide
      rwa [href] at h
    have hp001 : p001 ∈ P.1 := by
      by_contra hnot
      have h011 : p011 ∈ P.1 := by
        have h := hP p011
        have href : reflectedOrbit p011 = p001 := by apply Subtype.ext; decide
        rw [href] at h
        exact h.mpr hnot
      exact hnot (P.2 p011 h011 p001 (by decide) (by decide) (by decide))
    have hp011 : p011 ∉ P.1 := by
      have h := (hP p001).mp hp001
      have href : reflectedOrbit p001 = p011 := by apply Subtype.ext; decide
      rwa [href] at h
    apply Subtype.ext
    apply Subtype.ext
    ext p
    rcases horb_cases p with rfl | rfl | rfl | rfl <;>
      simp [P0, hp000, hp001, hp011, hp111, p000, p001, p011, p111]
  exact ⟨Equiv.ofUnique _ _⟩

-- ============================================================================
-- Section 6: Clean non-strengthening split (H1, H2, H3)
-- ============================================================================

/-- Koutschan–Kauers–Zeilberger `q`-TSPP orbit product identity for `m ≥ 1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    orbitEnumerator m * (∏ p : Orbit m, (1 - X ^ orbitIndex p)) =
      ∏ p : Orbit m, (1 - X ^ (orbitIndex p + 1))

/-- Stembridge's `q = -1` theorem for even cubes `m = 2 * n ≥ 2` (odd cubes and `m = 0` are
proved unconditionally in this reduction). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (orbitEnumerator (2 * n)).eval (-1) = (Nat.card (SelfComplementary (2 * n)) : ℤ)

/-- Andrews / Zeilberger–Kuperberg bijection between `TSSCPP(2 * n)` and `ASM(n)` for `n ≥ 2`
(`n = 0` and `n = 1` are proved unconditionally in this reduction). -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Nonempty (SelfComplementary (2 * n) ≃ AlternatingSignMatrix n)

-- ============================================================================
-- Section 7: Main assembly
-- ============================================================================

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_256498.main := by
  intro h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact qTSPP_zero
    · exact h1 m hm
  · intro m
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact stembridge_zero
      · exact h2 n hn
    · rw [card_selfComplementary_odd k, Nat.cast_zero]
      exact eval_neg_one_odd_eq_zero k (h1 (2 * k + 1) (by omega))
  · intro n
    match n with
    | 0 => exact sc_equiv_asm_zero
    | 1 => exact sc_equiv_asm_one
    | n + 2 => exact h3 (n + 2) (by omega)

end OMA.R_mo_256498_R3
