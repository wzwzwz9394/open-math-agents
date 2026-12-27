import OMAReductions.R_oeis_a300002_R2_H2_R1

-- Reduction oeis-a300002.R2.H2.R1.H3.R1
-- Credit: @justinehler

/-
# Reduction `oeis-a300002.R2.H2.R1.H3.R1`

Substantive Newton-Lagrange rational factorization, exact degree non-degeneracy, and quantitative
partial-fraction decay reduction for `oeis-a300002.R2.H2.R1.H3`:

1. **Exact Lagrange non-degeneracy**: proves from `NoPolyCollision a` that for every finite
   node set `S : Finset ℕ` with `2 ≤ S.card`, the canonical Lagrange interpolant
   `P_S = Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))` never degenerates:
   `P_S.natDegree = S.card - 1` (in particular, `2 ≤ P_S.natDegree` whenever `3 ≤ S.card`).
2. **Exact single-fresh-node Newton-Lagrange identity**: for any `S₀ ⊆ range M` and fresh node
   `m ∉ S₀`, proves `P_{insert m S₀} = P_{S₀} + C ((a m - P_{S₀}(m)) / W_{S₀}(m)) * W_{S₀}`
   where `W_{S₀}(X) = ∏ i ∈ S₀, (X - i)`. Under `NoPolyCollision a` (`S₀.Nonempty`),
   `a m ≠ P_{S₀}(m)`, so for `M ≤ m < n`:
   `P_{insert m S₀}(n) = y  ↔  (y - P_{S₀}(n)) * W_{S₀}(m) = (a m - P_{S₀}(m)) * W_{S₀}(n)`.
3. **Quantitative partial-fraction decay bound**: using `a i ≤ 2^i` and the partial-fraction
   expansion `P_{S₀}(n) / W_{S₀}(n) = ∑ i ∈ S₀, a i / ((n - i) * ∏ j ∈ S₀.erase i, (i - j))`,
   proves that every single-fresh-node collision `(S₀, m, n)` (`2 ≤ S₀.card`, `M ≤ m < n`)
   satisfies the explicit rational decay constraint
   `|a m - P_{S₀}(m)| / W_{S₀}(m) ≤ y / (n - M)^2 + M * 2^M / (n - M)`.
4. **Exact lossless budget split (`B / 2 + B / 2 = B` for `M ≥ 1`)**:
   - `H1`: single-fresh-node collisions (`(S \ range M).card = 1`), completely rewritten via
     the Newton-Lagrange rational identity and quantitative partial-fraction decay bound (`≤ B / 2`);
   - `H2`: multi-fresh-node high-degree collisions (`2 ≤ (S \ range M).card`, `3 ≤ S.card`,
     carrying exact degree `P_S.natDegree = S.card - 1`) (`≤ B / 2`).
-/

namespace OMA.R_oeis_a300002_R2_H2_R1_H3_R1

open Filter Finset Polynomial OMA.S_oeis_a300002

-- ============================================================================
-- Section 1: Exact non-degeneracy of Lagrange interpolants
-- ============================================================================

private lemma natCast_injOn (S : Finset ℕ) :
    Set.InjOn (fun i : ℕ => (i : ℚ)) S :=
  fun _ _ _ _ h => Nat.cast_injective h

private lemma natDegree_interpolate_eq {a : ℕ → ℕ}
    (hcol : NoPolyCollision a) {S : Finset ℕ} (hcard : 2 ≤ S.card) :
    (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).natDegree = S.card - 1 := by
  let P := Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))
  have hlt : P.degree < S.card :=
    Lagrange.degree_interpolate_lt (fun i => (a i : ℚ)) (natCast_injOn S)
  have hle : P.natDegree ≤ S.card - 1 := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hdeg : P.degree = (P.natDegree : WithBot ℕ) := Polynomial.degree_eq_natDegree hP0
      rw [hdeg] at hlt
      have hnat : P.natDegree < S.card := WithBot.coe_lt_coe.mp hlt
      omega
  have hge : S.card - 1 ≤ P.natDegree := by
    by_contra hlt'
    have hdeg_le : P.natDegree ≤ S.card - 2 := by omega
    have hcard_eq : S.card = (S.card - 2) + 2 := by omega
    refine hcol (S.card - 2) P S hdeg_le hcard_eq fun i hi => ?_
    exact Lagrange.eval_interpolate_at_node (fun j => (a j : ℚ)) (natCast_injOn S) hi
  exact le_antisymm hle hge

private lemma eval_interpolate_ne_of_notMem {a : ℕ → ℕ}
    (hcol : NoPolyCollision a) {S₀ : Finset ℕ} (hne : S₀.Nonempty) {m : ℕ} (hm : m ∉ S₀) :
    (Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (m : ℚ) ≠ (a m : ℚ) := by
  intro heq
  let Q := Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))
  have hcard_pos : 1 ≤ S₀.card := Finset.card_pos.mpr hne
  have hlt : Q.degree < S₀.card :=
    Lagrange.degree_interpolate_lt (fun i => (a i : ℚ)) (natCast_injOn S₀)
  have hdeg_le : Q.natDegree ≤ S₀.card - 1 := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · rw [Polynomial.degree_eq_natDegree hQ0] at hlt
      have hnat : Q.natDegree < S₀.card := WithBot.coe_lt_coe.mp hlt
      omega
  refine hcol (S₀.card - 1) Q (insert m S₀) hdeg_le ?_ ?_
  · rw [Finset.card_insert_of_notMem hm]
    omega
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi0
    · exact heq
    · exact Lagrange.eval_interpolate_at_node (fun j => (a j : ℚ)) (natCast_injOn S₀) hi0

-- ============================================================================
-- Section 2: Newton-Lagrange single-node update identity
-- ============================================================================

private lemma degree_nodal_le (S₀ : Finset ℕ) :
    (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (i : ℚ))).degree ≤ (S₀.card : WithBot ℕ) := by
  classical
  induction S₀ using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    refine (Polynomial.degree_mul_le _ _).trans ?_
    have hlin : (Polynomial.X - Polynomial.C (j : ℚ)).degree = 1 :=
      Polynomial.degree_X_sub_C (j : ℚ)
    rw [hlin]
    have hadd := add_le_add_right ih (1 : WithBot ℕ)
    simpa [add_comm] using hadd

private lemma eval_nodal (S₀ : Finset ℕ) (x : ℚ) :
    (∏ i ∈ S₀, (Polynomial.X - Polynomial.C (i : ℚ))).eval x = ∏ i ∈ S₀, (x - (i : ℚ)) := by
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private lemma prod_sub_pos_of_subset_range {S₀ : Finset ℕ} {M x : ℕ}
    (hS : S₀ ⊆ Finset.range M) (hx : M ≤ x) :
    (0 : ℚ) < ∏ i ∈ S₀, ((x : ℚ) - (i : ℚ)) := by
  refine Finset.prod_pos fun i hi => ?_
  have hiM : i < M := Finset.mem_range.mp (hS hi)
  have hlt : (i : ℚ) < (x : ℚ) := by exact_mod_cast (show i < x by omega)
  linarith

private lemma interpolate_insert_eq (a : ℕ → ℕ) {S₀ : Finset ℕ} {m : ℕ} (hm : m ∉ S₀) :
    let Q := Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))
    let W : Polynomial ℚ := ∏ i ∈ S₀, (Polynomial.X - Polynomial.C (i : ℚ))
    Lagrange.interpolate (insert m S₀) (fun i => (i : ℚ)) (fun i => (a i : ℚ)) =
      Q + Polynomial.C (((a m : ℚ) - Q.eval (m : ℚ)) / W.eval (m : ℚ)) * W := by
  intro Q W
  symm
  refine Lagrange.eq_interpolate_of_eval_eq (fun i => (a i : ℚ)) (natCast_injOn (insert m S₀)) ?_ ?_
  · have hQ : Q.degree < ((insert m S₀).card : WithBot ℕ) := by
      have h1 : Q.degree < (S₀.card : WithBot ℕ) :=
        Lagrange.degree_interpolate_lt (fun i => (a i : ℚ)) (natCast_injOn S₀)
      have h2 : (S₀.card : WithBot ℕ) < ((insert m S₀).card : WithBot ℕ) := by
        rw [Finset.card_insert_of_notMem hm]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self S₀.card)
      exact lt_trans h1 h2
    have hW : (Polynomial.C (((a m : ℚ) - Q.eval (m : ℚ)) / W.eval (m : ℚ)) * W).degree <
        ((insert m S₀).card : WithBot ℕ) := by
      have h1 : (Polynomial.C (((a m : ℚ) - Q.eval (m : ℚ)) / W.eval (m : ℚ)) * W).degree ≤
          W.degree := by
        refine (Polynomial.degree_mul_le _ _).trans ?_
        have hC : (Polynomial.C (((a m : ℚ) - Q.eval (m : ℚ)) / W.eval (m : ℚ))).degree ≤ 0 :=
          Polynomial.degree_C_le
        simpa [add_comm] using add_le_add_right hC W.degree
      have h2 : W.degree ≤ (S₀.card : WithBot ℕ) := degree_nodal_le S₀
      have h3 : (S₀.card : WithBot ℕ) < ((insert m S₀).card : WithBot ℕ) := by
        rw [Finset.card_insert_of_notMem hm]
        exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self S₀.card)
      exact lt_of_le_of_lt (h1.trans h2) h3
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hQ hW)
  · intro i hi
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rcases Finset.mem_insert.mp hi with hi_eq | hi0
    · rw [hi_eq]
      have hWm_ne : W.eval (m : ℚ) ≠ 0 := by
        rw [eval_nodal]
        refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
        have hne : m ≠ j := fun h => hm (h ▸ hj)
        have hneQ : (m : ℚ) ≠ (j : ℚ) := by exact_mod_cast hne
        exact sub_ne_zero.mpr hneQ
      rw [div_mul_cancel₀ _ hWm_ne]
      ring
    · have hWi : W.eval (i : ℚ) = 0 := by
        rw [eval_nodal]
        exact Finset.prod_eq_zero hi0 (sub_self (i : ℚ))
      have hQi : Q.eval (i : ℚ) = (a i : ℚ) :=
        Lagrange.eval_interpolate_at_node (fun j => (a j : ℚ)) (natCast_injOn S₀) hi0
      rw [hWi, mul_zero, add_zero, hQi]

-- ============================================================================
-- Section 3: Quantitative Lagrange partial-fraction decay bound
-- ============================================================================

private lemma eval_interpolate_div_nodal (a : ℕ → ℕ) {S₀ : Finset ℕ} {M n : ℕ}
    (hS : S₀ ⊆ Finset.range M) (hn : M < n) :
    (Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) /
      (∏ j ∈ S₀, ((n : ℚ) - (j : ℚ))) =
    ∑ i ∈ S₀, (a i : ℚ) /
      (((n : ℚ) - (i : ℚ)) * ∏ j ∈ S₀.erase i, ((i : ℚ) - (j : ℚ))) := by
  classical
  have hWn_pos : (0 : ℚ) < ∏ j ∈ S₀, ((n : ℚ) - (j : ℚ)) :=
    prod_sub_pos_of_subset_range hS hn.le
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod]
  have hprod_split :
      (∏ j ∈ S₀, ((n : ℚ) - (j : ℚ))) =
        ((n : ℚ) - (i : ℚ)) * ∏ j ∈ S₀.erase i, ((n : ℚ) - (j : ℚ)) :=
    (Finset.mul_prod_erase S₀ (fun j => (n : ℚ) - (j : ℚ)) hi).symm
  have hnum_ne : (∏ j ∈ S₀.erase i, ((n : ℚ) - (j : ℚ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hjM : j < M := Finset.mem_range.mp (hS (Finset.mem_of_mem_erase hj))
    have hlt : (j : ℚ) < (n : ℚ) := by exact_mod_cast (show j < n by omega)
    linarith
  have hden_ne : (∏ j ∈ S₀.erase i, ((i : ℚ) - (j : ℚ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hneQ : (i : ℚ) ≠ (j : ℚ) := by exact_mod_cast hne
    exact sub_ne_zero.mpr hneQ
  have hni_ne : ((n : ℚ) - (i : ℚ)) ≠ 0 := by
    have hiM : i < M := Finset.mem_range.mp (hS hi)
    have hlt : (i : ℚ) < (n : ℚ) := by exact_mod_cast (show i < n by omega)
    linarith
  have hbasis_eq :
      (∏ j ∈ S₀.erase i, (Lagrange.basisDivisor (i : ℚ) (j : ℚ)).eval (n : ℚ)) =
        (∏ j ∈ S₀.erase i, ((n : ℚ) - (j : ℚ))) / (∏ j ∈ S₀.erase i, ((i : ℚ) - (j : ℚ))) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]
  rw [hbasis_eq, hprod_split]
  field_simp [hnum_ne, hden_ne, hni_ne]

private lemma abs_eval_interpolate_div_nodal_le {a : ℕ → ℕ}
    (hgrowth : ∀ k : ℕ, a k ≤ 2 ^ k) {S₀ : Finset ℕ} {M n : ℕ}
    (hS : S₀ ⊆ Finset.range M) (hn : M < n) :
    |(Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) /
        (∏ j ∈ S₀, ((n : ℚ) - (j : ℚ)))| ≤
      (M : ℚ) * (2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ)) := by
  classical
  rw [eval_interpolate_div_nodal a hS hn]
  have hnM_pos : (0 : ℚ) < (n : ℚ) - (M : ℚ) := by
    have : (M : ℚ) < (n : ℚ) := by exact_mod_cast hn
    linarith
  have hterm : ∀ i ∈ S₀,
      |(a i : ℚ) / (((n : ℚ) - (i : ℚ)) * ∏ j ∈ S₀.erase i, ((i : ℚ) - (j : ℚ)))| ≤
        (2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ)) := by
    intro i hi
    have hiM : i < M := Finset.mem_range.mp (hS hi)
    have hnum_le : |(a i : ℚ)| ≤ (2 ^ M : ℚ) := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have h1 : a i ≤ 2 ^ M := (hgrowth i).trans (Nat.pow_le_pow_right (by decide) hiM.le)
      exact_mod_cast h1
    have hni_ge : (n : ℚ) - (M : ℚ) ≤ |(n : ℚ) - (i : ℚ)| := by
      have hiM_Q : (i : ℚ) < (M : ℚ) := by exact_mod_cast hiM
      rw [abs_of_pos (by linarith)]
      linarith
    have hprod_ge : (1 : ℚ) ≤ |∏ j ∈ S₀.erase i, ((i : ℚ) - (j : ℚ))| := by
      rw [Finset.abs_prod]
      have h1 : (∏ _j ∈ S₀.erase i, (1 : ℚ)) ≤ ∏ j ∈ S₀.erase i, |(i : ℚ) - (j : ℚ)| := by
        refine Finset.prod_le_prod (fun _ _ => by norm_num) fun j hj => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : (i : ℚ) + 1 ≤ (j : ℚ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have hle : (j : ℚ) + 1 ≤ (i : ℚ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      simpa using h1
    have hden_ge : (n : ℚ) - (M : ℚ) ≤
        |((n : ℚ) - (i : ℚ)) * ∏ j ∈ S₀.erase i, ((i : ℚ) - (j : ℚ))| := by
      rw [abs_mul]
      calc (n : ℚ) - (M : ℚ) = ((n : ℚ) - (M : ℚ)) * 1 := (mul_one _).symm
        _ ≤ |(n : ℚ) - (i : ℚ)| * |∏ j ∈ S₀.erase i, ((i : ℚ) - (j : ℚ))| :=
          mul_le_mul hni_ge hprod_ge (by positivity) (by linarith)
    rw [abs_div]
    exact div_le_div₀ (by positivity) hnum_le hnM_pos hden_ge
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard_le : (S₀.card : ℚ) ≤ (M : ℚ) := by
    have h1 : S₀.card ≤ M := (Finset.card_le_card hS).trans (by simp)
    exact_mod_cast h1
  refine hsum.trans ?_
  have hmul_le :
      (S₀.card : ℚ) * ((2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ))) ≤
        (M : ℚ) * ((2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ))) :=
    mul_le_mul_of_nonneg_right hcard_le (by positivity)
  linarith [show (M : ℚ) * ((2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ))) =
      (M : ℚ) * (2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ)) by ring]

private lemma single_fresh_decay_bound {a : ℕ → ℕ}
    (hgrowth : ∀ k : ℕ, a k ≤ 2 ^ k) {S₀ : Finset ℕ} {M m n y : ℕ}
    (hS : S₀ ⊆ Finset.range M) (hcard : 2 ≤ S₀.card) (hm : M ≤ m) (hmn : m < n)
    (heq :
      ((y : ℚ) - (Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ)) *
        (∏ i ∈ S₀, ((m : ℚ) - (i : ℚ))) =
      ((a m : ℚ) - (Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (m : ℚ)) *
        (∏ i ∈ S₀, ((n : ℚ) - (i : ℚ)))) :
    |(a m : ℚ) - (Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (m : ℚ)| /
        (∏ i ∈ S₀, ((m : ℚ) - (i : ℚ))) ≤
      (y : ℚ) / ((n : ℚ) - (M : ℚ)) ^ 2 + (M : ℚ) * (2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ)) := by
  have hn : M < n := lt_of_le_of_lt hm hmn
  have hWm_pos : (0 : ℚ) < ∏ i ∈ S₀, ((m : ℚ) - (i : ℚ)) :=
    prod_sub_pos_of_subset_range hS hm
  have hWn_pos : (0 : ℚ) < ∏ i ∈ S₀, ((n : ℚ) - (i : ℚ)) :=
    prod_sub_pos_of_subset_range hS hn.le
  let Q := Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))
  have hrat :
      ((a m : ℚ) - Q.eval (m : ℚ)) / (∏ i ∈ S₀, ((m : ℚ) - (i : ℚ))) =
      (y : ℚ) / (∏ i ∈ S₀, ((n : ℚ) - (i : ℚ))) -
        Q.eval (n : ℚ) / (∏ i ∈ S₀, ((n : ℚ) - (i : ℚ))) := by
    rw [← sub_div, div_eq_div_iff hWm_pos.ne' hWn_pos.ne']
    exact heq.symm
  have hlhs :
      |(a m : ℚ) - Q.eval (m : ℚ)| / (∏ i ∈ S₀, ((m : ℚ) - (i : ℚ))) =
      |((a m : ℚ) - Q.eval (m : ℚ)) / (∏ i ∈ S₀, ((m : ℚ) - (i : ℚ)))| := by
    rw [abs_div, abs_of_pos hWm_pos]
  rw [hlhs, hrat]
  have htri := abs_sub ((y : ℚ) / (∏ i ∈ S₀, ((n : ℚ) - (i : ℚ))))
    (Q.eval (n : ℚ) / (∏ i ∈ S₀, ((n : ℚ) - (i : ℚ))))
  have hQ_bd := abs_eval_interpolate_div_nodal_le hgrowth hS hn
  have hnM_ge1 : (1 : ℚ) ≤ (n : ℚ) - (M : ℚ) := by
    have : (M : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hWn_ge : ((n : ℚ) - (M : ℚ)) ^ 2 ≤ ∏ i ∈ S₀, ((n : ℚ) - (i : ℚ)) := by
    have hpow : ((n : ℚ) - (M : ℚ)) ^ 2 ≤ ((n : ℚ) - (M : ℚ)) ^ S₀.card :=
      pow_le_pow_right₀ hnM_ge1 hcard
    have hprod : ((n : ℚ) - (M : ℚ)) ^ S₀.card ≤ ∏ i ∈ S₀, ((n : ℚ) - (i : ℚ)) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => by linarith) fun i hi => ?_
      have hiM : (i : ℚ) < (M : ℚ) := by exact_mod_cast (Finset.mem_range.mp (hS hi))
      linarith
    exact hpow.trans hprod
  have hy_bd : |(y : ℚ) / (∏ i ∈ S₀, ((n : ℚ) - (i : ℚ)))| ≤ (y : ℚ) / ((n : ℚ) - (M : ℚ)) ^ 2 := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg y) hWn_pos.le)]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg y) (by positivity) hWn_ge
  exact htri.trans (add_le_add hy_bd hQ_bd)

-- ============================================================================
-- Section 4: Reduction hypotheses and main theorem
-- ============================================================================

/-- Single-fresh-node Newton-Lagrange collision bound (`(S \ range M).card = 1`): for large `M`,
at most `B / 2` positions `n ∈ [M, M + 4B)` admit an old subset `S₀ ⊆ range M` (`2 ≤ S₀.card`)
and a single fresh node `m ∈ [M, n)` satisfying the exact Newton-Lagrange equation
`(y - Q(n)) * W(m) = (a m - Q(m)) * W(n)` together with `a m ≠ Q(m)` and the quantitative
partial-fraction decay bound `|a m - Q(m)| / W(m) ≤ y / (n - M)^2 + M * 2^M / (n - M)`. -/
def H1 : Prop := by
  classical
  exact ∀ a : ℕ → ℕ, IsLexEarliest a → Function.Injective a → (∀ n, a n ≤ 2 ^ n) →
    ∀ y : ℕ, 10 ≤ y → (∀ t, 1 ≤ t → t < y → ∃ i, a i = t) →
    (∀ i, a i ≠ y) → ∀ᶠ M : ℕ in atTop,
    let B := (M + 1) * 2 ^ M
    let T := Ico M (M + 4 * B)
    (T.filter fun (n : ℕ) =>
      ∃ S₀ : Finset ℕ, S₀ ⊆ range M ∧ 2 ≤ S₀.card ∧
      ∃ m : ℕ, M ≤ m ∧ m < n ∧
      let Q := Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))
      let Wm := ∏ i ∈ S₀, ((m : ℚ) - (i : ℚ))
      let Wn := ∏ i ∈ S₀, ((n : ℚ) - (i : ℚ))
      Q.eval (m : ℚ) ≠ (a m : ℚ) ∧
      ((y : ℚ) - Q.eval (n : ℚ)) * Wm = ((a m : ℚ) - Q.eval (m : ℚ)) * Wn ∧
      |(a m : ℚ) - Q.eval (m : ℚ)| / Wm ≤
        (y : ℚ) / ((n : ℚ) - (M : ℚ)) ^ 2 + (M : ℚ) * (2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ))).card ≤
      B / 2

/-- Multi-fresh-node high-degree collision bound (`2 ≤ (S \ range M).card`): for large `M`,
at most `B / 2` positions `n ∈ [M, M + 4B)` admit a subset `S ⊆ range n` with `3 ≤ S.card` and
at least two fresh nodes in `[M, n)` whose non-degenerate Lagrange interpolant (exact degree
`S.card - 1 ≥ 2`) evaluates to `y` at `n`. -/
def H2 : Prop := by
  classical
  exact ∀ a : ℕ → ℕ, IsLexEarliest a → Function.Injective a → (∀ n, a n ≤ 2 ^ n) →
    ∀ y : ℕ, 10 ≤ y → (∀ t, 1 ≤ t → t < y → ∃ i, a i = t) →
    (∀ i, a i ≠ y) → ∀ᶠ M : ℕ in atTop,
    let B := (M + 1) * 2 ^ M
    let T := Ico M (M + 4 * B)
    (T.filter fun (n : ℕ) =>
      ∃ S : Finset ℕ, S ⊆ range n ∧ 2 ≤ (S \ range M).card ∧ 3 ≤ S.card ∧
      (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).natDegree = S.card - 1 ∧
      (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)).card ≤
      B / 2

theorem main : H1 → H2 → OMA.R_oeis_a300002_R2_H2_R1.H3 := by
  classical
  intro h1 h2 a ha hinj hgrowth y hy hprev hmiss
  have hf1 := h1 a ha hinj hgrowth y hy hprev hmiss
  have hf2 := h2 a ha hinj hgrowth y hy hprev hmiss
  filter_upwards [hf1, hf2] with M hM1 hM2
  let B := (M + 1) * 2 ^ M
  let T := Ico M (M + 4 * B)
  let A := T.filter fun (n : ℕ) =>
    ∃ S : Finset ℕ, S ⊆ range n ∧ ¬ S ⊆ range M ∧ 3 ≤ S.card ∧
      (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)
  let A1 := T.filter fun (n : ℕ) =>
    ∃ S₀ : Finset ℕ, S₀ ⊆ range M ∧ 2 ≤ S₀.card ∧
    ∃ m : ℕ, M ≤ m ∧ m < n ∧
    let Q := Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))
    let Wm := ∏ i ∈ S₀, ((m : ℚ) - (i : ℚ))
    let Wn := ∏ i ∈ S₀, ((n : ℚ) - (i : ℚ))
    Q.eval (m : ℚ) ≠ (a m : ℚ) ∧
    ((y : ℚ) - Q.eval (n : ℚ)) * Wm = ((a m : ℚ) - Q.eval (m : ℚ)) * Wn ∧
    |(a m : ℚ) - Q.eval (m : ℚ)| / Wm ≤
      (y : ℚ) / ((n : ℚ) - (M : ℚ)) ^ 2 + (M : ℚ) * (2 ^ M : ℚ) / ((n : ℚ) - (M : ℚ))
  let A2 := T.filter fun (n : ℕ) =>
    ∃ S : Finset ℕ, S ⊆ range n ∧ 2 ≤ (S \ range M).card ∧ 3 ≤ S.card ∧
    (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).natDegree = S.card - 1 ∧
    (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)
  have hsub : A ⊆ A1 ∪ A2 := by
    intro n hn
    obtain ⟨hnT, S, hSn, hSnotM, hScard, hSeval⟩ := Finset.mem_filter.mp hn
    have hfresh_pos : 1 ≤ (S \ range M).card := by
      rw [Finset.one_le_card]
      obtain ⟨m, hmS, hmM⟩ := Finset.not_subset.mp hSnotM
      exact ⟨m, Finset.mem_sdiff.mpr ⟨hmS, hmM⟩⟩
    by_cases htwo : 2 ≤ (S \ range M).card
    · refine Finset.mem_union_right A1 (Finset.mem_filter.mpr ⟨hnT, S, hSn, htwo, hScard, ?_, hSeval⟩)
      exact natDegree_interpolate_eq ha.2.1 (by omega)
    · have hone : (S \ range M).card = 1 := by omega
      obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hone
      let S₀ := S ∩ range M
      have hS₀_sub : S₀ ⊆ range M := Finset.inter_subset_right
      have hm_mem_sdiff : m ∈ S \ range M := by rw [hm_eq]; exact Finset.mem_singleton_self m
      have hmS : m ∈ S := (Finset.mem_sdiff.mp hm_mem_sdiff).1
      have hmnotM : m ∉ range M := (Finset.mem_sdiff.mp hm_mem_sdiff).2
      have hm_ge : M ≤ m := by
        have := Finset.mem_range.not.mp hmnotM
        omega
      have hm_lt : m < n := Finset.mem_range.mp (hSn hmS)
      have hmnotS₀ : m ∉ S₀ := fun h => hmnotM (Finset.mem_inter.mp h).2
      have hS_eq : S = insert m S₀ := by
        ext x
        simp only [Finset.mem_insert, S₀, Finset.mem_inter]
        constructor
        · intro hxS
          by_cases hxM : x ∈ range M
          · exact Or.inr ⟨hxS, hxM⟩
          · have hx_sdiff : x ∈ S \ range M := Finset.mem_sdiff.mpr ⟨hxS, hxM⟩
            rw [hm_eq, Finset.mem_singleton] at hx_sdiff
            exact Or.inl hx_sdiff
        · rintro (rfl | ⟨hxS, _⟩)
          · exact hmS
          · exact hxS
      have hS₀_card : 2 ≤ S₀.card := by
        have hc : S.card = S₀.card + 1 := by rw [hS_eq, Finset.card_insert_of_notMem hmnotS₀]
        omega
      have hupd := interpolate_insert_eq a hmnotS₀
      rw [← hS_eq] at hupd
      let Q := Lagrange.interpolate S₀ (fun i => (i : ℚ)) (fun i => (a i : ℚ))
      let Wm := ∏ i ∈ S₀, ((m : ℚ) - (i : ℚ))
      let Wn := ∏ i ∈ S₀, ((n : ℚ) - (i : ℚ))
      have hWm_pos : (0 : ℚ) < Wm := prod_sub_pos_of_subset_range hS₀_sub hm_ge
      have hQ_ne : Q.eval (m : ℚ) ≠ (a m : ℚ) :=
        eval_interpolate_ne_of_notMem ha.2.1 (Finset.card_pos.mp (by omega)) hmnotS₀
      have hrat_eq : ((y : ℚ) - Q.eval (n : ℚ)) * Wm = ((a m : ℚ) - Q.eval (m : ℚ)) * Wn := by
        have heval_n :
            (Q.eval (n : ℚ)) + (((a m : ℚ) - Q.eval (m : ℚ)) / Wm) * Wn = (y : ℚ) := by
          have := congrArg (fun P : Polynomial ℚ => P.eval (n : ℚ)) hupd
          rw [hSeval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            eval_nodal, eval_nodal] at this
          exact this.symm
        have hsub_eq : (((a m : ℚ) - Q.eval (m : ℚ)) / Wm) * Wn = (y : ℚ) - Q.eval (n : ℚ) := by
          linarith
        have := congrArg (fun z : ℚ => z * Wm) hsub_eq
        have hcancel : (((a m : ℚ) - Q.eval (m : ℚ)) / Wm) * Wn * Wm =
            ((a m : ℚ) - Q.eval (m : ℚ)) * Wn := by
          field_simp [hWm_pos.ne']
        linarith
      have hdecay := single_fresh_decay_bound hgrowth hS₀_sub hS₀_card hm_ge hm_lt hrat_eq
      exact Finset.mem_union_left A2
        (Finset.mem_filter.mpr ⟨hnT, S₀, hS₀_sub, hS₀_card, m, hm_ge, hm_lt, hQ_ne, hrat_eq, hdecay⟩)
  have hle : A.card ≤ A1.card + A2.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le A1 A2)
  change A.card ≤ B
  change A1.card ≤ B / 2 at hM1
  change A2.card ≤ B / 2 at hM2
  omega

end OMA.R_oeis_a300002_R2_H2_R1_H3_R1
