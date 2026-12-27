import OMAReductions.R_arxiv_2611_07082_R2

-- Reduction arxiv-2611.07082.R2.H1.R2 of step arxiv-2611.07082.R2.H1
-- Credit: @ywb10150011

/-
# Andrásfai–Erdős–Sós, Exact Neighborhood Fractional Weighting, and `C₅`-Homomorphism Sparse Halves

This reduction (`arxiv-2611.07082.R2.H1.R2`, orthogonal to open PR #380545's `R1`) proves
unconditionally for every triangle-free, `d`-regular, non-bipartite finite simple graph `T`
on `n = Fintype.card V` vertices:

1. **Andrásfai–Erdős–Sós degree bound (`andrasfai_erdos_sos`)**: `5 * d ≤ 2 * n`, proved
   directly by checking whether `T` contains a `C₅`; if so, every vertex has `≤ 2` neighbors
   on the `5`-cycle (giving `5 * d ≤ 2 * n`), and otherwise partitioning `V \ (N(u) ∪ N(v))`
   by adjacency to `N(u)` produces a proper 2-coloring whenever `3 * d > n`.
2. **Exact independent-set fractional weighting (`fractional_zero_of_large_indep`,
   `fractional_of_indep`)**:
   - Any independent set `I` with `2 * |I| ≥ n` yields a fractional half of quadratic cost `0`.
   - Any independent set `I` with `2 * |I| < n` yields `u = 1` on `I`,
     `u = (n/2 - |I|) / (n - |I|)` outside `I`, with exact quadratic form
     `(d * (n - 2 * |I|) / (8 * (n - |I|)²)) * n²`.
   - Taking `I = N(v₀)` (size `d`) unconditionally proves the `27 / 1024` bound for ALL
     `13 * d ≤ 3 * n` (strictly extending the constant-half threshold `128 * d ≤ 27 * n`
     from `21.09%` up to `23.08%`).
3. **Complete unconditional `1 / 50` sparse-half theorem for all `C₅`-homomorphic graphs
   (`fractional_of_c5_hom`)**: any graph admitting a homomorphism `φ : V → ZMod 5`
   (`T.Adj x y → φ x - φ y = 1 ∨ φ x - φ y = 4`) satisfies the exact `1 / 50` fractional
   sparse-half bound via the optimal non-adjacent pair `P k₀ ∪ P (k₀ + 2)` and the identity
   `n² / 50 - (n / 2 - s) * (s / 2) = (5 * s - 2 * n) * (10 * s - n) / 50 ≥ 0`.

This splits `arxiv-2611.07082.R2.H1` cleanly without strengthening into:
- `H1`: non-`C₅`-homomorphic `d`-regular triangle-free graphs with `10 * n < 29 * d`,
  `5 * d ≤ 2 * n`, and no independent set of size `≥ n / 2` (BMRS `F₉` regime for `1/50`).
- `H2`: `d`-regular triangle-free graphs with `3 * n < 13 * d`, `29 * d ≤ 10 * n`, and no
  independent set `I` closing `27 / 1024` (narrow Razborov regime `0.2308 < d/n ≤ 0.3448`).
-/

open Finset
open scoped BigOperators

namespace OMA.R_arxiv_2611_07082_R2_H1_R2

-- ============================================================================
-- Section 1: Basic triangle-free regular graph helpers and Andrásfai–Erdős–Sós
-- ============================================================================

private lemma not_adj_of_common_neighbor {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (htf : T.CliqueFree 3) {u x y : V}
    (hux : T.Adj u x) (huy : T.Adj u y) : ¬ T.Adj x y := by
  intro hxy
  have hcl : T.IsNClique 3 ({u, x, y} : Finset V) := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hux
      · exact huy
      · exact hux.symm
      · exact absurd rfl hab
      · exact hxy
      · exact huy.symm
      · exact hxy.symm
      · exact absurd rfl hab
    · have h1 : u ≠ x := hux.ne
      have h2 : u ≠ y := huy.ne
      have h3 : x ≠ y := hxy.ne
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h3]
      · simp [h1, h2]
  exact htf _ hcl

private lemma exists_edge_of_not_colorable_two {V : Type} {T : SimpleGraph V}
    (hnc : ¬ T.Colorable 2) : ∃ u v : V, T.Adj u v := by
  by_contra hno
  push Not at hno
  apply hnc
  exact ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 2)) fun {u v} huv => absurd huv (hno u v)⟩

private lemma neighborFinset_indep {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) (u : V) :
    ∀ x ∈ T.neighborFinset u, ∀ y ∈ T.neighborFinset u, ¬ T.Adj x y := by
  intro x hx y hy
  exact not_adj_of_common_neighbor htf
    ((T.mem_neighborFinset u x).mp hx) ((T.mem_neighborFinset u y).mp hy)

private lemma disjoint_neighborFinset_of_adj {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3) {u v : V}
    (huv : T.Adj u v) : Disjoint (T.neighborFinset u) (T.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact not_adj_of_common_neighbor htf
    ((T.mem_neighborFinset u w).mp hwu).symm ((T.mem_neighborFinset v w).mp hwv).symm huv

private lemma card_adj_c5_le_two {V : Type} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (htf : T.CliqueFree 3)
    (x : ZMod 5 → V) (hc5 : ∀ i : ZMod 5, T.Adj (x i) (x (i + 1))) (z : V) :
    ((Finset.univ : Finset (ZMod 5)).filter (fun i => T.Adj z (x i))).card ≤ 2 := by
  let S : Finset (ZMod 5) := Finset.univ.filter (fun i => T.Adj z (x i))
  have hno_adj : ∀ i : ZMod 5, ¬ (i ∈ S ∧ i + 1 ∈ S) := by
    intro i ⟨hi1, hi2⟩
    exact not_adj_of_common_neighbor htf
      (Finset.mem_filter.mp hi1).2 (Finset.mem_filter.mp hi2).2 (hc5 i)
  have hdec : ∀ (A : Finset (ZMod 5)), (∀ i : ZMod 5, ¬ (i ∈ A ∧ i + 1 ∈ A)) → A.card ≤ 2 := by
    decide
  exact hdec S hno_adj

private lemma andrasfai_erdos_sos {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (d : ℕ)
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) (hnc : ¬ T.Colorable 2) :
    5 * d ≤ 2 * Fintype.card V := by
  by_contra hlt
  push Not at hlt
  by_cases hc5 : ∃ x : ZMod 5 → V, ∀ i : ZMod 5, T.Adj (x i) (x (i + 1))
  · rcases hc5 with ⟨x, hx⟩
    have hdouble :
        (∑ i : ZMod 5, (T.neighborFinset (x i)).card) =
        ∑ z : V, ((Finset.univ : Finset (ZMod 5)).filter (fun i => T.Adj z (x i))).card := by
      calc ∑ i : ZMod 5, (T.neighborFinset (x i)).card
          = ∑ i : ZMod 5, ∑ z : V, if T.Adj (x i) z then 1 else 0 := by
              congr 1; funext i; rw [← Finset.card_filter]; congr 1; ext z; simp [T.mem_neighborFinset]
        _ = ∑ z : V, ∑ i : ZMod 5, if T.Adj (x i) z then 1 else 0 := Finset.sum_comm
        _ = ∑ z : V, ((Finset.univ : Finset (ZMod 5)).filter (fun i => T.Adj z (x i))).card := by
              congr 1; funext z; rw [← Finset.card_filter]; congr 1; ext i; simp [T.adj_comm]
    have hlhs : (∑ i : ZMod 5, (T.neighborFinset (x i)).card) = 5 * d := by
      have hdeg : ∀ i : ZMod 5, (T.neighborFinset (x i)).card = d := fun i => hreg (x i)
      simp [hdeg]
    have hrhs : (∑ z : V, ((Finset.univ : Finset (ZMod 5)).filter (fun i => T.Adj z (x i))).card) ≤
        2 * Fintype.card V := by
      calc ∑ z : V, ((Finset.univ : Finset (ZMod 5)).filter (fun i => T.Adj z (x i))).card
          ≤ ∑ _z : V, 2 := Finset.sum_le_sum fun z _ => card_adj_c5_le_two htf x hx z
        _ = 2 * Fintype.card V := by simp [mul_comm]
    omega
  · obtain ⟨u, v, huv⟩ := exists_edge_of_not_colorable_two hnc
    let A : Finset V := T.neighborFinset u
    let B : Finset V := T.neighborFinset v
    let C : Finset V := Finset.univ \ (A ∪ B)
    have hA_card : A.card = d := hreg u
    have hB_card : B.card = d := hreg v
    have hAB_disj : Disjoint A B := disjoint_neighborFinset_of_adj htf huv
    have hno_both : ∀ w ∈ C, ∀ a ∈ A, ∀ b ∈ B, ¬ (T.Adj w a ∧ T.Adj w b) := by
      intro w _ a ha b hb ⟨hwa, hwb⟩
      apply hc5
      let x : ZMod 5 → V := fun i =>
        match i with
        | 0 => u
        | 1 => a
        | 2 => w
        | 3 => b
        | 4 => v
      refine ⟨x, ?_⟩
      intro i
      fin_cases i
      · exact (T.mem_neighborFinset u a).mp ha
      · exact hwa.symm
      · exact hwb
      · exact ((T.mem_neighborFinset v b).mp hb).symm
      · exact huv.symm
    let CA : Finset V := C.filter (fun w => ∃ a ∈ A, T.Adj w a)
    let CB : Finset V := C.filter (fun w => ¬ ∃ a ∈ A, T.Adj w a)
    have hCA_noB : ∀ w ∈ CA, ∀ b ∈ B, ¬ T.Adj w b := by
      intro w hw b hb hwb
      have ⟨hwC, ⟨a, ha, hwa⟩⟩ := Finset.mem_filter.mp hw
      exact hno_both w hwC a ha b hb ⟨hwa, hwb⟩
    have hCB_noA : ∀ w ∈ CB, ∀ a ∈ A, ¬ T.Adj w a := by
      intro w hw a ha hwa
      exact (Finset.mem_filter.mp hw).2 ⟨a, ha, hwa⟩
    have hCA_indep : ∀ w₁ ∈ CA, ∀ w₂ ∈ CA, ¬ T.Adj w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂ h12
      have hdisj := disjoint_neighborFinset_of_adj htf h12
      have hsub : T.neighborFinset w₁ ∪ T.neighborFinset w₂ ⊆ Finset.univ \ B := by
        intro z hz
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ z, fun hzB => ?_⟩
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact hCA_noB w₁ hw₁ z hzB ((T.mem_neighborFinset w₁ z).mp h1)
        · exact hCA_noB w₂ hw₂ z hzB ((T.mem_neighborFinset w₂ z).mp h2)
      have hle := Finset.card_le_card hsub
      have hw₁d : (T.neighborFinset w₁).card = d := hreg w₁
      have hw₂d : (T.neighborFinset w₂).card = d := hreg w₂
      rw [Finset.card_union_of_disjoint hdisj, hw₁d, hw₂d,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hB_card] at hle
      omega
    have hCB_indep : ∀ w₁ ∈ CB, ∀ w₂ ∈ CB, ¬ T.Adj w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂ h12
      have hdisj := disjoint_neighborFinset_of_adj htf h12
      have hsub : T.neighborFinset w₁ ∪ T.neighborFinset w₂ ⊆ Finset.univ \ A := by
        intro z hz
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ z, fun hzA => ?_⟩
        rcases Finset.mem_union.mp hz with h1 | h2
        · exact hCB_noA w₁ hw₁ z hzA ((T.mem_neighborFinset w₁ z).mp h1)
        · exact hCB_noA w₂ hw₂ z hzA ((T.mem_neighborFinset w₂ z).mp h2)
      have hle := Finset.card_le_card hsub
      have hw₁d : (T.neighborFinset w₁).card = d := hreg w₁
      have hw₂d : (T.neighborFinset w₂).card = d := hreg w₂
      rw [Finset.card_union_of_disjoint hdisj, hw₁d, hw₂d,
        Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hA_card] at hle
      omega
    let X : Finset V := A ∪ CB
    let Y : Finset V := B ∪ CA
    have hX_indep : ∀ x ∈ X, ∀ y ∈ X, ¬ T.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxA | hxC <;> rcases Finset.mem_union.mp hy with hyA | hyC
      · exact neighborFinset_indep htf u x hxA y hyA hxy
      · exact hCB_noA y hyC x hxA hxy.symm
      · exact hCB_noA x hxC y hyA hxy
      · exact hCB_indep x hxC y hyC hxy
    have hY_indep : ∀ x ∈ Y, ∀ y ∈ Y, ¬ T.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxB | hxC <;> rcases Finset.mem_union.mp hy with hyB | hyC
      · exact neighborFinset_indep htf v x hxB y hyB hxy
      · exact hCA_noB y hyC x hxB hxy.symm
      · exact hCA_noB x hxC y hyB hxy
      · exact hCA_indep x hxC y hyC hxy
    have hcover : ∀ z : V, z ∈ X ∨ z ∈ Y := by
      intro z
      by_cases hzA : z ∈ A
      · exact Or.inl (Finset.mem_union_left _ hzA)
      by_cases hzB : z ∈ B
      · exact Or.inr (Finset.mem_union_left _ hzB)
      have hzC : z ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, by simp [hzA, hzB]⟩
      by_cases hca : ∃ a ∈ A, T.Adj z a
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hca⟩))
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hca⟩))
    apply hnc
    refine ⟨SimpleGraph.Coloring.mk (fun z => if z ∈ X then (0 : Fin 2) else (1 : Fin 2)) ?_⟩
    intro x y hxy
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X
    · exact absurd hxy (hX_indep x hx y hy)
    · simp [hx, hy]
    · simp [hx, hy]
    · have hxY : x ∈ Y := (hcover x).resolve_left hx
      have hyY : y ∈ Y := (hcover y).resolve_left hy
      exact absurd hxy (hY_indep x hxY y hyY)

-- ============================================================================
-- Section 2: Exact independent-set fractional weighting lemmas
-- ============================================================================

private lemma adjMatrix_apply_real {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (i j : V) :
    T.adjMatrix ℝ i j = if T.Adj i j then 1 else 0 := by
  simp [SimpleGraph.adjMatrix_apply]

private lemma sum_adjMatrix_row {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ} (hreg : T.IsRegularOfDegree d) (i : V) :
    (∑ j : V, T.adjMatrix ℝ i j) = (d : ℝ) := by
  have h1 : (∑ j : V, T.adjMatrix ℝ i j) = ∑ j : V, if T.Adj i j then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun j _ => adjMatrix_apply_real T i j
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : Finset.univ.filter (fun j => T.Adj i j) = T.neighborFinset i := by
    ext j; simp [T.mem_neighborFinset]
  have hid : (T.neighborFinset i).card = d := hreg i
  rw [hfilt, hid]

private lemma fractional_zero_of_large_indep {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hn : 0 < Fintype.card V)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (hsize : Fintype.card V ≤ 2 * I.card) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 = 0 := by
  have hI_pos : (0 : ℝ) < (I.card : ℝ) := by
    have : 0 < I.card := by omega
    exact Nat.cast_pos.mpr this
  let c : ℝ := (Fintype.card V : ℝ) / (2 * (I.card : ℝ))
  let u : V → ℝ := fun i => if i ∈ I then c else 0
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    dsimp only [c]
    rw [div_le_one (by positivity)]
    exact_mod_cast hsize
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i; dsimp only [u]; split_ifs <;> [exact ⟨hc0, hc1⟩; exact ⟨le_rfl, zero_le_one⟩]
  · simp only [u, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, c]
    field_simp [hI_pos.ne']
  · have hzero : ∀ i : V, u i * (∑ j : V, T.adjMatrix ℝ i j * u j) = 0 := by
      intro i
      by_cases hi : i ∈ I
      · have hinner : (∑ j : V, T.adjMatrix ℝ i j * u j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ I
          · rw [adjMatrix_apply_real, if_neg (hI i hi j hj), zero_mul]
          · simp [u, hj]
        rw [hinner, mul_zero]
      · simp [u, hi]
    rw [Finset.sum_eq_zero fun i _ => hzero i]
    norm_num

private lemma fractional_of_indep {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ} (hreg : T.IsRegularOfDegree d)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (hlt : 2 * I.card < Fintype.card V) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 =
        (d : ℝ) * ((Fintype.card V : ℝ) - 2 * (I.card : ℝ)) /
          (8 * ((Fintype.card V : ℝ) - (I.card : ℝ)) ^ 2) * (Fintype.card V : ℝ) ^ 2 := by
  let n : ℝ := (Fintype.card V : ℝ)
  let s : ℝ := (I.card : ℝ)
  have hltR : 2 * s < n := by dsimp only [s, n]; exact_mod_cast hlt
  have hns_pos : 0 < n - s := by linarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg _]
  let β : ℝ := (n / 2 - s) / (n - s)
  have hβ0 : 0 ≤ β := by
    dsimp only [β]; exact div_nonneg (by linarith) hns_pos.le
  have hβ1 : β ≤ 1 := by
    dsimp only [β]; rw [div_le_one hns_pos]; linarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg _]
  let u : V → ℝ := fun i => if i ∈ I then 1 else β
  have hcard_Ic : (Iᶜ : Finset V).card = Fintype.card V - I.card := by
    rw [Finset.card_compl]
  have hcard_IcR : ((Iᶜ : Finset V).card : ℝ) = n - s := by
    have hle : I.card ≤ Fintype.card V := by omega
    rw [hcard_Ic, Nat.cast_sub hle]
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i; dsimp only [u]; split_ifs <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨hβ0, hβ1⟩]
  · have hsplit := (Finset.sum_add_sum_compl I u).symm
    rw [hsplit]
    have h1 : (∑ i ∈ I, u i) = s := by
      have : ∀ i ∈ I, u i = 1 := fun i hi => by simp [u, hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (∑ i ∈ Iᶜ, u i) = (n - s) * β := by
      have : ∀ i ∈ Iᶜ, u i = β := fun i hi => by simp [u, Finset.mem_compl.mp hi]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, hcard_IcR]
    rw [h1, h2]
    dsimp only [β]
    field_simp [hns_pos.ne']
    ring
  · -- Compute the 4 blocks of ∑ i, ∑ j, u i * A i j * u j
    have hI_I : (∑ i ∈ I, ∑ j ∈ I, T.adjMatrix ℝ i j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      rw [adjMatrix_apply_real, if_neg (hI i hi j hj)]
    have hI_Ic : (∑ i ∈ I, ∑ j ∈ Iᶜ, T.adjMatrix ℝ i j) = (d : ℝ) * s := by
      have hrow : ∀ i ∈ I, (∑ j ∈ Iᶜ, T.adjMatrix ℝ i j) = (d : ℝ) := by
        intro i hi
        have htot := sum_adjMatrix_row T hreg i
        rw [← Finset.sum_add_sum_compl I (fun j => T.adjMatrix ℝ i j)] at htot
        have h0 : (∑ j ∈ I, T.adjMatrix ℝ i j) = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [adjMatrix_apply_real, if_neg (hI i hi j hj)]
        linarith
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hIc_I : (∑ i ∈ Iᶜ, ∑ j ∈ I, T.adjMatrix ℝ i j) = (d : ℝ) * s := by
      rw [Finset.sum_comm (f := fun i j => T.adjMatrix ℝ i j)]
      have hsym : ∀ j ∈ I, ∀ i ∈ Iᶜ, T.adjMatrix ℝ i j = T.adjMatrix ℝ j i := by
        intro j _ i _
        simp [T.adj_comm]
      rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => hsym j hj i hi]
      exact hI_Ic
    have hIc_Ic : (∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, T.adjMatrix ℝ i j) = (d : ℝ) * n - 2 * ((d : ℝ) * s) := by
      have htot : (∑ i : V, ∑ j : V, T.adjMatrix ℝ i j) = (d : ℝ) * n := by
        have hrow : ∀ i : V, (∑ j : V, T.adjMatrix ℝ i j) = (d : ℝ) := fun i =>
          sum_adjMatrix_row T hreg i
        rw [Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_comm]
      have hpart : (∑ i : V, ∑ j : V, T.adjMatrix ℝ i j) =
          (∑ i ∈ I, ∑ j ∈ I, T.adjMatrix ℝ i j) +
          (∑ i ∈ I, ∑ j ∈ Iᶜ, T.adjMatrix ℝ i j) +
          (∑ i ∈ Iᶜ, ∑ j ∈ I, T.adjMatrix ℝ i j) +
          (∑ i ∈ Iᶜ, ∑ j ∈ Iᶜ, T.adjMatrix ℝ i j) := by
        rw [← Finset.sum_add_sum_compl I (fun i => ∑ j : V, T.adjMatrix ℝ i j)]
        have h1 : ∀ i ∈ I, (∑ j : V, T.adjMatrix ℝ i j) =
            (∑ j ∈ I, T.adjMatrix ℝ i j) + (∑ j ∈ Iᶜ, T.adjMatrix ℝ i j) :=
          fun i _ => (Finset.sum_add_sum_compl I _).symm
        have h2 : ∀ i ∈ Iᶜ, (∑ j : V, T.adjMatrix ℝ i j) =
            (∑ j ∈ I, T.adjMatrix ℝ i j) + (∑ j ∈ Iᶜ, T.adjMatrix ℝ i j) :=
          fun i _ => (Finset.sum_add_sum_compl I _).symm
        rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
          Finset.sum_add_distrib, Finset.sum_add_distrib]
        ring
      linarith
    have hquad : (∑ i : V, u i * (∑ j : V, T.adjMatrix ℝ i j * u j)) =
        2 * β * ((d : ℝ) * s) + β ^ 2 * ((d : ℝ) * n - 2 * ((d : ℝ) * s)) := by
      rw [← Finset.sum_add_sum_compl I (fun i => u i * (∑ j : V, T.adjMatrix ℝ i j * u j))]
      have hA : (∑ i ∈ I, u i * (∑ j : V, T.adjMatrix ℝ i j * u j)) = β * ((d : ℝ) * s) := by
        have h1 : ∀ i ∈ I, u i * (∑ j : V, T.adjMatrix ℝ i j * u j) =
            β * ∑ j ∈ Iᶜ, T.adjMatrix ℝ i j := by
          intro i hi
          rw [show u i = 1 by simp [u, hi], one_mul,
            ← Finset.sum_add_sum_compl I (fun j => T.adjMatrix ℝ i j * u j)]
          have hz : (∑ j ∈ I, T.adjMatrix ℝ i j * u j) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              rw [adjMatrix_apply_real, if_neg (hI i hi j hj), zero_mul]
          have hc : (∑ j ∈ Iᶜ, T.adjMatrix ℝ i j * u j) = β * ∑ j ∈ Iᶜ, T.adjMatrix ℝ i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [show u j = β by simp [u, Finset.mem_compl.mp hj], mul_comm]
          rw [hz, zero_add, hc]
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hI_Ic]
      have hB : (∑ i ∈ Iᶜ, u i * (∑ j : V, T.adjMatrix ℝ i j * u j)) =
          β * ((d : ℝ) * s) + β ^ 2 * ((d : ℝ) * n - 2 * ((d : ℝ) * s)) := by
        have h1 : ∀ i ∈ Iᶜ, u i * (∑ j : V, T.adjMatrix ℝ i j * u j) =
            β * (∑ j ∈ I, T.adjMatrix ℝ i j) + β ^ 2 * (∑ j ∈ Iᶜ, T.adjMatrix ℝ i j) := by
          intro i hi
          rw [show u i = β by simp [u, Finset.mem_compl.mp hi],
            ← Finset.sum_add_sum_compl I (fun j => T.adjMatrix ℝ i j * u j)]
          have hc1 : (∑ j ∈ I, T.adjMatrix ℝ i j * u j) = ∑ j ∈ I, T.adjMatrix ℝ i j :=
            Finset.sum_congr rfl fun j hj => by rw [show u j = 1 by simp [u, hj], mul_one]
          have hc2 : (∑ j ∈ Iᶜ, T.adjMatrix ℝ i j * u j) = β * ∑ j ∈ Iᶜ, T.adjMatrix ℝ i j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [show u j = β by simp [u, Finset.mem_compl.mp hj], mul_comm]
          rw [hc1, hc2]; ring
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hIc_I, hIc_Ic]
      rw [hA, hB]; ring
    rw [hquad]
    dsimp only [β, n, s] at hns_pos ⊢
    field_simp [hns_pos.ne']
    ring

private lemma fractional_of_indep_le_27_1024 {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ} (hreg : T.IsRegularOfDegree d)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y)
    (hlt : 2 * I.card < Fintype.card V)
    (hcond : 128 * d * (Fintype.card V - 2 * I.card) ≤ 27 * (Fintype.card V - I.card) ^ 2) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤
        (27 / 1024 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨u, hu_b, hu_sum, hu_eq⟩ := fractional_of_indep T hreg I hI hlt
  refine ⟨u, hu_b, hu_sum, ?_⟩
  rw [hu_eq]
  have hns_pos : (0 : ℝ) < (Fintype.card V : ℝ) - (I.card : ℝ) := by
    have : I.card < Fintype.card V := by omega
    have hR : (I.card : ℝ) < (Fintype.card V : ℝ) := Nat.cast_lt.mpr this
    linarith
  have hcondR : (128 : ℝ) * (d : ℝ) * ((Fintype.card V : ℝ) - 2 * (I.card : ℝ)) ≤
      27 * ((Fintype.card V : ℝ) - (I.card : ℝ)) ^ 2 := by
    have h1 : 2 * I.card ≤ Fintype.card V := by omega
    have h2 : I.card ≤ Fintype.card V := by omega
    have hc : ((128 * d * (Fintype.card V - 2 * I.card) : ℕ) : ℝ) ≤
        ((27 * (Fintype.card V - I.card) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hcond
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2] at hc
    exact hc
  have hfrac : (d : ℝ) * ((Fintype.card V : ℝ) - 2 * (I.card : ℝ)) /
      (8 * ((Fintype.card V : ℝ) - (I.card : ℝ)) ^ 2) ≤ 27 / 1024 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)

private lemma sparse_half_of_13d_le_3n {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {d : ℕ}
    (htf : T.CliqueFree 3) (hreg : T.IsRegularOfDegree d) (hnc : ¬ T.Colorable 2)
    (h13 : 13 * d ≤ 3 * Fintype.card V) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤
        (27 / 1024 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  obtain ⟨v₀, _, _⟩ := exists_edge_of_not_colorable_two hnc
  let I : Finset V := T.neighborFinset v₀
  have hI_card : I.card = d := hreg v₀
  have hI_indep : ∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y := neighborFinset_indep htf v₀
  have hlt : 2 * I.card < Fintype.card V := by
    have hn_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
    omega
  refine fractional_of_indep_le_27_1024 T hreg I hI_indep hlt ?_
  rw [hI_card]
  have h1 : 2 * d ≤ Fintype.card V := by omega
  have h2 : d ≤ Fintype.card V := by omega
  zify [h1, h2]
  have h13Z : (13 : ℤ) * (d : ℤ) ≤ 3 * (Fintype.card V : ℤ) := by exact_mod_cast h13
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := Nat.cast_nonneg _
  have hn0 : (0 : ℤ) ≤ (Fintype.card V : ℤ) := Nat.cast_nonneg _
  nlinarith

-- ============================================================================
-- Section 3: Complete unconditional 1/50 sparse-half theorem for C₅-homomorphic graphs
-- ============================================================================

private lemma fractional_of_c5_hom {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj]
    (hn : 0 < Fintype.card V)
    (φ : V → ZMod 5) (hφ : ∀ x y : V, T.Adj x y → φ x - φ y = 1 ∨ φ x - φ y = 4) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤
        (1 / 50 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
  let P : ZMod 5 → Finset V := fun k => Finset.univ.filter (fun v => φ v = k)
  let c : ZMod 5 → ℕ := fun k => (P k).card
  have hdisj : ∀ a b : ZMod 5, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hab
    rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
  have hsum_c : (∑ k : ZMod 5, c k) = Fintype.card V := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (ZMod 5))) (f := φ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    exact hpart.symm
  have hindep_pair : ∀ k : ZMod 5, ∀ x ∈ P k ∪ P (k + 2), ∀ y ∈ P k ∪ P (k + 2), ¬ T.Adj x y := by
    intro k x hx y hy hxy
    have hdiff := hφ x y hxy
    have hfx : φ x = k ∨ φ x = k + 2 := by
      rcases Finset.mem_union.mp hx with h | h
      · exact Or.inl (Finset.mem_filter.mp h).2
      · exact Or.inr (Finset.mem_filter.mp h).2
    have hfy : φ y = k ∨ φ y = k + 2 := by
      rcases Finset.mem_union.mp hy with h | h
      · exact Or.inl (Finset.mem_filter.mp h).2
      · exact Or.inr (Finset.mem_filter.mp h).2
    have hdec : ∀ (k : ZMod 5),
        ¬ (k - k = 1 ∨ k - k = 4) ∧
        ¬ (k - (k + 2) = 1 ∨ k - (k + 2) = 4) ∧
        ¬ ((k + 2) - k = 1 ∨ (k + 2) - k = 4) ∧
        ¬ ((k + 2) - (k + 2) = 1 ∨ (k + 2) - (k + 2) = 4) := by decide
    rcases hfx with hfx | hfx <;> rcases hfy with hfy | hfy <;> rw [hfx, hfy] at hdiff
    · exact (hdec k).1 hdiff
    · exact (hdec k).2.1 hdiff
    · exact (hdec k).2.2.1 hdiff
    · exact (hdec k).2.2.2 hdiff
  have hmax_ex : ∃ k₀ : ZMod 5, ∀ k : ZMod 5, c k + c (k + 2) ≤ c k₀ + c (k₀ + 2) := by
    obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod 5))
      (fun k => c k + c (k + 2)) ⟨0, Finset.mem_univ 0⟩
    exact ⟨k₀, fun k => hk₀ k (Finset.mem_univ k)⟩
  obtain ⟨k₀, hk₀⟩ := hmax_ex
  let s : ℕ := c k₀ + c (k₀ + 2)
  have h5s : 2 * Fintype.card V ≤ 5 * s := by
    have hsum2 : (∑ k : ZMod 5, (c k + c (k + 2))) = 2 * Fintype.card V := by
      rw [Finset.sum_add_distrib, hsum_c]
      have hshift : (∑ k : ZMod 5, c (k + 2)) = ∑ k : ZMod 5, c k :=
        Fintype.sum_equiv (Equiv.addRight (2 : ZMod 5)) _ _ (fun _ => rfl)
      rw [hshift, hsum_c]; ring
    have hle : (∑ k : ZMod 5, (c k + c (k + 2))) ≤ ∑ _k : ZMod 5, s :=
      Finset.sum_le_sum fun k _ => hk₀ k
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hle
    omega
  by_cases hbig : Fintype.card V ≤ 2 * s
  · have hne02 : k₀ ≠ k₀ + 2 := (by decide : ∀ k : ZMod 5, k ≠ k + 2) k₀
    have hcard_U : (P k₀ ∪ P (k₀ + 2)).card = s := by
      rw [Finset.card_union_of_disjoint (hdisj k₀ (k₀ + 2) hne02)]
    obtain ⟨u, hu_b, hu_sum, hu_zero⟩ := fractional_zero_of_large_indep T hn
      (P k₀ ∪ P (k₀ + 2)) (hindep_pair k₀) (by rw [hcard_U]; exact hbig)
    exact ⟨u, hu_b, hu_sum, by rw [hu_zero]; positivity⟩
  · -- 2 * s < n: pick the smaller of c k₀ and c (k₀ + 2), and place remaining mass δ = n/2 - s
    -- on the adjacent part outside {k₀, k₀ + 2} that touches ONLY that smaller part.
    have hsum5 : c k₀ + c (k₀ + 1) + c (k₀ + 2) + c (k₀ + 3) + c (k₀ + 4) = Fintype.card V := by
      have hbi : (∑ i : ZMod 5, c (k₀ + i)) = Fintype.card V := by
        have := Fintype.sum_equiv (Equiv.addLeft k₀) (fun i => c (k₀ + i)) (fun i => c i) (fun _ => rfl)
        rw [this, hsum_c]
      rw [← hbi]
      have h5 : (∑ i : ZMod 5, c (k₀ + i)) =
          c (k₀ + 0) + c (k₀ + 1) + c (k₀ + 2) + c (k₀ + 3) + c (k₀ + 4) := by
        have huniv : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by decide
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ring
      simpa [add_zero] using h5.symm
    -- Helper: given a, b, r ∈ ZMod 5 with (a, b) non-adjacent, r adjacent ONLY to a among {a, b},
    -- c a + c b = s, 2 * c a ≤ s, and n - 2 * s ≤ c r, build u with cost ≤ n² / 50.
    have hbuild : ∀ (a b r : ZMod 5),
        a ≠ b → a ≠ r → b ≠ r →
        (∀ x ∈ P a ∪ P b, ∀ y ∈ P a ∪ P b, ¬ T.Adj x y) →
        (∀ x ∈ P b, ∀ y ∈ P r, ¬ T.Adj x y) →
        (∀ x ∈ P r, ∀ y ∈ P r, ¬ T.Adj x y) →
        c a + c b = s → 2 * c a ≤ s → Fintype.card V - 2 * s ≤ c r →
        ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
          (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
          (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤
            (1 / 50 : ℝ) * (Fintype.card V : ℝ) ^ 2 := by
      intro a b r hab har hbr hab_ind hbr_no hrr_no hcab hca_half hcr_ge
      let nR : ℝ := (Fintype.card V : ℝ)
      let sR : ℝ := (s : ℝ)
      let δ : ℝ := nR / 2 - sR
      have hδ_pos : 0 < δ := by
        dsimp only [δ, nR, sR]
        have : (2 * s : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (not_le.mp hbig)
        linarith
      have hcr_gt : δ < (c r : ℝ) := by
        have h1 : (Fintype.card V : ℝ) - 2 * (s : ℝ) ≤ (c r : ℝ) := by
          have hle : 2 * s ≤ Fintype.card V := by omega
          have hcast : ((Fintype.card V - 2 * s : ℕ) : ℝ) ≤ (c r : ℝ) := Nat.cast_le.mpr hcr_ge
          rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat] at hcast
          exact hcast
        dsimp only [δ, nR, sR] at hδ_pos ⊢
        linarith
      have hcr_pos : (0 : ℝ) < (c r : ℝ) := lt_trans hδ_pos hcr_gt
      let α : ℝ := δ / (c r : ℝ)
      have hα0 : 0 ≤ α := div_nonneg hδ_pos.le hcr_pos.le
      have hα1 : α ≤ 1 := (div_le_one hcr_pos).mpr hcr_gt.le
      let u : V → ℝ := fun v =>
        if v ∈ P a ∪ P b then 1 else if v ∈ P r then α else 0
      have hu_b : ∀ v, 0 ≤ u v ∧ u v ≤ 1 := by
        intro v; dsimp only [u]; split_ifs <;>
          first | exact ⟨zero_le_one, le_rfl⟩ | exact ⟨hα0, hα1⟩ | exact ⟨le_rfl, zero_le_one⟩
      have hdisj_ab_r : Disjoint (P a ∪ P b) (P r) :=
        Finset.disjoint_union_left.mpr ⟨hdisj a r har, hdisj b r hbr⟩
      have hu_sum : (∑ v : V, u v) = nR / 2 := by
        have h1 : (∑ v : V, u v) =
            (∑ v ∈ P a ∪ P b, (1 : ℝ)) + ∑ v ∈ P r, α := by
          have hsupp : ∀ v : V, u v = (if v ∈ P a ∪ P b then (1 : ℝ) else 0) +
              (if v ∈ P r then α else 0) := by
            intro v
            dsimp only [u]
            by_cases h1 : v ∈ P a ∪ P b
            · have h2 : v ∉ P r := Finset.disjoint_left.mp hdisj_ab_r h1
              simp [h1, h2]
            · simp [h1]
          simp_rw [hsupp, Finset.sum_add_distrib, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [h1, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
          Finset.card_union_of_disjoint (hdisj a b hab)]
        push_cast
        change ((c a : ℝ) + (c b : ℝ)) + (c r : ℝ) * (δ / (c r : ℝ)) = nR / 2
        have hcabR : (c a : ℝ) + (c b : ℝ) = sR := by dsimp only [sR]; exact_mod_cast hcab
        rw [hcabR, mul_div_cancel₀ _ hcr_pos.ne']
        dsimp only [δ]; ring
      have hu_quad : (∑ i : V, u i * (∑ j : V, T.adjMatrix ℝ i j * u j)) / 2 ≤
          (1 / 50 : ℝ) * nR ^ 2 := by
        -- Every nonzero term u i * A i j * u j has (i ∈ P a, j ∈ P r) or (i ∈ P r, j ∈ P a),
        -- and has value ≤ α.
        have hterm_le : ∀ i j : V,
            u i * (T.adjMatrix ℝ i j * u j) ≤
              (if i ∈ P a ∧ j ∈ P r then α else 0) + (if i ∈ P r ∧ j ∈ P a then α else 0) := by
          intro i j
          rw [adjMatrix_apply_real]
          by_cases hadj : T.Adj i j
          · simp only [hadj, ↓reduceIte, one_mul]
            by_cases hiab : i ∈ P a ∪ P b
            · by_cases hjab : j ∈ P a ∪ P b
              · exact absurd hadj (hab_ind i hiab j hjab)
              · by_cases hjr : j ∈ P r
                · have hia : i ∈ P a := by
                    rcases Finset.mem_union.mp hiab with ha | hb
                    · exact ha
                    · exact absurd hadj (hbr_no i hb j hjr)
                  have hjr' : j ∉ P a := Finset.disjoint_right.mp (hdisj a r har) hjr
                  have hir' : i ∉ P r := Finset.disjoint_left.mp (hdisj a r har) hia
                  have hui : u i = 1 := by dsimp only [u]; rw [if_pos hiab]
                  have huj : u j = α := by dsimp only [u]; rw [if_neg hjab, if_pos hjr]
                  rw [hui, huj]; simp [hia, hjr, hir', hjr']
                · have hui : u i = 1 := by dsimp only [u]; rw [if_pos hiab]
                  have huj : u j = 0 := by dsimp only [u]; rw [if_neg hjab, if_neg hjr]
                  rw [hui, huj, mul_zero]
                  split_ifs <;> linarith [hα0]
            · by_cases hir : i ∈ P r
              · by_cases hjab : j ∈ P a ∪ P b
                · have hja : j ∈ P a := by
                    rcases Finset.mem_union.mp hjab with ha | hb
                    · exact ha
                    · exact absurd hadj.symm (hbr_no j hb i hir)
                  have hia' : i ∉ P a := Finset.disjoint_right.mp (hdisj a r har) hir
                  have hjr' : j ∉ P r := Finset.disjoint_left.mp (hdisj a r har) hja
                  have hui : u i = α := by dsimp only [u]; rw [if_neg hiab, if_pos hir]
                  have huj : u j = 1 := by dsimp only [u]; rw [if_pos hjab]
                  rw [hui, huj]; simp [hir, hja, hia', hjr']
                · by_cases hjr : j ∈ P r
                  · exact absurd hadj (hrr_no i hir j hjr)
                  · have hui : u i = α := by dsimp only [u]; rw [if_neg hiab, if_pos hir]
                    have huj : u j = 0 := by dsimp only [u]; rw [if_neg hjab, if_neg hjr]
                    rw [hui, huj, mul_zero]
                    split_ifs <;> linarith [hα0]
              · have hui : u i = 0 := by dsimp only [u]; rw [if_neg hiab, if_neg hir]
                rw [hui, zero_mul]
                split_ifs <;> linarith [hα0]
          · simp only [hadj, ↓reduceIte, zero_mul, mul_zero]
            split_ifs <;> linarith [hα0]
        have hsum_le : (∑ i : V, u i * (∑ j : V, T.adjMatrix ℝ i j * u j)) ≤
            2 * ((c a : ℝ) * (c r : ℝ) * α) := by
          calc ∑ i : V, u i * (∑ j : V, T.adjMatrix ℝ i j * u j)
              = ∑ i : V, ∑ j : V, u i * (T.adjMatrix ℝ i j * u j) := by
                  congr 1; funext i; rw [Finset.mul_sum]
            _ ≤ ∑ i : V, ∑ j : V,
                  ((if i ∈ P a ∧ j ∈ P r then α else 0) + (if i ∈ P r ∧ j ∈ P a then α else 0)) :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
            _ = (∑ i : V, ∑ j : V, if i ∈ P a ∧ j ∈ P r then α else 0) +
                (∑ i : V, ∑ j : V, if i ∈ P r ∧ j ∈ P a then α else 0) := by
                  simp only [Finset.sum_add_distrib]
            _ = (c a : ℝ) * (c r : ℝ) * α + (c r : ℝ) * (c a : ℝ) * α := by
                  congr 1
                  · have h1 : ∀ i : V, (∑ j : V, if i ∈ P a ∧ j ∈ P r then α else 0) =
                        if i ∈ P a then (c r : ℝ) * α else 0 := by
                      intro i
                      by_cases hi : i ∈ P a
                      · simp [hi, c]
                      · simp [hi]
                    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_filter,
                      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
                    ring
                  · have h1 : ∀ i : V, (∑ j : V, if i ∈ P r ∧ j ∈ P a then α else 0) =
                        if i ∈ P r then (c a : ℝ) * α else 0 := by
                      intro i
                      by_cases hi : i ∈ P r
                      · simp [hi, c]
                      · simp [hi]
                    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_filter,
                      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
                    ring
            _ = 2 * ((c a : ℝ) * (c r : ℝ) * α) := by ring
        have hcancel : (c a : ℝ) * (c r : ℝ) * α = (c a : ℝ) * δ := by
          dsimp only [α]; field_simp [hcr_pos.ne']
        have hcaR : (c a : ℝ) ≤ sR / 2 := by
          have : (2 * c a : ℝ) ≤ sR := by dsimp only [sR]; exact_mod_cast hca_half
          linarith
        have h5sR : 2 * nR ≤ 5 * sR := by dsimp only [nR, sR]; exact_mod_cast h5s
        have hfinal : (c a : ℝ) * δ ≤ (1 / 50 : ℝ) * nR ^ 2 := by
          have h1 : (c a : ℝ) * δ ≤ (sR / 2) * δ := mul_le_mul_of_nonneg_right hcaR hδ_pos.le
          have h2 : (sR / 2) * δ ≤ (1 / 50 : ℝ) * nR ^ 2 := by
            dsimp only [δ]
            have hfac : (1 / 50 : ℝ) * nR ^ 2 - (sR / 2) * (nR / 2 - sR) =
                (5 * sR - 2 * nR) * (10 * sR - nR) / 100 := by ring
            have hpos1 : 0 ≤ 5 * sR - 2 * nR := by linarith
            have hpos2 : 0 ≤ 10 * sR - nR := by linarith [show (0 : ℝ) ≤ nR from Nat.cast_nonneg _]
            nlinarith
          linarith
        linarith
      exact ⟨u, hu_b, hu_sum, hu_quad⟩
    by_cases hle : c k₀ ≤ c (k₀ + 2)
    · -- Use r = k₀ + 4 (= k₀ - 1), which is adjacent only to k₀ among {k₀, k₀ + 2}
      have hcr : Fintype.card V - 2 * s ≤ c (k₀ + 4) := by
        have h13 : c (k₀ + 1) + c (k₀ + 3) ≤ s := by
          have h := hk₀ (k₀ + 1)
          have heq : k₀ + 1 + 2 = k₀ + 3 := by ring
          rwa [heq] at h
        omega
      refine hbuild k₀ (k₀ + 2) (k₀ + 4)
        ((by decide : ∀ k : ZMod 5, k ≠ k + 2) k₀)
        ((by decide : ∀ k : ZMod 5, k ≠ k + 4) k₀)
        ((by decide : ∀ k : ZMod 5, k + 2 ≠ k + 4) k₀)
        (hindep_pair k₀) ?_ ?_ rfl (by omega) hcr
      · intro x hx y hy hxy
        have hdiff := hφ x y hxy
        rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at hdiff
        exact ((by decide : ∀ k : ZMod 5, ¬ ((k + 2) - (k + 4) = 1 ∨ (k + 2) - (k + 4) = 4)) k₀) hdiff
      · intro x hx y hy hxy
        have hdiff := hφ x y hxy
        rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at hdiff
        exact ((by decide : ∀ k : ZMod 5, ¬ ((k + 4) - (k + 4) = 1 ∨ (k + 4) - (k + 4) = 4)) k₀) hdiff
    · -- Use r = k₀ + 3, which is adjacent only to k₀ + 2 among {k₀ + 2, k₀}
      have hcr : Fintype.card V - 2 * s ≤ c (k₀ + 3) := by
        have h41 : c (k₀ + 4) + c (k₀ + 1) ≤ s := by
          have h := hk₀ (k₀ + 4)
          have heq : k₀ + 4 + 2 = k₀ + 1 := (by decide : ∀ k : ZMod 5, k + 4 + 2 = k + 1) k₀
          rwa [heq] at h
        omega
      refine hbuild (k₀ + 2) k₀ (k₀ + 3)
        ((by decide : ∀ k : ZMod 5, k + 2 ≠ k) k₀)
        ((by decide : ∀ k : ZMod 5, k + 2 ≠ k + 3) k₀)
        ((by decide : ∀ k : ZMod 5, k ≠ k + 3) k₀)
        (by
          intro x hx y hy
          exact hindep_pair k₀ x (by rwa [Finset.union_comm] at hx) y
            (by rwa [Finset.union_comm] at hy))
        ?_ ?_ (by omega) (by omega) hcr
      · intro x hx y hy hxy
        have hdiff := hφ x y hxy
        rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at hdiff
        exact ((by decide : ∀ k : ZMod 5, ¬ (k - (k + 3) = 1 ∨ k - (k + 3) = 4)) k₀) hdiff
      · intro x hx y hy hxy
        have hdiff := hφ x y hxy
        rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2] at hdiff
        exact ((by decide : ∀ k : ZMod 5, ¬ ((k + 3) - (k + 3) = 1 ∨ (k + 3) - (k + 3) = 4)) k₀) hdiff

-- ============================================================================
-- Section 4: Clean non-strengthening split (H1: BMRS non-C₅, H2: narrow Razborov)
-- ============================================================================

/-- BMRS non-`C₅`-homomorphic dense regime (`10 * |V| < 29 * d`, `5 * d ≤ 2 * |V|`,
not homomorphic to `C₅`, and no independent set of size `≥ |V| / 2`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (d : ℕ),
    T.CliqueFree 3 → T.IsRegularOfDegree d → ¬ T.Colorable 2 →
    10 * Fintype.card V < 29 * d → 5 * d ≤ 2 * Fintype.card V →
    (¬ ∃ φ : V → ZMod 5, ∀ x y : V, T.Adj x y → φ x - φ y = 1 ∨ φ x - φ y = 4) →
    (¬ ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ Fintype.card V ≤ 2 * I.card) →
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤
        (1 / 50 : ℝ) * (Fintype.card V : ℝ) ^ 2

/-- Narrow Razborov regime (`3 * |V| < 13 * d` and `29 * d ≤ 10 * |V|`, with no independent set
closing `27 / 1024` via exact neighborhood/independent-set fractional weighting). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj] (d : ℕ),
    T.CliqueFree 3 → T.IsRegularOfDegree d → ¬ T.Colorable 2 →
    29 * d ≤ 10 * Fintype.card V → 3 * Fintype.card V < 13 * d →
    (¬ ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ Fintype.card V ≤ 2 * I.card) →
    (¬ ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧
      2 * I.card < Fintype.card V ∧
      128 * d * (Fintype.card V - 2 * I.card) ≤ 27 * (Fintype.card V - I.card) ^ 2) →
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ) / 2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j)) / 2 ≤
        (27 / 1024 : ℝ) * (Fintype.card V : ℝ) ^ 2

-- ============================================================================
-- Section 5: Main assembly
-- ============================================================================

theorem main : H1 → H2 → OMA.R_arxiv_2611_07082_R2.H1 := by
  intro h1 h2 V _ _ T _ d htf hreg hnc
  have haes : 5 * d ≤ 2 * Fintype.card V := andrasfai_erdos_sos T d htf hreg hnc
  refine ⟨haes, ?_⟩
  obtain ⟨v₀, _, _⟩ := exists_edge_of_not_colorable_two hnc
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  split_ifs with hdense
  · by_cases hc5 : ∃ φ : V → ZMod 5, ∀ x y : V, T.Adj x y → φ x - φ y = 1 ∨ φ x - φ y = 4
    · obtain ⟨φ, hφ⟩ := hc5
      exact fractional_of_c5_hom T hn φ hφ
    · by_cases hind : ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ Fintype.card V ≤ 2 * I.card
      · obtain ⟨I, hI, hsize⟩ := hind
        obtain ⟨u, hu_b, hu_sum, hu_zero⟩ := fractional_zero_of_large_indep T hn I hI hsize
        exact ⟨u, hu_b, hu_sum, by rw [hu_zero]; positivity⟩
      · exact h1 V T d htf hreg hnc hdense haes hc5 hind
  · have hle29 : 29 * d ≤ 10 * Fintype.card V := Nat.le_of_not_lt hdense
    by_cases h13 : 13 * d ≤ 3 * Fintype.card V
    · exact sparse_half_of_13d_le_3n T htf hreg hnc h13
    · by_cases hind : ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧ Fintype.card V ≤ 2 * I.card
      · obtain ⟨I, hI, hsize⟩ := hind
        obtain ⟨u, hu_b, hu_sum, hu_zero⟩ := fractional_zero_of_large_indep T hn I hI hsize
        exact ⟨u, hu_b, hu_sum, by rw [hu_zero]; positivity⟩
      · by_cases hind2 : ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ T.Adj x y) ∧
            2 * I.card < Fintype.card V ∧
            128 * d * (Fintype.card V - 2 * I.card) ≤ 27 * (Fintype.card V - I.card) ^ 2
        · obtain ⟨I, hI, hlt, hcond⟩ := hind2
          exact fractional_of_indep_le_27_1024 T hreg I hI hlt hcond
        · exact h2 V T d htf hreg hnc hle29 (Nat.lt_of_not_ge h13) hind hind2

end OMA.R_arxiv_2611_07082_R2_H1_R2
