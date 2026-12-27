import OMAStatements.S_opg_cores_of_strongly_regular_graphs
import Mathlib

-- Problem: Cores of strongly regular graphs
-- Credit: @xor2k
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f2c5c25c18e94d826088e25085d037635ffd0b21/proofs/opg-cores-of-strongly-regular-graphs.lean (via LTS Wiki)
-- David E. Roberson, Homomorphisms of Strongly Regular Graphs, arXiv:1601.00969.
-- We extend the previous formalization to two primitive graphs of the same
-- parameters. Their least-eigenvalue projectors agree on the diagonal and
-- on edges after pullback. Positivity then identifies their eigenspaces
-- in the direction required by the second-neighbourhood argument.

open OMA.S_opg_cores_of_strongly_regular_graphs
open scoped BigOperators

namespace OPGCoresSRG

/-! ### Coloring/Clique Helper & Basic SRG Counting -/

private lemma chromaticNumber_eq_cliqueNum_of_clique_coloring
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsClique (S : Set V))
    (c : V → S) (hc : ∀ {u v : V}, G.Adj u v → c u ≠ c v) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  have hle1 : (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := G.cliqueNum_le_chromaticNumber
  have hle2 : S.card ≤ G.cliqueNum := hS.card_le_cliqueNum
  have hcol : G.Colorable S.card := by
    let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    exact ⟨SimpleGraph.Coloring.mk (fun v => e (c v)) fun h => by
      intro heq
      exact hc h (e.injective heq)⟩
  have hle3 : G.chromaticNumber ≤ (S.card : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
  exact le_antisymm (hle3.trans (Nat.cast_le.mpr hle2)) hle1

private lemma commonNeighbors_card_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) =
      (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w).card := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine Equiv.subtypeEquivRight fun w => ?_
  simp [SimpleGraph.mem_commonNeighbors]

private lemma degree_eq_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u : V) :
    G.degree u = (Finset.univ.filter fun w : V => G.Adj u w).card := by
  rw [← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma srg_double_count {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hn : 1 ≤ n) :
    ℓ + 1 ≤ k ∨ k = 0 := by
  by_cases hk : k = 0
  · exact Or.inr hk
  · left
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
    obtain ⟨u⟩ := hne
    have hdeg : (Finset.univ.filter fun w : V => G.Adj u w).card = k := by
      rw [← degree_eq_filter, h.regular u]
    have hpos : 0 < (Finset.univ.filter fun w : V => G.Adj u w).card := by omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hv
    have huv : G.Adj u v := hv.2
    have hsub : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) ⊂
        (Finset.univ.filter fun w : V => G.Adj u w) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact hw.1
      · intro heq
        have hv1 : v ∈ Finset.univ.filter fun w : V => G.Adj u w := by simp [huv]
        rw [← heq] at hv1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1
        exact G.loopless.irrefl v hv1.2
    have hlt := Finset.card_lt_card hsub
    rw [← commonNeighbors_card_eq_filter, h.of_adj u v huv, hdeg] at hlt
    omega

private lemma srg_param_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    k * (k - 1 - ℓ) = (n - 1 - k) * μ ∧ μ ≤ k ∧ ℓ + 1 ≤ k := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
  obtain ⟨u⟩ := hne
  have hℓ : ℓ + 1 ≤ k := by
    rcases srg_double_count h (by omega) with h1 | h0
    · exact h1
    · omega
  have hparam := h.param_eq G (by omega : 0 < n)
  rw [show k-ℓ-1 = k-1-ℓ by omega,show n-k-1 = n-1-k by omega] at hparam
  have hm : 0 < Gᶜ.degree u := by rw [h.compl_is_regular u]; omega
  obtain ⟨v,ha⟩ := (Gᶜ.degree_pos_iff_exists_adj u).mp hm
  rw [SimpleGraph.compl_adj] at ha
  have hs : (Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w) ⊆
      Finset.univ.filter fun w => G.Adj u w := fun w hw =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2.1⟩
  have hc := Finset.card_le_card hs
  rw [← commonNeighbors_card_eq_filter,h.of_not_adj ha.1 ha.2,← degree_eq_filter,
    h.regular u] at hc
  exact ⟨hparam,hc,hℓ⟩

/-! ### Imprimitive SRG Cases -/

private lemma srg_imprimitive_mu_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ : ℕ}
    (h : G.IsSRGWith n k ℓ 0) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
  obtain ⟨u0⟩ := hne
  -- Relation R u v := u = v ∨ G.Adj u v is an equivalence relation
  have htrans : ∀ a b c : V, (a = b ∨ G.Adj a b) → (b = c ∨ G.Adj b c) → (a = c ∨ G.Adj a c) := by
    intro a b c hab hbc
    rcases hab with rfl | hab
    · exact hbc
    · rcases hbc with rfl | hbc
      · exact Or.inr hab
      · by_cases hac : a = c
        · exact Or.inl hac
        · right
          by_contra hnadj
          have h0 := h.of_not_adj hac hnadj
          rw [commonNeighbors_card_eq_filter] at h0
          have hmem : b ∈ Finset.univ.filter fun w : V => G.Adj a w ∧ G.Adj c w := by
            simp [hab, hbc.symm]
          have hpos : 0 < (Finset.univ.filter fun w : V => G.Adj a w ∧ G.Adj c w).card :=
            Finset.card_pos.mpr ⟨b, hmem⟩
          omega
  let R : Setoid V :=
    { r := fun a b => a = b ∨ G.Adj a b
      iseqv := ⟨fun a => Or.inl rfl,
        fun hab => hab.elim (fun heq => Or.inl heq.symm) (fun hadj => Or.inr hadj.symm),
        fun hab hbc => htrans _ _ _ hab hbc⟩ }
  -- Every equivalence class C(u) has card k + 1 and is a clique
  let cls : V → Finset V := fun u => Finset.univ.filter fun v => u = v ∨ G.Adj u v
  have hcls_card : ∀ u : V, (cls u).card = k + 1 := by
    intro u
    have hsplit : cls u = {u} ∪ Finset.univ.filter fun v => G.Adj u v := by
      ext v; simp [cls, eq_comm]
    have hdisj : Disjoint ({u} : Finset V) (Finset.univ.filter fun v => G.Adj u v) := by
      simp
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      ← degree_eq_filter, h.regular u]
    omega
  have hcls_clique : ∀ u : V, G.IsClique ((cls u : Finset V) : Set V) := by
    intro u a ha b hb hab
    simp only [Finset.mem_coe, cls, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hr := R.iseqv.trans (R.iseqv.symm ha) hb
    exact hr.resolve_left hab
  -- Color each equivalence class independently into Fin (k + 1)
  have hle1 : (G.cliqueNum : ℕ∞) ≤ G.chromaticNumber := G.cliqueNum_le_chromaticNumber
  have hle2 : k + 1 ≤ G.cliqueNum := by
    have := (hcls_clique u0).card_le_cliqueNum
    rwa [hcls_card u0] at this
  let rep : V → V := fun v => Quotient.out (Quotient.mk R v)
  have hrep_rel : ∀ v : V, R.r (rep v) v := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk R v))
  have hrep_eq : ∀ u v : V, R.r u v → rep u = rep v := by
    intro u v huv
    simp only [rep, Quotient.sound huv]
  let eCls : ∀ u : V, cls u ≃ Fin (k + 1) := fun u =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcls_card u])
  let col : V → Fin (k + 1) := fun v =>
    eCls (rep v) ⟨v, by simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]; exact hrep_rel v⟩
  have hcol_valid : ∀ {a b : V}, G.Adj a b → col a ≠ col b := by
    intro a b hab heq
    have hr : R.r a b := Or.inr hab
    have hreq : rep a = rep b := hrep_eq a b hr
    have hcol_eq : ∀ {u1 u2 : V} (_ : u1 = u2) (x : cls u1) (y : cls u2),
        eCls u1 x = eCls u2 y → x.val = y.val := by
      rintro u1 _ rfl x y hxy
      exact congr_arg Subtype.val ((eCls u1).injective hxy)
    exact hab.ne (hcol_eq hreq _ _ heq)
  have hcol : G.Colorable (k + 1) := ⟨SimpleGraph.Coloring.mk col hcol_valid⟩
  have hle3 : G.chromaticNumber ≤ ((k + 1 : ℕ) : ℕ∞) :=
    SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol
  exact le_antisymm (hle3.trans (Nat.cast_le.mpr hle2)) hle1

private lemma srg_imprimitive_mu_eq_k {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ : ℕ}
    (h : G.IsSRGWith n k ℓ k) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  have hneigh_eq : ∀ u v : V, ¬ G.Adj u v →
      (Finset.univ.filter fun w : V => G.Adj u w) =
      (Finset.univ.filter fun w : V => G.Adj v w) := by
    intro u v hnadj
    by_cases huv : u = v
    · subst huv; rfl
    · have hcom := h.of_not_adj huv hnadj
      rw [commonNeighbors_card_eq_filter] at hcom
      have hsub1 : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) ⊆
          (Finset.univ.filter fun w : V => G.Adj u w) := fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.1
      have hsub2 : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) ⊆
          (Finset.univ.filter fun w : V => G.Adj v w) := fun w hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hw.2
      have h1 : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) =
          (Finset.univ.filter fun w : V => G.Adj u w) :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [hcom, ← degree_eq_filter, h.regular u])
      have h2 : (Finset.univ.filter fun w : V => G.Adj u w ∧ G.Adj v w) =
          (Finset.univ.filter fun w : V => G.Adj v w) :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [hcom, ← degree_eq_filter, h.regular v])
      rw [← h1, h2]
  let R : Setoid V :=
    { r := fun u v => ¬ G.Adj u v
      iseqv := ⟨fun u => G.loopless.irrefl u,
        fun hab hba => hab hba.symm,
        by
          intro x y z hab hbc hac
          have heq := hneigh_eq x y hab
          have hc1 : z ∈ Finset.univ.filter fun w : V => G.Adj x w := by simp [hac]
          rw [heq] at hc1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc1
          exact hbc hc1⟩ }
  let Q := Quotient R
  let S : Finset V := Finset.univ.image (fun v : V => Quotient.out (Quotient.mk R v))
  have hS_clique : G.IsClique (S : Set V) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    by_contra hnadj
    have hq : Quotient.mk R (Quotient.out (Quotient.mk R u)) =
        Quotient.mk R (Quotient.out (Quotient.mk R v)) := Quotient.sound hnadj
    rw [Quotient.out_eq, Quotient.out_eq] at hq
    exact hab (congr_arg Quotient.out hq)
  let c : V → S := fun v =>
    ⟨Quotient.out (Quotient.mk R v), Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩
  refine chromaticNumber_eq_cliqueNum_of_clique_coloring hS_clique c ?_
  intro u v huv heq
  have hval : Quotient.out (Quotient.mk R u) = Quotient.out (Quotient.mk R v) :=
    congr_arg Subtype.val heq
  have hq : Quotient.mk R u = Quotient.mk R v := by
    rw [← Quotient.out_eq (Quotient.mk R u), ← Quotient.out_eq (Quotient.mk R v), hval]
  exact Quotient.exact hq huv

/-! ### Lemma 2.1 (Second Neighborhood Connectivity in Primitive SRGs) -/

private lemma second_neighborhood_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n)
    (u : V) (X Y : Finset V)
    (hX_sub : X ⊆ Finset.univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w)
    (hY_sub : Y ⊆ Finset.univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w)
    (hcov : ∀ w : V, w ≠ u → ¬ G.Adj u w → w ∈ X ∨ w ∈ Y)
    (hdisj : Disjoint X Y)
    (hnoedge : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    X = ∅ ∨ Y = ∅ := by
  by_contra hne
  push Not at hne
  obtain ⟨x0, hx0⟩ := hne.1
  obtain ⟨y0, hy0⟩ := hne.2
  let N1 : Finset V := Finset.univ.filter fun w => G.Adj u w
  have hN1_card : N1.card = k := by rw [← degree_eq_filter, h.regular u]
  have hcommon_eq : ∀ x ∈ X, ∀ y ∈ Y,
      (N1.filter fun w => G.Adj x w) = (N1.filter fun w => G.Adj y w) := by
    intro x hx y hy
    have hx2 := Finset.mem_filter.mp (hX_sub hx)
    have hy2 := Finset.mem_filter.mp (hY_sub hy)
    have hxy_ne : x ≠ y := Finset.disjoint_left.mp hdisj hx ∘ fun heq => heq ▸ hy
    have hxy_na : ¬ G.Adj x y := hnoedge x hx y hy
    let Cxy : Finset V := Finset.univ.filter fun w => G.Adj x w ∧ G.Adj y w
    have hCxy_card : Cxy.card = μ := by
      rw [← commonNeighbors_card_eq_filter]; exact h.of_not_adj hxy_ne hxy_na
    have hCxy_sub_N1 : Cxy ⊆ N1 := by
      intro w hw
      simp only [Cxy, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [N1, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnw
      by_cases hwu : w = u
      · subst hwu; exact hx2.2.2 hw.1.symm
      · rcases hcov w hwu hnw with hwX | hwY
        · exact hnoedge w hwX y hy hw.2.symm
        · exact hnoedge x hx w hwY hw.1
    have hsub_x : Cxy ⊆ N1.filter fun w => G.Adj x w := fun w hw => by
      have hw1 := hCxy_sub_N1 hw
      have hw2 := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨hw1, hw2.1⟩
    have hsub_y : Cxy ⊆ N1.filter fun w => G.Adj y w := fun w hw => by
      have hw1 := hCxy_sub_N1 hw
      have hw2 := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨hw1, hw2.2⟩
    have hcx : (N1.filter fun w => G.Adj x w).card = μ := by
      have heq : (N1.filter fun w => G.Adj x w) =
          Finset.univ.filter fun w => G.Adj u w ∧ G.Adj x w := by
        ext w; simp [N1]
      rw [heq, ← commonNeighbors_card_eq_filter]
      exact h.of_not_adj hx2.2.1.symm hx2.2.2
    have hcy : (N1.filter fun w => G.Adj y w).card = μ := by
      have heq : (N1.filter fun w => G.Adj y w) =
          Finset.univ.filter fun w => G.Adj u w ∧ G.Adj y w := by
        ext w; simp [N1]
      rw [heq, ← commonNeighbors_card_eq_filter]
      exact h.of_not_adj hy2.2.1.symm hy2.2.2
    have heq1 : Cxy = N1.filter fun w => G.Adj x w :=
      Finset.eq_of_subset_of_card_le hsub_x (by omega)
    have heq2 : Cxy = N1.filter fun w => G.Adj y w :=
      Finset.eq_of_subset_of_card_le hsub_y (by omega)
    rw [← heq1, heq2]
  -- Every vertex in N2(u) has the exact same μ neighbors S0 := N1.filter (G.Adj x0) in N1
  let S0 : Finset V := N1.filter fun w => G.Adj x0 w
  have hx0_2 := Finset.mem_filter.mp (hX_sub hx0)
  have hS0_card : S0.card = μ := by
    have heq : S0 = Finset.univ.filter fun w => G.Adj u w ∧ G.Adj x0 w := by ext w; simp [S0, N1]
    rw [heq, ← commonNeighbors_card_eq_filter]
    exact h.of_not_adj hx0_2.2.1.symm hx0_2.2.2
  have hS0_ssub : S0 ⊂ N1 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have := congr_arg Finset.card heq
    rw [hS0_card, hN1_card] at this
    omega
  obtain ⟨w0, hw0_N1, hw0_notS0⟩ := Finset.exists_of_ssubset hS0_ssub
  -- w0 ∈ N1 \ S0 has NO neighbors in N2(u)
  have hw0_no_N2 : ∀ z : V, z ≠ u → ¬ G.Adj u z → ¬ G.Adj w0 z := by
    intro z hzu hna hadj
    rcases hcov z hzu hna with hzX | hzY
    · have h1 := hcommon_eq z hzX y0 hy0
      have h2 := hcommon_eq x0 hx0 y0 hy0
      have hz_eq : (N1.filter fun w => G.Adj z w) = S0 := h1.trans h2.symm
      have hmem : w0 ∈ N1.filter fun w => G.Adj z w :=
        Finset.mem_filter.mpr ⟨hw0_N1, hadj.symm⟩
      rw [hz_eq] at hmem
      exact hw0_notS0 hmem
    · have h2 := hcommon_eq x0 hx0 z hzY
      have hmem : w0 ∈ N1.filter fun w => G.Adj z w :=
        Finset.mem_filter.mpr ⟨hw0_N1, hadj.symm⟩
      rw [← h2] at hmem
      exact hw0_notS0 hmem
  -- Thus all k - 1 neighbors of w0 other than u lie in N1, so ℓ = k - 1, contradicting srg_param_eq
  have hw0_adj_u : G.Adj u w0 := (Finset.mem_filter.mp hw0_N1).2
  have hsub_w0 : (Finset.univ.filter fun z : V => G.Adj w0 z) ⊆
      insert u (Finset.univ.filter fun z : V => G.Adj u z ∧ G.Adj w0 z) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hzu : z = u
    · exact Or.inl hzu
    · right
      refine ⟨?_, hz⟩
      by_contra hna
      exact hw0_no_N2 z hzu hna hz
  have hcard_le := Finset.card_le_card hsub_w0
  have hu_not_in : u ∉ Finset.univ.filter fun z : V => G.Adj u z ∧ G.Adj w0 z := by
    simp
  rw [Finset.card_insert_of_notMem hu_not_in, ← degree_eq_filter, h.regular w0,
    ← commonNeighbors_card_eq_filter, h.of_adj u w0 hw0_adj_u] at hcard_le
  have hparam := (srg_param_eq h (by omega) (by omega)).1
  have hsub0 : k - 1 - ℓ = 0 := by omega
  rw [hsub0, mul_zero] at hparam
  have hpos : 0 < (n - 1 - k) * μ := Nat.mul_pos (by omega) (by omega)
  omega


open scoped MatrixOrder
open Matrix

private lemma psd_of_projection {V : Type*} [Fintype V] (P : Matrix V V ℝ)
    (hs : P.transpose = P) (hq : P * P = P) : P.PosSemidef := by
  have h : Pᴴ = P := by simpa using hs
  simpa only [h,hq] using posSemidef_conjTranspose_mul_self P

/-- For positive semidefinite matrices trace orthogonality implies orthogonal ranges. -/
private lemma trace_zero {V : Type*} [Fintype V] {X Y : Matrix V V ℝ}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (h : (X*Y).trace = 0) : X*Y = 0 := by
  classical
  obtain ⟨a,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx.nonneg
  obtain ⟨b,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  have hz : a * star b = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [← star_eq_conjTranspose, star_mul, star_star]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm _ b] at h
    simpa only [Matrix.mul_assoc] using h
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (star a) a, hz, Matrix.mul_zero, Matrix.zero_mul]

private lemma projector {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n) :
    let bc := (ℓ : ℝ) - μ
    let Δ := Real.sqrt (bc ^ 2 + 4 * ((k : ℝ) - μ))
    let θ := (bc + Δ) / 2
    let τ := (bc - Δ) / 2
    let a := (θ - τ)⁻¹ * (θ + ((k : ℝ) - θ) / n)
    let b := (θ - τ)⁻¹ * (-1 + ((k : ℝ) - θ) / n)
    let c := (θ - τ)⁻¹ * (((k : ℝ) - θ) / n)
    let A : Matrix V V ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
    ∃ E : Matrix V V ℝ, b ≠ c ∧
      (∀ u v : V, E u v = if u = v then a else if G.Adj u v then b else c) ∧
      E*A = τ • E ∧ E.PosSemidef ∧ (A - τ • (1 : Matrix V V ℝ)).PosSemidef := by
    -- SRG parameters as reals
    obtain ⟨hparam_nat, _, hℓ_le⟩ := srg_param_eq h (by omega) (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hμ_pos : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (show 0 < μ by omega)
    have hn1k_pos : (0 : ℝ) < (n : ℝ) - 1 - (k : ℝ) := by
      have : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hparam_real : (k : ℝ) * ((k : ℝ) - 1 - (ℓ : ℝ)) = ((n : ℝ) - 1 - (k : ℝ)) * (μ : ℝ) := by
      have h1 : ((k * (k - 1 - ℓ) : ℕ) : ℝ) = (((n - 1 - k) * μ : ℕ) : ℝ) :=
        congr_arg Nat.cast hparam_nat
      have hℓ1 : ℓ + 1 ≤ k := hℓ_le
      have hkn1 : k + 1 ≤ n := by omega
      push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show ℓ ≤ k - 1 by omega),
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show k ≤ n - 1 by omega)] at h1
      linarith
    have hk1ℓ_pos : (0 : ℝ) < (k : ℝ) - 1 - (ℓ : ℝ) := by
      have hpos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1 - (ℓ : ℝ)) := by
        rw [hparam_real]; exact mul_pos hn1k_pos hμ_pos
      exact pos_of_mul_pos_right hpos (le_of_lt hk_pos)
    -- Explicit eigenvalues θ > 0 > -1 > τ of x^2 - (ℓ - μ) x - (k - μ) = 0
    set bc : ℝ := (ℓ : ℝ) - (μ : ℝ)
    set cc : ℝ := (k : ℝ) - (μ : ℝ)
    have hcc_pos : 0 < cc := by
      have : (μ : ℝ) < (k : ℝ) := by exact_mod_cast hμk
      linarith
    set Δ : ℝ := bc ^ 2 + 4 * cc
    have hΔ_pos : 0 < Δ := by positivity
    set sΔ : ℝ := Real.sqrt Δ
    have hsΔ_pos : 0 < sΔ := Real.sqrt_pos.mpr hΔ_pos
    have hsΔ_sq : sΔ ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
    set θ : ℝ := (bc + sΔ) / 2
    set τ : ℝ := (bc - sΔ) / 2
    have hθ_add_τ : θ + τ = bc := by simp only [θ, τ]; ring
    have hθ_sub_τ : θ - τ = sΔ := by simp only [θ, τ]; ring
    have hθ_mul_τ : θ * τ = -cc := by
      have h1 : θ * τ = (bc ^ 2 - sΔ ^ 2) / 4 := by simp only [θ, τ]; ring
      linarith only [h1, hsΔ_sq, show Δ = bc ^ 2 + 4 * cc from rfl]
    have hθ_pos : 0 < θ := by
      by_contra hle
      push Not at hle
      have h1 : bc + sΔ ≤ 0 := by linarith only [hle, show θ = (bc + sΔ) / 2 from rfl]
      have h2 : sΔ ^ 2 = bc ^ 2 + 4 * cc := hsΔ_sq
      have h3 : 0 ≤ (-bc - sΔ) * (-bc + sΔ) :=
        mul_nonneg (by linarith only [h1]) (by linarith only [h1, hsΔ_pos])
      have h4 : (-bc - sΔ) * (-bc + sΔ) = bc ^ 2 - sΔ ^ 2 := by ring
      linarith only [h2, h3, h4, hcc_pos]
    have hτ_neg : τ < 0 := by
      by_contra hge
      push Not at hge
      have : 0 ≤ θ * τ := mul_nonneg (le_of_lt hθ_pos) hge
      linarith only [this, hθ_mul_τ, hcc_pos]
    have hτ_lt_neg1 : τ < -1 := by
      have hP : (-1 - θ) * (-1 - τ) = 1 + (ℓ : ℝ) - (k : ℝ) := by
        have h1 : (-1 - θ) * (-1 - τ) = 1 + (θ + τ) + θ * τ := by ring
        linarith only [h1, hθ_add_τ, hθ_mul_τ, show bc = (ℓ : ℝ) - (μ : ℝ) from rfl,
          show cc = (k : ℝ) - (μ : ℝ) from rfl]
      by_contra hge
      push Not at hge
      have h1 : 0 ≤ (-1 - θ) * (-1 - τ) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith only [hθ_pos]) (by linarith only [hge])
      linarith only [h1, hP, hk1ℓ_pos]
    have hkn_prod : ((k : ℝ) - θ) * ((k : ℝ) - τ) = (μ : ℝ) * (n : ℝ) := by
      have h1 : ((k : ℝ) - θ) * ((k : ℝ) - τ) = (k : ℝ) ^ 2 - (k : ℝ) * (θ + τ) + θ * τ := by ring
      rw [h1, hθ_add_τ, hθ_mul_τ]
      dsimp only [bc, cc]
      linear_combination hparam_real
    have hθ_lt_k : θ < (k : ℝ) := by
      have hpos : 0 < ((k : ℝ) - θ) * ((k : ℝ) - τ) := by rw [hkn_prod]; exact mul_pos hμ_pos hn_pos
      have h2 : 0 < (k : ℝ) - τ := by linarith only [hk_pos, hτ_neg]
      exact sub_pos.mp (pos_of_mul_pos_left hpos (le_of_lt h2))
    -- Adjacency matrix A, all-ones matrix J, and orthogonal projections E0, Eτ, Eθ
    let A : Matrix V V ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
    let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
    have hA_sym : A.transpose = A := by
      ext u v; simp only [A, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hadj : G.Adj u v
      · simp [hadj, hadj.symm]
      · have hba : ¬ G.Adj v u := fun h' => hadj h'.symm
        simp [hadj, hba]
    have hJ_sym : J.transpose = J := by ext u v; rfl
    have hJJ : J * J = (n : ℝ) • J := by
      ext u v
      simp only [J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        mul_one, Finset.sum_const, Finset.card_univ, h.card, nsmul_eq_mul]
    have hAJ : A * J = (k : ℝ) • J := by
      ext u v
      simp only [A, J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        mul_one, Finset.sum_boole]
      rw [← degree_eq_filter, h.regular u]
    have hJA : J * A = (k : ℝ) • J := by
      have := congr_arg Matrix.transpose hAJ
      rw [Matrix.transpose_mul, Matrix.transpose_smul, hA_sym, hJ_sym] at this
      exact this
    have hAA : A * A = cc • (1 : Matrix V V ℝ) + bc • A + (μ : ℝ) • J := by
      change (G.adjMatrix ℝ) * G.adjMatrix ℝ = _
      rw [← pow_two,h.matrix_eq]
      ext u v
      simp only [Matrix.add_apply, Matrix.smul_apply]
      simp only [nsmul_eq_mul, smul_eq_mul, Matrix.one_apply, SimpleGraph.adjMatrix_apply, A, J, Matrix.of_apply, SimpleGraph.compl_adj]
      by_cases e : u = v
      · subst v
        simp [cc]
      by_cases ha : G.Adj u v <;>
        simp [e,ha,bc]
    -- Define orthogonal projections E0, Eτ, Eθ
    let E0 : Matrix V V ℝ := (n : ℝ)⁻¹ • J
    let Eτ : Matrix V V ℝ := (θ - τ)⁻¹ • (θ • (1 : Matrix V V ℝ) - A + (((k : ℝ) - θ) / (n : ℝ)) • J)
    let Eθ : Matrix V V ℝ := (1 : Matrix V V ℝ) - E0 - Eτ
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    have hθτ_ne : θ - τ ≠ 0 := by linarith
    have hE0_sym : E0.transpose = E0 := by simp [E0, hJ_sym]
    have hEτ_sym : Eτ.transpose = Eτ := by
      simp [Eτ, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub, hA_sym, hJ_sym]
    have hEθ_sym : Eθ.transpose = Eθ := by
      simp [Eθ, hE0_sym, hEτ_sym]
    have hE0_sq : E0 * E0 = E0 := by
      simp only [E0, Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul]
      rw [inv_mul_cancel₀ hn_ne, mul_one]
    have hE0_Eτ : E0 * Eτ = 0 := by
      ext u v
      simp only [E0, Eτ, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.mul_one, hJA, hJJ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.zero_apply, smul_eq_mul, J, Matrix.of_apply]
      field_simp [hn_ne]
      ring
    have hEτ_E0 : Eτ * E0 = 0 := by
      have := congr_arg Matrix.transpose hE0_Eτ
      rw [Matrix.transpose_mul, hE0_sym, hEτ_sym, Matrix.transpose_zero] at this
      exact this
    have hJEτ : J * Eτ = 0 := by
      have h1 : J = (n : ℝ) • E0 := by simp [E0, smul_smul, mul_inv_cancel₀ hn_ne]
      rw [h1, Matrix.smul_mul, hE0_Eτ, smul_zero]
    have hAEτ : A * Eτ = τ • Eτ := by
      simp only [Eτ, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hAA, hAJ,
        smul_smul]
      conv_rhs => rw [mul_comm, ← smul_smul]
      refine congr_arg (fun M : Matrix V V ℝ => (θ - τ)⁻¹ • M) ?_
      ext u v
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, A, J, smul_eq_mul]
      have hJcoef : ((k : ℝ) - θ) / (n : ℝ) * (k : ℝ) - (μ : ℝ) = τ * (((k : ℝ) - θ) / (n : ℝ)) := by
        field_simp [hn_ne]
        linear_combination hkn_prod
      have hIcoef : -cc = τ * θ := by linarith [hθ_mul_τ]
      have hAcoef : θ - bc = -τ := by linarith [hθ_add_τ]
      linear_combination (if u = v then (1 : ℝ) else 0) * hIcoef +
        (if G.Adj u v then (1 : ℝ) else 0) * hAcoef + hJcoef
    have hEτA : Eτ * A = τ • Eτ := by
      have := congr_arg Matrix.transpose hAEτ
      rw [Matrix.transpose_mul, hA_sym, hEτ_sym, Matrix.transpose_smul, hEτ_sym] at this
      exact this
    have hEτ_sq : Eτ * Eτ = Eτ := by
      conv_lhs =>
        arg 1
        rw [show Eτ = (θ - τ)⁻¹ • (θ • (1 : Matrix V V ℝ) - A + (((k : ℝ) - θ) / (n : ℝ)) • J) from rfl]
      simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hAEτ, hJEτ,
        smul_zero, add_zero, ← sub_smul, smul_smul, inv_mul_cancel₀ hθτ_ne, one_smul]
    have hEθ_sq : Eθ * Eθ = Eθ := by
      simp only [Eθ, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        hE0_sq, hEτ_sq, hE0_Eτ, hEτ_E0]
      abel
    have hQ_decomp : A - τ • (1 : Matrix V V ℝ) =
        ((k : ℝ) - τ) • E0 + (θ - τ) • Eθ := by
      have hEτ_mul : (θ - τ) • Eτ = θ • (1 : Matrix V V ℝ) - A + (((k : ℝ) - θ) / (n : ℝ)) • J := by
        simp only [Eτ, smul_smul, mul_inv_cancel₀ hθτ_ne, one_smul]
      have hE0_mul : ((k : ℝ) - θ) • E0 = (((k : ℝ) - θ) / (n : ℝ)) • J := by
        simp only [E0, smul_smul, div_eq_mul_inv]
      ext u v
      have h1 := congr_fun (congr_fun hEτ_mul u) v
      have h2 := congr_fun (congr_fun hE0_mul u) v
      simp only [Eθ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      linarith
    -- Explicit entries a, b, c of Eτ
    set aE : ℝ := (θ - τ)⁻¹ * (θ + ((k : ℝ) - θ) / (n : ℝ))
    set bE : ℝ := (θ - τ)⁻¹ * (-1 + ((k : ℝ) - θ) / (n : ℝ))
    set cE : ℝ := (θ - τ)⁻¹ * (((k : ℝ) - θ) / (n : ℝ))
    have hEτ_entry : ∀ u v : V,
        Eτ u v = if u = v then aE else if G.Adj u v then bE else cE := by
      intro u v
      by_cases huv : u = v
      · subst huv
        simp only [Eτ, A, J, aE, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
          Matrix.one_apply, Matrix.of_apply, smul_eq_mul, ↓reduceIte, G.loopless.irrefl u,
          mul_one, sub_zero]
      · by_cases hadj : G.Adj u v
        · simp only [Eτ, A, J, bE, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.one_apply, Matrix.of_apply, smul_eq_mul, huv, hadj, ↓reduceIte,
            mul_zero, mul_one, zero_sub]
        · simp only [Eτ, A, J, cE, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
            Matrix.one_apply, Matrix.of_apply, smul_eq_mul, huv, hadj, ↓reduceIte,
            mul_zero, mul_one, sub_zero, zero_add]
    have hb_ne_c : bE ≠ cE := by
      have : bE - cE = -(θ - τ)⁻¹ := by simp only [bE, cE]; ring
      intro heq
      have h0 : -(θ - τ)⁻¹ = 0 := by linarith
      exact inv_ne_zero hθτ_ne (by linarith)
    refine ⟨Eτ,hb_ne_c,hEτ_entry,hEτA,psd_of_projection _ hEτ_sym hEτ_sq,?_⟩
    change (A - τ • (1 : Matrix V V ℝ)).PosSemidef
    rw [hQ_decomp]
    exact ((psd_of_projection _ hE0_sym hE0_sq).smul (show 0 ≤ (k:ℝ)-τ by linarith)).add
      ((psd_of_projection _ hEθ_sym hEθ_sq).smul (show 0 ≤ θ-τ by linarith))

/-- Matching the entries of an extremal matrix on the support of the dual
certificate keeps the same eigenvalue equation. -/
private lemma transfer {V : Type*} [Fintype V] [DecidableEq V]
    {X Y A : Matrix V V ℝ} {τ : ℝ} (hx : X*A = τ • X) (hy : Y.PosSemidef)
    (hq : (A - τ • (1 : Matrix V V ℝ)).PosSemidef)
    (agree : ∀ i j, i = j ∨ A j i ≠ 0 → Y i j = X i j) :
    Y*A = τ • Y := by
  let Q := A - τ • (1 : Matrix V V ℝ)
  have ht : (Y*Q).trace = (X*Q).trace := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j ∨ A j i ≠ 0
    · rw [agree i j h]
    push Not at h
    simp [Q, h.1.symm, h.2]
  have h0 : X*Q = 0 := by
    unfold Q
    rw [Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_one,hx,sub_self]
  rw [h0,Matrix.trace_zero] at ht
  have hz := OPGCoresSRG.trace_zero hy hq ht
  rwa [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,sub_eq_zero] at hz

private lemma pullback {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hH : H.IsSRGWith n k ℓ μ)
    (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k+1 < n) (f : G →g H) :
    let A : Matrix V V ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
    ∃ (τ a b c : ℝ) (E M : Matrix V V ℝ), b ≠ c ∧
      (∀ u v, E u v = if u = v then a else if G.Adj u v then b else c) ∧
      (∀ u v, M u v = if f u = f v then a else if H.Adj (f u) (f v) then b else c) ∧
      E*A = τ • E ∧ M*A = τ • M := by
  obtain ⟨E,hn,he,ha,_,hq⟩ := projector h hμ1 hμk hkn
  obtain ⟨F,_,hf,_,hp,_⟩ := projector hH hμ1 hμk hkn
  refine ⟨_,_,_,_,E,F.submatrix f f,hn,he,fun u v => hf (f u) (f v),ha,?_⟩
  apply transfer ha (hp.submatrix f) hq
  rintro i j (rfl | hji)
  · simp only [submatrix_apply,hf,he,↓reduceIte]
  have hij : G.Adj i j := by
    by_contra hne
    exact hji (by simp [show ¬ G.Adj j i from fun a => hne a.symm])
  have hfij := f.map_rel hij
  simp [hf,he,hij,hij.ne,hfij,hfij.ne]

private lemma srg_primitive_dichotomy {V W : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hH : H.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n) (f : G →g H) :
    ∀ u : V,
      (∀ v : V, v ≠ u → ¬ G.Adj u v → f v = f u ∨ H.Adj (f u) (f v)) ∨
      (∀ v : V, v ≠ u → ¬ G.Adj u v → f v ≠ f u ∧ ¬ H.Adj (f u) (f v)) := by
      obtain ⟨τ, _, bE, cE, Eτ, Mf, hb_ne_c, hEτ_entry, hMf, hEτA, hMf_A⟩ :=
        pullback h hH hμ1 hμk hkn f
      let A : Matrix V V ℝ := Matrix.of fun u v => if G.Adj u v then 1 else 0
      change Eτ * A = τ • Eτ at hEτA
      change Mf * A = τ • Mf at hMf_A
      intro u
      let N2 : Finset V := Finset.univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w
      let C2 : Finset V := N2.filter fun w => f w ≠ f u ∧ ¬ H.Adj (f u) (f w)
      let C01 : Finset V := N2.filter fun w => f w = f u ∨ H.Adj (f u) (f w)
      have hnoedge : ∀ v ∈ C2, ∀ w ∈ C01, ¬ G.Adj v w := by
        intro v hv w hw hvw
        simp only [C2, N2, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        simp only [C01, N2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        -- f w ≠ f u since f v ~ f w while f v ≁ f u
        rcases hw.2 with hfw_eq | hfw_adj
        · have hfvw : H.Adj (f v) (f w) := f.map_rel hvw
          rw [hfw_eq] at hfvw
          exact hv.2.2 hfvw.symm
        · -- Now use (Mf * A) u v - (Eτ * A) u v = 0 to show no w ∈ N2 ∩ N1(v) can have f w ~ f u!
          have h1 := congr_fun (congr_fun hMf_A u) v
          have h2 := congr_fun (congr_fun hEτA u) v
          have hMf_uv : Mf u v = cE := by
            simp only [hMf u v, hv.2.1.symm, hv.2.2, ↓reduceIte]
          have hEτ_uv : Eτ u v = cE := by
            simp only [hEτ_entry u v, hv.1.1.symm, hv.1.2, ↓reduceIte]
          simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hMf_uv, hEτ_uv] at h1 h2
          have hdiff : (∑ z : V, (Mf u z - Eτ u z) * A z v) = 0 := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
          -- Every term (Mf u z - Eτ u z) * A z v is either 0 or (bE - cE)
          let Bad : Finset V := Finset.univ.filter fun z =>
            G.Adj z v ∧ z ≠ u ∧ ¬ G.Adj u z ∧ H.Adj (f u) (f z)
          have hsum_bad : (∑ z : V, (Mf u z - Eτ u z) * A z v) = (Bad.card : ℝ) * (bE - cE) := by
            have hterm : ∀ z : V, (Mf u z - Eτ u z) * A z v =
                if z ∈ Bad then (bE - cE) else 0 := by
              intro z
              simp only [Bad, A, Matrix.of_apply, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hzv : G.Adj z v
              · simp only [hzv, ↓reduceIte, mul_one, true_and]
                by_cases hzu : z = u
                · subst hzu; exact absurd hzv hv.1.2
                · by_cases huz : G.Adj u z
                  · have hfu_fz : H.Adj (f u) (f z) := f.map_rel huz
                    simp [hzu, huz, hMf, hEτ_entry, Ne.symm hzu, hfu_fz, hfu_fz.ne]
                  · -- z ∈ N2(u) and z ~ v; f z cannot equal f u since f z ~ f v and f v ≁ f u
                    have hfz_ne : f u ≠ f z := by
                      intro heq
                      have hfzv : H.Adj (f z) (f v) := f.map_rel hzv
                      rw [← heq] at hfzv
                      exact hv.2.2 hfzv
                    by_cases hfu_fz : H.Adj (f u) (f z)
                    · simp [hzu, huz, hfu_fz, hMf, hEτ_entry, Ne.symm hzu, hfz_ne]
                    · simp [hzu, huz, hfu_fz, hMf, hEτ_entry, Ne.symm hzu, hfz_ne]
              · simp [hzv]
            simp_rw [hterm]
            simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero,
              Finset.filter_mem_eq_inter, Finset.univ_inter]
          rw [hsum_bad] at hdiff
          have hcard0 : Bad.card = 0 := by
            have hbc : bE - cE ≠ 0 := sub_ne_zero.mpr hb_ne_c
            have : (Bad.card : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_right hbc
            exact_mod_cast this
          have hw_in_bad : w ∈ Bad := by
            simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvw.symm, hw.1.1, hw.1.2, hfw_adj⟩
          have hpos : 0 < Bad.card := Finset.card_pos.mpr ⟨w, hw_in_bad⟩
          omega
      have hconn := second_neighborhood_connected h hμ1 hμk hkn u C2 C01
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (fun w hwu hna => by
          simp only [C2, C01, N2, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : f w = f u ∨ H.Adj (f u) (f w)
          · exact Or.inr ⟨⟨hwu, hna⟩, h1⟩
          · push Not at h1; exact Or.inl ⟨⟨hwu, hna⟩, h1⟩)
        (by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          simp only [C2, C01, Finset.mem_filter] at hw1 hw2
          rcases hw2.2 with h1 | h2
          · exact hw1.2.1 h1
          · exact hw1.2.2 h2)
        hnoedge
      rcases hconn with hC2_empty | hC01_empty
      · left
        intro v hvu hna
        by_contra hnot
        push Not at hnot
        have : v ∈ C2 := by simp [C2, N2, hvu, hna, hnot.1, hnot.2]
        rw [hC2_empty] at this
        exact Finset.notMem_empty v this
      · right
        intro v hvu hna
        by_contra hnot
        have h1 : f v = f u ∨ H.Adj (f u) (f v) := by tauto
        have : v ∈ C01 := by simp [C01, N2, hvu, hna, h1]
        rw [hC01_empty] at this
        exact Finset.notMem_empty v this

private lemma srg_primitive_exists_nonneighbor_in_N2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n)
    (u0 x : V) (hax : G.Adj u0 x) :
    ∃ v : V, v ≠ u0 ∧ ¬ G.Adj u0 v ∧ ¬ G.Adj x v := by
  obtain ⟨hparam_nat, _, _⟩ := srg_param_eq h (by omega) hkn
  have hlt : k - 1 - ℓ < n - 1 - k := by
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [hparam_nat,Nat.mul_comm k (n-1-k)]
    exact Nat.mul_lt_mul_of_pos_left hμk (by omega)
  have hc := h.card_commonNeighbors_eq_of_not_adj_compl hax.ne
    (show ¬ Gᶜ.Adj u0 x by simp [SimpleGraph.compl_adj,hax])
  have hp : 0 < Fintype.card (Gᶜ.commonNeighbors u0 x) := by omega
  obtain ⟨v,hv⟩ := Set.nonempty_coe_sort.mp (Fintype.card_pos_iff.mp hp)
  change Gᶜ.Adj u0 v ∧ Gᶜ.Adj x v at hv
  simp only [SimpleGraph.compl_adj] at hv
  exact ⟨v,hv.1.1.symm,hv.1.2,hv.2.2⟩

/-- Roberson's dichotomy, for maps between different primitive strongly regular
graphs of the same parameters. A homomorphism either gives an isomorphism
or has image contained in a clique. -/
theorem roberson {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {n k ℓ μ : ℕ} (h : G.IsSRGWith n k ℓ μ) (hH : H.IsSRGWith n k ℓ μ)
    (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k+1 < n) (f : G →g H) :
    (Function.Bijective f ∧ ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y) ∨ H.IsClique (Set.range f) := by
  classical
  have dich := srg_primitive_dichotomy h hH hμ1 hμk hkn f
  let good (u : V) := ∀ v, v ≠ u → ¬ G.Adj u v → f v ≠ f u ∧ ¬ H.Adj (f u) (f v)
  have move {u v} (hu : good u) (hne : v ≠ u) (hna : ¬ G.Adj u v) : good v := by
    rcases dich v with hbad|hgood
    · obtain ⟨h₁,h₂⟩ := hu v hne hna
      rcases hbad u hne.symm (fun a => hna a.symm) with he|ha
      · exact (h₁ he.symm).elim
      · exact (h₂ ha.symm).elim
    exact hgood
  by_cases hex : ∃ u, good u
  · obtain ⟨u,hu⟩ := hex
    have all (x : V) : good x := by
      by_cases e : x = u
      · exact e.symm ▸ hu
      by_cases a : G.Adj u x
      · obtain ⟨v,hne,hna,hx⟩ := srg_primitive_exists_nonneighbor_in_N2 h hμ1 hμk hkn u x a
        exact move (move hu hne hna) (fun eq => hna (eq ▸ a)) (fun t => hx t.symm)
      exact move hu e a
    left
    constructor
    · refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,h.card.trans hH.card.symm⟩
      intro x y eq
      by_contra ne
      by_cases a : G.Adj x y
      · exact (f.map_rel a).ne eq
      exact (all x y (Ne.symm ne) a).1 eq.symm
    intro x y
    refine ⟨fun a => ?_, fun a => f.map_rel a⟩
    by_contra hna
    exact (all x y (fun e => a.ne (congrArg f e.symm)) hna).2 a
  right
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ hne
  by_cases a : G.Adj u v
  · exact f.map_rel a
  rcases dich u with hbad|hgood
  · exact (hbad v (fun eq => hne (congrArg f eq.symm)) a).resolve_left hne.symm
  exact (hex ⟨u,hgood⟩).elim

private lemma srg_primitive_core_or_clique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}
    (h : G.IsSRGWith n k ℓ μ) (hμ1 : 1 ≤ μ) (hμk : μ < k) (hkn : k + 1 < n) :
    (∀ f : G →g G, Function.Bijective f) ∨ G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  by_cases hcore : ∀ f : G →g G, Function.Bijective f
  · exact Or.inl hcore
  · right
    push Not at hcore
    obtain ⟨f, hf_not_bij⟩ := hcore
    rcases roberson h h hμ1 hμk hkn f with ⟨hb,_⟩|hc
    · exact (hf_not_bij hb).elim
    let S := Finset.univ.image f
    have hs : G.IsClique (S : Set V) := by simpa [S] using hc
    refine chromaticNumber_eq_cliqueNum_of_clique_coloring hs
      (fun v => ⟨f v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩⟩) ?_
    exact fun a eq => (f.map_rel a).ne (congrArg Subtype.val eq)

/-! ### Assemble All Cases -/

private theorem main_proof :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (n k ℓ μ : ℕ),
      G.IsSRGWith n k ℓ μ →
        (∀ f : G →g G, Function.Bijective f) ∨ G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  intro V _ G _ n k ℓ μ h
  classical
  by_cases hn0 : n = 0
  · left
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp (by rw [h.card, hn0])
    intro f
    exact ⟨fun a => hempty.elim a, fun b => hempty.elim b⟩
  · by_cases hk0 : k = 0
    · right
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
      obtain ⟨v0⟩ := hne
      have hnoedge : ∀ u v : V, ¬ G.Adj u v := by
        intro u v huv
        have hpos : 0 < G.degree u := by
          rw [degree_eq_filter]; exact Finset.card_pos.mpr ⟨v, by simp [huv]⟩
        have := h.regular u
        omega
      let S : Finset V := {v0}
      have hS : G.IsClique (S : Set V) := by
        intro a ha b hb hab
        simp only [Finset.mem_coe, S, Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
      exact chromaticNumber_eq_cliqueNum_of_clique_coloring hS
        (fun _ => ⟨v0, Finset.mem_singleton_self v0⟩)
        (fun huv => absurd huv (hnoedge _ _))
    · have hk_le : k + 1 ≤ n := by
        have hne : Nonempty V := Fintype.card_pos_iff.mp (by rw [h.card]; omega)
        obtain ⟨u0⟩ := hne
        have hsub : (Finset.univ.filter fun w : V => G.Adj u0 w) ⊂ Finset.univ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq => ?_⟩
          have : u0 ∈ Finset.univ.filter fun w : V => G.Adj u0 w := by rw [heq]; exact Finset.mem_univ _
          simp at this
        have hlt := Finset.card_lt_card hsub
        rw [← degree_eq_filter, h.regular u0, Finset.card_univ, h.card] at hlt
        omega
      by_cases hkn : k + 1 = n
      · left
        -- Complete graph K_n: every two distinct vertices are adjacent
        have hall_adj : ∀ u v : V, u ≠ v → G.Adj u v := by
          intro u v huv
          by_contra hna
          have hsub : (Finset.univ.filter fun w : V => G.Adj u w) ⊆
              (Finset.univ.erase u).erase v := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            refine ⟨fun h1 => hna (h1 ▸ hw), fun h2 => G.loopless.irrefl u (h2 ▸ hw)⟩
          have hle := Finset.card_le_card hsub
          rw [← degree_eq_filter, h.regular u, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
            Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h.card] at hle
          omega
        intro f
        have hinj : Function.Injective f := by
          intro u v hfv
          by_contra hne
          have h1 := f.map_rel (hall_adj u v hne)
          rw [hfv] at h1
          exact G.loopless.irrefl (f v) h1
        exact Finite.injective_iff_bijective.mp hinj
      · have hkn_lt : k + 1 < n := by omega
        obtain ⟨_, hμ_le, _⟩ := srg_param_eq h (by omega) hkn_lt
        by_cases hμ0 : μ = 0
        · subst hμ0
          exact Or.inr (srg_imprimitive_mu_zero h (by omega) hkn_lt)
        · by_cases hμk : μ = k
          · subst hμk
            exact Or.inr (srg_imprimitive_mu_eq_k h)
          · exact srg_primitive_core_or_clique h (by omega) (by omega) hkn_lt

end OPGCoresSRG

theorem OMA.solution : type_of% @OMA.S_opg_cores_of_strongly_regular_graphs.main :=
  OPGCoresSRG.main_proof
