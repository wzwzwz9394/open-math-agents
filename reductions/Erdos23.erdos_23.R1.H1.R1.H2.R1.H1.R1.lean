import OMAReductions.R_Erdos23_erdos_23_R1_H1_R1_H2_R1

-- Reduction Erdos23.erdos_23.R1.H1.R1.H2.R1.H1.R1 of step Erdos23.erdos_23.R1.H1.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

/-!
# Five cuts and elimination of independent vertices

For the dominating pentagon case of Erdős 23, let P(v) record the cycle
neighbors of v. A double attachment keeps its two positions. For a single
attachment at j add j-2 and j+2. Call these enlarged sets Y(v), and let B
be the set of single attachments. Column i cuts on membership of i in Y(v).

Every edge covers at least four positions. If Q counts edges covering all
five, the sum of the five monochromatic edge counts is exactly
m + ∑_{v ∈ B} d(v) - 2Q. Each v in B gives its own edge counted by Q.
Each column can further move an independent set, gaining the sum of the
positive local improvements. Thus a counterexample must satisfy the
inequalities in five_cut_obstruction for every dominating pentagon.

In the first remaining case an entire independent set of single attachments
can be eliminated. Only a C5-colored core and minority charges remain.
In the second case every dominating pentagon has two adjacent single
attachments. One can still eliminate a neighborhood of size greater than
6n/5. The two weighted cut problems below remain conditional.

The pentagon profiles build on the parent reduction by @William7743.
For a related independent-set flip argument see certXiv 2612.00112,
Lemma 2.3. Here we start from the five enlarged columns and price the
eliminated vertices exactly.
-/

namespace OMA.R_Erdos23_erdos_23_R1_H1_R1_H2_R1_H1_R1



open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V]

omit [Fintype V] in
lemma pair_same (S : Finset V) (x y : V) :
    (∀ u ∈ s(x,y), ∀ v ∈ s(x,y), (u ∈ S ↔ v ∈ S)) ↔ (x ∈ S ↔ y ∈ S) := by
  simp only [Sym2.mem_iff]
  grind

/-- Complete a nonempty independent pentagon profile by adding all positions
which do not have a neighbor in the profile. -/
lemma profile_shape (P : Finset (Fin 5)) (hne : P.Nonempty)
    (hind : ∀ i ∈ P, i + 1 ∉ P) :
    ∃ j : Fin 5, P = {j} ∨ P = {j-1, j+1} := by
  have all : ∀ A : Finset (Fin 5), A.Nonempty → (∀ i ∈ A, i + 1 ∉ A) →
      ∃ j : Fin 5, A = {j} ∨ A = {j-1, j+1} := by decide
  exact all P hne hind

lemma profile_card (P : Finset (Fin 5)) (hne : P.Nonempty)
    (hind : ∀ i ∈ P, i + 1 ∉ P) :
    (univ.filter fun i : Fin 5 => i-1 ∉ P ∧ i+1 ∉ P).card =
      2 + if P.card = 1 then 1 else 0 := by
  obtain ⟨j, rfl | rfl⟩ := profile_shape P hne hind
  · revert j; decide +kernel
  · revert j; decide +kernel

lemma profile_cover (P R : Finset (Fin 5)) (hp : P.Nonempty) (hr : R.Nonempty)
    (ip : ∀ i ∈ P, i + 1 ∉ P) (ir : ∀ i ∈ R, i + 1 ∉ R) (dis : Disjoint P R) :
    4 ≤ ((univ.filter fun i : Fin 5 => i-1 ∉ P ∧ i+1 ∉ P) ∪
      (univ.filter fun i : Fin 5 => i-1 ∉ R ∧ i+1 ∉ R)).card := by
  obtain ⟨j, rfl | rfl⟩ := profile_shape P hp ip <;>
    obtain ⟨k, rfl | rfl⟩ := profile_shape R hr ir <;>
      clear hp hr ip ir <;> revert j k dis <;> decide +kernel

lemma profile_graph (G : SimpleGraph V) (ht : G.CliqueFree 3) (c : Fin 5 ↪ V)
    (cyc : ∀ i, G.Adj (c i) (c (i+1))) (dom : ∀ v, ∃ i, G.Adj v (c i)) :
    let P (v : V) := univ.filter fun i => G.Adj v (c i)
    let B := univ.filter fun v => (P v).card = 1
    let Y (v : V) := univ.filter fun i : Fin 5 => i-1 ∉ P v ∧ i+1 ∉ P v
    (∀ v, (Y v).card = 2 + if v ∈ B then 1 else 0) ∧
    (∀ x y, G.Adj x y → 4 ≤ (Y x ∪ Y y).card) := by
  intro P B Y
  have hn (v : V) : (P v).Nonempty := by
    obtain ⟨i, hi⟩ := dom v
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hi (v : V) (i : Fin 5) (h : i ∈ P v) (h' : i+1 ∈ P v) : False :=
    ht _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp h).2, (mem_filter.mp h').2, cyc i⟩)
  constructor
  · intro v
    simpa only [B, mem_filter, mem_univ, true_and] using profile_card (P v) (hn v) (hi v)
  intro x y xy
  apply profile_cover _ _ (hn x) (hn y) (hi x) (hi y)
  exact disjoint_left.mpr fun i h h' =>
    ht _ (is3Clique_triple_iff.mpr ⟨xy, (mem_filter.mp h).2, (mem_filter.mp h').2⟩)

lemma agree_count (A R : Finset (Fin 5)) (h : 4 ≤ (A ∪ R).card) :
    (∑ i : Fin 5, if (i ∈ A ↔ i ∈ R) then 1 else 0 : ℕ) +
    2 * (if ∀ i, i ∈ A ∨ i ∈ R then 1 else 0) + 3 = A.card + R.card := by
  have eq : (univ.filter (fun i : Fin 5 => i ∈ A ↔ i ∈ R)) = (A ∩ R) ∪ (A ∪ R)ᶜ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_inter, mem_compl]
    tauto
  have dis : Disjoint (A ∩ R) (A ∪ R)ᶜ := by
    exact Finset.disjoint_left.mpr fun _ h1 h2 => (mem_compl.mp h2) (mem_union.mpr (.inl (mem_inter.mp h1).1))
  have hsum := card_union_add_card_inter A R
  rw [← card_filter, eq, card_union_of_disjoint dis, card_compl, Fintype.card_fin]
  split
  next hall =>
    have full : A ∪ R = univ := eq_univ_of_forall fun i => mem_union.mpr (hall i)
    have hh : (A ∪ R).card = 5 := by simp [full]
    omega
  next hnot =>
    have small : (A ∪ R).card < 5 := by
      have ssub : A ∪ R ⊂ univ :=
        ⟨subset_univ _, fun sub => hnot fun i => mem_union.mp (sub (mem_univ i))⟩
      simpa using card_lt_card ssub
    omega

lemma endpoint_sum (G : SimpleGraph V) (B : Finset V) :
    (∑ e ∈ G.edgeFinset, ∑ v ∈ B, if v ∈ e then 1 else 0 : ℕ) = ∑ v ∈ B, G.degree v := by
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← card_filter, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]

lemma cover_sum (G : SimpleGraph V) (B : Finset V) (Y : V → Finset (Fin 5))
    (hc : ∀ v, (Y v).card = 2 + if v ∈ B then 1 else 0)
    (hu : ∀ x y, G.Adj x y → 4 ≤ (Y x ∪ Y y).card) :
    let S (i : Fin 5) := univ.filter fun v => i ∈ Y v
    let Q := G.edgeFinset.filter fun e => ∀ i : Fin 5, ∃ x ∈ e, i ∈ Y x
    (∑ i : Fin 5, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ S i ↔ y ∈ S i))).card) + 2 * Q.card =
      G.edgeFinset.card + ∑ v ∈ B, G.degree v := by
  intro S Q
  let same (i : Fin 5) (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ S i ↔ y ∈ S i)
  let full (e : Sym2 V) := ∀ i : Fin 5, ∃ x ∈ e, i ∈ Y x
  have each (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (∑ i : Fin 5, if same i e then 1 else 0 : ℕ) + 2 * (if full e then 1 else 0) =
        1 + ∑ v ∈ B, if v ∈ e then 1 else 0 := by
    induction e using Sym2.ind with
    | h x y =>
      have adj : G.Adj x y := mem_edgeFinset.mp he
      have hs (i : Fin 5) : same i s(x,y) ↔ (i ∈ Y x ↔ i ∈ Y y) := by
        simpa only [same, S, mem_filter, mem_univ, true_and] using pair_same (S i) x y
      have hf : full s(x,y) ↔ ∀ i, i ∈ Y x ∨ i ∈ Y y := by
        simp only [full, Sym2.mem_iff, or_and_right, exists_or, exists_eq_left]
      have cnt : (∑ v ∈ B, if v ∈ s(x,y) then 1 else 0 : ℕ) =
          (if x ∈ B then 1 else 0) + if y ∈ B then 1 else 0 := by
        have splitv (v : V) : (if v ∈ s(x,y) then 1 else 0 : ℕ) =
            (if v = x then 1 else 0) + if v = y then 1 else 0 := by
          simp only [Sym2.mem_iff]
          have := adj.ne
          split_ifs <;> grind
        simp_rw [splitv]
        simp [sum_add_distrib]
      simp_rw [hs,hf,cnt]
      have hh := agree_count (Y x) (Y y) (hu x y adj)
      rw [hc x, hc y] at hh
      omega
  have eq := sum_congr (rfl : G.edgeFinset = G.edgeFinset) each
  rw [sum_add_distrib, sum_comm, ← mul_sum, sum_add_distrib, endpoint_sum] at eq
  simpa only [same, full, Q, ← card_filter, sum_const, smul_eq_mul, mul_one] using eq

lemma separate_cost (G : SimpleGraph V) (I S : Finset V)
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card =
    (G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∉ I) ∧
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
    ∑ v ∈ I, ((G.neighborFinset v).filter fun u => (v ∈ S ↔ u ∈ S)).card := by
  let same (e : Sym2 V) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)
  have single (x y : V) (adj : G.Adj x y) (hx : x ∈ I) :
      (I.filter fun v => v ∈ s(x,y)) = {x} := by
    have hy : y ∉ I := fun h => hi x hx y h adj
    ext v
    simp only [mem_filter, Sym2.mem_iff, mem_singleton]
    grind
  have each (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (if same e then 1 else 0 : ℕ) =
      (if (∀ v ∈ e, v ∉ I) ∧ same e then 1 else 0) +
      ∑ v ∈ I, if v ∈ e ∧ same e then 1 else 0 := by
    by_cases h : same e
    · simp only [h, if_true, and_true, ← card_filter]
      induction e using Sym2.ind with
      | h x y =>
        have adj : G.Adj x y := mem_edgeFinset.mp he
        have outside : (∀ v ∈ s(x,y), v ∉ I) ↔ (x ∉ I ∧ y ∉ I) := by
          simp [Sym2.mem_iff, or_imp, forall_and]
        rw [if_congr outside rfl rfl]
        by_cases hx : x ∈ I
        · rw [single x y adj hx]
          simp [hx]
        by_cases hy : y ∈ I
        · have eq := single y x adj.symm hy
          rw [Sym2.eq_swap] at eq
          rw [eq]
          simp [hy]
        have emp : (I.filter fun v => v ∈ s(x,y)) = ∅ := by
          ext v
          simp only [mem_filter, Sym2.mem_iff, notMem_empty, iff_false]
          grind
        rw [emp]
        simp [hx, hy]
    · simp [h]
  have links (v : V) :
      (∑ e ∈ G.edgeFinset, if v ∈ e ∧ same e then 1 else 0 : ℕ) =
      ((G.neighborFinset v).filter fun u => (v ∈ S ↔ u ∈ S)).card := by
    rw [← card_filter, eq_comm]
    refine card_bij (fun u _ => s(v,u)) ?_ ?_ ?_
    · intro u hu
      obtain ⟨h1,h2⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_edgeFinset.mpr ((G.mem_neighborFinset v u).mp h1),
        Sym2.mem_iff.mpr (.inl rfl), (pair_same S v u).mpr h2⟩
    · intro a _ b _ hab
      simp at hab
      exact hab.elim id fun h => h.2.trans h.1
    · intro e he
      induction e using Sym2.ind with
      | h x y =>
        obtain ⟨hm,hv,hs⟩ := mem_filter.mp he
        have adj : G.Adj x y := mem_edgeFinset.mp hm
        have hh := (pair_same S x y).mp hs
        rcases Sym2.mem_iff.mp hv with rfl | rfl
        · exact ⟨y, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, hh⟩, rfl⟩
        · exact ⟨x, mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm, hh.symm⟩, Sym2.eq_swap⟩
  have eq := sum_congr (rfl : G.edgeFinset = G.edgeFinset) each
  rw [sum_add_distrib, sum_comm (s := G.edgeFinset) (t := I)] at eq
  simp_rw [links] at eq
  simpa only [same, ← card_filter] using eq

/-- Eliminate an independent set by putting each of its vertices on the cheaper
side. The charge is exact, even if vertices outside the set have many neighbors in it. -/
lemma best_extension (G : SimpleGraph V) (I S : Finset V)
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∃ T : Finset V,
    (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ T ↔ y ∈ T))).card =
    (G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∉ I) ∧
      ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
    ∑ v ∈ I, min ((G.neighborFinset v).filter fun u => u ∈ S).card
                 ((G.neighborFinset v).filter fun u => u ∉ S).card := by
  let a (v : V) := ((G.neighborFinset v).filter fun u => u ∈ S).card
  let b (v : V) := ((G.neighborFinset v).filter fun u => u ∉ S).card
  let T := univ.filter fun v => if v ∈ I then a v ≤ b v else v ∈ S
  have outside (v : V) (hv : v ∉ I) : v ∈ T ↔ v ∈ S := by simp [T, hv]
  refine ⟨T, ?_⟩
  rw [separate_cost G I T hi]
  congr 1
  · apply congrArg Finset.card
    apply filter_congr
    intro e _
    apply and_congr_right
    intro h
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    apply forall_congr'
    intro y
    apply forall_congr'
    intro hy
    rw [outside x (h x hx), outside y (h y hy)]
  apply sum_congr rfl
  intro v hv
  have away (u) (hu : u ∈ G.neighborFinset v) : u ∈ T ↔ u ∈ S :=
    outside u (fun h => hi v hv u h ((G.mem_neighborFinset v u).mp hu))
  change _ = min (a v) (b v)
  by_cases h : a v ≤ b v
  · have hT : v ∈ T := by simp [T,hv,h]
    rw [min_eq_left h]
    apply congrArg Finset.card
    exact filter_congr fun u hu => by simp only [hT, true_iff, away u hu]
  · have hT : v ∉ T := by simp [T,hv,h]
    rw [min_eq_right (le_of_not_ge h)]
    apply congrArg Finset.card
    exact filter_congr fun u hu => by simp only [hT, false_iff, away u hu]

/-- Independent moves can all be performed at once. Natural subtraction
automatically ignores vertices which are already on a cheaper side. -/
lemma improve (G : SimpleGraph V) (I S : Finset V)
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∃ T : Finset V,
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ T ↔ y ∈ T))).card +
      (∑ v ∈ I, (2 * ((G.neighborFinset v).filter fun u => (v ∈ S ↔ u ∈ S)).card - G.degree v)) =
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card := by
  obtain ⟨T, ht⟩ := best_extension G I S hi
  refine ⟨T, ?_⟩
  rw [ht, separate_cost G I S hi, add_assoc, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  have hd := card_filter_add_card_filter_not (s := G.neighborFinset v) (fun u => u ∈ S)
  rw [G.card_neighborFinset_eq_degree] at hd
  by_cases hv : v ∈ S
  · simp only [hv, true_iff]
    omega
  · simp only [hv, false_iff]
    omega

/-- Each singleton has its own full-cover edge to the pentagon. -/
lemma full_edges (G : SimpleGraph V) (ht : G.CliqueFree 3) (c : Fin 5 ↪ V)
    (cyc : ∀ i, G.Adj (c i) (c (i+1))) :
    let P (v : V) := univ.filter fun i => G.Adj v (c i)
    let B := univ.filter fun v => (P v).card = 1
    let Y (v : V) := univ.filter fun i : Fin 5 => i-1 ∉ P v ∧ i+1 ∉ P v
    let Q := G.edgeFinset.filter fun e => ∀ i : Fin 5, ∃ x ∈ e, i ∈ Y x
    B.card ≤ Q.card := by
  intro P B Y Q
  have hi (v : V) (i : Fin 5) (h : i ∈ P v) (h' : i+1 ∈ P v) : False :=
    ht _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp h).2, (mem_filter.mp h').2, cyc i⟩)
  have sub (v : V) : P v ⊆ Y v := by
    intro i h
    refine mem_filter.mpr ⟨mem_univ _, ?_, hi v i h⟩
    intro h'
    exact hi v (i-1) h' (by simpa using h)
  have cp (i : Fin 5) : i-1 ∈ P (c i) ∧ i+1 ∈ P (c i) := by
    exact ⟨mem_filter.mpr ⟨mem_univ _, by simpa using (cyc (i-1)).symm⟩,
      mem_filter.mpr ⟨mem_univ _,cyc i⟩⟩
  have notB (i : Fin 5) : c i ∉ B := by
    intro hb
    obtain ⟨j,hj⟩ := card_eq_one.mp (mem_filter.mp hb).2
    have bad := cp i
    rw [hj,mem_singleton,mem_singleton] at bad
    exact (show ∀ k : Fin 5, k-1 ≠ k+1 by decide) i (bad.1.trans bad.2.symm)
  have single (v : V) (hv : v ∈ B) : ∃ j : Fin 5, P v = {j} :=
    card_eq_one.mp (mem_filter.mp hv).2
  choose! j hj using single
  let e (v : V) := s(v,c (j v))
  have inQ (v : V) (hv : v ∈ B) : e v ∈ Q := by
    have h := hj v hv
    have hjv : j v ∈ P v := by simp [h]
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr (mem_filter.mp hjv).2, ?_⟩
    intro i
    by_cases hu : i ∈ Y v
    · exact ⟨v,Sym2.mem_iff.mpr (.inl rfl),hu⟩
    refine ⟨c (j v),Sym2.mem_iff.mpr (.inr rfl),sub _ ?_⟩
    simp only [Y, h, mem_filter, mem_univ, true_and, mem_singleton, not_and_or, not_not] at hu
    rcases hu with g|g
    · rw [show i = j v + 1 by rw [← g, sub_add_cancel]]
      exact (cp _).2
    · rw [show i = j v - 1 by rw [← g, add_sub_cancel_right]]
      exact (cp _).1
  apply card_le_card_of_injOn e inQ
  intro x hx y _ eq
  have mem : x ∈ e y := eq ▸ (show x ∈ e x from Sym2.mem_iff.mpr (.inl rfl))
  exact (Sym2.mem_iff.mp mem).elim id fun g => False.elim (notB _ (g ▸ (show x ∈ B from hx)))

/-- A quantitative obstruction, simultaneously for every dominating pentagon.
Each of the five independent sets may be chosen separately. -/
lemma five_cut_obstruction (n : ℕ) (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (bad : ∀ T : Finset V, n^2 <
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ T ↔ y ∈ T))).card)
    (c : Fin 5 ↪ V) (cyc : ∀ i, G.Adj (c i) (c (i+1))) (dom : ∀ v, ∃ i, G.Adj v (c i)) :
    let P (v : V) := univ.filter fun i => G.Adj v (c i)
    let B := univ.filter fun v => (P v).card = 1
    let Y (v : V) := univ.filter fun i : Fin 5 => i-1 ∉ P v ∧ i+1 ∉ P v
    let Q := G.edgeFinset.filter fun e => ∀ i : Fin 5, ∃ x ∈ e, i ∈ Y x
    let S (i : Fin 5) := univ.filter fun v => i ∈ Y v
    B.card ≤ Q.card ∧
    ∀ I : Fin 5 → Finset V, (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ¬ G.Adj x y) →
    5 * (n^2 + 1) + 2 * Q.card +
      (∑ i : Fin 5, ∑ v ∈ I i, (2 * ((G.neighborFinset v).filter
        fun u => (v ∈ S i ↔ u ∈ S i)).card - G.degree v)) ≤
      G.edgeFinset.card + ∑ v ∈ B, G.degree v := by
  intro P B Y Q S
  refine ⟨full_edges G ht c cyc, ?_⟩
  intro I hi
  obtain ⟨hc, hu⟩ := profile_graph G ht c cyc dom
  have total := cover_sum G B Y hc hu
  let cost (T : Finset V) := (G.edgeFinset.filter (fun e =>
    ∀ x ∈ e, ∀ y ∈ e, (x ∈ T ↔ y ∈ T))).card
  let gain (i : Fin 5) := ∑ v ∈ I i, (2 * ((G.neighborFinset v).filter
    fun u => (v ∈ S i ↔ u ∈ S i)).card - G.degree v)
  have bound (i : Fin 5) : n^2 + 1 + gain i ≤ cost (S i) := by
    obtain ⟨T, h⟩ := improve G (I i) (S i) (hi i)
    exact (Nat.add_le_add_right (bad T) (gain i)).trans_eq h
  have both : (∑ _i : Fin 5, (n^2 + 1)) + ∑ i : Fin 5, gain i ≤
      ∑ i : Fin 5, cost (S i) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => bound i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at both
  rw [add_right_comm]
  exact (Nat.add_le_add_right both (2 * Q.card)).trans_eq total

/-- In particular the gap from the dense endpoint plus five must be funded
by single attachments, even after discounting two at each such vertex. -/
lemma degree_obstruction (n : ℕ) (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (bad : ∀ T : Finset V, n^2 <
      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ T ↔ y ∈ T))).card)
    (c : Fin 5 ↪ V) (cyc : ∀ i, G.Adj (c i) (c (i+1))) (dom : ∀ v, ∃ i, G.Adj v (c i)) :
    let B := univ.filter fun v => (univ.filter fun i => G.Adj v (c i)).card = 1
    5 * (n^2 + 1) + 2 * B.card ≤ G.edgeFinset.card + ∑ v ∈ B, G.degree v := by
  intro B
  obtain ⟨hq, h⟩ := five_cut_obstruction n G ht bad c cyc dom
  have h0 := h (fun _ => ∅) (by simp)
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hq) _).trans
    ((Nat.le_add_right _ _).trans h0)

/-- The remaining vertices, those with two attachments, come with a specified
map to C5. It need not extend over the eliminated vertices. -/
lemma core_coloring (G : SimpleGraph V) (ht : G.CliqueFree 3) (c : Fin 5 ↪ V)
    (cyc : ∀ i, G.Adj (c i) (c (i+1))) (dom : ∀ v, ∃ i, G.Adj v (c i)) :
    let P (v : V) := univ.filter fun i => G.Adj v (c i)
    let B := univ.filter fun v => (P v).card = 1
    ∃ f : V → Fin 5, (∀ v ∉ B, P v = {f v-1, f v+1}) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) := by
  intro P B
  have pair (v : V) (hv : v ∉ B) : ∃ j : Fin 5, P v = {j-1,j+1} := by
    obtain ⟨i,h⟩ := dom v
    have hn : (P v).Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ i, h⟩⟩
    have hi (j : Fin 5) (hj : j ∈ P v) (hk : j+1 ∈ P v) : False :=
      ht _ (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hj).2, (mem_filter.mp hk).2, cyc j⟩)
    obtain ⟨j,hj|hj⟩ := profile_shape _ hn hi
    · exact absurd (mem_filter.mpr ⟨mem_univ _, by simp [hj]⟩ : v ∈ B) hv
    exact ⟨j,hj⟩
  choose! f hf using pair
  refine ⟨f, hf, ?_⟩
  intro x hx y hy adj
  have dis : Disjoint (P x) (P y) := Finset.disjoint_left.mpr fun i ix iy =>
    ht _ (is3Clique_triple_iff.mpr ⟨adj, (mem_filter.mp ix).2, (mem_filter.mp iy).2⟩)
  rw [hf x hx,hf y hy] at dis
  have pat : ∀ i j : Fin 5, Disjoint ({i-1,i+1} : Finset _) {j-1,j+1} →
      i+1 = j ∨ j+1 = i := by decide +kernel
  exact pat _ _ dis

lemma high_degree (n : ℕ) (ord : Fintype.card V = 5*n) (G : SimpleGraph V)
    (lo : 3*n^2 + 3 ≤ G.edgeFinset.card) : ∃ v, 6*n < 5 * G.degree v := by
  by_contra! h
  have hd : (∑ v : V, 5 * G.degree v) ≤ ∑ _v : V, 6*n := sum_le_sum fun v _ => h v
  rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_const, card_univ, ord, smul_eq_mul] at hd
  nlinarith

/-- Independent single attachments. Optimize only on the pentagon-colored
core, with a minority-neighbor charge for each omitted vertex. -/
def H1 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5*n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    3*n^2 + 3 ≤ G.edgeFinset.card → G.edgeFinset.card < 5*n^2 →
    (∑ u : V, G.degree u ^ 2) + (5*n)*n^2 < (5*n)*G.edgeFinset.card →
    (∀ c : Fin 5 ↪ V, (∀ i, G.Adj (c i) (c (i+1))) →
    (∀ v, ∃ i, G.Adj v (c i)) →
    let P (v : V) := univ.filter fun i => G.Adj v (c i)
    let B := univ.filter fun v => (P v).card = 1
    let Y (v : V) := univ.filter fun i : Fin 5 => i-1 ∉ P v ∧ i+1 ∉ P v
    let Q := G.edgeFinset.filter fun e => ∀ i : Fin 5, ∃ x ∈ e, i ∈ Y x
    let S (i : Fin 5) := univ.filter fun v => i ∈ Y v
    B.card ≤ Q.card ∧
    ∀ I : Fin 5 → Finset V, (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ¬ G.Adj x y) →
    5 * (n^2 + 1) + 2 * Q.card +
      (∑ i : Fin 5, ∑ v ∈ I i, (2 * ((G.neighborFinset v).filter
        fun u => (v ∈ S i ↔ u ∈ S i)).card - G.degree v)) ≤
      G.edgeFinset.card + ∑ v ∈ B, G.degree v) →
    ∀ c : Fin 5 ↪ V, (∀ i, G.Adj (c i) (c (i+1))) →
    (∀ v, ∃ i, G.Adj v (c i)) →
    let P (v : V) := univ.filter fun i => G.Adj v (c i)
    let B := univ.filter fun v => (P v).card = 1
    (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
    (∃ f : V → Fin 5, (∀ v ∉ B, P v = {f v-1, f v+1}) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.Adj x y → f x+1 = f y ∨ f y+1 = f x)) →
    ∃ S : Finset V, Disjoint S B ∧
      (G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∉ B) ∧
        ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
      (∑ v ∈ B, min ((G.neighborFinset v).filter fun u => u ∈ S).card
                       ((G.neighborFinset v).filter fun u => u ∉ S).card) ≤ n^2

/-- Every dominating pentagon has an edge between its single attachments.
Optimize off a high-degree neighborhood, with fewer than 19n/5 free vertices. -/
def H2 : Prop := ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5*n →
    ∀ (G : SimpleGraph V), G.CliqueFree 3 →
    (∀ L : SimpleGraph V, G ≤ L → L.CliqueFree 3 → L = G) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    3*n^2 + 3 ≤ G.edgeFinset.card → G.edgeFinset.card < 5*n^2 →
    (∑ u : V, G.degree u ^ 2) + (5*n)*n^2 < (5*n)*G.edgeFinset.card →
    (∀ c : Fin 5 ↪ V, (∀ i, G.Adj (c i) (c (i+1))) →
    (∀ v, ∃ i, G.Adj v (c i)) →
    let P (v : V) := univ.filter fun i => G.Adj v (c i)
    let B := univ.filter fun v => (P v).card = 1
    let Y (v : V) := univ.filter fun i : Fin 5 => i-1 ∉ P v ∧ i+1 ∉ P v
    let Q := G.edgeFinset.filter fun e => ∀ i : Fin 5, ∃ x ∈ e, i ∈ Y x
    let S (i : Fin 5) := univ.filter fun v => i ∈ Y v
    B.card ≤ Q.card ∧
    ∀ I : Fin 5 → Finset V, (∀ i, ∀ x ∈ I i, ∀ y ∈ I i, ¬ G.Adj x y) →
    5 * (n^2 + 1) + 2 * Q.card +
      (∑ i : Fin 5, ∑ v ∈ I i, (2 * ((G.neighborFinset v).filter
        fun u => (v ∈ S i ↔ u ∈ S i)).card - G.degree v)) ≤
      G.edgeFinset.card + ∑ v ∈ B, G.degree v) →
    (∀ c : Fin 5 ↪ V, (∀ i, G.Adj (c i) (c (i+1))) →
    (∀ v, ∃ i, G.Adj v (c i)) →
    let P (v : V) := univ.filter fun i => G.Adj v (c i)
    let B := univ.filter fun v => (P v).card = 1
    ∃ x ∈ B, ∃ y ∈ B, G.Adj x y) →
    ∀ c : Fin 5 ↪ V, (∀ i, G.Adj (c i) (c (i+1))) →
    (∀ v, ∃ i, G.Adj v (c i)) →
    (∃ v, (univ.filter (fun i => G.Adj v (c i))).card = 1) →
    (∃ i, G.degree (c i) < 2*n) →
    ∀ w : V, 6*n < 5 * G.degree w →
    ∃ S : Finset V, Disjoint S (G.neighborFinset w) ∧
      (G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∉ (G.neighborFinset w)) ∧
        ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
      (∑ v ∈ (G.neighborFinset w), min ((G.neighborFinset v).filter fun u => u ∈ S).card
                       ((G.neighborFinset v).filter fun u => u ∉ S).card) ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_R1_H1_R1_H2_R1.H1 := by
  intro one two n V _ ord G ht sat nh lo up mom c cyc dom sing low
  by_contra! bad
  have obs := five_cut_obstruction n G ht bad
  have impossible (I : Finset V) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
      (S : Finset V) (ok :
      (G.edgeFinset.filter (fun e => (∀ v ∈ e, v ∉ I) ∧
        ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card +
      (∑ v ∈ I, min ((G.neighborFinset v).filter fun u => u ∈ S).card
                     ((G.neighborFinset v).filter fun u => u ∉ S).card) ≤ n^2) : False := by
    obtain ⟨T,h⟩ := best_extension G I S hi
    exact (bad T).not_ge (h.trans_le ok)
  by_cases heavy : ∀ d : Fin 5 ↪ V, (∀ i, G.Adj (d i) (d (i+1))) →
      (∀ v, ∃ i, G.Adj v (d i)) →
      let A := univ.filter fun v => (univ.filter fun i => G.Adj v (d i)).card = 1
      ∃ x ∈ A, ∃ y ∈ A, G.Adj x y
  · obtain ⟨w, hw⟩ := high_degree n ord G lo
    obtain ⟨S, _, hs⟩ := two n V ord G ht sat nh lo up mom obs heavy c cyc dom sing low w hw
    apply impossible (G.neighborFinset w) _ S hs
    intro x hx y hy h
    exact ht _ (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset _ _).mp hx, (G.mem_neighborFinset _ _).mp hy, h⟩)
  push Not at heavy
  obtain ⟨d, hd, dd, noedge⟩ := heavy
  let A := univ.filter fun v => (univ.filter fun i => G.Adj v (d i)).card = 1
  have hi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y :=
    fun x hx y hy xy => noedge ⟨x, hx, y, hy, xy⟩
  obtain ⟨S, _, hs⟩ := one n V ord G ht sat nh lo up mom obs d hd dd hi
    (core_coloring G ht d hd dd)
  exact impossible _ hi S hs

end OMA.R_Erdos23_erdos_23_R1_H1_R1_H2_R1_H1_R1
