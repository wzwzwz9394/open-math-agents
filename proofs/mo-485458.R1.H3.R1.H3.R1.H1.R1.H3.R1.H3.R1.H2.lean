import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory
open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1 (upward_cylinder mapped_edges)
open scoped Classical BigOperators

namespace OMA.RootedCopyVariance

abbrev Pattern (K : ℕ) := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)

abbrev v {K : ℕ} (F : Pattern K) : ℕ := F.1.val

noncomputable abbrev e {K : ℕ} (F : Pattern K) : ℕ := F.2.edgeSet.ncard

abbrev Place {K : ℕ} (F : Pattern K) (n : ℕ) := Fin (v F) ↪ Fin n

abbrev Cylinder {K n : ℕ} (F : Pattern K) (f : Place F n) :
    Set (SimpleGraph (Fin n)) := Set.Ici (F.2.map f)

abbrev Subpattern {K : ℕ} (J F : Pattern K) : Prop :=
  (∃ u w, J.2.Adj u w) ∧ ∃ f : Place J (v F), J.2.map f ≤ F.2

abbrev DenseMax {K : ℕ} (J F : Pattern K) : Prop :=
  ∀ L : Pattern K, Subpattern L F → v J * e L ≤ v L * e J

noncomputable abbrev scale {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (F : Pattern K) : ℝ :=
  (n : ℝ) ^ v F * (p : ℝ) ^ e F

abbrev Extend {K n : ℕ} {J F : Pattern K} (i : Place J (v F)) (g : Place J n) :=
  {f : Place F n // i.trans f = g}

private noncomputable def inclusion {k : ℕ} (S : Finset (Fin k)) : Fin S.card ↪ Fin k :=
  S.equivFin.symm.toEmbedding.trans
    (Function.Embedding.subtype (· ∈ S))

private theorem inclusion_range {k : ℕ} (S : Finset (Fin k)) :
    Set.range (inclusion S) = (↑S : Set (Fin k)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (S.equivFin.symm y).2
  · intro hx
    refine ⟨S.equivFin ⟨x, hx⟩, ?_⟩
    simp [inclusion]

private noncomputable def restricted {K : ℕ} (F : Pattern K) (S : Finset (Fin F.1.val)) :
    Pattern K :=
  ⟨⟨S.card, S.card_le_univ.trans_lt (by simpa using F.1.isLt)⟩,
    F.2.comap (inclusion S)⟩

private def overlap {k n : ℕ} (f g : Fin k ↪ Fin n) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun i => g i ∈ Set.range f

private theorem mem_overlap {k n : ℕ} (f g : Fin k ↪ Fin n) (i : Fin k) :
    i ∈ overlap f g ↔ g i ∈ Set.range f := by
  classical
  simp [overlap]

private theorem inf_le_restricted {K n : ℕ} (F : Pattern K) (f g : Place F n) :
    F.2.map f ⊓ F.2.map g ≤
      (restricted F (overlap f g)).2.map ((inclusion (overlap f g)).trans g) := by
  rintro a b ⟨hf, hg⟩
  obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj g F.2 a b).mp hg
  obtain ⟨x, y, _, hx, hy⟩ := (SimpleGraph.map_adj f F.2 (g u) (g v)).mp hf
  have hu : u ∈ overlap f g := (mem_overlap f g u).mpr ⟨x, hx⟩
  have hv : v ∈ overlap f g := (mem_overlap f g v).mpr ⟨y, hy⟩
  rw [← Finset.mem_coe, ← inclusion_range] at hu hv
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  apply (SimpleGraph.map_adj _ _ _ _).mpr
  refine ⟨i, j, ?_, congrArg g hi, congrArg g hj⟩
  change F.2.Adj (inclusion (overlap f g) i) (inclusion (overlap f g) j)
  rwa [hi, hj]

private theorem edge_count_overlap {K n : ℕ} (F : Pattern K) (f g : Place F n) :
    (F.2.map f ⊓ F.2.map g).edgeSet.ncard ≤
      (restricted F (overlap f g)).2.edgeSet.ncard := by
  have h := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (inf_le_restricted F f g))
  exact h.trans_eq (mapped_edges (restricted F (overlap f g)).2
    ((inclusion (overlap f g)).trans g))

private theorem restricted_subpattern {K : ℕ} (F : Pattern K) (S : Finset (Fin F.1.val))
    (h : 0 < (restricted F S).2.edgeSet.ncard) : Subpattern (restricted F S) F := by
  refine ⟨?_, inclusion S, SimpleGraph.map_comap_le _ _⟩
  have hne := (Set.ncard_pos (Set.toFinite _)).mp h
  obtain ⟨e, he⟩ := hne
  induction e with
  | h a b => exact ⟨a, b, he⟩

private theorem n_power_bound {k n : ℕ} (hn : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * n.descFactorial k := by
  calc
    n ^ k ≤ (2 * (n + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ k * (n + 1 - k) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * n.descFactorial k := Nat.mul_le_mul_left _ (n.pow_sub_le_descFactorial k)

private theorem extension_apply {K n : ℕ} {J F : Pattern K} {i : Place J (v F)}
    {g : Place J n} (f : Extend i g) (a : Fin (v J)) : f.1 (i a) = g a :=
  congrArg (fun x : Place J n => x a) f.2

private theorem extension_card_eq {K n : ℕ} {J F : Pattern K} (i : Place J (v F))
    (g g' : Place J n) : Fintype.card (Extend i g) = Fintype.card (Extend i g') := by
  have hle (u w : Place J n) : Fintype.card (Extend i u) ≤ Fintype.card (Extend i w) := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair u w u.injective w.injective
    let T (f : Extend i u) : Extend i w :=
      ⟨f.1.trans σ.toEmbedding, by
        apply Function.Embedding.ext
        intro a
        change σ (f.1 (i a)) = w a
        rw [extension_apply f a, hσ]⟩
    apply Fintype.card_le_of_injective T
    intro a b hab
    apply Subtype.ext
    apply Function.Embedding.ext
    intro x
    exact σ.injective (congrArg (fun f : Extend i w => f.1 x) hab)
  exact le_antisymm (hle g g') (hle g' g)

private theorem extension_card_lower {K n : ℕ} {J F : Pattern K} (i : Place J (v F))
    (g : Place J n) (hn : 2 * K ≤ n) (hnpos : 0 < n) :
    n ^ (v F - v J) ≤ 2 ^ K * Fintype.card (Extend i g) := by
  have ha : v J ≤ v F := by simpa using Fintype.card_le_of_embedding i
  have hk : v F ≤ K := Nat.lt_succ_iff.mp F.1.isLt
  let f : Place F n → Place J n := fun z => i.trans z
  have hcount : Fintype.card (Place F n) = Fintype.card (Place J n) * Fintype.card (Extend i g) := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
    change (∑ u : Place J n, Fintype.card (Extend i u)) = _
    simp only [extension_card_eq i _ g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  have hFact : n.descFactorial (v F) = n.descFactorial (v J) * Fintype.card (Extend i g) := by
    simpa only [Place, Fintype.card_embedding_eq, Fintype.card_fin] using hcount
  apply Nat.le_of_mul_le_mul_left (c := n ^ v J) _ (Nat.pow_pos hnpos)
  calc
    n ^ v J * n ^ (v F - v J) = n ^ v F := by rw [← pow_add, Nat.add_sub_of_le ha]
    _ ≤ 2 ^ v F * n.descFactorial (v F) := n_power_bound (by omega)
    _ ≤ 2 ^ K * n.descFactorial (v F) := by
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
    _ ≤ n ^ v J * (2 ^ K * Fintype.card (Extend i g)) := by
      rw [hFact]
      calc
        _ ≤ 2 ^ K * (n ^ v J * Fintype.card (Extend i g)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (n.descFactorial_le_pow _))
        _ = _ := by ac_rfl

private noncomputable def rootSet {k a : ℕ} (i : Fin a ↪ Fin k) : Finset (Fin k) :=
  Finset.univ.filter fun u => u ∈ Set.range i

private theorem mem_rootSet {k a : ℕ} (i : Fin a ↪ Fin k) (u : Fin k) :
    u ∈ rootSet i ↔ u ∈ Set.range i := by simp [rootSet]

private theorem rootSet_card {k a : ℕ} (i : Fin a ↪ Fin k) : (rootSet i).card = a := by
  let E : (rootSet i : Set (Fin k)) ≃ Set.range i :=
    { toFun := fun u => ⟨u.1, (mem_rootSet i u.1).mp u.2⟩
      invFun := fun u => ⟨u.1, (mem_rootSet i u.1).mpr u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_of_finset' (p := (rootSet i : Set (Fin k))) (rootSet i) (fun _ => Iff.rfl)]
  simpa only [Fintype.card_range, Fintype.card_fin] using Fintype.card_congr E

private theorem root_subset_overlap {K n : ℕ} {J F : Pattern K} {i : Place J (v F)}
    {g : Place J n} (f h : Extend i g) : rootSet i ⊆ overlap f.1 h.1 := by
  intro x hx
  obtain ⟨a, rfl⟩ := (mem_rootSet i x).mp hx
  exact (mem_overlap _ _ _).mpr ⟨i a, (extension_apply f a).trans (extension_apply h a).symm⟩

private theorem root_overlap_card {K n : ℕ} {J F : Pattern K} {i : Place J (v F)}
    {g : Place J n} (f : Extend i g) (S : Finset (Fin (v F))) (hS : rootSet i ⊆ S) :
    Fintype.card {h : Extend i g // overlap f.1 h.1 = S} ≤
      (v F) ^ (S.card - v J) * n ^ (v F - S.card) := by
  let inside (h : {h : Extend i g // overlap f.1 h.1 = S})
      (j : (S \ rootSet i : Finset (Fin (v F)))) : Set.range f.1 :=
    ⟨h.1.1 j, (mem_overlap _ _ _).mp (h.2.symm ▸ (Finset.mem_sdiff.mp j.2).1)⟩
  let outside (h : {h : Extend i g // overlap f.1 h.1 = S})
      (j : (↑(Sᶜ) : Set (Fin (v F)))) : Fin n := h.1.1 j
  have hinj : Function.Injective (fun h => (inside h, outside h)) := by
    intro h h' hh
    apply Subtype.ext
    apply Subtype.ext
    apply Function.Embedding.ext
    intro j
    by_cases hj : j ∈ S
    · by_cases hr : j ∈ rootSet i
      · obtain ⟨a, rfl⟩ := (mem_rootSet i j).mp hr
        exact (extension_apply h.1 a).trans (extension_apply h'.1 a).symm
      · exact congrArg Subtype.val (congrFun (congrArg Prod.fst hh) ⟨j, Finset.mem_sdiff.mpr ⟨hj, hr⟩⟩)
    · exact congrFun (congrArg Prod.snd hh) ⟨j, by simpa using hj⟩
  have h := Fintype.card_le_of_injective _ hinj
  have hOutside : Fintype.card (↑(Sᶜ) : Set (Fin (v F))) = (Sᶜ).card :=
    Fintype.card_of_finset' _ (fun _ => Iff.rfl)
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_range, Fintype.card_fin,
    hOutside, Fintype.card_coe, Finset.card_compl, Finset.card_sdiff_of_subset hS,
    rootSet_card] using h

private theorem root_induced {K : ℕ} {J F : Pattern K}
    (i : Place J (v F)) (hi : J.2.map i ≤ F.2) (hDense : v J < e J) (hD : DenseMax J F) :
    F.2.comap i = J.2 := by
  have hle := (SimpleGraph.map_le_iff_le_comap i J.2 F.2).mp hi
  have hne := (Set.ncard_pos (Set.toFinite J.2.edgeSet)).mp (Nat.zero_lt_of_lt hDense)
  have ⟨u, w, huw⟩ : ∃ u w, J.2.Adj u w := by
    obtain ⟨s, hs⟩ := hne
    induction s with
    | h a b => exact ⟨a, b, hs⟩
  let L : Pattern K := ⟨J.1, F.2.comap i⟩
  have hLF : Subpattern L F := ⟨⟨u, w, hle huw⟩, i, SimpleGraph.map_comap_le i F.2⟩
  have hCount : e L ≤ e J := Nat.le_of_mul_le_mul_left (hD L hLF) (Nat.zero_lt_of_lt u.isLt)
  have hEdges := SimpleGraph.edgeSet_mono hle
  exact SimpleGraph.edgeSet_injective (Set.eq_of_subset_of_ncard_le hEdges hCount).symm

private theorem root_subgraph {K n : ℕ} {J F : Pattern K} {i : Place J (v F)} {g : Place J n}
    (hi : J.2.map i ≤ F.2) (f h : Extend i g) :
    J.2.map g ≤ F.2.map f.1 ⊓ F.2.map h.1 := by
  have hmap (a : Extend i g) : J.2.map g ≤ F.2.map a.1 := by
    calc
      J.2.map g = J.2.map (i.trans a.1) :=
        congrArg (fun x : Place J n => J.2.map x) a.2.symm
      _ = (J.2.map i).map a.1 := (SimpleGraph.map_map J.2 i a.1).symm
      _ ≤ F.2.map a.1 := SimpleGraph.map_monotone a.1 hi
  exact le_inf (hmap f) (hmap h)

private theorem inf_eq_root {K n : ℕ} {J F : Pattern K} {i : Place J (v F)} {g : Place J n}
    (hi : J.2.map i ≤ F.2) (hInd : F.2.comap i = J.2) (f h : Extend i g)
    (hS : overlap f.1 h.1 = rootSet i) :
    F.2.map f.1 ⊓ F.2.map h.1 = J.2.map g := by
  apply le_antisymm
  · rintro u w ⟨hu, hw⟩
    obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj h.1 F.2 u w).mp hw
    obtain ⟨x, y, _, hx, hy⟩ := (SimpleGraph.map_adj f.1 F.2 (h.1 a) (h.1 b)).mp hu
    have ha : a ∈ rootSet i := hS ▸ (mem_overlap f.1 h.1 a).mpr ⟨x, hx⟩
    have hb : b ∈ rootSet i := hS ▸ (mem_overlap f.1 h.1 b).mpr ⟨y, hy⟩
    obtain ⟨c, rfl⟩ := (mem_rootSet i a).mp ha
    obtain ⟨d, rfl⟩ := (mem_rootSet i b).mp hb
    have hc : J.2.Adj c d := by
      rw [← hInd]
      exact hab
    apply (SimpleGraph.map_adj g J.2 _ _).mpr
    exact ⟨c, d, hc, (extension_apply h c).symm, (extension_apply h d).symm⟩
  · exact root_subgraph hi f h

private theorem root_covariance {K n : ℕ} (p : Set.Icc (0 : ℝ) 1) (hp : 0 < (p : ℝ))
    {J F : Pattern K} {i : Place J (v F)} {g : Place J n}
    (hi : J.2.map i ≤ F.2) (hInd : F.2.comap i = J.2) (f h : Extend i g) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let q := (p : ℝ) ^ e F
    let S := overlap f.1 h.1
    let b := e (restricted F S)
    (p : ℝ) ^ e J * μ.real (Cylinder F f.1 ∩ Cylinder F h.1) - q ^ 2 ≤
      if S = rootSet i then 0 else q ^ 2 * (p : ℝ) ^ e J / (p : ℝ) ^ b := by
  intro μ q S b
  have hset : Cylinder F f.1 ∩ Cylinder F h.1 = Set.Ici (F.2.map f.1 ⊔ F.2.map h.1) := by
    ext G
    change F.2.map f.1 ≤ G ∧ F.2.map h.1 ≤ G ↔ F.2.map f.1 ⊔ F.2.map h.1 ≤ G
    exact sup_le_iff.symm
  rw [hset]
  change (p : ℝ) ^ e J * (SimpleGraph.binomialRandom (Fin n) p).real _ - _ ≤ _
  rw [upward_cylinder]
  let u := (F.2.map f.1 ⊔ F.2.map h.1).edgeSet.ncard
  let w := (F.2.map f.1 ⊓ F.2.map h.1).edgeSet.ncard
  have hCount : u + w = e F + e F := by
    have hx := Set.ncard_union_add_ncard_inter (F.2.map f.1).edgeSet (F.2.map h.1).edgeSet
    rw [← SimpleGraph.edgeSet_sup, ← SimpleGraph.edgeSet_inf, mapped_edges, mapped_edges] at hx
    exact hx
  change (p : ℝ) ^ e J * (p : ℝ) ^ u - q ^ 2 ≤ _
  split_ifs with hsame
  · have hw : w = e J := by dsimp [w]; rw [inf_eq_root hi hInd f h hsame, mapped_edges]
    have he : e J + u = e F + e F := by omega
    rw [← pow_add, he, pow_add, ← pow_two]
    change q ^ 2 - q ^ 2 ≤ 0
    exact (sub_self (q ^ 2)).le
  · have hwb : w ≤ b := edge_count_overlap F f.1 h.1
    have hpow : (p : ℝ) ^ u * (p : ℝ) ^ b ≤ q ^ 2 := by
      rw [← pow_add, pow_two, show q = (p : ℝ) ^ e F from rfl, ← pow_add]
      exact pow_le_pow_of_le_one hp.le p.2.2 (by omega)
    refine (sub_le_self _ (sq_nonneg _)).trans ((le_div_iff₀ (pow_pos hp _)).mpr ?_)
    calc
      _ = (p : ℝ) ^ e J * ((p : ℝ) ^ u * (p : ℝ) ^ b) := by ring
      _ ≤ (p : ℝ) ^ e J * q ^ 2 := mul_le_mul_of_nonneg_left hpow (pow_nonneg hp.le _)
      _ = _ := mul_comm _ _

set_option maxHeartbeats 1000000 in
private theorem rooted_bound {K n : ℕ} (hn : 2 * K ≤ n) (p : Set.Icc (0 : ℝ) 1)
    (hp : 0 < (p : ℝ)) (J F : Pattern K) (i : Place J (v F)) (hi : J.2.map i ≤ F.2)
    (hDense : v J < e J) (hD : DenseMax J F) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε)
    (hJM : scale (n := n) p J ≤ M)
    (hL : ∀ L : Pattern K, Subpattern L F → v J < v L →
      (2 : ℝ) ^ K * ((K + 1 : ℝ) ^ K * 2 ^ K) * M / ε ^ 2 ≤ scale (n := n) p L)
    (g : Place J n) :
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let m := ∑ f : Extend i g, μ.real (Cylinder F f.1)
    μ.real (Cylinder J g) * (∑ f : Extend i g, ∑ h : Extend i g,
      μ.real (Cylinder F f.1 ∩ Cylinder F h.1)) - m ^ 2 ≤ (ε * m) ^ 2 := by
  intro μ m
  let D : ℝ := Fintype.card (Extend i g)
  let q := (p : ℝ) ^ e F
  let qJ := (p : ℝ) ^ e J
  let C : ℝ := (K + 1 : ℝ) ^ K * 2 ^ K
  let B : ℝ := (2 : ℝ) ^ K * C * M / ε ^ 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hqJ : 0 < qJ := pow_pos hp _
  have hInd := root_induced i hi hDense hD
  have hk : v F ≤ K := Nat.lt_succ_iff.mp F.1.isLt
  have hvJ : 0 < v J := by
    have hne := (Set.ncard_pos (Set.toFinite J.2.edgeSet)).mp (Nat.zero_lt_of_lt hDense)
    obtain ⟨x, _⟩ := hne
    induction x with
    | h a b => exact Nat.zero_lt_of_lt a.isLt
  have hnpos : 0 < n := by
    have hj : v J ≤ K := Nat.lt_succ_iff.mp J.1.isLt
    omega
  have hN : n ^ (v F - v J) ≤ 2 ^ K * Fintype.card (Extend i g) :=
    extension_card_lower i g hn hnpos
  have hm : m = D * q := by
    have hm' (f : Extend i g) : μ.real (Cylinder F f.1) = q := by
      change (SimpleGraph.binomialRandom (Fin n) p).real (Cylinder F f.1) = _
      rw [upward_cylinder, mapped_edges]
    simp only [m, hm', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, D]
  have hRoot : μ.real (Cylinder J g) = qJ := by
    change (SimpleGraph.binomialRandom (Fin n) p).real (Cylinder J g) = _
    rw [upward_cylinder, mapped_edges]
  let cov (f h : Extend i g) := qJ * μ.real (Cylinder F f.1 ∩ Cylinder F h.1) - q ^ 2
  let cap (S : Finset (Fin (v F))) :=
    if S = rootSet i then 0 else q ^ 2 * qJ / (p : ℝ) ^ e (restricted F S)
  have hCapacity (f : Extend i g) (S : Finset (Fin (v F))) :
      (Fintype.card {h : Extend i g // overlap f.1 h.1 = S} : ℝ) * cap S ≤
        C * D * M * q ^ 2 / B := by
    let R : ℝ := Fintype.card {h : Extend i g // overlap f.1 h.1 = S}
    change R * cap S ≤ _
    by_cases hExt : Nonempty {h : Extend i g // overlap f.1 h.1 = S}
    swap
    · let := not_nonempty_iff.mp hExt
      have hR0 : R = 0 := by simp [R]
      rw [hR0, zero_mul]
      positivity
    obtain ⟨h⟩ := hExt
    have hRS : rootSet i ⊆ S := h.2 ▸ root_subset_overlap f h.1
    by_cases hEq : S = rootSet i
    · simp only [cap, if_pos hEq, mul_zero]
      positivity
    have haS : v J < S.card := by
      rw [← rootSet_card i]
      exact Finset.card_lt_card (ssubset_of_subset_of_ne hRS (Ne.symm hEq))
    have hs : S.card ≤ v F := by simpa using S.card_le_univ
    let L := restricted F S
    let b := e L
    have hLE : e J ≤ b := by
      have h1 := Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (root_subgraph hi f h.1))
      rw [mapped_edges] at h1
      have h2 := edge_count_overlap F f.1 h.1
      rw [h.2] at h2
      exact h1.trans h2
    have hbPos : 0 < b := (Nat.zero_lt_of_lt hDense).trans_le hLE
    have hLF : Subpattern L F := restricted_subpattern F S (show 0 < e (restricted F S) from hbPos)
    have hScaleL : B ≤ (n : ℝ) ^ S.card * (p : ℝ) ^ b := hL L hLF haS
    have hNatProd : Fintype.card {h : Extend i g // overlap f.1 h.1 = S} *
        n ^ (S.card - v J) ≤ ((K + 1) ^ K * 2 ^ K) * Fintype.card (Extend i g) := by
      have hkpow : v F ^ (S.card - v J) ≤ (K + 1) ^ K :=
        (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      calc
        _ ≤ (v F ^ (S.card - v J) * n ^ (v F - S.card)) * n ^ (S.card - v J) :=
          Nat.mul_le_mul_right _ (root_overlap_card f S hRS)
        _ = v F ^ (S.card - v J) * n ^ (v F - v J) := by
          rw [mul_assoc, ← pow_add, show v F - S.card + (S.card - v J) = v F - v J by omega]
        _ ≤ (K + 1) ^ K * (2 ^ K * Fintype.card (Extend i g)) := Nat.mul_le_mul hkpow hN
        _ = _ := (mul_assoc _ _ _).symm
    have hProd : R * (n : ℝ) ^ (S.card - v J) ≤ C * D := by
      dsimp [R, C, D]
      exact_mod_cast hNatProd
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hpb := pow_pos hp b
    have hFact : (n : ℝ) ^ S.card * (p : ℝ) ^ b * qJ =
        (n : ℝ) ^ (S.card - v J) * scale (n := n) p J * (p : ℝ) ^ b := by
      simp only [scale, ← mul_assoc]
      rw [← pow_add, Nat.sub_add_cancel haS.le]
      dsimp [qJ]
      ring
    have hComp : R * qJ * B ≤ C * D * M * (p : ℝ) ^ b := calc
      _ ≤ R * ((n : ℝ) ^ S.card * (p : ℝ) ^ b * qJ) := by
        rw [mul_assoc, mul_comm qJ B]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScaleL hqJ.le) hR
      _ = (R * (n : ℝ) ^ (S.card - v J)) * scale (n := n) p J * (p : ℝ) ^ b := by
        rw [hFact]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul hProd hJM (by exact mul_nonneg (by positivity) hqJ.le) (by positivity)) hpb.le
    have hDiv := (div_le_div_iff₀ hpb hB).mpr hComp
    simp only [cap, if_neg hEq]
    change R * (q ^ 2 * qJ / (p : ℝ) ^ b) ≤ _
    calc
      _ = (R * qJ / (p : ℝ) ^ b) * q ^ 2 := by ring
      _ ≤ (C * D * M / B) * q ^ 2 := mul_le_mul_of_nonneg_right hDiv (sq_nonneg _)
      _ = _ := by ring
  have hRow (f : Extend i g) : (∑ h : Extend i g, cov f h) ≤
      (2 : ℝ) ^ K * (C * D * M * q ^ 2 / B) := by
    calc
      _ ≤ ∑ h : Extend i g, cap (overlap f.1 h.1) :=
        Finset.sum_le_sum fun h _ => root_covariance p hp hi hInd f h
      _ = ∑ S : Finset (Fin (v F)),
          (Fintype.card {h : Extend i g // overlap f.1 h.1 = S} : ℝ) * cap S := by
        rw [← (Equiv.sigmaFiberEquiv (fun h : Extend i g => overlap f.1 h.1)).sum_comp
          (fun h => cap (overlap f.1 h.1)), Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro S _
        calc
          (∑ h : {h : Extend i g // overlap f.1 h.1 = S}, cap (overlap f.1 h.1)) =
              ∑ _h : {h : Extend i g // overlap f.1 h.1 = S}, cap S :=
            Finset.sum_congr rfl fun h _ => congrArg cap h.2
          _ = _ := by simp
      _ ≤ ∑ _ : Finset (Fin (v F)), C * D * M * q ^ 2 / B :=
        Finset.sum_le_sum fun S _ => hCapacity f S
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_finset,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  have hExpand : qJ * (∑ f : Extend i g, ∑ h : Extend i g,
      μ.real (Cylinder F f.1 ∩ Cylinder F h.1)) - m ^ 2 =
      ∑ f : Extend i g, ∑ h : Extend i g, cov f h := by
    simp only [cov, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hm, D]
    ring
  rw [hRoot, hExpand, hm]
  calc
    _ ≤ ∑ _ : Extend i g, (2 : ℝ) ^ K * (C * D * M * q ^ 2 / B) :=
      Finset.sum_le_sum fun f _ => hRow f
    _ = (ε * (D * q)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change D * ((2 : ℝ) ^ K * (C * D * M * q ^ 2 / B)) = _
      dsimp [B]
      field_simp [ne_of_gt hC, ne_of_gt hM, ne_of_gt hε]
      <;> ring

theorem conditional_concentration : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro K M ε hM hε
  let B : ℝ := (2 : ℝ) ^ K * ((K + 1 : ℝ) ^ K * 2 ^ K) * M / ε ^ 2
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  intro n hn p hp
  dsimp only
  intro J F i hi hDense hD hJM hL g
  exact rooted_bound hn p hp J F i hi hDense hD hM hε hJM hL g

end OMA.RootedCopyVariance

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 :=
  OMA.RootedCopyVariance.conditional_concentration
